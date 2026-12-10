#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Извлечение непридыхательных слов (кк, пп, тт, цц, чч) и пар омографов
из М. М. Гаджиев, «Русско-лезгинский словарь» (Махачкала, 1950).

Запуск:  python extract_1950_dict.py [путь_к_pdf]
Если PDF рядом нет — скачивается с lezgichal.ru (браузерный User-Agent).
Зависимость: pymupdf (pip install pymupdf).

Особенности источника (проверено по всем 975 стр. PDF и HTML-зеркалу):
1. Словарные статьи начинаются со стр. 9 PDF (после маркера «СЛОВАРНЫЕ СТАТЬИ»).
2. Типографика PDF строго размечена шрифтами:
   - Полужирный ПРОПИСНОЙ — русское заголовочное слово (АБОНЕНТ, БЕРЕЗНЯК).
   - Полужирный строчный — русские примеры и фразеологизмы внутри статьи.
   - Курсив — грамматические и стилистические пометы (сов., несов., бот., пер., см.).
   - Обычный прямой шрифт (Regular) — лезгинский текст переводов и толкований.
   Использование шрифтовых спанов позволяет отделить русский текст примеров
   (напр. «ворочать камни», «перерезали всех кур», «итти ва-банк») от лезгинского
   текста без ложных срабатываний.
3. Лезгинская палочка передана латинской «I» (реже строчной «l» или цифрой «1»
   внутри слова: кlapacдин, пIип1, рик1); также встречаются латинские двойники
   кириллических букв (a, c, e, o, p, x, y). Всё нормализуется к Юникоду Ӏ (U+04C0)
   и стандартной кириллице.
4. Диграф «цц» в словаре Гаджиева 1950 г. не используется вовсе (0 вхождений
   и в PDF, и в HTML-зеркале): непридыхательный /ts/ записан одинарной «ц»
   (це «в воде» и це «дай», цур «медь» и цур «хлев», меци «языком»).
"""
import glob
import json
import os
import random
import re
import sys
import urllib.request
from collections import Counter, defaultdict

import fitz  # pymupdf

URL = (
    "https://www.lezgichal.ru/sites/default/files/media/"
    "%D0%A0%D1%83%D1%81%D1%81%D0%BA%D0%BE-%D0%BB%D0%B5%D0%B7%D0%B3%D0%B8%D0%BD"
    "%D1%81%D0%BA%D0%B8%D0%B9%20%D1%81%D0%BB%D0%BE%D0%B2%D0%B0%D1%80%D1%8C.pdf"
)
UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/124.0 Safari/537.36"
)
HERE = os.path.dirname(os.path.abspath(__file__))
PAL = "\u04C0"  # Ӏ (U+04C0)
DIGRAPHS = ["кк", "пп", "тт", "цц", "чч"]
GEM_RE = re.compile(r"(?:кк|пп|тт|цц|чч)")

CONTROL = [
    ("чил", "ччил"),
    ("тар", "ттар"),
    ("кал", "ккал"),
    ("кар", "ккар"),
    ("пар", "ппар"),
    ("пер", "ппер"),
    ("це", "цце"),
    ("чан", "ччан"),
    ("чеб", "ччеб"),
    ("чин", "ччин"),
]

# Опечатки OCR / набора в оригинальном PDF 1950 г. (проверены по контексту страниц):
OCR_TYPOS = {
    "ччилии": "опечатка OCR в PDF (стр. 854 «ччилии чкайрикай» вм. «ччилин»)",
    "ччилия": "опечатка OCR в PDF (стр. 834 «ччилия чкалдин» вм. «ччилин»)",
    "ччинихь": "опечатка OCR в PDF (стр. 548 «ччинихь» вм. «ччинихъ»)",
    "къуччагь": "опечатка OCR в PDF (стр. 907 «къуччагь» вм. «къуччагъ»)",
    "притти": "русское слово «притти» (старая орф. «прийти», стр. 336) без жирного шрифта",
    "пункттунин": "словоформа русского заимствования «пункт» с опечаткой тт (стр. 541)",
}

# Заимствования (арабские, персидские, тюркские), где двойная согласная — гемината,
# сохранившаяся или варьирующаяся вне системы дореформенных начальных непридыхательных:
ARAB_TURK_GEMINATES = {
    "гьатта": "араб. заимствование («даже»), гемината сохранена и после 1962 г.",
    "иттифакь": "араб. заимствование («согласие, союз»), гемината сохранена и после 1962 г.",
    "муддат": "араб. заимствование («срок»), гемината сохранена и после 1962 г.",
}

# Русские пометы, иногда набранные прямым шрифтом вместо курсива
PLAIN_MARKS = {
    "м", "ж", "с", "ср", "мн", "ед", "нет", "нескл", "сов", "несов", "разг",
    "бот", "зоол", "нареч", "прил", "сущ", "гл", "мест", "местоим", "числ",
    "союз", "предл", "предлог", "частица", "межд", "ввод", "вводн", "сл",
    "пер", "перен", "спец", "тех", "техн", "мед", "анат", "геогр", "лит",
    "воен", "ист", "уст", "прост", "обл", "вульг", "книжн", "физ", "хим",
    "мат", "геол", "церк", "рел", "юр", "шутл", "презр", "ирон", "неперех",
    "перех", "страд", "возвр", "безл", "сравн", "превосх", "косв", "предик",
    "нар", "указ", "вопр", "опред", "отриц", "неопр", "мор", "спорт", "поэт",
    "филос", "физиол", "грам", "полит", "эк", "театр", "муз", "стр", "текст",
    "тип", "мин", "агр", "бухг", "фин", "дипл", "миф", "лингв", "биол",
    "однокр", "см", "мсб", "мес",
}

# Случаи, где одиночная форма в PDF является НЕ отдельным придыхательным словом,
# а орфографической непоследовательностью того же непридыхательного слова в самом словаре 1950 г.
# либо опечаткой OCR русского/лезгинского слова (все контексты проверены вручную по PDF):
FALSE_ASPIRATED_SINGLES = {
    # Орфографические колебания одного и того же непридыхательного корня в словаре 1950 г.:
    "камар": "орф. вариант того же ккамар «шаги» (стр. 241: камар къачун «зашагать»)",
    "капар": "орф. вариант того же ккапар «ладони, хлопки» (капар ягъун / ккапар ягъун)",
    "квал": "орф. вариант того же кквал «зуд» (квал къачун / кквал къачун)",
    "квелди": "орф. вариант того же кквелди «чем» (стр. 598: квелди хьайитӀани)",
    "квяна": "орф. вариант того же кквяна «сгребя» (от квягъун)",
    "куьнайни": "орф. вариант того же са ккуьнайни «ни во что, нипочём»",
    "куьнал": "орф. вариант того же са ккуьнал «на чём-л.» (стр. 179: са куьнал алаз)",
    "куьниз": "орф. вариант того же са ккуьниз «чему-л., во что-л.»",
    "куьнизни": "орф. вариант того же са ккуьнизни «ни к чему, никуда»",
    "куьникай": "орф. вариант того же са ккуьникай «о чём-л.»",
    "куьникайни": "орф. вариант того же са ккуьникайни «ни о чём»",
    "куьникни": "орф. вариант того же са ккуьникни «ни в чём»",
    "куьнин": "орф. вариант того же са ккуьнин «чего-л.»",
    "куьнихъ": "орф. вариант того же са ккуьнихъ «за что-л.»",
    "куьна": "орф. вариант того же са ккуьна «в чём-л., на чём-л.» (стр. 174, 284 vs 192, 380)",
    "парар": "орф. вариант того же ппарар «грузы» (стр. 303: маса парар)",
    "парцин": "орф. вариант того же ппарцин «груза» (стр. 860: ппарцин и парцин в одной статье)",
    "пекер": "орф. вариант того же ппекер «тряпки, бельё» (стр. 711)",
    "пекерик": "орф. вариант того же ппекерик «в пелёнки» (ппекерик кутун / пекерик кутун)",
    "пекерикай": "орф. вариант того же ппекерикай «из тряпок» (стр. 590)",
    "пекерин": "орф. вариант того же ппекерин «тряпичный» (стр. 74)",
    "тайча": "орф. вариант того же ттайча «стригунок» (стр. 833: са йис хьайи ттай, тайча)",
    "там": "орф. вариант того же ттам «лес» (Гаджиев пишет и там, и ттам для «лес»)",
    "тамун": "орф. вариант того же ттамун «лесной» (тамун верч и ттамун верч «рябчик»)",
    "тапан": "орф. вариант того же ттапан «ложный» (тапан шагьид и ттапан шагьид)",
    "тапарар": "орф. вариант того же ттапарар «ложь»",
    "тапархъан": "орф. вариант того же ттапархъан «лжец»",
    "тарарин": "орф. вариант того же ттарарин «деревьев» (стр. 338: пеш жедай тарарин)",
    "тарч": "орф. вариант того же ттарч «мачта» (стр. 150 мачта-ттарч, стр. 354 тарч)",
    "тумухъан": "орф. вариант того же ттумухъан «приспешник, прихвостень»",
    "чансуз": "орф. вариант того же ччансуз «безжизненный, неодушевлённый»",
    "чарабрун": "орф. вариант того же ччарабрун «чужих» (стр. 956)",
    "чарадан": "орф. вариант того же ччарадан «чужой» (стр. 206, 364)",
    "чепедикай": "орф. вариант того же ччепедикай «из глины»",
    "чепедин": "орф. вариант того же ччепедин «глиняный»",
    "чилер": "орф. вариант того же ччилер «земли» (стр. 245: чилер туькӀуьрун «землеустройство»)",
    "чилерин": "опечатка/вариант вм. ччилерин или чилинин (стр. 45: бильярд)",
    "чилик": "орф. вариант того же ччилик «о землю» (стр. 342: далу чилик хкӀадайвал)",
    "чинеба": "орф. вариант того же ччинеба «тайком» (113 раз чинеба, 1 раз ччинеба)",
    "чинин": "орф. вариант того же ччинин «поверхности, страницы» (стр. 120, 861)",
    "куьлуь": "орф. вариант: 5 раз ккуьлуь и 213 раз куьлуь в одном значении «мелкий»",
    "чарарикай": "орф. вариант того же чарарикай «из бумаги» (стр. 197 ччарарикай — опечатка вм. чарарикай)",
    "чинер": "слово джинер/жинер/ччинер «джинны» (арабизм) не связано с рус. заимствованием «чинер» (мн. от чин)",
    # Опечатки OCR или неассимилированные русские вкрапления для одиночной формы:
    "калин": "звукоподражательное/орф. вариант калин вм. ккалин «коровий» (стр. 375: МЫЧАНЬЕ)",
    "куда": "ккуда на стр. 937 — опечатка вм. ккудай («кӀвач ккуда[й] кьулухъ хьухь»)",
    "таран": "одиночное «таран» в PDF — русское слово «таран» (стр. 848) и орф. вариант таран «дерева» (стр. 825)",
    "чим": "одиночное «чим» на стр. 547 («яд чим хьана») — опечатка вм. «чими» (тёплый)",
}

# Выверенные русские переводы для омографов, когда автоматический выбор по заголовку статьи
# даёт косвенный/узкий заголовок (напр. «тар» муз. инструмент встречается в PDF только
# в косвенной форме «тардин» в статьях АККОМПАНЕМЕНТ, ГРИФ, СТРУНА, а «тар» в им. п. в PDF —
# это 4 опечатки OCR от «тир» и «гар»!).
CURATED_PAIR_OVERRIDES = {
    "тар": (
        "дерево",
        "тар (муз. инструмент; в сл. в форме тардин)",
    ),
    "кал": ("корова", "неспелый, зелёный (о плодах)"),
    "кар": ("болячка, короста; околыш", "дело, занятие"),
    "ква": ("чесаться, зудеть (кква хьун)", "есть, находится, имеется (связка)"),
    "квез": ("зачем, к чему (от вуч «что»)", "вам (от куьн «вы»)"),
    "квехъ": ("чему, во что (от вуч «что»)", "вас, за вами (от куьн «вы»)"),
    "кудай": ("жгучий, едкий; сочувствующий", "горящий, горючий"),
    "куз": ("жечься, припекать", "гореть, загораться"),
    "кул": ("веник, метла", "куст; гроздь, кисть; рой"),
    "кун": ("жечь, прижигать, щипать", "гореть"),
    "кур": ("миска, большая чашка", "бадейка, черпак; выстриженный"),
    "куь": ("чем (творит. от вуч «что»)", "ваш"),
    "куьк": ("почём, за сколько (ккуьк ква)", "жирный, тучный, упитанный"),
    "куьн": ("сколько стоит, почём; чего", "вы, вас"),
    "куьни": ("буханка, батон; глоток", "улей"),
    "кана": ("прогрев, выжегши (от ккун «жечь»)", "сгорев (от кун «гореть»)"),
    "пар": ("груз, ноша, вьюк", "пар, испарение"),
    "пек": ("тряпка, ткань, бельё", "шёлк"),
    "пул": ("пол, настил (заимств.)", "деньги"),
    "таб": ("ложь, вымысел", "прочность, выносливость, гибкость"),
    "тай": ("жеребёнок", "пара (один из пары); кипа, тюк; ровня"),
    "тара": ("на дереве (местн. п. от ттар)", "тара, упаковка; родня (гухум-тара)"),
    "тум": ("хвост, курдюк; рукоятка, черенок", "семя, семена"),
    "тумар": ("хвосты; остатки, охвостье", "семена"),
    "тумарин": ("хвостов; остатков (род. п.)", "семенной, семян (род. п.)"),
    "тумуниз": ("хвосту, черенку (дат. п.)", "на семена, на развод (дат. п.)"),
    "тумуникай": ("под хвост, из хвоста (исх. п.)", "из семян (исх. п.)"),
    "тумунин": ("хвостовой, курдючный; черенка", "семенной, семени"),
    "тун": ("класть, вкладывать, сажать; брить", "оставлять, пускать, позволять"),
    "туна": ("положив, вложив, упаковав", "оставив, дав, позволив"),
    "тунвай": ("вложенный, вставленный", "оставленный (напр. под залежь, бороду)"),
    "тунин": ("вкладывания, проводов (род. п.)", "понуждения, оставления (род. п.)"),
    "тур": ("положенный, начинка; повел. «положи»", "сабля; рыболовная сеть (бредень); повел. «оставь»"),
    "турла": ("когда положили / включили", "когда оставили"),
    "чам": ("жених", "прогиб, изгиб (чам гун «погнуться»)"),
    "чан": ("душа, жизнь; милый, дорогой", "чан (большой чан, котёл)"),
    "чара": ("отдельный, другой, чужой, разный", "выход, средство, спасение"),
    "чарарал": ("на игральных картах (от ччар)", "на бумагах, документах (от чар)"),
    "чеб": ("глина", "сами, себя (возвр. местоим.)"),
    "чил": ("земля, почва; пол", "сеть, невод, сетка"),
    "чимиз": ("плотно, битком (ччимиз-ччимиз)", "тепло, в тепле (от чими «тёплый»)"),
    "чин": ("лицо; лицевая сторона, поверхность", "чин, звание; знать (чин лагьайтӀа)"),
    "чина": ("на лице, в лице", "у нас, в наших краях (от чун «мы»)"),
    "чинар": ("лица; страницы; головки сапог", "чинара, платан, серебристый тополь"),
    "чини": ("тайный (ччини авун); лицо (эрг. п.)", "фарфор, фаянс"),
    "чиниз": ("лицу, на лицо (дат. п.)", "к нам (дат. п. от чун «мы»)"),
    "чинни": ("и лицо, и лицевая сторона", "что касается знания (чинни заз ам...)"),
}


def get_pdf():
    if len(sys.argv) > 1:
        return sys.argv[1]
    local = glob.glob(os.path.join(HERE, "*.pdf"))
    if local:
        return local[0]
    path = os.path.join(HERE, "gadzhiev_1950.pdf")
    req = urllib.request.Request(URL, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=120) as r, open(path, "wb") as f:
        f.write(r.read())
    return path


# ---------- нормализация текста и палочки ----------
LAT2CYR = {
    "A": "А", "B": "В", "C": "С", "E": "Е", "H": "Н", "K": "К", "M": "М",
    "O": "О", "P": "Р", "T": "Т", "X": "Х", "Y": "У",
    "a": "а", "c": "с", "e": "е", "o": "о", "p": "р", "x": "х", "y": "у", "k": "к",
}
WORD_FIX_RE = re.compile(r"[A-Za-z\u0400-\u04FF0-9\u04C0]+")


def fix_token(w):
    has_cyr = bool(re.search(r"[\u0400-\u04FF]", w))
    has_lat = bool(re.search(r"[A-Za-z]", w))
    if has_cyr and has_lat:
        out = []
        for i, ch in enumerate(w):
            if ch == "I":
                out.append(PAL)
            elif ch == "l" and i > 0 and w[i - 1] in "кпнтцчгхКПТЦЧГХ":
                out.append(PAL)
            else:
                out.append(LAT2CYR.get(ch, ch))
        w = "".join(out)
    if has_cyr:
        # цифра 1 как палочка после согласных (пIип1, рик1), но НЕ омонимический индекс
        # русских заглавных слов (РАК1, БАК1, ТОК1, рак1 в «см. рак1»)
        if not w[:-1].isupper() and w.lower() not in {"рак1", "бак1", "ток1", "сок1", "лук1"}:
            w = re.sub(r"(?<=[кптцчКПТЦЧ])1(?=[а-яА-Я]|$)", PAL, w)
    return w


def normalize_text(s):
    s = s.replace("\u0406", PAL).replace("\u0456", PAL).replace("\u04CF", PAL)
    return WORD_FIX_RE.sub(lambda m: fix_token(m.group(0)), s)


# ---------- чтение словарных статей с учётом шрифтов ----------
HEAD_START_RE = re.compile(r"^([А-ЯЁ][А-ЯЁ0-9\-\s,]{1,50})$")


def parse_dictionary(pdf_path):
    """
    Читает PDF со стр. 9 («СЛОВАРНЫЕ СТАТЬИ»), учитывая шрифтовую разметку спанов:
    - bold uppercase в начале строки -> новое русское заголовочное слово;
    - bold lowercase -> русские словосочетания-примеры (исключаются из лезгинского корпуса);
    - italic -> русские грамматические пометы (исключаются из лезгинского корпуса);
    - regular -> лезгинский текст переводов и толкований.
    Склеивает переносы слов на концах строк.
    """
    doc = fitz.open(pdf_path)
    entries = []
    cur = None
    started = False

    for pno in range(len(doc)):
        page_num = pno + 1
        if page_num < 9:
            continue
        d = doc[pno].get_text("dict")
        for b in d["blocks"]:
            for l in b.get("lines", []):
                spans = l.get("spans", [])
                if not spans:
                    continue
                raw_line = "".join(s["text"] for s in spans).strip()
                if not raw_line:
                    continue
                if not started:
                    if "СЛОВАРНЫЕ СТАТЬИ" in raw_line:
                        started = True
                    continue
                if "Гаджиев. Русско-лезгинский" in raw_line:
                    continue
                if re.fullmatch(r"[\d\s]+", raw_line):
                    continue

                # Проверяем, начинается ли строка с полужирного ПРОПИСНОГО заголовка статьи
                first_nonempty = next((s for s in spans if s["text"].strip()), None)
                if first_nonempty is None:
                    continue
                f_bold = "Bold" in first_nonempty["font"] or bool(first_nonempty["flags"] & 16)
                f_text = normalize_text(first_nonempty["text"]).strip()
                # Убираем цифровые индексы омонимов: БОР1 -> БОР
                f_clean = re.sub(r"[0-9]+", "", f_text).strip()

                is_new_head = (
                    f_bold
                    and len(f_clean) >= 1
                    and f_clean.upper() == f_clean
                    and bool(re.search(r"[А-ЯЁ]", f_clean))
                    and not f_clean.endswith(".")
                )

                if is_new_head:
                    # Собираем все начальные жирные прописные спаны заголовка
                    head_parts = []
                    idx = 0
                    while idx < len(spans):
                        sp = spans[idx]
                        st = normalize_text(sp["text"])
                        if not st.strip():
                            head_parts.append(" ")
                            idx += 1
                            continue
                        sb = "Bold" in sp["font"] or bool(sp["flags"] & 16)
                        sc = re.sub(r"[0-9]+", "", st).strip()
                        if sb and sc and sc.upper() == sc and re.search(r"[А-ЯЁ]", sc):
                            head_parts.append(sc)
                            idx += 1
                        else:
                            break
                    head = re.sub(r"\s+", " ", "".join(head_parts)).strip(" ,:;")
                    # Склейка разорванного пробелом заголовка типа «ПОСАД КА» -> «ПОСАДКА»
                    if head in {"ПОСАД КА"}:
                        head = head.replace(" ", "")
                    cur = {"head": head.lower(), "page": page_num, "lez_chunks": [], "bold_words": []}
                    entries.append(cur)
                    rem_spans = spans[idx:]
                else:
                    rem_spans = spans

                if cur is None:
                    continue

                # Обрабатываем остальные спаны строки
                lez_line_parts = []
                for sp in rem_spans:
                    st = normalize_text(sp["text"])
                    if not st:
                        continue
                    sb = "Bold" in sp["font"] or bool(sp["flags"] & 16)
                    si = "Italic" in sp["font"] or bool(sp["flags"] & 2)
                    if sb:
                        for bw in re.findall(r"[а-яёА-ЯЁ\u04C0]+", st.lower()):
                            cur["bold_words"].append(bw)
                        lez_line_parts.append(" ; ")
                    elif si:
                        lez_line_parts.append(" ")
                    else:
                        lez_line_parts.append(st)

                chunk = "".join(lez_line_parts).strip()
                if chunk:
                    # Склейка переноса на конце строки: если вторая часть начинается с диграфа (ччин, ттум, ккул),
                    # в словаре это всегда дефисный композит (ттар-кул, кьве-ччин, ччин-ччинал, кьил-ттум) — сохраняем дефис!
                    if (
                        cur["lez_chunks"]
                        and cur["lez_chunks"][-1].endswith("-")
                        and re.search(r"[а-яё\u04C0]-$", cur["lez_chunks"][-1])
                        and re.match(r"^[а-яё\u04C0]", chunk)
                    ):
                        prev_word = re.findall(r"[а-яё\u04C0]+(?=-$)", cur["lez_chunks"][-1])
                        if prev_word and prev_word[-1] in {"кьве", "кьил", "ттар", "ччин", "ччара", "ччан", "мачта", "пальма"}:
                            cur["lez_chunks"][-1] = cur["lez_chunks"][-1] + chunk
                        else:
                            cur["lez_chunks"][-1] = cur["lez_chunks"][-1][:-1] + chunk
                    else:
                        cur["lez_chunks"].append(chunk)

    return entries, len(doc)


# ---------- фильтрация и разбор лезгинских слов ----------
RUS_ONLY_CHARS = set("оыёщэф")


def has_non_lezgi_sign(w):
    """Проверка мягкого/твёрдого знака вне лезгинских диграфов (гь, кь, уь, хь, къ, гъ, хъ, тӀь...)."""
    for m in re.finditer(r"[ьъ]", w):
        if m.start() == 0:
            return True
        prev = w[m.start() - 1]
        if m.group(0) == "ь" and prev not in ("г", "к", "у", "х"):
            return True
        if m.group(0) == "ъ" and prev not in ("г", "к", "х", PAL):
            return True
    return False


def gem_positions(w):
    """Индексы диграфов кк/пп/тт/цц/чч, за которыми НЕ следует ь, ъ или Ӏ."""
    pos = []
    for m in GEM_RE.finditer(w):
        nxt = w[m.end()] if m.end() < len(w) else ""
        if nxt in ("ь", "ъ", PAL):
            continue
        if m.start() > 0 and w[m.start() - 1] == w[m.start()]:
            continue
        pos.append(m.start())
    return pos


def extract_tokens(text):
    for raw in re.findall(r"[а-яёА-ЯЁ\u04C0]+(?:-[а-яёА-ЯЁ\u04C0]+)*", text):
        parts = raw.split("-")
        for p in parts:
            if p and p.islower() and p not in PLAIN_MARKS:
                yield p


def clean_head_for_gloss(head):
    h = re.sub(r"\s+", " ", head).strip(" ,.;:")
    return h


def main():
    pdf_path = get_pdf()
    entries, npages = parse_dictionary(pdf_path)
    print(f"PDF: {os.path.basename(pdf_path)}, страниц: {npages}, статей: {len(entries)}")

    # Русский лексикон (заголовочные слова + полужирные русские примеры)
    russian_heads = set()
    for e in entries:
        for h in re.split(r"[,\s]+", e["head"]):
            if h:
                russian_heads.add(h)

    # Основы русских заимствований с двойными согласными (аппарат-, групп-, оккупац-, оперетт- и т.д.)
    rus_gem_stems = set()
    for rh in russian_heads:
        if GEM_RE.search(rh) and len(rh) >= 4:
            stem = rh.rstrip("аяоеыийьую")
            if len(stem) >= 4 and GEM_RE.search(stem):
                rus_gem_stems.add(stem)

    # Собираем лезгинский корпус с весом позиции:
    # direct_trans[word][head] = минимальная длина сегмента прямого перевода (вне скобок)
    # all_occ[word][head] = страницы всех вхождений (включая скобки и примеры)
    direct_trans = defaultdict(lambda: defaultdict(set))
    seglen = {}
    all_occ = defaultdict(lambda: defaultdict(set))
    word_freq = Counter()

    for e in entries:
        head = clean_head_for_gloss(e["head"])
        page = e["page"]
        lez_text = " ".join(e["lez_chunks"])
        if not lez_text:
            continue

        # Все вхождения в обычном шрифте
        for tk in extract_tokens(lez_text):
            all_occ[tk][head].add(page)
            word_freq[tk] += 1

        # Прямые переводы: текст вне скобок, разбитый по номерам значений и «;» / «,»
        no_paren = re.sub(r"\([^)]*\)", " ", lez_text)
        # Убираем фразеологический блок после ♦ для чистоты главных значений
        main_part = no_paren.split("♦")[0]
        for clause in re.split(r"(?:\b\d+\.)|[;.]", main_part):
            for syn in clause.split(","):
                tks = list(extract_tokens(syn))
                if not tks:
                    continue
                for tk in tks:
                    direct_trans[tk][head].add(page)
                    key = (tk, head)
                    if len(tks) < seglen.get(key, 999):
                        seglen[key] = len(tks)

    def best_glosses(word, limit=4):
        src = direct_trans.get(word) or all_occ.get(word, {})
        if not src:
            return []
        ranked = sorted(
            src.keys(),
            key=lambda h: (
                seglen.get((word, h), 50),
                0 if h != word else 9,  # избегаем тавтологии, когда заголовок = русскому омониму
                min(src[h]),
                h,
            ),
        )
        best_len = seglen.get((word, ranked[0]), 50)
        # Если есть точные однословные переводы, берём однословные и двусловные
        cutoff = max(best_len, 2) if best_len <= 2 else best_len
        out = []
        for h in ranked:
            if seglen.get((word, h), 50) > cutoff and len(out) >= 2:
                continue
            for part in re.split(r",\s*", h):
                part = part.strip()
                if part and part != word and part not in out:
                    out.append(part)
                    if len(out) >= limit:
                        return out
        return out[:limit]

    ambiguous = {}

    def add_ambiguous(w, reason, pages):
        rec = ambiguous.setdefault(w, {"reasons": set(), "pages": set(), "count": word_freq[w]})
        rec["reasons"].add(reason)
        rec["pages"].update(pages)

    initial_words = {}
    medial_words = {}

    for w in sorted(all_occ.keys()):
        if not GEM_RE.search(w):
            continue
        pages = set().union(*all_occ[w].values())

        # 1. Исключаем сочетания с абруптивом и диграфами: ккӀ, ппӀ, ттӀ, ццӀ, ччӀ, ккъ, ккь
        gp = gem_positions(w)
        if not gp:
            continue

        # 2. Проверенные опечатки OCR
        if w in OCR_TYPOS:
            add_ambiguous(w, OCR_TYPOS[w], pages)
            continue

        # 3. Арабские/тюркские геминаты
        if w in ARAB_TURK_GEMINATES:
            add_ambiguous(w, ARAB_TURK_GEMINATES[w], pages)
            continue

        # 4. Точное совпадение с русским заголовочным словом (аппарат, группа, оперетта, атташе...)
        if w in russian_heads:
            continue

        # 5. Русские буквы (о, ы, ё, щ, э, ф) или ь/ъ вне лезгинских диграфов
        if any(ch in RUS_ONLY_CHARS for ch in w) or has_non_lezgi_sign(w):
            add_ambiguous(w, "русское слово/заимствование (буквы о/ы/ё/щ/э/ф или ь/ъ вне диграфов)", pages)
            continue

        # 6. Лезгинские словоформы русских заимствований (аппаратдин, группайриз, аттестациядин...)
        if any(w.startswith(st) for st in rus_gem_stems):
            add_ambiguous(w, "словоформа русского заимствования с сохранением удвоения", pages)
            continue

        # 7. Гемината на самом конце слова (ватт, грипп, групп...)
        if re.search(r"(?:кк|пп|тт|цц|чч)$", w):
            add_ambiguous(w, "удвоение на конце слова (русское/иноязычное заимствование)", pages)
            continue

        if gp[0] == 0:
            initial_words[w] = pages
        else:
            medial_words[w] = pages

    # ---------- Поиск пар омографов ----------
    unasp_initial = {}
    homographs = {}

    for pre, pages in sorted(initial_words.items()):
        mod = pre[1:]  # современное написание без одной начальной буквы
        gl_unasp = best_glosses(pre, limit=4)

        # Проверяем, существует ли в корпусе подлинное придыхательное слово с одиночной начальной буквой
        has_single_in_corpus = mod in all_occ
        is_false_single = mod in FALSE_ASPIRATED_SINGLES

        # Особый случай: «тар» (муз. инструмент) в словаре 1950 г. встретился в форме род. п. «тардин»
        # (стр. 14, 149, 835), тогда как 4 вхождения «тар» в им. п. — опечатки OCR от «тир»/«гар».
        has_true_pair = False
        if mod == "тар" and "тардин" in all_occ:
            has_true_pair = True
        elif has_single_in_corpus and not is_false_single:
            # Исключаем чисто русские слова, попавшие без жирного шрифта (напр. «камни», «тара»?),
            # если для них нет проверенной лезгинской пары
            if mod in russian_heads and mod not in CURATED_PAIR_OVERRIDES and mod not in direct_trans:
                add_ambiguous(
                    pre,
                    f"одиночная форма «{mod}» совпадает с русским словом и требует проверки",
                    pages,
                )
            else:
                has_true_pair = True
        elif has_single_in_corpus and is_false_single:
            add_ambiguous(
                pre,
                f"колебание орфографии в сл. 1950 г. ({pre} / {mod}): {FALSE_ASPIRATED_SINGLES[mod]}",
                pages | set().union(*all_occ[mod].values()),
            )

        if mod in CURATED_PAIR_OVERRIDES:
            g_unasp_str, g_asp_str = CURATED_PAIR_OVERRIDES[mod]
            gl_unasp_list = [x.strip() for x in g_unasp_str.split(",")][:4]
        else:
            gl_unasp_list = gl_unasp or [clean_head_for_gloss(next(iter(all_occ[pre])))]
            g_unasp_str = ", ".join(gl_unasp_list)
            g_asp_str = ", ".join(best_glosses(mod, limit=4))

        unasp_initial[mod] = {
            "pre1962": pre,
            "glosses": gl_unasp_list if not gl_unasp else gl_unasp,
            "has_aspirated_pair": has_true_pair,
            "pages": sorted(pages),
        }
        # Если для главной леммы есть выверенный глосс — ставим его первым, чтобы не было шума
        if mod in CURATED_PAIR_OVERRIDES:
            unasp_initial[mod]["glosses"] = [
                x.strip() for x in re.split(r"[;,]", CURATED_PAIR_OVERRIDES[mod][0]) if x.strip()
            ][:4]

        if has_true_pair:
            homographs[mod] = [
                {"gloss": g_unasp_str, "pre1962": pre, "aspirated": False},
                {"gloss": g_asp_str, "pre1962": mod, "aspirated": True},
            ]

    # ---------- Срединные непридыхательные ----------
    unasp_medial = {}
    for pre, pages in sorted(medial_words.items()):
        pos = gem_positions(pre)[0]
        mod = pre[:pos] + pre[pos + 1 :]
        gl = best_glosses(pre, limit=4) or [clean_head_for_gloss(next(iter(all_occ[pre])))]
        has_pair = (mod in all_occ) and (mod not in russian_heads)
        # Отмечаем в ambiguous слова, где в самом словаре 1950 г. чаще пишется одиночная буква
        # (напр. паччагь 2 раза vs пачагь 50+ раз, гаттун 1 раз в скобках при гатун)
        if mod in all_occ and word_freq[mod] >= word_freq[pre]:
            add_ambiguous(
                pre,
                f"срединное удвоение варьируется с одиночным написанием в сл. 1950 г. ({pre}: {word_freq[pre]}, {mod}: {word_freq[mod]})",
                pages,
            )
        unasp_medial[mod] = {
            "pre1962": pre,
            "glosses": gl,
            "has_aspirated_pair": False,  # в срединной позиции это варианты одного корня (гатун/гаттун, пачагь/паччагь)
            "pages": sorted(pages),
        }

    # ---------- Сохранение JSON ----------
    def save_json(filename, data):
        with open(os.path.join(HERE, filename), "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)

    amb_json = {
        k: {
            "count_in_dict": v["count"],
            "reasons": sorted(v["reasons"]),
            "pages": sorted(v["pages"])[:15],
        }
        for k, v in sorted(ambiguous.items())
    }

    save_json("homographs_for_transcriber.json", dict(sorted(homographs.items())))
    save_json("unaspirated_initial.json", dict(sorted(unasp_initial.items())))
    save_json("unaspirated_medial.json", dict(sorted(unasp_medial.items())))
    save_json("ambiguous_geminates.json", amb_json)

    # ---------- Отчёт самопроверки ----------
    print("\n================ САМОПРОВЕРКА ================")
    by_dg = Counter(v["pre1962"][:2] for v in unasp_initial.values())
    print(f"Всего уникальных лезгинских слов с начальным удвоением: {len(unasp_initial)}")
    for dg in DIGRAPHS:
        print(f"  {dg}: {by_dg.get(dg, 0)}")
    print(f"Чистых пар-омографов (homographs_for_transcriber.json): {len(homographs)}")
    print(f"Слов со срединным удвоением (unaspirated_medial.json):  {len(unasp_medial)}")
    print(f"Записей в логе проверки (ambiguous_geminates.json):     {len(amb_json)}")

    print("\nПроверка 10 контрольных пар:")
    for mod, pre in CONTROL:
        in_init = mod in unasp_initial and unasp_initial[mod]["pre1962"] == pre
        in_hom = mod in homographs
        note = ""
        if mod == "це":
            note = " -> В словаре 1950 г. диграф «цц» не используется вообще (0 вхождений в PDF и HTML-зеркале; оба слова записаны «це»)"
        elif mod == "пер":
            note = " -> «ппер» (лопата) ЕСТЬ, но слово «пер» в словаре 1950 г. отсутствует (в т.ч. в косвенных формах)"
        print(
            f"  {mod}/{pre}: непридых.={'ДА' if in_init else 'НЕТ'}, "
            f"пара-омограф={'ДА' if in_hom else 'НЕТ'}{note}"
        )

    print("\n--- 30 случайных записей из unaspirated_initial.json ---")
    rnd = random.Random(42)
    sample_keys = rnd.sample(sorted(unasp_initial.keys()), min(30, len(unasp_initial)))
    print(json.dumps({k: unasp_initial[k] for k in sample_keys}, ensure_ascii=False, indent=2))

    print("\n--- Все записи из homographs_for_transcriber.json ---")
    print(json.dumps(dict(sorted(homographs.items())), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
