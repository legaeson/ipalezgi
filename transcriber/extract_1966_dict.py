#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Извлечение фонетических помет придыхания ([кк/пп/тт/цц/чч] и [кh/пh/тh/цh/чh])
из «Лезгинско-русского словаря» Б. Б. Талибова и М. М. Гаджиева (1966)
и его расширенного HTML-зеркала на alpania-mez.ucoz.org (редакция А-М 2015).

Запуск:
  python extract_1966_dict.py

Источники:
  1) PDF: https://www.lezgichal.ru/sites/default/files/media/Лезгинско-русский словарь.pdf
     (кэшируется локально как «Лезгинско-русский словарь.pdf»).
  2) HTML-зеркало: https://alpania-mez.ucoz.org/dir/lezginskie_slovari/lezginsko_russkij_slovar/1-1-0-688
     (страницы букв кэшируются в «.cache_alpania_1966/»).

Выходные файлы (UTF-8, ensure_ascii=False, indent=2):
  - unaspirated_initial_1966.json
  - aspirated_explicit_1966.json
  - medial_annotations_1966.json
  - homographs_1966.json
  - ambiguous_1966.json
  - homographs_merged_1950_1966.json (при наличии файлов 1950 г.)
  - unaspirated_initial_merged.json   (при наличии файлов 1950 г.)
  - conflicts_1950_vs_1966.json       (при наличии файлов 1950 г.)
"""

import html as html_lib
import json
import os
import random
import re
import time
import urllib.error
import urllib.request
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed

import fitz  # pymupdf

HERE = os.path.dirname(os.path.abspath(__file__))

PDF_URL = (
    "https://www.lezgichal.ru/sites/default/files/media/"
    "%D0%9B%D0%B5%D0%B7%D0%B3%D0%B8%D0%BD%D1%81%D0%BA%D0%BE-%D1%80%D1%83%D1%81"
    "%D1%81%D0%BA%D0%B8%D0%B9%20%D1%81%D0%BB%D0%BE%D0%B2%D0%B0%D1%80%D1%8C.pdf"
)
PDF_LOCAL = os.path.join(HERE, "Лезгинско-русский словарь.pdf")

MIRROR_BASE = "https://alpania-mez.ucoz.org"
MIRROR_TOC_PATH = "/dir/lezginskie_slovari/lezginsko_russkij_slovar/1-1-0-688"
CACHE_DIR = os.path.join(HERE, ".cache_alpania_1966")

UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/124.0 Safari/537.36"
)

PAL = "\u04C0"  # Ӏ (U+04C0)
CONSONANTS_5 = ("к", "п", "т", "ц", "ч")
DIGRAPHS_UNASP = ("кк", "пп", "тт", "цц", "чч")
GEM_RE = re.compile(r"(?:кк|пп|тт|цц|чч)")
H_ANNOT_RE = re.compile(r"(?:[кптцч][hʰ])")

CONTROL_WORDS = [
    "пака", "пакаман", "пара", "пар", "папах", "паб", "тар", "чил", "це", "цур",
    "пер", "кал", "кар", "тай", "тум", "тун", "тур", "чам", "чан", "чеб", "чин",
]

RUS_ONLY_CHARS = set("оыёщэф")
RUS_LOANS = {
    "аппарат", "группа", "класс", "коллектив", "коммунизм", "масса", "металл",
    "пассивный", "программа", "процесс", "суффикс", "эффект",
}
ARAB_TURK_GEMINATES = {"гьатта", "иттифакь", "муддат"}

SHORT_MARKS_RE = re.compile(
    r"^(?:(?:сущ\.|прил\.|нареч\.|гл\.|мест\.|числ\.|союз\b|предл\.|частица\b|"
    r"межд\.|вводн\.?\s*сл\.|диал\.|уст\.|разг\.|прост\.|книжн\.|поэт\.|"
    r"перен\.|прям\.|бот\.|зоол\.|анат\.|мед\.|тех\.|спец\.|муз\.|карт\.|"
    r"полит\.|мат\.|физ\.|хим\.|ист\.|рел\.|лингв\.|ирон\.|шутл\.|презр\.|"
    r"грам\.|ср\.|мн\.|только\s+мн\.|в\s+разн\.\s*зн\.|одобр\.|неод\.|собир\.)\s*[,;:]?\s*)+"
)


# ---------- нормализация ----------
LAT2CYR = {
    "A": "А", "B": "В", "C": "С", "E": "Е", "H": "Н", "K": "К", "M": "М",
    "O": "О", "P": "Р", "T": "Т", "X": "Х", "Y": "У",
    "a": "а", "c": "с", "e": "е", "o": "о", "p": "р", "x": "х", "y": "у", "k": "к",
}
ROMAN_TOKENS = {"I", "II", "III", "IV", "V", "VI"}
WORD_FIX_RE = re.compile(r"[A-Za-z\u0400-\u04FF0-9\u04C0]+")


def fix_cyr_token(w, keep_h=False):
    if w in ROMAN_TOKENS:
        return w
    has_cyr = bool(re.search(r"[\u0400-\u04FF]", w))
    has_lat = bool(re.search(r"[A-Za-z]", w))
    if has_cyr and has_lat:
        out = []
        for i, ch in enumerate(w):
            if ch == "I":
                out.append(PAL)
            elif ch == "l" and i > 0 and w[i - 1] in "кпнтцчгхКПТЦЧГХ":
                out.append(PAL)
            elif keep_h and ch in ("h", "ʰ"):
                out.append("h")
            else:
                out.append(LAT2CYR.get(ch, ch))
        w = "".join(out)
    if has_cyr:
        w = re.sub(r"(?<=[кптцчгхКПТЦЧГХ])1(?=[а-яА-Я]|$)", PAL, w)
    return w


def normalize_lez(s, keep_h=False):
    if not s:
        return ""
    s = s.replace("\u0406", PAL).replace("\u0456", PAL).replace("\u04CF", PAL)
    if keep_h:
        s = s.replace("ʰ", "h")
    s = WORD_FIX_RE.sub(lambda m: fix_cyr_token(m.group(0), keep_h=keep_h), s)
    return re.sub(r"\s+", " ", s).strip()


def has_non_lezgi_sign(w):
    for m in re.finditer(r"[ьъ]", w):
        if m.start() == 0:
            return True
        prev = w[m.start() - 1]
        if m.group(0) == "ь" and prev not in ("г", "к", "у", "х"):
            return True
        if m.group(0) == "ъ" and prev not in ("г", "к", "х", PAL):
            return True
    return False


def is_non_assimilated_russian(lemma, glosses, phon):
    """Отсеивает русские заимствования (класс, группа, аппарат, тариф),
    сохраняя лезгинские диалектные варианты с 'ы'/'о' и явной пометой [..h..]."""
    if lemma in RUS_LOANS:
        return True
    if any(ch in "ёщэ" for ch in lemma) or has_non_lezgi_sign(lemma):
        return True
    if any(ch in "оыф" for ch in lemma):
        is_dial_ref = any(g.startswith("см.") for g in glosses)
        if not is_dial_ref and not H_ANNOT_RE.search(phon):
            return True
    return False


def gem_positions(w):
    """Позиции кк/пп/тт/цц/чч, за которыми НЕ идут ь, ъ или Ӏ."""
    pos = []
    for m in GEM_RE.finditer(w):
        nxt = w[m.end()] if m.end() < len(w) else ""
        if nxt in ("ь", "ъ", PAL):
            continue
        if m.start() > 0 and w[m.start() - 1] == w[m.start()]:
            continue
        pos.append(m.start())
    return pos


def h_positions(w):
    """Позиции кh/пh/тh/цh/чh."""
    return [m.start() for m in H_ANNOT_RE.finditer(w)]


def is_phonetic_bracket(raw_br):
    """Отличает фонетические пометы [ппар], [пhапhах] от этимологических [фарс, тюрк, диал., уст.]."""
    norm = normalize_lez(raw_br, keep_h=True).lower()
    if any(tag in norm for tag in ("фарс", "тюрк", "араб", "диал", "уст", "перс", "груз", "азерб", "рус")):
        return False
    # Должна содержать хотя бы одно лезгинское слово/фонетическую запись
    if GEM_RE.search(norm) or H_ANNOT_RE.search(norm):
        return True
    # Прочие фонетические (например, долгота [таа], [таа-ки], [аккур])
    if re.fullmatch(r"[а-яё\u04C0h\-,\s]+", norm):
        return True
    return False


def shorten_gloss(raw_gloss, limit=4):
    """Очищает русский перевод от примеров, ссылок, нумерации и сокращений, оставляя 2-4 главных значения."""
    if not raw_gloss:
        return []
    txt = re.sub(r"\s+", " ", raw_gloss.replace("\u00ad", "")).strip()
    # Отсекаем блок фразеологизмов (♦, ◊, ||, Ø) и примеры после ':'
    txt = re.split(r"(?:♦|◊|\|\||Ø|:)", txt)[0].strip()
    # Если это отсылка «см. ...», сохраняем её компактно
    m_ref = re.match(r"^(?:см\.(?:\s*тж\.)?|ср\.|акт\.|местн\.|мн\.|целев\.|повел\.|прош\.|прич\.|дат\.)[^\n;]{0,60}", txt)
    if m_ref and len(txt) < 65:
        ref_clean = re.sub(r"\s+", " ", m_ref.group(0)).strip(" .;,")
        return [ref_clean] if ref_clean else []

    # Убираем пояснения и пометы в скобках вроде (в разн. зн.), (прост.), (деревянный замок...)
    txt = re.sub(r"\([^)]{0,220}\)", " ", txt)
    # Убираем нумерацию значений 1. / 1) / а)
    txt = re.sub(r"(?:^|\s)(?:\d+[.)]|[а-д]\))\s*", " ; ", txt)
    txt = re.sub(r"\s+", " ", txt).strip(" ;,.")

    out = []
    for chunk in re.split(r"[;,]", txt):
        c = SHORT_MARKS_RE.sub("", chunk.strip()).strip(" .;,—–-")
        c = re.sub(r"^\d+[.)]\s*", "", c).strip()
        if not c or len(c) <= 1:
            continue
        # Отбрасываем хвосты «см. тж. ...»
        if re.match(r"^(?:см\.|ср\.)", c):
            if not out:
                out.append(c)
            continue
        if len(c) > 45 and " — " in c:
            c = c.split(" — ")[0].strip()
        if c and c not in out:
            out.append(c)
        if len(out) >= limit:
            break
    return out[:limit]


# ---------- Источник 1: скачивание и парсинг PDF 1966 г. ----------
def ensure_pdf():
    if os.path.exists(PDF_LOCAL) and os.path.getsize(PDF_LOCAL) > 1_000_000:
        return PDF_LOCAL
    print("Скачивание PDF словаря Талибова–Гаджиева (1966)...")
    req = urllib.request.Request(PDF_URL, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=120) as r, open(PDF_LOCAL, "wb") as f:
        f.write(r.read())
    return PDF_LOCAL


def parse_pdf_1966(pdf_path):
    """
    Парсинг PDF 1966 г. по координатам и шрифтам PyMuPDF:
    в Lezgi-Urus Gafalag v0.93 каждая новая статья начинается с выступом x0 >= 36.0
    (строки переноса внутри статьи имеют x0 ~ 26..27) и с полужирной леммы.
    """
    doc = fitz.open(pdf_path)
    entries = []
    cur = None

    for pno in range(1, len(doc)):  # со 2-й страницы (стр. 1 — титульный лист)
        page_num = pno + 1
        d = doc[pno].get_text("dict")
        for b in d["blocks"]:
            for l in b.get("lines", []):
                spans = l.get("spans", [])
                if not spans:
                    continue
                line_raw = "".join(s["text"] for s in spans).strip()
                if not line_raw or line_raw.startswith("Lezgi-Urus Gafalag") or re.fullmatch(r"\d+", line_raw):
                    continue

                x0 = l["bbox"][0]
                first = next((s for s in spans if s["text"].strip()), None)
                if first is None:
                    continue
                f_bold = "Bold" in first["font"] or bool(first["flags"] & 16)
                f_txt = normalize_lez(first["text"])

                # Новая словарная статья всегда начинается с красной строки (выступ x0 >= 36) и с жирной леммы
                # Иногда в одном спане с леммой идёт помета в скобках: «акур [аккур]»
                m_head = re.match(r"^([а-яё\u04C0][а-яё\u04C0\-]{0,35})(?:\s+(I{1,3}))?(?:\s+(\[[^\]]+\]))?$", f_txt)
                if x0 >= 36.0 and f_bold and m_head:
                    lemma = m_head.group(1)
                    hom_idx = m_head.group(2) or ""
                    inline_br = m_head.group(3) or ""
                    cur = {
                        "lemma": lemma,
                        "hom_idx": hom_idx,
                        "gloss_raw_parts": [inline_br + " "] if inline_br else [],
                        "full_raw": line_raw,
                        "page": page_num,
                    }
                    entries.append(cur)
                    parse_spans = spans[spans.index(first) + 1 :]
                else:
                    if cur is None:
                        continue
                    cur["full_raw"] += " " + line_raw
                    parse_spans = spans

                for sp in parse_spans:
                    sp_txt = sp["text"]
                    is_b = "Bold" in sp["font"] or bool(sp["flags"] & 16)
                    if not is_b:
                        cur["gloss_raw_parts"].append(sp_txt)
                    else:
                        if "[" in sp_txt or "]" in sp_txt:
                            cur["gloss_raw_parts"].append(sp_txt)
                        elif not cur["gloss_raw_parts"] and re.fullmatch(r"\s*I{1,3}\s*", sp_txt):
                            cur["hom_idx"] = sp_txt.strip()
                        else:
                            cur["gloss_raw_parts"].append(" || ")

    cleaned = []
    for e in entries:
        body = re.sub(r"\s+", " ", "".join(e["gloss_raw_parts"])).strip()
        if not e["hom_idx"]:
            m_rom = re.match(r"^(I{1,3})\b\s*(.*)$", body)
            if m_rom:
                e["hom_idx"] = m_rom.group(1)
                body = m_rom.group(2)

        # Фонетическая помета самой леммы — только в самом начале тела (до «||», «см.», «от », и до длинного русского текста)
        head_zone = re.split(r"(?:\|\||;)", body, maxsplit=1)[0]
        phon = ""
        inferred_from_base = False
        m_direct = re.match(r"^\s*\[([^\]]+)\]", head_zone)
        if m_direct and is_phonetic_bracket(m_direct.group(1)):
            phon = normalize_lez(m_direct.group(1), keep_h=True).lower()
        else:
            # Проверяем отсылку к непридыхательному корню: «прош. вр. от кун [ккун]»
            m_inf = re.search(r"\bот\s+([а-яё\u04C0]+)(?:\s+I{1,3})?(?:,\s*I{1,3})?\s*\[([^\]]+)\]", head_zone)
            if m_inf and is_phonetic_bracket(m_inf.group(2)):
                base_phon = normalize_lez(m_inf.group(2), keep_h=True).lower().split()[0]
                gps = gem_positions(base_phon)
                if gps and gps[0] == 0 and e["lemma"].startswith(base_phon[0]):
                    phon = e["lemma"][0] + e["lemma"]
                    inferred_from_base = True

        body_no_phon = re.sub(r"\[[^\]]+\]", " ", body)
        body_no_gram = re.sub(r"^\s*\([^\)]*\)\s*", "", body_no_phon).strip()
        glosses = shorten_gloss(body_no_gram)
        if not glosses:
            # Фолбэк для случаев вроде «акур [аккур] прич. прош. вр. от акун» или «калар [ккалар] только мн. калар (...)»
            fb = re.sub(r"^.*?(?:\[[^\]]+\]|\bI{1,3}\b)\s*", "", e["full_raw"]).strip()
            glosses = shorten_gloss(fb) or [re.sub(r"\s+", " ", fb)[:60].strip(" .;,")]
        cleaned.append({
            "lemma": e["lemma"],
            "hom_idx": e["hom_idx"],
            "phonetic": phon,
            "inferred_from_base": inferred_from_base,
            "glosses": glosses,
            "raw_snippet": e["full_raw"][:180],
            "page": e["page"],
            "source": "1966_pdf",
        })
    return cleaned


# ---------- Источник 2: скачивание и парсинг HTML-зеркала alpania-mez.ucoz.org ----------
def fetch_url(url, retries=3):
    for attempt in range(retries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=25) as r:
                return r.read().decode("utf-8", errors="replace")
        except Exception:
            if attempt == retries - 1:
                raise
            time.sleep(0.8 * (attempt + 1))


def cached_fetch(path):
    os.makedirs(CACHE_DIR, exist_ok=True)
    slug = re.sub(r"[^A-Za-z0-9_\-]", "_", path.strip("/"))
    cpath = os.path.join(CACHE_DIR, slug + ".html")
    if os.path.exists(cpath) and os.path.getsize(cpath) > 500:
        with open(cpath, "r", encoding="utf-8") as f:
            return f.read()
    html = fetch_url(MIRROR_BASE + path)
    with open(cpath, "w", encoding="utf-8") as f:
        f.write(html)
    return html


def discover_mirror_pages():
    toc_html = cached_fetch(MIRROR_TOC_PATH)
    # Ищем ссылки на разделы букв (рядом с алфавитным списком, исключая заглушки <span style="color: #aabbcc;">Кh</span>)
    letter_paths = []
    for href in re.findall(r'href="(/dir/1-1-0-\d+)"', toc_html):
        if href == "/dir/1-1-0-688" or href == "/dir/1-1-0-1016":
            continue
        if href not in letter_paths:
            letter_paths.append(href)

    # Сначала загрузим первые страницы всех букв, чтобы узнать всю пагинацию
    all_pages = list(letter_paths)
    seen = set(all_pages)

    with ThreadPoolExecutor(max_workers=6) as ex:
        futs = {ex.submit(cached_fetch, p): p for p in letter_paths}
        for fut in as_completed(futs):
            html = fut.result()
            # Блок пагинации начинается со слова «Страницы:»
            m_pag = re.search(r"Страницы:\s*(.*?)(?:</div>|</p>|<hr)", html, re.S)
            if m_pag:
                for sub in re.findall(r'href="(/dir/1-1-0-\d+)"', m_pag.group(1)):
                    if sub not in seen:
                        seen.add(sub)
                        all_pages.append(sub)

    # Загружаем остальные страницы пагинации
    to_fetch = [p for p in all_pages if p not in set(letter_paths)]
    if to_fetch:
        with ThreadPoolExecutor(max_workers=6) as ex:
            futs = [ex.submit(cached_fetch, p) for p in to_fetch]
            for fut in as_completed(futs):
                fut.result()

    return sorted(all_pages, key=lambda x: int(x.rsplit("-", 1)[-1])), toc_html


def parse_mirror_html(all_pages):
    entries = []
    for path in all_pages:
        html = cached_fetch(path)
        # Убираем служебный блок до заголовка и после пагинации
        body_m = re.search(r"(<p>\s*<b>.*?)Страницы:", html, re.S)
        chunk = body_m.group(1) if body_m else html
        for p_html in re.findall(r"<p[^>]*>(.*?)</p>", chunk, re.S | re.I):
            if "<b>" not in p_html:
                continue
            # Первое <b>...</b> — лемма (внутри может быть <sup>I</sup> / <sup>II</sup>)
            m_head = re.match(r"^\s*<b>(.*?)</b>\s*(.*)$", p_html, re.S)
            if not m_head:
                continue
            head_inner = html_lib.unescape(m_head.group(1))
            hom_idx = ""
            m_sup = re.search(r"<sup>\s*(I{1,4})\s*</sup>", head_inner, re.I)
            if m_sup:
                hom_idx = m_sup.group(1).upper()
                head_inner = re.sub(r"<sup>.*?</sup>", "", head_inner, flags=re.S)
            lemma_raw = re.sub(r"<[^>]+>", "", head_inner).strip()
            if not hom_idx:
                m_tail_rom = re.match(r"^(.+?)\s+(I{1,4})$", lemma_raw)
                if m_tail_rom:
                    lemma_raw = m_tail_rom.group(1).strip()
                    hom_idx = m_tail_rom.group(2)
            lemma = normalize_lez(lemma_raw).lower()
            if not lemma or not re.match(r"^[а-яё\u04C0][а-яё\u04C0\-]*$", lemma):
                continue

            rest_html = m_head.group(2)
            # Убираем теги в текст, сохраняя структуру [..] и разделитель —
            rest_plain = re.sub(r"<[^>]+>", "", html_lib.unescape(rest_html))
            rest_plain = re.sub(r"\s+", " ", rest_plain).strip()

            if not hom_idx:
                m_rom = re.match(r"^(I{1,4})\b\s*(.*)$", rest_plain)
                if m_rom:
                    hom_idx = m_rom.group(1)
                    rest_plain = m_rom.group(2)

            # Ищем фонетическую помету [...] ТОЛЬКО в заголовке до первого '—' / ':' (никогда в примерах!)
            pre_head = re.split(r"(?:—|:)", rest_plain, maxsplit=1)[0]
            phon = ""
            inferred_from_base = False
            for m_br in re.finditer(r"\[([^\]]+)\]", pre_head):
                cand = m_br.group(1).strip()
                if is_phonetic_bracket(cand):
                    phon = normalize_lez(cand, keep_h=True).lower()
                    break

            # Перевод: снимаем начальные [...] и (...) (грамматические пометы и скобки), затем ведущее '—'
            trans_zone = re.sub(r"^(?:\s*(?:\[[^\]]*\]|\([^\)]*\)|I{1,4}\b))*\s*", "", rest_plain)
            trans_zone = re.sub(r"^[—–\-:\s]+", "", trans_zone).strip()

            if not phon:
                m_inf = re.search(r"\bот\s+([а-яё\u04C0]+)(?:\s+I{1,4})?(?:,\s*I{1,4})?\s*\[([^\]]+)\]", trans_zone.split(":")[0])
                if m_inf and is_phonetic_bracket(m_inf.group(2)):
                    base_phon = normalize_lez(m_inf.group(2), keep_h=True).lower().split()[0]
                    gps = gem_positions(base_phon)
                    if gps and gps[0] == 0 and lemma.startswith(base_phon[0]):
                        phon = lemma[0] + lemma
                        inferred_from_base = True

            glosses = shorten_gloss(trans_zone)

            entries.append({
                "lemma": lemma,
                "hom_idx": hom_idx,
                "phonetic": phon,
                "inferred_from_base": inferred_from_base,
                "glosses": glosses,
                "raw_snippet": (lemma + (" " + hom_idx if hom_idx else "") + " " + rest_plain)[:180],
                "page": path,
                "source": "1966_mirror",
            })
    return entries


# ---------- Основная логика классификации, фильтрации и слияния ----------
def classify_and_export(pdf_entries, mirror_entries, toc_html):
    # Объединяем статьи зеркала и PDF, избегая дублирования идентичных статей
    # Ключ группировки: (lemma, phonetic, tuple(glosses[:2]))
    combined = []
    seen_mirror = defaultdict(list)

    for me in mirror_entries:
        seen_mirror[(me["lemma"], me["phonetic"])].append(me)
        combined.append(me)

    # Помечаем совпадение с PDF или добавляем недостающие статьи из PDF
    pdf_matched = 0
    for pe in pdf_entries:
        key = (pe["lemma"], pe["phonetic"])
        if key in seen_mirror:
            for me in seen_mirror[key]:
                me["source"] = "1966_both"
            pdf_matched += 1
        else:
            # Проверяем, нет ли в зеркале той же леммы с похожим глоссом (где в PDF была помета, а в зеркале нет или наоборот)
            same_lemma = [me for me in mirror_entries if me["lemma"] == pe["lemma"] and me["phonetic"] == pe["phonetic"]]
            if not same_lemma and pe["phonetic"]:
                combined.append(pe)

    # Группируем все статьи по лемме
    by_lemma = defaultdict(list)
    for e in combined:
        by_lemma[e["lemma"]].append(e)

    unaspirated_initial = {}
    aspirated_explicit = {}
    medial_annotations = {}
    homographs = {}
    ambiguous = {}

    def add_amb(word, reason, snippet, src):
        rec = ambiguous.setdefault(word, {"reasons": [], "examples": [], "sources": set()})
        if reason not in rec["reasons"]:
            rec["reasons"].append(reason)
        if snippet and len(rec["examples"]) < 3 and snippet not in rec["examples"]:
            rec["examples"].append(snippet)
        rec["sources"].add(src)

    # Сначала фильтруем и раскладываем все статьи с явными фонетическими пометами [...]
    for lemma, art_list in sorted(by_lemma.items()):
        for art in art_list:
            phon = art["phonetic"]
            if not phon:
                continue
            glosses = art["glosses"]
            src = art["source"]

            # В фонетической скобке берём первое слово (или всю фразу без пробела, если дефисное)
            phon_head = phon.split()[0].strip(",.;:")

            # Отсев: только долгота гласных (та [таа], та-ки [таа-ки]) без кк/пп/тт/цц/чч и h
            if not GEM_RE.search(phon_head) and not H_ANNOT_RE.search(phon_head):
                add_amb(lemma, f"фонетическая помета долготы гласной [{phon}], не придыхание", art["raw_snippet"], src)
                continue

            # Отсев: неассимилированные русские заимствования
            if is_non_assimilated_russian(lemma, glosses, phon_head):
                add_amb(lemma, f"русское слово/заимствование с пометой [{phon}]", art["raw_snippet"], src)
                continue

            # Отсев: арабские/тюркские геминаты
            if lemma in ARAB_TURK_GEMINATES:
                add_amb(lemma, f"араб./тюрк. гемината [{phon}]", art["raw_snippet"], src)
                continue

            # Проверяем абруптив/диграф после двойной согласной: ккӀ, ккъ, ккь
            gps = gem_positions(phon_head)
            hps = h_positions(phon_head)

            if GEM_RE.search(phon_head) and not gps and not hps:
                add_amb(lemma, f"сочетание с абруптивом/диграфом (ккӀ/ккъ/ккь) в [{phon}]", art["raw_snippet"], src)
                continue

            # Если есть начальное удвоение [кк/пп/тт/цц/чч]
            if gps and gps[0] == 0:
                # Доп. проверка на поздние заимствования вроде кулак [ккулак], тариф [ттариф]
                if lemma in {"кулак", "тариф"}:
                    add_amb(lemma, f"адаптированное заимствование с начальным непридыхательным в сл. 1966 г. [{phon}]", art["raw_snippet"], src)
                # Если в фонетической записи при этом есть и h в середине — фиксируем оба аспекта
                rec = unaspirated_initial.get(lemma)
                if rec is None:
                    unaspirated_initial[lemma] = {
                        "pre1962": phon_head,
                        "aspirated": False,
                        "glosses": list(glosses),
                        "has_aspirated_pair": False,
                        "source": "1966",
                        "_sources_detail": [src],
                    }
                else:
                    for g in glosses:
                        if g not in rec["glosses"]:
                            rec["glosses"].append(g)
                    rec["glosses"] = rec["glosses"][:4]
                    if src not in rec["_sources_detail"]:
                        rec["_sources_detail"].append(src)

            # Если есть срединное удвоение [кк/пп/тт/цц/чч] (не на 0-й позиции)
            medial_gps = [p for p in gps if p > 0]
            if medial_gps:
                rec = medial_annotations.get(lemma)
                if rec is None:
                    medial_annotations[lemma] = {
                        "phonetic": phon_head,
                        "glosses": list(glosses),
                        "type": "unaspirated_medial",
                    }

            # Если есть явная помета придыхания h ([кh, пh, тh, цh, чh])
            if hps:
                aspirated_explicit[lemma] = {
                    "phonetic": phon_head,
                    "aspirated": True,
                    "glosses": list(glosses),
                }
                # Если h стоит в середине слова (не только на 0-й позиции), добавляем также в medial_annotations
                if any(p > 0 for p in hps):
                    if lemma not in medial_annotations:
                        medial_annotations[lemma] = {
                            "phonetic": phon_head,
                            "glosses": list(glosses),
                            "type": "aspirated_medial",
                        }
                    elif medial_annotations[lemma]["phonetic"] != phon_head:
                        medial_annotations[lemma]["variants"] = [
                            {"phonetic": medial_annotations[lemma]["phonetic"], "glosses": medial_annotations[lemma]["glosses"]},
                            {"phonetic": phon_head, "glosses": list(glosses)},
                        ]

    # ---------- Поиск омографов по придыханию внутри 1966 ----------
    # «твайи I» (бритый) и «твайи II» (прич. от тун I [ттун]) оба образованы от непридыхательного «ттун»
    NON_ASPIRATED_FALSE_HOMOGRAPHS = {"твайи"}
    for lemma, unasp_rec in sorted(unaspirated_initial.items()):
        if lemma in NON_ASPIRATED_FALSE_HOMOGRAPHS:
            continue
        arts = by_lemma[lemma]
        # Ищем омонимичную статью (другая статья с тем же заголовочным словом без удвоенной пометы)
        unasp_arts = [a for a in arts if a["phonetic"] and gem_positions(a["phonetic"].split()[0]) and gem_positions(a["phonetic"].split()[0])[0] == 0]
        asp_arts = [a for a in arts if a not in unasp_arts]
        if not asp_arts:
            continue

        # Собираем чистые глоссы для непридыхательной и придыхательной сторон
        u_gl = []
        for a in unasp_arts:
            for g in a["glosses"]:
                if g not in u_gl:
                    u_gl.append(g)
        a_gl = []
        for a in asp_arts:
            # Отбрасываем чисто служебные морфологические отсылки, если это отсылка на ту же самую непридыхательную лемму
            raw_low = a["raw_snippet"].lower()
            if re.search(rf"(?:см\.|от)\s+{re.escape(lemma)}\b", raw_low) and len(a["glosses"]) == 1:
                continue
            for g in a["glosses"]:
                if g not in a_gl and g not in u_gl:
                    a_gl.append(g)

        if not a_gl:
            # Проверяем: не была ли статья только отсылкой к другой форме
            for a in asp_arts:
                for g in a["glosses"]:
                    if g not in a_gl:
                        a_gl.append(g)

        if u_gl and a_gl and set(u_gl) != set(a_gl):
            # Убираем грамматические словоформы вроде «акт. п. от ...», если рядом есть нормальное значение или это та же лемма
            unasp_rec["has_aspirated_pair"] = True
            asp_pre = lemma  # в современной орфографии и pre1962 для придыхательного — одиночная буква
            # Если в статье придыхательного есть явная h-помета, можно отметить, но в формате pre1962 оставляем lemma
            homographs[lemma] = [
                {"gloss": ", ".join(u_gl[:4]), "pre1962": unasp_rec["pre1962"], "aspirated": False},
                {"gloss": ", ".join(a_gl[:4]), "pre1962": asp_pre, "aspirated": True},
            ]

    # Убираем служебное поле перед сохранением
    for rec in unaspirated_initial.values():
        rec.pop("_sources_detail", None)

    # ---------- Слияние со словарём 1950 года ----------
    path_hom_1950 = os.path.join(HERE, "homographs_for_transcriber.json")
    path_init_1950 = os.path.join(HERE, "unaspirated_initial.json")
    has_1950 = os.path.exists(path_hom_1950) and os.path.exists(path_init_1950)

    conflicts = {}
    hom_merged = {}
    init_merged = {}
    new_homographs_from_1966 = []
    new_roots_from_1966 = []

    if has_1950:
        hom_1950 = json.load(open(path_hom_1950, encoding="utf-8"))
        init_1950 = json.load(open(path_init_1950, encoding="utf-8"))

        # Определяем конфликты:
        # 1) слово в 1950 было в unaspirated_initial, а в 1966 отсутствует среди непридыхательных и имеет только помету h
        for w, exp in aspirated_explicit.items():
            if w in init_1950 and w not in unaspirated_initial:
                conflicts[w] = {
                    "type": "1950_unaspirated_vs_1966_aspirated_h",
                    "1950": init_1950[w],
                    "1966": exp,
                }
        # 2) слово в 1950 и 1966 есть как омограф или непридыхательное, но отличается pre1962
        for w, u66 in unaspirated_initial.items():
            if w in init_1950 and init_1950[w]["pre1962"] != u66["pre1962"]:
                conflicts[w] = {
                    "type": "pre1962_spelling_mismatch",
                    "1950": init_1950[w],
                    "1966": u66,
                }
        # 3) слово в 1966 — непридыхательное (и омограф или нет), а в 1950 оно считалось только придыхательной парой (редко, напр. пер)
        for w, h66 in homographs.items():
            if w not in hom_1950:
                new_homographs_from_1966.append(w)
        for w in unaspirated_initial:
            if w not in init_1950:
                new_roots_from_1966.append(w)

        # Проверка: есть ли слова из 1950 (напр. из homographs_1950), которые в 1966 не омографы, или наоборот
        for w, h50 in hom_1950.items():
            if w in aspirated_explicit and not any(a["phonetic"] and gem_positions(a["phonetic"].split()[0]) for a in by_lemma.get(w, [])):
                conflicts[w] = {
                    "type": "homograph_in_1950_only_aspirated_in_1966",
                    "1950": h50,
                    "1966": aspirated_explicit[w],
                }

        # Собираем объединённые словари (1966 имеет приоритет по чистоте глоссов и явных помет)
        hom_merged = dict(hom_1950)
        for w, pair66 in homographs.items():
            if w not in hom_merged:
                hom_merged[w] = pair66
            else:
                # Обновляем на более точные глоссы 1966 г., сохраняя при необходимости форму 1950
                hom_merged[w] = pair66

        init_merged = {}
        for w, rec50 in init_1950.items():
            init_merged[w] = {
                "pre1962": rec50["pre1962"],
                "aspirated": False,
                "glosses": rec50.get("glosses", []),
                "has_aspirated_pair": bool(rec50.get("has_aspirated_pair")) or (w in hom_merged),
                "source": "1950",
            }
        for w, rec66 in unaspirated_initial.items():
            if w in init_merged:
                init_merged[w] = {
                    "pre1962": rec66["pre1962"],
                    "aspirated": False,
                    "glosses": rec66["glosses"] or init_merged[w]["glosses"],
                    "has_aspirated_pair": bool(rec66["has_aspirated_pair"]) or bool(init_merged[w]["has_aspirated_pair"]) or (w in hom_merged),
                    "source": "1950+1966",
                }
            else:
                init_merged[w] = dict(rec66)
                init_merged[w]["has_aspirated_pair"] = bool(rec66["has_aspirated_pair"]) or (w in hom_merged)

    # ---------- Сохранение файлов ----------
    def dump(fname, obj):
        with open(os.path.join(HERE, fname), "w", encoding="utf-8") as f:
            json.dump(obj, f, ensure_ascii=False, indent=2)

    amb_out = {
        k: {
            "reasons": v["reasons"],
            "examples": v["examples"],
            "sources": sorted(v["sources"]),
        }
        for k, v in sorted(ambiguous.items())
    }

    dump("unaspirated_initial_1966.json", dict(sorted(unaspirated_initial.items())))
    dump("aspirated_explicit_1966.json", dict(sorted(aspirated_explicit.items())))
    dump("medial_annotations_1966.json", dict(sorted(medial_annotations.items())))
    dump("homographs_1966.json", dict(sorted(homographs.items())))
    dump("ambiguous_1966.json", amb_out)

    if has_1950:
        dump("homographs_merged_1950_1966.json", dict(sorted(hom_merged.items())))
        dump("unaspirated_initial_merged.json", dict(sorted(init_merged.items())))
        dump("conflicts_1950_vs_1966.json", dict(sorted(conflicts.items())))

    # ---------- Отчёт в консоль ----------
    print("\n================ ИТОГОВЫЙ ОТЧЁТ (1966) ================")
    print(f"Статей извлечено: PDF = {len(pdf_entries)}, HTML-зеркало = {len(mirror_entries)}, объединённых лемм = {len(by_lemma)}")
    h_stub = bool(re.search(r'<span[^>]*>Кh</span>', toc_html))
    print("Устройство разделов К/Кh, П/Пh, Т/Тh, Ц/Цh, Ч/Чh на alpania-mez.ucoz.org:")
    print(f"  Заглушки в оглавлении (серый span без ссылки): {h_stub}. Все статьи лежат в общих разделах К, П, Т, Ц, Ч,")
    print("  а придыхание/непридыхание дано внутри статей в квадратных скобках [...].")
    print("  HTML-зеркало полнее PDF (добавлены правки А-М 2015 г.: пометы вроде «пара [ппара]» и «папах [пhапhах]»).")

    print("\nСтатистика по 5 согласным (к, п, т, ц, ч):")
    init_by_c = Counter(k[0] for k in unaspirated_initial)
    h_by_c = Counter(v["phonetic"][0] for v in aspirated_explicit.values() if v["phonetic"][0] in CONSONANTS_5)
    med_by_c = Counter()
    for v in medial_annotations.values():
        ph = v["phonetic"]
        for c in CONSONANTS_5:
            if re.search(rf"{c}{c}(?![ьъ\u04C0])|{c}h", ph[1:]):
                med_by_c[c] += 1
    hom_by_c = Counter(k[0] for k in homographs)
    for c in CONSONANTS_5:
        print(
            f"  {c}: начальных непридых. ({c}{c}) = {init_by_c[c]:3d} | "
            f"явных h ({c}h) = {h_by_c[c]:2d} | срединных = {med_by_c[c]:2d} | омографов = {hom_by_c[c]:2d}"
        )
    print(
        f"  ИТОГО: unaspirated_initial={len(unaspirated_initial)}, aspirated_explicit={len(aspirated_explicit)}, "
        f"medial={len(medial_annotations)}, homographs={len(homographs)}, ambiguous={len(amb_out)}"
    )

    print("\nПроверка контрольного списка (21 слово):")
    for w in CONTROL_WORDS:
        in_init = unaspirated_initial.get(w)
        in_asp = aspirated_explicit.get(w)
        in_hom = homographs.get(w)
        arts_w = by_lemma.get(w, [])
        annots = sorted({a["phonetic"] for a in arts_w if a["phonetic"]})
        status = []
        if in_init:
            status.append(f"непридых=[{in_init['pre1962']}]")
        if in_asp:
            status.append(f"придых=[{in_asp['phonetic']}]")
        if in_hom:
            status.append(f"ОМОГРАФ({in_hom[0]['gloss']} / {in_hom[1]['gloss']})")
        if not status:
            status.append(f"без скобок в словаре (статей: {len(arts_w)}, пометы: {annots or 'нет'})")
        print(f"  {w:10s}: " + " ; ".join(status))

    if has_1950:
        print(f"\nСверка 1950 vs 1966:")
        print(f"  Новых пар омографов (не было в 1950): {len(new_homographs_from_1966)} -> {new_homographs_from_1966}")
        print(f"  Новых начальных непридыхательных (не было в 1950): {len(new_roots_from_1966)} -> {new_roots_from_1966}")
        print(f"  Конфликтов (conflicts_1950_vs_1966.json): {len(conflicts)}")
        print(f"  Объединено: homographs_merged={len(hom_merged)}, unaspirated_initial_merged={len(init_merged)}")

    print("\n--- Все пары омографов 1966 (homographs_1966.json) ---")
    print(json.dumps(dict(sorted(homographs.items())), ensure_ascii=False, indent=2))

    print("\n--- 30 случайных записей из unaspirated_initial_1966.json ---")
    rnd = random.Random(42)
    sample_keys = rnd.sample(sorted(unaspirated_initial), min(30, len(unaspirated_initial)))
    print(json.dumps({k: unaspirated_initial[k] for k in sample_keys}, ensure_ascii=False, indent=2))


def main():
    pdf_path = ensure_pdf()
    pdf_entries = parse_pdf_1966(pdf_path)
    all_pages, toc_html = discover_mirror_pages()
    mirror_entries = parse_mirror_html(all_pages)
    classify_and_export(pdf_entries, mirror_entries, toc_html)


if __name__ == "__main__":
    main()
