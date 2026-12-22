#!/usr/bin/env python3
"""Check the rendered site for missing modules, files and local link targets."""

import argparse
from collections import Counter
from html import unescape
import posixpath
import re
from urllib.parse import unquote, urlsplit

from build_api import ROOT, sources
from build_website import source_pages

SITE = ROOT / "_site"
LINK = re.compile(r'\b(?:href|src)="([^"]*)"')
TARGET = re.compile(r'\bid="([^"]+)"')


def check(preview):
    files = {p.relative_to(SITE).as_posix() for p in SITE.rglob("*") if p.is_file()}
    pages = sorted(x for x in files if x.endswith(".html"))
    errors = Counter()
    ids = {}
    targets = {}
    links = 0
    required = {"index.html", "proof.html", "statements.html", "library.html",
                "verification.html", "api.html", "assets/site.css", "assets/site.js",
                "revision.txt", "calculation.html", "building.html", "records.html"}
    for p in source_pages(sources()):
        required.add("sources/" + p.relative_to(ROOT).as_posix() + ".html")
    if not preview:
        required.add("api/index.html")
        for p in sources():
            required.add("api/" + p.relative_to(ROOT).with_suffix(".html").as_posix())
    for missing in sorted(required - files):
        errors["missing " + missing] += 1
    for name in pages:
        text = (SITE / name).read_text()
        if re.search(r'<(?:script|link|img|iframe)\b[^>]*\b(?:href|src)="(?:https?:)?//', text):
            errors[f"external dependency in {name}"] += 1
        if "{{" in text and not name.startswith(("sources/", "api/")):
            errors[f"unexpanded placeholder in {name}"] += 1
        if "vscode://file/" in text or str(ROOT) in text:
            errors[f"local file reference in {name}"] += 1
        ids[name] = {unescape(x) for x in TARGET.findall(text)}
        for raw in LINK.findall(text):
            if raw.startswith(("https:", "http:", "mailto:", "data:", "//")):
                continue
            # Source line anchors are generated from the same number on each line.
            if name.startswith("sources/") and raw.startswith("#L"):
                continue
            link = urlsplit(unescape(raw))
            if link.scheme or link.path.startswith("/"):
                errors[f"nonportable link in {name} to {raw}"] += 1
                continue
            dst = name
            if link.path:
                dst = posixpath.normpath(posixpath.join(posixpath.dirname(name), unquote(link.path)))
                if link.path.endswith("/"):
                    dst += "/index.html"
            links += 1
            if dst not in files:
                errors[f"missing destination {dst} from {name}"] += 1
            elif link.fragment and dst.endswith(".html"):
                targets.setdefault((dst, unquote(link.fragment)), name)
    for (dst, target), name in targets.items():
        if target not in ids[dst]:
            errors[f"missing anchor {dst}#{target} from {name}"] += 1
    for style in SITE.rglob("*.css"):
        if re.search(r'''(?:url\(|@import\s+)\s*['"]?(?:https?:)?//''', style.read_text()):
            errors["external dependency in " + str(style.relative_to(SITE))] += 1
    if errors:
        for error, n in errors.most_common(25):
            print(f"{n} × {error}")
        raise SystemExit(f"{len(errors)} distinct problems")
    print(f"Checked {len(pages)} pages, {links} local links and {len(targets)} distinct anchors.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="check the preview without the API")
    check(parser.parse_args().sources_only)
