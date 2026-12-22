# Reading guide and API

The six reading pages link the main statements, the proof route and
the corresponding Lean files. The complete site adds the API of each
library module. Generated sources and API pages have local links to
the declarations. Links to external libraries use the pins in the main
manifest.

## Preview

Run all commands from the project root. The preview requires Python
3.10 or later and Pandoc. It can be opened from `_site/index.html`
before building any Lean code.

```sh
python3 scripts/build_website.py --sources-only
python3 scripts/check_website.py --sources-only
```

## Full API

This directory is a separate Lake project. Its manifest pins doc-gen4
and imports the formalization by a relative path. The main project has
no dependency on the documentation tooling.

```sh
lake exe cache get
lake build IntegralARC
(cd docbuild && lake build doc-gen4)
python3 scripts/build_api.py --jobs 2
python3 scripts/build_website.py
python3 scripts/check_website.py
python3 -m http.server 8000 --bind 127.0.0.1 --directory _site
```

Open `http://127.0.0.1:8000/` to read the site and use the declaration
search. The rendered site works offline. The search reads a local index
over HTTP, so serve the directory even for offline reading. Links to
upstream sources and project websites require a connection.

Each invocation of doc-gen4 processes one module. Completed
modules are recorded in `docbuild/.lake/build/api-build.json`, so the
same command resumes an interrupted run. During a build the optional
`--collect-built` flag processes available modules only. Always run
the full command once the library is ready. After a toolchain change
or a module deletion start with a fresh documentation build directory.

## Publication

Use a clean standalone checkout. The following command rebuilds and
checks the site, then copies the branch contents to a new directory.
It needs no remote.

```sh
python3 scripts/publish_website.py --prepare ../integral-arc-pages
```

The bare command only checks the site. For a public release a maintainer
can set the Pages source to GitHub Actions and run
`python3 scripts/publish_website.py --push` at the exact commit on
`origin/main`. This creates or updates the project's `gh-pages` branch
from a temporary clone. The workflow deploys only its `public/`
directory. A site build never runs the Palomar preflight.
