# Unbounded Minimum Degree in Minimally 4-Tough Graphs

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 30 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/fixed-toughness-four-unbounded-degree/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25808361`](https://doi.org/10.5281/zenodo.25808361)

## Summary

Negative answer to Hasanvand's Problem 4.2 (arXiv:2505.08131) at toughness t = 4: for every odd integer m >= 301, an explicit deterministic construction yields a connected, noncomplete, minimally 4-tough graph F_m on 10m - 3 vertices with minimum degree delta(F_m) >= m - 3, verified in pure-Std stock Lean v4.37.1 (module mode) and exact Python arithmetic.

## Repository Layout

- `paper/fixed-toughness-four-unbounded-degree.tex` and `paper/fixed-toughness-four-unbounded-degree.pdf`: archival manuscript (30 December 2026).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: pure-Std stock Lean 4.37.1 (`module` mode) formalization (`5,501` lines across six files), `build.sh`, `crosscheck.sh`, `axioms.txt`, and `receipt.json`.
- `verify/`: deterministic exact-arithmetic Python verifier (`check.py`) and recorded output (`report.json`).

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.37.1 kernel, `leanchecker -v --fresh`, and `nanoda_bin` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` (with the concrete parameter check at `m = 301` requiring no axioms).

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
