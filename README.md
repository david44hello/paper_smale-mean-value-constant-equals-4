# Smale's mean value constant (1981) equals 4

[![Paperlane Lean: builds](https://pragyaangaur.dev/paperlane/lean/david44hello/paper_smale-mean-value-constant-equals-4.svg)](https://pragyaangaur.dev/paperlane/lean/david44hello/paper_smale-mean-value-constant-equals-4.html)

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Short edition version:** v5  
**Lean 4 formalization & Palomar registration:** [`PALOMAR-2026-11-12-000015` (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-12-000015&version=1) (tagged snapshot: [`v3.10/lean`](https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/tree/v3.10/lean))  
**Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/tree/main/timestamps)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/tree/v3.10/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-11-12-000015&version=1 ). All 3 checked statements (Theorem 1.1 as printed, and its two conclusions for polynomials with derivative 1 at the origin) are proved unconditionally using only Lean's three standard axioms.

## Papers

- **Short edition (v5) — *Smale's mean value constant (1981) equals 4* (12 pages):**
  - PDF: [`paper/Goel_Smale_mean_value_constant_1981_equals_4_v5.pdf`](paper/Goel_Smale_mean_value_constant_1981_equals_4_v5.pdf)
  - Standalone LaTeX source: [`paper/Goel_Smale_mean_value_constant_1981_equals_4_v5.tex`](paper/Goel_Smale_mean_value_constant_1981_equals_4_v5.tex)
  - Hexagon Math: https://hexagonmath.org/2611.00282
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24069884
  - Zenodo (v5): https://doi.org/10.5281/zenodo.25548473
  - MathPreprints: https://mathpreprints.org/REAYE.NMDCV
- **Expanded version (v4) — *Expanded Version of "Smale's mean value constant (1981) equals 4"* (40 pages):**
  - PDF: [`paper/expanded/Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4.pdf`](paper/expanded/Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4.pdf)
  - Standalone LaTeX source: [`paper/expanded/Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4.tex`](paper/expanded/Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4.tex)
  - Hexagon Math: https://hexagonmath.org/2611.00283
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24069916
  - Zenodo (v4): https://doi.org/10.5281/zenodo.25550280
  - Permanent record: https://mathpreprints.org/QQHWR.VBZBJ

## What is in this repository

- [paper/](paper/) — version v5 short (12 pages) PDF manuscript and standalone LaTeX source.
- `paper/expanded/` — Expanded version (v4, 40 pages): `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4.pdf` and its LaTeX source `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4.tex`. The Lean statements cover its Theorem 1.1.
- [lean/](lean/) (tagged snapshot: [`v3.10/lean`](https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/tree/v3.10/lean)) — the Lean 4 proof that Smale's mean value constant equals 4. Click it to see the proof, what it takes as given, and how to check it.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Rights

- **Paper PDFs and LaTeX sources (`paper/`):** Copyright (C) Dave Goel 2026–present. All rights reserved.
- **Lean 4 formalization and repository code (`lean/`):** Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/blob/main/timestamps/v4/SHA256SUMS.txt) (36 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 17:38:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/blob/main/timestamps/v5/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:33:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)
- **`expanded-v4`** — [`timestamps/expanded-v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/blob/main/timestamps/expanded-v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/blob/main/timestamps/expanded-v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:37:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
