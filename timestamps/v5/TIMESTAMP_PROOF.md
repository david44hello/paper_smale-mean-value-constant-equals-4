# Cryptographic Timestamp Proof — paper_smale-mean-value-constant-equals-4 (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_smale-mean-value-constant-equals-4 (v5)`
- **Proof Package Generated:** `2026-12-23 01:33:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `dfcf7728f0bc3a5df1518a621b8c38ad85fb3e9056e58f0769146d573d7ebc0c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:33:18 UTC** (signed by DigiCert, serial `0x6947053EA3219A32F7E64E2E37B35407`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 01:33 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Smale_mean_value_constant_1981_equals_4_v5_frozen.pdf` | 416,793 | `90c50b9026b02c6b46a25cd3267b305ffdfebe219040f0ab326dfc46365e707f` |
| `Goel_Smale_mean_value_constant_1981_equals_4_v5_source.zip` | 19,498 | `43e3758b9b36ff5b0b39a3f16fb170f72c0130fb1416b66c97bc8a0d56266798` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `dfcf7728f0bc3a5df1518a621b8c38ad85fb3e9056e58f0769146d573d7ebc0c`) at **`2026-12-23 01:33:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Smale_mean_value_constant_1981_equals_4_v5_frozen.pdf.tsr` certifies `Goel_Smale_mean_value_constant_1981_equals_4_v5_frozen.pdf` (SHA-256 `90c50b9026b02c6b46a25cd3267b305ffdfebe219040f0ab326dfc46365e707f`) at **`2026-12-23 01:33:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `dfcf7728f0bc3a5df1518a621b8c38ad85fb3e9056e58f0769146d573d7ebc0c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Smale_mean_value_constant_1981_equals_4_v5_frozen.pdf.ots` certifies `Goel_Smale_mean_value_constant_1981_equals_4_v5_frozen.pdf` (SHA-256 `90c50b9026b02c6b46a25cd3267b305ffdfebe219040f0ab326dfc46365e707f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548473
- **GitHub:** https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548473`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/tree/v5`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_smale-mean-value-constant-equals-4`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_smale-mean-value-constant-equals-4 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Smale_mean_value_constant_1981_equals_4_v5_frozen.pdf` and `Goel_Smale_mean_value_constant_1981_equals_4_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
