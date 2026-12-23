# Cryptographic Timestamp Proof — paper_smale-mean-value-constant-equals-4 (expanded-v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_smale-mean-value-constant-equals-4 (expanded-v4)`
- **Proof Package Generated:** `2026-12-23 03:37:53 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2f9238e34dc5136114bd8cd924d39ecfb7c8be4adc993bdbb99234c0b989c806`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:37:47 UTC** (signed by DigiCert, serial `0xCB9B4CC5767C67A18CEBDAFE266C3D4D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:37 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4_frozen.pdf` | 651,749 | `d1e16ff839ec7fe6cd5362bcc43a032216829c015d53f8dbd2ff8cd3ade1a8e0` |
| `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4.tex` | 191,563 | `9589cc7c5e8bf1e1ebb576f868b0811a59d0b8a8ab162caf915b6283d3af206f` |
| `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4_source.zip` | 58,545 | `5b09eee03a1d0b417015a5baf0153b95aaa8482ac9361b644a13de77b1f861b1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2f9238e34dc5136114bd8cd924d39ecfb7c8be4adc993bdbb99234c0b989c806`) at **`2026-12-23 03:37:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4_frozen.pdf.tsr` certifies `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4_frozen.pdf` (SHA-256 `d1e16ff839ec7fe6cd5362bcc43a032216829c015d53f8dbd2ff8cd3ade1a8e0`) at **`2026-12-23 03:37:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2f9238e34dc5136114bd8cd924d39ecfb7c8be4adc993bdbb99234c0b989c806`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:37 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4_frozen.pdf.ots` certifies `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4_frozen.pdf` (SHA-256 `d1e16ff839ec7fe6cd5362bcc43a032216829c015d53f8dbd2ff8cd3ade1a8e0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:37 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550280
- **GitHub:** https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/tree/expanded-v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550280`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_smale-mean-value-constant-equals-4/tree/expanded-v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_smale-mean-value-constant-equals-4`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4_frozen.pdf` and `Goel_Expanded_Version_Smale_mean_value_constant_1981_equals_4_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
