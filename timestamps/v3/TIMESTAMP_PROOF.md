# Cryptographic Timestamp Proof — paper_hindry-2007-generalized-szpiro-all-dimensions (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hindry-2007-generalized-szpiro-all-dimensions (v3)`
- **Proof Package Generated:** `2026-12-23 01:55:42 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `31292e6d5e96a72b4fd5724b8e5dff8e5f5bd3ca8ba70acc1364f143a474237d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:55:36 UTC** (signed by DigiCert, serial `0x7F76DAB3D1E145395ABDC65856F44188`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 01:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Hindry_2007_Generalized_Szpiro_Conjecture_All_Dimensions_v3.pdf` | 797,054 | `3aab79adc938d9c0822554677c60eabaceaf5a4b9a0edf66234abd9408f3eabc` |
| `Goel_Hindry_2007_Generalized_Szpiro_Conjecture_All_Dimensions_v3.tex` | 105,400 | `70571e56204f21371655537a927d6d019e82e0cfd02206cf381e10130f088729` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `31292e6d5e96a72b4fd5724b8e5dff8e5f5bd3ca8ba70acc1364f143a474237d`) at **`2026-12-23 01:55:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Hindry_2007_Generalized_Szpiro_Conjecture_All_Dimensions_v3.pdf.tsr` certifies `Goel_Hindry_2007_Generalized_Szpiro_Conjecture_All_Dimensions_v3.pdf` (SHA-256 `3aab79adc938d9c0822554677c60eabaceaf5a4b9a0edf66234abd9408f3eabc`) at **`2026-12-23 01:55:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `31292e6d5e96a72b4fd5724b8e5dff8e5f5bd3ca8ba70acc1364f143a474237d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Hindry_2007_Generalized_Szpiro_Conjecture_All_Dimensions_v3.pdf.ots` certifies `Goel_Hindry_2007_Generalized_Szpiro_Conjecture_All_Dimensions_v3.pdf` (SHA-256 `3aab79adc938d9c0822554677c60eabaceaf5a4b9a0edf66234abd9408f3eabc`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548845
- **GitHub:** https://github.com/david44hello/paper_hindry-2007-generalized-szpiro-all-dimensions/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548845`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_hindry-2007-generalized-szpiro-all-dimensions/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_hindry-2007-generalized-szpiro-all-dimensions`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Hindry_2007_Generalized_Szpiro_Conjecture_All_Dimensions_v3.pdf` and `Goel_Hindry_2007_Generalized_Szpiro_Conjecture_All_Dimensions_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
