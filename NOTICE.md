# Terms and attribution

The [MIT license](LICENSE) covers original software and its documentation.
Terry Tata licenses original text, figures and research materials under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) to the extent of
rights held. Credit the author, link the license and indicate changes.
Third-party terms and the exceptions below take precedence.

## Source materials

- The census and coalition reconstructions use Harold J. Spaeth et al., [Supreme Court Database, 2026 Release 01](https://scdb.la.psu.edu/data/2026-release-01/). Case identifiers, citations, case names and selected factual fields accompany the derived results.
- Case text excerpts and metadata come from Harvard University’s [Caselaw Access Project](https://case.law/terms/). The project makes the data available under CC0 1.0 and requests attribution. We claim no rights over those materials or impose further conditions on them. The extracts include names and OCR artifacts present in the public records.
- The extended analyses use the Free Law Project’s [CourtListener](https://www.courtlistener.com/) snapshot of 30 September 2026. No provider archives, database index, compiler, model weights or runtime binaries are distributed. See the [source manifest](replication/external_manifest.json) and [volume list](replication/corpus_manifest.tsv).

The licenses above apply only to original contributions. They confer no rights in third-party material, quoted opinions or underlying databases. Please retain source attribution and check provider terms for further use.

## Edition

The replication files are ordinary folders so the repository download opens in a single extraction. Both v8 PDFs, their sources, the proofs, analysis and observations are unchanged. In two Python files, adjacent string literals express the same path patterns and Lean expression. The parsed syntax is identical. The [internal checksums](replication/SHA256SUMS) reflect these formatting changes. The [outer manifest](manifest.json) covers every distributed file except itself.
