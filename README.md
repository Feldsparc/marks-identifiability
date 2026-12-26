# When Do Readings of the Marks Rule Disagree?

**Terry Tata** · Independent Researcher · [ORCID 0009-0009-8547-7572](https://orcid.org/0009-0009-8547-7572) · [alphaXiv profile](https://www.alphaxiv.org/@terry-tata)

[Working draft v8](replication/paper/venue/manuscript.pdf) · [Supplement](replication/paper/venue/supplement.pdf) · [Replication guide](replication/README_REPLICATION.md) · [Citation](CITATION.cff)

When several Supreme Court opinions support the same judgment, which differences between readings of the *Marks* rule can a later decision reveal? The paper gives a test for when partial readings suffice and shows what changes when the assumed coalitions change. **Working draft v8.** Independent legal validation and venue review remain open. The two PDFs retain the anonymous layout used during revision.

## Reproduce offline

Install CPython 3.11 or later and Lean 4.35.0. Make `lean` available on PATH. From the repository root, run

~~~sh
python3 -IBS reproduce.py
~~~

Use a writable temporary directory. No package installation, network access, inference or credentials are needed.
The command verifies the [SHA-256 manifest](manifest.json) and runs in a clean temporary copy.
For integrity alone add `--check`. See [terms and attribution](NOTICE.md) before using or sharing the materials.

## Reading the results

A single percentage can obscure which decisions get the most weight. Under the monotone-dissent assumption, the model gives the following average frequency of conflict between voting and a specified logical-subset rule.

| What receives equal weight | Count | Modeled conflict |
|---|---:|---:|
| Mathematically admissible lineups | 241 | 37.39% |
| Distinct lineups in the retained records | 75 | 22.27% |
| Supreme Court records | 241 | 10.84% |

The two counts of 241 describe different populations. These estimates concern hypothetical opinion spaces. They cannot tell us how often judges use either rule.

The citation screen matched **188 opinions**, below the prespecified threshold of 200. H2, H3 and the citation and combined parts of H5 went unjudged. H6 was inconclusive. The sensitivity to *Gregg v. Georgia* is exploratory. Following two agreement links changes the proximity-weighted estimate from 28.71% to 11.96%. Removing that target entirely gives 8.76%.

## What the checks establish

- [Lean proofs](replication/lean/) cover 89 audited results in seven modules. [Davis.lean](replication/lean/Davis.lean) checks two further results under stipulated inputs. Deciding which legal reading is appropriate requires separate judgment.
- [Python tests](replication/tests/test_all.py) compare the implementations. [checks.py](checks.py) independently counts admissible sets by inclusion-exclusion, recomputes the averages and checks all 55 single-target deletions.
- [The ledger](replication/paper/claims.csv) maps 22 claims to evidence. The [results](replication/results/) include 52 AI-coded header assessments. Nine of the 22 high-weight cases were flagged. A flag alone does not establish an error. The classifications have no independent human validation.

The [replication guide](replication/README_REPLICATION.md) gives the optional rebuild from external inputs. Run its commands from `replication/`. Replaying the archived files checks the supplied classifications and calculations. The separate 60-case Tier 3 diagnostic is archived only. Building the PDFs requires a TeX installation.

## What remains open

The model assumes monotone dissent. Independent legal readers still need to assess that assumption, the issue definition in *Davis*, the disposition in *Gardner*, the two joinders in *Gregg* and the flagged cases against the opinions. The archived header assessments and the separate Tier 3 readings were AI-coded. The code can reproduce consequences of those inputs without resolving the underlying legal judgments.

Scientific review remains open. Before a journal submission, the presentation at print size and the venue’s current instructions on anonymity, AI-assisted figures and data access also need review. The version number identifies this set of files. It conveys no editorial decision.

## AI assistance

Gemini contributed to study design, proofs, code, header coding and drafting. ChatGPT contributed arguments, checks, examples and revisions. Claude, Codex and Gemma assisted with review. Codex also contributed source checks, formalization, revisions and replication tools. See the manuscript declarations for details.

## Version

[Replication v1.0.0](RELEASE.md) · [Working draft v8](replication/paper/venue/manuscript.pdf). No peer-reviewed publication is claimed.
