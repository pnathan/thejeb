# Theorem graph

[Lean builds and graph downloads](https://github.com/pnathan/thejeb/actions/workflows/lean.yml) · [Plan](../../plans/operational-knowledge/README.md) · [Proof queue](../../plans/operational-knowledge/Queue.md)

Choose a successful build for the revision of interest. Download the `theorem-graph-<commit>` artifact and open `index.html` locally. The graph works offline except for links back to the source. The artifact also contains a Markdown directory and `theorems.json`. GitHub expires artifacts, so the generator lives in the repository.

## Maintaining it

1. Write the proof and import its module through `Ste` or `TidesExe`. Use the existing [audit process](../../plans/operational-knowledge/Queue.md) for work tied to proof cards.
2. Push to `work`, `main`, `codex`, or a `research/**` branch, or open a pull request. The Lean workflow generates a new graph for that checkout. It rejects edits to graph inputs during a build. It also fails on omitted tracked Lean modules, unresolved project edges, conflicting duplicate records, or missing declarations referenced by the queue and saved audits.
3. Update the research plan by hand when an interpretation, a literature comparison or a dispatch prerequisite changes. No one needs to transcribe theorem edges. Generated files live under the ignored `build/theorems/` directory.

To recreate any compatible checkout locally with its pinned Lean and Mathlib versions, run from the repository root

```sh
python3 tools/theorems/build.py
```

For a fresh checkout use `(cd lean && lake exe cache get)` first to save build time. The generator runs `lake build` and Lean, then writes all three files. It needs Git and Python 3.10+ with no third-party Python packages. Source links target the current Git commit, so uncommitted edits can move the local line numbers ahead of those links.

```sh
python3 -B -m unittest discover -s tools/theorems
python3 tools/theorems/build.py --check
python3 plans/operational-knowledge/verify.py --lean
```

The second command re-extracts and compares all three local files byte for byte. The last command separately reproduces focused audit reports and checks source hashes and scheduling dependencies.

## A path from a task to cohomology

Search for `predict_eq_iff_class`. Its two direct proof references lead to different questions.

- `predict_eq_iff_info` asks when the common label preserves the conditional mean of **every** real payoff on the second reading. Follow it to `info_zero` for the cell-mass criterion.
- `conditional_info_bridge` identifies zero conditional mutual information with full support on compatible pairs and a vanishing log-mass class. Follow `entropy_slack` for the Shannon identity or look under **Used by** for applications to STE scopes.

Open the downstream list to see a shortest chain of uses. The two branches here meet in a proof because they share the same zero-information criterion. A conceptual analogy alone does not create a link.

## What is an edge?

[Extract.lean](Extract.lean) visits the compiled constants of each project module. For each declaration the extractor asks Lean for constants in its type and in its body. It filters these to project modules by origin. Source locations, private names, documentation, pretty-printed statements and theorem axiom dependencies come from Lean. Every `thmInfo` counts, including private proofs, generated equations and proposition-valued structure projections. The latter access fields supplied by a structure instance.

In the JSON, `nodes[].id` is the unique kernel name. The human-facing `name` can repeat. Identical helper declarations emitted by multiple modules share an ID and retain all origins in `modules`. `files` and `sha256` map modules to sources and digests. A zero `line` means Lean did not supply a source range. `body` and `statement` are distinct arrays of target IDs. The theorem view filters body edges to theorem endpoints. An arrow points from a user to a dependency. Reverse edges and shortest paths are computed from the selected relation in the browser.

Try `conditional_info_bridge`, then follow `entropy_slack` or `information_bridge` and look back from the latter at the results that depend on it. Select the combined view to trace through definitions. Graph reachability describes the current Lean terms, including implicit references. It cannot establish that a dependency is necessary in every possible proof. Lean core, Mathlib, prose claims and unproved proposals are outside the node set.

`cards` records the queue, including open goals. Its `requires` field records scheduling, and its `sources` field records research references. A card can use multiple declarations and a theorem can support multiple cards. The graph also includes work outside this queue. A graph entry alone says nothing about whether the formalization matches the cited paper.
