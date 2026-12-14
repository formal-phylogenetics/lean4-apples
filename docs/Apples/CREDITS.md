# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization, as a paper of the catalog
  of [lean4-phylo-placement](https://github.com/formal-phylogenetics/lean4-phylo-placement), and
  provided the paper's online appendix.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`), in Claude Code 2.1.346 (the VS Code
  extension), in one session, with sub-agents of the same model. The project started from the
  collection's scaffold (`scripts/new_paper.py` of
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics)); there was
  no earlier draft.
- Procedure: the skill [formalize-math-paper](https://github.com/vltanh/formalize-math-paper),
  version 4.8.1 (commit `768ec76`), under the collection's conventions.
- Review: no person has reviewed the proofs. Sub-agents other than the writers, all Claude Opus 5.5,
  checked the statements against the paper and its appendix before the baseline, compared the
  formal proofs with the paper's, checked the report's findings against the PDFs and the Lean
  sources, and checked the report's account of the literature against the sources.

## First formalization (2026-12-13)

How it was made:

- Inventory, statements and the Challenge: the main session, from the published PDF and the
  appendix (the paper has no TeX source). A sub-agent reviewed every statement against the paper
  (19 min); the corrections went into the baseline.
- Proofs: the main session proved the notation, the placement tree, Lemmas 2 to 5 and the
  minimum evolution criterion; four sub-agents, in parallel, proved the program of Theorem 1 and its
  costs (12 min), the constraints and the rest of Lemmas 3 to 5 (13 min), the naive algorithm
  (6 min), and the hybrid selection, the Jukes–Cantor correction and the delta error (6 min). The
  main session integrated their work, ran the audit, the route check and Comparator, and cleaned
  up.
- Comparison of the proofs with the paper's: a sub-agent (6 min). It found that the existence of a
  minimizer on an edge, which the paper leaves out, had been proved by an argument that the paper
  does not use; the proof was rewritten to follow Lemma 4.
- The report's findings: a sub-agent checked each against the PDFs and recomputed its arithmetic
  (12 min). It showed that the paper's own Lemma 5 supplies the converse that the proof of
  Theorem 1 leaves out (E9), and the proof was rewritten to take the optimum on an edge from Lemmas 4
  and 5; it also corrected E10, E11 and the status lines.
- Literature: a sub-agent searched and drafted Section 10 (46 min, with a sub-agent of its own
  that searched for formalizations, 20 min); another checked it against the sources (20 min), and
  found that the 1999 work of Makarenkov and Leclerc gives the optimum on an edge but not its error.
- Open directions: two sub-agents explored the directions of the report's Section 11 (64 and
  29 min), each checked by another.

Figures, from the first event of the session, 2026-12-13 19:18:33 PST (UTC−08:00), to the commit
that completes [`REPORT.md`](REPORT.md), 21:50:08 PST:

- elapsed time: 2.53 h;
- sub-agents: 14 (12 launched by the main session, 2 by sub-agents), at most 6 running at once,
  4.6 h of work in all, none resumed;
- sub-agents: 969 tool calls; tokens 1.32M output, 4.20M input (uncached input and cache writes),
  174M cache reads;
- main session: 423 tool calls; tokens 0.68M output, 1.24M input, 203M cache reads;
- model calls: 1,319 to `claude-opus-5-5` (410 by the main session, 909 by sub-agents).

The figures come from the session's transcripts (`session_stats.py` of the skill). They leave out
the work after the report was complete (these credits, the Palomar metadata and checks, and the
results on the robustness of insertion that the check of the open directions found, added to
Sections 10 and 11) and the maintainer's time.
