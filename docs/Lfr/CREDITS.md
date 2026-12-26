# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.358, in the VS Code extension, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and the sub-agents, in one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.3.
- Review: no person has reviewed the proofs. Sub-agents independent of the writer (Claude Opus 5.6)
  checked the statements, the report's findings and its account of the literature against the paper and
  the sources.

## First formalization (2026-12-26)

How it was made:

- The main session read the LaTeX source of the paper on arXiv and wrote the inventory of its claims, all in
  running text, then the definitions, the Challenge and the proofs.
- An independent sub-agent checked the statements against the paper, twice. After the first check, the
  approximation of step 5 was stated for networks without self-loops and with the constraint on the
  sizes, the instance of step 3 became a simple graph, and the claim on the distribution of the `μ`-values
  was split into its corrected form and an instance. After the second, the claim on the sizes for larger
  `β` was restated as a probability of equal sizes, and the instance with equal `μ`-values was replaced by
  one that satisfies the constraints on degrees and sizes.
- The main session ran the audit of the axioms, the route check and Comparator, searched the literature,
  and wrote the documents.
- Another independent sub-agent checked the report, the proofs and the account of the literature, and
  recomputed the examples. It found that E2 depends on the reading of `smax`, that a sentence of E6 was
  false, that the statement on the strong sense covered only equal `μ`-values, and works that the report
  missed. The main session corrected the report, added the statement for approximate values, and ran the
  checks again.

Figures, from the start, 2026-12-26 08:27 (UTC−08:00), to the commit that completes [`REPORT.md`](REPORT.md),
2026-12-26 09:13 (UTC−08:00), from the session transcript:

- elapsed time: 0.76 h;
- sub-agents: 2, one running at a time, each resumed once, 0.3 h of work in all;
- sub-agents: 73 tool calls; tokens: 0.10M output, 0.52M input, 4M cache reads;
- main session: 181 tool calls; tokens: 0.30M output, 0.93M input, 24M cache reads;
- model calls: `claude-opus-5-6`, 112 by the main session and 31 by the sub-agents.

The figures of the main session cover everything that it did in this time.
