# SAMPS Analysis I, II and III, proved in Lean 4

The main theorems of the three analysis courses at SAMPS, the School of Applied Mathematical and Physical Sciences of the National Technical University
of Athens. This is an unofficial project: the school did not make, review or endorse it.

It covers real numbers, sequences, continuity, derivatives, integrals, series, functions of
several variables, multiple integrals, and the theorems of Green, Stokes and Gauss. Each of the 794 statements has

- a formal proof that [Lean 4](https://lean-lang.org) accepts (`AnalysisProofs/`), and
- a textbook-style proof in LaTeX that follows the formal one (`analysis.pdf`, source in `tex/`).

`THEOREMS.md` lists every statement with its Lean name and file. Many of the 794 are small steps towards the main theorems.

**The proofs were written by AI models.** Claude Opus 5.6 wrote the definitions and statements, sketched the proofs and split hard theorems into
steps. GPT-6 Luna and Claude Haiku 5.5 wrote 739 of the formal proofs, using Lean's error messages to correct them. Claude Opus 5.6 finished
another 25 from their drafts and wrote the remaining 30. Claude Haiku 5.5 wrote most of the LaTeX text from the accepted formal proofs, and
GPT-6 Luna compared the two.

## What is checked, and what is not

- **The formal proofs are checked by Lean.** They contain no `sorry` and rest only on Lean's three standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). `Audit.lean` prints the axioms of every theorem, and the GitHub workflow repeats this check.
- **The definitions and statements are not checked by Lean.** Lean proves what is written; whether that is the theorem you mean is for a reader
  to judge. Start with the `Definitions.lean` files: limits, continuity, derivatives and integrals are the ε–δ and Darboux definitions of a
  first course, not Mathlib's.
- **The LaTeX text is not checked by Lean.** An AI model compared each text with its formal proof. It can still contain mistakes.
  The formal version is the authoritative one.

Mathlib supplies the real numbers, algebra, elementary functions and basic facts. Proofs do not use Mathlib's own version of the theorem being
proved, with these exceptions:

- the factorisation of real polynomials (6.7.2) uses the fundamental theorem of algebra;
- the change-of-variables formulas for double and triple integrals (III.3, and the theorems that use them) rest on Mathlib's formula for the
  Lebesgue integral.

## How it relates to the courses

Analysis I follows the topics and numbering of the course. Analysis II and III follow the course outline; their statements were written from that
outline, a standard textbook and notes of related courses, so numbering and wording differ from the lectures.

## What is left out

Theorems that a first course usually states without a proof are not here: Lebesgue's criterion for integrability, the Jordan curve theorem, the
inverse function theorem, and the theorems of Green, Stokes and Gauss for general regions. Here they are proved for

- Green: rectangles, regions between two graphs, and smooth images of a rectangle;
- Stokes: smooth parametrised surfaces over a rectangle;
- Gauss: boxes, smooth images of a box, and the ball; for a region between two graphs only the third component.

## Checking it yourself

With [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

The versions of Lean and Mathlib are fixed in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

## Licence

Apache License 2.0, the licence that Mathlib also uses. See `LICENSE`.
