# One argument, several proof checkers

A worked course using James Kerr's cross-prover project. The original Fibonacci/Lucas work supplies the first examples. The library also covers reflection geometry, recurrences, Pell composition, sequence sums, determinants, quadratic arithmetic, modular periods and Zeckendorf representations. The identities are classical. The contribution here is the runnable collection, explanations and verification workflow.

Start with the mathematics, choose a prover, then compare how the other three express the same argument.

| Lesson | What you learn | Worked solution |
|---|---|---|
| [0. Run your first check](00-running.md) | Install/use the pinned tools, select an example, read the evidence | Run the integer Pell example |
| [1. Why Binet works](01-binet.md) | Prove a closed formula by recurrence uniqueness | Fibonacci and Lucas Binet formulas |
| [2. Cassini and Pell–Lucas](02-cassini-pell.md) | Induction, algebra, signs and indexing | Two identities derived step by step |
| [3. From symmetry to a strip](03-strip.md) | Translate hypotheses faithfully across provers | The 7/8 strip and a general-width extension |
| [4. Build new Pell solutions](04-pell-composition.md) | Compose powers and prove completeness by descent | Classify integer solutions for d=t²+1 and d=t²−1 and pass between their norm-one solutions |
| [5. General recurrences](05-recurrences.md) | Strengthen an induction hypothesis | Uniqueness for arbitrary real coefficients |
| [6. Add an example](06-extending.md) | Preserve meaning, audit assumptions, record success | A repeatable checklist and solved exercises |
| [7. Fibonacci and Lucas proof guide](07-fibonacci-library.md) | Find the formal statement and follow a worked example | Sums, determinants, rational bounds for square roots, quadratic arithmetic and modular periods |
| [8. Zeckendorf representations](08-zeckendorf.md) | Encode a number, count summands and compare even and odd lengths | 100 = 89 + 8 + 3, and the six-step parity cycle |

The [library catalog](../library/README.md) shows which source suites exist and where their checked evidence lives. A prover count describes successful source checks, not a vote on mathematical truth. The original collection’s [coverage notes](../COVERAGE.md) explain the Cassini index shift and the representation of two-by-two matrices.

All quoted proof code below is taken from the runnable source files. Short command fragments explain individual steps; execute the linked complete files for the full proofs.

[Worked lesson: translating the RH criterion in layers](rh-interface.md) adds the explicit conditional interface, two internal scalar steps, and the original-source dependency record.

[RH analytic step: exponential decay](rh-exponential-decay.md) explains the independently proved estimate and its use in the original argument.

[RH analytic step: choosing a negative cosine phase](rh-cosine-phase.md) connects the decay estimate to the oscillatory contradiction.
