# 6. Add another example without losing its meaning

[Course index](README.md) · [Previous](05-recurrences.md)

## Start with a statement card

Before translating, write down the objects, domains, assumptions and conclusion. For Pell composition the card is:

- a,b,c,e,d are integers.
- a²−db²=1 and c²−de²=1.
- A=ac+dbe and B=ae+bc.
- The conclusion is A²−dB²=1.

The real/natural/integer distinction matters. Natural subtraction truncates; integer subtraction does not. A natural-number identity with subtraction may require inequalities absent from its integer version.

For recurrence uniqueness, record both initial values, both recurrence laws, the plus-Q convention and the quantifier over every natural n. A translation that checks only selected n is not the same theorem.

## Use the small library layout

`library/catalog.json` names each example, its source file per prover, and the Lean/Rocq declarations whose dependencies must be audited. Add complete files under `library/<name>/Lean`, `Rocq` and `Isabelle`. The example theories currently use the name `Example`; the runner creates a separate temporary session per example.

The source files should not contain their own `#print axioms` or `Print Assumptions` commands: the runner appends exactly the catalog's audits. Keeping that list explicit also makes missing declarations fail the build.

Run the selected suite through `verify.py --example <name>`. Copy the result directory into versioned evidence only after every claimed backend passes. Preserve the source hash and tool version. The script reports source builds; it does not establish translation equivalence automatically.

## How to use AI here

Give the model the statement card, the original proof, and the target system's compiler output. Ask it to preserve the statement and supply a proof. If it proposes changing the assumptions, review that as a mathematical change, not as a harmless compiler fix.

A useful instruction is:

> Translate this exact statement and proof idea. Preserve domains, quantifiers and assumptions. Do not add axioms or unfinished proof placeholders. Run the target checker. Explain any statement mismatch before changing the target.

A successful build settles whether the submitted proof is accepted by that system. Inspecting the statement settles whether it answered your question.

## A failure can be a useful lesson

Try changing the strip exercise's conclusion from ≤1/4 to <1/4 while keeping the upper bound x≤3/4. The stronger statement is false: take Z={1/4,3/4} and x=3/4. Its distance from 1/2 is exactly 1/4. The solution is to restore ≤, or strengthen the hypotheses if that is mathematically justified. Adding more tactics cannot prove a false universal statement in a consistent system.

Try dropping one initial value from recurrence uniqueness. Even with P=Q=1, sequences with the same value at zero can differ at one and thereafter. Both initial values are needed for this general second-order statement.

These exercises show why the library records exact statements as well as prover counts.
