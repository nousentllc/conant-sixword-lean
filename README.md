# Sharp recovery from six dyadic words in two eight-coordinate systems

For each of two explicit pairs of eight-dimensional operators over the 2-adic numbers, eight scalar readings of six normalized words control every input coordinate. The uniform factor two is optimal.

## Statements and proof

Six.control takes a common nonnegative upper bound b on the eight output norms. The first six input norms are at most 2b and the last two at most b/2. Each word applies a digit one, two or three times, then its opposite, and divides by two to the word length. In application order these are 01, 001, 0001, 10, 110 and 1110. The words 01 and 0001 supply two slots each. Integer matrix identities reduce the readings to a scaled matrix with a checked left inverse. The ultrametric inequality yields the bound, including injectivity at b = 0.

Six.attained constructs (1,1,0,0,0,0,0,0) in both orientations. The first coordinate has norm one and every reading has norm at most one half. No smaller uniform factor works. Independently inverting both rational observation matrices gave largest inverse-entry norm two in each.

## Scope

The uniform constant is sharp. The coordinate bounds need not all be sharp. Ambient infinite-dimensional decay, interference estimates and extension from this finite block are outside the claim.

## Source and review

Conant gasket research notes, finite dyadic word recovery. Private research notes and prior Lean development, revision 8b7f1017974cba056d6ca9d72853d3d7718b37a6. This snapshot includes the proofs needed for the stated claims. The earlier repository is private and its history cannot be independently inspected here.

Justin Candler directed the project. AI agents produced substantial portions of the mathematics, Lean code and documentation. The broader investigation used Gemini and Google Co-Scientist. OpenAI Codex adapted the earlier Lean sources to modules, isolated the statements and ran the checks. This is an agent review. No independent human review or priority claim is asserted. Novelty is unknown.

## Reproduction

Run `lake build Challenge Solution` here. On Linux with bubblewrap, run `lake comparator --paranoid`. Challenge holes mark the comparison targets. The Solution proofs permit only propositional extensionality, classical choice and quotient soundness. The repository licence is MIT.

The local macOS preflight used Lake Comparator on separate exports without a Linux sandbox. Statement and axiom comparisons passed. The same solution export passed leanchecker-paranoid, lean4lean, NanoDa, con-leche and con-ron. The export SHA-256 was `43de71a728287910a637da716693d6314697faafc2e9ecabf32f02668fbef6b5`. These are local results. Registry verification is separate.
