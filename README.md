# A Normal Number Whose Decimal Prefixes Are All Composite

There is a real number that is normal in base ten and yet has no prime among its
decimal prefix integers — in fact every prefix integer is composite, and the
leading digit may be prescribed to be `4`. This repository contains both the
mathematical argument and a complete, machine-checked Lean 4 proof.

## Contents

- **[`paper.tex`](paper.tex)** ([`paper.pdf`](paper.pdf)) — the paper, where the
  mathematical argument is written out in full (Sections 2–9: notation, the
  probabilistic construction of certified periods, the certified-period and
  connector lemmas, the assembly of the digit string, compositeness, and
  normality).
- **[`lean/`](lean)** — the Lean 4 / Mathlib formalization of that argument. The
  main theorem `exists_normal_with_no_prime_prefix` is in
  [`lean/NormalCompositePrefixes/Main.lean`](lean/NormalCompositePrefixes/Main.lean);
  it is proved with no `sorry` and no axioms beyond Lean's standard `propext`,
  `Classical.choice`, `Quot.sound`. The module map is in the *Approach* section
  below, and build instructions are in *Building*.

## Motivation

On 4 July 2026, the account
[@abakcus](https://x.com/abakcus/status/2073625895546323325) observed that the
first 38 digits of π, read as the integer
`31415926535897932384626433832795028841`, form a prime. In the thread, Joel
David Hamkins asked whether such *prime prefixes* occur infinitely often in the
decimal expansion of π, and whether the (conjectural) normality of π could be
used to prove it. As Thomas Bloom noted, a simple heuristic suggests the answer
is yes — the `n`-digit prefix has magnitude about `10ⁿ`, so by the prime number
theorem it is prime with "probability" about `1/(n·log 10)`, and `∑ 1/n`
diverges — but turning this heuristic into a proof requires more than the
statistical distribution of the digits.

This repository shows that **normality alone cannot suffice**: there exists a
real number that is normal in base ten and yet has *no* prime prefix at all —
every prefix integer is composite. Hence any proof that π, or any other specific
normal number, has infinitely many prime prefixes must appeal to arithmetic
information beyond normality.

> **Note.** The accompanying paper bounds the number of "bad" integers below
> `10^L` (§3) using Stirling's formula and a binomial-entropy estimate to get
> `#{bad} = exp(o(L))`. The formalization instead uses a more elementary route
> that is fully constructive in Lean: the linear bound `ω(10^L−1) ≤ L/2 + 98`
> (from `(s+1)! ≥ 100^{s−98}`, so that `100^{s−98} = 10^{2(s−98)} ≤ 10^L` is a
> bare comparison of powers of ten, `100 = 10²`), and a squarefree decomposition
> `n = u²a` giving `#{bad} ≤ 2^{ω(10^L−1)}·√(10^L) = O(10^{0.651·L})`. This is a
> genuine simplification — no Stirling estimate, no logarithms — and §3 of the
> accompanying paper has been updated to match.

## Result

We construct a real number `x` and prove

```
theorem exists_normal_with_no_prime_prefix :
    ∃ x : ℝ,
      x ∈ Set.Ico (0 : ℝ) 1 ∧          -- x lies in [0, 1)
      digit x 0 = 4 ∧                   -- its first decimal digit is 4
      NormalBaseTen x ∧                 -- x is normal in base ten
      ∀ n : ℕ, 1 ≤ n → ¬ (prefixInt x n).Prime   -- no prefix integer is prime
```

Here, writing `x = 0.d₁d₂d₃…`, the map `digit x n` is the `(n+1)`-st digit `dₙ₊₁`,
`prefixInt x n = ⟦d₁d₂…dₙ⟧` is the `n`-digit prefix integer `⌊10ⁿ·x⌋`, and
`NormalBaseTen x` is the classical definition of base-ten normality: every finite
block `w` of decimal digits occurs among `d₁d₂…` with limiting frequency
`10^(−|w|)`. Since a normal number realizes every finite digit pattern with the
correct frequency, this shows that the arithmetic obstruction "no prefix is
prime" is compatible with the strongest possible form of digit-level randomness.

The main theorem is `exists_normal_with_no_prime_prefix` in
`lean/NormalCompositePrefixes/Main.lean`. The proof uses no `sorry` and no custom
axioms — only Lean's standard `propext`, `Classical.choice`, `Quot.sound`.

## Approach

Writing a finite decimal word `W = w₁…w_L` for a `List (Fin 10)` and `⟦W⟧` for the
integer it names (`wval`), the construction combines a probabilistic choice of
long "statistically normal" periods, a congruence certificate that forces
compositeness under repetition, and an even-digit connector that steers the
running prefix into a required residue class. The formalization is organized
bottom-up across the following files (all under `lean/NormalCompositePrefixes/`).

- **`Basic.lean`** — word-value algebra and the arithmetic core: `wval` with
  `wval_append`, `wval_split`, `wval_rotation`, `wval_nonneg`, `wval_lt_pow`; the
  compositeness primitives `not_prime_of_dvd`, `not_prime_of_int_dvd`; the
  certified-period congruences `certified_period_dvd` and
  `certified_period_not_prime`; and the definitions `digit`, `prefixInt`,
  `occurrences`, `NormalBaseTen`.
- **`Compositeness.lean`** — last-digit divisibility (`wval_snoc`,
  `two_dvd_wval_snoc`, `five_dvd_wval_snoc_five`): a word ending in an even digit
  or `5` names an integer divisible by `2` or `5`.
- **`CertifiedPeriod.lean`** — class preservation: `certified_period_returns` and
  `iterPeriod_mem_class`, so the distinguished residue class survives any number
  of full period copies.
- **`Interior.lean`** — the compositeness engine (§7–§8): `interior_not_prime`
  (every interior prefix of a repeated period is composite) and
  `even_prefix_not_prime` (every connector prefix is composite).
- **`Periods.lean`** — the number-theoretic count (Lemma 1, §3): the number `B_L`
  of bad integers below `10^L`, the small-`ω` bound `sOmega_le`, the squarefree
  bound `Bcount_le`, and the conclusion `badCount_ratio_tendsto : L·B_L/10^L → 0`.
- **`SecondMoment.lean`** — the probabilistic count (Lemma 1, §3), entirely by
  finite counting over `Word L = Fin L → Fin 10` (no measure theory): the cyclic
  occurrence count `occ`, `CyclicallyNormal`, the window counts
  `card_windowEq`/`sum_occ`/`sum_occ_sq_le`, Chebyshev `card_deviating_le`, and
  `card_badNormal_le` (the normality-failure fraction is `≤ 2k²·10^k/(ε²L)`).
- **`Existence.lean`** — the union bound: `wordVal`/`rot` bijections,
  `certFail_card_le` (`#{bad-rotation words} ≤ L·B_L`), and `good_word_exists` (a
  cyclically-normal, rotation-safe word exists).
- **`Lemma1.lean`** — the certified-period setup (§4): `certified_setup` builds
  the modulus `Q` (odd, coprime to `10`) and residue `a`.
- **`PeriodExists.lean`** — **Lemma 1**, assembled: `certPeriodExists` produces,
  for every `(k, ε, L₀)`, a length-`L ≥ L₀` period that is cyclically
  `(k,ε)`-normal and carries the certified-period data.
- **`Connector.lean`** — **Lemma 3** (§5): `connector_exists` and
  `connector_exists_fixed_length` construct a `{0,2}`-word of prescribed length
  landing in a target residue class (the length is fixed in advance; the digits
  depend on the incoming prefix).
- **`Bridge.lean`** — the real↔digit dictionary (§6): `digitSeqVal D = ∑ᵢ
  Dᵢ·10^(−(i+1))`, with `digitSeqVal_mem_Ico` (`x ∈ [0,1)`), `digit_eq`
  (`digit x n = Dₙ`), and `prefixInt_eq`.
- **`RealConstruction.lean`** — the staged construction: the per-stage period
  `period j`, the dominating repetition count `rep` with the domination
  inequalities `rep_dom1`/`rep_dom2`, the staged words `stageWord`, the digit
  sequence `Dseq`, and `Dseq_zero`, `Dseq_ne9`, `Dseq_composite`.
- **`Normality.lean`** — **normality** (§9): `listCount_blockPow`, the bridge
  `cycCount_eq_occ` (list cyclic counts equal the `Fin`-indexed `occ`),
  `cyc_freq_close`, the domination limit `listCount_freq_tendsto`, and
  `normal_Dseq`.
- **`Main.lean`** — the main theorem.

The proof proceeds in three layers.

1. **Certified periods exist** (`certPeriodExists` in `PeriodExists.lean`). A
   uniformly random length-`L` word is *rotation-certified* — every rotation
   ending in an odd digit has a prime factor not dividing `10^L−1` — with
   probability `1 − o(1)`, because bad integers are rare (`badCount_ratio_tendsto`,
   §3 counting core). It is simultaneously cyclically `(k,ε)`-normal with
   probability `1 − o(1)` by a second-moment/Chebyshev argument
   (`card_badNormal_le`). A union bound (`good_word_exists`) gives a word with
   both properties, and `certified_setup` turns its certificates into a modulus
   `Q` and residue `a` with `Q ∣ a(10^L−1) + ⟦W⟧`.

2. **The construction** (`stageWord`, `Dseq` in `RealConstruction.lean`). Starting
   from `[4]`, at each stage `j` a fixed-length `{0,2}`-connector
   (`connector_exists_fixed_length`) steers the running prefix into the class
   `aⱼ (mod Qⱼ)`, after which `Rⱼ` copies of the certified period `Wⱼ` are
   appended, with `Rⱼ` chosen (via `rep_dom1`/`rep_dom2`) to dominate the earlier
   material. Every prefix is composite (`Dseq_composite`): connector prefixes end
   in an even digit (`even_prefix_not_prime`), and interior prefixes of a period
   are divisible by a rotation certificate (`interior_not_prime`), the residue
   class being maintained by `iterPeriod_mem_class`.

3. **Normality and assembly** (`normal_Dseq` in `Normality.lean`, `Main.lean`). The
   frequency of each block `w` in `Dseq` converges to `10^(−|w|)`: the dominating
   block `Wⱼ^{Rⱼ}` contributes windows at the cyclic rate of `Wⱼ`, which is
   `10^(−|w|) + O(1/j)` by cyclic normality (`cyc_freq_close`, via
   `cycCount_eq_occ` and `listCount_blockPow`), and the domination inequalities
   make everything else a vanishing fraction (`listCount_freq_tendsto`). Together
   with the real↔digit bridge, `Main.lean` discharges all four conjuncts of
   `exists_normal_with_no_prime_prefix`.

## Building

The Lean development is in [`lean/`](lean) and requires Lean 4 (toolchain pinned
in `lean/lean-toolchain`) and Mathlib. To verify:

```
cd lean
lake exe cache get   # fetch prebuilt Mathlib oleans
lake build
```

To inspect axiom usage of the main result:

```
#print axioms NormalCompositePrefixes.exists_normal_with_no_prime_prefix
```

The output should list only `propext`, `Classical.choice`, and `Quot.sound`.

The paper is built with `tectonic paper.tex` (or any pdflatex engine); it uses
only standard `article` packages.

## References

- The accompanying paper, *A normal number whose decimal prefixes are all
  composite* ([`paper.tex`](paper.tex)), whose Sections 2–9 this repository
  formalizes.
- Borel, Émile. "Les probabilités dénombrables et leurs applications
  arithmétiques." *Rendiconti del Circolo Matematico di Palermo* 27 (1909):
  247–271. (Introduces normal numbers.)
- Champernowne, David G. "The construction of decimals normal in the scale of
  ten." *Journal of the London Mathematical Society* 8, no. 4 (1933): 254–260.
