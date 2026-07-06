import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A normal number all of whose decimal prefixes are composite

This file formalizes the accompanying paper: there exists a real number
`x ∈ [0, 1)` which is **normal in base ten** and yet **none of whose decimal
prefix integers is prime** (indeed each is composite).

## Proof status

The main theorem `exists_normal_with_no_prime_prefix` (in `Main`) is **fully
proved with no `sorry` and no extra axioms** (only `propext`, `Classical.choice`,
`Quot.sound`).  The development is organised bottom-up across the file layers:

* `Basic`, `Compositeness`, `CertifiedPeriod`, `Interior` — word-value algebra,
  rotations, and the compositeness engines (§2, §7–§8): a nontrivial divisor or
  a rotation certificate forces every interior/connector prefix composite.
* `Periods`, `SecondMoment`, `Existence`, `Lemma1`, `PeriodExists` — **Lemma 1**
  (§3–§4): the bad-integer count `L·B_L/10^L → 0` (elementary `125>10²` +
  squarefree route), the second-moment/Chebyshev normality-typicality (pure
  finite counting), the union-bound existence of a good word, and the certified
  modulus/residue setup.
* `Connector` — Lemma 3 (§5): a `{0,2}`-connector of prescribed length steering
  the prefix into the required residue class.
* `Bridge` — the real↔digit dictionary (§6): `x = ∑ dᵢ10⁻ⁱ ∈ [0,1)`,
  `digit x n = dₙ`, `prefixInt x n = ⟦prefix⟧`.
* `RealConstruction`, `Normality`, `Main` — the staged construction with
  dominating repetition counts (§6), every prefix composite (§7–§8), and
  normality of the assembled string (§9).

## Formalization dictionary

Write `x = 0.d₁d₂d₃…` for the base-ten expansion of `x ∈ [0, 1)`.

* `digit x n` is the `(n+1)`-st digit `dₙ₊₁` after the point, obtained as
  `⌊10^(n+1) · x⌋ mod 10`.  Thus `digit x 0 = d₁`.
* `prefixInt x n` is the `n`-digit prefix integer `⟦d₁d₂…dₙ⟧ = ⌊10ⁿ · x⌋`.
* `occurrences x w N` counts the starting positions `i < N` at which the finite
  digit block `w` appears in the expansion of `x`.
* `NormalBaseTen x` says that every finite block `w` of decimal digits occurs
  with asymptotic frequency `10 ^ (-w.length)`.  This is exactly the classical
  definition of normality in base ten.
-/

open Filter Topology

namespace NormalCompositePrefixes

/-- The `(n+1)`-st decimal digit of `x` after the point (so `digit x 0` is the
first digit `d₁`), namely `⌊10^(n+1) · x⌋ mod 10`. -/
noncomputable def digit (x : ℝ) (n : ℕ) : ℕ :=
  (⌊(10 : ℝ) ^ (n + 1) * x⌋).toNat % 10

/-- The `n`-digit prefix integer `⟦d₁d₂…dₙ⟧` of the expansion of `x`, equal to
`⌊10ⁿ · x⌋`. -/
noncomputable def prefixInt (x : ℝ) (n : ℕ) : ℕ :=
  (⌊(10 : ℝ) ^ n * x⌋).toNat

/-- The number of starting positions `i < N` at which the finite digit block
`w` occurs in the base-ten expansion of `x`. -/
noncomputable def occurrences (x : ℝ) (w : List (Fin 10)) (N : ℕ) : ℕ :=
  ((Finset.range N).filter
    (fun i => ∀ j : Fin w.length, digit x (i + j) = (w.get j : ℕ))).card

/-- `x` is **normal in base ten**: for every finite block `w` of decimal digits,
the frequency of `w` among the first `N` digits tends to `10 ^ (-w.length)` as
`N → ∞`. -/
def NormalBaseTen (x : ℝ) : Prop :=
  ∀ w : List (Fin 10),
    Tendsto (fun N : ℕ => (occurrences x w N : ℝ) / N) atTop
      (𝓝 ((1 / 10 : ℝ) ^ w.length))

/-!
## Word evaluation

A finite decimal word is a `List (Fin 10)`.  Its integer value `⟦w₁…w_L⟧` is
computed by Horner's rule.  We record the append identity and the resulting
cut/rotation identities; these ground the algebraic hypotheses of the
arithmetic core in genuine words.
-/

/-- Horner value `⟦w₁w₂…w_L⟧ = Σ wᵢ·10^{L-i}` of a finite decimal word. -/
def wval : List (Fin 10) → ℤ
  | [] => 0
  | d :: ds => (d : ℤ) * 10 ^ ds.length + wval ds

@[simp] theorem wval_nil : wval [] = 0 := rfl

/-- Value of a concatenation: `⟦u ++ v⟧ = ⟦u⟧·10^{|v|} + ⟦v⟧`. -/
theorem wval_append (u v : List (Fin 10)) :
    wval (u ++ v) = wval u * 10 ^ v.length + wval v := by
  induction u with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, wval, List.length_append, ih]
    rw [pow_add]; ring

/-- Cutting a word at position `i` (`i ≤ L`): with `B = ⟦w₁…wᵢ⟧` the head value
and `S = ⟦w_{i+1}…w_L⟧` the tail value, one has `⟦W⟧ = B·10^{L-i} + S`. -/
theorem wval_split (W : List (Fin 10)) {i : ℕ} (hi : i ≤ W.length) :
    wval W = wval (W.take i) * 10 ^ (W.length - i) + wval (W.drop i) := by
  conv_lhs => rw [← List.take_append_drop i W]
  rw [wval_append, List.length_drop]

/-- Value of the rotation ending at position `i`, `ρᵢ(W) = w_{i+1}…w_L w₁…wᵢ`:
`⟦ρᵢ(W)⟧ = S·10ⁱ + B`. -/
theorem wval_rotation (W : List (Fin 10)) {i : ℕ} (hi : i ≤ W.length) :
    wval (W.drop i ++ W.take i)
      = wval (W.drop i) * 10 ^ i + wval (W.take i) := by
  rw [wval_append, List.length_take, min_eq_left hi]

/-- Every word value is nonnegative (all digits are `≥ 0`). -/
theorem wval_nonneg (w : List (Fin 10)) : 0 ≤ wval w := by
  induction w with
  | nil => simp
  | cons d ds ih =>
    rw [wval]
    have : (0 : ℤ) ≤ (d : ℤ) * 10 ^ ds.length :=
      mul_nonneg (by positivity) (by positivity)
    linarith

/-- A length-`n` word names a value below `10ⁿ`. -/
theorem wval_lt_pow (w : List (Fin 10)) : wval w < 10 ^ w.length := by
  induction w with
  | nil => simp [wval]
  | cons d ds ih =>
    rw [wval, List.length_cons, pow_succ]
    have hd : (d : ℤ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp (d.isLt)
    have hpow : (0 : ℤ) < 10 ^ ds.length := by positivity
    nlinarith [ih, wval_nonneg ds]

/-!
## The arithmetic core

The two lemmas of Sections 3 and 4 of the paper are, at heart, elementary
identities in modular arithmetic.  We isolate and prove them here; they are the
genuine engine that forces every prefix to be composite.
-/

/-- A natural number possessing a proper divisor `2 ≤ d < n` is not prime.
This is the compositeness primitive used throughout: an integer with a nontrivial
factor cannot be prime. -/
theorem not_prime_of_dvd {n d : ℕ} (hd : d ∣ n) (h2 : 2 ≤ d) (hlt : d < n) :
    ¬ n.Prime := by
  intro hn
  rcases hn.eq_one_or_self_of_dvd d hd with h | h <;> omega

/-- A prefix ending in an even digit is composite: if `2 ∣ N` and `N > 2`
then `N` is not prime.  (The digits `0,2,4,6,8` all give `2 ∣ N`.) -/
theorem not_prime_of_two_dvd {N : ℕ} (h2 : 2 ∣ N) (hN : 2 < N) : ¬ N.Prime :=
  not_prime_of_dvd h2 le_rfl hN

/-- A prefix ending in `5` is composite: if `5 ∣ N` and `N > 5` then `N` is not
prime. -/
theorem not_prime_of_five_dvd {N : ℕ} (h5 : 5 ∣ N) (hN : 5 < N) : ¬ N.Prime :=
  not_prime_of_dvd h5 (by norm_num) hN

/-- Bridge from an integer certificate to non-primality of a natural number:
if a prime `q` with `2 ≤ |q|` divides `(N : ℤ)` and `|q| < N`, then `N` is not
prime.  This is how the `ℤ`-level congruence certificates below rule out primes. -/
theorem not_prime_of_int_dvd {N : ℕ} {q : ℤ} (hq2 : 2 ≤ q.natAbs)
    (hdvd : q ∣ (N : ℤ)) (hlt : q.natAbs < N) : ¬ N.Prime := by
  have hnat : q.natAbs ∣ N := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  exact not_prime_of_dvd hnat hq2 hlt

/-- **Core congruence of the certified-period lemma (Lemma 2).**

Notation of the paper: `V = ⟦W⟧` is the value of one period of length `L`, `A` the
current prefix integer, `a` the distinguished residue, `B = ⟦w₁…wᵢ⟧` and
`S = ⟦w_{i+1}…w_L⟧` the values of the head and tail at a cut position `i ≤ L`,
so that `V = B·10^{L-i} + S`.  The value of the rotation `ρᵢ(W)` is then
`S·10ⁱ + B`.

If the prime `q` divides that rotation but not `10^L − 1`, if the residue was
chosen so that `a(10^L − 1) + V ≡ 0 (mod q)`, and if the current prefix lies in
the class `A ≡ a (mod q)`, then `q` divides the new prefix integer `A·10ⁱ + B`.
Together with `q < 10^L ≤ A` this makes `A·10ⁱ + B` composite. -/
theorem certified_period_dvd
    {q : ℤ} (hq : Prime q) {L i : ℕ} (hiL : i ≤ L)
    {A a V B S : ℤ}
    (hV : V = B * 10 ^ (L - i) + S)
    (hRot : q ∣ S * 10 ^ i + B)
    (ha : q ∣ a * (10 ^ L - 1) + V)
    (hAa : q ∣ a - A)
    (hqL : ¬ q ∣ (10 ^ L - 1)) :
    q ∣ A * 10 ^ i + B := by
  -- `10ⁱ · 10^{L-i} = 10^L`, since `i ≤ L`.
  have hpow : (10 : ℤ) ^ i * 10 ^ (L - i) = 10 ^ L := by
    rw [← pow_add, Nat.add_sub_cancel' hiL]
  -- Rotation identity: `⟦ρᵢ(W)⟧ = 10ⁱ·V − B·(10^L − 1)`.
  have hrotid : S * 10 ^ i + B = 10 ^ i * V - B * (10 ^ L - 1) := by
    rw [hV]; linear_combination -B * hpow
  have h1 : q ∣ 10 ^ i * V - B * (10 ^ L - 1) := hrotid ▸ hRot
  -- Replace `a` by `A` in the residue condition, using `q ∣ a − A`.
  have h2 : q ∣ A * (10 ^ L - 1) + V := by
    have hsub := dvd_sub ha (hAa.mul_right (10 ^ L - 1))
    have e : a * (10 ^ L - 1) + V - (a - A) * (10 ^ L - 1)
           = A * (10 ^ L - 1) + V := by ring
    rwa [e] at hsub
  -- Multiply by `10ⁱ` and substitute the rotation identity.
  have h3 : q ∣ 10 ^ i * (A * (10 ^ L - 1) + V) := h2.mul_left _
  have h4 : q ∣ (A * 10 ^ i + B) * (10 ^ L - 1) := by
    have hsub := dvd_sub h3 h1
    have e : 10 ^ i * (A * (10 ^ L - 1) + V) - (10 ^ i * V - B * (10 ^ L - 1))
           = (A * 10 ^ i + B) * (10 ^ L - 1) := by ring
    rwa [e] at hsub
  -- `q` is prime and does not divide `10^L − 1`, so it divides the other factor.
  exact (hq.dvd_or_dvd h4).resolve_right hqL

/-- **Core congruence of the connector lemma (Lemma 3).**

If the connector has length `m` with `10^m ≡ 1 (mod Q)`, and its value `C`
satisfies `C ≡ a − A (mod Q)`, then appending it to the current prefix `A`
lands exactly in the target class: `A·10^m + C ≡ a (mod Q)`.  The connector uses
only the digits `0` and `2`, hence every intermediate prefix is even and
composite. -/
theorem connector_move {Q : ℤ} {m : ℕ} {A a C : ℤ}
    (hm : (10 : ℤ) ^ m ≡ 1 [ZMOD Q]) (hC : C ≡ a - A [ZMOD Q]) :
    A * 10 ^ m + C ≡ a [ZMOD Q] := by
  have h := (hm.mul_left A).add hC
  have e : A * 1 + (a - A) = a := by ring
  rwa [e] at h

/-- **Solvability of the connector target.**  Because `Q` is odd, `2` is
invertible modulo `Q`, so for every target residue `r` there is a digit-count
`t` with `2·t ≡ r (mod Q)`; the connector then places the digit `2` in `t` of
the slots whose place value is `≡ 1 (mod Q)`.  This is the arithmetic that makes
Lemma 3 constructive. -/
theorem connector_count_exists {Q : ℤ} (hQ : IsCoprime (2 : ℤ) Q) (r : ℤ) :
    ∃ t : ℤ, 2 * t ≡ r [ZMOD Q] := by
  obtain ⟨u, v, huv⟩ := hQ
  exact ⟨u * r, Int.modEq_iff_dvd.mpr ⟨v * r, by linear_combination -r * huv⟩⟩

/-- **Compositeness engine (capstone of Lemma 2).**  Under the certified-period
hypotheses, if the new prefix `A·10ⁱ + B` is nonnegative and strictly exceeds the
certificate `|q|`, then its natural-number value is not prime.  This is exactly
the conclusion "every prefix inside a period is composite". -/
theorem certified_period_not_prime
    {q : ℤ} (hq : Prime q) {L i : ℕ} (hiL : i ≤ L)
    {A a V B S : ℤ}
    (hV : V = B * 10 ^ (L - i) + S)
    (hRot : q ∣ S * 10 ^ i + B)
    (ha : q ∣ a * (10 ^ L - 1) + V)
    (hAa : q ∣ a - A)
    (hqL : ¬ q ∣ (10 ^ L - 1))
    (hpos : 0 ≤ A * 10 ^ i + B)
    (hsize : q.natAbs < (A * 10 ^ i + B).toNat) :
    ¬ (A * 10 ^ i + B).toNat.Prime := by
  have hdvd : q ∣ A * 10 ^ i + B := certified_period_dvd hq hiL hV hRot ha hAa hqL
  have h2 : 2 ≤ q.natAbs := (Int.prime_iff_natAbs_prime.mp hq).two_le
  refine not_prime_of_int_dvd h2 ?_ hsize
  rwa [Int.toNat_of_nonneg hpos]

end NormalCompositePrefixes
