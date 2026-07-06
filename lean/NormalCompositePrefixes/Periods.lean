import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Layer E1: few bad integers (§3, counting core)

An integer `1 ≤ n < 10^L` is **bad** if every prime dividing `n` also divides
`M_L = 10^L − 1`.  We bound the number `B_L` of bad integers and show
`L · B_L / 10^L → 0`, which is what the union bound in Lemma 1 needs.

## Strategy (elementary — no Stirling)

Let `s_L = ω(M_L)` be the number of distinct primes dividing `M_L`.

* **`s_L` is small.**  The `s_L` distinct primes are `≥ 2`, so their product is
  `≥ (s_L+1)!`, and that product divides `M_L < 10^L`.  Hence `(s_L+1)! < 10^L`.
  Since `(s+1)! ≥ 5^{s-3}` and `125 = 5³ > 10² = 100`, this forces
  `2·s_L ≤ 3L + 4`.
* **Squarefree decomposition.**  Write `n = b²·a` with `a` squarefree
  (`Nat.sq_mul_squarefree`).  If `n` is bad then `a` is a squarefree number all
  of whose primes divide `M_L`, so `a` is one of `≤ 2^{s_L}` values; and
  `b ≤ √(10^L)`.  Thus `B_L ≤ 2^{s_L}·√(10^L)`.
* **Combine.**  `B_L ≤ 2^{s_L}·√(10^L) ≤ 2^{(3L+4)/2}·10^{L/2} = O(10^{0.95 L})`,
  so `L · B_L / 10^L → 0`.
-/

open Filter Topology Finset

namespace NormalCompositePrefixes

/-- `M_L = 10^L − 1`. -/
def Mnum (L : ℕ) : ℕ := 10 ^ L - 1

/-- `s_L = ω(M_L)`, the number of distinct primes dividing `M_L`. -/
def sOmega (L : ℕ) : ℕ := (Mnum L).primeFactors.card

/-- The bad integers `1 ≤ n < 10^L` whose prime factors all divide `M_L`. -/
def badBelow (L : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (10 ^ L)).filter (fun n => n.primeFactors ⊆ (Mnum L).primeFactors)

/-- `B_L`, the count of bad integers below `10^L`. -/
def Bcount (L : ℕ) : ℕ := (badBelow L).card

/-! ### `s_L` is small -/

/-- Elementary factorial lower bound: `100^{s-98} ≤ (s+1)!` for `s ≥ 99`
(the factors `100, 101, …, s+1` are each `≥ 100`).  Using base `100 = 10²`
turns the subsequent bound on `s_L` into a bare comparison of powers of ten. -/
theorem hundred_pow_le_factorial {s : ℕ} (hs : 99 ≤ s) :
    100 ^ (s - 98) ≤ Nat.factorial (s + 1) := by
  have key : ∀ t : ℕ, 100 ^ (t + 1) ≤ Nat.factorial (t + 100) := by
    intro t
    induction t with
    | zero => simpa using Nat.self_le_factorial 100
    | succ t ih =>
      have hfac : Nat.factorial (t + 1 + 100) = (t + 101) * Nat.factorial (t + 100) := by
        have : t + 1 + 100 = (t + 100) + 1 := by omega
        rw [this, Nat.factorial_succ]
      calc 100 ^ (t + 1 + 1) = 100 * 100 ^ (t + 1) := by ring
        _ ≤ 100 * Nat.factorial (t + 100) := by gcongr
        _ ≤ (t + 101) * Nat.factorial (t + 100) := by gcongr; omega
        _ = Nat.factorial (t + 1 + 100) := hfac.symm
  have h1 : s - 98 = (s - 99) + 1 := by omega
  have h2 : s + 1 = (s - 99) + 100 := by omega
  rw [h1, h2]
  exact key (s - 99)

/-- A set of integers all `≥ 2` has product at least `(card + 1)!`. -/
private lemma prod_ge_factorial (S : Finset ℕ) (hS : ∀ x ∈ S, 2 ≤ x) :
    Nat.factorial (S.card + 1) ≤ ∏ x ∈ S, x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hE | hne
    · subst hE; simp
    · set M := S.max' hne with hMdef
      have hM : M ∈ S := S.max'_mem hne
      have hM2 : 2 ≤ M := hS M hM
      have hsub : S ⊆ Finset.Icc 2 M := by
        intro x hx
        exact Finset.mem_Icc.mpr ⟨hS x hx, S.le_max' x hx⟩
      have hcard_le : S.card ≤ M - 1 := by
        have := Finset.card_le_card hsub
        rwa [Nat.card_Icc] at this
        -- (Finset.Icc 2 M).card = M + 1 - 2 = M - 1
      have hcM : S.card + 1 ≤ M := by omega
      have hpos : 1 ≤ S.card := Finset.Nonempty.card_pos hne
      have herase : (S.erase M).card + 1 = S.card := by
        rw [Finset.card_erase_of_mem hM]; omega
      have hIH : Nat.factorial S.card ≤ ∏ x ∈ S.erase M, x := by
        have := ih (S.erase M) (Finset.erase_ssubset hM)
          (fun x hx => hS x (Finset.mem_of_mem_erase hx))
        rwa [herase] at this
      have hprod : M * ∏ x ∈ S.erase M, x = ∏ x ∈ S, x :=
        Finset.mul_prod_erase S (fun x => x) hM
      calc Nat.factorial (S.card + 1)
          = (S.card + 1) * Nat.factorial S.card := Nat.factorial_succ S.card
        _ ≤ M * Nat.factorial S.card := by gcongr
        _ ≤ M * ∏ x ∈ S.erase M, x := by gcongr
        _ = ∏ x ∈ S, x := hprod

/-- The product of the distinct primes dividing `n` is at least `(ω(n)+1)!`
(they are `ω(n)` distinct integers `≥ 2`). -/
theorem factorial_card_primeFactors_le (n : ℕ) :
    Nat.factorial (n.primeFactors.card + 1) ≤ ∏ p ∈ n.primeFactors, p := by
  apply prod_ge_factorial
  intro x hx
  exact (Nat.prime_of_mem_primeFactors hx).two_le

/-- `(s_L + 1)! ≤ 10^L`. -/
theorem factorial_sOmega_le (L : ℕ) : Nat.factorial (sOmega L + 1) ≤ 10 ^ L := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp [sOmega, Mnum, Nat.factorial]
  · have hMpos : 0 < Mnum L := by
      have : 1 < 10 ^ L := by
        calc 1 < 10 ^ 1 := by norm_num
          _ ≤ 10 ^ L := Nat.pow_le_pow_right (by norm_num) hL
      simp only [Mnum]; omega
    have hdvd : ∏ p ∈ (Mnum L).primeFactors, p ∣ Mnum L :=
      Nat.prod_primeFactors_dvd _
    have hprod_le : ∏ p ∈ (Mnum L).primeFactors, p ≤ Mnum L :=
      Nat.le_of_dvd hMpos hdvd
    calc Nat.factorial (sOmega L + 1)
        ≤ ∏ p ∈ (Mnum L).primeFactors, p := factorial_card_primeFactors_le (Mnum L)
      _ ≤ Mnum L := hprod_le
      _ ≤ 10 ^ L := Nat.sub_le _ _

/-- **`s_L` grows at most linearly:** `2·s_L ≤ L + 196`, i.e. `s_L ≤ L/2 + 98`.
This is the elementary replacement for `s_L = O(L/log L)`.  It follows from
`(s_L+1)! ≤ 10^L` and `100^{s-98} ≤ (s+1)!` by a bare comparison of powers of
ten: `100^{s-98} = 10^{2(s-98)} ≤ 10^L` forces `2(s-98) ≤ L`. -/
theorem sOmega_le (L : ℕ) : 2 * sOmega L ≤ L + 196 := by
  set s := sOmega L with hs
  rcases Nat.lt_or_ge s 99 with h99 | h99
  · omega
  · have hle : 100 ^ (s - 98) ≤ 10 ^ L :=
      le_trans (hundred_pow_le_factorial h99) (factorial_sOmega_le L)
    have hpow : (10 : ℕ) ^ (2 * (s - 98)) ≤ 10 ^ L := by
      have h100 : (100 : ℕ) ^ (s - 98) = 10 ^ (2 * (s - 98)) := by
        rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_mul]
      rwa [h100] at hle
    have hexp : 2 * (s - 98) ≤ L := (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow
    omega

/-! ### The squarefree counting bound -/

/-- **Squarefree bound on the bad count:** `B_L ≤ 2^{s_L} · √(10^L)`. -/
theorem Bcount_le (L : ℕ) : Bcount L ≤ 2 ^ sOmega L * Nat.sqrt (10 ^ L) := by
  choose a b hab hsq using Nat.sq_mul_squarefree
  set T := (Mnum L).primeFactors.powerset ×ˢ Finset.Icc 1 (Nat.sqrt (10 ^ L)) with hT
  have hcard : T.card = 2 ^ sOmega L * Nat.sqrt (10 ^ L) := by
    simp only [hT, Finset.card_product, Finset.card_powerset, Nat.card_Icc, sOmega,
      Nat.add_sub_cancel]
  rw [← hcard]
  unfold Bcount
  apply Finset.card_le_card_of_injOn (fun n => ((a n).primeFactors, b n))
  · -- MapsTo
    intro n hn
    simp only [Finset.mem_coe, badBelow, Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨hn1, hn2⟩, hnpf⟩ := hn
    have hn0 : n ≠ 0 := by omega
    have habn := hab n
    have hdvd : a n ∣ n := ⟨b n ^ 2, by rw [mul_comm]; exact habn.symm⟩
    have hbne : b n ≠ 0 := by intro h; rw [h] at habn; simp at habn; omega
    have hane : a n ≠ 0 := (hsq n).ne_zero
    rw [Finset.mem_coe, hT]
    apply Finset.mk_mem_product
    · rw [Finset.mem_powerset]
      exact (Nat.primeFactors_mono hdvd hn0).trans hnpf
    · rw [Finset.mem_Icc]
      refine ⟨Nat.pos_of_ne_zero hbne, ?_⟩
      rw [Nat.le_sqrt]
      have hbb : b n * b n ≤ n := by
        calc b n * b n = b n ^ 2 * 1 := by ring
          _ ≤ b n ^ 2 * a n := by gcongr; exact Nat.pos_of_ne_zero hane
          _ = n := habn
      omega
  · -- InjOn
    intro n hn m hm hfeq
    simp only [Prod.mk.injEq] at hfeq
    obtain ⟨hpf, hbeq⟩ := hfeq
    have han : a n = a m := by
      rw [← Nat.prod_primeFactors_of_squarefree (hsq n),
          ← Nat.prod_primeFactors_of_squarefree (hsq m), hpf]
    calc n = b n ^ 2 * a n := (hab n).symm
      _ = b m ^ 2 * a m := by rw [hbeq, han]
      _ = m := hab m

/-! ### The limit -/

/-- **Counting conclusion of Lemma 1.**  `L · B_L / 10^L → 0`: bad integers are
so rare that even after the length-`L` union over rotation positions their
proportion vanishes. -/
theorem badCount_ratio_tendsto :
    Tendsto (fun L : ℕ => (L : ℝ) * Bcount L / 10 ^ L) atTop (𝓝 0) := by
  -- Squared bound in ℕ, combining C and D.
  have hNbound : ∀ L, (Bcount L) ^ 2 ≤ 2 ^ (L + 196) * 10 ^ L := by
    intro L
    calc (Bcount L) ^ 2 ≤ (2 ^ sOmega L * Nat.sqrt (10 ^ L)) ^ 2 :=
          Nat.pow_le_pow_left (Bcount_le L) 2
      _ = (2 ^ sOmega L) ^ 2 * (Nat.sqrt (10 ^ L)) ^ 2 := by rw [mul_pow]
      _ ≤ 2 ^ (L + 196) * 10 ^ L := by
          apply Nat.mul_le_mul
          · rw [← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num) (by have := sOmega_le L; omega)
          · exact Nat.sqrt_le' _
  set r : ℕ → ℝ := fun L => (L : ℝ) * Bcount L / 10 ^ L with hr
  have hr_nonneg : ∀ L, 0 ≤ r L := by intro L; rw [hr]; positivity
  -- Real-valued squared bound by a polynomial × geometric term (ratio `1/5`).
  have hr2 : ∀ L, (r L) ^ 2 ≤ 2 ^ 196 * ((L : ℝ) ^ 2 * (2 / 10) ^ L) := by
    intro L
    have h2pow : (2 : ℝ) ^ (L + 196) = 2 ^ L * 2 ^ 196 := by rw [pow_add]
    have hBcast : ((Bcount L : ℝ)) ^ 2 ≤ 2 ^ (L + 196) * 10 ^ L := by
      have h := hNbound L
      calc ((Bcount L : ℝ)) ^ 2 = ((Bcount L ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((2 ^ (L + 196) * 10 ^ L : ℕ) : ℝ) := by exact_mod_cast h
        _ = 2 ^ (L + 196) * 10 ^ L := by push_cast; ring
    change ((L : ℝ) * Bcount L / 10 ^ L) ^ 2 ≤ 2 ^ 196 * ((L : ℝ) ^ 2 * (2 / 10) ^ L)
    rw [div_pow, mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (10 ^ L) ^ 2)]
    calc (L : ℝ) ^ 2 * (Bcount L : ℝ) ^ 2
        ≤ (L : ℝ) ^ 2 * (2 ^ (L + 196) * 10 ^ L) :=
          mul_le_mul_of_nonneg_left hBcast (by positivity)
      _ = 2 ^ 196 * ((L : ℝ) ^ 2 * (2 / 10) ^ L) * (10 ^ L) ^ 2 := by
          rw [h2pow, div_pow]; field_simp
  -- The dominating function tends to 0.
  have hg : Tendsto (fun L : ℕ => 2 ^ 196 * ((L : ℝ) ^ 2 * (2 / 10) ^ L)) atTop (𝓝 0) := by
    have hbase := tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := (2 / 10 : ℝ))
      (by norm_num) (by norm_num)
    simpa using hbase.const_mul ((2 : ℝ) ^ 196)
  -- Squeeze the square to 0, then take square roots.
  have hr2tendsto : Tendsto (fun L => (r L) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun L => sq_nonneg (r L)) hr2 hg
  have hsqrt : Tendsto (fun L => Real.sqrt ((r L) ^ 2)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hr2tendsto
    simpa [Real.sqrt_zero, Function.comp] using this
  have heq : (fun L => Real.sqrt ((r L) ^ 2)) = r := by
    funext L; rw [Real.sqrt_sq (hr_nonneg L)]
  rwa [heq] at hsqrt

end NormalCompositePrefixes
