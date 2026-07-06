import NormalCompositePrefixes.Basic
import NormalCompositePrefixes.Compositeness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Layer F: the real ↔ digit bridge (§6)

From a digit sequence `D : ℕ → Fin 10` we build the real number

  `x = digitSeqVal D = ∑' i, D i / 10^{i+1} ∈ [0, 1)`

and connect the *definitions* of `digit` and `prefixInt` (floors of `10^k · x`)
to the combinatorial word value `wval` of the length-`n` digit prefix.  The two
consumer facts are `prefixInt_eq` and `digit_eq`; everything the construction
needs about `x` factors through them.

`hD9 : ∀ N, ∃ k, N ≤ k ∧ (D k : ℕ) ≠ 9` (infinitely many non-`9` digits) rules
out the degenerate `0.999… = 1` tail; the staged construction satisfies it
because every connector contributes `0`-digits.
-/

open Filter Topology

namespace NormalCompositePrefixes

/-- The length-`n` digit prefix of `D`, as a decimal word. -/
def wordPrefix (D : ℕ → Fin 10) (n : ℕ) : List (Fin 10) := (List.range n).map D

@[simp] theorem wordPrefix_zero (D : ℕ → Fin 10) : wordPrefix D 0 = [] := rfl

theorem wordPrefix_length (D : ℕ → Fin 10) (n : ℕ) : (wordPrefix D n).length = n := by
  simp [wordPrefix]

/-- Extending the prefix by one digit appends `D n`. -/
theorem wordPrefix_succ (D : ℕ → Fin 10) (n : ℕ) :
    wordPrefix D (n + 1) = wordPrefix D n ++ [D n] := by
  simp [wordPrefix, List.range_succ]

/-- The real number named by the digit sequence. -/
noncomputable def digitSeqVal (D : ℕ → Fin 10) : ℝ := ∑' i, (D i : ℝ) / 10 ^ (i + 1)

/-- The value of the tail starting at index `n`, i.e. `∑' k, D (n+k) / 10^{k+1}`. -/
noncomputable def tailVal (D : ℕ → Fin 10) (n : ℕ) : ℝ :=
  ∑' k, (D (n + k) : ℝ) / 10 ^ (k + 1)

/-- Any digit-like series `∑ E k / 10^{k+1}` (with `E : ℕ → Fin 10`) is summable,
by geometric domination by `∑ 9/10^{k+1}`. -/
theorem digitLike_summable (E : ℕ → Fin 10) :
    Summable (fun k => (E k : ℝ) / 10 ^ (k + 1)) := by
  have hsummable_g : Summable (fun k => (9 : ℝ) / 10 ^ (k + 1)) := by
    apply Summable.congr (f := fun k => (9 / 10) * (1 / 10 : ℝ) ^ k)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (9 / 10)
    · intro k; rw [div_pow, one_pow, pow_succ]; ring
  apply Summable.of_nonneg_of_le (fun k => by positivity) ?_ hsummable_g
  intro k
  gcongr
  have h := (E k).isLt
  have hc : (E k : ℝ) = ((E k : ℕ) : ℝ) := by norm_cast
  rw [hc]
  exact_mod_cast Nat.lt_succ_iff.mp (by omega : (E k : ℕ) < 9 + 1)

/-- The digit series is summable (geometric domination by `∑ 9/10^{i+1}`). -/
theorem digitSeq_summable (D : ℕ → Fin 10) :
    Summable (fun i => (D i : ℝ) / 10 ^ (i + 1)) :=
  digitLike_summable D

/-- The tail value lies in `[0, 1)` when infinitely many later digits differ
from `9`. -/
theorem tailVal_nonneg (D : ℕ → Fin 10) (n : ℕ) : 0 ≤ tailVal D n := by
  unfold tailVal
  exact tsum_nonneg (fun k => by positivity)

theorem tailVal_lt_one (D : ℕ → Fin 10) (n : ℕ)
    (hD9 : ∀ N, ∃ k, N ≤ k ∧ (D k : ℕ) ≠ 9) : tailVal D n < 1 := by
  obtain ⟨m, hm, hne⟩ := hD9 n
  set j := m - n with hj
  have hnj : n + j = m := Nat.add_sub_cancel' hm
  have hf : Summable (fun k => (D (n + k) : ℝ) / 10 ^ (k + 1)) := digitLike_summable _
  have hg : Summable (fun k => (9 : ℝ) / 10 ^ (k + 1)) := by
    apply Summable.congr (f := fun k => (9 / 10) * (1 / 10 : ℝ) ^ k)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (9 / 10)
    · intro k; rw [div_pow, one_pow, pow_succ]; ring
  have hg_tsum : ∑' k, (9 : ℝ) / 10 ^ (k + 1) = 1 := by
    have he : (fun k => (9 : ℝ) / 10 ^ (k + 1)) = fun k => (9 / 10) * (1 / 10 : ℝ) ^ k := by
      funext k; rw [div_pow, one_pow, pow_succ]; ring
    rw [he, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hle : (fun k => (D (n + k) : ℝ) / 10 ^ (k + 1)) ≤ (fun k => (9 : ℝ) / 10 ^ (k + 1)) := by
    intro k
    dsimp
    gcongr
    have h := (D (n + k)).isLt
    have hc : (D (n + k) : ℝ) = ((D (n + k) : ℕ) : ℝ) := by norm_cast
    rw [hc]
    exact_mod_cast Nat.lt_succ_iff.mp (by omega : (D (n + k) : ℕ) < 9 + 1)
  have hstrict : (fun k => (D (n + k) : ℝ) / 10 ^ (k + 1)) j
      < (fun k => (9 : ℝ) / 10 ^ (k + 1)) j := by
    dsimp
    rw [hnj]
    gcongr
    have h := (D m).isLt
    have hc : (D m : ℝ) = ((D m : ℕ) : ℝ) := by norm_cast
    rw [hc]
    exact_mod_cast (by omega : (D m : ℕ) < 9)
  rw [tailVal]
  calc ∑' k, (D (n + k) : ℝ) / 10 ^ (k + 1)
      < ∑' k, (9 : ℝ) / 10 ^ (k + 1) := hf.tsum_lt_tsum hle hstrict hg
    _ = 1 := hg_tsum

/-- **Tail recursion.**  Peeling one digit: `10 · tail_n = D n + tail_{n+1}`. -/
theorem tailVal_succ (D : ℕ → Fin 10) (n : ℕ) :
    10 * tailVal D n = (D n : ℝ) + tailVal D (n + 1) := by
  have hsum : Summable (fun k => (D (n + k) : ℝ) / 10 ^ (k + 1)) :=
    digitLike_summable (fun k => D (n + k))
  have key : tailVal D n = (D n : ℝ) / 10 + (1 / 10) * tailVal D (n + 1) := by
    rw [tailVal, hsum.tsum_eq_zero_add]
    congr 1
    · simp
    · rw [tailVal, ← tsum_mul_left]
      apply tsum_congr
      intro k
      have hi : n + (k + 1) = (n + 1) + k := by omega
      rw [hi, pow_succ]
      ring
  rw [key]; ring

/-- **Key decomposition.**  `10^n · x = ⟦prefix⟧ + tail`, with the prefix an
integer and the tail in `[0,1)`.  Proved by induction on `n` using the tail
recursion and the snoc identity for `wval`. -/
theorem pow_mul_digitSeqVal (D : ℕ → Fin 10) (n : ℕ) :
    (10 : ℝ) ^ n * digitSeqVal D = (wval (wordPrefix D n) : ℝ) + tailVal D n := by
  induction n with
  | zero => simp [digitSeqVal, tailVal, wordPrefix]
  | succ n ih =>
    have hs := tailVal_succ D n
    have hw : (wval (wordPrefix D (n + 1)) : ℝ)
        = (wval (wordPrefix D n) : ℝ) * 10 + (D n : ℝ) := by
      rw [wordPrefix_succ, wval_snoc]; push_cast; ring
    rw [pow_succ,
      show (10 : ℝ) ^ n * 10 * digitSeqVal D = 10 * ((10 : ℝ) ^ n * digitSeqVal D) by ring,
      ih, hw]
    linarith [hs]

/-- **Floor identity.**  `⌊10^n · x⌋ = ⟦length-n prefix word⟧`. -/
theorem floor_pow_mul_eq (D : ℕ → Fin 10)
    (hD9 : ∀ N, ∃ k, N ≤ k ∧ (D k : ℕ) ≠ 9) (n : ℕ) :
    ⌊(10 : ℝ) ^ n * digitSeqVal D⌋ = wval (wordPrefix D n) := by
  have hfloor : ⌊tailVal D n⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨tailVal_nonneg D n, tailVal_lt_one D n hD9⟩
  rw [pow_mul_digitSeqVal, add_comm, Int.floor_add_intCast, hfloor, zero_add]

/-- `prefixInt x n` is the natural value of the length-`n` digit word. -/
theorem prefixInt_eq (D : ℕ → Fin 10)
    (hD9 : ∀ N, ∃ k, N ≤ k ∧ (D k : ℕ) ≠ 9) (n : ℕ) :
    prefixInt (digitSeqVal D) n = (wval (wordPrefix D n)).toNat := by
  rw [prefixInt, floor_pow_mul_eq D hD9 n]

/-- `digit x n` recovers `D n`. -/
theorem digit_eq (D : ℕ → Fin 10)
    (hD9 : ∀ N, ∃ k, N ≤ k ∧ (D k : ℕ) ≠ 9) (n : ℕ) :
    digit (digitSeqVal D) n = (D n : ℕ) := by
  rw [digit, floor_pow_mul_eq D hD9 (n + 1), wordPrefix_succ, wval_snoc]
  have hb : 0 ≤ wval (wordPrefix D n) := wval_nonneg _
  have hd : ((D n : ℕ) : ℤ) < 10 := by exact_mod_cast (D n).isLt
  have hcast : ((D n : Fin 10) : ℤ) = ((D n : ℕ) : ℤ) := by norm_cast
  rw [hcast]
  omega

/-- `x = digitSeqVal D` lies in `[0, 1)`. -/
theorem digitSeqVal_mem_Ico (D : ℕ → Fin 10)
    (hD9 : ∀ N, ∃ k, N ≤ k ∧ (D k : ℕ) ≠ 9) :
    digitSeqVal D ∈ Set.Ico (0 : ℝ) 1 := by
  have h0 : digitSeqVal D = tailVal D 0 := by
    simp [digitSeqVal, tailVal]
  rw [Set.mem_Ico, h0]
  exact ⟨tailVal_nonneg D 0, tailVal_lt_one D 0 hD9⟩

end NormalCompositePrefixes
