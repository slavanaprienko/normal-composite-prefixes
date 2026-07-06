import NormalCompositePrefixes.RealConstruction
import NormalCompositePrefixes.Bridge
import NormalCompositePrefixes.Normality

/-!
# Main theorem

Assembling the pieces: the real number `x = digitSeqVal Dseq` built from the
staged digit sequence is in `[0,1)`, has first digit `4`, every prefix integer
composite (§7–§8, via `Dseq_composite` and the bridge), and is normal in base
ten (§9).  Only the normality conjunct remains open.
-/

open NormalCompositePrefixes NormalCompositePrefixes.Real

namespace NormalCompositePrefixes

/-- **Main theorem.**  There is a real number `x ∈ [0, 1)` that is normal in
base ten, whose first digit is `4`, and every one of whose decimal prefix
integers is composite -- in particular, none of them is prime. -/
theorem exists_normal_with_no_prime_prefix :
    ∃ x : ℝ,
      x ∈ Set.Ico (0 : ℝ) 1 ∧
      digit x 0 = 4 ∧
      NormalBaseTen x ∧
      ∀ n : ℕ, 1 ≤ n → ¬ (prefixInt x n).Prime := by
  refine ⟨digitSeqVal Dseq, ?_, ?_, ?_, ?_⟩
  · exact digitSeqVal_mem_Ico Dseq Dseq_ne9
  · rw [digit_eq Dseq Dseq_ne9 0, Dseq_zero]; rfl
  · exact normal_Dseq
  · intro n hn
    rw [prefixInt_eq Dseq Dseq_ne9 n]
    exact Dseq_composite n hn

end NormalCompositePrefixes
