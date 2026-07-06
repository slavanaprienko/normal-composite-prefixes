import NormalCompositePrefixes.Basic

/-!
# Layer B: compositeness from the last digit (§2)

A finite decimal word whose last digit lies in `E = {0,2,4,5,6,8}` names an
integer divisible by `2` or `5`.  Combined with the size bound this makes every
multi-digit such prefix composite.  These are the word-level divisibility facts;
the non-primality conclusions live in `Basic` (`not_prime_of_two_dvd`, …).
-/

namespace NormalCompositePrefixes

/-- Value of a word with one digit appended: `⟦u ++ [d]⟧ = ⟦u⟧·10 + d`. -/
theorem wval_snoc (u : List (Fin 10)) (d : Fin 10) :
    wval (u ++ [d]) = wval u * 10 + (d : ℤ) := by
  rw [wval_append]
  simp [wval]

/-- If the last digit is even, the word value is even. -/
theorem two_dvd_wval_snoc (u : List (Fin 10)) {d : Fin 10} (hd : (2 : ℤ) ∣ (d : ℤ)) :
    (2 : ℤ) ∣ wval (u ++ [d]) := by
  rw [wval_snoc]
  exact ((by norm_num : (2 : ℤ) ∣ 10).mul_left (wval u)).add hd

/-- A word ending in the digit `0` is divisible by `5` (indeed by `10`). -/
theorem five_dvd_wval_snoc_zero (u : List (Fin 10)) :
    (5 : ℤ) ∣ wval (u ++ [(0 : Fin 10)]) := by
  rw [wval_snoc]
  simpa using (by norm_num : (5 : ℤ) ∣ 10).mul_left (wval u)

/-- A word ending in the digit `5` is divisible by `5`. -/
theorem five_dvd_wval_snoc_five (u : List (Fin 10)) :
    (5 : ℤ) ∣ wval (u ++ [(5 : Fin 10)]) := by
  rw [wval_snoc]
  exact ((by norm_num : (5 : ℤ) ∣ 10).mul_left (wval u)).add (by norm_num)

/-- The connector uses only digits `0` and `2`; both are even, so every
connector prefix value is even. -/
theorem two_dvd_wval_snoc_zero_or_two (u : List (Fin 10)) {d : Fin 10}
    (hd : d = 0 ∨ d = 2) : (2 : ℤ) ∣ wval (u ++ [d]) := by
  apply two_dvd_wval_snoc
  rcases hd with h | h <;> subst h <;> norm_num

end NormalCompositePrefixes
