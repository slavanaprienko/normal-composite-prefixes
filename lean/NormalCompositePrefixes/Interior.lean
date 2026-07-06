import NormalCompositePrefixes.Basic
import NormalCompositePrefixes.Compositeness
import NormalCompositePrefixes.CertifiedPeriod

/-!
# Layer C⁺⁺ : interior prefixes are composite (§7–8)

Given the certified-period data of one period `W` (value `⟦W⟧`, modulus `Q`,
residue `a`) and a running prefix `A` that is long (`A > 10^{|W|}`) and in class
(`Q ∣ a − A`), every prefix obtained by appending `w₁…wᵢ` (`1 ≤ i ≤ |W|`) is
composite.  The case split follows the paper: an even/`5` last digit gives a
`2`- or `5`-divisor directly (Layer B), otherwise the rotation certificate `qᵢ`
divides the prefix (`certified_period_dvd`) and `qᵢ < 10^{|W|} < A` makes it
proper.
-/

namespace NormalCompositePrefixes

/-- **Every interior prefix is composite.**  `hcase` packages the two ways the
`i`-th prefix is handled: either its value is even / divisible by `5` (the
`E`-digit case), or a rotation certificate `q` (a prime dividing `Q` but not
`10^{|W|}−1`, dividing the rotation value, and below `10^{|W|}`) divides it. -/
theorem interior_not_prime
    {W : List (Fin 10)} {Q a A : ℤ} {i : ℕ}
    (hi1 : 1 ≤ i) (hiL : i ≤ W.length)
    (hQ : Q ∣ a * (10 ^ W.length - 1) + wval W)
    (hAa : Q ∣ a - A)
    (hAbig : 10 ^ W.length < A)
    (hcase : ((2 : ℤ) ∣ wval (W.take i) ∨ (5 : ℤ) ∣ wval (W.take i)) ∨
      ∃ q : ℤ, Prime q ∧ q ∣ Q ∧ ¬ q ∣ (10 ^ W.length - 1) ∧
        q ∣ (wval (W.drop i) * 10 ^ i + wval (W.take i)) ∧
        q.natAbs < 10 ^ W.length) :
    ¬ (A * 10 ^ i + wval (W.take i)).toNat.Prime := by
  have hBnn : 0 ≤ wval (W.take i) := wval_nonneg _
  have hApos : 0 < A := lt_trans (by positivity) hAbig
  have hi0 : i ≠ 0 := by omega
  have hWlen : 1 ≤ W.length := le_trans hi1 hiL
  have hge10 : (10 : ℤ) ≤ 10 ^ W.length := by
    calc (10 : ℤ) = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ W.length := pow_le_pow_right₀ (by norm_num) hWlen
  have h10i : (1 : ℤ) ≤ 10 ^ i := one_le_pow₀ (by norm_num)
  have hAle : A ≤ A * 10 ^ i := le_mul_of_one_le_right hApos.le h10i
  have hNbig : (10 : ℤ) ^ W.length < A * 10 ^ i + wval (W.take i) := by
    have : A ≤ A * 10 ^ i + wval (W.take i) := by linarith
    linarith
  have hNpos : 0 < A * 10 ^ i + wval (W.take i) := lt_trans (by positivity) hNbig
  -- bridge the size bound to `ℕ`
  have hcastpow : ((10 ^ W.length : ℕ) : ℤ) = (10 : ℤ) ^ W.length := by push_cast; ring
  rcases hcase with hEO | ⟨q, hqp, hqQ, hqL, hqrot, hqsize⟩
  · -- even / divisible by 5
    have h10idvd : (10 : ℤ) ∣ 10 ^ i := dvd_pow_self 10 hi0
    rcases hEO with h2 | h5
    · have hdvd : (2 : ℤ) ∣ A * 10 ^ i + wval (W.take i) := by
        have h2ten : (2 : ℤ) ∣ 10 ^ i := (by norm_num : (2 : ℤ) ∣ 10).trans h10idvd
        exact (h2ten.mul_left A).add h2
      refine not_prime_of_int_dvd (N := (A * 10 ^ i + wval (W.take i)).toNat)
        (q := 2) (by norm_num) ?_ ?_
      · rwa [Int.toNat_of_nonneg hNpos.le]
      · have : (2 : ℤ) < A * 10 ^ i + wval (W.take i) := by linarith
        omega
    · have hdvd : (5 : ℤ) ∣ A * 10 ^ i + wval (W.take i) := by
        have h5ten : (5 : ℤ) ∣ 10 ^ i := (by norm_num : (5 : ℤ) ∣ 10).trans h10idvd
        exact (h5ten.mul_left A).add h5
      refine not_prime_of_int_dvd (N := (A * 10 ^ i + wval (W.take i)).toNat)
        (q := 5) (by norm_num) ?_ ?_
      · rwa [Int.toNat_of_nonneg hNpos.le]
      · have : (5 : ℤ) < A * 10 ^ i + wval (W.take i) := by linarith
        omega
  · -- rotation certificate
    have ha : q ∣ a * (10 ^ W.length - 1) + wval W := hqQ.trans hQ
    have hAa' : q ∣ a - A := hqQ.trans hAa
    have hpos : 0 ≤ A * 10 ^ i + wval (W.take i) := hNpos.le
    have hsize : q.natAbs < (A * 10 ^ i + wval (W.take i)).toNat := by
      have h1 : (q.natAbs : ℤ) < (10 : ℤ) ^ W.length := by
        rw [← hcastpow]; exact_mod_cast hqsize
      have h2 : (q.natAbs : ℤ) < A * 10 ^ i + wval (W.take i) := lt_trans h1 hNbig
      omega
    exact certified_period_not_prime hqp hiL (wval_split W hiL) hqrot ha hAa' hqL hpos hsize

/-- **Connector prefixes are composite.**  A prefix `u ++ [d]` whose last digit
`d` is even and whose head has positive value (`1 ≤ ⟦u⟧`, true once the leading
digit is nonzero) is even and exceeds `2`, hence composite.  This handles every
prefix ending inside a `{0,2}`-connector. -/
theorem even_prefix_not_prime {u : List (Fin 10)} {d : Fin 10}
    (hd : (2 : ℤ) ∣ (d : ℤ)) (hu : 1 ≤ wval u) :
    ¬ (wval (u ++ [d])).toNat.Prime := by
  have hdvd : (2 : ℤ) ∣ wval (u ++ [d]) := two_dvd_wval_snoc u hd
  have hval : wval (u ++ [d]) = wval u * 10 + (d : ℤ) := wval_snoc u d
  have hdnn : (0 : ℤ) ≤ (d : ℤ) := by positivity
  have hgt : (2 : ℤ) < wval (u ++ [d]) := by rw [hval]; nlinarith
  refine not_prime_of_int_dvd (q := 2) (by norm_num) ?_ ?_
  · rwa [Int.toNat_of_nonneg (by linarith)]
  · omega

end NormalCompositePrefixes
