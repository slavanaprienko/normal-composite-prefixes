import NormalCompositePrefixes.Basic
import NormalCompositePrefixes.Interior
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Layer E-setup: the certified-period modulus (§4)

Given a word `W` whose every cut position `i` is already *handled* — either the
`i`-prefix value is even / divisible by `5`, or the rotation value carries a
prime certificate `qᵢ` (prime, `∤ 10^{|W|}−1`, `≠ 2, 5`, and `< 10^{|W|}`) — we
build the modulus `Q` (the product of the certificate primes) and the residue
`a` (solving `a(10^{|W|}−1) + ⟦W⟧ ≡ 0`), and repackage the data into exactly the
form `interior_not_prime` consumes.  This is the deterministic half of Lemma 1;
the probabilistic half (that such a `W` exists) feeds the `handled` hypothesis.
-/

open Finset

namespace NormalCompositePrefixes

/-- The per-position "handled" datum, before the global modulus `Q` is formed:
either an even / `5`-divisible prefix, or a raw rotation certificate `q`. -/
def Handled (W : List (Fin 10)) (i : ℕ) : Prop :=
  ((2 : ℤ) ∣ wval (W.take i) ∨ (5 : ℤ) ∣ wval (W.take i)) ∨
    ∃ q : ℤ, Prime q ∧ ¬ q ∣ (10 ^ W.length - 1) ∧
      q ∣ (wval (W.drop i) * 10 ^ i + wval (W.take i)) ∧
      ¬ q ∣ (10 : ℤ) ∧ q.natAbs < 10 ^ W.length

/-- **Certified-period setup.**  From per-position handling, produce a modulus
`Q` (odd, coprime to `10`) and a residue `a` such that every interior prefix is
covered by `interior_not_prime`'s hypothesis. -/
theorem certified_setup {W : List (Fin 10)} (hW : 1 ≤ W.length)
    (handled : ∀ i, 1 ≤ i → i ≤ W.length → Handled W i) :
    ∃ Q a : ℤ, 0 < Q ∧ Odd Q ∧ IsCoprime (10 : ℤ) Q ∧
      Q ∣ a * (10 ^ W.length - 1) + wval W ∧
      ∀ i, 1 ≤ i → i ≤ W.length →
        ((2 : ℤ) ∣ wval (W.take i) ∨ (5 : ℤ) ∣ wval (W.take i)) ∨
        ∃ q : ℤ, Prime q ∧ q ∣ Q ∧ ¬ q ∣ (10 ^ W.length - 1) ∧
          q ∣ (wval (W.drop i) * 10 ^ i + wval (W.take i)) ∧
          q.natAbs < 10 ^ W.length := by
  classical
  -- The "prime-branch" positions: those whose prefix is neither even nor 5-divisible.
  set P : Finset ℕ :=
    (Finset.Icc 1 W.length).filter
      (fun i => ¬ ((2 : ℤ) ∣ wval (W.take i) ∨ (5 : ℤ) ∣ wval (W.take i))) with hP
  -- On `P` the second disjunct of `Handled` fires, giving a prime certificate.
  have hcert : ∀ i ∈ P, ∃ q : ℤ, Prime q ∧ ¬ q ∣ (10 ^ W.length - 1) ∧
      q ∣ (wval (W.drop i) * 10 ^ i + wval (W.take i)) ∧
      ¬ q ∣ (10 : ℤ) ∧ q.natAbs < 10 ^ W.length := by
    intro i hi
    rw [hP, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hi1, hiL⟩, hno⟩ := hi
    rcases handled i hi1 hiL with h | h
    · exact absurd h hno
    · exact h
  -- Choose the certificate prime for each prime-branch position.
  choose! q hprime hndvd hdvd hn10 hlt using hcert
  -- Each chosen certificate is an odd prime coprime to `10` and to `10^L - 1`.
  have hpnat : ∀ i ∈ P, Nat.Prime (q i).natAbs := fun i hi =>
    Int.prime_iff_natAbs_prime.mp (hprime i hi)
  have hodd : ∀ i ∈ P, Odd (q i).natAbs := by
    intro i hi
    rcases (hpnat i hi).eq_two_or_odd' with h2 | hodd
    · exfalso
      refine hn10 i hi (Int.natAbs_dvd.mp ?_)
      rw [h2]; norm_num
    · exact hodd
  -- The modulus: product (as a cast of a `ℕ` product) of the certificate primes.
  set Q : ℤ := ((∏ i ∈ P, (q i).natAbs : ℕ) : ℤ) with hQ
  have hQpos : 0 < Q := by
    rw [hQ]
    have : 0 < ∏ i ∈ P, (q i).natAbs :=
      Finset.prod_pos (fun i hi => (hpnat i hi).pos)
    exact_mod_cast this
  have hQodd : Odd Q := by
    rw [hQ, Int.odd_coe_nat]
    exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one hodd
  have hQcast : Q = ∏ i ∈ P, ((q i).natAbs : ℤ) := by rw [hQ, Nat.cast_prod]
  have hQcop10 : IsCoprime (10 : ℤ) Q := by
    rw [hQcast]
    refine IsCoprime.prod_right (fun i hi => ?_)
    have hp : Prime ((q i).natAbs : ℤ) := Nat.prime_iff_prime_int.mp (hpnat i hi)
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd; exact hn10 i hi (Int.natAbs_dvd.mp hd)
  have hQcopL : IsCoprime ((10 : ℤ) ^ W.length - 1) Q := by
    rw [hQcast]
    refine IsCoprime.prod_right (fun i hi => ?_)
    have hp : Prime ((q i).natAbs : ℤ) := Nat.prime_iff_prime_int.mp (hpnat i hi)
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd; exact hndvd i hi (Int.natAbs_dvd.mp hd)
  -- Solve the residue equation `a·(10^L−1) + ⟦W⟧ ≡ 0 (mod Q)`.
  obtain ⟨u, v, huv⟩ := hQcopL
  refine ⟨Q, -(wval W) * u, hQpos, hQodd, hQcop10, ⟨wval W * v, ?_⟩, ?_⟩
  · linear_combination (-(wval W)) * huv
  · intro i hi1 hiL
    by_cases hc : (2 : ℤ) ∣ wval (W.take i) ∨ (5 : ℤ) ∣ wval (W.take i)
    · exact Or.inl hc
    · right
      have hiP : i ∈ P := by
        rw [hP, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hi1, hiL⟩, hc⟩
      refine ⟨((q i).natAbs : ℤ), Nat.prime_iff_prime_int.mp (hpnat i hiP), ?_, ?_, ?_, ?_⟩
      · rw [hQ]
        exact_mod_cast dvd_prod_of_mem (fun j => (q j).natAbs) hiP
      · intro hd; exact hndvd i hiP (Int.natAbs_dvd.mp hd)
      · exact Int.natAbs_dvd.mpr (hdvd i hiP)
      · rw [Int.natAbs_natCast]; exact hlt i hiP

end NormalCompositePrefixes
