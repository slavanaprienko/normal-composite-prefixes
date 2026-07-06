import NormalCompositePrefixes.Basic

/-!
# Layer C⁺: the certified period across repeated copies (§4)

`Basic` proves the single-prefix engine (`certified_period_dvd`,
`certified_period_not_prime`).  Here we add the *class-preservation* step: after
appending one full copy of the period `W` (value `V`, length `L`), a prefix in
the distinguished class `a (mod Q)` returns to that class.  Iterating gives the
invariant used in the construction (§6–§8): before every copy of `W` the running
prefix lies in class `a`, so every interior prefix is composite.
-/

namespace NormalCompositePrefixes

/-- **Class preservation (Lemma 2, first half).**  If `Q ∣ a·(10^L − 1) + V`
(the defining property of the residue class) and `Q ∣ a − A`, then after
appending a full copy of the period the new prefix `A·10^L + V` is again `≡ a`. -/
theorem certified_period_returns {Q V : ℤ} {L : ℕ} {A a : ℤ}
    (ha : Q ∣ a * (10 ^ L - 1) + V) (hAa : Q ∣ a - A) :
    Q ∣ a - (A * 10 ^ L + V) := by
  have e : a - (A * 10 ^ L + V) = -(a * (10 ^ L - 1) + V) + (a - A) * 10 ^ L := by
    ring
  rw [e]
  exact (dvd_neg.mpr ha).add (hAa.mul_right _)

/-- Iterating class preservation: after appending `r` full copies of the period,
the prefix `A·10^(L·r) + V·(geometric sum)` is still `≡ a (mod Q)`.  We phrase it
via the running value `iterPeriod`. -/
def iterPeriod (L : ℕ) (V : ℤ) : ℕ → ℤ → ℤ
  | 0,     A => A
  | r + 1, A => (iterPeriod L V r A) * 10 ^ L + V

/-- The class `a (mod Q)` is preserved through any number of full periods. -/
theorem iterPeriod_mem_class {Q V : ℤ} {L : ℕ} {a : ℤ}
    (ha : Q ∣ a * (10 ^ L - 1) + V) :
    ∀ (r : ℕ) {A : ℤ}, Q ∣ a - A → Q ∣ a - iterPeriod L V r A := by
  intro r
  induction r with
  | zero => intro A hA; simpa [iterPeriod] using hA
  | succ r ih =>
    intro A hA
    have hstep := certified_period_returns ha (ih hA)
    simpa [iterPeriod] using hstep

end NormalCompositePrefixes
