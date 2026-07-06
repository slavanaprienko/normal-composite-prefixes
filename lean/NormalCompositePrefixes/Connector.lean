import NormalCompositePrefixes.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Layer D: the connector lemma (§5)

Given a positive odd modulus `Q` coprime to `10`, any current prefix value `A`,
any target residue `a (mod Q)`, and any length bound `m₀`, we construct a word
`C` over the digits `{0, 2}` of length `≥ m₀` with

  `A · 10^{|C|} + ⟦C⟧ ≡ a (mod Q)`.

Because `C` uses only `0` and `2`, every intermediate connector prefix is even,
hence composite (Layer B).

## Construction

Let `h ≥ 1` satisfy `10^h ≡ 1 (mod Q)` (exists by Euler, since `gcd(10,Q)=1`).
The *unit block* `Z = 0^{h-1} ++ [2]` has length `h` and `⟦Z⟧ = 2`.  Repeating a
word of block-length `h` any number of times keeps each block's contribution
`≡ ⟦block⟧ (mod Q)`, because every block sits at a place value `10^{h·j} ≡ 1`.
Thus `t` copies of `Z` give value `≡ 2t (mod Q)`.  Since `Q` is odd, `2` is a
unit mod `Q`, so we can solve `2t ≡ a − A`.  Padding with all-zero blocks makes
`|C|` as large as we wish (still a multiple of `h`, so `10^{|C|} ≡ 1`), giving
`A·10^{|C|} + ⟦C⟧ ≡ A + 2t ≡ a`.
-/

namespace NormalCompositePrefixes

open scoped List

/-- `blockPow B n` is the word `B` concatenated with itself `n` times. -/
def blockPow (B : List (Fin 10)) : ℕ → List (Fin 10)
  | 0     => []
  | n + 1 => B ++ blockPow B n

@[simp] theorem blockPow_zero (B : List (Fin 10)) : blockPow B 0 = [] := rfl

theorem blockPow_length (B : List (Fin 10)) (n : ℕ) :
    (blockPow B n).length = n * B.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [blockPow, ih]; ring

/-- Digits of a repeated block are digits of the block. -/
theorem blockPow_mem {B : List (Fin 10)} {d : Fin 10} :
    ∀ n, d ∈ blockPow B n → d ∈ B := by
  intro n hd
  induction n with
  | zero => simp [blockPow] at hd
  | succ n ih =>
    rw [blockPow, List.mem_append] at hd
    rcases hd with h | h
    · exact h
    · exact ih h

/-- **Repeated-block value modulo `Q`.**  If `10^{|B|} ≡ 1 (mod Q)` then the value
of `n` copies of `B` is `≡ n · ⟦B⟧ (mod Q)`. -/
theorem wval_blockPow_modEq {Q : ℤ} {B : List (Fin 10)}
    (hB : (10 : ℤ) ^ B.length ≡ 1 [ZMOD Q]) (n : ℕ) :
    wval (blockPow B n) ≡ n * wval B [ZMOD Q] := by
  induction n with
  | zero => simp [blockPow]
  | succ n ih =>
    have hlen : (blockPow B n).length = n * B.length := blockPow_length B n
    have hpow : (10 : ℤ) ^ (blockPow B n).length ≡ 1 [ZMOD Q] := by
      rw [hlen, mul_comm, pow_mul]
      simpa using hB.pow n
    calc
      wval (blockPow B (n + 1))
          = wval B * 10 ^ (blockPow B n).length + wval (blockPow B n) := by
            rw [blockPow, wval_append]
      _ ≡ wval B * 1 + n * wval B [ZMOD Q] := (hpow.mul_left _).add ih
      _ = (↑(n + 1)) * wval B := by push_cast; ring

/-- The unit block `0^{h-1} ++ [2]` has length `h` and value `2`. -/
def unitBlock (h : ℕ) : List (Fin 10) := List.replicate (h - 1) (0 : Fin 10) ++ [2]

theorem unitBlock_mem {h : ℕ} {d : Fin 10} (hd : d ∈ unitBlock h) : d = 0 ∨ d = 2 := by
  rw [unitBlock, List.mem_append] at hd
  rcases hd with h1 | h1
  · exact Or.inl (List.eq_of_mem_replicate h1)
  · simp at h1; exact Or.inr h1

theorem unitBlock_length {h : ℕ} (hh : 1 ≤ h) : (unitBlock h).length = h := by
  simp [unitBlock, List.length_replicate]; omega

theorem wval_unitBlock (h : ℕ) : wval (unitBlock h) = 2 := by
  rw [unitBlock, wval_append]
  have : wval (List.replicate (h - 1) (0 : Fin 10)) = 0 := by
    induction (h - 1) with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, wval]; simp [ih]
  simp [this, wval]

/-- Existence of an exponent `h ≥ 1` with `10^h ≡ 1 (mod Q)`, from `gcd(10,Q)=1`. -/
theorem exists_order_pow {Q : ℤ} (hQpos : 0 < Q) (hQ10 : IsCoprime (10 : ℤ) Q) :
    ∃ h : ℕ, 1 ≤ h ∧ (10 : ℤ) ^ h ≡ 1 [ZMOD Q] := by
  have hnatabs : Q.natAbs = Q.toNat := by omega
  have hQnat : 0 < Q.toNat := by omega
  have hcop : Nat.Coprime 10 Q.toNat := by
    have h := Int.isCoprime_iff_nat_coprime.mp hQ10
    simpa [hnatabs] using h
  refine ⟨Q.toNat.totient, Nat.totient_pos.mpr hQnat, ?_⟩
  have hmod : (10 : ℕ) ^ Q.toNat.totient ≡ 1 [MOD Q.toNat] := Nat.ModEq.pow_totient hcop
  have h2 := Int.natCast_modEq_iff.mpr hmod
  push_cast at h2
  rwa [Int.toNat_of_nonneg hQpos.le] at h2

/-- **Connector existence (Lemma 3).** -/
theorem connector_exists {Q : ℤ} (hQpos : 0 < Q) (hQodd : Odd Q)
    (hQ10 : IsCoprime (10 : ℤ) Q) (A a : ℤ) (m₀ : ℕ) :
    ∃ C : List (Fin 10),
      (∀ d ∈ C, d = 0 ∨ d = 2) ∧
      m₀ ≤ C.length ∧
      Q ∣ a - (A * 10 ^ C.length + wval C) := by
  -- Step 1: an exponent `h ≥ 1` with `10^h ≡ 1 (mod Q)`.
  obtain ⟨h, hh1, hhpow⟩ := exists_order_pow hQpos hQ10
  -- Step 2: the all-zero block of length `h`.
  have hrepl : ∀ k, wval (List.replicate k (0 : Fin 10)) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, wval]; simp [ih]
  set zeroBlock := List.replicate h (0 : Fin 10) with hzdef
  have hzlen : zeroBlock.length = h := by rw [hzdef, List.length_replicate]
  have hzval : wval zeroBlock = 0 := by rw [hzdef]; exact hrepl h
  have hzdig : ∀ d ∈ zeroBlock, d = 0 := by
    intro d hd; rw [hzdef] at hd; exact List.eq_of_mem_replicate hd
  -- Step 3: `2` is a unit mod `Q`, so solve `2·t ≡ a − A`.
  have hQ2 : IsCoprime (2 : ℤ) Q := Int.isCoprime_two_left.mpr hQodd
  obtain ⟨t, ht⟩ := connector_count_exists hQ2 (a - A)
  set n := (t % Q).toNat with hndef
  have hnt : (n : ℤ) ≡ t [ZMOD Q] := by
    rw [hndef, Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt hQpos))]
    exact Int.mod_modEq t Q
  have hn : 2 * (n : ℤ) ≡ a - A [ZMOD Q] := (hnt.mul_left 2).trans ht
  -- Step 4: assemble `C` from `n` unit blocks followed by `m₀` zero blocks.
  refine ⟨blockPow (unitBlock h) n ++ blockPow zeroBlock m₀, ?_, ?_, ?_⟩
  · -- digits are `0` or `2`
    intro d hd
    rw [List.mem_append] at hd
    rcases hd with hd | hd
    · exact unitBlock_mem (blockPow_mem n hd)
    · exact Or.inl (hzdig d (blockPow_mem m₀ hd))
  · -- length bound
    rw [List.length_append, blockPow_length, blockPow_length, unitBlock_length hh1, hzlen]
    calc m₀ ≤ m₀ * h := Nat.le_mul_of_pos_right m₀ hh1
      _ ≤ n * h + m₀ * h := Nat.le_add_left _ _
  · -- residue
    have hClen : (blockPow (unitBlock h) n ++ blockPow zeroBlock m₀).length = (n + m₀) * h := by
      rw [List.length_append, blockPow_length, blockPow_length, unitBlock_length hh1, hzlen]
      ring
    have hupow : (10 : ℤ) ^ (unitBlock h).length ≡ 1 [ZMOD Q] := by
      rw [unitBlock_length hh1]; exact hhpow
    have hzpow : (10 : ℤ) ^ zeroBlock.length ≡ 1 [ZMOD Q] := by rw [hzlen]; exact hhpow
    have h10mh : (10 : ℤ) ^ (m₀ * h) ≡ 1 [ZMOD Q] := by
      rw [mul_comm, pow_mul]; simpa using hhpow.pow m₀
    have h10C : (10 : ℤ) ^ (blockPow (unitBlock h) n ++ blockPow zeroBlock m₀).length
        ≡ 1 [ZMOD Q] := by
      rw [hClen, mul_comm, pow_mul]; simpa using hhpow.pow (n + m₀)
    have hwvalC : wval (blockPow (unitBlock h) n ++ blockPow zeroBlock m₀)
        ≡ 2 * (n : ℤ) [ZMOD Q] := by
      rw [wval_append]
      have e1 : (blockPow zeroBlock m₀).length = m₀ * h := by rw [blockPow_length, hzlen]
      rw [e1]
      calc wval (blockPow (unitBlock h) n) * 10 ^ (m₀ * h) + wval (blockPow zeroBlock m₀)
          ≡ (↑n * wval (unitBlock h)) * 1 + ↑m₀ * wval zeroBlock [ZMOD Q] :=
            ((wval_blockPow_modEq hupow n).mul h10mh).add (wval_blockPow_modEq hzpow m₀)
        _ = 2 * (n : ℤ) := by rw [wval_unitBlock, hzval]; ring
    have hXa : A * 10 ^ (blockPow (unitBlock h) n ++ blockPow zeroBlock m₀).length
        + wval (blockPow (unitBlock h) n ++ blockPow zeroBlock m₀) ≡ a [ZMOD Q] := by
      calc A * 10 ^ (blockPow (unitBlock h) n ++ blockPow zeroBlock m₀).length
            + wval (blockPow (unitBlock h) n ++ blockPow zeroBlock m₀)
          ≡ A * 1 + 2 * (n : ℤ) [ZMOD Q] := (h10C.mul_left A).add hwvalC
        _ = A + 2 * (n : ℤ) := by ring
        _ ≡ A + (a - A) [ZMOD Q] := hn.add_left A
        _ = a := by ring
    exact Int.modEq_iff_dvd.mp hXa

/-- **Fixed-length connector.**  A single length `m ≥ m₀` (depending only on `Q`,
not on the incoming prefix) such that for *every* incoming value `A` and target
`a` there is a `{0,2}`-connector of length exactly `m` landing in the class.
This uniform length is what dissolves the forward dependency when choosing the
repetition counts in the staged construction. -/
theorem connector_exists_fixed_length {Q : ℤ} (hQpos : 0 < Q) (hQodd : Odd Q)
    (hQ10 : IsCoprime (10 : ℤ) Q) (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ ∀ A a : ℤ, ∃ C : List (Fin 10),
      (∀ d ∈ C, d = 0 ∨ d = 2) ∧ C.length = m ∧ Q ∣ a - (A * 10 ^ m + wval C) := by
  obtain ⟨h, hh1, hhpow⟩ := exists_order_pow hQpos hQ10
  have hrepl : ∀ k, wval (List.replicate k (0 : Fin 10)) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, wval]; simp [ih]
  set zeroBlock := List.replicate h (0 : Fin 10) with hzdef
  have hzlen : zeroBlock.length = h := by rw [hzdef, List.length_replicate]
  have hzval : wval zeroBlock = 0 := by rw [hzdef]; exact hrepl h
  have hzdig : ∀ d ∈ zeroBlock, d = 0 := by
    intro d hd; rw [hzdef] at hd; exact List.eq_of_mem_replicate hd
  have hQ2 : IsCoprime (2 : ℤ) Q := Int.isCoprime_two_left.mpr hQodd
  -- fixed number of blocks
  set N := Q.toNat + m₀ + 1 with hNdef
  refine ⟨N * h, ?_, ?_⟩
  · calc m₀ ≤ N := by omega
      _ ≤ N * h := Nat.le_mul_of_pos_right N hh1
  · intro A a
    obtain ⟨t, ht⟩ := connector_count_exists hQ2 (a - A)
    set n := (t % Q).toNat with hndef
    have hnlt : n < Q.toNat := by
      rw [hndef]
      have h1 : t % Q < Q := Int.emod_lt_of_pos t hQpos
      have h2 : 0 ≤ t % Q := Int.emod_nonneg t (ne_of_gt hQpos)
      omega
    have hnN : n ≤ N := by omega
    have hnt : (n : ℤ) ≡ t [ZMOD Q] := by
      rw [hndef, Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt hQpos))]
      exact Int.mod_modEq t Q
    have hn : 2 * (n : ℤ) ≡ a - A [ZMOD Q] := (hnt.mul_left 2).trans ht
    refine ⟨blockPow (unitBlock h) n ++ blockPow zeroBlock (N - n), ?_, ?_, ?_⟩
    · intro d hd
      rw [List.mem_append] at hd
      rcases hd with hd | hd
      · exact unitBlock_mem (blockPow_mem n hd)
      · exact Or.inl (hzdig d (blockPow_mem (N - n) hd))
    · rw [List.length_append, blockPow_length, blockPow_length, unitBlock_length hh1, hzlen]
      have : n * h + (N - n) * h = N * h := by
        rw [← Nat.add_mul]; congr 1; omega
      exact this
    · have hClen : (blockPow (unitBlock h) n ++ blockPow zeroBlock (N - n)).length = N * h := by
        rw [List.length_append, blockPow_length, blockPow_length, unitBlock_length hh1, hzlen,
          ← Nat.add_mul]
        congr 1; omega
      have hupow : (10 : ℤ) ^ (unitBlock h).length ≡ 1 [ZMOD Q] := by
        rw [unitBlock_length hh1]; exact hhpow
      have hzpow : (10 : ℤ) ^ zeroBlock.length ≡ 1 [ZMOD Q] := by rw [hzlen]; exact hhpow
      have h10zp : (10 : ℤ) ^ ((N - n) * h) ≡ 1 [ZMOD Q] := by
        rw [mul_comm, pow_mul]; simpa using hhpow.pow (N - n)
      have h10C : (10 : ℤ) ^ (N * h) ≡ 1 [ZMOD Q] := by
        rw [mul_comm, pow_mul]; simpa using hhpow.pow N
      have hwvalC : wval (blockPow (unitBlock h) n ++ blockPow zeroBlock (N - n))
          ≡ 2 * (n : ℤ) [ZMOD Q] := by
        rw [wval_append]
        have e1 : (blockPow zeroBlock (N - n)).length = (N - n) * h := by
          rw [blockPow_length, hzlen]
        rw [e1]
        calc wval (blockPow (unitBlock h) n) * 10 ^ ((N - n) * h)
              + wval (blockPow zeroBlock (N - n))
            ≡ (↑n * wval (unitBlock h)) * 1 + ↑(N - n) * wval zeroBlock [ZMOD Q] :=
              ((wval_blockPow_modEq hupow n).mul h10zp).add (wval_blockPow_modEq hzpow (N - n))
          _ = 2 * (n : ℤ) := by rw [wval_unitBlock, hzval]; ring
      have hXa : A * 10 ^ (N * h)
          + wval (blockPow (unitBlock h) n ++ blockPow zeroBlock (N - n)) ≡ a [ZMOD Q] := by
        calc A * 10 ^ (N * h)
              + wval (blockPow (unitBlock h) n ++ blockPow zeroBlock (N - n))
            ≡ A * 1 + 2 * (n : ℤ) [ZMOD Q] := (h10C.mul_left A).add hwvalC
          _ = A + 2 * (n : ℤ) := by ring
          _ ≡ A + (a - A) [ZMOD Q] := hn.add_left A
          _ = a := by ring
      exact Int.modEq_iff_dvd.mp hXa

end NormalCompositePrefixes
