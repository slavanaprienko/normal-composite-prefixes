import NormalCompositePrefixes.PeriodExists
import NormalCompositePrefixes.Interior
import NormalCompositePrefixes.Connector
import NormalCompositePrefixes.Bridge

/-!
# Staged construction, compositeness only (§6–§8)

A self-contained warm-up: assemble a digit sequence `D = 4 · C₁ W₁ · C₂ W₂ · ⋯`
from a single fixed certified period (`certPeriodExists`) repeated once per stage,
joined by fixed-length connectors (`connector_exists_fixed_length`), and prove
that every prefix integer is composite (§7–§8, via `interior_not_prime` /
`even_prefix_not_prime`), that the first digit is `4`, and that infinitely many
digits differ from `9`.

This file establishes compositeness in isolation; it is superseded by
`RealConstruction`, whose `Dseq` uses varying periods and dominating repetition
counts and is therefore also normal.  The main theorem uses `RealConstruction`.
-/

open NormalCompositePrefixes

namespace NormalCompositePrefixes

open SecondMoment

/-- Bundled certified-period data: one period word `W` of length `L`, with a
modulus `Q` and residue `a` making every interior prefix composite. -/
private structure PData where
  L : ℕ
  Q : ℤ
  a : ℤ
  W : List (Fin 10)
  hWlen : W.length = L
  hLpos : 0 < L
  hQpos : 0 < Q
  hQodd : Odd Q
  hQ10 : IsCoprime (10 : ℤ) Q
  hres : Q ∣ a * (10 ^ L - 1) + wval W
  hcert : ∀ i, 1 ≤ i → i ≤ L →
    ((2 : ℤ) ∣ wval (W.take i) ∨ (5 : ℤ) ∣ wval (W.take i)) ∨
    ∃ q : ℤ, Prime q ∧ q ∣ Q ∧ ¬ q ∣ (10 ^ L - 1) ∧
      q ∣ (wval (W.drop i) * 10 ^ i + wval (W.take i)) ∧ q.natAbs < 10 ^ L

private theorem pdata_nonempty : Nonempty PData := by
  obtain ⟨L, inst, hk, W₀, Q, a, hL0, hLpos, hQpos, hQodd, hQcop, hres, hlen, hcert, hnorm⟩ :=
    certPeriodExists 1 1 (show (0 : ℝ) < 1 by norm_num)
  exact ⟨⟨L, Q, a, List.ofFn W₀, hlen, hLpos, hQpos, hQodd, hQcop, hres, hcert⟩⟩

/-- A fixed certified period used for every stage of the construction. -/
private noncomputable def pdata : PData := Classical.choice pdata_nonempty

/-- The fixed-length connector existence for `pdata`, with length `> L`. -/
private theorem connSpec :
    ∃ m : ℕ, pdata.L + 1 ≤ m ∧ ∀ A a' : ℤ, ∃ C : List (Fin 10),
      (∀ d ∈ C, d = 0 ∨ d = 2) ∧ C.length = m ∧ pdata.Q ∣ a' - (A * 10 ^ m + wval C) :=
  connector_exists_fixed_length pdata.hQpos pdata.hQodd pdata.hQ10 (pdata.L + 1)

/-- The fixed connector length `m > L`. -/
private noncomputable def clen : ℕ := connSpec.choose

private theorem clen_ge : pdata.L + 1 ≤ clen := connSpec.choose_spec.1

private theorem clen_univ : ∀ A a' : ℤ, ∃ C : List (Fin 10),
    (∀ d ∈ C, d = 0 ∨ d = 2) ∧ C.length = clen ∧ pdata.Q ∣ a' - (A * 10 ^ clen + wval C) :=
  connSpec.choose_spec.2

/-- The connector steering an incoming prefix value `A` into class `pdata.a`. -/
private noncomputable def conn (A : ℤ) : List (Fin 10) := (clen_univ A pdata.a).choose

private theorem conn_spec (A : ℤ) :
    (∀ d ∈ conn A, d = 0 ∨ d = 2) ∧ (conn A).length = clen ∧
      pdata.Q ∣ pdata.a - (A * 10 ^ clen + wval (conn A)) :=
  (clen_univ A pdata.a).choose_spec

/-- The staged words `S 0 = [4]`, `S (j+1) = S j · Cⱼ₊₁ · Wⱼ₊₁`. -/
private noncomputable def S : ℕ → List (Fin 10)
  | 0 => [(4 : Fin 10)]
  | (j + 1) => S j ++ conn (wval (S j)) ++ pdata.W

private theorem S_succ (j : ℕ) : S (j + 1) = S j ++ conn (wval (S j)) ++ pdata.W := rfl

private theorem S_prefix_succ (j : ℕ) : S j <+: S (j + 1) := by
  rw [S_succ]
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

private theorem S_mono {i j : ℕ} (h : i ≤ j) : S i <+: S j := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.le_zero.mp h; exact List.prefix_rfl
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
    · exact (ih (Nat.lt_succ_iff.mp h')).trans (S_prefix_succ j)
    · subst h'; exact List.prefix_rfl

private theorem S_length_succ (j : ℕ) :
    (S (j + 1)).length = (S j).length + clen + pdata.L := by
  rw [S_succ, List.length_append, List.length_append, (conn_spec (wval (S j))).2.1,
    pdata.hWlen]

private theorem S_length_ge (j : ℕ) : j + 1 ≤ (S j).length := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    have hc : pdata.L + 1 ≤ clen := clen_ge
    rw [S_length_succ]; omega

private theorem pre4 (j : ℕ) : [(4 : Fin 10)] <+: S j := by
  induction j with
  | zero => exact List.prefix_rfl
  | succ j ih => exact ih.trans (S_prefix_succ j)

private theorem four_le_wval_S (j : ℕ) : (4 : ℤ) ≤ wval (S j) := by
  obtain ⟨t, ht⟩ := pre4 j
  rw [← ht, wval_append]
  have h1 : wval [(4 : Fin 10)] = 4 := by simp [wval]
  have h2 : (0 : ℤ) ≤ wval t := wval_nonneg t
  have h3 : (1 : ℤ) ≤ 10 ^ t.length := one_le_pow₀ (by norm_num)
  rw [h1]; nlinarith [h2, h3]

/-- The digit sequence: `D n` is the `n`-th digit of the (eventually stable)
staged words. -/
private noncomputable def D : ℕ → Fin 10 := fun n => (S (n + 1)).getD n 0

private theorem getD_S (j n : ℕ) (hn : n < (S j).length) : (S j).getD n 0 = D n := by
  have hn1 : n < (S (n + 1)).length := by have := S_length_ge (n + 1); omega
  have e1 : (S j).getD n 0 = (S j)[n]'hn := (List.getElem_eq_getD (h := hn) 0).symm
  have e2 : D n = (S (n + 1))[n]'hn1 := by
    simp only [D]; exact (List.getElem_eq_getD (h := hn1) 0).symm
  rw [e1, e2]
  rcases le_total j (n + 1) with h | h
  · exact (S_mono h).getElem hn
  · exact ((S_mono h).getElem hn1).symm

private theorem wordPrefix_eq_take (j n : ℕ) (hn : n ≤ (S j).length) :
    wordPrefix D n = (S j).take n := by
  apply List.ext_getElem
  · rw [wordPrefix_length, List.length_take]; omega
  · intro k hk1 hk2
    rw [wordPrefix_length] at hk1
    have hkS : k < (S j).length := lt_of_lt_of_le hk1 hn
    have hL : (wordPrefix D n)[k] = D k := by
      simp only [wordPrefix, List.getElem_map, List.getElem_range]
    have hR : ((S j).take n)[k] = D k := by
      rw [List.getElem_take, ← getD_S j k hkS]
      exact List.getElem_eq_getD 0
    rw [hL, hR]

private theorem D_zero : D 0 = 4 := by
  have h0 : 0 < (S 1).length := by have := S_length_ge 1; omega
  have hp : (S 1)[0]'h0 = (4 : Fin 10) := by
    have := ((pre4 1).getElem (i := 0) (by simp)).symm
    simpa using this
  change (S 1).getD 0 0 = 4
  rw [← List.getElem_eq_getD (h := h0)]
  exact hp

private theorem D9 : ∀ N : ℕ, ∃ m, N ≤ m ∧ (D m : ℕ) ≠ 9 := by
  intro N
  have hclen1 : 1 ≤ clen := by have := clen_ge; have := pdata.hLpos; omega
  have hClen : (conn (wval (S N))).length = clen := (conn_spec (wval (S N))).2.1
  have hTlen : (S N).length < (S N ++ conn (wval (S N))).length := by
    rw [List.length_append, hClen]; omega
  have hTpre : (S N ++ conn (wval (S N))) <+: S (N + 1) := by
    rw [S_succ]; exact List.prefix_append _ _
  have hbaselt : (S N).length < (S (N + 1)).length := lt_of_lt_of_le hTlen hTpre.length_le
  have hCpos : 0 < (conn (wval (S N))).length := by rw [hClen]; omega
  refine ⟨(S N).length, by have := S_length_ge N; omega, ?_⟩
  have h2 : (S N ++ conn (wval (S N)))[(S N).length]'hTlen
      = (conn (wval (S N)))[0]'hCpos := by
    rw [List.getElem_append_right (le_refl _)]; simp
  have hkey : D (S N).length = (conn (wval (S N)))[0]'hCpos :=
    calc D (S N).length
        = (S (N + 1)).getD (S N).length 0 := (getD_S (N + 1) _ hbaselt).symm
      _ = (S (N + 1))[(S N).length]'hbaselt := (List.getElem_eq_getD 0).symm
      _ = (S N ++ conn (wval (S N)))[(S N).length]'hTlen := (hTpre.getElem hTlen).symm
      _ = (conn (wval (S N)))[0]'hCpos := h2
  rw [hkey]
  have hmem : (conn (wval (S N)))[0]'hCpos ∈ conn (wval (S N)) := List.getElem_mem hCpos
  rcases (conn_spec (wval (S N))).1 _ hmem with h | h
  · rw [h]; decide
  · rw [h]; decide

/-- **Compositeness of every staged prefix.**  For each stage `j`, every prefix
of length `1 ≤ n ≤ |S j|` names a composite integer.  Proof by induction on `j`
with a three-way case split (already-covered prefix, prefix ending inside the
stage connector, prefix ending inside the stage period). -/
private theorem P : ∀ j n, 1 ≤ n → n ≤ (S j).length →
    ¬ (wval ((S j).take n)).toNat.Prime := by
  intro j
  induction j with
  | zero =>
    intro n hn1 hn2
    have hn : n = 1 := by simp only [S, List.length_singleton] at hn2; omega
    subst hn
    have h1 : (S 0).take 1 = [(4 : Fin 10)] := rfl
    have hw : wval [(4 : Fin 10)] = 4 := by decide
    rw [h1, hw]; decide
  | succ j ih =>
    intro n hn1 hn2
    rw [S_length_succ j] at hn2
    have hClen : (conn (wval (S j))).length = clen := (conn_spec (wval (S j))).2.1
    have hWlen : pdata.W.length = pdata.L := pdata.hWlen
    have hSj1 : S (j + 1) = S j ++ conn (wval (S j)) ++ pdata.W := S_succ j
    rcases le_or_gt n (S j).length with hcaseA | hA
    · -- Case A: the prefix already appears in `S j`.
      have hcut : (S (j + 1)).take n = (S j).take n := by
        rw [hSj1, List.take_append_of_le_length (by rw [List.length_append]; omega),
          List.take_append_of_le_length hcaseA]
      rw [hcut]; exact ih n hn1 hcaseA
    · rcases le_or_gt n ((S j).length + clen) with hcaseB | hB
      · -- Case B: the prefix ends inside the stage connector (last digit `∈ {0,2}`).
        obtain ⟨m, hm⟩ : ∃ m, n - (S j).length = m + 1 := ⟨n - (S j).length - 1, by omega⟩
        have hmC : m < (conn (wval (S j))).length := by rw [hClen]; omega
        have htake : (S (j + 1)).take n
            = (S j ++ (conn (wval (S j))).take m) ++ [(conn (wval (S j)))[m]'hmC] := by
          rw [hSj1, List.take_append_of_le_length (by rw [List.length_append, hClen]; omega),
            List.take_append, List.take_of_length_le (le_of_lt hA), hm,
            List.take_succ_eq_append_getElem hmC, ← List.append_assoc]
        rw [htake]
        apply even_prefix_not_prime
        · have hmem : (conn (wval (S j)))[m]'hmC ∈ conn (wval (S j)) := List.getElem_mem hmC
          rcases (conn_spec (wval (S j))).1 _ hmem with h | h <;> rw [h] <;> decide
        · rw [wval_append]
          have h4 : (4 : ℤ) ≤ wval (S j) := four_le_wval_S j
          have hnn : (0 : ℤ) ≤ wval ((conn (wval (S j))).take m) := wval_nonneg _
          have hpow : (1 : ℤ) ≤ 10 ^ ((conn (wval (S j))).take m).length :=
            one_le_pow₀ (by norm_num)
          nlinarith [h4, hnn, hpow]
      · -- Case C: the prefix ends inside the stage period `pdata.W`.
        have hPlen : (S j ++ conn (wval (S j))).length = (S j).length + clen := by
          rw [List.length_append, hClen]
        set i := n - ((S j).length + clen) with hidef
        have hi1 : 1 ≤ i := by omega
        have hiL : i ≤ pdata.L := by omega
        have htake : (S (j + 1)).take n = (S j ++ conn (wval (S j))) ++ pdata.W.take i := by
          rw [hSj1, List.take_append, List.take_of_length_le (by rw [hPlen]; omega), hPlen,
            hidef]
        rw [htake, wval_append]
        have hti : (pdata.W.take i).length = i := by rw [List.length_take, hWlen]; omega
        rw [hti]
        set A := wval (S j ++ conn (wval (S j))) with hAdef
        refine interior_not_prime (Q := pdata.Q) (a := pdata.a) hi1 ?_ ?_ ?_ ?_ ?_
        · rw [hWlen]; exact hiL
        · rw [hWlen]; exact pdata.hres
        · rw [hAdef, wval_append, hClen]; exact (conn_spec (wval (S j))).2.2
        · rw [hWlen, hAdef, wval_append, hClen]
          have h4 : (4 : ℤ) ≤ wval (S j) := four_le_wval_S j
          have hCnn : (0 : ℤ) ≤ wval (conn (wval (S j))) := wval_nonneg _
          have hpc : (10 : ℤ) ^ pdata.L < 10 ^ clen :=
            pow_lt_pow_right₀ (by norm_num) (by have := clen_ge; omega)
          have hppos : (0 : ℤ) < 10 ^ clen := by positivity
          nlinarith [h4, hCnn, hpc, hppos]
        · rw [hWlen]; exact pdata.hcert i hi1 hiL

/-- **The construction (compositeness half).**  There is a digit sequence whose
first digit is `4`, with infinitely many non-`9` digits, all of whose prefix
word-values are composite. -/
theorem construction_composite_exists :
    ∃ D : ℕ → Fin 10,
      D 0 = 4 ∧
      (∀ N : ℕ, ∃ m, N ≤ m ∧ (D m : ℕ) ≠ 9) ∧
      ∀ n : ℕ, 1 ≤ n → ¬ (wval (wordPrefix D n)).toNat.Prime := by
  refine ⟨D, D_zero, D9, ?_⟩
  intro n hn1
  have hn : n ≤ (S n).length := by have := S_length_ge n; omega
  rw [wordPrefix_eq_take n n hn]
  exact P n n hn1 hn

end NormalCompositePrefixes
