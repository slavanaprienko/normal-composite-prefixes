import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Layer E2: cyclic normality is typical (§3, second-moment core)

A uniformly random length-`L` word over `Fin 10` is cyclically `(k,ε)`-normal
with probability `→ 1`.  We work entirely by *counting* over the finite space
`Word L = Fin L → Fin 10` (`Fintype.card = 10^L`); no measure theory.

For a block `U : Fin r → Fin 10` (`r ≤ L`) let `occ U W` be the number of cyclic
starting positions `i : Fin L` at which `W` matches `U` (indices taken mod `L`
via the group structure of `Fin L`).  The mean is `Σ_W occ U W = L·10^{L-r}`.
The second moment is controlled because two windows constrain disjoint
coordinate sets unless they overlap (`< 2r` overlapping partners per position),
giving `Var(occ U) = O_r(L)`.  Chebyshev — a pure counting inequality here —
then bounds the number of words whose frequency deviates by more than `ε`.

The output consumed by Lemma 1 is `normalityFail_ratio_tendsto`: the fraction of
words failing cyclic `(k,ε)`-normality tends to `0`.
-/

open Filter Topology Finset

namespace NormalCompositePrefixes.SecondMoment

/-- Length-`L` words over the decimal alphabet. -/
abbrev Word (L : ℕ) := Fin L → Fin 10

variable {L : ℕ}

/-- `occ U W`: number of cyclic positions `i` at which `W` matches the block `U`
(length `r ≤ L`); the `j`-th compared coordinate is `i + j (mod L)`. -/
noncomputable def occ [NeZero L] {r : ℕ} (hrL : r ≤ L) (U : Fin r → Fin 10)
    (W : Word L) : ℕ :=
  (Finset.univ.filter
    (fun i : Fin L => ∀ j : Fin r, W (i + Fin.castLE hrL j) = U j)).card

/-- Cyclic `(k,ε)`-normality of a word: every block of length `r ≤ k` occurs with
cyclic frequency within `ε` of `10^{-r}`.  (`k ≤ L` is assumed by the caller.) -/
def CyclicallyNormal [NeZero L] (k : ℕ) (ε : ℝ) (hkL : k ≤ L) (W : Word L) : Prop :=
  ∀ (r : ℕ) (_ : 1 ≤ r) (hrk : r ≤ k) (U : Fin r → Fin 10),
    |(occ (hrk.trans hkL) U W : ℝ) / L - (1 / 10) ^ r| ≤ ε

/-- The number of length-`L` words is `10^L`. -/
theorem card_Word (L : ℕ) : Fintype.card (Word L) = 10 ^ L := by
  simp [Word]

/-! ### Single-window count -/

/-- The number of words fixed to agree with `g` on a coordinate set `s` is
`10^{L - |s|}`: the coordinates outside `s` are free. -/
private lemma card_fixed_on (s : Finset (Fin L)) (g : Fin L → Fin 10) :
    (Finset.univ.filter (fun W : Word L => ∀ x ∈ s, W x = g x)).card
      = 10 ^ (L - s.card) := by
  classical
  have e : {W : Word L // ∀ x ∈ s, W x = g x} ≃ (↥(sᶜ) → Fin 10) :=
  { toFun := fun W x => W.1 x.1
    invFun := fun h => ⟨fun x => if hx : x ∈ s then g x else h ⟨x, by simp [hx]⟩,
      fun x hx => by simp [hx]⟩
    left_inv := by
      rintro ⟨W, hW⟩; ext x
      by_cases hx : x ∈ s
      · simp [hx, hW x hx]
      · simp [hx]
    right_inv := by
      intro h; ext x
      have hx : x.1 ∉ s := Finset.mem_compl.mp x.2
      simp [hx] }
  have h1 : (Finset.univ.filter (fun W : Word L => ∀ x ∈ s, W x = g x)).card
      = Fintype.card {W : Word L // ∀ x ∈ s, W x = g x} := by rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin, Fintype.card_fin]

/-- The number of words matching a fixed target `V` along an injective family of
coordinates `ψ` is `10^{L - |ι|}`. -/
private lemma card_window_gen {ι : Type*} [Fintype ι] (ψ : ι → Fin L)
    (hψ : Function.Injective ψ) (V : ι → Fin 10) :
    (Finset.univ.filter (fun W : Word L => ∀ j, W (ψ j) = V j)).card
      = 10 ^ (L - Fintype.card ι) := by
  classical
  set s : Finset (Fin L) := Finset.univ.image ψ with hs
  have hcard : s.card = Fintype.card ι := by
    rw [hs, Finset.card_image_of_injective _ hψ, Finset.card_univ]
  set g : Fin L → Fin 10 := fun x => if h : ∃ j, ψ j = x then V h.choose else 0 with hg
  have hgψ : ∀ j, g (ψ j) = V j := by
    intro j
    have hex : ∃ j', ψ j' = ψ j := ⟨j, rfl⟩
    rw [hg]; simp only [dif_pos hex]; congr 1; exact hψ hex.choose_spec
  have hiff : ∀ W : Word L, (∀ j, W (ψ j) = V j) ↔ (∀ x ∈ s, W x = g x) := by
    intro W; constructor
    · intro h x hx; rw [hs, Finset.mem_image] at hx; obtain ⟨j, _, rfl⟩ := hx; rw [h j, hgψ j]
    · intro h j
      have hmem : ψ j ∈ s := by rw [hs]; exact Finset.mem_image_of_mem ψ (Finset.mem_univ j)
      have := h (ψ j) hmem; rw [hgψ j] at this; exact this
  have hfilter : (Finset.univ.filter (fun W : Word L => ∀ j, W (ψ j) = V j))
      = Finset.univ.filter (fun W : Word L => ∀ x ∈ s, W x = g x) :=
    Finset.filter_congr (fun W _ => hiff W)
  rw [hfilter, card_fixed_on s g, hcard]

/-- Exactly `10^{L-r}` words match a fixed block `U` at a fixed cyclic position. -/
theorem card_windowEq [NeZero L] {r : ℕ} (hrL : r ≤ L) (U : Fin r → Fin 10)
    (i : Fin L) :
    (Finset.univ.filter
      (fun W : Word L => ∀ j : Fin r, W (i + Fin.castLE hrL j) = U j)).card
      = 10 ^ (L - r) := by
  classical
  set φ : Fin r → Fin L := fun j => i + Fin.castLE hrL j with hφ
  have hinj : Function.Injective φ := by
    intro a b hab
    have h2 : Fin.castLE hrL a = Fin.castLE hrL b := add_left_cancel hab
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  set s : Finset (Fin L) := Finset.univ.image φ with hs
  have hcard : s.card = r := by
    rw [hs, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  set g : Fin L → Fin 10 := fun x => if h : ∃ j, φ j = x then U h.choose else 0 with hg
  have hgφ : ∀ j, g (φ j) = U j := by
    intro j
    have hex : ∃ j', φ j' = φ j := ⟨j, rfl⟩
    rw [hg]; simp only [dif_pos hex]
    congr 1
    exact hinj hex.choose_spec
  have hiff : ∀ W : Word L, (∀ j : Fin r, W (φ j) = U j) ↔ (∀ x ∈ s, W x = g x) := by
    intro W
    constructor
    · intro h x hx
      rw [hs, Finset.mem_image] at hx
      obtain ⟨j, _, rfl⟩ := hx
      rw [h j, hgφ j]
    · intro h j
      have hmem : φ j ∈ s := by rw [hs]; exact Finset.mem_image_of_mem φ (Finset.mem_univ j)
      have := h (φ j) hmem
      rw [hgφ j] at this
      exact this
  have hfilter :
      (Finset.univ.filter (fun W : Word L => ∀ j : Fin r, W (i + Fin.castLE hrL j) = U j))
        = Finset.univ.filter (fun W : Word L => ∀ x ∈ s, W x = g x) :=
    Finset.filter_congr (fun W _ => hiff W)
  rw [hfilter, card_fixed_on s g, hcard]

/-! ### Mean and second moment -/

/-- **Mean.**  Summing the occurrence count over all words gives `L·10^{L-r}`. -/
theorem sum_occ [NeZero L] {r : ℕ} (hrL : r ≤ L) (U : Fin r → Fin 10) :
    ∑ W : Word L, occ hrL U W = L * 10 ^ (L - r) := by
  classical
  simp only [occ, Finset.card_filter]
  rw [Finset.sum_comm]
  have key : ∀ i : Fin L,
      (∑ W : Word L, if (∀ j : Fin r, W (i + Fin.castLE hrL j) = U j) then 1 else 0)
        = 10 ^ (L - r) := by
    intro i
    rw [← Finset.card_filter]
    exact card_windowEq hrL U i
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- The coordinate set `{i + j : j < r}` pinned by a window at position `i`. -/
private def windowCoords [NeZero L] {r : ℕ} (hrL : r ≤ L) (i : Fin L) : Finset (Fin L) :=
  Finset.univ.image (fun j : Fin r => i + Fin.castLE hrL j)

/-- Each position `i` overlaps at most `2r` positions `i'` (a window has fewer than
`2r` cyclic translates sharing a coordinate). -/
private lemma overlap_card_bound [NeZero L] {r : ℕ} (hrL : r ≤ L) (i : Fin L) :
    (Finset.univ.filter (fun i' : Fin L =>
      ¬ Disjoint (windowCoords hrL i) (windowCoords hrL i'))).card ≤ 2 * r := by
  classical
  simp only [windowCoords]
  have addId : ∀ a b c : Fin r, b.val + c.val = a.val →
      Fin.castLE hrL a = Fin.castLE hrL b + Fin.castLE hrL c := by
    intro a b c h
    apply Fin.ext
    rw [Fin.val_add, Fin.val_castLE, Fin.val_castLE, Fin.val_castLE, ← h]
    have : b.val + c.val < L := by have := a.isLt; omega
    exact (Nat.mod_eq_of_lt this).symm
  set S : Finset (Fin L) :=
    (Finset.univ.image (fun k : Fin r => i + Fin.castLE hrL k)) ∪
    (Finset.univ.image (fun k : Fin r => i - Fin.castLE hrL k)) with hS
  have hsub : (Finset.univ.filter (fun i' : Fin L =>
      ¬ Disjoint (Finset.univ.image (fun j : Fin r => i + Fin.castLE hrL j))
                 (Finset.univ.image (fun j : Fin r => i' + Fin.castLE hrL j)))) ⊆ S := by
    intro i' hi'
    rw [Finset.mem_filter] at hi'
    obtain ⟨-, hov⟩ := hi'
    rw [Finset.not_disjoint_iff] at hov
    obtain ⟨x, hx1, hx2⟩ := hov
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨j, -, hj⟩ := hx1
    obtain ⟨j', -, hj'⟩ := hx2
    have hkey : i + Fin.castLE hrL j = i' + Fin.castLE hrL j' := by rw [hj, hj']
    rcases le_or_gt j'.val j.val with hle | hlt
    · set k : Fin r := ⟨j.val - j'.val, by have := j.isLt; omega⟩ with hk
      have hc : Fin.castLE hrL j = Fin.castLE hrL j' + Fin.castLE hrL k :=
        addId j j' k (by simp [hk]; omega)
      rw [hc] at hkey
      have : i + Fin.castLE hrL k = i' := by
        have h2 : i + Fin.castLE hrL k + Fin.castLE hrL j' = i' + Fin.castLE hrL j' := by
          rw [add_right_comm]; rw [← add_assoc] at hkey; exact hkey
        exact add_right_cancel h2
      rw [hS, Finset.mem_union]
      exact Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, this⟩)
    · set k : Fin r := ⟨j'.val - j.val, by have := j'.isLt; omega⟩ with hk
      have hc : Fin.castLE hrL j' = Fin.castLE hrL j + Fin.castLE hrL k :=
        addId j' j k (by simp [hk]; omega)
      rw [hc] at hkey
      have : i = i' + Fin.castLE hrL k := by
        have h2 : i + Fin.castLE hrL j = i' + Fin.castLE hrL k + Fin.castLE hrL j := by
          rw [add_right_comm]; rw [← add_assoc] at hkey; exact hkey
        exact add_right_cancel h2
      rw [hS, Finset.mem_union]
      exact Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (eq_sub_of_add_eq this.symm).symm⟩)
  calc _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image (fun k : Fin r => i + Fin.castLE hrL k)).card +
        (Finset.univ.image (fun k : Fin r => i - Fin.castLE hrL k)).card :=
          Finset.card_union_le _ _
    _ ≤ r + r := by
        gcongr <;>
        · exact le_trans (Finset.card_image_le) (by rw [Finset.card_univ, Fintype.card_fin])
    _ = 2 * r := (two_mul r).symm

/-- Two windows at disjoint coordinate sets constrain `2r` coordinates, so at most
`10^{L-2r}` words match `U` at both. -/
private lemma disjoint_two_window [NeZero L] {r : ℕ} (hrL : r ≤ L) (U : Fin r → Fin 10)
    (i i' : Fin L) (hdisj : Disjoint (windowCoords hrL i) (windowCoords hrL i')) :
    (Finset.univ.filter (fun W : Word L =>
      (∀ j : Fin r, W (i + Fin.castLE hrL j) = U j) ∧
      (∀ j : Fin r, W (i' + Fin.castLE hrL j) = U j))).card ≤ 10 ^ (L - 2 * r) := by
  classical
  simp only [windowCoords] at hdisj
  set φ : Fin r → Fin L := fun j => i + Fin.castLE hrL j with hφ
  set φ' : Fin r → Fin L := fun j => i' + Fin.castLE hrL j with hφ'
  have hinj : Function.Injective φ := by
    intro a b hab; have h2 : Fin.castLE hrL a = Fin.castLE hrL b := add_left_cancel hab
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hinj' : Function.Injective φ' := by
    intro a b hab; have h2 : Fin.castLE hrL a = Fin.castLE hrL b := add_left_cancel hab
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hne : ∀ a b : Fin r, φ a ≠ φ' b := by
    intro a b h; rw [Finset.disjoint_left] at hdisj
    exact hdisj (Finset.mem_image_of_mem φ (Finset.mem_univ a))
      (h ▸ Finset.mem_image_of_mem φ' (Finset.mem_univ b))
  set ψ : Fin r ⊕ Fin r → Fin L := Sum.elim φ φ' with hψdef
  have hψinj : Function.Injective ψ := hinj.sumElim hinj' hne
  set V : Fin r ⊕ Fin r → Fin 10 := Sum.elim U U with hV
  have hfiltereq : (Finset.univ.filter (fun W : Word L =>
      (∀ j : Fin r, W (φ j) = U j) ∧ (∀ j : Fin r, W (φ' j) = U j)))
      = Finset.univ.filter (fun W : Word L => ∀ k, W (ψ k) = V k) := by
    apply Finset.filter_congr; intro W _; rw [Sum.forall]; rfl
  apply le_of_eq
  rw [hfiltereq, card_window_gen ψ hψinj V, Fintype.card_sum, Fintype.card_fin, ← two_mul]

/-- **Second-moment bound.**  `Σ_W (occ U W)^2 ≤ L^2·10^{L-2r} + 2r·L·10^{L-r}`.
The `L^2·10^{L-2r}` term is the "independent" contribution of disjoint window
pairs; the remainder bounds the `< 2r` overlapping partners of each position. -/
theorem sum_occ_sq_le [NeZero L] {r : ℕ} (hrL : r ≤ L) (U : Fin r → Fin 10) :
    ∑ W : Word L, (occ hrL U W) ^ 2
      ≤ L ^ 2 * 10 ^ (L - 2 * r) + 2 * r * L * 10 ^ (L - r) := by
  classical
  set N : Fin L → Fin L → ℕ := fun i i' =>
    (Finset.univ.filter (fun W : Word L =>
      (∀ j : Fin r, W (i + Fin.castLE hrL j) = U j) ∧
      (∀ j : Fin r, W (i' + Fin.castLE hrL j) = U j))).card with hN
  have hocc : ∀ W : Word L, occ hrL U W
      = ∑ i : Fin L, (if (∀ j : Fin r, W (i + Fin.castLE hrL j) = U j) then (1:ℕ) else 0) := by
    intro W; simp only [occ, Finset.card_filter]
  have hprod : ∀ (i i' : Fin L) (W : Word L),
      (if (∀ j : Fin r, W (i + Fin.castLE hrL j) = U j) then (1:ℕ) else 0) *
      (if (∀ j : Fin r, W (i' + Fin.castLE hrL j) = U j) then (1:ℕ) else 0)
      = if ((∀ j : Fin r, W (i + Fin.castLE hrL j) = U j) ∧
            (∀ j : Fin r, W (i' + Fin.castLE hrL j) = U j)) then 1 else 0 := by
    intro i i' W; split_ifs <;> simp_all
  have hsq : ∀ W : Word L, (occ hrL U W)^2
      = ∑ i : Fin L, ∑ i' : Fin L, (if ((∀ j : Fin r, W (i + Fin.castLE hrL j) = U j) ∧
            (∀ j : Fin r, W (i' + Fin.castLE hrL j) = U j)) then (1:ℕ) else 0) := by
    intro W
    rw [hocc W, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro i' _
    exact hprod i i' W
  have hmain : ∑ W : Word L, (occ hrL U W)^2 = ∑ i : Fin L, ∑ i' : Fin L, N i i' := by
    rw [Finset.sum_congr rfl (fun W _ => hsq W)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i' _
    rw [hN]; rw [← Finset.card_filter]
  rw [hmain]
  have single : ∀ i i' : Fin L, N i i' ≤ 10 ^ (L - r) := by
    intro i i'
    rw [hN]
    have hsub : (Finset.univ.filter (fun W : Word L =>
        (∀ j : Fin r, W (i + Fin.castLE hrL j) = U j) ∧
        (∀ j : Fin r, W (i' + Fin.castLE hrL j) = U j)))
        ⊆ Finset.univ.filter (fun W : Word L => ∀ j : Fin r, W (i + Fin.castLE hrL j) = U j) := by
      intro W hW; rw [Finset.mem_filter] at hW ⊢; exact ⟨hW.1, hW.2.1⟩
    calc _ ≤ (Finset.univ.filter (fun W : Word L =>
                ∀ j : Fin r, W (i + Fin.castLE hrL j) = U j)).card := Finset.card_le_card hsub
      _ = 10 ^ (L - r) := card_windowEq hrL U i
  have inner : ∀ i : Fin L,
      ∑ i' : Fin L, N i i' ≤ 2 * r * 10 ^ (L - r) + L * 10 ^ (L - 2 * r) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i' => ¬ Disjoint (windowCoords hrL i) (windowCoords hrL i')) (N i)]
    gcongr ?_ + ?_
    · calc ∑ i' ∈ Finset.univ.filter
                (fun i' => ¬ Disjoint (windowCoords hrL i) (windowCoords hrL i')), N i i'
          ≤ ∑ _i' ∈ Finset.univ.filter
                (fun i' => ¬ Disjoint (windowCoords hrL i) (windowCoords hrL i')),
              10 ^ (L - r) := Finset.sum_le_sum (fun i' _ => single i i')
        _ = (Finset.univ.filter
                (fun i' => ¬ Disjoint (windowCoords hrL i) (windowCoords hrL i'))).card
              * 10 ^ (L - r) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * r * 10 ^ (L - r) := by
            gcongr
            have := overlap_card_bound hrL i
            simpa only [windowCoords] using this
    · calc ∑ i' ∈ Finset.univ.filter
                (fun i' => ¬ ¬ Disjoint (windowCoords hrL i) (windowCoords hrL i')), N i i'
          ≤ ∑ _i' ∈ Finset.univ.filter
                (fun i' => ¬ ¬ Disjoint (windowCoords hrL i) (windowCoords hrL i')),
              10 ^ (L - 2 * r) :=
            Finset.sum_le_sum (fun i' hi' => by
              rw [Finset.mem_filter, not_not] at hi'
              rw [hN]; exact disjoint_two_window hrL U i i' hi'.2)
        _ = (Finset.univ.filter
                (fun i' => ¬ ¬ Disjoint (windowCoords hrL i) (windowCoords hrL i'))).card
              * 10 ^ (L - 2 * r) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * 10 ^ (L - 2 * r) := by
            gcongr
            calc _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
              _ = L := by rw [Finset.card_univ, Fintype.card_fin]
  calc ∑ i : Fin L, ∑ i' : Fin L, N i i'
      ≤ ∑ _i : Fin L, (2 * r * 10 ^ (L - r) + L * 10 ^ (L - 2 * r)) :=
        Finset.sum_le_sum (fun i _ => inner i)
    _ = L * (2 * r * 10 ^ (L - r) + L * 10 ^ (L - 2 * r)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = L ^ 2 * 10 ^ (L - 2 * r) + 2 * r * L * 10 ^ (L - r) := by ring

/-! ### Chebyshev and the deviation count -/

/-- **Deviation count (Chebyshev).**  The number of words whose occurrence count
deviates from the mean `L·10^{-r}` by more than `εL` is `O_r(1/L)·10^L`. -/
theorem card_deviating_le [NeZero L] {r : ℕ} (hrL : r ≤ L) (U : Fin r → Fin 10)
    {ε : ℝ} (hε : 0 < ε) :
    ((Finset.univ.filter
        (fun W : Word L => ε * L < |(occ hrL U W : ℝ) - L * (1 / 10) ^ r|)).card : ℝ)
      ≤ (2 * r) / (ε ^ 2 * L) * 10 ^ L := by
  classical
  have hLpos : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set μ : ℝ := (L:ℝ) * (1/10)^r with hμ
  set A : Finset (Word L) :=
    Finset.univ.filter (fun W : Word L => ε * L < |(occ hrL U W:ℝ) - μ|) with hA
  have hpow1 : (1/10:ℝ)^r * 10^L = 10^(L-r) := by
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity), ← pow_add]
    congr 1; omega
  have hμ10 : μ * 10^L = (L:ℝ) * 10^(L-r) := by rw [hμ, mul_assoc, hpow1]
  have hsumocc : (∑ W : Word L, (occ hrL U W : ℝ)) = μ * 10^L := by
    rw [← Nat.cast_sum, sum_occ hrL U, hμ10]; push_cast; ring
  have hVeq : (∑ W : Word L, ((occ hrL U W:ℝ) - μ)^2)
      = (∑ W : Word L, (occ hrL U W:ℝ)^2) - μ^2 * 10^L := by
    have hcard : (Finset.univ : Finset (Word L)).card = 10^L := by
      rw [Finset.card_univ, card_Word]
    have hexp : ∀ W : Word L, ((occ hrL U W : ℝ) - μ)^2
        = (occ hrL U W:ℝ)^2 - 2*μ*(occ hrL U W:ℝ) + μ^2 := by intro W; ring
    rw [Finset.sum_congr rfl (fun W _ => hexp W), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, hcard, hsumocc]
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hsumsq : (∑ W : Word L, ((occ hrL U W:ℝ))^2)
      ≤ (L:ℝ)^2 * 10^(L-2*r) + 2*(r:ℝ)*L*10^(L-r) := by
    have h := sum_occ_sq_le hrL U
    exact_mod_cast h
  have hge : (10:ℝ)^(L-r) ≤ 10^L := by apply pow_le_pow_right₀ (by norm_num); omega
  have hM : (L:ℝ)^2 * 10^(L-2*r) ≤ μ^2 * 10^L + 2*(r:ℝ)*L*(10^L - 10^(L-r)) := by
    have hnn : (0:ℝ) ≤ 2*(r:ℝ)*L*(10^L - 10^(L-r)) := by
      apply mul_nonneg (by positivity); linarith [hge]
    rcases le_or_gt (2*r) L with h2r | h2r
    · have hpow2 : (1/10:ℝ)^(2*r) * 10^L = 10^(L-2*r) := by
        rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity), ← pow_add]
        congr 1; omega
      have hμsq : μ^2 * 10^L = (L:ℝ)^2 * 10^(L-2*r) := by
        rw [hμ, mul_pow, ← pow_mul, mul_assoc, show r*2 = 2*r from by ring, hpow2]
      rw [← hμsq]; linarith [hnn]
    · have hz : (10:ℝ)^(L-2*r) = 1 := by rw [show L - 2*r = 0 from by omega, pow_zero]
      rw [hz, mul_one]
      have hsub : (L:ℝ)^2 ≤ 2*(r:ℝ)*L*((10:ℝ)^L - 10^(L-r)) := by
        have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
        have hr1 : 1 ≤ r := by omega
        have h1 : (10:ℝ)^(L-r) ≤ 10^(L-1) := by apply pow_le_pow_right₀ (by norm_num); omega
        have h2 : (10:ℝ)^(L-1) * 10 = 10^L := by rw [← pow_succ]; congr 1; omega
        have h3 : (L:ℝ) ≤ 10^L := by
          have : L < 10^L := Nat.lt_pow_self (by norm_num)
          exact_mod_cast this.le
        have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr1
        have hLR : (1:ℝ) ≤ L := by exact_mod_cast hL1
        have hpos : (0:ℝ) ≤ 10^(L-1) := by positivity
        have hd : 9 * (10:ℝ)^(L-1) ≤ 10^L - 10^(L-r) := by nlinarith [h1, h2]
        have hLsq : (L:ℝ)^2 ≤ L * 10^L := by nlinarith [h3, hLR]
        have hrL0 : (0:ℝ) ≤ 2*(r:ℝ)*L := by positivity
        have hchain1 : 2*(r:ℝ)*L*(9*10^(L-1)) ≤ 2*(r:ℝ)*L*(10^L - 10^(L-r)) :=
          mul_le_mul_of_nonneg_left hd hrL0
        have hLL : (L:ℝ)*10^L = 10*((L:ℝ)*10^(L-1)) := by rw [← h2]; ring
        have h1810 : (10:ℝ) * ((L:ℝ)*10^(L-1)) ≤ 18*(r:ℝ)*((L:ℝ)*10^(L-1)) :=
          mul_le_mul_of_nonneg_right (by nlinarith [hrR]) (by positivity)
        have heq : (18:ℝ)*(r:ℝ)*((L:ℝ)*10^(L-1)) = 2*(r:ℝ)*L*(9*10^(L-1)) := by ring
        linarith [hLsq, hLL, h1810, heq, hchain1]
      nlinarith [hsub, mul_nonneg (sq_nonneg μ) (show (0:ℝ) ≤ 10^L by positivity)]
  have hexpand : 2*(r:ℝ)*L*(10^L - 10^(L-r)) = 2*(r:ℝ)*L*10^L - 2*(r:ℝ)*L*10^(L-r) := by ring
  have hVbound : (∑ W : Word L, ((occ hrL U W:ℝ) - μ)^2) ≤ 2*(r:ℝ)*L*10^L := by
    rw [hVeq]; linarith [hsumsq, hM, hexpand]
  have hcheb : (A.card:ℝ) * (ε*L)^2 ≤ ∑ W : Word L, ((occ hrL U W:ℝ)-μ)^2 := by
    calc (A.card:ℝ) * (ε*L)^2 = ∑ _W ∈ A, (ε*L)^2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ W ∈ A, ((occ hrL U W:ℝ)-μ)^2 := by
          apply Finset.sum_le_sum
          intro W hW
          rw [hA, Finset.mem_filter] at hW
          rw [← sq_abs ((occ hrL U W:ℝ)-μ)]
          apply pow_le_pow_left₀ (by positivity) hW.2.le
      _ ≤ ∑ W : Word L, ((occ hrL U W:ℝ)-μ)^2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro W _ _; positivity
  have hfin : (A.card:ℝ) * (ε*L)^2 ≤ 2*(r:ℝ)*L*10^L := le_trans hcheb hVbound
  have hden : (0:ℝ) < ε^2 * L := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  have key : (A.card:ℝ)*(ε^2*L)*L ≤ 2*(r:ℝ)*10^L*L := by nlinarith [hfin]
  exact le_of_mul_le_mul_right key hLpos

/-! ### The fail fraction vanishes -/

/-- Words that fail cyclic `(k,ε)`-normality (with `k ≤ L`). -/
noncomputable def badNormalWords [NeZero L] (k : ℕ) (ε : ℝ) (hkL : k ≤ L) :
    Finset (Word L) := by
  classical
  exact Finset.univ.filter (fun W => ¬ CyclicallyNormal k ε hkL W)

/-- **Second-moment conclusion of Lemma 1.**  For fixed `k` and `ε > 0`, the
fraction of length-`L` words failing cyclic `(k,ε)`-normality is at most
`2k²·10^k/(ε²L)`, which tends to `0` as `L → ∞`.  (Union of the per-block
Chebyshev bounds `card_deviating_le` over each block `U`: there are `10^r` blocks
of length `r ≤ k`, and `∑_{r≤k} 2r·10^r ≤ 2k²·10^k`.) -/
theorem card_badNormal_le [NeZero L] (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hkL : k ≤ L) :
    ((badNormalWords k ε hkL).card : ℝ) / 10 ^ L
      ≤ (2 * (k : ℝ) ^ 2 * 10 ^ k) / (ε ^ 2 * L) := by
  classical
  have hLpos : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hLne : (L:ℝ) ≠ 0 := hLpos.ne'
  set S : Finset (Word L) := (Finset.Icc 1 k).attach.biUnion (fun rp =>
    (Finset.univ : Finset (Fin rp.1 → Fin 10)).biUnion (fun U =>
      Finset.univ.filter (fun W : Word L =>
        ε * ↑L < |(occ ((Finset.mem_Icc.mp rp.2).2.trans hkL) U W : ℝ)
                    - ↑L * (1/10)^(rp.1)|))) with hS
  have hsubset : badNormalWords k ε hkL ⊆ S := by
    intro W hW
    rw [badNormalWords, Finset.mem_filter] at hW
    obtain ⟨-, hncn⟩ := hW
    rw [CyclicallyNormal] at hncn
    simp only [not_forall, not_le] at hncn
    obtain ⟨r, h1r, hrk, U, hdev⟩ := hncn
    have hrL : r ≤ L := hrk.trans hkL
    have hkey : (occ hrL U W:ℝ) - ↑L*(1/10)^r = ((occ hrL U W:ℝ)/L - (1/10)^r) * L := by
      field_simp
    have habs : |(occ hrL U W:ℝ) - ↑L*(1/10)^r|
        = |(occ hrL U W:ℝ)/L - (1/10)^r| * L := by
      rw [hkey, abs_mul, abs_of_pos hLpos]
    have hεL : ε * L < |(occ hrL U W:ℝ) - ↑L*(1/10)^r| := by
      rw [habs]; exact mul_lt_mul_of_pos_right hdev hLpos
    rw [hS, Finset.mem_biUnion]
    refine ⟨⟨r, Finset.mem_Icc.mpr ⟨h1r, hrk⟩⟩, Finset.mem_attach _ _, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨U, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hεL⟩⟩
  have hcardR : ((badNormalWords k ε hkL).card : ℝ)
      ≤ 2 * (k:ℝ)^2 * 10^k / (ε^2*L) * 10^L := by
    have hb1 : (badNormalWords k ε hkL).card ≤ S.card := Finset.card_le_card hsubset
    calc ((badNormalWords k ε hkL).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hb1
      _ ≤ ∑ rp ∈ (Finset.Icc 1 k).attach,
            (((Finset.univ : Finset (Fin rp.1 → Fin 10)).biUnion (fun U =>
              Finset.univ.filter (fun W : Word L =>
                ε * ↑L < |(occ ((Finset.mem_Icc.mp rp.2).2.trans hkL) U W : ℝ)
                    - ↑L * (1/10)^(rp.1)|))).card : ℝ) := by
            rw [hS]; exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ rp ∈ (Finset.Icc 1 k).attach, (10^(rp.1) * (2*(rp.1:ℝ)/(ε^2*L)*10^L)) := by
            apply Finset.sum_le_sum
            intro rp _
            have hrL : rp.1 ≤ L := (Finset.mem_Icc.mp rp.2).2.trans hkL
            calc (((Finset.univ : Finset (Fin rp.1 → Fin 10)).biUnion (fun U =>
                    Finset.univ.filter (fun W : Word L =>
                      ε * ↑L < |(occ hrL U W : ℝ) - ↑L * (1/10)^(rp.1)|))).card : ℝ)
                ≤ (∑ U : Fin rp.1 → Fin 10,
                    ((Finset.univ.filter (fun W : Word L =>
                      ε * ↑L < |(occ hrL U W : ℝ) - ↑L * (1/10)^(rp.1)|)).card : ℝ)) := by
                  exact_mod_cast Finset.card_biUnion_le
              _ ≤ ∑ U : Fin rp.1 → Fin 10, (2*(rp.1:ℝ)/(ε^2*L)*10^L) := by
                  apply Finset.sum_le_sum
                  intro U _
                  exact card_deviating_le hrL U hε
              _ = 10^(rp.1) * (2*(rp.1:ℝ)/(ε^2*L)*10^L) := by
                  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
                  congr 1
                  exact_mod_cast card_Word rp.1
      _ ≤ ∑ rp ∈ (Finset.Icc 1 k).attach, (2*(k:ℝ)*10^k/(ε^2*L)*10^L) := by
            apply Finset.sum_le_sum
            intro rp _
            have hrk : rp.1 ≤ k := (Finset.mem_Icc.mp rp.2).2
            have hterm : (2:ℝ)*rp.1*10^rp.1 ≤ 2*k*10^k := by
              have h : (2*rp.1*10^rp.1 : ℕ) ≤ 2*k*10^k :=
                Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hrk)
              exact_mod_cast h
            have e1 : (10:ℝ)^(rp.1)*(2*(rp.1:ℝ)/(ε^2*L)*10^L)
                = (2*(rp.1:ℝ)*10^rp.1)*(10^L/(ε^2*L)) := by ring
            have e2 : (2*(k:ℝ)*10^k/(ε^2*L)*10^L) = (2*(k:ℝ)*10^k)*(10^L/(ε^2*L)) := by ring
            rw [e1, e2]
            exact mul_le_mul_of_nonneg_right hterm (by positivity)
      _ = ((Finset.Icc 1 k).attach.card : ℝ) * (2*(k:ℝ)*10^k/(ε^2*L)*10^L) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (k:ℝ) * (2*(k:ℝ)*10^k/(ε^2*L)*10^L) := by
            rw [Finset.card_attach, Nat.card_Icc, Nat.add_sub_cancel]
      _ = 2 * (k:ℝ)^2 * 10^k / (ε^2*L) * 10^L := by ring
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 10^L)]
  exact hcardR

end NormalCompositePrefixes.SecondMoment
