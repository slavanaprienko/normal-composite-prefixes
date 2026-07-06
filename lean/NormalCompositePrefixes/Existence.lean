import NormalCompositePrefixes.Basic
import NormalCompositePrefixes.Periods
import NormalCompositePrefixes.SecondMoment

/-!
# Layer E-existence: a good word exists (§3, union bound)

Combining the two failure counts — E1's `L·B_L/10^L → 0` (certification) and E2's
`card_badNormal_le` (normality) — a length-`L` word that is *both* rotation-safe
and cyclically `(k,ε)`-normal exists for all large `L`.  We work in E2's model
`Word L = Fin L → Fin 10`; the integer value `wordVal W = ⟦List.ofFn W⟧` bijects
words with `[0, 10^L)`, and the cyclic rotation `rot i` is a bijection, so
`#{W | ⟦ρᵢW⟧ bad} = B_L` and the certification-failure set has `≤ L·B_L` words.
-/

open Filter Topology Finset

namespace NormalCompositePrefixes

open SecondMoment

variable {L : ℕ}

/-- The integer value of a finite word, as a natural number in `[0, 10^L)`. -/
noncomputable def wordVal (W : Word L) : ℕ := (wval (List.ofFn W)).toNat

/-- Cyclic rotation of a word ending at position `i`: `(rot i W) j = W (i + j)`. -/
def rot [NeZero L] (i : Fin L) (W : Word L) : Word L := fun j => i + j |> W

/-- Word values are determined by their digit lists (of equal length). -/
private theorem wval_inj_len : ∀ u v : List (Fin 10),
    u.length = v.length → wval u = wval v → u = v := by
  intro u
  induction u with
  | nil =>
    intro v hlen _
    exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons d u' ih =>
    intro v hlen hval
    cases v with
    | nil => simp at hlen
    | cons d' v' =>
      simp only [List.length_cons] at hlen
      have hlen' : u'.length = v'.length := by omega
      rw [wval, wval] at hval
      rw [hlen'] at hval
      have hu := wval_lt_pow u'; rw [hlen'] at hu
      have hv := wval_lt_pow v'
      have hu0 := wval_nonneg u'
      have hv0 := wval_nonneg v'
      have hpow : (0:ℤ) < 10 ^ v'.length := by positivity
      have hkey : ((d:ℤ) - d') * 10 ^ v'.length = wval v' - wval u' := by
        linear_combination hval
      have habs : |wval v' - wval u'| < 10 ^ v'.length := by
        rw [abs_lt]; constructor <;> linarith
      have hdd : (d:ℤ) = d' := by
        by_contra hne
        have h1 : (d:ℤ) - d' ≠ 0 := sub_ne_zero.mpr hne
        have h2 : (1:ℤ) ≤ |(d:ℤ) - d'| := by
          rcases lt_or_gt_of_ne h1 with h | h <;>
            [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega
        have h3 : 10 ^ v'.length ≤ |((d:ℤ) - d') * 10 ^ v'.length| := by
          rw [abs_mul, abs_of_pos hpow]
          nlinarith [h2, hpow]
        rw [hkey] at h3
        linarith [habs, h3]
      have hd : d = d' := Fin.ext (by exact_mod_cast hdd)
      have hval' : wval u' = wval v' := by
        have : wval v' - wval u' = 0 := by rw [← hkey, hdd]; ring
        linarith
      rw [hd, ih v' hlen' hval']

/-- `wordVal` is injective: a length-`L` word is determined by its value. -/
theorem wordVal_injective : Function.Injective (wordVal (L := L)) := by
  intro W₁ W₂ h
  unfold wordVal at h
  have hnn1 := wval_nonneg (List.ofFn W₁)
  have hnn2 := wval_nonneg (List.ofFn W₂)
  have heq : wval (List.ofFn W₁) = wval (List.ofFn W₂) := by omega
  have hlen : (List.ofFn W₁).length = (List.ofFn W₂).length := by
    rw [List.length_ofFn, List.length_ofFn]
  exact List.ofFn_inj.mp (wval_inj_len _ _ hlen heq)

/-- `wordVal` lands in `[0, 10^L)`. -/
theorem wordVal_lt (W : Word L) : wordVal W < 10 ^ L := by
  unfold wordVal
  have h1 : wval (List.ofFn W) < (10:ℤ) ^ L := by
    have := wval_lt_pow (List.ofFn W); rwa [List.length_ofFn] at this
  have h2 : ((wval (List.ofFn W)).toNat : ℤ) < (10:ℤ) ^ L := by
    rw [Int.toNat_of_nonneg (wval_nonneg _)]; exact h1
  exact_mod_cast h2

/-- Rotation is a bijection on words. -/
theorem rot_bijective [NeZero L] (i : Fin L) : Function.Bijective (rot i (L := L)) := by
  rw [← Finite.injective_iff_bijective]
  intro W W' h
  funext k
  have hk := congrFun h (k - i)
  simp only [rot, add_sub_cancel] at hk
  exact hk

/-- For a fixed position, at most `B_L` words have that rotation land on a bad
value. -/
theorem card_rot_bad_le [NeZero L] (i : Fin L) :
    (Finset.univ.filter (fun W : Word L => wordVal (rot i W) ∈ badBelow L)).card
      ≤ Bcount L := by
  unfold Bcount
  apply Finset.card_le_card_of_injOn (fun W => wordVal (rot i W))
  · intro W hW
    exact (Finset.mem_filter.mp hW).2
  · exact Function.Injective.injOn
      (wordVal_injective.comp (rot_bijective i).injective)

/-- The certification-failure set: some rotation lands on a bad value. -/
noncomputable def certFail (L : ℕ) [NeZero L] : Finset (Word L) := by
  classical
  exact Finset.univ.filter (fun W => ∃ i : Fin L, wordVal (rot i W) ∈ badBelow L)

/-- **Certification is typical.**  `#certFail ≤ L · B_L`. -/
theorem certFail_card_le [NeZero L] : (certFail L).card ≤ L * Bcount L := by
  have hsub : certFail L ⊆ Finset.univ.biUnion
      (fun i : Fin L => Finset.univ.filter
        (fun W : Word L => wordVal (rot i W) ∈ badBelow L)) := by
    intro W hW
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hW).2
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ W, hi⟩⟩
  calc (certFail L).card
      ≤ (Finset.univ.biUnion (fun i : Fin L => Finset.univ.filter
          (fun W : Word L => wordVal (rot i W) ∈ badBelow L))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin L, (Finset.univ.filter
          (fun W : Word L => wordVal (rot i W) ∈ badBelow L)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin L, Bcount L := Finset.sum_le_sum (fun i _ => card_rot_bad_le i)
    _ = L * Bcount L := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **A good word exists.**  For every `k`, `ε > 0`, `L₀`, some length-`L ≥ L₀`
word is cyclically `(k,ε)`-normal and has no bad rotation. -/
theorem good_word_exists (k L₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (inst : NeZero L) (hk : k ≤ L), L₀ ≤ L ∧ ∃ W : Word L,
      (∀ i : Fin L, wordVal (rot i W) ∉ badBelow L) ∧
      @CyclicallyNormal L inst k ε hk W := by
  classical
  -- Two eventually-small failure ratios plus a size threshold.
  have hev4 : ∀ᶠ L : ℕ in atTop, (L : ℝ) * Bcount L / 10 ^ L < 1 / 2 :=
    badCount_ratio_tendsto.eventually_lt_const (by norm_num)
  have htend5 : Tendsto
      (fun L : ℕ => (2 * (k : ℝ) ^ 2 * 10 ^ k) / (ε ^ 2 * L)) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (2 * (k : ℝ) ^ 2 * 10 ^ k / ε ^ 2)
    simpa only [div_div] using h
  have hev5 : ∀ᶠ L : ℕ in atTop, (2 * (k : ℝ) ^ 2 * 10 ^ k) / (ε ^ 2 * L) < 1 / 2 :=
    htend5.eventually_lt_const (by norm_num)
  have hge : ∀ᶠ L : ℕ in atTop, max (max L₀ k) 1 ≤ L := eventually_ge_atTop _
  obtain ⟨L, hL5, hL4, hgeL⟩ := (hev5.and (hev4.and hge)).exists
  rw [max_le_iff, max_le_iff] at hgeL
  obtain ⟨⟨hL0, hkL⟩, h1L⟩ := hgeL
  haveI hNZ : NeZero L := ⟨by omega⟩
  have h10 : (0 : ℝ) < 10 ^ L := by positivity
  -- Certification-failure count is below half.
  have hcastc : ((certFail L).card : ℝ) ≤ (L : ℝ) * Bcount L := by
    have hle := certFail_card_le (L := L)
    calc ((certFail L).card : ℝ) ≤ ((L * Bcount L : ℕ) : ℝ) := by exact_mod_cast hle
      _ = (L : ℝ) * Bcount L := by push_cast; ring
  have hcf : ((certFail L).card : ℝ) < 10 ^ L / 2 := by
    have hh := (div_lt_iff₀ h10).mp hL4
    linarith [hcastc, hh]
  -- Non-normality count is below half.
  have hbn : ((badNormalWords k ε hkL).card : ℝ) < 10 ^ L / 2 := by
    have hbc := card_badNormal_le (L := L) k hε hkL
    have hlt : ((badNormalWords k ε hkL).card : ℝ) / 10 ^ L < 1 / 2 :=
      lt_of_le_of_lt hbc hL5
    have hh := (div_lt_iff₀ h10).mp hlt
    linarith [hh]
  -- The two bad sets cannot cover all `10^L` words.
  have hsum : (certFail L).card + (badNormalWords k ε hkL).card < 10 ^ L := by
    have hr : ((certFail L).card : ℝ) + (badNormalWords k ε hkL).card < 10 ^ L := by
      linarith [hcf, hbn]
    exact_mod_cast hr
  have hunion : (certFail L ∪ badNormalWords k ε hkL).card
      < (Finset.univ : Finset (Word L)).card := by
    rw [Finset.card_univ, card_Word]
    exact lt_of_le_of_lt (Finset.card_union_le _ _) hsum
  have hne : certFail L ∪ badNormalWords k ε hkL ≠ Finset.univ := by
    intro h; rw [h] at hunion; exact lt_irrefl _ hunion
  obtain ⟨W, -, hW⟩ :=
    Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne)
  rw [Finset.mem_union, not_or] at hW
  obtain ⟨hWc, hWn⟩ := hW
  refine ⟨L, hNZ, hkL, hL0, W, ?_, ?_⟩
  · intro i hi
    exact hWc (Finset.mem_filter.mpr ⟨Finset.mem_univ W, ⟨i, hi⟩⟩)
  · by_contra hcn
    exact hWn (Finset.mem_filter.mpr ⟨Finset.mem_univ W, hcn⟩)

end NormalCompositePrefixes
