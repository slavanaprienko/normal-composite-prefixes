import NormalCompositePrefixes.RealConstruction
import NormalCompositePrefixes.Bridge

/-!
# Layer G: normality of the assembled string (§9)

The digit sequence `Dseq` is normal in base ten: for every block `w`, the
frequency of `w` among the first `N` digits tends to `10^{-|w|}`.  The proof uses
that each stage period `Wⱼ` is cyclically `(j, 1/j)`-normal and that `Rⱼ` is
chosen (via `rep_dom1`/`rep_dom2`) so the stage-`j` repeated block dominates the
prefix, so the frequency inside it — `10^{-|w|} + O(1/j)` — governs the whole.
-/

open Filter Topology NormalCompositePrefixes NormalCompositePrefixes.Real
  NormalCompositePrefixes.SecondMoment

namespace NormalCompositePrefixes

/-! ## Phase 1: reduce occurrences of `x = digitSeqVal Dseq` to a combinatorial
count over the digit sequence `Dseq` itself. -/

/-- The combinatorial block-count: the number of starting positions `i < N` at
which the length-`|w|` window of the digit sequence `Dseq` matches `w`. -/
noncomputable def blockCount (w : List (Fin 10)) (N : ℕ) : ℕ :=
  ((Finset.range N).filter
    (fun i => ∀ j : Fin w.length, (Dseq (i + j) : ℕ) = (w.get j : ℕ))).card

/-- Occurrences of `w` in the real number `digitSeqVal Dseq` are exactly the
combinatorial matches of `w` against `Dseq` (via the digit bridge `digit_eq`). -/
theorem occurrences_eq_blockCount (w : List (Fin 10)) (N : ℕ) :
    occurrences (digitSeqVal Dseq) w N = blockCount w N := by
  unfold occurrences blockCount
  congr 1
  apply Finset.filter_congr
  intro i _
  refine forall_congr' (fun j => ?_)
  rw [digit_eq Dseq Dseq_ne9 (i + j)]

/-! ## Phase 2: `listCount`, the window count on a finite list, and its
almost-additivity under concatenation (paper §9, boundary bound). -/

/-- Number of starting positions `i < L.length` at which the length-`|w|` window of
`L` equals `w` (equivalently `w` is a prefix of the `i`-th suffix `L.drop i`). -/
def listCount (L w : List (Fin 10)) : ℕ :=
  ((Finset.range L.length).filter (fun i => w <+: L.drop i)).card

/-- The empty block matches at every position. -/
theorem listCount_nil (L : List (Fin 10)) : listCount L [] = L.length := by
  unfold listCount
  rw [Finset.filter_true_of_mem (fun i _ => List.nil_prefix), Finset.card_range]

theorem listCount_le (L w : List (Fin 10)) : listCount L w ≤ L.length := by
  unfold listCount
  calc ((Finset.range L.length).filter _).card ≤ (Finset.range L.length).card :=
        Finset.card_filter_le _ _
    _ = L.length := by rw [Finset.card_range]

/-- **Superadditivity.**  Every window fully inside `A` or fully inside `B` is a
window of `A ++ B`, and these are disjoint. -/
theorem listCount_append_ge (A B w : List (Fin 10)) :
    listCount A w + listCount B w ≤ listCount (A ++ B) w := by
  classical
  set SA := (Finset.range A.length).filter (fun i => w <+: A.drop i) with hSA
  set SB := (Finset.range B.length).filter (fun i => w <+: B.drop i) with hSB
  set SAB := (Finset.range (A ++ B).length).filter (fun i => w <+: (A ++ B).drop i) with hSAB
  set SB' := SB.map ⟨(A.length + ·), fun a b h => by simpa using h⟩ with hSB'
  have hcardSB' : SB'.card = SB.card := Finset.card_map _
  have hdisj : Disjoint SA SB' := by
    rw [Finset.disjoint_left]
    intro a haSA haSB'
    rw [hSA, Finset.mem_filter, Finset.mem_range] at haSA
    rw [hSB', Finset.mem_map] at haSB'
    obtain ⟨b, _, hb⟩ := haSB'
    simp only [Function.Embedding.coeFn_mk] at hb
    omega
  have hsub : SA ∪ SB' ⊆ SAB := by
    intro a ha
    rw [Finset.mem_union] at ha
    rw [hSAB, Finset.mem_filter, Finset.mem_range, List.length_append]
    rcases ha with ha | ha
    · rw [hSA, Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨hlt, hpre⟩ := ha
      refine ⟨by omega, ?_⟩
      rw [List.drop_append_of_le_length (le_of_lt hlt)]
      exact hpre.trans (List.prefix_append _ _)
    · rw [hSB', Finset.mem_map] at ha
      obtain ⟨b, hbSB, hb⟩ := ha
      simp only [Function.Embedding.coeFn_mk] at hb
      subst hb
      rw [hSB, Finset.mem_filter, Finset.mem_range] at hbSB
      obtain ⟨hlt, hpre⟩ := hbSB
      refine ⟨by omega, ?_⟩
      rw [List.drop_length_add_append]
      exact hpre
  calc listCount A w + listCount B w = SA.card + SB.card := rfl
    _ = SA.card + SB'.card := by rw [hcardSB']
    _ = (SA ∪ SB').card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ SAB.card := Finset.card_le_card hsub
    _ = listCount (A ++ B) w := rfl

/-- **Monotonicity under prefix extension.**  Extending a list on the right can
only add windows. -/
theorem listCount_mono_prefix {L₁ L₂ : List (Fin 10)} (h : L₁ <+: L₂) (w : List (Fin 10)) :
    listCount L₁ w ≤ listCount L₂ w := by
  obtain ⟨t, rfl⟩ := h
  calc listCount L₁ w ≤ listCount L₁ w + listCount t w := Nat.le_add_right _ _
    _ ≤ listCount (L₁ ++ t) w := listCount_append_ge L₁ t w

/-- **Almost-subadditivity.**  Windows of `A ++ B` are windows of `A`, windows of
`B`, or one of the `≤ |w| - 1` windows straddling the join. -/
theorem listCount_append_le (A B w : List (Fin 10)) :
    listCount (A ++ B) w ≤ listCount A w + listCount B w + (w.length - 1) := by
  classical
  set r := w.length with hr
  set SA := (Finset.range A.length).filter (fun i => w <+: A.drop i) with hSA
  set SB := (Finset.range B.length).filter (fun i => w <+: B.drop i) with hSB
  set SAB := (Finset.range (A ++ B).length).filter (fun i => w <+: (A ++ B).drop i) with hSAB
  have hlen : (A ++ B).length = A.length + B.length := by rw [List.length_append]
  set SABge := SAB.filter (fun i => A.length ≤ i) with hSABge
  set SABlt := SAB.filter (fun i => ¬ A.length ≤ i) with hSABlt
  have hpart : SABge.card + SABlt.card = SAB.card :=
    Finset.card_filter_add_card_filter_not (fun i => A.length ≤ i)
  have hge_le : SABge.card ≤ SB.card := by
    apply Finset.card_le_card_of_injOn (fun i => i - A.length)
    · intro i hi
      simp only [Finset.mem_coe, hSABge, hSAB, Finset.mem_filter, Finset.mem_range, hlen] at hi
      obtain ⟨⟨hlt, hpre⟩, hge⟩ := hi
      simp only [Finset.mem_coe, hSB, Finset.mem_filter, Finset.mem_range]
      have hdropeq : (A ++ B).drop i = B.drop (i - A.length) := by
        rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append]
      rw [hdropeq] at hpre
      exact ⟨by omega, hpre⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, hSABge, Finset.mem_filter] at ha hb
      simp only at hab
      omega
  set straddle := Finset.Ico (A.length - (r - 1)) A.length with hstr
  have hlt_le : SABlt.card ≤ SA.card + (r - 1) := by
    have hsub : SABlt ⊆ SA ∪ straddle := by
      intro i hi
      rw [hSABlt, Finset.mem_filter, hSAB, Finset.mem_filter, Finset.mem_range, hlen] at hi
      obtain ⟨⟨_, hpre⟩, hlt⟩ := hi
      rw [not_le] at hlt
      rw [Finset.mem_union]
      rcases le_or_gt (i + r) A.length with hcase | hcase
      · left
        rw [hSA, Finset.mem_filter, Finset.mem_range]
        have hdropeq : (A ++ B).drop i = A.drop i ++ B :=
          List.drop_append_of_le_length (le_of_lt hlt)
        rw [hdropeq] at hpre
        have hlenle : w.length ≤ (A.drop i).length := by
          rw [List.length_drop]; omega
        rw [List.isPrefix_append_of_length hlenle] at hpre
        exact ⟨hlt, hpre⟩
      · right
        rw [hstr, Finset.mem_Ico]
        omega
    calc SABlt.card ≤ (SA ∪ straddle).card := Finset.card_le_card hsub
      _ ≤ SA.card + straddle.card := Finset.card_union_le _ _
      _ ≤ SA.card + (r - 1) := by
          have : straddle.card ≤ r - 1 := by
            rw [hstr, Nat.card_Ico]; omega
          omega
  calc listCount (A ++ B) w = SAB.card := rfl
    _ = SABge.card + SABlt.card := hpart.symm
    _ ≤ SB.card + (SA.card + (r - 1)) := by omega
    _ = SA.card + SB.card + (r - 1) := by ring
    _ = listCount A w + listCount B w + (r - 1) := rfl

/-! ### Cyclic window count and the `blockPow` count formula.

The number of `w`-windows in `Wʳ` grows exactly linearly in `r` with slope the
*cyclic* window count of `W` (windows are allowed to wrap once), the correction
being the constant `listCount W w` (the non-wrapping windows of one copy). -/

/-- Cyclic window count: positions `p < |W|` at which `w` matches `W` read
cyclically (`w` is a prefix of `W.drop p ++ W`). -/
def cycCount (W w : List (Fin 10)) : ℕ :=
  ((Finset.range W.length).filter (fun p => w <+: W.drop p ++ W)).card

theorem cycCount_le (W w : List (Fin 10)) : cycCount W w ≤ W.length := by
  unfold cycCount
  calc ((Finset.range W.length).filter _).card ≤ (Finset.range W.length).card :=
        Finset.card_filter_le _ _
    _ = W.length := Finset.card_range _

/-- Abstract limit helper: an eventual absolute error bound by a null sequence
forces convergence. -/
private theorem tendsto_of_abs_sub_le {f : ℕ → ℝ} {P : ℝ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ᶠ j in atTop, |f j - P| ≤ g j) :
    Tendsto f atTop (𝓝 P) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [h] with j hj
  simpa [Real.norm_eq_abs] using hj

/-- `C / (j+1) → 0`. -/
private theorem tendsto_const_div_succ (C : ℝ) :
    Tendsto (fun j : ℕ => C / ((j : ℝ) + 1)) atTop (𝓝 0) := by
  have h : (fun j : ℕ => C / ((j : ℝ) + 1)) = (fun n : ℕ => C / (n : ℝ)) ∘ (fun j => j + 1) := by
    funext j; simp [Nat.cast_add]
  rw [h]
  exact (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)

/-- Windows starting inside the first block `W` of `W ++ X` (with `W` a prefix of
`X` and `|w| ≤ |W|`) see the same first `|w|` letters as the cyclic word
`W.drop p ++ W`. -/
theorem cyc_iff (W X w : List (Fin 10)) (hwW : w.length ≤ W.length) (hWX : W <+: X) {p : ℕ} :
    (w <+: W.drop p ++ X) ↔ (w <+: W.drop p ++ W) := by
  have hWtake : W = X.take W.length := (List.prefix_iff_eq_take).mp hWX
  have htakeeq : (W.drop p ++ X).take w.length = (W.drop p ++ W).take w.length := by
    rw [List.take_append, List.take_append, List.length_drop]; congr 1
    set m := w.length - (W.length - p) with hm
    have hmL : m ≤ W.length := by omega
    rw [hWtake, List.take_take, Nat.min_eq_left hmL]
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, htakeeq]

/-- **Cyclic decomposition.**  When `W` is a prefix of `X` and `|w| ≤ |W|`,
`listCount (W ++ X) w = cycCount W w + listCount X w`: windows starting in the
first `W` are the cyclic windows, the rest are windows of `X`. -/
theorem listCount_append_cyc (W X w : List (Fin 10)) (hwW : w.length ≤ W.length)
    (hWX : W <+: X) :
    listCount (W ++ X) w = cycCount W w + listCount X w := by
  classical
  set L := W.length with hL
  have hlen : (W ++ X).length = L + X.length := by rw [List.length_append]
  have hsplit : Finset.range (L + X.length)
      = Finset.range L ∪ Finset.Ico L (L + X.length) := by
    simp only [Finset.range_eq_Ico]
    rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]
  have hdisj : Disjoint (Finset.range L) (Finset.Ico L (L + X.length)) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 L (L + X.length)
  have hcard : listCount (W ++ X) w
      = ((Finset.range L).filter (fun p => w <+: (W ++ X).drop p)).card
        + ((Finset.Ico L (L + X.length)).filter (fun p => w <+: (W ++ X).drop p)).card := by
    unfold listCount
    rw [hlen, hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [hcard]
  congr 1
  · unfold cycCount
    rw [← hL]; congr 1
    apply Finset.filter_congr
    intro p hp
    rw [Finset.mem_range] at hp
    rw [List.drop_append_of_le_length (le_of_lt hp)]
    exact cyc_iff W X w hwW hWX
  · unfold listCount
    apply Finset.card_bij' (fun p _ => p - L) (fun q _ => L + q)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Ico] at hp
      obtain ⟨⟨hLp, hpU⟩, hpre⟩ := hp
      rw [Finset.mem_filter, Finset.mem_range]
      have hdropeq : (W ++ X).drop p = X.drop (p - L) := by
        rw [show p = L + (p - L) from by omega, List.drop_length_add_append,
          show L + (p - L) - L = p - L from by omega]
      rw [hdropeq] at hpre
      exact ⟨by omega, hpre⟩
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨hqX, hpre⟩ := hq
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [List.drop_length_add_append]; exact hpre
    · intro p hp; rw [Finset.mem_filter, Finset.mem_Ico] at hp; omega
    · intro q hq; omega

/-- **`blockPow` count formula.**  `Wᶜ⁺¹` contains `c·cycCount W w + listCount W w`
windows of `w` (for `|w| ≤ |W|`). -/
theorem listCount_blockPow (W w : List (Fin 10)) (hwW : w.length ≤ W.length) (c : ℕ) :
    listCount (blockPow W (c + 1)) w = c * cycCount W w + listCount W w := by
  induction c with
  | zero => change listCount (W ++ blockPow W 0) w = _; simp [blockPow]
  | succ c ih =>
    change listCount (W ++ blockPow W (c + 1)) w = _
    have hpre : W <+: blockPow W (c + 1) := by
      change W <+: W ++ blockPow W c; exact List.prefix_append _ _
    rw [listCount_append_cyc W (blockPow W (c + 1)) w hwW hpre, ih]
    ring

/-! ### Bridge `cycCount` (list, wrap-around) to `occ` (Fin, cyclic) -- the link to
`CyclicallyNormal`. -/

/-- Reading the doubled word `W.drop p ++ W` cyclically: position `t < L` reads
`W₀ ((p+t) mod L)`. -/
theorem cyclic_getElem (L : ℕ) (hL : 0 < L) (W₀ : Fin L → Fin 10) (p t : ℕ) (hp : p < L)
    (ht : t < L) :
    ((List.ofFn W₀).drop p ++ List.ofFn W₀)[t]'(by
      rw [List.length_append, List.length_drop, List.length_ofFn]; omega) =
      W₀ ⟨(p + t) % L, Nat.mod_lt _ hL⟩ := by
  have hlen : (List.ofFn W₀).length = L := List.length_ofFn
  rcases lt_or_ge t (L - p) with hcase | hcase
  · rw [List.getElem_append_left (by rw [List.length_drop, hlen]; omega),
      List.getElem_drop, List.getElem_ofFn]
    congr 1; apply Fin.ext; simp only [Fin.val_mk]; rw [Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem_append_right (by rw [List.length_drop, hlen]; omega), List.getElem_ofFn]
    congr 1; apply Fin.ext; simp only [Fin.val_mk, List.length_drop, hlen]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **Cyclic count = `occ`.**  The list cyclic window count of `List.ofFn U` in
`List.ofFn W₀` equals the `Fin`-indexed cyclic occurrence count `occ`. -/
theorem cycCount_eq_occ {L : ℕ} [NeZero L] {r : ℕ} (hrL : r ≤ L) (U : Fin r → Fin 10)
    (W₀ : Fin L → Fin 10) :
    cycCount (List.ofFn W₀) (List.ofFn U) = SecondMoment.occ hrL U W₀ := by
  classical
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hZlen : ∀ p, ((List.ofFn W₀).drop p ++ List.ofFn W₀).length = (L - p) + L := by
    intro p; rw [List.length_append, List.length_drop, List.length_ofFn]
  have hcommon : ∀ p : ℕ, p < L →
      ((List.ofFn U <+: (List.ofFn W₀).drop p ++ List.ofFn W₀) ↔
        ∀ j : Fin r, W₀ ⟨(p + j.val) % L, Nat.mod_lt _ hL⟩ = U j) := by
    intro p hp
    rw [List.prefix_iff_getElem?]
    constructor
    · intro h j
      have hjr : (j : ℕ) < (List.ofFn U).length := by rw [List.length_ofFn]; exact j.isLt
      have htL : (j : ℕ) < L := lt_of_lt_of_le j.isLt hrL
      have hh := h j hjr
      rw [List.getElem?_eq_getElem (by rw [hZlen]; omega)] at hh
      have heq := Option.some.inj hh
      rw [cyclic_getElem L hL W₀ p j hp htL, List.getElem_ofFn] at heq
      exact heq
    · intro h t htlen
      rw [List.length_ofFn] at htlen
      have htL : t < L := lt_of_lt_of_le htlen hrL
      rw [List.getElem?_eq_getElem (by rw [hZlen]; omega),
        cyclic_getElem L hL W₀ p t hp htL, List.getElem_ofFn]
      rw [h ⟨t, htlen⟩]
  have hocc : ∀ i : Fin L,
      ((∀ j : Fin r, W₀ (i + Fin.castLE hrL j) = U j) ↔
        ∀ j : Fin r, W₀ ⟨(i.val + j.val) % L, Nat.mod_lt _ hL⟩ = U j) := by
    intro i
    have hval : ∀ j : Fin r,
        i + Fin.castLE hrL j = (⟨(i.val + j.val) % L, Nat.mod_lt _ hL⟩ : Fin L) := by
      intro j; apply Fin.ext; rw [Fin.val_add, Fin.val_castLE]
    constructor
    · intro h j; rw [← hval j]; exact h j
    · intro h j; rw [hval j]; exact h j
  unfold cycCount SecondMoment.occ
  rw [List.length_ofFn]
  refine Finset.card_bij'
    (fun p hp => (⟨p, by rw [Finset.mem_filter, Finset.mem_range] at hp; exact hp.1⟩ : Fin L))
    (fun i _ => i.val) ?_ ?_ (fun a ha => rfl) (fun a ha => rfl)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hocc ⟨p, hp.1⟩).mpr ((hcommon p hp.1).mp hp.2)⟩
  · intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨i.isLt, (hcommon i.val i.isLt).mpr ((hocc i).mp hi.2)⟩

/-- **Cyclic frequency is close to `10^{-r}`.**  For `1 ≤ |w| ≤ j+1`, the cyclic
window frequency of `w` in the stage-`(j+1)` period `Wⱼ` is within `1/(j+1)` of
`(1/10)^{|w|}` (this is `(period j).hnorm`). -/
theorem cyc_freq_close (j : ℕ) (w : List (Fin 10)) (hr1 : 1 ≤ w.length)
    (hrj : w.length ≤ j + 1) :
    |(cycCount (Wl j) w : ℝ) / ((period j).L : ℝ) - (1 / 10 : ℝ) ^ w.length|
      ≤ 1 / ((j : ℝ) + 1) := by
  haveI : NeZero (period j).L := (period j).inst
  set hrL : w.length ≤ (period j).L := hrj.trans (period j).hk with hhrL
  have hbridge : cycCount (Wl j) w = SecondMoment.occ hrL w.get (period j).W₀ := by
    have h := cycCount_eq_occ hrL w.get (period j).W₀
    rw [List.ofFn_get] at h
    exact h
  have hnorm := (period j).hnorm w.length hr1 hrj w.get
  rw [hbridge]
  have he : ((j : ℝ) + 1) = (((j + 1 : ℕ)) : ℝ) := by push_cast; ring
  rw [he]
  exact hnorm

/-- Pure real-arithmetic core of the stage-end estimate: given the block-count
decomposition `A ≈ (R-1)·cyc` and the cyclic deviation `|cyc - P·L| ≤ L/jj`, plus
the domination `jj²·Pj ≤ R·L`, the stage-end frequency `A/(Pj + R·L)` is within
`(5+r)/jj` of `P`. -/
private theorem blockA_numeric (A P cyc L R Pj rr jj : ℝ)
    (hjj : 1 ≤ jj) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hL0 : 0 < L) (hR1 : 1 ≤ R) (hPj0 : 0 ≤ Pj) (hLPj : L ≤ Pj)
    (hdom : jj ^ 2 * Pj ≤ R * L) (hRLbig : jj ^ 2 ≤ R * L)
    (hcyc0 : 0 ≤ cyc) (hcycL : cyc ≤ L)
    (hcycdev : |cyc - P * L| ≤ L / jj)
    (e1 : |A - (R - 1) * cyc| ≤ Pj + L + rr)
    (hrr0 : 0 ≤ rr) :
    |A / (Pj + R * L) - P| ≤ (5 + rr) / jj := by
  have hjjpos : (0:ℝ) < jj := by linarith
  have hR0 : 0 ≤ R := by linarith
  set D := Pj + R * L with hDeq
  set M := (R - 1) * cyc with hM
  set RL := R * L with hRL
  have hRL0 : 0 < RL := by rw [hRL]; positivity
  have hD0 : 0 < D := by rw [hDeq]; positivity
  have e2 : |M - P * D| ≤ RL / jj + L + Pj := by
    have hcyc2 := abs_le.mp hcycdev
    have hMPD : M - P * D = R * (cyc - P * L) - cyc - P * Pj := by rw [hM, hDeq, hRL]; ring
    have hb1 : R * (cyc - P * L) ≤ RL / jj := by
      calc R * (cyc - P * L) ≤ R * (L / jj) := mul_le_mul_of_nonneg_left hcyc2.2 hR0
        _ = RL / jj := by rw [hRL]; ring
    have hb2 : -(RL / jj) ≤ R * (cyc - P * L) := by
      calc -(RL / jj) = R * (-(L / jj)) := by rw [hRL]; ring
        _ ≤ R * (cyc - P * L) := mul_le_mul_of_nonneg_left hcyc2.1 hR0
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [hMPD]; nlinarith [hb2, hcycL, mul_nonneg hP0 hPj0]
    · rw [hMPD]; nlinarith [hb1, hcyc0, mul_nonneg hP0 hPj0]
  have hnum : |A - P * D| ≤ RL / jj + 2 * Pj + 2 * L + rr := by
    calc |A - P * D| = |(A - M) + (M - P * D)| := by
          rw [show A - P * D = (A - M) + (M - P * D) from by ring]
      _ ≤ |A - M| + |M - P * D| := abs_add_le _ _
      _ ≤ (Pj + L + rr) + (RL / jj + L + Pj) := by linarith [e1, e2]
      _ = RL / jj + 2 * Pj + 2 * L + rr := by ring
  rw [show A / D - P = (A - P * D) / D from by field_simp, abs_div, abs_of_pos hD0,
    div_le_div_iff₀ hD0 hjjpos]
  have hjj2 : jj ≤ jj ^ 2 := by nlinarith [hjj]
  have hjjPj : jj * Pj ≤ RL := by nlinarith [hjj2, hPj0, hdom]
  have hjjRL : jj ≤ RL := le_trans hjj2 hRLbig
  have hNUMjj : (RL / jj + 2 * Pj + 2 * L + rr) * jj = RL + (2 * Pj + 2 * L + rr) * jj := by
    field_simp; ring
  have hstep : |A - P * D| * jj ≤ RL + (2 * Pj + 2 * L + rr) * jj := by
    calc |A - P * D| * jj ≤ (RL / jj + 2 * Pj + 2 * L + rr) * jj :=
          mul_le_mul_of_nonneg_right hnum (le_of_lt hjjpos)
      _ = RL + (2 * Pj + 2 * L + rr) * jj := hNUMjj
  have hfinal : RL + (2 * Pj + 2 * L + rr) * jj ≤ (5 + rr) * D := by
    rw [hDeq]; nlinarith [hjjPj, hjjRL, hLPj, hPj0, hRL0, hrr0, hjj]
  linarith [hstep, hfinal]

/-- **BLOCK A (stage-end frequency).**  Each stage word `stageWord (j+1)` is
dominated by its own final block, so its `w`-frequency tends to `(1/10)^{|w|}`. -/
private theorem stageEnd_freq_tendsto (w : List (Fin 10)) (hr1 : 1 ≤ w.length) :
    Tendsto
      (fun j : ℕ => (listCount (stageWord (j + 1)) w : ℝ) / ((stageWord (j + 1)).length : ℝ))
      atTop (𝓝 ((1 / 10 : ℝ) ^ w.length)) := by
  refine tendsto_of_abs_sub_le (g := fun j => (5 + (w.length : ℝ)) / ((j : ℝ) + 1))
    (tendsto_const_div_succ _) ?_
  filter_upwards [eventually_ge_atTop w.length] with j hj
  -- nat-level facts
  have hR1 : 1 ≤ rep (j + 1) := rep_pos (j + 1)
  have hLpos : 0 < (period (j + 1)).L := (period (j + 1)).hLpos
  have hcl : (period (j + 1)).L < connLen (j + 1) := connLen_gt (j + 1)
  have hk : j + 1 + 1 ≤ (period (j + 1)).L := (period (j + 1)).hk
  have hrL : w.length ≤ (period (j + 1)).L := by omega
  have hWl : (Wl (j + 1)).length = (period (j + 1)).L := Wl_length (j + 1)
  have hwW : w.length ≤ (Wl (j + 1)).length := by rw [hWl]; exact hrL
  have hTge : j + 1 ≤ (stageWord j).length := stageWord_length_ge j
  have hDlen : (stageWord (j + 1)).length
      = (stageWord j).length + connLen (j + 1) + rep (j + 1) * (period (j + 1)).L :=
    stageWord_length_succ j
  set pre := stageWord j ++ conn (j + 1) (wval (stageWord j)) with hpre
  set block := blockPow (Wl (j + 1)) (rep (j + 1)) with hblockdef
  have hsplit : stageWord (j + 1) = pre ++ block := stageWord_succ j
  have hprelen : pre.length = (stageWord j).length + connLen (j + 1) := by
    rw [hpre, List.length_append, (conn_spec (j + 1) (wval (stageWord j))).2.1]
  have hLCpre : listCount pre w ≤ (stageWord j).length + connLen (j + 1) := by
    have := listCount_le pre w; omega
  have hAlow : listCount block w ≤ listCount (stageWord (j + 1)) w := by
    have h := listCount_append_ge pre block w
    rw [← hsplit] at h; omega
  have hAupp : listCount (stageWord (j + 1)) w
      ≤ listCount pre w + listCount block w + (w.length - 1) := by
    rw [hsplit]; exact listCount_append_le pre block w
  have hblockcount : listCount block w
      = (rep (j + 1) - 1) * cycCount (Wl (j + 1)) w + listCount (Wl (j + 1)) w := by
    rw [hblockdef, show rep (j + 1) = (rep (j + 1) - 1) + 1 from by omega]
    exact listCount_blockPow (Wl (j + 1)) w hwW (rep (j + 1) - 1)
  have hlc1 : listCount (Wl (j + 1)) w ≤ (period (j + 1)).L := by
    have := listCount_le (Wl (j + 1)) w; omega
  have hcycle : cycCount (Wl (j + 1)) w ≤ (period (j + 1)).L := by
    have := cycCount_le (Wl (j + 1)) w; omega
  set Mnat := (rep (j + 1) - 1) * cycCount (Wl (j + 1)) w with hMnat
  have hnat_low : Mnat + listCount (Wl (j + 1)) w ≤ listCount (stageWord (j + 1)) w := by
    rw [hMnat, ← hblockcount]; exact hAlow
  have hnat_upp : listCount (stageWord (j + 1)) w
      ≤ (stageWord j).length + connLen (j + 1) + Mnat + listCount (Wl (j + 1)) w
        + (w.length - 1) := by
    have h := hAupp; rw [hblockcount] at h; rw [hMnat]; omega
  -- real casts
  set jj : ℝ := (j : ℝ) + 1 with hjjdef
  set Lr : ℝ := ((period (j + 1)).L : ℝ) with hLr
  set Rr : ℝ := (rep (j + 1) : ℝ) with hRr
  set cycr : ℝ := (cycCount (Wl (j + 1)) w : ℝ) with hcycr
  set Ar : ℝ := (listCount (stageWord (j + 1)) w : ℝ) with hAr
  set Pjr : ℝ := ((stageWord j).length : ℝ) + (connLen (j + 1) : ℝ) with hPjr
  have hden : ((stageWord (j + 1)).length : ℝ) = Pjr + Rr * Lr := by
    rw [hDlen]; push_cast [hPjr, hRr, hLr]; ring
  rw [hden]
  have hMcast : (Mnat : ℝ) = (Rr - 1) * cycr := by
    rw [hMnat, Nat.cast_mul, Nat.cast_sub hR1, hRr, hcycr]; push_cast; ring
  have hjjge1 : (1 : ℝ) ≤ jj := by rw [hjjdef]; have := Nat.cast_nonneg (α := ℝ) j; linarith
  have hP0 : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ w.length := by positivity
  have hP1 : (1 / 10 : ℝ) ^ w.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hL0 : (0 : ℝ) < Lr := by rw [hLr]; exact_mod_cast hLpos
  have hRr1 : (1 : ℝ) ≤ Rr := by rw [hRr]; exact_mod_cast hR1
  have hPj0 : (0 : ℝ) ≤ Pjr := by rw [hPjr]; positivity
  have hLPj : Lr ≤ Pjr := by
    rw [hLr, hPjr]; push_cast
    have : (period (j + 1)).L ≤ (stageWord j).length + connLen (j + 1) := by omega
    exact_mod_cast this
  have hdom : jj ^ 2 * Pjr ≤ Rr * Lr := by
    have h := rep_dom1 j
    have hc : jj ^ 2 * Pjr
        = (((j + 1) ^ 2 * ((stageWord j).length + connLen (j + 1)) : ℕ) : ℝ) := by
      rw [hjjdef, hPjr]; push_cast; ring
    rw [hc, hRr, hLr]
    calc (((j + 1) ^ 2 * ((stageWord j).length + connLen (j + 1)) : ℕ) : ℝ)
        ≤ ((rep (j + 1) * (period (j + 1)).L : ℕ) : ℝ) := by exact_mod_cast h.le
      _ = (rep (j + 1) : ℝ) * ((period (j + 1)).L : ℝ) := by push_cast; ring
  have hRLbig : jj ^ 2 ≤ Rr * Lr := by
    have hPj1 : 1 ≤ (stageWord j).length + connLen (j + 1) := by omega
    have hh : jj ^ 2 ≤ jj ^ 2 * Pjr := by
      have : (1 : ℝ) ≤ Pjr := by rw [hPjr]; exact_mod_cast hPj1
      nlinarith [this, sq_nonneg jj]
    exact le_trans hh hdom
  have hcyc0 : (0 : ℝ) ≤ cycr := by rw [hcycr]; positivity
  have hcycL : cycr ≤ Lr := by rw [hcycr, hLr]; exact_mod_cast hcycle
  have hcycdev : |cycr - (1 / 10 : ℝ) ^ w.length * Lr| ≤ Lr / jj := by
    have hfreq := cyc_freq_close (j + 1) w hr1 (by omega)
    have hfw : |(cycCount (Wl (j + 1)) w : ℝ) / ((period (j + 1)).L : ℝ)
        - (1 / 10 : ℝ) ^ w.length| ≤ 1 / jj := by
      refine le_trans hfreq ?_
      rw [hjjdef]
      have hle : (j : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      exact one_div_le_one_div_of_le (by positivity) hle
    rw [hcycr, hLr] at *
    have heq : (cycCount (Wl (j + 1)) w : ℝ) - (1 / 10 : ℝ) ^ w.length * ((period (j + 1)).L : ℝ)
        = ((period (j + 1)).L : ℝ)
          * ((cycCount (Wl (j + 1)) w : ℝ) / ((period (j + 1)).L : ℝ)
            - (1 / 10 : ℝ) ^ w.length) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hL0]
    calc ((period (j + 1)).L : ℝ) * |(cycCount (Wl (j + 1)) w : ℝ) / _ - _|
        ≤ ((period (j + 1)).L : ℝ) * (1 / jj) := by gcongr
      _ = ((period (j + 1)).L : ℝ) / jj := by ring
  have e1 : |Ar - (Rr - 1) * cycr| ≤ Pjr + Lr + (w.length : ℝ) := by
    rw [← hMcast, abs_le]
    have hlow : (Mnat : ℝ) ≤ Ar := by
      rw [hAr]; exact_mod_cast le_trans (Nat.le_add_right _ _) hnat_low
    have hupp : Ar ≤ Pjr + (Mnat : ℝ) + Lr + (w.length : ℝ) := by
      rw [hAr, hPjr, hLr]
      have hcast : (listCount (stageWord (j + 1)) w : ℝ)
          ≤ (((stageWord j).length + connLen (j + 1) + Mnat + listCount (Wl (j + 1)) w
              + (w.length - 1) : ℕ) : ℝ) := by exact_mod_cast hnat_upp
      have hlc1r : (listCount (Wl (j + 1)) w : ℝ) ≤ ((period (j + 1)).L : ℝ) := by
        exact_mod_cast hlc1
      have hr1r : ((w.length - 1 : ℕ) : ℝ) ≤ (w.length : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      push_cast at hcast
      linarith [hcast, hlc1r, hr1r]
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ Pjr + Lr + (w.length : ℝ) := by positivity
      linarith
    · linarith
  have := blockA_numeric Ar ((1 / 10 : ℝ) ^ w.length) cycr Lr Rr Pjr (w.length : ℝ) jj
    hjjge1 hP0 hP1 hL0 hRr1 hPj0 hLPj hdom hRLbig hcyc0 hcycL hcycdev e1 (by positivity)
  rw [hjjdef] at this ⊢
  exact this

/-- A prefix `P` of `S`, no longer than `n`, is a prefix of `S.take n`. -/
theorem prefix_of_le_take {α} {P S : List α} {n : ℕ} (hPS : P <+: S) (hn : P.length ≤ n) :
    P <+: S.take n := by
  conv_lhs => rw [List.prefix_iff_eq_take.mp hPS]
  exact List.take_prefix_take_left hn

/-- Final division bound for BLOCK B: turning the numerator estimate `|A - P·N|`
into `|A/N - P| ≤ δ + (6+2r)/(j+1)`. -/
private theorem blockB_div (A Nr P Tjr delta clr Lr rr jr : ℝ)
    (hjr0 : 0 ≤ jr) (hTjge : jr + 1 ≤ Tjr) (hNge : Tjr ≤ Nr)
    (hdelta0 : 0 ≤ delta) (hrr1 : 1 ≤ rr)
    (hcldom : clr ≤ Tjr / (jr + 1) ^ 2) (hLdom : Lr ≤ Tjr / (jr + 1) ^ 2)
    (hAN : |A - P * Nr| ≤ Tjr * delta + Nr / (jr + 2) + 2 * clr + 3 * Lr + 2 * rr) :
    |A / Nr - P| ≤ delta + (6 + 2 * rr) / (jr + 1) := by
  have hjr1 : (0:ℝ) < jr + 1 := by linarith
  have hjr2 : (0:ℝ) < jr + 2 := by linarith
  have hN0 : 0 < Nr := by linarith
  have hsq : (0:ℝ) < (jr + 1) ^ 2 := by positivity
  have hclN : clr ≤ Nr / (jr + 1) ^ 2 := le_trans hcldom (by gcongr)
  have hLN : Lr ≤ Nr / (jr + 1) ^ 2 := le_trans hLdom (by gcongr)
  have e0 : Tjr * delta / Nr ≤ delta := by
    rw [div_le_iff₀ hN0]; nlinarith [mul_le_mul_of_nonneg_right hNge hdelta0]
  have e1 : (Nr / (jr + 2)) / Nr ≤ 1 / (jr + 1) := by
    rw [show (Nr / (jr + 2)) / Nr = 1 / (jr + 2) from by field_simp]
    exact one_div_le_one_div_of_le hjr1 (by linarith)
  have e2 : (2 * clr) / Nr ≤ 2 / (jr + 1) := by
    rw [div_le_div_iff₀ hN0 hjr1]
    have : clr * (jr + 1) ^ 2 ≤ Nr := by rw [le_div_iff₀ hsq] at hclN; linarith
    nlinarith [this, hjr1]
  have e3 : (3 * Lr) / Nr ≤ 3 / (jr + 1) := by
    rw [div_le_div_iff₀ hN0 hjr1]
    have : Lr * (jr + 1) ^ 2 ≤ Nr := by rw [le_div_iff₀ hsq] at hLN; linarith
    nlinarith [this, hjr1]
  have e4 : (2 * rr) / Nr ≤ (2 * rr) / (jr + 1) :=
    div_le_div_of_nonneg_left (by linarith) hjr1 (by linarith)
  calc |A / Nr - P| = |A - P * Nr| / Nr := by
        rw [show A / Nr - P = (A - P * Nr) / Nr from by field_simp, abs_div, abs_of_pos hN0]
    _ ≤ (Tjr * delta + Nr / (jr + 2) + 2 * clr + 3 * Lr + 2 * rr) / Nr := by gcongr
    _ = Tjr * delta / Nr + (Nr / (jr + 2)) / Nr + (2 * clr) / Nr + (3 * Lr) / Nr
          + (2 * rr) / Nr := by ring
    _ ≤ delta + 1 / (jr + 1) + 2 / (jr + 1) + 3 / (jr + 1) + (2 * rr) / (jr + 1) := by
        linarith [e0, e1, e2, e3, e4]
    _ = delta + (6 + 2 * rr) / (jr + 1) := by ring

/-- Numerator estimate + division for BLOCK B: given the sub-word decomposition
`A ≈ base + c·cyc`, the base frequency deviation `δ`, and the cyclic deviation,
the prefix frequency `A/N` is within `δ + (6+2r)/(j+1)` of `P`. -/
private theorem blockB_numeric (A base cyc cc Nr Tjr clr Lr P rr delta jr : ℝ)
    (hjr0 : 0 ≤ jr) (hTjge : jr + 1 ≤ Tjr) (hNge : Tjr ≤ Nr)
    (hdelta0 : 0 ≤ delta) (hrr1 : 1 ≤ rr) (hcc0 : 0 ≤ cc)
    (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hL0 : 0 ≤ Lr)
    (hcldom : clr ≤ Tjr / (jr + 1) ^ 2) (hLdom : Lr ≤ Tjr / (jr + 1) ^ 2)
    (hApprox : |A - (base + cc * cyc)| ≤ clr + Lr + 2 * rr)
    (hbase : |base - P * Tjr| ≤ Tjr * delta)
    (hcycdev : |cyc - P * Lr| ≤ Lr / (jr + 2))
    (hccL : cc * Lr ≤ Nr)
    (hNmid : |cc * Lr - (Nr - Tjr)| ≤ Lr + clr) :
    |A / Nr - P| ≤ delta + (6 + 2 * rr) / (jr + 1) := by
  have hjr2 : (0:ℝ) < jr + 2 := by linarith
  have hccterm : |cc * cyc - P * (Nr - Tjr)| ≤ Nr / (jr + 2) + Lr + clr := by
    have h1 : cc * cyc - P * (Nr - Tjr)
        = cc * (cyc - P * Lr) + P * (cc * Lr - (Nr - Tjr)) := by ring
    have hb1 : |cc * (cyc - P * Lr)| ≤ Nr / (jr + 2) := by
      rw [abs_mul, abs_of_nonneg hcc0]
      calc cc * |cyc - P * Lr| ≤ cc * (Lr / (jr + 2)) := mul_le_mul_of_nonneg_left hcycdev hcc0
        _ = (cc * Lr) / (jr + 2) := by ring
        _ ≤ Nr / (jr + 2) := by gcongr
    have hb2 : |P * (cc * Lr - (Nr - Tjr))| ≤ Lr + clr := by
      rw [abs_mul, abs_of_nonneg hP0]
      calc P * |cc * Lr - (Nr - Tjr)| ≤ 1 * (Lr + clr) :=
            mul_le_mul hP1 hNmid (abs_nonneg _) (by norm_num)
        _ = Lr + clr := by ring
    rw [h1]
    calc |cc * (cyc - P * Lr) + P * (cc * Lr - (Nr - Tjr))|
        ≤ |cc * (cyc - P * Lr)| + |P * (cc * Lr - (Nr - Tjr))| := abs_add_le _ _
      _ ≤ Nr / (jr + 2) + (Lr + clr) := by linarith [hb1, hb2]
      _ = Nr / (jr + 2) + Lr + clr := by ring
  have hAN : |A - P * Nr| ≤ Tjr * delta + Nr / (jr + 2) + 2 * clr + 3 * Lr + 2 * rr := by
    have hdecomp : A - P * Nr
        = (A - (base + cc * cyc)) + (base - P * Tjr) + (cc * cyc - P * (Nr - Tjr)) := by ring
    rw [hdecomp]
    calc |(A - (base + cc * cyc)) + (base - P * Tjr) + (cc * cyc - P * (Nr - Tjr))|
        ≤ |(A - (base + cc * cyc)) + (base - P * Tjr)| + |cc * cyc - P * (Nr - Tjr)| :=
          abs_add_le _ _
      _ ≤ (|A - (base + cc * cyc)| + |base - P * Tjr|) + |cc * cyc - P * (Nr - Tjr)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ ((clr + Lr + 2 * rr) + Tjr * delta) + (Nr / (jr + 2) + Lr + clr) := by
          linarith [hApprox, hbase, hccterm]
      _ ≤ Tjr * delta + Nr / (jr + 2) + 2 * clr + 3 * Lr + 2 * rr := by linarith
  exact blockB_div A Nr P Tjr delta clr Lr rr jr hjr0 hTjge hNge hdelta0 hrr1 hcldom hLdom hAN

/-- **BLOCK B (per-`N` estimate).**  For `N` in stage `jm+1` (i.e.
`|stageWord (jm+1)| ≤ N < |stageWord (jm+2)|`), the prefix frequency `LC(wp N)/N`
is within `δ + (6+2r)/(jm+2)` of `P`, where `δ` is the stage-`(jm+1)`-end deviation. -/
private theorem blockB_perN (w : List (Fin 10)) (hr1 : 1 ≤ w.length) (jm N : ℕ)
    (hrjm : w.length ≤ jm + 2)
    (hjN : (stageWord (jm + 1)).length ≤ N)
    (hNj1 : N < (stageWord (jm + 1 + 1)).length) :
    |(listCount (wordPrefix Dseq N) w : ℝ) / (N : ℝ) - (1 / 10 : ℝ) ^ w.length|
      ≤ |(listCount (stageWord (jm + 1)) w : ℝ) / ((stageWord (jm + 1)).length : ℝ)
          - (1 / 10 : ℝ) ^ w.length| + (6 + 2 * (w.length : ℝ)) / ((jm : ℝ) + 2) := by
  -- abbreviations (nat)
  have hLpos : 0 < (period (jm + 2)).L := (period (jm + 2)).hLpos
  have hcl : (period (jm + 2)).L < connLen (jm + 2) := connLen_gt (jm + 2)
  have hk : jm + 2 + 1 ≤ (period (jm + 2)).L := (period (jm + 2)).hk
  have hrL : w.length ≤ (period (jm + 2)).L := by omega
  have hWl : (Wl (jm + 2)).length = (period (jm + 2)).L := Wl_length (jm + 2)
  have hwW : w.length ≤ (Wl (jm + 2)).length := by rw [hWl]; exact hrL
  have hR1 : 1 ≤ rep (jm + 2) := rep_pos (jm + 2)
  have hTge : jm + 1 + 1 ≤ (stageWord (jm + 1)).length := stageWord_length_ge (jm + 1)
  have hDlen : (stageWord (jm + 1 + 1)).length
      = (stageWord (jm + 1)).length + connLen (jm + 2) + rep (jm + 2) * (period (jm + 2)).L :=
    stageWord_length_succ (jm + 1)
  set pre := stageWord (jm + 1) ++ conn (jm + 2) (wval (stageWord (jm + 1))) with hpredef
  set block := blockPow (Wl (jm + 2)) (rep (jm + 2)) with hblockdef
  have hsplit : stageWord (jm + 1 + 1) = pre ++ block := stageWord_succ (jm + 1)
  have hClen : (conn (jm + 2) (wval (stageWord (jm + 1)))).length = connLen (jm + 2) :=
    (conn_spec (jm + 2) (wval (stageWord (jm + 1)))).2.1
  have hprelen : pre.length = (stageWord (jm + 1)).length + connLen (jm + 2) := by
    rw [hpredef, List.length_append, hClen]
  set Pj := (stageWord (jm + 1)).length + connLen (jm + 2) with hPjdef
  set m := N - Pj with hmdef
  set c := m / (period (jm + 2)).L with hcdef
  have hWPN : wordPrefix Dseq N = (stageWord (jm + 1 + 1)).take N :=
    wordPrefix_eq_take (jm + 1 + 1) N (by omega)
  have hRLpos : 0 < rep (jm + 2) * (period (jm + 2)).L := Nat.mul_pos hR1 hLpos
  have hmRL : m < rep (jm + 2) * (period (jm + 2)).L := by
    rw [hmdef, hPjdef]; omega
  have hcR : c < rep (jm + 2) := (Nat.div_lt_iff_lt_mul hLpos).mpr hmRL
  have hbc : blockPow (Wl (jm + 2)) c <+: block := by
    refine ⟨blockPow (Wl (jm + 2)) (rep (jm + 2) - c), ?_⟩
    rw [hblockdef, ← blockPow_add]; congr 1; omega
  have hbase_pre : listCount (stageWord (jm + 1)) w ≤ listCount pre w :=
    listCount_mono_prefix ⟨_, hpredef.symm⟩ w
  -- lower nat bound
  have hclm : c * (period (jm + 2)).L ≤ m := Nat.div_mul_le_self m _
  have hcupper : m < c * (period (jm + 2)).L + (period (jm + 2)).L := by
    have hlt : m < (c + 1) * (period (jm + 2)).L := by
      rw [hcdef]; exact (Nat.div_lt_iff_lt_mul hLpos).mp (Nat.lt_succ_self _)
    have hexp : (c + 1) * (period (jm + 2)).L
        = c * (period (jm + 2)).L + (period (jm + 2)).L := Nat.succ_mul c _
    omega
  have hnat_low : listCount (stageWord (jm + 1)) w
      + (c - 1) * cycCount (Wl (jm + 2)) w ≤ listCount (wordPrefix Dseq N) w := by
    rcases Nat.lt_or_ge N Pj with hNlt | hNge
    · have hc0 : c = 0 := by
        have hm0 : m = 0 := by omega
        rw [hcdef, hm0]; simp
      rw [hc0]; simp only [Nat.zero_sub, Nat.zero_mul, Nat.add_zero]
      have hpre2 : stageWord (jm + 1) <+: wordPrefix Dseq N := by
        rw [hWPN]
        exact prefix_of_le_take (stageWord_mono (Nat.le_succ _)) (by omega)
      exact listCount_mono_prefix hpre2 w
    · have hlen_ok : (pre ++ blockPow (Wl (jm + 2)) c).length ≤ N := by
        rw [List.length_append, blockPow_length, hWl, hprelen]; omega
      have hpb : pre ++ blockPow (Wl (jm + 2)) c <+: wordPrefix Dseq N := by
        rw [hWPN]
        refine prefix_of_le_take ?_ hlen_ok
        rw [hsplit]; exact (List.prefix_append_right_inj pre).mpr hbc
      have hbllow : (c - 1) * cycCount (Wl (jm + 2)) w
          ≤ listCount (blockPow (Wl (jm + 2)) c) w := by
        rcases Nat.eq_zero_or_pos c with hc0 | hc0
        · rw [hc0]; simp
        · rw [show c = (c - 1) + 1 from by omega, listCount_blockPow (Wl (jm + 2)) w hwW (c - 1)]
          exact Nat.le_add_right _ _
      calc listCount (stageWord (jm + 1)) w + (c - 1) * cycCount (Wl (jm + 2)) w
          ≤ listCount pre w + listCount (blockPow (Wl (jm + 2)) c) w :=
            Nat.add_le_add hbase_pre hbllow
        _ ≤ listCount (pre ++ blockPow (Wl (jm + 2)) c) w := listCount_append_ge _ _ _
        _ ≤ listCount (wordPrefix Dseq N) w := listCount_mono_prefix hpb w
  have hnat_upp : listCount (wordPrefix Dseq N) w
      ≤ listCount (stageWord (jm + 1)) w + connLen (jm + 2)
        + c * cycCount (Wl (jm + 2)) w + listCount (Wl (jm + 2)) w + 2 * w.length := by
    have hpre_upp : listCount pre w
        ≤ listCount (stageWord (jm + 1)) w + connLen (jm + 2) + (w.length - 1) := by
      have h := listCount_append_le (stageWord (jm + 1))
        (conn (jm + 2) (wval (stageWord (jm + 1)))) w
      rw [← hpredef] at h
      have := listCount_le (conn (jm + 2) (wval (stageWord (jm + 1)))) w
      rw [hClen] at this
      omega
    rcases Nat.lt_or_ge N Pj with hNlt | hNge
    · have hc0 : c = 0 := by
        have hm0 : m = 0 := by omega
        rw [hcdef, hm0]; simp
      have hWPN_pre : wordPrefix Dseq N <+: pre := by
        rw [hWPN, hsplit, List.take_append_of_le_length (by rw [hprelen]; omega)]
        exact List.take_prefix N pre
      have h1 := listCount_mono_prefix hWPN_pre w
      rw [hc0, Nat.zero_mul]; omega
    · have hmN : N = Pj + m := by omega
      have htake : wordPrefix Dseq N = pre ++ block.take m := by
        rw [hWPN, hsplit, hmN, ← hprelen, List.take_length_add_append]
      have hc1R : blockPow (Wl (jm + 2)) (c + 1) <+: block := by
        refine ⟨blockPow (Wl (jm + 2)) (rep (jm + 2) - (c + 1)), ?_⟩
        rw [hblockdef, ← blockPow_add]; congr 1; omega
      have hlenb : (blockPow (Wl (jm + 2)) (c + 1)).length = (c + 1) * (period (jm + 2)).L := by
        rw [blockPow_length, hWl]
      have hbtm : block.take m <+: blockPow (Wl (jm + 2)) (c + 1) := by
        have heq : blockPow (Wl (jm + 2)) (c + 1) = block.take ((c + 1) * (period (jm + 2)).L) := by
          rw [← hlenb]; exact List.prefix_iff_eq_take.mp hc1R
        rw [heq]
        exact List.take_prefix_take_left (by have := hcupper; rw [Nat.succ_mul]; omega)
      have hLCbtm : listCount (block.take m) w ≤ listCount (blockPow (Wl (jm + 2)) (c + 1)) w :=
        listCount_mono_prefix hbtm w
      have hLCbc1 : listCount (blockPow (Wl (jm + 2)) (c + 1)) w
          = c * cycCount (Wl (jm + 2)) w + listCount (Wl (jm + 2)) w :=
        listCount_blockPow (Wl (jm + 2)) w hwW c
      rw [htake]
      have happ := listCount_append_le pre (block.take m) w
      omega
  -- real assembly
  set jr : ℝ := (jm : ℝ) + 1 with hjrdef
  have hTj0 : (0:ℝ) < ((stageWord (jm + 1)).length : ℝ) := by
    have : 0 < (stageWord (jm + 1)).length := by omega
    exact_mod_cast this
  have hLr0 : (0:ℝ) < ((period (jm + 2)).L : ℝ) := by exact_mod_cast hLpos
  have hcl0 : (0:ℝ) ≤ (connLen (jm + 2) : ℝ) := by positivity
  have hrr0 : (0:ℝ) ≤ (w.length : ℝ) := by positivity
  set delta : ℝ := |(listCount (stageWord (jm + 1)) w : ℝ) / ((stageWord (jm + 1)).length : ℝ)
      - (1 / 10 : ℝ) ^ w.length| with hdeltadef
  have hcycr_le : (cycCount (Wl (jm + 2)) w : ℝ) ≤ ((period (jm + 2)).L : ℝ) := by
    exact_mod_cast (cycCount_le (Wl (jm + 2)) w).trans_eq hWl
  have hlc1_le : (listCount (Wl (jm + 2)) w : ℝ) ≤ ((period (jm + 2)).L : ℝ) := by
    exact_mod_cast (listCount_le (Wl (jm + 2)) w).trans_eq hWl
  -- domination facts
  have hdom2 : (jm + 2) ^ 2 * (connLen (jm + 2)
      + (jm + 2) * (period (jm + 2)).L) < (stageWord (jm + 1)).length := rep_dom2 jm
  have hkeyC : (jm + 2) ^ 2 * connLen (jm + 2)
      ≤ (jm + 2) ^ 2 * (connLen (jm + 2) + (jm + 2) * (period (jm + 2)).L) :=
    mul_le_mul_left' (Nat.le_add_right _ _) _
  have hcl_dom : (jm + 2) ^ 2 * connLen (jm + 2) ≤ (stageWord (jm + 1)).length := by omega
  have hkey1 : (jm + 2) ^ 2 * (period (jm + 2)).L
      ≤ (jm + 2) ^ 2 * ((jm + 2) * (period (jm + 2)).L) :=
    mul_le_mul_left' (Nat.le_mul_of_pos_left _ (by omega)) _
  have hkey2 : (jm + 2) ^ 2 * ((jm + 2) * (period (jm + 2)).L)
      ≤ (jm + 2) ^ 2 * (connLen (jm + 2) + (jm + 2) * (period (jm + 2)).L) :=
    mul_le_mul_left' (Nat.le_add_left _ _) _
  have hL_dom : (jm + 2) ^ 2 * (period (jm + 2)).L ≤ (stageWord (jm + 1)).length := by omega
  have hjre1 : jr + 1 = ((jm + 2 : ℕ) : ℝ) := by rw [hjrdef]; push_cast; ring
  have hcldom : (connLen (jm + 2) : ℝ) ≤ ((stageWord (jm + 1)).length : ℝ) / (jr + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity), hjre1,
      show (connLen (jm + 2) : ℝ) * ((jm + 2 : ℕ) : ℝ) ^ 2
        = (((jm + 2) ^ 2 * connLen (jm + 2) : ℕ) : ℝ) from by push_cast; ring]
    exact_mod_cast hcl_dom
  have hLdom : ((period (jm + 2)).L : ℝ) ≤ ((stageWord (jm + 1)).length : ℝ) / (jr + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity), hjre1,
      show ((period (jm + 2)).L : ℝ) * ((jm + 2 : ℕ) : ℝ) ^ 2
        = (((jm + 2) ^ 2 * (period (jm + 2)).L : ℕ) : ℝ) from by push_cast; ring]
    exact_mod_cast hL_dom
  have hApprox : |(listCount (wordPrefix Dseq N) w : ℝ)
      - ((listCount (stageWord (jm + 1)) w : ℝ) + (c : ℝ) * (cycCount (Wl (jm + 2)) w : ℝ))|
      ≤ (connLen (jm + 2) : ℝ) + ((period (jm + 2)).L : ℝ) + 2 * (w.length : ℝ) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hnat2 : c * cycCount (Wl (jm + 2)) w
          ≤ (c - 1) * cycCount (Wl (jm + 2)) w + cycCount (Wl (jm + 2)) w := by
        cases c with
        | zero => simp
        | succ n => rw [Nat.succ_sub_one, Nat.succ_mul]
      have hnat_low2 : listCount (stageWord (jm + 1)) w + c * cycCount (Wl (jm + 2)) w
          ≤ listCount (wordPrefix Dseq N) w + cycCount (Wl (jm + 2)) w := by omega
      have hcast : (listCount (stageWord (jm + 1)) w : ℝ)
          + (c : ℝ) * (cycCount (Wl (jm + 2)) w : ℝ)
          ≤ (listCount (wordPrefix Dseq N) w : ℝ) + (cycCount (Wl (jm + 2)) w : ℝ) := by
        exact_mod_cast hnat_low2
      linarith [hcast, hcycr_le, hcl0, hrr0]
    · have hcast_upp : (listCount (wordPrefix Dseq N) w : ℝ)
          ≤ ((listCount (stageWord (jm + 1)) w + connLen (jm + 2)
              + c * cycCount (Wl (jm + 2)) w + listCount (Wl (jm + 2)) w
              + 2 * w.length : ℕ) : ℝ) := by
        exact_mod_cast hnat_upp
      push_cast at hcast_upp
      linarith [hcast_upp, hlc1_le]
  have hbase : |(listCount (stageWord (jm + 1)) w : ℝ)
      - (1 / 10 : ℝ) ^ w.length * ((stageWord (jm + 1)).length : ℝ)|
      ≤ ((stageWord (jm + 1)).length : ℝ) * delta := by
    rw [hdeltadef,
      show (listCount (stageWord (jm + 1)) w : ℝ)
          - (1 / 10 : ℝ) ^ w.length * ((stageWord (jm + 1)).length : ℝ)
        = ((stageWord (jm + 1)).length : ℝ)
          * ((listCount (stageWord (jm + 1)) w : ℝ) / ((stageWord (jm + 1)).length : ℝ)
            - (1 / 10 : ℝ) ^ w.length) from by field_simp, abs_mul, abs_of_pos hTj0]
  have hcycdev : |(cycCount (Wl (jm + 2)) w : ℝ)
      - (1 / 10 : ℝ) ^ w.length * ((period (jm + 2)).L : ℝ)|
      ≤ ((period (jm + 2)).L : ℝ) / (jr + 2) := by
    have hf := cyc_freq_close (jm + 2) w hr1 (by omega)
    have hdivmul : ((period (jm + 2)).L : ℝ) / (jr + 2)
        = ((period (jm + 2)).L : ℝ) * (1 / (jr + 2)) := by ring
    rw [show (cycCount (Wl (jm + 2)) w : ℝ) - (1 / 10 : ℝ) ^ w.length * ((period (jm + 2)).L : ℝ)
        = ((period (jm + 2)).L : ℝ)
          * ((cycCount (Wl (jm + 2)) w : ℝ) / ((period (jm + 2)).L : ℝ)
            - (1 / 10 : ℝ) ^ w.length) from by field_simp, abs_mul, abs_of_pos hLr0, hdivmul]
    apply mul_le_mul_of_nonneg_left _ hLr0.le
    refine le_trans hf (le_of_eq ?_)
    rw [hjrdef]; push_cast; ring
  have hccL : (c : ℝ) * ((period (jm + 2)).L : ℝ) ≤ (N : ℝ) := by
    have hnat : c * (period (jm + 2)).L ≤ N := le_trans hclm (by omega)
    exact_mod_cast hnat
  have hNmid : |(c : ℝ) * ((period (jm + 2)).L : ℝ) - ((N : ℝ) - ((stageWord (jm + 1)).length : ℝ))|
      ≤ ((period (jm + 2)).L : ℝ) + (connLen (jm + 2) : ℝ) := by
    have hle1 : c * (period (jm + 2)).L ≤ N - (stageWord (jm + 1)).length := by omega
    have hle2 : N - (stageWord (jm + 1)).length
        ≤ c * (period (jm + 2)).L + (period (jm + 2)).L + connLen (jm + 2) := by omega
    have hNTj0 : ((stageWord (jm + 1)).length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
    rw [abs_le]
    constructor
    · have : (N : ℝ) - ((stageWord (jm + 1)).length : ℝ)
          ≤ (c : ℝ) * ((period (jm + 2)).L : ℝ) + ((period (jm + 2)).L : ℝ)
            + (connLen (jm + 2) : ℝ) := by
        have := (by exact_mod_cast hle2 :
          ((N - (stageWord (jm + 1)).length : ℕ) : ℝ)
            ≤ (c : ℝ) * ((period (jm + 2)).L : ℝ) + ((period (jm + 2)).L : ℝ)
              + (connLen (jm + 2) : ℝ))
        rw [Nat.cast_sub hjN] at this; linarith
      linarith
    · have : (c : ℝ) * ((period (jm + 2)).L : ℝ) ≤ (N : ℝ) - ((stageWord (jm + 1)).length : ℝ) := by
        have := (by exact_mod_cast hle1 : (c : ℝ) * ((period (jm + 2)).L : ℝ)
          ≤ ((N - (stageWord (jm + 1)).length : ℕ) : ℝ))
        rw [Nat.cast_sub hjN] at this; linarith
      linarith
  have hmain := blockB_numeric (listCount (wordPrefix Dseq N) w : ℝ)
    (listCount (stageWord (jm + 1)) w : ℝ) (cycCount (Wl (jm + 2)) w : ℝ) (c : ℝ) (N : ℝ)
    ((stageWord (jm + 1)).length : ℝ) (connLen (jm + 2) : ℝ) ((period (jm + 2)).L : ℝ)
    ((1 / 10 : ℝ) ^ w.length) (w.length : ℝ) delta jr
    (by rw [hjrdef]; positivity)
    (by rw [hjrdef]; have : (jm + 2 : ℕ) ≤ (stageWord (jm + 1)).length := hTge
        have h2 := (Nat.cast_le (α := ℝ)).mpr this; push_cast at h2 ⊢; linarith)
    (by exact_mod_cast hjN) (by rw [hdeltadef]; exact abs_nonneg _) (by exact_mod_cast hr1)
    (by positivity) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hLr0.le
    hcldom hLdom hApprox hbase hcycdev hccL hNmid
  rw [show jr + 1 = (jm : ℝ) + 2 from by rw [hjrdef]; ring] at hmain
  exact hmain

/-! ## Phase 3: relate the sequence-level `blockCount` to the list-level
`listCount` of the length-`N` prefix (windows overhang by `< |w|`). -/

/-- Indexing the `N`-digit prefix word. -/
theorem wordPrefix_getElem? (D : ℕ → Fin 10) (N k : ℕ) :
    (wordPrefix D N)[k]? = if k < N then some (D k) else none := by
  unfold wordPrefix
  rw [List.getElem?_map]
  rcases lt_or_ge k N with h | h
  · rw [List.getElem?_range h, if_pos h]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; exact h), if_neg (by omega)]; rfl

/-- A window of `w` starts at `i` in the length-`N` prefix iff the digits of `D`
match `w` there *and* the whole window fits inside the first `N` digits. -/
theorem prefix_drop_wordPrefix_iff (D : ℕ → Fin 10) (w : List (Fin 10)) (N i : ℕ)
    (hiN : i < N) :
    (w <+: (wordPrefix D N).drop i) ↔
      ((∀ j : Fin w.length, (D (i + j) : ℕ) = (w.get j : ℕ)) ∧ i + w.length ≤ N) := by
  rw [List.prefix_iff_getElem?]
  constructor
  · intro h
    have hfit : i + w.length ≤ N := by
      by_contra hcon
      rw [not_le] at hcon
      have hjr : N - i < w.length := by omega
      have hh := h (N - i) hjr
      rw [List.getElem?_drop, wordPrefix_getElem?] at hh
      rw [show i + (N - i) = N from by omega] at hh
      simp at hh
    refine ⟨fun j => ?_, hfit⟩
    have hj : (j : ℕ) < w.length := j.isLt
    have hh := h j hj
    rw [List.getElem?_drop, wordPrefix_getElem?, if_pos (by omega)] at hh
    rw [List.get_eq_getElem]
    have hDeq : D (i + j) = w[(j : ℕ)] := by injection hh
    rw [hDeq]
  · rintro ⟨hmatch, hfit⟩
    intro j hj
    rw [List.getElem?_drop, wordPrefix_getElem?, if_pos (by omega)]
    have hm := hmatch ⟨j, hj⟩
    rw [List.get_eq_getElem] at hm
    congr 1
    exact Fin.val_injective hm

/-- **Sandwich.**  The sequence block-count differs from the list window-count of
the `N`-digit prefix by at most `|w|` (the windows overhanging position `N`). -/
theorem blockCount_sandwich (w : List (Fin 10)) (N : ℕ) :
    listCount (wordPrefix Dseq N) w ≤ blockCount w N ∧
      blockCount w N ≤ listCount (wordPrefix Dseq N) w + w.length := by
  classical
  set r := w.length with hr
  have hlen : (wordPrefix Dseq N).length = N := wordPrefix_length Dseq N
  set FQ := (Finset.range N).filter (fun i => w <+: (wordPrefix Dseq N).drop i) with hFQ
  set FP := (Finset.range N).filter
    (fun i => ∀ j : Fin w.length, (Dseq (i + j) : ℕ) = (w.get j : ℕ)) with hFP
  have hlcQ : listCount (wordPrefix Dseq N) w = FQ.card := by
    unfold listCount; rw [hlen]
  have hbc : blockCount w N = FP.card := rfl
  have hQP : FQ ⊆ FP := by
    intro i hi
    rw [hFQ, Finset.mem_filter] at hi
    rw [hFP, Finset.mem_filter]
    obtain ⟨hmem, hQ⟩ := hi
    rw [prefix_drop_wordPrefix_iff Dseq w N i (Finset.mem_range.mp hmem)] at hQ
    exact ⟨hmem, hQ.1⟩
  have hPQ : FP ⊆ FQ ∪ Finset.Ico (N - (r - 1)) N := by
    intro i hi
    rw [hFP, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hlt, hP⟩ := hi
    rw [Finset.mem_union]
    rcases le_or_gt (i + r) N with hfit | hover
    · left
      rw [hFQ, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, (prefix_drop_wordPrefix_iff Dseq w N i hlt).mpr ⟨hP, hfit⟩⟩
    · right
      rw [Finset.mem_Ico]; omega
  refine ⟨?_, ?_⟩
  · rw [hlcQ, hbc]; exact Finset.card_le_card hQP
  · rw [hlcQ, hbc]
    calc FP.card ≤ (FQ ∪ Finset.Ico (N - (r - 1)) N).card := Finset.card_le_card hPQ
      _ ≤ FQ.card + (Finset.Ico (N - (r - 1)) N).card := Finset.card_union_le _ _
      _ ≤ FQ.card + r := by rw [Nat.card_Ico]; omega

/-! ## Phase 4: the list-frequency limit and assembly.

The analytic heart: the window frequency of `w` in the `N`-digit prefix tends to
`(1/10)^{|w|}`.  This is where the domination inequalities `rep_dom1`/`rep_dom2`
and the cyclic normality of each stage period `Wⱼ` enter. -/

/-- **List window-frequency limit (§9, analytic core).**  For every block `w`, the
frequency of `w`-windows in the length-`N` decimal prefix tends to `(1/10)^{|w|}`.

The proof (paper §9): for `N` inside stage `j`'s dominating block `Wⱼ^{Rⱼ}`, the
prefix splits as `pre ++ Wⱼ^{c}` (up to a `< Lⱼ` partial copy handled by a
checkpoint sandwich), where `pre` has length `o(N)` by `rep_dom1`; the count in
`Wⱼ^{c}` is `c·(cyclic occurrences of w in Wⱼ) ± Lⱼ`, and cyclic normality of `Wⱼ`
(`(period j).hnorm`, `ε = 1/(j+1)`) gives cyclic frequency `= (1/10)^{|w|} ± 1/(j+1)`.
Since `N → ∞` forces `j → ∞`, the error vanishes. -/
theorem listCount_freq_tendsto (w : List (Fin 10)) :
    Tendsto (fun N : ℕ => (listCount (wordPrefix Dseq N) w : ℝ) / N) atTop
      (𝓝 ((1 / 10 : ℝ) ^ w.length)) := by
  rcases Nat.eq_zero_or_pos w.length with hr0 | hrpos
  · -- `w = []`: every position matches, frequency is constantly `1 = (1/10)^0`.
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hr0
    simp only [List.length_nil, pow_zero]
    refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (1 : ℝ)))
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [listCount_nil, wordPrefix_length]
    exact (div_self (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)).symm
  · -- `1 ≤ |w|`: BLOCK A (stage-end frequency) transferred to all `N` by BLOCK B.
    classical
    have hstageEnd := stageEnd_freq_tendsto w hrpos
    set P := (1 / 10 : ℝ) ^ w.length with hPdef
    have hδ : Tendsto (fun k : ℕ =>
        |(listCount (stageWord (k + 1)) w : ℝ) / ((stageWord (k + 1)).length : ℝ) - P|)
        atTop (𝓝 0) := by
      have h := (hstageEnd.sub_const P).abs
      simpa using h
    have hdiv : Tendsto (fun k : ℕ => (6 + 2 * (w.length : ℝ)) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (6 + 2 * (w.length : ℝ))).comp
        (tendsto_add_atTop_nat 2)
      convert h using 1
      ext k
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    set hfun : ℕ → ℝ := fun k =>
      |(listCount (stageWord (k + 1)) w : ℝ) / ((stageWord (k + 1)).length : ℝ) - P|
        + (6 + 2 * (w.length : ℝ)) / ((k : ℝ) + 2) with hfundef
    have hfun0 : Tendsto hfun atTop (𝓝 0) := by have h := hδ.add hdiv; simpa using h
    set jmN : ℕ → ℕ :=
      fun N => Nat.findGreatest (fun j => (stageWord (j + 1)).length ≤ N) N with hjmNdef
    have hjmN_tendsto : Tendsto jmN atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨(stageWord (M + 1)).length, fun N hN => ?_⟩
      have hMN : M ≤ N := by have := stageWord_length_ge (M + 1); omega
      exact Nat.le_findGreatest hMN hN
    refine tendsto_of_abs_sub_le (g := fun N => hfun (jmN N)) (hfun0.comp hjmN_tendsto) ?_
    filter_upwards [eventually_ge_atTop (stageWord (w.length + 1)).length] with N hN
    have hT1 : (stageWord 1).length ≤ N := by
      have h1 := (stageWord_mono (show 1 ≤ w.length + 1 from by omega)).length_le
      omega
    have hspec : (stageWord (jmN N + 1)).length ≤ N :=
      Nat.findGreatest_spec (P := fun j => (stageWord (j + 1)).length ≤ N) (m := 0)
        (Nat.zero_le N) hT1
    have hjmNr : w.length ≤ jmN N := by
      have hle : w.length ≤ N := by have := stageWord_length_ge (w.length + 1); omega
      exact Nat.le_findGreatest (P := fun j => (stageWord (j + 1)).length ≤ N) hle hN
    have hNj1 : N < (stageWord (jmN N + 1 + 1)).length := by
      by_contra hcon
      push_neg at hcon
      have hle : jmN N + 1 ≤ N := by have := stageWord_length_ge (jmN N + 1 + 1); omega
      have hcontra : jmN N + 1 ≤ jmN N :=
        Nat.le_findGreatest (P := fun j => (stageWord (j + 1)).length ≤ N) hle hcon
      omega
    have hb := blockB_perN w hrpos (jmN N) N (by omega) hspec hNj1
    simpa only [hfundef, hPdef] using hb

/-- **Normality of the construction (§9).**  Reduces to the list-frequency limit
`listCount_freq_tendsto` via the digit bridge (`occurrences_eq_blockCount`) and the
overhang sandwich (`blockCount_sandwich`). -/
theorem normal_Dseq : NormalBaseTen (digitSeqVal Dseq) := by
  intro w
  set c : ℝ := (1 / 10 : ℝ) ^ w.length with hc
  -- rewrite occurrences as the combinatorial block-count
  have hrw : (fun N : ℕ => (occurrences (digitSeqVal Dseq) w N : ℝ) / N)
      = (fun N : ℕ => (blockCount w N : ℝ) / N) := by
    funext N; rw [occurrences_eq_blockCount]
  rw [hrw]
  -- lower and upper squeezing sequences
  have hg : Tendsto (fun N : ℕ => (listCount (wordPrefix Dseq N) w : ℝ) / N) atTop (𝓝 c) :=
    listCount_freq_tendsto w
  have hr0 : Tendsto (fun N : ℕ => (w.length : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hh : Tendsto
      (fun N : ℕ => (listCount (wordPrefix Dseq N) w : ℝ) / N + (w.length : ℝ) / N) atTop
      (𝓝 c) := by
    have := hg.add hr0
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : (listCount (wordPrefix Dseq N) w : ℝ) ≤ (blockCount w N : ℝ) := by
      exact_mod_cast (blockCount_sandwich w N).1
    gcongr
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hbound : (blockCount w N : ℝ) ≤ (listCount (wordPrefix Dseq N) w : ℝ) + w.length := by
      exact_mod_cast (blockCount_sandwich w N).2
    rw [← add_div]
    gcongr

end NormalCompositePrefixes
