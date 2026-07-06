import NormalCompositePrefixes.PeriodExists
import NormalCompositePrefixes.Interior
import NormalCompositePrefixes.Connector
import NormalCompositePrefixes.Bridge

/-!
# Layer H: the real staged construction (§6), varying periods

The final digit sequence `Dseq = 4 · C₁ W₁^{R₁} · C₂ W₂^{R₂} · ⋯`, where `Wⱼ` is
the stage-`j` certified period (cyclically `(j, 1/j)`-normal) and `Rⱼ` is chosen
large enough to satisfy the domination inequalities that §9 needs.  We prove the
first digit is `4`, infinitely many digits are non-`9`, and every prefix is
composite; the per-stage data (`period`, `stageLen`, `rep`, connector length,
and each `Wⱼ`'s cyclic normality) is exposed for the normality proof.
-/

open NormalCompositePrefixes SecondMoment

namespace NormalCompositePrefixes.Real

/-- Bundled stage-`j` certified period, carrying its cyclic-normality witness. -/
structure Period (j : ℕ) where
  L : ℕ
  inst : NeZero L
  hk : j ≤ L
  W₀ : Word L
  Q : ℤ
  a : ℤ
  hLpos : 0 < L
  hQpos : 0 < Q
  hQodd : Odd Q
  hQ10 : IsCoprime (10 : ℤ) Q
  hres : Q ∣ a * (10 ^ L - 1) + wval (List.ofFn W₀)
  hcert : ∀ i, 1 ≤ i → i ≤ L →
    ((2 : ℤ) ∣ wval ((List.ofFn W₀).take i) ∨ (5 : ℤ) ∣ wval ((List.ofFn W₀).take i)) ∨
    ∃ q : ℤ, Prime q ∧ q ∣ Q ∧ ¬ q ∣ (10 ^ L - 1) ∧
      q ∣ (wval ((List.ofFn W₀).drop i) * 10 ^ i + wval ((List.ofFn W₀).take i)) ∧
      q.natAbs < 10 ^ L
  hnorm : @CyclicallyNormal L inst j (1 / (j : ℝ)) hk W₀

/-! ## Helper lemmas on `blockPow` / `iterPeriod` -/

/-- `iterPeriod` absorbs one copy on the low-order side. -/
theorem iterPeriod_succ_left (L : ℕ) (V : ℤ) (c : ℕ) (A : ℤ) :
    iterPeriod L V (c + 1) A = iterPeriod L V c (A * 10 ^ L + V) := by
  induction c with
  | zero => simp [iterPeriod]
  | succ c ih => rw [iterPeriod, ih, iterPeriod]

/-- `blockPow` is additive in its exponent. -/
theorem blockPow_add (W : List (Fin 10)) (a b : ℕ) :
    blockPow W (a + b) = blockPow W a ++ blockPow W b := by
  induction a with
  | zero => simp [blockPow]
  | succ a ih => rw [Nat.succ_add, blockPow, blockPow, ih, List.append_assoc]

/-- Value of `X` followed by `c` full copies of `W`, via `iterPeriod`. -/
theorem wval_append_blockPow (W : List (Fin 10)) :
    ∀ (c : ℕ) (X : List (Fin 10)),
      wval (X ++ blockPow W c) = iterPeriod W.length (wval W) c (wval X) := by
  intro c
  induction c with
  | zero => intro X; simp [blockPow, iterPeriod]
  | succ c ih =>
    intro X
    have hbp : X ++ blockPow W (c + 1) = (X ++ W) ++ blockPow W c := by
      rw [blockPow, List.append_assoc]
    rw [hbp, ih (X ++ W), wval_append]
    exact (iterPeriod_succ_left W.length (wval W) c (wval X)).symm

/-! ## The staged data -/

/-- A stage-`(j+1)` certified period exists (with `ε = 1/(j+1)`). -/
theorem periodNonempty (j : ℕ) : Nonempty (Period (j + 1)) := by
  obtain ⟨L, inst, hk, W₀, Q, a, hL0, hLpos, hQpos, hQodd, hQcop, hres, hlen, hcert, hnorm⟩ :=
    certPeriodExists (j + 1) (j + 1) (show (0 : ℝ) < 1 / ((j + 1 : ℕ) : ℝ) by positivity)
  exact ⟨⟨L, inst, hk, W₀, Q, a, hLpos, hQpos, hQodd, hQcop, hres, hcert, hnorm⟩⟩

/-- The stage-`(j+1)` certified period, chosen once. -/
noncomputable def period (j : ℕ) : Period (j + 1) := Classical.choice (periodNonempty j)

/-- The stage-`(j+1)` period word as a `List`. -/
noncomputable def Wl (j : ℕ) : List (Fin 10) := List.ofFn (period j).W₀

theorem Wl_length (j : ℕ) : (Wl j).length = (period j).L := by rw [Wl, List.length_ofFn]

/-- Fixed-length connector existence for stage-`(j+1)` period, length `> L`. -/
theorem connSpec (j : ℕ) :
    ∃ m : ℕ, (period j).L + 1 ≤ m ∧ ∀ A a' : ℤ, ∃ C : List (Fin 10),
      (∀ d ∈ C, d = 0 ∨ d = 2) ∧ C.length = m ∧
        (period j).Q ∣ a' - (A * 10 ^ m + wval C) :=
  connector_exists_fixed_length (period j).hQpos (period j).hQodd (period j).hQ10
    ((period j).L + 1)

/-- The stage-`(j+1)` connector length. -/
noncomputable def connLen (j : ℕ) : ℕ := (connSpec j).choose

theorem connLen_gt (j : ℕ) : (period j).L < connLen j := (connSpec j).choose_spec.1

theorem connLen_univ (j : ℕ) : ∀ A a' : ℤ, ∃ C : List (Fin 10),
    (∀ d ∈ C, d = 0 ∨ d = 2) ∧ C.length = connLen j ∧
      (period j).Q ∣ a' - (A * 10 ^ connLen j + wval C) :=
  (connSpec j).choose_spec.2

/-- The connector steering incoming value `A` into class `(period j).a`. -/
noncomputable def conn (j : ℕ) (A : ℤ) : List (Fin 10) :=
  (connLen_univ j A (period j).a).choose

theorem conn_spec (j : ℕ) (A : ℤ) :
    (∀ d ∈ conn j A, d = 0 ∨ d = 2) ∧ (conn j A).length = connLen j ∧
      (period j).Q ∣ (period j).a - (A * 10 ^ connLen j + wval (conn j A)) :=
  (connLen_univ j A (period j).a).choose_spec

/-- The dominating repetition count for stage `s`, as a function of the previous
staged word `prev` (length `T_{s-1}`).  It is chosen so that `R·Lₛ` exceeds both
domination bounds `s²·(T_{s-1}+mₛ)` (dom1) and `(s+1)²·(m_{s+1}+(s+1)L_{s+1})`
(dom2); the `+1` guarantees `R ≥ 1`.  It depends on `prev` but not, circularly,
on the stage word being defined. -/
noncomputable def repOf (prev : List (Fin 10)) (s : ℕ) : ℕ :=
  (max (s ^ 2 * (prev.length + connLen s))
       ((s + 1) ^ 2 * (connLen (s + 1) + (s + 1) * (period (s + 1)).L)))
    / (period s).L + 1

/-- The staged words `S 0 = [4]`,
`S (j+1) = S j · C_{j+1} · W_{j+1}^{R_{j+1}}` with `R` the dominating count. -/
noncomputable def stageWord : ℕ → List (Fin 10)
  | 0 => [(4 : Fin 10)]
  | (j + 1) => stageWord j ++ conn (j + 1) (wval (stageWord j))
      ++ blockPow (Wl (j + 1)) (repOf (stageWord j) (j + 1))

/-- Number of period copies inserted at stage `j` (dominating count for `j ≥ 1`). -/
noncomputable def rep : ℕ → ℕ
  | 0 => 1
  | (j + 1) => repOf (stageWord j) (j + 1)

theorem rep_pos (j : ℕ) : 1 ≤ rep j := by
  cases j with
  | zero => exact le_refl 1
  | succ j =>
    show 1 ≤ repOf (stageWord j) (j + 1)
    unfold repOf
    exact Nat.le_add_left 1 _

theorem stageWord_succ (j : ℕ) :
    stageWord (j + 1) = stageWord j ++ conn (j + 1) (wval (stageWord j))
      ++ blockPow (Wl (j + 1)) (rep (j + 1)) := rfl

/-- The digit sequence. -/
noncomputable def Dseq : ℕ → Fin 10 := fun n => (stageWord (n + 1)).getD n 0

/-! ## Basic bookkeeping -/

theorem stageWord_prefix_succ (j : ℕ) : stageWord j <+: stageWord (j + 1) := by
  rw [stageWord_succ]
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem stageWord_mono {i j : ℕ} (h : i ≤ j) : stageWord i <+: stageWord j := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.le_zero.mp h; exact List.prefix_rfl
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
    · exact (ih (Nat.lt_succ_iff.mp h')).trans (stageWord_prefix_succ j)
    · subst h'; exact List.prefix_rfl

theorem stageWord_length_succ (j : ℕ) :
    (stageWord (j + 1)).length
      = (stageWord j).length + connLen (j + 1) + rep (j + 1) * (period (j + 1)).L := by
  rw [stageWord_succ, List.length_append, List.length_append,
    (conn_spec (j + 1) (wval (stageWord j))).2.1, blockPow_length, Wl_length]

theorem stageWord_length_ge (j : ℕ) : j + 1 ≤ (stageWord j).length := by
  induction j with
  | zero => simp [stageWord]
  | succ j ih =>
    have hc : (period (j + 1)).L < connLen (j + 1) := connLen_gt (j + 1)
    rw [stageWord_length_succ]; omega

theorem pre4 (j : ℕ) : [(4 : Fin 10)] <+: stageWord j := by
  induction j with
  | zero => exact List.prefix_rfl
  | succ j ih => exact ih.trans (stageWord_prefix_succ j)

theorem four_le_wval (j : ℕ) : (4 : ℤ) ≤ wval (stageWord j) := by
  obtain ⟨t, ht⟩ := pre4 j
  rw [← ht, wval_append]
  have h1 : wval [(4 : Fin 10)] = 4 := by simp [wval]
  have h2 : (0 : ℤ) ≤ wval t := wval_nonneg t
  have h3 : (1 : ℤ) ≤ 10 ^ t.length := one_le_pow₀ (by norm_num)
  rw [h1]; nlinarith [h2, h3]

theorem getD_stageWord (j n : ℕ) (hn : n < (stageWord j).length) :
    (stageWord j).getD n 0 = Dseq n := by
  have hn1 : n < (stageWord (n + 1)).length := by have := stageWord_length_ge (n + 1); omega
  have e1 : (stageWord j).getD n 0 = (stageWord j)[n]'hn := (List.getElem_eq_getD (h := hn) 0).symm
  have e2 : Dseq n = (stageWord (n + 1))[n]'hn1 := by
    simp only [Dseq]; exact (List.getElem_eq_getD (h := hn1) 0).symm
  rw [e1, e2]
  rcases le_total j (n + 1) with h | h
  · exact (stageWord_mono h).getElem hn
  · exact ((stageWord_mono h).getElem hn1).symm

theorem wordPrefix_eq_take (j n : ℕ) (hn : n ≤ (stageWord j).length) :
    wordPrefix Dseq n = (stageWord j).take n := by
  apply List.ext_getElem
  · rw [wordPrefix_length, List.length_take]; omega
  · intro k hk1 hk2
    rw [wordPrefix_length] at hk1
    have hkS : k < (stageWord j).length := lt_of_lt_of_le hk1 hn
    have hL : (wordPrefix Dseq n)[k] = Dseq k := by
      simp only [wordPrefix, List.getElem_map, List.getElem_range]
    have hR : ((stageWord j).take n)[k] = Dseq k := by
      rw [List.getElem_take, ← getD_stageWord j k hkS]
      exact List.getElem_eq_getD 0
    rw [hL, hR]

theorem Dseq_zero : Dseq 0 = 4 := by
  have h0 : 0 < (stageWord 1).length := by have := stageWord_length_ge 1; omega
  have hp : (stageWord 1)[0]'h0 = (4 : Fin 10) := by
    have := ((pre4 1).getElem (i := 0) (by simp)).symm
    simpa using this
  change (stageWord 1).getD 0 0 = 4
  rw [← List.getElem_eq_getD (h := h0)]
  exact hp

theorem Dseq_ne9 : ∀ N : ℕ, ∃ m, N ≤ m ∧ (Dseq m : ℕ) ≠ 9 := by
  intro N
  have hclen1 : 1 ≤ connLen (N + 1) := by have := connLen_gt (N + 1); omega
  have hClen : (conn (N + 1) (wval (stageWord N))).length = connLen (N + 1) :=
    (conn_spec (N + 1) (wval (stageWord N))).2.1
  have hTlen : (stageWord N).length
      < (stageWord N ++ conn (N + 1) (wval (stageWord N))).length := by
    rw [List.length_append, hClen]; omega
  have hTpre : (stageWord N ++ conn (N + 1) (wval (stageWord N))) <+: stageWord (N + 1) := by
    rw [stageWord_succ]; exact List.prefix_append _ _
  have hbaselt : (stageWord N).length < (stageWord (N + 1)).length :=
    lt_of_lt_of_le hTlen hTpre.length_le
  have hCpos : 0 < (conn (N + 1) (wval (stageWord N))).length := by rw [hClen]; omega
  refine ⟨(stageWord N).length, by have := stageWord_length_ge N; omega, ?_⟩
  have h2 : (stageWord N ++ conn (N + 1) (wval (stageWord N)))[(stageWord N).length]'hTlen
      = (conn (N + 1) (wval (stageWord N)))[0]'hCpos := by
    rw [List.getElem_append_right (le_refl _)]; simp
  have hkey : Dseq (stageWord N).length = (conn (N + 1) (wval (stageWord N)))[0]'hCpos :=
    calc Dseq (stageWord N).length
        = (stageWord (N + 1)).getD (stageWord N).length 0 :=
          (getD_stageWord (N + 1) _ hbaselt).symm
      _ = (stageWord (N + 1))[(stageWord N).length]'hbaselt := (List.getElem_eq_getD 0).symm
      _ = (stageWord N ++ conn (N + 1) (wval (stageWord N)))[(stageWord N).length]'hTlen :=
          (hTpre.getElem hTlen).symm
      _ = (conn (N + 1) (wval (stageWord N)))[0]'hCpos := h2
  rw [hkey]
  have hmem : (conn (N + 1) (wval (stageWord N)))[0]'hCpos ∈ conn (N + 1) (wval (stageWord N)) :=
    List.getElem_mem hCpos
  rcases (conn_spec (N + 1) (wval (stageWord N))).1 _ hmem with h | h
  · rw [h]; decide
  · rw [h]; decide

/-! ## Compositeness of every staged prefix -/

/-- **Compositeness of every staged prefix.**  For each stage `j`, every prefix of
length `1 ≤ n ≤ |S j|` names a composite integer.  Three-way split: already-covered
prefix, prefix ending inside the stage connector, prefix ending inside one of the
`R` period copies. -/
theorem P : ∀ j n, 1 ≤ n → n ≤ (stageWord j).length →
    ¬ (wval ((stageWord j).take n)).toNat.Prime := by
  intro j
  induction j with
  | zero =>
    intro n hn1 hn2
    have hn : n = 1 := by simp only [stageWord, List.length_singleton] at hn2; omega
    subst hn
    have h1 : (stageWord 0).take 1 = [(4 : Fin 10)] := rfl
    have hw : wval [(4 : Fin 10)] = 4 := by decide
    rw [h1, hw]; decide
  | succ j ih =>
    intro n hn1 hn2
    rw [stageWord_length_succ j] at hn2
    have hClen : (conn (j + 1) (wval (stageWord j))).length = connLen (j + 1) :=
      (conn_spec (j + 1) (wval (stageWord j))).2.1
    have hSj1 : stageWord (j + 1) = stageWord j ++ conn (j + 1) (wval (stageWord j))
        ++ blockPow (Wl (j + 1)) (rep (j + 1)) := stageWord_succ j
    rcases le_or_gt n (stageWord j).length with hcaseA | hA
    · -- Case A: the prefix already appears in `stageWord j`.
      have hcut : (stageWord (j + 1)).take n = (stageWord j).take n := by
        rw [hSj1, List.take_append_of_le_length (by rw [List.length_append]; omega),
          List.take_append_of_le_length hcaseA]
      rw [hcut]; exact ih n hn1 hcaseA
    · rcases le_or_gt n ((stageWord j).length + connLen (j + 1)) with hcaseB | hB
      · -- Case B: the prefix ends inside the stage connector (last digit `∈ {0,2}`).
        obtain ⟨m, hm⟩ : ∃ m, n - (stageWord j).length = m + 1 :=
          ⟨n - (stageWord j).length - 1, by omega⟩
        have hmC : m < (conn (j + 1) (wval (stageWord j))).length := by rw [hClen]; omega
        have htake : (stageWord (j + 1)).take n
            = (stageWord j ++ (conn (j + 1) (wval (stageWord j))).take m)
              ++ [(conn (j + 1) (wval (stageWord j)))[m]'hmC] := by
          rw [hSj1, List.take_append_of_le_length (by rw [List.length_append, hClen]; omega),
            List.take_append, List.take_of_length_le (le_of_lt hA), hm,
            List.take_succ_eq_append_getElem hmC, ← List.append_assoc]
        rw [htake]
        apply even_prefix_not_prime
        · have hmem : (conn (j + 1) (wval (stageWord j)))[m]'hmC
              ∈ conn (j + 1) (wval (stageWord j)) := List.getElem_mem hmC
          rcases (conn_spec (j + 1) (wval (stageWord j))).1 _ hmem with h | h <;> rw [h] <;> decide
        · rw [wval_append]
          have h4 : (4 : ℤ) ≤ wval (stageWord j) := four_le_wval j
          have hnn : (0 : ℤ) ≤ wval ((conn (j + 1) (wval (stageWord j))).take m) := wval_nonneg _
          have hpow : (1 : ℤ) ≤ 10 ^ ((conn (j + 1) (wval (stageWord j))).take m).length :=
            one_le_pow₀ (by norm_num)
          nlinarith [h4, hnn, hpow]
      · -- Case C: the prefix ends inside the `R` period copies.
        set L := (period (j + 1)).L with hLdef
        set W := Wl (j + 1) with hWdef
        set R := rep (j + 1) with hRdef
        set pre := stageWord j ++ conn (j + 1) (wval (stageWord j)) with hpredef
        have hWL : W.length = L := Wl_length (j + 1)
        have hLpos : 0 < L := (period (j + 1)).hLpos
        have hprelen : pre.length = (stageWord j).length + connLen (j + 1) := by
          rw [hpredef, List.length_append, hClen]
        have hSj1' : stageWord (j + 1) = pre ++ blockPow W R := by
          rw [hSj1]  -- `pre` is already the first two blocks by definition
        -- decompose the interior position `t = c*L + i`, `1 ≤ i ≤ L`, `c < R`
        set t := n - pre.length with htdef
        have ht1 : 1 ≤ t := by omega
        have htR : t ≤ R * L := by omega
        set c := (t - 1) / L with hcdef
        set r := (t - 1) % L with hrdef
        have hrL : r < L := Nat.mod_lt _ hLpos
        have hdm : t - 1 = c * L + r := by
          rw [hcdef, hrdef, Nat.mul_comm]; exact (Nat.div_add_mod (t - 1) L).symm
        set i := r + 1 with hidef
        have hci : t = c * L + i := by omega
        have hi1 : 1 ≤ i := by omega
        have hiL : i ≤ L := by omega
        have hcR : c < R := by
          rcases Nat.lt_or_ge c R with h | h
          · exact h
          · exfalso
            have hmul : R * L ≤ c * L := Nat.mul_le_mul_right L h
            omega
        -- split off the `d`-many trailing copies after copy `c`
        set d := R - c - 1 with hddef
        have hbpsplit : blockPow W R = blockPow W c ++ (W ++ blockPow W d) := by
          have hRcd : R = c + (1 + d) := by omega
          rw [hRcd, blockPow_add, blockPow_add]
          simp [blockPow]
        -- the take: `pre ++ (c copies) ++ (partial copy of length i)`
        set Y := pre ++ blockPow W c with hYdef
        have hYlen : Y.length = pre.length + c * L := by
          rw [hYdef, List.length_append, blockPow_length, hWL]
        have hiWL : i ≤ W.length := by rw [hWL]; exact hiL
        have hn_eq : n = Y.length + i := by rw [hYlen]; omega
        have htake : (stageWord (j + 1)).take n = Y ++ W.take i := by
          rw [hSj1', hbpsplit, ← List.append_assoc, ← hYdef, hn_eq, List.take_append,
            List.take_of_length_le (Nat.le_add_right Y.length i), Nat.add_sub_cancel_left,
            List.take_append_of_le_length hiWL]
        rw [htake, wval_append]
        have htlen : (W.take i).length = i := by rw [List.length_take, hWL]; omega
        rw [htlen]
        -- the running value `A = wval Y` is in class `a` and exceeds `10^L`
        have hV : wval W = wval (List.ofFn (period (j + 1)).W₀) := by rw [hWdef, Wl]
        have hQ : (period (j + 1)).Q ∣
            (period (j + 1)).a * (10 ^ W.length - 1) + wval W := by
          rw [hWL, hV]; exact (period (j + 1)).hres
        have hbase : (period (j + 1)).Q ∣ (period (j + 1)).a - wval pre := by
          rw [hpredef, wval_append, hClen]
          exact (conn_spec (j + 1) (wval (stageWord j))).2.2
        have hAeq : wval Y = iterPeriod W.length (wval W) c (wval pre) := by
          rw [hYdef]; exact wval_append_blockPow W c pre
        have hAa : (period (j + 1)).Q ∣ (period (j + 1)).a - wval Y := by
          rw [hAeq, hWL]
          exact iterPeriod_mem_class (by rw [← hWL]; exact hQ) c hbase
        have hAbig : (10 : ℤ) ^ W.length < wval Y := by
          rw [hWL]
          have hYval : wval Y = wval pre * 10 ^ (blockPow W c).length + wval (blockPow W c) := by
            rw [hYdef, wval_append]
          have hbp_nn : (0 : ℤ) ≤ wval (blockPow W c) := wval_nonneg _
          have hpow1 : (1 : ℤ) ≤ 10 ^ (blockPow W c).length := one_le_pow₀ (by norm_num)
          have hpre_nn : (0 : ℤ) ≤ wval pre := wval_nonneg _
          have hpreval : wval pre = wval (stageWord j) * 10 ^ connLen (j + 1)
              + wval (conn (j + 1) (wval (stageWord j))) := by
            rw [hpredef, wval_append, hClen]
          have h4 : (4 : ℤ) ≤ wval (stageWord j) := four_le_wval j
          have hconn_nn : (0 : ℤ) ≤ wval (conn (j + 1) (wval (stageWord j))) := wval_nonneg _
          have hpc : (10 : ℤ) ^ L < 10 ^ connLen (j + 1) :=
            pow_lt_pow_right₀ (by norm_num) (connLen_gt (j + 1))
          have hpcpos : (0 : ℤ) < 10 ^ connLen (j + 1) := by positivity
          have hprod : (0 : ℤ) ≤ (wval (stageWord j) - 4) * 10 ^ connLen (j + 1) :=
            mul_nonneg (by linarith) hpcpos.le
          nlinarith [hYval, hbp_nn, hpow1, hpre_nn, hpreval, h4, hconn_nn, hpc, hpcpos, hprod]
        refine interior_not_prime (Q := (period (j + 1)).Q) (a := (period (j + 1)).a)
          hi1 ?_ hQ hAa hAbig ?_
        · rw [hWL]; exact hiL
        · have hcert := (period (j + 1)).hcert i hi1 hiL
          rw [hWL]
          exact hcert

/-- **`Dseq` compositeness.**  Every prefix of length `≥ 1` names a composite. -/
theorem Dseq_composite : ∀ n, 1 ≤ n → ¬ (wval (wordPrefix Dseq n)).toNat.Prime := by
  intro n hn1
  have hn : n ≤ (stageWord n).length := by have := stageWord_length_ge n; omega
  rw [wordPrefix_eq_take n n hn]
  exact P n n hn1 hn

/-! ## Domination inequalities (for §9 normality)

`rep (j+1)` is large enough that the stage-`(j+1)` period block dominates: it
exceeds the length of everything before it (`dom1`) and forces the total stage
length past the next stage's connector-plus-period requirement (`dom2`). -/

private theorem lt_div_succ_mul (m : ℕ) {L : ℕ} (hL : 0 < L) : m < (m / L + 1) * L :=
  (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)

theorem rep_dom1 (j : ℕ) :
    (j + 1) ^ 2 * ((stageWord j).length + connLen (j + 1))
      < rep (j + 1) * (period (j + 1)).L := by
  have hL : 0 < (period (j + 1)).L := (period (j + 1)).hLpos
  show (j + 1) ^ 2 * ((stageWord j).length + connLen (j + 1))
      < repOf (stageWord j) (j + 1) * (period (j + 1)).L
  unfold repOf
  exact lt_of_le_of_lt (le_max_left _ _) (lt_div_succ_mul _ hL)

theorem rep_dom2 (j : ℕ) :
    (j + 1 + 1) ^ 2 * (connLen (j + 1 + 1) + (j + 1 + 1) * (period (j + 1 + 1)).L)
      < (stageWord (j + 1)).length := by
  have hL : 0 < (period (j + 1)).L := (period (j + 1)).hLpos
  have hb2 : (j + 1 + 1) ^ 2 * (connLen (j + 1 + 1) + (j + 1 + 1) * (period (j + 1 + 1)).L)
      < rep (j + 1) * (period (j + 1)).L := by
    show _ < repOf (stageWord j) (j + 1) * (period (j + 1)).L
    unfold repOf
    exact lt_of_le_of_lt (le_max_right _ _) (lt_div_succ_mul _ hL)
  rw [stageWord_length_succ]
  omega

end NormalCompositePrefixes.Real
