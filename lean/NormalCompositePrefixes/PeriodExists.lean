import NormalCompositePrefixes.Existence
import NormalCompositePrefixes.Lemma1

/-!
# Layer E: Lemma 1, assembled (§3–§4)

Combining the probabilistic existence (`good_word_exists`) with the deterministic
setup (`certified_setup`), we obtain, for every `k`, `ε > 0`, `L₀`, a length-`L`
word (as `List.ofFn` of a cyclically `(k,ε)`-normal `Fin`-word) together with a
modulus `Q` and residue `a` such that every interior prefix is composite in the
sense `interior_not_prime` requires.  This is the full certified-period existence
that the staged construction (§6) consumes.
-/

open Filter Topology Finset

namespace NormalCompositePrefixes

open SecondMoment

/-- The list of a rotated word is the list rotation. -/
theorem ofFn_rot {L : ℕ} [NeZero L] (W : Word L) (i : Fin L) :
    List.ofFn (rot i W) = (List.ofFn W).drop i ++ (List.ofFn W).take i := by
  have hi : (i : ℕ) < L := i.isLt
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_drop, List.length_take]
    omega
  · intro j h1 h2
    rw [List.length_ofFn] at h1
    have hjL : j < L := h1
    have hdl : ((List.ofFn W).drop i).length = L - i := by
      simp [List.length_drop, List.length_ofFn]
    by_cases hc : j < L - i
    · rw [List.getElem_ofFn, List.getElem_append_left (by rw [hdl]; exact hc),
        List.getElem_drop, List.getElem_ofFn, rot]
      congr 1
      apply Fin.ext
      simp only [Fin.val_add]
      rw [Nat.mod_eq_of_lt (by omega)]
    · have hge : L - i ≤ j := by omega
      rw [List.getElem_ofFn, List.getElem_append_right (by rw [hdl]; omega),
        List.getElem_take, List.getElem_ofFn, rot]
      congr 1
      apply Fin.ext
      simp only [Fin.val_add, hdl]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

/-- A prime dividing `10` must be `2` or `5`; if it also divides an integer coprime
to both, we reach a contradiction. -/
private theorem prime_dvd_ten_absurd {p m : ℕ} (hp : p.Prime) (hd : p ∣ 10)
    (h2 : ¬ 2 ∣ m) (h5 : ¬ 5 ∣ m) (hpm : p ∣ m) : False := by
  have hd25 : p ∣ 2 * 5 := by norm_num at hd ⊢; exact hd
  rcases (hp.dvd_mul.mp hd25) with h | h
  · have he : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    exact h2 (he ▸ hpm)
  · have he : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
    exact h5 (he ▸ hpm)

/-- Each interior prefix of a good word is `Handled`:  its `i`-th prefix is either
even / `5`-divisible, or carries a raw rotation prime certificate coming from the
non-badness of the rotation ending at position `i`. -/
private theorem handled_prefix {L : ℕ} [NeZero L] (W₀ : Word L)
    (hnobad : ∀ i : Fin L, wordVal (rot i W₀) ∉ badBelow L)
    (i : ℕ) (hi1 : 1 ≤ i) (hiL0 : i ≤ (List.ofFn W₀).length) :
    Handled (List.ofFn W₀) i := by
  classical
  set Wl := List.ofFn W₀ with hWl
  have hlen : Wl.length = L := by rw [hWl]; exact List.length_ofFn
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  rw [hlen] at hiL0
  have hidx : i - 1 < L := by omega
  set d : Fin 10 := W₀ ⟨i - 1, hidx⟩ with hd
  have hdZ : (d : ℤ) = ((d : ℕ) : ℤ) := by norm_cast
  have hiWl : i - 1 < Wl.length := by rw [hlen]; exact hidx
  have htake : Wl.take i = Wl.take (i - 1) ++ [d] := by
    have key := List.take_succ_eq_append_getElem (l := Wl) (i := i - 1) hiWl
    have hgi : Wl[i - 1] = d := by simp [hWl, hd, List.getElem_ofFn]
    rw [hgi] at key
    have hii : i - 1 + 1 = i := by omega
    rw [hii] at key
    exact key
  have hiLwl : i ≤ Wl.length := by rw [hlen]; omega
  unfold Handled
  rw [hlen]
  have hdlt : (d : ℕ) < 10 := d.isLt
  rcases Nat.even_or_odd (d : ℕ) with heven | hodd
  · have hd2 : (2 : ℤ) ∣ (d : ℤ) := by
      have h2 : (2 : ℤ) ∣ ((d : ℕ) : ℤ) := by exact_mod_cast heven.two_dvd
      rw [hdZ]; exact h2
    exact Or.inl (Or.inl (by rw [htake]; exact two_dvd_wval_snoc _ hd2))
  · by_cases h5 : (d : ℕ) = 5
    · have hdeq : d = (5 : Fin 10) := by apply Fin.ext; simp [h5]
      exact Or.inl (Or.inr (by rw [htake, hdeq]; exact five_dvd_wval_snoc_five _))
    · have hmod2 : (d : ℕ) % 2 = 1 := Nat.odd_iff.mp hodd
      have hd2 : ¬ (2 : ℤ) ∣ (d : ℤ) := by
        intro h; rw [hdZ] at h
        have : (2 : ℕ) ∣ (d : ℕ) := by exact_mod_cast h
        omega
      have hd5 : ¬ (5 : ℤ) ∣ (d : ℤ) := by
        intro h; rw [hdZ] at h
        have : (5 : ℕ) ∣ (d : ℕ) := by exact_mod_cast h
        omega
      set V : ℤ := wval (Wl.drop i) * 10 ^ i + wval (Wl.take i) with hVdef
      have hVrot : wval (Wl.drop i ++ Wl.take i) = V := by
        rw [hVdef, wval_rotation Wl hiLwl]
      have hVval : V = wval (Wl.drop i ++ Wl.take (i - 1)) * 10 + (d : ℤ) := by
        rw [← hVrot, htake, ← List.append_assoc, wval_snoc]
      have hV2 : ¬ (2 : ℤ) ∣ V := by
        rw [hVval]; intro h; apply hd2
        have h10 : (2 : ℤ) ∣ wval (Wl.drop i ++ Wl.take (i - 1)) * 10 :=
          ⟨wval (Wl.drop i ++ Wl.take (i - 1)) * 5, by ring⟩
        omega
      have hV5 : ¬ (5 : ℤ) ∣ V := by
        rw [hVval]; intro h; apply hd5
        have h10 : (5 : ℤ) ∣ wval (Wl.drop i ++ Wl.take (i - 1)) * 10 :=
          ⟨wval (Wl.drop i ++ Wl.take (i - 1)) * 2, by ring⟩
        omega
      have hVnonneg : 0 ≤ V := by rw [← hVrot]; exact wval_nonneg _
      have hVne : V ≠ 0 := fun h => hV2 (h ▸ dvd_zero 2)
      have hVpos : 0 < V := lt_of_le_of_ne hVnonneg (Ne.symm hVne)
      have hVcast : (V.toNat : ℤ) = V := Int.toNat_of_nonneg hVnonneg
      have hVposNat : 0 < V.toNat := by omega
      have hrotlen : (Wl.drop i ++ Wl.take i).length = L := by
        simp only [List.length_append, List.length_drop, List.length_take, hlen]
        omega
      have hVlt : V < 10 ^ L := by
        rw [← hVrot]
        have := wval_lt_pow (Wl.drop i ++ Wl.take i)
        rwa [hrotlen] at this
      have hVltNat : V.toNat < 10 ^ L := by
        have hcast : ((V.toNat : ℤ)) < ((10 ^ L : ℕ) : ℤ) := by
          rw [hVcast]; push_cast; exact hVlt
        exact_mod_cast hcast
      set i' : Fin L := ⟨i % L, Nat.mod_lt _ hLpos⟩ with hi'
      have hwordval : wordVal (rot i' W₀) = V.toNat := by
        rw [wordVal, ofFn_rot, ← hWl]
        congr 1
        change wval (Wl.drop (i % L) ++ Wl.take (i % L)) = V
        by_cases hlt : i < L
        · rw [Nat.mod_eq_of_lt hlt]; exact hVrot
        · have hiEq : i = L := by omega
          have h0 : i % L = 0 := by rw [hiEq]; exact Nat.mod_self L
          rw [h0, List.drop_zero, List.take_zero, List.append_nil, ← hVrot, hiEq,
            List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append,
            List.take_of_length_le (le_of_eq hlen)]
      have hnb := hnobad i'
      rw [hwordval] at hnb
      simp only [badBelow] at hnb
      rw [Finset.mem_filter, not_and] at hnb
      have hin : V.toNat ∈ Finset.Ico 1 (10 ^ L) := Finset.mem_Ico.mpr ⟨hVposNat, hVltNat⟩
      have hnsub := hnb hin
      obtain ⟨p, hp_in, hp_notin⟩ := Finset.not_subset.mp hnsub
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_in
      have hp_dvd : p ∣ V.toNat := Nat.dvd_of_mem_primeFactors hp_in
      have h10L : 1 < 10 ^ L := Nat.one_lt_pow hLpos.ne' (by norm_num)
      have hM0 : Mnum L ≠ 0 := by unfold Mnum; omega
      have hpM : ¬ p ∣ Mnum L := fun hdv =>
        hp_notin ((Nat.mem_primeFactors_of_ne_zero hM0).mpr ⟨hp_prime, hdv⟩)
      have hV2nat : ¬ 2 ∣ V.toNat := fun hdv => hV2 (by
        have : (2 : ℤ) ∣ (V.toNat : ℤ) := by exact_mod_cast hdv
        rwa [hVcast] at this)
      have hV5nat : ¬ 5 ∣ V.toNat := fun hdv => hV5 (by
        have : (5 : ℤ) ∣ (V.toNat : ℤ) := by exact_mod_cast hdv
        rwa [hVcast] at this)
      refine Or.inr ⟨(p : ℤ), Nat.prime_iff_prime_int.mp hp_prime, ?_, ?_, ?_, ?_⟩
      · have hle1 : (1 : ℕ) ≤ 10 ^ L := Nat.one_le_pow _ _ (by norm_num)
        have hcastM : ((Mnum L : ℕ) : ℤ) = (10 : ℤ) ^ L - 1 := by
          unfold Mnum; rw [Nat.cast_sub hle1]; push_cast; ring
        rw [← hcastM]; intro h; exact hpM (by exact_mod_cast h)
      · have : (p : ℤ) ∣ (V.toNat : ℤ) := by exact_mod_cast hp_dvd
        rwa [hVcast] at this
      · intro h
        have hpnat : p ∣ 10 := by exact_mod_cast h
        exact prime_dvd_ten_absurd hp_prime hpnat hV2nat hV5nat hp_dvd
      · rw [Int.natAbs_natCast]
        exact lt_of_le_of_lt (Nat.le_of_dvd hVposNat hp_dvd) hVltNat

/-- **Certified period existence (Lemma 1).**  `W₀` is cyclically `(k,ε)`-normal,
and its list `W = List.ofFn W₀` carries a certified-period `(Q, a)` making every
interior prefix composite. -/
theorem certPeriodExists (k L₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (inst : NeZero L) (hk : k ≤ L) (W₀ : Word L) (Q a : ℤ),
      L₀ ≤ L ∧ 0 < L ∧
      0 < Q ∧ Odd Q ∧ IsCoprime (10 : ℤ) Q ∧
      Q ∣ a * (10 ^ L - 1) + wval (List.ofFn W₀) ∧
      (List.ofFn W₀).length = L ∧
      (∀ i, 1 ≤ i → i ≤ L →
        ((2 : ℤ) ∣ wval ((List.ofFn W₀).take i) ∨
            (5 : ℤ) ∣ wval ((List.ofFn W₀).take i)) ∨
        ∃ q : ℤ, Prime q ∧ q ∣ Q ∧ ¬ q ∣ (10 ^ L - 1) ∧
          q ∣ (wval ((List.ofFn W₀).drop i) * 10 ^ i + wval ((List.ofFn W₀).take i)) ∧
          q.natAbs < 10 ^ L) ∧
      @CyclicallyNormal L inst k ε hk W₀ := by
  obtain ⟨L, inst, hk, hL0, W₀, hnobad, hnormal⟩ := good_word_exists k L₀ hε
  have hlen : (List.ofFn W₀).length = L := List.length_ofFn
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have handled : ∀ i, 1 ≤ i → i ≤ (List.ofFn W₀).length → Handled (List.ofFn W₀) i :=
    fun i hi1 hiL => handled_prefix W₀ hnobad i hi1 hiL
  obtain ⟨Q, a, hQpos, hQodd, hQcop, hres, hconc⟩ :=
    certified_setup (W := List.ofFn W₀) (by rw [hlen]; omega) handled
  refine ⟨L, inst, hk, W₀, Q, a, hL0, hLpos, hQpos, hQodd, hQcop, ?_, hlen, ?_, hnormal⟩
  · rw [hlen] at hres; exact hres
  · intro i hi1 hiL
    have hc := hconc i hi1 (by rw [hlen]; exact hiL)
    rw [hlen] at hc; exact hc

end NormalCompositePrefixes
