module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22350.PseudoweightSingleLevelCore

/-!
# Constant-Pseudoweight Positive Eulerian Cases (i) and (ii)-Low (Theorem 5.4)

Positive Eulerian sufficiency proofs for cases (i) and (ii)-low of Theorem 5.4 of
`arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section PseudoWeightSingleLevelEulerian

lemma isEulerian_of_all_reach_center {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (r : ℚ)
    (c : KTuple k n) (hc : pseudoWeight c = r)
    (hall : ∀ a : KTuple k n, pseudoWeight a = r →
      EdgeReachable (pseudoWeightSubgraph hn r r) hn a c ∧
        EdgeReachable (pseudoWeightSubgraph hn r r) hn c a) :
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r r) := by
  rw [isEulerianSubgraph_iff]
  classical
  let P := pseudoWeightSubgraph (k := k) hn r r
  refine ⟨pseudoWeightSubgraph_nonempty hn (le_of_eq hc.symm) (le_of_eq hc),
    lemma_P_balanced (k := k) hn r r, ?_⟩
  apply isStronglyConnected_weightSubgraph_of_edgeReachable hn pseudoWeight
    (pseudoWeightQ_cyclicShift (by omega)) r r
  intro a b ha_lo ha_hi hb_lo hb_hi
  have ha : pseudoWeight a = r := le_antisymm ha_hi ha_lo
  have hb : pseudoWeight b = r := le_antisymm hb_hi hb_lo
  have hc_adj : P.Adj (tupleSrc hn c) (tupleDst hn c) :=
    (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r r c).mpr ⟨le_of_eq hc.symm, le_of_eq hc⟩
  exact (hall a ha).1.trans hc_adj (hall b hb).2

lemma twoPseudoSymbolWeight_ge_two {k : ℕ} (hk : 3 ≤ k) (x : ZMod k) :
    2 ≤ twoPseudoSymbolWeight k x := by
  have : NeZero k := ⟨by omega⟩
  rw[twoPseudoSymbolWeight_def]
  split_ifs with hx
  · omega
  · have hpos : 1 ≤ x.val := Nat.one_le_iff_ne_zero.mpr fun hv ↦ hx ((ZMod.val_eq_zero x).mp hv)
    omega

lemma twoPseudoSymbolWeight_le_two_sub_one {k : ℕ} (hk : 3 ≤ k) (x : ZMod k) :
    twoPseudoSymbolWeight k x ≤ 2 * (k - 1) := by
  have : NeZero k := ⟨by omega⟩
  rw[twoPseudoSymbolWeight_def]
  split_ifs with hx
  · omega
  · have hlt : x.val ≤ k - 1 := Nat.le_pred_of_lt (ZMod.val_lt x)
    omega

lemma isCyclicShift_of_unique_pos {k n : ℕ} (hn : 2 ≤ n) (base other : ZMod k)
    (a : KTuple k n) (p : Fin n) (hp : coord a p = other)
    (hrest : ∀ i : Fin n, i ≠ p → coord a i = base) :
    IsCyclicShiftOf (tupleOfFn fun i : Fin n ↦ if i.1 = 0 then other else base) a := by
  let c : KTuple k n := tupleOfFn fun i : Fin n ↦ if i.1 = 0 then other else base
  have hshift : a = cyclicShift^[(n - p.1) % n] c := by
    ext i
    rw[coord_iterate_cyclicShift (by omega)]
    dsimp [c]
    rw[coord_tupleOfFn]
    have hmod_iff : (i.1 + (n - p.1) % n) % n = 0 ↔ i = p := by
      have h1 : (i.1 + (n - p.1) % n) % n = (i.1 + (n - p.1)) % n := Nat.add_mod_mod _ _ _
      rw[h1]
      constructor
      · intro h0
        have hp_lt := p.2
        have hi_lt := i.2
        by_cases hip : i.1 < p.1
        · have hlt : i.1 + (n - p.1) < n := by omega
          rw[Nat.mod_eq_of_lt hlt] at h0
          omega
        · have hsub : i.1 + (n - p.1) = (i.1 - p.1) + n := by omega
          rw[hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
          exact Fin.ext (by omega)
      · rintro rfl
        have hi_lt := i.2
        have hsum : i.1 + (n - i.1) = n := by omega
        rw[hsum, Nat.mod_self]
    split_ifs with h0
    · obtain rfl := hmod_iff.mp h0
      exact hp
    · have hne : i ≠ p := fun h ↦ h0 (hmod_iff.mpr h)
      exact hrest i hne
  exact (isCyclicShiftOf_iff_exists_iterate (by omega) _ _).mpr ⟨(n - p.1) % n, hshift⟩

lemma isEulerian_pseudoWeight_case_i {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n)
    (r : ℚ) (hr : r = (n : ℚ) ∨ r = ((k - 1 : ℕ) : ℚ) * (n : ℚ)) :
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r r) := by
  have : Fact (1 < k) := ⟨by omega⟩
  rcases hr with rfl | rfl
  · let c : KTuple k n := tupleOfFn fun _ ↦ (1 : ZMod k)
    have hc : pseudoWeight c = (n : ℚ) := by
      have h2 : twoPseudoWeight c = 2 * n := by
        simp[c, twoPseudoWeight_def, twoPseudoSymbolWeight_def, ZMod.val_one, Nat.mul_comm]
      have hq := two_mul_pseudoWeight c
      rw[h2, Nat.cast_mul, Nat.cast_ofNat] at hq
      linarith
    refine isEulerian_of_all_reach_center hn (n : ℚ) c hc fun a ha ↦ ?_
    have ha_eq : a = c := by
      have h2a : twoPseudoWeight a = 2 * n := by
        have hq := two_mul_pseudoWeight a
        rw[ha] at hq
        exact Nat.cast_injective (by exact_mod_cast hq.symm)
      ext i
      dsimp [c]
      rw[coord_tupleOfFn]
      by_contra hne1
      have hge : 3 ≤ twoPseudoSymbolWeight k (coord a i) := by
        rw[twoPseudoSymbolWeight_def]
        split_ifs with h0
        · omega
        · have hv0 : (coord a i).val ≠ 0 := fun hv ↦ h0 ((ZMod.val_eq_zero _).mp hv)
          have hv1 : (coord a i).val ≠ 1 := fun hv ↦
            hne1 (ZMod.val_injective k (by rw[hv, ZMod.val_one]))
          omega
      have hsum : 2 * n + 1 ≤ twoPseudoWeight a := by
        rw[twoPseudoWeight_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have herase :
            2 * (n - 1) ≤ ∑ j ∈ Finset.univ.erase i, twoPseudoSymbolWeight k (coord a j) := by
          calc 2 * (n - 1) = ∑ _j ∈ Finset.univ.erase i, 2 := by
                rw[Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ j ∈ Finset.univ.erase i, twoPseudoSymbolWeight k (coord a j) :=
                Finset.sum_le_sum fun j _ ↦ twoPseudoSymbolWeight_ge_two hk _
        omega
      omega
    subst ha_eq
    exact ⟨.refl _ _ c, .refl _ _ c⟩
  · let c : KTuple k n := tupleOfFn fun _ ↦ ((k - 1 : ℕ) : ZMod k)
    have hk1 : k - 1 < k := by omega
    have hkm1_nz : ((k - 1 : ℕ) : ZMod k) ≠ 0 := by
      intro h0; have := congrArg ZMod.val h0
      rw[ZMod.val_natCast_of_lt hk1, ZMod.val_zero] at this; omega
    have hc : pseudoWeight c = ((k - 1 : ℕ) : ℚ) * (n : ℚ) := by
      have h2 : twoPseudoWeight c = 2 * (k - 1) * n := by
        simp[c, twoPseudoWeight_def, twoPseudoSymbolWeight_def, hkm1_nz, ZMod.val_natCast_of_lt hk1]
        ring
      have hq := two_mul_pseudoWeight c
      rw[h2] at hq
      push_cast at hq ⊢
      linarith
    refine isEulerian_of_all_reach_center hn (((k - 1 : ℕ) : ℚ) * (n : ℚ)) c hc fun a ha ↦ ?_
    have ha_eq : a = c := by
      have h2a : twoPseudoWeight a = 2 * (k - 1) * n := by
        have hq := two_mul_pseudoWeight a
        rw[ha] at hq
        have h2a' : twoPseudoWeight a = 2 * ((k - 1) * n) := by exact_mod_cast hq.symm
        rw[h2a']; ring
      ext i
      dsimp [c]
      rw[coord_tupleOfFn]
      by_contra hne
      have hle : twoPseudoSymbolWeight k (coord a i) ≤ 2 * (k - 1) - 1 := by
        rw[twoPseudoSymbolWeight_def]
        split_ifs with h0
        · omega
        · have hlt := ZMod.val_lt (coord a i)
          have hv : (coord a i).val ≠ k - 1 := fun hv ↦
            hne (ZMod.val_injective k (by rw[hv, ZMod.val_natCast_of_lt hk1]))
          omega
      have hsum : twoPseudoWeight a ≤ 2 * (k - 1) * n - 1 := by
        rw[twoPseudoWeight_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have herase :
            ∑ j ∈ Finset.univ.erase i, twoPseudoSymbolWeight k (coord a j) ≤
              2 * (k - 1) * (n - 1) := by
          calc ∑ j ∈ Finset.univ.erase i, twoPseudoSymbolWeight k (coord a j)
              ≤ ∑ _j ∈ Finset.univ.erase i, 2 * (k - 1) :=
                Finset.sum_le_sum fun j _ ↦ twoPseudoSymbolWeight_le_two_sub_one hk _
            _ = 2 * (k - 1) * (n - 1) := by
                rw[Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
        have hmul_sub : 2 * (k - 1) * (n - 1) + 2 * (k - 1) = 2 * (k - 1) * n := by
          cases n with | zero => omega | succ m => simp[Nat.mul_succ]
        have hle1 : twoPseudoSymbolWeight k (coord a i) + 1 ≤ 2 * (k - 1) := by omega
        have hstrict : twoPseudoSymbolWeight k (coord a i) +
            ∑ j ∈ Finset.univ.erase i, twoPseudoSymbolWeight k (coord a j) + 1 ≤
              2 * (k - 1) * n := by linarith
        omega
      have hpos : 1 ≤ 2 * (k - 1) * n := Nat.mul_pos (by omega) (by omega)
      omega
    subst ha_eq
    exact ⟨.refl _ _ c, .refl _ _ c⟩

lemma isEulerian_pseudoWeight_case_ii_low {k n : ℕ} [NeZero k] (hk : 4 ≤ k) (hn : 2 ≤ n) :
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn ((n : ℚ) + 1) ((n : ℚ) + 1)) := by
  have : Fact (1 < k) := ⟨by omega⟩
  let r : ℚ := (n : ℚ) + 1
  let c : KTuple k n := tupleOfFn fun i : Fin n ↦ if i.1 = 0 then (2 : ZMod k) else 1
  have htwo_nz : (2 : ZMod k) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw[show (2 : ZMod k) = ((2 : ℕ) : ZMod k) from rfl, ZMod.val_natCast_of_lt (by omega),
      ZMod.val_zero] at this; omega
  have htwo_val : (2 : ZMod k).val = 2 := by
    rw[show (2 : ZMod k) = ((2 : ℕ) : ZMod k) from rfl, ZMod.val_natCast_of_lt (by omega)]
  have hc : pseudoWeight c = r := by
    have h2 : twoPseudoWeight c = 2 * n + 2 := by
      rw[twoPseudoWeight_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
      have h0 : twoPseudoSymbolWeight k (coord c ⟨0, by omega⟩) = 4 := by
        simp[c, twoPseudoSymbolWeight_def, htwo_nz, htwo_val]
      have her :
          ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
            twoPseudoSymbolWeight k (coord c i) = 2 * (n - 1) := by
        have hcongr :
            ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
              twoPseudoSymbolWeight k (coord c i) =
              ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp[c, hne, twoPseudoSymbolWeight_def, ZMod.val_one]
        rw[hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
      omega
    have hq := two_mul_pseudoWeight c
    rw[h2] at hq
    dsimp [r]
    push_cast at hq ⊢
    linarith
  refine isEulerian_of_all_reach_center hn r c hc fun a ha ↦ ?_
  have h2a : twoPseudoWeight a = 2 * n + 2 := by
    have hq := two_mul_pseudoWeight a
    rw[ha] at hq
    dsimp [r] at hq
    exact Nat.cast_injective (by exact_mod_cast hq.symm)
  have hsym_le4 : ∀ i : Fin n, twoPseudoSymbolWeight k (coord a i) ≤ 4 := by
    intro i
    by_contra hgt
    have hsum : 2 * n + 3 ≤ twoPseudoWeight a := by
      rw[twoPseudoWeight_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have her :
          2 * (n - 1) ≤ ∑ j ∈ Finset.univ.erase i, twoPseudoSymbolWeight k (coord a j) := by
        calc 2 * (n - 1) = ∑ _j ∈ Finset.univ.erase i, 2 := by
              rw[Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ j ∈ Finset.univ.erase i, twoPseudoSymbolWeight k (coord a j) :=
              Finset.sum_le_sum fun j _ ↦ twoPseudoSymbolWeight_ge_two (by omega) _
      omega
    omega
  have hex_ne1 : ∃ p : Fin n, coord a p ≠ 1 := by
    by_contra hall1
    push Not at hall1
    have hsum : twoPseudoWeight a = 2 * n := by
      have hcongr : ∀ i : Fin n, twoPseudoSymbolWeight k (coord a i) = 2 := fun i ↦ by
        simp[hall1 i, twoPseudoSymbolWeight_def, ZMod.val_one]
      simp[twoPseudoWeight_def, hcongr, Nat.mul_comm]
    omega
  obtain ⟨p, hp_ne1⟩ := hex_ne1
  have hrest1 : ∀ i : Fin n, i ≠ p → coord a i = 1 := by
    intro i hip
    by_contra hi_ne1
    have hge4 (x : ZMod k) (hx : x ≠ 1) : 4 ≤ twoPseudoSymbolWeight k x := by
      rw[twoPseudoSymbolWeight_def]
      split_ifs with h0
      · omega
      · have hv0 : x.val ≠ 0 := fun hv ↦ h0 ((ZMod.val_eq_zero _).mp hv)
        have hv1 : x.val ≠ 1 := fun hv ↦ hx (ZMod.val_injective k (by rw[hv, ZMod.val_one]))
        omega
    have hsum : 2 * n + 4 ≤ twoPseudoWeight a := by
      rw[twoPseudoWeight_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase (Finset.univ.erase p) _
          (Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩)]
      have her :
          2 * (n - 2) ≤
            ∑ j ∈ (Finset.univ.erase p).erase i, twoPseudoSymbolWeight k (coord a j) := by
        calc 2 * (n - 2) ≤ ∑ _j ∈ (Finset.univ.erase p).erase i, 2 := by
              rw[Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩),
                Finset.card_erase_of_mem (Finset.mem_univ p),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              omega
          _ ≤ ∑ j ∈ (Finset.univ.erase p).erase i, twoPseudoSymbolWeight k (coord a j) :=
              Finset.sum_le_sum fun j _ ↦ twoPseudoSymbolWeight_ge_two (by omega) _
      have hp4 := hge4 (coord a p) hp_ne1
      have hi4 := hge4 (coord a i) hi_ne1
      omega
    omega
  have hp_cases : coord a p = 2 ∨ (k = 4 ∧ coord a p = 0) := by
    have hle := hsym_le4 p
    rw[twoPseudoSymbolWeight_def] at hle
    split_ifs at hle with hp0
    · exact .inr ⟨by omega, hp0⟩
    · have hv0 : (coord a p).val ≠ 0 := fun hv ↦ hp0 ((ZMod.val_eq_zero _).mp hv)
      have hv1 : (coord a p).val ≠ 1 := fun hv ↦
        hp_ne1 (ZMod.val_injective k (by rw[hv, ZMod.val_one]))
      have hv2 : (coord a p).val = 2 := by omega
      exact .inl (ZMod.val_injective k (by rw[hv2, htwo_val]))
  rcases hp_cases with hp2 | ⟨rfl, hp0⟩
  · have hsh := isCyclicShift_of_unique_pos hn 1 2 a p hp2 hrest1
    exact ⟨hsh.symm.edgeReachable hn r r (le_of_eq ha.symm) (le_of_eq ha),
      hsh.edgeReachable hn r r (le_of_eq hc.symm) (le_of_eq hc)⟩
  · let c₀ : KTuple 4 n := tupleOfFn fun i : Fin n ↦ if i.1 = 0 then (0 : ZMod 4) else 1
    have hsh := isCyclicShift_of_unique_pos hn (1 : ZMod 4) 0 a p hp0 hrest1
    have hc₀ : pseudoWeight c₀ = r := by
      have h2 : twoPseudoWeight c₀ = 2 * n + 2 := by
        rw [twoPseudoWeight_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
        have h0 : twoPseudoSymbolWeight 4 (coord c₀ ⟨0, by omega⟩) = 4 := by
          simp[c₀, twoPseudoSymbolWeight_def]
        have her :
            ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
              twoPseudoSymbolWeight 4 (coord c₀ i) = 2 * (n - 1) := by
          have hcongr :
              ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
                twoPseudoSymbolWeight 4 (coord c₀ i) =
                ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), 2 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            simp[c₀, hne, twoPseudoSymbolWeight_def, ZMod.val_one]
          rw[hcongr, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
        omega
      have hq := two_mul_pseudoWeight c₀
      rw[h2] at hq
      dsimp [r]
      push_cast at hq ⊢
      linarith
    have hdiff0 : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → coord c₀ i = coord c i := by
      intro i hi
      have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp[c₀, c, hne]
    obtain ⟨hc₀_c, hc_c₀⟩ := lemma_one_change hn pseudoWeight
      (isPermutationAgnostic_pseudoWeight 4 n) (le_refl r) hc₀ hc ⟨0, by omega⟩ hdiff0
    have ha_c₀ := hsh.symm.edgeReachable hn r r (le_of_eq ha.symm) (le_of_eq ha)
    have hc₀_a := hsh.edgeReachable hn r r (le_of_eq hc₀.symm) (le_of_eq hc₀)
    have hc₀_adj :
        (pseudoWeightSubgraph (k := 4) hn r r).Adj (tupleSrc hn c₀) (tupleDst hn c₀) :=
      (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r r c₀).mpr
        ⟨le_of_eq hc₀.symm, le_of_eq hc₀⟩
    exact ⟨ha_c₀.trans hc₀_adj hc₀_c, hc_c₀.trans hc₀_adj hc₀_a⟩

end PseudoWeightSingleLevelEulerian

end Papers.arxiv_2607_22350
