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

public import Papers.arxiv_2607_22350.PseudoweightPositiveBasic

/-!
# Constant-Pseudoweight Negation Duality and Positive Cases (ii)-High, (iii), (iv) (Theorem 5.4)

Negation duality (`mapTuple`, `negTuple`, `pseudoWeightSubgraph_neg_isEulerian`) and positive
Eulerian sufficiency proofs for cases (ii)-high, (iii), and (iv) of Theorem 5.4 of
`arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section PseudoWeightPositiveDuality

/-- Apply a symbol map `g : ZMod k₁ → ZMod k₂` coordinatewise to a $k_1$-ary $m$-tuple. -/
@[expose]
def mapTuple {k₁ k₂ m : ℕ} (g : ZMod k₁ → ZMod k₂) (a : KTuple k₁ m) : KTuple k₂ m :=
  tupleOfFn fun i : Fin m ↦ g (coord a i)

@[simp]
lemma coord_mapTuple {k₁ k₂ m : ℕ} (g : ZMod k₁ → ZMod k₂) (a : KTuple k₁ m) (i : Fin m) :
    coord (mapTuple g a) i = g (coord a i) := by
  simp[mapTuple]

lemma deBruijnAdj_mapTuple {k₁ k₂ m : ℕ} (hm : 1 ≤ m) (g : ZMod k₁ → ZMod k₂)
    {u v : KTuple k₁ m} (huv : DeBruijnAdj u v) :
    DeBruijnAdj (mapTuple g u) (mapTuple g v) := by
  rw[deBruijnAdj_iff_drop_eq_take hm] at huv ⊢
  refine List.ext_getElem? fun i ↦ ?_
  have hq := congrArg (fun l ↦ l[i]?) huv
  by_cases hi : i < m - 1
  · simp only [List.getElem?_drop, List.getElem?_take, hi, ↓reduceIte,
      List.getElem?_eq_getElem (show 1 + i < u.val.length by rw[u.length_val]; omega),
      List.getElem?_eq_getElem (show i < v.val.length by rw[v.length_val]; omega),
      List.getElem?_eq_getElem (show 1 + i < (mapTuple g u).val.length by
        rw[(mapTuple g u).length_val]; omega),
      List.getElem?_eq_getElem (show i < (mapTuple g v).val.length by
        rw[(mapTuple g v).length_val]; omega),
      Option.some.injEq, val_getElem_eq_coord, coord_mapTuple] at hq ⊢
    exact congrArg g hq
  · simp[hi]

lemma edgeTuple_mapTuple {k₁ k₂ n : ℕ} (hn : 2 ≤ n) (g : ZMod k₁ → ZMod k₂)
    (u v : KTuple k₁ (n - 1)) :
    edgeTuple hn (mapTuple g u) (mapTuple g v) = mapTuple g (edgeTuple hn u v) := by
  ext i
  by_cases hi : i.1 < n - 1
  · simp[edgeTuple_def, hi]
  · simp[edgeTuple_def, hi]

lemma tupleSrc_mapTuple {k₁ k₂ n : ℕ} (hn : 2 ≤ n) (g : ZMod k₁ → ZMod k₂) (a : KTuple k₁ n) :
    tupleSrc hn (mapTuple g a) = mapTuple g (tupleSrc hn a) := by
  ext i; simp[coord_tupleSrc]

lemma tupleDst_mapTuple {k₁ k₂ n : ℕ} (hn : 2 ≤ n) (g : ZMod k₁ → ZMod k₂) (a : KTuple k₁ n) :
    tupleDst hn (mapTuple g a) = mapTuple g (tupleDst hn a) := by
  ext i; simp[coord_tupleDst]

/-- Symbolwise additive complement `x ↦ -x` on $k$-ary $m$-tuples. -/
abbrev negTuple {k m : ℕ} (a : KTuple k m) : KTuple k m :=
  mapTuple Neg.neg a

lemma coord_negTuple {k m : ℕ} (a : KTuple k m) (i : Fin m) :
    coord (negTuple a) i = -(coord a i) :=
  coord_mapTuple Neg.neg a i

lemma negTuple_negTuple {k m : ℕ} (a : KTuple k m) : negTuple (negTuple a) = a := by
  ext i; simp

lemma tupleSrc_negTuple {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) :
    tupleSrc hn (negTuple a) = negTuple (tupleSrc hn a) :=
  tupleSrc_mapTuple hn Neg.neg a

lemma tupleDst_negTuple {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) :
    tupleDst hn (negTuple a) = negTuple (tupleDst hn a) :=
  tupleDst_mapTuple hn Neg.neg a

lemma twoPseudoSymbolWeight_neg {k : ℕ} (hk : 3 ≤ k) (x : ZMod k) :
    twoPseudoSymbolWeight k (-x) + twoPseudoSymbolWeight k x = 2 * k := by
  have : NeZero k := ⟨by omega⟩
  by_cases hx : x = 0
  · subst hx; simp[twoPseudoSymbolWeight_def]; ring
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    have : NeZero x := ⟨hx⟩
    have hval : (-x).val = k - x.val := ZMod.val_neg_of_ne_zero x
    have hlt := ZMod.val_lt x
    simp only[twoPseudoSymbolWeight_def, hx, hnx, ↓reduceIte, hval]
    omega

lemma twoPseudoWeight_negTuple {k n : ℕ} (hk : 3 ≤ k) (a : KTuple k n) :
    twoPseudoWeight (negTuple a) + twoPseudoWeight a = 2 * k * n := by
  rw[twoPseudoWeight_def, twoPseudoWeight_def, ← Finset.sum_add_distrib]
  have hcongr :
      ∑ i : Fin n,
        (twoPseudoSymbolWeight k (coord (negTuple a) i) + twoPseudoSymbolWeight k (coord a i)) =
        ∑ _i : Fin n, 2 * k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw[coord_negTuple]
    exact twoPseudoSymbolWeight_neg hk (coord a i)
  rw[hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma pseudoWeight_negTuple {k n : ℕ} (hk : 3 ≤ k) (a : KTuple k n) :
    pseudoWeight (negTuple a) + pseudoWeight a = (k : ℚ) * (n : ℚ) := by
  have h1 := two_mul_pseudoWeight (negTuple a)
  have h2 := two_mul_pseudoWeight a
  have hnat := twoPseudoWeight_negTuple hk a
  have hq : ((twoPseudoWeight (negTuple a) + twoPseudoWeight a : ℕ) : ℚ) =
      ((2 * k * n : ℕ) : ℚ) := congrArg Nat.cast hnat
  push_cast at hq
  linarith

lemma pseudoWeightSubgraph_neg_isEulerian {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n)
    (r s : ℚ)
    (hEul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r s)) :
    IsEulerianSubgraph
      (pseudoWeightSubgraph (k := k) hn ((k : ℚ) * (n : ℚ) - s) ((k : ℚ) * (n : ℚ) - r)) := by
  rw [isEulerianSubgraph_iff]
  classical
  let P := pseudoWeightSubgraph (k := k) hn r s
  let P' := pseudoWeightSubgraph (k := k) hn ((k : ℚ) * (n : ℚ) - s) ((k : ℚ) * (n : ℚ) - r)
  obtain ⟨⟨v₀, hv₀⟩, _, hsc⟩ := hEul
  have hmap_adj : ∀ {u v : KTuple k (n - 1)}, P.Adj u v → P'.Adj (negTuple u) (negTuple v) := by
    intro u v huv
    rw[pseudoWeightSubgraph_adj] at huv ⊢
    have hde : DeBruijnAdj (negTuple u) (negTuple v) :=
      deBruijnAdj_mapTuple (by omega) Neg.neg huv.1
    have hneg := pseudoWeight_negTuple hk (edgeTuple hn u v)
    rw[edgeTuple_mapTuple hn Neg.neg u v]
    refine ⟨hde, by linarith [huv.2.2], by linarith [huv.2.1]⟩
  have hne' : Nonempty P'.verts := by
    obtain ⟨w, hvw | hvw⟩ := hv₀
    · exact ⟨⟨negTuple v₀, P'.head_vert (hmap_adj hvw)⟩⟩
    · exact ⟨⟨negTuple v₀, P'.tail_vert (hmap_adj hvw)⟩⟩
  refine ⟨hne', lemma_P_balanced (k := k) hn _ _, ?_⟩
  apply isStronglyConnected_weightSubgraph_of_edgeReachable hn pseudoWeight
    (pseudoWeightQ_cyclicShift (by omega)) _ _
  intro a b ha_lo ha_hi hb_lo hb_hi
  have hna := pseudoWeight_negTuple hk a
  have hnb := pseudoWeight_negTuple hk b
  have hadj_na : P.Adj (tupleSrc hn (negTuple a)) (tupleDst hn (negTuple a)) :=
    (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r s _).mpr ⟨by linarith, by linarith⟩
  have hadj_nb : P.Adj (tupleSrc hn (negTuple b)) (tupleDst hn (negTuple b)) :=
    (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r s _).mpr ⟨by linarith, by linarith⟩
  have hreach := hsc
    ⟨tupleDst hn (negTuple a), P.tail_vert hadj_na⟩
    ⟨tupleSrc hn (negTuple b), P.head_vert hadj_nb⟩
  have hlift : ∀ {u v : KTuple k (n - 1)} (hu : u ∈ P.verts) (hv : v ∈ P.verts),
      Relation.ReflTransGen P.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
      Relation.ReflTransGen P'.Adj (negTuple u) (negTuple v) := by
    intro u v hu hv hrt
    generalize hx : (⟨u, hu⟩ : P.verts) = x at hrt
    generalize hy : (⟨v, hv⟩ : P.verts) = y at hrt
    induction hrt generalizing v with
    | refl =>
      have huv := congrArg Subtype.val (hx.trans hy.symm)
      dsimp at huv
      rw[huv]
    | @tail w z _ hwz ih =>
      have hvz := congrArg Subtype.val hy
      dsimp at hvz
      subst hvz
      exact (ih w.2 rfl).tail (hmap_adj hwz)
  have hrt' := hlift (P.tail_vert hadj_na) (P.head_vert hadj_nb) hreach
  rw[tupleDst_negTuple, tupleSrc_negTuple, negTuple_negTuple, negTuple_negTuple] at hrt'
  exact .inr hrt'

lemma isEulerian_pseudoWeight_case_ii_high {k n : ℕ} [NeZero k] (hk : 4 ≤ k) (hn : 2 ≤ n) :
    IsEulerianSubgraph
      (pseudoWeightSubgraph (k := k) hn
        (((k - 1 : ℕ) : ℚ) * (n : ℚ) - 1) (((k - 1 : ℕ) : ℚ) * (n : ℚ) - 1)) := by
  have heq : (k : ℚ) * (n : ℚ) - ((n : ℚ) + 1) = ((k - 1 : ℕ) : ℚ) * (n : ℚ) - 1 := by
    rw[Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw[← heq]
  exact pseudoWeightSubgraph_neg_isEulerian (by omega) hn ((n : ℚ) + 1) ((n : ℚ) + 1)
    (isEulerian_pseudoWeight_case_ii_low hk hn)

lemma isEulerian_pseudoWeight_case_iii_low {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hodd : Odd k)
    (hn : 2 ≤ n) :
    let r : ℚ := (n : ℚ) - 1 + (k : ℚ) / 2
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r r) := by
  intro r
  have : Fact (1 < k) := ⟨by omega⟩
  let c : KTuple k n := tupleOfFn fun i : Fin n ↦ if i.1 = 0 then (0 : ZMod k) else 1
  have hc : pseudoWeight c = r := by
    have h2 : twoPseudoWeight c = 2 * (n - 1) + k := by
      rw[twoPseudoWeight_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
      have h0 : twoPseudoSymbolWeight k (coord c ⟨0, by omega⟩) = k := by
        simp[c, twoPseudoSymbolWeight_def]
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
        rw[hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
      omega
    have hq := two_mul_pseudoWeight c
    rw[h2] at hq
    dsimp [r]
    have hcast : ((2 * (n - 1) + k : ℕ) : ℚ) = 2 * ((n : ℚ) - 1) + (k : ℚ) := by
      rw[Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
    linarith
  refine isEulerian_of_all_reach_center hn r c hc fun a ha ↦ ?_
  have h2a : twoPseudoWeight a = 2 * (n - 1) + k := by
    have hq := two_mul_pseudoWeight a
    rw[ha] at hq
    dsimp [r] at hq
    have hcast : ((2 * (n - 1) + k : ℕ) : ℚ) = 2 * ((n : ℚ) - 1) + (k : ℚ) := by
      rw[Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
    ring_nf at hq hcast
    rw[← hcast] at hq
    have h2a' : twoPseudoWeight a = (n - 1) * 2 + k := by exact_mod_cast hq.symm
    omega
  have hex0 : ∃ p : Fin n, coord a p = 0 := by
    by_contra hno0
    push Not at hno0
    have heven : Even (twoPseudoWeight a) := by
      rw[twoPseudoWeight_def]
      refine Finset.even_sum _ fun i _ ↦ ?_
      simp[twoPseudoSymbolWeight_def, hno0 i]
    rcases hodd with ⟨m, rfl⟩
    rcases heven with ⟨s, hs⟩
    omega
  obtain ⟨p, hp0⟩ := hex0
  have hrest1 : ∀ i : Fin n, i ≠ p → coord a i = 1 := by
    intro i hip
    by_contra hi1
    have hge3 : 3 ≤ twoPseudoSymbolWeight k (coord a i) := by
      rw[twoPseudoSymbolWeight_def]
      split_ifs with h0
      · omega
      · have hv0 : (coord a i).val ≠ 0 := fun hv ↦ h0 ((ZMod.val_eq_zero _).mp hv)
        have hv1 : (coord a i).val ≠ 1 := by
          intro hv
          apply hi1
          apply ZMod.val_injective k
          rw[hv, ZMod.val_one]
        omega
    have hsum : 2 * (n - 1) + k + 1 ≤ twoPseudoWeight a := by
      rw[twoPseudoWeight_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase (Finset.univ.erase p) _
          (Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩)]
      have her :
          2 * (n - 2) ≤
            ∑ j ∈ (Finset.univ.erase p).erase i, twoPseudoSymbolWeight k (coord a j) := by
        calc 2 * (n - 2) = ∑ _j ∈ (Finset.univ.erase p).erase i, 2 := by
              rw[Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩),
                Finset.card_erase_of_mem (Finset.mem_univ p),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              omega
          _ ≤ ∑ j ∈ (Finset.univ.erase p).erase i, twoPseudoSymbolWeight k (coord a j) :=
              Finset.sum_le_sum fun j _ ↦ twoPseudoSymbolWeight_ge_two hk _
      have hp_w : twoPseudoSymbolWeight k (coord a p) = k := by simp[hp0, twoPseudoSymbolWeight_def]
      omega
    omega
  have hsh := isCyclicShift_of_unique_pos hn 1 0 a p hp0 hrest1
  exact ⟨hsh.symm.edgeReachable hn r r (le_of_eq ha.symm) (le_of_eq ha),
    hsh.edgeReachable hn r r (le_of_eq hc.symm) (le_of_eq hc)⟩

lemma isEulerian_pseudoWeight_case_iii_high {k n : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hodd : Odd k) (hn : 2 ≤ n) :
    let r : ℚ := ((k - 1 : ℕ) : ℚ) * ((n : ℚ) - 1) + (k : ℚ) / 2
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r r) := by
  intro r
  have heq : (k : ℚ) * (n : ℚ) - ((n : ℚ) - 1 + (k : ℚ) / 2) = r := by
    dsimp [r]
    rw[Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  rw[← heq]
  exact pseudoWeightSubgraph_neg_isEulerian hk hn _ _
    (isEulerian_pseudoWeight_case_iii_low hk hodd hn)

lemma isEulerian_pseudoWeight_case_iv {k : ℕ} [NeZero k] (hk : 3 ≤ k) (hodd : Odd k)
    (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k - 1) :
    let r : ℚ := (m : ℚ) + (k : ℚ) / 2
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) (by omega : 2 ≤ 2) r r) := by
  intro r
  let hn : 2 ≤ (2 : ℕ) := le_rfl
  have hm_nz : (m : ZMod k) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw[ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
  have hm_val : ((m : ZMod k)).val = m := ZMod.val_natCast_of_lt (by omega)
  let c : KTuple k 2 := tupleOfFn fun i : Fin 2 ↦ if i.1 = 0 then (0 : ZMod k) else (m : ZMod k)
  have hc : pseudoWeight c = r := by
    have h2 : twoPseudoWeight c = 2 * m + k := by
      rw[twoPseudoWeight_def, Fin.sum_univ_two]
      simp[c, twoPseudoSymbolWeight_def, hm_nz, hm_val]
      ring
    have hq := two_mul_pseudoWeight c
    rw[h2] at hq
    dsimp [r]
    push_cast at hq ⊢
    linarith
  refine isEulerian_of_all_reach_center hn r c hc fun a ha ↦ ?_
  have h2a : twoPseudoWeight a = 2 * m + k := by
    have hq := two_mul_pseudoWeight a
    rw[ha] at hq
    dsimp [r] at hq
    have hcast : ((2 * m + k : ℕ) : ℚ) = 2 * ((m : ℚ) + (k : ℚ) / 2) := by
      push_cast; ring
    rw[← hcast] at hq
    exact_mod_cast hq.symm
  rw[twoPseudoWeight_def, Fin.sum_univ_two] at h2a
  have hsh : IsCyclicShiftOf c a := by
    by_cases ha0 : coord a 0 = 0
    · have ha1_nz : coord a 1 ≠ 0 := by
        intro ha1
        rw [twoPseudoSymbolWeight_def, twoPseudoSymbolWeight_def] at h2a
        split_ifs at h2a
        rcases hodd with ⟨s, rfl⟩
        omega
      have ha1_val : (coord a 1).val = m := by
        rw [twoPseudoSymbolWeight_def, twoPseudoSymbolWeight_def] at h2a
        split_ifs at h2a
        omega
      have ha1_eq : coord a 1 = (m : ZMod k) :=
        ZMod.val_injective k (by rw [ha1_val, hm_val])
      have heq : a = c := by
        ext i
        fin_cases i
        · simp [c, ha0]
        · simp [c, ha1_eq]
      rw [heq]
      exact .refl c
    · have ha1 : coord a 1 = 0 := by
        by_contra ha1_nz
        have heven : Even (twoPseudoSymbolWeight k (coord a 0) +
            twoPseudoSymbolWeight k (coord a 1)) := by
          simp only [twoPseudoSymbolWeight_def, ha0, ha1_nz, ↓reduceIte]
          exact (even_two_mul _).add (even_two_mul _)
        rcases hodd with ⟨s, rfl⟩
        rcases heven with ⟨t, ht⟩
        omega
      have ha0_val : (coord a 0).val = m := by
        rw [twoPseudoSymbolWeight_def, twoPseudoSymbolWeight_def] at h2a
        split_ifs at h2a
        omega
      have ha0_eq : coord a 0 = (m : ZMod k) :=
        ZMod.val_injective k (by rw[ha0_val, hm_val])
      have heq : a = cyclicShift c := by
        ext i
        fin_cases i
        · simp[c, cyclicShift, ha0_eq]
        · simp[c, cyclicShift, ha1]
      exact (isCyclicShiftOf_iff_exists_iterate (by omega) _ _).mpr ⟨1, heq⟩
  exact ⟨hsh.symm.edgeReachable hn r r (le_of_eq ha.symm) (le_of_eq ha),
    hsh.edgeReachable hn r r (le_of_eq hc.symm) (le_of_eq hc)⟩

end PseudoWeightPositiveDuality

end Papers.arxiv_2607_22350
