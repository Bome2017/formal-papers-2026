module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.PolyTimeEDSubProofs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mathematical Correctness of Integer Scale Voting, Packing Net, and GVY Ball Carving

This module bridges the exact-integer scale-voting, greedy packing-net, and deterministic GVY
ball-carving subroutines from `PolyTimeEDDefs.lean` to `ScaleVoting.lean` and `Clustering.lean`:

- Exact scale voting: `edRadiusScale_eq`, `edMassScale_eq`, `edScaleClass_eq`,
  `edWinningScale_spec`.
- Greedy packing net: `edPackingNet_spec` (pairwise disjoint `Δ`-balls and `2 Δ`-covering).
- Deterministic GVY ball carving: `edCarveOneBall_spec` and `edCarveAll_spec` (yielding exact
  covering, diameter, disjointness, and `4 log₂(2 |N|) ℓ.totalLength / R` cut bound).
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

/-! ### Exact Integer Scale Voting Correspondences -/

section ScaleVotingProofs

private lemma headD_filter_range_succ {L : ℕ} (P : ℕ → Bool) {m : ℕ}
    (hm1 : 1 ≤ m) (hmL : m ≤ L) (hPm : P m = true)
    (hmin : ∀ t, 1 ≤ t → t < m → P t = false) :
    (((List.range L).map fun t => t + 1).filter P).headD 0 = m := by
  have hsplit : (List.range L).map (fun t => t + 1) =
      ((List.range (m - 1)).map fun t => t + 1) ++
        m :: ((List.range (L - m)).map fun t => m + 1 + t) := by
    have hr1 : List.range L = List.range (m - 1) ++
        ((List.range (L - (m - 1))).map ((m - 1) + ·)) := by
      rw [← List.range_add]; congr 1; omega
    rw [hr1, List.map_append]
    congr 1
    have hr2 : L - (m - 1) = (L - m) + 1 := by omega
    rw [hr2, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by omega) ?_
    apply List.map_congr_left
    intro t _; simp only [Function.comp_apply]; omega
  have hleft : (((List.range (m - 1)).map fun t => t + 1).filter P) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    simp [hmin (t + 1) (by omega) (by omega)]
  rw [hsplit, List.filter_append, hleft, List.nil_append, List.filter_cons]
  simp only [hPm, ↓reduceIte, List.headD_cons]

theorem edRadiusScale_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L A : List ℕ} (hA : A.length = k) (hL_sum : 0 < L.sum)
    {p' q : ℕ} (hp' : 0 < p') (hq : 0 < q)
    {x : Fin k} (hx : x ∈ weightSupport (natWeight (listWeight k A)))
    (hnoHeavy : nodeWeightSum (natWeight (listWeight k A))
      (ball (indexedGraph k edges) (normEdgeLen k edges L) x
        (radiusThresh ((p' : ℝ) / (q : ℝ)) (totalWeight (natWeight (listWeight k A))) 0)) <
      totalWeight (natWeight (listWeight k A)) / 2) :
    edRadiusScale k (allPairsDist k edges L) A p' q L.sum x.1 =
      radiusScale (indexedGraph k edges) (normEdgeLen k edges L) (listWeight k A)
        ((p' : ℝ) / (q : ℝ)) (edGammaNat A.sum : ℝ) x := by
  let G := indexedGraph k edges
  let ℓ := normEdgeLen k edges L
  let An := listWeight k A
  let φ' : ℝ := (p' : ℝ) / (q : ℝ)
  let W := A.sum
  let γ := edGammaNat W
  let Lhat := edLNat W
  have hAtot_eq : totalWeight (natWeight An) = (W : ℝ) := totalWeight_listWeight hA
  have hWpos : 0 < W := by
    have h1 := ball_mass_ge_one_of_mem_supp (G := G) (ℓ := ℓ) hx
      (radiusThresh φ' (totalWeight (natWeight An)) 0)
    have hW_gt : (0 : ℝ) < (W : ℝ) := by linarith
    exact_mod_cast hW_gt
  have hWR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  have hγ_gt1 : (1 : ℝ) < (γ : ℝ) := by
    have := edGammaNat_ge_four W; exact_mod_cast (show 1 < γ by omega)
  have hγL : Real.logb 2 (totalWeight (natWeight An)) < (γ : ℝ) ^ Lhat := by
    rw [hAtot_eq]; exact edGammaNat_pow_edLNat_gt_logb hWpos
  have hprop := prop_bound_radius G ℓ An hγ_gt1 hγL hx hnoHeavy
  dsimp only at hprop
  set i0 := radiusScale G ℓ An φ' (γ : ℝ) x
  have hpred_iff : ∀ i : ℕ, 1 ≤ i →
      ((decide (W * (edBallMassAt k (allPairsDist k edges L) A p' q L.sum x.1 (i - 1)) ^ γ ≤
        edBallMassAt k (allPairsDist k edges L) A p' q L.sum x.1 i * W ^ γ) = true) ↔
       Real.logb 2 (totalWeight (natWeight An) /
          nodeWeightSum (natWeight An)
            (ball G ℓ x (radiusThresh φ' (totalWeight (natWeight An)) i))) ≤
        (γ : ℝ) * Real.logb 2 (totalWeight (natWeight An) /
          nodeWeightSum (natWeight An)
            (ball G ℓ x (radiusThresh φ' (totalWeight (natWeight An)) (i - 1))))) := by
    intro i _
    rw [decide_eq_true_eq]
    have hm1 := edBallMassAt_eq hv hA hWpos hL_sum hp' hq x i
    have hm0 := edBallMassAt_eq hv hA hWpos hL_sum hp' hq x (i - 1)
    set m1 := edBallMassAt k (allPairsDist k edges L) A p' q L.sum x.1 i
    set m0 := edBallMassAt k (allPairsDist k edges L) A p' q L.sum x.1 (i - 1)
    have hm1_pos : (0 : ℝ) < (m1 : ℝ) := by
      rw [hm1]; exact lt_of_lt_of_le zero_lt_one (ball_mass_ge_one_of_mem_supp hx _)
    have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by
      rw [hm0]; exact lt_of_lt_of_le zero_lt_one (ball_mass_ge_one_of_mem_supp hx _)
    rw [← hm1, ← hm0, hAtot_eq, ← Real.logb_pow,
      Real.logb_le_logb (by norm_num) (div_pos hWR hm1_pos) (pow_pos (div_pos hWR hm0_pos) γ),
      div_pow, div_le_div_iff₀ hm1_pos (pow_pos hm0_pos γ), mul_comm ((W : ℝ) ^ γ) (m1 : ℝ)]
    exact_mod_cast Iff.rfl
  have hmin : ∀ t, 1 ≤ t → t < i0 →
      decide (W * (edBallMassAt k (allPairsDist k edges L) A p' q L.sum x.1 (t - 1)) ^ γ ≤
        edBallMassAt k (allPairsDist k edges L) A p' q L.sum x.1 t * W ^ γ) = false := by
    intro t ht1 hti0
    rw [Bool.eq_false_iff]
    intro htrue
    have hlog := (hpred_iff t ht1).mp htrue
    have hle : i0 ≤ t := radiusScale_le_of_pred ht1 hlog
    omega
  rw [edRadiusScale_eq_headD]
  exact headD_filter_range_succ _ hprop.1 hprop.2.1 ((hpred_iff i0 hprop.1).mpr hprop.2.2) hmin

theorem edMassScale_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L A : List ℕ} (hA : A.length = k) (hL_sum : 0 < L.sum)
    {p' q : ℕ} (hp' : 0 < p') (hq : 0 < q)
    {x : Fin k} (hx : x ∈ weightSupport (natWeight (listWeight k A)))
    (hnoHeavy : nodeWeightSum (natWeight (listWeight k A))
      (ball (indexedGraph k edges) (normEdgeLen k edges L) x
        (radiusThresh ((p' : ℝ) / (q : ℝ)) (totalWeight (natWeight (listWeight k A))) 0)) <
      totalWeight (natWeight (listWeight k A)) / 2) :
    edMassScale k (allPairsDist k edges L) A p' q L.sum x.1 =
      massScale (indexedGraph k edges) (normEdgeLen k edges L) (listWeight k A)
        ((p' : ℝ) / (q : ℝ)) (edGammaNat A.sum : ℝ) x := by
  let G := indexedGraph k edges
  let ℓ := normEdgeLen k edges L
  let An := listWeight k A
  let φ' : ℝ := (p' : ℝ) / (q : ℝ)
  let W := A.sum
  let γ := edGammaNat W
  let Lhat := edLNat W
  have hφ' : 0 < φ' := by positivity
  have hAtot_eq : totalWeight (natWeight An) = (W : ℝ) := totalWeight_listWeight hA
  have hWpos : 0 < W := by
    have h1 := ball_mass_ge_one_of_mem_supp (G := G) (ℓ := ℓ) hx
      (radiusThresh φ' (totalWeight (natWeight An)) 0)
    have hW_gt : (0 : ℝ) < (W : ℝ) := by linarith
    exact_mod_cast hW_gt
  have hLhat1 : 1 ≤ Lhat := by have := edLNat_ge_three W; omega
  have hγL : Real.logb 2 (totalWeight (natWeight An)) < (γ : ℝ) ^ Lhat := by
    rw [hAtot_eq]; exact edGammaNat_pow_edLNat_gt_logb hWpos
  have hrad := edRadiusScale_eq hv hA hL_sum hp' hq hx hnoHeavy
  have hprop := prop_bound_size G ℓ An hφ' hLhat1 hγL hx hnoHeavy
  dsimp only at hprop
  set j0 := massScale G ℓ An φ' (γ : ℝ) x
  set i0 := radiusScale G ℓ An φ' (γ : ℝ) x
  have hmi_eq : (edBallMassAt k (allPairsDist k edges L) A p' q L.sum x.1 i0 : ℝ) =
      nodeWeightSum (natWeight An) (ball G ℓ x (radiusThresh φ' (totalWeight (natWeight An)) i0)) :=
    edBallMassAt_eq hv hA hWpos hL_sum hp' hq x i0
  set m_i := edBallMassAt k (allPairsDist k edges L) A p' q L.sum x.1 i0
  have hm_ge1 : 1 ≤ m_i := by
    have h1 := ball_mass_ge_one_of_mem_supp (G := G) (ℓ := ℓ) hx
      (radiusThresh φ' (totalWeight (natWeight An)) i0)
    rw [← hmi_eq] at h1
    exact_mod_cast h1
  have hW_lt_2k1 : W < 2 ^ edK1 W := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) W
    have h2 : 2 ^ (Nat.log 2 W + 1) ≤ 2 ^ edK1 W :=
      Nat.pow_le_pow_right (by decide) (by rw [edK1_eq_log_add_two]; omega)
    omega
  have hpred_iff : ∀ j : ℕ,
      (decide (edK1 W ≤ clampPow (edK1 W) γ j) ||
        decide (W < m_i * 2 ^ clampPow (edK1 W) γ j) = true) ↔
      massThresh (totalWeight (natWeight An)) (γ : ℝ) (j : ℤ) <
        nodeWeightSum (natWeight An)
          (ball G ℓ x (radiusThresh φ' (totalWeight (natWeight An)) i0)) := by
    intro j
    rw [clampPow_eq_min (by have := edK1_ge_two W; omega)]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [massThresh_eq, ← hmi_eq, hAtot_eq]
    have hpow_cast : (2 : ℝ) ^ (((γ : ℝ) ^ (j : ℤ))) = (((2 ^ (γ ^ j) : ℕ) : ℝ)) := by
      rw [zpow_natCast]; norm_cast
    rw [hpow_cast, div_lt_iff₀ (by positivity)]
    have hreal_iff : (W : ℝ) < (m_i : ℝ) * ((2 ^ (γ ^ j) : ℕ) : ℝ) ↔ W < m_i * 2 ^ (γ ^ j) := by
      exact_mod_cast Iff.rfl
    rw [hreal_iff]
    by_cases hle : edK1 W ≤ γ ^ j
    · rw [Nat.min_eq_left hle]
      constructor
      · intro _
        have h2pow : 2 ^ edK1 W ≤ 2 ^ (γ ^ j) := Nat.pow_le_pow_right (by decide) hle
        have hm1 : 2 ^ (γ ^ j) ≤ m_i * 2 ^ (γ ^ j) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · intro _; exact Or.inl le_rfl
    · have hlt : γ ^ j < edK1 W := by omega
      rw [Nat.min_eq_right hlt.le]
      constructor
      · rintro (h | h)
        · omega
        · exact h
      · intro h; exact Or.inr h
  have hmin : ∀ t, 1 ≤ t → t < j0 →
      (decide (edK1 W ≤ clampPow (edK1 W) γ t) ||
        decide (W < m_i * 2 ^ clampPow (edK1 W) γ t)) = false := by
    intro t ht1 htj0
    rw [Bool.eq_false_iff]
    intro htrue
    have hlt := (hpred_iff t).mp htrue
    have hle : j0 ≤ t := massScale_le_of_pred ht1 hlt
    omega
  rw [edMassScale_eq_headD]
  dsimp only
  rw [hrad]
  exact headD_filter_range_succ _ hprop.1 hprop.2.1 ((hpred_iff j0).mpr hprop.2.2.1) hmin

theorem edScaleClass_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L A : List ℕ} (hA : A.length = k) (hL_sum : 0 < L.sum)
    {p' q : ℕ} (hp' : 0 < p') (hq : 0 < q)
    (hnoHeavy : ∀ x ∈ weightSupport (natWeight (listWeight k A)),
      nodeWeightSum (natWeight (listWeight k A))
        (ball (indexedGraph k edges) (normEdgeLen k edges L) x
          (radiusThresh ((p' : ℝ) / (q : ℝ)) (totalWeight (natWeight (listWeight k A))) 0)) <
        totalWeight (natWeight (listWeight k A)) / 2) (i j : ℕ) :
    listToFinsetFin k (edScaleClass k (allPairsDist k edges L) A p' q L.sum i j) =
      scaleClass (indexedGraph k edges) (normEdgeLen k edges L) (listWeight k A)
        ((p' : ℝ) / (q : ℝ)) (edGammaNat A.sum : ℝ) i j := by
  ext x
  rw [mem_listToFinsetFin_iff, mem_scaleClass_iff, mem_edScaleClass_iff]
  simp only [x.2, true_and, mem_weightSupport_iff, natWeight_apply]
  constructor
  · rintro ⟨hpos, hrad, hmas⟩
    have hposR : (0 : ℝ) < (A.getD x.1 0 : ℝ) := by exact_mod_cast hpos
    have hx : x ∈ weightSupport (natWeight (listWeight k A)) := by
      rw [mem_weightSupport_iff, natWeight_apply]; exact hposR
    rw [edRadiusScale_eq hv hA hL_sum hp' hq hx (hnoHeavy x hx)] at hrad
    rw [edMassScale_eq hv hA hL_sum hp' hq hx (hnoHeavy x hx)] at hmas
    exact ⟨hposR, hrad, hmas⟩
  · rintro ⟨hposR, hrad, hmas⟩
    have hpos : 0 < A.getD x.1 0 := by exact_mod_cast hposR
    have hx : x ∈ weightSupport (natWeight (listWeight k A)) := by
      rw [mem_weightSupport_iff, natWeight_apply]; exact hposR
    rw [edRadiusScale_eq hv hA hL_sum hp' hq hx (hnoHeavy x hx),
      edMassScale_eq hv hA hL_sum hp' hq hx (hnoHeavy x hx)]
    exact ⟨hpos, hrad, hmas⟩

theorem edWinningScale_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L A : List ℕ} (hA : A.length = k) (hAsum : 0 < A.sum) (hL_sum : 0 < L.sum)
    {p' q : ℕ} (hp' : 0 < p') (hq : 0 < q)
    (hnoHeavy : ∀ x ∈ weightSupport (natWeight (listWeight k A)),
      nodeWeightSum (natWeight (listWeight k A))
        (ball (indexedGraph k edges) (normEdgeLen k edges L) x
          (radiusThresh ((p' : ℝ) / (q : ℝ)) (totalWeight (natWeight (listWeight k A))) 0)) <
        totalWeight (natWeight (listWeight k A)) / 2) :
    let ij := edWinningScale k (allPairsDist k edges L) A p' q L.sum
    1 ≤ ij.1 ∧ ij.1 ≤ edLNat A.sum ∧
    1 ≤ ij.2 ∧ ij.2 ≤ edLNat A.sum ∧
    totalWeight (natWeight (listWeight k A)) / (edLNat A.sum : ℝ) ^ 2 ≤
      nodeWeightSum (natWeight (listWeight k A))
        (scaleClass (indexedGraph k edges) (normEdgeLen k edges L) (listWeight k A)
          ((p' : ℝ) / (q : ℝ)) (edGammaNat A.sum : ℝ) ij.1 ij.2) := by
  let G := indexedGraph k edges
  let ℓ := normEdgeLen k edges L
  let An := listWeight k A
  let φ' : ℝ := (p' : ℝ) / (q : ℝ)
  let γ := edGammaNat A.sum
  let Lhat := edLNat A.sum
  have hφ' : 0 < φ' := by positivity
  have hγ1 : (1 : ℝ) < (γ : ℝ) := by
    have := edGammaNat_ge_four A.sum; exact_mod_cast (show 1 < γ by omega)
  have hL1 : 1 ≤ Lhat := by have := edLNat_ge_three A.sum; omega
  have hγL : Real.logb 2 (totalWeight (natWeight An)) < (γ : ℝ) ^ Lhat := by
    rw [totalWeight_listWeight hA]; exact edGammaNat_pow_edLNat_gt_logb hAsum
  obtain ⟨i0, hi0, j0, hj0, hwin0⟩ := exists_winning_scale_class G ℓ An hφ' hγ1 hL1 hγL hnoHeavy
  rw [Finset.mem_Icc] at hi0 hj0
  set score : ℕ × ℕ → ℕ := fun p =>
    edSubsetMass A (edScaleClass k (allPairsDist k edges L) A p' q L.sum p.1 p.2)
  set pairs := ((List.range Lhat).map fun t => t + 1).flatMap fun i =>
    ((List.range Lhat).map fun t => t + 1).map fun j => (i, j)
  have hpairs_in : ∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 ≤ Lhat ∧ 1 ≤ p.2 ∧ p.2 ≤ Lhat := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨i, hi, h2⟩
    rcases List.mem_map.mp hi with ⟨ti, hti, rfl⟩
    rcases List.mem_map.mp h2 with ⟨j, hj, hEq⟩
    rcases List.mem_map.mp hj with ⟨tj, htj, rfl⟩
    rw [List.mem_range] at hti htj
    rw [← hEq]; omega
  have hmem0 : (i0, j0) ∈ pairs := by
    refine List.mem_flatMap.mpr ⟨i0,
      List.mem_map.mpr ⟨i0 - 1, List.mem_range.mpr (by omega), by omega⟩,
      List.mem_map.mpr ⟨j0,
        List.mem_map.mpr ⟨j0 - 1, List.mem_range.mpr (by omega), by omega⟩, rfl⟩⟩
  have hfold : ∀ (ls : List (ℕ × ℕ)) (init : ℕ × ℕ),
      (1 ≤ init.1 ∧ init.1 ≤ Lhat ∧ 1 ≤ init.2 ∧ init.2 ≤ Lhat) →
      (∀ p ∈ ls, 1 ≤ p.1 ∧ p.1 ≤ Lhat ∧ 1 ≤ p.2 ∧ p.2 ≤ Lhat) →
      let res := ls.foldl (fun best p => if decide (score best < score p) then p else best) init
      (1 ≤ res.1 ∧ res.1 ≤ Lhat ∧ 1 ≤ res.2 ∧ res.2 ≤ Lhat) ∧
      score init ≤ score res ∧
      ∀ p ∈ ls, score p ≤ score res := by
    intro ls
    induction ls with
    | nil => intro init hi _; exact ⟨hi, le_rfl, fun _ h => by simp at h⟩
    | cons a rest ih =>
      intro init hi hls
      dsimp only [List.foldl_cons]
      have ha := hls a (List.mem_cons_self ..)
      have hrest : ∀ p ∈ rest, 1 ≤ p.1 ∧ p.1 ≤ Lhat ∧ 1 ≤ p.2 ∧ p.2 ≤ Lhat :=
        fun p hp => hls p (List.mem_cons_of_mem _ hp)
      by_cases hlt : score init < score a
      · simp only [hlt, decide_true, ↓reduceIte]
        obtain ⟨hb, hge, hall⟩ := ih a ha hrest
        refine ⟨hb, le_trans hlt.le hge, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hr
        · exact hge
        · exact hall p hr
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hb, hge, hall⟩ := ih init hi hrest
        refine ⟨hb, hge, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hr
        · omega
        · exact hall p hr
  have hres := hfold pairs (1, 1) ⟨le_rfl, hL1, le_rfl, hL1⟩ hpairs_in
  dsimp only at hres
  obtain ⟨⟨h1, h2, h3, h4⟩, _, hmax⟩ := hres
  have hge0 : score (i0, j0) ≤ score (edWinningScale k (allPairsDist k edges L) A p' q L.sum) :=
    hmax (i0, j0) hmem0
  have hscore_eq : ∀ a b : ℕ, (score (a, b) : ℝ) =
      nodeWeightSum (natWeight An) (scaleClass G ℓ An φ' (γ : ℝ) a b) := by
    intro a b
    dsimp only [score]
    have hnd : (edScaleClass k (allPairsDist k edges L) A p' q L.sum a b).Nodup :=
      List.nodup_range.filter _
    have hlt : ∀ u ∈ edScaleClass k (allPairsDist k edges L) A p' q L.sum a b, u < k :=
      fun _ hu => List.mem_range.mp (List.mem_filter.mp hu).1
    rw [edSubsetMass_eq hnd hlt, edScaleClass_eq hv hA hL_sum hp' hq hnoHeavy a b]
  refine ⟨h1, h2, h3, h4, hwin0.trans ?_⟩
  rw [← hscore_eq, ← hscore_eq]
  exact_mod_cast hge0

end ScaleVotingProofs

/-! ### Greedy Packing Net and Deterministic GVY Ball Carving -/

section PackingAndCarvingProofs

theorem edPackingNet_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL_sum : 0 < L.sum) {num den : ℕ} (hden : 0 < den)
    {Vstar : List ℕ} (hV_lt : ∀ v ∈ Vstar, v < k) :
    let Nnet := edPackingNet (allPairsDist k edges L) num den Vstar
    let Δ : ℝ := (num : ℝ) / (2 * (den : ℝ) * (L.sum : ℝ))
    let G := indexedGraph k edges
    let ℓ := normEdgeLen k edges L
    Nnet.Nodup ∧
    (∀ v ∈ Nnet, v ∈ Vstar) ∧
    (∀ v ∈ Nnet, v < k) ∧
    (∀ u ∈ listToFinsetFin k Nnet, ∀ v ∈ listToFinsetFin k Nnet, u ≠ v →
      Disjoint (ball G ℓ u Δ) (ball G ℓ v Δ)) ∧
    (∀ w ∈ listToFinsetFin k Vstar, ∃ v ∈ listToFinsetFin k Nnet, w ∈ ball G ℓ v (2 * Δ)) := by
  let Dmat := allPairsDist k edges L
  let G := indexedGraph k edges
  let ℓ := normEdgeLen k edges L
  let Δ : ℝ := (num : ℝ) / (2 * (den : ℝ) * (L.sum : ℝ))
  have h2Δ : 2 * Δ = (num : ℝ) / ((den : ℝ) * (L.sum : ℝ)) := by dsimp only [Δ]; ring
  have hΔ_nn : 0 ≤ Δ := by positivity
  have hpersist : ∀ (ls' a : List ℕ) (y : ℕ), y ∈ a →
      y ∈ ls'.foldl
        (fun b z => if b.any fun u => edInBall Dmat num den u z then b else b ++ [z]) a := by
    intro ls'
    induction ls' with
    | nil => intro a y hy; exact hy
    | cons z zs ih' =>
      intro a y hy
      dsimp only [List.foldl_cons]
      split_ifs
      · exact ih' a y hy
      · exact ih' (a ++ [z]) y (List.mem_append_left _ hy)
  have hfold : ∀ (ls acc : List ℕ), (∀ v ∈ ls, v < k) → (∀ v ∈ acc, v < k) →
      acc.Nodup →
      (∀ u ∈ acc, ∀ v ∈ acc, u ≠ v → edInBall Dmat num den u v = false) →
      let res := ls.foldl (fun a x =>
        if a.any fun y => edInBall Dmat num den y x then a else a ++ [x]) acc
      res.Nodup ∧
      (∀ v ∈ res, v ∈ acc ∨ v ∈ ls) ∧
      (∀ v ∈ res, v < k) ∧
      (∀ u ∈ res, ∀ v ∈ res, u ≠ v → edInBall Dmat num den u v = false) ∧
      (∀ w ∈ ls, ∃ v ∈ res, edInBall Dmat num den v w = true) := by
    intro ls
    induction ls with
    | nil =>
      intro acc _ hacc_lt hnd hsep
      exact ⟨hnd, fun _ hv => Or.inl hv, hacc_lt, hsep, fun _ h => by simp at h⟩
    | cons x rest ih =>
      intro acc hls_lt hacc_lt hnd hsep
      dsimp only [List.foldl_cons]
      have hxk : x < k := hls_lt x (List.mem_cons_self ..)
      have hrest_lt : ∀ v ∈ rest, v < k := fun v hv => hls_lt v (List.mem_cons_of_mem _ hv)
      have hsym : ∀ a b : ℕ, a < k → b < k →
          edInBall Dmat num den a b = edInBall Dmat num den b a := by
        intro a b ha hb
        apply Bool.eq_iff_iff.mpr
        rw [edInBall_iff hv hL_sum hden ⟨a, ha⟩ ⟨b, hb⟩,
          edInBall_iff hv hL_sum hden ⟨b, hb⟩ ⟨a, ha⟩, weightedDist_comm]
      by_cases hany : acc.any (fun y => edInBall Dmat num den y x) = true
      · simp only [hany, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih acc hrest_lt hacc_lt hnd hsep
        refine ⟨h1, fun v hv => by
            rcases h2 v hv with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h),
          h3, h4, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with hwx | hwr
        · subst hwx
          rcases List.any_eq_true.mp hany with ⟨y, hy_acc, hyx⟩
          exact ⟨y, hpersist rest acc y hy_acc, hyx⟩
        · exact h5 w hwr
      · simp only [hany, Bool.false_eq_true, ↓reduceIte]
        have hnot_any : ∀ y ∈ acc, edInBall Dmat num den y x = false := by
          intro y hy
          rw [Bool.eq_false_iff]
          intro ht
          exact hany (List.any_eq_true.mpr ⟨y, hy, ht⟩)
        have hx_not_acc : x ∉ acc := by
          intro hx_mem
          have hself : edInBall Dmat num den x x = true := by
            rw [edInBall_iff hv hL_sum hden ⟨x, hxk⟩ ⟨x, hxk⟩, weightedDist_self]
            exact bot_le
          have := hnot_any x hx_mem
          rw [hself] at this; cases this
        have hnd' : (acc ++ [x]).Nodup :=
          List.nodup_append.mpr ⟨hnd, List.nodup_singleton x, fun y hy z hz => by
            rw [List.mem_singleton] at hz; subst hz; intro heq; subst heq; exact hx_not_acc hy⟩
        have hlt' : ∀ v ∈ acc ++ [x], v < k := by
          intro v hv
          rcases List.mem_append.mp hv with h | h
          · exact hacc_lt v h
          · rw [List.mem_singleton] at h; subst h; exact hxk
        have hsep' : ∀ u ∈ acc ++ [x], ∀ v ∈ acc ++ [x], u ≠ v →
            edInBall Dmat num den u v = false := by
          intro u hu v hv huv
          rcases List.mem_append.mp hu with hu1 | hu2 <;>
          rcases List.mem_append.mp hv with hv1 | hv2
          · exact hsep u hu1 v hv1 huv
          · rw [List.mem_singleton] at hv2; subst hv2; exact hnot_any u hu1
          · rw [List.mem_singleton] at hu2; subst hu2
            rw [hsym _ _ hxk (hacc_lt v hv1)]; exact hnot_any v hv1
          · rw [List.mem_singleton] at hu2 hv2; subst hu2; subst hv2; exact absurd rfl huv
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (acc ++ [x]) hrest_lt hlt' hnd' hsep'
        refine ⟨h1, fun v hv => by
            rcases h2 v hv with h | h
            · rcases List.mem_append.mp h with ha | hx'
              · exact Or.inl ha
              · rw [List.mem_singleton] at hx'; subst hx'; exact Or.inr (List.mem_cons_self ..)
            · exact Or.inr (List.mem_cons_of_mem _ h),
          h3, h4, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with hwx | hwr
        · subst hwx
          refine ⟨w, hpersist rest (acc ++ [w]) w (by simp), ?_⟩
          rw [edInBall_iff hv hL_sum hden ⟨w, hxk⟩ ⟨w, hxk⟩, weightedDist_self]
          exact bot_le
        · exact h5 w hwr
  obtain ⟨hnd, hsub, hlt, hsep, hcov⟩ := hfold Vstar [] hV_lt (fun _ h => by simp at h)
    List.nodup_nil (fun _ h => by simp at h)
  refine ⟨hnd, fun v hv => (hsub v hv).resolve_left (by simp), hlt, ?_, ?_⟩
  · intro u hu v hv' huv
    rw [mem_listToFinsetFin_iff] at hu hv'
    have hfalse := hsep u.1 hu v.1 hv' (fun h => huv (Fin.ext h))
    rw [Finset.disjoint_left]
    intro z hzu hzv
    rw [mem_ball_iff] at hzu hzv
    have htri : weightedDist G ℓ u v ≤ ENNReal.ofReal (2 * Δ) := by
      calc weightedDist G ℓ u v
          ≤ weightedDist G ℓ u z + weightedDist G ℓ z v := weightedDist_triangle G ℓ u z v
        _ = weightedDist G ℓ u z + weightedDist G ℓ v z := by rw [weightedDist_comm G ℓ z v]
        _ ≤ ENNReal.ofReal Δ + ENNReal.ofReal Δ := add_le_add hzu hzv
        _ = ENNReal.ofReal (2 * Δ) := by rw [← ENNReal.ofReal_add hΔ_nn hΔ_nn, two_mul]
    rw [h2Δ] at htri
    have htrue := (edInBall_iff hv hL_sum hden u v).mpr htri
    rw [hfalse] at htrue; cases htrue
  · intro w hw
    rw [mem_listToFinsetFin_iff] at hw
    obtain ⟨v, hvN, hvw⟩ := hcov w.1 hw
    refine ⟨⟨v, hlt v hvN⟩, mem_listToFinsetFin_iff.mpr hvN, ?_⟩
    rw [mem_ball_iff, h2Δ]
    exact (edInBall_iff hv hL_sum hden ⟨v, hlt v hvN⟩ w).mp hvw

theorem edCarveOneBall_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL_sum : 0 < L.sum) {R_num R_den nNet : ℕ}
    (hRn : 0 < R_num) (hRd : 0 < R_den) (hnNet : 0 < nNet) (U : List ℕ) (v : Fin k) :
    let G := indexedGraph k edges
    let ℓ := normEdgeLen k edges L
    let R : ℝ := (R_num : ℝ) / (R_den : ℝ)
    let σ : ℝ := 1 / (nNet : ℝ)
    let Ufin := listToFinsetFin k U
    let C := edCarveOneBall edges L (allPairsDist k edges L) R_num R_den L.sum nNet U v.1
    let Cfin := listToFinsetFin k C
    C.Sublist U ∧
    remBall G ℓ Ufin v R ⊆ Cfin ∧
    Cfin ⊆ remBall G ℓ Ufin v (2 * R) ∧
    (remCutSize G Ufin Cfin : ℝ) ≤
      (Real.log ((σ + ∑ e ∈ edgesIn G Ufin, ℓ.len e) / σ) / R) *
        (σ + touchWeight G ℓ Ufin Cfin) := by
  let G := indexedGraph k edges
  let ℓ := normEdgeLen k edges L
  let Dmat := allPairsDist k edges L
  let R : ℝ := (R_num : ℝ) / (R_den : ℝ)
  let σ : ℝ := 1 / (nNet : ℝ)
  let Ufin := listToFinsetFin k U
  have hR : 0 < R := by positivity
  have hσ : 0 < σ := by positivity
  have hSR : (0 : ℝ) < (L.sum : ℝ) := by exact_mod_cast hL_sum
  have hRdR : (0 : ℝ) < (R_den : ℝ) := by exact_mod_cast hRd
  have hnR : (0 : ℝ) < (nNet : ℝ) := by exact_mod_cast hnNet
  have hR_eq : ((R_num * L.sum : ℕ) : ℝ) / ((R_den : ℝ) * (L.sum : ℝ)) = R := by
    dsimp only [R]; rw [Nat.cast_mul]; field_simp [hSR.ne', hRdR.ne']
  set S0 := U.filter fun u => edInBall Dmat (R_num * L.sum) R_den v.1 u
  set Wc := U.filter fun w =>
    (((Dmat.getD v.1 []).getD w none).map fun dw =>
      decide (R_num * L.sum < R_den * dw) && decide (R_den * dw < 2 * R_num * L.sum)).getD false
  set cands := Wc.map fun w =>
    let dw := ((Dmat.getD v.1 []).getD w none).getD 0
    U.filter fun u => (((Dmat.getD v.1 []).getD u none).map fun d => decide (d ≤ dw)).getD false
  have hS0_eq : listToFinsetFin k S0 = remBall G ℓ Ufin v R := by
    ext u
    rw [mem_listToFinsetFin_iff, mem_remBall_iff, mem_listToFinsetFin_iff]
    simp only [S0, List.mem_filter]
    constructor
    · rintro ⟨huU, hb⟩
      refine ⟨huU, ?_⟩
      have h1 := (edInBall_iff hv hL_sum hRd v u).mp hb
      rwa [hR_eq] at h1
    · rintro ⟨huU, hdist⟩
      refine ⟨huU, (edInBall_iff hv hL_sum hRd v u).mpr ?_⟩
      rwa [hR_eq]
  have hSw_eq : ∀ w ∈ Wc, ∃ r : ℝ, R < r ∧ r < 2 * R ∧
      listToFinsetFin k (U.filter fun u =>
        (((Dmat.getD v.1 []).getD u none).map fun d =>
          decide (d ≤ ((Dmat.getD v.1 []).getD w none).getD 0)).getD false) =
        remBall G ℓ Ufin v r := by
    intro w hw
    have hwf := List.mem_filter.mp hw
    cases hdw : (Dmat.getD v.1 []).getD w none with
    | none => rw [hdw] at hwf; simp at hwf
    | some dw =>
      rw [hdw] at hwf
      simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq] at hwf
      refine ⟨(dw : ℝ) / (L.sum : ℝ), ?_, ?_, ?_⟩
      · dsimp only [R]; rw [div_lt_div_iff₀ hRdR hSR]
        have h1 : (R_num : ℝ) * (L.sum : ℝ) < (R_den : ℝ) * (dw : ℝ) := by exact_mod_cast hwf.2.1
        linarith
      · dsimp only [R]
        rw [show 2 * ((R_num : ℝ) / (R_den : ℝ)) = (2 * (R_num : ℝ)) / (R_den : ℝ) by ring,
          div_lt_div_iff₀ hSR hRdR]
        have h2 : (R_den : ℝ) * (dw : ℝ) < 2 * (R_num : ℝ) * (L.sum : ℝ) := by
          exact_mod_cast hwf.2.2
        linarith
      · ext u
        rw [mem_listToFinsetFin_iff, mem_remBall_iff, mem_listToFinsetFin_iff, List.mem_filter]
        refine and_congr_right fun _ => ?_
        simp only [Option.getD_some]
        have h1 : (((Dmat.getD v.1 []).getD u.1 none).map fun d => decide (d ≤ dw)).getD false =
            edInBall Dmat dw 1 v.1 u.1 := (edInBall_den_one Dmat dw v.1 u.1).symm
        rw [h1, edInBall_iff hv hL_sum Nat.one_pos v u]
        simp only [Nat.cast_one, one_mul]
        exact Iff.rfl
  have hall_bounds : ∀ S ∈ S0 :: cands,
      remBall G ℓ Ufin v R ⊆ listToFinsetFin k S ∧
      listToFinsetFin k S ⊆ remBall G ℓ Ufin v (2 * R) := by
    intro S hS
    rcases List.mem_cons.mp hS with rfl | hc
    · rw [hS0_eq]
      exact ⟨Finset.Subset.refl _, remBall_mono G ℓ Ufin v (by linarith)⟩
    · rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩
      obtain ⟨r, hr1, hr2, hreq⟩ := hSw_eq w hw
      rw [hreq]
      exact ⟨remBall_mono G ℓ Ufin v hr1.le, remBall_mono G ℓ Ufin v hr2.le⟩
  have hcand_cov : ∀ r ∈ candidateRadii G ℓ Ufin v R,
      ∃ S ∈ S0 :: cands, listToFinsetFin k S = remBall G ℓ Ufin v r := by
    intro r hr
    rw [mem_candidateRadii_iff] at hr
    rcases hr with rfl | ⟨w, hwU, hreach, hr1, hr2, rfl⟩
    · exact ⟨S0, List.mem_cons_self .., hS0_eq⟩
    · obtain ⟨dw, hdw⟩ := Option.isSome_iff_exists.mp ((allPairsDist_getD hv L v w).mpr hreach)
      have hdw_eq := allPairsDist_eq_some hv L hdw
      have hr_eq : weightedDistReal G ℓ v w = (dw : ℝ) / (L.sum : ℝ) := by
        rw [weightedDistReal_normEdgeLen k edges L hL_sum v w, ← hdw_eq]
      have hlt1 : R_num * L.sum < R_den * dw := by
        rw [hr_eq] at hr1; dsimp only [R] at hr1
        rw [div_lt_div_iff₀ hRdR hSR] at hr1
        exact_mod_cast (show (R_num : ℝ) * (L.sum : ℝ) < (R_den : ℝ) * (dw : ℝ) by linarith)
      have hlt2 : R_den * dw < 2 * R_num * L.sum := by
        rw [hr_eq] at hr2; dsimp only [R] at hr2
        rw [show 2 * ((R_num : ℝ) / (R_den : ℝ)) = (2 * (R_num : ℝ)) / (R_den : ℝ) by ring,
          div_lt_div_iff₀ hSR hRdR] at hr2
        exact_mod_cast (show (R_den : ℝ) * (dw : ℝ) < 2 * (R_num : ℝ) * (L.sum : ℝ) by linarith)
      have hw_Wc : w.1 ∈ Wc := by
        rw [List.mem_filter]
        refine ⟨mem_listToFinsetFin_iff.mp hwU, ?_⟩
        change (((Dmat.getD v.1 []).getD w.1 none).map fun d =>
          decide (R_num * L.sum < R_den * d) &&
            decide (R_den * d < 2 * R_num * L.sum)).getD false = true
        rw [hdw]; simp [hlt1, hlt2]
      let Sw := U.filter fun u =>
        (((Dmat.getD v.1 []).getD u none).map fun d =>
          decide (d ≤ ((Dmat.getD v.1 []).getD w.1 none).getD 0)).getD false
      refine ⟨Sw, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w.1, hw_Wc, rfl⟩), ?_⟩
      ext u
      rw [mem_listToFinsetFin_iff, mem_remBall_iff, mem_listToFinsetFin_iff]
      dsimp only [Sw]
      rw [List.mem_filter, hr_eq]
      refine and_congr_right fun _ => ?_
      have h1 : (((Dmat.getD v.1 []).getD u.1 none).map fun d =>
          decide (d ≤ ((Dmat.getD v.1 []).getD w.1 none).getD 0)).getD false =
          edInBall Dmat dw 1 v.1 u.1 := by
        rw [hdw, Option.getD_some, edInBall_den_one]
      rw [h1, edInBall_iff hv hL_sum Nat.one_pos v u]
      simp only [Nat.cast_one, one_mul]
      exact Iff.rfl
  set cF : List ℕ → ℕ := fun S => edRemCutSize edges U S
  set dF : List ℕ → ℕ := fun S => L.sum + nNet * edTouchWeightInt edges L U S
  have hdF_pos : ∀ S, 0 < dF S := fun _ => by dsimp only [dF]; omega
  have hfold : ∀ (ls : List (List ℕ)) (init : List ℕ),
      let res := ls.foldl (fun best S =>
        if decide (cF S * dF best < cF best * dF S) then S else best) init
      (res = init ∨ res ∈ ls) ∧
      cF res * dF init ≤ cF init * dF res ∧
      ∀ S ∈ ls, cF res * dF S ≤ cF S * dF res := by
    intro ls
    induction ls with
    | nil => intro init; exact ⟨Or.inl rfl, le_rfl, fun _ h => by simp at h⟩
    | cons S rest ih =>
      intro init
      dsimp only [List.foldl_cons]
      have htrans : ∀ A B C : List ℕ,
          cF A * dF B ≤ cF B * dF A → cF B * dF C ≤ cF C * dF B →
          cF A * dF C ≤ cF C * dF A := by
        intro A B C h1 h2
        have hB : 0 < dF B := hdF_pos B
        have hmul : (cF A * dF C) * dF B ≤ (cF C * dF A) * dF B := by
          calc (cF A * dF C) * dF B = (cF A * dF B) * dF C := by ring
            _ ≤ (cF B * dF A) * dF C := Nat.mul_le_mul_right _ h1
            _ = dF A * (cF B * dF C) := by ring
            _ ≤ dF A * (cF C * dF B) := Nat.mul_le_mul_left _ h2
            _ = (cF C * dF A) * dF B := by ring
        exact Nat.le_of_mul_le_mul_right hmul hB
      by_cases hlt : cF S * dF init < cF init * dF S
      · simp only [hlt, decide_true, ↓reduceIte]
        obtain ⟨hmem, hleS, hall⟩ := ih S
        refine ⟨?_, htrans _ S init hleS hlt.le, fun T hT => ?_⟩
        · rcases hmem with heq | hr
          · rw [heq]; exact Or.inr (List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem _ hr)
        · rcases List.mem_cons.mp hT with hTS | hr
          · rw [hTS]; exact hleS
          · exact hall T hr
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hmem, hleI, hall⟩ := ih init
        have hleSI : cF init * dF S ≤ cF S * dF init := by omega
        refine ⟨?_, hleI, fun T hT => ?_⟩
        · rcases hmem with heq | hr
          · exact Or.inl heq
          · exact Or.inr (List.mem_cons_of_mem _ hr)
        · rcases List.mem_cons.mp hT with hTS | hr
          · rw [hTS]; exact htrans _ init S hleI hleSI
          · exact hall T hr
  obtain ⟨hres_mem, hres_S0, hres_all⟩ := hfold cands S0
  set C := edCarveOneBall edges L Dmat R_num R_den L.sum nNet U v.1
  have hC_mem : C ∈ S0 :: cands := by
    rcases hres_mem with h | h
    · exact List.mem_cons_self .. |> fun h0 => by rwa [show C = S0 from h]
    · exact List.mem_cons_of_mem _ h
  have hC_bounds := hall_bounds C hC_mem
  refine ⟨edCarveOneBall_sublist .., hC_bounds.1, hC_bounds.2, ?_⟩
  obtain ⟨rStar, hrStar_mem, _, _, hrStar_bound⟩ :=
    exists_ball_radius_cut_bound G ℓ Ufin v hR hσ
  obtain ⟨Sw, hSw_mem, hSw_eq⟩ := hcand_cov rStar hrStar_mem
  have hratio_nat : cF C * dF Sw ≤ cF Sw * dF C := by
    rcases List.mem_cons.mp hSw_mem with rfl | hr
    · exact hres_S0
    · exact hres_all Sw hr
  have hC_subU : listToFinsetFin k C ⊆ Ufin :=
    hC_bounds.2.trans (remBall_subset_left G ℓ Ufin v (2 * R))
  have hSw_subU : listToFinsetFin k Sw ⊆ Ufin := by
    rw [hSw_eq]; exact remBall_subset_left G ℓ Ufin v rStar
  have hcC : (cF C : ℝ) = (remCutSize G Ufin (listToFinsetFin k C) : ℝ) := by
    dsimp only [cF]; exact_mod_cast edRemCutSize_eq hv hC_subU
  have hcSw : (cF Sw : ℝ) = (remCutSize G Ufin (remBall G ℓ Ufin v rStar) : ℝ) := by
    dsimp only [cF]; rw [← hSw_eq]; exact_mod_cast edRemCutSize_eq hv hSw_subU
  have hd_eq : ∀ S : List ℕ, (dF S : ℝ) / ((nNet : ℝ) * (L.sum : ℝ)) =
      σ + touchWeight G ℓ Ufin (listToFinsetFin k S) := by
    intro S
    dsimp only [dF, σ]
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [add_div, ← edTouchWeightInt_eq hv L U S]
    field_simp [hnR.ne', hSR.ne']
  have hvol_pos : ∀ S : List ℕ, 0 < σ + touchWeight G ℓ Ufin (listToFinsetFin k S) := fun S => by
    linarith [touchWeight_nonneg G ℓ Ufin (listToFinsetFin k S)]
  have hratio_R : (cF C : ℝ) * (dF Sw : ℝ) ≤ (cF Sw : ℝ) * (dF C : ℝ) := by
    exact_mod_cast hratio_nat
  have hdiv_pos : (0 : ℝ) < (nNet : ℝ) * (L.sum : ℝ) := mul_pos hnR hSR
  have hcross : (remCutSize G Ufin (listToFinsetFin k C) : ℝ) *
        (σ + touchWeight G ℓ Ufin (remBall G ℓ Ufin v rStar)) ≤
      (remCutSize G Ufin (remBall G ℓ Ufin v rStar) : ℝ) *
        (σ + touchWeight G ℓ Ufin (listToFinsetFin k C)) := by
    rw [← hcC, ← hcSw, ← hSw_eq, ← hd_eq Sw, ← hd_eq C, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hratio_R hdiv_pos.le
  have hC_div : (remCutSize G Ufin (listToFinsetFin k C) : ℝ) /
        (σ + touchWeight G ℓ Ufin (listToFinsetFin k C)) ≤
      (remCutSize G Ufin (remBall G ℓ Ufin v rStar) : ℝ) /
        (σ + touchWeight G ℓ Ufin (remBall G ℓ Ufin v rStar)) := by
    rw [div_le_div_iff₀ (hvol_pos C) (by rw [← hSw_eq]; exact hvol_pos Sw)]
    exact hcross
  have hSw_div : (remCutSize G Ufin (remBall G ℓ Ufin v rStar) : ℝ) /
        (σ + touchWeight G ℓ Ufin (remBall G ℓ Ufin v rStar)) ≤
      Real.log ((σ + ∑ e ∈ edgesIn G Ufin, ℓ.len e) / σ) / R := by
    rw [div_le_iff₀ (by rw [← hSw_eq]; exact hvol_pos Sw)]
    exact hrStar_bound
  exact (div_le_iff₀ (hvol_pos C)).mp (hC_div.trans hSw_div)

theorem edCarveAll_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL_len : L.length = edges.length) (hL_sum : 0 < L.sum)
    {R_num R_den : ℕ} (hRn : 0 < R_num) (hRd : 0 < R_den)
    {Nnet : List ℕ} (hN_nd : Nnet.Nodup) (hN_ne : Nnet ≠ []) (hN_lt : ∀ v ∈ Nnet, v < k) :
    let G := indexedGraph k edges
    let ℓ := normEdgeLen k edges L
    let R : ℝ := (R_num : ℝ) / (R_den : ℝ)
    let res := edCarveAll k edges L (allPairsDist k edges L) R_num R_den L.sum Nnet
    let CsFin := res.1.map (listToFinsetFin k)
    let RemFin := listToFinsetFin k res.2
    let Nfin := listToFinsetFin k Nnet
    let clusterOf : Fin k → Finset (Fin k) := fun v =>
      listToFinsetFin k (res.1.getD (Nnet.idxOf v.1) [])
    res.1.length = Nnet.length ∧
    (CsFin ++ [RemFin]).Pairwise Disjoint ∧
    (CsFin.foldr (· ∪ ·) (∅ : Finset (Fin k)) ∪ RemFin = Finset.univ) ∧
    (Nfin.biUnion clusterOf = CsFin.foldr (· ∪ ·) (∅ : Finset (Fin k))) ∧
    (∀ u ∈ Nfin, ∀ v ∈ Nfin, u ≠ v → Disjoint (clusterOf u) (clusterOf v)) ∧
    (∀ v ∈ Nfin, clusterOf v ⊆ ball G ℓ v (2 * R)) ∧
    (∀ v ∈ Nfin, ball G ℓ v R ⊆ Nfin.biUnion clusterOf) ∧
    (∑ v ∈ Nfin, (cutSize G (clusterOf v) : ℝ) ≤
      4 * Real.logb 2 (2 * (#Nfin : ℝ)) * (ℓ.totalLength / R)) := by
  let G := indexedGraph k edges
  let ℓ := normEdgeLen k edges L
  let Dmat := allPairsDist k edges L
  let R : ℝ := (R_num : ℝ) / (R_den : ℝ)
  let σ : ℝ := 1 / (Nnet.length : ℝ)
  have hR : 0 < R := by positivity
  have hnNet : 0 < Nnet.length := List.length_pos_iff.mpr hN_ne
  have hσ : 0 < σ := by positivity
  have hℓ_tot : ℓ.totalLength = 1 := normEdgeLen_totalLength hv hL_len hL_sum
  have hlog_bound : Real.log (2 * (Nnet.length : ℝ)) ≤ Real.logb 2 (2 * (Nnet.length : ℝ)) := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (1 : ℝ) ≤ 2 * (Nnet.length : ℝ) := by
      have : (1 : ℝ) ≤ (Nnet.length : ℝ) := by exact_mod_cast hnNet
      linarith
    have hnn : 0 ≤ Real.log (2 * (Nnet.length : ℝ)) := Real.log_nonneg h1
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  have hfoldr_app : ∀ (ls : List (Finset (Fin k))) (X : Finset (Fin k)),
      (ls ++ [X]).foldr (· ∪ ·) (∅ : Finset (Fin k)) =
        ls.foldr (· ∪ ·) (∅ : Finset (Fin k)) ∪ X := by
    intro ls X; induction ls with
    | nil => simp
    | cons a t ih' => simp [ih', Finset.union_assoc]
  have hmem_foldr : ∀ (ls : List (Finset (Fin k))) (x : Fin k),
      x ∈ ls.foldr (· ∪ ·) (∅ : Finset (Fin k)) ↔ ∃ S ∈ ls, x ∈ S := by
    intro ls x; induction ls with
    | nil => simp
    | cons a t ih' => simp [ih']
  have hfold : ∀ (ns : List ℕ) (acc : List (List ℕ)) (U : List ℕ)
      (hns : ∀ v ∈ ns, v < k), (∀ u ∈ U, u < k) →
      (∀ C ∈ acc, Disjoint (listToFinsetFin k C) (listToFinsetFin k U)) →
      (acc.map (listToFinsetFin k)).Pairwise Disjoint →
      (acc.map (listToFinsetFin k)).foldr (· ∪ ·) (∅ : Finset (Fin k)) ∪
        listToFinsetFin k U = Finset.univ →
      let res := ns.foldl (fun st v =>
        let C := edCarveOneBall edges L Dmat R_num R_den L.sum Nnet.length st.2 v
        let U' := st.2.filter fun u => !edListMem C u
        (st.1 ++ [C], U')) (acc, U)
      res.1.length = acc.length + ns.length ∧
      (∀ i (hi : i < acc.length), res.1.getD i [] = acc.getD i []) ∧
      (∀ i (hi : i < ns.length),
        listToFinsetFin k (res.1.getD (acc.length + i) []) ⊆
          ball G ℓ ⟨ns[i]'hi, hns _ (List.getElem_mem hi)⟩ (2 * R)) ∧
      (∀ v (hv' : v ∈ ns),
        ball G ℓ ⟨v, hns v hv'⟩ R ⊆
          (res.1.map (listToFinsetFin k)).foldr (· ∪ ·) (∅ : Finset (Fin k))) ∧
      ((res.1.map (listToFinsetFin k)) ++ [listToFinsetFin k res.2]).Pairwise Disjoint ∧
      ((res.1.map (listToFinsetFin k)).foldr (· ∪ ·) (∅ : Finset (Fin k)) ∪
        listToFinsetFin k res.2 = Finset.univ) ∧
      ((remCutSum G (listToFinsetFin k U) ((res.1.drop acc.length).map (listToFinsetFin k)) : ℝ) ≤
        (Real.log (2 * (Nnet.length : ℝ)) / R) *
          ((ns.length : ℝ) * σ + ∑ e ∈ edgesIn G (listToFinsetFin k U), ℓ.len e)) := by
    intro ns
    induction ns with
    | nil =>
      intro acc U hns _ hdisjU hpw huniv
      simp only [List.foldl_nil, List.length_nil, add_zero, List.drop_length, List.map_nil,
        remCutSum_nil, Nat.cast_zero, zero_mul, zero_add]
      refine ⟨trivial, fun _ _ => trivial, fun i hi => by omega, fun _ h => by simp at h, ?_,
        huniv, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, fun S hS T hT => ?_⟩
        rw [List.mem_singleton] at hT; subst hT
        rcases List.mem_map.mp hS with ⟨C, hC, rfl⟩
        exact hdisjU C hC
      · have hlog_nn : 0 ≤ Real.log (2 * (Nnet.length : ℝ)) / R :=
          div_nonneg (Real.log_nonneg (by
            have : (1 : ℝ) ≤ (Nnet.length : ℝ) := by exact_mod_cast hnNet
            linarith)) hR.le
        exact mul_nonneg hlog_nn (Finset.sum_nonneg fun e _ => ℓ.nonneg e)
    | cons v rest ih =>
      intro acc U hns hUlt hdisjU hpw huniv
      dsimp only [List.foldl_cons]
      have hvk : v < k := hns v (List.mem_cons_self ..)
      have hrest_lt : ∀ w ∈ rest, w < k := fun w hw => hns w (List.mem_cons_of_mem _ hw)
      set C := edCarveOneBall edges L Dmat R_num R_den L.sum Nnet.length U v
      set U' := U.filter fun u => !edListMem C u
      have hcarve := edCarveOneBall_spec hv hL_sum hRn hRd hnNet U ⟨v, hvk⟩
      dsimp only at hcarve
      obtain ⟨_, hC_cov, hC_diam, hC_cut⟩ := hcarve
      have hU'fin : listToFinsetFin k U' = listToFinsetFin k U \ listToFinsetFin k C := by
        ext u
        rw [Finset.mem_sdiff, mem_listToFinsetFin_iff, mem_listToFinsetFin_iff,
          mem_listToFinsetFin_iff]
        simp only [U', List.mem_filter, Bool.not_eq_true', edListMem_false_iff]
      have hC_subU : listToFinsetFin k C ⊆ listToFinsetFin k U :=
        hC_diam.trans (remBall_subset_left G ℓ (listToFinsetFin k U) ⟨v, hvk⟩ (2 * R))
      have hU'lt : ∀ u ∈ U', u < k := fun u hu => hUlt u (List.mem_filter.mp hu).1
      have hdisjU' : ∀ D ∈ acc ++ [C], Disjoint (listToFinsetFin k D) (listToFinsetFin k U') := by
        intro D hD
        rw [hU'fin]
        rcases List.mem_append.mp hD with hD1 | hD2
        · exact (hdisjU D hD1).mono_right Finset.sdiff_subset
        · rw [List.mem_singleton] at hD2; subst hD2
          exact Finset.disjoint_sdiff
      have hpw' : ((acc ++ [C]).map (listToFinsetFin k)).Pairwise Disjoint := by
        rw [List.map_append, List.map_singleton, List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, fun S hS T hT => ?_⟩
        rw [List.mem_singleton] at hT; subst hT
        rcases List.mem_map.mp hS with ⟨D, hD, rfl⟩
        exact (hdisjU D hD).mono_right hC_subU
      have huniv' : ((acc ++ [C]).map (listToFinsetFin k)).foldr (· ∪ ·) (∅ : Finset (Fin k)) ∪
          listToFinsetFin k U' = Finset.univ := by
        rw [List.map_append, List.map_singleton, hfoldr_app, hU'fin, Finset.union_assoc,
          Finset.union_sdiff_of_subset hC_subU, huniv]
      obtain ⟨hlen, hpref, hdiam, hcov, hpw_res, huniv_res, hrcut⟩ :=
        ih (acc ++ [C]) U' hrest_lt hU'lt hdisjU' hpw' huniv'
      set res := rest.foldl (fun st w =>
        let Cw := edCarveOneBall edges L Dmat R_num R_den L.sum Nnet.length st.2 w
        let Uw := st.2.filter fun u => !edListMem Cw u
        (st.1 ++ [Cw], Uw)) (acc ++ [C], U')
      have hres_C : res.1.getD acc.length [] = C := by
        have h1 := hpref acc.length (by simp)
        rw [h1, List.getD_eq_getElem _ _ (by simp)]
        simp
      refine ⟨by rw [hlen, List.length_append, List.length_singleton, List.length_cons]; omega,
        fun i hi => by
          have h1 := hpref i (by simp; omega)
          rw [h1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
            List.getD_eq_getElem _ _ hi],
        fun i hi => ?_, fun w hw => ?_, hpw_res, huniv_res, ?_⟩
      · cases i with
        | zero =>
          rw [add_zero, hres_C]
          exact hC_diam.trans (remBall_subset_ball G ℓ (listToFinsetFin k U) ⟨v, hvk⟩ (2 * R))
        | succ j =>
          have hj : j < rest.length := by simp at hi; omega
          have hidx : (acc ++ [C]).length + j = acc.length + (j + 1) := by simp; omega
          have h1 := hdiam j hj
          rw [hidx] at h1
          exact h1
      · rcases List.mem_cons.mp hw with hwv | hwr
        · subst hwv
          have hsub_accC : ball G ℓ ⟨w, hvk⟩ R ⊆
              ((acc ++ [C]).map (listToFinsetFin k)).foldr (· ∪ ·) (∅ : Finset (Fin k)) := by
            intro u hu
            rw [List.map_append, List.map_singleton, hfoldr_app, Finset.mem_union]
            by_cases huU : u ∈ listToFinsetFin k U
            · exact Or.inr (hC_cov (mem_remBall_iff.mpr ⟨huU, mem_ball_iff.mp hu⟩))
            · have hu_all : u ∈ (acc.map (listToFinsetFin k)).foldr (· ∪ ·) (∅ : Finset (Fin k)) ∪
                  listToFinsetFin k U := by rw [huniv]; exact Finset.mem_univ u
              exact Or.inl ((Finset.mem_union.mp hu_all).resolve_right huU)
          have haccC_sub_res :
              ((acc ++ [C]).map (listToFinsetFin k)).foldr (· ∪ ·) (∅ : Finset (Fin k)) ⊆
              (res.1.map (listToFinsetFin k)).foldr (· ∪ ·) (∅ : Finset (Fin k)) := by
            intro u hu
            rw [hmem_foldr] at hu ⊢
            rcases hu with ⟨S, hS, huS⟩
            rcases List.mem_map.mp hS with ⟨D, hD, rfl⟩
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hD
            refine ⟨listToFinsetFin k (res.1.getD idx []), ?_, ?_⟩
            · refine List.mem_map.mpr ⟨res.1.getD idx [], ?_, rfl⟩
              have hidx_res : idx < res.1.length := by rw [hlen]; omega
              rw [List.getD_eq_getElem _ _ hidx_res]
              exact List.getElem_mem hidx_res
            · rw [hpref idx hidx, List.getD_eq_getElem _ _ hidx]; exact huS
          exact hsub_accC.trans haccC_sub_res
        · exact hcov w hwr
      · have hdrop_eq : res.1.drop acc.length = C :: res.1.drop (acc ++ [C]).length := by
          have hlt_acc : acc.length < res.1.length := by
            rw [hlen, List.length_append, List.length_singleton]; omega
          rw [List.drop_eq_getElem_cons hlt_acc]
          have hget : res.1[acc.length]'hlt_acc = C := by
            rw [← List.getD_eq_getElem res.1 [] hlt_acc, hres_C]
          rw [hget, List.length_append, List.length_singleton]
        rw [hdrop_eq, List.map_cons, remCutSum_cons, ← hU'fin, Nat.cast_add]
        have hsumU_le : ∑ e ∈ edgesIn G (listToFinsetFin k U), ℓ.len e ≤ 1 := by
          rw [← hℓ_tot, ← sum_edgesIn_univ G ℓ]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun e he => by
              rw [mem_edgesIn_iff] at he ⊢
              exact ⟨he.1, fun _ _ => Finset.mem_univ _⟩)
            (fun e _ _ => ℓ.nonneg e)
        have hlog_step : Real.log ((σ + ∑ e ∈ edgesIn G (listToFinsetFin k U), ℓ.len e) / σ) ≤
            Real.log (2 * (Nnet.length : ℝ)) := by
          apply Real.log_le_log (div_pos (by
            linarith [Finset.sum_nonneg
              fun e (_ : e ∈ edgesIn G (listToFinsetFin k U)) => ℓ.nonneg e]) hσ)
          rw [div_le_iff₀ hσ]
          have hσN : (Nnet.length : ℝ) * σ = 1 := by
            dsimp only [σ]
            field_simp [(show (0 : ℝ) < (Nnet.length : ℝ) by exact_mod_cast hnNet).ne']
          have hσ_le1 : σ ≤ 1 := by
            dsimp only [σ]; rw [div_le_one (by exact_mod_cast hnNet)]
            exact_mod_cast hnNet
          linarith
        have hC_cut2 : (remCutSize G (listToFinsetFin k U) (listToFinsetFin k C) : ℝ) ≤
            (Real.log (2 * (Nnet.length : ℝ)) / R) *
              (σ + touchWeight G ℓ (listToFinsetFin k U) (listToFinsetFin k C)) := by
          refine hC_cut.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hlog_step hR.le)
            (by linarith [touchWeight_nonneg G ℓ (listToFinsetFin k U) (listToFinsetFin k C)]))
        have htouch := touchWeight_add_rem_le G ℓ (listToFinsetFin k U) (listToFinsetFin k C)
        rw [← hU'fin] at htouch
        have hlog_nn : 0 ≤ Real.log (2 * (Nnet.length : ℝ)) / R :=
          div_nonneg (Real.log_nonneg (by
            have : (1 : ℝ) ≤ (Nnet.length : ℝ) := by exact_mod_cast hnNet
            linarith)) hR.le
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        have hcomb :
            (σ + touchWeight G ℓ (listToFinsetFin k U) (listToFinsetFin k C)) +
              ((rest.length : ℝ) * σ + ∑ e ∈ edgesIn G (listToFinsetFin k U'), ℓ.len e) ≤
            ((rest.length : ℝ) + 1) * σ + ∑ e ∈ edgesIn G (listToFinsetFin k U), ℓ.len e := by
          linarith
        calc (remCutSize G (listToFinsetFin k U) (listToFinsetFin k C) : ℝ) +
              (remCutSum G (listToFinsetFin k U')
                ((res.1.drop (acc ++ [C]).length).map (listToFinsetFin k)) : ℝ)
            ≤ (Real.log (2 * (Nnet.length : ℝ)) / R) *
                (σ + touchWeight G ℓ (listToFinsetFin k U) (listToFinsetFin k C)) +
              (Real.log (2 * (Nnet.length : ℝ)) / R) *
                ((rest.length : ℝ) * σ + ∑ e ∈ edgesIn G (listToFinsetFin k U'), ℓ.len e) :=
              add_le_add hC_cut2 hrcut
          _ = (Real.log (2 * (Nnet.length : ℝ)) / R) *
                ((σ + touchWeight G ℓ (listToFinsetFin k U) (listToFinsetFin k C)) +
                  ((rest.length : ℝ) * σ + ∑ e ∈ edgesIn G (listToFinsetFin k U'), ℓ.len e)) := by
              ring
          _ ≤ (Real.log (2 * (Nnet.length : ℝ)) / R) *
                (((rest.length : ℝ) + 1) * σ + ∑ e ∈ edgesIn G (listToFinsetFin k U), ℓ.len e) :=
              mul_le_mul_of_nonneg_left hcomb hlog_nn
  set res := edCarveAll k edges L Dmat R_num R_den L.sum Nnet
  set CsFin := res.1.map (listToFinsetFin k)
  set RemFin := listToFinsetFin k res.2
  set Nfin := listToFinsetFin k Nnet
  set clusterOf : Fin k → Finset (Fin k) := fun v =>
    listToFinsetFin k (res.1.getD (Nnet.idxOf v.1) [])
  have hall := hfold Nnet [] (List.range k) hN_lt (fun u hu => List.mem_range.mp hu)
    (fun _ h => by simp at h) List.Pairwise.nil (by simp [listToFinsetFin_range])
  change res.1.length = 0 + Nnet.length ∧
    (∀ i (_ : i < 0), res.1.getD i [] = [].getD i []) ∧
    (∀ i (hi : i < Nnet.length),
      listToFinsetFin k (res.1.getD (0 + i) []) ⊆
        ball G ℓ ⟨Nnet[i]'hi, hN_lt _ (List.getElem_mem hi)⟩ (2 * R)) ∧
    (∀ v (hv' : v ∈ Nnet),
      ball G ℓ ⟨v, hN_lt v hv'⟩ R ⊆ CsFin.foldr (· ∪ ·) (∅ : Finset (Fin k))) ∧
    (CsFin ++ [RemFin]).Pairwise Disjoint ∧
    (CsFin.foldr (· ∪ ·) (∅ : Finset (Fin k)) ∪ RemFin = Finset.univ) ∧
    ((remCutSum G (listToFinsetFin k (List.range k)) ((res.1.drop 0).map (listToFinsetFin k)) : ℝ) ≤
      (Real.log (2 * (Nnet.length : ℝ)) / R) *
        ((Nnet.length : ℝ) * σ + ∑ e ∈ edgesIn G (listToFinsetFin k (List.range k)), ℓ.len e))
    at hall
  simp only [zero_add, List.drop_zero] at hall
  obtain ⟨hlen, _, hdiam, hcov, hpw, huniv, hrcut⟩ := hall
  have hcardN : #Nfin = Nnet.length := card_listToFinsetFin hN_nd hN_lt
  have hbiUnion_eq : Nfin.biUnion clusterOf = CsFin.foldr (· ∪ ·) (∅ : Finset (Fin k)) := by
    ext x
    rw [Finset.mem_biUnion, hmem_foldr]
    constructor
    · rintro ⟨v, hvN, hxv⟩
      have hv_mem : v.1 ∈ Nnet := mem_listToFinsetFin_iff.mp hvN
      have hidx : Nnet.idxOf v.1 < res.1.length := by
        rw [hlen]; exact List.idxOf_lt_length_of_mem hv_mem
      refine ⟨clusterOf v, List.mem_map.mpr ⟨res.1.getD (Nnet.idxOf v.1) [], ?_, rfl⟩, hxv⟩
      rw [List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem hidx
    · rintro ⟨S, hS, hxS⟩
      rcases List.mem_map.mp hS with ⟨C, hC, rfl⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hC
      have hidxN : idx < Nnet.length := by omega
      let v : Fin k := ⟨Nnet[idx]'hidxN, hN_lt _ (List.getElem_mem hidxN)⟩
      refine ⟨v, mem_listToFinsetFin_iff.mpr (List.getElem_mem hidxN), ?_⟩
      dsimp only [clusterOf]
      rw [List.Nodup.idxOf_getElem hN_nd idx hidxN, List.getD_eq_getElem _ _ hidx]
      exact hxS
  have hpw_Cs : CsFin.Pairwise Disjoint := (List.pairwise_append.mp hpw).1
  refine ⟨hlen, hpw, huniv, hbiUnion_eq, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv' huv
    have huN : u.1 ∈ Nnet := mem_listToFinsetFin_iff.mp hu
    have hvN : v.1 ∈ Nnet := mem_listToFinsetFin_iff.mp hv'
    have hiu : Nnet.idxOf u.1 < Nnet.length := List.idxOf_lt_length_of_mem huN
    have hiv : Nnet.idxOf v.1 < Nnet.length := List.idxOf_lt_length_of_mem hvN
    have hne : Nnet.idxOf u.1 ≠ Nnet.idxOf v.1 := by
      intro heq
      have h1 := List.getElem_idxOf hiu
      have h2 := List.getElem_idxOf hiv
      have h3 : u.1 = v.1 := by rw [← h1, ← h2]; congr 1
      exact huv (Fin.ext h3)
    have hCs_len : CsFin.length = Nnet.length := by simp [CsFin, hlen]
    have hget : ∀ i (hi : i < Nnet.length), CsFin[i]'(by omega) =
        listToFinsetFin k (res.1.getD i []) := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega : i < res.1.length)]
      simp [CsFin]
    dsimp only [clusterOf]
    rw [← hget (Nnet.idxOf u.1) hiu, ← hget (Nnet.idxOf v.1) hiv]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw_Cs _ _ (by omega) (by omega) hlt
    · exact (List.pairwise_iff_getElem.mp hpw_Cs _ _ (by omega) (by omega) hgt).symm
  · intro v hvN
    have hv_mem : v.1 ∈ Nnet := mem_listToFinsetFin_iff.mp hvN
    have hidx : Nnet.idxOf v.1 < Nnet.length := List.idxOf_lt_length_of_mem hv_mem
    have h1 := hdiam (Nnet.idxOf v.1) hidx
    have hv_eq : (⟨Nnet[Nnet.idxOf v.1]'hidx, hN_lt _ (List.getElem_mem hidx)⟩ : Fin k) = v :=
      Fin.ext (List.getElem_idxOf hidx)
    rw [hv_eq] at h1
    exact h1
  · intro v hvN
    rw [hbiUnion_eq]
    exact hcov v.1 (mem_listToFinsetFin_iff.mp hvN)
  · have hsum_eq : ∑ v ∈ Nfin, (cutSize G (clusterOf v) : ℝ) =
        ((CsFin.map fun S => cutSize G S).sum : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      have hlist_sum : (CsFin.map fun S => cutSize G S).sum =
          ∑ i : Fin Nnet.length, cutSize G (listToFinsetFin k (res.1.getD i.1 [])) := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem (by simp [CsFin, hlen])
        intro i hi _
        have hi' : i < res.1.length := by simp [CsFin] at hi; omega
        simp only [CsFin, List.getElem_map, List.getElem_ofFn]
        rw [List.getD_eq_getElem _ _ hi']
      rw [hlist_sum]
      refine Finset.sum_bij
        (fun v hvN =>
          ⟨Nnet.idxOf v.1, List.idxOf_lt_length_of_mem (mem_listToFinsetFin_iff.mp hvN)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => by
          have h1 := List.getElem_idxOf
            (List.idxOf_lt_length_of_mem (mem_listToFinsetFin_iff.mp ha))
          have h2 := List.getElem_idxOf
            (List.idxOf_lt_length_of_mem (mem_listToFinsetFin_iff.mp hb))
          have hi : Nnet.idxOf a.1 = Nnet.idxOf b.1 := congrArg Fin.val heq
          exact Fin.ext (by rw [← h1, ← h2]; congr 1))
        (fun i _ =>
          ⟨⟨Nnet[i.1]'i.2, hN_lt _ (List.getElem_mem i.2)⟩,
            mem_listToFinsetFin_iff.mpr (List.getElem_mem i.2),
            Fin.ext (List.Nodup.idxOf_getElem hN_nd i.1 i.2)⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, hcardN, hℓ_tot]
    have htwo : ((CsFin.map fun S => cutSize G S).sum : ℝ) ≤
        2 * (remCutSum G Finset.univ CsFin : ℝ) := by
      exact_mod_cast sum_cutSize_le_two_mul_remCutSize G CsFin hpw_Cs
    rw [listToFinsetFin_range, sum_edgesIn_univ, hℓ_tot] at hrcut
    have hσN : (Nnet.length : ℝ) * σ = 1 := by
      dsimp only [σ]
      field_simp [(show (0 : ℝ) < (Nnet.length : ℝ) by exact_mod_cast hnNet).ne']
    rw [hσN] at hrcut
    have hlog_div : Real.log (2 * (Nnet.length : ℝ)) / R ≤
        Real.logb 2 (2 * (Nnet.length : ℝ)) / R :=
      div_le_div_of_nonneg_right hlog_bound hR.le
    calc ((CsFin.map fun S => cutSize G S).sum : ℝ)
        ≤ 2 * (remCutSum G Finset.univ CsFin : ℝ) := htwo
      _ ≤ 2 * ((Real.log (2 * (Nnet.length : ℝ)) / R) * (1 + 1)) := by linarith
      _ = 4 * (Real.log (2 * (Nnet.length : ℝ)) / R) := by ring
      _ ≤ 4 * (Real.logb 2 (2 * (Nnet.length : ℝ)) / R) := by linarith
      _ = 4 * Real.logb 2 (2 * (Nnet.length : ℝ)) * (1 / R) := by ring

end PackingAndCarvingProofs

end Papers.arxiv_2602_15015
