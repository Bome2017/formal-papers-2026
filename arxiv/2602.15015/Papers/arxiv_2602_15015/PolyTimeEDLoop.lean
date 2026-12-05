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

public import Papers.arxiv_2602_15015.PolyTimeEDSubgraph
import Papers.arxiv_2602_15015.PolyTimeMWU
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness of the Partition-Refinement Loop (`edSplitCluster`, `edStep`, `edRunParts`)

This module proves the potential drop of `edSplitCluster` across its three splitting branches
(disconnected component split, heavy-vertex sweep cut, and balanced scale-voting + deterministic
GVY ball carving) and shows that the exact-integer partition-refinement loop `edRunParts`
terminates within `2 * n` iterations with a partition whose crossing edge set `C` satisfies:

- `IsExpanderDecompOn (indexedGraph n edges_all) (listWeight n A_idx) (p / q) Finset.univ C`
- `(#C : ℝ) ≤ edPolyPot (p / q) A_idx.sum`
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

/-! ### List-Union and Embedding Helpers -/

section Helpers

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] {ls : List (Finset α)} {x : α} :
    x ∈ ls.foldr (· ∪ ·) (∅ : Finset α) ↔ ∃ S ∈ ls, x ∈ S := by
  induction ls with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨S, hS, hxS⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨S, Or.inr hS, hxS⟩
    · rintro ⟨S, rfl | hS, hxS⟩
      · exact Or.inl hxS
      · exact Or.inr ⟨S, hS, hxS⟩

private lemma foldr_union_append {α : Type*} [DecidableEq α] (a b : List (Finset α)) :
    (a ++ b).foldr (· ∪ ·) (∅ : Finset α) =
      a.foldr (· ∪ ·) (∅ : Finset α) ∪ b.foldr (· ∪ ·) (∅ : Finset α) := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Finset.union_assoc]

private lemma listToFinsetFin_nil (n : ℕ) : listToFinsetFin n [] = ∅ := by
  ext u; rw [mem_listToFinsetFin_iff]; simp

private lemma embedW_image_univ {n : ℕ} {W : List ℕ} (hWlt : ∀ v ∈ W, v < n) :
    (Finset.univ : Finset (Fin W.length)).image (embedW hWlt) = listToFinsetFin n W := by
  ext u
  rw [Finset.mem_image, mem_listToFinsetFin_iff]
  constructor
  · rintro ⟨i, _, rfl⟩
    rw [embedW_val, List.getD_eq_getElem W 0 i.2]; exact List.getElem_mem i.2
  · intro hu
    obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hu
    exact ⟨⟨i, hi⟩, Finset.mem_univ _,
      Fin.ext (by rw [embedW_val, List.getD_eq_getElem W 0 hi, hiEq])⟩

private lemma mass_image_embedW {n : ℕ} {A_idx W : List ℕ} (hWnd : W.Nodup)
    (hWlt : ∀ v ∈ W, v < n) (S : Finset (Fin W.length)) :
    (totalNatWeight (restrictNat (listWeight n A_idx) (S.image (embedW hWlt))) : ℝ) =
      nodeWeightSum (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) S := by
  have hsub : S.image (embedW hWlt) ⊆ listToFinsetFin n W := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact embedW_mem hWlt i
  rw [← totalWeight_natWeight, totalWeight_restrictNat_eq,
    ← Finset.inter_eq_right.mpr hsub, ← nodeWeightSum_restrictNat_eq,
    ← edSubgraph_nodeWeightSum_eq hWnd hWlt]

private lemma disjoint_image_embedW {n : ℕ} {W : List ℕ} (hWnd : W.Nodup)
    (hWlt : ∀ v ∈ W, v < n) {S T : Finset (Fin W.length)} (h : Disjoint S T) :
    Disjoint (S.image (embedW hWlt)) (T.image (embedW hWlt)) := by
  rw [Finset.disjoint_left]
  intro z hzS hzT
  rcases Finset.mem_image.mp hzS with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hzT with ⟨b, hb, hab⟩
  exact Finset.disjoint_left.mp h ha ((embedW_injective hWnd hWlt hab) ▸ hb)

end Helpers

/-! ### Splitting Branches of `edSplitCluster` -/

section SplitClusterSpec

/-- Shared specification for the two-way split branches (disconnected component and heavy cut). -/
private lemma edSplitCluster_two_branch_spec {n : ℕ} {edges_all : List (ℕ × ℕ)}
    {A_idx : List ℕ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {W : List ℕ}
    (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n) (f : ℕ → Bool) :
    let G := indexedGraph n edges_all
    let A_all := listWeight n A_idx
    let Wfin := listToFinsetFin n W
    let H := restrictGraph G Wfin
    let φ : ℝ := (p : ℝ) / (q : ℝ)
    let Sfin : Finset (Fin W.length) := Finset.univ.filter fun i => f i.1 = true
    let W1 := ((List.range W.length).filter f).map fun i => W.getD i 0
    let W2 := ((List.range W.length).filter fun i => !f i).map fun i => W.getD i 0
    let ps := [W1, W2].filter fun P => !P.isEmpty
    0 < nodeWeightSum (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) Sfin →
    nodeWeightSum (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) Sfin <
      totalWeight (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) →
    (cutSize (indexedGraph W.length (edSubgraphEdges edges_all W)) Sfin : ℝ) ≤
      24 * φ *
        min (nodeWeightSum (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) Sfin)
          (nodeWeightSum (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) Sfinᶜ) →
    2 ≤ ps.length ∧
    (∀ P ∈ ps, P ≠ [] ∧ P.Nodup ∧ ∀ v ∈ P, v < n) ∧
    (ps.map (listToFinsetFin n)).Pairwise Disjoint ∧
    ((ps.map (listToFinsetFin n)).foldr (· ∪ ·) (∅ : Finset (Fin n)) = Wfin) ∧
    ((#(cutEdgesOfParts H ps) : ℝ) +
        (ps.map fun P =>
          edPolyPot φ (totalNatWeight (restrictNat A_all (listToFinsetFin n P)))).sum ≤
      edPolyPot φ (totalNatWeight (restrictNat A_all Wfin))) := by
  intro G A_all Wfin H φ Sfin W1 W2 ps hSpos hSlt hScut
  have hφ : 0 < φ := by positivity
  obtain ⟨h1nd, h2nd, h1lt, h2lt, h1eq, h2eq, hdisj12, hunion12⟩ := twoSplit_spec hWnd hWlt f
  have hW1_sub : listToFinsetFin n W1 ⊆ Wfin := by
    dsimp only [Wfin]; rw [← hunion12]; exact Finset.subset_union_left
  have hW2_sub : listToFinsetFin n W2 ⊆ Wfin := by
    dsimp only [Wfin]; rw [← hunion12]; exact Finset.subset_union_right
  have hm1 : nodeWeightSum (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) Sfin =
      (totalNatWeight (restrictNat A_all (listToFinsetFin n W1)) : ℝ) := by
    rw [h1eq, mass_image_embedW hWnd hWlt Sfin]
  have htot_W : totalWeight (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) =
      (totalNatWeight (restrictNat A_all Wfin) : ℝ) := by
    rw [totalWeight_listWeight (edSubgraphWeights_length A_idx W),
      edSubgraphWeights_sum_eq hWnd hWlt]
  have hm12_sum : totalNatWeight (restrictNat A_all (listToFinsetFin n W1)) +
      totalNatWeight (restrictNat A_all (listToFinsetFin n W2)) =
      totalNatWeight (restrictNat A_all Wfin) := by
    rw [totalNatWeight_restrictNat, totalNatWeight_restrictNat, totalNatWeight_restrictNat,
      ← Finset.sum_union hdisj12, hunion12]
  have hm2 : nodeWeightSum (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) Sfinᶜ =
      (totalNatWeight (restrictNat A_all (listToFinsetFin n W2)) : ℝ) := by
    have hadd := nodeWeightSum_add_compl
      (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) Sfin
    have hcast : (totalNatWeight (restrictNat A_all (listToFinsetFin n W1)) : ℝ) +
        (totalNatWeight (restrictNat A_all (listToFinsetFin n W2)) : ℝ) =
        (totalNatWeight (restrictNat A_all Wfin) : ℝ) := by exact_mod_cast hm12_sum
    linarith
  have hn1_pos : 0 < totalNatWeight (restrictNat A_all (listToFinsetFin n W1)) := by
    have hposR : (0 : ℝ) < (totalNatWeight (restrictNat A_all (listToFinsetFin n W1)) : ℝ) := by
      linarith
    exact_mod_cast hposR
  have hn2_pos : 0 < totalNatWeight (restrictNat A_all (listToFinsetFin n W2)) := by
    have hltR : (totalNatWeight (restrictNat A_all (listToFinsetFin n W1)) : ℝ) <
        (totalNatWeight (restrictNat A_all Wfin) : ℝ) := by linarith
    have hltN : totalNatWeight (restrictNat A_all (listToFinsetFin n W1)) <
        totalNatWeight (restrictNat A_all Wfin) := by exact_mod_cast hltR
    omega
  have hW1_ne : W1 ≠ [] := by
    intro he
    rw [he, listToFinsetFin_nil, totalNatWeight_restrictNat] at hn1_pos
    simp at hn1_pos
  have hW2_ne : W2 ≠ [] := by
    intro he
    rw [he, listToFinsetFin_nil, totalNatWeight_restrictNat] at hn2_pos
    simp at hn2_pos
  have hps_eq : ps = [W1, W2] := by
    dsimp only [ps]
    have b1 : (!W1.isEmpty) = true := by
      cases hW1 : W1 with | nil => exact absurd hW1 hW1_ne | cons _ _ => rfl
    have b2 : (!W2.isEmpty) = true := by
      cases hW2 : W2 with | nil => exact absurd hW2 hW2_ne | cons _ _ => rfl
    simp [b1, b2]
  rw [hps_eq]
  refine ⟨by simp, fun P hP => ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact ⟨hW1_ne, h1nd, h1lt⟩
    · exact ⟨hW2_ne, h2nd, h2lt⟩
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton,
      forall_eq, List.Pairwise.nil, and_true]
    exact ⟨hdisj12, fun _ h => by simp at h⟩
  · simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
    exact hunion12
  · have hcut_eq : cutEdgesOfParts H [W1, W2] = cutEdges H (listToFinsetFin n W1) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_cutEdgesOfParts_iff, mem_cutEdges_iff]
        refine and_congr_right fun hadj => ?_
        have huW : u ∈ listToFinsetFin n W := ((restrictGraph_adj_iff G Wfin u v).mp hadj).1
        have hvW : v ∈ listToFinsetFin n W := ((restrictGraph_adj_iff G Wfin u v).mp hadj).2.1
        rw [← hunion12, Finset.mem_union] at huW hvW
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          not_or, not_and, ← mem_listToFinsetFin_iff (k := n)]
        have hd := Finset.disjoint_left.mp hdisj12
        tauto
    have hcard_cut : #(cutEdgesOfParts H [W1, W2]) =
        cutSize (indexedGraph W.length (edSubgraphEdges edges_all W)) Sfin := by
      rw [hcut_eq, card_cutEdges_eq_cutSize, edSubgraph_cutSize_eq hWnd hWlt, ← h1eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hcard_cut, ← add_assoc]
    rw [hm1, hm2] at hScut
    exact edPolyPot_two_way_drop hφ hm12_sum hn1_pos hn2_pos hScut

/-- Specification for Branch 3 of `edSplitCluster` (balanced scale voting + deterministic GVY ball
carving when `edHeavyVertex` returns `none`). -/
private lemma edSplitCluster_carve_branch_spec {n : ℕ} {edges_all : List (ℕ × ℕ)}
    {A_idx : List ℕ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {W : List ℕ}
    (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n)
    (hWtot_gt1 : 1 < (edSubgraphWeights A_idx W).sum)
    {L : List ℕ} (hL_len : L.length = (edSubgraphEdges edges_all W).length)
    (hL_sum : 0 < L.sum)
    (hℓ_tot : (normEdgeLen W.length (edSubgraphEdges edges_all W) L).totalLength = 1)
    (hnoHeavy : ∀ x ∈ weightSupport (natWeight (listWeight W.length (edSubgraphWeights A_idx W))),
      nodeWeightSum (natWeight (listWeight W.length (edSubgraphWeights A_idx W)))
        (ball (indexedGraph W.length (edSubgraphEdges edges_all W))
          (normEdgeLen W.length (edSubgraphEdges edges_all W) L) x
          (radiusThresh (((2 * p : ℕ) : ℝ) / (q : ℝ))
            (totalWeight (natWeight (listWeight W.length (edSubgraphWeights A_idx W)))) 0)) <
        totalWeight (natWeight (listWeight W.length (edSubgraphWeights A_idx W))) / 2) :
    let G := indexedGraph n edges_all
    let A_all := listWeight n A_idx
    let Wfin := listToFinsetFin n W
    let H := restrictGraph G Wfin
    let φ : ℝ := (p : ℝ) / (q : ℝ)
    let k := W.length
    let edges_W := edSubgraphEdges edges_all W
    let A_W := edSubgraphWeights A_idx W
    let Dmat := allPairsDist k edges_W L
    let ij := edWinningScale k Dmat A_W (2 * p) q L.sum
    let Vstar := edScaleClass k Dmat A_W (2 * p) q L.sum ij.1 ij.2
    let R_den := 2 * (2 * p) * A_W.sum * 8 ^ ij.1
    let Nnet := edPackingNet Dmat (q * L.sum) R_den Vstar
    let carved := edCarveAll k edges_W L Dmat q R_den L.sum Nnet
    let ps := ((carved.1 ++ [carved.2]).map fun P => P.map fun i => W.getD i 0).filter
      fun P => !P.isEmpty
    2 ≤ ps.length ∧
    (∀ P ∈ ps, P ≠ [] ∧ P.Nodup ∧ ∀ v ∈ P, v < n) ∧
    (ps.map (listToFinsetFin n)).Pairwise Disjoint ∧
    ((ps.map (listToFinsetFin n)).foldr (· ∪ ·) (∅ : Finset (Fin n)) = Wfin) ∧
    ((#(cutEdgesOfParts H ps) : ℝ) +
        (ps.map fun P =>
          edPolyPot φ (totalNatWeight (restrictNat A_all (listToFinsetFin n P)))).sum ≤
      edPolyPot φ (totalNatWeight (restrictNat A_all Wfin))) := by
  intro G A_all Wfin H φ k edges_W A_W Dmat ij Vstar R_den Nnet carved ps
  let G_W := indexedGraph k edges_W
  let ℓ_W := normEdgeLen k edges_W L
  let An := listWeight k A_W
  let φ' : ℝ := ((2 * p : ℕ) : ℝ) / (q : ℝ)
  let W_tot := A_W.sum
  let γ := edGammaNat W_tot
  let Lhat := edLNat W_tot
  let mW : Finset (Fin n) → ℕ := fun S => totalNatWeight (restrictNat A_all S)
  have hφ : 0 < φ := by positivity
  have hφ' : 0 < φ' := by positivity
  have hφ'_eq : φ' = 2 * φ := by dsimp only [φ', φ]; push_cast; ring
  have hvW : EdgesValid k edges_W := edSubgraphEdges_valid edges_all W
  have hAW_len : A_W.length = k := edSubgraphWeights_length A_idx W
  have hAW_pos : 0 < W_tot := Nat.lt_trans Nat.zero_lt_one hWtot_gt1
  have hAtot_eq : totalWeight (natWeight An) = (W_tot : ℝ) := totalWeight_listWeight hAW_len
  have hAtot : 0 < totalWeight (natWeight An) := by rw [hAtot_eq]; exact_mod_cast hAW_pos
  have hγ1 : (1 : ℝ) < (γ : ℝ) := by
    have := edGammaNat_ge_four W_tot; exact_mod_cast (show 1 < γ by omega)
  have hL1 : 1 ≤ Lhat := by have := edLNat_ge_three W_tot; omega
  have hL2_pos : (0 : ℝ) < (Lhat : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Lhat : ℝ) := by exact_mod_cast (show 0 < Lhat by omega)
    positivity
  have hγL : Real.logb 2 (totalWeight (natWeight An)) < (γ : ℝ) ^ Lhat := by
    rw [hAtot_eq]; exact edGammaNat_pow_edLNat_gt_logb hAW_pos
  have hwin := edWinningScale_spec hvW hAW_len hAW_pos hL_sum (by omega : 0 < 2 * p) hq hnoHeavy
  dsimp only at hwin
  obtain ⟨hi1, hiL, hj1, hjL, hVstar_mass⟩ := hwin
  have hRden_pos : 0 < R_den := by dsimp only [R_den]; positivity
  have hVstar_lt : ∀ v ∈ Vstar, v < k := fun _ hv =>
    List.mem_range.mp (List.mem_filter.mp hv).1
  have hpack := edPackingNet_spec hvW hL_sum (num := q * L.sum) hRden_pos hVstar_lt
  dsimp only at hpack
  obtain ⟨hN_nd, hN_subV, hN_lt, hN_disj, hN_cov⟩ := hpack
  have hΔ_eq : ((q * L.sum : ℕ) : ℝ) / (2 * (R_den : ℝ) * (L.sum : ℝ)) =
      radiusThresh φ' (totalWeight (natWeight An)) ij.1 := by
    rw [radiusThresh_eq, hAtot_eq]
    dsimp only [R_den, φ', W_tot]
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hAR : (0 : ℝ) < (A_W.sum : ℝ) := by exact_mod_cast hAW_pos
    have hSR : (0 : ℝ) < (L.sum : ℝ) := by exact_mod_cast hL_sum
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hpR.ne', hqR.ne', hAR.ne', hSR.ne']; ring
  have h2Δ_eq : (q : ℝ) / (R_den : ℝ) =
      2 * radiusThresh φ' (totalWeight (natWeight An)) ij.1 := by
    rw [← hΔ_eq]
    have hSR : (0 : ℝ) < (L.sum : ℝ) := by exact_mod_cast hL_sum
    have hRdR : (0 : ℝ) < (R_den : ℝ) := by exact_mod_cast hRden_pos
    simp only [Nat.cast_mul]
    field_simp [hSR.ne', hRdR.ne']
  have hVstar_fin : listToFinsetFin k Vstar = scaleClass G_W ℓ_W An φ' (γ : ℝ) ij.1 ij.2 :=
    edScaleClass_eq hvW hAW_len hL_sum (by omega : 0 < 2 * p) hq hnoHeavy ij.1 ij.2
  have hN_ne : Nnet ≠ [] := by
    have hVp : 0 < nodeWeightSum (natWeight An) (listToFinsetFin k Vstar) := by
      rw [hVstar_fin]; exact lt_of_lt_of_le (div_pos hAtot hL2_pos) hVstar_mass
    have hVne : (listToFinsetFin k Vstar).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      rw [hE, nodeWeightSum_eq_sum] at hVp; simp at hVp
    obtain ⟨w, hw⟩ := hVne
    obtain ⟨v, hvN, _⟩ := hN_cov w hw
    exact List.ne_nil_of_mem (mem_listToFinsetFin_iff.mp hvN)
  have hcarve := edCarveAll_spec hvW hL_len hL_sum hq hRden_pos hN_nd hN_ne hN_lt
  dsimp only at hcarve
  obtain ⟨hC_len, hC_pw, hC_univ, hC_biU, hC_disj, hC_diam, hC_cov, hC_cut⟩ := hcarve
  set Nfin := listToFinsetFin k Nnet
  set clusterOf : Fin k → Finset (Fin k) := fun v =>
    listToFinsetFin k (carved.1.getD (Nnet.idxOf v.1) [])
  have hNfin_ne : Nfin.Nonempty := by
    rcases List.exists_mem_of_ne_nil Nnet hN_ne with ⟨v, hv⟩
    exact ⟨⟨v, hN_lt v hv⟩, mem_listToFinsetFin_iff.mpr hv⟩
  have hN_props : ∀ v ∈ Nfin,
      v ∈ weightSupport (natWeight An) ∧
      radiusScale G_W ℓ_W An φ' (γ : ℝ) v = ij.1 ∧
      massScale G_W ℓ_W An φ' (γ : ℝ) v = ij.2 := by
    intro v hv
    have hvV : v ∈ listToFinsetFin k Vstar :=
      mem_listToFinsetFin_iff.mpr (hN_subV v.1 (mem_listToFinsetFin_iff.mp hv))
    rw [hVstar_fin, mem_scaleClass_iff] at hvV
    exact hvV
  -- Apply Lemmas 3.7, 3.8, 3.9!
  have hclust_cut : ∑ v ∈ Nfin, (cutSize G_W (clusterOf v) : ℝ) ≤
      16 * φ' * (8 : ℝ) ^ Lhat * (γ : ℝ) ^ 2 * totalWeight (natWeight An) *
        Real.logb 2 (totalWeight (natWeight An) /
          massThresh (totalWeight (natWeight An)) (γ : ℝ) ((ij.2 : ℤ) - 2)) := by
    refine lem_cluster_cut G_W ℓ_W An hφ' hγ1 hℓ_tot.le hiL hAtot hNfin_ne ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv_s, hv_i, hv_j⟩ := hN_props v hv
      have hs := prop_bound_size G_W ℓ_W An hφ' hL1 hγL hv_s (hnoHeavy v hv_s)
      rw [hv_i, hv_j] at hs; exact hs.2.2.1
    · intro u hu v hv huv
      have := hN_disj u hu v hv huv
      rwa [hΔ_eq] at this
    · rwa [h2Δ_eq] at hC_cut
  have hclust_size : ∀ v ∈ Nfin,
      nodeWeightSum (natWeight An) (clusterOf v) ≤
        massThresh (totalWeight (natWeight An)) (γ : ℝ) ((ij.2 : ℤ) - 2) := by
    intro v hv
    obtain ⟨hv_s, hv_i, hv_j⟩ := hN_props v hv
    have hr := prop_bound_radius G_W ℓ_W An hγ1 hγL hv_s (hnoHeavy v hv_s)
    have hs := prop_bound_size G_W ℓ_W An hφ' hL1 hγL hv_s (hnoHeavy v hv_s)
    rw [hv_i] at hr hs; rw [hv_j] at hs
    have hpos_b : 0 < nodeWeightSum (natWeight An)
        (ball G_W ℓ_W v (radiusThresh φ' (totalWeight (natWeight An)) ij.1)) :=
      lt_of_lt_of_le zero_lt_one (ball_mass_ge_one_of_mem_supp hv_s _)
    have hdiam_v := hC_diam v hv
    rw [h2Δ_eq] at hdiam_v
    exact lem_bound_size_cluster G_W ℓ_W An hφ' hγ1 hi1 hAtot hdiam_v hpos_b hr.2.2 hs.2.2.2
  have hbal : totalWeight (natWeight An) / (Lhat : ℝ) ^ 2 ≤
      nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) := by
    refine lem_balanced_enough (φ := φ') (iStar := ij.1) G_W ℓ_W An hVstar_mass ?_ ?_
    · intro w hw
      have hw' : w ∈ listToFinsetFin k Vstar := by rwa [hVstar_fin]
      obtain ⟨v, hvN, hwb⟩ := hN_cov w hw'
      rw [hΔ_eq] at hwb
      exact ⟨v, hvN, hwb⟩
    · intro v hvN
      have hc := hC_cov v hvN
      rwa [h2Δ_eq] at hc
  -- Bridge carved lists `(carved.1 ++ [carved.2])` to ambient `ps`.
  set rawLoc : List (List ℕ) := carved.1 ++ [carved.2]
  set mapped : List (List ℕ) := rawLoc.map fun P => P.map fun i => W.getD i 0
  have hcons := edCarveAll_conservation k edges_W L Dmat q R_den L.sum Nnet
  dsimp only at hcons
  obtain ⟨_, hRem_nd, hRem_lt, hCs_wf, _⟩ := hcons
  have hraw_wf : ∀ Q ∈ rawLoc, Q.Nodup ∧ ∀ i ∈ Q, i < k := by
    intro Q hQ
    rcases List.mem_append.mp hQ with h1 | h2
    · exact hCs_wf Q h1
    · rw [List.mem_singleton] at h2; subst h2; exact ⟨hRem_nd, hRem_lt⟩
  have hmap_nd : ∀ Q ∈ rawLoc, (Q.map fun i => W.getD i 0).Nodup := by
    intro Q hQ
    obtain ⟨hQnd, hQlt⟩ := hraw_wf Q hQ
    rw [List.nodup_map_iff_inj_on hQnd]
    intro i hi j hj heq
    rw [List.getD_eq_getElem W 0 (hQlt i hi), List.getD_eq_getElem W 0 (hQlt j hj)] at heq
    exact (List.Nodup.getElem_inj_iff hWnd).mp heq
  have hmap_fin : ∀ Q ∈ rawLoc,
      listToFinsetFin n (Q.map fun i => W.getD i 0) =
        (listToFinsetFin k Q).image (embedW hWlt) := fun Q hQ =>
    listToFinsetFin_map_embedW hWlt (hraw_wf Q hQ).2
  have hps_wf : ∀ P ∈ ps, P ≠ [] ∧ P.Nodup ∧ ∀ v ∈ P, v < n := by
    intro P hP
    have hf := List.mem_filter.mp hP
    rcases List.mem_map.mp hf.1 with ⟨Q, hQ, rfl⟩
    refine ⟨by cases hm : Q.map (fun i => W.getD i 0) with
        | nil => rw [hm] at hf; simp at hf
        | cons _ _ => simp,
      hmap_nd Q hQ, fun v hv => ?_⟩
    rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
    have hilt := (hraw_wf Q hQ).2 i hi
    rw [List.getD_eq_getElem W 0 hilt]
    exact hWlt _ (List.getElem_mem hilt)
  have hmapped_eq : mapped.map (listToFinsetFin n) =
      (rawLoc.map (listToFinsetFin k)).map (Finset.image (embedW hWlt)) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro Q hQ
    simp only [Function.comp_apply, hmap_fin Q hQ]
  have hraw_pw : (rawLoc.map (listToFinsetFin k)).Pairwise Disjoint := by
    dsimp only [rawLoc]; rw [List.map_append, List.map_singleton]; exact hC_pw
  have hps_pw : (ps.map (listToFinsetFin n)).Pairwise Disjoint := by
    have hmapped_pw : (mapped.map (listToFinsetFin n)).Pairwise Disjoint := by
      rw [hmapped_eq, List.pairwise_map]
      exact hraw_pw.imp fun h => disjoint_image_embedW hWnd hWlt h
    exact hmapped_pw.sublist (List.filter_sublist.map _)
  have hfoldr_filter_ne : ∀ (ls : List (List ℕ)),
      ((ls.filter fun P => !P.isEmpty).map (listToFinsetFin n)).foldr (· ∪ ·)
        (∅ : Finset (Fin n)) =
      (ls.map (listToFinsetFin n)).foldr (· ∪ ·) (∅ : Finset (Fin n)) := by
    intro ls; induction ls with
    | nil => simp
    | cons P rest ih =>
      cases P with
      | nil => simp [listToFinsetFin_nil, ih]
      | cons x xs => simp [ih]
  have hps_union : (ps.map (listToFinsetFin n)).foldr (· ∪ ·) (∅ : Finset (Fin n)) = Wfin := by
    rw [hfoldr_filter_ne]
    have hfoldr_img : ∀ (ls : List (Finset (Fin k))),
        (ls.map (Finset.image (embedW hWlt))).foldr (· ∪ ·) (∅ : Finset (Fin n)) =
          (ls.foldr (· ∪ ·) (∅ : Finset (Fin k))).image (embedW hWlt) := by
      intro ls; induction ls with
      | nil => simp
      | cons A t ih => simp [ih, Finset.image_union]
    rw [hmapped_eq, hfoldr_img]
    have hraw_u : (rawLoc.map (listToFinsetFin k)).foldr (· ∪ ·) (∅ : Finset (Fin k)) =
        Finset.univ := by
      dsimp only [rawLoc]
      rw [List.map_append, List.map_singleton, foldr_union_append, List.foldr_cons,
        List.foldr_nil, Finset.union_empty]
      exact hC_univ
    rw [hraw_u]
    exact embedW_image_univ hWlt
  -- Potential arithmetic (mirrors `AlgorithmAnalysis.lean` balanced case).
  let a_lim : ℝ := massThresh (W_tot : ℝ) (γ : ℝ) ((ij.2 : ℤ) - 2)
  have ha_lt_W : a_lim < (W_tot : ℝ) := by
    have ha_eq : a_lim = (W_tot : ℝ) / (2 : ℝ) ^ ((γ : ℝ) ^ ((ij.2 : ℤ) - 2)) :=
      massThresh_eq ..
    rw [ha_eq]
    have hpos_exp : (0 : ℝ) < (γ : ℝ) ^ ((ij.2 : ℤ) - 2) :=
      zpow_pos (lt_trans zero_lt_one hγ1) _
    have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ ((γ : ℝ) ^ ((ij.2 : ℤ) - 2)) := by
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
        _ < (2 : ℝ) ^ ((γ : ℝ) ^ ((ij.2 : ℤ) - 2)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hpos_exp
    rw [div_lt_iff₀ (lt_trans zero_lt_one h2gt1)]
    have hWR : (0 : ℝ) < (W_tot : ℝ) := by exact_mod_cast hAW_pos
    exact (lt_mul_iff_one_lt_right hWR).mpr h2gt1
  have hVclust_ge : (W_tot : ℝ) / (Lhat : ℝ) ^ 2 ≤
      nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) := by
    have h := hbal; rw [hAtot_eq] at h; exact h
  have hsum_clust : ∑ v ∈ Nfin, nodeWeightSum (natWeight An) (clusterOf v) =
      nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) := by
    simp_rw [nodeWeightSum_eq_sum]
    exact (Finset.sum_biUnion fun u hu v hv huv => hC_disj u hu v hv huv).symm
  have hVclust_pos : 0 < nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hAW_pos) hL2_pos) hVclust_ge
  have ha_ge1 : (1 : ℝ) ≤ a_lim := by
    obtain ⟨v0, hv0N, hv0_pos⟩ :
        ∃ v0 ∈ Nfin, 0 < nodeWeightSum (natWeight An) (clusterOf v0) := by
      by_contra hnone
      push Not at hnone
      have hz : ∑ v ∈ Nfin, nodeWeightSum (natWeight An) (clusterOf v) = 0 :=
        Finset.sum_eq_zero fun v hv =>
          le_antisymm (hnone v hv) (nodeWeightSum_nonneg (natWeight_nonneg _) _)
      exact (ne_of_gt hVclust_pos) (hsum_clust.symm.trans hz)
    have hnat_pos : 0 < ∑ x ∈ clusterOf v0, An x := by
      rw [nodeWeightSum_natWeight] at hv0_pos; exact_mod_cast hv0_pos
    have h1 : (1 : ℝ) ≤ nodeWeightSum (natWeight An) (clusterOf v0) := by
      rw [nodeWeightSum_natWeight]; exact_mod_cast hnat_pos
    have hle := hclust_size v0 hv0N
    rw [hAtot_eq] at hle
    exact h1.trans hle
  have hdisj_UR : Disjoint (Nfin.biUnion clusterOf) (listToFinsetFin k carved.2) := by
    rw [hC_biU, Finset.disjoint_left]
    intro x hx1 hx2
    have hp := (List.pairwise_append.mp hC_pw).2.2
    obtain ⟨S, hS, hxS⟩ := mem_foldr_union_iff.mp hx1
    exact Finset.disjoint_left.mp (hp S hS _ (List.mem_singleton_self _)) hxS hx2
  have hsum_UR : nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) +
      nodeWeightSum (natWeight An) (listToFinsetFin k carved.2) = (W_tot : ℝ) := by
    rw [nodeWeightSum_eq_sum, nodeWeightSum_eq_sum, ← Finset.sum_union hdisj_UR,
      hC_biU, hC_univ, ← totalWeight_eq_sum, hAtot_eq]
  have hpiece_lt_W : ∀ P ∈ ps, mW (listToFinsetFin n P) < W_tot := by
    intro P hP
    rcases List.mem_map.mp (List.mem_filter.mp hP).1 with ⟨Q, hQ, rfl⟩
    have hm : (mW (listToFinsetFin n (Q.map fun i => W.getD i 0)) : ℝ) =
        nodeWeightSum (natWeight An) (listToFinsetFin k Q) := by
      rw [hmap_fin Q hQ]; exact mass_image_embedW hWnd hWlt _
    rcases List.mem_append.mp hQ with hQc | hQr
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hQc
      have hidxN : idx < Nnet.length := hC_len ▸ hidx
      let v : Fin k := ⟨Nnet[idx]'hidxN, hN_lt _ (List.getElem_mem hidxN)⟩
      have hvN : v ∈ Nfin := mem_listToFinsetFin_iff.mpr (List.getElem_mem hidxN)
      have hcl : clusterOf v = listToFinsetFin k (carved.1[idx]'hidx) := by
        dsimp only [clusterOf]
        rw [List.Nodup.idxOf_getElem hN_nd idx hidxN, List.getD_eq_getElem _ _ hidx]
      have hle := hclust_size v hvN
      rw [hcl, hAtot_eq] at hle
      have hltR : (mW (listToFinsetFin n ((carved.1[idx]'hidx).map fun i => W.getD i 0)) : ℝ) <
          (W_tot : ℝ) := by rw [hm]; exact lt_of_le_of_lt hle ha_lt_W
      exact_mod_cast hltR
    · rw [List.mem_singleton] at hQr; subst hQr
      have hltR : (mW (listToFinsetFin n (carved.2.map fun i => W.getD i 0)) : ℝ) <
          (W_tot : ℝ) := by rw [hm]; linarith only [hsum_UR, hVclust_pos]
      exact_mod_cast hltR
  have hps_len2 : 2 ≤ ps.length := by
    cases hps : ps with
    | nil =>
      rw [hps] at hps_union
      have hWemp : listToFinsetFin n W = ∅ := hps_union.symm
      have : W_tot = 0 := by
        dsimp only [W_tot]; rw [edSubgraphWeights_sum_eq hWnd hWlt, hWemp,
          totalNatWeight_restrictNat]; simp
      omega
    | cons P rest =>
      cases rest with
      | nil =>
        rw [hps] at hps_union
        have hPW : listToFinsetFin n P = Wfin := by simpa using hps_union
        have hlt := hpiece_lt_W P (by rw [hps]; exact List.mem_cons_self ..)
        dsimp only [mW] at hlt
        rw [hPW, ← edSubgraphWeights_sum_eq hWnd hWlt] at hlt
        exact absurd hlt (lt_irrefl _)
      | cons Q rest' => simp
  -- Bound `#(cutEdgesOfParts H ps) ≤ ∑ v ∈ Nfin, cutSize G_W (clusterOf v)`.
  have hcut_sub : cutEdgesOfParts H ps ⊆
      Nfin.biUnion fun v => cutEdges H ((clusterOf v).image (embedW hWlt)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_cutEdgesOfParts_iff] at he
      rcases he with ⟨hadjH, hnot_same⟩
      have huW : u ∈ Wfin := ((restrictGraph_adj_iff G Wfin u v).mp hadjH).1
      have hvW : v ∈ Wfin := ((restrictGraph_adj_iff G Wfin u v).mp hadjH).2.1
      obtain ⟨Su, hSu, huSu⟩ := mem_foldr_union_iff.mp (hps_union ▸ huW)
      obtain ⟨Sv, hSv, hvSv⟩ := mem_foldr_union_iff.mp (hps_union ▸ hvW)
      rcases List.mem_map.mp hSu with ⟨Pu, hPu, rfl⟩
      rcases List.mem_map.mp hSv with ⟨Pv, hPv, rfl⟩
      rcases List.mem_map.mp (List.mem_filter.mp hPu).1 with ⟨Qu, hQu, rfl⟩
      rcases List.mem_map.mp (List.mem_filter.mp hPv).1 with ⟨Qv, hQv, rfl⟩
      have hne_Q : Qu ≠ Qv := by
        intro heq; subst heq
        exact hnot_same ⟨_, hPu, mem_listToFinsetFin_iff.mp huSu,
          mem_listToFinsetFin_iff.mp hvSv⟩
      have hcases : Qu ∈ carved.1 ∨ Qv ∈ carved.1 := by
        rcases List.mem_append.mp hQu with h1 | h1
        · exact Or.inl h1
        · rcases List.mem_append.mp hQv with h2 | h2
          · exact Or.inr h2
          · rw [List.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne_Q
      rcases hcases with hQu1 | hQv1
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hQu1
        have hidxN : idx < Nnet.length := hC_len ▸ hidx
        let w : Fin k := ⟨Nnet[idx]'hidxN, hN_lt _ (List.getElem_mem hidxN)⟩
        have hwN : w ∈ Nfin := mem_listToFinsetFin_iff.mpr (List.getElem_mem hidxN)
        have hcl : clusterOf w = listToFinsetFin k (carved.1[idx]'hidx) := by
          dsimp only [clusterOf]
          rw [List.Nodup.idxOf_getElem hN_nd idx hidxN, List.getD_eq_getElem _ _ hidx]
        refine Finset.mem_biUnion.mpr ⟨w, hwN, ?_⟩
        rw [mem_cutEdges_iff, hcl, ← hmap_fin _ hQu]
        refine ⟨hadjH, Or.inl ⟨huSu, fun hvQu => hnot_same ⟨_, hPu,
          mem_listToFinsetFin_iff.mp huSu, mem_listToFinsetFin_iff.mp hvQu⟩⟩⟩
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hQv1
        have hidxN : idx < Nnet.length := hC_len ▸ hidx
        let w : Fin k := ⟨Nnet[idx]'hidxN, hN_lt _ (List.getElem_mem hidxN)⟩
        have hwN : w ∈ Nfin := mem_listToFinsetFin_iff.mpr (List.getElem_mem hidxN)
        have hcl : clusterOf w = listToFinsetFin k (carved.1[idx]'hidx) := by
          dsimp only [clusterOf]
          rw [List.Nodup.idxOf_getElem hN_nd idx hidxN, List.getD_eq_getElem _ _ hidx]
        refine Finset.mem_biUnion.mpr ⟨w, hwN, ?_⟩
        rw [mem_cutEdges_iff, hcl, ← hmap_fin _ hQv]
        refine ⟨hadjH, Or.inr ⟨hvSv, fun huQv => hnot_same ⟨_, hPv,
          mem_listToFinsetFin_iff.mp huQv, mem_listToFinsetFin_iff.mp hvSv⟩⟩⟩
  have hcard_cut : (#(cutEdgesOfParts H ps) : ℝ) ≤
      ∑ v ∈ Nfin, (cutSize G_W (clusterOf v) : ℝ) := by
    have h1 : #(cutEdgesOfParts H ps) ≤
        ∑ v ∈ Nfin, #(cutEdges H ((clusterOf v).image (embedW hWlt))) :=
      (Finset.card_le_card hcut_sub).trans Finset.card_biUnion_le
    have h2 : ∑ v ∈ Nfin, #(cutEdges H ((clusterOf v).image (embedW hWlt))) =
        ∑ v ∈ Nfin, cutSize G_W (clusterOf v) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [card_cutEdges_eq_cutSize, edSubgraph_cutSize_eq hWnd hWlt]
    rw [h2] at h1
    exact_mod_cast h1
  have hpot_filter : (ps.map fun P => edPolyPot φ (mW (listToFinsetFin n P))).sum =
      (mapped.map fun P => edPolyPot φ (mW (listToFinsetFin n P))).sum := by
    have haux : ∀ ls : List (List ℕ),
        ((ls.filter fun P => !P.isEmpty).map fun P =>
          edPolyPot φ (mW (listToFinsetFin n P))).sum =
        (ls.map fun P => edPolyPot φ (mW (listToFinsetFin n P))).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons P rest ih =>
        cases P with
        | nil =>
          have h0 : edPolyPot φ (mW (listToFinsetFin n [])) = 0 := by
            have hm0 : mW (listToFinsetFin n []) = 0 := by
              dsimp only [mW]; rw [listToFinsetFin_nil, totalNatWeight_restrictNat]; simp
            rw [hm0, edPolyPot_eq]; simp
          simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons, h0, zero_add]
          exact ih
        | cons x xs =>
          simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
            List.map_cons, List.sum_cons, ih]
    exact haux mapped
  have hpot_mapped : (mapped.map fun P => edPolyPot φ (mW (listToFinsetFin n P))).sum =
      (∑ v ∈ Nfin, edPolyPot φ (mW ((clusterOf v).image (embedW hWlt)))) +
        edPolyPot φ (mW ((listToFinsetFin k carved.2).image (embedW hWlt))) := by
    dsimp only [mapped, rawLoc]
    rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    congr 1
    · have hlist_eq : ((carved.1.map fun Q => Q.map fun i => W.getD i 0).map fun P =>
          edPolyPot φ (mW (listToFinsetFin n P))).sum =
        ∑ i : Fin Nnet.length,
          edPolyPot φ (mW ((listToFinsetFin k (carved.1.getD i.1 [])).image (embedW hWlt))) := by
        rw [← List.sum_ofFn, List.map_map]
        congr 1
        apply List.ext_getElem (by rw [List.length_map, List.length_ofFn]; exact hC_len)
        intro i hi _
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
        have hi' : i < carved.1.length := by rw [List.length_map] at hi; exact hi
        have hQmem : carved.1[i]'hi' ∈ rawLoc := List.mem_append_left _ (List.getElem_mem hi')
        rw [hmap_fin _ hQmem, List.getD_eq_getElem _ _ hi']
      rw [hlist_eq]
      symm
      refine Finset.sum_bij
        (fun v hvN => ⟨Nnet.idxOf v.1,
          List.idxOf_lt_length_of_mem (mem_listToFinsetFin_iff.mp hvN)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => by
          have h1 := List.getElem_idxOf
            (List.idxOf_lt_length_of_mem (mem_listToFinsetFin_iff.mp ha))
          have h2 := List.getElem_idxOf
            (List.idxOf_lt_length_of_mem (mem_listToFinsetFin_iff.mp hb))
          exact Fin.ext (by rw [← h1, ← h2]; congr 1; exact congrArg Fin.val heq))
        (fun i _ =>
          ⟨⟨Nnet[i.1]'i.2, hN_lt _ (List.getElem_mem i.2)⟩,
            mem_listToFinsetFin_iff.mpr (List.getElem_mem i.2),
            Fin.ext (List.Nodup.idxOf_getElem hN_nd i.1 i.2)⟩)
        (fun _ _ => rfl)
    · rw [hmap_fin carved.2 (by simp [rawLoc])]
  refine ⟨hps_len2, hps_wf, hps_pw, hps_union, ?_⟩
  change (#(cutEdgesOfParts H ps) : ℝ) +
      (ps.map fun P => edPolyPot φ (mW (listToFinsetFin n P))).sum ≤ edPolyPot φ (mW Wfin)
  rw [hpot_filter, hpot_mapped]
  have hmW_W : mW Wfin = W_tot := (edSubgraphWeights_sum_eq hWnd hWlt).symm
  rw [hmW_W]
  have hnot1 : ¬(W_tot ≤ 1) := not_le.mpr hWtot_gt1
  rw [edPolyPot_eq φ W_tot]
  simp only [hnot1, ↓reduceIte]
  have htop_bound : (#(cutEdgesOfParts H ps) : ℝ) ≤
      φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) *
        Real.logb 2 ((W_tot : ℝ) / a_lim) := by
    have hW_le : (W_tot : ℝ) ≤
        (Lhat : ℝ) ^ 2 * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) := by
      have h := (div_le_iff₀ hL2_pos).mp hVclust_ge
      rwa [mul_comm] at h
    have hlog_nn : 0 ≤ Real.logb 2 ((W_tot : ℝ) / a_lim) := by
      apply Real.logb_nonneg (by norm_num)
      rw [one_le_div (lt_of_lt_of_le zero_lt_one ha_ge1)]; exact ha_lt_W.le
    have hcut' : ∑ v ∈ Nfin, (cutSize G_W (clusterOf v) : ℝ) ≤
        16 * (2 * φ) * (8 : ℝ) ^ Lhat * (γ : ℝ) ^ 2 * (W_tot : ℝ) *
          Real.logb 2 ((W_tot : ℝ) / a_lim) := by
      have h := hclust_cut; rw [hAtot_eq, hφ'_eq] at h; exact h
    calc (#(cutEdgesOfParts H ps) : ℝ)
        ≤ ∑ v ∈ Nfin, (cutSize G_W (clusterOf v) : ℝ) := hcard_cut
      _ ≤ 16 * (2 * φ) * (8 : ℝ) ^ Lhat * (γ : ℝ) ^ 2 * (W_tot : ℝ) *
            Real.logb 2 ((W_tot : ℝ) / a_lim) := hcut'
      _ ≤ 16 * (2 * φ) * (8 : ℝ) ^ Lhat * (γ : ℝ) ^ 2 *
            ((Lhat : ℝ) ^ 2 * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf)) *
            Real.logb 2 ((W_tot : ℝ) / a_lim) := by gcongr
      _ = φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) *
            Real.logb 2 ((W_tot : ℝ) / a_lim) := by
          rw [edBetaPoly_eq, edBeta_eq]; ring
  have hclust_pot :
      ∑ v ∈ Nfin, edPolyPot φ (mW ((clusterOf v).image (embedW hWlt))) ≤
        φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) *
          Real.logb 2 a_lim := by
    have hterm : ∀ v ∈ Nfin,
        edPolyPot φ (mW ((clusterOf v).image (embedW hWlt))) ≤
          φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (clusterOf v) *
            Real.logb 2 a_lim := by
      intro v hv
      have hm_eq : (mW ((clusterOf v).image (embedW hWlt)) : ℝ) =
          nodeWeightSum (natWeight An) (clusterOf v) := mass_image_embedW hWnd hWlt (clusterOf v)
      have hle_a : (mW ((clusterOf v).image (embedW hWlt)) : ℝ) ≤ a_lim := by
        have h := hclust_size v hv; rw [hAtot_eq] at h; rw [hm_eq]; exact h
      have hle_W : mW ((clusterOf v).image (embedW hWlt)) ≤ W_tot := by
        exact_mod_cast (hle_a.trans ha_lt_W.le)
      rw [← hm_eq]
      exact edPolyPot_le hφ hle_W hle_a ha_ge1
    calc ∑ v ∈ Nfin, edPolyPot φ (mW ((clusterOf v).image (embedW hWlt)))
        ≤ ∑ v ∈ Nfin, φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (clusterOf v) *
            Real.logb 2 a_lim := Finset.sum_le_sum hterm
      _ = φ * edBetaPoly W_tot * (∑ v ∈ Nfin, nodeWeightSum (natWeight An) (clusterOf v)) *
            Real.logb 2 a_lim := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) *
            Real.logb 2 a_lim := by rw [hsum_clust]
  have hrem_pot :
      edPolyPot φ (mW ((listToFinsetFin k carved.2).image (embedW hWlt))) ≤
        φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (listToFinsetFin k carved.2) *
          Real.logb 2 (W_tot : ℝ) := by
    have hsub : (listToFinsetFin k carved.2).image (embedW hWlt) ⊆ Wfin := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact embedW_mem hWlt i
    have hm_eq : (mW ((listToFinsetFin k carved.2).image (embedW hWlt)) : ℝ) =
        nodeWeightSum (natWeight An) (listToFinsetFin k carved.2) := mass_image_embedW hWnd hWlt _
    have hle_W : mW ((listToFinsetFin k carved.2).image (embedW hWlt)) ≤ W_tot := by
      rw [← hmW_W]
      dsimp only [mW]
      rw [totalNatWeight_restrictNat, totalNatWeight_restrictNat]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    rw [← hm_eq]
    exact edPolyPot_le hφ hle_W (by exact_mod_cast hle_W)
      (by exact_mod_cast (show 1 ≤ W_tot by omega))
  have hlog_add : Real.logb 2 ((W_tot : ℝ) / a_lim) + Real.logb 2 a_lim =
      Real.logb 2 (W_tot : ℝ) := by
    have hWne : (W_tot : ℝ) ≠ 0 := by exact_mod_cast hAW_pos.ne'
    have hane : a_lim ≠ 0 := (lt_of_lt_of_le zero_lt_one ha_ge1).ne'
    rw [Real.logb_div hWne hane]; ring
  have htel :
      φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) *
          Real.logb 2 ((W_tot : ℝ) / a_lim) +
        (φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) *
            Real.logb 2 a_lim +
          φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (listToFinsetFin k carved.2) *
            Real.logb 2 (W_tot : ℝ)) =
      φ * edBetaPoly W_tot * (W_tot : ℝ) * Real.logb 2 (W_tot : ℝ) := by
    have h1 :
        φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) *
            Real.logb 2 ((W_tot : ℝ) / a_lim) +
          φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) *
            Real.logb 2 a_lim =
        φ * edBetaPoly W_tot * nodeWeightSum (natWeight An) (Nfin.biUnion clusterOf) *
            Real.logb 2 (W_tot : ℝ) := by
      rw [← mul_add, hlog_add]
    rw [← add_assoc, h1, ← add_mul, ← mul_add, hsum_UR]
  exact (add_le_add htop_bound (add_le_add hclust_pot hrem_pot)).trans_eq htel

theorem edSplitCluster_some_spec {n : ℕ} {edges_all : List (ℕ × ℕ)} {A_idx : List ℕ}
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {W : List ℕ} (hWnd : W.Nodup) (hWlt : ∀ v ∈ W, v < n)
    {pieces : List (List ℕ)} (hsome : edSplitCluster edges_all A_idx p q W = some pieces) :
    let G := indexedGraph n edges_all
    let A_all := listWeight n A_idx
    let Wfin := listToFinsetFin n W
    let φ : ℝ := (p : ℝ) / (q : ℝ)
    let newCut := cutEdgesOfParts (restrictGraph G Wfin) pieces
    2 ≤ pieces.length ∧
    (∀ P ∈ pieces, P ≠ [] ∧ P.Nodup ∧ ∀ v ∈ P, v < n) ∧
    (pieces.map (listToFinsetFin n)).Pairwise Disjoint ∧
    ((pieces.map (listToFinsetFin n)).foldr (· ∪ ·) (∅ : Finset (Fin n)) = Wfin) ∧
    ((#newCut : ℝ) +
        (pieces.map fun P =>
          edPolyPot φ (totalNatWeight (restrictNat A_all (listToFinsetFin n P)))).sum ≤
      edPolyPot φ (totalNatWeight (restrictNat A_all Wfin))) := by
  let φ : ℝ := (p : ℝ) / (q : ℝ)
  have hφ : 0 < φ := by positivity
  rw [edSplitCluster_eq_ite] at hsome
  dsimp only at hsome
  by_cases hle1 : decide ((edSubgraphWeights A_idx W).sum ≤ 1) = true
  · simp only [hle1, ↓reduceIte] at hsome; cases hsome
  · simp only [hle1, Bool.false_eq_true, ↓reduceIte] at hsome
    have hWtot_gt1 : 1 < (edSubgraphWeights A_idx W).sum := by
      simp only [decide_eq_true_eq, not_le] at hle1; exact hle1
    set k := W.length
    set edges_W := edSubgraphEdges edges_all W
    set A_W := edSubgraphWeights A_idx W
    have hvW : EdgesValid k edges_W := edSubgraphEdges_valid edges_all W
    have hAW_len : A_W.length = k := edSubgraphWeights_length A_idx W
    have hAW_pos : 0 < A_W.sum := by omega
    have hex_pos : ∃ u : Fin k, 0 < A_W.getD u.1 0 := by
      by_contra hall
      push Not at hall
      have hsum0 : A_W.sum = 0 := by
        have h := totalWeight_listWeight (k := k) hAW_len
        rw [totalWeight_eq_sum] at h
        have hz : (∑ u : Fin k, natWeight (listWeight k A_W) u) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            rw [natWeight_apply, listWeight_apply, Nat.eq_zero_of_le_zero (hall u)]; simp
        rw [hz] at h
        exact_mod_cast h.symm
      omega
    set u0 := ((List.range k).filter fun u => decide (0 < A_W.getD u 0)).headD 0
    have hu0_mem : u0 ∈ (List.range k).filter fun u => decide (0 < A_W.getD u 0) := by
      rcases hex_pos with ⟨u1, hu1⟩
      have hne : ((List.range k).filter fun u => decide (0 < A_W.getD u 0)) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr u1.2, decide_eq_true hu1⟩)
      cases hf : (List.range k).filter fun u => decide (0 < A_W.getD u 0) with
      | nil => exact absurd hf hne
      | cons a t => dsimp only [u0]; rw [hf]; exact List.mem_cons_self ..
    have hu0_lt : u0 < k := List.mem_range.mp (List.mem_filter.mp hu0_mem).1
    have hu0_pos : 0 < A_W.getD u0 0 := of_decide_eq_true (List.mem_filter.mp hu0_mem).2
    set comp := reachComponent k edges_W u0
    by_cases hdis : ((List.range k).any fun v =>
        decide (0 < A_W.getD v 0) && !edListMem comp v) = true
    · -- Branch 1: disconnected positive-weight component (0 cut edges).
      simp only [hdis, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      set Sfin : Finset (Fin k) := Finset.univ.filter fun i => edListMem comp i.1 = true
      have hSfin_eq : Sfin = listToFinsetFin k comp := by
        ext i; rw [mem_listToFinsetFin_iff]; simp [Sfin, edListMem_iff]
      have hSpos : 0 < nodeWeightSum (natWeight (listWeight k A_W)) Sfin := by
        have hmem : (⟨u0, hu0_lt⟩ : Fin k) ∈ Sfin := by
          rw [hSfin_eq, mem_listToFinsetFin_iff,
            mem_reachComponent_iff hvW ⟨u0, hu0_lt⟩ ⟨u0, hu0_lt⟩]
        rw [nodeWeightSum_eq_sum]
        have hle := Finset.single_le_sum (f := natWeight (listWeight k A_W))
          (fun _ _ => natWeight_nonneg _ _) hmem
        rw [natWeight_apply, listWeight_apply] at hle
        have : (0 : ℝ) < (A_W.getD u0 0 : ℝ) := by exact_mod_cast hu0_pos
        linarith
      have hSlt : nodeWeightSum (natWeight (listWeight k A_W)) Sfin <
          totalWeight (natWeight (listWeight k A_W)) := by
        rcases List.any_eq_true.mp hdis with ⟨v1, hv1r, hv1p⟩
        have hv1lt : v1 < k := List.mem_range.mp hv1r
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          edListMem_false_iff] at hv1p
        have hv1c : (⟨v1, hv1lt⟩ : Fin k) ∈ Sfinᶜ := by
          rw [Finset.mem_compl, hSfin_eq, mem_listToFinsetFin_iff]; exact hv1p.2
        have hle := Finset.single_le_sum (f := natWeight (listWeight k A_W))
          (fun _ _ => natWeight_nonneg _ _) hv1c
        rw [← nodeWeightSum_eq_sum, natWeight_apply, listWeight_apply] at hle
        have hadd := nodeWeightSum_add_compl (natWeight (listWeight k A_W)) Sfin
        have : (0 : ℝ) < (A_W.getD v1 0 : ℝ) := by exact_mod_cast hv1p.1
        linarith
      have hcut0 : cutSize (indexedGraph k edges_W) Sfin = 0 := by
        rw [cutSize_eq_card_interedges, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro ⟨a, b⟩ hab
        rw [SimpleGraph.mem_interedges_iff, Finset.mem_compl, hSfin_eq,
          mem_listToFinsetFin_iff, mem_listToFinsetFin_iff,
          mem_reachComponent_iff hvW ⟨u0, hu0_lt⟩ a,
          mem_reachComponent_iff hvW ⟨u0, hu0_lt⟩ b] at hab
        exact hab.2.1 (hab.1.trans hab.2.2.reachable)
      refine edSplitCluster_two_branch_spec hp hq hWnd hWlt (edListMem comp) hSpos hSlt ?_
      rw [hcut0, Nat.cast_zero]
      exact mul_nonneg (by positivity)
        (le_min (nodeWeightSum_nonneg (natWeight_nonneg _) _)
          (nodeWeightSum_nonneg (natWeight_nonneg _) _))
    · simp only [hdis, Bool.false_eq_true, ↓reduceIte] at hsome
      have hreach : ∀ u v : Fin k, 0 < A_W.getD u.1 0 → 0 < A_W.getD v.1 0 →
          (indexedGraph k edges_W).Reachable u v := by
        have hto_u0 : ∀ v : Fin k, 0 < A_W.getD v.1 0 →
            (indexedGraph k edges_W).Reachable ⟨u0, hu0_lt⟩ v := by
          intro v hv_pos
          have hmem_comp : v.1 ∈ comp := by
            by_contra hnot
            apply hdis
            rw [List.any_eq_true]
            exact ⟨v.1, List.mem_range.mpr v.2, by
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                edListMem_false_iff]
              exact ⟨hv_pos, hnot⟩⟩
          exact (mem_reachComponent_iff hvW ⟨u0, hu0_lt⟩ v).mp hmem_comp
        intro u v hu hv
        exact (hto_u0 u hu).symm.trans (hto_u0 v hv)
      cases hmwu : mwuConcurrentFlow k edges_W A_W (2 * p) q with
      | none => rw [hmwu] at hsome; cases hsome
      | some L =>
        rw [hmwu] at hsome
        dsimp only at hsome
        obtain ⟨hL_len, hL_sum, _, hℓ_tot, hdual⟩ :=
          mwuConcurrentFlow_some_spec hvW hAW_len (by omega : 0 < 2 * p) hq hAW_pos hreach hmwu
        have hφ'_eq : ((2 * p : ℕ) : ℝ) / (q : ℝ) = 2 * φ := by
          dsimp only [φ]; push_cast; ring
        cases hhv : edHeavyVertex k (allPairsDist k edges_W L) A_W (2 * p) q L.sum with
        | some x0 =>
          -- Branch 2: heavy-vertex sweep cut.
          rw [hhv] at hsome
          simp only [Option.some.injEq] at hsome
          subst hsome
          obtain ⟨hx0_lt, _, hx0_mass⟩ :=
            edHeavyVertex_some_spec hvW hAW_len hAW_pos hL_sum (by omega : 0 < 2 * p) hq hhv
          have hsweep := edHeavySweepCut_spec hvW hAW_len hAW_pos hL_len hL_sum
            (by omega : 0 < 2 * p) hq hdual (x0 := ⟨x0, hx0_lt⟩) hx0_mass
          dsimp only at hsweep
          set Sbest := edHeavySweepCut k edges_W (allPairsDist k edges_W L) A_W (2 * p) q L.sum x0
          have hSfin_eq : (Finset.univ.filter fun i : Fin k => edListMem Sbest i.1 = true) =
              listToFinsetFin k Sbest := by
            ext i; rw [mem_listToFinsetFin_iff]; simp [edListMem_iff]
          refine edSplitCluster_two_branch_spec hp hq hWnd hWlt (edListMem Sbest)
            (by rw [hSfin_eq]; exact hsweep.1) (by rw [hSfin_eq]; exact hsweep.2.1) ?_
          rw [hSfin_eq]
          have h24 : 12 * (((2 * p : ℕ) : ℝ) / (q : ℝ)) = 24 * φ := by rw [hφ'_eq]; ring
          rw [← h24]
          exact hsweep.2.2
        | none =>
          -- Branch 3: balanced scale voting + packing net + deterministic GVY ball carving.
          rw [hhv] at hsome
          simp only [Option.some.injEq] at hsome
          subst hsome
          have hnoHeavy :=
            edHeavyVertex_none_spec hvW hAW_len hAW_pos hL_sum (by omega : 0 < 2 * p) hq hhv
          exact edSplitCluster_carve_branch_spec hp hq hWnd hWlt hWtot_gt1 hL_len hL_sum
            hℓ_tot hnoHeavy

end SplitClusterSpec

/-! ### Outer Partition-Refinement Loop Invariant and Termination -/

section OuterLoopProof

/-- Loop invariant maintained by `edStep` across iterations `0 ≤ t ≤ 2 * n`. -/
private def EDLoopInv (n : ℕ) (edges_all : List (ℕ × ℕ)) (A_idx : List ℕ) (p q : ℕ)
    (st : List (List ℕ) × List (List ℕ)) : Prop :=
  let G := indexedGraph n edges_all
  let A_all := listWeight n A_idx
  let φ : ℝ := (p : ℝ) / (q : ℝ)
  let allParts := st.1 ++ st.2
  (∀ P ∈ allParts, P ≠ [] ∧ P.Nodup ∧ ∀ v ∈ P, v < n) ∧
  (allParts.map (listToFinsetFin n)).Pairwise Disjoint ∧
  ((allParts.map (listToFinsetFin n)).foldr (· ∪ ·) (∅ : Finset (Fin n)) = Finset.univ) ∧
  (∀ P ∈ st.2, IsExpanderDecompOn G A_all φ (listToFinsetFin n P) ∅) ∧
  ((#(cutEdgesOfParts G allParts) : ℝ) +
      (st.1.map fun P =>
        edPolyPot φ (totalNatWeight (restrictNat A_all (listToFinsetFin n P)))).sum ≤
    edPolyPot φ A_idx.sum)

private lemma edStep_preserves {n : ℕ} {edges_all : List (ℕ × ℕ)} {A_idx : List ℕ}
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {st : List (List ℕ) × List (List ℕ)}
    (hinv : EDLoopInv n edges_all A_idx p q st) :
    let st' := edStep edges_all A_idx p q st
    EDLoopInv n edges_all A_idx p q st' ∧
    (st.1 ≠ [] → 2 * st.2.length + st.1.length + 1 ≤ 2 * st'.2.length + st'.1.length) := by
  let G := indexedGraph n edges_all
  let A_all := listWeight n A_idx
  let φ : ℝ := (p : ℝ) / (q : ℝ)
  have hφ : 0 < φ := by positivity
  rcases st with ⟨act, done⟩
  obtain ⟨hwf, hpw, huniv, hdone, hpot⟩ := hinv
  cases act with
  | nil =>
    exact ⟨⟨hwf, hpw, huniv, hdone, hpot⟩, fun h => absurd rfl h⟩
  | cons W rest =>
    rw [edStep_cons]
    dsimp only
    have hW_wf := hwf W (by simp)
    cases hsp : edSplitCluster edges_all A_idx p q W with
    | none =>
      have hW_dec := edSplitCluster_none_spec hp hq hW_wf.2.1 hW_wf.2.2 hsp
      have hmem_iff : ∀ P, P ∈ rest ++ (W :: done) ↔ P ∈ (W :: rest) ++ done := fun P => by
        simp; tauto
      have hcut_eq : cutEdgesOfParts G (rest ++ W :: done) =
          cutEdgesOfParts G ((W :: rest) ++ done) := cutEdgesOfParts_of_mem_iff G hmem_iff
      have hpw' : ((rest ++ W :: done).map (listToFinsetFin n)).Pairwise Disjoint := by
        rw [List.cons_append, List.map_cons, List.map_append, List.pairwise_cons] at hpw
        rw [List.map_append, List.map_cons, List.pairwise_append]
        have hpw2 := List.pairwise_append.mp hpw.2
        refine ⟨hpw2.1, List.pairwise_cons.mpr ⟨fun S hS => hpw.1 S (by simp [hS]), hpw2.2.1⟩, ?_⟩
        intro S hS T hT
        rcases List.mem_cons.mp hT with rfl | hTd
        · exact (hpw.1 S (by simp [hS])).symm
        · exact hpw2.2.2 S hS T hTd
      have huniv' : ((rest ++ W :: done).map (listToFinsetFin n)).foldr (· ∪ ·)
          (∅ : Finset (Fin n)) = Finset.univ := by
        rw [List.cons_append, List.map_cons, List.map_append, List.foldr_cons,
          foldr_union_append] at huniv
        rw [List.map_append, List.map_cons, foldr_union_append, List.foldr_cons]
        rw [← huniv]
        ext x; simp [Finset.mem_union]; tauto
      refine ⟨⟨fun P hP => hwf P ((hmem_iff P).mp hP), hpw', huniv', fun P hP => ?_, ?_⟩,
        fun _ => by simp; omega⟩
      · rcases List.mem_cons.mp hP with rfl | hPd
        · exact hW_dec
        · exact hdone P hPd
      · rw [hcut_eq]
        simp only [List.map_cons, List.sum_cons] at hpot
        linarith [edPolyPot_nonneg hφ (totalNatWeight (restrictNat A_all (listToFinsetFin n W)))]
    | some pieces =>
      have hspec := edSplitCluster_some_spec hp hq hW_wf.2.1 hW_wf.2.2 hsp
      dsimp only at hspec
      obtain ⟨hlen2, hps_wf, hps_pw, hps_union, hps_pot⟩ := hspec
      have hpw_cons := List.pairwise_cons.mp (by simpa using hpw :
        (listToFinsetFin n W :: (rest ++ done).map (listToFinsetFin n)).Pairwise Disjoint)
      have hpw' : (((pieces ++ rest) ++ done).map (listToFinsetFin n)).Pairwise Disjoint := by
        rw [List.append_assoc, List.map_append, List.pairwise_append]
        refine ⟨hps_pw, hpw_cons.2, fun S hS T hT => ?_⟩
        have hS_sub : S ⊆ listToFinsetFin n W := by
          rw [← hps_union]
          intro x hx
          exact mem_foldr_union_iff.mpr ⟨S, hS, hx⟩
        exact (hpw_cons.1 T hT).mono_left hS_sub
      have huniv' : (((pieces ++ rest) ++ done).map (listToFinsetFin n)).foldr (· ∪ ·)
          (∅ : Finset (Fin n)) = Finset.univ := by
        rw [List.append_assoc, List.map_append, foldr_union_append, hps_union]
        simpa [List.cons_append] using huniv
      have hcut_sub : cutEdgesOfParts G ((pieces ++ rest) ++ done) ⊆
          cutEdgesOfParts G ((W :: rest) ++ done) ∪
            cutEdgesOfParts (restrictGraph G (listToFinsetFin n W)) pieces := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_cutEdgesOfParts_iff] at he
          rw [Finset.mem_union, mem_cutEdgesOfParts_iff, mem_cutEdgesOfParts_iff]
          rcases he with ⟨hadj, hnot⟩
          by_cases hbothW : u.1 ∈ W ∧ v.1 ∈ W
          · refine Or.inr ⟨(restrictGraph_adj_iff G (listToFinsetFin n W) u v).mpr
              ⟨mem_listToFinsetFin_iff.mpr hbothW.1, mem_listToFinsetFin_iff.mpr hbothW.2, hadj⟩,
              fun ⟨P, hP, h1, h2⟩ => hnot ⟨P, by simp [hP], h1, h2⟩⟩
          · refine Or.inl ⟨hadj, ?_⟩
            rintro ⟨P, hP, huP, hvP⟩
            rw [List.cons_append, List.mem_cons] at hP
            rcases hP with rfl | hP2
            · exact hbothW ⟨huP, hvP⟩
            · exact hnot ⟨P, by simp [List.append_assoc, hP2], huP, hvP⟩
      have hcut_card : (#(cutEdgesOfParts G ((pieces ++ rest) ++ done)) : ℝ) ≤
          (#(cutEdgesOfParts G ((W :: rest) ++ done)) : ℝ) +
            (#(cutEdgesOfParts (restrictGraph G (listToFinsetFin n W)) pieces) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcut_sub).trans (Finset.card_union_le _ _)
      refine ⟨⟨fun P hP => ?_, hpw', huniv', hdone, ?_⟩, fun _ => by simp; omega⟩
      · rcases List.mem_append.mp hP with h1 | h2
        · rcases List.mem_append.mp h1 with hp' | hr'
          · exact hps_wf P hp'
          · exact hwf P (by simp [hr'])
        · exact hwf P (by simp [h2])
      · rw [List.map_append, List.sum_append]
        simp only [List.map_cons, List.sum_cons] at hpot
        linarith

theorem edRunParts_spec {n : ℕ} {edges_all : List (ℕ × ℕ)} {A_idx : List ℕ}
    (hA : A_idx.length = n) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let G := indexedGraph n edges_all
    let A_all := listWeight n A_idx
    let φ : ℝ := (p : ℝ) / (q : ℝ)
    let parts := edRunParts n edges_all A_idx p q
    let C := cutEdgesOfParts G parts
    (∀ P ∈ parts, P ≠ [] ∧ P.Nodup ∧ ∀ v ∈ P, v < n) ∧
    (parts.map (listToFinsetFin n)).Pairwise Disjoint ∧
    ((parts.map (listToFinsetFin n)).foldr (· ∪ ·) (∅ : Finset (Fin n)) = Finset.univ) ∧
    IsExpanderDecompOn G A_all φ Finset.univ C ∧
    (#C : ℝ) ≤ edPolyPot φ A_idx.sum := by
  let G := indexedGraph n edges_all
  let A_all := listWeight n A_idx
  let φ : ℝ := (p : ℝ) / (q : ℝ)
  set initAct : List (List ℕ) := if decide (n = 0) then [] else [List.range n]
  have hbase : EDLoopInv n edges_all A_idx p q (initAct, []) := by
    dsimp only [EDLoopInv]
    by_cases hn0 : n = 0
    · subst hn0
      have hA0 : A_idx = [] := List.eq_nil_of_length_eq_zero hA
      have hact0 : initAct = [] := by simp [initAct]
      have hC0 : cutEdgesOfParts (indexedGraph 0 edges_all) [] = ∅ := by
        ext e; induction e using Sym2.ind with | _ u _ => exact Fin.elim0 u
      refine ⟨fun _ h => by simp [hact0] at h, by simp [hact0], by simp [hact0],
        fun _ h => by simp at h, ?_⟩
      simp [hact0, hC0, hA0, edPolyPot_eq]
    · have hact_eq : initAct = [List.range n] := by simp [initAct, hn0]
      have hC0 : cutEdgesOfParts (indexedGraph n edges_all) [List.range n] = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_cutEdgesOfParts_iff]
          simp only [List.mem_singleton, exists_eq_left, List.mem_range, u.2, v.2, and_self,
            not_true_eq_false, and_false, Finset.notMem_empty]
      have htot_eq : totalNatWeight (restrictNat (listWeight n A_idx) Finset.univ) = A_idx.sum := by
        rw [restrictNat_univ]
        have h := totalWeight_listWeight (k := n) hA
        rw [totalWeight_natWeight] at h
        exact_mod_cast h
      refine ⟨fun P hP => by
          rw [hact_eq, List.append_nil, List.mem_singleton] at hP; subst hP
          exact ⟨List.ne_nil_of_length_pos (by simp; omega), List.nodup_range,
            fun _ hu => List.mem_range.mp hu⟩,
        by simp [hact_eq], by simp [hact_eq, listToFinsetFin_range], fun _ h => by simp at h, ?_⟩
      simp [hact_eq, hC0, listToFinsetFin_range, htot_eq]
  have hiter : ∀ t : ℕ,
      let st := (edStep edges_all A_idx p q)^[t] (initAct, [])
      EDLoopInv n edges_all A_idx p q st ∧
      (st.1 = [] ∨ t + 1 ≤ 2 * st.2.length + st.1.length) := by
    intro t
    induction t with
    | zero =>
      simp only [Function.iterate_zero_apply]
      refine ⟨hbase, ?_⟩
      by_cases hn0 : n = 0
      · exact Or.inl (by simp [initAct, hn0])
      · exact Or.inr (by simp [initAct, hn0])
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hinv_t, hprog_t⟩ := ih
      obtain ⟨hinv', hstep⟩ := edStep_preserves hp hq hinv_t
      refine ⟨hinv', ?_⟩
      set st := (edStep edges_all A_idx p q)^[t] (initAct, [])
      by_cases hemp : st.1 = []
      · left
        have hst : st = ([], st.2) := Prod.ext hemp rfl
        rw [hst, edStep_nil]
      · right
        have h1 : t + 1 ≤ 2 * st.2.length + st.1.length := hprog_t.resolve_left hemp
        have h2 := hstep hemp
        omega
  obtain ⟨hinv_end, hprog_end⟩ := hiter (2 * n)
  set stEnd := (edStep edges_all A_idx p q)^[2 * n] (initAct, [])
  have hact_nil : stEnd.1 = [] := by
    rcases hprog_end with h | h
    · exact h
    · exfalso
      obtain ⟨hwf, hpw, _, _, _⟩ := hinv_end
      have hcard_sum : ((stEnd.1 ++ stEnd.2).map fun P => #(listToFinsetFin n P)).sum ≤ n := by
        have hsum_pw : ∀ (ls : List (Finset (Fin n))), ls.Pairwise Disjoint →
            (ls.map Finset.card).sum = #(ls.foldr (· ∪ ·) (∅ : Finset (Fin n))) := by
          intro ls; induction ls with
          | nil => simp
          | cons A t ih =>
            intro h
            rcases List.pairwise_cons.mp h with ⟨hA', ht⟩
            have hdisj : Disjoint A (t.foldr (· ∪ ·) (∅ : Finset (Fin n))) := by
              rw [Finset.disjoint_left]
              intro x hxA hxU
              obtain ⟨S, hS, hxS⟩ := mem_foldr_union_iff.mp hxU
              exact Finset.disjoint_left.mp (hA' S hS) hxA hxS
            simp only [List.map_cons, List.sum_cons, List.foldr_cons,
              Finset.card_union_of_disjoint hdisj, ih ht]
        have h1 := hsum_pw ((stEnd.1 ++ stEnd.2).map (listToFinsetFin n)) hpw
        rw [List.map_map] at h1
        have hle : #(((stEnd.1 ++ stEnd.2).map (listToFinsetFin n)).foldr (· ∪ ·)
            (∅ : Finset (Fin n))) ≤ n := by
          simpa using Finset.card_le_univ
            (((stEnd.1 ++ stEnd.2).map (listToFinsetFin n)).foldr (· ∪ ·) (∅ : Finset (Fin n)))
        simpa [Function.comp_def] using h1.le.trans hle
      have hlen_le : (stEnd.1 ++ stEnd.2).length ≤
          ((stEnd.1 ++ stEnd.2).map fun P => #(listToFinsetFin n P)).sum := by
        have haux : ∀ ls : List (List ℕ),
            (∀ P ∈ ls, P ≠ [] ∧ P.Nodup ∧ ∀ v ∈ P, v < n) →
            ls.length ≤ (ls.map fun P => #(listToFinsetFin n P)).sum := by
          intro ls; induction ls with
          | nil => intro _; simp
          | cons P t ih =>
            intro h'
            have hP := h' P (List.mem_cons_self ..)
            have hcard : #(listToFinsetFin n P) = P.length := card_listToFinsetFin hP.2.1 hP.2.2
            have hPpos : 1 ≤ P.length := List.length_pos_iff.mpr hP.1
            have ht := ih fun Q hQ => h' Q (List.mem_cons_of_mem _ hQ)
            simp only [List.length_cons, List.map_cons, List.sum_cons, hcard]; omega
        exact haux _ hwf
      rw [List.length_append] at hlen_le
      omega
  obtain ⟨hwf, hpw, huniv, hdone, hpot⟩ := hinv_end
  rw [hact_nil, List.nil_append] at hwf hpw huniv hpot
  simp only [List.map_nil, List.sum_nil, add_zero] at hpot
  set parts := stEnd.2
  have hparts_eq : edRunParts n edges_all A_idx p q = parts := rfl
  rw [hparts_eq]
  refine ⟨hwf, hpw, huniv, ?_, hpot⟩
  have hlen_m : (parts.map (listToFinsetFin n)).length = parts.length := List.length_map _
  have hdisj_idx : ∀ {i1 i2 : ℕ} (hi1 : i1 < parts.length) (hi2 : i2 < parts.length),
      i1 ≠ i2 → Disjoint (listToFinsetFin n (parts[i1]'hi1))
        (listToFinsetFin n (parts[i2]'hi2)) := by
    intro i1 i2 hi1 hi2 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := List.pairwise_iff_getElem.mp hpw i1 i2 (by omega) (by omega) hlt
      simpa only [List.getElem_map] using h
    · have h := (List.pairwise_iff_getElem.mp hpw i2 i1 (by omega) (by omega) hgt).symm
      simpa only [List.getElem_map] using h
  let partsFin : Finset (Finset (Fin n)) := (parts.map (listToFinsetFin n)).toFinset
  have hdec := isExpanderDecompOn_of_partition G A_all Finset.univ partsFin
    (fun _ _ => Finset.subset_univ _)
    (by
      intro P hP Q hQ hPQ
      rcases List.mem_map.mp (List.mem_toFinset.mp hP) with ⟨L1, hL1, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hQ) with ⟨L2, hL2, rfl⟩
      obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hL1
      obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hL2
      exact hdisj_idx hi1 hi2 (fun heq => hPQ (by subst heq; rfl)))
    (by
      intro u _
      have hu : u ∈ (parts.map (listToFinsetFin n)).foldr (· ∪ ·) (∅ : Finset (Fin n)) := by
        rw [huniv]; exact Finset.mem_univ u
      obtain ⟨S, hS, huS⟩ := mem_foldr_union_iff.mp hu
      exact ⟨S, List.mem_toFinset.mpr hS, huS⟩)
    (cutEdgesOfParts G parts)
    (by
      intro e he
      have he' := cutEdgesOfParts_subset_edgeFinset G parts he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he' ⊢
        exact (restrictGraph_adj_iff G Finset.univ a b).mpr
          ⟨Finset.mem_univ a, Finset.mem_univ b, he'⟩)
    (by
      intro P hP u hu v _ hvnot hadj
      rw [mem_cutEdgesOfParts_iff]
      refine ⟨hadj, ?_⟩
      rintro ⟨Q, hQ, huQ, hvQ⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hP) with ⟨L1, hL1, rfl⟩
      have hQeq : listToFinsetFin n Q = listToFinsetFin n L1 := by
        by_contra hne
        obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hL1
        obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hQ
        have hdisj := hdisj_idx hi1 hi2 (fun heq => hne (by subst heq; rfl))
        exact Finset.disjoint_left.mp hdisj hu (mem_listToFinsetFin_iff.mpr huQ)
      exact hvnot (hQeq ▸ mem_listToFinsetFin_iff.mpr hvQ))
    (by
      intro P hP u hu v hv hmem
      rw [mem_cutEdgesOfParts_iff] at hmem
      rcases List.mem_map.mp (List.mem_toFinset.mp hP) with ⟨L1, hL1, rfl⟩
      exact hmem.2 ⟨L1, hL1, mem_listToFinsetFin_iff.mp hu, mem_listToFinsetFin_iff.mp hv⟩)
    (fun _ => ∅)
    (by
      intro P hP
      rcases List.mem_map.mp (List.mem_toFinset.mp hP) with ⟨L1, hL1, rfl⟩
      exact hdone L1 hL1)
  simpa using hdec

end OuterLoopProof

end Papers.arxiv_2602_15015
