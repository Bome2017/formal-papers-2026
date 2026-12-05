module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.TiCHardnessSetup
import Papers.arxiv_2608_24510.GiCHardnessSetup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree-in-Caterpillar Hardness Backward Direction: Claims (a) and (b)

This module formalizes Claims (a) and (b) (`main.tex:1633-1664`) of **Lemma
`lm:Tree-into-Caterpillar_<=`**, together with auxiliary layout lemmas used by
`TiCHardnessBackward.lean`.

## Main results

* `Papers.arxiv_2608_24510.isDegreeCaterpillar_add_two_of_isLeggedCaterpillar`: every
  `Δ`-legged caterpillar is `(Δ + 2)`-degree.
* `Papers.arxiv_2608_24510.exists_opt_layout_B_leaves_together`: Claims (a) and (b) — there
  exists an optimal `(ticDelta n B + 2)`-degree caterpillar layout with all `ℬ`-vertices on the
  spine and every `ℬ`-leaf in its parent segment.
-/

public section

namespace Papers.arxiv_2608_24510

/-! ### Auxiliary layout and caterpillar lemmas -/

/-- Every `Δ`-legged caterpillar is a `(Δ + 2)`-degree caterpillar. -/
theorem isDegreeCaterpillar_add_two_of_isLeggedCaterpillar {V : Type*} [Fintype V] {Δ : ℕ}
    {C : SimpleGraph V} (h : IsLeggedCaterpillar Δ C) :
    IsDegreeCaterpillar (Δ + 2) C := by
  classical
  have hcat := (isLeggedCaterpillar_iff.mp h).1
  have hleaf := (isLeggedCaterpillar_iff.mp h).2
  by_cases hcard3 : 3 ≤ Fintype.card V
  · obtain ⟨L, hL, hNL⟩ := CaterpillarLayout.exists_nonleaf_layout_of_isCaterpillar hcat hcard3
    rw [← hL]
    refine L.toSimpleGraph_isDegreeCaterpillar ?_ (Or.inl (by omega))
    rw [CaterpillarLayout.hasMaxDegree_iff]
    intro i
    have hcnt := L.leafNeighborCount_spineVert_of_isNonLeaf hNL i
    have hle : (L.legs i).card ≤ Δ := by
      rw [← hcnt, hL]
      exact hleaf (L.spineVert i) (by rw [← hL]; exact L.isNonLeaf_iff.mp hNL i)
    have h1 : (if 0 < i.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : (if i.val + 1 < L.spine.length then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  · rw [isDegreeCaterpillar_iff]
    refine ⟨hcat, fun v ↦ ?_⟩
    have hdeg : C.degree v < Fintype.card V := C.degree_lt_card_verts v
    omega

/-- In any caterpillar layout, distinct vertices have distance at least `1`. -/
theorem dist_ge_one_of_ne {V : Type*} (L : CaterpillarLayout V) {u v : V} (h : u ≠ v) :
    1 ≤ L.toSimpleGraph.dist u v := by
  rw [L.dist_toSimpleGraph h]
  by_cases hseg : L.segIdx u = L.segIdx v
  · by_cases hlu : L.IsLeg u
    · simp only [hlu, ↓reduceIte]; omega
    · have hspu : L.IsSpine u := by
        by_contra hns; exact hlu ((L.isLeg_iff_not_isSpine u).mpr hns)
      have hlv : L.IsLeg v := (L.isLeg_iff_not_isSpine v).mpr fun hspv ↦ h <| by
        rw [← (L.isSpine_iff u).mp hspu, ← (L.isSpine_iff v).mp hspv, hseg]
      simp only [hlu, hlv, ↓reduceIte]; omega
  · have hval : (L.segIdx u).val ≠ (L.segIdx v).val := fun hv ↦ hseg (Fin.ext hv)
    omega

/-- In any caterpillar layout, if `u` is a leg and `v ≠ u` is not `u`'s spine vertex, then
`dist u v ≥ 2`. -/
theorem dist_ge_two_of_isLeg_ne_spineVert {V : Type*} (L : CaterpillarLayout V)
    {u v : V} (hlu : L.IsLeg u) (huv : u ≠ v) (hvs : v ≠ L.spineVert (L.segIdx u)) :
    2 ≤ L.toSimpleGraph.dist u v := by
  rw [L.dist_toSimpleGraph huv]
  simp only [hlu, ↓reduceIte]
  by_cases hlv : L.IsLeg v
  · simp only [hlv, ↓reduceIte]; omega
  · have hspv : L.IsSpine v := by
      by_contra hns; exact hlv ((L.isLeg_iff_not_isSpine v).mpr hns)
    have hseg_ne : (L.segIdx u).val ≠ (L.segIdx v).val := fun hval ↦ by
      have hseg : L.segIdx u = L.segIdx v := Fin.ext hval
      exact hvs (by rw [hseg, (L.isSpine_iff v).mp hspv])
    simp only [hlv, ↓reduceIte]; omega

/-- Triangle inequality in `L.toSimpleGraph` via `dist_toSimpleGraph`. -/
private theorem dist_triangle_layout {V : Type*} (L : CaterpillarLayout V) (u x v : V) :
    L.toSimpleGraph.dist u v ≤ L.toSimpleGraph.dist u x + L.toSimpleGraph.dist x v := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases hux : u = x
  · subst hux; simp
  by_cases hxv : x = v
  · subst hxv; simp
  rw [L.dist_toSimpleGraph huv, L.dist_toSimpleGraph hux, L.dist_toSimpleGraph hxv]
  have htri : Int.natAbs (((L.segIdx u).val : ℤ) - ((L.segIdx v).val : ℤ)) ≤
      Int.natAbs (((L.segIdx u).val : ℤ) - ((L.segIdx x).val : ℤ)) +
      Int.natAbs (((L.segIdx x).val : ℤ) - ((L.segIdx v).val : ℤ)) := by omega
  omega

/-- If `v ∈ L.legs p` and `u ≠ v` and `u ≠ L.spineVert p`, then
`dist u v = dist u (L.spineVert p) + 1`. -/
private theorem dist_to_leg_eq_add_one {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    {p : Fin L.spine.length} {v u : V} (hv : v ∈ L.legs p) (huv : u ≠ v)
    (hux : u ≠ L.spineVert p) :
    L.toSimpleGraph.dist u v = L.toSimpleGraph.dist u (L.spineVert p) + 1 := by
  have hv_seg : L.segIdx v = p := ((L.mem_legs p v).mp hv).1
  have hv_leg : L.IsLeg v := ((L.mem_legs_iff_isLeg p v).mp hv).2
  have hx_seg : L.segIdx (L.spineVert p) = p := L.segIdx_spineVert p
  have hx_not_leg : ¬L.IsLeg (L.spineVert p) := L.not_isLeg_spineVert p
  rw [L.dist_toSimpleGraph huv, L.dist_toSimpleGraph hux, hv_seg, hx_seg]
  simp only [hv_leg, hx_not_leg, ↓reduceIte]

/-- For any layout `L` with `L.toSimpleGraph` of max degree `≤ D`, every spine segment `i`
satisfies `(L.legs i).card + (0 < i ? 1 : 0) + (i + 1 < len ? 1 : 0) ≤ D`. -/
theorem hasMaxDegree_of_isDegreeCaterpillar {V : Type*} [Fintype V] {D : ℕ}
    {L : CaterpillarLayout V} (hdeg : IsDegreeCaterpillar D L.toSimpleGraph) :
    L.HasMaxDegree D := by
  classical
  rw [CaterpillarLayout.hasMaxDegree_iff]
  intro i
  rw [← L.degree_toSimpleGraph_spineVert i]
  exact (isDegreeCaterpillar_iff.mp hdeg).2 (L.spineVert i)

/-- Every vertex in `ticTree hn a B` has degree at least `1` when `n ≥ 1`. -/
private theorem ticTree_degree_pos {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    [DecidableRel (ticTree hn a B).Adj] (v : TiCV a B) :
    1 ≤ (ticTree hn a B).degree v := by
  have hne : ∃ w : TiCV a B, (ticTree hn a B).Adj v w := by
    cases h : ticParent hn v with
    | some p => exact ⟨p, ticTree_adj.mpr (Or.inl h)⟩
    | none =>
      have hv := ticParent_eq_none_iff.mp h
      subst hv
      exact ⟨.alpha ⟨0, by omega⟩, ticTree_adj.mpr (Or.inr rfl)⟩
  obtain ⟨w, hw⟩ := hne
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw⟩

/-- Exact edge count decomposition of `ticTree hn a B`. -/
theorem ticNumEdges_decomp {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (ha_pos : ∀ i, 1 ≤ a i) (hsum : ∑ i : Fin (3 * n), a i = n * B)
    (hB3 : 3 * n + 1 ≤ ticK2 n B + B) :
    ticNumEdges n B =
      (ticK0 n B - 3 * n) + 3 * n + (n + ticK1 n B - 1) + n * ticK2 n B +
      ticK1 n B * (ticK2 n B + B - 3 * n - 1) := by
  rw [ticNumEdges_eq, ticNumVerts_eq]
  have h3n_le : 3 * n ≤ ticK0 n B := by
    rw [ticK0_eq, ← hsum]
    calc 3 * n = ∑ _i : Fin (3 * n), (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin (3 * n), a i := Finset.sum_le_sum fun i _ ↦ ha_pos i
  have hstar : ticK1 n B + ticK1 n B * (ticK2 n B + B - 3 * n - 1) =
      ticK1 n B * (ticK2 n B + B - 3 * n) := by
    cases h : ticK2 n B + B - 3 * n with
    | zero => omega
    | succ d => simp only [Nat.add_sub_cancel]; ring
  have hbeta : n + n * ticK2 n B = n * (ticK2 n B + 1) := by ring
  omega

/-- Every `moveLeg` preserves `HasMaxDegree D` if the target segment `p` has `< D - 2` legs. -/
private theorem moveLeg_hasMaxDegree {V : Type*} [Fintype V] {D : ℕ}
    (L : CaterpillarLayout V) (hdeg : L.HasMaxDegree D) {u : V} (hu : L.IsLeg u)
    (p : Fin L.spine.length) (hp : (L.legs p).card + 2 < D) :
    (L.moveLeg u hu p).HasMaxDegree D := by
  classical
  let L' := L.moveLeg u hu p
  rw [CaterpillarLayout.hasMaxDegree_iff]
  intro i
  change (L'.legs i).card + (if 0 < i.val then 1 else 0) +
    (if i.val + 1 < L'.spine.length then 1 else 0) ≤ D
  have hlen : L'.spine.length = L.spine.length := rfl
  let i0 : Fin L.spine.length := ⟨i.val, by rw [← hlen]; exact i.isLt⟩
  have hsp_eq : L'.spineVert i = L.spineVert i0 := rfl
  by_cases hip : i0 = p
  · have hsub : L'.legs i ⊆ insert u (L.legs p) := by
      intro x hx
      rw [L'.mem_legs, hsp_eq, hip] at hx
      by_cases hxu : x = u
      · exact Finset.mem_insert.mpr (Or.inl hxu)
      · refine Finset.mem_insert.mpr (Or.inr ((L.mem_legs p x).mpr ⟨?_, hx.2⟩))
        have hseg := L.moveLeg_segIdx_of_ne hu p hxu
        have hipv : i.val = p.val := congrArg Fin.val hip
        exact Fin.ext (by rw [← hseg, congrArg Fin.val hx.1, hipv])
    have hcard : (L'.legs i).card ≤ (L.legs p).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h1 : (if 0 < i.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : (if i.val + 1 < L'.spine.length then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  · have hsub : L'.legs i ⊆ L.legs i0 := by
      intro x hx
      rw [L'.mem_legs, hsp_eq] at hx
      have hxu : x ≠ u := fun h ↦ by
        subst h
        have hseg := L.moveLeg_segIdx_self hu p
        have heq : p.val = i0.val := by
          have := congrArg Fin.val (hseg.symm.trans hx.1); exact this
        exact hip (Fin.ext heq.symm)
      refine (L.mem_legs i0 x).mpr ⟨?_, hx.2⟩
      have hseg := L.moveLeg_segIdx_of_ne hu p hxu
      exact Fin.ext (by rw [← hseg]; exact congrArg Fin.val hx.1)
    have hcard : (L'.legs i).card ≤ (L.legs i0).card := Finset.card_le_card hsub
    have hdeg_i0 := (L.hasMaxDegree_iff D).mp hdeg i0
    have h1 : (if 0 < i.val then 1 else 0) = (if 0 < i0.val then 1 else 0) := rfl
    have h2 : (if i.val + 1 < L'.spine.length then 1 else 0) =
        (if i0.val + 1 < L.spine.length then 1 else 0) := by simp [hlen, i0]
    omega

/-- Number of `ℬ`-leaves not placed in their parent's segment in layout `L`. -/
private def misplacedBLeaves {n : ℕ} {a : Fin (3 * n) → ℕ} {B : ℕ}
    (L : CaterpillarLayout (TiCV a B)) : ℕ :=
  (Finset.univ.filter fun x : Fin n × Fin (ticK2 n B) ↦
    L.segIdx (.betaLeaf x.1 x.2) ≠ L.segIdx (.beta x.1)).card +
  (Finset.univ.filter fun x : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
    L.segIdx (.betaStarLeaf x.1 x.2) ≠ L.segIdx (.betaStar x.1)).card

private theorem misplacedBLeaves_reverse {n : ℕ} {a : Fin (3 * n) → ℕ} {B : ℕ}
    (L : CaterpillarLayout (TiCV a B)) :
    misplacedBLeaves L.reverse = misplacedBLeaves L := by
  have hiff : ∀ u v : TiCV a B, L.reverse.segIdx u ≠ L.reverse.segIdx v ↔
      L.segIdx u ≠ L.segIdx v := fun u v ↦ by
    refine not_congr ⟨fun h ↦ Fin.ext ?_, fun h ↦ Fin.ext ?_⟩
    · have hv := congrArg Fin.val h
      rw [L.reverse_segIdx_val, L.reverse_segIdx_val] at hv
      have := (L.segIdx u).isLt; have := (L.segIdx v).isLt; omega
    · rw [L.reverse_segIdx_val, L.reverse_segIdx_val, h]
  unfold misplacedBLeaves
  congr 1 <;> (congr 1; ext x; simp [hiff])

/-- **Claim (a)** (`main.tex:1633-1646`): in every optimal `(ticDelta n B + 2)`-degree layout
of cost `≤ ticTargetW n B`, every `beta j` and `betaStar k` lies on the spine. -/
private theorem tic_all_B_on_spine {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (hB : 3 * n + 1 ≤ B) (hsum : ∑ i : Fin (3 * n), a i = n * B)
    (ha_pos : ∀ i, 1 ≤ a i)
    {L : CaterpillarLayout (TiCV a B)}
    (hopt : IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
      (ticTree hn a B) L.toSimpleGraph)
    (hcost : graphCost (ticTree hn a B) L.toSimpleGraph ≤ ticTargetW n B) :
    (∀ j : Fin n, L.IsSpine (.beta j)) ∧ (∀ k : Fin (ticK1 n B), L.IsSpine (.betaStar k)) := by
  classical
  have hK2_ge : ticK2 n B =
      (ticK0 n B - 3 * n) + sigma (n + ticK1 n B) + ticLambda n + B + 1 := ticK2_eq n B
  have hB3 : 3 * n + 1 ≤ ticK2 n B + B := by omega
  have hE := ticNumEdges_decomp hn ha_pos hsum hB3
  -- Baseline lower bounds on all 6 families
  have hge_a : 3 * n ≤ ∑ i : Fin (3 * n), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.alpha i) := by
    calc 3 * n = ∑ _i : Fin (3 * n), (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ dist_ge_one_of_ne L (by simp)
  have hge_al : ticK0 n B - 3 * n ≤
      ∑ i : Fin (3 * n), ∑ r : Fin (a i - 1), L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) := by
    have hsub : ∑ i : Fin (3 * n), (a i - 1) = ticK0 n B - 3 * n := by
      have h1 : (∑ i : Fin (3 * n), (a i - 1)) + 3 * n = ∑ i : Fin (3 * n), a i := by
        calc (∑ i : Fin (3 * n), (a i - 1)) + 3 * n
            = (∑ i : Fin (3 * n), (a i - 1)) + ∑ _i : Fin (3 * n), (1 : ℕ) := by simp
          _ = ∑ i : Fin (3 * n), ((a i - 1) + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ i : Fin (3 * n), a i :=
              Finset.sum_congr rfl fun i _ ↦ by have := ha_pos i; omega
      rw [ticK0_eq]; omega
    rw [← hsub]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc a i - 1 = ∑ _r : Fin (a i - 1), (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦ dist_ge_one_of_ne L (by simp)
  have hge_b : n - 1 ≤ ∑ j : Fin n,
      if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0 := by
    calc n - 1 = (Finset.univ.erase (⟨0, hn⟩ : Fin n)).card := by simp
      _ = ∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
            if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj0 : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
          simp only [hj0, ne_eq, not_false_eq_true, ↓reduceIte]
          exact dist_ge_one_of_ne L (fun h ↦ hj0 (congrArg Fin.val (TiCV.beta.inj h)).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  have hge_bs : ticK1 n B ≤
      ∑ k : Fin (ticK1 n B), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.betaStar k) := by
    calc ticK1 n B = ∑ _k : Fin (ticK1 n B), (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ dist_ge_one_of_ne L (by simp)
  have hge_bl : ∀ j : Fin n, ticK2 n B ≤
      ∑ r : Fin (ticK2 n B), L.toSimpleGraph.dist (.beta j) (.betaLeaf j r) := fun j ↦ by
    calc ticK2 n B = ∑ _r : Fin (ticK2 n B), (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦ dist_ge_one_of_ne L (by simp)
  have hge_bsl : ∀ k : Fin (ticK1 n B), ticK2 n B + B - 3 * n - 1 ≤
      ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
        L.toSimpleGraph.dist (.betaStar k) (.betaStarLeaf k r) := fun k ↦ by
    calc ticK2 n B + B - 3 * n - 1 = ∑ _r : Fin (ticK2 n B + B - 3 * n - 1), (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦ dist_ge_one_of_ne L (by simp)
  have hge_bl_tot : n * ticK2 n B ≤
      ∑ j : Fin n, ∑ r : Fin (ticK2 n B), L.toSimpleGraph.dist (.beta j) (.betaLeaf j r) := by
    calc n * ticK2 n B = ∑ _j : Fin n, ticK2 n B := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hge_bl j
  have hge_bsl_tot : ticK1 n B * (ticK2 n B + B - 3 * n - 1) ≤
      ∑ k : Fin (ticK1 n B), ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
        L.toSimpleGraph.dist (.betaStar k) (.betaStarLeaf k r) := by
    calc ticK1 n B * (ticK2 n B + B - 3 * n - 1) =
          ∑ _k : Fin (ticK1 n B), (ticK2 n B + B - 3 * n - 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hge_bsl k
  rw [graphCost_ticTree] at hcost
  rw [ticTargetW_eq, hE] at hcost
  constructor
  · intro j
    by_contra hnot
    have hleg : L.IsLeg (.beta j) := (L.isLeg_iff_not_isSpine _).mpr hnot
    have hdeg_s := (spine_degree_lemma_degree hopt (L.segIdx (.beta j))).1 (.beta j)
      ((L.mem_segVerts _ _).mpr rfl)
    have hdeg_b := ticTree_degree_beta_ge hn a B j
    have h2 : ∀ r : Fin (ticK2 n B), 2 ≤ L.toSimpleGraph.dist (.beta j) (.betaLeaf j r) := by
      intro r
      refine dist_ge_two_of_isLeg_ne_spineVert L hleg (by simp) fun heq ↦ ?_
      have hdl := ticTree_degree_betaLeaf hn a B j r
      rw [heq] at hdl; omega
    have hsum_j : 2 * ticK2 n B ≤
        ∑ r : Fin (ticK2 n B), L.toSimpleGraph.dist (.beta j) (.betaLeaf j r) := by
      calc 2 * ticK2 n B = ∑ _r : Fin (ticK2 n B), (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun r _ ↦ h2 r
    have hbl_ex : n * ticK2 n B + ticK2 n B ≤
        ∑ j' : Fin n, ∑ r : Fin (ticK2 n B), L.toSimpleGraph.dist (.beta j') (.betaLeaf j' r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest : (n - 1) * ticK2 n B ≤
          ∑ j' ∈ Finset.univ.erase j,
            ∑ r : Fin (ticK2 n B), L.toSimpleGraph.dist (.beta j') (.betaLeaf j' r) := by
        calc (n - 1) * ticK2 n B = ∑ _j' ∈ Finset.univ.erase j, ticK2 n B := by simp
          _ ≤ _ := Finset.sum_le_sum fun j' _ ↦ hge_bl j'
      have hmul : (n - 1) * ticK2 n B + ticK2 n B = n * ticK2 n B := by
        cases n with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    omega
  · intro k
    by_contra hnot
    have hleg : L.IsLeg (.betaStar k) := (L.isLeg_iff_not_isSpine _).mpr hnot
    have hdeg_s := (spine_degree_lemma_degree hopt (L.segIdx (.betaStar k))).1 (.betaStar k)
      ((L.mem_segVerts _ _).mpr rfl)
    have hdeg_bs := ticTree_degree_betaStar_ge hn a B k hB3
    have h2 : ∀ r : Fin (ticK2 n B + B - 3 * n - 1),
        2 ≤ L.toSimpleGraph.dist (.betaStar k) (.betaStarLeaf k r) := by
      intro r
      refine dist_ge_two_of_isLeg_ne_spineVert L hleg (by simp) fun heq ↦ ?_
      have hdl := ticTree_degree_betaStarLeaf hn a B k r
      rw [heq] at hdl; omega
    have hsum_k : 2 * (ticK2 n B + B - 3 * n - 1) ≤
        ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
          L.toSimpleGraph.dist (.betaStar k) (.betaStarLeaf k r) := by
      calc 2 * (ticK2 n B + B - 3 * n - 1) =
            ∑ _r : Fin (ticK2 n B + B - 3 * n - 1), (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun r _ ↦ h2 r
    have hbsl_ex : ticK1 n B * (ticK2 n B + B - 3 * n - 1) + (ticK2 n B + B - 3 * n - 1) ≤
        ∑ k' : Fin (ticK1 n B), ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
          L.toSimpleGraph.dist (.betaStar k') (.betaStarLeaf k' r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hrest : (ticK1 n B - 1) * (ticK2 n B + B - 3 * n - 1) ≤
          ∑ k' ∈ Finset.univ.erase k, ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
            L.toSimpleGraph.dist (.betaStar k') (.betaStarLeaf k' r) := by
        calc (ticK1 n B - 1) * (ticK2 n B + B - 3 * n - 1) =
              ∑ _k' ∈ Finset.univ.erase k, (ticK2 n B + B - 3 * n - 1) := by simp
          _ ≤ _ := Finset.sum_le_sum fun k' _ ↦ hge_bsl k'
      have hk1 := ticK1_ge_three n B
      have hmul : (ticK1 n B - 1) * (ticK2 n B + B - 3 * n - 1) + (ticK2 n B + B - 3 * n - 1) =
          ticK1 n B * (ticK2 n B + B - 3 * n - 1) := by
        cases h : ticK1 n B with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    omega

/-- Helper for Claim (b): given a zero-leg spine vertex `u = L.spineVert q` (`q + 1 < len`) that
is a `ticTree`-leaf with parent `x = L.spineVert p` (`p ≠ q`), deleting `q` and moving `u` to `x`'s
segment preserves `HasMaxDegree (ticDelta n B + 2)`, does not increase `graphCost`, and strictly
decreases `misplacedBLeaves` when `u` is a `ℬ`-leaf and `(L.legs p).card < ticDelta n B`. -/
private theorem deleteZeroLeg_attach_step {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (L : CaterpillarLayout (TiCV a B))
    (hdeg : L.HasMaxDegree (ticDelta n B + 2))
    (p q : Fin L.spine.length) (hq_lt : q.val + 1 < L.spine.length) (h0 : (L.legs q).card = 0)
    (hpq : p ≠ q) (hp_cap : (L.legs p).card < ticDelta n B)
    (hleaf : ∀ v : TiCV a B, (ticTree hn a B).Adj (L.spineVert q) v ↔ v = L.spineVert p) :
    ∃ L' : CaterpillarLayout (TiCV a B),
      L'.HasMaxDegree (ticDelta n B + 2) ∧
      graphCost (ticTree hn a B) L'.toSimpleGraph ≤ graphCost (ticTree hn a B) L.toSimpleGraph ∧
      (∀ v : TiCV a B, v ≠ L.spineVert q →
        (∀ y : TiCV a B, L.segIdx v = L.segIdx y → L'.segIdx v = L'.segIdx y)) ∧
      L'.segIdx (L.spineVert q) = L'.segIdx (L.spineVert p) := by
  classical
  let u := L.spineVert q
  let x := L.spineVert p
  let L₁ := deleteZeroLegSpine L q hq_lt h0
  have hu_leg1 : L₁.IsLeg u := (deleteZeroLegSpine_isLeg_iff L q hq_lt h0 u).mpr (Or.inl rfl)
  let p₁ : Fin L₁.spine.length := L₁.segIdx x
  let L₂ := L₁.moveLeg u hu_leg1 p₁
  have hlen1 : L₁.spine.length = L.spine.length - 1 := deleteZeroLegSpine_spine_length L q hq_lt h0
  have hlen2 : L₂.spine.length = L₁.spine.length := rfl
  have hxu : x ≠ u := fun h ↦ hpq (L.spineVert_injective h)
  have hp1_val : p₁.val = if p.val < q.val then p.val else p.val - 1 := by
    have hv := deleteZeroLegSpine_segIdx_val L q hq_lt h0 x
    have hx_seg : (L.segIdx x).val = p.val := congrArg Fin.val (L.segIdx_spineVert p)
    have hne : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
    dsimp only [p₁]; rw [hv, hx_seg]; split_ifs <;> omega
  have hu1_seg : (L₁.segIdx u).val = q.val := by
    have hv := deleteZeroLegSpine_segIdx_val L q hq_lt h0 u
    have hu_seg : (L.segIdx u).val = q.val := congrArg Fin.val (L.segIdx_spineVert q)
    rw [hv, hu_seg]; simp
  -- 1. Degree bound on `L₂`
  have hdeg2 : L₂.HasMaxDegree (ticDelta n B + 2) := by
    rw [CaterpillarLayout.hasMaxDegree_iff]
    intro j
    let j₁ : Fin L₁.spine.length := ⟨j.val, by rw [← hlen2]; exact j.isLt⟩
    have hsp_eq : L₂.spineVert j = L₁.spineVert j₁ := rfl
    have hj_lt : j.val < L.spine.length - 1 := by omega
    by_cases hjp : j₁ = p₁
    · -- At `p₁`: legs are at most `(L.legs p).card + 1 ≤ ticDelta n B`
      have hcard_p1 : (L₂.legs j).card ≤ (L.legs p).card + 1 := by
        by_cases hqp1 : p.val = q.val + 1
        · have hp1_eq_q : p₁.val = q.val := by rw [hp1_val]; split_ifs <;> omega
          have hj_eq_q : j₁.val = q.val := by rw [hjp, hp1_eq_q]
          have hsub : L₂.legs j ⊆ L₁.legs j₁ := by
            intro z hz
            rw [L₂.mem_legs, hsp_eq] at hz
            by_cases hzu : z = u
            · subst hzu
              exact (L₁.mem_legs j₁ u).mpr ⟨Fin.ext (by rw [hu1_seg, hj_eq_q]), hz.2⟩
            · refine (L₁.mem_legs j₁ z).mpr ⟨?_, hz.2⟩
              have hseg := L₁.moveLeg_segIdx_of_ne hu_leg1 p₁ hzu
              exact Fin.ext (by rw [← hseg]; exact congrArg Fin.val hz.1)
          have hcard1 := deleteZeroLegSpine_legs_card L q hq_lt h0 j₁
          have hnotlt : ¬j₁.val < q.val := by omega
          rw [dite_eq_right hnotlt, ite_eq_left hj_eq_q] at hcard1
          have hp_mk : (⟨q.val + 1, hq_lt⟩ : Fin L.spine.length) = p := Fin.ext hqp1.symm
          rw [hp_mk] at hcard1
          exact (Finset.card_le_card hsub).trans (le_of_eq hcard1)
        · have hsub : L₂.legs j ⊆ insert u (L₁.legs p₁) := by
            intro z hz
            rw [L₂.mem_legs, hsp_eq, hjp] at hz
            by_cases hzu : z = u
            · exact Finset.mem_insert.mpr (Or.inl hzu)
            · refine Finset.mem_insert.mpr (Or.inr ((L₁.mem_legs p₁ z).mpr ⟨?_, hz.2⟩))
              have hseg := L₁.moveLeg_segIdx_of_ne hu_leg1 p₁ hzu
              have hjpv : j.val = p₁.val := congrArg Fin.val hjp
              exact Fin.ext (by rw [← hseg, congrArg Fin.val hz.1, hjpv])
          have hcard1 := deleteZeroLegSpine_legs_card L q hq_lt h0 p₁
          have hp1_card : (L₁.legs p₁).card = (L.legs p).card := by
            rw [hcard1]; split_ifs with hlt heq
            · congr 2; apply Fin.ext; dsimp only; rw [hp1_val] at hlt ⊢
              split_ifs at hlt ⊢ <;> omega
            · exfalso; rw [hp1_val] at heq; split_ifs at heq <;> omega
            · congr 2; apply Fin.ext; dsimp only; rw [hp1_val] at hlt heq ⊢
              split_ifs at hlt heq ⊢ <;> omega
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      have h1 : (if 0 < j.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have h2 : (if j.val + 1 < L₂.spine.length then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    · -- At `j₁ ≠ p₁`: `u` is NOT in `L₂.legs j`
      have hu_not_in : u ∉ L₂.legs j := fun hmem ↦ by
        have h1 := congrArg Fin.val ((L₂.mem_legs j u).mp hmem).1
        have h2 := congrArg Fin.val (L₁.moveLeg_segIdx_self hu_leg1 p₁)
        exact hjp (Fin.ext (h1.symm.trans h2))
      have hsub : L₂.legs j ⊆ (L₁.legs j₁).erase u := by
        intro z hz
        have hzu : z ≠ u := fun h ↦ hu_not_in (h ▸ hz)
        refine Finset.mem_erase.mpr ⟨hzu, ?_⟩
        rw [L₂.mem_legs, hsp_eq] at hz
        have hseg := L₁.moveLeg_segIdx_of_ne hu_leg1 p₁ hzu
        exact (L₁.mem_legs j₁ z).mpr ⟨Fin.ext (by rw [← hseg]; exact congrArg Fin.val hz.1), hz.2⟩
      have hcard1 := deleteZeroLegSpine_legs_card L q hq_lt h0 j₁
      by_cases hlt : j₁.val < q.val
      · have hcard2 : (L₂.legs j).card ≤ (L.legs ⟨j.val, by omega⟩).card := by
          have hc := (Finset.card_le_card hsub).trans (Finset.card_erase_le)
          rw [hcard1, dite_eq_left hlt] at hc; exact hc
        have hdeg_L := (L.hasMaxDegree_iff (ticDelta n B + 2)).mp hdeg ⟨j.val, by omega⟩
        dsimp only at hdeg_L
        have h1 : (if 0 < j.val then 1 else 0) ≤ (if 0 < j.val then 1 else 0) := le_refl _
        have h2 : (if j.val + 1 < L₂.spine.length then 1 else 0) ≤
            (if j.val + 1 < L.spine.length then 1 else 0) := by split_ifs <;> omega
        omega
      · by_cases heq : j₁.val = q.val
        · have hu_in1 : u ∈ L₁.legs j₁ := (L₁.mem_legs j₁ u).mpr ⟨Fin.ext (by rw [hu1_seg, heq]),
            fun hsp ↦ (L₁.isLeg_iff_not_isSpine u).mp hu_leg1
              (by rw [hsp]; exact L₁.isSpine_spineVert j₁)⟩
          have hcard2 : (L₂.legs j).card ≤ (L.legs ⟨q.val + 1, hq_lt⟩).card := by
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hu_in1, hcard1, dite_eq_right hlt, ite_eq_left heq] at hc
            omega
          have hdeg_L := (L.hasMaxDegree_iff (ticDelta n B + 2)).mp hdeg ⟨q.val + 1, hq_lt⟩
          dsimp only at hdeg_L
          have h1 : (if 0 < j.val then 1 else 0) ≤ (if 0 < q.val + 1 then 1 else 0) := by
            split_ifs <;> omega
          have h2 : (if j.val + 1 < L₂.spine.length then 1 else 0) ≤
              (if q.val + 1 + 1 < L.spine.length then 1 else 0) := by
            have : j.val = q.val := heq
            split_ifs <;> omega
          omega
        · have hcard2 : (L₂.legs j).card ≤ (L.legs ⟨j.val + 1, by omega⟩).card := by
            have hc := (Finset.card_le_card hsub).trans (Finset.card_erase_le)
            rw [hcard1, dite_eq_right hlt, ite_eq_right heq] at hc; exact hc
          have hdeg_L := (L.hasMaxDegree_iff (ticDelta n B + 2)).mp hdeg ⟨j.val + 1, by omega⟩
          dsimp only at hdeg_L
          have h1 : (if 0 < j.val then 1 else 0) ≤ (if 0 < j.val + 1 then 1 else 0) := by
            split_ifs <;> omega
          have h2 : (if j.val + 1 < L₂.spine.length then 1 else 0) ≤
              (if j.val + 1 + 1 < L.spine.length then 1 else 0) := by split_ifs <;> omega
          omega
  -- 2. Cost bound `graphCost T L₂ ≤ graphCost T L`
  have hcost2 : graphCost (ticTree hn a B) L₂.toSimpleGraph ≤
      graphCost (ticTree hn a B) L.toSimpleGraph := by
    rw [graphCost_eq_sum_edgeFinset, graphCost_eq_sum_edgeFinset]
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ v w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hvw : v ≠ w := (ticTree hn a B).ne_of_adj he
      dsimp only [Sym2.lift_mk]
      by_cases hvu : v = u
      · subst hvu
        have hwx : w = x := (hleaf w).mp he
        subst hwx
        have hx_not_leg2 : ¬L₂.IsLeg x := by
          rw [L₁.moveLeg_isLeg hu_leg1 p₁, deleteZeroLegSpine_isLeg_iff]
          rintro (h | h)
          · exact hxu h
          · exact L.not_isLeg_spineVert p h
        have hu_leg2 : L₂.IsLeg u := (L₁.moveLeg_isLeg hu_leg1 p₁ u).mpr hu_leg1
        have hx_seg2 : L₂.segIdx x = p₁ := L₁.moveLeg_segIdx_of_ne hu_leg1 p₁ hxu
        have hu_seg2 : L₂.segIdx u = p₁ := L₁.moveLeg_segIdx_self hu_leg1 p₁
        have hd1 : L₂.toSimpleGraph.dist u x = 1 := by
          rw [L₂.dist_toSimpleGraph hvw, hx_seg2, hu_seg2]
          simp [hu_leg2, hx_not_leg2]
        rw [hd1]; exact dist_ge_one_of_ne L hvw
      · by_cases hwu : w = u
        · subst hwu
          have hvx : v = x := (hleaf v).mp he.symm
          subst hvx
          have hx_not_leg2 : ¬L₂.IsLeg x := by
            rw [L₁.moveLeg_isLeg hu_leg1 p₁, deleteZeroLegSpine_isLeg_iff]
            rintro (h | h)
            · exact hxu h
            · exact L.not_isLeg_spineVert p h
          have hu_leg2 : L₂.IsLeg u := (L₁.moveLeg_isLeg hu_leg1 p₁ u).mpr hu_leg1
          have hx_seg2 : L₂.segIdx x = p₁ := L₁.moveLeg_segIdx_of_ne hu_leg1 p₁ hxu
          have hu_seg2 : L₂.segIdx u = p₁ := L₁.moveLeg_segIdx_self hu_leg1 p₁
          have hd1 : L₂.toSimpleGraph.dist x u = 1 := by
            rw [L₂.dist_toSimpleGraph hvw, hx_seg2, hu_seg2]
            simp [hu_leg2, hx_not_leg2]
          rw [hd1]; exact dist_ge_one_of_ne L hvw
        · have hd_eq : L₂.toSimpleGraph.dist v w = L₁.toSimpleGraph.dist v w := by
            rw [L₂.dist_toSimpleGraph hvw, L₁.dist_toSimpleGraph hvw,
              L₁.moveLeg_segIdx_of_ne hu_leg1 p₁ hvu, L₁.moveLeg_segIdx_of_ne hu_leg1 p₁ hwu,
              L₁.moveLeg_isLeg hu_leg1 p₁ v, L₁.moveLeg_isLeg hu_leg1 p₁ w]
          rw [hd_eq]
          have hdel := deleteZeroLegSpine_dist L q hq_lt h0 hvw
          dsimp only at hdel
          rw [ite_eq_right hvu, ite_eq_right hwu] at hdel
          change (deleteZeroLegSpine L q hq_lt h0).toSimpleGraph.dist v w ≤ L.toSimpleGraph.dist v w
          omega
  -- 3. Preservation of equal `segIdx` for vertices `≠ u`, plus `L₂.segIdx u = L₂.segIdx x`
  refine ⟨L₂, hdeg2, hcost2, fun v hvu y hvy ↦ ?_, ?_⟩
  · have hyu : y ≠ u := fun h ↦ by
      subst h
      have hseg_eq : L.segIdx v = q := hvy.trans (L.segIdx_spineVert q)
      exact hvu (deleteZeroLegSpine_eq_spineVert_of_segIdx_eq h0 hseg_eq)
    rw [L₁.moveLeg_segIdx_of_ne hu_leg1 p₁ hvu, L₁.moveLeg_segIdx_of_ne hu_leg1 p₁ hyu]
    apply Fin.ext
    rw [deleteZeroLegSpine_segIdx_val, deleteZeroLegSpine_segIdx_val, hvy]
  · rw [L₁.moveLeg_segIdx_self hu_leg1 p₁, L₁.moveLeg_segIdx_of_ne hu_leg1 p₁ hxu]

/-- **Claim (b)** (`main.tex:1648-1664`): there exists an optimal `(ticDelta n B + 2)`-degree
caterpillar layout `L` in which every `ℬ`-vertex is on the spine and every `ℬ`-leaf lies in its
parent's segment. -/
theorem exists_opt_layout_B_leaves_together {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (3 * n) → ℕ} {B : ℕ} (hB : 3 * n + 1 ≤ B)
    (hsum : ∑ i : Fin (3 * n), a i = n * B) (ha_pos : ∀ i, 1 ≤ a i)
    {C₀ : SimpleGraph (TiCV a B)}
    (hC₀_deg : IsDegreeCaterpillar (ticDelta n B + 2) C₀)
    (hC₀_cost : graphCost (ticTree hn a B) C₀ ≤ ticTargetW n B) :
    ∃ L : CaterpillarLayout (TiCV a B),
      IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
        (ticTree hn a B) L.toSimpleGraph ∧
      graphCost (ticTree hn a B) L.toSimpleGraph ≤ ticTargetW n B ∧
      (∀ j : Fin n, L.IsSpine (.beta j)) ∧
      (∀ k : Fin (ticK1 n B), L.IsSpine (.betaStar k)) ∧
      (∀ j r, L.segIdx (.betaLeaf j r) = L.segIdx (.beta j)) ∧
      (∀ k r, L.segIdx (.betaStarLeaf k r) = L.segIdx (.betaStar k)) := by
  classical
  have hne : (degreeCaterpillars (TiCV a B) (ticDelta n B + 2)).Nonempty :=
    ⟨C₀, mem_degreeCaterpillars.mpr hC₀_deg⟩
  obtain ⟨Copt, hoptC⟩ := exists_isOptimalFor hne (ticTree hn a B)
  have hcatC : IsCaterpillar Copt :=
    (isDegreeCaterpillar_iff.mp (mem_degreeCaterpillars.mp (isOptimalFor_iff.mp hoptC).1)).1
  obtain ⟨L₀, hL₀⟩ := CaterpillarLayout.exists_layout_of_isCaterpillar hcatC
  have hoptL₀ : IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
      (ticTree hn a B) L₀.toSimpleGraph := by rwa [hL₀]
  -- Strong induction on `m = misplacedBLeaves L`
  suffices hInd : ∀ m : ℕ, ∀ L : CaterpillarLayout (TiCV a B),
      misplacedBLeaves L = m →
      IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
        (ticTree hn a B) L.toSimpleGraph →
      ∃ L' : CaterpillarLayout (TiCV a B),
        IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
          (ticTree hn a B) L'.toSimpleGraph ∧
        misplacedBLeaves L' = 0 by
    obtain ⟨L, hoptL, hzero⟩ := hInd (misplacedBLeaves L₀) L₀ rfl hoptL₀
    have hcostL : graphCost (ticTree hn a B) L.toSimpleGraph ≤ ticTargetW n B :=
      ((isOptimalFor_iff.mp hoptL).2 C₀ (mem_degreeCaterpillars.mpr hC₀_deg)).trans hC₀_cost
    obtain ⟨hsp_b, hsp_bs⟩ := tic_all_B_on_spine hn hB hsum ha_pos hoptL hcostL
    have hz1 : (Finset.univ.filter fun x : Fin n × Fin (ticK2 n B) ↦
        L.segIdx (.betaLeaf x.1 x.2) ≠ L.segIdx (.beta x.1)).card = 0 := by
      unfold misplacedBLeaves at hzero; omega
    have hz2 : (Finset.univ.filter fun x : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
        L.segIdx (.betaStarLeaf x.1 x.2) ≠ L.segIdx (.betaStar x.1)).card = 0 := by
      unfold misplacedBLeaves at hzero; omega
    refine ⟨L, hoptL, hcostL, hsp_b, hsp_bs, fun j r ↦ ?_, fun k r ↦ ?_⟩
    · by_contra hne'
      have hm : (j, r) ∈ Finset.univ.filter fun x : Fin n × Fin (ticK2 n B) ↦
          L.segIdx (.betaLeaf x.1 x.2) ≠ L.segIdx (.beta x.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
      have := Finset.card_pos.mpr ⟨_, hm⟩; omega
    · by_contra hne'
      have hm : (k, r) ∈ Finset.univ.filter
          fun x : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
          L.segIdx (.betaStarLeaf x.1 x.2) ≠ L.segIdx (.betaStar x.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
      have := Finset.card_pos.mpr ⟨_, hm⟩; omega
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro L hm hopt
    by_cases hm0 : m = 0
    · exact ⟨L, hopt, hm.trans hm0⟩
    have hcost : graphCost (ticTree hn a B) L.toSimpleGraph ≤ ticTargetW n B :=
      ((isOptimalFor_iff.mp hopt).2 C₀ (mem_degreeCaterpillars.mpr hC₀_deg)).trans hC₀_cost
    have hB_sp := tic_all_B_on_spine hn hB hsum ha_pos hopt hcost
    have hdegL : L.HasMaxDegree (ticDelta n B + 2) :=
      hasMaxDegree_of_isDegreeCaterpillar (mem_degreeCaterpillars.mp (isOptimalFor_iff.mp hopt).1)
    -- Extract a misplaced `ℬ`-leaf `ℓ` with parent `x ∈ ℬ`
    have hex_mis : ∃ (x ℓ : TiCV a B),
        ((∃ j r, x = .beta j ∧ ℓ = .betaLeaf j r) ∨
         (∃ k r, x = .betaStar k ∧ ℓ = .betaStarLeaf k r)) ∧
        L.segIdx ℓ ≠ L.segIdx x := by
      unfold misplacedBLeaves at hm
      by_cases h1 : 0 < (Finset.univ.filter fun x : Fin n × Fin (ticK2 n B) ↦
          L.segIdx (.betaLeaf x.1 x.2) ≠ L.segIdx (.beta x.1)).card
      · obtain ⟨⟨j, r⟩, hjr⟩ := Finset.card_pos.mp h1
        exact ⟨.beta j, .betaLeaf j r, Or.inl ⟨j, r, rfl, rfl⟩, (Finset.mem_filter.mp hjr).2⟩
      · have h2 : 0 < (Finset.univ.filter
            fun x : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
            L.segIdx (.betaStarLeaf x.1 x.2) ≠ L.segIdx (.betaStar x.1)).card := by omega
        obtain ⟨⟨k, r⟩, hkr⟩ := Finset.card_pos.mp h2
        exact ⟨.betaStar k, .betaStarLeaf k r, Or.inr ⟨k, r, rfl, rfl⟩,
          (Finset.mem_filter.mp hkr).2⟩
    obtain ⟨x, ℓ, hxℓ_kind, hseg_ne⟩ := hex_mis
    let p : Fin L.spine.length := L.segIdx x
    let q : Fin L.spine.length := L.segIdx ℓ
    have hsp_x : L.spineVert p = x := by
      rcases hxℓ_kind with ⟨j, _, rfl, _⟩ | ⟨k, _, rfl, _⟩
      · exact (L.isSpine_iff _).mp (hB_sp.1 j)
      · exact (L.isSpine_iff _).mp (hB_sp.2 k)
    have hdeg_l : (ticTree hn a B).degree ℓ = 1 := by
      rcases hxℓ_kind with ⟨j, r, _, rfl⟩ | ⟨k, r, _, rfl⟩
      · exact ticTree_degree_betaLeaf hn a B j r
      · exact ticTree_degree_betaStarLeaf hn a B k r
    have hpar_l : ticParent hn ℓ = some x := by
      rcases hxℓ_kind with ⟨j, r, rfl, rfl⟩ | ⟨k, r, rfl, rfl⟩ <;> rfl
    have hadj_l : ∀ v : TiCV a B, (ticTree hn a B).Adj ℓ v ↔ v = x := fun v ↦ by
      rw [ticTree_adj, hpar_l]
      rcases hxℓ_kind with ⟨j, r, rfl, rfl⟩ | ⟨k, r, rfl, rfl⟩ <;>
        (cases v <;>
          simp [ticParent_beta, ticParent_alpha, ticParent_alphaLeaf, ticParent_betaLeaf,
            ticParent_betaStar, ticParent_betaStarLeaf, eq_comm])
    -- Step A: if `(L.legs p).card < ticDelta n B`, we either contradict optimality or delete `q`
    by_cases hcap : (L.legs p).card < ticDelta n B
    · -- Helper: moving a leg `ℓ` to `p` strictly lowers cost, contradicting optimality
      have hcontra_leg : ∀ (L₁ : CaterpillarLayout (TiCV a B)),
          IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
            (ticTree hn a B) L₁.toSimpleGraph →
          L₁.IsLeg ℓ → L₁.IsSpine x → L₁.segIdx ℓ ≠ L₁.segIdx x →
          (L₁.legs (L₁.segIdx x)).card < ticDelta n B → False := by
        intro L₁ hopt1 hl1 hsx1 hne1 hcap1
        have hdeg1 := hasMaxDegree_of_isDegreeCaterpillar
          (mem_degreeCaterpillars.mp (isOptimalFor_iff.mp hopt1).1)
        let L₂ := L₁.moveLeg ℓ hl1 (L₁.segIdx x)
        have hdeg2 : L₂.HasMaxDegree (ticDelta n B + 2) :=
          moveLeg_hasMaxDegree L₁ hdeg1 hl1 (L₁.segIdx x) (by omega)
        have hmem2 : L₂.toSimpleGraph ∈ degreeCaterpillars (TiCV a B) (ticDelta n B + 2) :=
          mem_degreeCaterpillars.mpr
            (L₂.toSimpleGraph_isDegreeCaterpillar hdeg2 (Or.inl (by omega)))
        have hle_opt := (isOptimalFor_iff.mp hopt1).2 L₂.toSimpleGraph hmem2
        have hlt_cost : graphCost (ticTree hn a B) L₂.toSimpleGraph <
            graphCost (ticTree hn a B) L₁.toSimpleGraph := by
          rw [graphCost_eq_sum_edgeFinset, graphCost_eq_sum_edgeFinset]
          have hxl_edge : s(x, ℓ) ∈ (ticTree hn a B).edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact ((hadj_l x).mpr rfl).symm
          refine Finset.sum_lt_sum (fun e he ↦ ?_) ⟨s(x, ℓ), hxl_edge, ?_⟩
          · induction e using Sym2.ind with
            | _ u v =>
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
              have huv := (ticTree hn a B).ne_of_adj he
              dsimp only [Sym2.lift_mk]
              by_cases hu : u = ℓ
              · subst u
                have hvx : v = x := (hadj_l v).mp he
                subst v
                have hd2 : L₂.toSimpleGraph.dist ℓ x = 1 := by
                  rw [L₂.dist_toSimpleGraph huv, L₁.moveLeg_segIdx_self,
                    L₁.moveLeg_segIdx_of_ne hl1 _ huv.symm,
                    L₁.moveLeg_isLeg, L₁.moveLeg_isLeg]
                  simp [hl1, (L₁.isLeg_iff_not_isSpine x).not.mpr (not_not.mpr hsx1)]
                rw [hd2]; exact dist_ge_one_of_ne L₁ huv
              · by_cases hv : v = ℓ
                · subst v
                  have hux : u = x := (hadj_l u).mp he.symm
                  subst u
                  have hd2 : L₂.toSimpleGraph.dist x ℓ = 1 := by
                    rw [L₂.dist_toSimpleGraph huv, L₁.moveLeg_segIdx_self,
                      L₁.moveLeg_segIdx_of_ne hl1 _ huv,
                      L₁.moveLeg_isLeg, L₁.moveLeg_isLeg]
                    simp [hl1, (L₁.isLeg_iff_not_isSpine x).not.mpr (not_not.mpr hsx1)]
                  rw [hd2]; exact dist_ge_one_of_ne L₁ huv
                · rw [L₂.dist_toSimpleGraph huv, L₁.dist_toSimpleGraph huv,
                    L₁.moveLeg_segIdx_of_ne hl1 _ hu, L₁.moveLeg_segIdx_of_ne hl1 _ hv,
                    L₁.moveLeg_isLeg, L₁.moveLeg_isLeg]
          · dsimp only [Sym2.lift_mk]
            have hxl : x ≠ ℓ := fun h ↦ hne1 (by rw [h])
            have hd2 : L₂.toSimpleGraph.dist x ℓ = 1 := by
              rw [L₂.dist_toSimpleGraph hxl, L₁.moveLeg_segIdx_self,
                L₁.moveLeg_segIdx_of_ne hl1 _ hxl, L₁.moveLeg_isLeg, L₁.moveLeg_isLeg]
              simp [hl1, (L₁.isLeg_iff_not_isSpine x).not.mpr (not_not.mpr hsx1)]
            have hd1 : 2 ≤ L₁.toSimpleGraph.dist x ℓ := by
              rw [L₁.dist_toSimpleGraph hxl]
              have hval_ne : (L₁.segIdx x).val ≠ (L₁.segIdx ℓ).val := fun h ↦ hne1 (Fin.ext h.symm)
              simp only [hl1, ↓reduceIte]; omega
            omega
        omega
      by_cases hl_leg : L.IsLeg ℓ
      · exfalso
        exact hcontra_leg L hopt hl_leg (by rw [← hsp_x]; exact L.isSpine_spineVert p) hseg_ne hcap
      · have hl_sp : L.IsSpine ℓ := by
          by_contra hns; exact hl_leg ((L.isLeg_iff_not_isSpine ℓ).mpr hns)
        have hsp_l : L.spineVert q = ℓ := (L.isSpine_iff ℓ).mp hl_sp
        by_cases hq_legs : 0 < (L.legs q).card
        · -- Subcase 1b: swap `ℓ` with a leg `v ∈ L.legs q`
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hq_legs
          have hv_deg_le := (spine_degree_lemma_degree hopt q).1 v
            ((L.mem_segVerts q v).mpr ((L.mem_legs q v).mp hv).1)
          have hv_deg_pos := ticTree_degree_pos hn a B v
          have hv_deg_eq : (ticTree hn a B).degree v = (ticTree hn a B).degree (L.spineVert q) := by
            rw [hsp_l, hdeg_l] at hv_deg_le ⊢; omega
          have hopt1 := (spine_degree_lemma_degree hopt q).2 v
            ((L.mem_segVerts q v).mpr ((L.mem_legs q v).mp hv).1) hv_deg_eq
          rw [hsp_l] at hopt1
          let L₁ := L.swapVerts ℓ v
          have hvx : v ≠ x := fun h ↦ by
            have hmemx : x ∈ L.legs q := h ▸ hv
            exact hseg_ne ((L.mem_legs q x).mp hmemx).1.symm
          have hlv : ℓ ≠ v := by rw [← hsp_l]; exact ((L.mem_legs q v).mp hv).2.symm
          have hseg_v : L.segIdx v = q := ((L.mem_legs q v).mp hv).1
          have hl1 : L₁.IsLeg ℓ := by
            rw [CaterpillarLayout.isLeg_iff_not_isSpine, L.swapVerts_isSpine_iff,
              Equiv.swap_apply_left]
            exact (L.isLeg_iff_not_isSpine v).mp ((L.mem_legs_iff_isLeg q v).mp hv).2
          have hsx1 : L₁.IsSpine x := by
            rw [L.swapVerts_isSpine_iff,
              Equiv.swap_apply_of_ne_of_ne (fun h ↦ hseg_ne (by rw [h])) hvx.symm, ← hsp_x]
            exact L.isSpine_spineVert p
          have hseg1_l : (L₁.segIdx ℓ).val = q.val := by
            rw [L.swapVerts_segIdx_val, Equiv.swap_apply_left, hseg_v]
          have hseg1_x : (L₁.segIdx x).val = p.val := by
            rw [L.swapVerts_segIdx_val,
              Equiv.swap_apply_of_ne_of_ne (fun h ↦ hseg_ne (by rw [h])) hvx.symm]
          have hne1 : L₁.segIdx ℓ ≠ L₁.segIdx x := fun h ↦
            hseg_ne (Fin.ext (by rw [← hseg1_l, ← hseg1_x, h]))
          have hcap1 : (L₁.legs (L₁.segIdx x)).card < ticDelta n B := by
            have heq_card : (L₁.legs (L₁.segIdx x)).card = (L.legs p).card := by
              have hcard_map : L₁.legs (L₁.segIdx x) = (L.legs p).image (Equiv.swap ℓ v) := by
                ext z
                rw [L₁.mem_legs, Finset.mem_image]
                have hsp1_x : L₁.spineVert (L₁.segIdx x) = x := (L₁.isSpine_iff x).mp hsx1
                rw [hsp1_x]
                constructor
                · rintro ⟨hsz, hzx⟩
                  refine ⟨Equiv.swap ℓ v z, (L.mem_legs p _).mpr ⟨?_, ?_⟩,
                    Equiv.swap_apply_self _ _ _⟩
                  · apply Fin.ext
                    have h1 := congrArg Fin.val hsz
                    rw [hseg1_x, L.swapVerts_segIdx_val] at h1
                    exact h1
                  · intro heq; rw [hsp_x] at heq
                    exact hzx (by
                      have := congrArg (Equiv.swap ℓ v) heq
                      rw [Equiv.swap_apply_self,
                        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hseg_ne (by rw [h])) hvx.symm] at this
                      exact this)
                · rintro ⟨w, hw, rfl⟩
                  have hwp := (L.mem_legs p w).mp hw
                  have hwl : w ≠ ℓ := fun h ↦ hseg_ne (by rw [← h]; exact hwp.1)
                  have hwv : w ≠ v := fun h ↦ hseg_ne (by
                    change q = p; rw [← hseg_v, ← h]; exact hwp.1)
                  rw [Equiv.swap_apply_of_ne_of_ne hwl hwv]
                  refine ⟨Fin.ext ?_, by rw [← hsp_x]; exact hwp.2⟩
                  rw [hseg1_x, L.swapVerts_segIdx_val,
                    Equiv.swap_apply_of_ne_of_ne hwl hwv, hwp.1]
              rw [hcard_map, Finset.card_image_of_injective _ (Equiv.swap ℓ v).injective]
            omega
          exfalso; exact hcontra_leg L₁ hopt1 hl1 hsx1 hne1 hcap1
        · -- Subcase 1c: `(L.legs q).card = 0`; delete `q` (reversing first if `q` is last)
          have hq0 : (L.legs q).card = 0 := by omega
          have hstep_from : ∀ (L₀' : CaterpillarLayout (TiCV a B)),
              IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
                (ticTree hn a B) L₀'.toSimpleGraph →
              misplacedBLeaves L₀' = m →
              (∀ j : Fin n, L₀'.IsSpine (.beta j)) ∧
                (∀ k : Fin (ticK1 n B), L₀'.IsSpine (.betaStar k)) →
              L₀'.IsSpine ℓ →
              (L₀'.segIdx ℓ).val + 1 < L₀'.spine.length →
              (L₀'.legs (L₀'.segIdx ℓ)).card = 0 →
              L₀'.segIdx ℓ ≠ L₀'.segIdx x →
              (L₀'.legs (L₀'.segIdx x)).card < ticDelta n B →
              ∃ L' : CaterpillarLayout (TiCV a B),
                IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
                  (ticTree hn a B) L'.toSimpleGraph ∧
                misplacedBLeaves L' = 0 := by
            intro L₀' hopt0' hm0' hB0' hl_sp0' hq_lt0' hq0' hne0' hcap0'
            have hdeg0' := hasMaxDegree_of_isDegreeCaterpillar
              (mem_degreeCaterpillars.mp (isOptimalFor_iff.mp hopt0').1)
            have hsp_l0' : L₀'.spineVert (L₀'.segIdx ℓ) = ℓ := (L₀'.isSpine_iff ℓ).mp hl_sp0'
            have hsp_x0' : L₀'.spineVert (L₀'.segIdx x) = x := by
              rcases hxℓ_kind with ⟨j, _, rfl, _⟩ | ⟨k, _, rfl, _⟩
              · exact (L₀'.isSpine_iff _).mp (hB0'.1 j)
              · exact (L₀'.isSpine_iff _).mp (hB0'.2 k)
            obtain ⟨L₂, hdeg2, hcost2, hpres2, hjoin2⟩ :=
              deleteZeroLeg_attach_step hn L₀' hdeg0' (L₀'.segIdx x) (L₀'.segIdx ℓ)
                hq_lt0' hq0' hne0'.symm hcap0' (by rw [hsp_l0', hsp_x0']; exact hadj_l)
            have hopt2 : IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
                (ticTree hn a B) L₂.toSimpleGraph := by
              refine isOptimalFor_iff.mpr
                ⟨mem_degreeCaterpillars.mpr
                  (L₂.toSimpleGraph_isDegreeCaterpillar hdeg2 (Or.inl (by omega))),
                  fun H' hH' ↦ hcost2.trans ((isOptimalFor_iff.mp hopt0').2 H' hH')⟩
            rw [hsp_l0'] at hpres2
            rw [hsp_l0', hsp_x0'] at hjoin2
            have hlt_mis : misplacedBLeaves L₂ < misplacedBLeaves L₀' := by
              unfold misplacedBLeaves
              have hsub1 : (Finset.univ.filter fun y : Fin n × Fin (ticK2 n B) ↦
                  L₂.segIdx (.betaLeaf y.1 y.2) ≠ L₂.segIdx (.beta y.1)) ⊆
                  (Finset.univ.filter fun y : Fin n × Fin (ticK2 n B) ↦
                  L₀'.segIdx (.betaLeaf y.1 y.2) ≠ L₀'.segIdx (.beta y.1)) := by
                intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                intro heq
                by_cases hyl : TiCV.betaLeaf y.1 y.2 = ℓ
                · rcases hxℓ_kind with ⟨j, r, rfl, rfl⟩ | ⟨k, r, rfl, rfl⟩
                  · cases hyl; exact hy hjoin2
                  · cases hyl
                · exact hy (hpres2 _ hyl _ heq)
              have hsub2 : (Finset.univ.filter
                  fun y : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
                  L₂.segIdx (.betaStarLeaf y.1 y.2) ≠ L₂.segIdx (.betaStar y.1)) ⊆
                  (Finset.univ.filter
                  fun y : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
                  L₀'.segIdx (.betaStarLeaf y.1 y.2) ≠ L₀'.segIdx (.betaStar y.1)) := by
                intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                intro heq
                by_cases hyl : TiCV.betaStarLeaf y.1 y.2 = ℓ
                · rcases hxℓ_kind with ⟨j, r, rfl, rfl⟩ | ⟨k, r, rfl, rfl⟩
                  · cases hyl
                  · cases hyl; exact hy hjoin2
                · exact hy (hpres2 _ hyl _ heq)
              rcases hxℓ_kind with ⟨j, r, rfl, rfl⟩ | ⟨k, r, rfl, rfl⟩
              · have hss : (Finset.univ.filter fun y : Fin n × Fin (ticK2 n B) ↦
                    L₂.segIdx (.betaLeaf y.1 y.2) ≠ L₂.segIdx (.beta y.1)) ⊂
                    (Finset.univ.filter fun y : Fin n × Fin (ticK2 n B) ↦
                    L₀'.segIdx (.betaLeaf y.1 y.2) ≠ L₀'.segIdx (.beta y.1)) :=
                  Finset.ssubset_iff_of_subset hsub1 |>.mpr ⟨(j, r),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0'⟩,
                    fun h ↦ (Finset.mem_filter.mp h).2 hjoin2⟩
                have hc1 := Finset.card_lt_card hss
                have hc2 := Finset.card_le_card hsub2
                omega
              · have hss : (Finset.univ.filter
                    fun y : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
                    L₂.segIdx (.betaStarLeaf y.1 y.2) ≠ L₂.segIdx (.betaStar y.1)) ⊂
                    (Finset.univ.filter
                    fun y : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
                    L₀'.segIdx (.betaStarLeaf y.1 y.2) ≠ L₀'.segIdx (.betaStar y.1)) :=
                  Finset.ssubset_iff_of_subset hsub2 |>.mpr ⟨(k, r),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0'⟩,
                    fun h ↦ (Finset.mem_filter.mp h).2 hjoin2⟩
                have hc1 := Finset.card_le_card hsub1
                have hc2 := Finset.card_lt_card hss
                omega
            exact ih (misplacedBLeaves L₂) (by omega) L₂ rfl hopt2
          by_cases hq_lt : q.val + 1 < L.spine.length
          · exact hstep_from L hopt hm hB_sp hl_sp hq_lt hq0 hseg_ne hcap
          · -- Reverse `L` so `q` moves to index `0 < L.spine.length - 1`
            have hlen_ge2 : 2 ≤ L.spine.length := by
              have : q.val ≠ p.val := fun h ↦ hseg_ne (Fin.ext h)
              have := q.isLt; have := p.isLt; omega
            have hq_last : q.val = L.spine.length - 1 := by have := q.isLt; omega
            have hopt_rev : IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
                (ticTree hn a B) L.reverse.toSimpleGraph := by
              rw [L.reverse_toSimpleGraph]; exact hopt
            have hsp_rev : ∀ v, L.reverse.IsSpine v ↔ L.IsSpine v := fun v ↦ by
              rw [L.reverse.isSpine_iff_mem_spine, L.isSpine_iff_mem_spine, L.reverse_spine,
                List.mem_reverse]
            have hlegs_rev : ∀ i : Fin L.spine.length,
                (L.reverse.legs ⟨L.spine.length - 1 - i.val,
                  by rw [L.reverse_spine_length]; omega⟩).card = (L.legs i).card := by
              intro i
              congr 1; ext z
              rw [L.reverse.mem_legs, L.mem_legs]
              have hsp_eq : L.reverse.spineVert ⟨L.spine.length - 1 - i.val,
                  by rw [L.reverse_spine_length]; omega⟩ = L.spineVert i := by
                rw [L.reverse_spineVert_eq]
                congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
              rw [hsp_eq]
              refine and_congr_left fun _ ↦ ⟨fun h ↦ Fin.ext ?_, fun h ↦ Fin.ext ?_⟩
              · have hv := congrArg Fin.val h; rw [L.reverse_segIdx_val] at hv
                dsimp only at hv
                have := (L.segIdx z).isLt; have := i.isLt; omega
              · rw [L.reverse_segIdx_val, h]
            refine hstep_from L.reverse hopt_rev (by rw [misplacedBLeaves_reverse, hm])
              ⟨fun j ↦ (hsp_rev _).mpr (hB_sp.1 j), fun k ↦ (hsp_rev _).mpr (hB_sp.2 k)⟩
              ((hsp_rev ℓ).mpr hl_sp) ?_ ?_ ?_ ?_
            · rw [L.reverse_segIdx_val, L.reverse_spine_length]; omega
            · exact hlegs_rev q |>.trans hq0
            · intro h; have hv := congrArg Fin.val h
              rw [L.reverse_segIdx_val, L.reverse_segIdx_val] at hv
              have := q.isLt; have := p.isLt
              exact hseg_ne (Fin.ext (by omega))
            · exact (hlegs_rev p).trans_lt hcap
    · -- Step B: `ticDelta n B ≤ (L.legs p).card`; swap `ℓ` with a non-`x`-leaf tree-leaf in `p`
      push Not at hcap
      -- Count non-`x`-leaf, non-`alpha` vertices in `L.legs p`
      let xLeaves : Finset (TiCV a B) :=
        match x with
        | .beta j => (Finset.univ : Finset (Fin (ticK2 n B))).image (.betaLeaf j)
        | .betaStar k =>
          (Finset.univ : Finset (Fin (ticK2 n B + B - 3 * n - 1))).image (.betaStarLeaf k)
        | _ => ∅
      have hxLeaves_inter_le : (L.legs p ∩ xLeaves).card + 3 * n + 1 < (L.legs p).card := by
        have hlt_x : (L.legs p ∩ xLeaves).card < xLeaves.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.inter_subset_right |>.mpr
            ⟨ℓ, ?_, fun h ↦ hseg_ne ((L.mem_legs p ℓ).mp (Finset.mem_inter.mp h).1).1⟩)
          rcases hxℓ_kind with ⟨j, r, rfl, rfl⟩ | ⟨k, r, rfl, rfl⟩
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
        rcases hxℓ_kind with ⟨j, _, rfl, _⟩ | ⟨k, _, rfl, _⟩
        · have hcx : xLeaves.card = ticK2 n B := by
            simp only [xLeaves]
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
              Finset.card_univ, Fintype.card_fin]
          rw [ticDelta_eq] at hcap; omega
        · have hcx : xLeaves.card = ticK2 n B + B - 3 * n - 1 := by
            simp only [xLeaves]
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
              Finset.card_univ, Fintype.card_fin]
          rw [ticDelta_eq] at hcap; omega
      let alphas : Finset (TiCV a B) := (Finset.univ : Finset (Fin (3 * n))).image TiCV.alpha
      have halphas_card : alphas.card = 3 * n := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
          Finset.card_univ, Fintype.card_fin]
      have hrem_pos : 0 < (L.legs p \ (xLeaves ∪ alphas)).card := by
        have h1 : (L.legs p ∩ (xLeaves ∪ alphas)).card ≤
            (L.legs p ∩ xLeaves).card + alphas.card := by
          calc (L.legs p ∩ (xLeaves ∪ alphas)).card
              = ((L.legs p ∩ xLeaves) ∪ (L.legs p ∩ alphas)).card := by
                rw [Finset.inter_union_distrib_left]
            _ ≤ (L.legs p ∩ xLeaves).card + (L.legs p ∩ alphas).card := Finset.card_union_le _ _
            _ ≤ (L.legs p ∩ xLeaves).card + alphas.card :=
                Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
        have h2 := Finset.card_sdiff_add_card_inter (L.legs p) (xLeaves ∪ alphas)
        omega
      obtain ⟨v, hv_sdiff⟩ := Finset.card_pos.mp hrem_pos
      have hv_leg : v ∈ L.legs p := (Finset.mem_sdiff.mp hv_sdiff).1
      have hv_not : v ∉ xLeaves ∪ alphas := (Finset.mem_sdiff.mp hv_sdiff).2
      have hv_not_xL : v ∉ xLeaves := fun h ↦ hv_not (Finset.mem_union_left _ h)
      have hv_not_a : v ∉ alphas := fun h ↦ hv_not (Finset.mem_union_right _ h)
      have hv_isLeg : L.IsLeg v := ((L.mem_legs_iff_isLeg p v).mp hv_leg).2
      -- `v` is a tree-leaf whose unique parent `u` satisfies `u ≠ x`, `u ≠ ℓ`, `v ≠ ℓ`, `v ≠ x`
      have hv_leaf_info : ∃ u : TiCV a B,
          (∀ w : TiCV a B, (ticTree hn a B).Adj v w ↔ w = u) ∧ u ≠ x ∧ u ≠ ℓ ∧ v ≠ ℓ ∧ v ≠ x := by
        have hv_ne_l : v ≠ ℓ := fun h ↦ hseg_ne (h ▸ ((L.mem_legs p v).mp hv_leg).1)
        have hv_ne_x : v ≠ x := by rw [← hsp_x]; exact ((L.mem_legs p v).mp hv_leg).2
        cases hv_eq : v with
        | alpha i => exact absurd (hv_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hv_not_a
        | beta j => exact absurd (hB_sp.1 j) ((L.isLeg_iff_not_isSpine _).mp (hv_eq ▸ hv_isLeg))
        | betaStar k =>
          exact absurd (hB_sp.2 k) ((L.isLeg_iff_not_isSpine _).mp (hv_eq ▸ hv_isLeg))
        | alphaLeaf i r =>
          refine ⟨.alpha i, fun w ↦ by
            rw [ticTree_adj]; cases w <;>
              simp [ticParent_beta, ticParent_alpha, ticParent_alphaLeaf, ticParent_betaLeaf,
                ticParent_betaStar, ticParent_betaStarLeaf, eq_comm], ?_, ?_,
            hv_eq ▸ hv_ne_l, hv_eq ▸ hv_ne_x⟩
          · rcases hxℓ_kind with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp
          · rcases hxℓ_kind with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
        | betaLeaf j r =>
          refine ⟨.beta j, fun w ↦ by
            rw [ticTree_adj]; cases w <;>
              simp [ticParent_beta, ticParent_alpha, ticParent_alphaLeaf, ticParent_betaLeaf,
                ticParent_betaStar, ticParent_betaStarLeaf, eq_comm], ?_, ?_,
            hv_eq ▸ hv_ne_l, hv_eq ▸ hv_ne_x⟩
          · intro heq; subst heq
            exact hv_not_xL (hv_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
          · rcases hxℓ_kind with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
        | betaStarLeaf k r =>
          refine ⟨.betaStar k, fun w ↦ by
            rw [ticTree_adj]; cases w <;>
              simp [ticParent_beta, ticParent_alpha, ticParent_alphaLeaf, ticParent_betaLeaf,
                ticParent_betaStar, ticParent_betaStarLeaf, eq_comm], ?_, ?_,
            hv_eq ▸ hv_ne_l, hv_eq ▸ hv_ne_x⟩
          · intro heq; subst heq
            exact hv_not_xL (hv_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
          · rcases hxℓ_kind with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
      obtain ⟨u, hadj_v, hux, hul, hvl, hvx⟩ := hv_leaf_info
      have hxl : x ≠ ℓ := fun h ↦ hseg_ne (by rw [h])
      have huv : u ≠ v := (ticTree hn a B).ne_of_adj ((hadj_v u).mpr rfl).symm
      let L' := L.swapVerts ℓ v
      -- `L'` is in `degreeCaterpillars` (isomorphic to `L`)
      have hmem' : L'.toSimpleGraph ∈ degreeCaterpillars (TiCV a B) (ticDelta n B + 2) :=
        mem_degreeCaterpillars.mpr ((isDegreeCaterpillar_iso (L.swapVertsIso ℓ v)).mp
          (mem_degreeCaterpillars.mp (isOptimalFor_iff.mp hopt).1))
      -- Cost does not increase: edges outside `{ℓ, v}` are unchanged; `{x, ℓ}` & `{u, v}` stay
      have hcost' : graphCost (ticTree hn a B) L'.toSimpleGraph ≤
          graphCost (ticTree hn a B) L.toSimpleGraph := by
        rw [graphCost_eq_sum_edgeFinset, graphCost_eq_sum_edgeFinset]
        have hdist_sw : ∀ a₁ b₁ : TiCV a B,
            L'.toSimpleGraph.dist a₁ b₁ =
              L.toSimpleGraph.dist (Equiv.swap ℓ v a₁) (Equiv.swap ℓ v b₁) :=
          fun a₁ b₁ ↦ L.dist_swapVerts ℓ v a₁ b₁
        have he1 : s(x, ℓ) ∈ (ticTree hn a B).edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact ((hadj_l x).mpr rfl).symm
        have he2 : s(u, v) ∈ (ticTree hn a B).edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact ((hadj_v u).mpr rfl).symm
        have he_ne : s(x, ℓ) ≠ s(u, v) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hux h1.symm
          · exact hul h2.symm
        let pairE : Finset (Sym2 (TiCV a B)) := {s(x, ℓ), s(u, v)}
        have hpair_sub : pairE ⊆ (ticTree hn a B).edgeFinset := by
          intro e he; simp only [pairE, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> assumption
        rw [← Finset.sum_sdiff hpair_sub, ← Finset.sum_sdiff hpair_sub]
        have hrest_eq : ∑ e ∈ (ticTree hn a B).edgeFinset \ pairE,
              Sym2.lift ⟨L'.toSimpleGraph.dist, fun _ _ ↦ SimpleGraph.dist_comm⟩ e =
            ∑ e ∈ (ticTree hn a B).edgeFinset \ pairE,
              Sym2.lift ⟨L.toSimpleGraph.dist, fun _ _ ↦ SimpleGraph.dist_comm⟩ e := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have he_in := (Finset.mem_sdiff.mp he).1
          have he_not := (Finset.mem_sdiff.mp he).2
          induction e using Sym2.ind with
          | _ a₁ b₁ =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he_in
            simp only [pairE, Finset.mem_insert, Finset.mem_singleton, not_or] at he_not
            have ha_l : a₁ ≠ ℓ := fun h ↦ by
              subst h; have := (hadj_l b₁).mp he_in; subst this
              exact he_not.1 Sym2.eq_swap
            have hb_l : b₁ ≠ ℓ := fun h ↦ by
              subst h; have := (hadj_l a₁).mp he_in.symm; subst this
              exact he_not.1 rfl
            have ha_v : a₁ ≠ v := fun h ↦ by
              subst h; have := (hadj_v b₁).mp he_in; subst this
              exact he_not.2 Sym2.eq_swap
            have hb_v : b₁ ≠ v := fun h ↦ by
              subst h; have := (hadj_v a₁).mp he_in.symm; subst this
              exact he_not.2 rfl
            dsimp only [Sym2.lift_mk]
            rw [hdist_sw, Equiv.swap_apply_of_ne_of_ne ha_l ha_v,
              Equiv.swap_apply_of_ne_of_ne hb_l hb_v]
        have hpair_le : ∑ e ∈ pairE,
              Sym2.lift ⟨L'.toSimpleGraph.dist, fun _ _ ↦ SimpleGraph.dist_comm⟩ e ≤
            ∑ e ∈ pairE,
              Sym2.lift ⟨L.toSimpleGraph.dist, fun _ _ ↦ SimpleGraph.dist_comm⟩ e := by
          simp only [pairE, Finset.sum_pair he_ne, Sym2.lift_mk]
          rw [hdist_sw x ℓ, hdist_sw u v,
            Equiv.swap_apply_of_ne_of_ne hxl hvx.symm, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hul huv, Equiv.swap_apply_right]
          have hdxv : L.toSimpleGraph.dist x v = 1 := by
            rw [L.dist_toSimpleGraph hvx.symm, ((L.mem_legs p v).mp hv_leg).1]
            simp [p, hv_isLeg, show ¬L.IsLeg x from by rw [← hsp_x]; exact L.not_isLeg_spineVert p]
          have hduv : L.toSimpleGraph.dist u v = L.toSimpleGraph.dist u x + 1 := by
            rw [← hsp_x]; exact dist_to_leg_eq_add_one L hv_leg huv (by rw [hsp_x]; exact hux)
          have htri := dist_triangle_layout L u x ℓ
          omega
        exact Nat.add_le_add (le_of_eq hrest_eq) hpair_le
      have hopt' : IsOptimalFor (degreeCaterpillars (TiCV a B) (ticDelta n B + 2))
          (ticTree hn a B) L'.toSimpleGraph :=
        isOptimalFor_iff.mpr
          ⟨hmem', fun H' hH' ↦ hcost'.trans ((isOptimalFor_iff.mp hopt).2 H' hH')⟩
      -- Strictly fewer misplaced `ℬ`-leaves in `L'`
      have hseg'_eq : ∀ z : TiCV a B, (L'.segIdx z).val = (L.segIdx (Equiv.swap ℓ v z)).val :=
        fun z ↦ L.swapVerts_segIdx_val ℓ v z
      have hB_fix : ∀ y : TiCV a B, (∃ j, y = .beta j) ∨ (∃ k, y = .betaStar k) →
          y ≠ ℓ ∧ y ≠ v := fun y hy ↦ by
        rcases hy with ⟨j, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨by rcases hxℓ_kind with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp,
            fun h ↦ (L.isLeg_iff_not_isSpine _).mp (h ▸ hv_isLeg) (hB_sp.1 j)⟩
        · exact ⟨by rcases hxℓ_kind with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp,
            fun h ↦ (L.isLeg_iff_not_isSpine _).mp (h ▸ hv_isLeg) (hB_sp.2 k)⟩
      have hlt_mis : misplacedBLeaves L' < misplacedBLeaves L := by
        unfold misplacedBLeaves
        have hv_was_mis : ∀ y : TiCV a B,
            ((∃ j, y = .beta j) ∨ (∃ k, y = .betaStar k)) → y ≠ x →
            L.segIdx v ≠ L.segIdx y := fun y hy hyx heq ↦ by
          have hv_p : L.segIdx v = p := ((L.mem_legs p v).mp hv_leg).1
          have hspy : L.spineVert (L.segIdx y) = y := by
            rcases hy with ⟨j, rfl⟩ | ⟨k, rfl⟩
            · exact (L.isSpine_iff _).mp (hB_sp.1 j)
            · exact (L.isSpine_iff _).mp (hB_sp.2 k)
          exact hyx (by rw [← hspy, ← heq, hv_p, hsp_x])
        have hjoin_l : L'.segIdx ℓ = L'.segIdx x := by
          apply Fin.ext; rw [hseg'_eq, hseg'_eq, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hxl hvx.symm, ((L.mem_legs p v).mp hv_leg).1]
        have hsub1 : (Finset.univ.filter fun y : Fin n × Fin (ticK2 n B) ↦
            L'.segIdx (.betaLeaf y.1 y.2) ≠ L'.segIdx (.beta y.1)) ⊆
            (Finset.univ.filter fun y : Fin n × Fin (ticK2 n B) ↦
            L.segIdx (.betaLeaf y.1 y.2) ≠ L.segIdx (.beta y.1)) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          intro heq
          by_cases hyl : TiCV.betaLeaf y.1 y.2 = ℓ
          · rcases hxℓ_kind with ⟨j, r, rfl, rfl⟩ | ⟨k, r, rfl, rfl⟩
            · cases hyl; exact hy hjoin_l
            · cases hyl
          · by_cases hyv : TiCV.betaLeaf y.1 y.2 = v
            · have hyx : TiCV.beta y.1 ≠ x := fun h ↦ by
                subst h; exact hv_not_xL (hyv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y.2))
              exact hv_was_mis (.beta y.1) (Or.inl ⟨y.1, rfl⟩) hyx (hyv ▸ heq)
            · apply hy; apply Fin.ext
              have hbf := hB_fix (.beta y.1) (Or.inl ⟨y.1, rfl⟩)
              rw [hseg'_eq, hseg'_eq, Equiv.swap_apply_of_ne_of_ne hyl hyv,
                Equiv.swap_apply_of_ne_of_ne hbf.1 hbf.2, heq]
        have hsub2 : (Finset.univ.filter
            fun y : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
            L'.segIdx (.betaStarLeaf y.1 y.2) ≠ L'.segIdx (.betaStar y.1)) ⊆
            (Finset.univ.filter
            fun y : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
            L.segIdx (.betaStarLeaf y.1 y.2) ≠ L.segIdx (.betaStar y.1)) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          intro heq
          by_cases hyl : TiCV.betaStarLeaf y.1 y.2 = ℓ
          · rcases hxℓ_kind with ⟨j, r, rfl, rfl⟩ | ⟨k, r, rfl, rfl⟩
            · cases hyl
            · cases hyl; exact hy hjoin_l
          · by_cases hyv : TiCV.betaStarLeaf y.1 y.2 = v
            · have hyx : TiCV.betaStar y.1 ≠ x := fun h ↦ by
                subst h; exact hv_not_xL (hyv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y.2))
              exact hv_was_mis (.betaStar y.1) (Or.inr ⟨y.1, rfl⟩) hyx (hyv ▸ heq)
            · apply hy; apply Fin.ext
              have hbf := hB_fix (.betaStar y.1) (Or.inr ⟨y.1, rfl⟩)
              rw [hseg'_eq, hseg'_eq, Equiv.swap_apply_of_ne_of_ne hyl hyv,
                Equiv.swap_apply_of_ne_of_ne hbf.1 hbf.2, heq]
        rcases hxℓ_kind with ⟨j, r, rfl, rfl⟩ | ⟨k, r, rfl, rfl⟩
        · have hss : (Finset.univ.filter fun y : Fin n × Fin (ticK2 n B) ↦
              L'.segIdx (.betaLeaf y.1 y.2) ≠ L'.segIdx (.beta y.1)) ⊂
              (Finset.univ.filter fun y : Fin n × Fin (ticK2 n B) ↦
              L.segIdx (.betaLeaf y.1 y.2) ≠ L.segIdx (.beta y.1)) :=
            Finset.ssubset_iff_of_subset hsub1 |>.mpr ⟨(j, r),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseg_ne⟩,
              fun h ↦ (Finset.mem_filter.mp h).2 hjoin_l⟩
          have hc1 := Finset.card_lt_card hss
          have hc2 := Finset.card_le_card hsub2
          omega
        · have hss : (Finset.univ.filter
              fun y : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
              L'.segIdx (.betaStarLeaf y.1 y.2) ≠ L'.segIdx (.betaStar y.1)) ⊂
              (Finset.univ.filter
              fun y : Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1) ↦
              L.segIdx (.betaStarLeaf y.1 y.2) ≠ L.segIdx (.betaStar y.1)) :=
            Finset.ssubset_iff_of_subset hsub2 |>.mpr ⟨(k, r),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseg_ne⟩,
              fun h ↦ (Finset.mem_filter.mp h).2 hjoin_l⟩
          have hc1 := Finset.card_le_card hsub1
          have hc2 := Finset.card_lt_card hss
          omega
      exact ih (misplacedBLeaves L') (by omega) L' rfl hopt'


end Papers.arxiv_2608_24510
