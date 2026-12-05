module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23490.ClusterTreePhases

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Level Cluster-Tree Contraction Theorem

This module completes the single-level cluster-tree potential engine on top of
`ClusterTreePhases.lean`:

* `run_phase2`: contracts short intra-component greedy-shortcut paths (Case 2A) and
  interior-to-large shortcut bridges (Case 2B-i) on skinny components.
* `single_level_contraction`: combines Phase 1a, Phase 1b, Phase 2, and the quotient spanning tree
  (`exists_quotient_spanning_tree`), yielding a new quotient weighted tree `(TQ, ωQ, w_e ∘ rep)`
  and covering center set `C` with potential bound
  `(C.card : ℝ) * L ≤ 3 * L + (2000 / ε) * (Ψ_old - Ψ_new)`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2603_23490

section Contraction

variable {U : Type*}

/-! ### Phase 2 Loop (Cases 2A and 2B-i) -/

private theorem run_phase2 [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {E : Finset (U × U)} {L ε : ℝ}
    (hL : 0 < L) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    (hgreedy : ∀ e ∈ E, (1 + ε) * L < treeDist hT ω w_e e.1 e.2) :
    ∀ n : ℕ, ∀ A : Finset U, A.card ≤ n →
      (∀ K ∈ treeComps hT A, ∀ x ∈ K,
        treeWeight T ω w_e (treeBall hT ω w_e K x (4 * L)) < 10 * L) →
      ∃ A_end blocks, ContractionRun hT ω w_e E L ε A A_end blocks ∧
        (∀ K ∈ treeComps hT A_end, ∀ x ∈ K,
          treeWeight T ω w_e (treeBall hT ω w_e K x (4 * L)) < 10 * L) ∧
        (∀ e ∈ E, ∀ K₁ ∈ largeComps hT ω w_e L A_end, ∀ K₂ ∈ largeComps hT ω w_e L A_end,
          e.1 ∈ K₁ → e.2 ∈ K₂ →
            (K₁ = K₂ → 12 * L < treeDist hT ω w_e e.1 e.2) ∧
            ∀ a₁ b₁ : U, a₁ ∈ K₁ → b₁ ∈ K₁ →
              (∀ x ∈ K₁, ∀ y ∈ K₁, treeDist hT ω w_e x y ≤ treeDist hT ω w_e a₁ b₁) →
              let p₁ := projOntoSubtree hT (isTreeSubtree_pathVerts hT a₁ b₁)
                ⟨a₁, left_mem_pathVerts hT a₁ b₁⟩ e.1
              treeDist hT ω w_e p₁ a₁ < 5 * L ∨ treeDist hT ω w_e p₁ b₁ < 5 * L) := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA hskinny
    have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA)
    subst hAe
    refine ⟨∅, [], contractionRun_nil hT ω w_e E L ε ∅, hskinny, fun _ _ K₁ hK₁ ↦ ?_⟩
    obtain ⟨x, hx, _⟩ := mem_treeComps.mp (mem_largeComps.mp hK₁).1
    simp at hx
  | succ n ih =>
    intro A hA hskinny
    have hskinny_sub : ∀ {A' : Finset U}, A' ⊆ A →
        ∀ K ∈ treeComps hT A', ∀ x ∈ K,
          treeWeight T ω w_e (treeBall hT ω w_e K x (4 * L)) < 10 * L := by
      intro A' hA' K' hK' x hxK'
      have hxA : x ∈ A := hA' (mem_treeComps_subset hT hK' hxK')
      let K := treeComp hT A x
      have hK_comp : K ∈ treeComps hT A := mem_treeComps.mpr ⟨x, hxA, rfl⟩
      have hK'_sub_K : K' ⊆ K := by
        rw [mem_treeComps_eq_of_mem hT hK' hxK']
        intro y hy
        obtain ⟨hyA', hxy⟩ := mem_treeComp.mp hy
        exact mem_treeComp.mpr ⟨hA' hyA', hxy.trans hA'⟩
      exact (treeWeight_mono hω0 hw0 (treeBall_mono hT ω w_e hK'_sub_K x (4 * L))).trans_lt
        (hskinny K hK_comp x (self_mem_treeComp hT hxA))
    by_cases h2A : ∃ e ∈ E, ∃ K ∈ largeComps hT ω w_e L A,
        e.1 ∈ K ∧ e.2 ∈ K ∧ treeDist hT ω w_e e.1 e.2 ≤ 12 * L
    · obtain ⟨⟨u, v⟩, heE, K, hK_lg, huK, hvK, huv_le⟩ := h2A
      have hK_comp := (mem_largeComps.mp hK_lg).1
      have hK_tree := mem_treeComps_isTreeSubtree hT hK_comp
      let S := pathVerts hT u v
      have hSK : S ⊆ K := hK_tree u huK v hvK
      have hSA : S ⊆ A := hSK.trans (mem_treeComps_subset hT hK_comp)
      have hWS : treeWeight T ω w_e S = treeDist hT ω w_e u v :=
        (treeDist_eq_treeWeight hT ω w_e u v).symm
      have hgr := hgreedy (u, v) heE
      let db : ℝ := (treeWeight T ω w_e S + (1 + ε / 16) * L) / 2 + (ε / 50) * L
      let b : ContractedBlock U := ⟨S, db⟩
      have hb_valid : ValidBlock hT ω w_e E L ε b := by
        refine ⟨⟨u, left_mem_pathVerts hT u v⟩, ?_, ?_, Or.inr (Or.inl ⟨u, v, heE, rfl, rfl⟩)⟩
        · have : 0 ≤ treeWeight T ω w_e S := treeWeight_nonneg hω0 hw0 S
          dsimp [b, db]; nlinarith
        · dsimp [b, db]; rw [hWS]; nlinarith
      have hexit : (largeComps hT ω w_e L (K \ S)).card ≤ 2 :=
        skinny_caterpillar_sdiff_le_two hT hL hε2 hω0 hωδ hw0 hwδ hK_tree ⟨u, huK⟩
          (isTreeSubtree_pathVerts hT u v) (hskinny K hK_comp)
      have hsdiff := card_largeComps_sdiff_le hT hK_lg hSK
      have hstep : 1 + ((largeComps hT ω w_e L (A \ S)).card : ℝ) ≤
          ((largeComps hT ω w_e L A).card : ℝ) +
            (1000 / (ε * L)) * (treeWeight T ω w_e S - db) := by
        have hpos : 0 < ε * L := mul_pos hε0 hL
        have hdrop : 0.4 * ε * L ≤ treeWeight T ω w_e S - db := by
          dsimp [db]; rw [hWS]; nlinarith
        have h1 : (1000 / (ε * L)) * (0.4 * ε * L) = 400 := by field_simp; ring
        have h2 : 400 ≤ (1000 / (ε * L)) * (treeWeight T ω w_e S - db) :=
          h1 ▸ mul_le_mul_of_nonneg_left hdrop (by positivity)
        have hexit_r : ((largeComps hT ω w_e L (K \ S)).card : ℝ) ≤ 2 := by exact_mod_cast hexit
        linarith
      have hcard_lt : (A \ S).card ≤ n := by
        have hlt : (A \ S).card < A.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
          intro heq
          exact (Finset.mem_sdiff.mp (heq ▸ (mem_treeComps_subset hT hK_comp huK))).2
            (left_mem_pathVerts hT u v)
        omega
      obtain ⟨A_end, bs, hrun, hsk_end, hfin⟩ :=
        ih (A \ S) hcard_lt (hskinny_sub Finset.sdiff_subset)
      exact ⟨A_end, b :: bs, contractionRun_cons_step hT hb_valid hSA hstep hrun, hsk_end, hfin⟩
    · push Not at h2A
      by_cases h2B : ∃ e ∈ E, ∃ K₁ ∈ largeComps hT ω w_e L A, ∃ K₂ ∈ largeComps hT ω w_e L A,
          e.1 ∈ K₁ ∧ e.2 ∈ K₂ ∧
          ∃ a₁ b₁ : U, a₁ ∈ K₁ ∧ b₁ ∈ K₁ ∧
            (∀ x ∈ K₁, ∀ y ∈ K₁, treeDist hT ω w_e x y ≤ treeDist hT ω w_e a₁ b₁) ∧
            let p₁ := projOntoSubtree hT (isTreeSubtree_pathVerts hT a₁ b₁)
              ⟨a₁, left_mem_pathVerts hT a₁ b₁⟩ e.1
            5 * L ≤ treeDist hT ω w_e p₁ a₁ ∧ 5 * L ≤ treeDist hT ω w_e p₁ b₁
      · obtain ⟨⟨u, v⟩, heE, K₁, hK₁_lg, K₂, hK₂_lg, huK₁, hvK₂, a₁, b₁, ha₁, hb₁, hdiam₁,
            hpa_ge, hpb_ge⟩ := h2B
        have hK₁_comp := (mem_largeComps.mp hK₁_lg).1
        have hK₂_comp := (mem_largeComps.mp hK₂_lg).1
        have hK₁_tree := mem_treeComps_isTreeSubtree hT hK₁_comp
        have hK₂_tree := mem_treeComps_isTreeSubtree hT hK₂_comp
        let p₁ := projOntoSubtree hT (isTreeSubtree_pathVerts hT a₁ b₁)
          ⟨a₁, left_mem_pathVerts hT a₁ b₁⟩ u
        have hp₁P : p₁ ∈ pathVerts hT a₁ b₁ := projOntoSubtree_mem hT _ _ u
        have hp₁K₁ : p₁ ∈ K₁ := hK₁_tree a₁ ha₁ b₁ hb₁ hp₁P
        have hhair : treeDist hT ω w_e u p₁ < 3.5 * L :=
          skinny_caterpillar_hair_lt hT hL hε2 hω0 hωδ hw0 hwδ hK₁_tree
            (hskinny K₁ hK₁_comp) ha₁ hb₁ hdiam₁ huK₁
        let B₁ := treeBall hT ω w_e K₁ p₁ (5 * L)
        let B₂ := treeBall hT ω w_e K₂ v (3 * L)
        have hB₁K₁ : B₁ ⊆ K₁ := treeBall_subset hT ω w_e K₁ p₁ (5 * L)
        have hB₂K₂ : B₂ ⊆ K₂ := treeBall_subset hT ω w_e K₂ v (3 * L)
        have hB₁_tree : IsTreeSubtree hT B₁ := treeBall_isTreeSubtree hT hω0 hw0 hK₁_tree p₁ (5 * L)
        have hB₂_tree : IsTreeSubtree hT B₂ := treeBall_isTreeSubtree hT hω0 hw0 hK₂_tree v (3 * L)
        have huB₁ : u ∈ B₁ := mem_treeBall.mpr ⟨huK₁, by rw [treeDist_comm]; linarith⟩
        have hp₁B₁ : p₁ ∈ B₁ :=
          mem_treeBall.mpr ⟨hp₁K₁, by rw [treeDist_self]; nlinarith [hωδ p₁]⟩
        have hvB₂ : v ∈ B₂ := mem_treeBall.mpr ⟨hvK₂, by rw [treeDist_self]; nlinarith [hωδ v]⟩
        have hdisj_B : Disjoint B₁ B₂ := by
          by_cases hKeq : K₁ = K₂
          · subst hKeq
            have huv_gt : 12 * L < treeDist hT ω w_e u v := h2A (u, v) heE K₁ hK₁_lg huK₁ hvK₂
            refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
            have h1 : treeDist hT ω w_e u v ≤ treeDist hT ω w_e u p₁ +
                (treeDist hT ω w_e p₁ z + treeDist hT ω w_e z v) :=
              (treeDist_triangle hT hω0 hw0 u p₁ v).trans
                (add_le_add le_rfl (treeDist_triangle hT hω0 hw0 p₁ z v))
            have h2 := (mem_treeBall.mp hz1).2
            have h3 : treeDist hT ω w_e z v ≤ 3 * L := by
              rw [treeDist_comm]; exact (mem_treeBall.mp hz2).2
            linarith
          · exact (treeComps_pairwiseDisjoint hT A hK₁_comp hK₂_comp hKeq).mono hB₁K₁ hB₂K₂
        have hWB₁ : 10 * L + treeDist hT ω w_e p₁ u - 6 * ((ε / 50) * L) ≤
            treeWeight T ω w_e B₁ := by
          have hδ0 : 0 ≤ (ε / 50) * L := by positivity
          have hδR : (ε / 50) * L ≤ 5 * L - 2 * ((ε / 50) * L) := by nlinarith
          obtain ⟨za, hzaP, hza_lo, hza_hi, _⟩ :=
            exists_first_ge_on_path hT hω0 hωδ hw0 hwδ hδR
              (by linarith : _ ≤ treeDist hT ω w_e p₁ a₁)
          obtain ⟨zb, hzbP, hzb_lo, hzb_hi, _⟩ :=
            exists_first_ge_on_path hT hω0 hωδ hw0 hwδ hδR
              (by linarith : _ ≤ treeDist hT ω w_e p₁ b₁)
          have hPu_B₁ : pathVerts hT p₁ u ⊆ B₁ := fun z hz ↦
            mem_treeBall.mpr ⟨hK₁_tree p₁ hp₁K₁ u huK₁ hz,
              (treeDist_mono_mem hT hω0 hw0 hz).trans (by rw [treeDist_comm]; linarith)⟩
          have hPa_B₁ : pathVerts hT p₁ za ⊆ B₁ := fun z hz ↦
            mem_treeBall.mpr ⟨hK₁_tree p₁ hp₁K₁ a₁ ha₁ (pathVerts_subset_of_mem hT hzaP hz),
              (treeDist_mono_mem hT hω0 hw0 hz).trans (by linarith)⟩
          have hPb_B₁ : pathVerts hT p₁ zb ⊆ B₁ := fun z hz ↦
            mem_treeBall.mpr ⟨hK₁_tree p₁ hp₁K₁ b₁ hb₁ (pathVerts_subset_of_mem hT hzbP hz),
              (treeDist_mono_mem hT hω0 hw0 hz).trans (by linarith)⟩
          have hp_on_ua : p₁ ∈ pathVerts hT u a₁ :=
            projOntoSubtree_mem_path hT _ _ u (left_mem_pathVerts hT a₁ b₁)
          have hp_on_ub : p₁ ∈ pathVerts hT u b₁ :=
            projOntoSubtree_mem_path hT _ _ u (right_mem_pathVerts hT a₁ b₁)
          have h3 := three_paths_weight_le hT hω0 hw0 hPu_B₁ hPa_B₁ hPb_B₁
            (fun z h1 h2 ↦ pathVerts_inter_eq_of_mem hT hp_on_ua z h1
              (pathVerts_subset_of_mem hT hzaP h2))
            (fun z h1 h2 ↦ pathVerts_inter_eq_of_mem hT hp_on_ub z h1
              (pathVerts_subset_of_mem hT hzbP h2))
            (fun z h1 h2 ↦ pathVerts_inter_eq_of_mem hT hp₁P z
              (pathVerts_subset_of_mem hT hzaP h1) (pathVerts_subset_of_mem hT hzbP h2))
          linarith [hωδ p₁]
        have hWB₂ : 3 * L - 2 * ((ε / 50) * L) ≤ treeWeight T ω w_e B₂ := by
          have hex_far : ∃ w ∈ K₂, 4 * L < treeDist hT ω w_e v w := by
            by_contra hno; push Not at hno
            have hsub : K₂ ⊆ treeBall hT ω w_e K₂ v (4 * L) := fun w hw ↦
              mem_treeBall.mpr ⟨hw, hno w hw⟩
            linarith [treeWeight_mono hω0 hw0 hsub, (mem_largeComps.mp hK₂_lg).2,
              hskinny K₂ hK₂_comp v hvK₂]
          obtain ⟨w, hwK₂, hw_far⟩ := hex_far
          have hδR : (ε / 50) * L ≤ 3 * L - 2 * ((ε / 50) * L) := by nlinarith
          obtain ⟨zv, hzvP, hzv_lo, hzv_hi, _⟩ :=
            exists_first_ge_on_path hT hω0 hωδ hw0 hwδ hδR
              (by nlinarith : 3 * L - 2 * ((ε / 50) * L) ≤ treeDist hT ω w_e v w)
          have hsub : pathVerts hT v zv ⊆ B₂ := fun z hz ↦
            mem_treeBall.mpr ⟨hK₂_tree v hvK₂ w hwK₂ (pathVerts_subset_of_mem hT hzvP hz),
              (treeDist_mono_mem hT hω0 hw0 hz).trans (by nlinarith)⟩
          have hle_w := treeWeight_mono hω0 hw0 hsub
          rw [← treeDist_eq_treeWeight] at hle_w
          exact hzv_lo.trans hle_w
        let S := B₁ ∪ B₂
        let db : ℝ := max (10 * L) ((9 + ε / 16) * L + treeDist hT ω w_e p₁ u)
        let b : ContractedBlock U := ⟨S, db⟩
        have hSA : S ⊆ A := Finset.union_subset (hB₁K₁.trans (mem_treeComps_subset hT hK₁_comp))
          (hB₂K₂.trans (mem_treeComps_subset hT hK₂_comp))
        have hb_valid : ValidBlock hT ω w_e E L ε b := by
          refine ⟨⟨u, Finset.mem_union_left _ huB₁⟩,
            le_trans (by positivity) (le_max_left _ _), ?_,
            Or.inr (Or.inr ⟨B₁, B₂, u, v, p₁, heE, rfl, hdisj_B, hB₁_tree, hB₂_tree, huB₁, hp₁B₁,
              hvB₂, fun x hx ↦ (mem_treeBall.mp hx).2, fun y hy ↦ (mem_treeBall.mp hy).2, rfl⟩)⟩
          refine max_le (by linarith) ?_
          rw [treeDist_comm hT ω w_e p₁ u]
          nlinarith
        have hq_inc : ((largeComps hT ω w_e L (A \ S)).card : ℝ) ≤
            ((largeComps hT ω w_e L A).card : ℝ) + 2 := by
          have hAS_eq : A \ S = (A \ B₁) \ B₂ := by
            ext z; simp only [S, Finset.mem_sdiff, Finset.mem_union]; tauto
          rw [hAS_eq]
          have hq1 : ((largeComps hT ω w_e L (A \ B₁)).card : ℝ) ≤
              ((largeComps hT ω w_e L A).card : ℝ) + 1 := by
            have h1 := card_largeComps_sdiff_le hT hK₁_lg hB₁K₁
            have h2 : (largeComps hT ω w_e L (K₁ \ B₁)).card ≤ 2 :=
              skinny_caterpillar_sdiff_le_two hT hL hε2 hω0 hωδ hw0 hwδ hK₁_tree ⟨u, huK₁⟩
                hB₁_tree (hskinny K₁ hK₁_comp)
            have h2r : ((largeComps hT ω w_e L (K₁ \ B₁)).card : ℝ) ≤ 2 := by exact_mod_cast h2
            linarith
          have hB₂_sub_AB₁ : B₂ ⊆ A \ B₁ := fun z hz ↦
            Finset.mem_sdiff.mpr ⟨mem_treeComps_subset hT hK₂_comp (hB₂K₂ hz),
              Finset.disjoint_right.mp hdisj_B hz⟩
          let K₂' := treeComp hT (A \ B₁) v
          have hK₂'_comp : K₂' ∈ treeComps hT (A \ B₁) :=
            mem_treeComps.mpr ⟨v, hB₂_sub_AB₁ hvB₂, rfl⟩
          have hB₂_sub_K₂' : B₂ ⊆ K₂' := fun z hz ↦
            mem_treeComp.mpr ⟨hB₂_sub_AB₁ hz, (hB₂_tree v hvB₂ z hz).trans hB₂_sub_AB₁⟩
          have hq2 : ((largeComps hT ω w_e L ((A \ B₁) \ B₂)).card : ℝ) ≤
              ((largeComps hT ω w_e L (A \ B₁)).card : ℝ) + 1 := by
            by_cases hlg : K₂' ∈ largeComps hT ω w_e L (A \ B₁)
            · have h1 := card_largeComps_sdiff_le hT hlg hB₂_sub_K₂'
              have h2 : (largeComps hT ω w_e L (K₂' \ B₂)).card ≤ 2 :=
                skinny_caterpillar_sdiff_le_two hT hL hε2 hω0 hωδ hw0 hwδ
                  (mem_treeComps_isTreeSubtree hT hK₂'_comp) ⟨v, hB₂_sub_K₂' hvB₂⟩
                  hB₂_tree (hskinny_sub Finset.sdiff_subset K₂' hK₂'_comp)
              have h2r : ((largeComps hT ω w_e L (K₂' \ B₂)).card : ℝ) ≤ 2 := by exact_mod_cast h2
              linarith
            · have hsub_lg : largeComps hT ω w_e L ((A \ B₁) \ B₂) ⊆
                  largeComps hT ω w_e L (A \ B₁) := by
                intro C hC
                obtain ⟨hC_comp, hCw⟩ := mem_largeComps.mp hC
                rcases Finset.mem_union.mp
                    (treeComps_sdiff_subset hT hK₂'_comp hB₂_sub_K₂' hC_comp) with h1 | h2
                · exact mem_largeComps.mpr ⟨Finset.mem_of_mem_erase h1, hCw⟩
                · exfalso
                  exact hlg (mem_largeComps.mpr ⟨hK₂'_comp, hCw.trans (treeWeight_mono hω0 hw0
                    ((mem_treeComps_subset hT h2).trans Finset.sdiff_subset))⟩)
              have hle : ((largeComps hT ω w_e L ((A \ B₁) \ B₂)).card : ℝ) ≤
                  ((largeComps hT ω w_e L (A \ B₁)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub_lg
              linarith
          linarith
        have hstep : 1 + ((largeComps hT ω w_e L (A \ S)).card : ℝ) ≤
            ((largeComps hT ω w_e L A).card : ℝ) +
              (1000 / (ε * L)) * (treeWeight T ω w_e S - db) := by
          have hWS : treeWeight T ω w_e B₁ + treeWeight T ω w_e B₂ ≤ treeWeight T ω w_e S :=
            treeWeight_union_ge_of_disjoint hw0 hdisj_B
          have hpu0 : 0 ≤ treeDist hT ω w_e p₁ u := treeDist_nonneg hT hω0 hw0 p₁ u
          have hdrop : 2 * L ≤ treeWeight T ω w_e S - db := by
            have hdb_le : db ≤ treeWeight T ω w_e S - 2 * L :=
              max_le (by nlinarith) (by nlinarith)
            linarith
          have hpos : 0 < ε * L := mul_pos hε0 hL
          have h1 : (1000 / (ε * L)) * (2 * L) = 2000 / ε := by field_simp; ring
          have h2 : 3 ≤ 2000 / ε := by rw [le_div_iff₀ hε0]; linarith
          have h3 : 3 ≤ (1000 / (ε * L)) * (treeWeight T ω w_e S - db) :=
            h2.trans (h1 ▸ mul_le_mul_of_nonneg_left hdrop (by positivity))
          linarith
        have hcard_lt : (A \ S).card ≤ n := by
          have hlt : (A \ S).card < A.card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
            intro heq
            exact (Finset.mem_sdiff.mp (heq ▸ (mem_treeComps_subset hT hK₁_comp huK₁))).2
              (Finset.mem_union_left _ huB₁)
          omega
        obtain ⟨A_end, bs, hrun, hsk_end, hfin⟩ :=
          ih (A \ S) hcard_lt (hskinny_sub Finset.sdiff_subset)
        exact ⟨A_end, b :: bs, contractionRun_cons_step hT hb_valid hSA hstep hrun, hsk_end, hfin⟩
      · push Not at h2B
        refine ⟨A, [], contractionRun_nil hT ω w_e E L ε A, hskinny, ?_⟩
        intro e heE K₁ hK₁ K₂ hK₂ he1 he2
        refine ⟨fun hKeq ↦ ?_, fun a₁ b₁ ha₁ hb₁ hdiam₁ ↦ ?_⟩
        · subst hKeq
          exact h2A e heE K₁ hK₁ he1 he2
        · intro p₁
          by_contra hboth
          push Not at hboth
          exact h2B e heE K₁ hK₁ K₂ hK₂ he1 he2 a₁ b₁ ha₁ hb₁ hdiam₁ hboth

/-! ### Helper: Small Component Covering and List-Fin Sum Bridge -/

private theorem sum_get_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℝ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    change ∑ i : Fin (t.length + 1), f ((a :: t).get i) = _
    rw [Fin.sum_univ_succ]
    exact congrArg (f a + ·) ih

private theorem exists_cover_of_small_comp [Finite U]
    {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {L ε : ℝ} (hL : 0 < L) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    {A_end : Finset U} {bs : List (ContractedBlock U)} (r₀ : U)
    (hcov_bs : ∀ u : U, u ∈ A_end ∨ ∃ b ∈ bs, u ∈ b.verts)
    {x : U} (hx_end : x ∈ A_end)
    (hsmall : treeWeight T ω w_e (treeComp hT A_end x) < 10 * L) :
    (treeDist hT ω w_e x r₀ ≤ 11 * L) ∨
      ∃ b ∈ bs, ∃ w ∈ b.verts, treeDist hT ω w_e x w ≤ 11 * L := by
  have := Fintype.ofFinite U
  classical
  let K := treeComp hT A_end x
  have hK_comp : K ∈ treeComps hT A_end := mem_treeComps.mpr ⟨x, hx_end, rfl⟩
  by_cases hU_eq : K = Finset.univ
  · left
    have hle : treeDist hT ω w_e x r₀ ≤ treeWeight T ω w_e K :=
      treeDist_le_treeWeight hT hω0 hw0 (by rw [hU_eq]; exact Finset.subset_univ _)
    linarith
  · right
    have hS_ne : (Finset.univ \ A_end).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hAeq : A_end = Finset.univ := Finset.eq_univ_of_forall fun y ↦ hempty (Finset.mem_univ y)
      have hK_u : K = Finset.univ := by ext y; simp [K, hAeq, mem_treeComp]
      exact hU_eq hK_u
    obtain ⟨y₀, hy₀⟩ := hS_ne
    have hy₀_not : y₀ ∉ A_end := (Finset.mem_sdiff.mp hy₀).2
    let bad := (pathVerts hT x y₀).filter fun z ↦ z ∉ A_end
    have hbad_ne : bad.Nonempty :=
      ⟨y₀, Finset.mem_filter.mpr ⟨right_mem_pathVerts hT _ _, hy₀_not⟩⟩
    obtain ⟨w, hw_bad, hw_min⟩ :=
      Finset.exists_min_image bad (fun z ↦ (treePath hT x z).length) hbad_ne
    obtain ⟨hw_path, hw_not_A⟩ := Finset.mem_filter.mp hw_bad
    have hwx : w ≠ x := fun h ↦ hw_not_A (h ▸ hx_end)
    cases hrev : treePath hT w x with
    | nil => exact (hwx rfl).elim
    | cons hadj q =>
      rename_i m
      have hm_path : m ∈ pathVerts hT x w := by
        rw [pathVerts_comm, mem_pathVerts, hrev]
        exact List.mem_cons_of_mem w (SimpleGraph.Walk.start_mem_support q)
      have hm_in_K : m ∈ K := by
        have hsub_m : pathVerts hT x m ⊆ A_end := by
          intro z hz
          by_contra hznot
          have hz_bad : z ∈ bad := Finset.mem_filter.mpr
            ⟨pathVerts_subset_of_mem hT hw_path (pathVerts_subset_of_mem hT hm_path hz), hznot⟩
          have hle := hw_min z hz_bad
          have hlt1 := treePath_length_lt_of_mem_ne hT (mem_pathVerts.mp hm_path) hadj.ne.symm
          have hlt2 : (treePath hT x z).length ≤ (treePath hT x m).length := by
            have hsp := treePath_append_of_mem hT (mem_pathVerts.mp hz)
            rw [← hsp, SimpleGraph.Walk.length_append]; omega
          omega
        exact mem_treeComp.mpr ⟨hsub_m (right_mem_pathVerts hT _ _), hsub_m⟩
      obtain ⟨b, hb, hwb⟩ := (hcov_bs w).resolve_left hw_not_A
      have hdist_w : treeDist hT ω w_e x w ≤ 11 * L := by
        have hstep := treeDist_step_le hT hω0 hw0 x hadj.symm
        have hdm : treeDist hT ω w_e x m ≤ treeWeight T ω w_e K :=
          treeDist_le_treeWeight hT hω0 hw0
            (mem_treeComps_isTreeSubtree hT hK_comp x (self_mem_treeComp hT hx_end) m hm_in_K)
        have hwe := hwδ s(m, w) (T.mem_edgeSet.mpr hadj.symm)
        have hωw := hωδ w
        nlinarith
      exact ⟨b, hb, w, hwb, hdist_w⟩

/-! ### Main Single-Level Contraction Theorem -/

/-- **Single-Level Contraction Theorem**: Given a finite weighted tree `(T, ω, w_e)` with
`0 ≤ ω, w_e ≤ (ε / 50) * L`, `0 < L`, `0 < ε ≤ 1 / 2`, and shortcut edges `E ⊆ U × U` with
`∀ (a, b) ∈ E, (1 + ε) * L < treeDist a b`, there exists a partition `π : U → Fin nQ` into nonempty
blocks (singletons or `ValidBlock`s), a quotient tree `TQ` on `Fin nQ` whose edges lift via `rep`
to cross-block edges of `T`, new vertex weights `ωQ` (`0 ≤ ωQ ≤ 20 L`), and a covering center set
`C : Finset U` such that every `(a, b) ∈ E` is within `11 L` of a vertex in the same new block as
some `z ∈ C`, and
`(C.card : ℝ) * L ≤ 3 * L + (2000 / ε) * (Ψ_old - Ψ_new)`. -/
theorem single_level_contraction [Fintype U] [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {E : Finset (U × U)} {L ε : ℝ}
    (hL : 0 < L) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    (hgreedy : ∀ e ∈ E, (1 + ε) * L < treeDist hT ω w_e e.1 e.2) :
    ∃ (nQ : ℕ) (π : U → Fin nQ) (TQ : SimpleGraph (Fin nQ))
      (rep : Sym2 (Fin nQ) → Sym2 U) (ωQ : Fin nQ → ℝ) (C : Finset U),
      Function.Surjective π ∧
      TQ.IsTree ∧
      (∀ e ∈ TQ.edgeSet, rep e ∈ T.edgeSet ∧ Sym2.map π (rep e) = e) ∧
      (∀ q : Fin nQ, 0 ≤ ωQ q ∧ ωQ q ≤ 20 * L) ∧
      (∀ q : Fin nQ,
        (∃ u : U, (Finset.univ.filter fun x ↦ π x = q) = {u} ∧ ωQ q = ω u) ∨
        ValidBlock hT ω w_e E L ε ⟨Finset.univ.filter fun x ↦ π x = q, ωQ q⟩) ∧
      (∀ e ∈ E, ∃ z ∈ C, ∃ w : U,
        (treeDist hT ω w_e e.1 w ≤ 11 * L ∨ treeDist hT ω w_e e.2 w ≤ 11 * L) ∧
        π w = π z) ∧
      (C.card : ℝ) * L ≤ 3 * L + (2000 / ε) *
        (treeWeight T ω w_e Finset.univ -
         treeWeight TQ ωQ (fun e ↦ w_e (rep e)) Finset.univ) := by
  classical
  have : Nonempty U := hT.connected.nonempty
  let r₀ : U := Classical.arbitrary U
  obtain ⟨A₁, bs₁, hrun₁, hdown₁⟩ :=
    run_phase1a hT hL hε0 hε2 hω0 hωδ hw0 hwδ r₀ (Fintype.card U) Finset.univ (by simp)
  obtain ⟨A₂, bs₂, hrun₂, hskinny₂⟩ :=
    run_phase1b hT hL hε0 hε2 hω0 hωδ hw0 hwδ r₀ A₁.card A₁ le_rfl hdown₁
  obtain ⟨A_end, bs₃, hrun₃, hskinny_end, hphase2_done⟩ :=
    run_phase2 hT hL hε0 hε2 hω0 hωδ hw0 hwδ hgreedy A₂.card A₂ le_rfl hskinny₂
  have hrun := contractionRun_trans hT (contractionRun_trans hT hrun₁ hrun₂) hrun₃
  set bs := (bs₁ ++ bs₂) ++ bs₃
  obtain ⟨_, hval_bs, hpw_bs, hcov_bs, hpot_bs⟩ := hrun
  have hinit_q : (largeComps hT ω w_e L Finset.univ).card ≤ 1 := by
    have hcomp_univ : ∀ x : U, treeComp hT Finset.univ x = Finset.univ := fun x ↦ by
      ext y; simp [mem_treeComp]
    have hcard1 : (treeComps hT Finset.univ).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun K₁ h1 K₂ h2 ↦ ?_
      obtain ⟨x, _, rfl⟩ := mem_treeComps.mp h1
      obtain ⟨y, _, rfl⟩ := mem_treeComps.mp h2
      rw [hcomp_univ x, hcomp_univ y]
    have hsub_lg : largeComps hT ω w_e L Finset.univ ⊆ treeComps hT Finset.univ := fun K hK ↦
      (mem_largeComps.mp hK).1
    exact (Finset.card_le_card hsub_lg).trans hcard1
  let singleList : List (ContractedBlock U) := A_end.toList.map fun u ↦ ⟨{u}, ω u⟩
  let allBlocks : List (ContractedBlock U) := bs ++ singleList
  have hall_disj : allBlocks.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.verts b₂.verts) := by
    refine List.pairwise_append.mpr ⟨hpw_bs, ?_, ?_⟩
    · have hnd : A_end.toList.Nodup := Finset.nodup_toList A_end
      rw [List.pairwise_map]
      exact hnd.imp fun hne ↦ Finset.disjoint_singleton.mpr hne
    · intro b₁ hb₁ b₂ hb₂
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb₂
      exact Finset.disjoint_singleton_right.mpr
        (Finset.disjoint_right.mp (hval_bs b₁ hb₁).2.2 (Finset.mem_toList.mp hu))
  have hall_cov : ∀ u : U, ∃ i : Fin allBlocks.length, u ∈ (allBlocks.get i).verts := by
    intro u
    rcases hcov_bs u (Finset.mem_univ u) with hu_end | ⟨b, hb, hub⟩
    · have hmem : (⟨{u}, ω u⟩ : ContractedBlock U) ∈ singleList :=
        List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu_end, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_append_right bs hmem)
      exact ⟨i, by rw [hi]; exact Finset.mem_singleton_self u⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_append_left singleList hb)
      exact ⟨i, by rw [hi]; exact hub⟩
  have hall_uniq : ∀ (u : U) (i j : Fin allBlocks.length),
      u ∈ (allBlocks.get i).verts → u ∈ (allBlocks.get j).verts → i = j := by
    intro u i j hi hj
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Finset.disjoint_left.mp (List.pairwise_iff_get.mp hall_disj i j hlt) hi hj
    · exact Finset.disjoint_left.mp (List.pairwise_iff_get.mp hall_disj j i hgt) hj hi
  let nQ : ℕ := allBlocks.length
  let π : U → Fin nQ := fun u ↦ (hall_cov u).choose
  have hπ_mem : ∀ u : U, u ∈ (allBlocks.get (π u)).verts := fun u ↦ (hall_cov u).choose_spec
  have hπ_eq_iff : ∀ (u : U) (q : Fin nQ), π u = q ↔ u ∈ (allBlocks.get q).verts := fun u q ↦
    ⟨fun h ↦ h ▸ hπ_mem u, fun hu ↦ hall_uniq u (π u) q (hπ_mem u) hu⟩
  have hfiber_eq : ∀ q : Fin nQ, (Finset.univ.filter fun x ↦ π x = q) = (allBlocks.get q).verts :=
    fun q ↦ by ext x; simp [hπ_eq_iff]
  have hsurj : Function.Surjective π := by
    intro q
    have hne_q : (allBlocks.get q).verts.Nonempty := by
      rcases List.mem_append.mp (List.get_mem allBlocks q) with hb | hs
      · exact (hval_bs _ hb).1.1
      · obtain ⟨u, _, heq⟩ := List.mem_map.mp hs
        rw [← heq]; exact Finset.singleton_nonempty u
    obtain ⟨u, hu⟩ := hne_q
    exact ⟨u, (hπ_eq_iff u q).mpr hu⟩
  obtain ⟨TQ, rep, hTQ_tree, hrep⟩ := exists_quotient_spanning_tree hT π hsurj
  let ωQ : Fin nQ → ℝ := fun q ↦ (allBlocks.get q).diamBound
  have hpot_total :
      (bs.map fun b ↦ treeWeight T ω w_e b.verts - b.diamBound).sum ≤
        treeWeight T ω w_e Finset.univ -
        treeWeight TQ ωQ (fun e ↦ w_e (rep e)) Finset.univ := by
    have hrep_inj : Set.InjOn rep (subEdges TQ Finset.univ : Set (Sym2 (Fin nQ))) := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 := (hrep e₁ (mem_subEdges.mp he₁).1).2
      have h2 := (hrep e₂ (mem_subEdges.mp he₂).1).2
      rw [← h1, ← h2, heq]
    let F_cross : Finset (Sym2 U) := (subEdges TQ Finset.univ).image rep
    have hF_sum : ∑ e ∈ subEdges TQ Finset.univ, w_e (rep e) = ∑ f ∈ F_cross, w_e f := by
      rw [Finset.sum_image hrep_inj]
    have hF_sub : F_cross ⊆ subEdges T Finset.univ := by
      intro f hf
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
      exact mem_subEdges.mpr ⟨(hrep e (mem_subEdges.mp he).1).1, fun _ _ ↦ Finset.mem_univ _⟩
    have hF_disj : ∀ q : Fin nQ, Disjoint F_cross (subEdges T (allBlocks.get q).verts) := by
      intro q
      refine Finset.disjoint_left.mpr fun f hfF hfS ↦ ?_
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hfF
      obtain ⟨_, hmap⟩ := hrep e (mem_subEdges.mp he).1
      induction hrf : rep e using Sym2.ind with
      | _ u v =>
        rw [hrf] at hmap hfS
        have hu : u ∈ (allBlocks.get q).verts := (mem_subEdges.mp hfS).2 u (Sym2.mem_mk_left u v)
        have hv : v ∈ (allBlocks.get q).verts := (mem_subEdges.mp hfS).2 v (Sym2.mem_mk_right u v)
        have hπu : π u = q := (hπ_eq_iff u q).mpr hu
        have hπv : π v = q := (hπ_eq_iff v q).mpr hv
        have he_diag : e = s(q, q) := by
          rw [← hmap, Sym2.map_mk, hπu, hπv]
        rw [he_diag] at he
        exact TQ.loopless.irrefl q (TQ.mem_edgeSet.mp (mem_subEdges.mp he).1)
    have hdisj_verts : ((Finset.univ : Finset (Fin nQ)) : Set (Fin nQ)).PairwiseDisjoint
        (fun q ↦ (allBlocks.get q).verts) := by
      intro q₁ _ q₂ _ hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact List.pairwise_iff_get.mp hall_disj q₁ q₂ hlt
      · exact (List.pairwise_iff_get.mp hall_disj q₂ q₁ hgt).symm
    have hdisj_edges : ((Finset.univ : Finset (Fin nQ)) : Set (Fin nQ)).PairwiseDisjoint
        (fun q ↦ subEdges T (allBlocks.get q).verts) :=
      fun q₁ h1 q₂ h2 hne ↦ subEdges_disjoint (hdisj_verts h1 h2 hne)
    have hv_part : ∑ q : Fin nQ, ∑ u ∈ (allBlocks.get q).verts, ω u = ∑ u : U, ω u := by
      rw [← Finset.sum_biUnion hdisj_verts]
      congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨π u, hπ_mem u⟩
    have he_pack : (∑ q : Fin nQ, ∑ f ∈ subEdges T (allBlocks.get q).verts, w_e f) +
        ∑ f ∈ F_cross, w_e f ≤ ∑ f ∈ subEdges T Finset.univ, w_e f := by
      rw [← Finset.sum_biUnion hdisj_edges]
      have hdisj_all : Disjoint (Finset.univ.biUnion fun q : Fin nQ ↦
          subEdges T (allBlocks.get q).verts) F_cross := by
        refine Finset.disjoint_left.mpr fun f hf1 hf2 ↦ ?_
        obtain ⟨q, _, hfq⟩ := Finset.mem_biUnion.mp hf1
        exact Finset.disjoint_left.mp (hF_disj q) hf2 hfq
      rw [← Finset.sum_union hdisj_all]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun f hf _ ↦ hw0 f (mem_subEdges.mp hf).1
      refine Finset.union_subset (Finset.biUnion_subset.mpr fun q _ f hf ↦ ?_) hF_sub
      exact mem_subEdges.mpr ⟨(mem_subEdges.mp hf).1, fun _ _ ↦ Finset.mem_univ _⟩
    have hsum_W_eq : ∑ q : Fin nQ, (treeWeight T ω w_e (allBlocks.get q).verts - ωQ q) =
        (bs.map fun b ↦ treeWeight T ω w_e b.verts - b.diamBound).sum := by
      have h1 := sum_get_eq_list_map_sum allBlocks
        (fun b ↦ treeWeight T ω w_e b.verts - b.diamBound)
      change ∑ q : Fin nQ,
        (treeWeight T ω w_e (allBlocks.get q).verts - (allBlocks.get q).diamBound) = _
      rw [h1, List.map_append, List.sum_append]
      have hsingle_zero :
          (singleList.map fun b ↦ treeWeight T ω w_e b.verts - b.diamBound).sum = 0 := by
        dsimp [singleList]
        rw [List.map_map]
        have hmap0 : (A_end.toList.map ((fun b : ContractedBlock U ↦
            treeWeight T ω w_e b.verts - b.diamBound) ∘ fun u ↦ ⟨{u}, ω u⟩)) =
            List.replicate A_end.toList.length (0 : ℝ) := by
          apply List.ext_get (by simp)
          intro i hi1 hi2
          simp [treeWeight_singleton]
        rw [hmap0]
        simp
      linarith
    have hW_sum : ∑ q : Fin nQ, treeWeight T ω w_e (allBlocks.get q).verts +
        ∑ e ∈ subEdges TQ Finset.univ, w_e (rep e) ≤ treeWeight T ω w_e Finset.univ := by
      simp only [treeWeight_eq_sum]
      rw [Finset.sum_add_distrib, hv_part, hF_sum]
      linarith
    rw [treeWeight_eq_sum (T := TQ), ← hsum_W_eq, Finset.sum_sub_distrib]
    linarith
  have hblk_rep : ∀ b ∈ bs, ∃ u : U, u ∈ b.verts := fun b hb ↦ (hval_bs b hb).1.1
  let C_bs : Finset U := bs.attach.toFinset.image fun q ↦ (hblk_rep q.1 q.2).choose
  have hdiam_pick : ∀ K ∈ largeComps hT ω w_e L A_end,
      ∃ a b : U, a ∈ K ∧ b ∈ K ∧
        ∀ x ∈ K, ∀ y ∈ K, treeDist hT ω w_e x y ≤ treeDist hT ω w_e a b := by
    intro K hK
    have hKne := mem_treeComps_nonempty hT (mem_largeComps.mp hK).1
    obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image (K ×ˢ K)
      (fun p ↦ treeDist hT ω w_e p.1 p.2) (hKne.product hKne)
    exact ⟨a, b, (Finset.mem_product.mp hab).1, (Finset.mem_product.mp hab).2,
      fun x hx y hy ↦ hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)⟩
  choose da db hda hdb hdiam_K using hdiam_pick
  let C_endA : Finset U := (largeComps hT ω w_e L A_end).attach.image fun q ↦ da q.1 q.2
  let C_endB : Finset U := (largeComps hT ω w_e L A_end).attach.image fun q ↦ db q.1 q.2
  let C : Finset U := insert r₀ (C_bs ∪ (C_endA ∪ C_endB))
  have hC_card : (C.card : ℝ) ≤ 1 + (bs.length : ℝ) +
      2 * ((largeComps hT ω w_e L A_end).card : ℝ) := by
    have h1 : C.card ≤ 1 + (C_bs.card + (C_endA.card + C_endB.card)) := by
      have ha : C.card ≤ (C_bs ∪ (C_endA ∪ C_endB)).card + 1 := Finset.card_insert_le _ _
      have hb := Finset.card_union_le C_bs (C_endA ∪ C_endB)
      have hc := Finset.card_union_le C_endA C_endB
      omega
    have h2 : C_bs.card ≤ bs.length :=
      (Finset.card_image_le).trans ((List.toFinset_card_le _).trans (by simp))
    have h3 : C_endA.card ≤ (largeComps hT ω w_e L A_end).card :=
      Finset.card_image_le.trans (by simp)
    have h4 : C_endB.card ≤ (largeComps hT ω w_e L A_end).card :=
      Finset.card_image_le.trans (by simp)
    have hnat : C.card ≤ 1 + bs.length + 2 * (largeComps hT ω w_e L A_end).card := by omega
    exact_mod_cast hnat
  have hblk_to_center : ∀ b ∈ bs, ∀ w ∈ b.verts, ∃ z ∈ C, π w = π z := by
    intro b hb w hwb
    obtain ⟨q_idx, hq_eq⟩ := List.mem_iff_get.mp (List.mem_append_left singleList hb)
    let z_rep := (hblk_rep b hb).choose
    have hz_in_b : z_rep ∈ b.verts := (hblk_rep b hb).choose_spec
    refine ⟨z_rep, Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨b, hb⟩, List.mem_toFinset.mpr (List.mem_attach _ _), rfl⟩)), ?_⟩
    rw [(hπ_eq_iff w q_idx).mpr (by rw [hq_eq]; exact hwb),
      (hπ_eq_iff z_rep q_idx).mpr (by rw [hq_eq]; exact hz_in_b)]
  have hcover : ∀ e ∈ E, ∃ z ∈ C, ∃ w : U,
      (treeDist hT ω w_e e.1 w ≤ 11 * L ∨ treeDist hT ω w_e e.2 w ≤ 11 * L) ∧
      π w = π z := by
    intro e heE
    rcases hcov_bs e.1 (Finset.mem_univ _) with hu_end | ⟨b, hb, hub⟩
    · let K₁ := treeComp hT A_end e.1
      have hK₁_comp : K₁ ∈ treeComps hT A_end := mem_treeComps.mpr ⟨e.1, hu_end, rfl⟩
      by_cases hK₁_lg : K₁ ∈ largeComps hT ω w_e L A_end
      · rcases hcov_bs e.2 (Finset.mem_univ _) with hv_end | ⟨b, hb, hvb⟩
        · let K₂ := treeComp hT A_end e.2
          have hK₂_comp : K₂ ∈ treeComps hT A_end := mem_treeComps.mpr ⟨e.2, hv_end, rfl⟩
          by_cases hK₂_lg : K₂ ∈ largeComps hT ω w_e L A_end
          · have hK₁_tree := mem_treeComps_isTreeSubtree hT hK₁_comp
            have hph2 := (hphase2_done e heE K₁ hK₁_lg K₂ hK₂_lg
              (self_mem_treeComp hT hu_end) (self_mem_treeComp hT hv_end)).2
              (da K₁ hK₁_lg) (db K₁ hK₁_lg) (hda K₁ hK₁_lg) (hdb K₁ hK₁_lg) (hdiam_K K₁ hK₁_lg)
            have hhair := skinny_caterpillar_hair_lt hT hL hε2 hω0 hωδ hw0 hwδ hK₁_tree
              (hskinny_end K₁ hK₁_comp) (hda K₁ hK₁_lg) (hdb K₁ hK₁_lg) (hdiam_K K₁ hK₁_lg)
              (self_mem_treeComp hT hu_end)
            let p₁ := projOntoSubtree hT (isTreeSubtree_pathVerts hT (da K₁ hK₁_lg) (db K₁ hK₁_lg))
              ⟨da K₁ hK₁_lg, left_mem_pathVerts hT _ _⟩ e.1
            rcases hph2 with hlt_a | hlt_b
            · refine ⟨da K₁ hK₁_lg, Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨⟨K₁, hK₁_lg⟩, Finset.mem_attach _ _, rfl⟩))), da K₁ hK₁_lg,
                Or.inl ((treeDist_triangle hT hω0 hw0 e.1 p₁ (da K₁ hK₁_lg)).trans (by linarith)),
                rfl⟩
            · refine ⟨db K₁ hK₁_lg, Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨⟨K₁, hK₁_lg⟩, Finset.mem_attach _ _, rfl⟩))), db K₁ hK₁_lg,
                Or.inl ((treeDist_triangle hT hω0 hw0 e.1 p₁ (db K₁ hK₁_lg)).trans (by linarith)),
                rfl⟩
          · have hK₂_small : treeWeight T ω w_e K₂ < 10 * L := by
              by_contra hge; push Not at hge
              exact hK₂_lg (mem_largeComps.mpr ⟨hK₂_comp, hge⟩)
            rcases exists_cover_of_small_comp hT hL hε2 hω0 hωδ hw0 hwδ r₀
                (fun u ↦ hcov_bs u (Finset.mem_univ _)) hv_end hK₂_small with
                hr | ⟨b, hb, w, hwb, hdw⟩
            · exact ⟨r₀, Finset.mem_insert_self _ _, r₀, Or.inr hr, rfl⟩
            · obtain ⟨z, hzC, hπ⟩ := hblk_to_center b hb w hwb
              exact ⟨z, hzC, w, Or.inr hdw, hπ⟩
        · obtain ⟨z, hzC, hπ⟩ := hblk_to_center b hb e.2 hvb
          exact ⟨z, hzC, e.2, Or.inr (by rw [treeDist_self]; nlinarith [hωδ e.2]), hπ⟩
      · have hK₁_small : treeWeight T ω w_e K₁ < 10 * L := by
          by_contra hge; push Not at hge
          exact hK₁_lg (mem_largeComps.mpr ⟨hK₁_comp, hge⟩)
        rcases exists_cover_of_small_comp hT hL hε2 hω0 hωδ hw0 hwδ r₀
            (fun u ↦ hcov_bs u (Finset.mem_univ _)) hu_end hK₁_small with
            hr | ⟨b, hb, w, hwb, hdw⟩
        · exact ⟨r₀, Finset.mem_insert_self _ _, r₀, Or.inl hr, rfl⟩
        · obtain ⟨z, hzC, hπ⟩ := hblk_to_center b hb w hwb
          exact ⟨z, hzC, w, Or.inl hdw, hπ⟩
    · obtain ⟨z, hzC, hπ⟩ := hblk_to_center b hb e.1 hub
      exact ⟨z, hzC, e.1, Or.inl (by rw [treeDist_self]; nlinarith [hωδ e.1]), hπ⟩
  refine ⟨nQ, π, TQ, rep, ωQ, C, hsurj, hTQ_tree, hrep, ?_, ?_, hcover, ?_⟩
  · intro q
    rcases List.mem_append.mp (List.get_mem allBlocks q) with hb | hs
    · exact ⟨(hval_bs _ hb).1.2.1, (hval_bs _ hb).1.2.2.1⟩
    · obtain ⟨u, _, heq⟩ := List.mem_map.mp hs
      have hωq : ωQ q = ω u := by
        change (allBlocks.get q).diamBound = ω u
        rw [← heq]
      rw [hωq]
      exact ⟨hω0 u, by nlinarith [hωδ u]⟩
  · intro q
    rcases List.mem_append.mp (List.get_mem allBlocks q) with hb | hs
    · right
      have hblk_eq : (⟨Finset.univ.filter fun x ↦ π x = q, ωQ q⟩ : ContractedBlock U) =
          allBlocks.get q := by
        have hv := hfiber_eq q
        change (⟨Finset.univ.filter fun x ↦ π x = q, (allBlocks.get q).diamBound⟩ :
          ContractedBlock U) = allBlocks.get q
        rw [hv]
      rw [hblk_eq]
      exact (hval_bs _ hb).1
    · left
      obtain ⟨u, _, heq⟩ := List.mem_map.mp hs
      refine ⟨u, ?_, ?_⟩
      · rw [hfiber_eq q, ← heq]
      · change (allBlocks.get q).diamBound = ω u
        rw [← heq]
  · have hinit_r : ((largeComps hT ω w_e L Finset.univ).card : ℝ) ≤ 1 := by exact_mod_cast hinit_q
    have hC_le2 : (C.card : ℝ) ≤
        1 + 2 * ((bs.length : ℝ) + ((largeComps hT ω w_e L A_end).card : ℝ)) := by linarith
    have h1 : (C.card : ℝ) ≤ 3 + 2 * (1000 / (ε * L)) *
        (bs.map fun b ↦ treeWeight T ω w_e b.verts - b.diamBound).sum := by linarith
    have h2 : (C.card : ℝ) * L ≤ 3 * L + (2000 / ε) *
        (bs.map fun b ↦ treeWeight T ω w_e b.verts - b.diamBound).sum := by
      have hmul := mul_le_mul_of_nonneg_right h1 hL.le
      have heq : (3 + 2 * (1000 / (ε * L)) *
          (bs.map fun b ↦ treeWeight T ω w_e b.verts - b.diamBound).sum) * L =
          3 * L + (2000 / ε) *
            (bs.map fun b ↦ treeWeight T ω w_e b.verts - b.diamBound).sum := by
        field_simp; ring
      linarith
    have h3 : (2000 / ε) * (bs.map fun b ↦ treeWeight T ω w_e b.verts - b.diamBound).sum ≤
        (2000 / ε) * (treeWeight T ω w_e Finset.univ -
          treeWeight TQ ωQ (fun e ↦ w_e (rep e)) Finset.univ) :=
      mul_le_mul_of_nonneg_left hpot_total (by positivity)
    linarith

end Contraction

end Papers.arxiv_2603_23490
