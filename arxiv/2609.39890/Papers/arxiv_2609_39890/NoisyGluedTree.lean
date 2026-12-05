module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nur Mohammad Sanfui, Supriyo Dutta,
   "Quantum State Routing and Perfect State Transfer on Signed Graphs under Environmental
   Noise", arXiv:2609.39890 (v1), https://arxiv.org/abs/2609.39890v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39890.GluedTree
public import Papers.arxiv_2609_39890.NoisyRouting

/-!
# Interleaved Pure-Dephasing Fidelity on Rooted Glued Signed Trees

Exact closed-form recursive interleaved pure-dephasing target fidelity on general
`IsAlternatingUniformSignedTree` rooted glued graphs (`arXiv:2609.39890v1`, Section 6.2), exact
specialization `binaryTreeDephasingFidelity p d` for arbitrary-depth binary glued trees, strict
deviation from the single-step two-path formula `1/2 + (1/2)(1 - p)^{2d}` for every `d ≥ 2`, and
true classical `2/3` hop horizon `d ≤ 11` (`τ ≤ 22`, failing at `d = 12` / `τ = 24`) at
`p = 0.02 = 1/50`.

## Main declarations

- `Papers.arxiv_2609_39890.treeDephasingWeight`,
  `Papers.arxiv_2609_39890.gluedSignedTree_dephasingStateFidelity`: exact recursive fidelity
  formula `(1/k^2) ∑_{v ∈ C(u)} w(v) + ((k - 1)/k)(1 - p)^{2(d - dist r u)}` on any alternating
  uniform glued signed tree `(S, r)` under Equation (9) interleaved pure dephasing.
- `Papers.arxiv_2609_39890.binaryTreeDephasingFidelity`,
  `Papers.arxiv_2609_39890.gluedSignedTree_binary_dephasingStateFidelity`,
  `Papers.arxiv_2609_39890.gluedSignedTree_binary_dephasingStateFidelity_lt_twoPath`,
  `Papers.arxiv_2609_39890.binaryTreeDephasingFidelity_one_fiftieth_gt_two_thirds_iff`: closed
  form `2^{-d} + ∑_{j=1}^d 2^{j-1-d}(1-p)^{2j}` for binary glued trees of any depth `d ≥ 1`,
  strict discrepancy against `1/2 + (1/2)(1 - p)^{2d}` for all `d ≥ 2` and `p ∈ (0, 1]`, and
  exact `p = 1/50` classical-threshold depth limit `d ≤ 11` (`τ ≤ 22` hops vs. `τ ≈ 55`).

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`),
Section 6.2 (`Glued_Tree.tex:1172`, extension of phase-damping fidelity and `τ_{\max} ≈ 55`
horizon to glued binary trees).

## Formalization Notes

In `Glued_Tree.tex:1172` (`arXiv:2609.39890v1`, Section 6.2), after deriving
`F_phase(τ; p) = 1/2 + (1/2)(1 - p)^τ` (`τ_{\max} ≈ 55` at `p = 0.02`, `> 2×` ADC's `20` hops),
the authors write *"A similar derivation applies to the glued binary tree architecture."* While
valid at depth `d = 1` (`τ = 2`, a 4-cycle; proved in
`gluedSignedTree_depth_one_binary_dephasingStateFidelity`), under Equation (9) step-by-step
interleaved pure dephasing on any depth `d ≥ 2` binary glued tree the root splitting and internal
recombinations produce cross-terms whose exact fidelity is
`binaryTreeDephasingFidelity p d = (1/2) * F(d - 1) + (1/2) * (1 - p)^{2d}`
(`< 1/2 + (1/2)(1-p)^{2d}` for all `d ≥ 2`, `p ∈ (0, 1]`). At `p = 0.02`,
`binaryTreeDephasingFidelity (1/50) d > 2/3` holds only for `d ≤ 11` (`τ ≤ 22` hops, refuting
`τ ≈ 55` at `d = 12` / `τ = 24`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped ComplexOrder Matrix

section LocalHelpers

private theorem mul_vecMulVec_star_conjTranspose_local {ι ι' : Type*} [Fintype ι]
    (U : Matrix ι' ι ℂ) (x y : ι → ℂ) :
    U * Matrix.vecMulVec x (star y) * Uᴴ =
      Matrix.vecMulVec (U.mulVec x) (star (U.mulVec y)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end LocalHelpers

section SubtreeSupportAndInvariance

variable {V : Type*} [Fintype V] [DecidableEq V] {S : SignedSimpleGraph V}
  [DecidableRel S.graph.Adj] {r : V} {d : ℕ} {levelSign : ℕ → Graph.Sign}

private def inSubtreeDarts (h : IsAlternatingUniformSignedTree S r d levelSign)
    {u : V} (hu : u ≠ r) (f : (gluedSignedTree S r).graph.Dart) : Prop :=
  f = leftSubtreeInDart S r h.isTree hu ∨
    f = rightSubtreeOutDart S r h.isTree hu ∨
    (gluedProj f.fst ∈ h.isTree.sector r u ∧ gluedProj f.snd ∈ h.isTree.sector r u)

private theorem inSubtreeDarts_mono (h : IsAlternatingUniformSignedTree S r d levelSign)
    {u v : V} (hu : u ≠ r) (huv : h.isTree.IsChild r u v)
    {f : (gluedSignedTree S r).graph.Dart} (hf : inSubtreeDarts h huv.ne_root f) :
    inSubtreeDarts h hu f := by
  have hsec_sub : h.isTree.sector r v ⊆ h.isTree.sector r u :=
    fun w hw ↦ h.isTree.isAncestor_trans huv.isAncestor hw
  have hpar := h.isTree.isAncestor_treeParent_of_isChild huv
  rcases hf with rfl | rfl | ⟨hf1, hf2⟩
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [leftSubtreeInDart_fst, gluedProj_embedLeft]
      exact hsec_sub (h.isTree.self_mem_sector r v)
    · rw [leftSubtreeInDart_snd, hpar, gluedProj_embedLeft]
      exact h.isTree.self_mem_sector r u
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [rightSubtreeOutDart_fst, hpar, gluedProj_embedRight]
      exact h.isTree.self_mem_sector r u
    · rw [rightSubtreeOutDart_snd, gluedProj_embedRight]
      exact hsec_sub (h.isTree.self_mem_sector r v)
  · exact Or.inr (Or.inr ⟨hsec_sub hf1, hsec_sub hf2⟩)

private theorem inSubtreeDarts_disjoint (h : IsAlternatingUniformSignedTree S r d levelSign)
    {u v₁ v₂ : V} (hv₁ : h.isTree.IsChild r u v₁) (hv₂ : h.isTree.IsChild r u v₂)
    (hne : v₁ ≠ v₂) (f : (gluedSignedTree S r).graph.Dart) :
    ¬ (inSubtreeDarts h hv₁.ne_root f ∧ inSubtreeDarts h hv₂.ne_root f) := by
  rintro ⟨hf1, hf2⟩
  have hdisj := h.isTree.disjoint_sector_of_isChild_ne hv₁ hv₂ hne
  have hpar1 := h.isTree.isAncestor_treeParent_of_isChild hv₁
  have hpar2 := h.isTree.isAncestor_treeParent_of_isChild hv₂
  have hnu1 : u ∉ h.isTree.sector r v₁ := h.isTree.notMem_sector_of_isChild hv₁
  have hnu2 : u ∉ h.isTree.sector r v₂ := h.isTree.notMem_sector_of_isChild hv₂
  rcases hf1 with rfl | rfl | ⟨h1a, h1b⟩
  · rcases hf2 with heq | heq | ⟨h2a, _⟩
    · have h0 := congrArg (fun x : (gluedSignedTree S r).graph.Dart ↦ gluedProj x.fst) heq
      rw [leftSubtreeInDart_fst, leftSubtreeInDart_fst, gluedProj_embedLeft,
        gluedProj_embedLeft] at h0
      exact hne h0
    · have h0 := congrArg (fun x : (gluedSignedTree S r).graph.Dart ↦ gluedProj x.fst) heq
      rw [leftSubtreeInDart_fst, rightSubtreeOutDart_fst, hpar2, gluedProj_embedLeft,
        gluedProj_embedRight] at h0
      exact hv₁.ne.symm h0
    · rw [leftSubtreeInDart_fst, gluedProj_embedLeft] at h2a
      exact Set.disjoint_left.mp hdisj (h.isTree.self_mem_sector r v₁) h2a
  · rcases hf2 with heq | heq | ⟨h2a, h2b⟩
    · have h0 := congrArg (fun x : (gluedSignedTree S r).graph.Dart ↦ gluedProj x.fst) heq
      rw [rightSubtreeOutDart_fst, leftSubtreeInDart_fst, hpar1, gluedProj_embedRight,
        gluedProj_embedLeft] at h0
      exact hv₂.ne h0
    · have h0 := congrArg (fun x : (gluedSignedTree S r).graph.Dart ↦ gluedProj x.snd) heq
      rw [rightSubtreeOutDart_snd, rightSubtreeOutDart_snd, gluedProj_embedRight,
        gluedProj_embedRight] at h0
      exact hne h0
    · rw [rightSubtreeOutDart_fst, hpar1, gluedProj_embedRight] at h2a
      exact hnu2 h2a
  · rcases hf2 with rfl | rfl | ⟨h2a, _⟩
    · rw [leftSubtreeInDart_fst, gluedProj_embedLeft] at h1a
      exact Set.disjoint_left.mp hdisj h1a (h.isTree.self_mem_sector r v₂)
    · rw [rightSubtreeOutDart_fst, hpar2, gluedProj_embedRight] at h1a
      exact hnu1 h1a
    · exact Set.disjoint_left.mp hdisj h1a h2a

omit [Fintype V] [DecidableEq V] [DecidableRel S.graph.Adj] in
private theorem gluedProj_adj_sector_mem_sector_parent
    (h : IsAlternatingUniformSignedTree S r d levelSign)
    {u v x y : V} (huv : h.isTree.IsChild r u v) (hx : x ∈ h.isTree.sector r v)
    (hadj : S.graph.Adj x y) : y ∈ h.isTree.sector r u := by
  have hsec_sub : h.isTree.sector r v ⊆ h.isTree.sector r u :=
    fun w hw ↦ h.isTree.isAncestor_trans huv.isAncestor hw
  rcases (h.isTree.adj_iff_isChild_or_isChild (o := r)).mp hadj with hxy | hyx
  · exact hsec_sub (h.isTree.isAncestor_trans hx hxy.isAncestor)
  · by_cases hxv : x = v
    · subst hxv
      rw [hyx.unique_parent huv]
      exact h.isTree.self_mem_sector r u
    · have hanc : h.isTree.IsAncestor r v x := hx
      rw [h.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hyx.ne_root,
        h.isTree.isAncestor_treeParent_of_isChild hyx] at hanc
      rcases hanc with rfl | hvy
      · exact False.elim (hxv rfl)
      · exact hsec_sub hvy

private theorem inSubtreeDarts_step_mem_parent
    (h : IsAlternatingUniformSignedTree S r d levelSign)
    {u v : V} (hu : u ≠ r) (huv : h.isTree.IsChild r u v)
    {f g : (gluedSignedTree S r).graph.Dart}
    (hf : inSubtreeDarts h huv.ne_root f) (hgs : g.snd = f.fst) :
    inSubtreeDarts h hu g := by
  have hsec_sub : h.isTree.sector r v ⊆ h.isTree.sector r u :=
    fun w hw ↦ h.isTree.isAncestor_trans huv.isAncestor hw
  have hpar_uv := h.isTree.isAncestor_treeParent_of_isChild huv
  have hg_adj : (gluedTree S.graph r).Adj g.fst g.snd := by
    rw [← gluedSignedTree_graph S r]; exact g.adj
  have hgp_adj : S.graph.Adj (gluedProj g.fst) (gluedProj g.snd) := by
    rw [← gluedProjHom_apply S.graph r g.fst, ← gluedProjHom_apply S.graph r g.snd]
    exact (gluedProjHom S.graph r).map_adj hg_adj
  rcases hf with rfl | rfl | ⟨hf1, _⟩
  · have hg2 : gluedProj g.snd = v := by
      rw [hgs, leftSubtreeInDart_fst, gluedProj_embedLeft]
    have hg1 : gluedProj g.fst ∈ h.isTree.sector r u :=
      gluedProj_adj_sector_mem_sector_parent h huv (h.isTree.self_mem_sector r v)
        (hg2 ▸ hgp_adj.symm)
    exact Or.inr (Or.inr ⟨hg1, hg2 ▸ hsec_sub (h.isTree.self_mem_sector r v)⟩)
  · have hdu : S.graph.dist r u < d := by
      have hdv : S.graph.dist r v = S.graph.dist r u + 1 :=
        (h.isTree.isChild_iff_adj_and_dist_eq.mp huv).2
      have := h.dist_le_depth v
      omega
    have hu_nl : ¬ IsRootedLeaf S.graph r u := (h.not_isRootedLeaf_iff_dist_lt u).mpr hdu
    have hgs_inr : g.snd = Sum.inr u := by
      rw [hgs, rightSubtreeOutDart_fst, hpar_uv, embedRight_apply]
    have hadj_symm : (gluedTree S.graph r).Adj (.inr u) g.fst := by
      rw [← gluedSignedTree_graph S r, ← hgs_inr]
      exact g.adj.symm
    obtain ⟨w, huw, hgw⟩ := (gluedTree_adj_inr_of_not_isRootedLeaf hu_nl g.fst).mp hadj_symm
    rcases (neighbor_iff_parent_or_child h.isTree hu).mp huw with rfl | hwC
    · refine Or.inr (Or.inl ?_)
      ext : 1
      exact Prod.ext
        (by rw [rightSubtreeOutDart_fst]; exact hgw)
        (by rw [rightSubtreeOutDart_snd, embedRight_apply]; exact hgs_inr)
    · have hcw := h.isTree.mem_childrenFinset_iff.mp hwC
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [hgw, embedRight_apply, gluedProj_inr]
        exact h.isTree.isAncestor_trans hcw.isAncestor (h.isTree.self_mem_sector r w)
      · rw [hgs_inr, gluedProj_inr]
        exact h.isTree.self_mem_sector r u
  · have hg2 : gluedProj g.snd ∈ h.isTree.sector r v := by
      rw [hgs]; exact hf1
    have hg1 : gluedProj g.fst ∈ h.isTree.sector r u :=
      gluedProj_adj_sector_mem_sector_parent h huv hg2 hgp_adj.symm
    exact Or.inr (Or.inr ⟨hg1, hsec_sub hg2⟩)

private theorem embedLeft_coin_split (h : IsAlternatingUniformSignedTree S r d levelSign)
    {u : V} (hu : u ≠ r) (hu_lt : S.graph.dist r u < d) :
    let C := h.isTree.childrenFinset r u
    ((gluedSignedTree S r).szegedyWalk (1 / 2)).mulVec
        (Pi.single (leftSubtreeInDart S r h.isTree hu) 1) =
      (((Real.sqrt (C.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ v ∈ C.attach,
        Pi.single (leftSubtreeInDart S r h.isTree
          (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root) 1 := by
  intro C
  have hu_nl : ¬ IsRootedLeaf S.graph r u := (h.not_isRootedLeaf_iff_dist_lt u).mpr hu_lt
  let embL : S.graph ↪g (gluedSignedTree S r).graph :=
    { toFun := embedLeft S.graph r
      inj' := (embedLeft S.graph r).injective
      map_rel_iff' := fun {_ _} ↦ by
        rw [gluedSignedTree_graph]; exact (embedLeft S.graph r).map_adj_iff }
  have hsplit := (internal_coin_action h hu hu_lt embL
    (fun y ↦ by
      change (gluedSignedTree S r).graph.Adj (embedLeft S.graph r u) y ↔
        ∃ w, S.graph.Adj u w ∧ y = embedLeft S.graph r w
      rw [gluedSignedTree_graph, embedLeft_of_not_isRootedLeaf hu_nl]
      exact gluedTree_adj_inl_iff ⟨u, hu_nl⟩ y)
    (gluedSignedTree_sign_embedLeft S r u)).1
  rw [(gluedSignedTree S r).szegedyWalk_def, ← Matrix.mulVec_mulVec]
  have hcoin : ((gluedSignedTree S r).coinMatrix (1 / 2)).mulVec
      (Pi.single (leftSubtreeInDart S r h.isTree hu) 1) =
      (((Real.sqrt (C.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ v ∈ C.attach,
        Pi.single (⟨(embL u, embL v.1), embL.map_adj_iff.mpr
          (h.isTree.mem_childrenFinset_iff.mp v.2).adj⟩ :
          (gluedSignedTree S r).graph.Dart) 1 := by
    convert hsplit using 4
    exact Prod.ext (by rw [leftSubtreeInDart_fst]; rfl) (by rw [leftSubtreeInDart_snd]; rfl)
  rw [hcoin, Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [(gluedSignedTree S r).shiftMatrix_mulVec_single]
  have hpar :=
    h.isTree.isAncestor_treeParent_of_isChild (h.isTree.mem_childrenFinset_iff.mp v.2)
  refine congrArg (fun d ↦ (Pi.single d 1 : (gluedSignedTree S r).graph.Dart → ℂ)) ?_
  ext : 1
  exact Prod.ext
    (by dsimp [SimpleGraph.Dart.symm]; rw [leftSubtreeInDart_fst]; rfl)
    (by dsimp [SimpleGraph.Dart.symm]; rw [leftSubtreeInDart_snd]
        exact congrArg (embedLeft S.graph r) hpar.symm)

private theorem gluedSignedTree_szegedyWalk_mulVec_single_of_support
    (h : IsAlternatingUniformSignedTree S r d levelSign) :
    ∀ (m : ℕ) {u : V} (hu : u ≠ r), d - S.graph.dist r u = m →
      ∀ k : ℕ, k ≤ 2 * m + 1 →
        ∀ f : (gluedSignedTree S r).graph.Dart,
          ((((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ k).mulVec
              (Pi.single (leftSubtreeInDart S r h.isTree hu) 1)) f ≠ 0 →
            inSubtreeDarts h hu f := by
  intro m
  induction m with
  | zero =>
    intro u hu hm k hk f hf
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [pow_zero, Matrix.one_mulVec, Pi.single_apply] at hf
      by_cases hfe : f = leftSubtreeInDart S r h.isTree hu
      · exact Or.inl hfe
      · simp [hfe] at hf
    · have htr := gluedSignedTree_subtree_transfer h hu
      rw [hm, Nat.mul_zero, Nat.zero_add, pow_one] at htr
      rw [pow_one, htr, Pi.single_apply] at hf
      by_cases hfe : f = rightSubtreeOutDart S r h.isTree hu
      · exact Or.inr (Or.inl hfe)
      · simp [hfe] at hf
  | succ m ih =>
    intro u hu hm k hk f hf
    have hu_lt : S.graph.dist r u < d := by
      have := h.dist_le_depth u; omega
    by_cases hk0 : k = 0
    · subst hk0
      rw [pow_zero, Matrix.one_mulVec, Pi.single_apply] at hf
      by_cases hfe : f = leftSubtreeInDart S r h.isTree hu
      · exact Or.inl hfe
      · simp [hfe] at hf
    · by_cases hk_full : k = 2 * (m + 1) + 1
      · subst hk_full
        have htr := gluedSignedTree_subtree_transfer h hu
        rw [hm] at htr
        rw [htr, Pi.single_apply] at hf
        by_cases hfe : f = rightSubtreeOutDart S r h.isTree hu
        · exact Or.inr (Or.inl hfe)
        · simp [hfe] at hf
      · have hk_sub : k - 1 ≤ 2 * m + 1 := by omega
        let C := h.isTree.childrenFinset r u
        have hstep1 := embedLeft_coin_split h hu hu_lt
        rw [show k = (k - 1) + 1 by omega, pow_add, pow_one, ← Matrix.mulVec_mulVec, hstep1,
          Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul] at hf
        have hsum_nz : ∑ v ∈ C.attach,
            ((((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (k - 1)).mulVec
              (Pi.single (leftSubtreeInDart S r h.isTree
                (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root) 1)) f ≠ 0 := by
          intro hz; apply hf; rw [hz, mul_zero]
        obtain ⟨v, _, hv_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_nz
        have hcv := h.isTree.mem_childrenFinset_iff.mp v.2
        have hmv : d - S.graph.dist r v.1 = m := by
          have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv).2; omega
        exact inSubtreeDarts_mono h hu hcv (ih hcv.ne_root hmv (k - 1) hk_sub f hv_nz)

end SubtreeSupportAndInvariance

section RecursiveDephasingFormula

variable {V : Type*} [Fintype V] [DecidableEq V] {S : SignedSimpleGraph V}
  [DecidableRel S.graph.Adj] {r : V} {d : ℕ} {levelSign : ℕ → Graph.Sign}

private theorem krausChannel_smul_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : κ → Matrix ι ι ℂ) (c₁ c₂ : ℂ) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    krausChannel E (c₁ • ρ₁ + c₂ • ρ₂) =
      c₁ • krausChannel E ρ₁ + c₂ • krausChannel E ρ₂ := by
  simp only [krausChannel_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.sum_add_distrib, Finset.smul_sum]

private theorem noisyWalkStep_smul_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (c₁ c₂ : ℂ) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    noisyWalkStep U E (c₁ • ρ₁ + c₂ • ρ₂) =
      c₁ • noisyWalkStep U E ρ₁ + c₂ • noisyWalkStep U E ρ₂ := by
  simp only [noisyWalkStep_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    krausChannel_smul_add]

private theorem noisyWalkStep_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    noisyWalkStep U E (ρ₁ + ρ₂) = noisyWalkStep U E ρ₁ + noisyWalkStep U E ρ₂ := by
  simpa using noisyWalkStep_smul_add U E 1 1 ρ₁ ρ₂

private theorem noisyWalkEvol_smul_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (t : ℕ) (c₁ c₂ : ℂ) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    noisyWalkEvol U E t (c₁ • ρ₁ + c₂ • ρ₂) =
      c₁ • noisyWalkEvol U E t ρ₁ + c₂ • noisyWalkEvol U E t ρ₂ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [noisyWalkEvol_succ, ih, noisyWalkStep_smul_add, ← noisyWalkEvol_succ, ← noisyWalkEvol_succ]

private theorem noisyWalkStep_sum {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (s : Finset α) (f : α → Matrix ι ι ℂ) :
    noisyWalkStep U E (∑ a ∈ s, f a) = ∑ a ∈ s, noisyWalkStep U E (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [noisyWalkStep_def, krausChannel_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, noisyWalkStep_add, ih]

private theorem noisyWalkEvol_sum {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (t : ℕ) (s : Finset α) (f : α → Matrix ι ι ℂ) :
    noisyWalkEvol U E t (∑ a ∈ s, f a) = ∑ a ∈ s, noisyWalkEvol U E t (f a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [noisyWalkEvol_succ, ih, noisyWalkStep_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [noisyWalkEvol_succ]

private theorem noisyWalkEvol_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (t : ℕ) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    noisyWalkEvol U E t (c • ρ) = c • noisyWalkEvol U E t ρ := by
  simpa using noisyWalkEvol_smul_add U E t c 0 ρ ρ

private theorem noisyWalkEvol_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (t₁ t₂ : ℕ) (ρ : Matrix ι ι ℂ) :
    noisyWalkEvol U E (t₁ + t₂) ρ = noisyWalkEvol U E t₂ (noisyWalkEvol U E t₁ ρ) := by
  induction t₂ with
  | zero => simp
  | succ t₂ ih => rw [Nat.add_succ, noisyWalkEvol_succ, ih, ← noisyWalkEvol_succ]

private theorem noisyWalkEvol_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (E : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    noisyWalkEvol U E 1 ρ = noisyWalkStep U E ρ := by
  calc noisyWalkEvol U E 1 ρ = noisyWalkEvol U E (0 + 1) ρ := rfl
    _ = noisyWalkStep U E (noisyWalkEvol U E 0 ρ) := noisyWalkEvol_succ U E 0 ρ
    _ = noisyWalkStep U E ρ := by rw [noisyWalkEvol_zero]

private theorem pureDephasingChannel_vecMulVec_of_disjoint_support {ι : Type*} [DecidableEq ι]
    (p : ℝ) {φ₁ φ₂ : ι → ℂ} {A B : ι → Prop} (hdisj : ∀ i, ¬ (A i ∧ B i))
    (h1 : ∀ i, φ₁ i ≠ 0 → A i) (h2 : ∀ i, φ₂ i ≠ 0 → B i) :
    pureDephasingChannel p (Matrix.vecMulVec φ₁ (star φ₂)) =
      ((1 - p : ℝ) : ℂ) • Matrix.vecMulVec φ₁ (star φ₂) := by
  ext x y
  rw [pureDephasingChannel_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    by_cases hx1 : φ₁ x = 0
    · simp [Matrix.vecMulVec_apply, hx1]
    · by_cases hx2 : φ₂ x = 0
      · simp [Matrix.vecMulVec_apply, Pi.star_apply, hx2]
      · exact False.elim (hdisj x ⟨h1 x hx1, h2 x hx2⟩)
  · simp [hxy]

private theorem pureDephasingChannel_rankOne_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (p : ℝ) (s : Finset α) (e : α → ι) (he : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → e a ≠ e b) (c : ℂ) :
    pureDephasingChannel p (Matrix.vecMulVec (∑ a ∈ s, c • Pi.single (e a) (1 : ℂ))
        (star (∑ a ∈ s, c • Pi.single (e a) (1 : ℂ)))) =
      ∑ a ∈ s, (c * star c) •
        Matrix.vecMulVec (Pi.single (e a) (1 : ℂ)) (star (Pi.single (e a) (1 : ℂ))) +
        ∑ a ∈ s, ∑ b ∈ s with b ≠ a,
          (((1 - p : ℝ) : ℂ) * (c * star c)) •
            Matrix.vecMulVec (Pi.single (e a) (1 : ℂ)) (star (Pi.single (e b) (1 : ℂ))) := by
  let ψ : ι → ℂ := ∑ a ∈ s, c • Pi.single (e a) (1 : ℂ)
  have hvec_expand :
      Matrix.vecMulVec ψ (star ψ) =
        ∑ a ∈ s, ∑ b ∈ s,
          (c * star c) •
            Matrix.vecMulVec (Pi.single (e a) (1 : ℂ)) (star (Pi.single (e b) (1 : ℂ))) := by
    ext x y
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, star_sum, star_smul, ψ, Matrix.sum_apply, Matrix.smul_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hsplit_inner : ∀ a ∈ s,
      (∑ b ∈ s, (c * star c) •
        Matrix.vecMulVec (Pi.single (e a) (1 : ℂ)) (star (Pi.single (e b) (1 : ℂ)))) =
      (c * star c) • Matrix.vecMulVec (Pi.single (e a) (1 : ℂ)) (star (Pi.single (e a) (1 : ℂ))) +
        ∑ b ∈ s with b ≠ a,
          (c * star c) •
            Matrix.vecMulVec (Pi.single (e a) (1 : ℂ)) (star (Pi.single (e b) (1 : ℂ))) := by
    intro a ha
    rw [← Finset.sum_erase_add s _ ha, add_comm]
    congr 1
    refine Finset.sum_congr (by ext b; simp [Finset.mem_erase, Finset.mem_filter, and_comm])
      fun _ _ ↦ rfl
  rw [hvec_expand, Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
  ext x y
  rw [pureDephasingChannel_apply]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hs1 : ∑ a ∈ s, ∑ b ∈ s with b ≠ a,
        (c * star c * ((if x = e a then (1 : ℂ) else 0) *
          star (if x = e b then (1 : ℂ) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      have hba : b ≠ a := (Finset.mem_filter.mp hb).2
      have hb_mem : b ∈ s := (Finset.mem_filter.mp hb).1
      by_cases hxa : x = e a
      · subst hxa; simp [he a ha b hb_mem hba.symm]
      · simp [hxa]
    have hs2 : ∑ a ∈ s, ∑ b ∈ s with b ≠ a,
        (((1 - p : ℝ) : ℂ) * (c * star c) * ((if x = e a then (1 : ℂ) else 0) *
          star (if x = e b then (1 : ℂ) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      have hba : b ≠ a := (Finset.mem_filter.mp hb).2
      have hb_mem : b ∈ s := (Finset.mem_filter.mp hb).1
      by_cases hxa : x = e a
      · subst hxa; simp [he a ha b hb_mem hba.symm]
      · simp [hxa]
    rw [hs1, hs2, add_zero]
  · simp only [hxy, ↓reduceIte]
    have hd1 : ∑ a ∈ s,
        (c * star c * ((if x = e a then (1 : ℂ) else 0) *
          star (if y = e a then (1 : ℂ) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hxa : x = e a
      · subst hxa; simp [Ne.symm hxy]
      · simp [hxa]
    rw [hd1, zero_add, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring

private theorem noisyWalkEvol_offDiag_children
    (h : IsAlternatingUniformSignedTree S r d levelSign)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v₁ v₂ : V} (hv₁ : h.isTree.IsChild r u v₁) (hv₂ : h.isTree.IsChild r u v₂)
    (hne : v₁ ≠ v₂) :
    ∀ t : ℕ, t ≤ 2 * (d - S.graph.dist r v₁) + 1 →
      noisyWalkEvol ((gluedSignedTree S r).szegedyWalk (1 / 2)) (pureDephasingKraus p) t
          (Matrix.vecMulVec (Pi.single (leftSubtreeInDart S r h.isTree hv₁.ne_root) 1)
            (star (Pi.single (leftSubtreeInDart S r h.isTree hv₂.ne_root) 1))) =
        (((1 - p) ^ t : ℝ) : ℂ) •
          Matrix.vecMulVec
            ((((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ t).mulVec
              (Pi.single (leftSubtreeInDart S r h.isTree hv₁.ne_root) 1))
            (star ((((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ t).mulVec
              (Pi.single (leftSubtreeInDart S r h.isTree hv₂.ne_root) 1))) := by
  intro t ht
  have hdv_eq : S.graph.dist r v₁ = S.graph.dist r v₂ := by
    rw [(h.isTree.isChild_iff_adj_and_dist_eq.mp hv₁).2,
      (h.isTree.isChild_iff_adj_and_dist_eq.mp hv₂).2]
  induction t with
  | zero =>
    rw [noisyWalkEvol_zero, pow_zero, Complex.ofReal_one, one_smul, pow_zero, Matrix.one_mulVec,
      Matrix.one_mulVec]
  | succ t ih =>
    rw [noisyWalkEvol_succ, ih (by omega), noisyWalkStep_def,
      krausChannel_pureDephasingKraus_eq hp0 hp1, Matrix.mul_smul, Matrix.smul_mul,
      mul_vecMulVec_star_conjTranspose_local]
    have hpow : ∀ (x : (gluedSignedTree S r).graph.Dart → ℂ),
        ((gluedSignedTree S r).szegedyWalk (1 / 2)).mulVec
          ((((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ t).mulVec x) =
        (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (t + 1)).mulVec x := fun x ↦ by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [hpow, hpow]
    have hpd := pureDephasingChannel_vecMulVec_of_disjoint_support p
      (inSubtreeDarts_disjoint h hv₁ hv₂ hne)
      (fun f hf ↦ gluedSignedTree_szegedyWalk_mulVec_single_of_support h
        (d - S.graph.dist r v₁) hv₁.ne_root rfl (t + 1) ht f hf)
      (fun f hf ↦ gluedSignedTree_szegedyWalk_mulVec_single_of_support h
        (d - S.graph.dist r v₂) hv₂.ne_root rfl (t + 1) (by omega) f hf)
    have hcomm :
        pureDephasingChannel p
            ((((1 - p) ^ t : ℝ) : ℂ) •
              Matrix.vecMulVec
                ((((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (t + 1)).mulVec
                  (Pi.single (leftSubtreeInDart S r h.isTree hv₁.ne_root) 1))
                (star ((((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (t + 1)).mulVec
                  (Pi.single (leftSubtreeInDart S r h.isTree hv₂.ne_root) 1)))) =
          (((1 - p) ^ t : ℝ) : ℂ) •
            pureDephasingChannel p
              (Matrix.vecMulVec
                ((((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (t + 1)).mulVec
                  (Pi.single (leftSubtreeInDart S r h.isTree hv₁.ne_root) 1))
                (star ((((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (t + 1)).mulVec
                  (Pi.single (leftSubtreeInDart S r h.isTree hv₂.ne_root) 1)))) := by
      ext i j
      by_cases hij : i = j
      · simp [pureDephasingChannel_apply, hij]
      · simp [pureDephasingChannel_apply, hij]; ring
    rw [hcomm, hpd, smul_smul, ← Complex.ofReal_mul, ← pow_succ]

/-- Recursive interleaved pure-dephasing target weight at vertex `u` of `S` (`w(u) = 1` at rooted
leaves; at internal nodes `u` with `k = (childrenFinset r u).card`,
`(1 / k^2) ∑_{v ∈ childrenFinset r u} w(v) + ((k - 1) / k) * (1 - p)^{2(d - dist r u)}`). -/
def treeDephasingWeight (h : IsAlternatingUniformSignedTree S r d levelSign) (p : ℝ) : V → ℝ :=
  fun u ↦
    Nat.rec (motive := fun _ ↦ V → ℝ)
      (fun _ ↦ 1)
      (fun m ih x ↦
        let C := h.isTree.childrenFinset r x
        (∑ v ∈ C, ih v) / ((C.card : ℝ) ^ 2) +
          ((C.card : ℝ) - 1) / (C.card : ℝ) * (1 - p) ^ (2 * (m + 1)))
      (d - S.graph.dist r u) u

omit [DecidableEq V] in
theorem treeDephasingWeight_of_isRootedLeaf (h : IsAlternatingUniformSignedTree S r d levelSign)
    (p : ℝ) {u : V} (hu : IsRootedLeaf S.graph r u) :
    treeDephasingWeight h p u = 1 := by
  have hdu : d - S.graph.dist r u = 0 := by rw [h.dist_eq_of_isRootedLeaf u hu, Nat.sub_self]
  simp [treeDephasingWeight, hdu]

omit [DecidableEq V] in
theorem treeDephasingWeight_of_dist_lt (h : IsAlternatingUniformSignedTree S r d levelSign)
    (p : ℝ) {u : V} (hu : S.graph.dist r u < d) :
    let C := h.isTree.childrenFinset r u
    treeDephasingWeight h p u =
      (∑ v ∈ C, treeDephasingWeight h p v) / ((C.card : ℝ) ^ 2) +
        ((C.card : ℝ) - 1) / (C.card : ℝ) * (1 - p) ^ (2 * (d - S.graph.dist r u)) := by
  have hm : d - S.graph.dist r u = (d - S.graph.dist r u - 1) + 1 := by omega
  dsimp only [treeDephasingWeight]
  conv_lhs => rw [hm]
  simp only
  rw [← hm]
  congr 2
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hcv := h.isTree.mem_childrenFinset_iff.mp hv
  have hdv : d - S.graph.dist r v = d - S.graph.dist r u - 1 := by
    have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv).2
    omega
  rw [hdv]

/-- Shared quadratic-form evaluation for combining child subtrees at an internal vertex `u`
(including `u = r`). Given child densities `σ v` supported in `v`'s subtree with exit weight
`w v`, combining them with inter-branch coherence factor `q_off` yields
`(∑_{v ∈ C} w v) / |C|² + ((|C| - 1)/|C|) * q_off`. -/
private theorem subtree_combine_quad_eval
    (h : IsAlternatingUniformSignedTree S r d levelSign)
    {u : V} (C : Finset V) (hC_pos : 0 < C.card)
    (hC_ch : ∀ v : {x // x ∈ C}, h.isTree.IsChild r u v.1)
    (σ : {x // x ∈ C} → Matrix (gluedSignedTree S r).graph.Dart
      (gluedSignedTree S r).graph.Dart ℂ)
    (w : V → ℝ) (q_off : ℝ)
    (hσ_supp : ∀ v d₁ d₂,
      ¬ (inSubtreeDarts h (hC_ch v).ne_root d₁ ∧ inSubtreeDarts h (hC_ch v).ne_root d₂) →
      σ v d₁ d₂ = 0)
    (hσ_diag : ∀ v : {x // x ∈ C},
      σ v (rightSubtreeOutDart S r h.isTree (hC_ch v).ne_root)
        (rightSubtreeOutDart S r h.isTree (hC_ch v).ne_root) = (w v.1 : ℂ)) :
    let rOut : {x // x ∈ C} → (gluedSignedTree S r).graph.Dart := fun v ↦
      rightSubtreeOutDart S r h.isTree (hC_ch v).ne_root
    let ρ : Matrix (gluedSignedTree S r).graph.Dart (gluedSignedTree S r).graph.Dart ℂ :=
      ∑ v ∈ C.attach, (((C.card : ℝ)⁻¹ : ℝ) : ℂ) • σ v +
        ∑ v₁ ∈ C.attach, ∑ v₂ ∈ C.attach with v₂ ≠ v₁,
          (((q_off * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) •
            Matrix.vecMulVec (Pi.single (rOut v₁) (1 : ℂ)) (star (Pi.single (rOut v₂) 1))
    let c₀ : ℂ := (((Real.sqrt (C.card : ℝ))⁻¹ : ℝ) : ℂ)
    let ξ : (gluedSignedTree S r).graph.Dart → ℂ := c₀ • ∑ v ∈ C.attach, Pi.single (rOut v) 1
    star ξ ⬝ᵥ ρ.mulVec ξ =
      (((∑ v ∈ C, w v) / ((C.card : ℝ) ^ 2) +
        ((C.card : ℝ) - 1) / (C.card : ℝ) * q_off : ℝ) : ℂ) := by
  intro rOut ρ c₀ ξ
  have hrOut_inj : Function.Injective rOut := fun _ _ h' ↦ by
    have h0 := congrArg (fun d : (gluedSignedTree S r).graph.Dart ↦ d.snd) h'
    rw [rightSubtreeOutDart_snd, rightSubtreeOutDart_snd, embedRight_apply,
      embedRight_apply] at h0
    exact Subtype.ext (Sum.inr.inj h0)
  have hc₀_sq : star c₀ * c₀ = (((C.card : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp only [c₀]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hstar_sum : star ξ = star c₀ • ∑ v ∈ C.attach, Pi.single (rOut v) (1 : ℂ) := by
    ext f
    simp only [ξ, Pi.star_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply,
      smul_eq_mul, star_mul', star_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  have hdot_expand :
      star ξ ⬝ᵥ ρ.mulVec ξ =
        (star c₀ * c₀) * ∑ v₁ ∈ C.attach, ∑ v₂ ∈ C.attach, ρ (rOut v₁) (rOut v₂) := by
    rw [hstar_sum]
    dsimp only [ξ]
    rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    congr 1
    simp only [Matrix.mulVec_sum, dotProduct_sum, sum_dotProduct, Matrix.mulVec_single_one,
      single_dotProduct, Matrix.col_apply, one_mul]
    rw [Finset.sum_comm]
  have hdiag_zero : ∀ v₁ v₂ w : {x // x ∈ C}, w ≠ v₁ ∨ w ≠ v₂ →
      σ w (rOut v₁) (rOut v₂) = 0 := fun v₁ v₂ w hw ↦ by
    refine hσ_supp w (rOut v₁) (rOut v₂) ?_
    have hr_in : ∀ x : {x // x ∈ C}, inSubtreeDarts h (hC_ch x).ne_root (rOut x) :=
      fun _ ↦ Or.inr (Or.inl rfl)
    rcases hw with hw1 | hw2
    · exact fun ⟨h1, _⟩ ↦ inSubtreeDarts_disjoint h (hC_ch w) (hC_ch v₁)
        (fun heq ↦ hw1 (Subtype.ext heq)) (rOut v₁) ⟨h1, hr_in v₁⟩
    · exact fun ⟨_, h2⟩ ↦ inSubtreeDarts_disjoint h (hC_ch w) (hC_ch v₂)
        (fun heq ↦ hw2 (Subtype.ext heq)) (rOut v₂) ⟨h2, hr_in v₂⟩
  have hρ_entry : ∀ v₁ v₂ : {x // x ∈ C},
      ρ (rOut v₁) (rOut v₂) =
        if v₁ = v₂ then (((C.card : ℝ)⁻¹ : ℝ) : ℂ) * (w v₁.1 : ℂ)
        else (((q_off * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) := fun v₁ v₂ ↦ by
    dsimp only [ρ]
    rw [Matrix.add_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hv : v₁ = v₂
    · subst hv
      simp only [↓reduceIte]
      have hs1 : ∑ w ∈ C.attach, (((C.card : ℝ)⁻¹ : ℝ) : ℂ) * σ w (rOut v₁) (rOut v₁) =
          (((C.card : ℝ)⁻¹ : ℝ) : ℂ) * (w v₁.1 : ℂ) := by
        rw [Finset.sum_eq_single v₁ (fun w _ hw ↦ by rw [hdiag_zero v₁ v₁ w (Or.inl hw), mul_zero])
          (fun hm ↦ False.elim (hm (Finset.mem_attach _ _))), hσ_diag v₁]
      have hs2 : ∑ w₁ ∈ C.attach, ∑ w₂ ∈ C.attach with w₂ ≠ w₁,
          (((q_off * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) *
            Matrix.vecMulVec (Pi.single (rOut w₁) (1 : ℂ))
              (star (Pi.single (rOut w₂) 1)) (rOut v₁) (rOut v₁) = 0 := by
        refine Finset.sum_eq_zero fun w₁ _ ↦ Finset.sum_eq_zero fun w₂ hw₂ ↦ ?_
        have hne := (Finset.mem_filter.mp hw₂).2
        simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
        by_cases hwv : rOut v₁ = rOut w₁
        · have h12 : v₁ = w₁ := hrOut_inj hwv
          subst h12
          have hne' : rOut v₁ ≠ rOut w₂ := fun heq ↦ hne (hrOut_inj heq).symm
          simp [hne']
        · simp [hwv]
      rw [hs1, hs2, add_zero]
    · simp only [hv, ↓reduceIte]
      have hs1 : ∑ w ∈ C.attach, (((C.card : ℝ)⁻¹ : ℝ) : ℂ) * σ w (rOut v₁) (rOut v₂) = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hw : w ≠ v₁ ∨ w ≠ v₂ := by
          by_cases h1 : w = v₁
          · exact Or.inr (fun h2 ↦ hv (h1.symm.trans h2))
          · exact Or.inl h1
        rw [hdiag_zero v₁ v₂ w hw, mul_zero]
      have hs2 : ∑ w₁ ∈ C.attach, ∑ w₂ ∈ C.attach with w₂ ≠ w₁,
          (((q_off * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) *
            Matrix.vecMulVec (Pi.single (rOut w₁) (1 : ℂ))
              (star (Pi.single (rOut w₂) 1)) (rOut v₁) (rOut v₂) =
          (((q_off * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) := by
        rw [Finset.sum_eq_single v₁]
        · rw [Finset.sum_eq_single v₂]
          · simp [Matrix.vecMulVec_apply]
          · intro w₂ _ hw2
            simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
            have hne' : rOut v₂ ≠ rOut w₂ := fun heq ↦ hw2 (hrOut_inj heq.symm)
            simp [hne']
          · intro hm
            exact False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Ne.symm hv⟩))
        · intro w₁ _ hw1
          refine Finset.sum_eq_zero fun w₂ _ ↦ ?_
          simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
          have hne' : rOut v₁ ≠ rOut w₁ := fun heq ↦ hw1 (hrOut_inj heq.symm)
          simp [hne']
        · intro hm; exact False.elim (hm (Finset.mem_attach _ _))
      rw [hs1, hs2, zero_add]
  rw [hdot_expand, hc₀_sq]
  simp_rw [hρ_entry]
  have hsplit_sum : ∀ v₁ ∈ C.attach,
      (∑ v₂ ∈ C.attach,
        if v₁ = v₂ then (((C.card : ℝ)⁻¹ : ℝ) : ℂ) * (w v₁.1 : ℂ)
        else (((q_off * (C.card : ℝ)⁻¹ : ℝ) : ℂ))) =
      (((C.card : ℝ)⁻¹ : ℝ) : ℂ) * (w v₁.1 : ℂ) +
        ((C.card - 1 : ℕ) : ℂ) * (((q_off * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) := fun v₁ hv₁ ↦ by
    rw [← Finset.sum_erase_add C.attach _ hv₁]
    simp only [↓reduceIte]
    rw [add_comm]
    congr 1
    have hcongr : ∀ v₂ ∈ C.attach.erase v₁,
        (if v₁ = v₂ then (((C.card : ℝ)⁻¹ : ℝ) : ℂ) * (w v₁.1 : ℂ)
         else (((q_off * (C.card : ℝ)⁻¹ : ℝ) : ℂ))) =
        (((q_off * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) := fun v₂ hv₂ ↦ by
      simp [(Finset.ne_of_mem_erase hv₂).symm]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem hv₁, Finset.card_attach, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hsplit_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_attach, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_att : ∑ x ∈ C.attach, (w x.1 : ℂ) = ((∑ x ∈ C, w x : ℝ) : ℂ) := by
    rw [Finset.sum_attach C (fun x ↦ (w x : ℂ)), Complex.ofReal_sum]
  rw [hsum_att, Nat.cast_pred hC_pos]
  have hCc : (C.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  push_cast
  field_simp [hCc]

private theorem gluedSignedTree_subtree_dephasing_step
    (h : IsAlternatingUniformSignedTree S r d levelSign) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (m : ℕ) {u : V} (hu : u ≠ r), d - S.graph.dist r u = m →
      let ρ := noisyWalkEvol ((gluedSignedTree S r).szegedyWalk (1 / 2)) (pureDephasingKraus p)
        (2 * m + 1) (pureStateDensity (Pi.single (leftSubtreeInDart S r h.isTree hu) 1))
      (∀ d₁ d₂ : (gluedSignedTree S r).graph.Dart,
        ¬ (inSubtreeDarts h hu d₁ ∧ inSubtreeDarts h hu d₂) → ρ d₁ d₂ = 0) ∧
        ρ (rightSubtreeOutDart S r h.isTree hu) (rightSubtreeOutDart S r h.isTree hu) =
          (treeDephasingWeight h p u : ℂ) := by
  intro m
  induction m with
  | zero =>
    intro u hu hm
    have hdu : S.graph.dist r u = d := by have := h.dist_le_depth u; omega
    have hleaf : IsRootedLeaf S.graph r u := (h.isRootedLeaf_iff_dist_eq u).mpr hdu
    have htr := gluedSignedTree_subtree_transfer h hu
    rw [hm, Nat.mul_zero, Nat.zero_add, pow_one] at htr
    simp only [Nat.mul_zero, Nat.zero_add, noisyWalkEvol_succ, noisyWalkEvol_zero,
      noisyWalkStep_def, krausChannel_pureDephasingKraus_eq hp0 hp1,
      mul_pureStateDensity_conjTranspose]
    have hU : ((gluedSignedTree S r).szegedyWalk (1 / 2)).mulVec
        (Pi.single (leftSubtreeInDart S r h.isTree hu) 1) =
        Pi.single (rightSubtreeOutDart S r h.isTree hu) 1 := htr
    refine ⟨?_, ?_⟩
    · rw [hU]
      intro d₁ d₂ hnot
      rw [pureDephasingChannel_apply]
      have hne : d₁ ≠ rightSubtreeOutDart S r h.isTree hu ∨
          d₂ ≠ rightSubtreeOutDart S r h.isTree hu := by
        by_contra hc
        push Not at hc
        exact hnot ⟨hc.1 ▸ Or.inr (Or.inl rfl), hc.2 ▸ Or.inr (Or.inl rfl)⟩
      rcases hne with h1 | h2
      · by_cases hd : d₁ = d₂
        · subst hd; simp [pureStateDensity_apply, h1]
        · simp [hd, pureStateDensity_apply, h1]
      · by_cases hd : d₁ = d₂
        · subst hd; simp [pureStateDensity_apply, h2]
        · simp [hd, pureStateDensity_apply, h2]
    · rw [hU, pureDephasingChannel_apply]
      simp only [↓reduceIte, pureStateDensity_apply, Pi.single_eq_same, star_one, mul_one,
        treeDephasingWeight_of_isRootedLeaf h p hleaf]
      norm_num
  | succ m ih =>
    intro u hu hm
    have hu_lt : S.graph.dist r u < d := by have := h.dist_le_depth u; omega
    have hu_nl : ¬ IsRootedLeaf S.graph r u := (h.not_isRootedLeaf_iff_dist_lt u).mpr hu_lt
    let C := h.isTree.childrenFinset r u
    have hC_pos : 0 < C.card := Finset.card_pos.mpr (h.childrenFinset_nonempty_of_dist_lt hu_lt)
    let mkIn : {x // x ∈ C} → (gluedSignedTree S r).graph.Dart := fun v ↦
      leftSubtreeInDart S r h.isTree (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root
    let rOut : {x // x ∈ C} → (gluedSignedTree S r).graph.Dart := fun v ↦
      rightSubtreeOutDart S r h.isTree (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root
    have hmkIn_inj : ∀ a ∈ C.attach, ∀ b ∈ C.attach, a ≠ b → mkIn a ≠ mkIn b := by
      intro a _ b _ hab heq
      apply hab
      ext
      have h0 := congrArg (fun d : (gluedSignedTree S r).graph.Dart ↦ gluedProj d.fst) heq
      simpa [mkIn, leftSubtreeInDart_fst] using h0
    let c₀ : ℂ := (((Real.sqrt (C.card : ℝ))⁻¹ : ℝ) : ℂ)
    have hc₀_sq : c₀ * star c₀ = (((C.card : ℝ)⁻¹ : ℝ) : ℂ) := by
      dsimp only [c₀]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hstep1_vec : ((gluedSignedTree S r).szegedyWalk (1 / 2)).mulVec
        (Pi.single (leftSubtreeInDart S r h.isTree hu) 1) =
        ∑ v ∈ C.attach, c₀ • Pi.single (mkIn v) 1 := by
      rw [embedLeft_coin_split h hu hu_lt, Finset.smul_sum]
    have hρ1 :
        noisyWalkStep ((gluedSignedTree S r).szegedyWalk (1 / 2)) (pureDephasingKraus p)
            (pureStateDensity (Pi.single (leftSubtreeInDart S r h.isTree hu) 1)) =
          ∑ v ∈ C.attach,
            (((C.card : ℝ)⁻¹ : ℝ) : ℂ) •
              pureStateDensity (Pi.single (mkIn v) 1) +
            ∑ v₁ ∈ C.attach, ∑ v₂ ∈ C.attach with v₂ ≠ v₁,
              ((((1 - p) * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) •
                Matrix.vecMulVec (Pi.single (mkIn v₁) (1 : ℂ)) (star (Pi.single (mkIn v₂) 1)) := by
      rw [noisyWalkStep_def, krausChannel_pureDephasingKraus_eq hp0 hp1,
        mul_pureStateDensity_conjTranspose, hstep1_vec, pureStateDensity_def,
        pureDephasingChannel_rankOne_sum p C.attach mkIn hmkIn_inj c₀, hc₀_sq]
      congr 1
      · refine Finset.sum_congr rfl fun v₁ _ ↦ by rw [pureStateDensity_def]
      · refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
        push_cast; ring_nf
    let U := (gluedSignedTree S r).szegedyWalk (1 / 2)
    have hρ_mid :
        noisyWalkEvol U (pureDephasingKraus p) (2 * m + 1)
            (noisyWalkStep U (pureDephasingKraus p)
              (pureStateDensity (Pi.single (leftSubtreeInDart S r h.isTree hu) 1))) =
          ∑ v ∈ C.attach,
            (((C.card : ℝ)⁻¹ : ℝ) : ℂ) •
              noisyWalkEvol U (pureDephasingKraus p) (2 * m + 1)
                (pureStateDensity (Pi.single (mkIn v) 1)) +
            ∑ v₁ ∈ C.attach, ∑ v₂ ∈ C.attach with v₂ ≠ v₁,
              ((((1 - p) ^ (2 * m + 2) * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) •
                Matrix.vecMulVec (Pi.single (rOut v₁) (1 : ℂ)) (star (Pi.single (rOut v₂) 1)) := by
      rw [hρ1]
      have hsm :
          (∑ v ∈ C.attach, (((C.card : ℝ)⁻¹ : ℝ) : ℂ) • pureStateDensity (Pi.single (mkIn v) 1) +
            ∑ v₁ ∈ C.attach, ∑ v₂ ∈ C.attach with v₂ ≠ v₁,
              ((((1 - p) * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) •
                Matrix.vecMulVec (Pi.single (mkIn v₁) (1 : ℂ)) (star (Pi.single (mkIn v₂) 1))) =
            (1 : ℂ) • (∑ v ∈ C.attach,
                (((C.card : ℝ)⁻¹ : ℝ) : ℂ) • pureStateDensity (Pi.single (mkIn v) 1)) +
              (1 : ℂ) • (∑ v₁ ∈ C.attach, ∑ v₂ ∈ C.attach with v₂ ≠ v₁,
                ((((1 - p) * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) •
                  Matrix.vecMulVec (Pi.single (mkIn v₁) (1 : ℂ))
                    (star (Pi.single (mkIn v₂) 1))) := by
        rw [one_smul, one_smul]
      rw [hsm, noisyWalkEvol_smul_add, one_smul, one_smul, noisyWalkEvol_sum, noisyWalkEvol_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ ↦ by rw [noisyWalkEvol_smul]
      · refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
        rw [noisyWalkEvol_sum]
        refine Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
        have hne : v₁.1 ≠ v₂.1 := fun heq ↦ (Finset.mem_filter.mp hv₂).2 (Subtype.ext heq.symm)
        have hcv₁ := h.isTree.mem_childrenFinset_iff.mp v₁.2
        have hcv₂ := h.isTree.mem_childrenFinset_iff.mp v₂.2
        have hdv₁ : d - S.graph.dist r v₁.1 = m := by
          have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv₁).2; omega
        have hdv₂ : d - S.graph.dist r v₂.1 = m := by
          have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv₂).2; omega
        have ht₁ :
            (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (2 * m + 1)).mulVec
                (Pi.single (leftSubtreeInDart S r h.isTree hcv₁.ne_root) 1) =
              Pi.single (rOut v₁) 1 := by
          simpa only [hdv₁] using gluedSignedTree_subtree_transfer h hcv₁.ne_root
        have ht₂ :
            (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (2 * m + 1)).mulVec
                (Pi.single (leftSubtreeInDart S r h.isTree hcv₂.ne_root) 1) =
              Pi.single (rOut v₂) 1 := by
          simpa only [hdv₂] using gluedSignedTree_subtree_transfer h hcv₂.ne_root
        rw [noisyWalkEvol_smul,
          noisyWalkEvol_offDiag_children h hp0 hp1 hcv₁ hcv₂ hne (2 * m + 1) (by rw [hdv₁]),
          ht₁, ht₂, smul_smul]
        congr 1
        push_cast
        ring
    let ρmid :=
      noisyWalkEvol U (pureDephasingKraus p) (2 * m + 1)
        (noisyWalkStep U (pureDephasingKraus p)
          (pureStateDensity (Pi.single (leftSubtreeInDart S r h.isTree hu) 1)))
    have hsplit_exp : 2 * (m + 1) + 1 = 1 + (2 * m + 1) + 1 := by omega
    have hρ_full :
        noisyWalkEvol U (pureDephasingKraus p) (2 * (m + 1) + 1)
            (pureStateDensity (Pi.single (leftSubtreeInDart S r h.isTree hu) 1)) =
          noisyWalkStep U (pureDephasingKraus p) ρmid := by
      rw [hsplit_exp, show 1 + (2 * m + 1) + 1 = (1 + (2 * m + 1)) + 1 by omega,
        noisyWalkEvol_succ, noisyWalkEvol_add, noisyWalkEvol_one]
    have hmid_supp : ∀ x y : (gluedSignedTree S r).graph.Dart,
        ρmid x y ≠ 0 →
          (∃ v ∈ C.attach,
            inSubtreeDarts h (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root x) ∧
          (∃ w ∈ C.attach,
            inSubtreeDarts h (h.isTree.mem_childrenFinset_iff.mp w.2).ne_root y) := by
      intro x y hxy
      change (noisyWalkEvol U (pureDephasingKraus p) (2 * m + 1)
        (noisyWalkStep U (pureDephasingKraus p)
          (pureStateDensity (Pi.single (leftSubtreeInDart S r h.isTree hu) 1)))) x y ≠ 0 at hxy
      rw [hρ_mid, Matrix.add_apply] at hxy
      have hne0 : (∑ v ∈ C.attach,
          (((C.card : ℝ)⁻¹ : ℝ) : ℂ) •
            noisyWalkEvol U (pureDephasingKraus p) (2 * m + 1)
              (pureStateDensity (Pi.single (mkIn v) 1))) x y ≠ 0 ∨
          (∑ v₁ ∈ C.attach, ∑ v₂ ∈ C.attach with v₂ ≠ v₁,
            ((((1 - p) ^ (2 * m + 2) * (C.card : ℝ)⁻¹ : ℝ) : ℂ)) •
              Matrix.vecMulVec (Pi.single (rOut v₁) (1 : ℂ))
                (star (Pi.single (rOut v₂) 1))) x y ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hxy (by rw [hc.1, hc.2, add_zero])
      rcases hne0 with hs1 | hs2
      · rw [Matrix.sum_apply] at hs1
        obtain ⟨v, hv, hvnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs1
        have hcv := h.isTree.mem_childrenFinset_iff.mp v.2
        have hdv : d - S.graph.dist r v.1 = m := by
          have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv).2; omega
        have hih := (ih hcv.ne_root hdv).1 x y
        have hxy_sub : inSubtreeDarts h hcv.ne_root x ∧ inSubtreeDarts h hcv.ne_root y := by
          by_contra hnc
          exact hvnz (by rw [Matrix.smul_apply, hih hnc, smul_zero])
        exact ⟨⟨v, hv, hxy_sub.1⟩, ⟨v, hv, hxy_sub.2⟩⟩
      · rw [Matrix.sum_apply] at hs2
        obtain ⟨v₁, hv₁, hvnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs2
        rw [Matrix.sum_apply] at hvnz
        obtain ⟨v₂, hv₂, hvnz2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvnz
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply,
          smul_eq_mul] at hvnz2
        have hxeq : x = rOut v₁ := by by_contra hx; simp [hx] at hvnz2
        have hyeq : y = rOut v₂ := by by_contra hy; simp [hy] at hvnz2
        exact ⟨⟨v₁, hv₁, hxeq ▸ Or.inr (Or.inl rfl)⟩,
          ⟨v₂, (Finset.mem_filter.mp hv₂).1, hyeq ▸ Or.inr (Or.inl rfl)⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hρ_full, noisyWalkStep_def, krausChannel_pureDephasingKraus_eq hp0 hp1]
      intro d₁ d₂ hnot
      rw [pureDephasingChannel_apply]
      have hU_0 : ∀ a b : (gluedSignedTree S r).graph.Dart,
          ¬ (inSubtreeDarts h hu a ∧ inSubtreeDarts h hu b) → (U * ρmid * Uᴴ) a b = 0 := by
        intro a b hab
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        refine Finset.sum_eq_zero fun e₂ _ ↦ Finset.sum_eq_zero fun e₁ _ ↦ ?_
        by_cases h1 : U a e₁ = 0
        · rw [h1]; ring
        · by_cases h2 : U b e₂ = 0
          · rw [h2, star_zero, mul_zero]
          · by_cases hρ : ρmid e₁ e₂ = 0
            · rw [hρ]; ring
            · exfalso
              apply hab
              have hsnd1 : a.snd = e₁.fst := by
                by_contra hs
                exact h1 (by dsimp [U]; rw [(gluedSignedTree S r).szegedyWalk_apply]; simp [hs])
              have hsnd2 : b.snd = e₂.fst := by
                by_contra hs
                exact h2 (by dsimp [U]; rw [(gluedSignedTree S r).szegedyWalk_apply]; simp [hs])
              obtain ⟨⟨v₁, _, hv₁⟩, ⟨v₂, _, hv₂⟩⟩ := hmid_supp e₁ e₂ hρ
              exact ⟨inSubtreeDarts_step_mem_parent h hu (h.isTree.mem_childrenFinset_iff.mp v₁.2)
                  hv₁ hsnd1,
                inSubtreeDarts_step_mem_parent h hu (h.isTree.mem_childrenFinset_iff.mp v₂.2)
                  hv₂ hsnd2⟩
      by_cases hd : d₁ = d₂
      · subst hd; simp [hU_0 d₁ d₁ hnot]
      · simp [hd, hU_0 d₁ d₂ hnot]
    · rw [hρ_full, noisyWalkStep_def, krausChannel_pureDephasingKraus_eq hp0 hp1,
        pureDephasingChannel_apply]
      simp only [↓reduceIte]
      let eOut := rightSubtreeOutDart S r h.isTree hu
      let ξ : (gluedSignedTree S r).graph.Dart → ℂ := c₀ • ∑ v ∈ C.attach, Pi.single (rOut v) 1
      let embR : S.graph ↪g (gluedSignedTree S r).graph :=
        { toFun := embedRight S.graph r
          inj' := (embedRight S.graph r).injective
          map_rel_iff' := fun {_ _} ↦ by
            rw [gluedSignedTree_graph]; exact (embedRight S.graph r).map_adj_iff }
      have hrecombR := (internal_coin_action h hu hu_lt embR
        (fun y ↦ by
          change (gluedSignedTree S r).graph.Adj (embedRight S.graph r u) y ↔
            ∃ w, S.graph.Adj u w ∧ y = embedRight S.graph r w
          rw [gluedSignedTree_graph, embedRight_apply]
          simpa only [embedRight_apply] using
            gluedTree_adj_inr_of_not_isRootedLeaf hu_nl y)
        (gluedSignedTree_sign_embedRight S r u)).2
      have hU_mul_ξ : U.mulVec ξ = Pi.single eOut 1 := by
        rw [show U = (gluedSignedTree S r).szegedyWalk (1 / 2) from rfl,
          (gluedSignedTree S r).szegedyWalk_def, ← Matrix.mulVec_mulVec]
        have hsum_rOut :
            (∑ v ∈ C.attach, (Pi.single (rOut v) 1 : (gluedSignedTree S r).graph.Dart → ℂ)) =
              ∑ v ∈ C.attach,
                (Pi.single (⟨(embR u, embR v.1), embR.map_adj_iff.mpr
                  (h.isTree.mem_childrenFinset_iff.mp v.2).adj⟩ :
                  (gluedSignedTree S r).graph.Dart) 1 :
                  (gluedSignedTree S r).graph.Dart → ℂ) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hpar := h.isTree.isAncestor_treeParent_of_isChild
            (h.isTree.mem_childrenFinset_iff.mp v.2)
          refine congrArg (fun d ↦ (Pi.single d 1 : (gluedSignedTree S r).graph.Dart → ℂ)) ?_
          ext : 1
          exact Prod.ext
            (by rw [rightSubtreeOutDart_fst]; exact congrArg (embedRight S.graph r) hpar)
            (by rw [rightSubtreeOutDart_snd]; rfl)
        have hrec' : ((gluedSignedTree S r).coinMatrix (1 / 2)).mulVec
            (c₀ • ∑ v ∈ C.attach,
              (Pi.single (⟨(embR u, embR v.1), embR.map_adj_iff.mpr
                (h.isTree.mem_childrenFinset_iff.mp v.2).adj⟩ :
                (gluedSignedTree S r).graph.Dart) 1 :
                (gluedSignedTree S r).graph.Dart → ℂ)) =
            Pi.single (⟨(embR u, embR (h.isTree.treeParent r u)), embR.map_adj_iff.mpr
              (h.isTree.adj_treeParent hu).symm⟩ : (gluedSignedTree S r).graph.Dart) 1 := by
          convert hrecombR using 4
        rw [show ξ = c₀ • ∑ v ∈ C.attach, Pi.single (rOut v) (1 : ℂ) from rfl, hsum_rOut, hrec',
          (gluedSignedTree S r).shiftMatrix_mulVec_single]
        refine congrArg (fun d ↦ (Pi.single d 1 : (gluedSignedTree S r).graph.Dart → ℂ)) ?_
        ext : 1
        exact Prod.ext
          (by dsimp [SimpleGraph.Dart.symm]; rw [rightSubtreeOutDart_fst]; rfl)
          (by dsimp [SimpleGraph.Dart.symm]; rw [rightSubtreeOutDart_snd]; rfl)
      have hU_unit := (gluedSignedTree S r).szegedyWalk_mem_unitaryGroup (α := 1 / 2)
        (by norm_num) (by norm_num)
      have hUh_mul_U : Uᴴ * U = 1 := by
        rw [← star_eq_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff'.mp hU_unit
      have hUh : Uᴴ.mulVec (Pi.single eOut 1) = ξ := by
        rw [← hU_mul_ξ, Matrix.mulVec_mulVec, hUh_mul_U, Matrix.one_mulVec]
      have hdiag_quad : (U * ρmid * Uᴴ) eOut eOut = star ξ ⬝ᵥ ρmid.mulVec ξ := by
        have hvec : ∀ i : (gluedSignedTree S r).graph.Dart,
            star (U eOut i) = ξ i := fun i ↦ by
          rw [← Matrix.conjTranspose_apply, ← hUh, Matrix.mulVec_single_one, Matrix.col_apply]
        have hstar : ∀ i : (gluedSignedTree S r).graph.Dart, star (ξ i) = U eOut i := fun i ↦ by
          rw [← hvec i, star_star]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
          Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hstar i, hvec j]
        ring
      have hquad := subtree_combine_quad_eval h C hC_pos
        (fun v ↦ h.isTree.mem_childrenFinset_iff.mp v.2)
        (fun v ↦ noisyWalkEvol U (pureDephasingKraus p) (2 * m + 1)
          (pureStateDensity (Pi.single (mkIn v) 1)))
        (treeDephasingWeight h p) ((1 - p) ^ (2 * m + 2))
        (fun v d₁ d₂ hnot ↦ by
          have hcv := h.isTree.mem_childrenFinset_iff.mp v.2
          have hdv : d - S.graph.dist r v.1 = m := by
            have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv).2; omega
          exact (ih hcv.ne_root hdv).1 d₁ d₂ hnot)
        (fun v ↦ by
          have hcv := h.isTree.mem_childrenFinset_iff.mp v.2
          have hdv : d - S.graph.dist r v.1 = m := by
            have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv).2; omega
          exact (ih hcv.ne_root hdv).2)
      rw [hdiag_quad]
      change star ξ ⬝ᵥ ρmid.mulVec ξ = _
      rw [show ρmid = _ from hρ_mid, hquad, treeDephasingWeight_of_dist_lt h p hu_lt, hm,
        show 2 * m + 2 = 2 * (m + 1) by omega]

private theorem rightRoot_vertexState_expanded
    (h : IsAlternatingUniformSignedTree S r d levelSign) :
    let C₀ := h.isTree.childrenFinset r r
    (gluedSignedTree S r).vertexState (gluedRightRoot S.graph r) =
      (((Real.sqrt (C₀.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ v ∈ C₀.attach,
        Pi.single (rightSubtreeOutDart S r h.isTree
          (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root) 1 := by
  intro C₀
  let G := gluedSignedTree S r
  let rOut : {x // x ∈ C₀} → G.graph.Dart := fun v ↦
    rightSubtreeOutDart S r h.isTree (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root
  have hinj : Function.Injective rOut := fun _ _ h' ↦ by
    have h0 := congrArg (fun x : G.graph.Dart ↦ x.snd) h'
    rw [rightSubtreeOutDart_snd, rightSubtreeOutDart_snd, embedRight_apply, embedRight_apply] at h0
    exact Subtype.ext (Sum.inr.inj h0)
  have hnbR : ∀ y : GluedTreeVertex S.graph r,
      G.graph.Adj (.inr r) y ↔ ∃ w : V, S.graph.Adj r w ∧ y = .inr w := fun y ↦ by
    dsimp only [G]
    rw [gluedSignedTree_graph]
    simpa [embedRight_apply] using
      gluedTree_adj_inr_of_not_isRootedLeaf (not_isRootedLeaf_root S.graph r) y
  have hout : G.outgoingDarts (gluedRightRoot S.graph r) = C₀.attach.image rOut := by
    ext e
    rw [SignedSimpleGraph.mem_outgoingDarts_iff, Finset.mem_image, gluedRightRoot_def]
    refine ⟨fun he ↦ ?_, fun ⟨v, _, hv⟩ ↦ ?_⟩
    · obtain ⟨w, hadj, hsw⟩ := (hnbR e.snd).mp (he ▸ e.adj)
      have hcw : h.isTree.IsChild r r w := (h.isTree.adj_iff_isChild_or_isChild (o := r)).mp hadj
        |>.elim id fun hc ↦ False.elim (hc.ne_root rfl)
      have hwC : w ∈ C₀ := h.isTree.mem_childrenFinset_iff.mpr hcw
      have hpar := h.isTree.isAncestor_treeParent_of_isChild hcw
      refine ⟨⟨w, hwC⟩, Finset.mem_attach _ _, ?_⟩
      ext : 1
      exact Prod.ext (by rw [rightSubtreeOutDart_fst, hpar, embedRight_apply]; exact he.symm)
        (by rw [rightSubtreeOutDart_snd, embedRight_apply]; exact hsw.symm)
    · subst hv
      have hpar :=
        h.isTree.isAncestor_treeParent_of_isChild (h.isTree.mem_childrenFinset_iff.mp v.2)
      rw [rightSubtreeOutDart_fst, hpar, embedRight_apply]
  have hdeg : G.graph.degree (gluedRightRoot S.graph r) = C₀.card := by
    rw [← G.card_outgoingDarts, hout, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  ext f
  rw [SignedSimpleGraph.vertexState_apply, G.card_outgoingDarts, hdeg]
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  rw [← Finset.sum_image (f := fun e : G.graph.Dart ↦ if f = e then (1 : ℂ) else 0)
    (fun _ _ _ _ h' ↦ hinj h'), ← hout]
  by_cases hf : f.fst = gluedRightRoot S.graph r
  · rw [Finset.sum_eq_single f (fun _ _ hx ↦ by simp [hx.symm])
      (fun hm ↦ False.elim (hm (G.mem_outgoingDarts_iff.mpr hf)))]
    simp [hf]
  · rw [Finset.sum_eq_zero fun e he ↦ by
      have hne : f ≠ e := fun h' ↦ hf (h' ▸ G.mem_outgoingDarts_iff.mp he)
      simp [hne]]
    simp [hf]

/-- **Exact Interleaved Pure-Dephasing Target Fidelity on General Glued Signed Trees**:
for any `IsAlternatingUniformSignedTree S r d levelSign` (`d ≥ 1`) and `p ∈ [0, 1]`, the
interleaved pure-dephasing target fidelity between `r₁` and `r₂` at arrival time `τ = 2 * d`
equals `treeDephasingWeight h p r`. -/
theorem gluedSignedTree_dephasingStateFidelity
    (h : IsAlternatingUniformSignedTree S r d levelSign) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (gluedSignedTree S r).dephasingStateFidelity (1 / 2) p (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) (2 * d) = treeDephasingWeight h p r := by
  let U := (gluedSignedTree S r).szegedyWalk (1 / 2)
  let C₀ := h.isTree.childrenFinset r r
  have hC₀_pos : 0 < C₀.card := Finset.card_pos.mpr
    (h.childrenFinset_nonempty_of_dist_lt (by rw [SimpleGraph.dist_self]; exact h.depth_pos))
  let mkIn : {x // x ∈ C₀} → (gluedSignedTree S r).graph.Dart := fun v ↦
    leftSubtreeInDart S r h.isTree (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root
  let rOut : {x // x ∈ C₀} → (gluedSignedTree S r).graph.Dart := fun v ↦
    rightSubtreeOutDart S r h.isTree (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root
  have hmkIn_inj : ∀ a ∈ C₀.attach, ∀ b ∈ C₀.attach, a ≠ b → mkIn a ≠ mkIn b := by
    intro a _ b _ hab heq
    apply hab
    ext
    have h0 := congrArg (fun d : (gluedSignedTree S r).graph.Dart ↦ gluedProj d.fst) heq
    simpa [mkIn, leftSubtreeInDart_fst] using h0
  let c₀ : ℂ := (((Real.sqrt (C₀.card : ℝ))⁻¹ : ℝ) : ℂ)
  have hc₀_sq : c₀ * star c₀ = (((C₀.card : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp only [c₀]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hU_r1 : U.mulVec ((gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r)) =
      ∑ v ∈ C₀.attach, c₀ • Pi.single (mkIn v) 1 := by
    rw [gluedSignedTree_szegedyWalk_leftRoot h (1 / 2), Finset.smul_sum]
  have hρ1 :
      noisyWalkStep U (pureDephasingKraus p)
          (pureStateDensity ((gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r))) =
        ∑ v ∈ C₀.attach, (((C₀.card : ℝ)⁻¹ : ℝ) : ℂ) • pureStateDensity (Pi.single (mkIn v) 1) +
          ∑ v₁ ∈ C₀.attach, ∑ v₂ ∈ C₀.attach with v₂ ≠ v₁,
            ((((1 - p) * (C₀.card : ℝ)⁻¹ : ℝ) : ℂ)) •
              Matrix.vecMulVec (Pi.single (mkIn v₁) (1 : ℂ)) (star (Pi.single (mkIn v₂) 1)) := by
    rw [noisyWalkStep_def, krausChannel_pureDephasingKraus_eq hp0 hp1,
      mul_pureStateDensity_conjTranspose, hU_r1, pureStateDensity_def,
      pureDephasingChannel_rankOne_sum p C₀.attach mkIn hmkIn_inj c₀, hc₀_sq]
    congr 1
    · refine Finset.sum_congr rfl fun v₁ _ ↦ by rw [pureStateDensity_def]
    · refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
      push_cast; ring_nf
  have hd_pos := h.depth_pos
  have hexp : 2 * d = 1 + (2 * (d - 1) + 1) := by omega
  have hρ_full :
      (gluedSignedTree S r).dephasingEvolvedDensity (1 / 2) p (gluedLeftRoot S.graph r) (2 * d) =
        ∑ v ∈ C₀.attach,
          (((C₀.card : ℝ)⁻¹ : ℝ) : ℂ) •
            noisyWalkEvol U (pureDephasingKraus p) (2 * (d - 1) + 1)
              (pureStateDensity (Pi.single (mkIn v) 1)) +
          ∑ v₁ ∈ C₀.attach, ∑ v₂ ∈ C₀.attach with v₂ ≠ v₁,
            ((((1 - p) ^ (2 * d) * (C₀.card : ℝ)⁻¹ : ℝ) : ℂ)) •
              Matrix.vecMulVec (Pi.single (rOut v₁) (1 : ℂ)) (star (Pi.single (rOut v₂) 1)) := by
    rw [SignedSimpleGraph.dephasingEvolvedDensity_def, hexp, noisyWalkEvol_add]
    have h1 : noisyWalkEvol ((gluedSignedTree S r).szegedyWalk (1 / 2)) (pureDephasingKraus p) 1
        (pureStateDensity ((gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r))) =
        noisyWalkStep U (pureDephasingKraus p)
          (pureStateDensity ((gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r))) :=
      noisyWalkEvol_one _ _ _
    rw [h1, hρ1]
    have hsm :
        (∑ v ∈ C₀.attach, (((C₀.card : ℝ)⁻¹ : ℝ) : ℂ) • pureStateDensity (Pi.single (mkIn v) 1) +
          ∑ v₁ ∈ C₀.attach, ∑ v₂ ∈ C₀.attach with v₂ ≠ v₁,
            ((((1 - p) * (C₀.card : ℝ)⁻¹ : ℝ) : ℂ)) •
              Matrix.vecMulVec (Pi.single (mkIn v₁) (1 : ℂ)) (star (Pi.single (mkIn v₂) 1))) =
          (1 : ℂ) • (∑ v ∈ C₀.attach,
              (((C₀.card : ℝ)⁻¹ : ℝ) : ℂ) • pureStateDensity (Pi.single (mkIn v) 1)) +
            (1 : ℂ) • (∑ v₁ ∈ C₀.attach, ∑ v₂ ∈ C₀.attach with v₂ ≠ v₁,
              ((((1 - p) * (C₀.card : ℝ)⁻¹ : ℝ) : ℂ)) •
                Matrix.vecMulVec (Pi.single (mkIn v₁) (1 : ℂ))
                  (star (Pi.single (mkIn v₂) 1))) := by
      rw [one_smul, one_smul]
    rw [hsm, noisyWalkEvol_smul_add, one_smul, one_smul, noisyWalkEvol_sum, noisyWalkEvol_sum]
    congr 1
    · refine Finset.sum_congr rfl fun v _ ↦ by rw [noisyWalkEvol_smul]
    · refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [noisyWalkEvol_sum]
      refine Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
      have hne : v₁.1 ≠ v₂.1 := fun heq ↦ (Finset.mem_filter.mp hv₂).2 (Subtype.ext heq.symm)
      have hcv₁ := h.isTree.mem_childrenFinset_iff.mp v₁.2
      have hcv₂ := h.isTree.mem_childrenFinset_iff.mp v₂.2
      have hdv₁ : d - S.graph.dist r v₁.1 = d - 1 := by
        have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv₁).2
        rw [SimpleGraph.dist_self] at this
        omega
      have hdv₂ : d - S.graph.dist r v₂.1 = d - 1 := by
        have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv₂).2
        rw [SimpleGraph.dist_self] at this
        omega
      have ht₁ :
          (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (2 * (d - 1) + 1)).mulVec
              (Pi.single (leftSubtreeInDart S r h.isTree hcv₁.ne_root) 1) =
            Pi.single (rOut v₁) 1 := by
        simpa only [hdv₁] using gluedSignedTree_subtree_transfer h hcv₁.ne_root
      have ht₂ :
          (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (2 * (d - 1) + 1)).mulVec
              (Pi.single (leftSubtreeInDart S r h.isTree hcv₂.ne_root) 1) =
            Pi.single (rOut v₂) 1 := by
        simpa only [hdv₂] using gluedSignedTree_subtree_transfer h hcv₂.ne_root
      rw [noisyWalkEvol_smul,
        noisyWalkEvol_offDiag_children h hp0 hp1 hcv₁ hcv₂ hne (2 * (d - 1) + 1)
          (by rw [hdv₁]),
        ht₁, ht₂, smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, Complex.ofReal_inj, pow_add, pow_one]
      ring
  have hquad := subtree_combine_quad_eval h C₀ hC₀_pos
    (fun v ↦ h.isTree.mem_childrenFinset_iff.mp v.2)
    (fun v ↦ noisyWalkEvol U (pureDephasingKraus p) (2 * (d - 1) + 1)
      (pureStateDensity (Pi.single (mkIn v) 1)))
    (treeDephasingWeight h p) ((1 - p) ^ (2 * d))
    (fun v d₁ d₂ hnot ↦ by
      have hcv := h.isTree.mem_childrenFinset_iff.mp v.2
      have hdv : d - S.graph.dist r v.1 = d - 1 := by
        have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv).2
        rw [SimpleGraph.dist_self] at this; omega
      exact (gluedSignedTree_subtree_dephasing_step h hp0 hp1 (d - 1) hcv.ne_root hdv).1
        d₁ d₂ hnot)
    (fun v ↦ by
      have hcv := h.isTree.mem_childrenFinset_iff.mp v.2
      have hdv : d - S.graph.dist r v.1 = d - 1 := by
        have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv).2
        rw [SimpleGraph.dist_self] at this; omega
      exact (gluedSignedTree_subtree_dephasing_step h hp0 hp1 (d - 1) hcv.ne_root hdv).2)
  rw [SignedSimpleGraph.dephasingStateFidelity_def, pureTargetFidelity_def,
    rightRoot_vertexState_expanded h, hρ_full, hquad, RCLike.re_eq_complex_re, Complex.ofReal_re,
    treeDephasingWeight_of_dist_lt h p (by rw [SimpleGraph.dist_self]; exact hd_pos),
    SimpleGraph.dist_self, Nat.sub_zero]

end RecursiveDephasingFormula

/-! ### Complete Binary Glued Trees of Arbitrary Depth `d` and True `p = 0.02` Hop Horizon -/

section BinaryTreeDephasing

/-- Closed-form recursive interleaved pure-dephasing target fidelity on a complete binary glued
tree of depth `m`: `F(0) = 1` and `F(m + 1) = (1/2) * F(m) + (1/2) * (1 - p)^{2(m + 1)}`. -/
def binaryTreeDephasingFidelity (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => (1 / 2) * binaryTreeDephasingFidelity p m + (1 / 2) * (1 - p) ^ (2 * (m + 1))

theorem binaryTreeDephasingFidelity_zero (p : ℝ) :
    binaryTreeDephasingFidelity p 0 = 1 := by
  with_unfolding_all rfl

theorem binaryTreeDephasingFidelity_succ (p : ℝ) (m : ℕ) :
    binaryTreeDephasingFidelity p (m + 1) =
      (1 / 2) * binaryTreeDephasingFidelity p m + (1 / 2) * (1 - p) ^ (2 * (m + 1)) := by
  with_unfolding_all rfl

theorem binaryTreeDephasingFidelity_one (p : ℝ) :
    binaryTreeDephasingFidelity p 1 = 1 / 2 + (1 / 2) * (1 - p) ^ 2 := by
  rw [binaryTreeDephasingFidelity_succ, binaryTreeDephasingFidelity_zero]; ring

theorem binaryTreeDephasingFidelity_two (p : ℝ) :
    binaryTreeDephasingFidelity p 2 =
      1 / 4 + (1 / 4) * (1 - p) ^ 2 + (1 / 2) * (1 - p) ^ 4 := by
  rw [binaryTreeDephasingFidelity_succ, binaryTreeDephasingFidelity_one]; ring

theorem binaryTreeDephasingFidelity_three (p : ℝ) :
    binaryTreeDephasingFidelity p 3 =
      1 / 8 + (1 / 8) * (1 - p) ^ 2 + (1 / 4) * (1 - p) ^ 4 + (1 / 2) * (1 - p) ^ 6 := by
  rw [binaryTreeDephasingFidelity_succ, binaryTreeDephasingFidelity_two]; ring

theorem binaryTreeDephasingFidelity_eq_sum (p : ℝ) (d : ℕ) :
    binaryTreeDephasingFidelity p d =
      (1 / 2 : ℝ) ^ d + ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ (d - j) * (1 - p) ^ (2 * (j + 1)) := by
  induction d with
  | zero => rw [binaryTreeDephasingFidelity_zero]; simp
  | succ d ih =>
    rw [binaryTreeDephasingFidelity_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel_left,
      pow_one, pow_succ', mul_add, Finset.mul_sum]
    have hsum : (∑ x ∈ Finset.range d, (1 / 2 : ℝ) *
          ((1 / 2 : ℝ) ^ (d - x) * (1 - p) ^ (2 * (x + 1)))) =
        ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ (d + 1 - j) * (1 - p) ^ (2 * (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j < d := Finset.mem_range.mp hj
      rw [show d + 1 - j = (d - j) + 1 by omega, pow_succ']
      ring
    rw [hsum]
    ring

theorem treeDephasingWeight_binary {V : Type*} [Fintype V]
    {S : SignedSimpleGraph V} [DecidableRel S.graph.Adj] {r : V} {d : ℕ}
    {levelSign : ℕ → Graph.Sign} (h : IsAlternatingUniformSignedTree S r d levelSign)
    (hbin : ∀ u : V, ¬ IsRootedLeaf S.graph r u → (h.isTree.childrenFinset r u).card = 2)
    (p : ℝ) :
    ∀ (m : ℕ) (u : V), d - S.graph.dist r u = m →
      treeDephasingWeight h p u = binaryTreeDephasingFidelity p m := by
  intro m
  induction m with
  | zero =>
    intro u hm
    have hdu : S.graph.dist r u = d := by have := h.dist_le_depth u; omega
    have hleaf : IsRootedLeaf S.graph r u := (h.isRootedLeaf_iff_dist_eq u).mpr hdu
    rw [treeDephasingWeight_of_isRootedLeaf h p hleaf, binaryTreeDephasingFidelity_zero]
  | succ m ih =>
    intro u hm
    have hu_lt : S.graph.dist r u < d := by have := h.dist_le_depth u; omega
    have hu_nl : ¬ IsRootedLeaf S.graph r u := (h.not_isRootedLeaf_iff_dist_lt u).mpr hu_lt
    have hcard : (h.isTree.childrenFinset r u).card = 2 := hbin u hu_nl
    rw [treeDephasingWeight_of_dist_lt h p hu_lt, binaryTreeDephasingFidelity_succ, hcard]
    have hsum : ∑ v ∈ h.isTree.childrenFinset r u, treeDephasingWeight h p v =
        2 * binaryTreeDephasingFidelity p m := by
      have hcongr : ∀ v ∈ h.isTree.childrenFinset r u,
          treeDephasingWeight h p v = binaryTreeDephasingFidelity p m := fun v hv ↦ by
        have hcv := h.isTree.mem_childrenFinset_iff.mp hv
        have hdv : d - S.graph.dist r v = m := by
          have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv).2; omega
        exact ih v hdv
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast; ring
    rw [hsum, hm]
    norm_num; ring

/-- For every complete binary alternating uniform glued signed tree of arbitrary depth `d ≥ 1`
(i.e. every internal vertex has exactly `2` children), the exact interleaved pure-dephasing target
fidelity at arrival time `τ = 2 * d` equals `binaryTreeDephasingFidelity p d`. -/
theorem gluedSignedTree_binary_dephasingStateFidelity {V : Type*} [Fintype V] [DecidableEq V]
    {S : SignedSimpleGraph V} [DecidableRel S.graph.Adj] {r : V} {d : ℕ}
    {levelSign : ℕ → Graph.Sign} (h : IsAlternatingUniformSignedTree S r d levelSign)
    (hbin : ∀ u : V, ¬ IsRootedLeaf S.graph r u → (h.isTree.childrenFinset r u).card = 2)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (gluedSignedTree S r).dephasingStateFidelity (1 / 2) p (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) (2 * d) = binaryTreeDephasingFidelity p d := by
  rw [gluedSignedTree_dephasingStateFidelity h hp0 hp1,
    treeDephasingWeight_binary h hbin p d r (by rw [SimpleGraph.dist_self, Nat.sub_zero])]

/-- For every depth `m ≥ 1` and every `p ∈ (0, 1]`, `binaryTreeDephasingFidelity p m < 1`. -/
theorem binaryTreeDephasingFidelity_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ {m : ℕ}, 1 ≤ m → binaryTreeDephasingFidelity p m < 1
  | 0, hm => by omega
  | 1, _ => by
    rw [binaryTreeDephasingFidelity_one]
    have hq : (1 - p) ^ 2 < 1 := by nlinarith
    linarith
  | m + 2, _ => by
    rw [binaryTreeDephasingFidelity_succ]
    have hih := binaryTreeDephasingFidelity_lt_one hp0 hp1 (m := m + 1) (by omega)
    have hq : (1 - p) ^ (2 * (m + 2)) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith

/-- For every depth `d ≥ 2` and `p ∈ (0, 1]`, `binaryTreeDephasingFidelity p d` is strictly
smaller than the naive two-path formula `1/2 + (1/2)(1 - p)^{2d}`. -/
theorem binaryTreeDephasingFidelity_lt_twoPath {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) :
    binaryTreeDephasingFidelity p d < 1 / 2 + (1 / 2) * (1 - p) ^ (2 * d) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [binaryTreeDephasingFidelity_succ]
  have hm1 : 1 ≤ m := by omega
  linarith [binaryTreeDephasingFidelity_lt_one hp0 hp1 hm1]

/-- General depth-`d ≥ 2` refutation of the two-path formula on complete binary glued trees:
for every complete binary `IsAlternatingUniformSignedTree` of depth `d ≥ 2` and every `p ∈ (0, 1]`,
`F_phase(2d; p) < 1/2 + (1/2)(1 - p)^{2d}`. -/
theorem gluedSignedTree_binary_dephasingStateFidelity_lt_twoPath {V : Type*} [Fintype V]
    [DecidableEq V] {S : SignedSimpleGraph V} [DecidableRel S.graph.Adj] {r : V} {d : ℕ}
    {levelSign : ℕ → Graph.Sign} (h : IsAlternatingUniformSignedTree S r d levelSign)
    (hbin : ∀ u : V, ¬ IsRootedLeaf S.graph r u → (h.isTree.childrenFinset r u).card = 2)
    (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (gluedSignedTree S r).dephasingStateFidelity (1 / 2) p (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) (2 * d) < 1 / 2 + (1 / 2) * (1 - p) ^ (2 * d) := by
  rw [gluedSignedTree_binary_dephasingStateFidelity h hbin hp0.le hp1]
  exact binaryTreeDephasingFidelity_lt_twoPath hp0 hp1 hd

theorem binaryTreeDephasingFidelity_succ_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ m : ℕ, 1 ≤ m → binaryTreeDephasingFidelity p (m + 1) < binaryTreeDephasingFidelity p m
  | 0, hm => by omega
  | 1, _ => by
    rw [binaryTreeDephasingFidelity_two, binaryTreeDephasingFidelity_one]
    by_cases hp_one : p = 1
    · subst hp_one; norm_num
    · have h0 : 0 < 1 - p := lt_of_le_of_ne (sub_nonneg.mpr hp1) (fun h ↦ hp_one (by linarith))
      have hsq : (1 - p) ^ 2 < 1 := by nlinarith
      have hsq_pos : 0 < (1 - p) ^ 2 := sq_pos_of_pos h0
      have hlt : (1 - p) ^ 4 < (1 - p) ^ 2 := by
        calc (1 - p) ^ 4 = (1 - p) ^ 2 * (1 - p) ^ 2 := by ring
          _ < 1 * (1 - p) ^ 2 := mul_lt_mul_of_pos_right hsq hsq_pos
          _ = (1 - p) ^ 2 := one_mul _
      linarith
  | m + 2, _ => by
    have hih := binaryTreeDephasingFidelity_succ_lt hp0 hp1 (m + 1) (by omega)
    by_cases hp_one : p = 1
    · subst hp_one
      have hpos : 0 < binaryTreeDephasingFidelity 1 (m + 1) := by
        rw [binaryTreeDephasingFidelity_eq_sum]
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1),
            (1 / 2 : ℝ) ^ (m + 1 - j) * (1 - (1 : ℝ)) ^ (2 * (j + 1)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 1)]
      have hpow1 : (1 - (1 : ℝ)) ^ (2 * (m + 1 + 1)) = 0 := by simp
      have hpow2 : (1 - (1 : ℝ)) ^ (2 * (m + 2 + 1)) = 0 := by simp
      rw [binaryTreeDephasingFidelity_succ, binaryTreeDephasingFidelity_succ, hpow1, hpow2]
      linarith
    · have h0 : 0 < 1 - p := lt_of_le_of_ne (sub_nonneg.mpr hp1) (fun h ↦ hp_one (by linarith))
      have hsq : (1 - p) ^ 2 < 1 := by nlinarith
      have hpos : 0 < (1 - p) ^ (2 * (m + 2)) := pow_pos h0 _
      have hpow : (1 - p) ^ (2 * (m + 2 + 1)) < (1 - p) ^ (2 * (m + 1 + 1)) := by
        rw [show 2 * (m + 2 + 1) = 2 * (m + 2) + 2 by omega, pow_add,
          show 2 * (m + 1 + 1) = 2 * (m + 2) by omega]
        calc (1 - p) ^ (2 * (m + 2)) * (1 - p) ^ 2 < (1 - p) ^ (2 * (m + 2)) * 1 :=
              mul_lt_mul_of_pos_left hsq hpos
          _ = (1 - p) ^ (2 * (m + 2)) := mul_one _
      conv_lhs => rw [binaryTreeDephasingFidelity_succ]
      conv_rhs => rw [binaryTreeDephasingFidelity_succ]
      linarith

theorem binaryTreeDephasingFidelity_antitone {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    binaryTreeDephasingFidelity p b ≤ binaryTreeDephasingFidelity p a := by
  induction hab with
  | refl => exact le_rfl
  | @step c hbc ih =>
    exact (binaryTreeDephasingFidelity_succ_lt hp0 hp1 c (ha.trans hbc)).le.trans ih

/-- At `p = 1 / 50 = 0.02`, a complete binary glued tree beats the classical `2 / 3` fidelity
benchmark at `τ = 2 * d` if and only if depth `d ≤ 11` (`τ ≤ 22` hops, strictly below `τ ≈ 55`). -/
theorem binaryTreeDephasingFidelity_one_fiftieth_gt_two_thirds_iff (d : ℕ) :
    binaryTreeDephasingFidelity (1 / 50) d > 2 / 3 ↔ d ≤ 11 := by
  have h11 : (2 / 3 : ℝ) < binaryTreeDephasingFidelity (1 / 50) 11 := by
    simp only [binaryTreeDephasingFidelity_succ, binaryTreeDephasingFidelity_zero]
    norm_num
  have h12 : binaryTreeDephasingFidelity (1 / 50) 12 < 2 / 3 := by
    simp only [binaryTreeDephasingFidelity_succ, binaryTreeDephasingFidelity_zero]
    norm_num
  constructor
  · intro hgt
    by_contra hd12
    have hle := binaryTreeDephasingFidelity_antitone (p := 1 / 50)
      (by norm_num) (by norm_num) (by omega : 1 ≤ 12) (by omega : 12 ≤ d)
    linarith
  · intro hd11
    by_cases hd0 : d = 0
    · subst hd0; rw [binaryTreeDephasingFidelity_zero]; norm_num
    · have hge := binaryTreeDephasingFidelity_antitone (p := 1 / 50)
        (by norm_num) (by norm_num) (by omega : 1 ≤ d) hd11
      linarith

/-- General depth-`d` `p = 1 / 50` hop horizon theorem on any complete binary alternating uniform
glued signed tree: `(gluedSignedTree S r).dephasingStateFidelity (1/2) (1/50) r₁ r₂ (2*d) > 2/3`
holds iff `d ≤ 11` (`τ ≤ 22` hops). -/
theorem gluedSignedTree_binary_dephasingStateFidelity_one_fiftieth_gt_two_thirds_iff
    {V : Type*} [Fintype V] [DecidableEq V] {S : SignedSimpleGraph V} [DecidableRel S.graph.Adj]
    {r : V} {d : ℕ} {levelSign : ℕ → Graph.Sign}
    (h : IsAlternatingUniformSignedTree S r d levelSign)
    (hbin : ∀ u : V, ¬ IsRootedLeaf S.graph r u → (h.isTree.childrenFinset r u).card = 2) :
    (gluedSignedTree S r).dephasingStateFidelity (1 / 2) (1 / 50) (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) (2 * d) > 2 / 3 ↔ d ≤ 11 := by
  rw [gluedSignedTree_binary_dephasingStateFidelity h hbin (by norm_num) (by norm_num)]
  exact binaryTreeDephasingFidelity_one_fiftieth_gt_two_thirds_iff d

end BinaryTreeDephasing

end Papers.arxiv_2609_39890
