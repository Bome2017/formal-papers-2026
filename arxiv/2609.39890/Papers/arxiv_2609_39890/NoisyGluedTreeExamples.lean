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

public import Papers.arxiv_2609_39890.GluedTreeExamples
public import Papers.arxiv_2609_39890.NoisyGluedTree

import Mathlib.Tactic.FinCases

/-!
# Concrete Glued-Tree Interleaved Pure-Dephasing Evaluations and Counterexamples

Concrete interleaved pure-dephasing evaluations and `p = 1 / 2` counterexamples to Section 6.2
(`Glued_Tree.tex:1172`) on the Section 4 binary and fault-tolerant pruned glued trees
(`fig2GluedGraph`, `fig3HalfTreeA`, `fig3TreeBHalfTree`, `fig3TreeCHalfTree`).

## Main declarations

- `Papers.arxiv_2609_39890.fig2GluedGraph_dephasingStateFidelity`,
  `Papers.arxiv_2609_39890.fig2GluedGraph_dephasingStateFidelity_half_ne_twoPath`: exact
  `binaryTreeDephasingFidelity p 2` fidelity and `11/32 ≠ 17/32` counterexample on
  `fig2GluedGraph` (`d = 2`, `τ = 4`).
- `Papers.arxiv_2609_39890.fig3HalfTreeA_dephasingStateFidelity`,
  `Papers.arxiv_2609_39890.fig3HalfTreeA_dephasingStateFidelity_half_ne_twoPath`: exact
  `binaryTreeDephasingFidelity p 3` fidelity and `23/128 ≠ 65/128` counterexample on
  `gluedSignedTree fig3HalfTreeA 0` (`d = 3`, `τ = 6`).
- `Papers.arxiv_2609_39890.fig3TreeB_dephasingStateFidelity_half`,
  `Papers.arxiv_2609_39890.fig3TreeC_dephasingStateFidelity_half`: exact `p = 1/2` evaluations
  `13/64` and `1/4` (`≠ 65/128`) on the non-uniform pruned glued trees of Figures 3(c) and 3(e).

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`),
Section 6.2 (`Glued_Tree.tex:1172`) instantiated on the concrete glued trees of Section 4
(`Glued_Tree.tex:403–838`).

## Formalization Notes

Documents concrete depth-`2` (`11/32 ≠ 17/32`) and depth-`3` (`23/128 ≠ 65/128`) refutations of
the Section 6.2 two-path extension to glued binary trees (`Glued_Tree.tex:1172`), along with
exact evaluations on the pruned Section 4 trees (`13/64` and `1/4`). See
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped ComplexOrder Matrix

section LocalConcreteHelpers

private theorem dist_and_isChild_local {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} (hT : G.IsTree) (par : Fin n → Fin n) (dep : Fin n → ℕ)
    (hdep0 : dep 0 = 0)
    (hpar : ∀ u : Fin n, u ≠ 0 →
      (par u).val < u.val ∧ G.Adj (par u) u ∧ dep u = dep (par u) + 1) :
    (∀ u : Fin n, G.dist 0 u = dep u) ∧
      (∀ u v : Fin n, hT.IsChild 0 u v ↔ v ≠ 0 ∧ u = par v) := by
  have hmain : ∀ k : ℕ, ∀ u : Fin n, u.val = k →
      G.dist 0 u = dep u ∧ (u ≠ 0 → hT.IsChild 0 (par u) u) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u huk
      by_cases hu0 : u = 0
      · subst hu0
        exact ⟨G.dist_self.trans hdep0.symm, fun h ↦ False.elim (h rfl)⟩
      · obtain ⟨hlt, hadj, hdep⟩ := hpar u hu0
        obtain ⟨hp_dist, hp_child⟩ := ih (par u).val (huk ▸ hlt) (par u) rfl
        rcases (hT.adj_iff_isChild_or_isChild (o := 0)).mp hadj with hc | hc_rev
        · refine ⟨?_, fun _ ↦ hc⟩
          rw [(hT.isChild_iff_adj_and_dist_eq.mp hc).2, hp_dist, hdep]
        · exfalso
          have hp_ne : par u ≠ 0 := hc_rev.ne_root
          have hueq : u = par (par u) := hc_rev.unique_parent (hp_child hp_ne)
          have hlt2 := (hpar (par u) hp_ne).1
          have huval : u.val = (par (par u)).val := congrArg Fin.val hueq
          omega
  refine ⟨fun u ↦ (hmain u.val u rfl).1, fun u v ↦ ?_⟩
  refine ⟨fun hc ↦ ⟨hc.ne_root, hc.unique_parent ((hmain v.val v rfl).2 hc.ne_root)⟩, ?_⟩
  rintro ⟨hv, rfl⟩
  exact (hmain v.val v rfl).2 hv

private def ex1Parent (u : Fin 7) : Fin 7 := ⟨(u.val - 1) / 2, by omega⟩

private def ex1Depth (u : Fin 7) : ℕ :=
  if u = 0 then 0 else if u.val ≤ 2 then 1 else 2

private def fig3Par (u : Fin 15) : Fin 15 := ⟨(u.val - 1) / 2, by omega⟩

private def fig3Dep (u : Fin 15) : ℕ :=
  if u = 0 then 0 else if u.val ≤ 2 then 1 else if u.val ≤ 6 then 2 else 3

private theorem dephasingStateFidelity_map_iso_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {S₁ : SignedSimpleGraph V₁} {S₂ : SignedSimpleGraph V₂}
    [DecidableRel S₁.graph.Adj] [DecidableRel S₂.graph.Adj] (φ : S₁.graph ≃g S₂.graph)
    (hsign : ∀ u v : V₁, S₁.graph.Adj u v → S₂.sign s(φ u, φ v) = S₁.sign s(u, v))
    (α : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : V₁) (t : ℕ) :
    S₂.dephasingStateFidelity α p (φ u) (φ v) t = S₁.dephasingStateFidelity α p u v t := by
  let U₁ := S₁.szegedyWalk α
  let U₂ := S₂.szegedyWalk α
  let e : S₁.graph.Dart ≃ S₂.graph.Dart := isoDartEquiv φ
  have hdeg_s : ∀ (x : V₁) (s : Graph.Sign),
      (Finset.univ.filter fun w ↦ S₂.graph.Adj (φ x) w ∧ S₂.sign s(φ x, w) = s).card =
        (Finset.univ.filter fun y ↦ S₁.graph.Adj x y ∧ S₁.sign s(x, y) = s).card := fun x s ↦
    (Finset.card_bij (fun y _ ↦ φ y)
      (fun y hy ↦ by
        obtain ⟨ha, hs⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.map_adj_iff.mpr ha,
          (hsign x y ha).trans hs⟩)
      (fun _ _ _ _ h ↦ φ.injective h)
      (fun w hw ↦ by
        obtain ⟨ha, hs⟩ := (Finset.mem_filter.mp hw).2
        have ha' : S₁.graph.Adj x (φ.symm w) := φ.map_adj_iff.mp (by simpa using ha)
        exact ⟨φ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha',
          (hsign x _ ha').symm.trans (by simpa using hs)⟩, φ.apply_symm_apply w⟩)).symm
  have hprob : ∀ d₁ : S₁.graph.Dart, S₂.arcProb α (e d₁) = S₁.arcProb α d₁ := fun d₁ ↦ by
    rcases d₁ with ⟨⟨x, y⟩, hadj⟩
    have hedge : (e ⟨(x, y), hadj⟩).edge = s(φ x, φ y) := by
      simp only [e, SimpleGraph.Dart.edge, isoDartEquiv_fst, isoDartEquiv_snd]
    simp only [SignedSimpleGraph.arcProb_def, e, isoDartEquiv_fst,
      S₂.negOutDeg_eq_card_filter, S₁.negOutDeg_eq_card_filter,
      S₂.posOutDeg_eq_card_filter, S₁.posOutDeg_eq_card_filter, hdeg_s,
      SignedSimpleGraph.dartSign_def, hedge, hsign x y hadj]
    rfl
  have hU : ∀ g f : S₁.graph.Dart, U₂ (e g) (e f) = U₁ g f := fun g f ↦ by
    dsimp [U₂, U₁]
    rw [S₂.szegedyWalk_apply, S₁.szegedyWalk_apply]
    simp only [e, isoDartEquiv_snd, isoDartEquiv_fst, φ.injective.eq_iff, isoDartEquiv_symm_dart,
      e.injective.eq_iff, hprob]
  have hdeg_v : ∀ x : V₁, S₂.graph.degree (φ x) = S₁.graph.degree x := fun x ↦ by
    rw [← S₂.graph.card_neighborFinset_eq_degree, ← S₁.graph.card_neighborFinset_eq_degree]
    exact (Finset.card_bij (fun y _ ↦ φ y)
      (fun y hy ↦ (mem_neighborFinset _ _ _).mpr
        (φ.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hy)))
      (fun _ _ _ _ h ↦ φ.injective h)
      (fun w hw ↦ ⟨φ.symm w, (mem_neighborFinset _ _ _).mpr
        (φ.map_adj_iff.mp (by simpa using (mem_neighborFinset _ _ _).mp hw)),
        φ.apply_symm_apply w⟩)).symm
  have hvs : ∀ x : V₁, S₂.vertexState (φ x) = fun d₂ ↦ S₁.vertexState x (e.symm d₂) := by
    intro x
    ext d₂
    obtain ⟨d₁, rfl⟩ := e.surjective d₂
    rw [SignedSimpleGraph.vertexState_apply, SignedSimpleGraph.vertexState_apply,
      S₂.card_outgoingDarts, S₁.card_outgoingDarts, hdeg_v x, Equiv.symm_apply_apply]
    simp only [e, isoDartEquiv_fst, φ.injective.eq_iff]
  have hevol : ∀ k : ℕ, ∀ f g : S₁.graph.Dart,
      (S₂.dephasingEvolvedDensity α p (φ u) k) (e f) (e g) =
        (S₁.dephasingEvolvedDensity α p u k) f g := by
    intro k
    induction k with
    | zero =>
      intro f g
      simp only [SignedSimpleGraph.dephasingEvolvedDensity_zero, pureStateDensity_apply, hvs u,
        Equiv.symm_apply_apply]
    | succ k ih =>
      intro f g
      rw [S₂.dephasingEvolvedDensity_succ hp0 hp1, S₁.dephasingEvolvedDensity_succ hp0 hp1,
        pureDephasingChannel_apply, pureDephasingChannel_apply]
      have hconj :
          (U₂ * S₂.dephasingEvolvedDensity α p (φ u) k * U₂ᴴ) (e f) (e g) =
            (U₁ * S₁.dephasingEvolvedDensity α p u k * U₁ᴴ) f g := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hU f a, hU g b, ih a b]
      by_cases hfg : f = g
      · subst hfg; simp only [↓reduceIte]; exact hconj
      · have hene : e f ≠ e g := fun h ↦ hfg (e.injective h)
        simp only [hfg, hene, ↓reduceIte]
        exact congrArg (((1 - p : ℝ) : ℂ) * ·) hconj
  rw [SignedSimpleGraph.dephasingStateFidelity_def,
    SignedSimpleGraph.dephasingStateFidelity_def, pureTargetFidelity_def, pureTargetFidelity_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hvs v]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Equiv.symm_apply_apply]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Equiv.symm_apply_apply, hevol t f g]

end LocalConcreteHelpers

section ConcreteEvaluations

private theorem example1HalfTree_isBinary :
    ∀ u : Fin 7, ¬ IsRootedLeaf example1HalfTree.graph 0 u →
      (example1HalfTree_isAlternatingUniformSignedTree.isTree.childrenFinset 0 u).card = 2 := by
  intro u hu
  have hlt := (example1HalfTree_isAlternatingUniformSignedTree.not_isRootedLeaf_iff_dist_lt u).mp hu
  have hnb : ∀ w : Fin 7,
      w ∈ example1HalfTree_isAlternatingUniformSignedTree.isTree.childrenFinset 0 u ↔
        example1HalfTree.graph.Adj u w ∧
          example1HalfTree.graph.dist 0 w = example1HalfTree.graph.dist 0 u + 1 := fun w ↦ by
    rw [IsTree.mem_childrenFinset_iff, IsTree.isChild_iff_adj_and_dist_eq]
  have hpar : ∀ x : Fin 7, x ≠ 0 →
      (ex1Parent x).val < x.val ∧ example1HalfTree.graph.Adj (ex1Parent x) x ∧
        ex1Depth x = ex1Depth (ex1Parent x) + 1 := by
    intro x hx
    rw [example1HalfTree_adj_iff, example1HalfEdgeFinset_def]
    fin_cases x <;> simp [ex1Parent, ex1Depth] at hx ⊢
  have hdist : ∀ x : Fin 7, example1HalfTree.graph.dist 0 x = ex1Depth x :=
    (dist_and_isChild_local example1HalfTree_isAlternatingUniformSignedTree.isTree
      ex1Parent ex1Depth rfl hpar).1
  rw [hdist u] at hlt
  have heq_ch : ∀ x w : Fin 7,
      w ∈ example1HalfTree_isAlternatingUniformSignedTree.isTree.childrenFinset 0 x ↔
        (x = 0 ∧ (w = 1 ∨ w = 2)) ∨ (x = 1 ∧ (w = 3 ∨ w = 4)) ∨ (x = 2 ∧ (w = 5 ∨ w = 6)) := by
    intro x w
    rw [IsTree.mem_childrenFinset_iff, IsTree.isChild_iff_adj_and_dist_eq, hdist, hdist,
      example1HalfTree_adj_iff, example1HalfEdgeFinset_def]
    fin_cases x <;> fin_cases w <;> simp [ex1Depth]
  fin_cases u
  · have : example1HalfTree_isAlternatingUniformSignedTree.isTree.childrenFinset 0 0 = {1, 2} := by
      ext w; rw [heq_ch]; simp
    simp [this]
  · have : example1HalfTree_isAlternatingUniformSignedTree.isTree.childrenFinset 0 1 = {3, 4} := by
      ext w; rw [heq_ch]; simp
    simp [this]
  · have : example1HalfTree_isAlternatingUniformSignedTree.isTree.childrenFinset 0 2 = {5, 6} := by
      ext w; rw [heq_ch]; simp
    simp [this]
  all_goals (exfalso; revert hlt; decide)

/-- Exact interleaved pure-dephasing fidelity `(1/4)(1 + (1 - p)^2 + 2(1 - p)^4)` on
`fig2GluedGraph` (`d = 2`, `τ = 4`) for all `p ∈ [0, 1]`. -/
theorem fig2GluedGraph_dephasingStateFidelity {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fig2GluedGraph.dephasingStateFidelity (1 / 2) p 0 7 4 =
      binaryTreeDephasingFidelity p 2 := by
  have h0 : fig2GluedIso 0 = gluedLeftRoot example1HalfTree.graph 0 := fig2GluedIso_zero
  have h7 : fig2GluedIso 7 = gluedRightRoot example1HalfTree.graph 0 := fig2GluedIso_seven
  have hiso := dephasingStateFidelity_map_iso_iff fig2GluedIso fig2GluedIso_sign
    (1 / 2) hp0 hp1 0 7 4
  rw [← hiso, h0, h7, show (4 : ℕ) = 2 * 2 by rfl]
  exact gluedSignedTree_binary_dephasingStateFidelity
    example1HalfTree_isAlternatingUniformSignedTree example1HalfTree_isBinary hp0 hp1

/-- Counterexample on `fig2GluedGraph` at `p = 1 / 2` (`11 / 32 ≠ 17 / 32`) refuting the two-path
formula `1/2 + (1/2)(1 - p)^4` from Section 6.2 (`Glued_Tree.tex:1172`). -/
theorem fig2GluedGraph_dephasingStateFidelity_half_ne_twoPath :
    fig2GluedGraph.dephasingStateFidelity (1 / 2) (1 / 2) 0 7 4 = 11 / 32 ∧
      fig2GluedGraph.dephasingStateFidelity (1 / 2) (1 / 2) 0 7 4 ≠
        1 / 2 + (1 / 2) * (1 - (1 / 2 : ℝ)) ^ 4 := by
  have h := fig2GluedGraph_dephasingStateFidelity (p := 1 / 2) (by norm_num) (by norm_num)
  rw [binaryTreeDephasingFidelity_two] at h
  norm_num at h
  exact ⟨h, by rw [h]; norm_num⟩

private theorem fig3_dist_and_isChild :
    (∀ u : Fin 15, fig3HalfTreeA.graph.dist 0 u = fig3Dep u) ∧
      (∀ u v : Fin 15,
        fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsChild 0 u v ↔
          v ≠ 0 ∧ u = fig3Par v) := by
  have hpar : ∀ x : Fin 15, x ≠ 0 →
      (fig3Par x).val < x.val ∧ fig3HalfTreeA.graph.Adj (fig3Par x) x ∧
        fig3Dep x = fig3Dep (fig3Par x) + 1 := by
    intro x hx
    rw [fig3HalfTreeA_adj_iff, fig3HalfEdgeFinset_def]
    fin_cases x <;> simp [fig3Par, fig3Dep] at hx ⊢
  exact dist_and_isChild_local fig3HalfTreeA_isAlternatingUniformSignedTree.isTree
    fig3Par fig3Dep rfl hpar

private theorem fig3HalfTreeA_isBinary :
    ∀ u : Fin 15, ¬ IsRootedLeaf fig3HalfTreeA.graph 0 u →
      (fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.childrenFinset 0 u).card = 2 := by
  intro u hu
  have hlt := (fig3HalfTreeA_isAlternatingUniformSignedTree.not_isRootedLeaf_iff_dist_lt u).mp hu
  have hdist := fig3_dist_and_isChild.1
  rw [hdist u] at hlt
  have heq_ch : ∀ x w : Fin 15,
      w ∈ fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.childrenFinset 0 x ↔
        w ≠ 0 ∧ x = fig3Par w := fun x w ↦ by
    rw [IsTree.mem_childrenFinset_iff, fig3_dist_and_isChild.2]
  fin_cases u
  · have : fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.childrenFinset 0 0 = {1, 2} := by
      ext w; rw [heq_ch]; fin_cases w <;> decide
    simp [this]
  · have : fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.childrenFinset 0 1 = {3, 4} := by
      ext w; rw [heq_ch]; fin_cases w <;> decide
    simp [this]
  · have : fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.childrenFinset 0 2 = {5, 6} := by
      ext w; rw [heq_ch]; fin_cases w <;> decide
    simp [this]
  · have : fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.childrenFinset 0 3 = {7, 8} := by
      ext w; rw [heq_ch]; fin_cases w <;> decide
    simp [this]
  · have : fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.childrenFinset 0 4 = {9, 10} := by
      ext w; rw [heq_ch]; fin_cases w <;> decide
    simp [this]
  · have : fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.childrenFinset 0 5 = {11, 12} := by
      ext w; rw [heq_ch]; fin_cases w <;> decide
    simp [this]
  · have : fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.childrenFinset 0 6 = {13, 14} := by
      ext w; rw [heq_ch]; fin_cases w <;> decide
    simp [this]
  all_goals (exfalso; revert hlt; decide)

/-- Exact interleaved pure-dephasing fidelity `binaryTreeDephasingFidelity p 3` on
`gluedSignedTree fig3HalfTreeA 0` (`d = 3`, `τ = 6`) for all `p ∈ [0, 1]`. -/
theorem fig3HalfTreeA_dephasingStateFidelity {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (gluedSignedTree fig3HalfTreeA 0).dephasingStateFidelity (1 / 2) p
      (gluedLeftRoot fig3HalfTreeA.graph 0) (gluedRightRoot fig3HalfTreeA.graph 0) 6 =
      binaryTreeDephasingFidelity p 3 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl]
  exact gluedSignedTree_binary_dephasingStateFidelity
    fig3HalfTreeA_isAlternatingUniformSignedTree fig3HalfTreeA_isBinary hp0 hp1

/-- Counterexample on `gluedSignedTree fig3HalfTreeA 0` (`d = 3`, `τ = 6`) at `p = 1 / 2`
(`23 / 128 ≠ 65 / 128`) refuting `1/2 + (1/2)(1 - p)^6`. -/
theorem fig3HalfTreeA_dephasingStateFidelity_half_ne_twoPath :
    (gluedSignedTree fig3HalfTreeA 0).dephasingStateFidelity (1 / 2) (1 / 2)
      (gluedLeftRoot fig3HalfTreeA.graph 0) (gluedRightRoot fig3HalfTreeA.graph 0) 6 = 23 / 128 ∧
      (gluedSignedTree fig3HalfTreeA 0).dephasingStateFidelity (1 / 2) (1 / 2)
        (gluedLeftRoot fig3HalfTreeA.graph 0) (gluedRightRoot fig3HalfTreeA.graph 0) 6 ≠
        1 / 2 + (1 / 2) * (1 - (1 / 2 : ℝ)) ^ 6 := by
  have h := fig3HalfTreeA_dephasingStateFidelity (p := 1 / 2) (by norm_num) (by norm_num)
  rw [binaryTreeDephasingFidelity_three] at h
  norm_num at h
  exact ⟨h, by rw [h]; norm_num⟩

private theorem fig3_isChild_four_nine :
    fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsChild 0 4 9 := by
  rw [fig3_dist_and_isChild.2]; decide

private theorem fig3_isChild_four_ten :
    fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsChild 0 4 10 := by
  rw [fig3_dist_and_isChild.2]; decide

private theorem fig3_isChild_two_five :
    fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsChild 0 2 5 := by
  rw [fig3_dist_and_isChild.2]; decide

private theorem fig3_isChild_two_six :
    fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsChild 0 2 6 := by
  rw [fig3_dist_and_isChild.2]; decide

/-- Non-uniform `p = 1/2` evaluation on `fig3TreeBHalfTree` (after pruning leaf `9`):
interleaved pure-dephasing fidelity at `τ = 6` equals `13 / 64` (`≠ 65 / 128`). -/
theorem fig3TreeB_dephasingStateFidelity_half :
    (gluedSignedTree fig3TreeBHalfTree fig3TreeBRoot).dephasingStateFidelity (1 / 2) (1 / 2)
      (gluedLeftRoot fig3TreeBHalfTree.graph fig3TreeBRoot)
      (gluedRightRoot fig3TreeBHalfTree.graph fig3TreeBRoot) 6 = 13 / 64 := by
  have hT_orig := fig3HalfTreeA_isAlternatingUniformSignedTree
  have hd_orig := fig3_dist_and_isChild.1
  have hch_orig := fig3_dist_and_isChild.2
  have hB := prunedHalfTree_isAlternatingUniformSignedTree hT_orig
    fig3_isChild_four_nine fig3_isChild_four_ten (by decide)
  rw [show (6 : ℕ) = 2 * 3 by rfl,
    gluedSignedTree_dephasingStateFidelity hB (by norm_num) (by norm_num)]
  have hanc_iff : ∀ y : Fin 15, hT_orig.isTree.IsAncestor 0 9 y ↔ y = 9 := fun y ↦ by
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hT_orig.isTree.isAncestor_refl 0 9⟩
    have hle := hT_orig.isTree.isAncestor_iff_dist_add_dist_eq.mp hy
    have hd9 : fig3HalfTreeA.graph.dist 0 9 = 3 := by rw [hd_orig 9]; decide
    have hdy : fig3HalfTreeA.graph.dist 0 y ≤ 3 := hT_orig.dist_le_depth y
    have : fig3HalfTreeA.graph.dist 9 y = 0 := by omega
    exact (hT_orig.isTree.connected.dist_eq_zero_iff.mp this).symm
  have hdist_B : ∀ u : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x},
      fig3TreeBHalfTree.graph.dist fig3TreeBRoot u = fig3Dep u.1 := fun u ↦ by
    rw [← hd_orig u.1]
    have hex_w : ∃ q : fig3TreeBHalfTree.graph.Walk fig3TreeBRoot u,
        q.length = fig3HalfTreeA.graph.dist 0 u.1 := by
      let hp := hT_orig.isTree.uniquePath 0 u.1
      have hin : ∀ y ∈ hp.support, ¬ hT_orig.isTree.IsAncestor 0 9 y := fun y hy h9y ↦ by
        have hyu : hT_orig.isTree.IsAncestor 0 y u.1 :=
          (hT_orig.isTree.isAncestor_def 0 y u.1).mpr hy
        exact u.2 (hT_orig.isTree.isAncestor_trans h9y hyu)
      clear hd_orig hch_orig hB hanc_iff
      have hsub : ∀ {a b : Fin 15} (ha : ¬ hT_orig.isTree.IsAncestor 0 9 a)
          (hb : ¬ hT_orig.isTree.IsAncestor 0 9 b) (w : fig3HalfTreeA.graph.Walk a b),
          (∀ y ∈ w.support, ¬ hT_orig.isTree.IsAncestor 0 9 y) →
          ∃ q : fig3TreeBHalfTree.graph.Walk ⟨a, ha⟩ ⟨b, hb⟩, q.length = w.length := by
        intro a b ha hb w hw
        induction w with
        | nil => exact ⟨.nil, rfl⟩
        | @cons x y z hadj tail ih =>
          have hy : ¬ hT_orig.isTree.IsAncestor 0 9 y := hw y (by simp [Walk.support_cons])
          obtain ⟨qt, hlt⟩ := ih hy hb fun m hm ↦ hw m (by simp [Walk.support_cons, hm])
          have hadj' : fig3TreeBHalfTree.graph.Adj ⟨x, ha⟩ ⟨y, hy⟩ := by
            rw [prunedHalfTree_graph]; exact hadj
          exact ⟨Walk.cons hadj' qt, by simp [hlt]⟩
      have ha0 : ¬ hT_orig.isTree.IsAncestor 0 9 0 := by simpa using fig3TreeBRoot.2
      obtain ⟨q, hq⟩ := hsub ha0 u.2 hp hin
      have hroot_eq : (⟨0, ha0⟩ : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x}) =
          fig3TreeBRoot := Subtype.ext (prunedRoot_val _ _).symm
      exact ⟨q.copy hroot_eq rfl,
        by rw [Walk.length_copy, hq, hT_orig.isTree.uniquePath_length_eq_dist 0 u.1]⟩
    obtain ⟨q, hq⟩ := hex_w
    have hle1 : fig3TreeBHalfTree.graph.dist fig3TreeBRoot u ≤ fig3HalfTreeA.graph.dist 0 u.1 :=
      (SimpleGraph.dist_le q).trans_eq hq
    obtain ⟨q', hq'⟩ := (hB.isTree.connected fig3TreeBRoot u).exists_walk_length_eq_dist
    have hle2 : fig3HalfTreeA.graph.dist 0 u.1 ≤ fig3TreeBHalfTree.graph.dist fig3TreeBRoot u := by
      let hom : fig3TreeBHalfTree.graph →g fig3HalfTreeA.graph :=
        { toFun := fun z ↦ z.1
          map_rel' := fun {a b} hab ↦ by rw [prunedHalfTree_graph] at hab; exact hab }
      have hroot_val : hom fig3TreeBRoot = 0 := prunedRoot_val _ _
      exact (SimpleGraph.dist_le ((q'.map hom).copy hroot_val rfl)).trans_eq
        (by rw [Walk.length_copy, Walk.length_map, hq'])
    exact le_antisymm hle1 hle2
  have hleaf_eq : ∀ u : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x},
      IsRootedLeaf fig3TreeBHalfTree.graph fig3TreeBRoot u ↔ fig3Dep u.1 = 3 := fun u ↦ by
    rw [hB.isRootedLeaf_iff_dist_eq, hdist_B]
  have hch_eq : ∀ u v : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x},
      v ∈ hB.isTree.childrenFinset fig3TreeBRoot u ↔ v.1 ≠ 0 ∧ u.1 = fig3Par v.1 := fun u v ↦ by
    rw [hB.isTree.mem_childrenFinset_iff, hB.isTree.isChild_iff_adj_and_dist_eq, hdist_B, hdist_B,
      prunedHalfTree_graph]
    change (fig3HalfTreeA.graph.Adj u.1 v.1 ∧ fig3Dep v.1 = fig3Dep u.1 + 1) ↔ _
    rw [← hd_orig u.1, ← hd_orig v.1, ← hT_orig.isTree.isChild_iff_adj_and_dist_eq, hch_orig]
  have h_not_anc : ∀ k : Fin 15, k ≠ 9 → ¬ hT_orig.isTree.IsAncestor 0 9 k := fun k hk hanc ↦
    hk ((hanc_iff k).mp hanc)
  have hwt_val : ∀ k : Fin 15, ∀ hk : ¬ hT_orig.isTree.IsAncestor 0 9 k,
      fig3Dep k = 3 → treeDephasingWeight hB (1 / 2) ⟨k, hk⟩ = 1 := fun k hk hdep ↦
    treeDephasingWeight_of_isRootedLeaf hB (1 / 2) ((hleaf_eq ⟨k, hk⟩).mpr hdep)
  have hwt10 : treeDephasingWeight hB (1 / 2) ⟨10, h_not_anc 10 (by decide)⟩ = 1 :=
    hwt_val 10 _ (by decide)
  have hwt7 : treeDephasingWeight hB (1 / 2) ⟨7, h_not_anc 7 (by decide)⟩ = 1 :=
    hwt_val 7 _ (by decide)
  have hwt8 : treeDephasingWeight hB (1 / 2) ⟨8, h_not_anc 8 (by decide)⟩ = 1 :=
    hwt_val 8 _ (by decide)
  have hwt11 : treeDephasingWeight hB (1 / 2) ⟨11, h_not_anc 11 (by decide)⟩ = 1 :=
    hwt_val 11 _ (by decide)
  have hwt12 : treeDephasingWeight hB (1 / 2) ⟨12, h_not_anc 12 (by decide)⟩ = 1 :=
    hwt_val 12 _ (by decide)
  have hwt13 : treeDephasingWeight hB (1 / 2) ⟨13, h_not_anc 13 (by decide)⟩ = 1 :=
    hwt_val 13 _ (by decide)
  have hwt14 : treeDephasingWeight hB (1 / 2) ⟨14, h_not_anc 14 (by decide)⟩ = 1 :=
    hwt_val 14 _ (by decide)
  have hwt4 : treeDephasingWeight hB (1 / 2) ⟨4, h_not_anc 4 (by decide)⟩ = 1 := by
    let u4 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x} := ⟨4, h_not_anc 4 (by decide)⟩
    have hlt4 : fig3TreeBHalfTree.graph.dist fig3TreeBRoot u4 < 3 := by
      rw [hdist_B]; change fig3Dep 4 < 3; decide
    have hch4 : hB.isTree.childrenFinset fig3TreeBRoot u4 =
        {⟨10, h_not_anc 10 (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_singleton, Subtype.ext_iff]
      have hv := v.2; rw [hanc_iff] at hv; rcases v with ⟨v, _⟩
      dsimp only [u4]; fin_cases v <;> simp [fig3Par] at hv ⊢
    rw [treeDephasingWeight_of_dist_lt hB (1 / 2) hlt4, hch4, Finset.sum_singleton,
      Finset.card_singleton, hwt10, hdist_B]
    dsimp [u4, fig3Dep]; norm_num
  have hwt3 : treeDephasingWeight hB (1 / 2) ⟨3, h_not_anc 3 (by decide)⟩ = 5 / 8 := by
    let u3 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x} := ⟨3, h_not_anc 3 (by decide)⟩
    have hlt3 : fig3TreeBHalfTree.graph.dist fig3TreeBRoot u3 < 3 := by
      rw [hdist_B]; change fig3Dep 3 < 3; decide
    have hch3 : hB.isTree.childrenFinset fig3TreeBRoot u3 =
        {⟨7, h_not_anc 7 (by decide)⟩, ⟨8, h_not_anc 8 (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      rcases v with ⟨v, _⟩
      dsimp only [u3]; fin_cases v <;> simp [fig3Par]
    have hne : (⟨7, h_not_anc 7 (by decide)⟩ :
        {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x}) ≠ ⟨8, h_not_anc 8 (by decide)⟩ := by
      simp
    rw [treeDephasingWeight_of_dist_lt hB (1 / 2) hlt3, hch3, Finset.sum_pair hne,
      Finset.card_pair hne, hwt7, hwt8, hdist_B]
    dsimp [u3, fig3Dep]; norm_num
  have hwt5 : treeDephasingWeight hB (1 / 2) ⟨5, h_not_anc 5 (by decide)⟩ = 5 / 8 := by
    let u5 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x} := ⟨5, h_not_anc 5 (by decide)⟩
    have hlt5 : fig3TreeBHalfTree.graph.dist fig3TreeBRoot u5 < 3 := by
      rw [hdist_B]; change fig3Dep 5 < 3; decide
    have hch5 : hB.isTree.childrenFinset fig3TreeBRoot u5 =
        {⟨11, h_not_anc 11 (by decide)⟩, ⟨12, h_not_anc 12 (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      rcases v with ⟨v, _⟩
      dsimp only [u5]; fin_cases v <;> simp [fig3Par]
    have hne : (⟨11, h_not_anc 11 (by decide)⟩ :
        {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x}) ≠ ⟨12, h_not_anc 12 (by decide)⟩ := by
      simp
    rw [treeDephasingWeight_of_dist_lt hB (1 / 2) hlt5, hch5, Finset.sum_pair hne,
      Finset.card_pair hne, hwt11, hwt12, hdist_B]
    dsimp [u5, fig3Dep]; norm_num
  have hwt6 : treeDephasingWeight hB (1 / 2) ⟨6, h_not_anc 6 (by decide)⟩ = 5 / 8 := by
    let u6 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x} := ⟨6, h_not_anc 6 (by decide)⟩
    have hlt6 : fig3TreeBHalfTree.graph.dist fig3TreeBRoot u6 < 3 := by
      rw [hdist_B]; change fig3Dep 6 < 3; decide
    have hch6 : hB.isTree.childrenFinset fig3TreeBRoot u6 =
        {⟨13, h_not_anc 13 (by decide)⟩, ⟨14, h_not_anc 14 (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      rcases v with ⟨v, _⟩
      dsimp only [u6]; fin_cases v <;> simp [fig3Par]
    have hne : (⟨13, h_not_anc 13 (by decide)⟩ :
        {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x}) ≠ ⟨14, h_not_anc 14 (by decide)⟩ := by
      simp
    rw [treeDephasingWeight_of_dist_lt hB (1 / 2) hlt6, hch6, Finset.sum_pair hne,
      Finset.card_pair hne, hwt13, hwt14, hdist_B]
    dsimp [u6, fig3Dep]; norm_num
  have hwt1 : treeDephasingWeight hB (1 / 2) ⟨1, h_not_anc 1 (by decide)⟩ = 7 / 16 := by
    let u1 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x} := ⟨1, h_not_anc 1 (by decide)⟩
    have hlt1 : fig3TreeBHalfTree.graph.dist fig3TreeBRoot u1 < 3 := by
      rw [hdist_B]; change fig3Dep 1 < 3; decide
    have hch1 : hB.isTree.childrenFinset fig3TreeBRoot u1 =
        {⟨3, h_not_anc 3 (by decide)⟩, ⟨4, h_not_anc 4 (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      rcases v with ⟨v, _⟩
      dsimp only [u1]; fin_cases v <;> simp [fig3Par]
    have hne : (⟨3, h_not_anc 3 (by decide)⟩ :
        {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x}) ≠ ⟨4, h_not_anc 4 (by decide)⟩ := by
      simp
    rw [treeDephasingWeight_of_dist_lt hB (1 / 2) hlt1, hch1, Finset.sum_pair hne,
      Finset.card_pair hne, hwt3, hwt4, hdist_B]
    dsimp [u1, fig3Dep]; norm_num
  have hwt2 : treeDephasingWeight hB (1 / 2) ⟨2, h_not_anc 2 (by decide)⟩ = 11 / 32 := by
    let u2 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x} := ⟨2, h_not_anc 2 (by decide)⟩
    have hlt2 : fig3TreeBHalfTree.graph.dist fig3TreeBRoot u2 < 3 := by
      rw [hdist_B]; change fig3Dep 2 < 3; decide
    have hch2 : hB.isTree.childrenFinset fig3TreeBRoot u2 =
        {⟨5, h_not_anc 5 (by decide)⟩, ⟨6, h_not_anc 6 (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      rcases v with ⟨v, _⟩
      dsimp only [u2]; fin_cases v <;> simp [fig3Par]
    have hne : (⟨5, h_not_anc 5 (by decide)⟩ :
        {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x}) ≠ ⟨6, h_not_anc 6 (by decide)⟩ := by
      simp
    rw [treeDephasingWeight_of_dist_lt hB (1 / 2) hlt2, hch2, Finset.sum_pair hne,
      Finset.card_pair hne, hwt5, hwt6, hdist_B]
    dsimp [u2, fig3Dep]; norm_num
  have hlt0 : fig3TreeBHalfTree.graph.dist fig3TreeBRoot fig3TreeBRoot < 3 := by
    rw [hdist_B, prunedRoot_val]; decide
  have hch0 : hB.isTree.childrenFinset fig3TreeBRoot fig3TreeBRoot =
      {⟨1, h_not_anc 1 (by decide)⟩, ⟨2, h_not_anc 2 (by decide)⟩} := by
    ext v
    rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
    rcases v with ⟨v, _⟩
    rw [prunedRoot_val]; fin_cases v <;> simp [fig3Par]
  have hne0 : (⟨1, h_not_anc 1 (by decide)⟩ :
      {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 9 x}) ≠ ⟨2, h_not_anc 2 (by decide)⟩ := by
    simp
  rw [treeDephasingWeight_of_dist_lt hB (1 / 2) hlt0, hch0, Finset.sum_pair hne0,
    Finset.card_pair hne0, hwt1, hwt2, hdist_B, prunedRoot_val]
  dsimp only [fig3Dep]; norm_num

/-- Non-uniform `p = 1/2` evaluation on `fig3TreeCHalfTree` (after pruning sector `{5, 11, 12}`):
interleaved pure-dephasing fidelity at `τ = 6` equals `1 / 4` (`≠ 65 / 128`). -/
theorem fig3TreeC_dephasingStateFidelity_half :
    (gluedSignedTree fig3TreeCHalfTree fig3TreeCRoot).dephasingStateFidelity (1 / 2) (1 / 2)
      (gluedLeftRoot fig3TreeCHalfTree.graph fig3TreeCRoot)
      (gluedRightRoot fig3TreeCHalfTree.graph fig3TreeCRoot) 6 = 1 / 4 := by
  have hT_orig := fig3HalfTreeA_isAlternatingUniformSignedTree
  have hd_orig := fig3_dist_and_isChild.1
  have hch_orig := fig3_dist_and_isChild.2
  have hC := prunedHalfTree_isAlternatingUniformSignedTree hT_orig
    fig3_isChild_two_five fig3_isChild_two_six (by decide)
  rw [show (6 : ℕ) = 2 * 3 by rfl,
    gluedSignedTree_dephasingStateFidelity hC (by norm_num) (by norm_num)]
  have hanc_iff : ∀ y : Fin 15,
      hT_orig.isTree.IsAncestor 0 5 y ↔ (y = 5 ∨ y = 11 ∨ y = 12) := fun y ↦ by
    rw [hT_orig.isTree.isAncestor_iff_dist_add_dist_eq]
    have hd5 : fig3HalfTreeA.graph.dist 0 5 = 2 := by rw [hd_orig 5]; decide
    constructor
    · intro hsum
      have hdy : fig3HalfTreeA.graph.dist 0 y ≤ 3 := hT_orig.dist_le_depth y
      have hdist_5y : fig3HalfTreeA.graph.dist 5 y ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdist_5y with h0 | h1
      · exact Or.inl (hT_orig.isTree.connected.dist_eq_zero_iff.mp h0).symm
      · have hadj : fig3HalfTreeA.graph.Adj 5 y := SimpleGraph.dist_eq_one_iff_adj.mp h1
        have hy_gt : fig3Dep y = 3 := by rw [← hd_orig y]; omega
        rw [fig3HalfTreeA_adj_iff, fig3HalfEdgeFinset_def] at hadj
        fin_cases y <;> simp [fig3Dep] at hadj hy_gt ⊢
    · rintro (rfl | rfl | rfl)
      · simp
      · have hadj : fig3HalfTreeA.graph.Adj 5 11 := by
          rw [fig3HalfTreeA_adj_iff, fig3HalfEdgeFinset_def]; decide
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, hd5, hd_orig 11]; decide
      · have hadj : fig3HalfTreeA.graph.Adj 5 12 := by
          rw [fig3HalfTreeA_adj_iff, fig3HalfEdgeFinset_def]; decide
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, hd5, hd_orig 12]; decide
  have hdist_C : ∀ u : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x},
      fig3TreeCHalfTree.graph.dist fig3TreeCRoot u = fig3Dep u.1 := fun u ↦ by
    rw [← hd_orig u.1]
    have hex_w : ∃ q : fig3TreeCHalfTree.graph.Walk fig3TreeCRoot u,
        q.length = fig3HalfTreeA.graph.dist 0 u.1 := by
      let hp := hT_orig.isTree.uniquePath 0 u.1
      have hin : ∀ y ∈ hp.support, ¬ hT_orig.isTree.IsAncestor 0 5 y := fun y hy h5y ↦ by
        have hyu : hT_orig.isTree.IsAncestor 0 y u.1 :=
          (hT_orig.isTree.isAncestor_def 0 y u.1).mpr hy
        exact u.2 (hT_orig.isTree.isAncestor_trans h5y hyu)
      clear hd_orig hch_orig hC hanc_iff
      have hsub : ∀ {a b : Fin 15} (ha : ¬ hT_orig.isTree.IsAncestor 0 5 a)
          (hb : ¬ hT_orig.isTree.IsAncestor 0 5 b) (w : fig3HalfTreeA.graph.Walk a b),
          (∀ y ∈ w.support, ¬ hT_orig.isTree.IsAncestor 0 5 y) →
          ∃ q : fig3TreeCHalfTree.graph.Walk ⟨a, ha⟩ ⟨b, hb⟩, q.length = w.length := by
        intro a b ha hb w hw
        induction w with
        | nil => exact ⟨.nil, rfl⟩
        | @cons x y z hadj tail ih =>
          have hy : ¬ hT_orig.isTree.IsAncestor 0 5 y := hw y (by simp [Walk.support_cons])
          obtain ⟨qt, hlt⟩ := ih hy hb fun m hm ↦ hw m (by simp [Walk.support_cons, hm])
          have hadj' : fig3TreeCHalfTree.graph.Adj ⟨x, ha⟩ ⟨y, hy⟩ := by
            rw [prunedHalfTree_graph]; exact hadj
          exact ⟨Walk.cons hadj' qt, by simp [hlt]⟩
      have ha0 : ¬ hT_orig.isTree.IsAncestor 0 5 0 := by simpa using fig3TreeCRoot.2
      obtain ⟨q, hq⟩ := hsub ha0 u.2 hp hin
      have hroot_eq : (⟨0, ha0⟩ : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x}) =
          fig3TreeCRoot := Subtype.ext (prunedRoot_val _ _).symm
      exact ⟨q.copy hroot_eq rfl,
        by rw [Walk.length_copy, hq, hT_orig.isTree.uniquePath_length_eq_dist 0 u.1]⟩
    obtain ⟨q, hq⟩ := hex_w
    have hle1 : fig3TreeCHalfTree.graph.dist fig3TreeCRoot u ≤ fig3HalfTreeA.graph.dist 0 u.1 :=
      (SimpleGraph.dist_le q).trans_eq hq
    obtain ⟨q', hq'⟩ := (hC.isTree.connected fig3TreeCRoot u).exists_walk_length_eq_dist
    have hle2 : fig3HalfTreeA.graph.dist 0 u.1 ≤ fig3TreeCHalfTree.graph.dist fig3TreeCRoot u := by
      let hom : fig3TreeCHalfTree.graph →g fig3HalfTreeA.graph :=
        { toFun := fun z ↦ z.1
          map_rel' := fun {a b} hab ↦ by rw [prunedHalfTree_graph] at hab; exact hab }
      have hroot_val : hom fig3TreeCRoot = 0 := prunedRoot_val _ _
      exact (SimpleGraph.dist_le ((q'.map hom).copy hroot_val rfl)).trans_eq
        (by rw [Walk.length_copy, Walk.length_map, hq'])
    exact le_antisymm hle1 hle2
  have hleaf_eq : ∀ u : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x},
      IsRootedLeaf fig3TreeCHalfTree.graph fig3TreeCRoot u ↔ fig3Dep u.1 = 3 := fun u ↦ by
    rw [hC.isRootedLeaf_iff_dist_eq, hdist_C]
  have hch_eq : ∀ u v : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x},
      v ∈ hC.isTree.childrenFinset fig3TreeCRoot u ↔ v.1 ≠ 0 ∧ u.1 = fig3Par v.1 := fun u v ↦ by
    rw [hC.isTree.mem_childrenFinset_iff, hC.isTree.isChild_iff_adj_and_dist_eq, hdist_C, hdist_C,
      prunedHalfTree_graph]
    change (fig3HalfTreeA.graph.Adj u.1 v.1 ∧ fig3Dep v.1 = fig3Dep u.1 + 1) ↔ _
    rw [← hd_orig u.1, ← hd_orig v.1, ← hT_orig.isTree.isChild_iff_adj_and_dist_eq, hch_orig]
  have h_not_anc : ∀ k : Fin 15, k ≠ 5 → k ≠ 11 → k ≠ 12 →
      ¬ hT_orig.isTree.IsAncestor 0 5 k := fun k h1 h2 h3 hanc ↦ by
    rcases (hanc_iff k).mp hanc with rfl | rfl | rfl <;> contradiction
  have hwt_val : ∀ k : Fin 15, ∀ hk : ¬ hT_orig.isTree.IsAncestor 0 5 k,
      fig3Dep k = 3 → treeDephasingWeight hC (1 / 2) ⟨k, hk⟩ = 1 := fun k hk hdep ↦
    treeDephasingWeight_of_isRootedLeaf hC (1 / 2) ((hleaf_eq ⟨k, hk⟩).mpr hdep)
  have hwt7 : treeDephasingWeight hC (1 / 2) ⟨7, h_not_anc 7 (by decide) (by decide) (by decide)⟩ =
      1 := hwt_val 7 _ (by decide)
  have hwt8 : treeDephasingWeight hC (1 / 2) ⟨8, h_not_anc 8 (by decide) (by decide) (by decide)⟩ =
      1 := hwt_val 8 _ (by decide)
  have hwt9 : treeDephasingWeight hC (1 / 2) ⟨9, h_not_anc 9 (by decide) (by decide) (by decide)⟩ =
      1 := hwt_val 9 _ (by decide)
  have hwt10 :
      treeDephasingWeight hC (1 / 2) ⟨10, h_not_anc 10 (by decide) (by decide) (by decide)⟩ =
        1 := hwt_val 10 _ (by decide)
  have hwt13 :
      treeDephasingWeight hC (1 / 2) ⟨13, h_not_anc 13 (by decide) (by decide) (by decide)⟩ =
        1 := hwt_val 13 _ (by decide)
  have hwt14 :
      treeDephasingWeight hC (1 / 2) ⟨14, h_not_anc 14 (by decide) (by decide) (by decide)⟩ =
        1 := hwt_val 14 _ (by decide)
  have hwt3 :
      treeDephasingWeight hC (1 / 2) ⟨3, h_not_anc 3 (by decide) (by decide) (by decide)⟩ =
        5 / 8 := by
    let u3 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x} :=
      ⟨3, h_not_anc 3 (by decide) (by decide) (by decide)⟩
    have hlt3 : fig3TreeCHalfTree.graph.dist fig3TreeCRoot u3 < 3 := by
      rw [hdist_C]; change fig3Dep 3 < 3; decide
    have hch3 : hC.isTree.childrenFinset fig3TreeCRoot u3 =
        {⟨7, h_not_anc 7 (by decide) (by decide) (by decide)⟩,
         ⟨8, h_not_anc 8 (by decide) (by decide) (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      rcases v with ⟨v, _⟩
      dsimp only [u3]; fin_cases v <;> simp [fig3Par]
    have hne : (⟨7, h_not_anc 7 (by decide) (by decide) (by decide)⟩ :
        {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x}) ≠
        ⟨8, h_not_anc 8 (by decide) (by decide) (by decide)⟩ := by simp
    rw [treeDephasingWeight_of_dist_lt hC (1 / 2) hlt3, hch3, Finset.sum_pair hne,
      Finset.card_pair hne, hwt7, hwt8, hdist_C]
    dsimp [u3, fig3Dep]; norm_num
  have hwt4 :
      treeDephasingWeight hC (1 / 2) ⟨4, h_not_anc 4 (by decide) (by decide) (by decide)⟩ =
        5 / 8 := by
    let u4 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x} :=
      ⟨4, h_not_anc 4 (by decide) (by decide) (by decide)⟩
    have hlt4 : fig3TreeCHalfTree.graph.dist fig3TreeCRoot u4 < 3 := by
      rw [hdist_C]; change fig3Dep 4 < 3; decide
    have hch4 : hC.isTree.childrenFinset fig3TreeCRoot u4 =
        {⟨9, h_not_anc 9 (by decide) (by decide) (by decide)⟩,
         ⟨10, h_not_anc 10 (by decide) (by decide) (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      rcases v with ⟨v, _⟩
      dsimp only [u4]; fin_cases v <;> simp [fig3Par]
    have hne : (⟨9, h_not_anc 9 (by decide) (by decide) (by decide)⟩ :
        {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x}) ≠
        ⟨10, h_not_anc 10 (by decide) (by decide) (by decide)⟩ := by simp
    rw [treeDephasingWeight_of_dist_lt hC (1 / 2) hlt4, hch4, Finset.sum_pair hne,
      Finset.card_pair hne, hwt9, hwt10, hdist_C]
    dsimp [u4, fig3Dep]; norm_num
  have hwt6 :
      treeDephasingWeight hC (1 / 2) ⟨6, h_not_anc 6 (by decide) (by decide) (by decide)⟩ =
        5 / 8 := by
    let u6 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x} :=
      ⟨6, h_not_anc 6 (by decide) (by decide) (by decide)⟩
    have hlt6 : fig3TreeCHalfTree.graph.dist fig3TreeCRoot u6 < 3 := by
      rw [hdist_C]; change fig3Dep 6 < 3; decide
    have hch6 : hC.isTree.childrenFinset fig3TreeCRoot u6 =
        {⟨13, h_not_anc 13 (by decide) (by decide) (by decide)⟩,
         ⟨14, h_not_anc 14 (by decide) (by decide) (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      rcases v with ⟨v, _⟩
      dsimp only [u6]; fin_cases v <;> simp [fig3Par]
    have hne : (⟨13, h_not_anc 13 (by decide) (by decide) (by decide)⟩ :
        {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x}) ≠
        ⟨14, h_not_anc 14 (by decide) (by decide) (by decide)⟩ := by simp
    rw [treeDephasingWeight_of_dist_lt hC (1 / 2) hlt6, hch6, Finset.sum_pair hne,
      Finset.card_pair hne, hwt13, hwt14, hdist_C]
    dsimp [u6, fig3Dep]; norm_num
  have hwt1 :
      treeDephasingWeight hC (1 / 2) ⟨1, h_not_anc 1 (by decide) (by decide) (by decide)⟩ =
        11 / 32 := by
    let u1 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x} :=
      ⟨1, h_not_anc 1 (by decide) (by decide) (by decide)⟩
    have hlt1 : fig3TreeCHalfTree.graph.dist fig3TreeCRoot u1 < 3 := by
      rw [hdist_C]; change fig3Dep 1 < 3; decide
    have hch1 : hC.isTree.childrenFinset fig3TreeCRoot u1 =
        {⟨3, h_not_anc 3 (by decide) (by decide) (by decide)⟩,
         ⟨4, h_not_anc 4 (by decide) (by decide) (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
      rcases v with ⟨v, _⟩
      dsimp only [u1]; fin_cases v <;> simp [fig3Par]
    have hne : (⟨3, h_not_anc 3 (by decide) (by decide) (by decide)⟩ :
        {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x}) ≠
        ⟨4, h_not_anc 4 (by decide) (by decide) (by decide)⟩ := by simp
    rw [treeDephasingWeight_of_dist_lt hC (1 / 2) hlt1, hch1, Finset.sum_pair hne,
      Finset.card_pair hne, hwt3, hwt4, hdist_C]
    dsimp [u1, fig3Dep]; norm_num
  have hwt2 :
      treeDephasingWeight hC (1 / 2) ⟨2, h_not_anc 2 (by decide) (by decide) (by decide)⟩ =
        5 / 8 := by
    let u2 : {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x} :=
      ⟨2, h_not_anc 2 (by decide) (by decide) (by decide)⟩
    have hlt2 : fig3TreeCHalfTree.graph.dist fig3TreeCRoot u2 < 3 := by
      rw [hdist_C]; change fig3Dep 2 < 3; decide
    have hch2 : hC.isTree.childrenFinset fig3TreeCRoot u2 =
        {⟨6, h_not_anc 6 (by decide) (by decide) (by decide)⟩} := by
      ext v
      rw [hch_eq, Finset.mem_singleton, Subtype.ext_iff]
      have hv := v.2; rw [hanc_iff] at hv; rcases v with ⟨v, _⟩
      dsimp only [u2]; fin_cases v <;> simp [fig3Par] at hv ⊢
    rw [treeDephasingWeight_of_dist_lt hC (1 / 2) hlt2, hch2, Finset.sum_singleton,
      Finset.card_singleton, hwt6, hdist_C]
    dsimp [u2, fig3Dep]; norm_num
  have hlt0 : fig3TreeCHalfTree.graph.dist fig3TreeCRoot fig3TreeCRoot < 3 := by
    rw [hdist_C, prunedRoot_val]; decide
  have hch0 : hC.isTree.childrenFinset fig3TreeCRoot fig3TreeCRoot =
      {⟨1, h_not_anc 1 (by decide) (by decide) (by decide)⟩,
       ⟨2, h_not_anc 2 (by decide) (by decide) (by decide)⟩} := by
    ext v
    rw [hch_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
    rcases v with ⟨v, _⟩
    rw [prunedRoot_val]; fin_cases v <;> simp [fig3Par]
  have hne0 : (⟨1, h_not_anc 1 (by decide) (by decide) (by decide)⟩ :
      {x : Fin 15 // ¬ hT_orig.isTree.IsAncestor 0 5 x}) ≠
      ⟨2, h_not_anc 2 (by decide) (by decide) (by decide)⟩ := by simp
  rw [treeDephasingWeight_of_dist_lt hC (1 / 2) hlt0, hch0, Finset.sum_pair hne0,
    Finset.card_pair hne0, hwt1, hwt2, hdist_C, prunedRoot_val]
  dsimp only [fig3Dep]; norm_num

end ConcreteEvaluations

end Papers.arxiv_2609_39890
