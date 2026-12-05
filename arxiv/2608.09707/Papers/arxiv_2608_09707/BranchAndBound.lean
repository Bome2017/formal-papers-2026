module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Liu, Jan Kronqvist, Fabricio Oliveira,
   "Input convex neural networks as surrogates in mathematical optimisation", arXiv:2608.09707,
   https://arxiv.org/abs/2608.09707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09707.ConcaveEnvelope
public import Papers.arxiv_2608_09707.MipRelaxation

/-!
# Envelope-Based Branch-and-Bound for ICNN Surrogate Optimization (`arxiv-2608.09707`)

Box bisection, domain partitioning, vertex inheritance, max-width contraction under widest-interval
bisection, uniform convergence of the box concave envelope, node relaxation soundness and pruning
rules, root-node termination under epigraph validity, finite termination under normalized and
positive-bounded relative gaps (including multi-surrogate stacking), a zero-output non-termination
counterexample for the unguarded relative-gap test, and concrete `BBNode` instantiations for
Yu Liu, Jan Kronqvist, and Fabricio Oliveira,
*"Input convex neural networks as surrogates in mathematical optimisation"*.

## Main declarations

- **Box bisection, partitioning, and vertex inheritance**:
  `Optimization.nonempty_leftChildBox_of_le`, `Optimization.nonempty_rightChildBox_of_le`,
  `Optimization.leftChildBox_subset_boxSet`, `Optimization.rightChildBox_subset_boxSet`,
  `Optimization.boxSet_eq_leftChildBox_union_rightChildBox`,
  `Optimization.leftChildBox_inter_rightChildBox`,
  `Optimization.boxVertex_leftChildBox_false`, `Optimization.boxVertex_rightChildBox_true`,
  `Optimization.boxVertex_leftChildBox_true`, `Optimization.boxVertex_rightChildBox_false`,
  `Optimization.bbChildLeft`, `Optimization.bbChildRight`.
- **Max-width bisection contraction**: `Optimization.IsBisectChild`,
  `Optimization.IsBisectBoxAt`, `Optimization.isBisectChild_bbChildLeft`,
  `Optimization.isBisectChild_bbChildRight`, `Optimization.isBisectBoxAt_le`,
  `Optimization.isBisectBoxAt_subset`, `Optimization.isBisectBoxAt_cover`,
  `Optimization.boxMaxWidth_leftChildBox_le`, `Optimization.boxMaxWidth_rightChildBox_le`,
  `Optimization.isBisectBoxAt_width_halving`, `Optimization.isBisectBoxAt_width_decay`.
- **Uniform convergence of the concave envelope**:
  `Optimization.Ficnn.uniformContinuousOn_evalScalar_relu`,
  `Optimization.concaveEnvLp_sub_le_of_osc`,
  `Optimization.tendsto_uniform_concaveEnvLp_evalScalar`.
- **Node relaxation soundness, pruning, and termination**:
  `Optimization.origFeasible_inter_box_subset_bbNodeRelax`,
  `Optimization.bbNodeRelaxFeasible_succ_subset_zero`,
  `Optimization.bbNodeRelaxFeasible_succ_mono`, `Optimization.prune_infeasible_sound`,
  `Optimization.prune_bound_sound`, `Optimization.prune_exact_feasible`,
  `Optimization.bb_partition_global_min`, `Optimization.root_termination_of_isEpigraphValid`,
  `Optimization.bb_finite_termination_bbGapNorm`,
  `Optimization.bb_finite_termination_bbGapRel_of_pos`,
  `Optimization.bb_multiSurrogate_finite_termination_bbGapNorm`.
- **Zero-output relative-gap witness and concrete nodes**:
  `Optimization.exists_bb_relGap_nontermination_at_zero_fin2`,
  `Optimization.concreteBBNode2_branch_eval`, `Optimization.concreteBBNode11_branch_eval`.

## Source correspondence

Anchored to `main.tex` (Section 4.3):

- Algorithm 1 (root epigraph termination): `root_termination_of_isEpigraphValid`.
- Algorithm 1 (pruning rules and global optimality): `origFeasible_inter_box_subset_bbNodeRelax`,
  `bbNodeRelaxFeasible_succ_subset_zero`, `bbNodeRelaxFeasible_succ_mono`,
  `prune_infeasible_sound`, `prune_bound_sound`, `prune_exact_feasible`,
  `bb_partition_global_min`.
- Algorithm 1 (branching, bisection, vertex inheritance): `nonempty_leftChildBox_of_le`,
  `nonempty_rightChildBox_of_le`, `leftChildBox_subset_boxSet`, `rightChildBox_subset_boxSet`,
  `boxSet_eq_leftChildBox_union_rightChildBox`, `leftChildBox_inter_rightChildBox`,
  `boxVertex_leftChildBox_false`, `boxVertex_rightChildBox_true`,
  `boxVertex_leftChildBox_true`, `boxVertex_rightChildBox_false`, `bbChildLeft`,
  `bbChildRight`, `IsBisectChild`, `IsBisectBoxAt`, `isBisectChild_bbChildLeft`,
  `isBisectChild_bbChildRight`, `isBisectBoxAt_le`, `isBisectBoxAt_subset`,
  `isBisectBoxAt_cover`, `boxMaxWidth_leftChildBox_le`, `boxMaxWidth_rightChildBox_le`,
  `isBisectBoxAt_width_halving`, `isBisectBoxAt_width_decay`.
- Section 4.3 (multi-surrogate stacking and finite termination):
  `Ficnn.uniformContinuousOn_evalScalar_relu`, `concaveEnvLp_sub_le_of_osc`,
  `tendsto_uniform_concaveEnvLp_evalScalar`, `bb_finite_termination_bbGapNorm`,
  `bb_finite_termination_bbGapRel_of_pos`, `bb_multiSurrogate_finite_termination_bbGapNorm`.

## Formalization Notes

- In Section 4.3, the stopping criterion uses the unguarded relative gap
  `|z_K^* - \hat{f}(x^*)| / |\hat{f}(x^*)| \le \tau`. When the true surrogate output vanishes
  (`\hat{f}(x^*) = 0`) while `z_K^* > \hat{f}(x^*)`, this ratio is undefined (captured by
  `exists_bb_relGap_nontermination_at_zero_fin2`, where the strict relaxation minimizer along a
  bisection branch has `\hat{f}(x^*) = 0 < z_K^*` at every finite depth). Finite termination is
  recovered either via the normalized gap `bbGapNorm` (`bb_finite_termination_bbGapNorm`,
  `bb_multiSurrogate_finite_termination_bbGapNorm`) or under a uniform positive lower bound on
  `|\hat{f}(x)|` (`bb_finite_termination_bbGapRel_of_pos`).
-/

@[expose] public section

namespace Optimization

/-! ### 1. Box Bisection, Partitioning, and Vertex Inheritance -/

section BoxBisection

variable {n : ℕ}

private lemma leftChildBox_le {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) (j i : Fin n) :
    (leftChildBox l u j).1 i ≤ (leftChildBox l u j).2 i := by
  rw [leftChildBox_def]; dsimp only
  split_ifs with hij
  · subst hij; linarith [hlu i]
  · exact hlu i

private lemma rightChildBox_le {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) (j i : Fin n) :
    (rightChildBox l u j).1 i ≤ (rightChildBox l u j).2 i := by
  rw [rightChildBox_def]; dsimp only
  split_ifs with hij
  · subst hij; linarith [hlu i]
  · exact hlu i

/-- The left child box of a nonempty box `[l, u]` is nonempty. -/
theorem nonempty_leftChildBox_of_le {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) (j : Fin n) :
    (boxSet (leftChildBox l u j).1 (leftChildBox l u j).2).Nonempty :=
  nonempty_boxSet_iff.mpr (leftChildBox_le hlu j)

/-- The right child box of a nonempty box `[l, u]` is nonempty. -/
theorem nonempty_rightChildBox_of_le {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) (j : Fin n) :
    (boxSet (rightChildBox l u j).1 (rightChildBox l u j).2).Nonempty :=
  nonempty_boxSet_iff.mpr (rightChildBox_le hlu j)

/-- The left child box is contained in the parent box `boxSet l u`. -/
theorem leftChildBox_subset_boxSet (l u : Fin n → ℝ) (j : Fin n) :
    boxSet (leftChildBox l u j).1 (leftChildBox l u j).2 ⊆ boxSet l u := by
  intro x hx
  rw [mem_boxSet_iff] at hx ⊢
  intro i
  have hxi := hx i
  rw [leftChildBox_def] at hxi; dsimp only at hxi
  split_ifs at hxi with hij
  · subst hij; exact ⟨hxi.1, by linarith⟩
  · exact hxi

/-- The right child box is contained in the parent box `boxSet l u`. -/
theorem rightChildBox_subset_boxSet (l u : Fin n → ℝ) (j : Fin n) :
    boxSet (rightChildBox l u j).1 (rightChildBox l u j).2 ⊆ boxSet l u := by
  intro x hx
  rw [mem_boxSet_iff] at hx ⊢
  intro i
  have hxi := hx i
  rw [rightChildBox_def] at hxi; dsimp only at hxi
  split_ifs at hxi with hij
  · subst hij; exact ⟨by linarith, hxi.2⟩
  · exact hxi

/-- The parent box `boxSet l u` equals the union of its left and right child boxes. -/
theorem boxSet_eq_leftChildBox_union_rightChildBox (l u : Fin n → ℝ) (j : Fin n) :
    boxSet l u =
      boxSet (leftChildBox l u j).1 (leftChildBox l u j).2 ∪
        boxSet (rightChildBox l u j).1 (rightChildBox l u j).2 := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.union_subset (leftChildBox_subset_boxSet l u j) (rightChildBox_subset_boxSet l u j))
  rw [mem_boxSet_iff] at hx
  rcases le_total (x j) ((l j + u j) / 2) with hleft | hright
  · refine Or.inl (mem_boxSet_iff.mpr fun i ↦ ?_)
    rw [leftChildBox_def]; dsimp only
    split_ifs with hij
    · subst hij; exact ⟨(hx i).1, hleft⟩
    · exact hx i
  · refine Or.inr (mem_boxSet_iff.mpr fun i ↦ ?_)
    rw [rightChildBox_def]; dsimp only
    split_ifs with hij
    · subst hij; exact ⟨hright, (hx i).2⟩
    · exact hx i

/-- The intersection of the left and right child boxes is the bisecting hyperplane face
`{x ∈ boxSet l u | x j = (l j + u j) / 2}`. -/
theorem leftChildBox_inter_rightChildBox (l u : Fin n → ℝ) (j : Fin n) :
    boxSet (leftChildBox l u j).1 (leftChildBox l u j).2 ∩
        boxSet (rightChildBox l u j).1 (rightChildBox l u j).2 =
      {x | x ∈ boxSet l u ∧ x j = (l j + u j) / 2} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨leftChildBox_subset_boxSet l u j hl, ?_⟩
    have hlj := (mem_boxSet_iff.mp hl) j
    have hrj := (mem_boxSet_iff.mp hr) j
    rw [leftChildBox_def] at hlj; rw [rightChildBox_def] at hrj
    dsimp only at hlj hrj; simp only [↓reduceIte] at hlj hrj
    exact le_antisymm hlj.2 hrj.1
  · rintro ⟨hx, hxj⟩
    have hx' := mem_boxSet_iff.mp hx
    refine ⟨mem_boxSet_iff.mpr fun i ↦ ?_, mem_boxSet_iff.mpr fun i ↦ ?_⟩
    · rw [leftChildBox_def]; dsimp only
      split_ifs with hij
      · subst hij; exact ⟨(hx' i).1, hxj.le⟩
      · exact hx' i
    · rw [rightChildBox_def]; dsimp only
      split_ifs with hij
      · subst hij; exact ⟨hxj.ge, (hx' i).2⟩
      · exact hx' i

/-- Left child vertices with `b j = false` are inherited unchanged from the parent box. -/
theorem boxVertex_leftChildBox_false {l u : Fin n → ℝ} {j : Fin n} {b : Fin n → Bool}
    (hb : b j = false) :
    boxVertex (leftChildBox l u j).1 (leftChildBox l u j).2 b = boxVertex l u b := by
  funext i; rw [boxVertex_apply, boxVertex_apply, leftChildBox_def]; dsimp only
  by_cases hij : i = j <;> simp [hij, hb]

/-- Right child vertices with `b j = true` are inherited unchanged from the parent box. -/
theorem boxVertex_rightChildBox_true {l u : Fin n → ℝ} {j : Fin n} {b : Fin n → Bool}
    (hb : b j = true) :
    boxVertex (rightChildBox l u j).1 (rightChildBox l u j).2 b = boxVertex l u b := by
  funext i; rw [boxVertex_apply, boxVertex_apply, rightChildBox_def]; dsimp only
  by_cases hij : i = j <;> simp [hij, hb]

/-- Left child vertices with `b j = true` lie on the bisecting face `(l j + u j) / 2`. -/
theorem boxVertex_leftChildBox_true {l u : Fin n → ℝ} {j : Fin n} {b : Fin n → Bool}
    (hb : b j = true) :
    boxVertex (leftChildBox l u j).1 (leftChildBox l u j).2 b =
      fun i ↦ if i = j then (l j + u j) / 2 else boxVertex l u b i := by
  funext i; rw [boxVertex_apply, boxVertex_apply, leftChildBox_def]; dsimp only
  by_cases hij : i = j <;> simp [hij, hb]

/-- Right child vertices with `b j = false` lie on the bisecting face `(l j + u j) / 2`. -/
theorem boxVertex_rightChildBox_false {l u : Fin n → ℝ} {j : Fin n} {b : Fin n → Bool}
    (hb : b j = false) :
    boxVertex (rightChildBox l u j).1 (rightChildBox l u j).2 b =
      fun i ↦ if i = j then (l j + u j) / 2 else boxVertex l u b i := by
  funext i; rw [boxVertex_apply, boxVertex_apply, rightChildBox_def]; dsimp only
  by_cases hij : i = j <;> simp [hij, hb]

/-- Left child `BBNode` obtained by bisecting `node` along `selectBranchVar node.lower node.upper
xStar`. -/
noncomputable def bbChildLeft [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) : BBNode n :=
  let b := leftChildBox node.lower node.upper (selectBranchVar node.lower node.upper xStar)
  ⟨node.depth + 1, b.1, b.2⟩

/-- Right child `BBNode` obtained by bisecting `node` along `selectBranchVar node.lower node.upper
xStar`. -/
noncomputable def bbChildRight [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) : BBNode n :=
  let b := rightChildBox node.lower node.upper (selectBranchVar node.lower node.upper xStar)
  ⟨node.depth + 1, b.1, b.2⟩

theorem bbChildLeft_def [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) :
    bbChildLeft node xStar =
      ⟨node.depth + 1,
        (leftChildBox node.lower node.upper (selectBranchVar node.lower node.upper xStar)).1,
        (leftChildBox node.lower node.upper (selectBranchVar node.lower node.upper xStar)).2⟩ :=
  rfl

theorem bbChildRight_def [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) :
    bbChildRight node xStar =
      ⟨node.depth + 1,
        (rightChildBox node.lower node.upper (selectBranchVar node.lower node.upper xStar)).1,
        (rightChildBox node.lower node.upper (selectBranchVar node.lower node.upper xStar)).2⟩ :=
  rfl

@[simp] theorem bbChildLeft_depth [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) :
    (bbChildLeft node xStar).depth = node.depth + 1 := rfl

@[simp] theorem bbChildLeft_lower [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) :
    (bbChildLeft node xStar).lower = node.lower := by rw [bbChildLeft_def, leftChildBox_def]

@[simp] theorem bbChildLeft_upper [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) :
    (bbChildLeft node xStar).upper =
      (leftChildBox node.lower node.upper (selectBranchVar node.lower node.upper xStar)).2 := rfl

@[simp] theorem bbChildRight_depth [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) :
    (bbChildRight node xStar).depth = node.depth + 1 := rfl

@[simp] theorem bbChildRight_lower [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) :
    (bbChildRight node xStar).lower =
      (rightChildBox node.lower node.upper (selectBranchVar node.lower node.upper xStar)).1 := rfl

@[simp] theorem bbChildRight_upper [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) :
    (bbChildRight node xStar).upper = node.upper := by rw [bbChildRight_def, rightChildBox_def]

end BoxBisection

/-! ### 2. Max-Width Bisection Contraction -/

section BisectionContraction

variable {n : ℕ}

/-- One-step widest-coordinate bisection relation: `(l', u')` is the left or right midpoint child
of `(l, u)` along a coordinate `j` of maximum interval width. -/
def IsBisectChild (l u l' u' : Fin n → ℝ) : Prop :=
  ∃ j, (∀ i, u i - l i ≤ u j - l j) ∧
    ((l', u') = leftChildBox l u j ∨ (l', u') = rightChildBox l u j)

theorem isBisectChild_def (l u l' u' : Fin n → ℝ) :
    IsBisectChild l u l' u' =
      (∃ j, (∀ i, u i - l i ≤ u j - l j) ∧
        ((l', u') = leftChildBox l u j ∨ (l', u') = rightChildBox l u j)) := rfl

@[simp, grind =]
theorem isBisectChild_iff (l u l' u' : Fin n → ℝ) :
    IsBisectChild l u l' u' ↔
      ∃ j, (∀ i, u i - l i ≤ u j - l j) ∧
        ((l', u') = leftChildBox l u j ∨ (l', u') = rightChildBox l u j) := Iff.rfl

/-- Box `(l, u)` reachable from root box `(l₀, u₀)` in `d` widest-coordinate bisection steps. -/
inductive IsBisectBoxAt (l₀ u₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → Prop
  | zero : IsBisectBoxAt l₀ u₀ 0 l₀ u₀
  | succ {d : ℕ} {l u l' u' : Fin n → ℝ} :
      IsBisectBoxAt l₀ u₀ d l u → IsBisectChild l u l' u' → IsBisectBoxAt l₀ u₀ (d + 1) l' u'

@[simp]
theorem isBisectBoxAt_zero_iff (l₀ u₀ l u : Fin n → ℝ) :
    IsBisectBoxAt l₀ u₀ 0 l u ↔ l = l₀ ∧ u = u₀ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨hl, hu⟩ ↦ hl ▸ hu ▸ IsBisectBoxAt.zero⟩

theorem isBisectBoxAt_succ_iff (l₀ u₀ l' u' : Fin n → ℝ) (d : ℕ) :
    IsBisectBoxAt l₀ u₀ (d + 1) l' u' ↔
      ∃ l u, IsBisectBoxAt l₀ u₀ d l u ∧ IsBisectChild l u l' u' :=
  ⟨fun h ↦ by cases h with | succ h₁ h₂ => exact ⟨_, _, h₁, h₂⟩,
   fun ⟨_, _, h₁, h₂⟩ ↦ IsBisectBoxAt.succ h₁ h₂⟩

/-- `bbChildLeft` satisfies `IsBisectChild`. -/
theorem isBisectChild_bbChildLeft [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) :
    IsBisectChild node.lower node.upper
      (bbChildLeft node xStar).lower (bbChildLeft node xStar).upper := by
  rw [isBisectChild_iff]
  refine ⟨selectBranchVar node.lower node.upper xStar,
    selectBranchVar_le node.lower node.upper xStar, Or.inl ?_⟩
  rw [bbChildLeft_lower, bbChildLeft_upper, leftChildBox_def]

/-- `bbChildRight` satisfies `IsBisectChild`. -/
theorem isBisectChild_bbChildRight [NeZero n] (node : BBNode n) (xStar : Fin n → ℝ) :
    IsBisectChild node.lower node.upper
      (bbChildRight node xStar).lower (bbChildRight node xStar).upper := by
  rw [isBisectChild_iff]
  refine ⟨selectBranchVar node.lower node.upper xStar,
    selectBranchVar_le node.lower node.upper xStar, Or.inr ?_⟩
  rw [bbChildRight_lower, bbChildRight_upper, rightChildBox_def]

/-- `bbChildLeft` preserves `IsBisectBoxAt` at depth `node.depth + 1`. -/
theorem isBisectBoxAt_bbChildLeft [NeZero n] {l₀ u₀ : Fin n → ℝ} (node : BBNode n)
    (xStar : Fin n → ℝ) (h : IsBisectBoxAt l₀ u₀ node.depth node.lower node.upper) :
    IsBisectBoxAt l₀ u₀ (bbChildLeft node xStar).depth
      (bbChildLeft node xStar).lower (bbChildLeft node xStar).upper :=
  bbChildLeft_depth node xStar ▸ IsBisectBoxAt.succ h (isBisectChild_bbChildLeft node xStar)

/-- `bbChildRight` preserves `IsBisectBoxAt` at depth `node.depth + 1`. -/
theorem isBisectBoxAt_bbChildRight [NeZero n] {l₀ u₀ : Fin n → ℝ} (node : BBNode n)
    (xStar : Fin n → ℝ) (h : IsBisectBoxAt l₀ u₀ node.depth node.lower node.upper) :
    IsBisectBoxAt l₀ u₀ (bbChildRight node xStar).depth
      (bbChildRight node xStar).lower (bbChildRight node xStar).upper :=
  bbChildRight_depth node xStar ▸ IsBisectBoxAt.succ h (isBisectChild_bbChildRight node xStar)

private lemma isBisectChild_le {l u l' u' : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i)
    (h : IsBisectChild l u l' u') : ∀ i, l' i ≤ u' i := by
  rw [isBisectChild_iff] at h
  rcases h with ⟨j, _, heq | heq⟩ <;> obtain ⟨hl', hu'⟩ := Prod.ext_iff.mp heq <;>
    dsimp only at hl' hu' <;> rw [hl', hu']
  · exact leftChildBox_le hlu j
  · exact rightChildBox_le hlu j

/-- Every bisected box descended from a nonempty root box remains nonempty (`∀ i, l i ≤ u i`). -/
theorem isBisectBoxAt_le {l₀ u₀ : Fin n → ℝ} (hlu : ∀ i, l₀ i ≤ u₀ i) :
    ∀ {d : ℕ} {l u : Fin n → ℝ}, IsBisectBoxAt l₀ u₀ d l u → ∀ i, l i ≤ u i
  | _, _, _, .zero => hlu
  | _, _, _, .succ h₁ h₂ => isBisectChild_le (isBisectBoxAt_le hlu h₁) h₂

private lemma isBisectChild_subset {l u l' u' : Fin n → ℝ} (h : IsBisectChild l u l' u') :
    boxSet l' u' ⊆ boxSet l u := by
  rw [isBisectChild_iff] at h
  rcases h with ⟨j, _, heq | heq⟩ <;> obtain ⟨hl', hu'⟩ := Prod.ext_iff.mp heq <;>
    dsimp only at hl' hu' <;> rw [hl', hu']
  · exact leftChildBox_subset_boxSet l u j
  · exact rightChildBox_subset_boxSet l u j

/-- Every bisected box descended from `(l₀, u₀)` is contained in `boxSet l₀ u₀`. -/
theorem isBisectBoxAt_subset {l₀ u₀ : Fin n → ℝ} :
    ∀ {d : ℕ} {l u : Fin n → ℝ}, IsBisectBoxAt l₀ u₀ d l u → boxSet l u ⊆ boxSet l₀ u₀
  | _, _, _, .zero => Set.Subset.rfl
  | _, _, _, .succ h₁ h₂ => (isBisectChild_subset h₂).trans (isBisectBoxAt_subset h₁)

/-- For any depth `d` and `[NeZero n]`, the boxes satisfying `IsBisectBoxAt l₀ u₀ d l u` cover
`boxSet l₀ u₀`. -/
theorem isBisectBoxAt_cover [NeZero n] {l₀ u₀ x : Fin n → ℝ} (hx : x ∈ boxSet l₀ u₀) (d : ℕ) :
    ∃ l u, IsBisectBoxAt l₀ u₀ d l u ∧ x ∈ boxSet l u := by
  induction d with
  | zero => exact ⟨l₀, u₀, IsBisectBoxAt.zero, hx⟩
  | succ d ih =>
    rcases ih with ⟨l, u, hbox, hx_lu⟩
    let j := selectBranchVar l u x
    have hj_max := selectBranchVar_le l u x
    rw [boxSet_eq_leftChildBox_union_rightChildBox l u j] at hx_lu
    rcases hx_lu with hx_left | hx_right
    · exact ⟨_, _, IsBisectBoxAt.succ hbox ⟨j, hj_max, Or.inl rfl⟩, hx_left⟩
    · exact ⟨_, _, IsBisectBoxAt.succ hbox ⟨j, hj_max, Or.inr rfl⟩, hx_right⟩

/-- Bisecting at any coordinate does not increase `boxMaxWidth` on the left child box. -/
theorem boxMaxWidth_leftChildBox_le (l u : Fin n → ℝ) (j : Fin n) :
    boxMaxWidth (leftChildBox l u j).1 (leftChildBox l u j).2 ≤ boxMaxWidth l u := by
  refine (boxMaxWidth_le_iff (boxMaxWidth_nonneg l u)).mpr fun i ↦ ?_
  rw [leftChildBox_def]; dsimp only
  split_ifs with hij
  · subst hij; linarith [sub_le_boxMaxWidth l u i, boxMaxWidth_nonneg l u]
  · exact sub_le_boxMaxWidth l u i

/-- Bisecting at any coordinate does not increase `boxMaxWidth` on the right child box. -/
theorem boxMaxWidth_rightChildBox_le (l u : Fin n → ℝ) (j : Fin n) :
    boxMaxWidth (rightChildBox l u j).1 (rightChildBox l u j).2 ≤ boxMaxWidth l u := by
  refine (boxMaxWidth_le_iff (boxMaxWidth_nonneg l u)).mpr fun i ↦ ?_
  rw [rightChildBox_def]; dsimp only
  split_ifs with hij
  · subst hij; linarith [sub_le_boxMaxWidth l u i, boxMaxWidth_nonneg l u]
  · exact sub_le_boxMaxWidth l u i

private lemma boxMaxWidth_isBisectChild_le {l u l' u' : Fin n → ℝ}
    (h : IsBisectChild l u l' u') : boxMaxWidth l' u' ≤ boxMaxWidth l u := by
  rw [isBisectChild_iff] at h
  rcases h with ⟨j, _, heq | heq⟩ <;> obtain ⟨hl', hu'⟩ := Prod.ext_iff.mp heq <;>
    dsimp only at hl' hu' <;> rw [hl', hu']
  · exact boxMaxWidth_leftChildBox_le l u j
  · exact boxMaxWidth_rightChildBox_le l u j

private lemma isBisectChild_width_coord_le {l u l' u' : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i)
    (h : IsBisectChild l u l' u') (i : Fin n) : u' i - l' i ≤ u i - l i := by
  rw [isBisectChild_iff] at h
  rcases h with ⟨j, _, heq | heq⟩ <;> obtain ⟨hl', hu'⟩ := Prod.ext_iff.mp heq <;>
    dsimp only at hl' hu' <;> rw [hl', hu']
  · rw [leftChildBox_def]; dsimp only
    split_ifs with hij <;> [subst hij; skip] <;> linarith [hlu i]
  · rw [rightChildBox_def]; dsimp only
    split_ifs with hij <;> [subst hij; skip] <;> linarith [hlu i]

private lemma isBisectBoxAt_width_mono {l₀ u₀ l u : Fin n → ℝ} :
    ∀ {d : ℕ}, IsBisectBoxAt l₀ u₀ d l u → boxMaxWidth l u ≤ boxMaxWidth l₀ u₀
  | _, .zero => le_rfl
  | _, .succ h₁ h₂ => (boxMaxWidth_isBisectChild_le h₂).trans (isBisectBoxAt_width_mono h₁)

private lemma isBisectChild_bisect_width_eq_half {a b a' b' : Fin n → ℝ} {j : Fin n}
    (hchild : (a', b') = leftChildBox a b j ∨ (a', b') = rightChildBox a b j) :
    b' j - a' j = (b j - a j) / 2 := by
  rcases hchild with heq | heq <;> obtain ⟨ha', hb'⟩ := Prod.ext_iff.mp heq <;>
    dsimp only at ha' hb' <;> rw [ha', hb']
  · rw [leftChildBox_def]; dsimp only; simp only [↓reduceIte]; ring
  · rw [rightChildBox_def]; dsimp only; simp only [↓reduceIte]; ring

private lemma isBisectBoxAt_width_halving_aux [NeZero n] {l u : Fin n → ℝ}
    (hlu : ∀ i, l i ≤ u i) :
    ∀ {k : ℕ} {a b : Fin n → ℝ}, IsBisectBoxAt l u k a b →
      boxMaxWidth a b ≤ boxMaxWidth l u / 2 ∨
        (Finset.univ.filter (fun i : Fin n ↦ boxMaxWidth l u / 2 < b i - a i)).card + k ≤ n
  | 0, a, b, h => by
    rw [isBisectBoxAt_zero_iff] at h; rcases h with ⟨rfl, rfl⟩
    exact Or.inr (by rw [add_zero]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  | k + 1, a', b', h => by
    rw [isBisectBoxAt_succ_iff] at h; rcases h with ⟨a, b, hab, hstep⟩
    have hab_le := isBisectBoxAt_le hlu hab
    rcases isBisectBoxAt_width_halving_aux hlu hab with hsmall | hcard
    · exact Or.inl ((boxMaxWidth_isBisectChild_le hstep).trans hsmall)
    · by_cases hbig : boxMaxWidth l u / 2 < boxMaxWidth a b
      · right
        have hstep' := hstep; rw [isBisectChild_iff] at hstep'
        rcases hstep' with ⟨j, hj_max, hchild⟩
        have hj_width : boxMaxWidth a b = b j - a j :=
          le_antisymm ((boxMaxWidth_le_iff (sub_nonneg.mpr (hab_le j))).mpr hj_max)
            (sub_le_boxMaxWidth a b j)
        have hsub :
            Finset.univ.filter (fun i : Fin n ↦ boxMaxWidth l u / 2 < b' i - a' i) ⊆
              (Finset.univ.filter (fun i : Fin n ↦ boxMaxWidth l u / 2 < b i - a i)).erase j := by
          intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_erase, Finset.mem_filter]
          refine ⟨fun hij ↦ ?_, Finset.mem_univ i,
            hi.2.trans_le (isBisectChild_width_coord_le hab_le hstep i)⟩
          subst hij
          linarith [isBisectChild_bisect_width_eq_half hchild, isBisectBoxAt_width_mono hab, hi.2]
        have hj_mem :
            j ∈ Finset.univ.filter (fun i : Fin n ↦ boxMaxWidth l u / 2 < b i - a i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_width ▸ hbig⟩
        have hcard_lt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hj_mem)
        omega
      · exact Or.inl ((boxMaxWidth_isBisectChild_le hstep).trans (not_lt.mp hbig))

/-- Along any `n`-step path of `IsBisectChild` from a nonempty box `(l, u)` (`[NeZero n]`),
`boxMaxWidth` contracts by at least a factor of `1 / 2`. -/
theorem isBisectBoxAt_width_halving [NeZero n] {l u l' u' : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i)
    (h : IsBisectBoxAt l u n l' u') : boxMaxWidth l' u' ≤ boxMaxWidth l u / 2 := by
  rcases isBisectBoxAt_width_halving_aux hlu h with hle | hcard
  · exact hle
  · have hzero :
        (Finset.univ.filter (fun i : Fin n ↦ boxMaxWidth l u / 2 < u' i - l' i)).card = 0 := by
      omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    refine (boxMaxWidth_le_iff (div_nonneg (boxMaxWidth_nonneg l u) zero_le_two)).mpr fun i ↦ ?_
    exact not_lt.mp (hzero (Finset.mem_univ i))

private lemma isBisectBoxAt_add {l₀ u₀ : Fin n → ℝ} :
    ∀ {d₁ d₂ : ℕ} {l'' u'' : Fin n → ℝ}, IsBisectBoxAt l₀ u₀ (d₁ + d₂) l'' u'' →
      ∃ l' u', IsBisectBoxAt l₀ u₀ d₁ l' u' ∧ IsBisectBoxAt l' u' d₂ l'' u''
  | _, 0, l'', u'', h => ⟨l'', u'', h, IsBisectBoxAt.zero⟩
  | _, _ + 1, _, _, h => by
    rw [← add_assoc, isBisectBoxAt_succ_iff] at h; rcases h with ⟨a, b, hab, hstep⟩
    rcases isBisectBoxAt_add hab with ⟨l', u', h₁, h₂⟩
    exact ⟨l', u', h₁, IsBisectBoxAt.succ h₂ hstep⟩

private lemma isBisectBoxAt_width_decay_mul [NeZero n] {l₀ u₀ : Fin n → ℝ}
    (hlu : ∀ i, l₀ i ≤ u₀ i) :
    ∀ (m : ℕ) {l u : Fin n → ℝ}, IsBisectBoxAt l₀ u₀ (m * n) l u →
      boxMaxWidth l u ≤ (1 / 2 : ℝ) ^ m * boxMaxWidth l₀ u₀
  | 0, l, u, h => by
    simp only [zero_mul, isBisectBoxAt_zero_iff] at h; rcases h with ⟨rfl, rfl⟩; simp
  | m + 1, l, u, h => by
    rw [Nat.succ_mul] at h; rcases isBisectBoxAt_add h with ⟨l₂, u₂, hm, hn⟩
    have hhalf := isBisectBoxAt_width_halving (isBisectBoxAt_le hlu hm) hn
    have hprev := isBisectBoxAt_width_decay_mul hlu m hm
    calc
      boxMaxWidth l u ≤ boxMaxWidth l₂ u₂ / 2 := hhalf
      _ ≤ ((1 / 2 : ℝ) ^ m * boxMaxWidth l₀ u₀) / 2 := by linarith
      _ = (1 / 2 : ℝ) ^ (m + 1) * boxMaxWidth l₀ u₀ := by rw [pow_succ']; ring

/-- After at least `m * n` widest-coordinate bisection steps from a nonempty box `[l₀, u₀]`
(`[NeZero n]`), `boxMaxWidth l u ≤ (1 / 2 : ℝ) ^ m * boxMaxWidth l₀ u₀`. -/
theorem isBisectBoxAt_width_decay [NeZero n] {l₀ u₀ : Fin n → ℝ} (hlu : ∀ i, l₀ i ≤ u₀ i)
    {m d : ℕ} (hmd : m * n ≤ d) {l u : Fin n → ℝ} (h : IsBisectBoxAt l₀ u₀ d l u) :
    boxMaxWidth l u ≤ (1 / 2 : ℝ) ^ m * boxMaxWidth l₀ u₀ := by
  rw [(Nat.add_sub_of_le hmd).symm] at h
  rcases isBisectBoxAt_add h with ⟨_, _, hm, hrem⟩
  exact (isBisectBoxAt_width_mono hrem).trans (isBisectBoxAt_width_decay_mul hlu m hm)

end BisectionContraction

/-! ### 3. Uniform Convergence of the Box Concave Envelope -/

section UniformConvergence

/-- Every single-output ReLU `Ficnn` evaluation is uniformly continuous on any coordinate box
`boxSet l₀ u₀`. -/
theorem Ficnn.uniformContinuousOn_evalScalar_relu {k n : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn n 1 width) (l₀ u₀ : Fin n → ℝ) :
    UniformContinuousOn (net.evalScalar Real.relu) (boxSet l₀ u₀) :=
  (isCompact_boxSet l₀ u₀).uniformContinuousOn_of_continuous
    net.continuous_evalScalar_relu.continuousOn

/-- Oscillation bound on the concave envelope LP: if every point `v ∈ boxSet l u` satisfies
`f v - f x ≤ δ`, then `concaveEnvLp l u f x - f x ≤ δ`. -/
theorem concaveEnvLp_sub_le_of_osc {n : ℕ} {l u : Fin n → ℝ} (hlu : ∀ j, l j ≤ u j)
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hx : x ∈ boxSet l u) {δ : ℝ}
    (hosc : ∀ v ∈ boxSet l u, f v - f x ≤ δ) :
    concaveEnvLp l u f x - f x ≤ δ := by
  obtain ⟨αStar, hα_mem, _, hlp⟩ := exists_isGreatest_concaveEnvVal f hx
  obtain ⟨hα0, hα1, _⟩ := mem_concaveEnvAlpha_iff.mp hα_mem
  have hval : concaveEnvVal l u f αStar ≤ f x + δ := by
    rw [concaveEnvVal_def]
    calc
      ∑ b : Fin n → Bool, αStar b * f (boxVertex l u b)
          ≤ ∑ b : Fin n → Bool, αStar b * (f x + δ) := by
            refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hα0 b)
            linarith [hosc (boxVertex l u b) (boxVertex_mem_boxSet hlu b)]
      _ = (∑ b : Fin n → Bool, αStar b) * (f x + δ) := (Finset.sum_mul ..).symm
      _ = f x + δ := by rw [hα1, one_mul]
  linarith

/-- Uniform convergence of the box concave envelope and projected envelope relaxation to
`net.evalScalar Real.relu` as the sub-box `boxMaxWidth` tends to zero. -/
theorem tendsto_uniform_concaveEnvLp_evalScalar {k n : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn n 1 width) (hW : net.IsNonnegWeights) (l₀ u₀ : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (l u : Fin n → ℝ),
      boxSet l u ⊆ boxSet l₀ u₀ → (∀ j, l j ≤ u j) → boxMaxWidth l u < δ →
      (∀ x ∈ boxSet l u,
        0 ≤ concaveEnvLp l u (net.evalScalar Real.relu) x - net.evalScalar Real.relu x ∧
        concaveEnvLp l u (net.evalScalar Real.relu) x - net.evalScalar Real.relu x < ε) ∧
      (∀ p ∈ projectedEnvelopeSet net l u,
        0 ≤ p.2 - net.evalScalar Real.relu p.1 ∧
        p.2 - net.evalScalar Real.relu p.1 < ε) := by
  obtain ⟨δ, hδ_pos, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (net.uniformContinuousOn_evalScalar_relu l₀ u₀)
      (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun l u hsub hlu hw ↦ ?_⟩
  have hpoint : ∀ x ∈ boxSet l u,
      0 ≤ concaveEnvLp l u (net.evalScalar Real.relu) x - net.evalScalar Real.relu x ∧
      concaveEnvLp l u (net.evalScalar Real.relu) x - net.evalScalar Real.relu x < ε := by
    intro x hx
    have hconv : ConvexOn ℝ (boxSet l u) (net.evalScalar Real.relu) :=
      (net.convexOn_evalScalar_relu hW).subset (Set.subset_univ _) (convex_boxSet l u)
    have hlow : net.evalScalar Real.relu x ≤ concaveEnvLp l u (net.evalScalar Real.relu) x :=
      le_concaveEnvLp_of_convexOn hconv hx
    have hosc : ∀ v ∈ boxSet l u,
        net.evalScalar Real.relu v - net.evalScalar Real.relu x ≤ ε / 2 := by
      intro v hv
      have hdist : dist x v < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro j
        rw [Real.dist_eq]
        exact (abs_sub_le_boxMaxWidth_of_mem hx hv j).trans_lt hw
      have hval := huc x (hsub hx) v (hsub hv) hdist
      rw [Real.dist_eq, abs_sub_comm] at hval
      exact (le_abs_self _).trans hval.le
    have hup := concaveEnvLp_sub_le_of_osc hlu hx hosc
    exact ⟨sub_nonneg.mpr hlow, by linarith⟩
  refine ⟨hpoint, fun p hp ↦ ?_⟩
  rw [projectedEnvelopeSet_eq_sandwichGraphRegion hW l u, mem_sandwichGraphRegion_iff] at hp
  rcases hp with ⟨hx, hlow, hup⟩
  obtain ⟨_, hlt⟩ := hpoint p.1 hx
  exact ⟨sub_nonneg.mpr hlow, by linarith⟩

end UniformConvergence

/-! ### 4. Node Relaxation Soundness, Pruning Rules, and Termination -/

section NodeRelaxationAndTermination

private lemma bbNodeRelaxFeasible_of_depth_eq_zero {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {net : Ficnn n 1 width} {node : BBNode n}
    (hd : node.depth = 0) :
    bbNodeRelaxFeasible g net node =
      {p | ∃ h, (p.1, h, p.2) ∈ epigraphEmbFeasible g node.lower node.upper net} := by
  rcases node with ⟨d, l, u⟩; dsimp only at hd; subst hd
  exact bbNodeRelaxFeasible_zero g net l u

private lemma bbNodeRelaxFeasible_of_depth_ne_zero {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {net : Ficnn n 1 width} {node : BBNode n}
    (hd : node.depth ≠ 0) :
    bbNodeRelaxFeasible g net node =
      {p | (∀ j, g p.1 p.2 j ≤ 0) ∧ p ∈ projectedEnvelopeSet net node.lower node.upper} := by
  rcases node with ⟨d, l, u⟩; dsimp only at hd
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  exact bbNodeRelaxFeasible_succ g net d' l u

private lemma mem_boxSet_of_mem_bbNodeRelaxFeasible {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {net : Ficnn n 1 width} {node : BBNode n}
    {p : (Fin n → ℝ) × ℝ} (hp : p ∈ bbNodeRelaxFeasible g net node) :
    p.1 ∈ boxSet node.lower node.upper ∧ ∀ j, g p.1 p.2 j ≤ 0 := by
  by_cases hd : node.depth = 0
  · rw [bbNodeRelaxFeasible_of_depth_eq_zero hd] at hp
    rcases hp with ⟨h, hp⟩; rw [mem_epigraphEmbFeasible_iff] at hp; exact ⟨hp.1, hp.2.1⟩
  · rw [bbNodeRelaxFeasible_of_depth_ne_zero hd] at hp
    rcases hp with ⟨hg, hproj⟩; rw [mem_projectedEnvelopeSet_iff] at hproj
    rcases hproj with ⟨h, α, henv⟩; rw [isEnvelopeRelaxFeasible_iff] at henv; exact ⟨henv.1, hg⟩

/-- Soundness of every `BBNode` relaxation: under `net.IsNonnegWeights`, any original feasible
point lying inside `boxSet node.lower node.upper` is feasible for `bbNodeRelaxFeasible g net node`.
-/
theorem origFeasible_inter_box_subset_bbNodeRelax {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} (net : Ficnn n 1 width) (hW : net.IsNonnegWeights)
    {l₀ u₀ : Fin n → ℝ} {node : BBNode n} :
    origFeasible g l₀ u₀ (net.evalScalar Real.relu) ∩
        (boxSet node.lower node.upper ×ˢ Set.univ) ⊆
      bbNodeRelaxFeasible g net node := by
  rintro ⟨x, y⟩ ⟨horig, hbox⟩
  rw [mem_origFeasible_iff] at horig; rw [Set.mem_prod] at hbox; rcases horig with ⟨_, hg, hy⟩
  by_cases hd : node.depth = 0
  · rw [bbNodeRelaxFeasible_of_depth_eq_zero hd]
    refine ⟨net.evalHidden Real.relu x, mem_epigraphEmbFeasible_iff.mpr
      ⟨hbox.1, hg, net.isEpigraphHidden_evalHidden x, ?_⟩⟩
    rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def, hy]
  · rw [bbNodeRelaxFeasible_of_depth_ne_zero hd]
    refine ⟨hg, ?_⟩
    rw [projectedEnvelopeSet_eq_sandwichGraphRegion hW node.lower node.upper,
      mem_sandwichGraphRegion_iff]
    have hconv : ConvexOn ℝ (boxSet node.lower node.upper) (net.evalScalar Real.relu) :=
      (net.convexOn_evalScalar_relu hW).subset (Set.subset_univ _) (convex_boxSet _ _)
    exact ⟨hbox.1, hy ▸ le_rfl, hy ▸ le_concaveEnvLp_of_convexOn hconv hbox.1⟩

/-- Any descendant envelope-relaxation node feasible point lies in the root epigraph relaxation
whenever the node box is contained in `[l₀, u₀]`. -/
theorem bbNodeRelaxFeasible_succ_subset_zero {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (net : Ficnn n 1 width)
    {l₀ u₀ l u : Fin n → ℝ} (d : ℕ) (hsub : boxSet l u ⊆ boxSet l₀ u₀) :
    bbNodeRelaxFeasible g net ⟨d + 1, l, u⟩ ⊆ bbNodeRelaxFeasible g net ⟨0, l₀, u₀⟩ := by
  intro p hp
  rw [bbNodeRelaxFeasible_succ] at hp; rw [bbNodeRelaxFeasible_zero]
  rcases hp with ⟨hg, hproj⟩; rw [mem_projectedEnvelopeSet_iff] at hproj
  rcases hproj with ⟨h, α, henv⟩; rw [isEnvelopeRelaxFeasible_iff] at henv
  exact ⟨h, mem_epigraphEmbFeasible_iff.mpr ⟨hsub henv.1, hg, henv.2.1, henv.2.2.1⟩⟩

/-- Monotonicity of descendant envelope node relaxations under box inclusion when
`net.IsNonnegWeights`. -/
theorem bbNodeRelaxFeasible_succ_mono {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (net : Ficnn n 1 width) (hW : net.IsNonnegWeights)
    {l u l' u' : Fin n → ℝ} (d d' : ℕ) (hsub : boxSet l' u' ⊆ boxSet l u) :
    bbNodeRelaxFeasible g net ⟨d' + 1, l', u'⟩ ⊆ bbNodeRelaxFeasible g net ⟨d + 1, l, u⟩ := by
  intro p hp; rw [bbNodeRelaxFeasible_succ] at hp ⊢
  exact ⟨hp.1, projectedEnvelopeSet_mono hW hsub hp.2⟩

/-- Soundness of pruning by infeasibility: if a node's relaxation feasible set is empty, no original
feasible point lies in that node's box. -/
theorem prune_infeasible_sound {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} (net : Ficnn n 1 width) (hW : net.IsNonnegWeights)
    {l₀ u₀ : Fin n → ℝ} {node : BBNode n}
    (hinfeas : bbNodeRelaxFeasible g net node = ∅) :
    origFeasible g l₀ u₀ (net.evalScalar Real.relu) ∩
        (boxSet node.lower node.upper ×ˢ Set.univ) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro p hp
  have hmem := origFeasible_inter_box_subset_bbNodeRelax (g := g) net hW (l₀ := l₀) (u₀ := u₀) hp
  rw [hinfeas] at hmem; exact hmem

/-- Soundness of pruning by bound: if the node relaxation minimum is at least an incumbent value
`hInc`, then every original feasible point inside the node box has objective at least `hInc`. -/
theorem prune_bound_sound {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    {h : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    (net : Ficnn n 1 width) (hW : net.IsNonnegWeights)
    {l₀ u₀ : Fin n → ℝ} {node : BBNode n} {pStar : (Fin n → ℝ) × ℝ}
    (hmin : IsMinOn (fun q ↦ h q.1 q.2) (bbNodeRelaxFeasible g net node) pStar)
    {hInc : ℝ} (hbound : hInc ≤ h pStar.1 pStar.2) :
    ∀ p ∈ origFeasible g l₀ u₀ (net.evalScalar Real.relu) ∩
        (boxSet node.lower node.upper ×ˢ Set.univ),
      hInc ≤ h p.1 p.2 :=
  fun _ hp ↦ hbound.trans (hmin (origFeasible_inter_box_subset_bbNodeRelax net hW hp))

/-- Soundness of exact optimality pruning: a node relaxation minimizer with zero surrogate error is
feasible for the original problem and minimizes `h` among original feasible points in the node
box. -/
theorem prune_exact_feasible {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    {h : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    (net : Ficnn n 1 width) (hW : net.IsNonnegWeights)
    {l₀ u₀ : Fin n → ℝ} {node : BBNode n}
    (hsub : boxSet node.lower node.upper ⊆ boxSet l₀ u₀)
    {pStar : (Fin n → ℝ) × ℝ} (hp : pStar ∈ bbNodeRelaxFeasible g net node)
    (hexact : pStar.2 = net.evalScalar Real.relu pStar.1)
    (hmin : IsMinOn (fun q ↦ h q.1 q.2) (bbNodeRelaxFeasible g net node) pStar) :
    pStar ∈ origFeasible g l₀ u₀ (net.evalScalar Real.relu) ∧
      IsMinOn (fun q ↦ h q.1 q.2)
        (origFeasible g l₀ u₀ (net.evalScalar Real.relu) ∩
          (boxSet node.lower node.upper ×ˢ Set.univ)) pStar := by
  obtain ⟨hbox, hg⟩ := mem_boxSet_of_mem_bbNodeRelaxFeasible hp
  exact ⟨mem_origFeasible_iff.mpr ⟨hsub hbox, hg, hexact⟩,
    fun _ hq ↦ hmin (origFeasible_inter_box_subset_bbNodeRelax net hW hq)⟩

/-- Global optimality from an exhaustive leaf partition: if `leaves` covers `boxSet l₀ u₀` with
sub-boxes of `boxSet l₀ u₀`, `pInc` is feasible for the original problem, and every leaf is pruned
by infeasibility, bound against `pInc`, or exact optimality bounded below by `pInc`, then `pInc` is
a global minimizer on `origFeasible`. -/
theorem bb_partition_global_min {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    {h : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    (net : Ficnn n 1 width) (hW : net.IsNonnegWeights) {l₀ u₀ : Fin n → ℝ}
    (leaves : Set (BBNode n))
    (hsub : ∀ node ∈ leaves, boxSet node.lower node.upper ⊆ boxSet l₀ u₀)
    (hcover : boxSet l₀ u₀ ⊆ ⋃ node ∈ leaves, boxSet node.lower node.upper)
    {pInc : (Fin n → ℝ) × ℝ}
    (hpInc : pInc ∈ origFeasible g l₀ u₀ (net.evalScalar Real.relu))
    (hprune : ∀ node ∈ leaves,
      bbNodeRelaxFeasible g net node = ∅ ∨
      (∃ pStar ∈ bbNodeRelaxFeasible g net node,
        IsMinOn (fun q ↦ h q.1 q.2) (bbNodeRelaxFeasible g net node) pStar ∧
        h pInc.1 pInc.2 ≤ h pStar.1 pStar.2) ∨
      (∃ pStar ∈ bbNodeRelaxFeasible g net node,
        IsMinOn (fun q ↦ h q.1 q.2) (bbNodeRelaxFeasible g net node) pStar ∧
        pStar.2 = net.evalScalar Real.relu pStar.1 ∧
        h pInc.1 pInc.2 ≤ h pStar.1 pStar.2)) :
    pInc ∈ origFeasible g l₀ u₀ (net.evalScalar Real.relu) ∧
      IsMinOn (fun q ↦ h q.1 q.2) (origFeasible g l₀ u₀ (net.evalScalar Real.relu)) pInc := by
  refine ⟨hpInc, fun q hq ↦ ?_⟩
  obtain ⟨node, hnode, hq_node⟩ := Set.mem_iUnion₂.mp (hcover (mem_origFeasible_iff.mp hq).1)
  have hq_inter : q ∈ origFeasible g l₀ u₀ (net.evalScalar Real.relu) ∩
      (boxSet node.lower node.upper ×ˢ Set.univ) :=
    ⟨hq, Set.mem_prod.mpr ⟨hq_node, Set.mem_univ _⟩⟩
  rcases hprune node hnode with hinfeas | ⟨pStar, _, hmin, hbd⟩ | ⟨pStar, hpStar, hmin, hex, hbd⟩
  · have hemp := prune_infeasible_sound net hW (g := g) (l₀ := l₀) (u₀ := u₀) hinfeas
    rw [hemp] at hq_inter; exact False.elim hq_inter
  · exact prune_bound_sound net hW hmin hbd q hq_inter
  · exact hbd.trans ((prune_exact_feasible net hW (hsub node hnode) hpStar hex hmin).2 hq_inter)

/-- Root-node termination under epigraph validity: if `IsEpigraphValid h g l₀ u₀ net`, any optimal
solution `(xStar, hStar, yStar)` of the root epigraph embedding projects to a root relaxation
solution with zero surrogate error (`|yStar - net.evalScalar Real.relu xStar| = 0`,
`bbGapNorm = 0 ≤ τ`, and `bbGapRel = 0 ≤ (τ : WithTop ℝ)` when
`net.evalScalar Real.relu xStar ≠ 0`) and minimizes `h` on `origFeasible`. -/
theorem root_termination_of_isEpigraphValid {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    {h : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l₀ u₀ : Fin n → ℝ} {net : Ficnn n 1 width}
    (hvalid : IsEpigraphValid h g l₀ u₀ net)
    {xStar : Fin n → ℝ} {hStar : Ficnn.HiddenState width} {yStar : ℝ}
    (hfeas : (xStar, hStar, yStar) ∈ epigraphEmbFeasible g l₀ u₀ net)
    (hmin : IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
      (epigraphEmbFeasible g l₀ u₀ net) (xStar, hStar, yStar))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (xStar, yStar) ∈ bbNodeRelaxFeasible g net ⟨0, l₀, u₀⟩ ∧
    yStar = net.evalScalar Real.relu xStar ∧
    |yStar - net.evalScalar Real.relu xStar| = 0 ∧
    bbGapNorm yStar (net.evalScalar Real.relu xStar) = 0 ∧
    bbGapNorm yStar (net.evalScalar Real.relu xStar) ≤ τ ∧
    (net.evalScalar Real.relu xStar ≠ 0 →
      bbGapRel yStar (net.evalScalar Real.relu xStar) = 0 ∧
      bbGapRel yStar (net.evalScalar Real.relu xStar) ≤ (τ : WithTop ℝ)) ∧
    (xStar, yStar) ∈ origFeasible g l₀ u₀ (net.evalScalar Real.relu) ∧
    IsMinOn (fun q ↦ h q.1 q.2)
      (origFeasible g l₀ u₀ (net.evalScalar Real.relu)) (xStar, yStar) := by
  rw [isEpigraphValid_def] at hvalid
  have hy_eq : yStar = net.evalScalar Real.relu xStar :=
    hvalid.2.2.2 (xStar, hStar, yStar) hfeas hmin
  have habs0 : |yStar - net.evalScalar Real.relu xStar| = 0 := by rw [hy_eq, sub_self, abs_zero]
  have hnorm0 : bbGapNorm yStar (net.evalScalar Real.relu xStar) = 0 := by
    rw [bbGapNorm_def, habs0, zero_div]
  have hrel : net.evalScalar Real.relu xStar ≠ 0 →
      bbGapRel yStar (net.evalScalar Real.relu xStar) = 0 ∧
      bbGapRel yStar (net.evalScalar Real.relu xStar) ≤ (τ : WithTop ℝ) := fun hf ↦ by
    refine ⟨?_, ?_⟩
    · rw [hy_eq]; exact bbGapRel_self_of_ne_zero hf
    · rw [bbGapRel_le_coe_iff hf, habs0, zero_div]; exact hτ
  have horig_mem : (xStar, yStar) ∈ origFeasible g l₀ u₀ (net.evalScalar Real.relu) := by
    rw [mem_epigraphEmbFeasible_iff] at hfeas; rw [mem_origFeasible_iff]
    exact ⟨hfeas.1, hfeas.2.1, hy_eq⟩
  refine ⟨?_, hy_eq, habs0, hnorm0, hnorm0.symm ▸ hτ, hrel, horig_mem, fun q hq ↦ ?_⟩
  · rw [bbNodeRelaxFeasible_zero]; exact ⟨hStar, hfeas⟩
  · rw [mem_origFeasible_iff] at hq
    have hq_epi : (q.1, net.evalHidden Real.relu q.1, q.2) ∈ epigraphEmbFeasible g l₀ u₀ net := by
      rw [mem_epigraphEmbFeasible_iff]
      refine ⟨hq.1, hq.2.1, net.isEpigraphHidden_evalHidden q.1, ?_⟩
      rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def, hq.2.2]
    exact @hmin (q.1, net.evalHidden Real.relu q.1, q.2) hq_epi

private lemma exists_bisect_depth_width_lt {n : ℕ} [NeZero n] {l₀ u₀ : Fin n → ℝ}
    (hlu : ∀ j, l₀ j ≤ u₀ j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ l u : Fin n → ℝ,
      IsBisectBoxAt l₀ u₀ (d + 1) l u → boxMaxWidth l u < δ := by
  have htend : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (boxMaxWidth l₀ u₀ + 1))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using hpow.mul_const (boxMaxWidth l₀ u₀ + 1)
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
  refine ⟨m * n, fun d hd l u hbox ↦ ?_⟩
  have hdec := isBisectBoxAt_width_decay hlu (hd.trans (Nat.le_succ d)) hbox
  have hle : (1 / 2 : ℝ) ^ m * boxMaxWidth l₀ u₀ ≤ (1 / 2 : ℝ) ^ m * (boxMaxWidth l₀ u₀ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by norm_num) m)
  exact hdec.trans_lt (hle.trans_lt hm)

/-- Finite termination under the normalized optimality gap `bbGapNorm`: at sufficiently large
bisection depth `D + 1`, every point in every descendant node relaxation satisfies
`bbGapNorm y (net.evalScalar Real.relu x) < τ`. -/
theorem bb_finite_termination_bbGapNorm {k n m : ℕ} [NeZero n] {width : Fin (k + 1) → ℕ}
    (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (net : Ficnn n 1 width) (hW : net.IsNonnegWeights)
    {l₀ u₀ : Fin n → ℝ} (hlu : ∀ j, l₀ j ≤ u₀ j) {τ : ℝ} (hτ : 0 < τ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ l u : Fin n → ℝ, IsBisectBoxAt l₀ u₀ (d + 1) l u →
      ∀ p ∈ bbNodeRelaxFeasible g net ⟨d + 1, l, u⟩,
        bbGapNorm p.2 (net.evalScalar Real.relu p.1) < τ := by
  obtain ⟨δ, hδ_pos, huc⟩ := tendsto_uniform_concaveEnvLp_evalScalar net hW l₀ u₀ hτ
  obtain ⟨D, hD⟩ := exists_bisect_depth_width_lt hlu hδ_pos
  refine ⟨D, fun d hd l u hbox p hp ↦ ?_⟩
  rw [bbNodeRelaxFeasible_succ] at hp
  obtain ⟨hnn, hlt⟩ :=
    (huc l u (isBisectBoxAt_subset hbox) (isBisectBoxAt_le hlu hbox) (hD d hd l u hbox)).2 p hp.2
  rw [bbGapNorm_def, abs_of_nonneg hnn]
  exact (div_le_self hnn (le_max_left 1 _)).trans_lt hlt

/-- Finite termination under the relative gap `bbGapRel` (`< (τ : WithTop ℝ)`) when
`|net.evalScalar Real.relu|` is uniformly bounded away from `0` on `boxSet l₀ u₀`. -/
theorem bb_finite_termination_bbGapRel_of_pos {k n m : ℕ} [NeZero n] {width : Fin (k + 1) → ℕ}
    (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (net : Ficnn n 1 width) (hW : net.IsNonnegWeights)
    {l₀ u₀ : Fin n → ℝ} (hlu : ∀ j, l₀ j ≤ u₀ j)
    (hpos : ∃ c > 0, ∀ x ∈ boxSet l₀ u₀, c ≤ |net.evalScalar Real.relu x|)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ l u : Fin n → ℝ, IsBisectBoxAt l₀ u₀ (d + 1) l u →
      ∀ p ∈ bbNodeRelaxFeasible g net ⟨d + 1, l, u⟩,
        bbGapRel p.2 (net.evalScalar Real.relu p.1) < (τ : WithTop ℝ) := by
  rcases hpos with ⟨c, hc_pos, hc_le⟩
  obtain ⟨δ, hδ_pos, huc⟩ :=
    tendsto_uniform_concaveEnvLp_evalScalar net hW l₀ u₀ (mul_pos hτ hc_pos)
  obtain ⟨D, hD⟩ := exists_bisect_depth_width_lt hlu hδ_pos
  refine ⟨D, fun d hd l u hbox p hp ↦ ?_⟩
  rw [bbNodeRelaxFeasible_succ] at hp
  have hsub := isBisectBoxAt_subset hbox
  obtain ⟨hnn, hlt⟩ :=
    (huc l u hsub (isBisectBoxAt_le hlu hbox) (hD d hd l u hbox)).2 p hp.2
  have hpx : p.1 ∈ boxSet l₀ u₀ := by
    have hproj := hp.2; rw [mem_projectedEnvelopeSet_iff] at hproj
    rcases hproj with ⟨_, _, henv⟩; rw [isEnvelopeRelaxFeasible_iff] at henv; exact hsub henv.1
  have hc_p := hc_le p.1 hpx
  have hf_ne : net.evalScalar Real.relu p.1 ≠ 0 := abs_pos.mp (hc_pos.trans_le hc_p)
  rw [bbGapRel_lt_coe_iff hf_ne, abs_of_nonneg hnn, div_lt_iff₀ (hc_pos.trans_le hc_p)]
  exact hlt.trans_le (mul_le_mul_of_nonneg_left hc_p hτ.le)

/-- Stacked coordinate bounds concatenating `Fin (N + 1)` surrogate boxes via `finSigmaFinEquiv`.
-/
def stackBoxBounds {N : ℕ} {dim : Fin (N + 1) → ℕ}
    (b : (s : Fin (N + 1)) → Fin (dim s) → ℝ) : Fin (∑ s : Fin (N + 1), dim s) → ℝ :=
  fun k ↦ b (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2

/-- Unstacked per-surrogate coordinate bounds recovered from stacked bounds via `finSigmaFinEquiv`.
-/
def unstackBoxBounds {N : ℕ} {dim : Fin (N + 1) → ℕ}
    (B : Fin (∑ s : Fin (N + 1), dim s) → ℝ) (s : Fin (N + 1)) (j : Fin (dim s)) : ℝ :=
  B (finSigmaFinEquiv ⟨s, j⟩)

theorem stackBoxBounds_apply {N : ℕ} {dim : Fin (N + 1) → ℕ}
    (b : (s : Fin (N + 1)) → Fin (dim s) → ℝ) (k : Fin (∑ s : Fin (N + 1), dim s)) :
    stackBoxBounds b k = b (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 := rfl

@[simp]
theorem unstackBoxBounds_stackBoxBounds {N : ℕ} {dim : Fin (N + 1) → ℕ}
    (b : (s : Fin (N + 1)) → Fin (dim s) → ℝ) (s : Fin (N + 1)) (j : Fin (dim s)) :
    unstackBoxBounds (stackBoxBounds b) s j = b s j := by
  dsimp only [unstackBoxBounds, stackBoxBounds]; rw [finSigmaFinEquiv.symm_apply_apply]

/-- Multi-surrogate finite termination under `bbGapNorm`: for `N + 1` disjoint-input surrogates of
positive input dimensions `0 < dim s`, at sufficiently large stacked bisection depth `D + 1`, every
`MultiEnvelopeRelaxFeasible` point simultaneously satisfies `bbGapNorm < τ` for every surrogate. -/
theorem bb_multiSurrogate_finite_termination_bbGapNorm {N : ℕ} {dim depth : Fin (N + 1) → ℕ}
    {widths : (s : Fin (N + 1)) → Fin (depth s + 1) → ℕ}
    (hdim : ∀ s, 0 < dim s)
    (nets : (s : Fin (N + 1)) → Ficnn (dim s) 1 (widths s))
    (hW : ∀ s, (nets s).IsNonnegWeights)
    {l₀ u₀ : (s : Fin (N + 1)) → Fin (dim s) → ℝ} (hlu : ∀ s j, l₀ s j ≤ u₀ s j)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, (∀ (l u : (s : Fin (N + 1)) → Fin (dim s) → ℝ),
      (∀ s, boxSet (l s) (u s) ⊆ boxSet (l₀ s) (u₀ s)) →
      (∀ s j, l s j ≤ u s j) → (∀ s, boxMaxWidth (l s) (u s) < δ) →
      ∀ x h α y, MultiEnvelopeRelaxFeasible nets l u x h α y →
        ∀ s, bbGapNorm (y s) ((nets s).evalScalar Real.relu (x s)) < τ) ∧
    ∃ D : ℕ, ∀ d ≥ D, ∀ L U : Fin (∑ s : Fin (N + 1), dim s) → ℝ,
      IsBisectBoxAt (stackBoxBounds l₀) (stackBoxBounds u₀) (d + 1) L U →
      ∀ x h α y, MultiEnvelopeRelaxFeasible nets (unstackBoxBounds L) (unstackBoxBounds U) x h α y →
        (∀ s, bbGapNorm (y s) ((nets s).evalScalar Real.relu (x s)) < τ) ∧
        Finset.univ.sup' Finset.univ_nonempty
          (fun s ↦ bbGapNorm (y s) ((nets s).evalScalar Real.relu (x s))) < τ := by
  have hδ_each : ∀ s : Fin (N + 1), ∃ δ > 0, ∀ (l u : Fin (dim s) → ℝ),
      boxSet l u ⊆ boxSet (l₀ s) (u₀ s) → (∀ j, l j ≤ u j) → boxMaxWidth l u < δ →
      ∀ p ∈ projectedEnvelopeSet (nets s) l u,
        0 ≤ p.2 - (nets s).evalScalar Real.relu p.1 ∧
        p.2 - (nets s).evalScalar Real.relu p.1 < τ := fun s ↦ by
    obtain ⟨δ, hδ_pos, huc⟩ :=
      tendsto_uniform_concaveEnvLp_evalScalar (nets s) (hW s) (l₀ s) (u₀ s) hτ
    exact ⟨δ, hδ_pos, fun l u hs hl hw ↦ (huc l u hs hl hw).2⟩
  choose δs hδs_pos hδs_prop using hδ_each
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δs
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hδs_pos s
  have hwidth_part : ∀ (l u : (s : Fin (N + 1)) → Fin (dim s) → ℝ),
      (∀ s, boxSet (l s) (u s) ⊆ boxSet (l₀ s) (u₀ s)) →
      (∀ s j, l s j ≤ u s j) → (∀ s, boxMaxWidth (l s) (u s) < δ) →
      ∀ x h α y, MultiEnvelopeRelaxFeasible nets l u x h α y →
        ∀ s, bbGapNorm (y s) ((nets s).evalScalar Real.relu (x s)) < τ := by
    intro l u hsub hle hw x h α y hfeas s
    rw [multiEnvelopeRelaxFeasible_iff] at hfeas
    have hproj : (x s, y s) ∈ projectedEnvelopeSet (nets s) (l s) (u s) :=
      mem_projectedEnvelopeSet_iff.mpr ⟨h s, α s, hfeas s⟩
    have hw_s := (hw s).trans_le (Finset.inf'_le δs (Finset.mem_univ s))
    obtain ⟨hnn, hlt⟩ := hδs_prop s (l s) (u s) (hsub s) (hle s) hw_s (x s, y s) hproj
    rw [bbGapNorm_def, abs_of_nonneg hnn]
    exact (div_le_self hnn (le_max_left 1 _)).trans_lt hlt
  have hne : NeZero (∑ s : Fin (N + 1), dim s) :=
    ⟨Nat.ne_of_gt (Finset.sum_pos (fun s _ ↦ hdim s) Finset.univ_nonempty)⟩
  have hlu_stack : ∀ k, stackBoxBounds l₀ k ≤ stackBoxBounds u₀ k := fun k ↦ by
    rw [stackBoxBounds_apply, stackBoxBounds_apply]; exact hlu _ _
  obtain ⟨D, hD⟩ := @exists_bisect_depth_width_lt _ hne _ _ hlu_stack δ hδ_pos
  refine ⟨δ, hδ_pos, hwidth_part, D, fun d hd L U hbox x h α y hfeas ↦ ?_⟩
  have hw_stack := hD d hd L U hbox
  have hsub_stack := isBisectBoxAt_subset hbox
  have hle_stack := isBisectBoxAt_le hlu_stack hbox
  have hL_mem : L ∈ boxSet (stackBoxBounds l₀) (stackBoxBounds u₀) :=
    hsub_stack (mem_boxSet_iff.mpr fun k ↦ ⟨le_rfl, hle_stack k⟩)
  have hU_mem : U ∈ boxSet (stackBoxBounds l₀) (stackBoxBounds u₀) :=
    hsub_stack (mem_boxSet_iff.mpr fun k ↦ ⟨hle_stack k, le_rfl⟩)
  have hsub_un : ∀ s,
      boxSet (unstackBoxBounds L s) (unstackBoxBounds U s) ⊆ boxSet (l₀ s) (u₀ s) := by
    intro s z hz; rw [mem_boxSet_iff] at hz ⊢; intro j
    have hLj1 : unstackBoxBounds (stackBoxBounds l₀) s j ≤ unstackBoxBounds L s j :=
      ((mem_boxSet_iff.mp hL_mem) (finSigmaFinEquiv ⟨s, j⟩)).1
    have hUj2 : unstackBoxBounds U s j ≤ unstackBoxBounds (stackBoxBounds u₀) s j :=
      ((mem_boxSet_iff.mp hU_mem) (finSigmaFinEquiv ⟨s, j⟩)).2
    rw [unstackBoxBounds_stackBoxBounds] at hLj1 hUj2
    exact ⟨hLj1.trans (hz j).1, (hz j).2.trans hUj2⟩
  have hres := hwidth_part (unstackBoxBounds L) (unstackBoxBounds U) hsub_un
    (fun s j ↦ hle_stack (finSigmaFinEquiv ⟨s, j⟩))
    (fun s ↦ ((boxMaxWidth_le_iff (boxMaxWidth_nonneg L U)).mpr fun j ↦
      sub_le_boxMaxWidth L U (finSigmaFinEquiv ⟨s, j⟩)).trans_lt hw_stack) x h α y hfeas
  exact ⟨hres, (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun s _ ↦ hres s⟩

end NodeRelaxationAndTermination

/-! ### 5. Zero-Output Relative-Gap Witness and Concrete Node Evaluations -/

section CounterexampleAndConcreteNodes

private noncomputable def counterFicnn : Ficnn (k := 0) 2 1 (fun _ ↦ 2) :=
  { firstSkip := Matrix.of fun i j ↦ if i = j then 1 else 0
    firstBias := fun i ↦ if i = 0 then -1 / 3 else 0
    interWeight := fun l ↦ Fin.elim0 l
    interSkip := fun l ↦ Fin.elim0 l
    interBias := fun l ↦ Fin.elim0 l
    outWeight := Matrix.of fun _ _ ↦ 1
    outSkip := 0
    outBias := 0 }

private lemma counterFicnn_isNonnegWeights : counterFicnn.IsNonnegWeights := by
  rw [Ficnn.isNonnegWeights_iff]; refine ⟨fun l ↦ Fin.elim0 l, fun i j ↦ ?_⟩; simp [counterFicnn]

private lemma counterFicnn_evalScalar (x : Fin 2 → ℝ) :
    counterFicnn.evalScalar Real.relu x = Real.relu (x 0 - 1 / 3) + Real.relu (x 1) := by
  rw [Ficnn.evalScalar_def, Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl,
    Ficnn.evalHidden_zero]
  simp only [counterFicnn, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.zero_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, one_mul, zero_mul, add_zero, zero_add]
  ring_nf

private lemma not_mul_three_eq_two_pow (a d : ℕ) : 3 * a ≠ 2 ^ d := by
  have hmod : (2 ^ d) % 3 ≠ 0 := by
    induction d with | zero => norm_num | succ d ih => rw [pow_succ]; omega
  omega

private lemma half_dyadic (a b d : ℕ) :
    ((a : ℝ) / 2 ^ d + (b : ℝ) / 2 ^ d) / 2 = ((a + b : ℕ) : ℝ) / 2 ^ (d + 1) := by
  push_cast; rw [pow_succ]; ring

private lemma lift_dyadic (a d : ℕ) :
    (a : ℝ) / 2 ^ d = ((2 * a : ℕ) : ℝ) / 2 ^ (d + 1) := by
  have hpow : (2 : ℝ) ^ d ≠ 0 := by positivity
  push_cast; rw [pow_succ]; field_simp

private lemma exists_dyadic_bisect_box_one_third :
    ∀ d : ℕ, ∃ (l u : Fin 2 → ℝ) (a b : ℕ),
      IsBisectBoxAt (fun _ ↦ 0) (fun _ ↦ 1) d l u ∧
      l 0 = (a : ℝ) / 2 ^ d ∧ u 0 = (b : ℝ) / 2 ^ d ∧
      l 0 < 1 / 3 ∧ 1 / 3 < u 0 ∧ l 1 = 0 ∧ 0 < u 1
  | 0 => ⟨fun _ ↦ 0, fun _ ↦ 1, 0, 1, IsBisectBoxAt.zero,
      by simp, by simp, by norm_num, by norm_num, rfl, zero_lt_one⟩
  | d + 1 => by
    rcases exists_dyadic_bisect_box_one_third d with
      ⟨l, u, a, b, hbox, hl0, hu0, hl0_lt, hu0_gt, hl1, hu1_pos⟩
    obtain ⟨j, hj_max, _⟩ := exists_widest_branch_coord l u ![1 / 3, 0]
    fin_cases j
    · by_cases hmid : (1 / 3 : ℝ) ≤ (l 0 + u 0) / 2
      · refine ⟨(leftChildBox l u 0).1, (leftChildBox l u 0).2, 2 * a, a + b,
          IsBisectBoxAt.succ hbox ⟨0, hj_max, Or.inl rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [leftChildBox_def]; dsimp only; rw [hl0, lift_dyadic]
        · rw [leftChildBox_def]; dsimp only; simp only [↓reduceIte]; rw [hl0, hu0, half_dyadic]
        · rw [leftChildBox_def]; exact hl0_lt
        · rw [leftChildBox_def]; dsimp only; simp only [↓reduceIte]
          refine lt_of_le_of_ne hmid fun heq ↦ ?_
          have hrat : ((a + b : ℕ) : ℝ) / (2 : ℝ) ^ (d + 1) = 1 / 3 := by
            rw [← half_dyadic, ← hl0, ← hu0, ← heq]
          have hpow : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
          have hcross : (3 : ℝ) * ((a + b : ℕ) : ℝ) = ((2 ^ (d + 1) : ℕ) : ℝ) := by
            field_simp at hrat; push_cast at hrat ⊢; linarith
          exact not_mul_three_eq_two_pow (a + b) (d + 1) (by exact_mod_cast hcross)
        · rw [leftChildBox_def]; exact hl1
        · rw [leftChildBox_def]; dsimp only; simp only [Fin.reduceEq, ↓reduceIte]; exact hu1_pos
      · push Not at hmid
        refine ⟨(rightChildBox l u 0).1, (rightChildBox l u 0).2, a + b, 2 * b,
          IsBisectBoxAt.succ hbox ⟨0, hj_max, Or.inr rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [rightChildBox_def]; dsimp only; simp only [↓reduceIte]; rw [hl0, hu0, half_dyadic]
        · rw [rightChildBox_def]; dsimp only; rw [hu0, lift_dyadic]
        · rw [rightChildBox_def]; dsimp only; simp only [↓reduceIte]; exact hmid
        · rw [rightChildBox_def]; exact hu0_gt
        · rw [rightChildBox_def]; dsimp only; simp only [Fin.reduceEq, ↓reduceIte]; exact hl1
        · rw [rightChildBox_def]; exact hu1_pos
    · refine ⟨(leftChildBox l u 1).1, (leftChildBox l u 1).2, 2 * a, 2 * b,
        IsBisectBoxAt.succ hbox ⟨1, hj_max, Or.inl rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [leftChildBox_def]; dsimp only; rw [hl0, lift_dyadic]
      · rw [leftChildBox_def]; dsimp only; simp only [Fin.reduceEq, ↓reduceIte]
        rw [hu0, lift_dyadic]
      · rw [leftChildBox_def]; exact hl0_lt
      · rw [leftChildBox_def]; dsimp only; simp only [Fin.reduceEq, ↓reduceIte]; exact hu0_gt
      · rw [leftChildBox_def]; exact hl1
      · rw [leftChildBox_def]; dsimp only; simp only [↓reduceIte, hl1, zero_add]; linarith

private lemma counterFicnn_concaveEnvLp_eq {l u : Fin 2 → ℝ} (hl0 : l 0 < 1 / 3)
    (hu0 : 1 / 3 < u 0) (hl1 : l 1 = 0) (hu1 : 0 < u 1)
    {x : Fin 2 → ℝ} (hx : x ∈ boxSet l u) :
    concaveEnvLp l u (counterFicnn.evalScalar Real.relu) x =
      ((u 0 - 1 / 3) / (u 0 - l 0)) * (x 0 - l 0) + x 1 := by
  let s : ℝ := (u 0 - 1 / 3) / (u 0 - l 0)
  let φ : (Fin 2 → ℝ) → ℝ := fun v ↦ s * (v 0 - l 0) + v 1
  have hne0 : u 0 - l 0 ≠ 0 := by linarith
  have hvert : ∀ b : Fin 2 → Bool,
      counterFicnn.evalScalar Real.relu (boxVertex l u b) = φ (boxVertex l u b) := fun b ↦ by
    rw [counterFicnn_evalScalar]; dsimp only [φ, s]; rw [boxVertex_apply, boxVertex_apply]
    cases hb0 : b 0 <;> cases hb1 : b 1
    · simp only [Bool.false_eq_true, ↓reduceIte, hl1]
      rw [Real.relu_of_nonpos (by linarith), Real.relu_of_nonpos le_rfl]; ring
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Real.relu_of_nonpos (by linarith), Real.relu_of_nonneg hu1.le]; ring
    · simp only [↓reduceIte, Bool.false_eq_true, hl1]
      rw [Real.relu_of_nonneg (by linarith), Real.relu_of_nonpos le_rfl]; field_simp
    · simp only [↓reduceIte]
      rw [Real.relu_of_nonneg (by linarith), Real.relu_of_nonneg hu1.le]; field_simp
  obtain ⟨αStar, hα_mem, _, hlp⟩ :=
    exists_isGreatest_concaveEnvVal (counterFicnn.evalScalar Real.relu) hx
  obtain ⟨_, hα1, hαx⟩ := mem_concaveEnvAlpha_iff.mp hα_mem
  have hx0 : ∑ b : Fin 2 → Bool, αStar b * boxVertex l u b 0 = x 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hαx 0
  have hx1 : ∑ b : Fin 2 → Bool, αStar b * boxVertex l u b 1 = x 1 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hαx 1
  rw [hlp, concaveEnvVal_def]
  calc
    ∑ b : Fin 2 → Bool, αStar b * counterFicnn.evalScalar Real.relu (boxVertex l u b)
        = ∑ b : Fin 2 → Bool, αStar b * φ (boxVertex l u b) :=
          Finset.sum_congr rfl fun b _ ↦ by rw [hvert b]
    _ = ∑ b : Fin 2 → Bool,
          (s * (αStar b * boxVertex l u b 0) - s * l 0 * αStar b + αStar b * boxVertex l u b 1) :=
          Finset.sum_congr rfl fun b _ ↦ by dsimp only [φ]; ring
    _ = s * (∑ b : Fin 2 → Bool, αStar b * boxVertex l u b 0) -
          s * l 0 * (∑ b : Fin 2 → Bool, αStar b) +
          ∑ b : Fin 2 → Bool, αStar b * boxVertex l u b 1 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = s * (x 0 - l 0) + x 1 := by rw [hx0, hx1, hα1]; ring

/-- Zero-output non-termination counterexample for the unguarded relative-gap criterion in
envelope branch-and-bound: an explicit `Fin 2` `Ficnn` on `[0, 1]²` with `IsNonnegWeights` and
linear outer problem such that along a bisection branch containing `(1 / 3, 0)`, at every depth
`d + 1` the node's strict minimizer `(![1 / 3, 0], y*)` satisfies
`net.evalScalar Real.relu ![1 / 3, 0] = 0 < y*`, giving `bbGapRel y* 0 = ⊤` and failing
`|y* - 0| ≤ τ * |0|` for every `τ : ℝ`. -/
theorem exists_bb_relGap_nontermination_at_zero_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2))
      (g : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ) (h : (Fin 2 → ℝ) → ℝ → ℝ),
      net.IsNonnegWeights ∧
      sInf ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
        origFeasible g (fun _ ↦ 0) (fun _ ↦ 1) (net.evalScalar Real.relu)) = 1 ∧
      (∀ d : ℕ, ∃ l u : Fin 2 → ℝ,
        IsBisectBoxAt (fun _ ↦ 0) (fun _ ↦ 1) d l u ∧
        ![(1 / 3 : ℝ), 0] ∈ boxSet l u ∧
        l 0 < 1 / 3 ∧ 1 / 3 < u 0 ∧ l 1 = 0 ∧ 0 < u 1 ∧
        let yStar := concaveEnvLp l u (net.evalScalar Real.relu) ![1 / 3, 0]
        (![(1 / 3 : ℝ), 0], yStar) ∈ bbNodeRelaxFeasible g net ⟨d + 1, l, u⟩ ∧
        (∀ q ∈ bbNodeRelaxFeasible g net ⟨d + 1, l, u⟩,
          q ≠ (![(1 / 3 : ℝ), 0], yStar) → h ![1 / 3, 0] yStar < h q.1 q.2) ∧
        h ![1 / 3, 0] yStar < 1 ∧
        net.evalScalar Real.relu ![1 / 3, 0] = 0 ∧
        net.evalScalar Real.relu ![1 / 3, 0] < yStar ∧
        bbGapRel yStar (net.evalScalar Real.relu ![1 / 3, 0]) = ⊤ ∧
        ∀ τ : ℝ, ¬ (|yStar - net.evalScalar Real.relu ![1 / 3, 0]| ≤
          τ * |net.evalScalar Real.relu ![1 / 3, 0]|)) := by
  let g : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun x y ↦ ![1 / 3 - x 0, y - 10]
  let h : (Fin 2 → ℝ) → ℝ → ℝ := fun x y ↦ 3 * x 0 + 3 * x 1 - 2 * y
  have hsInf :
      sInf ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
        origFeasible g (fun _ ↦ 0) (fun _ ↦ 1) (counterFicnn.evalScalar Real.relu)) = 1 := by
    refine IsLeast.csInf_eq ⟨⟨(![1 / 3, 0], 0), ?_, ?_⟩, ?_⟩
    · rw [mem_origFeasible_iff]
      refine ⟨mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [g]
      · rw [counterFicnn_evalScalar]; simp
    · simp [h]
    · rintro _ ⟨⟨x, y⟩, hfeas, rfl⟩; rw [mem_origFeasible_iff] at hfeas
      rcases hfeas with ⟨hx, hg, hy⟩
      have hx0 : 1 / 3 ≤ x 0 := by
        have hg0 := hg 0; simp only [g, Matrix.cons_val_zero] at hg0; linarith
      have hx1 : 0 ≤ x 1 := ((mem_boxSet_iff.mp hx) 1).1
      rw [counterFicnn_evalScalar, Real.relu_of_nonneg (by linarith),
        Real.relu_of_nonneg hx1] at hy
      dsimp only [h]; linarith
  refine ⟨counterFicnn, g, h, counterFicnn_isNonnegWeights, hsInf, fun d ↦ ?_⟩
  rcases exists_dyadic_bisect_box_one_third d with
    ⟨l, u, _, _, hbox, _, _, hl0_lt, hu0_gt, hl1, hu1_pos⟩
  have hsub := isBisectBoxAt_subset hbox
  have hxStar_mem : ![(1 / 3 : ℝ), 0] ∈ boxSet l u :=
    mem_boxSet_iff.mpr fun i ↦ by
      fin_cases i
      · exact ⟨hl0_lt.le, hu0_gt.le⟩
      · exact ⟨hl1.le, hu1_pos.le⟩
  have hl0_nonneg : 0 ≤ l 0 := ((mem_boxSet_iff.mp (hsub (mem_boxSet_iff.mpr fun i ↦
    ⟨le_rfl, isBisectBoxAt_le (fun _ ↦ zero_le_one) hbox i⟩))) 0).1
  let yStar := concaveEnvLp l u (counterFicnn.evalScalar Real.relu) ![1 / 3, 0]
  have hyStar_eq : yStar = ((u 0 - 1 / 3) / (u 0 - l 0)) * (1 / 3 - l 0) := by
    dsimp only [yStar]; rw [counterFicnn_concaveEnvLp_eq hl0_lt hu0_gt hl1 hu1_pos hxStar_mem]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
  let s : ℝ := (u 0 - 1 / 3) / (u 0 - l 0)
  have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
  have hs_lt_one : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hyStar_pos : 0 < yStar := hyStar_eq ▸ mul_pos hs_pos (by linarith)
  have hyStar_lt : yStar < 1 / 3 := by
    rw [hyStar_eq]
    have h1 := mul_lt_mul_of_pos_right hs_lt_one (by linarith : 0 < 1 / 3 - l 0)
    linarith
  have heval0 : counterFicnn.evalScalar Real.relu ![1 / 3, 0] = 0 := by
    rw [counterFicnn_evalScalar]; simp
  have hmem_relax :
      (![(1 / 3 : ℝ), 0], yStar) ∈ bbNodeRelaxFeasible g counterFicnn ⟨d + 1, l, u⟩ := by
    rw [bbNodeRelaxFeasible_succ]; refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · dsimp only [g]; norm_num
      · dsimp only [g]; change yStar - 10 ≤ 0; linarith
    · rw [projectedEnvelopeSet_eq_sandwichGraphRegion counterFicnn_isNonnegWeights l u,
        mem_sandwichGraphRegion_iff]
      refine ⟨hxStar_mem, ?_, le_rfl⟩; rw [heval0]; exact hyStar_pos.le
  refine ⟨l, u, hbox, hxStar_mem, hl0_lt, hu0_gt, hl1, hu1_pos, hmem_relax, fun q hq hne ↦ ?_,
    ?_, heval0, ?_, ?_, fun τ ↦ ?_⟩
  · rw [bbNodeRelaxFeasible_succ] at hq; rcases hq with ⟨hgq, hproj⟩
    rw [projectedEnvelopeSet_eq_sandwichGraphRegion counterFicnn_isNonnegWeights l u,
      mem_sandwichGraphRegion_iff] at hproj
    rcases hproj with ⟨hqx, _, hqy⟩
    rw [counterFicnn_concaveEnvLp_eq hl0_lt hu0_gt hl1 hu1_pos hqx] at hqy
    have hq0 : 1 / 3 ≤ q.1 0 := by
      have hg0 := hgq 0; simp only [g, Matrix.cons_val_zero] at hg0; linarith
    have hq1 : 0 ≤ q.1 1 := hl1 ▸ ((mem_boxSet_iff.mp hqx) 1).1
    have hid : h q.1 q.2 - h ![1 / 3, 0] yStar =
        (3 - 2 * s) * (q.1 0 - 1 / 3) + q.1 1 + 2 * (s * (q.1 0 - l 0) + q.1 1 - q.2) := by
      dsimp only [h]; rw [hyStar_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have hterm1_nn : 0 ≤ (3 - 2 * s) * (q.1 0 - 1 / 3) := mul_nonneg (by linarith) (by linarith)
    have hterm3_nn : 0 ≤ 2 * (s * (q.1 0 - l 0) + q.1 1 - q.2) := by linarith
    by_cases hq0_eq : q.1 0 = 1 / 3
    · by_cases hq1_eq : q.1 1 = 0
      · have hqx_eq : q.1 = ![1 / 3, 0] := by ext i; fin_cases i <;> simp [hq0_eq, hq1_eq]
        have hqy_ne : q.2 ≠ yStar := fun heq ↦ hne (Prod.ext hqx_eq heq)
        have hqy_lt : q.2 < yStar := by
          rw [hyStar_eq]; rw [hq0_eq, hq1_eq, add_zero] at hqy
          exact lt_of_le_of_ne hqy (hyStar_eq ▸ hqy_ne)
        linarith
      · have hq1_pos : 0 < q.1 1 := lt_of_le_of_ne hq1 (Ne.symm hq1_eq); linarith
    · have hq0_gt : 1 / 3 < q.1 0 := lt_of_le_of_ne hq0 (Ne.symm hq0_eq)
      have hterm1_pos : 0 < (3 - 2 * s) * (q.1 0 - 1 / 3) := mul_pos (by linarith) (by linarith)
      linarith
  · dsimp only [h]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · rw [heval0]; exact hyStar_pos
  · rw [heval0, bbGapRel_zero_right]
  · rw [heval0, sub_zero, abs_zero, mul_zero, abs_of_pos hyStar_pos]; linarith

/-- Concrete non-degenerate `BBNode 2` instantiation on `[0, 1] × [0, 3]` demonstrating
`selectBranchVar` coordinate selection and exact `bbChildLeft`/`bbChildRight` bounds. -/
theorem concreteBBNode2_branch_eval :
    let node : BBNode 2 := ⟨0, ![0, 0], ![1, 3]⟩
    let xStar : Fin 2 → ℝ := ![1 / 2, 1]
    (∀ i, node.lower i < node.upper i) ∧
    selectBranchVar node.lower node.upper xStar = 1 ∧
    bbChildLeft node xStar = ⟨1, ![0, 0], ![1, 3 / 2]⟩ ∧
    bbChildRight node xStar = ⟨1, ![0, 3 / 2], ![1, 3]⟩ := by
  intro node xStar
  have hlt : ∀ i, node.lower i < node.upper i := fun i ↦ by fin_cases i <;> norm_num [node]
  have hj : selectBranchVar node.lower node.upper xStar = 1 := by
    have hle := selectBranchVar_le node.lower node.upper xStar 1
    have hlt2 := (selectBranchVar node.lower node.upper xStar).isLt
    by_contra hne
    have h0 : selectBranchVar node.lower node.upper xStar = 0 :=
      Fin.ext (by have : (selectBranchVar node.lower node.upper xStar : ℕ) ≠ 1 :=
        fun h ↦ hne (Fin.ext h); omega)
    rw [h0] at hle; norm_num [node] at hle
  refine ⟨hlt, hj, ?_, ?_⟩
  · ext : 1
    · simp [node]
    · rw [bbChildLeft_lower]
    · rw [bbChildLeft_upper, hj, leftChildBox_def]; ext i; fin_cases i <;> norm_num [node]
  · ext : 1
    · simp [node]
    · rw [bbChildRight_lower, hj, rightChildBox_def]; ext i; fin_cases i <;> norm_num [node]
    · rw [bbChildRight_upper]

/-- Concrete non-degenerate `BBNode 11` instantiation (matching an 11-dimensional input box)
demonstrating `selectBranchVar` selection of the widest coordinate and exact `bbChildLeft`/
`bbChildRight` bounds. -/
theorem concreteBBNode11_branch_eval :
    let node : BBNode 11 := ⟨0, fun _ ↦ 0, fun i ↦ (i : ℝ) + 1⟩
    let xStar : Fin 11 → ℝ := fun i ↦ ((i : ℝ) + 1) / 2
    (∀ i, node.lower i < node.upper i) ∧
    selectBranchVar node.lower node.upper xStar = 10 ∧
    (bbChildLeft node xStar).depth = 1 ∧
    (bbChildLeft node xStar).lower = (fun _ ↦ 0) ∧
    (bbChildLeft node xStar).upper = (fun i : Fin 11 ↦ if i = 10 then 11 / 2 else (i : ℝ) + 1) ∧
    (bbChildRight node xStar).depth = 1 ∧
    (bbChildRight node xStar).lower = (fun i : Fin 11 ↦ if i = 10 then 11 / 2 else 0) ∧
    (bbChildRight node xStar).upper = (fun i : Fin 11 ↦ (i : ℝ) + 1) := by
  intro node xStar
  have hlt : ∀ i, node.lower i < node.upper i := fun i ↦ by dsimp only [node]; positivity
  have hj : selectBranchVar node.lower node.upper xStar = 10 := by
    have hle := selectBranchVar_le node.lower node.upper xStar 10
    by_contra hne
    have hval : (selectBranchVar node.lower node.upper xStar : ℕ) < 10 := by
      have := (selectBranchVar node.lower node.upper xStar).isLt
      have hne' : (selectBranchVar node.lower node.upper xStar : ℕ) ≠ 10 :=
        fun h ↦ hne (Fin.ext h)
      omega
    have hlt_real : ((selectBranchVar node.lower node.upper xStar : ℕ) : ℝ) < 10 := by
      exact_mod_cast hval
    dsimp only [node] at hle; norm_num at hle; linarith
  refine ⟨hlt, hj, by simp [node], by simp [node], ?_, by simp [node], ?_, by simp [node]⟩
  · rw [bbChildLeft_upper, hj, leftChildBox_def]; ext i; dsimp only [node]
    split_ifs <;> norm_num
  · rw [bbChildRight_lower, hj, rightChildBox_def]; ext i; dsimp only [node]
    split_ifs <;> norm_num

end CounterexampleAndConcreteNodes

end Optimization
