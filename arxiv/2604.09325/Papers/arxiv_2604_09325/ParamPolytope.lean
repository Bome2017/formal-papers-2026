module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elise Bonnet-Weill, Virginie Ehrlacher,
   and Luca Nenna, "A reduced-order model for parametrized Optimal Transport problems",
   arXiv:2604.09325v1, https://arxiv.org/abs/2604.09325v1. Original paper copyright (c) 2026
   Elise Bonnet-Weill, Virginie Ehrlacher, Luca Nenna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2604_09325.HighFidelity

/-!
# Polyhedral Structure and Extreme Points of the Parameter Domain

Formalization of the polyhedral, extreme-point, and marginal-decomposition theory of the parameter
domain $\mathcal{A}$ from Section 3.3 of Elise Bonnet-Weill, Virginie Ehrlacher, and Luca Nenna,
*A reduced-order model for parametrized Optimal Transport problems* (`arXiv:2604.09325v1`).

## Main declarations (in `namespace Papers.arxiv_2604_09325`)

- **Half-space matrix representation and polytope structure of `paramSet`**:
  `paramPolyhedronMatrix`, `paramPolyhedronRhs`,
  `paramSet_eq_matrixPolyhedron`, `convex_paramSet`,
  `isClosed_paramSet`, `apply_le_one_of_mem_paramSet`,
  `norm_le_one_of_mem_paramSet`, `isBounded_paramSet`,
  `isCompact_paramSet`, `isConvexPolyhedron_paramSet`,
  `paramSet_nonempty`, `paramSet_nonempty_iff`,
  `isCompactPolyhedron_paramSet`, `isPolytope_paramSet`,
  `isPolytope_euclidean_paramSet`,
  `isCompactPolyhedron_euclidean_paramSet`.
- **Explicit extreme points and product-weight convex decomposition**:
  `paramExtremePt`, `paramExtremePt_mem_paramSet`,
  `paramExtremePt_injective`, `paramExtremeFinset`,
  `card_paramExtremeFinset`, `isProbDist_param_mul`,
  `param_eq_sum_paramExtremePt`,
  `convexHull_range_paramExtremePt`,
  `convexHull_paramExtremeFinset`,
  `paramExtremePt_weights_eq_ite`,
  `paramExtremePt_mem_extremePoints_paramSet`,
  `extremePoints_paramSet`,
  `coe_paramExtremeFinset_eq_extremePoints`,
  `finite_extremePoints_paramSet`, `ncard_extremePoints_paramSet`,
  `convexHull_extremePoints_paramSet`.
- **Marginal block matrix and extreme-point decomposition of parametrized marginals**:
  `marginalBlockMatrix`,
  `paramMarginals_eq_marginalBlockMatrix_mulVec`,
  `paramSource_sum_smul`, `paramTarget_sum_smul`,
  `paramMarginals_sum_smul`, `paramSource_paramExtremePt`,
  `paramTarget_paramExtremePt`, `paramMarginals_paramExtremePt`,
  `paramMarginals_eq_sum_paramExtremePt`,
  `paramMarginals_eq_sum_of_eq_sum`,
  `exists_convex_combo_extremePoints_paramSet`,
  `convexHull_image_paramMarginals_extremePoints`,
  `isPolytope_image_paramMarginals`,
  `paramSet_extremePoints_fin2_fin3_witness`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2604.09325v1`, Section 3.3):
- Unlabelled Proposition (lines 723–725): `paramPolyhedronMatrix`,
  `paramPolyhedronRhs`, `paramSet_eq_matrixPolyhedron`,
  `isBounded_paramSet`, `isCompact_paramSet`,
  `isConvexPolyhedron_paramSet`, `isCompactPolyhedron_paramSet`,
  `isCompactPolyhedron_euclidean_paramSet`, `isPolytope_paramSet`.
- `\label{cor: finite number of extreme points}` (lines 727–729):
  `finite_extremePoints_paramSet`,
  `convexHull_extremePoints_paramSet`.
- `\label{lemma: extreme marges}` (lines 733–775): `marginalBlockMatrix`,
  `paramMarginals_eq_marginalBlockMatrix_mulVec`,
  `paramMarginals_sum_smul`,
  `paramMarginals_eq_sum_paramExtremePt`,
  `paramMarginals_eq_sum_of_eq_sum`,
  `exists_convex_combo_extremePoints_paramSet`,
  `convexHull_image_paramMarginals_extremePoints`,
  `isPolytope_image_paramMarginals`.
- `\label{lemma: extreme points}` (lines 813–877): `paramExtremePt`,
  `paramExtremeFinset`, `card_paramExtremeFinset`,
  `isProbDist_param_mul`, `param_eq_sum_paramExtremePt`,
  `paramExtremePt_weights_eq_ite`, `extremePoints_paramSet`,
  `coe_paramExtremeFinset_eq_extremePoints`,
  `ncard_extremePoints_paramSet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_09325

open ProbabilityTheory (IsProbDist isProbDist_iff isProbDist_pi_single)

/-! ### 1. Half-space matrix representation, compactness, and polytope structure of `paramSet` -/

section PolyhedronMatrix
variable (κx κy : Type*) [DecidableEq κx] [DecidableEq κy]

/-- Half-space constraint matrix encoding $\pm \sum_k \alpha^x_k \le \pm 1$,
$\pm \sum_l \alpha^y_l \le \pm 1$, and $-\alpha_s \le 0$ cutting out `paramSet κx κy`. -/
def paramPolyhedronMatrix : Matrix ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) ⊕ (κx ⊕ κy)) (κx ⊕ κy) ℝ :=
  Matrix.of <| Sum.elim
    (Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
              (fun _ ↦ Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)))
    (Sum.elim
      (Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
                (fun _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)))
      (fun s s' ↦ if s = s' then -1 else 0))
theorem paramPolyhedronMatrix_def : paramPolyhedronMatrix κx κy = Matrix.of (Sum.elim
    (Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
              (fun _ ↦ Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)))
    (Sum.elim
      (Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
                (fun _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)))
      (fun s s' ↦ if s = s' then -1 else 0))) := rfl
@[simp, grind =] theorem paramPolyhedronMatrix_inl_inl (u : Unit) (s : κx ⊕ κy) :
    paramPolyhedronMatrix κx κy (.inl (.inl u)) s = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) s := rfl
@[simp, grind =] theorem paramPolyhedronMatrix_inl_inr (u : Unit) (s : κx ⊕ κy) :
    paramPolyhedronMatrix κx κy (.inl (.inr u)) s = Sum.elim (fun _ ↦ -1) (fun _ ↦ 0) s := rfl
@[simp, grind =] theorem paramPolyhedronMatrix_inr_inl_inl (u : Unit) (s : κx ⊕ κy) :
    paramPolyhedronMatrix κx κy (.inr (.inl (.inl u))) s = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) s := rfl
@[simp, grind =] theorem paramPolyhedronMatrix_inr_inl_inr (u : Unit) (s : κx ⊕ κy) :
    paramPolyhedronMatrix κx κy (.inr (.inl (.inr u))) s =
      Sum.elim (fun _ ↦ 0) (fun _ ↦ -1) s := rfl
@[simp, grind =] theorem paramPolyhedronMatrix_inr_inr (s s' : κx ⊕ κy) :
    paramPolyhedronMatrix κx κy (.inr (.inr s)) s' = if s = s' then -1 else 0 := rfl

end PolyhedronMatrix

section PolyhedronRhs
variable (κx κy : Type*)

/-- Right-hand side vector $(1, -1, 1, -1, \mathbf{0})$ paired with `paramPolyhedronMatrix κx κy`
to cut out `paramSet κx κy` as a half-space matrix polyhedron. -/
def paramPolyhedronRhs : (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) ⊕ (κx ⊕ κy) → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
    (Sum.elim (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)) (fun _ ↦ 0))
theorem paramPolyhedronRhs_def : paramPolyhedronRhs κx κy =
    Sum.elim (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
      (Sum.elim (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)) (fun _ ↦ 0)) := rfl
@[simp, grind =] theorem paramPolyhedronRhs_inl_inl (u : Unit) :
    paramPolyhedronRhs κx κy (.inl (.inl u)) = 1 := rfl
@[simp, grind =] theorem paramPolyhedronRhs_inl_inr (u : Unit) :
    paramPolyhedronRhs κx κy (.inl (.inr u)) = -1 := rfl
@[simp, grind =] theorem paramPolyhedronRhs_inr_inl_inl (u : Unit) :
    paramPolyhedronRhs κx κy (.inr (.inl (.inl u))) = 1 := rfl
@[simp, grind =] theorem paramPolyhedronRhs_inr_inl_inr (u : Unit) :
    paramPolyhedronRhs κx κy (.inr (.inl (.inr u))) = -1 := rfl
@[simp, grind =] theorem paramPolyhedronRhs_inr_inr (s : κx ⊕ κy) :
    paramPolyhedronRhs κx κy (.inr (.inr s)) = 0 := rfl

end PolyhedronRhs

section PolyhedronEq

/-- Explicit half-space representation identifying `paramSet κx κy` with the matrix polyhedron cut
out by `paramPolyhedronMatrix κx κy` and `paramPolyhedronRhs κx κy`. -/
theorem paramSet_eq_matrixPolyhedron {κx κy : Type*} [Fintype κx] [Fintype κy]
    [DecidableEq κx] [DecidableEq κy] :
    paramSet κx κy =
      Matrix.matrixPolyhedron (paramPolyhedronMatrix κx κy) (paramPolyhedronRhs κx κy) := by
  ext α; rw [mem_paramSet_iff, Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨hnn, hx, hy⟩ ((u | u) | (u | u) | s)
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hx]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hx]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hy]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hy]
    · have hs := hnn s
      simp only [Matrix.mulVec, dotProduct, paramPolyhedronMatrix_inr_inr, ite_mul, neg_one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, paramPolyhedronRhs_inr_inr]
      linarith
  · have hx_le : ∑ k : κx, α (.inl k) ≤ 1 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h (.inl (.inl ()))
    have hx_ge : -∑ k : κx, α (.inl k) ≤ -1 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h (.inl (.inr ()))
    have hy_le : ∑ l : κy, α (.inr l) ≤ 1 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h (.inr (.inl (.inl ())))
    have hy_ge : -∑ l : κy, α (.inr l) ≤ -1 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h (.inr (.inl (.inr ())))
    refine ⟨fun s ↦ ?_, by linarith, by linarith⟩
    have hs := h (.inr (.inr s))
    simp only [Matrix.mulVec, dotProduct, paramPolyhedronMatrix_inr_inr, ite_mul, neg_one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, paramPolyhedronRhs_inr_inr] at hs
    linarith

end PolyhedronEq

section PolytopeStructure
variable {κx κy : Type*} [Fintype κx] [Fintype κy]

/-- The parameter domain `paramSet κx κy` is convex over `ℝ`. -/
theorem convex_paramSet : Convex ℝ (paramSet κx κy) := by
  classical rw [paramSet_eq_matrixPolyhedron]; exact Matrix.convex_matrixPolyhedron _ _
/-- The parameter domain `paramSet κx κy` is closed in `κx ⊕ κy → ℝ`. -/
theorem isClosed_paramSet : IsClosed (paramSet κx κy) := by
  classical rw [paramSet_eq_matrixPolyhedron]; exact Matrix.isClosed_matrixPolyhedron _ _

/-- Every coordinate of a parameter `α ∈ paramSet κx κy` is bounded above by `1`. -/
theorem apply_le_one_of_mem_paramSet {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy)
    (s : κx ⊕ κy) : α s ≤ 1 := by
  cases s with
  | inl k =>
    exact (Finset.single_le_sum (fun k' _ ↦ hα.1 (.inl k')) (Finset.mem_univ k)).trans_eq hα.2.1
  | inr l =>
    exact (Finset.single_le_sum (fun l' _ ↦ hα.1 (.inr l')) (Finset.mem_univ l)).trans_eq hα.2.2

/-- Every parameter `α ∈ paramSet κx κy` has sup norm `‖α‖ ≤ 1`. -/
theorem norm_le_one_of_mem_paramSet {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) : ‖α‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro s; rw [Real.norm_eq_abs, abs_of_nonneg (hα.1 s)]; exact apply_le_one_of_mem_paramSet hα s
/-- The parameter domain `paramSet κx κy` is metrically bounded. -/
theorem isBounded_paramSet : Bornology.IsBounded (paramSet κx κy) :=
  isBounded_iff_forall_norm_le.mpr ⟨1, fun _ hα ↦ norm_le_one_of_mem_paramSet hα⟩
/-- The parameter domain `paramSet κx κy` is compact. -/
theorem isCompact_paramSet : IsCompact (paramSet κx κy) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_paramSet isBounded_paramSet

/-- The parameter domain `paramSet κx κy` is a convex polyhedron cut out by finitely many
continuous affine inequalities. -/
theorem isConvexPolyhedron_paramSet : TauCeti.IsConvexPolyhedron (paramSet κx κy) := by
  classical
  let f (r : (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) ⊕ (κx ⊕ κy)) : StrongDual ℝ (κx ⊕ κy → ℝ) :=
    ((LinearMap.proj r).comp (paramPolyhedronMatrix κx κy).mulVecLin).toContinuousLinearMap
  let g (r : (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) ⊕ (κx ⊕ κy)) : (κx ⊕ κy → ℝ) →ᴬ[ℝ] ℝ :=
    { toFun := fun α ↦ f r α - paramPolyhedronRhs κx κy r
      linear := (f r).toLinearMap
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
      cont := (f r).continuous.sub continuous_const }
  have heq : paramSet κx κy = {α | ∀ r, g r α ≤ 0} := by
    rw [paramSet_eq_matrixPolyhedron]; ext α
    simp only [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Set.mem_ofPred_eq]
    exact forall_congr' fun r ↦ sub_nonpos.symm
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- When both parameter index types are nonempty, `paramSet κx κy` is nonempty. -/
theorem paramSet_nonempty [Nonempty κx] [Nonempty κy] : (paramSet κx κy).Nonempty := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κx›; obtain ⟨l₀⟩ := ‹Nonempty κy›
  exact ⟨Sum.elim (Pi.single k₀ 1) (Pi.single l₀ 1),
    sumElim_mem_paramSet_iff.mpr ⟨isProbDist_pi_single k₀, isProbDist_pi_single l₀⟩⟩
/-- `paramSet κx κy` is nonempty if and only if both `κx` and `κy` are nonempty. -/
theorem paramSet_nonempty_iff : (paramSet κx κy).Nonempty ↔ Nonempty κx ∧ Nonempty κy :=
  ⟨fun ⟨_, hα⟩ ↦ ⟨(isProbDist_paramX hα).nonempty, (isProbDist_paramY hα).nonempty⟩,
   fun ⟨_, _⟩ ↦ paramSet_nonempty⟩
/-- When `κx` and `κy` are nonempty, `paramSet κx κy` is a compact convex polyhedron in
`κx ⊕ κy → ℝ`. -/
theorem isCompactPolyhedron_paramSet [Nonempty κx] [Nonempty κy] :
    Convex.IsCompactPolyhedron (paramSet κx κy) :=
  ⟨paramSet_nonempty, isCompact_paramSet, isConvexPolyhedron_paramSet⟩

/-- The parameter domain `paramSet κx κy` is a convex polytope (finite intersection of half-spaces
and bounded, hence a `Finset` convex hull by Minkowski–Weyl). -/
theorem isPolytope_paramSet : Convex.IsPolytope (paramSet κx κy) := by
  by_cases hne : (paramSet κx κy).Nonempty
  · obtain ⟨_, _⟩ := paramSet_nonempty_iff.mp hne
    exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      isCompactPolyhedron_paramSet).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Convex.isPolytope_empty
/-- The Euclidean embedding `(WithLp.equiv 2 (κx ⊕ κy → ℝ)).symm '' paramSet κx κy` is a convex
polytope in `EuclideanSpace ℝ (κx ⊕ κy)`. -/
theorem isPolytope_euclidean_paramSet :
    Convex.IsPolytope ((WithLp.equiv 2 (κx ⊕ κy → ℝ)).symm '' paramSet κx κy) :=
  isPolytope_paramSet.image_linearMap (WithLp.linearEquiv 2 ℝ (κx ⊕ κy → ℝ)).symm.toLinearMap
/-- When `κx` and `κy` are nonempty, the Euclidean embedding of `paramSet κx κy` is a compact
convex polyhedron in `EuclideanSpace ℝ (κx ⊕ κy)`. -/
theorem isCompactPolyhedron_euclidean_paramSet [Nonempty κx] [Nonempty κy] :
    Convex.IsCompactPolyhedron ((WithLp.equiv 2 (κx ⊕ κy → ℝ)).symm '' paramSet κx κy) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨paramSet_nonempty.image _, isPolytope_euclidean_paramSet⟩

end PolytopeStructure

/-! ### 2. Explicit extreme points `paramExtremePt` and generative convex hull -/

section ExtremePointDefs
variable {κx κy : Type*} [DecidableEq κx] [DecidableEq κy]

/-- Elementary extreme parameter $(\mathbf{e}_k, \mathbf{f}_l)$ placing unit mass at source basis
index `k` and target basis index `l`. -/
def paramExtremePt (k : κx) (l : κy) : κx ⊕ κy → ℝ :=
  Sum.elim (Pi.single k 1) (Pi.single l 1)
theorem paramExtremePt_def (k : κx) (l : κy) :
    paramExtremePt k l = Sum.elim (Pi.single k 1) (Pi.single l 1) := rfl
@[simp, grind =] theorem paramExtremePt_inl (k k' : κx) (l : κy) :
    paramExtremePt k l (.inl k') = if k' = k then 1 else 0 := by
  simp [paramExtremePt_def, Pi.single_apply]
@[simp, grind =] theorem paramExtremePt_inr (k : κx) (l l' : κy) :
    paramExtremePt k l (.inr l') = if l' = l then 1 else 0 := by
  simp [paramExtremePt_def, Pi.single_apply]
@[simp] theorem paramX_paramExtremePt (k : κx) (l : κy) :
    paramX (paramExtremePt k l) = Pi.single k 1 := rfl
@[simp] theorem paramY_paramExtremePt (k : κx) (l : κy) :
    paramY (paramExtremePt k l) = Pi.single l 1 := rfl

/-- The map `(k, l) ↦ paramExtremePt k l` is injective. -/
theorem paramExtremePt_injective :
    Function.Injective (fun p : κx × κy ↦ paramExtremePt p.1 p.2) := by
  rintro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  have hk : k₁ = k₂ := by
    have h1 := congrFun h (.inl k₁); simp only [paramExtremePt_inl, ↓reduceIte] at h1
    by_contra hne; simp [hne] at h1
  have hl : l₁ = l₂ := by
    have h2 := congrFun h (.inr l₁); simp only [paramExtremePt_inr, ↓reduceIte] at h2
    by_contra hne; simp [hne] at h2
  exact Prod.ext hk hl

end ExtremePointDefs

section ProductWeights
variable {κx κy : Type*} [Fintype κx] [Fintype κy]

/-- Nonnegativity of the product weights $\beta_{k, l} = \alpha^x_k \alpha^y_l$ for
`α ∈ paramSet κx κy`. -/
theorem param_mul_nonneg {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) (p : κx × κy) :
    0 ≤ α (.inl p.1) * α (.inr p.2) :=
  mul_nonneg (hα.1 (.inl p.1)) (hα.1 (.inr p.2))
/-- Unit total mass $\sum_{k, l} \alpha^x_k \alpha^y_l = 1$ of the product weights for
`α ∈ paramSet κx κy`. -/
theorem sum_param_mul_eq_one {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) :
    ∑ p : κx × κy, α (.inl p.1) * α (.inr p.2) = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hα.2.2, mul_one]; exact hα.2.1
/-- For `α ∈ paramSet κx κy`, the product weights `p ↦ α (.inl p.1) * α (.inr p.2)` form a
probability distribution on `κx × κy`. -/
theorem isProbDist_param_mul {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) :
    IsProbDist (fun p : κx × κy ↦ α (.inl p.1) * α (.inr p.2)) :=
  isProbDist_iff.mpr ⟨param_mul_nonneg hα, sum_param_mul_eq_one hα⟩

end ProductWeights

section ExtremePointsDecidable
variable {κx κy : Type*} [Fintype κx] [Fintype κy] [DecidableEq κx] [DecidableEq κy]

/-- Every elementary parameter `paramExtremePt k l` belongs to `paramSet κx κy`. -/
theorem paramExtremePt_mem_paramSet (k : κx) (l : κy) : paramExtremePt k l ∈ paramSet κx κy :=
  sumElim_mem_paramSet_iff.mpr ⟨isProbDist_pi_single k, isProbDist_pi_single l⟩

variable (κx κy) in
/-- Finite set of elementary extreme parameter vectors $\{(\mathbf{e}_k, \mathbf{f}_l)\}_{k, l}$. -/
def paramExtremeFinset : Finset (κx ⊕ κy → ℝ) :=
  Finset.univ.map ⟨fun p : κx × κy ↦ paramExtremePt p.1 p.2, paramExtremePt_injective⟩
variable (κx κy) in
theorem paramExtremeFinset_def : paramExtremeFinset κx κy =
    Finset.univ.map ⟨fun p : κx × κy ↦ paramExtremePt p.1 p.2, paramExtremePt_injective⟩ := rfl
variable (κx κy) in
/-- Identification of `paramExtremeFinset κx κy` with `Finset.univ.image` under decidable equality
on `κx ⊕ κy → ℝ`. -/
theorem paramExtremeFinset_eq_image [DecidableEq (κx ⊕ κy → ℝ)] :
    paramExtremeFinset κx κy =
      Finset.univ.image (fun p : κx × κy ↦ paramExtremePt p.1 p.2) :=
  Finset.map_eq_image _ _
@[simp, grind =] theorem mem_paramExtremeFinset_iff {α : κx ⊕ κy → ℝ} :
    α ∈ paramExtremeFinset κx κy ↔ ∃ p : κx × κy, paramExtremePt p.1 p.2 = α := by
  simp [paramExtremeFinset_def]
/-- Coercion of `paramExtremeFinset κx κy` to `Set` equals the range of `paramExtremePt`. -/
theorem coe_paramExtremeFinset :
    (↑(paramExtremeFinset κx κy) : Set (κx ⊕ κy → ℝ)) =
      Set.range (fun p : κx × κy ↦ paramExtremePt p.1 p.2) := by ext α; simp
/-- The cardinality of `paramExtremeFinset κx κy` equals `Fintype.card κx * Fintype.card κy`. -/
@[simp] theorem card_paramExtremeFinset :
    (paramExtremeFinset κx κy).card = Fintype.card κx * Fintype.card κy := by
  simp [paramExtremeFinset_def, Fintype.card_prod]

/-- Explicit product-weight convex decomposition
$\boldsymbol{\alpha} = \sum_{k, l} \alpha^x_k \alpha^y_l (\mathbf{e}_k, \mathbf{f}_l)$ for any
`α ∈ paramSet κx κy`. -/
theorem param_eq_sum_paramExtremePt {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) :
    α = ∑ p : κx × κy, (α (.inl p.1) * α (.inr p.2)) • paramExtremePt p.1 p.2 := by
  ext s
  cases s with
  | inl k =>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, paramExtremePt_inl,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [Ne.symm hk'])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
    simp only [↓reduceIte, ← Finset.mul_sum, hα.2.2, mul_one]
  | inr l =>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, paramExtremePt_inr,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm, Finset.sum_eq_single l (fun l' _ hl' ↦ by simp [Ne.symm hl'])
      (fun hl ↦ False.elim (hl (Finset.mem_univ l)))]
    simp only [↓reduceIte, ← Finset.sum_mul, hα.2.1, one_mul]

/-- The convex hull of the range of `paramExtremePt` equals `paramSet κx κy`. -/
theorem convexHull_range_paramExtremePt :
    convexHull ℝ (Set.range fun p : κx × κy ↦ paramExtremePt p.1 p.2) = paramSet κx κy := by
  refine Set.Subset.antisymm (convexHull_min ?_ convex_paramSet) fun α hα ↦ ?_
  · rintro _ ⟨p, rfl⟩; exact paramExtremePt_mem_paramSet p.1 p.2
  · rw [param_eq_sum_paramExtremePt hα]
    exact (convex_convexHull ℝ _).sum_mem (fun p _ ↦ param_mul_nonneg hα p)
      (sum_param_mul_eq_one hα) fun p _ ↦ subset_convexHull ℝ _ ⟨p, rfl⟩
/-- The convex hull of `paramExtremeFinset κx κy` equals `paramSet κx κy`. -/
theorem convexHull_paramExtremeFinset :
    convexHull ℝ (paramExtremeFinset κx κy : Set (κx ⊕ κy → ℝ)) = paramSet κx κy := by
  rw [coe_paramExtremeFinset, convexHull_range_paramExtremePt]

/-- Uniqueness of convex-combination weights representing `paramExtremePt k l` over the family
`{paramExtremePt k' l'}`. -/
theorem paramExtremePt_weights_eq_ite {β : κx × κy → ℝ} {k : κx} {l : κy}
    (hβ_nonneg : ∀ p, 0 ≤ β p) (hβ_sum : ∑ p, β p = 1)
    (hβ_eq : ∑ p : κx × κy, β p • paramExtremePt p.1 p.2 = paramExtremePt k l) (p : κx × κy) :
    β p = if p = (k, l) then 1 else 0 := by
  have hzero_fst : ∀ k' ≠ k, ∀ l', β (k', l') = 0 := fun k' hk' l' ↦ by
    have hev := congrFun hβ_eq (.inl k')
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, paramExtremePt_inl, hk', ↓reduceIte,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero] at hev
    rw [Finset.sum_eq_single k' (fun k'' _ hk'' ↦ by simp [Ne.symm hk''])
      (fun h ↦ False.elim (h (Finset.mem_univ k')))] at hev
    simp only [↓reduceIte] at hev
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l'' _ ↦ hβ_nonneg (k', l'')).mp hev l'
      (Finset.mem_univ l')
  have hzero_snd : ∀ l' ≠ l, ∀ k', β (k', l') = 0 := fun l' hl' k' ↦ by
    have hev := congrFun hβ_eq (.inr l')
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, paramExtremePt_inr, hl', ↓reduceIte,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero] at hev
    rw [Finset.sum_comm, Finset.sum_eq_single l' (fun l'' _ hl'' ↦ by simp [Ne.symm hl''])
      (fun h ↦ False.elim (h (Finset.mem_univ l')))] at hev
    simp only [↓reduceIte] at hev
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k'' _ ↦ hβ_nonneg (k'', l')).mp hev k'
      (Finset.mem_univ k')
  have hzero : ∀ q : κx × κy, q ≠ (k, l) → β q = 0 := fun ⟨k', l'⟩ hne ↦ by
    by_cases hk' : k' = k
    · subst hk'; exact hzero_snd l' (fun hl' ↦ hne (Prod.ext rfl hl')) k'
    · exact hzero_fst k' hk' l'
  by_cases hp : p = (k, l)
  · subst hp; simp only [↓reduceIte, ← hβ_sum]
    exact (Finset.sum_eq_single (k, l) (fun q _ hq ↦ hzero q hq)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))).symm
  · simp only [hp, ↓reduceIte]; exact hzero p hp

/-- Every elementary parameter `paramExtremePt k l` is an extreme point of `paramSet κx κy`. -/
theorem paramExtremePt_mem_extremePoints_paramSet (k : κx) (l : κy) :
    paramExtremePt k l ∈ (paramSet κx κy).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨paramExtremePt_mem_paramSet k l, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  let β : κx × κy → ℝ :=
    fun p ↦ a * (x₁ (.inl p.1) * x₁ (.inr p.2)) + b * (x₂ (.inl p.1) * x₂ (.inr p.2))
  have hβ_nn : ∀ p, 0 ≤ β p := fun p ↦ add_nonneg
    (mul_nonneg ha.le (param_mul_nonneg hx₁ p)) (mul_nonneg hb.le (param_mul_nonneg hx₂ p))
  have hβ_sum : ∑ p : κx × κy, β p = 1 := by
    simp only [β, Finset.sum_add_distrib, ← Finset.mul_sum, sum_param_mul_eq_one hx₁,
      sum_param_mul_eq_one hx₂, mul_one, hab]
  have hβ_eq : ∑ p : κx × κy, β p • paramExtremePt p.1 p.2 = paramExtremePt k l := by
    rw [← hcomb]
    nth_rw 1 [param_eq_sum_paramExtremePt hx₁]; nth_rw 1 [param_eq_sum_paramExtremePt hx₂]
    simp only [β, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  have hx₁_zero : ∀ p ≠ (k, l), x₁ (.inl p.1) * x₁ (.inr p.2) = 0 := fun p hp ↦ by
    have h0 := paramExtremePt_weights_eq_ite hβ_nn hβ_sum hβ_eq p
    simp only [hp, ↓reduceIte, β] at h0
    nlinarith [param_mul_nonneg hx₁ p, mul_nonneg hb.le (param_mul_nonneg hx₂ p)]
  have hx₁_kl : x₁ (.inl k) * x₁ (.inr l) = 1 := by
    rw [← sum_param_mul_eq_one hx₁]
    exact (Finset.sum_eq_single (k, l) (fun p _ hp ↦ hx₁_zero p hp)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))).symm
  rw [param_eq_sum_paramExtremePt hx₁,
    Finset.sum_eq_single (k, l) (fun p _ hp ↦ by rw [hx₁_zero p hp, zero_smul])
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
    hx₁_kl, one_smul]

/-- Exact characterization of the extreme points of `paramSet κx κy` as the range of
`paramExtremePt`. -/
theorem extremePoints_paramSet :
    (paramSet κx κy).extremePoints ℝ = Set.range (fun p : κx × κy ↦ paramExtremePt p.1 p.2) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← convexHull_range_paramExtremePt]; exact extremePoints_convexHull_subset
  · rintro _ ⟨p, rfl⟩; exact paramExtremePt_mem_extremePoints_paramSet p.1 p.2
/-- Coercion of `paramExtremeFinset κx κy` to `Set` equals `(paramSet κx κy).extremePoints ℝ`. -/
theorem coe_paramExtremeFinset_eq_extremePoints :
    (↑(paramExtremeFinset κx κy) : Set (κx ⊕ κy → ℝ)) = (paramSet κx κy).extremePoints ℝ := by
  rw [coe_paramExtremeFinset, extremePoints_paramSet]

end ExtremePointsDecidable

section ExtremePointsClassical
variable {κx κy : Type*} [Fintype κx] [Fintype κy]

/-- The set of extreme points of `paramSet κx κy` is finite. -/
theorem finite_extremePoints_paramSet : ((paramSet κx κy).extremePoints ℝ).Finite :=
  isPolytope_paramSet.extremePoints_finite
/-- The number of extreme points of `paramSet κx κy` equals `Fintype.card κx * Fintype.card κy`. -/
theorem ncard_extremePoints_paramSet :
    ((paramSet κx κy).extremePoints ℝ).ncard = Fintype.card κx * Fintype.card κy := by
  classical
  rw [← coe_paramExtremeFinset_eq_extremePoints, Set.ncard_coe_finset, card_paramExtremeFinset]
/-- The convex hull of the extreme points of `paramSet κx κy` equals `paramSet κx κy`. -/
theorem convexHull_extremePoints_paramSet :
    convexHull ℝ ((paramSet κx κy).extremePoints ℝ) = paramSet κx κy := by
  classical rw [extremePoints_paramSet, convexHull_range_paramExtremePt]

end ExtremePointsClassical

/-! ### 3. Marginal block matrix and convex decomposition over extreme points -/

section MarginalBlockMatrix
variable {κx κy ιx ιy : Type*}

/-- Block-diagonal marginal generator matrix
$\mathbf{M} = \mathrm{diag}([\boldsymbol{\mu}_1 \mid \dots \mid \boldsymbol{\mu}_{K_x}],\,
[\boldsymbol{\nu}_1 \mid \dots \mid \boldsymbol{\nu}_{K_y}])$ mapping a parameter vector
$\boldsymbol{\alpha} \in \mathbb{R}^{K_x + K_y}$ to
$(\boldsymbol{\mu}(\boldsymbol{\alpha}), \boldsymbol{\nu}(\boldsymbol{\alpha}))$. -/
def marginalBlockMatrix (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) : Matrix (ιx ⊕ ιy) (κx ⊕ κy) ℝ :=
  Matrix.fromBlocks (Matrix.of fun i k ↦ μ k i) 0 0 (Matrix.of fun j l ↦ ν l j)
theorem marginalBlockMatrix_def (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) :
    marginalBlockMatrix μ ν =
      Matrix.fromBlocks (Matrix.of fun i k ↦ μ k i) 0 0 (Matrix.of fun j l ↦ ν l j) := rfl
@[simp, grind =] theorem marginalBlockMatrix_inl_inl (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (i : ιx) (k : κx) : marginalBlockMatrix μ ν (.inl i) (.inl k) = μ k i := rfl
@[simp, grind =] theorem marginalBlockMatrix_inl_inr (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (i : ιx) (l : κy) : marginalBlockMatrix μ ν (.inl i) (.inr l) = 0 := rfl
@[simp, grind =] theorem marginalBlockMatrix_inr_inl (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (j : ιy) (k : κx) : marginalBlockMatrix μ ν (.inr j) (.inl k) = 0 := rfl
@[simp, grind =] theorem marginalBlockMatrix_inr_inr (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (j : ιy) (l : κy) : marginalBlockMatrix μ ν (.inr j) (.inr l) = ν l j := rfl

end MarginalBlockMatrix

section MarginalComponents

/-- Finite linear combination preservation for `paramSource`. -/
theorem paramSource_sum_smul {κx κy ιx ι : Type*} [Fintype κx]
    (μ : κx → ιx → ℝ) (s : Finset ι) (w : ι → ℝ) (f : ι → κx ⊕ κy → ℝ) :
    paramSource μ (∑ a ∈ s, w a • f a) = ∑ a ∈ s, w a • paramSource μ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, paramSource_add, paramSource_smul, ih]
/-- Finite linear combination preservation for `paramTarget`. -/
theorem paramTarget_sum_smul {κx κy ιy ι : Type*} [Fintype κy]
    (ν : κy → ιy → ℝ) (s : Finset ι) (w : ι → ℝ) (f : ι → κx ⊕ κy → ℝ) :
    paramTarget ν (∑ a ∈ s, w a • f a) = ∑ a ∈ s, w a • paramTarget ν (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, paramTarget_add, paramTarget_smul, ih]
/-- Evaluating `paramSource μ` at `paramExtremePt k l` selects the `k`-th source basis vector
`μ k`. -/
@[simp] theorem paramSource_paramExtremePt {κx κy ιx : Type*} [Fintype κx]
    [DecidableEq κx] [DecidableEq κy] (μ : κx → ιx → ℝ) (k : κx) (l : κy) :
    paramSource μ (paramExtremePt k l) = μ k := by ext i; simp [paramSource_apply]
/-- Evaluating `paramTarget ν` at `paramExtremePt k l` selects the `l`-th target basis vector
`ν l`. -/
@[simp] theorem paramTarget_paramExtremePt {κx κy ιy : Type*} [Fintype κy]
    [DecidableEq κx] [DecidableEq κy] (ν : κy → ιy → ℝ) (k : κx) (l : κy) :
    paramTarget ν (paramExtremePt k l) = ν l := by ext j; simp [paramTarget_apply]

end MarginalComponents

section MarginalDecomposition
variable {κx κy ιx ιy : Type*} [Fintype κx] [Fintype κy]

/-- Matrix-vector representation
$(\boldsymbol{\mu}(\boldsymbol{\alpha}), \boldsymbol{\nu}(\boldsymbol{\alpha})) =
\mathbf{M} \boldsymbol{\alpha}$ of the stacked parametrized marginals. -/
theorem paramMarginals_eq_marginalBlockMatrix_mulVec (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) : paramMarginals μ ν α = marginalBlockMatrix μ ν *ᵥ α := by
  ext s
  cases s with
  | inl i =>
    simp only [paramMarginals_apply_inl, paramSource_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, marginalBlockMatrix_inl_inl, marginalBlockMatrix_inl_inr, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  | inr j =>
    simp only [paramMarginals_apply_inr, paramTarget_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, marginalBlockMatrix_inr_inl, marginalBlockMatrix_inr_inr, zero_mul,
      Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Finite linear combination preservation for `paramMarginals`. -/
theorem paramMarginals_sum_smul {ι : Type*} (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (s : Finset ι) (w : ι → ℝ) (f : ι → κx ⊕ κy → ℝ) :
    paramMarginals μ ν (∑ a ∈ s, w a • f a) = ∑ a ∈ s, w a • paramMarginals μ ν (f a) := by
  simp only [paramMarginals_eq_marginalBlockMatrix_mulVec]
  change (marginalBlockMatrix μ ν).mulVecLin (∑ a ∈ s, w a • f a) =
    ∑ a ∈ s, w a • (marginalBlockMatrix μ ν).mulVecLin (f a)
  simp only [map_sum, map_smul]
/-- Evaluating `paramMarginals μ ν` at `paramExtremePt k l` yields `Sum.elim (μ k) (ν l)`. -/
@[simp] theorem paramMarginals_paramExtremePt [DecidableEq κx] [DecidableEq κy]
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (k : κx) (l : κy) :
    paramMarginals μ ν (paramExtremePt k l) = Sum.elim (μ k) (ν l) := by ext s; cases s <;> simp

/-- Product-weight convex decomposition of `paramMarginals μ ν α` over the indexed extreme points
`paramExtremePt p.1 p.2` for `α ∈ paramSet κx κy`. -/
theorem paramMarginals_eq_sum_paramExtremePt [DecidableEq κx] [DecidableEq κy]
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) :
    paramMarginals μ ν α =
      ∑ p : κx × κy,
        (α (.inl p.1) * α (.inr p.2)) • paramMarginals μ ν (paramExtremePt p.1 p.2) := by
  conv_lhs => rw [param_eq_sum_paramExtremePt hα]
  exact paramMarginals_sum_smul μ ν Finset.univ
    (fun p : κx × κy ↦ α (.inl p.1) * α (.inr p.2))
    (fun p : κx × κy ↦ paramExtremePt p.1 p.2)
/-- Decomposition of `paramMarginals μ ν α` along any finite linear decomposition
`α = ∑ e ∈ s, w e • e` (in particular, any extreme-point convex decomposition of `α`). -/
theorem paramMarginals_eq_sum_of_eq_sum (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    {s : Finset (κx ⊕ κy → ℝ)} {w : (κx ⊕ κy → ℝ) → ℝ} {α : κx ⊕ κy → ℝ}
    (hα : α = ∑ e ∈ s, w e • e) :
    paramMarginals μ ν α = ∑ e ∈ s, w e • paramMarginals μ ν e := by
  rw [hα]; exact paramMarginals_sum_smul μ ν s w id

/-- Every parameter `α ∈ paramSet κx κy` admits a finite convex decomposition over the set of
extreme points `(paramSet κx κy).extremePoints ℝ` that simultaneously decomposes
`paramMarginals μ ν α`. -/
theorem exists_convex_combo_extremePoints_paramSet (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) :
    ∃ (s : Finset (κx ⊕ κy → ℝ)) (w : (κx ⊕ κy → ℝ) → ℝ),
      (↑s : Set (κx ⊕ κy → ℝ)) = (paramSet κx κy).extremePoints ℝ ∧
      (∀ e ∈ s, 0 ≤ w e) ∧ ∑ e ∈ s, w e = 1 ∧
      α = ∑ e ∈ s, w e • e ∧
      paramMarginals μ ν α = ∑ e ∈ s, w e • paramMarginals μ ν e := by
  let s : Finset (κx ⊕ κy → ℝ) := finite_extremePoints_paramSet.toFinset
  have hs : (↑s : Set (κx ⊕ κy → ℝ)) = (paramSet κx κy).extremePoints ℝ :=
    finite_extremePoints_paramSet.coe_toFinset
  have hmem : α ∈ convexHull ℝ (s : Set (κx ⊕ κy → ℝ)) := by
    rwa [hs, convexHull_extremePoints_paramSet]
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hmem
  exact ⟨s, w, hs, hw_nn, hw_sum, hw_eq.symm, paramMarginals_eq_sum_of_eq_sum μ ν hw_eq.symm⟩

/-- The convex hull of the image of `(paramSet κx κy).extremePoints ℝ` under `paramMarginals μ ν`
equals the full family of parametrized marginals `paramMarginals μ ν '' paramSet κx κy`. -/
theorem convexHull_image_paramMarginals_extremePoints (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) :
    convexHull ℝ (paramMarginals μ ν '' (paramSet κx κy).extremePoints ℝ) =
      paramMarginals μ ν '' paramSet κx κy := by
  have hlin : paramMarginals μ ν = (marginalBlockMatrix μ ν).mulVecLin :=
    funext (paramMarginals_eq_marginalBlockMatrix_mulVec μ ν)
  rw [hlin, ← LinearMap.image_convexHull, convexHull_extremePoints_paramSet]
/-- The family of parametrized marginals `paramMarginals μ ν '' paramSet κx κy` is a convex
polytope in `ιx ⊕ ιy → ℝ`. -/
theorem isPolytope_image_paramMarginals (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) :
    Convex.IsPolytope (paramMarginals μ ν '' paramSet κx κy) := by
  have hlin : paramMarginals μ ν = (marginalBlockMatrix μ ν).mulVecLin :=
    funext (paramMarginals_eq_marginalBlockMatrix_mulVec μ ν)
  rw [hlin]; exact isPolytope_paramSet.image_linearMap (marginalBlockMatrix μ ν).mulVecLin

end MarginalDecomposition

/-! ### 4. Concrete non-vacuity and interior-versus-extreme benchmark on `Fin 2` and `Fin 3` -/

/-- Non-degenerate benchmark on $K_x = 2, K_y = 3$: `paramSet (Fin 2) (Fin 3)` is a compact convex
polyhedron with exactly $6$ extreme points, `paramExtremePt 0 1` is an extreme point, whereas the
interior parameter $(1/2, 1/2;\, 1/3, 1/3, 1/3)$ belongs to `paramSet (Fin 2) (Fin 3)` but is not
an extreme point. -/
theorem paramSet_extremePoints_fin2_fin3_witness :
    Convex.IsCompactPolyhedron (paramSet (Fin 2) (Fin 3)) ∧
    ((paramSet (Fin 2) (Fin 3)).extremePoints ℝ).ncard = 6 ∧
    paramExtremePt (0 : Fin 2) (1 : Fin 3) ∈ (paramSet (Fin 2) (Fin 3)).extremePoints ℝ ∧
    ∃ α ∈ paramSet (Fin 2) (Fin 3), α ∉ (paramSet (Fin 2) (Fin 3)).extremePoints ℝ := by
  refine ⟨isCompactPolyhedron_paramSet, by norm_num [ncard_extremePoints_paramSet],
    paramExtremePt_mem_extremePoints_paramSet 0 1, ?_⟩
  let α : Fin 2 ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 3)
  have hα : α ∈ paramSet (Fin 2) (Fin 3) := by
    rw [sumElim_mem_paramSet_iff]
    exact ⟨⟨fun _ ↦ by norm_num, by simp⟩, ⟨fun _ ↦ by norm_num, by simp⟩⟩
  refine ⟨α, hα, fun hext ↦ ?_⟩
  rw [extremePoints_paramSet] at hext
  obtain ⟨⟨k, l⟩, hkl⟩ := hext
  have hk := congrFun hkl (.inl k)
  simp only [paramExtremePt_inl, ↓reduceIte, α, Sum.elim_inl] at hk
  norm_num at hk

end Papers.arxiv_2604_09325
