module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Luhao Xue, Xiaoming Yuan, and
   Hangrui Yue, "Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
   Foundations", arXiv:2607.10861, https://arxiv.org/abs/2607.10861. Original paper copyright
   (c) 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_10861.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Feasible Set, Coupled Operators, Riemannian Gradient, and Standing Assumptions

Coupled feasible-set geometry, linear operators (`S_x`, `L_x`, `Λ_x`, `P_x^B`), ambient-induced
Riemannian gradient `grad J^B(x)`, and standing analytic assumptions for Yongcun Song, Luhao Xue,
Xiaoming Yuan, and Hangrui Yue, *Optimization on Affine-Transversal Hilbert Submanifolds: Part I --
Theoretical Foundations* (`arXiv:2607.10861`, `Part_I_Final.tex`).

## Main declarations

- **Feasible set and tangent spaces (§1.1, §3.1)**:
  - `Papers.arxiv_2607_10861.feasibleSet`
  - `Papers.arxiv_2607_10861.feasibleTangent`
  - `Papers.arxiv_2607_10861.isClosed_feasibleTangent`
  - `Papers.arxiv_2607_10861.completeSpace_feasibleTangent`
  - `Papers.arxiv_2607_10861.closedComplemented_feasibleTangent`
  - `Papers.arxiv_2607_10861.topologicalClosure_feasibleTangent`
- **Coupled operators and Riemannian gradient (§3.1, §3.2, §3.3, §4)**:
  - `Papers.arxiv_2607_10861.restrictedTangentOp`
  - `Papers.arxiv_2607_10861.couplingOp`
  - `Papers.arxiv_2607_10861.ambientCorrectionOp`
  - `Papers.arxiv_2607_10861.feasibleProj`
  - `Papers.arxiv_2607_10861.feasibleProj_eq_ambientCorrectionOp_comp`
  - `Papers.arxiv_2607_10861.riemannianGrad`
  - `Papers.arxiv_2607_10861.riemannianGrad_mem`
  - `Papers.arxiv_2607_10861.inner_riemannianGrad_eq`
  - `Papers.arxiv_2607_10861.riemannianGrad_eq_zero_iff`
- **Standing assumptions (§2, §3.1, §5.1, §5.2)**:
  - `Papers.arxiv_2607_10861.IsCouplingInvertible` (Assumption `asmp:Lx invertible`)
  - `Papers.arxiv_2607_10861.IsUniformlyCoercive` (Assumption `asmp:Lx bounded below`)
  - `Papers.arxiv_2607_10861.IsUniformSubmersion` (Definition `def:uniform-submersion`)
  - `Papers.arxiv_2607_10861.IsProjBoundedContinuous` (Assumption `asmp:boundedness of P`)
  - `Papers.arxiv_2607_10861.IsRetractionSecondOrderBounded` (§2)
  - `Papers.arxiv_2607_10861.IsRetractionUniformlyBounded`
    (Assumption `asmp:uniform bound of first second-order derivative of retraction`)

## Source correspondence

- Section 1.1 (`subsec:model`): `feasibleSet`.
- Section 2 (`sec:geometric-prelim`): `IsRetractionSecondOrderBounded`.
- Section 3.1: `feasibleTangent`, `restrictedTangentOp`, `couplingOp`, `IsCouplingInvertible`.
- Section 3.2–3.3: `ambientCorrectionOp`, `feasibleProj`.
- Section 4 & Section 6: `riemannianGrad`.
- Section 5.1–5.2: `IsUniformlyCoercive`, `IsUniformSubmersion`, `IsProjBoundedContinuous`,
  `IsRetractionUniformlyBounded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open scoped InnerProductSpace ContDiff

section CoupledSystem

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The feasible set `M^B = M ∩ {x : E | B.op x = B.rhs}`. -/
def feasibleSet (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y) : Set E :=
  M.carrier ∩ affineSlice B

/-- Defining formula for `feasibleSet`. -/
theorem feasibleSet_def (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y) :
    feasibleSet M B = M.carrier ∩ affineSlice B :=
  rfl

/-- Every point of `feasibleSet M B` belongs to the ambient manifold `M.carrier`. -/
theorem feasibleSet_subset (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y) :
    feasibleSet M B ⊆ M.carrier :=
  Set.inter_subset_left

/-- Every point of `feasibleSet M B` belongs to `affineSlice B`. -/
theorem feasibleSet_subset_affineSlice (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) :
    feasibleSet M B ⊆ affineSlice B :=
  Set.inter_subset_right

/-- Membership characterization for `feasibleSet`. -/
@[simp]
theorem mem_feasibleSet_iff {M : EmbeddedHilbertSubmanifold E} {B : AffineConstraint E Y} {x : E} :
    x ∈ feasibleSet M B ↔ x ∈ M.carrier ∧ B.op x = B.rhs :=
  Iff.rfl

/-- The feasible tangent space `T_x M^B = T_x M ∩ ker(B)` at `x`. -/
def feasibleTangent (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y) (x : E) :
    Submodule ℝ E :=
  M.tangentSpace x ⊓ LinearMap.ker (B.op : E →ₗ[ℝ] Y)

/-- Defining formula for `feasibleTangent`. -/
theorem feasibleTangent_def (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) :
    feasibleTangent M B x = M.tangentSpace x ⊓ LinearMap.ker (B.op : E →ₗ[ℝ] Y) :=
  rfl

/-- Membership characterization for `feasibleTangent`. -/
@[simp]
theorem mem_feasibleTangent_iff {M : EmbeddedHilbertSubmanifold E} {B : AffineConstraint E Y}
    {x v : E} :
    v ∈ feasibleTangent M B x ↔ v ∈ M.tangentSpace x ∧ B.op v = 0 :=
  Iff.rfl

/-- The feasible tangent space is contained in `M.tangentSpace x`. -/
theorem feasibleTangent_le_tangentSpace (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (x : E) :
    feasibleTangent M B x ≤ M.tangentSpace x :=
  inf_le_left

/-- At every point `x ∈ M.carrier`, `feasibleTangent M B x` is closed in `E`. -/
theorem isClosed_feasibleTangent {M : EmbeddedHilbertSubmanifold E} (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ M.carrier) : IsClosed (feasibleTangent M B x : Set E) :=
  (M.isClosed_tangentSpace hx).inter B.isClosed_ker_op

/-- At every point `x ∈ M.carrier`, `feasibleTangent M B x` is a complete subspace of `E`. -/
theorem completeSpace_feasibleTangent {M : EmbeddedHilbertSubmanifold E} (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ M.carrier) : CompleteSpace (feasibleTangent M B x) :=
  (isClosed_feasibleTangent B hx).completeSpace_coe

/-- At every point `x ∈ M.carrier`, `feasibleTangent M B x` is topologically complemented in
`E`. -/
theorem closedComplemented_feasibleTangent {M : EmbeddedHilbertSubmanifold E}
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) :
    (feasibleTangent M B x).ClosedComplemented := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx
  exact (feasibleTangent M B x).isTopCompl_orthogonal.closedComplemented

/-- At every point `x ∈ M.carrier`, the topological closure of `feasibleTangent M B x` equals
`feasibleTangent M B x`. -/
theorem topologicalClosure_feasibleTangent {M : EmbeddedHilbertSubmanifold E}
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) :
    (feasibleTangent M B x).topologicalClosure = feasibleTangent M B x :=
  (isClosed_feasibleTangent B hx).submodule_topologicalClosure_eq

/-- The restricted tangent map `S_x = B|_{T_x M}` from `(M.tangentSpace x).topologicalClosure`
to `Y`. -/
noncomputable def restrictedTangentOp (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (x : E) : (M.tangentSpace x).topologicalClosure →L[ℝ] Y :=
  B.op.comp (M.tangentSpace x).topologicalClosure.subtypeL

/-- Defining formula for `restrictedTangentOp`. -/
theorem restrictedTangentOp_def (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) :
    restrictedTangentOp M B x = B.op.comp (M.tangentSpace x).topologicalClosure.subtypeL :=
  rfl

/-- Evaluation of `restrictedTangentOp`. -/
@[simp]
theorem restrictedTangentOp_apply (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) (v : (M.tangentSpace x).topologicalClosure) :
    restrictedTangentOp M B x v = B.op (v : E) :=
  rfl

/-- The coupling operator `L_x = B P_x B^* : Y →L[ℝ] Y`. -/
noncomputable def couplingOp {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) : Y →L[ℝ] Y :=
  B.op.comp ((P.proj x).comp B.op.adjoint)

/-- Defining formula for `couplingOp`. -/
theorem couplingOp_def {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) :
    couplingOp P B x = B.op.comp ((P.proj x).comp B.op.adjoint) :=
  rfl

/-- Evaluation of `couplingOp`. -/
@[simp]
theorem couplingOp_apply {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) (δ : Y) :
    couplingOp P B x δ = B.op (P.proj x (B.op.adjoint δ)) :=
  rfl

/-- The ambient correction operator `Λ_x = Id_E - P_x B^* L_x⁻¹ B : E →L[ℝ] E` appearing in the
second-order expansion of the implicit retraction `R_x^B`. -/
noncomputable def ambientCorrectionOp {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    (P.proj x).comp (B.op.adjoint.comp ((couplingOp P B x).inverse.comp B.op))

/-- Defining formula for `ambientCorrectionOp`. -/
theorem ambientCorrectionOp_def {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) :
    ambientCorrectionOp P B x =
      ContinuousLinearMap.id ℝ E -
        (P.proj x).comp (B.op.adjoint.comp ((couplingOp P B x).inverse.comp B.op)) :=
  rfl

/-- Evaluation of `ambientCorrectionOp`. -/
@[simp]
theorem ambientCorrectionOp_apply {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x u : E) :
    ambientCorrectionOp P B x u =
      u - P.proj x (B.op.adjoint ((couplingOp P B x).inverse (B.op u))) :=
  rfl

/-- The feasible tangent projection `P_x^B = P_x - P_x B^* L_x⁻¹ B P_x : E →L[ℝ] E`. -/
noncomputable def feasibleProj {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) : E →L[ℝ] E :=
  P.proj x -
    (P.proj x).comp (B.op.adjoint.comp ((couplingOp P B x).inverse.comp (B.op.comp (P.proj x))))

/-- Defining formula for `feasibleProj`. -/
theorem feasibleProj_def {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) :
    feasibleProj P B x =
      P.proj x -
        (P.proj x).comp
          (B.op.adjoint.comp ((couplingOp P B x).inverse.comp (B.op.comp (P.proj x)))) :=
  rfl

/-- Evaluation of `feasibleProj`. -/
@[simp]
theorem feasibleProj_apply {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x u : E) :
    feasibleProj P B x u =
      P.proj x u - P.proj x (B.op.adjoint ((couplingOp P B x).inverse (B.op (P.proj x u)))) :=
  rfl

/-- Factorization of `feasibleProj` through `ambientCorrectionOp` and `P.proj x`. -/
theorem feasibleProj_eq_ambientCorrectionOp_comp {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (x : E) :
    feasibleProj P B x = (ambientCorrectionOp P B x).comp (P.proj x) := by
  ext u
  simp

/-- The ambient-induced Riemannian gradient `grad J^B(x)` of `J` on `M^B`, given by the
orthogonal projection of `gradient J.val x` onto `(feasibleTangent M B x).topologicalClosure`. -/
noncomputable def riemannianGrad (J : CoerciveObjective E) (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (x : E) : E :=
  (feasibleTangent M B x).topologicalClosure.starProjection (gradient J.val x)

/-- Defining formula for `riemannianGrad`. -/
theorem riemannianGrad_def (J : CoerciveObjective E) (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (x : E) :
    riemannianGrad J M B x =
      (feasibleTangent M B x).topologicalClosure.starProjection (gradient J.val x) :=
  rfl

/-- At `x ∈ M.carrier`, `riemannianGrad J M B x` belongs to `feasibleTangent M B x`. -/
theorem riemannianGrad_mem {J : CoerciveObjective E} {M : EmbeddedHilbertSubmanifold E}
    {B : AffineConstraint E Y} {x : E} (hx : x ∈ M.carrier) :
    riemannianGrad J M B x ∈ feasibleTangent M B x :=
  (topologicalClosure_feasibleTangent B hx).le (Submodule.starProjection_apply_mem _ _)

/-- Defining Riesz inner-product identity for `riemannianGrad` on `feasibleTangent M B x`. -/
theorem inner_riemannianGrad_eq {J : CoerciveObjective E} {M : EmbeddedHilbertSubmanifold E}
    {B : AffineConstraint E Y} {x v : E} (hv : v ∈ feasibleTangent M B x) :
    ⟪riemannianGrad J M B x, v⟫_ℝ = ⟪gradient J.val x, v⟫_ℝ := by
  have hv' : v ∈ (feasibleTangent M B x).topologicalClosure :=
    Submodule.le_topologicalClosure _ hv
  have hzero :
      ⟪gradient J.val x - riemannianGrad J M B x, v⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ hv'
  rw [inner_sub_left, sub_eq_zero] at hzero
  exact hzero.symm

/-- Vanishing of `riemannianGrad J M B x` characterizes first-order stationarity along
`feasibleTangent M B x`. -/
theorem riemannianGrad_eq_zero_iff {J : CoerciveObjective E} {M : EmbeddedHilbertSubmanifold E}
    {B : AffineConstraint E Y} {x : E} (hx : x ∈ M.carrier) :
    riemannianGrad J M B x = 0 ↔ ∀ v ∈ feasibleTangent M B x, ⟪gradient J.val x, v⟫_ℝ = 0 := by
  constructor
  · intro h v hv
    rw [← inner_riemannianGrad_eq hv, h, inner_zero_left]
  · intro h
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    rw [inner_riemannianGrad_eq (riemannianGrad_mem hx)]
    exact h _ (riemannianGrad_mem hx)

end CoupledSystem

section Assumptions

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Assumption 3.1 (`asmp:Lx invertible`): for every feasible point `x ∈ feasibleSet M B`, the
coupling operator `L_x = B P_x B^* : Y →L[ℝ] Y` is boundedly invertible. -/
def IsCouplingInvertible {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) : Prop :=
  ∀ x ∈ feasibleSet M B, (couplingOp P B x).IsInvertible

/-- Unfolding lemma for `IsCouplingInvertible`. -/
theorem isCouplingInvertible_def {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) :
    IsCouplingInvertible P B ↔ ∀ x ∈ feasibleSet M B, (couplingOp P B x).IsInvertible :=
  Iff.rfl

/-- Assumption 5.1 (`asmp:Lx bounded below`): for every bounded subset `S ⊆ feasibleSet M B`, the
coupling operators `L_x` are uniformly coercive on `S`. -/
def IsUniformlyCoercive {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) : Prop :=
  ∀ S : Set E, S ⊆ feasibleSet M B → Bornology.IsBounded S →
    ∃ C > 0, ∀ x ∈ S, ∀ δ : Y, C * ‖δ‖ ^ 2 ≤ ⟪couplingOp P B x δ, δ⟫_ℝ

/-- Unfolding lemma for `IsUniformlyCoercive`. -/
theorem isUniformlyCoercive_def {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) :
    IsUniformlyCoercive P B ↔
      ∀ S : Set E, S ⊆ feasibleSet M B → Bornology.IsBounded S →
        ∃ C > 0, ∀ x ∈ S, ∀ δ : Y, C * ‖δ‖ ^ 2 ≤ ⟪couplingOp P B x δ, δ⟫_ℝ :=
  Iff.rfl

/-- Definition 5.1 (`def:uniform-submersion`): `B|_M` is a uniform submersion on `S` if the
adjoints `(restrictedTangentOp M B x).adjoint` satisfy a uniform lower bound `γ ‖δ‖ ≤ ‖S_x^* δ‖`
for all `x ∈ S` and `δ : Y`. -/
def IsUniformSubmersion (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (S : Set E) : Prop :=
  ∃ γ > 0, ∀ x ∈ S, ∀ δ : Y, γ * ‖δ‖ ≤ ‖(restrictedTangentOp M B x).adjoint δ‖

/-- Unfolding lemma for `IsUniformSubmersion`. -/
theorem isUniformSubmersion_def (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (S : Set E) :
    IsUniformSubmersion M B S ↔
      ∃ γ > 0, ∀ x ∈ S, ∀ δ : Y, γ * ‖δ‖ ≤ ‖(restrictedTangentOp M B x).adjoint δ‖ :=
  Iff.rfl

/-- Assumption 5.2 (`asmp:boundedness of P`): the projection field `x ↦ P.proj x` maps bounded
subsets of `M.carrier` to bounded subsets of `E →L[ℝ] E` and is continuous on `M.carrier` in the
operator norm. -/
def IsProjBoundedContinuous {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M) :
    Prop :=
  (∀ S : Set E, S ⊆ M.carrier → Bornology.IsBounded S → Bornology.IsBounded (P.proj '' S)) ∧
    ContinuousOn P.proj M.carrier

/-- Unfolding lemma for `IsProjBoundedContinuous`. -/
theorem isProjBoundedContinuous_def {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) :
    IsProjBoundedContinuous P ↔
      (∀ S : Set E, S ⊆ M.carrier → Bornology.IsBounded S → Bornology.IsBounded (P.proj '' S)) ∧
        ContinuousOn P.proj M.carrier :=
  Iff.rfl

/-- Under `IsProjBoundedContinuous P`, every bounded subset `S ⊆ M.carrier` admits a positive
uniform operator-norm bound on `P.proj x`. -/
theorem IsProjBoundedContinuous.exists_opNorm_le {M : EmbeddedHilbertSubmanifold E}
    {P : SubmanifoldProjection M} (hP : IsProjBoundedContinuous P) {S : Set E}
    (hSM : S ⊆ M.carrier) (hSb : Bornology.IsBounded S) :
    ∃ K > 0, ∀ x ∈ S, ‖P.proj x‖ ≤ K := by
  obtain ⟨r, hr⟩ := (hP.1 S hSM hSb).subset_closedBall 0
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1), fun x hx ↦ ?_⟩
  have hmem := hr (Set.mem_image_of_mem P.proj hx)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left r 1)

/-- Standing boundedness assumption on the retraction second-order form `ℓ_x` (§2): on every
bounded subset `S ⊆ M.carrier`, `x ↦ R.tangentSecondOrderOp x` is bounded in operator norm. -/
def IsRetractionSecondOrderBounded {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) :
    Prop :=
  ∀ S : Set E, S ⊆ M.carrier → Bornology.IsBounded S →
    Bornology.IsBounded (R.tangentSecondOrderOp '' S)

/-- Unfolding lemma for `IsRetractionSecondOrderBounded`. -/
theorem isRetractionSecondOrderBounded_def {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) :
    IsRetractionSecondOrderBounded R ↔
      ∀ S : Set E, S ⊆ M.carrier → Bornology.IsBounded S →
        Bornology.IsBounded (R.tangentSecondOrderOp '' S) :=
  Iff.rfl

/-- Under `IsRetractionSecondOrderBounded R`, every bounded subset `S ⊆ M.carrier` admits a
positive uniform operator-norm bound on `R.tangentSecondOrderOp x`. -/
theorem IsRetractionSecondOrderBounded.exists_opNorm_le {M : EmbeddedHilbertSubmanifold E}
    {R : GlobalRetraction M} (hR : IsRetractionSecondOrderBounded R) {S : Set E}
    (hSM : S ⊆ M.carrier) (hSb : Bornology.IsBounded S) :
    ∃ C > 0, ∀ x ∈ S, ‖R.tangentSecondOrderOp x‖ ≤ C := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp (hR S hSM hSb)
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1), fun x hx ↦ ?_⟩
  exact (hr _ (Set.mem_image_of_mem R.tangentSecondOrderOp hx)).trans (le_max_left r 1)

/-- Assumption 5.3 (`asmp:uniform bound of first second-order derivative of retraction`): on every
bounded subset `S ⊆ M.carrier`, there exist `σ > 0`, `K₁ > 0`, and `K₂ > 0` such that the first-
and second-order tangent derivatives of `R.retract x` are bounded by `K₁` and `K₂` for all
`x ∈ S` and `u ∈ M.tangentSpace x` with `‖u‖ ≤ σ`. -/
def IsRetractionUniformlyBounded {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) :
    Prop :=
  ∀ S : Set E, S ⊆ M.carrier → Bornology.IsBounded S →
    ∃ σ > 0, ∃ K₁ > 0, ∃ K₂ > 0,
      ∀ x ∈ S, ∀ u ∈ M.tangentSpace x, ‖u‖ ≤ σ →
        ‖(fderiv ℝ (R.retract x) u).comp
          (M.tangentSpace x).topologicalClosure.starProjection‖ ≤ K₁ ∧
        ‖(fderiv ℝ (fderiv ℝ (R.retract x)) u).bilinearComp
          (M.tangentSpace x).topologicalClosure.starProjection
          (M.tangentSpace x).topologicalClosure.starProjection‖ ≤ K₂

/-- Pointwise tangent-space characterization of `IsRetractionUniformlyBounded`. -/
theorem isRetractionUniformlyBounded_iff {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) :
    IsRetractionUniformlyBounded R ↔
      ∀ S : Set E, S ⊆ M.carrier → Bornology.IsBounded S →
        ∃ σ > 0, ∃ K₁ > 0, ∃ K₂ > 0,
          ∀ x ∈ S, ∀ u ∈ M.tangentSpace x, ‖u‖ ≤ σ →
            (∀ v ∈ M.tangentSpace x, ‖fderiv ℝ (R.retract x) u v‖ ≤ K₁ * ‖v‖) ∧
            (∀ v ∈ M.tangentSpace x, ∀ w ∈ M.tangentSpace x,
              ‖fderiv ℝ (fderiv ℝ (R.retract x)) u v w‖ ≤ K₂ * ‖v‖ * ‖w‖) := by
  constructor
  · intro h S hSM hSb
    obtain ⟨σ, hσ, K₁, hK₁, K₂, hK₂, hbound⟩ := h S hSM hSb
    refine ⟨σ, hσ, K₁, hK₁, K₂, hK₂, fun x hx u hu hnorm ↦ ?_⟩
    obtain ⟨hb₁, hb₂⟩ := hbound x hx u hu hnorm
    refine ⟨fun v hv ↦ ?_, fun v hv w hw ↦ ?_⟩
    · have hv' : (M.tangentSpace x).topologicalClosure.starProjection v = v :=
        Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hv)
      calc
        ‖fderiv ℝ (R.retract x) u v‖
          = ‖((fderiv ℝ (R.retract x) u).comp
              (M.tangentSpace x).topologicalClosure.starProjection) v‖ := by
            simp [hv']
        _ ≤ ‖(fderiv ℝ (R.retract x) u).comp
              (M.tangentSpace x).topologicalClosure.starProjection‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
        _ ≤ K₁ * ‖v‖ := by gcongr
    · have hv' : (M.tangentSpace x).topologicalClosure.starProjection v = v :=
        Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hv)
      have hw' : (M.tangentSpace x).topologicalClosure.starProjection w = w :=
        Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hw)
      calc
        ‖fderiv ℝ (fderiv ℝ (R.retract x)) u v w‖
          = ‖((fderiv ℝ (fderiv ℝ (R.retract x)) u).bilinearComp
              (M.tangentSpace x).topologicalClosure.starProjection
              (M.tangentSpace x).topologicalClosure.starProjection) v w‖ := by
            simp [hv', hw']
        _ ≤ ‖(fderiv ℝ (fderiv ℝ (R.retract x)) u).bilinearComp
              (M.tangentSpace x).topologicalClosure.starProjection
              (M.tangentSpace x).topologicalClosure.starProjection‖ * ‖v‖ * ‖w‖ :=
            ContinuousLinearMap.le_opNorm₂ _ v w
        _ ≤ K₂ * ‖v‖ * ‖w‖ := by gcongr
  · intro h S hSM hSb
    obtain ⟨σ, hσ, K₁, hK₁, K₂, hK₂, hbound⟩ := h S hSM hSb
    refine ⟨σ, hσ, K₁, hK₁, K₂, hK₂, fun x hx u hu hnorm ↦ ?_⟩
    have hxM : x ∈ M.carrier := hSM hx
    obtain ⟨hb₁, hb₂⟩ := hbound x hx u hu hnorm
    refine ⟨?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ hK₁.le fun v ↦ ?_
      have hv : (M.tangentSpace x).topologicalClosure.starProjection v ∈ M.tangentSpace x :=
        (M.topologicalClosure_tangentSpace hxM).le (Submodule.starProjection_apply_mem _ v)
      calc
        ‖((fderiv ℝ (R.retract x) u).comp
            (M.tangentSpace x).topologicalClosure.starProjection) v‖
          ≤ K₁ * ‖(M.tangentSpace x).topologicalClosure.starProjection v‖ := hb₁ _ hv
        _ ≤ K₁ * ‖v‖ := by
          gcongr
          exact Submodule.norm_starProjection_apply_le _ v
    · refine ContinuousLinearMap.opNorm_le_bound₂ _ hK₂.le fun v w ↦ ?_
      have hv : (M.tangentSpace x).topologicalClosure.starProjection v ∈ M.tangentSpace x :=
        (M.topologicalClosure_tangentSpace hxM).le (Submodule.starProjection_apply_mem _ v)
      have hw : (M.tangentSpace x).topologicalClosure.starProjection w ∈ M.tangentSpace x :=
        (M.topologicalClosure_tangentSpace hxM).le (Submodule.starProjection_apply_mem _ w)
      calc
        ‖((fderiv ℝ (fderiv ℝ (R.retract x)) u).bilinearComp
            (M.tangentSpace x).topologicalClosure.starProjection
            (M.tangentSpace x).topologicalClosure.starProjection) v w‖
          ≤ K₂ * ‖(M.tangentSpace x).topologicalClosure.starProjection v‖ *
              ‖(M.tangentSpace x).topologicalClosure.starProjection w‖ := hb₂ _ hv _ hw
        _ ≤ K₂ * ‖v‖ * ‖w‖ := by
          gcongr
          · exact Submodule.norm_starProjection_apply_le _ v
          · exact Submodule.norm_starProjection_apply_le _ w

end Assumptions

end Papers.arxiv_2607_10861
