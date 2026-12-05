module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicTriangle
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2610_25745.Surface

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Piecewise Hyperbolic Surface Metrics, Conformal Scaling, and Flow Operators

Defines piecewise hyperbolic (PH) metrics on triangulated surfaces (`IsPHMetric`), hyperbolic
vertex scalings (`hyperConformalScale`, `IsHyperDiscretelyConformal`), hyperbolic interior angles
(`hyperTriAngle`), hyperbolic areas (`hyperTriArea`), hyperbolic combinatorial curvature
(`hyperCurvature`), $\epsilon$-uniform nondegeneracy (`IsPHUniformlyNondegenerate`), the exact
bridge to `DiscreteConformal.hyperAngle` via `hvsη`, the hyperbolic sine-squared edge bound
`cosh_le_two_div_sin_sq_of_angles_ge`, and the Calabi flow weights `hyperEdgeWeightB`,
`hyperAreaWeightA`, and `hyperCurvatureFlowRHS`.

## Main declarations

- `Papers.arxiv_2610_25745.IsPHMetric`, `Papers.arxiv_2610_25745.hyperConformalScale`,
  `Papers.arxiv_2610_25745.IsHyperDiscretelyConformal`,
  `Papers.arxiv_2610_25745.hyperTriCosAngle`, `Papers.arxiv_2610_25745.hyperTriAngle`,
  `Papers.arxiv_2610_25745.hyperTriArea`, `Papers.arxiv_2610_25745.hyperCurvature`,
  `Papers.arxiv_2610_25745.IsPHUniformlyNondegenerate`.
- `Papers.arxiv_2610_25745.hvsη`, `Papers.arxiv_2610_25745.hvsη_def`,
  `Papers.arxiv_2610_25745.IsHyperStarAdmissible`,
  `Papers.arxiv_2610_25745.isHyperTriAdmissible_vertexScaling_iff`,
  `Papers.arxiv_2610_25745.hyperTriAngle_conformalScale_eq_hyperAngle`,
  `Papers.arxiv_2610_25745.cosh_le_two_div_sin_sq_of_angles_ge`.
- `Papers.arxiv_2610_25745.hyperHalfAngleDiff`,
  `Papers.arxiv_2610_25745.abs_tan_hyperHalfAngleDiff_le_cot`,
  `Papers.arxiv_2610_25745.hyperEdgeWeightB`,
  `Papers.arxiv_2610_25745.hyperAreaWeightA`,
  `Papers.arxiv_2610_25745.hyperCurvatureFlowRHS`.

## Source correspondence

Corresponds to Section 1.2 (`Def: vertex_scaling` (b), $\epsilon$-uniform nondegeneracy, curvature)
and the hyperbolic definitions and notation at the beginning of Section 3.1 of Yuerong Bian and
Xu Xu, *Combinatorial Calabi Flows on Infinitely Triangulated Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex Set

/-! ### 1. Piecewise Hyperbolic Metrics, Vertex Scaling, Angles, and Curvature -/

section HyperbolicSurfaceDefs

variable {V : Type*}

/-- A piecewise hyperbolic (PH) metric `d : V → V → ℝ` on `T` is symmetric, strictly positive on
$1$-skeleton edges, and satisfies strict triangle inequalities on every triangle of `T`. -/
def IsPHMetric (T : AbstractSimplicialComplex V) (d : V → V → ℝ) : Prop :=
  (∀ i j : V, d i j = d j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < d i j) ∧
    (∀ i j k : V, IsTriangle T i j k → d j k < d i j + d i k)

theorem isPHMetric_def (T : AbstractSimplicialComplex V) (d : V → V → ℝ) :
    IsPHMetric T d = ((∀ i j : V, d i j = d j i) ∧
      (∀ i j : V, T.oneSkeleton.Adj i j → 0 < d i j) ∧
      (∀ i j k : V, IsTriangle T i j k → d j k < d i j + d i k)) := by rfl

@[simp, grind =]
theorem isPHMetric_iff {T : AbstractSimplicialComplex V} {d : V → V → ℝ} :
    IsPHMetric T d ↔ (∀ i j : V, d i j = d j i) ∧
      (∀ i j : V, T.oneSkeleton.Adj i j → 0 < d i j) ∧
      (∀ i j k : V, IsTriangle T i j k → d j k < d i j + d i k) := Iff.rfl

theorem IsPHMetric.symm {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) (i j : V) : d i j = d j i := hd.1 i j

theorem IsPHMetric.pos_of_adj {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j : V} (h : T.oneSkeleton.Adj i j) : 0 < d i j := hd.2.1 i j h

theorem IsPHMetric.triangle_ineq {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (h : IsTriangle T i j k) : d j k < d i j + d i k :=
  hd.2.2 i j k h

theorem IsPHMetric.pos_12 {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (h : IsTriangle T i j k) : 0 < d i j :=
  hd.pos_of_adj h.adj_12

theorem IsPHMetric.pos_13 {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (h : IsTriangle T i j k) : 0 < d i k :=
  hd.pos_of_adj h.adj_13

theorem IsPHMetric.pos_23 {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (h : IsTriangle T i j k) : 0 < d j k :=
  hd.pos_of_adj h.adj_23

/-- Hyperbolic vertex scaling `(u * d)(i, j)` satisfying
`sinh((u * d)(i, j) / 2) = exp((u i + u j) / 2) * sinh(d(i, j) / 2)`. -/
noncomputable def hyperConformalScale (u : V → ℝ) (d : V → V → ℝ) (i j : V) : ℝ :=
  2 * Real.arsinh (Real.exp ((u i + u j) / 2) * Real.sinh (d i j / 2))

theorem hyperConformalScale_def (u : V → ℝ) (d : V → V → ℝ) :
    hyperConformalScale u d = fun i j ↦
      2 * Real.arsinh (Real.exp ((u i + u j) / 2) * Real.sinh (d i j / 2)) := by rfl

@[simp, grind =]
theorem hyperConformalScale_apply (u : V → ℝ) (d : V → V → ℝ) (i j : V) :
    hyperConformalScale u d i j =
      2 * Real.arsinh (Real.exp ((u i + u j) / 2) * Real.sinh (d i j / 2)) := by rfl

@[simp]
theorem hyperConformalScale_zero (d : V → V → ℝ) : hyperConformalScale 0 d = d := by
  ext i j
  rw [hyperConformalScale_apply, Pi.zero_apply, Pi.zero_apply, zero_add, zero_div, Real.exp_zero,
    one_mul, Real.arsinh_sinh]
  ring

/-- Hyperbolic conformal scaling composition law `(u + v) * d = u * (v * d)`. -/
theorem hyperConformalScale_hyperConformalScale (u v : V → ℝ) (d : V → V → ℝ) :
    hyperConformalScale u (hyperConformalScale v d) = hyperConformalScale (u + v) d := by
  ext i j
  rw [hyperConformalScale_apply, hyperConformalScale_apply, hyperConformalScale_apply,
    Pi.add_apply, Pi.add_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh,
    show (u i + v i + (u j + v j)) / 2 = (u i + u j) / 2 + (v i + v j) / 2 by ring,
    Real.exp_add, mul_assoc]

theorem sinh_half_hyperConformalScale (u : V → ℝ) (d : V → V → ℝ) (i j : V) :
    Real.sinh (hyperConformalScale u d i j / 2) =
      Real.exp ((u i + u j) / 2) * Real.sinh (d i j / 2) := by
  rw [hyperConformalScale_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

theorem hyperConformalScale_eq_iff_sinh_half_eq {u : V → ℝ} {d d' : V → V → ℝ} {i j : V} :
    d' i j = hyperConformalScale u d i j ↔
      Real.sinh (d' i j / 2) = Real.exp ((u i + u j) / 2) * Real.sinh (d i j / 2) := by
  constructor
  · intro h; rw [h, sinh_half_hyperConformalScale]
  · intro h
    rw [hyperConformalScale_apply, ← h, Real.arsinh_sinh]
    ring

theorem cosh_hyperConformalScale (u : V → ℝ) (d : V → V → ℝ) (i j : V) :
    Real.cosh (hyperConformalScale u d i j) =
      1 + 2 * Real.sinh (d i j / 2) ^ 2 * Real.exp (u i + u j) := by
  have h2 := Real.cosh_two_mul (hyperConformalScale u d i j / 2)
  rw [show 2 * (hyperConformalScale u d i j / 2) = hyperConformalScale u d i j by ring] at h2
  rw [h2, Real.cosh_sq, sinh_half_hyperConformalScale]
  have hexp : Real.exp ((u i + u j) / 2) ^ 2 = Real.exp (u i + u j) := by
    rw [sq, ← Real.exp_add, add_halves]
  nlinarith

theorem hyperConformalScale_symm {d : V → V → ℝ} (hd : ∀ i j, d i j = d j i)
    (u : V → ℝ) (i j : V) :
    hyperConformalScale u d i j = hyperConformalScale u d j i := by
  rw [hyperConformalScale_apply, hyperConformalScale_apply, add_comm (u i), hd i j]

theorem hyperConformalScale_pos_iff {u : V → ℝ} {d : V → V → ℝ} {i j : V} :
    0 < hyperConformalScale u d i j ↔ 0 < d i j := by
  rw [hyperConformalScale_apply, mul_pos_iff_of_pos_left two_pos, Real.arsinh_pos_iff,
    mul_pos_iff_of_pos_left (Real.exp_pos _), Real.sinh_pos_iff, div_pos_iff_of_pos_right two_pos]

/-- Two PH metrics `d` and `d'` on `T` are hyperbolic vertex scalings of each other if there
exists `u : V → ℝ` such that `d' i j = hyperConformalScale u d i j` on every $1$-skeleton edge
`{i, j}`. -/
def IsHyperDiscretelyConformal (T : AbstractSimplicialComplex V) (d d' : V → V → ℝ) : Prop :=
  ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j → d' i j = hyperConformalScale u d i j

theorem isHyperDiscretelyConformal_def (T : AbstractSimplicialComplex V) (d d' : V → V → ℝ) :
    IsHyperDiscretelyConformal T d d' =
      (∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j →
        d' i j = hyperConformalScale u d i j) := by rfl

@[simp, grind =]
theorem isHyperDiscretelyConformal_iff {T : AbstractSimplicialComplex V} {d d' : V → V → ℝ} :
    IsHyperDiscretelyConformal T d d' ↔
      ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j →
        d' i j = hyperConformalScale u d i j := Iff.rfl

theorem IsHyperDiscretelyConformal.refl (T : AbstractSimplicialComplex V) (d : V → V → ℝ) :
    IsHyperDiscretelyConformal T d d :=
  ⟨0, fun _ _ _ ↦ by rw [hyperConformalScale_zero]⟩

theorem IsHyperDiscretelyConformal.symm {T : AbstractSimplicialComplex V} {d d' : V → V → ℝ}
    (h : IsHyperDiscretelyConformal T d d') : IsHyperDiscretelyConformal T d' d := by
  obtain ⟨u, hu⟩ := h
  refine ⟨-u, fun i j hij ↦ ?_⟩
  rw [hyperConformalScale_apply, hu i j hij, sinh_half_hyperConformalScale, Pi.neg_apply,
    Pi.neg_apply, ← mul_assoc, ← Real.exp_add,
    show (-u i + -u j) / 2 + (u i + u j) / 2 = 0 by ring, Real.exp_zero, one_mul,
    Real.arsinh_sinh]
  ring

theorem IsHyperDiscretelyConformal.trans {T : AbstractSimplicialComplex V} {d₁ d₂ d₃ : V → V → ℝ}
    (h12 : IsHyperDiscretelyConformal T d₁ d₂) (h23 : IsHyperDiscretelyConformal T d₂ d₃) :
    IsHyperDiscretelyConformal T d₁ d₃ := by
  obtain ⟨u, hu⟩ := h12
  obtain ⟨v, hv⟩ := h23
  refine ⟨v + u, fun i j hij ↦ ?_⟩
  rw [hv i j hij, hyperConformalScale_apply, hyperConformalScale_apply, Pi.add_apply, Pi.add_apply,
    show (v i + u i + (v j + u j)) / 2 = (v i + v j) / 2 + (u i + u j) / 2 by ring,
    Real.exp_add, mul_assoc, ← sinh_half_hyperConformalScale u d₁ i j, ← hu i j hij]

/-- Hyperbolic cosine-law ratio at vertex `i` opposite edge `{j, k}`. -/
noncomputable def hyperTriCosAngle (d : V → V → ℝ) (i j k : V) : ℝ :=
  (Real.cosh (d i j) * Real.cosh (d i k) - Real.cosh (d j k)) /
    (Real.sinh (d i j) * Real.sinh (d i k))

theorem hyperTriCosAngle_def (d : V → V → ℝ) (i j k : V) :
    hyperTriCosAngle d i j k =
      (Real.cosh (d i j) * Real.cosh (d i k) - Real.cosh (d j k)) /
        (Real.sinh (d i j) * Real.sinh (d i k)) := by rfl

theorem hyperTriCosAngle_swap {d : V → V → ℝ} {i j k : V} (hjk : d j k = d k j) :
    hyperTriCosAngle d i j k = hyperTriCosAngle d i k j := by
  rw [hyperTriCosAngle_def, hyperTriCosAngle_def, hjk]; ring

/-- Interior angle $\theta_i^{jk} \in (0, \pi)$ at vertex `i` of a hyperbolic triangle
`{i, j, k}`. -/
noncomputable def hyperTriAngle (d : V → V → ℝ) (i j k : V) : ℝ :=
  Real.arccos (hyperTriCosAngle d i j k)

theorem hyperTriAngle_def (d : V → V → ℝ) (i j k : V) :
    hyperTriAngle d i j k = Real.arccos (hyperTriCosAngle d i j k) := by rfl

theorem hyperTriAngle_swap {d : V → V → ℝ} {i j k : V} (hjk : d j k = d k j) :
    hyperTriAngle d i j k = hyperTriAngle d i k j := by
  rw [hyperTriAngle_def, hyperTriAngle_def, hyperTriCosAngle_swap hjk]

/-- Gauss–Bonnet hyperbolic area
$\mathrm{Area}(\triangle ijk) = \pi - \theta_i - \theta_j - \theta_k$. -/
noncomputable def hyperTriArea (d : V → V → ℝ) (i j k : V) : ℝ :=
  Real.pi - (hyperTriAngle d i j k + hyperTriAngle d j k i + hyperTriAngle d k i j)

theorem hyperTriArea_def (d : V → V → ℝ) (i j k : V) :
    hyperTriArea d i j k =
      Real.pi - (hyperTriAngle d i j k + hyperTriAngle d j k i + hyperTriAngle d k i j) := by rfl

/-- Combinatorial curvature at vertex `i` for a PH metric `d`:
`K_i = 2π - (1/2) * ∑_{(j, k)} θ_i^{jk}` over oriented pairs `(j, k)` with `IsTriangle T i j k`. -/
noncomputable def hyperCurvature (T : AbstractSimplicialComplex V) (d : V → V → ℝ) (i : V) : ℝ :=
  2 * Real.pi - (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
    hyperTriAngle d i p.1.1 p.1.2

theorem hyperCurvature_def (T : AbstractSimplicialComplex V) (d : V → V → ℝ) (i : V) :
    hyperCurvature T d i =
      2 * Real.pi - (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
        hyperTriAngle d i p.1.1 p.1.2 := by rfl

/-- A PH metric `d` on `T` is `ε`-uniformly nondegenerate if `0 < ε` and every interior angle of
every triangle in `T` is at least `ε`. -/
def IsPHUniformlyNondegenerate (T : AbstractSimplicialComplex V) (d : V → V → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → ε ≤ hyperTriAngle d i j k

theorem isPHUniformlyNondegenerate_def (T : AbstractSimplicialComplex V) (d : V → V → ℝ) (ε : ℝ) :
    IsPHUniformlyNondegenerate T d ε =
      (0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → ε ≤ hyperTriAngle d i j k) := by rfl

@[simp, grind =]
theorem isPHUniformlyNondegenerate_iff {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} {ε : ℝ} :
    IsPHUniformlyNondegenerate T d ε ↔
      0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → ε ≤ hyperTriAngle d i j k := Iff.rfl

theorem IsPHUniformlyNondegenerate.mono {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h2 : IsPHUniformlyNondegenerate T d ε₂) :
    IsPHUniformlyNondegenerate T d ε₁ :=
  ⟨h1, fun i j k htri ↦ h12.trans (h2.2 i j k htri)⟩

/-! ### 2. Exact Bridge to `DiscreteConformal.hyperAngle` -/

/-- Structural weights `η = ![2 sinh²(d_{jk}/2), 2 sinh²(d_{ik}/2), 2 sinh²(d_{ij}/2)]` matching
hyperbolic vertex scaling (`ε ≡ 0`) in `HyperbolicTriangle.lean`. -/
noncomputable def hvsη (d : V → V → ℝ) (i j k : V) : Fin 3 → ℝ :=
  ![2 * Real.sinh (d j k / 2) ^ 2, 2 * Real.sinh (d i k / 2) ^ 2,
    2 * Real.sinh (d i j / 2) ^ 2]

theorem hvsη_def (d : V → V → ℝ) (i j k : V) :
    hvsη d i j k = ![2 * Real.sinh (d j k / 2) ^ 2, 2 * Real.sinh (d i k / 2) ^ 2,
      2 * Real.sinh (d i j / 2) ^ 2] := by rfl

theorem hvsη_hyperTriStructCond {d : V → V → ℝ} {i j k : V}
    (hij : 0 < d i j) (hik : 0 < d i k) (hjk : 0 < d j k) :
    HyperTriStructCond (fun _ ↦ 0) (hvsη d i j k) := by
  refine HyperTriStructCond.of_mul_pos_and_face_nonneg (fun _ ↦ Or.inl rfl) (fun m ↦ ?_)
    (fun m ↦ ?_)
  · fin_cases m
    · change 0 < (0 : ℝ) * 0 + 2 * Real.sinh (d j k / 2) ^ 2
      have := Real.sinh_pos_iff.mpr (half_pos hjk); positivity
    · change 0 < (0 : ℝ) * 0 + 2 * Real.sinh (d i k / 2) ^ 2
      have := Real.sinh_pos_iff.mpr (half_pos hik); positivity
    · change 0 < (0 : ℝ) * 0 + 2 * Real.sinh (d i j / 2) ^ 2
      have := Real.sinh_pos_iff.mpr (half_pos hij); positivity
  · fin_cases m
    · change 0 ≤ 0 * (2 * Real.sinh (d j k / 2) ^ 2) +
        (2 * Real.sinh (d i k / 2) ^ 2) * (2 * Real.sinh (d i j / 2) ^ 2)
      positivity
    · change 0 ≤ 0 * (2 * Real.sinh (d i k / 2) ^ 2) +
        (2 * Real.sinh (d i j / 2) ^ 2) * (2 * Real.sinh (d j k / 2) ^ 2)
      positivity
    · change 0 ≤ 0 * (2 * Real.sinh (d i j / 2) ^ 2) +
        (2 * Real.sinh (d j k / 2) ^ 2) * (2 * Real.sinh (d i k / 2) ^ 2)
      positivity

theorem hyperCoshEdgeLen_vertexScaling (d : V → V → ℝ) (u : V → ℝ) {i j k : V} :
    hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 0 =
        Real.cosh (hyperConformalScale u d j k) ∧
      hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 1 =
        Real.cosh (hyperConformalScale u d i k) ∧
      hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2 =
        Real.cosh (hyperConformalScale u d i j) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hyperCoshEdgeLen_def, hyperVertexCosh_zero, hyperVertexSinh_zero, one_mul,
      cosh_hyperConformalScale, hvsη_def, triNext_zero, triPrev_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [mul_assoc _ (Real.exp (u j)) (Real.exp (u k)), ← Real.exp_add]
  · simp only [hyperCoshEdgeLen_def, hyperVertexCosh_zero, hyperVertexSinh_zero, one_mul,
      cosh_hyperConformalScale, hvsη_def, triNext_one, triPrev_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [mul_assoc _ (Real.exp (u k)) (Real.exp (u i)), ← Real.exp_add, add_comm (u k) (u i)]
  · simp only [hyperCoshEdgeLen_def, hyperVertexCosh_zero, hyperVertexSinh_zero, one_mul,
      cosh_hyperConformalScale, hvsη_def, triNext_two, triPrev_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [mul_assoc _ (Real.exp (u i)) (Real.exp (u j)), ← Real.exp_add]

theorem hyperEdgeLen_vertexScaling (d : V → V → ℝ) (u : V → ℝ) {i j k : V}
    (hij : 0 ≤ d i j) (hik : 0 ≤ d i k) (hjk : 0 ≤ d j k) :
    hyperEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 0 = hyperConformalScale u d j k ∧
      hyperEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 1 = hyperConformalScale u d i k ∧
      hyperEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2 = hyperConformalScale u d i j := by
  obtain ⟨hc0, hc1, hc2⟩ := hyperCoshEdgeLen_vertexScaling d u (i := i) (j := j) (k := k)
  have hnn : ∀ {a b : V}, 0 ≤ d a b → 0 ≤ hyperConformalScale u d a b := fun {a b} hab ↦ by
    rw [hyperConformalScale_apply]
    have : 0 ≤ Real.sinh (d a b / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
    exact mul_nonneg (by norm_num) (Real.arsinh_nonneg_iff.mpr (by positivity))
  exact ⟨by rw [hyperEdgeLen_def, hc0, Real.arcosh_cosh (hnn hjk)],
    by rw [hyperEdgeLen_def, hc1, Real.arcosh_cosh (hnn hik)],
    by rw [hyperEdgeLen_def, hc2, Real.arcosh_cosh (hnn hij)]⟩

/-- For positive edge lengths on `{i, j, k}`, `IsHyperTriAdmissible` for `ε ≡ 0` and
`η = hvsη d i j k` at `![u i, u j, u k]` is equivalent to all three strict triangle inequalities
for `hyperConformalScale u d` on `{i, j, k}`. -/
theorem isHyperTriAdmissible_vertexScaling_iff {d : V → V → ℝ} {i j k : V}
    (hij : 0 < d i j) (hik : 0 < d i k) (hjk : 0 < d j k) (u : V → ℝ) :
    IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] ↔
      hyperConformalScale u d j k <
          hyperConformalScale u d i k + hyperConformalScale u d i j ∧
        hyperConformalScale u d i k <
          hyperConformalScale u d i j + hyperConformalScale u d j k ∧
        hyperConformalScale u d i j <
          hyperConformalScale u d j k + hyperConformalScale u d i k := by
  obtain ⟨hl0, hl1, hl2⟩ := hyperEdgeLen_vertexScaling d u hij.le hik.le hjk.le
  have hpv : HyperParamValid (fun _ : Fin 3 ↦ (0 : ℝ)) ![u i, u j, u k] :=
    fun _ h1 ↦ absurd h1 zero_ne_one
  have hstruct := hvsη_hyperTriStructCond hij hik hjk
  rw [isHyperTriAdmissible_iff, and_iff_right hpv]
  have h1c : ∀ m, 1 < hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] m :=
    fun m ↦ hstruct.one_lt_hyperCoshEdgeLen hpv m
  rw [and_iff_right h1c]
  constructor
  · intro h
    exact ⟨by simpa [hl0, hl1, hl2, triNext_zero, triPrev_zero] using h 0,
      by simpa [hl0, hl1, hl2, triNext_one, triPrev_one] using h 1,
      by simpa [hl0, hl1, hl2, triNext_two, triPrev_two] using h 2⟩
  · intro ⟨h0, h1, h2⟩ m
    fin_cases m
    · simpa [hl0, hl1, hl2, triNext_zero, triPrev_zero] using h0
    · simpa [hl0, hl1, hl2, triNext_one, triPrev_one] using h1
    · simpa [hl0, hl1, hl2, triNext_two, triPrev_two] using h2

/-- Star admissibility of a hyperbolic conformal factor `u : V → ℝ` at vertex `i : V` for `d`. -/
def IsHyperStarAdmissible (T : AbstractSimplicialComplex V) (d : V → V → ℝ) (i : V)
    (u : V → ℝ) : Prop :=
  ∀ j k : V, IsTriangle T i j k → 0 < d i j ∧ 0 < d i k ∧ 0 < d j k ∧
    IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]

theorem isHyperStarAdmissible_def (T : AbstractSimplicialComplex V) (d : V → V → ℝ) (i : V)
    (u : V → ℝ) :
    IsHyperStarAdmissible T d i u = (∀ j k : V, IsTriangle T i j k → 0 < d i j ∧ 0 < d i k ∧
      0 < d j k ∧ IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) := by rfl

@[simp, grind =]
theorem isHyperStarAdmissible_iff {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    {i : V} {u : V → ℝ} :
    IsHyperStarAdmissible T d i u ↔ ∀ j k : V, IsTriangle T i j k → 0 < d i j ∧ 0 < d i k ∧
      0 < d j k ∧ IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] := Iff.rfl

theorem isHyperStarAdmissible_of_isPHMetric {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {u : V → ℝ} (hdu : IsPHMetric T (hyperConformalScale u d)) (i : V) :
    IsHyperStarAdmissible T d i u := fun j k htri ↦ by
  refine ⟨hd.pos_12 htri, hd.pos_13 htri, hd.pos_23 htri, ?_⟩
  rw [isHyperTriAdmissible_vertexScaling_iff (hd.pos_12 htri) (hd.pos_13 htri) (hd.pos_23 htri)]
  exact ⟨by rw [add_comm]; exact hdu.triangle_ineq htri,
    by rw [hdu.symm i j, hdu.symm i k, add_comm]; exact hdu.triangle_ineq htri.rot,
    by rw [hdu.symm i k, hdu.symm j k, add_comm]; exact hdu.triangle_ineq htri.rot'⟩

theorem hyperTriAngle_conformalScale_eq_hyperAngle_all {d : V → V → ℝ}
    (hd_symm : ∀ a b, d a b = d b a) {i j k : V} (hij : 0 ≤ d i j) (hik : 0 ≤ d i k)
    (hjk : 0 ≤ d j k) {u : V → ℝ}
    (_ : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) :
    hyperTriAngle (hyperConformalScale u d) i j k =
        hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 0 ∧
      hyperTriAngle (hyperConformalScale u d) j k i =
        hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 1 ∧
      hyperTriAngle (hyperConformalScale u d) k i j =
        hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2 := by
  obtain ⟨hl0, hl1, hl2⟩ := hyperEdgeLen_vertexScaling d u hij hik hjk
  refine ⟨?_, ?_, ?_⟩
  · rw [hyperTriAngle_def, hyperAngle_def, hyperTriCosAngle_def, hyperCosAngle_def,
      triNext_zero, triPrev_zero, hl0, hl1, hl2]; congr 1; ring
  · rw [hyperTriAngle_def, hyperAngle_def, hyperTriCosAngle_def, hyperCosAngle_def,
      triNext_one, triPrev_one, hl0, hl1, hl2,
      hyperConformalScale_symm hd_symm u j i, hyperConformalScale_symm hd_symm u k i]
    congr 1; ring
  · rw [hyperTriAngle_def, hyperAngle_def, hyperTriCosAngle_def, hyperCosAngle_def,
      triNext_two, triPrev_two, hl0, hl1, hl2,
      hyperConformalScale_symm hd_symm u k i, hyperConformalScale_symm hd_symm u k j]
    congr 1; ring

theorem hyperTriAngle_conformalScale_eq_hyperAngle {d : V → V → ℝ} {i j k : V}
    (hij : 0 ≤ d i j) (hik : 0 ≤ d i k) (hjk : 0 ≤ d j k) {u : V → ℝ}
    (_ : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) :
    hyperTriAngle (hyperConformalScale u d) i j k =
      hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 0 := by
  obtain ⟨hl0, hl1, hl2⟩ := hyperEdgeLen_vertexScaling d u hij hik hjk
  rw [hyperTriAngle_def, hyperAngle_def, hyperTriCosAngle_def, hyperCosAngle_def,
    triNext_zero, triPrev_zero, hl0, hl1, hl2]
  congr 1; ring

theorem isHyperTriAdmissible_of_isPHMetric {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k)
      ![(0 : V → ℝ) i, (0 : V → ℝ) j, (0 : V → ℝ) k] := by
  rw [isHyperTriAdmissible_vertexScaling_iff (hd.pos_12 htri) (hd.pos_13 htri) (hd.pos_23 htri)]
  simp only [hyperConformalScale_zero]
  exact ⟨by rw [add_comm]; exact hd.triangle_ineq htri,
    by rw [hd.symm i j, hd.symm i k, add_comm]; exact hd.triangle_ineq htri.rot,
    by rw [hd.symm i k, hd.symm j k, add_comm]; exact hd.triangle_ineq htri.rot'⟩

private lemma hyperTriAngle_eq_hyperAngle_zero {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    hyperTriAngle d i j k = hyperAngle (fun _ ↦ 0) (hvsη d i j k)
      ![(0 : V → ℝ) i, (0 : V → ℝ) j, (0 : V → ℝ) k] 0 := by
  simpa only [hyperConformalScale_zero] using hyperTriAngle_conformalScale_eq_hyperAngle
    (hd.pos_12 htri).le (hd.pos_13 htri).le (hd.pos_23 htri).le
    (isHyperTriAdmissible_of_isPHMetric hd htri)

/-- Every interior angle of a triangle under a PH metric is strictly positive. -/
theorem hyperTriAngle_pos {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) : 0 < hyperTriAngle d i j k :=
  hyperTriAngle_eq_hyperAngle_zero hd htri ▸
    hyperAngle_pos (isHyperTriAdmissible_of_isPHMetric hd htri) 0

/-- Every interior angle of a triangle under a PH metric is strictly less than `π`. -/
theorem hyperTriAngle_lt_pi {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    hyperTriAngle d i j k < Real.pi :=
  hyperTriAngle_eq_hyperAngle_zero hd htri ▸
    hyperAngle_lt_pi (isHyperTriAdmissible_of_isPHMetric hd htri) 0

/-- Gauss–Bonnet bound: the three interior angles of a triangle under a PH metric sum to strictly
less than `π`. -/
theorem hyperTriAngle_sum_lt_pi {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    hyperTriAngle d i j k + hyperTriAngle d j k i + hyperTriAngle d k i j < Real.pi := by
  have hadm := isHyperTriAdmissible_of_isPHMetric hd htri
  have hpos := hyperArea_pos hadm
  rw [hyperArea_def, Fin.sum_univ_three] at hpos
  obtain ⟨h0, h1, h2⟩ := hyperTriAngle_conformalScale_eq_hyperAngle_all hd.symm
    (hd.pos_12 htri).le (hd.pos_13 htri).le (hd.pos_23 htri).le hadm
  simp only [hyperConformalScale_zero] at h0 h1 h2
  rw [h0, h1, h2]
  linarith

/-- Cosine of `hyperTriAngle d i j k` recovers `hyperTriCosAngle d i j k`. -/
theorem cos_hyperTriAngle {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    Real.cos (hyperTriAngle d i j k) = hyperTriCosAngle d i j k := by
  have hadm := isHyperTriAdmissible_of_isPHMetric hd htri
  have hcos := hadm.cos_hyperAngle 0
  rw [← hyperTriAngle_eq_hyperAngle_zero hd htri] at hcos
  rw [hcos, hyperCosAngle_def, triNext_zero, triPrev_zero]
  obtain ⟨hl0, hl1, hl2⟩ := hyperEdgeLen_vertexScaling d 0
    (hd.pos_12 htri).le (hd.pos_13 htri).le (hd.pos_23 htri).le
  simp only [hyperConformalScale_zero] at hl0 hl1 hl2
  rw [hl0, hl1, hl2, hyperTriCosAngle_def]
  ring

private lemma sqrt_cosh_sq_sub_one_eq_sinh {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.cosh x ^ 2 - 1) = Real.sinh x := by
  have h1 : Real.cosh x ^ 2 - 1 = Real.sinh x ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [h1, Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hx)]

/-- Hyperbolic law of cosines solved for `cosh (d i j)` in terms of the interior angles:
`cosh(d_{ij}) = (cos θ_k + cos θ_i cos θ_j) / (sin θ_i sin θ_j)`. -/
theorem cosh_eq_cos_div_sin_mul_sin {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    Real.cosh (d i j) =
      (Real.cos (hyperTriAngle d k i j) +
        Real.cos (hyperTriAngle d i j k) * Real.cos (hyperTriAngle d j k i)) /
      (Real.sin (hyperTriAngle d i j k) * Real.sin (hyperTriAngle d j k i)) := by
  have hci := cos_hyperTriAngle hd htri
  have hcj := cos_hyperTriAngle hd htri.rot
  have hck := cos_hyperTriAngle hd htri.rot'
  rw [hyperTriCosAngle_def] at hci hcj hck
  have hs0 : 0 < Real.sinh (d i j) := Real.sinh_pos_iff.mpr (hd.pos_12 htri)
  have hs1 : 0 < Real.sinh (d i k) := Real.sinh_pos_iff.mpr (hd.pos_13 htri)
  have hs2 : 0 < Real.sinh (d j k) := Real.sinh_pos_iff.mpr (hd.pos_23 htri)
  have hadm0 := isHyperTriAdmissible_of_isPHMetric hd htri
  have hadm := hadm0
  simp only [Pi.zero_apply] at hadm
  have hc_all := hyperCoshEdgeLen_vertexScaling d (0 : V → ℝ) (i := i) (j := j) (k := k)
  simp only [hyperConformalScale_zero, Pi.zero_apply] at hc_all
  have hsin_i : Real.sin (hyperTriAngle d i j k) =
      Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0]) /
        (Real.sinh (d i k) * Real.sinh (d i j)) := by
    have h := hadm.sin_hyperAngle 0
    have h0' := hyperTriAngle_eq_hyperAngle_zero hd htri
    simp only [Pi.zero_apply] at h0'
    rw [← h0', triNext_zero, triPrev_zero] at h
    change Real.sin (hyperTriAngle d i j k) =
        Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0]) /
          (Real.sqrt (hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] 1 ^ 2 - 1) *
            Real.sqrt (hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] 2 ^ 2 - 1)) at h
    rw [hc_all.2.1, hc_all.2.2, sqrt_cosh_sq_sub_one_eq_sinh (hd.pos_13 htri).le,
      sqrt_cosh_sq_sub_one_eq_sinh (hd.pos_12 htri).le] at h
    exact h
  have hsin_j : Real.sin (hyperTriAngle d j k i) =
      Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0]) /
        (Real.sinh (d j k) * Real.sinh (d i j)) := by
    have h := hadm.sin_hyperAngle 1
    obtain ⟨_, h1, _⟩ := hyperTriAngle_conformalScale_eq_hyperAngle_all hd.symm
      (hd.pos_12 htri).le (hd.pos_13 htri).le (hd.pos_23 htri).le hadm0
    simp only [hyperConformalScale_zero, Pi.zero_apply] at h1
    rw [← h1, triNext_one, triPrev_one] at h
    change Real.sin (hyperTriAngle d j k i) =
        Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0]) /
          (Real.sqrt (hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] 2 ^ 2 - 1) *
            Real.sqrt (hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] 0 ^ 2 - 1)) at h
    rw [hc_all.1, hc_all.2.2, sqrt_cosh_sq_sub_one_eq_sinh (hd.pos_12 htri).le,
      sqrt_cosh_sq_sub_one_eq_sinh (hd.pos_23 htri).le, mul_comm (Real.sinh (d i j))] at h
    exact h
  have hG_eq : hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] =
      1 + 2 * Real.cosh (d j k) * Real.cosh (d i k) * Real.cosh (d i j) -
        Real.cosh (d j k) ^ 2 - Real.cosh (d i k) ^ 2 - Real.cosh (d i j) ^ 2 := by
    rw [hyperGramDet_def]
    change 1 + 2 * hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] 0 *
        hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] 1 *
        hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] 2 -
      hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] 0 ^ 2 -
      hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] 1 ^ 2 -
      hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] 2 ^ 2 = _
    rw [hc_all.1, hc_all.2.1, hc_all.2.2]
  have hG_pos : 0 < hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] := hadm.hyperGramDet_pos
  have hsG_sq : Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0]) ^ 2 =
      hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0] := Real.sq_sqrt hG_pos.le
  have hc_ji : Real.cosh (d j i) = Real.cosh (d i j) := by rw [hd.symm j i]
  have hc_ki : Real.cosh (d k i) = Real.cosh (d i k) := by rw [hd.symm k i]
  have hc_kj : Real.cosh (d k j) = Real.cosh (d j k) := by rw [hd.symm k j]
  have hs_ji : Real.sinh (d j i) = Real.sinh (d i j) := by rw [hd.symm j i]
  have hs_ki : Real.sinh (d k i) = Real.sinh (d i k) := by rw [hd.symm k i]
  have hs_kj : Real.sinh (d k j) = Real.sinh (d j k) := by rw [hd.symm k j]
  rw [hsin_i, hsin_j, hci, hcj, hck, hc_ji, hc_ki, hc_kj, hs_ji, hs_ki, hs_kj]
  have hsh0 := Real.cosh_sq_sub_sinh_sq (d i j)
  have hsG_ne : Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![0, 0, 0]) ≠ 0 :=
    (Real.sqrt_pos.mpr hG_pos).ne'
  rw [eq_div_iff (mul_ne_zero (div_ne_zero hsG_ne (mul_ne_zero hs1.ne' hs0.ne'))
    (div_ne_zero hsG_ne (mul_ne_zero hs2.ne' hs0.ne')))]
  field_simp
  have hsh2 : Real.sinh (d i j) ^ 2 = Real.cosh (d i j) ^ 2 - 1 := by linarith [hsh0]
  rw [hsG_sq, hG_eq, hsh2]
  ring

/-- If all three angles of a hyperbolic triangle under a PH metric are at least `ε > 0`, then
`cosh(d_{ij}) ≤ 2 / sin(ε)^2`. -/
theorem cosh_le_two_div_sin_sq_of_angles_ge {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) {ε : ℝ} (hε : 0 < ε)
    (hθi : ε ≤ hyperTriAngle d i j k) (hθj : ε ≤ hyperTriAngle d j k i)
    (hθk : ε ≤ hyperTriAngle d k i j) :
    Real.cosh (d i j) ≤ 2 / Real.sin ε ^ 2 := by
  have hsum := hyperTriAngle_sum_lt_pi hd htri
  have hsin_eps : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have sin_ge : ∀ θ, ε ≤ θ → θ ≤ Real.pi - ε → Real.sin ε ≤ Real.sin θ := by
    intro θ h1 h2
    by_cases hhalf : θ ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf h1
    · push Not at hhalf
      rw [← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsi := sin_ge _ hθi (by linarith)
  have hsj := sin_ge _ hθj (by linarith)
  have hnum : Real.cos (hyperTriAngle d k i j) +
      Real.cos (hyperTriAngle d i j k) * Real.cos (hyperTriAngle d j k i) ≤ 2 := by
    have h1 : Real.cos (hyperTriAngle d k i j) ≤ 1 := Real.cos_le_one _
    have h2 : |Real.cos (hyperTriAngle d i j k) * Real.cos (hyperTriAngle d j k i)| ≤ 1 := by
      rw [abs_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
    linarith [le_abs_self (Real.cos (hyperTriAngle d i j k) * Real.cos (hyperTriAngle d j k i))]
  have hden :
      Real.sin ε ^ 2 ≤ Real.sin (hyperTriAngle d i j k) * Real.sin (hyperTriAngle d j k i) :=
    (sq (Real.sin ε)) ▸ mul_le_mul hsi hsj hsin_eps.le (Real.sin_pos_of_pos_of_lt_pi
      (hyperTriAngle_pos hd htri) (hyperTriAngle_lt_pi hd htri)).le
  rw [cosh_eq_cos_div_sin_mul_sin hd htri]
  exact div_le_div₀ (by norm_num) hnum (by positivity) hden

/-! ### 3. Half-Angle Combinations, Edge Weights, and Flow Right-Hand Side -/

/-- Half-angle combination
$\Theta_{ij}^{(r)} = \frac{\theta_i^{jk} + \theta_j^{ik} - \theta_k^{ij}}{2}$. -/
noncomputable def hyperHalfAngleDiff (d : V → V → ℝ) (i j k : V) : ℝ :=
  (hyperTriAngle d i j k + hyperTriAngle d j k i - hyperTriAngle d k i j) / 2

theorem hyperHalfAngleDiff_def (d : V → V → ℝ) (i j k : V) :
    hyperHalfAngleDiff d i j k =
      (hyperTriAngle d i j k + hyperTriAngle d j k i - hyperTriAngle d k i j) / 2 := by rfl

theorem abs_hyperHalfAngleDiff_lt_pi_div_two_sub {T : AbstractSimplicialComplex V}
    {d : V → V → ℝ} (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k)
    {ε : ℝ} (hε : 0 < ε) (hθi : ε ≤ hyperTriAngle d i j k) (hθj : ε ≤ hyperTriAngle d j k i)
    (hθk : ε ≤ hyperTriAngle d k i j) :
    -(Real.pi / 2 - ε) < hyperHalfAngleDiff d i j k ∧
      hyperHalfAngleDiff d i j k < Real.pi / 2 - ε := by
  have hsum := hyperTriAngle_sum_lt_pi hd htri
  rw [hyperHalfAngleDiff_def]
  constructor <;> linarith

theorem abs_tan_hyperHalfAngleDiff_le_cot {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) {ε : ℝ} (hε : 0 < ε)
    (hθi : ε ≤ hyperTriAngle d i j k) (hθj : ε ≤ hyperTriAngle d j k i)
    (hθk : ε ≤ hyperTriAngle d k i j) :
    |Real.tan (hyperHalfAngleDiff d i j k)| ≤ Real.cot ε := by
  have hbd := abs_hyperHalfAngleDiff_lt_pi_div_two_sub hd htri hε hθi hθj hθk
  have hsum := hyperTriAngle_sum_lt_pi hd htri
  have h_le : |hyperHalfAngleDiff d i j k| ≤ Real.pi / 2 - ε := by
    rw [abs_le]; constructor <;> linarith
  have habs_tan : |Real.tan (hyperHalfAngleDiff d i j k)| =
      Real.tan |hyperHalfAngleDiff d i j k| := by
    rcases le_total 0 (hyperHalfAngleDiff d i j k) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith)
    · have htan_neg : Real.tan (-hyperHalfAngleDiff d i j k) =
          -Real.tan (hyperHalfAngleDiff d i j k) := Real.tan_neg _
      have htan_nn : 0 ≤ Real.tan (-hyperHalfAngleDiff d i j k) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr h0) (by linarith)
      rw [abs_of_nonpos h0, abs_of_nonpos (by linarith), htan_neg]
  rw [habs_tan]
  have hmono : Real.tan |hyperHalfAngleDiff d i j k| ≤ Real.tan (Real.pi / 2 - ε) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [abs_nonneg (hyperHalfAngleDiff d i j k), Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ h_le
  rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos ε, inv_div,
    ← Real.cot_eq_cos_div_sin] at hmono
  exact hmono

/-- Edge weight `B_{ij}(d) = 1 / (2 cosh²(d_{ij}/2)) * (tan Θ_{ij}^{(1)} + tan Θ_{ij}^{(2)})`
from Section 3.1 (`Eq:hvdkdu1`). -/
noncomputable def hyperEdgeWeightB (T : AbstractSimplicialComplex V) (d : V → V → ℝ)
    (i j : V) : ℝ :=
  (1 / (2 * Real.cosh (d i j / 2) ^ 2)) *
    ∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1)

theorem hyperEdgeWeightB_def (T : AbstractSimplicialComplex V) (d : V → V → ℝ) (i j : V) :
    hyperEdgeWeightB T d i j =
      (1 / (2 * Real.cosh (d i j / 2) ^ 2)) *
        ∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1) := by rfl

theorem hyperEdgeWeightB_symm (T : AbstractSimplicialComplex V) {d : V → V → ℝ}
    (hd : ∀ a b, d a b = d b a) (i j : V) :
    hyperEdgeWeightB T d i j = hyperEdgeWeightB T d j i := by
  rw [hyperEdgeWeightB_def, hyperEdgeWeightB_def, hd i j]
  congr 1
  rw [← finsum_comp_equiv (⟨fun k ↦ ⟨k.1, k.2.swap_12⟩, fun k ↦ ⟨k.1, k.2.swap_12⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : {k : V // IsTriangle T i j k} ≃ {k : V // IsTriangle T j i k})]
  refine finsum_congr fun k ↦ ?_
  dsimp
  rw [hyperHalfAngleDiff_def, hyperHalfAngleDiff_def,
    hyperTriAngle_swap (hd j k.1), hyperTriAngle_swap (hd i k.1), hyperTriAngle_swap (hd i j)]
  ring_nf

theorem hyperEdgeWeightB_eq_of_two_opp (T : AbstractSimplicialComplex V) (d : V → V → ℝ)
    {i j k₁ k₂ : V} (hne : k₁ ≠ k₂) (hopp : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂) :
    hyperEdgeWeightB T d i j =
      (1 / (2 * Real.cosh (d i j / 2) ^ 2)) *
        (Real.tan (hyperHalfAngleDiff d i j k₁) + Real.tan (hyperHalfAngleDiff d i j k₂)) := by
  classical
  let e : Fin 2 ≃ {k : V // IsTriangle T i j k} :=
    ⟨fun m ↦ if m = 0 then ⟨k₁, (hopp k₁).mpr (Or.inl rfl)⟩ else ⟨k₂, (hopp k₂).mpr (Or.inr rfl)⟩,
     fun k ↦ if k.1 = k₁ then 0 else 1, fun m ↦ by fin_cases m <;> simp [hne.symm],
     fun k ↦ Subtype.ext <| by rcases (hopp k.1).mp k.2 with h | h <;> simp [h, hne.symm]⟩
  rw [hyperEdgeWeightB_def, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  simp [e]

/-- Vertex area-variation coefficient
`A_i(d) = ∑_{j ~ i} tanh²(d_{ij}/2) * (tan Θ_{ij}^{(1)} + tan Θ_{ij}^{(2)})`
from `remark: hdarea` (`Eq:A_i_explicit`). -/
noncomputable def hyperAreaWeightA (T : AbstractSimplicialComplex V) (d : V → V → ℝ)
    (i : V) : ℝ :=
  ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
    Real.tanh (d i j.1 / 2) ^ 2 *
      ∑ᶠ k : {k : V // IsTriangle T i j.1 k}, Real.tan (hyperHalfAngleDiff d i j.1 k.1)

theorem hyperAreaWeightA_def (T : AbstractSimplicialComplex V) (d : V → V → ℝ) (i : V) :
    hyperAreaWeightA T d i =
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        Real.tanh (d i j.1 / 2) ^ 2 *
          ∑ᶠ k : {k : V // IsTriangle T i j.1 k},
            Real.tan (hyperHalfAngleDiff d i j.1 k.1) := by rfl

/-- Right-hand side of the hyperbolic combinatorial Calabi flow (`Eq:hVCLBF`):
`(Δ K)_i = ∑_{j ~ i} B_{ij}(K_j - K_i) - A_i K_i`. -/
noncomputable def hyperCurvatureFlowRHS (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) (i : V) : ℝ :=
  let d := hyperConformalScale u d₀
  (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
    hyperEdgeWeightB T d i j.1 * (hyperCurvature T d j.1 - hyperCurvature T d i)) -
    hyperAreaWeightA T d i * hyperCurvature T d i

theorem hyperCurvatureFlowRHS_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) (i : V) :
    hyperCurvatureFlowRHS T d₀ u i =
      (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        hyperEdgeWeightB T (hyperConformalScale u d₀) i j.1 *
          (hyperCurvature T (hyperConformalScale u d₀) j.1 -
            hyperCurvature T (hyperConformalScale u d₀) i)) -
        hyperAreaWeightA T (hyperConformalScale u d₀) i *
          hyperCurvature T (hyperConformalScale u d₀) i := by rfl

end HyperbolicSurfaceDefs

end Papers.arxiv_2610_25745
