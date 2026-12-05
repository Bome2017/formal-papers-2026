module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.WeakTransport
public import PaperLib.Probability.ConvexOrder.MultidimStrassen
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Definitions and Moment Operators for Barycentric Weak Inner-Product Gromov–Wasserstein

This module defines the shared mathematical objects, moment matrices, conditional-law discrepancies,
admissible barycentric map sets, and ridge-regularized weak optimal transport functionals for
`arXiv:2608.25145` (*Barycentric Weak Inner-Product Gromov–Wasserstein* by Youssef Mroueh), stated
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.«arxiv-2608.25145».Eucl`, `Papers.«arxiv-2608.25145».rawMoment`,
  `Papers.«arxiv-2608.25145».secondMoment`: Euclidean carrier $\mathbb{R}^d$ and raw moments
  $M_p(\rho) = \int \lVert z \rVert^p \, d\rho(z)$.
- `Papers.«arxiv-2608.25145».secondMomentMatrix`, `Papers.«arxiv-2608.25145».couplingCrossMoment`,
  `Papers.«arxiv-2608.25145».mapSecondMoment`, `Papers.«arxiv-2608.25145».mapCrossMoment`,
  `Papers.«arxiv-2608.25145».lpSecondMoment`, `Papers.«arxiv-2608.25145».lpCrossMoment`:
  second-moment and cross-moment matrices $S_\mu$, $M_\pi$, $S_m$, and $M_m$, together with
  symmetry, positive semidefiniteness, trace, and Fenchel identities
  (`two_mul_norm_sq_sub_four_inner`, `two_mul_inner_sub_norm_sq`).
- `Papers.«arxiv-2608.25145».maxEigenvalue`, `Papers.«arxiv-2608.25145».minEigenvalue`:
  spectral extrema $\lambda_{\max}(S)$ and $\lambda_{\min}(C)$ on real symmetric matrices.
- `Papers.«arxiv-2608.25145».measureBarycenter`, `Papers.«arxiv-2608.25145».condMeanMap`,
  `Papers.«arxiv-2608.25145».IsAdmissibleMeanMap`, `Papers.«arxiv-2608.25145».admissibleMapSet`:
  barycenter $b(\rho)$, conditional mean map $m_\pi(x) = \int y \, d\pi_x(y)$, and convex-order
  admissible map set
  $\mathcal{C}_\nu = \{ m \in L^2(\mu; \mathbb{R}^{d_y}) : m_\# \mu \preceq_{\mathrm{cx}} \nu \}$.
- `Papers.«arxiv-2608.25145».igwCouplingObj`, `Papers.«arxiv-2608.25145».igwSq`,
  `Papers.«arxiv-2608.25145».igw`, `Papers.«arxiv-2608.25145».bilinearOTCost`,
  `Papers.«arxiv-2608.25145».bilinearOT`: ordinary inner-product Gromov–Wasserstein discrepancy and
  its bilinear optimal transport cost $\mathsf{OT}_{c_A}(\mu, \nu)$.
- `Papers.«arxiv-2608.25145».weakGW`, `Papers.«arxiv-2608.25145».gwAveragedLift`,
  `Papers.«arxiv-2608.25145».gwAggregatedLift`, `Papers.«arxiv-2608.25145».barycentricCondRelation`,
  `Papers.«arxiv-2608.25145».maxCovRelation`, `Papers.«arxiv-2608.25145».wassersteinCondRelation`,
  `Papers.«arxiv-2608.25145».kernelIPRelation`, `Papers.«arxiv-2608.25145».kernelMMDRelation`:
  general conditional-law weak GW framework and distributional conditional relations.
- `Papers.«arxiv-2608.25145».wigwMapObj`, `Papers.«arxiv-2608.25145».wigwLpObj`,
  `Papers.«arxiv-2608.25145».wigwSq`, `Papers.«arxiv-2608.25145».wigw`: barycentric weak
  inner-product GW discrepancy $\mathrm{wIGW}_{\mathrm{bar}}(\mu, \nu)$.
- `Papers.«arxiv-2608.25145».outerBallA`, `Papers.«arxiv-2608.25145».outerBallB`,
  `Papers.«arxiv-2608.25145».ridgeMatrix`, `Papers.«arxiv-2608.25145».unregCost`,
  `Papers.«arxiv-2608.25145».ridgeCost`, `Papers.«arxiv-2608.25145».quadConvexPotentials`,
  `Papers.«arxiv-2608.25145».barycentricWOTCost`, `Papers.«arxiv-2608.25145».barycentricQTransform`,
  `Papers.«arxiv-2608.25145».wigwRidgeSq`, `Papers.«arxiv-2608.25145».wigwRidge`,
  `Papers.«arxiv-2608.25145».ridgeWOT`, `Papers.«arxiv-2608.25145».ridgeQTransform`,
  `Papers.«arxiv-2608.25145».unregMapMatrixFunc`, `Papers.«arxiv-2608.25145».ridgeMapMatrixFunc`,
  `Papers.«arxiv-2608.25145».ridgeEnvelope`, `Papers.«arxiv-2608.25145».ridgeDualFunc`:
  unregularized and ridge-regularized weak OT costs, outer matrix balls, transforms, and envelopes.

## Source correspondence

In `main.tex` (`arXiv:2608.25145`):
- `\label{eq:moment-notation}`, `\label{eq:ordinary-igw-moment-notation}`,
  `\label{eq:ordinary-igw-definition}`, `\label{eq:ordinary-igw-bilinear-cost}`: `rawMoment`,
  `secondMoment`, `secondMomentMatrix`, `couplingCrossMoment`, `igwCouplingObj`, `igwSq`, `igw`,
  `bilinearOTCost`, `bilinearOT`.
- `\label{eq:barycentric-wot-notation}`, `\label{eq:quadratic-convex-potentials}`:
  `measureBarycenter`, `condMeanMap`, `barycentricWOTCost`, `barycentricQTransform`,
  `quadConvexPotentials`.
- `\label{def:generic-wgw}`, `\label{eq:generic-wgw-definition}`,
  `\label{eq:principal-lifted-costs}`, `\label{rem:conditional-law-relations}`: `weakGW`,
  `gwAveragedLift`, `gwAggregatedLift`, `barycentricCondRelation`, `maxCovRelation`,
  `wassersteinCondRelation`, `kernelIPRelation`, `kernelMMDRelation`.
- `\label{eq:conditional-mean-map}`, `\label{eq:admissible-map-set}`,
  `\label{eq:wigw-map-objective}`, `\label{def:wigw}`, `\label{eq:wigw-coupling-primal}`,
  `\label{eq:wigw-moment-matrices}`: `condMeanMap`, `IsAdmissibleMeanMap`, `admissibleMapSet`,
  `wigwMapObj`, `wigwLpObj`, `wigwSq`, `wigw`, `mapSecondMoment`, `mapCrossMoment`,
  `lpSecondMoment`, `lpCrossMoment`.
- `\label{eq:moment-fenchel-identities}`, `\label{eq:ridge-outer-domains}`,
  `\label{eq:unregularized-map-matrix-data}`, `\label{eq:ridge-coupling-primal}`,
  `\label{eq:ridge-cost}`, `\label{eq:ridge-cost-transform}`,
  `\label{eq:ridge-map-matrix-functional}`, `\label{eq:ridge-envelope-functionals}`:
  `outerBallA`, `outerBallB`, `ridgeMatrix`, `unregCost`, `ridgeCost`, `wigwRidgeSq`, `wigwRidge`,
  `ridgeWOT`, `ridgeQTransform`, `unregMapMatrixFunc`, `ridgeMapMatrixFunc`, `ridgeEnvelope`,
  `ridgeDualFunc`.

-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Euclidean spaces, raw moments, and finite second-moment characterizations -/

/-- Canonical $d$-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`. -/
abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Raw $p$-th norm moment $M_p(\rho) = \int \lVert z \rVert^p \, d\rho(z)$ of a Borel measure on
$\mathbb{R}^d$. -/
def rawMoment {d : ℕ} (p : ℝ) (ρ : Measure (Eucl d)) : ℝ :=
  ∫ z, ‖z‖ ^ p ∂ρ

/-- Definitional formula for `rawMoment`. -/
lemma rawMoment_def {d : ℕ} (p : ℝ) (ρ : Measure (Eucl d)) :
    rawMoment p ρ = ∫ z, ‖z‖ ^ p ∂ρ := by rfl

/-- Raw second moment $M_2(\rho) = \int \lVert z \rVert^2 \, d\rho(z)$ of a Borel measure on
$\mathbb{R}^d$. -/
def secondMoment {d : ℕ} (ρ : Measure (Eucl d)) : ℝ :=
  ∫ z, ‖z‖ ^ 2 ∂ρ

/-- Definitional formula for `secondMoment`. -/
lemma secondMoment_def {d : ℕ} (ρ : Measure (Eucl d)) :
    secondMoment ρ = ∫ z, ‖z‖ ^ 2 ∂ρ := by rfl

/-- Agreement between `secondMoment` and `rawMoment 2`. -/
@[simp, grind =]
lemma rawMoment_two {d : ℕ} (ρ : Measure (Eucl d)) :
    rawMoment 2 ρ = secondMoment ρ := by
  simp [rawMoment, secondMoment]

/-- Nonnegativity of the raw second moment $M_2(\rho) \ge 0$. -/
lemma secondMoment_nonneg {d : ℕ} (ρ : Measure (Eucl d)) :
    0 ≤ secondMoment ρ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- For a finite Borel measure on $\mathbb{R}^d$, square-integrability of the identity map is
equivalent to `TauCeti.HasFiniteMoment 2`. -/
theorem memLp_id_two_iff_hasFiniteMoment {d : ℕ} {ρ : Measure (Eucl d)} [IsFiniteMeasure ρ] :
    MemLp (id : Eucl d → Eucl d) 2 ρ ↔ TauCeti.HasFiniteMoment 2 ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.memLp_id⟩
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : Eucl d))
    measurable_edist_right.aestronglyMeasurable]
  exact (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
    (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 h

/-- Every probability measure on $\mathbb{R}^d$ with `MemLp id 2` has a finite first moment in the
sense of `ProbabilityTheory.HasFiniteFirstMoment`. -/
theorem hasFiniteFirstMoment_of_memLp_two {d : ℕ} {ρ : Measure (Eucl d)}
    [IsProbabilityMeasure ρ] (hρ : MemLp (id : Eucl d → Eucl d) 2 ρ) :
    HasFiniteFirstMoment ρ :=
  hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hρ.integrable one_le_two⟩

/-- Coordinate functions $z \mapsto z_i$ lie in $L^p(\rho)$ whenever $f \in L^p(\rho)$. -/
lemma memLp_coord_of_memLp {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → Eucl d} {p : ℝ≥0∞} (hf : MemLp f p μ) (i : Fin d) :
    MemLp (fun x ↦ f x i) p μ := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hf
  simpa only [Function.comp_def, EuclideanSpace.coe_proj ℝ] using h

/-- Pairwise coordinate products $x \mapsto f(x)_i g(x)_j$ are $\mu$-integrable whenever
$f \in L^2(\mu; \mathbb{R}^{d_x})$ and $g \in L^2(\mu; \mathbb{R}^{d_y})$. -/
lemma integrable_coord_mul_of_memLp_two {dx dy : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → Eucl dx} {g : α → Eucl dy}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (i : Fin dx) (j : Fin dy) :
    Integrable (fun x ↦ f x i * g x j) μ :=
  (memLp_coord_of_memLp hf i).integrable_mul (memLp_coord_of_memLp hg j)

/-- Expansion of the Euclidean norm squared as $\sum_i (z_i)^2$. -/
lemma eucl_norm_sq_eq_sum {d : ℕ} (z : Eucl d) :
    ‖z‖ ^ 2 = ∑ i : Fin d, (z i) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq z

/-- Expansion of the Euclidean inner product as $\sum_i x_i y_i$. -/
lemma eucl_inner_eq_sum {d : ℕ} (x y : Eucl d) :
    ⟪x, y⟫ = ∑ i : Fin d, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

/-! ### Frobenius norm identities and matrix Fenchel conjugates -/

/-- Squared Frobenius norm of a real matrix equals the sum of squares of its entries. -/
theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  have h := @real_inner_self_eq_norm_sq (Matrix m n ℝ) _ _ A
  rw [Matrix.frobenius_real_inner_eq_sum_mul] at h
  simpa [sq] using h.symm

/-- Quadratic Fenchel identity for the cross-moment term:
$2 \lVert A \rVert_F^2 - 4 \langle A, M \rangle_F =
2 \lVert A - M \rVert_F^2 - 2 \lVert M \rVert_F^2$. -/
theorem frobenius_quad_sub_eq {m n : Type*} [Fintype m] [Fintype n]
    (A M : Matrix m n ℝ) :
    2 * ‖A‖ ^ 2 - 4 * ⟪A, M⟫ - (2 * ‖A - M‖ ^ 2 - 2 * ‖M‖ ^ 2) = 0 := by
  rw [norm_sub_sq_real]
  ring

/-- Completing-the-square identity $2 \lVert A \rVert_F^2 - 4 \langle A, M \rangle_F =
2 \lVert A - M \rVert_F^2 - 2 \lVert M \rVert_F^2$. -/
theorem two_mul_norm_sq_sub_four_inner {m n : Type*} [Fintype m] [Fintype n]
    (A M : Matrix m n ℝ) :
    2 * ‖A‖ ^ 2 - 4 * ⟪A, M⟫ = 2 * ‖A - M‖ ^ 2 - 2 * ‖M‖ ^ 2 := by
  linarith [frobenius_quad_sub_eq A M]

/-- Completing-the-square identity $2 \langle B, S \rangle_F - \lVert B \rVert_F^2 =
\lVert S \rVert_F^2 - \lVert B - S \rVert_F^2$. -/
theorem two_mul_inner_sub_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (B S : Matrix m n ℝ) :
    2 * ⟪B, S⟫ - ‖B‖ ^ 2 = ‖S‖ ^ 2 - ‖B - S‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm S B]
  ring

/-! ### Moment matrices $S_\mu$, $M_\pi$, $S_m$, and $M_m$ -/

/-- Rank-one outer product matrix $x y^\top \in \mathbb{R}^{d_x \times d_y}$ of two vectors. -/
def vecOuter {dx dy : ℕ} (x : Eucl dx) (y : Eucl dy) : Matrix (Fin dx) (Fin dy) ℝ :=
  Matrix.of fun i j ↦ x i * y j

/-- Entrywise evaluation of `vecOuter`. -/
@[simp, grind =]
lemma vecOuter_apply {dx dy : ℕ} (x : Eucl dx) (y : Eucl dy) (i : Fin dx) (j : Fin dy) :
    vecOuter x y i j = x i * y j := by rfl

/-- Second-moment matrix $S_\mu = \int x x^\top \, d\mu(x) \in \mathbb{R}^{d \times d}$. -/
def secondMomentMatrix {d : ℕ} (μ : Measure (Eucl d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ x, x i * x j ∂μ

/-- Entrywise evaluation of `secondMomentMatrix`. -/
@[simp, grind =]
lemma secondMomentMatrix_apply {d : ℕ} (μ : Measure (Eucl d)) (i j : Fin d) :
    secondMomentMatrix μ i j = ∫ x, x i * x j ∂μ := by rfl

/-- Coupling cross-moment matrix
$M_\pi = \int x y^\top \, d\pi(x, y) \in \mathbb{R}^{d_x \times d_y}$. -/
def couplingCrossMoment {dx dy : ℕ} (π : Measure (Eucl dx × Eucl dy)) :
    Matrix (Fin dx) (Fin dy) ℝ :=
  Matrix.of fun i j ↦ ∫ q, q.1 i * q.2 j ∂π

/-- Entrywise evaluation of `couplingCrossMoment`. -/
@[simp, grind =]
lemma couplingCrossMoment_apply {dx dy : ℕ} (π : Measure (Eucl dx × Eucl dy))
    (i : Fin dx) (j : Fin dy) :
    couplingCrossMoment π i j = ∫ q, q.1 i * q.2 j ∂π := by rfl

/-- Map second-moment matrix
$S_m = \int m(x) m(x)^\top \, d\mu(x) \in \mathbb{R}^{d_y \times d_y}$. -/
def mapSecondMoment {dx dy : ℕ} (μ : Measure (Eucl dx)) (m : Eucl dx → Eucl dy) :
    Matrix (Fin dy) (Fin dy) ℝ :=
  Matrix.of fun j k ↦ ∫ x, m x j * m x k ∂μ

/-- Entrywise evaluation of `mapSecondMoment`. -/
@[simp, grind =]
lemma mapSecondMoment_apply {dx dy : ℕ} (μ : Measure (Eucl dx)) (m : Eucl dx → Eucl dy)
    (j k : Fin dy) :
    mapSecondMoment μ m j k = ∫ x, m x j * m x k ∂μ := by rfl

/-- Map cross-moment matrix $M_m = \int x m(x)^\top \, d\mu(x) \in \mathbb{R}^{d_x \times d_y}$. -/
def mapCrossMoment {dx dy : ℕ} (μ : Measure (Eucl dx)) (m : Eucl dx → Eucl dy) :
    Matrix (Fin dx) (Fin dy) ℝ :=
  Matrix.of fun i j ↦ ∫ x, x i * m x j ∂μ

/-- Entrywise evaluation of `mapCrossMoment`. -/
@[simp, grind =]
lemma mapCrossMoment_apply {dx dy : ℕ} (μ : Measure (Eucl dx)) (m : Eucl dx → Eucl dy)
    (i : Fin dx) (j : Fin dy) :
    mapCrossMoment μ m i j = ∫ x, x i * m x j ∂μ := by rfl

/-- Almost-everywhere congruence for `mapSecondMoment`. -/
lemma mapSecondMoment_congr_ae {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {m₁ m₂ : Eucl dx → Eucl dy} (h : m₁ =ᵐ[μ] m₂) :
    mapSecondMoment μ m₁ = mapSecondMoment μ m₂ := by
  ext j k
  exact integral_congr_ae (h.mono fun x hx ↦ by simp [hx])

/-- Almost-everywhere congruence for `mapCrossMoment`. -/
lemma mapCrossMoment_congr_ae {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {m₁ m₂ : Eucl dx → Eucl dy} (h : m₁ =ᵐ[μ] m₂) :
    mapCrossMoment μ m₁ = mapCrossMoment μ m₂ := by
  ext i j
  exact integral_congr_ae (h.mono fun x hx ↦ by simp [hx])

/-- $L^2$-class second-moment matrix $S_m$ on `Lp (Eucl dy) 2 μ`. -/
def lpSecondMoment {dx dy : ℕ} {μ : Measure (Eucl dx)} (m : Lp (Eucl dy) 2 μ) :
    Matrix (Fin dy) (Fin dy) ℝ :=
  mapSecondMoment μ m

/-- Definitional formula for `lpSecondMoment`. -/
lemma lpSecondMoment_def {dx dy : ℕ} {μ : Measure (Eucl dx)} (m : Lp (Eucl dy) 2 μ) :
    lpSecondMoment m = mapSecondMoment μ m := by rfl

/-- $L^2$-class cross-moment matrix $M_m$ on `Lp (Eucl dy) 2 μ`. -/
def lpCrossMoment {dx dy : ℕ} {μ : Measure (Eucl dx)} (m : Lp (Eucl dy) 2 μ) :
    Matrix (Fin dx) (Fin dy) ℝ :=
  mapCrossMoment μ m

/-- Definitional formula for `lpCrossMoment`. -/
lemma lpCrossMoment_def {dx dy : ℕ} {μ : Measure (Eucl dx)} (m : Lp (Eucl dy) 2 μ) :
    lpCrossMoment m = mapCrossMoment μ m := by rfl

/-- Symmetry (`IsHermitian`) of `mapSecondMoment μ m`. -/
theorem isHermitian_mapSecondMoment {dx dy : ℕ} (μ : Measure (Eucl dx))
    (m : Eucl dx → Eucl dy) :
    (mapSecondMoment μ m).IsHermitian := by
  ext j k
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- Positive semidefiniteness of `mapSecondMoment μ m` when $m \in L^2(\mu; \mathbb{R}^{d_y})$. -/
theorem posSemidef_mapSecondMoment {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {m : Eucl dx → Eucl dy} (hm : MemLp m 2 μ) :
    (mapSecondMoment μ m).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_mapSecondMoment μ m, fun v ↦ ?_⟩
  simp only [star_trivial]
  have hint : ∀ j k : Fin dy, Integrable (fun x ↦ v j * (m x j * m x k) * v k) μ := fun j k ↦
    ((integrable_coord_mul_of_memLp_two hm hm j k).const_mul (v j)).mul_const (v k)
  have hrew : v ⬝ᵥ mapSecondMoment μ m *ᵥ v =
      ∑ j : Fin dy, ∑ k : Fin dy, ∫ x, v j * (m x j * m x k) * v k ∂μ := by
    simp only [dotProduct, Matrix.mulVec, mapSecondMoment_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
  rw [hrew]
  have hsum : (∑ j : Fin dy, ∑ k : Fin dy, ∫ x, v j * (m x j * m x k) * v k ∂μ) =
      ∫ x, (∑ j : Fin dy, v j * m x j) ^ 2 ∂μ := by
    trans ∫ x, ∑ j : Fin dy, ∑ k : Fin dy, v j * (m x j * m x k) * v k ∂μ
    · rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun k _ ↦ hint j k).symm
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- Positive semidefiniteness of `secondMomentMatrix μ` when $\mathrm{id} \in L^2(\mu)$. -/
theorem posSemidef_secondMomentMatrix {d : ℕ} {μ : Measure (Eucl d)}
    (hμ : MemLp (id : Eucl d → Eucl d) 2 μ) :
    (secondMomentMatrix μ).PosSemidef :=
  posSemidef_mapSecondMoment (m := id) hμ

/-- Symmetry (`IsHermitian`) of `secondMomentMatrix μ`. -/
theorem isHermitian_secondMomentMatrix {d : ℕ} (μ : Measure (Eucl d)) :
    (secondMomentMatrix μ).IsHermitian :=
  isHermitian_mapSecondMoment μ id

/-- Trace of `mapSecondMoment μ m` equals $\int \lVert m(x) \rVert^2 \, d\mu(x)$. -/
theorem trace_mapSecondMoment {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {m : Eucl dx → Eucl dy} (hm : MemLp m 2 μ) :
    (mapSecondMoment μ m).trace = ∫ x, ‖m x‖ ^ 2 ∂μ := by
  simp only [Matrix.trace, Matrix.diag_apply, mapSecondMoment_apply]
  rw [← integral_finsetSum _ fun j _ ↦ integrable_coord_mul_of_memLp_two hm hm j j]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [eucl_norm_sq_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (sq (m x j)).symm

/-- Trace of `secondMomentMatrix μ` equals `secondMoment μ`. -/
theorem trace_secondMomentMatrix {d : ℕ} {μ : Measure (Eucl d)}
    (hμ : MemLp (id : Eucl d → Eucl d) 2 μ) :
    (secondMomentMatrix μ).trace = secondMoment μ :=
  trace_mapSecondMoment (m := id) hμ

/-! ### Spectral quantities $\lambda_{\max}(S)$ and $\lambda_{\min}(C)$ -/

/-- Largest eigenvalue $\lambda_{\max}(S)$ of a square real matrix $S$, represented via the
Euclidean operator norm $\lVert S \rVert_{\mathrm{op}}$ on $\mathbb{R}^d$ (which equals the
greatest real eigenvalue when $S \succeq 0$ and $d \ge 1$, and $0$ when $d = 0$). -/
def maxEigenvalue {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖

/-- Definitional formula for `maxEigenvalue`. -/
lemma maxEigenvalue_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenvalue S = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ := by rfl

/-- Nonnegativity of `maxEigenvalue S`. -/
lemma maxEigenvalue_nonneg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ maxEigenvalue S := by
  rw [maxEigenvalue_def]
  exact norm_nonneg _

/-- Agreement between `Matrix.toEuclideanCLM (𝕜 := ℝ) S v` and `S.toEuclideanLin v`. -/
lemma toEuclideanCLM_apply_eq_toEuclideanLin {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Eucl d) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) S v = S.toEuclideanLin v := by rfl

/-- Quadratic-form upper bound $\langle v, S v \rangle \le \lambda_{\max}(S) \lVert v \rVert^2$. -/
theorem inner_toEuclideanLin_le_maxEigenvalue {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Eucl d) :
    ⟪v, S.toEuclideanLin v⟫ ≤ maxEigenvalue S * ‖v‖ ^ 2 := by
  rw [← toEuclideanCLM_apply_eq_toEuclideanLin]
  calc ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫
      ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S v‖ :=
        real_inner_le_norm v (Matrix.toEuclideanCLM (𝕜 := ℝ) S v)
    _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).le_opNorm v) (norm_nonneg v)
    _ = maxEigenvalue S * ‖v‖ ^ 2 := by rw [maxEigenvalue_def]; ring

/-- For a positive semidefinite matrix $S$ in positive dimension $d \ge 1$, `maxEigenvalue S` is
the greatest element of `spectrum ℝ S`. -/
theorem isGreatest_spectrum_maxEigenvalue {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    IsGreatest (spectrum ℝ S) (maxEigenvalue S) := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  have hop : maxEigenvalue S = hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [maxEigenvalue_def]
    exact (@Matrix.l2_opNorm_toEuclideanCLM ℝ (Fin d) _ _ _ S).trans
      hS.l2_opNorm_eq_eigenvalues₀_zero
  rw [hop, hS.isHermitian.spectrum_real_eq_range_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  refine ⟨⟨e ⟨0, Fintype.card_pos⟩, ?_⟩, ?_⟩
  · simp [Matrix.IsHermitian.eigenvalues, e]
  · rintro _ ⟨i, rfl⟩
    exact hS.isHermitian.eigenvalues₀_antitone (Fin.zero_le (e.symm i))

/-- Smallest eigenvalue $\lambda_{\min}(C) = \inf \mathrm{spec}_{\mathbb{R}}(C)$ of a real
$d \times d$ matrix. -/
def minEigenvalue {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf (spectrum ℝ C)

/-- Definitional formula for `minEigenvalue`. -/
lemma minEigenvalue_def {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    minEigenvalue C = sInf (spectrum ℝ C) := by rfl

/-- On a nonempty Euclidean space $\mathbb{R}^d$ ($d \ge 1$), for any real symmetric matrix $C$,
`minEigenvalue C` bounds its Rayleigh quotient from below:
$\lambda_{\min}(C) \lVert v \rVert^2 \le \langle v, C v \rangle$. -/
theorem minEigenvalue_mul_norm_sq_le_inner {d : ℕ} [NeZero d]
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHermitian) (v : Eucl d) :
    minEigenvalue C * ‖v‖ ^ 2 ≤ ⟪v, C.toEuclideanLin v⟫ := by
  have hd : 0 < d := NeZero.pos d
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hspec : spectrum ℝ C = Set.range hC.eigenvalues := hC.spectrum_real_eq_range_eigenvalues
  have hbdd : BddBelow (spectrum ℝ C) := by
    rw [hspec]
    exact (Set.finite_range hC.eigenvalues).bddBelow
  have hle_eig : ∀ i : Fin d, minEigenvalue C ≤ hC.eigenvalues i := fun i ↦ by
    rw [minEigenvalue_def]
    exact csInf_le hbdd (by rw [hspec]; exact ⟨i, rfl⟩)
  let b := hC.eigenvectorBasis
  let c : Fin d → ℝ := fun i ↦ b.repr v i
  have hv_norm : ‖v‖ ^ 2 = ∑ i : Fin d, (c i) ^ 2 := by
    have h1 := (b.sum_sq_norm_inner_right v).symm
    simpa [c, OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using h1
  have hv_exp : v = ∑ i : Fin d, c i • b i := (b.sum_repr v).symm
  have hCb : ∀ i : Fin d, C.toEuclideanLin (b i) = hC.eigenvalues i • b i := fun i ↦ by
    simp [b, Matrix.toLpLin_apply, hC.mulVec_eigenvectorBasis, WithLp.toLp_smul]
  have hCv : C.toEuclideanLin v = ∑ i : Fin d, (c i * hC.eigenvalues i) • b i := by
    conv_lhs => rw [hv_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hCb i, smul_smul]
  rw [hv_norm, Finset.mul_sum]
  have hinner : ⟪v, C.toEuclideanLin v⟫ = ∑ i : Fin d, hC.eigenvalues i * (c i) ^ 2 := by
    have lhs_eq : ⟪v, C.toEuclideanLin v⟫ =
        ⟪∑ i : Fin d, c i • b i, ∑ j : Fin d, (c j * hC.eigenvalues j) • b j⟫ := by
      rw [← hv_exp, ← hCv]
    rw [lhs_eq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right]
      have hbi : ⟪b i, b i⟫ = 1 := by simp
      rw [hbi]
      ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right]
      have hbij : ⟪b i, b j⟫ = 0 := by simp [orthonormal_iff_ite.mp b.orthonormal, hji.symm]
      rw [hbij]
      ring
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hinner]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle_eig i) (sq_nonneg _)

/-! ### Conditional means, convex-order admissible maps, and weak GW / wIGW definitions -/

/-- Bochner barycenter $b(\rho) = \int y \, d\rho(y) \in \mathbb{R}^d$ of a Borel measure. -/
def measureBarycenter {d : ℕ} (ρ : Measure (Eucl d)) : Eucl d :=
  ∫ y, y ∂ρ

/-- Definitional formula for `measureBarycenter`. -/
lemma measureBarycenter_def {d : ℕ} (ρ : Measure (Eucl d)) :
    measureBarycenter ρ = ∫ y, y ∂ρ := by rfl

/-- Conditional mean map $m_\pi(x) = \int y \, d\pi_x(y) = \mathbb{E}_\pi[Y \mid X = x]$ defined via
the regular conditional kernel `π.condKernel` when $\pi$ is a finite measure (in particular for
every probability coupling $\pi \in \Pi(\mu, \nu)$), and $0$ otherwise. -/
def condMeanMap {dx dy : ℕ} (π : Measure (Eucl dx × Eucl dy)) (x : Eucl dx) : Eucl dy :=
  have := Classical.propDecidable (IsFiniteMeasure π)
  if h : IsFiniteMeasure π then
    have : IsFiniteMeasure π := h
    ∫ y, y ∂(π.condKernel x)
  else 0

/-- Pointwise evaluation of `condMeanMap` for a finite measure $\pi$. -/
@[simp, grind =]
lemma condMeanMap_apply {dx dy : ℕ} (π : Measure (Eucl dx × Eucl dy)) [IsFiniteMeasure π]
    (x : Eucl dx) :
    condMeanMap π x = ∫ y, y ∂(π.condKernel x) := by
  unfold condMeanMap
  split_ifs
  rfl

/-- Function-level predicate for an admissible mean map $m : \mathbb{R}^{d_x} \to \mathbb{R}^{d_y}$:
$m \in L^2(\mu; \mathbb{R}^{d_y})$ is Borel measurable and $m_\# \mu \preceq_{\mathrm{cx}} \nu$. -/
def IsAdmissibleMeanMap {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (m : Eucl dx → Eucl dy) : Prop :=
  Measurable m ∧ MemLp m 2 μ ∧ ConvexOrder (μ.map m) ν

/-- Equivalence characterization of `IsAdmissibleMeanMap`. -/
@[simp, grind =]
lemma isAdmissibleMeanMap_iff {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    {m : Eucl dx → Eucl dy} :
    IsAdmissibleMeanMap μ ν m ↔ Measurable m ∧ MemLp m 2 μ ∧ ConvexOrder (μ.map m) ν := by
  rfl

/-- Pushforward of $\mu$ along an $L^2(\mu)$ equivalence class $m \in L^2(\mu; \mathbb{R}^{d_y})$,
well-defined via `Measure.map` since any two representatives agree $\mu$-almost everywhere. -/
def lpPushforward {dx dy : ℕ} {μ : Measure (Eucl dx)} (m : Lp (Eucl dy) 2 μ) :
    Measure (Eucl dy) :=
  μ.map m

/-- Definitional formula for `lpPushforward`. -/
lemma lpPushforward_def {dx dy : ℕ} {μ : Measure (Eucl dx)} (m : Lp (Eucl dy) 2 μ) :
    lpPushforward m = μ.map m := by rfl

/-- Any representative $f$ of $m \in L^2(\mu; \mathbb{R}^{d_y})$ with $f =^{\mathrm{a.e.}}_\mu m$
induces the same pushforward measure `lpPushforward m`. -/
lemma lpPushforward_eq_map_of_ae_eq {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (m : Lp (Eucl dy) 2 μ) {f : Eucl dx → Eucl dy} (hf : (m : Eucl dx → Eucl dy) =ᵐ[μ] f) :
    lpPushforward m = μ.map f :=
  Measure.map_congr hf

/-- Admissible barycentric map set
$\mathcal{C}_\nu = \{ m \in L^2(\mu; \mathbb{R}^{d_y}) : m_\# \mu \preceq_{\mathrm{cx}} \nu \}$ in
the Hilbert space `Lp (Eucl dy) 2 μ`. -/
def admissibleMapSet {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    Set (Lp (Eucl dy) 2 μ) :=
  { m : Lp (Eucl dy) 2 μ | ConvexOrder (lpPushforward m) ν }

/-- Membership characterization for `admissibleMapSet`. -/
@[simp, grind =]
lemma mem_admissibleMapSet_iff {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    {m : Lp (Eucl dy) 2 μ} :
    m ∈ admissibleMapSet μ ν ↔ ConvexOrder (lpPushforward m) ν := by rfl

/-- Ordinary IGW coupling objective
$\iint (\langle x, x' \rangle - \langle y, y' \rangle)^2 \, d\pi(x, y) \, d\pi(x', y')$. -/
def igwCouplingObj {dx dy : ℕ} (π : Measure (Eucl dx × Eucl dy)) : ℝ :=
  ∫ q, (⟪q.1.1, q.2.1⟫ - ⟪q.1.2, q.2.2⟫) ^ 2 ∂(π.prod π)

/-- Definitional formula for `igwCouplingObj`. -/
lemma igwCouplingObj_def {dx dy : ℕ} (π : Measure (Eucl dx × Eucl dy)) :
    igwCouplingObj π = ∫ q, (⟪q.1.1, q.2.1⟫ - ⟪q.1.2, q.2.2⟫) ^ 2 ∂(π.prod π) := by rfl

/-- Squared ordinary inner-product Gromov–Wasserstein discrepancy $\mathrm{IGW}^2(\mu, \nu)$. -/
def igwSq {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : ℝ :=
  sInf (igwCouplingObj '' { π : Measure (Eucl dx × Eucl dy) | TauCeti.IsCoupling π μ ν })

/-- Definitional formula for `igwSq`. -/
lemma igwSq_def {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    igwSq μ ν =
      sInf (igwCouplingObj '' { π : Measure (Eucl dx × Eucl dy) | TauCeti.IsCoupling π μ ν }) := by
  rfl

/-- Ordinary inner-product Gromov–Wasserstein discrepancy $\mathrm{IGW}(\mu, \nu) \ge 0$. -/
def igw {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : ℝ :=
  Real.sqrt (igwSq μ ν)

/-- Definitional formula for `igw`. -/
lemma igw_def {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    igw μ ν = Real.sqrt (igwSq μ ν) := by rfl

/-- Bilinear optimal transport cost
$c_A(x, y) = -4 y^\top A^\top x = -4 \langle A^\top x, y \rangle$. -/
def bilinearOTCost {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    (x : Eucl dx) (y : Eucl dy) : ℝ :=
  -4 * ⟪y, Aᵀ.toEuclideanLin x⟫

/-- Pointwise evaluation of `bilinearOTCost`. -/
@[simp, grind =]
lemma bilinearOTCost_apply {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    (x : Eucl dx) (y : Eucl dy) :
    bilinearOTCost A x y = -4 * ⟪y, Aᵀ.toEuclideanLin x⟫ := by rfl

/-- Bilinear optimal transport value
$\mathsf{OT}_{c_A}(\mu, \nu) = \inf_{\pi \in \Pi(\mu, \nu)} \int c_A(x, y) \, d\pi(x, y)$. -/
def bilinearOT {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : ℝ :=
  sInf ((fun π : Measure (Eucl dx × Eucl dy) ↦ ∫ q, bilinearOTCost A q.1 q.2 ∂π) ''
    { π | TauCeti.IsCoupling π μ ν })

/-- Definitional formula for `bilinearOT`. -/
lemma bilinearOT_def {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ)
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    bilinearOT A μ ν =
      sInf ((fun π : Measure (Eucl dx × Eucl dy) ↦ ∫ q, bilinearOTCost A q.1 q.2 ∂π) ''
        { π | TauCeti.IsCoupling π μ ν }) := by rfl

/-- General conditional-law weak Gromov–Wasserstein discrepancy
$\mathrm{WGW}_{\mathfrak{C}}(\mu, \nu)$ on standard Borel spaces $(\mathcal{X}, \mathcal{Y})$ for an
extended-nonnegative lifted cost
$\mathfrak{C} : \mathbb{R} \times \mathcal{P}(\mathcal{Y})^2 \to [0, \infty]$. -/
def weakGW {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (cX : X → X → ℝ) (liftC : ℝ → Measure Y → Measure Y → ℝ≥0∞)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (hπ : TauCeti.IsCoupling π μ ν),
    have : IsFiniteMeasure π := hπ.isFiniteMeasure
    ∫⁻ p, liftC (cX p.1 p.2) (π.condKernel p.1) (π.condKernel p.2) ∂(μ.prod μ)

/-- Definitional formula for `weakGW`. -/
lemma weakGW_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (cX : X → X → ℝ) (liftC : ℝ → Measure Y → Measure Y → ℝ≥0∞)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) :
    weakGW cX liftC μ ν =
      ⨅ (π : Measure (X × Y)) (hπ : TauCeti.IsCoupling π μ ν),
        have : IsFiniteMeasure π := hπ.isFiniteMeasure
        ∫⁻ p, liftC (cX p.1 p.2) (π.condKernel p.1) (π.condKernel p.2) ∂(μ.prod μ) := by rfl

/-- Averaging conditional-law lift
$\mathfrak{C}_{\mathrm{GW}}(a, \rho, \rho') =
\iint \mathcal{L}(a, c_{\mathcal{Y}}(y, y')) \, d\rho(y) \, d\rho'(y')$. -/
def gwAveragedLift {Y : Type*} [MeasurableSpace Y]
    (lossL : ℝ → ℝ → ℝ≥0∞) (cY : Y → Y → ℝ)
    (a : ℝ) (ρ ρ' : Measure Y) : ℝ≥0∞ :=
  ∫⁻ q, lossL a (cY q.1 q.2) ∂(ρ.prod ρ')

/-- Definitional formula for `gwAveragedLift`. -/
lemma gwAveragedLift_def {Y : Type*} [MeasurableSpace Y]
    (lossL : ℝ → ℝ → ℝ≥0∞) (cY : Y → Y → ℝ)
    (a : ℝ) (ρ ρ' : Measure Y) :
    gwAveragedLift lossL cY a ρ ρ' = ∫⁻ q, lossL a (cY q.1 q.2) ∂(ρ.prod ρ') := by rfl

/-- Aggregating conditional-law lift
$\mathfrak{C}_D(a, \rho, \rho') = \mathcal{L}(a, D(\rho, \rho'))$. -/
def gwAggregatedLift {Y : Type*} [MeasurableSpace Y]
    (lossL : ℝ → ℝ → ℝ≥0∞) (relD : Measure Y → Measure Y → ℝ)
    (a : ℝ) (ρ ρ' : Measure Y) : ℝ≥0∞ :=
  lossL a (relD ρ ρ')

/-- Definitional formula for `gwAggregatedLift`. -/
lemma gwAggregatedLift_def {Y : Type*} [MeasurableSpace Y]
    (lossL : ℝ → ℝ → ℝ≥0∞) (relD : Measure Y → Measure Y → ℝ)
    (a : ℝ) (ρ ρ' : Measure Y) :
    gwAggregatedLift lossL relD a ρ ρ' = lossL a (relD ρ ρ') := by rfl

/-- Guarded barycentric conditional-law relation $D_{\mathrm{bar}}(\rho, \rho') =
\langle \int y \, d\rho(y), \int y' \, d\rho'(y') \rangle$ when both probability laws have finite
first moments, and $0$ otherwise. -/
def barycentricCondRelation {dy : ℕ} (ρ ρ' : Measure (Eucl dy)) : ℝ :=
  have := Classical.propDecidable (HasFiniteFirstMoment ρ ∧ HasFiniteFirstMoment ρ')
  if HasFiniteFirstMoment ρ ∧ HasFiniteFirstMoment ρ' then
    ⟪measureBarycenter ρ, measureBarycenter ρ'⟫
  else 0

/-- Evaluation of `barycentricCondRelation` under finite first moments. -/
lemma barycentricCondRelation_of_hasFiniteFirstMoment {dy : ℕ}
    {ρ ρ' : Measure (Eucl dy)} (hρ : HasFiniteFirstMoment ρ) (hρ' : HasFiniteFirstMoment ρ') :
    barycentricCondRelation ρ ρ' = ⟪measureBarycenter ρ, measureBarycenter ρ'⟫ := by
  unfold barycentricCondRelation
  split_ifs with h
  · rfl
  · exact absurd ⟨hρ, hρ'⟩ h

/-- Maximal covariance relation
$D_{\mathrm{MCov}}(\rho, \rho') =
\sup_{\omega \in \Pi(\rho, \rho')} \int \langle y, y' \rangle \, d\omega(y, y')$
on $\mathbb{R}^{d_y}$. -/
def maxCovRelation {dy : ℕ} (ρ ρ' : Measure (Eucl dy)) : ℝ :=
  sSup ((fun ω : Measure (Eucl dy × Eucl dy) ↦ ∫ q, ⟪q.1, q.2⟫ ∂ω) ''
    { ω | TauCeti.IsCoupling ω ρ ρ' })

/-- Definitional formula for `maxCovRelation`. -/
lemma maxCovRelation_def {dy : ℕ} (ρ ρ' : Measure (Eucl dy)) :
    maxCovRelation ρ ρ' =
      sSup ((fun ω : Measure (Eucl dy × Eucl dy) ↦ ∫ q, ⟪q.1, q.2⟫ ∂ω) ''
        { ω | TauCeti.IsCoupling ω ρ ρ' }) := by rfl

/-- 2-Wasserstein conditional-law relation $D_{W_2}(\rho, \rho') = W_2(\rho, \rho')$. -/
def wassersteinCondRelation {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (ρ ρ' : Measure Y) : ℝ :=
  (TauCeti.wassersteinEDist 2 ρ ρ').toReal

/-- Definitional formula for `wassersteinCondRelation`. -/
lemma wassersteinCondRelation_def {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (ρ ρ' : Measure Y) :
    wassersteinCondRelation ρ ρ' = (TauCeti.wassersteinEDist 2 ρ ρ').toReal := by rfl

/-- Kernel inner-product conditional-law relation
$D_k^{\mathrm{ip}}(\rho, \rho') = \langle \int \psi \, d\rho, \int \psi \, d\rho' \rangle$. -/
def kernelIPRelation {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : Y → H) (ρ ρ' : Measure Y) : ℝ :=
  ⟪∫ y, ψ y ∂ρ, ∫ y', ψ y' ∂ρ'⟫

/-- Definitional formula for `kernelIPRelation`. -/
lemma kernelIPRelation_def {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : Y → H) (ρ ρ' : Measure Y) :
    kernelIPRelation ψ ρ ρ' = ⟪∫ y, ψ y ∂ρ, ∫ y', ψ y' ∂ρ'⟫ := by rfl

/-- Maximum mean discrepancy conditional-law relation
$D_k^{\mathrm{MMD}}(\rho, \rho') = \lVert \int \psi \, d\rho - \int \psi \, d\rho' \rVert$. -/
def kernelMMDRelation {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ψ : Y → H) (ρ ρ' : Measure Y) : ℝ :=
  ‖(∫ y, ψ y ∂ρ) - ∫ y', ψ y' ∂ρ'‖

/-- Definitional formula for `kernelMMDRelation`. -/
lemma kernelMMDRelation_def {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ψ : Y → H) (ρ ρ' : Measure Y) :
    kernelMMDRelation ψ ρ ρ' = ‖(∫ y, ψ y ∂ρ) - ∫ y', ψ y' ∂ρ'‖ := by rfl

/-- Barycentric wIGW map objective
$\mathcal{J}_\mu(m) =
\iint (\langle x, x' \rangle - \langle m(x), m(x') \rangle)^2 \, d\mu(x) \, d\mu(x')$. -/
def wigwMapObj {dx dy : ℕ} (μ : Measure (Eucl dx)) (m : Eucl dx → Eucl dy) : ℝ :=
  ∫ p, (⟪p.1, p.2⟫ - ⟪m p.1, m p.2⟫) ^ 2 ∂(μ.prod μ)

/-- Definitional formula for `wigwMapObj`. -/
lemma wigwMapObj_def {dx dy : ℕ} (μ : Measure (Eucl dx)) (m : Eucl dx → Eucl dy) :
    wigwMapObj μ m = ∫ p, (⟪p.1, p.2⟫ - ⟪m p.1, m p.2⟫) ^ 2 ∂(μ.prod μ) := by rfl

/-- $L^2$-level wIGW map objective on `Lp (Eucl dy) 2 μ`. -/
def wigwLpObj {dx dy : ℕ} {μ : Measure (Eucl dx)} (m : Lp (Eucl dy) 2 μ) : ℝ :=
  wigwMapObj μ m

/-- Definitional formula for `wigwLpObj`. -/
lemma wigwLpObj_def {dx dy : ℕ} {μ : Measure (Eucl dx)} (m : Lp (Eucl dy) 2 μ) :
    wigwLpObj m = wigwMapObj μ m := by rfl

/-- Squared barycentric weak inner-product Gromov–Wasserstein discrepancy
$\mathrm{wIGW}_{\mathrm{bar}}^2(\mu, \nu) = \inf_{\pi \in \Pi(\mu, \nu)} \mathcal{J}_\mu(m_\pi)$. -/
def wigwSq {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : ℝ :=
  sInf ((fun π : Measure (Eucl dx × Eucl dy) ↦ wigwMapObj μ (condMeanMap π)) ''
    { π | TauCeti.IsCoupling π μ ν })

/-- Definitional formula for `wigwSq`. -/
lemma wigwSq_def {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    wigwSq μ ν =
      sInf ((fun π : Measure (Eucl dx × Eucl dy) ↦ wigwMapObj μ (condMeanMap π)) ''
        { π | TauCeti.IsCoupling π μ ν }) := by rfl

/-- Barycentric weak inner-product Gromov–Wasserstein discrepancy
$\mathrm{wIGW}_{\mathrm{bar}}(\mu, \nu) \ge 0$. -/
def wigw {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : ℝ :=
  Real.sqrt (wigwSq μ ν)

/-- Definitional formula for `wigw`. -/
lemma wigw_def {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    wigw μ ν = Real.sqrt (wigwSq μ ν) := by rfl

/-! ### Barycentric weak OT potentials, outer matrix balls, and ridge wIGW functionals -/

/-- Class $\mathcal{U}_2^{\mathrm{cvx}}$ of finite, continuous, convex potentials
$u : \mathbb{R}^{d_y} \to \mathbb{R}$ of at most quadratic growth
$|u(z)| \le C_u (1 + \lVert z \rVert^2)$. -/
def quadConvexPotentials (dy : ℕ) : Set (Eucl dy → ℝ) :=
  { u | Continuous u ∧ ConvexOn ℝ Set.univ u ∧
      ∃ C : ℝ, ∀ z : Eucl dy, |u z| ≤ C * (1 + ‖z‖ ^ 2) }

/-- Membership characterization for `quadConvexPotentials`. -/
@[simp, grind =]
lemma mem_quadConvexPotentials_iff {dy : ℕ} {u : Eucl dy → ℝ} :
    u ∈ quadConvexPotentials dy ↔
      Continuous u ∧ ConvexOn ℝ Set.univ u ∧
        ∃ C : ℝ, ∀ z : Eucl dy, |u z| ≤ C * (1 + ‖z‖ ^ 2) := by rfl

/-- Real-valued barycentric weak optimal transport primal value
$\mathsf{WT}_c^{\mathrm{bar}}(\mu, \nu) =
\inf_{\pi \in \Pi(\mu, \nu)} \int c(x, m_\pi(x)) \, d\mu(x)$. -/
def barycentricWOTCost {dx dy : ℕ} (c : Eucl dx → Eucl dy → ℝ)
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : ℝ :=
  sInf ((fun π : Measure (Eucl dx × Eucl dy) ↦ ∫ x, c x (condMeanMap π x) ∂μ) ''
    { π | TauCeti.IsCoupling π μ ν })

/-- Definitional formula for `barycentricWOTCost`. -/
lemma barycentricWOTCost_def {dx dy : ℕ} (c : Eucl dx → Eucl dy → ℝ)
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    barycentricWOTCost c μ ν =
      sInf ((fun π : Measure (Eucl dx × Eucl dy) ↦ ∫ x, c x (condMeanMap π x) ∂μ) ''
        { π | TauCeti.IsCoupling π μ ν }) := by rfl

/-- Infimal convolution transform
$Q_c u(x) = \inf_{z \in \mathbb{R}^{d_y}} \{ c(x, z) + u(z) \}$. -/
def barycentricQTransform {dx dy : ℕ} (c : Eucl dx → Eucl dy → ℝ)
    (u : Eucl dy → ℝ) (x : Eucl dx) : ℝ :=
  sInf (Set.range fun z : Eucl dy ↦ c x z + u z)

/-- Definitional formula for `barycentricQTransform`. -/
lemma barycentricQTransform_def {dx dy : ℕ} (c : Eucl dx → Eucl dy → ℝ)
    (u : Eucl dy → ℝ) (x : Eucl dx) :
    barycentricQTransform c u x = sInf (Set.range fun z : Eucl dy ↦ c x z + u z) := by rfl

/-- Outer Frobenius matrix ball
$\mathcal{A}_2(\mu, \nu) =
\{ A \in \mathbb{R}^{d_x \times d_y} : \lVert A \rVert_F \le \sqrt{M_2(\mu) M_2(\nu)} \}$. -/
def outerBallA {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    Set (Matrix (Fin dx) (Fin dy) ℝ) :=
  { A | ‖A‖ ≤ Real.sqrt (secondMoment μ * secondMoment ν) }

/-- Membership characterization for `outerBallA`. -/
@[simp, grind =]
lemma mem_outerBallA_iff {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    {A : Matrix (Fin dx) (Fin dy) ℝ} :
    A ∈ outerBallA μ ν ↔ ‖A‖ ≤ Real.sqrt (secondMoment μ * secondMoment ν) := by rfl

/-- Outer positive-semidefinite Frobenius ball
$\mathcal{B}_2(\nu) = \{ B \in \mathbb{S}_+^{d_y} : \lVert B \rVert_F \le M_2(\nu) \}$. -/
def outerBallB {dy : ℕ} (ν : Measure (Eucl dy)) : Set (Matrix (Fin dy) (Fin dy) ℝ) :=
  { B | B.PosSemidef ∧ ‖B‖ ≤ secondMoment ν }

/-- Membership characterization for `outerBallB`. -/
@[simp, grind =]
lemma mem_outerBallB_iff {dy : ℕ} {ν : Measure (Eucl dy)} {B : Matrix (Fin dy) (Fin dy) ℝ} :
    B ∈ outerBallB ν ↔ B.PosSemidef ∧ ‖B‖ ≤ secondMoment ν := by rfl

/-- Ridge curvature matrix $C_{B, \varepsilon} = 2 B + \varepsilon I_{d_y}$. -/
def ridgeMatrix {dy : ℕ} (B : Matrix (Fin dy) (Fin dy) ℝ) (ε : ℝ) :
    Matrix (Fin dy) (Fin dy) ℝ :=
  (2 : ℝ) • B + ε • (1 : Matrix (Fin dy) (Fin dy) ℝ)

/-- Definitional formula for `ridgeMatrix`. -/
lemma ridgeMatrix_def {dy : ℕ} (B : Matrix (Fin dy) (Fin dy) ℝ) (ε : ℝ) :
    ridgeMatrix B ε = (2 : ℝ) • B + ε • (1 : Matrix (Fin dy) (Fin dy) ℝ) := by rfl

/-- Unregularized fixed-matrix quadratic cost
$c_{A, B}^0(x, z) = 2 \langle z, B z \rangle - 4 \langle A^\top x, z \rangle$. -/
def unregCost {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (x : Eucl dx) (z : Eucl dy) : ℝ :=
  2 * ⟪z, B.toEuclideanLin z⟫ - 4 * ⟪z, Aᵀ.toEuclideanLin x⟫

/-- Definitional formula for `unregCost`. -/
lemma unregCost_def {dx dy : ℕ} (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (x : Eucl dx) (z : Eucl dy) :
    unregCost A B x z = 2 * ⟪z, B.toEuclideanLin z⟫ - 4 * ⟪z, Aᵀ.toEuclideanLin x⟫ := by rfl

/-- Ridge-regularized fixed-matrix quadratic cost
$c_{A, B}^\varepsilon(x, z) =
\langle z, (2B + \varepsilon I) z \rangle - 4 \langle A^\top x, z \rangle$. -/
def ridgeCost {dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Eucl dx) (z : Eucl dy) : ℝ :=
  ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫ - 4 * ⟪z, Aᵀ.toEuclideanLin x⟫

/-- Definitional formula for `ridgeCost`. -/
lemma ridgeCost_def {dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Eucl dx) (z : Eucl dy) :
    ridgeCost ε A B x z = ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫ - 4 * ⟪z, Aᵀ.toEuclideanLin x⟫ :=
  by rfl

/-- Decomposition
$c_{A, B}^\varepsilon(x, z) = c_{A, B}^0(x, z) + \varepsilon \lVert z \rVert^2$. -/
lemma ridgeCost_eq_unregCost_add {dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Eucl dx) (z : Eucl dy) :
    ridgeCost ε A B x z = unregCost A B x z + ε * ‖z‖ ^ 2 := by
  have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin z = z := by simp
  simp only [ridgeCost, unregCost, ridgeMatrix, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Squared ridge-regularized barycentric weak inner-product GW discrepancy
$\mathrm{wIGW}_{\mathrm{bar}, \varepsilon}^2(\mu, \nu)$. -/
def wigwRidgeSq {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : ℝ :=
  sInf ((fun π : Measure (Eucl dx × Eucl dy) ↦
      wigwMapObj μ (condMeanMap π) + ε * ∫ x, ‖condMeanMap π x‖ ^ 2 ∂μ) ''
    { π | TauCeti.IsCoupling π μ ν })

/-- Definitional formula for `wigwRidgeSq`. -/
lemma wigwRidgeSq_def {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    wigwRidgeSq ε μ ν =
      sInf ((fun π : Measure (Eucl dx × Eucl dy) ↦
          wigwMapObj μ (condMeanMap π) + ε * ∫ x, ‖condMeanMap π x‖ ^ 2 ∂μ) ''
        { π | TauCeti.IsCoupling π μ ν }) := by rfl

/-- Ridge-regularized barycentric weak inner-product GW discrepancy
$\mathrm{wIGW}_{\mathrm{bar}, \varepsilon}(\mu, \nu) \ge 0$. -/
def wigwRidge {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : ℝ :=
  Real.sqrt (wigwRidgeSq ε μ ν)

/-- Definitional formula for `wigwRidge`. -/
lemma wigwRidge_def {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    wigwRidge ε μ ν = Real.sqrt (wigwRidgeSq ε μ ν) := by rfl

/-- Fixed-matrix ridge weak optimal transport block $\mathsf{W}_{A, B}^\varepsilon(\mu, \nu)$. -/
def ridgeWOT {dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : ℝ :=
  barycentricWOTCost (ridgeCost ε A B) μ ν

/-- Definitional formula for `ridgeWOT`. -/
lemma ridgeWOT_def {dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    ridgeWOT ε A B μ ν = barycentricWOTCost (ridgeCost ε A B) μ ν := by rfl

/-- Ridge infimal convolution transform
$Q_{A, B}^{(\varepsilon)} u(x) =
\inf_{z \in \mathbb{R}^{d_y}} \{ u(z) + c_{A, B}^\varepsilon(x, z) \}$. -/
def ridgeQTransform {dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (u : Eucl dy → ℝ) (x : Eucl dx) : ℝ :=
  sInf (Set.range fun z : Eucl dy ↦ u z + ridgeCost ε A B x z)

/-- Definitional formula for `ridgeQTransform`. -/
lemma ridgeQTransform_def {dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (u : Eucl dy → ℝ) (x : Eucl dx) :
    ridgeQTransform ε A B u x = sInf (Set.range fun z : Eucl dy ↦ u z + ridgeCost ε A B x z) := by
  rfl

/-- Agreement between `ridgeQTransform` and `barycentricQTransform (ridgeCost ε A B)`. -/
lemma ridgeQTransform_eq_barycentricQTransform {dx dy : ℕ} (ε : ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : Eucl dy → ℝ) (x : Eucl dx) :
    ridgeQTransform ε A B u x = barycentricQTransform (ridgeCost ε A B) u x := by
  simp only [ridgeQTransform, barycentricQTransform]
  congr 1
  ext r
  simp [add_comm]

/-- Unregularized joint map-matrix functional
$\mathcal{H}_0(m, A, B) =
2 \lVert A \rVert_F^2 - \lVert B \rVert_F^2 + \int c_{A, B}^0(x, m(x)) \, d\mu(x)$. -/
def unregMapMatrixFunc {dx dy : ℕ} (μ : Measure (Eucl dx))
    (m : Lp (Eucl dy) 2 μ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) : ℝ :=
  2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + ∫ x, unregCost A B x (m x) ∂μ

/-- Definitional formula for `unregMapMatrixFunc`. -/
lemma unregMapMatrixFunc_def {dx dy : ℕ} (μ : Measure (Eucl dx))
    (m : Lp (Eucl dy) 2 μ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) :
    unregMapMatrixFunc μ m A B = 2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + ∫ x, unregCost A B x (m x) ∂μ := by rfl

/-- Ridge-regularized joint map-matrix functional
$\mathcal{H}_\varepsilon(m, A, B) =
2 \lVert A \rVert_F^2 - \lVert B \rVert_F^2 + \int c_{A, B}^\varepsilon(x, m(x)) \, d\mu(x)$. -/
def ridgeMapMatrixFunc {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx))
    (m : Lp (Eucl dy) 2 μ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) : ℝ :=
  2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + ∫ x, ridgeCost ε A B x (m x) ∂μ

/-- Definitional formula for `ridgeMapMatrixFunc`. -/
lemma ridgeMapMatrixFunc_def {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx))
    (m : Lp (Eucl dy) 2 μ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) :
    ridgeMapMatrixFunc ε μ m A B = 2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + ∫ x, ridgeCost ε A B x (m x) ∂μ := by
  rfl

/-- Outer ridge envelope functional
$F_\varepsilon(A, B) =
2 \lVert A \rVert_F^2 - \lVert B \rVert_F^2 + \mathsf{W}_{A, B}^\varepsilon(\mu, \nu)$. -/
def ridgeEnvelope {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) : ℝ :=
  2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + ridgeWOT ε A B μ ν

/-- Definitional formula for `ridgeEnvelope`. -/
lemma ridgeEnvelope_def {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    ridgeEnvelope ε μ ν A B = 2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + ridgeWOT ε A B μ ν := by rfl

/-- Ridge convex-potential dual functional
$\mathcal{D}_\varepsilon(A, B, u) =
2 \lVert A \rVert_F^2 - \lVert B \rVert_F^2 - \int u \, d\nu +
\int Q_{A, B}^{(\varepsilon)} u \, d\mu$. -/
def ridgeDualFunc {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : Eucl dy → ℝ) : ℝ :=
  2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - (∫ y, u y ∂ν) + ∫ x, ridgeQTransform ε A B u x ∂μ

/-- Definitional formula for `ridgeDualFunc`. -/
lemma ridgeDualFunc_def {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : Eucl dy → ℝ) :
    ridgeDualFunc ε μ ν A B u =
      2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - (∫ y, u y ∂ν) + ∫ x, ridgeQTransform ε A B u x ∂μ := by rfl

/-- Projected $A$–$B$ outer solver state tracking current $(A, B, P)$
and best-so-far direct ridge primal record $(J_{\mathrm{best}}, P_{\mathrm{best}},
A_{\mathrm{best}}, B_{\mathrm{best}})$ (`J_best : EReal` initialized at `⊤ = +∞`). -/
structure ImplementedABState (n p dx dy : ℕ) where
  /-- Current cross-moment variable $A$. -/
  A : Matrix (Fin dx) (Fin dy) ℝ
  /-- Current second-moment variable $B$. -/
  B : Matrix (Fin dy) (Fin dy) ℝ
  /-- Current coupling matrix $P$. -/
  P : Matrix (Fin n) (Fin p) ℝ
  /-- Best retained direct ridge primal value $J_{\mathrm{best}} \in (-\infty, +\infty]$. -/
  J_best : EReal
  /-- Coupling $P_{\mathrm{best}}$ attaining $J_{\mathrm{best}}$. -/
  P_best : Matrix (Fin n) (Fin p) ℝ
  /-- Cross-moment matrix $A_{\mathrm{best}}$ retained with $P_{\mathrm{best}}$. -/
  A_best : Matrix (Fin dx) (Fin dy) ℝ
  /-- Second-moment matrix $B_{\mathrm{best}}$ retained with $P_{\mathrm{best}}$. -/
  B_best : Matrix (Fin dy) (Fin dy) ℝ

end Papers.arxiv_2608_25145

end
