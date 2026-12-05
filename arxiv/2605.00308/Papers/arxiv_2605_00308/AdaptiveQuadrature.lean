module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.TensorBox.Error
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Adaptive Anisotropic Composite Quadratures

Formalization of Section 4 (introduction), Section 4.1, and the anisotropic box quadrature error
estimate of Santiago Badia and Kishore Nori,
*Adaptive anisotropic composite quadratures for residual minimisation in neural PDE approximations*,
`arXiv:2605.00308`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_00308`:

* `omegaResidualIntegral`, `omegaResidualLoss`: model domain integral $I_\omega(f) = \int_\omega
  f\,\mathrm{d}\mu$ and loss contribution $\mathscr{J}_\omega = I_\omega(f)^{1/p}$, with partition
  additivity `omegaResidualIntegral_biUnion_finset`.
* `pullbackQuadEval`, `pullbackQuadEval_boxAffineMap_eq_boxEval`,
  `pullbackQuadEval_boxAffineMap_det_eq_boxEval`: pullback quadrature rule
  $Q_K(f) = \widehat{Q}(f \circ F_K \cdot J_K)$ and equivalence with `Quadrature.boxEval` on
  axis-aligned boxes.
* `anisotropic_box_quad_error_gaussLegendre_paper`, `anisotropic_box_quad_error_fin_two_scaling`:
  anisotropic error bound for tensor-product Gauss–Legendre quadrature on axis-aligned boxes and its
  `d = 2` anisotropic scaling corollary.
* `cellErrorEst`, `globalErrorEst`, `IsEfficientReliableQuad`,
  `instIsEfficientReliableQuadUnitSquare`, `instIsEfficientReliableQuadTwoCellQuartic`: cellwise
  and global quadrature error indicators, the efficiency-reliability assumption `(A1')`, a 2D
  exact-reference instantiation on `[0, 1]^2` (`c_eff = C_rel = 1`), and a 2-cell non-exact
  reference instantiation on `[0, 1] × [0, 1/2]` and `[0, 1] × [1/2, 1]` for `f(x) = x₁^4` with
  `Q' K ≠ I K` on both cells and `0 < c_eff = 1/2 < 1 < 2 = C_rel`
  (`rel_pert_twoCellQuartic_witness`).
* `abs_rpow_inv_sub_rpow_inv_le`, `compositeExactLoss`, `compositeQuadLoss`,
  `rel_pert_of_isEfficientReliableQuad`, `abs_stopping_criterion_of_isEfficientReliableQuad`:
  subadditivity of $x \mapsto x^{1/p}$ for $p \ge 1$, the implication from local `(A1')` and the
  relative stopping criterion to the global relative perturbation bound `(A1)`, and the combined
  absolute-relative stopping criterion.

## Source correspondence

* `adaptive-quad.tex`:
  * Section 4 intro (`lines 45–50`): `omegaResidualIntegral`, `omegaResidualLoss`.
  * Section 4.1 (`\label{subsec:anisotropic-adaptive-quadratures}`, `lines 52–75`), equation
    `\label{eq:def-QK}`: `omegaResidualIntegral_biUnion_finset`, `pullbackQuadEval`,
    `pullbackQuadEval_boxAffineMap_eq_boxEval`.
  * `quad-error.tex` (`\label{lem:anisotropic-box-quad-error}`, `lines 25–37`):
    `anisotropic_box_quad_error_gaussLegendre_paper`, `anisotropic_box_quad_error_fin_two_scaling`.
  * Section 4.1 (`lines 78–102`), `\label{eq:local_quad_reliability}` (`(A1')`):
    `cellErrorEst`, `globalErrorEst`, `IsEfficientReliableQuad`,
    `instIsEfficientReliableQuadUnitSquare`, `instIsEfficientReliableQuadTwoCellQuartic`.
  * Section 4.1 (`\label{lemma:A1prime-implies-A1}`,
    `lines 110–154`): `abs_rpow_inv_sub_rpow_inv_le`, `compositeExactLoss`, `compositeQuadLoss`,
    `rel_pert_of_isEfficientReliableQuad`.
  * Section 4.1 Remarks (`\label{eq:abs-stopping-criterion}`, `lines 156–173`):
    `abs_stopping_criterion_of_isEfficientReliableQuad`.

## Formalization Notes

* `quad-error.tex:26, 29, 32` (`arXiv:2605.00308`): states
  `\label{lem:anisotropic-box-quad-error}` under Sobolev $f \in H^{p+1}(K)$ while evaluating
  pointwise quadrature $Q_K(f)$ and the $L^\infty(K)$ derivative norm
  $\|D^\alpha f\|_{L^\infty(K)}$; see `QuadRegularityCounterexamples.lean`
  (`h1_not_bdd_coordDeriv_unitSquare`, `h1_unbounded_unitCube`,
  `quad_not_invariant_on_h1_ae_class_unitCube`) and `README.md#formalization-notes`. In
  `anisotropic_box_quad_error_gaussLegendre_paper`, regularity is strengthened to `ContinuousOn`,
  `ContDiffOn`, and `BddAbove` matching `Quadrature.anisotropic_box_quad_error_gaussLegendre`.
-/

@[expose] public section

namespace Papers.arxiv_2605_00308

open MeasureTheory

/-! ### Model residual integral and loss contribution -/

section ModelLoss

/-- Domain integral contribution `I_ω(f) = ∫ x in ω, f x ∂μ`. -/
noncomputable def omegaResidualIntegral {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (ω : Set E) (f : E → ℝ) : ℝ :=
  ∫ x in ω, f x ∂μ

theorem omegaResidualIntegral_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (ω : Set E) :
    omegaResidualIntegral μ ω = fun f ↦ ∫ x in ω, f x ∂μ := rfl

@[simp, grind =]
theorem omegaResidualIntegral_apply {E : Type*} [MeasurableSpace E] (μ : Measure E) (ω : Set E)
    (f : E → ℝ) : omegaResidualIntegral μ ω f = ∫ x in ω, f x ∂μ := rfl

/-- Nonnegativity of `omegaResidualIntegral` for a.e. nonnegative integrands on `ω`. -/
theorem omegaResidualIntegral_nonneg_of_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ω : Set E} {f : E → ℝ} (hf : 0 ≤ᵐ[μ.restrict ω] f) :
    0 ≤ omegaResidualIntegral μ ω f :=
  setIntegral_nonneg_of_ae_restrict hf

/-- Nonnegativity of `omegaResidualIntegral` for everywhere nonnegative integrands on a
measurable set `ω`. -/
theorem omegaResidualIntegral_nonneg {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ω : Set E} (hω : MeasurableSet ω) {f : E → ℝ} (hf : ∀ x ∈ ω, 0 ≤ f x) :
    0 ≤ omegaResidualIntegral μ ω f :=
  setIntegral_nonneg hω hf

/-- Additivity of `omegaResidualIntegral` over a finite pairwise-disjoint measurable partition. -/
theorem omegaResidualIntegral_biUnion_finset {ι E : Type*} [MeasurableSpace E] {μ : Measure E}
    (T : Finset ι) {cell : ι → Set E} (hmeas : ∀ K ∈ T, MeasurableSet (cell K))
    (hdisj : Set.Pairwise (T : Set ι) (Function.onFun Disjoint cell)) {f : E → ℝ}
    (hf : ∀ K ∈ T, IntegrableOn f (cell K) μ) :
    omegaResidualIntegral μ (⋃ K ∈ T, cell K) f =
      ∑ K ∈ T, omegaResidualIntegral μ (cell K) f := by
  simpa [omegaResidualIntegral_apply] using integral_biUnion_finset T hmeas hdisj hf

/-- Residual loss contribution `𝒥_ω(f) = (∫ x in ω, f x ∂μ) ^ (1 / p)`. -/
noncomputable def omegaResidualLoss {E : Type*} [MeasurableSpace E] (μ : Measure E) (ω : Set E)
    (f : E → ℝ) (p : ℝ) : ℝ :=
  (omegaResidualIntegral μ ω f) ^ (1 / p)

theorem omegaResidualLoss_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (ω : Set E)
    (f : E → ℝ) (p : ℝ) :
    omegaResidualLoss μ ω f p = (omegaResidualIntegral μ ω f) ^ (1 / p) := rfl

@[simp, grind =]
theorem omegaResidualLoss_apply {E : Type*} [MeasurableSpace E] (μ : Measure E) (ω : Set E)
    (f : E → ℝ) (p : ℝ) :
    omegaResidualLoss μ ω f p = (∫ x in ω, f x ∂μ) ^ (1 / p) := rfl

/-- Nonnegativity of `omegaResidualLoss` whenever `0 ≤ omegaResidualIntegral μ ω f`. -/
theorem omegaResidualLoss_nonneg {E : Type*} [MeasurableSpace E] {μ : Measure E} {ω : Set E}
    {f : E → ℝ} (hf : 0 ≤ omegaResidualIntegral μ ω f) (p : ℝ) :
    0 ≤ omegaResidualLoss μ ω f p :=
  Real.rpow_nonneg hf (1 / p)

/-- Nonnegativity of `omegaResidualLoss` for a.e. nonnegative integrands on `ω`. -/
theorem omegaResidualLoss_nonneg_of_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ω : Set E} {f : E → ℝ} (hf : 0 ≤ᵐ[μ.restrict ω] f) (p : ℝ) :
    0 ≤ omegaResidualLoss μ ω f p :=
  omegaResidualLoss_nonneg (omegaResidualIntegral_nonneg_of_ae hf) p

/-- Nonnegativity of `omegaResidualLoss` for everywhere nonnegative integrands on a measurable
set `ω`. -/
theorem omegaResidualLoss_nonneg_of_nonneg {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ω : Set E} (hω : MeasurableSet ω) {f : E → ℝ} (hf : ∀ x ∈ ω, 0 ≤ f x) (p : ℝ) :
    0 ≤ omegaResidualLoss μ ω f p :=
  omegaResidualLoss_nonneg (omegaResidualIntegral_nonneg hω hf) p

end ModelLoss

/-! ### Pullback quadrature rule and affine box equivalence -/

section PullbackQuadrature

/-- Pullback quadrature rule `Q_K(f) = Q_hat (fun x ↦ f (F_K x) * J_K x)` on a mapped element
`K = F_K(K_hat)`. -/
def pullbackQuadEval {d : ℕ} (Q_hat : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (F_K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J_K f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Q_hat (fun x ↦ f (F_K x) * J_K x)

theorem pullbackQuadEval_def {d : ℕ} (Q_hat : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (F_K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J_K : EuclideanSpace ℝ (Fin d) → ℝ) :
    pullbackQuadEval Q_hat F_K J_K = fun f ↦ Q_hat (fun x ↦ f (F_K x) * J_K x) := rfl

@[simp, grind =]
theorem pullbackQuadEval_apply {d : ℕ} (Q_hat : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (F_K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J_K f : EuclideanSpace ℝ (Fin d) → ℝ) :
    pullbackQuadEval Q_hat F_K J_K f = Q_hat (fun x ↦ f (F_K x) * J_K x) := rfl

/-- On an axis-aligned box `[a, b]`, pulling back a tensor-product unit rule along
`FiniteElement.boxAffineMap a b` with constant Jacobian determinant `∏ i, (b i - a i)` agrees
with `Quadrature.boxEval`. -/
theorem pullbackQuadEval_boxAffineMap_eq_boxEval {d : ℕ} {n : Fin d → ℕ}
    (rules : ∀ i : Fin d, Quadrature.UnitRule (n i)) (a b : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    pullbackQuadEval (Quadrature.tensorProdEval rules) (FiniteElement.boxAffineMap a b)
        (fun _ ↦ ∏ i : Fin d, (b i - a i)) f =
      Quadrature.boxEval rules a b f := by
  rw [pullbackQuadEval_apply, Quadrature.boxEval_eq_tensorProdEval_jacobian]
  exact Quadrature.tensorProdEval_congr rules fun _ ↦ by simp [smul_eq_mul, mul_comm]

/-- Determinant form of `pullbackQuadEval_boxAffineMap_eq_boxEval` using the linear scaling
`FiniteElement.boxLinearEquiv hab` when `∀ i, a i < b i`. -/
theorem pullbackQuadEval_boxAffineMap_det_eq_boxEval {d : ℕ} {n : Fin d → ℕ}
    (rules : ∀ i : Fin d, Quadrature.UnitRule (n i)) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    pullbackQuadEval (Quadrature.tensorProdEval rules) (FiniteElement.boxAffineMap a b)
        (fun _ ↦ LinearMap.det ((FiniteElement.boxLinearEquiv hab :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap)) f =
      Quadrature.boxEval rules a b f := by
  rw [pullbackQuadEval_apply, Quadrature.boxEval_eq_tensorProdEval_det rules hab]

/-- Pullback of `Quadrature.tensorGaussLegendreEval d k` along `FiniteElement.boxAffineMap a b`
equals `Quadrature.boxGaussLegendreEval d k a b`. -/
theorem pullbackQuadEval_tensorGaussLegendre_eq_boxGaussLegendre (d k : ℕ) (a b : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    pullbackQuadEval (Quadrature.tensorGaussLegendreEval d k) (FiniteElement.boxAffineMap a b)
        (fun _ ↦ ∏ i : Fin d, (b i - a i)) f =
      Quadrature.boxGaussLegendreEval d k a b f := by
  rw [Quadrature.boxGaussLegendreEval_apply, ← pullbackQuadEval_boxAffineMap_eq_boxEval]
  rfl

end PullbackQuadrature

/-! ### Anisotropic box quadrature error estimate -/

section AnisotropicBoxError

/-- **Anisotropic quadrature error for axis-aligned boxes**: for any dimension `d` and degree `p`,
there exists a constant `C > 0` depending only on `d` and `p` such that for every Gauss–Legendre
order `k` with `p ≤ 2 * k + 1`, every axis-aligned box `K = ∏ i, [a_i, a_i + h_i]` with
`h_i > 0`, and every integrand `f` continuous on `K`, `C^{p+1}` on the interior, and with
bounded `(p + 1)`-st coordinate derivatives `Quadrature.coordDeriv f α`,
`|∫_K f(x) dx - Q_K(f)| ≤ C * ∑_{|α| = p + 1} (∏ i, h_i ^ (α_i + 1)) * sup_{int K} |D^α f|`. -/
theorem anisotropic_box_quad_error_gaussLegendre_paper (d p : ℕ) :
    ∃ C > 0, ∀ (k : ℕ), p ≤ 2 * k + 1 → ∀ (a h : Fin d → ℝ), (∀ i, 0 < h i) →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f (TauCeti.PDE.closedBox a (a + h)) →
        ContDiffOn ℝ (p + 1) f (FiniteElement.openBox a (a + h)) →
        (∀ α ∈ Finset.piAntidiag Finset.univ (p + 1),
          BddAbove ((fun y ↦ |Quadrature.coordDeriv f α y|) ''
            (FiniteElement.openBox a (a + h) : Set (EuclideanSpace ℝ (Fin d))))) →
        |(∫ y in TauCeti.PDE.closedBox a (a + h), f y) -
            Quadrature.boxGaussLegendreEval d k a (a + h) f| ≤
          C * ∑ α ∈ Finset.piAntidiag Finset.univ (p + 1),
            (∏ i : Fin d, h i ^ (α i + 1)) *
              sSup ((fun y ↦ |Quadrature.coordDeriv f α y|) ''
                (FiniteElement.openBox a (a + h) : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨C, hC_pos, hbound⟩ := Quadrature.anisotropic_box_quad_error_gaussLegendre d p
  refine ⟨C, hC_pos, fun k hk a h hh f hf_cont hf_cd hbdd ↦ ?_⟩
  have hab : ∀ i : Fin d, a i ≤ (a + h) i := fun i ↦ by simp [(hh i).le]
  rw [← Quadrature.integral_openBox_eq_integral_closedBox hab]
  exact hbound k hk a h hh f hf_cont hf_cd hbdd

/-- Concrete `d = 2` anisotropic scaling corollary on `[0, 1] × [0, h₂]` (`h₂ > 0`): the
`(k + 1)^2`-point Gauss–Legendre error on `f(x) = x 1 ^ (2 * k + 2)` scales as `O(h₂ ^ (2 * k + 3))`
independently of the horizontal edge length `1`. -/
theorem anisotropic_box_quad_error_fin_two_scaling (k : ℕ) {h₂ : ℝ} (hh₂ : 0 < h₂) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1 ^ (2 * k + 2)
    |(∫ y in TauCeti.PDE.closedBox (0 : Fin 2 → ℝ) ![1, h₂], f y) -
        Quadrature.boxGaussLegendreEval 2 k 0 ![1, h₂] f| ≤
      (1 / 2 : ℝ) ^ (2 * k + 1) * h₂ ^ (2 * k + 3) := by
  intro f
  have hab : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i ≤ ![1, h₂] i := fun i ↦ by
    fin_cases i <;> [exact zero_le_one; exact hh₂.le]
  rw [← Quadrature.integral_openBox_eq_integral_closedBox hab]
  exact Quadrature.boxGaussLegendreEval_fin_two_anisotropic_scaling_witness k hh₂

end AnisotropicBoxError

/-! ### Cellwise estimator and efficiency-reliability condition `(A1')` -/

section CellwiseEstimator

/-- Cellwise quadrature error estimator `δ_K = |Q'_K - Q_K|` between a reference quadrature `Q'`
and a primal quadrature `Q` on cell `K`. -/
def cellErrorEst {ι : Type*} (Q Q' : ι → ℝ) (K : ι) : ℝ := |Q' K - Q K|

theorem cellErrorEst_def {ι : Type*} (Q Q' : ι → ℝ) :
    cellErrorEst Q Q' = fun K ↦ |Q' K - Q K| := rfl

@[simp, grind =]
theorem cellErrorEst_apply {ι : Type*} (Q Q' : ι → ℝ) (K : ι) :
    cellErrorEst Q Q' K = |Q' K - Q K| := rfl

/-- Nonnegativity of `cellErrorEst`. -/
theorem cellErrorEst_nonneg {ι : Type*} (Q Q' : ι → ℝ) (K : ι) :
    0 ≤ cellErrorEst Q Q' K :=
  abs_nonneg _

/-- Symmetry of `cellErrorEst` in the primal and reference quadratures. -/
theorem cellErrorEst_comm {ι : Type*} (Q Q' : ι → ℝ) (K : ι) :
    cellErrorEst Q' Q K = cellErrorEst Q Q' K :=
  abs_sub_comm _ _

/-- Global quadrature error estimator `δ = ∑ K ∈ T, δ_K` over a finite cell partition `T`. -/
def globalErrorEst {ι : Type*} (T : Finset ι) (Q Q' : ι → ℝ) : ℝ :=
  ∑ K ∈ T, cellErrorEst Q Q' K

theorem globalErrorEst_def {ι : Type*} (T : Finset ι) (Q Q' : ι → ℝ) :
    globalErrorEst T Q Q' = ∑ K ∈ T, cellErrorEst Q Q' K := rfl

@[simp, grind =]
theorem globalErrorEst_apply {ι : Type*} (T : Finset ι) (Q Q' : ι → ℝ) :
    globalErrorEst T Q Q' = ∑ K ∈ T, |Q' K - Q K| := rfl

/-- Nonnegativity of `globalErrorEst`. -/
theorem globalErrorEst_nonneg {ι : Type*} (T : Finset ι) (Q Q' : ι → ℝ) :
    0 ≤ globalErrorEst T Q Q' :=
  Finset.sum_nonneg fun K _ ↦ cellErrorEst_nonneg Q Q' K

/-- Local quadrature efficiency-and-reliability condition `(A1')`: there exist `c_eff > 0` and
`C_rel > 0` such that `c_eff * δ_K ≤ |I_K - Q_K| ≤ C_rel * δ_K` for every `K ∈ T`. -/
class IsEfficientReliableQuad {ι : Type*} (T : Finset ι) (I Q Q' : ι → ℝ)
    (c_eff C_rel : ℝ) : Prop where
  /-- Positivity of the efficiency constant `c_eff`. -/
  c_eff_pos : 0 < c_eff
  /-- Positivity of the reliability constant `C_rel`. -/
  C_rel_pos : 0 < C_rel
  /-- Cellwise efficiency bound `c_eff * δ_K ≤ |I_K - Q_K|`. -/
  efficient : ∀ K ∈ T, c_eff * cellErrorEst Q Q' K ≤ |I K - Q K|
  /-- Cellwise reliability bound `|I_K - Q_K| ≤ C_rel * δ_K`. -/
  reliable : ∀ K ∈ T, |I K - Q K| ≤ C_rel * cellErrorEst Q Q' K

theorem isEfficientReliableQuad_iff {ι : Type*} {T : Finset ι} {I Q Q' : ι → ℝ}
    {c_eff C_rel : ℝ} :
    IsEfficientReliableQuad T I Q Q' c_eff C_rel ↔
      0 < c_eff ∧ 0 < C_rel ∧
      (∀ K ∈ T, c_eff * cellErrorEst Q Q' K ≤ |I K - Q K|) ∧
      (∀ K ∈ T, |I K - Q K| ≤ C_rel * cellErrorEst Q Q' K) :=
  ⟨fun h ↦ ⟨h.c_eff_pos, h.C_rel_pos, h.efficient, h.reliable⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Whenever the reference quadrature `Q'` is exact on every cell `K ∈ T`, `IsEfficientReliableQuad`
holds with any `0 < c_eff ≤ 1 ≤ C_rel`. -/
theorem IsEfficientReliableQuad.of_exact_ref {ι : Type*} {T : Finset ι} {I Q Q' : ι → ℝ}
    {c_eff C_rel : ℝ} (hc_pos : 0 < c_eff) (hc_le : c_eff ≤ 1) (hC_ge : 1 ≤ C_rel)
    (hexact : ∀ K ∈ T, Q' K = I K) :
    IsEfficientReliableQuad T I Q Q' c_eff C_rel where
  c_eff_pos := hc_pos
  C_rel_pos := lt_of_lt_of_le zero_lt_one hC_ge
  efficient K hK := by
    rw [cellErrorEst_apply, hexact K hK]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc_le)
  reliable K hK := by
    rw [cellErrorEst_apply, hexact K hK]
    exact (le_mul_of_one_le_left (abs_nonneg _) hC_ge)

/-- Test integrand `f(x) = x₁²` on `ℝ²` for concrete Gauss–Legendre verification of `(A1')`. -/
def unitSquareQuadFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1 ^ 2

theorem unitSquareQuadFn_def :
    unitSquareQuadFn = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2 := rfl

@[simp, grind =]
theorem unitSquareQuadFn_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareQuadFn x = x 1 ^ 2 := rfl

/-- Exact integral of `unitSquareQuadFn` on `[0, 1]^2`. -/
noncomputable def unitSquareExact (_ : Fin 1) : ℝ :=
  omegaResidualIntegral volume (TauCeti.PDE.closedBox (0 : Fin 2 → ℝ) 1) unitSquareQuadFn

/-- `1`-point tensor-product Gauss–Legendre approximation of `unitSquareQuadFn` on `[0, 1]^2`. -/
noncomputable def unitSquarePrimal (_ : Fin 1) : ℝ :=
  Quadrature.boxGaussLegendreEval 2 0 0 1 unitSquareQuadFn

/-- `2`-point tensor-product Gauss–Legendre reference approximation of `unitSquareQuadFn` on
`[0, 1]^2`. -/
noncomputable def unitSquareRef (_ : Fin 1) : ℝ :=
  Quadrature.boxGaussLegendreEval 2 1 0 1 unitSquareQuadFn

/-- Exactness of the `2`-point tensor-product Gauss–Legendre rule on `unitSquareQuadFn` over
`[0, 1]^2`. -/
theorem unitSquareRef_eq_exact (K : Fin 1) : unitSquareRef K = unitSquareExact K := by
  have hmem : unitSquareQuadFn ∈ FiniteElement.totalDegreePolySubmodule 2 2 := by
    have hfun : unitSquareQuadFn = FiniteElement.monomialFun ![0, 2] := by
      ext x; simp [unitSquareQuadFn_apply, FiniteElement.monomialFun_def, Fin.prod_univ_two]
    rw [hfun]
    exact FiniteElement.monomialFun_mem_totalDegreePolySubmodule (by simp [Fin.sum_univ_two])
  have hab : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i ≤ (1 : Fin 2 → ℝ) i := fun _ ↦ zero_le_one
  rw [unitSquareRef, unitSquareExact, omegaResidualIntegral_apply,
    ← Quadrature.integral_openBox_eq_integral_closedBox hab]
  exact Quadrature.boxGaussLegendreEval_eq_integral_of_mem_totalDegreePolySubmodule
    (by decide) hab hmem

/-- Exact integration error `|I_K - Q_K| = 1 / 12` of the `1`-point tensor-product Gauss–Legendre
rule on `unitSquareQuadFn` over `[0, 1]^2`. -/
theorem unitSquareExact_sub_primal (K : Fin 1) :
    |unitSquareExact K - unitSquarePrimal K| = 1 / 12 := by
  have hvec : (1 : Fin 2 → ℝ) = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  have hwit := Quadrature.boxGaussLegendreEval_fin_two_zero_quadratic_error (h₂ := 1) zero_lt_one
  simp only [one_pow, div_eq_mul_inv, one_mul] at hwit
  have hab : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i ≤ (1 : Fin 2 → ℝ) i := fun _ ↦ zero_le_one
  rw [unitSquareExact, unitSquarePrimal, omegaResidualIntegral_apply,
    ← Quadrature.integral_openBox_eq_integral_closedBox hab, hvec]
  simpa [unitSquareQuadFn_def] using hwit

/-- Concrete non-degeneracy of the cellwise estimator on `[0, 1]^2`: `δ_K = 1 / 12`. -/
theorem cellErrorEst_unitSquare (K : Fin 1) :
    cellErrorEst unitSquarePrimal unitSquareRef K = 1 / 12 := by
  rw [cellErrorEst_apply, unitSquareRef_eq_exact, unitSquareExact_sub_primal]

/-- Closed-form value `Q_K = 1 / 4` of the `1`-point tensor-product Gauss–Legendre rule on
`unitSquareQuadFn` over `[0, 1]^2`. -/
theorem unitSquarePrimal_eq (K : Fin 1) : unitSquarePrimal K = 1 / 4 := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      unitSquareQuadFn (FiniteElement.boxAffineMap 0 1 x)) =
      fun x ↦ ∏ i : Fin 2, (![fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t ^ 2] i) (x i) := by
    ext x; simp [unitSquareQuadFn_apply, Fin.prod_univ_two, FiniteElement.boxAffineMap_apply]
  rw [unitSquarePrimal, Quadrature.boxGaussLegendreEval_apply, Quadrature.boxEval_apply,
    smul_eq_mul, hfun, Quadrature.tensorProdEval_prod, Fin.prod_univ_two, Fin.prod_univ_two,
    Quadrature.UnitRule.eval_apply, Quadrature.UnitRule.eval_apply, Fin.sum_univ_one,
    Fin.sum_univ_one, Quadrature.gaussLegendreUnitRule_nodes,
    Quadrature.gaussLegendreUnitNodes_zero_zero,
    Quadrature.gaussLegendreUnitRule_zero_weights_zero]
  norm_num

/-- Closed-form value `I_K = 1 / 3` of the exact integral of `unitSquareQuadFn` over `[0, 1]^2`. -/
theorem unitSquareExact_eq (K : Fin 1) : unitSquareExact K = 1 / 3 := by
  have hfun : unitSquareQuadFn = FiniteElement.monomialFun ![0, 2] := by
    ext x; simp [unitSquareQuadFn_apply, FiniteElement.monomialFun_def, Fin.prod_univ_two]
  have hab : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i ≤ (1 : Fin 2 → ℝ) i := fun _ ↦ zero_le_one
  rw [unitSquareExact, omegaResidualIntegral_apply,
    ← Quadrature.integral_openBox_eq_integral_closedBox hab, hfun,
    Quadrature.integral_openBox_zero_one_monomialFun, Fin.prod_univ_two]
  norm_num

/-- Concrete instantiation of `(A1')` on `K = [0, 1]^2` comparing `1`-point and `2`-point
tensor-product Gauss–Legendre rules on `f(x) = x₁²`, with `c_eff = 1` and `C_rel = 1`. -/
instance instIsEfficientReliableQuadUnitSquare :
    IsEfficientReliableQuad (Finset.univ : Finset (Fin 1))
      unitSquareExact unitSquarePrimal unitSquareRef 1 1 :=
  IsEfficientReliableQuad.of_exact_ref zero_lt_one le_rfl le_rfl fun K _ ↦
    unitSquareRef_eq_exact K

/-- Quartic test integrand `f(x) = x₁⁴` on `ℝ²` for non-exact reference verification of `(A1')`. -/
def twoCellQuarticFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1 ^ 4

/-- Lower endpoints `(0, 0)` and `(0, 1/2)` of the 2-cell bisection of `[0, 1]^2`. -/
noncomputable def twoCellLower (K : Fin 2) : Fin 2 → ℝ := if K = 0 then ![0, 0] else ![0, 1 / 2]

/-- Upper endpoints `(1, 1/2)` and `(1, 1)` of the 2-cell bisection of `[0, 1]^2`. -/
noncomputable def twoCellUpper (K : Fin 2) : Fin 2 → ℝ := if K = 0 then ![1, 1 / 2] else ![1, 1]

/-- Exact cell integrals `I_K` of `twoCellQuarticFn` on `[0, 1] × [0, 1/2]` and
`[0, 1] × [1/2, 1]`. -/
noncomputable def twoCellQuarticExact (K : Fin 2) : ℝ :=
  omegaResidualIntegral volume (TauCeti.PDE.closedBox (twoCellLower K) (twoCellUpper K))
    twoCellQuarticFn

/-- `1`-point tensor-product Gauss–Legendre primal evaluations `Q_K` on the 2-cell partition. -/
noncomputable def twoCellQuarticPrimal (K : Fin 2) : ℝ :=
  Quadrature.boxGaussLegendreEval 2 0 (twoCellLower K) (twoCellUpper K) twoCellQuarticFn

/-- `2`-point tensor-product Gauss–Legendre reference evaluations `Q'_K` on the 2-cell partition. -/
noncomputable def twoCellQuarticRef (K : Fin 2) : ℝ :=
  Quadrature.boxGaussLegendreEval 2 1 (twoCellLower K) (twoCellUpper K) twoCellQuarticFn

private lemma boxAffine_quartic_prod (a b : Fin 2 → ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      twoCellQuarticFn (FiniteElement.boxAffineMap a b x)) =
      fun x ↦ ∏ i : Fin 2,
        (![fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ (a 1 + (b 1 - a 1) * t) ^ 4] i) (x i) := by
  ext x; simp [twoCellQuarticFn, Fin.prod_univ_two, FiniteElement.boxAffineMap_apply]

private lemma twoCellQuarticExact_vals :
    twoCellQuarticExact 0 = 1 / 160 ∧ twoCellQuarticExact 1 = 31 / 160 := by
  have eval_box : ∀ (a b : Fin 2 → ℝ), (∀ i, a i < b i) →
      omegaResidualIntegral volume (TauCeti.PDE.closedBox a b) twoCellQuarticFn =
        (b 0 - a 0) * ((b 1 ^ 5 - a 1 ^ 5) / 5) := fun a b hab ↦ by
    have hle : ∀ i, a i ≤ b i := fun i ↦ (hab i).le
    have hlen1 : 0 < b 1 - a 1 := sub_pos.mpr (hab 1)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun t ↦ (a 1 + (b 1 - a 1) * t) ^ 5 / (5 * (b 1 - a 1)))
        ((a 1 + (b 1 - a 1) * t) ^ 4) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ a 1 + (b 1 - a 1) * s) (b 1 - a 1) t := by
        simpa using ((hasDerivAt_id t).const_mul (b 1 - a 1)).const_add (a 1)
      exact ((hlin.pow 5).div_const _).congr_deriv <| by
        simp only [Nat.cast_ofNat]; field_simp [hlen1.ne']
    rw [omegaResidualIntegral_apply, ← Quadrature.integral_openBox_eq_integral_closedBox hle,
      Quadrature.integral_openBox_eq_affine_pullback_real hab, Fin.prod_univ_two,
      boxAffine_quartic_prod, Quadrature.integral_openBox_zero_one_prod, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    field_simp [hlen1.ne']; ring
  exact ⟨by
      rw [twoCellQuarticExact, eval_box _ _ (fun i ↦ by
        fin_cases i <;> simp [twoCellLower, twoCellUpper])]
      simp [twoCellLower, twoCellUpper]; norm_num,
    by
      rw [twoCellQuarticExact, eval_box _ _ (fun i ↦ by
        fin_cases i
        · simp [twoCellLower, twoCellUpper]
        · simp [twoCellLower, twoCellUpper]; norm_num)]
      simp [twoCellLower, twoCellUpper]; norm_num⟩

private lemma twoCellQuarticPrimal_vals :
    twoCellQuarticPrimal 0 = 1 / 512 ∧ twoCellQuarticPrimal 1 = 81 / 512 := by
  have eval_gl0 : ∀ a b : Fin 2 → ℝ, Quadrature.boxGaussLegendreEval 2 0 a b twoCellQuarticFn =
      (b 0 - a 0) * (b 1 - a 1) * (a 1 + (b 1 - a 1) * (1 / 2)) ^ 4 := fun a b ↦ by
    rw [Quadrature.boxGaussLegendreEval_apply, Quadrature.boxEval_apply, smul_eq_mul,
      boxAffine_quartic_prod, Quadrature.tensorProdEval_prod, Fin.prod_univ_two,
      Fin.prod_univ_two, Quadrature.UnitRule.eval_apply, Quadrature.UnitRule.eval_apply,
      Fin.sum_univ_one, Fin.sum_univ_one, Quadrature.gaussLegendreUnitRule_nodes,
      Quadrature.gaussLegendreUnitNodes_zero_zero,
      Quadrature.gaussLegendreUnitRule_zero_weights_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    ring
  exact ⟨by rw [twoCellQuarticPrimal, eval_gl0]; simp [twoCellLower, twoCellUpper]; norm_num,
    by rw [twoCellQuarticPrimal, eval_gl0]; simp [twoCellLower, twoCellUpper]; norm_num⟩

private lemma twoCellQuarticRef_vals :
    twoCellQuarticRef 0 = 7 / 1152 ∧ twoCellQuarticRef 1 = 223 / 1152 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hw1 : (Quadrature.gaussLegendreUnitRule 1).eval (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
    rw [Quadrature.UnitRule.eval_apply, Fin.sum_univ_two,
      Quadrature.gaussLegendreUnitRule_one_weights_zero,
      Quadrature.gaussLegendreUnitRule_one_weights_one]; norm_num
  have hgl1 : ∀ c h : ℝ, (Quadrature.gaussLegendreUnitRule 1).eval (fun t ↦ (c + h * t) ^ 4) =
      c ^ 4 + 2 * c ^ 3 * h + 2 * c ^ 2 * h ^ 2 + c * h ^ 3 + 7 / 36 * h ^ 4 := fun c h ↦ by
    rw [Quadrature.UnitRule.eval_apply, Fin.sum_univ_two, Quadrature.gaussLegendreUnitRule_nodes,
      Quadrature.gaussLegendreUnitRule_one_weights_zero,
      Quadrature.gaussLegendreUnitRule_one_weights_one, Quadrature.gaussLegendreUnitNodes_one_zero,
      Quadrature.gaussLegendreUnitNodes_one_one]; simp only [smul_eq_mul]; field_simp [hpos.ne']
    ring_nf; rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    ring
  have eval_gl1 : ∀ a b : Fin 2 → ℝ, Quadrature.boxGaussLegendreEval 2 1 a b twoCellQuarticFn =
      (b 0 - a 0) * (b 1 - a 1) * (a 1 ^ 4 + 2 * a 1 ^ 3 * (b 1 - a 1) +
        2 * a 1 ^ 2 * (b 1 - a 1) ^ 2 + a 1 * (b 1 - a 1) ^ 3 + 7 / 36 * (b 1 - a 1) ^ 4) :=
    fun a b ↦ by
      rw [Quadrature.boxGaussLegendreEval_apply, Quadrature.boxEval_apply, Fin.prod_univ_two,
        smul_eq_mul, boxAffine_quartic_prod, Quadrature.tensorProdEval_prod, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hw1, one_mul, hgl1]
  exact ⟨by rw [twoCellQuarticRef, eval_gl1]; simp [twoCellLower, twoCellUpper]; norm_num,
    by rw [twoCellQuarticRef, eval_gl1]; simp [twoCellLower, twoCellUpper]; norm_num⟩

/-- Non-exactness of the 2-point Gauss–Legendre reference rule on both cells of the 2-cell
partition for `f(x) = x₁⁴`: `Q'_K ≠ I_K` for every `K ∈ Finset.univ`. -/
theorem twoCellQuarticRef_ne_exact (K : Fin 2) :
    twoCellQuarticRef K ≠ twoCellQuarticExact K := by
  have ⟨he0, he1⟩ := twoCellQuarticExact_vals; have ⟨hr0, hr1⟩ := twoCellQuarticRef_vals
  fin_cases K
  · simp [hr0, he0]; norm_num
  · simp [hr1, he1]; norm_num

/-- Genuine 2-cell non-exact instantiation of `IsEfficientReliableQuad` (`(A1')`) on
`[0, 1] × [0, 1/2]` and `[0, 1] × [1/2, 1]` for `f(x) = x₁⁴`, where `Q` is 1-point
Gauss–Legendre, `Q'` is 2-point Gauss–Legendre (`Q'_K ≠ I_K` on both cells), and
`0 < c_eff = 1 / 2 < 1 < 2 = C_rel`. -/
instance instIsEfficientReliableQuadTwoCellQuartic :
    IsEfficientReliableQuad (Finset.univ : Finset (Fin 2))
      twoCellQuarticExact twoCellQuarticPrimal twoCellQuarticRef (1 / 2) 2 where
  c_eff_pos := by norm_num
  C_rel_pos := by norm_num
  efficient K _ := by
    have ⟨he0, he1⟩ := twoCellQuarticExact_vals; have ⟨hp0, hp1⟩ := twoCellQuarticPrimal_vals
    have ⟨hr0, hr1⟩ := twoCellQuarticRef_vals
    fin_cases K
    · simp only [Fin.zero_eta, Fin.isValue, cellErrorEst_apply, hr0, hp0, he0]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, cellErrorEst_apply, hr1, hp1, he1]; norm_num
  reliable K _ := by
    have ⟨he0, he1⟩ := twoCellQuarticExact_vals; have ⟨hp0, hp1⟩ := twoCellQuarticPrimal_vals
    have ⟨hr0, hr1⟩ := twoCellQuarticRef_vals
    fin_cases K
    · simp only [Fin.zero_eta, Fin.isValue, cellErrorEst_apply, hr0, hp0, he0]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, cellErrorEst_apply, hr1, hp1, he1]; norm_num

end CellwiseEstimator

/-! ### From `(A1')` and stopping criteria to global relative perturbation `(A1)` -/

section RelativePerturbation

/-- Subadditivity-derived continuity inequality for `x ↦ x ^ (1 / p)` when `1 ≤ p`:
`|a ^ (1 / p) - b ^ (1 / p)| ≤ |a - b| ^ (1 / p)` for `a, b ≥ 0`. -/
theorem abs_rpow_inv_sub_rpow_inv_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ (1 / p) - b ^ (1 / p)| ≤ |a - b| ^ (1 / p) := by
  have hq0 : 0 ≤ 1 / p := by positivity
  have hq1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp (by positivity)
  have hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      y ^ (1 / p) - x ^ (1 / p) ≤ (y - x) ^ (1 / p) := fun hx hxy ↦ by
    have hadd := Real.rpow_add_le_add_rpow hx (sub_nonneg.mpr hxy) hq0 hq1
    rw [add_sub_cancel] at hadd
    linarith
  rcases le_total a b with hab | hba
  · have hle : a ^ (1 / p) ≤ b ^ (1 / p) := Real.rpow_le_rpow ha hab hq0
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hmono ha hab
  · have hle : b ^ (1 / p) ≤ a ^ (1 / p) := Real.rpow_le_rpow hb hba hq0
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hmono hb hba

/-- Composite exact loss `𝒥_ω = (∑ K ∈ T, I_K) ^ (1 / p)` over a cell partition `T`. -/
noncomputable def compositeExactLoss {ι : Type*} (T : Finset ι) (I : ι → ℝ) (p : ℝ) : ℝ :=
  (∑ K ∈ T, I K) ^ (1 / p)

theorem compositeExactLoss_def {ι : Type*} (T : Finset ι) (I : ι → ℝ) (p : ℝ) :
    compositeExactLoss T I p = (∑ K ∈ T, I K) ^ (1 / p) := rfl

@[simp, grind =]
theorem compositeExactLoss_apply {ι : Type*} (T : Finset ι) (I : ι → ℝ) (p : ℝ) :
    compositeExactLoss T I p = (∑ K ∈ T, I K) ^ (1 / p) := rfl

/-- Nonnegativity of `compositeExactLoss` when `0 ≤ ∑ K ∈ T, I K`. -/
theorem compositeExactLoss_nonneg {ι : Type*} {T : Finset ι} {I : ι → ℝ}
    (hI : 0 ≤ ∑ K ∈ T, I K) (p : ℝ) : 0 ≤ compositeExactLoss T I p :=
  Real.rpow_nonneg hI (1 / p)

/-- Equivalence between `compositeExactLoss` over a disjoint measurable partition `T` and
`omegaResidualLoss` on the union `⋃ K ∈ T, cell K`. -/
theorem compositeExactLoss_partition_eq {ι E : Type*} [MeasurableSpace E] {μ : Measure E}
    (T : Finset ι) {cell : ι → Set E} (hmeas : ∀ K ∈ T, MeasurableSet (cell K))
    (hdisj : Set.Pairwise (T : Set ι) (Function.onFun Disjoint cell)) {f : E → ℝ}
    (hf : ∀ K ∈ T, IntegrableOn f (cell K) μ) (p : ℝ) :
    compositeExactLoss T (fun K ↦ omegaResidualIntegral μ (cell K) f) p =
      omegaResidualLoss μ (⋃ K ∈ T, cell K) f p := by
  rw [compositeExactLoss_apply, ← omegaResidualIntegral_biUnion_finset T hmeas hdisj hf,
    omegaResidualLoss_def]

/-- Composite discrete loss `𝒥̃_ω = (∑ K ∈ T, Q_K) ^ (1 / p)` over a cell partition `T`. -/
noncomputable def compositeQuadLoss {ι : Type*} (T : Finset ι) (Q : ι → ℝ) (p : ℝ) : ℝ :=
  (∑ K ∈ T, Q K) ^ (1 / p)

theorem compositeQuadLoss_def {ι : Type*} (T : Finset ι) (Q : ι → ℝ) (p : ℝ) :
    compositeQuadLoss T Q p = (∑ K ∈ T, Q K) ^ (1 / p) := rfl

@[simp, grind =]
theorem compositeQuadLoss_apply {ι : Type*} (T : Finset ι) (Q : ι → ℝ) (p : ℝ) :
    compositeQuadLoss T Q p = (∑ K ∈ T, Q K) ^ (1 / p) := rfl

/-- Nonnegativity of `compositeQuadLoss` when `0 ≤ ∑ K ∈ T, Q K`. -/
theorem compositeQuadLoss_nonneg {ι : Type*} {T : Finset ι} {Q : ι → ℝ}
    (hQ : 0 ≤ ∑ K ∈ T, Q K) (p : ℝ) : 0 ≤ compositeQuadLoss T Q p :=
  Real.rpow_nonneg hQ (1 / p)

/-- Global estimator bound from `(A1')`: when `1 ≤ p` and `0 ≤ ∑ I_K`, `0 ≤ ∑ Q_K`,
`|𝒥_ω - 𝒥̃_ω| ≤ C_rel ^ (1 / p) * δ ^ (1 / p)`. -/
theorem abs_compositeExactLoss_sub_compositeQuadLoss_le {ι : Type*} {T : Finset ι}
    {I Q Q' : ι → ℝ} {c_eff C_rel p : ℝ} [IsEfficientReliableQuad T I Q Q' c_eff C_rel]
    (hp : 1 ≤ p) (hI : 0 ≤ ∑ K ∈ T, I K) (hQ : 0 ≤ ∑ K ∈ T, Q K) :
    |compositeExactLoss T I p - compositeQuadLoss T Q p| ≤
      C_rel ^ (1 / p) * (globalErrorEst T Q Q') ^ (1 / p) := by
  have hC_pos : 0 < C_rel := IsEfficientReliableQuad.C_rel_pos (T := T) (I := I)
    (Q := Q) (Q' := Q') (c_eff := c_eff)
  have hsum_le : |∑ K ∈ T, I K - ∑ K ∈ T, Q K| ≤ C_rel * globalErrorEst T Q Q' := by
    calc |∑ K ∈ T, I K - ∑ K ∈ T, Q K|
        = |∑ K ∈ T, (I K - Q K)| := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ K ∈ T, |I K - Q K| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ K ∈ T, C_rel * cellErrorEst Q Q' K :=
          Finset.sum_le_sum fun K hK ↦
            IsEfficientReliableQuad.reliable (T := T) (I := I) (Q := Q) (Q' := Q')
              (c_eff := c_eff) (C_rel := C_rel) K hK
      _ = C_rel * globalErrorEst T Q Q' := by rw [← Finset.mul_sum, globalErrorEst_def]
  have hrpow : |∑ K ∈ T, I K - ∑ K ∈ T, Q K| ^ (1 / p) ≤
      (C_rel * globalErrorEst T Q Q') ^ (1 / p) :=
    Real.rpow_le_rpow (abs_nonneg _) hsum_le (by positivity)
  rw [compositeExactLoss_apply, compositeQuadLoss_apply]
  refine (abs_rpow_inv_sub_rpow_inv_le hp hI hQ).trans (hrpow.trans_eq ?_)
  exact Real.mul_rpow hC_pos.le (globalErrorEst_nonneg T Q Q')

/-- **Local `(A1')` implies global relative perturbation `(A1)`**: under cellwise
efficiency-and-reliability and the relative stopping criterion
`δ ^ (1 / p) ≤ ξ * 𝒥̃_ω` with `C_rel ^ (1 / p) * ξ < 1`, the absolute error is bounded in terms
of `δ ^ (1 / p)` and `𝒥̃_ω`, `(1 - C_rel ^ (1 / p) * ξ) * 𝒥̃_ω ≤ 𝒥_ω`, and the global relative
perturbation bound holds with `ε_rel = C_rel ^ (1 / p) * ξ / (1 - C_rel ^ (1 / p) * ξ)`. -/
theorem rel_pert_of_isEfficientReliableQuad {ι : Type*} {T : Finset ι} {I Q Q' : ι → ℝ}
    {c_eff C_rel p ξ : ℝ} [IsEfficientReliableQuad T I Q Q' c_eff C_rel]
    (hp : 1 ≤ p) (hI : 0 ≤ ∑ K ∈ T, I K) (hQ : 0 ≤ ∑ K ∈ T, Q K) (hξ : 0 ≤ ξ)
    (hstop : (globalErrorEst T Q Q') ^ (1 / p) ≤ ξ * compositeQuadLoss T Q p)
    (hxi_lt : C_rel ^ (1 / p) * ξ < 1) :
    |compositeExactLoss T I p - compositeQuadLoss T Q p| ≤
        C_rel ^ (1 / p) * (globalErrorEst T Q Q') ^ (1 / p) ∧
      |compositeExactLoss T I p - compositeQuadLoss T Q p| ≤
        C_rel ^ (1 / p) * ξ * compositeQuadLoss T Q p ∧
      (1 - C_rel ^ (1 / p) * ξ) * compositeQuadLoss T Q p ≤ compositeExactLoss T I p ∧
      |compositeExactLoss T I p - compositeQuadLoss T Q p| ≤
        (C_rel ^ (1 / p) * ξ / (1 - C_rel ^ (1 / p) * ξ)) * compositeExactLoss T I p := by
  have hC_pos : 0 < C_rel := IsEfficientReliableQuad.C_rel_pos (T := T) (I := I)
    (Q := Q) (Q' := Q') (c_eff := c_eff)
  have hCrpow_nn : 0 ≤ C_rel ^ (1 / p) := Real.rpow_nonneg hC_pos.le (1 / p)
  have h1 : |compositeExactLoss T I p - compositeQuadLoss T Q p| ≤
      C_rel ^ (1 / p) * (globalErrorEst T Q Q') ^ (1 / p) :=
    abs_compositeExactLoss_sub_compositeQuadLoss_le (c_eff := c_eff) hp hI hQ
  have h2 : |compositeExactLoss T I p - compositeQuadLoss T Q p| ≤
      C_rel ^ (1 / p) * ξ * compositeQuadLoss T Q p := by
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hstop hCrpow_nn
  have h3 : (1 - C_rel ^ (1 / p) * ξ) * compositeQuadLoss T Q p ≤ compositeExactLoss T I p := by
    have hsub : compositeQuadLoss T Q p - compositeExactLoss T I p ≤
        |compositeExactLoss T I p - compositeQuadLoss T Q p| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have h4 : |compositeExactLoss T I p - compositeQuadLoss T Q p| ≤
      (C_rel ^ (1 / p) * ξ / (1 - C_rel ^ (1 / p) * ξ)) * compositeExactLoss T I p := by
    have hden_pos : 0 < 1 - C_rel ^ (1 / p) * ξ := sub_pos.mpr hxi_lt
    have hq_le : compositeQuadLoss T Q p ≤
        compositeExactLoss T I p / (1 - C_rel ^ (1 / p) * ξ) :=
      (le_div_iff₀' hden_pos).mpr h3
    have hmul := mul_le_mul_of_nonneg_left hq_le (mul_nonneg hCrpow_nn hξ)
    refine h2.trans (hmul.trans_eq ?_)
    ring
  exact ⟨h1, h2, h3, h4⟩

/-- **Combined absolute-relative stopping criterion**: when
`δ ^ (1 / p) ≤ max ρ (ξ * 𝒥̃_ω)`, the global error is bounded by
`C_rel ^ (1 / p) * max ρ (ξ * 𝒥̃_ω)`, and whenever `ρ ≤ ξ * 𝒥̃_ω` with
`C_rel ^ (1 / p) * ξ < 1`, the relative perturbation bound holds with
`ε_rel = C_rel ^ (1 / p) * ξ / (1 - C_rel ^ (1 / p) * ξ)`. -/
theorem abs_stopping_criterion_of_isEfficientReliableQuad {ι : Type*} {T : Finset ι}
    {I Q Q' : ι → ℝ} {c_eff C_rel p ρ ξ : ℝ}
    [IsEfficientReliableQuad T I Q Q' c_eff C_rel]
    (hp : 1 ≤ p) (hI : 0 ≤ ∑ K ∈ T, I K) (hQ : 0 ≤ ∑ K ∈ T, Q K) (hξ : 0 ≤ ξ)
    (hstop : (globalErrorEst T Q Q') ^ (1 / p) ≤ max ρ (ξ * compositeQuadLoss T Q p)) :
    |compositeExactLoss T I p - compositeQuadLoss T Q p| ≤
        C_rel ^ (1 / p) * max ρ (ξ * compositeQuadLoss T Q p) ∧
      (ρ ≤ ξ * compositeQuadLoss T Q p → C_rel ^ (1 / p) * ξ < 1 →
        |compositeExactLoss T I p - compositeQuadLoss T Q p| ≤
          (C_rel ^ (1 / p) * ξ / (1 - C_rel ^ (1 / p) * ξ)) * compositeExactLoss T I p) := by
  have hC_pos : 0 < C_rel := IsEfficientReliableQuad.C_rel_pos (T := T) (I := I)
    (Q := Q) (Q' := Q') (c_eff := c_eff)
  have hCrpow_nn : 0 ≤ C_rel ^ (1 / p) := Real.rpow_nonneg hC_pos.le (1 / p)
  have h1 := abs_compositeExactLoss_sub_compositeQuadLoss_le (T := T) (I := I) (Q := Q)
    (Q' := Q') (c_eff := c_eff) (C_rel := C_rel) hp hI hQ
  refine ⟨h1.trans (mul_le_mul_of_nonneg_left hstop hCrpow_nn), fun hdom hxi_lt ↦ ?_⟩
  rw [max_eq_right hdom] at hstop
  exact (rel_pert_of_isEfficientReliableQuad (c_eff := c_eff) hp hI hQ hξ hstop hxi_lt).2.2.2

/-- Joint intended-domain non-vacuity check on `[0, 1]^2` for `p = 2` and `ξ = 3 / 5`, showing
that `rel_pert_of_isEfficientReliableQuad` applies non-trivially to `unitSquareExact`,
`unitSquarePrimal`, and `unitSquareRef`. -/
theorem rel_pert_unitSquare_witness :
    |compositeExactLoss (Finset.univ : Finset (Fin 1)) unitSquareExact 2 -
        compositeQuadLoss (Finset.univ : Finset (Fin 1)) unitSquarePrimal 2| ≤
      ((1 : ℝ) ^ (1 / (2 : ℝ)) * (3 / 5 : ℝ) / (1 - (1 : ℝ) ^ (1 / (2 : ℝ)) * (3 / 5 : ℝ))) *
        compositeExactLoss (Finset.univ : Finset (Fin 1)) unitSquareExact 2 := by
  have hI : 0 ≤ ∑ K ∈ (Finset.univ : Finset (Fin 1)), unitSquareExact K := by
    simp [unitSquareExact_eq]
  have hQ : 0 ≤ ∑ K ∈ (Finset.univ : Finset (Fin 1)), unitSquarePrimal K := by
    simp [unitSquarePrimal_eq]
  have hstop : (globalErrorEst (Finset.univ : Finset (Fin 1)) unitSquarePrimal unitSquareRef) ^
      (1 / (2 : ℝ)) ≤
      (3 / 5 : ℝ) * compositeQuadLoss (Finset.univ : Finset (Fin 1)) unitSquarePrimal 2 := by
    have hdelta : globalErrorEst (Finset.univ : Finset (Fin 1)) unitSquarePrimal unitSquareRef =
        1 / 12 := by
      rw [globalErrorEst_def, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
        cellErrorEst_unitSquare]
    have hquad : compositeQuadLoss (Finset.univ : Finset (Fin 1)) unitSquarePrimal 2 = 1 / 2 := by
      rw [compositeQuadLoss_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
        unitSquarePrimal_eq, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
    rw [hdelta, hquad, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (1 / 12 : ℝ) ≤ 3 / 10 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  exact (rel_pert_of_isEfficientReliableQuad (c_eff := 1) (C_rel := 1)
    (by norm_num) hI hQ (by norm_num) hstop (by norm_num)).2.2.2

/-- Non-exact 2-cell witness for `rel_pert_of_isEfficientReliableQuad` (`p = 2`, `ξ = 2 / 3`,
`c_eff = 1 / 2 < 1 < 2 = C_rel`) on `[0, 1] × [0, 1/2]` and `[0, 1] × [1/2, 1]` with `f(x) = x₁⁴`
and `Q'_K ≠ I_K` on every cell. -/
theorem rel_pert_twoCellQuartic_witness :
    (∀ K : Fin 2, twoCellQuarticRef K ≠ twoCellQuarticExact K) ∧
      |compositeExactLoss (Finset.univ : Finset (Fin 2)) twoCellQuarticExact 2 -
          compositeQuadLoss (Finset.univ : Finset (Fin 2)) twoCellQuarticPrimal 2| ≤
        ((2 : ℝ) ^ (1 / (2 : ℝ)) * (2 / 3 : ℝ) / (1 - (2 : ℝ) ^ (1 / (2 : ℝ)) * (2 / 3 : ℝ))) *
          compositeExactLoss (Finset.univ : Finset (Fin 2)) twoCellQuarticExact 2 := by
  have ⟨he0, he1⟩ := twoCellQuarticExact_vals
  have ⟨hp0, hp1⟩ := twoCellQuarticPrimal_vals
  have ⟨hr0, hr1⟩ := twoCellQuarticRef_vals
  have hI : 0 ≤ ∑ K ∈ (Finset.univ : Finset (Fin 2)), twoCellQuarticExact K := by
    rw [Fin.sum_univ_two, he0, he1]; norm_num
  have hQ : 0 ≤ ∑ K ∈ (Finset.univ : Finset (Fin 2)), twoCellQuarticPrimal K := by
    rw [Fin.sum_univ_two, hp0, hp1]; norm_num
  have hstop : (globalErrorEst (Finset.univ : Finset (Fin 2))
      twoCellQuarticPrimal twoCellQuarticRef) ^ (1 / (2 : ℝ)) ≤
      (2 / 3 : ℝ) * compositeQuadLoss (Finset.univ : Finset (Fin 2)) twoCellQuarticPrimal 2 := by
    have hdelta : globalErrorEst (Finset.univ : Finset (Fin 2))
        twoCellQuarticPrimal twoCellQuarticRef = 91 / 2304 := by
      rw [globalErrorEst_def, Fin.sum_univ_two, cellErrorEst_apply, cellErrorEst_apply,
        hr0, hp0, hr1, hp1]
      have h0 : |(7 / 1152 : ℝ) - 1 / 512| = 19 / 4608 := by norm_num
      have h1 : |(223 / 1152 : ℝ) - 81 / 512| = 163 / 4608 := by norm_num
      rw [h0, h1]; norm_num
    have hquad : compositeQuadLoss (Finset.univ : Finset (Fin 2)) twoCellQuarticPrimal 2 =
        Real.sqrt (41 / 256) := by
      rw [compositeQuadLoss_apply, Fin.sum_univ_two, hp0, hp1, ← Real.sqrt_eq_rpow]; norm_num
    rw [hdelta, hquad, ← Real.sqrt_eq_rpow]
    have hd_le : Real.sqrt (91 / 2304 : ℝ) ≤ 1 / 4 := by rw [Real.sqrt_le_iff]; norm_num
    have hq_ge : (2 / 5 : ℝ) ≤ Real.sqrt (41 / 256) := by rw [Real.le_sqrt' (by norm_num)]; norm_num
    linarith
  have hxi_lt : (2 : ℝ) ^ (1 / (2 : ℝ)) * (2 / 3 : ℝ) < 1 := by
    rw [← Real.sqrt_eq_rpow]
    have h2 : Real.sqrt 2 < 29 / 20 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  exact ⟨twoCellQuarticRef_ne_exact, (rel_pert_of_isEfficientReliableQuad
    (c_eff := 1 / 2) (C_rel := 2) (by norm_num) hI hQ (by norm_num) hstop hxi_lt).2.2.2⟩

end RelativePerturbation

end Papers.arxiv_2605_00308
