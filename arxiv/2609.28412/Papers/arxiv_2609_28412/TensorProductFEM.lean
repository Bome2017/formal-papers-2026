module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharina Kormann, Murtazo Nazarov, Junjie
   Wen, "A second-order structure- and positivity-preserving convex limiting method for the
   Vlasov equations", arXiv:2609.28412, https://arxiv.org/abs/2609.28412. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.LinearAlgebra.Matrix.TensorProduct

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Vlasov--Maxwell Governing Equations and Tensor-Product Finite Element Discretization

Continuous Vlasov--Maxwell and Vlasov--Poisson governing equations together with the
tensor-product finite element semi-discretization on phase space `\Omega_x \times \Omega_v`.

## Main declarations

* `cross3`, `vlasovLorentzField`, `vlasovResidual`, `vlasovPoissonResidual`: continuous
  Vlasov--Maxwell and Vlasov--Poisson operators (`\eqref{eq:vm}`).
* `vlasovPoissonResidual_velocity_time_reversal`: exact invariance of the Vlasov--Poisson
  transport operator under simultaneous time and velocity reversal
  `(x, v, t) \mapsto (x, -v, T - t)`.
* `tensorProductBasis`, `lexicographicBasis`: tensor-product phase-space basis functions
  `\psi_{(i,j)}(x, v) = \phi_i(x) \varphi_j(v)` and their lexicographic indexing.
* `massMatrixX`, `stiffAdvX`, `weightedMassX`, `massMatrixV`, `velMassV`, `stiffAdvV`,
  `lorentzCrossV`: configuration- and velocity-space finite element matrices.
* `phaseMassMatrix`, `phaseAdvectionMatrix`, `phaseMassMatrix_eq_kronecker`,
  `phaseAdvectionMatrix_eq_kronecker_sum`, `galerkinSemiDiscrete_iff_kroneckerSystem`:
  Fubini--Kronecker factorization of the Galerkin formulation `\eqref{eq:GFEM:ts}` into the
  tensor-product matrix ODE system `\eqref{eq:system}` and its `Fin (N_x * N_v)` realization via
  `Matrix.kroneckerFinAlgEquiv`.
* `row_sum_advectionMatrix_eq_zero`, `advectionMatrix_skew_and_col_sum`: partition-of-unity
  row-sum vanishing and divergence-free skew-symmetry of the discrete advection matrix.

## Source correspondence

Corresponds to `vlasov_arxiv.tex` (`arXiv:2609.28412`),
Section  (Subsections 2.1--2.3, Equations `\eqref{eq:vm}`,
`\eqref{eq:GFEM:ts}`, `\eqref{eq:system}`), Section  (Equation
`\eqref{eq:semi_Vlasov}`), and Section  (Subsection 5.1.1
forward--backward time-reversal symmetry).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28412

open MeasureTheory Matrix
open scoped Kronecker

/-! ### 1. Continuous Vlasov--Maxwell and Vlasov--Poisson Equations -/

section GoverningEquations

/-- Three-dimensional Euclidean cross product `u × v` on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Evaluation of `cross3` at component `0`. -/
@[simp] lemma cross3_zero (u v : Fin 3 → ℝ) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

/-- Evaluation of `cross3` at component `1`. -/
@[simp] lemma cross3_one (u v : Fin 3 → ℝ) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

/-- Evaluation of `cross3` at component `2`. -/
@[simp] lemma cross3_two (u v : Fin 3 → ℝ) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Antisymmetry `u × v = -(v × u)` of the 3D cross product. -/
lemma cross3_anticomm (u v : Fin 3 → ℝ) : cross3 u v = -cross3 v u := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

/-- Orthogonality `(u × v) · w = u · (v × w)` (scalar triple product cyclic identity). -/
lemma dotProduct_cross3_left (u v w : Fin 3 → ℝ) :
    dotProduct (cross3 u v) w = dotProduct u (cross3 v w) := by
  simp only [dotProduct, Fin.sum_univ_three, cross3_zero, cross3_one, cross3_two]
  ring

/-- Velocity-space divergence-free property: `v × B` is perpendicular to `v`. -/
lemma dotProduct_self_cross3 (v B : Fin 3 → ℝ) :
    dotProduct v (cross3 v B) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3_zero, cross3_one, cross3_two]
  ring

/-- Lorentz acceleration field `(q / m) (E + v × B)` in `Fin 3 → ℝ` (`\eqref{eq:vm}`). -/
def vlasovLorentzField (qOverM : ℝ) (E B v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun l ↦ qOverM * (E l + cross3 v B l)

/-- Definitional unfolding of `vlasovLorentzField`. -/
lemma vlasovLorentzField_def (qOverM : ℝ) (E B v : Fin 3 → ℝ) :
    vlasovLorentzField qOverM E B v = fun l ↦ qOverM * (E l + cross3 v B l) := rfl

/-- Evaluation of `vlasovLorentzField` at component `l`. -/
@[simp] lemma vlasovLorentzField_apply (qOverM : ℝ) (E B v : Fin 3 → ℝ) (l : Fin 3) :
    vlasovLorentzField qOverM E B v l = qOverM * (E l + cross3 v B l) := rfl

/-- Continuous Vlasov residual
`∂_t f + v · ∇_x f + (q / m) (E + v × B) · ∇_v f` (`\eqref{eq:vm}`). -/
def vlasovResidual (qOverM : ℝ) (dtf : ℝ) (gradXf gradVf E B v : Fin 3 → ℝ) : ℝ :=
  dtf + dotProduct v gradXf + dotProduct (vlasovLorentzField qOverM E B v) gradVf

/-- Definitional unfolding of `vlasovResidual`. -/
lemma vlasovResidual_def (qOverM : ℝ) (dtf : ℝ) (gradXf gradVf E B v : Fin 3 → ℝ) :
    vlasovResidual qOverM dtf gradXf gradVf E B v =
      dtf + dotProduct v gradXf + dotProduct (vlasovLorentzField qOverM E B v) gradVf := rfl

/-- Electrostatic Vlasov--Poisson specialization (`B = 0`, `q / m = 1`). -/
def vlasovPoissonResidual (dtf : ℝ) (gradXf gradVf E v : Fin 3 → ℝ) : ℝ :=
  vlasovResidual 1 dtf gradXf gradVf E 0 v

/-- Forward--backward velocity-reversal symmetry of the Vlasov--Poisson residual:
under `(x, v, t) ↦ (x, -v, T - t)` with `g(x, v, t) = f(x, -v, T - t)`, we have
`∂_t g = -∂_t f`, `∇_x g = ∇_x f`, `∇_v g = -∇_v f`, and `vlasovPoissonResidual` negates,
so solutions map to solutions. -/
theorem vlasovPoissonResidual_velocity_time_reversal
    (dtf : ℝ) (gradXf gradVf E v : Fin 3 → ℝ) :
    vlasovPoissonResidual (-dtf) gradXf (-gradVf) E (-v) =
      -vlasovPoissonResidual dtf gradXf gradVf E v := by
  simp only [vlasovPoissonResidual, vlasovResidual, vlasovLorentzField, cross3,
    dotProduct, Fin.sum_univ_three, Pi.neg_apply, Pi.zero_apply]
  ring

end GoverningEquations

/-! ### 2. Tensor-Product Finite Element Basis and Matrix Assembly -/

section TensorProductBasis

variable {X V : Type*}

/-- Tensor-product phase-space basis function `\psi_{(i,j)}(x, v) = \phi_i(x) \varphi_j(v)`
on `X × V` indexed by `ιX × ιV`. -/
def tensorProductBasis {ιX ιV : Type*} (φX : ιX → X → ℝ) (φV : ιV → V → ℝ)
    (p : ιX × ιV) (z : X × V) : ℝ :=
  φX p.1 z.1 * φV p.2 z.2

/-- Definitional unfolding of `tensorProductBasis`. -/
lemma tensorProductBasis_def {ιX ιV : Type*} (φX : ιX → X → ℝ) (φV : ιV → V → ℝ) :
    tensorProductBasis φX φV = fun p z ↦ φX p.1 z.1 * φV p.2 z.2 := rfl

/-- Pointwise evaluation of `tensorProductBasis`. -/
@[simp] lemma tensorProductBasis_apply {ιX ιV : Type*} (φX : ιX → X → ℝ) (φV : ιV → V → ℝ)
    (i : ιX) (j : ιV) (x : X) (v : V) :
    tensorProductBasis φX φV (i, j) (x, v) = φX i x * φV j v := rfl

/-- Lexicographically ordered phase-space basis `\psi_{(i, j)} = \phi_i \varphi_j` indexed by
`Fin (Nx * Nv)` via `finProdFinEquiv`. -/
def lexicographicBasis {Nx Nv : ℕ} (φX : Fin Nx → X → ℝ) (φV : Fin Nv → V → ℝ)
    (k : Fin (Nx * Nv)) (z : X × V) : ℝ :=
  tensorProductBasis φX φV (finProdFinEquiv.symm k) z

/-- Evaluation of `lexicographicBasis` at `finProdFinEquiv (i, j)`. -/
@[simp] lemma lexicographicBasis_finProdFinEquiv {Nx Nv : ℕ}
    (φX : Fin Nx → X → ℝ) (φV : Fin Nv → V → ℝ) (i : Fin Nx) (j : Fin Nv) (x : X) (v : V) :
    lexicographicBasis φX φV (finProdFinEquiv (i, j)) (x, v) = φX i x * φV j v := by
  simp [lexicographicBasis]

end TensorProductBasis

section ElementMatrices

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
variable {ιX ιV : Type*}

/-- Configuration-space mass matrix `M^x_{ij} = \int_{\Omega_x} \phi_j \phi_i \, d\mu_x`. -/
noncomputable def massMatrixX (μX : Measure X) (φX : ιX → X → ℝ) : Matrix ιX ιX ℝ :=
  Matrix.of fun i j ↦ ∫ x, φX j x * φX i x ∂μX

/-- Evaluation of `massMatrixX`. -/
@[simp] lemma massMatrixX_apply (μX : Measure X) (φX : ιX → X → ℝ) (i j : ιX) :
    massMatrixX μX φX i j = ∫ x, φX j x * φX i x ∂μX := rfl

/-- Configuration-space derivative advection matrix
`A^{x,l}_{ij} = \int_{\Omega_x} (\partial_{x_l} \phi_j) \phi_i \, d\mu_x`. -/
noncomputable def stiffAdvX {d : ℕ} (μX : Measure X) (φX : ιX → X → ℝ)
    (dφX : Fin d → ιX → X → ℝ) (l : Fin d) : Matrix ιX ιX ℝ :=
  Matrix.of fun i j ↦ ∫ x, dφX l j x * φX i x ∂μX

/-- Evaluation of `stiffAdvX`. -/
@[simp] lemma stiffAdvX_apply {d : ℕ} (μX : Measure X) (φX : ιX → X → ℝ)
    (dφX : Fin d → ιX → X → ℝ) (l : Fin d) (i j : ιX) :
    stiffAdvX μX φX dφX l i j = ∫ x, dφX l j x * φX i x ∂μX := rfl

/-- Field-weighted configuration-space mass matrix
`C^{x,l}_{ij}(F_h) = \int_{\Omega_x} F_{h,l} \phi_j \phi_i \, d\mu_x`. -/
noncomputable def weightedMassX {d : ℕ} (μX : Measure X) (φX : ιX → X → ℝ)
    (Fh : Fin d → X → ℝ) (l : Fin d) : Matrix ιX ιX ℝ :=
  Matrix.of fun i j ↦ ∫ x, Fh l x * φX j x * φX i x ∂μX

/-- Evaluation of `weightedMassX`. -/
@[simp] lemma weightedMassX_apply {d : ℕ} (μX : Measure X) (φX : ιX → X → ℝ)
    (Fh : Fin d → X → ℝ) (l : Fin d) (i j : ιX) :
    weightedMassX μX φX Fh l i j = ∫ x, Fh l x * φX j x * φX i x ∂μX := rfl

/-- Velocity-space mass matrix `M^v_{ij} = \int_{\Omega_v} \varphi_j \varphi_i \, d\mu_v`. -/
noncomputable def massMatrixV (μV : Measure V) (φV : ιV → V → ℝ) : Matrix ιV ιV ℝ :=
  Matrix.of fun i j ↦ ∫ v, φV j v * φV i v ∂μV

/-- Evaluation of `massMatrixV`. -/
@[simp] lemma massMatrixV_apply (μV : Measure V) (φV : ιV → V → ℝ) (i j : ιV) :
    massMatrixV μV φV i j = ∫ v, φV j v * φV i v ∂μV := rfl

/-- Velocity-space derivative matrix
`A^{v,l}_{ij} = \int_{\Omega_v} (\partial_{v_l} \varphi_j) \varphi_i \, d\mu_v`. -/
noncomputable def stiffAdvV {d : ℕ} (μV : Measure V) (φV : ιV → V → ℝ)
    (dφV : Fin d → ιV → V → ℝ) (l : Fin d) : Matrix ιV ιV ℝ :=
  Matrix.of fun i j ↦ ∫ v, dφV l j v * φV i v ∂μV

/-- Evaluation of `stiffAdvV`. -/
@[simp] lemma stiffAdvV_apply {d : ℕ} (μV : Measure V) (φV : ιV → V → ℝ)
    (dφV : Fin d → ιV → V → ℝ) (l : Fin d) (i j : ιV) :
    stiffAdvV μV φV dφV l i j = ∫ v, dφV l j v * φV i v ∂μV := rfl

/-- Velocity-weighted velocity-space mass matrix
`C^{v,l}_{ij} = \int_{\Omega_v} v_l \varphi_j \varphi_i \, d\mu_v`. -/
noncomputable def velMassV {d : ℕ} (μV : Measure V) (φV : ιV → V → ℝ)
    (velCoord : Fin d → V → ℝ) (l : Fin d) : Matrix ιV ιV ℝ :=
  Matrix.of fun i j ↦ ∫ v, velCoord l v * φV j v * φV i v ∂μV

/-- Evaluation of `velMassV`. -/
@[simp] lemma velMassV_apply {d : ℕ} (μV : Measure V) (φV : ιV → V → ℝ)
    (velCoord : Fin d → V → ℝ) (l : Fin d) (i j : ιV) :
    velMassV μV φV velCoord l i j = ∫ v, velCoord l v * φV j v * φV i v ∂μV := rfl

/-- Velocity-space Lorentz cross-product matrix
`G^{v,l}_{ij} = \int_{\Omega_v} (\nabla_v \varphi_j \times v)_l \varphi_i \, d\mu_v`. -/
noncomputable def lorentzCrossV (μV : Measure V) (φV : ιV → V → ℝ)
    (dφV : Fin 3 → ιV → V → ℝ) (velCoord : V → Fin 3 → ℝ) (l : Fin 3) :
    Matrix ιV ιV ℝ :=
  Matrix.of fun i j ↦
    ∫ v, cross3 (fun m ↦ dφV m j v) (velCoord v) l * φV i v ∂μV

/-- Evaluation of `lorentzCrossV`. -/
@[simp] lemma lorentzCrossV_apply (μV : Measure V) (φV : ιV → V → ℝ)
    (dφV : Fin 3 → ιV → V → ℝ) (velCoord : V → Fin 3 → ℝ) (l : Fin 3) (i j : ιV) :
    lorentzCrossV μV φV dφV velCoord l i j =
      ∫ v, cross3 (fun m ↦ dφV m j v) (velCoord v) l * φV i v ∂μV := rfl

/-- Phase-space Galerkin mass matrix on `ιX × ιV` with respect to product measure `μX.prod μV`:
`m_{(i,j),(i',j')} =
\int_{\Omega_x \times \Omega_v} \psi_{(i',j')} \psi_{(i,j)} \, d(\mu_x \otimes \mu_v)`. -/
noncomputable def phaseMassMatrix (μX : Measure X) (μV : Measure V)
    (φX : ιX → X → ℝ) (φV : ιV → V → ℝ) : Matrix (ιX × ιV) (ιX × ιV) ℝ :=
  Matrix.of fun p q ↦
    ∫ z, tensorProductBasis φX φV q z * tensorProductBasis φX φV p z ∂(μX.prod μV)

/-- Phase-space Vlasov--Maxwell advection matrix on `ιX × ιV` (`\eqref{eq:GFEM:ts}`):
`c_{p,q}(E_h, B_h) = \int (v \cdot \nabla_x \psi_q + E_h \cdot \nabla_v \psi_q +
B_h \cdot (\nabla_v \psi_q \times v)) \psi_p`. -/
noncomputable def phaseAdvectionMatrix (μX : Measure X) (μV : Measure V)
    (φX : ιX → X → ℝ) (φV : ιV → V → ℝ)
    (dφX : Fin 3 → ιX → X → ℝ) (dφV : Fin 3 → ιV → V → ℝ)
    (velCoord : V → Fin 3 → ℝ) (Eh Bh : Fin 3 → X → ℝ) :
    Matrix (ιX × ιV) (ιX × ιV) ℝ :=
  Matrix.of fun p q ↦
    ∫ z : X × V,
      ((∑ l : Fin 3, velCoord z.2 l * (dφX l q.1 z.1 * φV q.2 z.2)) +
       (∑ l : Fin 3, Eh l z.1 * (φX q.1 z.1 * dφV l q.2 z.2)) +
       (∑ l : Fin 3, Bh l z.1 *
         (cross3 (fun m ↦ dφV m q.2 z.2) (velCoord z.2) l * φX q.1 z.1))) *
      tensorProductBasis φX φV p z ∂(μX.prod μV)

/-! ### 3. Fubini--Kronecker Factorization (`\eqref{eq:GFEM:ts}` ↔ `\eqref{eq:system}`) -/

section KroneckerFactorization

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hind : ∀ s : Finset ι, (∀ i ∈ s, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
        (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp
    | insert a s ha ih =>
      intro hfs
      simp only [Finset.sum_insert ha]
      have ha_int : Integrable (f a) μ := hfs a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hfs i (Finset.mem_insert_of_mem hi)
      refine ⟨ha_int.add hs_int, ?_⟩
      exact (integral_add ha_int hs_int).trans (congrArg _ hs_eq)
  exact (hind s hf).2

/-- **Kronecker factorization of the phase-space mass matrix** (`\eqref{eq:system}`):
with respect to the product measure `μX.prod μV`, the Galerkin mass matrix on
`\mathcal{V}_x \otimes \mathcal{V}_v` equals the Kronecker product `M^x ⊗_K M^v`. -/
theorem phaseMassMatrix_eq_kronecker (μX : Measure X) (μV : Measure V) [SFinite μX] [SFinite μV]
    (φX : ιX → X → ℝ) (φV : ιV → V → ℝ) :
    phaseMassMatrix μX μV φX φV = massMatrixX μX φX ⊗ₖ massMatrixV μV φV := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [phaseMassMatrix, Matrix.of_apply, Matrix.kronecker_apply,
    massMatrixX_apply, massMatrixV_apply, tensorProductBasis_def]
  have hmul : (fun z : X × V ↦ (φX i' z.1 * φV j' z.2) * (φX i z.1 * φV j z.2)) =
      fun z : X × V ↦ (φX i' z.1 * φX i z.1) * (φV j' z.2 * φV j z.2) := by
    ext z; ring
  rw [hmul]
  exact MeasureTheory.integral_prod_mul (fun x ↦ φX i' x * φX i x) (fun v ↦ φV j' v * φV j v)

/-- **Kronecker factorization of the phase-space Vlasov--Maxwell advection operator**
(`\eqref{eq:system}`): under integrability of the three phase-space advection summands,
`phaseAdvectionMatrix` equals
`\sum_{l=1}^3 (A^{x,l} ⊗_K C^{v,l} + C^{x,l}(E_h) ⊗_K A^{v,l} + C^{x,l}(B_h) ⊗_K G^{v,l})`. -/
theorem phaseAdvectionMatrix_eq_kronecker_sum (μX : Measure X) (μV : Measure V)
    [SFinite μX] [SFinite μV]
    (φX : ιX → X → ℝ) (φV : ιV → V → ℝ)
    (dφX : Fin 3 → ιX → X → ℝ) (dφV : Fin 3 → ιV → V → ℝ)
    (velCoord : V → Fin 3 → ℝ) (Eh Bh : Fin 3 → X → ℝ)
    (hint1 : ∀ p q : ιX × ιV,
      Integrable (fun z : X × V ↦
        (∑ l : Fin 3, velCoord z.2 l * (dφX l q.1 z.1 * φV q.2 z.2)) *
          tensorProductBasis φX φV p z) (μX.prod μV))
    (hint2 : ∀ p q : ιX × ιV,
      Integrable (fun z : X × V ↦
        (∑ l : Fin 3, Eh l z.1 * (φX q.1 z.1 * dφV l q.2 z.2)) *
          tensorProductBasis φX φV p z) (μX.prod μV))
    (hint3 : ∀ p q : ιX × ιV,
      Integrable (fun z : X × V ↦
        (∑ l : Fin 3, Bh l z.1 *
          (cross3 (fun m ↦ dφV m q.2 z.2) (velCoord z.2) l * φX q.1 z.1)) *
          tensorProductBasis φX φV p z) (μX.prod μV))
    (hint1l : ∀ (p q : ιX × ιV) (l : Fin 3),
      Integrable (fun z : X × V ↦
        (dφX l q.1 z.1 * φX p.1 z.1) * (velCoord z.2 l * φV q.2 z.2 * φV p.2 z.2))
        (μX.prod μV))
    (hint2l : ∀ (p q : ιX × ιV) (l : Fin 3),
      Integrable (fun z : X × V ↦
        (Eh l z.1 * φX q.1 z.1 * φX p.1 z.1) * (dφV l q.2 z.2 * φV p.2 z.2))
        (μX.prod μV))
    (hint3l : ∀ (p q : ιX × ιV) (l : Fin 3),
      Integrable (fun z : X × V ↦
        (Bh l z.1 * φX q.1 z.1 * φX p.1 z.1) *
          (cross3 (fun m ↦ dφV m q.2 z.2) (velCoord z.2) l * φV p.2 z.2))
        (μX.prod μV)) :
    phaseAdvectionMatrix μX μV φX φV dφX dφV velCoord Eh Bh =
      ∑ l : Fin 3,
        (stiffAdvX μX φX dφX l ⊗ₖ velMassV μV φV (fun l v ↦ velCoord v l) l +
         weightedMassX μX φX Eh l ⊗ₖ stiffAdvV μV φV dφV l +
         weightedMassX μX φX Bh l ⊗ₖ lorentzCrossV μV φV dφV velCoord l) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [phaseAdvectionMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.add_apply,
    Matrix.kronecker_apply, stiffAdvX_apply, velMassV_apply, weightedMassX_apply,
    stiffAdvV_apply, lorentzCrossV_apply]
  have h1 :
      (∫ z : X × V,
        (∑ l : Fin 3, velCoord z.2 l * (dφX l i' z.1 * φV j' z.2)) *
          tensorProductBasis φX φV (i, j) z ∂(μX.prod μV)) =
      ∑ l : Fin 3,
        (∫ x, dφX l i' x * φX i x ∂μX) * ∫ v, velCoord v l * φV j' v * φV j v ∂μV := by
    have hfun : (fun z : X × V ↦
        (∑ l : Fin 3, velCoord z.2 l * (dφX l i' z.1 * φV j' z.2)) *
          tensorProductBasis φX φV (i, j) z) =
        fun z : X × V ↦ ∑ l : Fin 3,
          (dφX l i' z.1 * φX i z.1) * (velCoord z.2 l * φV j' z.2 * φV j z.2) := by
      ext z; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [tensorProductBasis_apply]; ring
    rw [hfun, integral_finset_sum' _ (fun l _ ↦ hint1l (i, j) (i', j') l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact MeasureTheory.integral_prod_mul (fun x ↦ dφX l i' x * φX i x)
      (fun v ↦ velCoord v l * φV j' v * φV j v)
  have h2 :
      (∫ z : X × V,
        (∑ l : Fin 3, Eh l z.1 * (φX i' z.1 * dφV l j' z.2)) *
          tensorProductBasis φX φV (i, j) z ∂(μX.prod μV)) =
      ∑ l : Fin 3,
        (∫ x, Eh l x * φX i' x * φX i x ∂μX) * ∫ v, dφV l j' v * φV j v ∂μV := by
    have hfun : (fun z : X × V ↦
        (∑ l : Fin 3, Eh l z.1 * (φX i' z.1 * dφV l j' z.2)) *
          tensorProductBasis φX φV (i, j) z) =
        fun z : X × V ↦ ∑ l : Fin 3,
          (Eh l z.1 * φX i' z.1 * φX i z.1) * (dφV l j' z.2 * φV j z.2) := by
      ext z; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [tensorProductBasis_apply]; ring
    rw [hfun, integral_finset_sum' _ (fun l _ ↦ hint2l (i, j) (i', j') l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact MeasureTheory.integral_prod_mul (fun x ↦ Eh l x * φX i' x * φX i x)
      (fun v ↦ dφV l j' v * φV j v)
  have h3 :
      (∫ z : X × V,
        (∑ l : Fin 3, Bh l z.1 *
          (cross3 (fun m ↦ dφV m j' z.2) (velCoord z.2) l * φX i' z.1)) *
          tensorProductBasis φX φV (i, j) z ∂(μX.prod μV)) =
      ∑ l : Fin 3,
        (∫ x, Bh l x * φX i' x * φX i x ∂μX) *
          ∫ v, cross3 (fun m ↦ dφV m j' v) (velCoord v) l * φV j v ∂μV := by
    have hfun : (fun z : X × V ↦
        (∑ l : Fin 3, Bh l z.1 *
          (cross3 (fun m ↦ dφV m j' z.2) (velCoord z.2) l * φX i' z.1)) *
          tensorProductBasis φX φV (i, j) z) =
        fun z : X × V ↦ ∑ l : Fin 3,
          (Bh l z.1 * φX i' z.1 * φX i z.1) *
            (cross3 (fun m ↦ dφV m j' z.2) (velCoord z.2) l * φV j z.2) := by
      ext z; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [tensorProductBasis_apply]; ring
    rw [hfun, integral_finset_sum' _ (fun l _ ↦ hint3l (i, j) (i', j') l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact MeasureTheory.integral_prod_mul (fun x ↦ Bh l x * φX i' x * φX i x)
      (fun v ↦ cross3 (fun m ↦ dφV m j' v) (velCoord v) l * φV j v)
  let f1 : X × V → ℝ := fun z ↦
    (∑ l : Fin 3, velCoord z.2 l * (dφX l i' z.1 * φV j' z.2)) * tensorProductBasis φX φV (i, j) z
  let f2 : X × V → ℝ := fun z ↦
    (∑ l : Fin 3, Eh l z.1 * (φX i' z.1 * dφV l j' z.2)) * tensorProductBasis φX φV (i, j) z
  let f3 : X × V → ℝ := fun z ↦
    (∑ l : Fin 3, Bh l z.1 *
      (cross3 (fun m ↦ dφV m j' z.2) (velCoord z.2) l * φX i' z.1)) *
      tensorProductBasis φX φV (i, j) z
  have hcongr :
      (∫ z : X × V,
        ((∑ l : Fin 3, velCoord z.2 l * (dφX l i' z.1 * φV j' z.2)) +
         (∑ l : Fin 3, Eh l z.1 * (φX i' z.1 * dφV l j' z.2)) +
         (∑ l : Fin 3, Bh l z.1 *
           (cross3 (fun m ↦ dφV m j' z.2) (velCoord z.2) l * φX i' z.1))) *
        tensorProductBasis φX φV (i, j) z ∂(μX.prod μV)) =
      ∫ z : X × V, (f1 z + f2 z) + f3 z ∂(μX.prod μV) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [f1, f2, f3]
    ring
  have hf1 : Integrable f1 (μX.prod μV) := hint1 (i, j) (i', j')
  have hf2 : Integrable f2 (μX.prod μV) := hint2 (i, j) (i', j')
  have hf3 : Integrable f3 (μX.prod μV) := hint3 (i, j) (i', j')
  rw [hcongr]
  have hsum123 : (∫ z : X × V, (f1 z + f2 z) + f3 z ∂(μX.prod μV)) =
      (∫ z, f1 z ∂(μX.prod μV)) + (∫ z, f2 z ∂(μX.prod μV)) + (∫ z, f3 z ∂(μX.prod μV)) := by
    exact (integral_add (hf1.add hf2) hf3).trans
      (congrArg (· + ∫ z, f3 z ∂(μX.prod μV)) (integral_add hf1 hf2))
  rw [hsum123]
  dsimp only [f1, f2, f3]
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- **Equivalence of the semi-discrete Galerkin system (`\eqref{eq:GFEM:ts}`) and the
Kronecker-product matrix ODE system (`\eqref{eq:system}`)** on finite product index sets. -/
theorem galerkinSemiDiscrete_iff_kroneckerSystem [Fintype ιX] [Fintype ιV]
    (μX : Measure X) (μV : Measure V) [SFinite μX] [SFinite μV]
    (φX : ιX → X → ℝ) (φV : ιV → V → ℝ)
    (dφX : Fin 3 → ιX → X → ℝ) (dφV : Fin 3 → ιV → V → ℝ)
    (velCoord : V → Fin 3 → ℝ) (Eh Bh : Fin 3 → X → ℝ)
    (hint1 : ∀ p q : ιX × ιV,
      Integrable (fun z : X × V ↦
        (∑ l : Fin 3, velCoord z.2 l * (dφX l q.1 z.1 * φV q.2 z.2)) *
          tensorProductBasis φX φV p z) (μX.prod μV))
    (hint2 : ∀ p q : ιX × ιV,
      Integrable (fun z : X × V ↦
        (∑ l : Fin 3, Eh l z.1 * (φX q.1 z.1 * dφV l q.2 z.2)) *
          tensorProductBasis φX φV p z) (μX.prod μV))
    (hint3 : ∀ p q : ιX × ιV,
      Integrable (fun z : X × V ↦
        (∑ l : Fin 3, Bh l z.1 *
          (cross3 (fun m ↦ dφV m q.2 z.2) (velCoord z.2) l * φX q.1 z.1)) *
          tensorProductBasis φX φV p z) (μX.prod μV))
    (hint1l : ∀ (p q : ιX × ιV) (l : Fin 3),
      Integrable (fun z : X × V ↦
        (dφX l q.1 z.1 * φX p.1 z.1) * (velCoord z.2 l * φV q.2 z.2 * φV p.2 z.2))
        (μX.prod μV))
    (hint2l : ∀ (p q : ιX × ιV) (l : Fin 3),
      Integrable (fun z : X × V ↦
        (Eh l z.1 * φX q.1 z.1 * φX p.1 z.1) * (dφV l q.2 z.2 * φV p.2 z.2))
        (μX.prod μV))
    (hint3l : ∀ (p q : ιX × ιV) (l : Fin 3),
      Integrable (fun z : X × V ↦
        (Bh l z.1 * φX q.1 z.1 * φX p.1 z.1) *
          (cross3 (fun m ↦ dφV m q.2 z.2) (velCoord z.2) l * φV p.2 z.2))
        (μX.prod μV))
    (fVec dfVec : ιX × ιV → ℝ) :
    phaseMassMatrix μX μV φX φV *ᵥ dfVec +
      phaseAdvectionMatrix μX μV φX φV dφX dφV velCoord Eh Bh *ᵥ fVec = 0 ↔
    (massMatrixX μX φX ⊗ₖ massMatrixV μV φV) *ᵥ dfVec +
      (∑ l : Fin 3,
        (stiffAdvX μX φX dφX l ⊗ₖ velMassV μV φV (fun l v ↦ velCoord v l) l +
         weightedMassX μX φX Eh l ⊗ₖ stiffAdvV μV φV dφV l +
         weightedMassX μX φX Bh l ⊗ₖ lorentzCrossV μV φV dφV velCoord l)) *ᵥ fVec = 0 := by
  rw [phaseMassMatrix_eq_kronecker,
    phaseAdvectionMatrix_eq_kronecker_sum μX μV φX φV dφX dφV velCoord Eh Bh
      hint1 hint2 hint3 hint1l hint2l hint3l]

/-- Bridge to flat `Fin (Nx * Nv)` matrices via `TauCeti`'s `Matrix.kroneckerFinAlgEquiv`:
the reindexed phase-space mass matrix equals `kroneckerFinAlgEquiv Nx Nv ℝ (M^x ⊗ₜ[ℝ] M^v)`. -/
theorem reindex_phaseMassMatrix_eq_kroneckerFinAlgEquiv {Nx Nv : ℕ}
    (μX : Measure X) (μV : Measure V) [SFinite μX] [SFinite μV]
    (φX : Fin Nx → X → ℝ) (φV : Fin Nv → V → ℝ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (phaseMassMatrix μX μV φX φV) =
      Matrix.kroneckerFinAlgEquiv Nx Nv ℝ
        (massMatrixX μX φX ⊗ₜ[ℝ] massMatrixV μV φV) := by
  rw [phaseMassMatrix_eq_kronecker, Matrix.kroneckerFinAlgEquiv_tmul]

end KroneckerFactorization

end ElementMatrices

/-! ### 4. Partition-of-Unity Row-Sum Vanishing and Divergence-Free Skew-Symmetry -/

section AdvectionMatrixProperties

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- **Row-sum vanishing of the discrete advection matrix**
(`\sum_{j \in \mathcal{I}(i)} c_{ij} = 0`):
whenever the stencil basis functions `\{\psi_j\}_{j \in \mathcal{I}(i)}` form a partition of
unity on the support of `\psi_i` (so `\sum_{j \in \mathcal{I}(i)} \nabla \psi_j = 0` wherever
`\psi_i ≠ 0`), the row sum `\sum_{j \in \mathcal{I}(i)} (\beta_h \cdot \nabla \psi_j, \psi_i)`
vanishes. -/
theorem row_sum_advectionMatrix_eq_zero {d : ℕ} (μ : Measure Ω)
    (stencil : ι → Finset ι) (ψ : ι → Ω → ℝ) (dψ : Fin d → ι → Ω → ℝ)
    (β : Ω → Fin d → ℝ) (i : ι)
    (hint : ∀ j ∈ stencil i,
      Integrable (fun z ↦ dotProduct (β z) (fun l ↦ dψ l j z) * ψ i z) μ)
    (hpou : ∀ z, ψ i z ≠ 0 → ∀ l : Fin d, ∑ j ∈ stencil i, dψ l j z = 0) :
    ∑ j ∈ stencil i, ∫ z, dotProduct (β z) (fun l ↦ dψ l j z) * ψ i z ∂μ = 0 := by
  rw [← integral_finset_sum' _ hint]
  have hzero : (fun z ↦ ∑ j ∈ stencil i, dotProduct (β z) (fun l ↦ dψ l j z) * ψ i z) = 0 := by
    ext z; simp only [Pi.zero_apply]
    by_cases hψ : ψ i z = 0
    · simp [hψ]
    · rw [← Finset.sum_mul]
      have hdot : ∑ j ∈ stencil i, dotProduct (β z) (fun l ↦ dψ l j z) = 0 := by
        simp only [dotProduct]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun l _ ↦ by
          rw [← Finset.mul_sum, hpou z hψ l, mul_zero]
      rw [hdot, zero_mul]
  rw [hzero]
  simp

/-- **Skew-symmetry and column-sum vanishing under divergence-free integration by parts**:
for a divergence-free velocity field `\beta_h` with vanishing boundary flux (so
`\int (\beta_h \cdot \nabla \psi_j) \psi_i + \int (\beta_h \cdot \nabla \psi_i) \psi_j = 0`),
the advection matrix is skew-symmetric (`c_{ij} = -c_{ji}`) and its column sums vanish. -/
theorem advectionMatrix_skew_and_col_sum {d : ℕ} (μ : Measure Ω)
    (stencil : ι → Finset ι) (ψ : ι → Ω → ℝ) (dψ : Fin d → ι → Ω → ℝ)
    (β : Ω → Fin d → ℝ)
    (hibp : ∀ i j : ι,
      (∫ z, dotProduct (β z) (fun l ↦ dψ l j z) * ψ i z ∂μ) +
      (∫ z, dotProduct (β z) (fun l ↦ dψ l i z) * ψ j z ∂μ) = 0)
    (hrow : ∀ i : ι, ∑ j ∈ stencil i, ∫ z, dotProduct (β z) (fun l ↦ dψ l j z) * ψ i z ∂μ = 0) :
    (∀ i j : ι,
      (∫ z, dotProduct (β z) (fun l ↦ dψ l j z) * ψ i z ∂μ) =
        -(∫ z, dotProduct (β z) (fun l ↦ dψ l i z) * ψ j z ∂μ)) ∧
    (∀ j : ι, ∑ i ∈ stencil j, ∫ z, dotProduct (β z) (fun l ↦ dψ l j z) * ψ i z ∂μ = 0) := by
  have hskew : ∀ i j : ι,
      (∫ z, dotProduct (β z) (fun l ↦ dψ l j z) * ψ i z ∂μ) =
        -(∫ z, dotProduct (β z) (fun l ↦ dψ l i z) * ψ j z ∂μ) :=
    fun i j ↦ eq_neg_of_add_eq_zero_left (hibp i j)
  refine ⟨hskew, fun j ↦ ?_⟩
  simp_rw [hskew _ j, Finset.sum_neg_distrib, hrow j, neg_zero]

end AdvectionMatrixProperties

end Papers.arxiv_2609_28412
