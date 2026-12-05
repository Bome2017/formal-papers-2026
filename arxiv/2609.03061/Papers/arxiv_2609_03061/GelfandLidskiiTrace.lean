module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_03061.GelfandLidskii

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Hamiltonian ODE Correspondence and Trace Integrand Formulas (Sections 9 and 9.1)

This module formalizes Section 9 and Subsection 9.1 from Sylvain E. Cappell and Edward Y. Miller,
*Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`), under standard Lean
axioms:

* Hamiltonian generator `glHamiltonian` ($H(t) = -J f'(t) f(t)^{-1}$), forward smoothness and
  symmetry (`glHamiltonian_properties`, `glHamiltonian_within_properties`), converse linear
  Hamiltonian ODE existence and uniqueness in $\mathrm{Sp}(2n, \mathbb{R})$
  (`existsUnique_symplectic_ode`, `existsUnique_symplectic_ode_within`), the complex $J$-unitary
  Hermitian counterpart (`isHermitian_complex_glHamiltonian`), and the eigenvalue-sum trace
  identity (`trace_neg_glHamiltonian_eq_sum_eigenvalues`).
* Product trace rule (`trace_symplecticJ_mul_deriv_mul`,
  `trace_symplecticJ_mul_deriv_mul_of_orthogonal`), smoothly unitarily diagonalizable trace
  formula (`trace_symplecticJ_deriv_unitaryInclusion_conj_diagonal`), polar Duhamel and invertible
  logarithm trace formulas (`trace_symplecticJ_deriv_eq_glPolar_add_integral`,
  `trace_symplecticJ_deriv_eq_glPolar_of_isUnit`) with singular-$A$ counterexample
  (`glPolarLog_not_isUnit_counterexample`), and the Iwasawa retraction trace identity
  (`trace_symplecticJ_deriv_eq_unitaryRetract_sub_trace`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Matrix NormedSpace Set
open scoped ComplexOrder ContDiff MatrixOrder Matrix.Norms.L2Operator Topology

/-- Local `L²`-operator `NormedAlgebra ℝ` instance for real matrices. -/
local instance instL2OpNormedAlgebraRealGLTrace {m : Type*} [Fintype m] [DecidableEq m] :
    NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal

/-- Local `L²`-operator `NormedAlgebra ℝ` instance for complex matrices. -/
local instance instL2OpNormedAlgebraComplexGLTrace {m : Type*} [Fintype m] [DecidableEq m] :
    NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal

private def mkCLMTrace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) :
    E →L[ℝ] F := LinearMap.toContinuousLinearMap f

private theorem contDiffAt_inv_l2OpTrace {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ∞ω} {A : Matrix m m ℝ} (hA : IsUnit A) :
    ContDiffAt ℝ k (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) A := by
  obtain ⟨u, rfl⟩ := hA
  exact (funext nonsing_inv_eq_ringInverse : (Inv.inv : Matrix m m ℝ → _) = Ring.inverse) ▸
    contDiffAt_ringInverse (n := k) ℝ u

private theorem isOpen_isUnit_detTrace {m : Type*} [Fintype m] [DecidableEq m] :
    IsOpen {N : Matrix m m ℝ | IsUnit N.det} := by
  have heq : {N : Matrix m m ℝ | IsUnit N.det} = Matrix.det ⁻¹' {(0 : ℝ)}ᶜ := by
    ext N; simp [isUnit_iff_ne_zero]
  rw [heq]
  exact isOpen_compl_singleton.preimage
    (continuous_id : Continuous (id : Matrix m m ℝ → Matrix m m ℝ)).matrix_det

private theorem hasDerivAt_inv_matrix {m : Type*} [Fintype m] [DecidableEq m]
    {f : ℝ → Matrix m m ℝ} {f' : Matrix m m ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hu : IsUnit (f t)) :
    HasDerivAt (fun s ↦ (f s)⁻¹) (-(f t)⁻¹ * f' * (f t)⁻¹) t := by
  have hdet : IsUnit (f t).det := (isUnit_iff_isUnit_det _).1 hu
  have hinv := (((contDiffAt_inv_l2OpTrace (k := 1) hu).differentiableAt one_ne_zero).comp t
    hf.differentiableAt).hasDerivAt
  have hev : (fun _ : ℝ ↦ (1 : Matrix m m ℝ)) =ᶠ[𝓝 t] f * fun s ↦ (f s)⁻¹ := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (isOpen_isUnit_detTrace.mem_nhds hdet)]
      with s hs using (mul_nonsing_inv _ hs).symm
  have h0 := ((hf.mul hinv).congr_of_eventuallyEq hev).unique (hasDerivAt_const t 1)
  refine hinv.congr_deriv ?_
  simpa [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet] using
    congrArg ((f t)⁻¹ * ·) (eq_neg_of_add_eq_zero_right h0)

/-! ### Theorem 9.1: Hamiltonian ODE for symplectic curves -/

section HamiltonianODE

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Gelfand–Lidskii Hamiltonian generator $H(t) = -J f'(t) f(t)^{-1}$ of a matrix path `f`. -/
def glHamiltonian (f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ) (t : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  -symplecticJ n ℝ * deriv f t * (f t)⁻¹

/-- Within-set Hamiltonian generator $H_s(t) = -J (\mathrm{derivWithin}\, f\, s\, t) f(t)^{-1}$. -/
def glHamiltonianWithin (f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ) (s : Set ℝ) (t : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  -symplecticJ n ℝ * derivWithin f s t * (f t)⁻¹

private theorem isSymm_neg_symplecticJ_mul_of_symplectic {M M' : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ)
    (hrel : M'ᵀ * symplecticJ n ℝ * M + Mᵀ * symplecticJ n ℝ * M' = 0) :
    (-symplecticJ n ℝ * M' * M⁻¹).IsSymm := by
  have hdet : IsUnit M.det := SymplecticGroup.symplectic_det hM
  have hMT_det : IsUnit Mᵀ.det := by rwa [det_transpose]
  have hsp : Mᵀ * symplecticJ n ℝ * M = symplecticJ n ℝ := mem_symplecticGroup_iff_symplecticJ.1 hM
  have hskew : (M⁻¹)ᵀ * (M'ᵀ * symplecticJ n ℝ * M + Mᵀ * symplecticJ n ℝ * M') * M⁻¹ = 0 := by
    rw [hrel, Matrix.mul_zero, Matrix.zero_mul]
  rw [Matrix.IsSymm]
  have hexp : (-symplecticJ n ℝ * M' * M⁻¹)ᵀ - (-symplecticJ n ℝ * M' * M⁻¹) =
      (M⁻¹)ᵀ * (M'ᵀ * symplecticJ n ℝ * M + Mᵀ * symplecticJ n ℝ * M') * M⁻¹ := by
    rw [transpose_mul, transpose_mul, transpose_neg, symplecticJ_transpose, neg_neg,
      ← Matrix.mul_assoc (M⁻¹)ᵀ, Matrix.mul_add, Matrix.add_mul]
    have h1 : (M⁻¹)ᵀ * (M'ᵀ * symplecticJ n ℝ * M) * M⁻¹ = (M⁻¹)ᵀ * M'ᵀ * symplecticJ n ℝ := by
      calc (M⁻¹)ᵀ * (M'ᵀ * symplecticJ n ℝ * M) * M⁻¹
          = (M⁻¹)ᵀ * M'ᵀ * symplecticJ n ℝ * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (M⁻¹)ᵀ * M'ᵀ * symplecticJ n ℝ := by rw [mul_nonsing_inv _ hdet, mul_one]
    have h2 : (M⁻¹)ᵀ * (Mᵀ * symplecticJ n ℝ * M') * M⁻¹ = symplecticJ n ℝ * M' * M⁻¹ := by
      calc (M⁻¹)ᵀ * (Mᵀ * symplecticJ n ℝ * M') * M⁻¹
          = ((Mᵀ)⁻¹ * Mᵀ) * (symplecticJ n ℝ * M' * M⁻¹) := by
            rw [transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
        _ = symplecticJ n ℝ * M' * M⁻¹ := by rw [nonsing_inv_mul _ hMT_det, one_mul]
    rw [h1, h2, sub_eq_add_neg, Matrix.neg_mul, Matrix.neg_mul, neg_neg]
  exact sub_eq_zero.1 (hexp.trans hskew)

/-- Global form of Theorem 9.1 (`\label{thmGL2}`, forward direction): for a `C^k` symplectic curve
`f` (`1 ≤ k`), `glHamiltonian f` is `C^{k-1}`, symmetric-valued, and satisfies
`deriv f t = symplecticJ n ℝ * glHamiltonian f t * f t`. -/
theorem glHamiltonian_properties {k : ℕ∞ω} (hk : 1 ≤ k)
    {f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hf : ContDiff ℝ k f)
    (hsp : ∀ t, f t ∈ Matrix.symplecticGroup n ℝ) :
    ContDiff ℝ (k - 1) (glHamiltonian f) ∧
      (∀ t, (glHamiltonian f t).IsSymm) ∧
      (∀ t, deriv f t = symplecticJ n ℝ * glHamiltonian f t * f t) := by
  have hk' : k - 1 + 1 = k := tsub_add_cancel_of_le hk
  have hdf : ContDiff ℝ (k - 1) (deriv f) := by
    simpa only [derivWithin_univ, contDiffOn_univ] using
      hf.contDiffOn.derivWithin uniqueDiffOn_univ (by rw [hk'])
  have hinv : ContDiff ℝ (k - 1) (fun t ↦ (f t)⁻¹) :=
    contDiff_iff_contDiffAt.2 fun t ↦ (contDiffAt_inv_l2OpTrace
      ((isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det (hsp t)))).comp t
      (hf.of_le tsub_le_self).contDiffAt
  refine ⟨(contDiff_const.mul hdf).mul hinv, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hfd : HasDerivAt f (deriv f t) t :=
      (hf.differentiable (ne_of_gt (lt_of_lt_of_le zero_lt_one hk))).differentiableAt.hasDerivAt
    let htCLM := mkCLMTrace (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix (n ⊕ n) (n ⊕ n) ℝ)
      { toFun := Matrix.transpose, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hfTd : HasDerivAt (fun s ↦ (f s)ᵀ) (deriv f t)ᵀ t :=
      (htCLM.hasFDerivAt.comp_hasDerivAt t hfd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hprod : HasDerivAt (fun _ ↦ symplecticJ n ℝ)
        ((deriv f t)ᵀ * symplecticJ n ℝ * f t + (f t)ᵀ * symplecticJ n ℝ * deriv f t) t :=
      ((hfTd.mul_const (symplecticJ n ℝ)).mul hfd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (mem_symplecticGroup_iff_symplecticJ.1 (hsp s)).symm)
    exact isSymm_neg_symplecticJ_mul_of_symplectic (hsp t)
      (hprod.unique (hasDerivAt_const t (symplecticJ n ℝ)))
  · have hdet : IsUnit (f t).det := SymplecticGroup.symplectic_det (hsp t)
    calc deriv f t = (-symplecticJ n ℝ * symplecticJ n ℝ) * deriv f t * ((f t)⁻¹ * f t) := by
          rw [Matrix.neg_mul, symplecticJ_sq, neg_neg, one_mul, nonsing_inv_mul _ hdet, mul_one]
      _ = symplecticJ n ℝ * glHamiltonian f t * f t := by
          simp only [glHamiltonian, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Compact-interval `[a, b]` form of Theorem 9.1 (`\label{thmGL2}`, forward direction). -/
theorem glHamiltonian_within_properties {a b : ℝ} (hab : a < b) {k : ℕ∞ω} (hk : 1 ≤ k)
    {f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hf : ContDiffOn ℝ k f (Icc a b))
    (hsp : ∀ t ∈ Icc a b, f t ∈ Matrix.symplecticGroup n ℝ) :
    ContDiffOn ℝ (k - 1) (glHamiltonianWithin f (Icc a b)) (Icc a b) ∧
      (∀ t ∈ Icc a b, (glHamiltonianWithin f (Icc a b) t).IsSymm) ∧
      (∀ t ∈ Icc a b, derivWithin f (Icc a b) t =
        symplecticJ n ℝ * glHamiltonianWithin f (Icc a b) t * f t) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hk' : k - 1 + 1 = k := tsub_add_cancel_of_le hk
  have hdf : ContDiffOn ℝ (k - 1) (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin hu (by rw [hk'])
  have hinv_on : ContDiffOn ℝ (k - 1) (Inv.inv : Matrix (n ⊕ n) (n ⊕ n) ℝ → _) {A | IsUnit A} :=
    fun _ hA ↦ (contDiffAt_inv_l2OpTrace hA).contDiffWithinAt
  have hinv : ContDiffOn ℝ (k - 1) (fun t ↦ (f t)⁻¹) (Icc a b) :=
    hinv_on.comp (hf.of_le tsub_le_self) fun t ht ↦
      (isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det (hsp t ht))
  refine ⟨(contDiffOn_const.mul hdf).mul hinv, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hfd : HasDerivWithinAt f (derivWithin f (Icc a b) t) (Icc a b) t :=
      (hf.differentiableOn (ne_of_gt (lt_of_lt_of_le zero_lt_one hk)) t ht).hasDerivWithinAt
    let htCLM := mkCLMTrace (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix (n ⊕ n) (n ⊕ n) ℝ)
      { toFun := Matrix.transpose, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hfTd : HasDerivWithinAt (fun s ↦ (f s)ᵀ) (derivWithin f (Icc a b) t)ᵀ (Icc a b) t :=
      (htCLM.hasFDerivAt.comp_hasDerivWithinAt t hfd).congr (fun _ _ ↦ rfl) rfl
    have hprod : HasDerivWithinAt (fun _ ↦ symplecticJ n ℝ)
        ((derivWithin f (Icc a b) t)ᵀ * symplecticJ n ℝ * f t +
          (f t)ᵀ * symplecticJ n ℝ * derivWithin f (Icc a b) t) (Icc a b) t :=
      ((hfTd.mul_const (symplecticJ n ℝ)).mul hfd).congr
        (fun s hs ↦ (mem_symplecticGroup_iff_symplecticJ.1 (hsp s hs)).symm)
        (mem_symplecticGroup_iff_symplecticJ.1 (hsp t ht)).symm
    have hrel : (derivWithin f (Icc a b) t)ᵀ * symplecticJ n ℝ * f t +
        (f t)ᵀ * symplecticJ n ℝ * derivWithin f (Icc a b) t = 0 := by
      have hd1 := hprod.derivWithin (hu t ht)
      have hd0 := (hasDerivWithinAt_const t (Icc a b) (symplecticJ n ℝ)).derivWithin (hu t ht)
      exact hd1.symm.trans hd0
    exact isSymm_neg_symplecticJ_mul_of_symplectic (hsp t ht) hrel
  · have hdet : IsUnit (f t).det := SymplecticGroup.symplectic_det (hsp t ht)
    calc derivWithin f (Icc a b) t
        = (-symplecticJ n ℝ * symplecticJ n ℝ) * derivWithin f (Icc a b) t * ((f t)⁻¹ * f t) := by
          rw [Matrix.neg_mul, symplecticJ_sq, neg_neg, one_mul, nonsing_inv_mul _ hdet, mul_one]
      _ = symplecticJ n ℝ * glHamiltonianWithin f (Icc a b) t * f t := by
          simp only [glHamiltonianWithin, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private theorem symplectic_of_ode_within {s : Set ℝ} (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {H f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hH : ∀ t ∈ s, (H t).IsSymm)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (symplecticJ n ℝ * H t * f t) s t)
    (hf0 : f t₀ ∈ Matrix.symplecticGroup n ℝ) :
    ∀ t ∈ s, f t ∈ Matrix.symplecticGroup n ℝ := by
  let htCLM := mkCLMTrace (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix (n ⊕ n) (n ⊕ n) ℝ)
    { toFun := Matrix.transpose, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hzero : ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (f τ)ᵀ * symplecticJ n ℝ * f τ) 0 s t := by
    intro t ht
    have hfT : HasDerivWithinAt (fun τ ↦ (f τ)ᵀ) (symplecticJ n ℝ * H t * f t)ᵀ s t :=
      (htCLM.hasFDerivAt.comp_hasDerivWithinAt t (hf t ht)).congr (fun _ _ ↦ rfl) rfl
    have hmul_d := ((hfT.mul_const (symplecticJ n ℝ)).mul (hf t ht)).congr (fun _ _ ↦ rfl) rfl
    refine hmul_d.congr_deriv ?_
    rw [transpose_mul, transpose_mul, (hH t ht).eq, symplecticJ_transpose]
    calc (f t)ᵀ * (H t * -symplecticJ n ℝ) * symplecticJ n ℝ * f t +
            (f t)ᵀ * symplecticJ n ℝ * (symplecticJ n ℝ * H t * f t)
        = -((f t)ᵀ * H t * (symplecticJ n ℝ * symplecticJ n ℝ) * f t) +
            (f t)ᵀ * (symplecticJ n ℝ * symplecticJ n ℝ) * H t * f t := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by
          rw [symplecticJ_sq]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg, add_neg_cancel]
  intro t ht
  rw [mem_symplecticGroup_iff_symplecticJ]
  exact (hs.eq_of_hasDerivWithinAt_zero hzero ht ht₀).trans
    (mem_symplecticGroup_iff_symplecticJ.1 hf0)

/-- Global converse of Theorem 9.1: for any continuous symmetric path `H` on `ℝ`
and initial time `t₀` (in particular `t₀ = 0`), there is a unique global solution `f` of
`f' t = J H(t) f(t)` with `f t₀ = 1`, and `f t ∈ Sp(2n, ℝ)` for all `t`. -/
theorem existsUnique_symplectic_ode {H : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hHcont : Continuous H)
    (hHsymm : ∀ t, (H t).IsSymm) (t₀ : ℝ) :
    ∃! f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ,
      (∀ t, HasDerivAt f (symplecticJ n ℝ * H t * f t) t) ∧ f t₀ = 1 ∧
        ∀ t, f t ∈ Matrix.symplecticGroup n ℝ := by
  let p : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun t ↦ symplecticJ n ℝ * H t
  have hp : Continuous p := continuous_const.mul hHcont
  let f₀ : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun t ↦
    TauCeti.dysonSeriesLeft p t * TauCeti.dysonSeries (-p) t₀
  have hf₀_deriv (t : ℝ) : HasDerivAt f₀ (symplecticJ n ℝ * H t * f₀ t) t := by
    simpa only [f₀, p, Matrix.mul_assoc] using
      (TauCeti.hasDerivAt_dysonSeriesLeft hp t).mul_const (TauCeti.dysonSeries (-p) t₀)
  have hf₀_init : f₀ t₀ = 1 := TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp t₀
  have hf₀_sp : ∀ t, f₀ t ∈ Matrix.symplecticGroup n ℝ := fun t ↦
    symplectic_of_ode_within isPreconnected_univ (mem_univ t₀) (fun s _ ↦ hHsymm s)
      (fun s _ ↦ (hf₀_deriv s).hasDerivWithinAt) (hf₀_init.symm ▸ one_mem _) t (mem_univ t)
  refine ⟨f₀, ⟨hf₀_deriv, hf₀_init, hf₀_sp⟩, fun g ⟨hg_deriv, hg_init, _⟩ ↦ funext fun t ↦ ?_⟩
  have hgt := TauCeti.eq_dysonSeriesLeft_mul hp hg_deriv t
  have hgt₀ := TauCeti.eq_dysonSeriesLeft_mul hp hg_deriv t₀
  rw [hg_init] at hgt₀
  calc g t = TauCeti.dysonSeriesLeft p t * (TauCeti.dysonSeries (-p) t₀ *
          (TauCeti.dysonSeriesLeft p t₀ * g 0)) := by
        rw [← Matrix.mul_assoc (TauCeti.dysonSeries (-p) t₀),
          TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hp t₀, one_mul, ← hgt]
    _ = f₀ t := by rw [← hgt₀, mul_one]

/-- Compact-interval `[a, b]` converse of Theorem 9.1, anchored at any
`t₀ ∈ [a, b]` (including `t₀ = 0` when `0 ∈ [a, b]`). -/
theorem existsUnique_symplectic_ode_within {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    {H : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hHcont : ContinuousOn H (Icc a b))
    (hHsymm : ∀ t ∈ Icc a b, (H t).IsSymm) :
    ∃ f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ,
      (∀ t ∈ Icc a b, HasDerivWithinAt f (symplecticJ n ℝ * H t * f t) (Icc a b) t) ∧
      f t₀ = 1 ∧ (∀ t ∈ Icc a b, f t ∈ Matrix.symplecticGroup n ℝ) ∧
      ∀ g : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ,
        (∀ t ∈ Icc a b, HasDerivWithinAt g (symplecticJ n ℝ * H t * g t) (Icc a b) t) →
        g t₀ = 1 → EqOn g f (Icc a b) := by
  let Hext : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun t ↦ H (Set.projIcc a b hab t)
  have hHext_cont : Continuous Hext :=
    hHcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (Set.projIcc a b hab t).2
  have hHext_symm : ∀ t, (Hext t).IsSymm := fun t ↦ hHsymm _ (Set.projIcc a b hab t).2
  obtain ⟨f, ⟨hf_deriv, hf_init, hf_sp⟩, _⟩ :=
    existsUnique_symplectic_ode hHext_cont hHext_symm t₀
  have hf_within : ∀ t ∈ Icc a b, HasDerivWithinAt f (symplecticJ n ℝ * H t * f t) (Icc a b) t := by
    intro t ht
    simpa only [Hext, Set.projIcc_of_mem hab ht] using (hf_deriv t).hasDerivWithinAt
  refine ⟨f, hf_within, hf_init, fun t _ ↦ hf_sp t, fun g hg hg0 t ht ↦ ?_⟩
  let p : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun s ↦ symplecticJ n ℝ * Hext s
  have hp : Continuous p := continuous_const.mul hHext_cont
  let Ψ : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := TauCeti.dysonSeries (-p)
  have hzero : ∀ s ∈ Icc a b, HasDerivWithinAt (fun τ ↦ Ψ τ * (g τ - f τ)) 0 (Icc a b) s := by
    intro s hs
    have hps : p s = symplecticJ n ℝ * H s := by simp [p, Hext, Set.projIcc_of_mem hab hs]
    have hΨd : HasDerivWithinAt Ψ (-Ψ s * (symplecticJ n ℝ * H s)) (Icc a b) s := by
      simpa [Ψ, hps, Matrix.neg_mul] using
        (TauCeti.hasDerivAt_dysonSeries hp.neg s).hasDerivWithinAt
    have hgd := ((hg s hs).sub (hf_within s hs)).congr (fun _ _ ↦ rfl) rfl
    refine ((hΨd.mul hgd).congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
    calc (-Ψ s * (symplecticJ n ℝ * H s)) * (g s - f s) +
            Ψ s * (symplecticJ n ℝ * H s * g s - symplecticJ n ℝ * H s * f s)
        = -(Ψ s * (symplecticJ n ℝ * H s) * (g s - f s)) +
            Ψ s * (symplecticJ n ℝ * H s) * (g s - f s) := by
          rw [← Matrix.mul_sub]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := neg_add_cancel _
  have hconst := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hzero ht ht₀
  rw [hg0, hf_init, sub_self, Matrix.mul_zero] at hconst
  have hlhs : TauCeti.dysonSeriesLeft p t * (Ψ t * (g t - f t)) = g t - f t := by
    rw [← Matrix.mul_assoc, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp t, one_mul]
  exact sub_eq_zero.1 (hlhs.symm.trans (by rw [hconst, Matrix.mul_zero]))

/-- Complex $J$-unitary remark in Section 9: if $f_\#(t)^* J f_\#(t) = J$, then
$-J f_\#'(t) f_\#(t)^{-1}$ is Hermitian. -/
theorem isHermitian_complex_glHamiltonian {f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t)
    (hJ : ∀ s, (f s)ᴴ * symplecticJ n ℂ * f s = symplecticJ n ℂ) :
    (-symplecticJ n ℂ * deriv f t * (f t)⁻¹).IsHermitian := by
  have hJdet : IsUnit (symplecticJ n ℂ).det := by
    rw [symplecticJ_eq_neg_J]
    exact SymplecticGroup.symplectic_det (SymplecticGroup.neg_mem (SymplecticGroup.J_mem n ℂ))
  have hf_det : IsUnit (f t).det := by
    have hd := congrArg det (hJ t)
    rw [det_mul, det_mul] at hd
    exact isUnit_of_mul_isUnit_right (hd ▸ hJdet)
  have hfH_det : IsUnit (f t)ᴴ.det := by rw [det_conjTranspose]; exact hf_det.star
  let hctCLM := mkCLMTrace (E := Matrix (n ⊕ n) (n ⊕ n) ℂ) (F := Matrix (n ⊕ n) (n ⊕ n) ℂ)
    { toFun := conjTranspose
      map_add' := fun A B ↦ conjTranspose_add A B
      map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }
  have hfHd : HasDerivAt (fun s ↦ (f s)ᴴ) (deriv f t)ᴴ t :=
    (hctCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hprod : HasDerivAt (fun _ ↦ symplecticJ n ℂ)
      ((deriv f t)ᴴ * symplecticJ n ℂ * f t + (f t)ᴴ * symplecticJ n ℂ * deriv f t) t :=
    ((hfHd.mul_const (symplecticJ n ℂ)).mul hf.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hJ s).symm)
  have hrel : (deriv f t)ᴴ * symplecticJ n ℂ * f t + (f t)ᴴ * symplecticJ n ℂ * deriv f t = 0 :=
    hprod.unique (hasDerivAt_const t (symplecticJ n ℂ))
  have hJH : (symplecticJ n ℂ)ᴴ = -symplecticJ n ℂ := by
    ext (i | i) (j | j) <;>
      simp [symplecticJ_eq_neg_J, Matrix.J, conjTranspose_apply, Matrix.one_apply, eq_comm]
  rw [IsHermitian]
  have hdiff : (-symplecticJ n ℂ * deriv f t * (f t)⁻¹)ᴴ -
      (-symplecticJ n ℂ * deriv f t * (f t)⁻¹) =
      ((f t)⁻¹)ᴴ * ((deriv f t)ᴴ * symplecticJ n ℂ * f t +
        (f t)ᴴ * symplecticJ n ℂ * deriv f t) * (f t)⁻¹ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_neg, hJH, neg_neg,
      ← Matrix.mul_assoc ((f t)⁻¹)ᴴ, Matrix.mul_add, Matrix.add_mul]
    have h1 : ((f t)⁻¹)ᴴ * ((deriv f t)ᴴ * symplecticJ n ℂ * f t) * (f t)⁻¹ =
        ((f t)⁻¹)ᴴ * (deriv f t)ᴴ * symplecticJ n ℂ := by
      calc ((f t)⁻¹)ᴴ * ((deriv f t)ᴴ * symplecticJ n ℂ * f t) * (f t)⁻¹
          = ((f t)⁻¹)ᴴ * (deriv f t)ᴴ * symplecticJ n ℂ * (f t * (f t)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = ((f t)⁻¹)ᴴ * (deriv f t)ᴴ * symplecticJ n ℂ := by rw [mul_nonsing_inv _ hf_det, mul_one]
    have h2 : ((f t)⁻¹)ᴴ * ((f t)ᴴ * symplecticJ n ℂ * deriv f t) * (f t)⁻¹ =
        symplecticJ n ℂ * deriv f t * (f t)⁻¹ := by
      calc ((f t)⁻¹)ᴴ * ((f t)ᴴ * symplecticJ n ℂ * deriv f t) * (f t)⁻¹
          = (((f t)ᴴ)⁻¹ * (f t)ᴴ) * (symplecticJ n ℂ * deriv f t * (f t)⁻¹) := by
            rw [conjTranspose_nonsing_inv]; simp only [Matrix.mul_assoc]
        _ = symplecticJ n ℂ * deriv f t * (f t)⁻¹ := by rw [nonsing_inv_mul _ hfH_det, one_mul]
    rw [h1, h2, sub_eq_add_neg, Matrix.neg_mul, Matrix.neg_mul, neg_neg]
  exact sub_eq_zero.1 (hdiff.trans (by rw [hrel, Matrix.mul_zero, Matrix.zero_mul]))

/-- Eigenvalue-sum trace identity:
`(-glHamiltonian f t).trace = (J * f'(t) * f(t)⁻¹).trace = ∑ i, hH.eigenvalues i`. -/
theorem trace_neg_glHamiltonian_eq_sum_eigenvalues {f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} {t : ℝ}
    (hH : (-glHamiltonian f t).IsHermitian) :
    (-glHamiltonian f t).trace = (symplecticJ n ℝ * deriv f t * (f t)⁻¹).trace ∧
      (-glHamiltonian f t).trace = ∑ i, hH.eigenvalues i :=
  ⟨by simp [glHamiltonian], by simpa using hH.trace_eq_sum_eigenvalues⟩

end HamiltonianODE

/-! ### Section 9.1 Lemma 1 & Theorems 9.2–9.4 -/

section TraceFormulas

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Section 9.1 Lemma: product trace identity for `J (R S)' (R S)⁻¹`. -/
theorem trace_symplecticJ_mul_deriv_mul {R S : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}
    {R' S' : Matrix (n ⊕ n) (n ⊕ n) ℝ} {t : ℝ}
    (hR : HasDerivAt R R' t) (hS : HasDerivAt S S' t) (hSu : IsUnit (S t).det) :
    (symplecticJ n ℝ * deriv (fun s ↦ R s * S s) t * (R t * S t)⁻¹).trace =
      (symplecticJ n ℝ * R' * (R t)⁻¹).trace +
        (((R t)⁻¹ * symplecticJ n ℝ * R t) * S' * (S t)⁻¹).trace := by
  have hd : deriv (fun s ↦ R s * S s) t = R' * S t + R t * S' :=
    ((hR.mul hS).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
  rw [hd, Matrix.mul_inv_rev, Matrix.mul_add, Matrix.add_mul, trace_add]
  congr 1
  · calc (symplecticJ n ℝ * (R' * S t) * ((S t)⁻¹ * (R t)⁻¹)).trace
        = (symplecticJ n ℝ * R' * (S t * (S t)⁻¹) * (R t)⁻¹).trace := by
          simp only [Matrix.mul_assoc]
      _ = (symplecticJ n ℝ * R' * (R t)⁻¹).trace := by rw [mul_nonsing_inv _ hSu, mul_one]
  · calc (symplecticJ n ℝ * (R t * S') * ((S t)⁻¹ * (R t)⁻¹)).trace
        = ((symplecticJ n ℝ * R t * S' * (S t)⁻¹) * (R t)⁻¹).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((R t)⁻¹ * (symplecticJ n ℝ * R t * S' * (S t)⁻¹)).trace := trace_mul_comm _ _
      _ = (((R t)⁻¹ * symplecticJ n ℝ * R t) * S' * (S t)⁻¹).trace := by
          simp only [Matrix.mul_assoc]

/-- Orthogonal-symplectic specialization of Lemma `\label{lemma1}`: when `R(t) ∈ Sp(2n, ℝ) ∩ O(2n)`,
`R(t)⁻¹ J R(t) = J` and the trace is additive. -/
theorem trace_symplecticJ_mul_deriv_mul_of_orthogonal {R S : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}
    {R' S' : Matrix (n ⊕ n) (n ⊕ n) ℝ} {t : ℝ}
    (hR : HasDerivAt R R' t) (hS : HasDerivAt S S' t)
    (hRsp : R t ∈ Matrix.symplecticGroup n ℝ) (hRorth : (R t)ᵀ * R t = 1)
    (hSu : IsUnit (S t).det) :
    (R t)⁻¹ * symplecticJ n ℝ * R t = symplecticJ n ℝ ∧
      (symplecticJ n ℝ * deriv (fun s ↦ R s * S s) t * (R t * S t)⁻¹).trace =
        (symplecticJ n ℝ * R' * (R t)⁻¹).trace + (symplecticJ n ℝ * S' * (S t)⁻¹).trace := by
  have hRinv : (R t)⁻¹ = (R t)ᵀ := Matrix.inv_eq_left_inv hRorth
  have hRJ : (R t)⁻¹ * symplecticJ n ℝ * R t = symplecticJ n ℝ := by
    rw [hRinv]; exact mem_symplecticGroup_iff_symplecticJ.1 hRsp
  exact ⟨hRJ, by rw [trace_symplecticJ_mul_deriv_mul hR hS hSu, hRJ]⟩

/-- A diagonal matrix of unit-circle phases `e^{i φ_j}` lies in `U(n)`. -/
theorem diagonal_circleExp_mem_unitaryGroup (φ : n → ℝ) :
    Matrix.diagonal (fun j ↦ (Circle.exp (φ j) : ℂ)) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hnorm : star (Circle.exp (φ i) : ℂ) * (Circle.exp (φ i) : ℂ) = 1 := by
      rw [mul_comm]; simpa [Complex.mul_conj] using Circle.normSq_coe (Circle.exp (φ i))
    simpa using hnorm
  · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private theorem hasDerivAt_real_matrix_of_entries {m : Type*} [Finite m]
    {f : ℝ → Matrix m m ℝ} {f' : Matrix m m ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t) :
    HasDerivAt f f' t := by
  cases nonempty_fintype m; classical
  let L : ((m × m) → ℝ) →L[ℝ] Matrix m m ℝ := mkCLMTrace
    { toFun := fun v ↦ Matrix.of fun i j ↦ v (i, j), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hp : HasDerivAt (fun s (p : m × m) ↦ f s p.1 p.2) (fun p : m × m ↦ f' p.1 p.2) t :=
    hasDerivAt_pi.2 fun p ↦ h p.1 p.2
  exact (L.hasFDerivAt.comp_hasDerivAt t hp).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem hasDerivAt_complex_matrix_of_entries {m : Type*} [Finite m]
    {f : ℝ → Matrix m m ℂ} {f' : Matrix m m ℂ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t) :
    HasDerivAt f f' t := by
  cases nonempty_fintype m; classical
  let L : ((m × m) → ℂ) →L[ℝ] Matrix m m ℂ := mkCLMTrace
    { toFun := fun v ↦ Matrix.of fun i j ↦ v (i, j), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hp : HasDerivAt (fun s (p : m × m) ↦ f s p.1 p.2) (fun p : m × m ↦ f' p.1 p.2) t :=
    hasDerivAt_pi.2 fun p ↦ h p.1 p.2
  exact (L.hasFDerivAt.comp_hasDerivAt t hp).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Theorem 9.2: for a path `g(s) = V(s) Diag(e^{i θ_j(s)}) V(s)⁻¹` in `U(n)` with
`V` and `θ_j` differentiable at `t`, `Trace(J K(g)'(t) K(g(t))⁻¹) = 2 ∑_j θ_j'(t)`. -/
theorem trace_symplecticJ_deriv_unitaryInclusion_conj_diagonal
    {V : ℝ → Matrix.unitaryGroup n ℂ} {θ : n → ℝ → ℝ} {t : ℝ}
    (hV : DifferentiableAt ℝ (fun s ↦ (V s : Matrix n n ℂ)) t)
    (hθ : ∀ j, DifferentiableAt ℝ (θ j) t) :
    let D : ℝ → Matrix.unitaryGroup n ℂ := fun s ↦
      ⟨Matrix.diagonal (fun j ↦ (Circle.exp (θ j s) : ℂ)),
        diagonal_circleExp_mem_unitaryGroup (fun j ↦ θ j s)⟩
    let g : ℝ → Matrix.unitaryGroup n ℂ := fun s ↦ V s * D s * (V s)⁻¹
    (symplecticJ n ℝ * deriv (fun s ↦ (unitaryInclusion (g s)).1) t *
        ((unitaryInclusion (g t)).1)⁻¹).trace =
      2 * ∑ j : n, deriv (θ j) t := by
  intro D g
  let rCLM := mkCLMTrace (E := Matrix n n ℂ) (F := Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (Matrix.realifyLinearMap n n ℂ)
  have hr_apply (A : Matrix n n ℂ) : rCLM A = A.realify := Matrix.realifyLinearMap_apply A
  let KV : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun s ↦ (unitaryInclusion (V s)).1
  let KD : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun s ↦ (unitaryInclusion (D s)).1
  let KVi : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun s ↦ (unitaryInclusion (V s)⁻¹).1
  have hKV_orth (s : ℝ) : (KV s)ᵀ * KV s = 1 := (mem_orthogonalGroup_iff' (n ⊕ n) ℝ).1
    ((mem_range_unitaryInclusion_iff (M := unitaryInclusion (V s))).1 ⟨V s, rfl⟩)
  have hKD_orth (s : ℝ) : (KD s)ᵀ * KD s = 1 := (mem_orthogonalGroup_iff' (n ⊕ n) ℝ).1
    ((mem_range_unitaryInclusion_iff (M := unitaryInclusion (D s))).1 ⟨D s, rfl⟩)
  have hKV_inv (s : ℝ) : KVi s = (KV s)⁻¹ :=
    (Matrix.inv_eq_right_inv (congrArg Subtype.val
      ((unitaryInclusion.map_mul (V s) (V s)⁻¹).symm.trans
        (by rw [mul_inv_cancel, unitaryInclusion.map_one])))).symm
  have hKV_d : HasDerivAt KV (rCLM (deriv (fun s ↦ (V s : Matrix n n ℂ)) t)) t :=
    (rCLM.hasFDerivAt.comp_hasDerivAt t hV.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦
        (coe_unitaryInclusion (V s)).trans (hr_apply (V s : Matrix n n ℂ)).symm)
  have hKV_isUnit : IsUnit (KV t) :=
    (isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det (unitaryInclusion (V t)).2)
  have hKVi_d : HasDerivAt KVi
      (-(KV t)⁻¹ * rCLM (deriv (fun s ↦ (V s : Matrix n n ℂ)) t) * (KV t)⁻¹) t :=
    (hasDerivAt_inv_matrix hKV_d hKV_isUnit).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hKV_inv)
  let θ' : n → ℝ := fun j ↦ deriv (θ j) t
  let D' : Matrix n n ℂ := Matrix.diagonal fun j ↦
    Complex.I * (Circle.exp (θ j t) : ℂ) * (θ' j : ℂ)
  have hD_d : HasDerivAt (fun s ↦ (D s : Matrix n n ℂ)) D' t := by
    refine hasDerivAt_complex_matrix_of_entries fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [D, D', diagonal_apply_eq]
      have hcexp : HasDerivAt (fun s ↦ (Circle.exp (θ i s) : ℂ))
          (Complex.exp ((θ i t : ℂ) * Complex.I) * ((θ' i : ℂ) * Complex.I)) t := by
        simpa [Circle.coe_exp, θ'] using
          HasDerivAt.cexp (((hθ i).hasDerivAt.ofReal_comp).mul_const Complex.I)
      exact hcexp.congr_deriv (by simp [Circle.coe_exp]; ring)
    · simp only [D, D', diagonal_apply_ne _ hij]; exact hasDerivAt_const t 0
  have hKD_d : HasDerivAt KD (rCLM D') t :=
    (rCLM.hasFDerivAt.comp_hasDerivAt t hD_d).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦
        (coe_unitaryInclusion (D s)).trans (hr_apply (D s : Matrix n n ℂ)).symm)
  have hKVD_d : HasDerivAt (fun s ↦ KV s * KD s)
      (rCLM (deriv (fun s ↦ (V s : Matrix n n ℂ)) t) * KD t + KV t * rCLM D') t :=
    (hKV_d.mul hKD_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg_eq : (fun s ↦ (unitaryInclusion (g s)).1) = fun s ↦ (KV s * KD s) * KVi s := by
    funext s; simp [g, KV, KD, KVi, unitaryInclusion.map_mul, Submonoid.coe_mul]
  have hgt_eq : (unitaryInclusion (g t)).1 = (KV t * KD t) * KVi t := congrFun hg_eq t
  have hKVD_orth : (KV t * KD t)ᵀ * (KV t * KD t) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (KV t)ᵀ, hKV_orth t, one_mul,
      hKD_orth t]
  have hKVD_sp : KV t * KD t ∈ Matrix.symplecticGroup n ℝ := by
    have hm := (unitaryInclusion (V t * D t)).2
    rwa [unitaryInclusion.map_mul, Submonoid.coe_mul] at hm
  have hstep1 := (trace_symplecticJ_mul_deriv_mul_of_orthogonal hKVD_d hKVi_d hKVD_sp hKVD_orth
    (SymplecticGroup.symplectic_det (unitaryInclusion (V t)⁻¹).2)).2
  have hstep2 := (trace_symplecticJ_mul_deriv_mul_of_orthogonal hKV_d hKD_d
    (unitaryInclusion (V t)).2 (hKV_orth t)
    (SymplecticGroup.symplectic_det (unitaryInclusion (D t)).2)).2
  rw [hg_eq, hgt_eq, hstep1, ← hKVD_d.deriv, hstep2]
  set X := rCLM (deriv (fun s ↦ (V s : Matrix n n ℂ)) t)
  have hcancel : (symplecticJ n ℝ * X * (KV t)⁻¹).trace +
      (symplecticJ n ℝ * (-(KV t)⁻¹ * X * (KV t)⁻¹) * (KVi t)⁻¹).trace = 0 := by
    have hKV_unit : IsUnit (KV t).det := SymplecticGroup.symplectic_det (unitaryInclusion (V t)).2
    have hKVi_inv : (KVi t)⁻¹ = KV t := by rw [hKV_inv t, nonsing_inv_nonsing_inv _ hKV_unit]
    have hJcomm : symplecticJ n ℝ * (KV t)⁻¹ = (KV t)⁻¹ * symplecticJ n ℝ := by
      have h := (trace_symplecticJ_mul_deriv_mul_of_orthogonal hKV_d hKD_d
        (unitaryInclusion (V t)).2 (hKV_orth t)
        (SymplecticGroup.symplectic_det (unitaryInclusion (D t)).2)).1
      calc symplecticJ n ℝ * (KV t)⁻¹
          = ((KV t)⁻¹ * symplecticJ n ℝ * KV t) * (KV t)⁻¹ := by rw [h]
        _ = (KV t)⁻¹ * symplecticJ n ℝ * (KV t * (KV t)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (KV t)⁻¹ * symplecticJ n ℝ := by rw [mul_nonsing_inv _ hKV_unit, mul_one]
    rw [hKVi_inv]
    have htr : (symplecticJ n ℝ * (-(KV t)⁻¹ * X * (KV t)⁻¹) * KV t).trace =
        -(symplecticJ n ℝ * X * (KV t)⁻¹).trace := by
      calc (symplecticJ n ℝ * (-(KV t)⁻¹ * X * (KV t)⁻¹) * KV t).trace
          = -((symplecticJ n ℝ * (KV t)⁻¹) * X * ((KV t)⁻¹ * KV t)).trace := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, trace_neg]
        _ = -(((KV t)⁻¹ * (symplecticJ n ℝ * X)) * 1).trace := by
            rw [hJcomm, nonsing_inv_mul _ hKV_unit]; simp only [Matrix.mul_assoc]
        _ = -(symplecticJ n ℝ * X * (KV t)⁻¹).trace := by rw [mul_one, trace_mul_comm]
    rw [htr, add_neg_cancel]
  have hKD_inv : (KD t)⁻¹ = (KD t)ᵀ := Matrix.inv_eq_left_inv (hKD_orth t)
  have hdiag_tr : (symplecticJ n ℝ * rCLM D' * (KD t)⁻¹).trace = 2 * ∑ j : n, θ' j := by
    rw [hr_apply, hKD_inv]; dsimp only [KD]
    rw [coe_unitaryInclusion, ← Matrix.realify_conjTranspose, Matrix.mul_assoc,
      ← Matrix.realify_mul]
    have hDmul : D' * (D t : Matrix n n ℂ)ᴴ =
        Matrix.diagonal (fun j ↦ Complex.I * (θ' j : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hnorm : (Circle.exp (θ i t) : ℂ) * star (Circle.exp (θ i t) : ℂ) = 1 := by
          simpa [Complex.mul_conj] using Circle.normSq_coe (Circle.exp (θ i t))
        simp only [D', D, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq,
          Pi.star_apply]
        calc Complex.I * (Circle.exp (θ i t) : ℂ) * (θ' i : ℂ) * star (Circle.exp (θ i t) : ℂ)
            = Complex.I * (θ' i : ℂ) *
                ((Circle.exp (θ i t) : ℂ) * star (Circle.exp (θ i t) : ℂ)) := by ring
          _ = Complex.I * (θ' i : ℂ) := by rw [hnorm, mul_one]
      · simp [D', D, diagonal_conjTranspose, hij]
    rw [hDmul, symplecticJ_eq_neg_J, Matrix.trace, Fintype.sum_sum_type]
    simp only [diag_apply]
    have hsum1 : ∑ i : n, ((-Matrix.J n ℝ) *
        (Matrix.diagonal fun j ↦ Complex.I * (θ' j : ℂ)).realify) (.inl i) (.inl i) =
        ∑ i : n, θ' i := Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, diagonal_apply]
    have hsum2 : ∑ i : n, ((-Matrix.J n ℝ) *
        (Matrix.diagonal fun j ↦ Complex.I * (θ' j : ℂ)).realify) (.inr i) (.inr i) =
        ∑ i : n, θ' i := Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, diagonal_apply]
    rw [hsum1, hsum2, two_mul]
  linarith [hcancel, hdiag_tr]

/-- Theorem 9.3 (`\label{thm3}`, unconditional Duhamel form): for a differentiable path `f` in
`Sp(2n, ℝ)` with polar retraction `U(s) = glPolarRetract ⟨f s, _⟩` and logarithm
`A(s) = glPolarLog ⟨f s, _⟩`,
`Trace(J f'(t) f(t)⁻¹) = Trace(J K(U)'(t) K(U(t))⁻¹) + Trace(J A'(t) ∫_0^1 e^{-2u A(t)} du)`. -/
theorem trace_symplecticJ_deriv_eq_glPolar_add_integral
    {f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hsp : ∀ s, f s ∈ Matrix.symplecticGroup n ℝ) :
    let U : ℝ → Matrix.unitaryGroup n ℂ := fun s ↦ glPolarRetract ⟨f s, hsp s⟩
    let A : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun s ↦ glPolarLog ⟨f s, hsp s⟩
    (symplecticJ n ℝ * deriv f t * (f t)⁻¹).trace =
      (symplecticJ n ℝ * deriv (fun s ↦ (unitaryInclusion (U s)).1) t *
          ((unitaryInclusion (U t)).1)⁻¹).trace +
        (symplecticJ n ℝ * deriv A t *
          (∫ u in (0 : ℝ)..1, NormedSpace.exp ((-(2 * u)) • A t))).trace := by
  intro U A
  have hAdiff : DifferentiableAt ℝ A t := by
    have hlog_eq : A = (fun N ↦ cfc Real.log (glPolarPos N)) ∘ f :=
      funext fun s ↦ glPolarLog_def ⟨f s, hsp s⟩
    rw [hlog_eq]
    exact (((contDiffOn_glPolarLog (n := n) (k := 1)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_isUnit_detTrace.mem_nhds (SymplecticGroup.symplectic_det (hsp t)))).comp t hf
  have hPdiff : DifferentiableAt ℝ (fun s ↦ (unitaryInclusion (U s)).1) t :=
    (((contDiffOn_glPolarOrth (m := n ⊕ n) (k := 1)).differentiableOn one_ne_zero
      |>.differentiableAt (isOpen_isUnit_detTrace.mem_nhds
        (SymplecticGroup.symplectic_det (hsp t)))).comp t hf).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ unitaryInclusion_glPolarRetract ⟨f s, hsp s⟩)
  have hexp_d : HasDerivAt (fun s ↦ NormedSpace.exp (A s))
      (TauCeti.expFDeriv ℝ (A t) (deriv A t)) t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (A t)).comp_hasDerivAt t hAdiff.hasDerivAt
  have hf_eq : f = fun s ↦ (unitaryInclusion (U s)).1 * NormedSpace.exp (A s) :=
    funext fun s ↦ (mul_exp_glPolarLog ⟨f s, hsp s⟩).symm
  have hft_eq : f t = (unitaryInclusion (U t)).1 * NormedSpace.exp (A t) := congrFun hf_eq t
  have hPorth : ((unitaryInclusion (U t)).1)ᵀ * (unitaryInclusion (U t)).1 = 1 :=
    (mem_orthogonalGroup_iff' (n ⊕ n) ℝ).1
      ((mem_range_unitaryInclusion_iff (M := unitaryInclusion (U t))).1 ⟨U t, rfl⟩)
  have hQsp : NormedSpace.exp (A t) ∈ Matrix.symplecticGroup n ℝ := by
    rw [exp_glPolarLog]; exact glPolarPos_mem_symplecticGroup ⟨f t, hsp t⟩
  have hsplit := (trace_symplecticJ_mul_deriv_mul_of_orthogonal hPdiff.hasDerivAt hexp_d
    (unitaryInclusion (U t)).2 hPorth (SymplecticGroup.symplectic_det hQsp)).2
  rw [← hf_eq, ← hft_eq] at hsplit
  rw [hsplit]; congr 1
  have hexp_inv : (NormedSpace.exp (A t))⁻¹ = NormedSpace.exp (-A t) :=
    Matrix.inv_eq_right_inv
      (by rw [← Matrix.exp_add_of_commute (A t) (-A t) (Commute.neg_right rfl),
        add_neg_cancel, exp_zero])
  let +nondep : NormedAlgebra ℚ (Matrix (n ⊕ n) (n ⊕ n) ℝ) := .restrictScalars ℚ ℝ _
  rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ), hexp_inv]
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ NormedSpace.exp ((1 - u) • A t) * deriv A t * NormedSpace.exp (u • A t))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ NormedSpace.exp ((-(2 * u)) • A t))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  let Lmul := mkCLMTrace (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := ℝ)
    { toFun := fun X ↦ (symplecticJ n ℝ * X * NormedSpace.exp (-A t)).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, trace_add]
      map_smul' := fun r X ↦ by rw [Matrix.mul_smul, smul_mul_assoc, trace_smul]; rfl }
  let Rmul := mkCLMTrace (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := ℝ)
    { toFun := fun X ↦ (symplecticJ n ℝ * deriv A t * X).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, trace_add]
      map_smul' := fun r X ↦ by rw [Matrix.mul_smul, trace_smul]; rfl }
  change Lmul (∫ u in (0 : ℝ)..1,
    NormedSpace.exp ((1 - u) • A t) * deriv A t * NormedSpace.exp (u • A t)) =
    Rmul (∫ u in (0 : ℝ)..1, NormedSpace.exp ((-(2 * u)) • A t))
  rw [(Lmul.intervalIntegral_comp_comm hint1).symm, (Rmul.intervalIntegral_comp_comm hint2).symm]
  have hanti : symplecticJ n ℝ * A t = -(A t * symplecticJ n ℝ) :=
    symplecticJ_mul_glPolarLog ⟨f t, hsp t⟩
  have hJexp (v : ℝ) :
      symplecticJ n ℝ * NormedSpace.exp (v • A t) =
        NormedSpace.exp ((-v) • A t) * symplecticJ n ℝ := by
    have hconj : Matrix.J n ℝ * (v • A t) * (Matrix.J n ℝ)⁻¹ = (-v) • A t := by
      have hJA : Matrix.J n ℝ * A t = -A t * Matrix.J n ℝ := by
        have h := hanti; rw [symplecticJ_eq_neg_J, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h
        simpa [Matrix.neg_mul] using congrArg Neg.neg h
      rw [Matrix.J_inv, Matrix.mul_smul, hJA, smul_mul_assoc, Matrix.mul_neg, Matrix.mul_assoc,
        Matrix.J_squared, Matrix.mul_neg, mul_one, neg_neg, neg_smul, smul_neg]
    have hmulJ : Matrix.J n ℝ * NormedSpace.exp (v • A t) =
        NormedSpace.exp ((-v) • A t) * Matrix.J n ℝ := by
      rw [← hconj, Matrix.exp_conj _ _ (Matrix.isUnit_J n ℝ), Matrix.mul_assoc,
        nonsing_inv_mul _ (Matrix.isUnit_det_J n ℝ), mul_one]
    rw [symplecticJ_eq_neg_J, Matrix.neg_mul, hmulJ, Matrix.mul_neg]
  have hrefl : (∫ u in (0 : ℝ)..1,
      Lmul (NormedSpace.exp ((1 - u) • A t) * deriv A t *
        NormedSpace.exp ((1 - (1 - u)) • A t))) =
      ∫ v in (0 : ℝ)..1,
        Lmul (NormedSpace.exp (v • A t) * deriv A t * NormedSpace.exp ((1 - v) • A t)) := by
    simpa only [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := 1)
      (fun v ↦ Lmul (NormedSpace.exp (v • A t) * deriv A t * NormedSpace.exp ((1 - v) • A t))) 1
  have hcongr1 : (∫ u in (0 : ℝ)..1,
      Lmul (NormedSpace.exp ((1 - u) • A t) * deriv A t * NormedSpace.exp (u • A t))) =
      ∫ u in (0 : ℝ)..1,
        Lmul (NormedSpace.exp ((1 - u) • A t) * deriv A t *
          NormedSpace.exp ((1 - (1 - u)) • A t)) :=
    intervalIntegral.integral_congr fun u _ ↦ by simp
  rw [hcongr1, hrefl]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  dsimp [Lmul, Rmul]
  have hexp_comb1 : NormedSpace.exp ((1 - v) • A t) * NormedSpace.exp (-A t) =
      NormedSpace.exp ((-v) • A t) := by
    rw [← Matrix.exp_add_of_commute _ _
      ((Commute.refl (A t)).smul_left (1 - v) |>.neg_right)]
    congr 1; ext i j; simp [sub_smul, one_smul]; ring
  have hexp_comb2 : NormedSpace.exp ((-v) • A t) * NormedSpace.exp ((-v) • A t) =
      NormedSpace.exp ((-(2 * v)) • A t) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    congr 1; ext i j; simp [two_mul, neg_smul]; ring
  calc (symplecticJ n ℝ *
          (NormedSpace.exp (v • A t) * deriv A t * NormedSpace.exp ((1 - v) • A t)) *
          NormedSpace.exp (-A t)).trace
      = (symplecticJ n ℝ * (NormedSpace.exp (v • A t) *
          (deriv A t * (NormedSpace.exp ((1 - v) • A t) * NormedSpace.exp (-A t))))).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((symplecticJ n ℝ * NormedSpace.exp (v • A t)) *
          (deriv A t * NormedSpace.exp ((-v) • A t))).trace := by
        rw [hexp_comb1, Matrix.mul_assoc]
    _ = (NormedSpace.exp ((-v) • A t) *
          (symplecticJ n ℝ * deriv A t * NormedSpace.exp ((-v) • A t))).trace := by
        rw [hJexp v]; simp only [Matrix.mul_assoc]
    _ = (symplecticJ n ℝ * deriv A t * NormedSpace.exp ((-(2 * v)) • A t)).trace := by
        rw [trace_mul_comm, Matrix.mul_assoc, hexp_comb2]

/-- Theorem 9.3 (`\label{thm3}`, literal `A(t)⁻¹` formula when `IsUnit (A t)`): when `glPolarLog`
is invertible at `t`, the Duhamel factor evaluates to `A(t)⁻¹ * (1/2) • (1 - exp (-2 • A(t)))`. -/
theorem trace_symplecticJ_deriv_eq_glPolar_of_isUnit
    {f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hsp : ∀ s, f s ∈ Matrix.symplecticGroup n ℝ)
    (hAunit : IsUnit (glPolarLog ⟨f t, hsp t⟩)) :
    let U : ℝ → Matrix.unitaryGroup n ℂ := fun s ↦ glPolarRetract ⟨f s, hsp s⟩
    let A : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun s ↦ glPolarLog ⟨f s, hsp s⟩
    (∫ u in (0 : ℝ)..1, NormedSpace.exp ((-(2 * u)) • A t)) =
        (A t)⁻¹ * ((1 / 2 : ℝ) • (1 - NormedSpace.exp ((-2 : ℝ) • A t))) ∧
      (symplecticJ n ℝ * deriv f t * (f t)⁻¹).trace =
        (symplecticJ n ℝ * deriv (fun s ↦ (unitaryInclusion (U s)).1) t *
            ((unitaryInclusion (U t)).1)⁻¹).trace +
          (symplecticJ n ℝ * deriv A t *
            ((A t)⁻¹ * ((1 / 2 : ℝ) • (1 - NormedSpace.exp ((-2 : ℝ) • A t))))).trace := by
  intro U A
  let +nondep : NormedAlgebra ℚ (Matrix (n ⊕ n) (n ⊕ n) ℝ) := .restrictScalars ℚ ℝ _
  have hAdet : IsUnit (A t).det := (isUnit_iff_isUnit_det _).1 hAunit
  let F : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun u ↦
    -((1 / 2 : ℝ) • ((A t)⁻¹ * NormedSpace.exp ((-(2 * u)) • A t)))
  have hF_deriv (u : ℝ) : HasDerivAt F (NormedSpace.exp ((-(2 * u)) • A t)) u := by
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • ((-2 : ℝ) • A t)))
        (((-2 : ℝ) • A t) * NormedSpace.exp (u • ((-2 : ℝ) • A t))) u :=
      hasDerivAt_exp_smul_const' ((-2 : ℝ) • A t) u
    have hexp' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-(2 * s)) • A t))
        (((-2 : ℝ) • A t) * NormedSpace.exp ((-(2 * u)) • A t)) u :=
      (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        congr 1; rw [smul_smul]; ring_nf)).congr_deriv
        (by congr 2; rw [smul_smul]; ring_nf)
    refine ((hexp'.const_mul (A t)⁻¹).const_smul (1 / 2 : ℝ)).neg.congr_deriv ?_
    calc -((1 / 2 : ℝ) • ((A t)⁻¹ * ((-2 : ℝ) • A t * NormedSpace.exp ((-(2 * u)) • A t))))
        = ((A t)⁻¹ * A t) * NormedSpace.exp ((-(2 * u)) • A t) := by
          simp [smul_smul, ← Matrix.mul_assoc]
      _ = NormedSpace.exp ((-(2 * u)) • A t) := by rw [nonsing_inv_mul _ hAdet, one_mul]
  have hint : (∫ u in (0 : ℝ)..1, NormedSpace.exp ((-(2 * u)) • A t)) =
      (A t)⁻¹ * ((1 / 2 : ℝ) • (1 - NormedSpace.exp ((-2 : ℝ) • A t))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF_deriv u)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [F, mul_zero, neg_zero, zero_smul, exp_zero, mul_one, Matrix.mul_smul,
      Matrix.mul_sub, sub_neg_eq_add]
    ext i j; simp; ring
  exact ⟨hint, by rw [trace_symplecticJ_deriv_eq_glPolar_add_integral hf hsp, hint]⟩

/-- Smooth symplectic path in `Sp(4, ℝ)` whose polar logarithm `A(0)` is singular (`¬ IsUnit (A 0)`)
while the polar trace contribution in Theorem 9.3 is strictly nonzero. -/
theorem glPolarLog_not_isUnit_counterexample :
    ∃ (f : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (hsp : ∀ s, f s ∈ Matrix.symplecticGroup (Fin 2) ℝ),
      ContDiff ℝ ∞ f ∧ ¬ IsUnit (glPolarLog ⟨f 0, hsp 0⟩) ∧
      (let A := fun s ↦ glPolarLog ⟨f s, hsp s⟩
       (symplecticJ (Fin 2) ℝ * deriv A 0 *
          (∫ u in (0 : ℝ)..1, NormedSpace.exp ((-(2 * u)) • A 0))).trace ≠ 0) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    .restrictScalars ℚ ℝ _
  let a₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 0
  let e₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 0
  let B' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) e₀ e₀ (0 : Matrix (Fin 2) (Fin 2) ℝ)
  let B (s : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks a₁ (s • e₀) (s • e₀) (-a₁)
  have hB_lin (s : ℝ) : B 0 + s • B' = B s := by
    refine Matrix.ext fun p q ↦ ?_
    rcases p with i | i <;> rcases q with j | j <;> simp [B, B']
  have hB (s : ℝ) := exp_fromBlocks_symm_mem_symplecticGroup (n := Fin 2) (a₁ := a₁) (a₂ := s • e₀)
    (isSymm_diagonal _) ((isSymm_diagonal _).smul s)
  let f (s : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := NormedSpace.exp (B s)
  have hf_smooth : ContDiff ℝ ∞ f := by
    have hB_eq : B = fun s : ℝ ↦ B 0 + s • B' := funext fun s ↦ (hB_lin s).symm
    rw [show f = fun s ↦ NormedSpace.exp (B s) from rfl, hB_eq]
    exact (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ∞)).comp
      ((contDiff_const (c := B 0)).add (contDiff_id.smul (contDiff_const (c := B'))))
  have hf_sp (s : ℝ) : f s ∈ Matrix.symplecticGroup (Fin 2) ℝ := (hB s).2.2
  have hA_eq (s : ℝ) : glPolarLog ⟨f s, hf_sp s⟩ = B s := by
    have hBherm : (B s).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact (hB s).1.eq
    have hQ : glPolarPos (f s) = f s := by
      have hsq : f s * f s = (f s)ᵀ * f s := by dsimp [f]; rw [(hB s).1.exp.eq]
      rw [glPolarPos_def]
      exact CFC.sqrt_unique hsq (nonneg_iff_posSemidef.2 hBherm.posDef_exp.posSemidef)
    rw [glPolarLog_def, hQ, hBherm.cfc_log_exp]
  refine ⟨f, hf_sp, hf_smooth, ?_, ?_⟩
  · rw [hA_eq 0]; intro ⟨v, hv⟩
    have hcol : ∀ i, B 0 i (.inl 1) = 0 := by rintro (i | i) <;> fin_cases i <;> simp [B, a₁, e₀]
    have h1 : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (.inl 1) (.inl 1) = 0 := by
      rw [← v.inv_mul]; simp [Matrix.mul_apply, hv, hcol]
    norm_num at h1
  · dsimp only; rw [show (fun s ↦ glPolarLog ⟨f s, hf_sp s⟩) = B from funext hA_eq, hA_eq 0]
    have hBd : HasDerivAt B B' 0 := by
      simpa only [one_smul] using
        ((((hasDerivAt_id (0 : ℝ)).smul_const B').const_add (B 0)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ (hB_lin s).symm)
    rw [hBd.deriv]
    let d₀ : Fin 2 ⊕ Fin 2 → ℝ :=
      Sum.elim (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 0 then -1 else 0)
    have hB0 : B 0 = Matrix.diagonal d₀ := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [B, a₁, e₀, d₀]
    let TrL := mkCLMTrace (E := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (F := ℝ)
      { toFun := fun X ↦ (symplecticJ (Fin 2) ℝ * B' * X).trace,
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, trace_add],
        map_smul' := fun r X ↦ by rw [Matrix.mul_smul, trace_smul]; rfl }
    have hint : IntervalIntegrable (fun u : ℝ ↦ NormedSpace.exp ((-(2 * u)) • B 0))
        MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
    change TrL (∫ u in (0 : ℝ)..1, NormedSpace.exp ((-(2 * u)) • B 0)) ≠ 0
    rw [← TrL.intervalIntegral_comp_comm hint,
      intervalIntegral.integral_congr (g := fun u ↦ Real.exp (-(2 * u)) - Real.exp (2 * u))
        fun u _ ↦ ?_]
    · have hd (u : ℝ) : HasDerivAt (fun x ↦ -(Real.exp (-(2 * x)) + Real.exp (2 * x)) / 2)
          (Real.exp (-(2 * u)) - Real.exp (2 * u)) u :=
        ((((((hasDerivAt_id u).const_mul 2).neg).exp).add
          (((hasDerivAt_id u).const_mul 2).exp)).neg.div_const 2).congr_deriv (by
            simp [mul_comm]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]; simp
      linarith [Real.add_one_le_exp (2 : ℝ), Real.exp_pos (-2)]
    · dsimp [TrL, mkCLMTrace]; rw [hB0, ← diagonal_smul, Matrix.exp_diagonal]
      simp [symplecticJ_eq_neg_J, Matrix.J, B', e₀, d₀, Matrix.trace, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.mul_apply, Pi.exp_def, Matrix.one_apply, Real.exp_eq_exp_ℝ]
      ring

/-- Theorem 9.4: CLM Iwasawa retraction trace identity
`Trace(J f'(t) f(t)⁻¹) = Trace(J K(G[f])'(t) K(G[f(t)])⁻¹) - Trace(D[f(t)] α[f]'(t))`. -/
theorem trace_symplecticJ_deriv_eq_unitaryRetract_sub_trace
    {f : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hsp : ∀ s, f s ∈ Matrix.symplecticGroup n ℝ) :
    (symplecticJ n ℝ * deriv f t * (f t)⁻¹).trace =
      (symplecticJ n ℝ * deriv (fun s ↦ (unitaryInclusion (unitaryRetract ⟨f s, hsp s⟩)).1) t *
          ((unitaryInclusion (unitaryRetract ⟨f t, hsp t⟩)).1)⁻¹).trace -
        (gramBlock (f t) * deriv (fun s ↦ symmShearBlock (f s)) t).trace := by
  let KG : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    fun s ↦ (unitaryInclusion (unitaryRetract ⟨f s, hsp s⟩)).1
  let Rp : ℝ → Matrix n n ℝ := fun s ↦ gramBlock (f s) ^ (1 / 2 : ℝ)
  let Rm : ℝ → Matrix n n ℝ := fun s ↦ gramBlock (f s) ^ (-(1 / 2 : ℝ))
  let α : ℝ → Matrix n n ℝ := fun s ↦ symmShearBlock (f s)
  let L : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    fun s ↦ Matrix.fromBlocks (Rp s) (Rp s * α s) 0 (Rm s)
  have hf_eq : f = fun s ↦ KG s * L s := by
    funext s
    have hiw := congrArg Subtype.val (iwasawa_decomposition ⟨f s, hsp s⟩)
    simp only [Submonoid.coe_mul, coe_iwasawaDiag, coe_iwasawaUnipotent] at hiw
    rw [hiw, Matrix.mul_assoc]; congr 1
    simp [L, Rp, Rm, α, fromBlocks_multiply]
  have hft_eq : f t = KG t * L t := congrFun hf_eq t
  let rCLM := mkCLMTrace (E := Matrix n n ℂ) (F := Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (Matrix.realifyLinearMap n n ℂ)
  have hKG_diff : DifferentiableAt ℝ KG t := by
    have hu_diff : DifferentiableAt ℝ (fun s ↦ unitaryRetractMatrix (f s)) t :=
      ((contDiffOn_unitaryRetractMatrix (n := n) (k := 1)).differentiableOn
        one_ne_zero |>.differentiableAt
        (isOpen_posDef_gramBlock.mem_nhds (posDef_gramBlock (hsp t)))).comp t hf
    refine (rCLM.differentiableAt.comp t hu_diff).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hr : rCLM (unitaryRetractMatrix (f s)) = (unitaryRetractMatrix (f s)).realify :=
      Matrix.realifyLinearMap_apply _
    exact (coe_unitaryInclusion (unitaryRetract ⟨f s, hsp s⟩)).trans
      ((congrArg Matrix.realify (coe_unitaryRetract ⟨f s, hsp s⟩)).trans hr.symm)
  have hrpow_diff (r : ℝ) : DifferentiableAt ℝ (fun s ↦ gramBlock (f s) ^ r) t :=
    (((Matrix.contDiffOn_rpow (n := n) (𝕜 := ℝ) r (k := 1)).comp contDiff_gramBlock.contDiffOn
      fun _ hM ↦ hM).differentiableOn one_ne_zero |>.differentiableAt
      (isOpen_posDef_gramBlock.mem_nhds (posDef_gramBlock (hsp t)))).comp t hf
  have hRp_d : DifferentiableAt ℝ Rp t := hrpow_diff (1 / 2 : ℝ)
  have hRm_d : DifferentiableAt ℝ Rm t := hrpow_diff (-(1 / 2 : ℝ))
  have entry_hd {g : ℝ → Matrix n n ℝ} {g' : Matrix n n ℝ}
      (hg : HasDerivAt g g' t) (i j : n) : HasDerivAt (fun s ↦ g s i j) (g' i j) t :=
    ((mkCLMTrace (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt t
      hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hRpRm (s : ℝ) : Rp s * Rm s = 1 := by
    have hH := isStrictlyPositive_iff_posDef.2 (posDef_gramBlock (hsp s))
    rw [← (CFC.rpow_add (x := (1 / 2 : ℝ)) (y := -(1 / 2 : ℝ)) hH.isUnit)]
    norm_num [CFC.rpow_zero _ hH.nonneg]
  have hRmRp (s : ℝ) : Rm s * Rp s = 1 := by
    have hH := isStrictlyPositive_iff_posDef.2 (posDef_gramBlock (hsp s))
    rw [← (CFC.rpow_add (x := -(1 / 2 : ℝ)) (y := (1 / 2 : ℝ)) hH.isUnit)]
    norm_num [CFC.rpow_zero _ hH.nonneg]
  have hRpRp : Rp t * Rp t = gramBlock (f t) := by
    have hH := isStrictlyPositive_iff_posDef.2 (posDef_gramBlock (hsp t))
    rw [← (CFC.rpow_add (x := (1 / 2 : ℝ)) (y := (1 / 2 : ℝ)) hH.isUnit)]
    norm_num [CFC.rpow_one _ hH.nonneg]
  have hα_d : DifferentiableAt ℝ α t := by
    have hDinv_d : DifferentiableAt ℝ
        (fun s ↦ Matrix.fromBlocks (Rm s) (0 : Matrix n n ℝ) 0 (Rp s)) t :=
      (hasDerivAt_real_matrix_of_entries (f' := Matrix.fromBlocks (deriv Rm t) 0 0 (deriv Rp t))
        (by rintro (i | i) (j | j)
            · exact entry_hd hRm_d.hasDerivAt i j
            · exact hasDerivAt_const t 0
            · exact hasDerivAt_const t 0
            · exact entry_hd hRp_d.hasDerivAt i j)).differentiableAt
    let ht_clm := mkCLMTrace (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix (n ⊕ n) (n ⊕ n) ℝ)
      { toFun := Matrix.transpose, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hKGT_d : DifferentiableAt ℝ (fun s ↦ (KG s)ᵀ) t :=
      (ht_clm.differentiableAt.comp t hKG_diff).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hU_d : DifferentiableAt ℝ
        (fun s ↦ Matrix.fromBlocks (Rm s) (0 : Matrix n n ℝ) 0 (Rp s) * ((KG s)ᵀ * f s)) t :=
      (hDinv_d.mul (hKGT_d.mul hf)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    let proj12 := mkCLMTrace (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
      { toFun := toBlocks₁₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine (proj12.differentiableAt.comp t hU_d).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hKG_o : (KG s)ᵀ * KG s = 1 := (mem_orthogonalGroup_iff' (n ⊕ n) ℝ).1
      ((mem_range_unitaryInclusion_iff
        (M := unitaryInclusion (unitaryRetract ⟨f s, hsp s⟩))).1 ⟨_, rfl⟩)
    change α s = (Matrix.fromBlocks (Rm s) (0 : Matrix n n ℝ) 0 (Rp s) * ((KG s)ᵀ * f s)).toBlocks₁₂
    rw [congrFun hf_eq s, ← Matrix.mul_assoc (KG s)ᵀ, hKG_o, one_mul]
    simp [L, fromBlocks_multiply, ← Matrix.mul_assoc, hRmRp s]
  let L' : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    Matrix.fromBlocks (deriv Rp t) (deriv Rp t * α t + Rp t * deriv α t) 0 (deriv Rm t)
  have hL_d : HasDerivAt L L' t := by
    have hRpα : HasDerivAt (fun s ↦ Rp s * α s) (deriv Rp t * α t + Rp t * deriv α t) t :=
      (hRp_d.hasDerivAt.mul hα_d.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hasDerivAt_real_matrix_of_entries ?_
    rintro (i | i) (j | j)
    · exact entry_hd hRp_d.hasDerivAt i j
    · exact entry_hd hRpα i j
    · exact hasDerivAt_const t 0
    · exact entry_hd hRm_d.hasDerivAt i j
  have hLinv : (L t)⁻¹ = Matrix.fromBlocks (Rm t) (-α t * Rp t) 0 (Rp t) := by
    refine Matrix.inv_eq_right_inv ?_
    simp only [L, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h12 : Rp t * (-α t * Rp t) + Rp t * α t * Rp t = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_add_cancel]
    rw [hRpRm t, hRmRp t, h12, fromBlocks_one]
  have hLsp : L t ∈ Matrix.symplecticGroup n ℝ := by
    simpa [Submonoid.coe_mul, coe_iwasawaDiag, coe_iwasawaUnipotent, L, Rp, Rm, α,
      fromBlocks_multiply] using (iwasawaDiag ⟨f t, hsp t⟩ * iwasawaUnipotent ⟨f t, hsp t⟩).2
  have hKG_orth : (KG t)ᵀ * KG t = 1 := (mem_orthogonalGroup_iff' (n ⊕ n) ℝ).1
    ((mem_range_unitaryInclusion_iff
      (M := unitaryInclusion (unitaryRetract ⟨f t, hsp t⟩))).1 ⟨_, rfl⟩)
  have hsplit := (trace_symplecticJ_mul_deriv_mul_of_orthogonal hKG_diff.hasDerivAt hL_d
    (unitaryInclusion (unitaryRetract ⟨f t, hsp t⟩)).2 hKG_orth
    (SymplecticGroup.symplectic_det hLsp)).2
  rw [← hf_eq, ← hft_eq] at hsplit
  rw [hsplit, sub_eq_add_neg]; congr 1; rw [hLinv, symplecticJ_eq_neg_J]
  have hmulL : L' * Matrix.fromBlocks (Rm t) (-α t * Rp t) 0 (Rp t) =
      Matrix.fromBlocks (deriv Rp t * Rm t) (Rp t * deriv α t * Rp t) 0 (deriv Rm t * Rp t) := by
    simp only [L', fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1; rw [Matrix.add_mul]
    have hc : deriv Rp t * (-α t * Rp t) + deriv Rp t * α t * Rp t = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_add_cancel]
    rw [← add_assoc, hc, zero_add]
  rw [Matrix.mul_assoc (-Matrix.J n ℝ) L', hmulL]
  have hJfb : (-Matrix.J n ℝ) *
      Matrix.fromBlocks (deriv Rp t * Rm t) (Rp t * deriv α t * Rp t) 0 (deriv Rm t * Rp t) =
      Matrix.fromBlocks 0 (deriv Rm t * Rp t) (-(deriv Rp t * Rm t))
        (-(Rp t * deriv α t * Rp t)) := by simp [Matrix.J, fromBlocks_neg, fromBlocks_multiply]
  rw [hJfb, show (Matrix.fromBlocks (0 : Matrix n n ℝ) (deriv Rm t * Rp t) (-(deriv Rp t * Rm t))
      (-(Rp t * deriv α t * Rp t))).trace = -(Rp t * deriv α t * Rp t).trace by
    simp [Matrix.trace, Fintype.sum_sum_type],
    neg_inj, trace_mul_comm (Rp t * deriv α t) (Rp t), ← Matrix.mul_assoc, hRpRp]

end TraceFormulas

end Papers.arxiv_2609_03061
