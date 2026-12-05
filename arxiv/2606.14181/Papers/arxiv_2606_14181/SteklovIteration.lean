module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikel Landajuela, "Robin-Neumann Coupling
   of PINN and FEM Solvers: A Steklov-Poincaré View, with Application to Fluid-Structure
   Interaction with Contact", arXiv:2606.14181 (v1), https://arxiv.org/abs/2606.14181v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.Coercive
public import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Steklov–Poincaré Interface Coupling and DN/RN Spectral Convergence Theory

This module formalizes under standard Lean axioms the Hilbert-space Steklov–Poincaré interface
formulation, the Dirichlet–Neumann (DN) and Robin–Neumann (RN) partitioned iteration operators,
discrete interface mass-matrix unit conversion, and the mode-wise spectral convergence and
minimax impedance analysis for coupled finite-element (FEM) and physics-informed neural network
(PINN) subdomain solvers from `arXiv:2606.14181v1`.

## Main declarations

* `femFlux`, `pinnFlux`, `IsInterfaceSolution`, `IsCoerciveOp`, `coerciveEquiv`,
  `existsUnique_interfaceSolution`: subdomain trace-to-flux maps, condensed interface equation
  `(S_F + S_P) λ⋆ = χ_F + χ_P`, flux-continuity/role-swap equivalences, and unique solvability.
* `robinOp`, `robinEquiv`, `robinInv`, `norm_robinInv_le`, `norm_robinInv_eq`: shifted Robin
  operator `α I + S_F`, its inverse, resolvent bound `1 / (α + σ_F_min)`, and exact norm equality.
* `dnStep`, `dnErrorOp`, `rnStep`, `rnLeftErrorOp`, `rnErrorOp`, `relaxedRnStep`,
  `relaxedRnErrorOp`, `pointwiseFlux`, `unscaled_dn_rate_inversion`: DN, RN, and under-relaxed RN
  iterations, error recurrences, left/right similarity conjugation (preserving real, point, and
  complexified spectra), and mass-matrix unit-conversion rate inversion.
* `HasSharedPosEigenbasis`, `HasSharedPosEigenbasis.norm_dnErrorOp`,
  `HasSharedPosEigenbasis.exists_tendsto_dnErrorOp_pow_atTop`,
  `HasSharedPosEigenbasis.norm_rnErrorOp`, `HasSharedPosEigenbasis.norm_rnErrorOp_lt_one_iff`,
  `HasSharedPosEigenbasis.norm_rnErrorOp_alphaStar_aligned`,
  `HasSharedPosEigenbasis.norm_rnErrorOp_alphaStar_lt_of_ne`: exact DN/RN norms and spectral radii
  on a shared positive orthonormal eigenbasis, DN convergence/divergence criteria, the nonempty
  contractive band `(α_min, ∞)`, and strict minimax optimality of `α⋆` for aligned spectra.
* `exists_mismatched_alphaStar_not_contractive`,
  `HasSharedPosEigenbasis.norm_rnErrorOp_alphaStar_lt_one_iff`,
  `exists_mismatched_alphaStar_contractive_not_optimal`: sharp behavior of `α⋆` for mismatched
  positive spectra (all under `namespace Papers.arxiv_2606_14181`).

## Source correspondence

* Subdomain flux maps and interface equation: `femFlux`, `pinnFlux`, `IsInterfaceSolution`,
  `femFlux_eq_pinnFlux_iff`, `isInterfaceSolution_comm`, `existsUnique_interfaceSolution`.
* DN/RN maps, recurrences, similarity, and discrete units: `dnStep`, `dnErrorOp`, `pinnFlux_dnStep`,
  `dnStep_eq_self_iff`, `dnStep_sub_eq`, `iterate_dnStep_sub_eq`, `rnStep`, `rnLeftErrorOp`,
  `rnErrorOp`, `rnStep_eq_self_iff`, `rnStep_sub_eq`, `robinEquiv_conj_rnLeftErrorOp`,
  `spectrum_rnLeftErrorOp_eq`, `spectrum_complexified_rnLeftErrorOp_eq`,
  `rnLeftErrorOp_eq_rnErrorOp_of_comm`, `relaxedRnStep`, `relaxedRnErrorOp`, `pointwiseFlux`,
  `uniformMassEquiv`, `dnErrorOp_smul_left`, `unscaled_dn_rate_inversion`.
* DN divergence diagnosis and RN minimax theory: `HasSharedPosEigenbasis`, `alphaMin`, `sigmaMin`,
  `sigmaMax`, `alphaStar`, `spectralCondRatio`, `HasSharedPosEigenbasis.norm_dnErrorOp`,
  `HasSharedPosEigenbasis.exists_tendsto_dnErrorOp_pow_atTop`,
  `HasSharedPosEigenbasis.norm_rnErrorOp`, `HasSharedPosEigenbasis.norm_rnErrorOp_lt_one_iff`,
  `HasSharedPosEigenbasis.norm_rnErrorOp_alphaStar_aligned`,
  `HasSharedPosEigenbasis.norm_rnErrorOp_alphaStar_le`,
  `HasSharedPosEigenbasis.norm_rnErrorOp_alphaStar_lt_of_ne`.

## Formalization Notes

* Statement note on `arXiv:2606.14181v1`, `main.tex` lines 543–546: the closing
  sentence remarks that for mismatched positive spectra on a shared eigenbasis, `α⋆` remains
  inside the contractive band `(α_min, ∞)` (though not necessarily optimal). Without a mode-gap
  condition, `α⋆` can lie below `α_min`: on `EuclideanSpace ℝ (Fin 2)` with `σ_F = (1, 2)` and
  `σ_P = (2, 16)`, `α⋆ = 4 ≤ 7 = α_min` and `‖T_RN(α⋆)‖ = 2 > 1`
  (`exists_mismatched_alphaStar_not_contractive`). Section 4 proves the sharp condition
  `α_min < α⋆` (`∀ k, σ_P k - σ_F k < 2 α⋆`), clean sufficient regimes (`∀ k, σ_P k ≤ σ_F k` and
  `σ_P^max < 4 σ_F^min`), and a contractive non-optimality witness
  (`exists_mismatched_alphaStar_contractive_not_optimal`).
-/

public section
noncomputable section

open scoped InnerProductSpace TensorProduct

namespace Papers.arxiv_2606_14181

/-! ### 1. Subdomain Flux Maps, Interface Equation, and Coercive Solvability -/

section FluxAndInterface

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
private lemma clm_pow_succ_apply (T : V →L[ℝ] V) (m : ℕ) (v : V) :
    (T ^ (m + 1)) v = T ((T ^ m) v) := by rw [pow_succ', mul_apply_eq_comp]
private lemma clm_pow_apply_smul {T : V →L[ℝ] V} {v : V} {μ : ℝ} (hTv : T v = μ • v) (m : ℕ) :
    (T ^ m) v = (μ ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih => rw [clm_pow_succ_apply, ih, map_smul, hTv, smul_smul, pow_succ]
private lemma norm_pow_apply_le (T : V →L[ℝ] V) (m : ℕ) (v : V) : ‖(T ^ m) v‖ ≤ ‖T‖ ^ m * ‖v‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [clm_pow_succ_apply, pow_succ']
    calc ‖T ((T ^ m) v)‖ ≤ ‖T‖ * ‖(T ^ m) v‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖T‖ ^ m * ‖v‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg T)
      _ = ‖T‖ * ‖T‖ ^ m * ‖v‖ := by ring
private lemma tendsto_pow_apply_zero_of_norm_lt_one {T : V →L[ℝ] V} (hT : ‖T‖ < 1) (e₀ : V) :
    Filter.Tendsto (fun m ↦ ‖(T ^ m) e₀‖) Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ norm_pow_apply_le T m e₀) <| by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hT).mul_const ‖e₀‖

/-- Affine Dirichlet-to-Neumann flux map `λ ↦ S_F λ - χ_F` of the first (FEM) subdomain. -/
def femFlux (S_F : V →L[ℝ] V) (χ_F lam : V) : V := S_F lam - χ_F
theorem femFlux_def (S_F : V →L[ℝ] V) (χ_F lam : V) : femFlux S_F χ_F lam = S_F lam - χ_F := by rfl
@[simp, grind =]
theorem femFlux_apply (S_F : V →L[ℝ] V) (χ_F lam : V) :
    femFlux S_F χ_F lam = S_F lam - χ_F := by rfl

/-- Affine Dirichlet-to-Neumann flux map `λ ↦ -S_P λ + χ_P` of the second (PINN) subdomain in the
first subdomain's outward normal sign (`n_P = -n_F`). -/
def pinnFlux (S_P : V →L[ℝ] V) (χ_P lam : V) : V := -S_P lam + χ_P
theorem pinnFlux_def (S_P : V →L[ℝ] V) (χ_P lam : V) :
    pinnFlux S_P χ_P lam = -S_P lam + χ_P := by rfl
@[simp, grind =]
theorem pinnFlux_apply (S_P : V →L[ℝ] V) (χ_P lam : V) :
    pinnFlux S_P χ_P lam = -S_P lam + χ_P := by rfl

/-- Condensed Steklov–Poincaré interface equation `(S_F + S_P) λ⋆ = χ_F + χ_P`. -/
def IsInterfaceSolution (S_F S_P : V →L[ℝ] V) (χ_F χ_P lamStar : V) : Prop :=
  (S_F + S_P) lamStar = χ_F + χ_P
theorem isInterfaceSolution_def (S_F S_P : V →L[ℝ] V) (χ_F χ_P lamStar : V) :
    IsInterfaceSolution S_F S_P χ_F χ_P lamStar = ((S_F + S_P) lamStar = χ_F + χ_P) := by rfl
@[simp, grind =]
theorem isInterfaceSolution_iff (S_F S_P : V →L[ℝ] V) (χ_F χ_P lamStar : V) :
    IsInterfaceSolution S_F S_P χ_F χ_P lamStar ↔ S_F lamStar + S_P lamStar = χ_F + χ_P := by rfl

/-- Flux continuity across the interface is equivalent to `IsInterfaceSolution`. -/
theorem femFlux_eq_pinnFlux_iff (S_F S_P : V →L[ℝ] V) (χ_F χ_P lamStar : V) :
    femFlux S_F χ_F lamStar = pinnFlux S_P χ_P lamStar ↔
      IsInterfaceSolution S_F S_P χ_F χ_P lamStar := by
  simp only [femFlux_apply, pinnFlux_apply, isInterfaceSolution_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc S_F lamStar + S_P lamStar = (S_F lamStar - χ_F) + S_P lamStar + χ_F := by abel
      _ = (-S_P lamStar + χ_P) + S_P lamStar + χ_F := by rw [h]
      _ = χ_F + χ_P := by abel
  · calc S_F lamStar - χ_F = (S_F lamStar + S_P lamStar) - S_P lamStar - χ_F := by abel
      _ = (χ_F + χ_P) - S_P lamStar - χ_F := by rw [h]
      _ = -S_P lamStar + χ_P := by abel

/-- Role-swap symmetry of `IsInterfaceSolution` under exchanging `(S_F, χ_F)` and `(S_P, χ_P)`. -/
theorem isInterfaceSolution_comm (S_F S_P : V →L[ℝ] V) (χ_F χ_P lamStar : V) :
    IsInterfaceSolution S_F S_P χ_F χ_P lamStar ↔
      IsInterfaceSolution S_P S_F χ_P χ_F lamStar := by
  simp only [isInterfaceSolution_iff, add_comm]

/-- Uniform Hilbert-space coercivity `0 < σ ∧ ∀ v, σ * ‖v‖ ^ 2 ≤ ⟪S v, v⟫_ℝ`. -/
def IsCoerciveOp (S : V →L[ℝ] V) (σ : ℝ) : Prop := 0 < σ ∧ ∀ v : V, σ * ‖v‖ ^ 2 ≤ ⟪S v, v⟫_ℝ
theorem isCoerciveOp_def (S : V →L[ℝ] V) (σ : ℝ) :
    IsCoerciveOp S σ = (0 < σ ∧ ∀ v : V, σ * ‖v‖ ^ 2 ≤ ⟪S v, v⟫_ℝ) := by rfl
@[simp, grind =]
theorem isCoerciveOp_iff (S : V →L[ℝ] V) (σ : ℝ) :
    IsCoerciveOp S σ ↔ 0 < σ ∧ ∀ v : V, σ * ‖v‖ ^ 2 ≤ ⟪S v, v⟫_ℝ := by rfl

/-- Equivalence between `IsCoerciveOp S σ` and `0 < σ ∧ S.LowerFormBoundOn ⊤ σ`. -/
theorem isCoerciveOp_iff_lowerFormBoundOn (S : V →L[ℝ] V) (σ : ℝ) :
    IsCoerciveOp S σ ↔ 0 < σ ∧ S.LowerFormBoundOn ⊤ σ := by
  rw [isCoerciveOp_iff, S.lowerFormBoundOn_iff]
  simp

/-- Positivity `0 < σ` of the coercivity constant. -/
theorem IsCoerciveOp.pos {S : V →L[ℝ] V} {σ : ℝ} (hS : IsCoerciveOp S σ) : 0 < σ := by exact hS.1

/-- Quadratic-form lower bound `σ * ‖v‖ ^ 2 ≤ ⟪S v, v⟫_ℝ`. -/
theorem IsCoerciveOp.le_inner {S : V →L[ℝ] V} {σ : ℝ} (hS : IsCoerciveOp S σ) (v : V) :
    σ * ‖v‖ ^ 2 ≤ ⟪S v, v⟫_ℝ := by exact hS.2 v

/-- Linear norm lower bound `σ * ‖v‖ ≤ ‖S v‖` for a coercive operator. -/
theorem IsCoerciveOp.mul_norm_le_norm {S : V →L[ℝ] V} {σ : ℝ}
    (hS : IsCoerciveOp S σ) (v : V) : σ * ‖v‖ ≤ ‖S v‖ := by
  exact S.mul_norm_le_norm_apply_of_coercive hS.2 v

/-- The sum of two coercive operators is coercive with summed coercivity constants. -/
theorem IsCoerciveOp.add {S₁ S₂ : V →L[ℝ] V} {σ₁ σ₂ : ℝ}
    (h₁ : IsCoerciveOp S₁ σ₁) (h₂ : IsCoerciveOp S₂ σ₂) : IsCoerciveOp (S₁ + S₂) (σ₁ + σ₂) :=
  ⟨add_pos h₁.1 h₂.1, fun v ↦ by simp only [add_apply, inner_add_left]; linarith [h₁.2 v, h₂.2 v]⟩
end FluxAndInterface

section CoerciveInvertibility

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Every uniformly coercive bounded operator on a complete real Hilbert space is a unit. -/
theorem IsCoerciveOp.isUnit {S : V →L[ℝ] V} {σ : ℝ} (hS : IsCoerciveOp S σ) : IsUnit S := by
  exact S.isUnit_of_coercive hS.1 hS.2

/-- Continuous linear equivalence `V ≃L[ℝ] V` induced by a uniformly coercive operator `S`. -/
def coerciveEquiv (S : V →L[ℝ] V) {σ : ℝ} (hS : IsCoerciveOp S σ) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofUnit hS.isUnit.unit
@[simp]
theorem coerciveEquiv_toContinuousLinearMap (S : V →L[ℝ] V) {σ : ℝ} (hS : IsCoerciveOp S σ) :
    (coerciveEquiv S hS).toContinuousLinearMap = S := by exact hS.isUnit.unit_spec
@[simp]
theorem coerciveEquiv_apply (S : V →L[ℝ] V) {σ : ℝ} (hS : IsCoerciveOp S σ) (v : V) :
    coerciveEquiv S hS v = S v := by
  exact DFunLike.congr_fun (coerciveEquiv_toContinuousLinearMap S hS) v
@[simp]
theorem apply_coerciveEquiv_symm (S : V →L[ℝ] V) {σ : ℝ} (hS : IsCoerciveOp S σ) (v : V) :
    S ((coerciveEquiv S hS).symm v) = v := by
  simpa only [coerciveEquiv_apply] using (coerciveEquiv S hS).apply_symm_apply v
@[simp]
theorem coerciveEquiv_symm_apply_apply (S : V →L[ℝ] V) {σ : ℝ} (hS : IsCoerciveOp S σ) (v : V) :
    (coerciveEquiv S hS).symm (S v) = v := by
  simpa only [coerciveEquiv_apply] using (coerciveEquiv S hS).symm_apply_apply v

/-- Operator-norm bound `‖S⁻¹‖ ≤ 1 / σ` for the inverse of a `σ`-coercive operator `S`. -/
theorem norm_coerciveEquiv_symm_le (S : V →L[ℝ] V) {σ : ℝ} (hS : IsCoerciveOp S σ) :
    ‖(coerciveEquiv S hS).symm.toContinuousLinearMap‖ ≤ 1 / σ := by
  have hσ : 0 < σ := hS.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hle := hS.mul_norm_le_norm ((coerciveEquiv S hS).symm w)
  rw [apply_coerciveEquiv_symm] at hle; rwa [one_div_mul_eq_div, le_div_iff₀ hσ, mul_comm]

/-- Unique solvability of the Steklov–Poincaré interface equation when both `S_F` and `S_P` are
uniformly coercive on `V`. -/
theorem existsUnique_interfaceSolution {S_F S_P : V →L[ℝ] V} {σ_F σ_P : ℝ}
    (hSF : IsCoerciveOp S_F σ_F) (hSP : IsCoerciveOp S_P σ_P) (χ_F χ_P : V) :
    ∃! lamStar : V, IsInterfaceSolution S_F S_P χ_F χ_P lamStar := by
  let e := coerciveEquiv (S_F + S_P) (hSF.add hSP)
  refine ⟨e.symm (χ_F + χ_P), apply_coerciveEquiv_symm (S_F + S_P) (hSF.add hSP) (χ_F + χ_P),
    fun y hy ↦ ?_⟩
  change (S_F + S_P) y = χ_F + χ_P at hy
  calc y = e.symm ((S_F + S_P) y) :=
      (coerciveEquiv_symm_apply_apply (S_F + S_P) (hSF.add hSP) y).symm
    _ = e.symm (χ_F + χ_P) := by rw [hy]
end CoerciveInvertibility

/-! ### 2. Shifted Robin Operator and Exact Resolvent Norm -/

section RobinOperator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Shifted Robin boundary operator `α • I + S_F` on the interface space `V`. -/
def robinOp (S_F : V →L[ℝ] V) (α : ℝ) : V →L[ℝ] V := α • ContinuousLinearMap.id ℝ V + S_F
theorem robinOp_def (S_F : V →L[ℝ] V) (α : ℝ) :
    robinOp S_F α = α • ContinuousLinearMap.id ℝ V + S_F := by rfl
theorem robinOp_apply (S_F : V →L[ℝ] V) (α : ℝ) (v : V) : robinOp S_F α v = α • v + S_F v := by rfl

/-- Shifting a `σ_F_min`-coercive operator `S_F` by any `α` with `0 < α + σ_F_min` gives an
`(α + σ_F_min)`-coercive operator `robinOp S_F α`. -/
theorem isCoerciveOp_robinOp_of_pos {S_F : V →L[ℝ] V} {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 < α + σ_F_min) :
    IsCoerciveOp (robinOp S_F α) (α + σ_F_min) := by
  refine ⟨hα, fun v ↦ ?_⟩
  rw [robinOp_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [hSF.le_inner v]

/-- Shifting a `σ_F_min`-coercive operator `S_F` by `α ≥ 0` gives an `(α + σ_F_min)`-coercive
operator `robinOp S_F α`. -/
theorem isCoerciveOp_robinOp {S_F : V →L[ℝ] V} {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α) :
    IsCoerciveOp (robinOp S_F α) (α + σ_F_min) :=
  isCoerciveOp_robinOp_of_pos hSF (by linarith [hSF.pos])
end RobinOperator

section RobinResolvent

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Continuous linear equivalence `V ≃L[ℝ] V` induced by `α • I + S_F` for `0 ≤ α`. -/
def robinEquiv (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    {α : ℝ} (hα : 0 ≤ α) : V ≃L[ℝ] V :=
  coerciveEquiv (robinOp S_F α) (isCoerciveOp_robinOp hSF hα)

/-- Bounded inverse `(α • I + S_F)⁻¹ : V →L[ℝ] V` of the shifted Robin operator. -/
def robinInv (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    {α : ℝ} (hα : 0 ≤ α) : V →L[ℝ] V := (robinEquiv S_F hSF hα).symm.toContinuousLinearMap
theorem robinInv_def (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    {α : ℝ} (hα : 0 ≤ α) :
    robinInv S_F hSF hα = (robinEquiv S_F hSF hα).symm.toContinuousLinearMap := by rfl
@[simp]
theorem robinEquiv_toContinuousLinearMap (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α) :
    (robinEquiv S_F hSF hα).toContinuousLinearMap = robinOp S_F α := by
  exact coerciveEquiv_toContinuousLinearMap (robinOp S_F α) (isCoerciveOp_robinOp hSF hα)
@[simp]
theorem robinEquiv_apply (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    robinEquiv S_F hSF hα v = robinOp S_F α v := by
  exact coerciveEquiv_apply (robinOp S_F α) (isCoerciveOp_robinOp hSF hα) v
@[simp]
theorem robinEquiv_symm_apply (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    (robinEquiv S_F hSF hα).symm v = robinInv S_F hSF hα v := by rfl
@[simp]
theorem robinOp_robinInv_apply (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    robinOp S_F α (robinInv S_F hSF hα v) = v := by
  exact apply_coerciveEquiv_symm (robinOp S_F α) (isCoerciveOp_robinOp hSF hα) v
@[simp]
theorem robinInv_robinOp_apply (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    robinInv S_F hSF hα (robinOp S_F α v) = v := by
  exact coerciveEquiv_symm_apply_apply (robinOp S_F α) (isCoerciveOp_robinOp hSF hα) v
@[simp]
theorem robinOp_comp_robinInv (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α) :
    (robinOp S_F α).comp (robinInv S_F hSF hα) = 1 := by
  ext v; exact robinOp_robinInv_apply S_F hSF hα v
@[simp]
theorem robinInv_comp_robinOp (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α) :
    (robinInv S_F hSF hα).comp (robinOp S_F α) = 1 := by
  ext v; exact robinInv_robinOp_apply S_F hSF hα v

/-- `robinInv` depends only on `S_F` and `α`, not on the chosen coercivity witness. -/
theorem robinInv_congr (S_F : V →L[ℝ] V) {σ₁ σ₂ : ℝ}
    (hSF₁ : IsCoerciveOp S_F σ₁) (hSF₂ : IsCoerciveOp S_F σ₂) {α : ℝ} (hα₁ hα₂ : 0 ≤ α) :
    robinInv S_F hSF₁ hα₁ = robinInv S_F hSF₂ hα₂ := by
  ext v
  calc robinInv S_F hSF₁ hα₁ v
      = robinInv S_F hSF₂ hα₂ (robinOp S_F α (robinInv S_F hSF₁ hα₁ v)) :=
          (robinInv_robinOp_apply S_F hSF₂ hα₂ _).symm
    _ = robinInv S_F hSF₂ hα₂ v := by rw [robinOp_robinInv_apply]

/-- Resolvent operator-norm upper bound `‖(α • I + S_F)⁻¹‖ ≤ 1 / (α + σ_F_min)`. -/
theorem norm_robinInv_le (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α) :
    ‖robinInv S_F hSF hα‖ ≤ 1 / (α + σ_F_min) := by
  exact norm_coerciveEquiv_symm_le (robinOp S_F α) (isCoerciveOp_robinOp hSF hα)

/-- Exact resolvent norm `‖(α • I + S_F)⁻¹‖ = 1 / (α + σ_F_min)` whenever `σ_F_min` is attained
as an eigenvalue `S_F v = σ_F_min • v` on a nonzero vector `v ≠ 0`. -/
theorem norm_robinInv_eq (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α)
    {v : V} (hv : v ≠ 0) (heig : S_F v = σ_F_min • v) :
    ‖robinInv S_F hSF hα‖ = 1 / (α + σ_F_min) := by
  refine le_antisymm (norm_robinInv_le S_F hSF hα) ?_
  have hden : 0 < α + σ_F_min := by linarith [hSF.pos]
  have hrob : robinOp S_F α v = (α + σ_F_min) • v := by rw [robinOp_apply, heig, add_smul]
  have hinv : robinInv S_F hSF hα v = (α + σ_F_min)⁻¹ • v := by
    calc robinInv S_F hSF hα v
        = robinInv S_F hSF hα ((α + σ_F_min)⁻¹ • robinOp S_F α v) := by
            rw [hrob, inv_smul_smul₀ hden.ne']
      _ = (α + σ_F_min)⁻¹ • v := by rw [map_smul, robinInv_robinOp_apply]
  have hle : (1 / (α + σ_F_min)) * ‖v‖ ≤ ‖robinInv S_F hSF hα‖ * ‖v‖ := by
    calc (1 / (α + σ_F_min)) * ‖v‖ = ‖(α + σ_F_min)⁻¹ • v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden), one_div]
      _ = ‖robinInv S_F hSF hα v‖ := by rw [hinv]
      _ ≤ ‖robinInv S_F hSF hα‖ * ‖v‖ := (robinInv S_F hSF hα).le_opNorm v
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv)
end RobinResolvent

/-! ### 3. DN and RN Iteration Maps, Error Recurrences, Similarity, and Discrete Units -/

section DNIteration

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One outer step of the Dirichlet–Neumann (DN) iteration `S_P⁻¹ (χ_F + χ_P - S_F lam)`. -/
def dnStep (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V) (χ_F χ_P lam : V) : V :=
  S_P_equiv.symm (χ_F + χ_P - S_F lam)
theorem dnStep_def (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V) (χ_F χ_P lam : V) :
    dnStep S_F S_P_equiv χ_F χ_P lam = S_P_equiv.symm (χ_F + χ_P - S_F lam) := by rfl

/-- Linear error amplification operator `T_DN = -S_P⁻¹ S_F` of the Dirichlet–Neumann iteration. -/
def dnErrorOp (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V) : V →L[ℝ] V :=
  -S_P_equiv.symm.toContinuousLinearMap.comp S_F
theorem dnErrorOp_def (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V) :
    dnErrorOp S_F S_P_equiv = -S_P_equiv.symm.toContinuousLinearMap.comp S_F := by rfl
@[simp, grind =]
theorem dnErrorOp_apply (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V) (v : V) :
    dnErrorOp S_F S_P_equiv v = -S_P_equiv.symm (S_F v) := by rfl

/-- At each DN step, the PINN flux at `dnStep ... lam` equals the FEM flux at `lam`. -/
theorem pinnFlux_dnStep (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V) (χ_F χ_P lam : V) :
    pinnFlux S_P_equiv.toContinuousLinearMap χ_P (dnStep S_F S_P_equiv χ_F χ_P lam) =
      femFlux S_F χ_F lam := by
  simp only [pinnFlux_apply, dnStep_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, femFlux_apply]; abel

/-- Fixed points of `dnStep` coincide with solutions of the Steklov–Poincaré interface equation. -/
theorem dnStep_eq_self_iff (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V) (χ_F χ_P lam : V) :
    dnStep S_F S_P_equiv χ_F χ_P lam = lam ↔
      IsInterfaceSolution S_F S_P_equiv.toContinuousLinearMap χ_F χ_P lam := by
  rw [dnStep_def, isInterfaceSolution_iff, ContinuousLinearEquiv.coe_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : χ_F + χ_P - S_F lam = S_P_equiv lam := by
      simpa only [S_P_equiv.apply_symm_apply] using congrArg S_P_equiv h
    calc S_F lam + S_P_equiv lam = S_F lam + (χ_F + χ_P - S_F lam) := by rw [← h']
      _ = χ_F + χ_P := by abel
  · calc S_P_equiv.symm (χ_F + χ_P - S_F lam)
        = S_P_equiv.symm ((S_F lam + S_P_equiv lam) - S_F lam) := by rw [h]
      _ = S_P_equiv.symm (S_P_equiv lam) := by congr 1; abel
      _ = lam := S_P_equiv.symm_apply_apply lam

/-- Exact one-step DN error recurrence `dnStep ... lam - lamStar = T_DN (lam - lamStar)`. -/
theorem dnStep_sub_eq (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V) {χ_F χ_P lamStar : V}
    (hStar : IsInterfaceSolution S_F S_P_equiv.toContinuousLinearMap χ_F χ_P lamStar) (lam : V) :
    dnStep S_F S_P_equiv χ_F χ_P lam - lamStar = dnErrorOp S_F S_P_equiv (lam - lamStar) := by
  rw [isInterfaceSolution_iff, ContinuousLinearEquiv.coe_coe] at hStar
  rw [dnStep_def, ← hStar, dnErrorOp_apply]
  have hsub : S_F lamStar + S_P_equiv lamStar - S_F lam =
      S_P_equiv lamStar - S_F (lam - lamStar) := by rw [map_sub]; abel
  rw [hsub, map_sub, S_P_equiv.symm_apply_apply]; abel

/-- Exact `k`-step DN error recurrence `(dnStep)^[k] lam₀ - lamStar = T_DN^k (lam₀ - lamStar)`. -/
theorem iterate_dnStep_sub_eq (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V) {χ_F χ_P lamStar : V}
    (hStar : IsInterfaceSolution S_F S_P_equiv.toContinuousLinearMap χ_F χ_P lamStar)
    (k : ℕ) (lam₀ : V) :
    (dnStep S_F S_P_equiv χ_F χ_P)^[k] lam₀ - lamStar =
      ((dnErrorOp S_F S_P_equiv) ^ k) (lam₀ - lamStar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', dnStep_sub_eq S_F S_P_equiv hStar, ih, clm_pow_succ_apply]
end DNIteration

section EigenvalueConjHelper

private lemma hasEigenvalue_iff_of_conj {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] M) {A B : Module.End R M} (hconj : ∀ x, e (A (e.symm x)) = B x) (μ : R) :
    Module.End.HasEigenvalue A μ ↔ Module.End.HasEigenvalue B μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e v) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨by rw [← hconj, e.symm_apply_apply, hv.1, map_smul], e.map_ne_zero_iff.mpr hv.2⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm v) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, e.symm.map_ne_zero_iff.mpr hv.2⟩
    have hv' : e (A (e.symm v)) = μ • v := by rw [hconj, hv.1]
    calc A (e.symm v) = e.symm (e (A (e.symm v))) := (e.symm_apply_apply _).symm
      _ = μ • e.symm v := by rw [hv', map_smul]
end EigenvalueConjHelper

section RNIteration

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- One outer step of the Robin–Neumann (RN) iteration solving
`(α I + S_F) λ^{k+1} = (α I - S_P) λ^k + (χ_F + χ_P)` via `robinInv`. -/
def rnStep (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P : V →L[ℝ] V) (χ_F χ_P : V) (α : ℝ) (hα : 0 ≤ α) (lam : V) : V :=
  robinInv S_F hSF hα ((α • ContinuousLinearMap.id ℝ V - S_P) lam + (χ_F + χ_P))
theorem rnStep_def (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P : V →L[ℝ] V) (χ_F χ_P : V) (α : ℝ) (hα : 0 ≤ α) (lam : V) :
    rnStep S_F hSF S_P χ_F χ_P α hα lam =
      robinInv S_F hSF hα ((α • ContinuousLinearMap.id ℝ V - S_P) lam + (χ_F + χ_P)) := by rfl

/-- Left-preconditioned Robin–Neumann error operator `(α I + S_F)⁻¹ (α I - S_P)`. -/
def rnLeftErrorOp (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) : V →L[ℝ] V :=
  (robinInv S_F hSF hα).comp (α • ContinuousLinearMap.id ℝ V - S_P)
theorem rnLeftErrorOp_def (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    rnLeftErrorOp S_F hSF S_P α hα =
      (robinInv S_F hSF hα).comp (α • ContinuousLinearMap.id ℝ V - S_P) := by rfl

/-- Right-preconditioned Robin–Neumann error operator `T_RN(α) = (α I - S_P) (α I + S_F)⁻¹`. -/
def rnErrorOp (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) : V →L[ℝ] V :=
  (α • ContinuousLinearMap.id ℝ V - S_P).comp (robinInv S_F hSF hα)
theorem rnErrorOp_def (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    rnErrorOp S_F hSF S_P α hα =
      (α • ContinuousLinearMap.id ℝ V - S_P).comp (robinInv S_F hSF hα) := by rfl

/-- The RN update `λ^{k+1} = rnStep ... λ^k` satisfies the Robin transmission condition
`femFlux(λ^{k+1}) + α • λ^{k+1} = α • λ^k + pinnFlux(λ^k)`. -/
theorem femFlux_rnStep_add_smul (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (χ_F χ_P : V)
    (α : ℝ) (hα : 0 ≤ α) (lam : V) :
    femFlux S_F χ_F (rnStep S_F hSF S_P χ_F χ_P α hα lam) +
        α • rnStep S_F hSF S_P χ_F χ_P α hα lam =
      α • lam + pinnFlux S_P χ_P lam := by
  have hrob := robinOp_robinInv_apply S_F hSF hα
    ((α • ContinuousLinearMap.id ℝ V - S_P) lam + (χ_F + χ_P))
  rw [robinOp_apply] at hrob; simp only [femFlux_apply, pinnFlux_apply, rnStep_def]
  calc S_F (robinInv S_F hSF hα _) - χ_F + α • robinInv S_F hSF hα _
      = (α • robinInv S_F hSF hα _ + S_F (robinInv S_F hSF hα _)) - χ_F := by abel
    _ = ((α • ContinuousLinearMap.id ℝ V - S_P) lam + (χ_F + χ_P)) - χ_F := by rw [hrob]
    _ = α • lam + (-S_P lam + χ_P) := by
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]; abel

/-- Fixed points of `rnStep` coincide with solutions of the Steklov–Poincaré interface equation. -/
theorem rnStep_eq_self_iff (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P : V →L[ℝ] V) (χ_F χ_P : V) (α : ℝ) (hα : 0 ≤ α) (lam : V) :
    rnStep S_F hSF S_P χ_F χ_P α hα lam = lam ↔ IsInterfaceSolution S_F S_P χ_F χ_P lam := by
  rw [isInterfaceSolution_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hrob := congrArg (robinOp S_F α) h
    rw [rnStep_def, robinOp_robinInv_apply, robinOp_apply] at hrob
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply] at hrob
    calc S_F lam + S_P lam = (α • lam + S_F lam) - (α • lam - S_P lam) := by abel
      _ = ((α • lam - S_P lam) + (χ_F + χ_P)) - (α • lam - S_P lam) := by rw [← hrob]
      _ = χ_F + χ_P := by abel
  · rw [rnStep_def, ← h]
    have hrhs : (α • ContinuousLinearMap.id ℝ V - S_P) lam + (S_F lam + S_P lam) =
        robinOp S_F α lam := by
      rw [robinOp_apply]; simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]; abel
    rw [hrhs, robinInv_robinOp_apply]

/-- Exact one-step RN error recurrence `rnStep ... lam - lamStar = rnLeftErrorOp ... e`. -/
theorem rnStep_sub_eq (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P : V →L[ℝ] V) {χ_F χ_P lamStar : V}
    (hStar : IsInterfaceSolution S_F S_P χ_F χ_P lamStar) (α : ℝ) (hα : 0 ≤ α) (lam : V) :
    rnStep S_F hSF S_P χ_F χ_P α hα lam - lamStar =
      rnLeftErrorOp S_F hSF S_P α hα (lam - lamStar) := by
  nth_rw 1 [← (rnStep_eq_self_iff S_F hSF S_P χ_F χ_P α hα lamStar).mpr hStar]
  rw [rnStep_def, rnStep_def, ← map_sub, rnLeftErrorOp_def, ContinuousLinearMap.comp_apply]
  congr 1; rw [add_sub_add_right_eq_sub, ← map_sub]

/-- Exact `k`-step RN error recurrence `(rnStep)^[k] lam₀ - lamStar = rnLeftErrorOp^k e₀`. -/
theorem iterate_rnStep_sub_eq (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P : V →L[ℝ] V) {χ_F χ_P lamStar : V}
    (hStar : IsInterfaceSolution S_F S_P χ_F χ_P lamStar)
    (α : ℝ) (hα : 0 ≤ α) (k : ℕ) (lam₀ : V) :
    (rnStep S_F hSF S_P χ_F χ_P α hα)^[k] lam₀ - lamStar =
      ((rnLeftErrorOp S_F hSF S_P α hα) ^ k) (lam₀ - lamStar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', rnStep_sub_eq S_F hSF S_P hStar α hα, ih, clm_pow_succ_apply]

/-- Similarity conjugation `(α I + S_F) ∘L rnLeftErrorOp ∘L (α I + S_F)⁻¹ = rnErrorOp` without
requiring `S_F` and `S_P` to commute. -/
theorem robinEquiv_conj_rnLeftErrorOp (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    (robinEquiv S_F hSF hα : V →L[ℝ] V) ∘L rnLeftErrorOp S_F hSF S_P α hα ∘L
        ((robinEquiv S_F hSF hα).symm : V →L[ℝ] V) =
      rnErrorOp S_F hSF S_P α hα := by ext v; simp [rnLeftErrorOp_def, rnErrorOp_def]

/-- Continuous algebra-equivalence form of the conjugation between `rnLeftErrorOp` and
`rnErrorOp`. -/
theorem conjContinuousAlgEquiv_rnLeftErrorOp (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    (robinEquiv S_F hSF hα).conjContinuousAlgEquiv (rnLeftErrorOp S_F hSF S_P α hα) =
      rnErrorOp S_F hSF S_P α hα := robinEquiv_conj_rnLeftErrorOp S_F hSF S_P α hα

/-- `rnLeftErrorOp` and `rnErrorOp` have identical real Banach-algebra spectra `spectrum ℝ`, even
when `S_F` and `S_P` do not commute. -/
theorem spectrum_rnLeftErrorOp_eq (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    spectrum ℝ (rnLeftErrorOp S_F hSF S_P α hα) = spectrum ℝ (rnErrorOp S_F hSF S_P α hα) := by
  rw [← conjContinuousAlgEquiv_rnLeftErrorOp S_F hSF S_P α hα]
  exact (AlgEquiv.spectrum_eq (robinEquiv S_F hSF hα).conjContinuousAlgEquiv.toAlgEquiv
    (rnLeftErrorOp S_F hSF S_P α hα)).symm

/-- `rnLeftErrorOp` and `rnErrorOp` have identical real point spectra (eigenvalues), even when
`S_F` and `S_P` do not commute. -/
theorem hasEigenvalue_rnLeftErrorOp_iff (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) (μ : ℝ) :
    Module.End.HasEigenvalue (rnLeftErrorOp S_F hSF S_P α hα).toLinearMap μ ↔
      Module.End.HasEigenvalue (rnErrorOp S_F hSF S_P α hα).toLinearMap μ :=
  hasEigenvalue_iff_of_conj (robinEquiv S_F hSF hα).toLinearEquiv
    (fun v ↦ DFunLike.congr_fun (robinEquiv_conj_rnLeftErrorOp S_F hSF S_P α hα) v) μ
private lemma complexified_conj_rnLeftErrorOp (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) (w : ℂ ⊗[ℝ] V) :
    ((robinEquiv S_F hSF hα).toLinearEquiv.baseChange ℝ ℂ V V)
      (((rnLeftErrorOp S_F hSF S_P α hα).toLinearMap.baseChange ℂ)
        (((robinEquiv S_F hSF hα).toLinearEquiv.baseChange ℝ ℂ V V).symm w)) =
      ((rnErrorOp S_F hSF S_P α hα).toLinearMap.baseChange ℂ) w := by
  let e := (robinEquiv S_F hSF hα).toLinearEquiv
  have hreal : e.toLinearMap ∘ₗ (rnLeftErrorOp S_F hSF S_P α hα).toLinearMap ∘ₗ
      e.symm.toLinearMap = (rnErrorOp S_F hSF S_P α hα).toLinearMap := by
    ext v; exact DFunLike.congr_fun (robinEquiv_conj_rnLeftErrorOp S_F hSF S_P α hα) v
  have hbc := DFunLike.congr_fun (congrArg (LinearMap.baseChange ℂ) hreal) w
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
    LinearMap.comp_apply] at hbc
  rw [← LinearEquiv.baseChange_symm ℝ ℂ V V e]; exact hbc

/-- `rnLeftErrorOp` and `rnErrorOp` have identical complexified `ℂ`-spectra on `ℂ ⊗[ℝ] V`, even
when `S_F` and `S_P` do not commute. -/
theorem spectrum_complexified_rnLeftErrorOp_eq (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    spectrum ℂ ((rnLeftErrorOp S_F hSF S_P α hα).toLinearMap.baseChange ℂ) =
      spectrum ℂ ((rnErrorOp S_F hSF S_P α hα).toLinearMap.baseChange ℂ) := by
  let eC := (robinEquiv S_F hSF hα).toLinearEquiv.baseChange ℝ ℂ V V
  have hconj : eC.conjAlgEquiv ℂ ((rnLeftErrorOp S_F hSF S_P α hα).toLinearMap.baseChange ℂ) =
      (rnErrorOp S_F hSF S_P α hα).toLinearMap.baseChange ℂ :=
    LinearMap.ext (complexified_conj_rnLeftErrorOp S_F hSF S_P α hα)
  rw [← hconj]
  exact (AlgEquiv.spectrum_eq (eC.conjAlgEquiv ℂ)
    ((rnLeftErrorOp S_F hSF S_P α hα).toLinearMap.baseChange ℂ)).symm

/-- `rnLeftErrorOp` and `rnErrorOp` have identical complexified point spectra (eigenvalues over `ℂ`
on `ℂ ⊗[ℝ] V`), even when `S_F` and `S_P` do not commute. -/
theorem hasEigenvalue_complexified_rnLeftErrorOp_iff (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) (z : ℂ) :
    Module.End.HasEigenvalue ((rnLeftErrorOp S_F hSF S_P α hα).toLinearMap.baseChange ℂ) z ↔
      Module.End.HasEigenvalue ((rnErrorOp S_F hSF S_P α hα).toLinearMap.baseChange ℂ) z :=
  hasEigenvalue_iff_of_conj ((robinEquiv S_F hSF hα).toLinearEquiv.baseChange ℝ ℂ V V)
    (complexified_conj_rnLeftErrorOp S_F hSF S_P α hα) z

/-- When `S_F` and `S_P` commute, `rnLeftErrorOp` and `rnErrorOp` are equal. -/
theorem rnLeftErrorOp_eq_rnErrorOp_of_comm (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α)
    (hcomm : S_F.comp S_P = S_P.comp S_F) :
    rnLeftErrorOp S_F hSF S_P α hα = rnErrorOp S_F hSF S_P α hα := by
  have hshift : (robinOp S_F α).comp (α • ContinuousLinearMap.id ℝ V - S_P) =
      (α • ContinuousLinearMap.id ℝ V - S_P).comp (robinOp S_F α) := by
    ext v; have hv : S_F (S_P v) = S_P (S_F v) := DFunLike.congr_fun hcomm v
    simp only [ContinuousLinearMap.comp_apply, robinOp_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_sub, map_add, map_smul, hv, smul_add, smul_sub]; abel
  calc rnLeftErrorOp S_F hSF S_P α hα
      = (robinInv S_F hSF hα).comp
          (((α • ContinuousLinearMap.id ℝ V - S_P).comp (robinOp S_F α)).comp
            (robinInv S_F hSF hα)) := by
          rw [ContinuousLinearMap.comp_assoc, robinOp_comp_robinInv]; rfl
    _ = ((robinInv S_F hSF hα).comp (robinOp S_F α)).comp
          ((α • ContinuousLinearMap.id ℝ V - S_P).comp (robinInv S_F hSF hα)) := by
          rw [← hshift]; rfl
    _ = rnErrorOp S_F hSF S_P α hα := by rw [robinInv_comp_robinOp]; rfl

/-- Under-relaxed Robin–Neumann trace update `λ^{k+1} = (1 - ω) λ^k + ω rnStep(λ^k)`. -/
def relaxedRnStep (ω : ℝ) (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P : V →L[ℝ] V) (χ_F χ_P : V) (α : ℝ) (hα : 0 ≤ α) (lam : V) : V :=
  (1 - ω) • lam + ω • rnStep S_F hSF S_P χ_F χ_P α hα lam
theorem relaxedRnStep_def (ω : ℝ) (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (χ_F χ_P : V)
    (α : ℝ) (hα : 0 ≤ α) (lam : V) :
    relaxedRnStep ω S_F hSF S_P χ_F χ_P α hα lam =
      (1 - ω) • lam + ω • rnStep S_F hSF S_P χ_F χ_P α hα lam := by rfl

/-- Left-preconditioned under-relaxed RN error operator `(1 - ω) I + ω rnLeftErrorOp`. -/
def relaxedRnLeftErrorOp (ω : ℝ) (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) : V →L[ℝ] V :=
  (1 - ω) • ContinuousLinearMap.id ℝ V + ω • rnLeftErrorOp S_F hSF S_P α hα

/-- Right-preconditioned under-relaxed RN error operator `(1 - ω) I + ω T_RN(α)`. -/
def relaxedRnErrorOp (ω : ℝ) (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) : V →L[ℝ] V :=
  (1 - ω) • ContinuousLinearMap.id ℝ V + ω • rnErrorOp S_F hSF S_P α hα

/-- For `ω ≠ 0`, fixed points of `relaxedRnStep` coincide with interface solutions. -/
theorem relaxedRnStep_eq_self_iff {ω : ℝ} (hω : ω ≠ 0) (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (χ_F χ_P : V)
    (α : ℝ) (hα : 0 ≤ α) (lam : V) :
    relaxedRnStep ω S_F hSF S_P χ_F χ_P α hα lam = lam ↔
      IsInterfaceSolution S_F S_P χ_F χ_P lam := by
  rw [← rnStep_eq_self_iff S_F hSF S_P χ_F χ_P α hα lam, relaxedRnStep_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_smul, one_smul]; abel⟩
  have hdiff : ω • (rnStep S_F hSF S_P χ_F χ_P α hα lam - lam) = 0 := by
    rw [smul_sub]
    calc ω • rnStep S_F hSF S_P χ_F χ_P α hα lam - ω • lam
        = ((1 - ω) • lam + ω • rnStep S_F hSF S_P χ_F χ_P α hα lam) - lam := by
            rw [sub_smul, one_smul]; abel
      _ = 0 := by rw [h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hω)

/-- General one-step error recurrence for under-relaxed RN in terms of `relaxedRnLeftErrorOp`. -/
theorem relaxedRnStep_sub_eq_left (ω : ℝ) (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) {χ_F χ_P lamStar : V}
    (hStar : IsInterfaceSolution S_F S_P χ_F χ_P lamStar) (α : ℝ) (hα : 0 ≤ α) (lam : V) :
    relaxedRnStep ω S_F hSF S_P χ_F χ_P α hα lam - lamStar =
      relaxedRnLeftErrorOp ω S_F hSF S_P α hα (lam - lamStar) := by
  rw [relaxedRnStep_def, relaxedRnLeftErrorOp]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ← rnStep_sub_eq S_F hSF S_P hStar α hα lam]
  rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel

/-- When `S_F` and `S_P` commute, under-relaxed RN errors evolve via `relaxedRnErrorOp`. -/
theorem relaxedRnStep_sub_eq (ω : ℝ) (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) {χ_F χ_P lamStar : V}
    (hStar : IsInterfaceSolution S_F S_P χ_F χ_P lamStar)
    (α : ℝ) (hα : 0 ≤ α) (hcomm : S_F.comp S_P = S_P.comp S_F) (lam : V) :
    relaxedRnStep ω S_F hSF S_P χ_F χ_P α hα lam - lamStar =
      relaxedRnErrorOp ω S_F hSF S_P α hα (lam - lamStar) := by
  rw [relaxedRnStep_sub_eq_left ω S_F hSF S_P hStar α hα lam, relaxedRnLeftErrorOp,
    relaxedRnErrorOp, rnLeftErrorOp_eq_rnErrorOp_of_comm S_F hSF S_P α hα hcomm]
end RNIteration

section DiscreteUnits

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Conversion `g_pw = M_iface⁻¹ g_int` from an integrated FEM nodal reaction vector `g_int` to
the pointwise Neumann boundary flux expected by a PINN loss. -/
def pointwiseFlux (M_iface : V ≃L[ℝ] V) (g_int : V) : V := M_iface.symm g_int
theorem pointwiseFlux_def (M_iface : V ≃L[ℝ] V) (g_int : V) :
    pointwiseFlux M_iface g_int = M_iface.symm g_int := by rfl
@[simp, grind =]
theorem pointwiseFlux_apply (M_iface : V ≃L[ℝ] V) (g_int : V) :
    pointwiseFlux M_iface g_int = M_iface.symm g_int := by rfl
variable (V) in
/-- Uniform-mesh lumped interface mass matrix `h_b • I` (`h_b > 0`) as `V ≃L[ℝ] V`. -/
def uniformMassEquiv {h_b : ℝ} (hh : 0 < h_b) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse
    (h_b • ContinuousLinearMap.id ℝ V) (h_b⁻¹ • ContinuousLinearMap.id ℝ V)
    (fun v ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply]; exact inv_smul_smul₀ hh.ne' v)
    (fun v ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply]; exact smul_inv_smul₀ hh.ne' v)
@[simp]
theorem uniformMassEquiv_apply {h_b : ℝ} (hh : 0 < h_b) (v : V) :
    uniformMassEquiv V hh v = h_b • v := by rfl
@[simp]
theorem uniformMassEquiv_symm_apply {h_b : ℝ} (hh : 0 < h_b) (v : V) :
    (uniformMassEquiv V hh).symm v = h_b⁻¹ • v := by rfl

/-- Applying `pointwiseFlux` with `M_iface = h_b • I` to `g_int = h_b • femFlux S_F χ_F lam`
recovers `femFlux S_F χ_F lam`, whereas omitting `M_iface⁻¹` replaces `(S_F, χ_F)` by
`(h_b • S_F, h_b • χ_F)`. -/
theorem integrated_reaction_and_pointwiseFlux {h_b : ℝ} (hh : 0 < h_b)
    (S_F : V →L[ℝ] V) (χ_F lam : V) :
    uniformMassEquiv V hh (femFlux S_F χ_F lam) = femFlux (h_b • S_F) (h_b • χ_F) lam ∧
      pointwiseFlux (uniformMassEquiv V hh) (uniformMassEquiv V hh (femFlux S_F χ_F lam)) =
        femFlux S_F χ_F lam := by
  refine ⟨?_, (uniformMassEquiv V hh).symm_apply_apply _⟩
  simp only [uniformMassEquiv_apply, femFlux_apply, smul_apply, smul_sub]

/-- Omitting `M_iface⁻¹` when `M_iface = h_b • I` scales `dnErrorOp` by `h_b`. -/
theorem dnErrorOp_smul_left (h_b : ℝ) (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V) :
    dnErrorOp (h_b • S_F) S_P_equiv = h_b • dnErrorOp S_F S_P_equiv := by
  ext v; simp only [dnErrorOp_apply, smul_apply, map_smul, smul_neg]

/-- Operator norm scaling `‖dnErrorOp (h_b • S_F) S_P_equiv‖ = h_b * ‖dnErrorOp S_F S_P_equiv‖`
for `h_b ≥ 0`. -/
theorem norm_dnErrorOp_smul_left {h_b : ℝ} (hh : 0 ≤ h_b) (S_F : V →L[ℝ] V)
    (S_P_equiv : V ≃L[ℝ] V) :
    ‖dnErrorOp (h_b • S_F) S_P_equiv‖ = h_b * ‖dnErrorOp S_F S_P_equiv‖ := by
  rw [dnErrorOp_smul_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]

/-- Diagnosis-inversion phenomenon for unscaled integrated fluxes: whenever `v ≠ 0` satisfies
`S_F v = σ_F • v` and `S_P v = σ_P • v` with `0 < σ_P`, `1 < σ_F / σ_P`, and
`0 < h_b < σ_P / σ_F`, true DN has amplification `σ_F / σ_P > 1` (`‖T_DN^m v‖ → ∞`) whereas the
unscaled operator `dnErrorOp (h_b • S_F) S_P_equiv` has amplification `h_b * (σ_F / σ_P) < 1`
(`‖T_unscaled^m v‖ → 0`). -/
theorem unscaled_dn_rate_inversion (S_F : V →L[ℝ] V) (S_P_equiv : V ≃L[ℝ] V)
    {v : V} (hv : v ≠ 0) {σ_F σ_P h_b : ℝ} (hσP : 0 < σ_P)
    (hdiv : 1 < σ_F / σ_P) (hh_pos : 0 < h_b) (hh_lt : h_b < σ_P / σ_F)
    (heigF : S_F v = σ_F • v) (heigP : S_P_equiv v = σ_P • v) :
    1 < σ_F / σ_P ∧ h_b * (σ_F / σ_P) < 1 ∧
      Filter.Tendsto (fun m ↦ ‖((dnErrorOp S_F S_P_equiv) ^ m) v‖) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun m ↦ ‖((dnErrorOp (h_b • S_F) S_P_equiv) ^ m) v‖)
        Filter.atTop (nhds 0) := by
  have hσF : 0 < σ_F := by
    have hlt := mul_lt_mul_of_pos_right hdiv hσP
    rw [one_mul, div_mul_cancel₀ _ hσP.ne'] at hlt; exact hσP.trans hlt
  have hsymmP : S_P_equiv.symm v = σ_P⁻¹ • v := by
    calc S_P_equiv.symm v = S_P_equiv.symm (σ_P⁻¹ • S_P_equiv v) := by
          rw [heigP, inv_smul_smul₀ hσP.ne']
      _ = σ_P⁻¹ • v := by rw [map_smul, S_P_equiv.symm_apply_apply]
  have htrue : dnErrorOp S_F S_P_equiv v = (-(σ_F / σ_P)) • v := by
    rw [dnErrorOp_apply, heigF, map_smul, hsymmP, smul_smul, ← neg_smul, div_eq_mul_inv]
  have hunsc : dnErrorOp (h_b • S_F) S_P_equiv v = (-(h_b * (σ_F / σ_P))) • v := by
    rw [dnErrorOp_smul_left, smul_apply, htrue, smul_smul, mul_neg, neg_smul]
  have hrate_lt : h_b * (σ_F / σ_P) < 1 := by
    calc h_b * (σ_F / σ_P) < (σ_P / σ_F) * (σ_F / σ_P) :=
          mul_lt_mul_of_pos_right hh_lt (div_pos hσF hσP)
      _ = 1 := by field_simp
  have hrate_nonneg : 0 ≤ h_b * (σ_F / σ_P) := by positivity
  refine ⟨hdiv, hrate_lt, ?_, ?_⟩
  · have hnorm : ∀ m : ℕ, ‖((dnErrorOp S_F S_P_equiv) ^ m) v‖ = (σ_F / σ_P) ^ m * ‖v‖ := fun m ↦ by
      rw [clm_pow_apply_smul htrue m, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg,
        abs_of_pos (div_pos hσF hσP)]
    simp_rw [hnorm]
    exact (tendsto_pow_atTop_atTop_of_one_lt hdiv).atTop_mul_const (norm_pos_iff.mpr hv)
  · have hnorm : ∀ m : ℕ, ‖((dnErrorOp (h_b • S_F) S_P_equiv) ^ m) v‖ =
        (h_b * (σ_F / σ_P)) ^ m * ‖v‖ := fun m ↦ by
      rw [clm_pow_apply_smul hunsc m, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg,
        abs_of_nonneg hrate_nonneg]
    simp_rw [hnorm]
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hrate_nonneg hrate_lt).mul_const ‖v‖
end DiscreteUnits

/-! ### 4. Shared Orthonormal Eigenbasis, DN/RN Spectral Theorems, and Mismatched Spectra -/

section DiagonalHelpers

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Diagonal continuous linear operator `∑ k, d k • rankOne (b k) (b k)` on basis `b`. -/
def diagOp (b : OrthonormalBasis ι ℝ V) (d : ι → ℝ) : V →L[ℝ] V :=
  ∑ k : ι, d k • InnerProductSpace.rankOne ℝ (b k) (b k)
theorem diagOp_def (b : OrthonormalBasis ι ℝ V) (d : ι → ℝ) :
    diagOp b d = ∑ k : ι, d k • InnerProductSpace.rankOne ℝ (b k) (b k) := by rfl
theorem diagOp_apply (b : OrthonormalBasis ι ℝ V) (d : ι → ℝ) (v : V) :
    diagOp b d v = ∑ k : ι, (d k * ⟪b k, v⟫_ℝ) • b k := by
  rw [diagOp_def, sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
@[simp]
theorem diagOp_apply_basis (b : OrthonormalBasis ι ℝ V) (d : ι → ℝ) (k : ι) :
    diagOp b d (b k) = d k • b k := by
  classical
  rw [diagOp_apply]
  have hterm : ∀ j : ι, (d j * ⟪b j, b k⟫_ℝ) • b j = if j = k then d k • b k else 0 := fun j ↦ by
    rw [b.inner_eq_ite]; split_ifs with hjk <;> simp [hjk]
  simp_rw [hterm]; simp
private lemma inner_basis_apply_of_diag (b : OrthonormalBasis ι ℝ V) {T : V →L[ℝ] V}
    {μ : ι → ℝ} (hT : ∀ k, T (b k) = μ k • b k) (k : ι) (v : V) :
    ⟪b k, T v⟫_ℝ = μ k * ⟪b k, v⟫_ℝ := by
  classical
  have hv : T v = ∑ j : ι, (⟪b j, v⟫_ℝ * μ j) • b j := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hT j, smul_smul]
  rw [hv, inner_sum]
  have hterm : ∀ j : ι, ⟪b k, (⟪b j, v⟫_ℝ * μ j) • b j⟫_ℝ =
      if k = j then μ k * ⟪b k, v⟫_ℝ else 0 := fun j ↦ by
    rw [real_inner_smul_right, b.inner_eq_ite]; split_ifs with hkj <;> [subst hkj; skip] <;> ring
  simp_rw [hterm]; simp
private lemma inner_apply_eq_sum_of_diag (b : OrthonormalBasis ι ℝ V) {T : V →L[ℝ] V}
    {μ : ι → ℝ} (hT : ∀ k, T (b k) = μ k • b k) (u v : V) :
    ⟪T u, v⟫_ℝ = ∑ k : ι, μ k * ⟪b k, u⟫_ℝ * ⟪b k, v⟫_ℝ := by
  rw [← b.sum_inner_mul_inner (T u) v]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [real_inner_comm (b k) (T u), inner_basis_apply_of_diag b hT k u]
private lemma opNorm_eq_sup_abs_of_diag [Nonempty ι] (b : OrthonormalBasis ι ℝ V)
    {T : V →L[ℝ] V} {μ : ι → ℝ} (hT : ∀ k, T (b k) = μ k • b k) :
    ‖T‖ = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |μ k|) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |μ k|)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    exact (abs_nonneg (μ k₀)).trans (Finset.le_sup' (f := fun k ↦ |μ k|) (Finset.mem_univ k₀))
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun v ↦ ?_) ?_
  · have hsq : ‖T v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
      rw [← b.sum_sq_inner_right (T v), mul_pow, ← b.sum_sq_inner_right v, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [inner_basis_apply_of_diag b hT k v, mul_pow, ← sq_abs (μ k)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _)
          (Finset.le_sup' (f := fun j ↦ |μ j|) (Finset.mem_univ k)) 2) (sq_nonneg _)
    nlinarith [norm_nonneg (T v), mul_nonneg hM_nonneg (norm_nonneg v)]
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    calc |μ k| = ‖T (b k)‖ := by rw [hT k, norm_smul, b.norm_eq_one k, mul_one, Real.norm_eq_abs]
      _ ≤ ‖T‖ * ‖b k‖ := T.le_opNorm (b k)
      _ = ‖T‖ := by rw [b.norm_eq_one k, mul_one]
private lemma spectrum_eq_range_of_diag (b : OrthonormalBasis ι ℝ V)
    {T : V →L[ℝ] V} {μ : ι → ℝ} (hT : ∀ k, T (b k) = μ k • b k) :
    spectrum ℝ T = Set.range μ := by
  ext r; simp only [spectrum.mem_iff, Set.mem_range, not_iff_comm]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · have hne : ∀ k : ι, r - μ k ≠ 0 := fun k hk ↦ hnot ⟨k, (sub_eq_zero.mp hk).symm⟩
    let R := diagOp b (fun k ↦ (r - μ k)⁻¹)
    have hshift : ∀ k : ι, (algebraMap ℝ (V →L[ℝ] V) r - T) (b k) = (r - μ k) • b k := fun k ↦ by
      rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, hT k, sub_smul]
    refine isUnit_iff_exists.mpr ⟨R, ?_, ?_⟩
    · ext v
      have hprod : ∀ k : ι, ((algebraMap ℝ (V →L[ℝ] V) r - T) * R) (b k) = b k := fun k ↦ by
        rw [mul_apply_eq_comp, diagOp_apply_basis, map_smul, hshift k, smul_smul,
          inv_mul_cancel₀ (hne k), one_smul]
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]; simp_rw [map_smul, hprod, one_apply_eq_self]; exact b.sum_repr' v
    · ext v
      have hprod : ∀ k : ι, (R * (algebraMap ℝ (V →L[ℝ] V) r - T)) (b k) = b k := fun k ↦ by
        rw [mul_apply_eq_comp, hshift k, map_smul, diagOp_apply_basis, smul_smul,
          mul_inv_cancel₀ (hne k), one_smul]
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]; simp_rw [map_smul, hprod, one_apply_eq_self]; exact b.sum_repr' v
  · rintro ⟨u, hu⟩ ⟨k, rfl⟩
    have hzero : (algebraMap ℝ (V →L[ℝ] V) (μ k) - T) (b k) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, hT k, sub_self]
    have hbk : b k = 0 := by
      calc b k = (↑u⁻¹ * (algebraMap ℝ (V →L[ℝ] V) (μ k) - T)) (b k) := by
            rw [← hu, Units.inv_mul]; rfl
        _ = (↑u⁻¹ : V →L[ℝ] V) ((algebraMap ℝ (V →L[ℝ] V) (μ k) - T) (b k)) := rfl
        _ = 0 := by rw [hzero, map_zero]
    exact b.orthonormal.ne_zero k hbk
private lemma sSup_abs_spectrum_eq_sup_of_diag [Nonempty ι] (b : OrthonormalBasis ι ℝ V)
    {T : V →L[ℝ] V} {μ : ι → ℝ} (hT : ∀ k, T (b k) = μ k • b k) :
    sSup ((|·|) '' spectrum ℝ T) = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |μ k|) := by
  rw [spectrum_eq_range_of_diag b hT, Finset.sup'_eq_csSup_image]
  congr 1; ext x; simp [Set.mem_image, Set.mem_range]
end DiagonalHelpers

section SpectralScalars

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Smallest eigenvalue `inf'_k σ k` of a finite mode tuple `σ : ι → ℝ`. -/
def sigmaMin (σ : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty σ
theorem sigmaMin_def (σ : ι → ℝ) : sigmaMin σ = Finset.univ.inf' Finset.univ_nonempty σ := by rfl

/-- Largest eigenvalue `sup'_k σ k` of a finite mode tuple `σ : ι → ℝ`. -/
def sigmaMax (σ : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty σ
theorem sigmaMax_def (σ : ι → ℝ) : sigmaMax σ = Finset.univ.sup' Finset.univ_nonempty σ := by rfl

/-- Lower threshold `α_min = (1 / 2) max_k max(0, σ_P k - σ_F k)` of the contractive band. -/
def alphaMin (σ_F σ_P : ι → ℝ) : ℝ :=
  (1 / 2) * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ max 0 (σ_P k - σ_F k))
theorem alphaMin_def (σ_F σ_P : ι → ℝ) :
    alphaMin σ_F σ_P =
      (1 / 2) * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ max 0 (σ_P k - σ_F k)) := by rfl

/-- Closed-form geometric-mean Robin impedance `α⋆ = √(sigmaMin σ_F * sigmaMax σ_P)`. -/
def alphaStar (σ_F σ_P : ι → ℝ) : ℝ := Real.sqrt (sigmaMin σ_F * sigmaMax σ_P)
theorem alphaStar_def (σ_F σ_P : ι → ℝ) :
    alphaStar σ_F σ_P = Real.sqrt (sigmaMin σ_F * sigmaMax σ_P) := by rfl

/-- Spectral conditioning ratio `κ = sigmaMax σ_P / sigmaMin σ_F`. -/
def spectralCondRatio (σ_F σ_P : ι → ℝ) : ℝ := sigmaMax σ_P / sigmaMin σ_F
theorem spectralCondRatio_def (σ_F σ_P : ι → ℝ) :
    spectralCondRatio σ_F σ_P = sigmaMax σ_P / sigmaMin σ_F := by rfl

/-- The contractive-band threshold `alphaMin σ_F σ_P` is always nonnegative. -/
theorem alphaMin_nonneg (σ_F σ_P : ι → ℝ) : 0 ≤ alphaMin σ_F σ_P := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hsup := (le_max_left 0 _).trans
    (Finset.le_sup' (f := fun k ↦ max 0 (σ_P k - σ_F k)) (Finset.mem_univ k₀))
  rw [alphaMin_def]; positivity

/-- For any mode spectra `σ_F, σ_P`, the contractive band `(alphaMin σ_F σ_P, ∞)` is nonempty. -/
theorem nonempty_Ioi_alphaMin (σ_F σ_P : ι → ℝ) : (Set.Ioi (alphaMin σ_F σ_P)).Nonempty :=
  ⟨alphaMin σ_F σ_P + 1, by simp⟩

/-- Positivity of `sigmaMin σ` when every mode `σ k` is positive. -/
theorem sigmaMin_pos {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) : 0 < sigmaMin σ := by
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hσ k

/-- Positivity of `sigmaMax σ` when every mode `σ k` is positive. -/
theorem sigmaMax_pos {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) : 0 < sigmaMax σ := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›; exact (hσ k₀).trans_le (Finset.le_sup' σ (Finset.mem_univ k₀))

/-- Every mode eigenvalue is bounded below by `sigmaMin σ`. -/
theorem sigmaMin_le (σ : ι → ℝ) (k : ι) : sigmaMin σ ≤ σ k := by
  exact Finset.inf'_le σ (Finset.mem_univ k)

/-- Every mode eigenvalue is bounded above by `sigmaMax σ`. -/
theorem le_sigmaMax (σ : ι → ℝ) (k : ι) : σ k ≤ sigmaMax σ := by
  exact Finset.le_sup' σ (Finset.mem_univ k)

/-- `sigmaMin σ ≤ sigmaMax σ` on any nonempty finite index type. -/
theorem sigmaMin_le_sigmaMax (σ : ι → ℝ) : sigmaMin σ ≤ sigmaMax σ := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›; exact (sigmaMin_le σ k₀).trans (le_sigmaMax σ k₀)

/-- Strict positivity of `alphaStar σ_F σ_P` when both mode tuples are strictly positive. -/
theorem alphaStar_pos_of_pos {σ_F σ_P : ι → ℝ}
    (hF : ∀ k, 0 < σ_F k) (hP : ∀ k, 0 < σ_P k) : 0 < alphaStar σ_F σ_P := by
  exact Real.sqrt_pos.mpr (mul_pos (sigmaMin_pos hF) (sigmaMax_pos hP))

/-- Symmetry of `alphaStar` when `σ_F` and `σ_P` share the same extremal bounds. -/
theorem alphaStar_comm_of_minmax_eq {σ_F σ_P : ι → ℝ}
    (hmin : sigmaMin σ_F = sigmaMin σ_P) (hmax : sigmaMax σ_F = sigmaMax σ_P) :
    alphaStar σ_F σ_P = alphaStar σ_P σ_F := by rw [alphaStar_def, alphaStar_def, hmin, hmax]
end SpectralScalars

section SharedEigenbasis

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Simultaneous positive diagonalization of `S_F` and `S_P` on a shared orthonormal basis `b`. -/
def HasSharedPosEigenbasis (b : OrthonormalBasis ι ℝ V) (S_F S_P : V →L[ℝ] V)
    (σ_F σ_P : ι → ℝ) : Prop :=
  (∀ k, 0 < σ_F k) ∧ (∀ k, 0 < σ_P k) ∧
    (∀ k, S_F (b k) = σ_F k • b k) ∧ (∀ k, S_P (b k) = σ_P k • b k)
theorem hasSharedPosEigenbasis_def (b : OrthonormalBasis ι ℝ V) (S_F S_P : V →L[ℝ] V)
    (σ_F σ_P : ι → ℝ) :
    HasSharedPosEigenbasis b S_F S_P σ_F σ_P =
      ((∀ k, 0 < σ_F k) ∧ (∀ k, 0 < σ_P k) ∧
        (∀ k, S_F (b k) = σ_F k • b k) ∧ (∀ k, S_P (b k) = σ_P k • b k)) := by rfl
@[simp, grind =]
theorem hasSharedPosEigenbasis_iff (b : OrthonormalBasis ι ℝ V) (S_F S_P : V →L[ℝ] V)
    (σ_F σ_P : ι → ℝ) :
    HasSharedPosEigenbasis b S_F S_P σ_F σ_P ↔
      (∀ k, 0 < σ_F k) ∧ (∀ k, 0 < σ_P k) ∧
        (∀ k, S_F (b k) = σ_F k • b k) ∧ (∀ k, S_P (b k) = σ_P k • b k) := by rfl

/-- Canonical instantiation of `HasSharedPosEigenbasis` from positive eigenvalue tuples. -/
theorem hasSharedPosEigenbasis_diagOp (b : OrthonormalBasis ι ℝ V) {σ_F σ_P : ι → ℝ}
    (hF : ∀ k, 0 < σ_F k) (hP : ∀ k, 0 < σ_P k) :
    HasSharedPosEigenbasis b (diagOp b σ_F) (diagOp b σ_P) σ_F σ_P :=
  ⟨hF, hP, diagOp_apply_basis b σ_F, diagOp_apply_basis b σ_P⟩

namespace HasSharedPosEigenbasis

variable {b : OrthonormalBasis ι ℝ V} {S_F S_P : V →L[ℝ] V} {σ_F σ_P : ι → ℝ}

/-- Positivity of `σ_F k`. -/
theorem sigma_F_pos (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) (k : ι) : 0 < σ_F k := h.1 k

/-- Positivity of `σ_P k`. -/
theorem sigma_P_pos (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) (k : ι) : 0 < σ_P k := h.2.1 k

/-- Eigenvalue action `S_F (b k) = σ_F k • b k`. -/
theorem apply_F (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) (k : ι) :
    S_F (b k) = σ_F k • b k := h.2.2.1 k

/-- Eigenvalue action `S_P (b k) = σ_P k • b k`. -/
theorem apply_P (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) (k : ι) :
    S_P (b k) = σ_P k • b k := h.2.2.2 k

/-- Role-swap symmetry under exchanging `(S_F, σ_F)` and `(S_P, σ_P)`. -/
theorem symm (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    HasSharedPosEigenbasis b S_P S_F σ_P σ_F :=
  ⟨h.sigma_P_pos, h.sigma_F_pos, h.apply_P, h.apply_F⟩

/-- Symmetry `⟪S_F u, v⟫_ℝ = ⟪u, S_F v⟫_ℝ` of `S_F` under `HasSharedPosEigenbasis`. -/
theorem isSymmetric_F (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    S_F.toLinearMap.IsSymmetric := fun u v ↦ by
  change ⟪S_F u, v⟫_ℝ = ⟪u, S_F v⟫_ℝ
  rw [real_inner_comm (S_F v) u, inner_apply_eq_sum_of_diag b h.apply_F u v,
    inner_apply_eq_sum_of_diag b h.apply_F v u]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry `⟪S_P u, v⟫_ℝ = ⟪u, S_P v⟫_ℝ` of `S_P` under `HasSharedPosEigenbasis`. -/
theorem isSymmetric_P (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    S_P.toLinearMap.IsSymmetric := h.symm.isSymmetric_F

/-- Self-adjointness of `S_F` on a complete real Hilbert space under `HasSharedPosEigenbasis`. -/
theorem isSelfAdjoint_F [CompleteSpace V] (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    IsSelfAdjoint S_F := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr h.isSymmetric_F

/-- Self-adjointness of `S_P` on a complete real Hilbert space under `HasSharedPosEigenbasis`. -/
theorem isSelfAdjoint_P [CompleteSpace V] (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    IsSelfAdjoint S_P := h.symm.isSelfAdjoint_F

/-- Operators sharing an orthonormal eigenbasis commute: `S_F.comp S_P = S_P.comp S_F`. -/
theorem comm (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) : S_F.comp S_P = S_P.comp S_F := by
  ext v; conv_lhs => rw [← b.sum_repr' v]
  conv_rhs => rw [← b.sum_repr' v]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [map_smul, ContinuousLinearMap.comp_apply, h.apply_P k, h.apply_F k, smul_smul,
      mul_comm]

/-- Under `HasSharedPosEigenbasis`, `S_F` is coercive with constant `inf'_k σ_F k`. -/
theorem isCoerciveOp_F [Nonempty ι] (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    IsCoerciveOp S_F (Finset.univ.inf' Finset.univ_nonempty σ_F) := by
  refine ⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ h.sigma_F_pos k, fun v ↦ ?_⟩
  rw [inner_apply_eq_sum_of_diag b h.apply_F v v, ← b.sum_sq_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc Finset.univ.inf' Finset.univ_nonempty σ_F * ⟪b k, v⟫_ℝ ^ 2
      ≤ σ_F k * ⟪b k, v⟫_ℝ ^ 2 :=
        mul_le_mul_of_nonneg_right (Finset.inf'_le σ_F (Finset.mem_univ k)) (sq_nonneg _)
    _ = σ_F k * ⟪b k, v⟫_ℝ * ⟪b k, v⟫_ℝ := by ring

/-- Under `HasSharedPosEigenbasis`, `S_P` is coercive with constant `inf'_k σ_P k`. -/
theorem isCoerciveOp_P [Nonempty ι] (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    IsCoerciveOp S_P (Finset.univ.inf' Finset.univ_nonempty σ_P) := h.symm.isCoerciveOp_F

/-- Positivity of `alphaStar σ_F σ_P` under `HasSharedPosEigenbasis`. -/
theorem alphaStar_pos [Nonempty ι] (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    0 < alphaStar σ_F σ_P := alphaStar_pos_of_pos h.sigma_F_pos h.sigma_P_pos

/-- Exact shifted Robin resolvent norm `‖(α I + S_F)⁻¹‖ = 1 / (α + inf'_k σ_F k)`. -/
theorem norm_robinInv_eq [CompleteSpace V] [Nonempty ι]
    (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) {α : ℝ} (hα : 0 ≤ α) :
    ‖robinInv S_F h.isCoerciveOp_F hα‖ =
      1 / (α + Finset.univ.inf' Finset.univ_nonempty σ_F) := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty σ_F
  refine Papers.arxiv_2606_14181.norm_robinInv_eq S_F h.isCoerciveOp_F hα
    (b.orthonormal.ne_zero k₀) ?_
  rw [hk₀]; exact h.apply_F k₀
end HasSharedPosEigenbasis
end SharedEigenbasis

section DNAndRNTheorems

variable {ι V : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

namespace HasSharedPosEigenbasis

section GeneralSpectra

variable {b : OrthonormalBasis ι ℝ V} {S_F S_P : V →L[ℝ] V} {σ_F σ_P : ι → ℝ}

/-- Diagonal action `(coerciveEquiv S_P h.isCoerciveOp_P).symm (b k) = (σ_P k)⁻¹ • b k`. -/
theorem coerciveEquiv_P_symm_apply_basis
    (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) (k : ι) :
    (coerciveEquiv S_P h.isCoerciveOp_P).symm (b k) = (σ_P k)⁻¹ • b k := by
  calc (coerciveEquiv S_P h.isCoerciveOp_P).symm (b k)
      = (coerciveEquiv S_P h.isCoerciveOp_P).symm ((σ_P k)⁻¹ • S_P (b k)) := by
          rw [h.apply_P k, inv_smul_smul₀ (h.sigma_P_pos k).ne']
    _ = (σ_P k)⁻¹ • b k := by rw [map_smul, coerciveEquiv_symm_apply_apply]

/-- Mode-wise eigenvalue action `T_DN (b k) = -(σ_F k / σ_P k) • b k` of the DN error operator. -/
theorem dnErrorOp_apply_basis (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) (k : ι) :
    dnErrorOp S_F (coerciveEquiv S_P h.isCoerciveOp_P) (b k) = -(σ_F k / σ_P k) • b k := by
  rw [dnErrorOp_apply, h.apply_F k, map_smul, h.coerciveEquiv_P_symm_apply_basis k, smul_smul,
    ← div_eq_mul_inv, neg_smul]

/-- Exact real spectrum `spectrum ℝ T_DN = Set.range (fun k ↦ -(σ_F k / σ_P k))`. -/
theorem spectrum_dnErrorOp (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    spectrum ℝ (dnErrorOp S_F (coerciveEquiv S_P h.isCoerciveOp_P)) =
      Set.range (fun k ↦ -(σ_F k / σ_P k)) :=
  spectrum_eq_range_of_diag b fun k ↦ by rw [h.dnErrorOp_apply_basis k, neg_smul]

/-- Exact operator norm `‖T_DN‖ = max_k (σ_F k / σ_P k)` on a shared positive eigenbasis. -/
theorem norm_dnErrorOp (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    ‖dnErrorOp S_F (coerciveEquiv S_P h.isCoerciveOp_P)‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ σ_F k / σ_P k) := by
  rw [opNorm_eq_sup_abs_of_diag b (fun k ↦ by rw [h.dnErrorOp_apply_basis k, neg_smul])]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ by
    rw [abs_neg, abs_of_pos (div_pos (h.sigma_F_pos k) (h.sigma_P_pos k))]

/-- Exact real spectral radius `sSup (|·| '' spectrum ℝ T_DN) = max_k (σ_F k / σ_P k)`. -/
theorem sSup_abs_spectrum_dnErrorOp (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    sSup ((|·|) '' spectrum ℝ (dnErrorOp S_F (coerciveEquiv S_P h.isCoerciveOp_P))) =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ σ_F k / σ_P k) := by
  rw [sSup_abs_spectrum_eq_sup_of_diag b (fun k ↦ by rw [h.dnErrorOp_apply_basis k, neg_smul])]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ by
    rw [abs_neg, abs_of_pos (div_pos (h.sigma_F_pos k) (h.sigma_P_pos k))]

/-- When `max_k (σ_F k / σ_P k) < 1`, DN error iterates `‖T_DN^m e₀‖` converge to `0` for every
initial error `e₀ : V`. -/
theorem tendsto_dnErrorOp_pow_zero (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    (hcontr : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ σ_F k / σ_P k) < 1) (e₀ : V) :
    Filter.Tendsto
      (fun m ↦ ‖((dnErrorOp S_F (coerciveEquiv S_P h.isCoerciveOp_P)) ^ m) e₀‖)
      Filter.atTop (nhds 0) :=
  tendsto_pow_apply_zero_of_norm_lt_one (by rwa [h.norm_dnErrorOp]) e₀

/-- Mode-wise DN divergence: any `e₀` with `⟪b k, e₀⟫_ℝ ≠ 0` on a mode with `1 < σ_F k / σ_P k`
satisfies `‖T_DN^m e₀‖ → ∞`. -/
theorem tendsto_dnErrorOp_pow_atTop_of_inner_ne_zero
    (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) {k : ι}
    (hk : 1 < σ_F k / σ_P k) {e₀ : V} (he₀ : ⟪b k, e₀⟫_ℝ ≠ 0) :
    Filter.Tendsto
      (fun m ↦ ‖((dnErrorOp S_F (coerciveEquiv S_P h.isCoerciveOp_P)) ^ m) e₀‖)
      Filter.atTop Filter.atTop := by
  let T := dnErrorOp S_F (coerciveEquiv S_P h.isCoerciveOp_P)
  have hdiag : ∀ j, T (b j) = (-(σ_F j / σ_P j)) • b j := fun j ↦ by
    rw [h.dnErrorOp_apply_basis j, neg_smul]
  have hproj : ∀ m : ℕ, ⟪b k, (T ^ m) e₀⟫_ℝ = (-(σ_F k / σ_P k)) ^ m * ⟪b k, e₀⟫_ℝ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [clm_pow_succ_apply, inner_basis_apply_of_diag b hdiag k, ih, pow_succ', mul_assoc]
  have hlower : ∀ m : ℕ, (σ_F k / σ_P k) ^ m * |⟪b k, e₀⟫_ℝ| ≤ ‖(T ^ m) e₀‖ := fun m ↦ by
    calc (σ_F k / σ_P k) ^ m * |⟪b k, e₀⟫_ℝ|
        = |⟪b k, (T ^ m) e₀⟫_ℝ| := by
            rw [hproj m, abs_mul, abs_pow, abs_neg,
              abs_of_pos (div_pos (h.sigma_F_pos k) (h.sigma_P_pos k))]
      _ ≤ ‖b k‖ * ‖(T ^ m) e₀‖ := abs_real_inner_le_norm _ _
      _ = ‖(T ^ m) e₀‖ := by rw [b.norm_eq_one k, one_mul]
  exact Filter.tendsto_atTop_mono hlower
    ((tendsto_pow_atTop_atTop_of_one_lt hk).atTop_mul_const (abs_pos.mpr he₀))

/-- DN divergence diagnosis: whenever `1 < max_k (σ_F k / σ_P k)`, there exists `e₀ : V` such that
`‖T_DN^m e₀‖ → ∞`. -/
theorem exists_tendsto_dnErrorOp_pow_atTop (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    (hdiv : 1 < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ σ_F k / σ_P k)) :
    ∃ e₀ : V, Filter.Tendsto
      (fun m ↦ ‖((dnErrorOp S_F (coerciveEquiv S_P h.isCoerciveOp_P)) ^ m) e₀‖)
      Filter.atTop Filter.atTop := by
  obtain ⟨k, -, hk⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hdiv
  exact ⟨b k, h.tendsto_dnErrorOp_pow_atTop_of_inner_ne_zero hk
    (by rw [b.inner_eq_one k]; exact one_ne_zero)⟩

/-- Under `HasSharedPosEigenbasis`, `rnLeftErrorOp` and `rnErrorOp` coincide for all `α ≥ 0`. -/
theorem rnLeftErrorOp_eq_rnErrorOp (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {α : ℝ} (hα : 0 ≤ α) :
    rnLeftErrorOp S_F h.isCoerciveOp_F S_P α hα = rnErrorOp S_F h.isCoerciveOp_F S_P α hα :=
  rnLeftErrorOp_eq_rnErrorOp_of_comm S_F h.isCoerciveOp_F S_P α hα h.comm

/-- Diagonal action `(α I + S_F)⁻¹ (b k) = (α + σ_F k)⁻¹ • b k` on the shared eigenbasis. -/
theorem robinInv_apply_basis (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {α : ℝ} (hα : 0 ≤ α) (k : ι) :
    robinInv S_F h.isCoerciveOp_F hα (b k) = (α + σ_F k)⁻¹ • b k := by
  have hden : α + σ_F k ≠ 0 := by linarith [h.sigma_F_pos k]
  have hrob : robinOp S_F α (b k) = (α + σ_F k) • b k := by
    rw [robinOp_apply, h.apply_F k, add_smul]
  calc robinInv S_F h.isCoerciveOp_F hα (b k)
      = robinInv S_F h.isCoerciveOp_F hα ((α + σ_F k)⁻¹ • robinOp S_F α (b k)) := by
          rw [hrob, inv_smul_smul₀ hden]
    _ = (α + σ_F k)⁻¹ • b k := by rw [map_smul, robinInv_robinOp_apply]

/-- Mode-wise eigenvalue action `T_RN(α) (b k) = ((α - σ_P k) / (α + σ_F k)) • b k`. -/
theorem rnErrorOp_apply_basis (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {α : ℝ} (hα : 0 ≤ α) (k : ι) :
    rnErrorOp S_F h.isCoerciveOp_F S_P α hα (b k) = ((α - σ_P k) / (α + σ_F k)) • b k := by
  rw [rnErrorOp_def, ContinuousLinearMap.comp_apply, h.robinInv_apply_basis hα k, map_smul,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply, h.apply_P k, ← sub_smul, smul_smul,
    inv_mul_eq_div]

/-- Exact real spectrum `spectrum ℝ (T_RN(α)) = Set.range (fun k ↦ (α - σ_P k) / (α + σ_F k))`. -/
theorem spectrum_rnErrorOp (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) {α : ℝ} (hα : 0 ≤ α) :
    spectrum ℝ (rnErrorOp S_F h.isCoerciveOp_F S_P α hα) =
      Set.range (fun k ↦ (α - σ_P k) / (α + σ_F k)) :=
  spectrum_eq_range_of_diag b (h.rnErrorOp_apply_basis hα)

/-- Exact RN operator norm `‖T_RN(α)‖ = max_k (|α - σ_P k| / (α + σ_F k))`. -/
theorem norm_rnErrorOp (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) {α : ℝ} (hα : 0 ≤ α) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P α hα‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |α - σ_P k| / (α + σ_F k)) := by
  rw [opNorm_eq_sup_abs_of_diag b (h.rnErrorOp_apply_basis hα)]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
  have hden : 0 < α + σ_F k := by linarith [h.sigma_F_pos k]
  rw [abs_div, abs_of_pos hden]

/-- Exact real spectral radius `sSup (|·| '' spectrum ℝ (T_RN(α)))`, coinciding with `‖T_RN(α)‖`. -/
theorem sSup_abs_spectrum_rnErrorOp (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {α : ℝ} (hα : 0 ≤ α) :
    sSup ((|·|) '' spectrum ℝ (rnErrorOp S_F h.isCoerciveOp_F S_P α hα)) =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |α - σ_P k| / (α + σ_F k)) := by
  rw [sSup_abs_spectrum_eq_sup_of_diag b (h.rnErrorOp_apply_basis hα)]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
  have hden : 0 < α + σ_F k := by linarith [h.sigma_F_pos k]
  rw [abs_div, abs_of_pos hden]

/-- Mode-wise strict contraction characterization for `α > 0`:
`‖T_RN(α)‖ < 1 ↔ ∀ k, σ_P k - σ_F k < 2 * α`. -/
theorem norm_rnErrorOp_lt_one_iff_forall (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {α : ℝ} (hα : 0 < α) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P α hα.le‖ < 1 ↔ ∀ k, σ_P k - σ_F k < 2 * α := by
  rw [h.norm_rnErrorOp hα.le, Finset.sup'_lt_iff]
  refine ⟨fun hall k ↦ ?_, fun hall k _ ↦ ?_⟩
  · have hk := hall k (Finset.mem_univ k)
    rw [div_lt_one (by linarith [h.sigma_F_pos k]), abs_lt] at hk; linarith [hk.1]
  · rw [div_lt_one (by linarith [h.sigma_F_pos k]), abs_lt]
    exact ⟨by linarith [hall k], by linarith [h.sigma_F_pos k, h.sigma_P_pos k]⟩

/-- Contractive-band characterization: for every `α > 0`, `‖T_RN(α)‖ < 1 ↔ alphaMin σ_F σ_P < α`. -/
theorem norm_rnErrorOp_lt_one_iff (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {α : ℝ} (hα : 0 < α) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P α hα.le‖ < 1 ↔ alphaMin σ_F σ_P < α := by
  rw [h.norm_rnErrorOp_lt_one_iff_forall hα, alphaMin_def]
  have hhalf : (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ max 0 (σ_P k - σ_F k)) < α ↔
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ max 0 (σ_P k - σ_F k)) < 2 * α :=
    ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩
  rw [hhalf, Finset.sup'_lt_iff]
  exact ⟨fun hall k _ ↦ max_lt (by linarith) (hall k),
    fun hall k ↦ (max_lt_iff.mp (hall k (Finset.mem_univ k))).2⟩

/-- Geometric convergence `‖T_RN(α)^m e₀‖ → 0` for every `α` in `(alphaMin σ_F σ_P, ∞)`. -/
theorem tendsto_rnErrorOp_pow_zero (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {α : ℝ} (hband : alphaMin σ_F σ_P < α) (e₀ : V) :
    Filter.Tendsto
      (fun m ↦ ‖((rnErrorOp S_F h.isCoerciveOp_F S_P α
        ((alphaMin_nonneg σ_F σ_P).trans_lt hband).le) ^ m) e₀‖)
      Filter.atTop (nhds 0) :=
  tendsto_pow_apply_zero_of_norm_lt_one
    ((h.norm_rnErrorOp_lt_one_iff ((alphaMin_nonneg σ_F σ_P).trans_lt hband)).mpr hband) e₀

/-- Sharp necessary and sufficient condition for `α⋆` to lie in the contractive band for general
(possibly mismatched) positive spectra: `‖T_RN(α⋆)‖ < 1 ↔ alphaMin σ_F σ_P < alphaStar σ_F σ_P`. -/
theorem norm_rnErrorOp_alphaStar_lt_one_iff (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le‖ < 1 ↔
      alphaMin σ_F σ_P < alphaStar σ_F σ_P := h.norm_rnErrorOp_lt_one_iff h.alphaStar_pos

/-- Mode-wise necessary and sufficient condition for `α⋆` to be contractive:
`‖T_RN(α⋆)‖ < 1 ↔ ∀ k, σ_P k - σ_F k < 2 * alphaStar σ_F σ_P`. -/
theorem norm_rnErrorOp_alphaStar_lt_one_iff_forall (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le‖ < 1 ↔
      ∀ k, σ_P k - σ_F k < 2 * alphaStar σ_F σ_P :=
  h.norm_rnErrorOp_lt_one_iff_forall h.alphaStar_pos

/-- Sufficient condition for `α⋆` to be contractive under mismatched spectra: in the FEM-dominant
regime `∀ k, σ_P k ≤ σ_F k`, `‖T_RN(α⋆)‖ < 1` holds unconditionally. -/
theorem norm_rnErrorOp_alphaStar_lt_one_of_le (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    (hdom : ∀ k, σ_P k ≤ σ_F k) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le‖ < 1 := by
  rw [h.norm_rnErrorOp_alphaStar_lt_one_iff_forall]
  exact fun k ↦ by linarith [hdom k, h.alphaStar_pos]

/-- Sufficient condition for `α⋆` to be contractive under mismatched spectra: whenever
`sigmaMax σ_P < 4 * sigmaMin σ_F`, `‖T_RN(α⋆)‖ < 1` holds unconditionally. -/
theorem norm_rnErrorOp_alphaStar_lt_one_of_sigmaMax_lt
    (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    (hbound : sigmaMax σ_P < 4 * sigmaMin σ_F) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le‖ < 1 := by
  rw [h.norm_rnErrorOp_alphaStar_lt_one_iff_forall]; intro k
  let m := sigmaMin σ_F; let M := sigmaMax σ_P
  have hm : 0 < m := sigmaMin_pos h.sigma_F_pos
  have hM : 0 < M := sigmaMax_pos h.sigma_P_pos
  have hk_le : σ_P k - σ_F k ≤ M - m := sub_le_sub (le_sigmaMax σ_P k) (sigmaMin_le σ_F k)
  rcases le_or_gt M m with hMm | hmM
  · linarith [h.alphaStar_pos]
  · have hsq_a : (2 * alphaStar σ_F σ_P) ^ 2 = 4 * m * M := by
      rw [mul_pow, alphaStar_def, Real.sq_sqrt (mul_nonneg hm.le hM.le)]; ring
    have hsq_lt : (M - m) ^ 2 < (2 * alphaStar σ_F σ_P) ^ 2 := by
      rw [hsq_a]
      have : (M - m) ^ 2 - 4 * m * M = M * (M - 4 * m) - m * (2 * M - m) := by ring
      nlinarith
    nlinarith [h.alphaStar_pos]
end GeneralSpectra

section AlignedMinimax

variable {b : OrthonormalBasis ι ℝ V} {S_F S_P : V →L[ℝ] V} {σ : ι → ℝ}
private lemma aligned_mode_le_max_endpoints {m s n α : ℝ}
    (hm : 0 < m) (hms : m ≤ s) (hsn : s ≤ n) (hα : 0 < α) :
    |α - s| / (α + s) ≤ max (|α - m| / (α + m)) (|α - n| / (α + n)) := by
  rcases le_total s α with hsα | hαs
  · refine le_trans ?_ (le_max_left _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr hsα), abs_of_nonneg (sub_nonneg.mpr (hms.trans hsα)),
      div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonpos (sub_nonpos.mpr hαs), abs_of_nonpos (sub_nonpos.mpr (hαs.trans hsn)),
      neg_sub, neg_sub, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- In the spectrally aligned case (`σ_F = σ_P = σ`), `‖T_RN(α)‖` equals the two-endpoint maximum
`max (|α - sigmaMin σ| / (α + sigmaMin σ)) (|α - sigmaMax σ| / (α + sigmaMax σ))`. -/
theorem norm_rnErrorOp_aligned_eq_max (h : HasSharedPosEigenbasis b S_F S_P σ σ)
    {α : ℝ} (hα : 0 < α) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P α hα.le‖ =
      max (|α - sigmaMin σ| / (α + sigmaMin σ)) (|α - sigmaMax σ| / (α + sigmaMax σ)) := by
  rw [h.norm_rnErrorOp hα.le]
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ aligned_mode_le_max_endpoints
    (sigmaMin_pos h.sigma_F_pos) (sigmaMin_le σ k) (le_sigmaMax σ k) hα) ?_
  obtain ⟨k_min, -, hk_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty σ
  obtain ⟨k_max, -, hk_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty σ
  refine max_le ?_ ?_
  · rw [sigmaMin_def, hk_min]
    exact Finset.le_sup' (f := fun k ↦ |α - σ k| / (α + σ k)) (Finset.mem_univ k_min)
  · rw [sigmaMax_def, hk_max]
    exact Finset.le_sup' (f := fun k ↦ |α - σ k| / (α + σ k)) (Finset.mem_univ k_max)

/-- Closed-form equioscillation rate `‖T_RN(α⋆)‖ = (√κ - 1) / (√κ + 1)` at
`α⋆ = √(sigmaMin σ * sigmaMax σ)` in the spectrally aligned case `σ_F = σ_P = σ`, where
`κ = spectralCondRatio σ σ`. -/
theorem norm_rnErrorOp_alphaStar_aligned (h : HasSharedPosEigenbasis b S_F S_P σ σ) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ σ) h.alphaStar_pos.le‖ =
      (Real.sqrt (spectralCondRatio σ σ) - 1) / (Real.sqrt (spectralCondRatio σ σ) + 1) := by
  let m := sigmaMin σ; let n := sigmaMax σ; let a := alphaStar σ σ
  let r := Real.sqrt (spectralCondRatio σ σ)
  have hm : 0 < m := sigmaMin_pos h.sigma_F_pos; have hn : 0 < n := sigmaMax_pos h.sigma_F_pos
  have hmn : m ≤ n := sigmaMin_le_sigmaMax σ; have ha : 0 < a := h.alphaStar_pos
  have hr : 0 < r := Real.sqrt_pos.mpr (by rw [spectralCondRatio_def]; exact div_pos hn hm)
  have ha_sq : a ^ 2 = m * n := by
    dsimp [a]; rw [alphaStar_def]; exact Real.sq_sqrt (mul_nonneg hm.le hn.le)
  have hr_sq : r ^ 2 * m = n := by
    dsimp [r]; rw [spectralCondRatio_def, Real.sq_sqrt (div_nonneg hn.le hm.le),
      div_mul_cancel₀ _ hm.ne']
  have hamr : a = m * r := by
    rcases mul_eq_zero.mp (show (a - m * r) * (a + m * r) = 0 by nlinarith) with h0 | h0
    · linarith
    · exfalso; nlinarith
  have hm_le_a : m ≤ a := by nlinarith
  have ha_le_n : a ≤ n := by nlinarith
  have hleft : |a - m| / (a + m) = (r - 1) / (r + 1) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hm_le_a), div_eq_div_iff (by linarith) (by linarith), hamr]
    ring
  have hright : |a - n| / (a + n) = (r - 1) / (r + 1) := by
    rw [abs_of_nonpos (sub_nonpos.mpr ha_le_n), neg_sub,
      div_eq_div_iff (by linarith) (by linarith), ← hr_sq, hamr]; ring
  rw [h.norm_rnErrorOp_aligned_eq_max ha]
  change max (|a - m| / (a + m)) (|a - n| / (a + n)) = (r - 1) / (r + 1)
  rw [hleft, hright, max_self]

/-- In the spectrally aligned case `σ_F = σ_P = σ`, `‖T_RN(α⋆)‖ < 1`. -/
theorem norm_rnErrorOp_alphaStar_aligned_lt_one (h : HasSharedPosEigenbasis b S_F S_P σ σ) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ σ) h.alphaStar_pos.le‖ < 1 := by
  rw [h.norm_rnErrorOp_alphaStar_aligned,
    div_lt_one (by linarith [Real.sqrt_nonneg (spectralCondRatio σ σ)])]
  linarith

/-- Strict global minimax optimality of `α⋆ = √(sigmaMin σ * sigmaMax σ)` in the spectrally
aligned case: for every `α > 0` with `α ≠ α⋆`, `‖T_RN(α⋆)‖ < ‖T_RN(α)‖`. -/
theorem norm_rnErrorOp_alphaStar_lt_of_ne (h : HasSharedPosEigenbasis b S_F S_P σ σ)
    {α : ℝ} (hα : 0 < α) (hne : α ≠ alphaStar σ σ) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ σ) h.alphaStar_pos.le‖ <
      ‖rnErrorOp S_F h.isCoerciveOp_F S_P α hα.le‖ := by
  let m := sigmaMin σ; let n := sigmaMax σ; let a := alphaStar σ σ
  have hm : 0 < m := sigmaMin_pos h.sigma_F_pos; have hn : 0 < n := sigmaMax_pos h.sigma_F_pos
  have hmn : m ≤ n := sigmaMin_le_sigmaMax σ; have ha_pos : 0 < a := h.alphaStar_pos
  have ha_sq : a ^ 2 = m * n := by
    dsimp [a]; rw [alphaStar_def]; exact Real.sq_sqrt (mul_nonneg hm.le hn.le)
  have hm_le_a : m ≤ a := by nlinarith
  have ha_le_n : a ≤ n := by nlinarith
  have hequi : |a - m| / (a + m) = |a - n| / (a + n) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hm_le_a), abs_of_nonpos (sub_nonpos.mpr ha_le_n), neg_sub,
      div_eq_div_iff (by linarith) (by linarith)]; nlinarith
  rw [h.norm_rnErrorOp_aligned_eq_max ha_pos, h.norm_rnErrorOp_aligned_eq_max hα]
  change max (|a - m| / (a + m)) (|a - n| / (a + n)) < max (|α - m| / (α + m)) (|α - n| / (α + n))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [← hequi, max_self, hequi]
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    rw [abs_of_nonpos (sub_nonpos.mpr ha_le_n),
      abs_of_nonpos (sub_nonpos.mpr (hlt.le.trans ha_le_n)), neg_sub, neg_sub,
      div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [hequi, max_self, ← hequi]
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr hm_le_a),
      abs_of_nonneg (sub_nonneg.mpr (hm_le_a.trans hgt.le)),
      div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Global minimax optimality of `α⋆ = √(sigmaMin σ * sigmaMax σ)` over all `α > 0` in the
spectrally aligned case: `‖T_RN(α⋆)‖ ≤ ‖T_RN(α)‖`. -/
theorem norm_rnErrorOp_alphaStar_le (h : HasSharedPosEigenbasis b S_F S_P σ σ)
    {α : ℝ} (hα : 0 < α) :
    ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ σ) h.alphaStar_pos.le‖ ≤
      ‖rnErrorOp S_F h.isCoerciveOp_F S_P α hα.le‖ := by
  rcases eq_or_ne α (alphaStar σ σ) with rfl | hne
  · exact le_rfl
  · exact (h.norm_rnErrorOp_alphaStar_lt_of_ne hα hne).le
end AlignedMinimax
end HasSharedPosEigenbasis
end DNAndRNTheorems

section MismatchedSpectraExamples

private lemma fin2_sup_eq_max (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]
private lemma fin2_inf_eq_min (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

/-- Concrete 2-mode Hilbert-space counterexample on `EuclideanSpace ℝ (Fin 2)` showing that for
mismatched positive Steklov spectra on a shared orthonormal eigenbasis (`σ_F = ![1, 2]`,
`σ_P = ![2, 16]`), the closed-form geometric-mean impedance `α⋆ = √(σ_F^min σ_P^max) = 4` lies
below the contractive threshold `α_min = 7`, giving `‖T_RN(α⋆)‖ = 2 > 1` and divergent RN error
iterates. -/
theorem exists_mismatched_alphaStar_not_contractive :
    ∃ (S_F S_P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (σ_F σ_P : Fin 2 → ℝ)
      (h : HasSharedPosEigenbasis (EuclideanSpace.basisFun (Fin 2) ℝ) S_F S_P σ_F σ_P),
      σ_F = ![1, 2] ∧ σ_P = ![2, 16] ∧
      alphaStar σ_F σ_P = 4 ∧ alphaMin σ_F σ_P = 7 ∧ alphaStar σ_F σ_P ≤ alphaMin σ_F σ_P ∧
      ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le‖ = 2 ∧
      1 < ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le‖ ∧
      Filter.Tendsto
        (fun m ↦ ‖((rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P)
          h.alphaStar_pos.le) ^ m) (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖)
        Filter.atTop Filter.atTop := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let σ_F : Fin 2 → ℝ := ![1, 2]; let σ_P : Fin 2 → ℝ := ![2, 16]
  have hF_pos : ∀ k, 0 < σ_F k := by rw [Fin.forall_fin_two]; norm_num [σ_F]
  have hP_pos : ∀ k, 0 < σ_P k := by rw [Fin.forall_fin_two]; norm_num [σ_P]
  let S_F := diagOp b σ_F; let S_P := diagOp b σ_P
  let h := hasSharedPosEigenbasis_diagOp b hF_pos hP_pos
  have haStar : alphaStar σ_F σ_P = 4 := by
    rw [alphaStar_def, sigmaMin_def, sigmaMax_def, fin2_inf_eq_min, fin2_sup_eq_max]
    have hprod : min (σ_F 0) (σ_F 1) * max (σ_P 0) (σ_P 1) = (4 : ℝ) ^ 2 := by norm_num [σ_F, σ_P]
    rw [hprod, Real.sqrt_sq (by norm_num)]
  have haMin : alphaMin σ_F σ_P = 7 := by
    rw [alphaMin_def, fin2_sup_eq_max]; norm_num [σ_F, σ_P]
  have hnorm :
      ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le‖ = 2 := by
    rw [h.norm_rnErrorOp h.alphaStar_pos.le, fin2_sup_eq_max, haStar]; norm_num [σ_F, σ_P]
  have hdiv : Filter.Tendsto
      (fun m ↦ ‖((rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P)
        h.alphaStar_pos.le) ^ m) (b 1)‖) Filter.atTop Filter.atTop := by
    let T := rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le
    have hT1 : T (b 1) = (-2 : ℝ) • b 1 := by
      have hmode := h.rnErrorOp_apply_basis h.alphaStar_pos.le 1
      change T (b 1) = ((alphaStar σ_F σ_P - σ_P 1) / (alphaStar σ_F σ_P + σ_F 1)) • b 1 at hmode
      rw [hmode, haStar]; congr 1; norm_num [σ_F, σ_P]
    have hpow : (fun m ↦ ‖(T ^ m) (b 1)‖) = (fun m : ℕ ↦ (2 : ℝ) ^ m) := by
      ext m; rw [clm_pow_apply_smul hT1 m, norm_smul, b.norm_eq_one 1, mul_one, Real.norm_eq_abs,
        abs_pow, abs_neg, abs_of_pos (by norm_num)]
    rw [hpow]; exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact ⟨S_F, S_P, σ_F, σ_P, h, rfl, rfl, haStar, haMin, by linarith, hnorm, by linarith, hdiv⟩

/-- Concrete 2-mode witness on `EuclideanSpace ℝ (Fin 2)` showing that even when mismatched
positive spectra (`σ_F = ![1, 2]`, `σ_P = ![1, 4]`) keep `α⋆` strictly inside the contractive band
(`‖T_RN(α⋆)‖ = 1 / 2 < 1`), `α⋆` need not minimize `‖T_RN(α)‖`: choosing `α = 5 / 2 > 0` achieves
a strictly smaller contraction factor `3 / 7 < 1 / 2`. -/
theorem exists_mismatched_alphaStar_contractive_not_optimal :
    ∃ (S_F S_P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (σ_F σ_P : Fin 2 → ℝ)
      (h : HasSharedPosEigenbasis (EuclideanSpace.basisFun (Fin 2) ℝ) S_F S_P σ_F σ_P)
      (α : ℝ) (hα : 0 < α),
      σ_F ≠ σ_P ∧
      ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le‖ < 1 ∧
      ‖rnErrorOp S_F h.isCoerciveOp_F S_P α hα.le‖ <
        ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let σ_F : Fin 2 → ℝ := ![1, 2]; let σ_P : Fin 2 → ℝ := ![1, 4]
  have hF_pos : ∀ k, 0 < σ_F k := by rw [Fin.forall_fin_two]; norm_num [σ_F]
  have hP_pos : ∀ k, 0 < σ_P k := by rw [Fin.forall_fin_two]; norm_num [σ_P]
  let S_F := diagOp b σ_F; let S_P := diagOp b σ_P
  let h := hasSharedPosEigenbasis_diagOp b hF_pos hP_pos
  have hmism : σ_F ≠ σ_P := fun heq ↦ by have h1 := congrFun heq 1; norm_num [σ_F, σ_P] at h1
  have haStar : alphaStar σ_F σ_P = 2 := by
    rw [alphaStar_def, sigmaMin_def, sigmaMax_def, fin2_inf_eq_min, fin2_sup_eq_max]
    have hprod : min (σ_F 0) (σ_F 1) * max (σ_P 0) (σ_P 1) = (2 : ℝ) ^ 2 := by norm_num [σ_F, σ_P]
    rw [hprod, Real.sqrt_sq (by norm_num)]
  have hnorm_star :
      ‖rnErrorOp S_F h.isCoerciveOp_F S_P (alphaStar σ_F σ_P) h.alphaStar_pos.le‖ = 1 / 2 := by
    rw [h.norm_rnErrorOp h.alphaStar_pos.le, fin2_sup_eq_max, haStar]; norm_num [σ_F, σ_P]
  have hα : (0 : ℝ) < 5 / 2 := by norm_num
  have hnorm_alt : ‖rnErrorOp S_F h.isCoerciveOp_F S_P (5 / 2) hα.le‖ = 3 / 7 := by
    rw [h.norm_rnErrorOp hα.le, fin2_sup_eq_max]; norm_num [σ_F, σ_P]
  exact ⟨S_F, S_P, σ_F, σ_P, h, 5 / 2, hα, hmism, by linarith, by linarith⟩
end MismatchedSpectraExamples
end Papers.arxiv_2606_14181
