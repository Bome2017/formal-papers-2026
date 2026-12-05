module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Pantazis, Michelle Chong,
   "Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial
   Distribution Networks", arXiv:2608.11141, https://arxiv.org/abs/2608.11141. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11141.RadialModel
public import PaperLib.LinearAlgebra.Matrix.SmallGain

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Coordinated Virtual Droop Control and Reserve-Aware Feedforward Design

This module formalizes coordinated virtual droop control, forward-invariant virtual state
boxes, preconditioned heterogeneous voltage certificates, inverse-sensitivity diagonalization, and
the reserve-aware affine feedforward synthesis linear program from Pantazis and Chong,
*Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial Distribution
Networks* (`arXiv:2608.11141`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_11141.virtualCommand`,
  `Papers.arxiv_2608_11141.exogenousAggregate`,
  `Papers.arxiv_2608_11141.coordinatedResidual`,
  `Papers.arxiv_2608_11141.voltageOutput_virtualCommand_eq`,
  `Papers.arxiv_2608_11141.mulVec_neg_smul_inv_add`,
  `Papers.arxiv_2608_11141.coordinatedResidual_exact_cancellation`:
  virtual droop command architecture, reshaped closed-loop output representation,
  inverse-sensitivity diagonalization, and exact disturbance cancellation.
* `Papers.arxiv_2608_11141.IsResidualBounded`,
  `Papers.arxiv_2608_11141.effectiveGainMatrix`,
  `Papers.arxiv_2608_11141.HasSubunitGain`,
  `Papers.arxiv_2608_11141.perronRoot_isGreatest_norm_det_sub_eq_zero`:
  uniform residual disturbance bounds, effective loop-gain matrix $A = D |F|$, spectral-radius
  small-gain hypothesis $\varrho(D |F|) < 1$, and eigenvalue characterization of
  `Matrix.perronRoot`.
* `Papers.arxiv_2608_11141.stateBox`,
  `Papers.arxiv_2608_11141.mem_stateBox_of_droop_invariance`,
  `Papers.arxiv_2608_11141.neumannStateBound`,
  `Papers.arxiv_2608_11141.lem_invariance`:
  standalone ODE comparison/compactness forward-invariance engine for virtual droop state boxes,
  Neumann-series admissible radius $r_z = (I - D |F|)^{-1}(|z(0)| + D \tilde\ell)$, and combined
  forward invariance.
* `Papers.arxiv_2608_11141.preconditionedCertificate`,
  `Papers.arxiv_2608_11141.abs_voltage_le_preconditionedCertificate`,
  `Papers.arxiv_2608_11141.inverseSensitivityStateBound`,
  `Papers.arxiv_2608_11141.inverseSensitivityCertificate`,
  `Papers.arxiv_2608_11141.hasSubunitGain_neg_smul_inv`,
  `Papers.arxiv_2608_11141.abs_voltage_le_inverseSensitivityCertificate`,
  `Papers.arxiv_2608_11141.inverseSensitivityCertificate_homogeneous`:
  preconditioned heterogeneous voltage certificates and their inverse-sensitivity specialization
  for $G = -\alpha H^{-1}$.
* `Papers.arxiv_2608_11141.affineFeedforward`,
  `Papers.arxiv_2608_11141.IsFeedforwardLPFeasible`,
  `Papers.arxiv_2608_11141.convex_isFeedforwardLPFeasible`,
  `Papers.arxiv_2608_11141.feedforwardLPObjective`,
  `Papers.arxiv_2608_11141.feedforward_lp_certificates`,
  `Papers.arxiv_2608_11141.isFeedforwardLPFeasible_zero_neumann`,
  `Papers.arxiv_2608_11141.exists_feedforwardLP_nonvacuous_finTwo`:
  affine feeder-head feedforward law, convex feasible set of the reserve-aware synthesis LP,
  closed-loop safety and reserve certificates, constructive Neumann feasibility, and a concrete
  2-bus non-vacuity witness.

## Source correspondence

Corresponds to `arXiv:2608.11141` (`autosam.tex`):
* Section 2 (`Notation`): `perronRoot_isGreatest_norm_det_sub_eq_zero`,
  `hasSubunitGain_iff_forall_det_eq_zero_norm_lt_one`.
* Section 4.1:
  `IsDroopTrajectory`, `virtualCommand`, `exogenousAggregate`, `coordinatedResidual`,
  `voltageOutput_virtualCommand_eq`, `effectiveSensitivity_inv_mul`, `mulVec_inv_mul_add`,
  `mulVec_neg_smul_inv_add`.
* Section 4.1: `IsResidualBounded`, `effectiveGainMatrix`, `HasSubunitGain`,
  `stateBox`, `mem_stateBox_of_droop_invariance`, `neumannStateBound`, `lem_invariance`.
* Section 4.1: `preconditionedCertificate`,
  `abs_voltage_le_preconditionedCertificate`, `inverseSensitivityStateBound`,
  `inverseSensitivityCertificate`, `hasSubunitGain_neg_smul_inv`,
  `abs_voltage_le_inverseSensitivityCertificate`, `inverseSensitivityCertificate_homogeneous`.
* Section 4.2 (`\label{eq:feedforward}`, exact cancellation remark): `affineFeedforward`,
  `IsFeedforwardLPFeasible`, `convex_isFeedforwardLPFeasible`, `feedforwardLPObjective`,
  `feedforward_lp_certificates`, `isFeedforwardLPFeasible_zero_neumann`,
  `coordinatedResidual_exact_cancellation`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2608_11141

/-! ### 1. Virtual coordination architecture and sensitivity reshaping -/

section VirtualCoordination

/-- Virtual coordinated reactive-power command $q_g(t) = G z(t) + \tilde q(t)$. -/
noncomputable def virtualCommand {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (z qTilde : ℝ → Fin N → ℝ) (t : ℝ) : Fin N → ℝ := G *ᵥ z t + qTilde t

theorem virtualCommand_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (z qTilde : ℝ → Fin N → ℝ) :
    virtualCommand G z qTilde = fun t ↦ G *ᵥ z t + qTilde t := rfl

theorem virtualCommand_eq {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (z qTilde : ℝ → Fin N → ℝ)
    (t : ℝ) : virtualCommand G z qTilde t = G *ᵥ z t + qTilde t := rfl

@[simp, grind =]
theorem virtualCommand_apply {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (z qTilde : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) : virtualCommand G z qTilde t i = (G *ᵥ z t) i + qTilde t i := rfl

/-- Aggregate exogenous disturbance $\delta(t) = \phi(t) + y_0(t)\mathbf{1}$. -/
noncomputable def exogenousAggregate {N : ℕ} (φ : ℝ → Fin N → ℝ) (y₀ : ℝ → ℝ) (t : ℝ) :
    Fin N → ℝ := φ t + fun _ ↦ y₀ t

theorem exogenousAggregate_def {N : ℕ} (φ : ℝ → Fin N → ℝ) (y₀ : ℝ → ℝ) :
    exogenousAggregate φ y₀ = fun t ↦ φ t + fun _ ↦ y₀ t := rfl

theorem exogenousAggregate_eq {N : ℕ} (φ : ℝ → Fin N → ℝ) (y₀ : ℝ → ℝ) (t : ℝ) :
    exogenousAggregate φ y₀ t = φ t + fun _ ↦ y₀ t := rfl

@[simp, grind =]
theorem exogenousAggregate_apply {N : ℕ} (φ : ℝ → Fin N → ℝ) (y₀ : ℝ → ℝ) (t : ℝ) (i : Fin N) :
    exogenousAggregate φ y₀ t i = φ t i + y₀ t := rfl

/-- Coordinated residual disturbance $r(t) = H \tilde q(t) + \delta(t)$. -/
noncomputable def coordinatedResidual {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (qTilde δ : ℝ → Fin N → ℝ) (t : ℝ) : Fin N → ℝ := H *ᵥ qTilde t + δ t

theorem coordinatedResidual_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (qTilde δ : ℝ → Fin N → ℝ) :
    coordinatedResidual H qTilde δ = fun t ↦ H *ᵥ qTilde t + δ t := rfl

theorem coordinatedResidual_eq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (qTilde δ : ℝ → Fin N → ℝ) (t : ℝ) :
    coordinatedResidual H qTilde δ t = H *ᵥ qTilde t + δ t := rfl

@[simp, grind =]
theorem coordinatedResidual_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (qTilde δ : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    coordinatedResidual H qTilde δ t i = (H *ᵥ qTilde t) i + δ t i := rfl

/-- Reshaped closed-loop voltage output identity
$y(t) = (H G) z(t) + r(t)$ under the virtual coordination command $q_g(t) = G z(t) + \tilde q(t)$,
where $r(t) = H \tilde q(t) + \phi(t) + y_0(t)\mathbf{1}$. -/
theorem voltageOutput_virtualCommand_eq {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℝ)
    (z qTilde φ : ℝ → Fin N → ℝ) (y₀ : ℝ → ℝ) (t : ℝ) :
    voltageOutput H (virtualCommand G z qTilde t) (φ t) (y₀ t) =
      (H * G) *ᵥ z t + coordinatedResidual H qTilde (exogenousAggregate φ y₀) t := by
  ext i
  rw [voltageOutput_apply, virtualCommand_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Pi.add_apply, Pi.add_apply, coordinatedResidual_apply, exogenousAggregate_apply]
  ring

/-- Left-inverse preconditioning identity $H (H^{-1} W) = W$ when $H$ is a unit. -/
theorem effectiveSensitivity_inv_mul {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : IsUnit H)
    (W : Matrix (Fin N) (Fin N) ℝ) : H * (H⁻¹ * W) = W := by
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH)
  rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]

/-- Effective sensitivity specialization $H (-(\alpha H^{-1})) = -\alpha I$ when $H$ is a unit.
-/
theorem effectiveSensitivity_neg_smul_inv {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : IsUnit H)
    (α : ℝ) : H * (-(α • H⁻¹)) = -(α • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH)
  rw [Matrix.mul_neg, Matrix.mul_smul, hmul]

/-- Reshaped output identity $(H (H^{-1} W)) z(t) + r(t) = W z(t) + r(t)$ when $H$ is a unit. -/
theorem mulVec_inv_mul_add {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : IsUnit H)
    (W : Matrix (Fin N) (Fin N) ℝ) (z r : ℝ → Fin N → ℝ) (t : ℝ) :
    (H * (H⁻¹ * W)) *ᵥ z t + r t = W *ᵥ z t + r t := by
  rw [effectiveSensitivity_inv_mul hH W]

/-- Inverse-sensitivity diagonalization $(H (-\alpha H^{-1})) z(t) + r(t) = -\alpha z(t) + r(t)$
when $H$ is a unit. -/
theorem mulVec_neg_smul_inv_add {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : IsUnit H) (α : ℝ)
    (z r : ℝ → Fin N → ℝ) (t : ℝ) :
    (H * (-(α • H⁻¹))) *ᵥ z t + r t = -(α • z t) + r t := by
  rw [effectiveSensitivity_neg_smul_inv hH α, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Closed-loop voltage output identity for $G = H^{-1} W$ when $H$ is invertible. -/
theorem voltageOutput_virtualCommand_inv_mul {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : IsUnit H)
    (W : Matrix (Fin N) (Fin N) ℝ) (z qTilde φ : ℝ → Fin N → ℝ) (y₀ : ℝ → ℝ) (t : ℝ) :
    voltageOutput H (virtualCommand (H⁻¹ * W) z qTilde t) (φ t) (y₀ t) =
      W *ᵥ z t + coordinatedResidual H qTilde (exogenousAggregate φ y₀) t := by
  rw [voltageOutput_virtualCommand_eq, mulVec_inv_mul_add hH]

/-- Closed-loop voltage output identity for $G = -\alpha H^{-1}$ when $H$ is invertible. -/
theorem voltageOutput_virtualCommand_neg_smul_inv {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : IsUnit H) (α : ℝ) (z qTilde φ : ℝ → Fin N → ℝ) (y₀ : ℝ → ℝ) (t : ℝ) :
    voltageOutput H (virtualCommand (-(α • H⁻¹)) z qTilde t) (φ t) (y₀ t) =
      -(α • z t) + coordinatedResidual H qTilde (exogenousAggregate φ y₀) t := by
  rw [voltageOutput_virtualCommand_eq, mulVec_neg_smul_inv_add hH]

/-- Exact disturbance cancellation: choosing $\tilde q(t) = -H^{-1}\delta(t)$ eliminates the
residual disturbance $r(t) = H\tilde q(t) + \delta(t) = 0$ whenever $H$ is invertible. -/
theorem coordinatedResidual_exact_cancellation {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : IsUnit H) (δ : ℝ → Fin N → ℝ) (t : ℝ) :
    coordinatedResidual H (fun s ↦ -H⁻¹ *ᵥ δ s) δ t = 0 := by
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH)
  ext i
  rw [coordinatedResidual_apply, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul,
    Matrix.one_mulVec, Pi.neg_apply, neg_add_cancel, Pi.zero_apply]

/-- Exact disturbance cancellation for the radial sensitivity matrix
$H = \mathrm{sensitivityMatrix}\ X\ X'$ under $X_k > 0$ and $X'_k \ge 0$. -/
theorem coordinatedResidual_exact_cancellation_sensitivityMatrix {N : ℕ} {X X' : Fin N → ℝ}
    (hX : ∀ k, 0 < X k) (hX' : ∀ k, 0 ≤ X' k) (δ : ℝ → Fin N → ℝ) (t : ℝ) :
    coordinatedResidual (sensitivityMatrix X X')
      (fun s ↦ -(sensitivityMatrix X X')⁻¹ *ᵥ δ s) δ t = 0 :=
  coordinatedResidual_exact_cancellation (isUnit_sensitivityMatrix hX hX') δ t

end VirtualCoordination

/-! ### 2. Residual bounds, effective gain matrix, and spectral-radius assumption -/

section GainAndResidual

/-- Uniform componentwise residual disturbance bound $|r_i(t)| \le \tilde\ell_i$ for all
$t \ge 0$ and $i \in \mathcal{N}$ with $\tilde\ell \in \mathbb{R}_{\ge 0}^N$. -/
def IsResidualBounded {N : ℕ} (r : ℝ → Fin N → ℝ) (lTilde : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ lTilde i) ∧ ∀ t ≥ 0, ∀ i, |r t i| ≤ lTilde i

theorem isResidualBounded_def {N : ℕ} (r : ℝ → Fin N → ℝ) (lTilde : Fin N → ℝ) :
    IsResidualBounded r lTilde = ((∀ i, 0 ≤ lTilde i) ∧ ∀ t ≥ 0, ∀ i, |r t i| ≤ lTilde i) := rfl

@[simp, grind =]
theorem isResidualBounded_iff {N : ℕ} {r : ℝ → Fin N → ℝ} {lTilde : Fin N → ℝ} :
    IsResidualBounded r lTilde ↔ (∀ i, 0 ≤ lTilde i) ∧ ∀ t ≥ 0, ∀ i, |r t i| ≤ lTilde i :=
  Iff.rfl

/-- Nonnegativity of the residual upper-bound vector $\tilde\ell$ under `IsResidualBounded`. -/
theorem IsResidualBounded.nonneg {N : ℕ} {r : ℝ → Fin N → ℝ} {lTilde : Fin N → ℝ}
    (hr : IsResidualBounded r lTilde) (i : Fin N) : 0 ≤ lTilde i := hr.1 i

/-- Componentwise residual bound $|r_i(t)| \le \tilde\ell_i$ for $t \ge 0$ under
`IsResidualBounded`. -/
theorem IsResidualBounded.abs_le {N : ℕ} {r : ℝ → Fin N → ℝ} {lTilde : Fin N → ℝ}
    (hr : IsResidualBounded r lTilde) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |r t i| ≤ lTilde i := hr.2 t ht i

/-- Effective loop-gain matrix $A = \mathrm{diag}(d) |F|$ combining droop slopes $d_i$ and
entrywise absolute effective sensitivities $|F_{ij}|$. -/
noncomputable def effectiveGainMatrix {N : ℕ} (d : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal d * F.entrywiseAbs

theorem effectiveGainMatrix_def {N : ℕ} (d : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℝ) :
    effectiveGainMatrix d F = Matrix.diagonal d * F.entrywiseAbs := rfl

@[simp, grind =]
theorem effectiveGainMatrix_apply {N : ℕ} (d : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : effectiveGainMatrix d F i j = d i * |F i j| := by
  rw [effectiveGainMatrix_def, Matrix.diagonal_mul, Matrix.entrywiseAbs_apply, Real.norm_eq_abs]

/-- Nonnegativity of entries of `effectiveGainMatrix d F` when all droop slopes satisfy
$d_i \ge 0$. -/
theorem effectiveGainMatrix_nonneg {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    (F : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : 0 ≤ effectiveGainMatrix d F i j := by
  rw [effectiveGainMatrix_apply]
  exact mul_nonneg (hd i) (abs_nonneg _)

/-- Entrywise nonnegativity predicate for `effectiveGainMatrix d F` when all droop slopes satisfy
$d_i \ge 0$. -/
theorem effectiveGainMatrix_isEntrywiseNonneg {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    (F : Matrix (Fin N) (Fin N) ℝ) : (effectiveGainMatrix d F).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  exact effectiveGainMatrix_nonneg hd F

/-- Action of `effectiveGainMatrix d F` on a vector $x$. -/
theorem effectiveGainMatrix_mulVec_apply {N : ℕ} (d : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    (effectiveGainMatrix d F *ᵥ x) i = d i * ∑ j : Fin N, |F i j| * x j := by
  simp only [Matrix.mulVec, dotProduct, effectiveGainMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subunit spectral-radius condition $\varrho(\mathrm{diag}(d) |F|) < 1$. -/
def HasSubunitGain {N : ℕ} (d : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Matrix.perronRoot (effectiveGainMatrix d F) < 1

theorem hasSubunitGain_def {N : ℕ} (d : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℝ) :
    HasSubunitGain d F = (Matrix.perronRoot (effectiveGainMatrix d F) < 1) := rfl

@[simp, grind =]
theorem hasSubunitGain_iff {N : ℕ} {d : Fin N → ℝ} {F : Matrix (Fin N) (Fin N) ℝ} :
    HasSubunitGain d F ↔ Matrix.perronRoot (effectiveGainMatrix d F) < 1 := Iff.rfl

/-- Characterization of membership in the complex spectrum of a real matrix $M$ via
$\det(\mu I - M) = 0$. -/
theorem mem_spectrum_map_ofReal_iff_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (M.map Complex.ofReal) ↔
      (μ • (1 : Matrix ι ι ℂ) - M.map Complex.ofReal).det = 0 := by
  have hscalar : Matrix.scalar ι μ = μ • (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar, hij]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly, hscalar]

/-- On a nonempty finite index type, `Matrix.perronRoot M` equals the maximum modulus
$\max \{ |\lambda| : \det(\lambda I - M) = 0 \}$ of complex eigenvalues of $M$. -/
theorem perronRoot_isGreatest_norm_det_sub_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (M : Matrix ι ι ℝ) :
    IsGreatest
      { r : ℝ | ∃ μ : ℂ, (μ • (1 : Matrix ι ι ℂ) - M.map Complex.ofReal).det = 0 ∧ ‖μ‖ = r }
      (Matrix.perronRoot M) := by
  classical
  let MC : Matrix ι ι ℂ := M.map Complex.ofReal
  have hmem : ∀ μ : ℂ, μ ∈ MC.charpoly.roots.toFinset ↔
      (μ • (1 : Matrix ι ι ℂ) - MC).det = 0 := fun μ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic MC).ne_zero,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly, mem_spectrum_map_ofReal_iff_det_eq_zero]
  have hdeg : 0 < MC.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_pos
  have hne : MC.charpoly.roots.toFinset.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hroots : MC.charpoly.roots = 0 := by
      ext μ
      by_contra h
      have hmemμ : μ ∈ MC.charpoly.roots.toFinset :=
        Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp (Nat.pos_iff_ne_zero.mpr (by simpa using h)))
      rw [hempty] at hmemμ; exact Finset.notMem_empty μ hmemμ
    have hcard : MC.charpoly.roots.card = MC.charpoly.natDegree :=
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits MC.charpoly)).symm
    rw [hroots, Multiset.card_zero] at hcard; omega
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := Finset.exists_max_image _ (fun μ : ℂ ↦ ‖μ‖) hne
  have hspec_eq : spectralRadius ℂ MC = ENNReal.ofReal ‖μ₀‖ := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
    · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal
        (hμ₀_max μ ((hmem μ).mpr ((mem_spectrum_map_ofReal_iff_det_eq_zero M μ).mp hμ)))
    · refine le_iSup₂_of_le μ₀
        ((mem_spectrum_map_ofReal_iff_det_eq_zero M μ₀).mpr ((hmem μ₀).mp hμ₀_mem)) ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  have hperron_eq : Matrix.perronRoot M = ‖μ₀‖ := by
    rw [Matrix.perronRoot_def, show M.map Complex.ofReal = MC from rfl, hspec_eq,
      ENNReal.toReal_ofReal (norm_nonneg μ₀)]
  refine ⟨⟨μ₀, (hmem μ₀).mp hμ₀_mem, hperron_eq.symm⟩, ?_⟩
  rintro r ⟨μ, hdet, rfl⟩
  rw [hperron_eq]; exact hμ₀_max μ ((hmem μ).mpr hdet)

/-- Supremum eigenvalue formula $\varrho(M) = \sup \{ |\lambda| : \det(\lambda I - M) = 0 \}$
for `Matrix.perronRoot` on any nonempty finite index type. -/
theorem perronRoot_eq_sSup_norm_det_sub_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (M : Matrix ι ι ℝ) :
    Matrix.perronRoot M =
      sSup { r : ℝ | ∃ μ : ℂ,
        (μ • (1 : Matrix ι ι ℂ) - M.map Complex.ofReal).det = 0 ∧ ‖μ‖ = r } :=
  (perronRoot_isGreatest_norm_det_sub_eq_zero M).csSup_eq.symm

/-- Spectral-radius subunit gain `HasSubunitGain d F` is equivalent to every complex eigenvalue of
$\mathrm{diag}(d) |F|$ having modulus strictly less than $1$ (for all $N \in \mathbb{N}$). -/
theorem hasSubunitGain_iff_forall_det_eq_zero_norm_lt_one {N : ℕ} (d : Fin N → ℝ)
    (F : Matrix (Fin N) (Fin N) ℝ) :
    HasSubunitGain d F ↔
      ∀ μ : ℂ,
        (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - (effectiveGainMatrix d F).map Complex.ofReal).det =
          0 →
        ‖μ‖ < 1 := by
  rw [hasSubunitGain_iff]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Matrix.perronRoot_eq_zero_of_isEmpty]
    refine ⟨fun _ μ hdet ↦ ?_, fun _ ↦ zero_lt_one⟩
    simp [Matrix.det_isEmpty] at hdet
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have hgr := perronRoot_isGreatest_norm_det_sub_eq_zero (effectiveGainMatrix d F)
    refine ⟨fun hlt μ hdet ↦ lt_of_le_of_lt (hgr.2 ⟨μ, hdet, rfl⟩) hlt, fun hall ↦ ?_⟩
    obtain ⟨μ₀, hdet₀, hnorm₀⟩ := hgr.1
    rw [← hnorm₀]; exact hall μ₀ hdet₀

end GainAndResidual

/-! ### 3. Forward-invariant virtual state boxes and Neumann-series admissibility -/

section ForwardInvariance

/-- Closed coordinate hyperbox $\mathcal{Z} = \{z \in \mathbb{R}^N : |z_i| \le r_{z,i}\ \forall i\}$
associated with state-bound radii $r_z$. -/
def stateBox {N : ℕ} (r_z : Fin N → ℝ) : Set (Fin N → ℝ) := { z | ∀ i, |z i| ≤ r_z i }

theorem stateBox_def {N : ℕ} (r_z : Fin N → ℝ) : stateBox r_z = { z | ∀ i, |z i| ≤ r_z i } := rfl

@[simp, grind =]
theorem mem_stateBox_iff {N : ℕ} {r_z : Fin N → ℝ} {z : Fin N → ℝ} :
    z ∈ stateBox r_z ↔ ∀ i, |z i| ≤ r_z i := Iff.rfl

/-- Standalone ODE forward-invariance engine for droop state boxes without requiring a spectral
radius assumption: if every bus $i$ satisfies the initial bound $|z_i(0)| \le r_{z,i}$ and the
inward-pointing condition $d_i \bigl(\sum_j |F_{ij}| r_{z,j} + \tilde\ell_i\bigr) \le r_{z,i}$
under sector-bounded droop nonlinearities and bounded residuals, then $z(t) \in \mathcal{Z}(r_z)$
for all $t \ge 0$. -/
theorem mem_stateBox_of_droop_invariance {N : ℕ} {τ : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ} {F : Matrix (Fin N) (Fin N) ℝ}
    {y z r : ℝ → Fin N → ℝ} {lTilde r_z : Fin N → ℝ}
    (hτ : ∀ i, 0 < τ i) (hK : IsSectorBoundedDroop K d KBar)
    (hTraj : IsDroopTrajectory τ K y z) (hr : ∀ t ≥ 0, ∀ i, |r t i| ≤ lTilde i)
    (hy : ∀ t ≥ 0, y t = F *ᵥ z t + r t) (hz₀ : ∀ i, |z 0 i| ≤ r_z i)
    (hrz : ∀ i, d i * (∑ j : Fin N, |F i j| * r_z j + lTilde i) ≤ r_z i)
    {t : ℝ} (ht : 0 ≤ t) : z t ∈ stateBox r_z := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact mem_stateBox_iff.mpr fun i ↦ Fin.elim0 i
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    let C : ℝ := 1 + ∑ i : Fin N, (d i * ∑ j : Fin N, |F i j|) / τ i
    have hC_term : ∀ i : Fin N, 0 ≤ (d i * ∑ j : Fin N, |F i j|) / τ i := fun i ↦
      div_nonneg (mul_nonneg (hK.d_nonneg i) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (hτ i).le
    have hSlack : ∀ {ε : ℝ}, 0 < ε → ∀ i : Fin N, |z t i| < r_z i + ε * Real.exp (C * t) := by
      intro ε hε
      let g : ℝ → ℝ := fun s ↦
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin N ↦ |z s j| - r_z j) -
          ε * Real.exp (C * s)
      have hg_lt : g t < 0 := by
        by_contra hnot
        push Not at hnot
        have hzCont : ∀ j : Fin N, ContinuousOn (fun s ↦ |z s j| - r_z j) (Set.Icc 0 t) := by
          intro j
          have hz_on : ContinuousOn (fun s ↦ z s j) (Set.Icc 0 t) := fun s hs ↦
            (hTraj s hs.1 j).continuousAt.continuousWithinAt
          exact hz_on.abs.sub continuousOn_const
        have hgCont : ContinuousOn g (Set.Icc 0 t) :=
          (ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ hzCont j).sub
            (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).continuousOn
        have _ : CompactSpace (Set.Icc 0 t) := isCompact_iff_compactSpace.mp isCompact_Icc
        let Ksub : Set (Set.Icc 0 t) := ((Set.Icc 0 t).domRestrict g) ⁻¹' Set.Ici 0
        have hKsub : IsClosed Ksub :=
          isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp hgCont)
        let S : Set ℝ := Subtype.val '' Ksub
        have hS_eq : S = { s ∈ Set.Icc 0 t | 0 ≤ g s } := by
          ext s
          simp only [S, Ksub, Set.mem_image, Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq,
            Subtype.exists, Set.mem_Icc, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨h, hg⟩ ↦ ⟨h, hg⟩, fun ⟨h, hg⟩ ↦ ⟨h, hg⟩⟩
        have hS_compact : IsCompact S := hKsub.isCompact.image continuous_subtype_val
        have hS_ne : S.Nonempty := ⟨t, hS_eq ▸ ⟨⟨ht, le_rfl⟩, hnot⟩⟩
        let t₀ : ℝ := sInf S
        have ht₀_mem : t₀ ∈ S := hS_compact.sInf_mem hS_ne
        rw [hS_eq] at ht₀_mem
        obtain ⟨⟨ht₀_nonneg, ht₀_le_t⟩, hg_t₀_ge⟩ := ht₀_mem
        have hg_zero : g 0 < 0 := by
          have hsup0 :
              Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ |z 0 j| - r_z j) ≤ 0 :=
            Finset.sup'_le _ _ fun j _ ↦ sub_nonpos.mpr (hz₀ j)
          simp only [g, mul_zero, Real.exp_zero, mul_one]; linarith
        have ht₀_pos : 0 < t₀ :=
          lt_of_le_of_ne ht₀_nonneg fun h0 ↦ by rw [← h0] at hg_t₀_ge; linarith
        have hg_lt_left : ∀ s ∈ Set.Ioo 0 t₀, g s < 0 := fun s hs ↦ by
          by_contra hs_ge; push Not at hs_ge
          exact hs.2.not_ge (csInf_le hS_compact.bddBelow
            (hS_eq ▸ ⟨⟨hs.1.le, hs.2.le.trans ht₀_le_t⟩, hs_ge⟩))
        have hg_t₀_le : g t₀ ≤ 0 := by
          by_contra hg_pos; push Not at hg_pos
          have hsub : 𝓝[<] t₀ ≤ 𝓝[Set.Icc 0 t] t₀ :=
            nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun s hs ↦
              ⟨hs.1.le, hs.2.le.trans ht₀_le_t⟩)
          have htend : Tendsto g (𝓝[<] t₀) (𝓝 (g t₀)) :=
            (hgCont t₀ ⟨ht₀_nonneg, ht₀_le_t⟩).tendsto.mono_left hsub
          obtain ⟨s, hs_pos, hs_Ioo⟩ :=
            ((htend.eventually (lt_mem_nhds hg_pos)).and (Ioo_mem_nhdsLT ht₀_pos)).exists
          exact (hg_lt_left s hs_Ioo).not_gt hs_pos
        have hg_t₀_eq : g t₀ = 0 := le_antisymm hg_t₀_le hg_t₀_ge
        obtain ⟨i, _, hi_eq⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin N ↦ |z t₀ j| - r_z j)
        let E₀ : ℝ := ε * Real.exp (C * t₀)
        have hE₀_pos : 0 < E₀ := mul_pos hε (Real.exp_pos _)
        have hi_val : |z t₀ i| - r_z i = E₀ := by
          have hsub : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |z t₀ j| - r_z j) - E₀ = 0 :=
            hg_t₀_eq
          linarith
        have hz_bound : ∀ j : Fin N, |z t₀ j| ≤ r_z j + E₀ := fun j ↦ by
          have hle : |z t₀ j| - r_z j ≤ |z t₀ i| - r_z i := by
            rw [← hi_eq]; exact Finset.le_sup' (f := fun k ↦ |z t₀ k| - r_z k) (Finset.mem_univ j)
          linarith
        have hy_bound : |y t₀ i| ≤ (∑ j : Fin N, |F i j| * r_z j + lTilde i) +
            (∑ j : Fin N, |F i j|) * E₀ := by
          rw [congrFun (hy t₀ ht₀_nonneg) i, Pi.add_apply]
          have hmv : |(F *ᵥ z t₀) i| ≤ ∑ j : Fin N, |F i j| * |z t₀ j| := by
            simpa only [Matrix.mulVec, dotProduct, abs_mul] using
              Finset.abs_sum_le_sum_abs (fun j ↦ F i j * z t₀ j) Finset.univ
          have hsum_le : ∑ j : Fin N, |F i j| * |z t₀ j| ≤ ∑ j : Fin N, |F i j| * (r_z j + E₀) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hz_bound j) (abs_nonneg _)
          have hsum_eq : ∑ j : Fin N, |F i j| * (r_z j + E₀) =
              (∑ j : Fin N, |F i j| * r_z j) + (∑ j : Fin N, |F i j|) * E₀ := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
          linarith [abs_add_le ((F *ᵥ z t₀) i) (r t₀ i), hr t₀ ht₀_nonneg i]
        have hK_bound : |K i (y t₀ i)| ≤ r_z i + (d i * ∑ j : Fin N, |F i j|) * E₀ := by
          have hk1 := hK.abs_apply_le i (y t₀ i)
          have hk2 := mul_le_mul_of_nonneg_left hy_bound (hK.d_nonneg i)
          have hk3 := hrz i
          linarith
        let σ : ℝ := if 0 ≤ z t₀ i then 1 else -1
        have hσ_abs : ∀ x : ℝ, σ * x ≤ |x| := fun x ↦ by
          dsimp only [σ]; split_ifs
          · rw [one_mul]; exact le_abs_self x
          · rw [neg_one_mul]; exact neg_le_abs x
        have hσ_z : σ * z t₀ i = |z t₀ i| := by
          dsimp only [σ]; split_ifs with hz_nn
          · rw [one_mul, abs_of_nonneg hz_nn]
          · push Not at hz_nn; rw [neg_one_mul, abs_of_neg hz_nn]
        let h : ℝ → ℝ := fun s ↦ σ * z s i - r_z i - ε * Real.exp (C * s)
        let h' : ℝ := σ * (-(1 / τ i) * z t₀ i + (1 / τ i) * K i (y t₀ i)) - C * E₀
        have hh_deriv : HasDerivAt h h' t₀ := by
          have hlin : HasDerivAt (fun s ↦ C * s) C t₀ :=
            ((hasDerivAt_id t₀).const_mul C).congr_deriv (by ring)
          have hexp_d : HasDerivAt (fun s ↦ ε * Real.exp (C * s)) (C * E₀) t₀ :=
            ((hlin.exp).const_mul ε).congr_deriv (by dsimp [E₀]; ring)
          exact (((hTraj t₀ ht₀_nonneg i).const_mul σ).sub_const (r_z i)).sub hexp_d
        have hh_t₀ : h t₀ = 0 := by dsimp [h]; rw [hσ_z]; exact hi_val.symm ▸ sub_self _
        have hh_slope : ∀ s ∈ Set.Ioo 0 t₀, 0 ≤ slope h t₀ s := fun s hs ↦ by
          have hhs_le : h s ≤ g s := by
            dsimp [h, g]
            have h1 : σ * z s i - r_z i ≤ |z s i| - r_z i := sub_le_sub_right (hσ_abs _) _
            have h2 : |z s i| - r_z i ≤
                Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |z s j| - r_z j) :=
              Finset.le_sup' (f := fun j ↦ |z s j| - r_z j) (Finset.mem_univ i)
            linarith
          have hhs_neg : h s - h t₀ < 0 := by
            rw [hh_t₀, sub_zero]; exact hhs_le.trans_lt (hg_lt_left s hs)
          rw [slope_def_field]; exact div_nonneg_of_nonpos hhs_neg.le (sub_neg.mpr hs.2).le
        have hh'_nonneg : 0 ≤ h' :=
          ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hh_deriv).1
            (mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) hh_slope)
        have hh'_lt : h' < 0 := by
          have hτi : 0 < τ i := hτ i
          have hterm1 : σ * (-(1 / τ i) * z t₀ i) = -(1 / τ i) * (r_z i + E₀) := by
            calc σ * (-(1 / τ i) * z t₀ i) = -(1 / τ i) * (σ * z t₀ i) := by ring
              _ = -(1 / τ i) * (r_z i + E₀) := by
                  rw [hσ_z, show |z t₀ i| = r_z i + E₀ from by linarith]
          have hterm2 : σ * ((1 / τ i) * K i (y t₀ i)) ≤
              (1 / τ i) * (r_z i + (d i * ∑ j : Fin N, |F i j|) * E₀) := by
            calc σ * ((1 / τ i) * K i (y t₀ i)) = (1 / τ i) * (σ * K i (y t₀ i)) := by ring
              _ ≤ (1 / τ i) * |K i (y t₀ i)| :=
                  mul_le_mul_of_nonneg_left (hσ_abs _) (by positivity)
              _ ≤ (1 / τ i) * (r_z i + (d i * ∑ j : Fin N, |F i j|) * E₀) :=
                  mul_le_mul_of_nonneg_left hK_bound (by positivity)
          have hdi_lt_C : (d i * ∑ j : Fin N, |F i j|) / τ i < C := by
            have hle := Finset.single_le_sum (fun k _ ↦ hC_term k) (Finset.mem_univ i)
            dsimp [C]; linarith
          have hcoef_neg : (d i * ∑ j : Fin N, |F i j|) / τ i - 1 / τ i - C < 0 := by
            have hinv_pos : 0 < 1 / τ i := one_div_pos.mpr hτi
            linarith
          have hsplit : h' ≤ ((d i * ∑ j : Fin N, |F i j|) / τ i - 1 / τ i - C) * E₀ := by
            dsimp [h']
            have hdistrib : σ * (-(1 / τ i) * z t₀ i + (1 / τ i) * K i (y t₀ i)) =
                σ * (-(1 / τ i) * z t₀ i) + σ * ((1 / τ i) * K i (y t₀ i)) := by ring
            rw [hdistrib, hterm1]
            linarith [show -(1 / τ i) * (r_z i + E₀) +
                (1 / τ i) * (r_z i + (d i * ∑ j : Fin N, |F i j|) * E₀) - C * E₀ =
                ((d i * ∑ j : Fin N, |F i j|) / τ i - 1 / τ i - C) * E₀ by ring]
          exact hsplit.trans_lt (mul_neg_of_neg_of_pos hcoef_neg hE₀_pos)
        linarith
      intro i
      have hi_le := Finset.le_sup' (f := fun j : Fin N ↦ |z t j| - r_z j) (Finset.mem_univ i)
      dsimp [g] at hg_lt; linarith
    rw [mem_stateBox_iff]
    intro i
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hexp_pos : 0 < Real.exp (C * t) := Real.exp_pos _
    have hlt := hSlack (div_pos hδ hexp_pos) i
    rwa [div_mul_cancel₀ _ hexp_pos.ne'] at hlt

/-- Componentwise consequence $|z_i(t)| \le r_{z,i}$ of `mem_stateBox_of_droop_invariance`. -/
theorem abs_le_of_droop_invariance {N : ℕ} {τ : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ} {F : Matrix (Fin N) (Fin N) ℝ}
    {y z r : ℝ → Fin N → ℝ} {lTilde r_z : Fin N → ℝ}
    (hτ : ∀ i, 0 < τ i) (hK : IsSectorBoundedDroop K d KBar)
    (hTraj : IsDroopTrajectory τ K y z) (hr : ∀ t ≥ 0, ∀ i, |r t i| ≤ lTilde i)
    (hy : ∀ t ≥ 0, y t = F *ᵥ z t + r t) (hz₀ : ∀ i, |z 0 i| ≤ r_z i)
    (hrz : ∀ i, d i * (∑ j : Fin N, |F i j| * r_z j + lTilde i) ≤ r_z i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) : |z t i| ≤ r_z i :=
  (mem_stateBox_iff.mp (mem_stateBox_of_droop_invariance hτ hK hTraj hr hy hz₀ hrz ht)) i

/-- Neumann-series admissible state box radius $r_z = (I - D|F|)^{-1}(|z(0)| + D \tilde\ell)$. -/
noncomputable def neumannStateBound {N : ℕ} (d : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (z₀ lTilde : Fin N → ℝ) : Fin N → ℝ :=
  (1 - effectiveGainMatrix d F)⁻¹ *ᵥ ((fun i ↦ |z₀ i|) + Matrix.diagonal d *ᵥ lTilde)

theorem neumannStateBound_def {N : ℕ} (d : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (z₀ lTilde : Fin N → ℝ) :
    neumannStateBound d F z₀ lTilde =
      (1 - effectiveGainMatrix d F)⁻¹ *ᵥ ((fun i ↦ |z₀ i|) + Matrix.diagonal d *ᵥ lTilde) := rfl

@[simp, grind =]
theorem neumannStateBound_apply {N : ℕ} (d : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (z₀ lTilde : Fin N → ℝ) (i : Fin N) :
    neumannStateBound d F z₀ lTilde i =
      ((1 - effectiveGainMatrix d F)⁻¹ *ᵥ ((fun j ↦ |z₀ j|) + Matrix.diagonal d *ᵥ lTilde)) i :=
  rfl

/-- Expanded sum representation of `neumannStateBound d F z₀ lTilde i`. -/
theorem neumannStateBound_apply_eq_sum {N : ℕ} (d : Fin N → ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (z₀ lTilde : Fin N → ℝ) (i : Fin N) :
    neumannStateBound d F z₀ lTilde i =
      ∑ j : Fin N, (1 - effectiveGainMatrix d F)⁻¹ i j * (|z₀ j| + d j * lTilde j) := by
  rw [neumannStateBound_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.add_apply, Matrix.mulVec_diagonal]

/-- Invertibility (`IsUnit`) of $I - D|F|$ under `HasSubunitGain d F`. -/
theorem isUnit_one_sub_effectiveGainMatrix {N : ℕ} {d : Fin N → ℝ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hGain : HasSubunitGain d F) :
    IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) - effectiveGainMatrix d F) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one (hasSubunitGain_iff.mp hGain)

/-- Entrywise nonnegativity of $(I - D|F|)^{-1}$ when $d_i \ge 0$ and `HasSubunitGain d F`
holds. -/
theorem inv_one_sub_effectiveGainMatrix_isEntrywiseNonneg {N : ℕ} {d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) {F : Matrix (Fin N) (Fin N) ℝ} (hGain : HasSubunitGain d F) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) - effectiveGainMatrix d F)⁻¹.IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  exact Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (effectiveGainMatrix_nonneg hd F)
    (hasSubunitGain_iff.mp hGain)

/-- Fixed-point equation $r_{z,i} = |z_{0,i}| + d_i (\sum_j |F_{ij}| r_{z,j} + \tilde\ell_i)$
satisfied by `r_z = neumannStateBound d F z₀ lTilde` under `HasSubunitGain d F`. -/
theorem neumannStateBound_eq_add_effectiveGainMatrix_mulVec {N : ℕ} {d : Fin N → ℝ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hGain : HasSubunitGain d F) (z₀ lTilde : Fin N → ℝ)
    (i : Fin N) :
    neumannStateBound d F z₀ lTilde i =
      |z₀ i| + d i * (∑ j : Fin N, |F i j| * neumannStateBound d F z₀ lTilde j + lTilde i) := by
  have hmul :
      ((1 : Matrix (Fin N) (Fin N) ℝ) - effectiveGainMatrix d F) *
        ((1 : Matrix (Fin N) (Fin N) ℝ) - effectiveGainMatrix d F)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_effectiveGainMatrix hGain))
  have hvec :
      ((1 : Matrix (Fin N) (Fin N) ℝ) - effectiveGainMatrix d F) *ᵥ
          neumannStateBound d F z₀ lTilde =
        (fun j ↦ |z₀ j|) + Matrix.diagonal d *ᵥ lTilde := by
    rw [neumannStateBound_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hi := congrFun hvec i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal,
    effectiveGainMatrix_mulVec_apply] at hi
  linarith

/-- Nonnegativity of `neumannStateBound d F z₀ lTilde` when $d_i \ge 0$, $\tilde\ell_i \ge 0$,
and `HasSubunitGain d F` holds. -/
theorem neumannStateBound_nonneg {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    {F : Matrix (Fin N) (Fin N) ℝ} (hGain : HasSubunitGain d F) (z₀ : Fin N → ℝ)
    {lTilde : Fin N → ℝ} (hl : ∀ i, 0 ≤ lTilde i) (i : Fin N) :
    0 ≤ neumannStateBound d F z₀ lTilde i := by
  have hinv := inv_one_sub_effectiveGainMatrix_isEntrywiseNonneg hd hGain
  rw [neumannStateBound_apply_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hinv.apply i j) (add_nonneg (abs_nonneg _) (mul_nonneg (hd j) (hl j)))

/-- Initial-condition domination $|z_{0,i}| \le \mathrm{neumannStateBound}\ d\ F\ z_0\ \tilde\ell\
i$ under nonnegative slopes, nonnegative residual bounds, and subunit spectral radius. -/
theorem abs_init_le_neumannStateBound {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    {F : Matrix (Fin N) (Fin N) ℝ} (hGain : HasSubunitGain d F) (z₀ : Fin N → ℝ)
    {lTilde : Fin N → ℝ} (hl : ∀ i, 0 ≤ lTilde i) (i : Fin N) :
    |z₀ i| ≤ neumannStateBound d F z₀ lTilde i := by
  have hrz_nn := neumannStateBound_nonneg hd hGain z₀ hl
  have heq := neumannStateBound_eq_add_effectiveGainMatrix_mulVec hGain z₀ lTilde i
  have hterm : 0 ≤ d i * (∑ j : Fin N, |F i j| * neumannStateBound d F z₀ lTilde j + lTilde i) :=
    mul_nonneg (hd i) (add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
      (hrz_nn j)) (hl i))
  linarith

/-- Inward-pointing droop condition
$d_i \bigl(\sum_j |F_{ij}| r_{z,j} + \tilde\ell_i\bigr) \le r_{z,i}$ for
`r_z = neumannStateBound d F z₀ lTilde`. -/
theorem droop_bound_le_neumannStateBound {N : ℕ} {d : Fin N → ℝ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hGain : HasSubunitGain d F) (z₀ lTilde : Fin N → ℝ)
    (i : Fin N) :
    d i * (∑ j : Fin N, |F i j| * neumannStateBound d F z₀ lTilde j + lTilde i) ≤
      neumannStateBound d F z₀ lTilde i := by
  have heq := neumannStateBound_eq_add_effectiveGainMatrix_mulVec hGain z₀ lTilde i
  linarith [abs_nonneg (z₀ i)]

/-- Complete admissibility bundle for `neumannStateBound d F z₀ lTilde`. -/
theorem neumannStateBound_admissible {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    {F : Matrix (Fin N) (Fin N) ℝ} (hGain : HasSubunitGain d F) (z₀ : Fin N → ℝ)
    {lTilde : Fin N → ℝ} (hl : ∀ i, 0 ≤ lTilde i) :
    (∀ i, 0 ≤ neumannStateBound d F z₀ lTilde i) ∧
      (∀ i, |z₀ i| ≤ neumannStateBound d F z₀ lTilde i) ∧
      (∀ i, d i * (∑ j : Fin N, |F i j| * neumannStateBound d F z₀ lTilde j + lTilde i) ≤
        neumannStateBound d F z₀ lTilde i) :=
  ⟨neumannStateBound_nonneg hd hGain z₀ hl, abs_init_le_neumannStateBound hd hGain z₀ hl,
    droop_bound_le_neumannStateBound hGain z₀ lTilde⟩

/-- Combined forward-invariance theorem for virtual droop dynamics: under sector-bounded droop
nonlinearities, uniform residual bounds, and subunit spectral radius $\varrho(D|F|) < 1$,
1. $r_z = (I - D|F|)^{-1}(|z(0)| + D\tilde\ell)$ is nonnegative and admissible;
2. for every admissible $r_z \in \mathbb{R}_{\ge 0}^N$, the hyperbox $\mathcal{Z}(r_z)$ is
   forward invariant along $z(t)$ for all $t \ge 0$. -/
theorem lem_invariance {N : ℕ} {τ : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ} {F : Matrix (Fin N) (Fin N) ℝ}
    {y z r : ℝ → Fin N → ℝ} {lTilde : Fin N → ℝ}
    (hτ : ∀ i, 0 < τ i) (hK : IsSectorBoundedDroop K d KBar) (hr : IsResidualBounded r lTilde)
    (hGain : HasSubunitGain d F) (hTraj : IsDroopTrajectory τ K y z)
    (hy : ∀ t ≥ 0, y t = F *ᵥ z t + r t) :
    ((∀ i, 0 ≤ neumannStateBound d F (z 0) lTilde i) ∧
      (∀ i, |z 0 i| ≤ neumannStateBound d F (z 0) lTilde i) ∧
      (∀ i, d i * (∑ j : Fin N, |F i j| * neumannStateBound d F (z 0) lTilde j + lTilde i) ≤
        neumannStateBound d F (z 0) lTilde i)) ∧
    (∀ r_z : Fin N → ℝ, (∀ i, 0 ≤ r_z i) → (∀ i, |z 0 i| ≤ r_z i) →
      (∀ i, d i * (∑ j : Fin N, |F i j| * r_z j + lTilde i) ≤ r_z i) →
      ∀ t ≥ 0, z t ∈ stateBox r_z) := by
  refine ⟨neumannStateBound_admissible hK.d_nonneg hGain (z 0) hr.nonneg, ?_⟩
  intro r_z _ hz₀ hrz t ht
  exact mem_stateBox_of_droop_invariance hτ hK hTraj (fun _ hs ↦ hr.abs_le hs) hy hz₀ hrz ht

end ForwardInvariance

/-! ### 4. Preconditioned voltage certificates and inverse-sensitivity diagonalization -/

section PreconditionedCertificates

/-- Preconditioned heterogeneous voltage certificate
$\tilde b_i = \sum_{j=1}^N |(HG)_{ij}| r_{z,j} + \tilde\ell_i$ for bus $i$. -/
noncomputable def preconditionedCertificate {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℝ)
    (r_z lTilde : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, |(H * G) i j| * r_z j + lTilde i

theorem preconditionedCertificate_def {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℝ)
    (r_z lTilde : Fin N → ℝ) :
    preconditionedCertificate H G r_z lTilde =
      fun i ↦ ∑ j : Fin N, |(H * G) i j| * r_z j + lTilde i := rfl

@[simp, grind =]
theorem preconditionedCertificate_apply {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℝ)
    (r_z lTilde : Fin N → ℝ) (i : Fin N) :
    preconditionedCertificate H G r_z lTilde i =
      ∑ j : Fin N, |(H * G) i j| * r_z j + lTilde i := rfl

/-- All-time preconditioned voltage certificate bound $|y_i(t)| \le \tilde b_i$ for any
admissible invariant state-box radius $r_z$ (without requiring a spectral-radius hypothesis). -/
theorem abs_voltage_le_preconditionedCertificate_of_admissible {N : ℕ} {τ : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ} {H G : Matrix (Fin N) (Fin N) ℝ}
    {y z r : ℝ → Fin N → ℝ} {lTilde r_z : Fin N → ℝ}
    (hτ : ∀ i, 0 < τ i) (hK : IsSectorBoundedDroop K d KBar)
    (hr : ∀ t ≥ 0, ∀ i, |r t i| ≤ lTilde i) (hTraj : IsDroopTrajectory τ K y z)
    (hy : ∀ t ≥ 0, y t = (H * G) *ᵥ z t + r t) (hz₀ : ∀ i, |z 0 i| ≤ r_z i)
    (hrz : ∀ i, d i * (∑ j : Fin N, |(H * G) i j| * r_z j + lTilde i) ≤ r_z i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |y t i| ≤ preconditionedCertificate H G r_z lTilde i := by
  have hz_box := abs_le_of_droop_invariance hτ hK hTraj hr hy hz₀ hrz ht
  rw [congrFun (hy t ht) i, Pi.add_apply, preconditionedCertificate_apply]
  have hmv : |((H * G) *ᵥ z t) i| ≤ ∑ j : Fin N, |(H * G) i j| * |z t j| := by
    simpa only [Matrix.mulVec, dotProduct, abs_mul] using
      Finset.abs_sum_le_sum_abs (fun j ↦ (H * G) i j * z t j) Finset.univ
  have hsum : ∑ j : Fin N, |(H * G) i j| * |z t j| ≤ ∑ j : Fin N, |(H * G) i j| * r_z j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hz_box j) (abs_nonneg _)
  linarith [abs_add_le (((H * G) *ᵥ z t) i) (r t i), hr t ht i]

/-- Preconditioned heterogeneous voltage certificate under sector-bounded droop control,
uniform residual bounds, and an admissible invariant state-box radius $r_z$. -/
theorem abs_voltage_le_preconditionedCertificate {N : ℕ} {τ : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ} {H G : Matrix (Fin N) (Fin N) ℝ}
    {y z r : ℝ → Fin N → ℝ} {lTilde r_z : Fin N → ℝ}
    (hτ : ∀ i, 0 < τ i) (hK : IsSectorBoundedDroop K d KBar) (hr : IsResidualBounded r lTilde)
    (hTraj : IsDroopTrajectory τ K y z) (hy : ∀ t ≥ 0, y t = (H * G) *ᵥ z t + r t)
    (hz₀ : ∀ i, |z 0 i| ≤ r_z i)
    (hrz : ∀ i, d i * (∑ j : Fin N, |(H * G) i j| * r_z j + lTilde i) ≤ r_z i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |y t i| ≤ preconditionedCertificate H G r_z lTilde i :=
  abs_voltage_le_preconditionedCertificate_of_admissible hτ hK (fun _ hs ↦ hr.abs_le hs)
    hTraj hy hz₀ hrz ht i

/-- Preconditioned voltage certificate evaluated at the canonical Neumann-series state radius
`neumannStateBound d (H * G) (z 0) lTilde`. -/
theorem abs_voltage_le_preconditionedCertificate_neumann {N : ℕ} {τ : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ} {H G : Matrix (Fin N) (Fin N) ℝ}
    {y z r : ℝ → Fin N → ℝ} {lTilde : Fin N → ℝ}
    (hτ : ∀ i, 0 < τ i) (hK : IsSectorBoundedDroop K d KBar) (hr : IsResidualBounded r lTilde)
    (hGain : HasSubunitGain d (H * G)) (hTraj : IsDroopTrajectory τ K y z)
    (hy : ∀ t ≥ 0, y t = (H * G) *ᵥ z t + r t) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |y t i| ≤
      preconditionedCertificate H G (neumannStateBound d (H * G) (z 0) lTilde) lTilde i := by
  obtain ⟨_, hz₀, hrz⟩ := neumannStateBound_admissible hK.d_nonneg hGain (z 0) hr.nonneg
  exact abs_voltage_le_preconditionedCertificate hτ hK hr hTraj hy hz₀ hrz ht i

/-- Exact admissible state-box radius
$r_{z,i} = \max\bigl(|z_i(0)|,\ d_i \tilde\ell_i / (1 - \alpha d_i)\bigr)$ for inverse-sensitivity
preconditioning $G = -\alpha H^{-1}$. -/
noncomputable def inverseSensitivityStateBound {N : ℕ} (α : ℝ) (d z₀ lTilde : Fin N → ℝ)
    (i : Fin N) : ℝ := max |z₀ i| (d i * lTilde i / (1 - α * d i))

theorem inverseSensitivityStateBound_def {N : ℕ} (α : ℝ) (d z₀ lTilde : Fin N → ℝ) :
    inverseSensitivityStateBound α d z₀ lTilde =
      fun i ↦ max |z₀ i| (d i * lTilde i / (1 - α * d i)) := rfl

@[simp, grind =]
theorem inverseSensitivityStateBound_apply {N : ℕ} (α : ℝ) (d z₀ lTilde : Fin N → ℝ)
    (i : Fin N) :
    inverseSensitivityStateBound α d z₀ lTilde i =
      max |z₀ i| (d i * lTilde i / (1 - α * d i)) := rfl

/-- Nonnegativity of `inverseSensitivityStateBound`. -/
theorem inverseSensitivityStateBound_nonneg {N : ℕ} (α : ℝ) (d z₀ lTilde : Fin N → ℝ)
    (i : Fin N) : 0 ≤ inverseSensitivityStateBound α d z₀ lTilde i :=
  (abs_nonneg (z₀ i)).trans (le_max_left _ _)

/-- Initial-condition domination $|z_{0,i}| \le \mathrm{inverseSensitivityStateBound}$. -/
theorem abs_init_le_inverseSensitivityStateBound {N : ℕ} (α : ℝ) (d z₀ lTilde : Fin N → ℝ)
    (i : Fin N) : |z₀ i| ≤ inverseSensitivityStateBound α d z₀ lTilde i := le_max_left _ _

/-- Simplified diagonalized voltage certificate $\tilde b_i = \alpha r_{z,i} + \tilde\ell_i$
under inverse-sensitivity preconditioning $G = -\alpha H^{-1}$. -/
noncomputable def inverseSensitivityCertificate {N : ℕ} (α : ℝ) (d z₀ lTilde : Fin N → ℝ)
    (i : Fin N) : ℝ := α * inverseSensitivityStateBound α d z₀ lTilde i + lTilde i

theorem inverseSensitivityCertificate_def {N : ℕ} (α : ℝ) (d z₀ lTilde : Fin N → ℝ) :
    inverseSensitivityCertificate α d z₀ lTilde =
      fun i ↦ α * inverseSensitivityStateBound α d z₀ lTilde i + lTilde i := rfl

@[simp, grind =]
theorem inverseSensitivityCertificate_apply {N : ℕ} (α : ℝ) (d z₀ lTilde : Fin N → ℝ)
    (i : Fin N) :
    inverseSensitivityCertificate α d z₀ lTilde i =
      α * inverseSensitivityStateBound α d z₀ lTilde i + lTilde i := rfl

private lemma sum_abs_neg_smul_one_mul {N : ℕ} {α : ℝ} (hα : 0 < α) (w : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, |(-(α • (1 : Matrix (Fin N) (Fin N) ℝ))) i j| * w j = α * w i := by
  refine (Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  simp [abs_of_pos hα]

/-- Subunit spectral-radius guarantee `HasSubunitGain d (H * (-(α • H⁻¹)))` whenever $H$ is
invertible, $\alpha > 0$, $d_i \ge 0$, and $\alpha d_i < 1$ for all $i$. -/
theorem hasSubunitGain_neg_smul_inv {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : IsUnit H)
    {α : ℝ} (hα : 0 < α) {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) (hαd : ∀ i, α * d i < 1) :
    HasSubunitGain d (H * (-(α • H⁻¹))) := by
  rw [hasSubunitGain_iff, effectiveSensitivity_neg_smul_inv hH α]
  have hdiag_eq :
      effectiveGainMatrix d (-(α • (1 : Matrix (Fin N) (Fin N) ℝ))) =
        Matrix.diagonal (fun i ↦ α * d i) := by
    ext i j
    rw [effectiveGainMatrix_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, abs_neg]
    by_cases hij : i = j
    · subst hij; simp [abs_of_pos hα, mul_comm]
    · simp [hij]
  rw [hdiag_eq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have hnn : (Matrix.diagonal (fun i : Fin N ↦ α * d i)).IsEntrywiseNonneg := by
      rw [Matrix.isEntrywiseNonneg_iff]
      intro i j
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq]; exact mul_nonneg hα.le (hd i)
      · rw [Matrix.diagonal_apply_ne _ hij]
    have hlt : (Matrix.diagonal (fun i : Fin N ↦ α * d i)).IsLowerTriangular := fun i j hij ↦
      Matrix.diagonal_apply_ne _ fun heq ↦ hij.ne (congrArg OrderDual.toDual heq.symm)
    rw [Matrix.perronRoot_of_isLowerTriangular hnn hlt, Finset.sup'_lt_iff Finset.univ_nonempty]
    intro i _; rw [Matrix.diagonal_apply_eq]; exact hαd i

/-- Inward-pointing droop condition for `inverseSensitivityStateBound` when
$G = -\alpha H^{-1}$. -/
theorem droop_bound_le_inverseSensitivityStateBound {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : IsUnit H) {α : ℝ} (hα : 0 < α) {d : Fin N → ℝ} (hαd : ∀ i, α * d i < 1)
    (z₀ lTilde : Fin N → ℝ) (i : Fin N) :
    d i * (∑ j : Fin N, |(H * (-(α • H⁻¹))) i j| *
        inverseSensitivityStateBound α d z₀ lTilde j + lTilde i) ≤
      inverseSensitivityStateBound α d z₀ lTilde i := by
  rw [effectiveSensitivity_neg_smul_inv hH α, sum_abs_neg_smul_one_mul hα]
  have hpos : 0 < 1 - α * d i := sub_pos.mpr (hαd i)
  have hmul : d i * lTilde i ≤ (1 - α * d i) * inverseSensitivityStateBound α d z₀ lTilde i := by
    have hmax : d i * lTilde i / (1 - α * d i) ≤ inverseSensitivityStateBound α d z₀ lTilde i :=
      le_max_right _ _
    have h := (div_le_iff₀ hpos).mp hmax
    rwa [mul_comm (inverseSensitivityStateBound α d z₀ lTilde i)] at h
  linarith

/-- Reduction of `preconditionedCertificate` under $G = -\alpha H^{-1}$ to
`inverseSensitivityCertificate`. -/
theorem preconditionedCertificate_neg_smul_inv_eq {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : IsUnit H) {α : ℝ} (hα : 0 < α) (d z₀ lTilde : Fin N → ℝ) (i : Fin N) :
    preconditionedCertificate H (-(α • H⁻¹))
        (inverseSensitivityStateBound α d z₀ lTilde) lTilde i =
      inverseSensitivityCertificate α d z₀ lTilde i := by
  rw [preconditionedCertificate_apply, effectiveSensitivity_neg_smul_inv hH α,
    inverseSensitivityCertificate_apply, sum_abs_neg_smul_one_mul hα]

/-- Diagonalized heterogeneous voltage certificate under inverse-sensitivity coordination
$G = -\alpha H^{-1}$ with $\alpha > 0$ and $\alpha d_i < 1$: for all $t \ge 0$ and $i$,
$|y_i(t)| \le \alpha \max(|z_i(0)|, d_i \tilde\ell_i / (1 - \alpha d_i)) + \tilde\ell_i$. -/
theorem abs_voltage_le_inverseSensitivityCertificate {N : ℕ} {τ : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ} {H : Matrix (Fin N) (Fin N) ℝ}
    {y z r : ℝ → Fin N → ℝ} {lTilde : Fin N → ℝ} {α : ℝ}
    (hτ : ∀ i, 0 < τ i) (hK : IsSectorBoundedDroop K d KBar) (hr : IsResidualBounded r lTilde)
    (hH : IsUnit H) (hα : 0 < α) (hαd : ∀ i, α * d i < 1) (hTraj : IsDroopTrajectory τ K y z)
    (hy : ∀ t ≥ 0, y t = (H * (-(α • H⁻¹))) *ᵥ z t + r t) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |y t i| ≤ inverseSensitivityCertificate α d (z 0) lTilde i := by
  have hcert := abs_voltage_le_preconditionedCertificate hτ hK hr hTraj hy
    (abs_init_le_inverseSensitivityStateBound α d (z 0) lTilde)
    (droop_bound_le_inverseSensitivityStateBound hH hα hαd (z 0) lTilde) ht i
  rwa [preconditionedCertificate_neg_smul_inv_eq hH hα d (z 0) lTilde i] at hcert

/-- Homogeneous simplification of `inverseSensitivityCertificate`: when $z_i(0) = 0$,
$d_i = d_0 \ge 0$, $\tilde\ell_i = \bar r \ge 0$, and $\alpha d_0 < 1$, the certificate equals
$\bar r / (1 - \alpha d_0)$. -/
theorem inverseSensitivityCertificate_homogeneous {N : ℕ} {α d₀ rBar : ℝ}
    {d z₀ lTilde : Fin N → ℝ} (hd₀ : 0 ≤ d₀) (hrBar : 0 ≤ rBar)
    (hαd₀ : α * d₀ < 1) {i : Fin N} (hz₀ : z₀ i = 0) (hd : d i = d₀) (hl : lTilde i = rBar) :
    inverseSensitivityCertificate α d z₀ lTilde i = rBar / (1 - α * d₀) := by
  have hpos : 0 < 1 - α * d₀ := sub_pos.mpr hαd₀
  have hterm : 0 ≤ d₀ * rBar / (1 - α * d₀) := div_nonneg (mul_nonneg hd₀ hrBar) hpos.le
  rw [inverseSensitivityCertificate_apply, inverseSensitivityStateBound_apply, hz₀, abs_zero, hd,
    hl, max_eq_right hterm]
  field_simp [hpos.ne']; ring

end PreconditionedCertificates

/-! ### 5. Affine feedforward law, reserve-aware synthesis LP, and closed-loop certificates -/

section FeedforwardSynthesis

/-- Affine feeder-head feedforward compensation law $\tilde q(t) = q_\phi + y_0(t) q_y$. -/
noncomputable def affineFeedforward {N : ℕ} (qPhi qY : Fin N → ℝ) (y₀ : ℝ → ℝ) (t : ℝ) :
    Fin N → ℝ := qPhi + y₀ t • qY

theorem affineFeedforward_def {N : ℕ} (qPhi qY : Fin N → ℝ) (y₀ : ℝ → ℝ) :
    affineFeedforward qPhi qY y₀ = fun t ↦ qPhi + y₀ t • qY := rfl

theorem affineFeedforward_eq {N : ℕ} (qPhi qY : Fin N → ℝ) (y₀ : ℝ → ℝ) (t : ℝ) :
    affineFeedforward qPhi qY y₀ t = qPhi + y₀ t • qY := rfl

@[simp, grind =]
theorem affineFeedforward_apply {N : ℕ} (qPhi qY : Fin N → ℝ) (y₀ : ℝ → ℝ) (t : ℝ)
    (i : Fin N) : affineFeedforward qPhi qY y₀ t i = qPhi i + y₀ t * qY i := rfl

/-- Linear-program feasibility predicate for the reserve-aware feedforward synthesis problem over
$(q_\phi, q_y, \mu, r_z)$: vertex residual bounds on $\{-\bar\phi_i, \bar\phi_i\} \times
\{\underline y_0, \overline y_0\}$, vertex inverter reserve constraints over
$\{-1, 1\} \times \{\underline y_0, \overline y_0\}$, initial state-box bounds, inward droop
bounds, and nonnegativity of $(\mu, r_z)$. -/
def IsFeedforwardLPFeasible {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℝ)
    (d z₀ φBar : Fin N → ℝ) (y₀Lo y₀Hi : ℝ) (QMax qPhi qY : Fin N → ℝ)
    (μ : ℝ) (r_z : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, ∀ φ' ∈ ({-φBar i, φBar i} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
    -μ ≤ φ' + y₀' + ∑ j : Fin N, H i j * (qPhi j + y₀' * qY j) ∧
      φ' + y₀' + ∑ j : Fin N, H i j * (qPhi j + y₀' * qY j) ≤ μ) ∧
  (∀ i : Fin N, ∀ σ ∈ ({(-1 : ℝ), 1} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
    σ * (qPhi i + y₀' * qY i) + ∑ j : Fin N, |G i j| * r_z j ≤ QMax i) ∧
  (∀ i : Fin N, |z₀ i| ≤ r_z i) ∧
  (∀ i : Fin N, d i * (∑ j : Fin N, |(H * G) i j| * r_z j + μ) ≤ r_z i) ∧
  (0 ≤ μ ∧ ∀ i : Fin N, 0 ≤ r_z i)

theorem isFeedforwardLPFeasible_def {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℝ)
    (d z₀ φBar : Fin N → ℝ) (y₀Lo y₀Hi : ℝ) (QMax qPhi qY : Fin N → ℝ)
    (μ : ℝ) (r_z : Fin N → ℝ) :
    IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z =
      ((∀ i : Fin N, ∀ φ' ∈ ({-φBar i, φBar i} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
        -μ ≤ φ' + y₀' + ∑ j : Fin N, H i j * (qPhi j + y₀' * qY j) ∧
          φ' + y₀' + ∑ j : Fin N, H i j * (qPhi j + y₀' * qY j) ≤ μ) ∧
      (∀ i : Fin N, ∀ σ ∈ ({(-1 : ℝ), 1} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
        σ * (qPhi i + y₀' * qY i) + ∑ j : Fin N, |G i j| * r_z j ≤ QMax i) ∧
      (∀ i : Fin N, |z₀ i| ≤ r_z i) ∧
      (∀ i : Fin N, d i * (∑ j : Fin N, |(H * G) i j| * r_z j + μ) ≤ r_z i) ∧
      (0 ≤ μ ∧ ∀ i : Fin N, 0 ≤ r_z i)) := rfl

@[simp, grind =]
theorem isFeedforwardLPFeasible_iff {N : ℕ} {H G : Matrix (Fin N) (Fin N) ℝ}
    {d z₀ φBar : Fin N → ℝ} {y₀Lo y₀Hi : ℝ} {QMax qPhi qY : Fin N → ℝ}
    {μ : ℝ} {r_z : Fin N → ℝ} :
    IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z ↔
      (∀ i : Fin N, ∀ φ' ∈ ({-φBar i, φBar i} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
        -μ ≤ φ' + y₀' + ∑ j : Fin N, H i j * (qPhi j + y₀' * qY j) ∧
          φ' + y₀' + ∑ j : Fin N, H i j * (qPhi j + y₀' * qY j) ≤ μ) ∧
      (∀ i : Fin N, ∀ σ ∈ ({(-1 : ℝ), 1} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
        σ * (qPhi i + y₀' * qY i) + ∑ j : Fin N, |G i j| * r_z j ≤ QMax i) ∧
      (∀ i : Fin N, |z₀ i| ≤ r_z i) ∧
      (∀ i : Fin N, d i * (∑ j : Fin N, |(H * G) i j| * r_z j + μ) ≤ r_z i) ∧
      (0 ≤ μ ∧ ∀ i : Fin N, 0 ≤ r_z i) := Iff.rfl

section FeasibleProjections

variable {N : ℕ} {H G : Matrix (Fin N) (Fin N) ℝ} {d z₀ φBar : Fin N → ℝ}
  {y₀Lo y₀Hi : ℝ} {QMax qPhi qY : Fin N → ℝ} {μ : ℝ} {r_z : Fin N → ℝ}

/-- Vertex residual interval bound extracted from `IsFeedforwardLPFeasible`. -/
theorem IsFeedforwardLPFeasible.residual_vertex_le
    (h : IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z)
    (i : Fin N) {φ' : ℝ} (hφ' : φ' ∈ ({-φBar i, φBar i} : Set ℝ))
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) :
    -μ ≤ φ' + y₀' + ∑ j : Fin N, H i j * (qPhi j + y₀' * qY j) ∧
      φ' + y₀' + ∑ j : Fin N, H i j * (qPhi j + y₀' * qY j) ≤ μ := h.1 i φ' hφ' y₀' hy₀'

/-- Vertex residual absolute-value bound extracted from `IsFeedforwardLPFeasible`. -/
theorem IsFeedforwardLPFeasible.abs_residual_vertex_le
    (h : IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z)
    (i : Fin N) {φ' : ℝ} (hφ' : φ' ∈ ({-φBar i, φBar i} : Set ℝ))
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) :
    |φ' + y₀' + ∑ j : Fin N, H i j * (qPhi j + y₀' * qY j)| ≤ μ :=
  abs_le.mpr (h.residual_vertex_le i hφ' hy₀')

/-- Vertex inverter reserve constraint extracted from `IsFeedforwardLPFeasible`. -/
theorem IsFeedforwardLPFeasible.reserve_vertex_le
    (h : IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z)
    (i : Fin N) {σ : ℝ} (hσ : σ ∈ ({(-1 : ℝ), 1} : Set ℝ))
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) :
    σ * (qPhi i + y₀' * qY i) + ∑ j : Fin N, |G i j| * r_z j ≤ QMax i := h.2.1 i σ hσ y₀' hy₀'

/-- Vertex feedforward magnitude bound
$|q_{\phi,i} + y'_0 q_{y,i}| \le Q_i^{\max} - \sum_j |G_{ij}| r_{z,j}$ extracted from
`IsFeedforwardLPFeasible`. -/
theorem IsFeedforwardLPFeasible.abs_reserve_vertex_le
    (h : IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z)
    (i : Fin N) {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) :
    |qPhi i + y₀' * qY i| ≤ QMax i - ∑ j : Fin N, |G i j| * r_z j := by
  have hneg := h.reserve_vertex_le i (σ := -1) (by simp) hy₀'
  have hpos := h.reserve_vertex_le i (σ := 1) (by simp) hy₀'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Initial virtual state bound $|z_{0,i}| \le r_{z,i}$ from `IsFeedforwardLPFeasible`. -/
theorem IsFeedforwardLPFeasible.init_le
    (h : IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z) (i : Fin N) :
    |z₀ i| ≤ r_z i := h.2.2.1 i

/-- Inward droop bound from `IsFeedforwardLPFeasible`. -/
theorem IsFeedforwardLPFeasible.droop_bound_le
    (h : IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z) (i : Fin N) :
    d i * (∑ j : Fin N, |(H * G) i j| * r_z j + μ) ≤ r_z i := h.2.2.2.1 i

/-- Nonnegativity of $\mu$ from `IsFeedforwardLPFeasible`. -/
theorem IsFeedforwardLPFeasible.mu_nonneg
    (h : IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z) : 0 ≤ μ := h.2.2.2.2.1

/-- Nonnegativity of $r_{z,i}$ from `IsFeedforwardLPFeasible`. -/
theorem IsFeedforwardLPFeasible.rz_nonneg
    (h : IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z) (i : Fin N) :
    0 ≤ r_z i := h.2.2.2.2.2 i

end FeasibleProjections

private lemma sum_mul_comb {N : ℕ} (w : Fin N → ℝ) (a b : ℝ) (u v : Fin N → ℝ) :
    ∑ j : Fin N, w j * (a • u + b • v) j =
      a * ∑ j : Fin N, w j * u j + b * ∑ j : Fin N, w j * v j := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Convexity of the feasible polyhedron of `IsFeedforwardLPFeasible` in the joint decision
variable $(q_\phi, q_y, \mu, r_z)$. -/
theorem convex_isFeedforwardLPFeasible {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℝ)
    (d z₀ φBar : Fin N → ℝ) (y₀Lo y₀Hi : ℝ) (QMax : Fin N → ℝ) :
    Convex ℝ
      { x : (Fin N → ℝ) × (Fin N → ℝ) × ℝ × (Fin N → ℝ) |
        IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax x.1 x.2.1 x.2.2.1 x.2.2.2 } := by
  rw [convex_iff_forall_pos]
  rintro ⟨qPhi₁, qY₁, μ₁, rz₁⟩ hx ⟨qPhi₂, qY₂, μ₂, rz₂⟩ hy a b ha hb hab
  rw [Set.mem_ofPred_eq, isFeedforwardLPFeasible_iff] at hx hy ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
  obtain ⟨h1x, h2x, h3x, h4x, h5x⟩ := hx
  obtain ⟨h1y, h2y, h3y, h4y, h5y⟩ := hy
  refine ⟨fun i φ' hφ' y₀' hy₀' ↦ ?_, fun i σ hσ y₀' hy₀' ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · obtain ⟨hxLo, hxHi⟩ := h1x i φ' hφ' y₀' hy₀'
    obtain ⟨hyLo, hyHi⟩ := h1y i φ' hφ' y₀' hy₀'
    have hsum :
        ∑ j : Fin N, H i j * ((a • qPhi₁ + b • qPhi₂) j + y₀' * (a • qY₁ + b • qY₂) j) =
          a * ∑ j : Fin N, H i j * (qPhi₁ j + y₀' * qY₁ j) +
            b * ∑ j : Fin N, H i j * (qPhi₂ j + y₀' * qY₂ j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    have hlo : -(a * μ₁ + b * μ₂) ≤
        a * (φ' + y₀' + ∑ j, H i j * (qPhi₁ j + y₀' * qY₁ j)) +
          b * (φ' + y₀' + ∑ j, H i j * (qPhi₂ j + y₀' * qY₂ j)) := by nlinarith
    have hhi :
        a * (φ' + y₀' + ∑ j, H i j * (qPhi₁ j + y₀' * qY₁ j)) +
          b * (φ' + y₀' + ∑ j, H i j * (qPhi₂ j + y₀' * qY₂ j)) ≤ a * μ₁ + b * μ₂ := by nlinarith
    have hlin : φ' + y₀' = a * (φ' + y₀') + b * (φ' + y₀') := by
      calc φ' + y₀' = (a + b) * (φ' + y₀') := by rw [hab, one_mul]
        _ = a * (φ' + y₀') + b * (φ' + y₀') := by ring
    constructor <;> linarith
  · have hlin :
        σ * ((a • qPhi₁ + b • qPhi₂) i + y₀' * (a • qY₁ + b • qY₂) i) =
          a * (σ * (qPhi₁ i + y₀' * qY₁ i)) + b * (σ * (qPhi₂ i + y₀' * qY₂ i)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hlin, sum_mul_comb (fun j ↦ |G i j|) a b rz₁ rz₂]
    have hax := mul_le_mul_of_nonneg_left (h2x i σ hσ y₀' hy₀') ha.le
    have hby := mul_le_mul_of_nonneg_left (h2y i σ hσ y₀' hy₀') hb.le
    have hQ : a * QMax i + b * QMax i = QMax i := by
      calc a * QMax i + b * QMax i = (a + b) * QMax i := by ring
        _ = QMax i := by rw [hab, one_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hax := mul_le_mul_of_nonneg_left (h3x i) ha.le
    have hby := mul_le_mul_of_nonneg_left (h3y i) hb.le
    have hz : a * |z₀ i| + b * |z₀ i| = |z₀ i| := by
      calc a * |z₀ i| + b * |z₀ i| = (a + b) * |z₀ i| := by ring
        _ = |z₀ i| := by rw [hab, one_mul]
    linarith
  · rw [sum_mul_comb (fun j ↦ |(H * G) i j|) a b rz₁ rz₂]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hax := mul_le_mul_of_nonneg_left (h4x i) ha.le
    have hby := mul_le_mul_of_nonneg_left (h4y i) hb.le
    linarith
  · exact ⟨add_nonneg (mul_nonneg ha.le h5x.1) (mul_nonneg hb.le h5y.1),
      fun i ↦ add_nonneg (mul_nonneg ha.le (h5x.2 i)) (mul_nonneg hb.le (h5y.2 i))⟩

/-- Objective function $\mu + \lambda \sum_{i=1}^N r_{z,i}$ of the reserve-aware feedforward
synthesis linear program. -/
noncomputable def feedforwardLPObjective {N : ℕ} (lamWt : ℝ) (μ : ℝ) (r_z : Fin N → ℝ) : ℝ :=
  μ + lamWt * ∑ i : Fin N, r_z i

theorem feedforwardLPObjective_def {N : ℕ} (lamWt : ℝ) (μ : ℝ) (r_z : Fin N → ℝ) :
    feedforwardLPObjective lamWt μ r_z = μ + lamWt * ∑ i : Fin N, r_z i := rfl

@[simp, grind =]
theorem feedforwardLPObjective_apply {N : ℕ} (lamWt : ℝ) (μ : ℝ) (r_z : Fin N → ℝ) :
    feedforwardLPObjective lamWt μ r_z = μ + lamWt * ∑ i : Fin N, r_z i := rfl

/-- Closed-loop residual, virtual state, voltage, and inverter reserve certificates for any
feasible solution of the reserve-aware feedforward synthesis linear program under sector-bounded
droop control, bounded exogenous power injections, and bounded feeder-head voltage deviations. -/
theorem feedforward_lp_certificates {N : ℕ} {τ : Fin N → ℝ}
    {R X R' X' : Fin N → ℝ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    {ρ q_c : ℝ → Fin N → ℝ} {ρBar qcBar : Fin N → ℝ} {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ}
    {G : Matrix (Fin N) (Fin N) ℝ} {QMax qPhi qY : Fin N → ℝ} {μ : ℝ} {r_z : Fin N → ℝ}
    {y z q_g r : ℝ → Fin N → ℝ}
    (hτ : ∀ i, 0 < τ i) (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k)
    (hX' : ∀ k, 0 ≤ X' k) (hK : IsSectorBoundedDroop K d KBar)
    (hExo : IsExogenousBounded ρ q_c ρBar qcBar) (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hFeas : IsFeedforwardLPFeasible (sensitivityMatrix X X') G d (z 0)
      (exogenousPhiBound R X R' X' ρBar qcBar) y₀Lo y₀Hi QMax qPhi qY μ r_z)
    (hTraj : IsDroopTrajectory τ K y z)
    (hqg : q_g = virtualCommand G z (affineFeedforward qPhi qY y₀))
    (hr : r = coordinatedResidual (sensitivityMatrix X X') (affineFeedforward qPhi qY y₀)
      (exogenousAggregate (fun t ↦ exogenousPhi R X R' X' (ρ t) (q_c t)) y₀))
    (hy : ∀ t ≥ 0, y t = voltageOutput (sensitivityMatrix X X') (q_g t)
      (exogenousPhi R X R' X' (ρ t) (q_c t)) (y₀ t)) :
    ∀ t ≥ 0, ∀ i : Fin N,
      (|r t i| ≤ μ ∧ |z t i| ≤ r_z i) ∧
        |y t i| ≤ ∑ j : Fin N, |(sensitivityMatrix X X' * G) i j| * r_z j + μ ∧
        |q_g t i| ≤ QMax i := by
  let H := sensitivityMatrix X X'
  let φ : ℝ → Fin N → ℝ := fun s ↦ exogenousPhi R X R' X' (ρ s) (q_c s)
  let φBar : Fin N → ℝ := exogenousPhiBound R X R' X' ρBar qcBar
  have hpull : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (c : ℝ),
      ∑ j : Fin N, M i j * (c * qY j) = c * ∑ j : Fin N, M i j * qY j := fun M i c ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr_bound : ∀ s ≥ 0, ∀ i : Fin N, |r s i| ≤ μ := fun s hs i ↦ by
    have hr_eq : r s i = φ s i + (∑ j : Fin N, H i j * qPhi j) +
        y₀ s * (1 + ∑ j : Fin N, H i j * qY j) := by
      rw [hr, coordinatedResidual_apply, exogenousAggregate_apply]
      simp only [Matrix.mulVec, dotProduct, affineFeedforward_apply, mul_add,
        Finset.sum_add_distrib]
      rw [hpull]
      dsimp [H, φ]; ring
    rw [hr_eq]
    refine abs_biaffine_le_of_vertices
      (abs_le.mp (abs_exogenousPhi_le hR hX hR' hX' hExo hs i)) (hHead.mem_Icc hs) ?_
    intro φ' hφ' y₀' hy₀'
    have hrewrite :
        φ' + (∑ j : Fin N, H i j * qPhi j) + y₀' * (1 + ∑ j : Fin N, H i j * qY j) =
          φ' + y₀' + ∑ j : Fin N, H i j * (qPhi j + y₀' * qY j) := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hpull]; ring
    rw [hrewrite]; exact hFeas.abs_residual_vertex_le i hφ' hy₀'
  have hy_eq : ∀ s ≥ 0, y s = (H * G) *ᵥ z s + r s := fun s hs ↦ by
    rw [hy s hs, hqg, voltageOutput_virtualCommand_eq (φ := φ), hr]
  intro t ht i
  have hz_bound := abs_le_of_droop_invariance hτ hK hTraj hr_bound hy_eq hFeas.init_le
    hFeas.droop_bound_le ht
  have hy_bound : |y t i| ≤ ∑ j : Fin N, |(H * G) i j| * r_z j + μ := by
    simpa only [preconditionedCertificate_apply] using
      abs_voltage_le_preconditionedCertificate_of_admissible hτ hK hr_bound hTraj hy_eq
        hFeas.init_le hFeas.droop_bound_le ht i
  have hqg_bound : |q_g t i| ≤ QMax i := by
    rw [hqg, virtualCommand_apply, affineFeedforward_apply]
    have hmv : |(G *ᵥ z t) i| ≤ ∑ j : Fin N, |G i j| * |z t j| := by
      simpa only [Matrix.mulVec, dotProduct, abs_mul] using
        Finset.abs_sum_le_sum_abs (fun j ↦ G i j * z t j) Finset.univ
    have hsum : ∑ j : Fin N, |G i j| * |z t j| ≤ ∑ j : Fin N, |G i j| * r_z j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hz_bound j) (abs_nonneg _)
    have hff := abs_affine_le_of_endpoints (hHead.mem_Icc ht)
      (hFeas.abs_reserve_vertex_le i (by simp)) (hFeas.abs_reserve_vertex_le i (by simp))
    linarith [abs_add_le ((G *ᵥ z t) i) (qPhi i + y₀ t * qY i)]
  exact ⟨⟨hr_bound t ht i, hz_bound i⟩, hy_bound, hqg_bound⟩

/-- Constructive Neumann-series feasibility of the reserve-aware feedforward LP for zero
feedforward $(q_\phi, q_y) = (0, 0)$ whenever $\varrho(D|HG|) < 1$, $\mu$ covers
$\bar\phi_i + \max(|\underline y_0|, |\overline y_0|)$, and $Q^{\max}$ exceeds $|G| r_z$. -/
theorem isFeedforwardLPFeasible_zero_neumann {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℝ)
    {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) (z₀ : Fin N → ℝ) {φBar : Fin N → ℝ}
    (hφBar : ∀ i, 0 ≤ φBar i) (y₀Lo y₀Hi : ℝ) {QMax : Fin N → ℝ} {μ : ℝ}
    (hGain : HasSubunitGain d (H * G)) (hμ_nn : 0 ≤ μ)
    (hμ_bound : ∀ i : Fin N, φBar i + feederHeadUniformBound y₀Lo y₀Hi ≤ μ)
    (hQMax : ∀ i : Fin N,
      ∑ j : Fin N, |G i j| * neumannStateBound d (H * G) z₀ (fun _ ↦ μ) j ≤ QMax i) :
    IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax 0 0 μ
      (neumannStateBound d (H * G) z₀ (fun _ ↦ μ)) := by
  obtain ⟨hrz_nn, hz₀, hrz⟩ := neumannStateBound_admissible hd hGain z₀ (fun _ ↦ hμ_nn)
  rw [isFeedforwardLPFeasible_iff]
  refine ⟨fun i φ' hφ' y₀' hy₀' ↦ ?_, fun i σ _ y₀' _ ↦ ?_, hz₀, hrz, ⟨hμ_nn, hrz_nn⟩⟩
  · have hsum0 : ∑ j : Fin N, H i j * ((0 : Fin N → ℝ) j + y₀' * (0 : Fin N → ℝ) j) = 0 := by
      simp
    rw [hsum0, add_zero]
    have hφ_abs : |φ'| ≤ φBar i := by
      rcases Set.mem_insert_iff.mp hφ' with rfl | hmem
      · rw [abs_neg, abs_of_nonneg (hφBar i)]
      · rw [Set.mem_singleton_iff.mp hmem, abs_of_nonneg (hφBar i)]
    have hy₀_abs : |y₀'| ≤ feederHeadUniformBound y₀Lo y₀Hi := by
      rw [feederHeadUniformBound_apply]
      rcases Set.mem_insert_iff.mp hy₀' with rfl | hmem
      · exact le_max_left _ _
      · rw [Set.mem_singleton_iff.mp hmem]; exact le_max_right _ _
    exact abs_le.mp ((abs_add_le φ' y₀').trans ((add_le_add hφ_abs hy₀_abs).trans (hμ_bound i)))
  · simpa using hQMax i

/-- Existence of a feasible solution to the reserve-aware feedforward LP directly from
`HasSubunitGain d (H * G)` and sufficient inverter reserve capacity $Q^{\max}$. -/
theorem exists_isFeedforwardLPFeasible_of_hasSubunitGain {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℝ)
    {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) (z₀ : Fin N → ℝ) {φBar : Fin N → ℝ}
    (hφBar : ∀ i, 0 ≤ φBar i) (y₀Lo y₀Hi : ℝ) {QMax : Fin N → ℝ}
    (hGain : HasSubunitGain d (H * G))
    (hQMax :
      let μ := (if h : 0 < N then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) φBar
        else 0) + feederHeadUniformBound y₀Lo y₀Hi
      ∀ i : Fin N, ∑ j : Fin N, |G i j| * neumannStateBound d (H * G) z₀ (fun _ ↦ μ) j ≤ QMax i) :
    ∃ qPhi qY μ r_z, IsFeedforwardLPFeasible H G d z₀ φBar y₀Lo y₀Hi QMax qPhi qY μ r_z := by
  let φMax : ℝ := if h : 0 < N then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) φBar else 0
  let μ : ℝ := φMax + feederHeadUniformBound y₀Lo y₀Hi
  have hφMax_nn : 0 ≤ φMax := by
    dsimp only [φMax]; split_ifs with hpos
    · obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hpos
      exact (hφBar i₀).trans (Finset.le_sup' (f := φBar) (Finset.mem_univ i₀))
    · exact le_rfl
  have hμ_bound : ∀ i : Fin N, φBar i + feederHeadUniformBound y₀Lo y₀Hi ≤ μ := fun i ↦ by
    have hφ_le : φBar i ≤ φMax := by
      dsimp only [φMax]; split_ifs with hpos
      · exact Finset.le_sup' (f := φBar) (Finset.mem_univ i)
      · exact absurd i.pos hpos
    exact add_le_add hφ_le le_rfl
  exact ⟨0, 0, μ, neumannStateBound d (H * G) z₀ (fun _ ↦ μ),
    isFeedforwardLPFeasible_zero_neumann H G hd z₀ hφBar y₀Lo y₀Hi hGain
      (add_nonneg hφMax_nn (feederHeadUniformBound_nonneg y₀Lo y₀Hi)) hμ_bound hQMax⟩

/-- Concrete 2-bus radial distribution feeder non-vacuity witness jointly inhabiting
`IsSectorBoundedDroop`, `IsExogenousBounded`, `IsFeederHeadBounded`, `HasSubunitGain`,
`IsDroopTrajectory`, `IsFeedforwardLPFeasible`, and `feedforward_lp_certificates` under
inverse-sensitivity coordination $G = -\alpha H^{-1}$. -/
theorem exists_feedforwardLP_nonvacuous_finTwo :
    ∃ (τ R X R' X' : Fin 2 → ℝ) (K : Fin 2 → ℝ → ℝ) (d KBar : Fin 2 → ℝ)
      (ρ q_c : ℝ → Fin 2 → ℝ) (ρBar qcBar : Fin 2 → ℝ) (y₀ : ℝ → ℝ) (y₀Lo y₀Hi : ℝ)
      (G : Matrix (Fin 2) (Fin 2) ℝ) (QMax qPhi qY : Fin 2 → ℝ) (μ : ℝ) (r_z : Fin 2 → ℝ)
      (y z q_g r : ℝ → Fin 2 → ℝ),
      (∀ i, 0 < τ i) ∧ (∀ k, 0 ≤ R k) ∧ (∀ k, 0 ≤ X k) ∧ (∀ k, 0 ≤ R' k) ∧
      (∀ k, 0 ≤ X' k) ∧ IsSectorBoundedDroop K d KBar ∧
      IsExogenousBounded ρ q_c ρBar qcBar ∧ IsFeederHeadBounded y₀ y₀Lo y₀Hi ∧
      HasSubunitGain d (sensitivityMatrix X X' * G) ∧
      IsFeedforwardLPFeasible (sensitivityMatrix X X') G d (z 0)
        (exogenousPhiBound R X R' X' ρBar qcBar) y₀Lo y₀Hi QMax qPhi qY μ r_z ∧
      IsDroopTrajectory τ K y z ∧
      q_g = virtualCommand G z (affineFeedforward qPhi qY y₀) ∧
      r = coordinatedResidual (sensitivityMatrix X X') (affineFeedforward qPhi qY y₀)
        (exogenousAggregate (fun t ↦ exogenousPhi R X R' X' (ρ t) (q_c t)) y₀) ∧
      (∀ t ≥ 0, y t = voltageOutput (sensitivityMatrix X X') (q_g t)
        (exogenousPhi R X R' X' (ρ t) (q_c t)) (y₀ t)) ∧
      (∀ t ≥ 0, ∀ i : Fin 2,
        (|r t i| ≤ μ ∧ |z t i| ≤ r_z i) ∧
          |y t i| ≤ ∑ j : Fin 2, |(sensitivityMatrix X X' * G) i j| * r_z j + μ ∧
          |q_g t i| ≤ QMax i) := by
  let τ : Fin 2 → ℝ := fun _ ↦ 1
  let R : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let X : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let R' : Fin 2 → ℝ := fun _ ↦ 0
  let X' : Fin 2 → ℝ := fun _ ↦ 0
  let K : Fin 2 → ℝ → ℝ := fun _ ↦ piecewiseAffineDroop (-2) 0 0 2 1
  let d : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let KBar : Fin 2 → ℝ := fun _ ↦ 1
  let ρ : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  let q_c : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  let ρBar : Fin 2 → ℝ := fun _ ↦ 1 / 10
  let qcBar : Fin 2 → ℝ := fun _ ↦ 1 / 10
  let y₀ : ℝ → ℝ := fun _ ↦ 0
  let G : Matrix (Fin 2) (Fin 2) ℝ := -((1 : ℝ) • (sensitivityMatrix X X')⁻¹)
  let r_z : Fin 2 → ℝ := neumannStateBound d (sensitivityMatrix X X' * G) 0 (fun _ ↦ 1)
  let QMax : Fin 2 → ℝ := fun i ↦ ∑ j : Fin 2, |G i j| * r_z j + 1
  let y : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  let z : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  let q_g : ℝ → Fin 2 → ℝ := virtualCommand G z (affineFeedforward 0 0 y₀)
  let r : ℝ → Fin 2 → ℝ := coordinatedResidual (sensitivityMatrix X X')
    (affineFeedforward 0 0 y₀)
    (exogenousAggregate (fun t ↦ exogenousPhi R X R' X' (ρ t) (q_c t)) y₀)
  have hτ : ∀ i, 0 < τ i := fun _ ↦ zero_lt_one
  have hR : ∀ k, 0 ≤ R k := fun _ ↦ by norm_num [R]
  have hXpos : ∀ k, 0 < X k := fun _ ↦ by norm_num [X]
  have hX : ∀ k, 0 ≤ X k := fun k ↦ (hXpos k).le
  have hR' : ∀ k, 0 ≤ R' k := fun _ ↦ le_rfl
  have hX' : ∀ k, 0 ≤ X' k := fun _ ↦ le_rfl
  have hK : IsSectorBoundedDroop K d KBar :=
    (isSectorBoundedDroop_piecewiseAffineDroop_iff (yMin := fun _ ↦ -2) (yM := fun _ ↦ 0)
      (yN := fun _ ↦ 0) (yMax := fun _ ↦ 2) (KBar := KBar) (d := d) (fun _ ↦ by norm_num)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)).mpr fun i ↦ by norm_num [KBar, d]
  have hExo : IsExogenousBounded ρ q_c ρBar qcBar :=
    isExogenousBounded_iff.mpr ⟨fun _ ↦ by norm_num [ρBar], fun _ ↦ by norm_num [qcBar],
      fun _ _ _ ↦ by norm_num [ρ, q_c, ρBar, qcBar]⟩
  have hHead : IsFeederHeadBounded y₀ (-1 / 10) (1 / 10) :=
    isFeederHeadBounded_iff.mpr ⟨by norm_num, fun _ _ ↦ ⟨by norm_num [y₀], by norm_num [y₀]⟩⟩
  have hGain : HasSubunitGain d (sensitivityMatrix X X' * G) :=
    hasSubunitGain_neg_smul_inv (isUnit_sensitivityMatrix hXpos hX') zero_lt_one
      (fun _ ↦ by norm_num [d]) (fun _ ↦ by norm_num [d])
  have hφBar_nn : ∀ i, 0 ≤ exogenousPhiBound R X R' X' ρBar qcBar i := fun i ↦
    exogenousPhiBound_nonneg hR hX hR' hX' (fun _ ↦ by norm_num [ρBar])
      (fun _ ↦ by norm_num [qcBar]) i
  have hμ_bound : ∀ i : Fin 2,
      exogenousPhiBound R X R' X' ρBar qcBar i + feederHeadUniformBound (-1 / 10) (1 / 10) ≤ 1 := by
    intro i
    rw [exogenousPhiBound_apply, feederHeadUniformBound_apply]
    have hsub : ∀ k : Fin 2,
        R k * (∑ j ∈ Finset.Ici k, ρBar j) + X k * (∑ j ∈ Finset.Ici k, qcBar j) ≤
          R k * (∑ j : Fin 2, ρBar j) + X k * (∑ j : Fin 2, qcBar j) := fun k ↦
      add_le_add
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (f := ρBar)
          (Finset.subset_univ _) fun _ _ _ ↦ by norm_num [ρBar]) (hR k))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (f := qcBar)
          (Finset.subset_univ _) fun _ _ _ ↦ by norm_num [qcBar]) (hX k))
    have hIic : ∑ k ∈ Finset.Iic i, (R k * (∑ j ∈ Finset.Ici k, ρBar j) +
        X k * (∑ j ∈ Finset.Ici k, qcBar j)) ≤ 1 / 5 := by
      refine (Finset.sum_le_sum fun k _ ↦ hsub k).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k ↦ R k * (∑ j : Fin 2, ρBar j) + X k * (∑ j : Fin 2, qcBar j))
        (Finset.subset_univ _) fun k _ _ ↦
          add_nonneg (mul_nonneg (hR k) (Finset.sum_nonneg fun _ _ ↦ by norm_num [ρBar]))
            (mul_nonneg (hX k) (Finset.sum_nonneg fun _ _ ↦ by norm_num [qcBar]))).trans ?_
      norm_num [Fin.sum_univ_two, R, X, ρBar, qcBar]
    have hlat : 2 * R' i * ρBar i + 2 * X' i * qcBar i = 0 := by norm_num [R', X']
    have hhead_val : max |(-1 / 10 : ℝ)| |(1 / 10 : ℝ)| = 1 / 10 := by norm_num
    linarith
  have hFeas : IsFeedforwardLPFeasible (sensitivityMatrix X X') G d (z 0)
      (exogenousPhiBound R X R' X' ρBar qcBar) (-1 / 10) (1 / 10) QMax 0 0 1 r_z :=
    isFeedforwardLPFeasible_zero_neumann (sensitivityMatrix X X') G
      (fun _ ↦ by norm_num [d]) 0 hφBar_nn (-1 / 10) (1 / 10) hGain zero_le_one hμ_bound
      (fun i ↦ by dsimp only [QMax]; linarith)
  have hTraj : IsDroopTrajectory τ K y z := isDroopTrajectory_iff.mpr fun t _ i ↦ by
    have hK0 : K i (y t i) = 0 := piecewiseAffineDroop_zero (by norm_num) le_rfl le_rfl 1
    simpa [τ, z, hK0] using hasDerivAt_const t (0 : ℝ)
  have hy_eq : ∀ t ≥ 0, y t = voltageOutput (sensitivityMatrix X X') (q_g t)
      (exogenousPhi R X R' X' (ρ t) (q_c t)) (y₀ t) := fun t _ ↦ by
    have hqg0 : q_g t = 0 := by
      ext j
      rw [show q_g t = virtualCommand G z (affineFeedforward 0 0 y₀) t from rfl,
        virtualCommand_apply, affineFeedforward_apply, show z t = 0 from rfl, Matrix.mulVec_zero]
      simp
    ext i
    rw [hqg0, voltageOutput_apply, Matrix.mulVec_zero, exogenousPhi_apply]
    simp [y, y₀, ρ, q_c]
  exact ⟨τ, R, X, R', X', K, d, KBar, ρ, q_c, ρBar, qcBar, y₀, -1 / 10, 1 / 10, G, QMax, 0, 0,
    1, r_z, y, z, q_g, r, hτ, hR, hX, hR', hX', hK, hExo, hHead, hGain, hFeas, hTraj, rfl, rfl,
    hy_eq, feedforward_lp_certificates hτ hR hX hR' hX' hK hExo hHead hFeas hTraj rfl rfl hy_eq⟩

end FeedforwardSynthesis

end Papers.arxiv_2608_11141
