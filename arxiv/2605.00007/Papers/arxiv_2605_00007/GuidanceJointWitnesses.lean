module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2605_00007.Defs
public import Papers.arxiv_2605_00007.GoverningEquations
public import Papers.arxiv_2605_00007.LQGReduction
public import Papers.arxiv_2605_00007.LinearGuidance
public import Papers.arxiv_2605_00007.PWCProtocol
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2605_00007.GuidanceWitnesses
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Additional Joint Non-Vacuity Witnesses for LQG, OU Drift, Schrödinger Bridge, and Mixtures

Constructs explicit finite-dimensional non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` for
the LQG reduction, Ornstein-Uhlenbeck drift, zero-interaction Schrödinger bridge, mean-field
H-PID gauge shift, and multimodal AR(1) Gaussian mixture effective potential (`prop:lqg`,
`cor:OU`, `rem:schrodinger`, `prop:mf-hpid`, `mf_arXiv02_23_26.tex`, `arXiv:2605.00007` (v1)):

* `prop_lqg_joint_witness`: full time-varying LQG PDE/ODE equivalence, boundary conditions,
  `SigTar.PosDef`, and unique control minimizer witness for `prop_lqg`.
* `cor_OU_scalar_kappa_joint_witness`: Ornstein-Uhlenbeck drift (`κ = 1 ≠ 0`, `β = 3`) joint
  witness discharging `cor_OU_scalar_kappa` and recovering the `sinh` mean trajectory.
* `rem_schrodinger_zero_beta_joint_witness`: zero-interaction Schrödinger-bridge witness (`β = 0`,
  `Veff = 0`) discharging `rem_schrodinger_zero_beta`.
* `prop_mf_hpid_joint_witness`: non-degenerate Gaussian gauge-shift, positive PDE, and SOT
  score/marginal witness discharging `prop_mf_hpid`.
* `linearGuidance_mixture_effectivePotential_witness`: bimodal AR(1)-correlated 2-component
  Gaussian mixture verifying `effectivePotential_isotropicQuad` and strict bimodality.

See `Papers/arxiv-2605.00007/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_00007

open MeasureTheory InnerProductSpace Filter ProbabilityTheory TauCeti.PDE
open scoped RealInnerProductSpace Laplacian Matrix Gradient Topology NNReal

section AdditionalJointWitnesses

/-- **Full LQG joint non-vacuity witness (`prop:lqg`)**: on `EuclideanSpace ℝ (Fin 2)` with
$Q = 4 I$, $A = 0$, $S = 2 I$, $B = 0$, $\bar m^{(\mathrm{tar})} = (2, -1) \neq 0$,
$\Sigma_t = \frac{1 - e^{-4t}}{4} I$, $m_t = t\,\bar m^{(\mathrm{tar})}$,
$s_t = (-2t - 1)\bar m^{(\mathrm{tar})}$, and
$r_t = -3 t - \frac{1}{4} e^{-4t} + (t^2 + \frac{t}{2})\|\bar m^{(\mathrm{tar})}\|^2$,
`(S, s, r, m, Σ)` satisfies `SigTar.PosDef`, the 5 coupled LQG ODEs, the MF-HJB and KFP PDEs via
`prop_lqg`, and the unique pointwise control minimizer equivalence. -/
theorem prop_lqg_joint_witness :
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (4 : ℝ) • 1
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (2 : ℝ) • 1
    let B : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let mTar : EuclideanSpace ℝ (Fin 2) := !₂[2, -1]
    let SigTar : Matrix (Fin 2) (Fin 2) ℝ := ((1 - Real.exp (-4)) / 4) • 1
    let m : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • mTar
    let Sig : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ ((1 - Real.exp (-4 * t)) / 4) • 1
    let s : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-2 * t - 1) • mTar
    let r : ℝ → ℝ := fun t ↦ -3 * t - (1 / 4 : ℝ) * Real.exp (-4 * t) +
      (t ^ 2 + t / 2) * ‖mTar‖ ^ 2
    mTar ≠ 0 ∧ SigTar.PosDef ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        (∀ x, IsMFHJBSolutionAt
          (fun u y ↦ effectivePotential (quadMatrixPotential (Q u))
            (ProbabilityTheory.multivariateGaussian (m u) (Sig u)) y)
          (fun u y ↦ (A u).toEuclideanLin y + B u)
          (fun u y ↦ lqgCostToGo (S u) (s u) (r u) y) t x) ∧
        (∀ x, IsKFPSolutionAt (fun u y ↦ (A u).toEuclideanLin y + B u)
          (fun u y ↦ -((S u).toEuclideanLin y + s u))
          (fun u y ↦ TauCeti.Probability.multivariateGaussianPDFReal (m u) (Sig u) y) t x)) ∧
      (m 0 = 0 ∧ Sig 0 = 0 ∧ m 1 = mTar ∧ Sig 1 = SigTar ∧ SigTar.PosDef) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x u : EuclideanSpace ℝ (Fin 2),
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪u, ∇ (lqgCostToGo (S t) (s t) (r t)) x⟫ =
          -(1 / 2 : ℝ) * ‖∇ (lqgCostToGo (S t) (s t) (r t)) x‖ ^ 2 ↔
        u = -((S t).toEuclideanLin x + s t)) := by
  intro Q A S B mTar SigTar m Sig s r
  let S' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let Sig' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.exp (-4 * t) • 1
  let s' : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (-2 : ℝ) • mTar
  let m' : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ mTar
  let r' : ℝ → ℝ := fun t ↦ -3 + Real.exp (-4 * t) + (2 * t + 1 / 2) * ‖mTar‖ ^ 2
  have hSig_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (Sig t).PosDef := fun t ht ↦
    Matrix.PosDef.one.smul (by linarith [Real.exp_lt_one_iff.mpr (by linarith [ht.1] : -4 * t < 0)])
  have hQ_symm : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (Q t).IsSymm :=
    fun t _ ↦ by change (Q t)ᵀ = Q t; dsimp only [Q]; simp
  have hS_symm : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (S t).IsSymm :=
    fun t _ ↦ by change (S t)ᵀ = S t; dsimp only [S]; simp
  have hSig'_symm : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (Sig' t).IsSymm :=
    fun t _ ↦ by change (Sig' t)ᵀ = Sig' t; dsimp only [Sig']; simp
  have hs_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt s (s' t) t := fun t _ ↦
    ((((hasDerivAt_id t).const_mul (-2 : ℝ)).sub_const 1).smul_const mTar).congr_deriv
      (by dsimp only [s']; simp)
  have hr_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt r (r' t) t := fun t _ ↦
    (((((hasDerivAt_id t).const_mul (-3 : ℝ)).sub
      (((hasDerivAt_id t).const_mul (-4 : ℝ)).exp.const_mul (1 / 4 : ℝ))).add
      (((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).div_const 2)).mul_const
        (‖mTar‖ ^ 2)))).congr_deriv (by dsimp only [r']; simp; ring)
  have hSig_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ i j,
      HasDerivAt (fun u ↦ Sig u i j) (Sig' t i j) t := fun t _ i j ↦ by
    have he := (((((hasDerivAt_id t).const_mul (-4 : ℝ)).exp).const_sub 1).div_const 4).congr_deriv
      (by simp; ring)
    simpa [Sig, Sig', smul_eq_mul] using he.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  have hprop := prop_lqg (A := A) (B := B) (m := m) (Sig := Sig) (mTar := mTar) (SigTar := SigTar)
    (by simp [m]) (by simp [Sig]) (by simp [m]) (by simp [Sig, SigTar])
    hSig_pos hQ_symm hS_symm (fun _ _ ↦ Matrix.isSymm_zero) hSig'_symm
    (fun t _ i j ↦ hasDerivAt_const t (S t i j)) hs_deriv hr_deriv
    (fun t _ ↦ by simpa [m'] using (hasDerivAt_id t).smul_const mTar) hSig_deriv
  have hode : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      -S' t = Q t + S t * A t + (A t)ᵀ * S t - S t * S t ∧
      -s' t = -(Q t).toEuclideanLin (m t) + (A t)ᵀ.toEuclideanLin (s t) -
        (S t).toEuclideanLin (s t) + (S t).toEuclideanLin (B t) ∧
      -r' t = (1 / 2 : ℝ) * ⟪m t, (Q t).toEuclideanLin (m t)⟫ +
        (1 / 2 : ℝ) * (Q t * Sig t).trace + ⟪B t, s t⟫ +
        (1 / 2 : ℝ) * (S t).trace - (1 / 2 : ℝ) * ‖s t‖ ^ 2 ∧
      m' t = (A t - S t).toEuclideanLin (m t) + B t - s t ∧
      Sig' t = (A t - S t) * Sig t + Sig t * (A t - S t)ᵀ + 1 := fun t _ ↦ by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Q, A, S, S'] <;> norm_num,
      by ext i; simp [Q, A, S, B, m, s, s', Matrix.toEuclideanLin]; ring, ?_,
      by ext i; simp [A, S, B, m, m', s, Matrix.toEuclideanLin]; ring,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [A, S, Sig, Sig'] <;> ring⟩
    have hQS : (Q t * Sig t).trace = 2 * (1 - Real.exp (-4 * t)) := by
      rw [show Q t * Sig t = (1 - Real.exp (-4 * t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Sig],
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; ring
    have hS_tr : (S t).trace = 4 := by
      rw [show S t = (2 : ℝ) • 1 from rfl, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      norm_num
    have hmQ : ⟪m t, (Q t).toEuclideanLin (m t)⟫ = 4 * t ^ 2 * ‖mTar‖ ^ 2 := by
      simp [Q, m, Matrix.toEuclideanLin, inner_smul_left, inner_smul_right]; ring
    have hs_sq : ‖s t‖ ^ 2 = (-2 * t - 1) ^ 2 * ‖mTar‖ ^ 2 := by
      simp [s, norm_smul, Real.norm_eq_abs, mul_pow]
    rw [hmQ, hQS, hS_tr, hs_sq]; dsimp only [B, r']; simp [inner_zero_left]; ring
  exact ⟨fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num
      [mTar] at h0, hprop.2.1.2.2.2.2, hprop.1.mpr hode, hprop.2.1, hprop.2.2⟩

/-- **OU scalar drift joint non-vacuity witness (`cor:OU`, `κ = 1 ≠ 0`, `β = 3`)**:
on `EuclideanSpace ℝ (Fin 2)` with $\kappa = 1$, $f_t(x) = -x$, $\beta = 3$, $S = I$,
$\Sigma = \frac{1}{4} I$, $\bar m^{(\mathrm{tar})} = (2, -1) \neq 0$,
$m_t = \frac{\sinh t}{\sinh 1}\bar m^{(\mathrm{tar})}$,
$s_t = \left(-2\frac{\sinh t}{\sinh 1} - \frac{\cosh t}{\sinh 1}\right)\bar m^{(\mathrm{tar})}$,
and $r_t = -\frac{7}{4} t + \left(\frac{\sinh t \cosh t}{2 \sinh^2 1} +
\frac{\sinh^2 t}{\sinh^2 1}\right)\|\bar m^{(\mathrm{tar})}\|^2$, `(p, J)` solves KFP and MF-HJB,
satisfies all regularity hypotheses of `cor_OU_scalar_kappa`, and recovers
$m_t = \frac{\sinh t}{\sinh 1}\bar m^{(\mathrm{tar})}$. -/
theorem cor_OU_scalar_kappa_joint_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let S : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • 1
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let mTar : EuclideanSpace ℝ (Fin 2) := !₂[2, -1]
    let φ : ℝ → ℝ := fun t ↦ Real.sinh t / Real.sinh 1
    let φ' : ℝ → ℝ := fun t ↦ Real.cosh t / Real.sinh 1
    let m : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ φ t • mTar
    let s : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-2 * φ t - φ' t) • mTar
    let r : ℝ → ℝ := fun t ↦ -(7 / 4 : ℝ) * t + (φ t * φ' t / 2 + φ t ^ 2) * ‖mTar‖ ^ 2
    let p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ TauCeti.Probability.multivariateGaussianPDFReal (m t) Sig x
    let J : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ lqgCostToGo S (s t) (r t) x
    mTar ≠ 0 ∧ Sig.PosDef ∧
      (∀ t x, IsKFPSolutionAt (fun _ z ↦ A.toEuclideanLin z) (fun r' z ↦ -∇ (J r') z) p t x) ∧
      (∀ t x, IsMFHJBSolutionAt (fun r' z ↦ effectivePotentialDensity (isotropicQuadPotential 3)
        (p r') z) (fun _ z ↦ A.toEuclideanLin z) J t x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, m t = (Real.sinh (1 * t) / Real.sinh 1) • mTar) := by
  intro A S Sig mTar φ φ' m s r p J
  have hSig_pos : Sig.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)
  have hS_symm : S.IsSymm := by change Sᵀ = S; simp [S]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
  have hQ_symm : Q.IsSymm := by change Qᵀ = Q; simp [Q]
  have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t :=
    fun t ↦ (Real.hasDerivAt_sinh t).div_const (Real.sinh 1)
  have hφ'_deriv : ∀ t, HasDerivAt φ' (φ t) t :=
    fun t ↦ (Real.hasDerivAt_cosh t).div_const (Real.sinh 1)
  let m' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ φ' t • mTar
  let s' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-2 * φ' t - φ t) • mTar
  have hm_deriv : ∀ t, HasDerivAt m (m' t) t := fun t ↦ (hφ_deriv t).smul_const mTar
  have hs_deriv : ∀ t, HasDerivAt s (s' t) t := fun t ↦
    ((((hφ_deriv t).const_mul (-2 : ℝ)).sub (hφ'_deriv t)).smul_const mTar)
  have hkfp_all : ∀ t x, IsKFPSolutionAt (fun _ z ↦ A.toEuclideanLin z)
      (fun r' z ↦ -∇ (J r') z) p t x := fun t x ↦ by
    have hk := gaussian_isKFPSolutionAt (A := fun _ ↦ A) (S := fun _ ↦ S) (Sig := fun _ ↦ Sig)
      (B := fun _ ↦ 0) (s := s) (m := m) (t := t) hSig_pos (hm_deriv t)
      (fun i j ↦ hasDerivAt_const t (Sig i j))
      (by ext i; simp [A, S, m, m', s, Matrix.toEuclideanLin]; ring)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [A, S, Sig] <;> norm_num) x
    simpa [show (fun r' z ↦ -∇ (J r') z) = fun r' z ↦ -(S.toEuclideanLin z + s r') from
      funext fun r' ↦ funext fun z ↦ by rw [gradient_lqgCostToGo hS_symm],
      isKFPSolutionAt_iff] using hk
  have hveff_eq : ∀ t x, effectivePotentialDensity (isotropicQuadPotential 3) (p t) x =
      (1 / 2 : ℝ) * ⟪x - m t, Q.toEuclideanLin (x - m t)⟫ + (1 / 2 : ℝ) * (Q * Sig).trace := by
    intro t x
    obtain ⟨hμ, hp_int, hp_one, hm_eq⟩ := multivariateGaussianPDFReal_props (m t) hSig_pos
    have hcov : TauCeti.covMatrix (volume.withDensity fun y ↦ ENNReal.ofReal (p t y)) = Sig := by
      rw [hμ]; exact TauCeti.Probability.covMatrix_multivariateGaussian (m t) hSig_pos.posSemidef
    rw [effectivePotentialDensity_isotropicQuad 3
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (m t) Sig) hp_int hp_one
      (by rw [hμ]; exact ProbabilityTheory.IsGaussian.memLp_two_id) x, hm_eq, hcov,
      guidedQuadPotential_apply,
      show (1 / 2 : ℝ) * ⟪x - m t, Q.toEuclideanLin (x - m t)⟫ = (3 / 2 : ℝ) * ‖x - m t‖ ^ 2 by
        simp [Q, Matrix.toEuclideanLin, inner_smul_right]; ring,
      show (1 / 2 : ℝ) * (Q * Sig).trace = (3 / 2 : ℝ) * Sig.trace by
        rw [show Q * Sig = (3 : ℝ) • Sig from by ext i j; simp [Q], Matrix.trace_smul,
          smul_eq_mul]; ring]
  have hhjb_all : ∀ t x, IsMFHJBSolutionAt
      (fun r' z ↦ effectivePotentialDensity (isotropicQuadPotential 3) (p r') z)
      (fun _ z ↦ A.toEuclideanLin z) J t x := fun t x ↦ by
    let r' := -(7 / 4 : ℝ) + ((φ' t * φ' t + φ t * φ t) / 2 + 2 * φ t * φ' t) * ‖mTar‖ ^ 2
    have hr_deriv : HasDerivAt r r' t :=
      ((((hasDerivAt_id t).const_mul (-(7 / 4 : ℝ))).add
        (((((hφ_deriv t).mul (hφ'_deriv t)).div_const 2).add
          ((hφ_deriv t).pow 2)).mul_const (‖mTar‖ ^ 2)))).congr_deriv (by
        dsimp only [r']; simp)
    have hh := (lqg_mfhjb_iff (Q := fun _ ↦ Q) (A := fun _ ↦ A) (S := fun _ ↦ S)
      (B := fun _ ↦ 0) (s := s) (m := m) (Sig := fun _ ↦ Sig) (r := r) (t := t)
      (fun i j ↦ hasDerivAt_const t (S i j)) (hs_deriv t) hr_deriv hS_symm Matrix.isSymm_zero
      hQ_symm).mpr
      ⟨by change -(0 : Matrix (Fin 2) (Fin 2) ℝ) = _; rw [neg_zero]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Q, A, S] <;> norm_num,
       by ext i; simp [Q, A, S, m, s, s', Matrix.toEuclideanLin]; ring, by
        have hQS : (Q * Sig).trace = 3 / 2 := by
          rw [show Q * Sig = (3 / 4 : ℝ) • 1 from by
              ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Sig] <;> norm_num,
            Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; norm_num
        have hS_tr : S.trace = 2 := by
          rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; norm_num
        have hmQ : ⟪m t, Q.toEuclideanLin (m t)⟫ = 3 * φ t ^ 2 * ‖mTar‖ ^ 2 := by
          simp [Q, m, Matrix.toEuclideanLin, inner_smul_left, inner_smul_right]; ring
        have hs_sq : ‖s t‖ ^ 2 = (-2 * φ t - φ' t) ^ 2 * ‖mTar‖ ^ 2 := by
          simp [s, norm_smul, Real.norm_eq_abs, mul_pow]
        rw [hmQ, hQS, hS_tr, hs_sq]; dsimp only [r']; simp [inner_zero_left]; ring⟩ x
    rw [show (fun r' z ↦ effectivePotentialDensity (isotropicQuadPotential 3) (p r') z) =
        fun r' z ↦ (1 / 2 : ℝ) * ⟪z - m r', Q.toEuclideanLin (z - m r')⟫ +
          (1 / 2 : ℝ) * (Q * Sig).trace from funext fun r' ↦ funext (hveff_eq r')]
    simpa [isMFHJBSolutionAt_iff, J, lqgCostToGo_apply] using hh
  have hs_cd : ContDiff ℝ 2 s :=
    (((contDiff_const.mul (Real.contDiff_sinh.div_const _)).sub
      (Real.contDiff_cosh.div_const _)).smul contDiff_const)
  have hr_cd : ContDiff ℝ 2 r :=
    (contDiff_const.mul contDiff_id).add
      (((((Real.contDiff_sinh.div_const _).mul (Real.contDiff_cosh.div_const _)).div_const 2).add
        ((Real.contDiff_sinh.div_const _).pow 2)).mul contDiff_const)
  have haux := gaussian_constCov_reg_aux (-1) 1 m m' s s' r hm_deriv hs_deriv
    ((Real.continuous_cosh.div_const _).smul continuous_const)
    (((continuous_const.mul (Real.continuous_cosh.div_const _)).sub
      (Real.continuous_sinh.div_const _)).smul continuous_const) hs_cd hr_cd
  have hm_int : ∀ t, ∫ x, p t x • x = m t :=
    fun t ↦ (multivariateGaussianPDFReal_props (m t) hSig_pos).2.2.2
  have hm1 : m 1 = mTar := by
    dsimp only [m, φ]; rw [div_self (Real.sinh_pos_iff.mpr one_pos).ne', one_smul]
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r' z ↦ -∇ (J r') z
  have hA_eq : ∀ z, ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin z =
      A.toEuclideanLin z := fun z ↦ by ext i; simp [A, Matrix.toEuclideanLin]
  have hA1_eq : ∀ z, (-((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).toEuclideanLin z =
      A.toEuclideanLin z := fun z ↦ by ext i; simp [A, Matrix.toEuclideanLin]
  have hcor := cor_OU_scalar_kappa (κ := 1) one_ne_zero (fun _ ↦ (3 : ℝ)) (u := u) (J := J)
    (p := p) (m := m) (mTar := mTar) (fun _ _ ↦ rfl)
    ((Real.continuous_sinh.div_const _).smul continuous_const).continuousOn
    (fun t _ ↦ (hm_int t).symm) (by simp [m, φ]) hm1
    (fun t ht ↦ by
      obtain ⟨I_t, hI_t, bm, bd, h1, h2, h3, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩ :=
        haux t (Set.Ioo_subset_Icc_self ht)
      simp_rw [hA_eq] at h16 h17 h20 h21 h22
      exact ⟨I_t, hI_t, bm, bd, fun x ↦ by simpa only [hA1_eq] using hkfp_all t x,
        fun _ ↦ .of_forall fun q ↦ by simpa only [hA1_eq] using hhjb_all q.1 q.2, h1, h2, h3, h5,
        h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, by simpa only [hA1_eq] using h16,
        by simpa only [hA1_eq] using h17, h18, h19, by simpa only [hA1_eq] using h20,
        by simpa only [hA1_eq] using h21, by simpa only [hA1_eq] using h22, h23, h24, h25, h26, h27,
        h28, h29, h30⟩)
  exact ⟨fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num
      [mTar] at h0, hSig_pos, hkfp_all, hhjb_all, hcor⟩

/-- **Zero-interaction Schrödinger-bridge witness (`rem:schrodinger`, `β = 0`, `Veff = 0`)**:
on `EuclideanSpace ℝ (Fin 2)` with $\Sigma_t = (t + 1) I$, $m_t = t\,\bar m^{(\mathrm{tar})}$,
$J_t(x) = \langle -\bar m^{(\mathrm{tar})}, x\rangle + \frac{t}{2}\|\bar m^{(\mathrm{tar})}\|^2$,
and constant control $u_t(x) = \bar m^{(\mathrm{tar})}$, `(p, J)` solves KFP and MF-HJB,
discharges every regularity hypothesis of `rem_schrodinger_zero_beta`, and recovers linear
interpolation $m_t = t\,\bar m^{(\mathrm{tar})}$. -/
theorem rem_schrodinger_zero_beta_joint_witness :
    let Veff : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let mTar : EuclideanSpace ℝ (Fin 2) := !₂[2, -1]
    let m : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • mTar
    let Sig : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (t + 1) • 1
    let r : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t * ‖mTar‖ ^ 2
    let p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ TauCeti.Probability.multivariateGaussianPDFReal (m t) (Sig t) x
    let J : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ ⟪-mTar, x⟫ + r t
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ mTar
    mTar ≠ 0 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, (Sig t).PosDef) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, IsKFPSolutionAt 0 u p t x) ∧
      (∀ t x, IsMFHJBSolutionAt Veff 0 J t x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ∇ (Veff t) x = 0) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ ∫ x, p s x • u s x) 0 t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, m t = linearInterpolant 0 mTar t) := by
  intro Veff mTar m Sig r p J u
  have hSig_pos : ∀ τ ∈ Set.Icc (0 : ℝ) 2, (Sig τ).PosDef := fun τ hτ ↦
    Matrix.PosDef.one.smul (by linarith [hτ.1])
  have hJ_eq : ∀ τ, J τ = lqgCostToGo 0 (-mTar) (r τ) := fun τ ↦ funext fun x ↦ by
    simp [J, lqgCostToGo_apply]
  have hu_eq : ∀ τ x, u τ x = -∇ (J τ) x := fun τ x ↦ by
    rw [hJ_eq τ, gradient_lqgCostToGo Matrix.isSymm_zero]; simp [u]
  have hkfp_all : ∀ τ ∈ Set.Ioo (0 : ℝ) 2, ∀ x, IsKFPSolutionAt 0 u p τ x := fun τ hτ x ↦ by
    have hk := gaussian_isKFPSolutionAt (A := fun _ ↦ 0) (S := fun _ ↦ 0) (Sig := Sig)
      (B := fun _ ↦ 0) (s := fun _ ↦ -mTar) (m := m) (t := τ)
      (hSig_pos τ ⟨hτ.1.le, hτ.2.le⟩) (by simpa using (hasDerivAt_id τ).smul_const mTar)
      (fun i j ↦ by
        simpa [Sig, smul_eq_mul] using
          ((hasDerivAt_id τ).add_const 1).smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j))
      (by simp [Matrix.toEuclideanLin]) (by simp) x
    simpa [u, isKFPSolutionAt_iff] using hk
  have hhjb_all : ∀ τ x, IsMFHJBSolutionAt Veff 0 J τ x := fun τ x ↦ by
    have hr_d : HasDerivAt r ((1 / 2 : ℝ) * ‖mTar‖ ^ 2) τ :=
      (((hasDerivAt_id τ).const_mul (1 / 2 : ℝ)).mul_const (‖mTar‖ ^ 2)).congr_deriv (by simp)
    have hh := (lqg_mfhjb_iff (Q := fun _ ↦ 0) (A := fun _ ↦ 0) (S := fun _ ↦ 0)
      (B := fun _ ↦ 0) (s := fun _ ↦ -mTar) (m := m) (Sig := Sig) (r := r)
      (S' := (0 : Matrix (Fin 2) (Fin 2) ℝ)) (s' := (0 : EuclideanSpace ℝ (Fin 2)))
      (r' := (1 / 2 : ℝ) * ‖mTar‖ ^ 2) (t := τ)
      (fun i j ↦ hasDerivAt_const τ 0) (hasDerivAt_const τ (-mTar)) hr_d
      Matrix.isSymm_zero Matrix.isSymm_zero Matrix.isSymm_zero).mpr
      ⟨by simp, by simp, by simp [norm_neg]⟩ x
    rw [show (fun τ y ↦ lqgCostToGo 0 (-mTar) (r τ) y) = J from funext fun τ ↦ (hJ_eq τ).symm]
      at hh
    simpa [isMFHJBSolutionAt_iff, Veff] using hh
  have hmTar_norm_sq : ‖mTar‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two, mTar]
  have hmTar_norm : ‖mTar‖ ≤ 3 := by nlinarith [hmTar_norm_sq, norm_nonneg mTar]
  let cπ : ℝ := (2 * Real.pi) ^ (-(2 : ℝ) / 2)
  have hcπ_pos : 0 < cπ := Real.rpow_pos_of_pos (by positivity) _
  have hSig_inv : ∀ {τ : ℝ}, τ + 1 ≠ 0 → (Sig τ)⁻¹ = (τ + 1)⁻¹ • 1 := fun {τ} hτ ↦
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [Sig, hτ])
  have hp_eq : ∀ {τ : ℝ}, 0 < τ + 1 → ∀ x,
      p τ x = cπ * (τ + 1)⁻¹ * Real.exp (-‖x - m τ‖ ^ 2 / (2 * (τ + 1))) := fun {τ} hτ x ↦ by
    have hdet : (Sig τ).det = (τ + 1) ^ 2 := by
      rw [show Sig τ = (τ + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
        Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    have hdet_rpow : (Sig τ).det ^ (-(1 : ℝ) / 2) = (τ + 1)⁻¹ := by
      rw [hdet, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hτ.le]
    rw [show p τ = TauCeti.Probability.multivariateGaussianPDFReal (m τ) (Sig τ) from rfl,
      TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, hdet_rpow]
    dsimp only
    rw [hSig_inv hτ.ne', show ((τ + 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
        (x - m τ) = (τ + 1)⁻¹ • (x - m τ) by ext i; simp [Matrix.toEuclideanLin],
      inner_smul_right, real_inner_self_eq_norm_sq]
    congr 2
    field_simp [hτ.ne']
  have hp_nn : ∀ τ x, 0 ≤ p τ x := fun τ x ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg (m τ) (Sig τ) x
  have hp_cd : ∀ {τ : ℝ}, 0 < τ + 1 → ContDiff ℝ 2 (p τ) := fun {τ} hτ ↦ by
    rw [show p τ = fun x ↦ cπ * (τ + 1)⁻¹ * Real.exp (-(2 * (τ + 1))⁻¹ * ⟪x - m τ, x - m τ⟫) from
      funext fun x ↦ by rw [hp_eq hτ x, real_inner_self_eq_norm_sq]; congr 2; ring]
    exact contDiff_const.mul ((contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
      (contDiff_id.sub contDiff_const))).exp)
  have hgrad_p : ∀ {τ : ℝ}, 0 < τ + 1 → ∀ x,
      ∇ (p τ) x = (-p τ x / (τ + 1)) • (x - m τ) := fun {τ} hτ x ↦ by
    have hpot : ∀ z, (cπ * (τ + 1)⁻¹) * Real.exp (guidedQuadPotential (-(τ + 1)⁻¹) (m τ) z) =
        p τ z := fun z ↦ by
      rw [hp_eq hτ z, guidedQuadPotential_apply]; congr 2; field_simp [hτ.ne']
    have hg := ((Real.hasDerivAt_exp (guidedQuadPotential (-(τ + 1)⁻¹) (m τ) x)).const_mul
      (cπ * (τ + 1)⁻¹)).comp_hasGradientAt
      (hasGradientAt_guidedQuadPotential (-(τ + 1)⁻¹) (m τ) x)
    change HasGradientAt (fun z ↦
      (cπ * (τ + 1)⁻¹) * Real.exp (guidedQuadPotential (-(τ + 1)⁻¹) (m τ) z)) _ x at hg
    rw [show (fun z ↦ (cπ * (τ + 1)⁻¹) * Real.exp (guidedQuadPotential (-(τ + 1)⁻¹) (m τ) z)) =
      p τ from funext hpot] at hg
    rw [hg.gradient, hpot x, smul_smul]; congr 1; ring
  have hlap_p : ∀ {τ : ℝ}, 0 < τ + 1 → ∀ x,
      Δ (p τ) x = p τ x * (‖x - m τ‖ ^ 2 / (τ + 1) ^ 2 - 2 / (τ + 1)) := fun {τ} hτ x ↦ by
    have hnd : DifferentiableAt ℝ (fun z ↦ -p τ z / (τ + 1)) x := by
      simpa [div_eq_mul_inv] using
        ((hp_cd hτ).differentiable (by norm_num) x).neg.mul_const (τ + 1)⁻¹
    rw [← pointwiseDiv_gradient, show ∇ (p τ) = fun z ↦ (-p τ z / (τ + 1)) • (z - m τ) from
      funext (hgrad_p hτ), pointwiseDiv_smul hnd (differentiableAt_fun_id.sub_const _)]
    have hg : ∇ (fun z ↦ -p τ z / (τ + 1)) x = (-(τ + 1)⁻¹) • ∇ (p τ) x := by
      rw [show (fun z ↦ -p τ z / (τ + 1)) = (-(τ + 1)⁻¹) • p τ from
        funext fun z ↦ by simp [div_eq_mul_inv]; ring, TauCeti.gradient_const_smul (𝕜 := ℝ)]
      simp
    have hd : pointwiseDiv (fun z ↦ z - m τ) x = 2 := by
      rw [show (fun z ↦ z - m τ) = fun z ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z +
        (-m τ) from funext fun z ↦ by ext i; simp [Matrix.toEuclideanLin, sub_eq_add_neg],
        pointwiseDiv_affine_toEuclideanLin]
      simp [Matrix.trace]
    rw [hg, hgrad_p hτ x, hd, smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hτ.ne']; ring
  have hp_t_deriv : ∀ {τ : ℝ}, 0 < τ + 1 → ∀ x, HasDerivAt (fun τ' ↦ p τ' x)
      (p τ x * (-(τ + 1)⁻¹ + ⟪x - m τ, mTar⟫ / (τ + 1) +
        ‖x - m τ‖ ^ 2 / (2 * (τ + 1) ^ 2))) τ := fun {τ} hτ x ↦ by
    have hinv' : HasDerivAt (fun τ' : ℝ ↦ (τ' + 1)⁻¹) (-((τ + 1) ^ 2)⁻¹) τ :=
      (((hasDerivAt_id τ).add_const 1).inv hτ.ne').congr_deriv (by simp only [id_eq]; ring)
    have hinv : HasDerivAt (fun τ' : ℝ ↦ cπ * (τ' + 1)⁻¹) (-(cπ * (τ + 1)⁻¹ ^ 2)) τ :=
      (hinv'.const_mul cπ).congr_deriv (by rw [inv_pow]; ring)
    have hsub : HasDerivAt (fun τ' ↦ x - m τ') (-mTar) τ :=
      ((hasDerivAt_const τ x).sub ((hasDerivAt_id τ).smul_const mTar)).congr_deriv (by simp)
    have hnorm : HasDerivAt (fun τ' ↦ -‖x - m τ'‖ ^ 2) (2 * ⟪x - m τ, mTar⟫) τ := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact (hsub.inner ℝ hsub).neg.congr_deriv (by
        simp only [inner_neg_right, inner_neg_left, real_inner_comm mTar (x - m τ)]; ring)
    have hexp_arg : HasDerivAt (fun τ' ↦ -‖x - m τ'‖ ^ 2 / (2 * (τ' + 1)))
        (⟪x - m τ, mTar⟫ / (τ + 1) + ‖x - m τ‖ ^ 2 / (2 * (τ + 1) ^ 2)) τ :=
      (hnorm.div (by simpa using ((hasDerivAt_id τ).add_const 1).const_mul (2 : ℝ))
        (by positivity)).congr_deriv (by field_simp [hτ.ne']; ring)
    have hev : (fun τ' ↦ (cπ * (τ' + 1)⁻¹) * Real.exp (-‖x - m τ'‖ ^ 2 / (2 * (τ' + 1)))) =ᶠ[𝓝 τ]
        fun τ' ↦ p τ' x :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : -1 < τ)) fun τ' (hτ' : -1 < τ') ↦
        (hp_eq (by linarith) x).symm
    refine ((hinv.mul hexp_arg.exp).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [hp_eq hτ x]; field_simp [hτ.ne']; ring
  let D : ℝ := cπ * Real.exp 4
  have hD_pos : 0 ≤ D := mul_nonneg hcπ_pos.le (Real.exp_pos _).le
  have hp_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ x, p τ x ≤ D * Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) :=
    fun τ hτ x ↦ by
      have htri : ‖x‖ ≤ ‖x - m τ‖ + ‖m τ‖ := by simpa using norm_add_le (x - m τ) (m τ)
      have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - m τ‖ ^ 2 + 2 * ‖m τ‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x - m τ‖ - ‖m τ‖), norm_nonneg x]
      have hm_sq : ‖m τ‖ ^ 2 ≤ 20 := by
        rw [show m τ = τ • mTar from rfl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          hmTar_norm_sq]
        nlinarith [hτ.1, hτ.2]
      have hexp : Real.exp (-‖x - m τ‖ ^ 2 / (2 * (τ + 1))) ≤
          Real.exp 4 * Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h2τ : ‖x - m τ‖ ^ 2 / 6 ≤ ‖x - m τ‖ ^ 2 / (2 * (τ + 1)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [hτ.1]) (by linarith [hτ.2])
        rw [neg_div]
        linarith
      rw [hp_eq (by linarith [hτ.1] : 0 < τ + 1) x]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by linarith [hτ.1]))
        hcπ_pos.le) hexp (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp only [D]; ring)
  have hxm_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ x, ‖x - m τ‖ ≤ 7 * (1 + ‖x‖) := fun τ hτ x ↦ by
    have hm_le : ‖m τ‖ ≤ 6 := by
      rw [show m τ = τ • mTar from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      nlinarith [hτ.2, hmTar_norm, norm_nonneg mTar]
    linarith [norm_sub_le x (m τ), norm_nonneg x]
  have hreg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ I_t ∈ 𝓝 t, ∃ bound_m bound :
      EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x, IsKFPSolutionAt 0 u p t x) ∧ (∀ x, ∀ᶠ q in 𝓝 (t, x),
        IsMFHJBSolutionAt Veff 0 J q.1 q.2) ∧ (∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) ∧
      ContDiff ℝ 3 (J t) ∧ ContDiff ℝ 2 (p t) ∧
      (∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ p s x • x) volume) ∧
      Integrable (fun x ↦ p t x • x) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ p s x) t • x) volume ∧
      Integrable bound_m ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ p s' x) s • x‖ ≤ bound_m x) ∧
      AEStronglyMeasurable (fun x ↦
        deriv (fun s ↦ p s x) t • u t x + p t x • deriv (fun s ↦ u s x) t) volume ∧
      Integrable bound ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        ‖deriv (fun r ↦ p r x) s • u s x + p s x • deriv (fun r ↦ u r x) s‖ ≤ bound x) ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ p r x) s) ∧ (∀ᵐ x ∂volume, ∀ s ∈ I_t,
        DifferentiableAt ℝ (fun r ↦ u r x) s) ∧ Integrable (fun x ↦
        deriv (fun s ↦ p s x) t • u t x) ∧ (∀ᶠ s in 𝓝 t, Integrable (fun x ↦ p s x • u s x)) ∧
      Integrable (fun x ↦ ‖x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦
        ‖x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|) ∧ Integrable (fun x ↦
        ‖x‖ * ‖∇ (p t) x‖) ∧ Integrable (p t) ∧ Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦ ‖u t x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦
        ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • u t z) x|) ∧ Integrable (fun x ↦
        ‖fderiv ℝ (u t) x‖ * ‖p t x • u t x‖) ∧ Integrable (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖) ∧
      Integrable (fun x ↦ |p t x| * ‖fderiv ℝ (u t) x‖) ∧ Integrable (fun x ↦
        ‖u t x‖ * |Δ (p t) x|) ∧ Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖) := fun t ht ↦ by
    let I_t : Set ℝ := Set.Ioo (0 : ℝ) 2
    have hI_mem : I_t ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht.1, by linarith [ht.2]⟩
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 2 := ⟨ht.1.le, by linarith [ht.2]⟩
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    have hc12 : (0 : ℝ) < 1 / 12 := by norm_num
    have h1x : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ 1 + ‖x‖ :=
      fun x ↦ le_add_of_nonneg_right (norm_nonneg x)
    have hp_der_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ x, |deriv (fun τ' ↦ p τ' x) τ| ≤
        47 * D * (Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2) := fun τ hτ x ↦ by
      have hτ1 : 0 < τ + 1 := by linarith [hτ.1]
      have hτ_ge : 1 ≤ τ + 1 := by linarith [hτ.1]
      rw [(hp_t_deriv hτ1 x).deriv, abs_mul, abs_of_nonneg (hp_nn τ x)]
      have hB : |⟪x - m τ, mTar⟫ / (τ + 1)| ≤ 21 * (1 + ‖x‖) ^ 2 := by
        rw [abs_div, abs_of_pos hτ1]
        have hi := (div_le_self (abs_nonneg ⟪x - m τ, mTar⟫) hτ_ge).trans
          ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hxm_bd τ hτ x) hmTar_norm (norm_nonneg _) (by positivity)))
        nlinarith [h1x x]
      have hC : |‖x - m τ‖ ^ 2 / (2 * (τ + 1) ^ 2)| ≤ 25 * (1 + ‖x‖) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hd := div_le_div_of_nonneg_left (sq_nonneg ‖x - m τ‖) (by positivity : (0 : ℝ) < 2)
          (by nlinarith : 2 ≤ 2 * (τ + 1) ^ 2)
        have hsq := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hxm_bd τ hτ x) 2) (by positivity : (0 : ℝ) ≤ 2)
        nlinarith [sq_nonneg (1 + ‖x‖)]
      have hneg : |-(τ + 1)⁻¹| ≤ (1 + ‖x‖) ^ 2 := by
        rw [abs_neg, abs_inv, abs_of_pos hτ1]
        exact (inv_le_one_of_one_le₀ hτ_ge).trans (one_le_pow₀ (h1x x))
      have htri := ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add hneg hB)) hC)).trans (by linarith : _ ≤ 47 * (1 + ‖x‖) ^ 2)
      linarith [mul_le_mul (hp_bd τ hτ x) htri (abs_nonneg _) (by positivity)]
    let bnd : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (8 * (141 * D)) * (Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖ ^ 3))
    have hcont_dp : Continuous (fun x ↦ deriv (fun s ↦ p s x) t) := by
      rw [show (fun x ↦ deriv (fun s ↦ p s x) t) = fun x ↦
          p t x * (-(t + 1)⁻¹ + ⟪x - m t, mTar⟫ / (t + 1) + ‖x - m t‖ ^ 2 / (2 * (t + 1) ^ 2)) from
        funext fun x ↦ (hp_t_deriv ht1 x).deriv]
      exact (hp_cd ht1).continuous.mul ((continuous_const.add
        (((continuous_id.sub continuous_const).inner continuous_const).div_const _)).add
        (((continuous_id.sub continuous_const).norm.pow 2).div_const _))
    have hcont_gp : Continuous (∇ (p t)) := by
      rw [show ∇ (p t) = fun x ↦ (-p t x / (t + 1)) • (x - m t) from funext (hgrad_p ht1)]
      exact ((hp_cd ht1).continuous.neg.div_const _).smul (continuous_id.sub continuous_const)
    have hcont_lp : Continuous (Δ (p t)) := by
      rw [show Δ (p t) = fun x ↦ p t x * (‖x - m t‖ ^ 2 / (t + 1) ^ 2 - 2 / (t + 1)) from
        funext (hlap_p ht1)]
      exact (hp_cd ht1).continuous.mul
        ((((continuous_id.sub continuous_const).norm.pow 2).div_const _).sub continuous_const)
    have hdiv_u0 : ∀ x, pointwiseDiv (u t) x = 0 := fun x ↦ by
      rw [show u t = fun z ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z + mTar from
        funext fun z ↦ by simp [u], pointwiseDiv_affine_toEuclideanLin, Matrix.trace_zero]
    have hcont_divpu : Continuous (pointwiseDiv (fun z ↦ p t z • u t z)) := by
      rw [show pointwiseDiv (fun z ↦ p t z • u t z) =
        fun x ↦ ⟪∇ (p t) x, mTar⟫ from funext fun x ↦ by
        rw [pointwiseDiv_smul (((hp_cd ht1).of_le (by simp)).differentiable one_ne_zero x)
          (differentiableAt_const mTar), hdiv_u0, mul_zero, add_zero]]
      exact hcont_gp.inner continuous_const
    have hgrad_bd : ∀ x, |‖∇ (p t) x‖| ≤
        (7 * D) * (Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 1) := fun x ↦ by
      rw [abs_of_nonneg (norm_nonneg _), hgrad_p ht1 x, norm_smul, Real.norm_eq_abs, abs_div,
        abs_neg, abs_of_nonneg (hp_nn t x), abs_of_pos ht1, pow_one]
      have hd := div_le_self (hp_nn t x) (by linarith [ht.1] : 1 ≤ t + 1)
      linarith [mul_le_mul (hd.trans (hp_bd t ht_icc x)) (hxm_bd t ht_icc x) (norm_nonneg _)
        (by positivity)]
    have hlap_bd : ∀ x, |Δ (p t) x| ≤
        (51 * D) * (Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2) := fun x ↦ by
      rw [hlap_p ht1 x, abs_mul, abs_of_nonneg (hp_nn t x)]
      have h2t : |2 / (t + 1)| ≤ 2 := by
        rw [abs_of_pos (by positivity)]; exact div_le_self (by norm_num) (by linarith [ht.1])
      have hsq : |‖x - m t‖ ^ 2 / (t + 1) ^ 2| ≤ 49 * (1 + ‖x‖) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hd := div_le_self (sq_nonneg ‖x - m t‖) (by nlinarith [ht.1] : 1 ≤ (t + 1) ^ 2)
        linarith [pow_le_pow_left₀ (norm_nonneg _) (hxm_bd t ht_icc x) 2]
      have h12 : 1 ≤ (1 + ‖x‖) ^ 2 := one_le_pow₀ (n := 2) (h1x x)
      have hdiff : |‖x - m t‖ ^ 2 / (t + 1) ^ 2 - 2 / (t + 1)| ≤ 51 * (1 + ‖x‖) ^ 2 :=
        (abs_sub _ _).trans (by linarith)
      linarith [mul_le_mul (hp_bd t ht_icc x) hdiff (abs_nonneg _) (by positivity)]
    have hdiv_bd : ∀ x, ‖pointwiseDiv (fun z ↦ p t z • u t z) x‖ ≤
        (21 * D) * (Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 1) := fun x ↦ by
      rw [Real.norm_eq_abs,
        pointwiseDiv_smul (((hp_cd ht1).of_le (by simp)).differentiable one_ne_zero x)
          (differentiableAt_const mTar), hdiv_u0, mul_zero, add_zero, pow_one]
      have hg := hgrad_bd x; rw [abs_of_nonneg (norm_nonneg _), pow_one] at hg
      linarith [(abs_real_inner_le_norm (∇ (p t) x) mTar).trans
        (mul_le_mul hg hmTar_norm (norm_nonneg _) (by positivity))]
    have hfd_u : ∀ x, fderiv ℝ (u t) x = 0 := fun x ↦ by
      rw [show u t = fun _ ↦ mTar from rfl, fderiv_const_apply]
    have hlap_u : ∀ x, Δ (u t) x = 0 := fun x ↦ by
      rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (u t) = fun _ ↦ 0 from funext hfd_u,
        fderiv_const_apply, map_zero]
    have hpu_bd : ∀ x, ‖p t x • u t x‖ ≤
        (3 * D) * (Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 0) := fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nn t x), pow_zero, mul_one]
      linarith [mul_le_mul (hp_bd t ht_icc x) hmTar_norm (norm_nonneg _) (by positivity)]
    have hcont_pu : Continuous (fun x ↦ p t x • u t x) :=
      (hp_cd ht1).continuous.smul continuous_const
    have hx_bd : ∀ x : EuclideanSpace ℝ (Fin 2), ‖(id : _ → _) x‖ ≤ 1 * (1 + ‖x‖) ^ 1 :=
      fun x ↦ by dsimp; linarith
    have hm_c_bd : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖u t x‖ ≤ 3 * (1 + ‖x‖) ^ 0 := fun _ ↦ by
      rw [pow_zero, mul_one]; exact hmTar_norm
    have hder_u0 : ∀ s x, deriv (fun r ↦ u r x) s = 0 := fun s x ↦ by
      rw [show (fun r ↦ u r x) = fun _ ↦ mTar from rfl, deriv_const]
    refine ⟨I_t, hI_mem, bnd, bnd, hkfp_all t ⟨ht.1, by linarith [ht.2]⟩,
      fun _ ↦ .of_forall fun q ↦ hhjb_all q.1 q.2, fun _ ↦
        ((contDiff_const.inner ℝ contDiff_snd).add
          ((contDiff_const.mul contDiff_fst).mul contDiff_const) :
          ContDiff ℝ 2 (Function.uncurry J)).contDiffAt,
      (contDiff_const.inner ℝ contDiff_id).add contDiff_const, hp_cd ht1,
      Filter.eventually_of_mem hI_mem fun s hs ↦
        ((hp_cd (by linarith [hs.1])).continuous.smul continuous_id).aestronglyMeasurable,
      integrable_of_bound_exp_mul_poly (1 / 12) D hc12 hD_pos
        ((hp_cd ht1).continuous.smul continuous_id) 1 (by norm_num) fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nn t x), pow_one]
          exact (mul_le_mul (hp_bd t ht_icc x) (show ‖x‖ ≤ 1 + ‖x‖ by linarith)
            (norm_nonneg _) (by positivity)).trans_eq (by ring),
      (hcont_dp.smul continuous_id).aestronglyMeasurable,
      (integrable_exp_neg_mul_norm_sq_mul_poly hc12).const_mul (8 * (141 * D)),
      .of_forall fun x s hs ↦ by
        calc ‖deriv (fun s' ↦ p s' x) s • x‖
            = |deriv (fun s' ↦ p s' x) s| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ (47 * D * (Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2)) * (1 + ‖x‖) :=
            mul_le_mul (hp_der_bd s ⟨hs.1.le, hs.2.le⟩ x) (by linarith) (norm_nonneg _)
              (by positivity)
          _ = (47 * D) * (Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 3) := by ring
          _ ≤ (47 * D) * (Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) * (8 * (1 + ‖x‖ ^ 3))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one_add_norm_cube_le x)
              (Real.exp_pos _).le) (by positivity)
          _ ≤ bnd x := by
            have hE : 0 ≤ Real.exp (-(1 / 12 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖ ^ 3) := by positivity
            dsimp only [bnd]
            nlinarith [hD_pos],
      ((hcont_dp.smul (continuous_const (y := mTar))).aestronglyMeasurable).congr
        (.of_forall fun x ↦ by simp [u]),
      (integrable_exp_neg_mul_norm_sq_mul_poly hc12).const_mul (8 * (141 * D)),
      .of_forall fun x s hs ↦ by
        rw [hder_u0 s x, smul_zero, add_zero, norm_smul, Real.norm_eq_abs]
        have hm := mul_le_mul (hp_der_bd s ⟨hs.1.le, hs.2.le⟩ x) hmTar_norm (norm_nonneg _)
          (by positivity)
        have h23 := mul_le_mul_of_nonneg_left
          ((pow_le_pow_right₀ (h1x x) (by norm_num : 2 ≤ 3)).trans (one_add_norm_cube_le x))
          (Real.exp_pos (-(1 / 12 : ℝ) * ‖x‖ ^ 2)).le
        dsimp only [bnd]; nlinarith,
      .of_forall fun x s hs ↦ (hp_t_deriv (by linarith [hs.1]) x).differentiableAt,
      .of_forall fun x s _ ↦ differentiableAt_const mTar,
      integrable_of_bound_exp_mul_poly (1 / 12) (141 * D) hc12 (by positivity)
        (hcont_dp.smul continuous_const) 2 (by norm_num) fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (hp_der_bd t ht_icc x) hmTar_norm (norm_nonneg _)
            (by positivity)).trans_eq (by ring),
      Filter.eventually_of_mem hI_mem fun s hs ↦ integrable_of_bound_exp_mul_poly (1 / 12) (3 * D)
        hc12 (by positivity) ((hp_cd (by linarith [hs.1])).continuous.smul continuous_const) 0
        (by norm_num) fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nn s x), pow_zero, mul_one]
          exact (mul_le_mul (hp_bd s ⟨hs.1.le, hs.2.le⟩ x) hmTar_norm (norm_nonneg _)
            (by positivity)).trans_eq (by ring),
      integrable_norm_mul_norm hc12 zero_le_one (by positivity) continuous_id hcont_pu 1 0
        (by norm_num) hx_bd hpu_bd,
      by simpa only [Real.norm_eq_abs, id_eq] using integrable_norm_mul_norm hc12 zero_le_one
          (by positivity) continuous_id hcont_divpu 1 1 (by norm_num) hx_bd hdiv_bd,
      integrable_norm_mul_norm hc12 zero_le_one (by positivity : 0 ≤ 7 * D) continuous_id hcont_gp
        1 1 (by norm_num) hx_bd fun x ↦ by
          have := hgrad_bd x; rwa [abs_of_nonneg (norm_nonneg _)] at this,
      (multivariateGaussianPDFReal_props (m t) (hSig_pos t ht_icc)).2.1,
      by simpa only [Real.norm_eq_abs, id_eq] using integrable_norm_mul_norm hc12 zero_le_one
          (by positivity : 0 ≤ 51 * D) continuous_id hcont_lp 1 2 (by norm_num) hx_bd
          fun x ↦ by rw [Real.norm_eq_abs]; exact hlap_bd x,
      integrable_norm_mul_norm hc12 (by norm_num) (by positivity)
        (continuous_const (y := mTar)) hcont_pu 0 0 (by norm_num) hm_c_bd hpu_bd,
      by simpa only [Real.norm_eq_abs] using integrable_norm_mul_norm hc12 (by norm_num)
          (by positivity) (continuous_const (y := mTar)) hcont_divpu 0 1 (by norm_num) hm_c_bd
          hdiv_bd,
      by simp_rw [hfd_u, norm_zero, zero_mul]; exact integrable_zero _ _ _,
      integrable_norm_mul_norm hc12 (by norm_num) (by positivity : 0 ≤ 7 * D)
        (continuous_const (y := mTar)) hcont_gp 0 1 (by norm_num) hm_c_bd fun x ↦ by
          have := hgrad_bd x; rwa [abs_of_nonneg (norm_nonneg _)] at this,
      by simp_rw [hfd_u, norm_zero, mul_zero]; exact integrable_zero _ _ _,
      by simpa only [Real.norm_eq_abs] using integrable_norm_mul_norm hc12 (by norm_num)
          (by positivity : 0 ≤ 51 * D) (continuous_const (y := mTar)) hcont_lp 0 2 (by norm_num)
          hm_c_bd fun x ↦ by rw [Real.norm_eq_abs]; exact hlap_bd x,
      by simp_rw [hlap_u, norm_zero, mul_zero]; exact integrable_zero _ _ _⟩
  have hrem := rem_schrodinger_zero_beta (E := EuclideanSpace ℝ (Fin 2)) (Veff := Veff) (u := u)
    (J := J) (p := p) (m := m) (mIn := 0) (mTar := mTar) hu_eq (fun _ _ _ ↦ rfl)
    (continuous_id.smul continuous_const).continuousOn
    (fun t ht ↦ ((multivariateGaussianPDFReal_props (m t)
      (hSig_pos t ⟨ht.1.le, by linarith [ht.2]⟩)).2.2.2).symm)
    (by simp [m]) (by simp [m]) hreg
  exact ⟨fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num
      [mTar] at h0, fun t ht ↦ hSig_pos t ⟨ht.1, by linarith [ht.2]⟩,
    fun t ht ↦ hkfp_all t ⟨ht.1, by linarith [ht.2]⟩, hhjb_all, hrem.1, hrem.2.1, hrem.2.2⟩

private lemma mf_hpid_ptar_eq_aux (m₀ y : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Probability.multivariateGaussianPDFReal m₀ ((1 / 2 : ℝ) • 1) y =
      Real.pi⁻¹ * Real.exp (-‖y - m₀‖ ^ 2) := by
  let Sig : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hSig_inv : Sig⁻¹ = (2 : ℝ) • 1 :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Sig])
  have hSig_det : Sig.det = 1 / 4 := by
    rw [show Sig = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have hdet_rpow : Sig.det ^ (-(1 : ℝ) / 2) = 2 := by
    rw [hSig_det, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2pi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    simp [Real.rpow_neg_one]
  have hquad : ⟪y - m₀, Sig⁻¹.toEuclideanLin (y - m₀)⟫ = 2 * ‖y - m₀‖ ^ 2 := by
    rw [hSig_inv, show ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (y - m₀) =
      (2 : ℝ) • (y - m₀) by ext i; simp [Matrix.toEuclideanLin],
      inner_smul_right, real_inner_self_eq_norm_sq]
  change TauCeti.Probability.multivariateGaussianPDFReal m₀ Sig y = _
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, h2pi, hdet_rpow]
  dsimp only
  rw [hquad, show -(2 * ‖y - m₀‖ ^ 2) / 2 = -‖y - m₀‖ ^ 2 by ring, mul_inv]
  ring

private lemma mf_hpid_sotPsi_closed_form_aux (m₀ : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : s < 1) (z : EuclideanSpace ℝ (Fin 2)) :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let ptar : EuclideanSpace ℝ (Fin 2) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal m₀ Sig
    let Gplus1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ greenPlusGaussian 2 0 (Real.exp (-2 * 1)) m₀ y
    let Gminus : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun r w y ↦ greenMinusGaussian (pwcAMinusTerminal 4 r) (pwcBMinusTerminal 4 r)
        (pwcCMinusTerminal 4 r) 0 0 (Real.sinh (2 * (1 - r)))⁻¹ m₀ w y
    sotPsi ptar (Gminus s) Gplus1 z =
      greenMinusGaussian (2 * Real.tanh (2 * (1 - s))) 0 0 0 0
        (Real.exp 2 / Real.cosh (2 * (1 - s))) m₀ z 0 := by
  intro Sig ptar Gplus1 Gminus
  let u : ℝ := 2 * (1 - s)
  have hu_pos : 0 < u := by linarith
  have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
  have hch_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let a : ℝ := pwcAMinusTerminal 4 s
  let b : ℝ := pwcBMinusTerminal 4 s
  have ha_eq : a = 2 * Real.cosh u / Real.sinh u := by
    simp only [a, pwcAMinusTerminal_apply, hsqrt4]
    rfl
  have hb_eq : b = 2 / Real.sinh u := by
    simp only [b, pwcBMinusTerminal_apply, hsqrt4]
    rfl
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  let Siga : Matrix (Fin 2) (Fin 2) ℝ := a⁻¹ • 1
  let μ : EuclideanSpace ℝ (Fin 2) := m₀ + (b / a) • (z - m₀)
  have hSiga_pos : Siga.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr ha_pos)
  have hSiga_inv : Siga⁻¹ = a • 1 := Matrix.inv_eq_right_inv
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Siga, Matrix.mul_apply, ha_pos.ne'])
  have hSiga_det : Siga.det = a⁻¹ ^ 2 := by
    rw [show Siga = a⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hSiga_det_rpow : Siga.det ^ (-(1 : ℝ) / 2) = a := by
    rw [hSiga_det, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr ha_pos.le)]
    norm_num
    rw [Real.rpow_neg_one, inv_inv]
  have h2pi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    simp [Real.rpow_neg_one]
  have hpdf_eq : ∀ y,
      TauCeti.Probability.multivariateGaussianPDFReal μ Siga y =
        (2 * Real.pi)⁻¹ * a * Real.exp (-(a / 2) * ‖y - μ‖ ^ 2) := fun y ↦ by
    have hq : ⟪y - μ, Siga⁻¹.toEuclideanLin (y - μ)⟫ = a * ‖y - μ‖ ^ 2 := by
      rw [hSiga_inv, show (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (y - μ) =
        a • (y - μ) by ext i; simp [Matrix.toEuclideanLin],
        inner_smul_right, real_inner_self_eq_norm_sq]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, h2pi, hSiga_det_rpow]
    dsimp only
    rw [hq]
    congr 2; ring
  have hexp_eq : ∀ y,
      -(a / 2) * ‖z - m₀‖ ^ 2 + b * ⟪z - m₀, y - m₀⟫ - (a / 2) * ‖y - m₀‖ ^ 2 =
        -Real.tanh u * ‖z - m₀‖ ^ 2 + (-(a / 2) * ‖y - μ‖ ^ 2) := fun y ↦ by
    have hsub : y - μ = (y - m₀) - (b / a) • (z - m₀) := by dsimp only [μ]; abel
    have hnorm : ‖y - μ‖ ^ 2 =
        ‖y - m₀‖ ^ 2 - 2 * (b / a) * ⟪z - m₀, y - m₀⟫ + (b / a) ^ 2 * ‖z - m₀‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm (y - m₀) (z - m₀)]
      ring
    have hab : (a - b ^ 2 / a) / 2 = Real.tanh u := by
      have hcs := Real.cosh_sq_sub_sinh_sq u
      rw [ha_eq, hb_eq, Real.tanh_eq_sinh_div_cosh]
      field_simp [hsh_pos.ne', hch_pos.ne']
      linear_combination hcs
    rw [hnorm, ← hab]
    field_simp [ha_pos.ne']
    ring
  have hpref : (Real.exp 2 / Real.pi) * ((Real.sinh u)⁻¹ * (2 * Real.pi / a)) =
      Real.exp 2 / Real.cosh u := by
    rw [ha_eq]
    field_simp [hsh_pos.ne', hch_pos.ne', Real.pi_ne_zero]
  have hint_eq : ∀ y, ptar y * (Gminus s z y / Gplus1 y) =
      ((Real.exp 2 / Real.cosh u) * Real.exp (-Real.tanh u * ‖z - m₀‖ ^ 2)) *
        TauCeti.Probability.multivariateGaussianPDFReal μ Siga y := fun y ↦ by
    have hpt : ptar y = Real.pi⁻¹ * Real.exp (-‖y - m₀‖ ^ 2) := mf_hpid_ptar_eq_aux m₀ y
    have hgp : Gplus1 y = Real.exp (-2) * Real.exp (-‖y - m₀‖ ^ 2) := by
      simp only [Gplus1, greenPlusGaussian_apply, inner_zero_left, add_zero]; ring_nf
    have hratio : ptar y / Gplus1 y = Real.exp 2 / Real.pi := by
      rw [hpt, hgp]
      field_simp [Real.exp_ne_zero]
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero 2)]
    have hgm : Gminus s z y =
        (Real.sinh u)⁻¹ * Real.exp (-Real.tanh u * ‖z - m₀‖ ^ 2) *
          Real.exp (-(a / 2) * ‖y - μ‖ ^ 2) := by
      simp only [Gminus, greenMinusGaussian_apply, pwcCMinusTerminal_eq_pwcAMinusTerminal,
        inner_zero_left, add_zero, show pwcAMinusTerminal 4 s = a from rfl,
        show pwcBMinusTerminal 4 s = b from rfl, show 2 * (1 - s) = u from rfl]
      rw [hexp_eq y, Real.exp_add, mul_assoc]
    rw [show ptar y * (Gminus s z y / Gplus1 y) = (ptar y / Gplus1 y) * Gminus s z y by ring,
      hratio, hgm, hpdf_eq y, ← hpref]
    field_simp [Real.pi_ne_zero, ha_pos.ne']
  rw [sotPsi_def]
  simp_rw [hint_eq]
  rw [integral_const_mul, (multivariateGaussianPDFReal_props μ hSiga_pos).2.2.1, mul_one]
  simp only [greenMinusGaussian_apply, zero_div, zero_mul, sub_zero, add_zero, inner_zero_left,
    show 2 * (1 - s) = u from rfl]
  congr 2
  ring

private lemma mf_hpid_psiExact_pde_aux (m₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let ψExact : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s z ↦
      greenMinusGaussian (2 * Real.tanh (2 * (1 - s))) 0 0 0 0
        (Real.exp 2 / Real.cosh (2 * (1 - s))) m₀ z 0
    IsLinearHJBSolutionAt (fun _ z ↦ guidedQuadPotential 4 m₀ z) (fun _ _ ↦ 0) ψExact t x ∧
      DifferentiableAt ℝ (fun s ↦ ψExact s x) t ∧
      ContDiffAt ℝ 2 (ψExact t) x := by
  intro ψExact
  let aMinus : ℝ → ℝ := fun s ↦ 2 * Real.tanh (2 * (1 - s))
  let ZMinus : ℝ → ℝ := fun s ↦ Real.exp 2 / Real.cosh (2 * (1 - s))
  have hu : HasDerivAt (fun s ↦ 2 * (1 - s)) (-2) t :=
    (((hasDerivAt_id t).const_sub 1).const_mul 2).congr_deriv (by ring)
  have haMinus : HasDerivAt aMinus (aMinus t ^ 2 - 4) t := by
    have hch : Real.cosh (2 * (1 - t)) ≠ 0 := (Real.cosh_pos _).ne'
    have hsh_d := (Real.hasDerivAt_sinh (2 * (1 - t))).comp t hu
    have hch_d := (Real.hasDerivAt_cosh (2 * (1 - t))).comp t hu
    have hq : HasDerivAt aMinus _ t := ((hsh_d.div hch_d hch).const_mul 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [aMinus, Real.tanh_eq_sinh_div_cosh]; rfl)
    refine hq.congr_deriv ?_
    simp only [aMinus, Function.comp_apply, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have hZMinus : HasDerivAt ZMinus
      (((Fintype.card (Fin 2) : ℝ) / 2 * aMinus t -
        (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) * ZMinus t) t := by
    have hch : Real.cosh (2 * (1 - t)) ≠ 0 := (Real.cosh_pos _).ne'
    have hch_d := (Real.hasDerivAt_cosh (2 * (1 - t))).comp t hu
    refine ((hasDerivAt_const t (Real.exp 2)).div hch_d hch).congr_deriv ?_
    simp only [Function.comp_apply, Fintype.card_fin, Nat.cast_ofNat, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, aMinus, ZMinus,
      Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have hpde := greenMinusGaussian_isLinearHJBSolutionAt m₀ 4 aMinus (fun _ ↦ 0) (fun _ ↦ 0)
    ZMinus (fun _ ↦ 0) (fun _ ↦ 0) t haMinus (by simpa using hasDerivAt_const t (0 : ℝ))
    (by simpa using hasDerivAt_const t (0 : ℝ))
    (by simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)))
    (by simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))) hZMinus x 0
  have hdt : DifferentiableAt ℝ (fun s ↦ ψExact s x) t := by
    rw [show (fun s ↦ ψExact s x) = fun s ↦ ZMinus s * Real.exp (-(aMinus s / 2) * ‖x - m₀‖ ^ 2)
      from funext fun s ↦ by
        simp only [ψExact, greenMinusGaussian_apply, zero_div, zero_mul, sub_zero, add_zero,
          inner_zero_left]
        dsimp only [aMinus, ZMinus]]
    exact hZMinus.differentiableAt.mul
      ((haMinus.differentiableAt.div_const 2).neg.mul_const (‖x - m₀‖ ^ 2)).exp
  have hcd : ContDiffAt ℝ 2 (ψExact t) x := by
    rw [show ψExact t = fun z ↦ ZMinus t * Real.exp (-(aMinus t / 2) * ⟪z - m₀, z - m₀⟫)
      from funext fun z ↦ by
        simp only [ψExact, greenMinusGaussian_apply, zero_div, zero_mul, sub_zero, add_zero,
          inner_zero_left, real_inner_self_eq_norm_sq]
        dsimp only [aMinus, ZMinus]]
    exact (contDiff_const.mul ((contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
      (contDiff_id.sub contDiff_const))).exp)).contDiffAt
  exact ⟨hpde, hdt, hcd⟩

private lemma mf_hpid_Gminus_Gplus_pde_aux (m₀ : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : t < 1) (x y : EuclideanSpace ℝ (Fin 2)) :
    let Gplus : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s z ↦ greenPlusGaussian 2 0 (Real.exp (-2 * s)) m₀ z
    let Gminus : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s z w ↦ greenMinusGaussian (pwcAMinusTerminal 4 s) (pwcBMinusTerminal 4 s)
        (pwcCMinusTerminal 4 s) 0 0 (Real.sinh (2 * (1 - s)))⁻¹ m₀ z w
    IsForwardGreenSolutionAt (fun _ z ↦ guidedQuadPotential 4 m₀ z) (fun _ _ ↦ 0) Gplus t x ∧
      DifferentiableAt ℝ (fun s ↦ Gplus s x) t ∧
      ContDiffAt ℝ 2 (Gplus t) x ∧
      IsLinearHJBSolutionAt (fun _ z ↦ guidedQuadPotential 4 m₀ z) (fun _ _ ↦ 0)
        (fun s z ↦ Gminus s z y) t x := by
  intro Gplus Gminus
  have hZPlus : HasDerivAt (fun s ↦ Real.exp (-2 * s))
      ((-(Fintype.card (Fin 2) : ℝ) / 2 * 2 +
        (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) * Real.exp (-2 * t)) t := by
    refine (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).congr_deriv ?_
    simp
    ring
  have haPlus : HasDerivAt (fun _ : ℝ ↦ (2 : ℝ)) (4 - (2 : ℝ) ^ 2) t :=
    (hasDerivAt_const t (2 : ℝ)).congr_deriv (by norm_num)
  have hGp_pde := greenPlusGaussian_isForwardGreenSolutionAt m₀ 4 (fun _ ↦ 2)
    (fun s ↦ Real.exp (-2 * s)) (fun _ ↦ 0) t haPlus
    (by simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))) hZPlus x
  have hGp_t : DifferentiableAt ℝ (fun s ↦ Gplus s x) t := by
    rw [show (fun s ↦ Gplus s x) = fun s ↦ Real.exp (-2 * s) * Real.exp (-‖x - m₀‖ ^ 2)
      from funext fun s ↦ by
        simp only [Gplus, greenPlusGaussian_apply, inner_zero_left, add_zero]
        ring_nf]
    exact (((differentiableAt_fun_id (𝕜 := ℝ)).const_mul (-2 : ℝ)).exp).mul_const _
  have hGp_x : ContDiffAt ℝ 2 (Gplus t) x := by
    rw [show Gplus t = fun z ↦ Real.exp (-2 * t) * Real.exp (-⟪z - m₀, z - m₀⟫)
      from funext fun z ↦ by
        simp only [Gplus, greenPlusGaussian_apply, inner_zero_left, add_zero,
          real_inner_self_eq_norm_sq]
        ring_nf]
    exact (contDiff_const.mul (((contDiff_id.sub contDiff_const).inner ℝ
      (contDiff_id.sub contDiff_const)).neg.exp)).contDiffAt
  have hsh_ne : Real.sinh (2 * (1 - t)) ≠ 0 := Real.sinh_ne_zero.mpr (by linarith)
  have hu : HasDerivAt (fun s ↦ 2 * (1 - s)) (-2) t :=
    (((hasDerivAt_id t).const_sub 1).const_mul 2).congr_deriv (by ring)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hZMinus : HasDerivAt (fun s ↦ (Real.sinh (2 * (1 - s)))⁻¹)
      (((Fintype.card (Fin 2) : ℝ) / 2 * pwcAMinusTerminal 4 t -
        (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) *
        (Real.sinh (2 * (1 - t)))⁻¹) t := by
    have hsh_d := (Real.hasDerivAt_sinh (2 * (1 - t))).comp t hu
    refine (hsh_d.inv hsh_ne).congr_deriv ?_
    simp only [Function.comp_apply, Fintype.card_fin, Nat.cast_ofNat, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, pwcAMinusTerminal_apply,
      hsqrt4]
    field_simp
  have hGm_pde := greenMinusGaussian_isLinearHJBSolutionAt m₀ 4 (pwcAMinusTerminal 4)
    (pwcBMinusTerminal 4) (pwcCMinusTerminal 4) (fun s ↦ (Real.sinh (2 * (1 - s)))⁻¹)
    (fun _ ↦ 0) (fun _ ↦ 0) t (pwcAMinusTerminal_hasDerivAt (by norm_num) ht)
    (pwcBMinusTerminal_hasDerivAt (by norm_num) ht)
    (pwcCMinusTerminal_hasDerivAt (by norm_num) ht)
    (by simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)))
    (by simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))) hZMinus x y
  exact ⟨hGp_pde, hGp_t, hGp_x, hGm_pde⟩

/-- **Mean-field H-PID gauge-shift witness (`prop:mf-hpid`)**:
on `EuclideanSpace ℝ (Fin 2)` with $\beta = 4$, $p_t = \mathcal{N}((1, 0), \frac{1}{2} I)$,
$c_t = 2$, $f = 0$, $G_t^{(+)}(z) = e^{-2t - \|z - m_0\|^2}$, PWC terminal backward Green
kernel $G_t^{(-)}(z; y)$, SOT backward potential $\psi_t(z) = \int p^{(\mathrm{tar})}(y)
\frac{G_t^{(-)}(z; y)}{G_1^{(+)}(y)}\,\mathrm{d}y$, $t = \frac{1}{2}$, and $x = (0, 1)$,
establishes non-degeneracy, positive PDE truth for both sides of `IsLinearHJBSolutionAt` and
`IsForwardGreenSolutionAt` (as well as `IsMFHJBSolutionAt` and `IsKFPSolutionAt`), and all
five conclusions of `prop_mf_hpid`. -/
theorem prop_mf_hpid_joint_witness :
    let m₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let β : ℝ → ℝ := fun _ ↦ 4
    let p : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ ProbabilityTheory.multivariateGaussian m₀ Sig
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    let Gplus : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s z ↦ greenPlusGaussian 2 0 (Real.exp (-2 * s)) m₀ z
    let ptar : EuclideanSpace ℝ (Fin 2) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal m₀ Sig
    let Gminus : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s z y ↦ greenMinusGaussian (pwcAMinusTerminal 4 s) (pwcBMinusTerminal 4 s)
        (pwcCMinusTerminal 4 s) 0 0 (Real.sinh (2 * (1 - s)))⁻¹ m₀ z y
    let Gplus1 : EuclideanSpace ℝ (Fin 2) → ℝ := Gplus 1
    let ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s z ↦ sotPsi ptar (Gminus s) Gplus1 z
    let ψ₀ : ℝ := ψ 0 0
    let t : ℝ := 1 / 2
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let c : ℝ → ℝ := fun s ↦ (β s / 2) * (TauCeti.covMatrix (p s)).trace
    m₀ ≠ 0 ∧ x ≠ m₀ ∧ Sig.PosDef ∧ c t = 2 ∧
      (∀ y, 0 < ptar y) ∧
      (0 < Gplus t x ∧ Gplus t x ≠ Gplus t m₀) ∧
      (∀ y, 0 < Gminus t x y) ∧ Gminus t x m₀ ≠ Gminus t x !₂[2, 1] ∧
      (0 < ψ t x ∧ ψ t x ≠ ψ t m₀) ∧
      sotScore ptar (Gminus t) Gplus1 x ≠ 0 ∧
      0 < greenMarginalDensity (Gplus t) (ψ t) ψ₀ x ∧
      IsLinearHJBSolutionAt
        (fun s z ↦ effectivePotential (isotropicQuadPotential (β s)) (p s) z) f
        (fun s z ↦ Real.exp (-∫ r in s..1, c r) * ψ s z) t x ∧
      IsLinearHJBSolutionAt
        (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f ψ t x ∧
      (∀ y, IsLinearHJBSolutionAt
        (fun s z ↦ guidedQuadPotential (β s) (∫ y', y' ∂(p s)) z) f
        (fun s z ↦ Gminus s z y) t x) ∧
      IsForwardGreenSolutionAt
        (fun s z ↦ effectivePotential (isotropicQuadPotential (β s)) (p s) z) f
        (fun s z ↦ Real.exp (-∫ r in (0 : ℝ)..s, c r) * Gplus s z) t x ∧
      IsForwardGreenSolutionAt
        (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f Gplus t x ∧
      IsMFHJBSolutionAt
        (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f
        (fun s z ↦ -Real.log (ψ s z)) t x ∧
      IsKFPSolutionAt f (fun s z ↦ scoreFromPsi (ψ s) z)
        (fun s z ↦ greenMarginalDensity (Gplus s) (ψ s) ψ₀ z) t x ∧
      effectivePotential (isotropicQuadPotential (β t)) (p t) x =
        guidedQuadPotential (β t) (∫ y, y ∂(p t)) x + c t ∧
      (IsLinearHJBSolutionAt
          (fun s z ↦ effectivePotential (isotropicQuadPotential (β s)) (p s) z) f
          (fun s z ↦ Real.exp (-∫ r in s..1, c r) * ψ s z) t x ↔
        IsLinearHJBSolutionAt
          (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f ψ t x) ∧
      (IsForwardGreenSolutionAt
          (fun s z ↦ effectivePotential (isotropicQuadPotential (β s)) (p s) z) f
          (fun s z ↦ Real.exp (-∫ r in (0 : ℝ)..s, c r) * Gplus s z) t x ↔
        IsForwardGreenSolutionAt
          (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f Gplus t x) ∧
      sotScore ptar (fun z y ↦ Real.exp (-∫ r in t..1, c r) * Gminus t z y)
          (fun y ↦ Real.exp (-∫ r in (0 : ℝ)..1, c r) * Gplus1 y) x =
        sotScore ptar (Gminus t) Gplus1 x ∧
      greenMarginalDensity
          (fun z ↦ Real.exp (-∫ r in (0 : ℝ)..t, c r) * Gplus t z)
          (fun z ↦ Real.exp (-∫ r in t..1, c r) * ψ t z)
          (Real.exp (-∫ r in (0 : ℝ)..1, c r) * ψ₀) x =
        greenMarginalDensity (Gplus t) (ψ t) ψ₀ x := by
  intro m₀ Sig β p f Gplus ptar Gminus Gplus1 ψ ψ₀ t x c
  have hSig_pos : Sig.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hm_mean : ∀ s, ∫ y, y ∂(p s) = m₀ := fun s ↦
    ProbabilityTheory.integral_id_multivariateGaussian
  have hc_eq : ∀ s, c s = 2 := fun s ↦ by
    dsimp only [c, β, p]
    rw [TauCeti.Probability.covMatrix_multivariateGaussian m₀ hSig_pos.posSemidef,
      show Sig = (1 / 2 : ℝ) • 1 from rfl, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    norm_num
  have hc_fun : c = fun _ ↦ (2 : ℝ) := funext hc_eq
  have hc_int0 : IntervalIntegrable c volume 0 t := by rw [hc_fun]; exact intervalIntegrable_const
  have hc_int1 : IntervalIntegrable c volume t 1 := by rw [hc_fun]; exact intervalIntegrable_const
  have hc_meas : StronglyMeasurableAtFilter c (𝓝 t) volume := by
    rw [hc_fun]
    exact (stronglyMeasurable_const :
      StronglyMeasurable (fun _ : ℝ ↦ (2 : ℝ))).stronglyMeasurableAtFilter
  have hc_cont : ContinuousAt c t := by rw [hc_fun]; exact continuousAt_const
  let ψExact : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s z ↦
    greenMinusGaussian (2 * Real.tanh (2 * (1 - s))) 0 0 0 0
      (Real.exp 2 / Real.cosh (2 * (1 - s))) m₀ z 0
  have hψ_eq : ∀ {s : ℝ}, s < 1 → ∀ z, ψ s z = ψExact s z :=
    fun hs z ↦ mf_hpid_sotPsi_closed_form_aux m₀ hs z
  have ht1 : t < 1 := by norm_num [t]
  have hψ_t_fun : ψ t = ψExact t := funext (hψ_eq ht1)
  have hψ_ev : (fun s ↦ ψ s x) =ᶠ[𝓝 t] fun s ↦ ψExact s x :=
    Filter.eventually_of_mem (Iio_mem_nhds (a := (1 : ℝ)) ht1) fun s hs ↦ hψ_eq hs x
  obtain ⟨hψEx_pde, hψEx_t, hψEx_x⟩ := mf_hpid_psiExact_pde_aux m₀ t x
  have hψ_t : DifferentiableAt ℝ (fun s ↦ ψ s x) t := hψEx_t.congr_of_eventuallyEq hψ_ev
  have hψ_x : ContDiffAt ℝ 2 (ψ t) x := by rw [hψ_t_fun]; exact hψEx_x
  have hVguid_eq : (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) =
      fun _ z ↦ guidedQuadPotential 4 m₀ z := by
    ext s z; rw [hm_mean s]
  have hf_eq : f = fun _ _ ↦ 0 := rfl
  have hψ_pde_guid : IsLinearHJBSolutionAt
      (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f ψ t x := by
    rw [hVguid_eq, hf_eq]
    rw [isLinearHJBSolutionAt_iff] at hψEx_pde ⊢
    rw [hψ_ev.deriv_eq, hψ_t_fun]
    exact hψEx_pde
  have hGm_pde_guid : ∀ y, IsLinearHJBSolutionAt
      (fun s z ↦ guidedQuadPotential (β s) (∫ y', y' ∂(p s)) z) f
      (fun s z ↦ Gminus s z y) t x := fun y ↦ by
    rw [hVguid_eq, hf_eq]
    exact (mf_hpid_Gminus_Gplus_pde_aux m₀ ht1 x y).2.2.2
  obtain ⟨hGp_pde, hGp_t, hGp_x, _⟩ := mf_hpid_Gminus_Gplus_pde_aux m₀ ht1 x 0
  have hGp_pde_guid : IsForwardGreenSolutionAt
      (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f Gplus t x := by
    rw [hVguid_eq, hf_eq]; exact hGp_pde
  have hψ_val : ∀ {s : ℝ}, s < 1 → ∀ z,
      ψ s z = (Real.exp 2 / Real.cosh (2 * (1 - s))) *
        Real.exp (-Real.tanh (2 * (1 - s)) * ‖z - m₀‖ ^ 2) := fun hs z ↦ by
    rw [hψ_eq hs z]
    simp only [ψExact, greenMinusGaussian_apply, zero_div, zero_mul, sub_zero, add_zero,
      inner_zero_left]
    congr 2
    ring
  have hψ_pos : ∀ {s : ℝ}, s < 1 → ∀ z, 0 < ψ s z := fun hs z ↦ by
    rw [hψ_val hs z]
    exact mul_pos (div_pos (Real.exp_pos _) (Real.cosh_pos _)) (Real.exp_pos _)
  have hsot_ne : sotPsi ptar (Gminus t) Gplus1 x ≠ 0 := (hψ_pos ht1 x).ne'
  have hsot_cont : ContinuousAt (sotPsi ptar (Gminus t) Gplus1) x := hψ_x.continuousAt
  have hm_prop := prop_mf_hpid β p f ψ Gplus ptar Gplus1 Gminus ψ₀ t x
    ProbabilityTheory.IsGaussian.memLp_two_id hc_int0 hc_int1 hc_meas hc_cont
    hψ_t hψ_x hGp_t hGp_x (differentiableAt_const _) hsot_ne hsot_cont
  have hψ_pde_eff : IsLinearHJBSolutionAt
      (fun s z ↦ effectivePotential (isotropicQuadPotential (β s)) (p s) z) f
      (fun s z ↦ Real.exp (-∫ r in s..1, c r) * ψ s z) t x :=
    hm_prop.2.1.mpr hψ_pde_guid
  have hGp_pde_eff : IsForwardGreenSolutionAt
      (fun s z ↦ effectivePotential (isotropicQuadPotential (β s)) (p s) z) f
      (fun s z ↦ Real.exp (-∫ r in (0 : ℝ)..s, c r) * Gplus s z) t x :=
    hm_prop.2.2.1.mpr hGp_pde_guid
  have hmf_hjb : IsMFHJBSolutionAt
      (fun s z ↦ guidedQuadPotential (β s) (∫ y, y ∂(p s)) z) f
      (fun s z ↦ -Real.log (ψ s z)) t x :=
    (isMFHJBSolutionAt_neg_log_iff _ f ψ t x (hψ_pos ht1 x) hψ_t hψ_x).mpr hψ_pde_guid
  have hkfp : IsKFPSolutionAt f (fun s z ↦ scoreFromPsi (ψ s) z)
      (fun s z ↦ greenMarginalDensity (Gplus s) (ψ s) ψ₀ z) t x :=
    isKFPSolutionAt_greenMarginalDensity ψ₀ hGp_pde_guid hψ_pde_guid (hψ_pos ht1 x).ne'
      hGp_t hψ_t hGp_x hψ_x (differentiableAt_const _)
  have hm0_ne : m₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [m₀] at h0
  have hx_ne_m0 : x ≠ m₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x, m₀] at h0
  have hxm0_sq : ‖x - m₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [Fin.sum_univ_two, x, m₀]
  have hptar_pos : ∀ y, 0 < ptar y := fun y ↦ by
    rw [show ptar y = Real.pi⁻¹ * Real.exp (-‖y - m₀‖ ^ 2) from mf_hpid_ptar_eq_aux m₀ y]
    positivity
  have hGp_pos : 0 < Gplus t x := by
    simp only [Gplus, greenPlusGaussian_apply]
    positivity
  have hGp_ne : Gplus t x ≠ Gplus t m₀ := by
    simp only [Gplus, greenPlusGaussian_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, inner_zero_left, add_zero, Real.exp_zero, mul_one,
      hxm0_sq]
    have hlt : Real.exp (-(2 / 2 : ℝ) * 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact ne_of_lt (mul_lt_of_lt_one_right (Real.exp_pos _) hlt)
  have hGm_pos : ∀ y, 0 < Gminus t x y := fun y ↦ by
    simp only [Gminus, greenMinusGaussian_apply]
    exact mul_pos (inv_pos.mpr (Real.sinh_pos_iff.mpr (by norm_num [t]))) (Real.exp_pos _)
  have hGm_ne : Gminus t x m₀ ≠ Gminus t x !₂[2, 1] := by
    let y₁ : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    have hy1_sq : ‖y₁ - m₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two, y₁, m₀]
    have hxy1 : ⟪x - m₀, y₁ - m₀⟫ = 0 := by
      rw [PiLp.inner_apply]; norm_num [Fin.sum_univ_two, x, y₁, m₀]
    have ha_pos : 0 < pwcAMinusTerminal 4 t := by
      rw [pwcAMinusTerminal_apply]; positivity
    change Gminus t x m₀ ≠ Gminus t x y₁
    simp only [Gminus, greenMinusGaussian_apply, pwcCMinusTerminal_eq_pwcAMinusTerminal,
      sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      inner_zero_left, inner_zero_right, add_zero]
    rw [hxm0_sq, hy1_sq, hxy1, mul_zero, add_zero, sub_zero]
    have hZ_pos : 0 < (Real.sinh (2 * (1 - t)))⁻¹ :=
      inv_pos.mpr (Real.sinh_pos_iff.mpr (by norm_num [t]))
    have hexp_lt :
        Real.exp (-(pwcAMinusTerminal 4 t / 2) * 2 - pwcAMinusTerminal 4 t / 2 * 2) <
          Real.exp (-(pwcAMinusTerminal 4 t / 2) * 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact ne_of_gt (mul_lt_mul_of_pos_left hexp_lt hZ_pos)
  have hψ_ne : ψ t x ≠ ψ t m₀ := by
    rw [hψ_val ht1 x, hψ_val ht1 m₀, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      Real.exp_zero, mul_one, hxm0_sq]
    have hth_pos : 0 < Real.tanh (2 * (1 - t)) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (by norm_num [t])) (Real.cosh_pos _)
    have hexp_lt : Real.exp (-Real.tanh (2 * (1 - t)) * 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have hpref_pos : 0 < Real.exp 2 / Real.cosh (2 * (1 - t)) :=
      div_pos (Real.exp_pos _) (Real.cosh_pos _)
    exact ne_of_lt (mul_lt_of_lt_one_right hpref_pos hexp_lt)
  have hsot_score_ne : sotScore ptar (Gminus t) Gplus1 x ≠ 0 := by
    have hfn : sotPsi ptar (Gminus t) Gplus1 = fun z ↦
        (Real.exp 2 / Real.cosh 1) * Real.exp (guidedQuadPotential (-2 * Real.tanh 1) m₀ z) :=
      funext fun z ↦ by
        rw [show sotPsi ptar (Gminus t) Gplus1 z = ψ t z from rfl, hψ_val ht1 z,
          guidedQuadPotential_apply, show 2 * (1 - t) = 1 by norm_num [t]]
        congr 2
        ring
    have hgrad : HasGradientAt (sotPsi ptar (Gminus t) Gplus1)
        (sotPsi ptar (Gminus t) Gplus1 x • ((-2 * Real.tanh 1) • (x - m₀))) x := by
      have hg := ((Real.hasDerivAt_exp (guidedQuadPotential (-2 * Real.tanh 1) m₀ x)).const_mul
        (Real.exp 2 / Real.cosh 1)).comp_hasGradientAt
        (hasGradientAt_guidedQuadPotential (-2 * Real.tanh 1) m₀ x)
      change HasGradientAt (fun z ↦
        (Real.exp 2 / Real.cosh 1) * Real.exp (guidedQuadPotential (-2 * Real.tanh 1) m₀ z)) _ x
        at hg
      rw [hfn]
      exact hg
    rw [sotScore_def, scoreFromPsi_eq_inv_smul_gradient hgrad.differentiableAt hsot_ne,
      hgrad.gradient, smul_smul, inv_mul_cancel₀ hsot_ne, one_smul]
    intro h0
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have hth1 : Real.tanh 1 ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_pos_iff.mpr one_pos).ne' (Real.cosh_pos _).ne'
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, x, m₀,
      Matrix.cons_val_zero, zero_sub, mul_neg, mul_one, neg_eq_zero, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or] at hc0
    exact hth1 hc0
  have hmarg_pos : 0 < greenMarginalDensity (Gplus t) (ψ t) ψ₀ x := by
    rw [greenMarginalDensity_apply]
    exact mul_pos hGp_pos (div_pos (hψ_pos ht1 x) (hψ_pos (by norm_num) 0))
  exact ⟨hm0_ne, hx_ne_m0, hSig_pos, hc_eq t, hptar_pos, ⟨hGp_pos, hGp_ne⟩, hGm_pos, hGm_ne,
    ⟨hψ_pos ht1 x, hψ_ne⟩, hsot_score_ne, hmarg_pos, hψ_pde_eff, hψ_pde_guid, hGm_pde_guid,
    hGp_pde_eff, hGp_pde_guid, hmf_hjb, hkfp, hm_prop⟩

/-- **Multimodal AR(1)-correlated Gaussian mixture witness**: equally weighted 2-component mixture
in `EuclideanSpace ℝ (Fin 2)` with means $(-3, 0), (5, 0)$ and covariance
`ar1CovMatrix 2 1 (1 / 2)`, having mean $(1, 0)$, trace $18$, off-diagonal covariance $1 / 2$,
and bimodal density $p(1, 0) < p(-3, 0)$ and $p(1, 0) < p(5, 0)$. -/
theorem linearGuidance_mixture_effectivePotential_witness :
    let w : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
      .duple (0 : Fin 2) 1 (s := (1 / 2 : ℝ≥0)) (t := (1 / 2 : ℝ≥0)) (by simp) (by simp)
        (by norm_num)
    let m : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[-3, 0], !₂[5, 0]]
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := ar1CovMatrix 2 1 (1 / 2)
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Sig, Sig]
    let μ := TauCeti.Probability.multivariateGaussianMixtureMeasure w m S
    let p := TauCeti.Probability.multivariateGaussianMixturePDFReal w m S
    (∀ β x, effectivePotential (isotropicQuadPotential β) μ x =
        guidedQuadPotential β !₂[1, 0] x + (β / 2) * 18) ∧
      (∫ y, y ∂μ) = !₂[1, 0] ∧ TauCeti.covMatrix μ 0 1 = 1 / 2 ∧
      p !₂[1, 0] < p !₂[-3, 0] ∧ p !₂[1, 0] < p !₂[5, 0] := by
  intro w m Sig S μ p
  have hSig_pos : Sig.PosDef := ar1CovMatrix_posDef 2 one_pos (by norm_num : |(1 / 2 : ℝ)| < 1)
  have hS_pos : ∀ k : Fin 2, 0 < w.weights k → (S k).PosDef :=
    fun k _ ↦ by fin_cases k <;> exact hSig_pos
  have hw : (w.weights 0 : ℝ) = 1 / 2 ∧ (w.weights 1 : ℝ) = 1 / 2 := by simp [w]
  have hmean : (∫ y, y ∂μ) = !₂[1, 0] := by
    rw [TauCeti.Probability.integral_id_multivariateGaussianMixtureMeasure, Fin.sum_univ_two,
      hw.1, hw.2]; ext i; fin_cases i <;> norm_num [m]
  have hcov : TauCeti.covMatrix μ = Matrix.of ![![17, 1 / 2], ![1 / 2, 1]] := by
    rw [TauCeti.Probability.covMatrix_multivariateGaussianMixtureMeasure
      (fun k hk ↦ (hS_pos k hk).posSemidef), Fin.sum_univ_two, hw.1, hw.2,
      show ∑ j : Fin 2, (w.weights j : ℝ) • m j = !₂[1, 0] by
        rw [Fin.sum_univ_two, hw.1, hw.2]; ext i; fin_cases i <;> norm_num [m]]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S, Sig, ar1CovMatrix_apply, Matrix.vecMulVec_apply, m]
  have heff : ∀ β x, effectivePotential (isotropicQuadPotential β) μ x =
      guidedQuadPotential β !₂[1, 0] x + (β / 2) * 18 := fun β x ↦ by
    rw [effectivePotential_isotropicQuad β μ
      (TauCeti.Probability.memLp_id_multivariateGaussianMixtureMeasure w m S (q := 2)
        ENNReal.ofNat_ne_top) x, hmean, show (TauCeti.covMatrix μ).trace = 18 by
      rw [hcov, Matrix.trace, Fin.sum_univ_two]; norm_num]
  have hSig_inv : Sig⁻¹ = Matrix.of ![![4 / 3, -(2 / 3)], ![-(2 / 3), 4 / 3]] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Sig, ar1CovMatrix_apply, Matrix.mul_apply])
  have hp_eq : ∀ x, p x = (1 / 2 : ℝ) *
      (TauCeti.Probability.multivariateGaussianPDFReal (m 0) Sig x +
        TauCeti.Probability.multivariateGaussianPDFReal (m 1) Sig x) := fun x ↦ by
    dsimp only [p]
    rw [TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef hS_pos,
      Fin.sum_univ_two, hw.1, hw.2]; simp [S, mul_add]
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * Sig.det ^ (-(1 : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hSig_pos.det_pos _)
  let q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
    fun x k ↦ -⟪x - m k, Sig⁻¹.toEuclideanLin (x - m k)⟫ / 2
  have hp_eval : ∀ x k, TauCeti.Probability.multivariateGaussianPDFReal (m k) Sig x =
      c₀ * Real.exp (q x k) := fun x k ↦ by rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hq_mid : ∀ k : Fin 2, q !₂[1, 0] k = -(32 / 3) := fun k ↦ by
    fin_cases k <;> (simp [q, m, hSig_inv, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.inner_apply, Fin.sum_univ_two]; norm_num)
  have hexp_lt : Real.exp (-(32 / 3 : ℝ)) < 1 / 2 :=
    (Real.exp_lt_exp.mpr (by norm_num : -(32 / 3 : ℝ) < -1)).trans (by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt two_pos (by linarith [Real.add_one_lt_exp one_ne_zero]))
  have hpm : p !₂[1, 0] = c₀ * Real.exp (-(32 / 3 : ℝ)) := by
    rw [hp_eq, hp_eval, hp_eval, hq_mid 0, hq_mid 1]; ring
  have hpa : p !₂[-3, 0] = (1 / 2 : ℝ) * c₀ * (1 + Real.exp (q !₂[-3, 0] 1)) := by
    rw [hp_eq, hp_eval, hp_eval, show q !₂[-3, 0] 0 = 0 by simp [q, m], Real.exp_zero]; ring
  have hpb : p !₂[5, 0] = (1 / 2 : ℝ) * c₀ * (Real.exp (q !₂[5, 0] 0) + 1) := by
    rw [hp_eq, hp_eval, hp_eval, show q !₂[5, 0] 1 = 0 by simp [q, m], Real.exp_zero]; ring
  refine ⟨heff, hmean, by rw [hcov]; norm_num, ?_, ?_⟩
  · rw [hpm, hpa]; nlinarith [Real.exp_pos (q !₂[-3, 0] 1)]
  · rw [hpm, hpb]; nlinarith [Real.exp_pos (q !₂[5, 0] 0)]

end AdditionalJointWitnesses

end Papers.arxiv_2605_00007
