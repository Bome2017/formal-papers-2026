module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lea Fischer, Nicolas R. Gauger, Lisa Kusch,
   "One-Shot Optimization with Additional Inequality Constraints", arXiv:2606.02925v1,
   https://arxiv.org/abs/2606.02925v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02925.GradientRepresentation
public import Papers.arxiv_2606_02925.SecondOrder

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 Outlook, Strictly Inactive Neighborhood Stability, and Joint Non-Vacuity Witness

Completes the formalization of Lea Fischer, Nicolas R. Gauger, and Lisa Kusch, "One-Shot
Optimization with Additional Inequality Constraints" (`arXiv:2606.02925`) with:

1. **Strictly inactive neighborhood positivity** (`exists_nhds_posDef_fullHessian_of_z_neg`):
   completing Section 5.3–5.4 when $z(x^*) = \alpha k(y^*, u^*) + \mu^* < 0$ componentwise
   (where $D = 0$ and $\tilde{H}_{3,\Phi} = 0$ identically on a neighborhood of $x^*$).
2. **Section 6 Conclusions and Outlook**:
   - Enforcement of $\alpha \beta k_y k_y^\top \succ I$ from full row rank of $k_y$ via explicit
     augmentation parameter choice (`exists_posDef_alpha_beta_of_vecMul_injective`,
     `posDef_alpha_beta_k_mul_transpose_of_gt`).
   - Multiplier preconditioner $\check{B} = \beta k_y k_y^\top + \frac{1}{\alpha}(D(z) - I) +
     \varepsilon I$ (`multiplierPreconditioner`), its symmetry, positive definiteness under both
     spectral dominance (`posDef_multiplierPreconditioner_of_dom`) and $\varepsilon$-safeguarding
     (`posDef_multiplierPreconditioner_of_eps_gt`), finite-difference secant identity
     (`gradMu_doublyAugLagReduced_sub`), and exact $\mu$-Jacobian match off active-set
     boundaries (`hasFDerivAt_gradMu_doublyAugLagReduced_of_ne_zero`).
3. **Nonlinear $m = 2, n = 2, r = 1$ joint non-vacuity witness** (`witF`, `witG`, `witK`,
   `witness_joint_nonvacuity`): verifies all hypotheses of Sections 2–6 simultaneously on a
   genuinely nonlinear coupled problem with $0 < \|G_y\| \le \rho < 1$, nonzero $\lambda^*$,
   nonlinear $G$ and $k$, weakly active boundary $z^* = 0$, $H_{\mathrm{red}} \succ 0$, both
   $\alpha\beta$ dominance conditions, full generalized Hessian positivity on a neighborhood, and
   preconditioner positivity.
-/

@[expose] public section

namespace Papers.arxiv_2606_02925

open Filter
open scoped Topology Matrix Matrix.Norms.L2Operator

/-! ### Strictly Inactive Case Neighborhood Positivity (Section 5.3–5.4) -/

section StrictlyInactiveCase

/-- When $z(x_0) < 0$ componentwise (Case 1: strictly inactive constraints), if the dominant
Hessian $\tilde{H}_1$ varies continuously at $x_0$ and satisfies the dominant positivity hypotheses
at $x_0$, then on a neighborhood of $x_0$ the only admissible generalized Jacobian selection is
$D = 0$, both $\tilde{H}_2$ and $\tilde{H}_{3,\Phi}$ vanish, and the full generalized Hessian is
positive definite without requiring bounded second derivatives of $k$. -/
theorem exists_nhds_posDef_fullHessian_of_z_neg {X : Type*} [TopologicalSpace X]
    {m n r : ℕ} {alpha beta rho : ℝ} (hα : 0 < alpha) (hβ : 0 < beta)
    (N_yy : X → Matrix (Fin m) (Fin m) ℝ) (N_yu : X → Matrix (Fin m) (Fin n) ℝ)
    (N_uu : X → Matrix (Fin n) (Fin n) ℝ) (G_y : X → Matrix (Fin m) (Fin m) ℝ)
    (G_u : X → Matrix (Fin m) (Fin n) ℝ) (k_y : X → Matrix (Fin r) (Fin m) ℝ)
    (k_u : X → Matrix (Fin r) (Fin n) ℝ)
    (k_yy : X → Fin r → Matrix (Fin m) (Fin m) ℝ)
    (k_yu : X → Fin r → Matrix (Fin m) (Fin n) ℝ)
    (k_uy : X → Fin r → Matrix (Fin n) (Fin m) ℝ)
    (k_uu : X → Fin r → Matrix (Fin n) (Fin n) ℝ)
    (z_fn : X → Fin r → ℝ) {x₀ : X}
    (hNyy : ∀ x, (N_yy x)ᵀ = N_yy x) (hNuu : ∀ x, (N_uu x)ᵀ = N_uu x)
    (hcontH1 : ContinuousAt (fun x ↦ hTildeOne alpha beta (N_yy x) (N_yu x) (N_uu x)
      (G_y x) (G_u x) (k_y x)) x₀)
    (hcontz : ContinuousAt z_fn x₀)
    (hz₀ : ∀ i : Fin r, z_fn x₀ i < 0)
    (hG₀ : ‖G_y x₀‖ ≤ rho) (hρ : rho < 1)
    (hRed₀ : (reducedHessian (N_yy x₀) (N_yu x₀) (N_uu x₀) (G_y x₀) (G_u x₀)).PosDef)
    (hState₀ : ((alpha * beta) • ((deltaJacobian (G_y x₀))ᵀ * deltaJacobian (G_y x₀)) -
      (1 + beta • N_yy x₀)).PosDef)
    (hk₀ : ((alpha * beta) • (k_y x₀ * (k_y x₀)ᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef) :
    ∀ᶠ x in 𝓝 x₀, ∀ d : Fin r → ℝ, IsAdmissibleDiag (z_fn x) d →
      d = 0 ∧
        (hTildeOne alpha beta (N_yy x) (N_yu x) (N_uu x) (G_y x) (G_u x) (k_y x) +
          hTildeTwo alpha (k_y x) (k_u x) d +
          hTildeThreePhi (k_yy x) (k_yu x) (k_uy x) (k_uu x) d (z_fn x)).PosDef := by
  let H1 (x : X) := hTildeOne alpha beta (N_yy x) (N_yu x) (N_uu x) (G_y x) (G_u x) (k_y x)
  have hH1_herm (x : X) : (H1 x).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change (H1 x)ᵀ = H1 x
    dsimp only [H1]
    rw [hTildeOne_def, Matrix.fromBlocks_transpose]
    have h11 : (hElevenBlock alpha beta (N_yy x) (N_yu x) (N_uu x) (G_y x) (G_u x))ᵀ =
        hElevenBlock alpha beta (N_yy x) (N_yu x) (N_uu x) (G_y x) (G_u x) :=
      (isHermitian_hElevenBlock alpha beta (N_yu x) (G_y x) (G_u x) (hNyy x) (hNuu x)).isSymm
    simp only [h11, Matrix.transpose_zero, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]
  have hH1₀ : (H1 x₀).PosDef :=
    posDef_hTildeOne hα hβ (N_yu x₀) (G_u x₀) (k_y x₀) (hNyy x₀) (hNuu x₀)
      hG₀ hρ hRed₀ hState₀ hk₀
  let γ := minEigenvalue (H1 x₀) hH1₀.isHermitian
  have hγ : 0 < γ := minEigenvalue_pos hH1₀
  have hnearH1 : ∀ᶠ x in 𝓝 x₀, ‖H1 x - H1 x₀‖ < γ := by
    have hc : ContinuousAt (fun x ↦ ‖H1 x - H1 x₀‖) x₀ :=
      (hcontH1.sub continuousAt_const).norm
    have hv0 : ‖H1 x₀ - H1 x₀‖ = 0 := by simp
    exact hc.tendsto.eventually (by rw [hv0]; exact Iio_mem_nhds hγ)
  have hneg : ∀ᶠ x in 𝓝 x₀, ∀ i : Fin r, z_fn x i < 0 := by
    refine eventually_all.2 fun i ↦ ?_
    have hci : ContinuousAt (fun x ↦ z_fn x i) x₀ :=
      (continuousAt_pi.1 hcontz) i
    exact hci.tendsto.eventually (Iio_mem_nhds (hz₀ i))
  filter_upwards [hnearH1, hneg] with x hxH1 hzx d hd
  have hd0 : d = 0 := by
    ext i
    exact ((isAdmissibleDiag_iff (z_fn x) d).mp hd i).1 (hzx i)
  refine ⟨hd0, ?_⟩
  have hH1x_pd : (H1 x).PosDef := by
    have hdiff : H1 x = H1 x₀ + 0 + (H1 x - H1 x₀) := by simp
    rw [hdiff]
    exact posDef_add_of_l2_opNorm_lt hH1₀ Matrix.PosSemidef.zero
      ((hH1_herm x).sub hH1₀.isHermitian) hxH1
  have h2zero : hTildeTwo alpha (k_y x) (k_u x) d = 0 := by
    rw [hd0]
    ext a b
    rcases a with (a | a | a) | a <;> rcases b with (b | b | b) | b <;>
      dsimp [hTildeTwo_def, blockMatrix3_def] <;> simp
  have h3zero : hTildeThreePhi (k_yy x) (k_yu x) (k_uy x) (k_uu x) d (z_fn x) = 0 :=
    hTildeThreePhi_eq_zero_of_nonpos (k_yy x) (k_yu x) (k_uy x) (k_uu x) hd
      fun i ↦ (hzx i).le
  simpa [H1, h2zero, h3zero] using hH1x_pd

end StrictlyInactiveCase

/-! ### Section 6: Augmentation Parameter Choice and Multiplier Preconditioner $\check{B}$ -/

section OutlookAndPreconditioner

/-- Full row rank of $k_y$ (`Function.Injective k_y.vecMul`) implies positive definiteness of
$k_y k_y^\top$. -/
theorem posDef_mul_transpose_of_vecMul_injective {m r : ℕ} {k_y : Matrix (Fin r) (Fin m) ℝ}
    (hk : Function.Injective k_y.vecMul) : (k_y * k_yᵀ).PosDef := by
  have hinj : Function.Injective (k_yᵀ).mulVec := fun x₁ x₂ h ↦ hk (by
    simpa [Matrix.mulVec_transpose] using h)
  have hpd := Matrix.PosDef.conjTranspose_mul_self k_yᵀ hinj
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hpd

/-- Explicit threshold form of Section 6: whenever $k_y k_y^\top \succ 0$ and $\alpha, \beta > 0$
satisfy $1 < \alpha \beta \lambda_{\min}(k_y k_y^\top)$, one has
$\alpha \beta k_y k_y^\top \succ I$. -/
theorem posDef_alpha_beta_k_mul_transpose_of_gt {m r : ℕ} {alpha beta : ℝ}
    (hα : 0 < alpha) (hβ : 0 < beta) {k_y : Matrix (Fin r) (Fin m) ℝ}
    (hPos : (k_y * k_yᵀ).PosDef)
    (hlarge : 1 < alpha * beta * minEigenvalue (k_y * k_yᵀ) hPos.isHermitian) :
    ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  have hHerm : ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ = _
    simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hray := minEigenvalue_mul_dotProduct_le hPos.isHermitian v
  have hvv : 0 < v ⬝ᵥ v := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hv
  have hmul : alpha * beta * minEigenvalue (k_y * k_yᵀ) hPos.isHermitian * (v ⬝ᵥ v) ≤
      alpha * beta * (v ⬝ᵥ ((k_y * k_yᵀ) *ᵥ v)) := by
    have h1 : 0 ≤ alpha * beta := (mul_pos hα hβ).le
    calc alpha * beta * minEigenvalue (k_y * k_yᵀ) hPos.isHermitian * (v ⬝ᵥ v)
        = (alpha * beta) * (minEigenvalue (k_y * k_yᵀ) hPos.isHermitian * (v ⬝ᵥ v)) := by ring
      _ ≤ (alpha * beta) * (v ⬝ᵥ ((k_y * k_yᵀ) *ᵥ v)) := mul_le_mul_of_nonneg_left hray h1
  have hstrict : v ⬝ᵥ v <
      alpha * beta * minEigenvalue (k_y * k_yᵀ) hPos.isHermitian * (v ⬝ᵥ v) := by
    nlinarith
  change 0 < star v ⬝ᵥ (((alpha * beta) • (k_y * k_yᵀ) - 1) *ᵥ v)
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  linarith

/-- Whenever $k_y$ has full row rank (`Function.Injective k_y.vecMul`), augmentation parameters
$\alpha > 0, \beta > 0$ can be chosen so that $\alpha \beta k_y k_y^\top \succ I$. -/
theorem exists_posDef_alpha_beta_of_vecMul_injective {m r : ℕ} {k_y : Matrix (Fin r) (Fin m) ℝ}
    (hk : Function.Injective k_y.vecMul) :
    ∃ alpha : ℝ, 0 < alpha ∧ ∃ beta : ℝ, 0 < beta ∧
      ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  have hPos : (k_y * k_yᵀ).PosDef := posDef_mul_transpose_of_vecMul_injective hk
  let lamMin := minEigenvalue (k_y * k_yᵀ) hPos.isHermitian
  have hlam : 0 < lamMin := minEigenvalue_pos hPos
  refine ⟨2 / lamMin, div_pos zero_lt_two hlam, 1, zero_lt_one, ?_⟩
  refine posDef_alpha_beta_k_mul_transpose_of_gt (div_pos zero_lt_two hlam) zero_lt_one hPos ?_
  have heq : (2 / lamMin) * 1 * lamMin = 2 := by field_simp [hlam.ne']
  rw [heq]
  norm_num

/-- Multiplier preconditioner $\check{B} = \beta k_y k_y^\top + \frac{1}{\alpha}(D(z) - I) +
\varepsilon I$ proposed in Section 6 (Outlook). -/
noncomputable def multiplierPreconditioner {m r : ℕ} (alpha beta eps : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (d : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  beta • (k_y * k_yᵀ) + (1 / alpha) • (Matrix.diagonal d - 1) +
    eps • (1 : Matrix (Fin r) (Fin r) ℝ)

lemma multiplierPreconditioner_def {m r : ℕ} (alpha beta eps : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (d : Fin r → ℝ) :
    multiplierPreconditioner alpha beta eps k_y d =
      beta • (k_y * k_yᵀ) + (1 / alpha) • (Matrix.diagonal d - 1) +
        eps • (1 : Matrix (Fin r) (Fin r) ℝ) := rfl

/-- Symmetry of the multiplier preconditioner $\check{B}$. -/
theorem isHermitian_multiplierPreconditioner {m r : ℕ} (alpha beta eps : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (d : Fin r → ℝ) :
    (multiplierPreconditioner alpha beta eps k_y d).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (multiplierPreconditioner alpha beta eps k_y d)ᵀ =
    multiplierPreconditioner alpha beta eps k_y d
  rw [multiplierPreconditioner_def]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one,
    Matrix.diagonal_transpose]

/-- Positive definiteness of $\check{B}$ for every admissible Clarke selection
$D \in \partial\phi(z)$ under $\alpha > 0$, $\varepsilon \ge 0$, and
$\alpha \beta k_y k_y^\top \succ I$. -/
theorem posDef_multiplierPreconditioner_of_dom {m r : ℕ} {alpha : ℝ} (hα : 0 < alpha)
    (beta : ℝ) {eps : ℝ} (hε : 0 ≤ eps) (k_y : Matrix (Fin r) (Fin m) ℝ)
    (hk : ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef)
    {z d : Fin r → ℝ} (hd : IsAdmissibleDiag z d) :
    (multiplierPreconditioner alpha beta eps k_y d).PosDef := by
  have heq : multiplierPreconditioner alpha beta eps k_y d =
      (beta • (k_y * k_yᵀ) - (1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ)) +
        ((1 / alpha) • Matrix.diagonal d + eps • (1 : Matrix (Fin r) (Fin r) ℝ)) := by
    rw [multiplierPreconditioner_def, smul_sub, sub_eq_add_neg, sub_eq_add_neg]
    abel
  have hd_nonneg : ∀ i, 0 ≤ (1 / alpha) * d i := fun i ↦ by
    refine mul_nonneg (one_div_pos.mpr hα).le ?_
    rcases lt_trichotomy (z i) 0 with hlt | heq0 | hgt
    · rw [((isAdmissibleDiag_iff z d).mp hd i).1 hlt]
    · exact (((isAdmissibleDiag_iff z d).mp hd i).2.1 heq0).1
    · rw [((isAdmissibleDiag_iff z d).mp hd i).2.2 hgt]
      exact zero_le_one
  have hdiag : ((1 / alpha) • Matrix.diagonal d).PosSemidef := by
    rw [show (1 / alpha) • Matrix.diagonal d = Matrix.diagonal (fun i ↦ (1 / alpha) * d i) by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    exact Matrix.PosSemidef.diagonal hd_nonneg
  have heps : (eps • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef := by
    rw [show eps • (1 : Matrix (Fin r) (Fin r) ℝ) = Matrix.diagonal (fun _ ↦ eps) by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    exact Matrix.PosSemidef.diagonal fun _ ↦ hε
  rw [heq]
  exact (posDef_muBlock hα beta hk).add_posSemidef (hdiag.add heps)

/-- Positive definiteness of $\check{B}$ safeguarded by choosing $\varepsilon > \frac{1}{\alpha}$
with $\alpha > 0$, $\beta \ge 0$ (even without full row rank of $k_y$). -/
theorem posDef_multiplierPreconditioner_of_eps_gt {m r : ℕ} {alpha beta eps : ℝ}
    (hα : 0 < alpha) (hβ : 0 ≤ beta) (hε : 1 / alpha < eps)
    (k_y : Matrix (Fin r) (Fin m) ℝ) {z d : Fin r → ℝ} (hd : IsAdmissibleDiag z d) :
    (multiplierPreconditioner alpha beta eps k_y d).PosDef := by
  have heq : multiplierPreconditioner alpha beta eps k_y d =
      (eps - 1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ) +
        (beta • (k_y * k_yᵀ) + (1 / alpha) • Matrix.diagonal d) := by
    rw [multiplierPreconditioner_def, smul_sub, sub_smul]
    abel
  have hId : ((eps - 1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sub_pos.mpr hε)
  have hkk : (beta • (k_y * k_yᵀ)).PosSemidef := by
    have hpsd : (k_y * k_yᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose k_y
    exact hpsd.smul hβ
  have hd_nonneg : ∀ i, 0 ≤ (1 / alpha) * d i := fun i ↦ by
    refine mul_nonneg (one_div_pos.mpr hα).le ?_
    rcases lt_trichotomy (z i) 0 with hlt | heq0 | hgt
    · rw [((isAdmissibleDiag_iff z d).mp hd i).1 hlt]
    · exact (((isAdmissibleDiag_iff z d).mp hd i).2.1 heq0).1
    · rw [((isAdmissibleDiag_iff z d).mp hd i).2.2 hgt]
      exact zero_le_one
  have hdiag : ((1 / alpha) • Matrix.diagonal d).PosSemidef := by
    rw [show (1 / alpha) • Matrix.diagonal d = Matrix.diagonal (fun i ↦ (1 / alpha) * d i) by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    exact Matrix.PosSemidef.diagonal hd_nonneg
  rw [heq]
  exact hId.add_posSemidef (hkk.add hdiag)

/-- Exact finite-difference increment in Section 6: holding $(y, u, \lambda)$ fixed,
$\nabla_\mu \mathcal{L}^a_{\mathrm{red}}(\mu + \Delta\mu) -
\nabla_\mu \mathcal{L}^a_{\mathrm{red}}(\mu) =
\beta k_y k_y^\top \Delta\mu + \frac{1}{\alpha}\bigl(\phi(\alpha k + \mu + \Delta\mu) -
\phi(\alpha k + \mu) - \Delta\mu\bigr)$. -/
theorem gradMu_doublyAugLagReduced_sub {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ)
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu dmu : Fin r → ℝ)
    (hf : DifferentiableAt ℝ (fun y' ↦ f y' u) y)
    (hG : DifferentiableAt ℝ (fun y' ↦ G y' u) y)
    (hk : DifferentiableAt ℝ (fun y' ↦ k y' u) y) :
    coordGrad (fun mu' ↦ doublyAugLagReduced f G k alpha beta y u lam mu') (mu + dmu) -
        coordGrad (fun mu' ↦ doublyAugLagReduced f G k alpha beta y u lam mu') mu =
      beta • ((jacobianMatrix (fun y' ↦ k y' u) y *
          (jacobianMatrix (fun y' ↦ k y' u) y)ᵀ) *ᵥ dmu) +
        alpha⁻¹ • (posPartVec (alpha • k y u + (mu + dmu)) -
          posPartVec (alpha • k y u + mu) - dmu) := by
  let k_y := jacobianMatrix (fun y' ↦ k y' u) y
  have h1 := gradMu_doublyAugLagReduced_eq hα beta lam (mu + dmu) hf hG hk
  have h2 := gradMu_doublyAugLagReduced_eq hα beta lam mu hf hG hk
  have hgrad_diff : gradYLag f G k y u lam (mu + dmu) - gradYLag f G k y u lam mu =
      k_yᵀ *ᵥ dmu := by
    have hL1 := gradYLag_eq_matrix_mulVec lam (mu + dmu)
      (hasFDerivAt_dotProductCLM_coordGrad hf) (differentiableAt_hasFDerivAt_mulVecCLM hG)
      (differentiableAt_hasFDerivAt_mulVecCLM hk)
    have hL2 := gradYLag_eq_matrix_mulVec lam mu
      (hasFDerivAt_dotProductCLM_coordGrad hf) (differentiableAt_hasFDerivAt_mulVecCLM hG)
      (differentiableAt_hasFDerivAt_mulVecCLM hk)
    rw [hL1, hL2, Matrix.mulVec_add]
    simp only [k_y]
    abel
  rw [h1, h2]
  have hterm1 : beta • (k_y *ᵥ gradYLag f G k y u lam (mu + dmu)) -
      beta • (k_y *ᵥ gradYLag f G k y u lam mu) = beta • ((k_y * k_yᵀ) *ᵥ dmu) := by
    rw [← smul_sub, ← Matrix.mulVec_sub, hgrad_diff, Matrix.mulVec_mulVec]
  have hterm2 : unpackMu (oneShotStep f G k alpha y u lam (mu + dmu)) -
      unpackMu (oneShotStep f G k alpha y u lam mu) =
      alpha⁻¹ • (posPartVec (alpha • k y u + (mu + dmu)) -
        posPartVec (alpha • k y u + mu) - dmu) := by
    rw [unpackMu_oneShotStep_eq_posPartVec, unpackMu_oneShotStep_eq_posPartVec, ← smul_sub]
    congr 1
    abel
  calc (beta • (k_y *ᵥ gradYLag f G k y u lam (mu + dmu)) +
          unpackMu (oneShotStep f G k alpha y u lam (mu + dmu))) -
        (beta • (k_y *ᵥ gradYLag f G k y u lam mu) +
          unpackMu (oneShotStep f G k alpha y u lam mu))
      = (beta • (k_y *ᵥ gradYLag f G k y u lam (mu + dmu)) -
            beta • (k_y *ᵥ gradYLag f G k y u lam mu)) +
          (unpackMu (oneShotStep f G k alpha y u lam (mu + dmu)) -
            unpackMu (oneShotStep f G k alpha y u lam mu)) := by abel
    _ = _ := by rw [hterm1, hterm2]

/-- Away from active-set boundaries ($\forall i, \alpha k_i(y, u) + \mu_i \neq 0$), the exact
Fréchet derivative of $\mu' \mapsto \nabla_\mu \mathcal{L}^a_{\mathrm{red}}(y, u, \lambda, \mu')$
at $\mu$ equals $\beta k_y k_y^\top + \frac{1}{\alpha}(D(z) - I) = \check{B}|_{\varepsilon = 0}$
for the unique admissible $D(z) \in \partial \phi(z)$. -/
theorem hasFDerivAt_gradMu_doublyAugLagReduced_of_ne_zero {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ)
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : DifferentiableAt ℝ (fun y' ↦ f y' u) y)
    (hG : DifferentiableAt ℝ (fun y' ↦ G y' u) y)
    (hk : DifferentiableAt ℝ (fun y' ↦ k y' u) y)
    (hz : ∀ i : Fin r, alpha * k y u i + mu i ≠ 0) :
    let k_y := jacobianMatrix (fun y' ↦ k y' u) y
    let d : Fin r → ℝ := fun i ↦ if 0 < alpha * k y u i + mu i then 1 else 0
    IsAdmissibleDiag (alpha • k y u + mu) d ∧
      HasFDerivAt
        (fun mu' ↦ coordGrad (fun mu'' ↦ doublyAugLagReduced f G k alpha beta y u lam mu'') mu')
        (mulVecCLM (multiplierPreconditioner alpha beta 0 k_y d)) mu := by
  intro k_y d
  have hadm : IsAdmissibleDiag (alpha • k y u + mu) d := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d]
    refine ⟨fun h ↦ by simp [not_lt.2 h.le], fun h ↦ absurd h (hz i), fun h ↦ by simp [h]⟩
  let z₀ : Fin r → ℝ := alpha • k y u + mu
  let U : Set (Fin r → ℝ) := ⋂ i : Fin r, {mu' | if 0 < z₀ i then 0 < alpha * k y u i + mu' i
    else alpha * k y u i + mu' i < 0}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ by
    have hc : Continuous (fun mu' : Fin r → ℝ ↦ alpha * k y u i + mu' i) :=
      continuous_const.add (continuous_apply i)
    by_cases hi : 0 < z₀ i
    · simpa [hi] using isOpen_lt continuous_const hc
    · simpa [hi] using isOpen_lt hc continuous_const
  have hmuU : mu ∈ U := Set.mem_iInter.2 fun i ↦ by
    simp only [Set.mem_ofPred_eq]
    by_cases hi : 0 < z₀ i
    · simp only [hi, ↓reduceIte]; exact hi
    · simp only [hi, ↓reduceIte]; exact lt_of_le_of_ne (not_lt.1 hi) (hz i)
  have heq : (fun mu' ↦
        coordGrad (fun mu'' ↦ doublyAugLagReduced f G k alpha beta y u lam mu'') mu') =ᶠ[𝓝 mu]
      fun mu' ↦ mulVecCLM (multiplierPreconditioner alpha beta 0 k_y d) mu' +
        (beta • (k_y *ᵥ (coordGrad (fun y' ↦ f y' u) y +
          (deltaJacobian (jacobianMatrix (fun y' ↦ G y' u) y))ᵀ *ᵥ lam)) +
          Matrix.diagonal d *ᵥ k y u) := by
    filter_upwards [hU_open.mem_nhds hmuU] with mu' hmu'
    rw [gradMu_doublyAugLagReduced_eq hα beta lam mu' hf hG hk,
      gradYLag_eq_matrix_mulVec lam mu' (hasFDerivAt_dotProductCLM_coordGrad hf)
        (differentiableAt_hasFDerivAt_mulVecCLM hG) (differentiableAt_hasFDerivAt_mulVecCLM hk)]
    have hadm' : IsAdmissibleDiag (alpha • k y u + mu') d := by
      intro i
      have hmi := Set.mem_iInter.1 hmu' i
      simp only [Set.mem_ofPred_eq] at hmi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d]
      by_cases hi : 0 < alpha * k y u i + mu i
      · have hpos : 0 < alpha * k y u i + mu' i := by simpa [z₀, hi] using hmi
        simp only [hi, ↓reduceIte]
        exact ⟨fun hn ↦ absurd hn (by linarith), fun he ↦ absurd he hpos.ne', fun _ ↦ trivial⟩
      · have hneg : alpha * k y u i + mu' i < 0 := by simpa [z₀, hi] using hmi
        simp only [hi, ↓reduceIte]
        exact ⟨fun _ ↦ trivial, fun he ↦ absurd he hneg.ne, fun hp ↦ absurd hp (by linarith)⟩
    rw [unpackMu_oneShotStep_eq_posPartVec, eq_clarke_mu_ineq_grad hα (k y u) mu' d hadm']
    ext i
    simp only [mulVecCLM_apply, multiplierPreconditioner_def, zero_smul, add_zero,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, one_div]
    ring
  refine ⟨hadm, ?_⟩
  exact ((mulVecCLM (multiplierPreconditioner alpha beta 0 k_y d)).hasFDerivAt.add_const
    _).congr_of_eventuallyEq heq

end OutlookAndPreconditioner

/-! ### Nonlinear $m = 2, n = 2, r = 1$ Joint Non-Vacuity Witness -/

section NonlinearWitness

/-- Objective function $f(y, u)$ for the nonlinear $m = 2, n = 2, r = 1$ joint non-vacuity
witness. -/
noncomputable def witF (y u : Fin 2 → ℝ) : ℝ :=
  y 0 - (1 / 2 : ℝ) * u 0 + (1 / 2 : ℝ) * (y 0) ^ 2 + (1 / 2 : ℝ) * (y 1) ^ 2 +
    y 0 * u 0 + y 1 * u 1 + 2 * (u 0) ^ 2 + 2 * (u 1) ^ 2

/-- Contractive nonlinear fixed-point state map $G(y, u)$ for the joint non-vacuity witness. -/
noncomputable def witG (y u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then
    (1 / 2 : ℝ) * y 0 + (1 / 4 : ℝ) * u 0 + (1 / 4 : ℝ) * (y 0) ^ 2 + (1 / 4 : ℝ) * (u 0) ^ 2
  else (1 / 2 : ℝ) * y 1 + (1 / 4 : ℝ) * u 1

/-- Nonlinear inequality constraint $k(y, u)$ for the joint non-vacuity witness. -/
noncomputable def witK (y u : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ y 0 + y 1 + u 0 + (y 0) ^ 2 + (y 1) ^ 2 + (u 0) ^ 2

/-- KKT state vector $y^* = 0$ for the joint non-vacuity witness. -/
def witYStar : Fin 2 → ℝ := 0
/-- KKT design vector $u^* = 0$ for the joint non-vacuity witness. -/
def witUStar : Fin 2 → ℝ := 0
/-- Nonzero KKT equality multiplier $\lambda^* = (2, 0)$ for the joint non-vacuity witness. -/
def witLamStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
/-- Weakly active KKT inequality multiplier $\mu^* = 0$ for the joint non-vacuity witness. -/
def witMuStar : Fin 1 → ℝ := 0
/-- State/inequality augmentation parameter $\alpha = 12$ for the joint non-vacuity witness. -/
def witAlpha : ℝ := 12
/-- Adjoint augmentation parameter $\beta = 2$ for the joint non-vacuity witness. -/
def witBeta : ℝ := 2
/-- State contraction bound $\rho = 1/2 < 1$ for the joint non-vacuity witness. -/
noncomputable def witRho : ℝ := 1 / 2

private noncomputable def witFy (y u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 + y 0 + u 0 else y 1 + u 1

private noncomputable def witFu (y u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then -(1 / 2 : ℝ) + y 0 + 4 * u 0 else y 1 + 4 * u 1

/-- State Jacobian $G_y(y, u)$ for the joint non-vacuity witness. -/
noncomputable def witGy (y _u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ if i = 0 then 1 / 2 + (1 / 2) * y 0 else 1 / 2

/-- Design Jacobian $G_u(y, u)$ for the joint non-vacuity witness. -/
noncomputable def witGu (_y u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ if i = 0 then 1 / 4 + (1 / 2) * u 0 else 1 / 4

/-- Inequality state Jacobian $k_y(y, u)$ for the joint non-vacuity witness. -/
noncomputable def witKy (y _u : Fin 2 → ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 + 2 * y 0 else 1 + 2 * y 1

/-- Inequality design Jacobian $k_u(y, u)$ for the joint non-vacuity witness. -/
noncomputable def witKu (_y u : Fin 2 → ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 + 2 * u 0 else 0

/-- State Hessian $\nabla^2_{yy}\mathcal{N}$ for the joint non-vacuity witness. -/
noncomputable def witNyy (_y _u lam : Fin 2 → ℝ) (mu : Fin 1 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ if i = 0 then 1 + (1 / 2) * lam 0 + 2 * mu 0 else 1 + 2 * mu 0

/-- Mixed Hessian $\nabla^2_{yu}\mathcal{N} = I$ for the joint non-vacuity witness. -/
def witNyu : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Design Hessian $\nabla^2_{uu}\mathcal{N}$ for the joint non-vacuity witness. -/
noncomputable def witNuu (_y _u lam : Fin 2 → ℝ) (mu : Fin 1 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ if i = 0 then 4 + (1 / 2) * lam 0 + 2 * mu 0 else 4

/-- Constant second derivative $k_{yy}$ for the joint non-vacuity witness. -/
def witKyy : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.diagonal fun _ ↦ 2

/-- Constant mixed second derivative $k_{yu} = 0$ for the joint non-vacuity witness. -/
def witKyu : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := 0
/-- Constant mixed second derivative $k_{uy} = 0$ for the joint non-vacuity witness. -/
def witKuy : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := 0

/-- Constant second derivative $k_{uu}$ for the joint non-vacuity witness. -/
def witKuu : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.diagonal fun i ↦ if i = 0 then 2 else 0

private lemma wit_contDiff :
    ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witF p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witG p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witK p.1 p.2) := by
  let py (i : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let pu (i : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  have cy (i : Fin 2) : ContDiff ℝ ⊤ (py i) := (py i).contDiff
  have cu (i : Fin 2) : ContDiff ℝ ⊤ (pu i) := (pu i).contDiff
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witF p.1 p.2) = fun p ↦
        py 0 p - (1 / 2 : ℝ) * pu 0 p + (1 / 2 : ℝ) * (py 0 p) ^ 2 + (1 / 2 : ℝ) * (py 1 p) ^ 2 +
          py 0 p * pu 0 p + py 1 p * pu 1 p + 2 * (pu 0 p) ^ 2 + 2 * (pu 1 p) ^ 2 := rfl
    rw [heq]
    exact (((((((cy 0).sub (contDiff_const.mul (cu 0))).add
      (contDiff_const.mul ((cy 0).pow 2))).add (contDiff_const.mul ((cy 1).pow 2))).add
      ((cy 0).mul (cu 0))).add ((cy 1).mul (cu 1))).add
      (contDiff_const.mul ((cu 0).pow 2))).add (contDiff_const.mul ((cu 1).pow 2))
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witG p.1 p.2 0) = fun p ↦
          (1 / 2 : ℝ) * py 0 p + (1 / 4 : ℝ) * pu 0 p + (1 / 4 : ℝ) * (py 0 p) ^ 2 +
            (1 / 4 : ℝ) * (pu 0 p) ^ 2 := by
        ext p; simp [witG, py, pu]
      change ContDiff ℝ ⊤ fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witG p.1 p.2 0
      rw [heq]
      exact (((contDiff_const.mul (cy 0)).add (contDiff_const.mul (cu 0))).add
        (contDiff_const.mul ((cy 0).pow 2))).add (contDiff_const.mul ((cu 0).pow 2))
    · have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witG p.1 p.2 1) = fun p ↦
          (1 / 2 : ℝ) * py 1 p + (1 / 4 : ℝ) * pu 1 p := by
        ext p; simp [witG, py, pu]
      change ContDiff ℝ ⊤ fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witG p.1 p.2 1
      rw [heq]
      exact (contDiff_const.mul (cy 1)).add (contDiff_const.mul (cu 1))
  · rw [contDiff_pi]
    intro i
    fin_cases i
    have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witK p.1 p.2 0) = fun p ↦
        py 0 p + py 1 p + pu 0 p + (py 0 p) ^ 2 + (py 1 p) ^ 2 + (pu 0 p) ^ 2 := rfl
    change ContDiff ℝ ⊤ fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witK p.1 p.2 0
    rw [heq]
    exact (((((cy 0).add (cy 1)).add (cu 0)).add ((cy 0).pow 2)).add ((cy 1).pow 2)).add
      ((cu 0).pow 2)

private lemma hasFDerivAt_wit_f_y (y u : Fin 2 → ℝ) :
    HasFDerivAt (fun y' ↦ witF y' u) (dotProductCLM (witFy y u)) y := by
  let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hp (i : Fin 2) : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' i) (p i) y := (p i).hasFDerivAt
  have h1 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' 0 - (1 / 2 : ℝ) * u 0) (p 0) y :=
    (hp 0).sub_const _
  have h2 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (y' 0) ^ 2)
      ((1 / 2 : ℝ) • ((2 * y 0) • p 0)) y := by
    have hs : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' 0 * y' 0) (y 0 • p 0 + y 0 • p 0) y :=
      (hp 0).mul (hp 0)
    have hsq : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ (y' 0) ^ 2) ((2 * y 0) • p 0) y := by
      simpa [sq, two_mul, add_smul] using hs
    exact hsq.const_mul (1 / 2 : ℝ)
  have h3 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (y' 1) ^ 2)
      ((1 / 2 : ℝ) • ((2 * y 1) • p 1)) y := by
    have hs : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' 1 * y' 1) (y 1 • p 1 + y 1 • p 1) y :=
      (hp 1).mul (hp 1)
    have hsq : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ (y' 1) ^ 2) ((2 * y 1) • p 1) y := by
      simpa [sq, two_mul, add_smul] using hs
    exact hsq.const_mul (1 / 2 : ℝ)
  have h4 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' 0 * u 0) (u 0 • p 0) y := by
    simpa [smul_eq_mul, mul_comm] using (hp 0).mul_const (u 0)
  have h5 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' 1 * u 1) (u 1 • p 1) y := by
    simpa [smul_eq_mul, mul_comm] using (hp 1).mul_const (u 1)
  have hsum := ((((((h1.add h2).add h3).add h4).add h5).add_const (2 * (u 0) ^ 2)).add_const
    (2 * (u 1) ^ 2))
  have heq : (p 0 + (1 / 2 : ℝ) • ((2 * y 0) • p 0) + (1 / 2 : ℝ) • ((2 * y 1) • p 1) +
      u 0 • p 0 + u 1 • p 1) = dotProductCLM (witFy y u) := by
    ext v
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, p, smul_eq_mul, dotProductCLM_apply,
      dotProduct, Fin.sum_univ_two, witFy, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  exact heq ▸ hsum

private lemma hasFDerivAt_wit_f_u (y u : Fin 2 → ℝ) :
    HasFDerivAt (fun u' ↦ witF y u') (dotProductCLM (witFu y u)) u := by
  let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hp (i : Fin 2) : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' i) (p i) u := (p i).hasFDerivAt
  have h0 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦
      y 0 - (1 / 2 : ℝ) * u' 0 + (1 / 2 : ℝ) * (y 0) ^ 2 + (1 / 2 : ℝ) * (y 1) ^ 2)
      (-(1 / 2 : ℝ) • p 0) u := by
    have hs := ((hp 0).const_mul (-(1 / 2 : ℝ))).const_add
      (y 0 + (1 / 2 : ℝ) * (y 0) ^ 2 + (1 / 2 : ℝ) * (y 1) ^ 2)
    have hfun : (fun u' : Fin 2 → ℝ ↦
        y 0 + (1 / 2 : ℝ) * (y 0) ^ 2 + (1 / 2 : ℝ) * (y 1) ^ 2 + (-(1 / 2 : ℝ) * u' 0)) =
        fun u' ↦ y 0 - (1 / 2 : ℝ) * u' 0 + (1 / 2 : ℝ) * (y 0) ^ 2 + (1 / 2 : ℝ) * (y 1) ^ 2 := by
      ext u'; ring
    exact hfun ▸ hs
  have h1 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ y 0 * u' 0) (y 0 • p 0) u :=
    (hp 0).const_mul (y 0)
  have h2 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ y 1 * u' 1) (y 1 • p 1) u :=
    (hp 1).const_mul (y 1)
  have h3 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ 2 * (u' 0) ^ 2)
      ((2 : ℝ) • ((2 * u 0) • p 0)) u := by
    have hs : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' 0 * u' 0) (u 0 • p 0 + u 0 • p 0) u :=
      (hp 0).mul (hp 0)
    have hsq : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ (u' 0) ^ 2) ((2 * u 0) • p 0) u := by
      simpa [sq, two_mul, add_smul] using hs
    exact hsq.const_mul 2
  have h4 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ 2 * (u' 1) ^ 2)
      ((2 : ℝ) • ((2 * u 1) • p 1)) u := by
    have hs : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' 1 * u' 1) (u 1 • p 1 + u 1 • p 1) u :=
      (hp 1).mul (hp 1)
    have hsq : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ (u' 1) ^ 2) ((2 * u 1) • p 1) u := by
      simpa [sq, two_mul, add_smul] using hs
    exact hsq.const_mul 2
  have hsum := (((h0.add h1).add h2).add h3).add h4
  have heq : ((-(1 / 2 : ℝ) • p 0) + y 0 • p 0 + y 1 • p 1 +
      (2 : ℝ) • ((2 * u 0) • p 0) + (2 : ℝ) • ((2 * u 1) • p 1)) = dotProductCLM (witFu y u) := by
    ext v
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, p, smul_eq_mul, dotProductCLM_apply,
      dotProduct, Fin.sum_univ_two, witFu, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  exact heq ▸ hsum

private lemma hasFDerivAt_wit_G_y (y u : Fin 2 → ℝ) :
    HasFDerivAt (fun y' ↦ witG y' u) (mulVecCLM (witGy y u)) y := by
  let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hp (i : Fin 2) : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' i) (p i) y := (p i).hasFDerivAt
  rw [mulVecCLM_def, hasFDerivAt_pi]
  intro i
  fin_cases i
  · have h0 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * y' 0 + (1 / 4 : ℝ) * u 0 +
        (1 / 4 : ℝ) * (y' 0) ^ 2 + (1 / 4 : ℝ) * (u 0) ^ 2)
        ((1 / 2 : ℝ) • p 0 + (1 / 4 : ℝ) • ((2 * y 0) • p 0)) y := by
      have hlin := ((hp 0).const_mul (1 / 2 : ℝ)).add_const ((1 / 4 : ℝ) * u 0)
      have hs : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' 0 * y' 0) (y 0 • p 0 + y 0 • p 0) y :=
        (hp 0).mul (hp 0)
      have hsq : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ (y' 0) ^ 2) ((2 * y 0) • p 0) y := by
        simpa [sq, two_mul, add_smul] using hs
      exact (hlin.add (hsq.const_mul (1 / 4 : ℝ))).add_const ((1 / 4 : ℝ) * (u 0) ^ 2)
    have hfun : (fun y' : Fin 2 → ℝ ↦ witG y' u 0) =
        fun y' ↦ (1 / 2 : ℝ) * y' 0 + (1 / 4 : ℝ) * u 0 + (1 / 4 : ℝ) * (y' 0) ^ 2 +
          (1 / 4 : ℝ) * (u 0) ^ 2 := by
      ext y'; simp [witG]
    have hclm : ((1 / 2 : ℝ) • p 0 + (1 / 4 : ℝ) • ((2 * y 0) • p 0)) =
        dotProductCLM (witGy y u 0) := by
      ext v
      simp [p, dotProductCLM_apply, dotProduct, witGy, Fin.sum_univ_two]
      ring
    exact hfun ▸ hclm ▸ h0
  · have h1 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * y' 1 + (1 / 4 : ℝ) * u 1)
        ((1 / 2 : ℝ) • p 1) y :=
      ((hp 1).const_mul (1 / 2 : ℝ)).add_const ((1 / 4 : ℝ) * u 1)
    have hfun : (fun y' : Fin 2 → ℝ ↦ witG y' u 1) =
        fun y' ↦ (1 / 2 : ℝ) * y' 1 + (1 / 4 : ℝ) * u 1 := by
      ext y'; simp [witG]
    have hclm : ((1 / 2 : ℝ) • p 1) = dotProductCLM (witGy y u 1) := by
      ext v
      simp [p, dotProductCLM_apply, dotProduct, witGy, Fin.sum_univ_two]
    exact hfun ▸ hclm ▸ h1

private lemma hasFDerivAt_wit_G_u (y u : Fin 2 → ℝ) :
    HasFDerivAt (fun u' ↦ witG y u') (mulVecCLM (witGu y u)) u := by
  let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hp (i : Fin 2) : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' i) (p i) u := (p i).hasFDerivAt
  rw [mulVecCLM_def, hasFDerivAt_pi]
  intro i
  fin_cases i
  · have h0 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * y 0 + (1 / 4 : ℝ) * u' 0 +
        (1 / 4 : ℝ) * (y 0) ^ 2 + (1 / 4 : ℝ) * (u' 0) ^ 2)
        ((1 / 4 : ℝ) • p 0 + (1 / 4 : ℝ) • ((2 * u 0) • p 0)) u := by
      have hlin := ((hp 0).const_mul (1 / 4 : ℝ)).const_add ((1 / 2 : ℝ) * y 0)
      have hs : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' 0 * u' 0) (u 0 • p 0 + u 0 • p 0) u :=
        (hp 0).mul (hp 0)
      have hsq : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ (u' 0) ^ 2) ((2 * u 0) • p 0) u := by
        simpa [sq, two_mul, add_smul] using hs
      have hadd := (hlin.add_const ((1 / 4 : ℝ) * (y 0) ^ 2)).add (hsq.const_mul (1 / 4 : ℝ))
      exact hadd.congr_of_eventuallyEq (Eventually.of_forall fun u' ↦ by simp)
    have hclm : ((1 / 4 : ℝ) • p 0 + (1 / 4 : ℝ) • ((2 * u 0) • p 0)) =
        dotProductCLM (witGu y u 0) := by
      ext v
      simp [p, dotProductCLM_apply, dotProduct, witGu, Fin.sum_univ_two]
      ring
    exact hclm ▸ h0
  · have h1 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * y 1 + (1 / 4 : ℝ) * u' 1)
        ((1 / 4 : ℝ) • p 1) u :=
      ((hp 1).const_mul (1 / 4 : ℝ)).const_add ((1 / 2 : ℝ) * y 1)
    have hfun : (fun u' : Fin 2 → ℝ ↦ witG y u' 1) =
        fun u' ↦ (1 / 2 : ℝ) * y 1 + (1 / 4 : ℝ) * u' 1 := by
      ext u'; simp [witG]
    have hclm : ((1 / 4 : ℝ) • p 1) = dotProductCLM (witGu y u 1) := by
      ext v
      simp [p, dotProductCLM_apply, dotProduct, witGu, Fin.sum_univ_two]
    exact hfun ▸ hclm ▸ h1

private lemma hasFDerivAt_wit_k_y (y u : Fin 2 → ℝ) :
    HasFDerivAt (fun y' ↦ witK y' u) (mulVecCLM (witKy y u)) y := by
  let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hp (i : Fin 2) : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' i) (p i) y := (p i).hasFDerivAt
  rw [mulVecCLM_def, hasFDerivAt_pi]
  intro i
  fin_cases i
  have hs0' : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' 0 * y' 0) (y 0 • p 0 + y 0 • p 0) y :=
    (hp 0).mul (hp 0)
  have hs0 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ (y' 0) ^ 2) ((2 * y 0) • p 0) y := by
    simpa [sq, two_mul, add_smul] using hs0'
  have hs1' : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' 1 * y' 1) (y 1 • p 1 + y 1 • p 1) y :=
    (hp 1).mul (hp 1)
  have hs1 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ (y' 1) ^ 2) ((2 * y 1) • p 1) y := by
    simpa [sq, two_mul, add_smul] using hs1'
  have hsum := (((((hp 0).add (hp 1)).add_const (u 0)).add hs0).add hs1).add_const ((u 0) ^ 2)
  have hclm : (p 0 + p 1 + (2 * y 0) • p 0 + (2 * y 1) • p 1) =
      dotProductCLM (witKy y u 0) := by
    ext v
    simp [p, dotProductCLM_apply, dotProduct, witKy, Fin.sum_univ_two]
    ring
  exact hclm ▸ hsum

private lemma hasFDerivAt_wit_k_u (y u : Fin 2 → ℝ) :
    HasFDerivAt (fun u' ↦ witK y u') (mulVecCLM (witKu y u)) u := by
  let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hp (i : Fin 2) : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' i) (p i) u := (p i).hasFDerivAt
  rw [mulVecCLM_def, hasFDerivAt_pi]
  intro i
  fin_cases i
  have hs0' : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' 0 * u' 0) (u 0 • p 0 + u 0 • p 0) u :=
    (hp 0).mul (hp 0)
  have hs0 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ (u' 0) ^ 2) ((2 * u 0) • p 0) u := by
    simpa [sq, two_mul, add_smul] using hs0'
  have hsum := (((((hp 0).const_add (y 0 + y 1)).add_const ((y 0) ^ 2)).add_const ((y 1) ^ 2)).add
    hs0)
  have hre : (fun u' : Fin 2 → ℝ ↦ y 0 + y 1 + u' 0 + (y 0) ^ 2 + (y 1) ^ 2 + (u' 0) ^ 2) =
      fun u' ↦ (y 0 + y 1 + u' 0) + (y 0) ^ 2 + (y 1) ^ 2 + (u' 0) ^ 2 := by
    ext u'; ring
  have hclm : (p 0 + (2 * u 0) • p 0) = dotProductCLM (witKu y u 0) := by
    ext v
    simp [p, dotProductCLM_apply, dotProduct, witKu]
    ring
  exact hre ▸ hclm ▸ hsum

private lemma wit_gradYLag_eq (y u lam : Fin 2 → ℝ) (mu : Fin 1 → ℝ) :
    gradYLag witF witG witK y u lam mu =
      witFy y u + (deltaJacobian (witGy y u))ᵀ *ᵥ lam + (witKy y u)ᵀ *ᵥ mu :=
  gradYLag_eq_matrix_mulVec lam mu (hasFDerivAt_wit_f_y y u)
    (hasFDerivAt_wit_G_y y u) (hasFDerivAt_wit_k_y y u)

private lemma wit_gradULag_eq (y u lam : Fin 2 → ℝ) (mu : Fin 1 → ℝ) :
    gradULag witF witG witK y u lam mu =
      witFu y u + (witGu y u)ᵀ *ᵥ lam + (witKu y u)ᵀ *ᵥ mu :=
  gradULag_eq_matrix_mulVec lam mu (hasFDerivAt_wit_f_u y u)
    (hasFDerivAt_wit_G_u y u) (hasFDerivAt_wit_k_u y u)

private lemma hasFDerivAt_wit_gradYLag_y (y u lam : Fin 2 → ℝ) (mu : Fin 1 → ℝ) :
    HasFDerivAt (fun y' ↦ gradYLag witF witG witK y' u lam mu)
      (mulVecCLM (witNyy y u lam mu)) y := by
  let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hp (i : Fin 2) : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' i) (p i) y := (p i).hasFDerivAt
  rw [mulVecCLM_def, hasFDerivAt_pi]
  intro i
  fin_cases i
  · have hre : (fun y' ↦ gradYLag witF witG witK y' u lam mu 0) = fun y' ↦
        (1 + (1 / 2) * lam 0 + 2 * mu 0) * y' 0 + (1 + u 0 - (1 / 2) * lam 0 + mu 0) := by
      ext y'
      rw [wit_gradYLag_eq]
      simp [witFy, witGy, witKy, deltaJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hclm : ((1 + (1 / 2) * lam 0 + 2 * mu 0) • p 0) =
        dotProductCLM (witNyy y u lam mu 0) := by
      ext v
      simp [p, dotProductCLM_apply, dotProduct, witNyy, Fin.sum_univ_two]
    exact hre ▸ hclm ▸ ((hp 0).const_mul _).add_const _
  · have hre : (fun y' ↦ gradYLag witF witG witK y' u lam mu 1) = fun y' ↦
        (1 + 2 * mu 0) * y' 1 + (u 1 - (1 / 2) * lam 1 + mu 0) := by
      ext y'
      rw [wit_gradYLag_eq]
      simp [witFy, witGy, witKy, deltaJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hclm : ((1 + 2 * mu 0) • p 1) = dotProductCLM (witNyy y u lam mu 1) := by
      ext v
      simp [p, dotProductCLM_apply, dotProduct, witNyy, Fin.sum_univ_two]
    exact hre ▸ hclm ▸ ((hp 1).const_mul _).add_const _

private lemma hasFDerivAt_wit_gradYLag_u (y u lam : Fin 2 → ℝ) (mu : Fin 1 → ℝ) :
    HasFDerivAt (fun u' ↦ gradYLag witF witG witK y u' lam mu) (mulVecCLM witNyu) u := by
  let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hp (i : Fin 2) : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' i) (p i) u := (p i).hasFDerivAt
  rw [mulVecCLM_def, hasFDerivAt_pi]
  intro i
  fin_cases i
  · have hre : (fun u' ↦ gradYLag witF witG witK y u' lam mu 0) = fun u' ↦
        u' 0 + (1 + y 0 + (-(1 / 2) + (1 / 2) * y 0) * lam 0 + (1 + 2 * y 0) * mu 0) := by
      ext u'
      rw [wit_gradYLag_eq]
      simp [witFy, witGy, witKy, deltaJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hclm : p 0 = dotProductCLM (witNyu 0) := by
      ext v
      simp [p, dotProductCLM_apply, dotProduct, witNyu, Fin.sum_univ_two]
    exact hre ▸ hclm ▸ (hp 0).add_const _
  · have hre : (fun u' ↦ gradYLag witF witG witK y u' lam mu 1) = fun u' ↦
        u' 1 + (y 1 - (1 / 2) * lam 1 + (1 + 2 * y 1) * mu 0) := by
      ext u'
      rw [wit_gradYLag_eq]
      simp [witFy, witGy, witKy, deltaJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hclm : p 1 = dotProductCLM (witNyu 1) := by
      ext v
      simp [p, dotProductCLM_apply, dotProduct, witNyu, Fin.sum_univ_two]
    exact hre ▸ hclm ▸ (hp 1).add_const _

private lemma wit_Gy_star_norm : ‖witGy witYStar witUStar‖ ≤ witRho := by
  have heq : witGy witYStar witUStar = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witGy, witYStar]
  rw [heq, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num [witRho]) fun x ↦ ?_
  have hclm : ((Matrix.toEuclideanLin (𝕜 := ℝ) ≪≫ₗ LinearMap.toContinuousLinearMap)
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) x = (1 / 2 : ℝ) • x := by
    apply WithLp.ofLp_injective 2
    ext i
    simp
  rw [hclm, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rfl

private lemma wit_reducedHessian_eq :
    reducedHessian (witNyy witYStar witUStar witLamStar witMuStar) witNyu
      (witNuu witYStar witUStar witLamStar witMuStar)
      (witGy witYStar witUStar) (witGu witYStar witUStar) =
      Matrix.diagonal ![6.5, 5.25] := by
  have hS : stateSensitivity (witGy witYStar witUStar) (witGu witYStar witUStar) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hdG : deltaJacobian (witGy witYStar witUStar) =
        (-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witGy, witYStar] <;> norm_num
    have hinv : (deltaJacobian (witGy witYStar witUStar))⁻¹ =
        (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hdG]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [stateSensitivity_def, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [witGu, witUStar]
    · norm_num
    · norm_num
  rw [reducedHessian_def, hS]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witNyy, witNyu, witNuu, witLamStar, witMuStar] <;> norm_num

private lemma wit_matrix_posDef_of_diag_pos {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) :
    (Matrix.diagonal a).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simp [Matrix.isHermitian_iff_isSymm])
    fun v hv ↦ ?_
  have hne : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  change 0 < star v ⬝ᵥ (Matrix.diagonal a *ᵥ v)
  rw [star_trivial, dotProduct]
  simp only [Matrix.mulVec_diagonal]
  have hterm (i : Fin m) : 0 ≤ v i * (a i * v i) := by
    have heq : v i * (a i * v i) = a i * (v i) ^ 2 := by ring
    rw [heq]
    exact mul_nonneg (ha i).le (sq_nonneg _)
  have hi_pos : 0 < v i₀ * (a i₀ * v i₀) := by
    have heq : v i₀ * (a i₀ * v i₀) = a i₀ * (v i₀) ^ 2 := by ring
    rw [heq]
    exact mul_pos (ha i₀) (sq_pos_of_ne_zero hi₀)
  exact Finset.sum_pos' (fun i _ ↦ hterm i) ⟨i₀, Finset.mem_univ i₀, hi_pos⟩

private lemma wit_continuous_blocks :
    Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
      hTildeOne witAlpha witBeta (witNyy p.1 p.2.1 p.2.2.1 p.2.2.2) witNyu
        (witNuu p.1 p.2.1 p.2.2.1 p.2.2.2) (witGy p.1 p.2.1) (witGu p.1 p.2.1)
        (witKy p.1 p.2.1)) ∧
      Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
        witAlpha • witK p.1 p.2.1 + p.2.2.2) := by
  let fy : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ)) → Fin 2 → ℝ := fun p ↦ p.1
  let fu : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ)) → Fin 2 → ℝ := fun p ↦ p.2.1
  let flam : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ)) → Fin 2 → ℝ :=
    fun p ↦ p.2.2.1
  let fmu : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ)) → Fin 1 → ℝ :=
    fun p ↦ p.2.2.2
  have cy : Continuous fy := continuous_fst
  have cu : Continuous fu := continuous_fst.comp continuous_snd
  have clam : Continuous flam := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have cmu : Continuous fmu := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have cNyy : Continuous fun p ↦ witNyy (fy p) (fu p) (flam p) (fmu p) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      dsimp only [witNyy, Matrix.diagonal, Matrix.of_apply] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        Fin.one_eq_zero_iff]
    · exact ((continuous_const.add (continuous_const.mul ((continuous_apply 0).comp clam))).add
        (continuous_const.mul ((continuous_apply 0).comp cmu)))
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.add (continuous_const.mul ((continuous_apply 0).comp cmu))
  have cNuu : Continuous fun p ↦ witNuu (fy p) (fu p) (flam p) (fmu p) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      dsimp only [witNuu, Matrix.diagonal, Matrix.of_apply] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        Fin.one_eq_zero_iff]
    · exact ((continuous_const.add (continuous_const.mul ((continuous_apply 0).comp clam))).add
        (continuous_const.mul ((continuous_apply 0).comp cmu)))
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have cGy : Continuous fun p ↦ witGy (fy p) (fu p) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      dsimp only [witGy, Matrix.diagonal, Matrix.of_apply] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        Fin.one_eq_zero_iff]
    · exact continuous_const.add (continuous_const.mul ((continuous_apply 0).comp cy))
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have cGu : Continuous fun p ↦ witGu (fy p) (fu p) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      dsimp only [witGu, Matrix.diagonal, Matrix.of_apply] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        Fin.one_eq_zero_iff]
    · exact continuous_const.add (continuous_const.mul ((continuous_apply 0).comp cu))
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have cKy : Continuous fun p ↦ witKy (fy p) (fu p) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i; fin_cases j <;>
      dsimp only [witKy, Matrix.of_apply] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    · exact continuous_const.add (continuous_const.mul ((continuous_apply 0).comp cy))
    · exact continuous_const.add (continuous_const.mul ((continuous_apply 1).comp cy))
  have cdG : Continuous fun p ↦ deltaJacobian (witGy (fy p) (fu p)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [deltaJacobian_apply]
    exact (continuous_apply j |>.comp (continuous_apply i |>.comp cGy)).sub continuous_const
  have cT {a b : ℕ}
      {M : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ)) → Matrix (Fin a) (Fin b) ℝ}
      (hM : Continuous M) : Continuous fun p ↦ (M p)ᵀ :=
    continuous_matrix fun i j ↦ (continuous_apply i).comp ((continuous_apply j).comp hM)
  have cMul {a b c : ℕ}
      {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ)) → Matrix (Fin a) (Fin b) ℝ}
      {B : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ)) → Matrix (Fin b) (Fin c) ℝ}
      (hA : Continuous A) (hB : Continuous B) : Continuous fun p ↦ A p * B p := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.mul_apply]
    induction (Finset.univ : Finset (Fin b)) using Finset.induction with
    | empty => simpa using continuous_const
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (((continuous_apply k).comp ((continuous_apply i).comp hA)).mul
        ((continuous_apply j).comp ((continuous_apply k).comp hB))).add ih
  have cdGT := cT cdG
  have cGuT := cT cGu
  have cH11 : Continuous fun p ↦ hElevenBlock witAlpha witBeta
      (witNyy (fy p) (fu p) (flam p) (fmu p)) witNyu
      (witNuu (fy p) (fu p) (flam p) (fmu p)) (witGy (fy p) (fu p)) (witGu (fy p) (fu p)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [hElevenBlock_def, blockMatrix3_def]
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact ((continuous_apply j |>.comp (continuous_apply i |>.comp cNyy)).add
        (continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
          (cMul cdGT cdG))))).add
        (continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
          (cMul cNyy cNyy))))
    · exact (continuous_const.add (continuous_const.mul
        (continuous_apply j |>.comp (continuous_apply i |>.comp (cMul cdGT cGu))))).add
        (continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
          (cMul cNyy continuous_const))))
    · exact (continuous_apply j |>.comp (continuous_apply i |>.comp cdGT)).add
        (continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
          (cMul cNyy cdGT))))
    · exact (continuous_const.add (continuous_const.mul
        (continuous_apply j |>.comp (continuous_apply i |>.comp (cMul cGuT cdG))))).add
        (continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
          (cMul continuous_const cNyy))))
    · exact ((continuous_apply j |>.comp (continuous_apply i |>.comp cNuu)).add
        (continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
          (cMul cGuT cGu))))).add continuous_const
    · exact (continuous_apply j |>.comp (continuous_apply i |>.comp cGuT)).add
        (continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
          (cMul continuous_const cdGT))))
    · exact (continuous_apply j |>.comp (continuous_apply i |>.comp cdG)).add
        (continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
          (cMul cdG cNyy))))
    · exact (continuous_apply j |>.comp (continuous_apply i |>.comp cGu)).add
        (continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
          (cMul cdG continuous_const))))
    · exact continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
        (cMul cdG cdGT)))
  have cH1 : Continuous fun p ↦ hTildeOne witAlpha witBeta
      (witNyy (fy p) (fu p) (flam p) (fmu p)) witNyu
      (witNuu (fy p) (fu p) (flam p) (fmu p)) (witGy (fy p) (fu p)) (witGu (fy p) (fu p))
      (witKy (fy p) (fu p)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [hTildeOne_def]
    rcases i with i | i <;> rcases j with j | j <;>
      dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact continuous_apply j |>.comp (continuous_apply i |>.comp cH11)
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_const.mul (continuous_apply j |>.comp (continuous_apply i |>.comp
        (cMul cKy (cT cKy))))).sub continuous_const
  have cz : Continuous fun p ↦ witAlpha • witK (fy p) (fu p) + fmu p := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, witK]
    have c0y := (continuous_apply 0).comp cy
    have c1y := (continuous_apply 1).comp cy
    have c0u := (continuous_apply 0).comp cu
    have c0mu := (continuous_apply 0).comp cmu
    exact (continuous_const.mul
      ((((((c0y.add c1y).add c0u).add (c0y.pow 2)).add (c1y.pow 2)).add (c0u.pow 2)))).add c0mu
  exact ⟨cH1, cz⟩

/-- Joint non-vacuity witness for the complete coupled framework (Sections 2–6):
on the nonlinear $m = 2, n = 2, r = 1$ system (`witF`, `witG`, `witK`) with nonzero contraction
$\|G_y(x^*)\|_2 = 1/2 \le \rho < 1$, nonzero multiplier $\lambda^* = (2, 0)$, and weakly active
inequality boundary $z^* = \alpha k(x^*) + \mu^* = 0$:
1. $f, G, k$ are $C^\infty$ and $x^*$ is a slack KKT point with $s(x^*) = 0$ and
   $\nabla \mathcal{L}^a_{\mathrm{red}}(x^*) = 0$.
2. $\nabla \mathcal{L}^a_{\mathrm{red}} = -M_{\mathrm{rep}} s$ holds at $x^*$ (and everywhere in
   $(y, u, \lambda, \mu)$).
3. All dominance conditions ($H_{\mathrm{red}} \succ 0$,
   $\alpha\beta \Delta G_y^\top \Delta G_y \succ I + \beta N_{yy}$,
   $\alpha\beta k_y k_y^\top \succ I$, $0 < \|G_y\| \le \rho < 1$) hold simultaneously.
4. $\tilde{H}_1 + \tilde{H}_2(D) \succ 0$ and the full generalized Hessian
   $\tilde{H}_1 + \tilde{H}_2(D) + \tilde{H}_{3,\Phi}(D) \succ 0$ hold uniformly across all
   admissible selections $D \in \partial \phi(z)$ in a neighborhood of $x^*$.
5. The Section 6 preconditioner $\check{B}$ is positive definite for every admissible selection
   $D \in \partial \phi(z^*)$. -/
theorem witness_joint_nonvacuity :
    let xStar := packState witYStar witUStar witLamStar witMuStar
    let Gy₀ := witGy witYStar witUStar
    let Gu₀ := witGu witYStar witUStar
    let ky₀ := witKy witYStar witUStar
    let ku₀ := witKu witYStar witUStar
    let Nyy₀ := witNyy witYStar witUStar witLamStar witMuStar
    let Nuu₀ := witNuu witYStar witUStar witLamStar witMuStar
    ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witF p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witG p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witK p.1 p.2) ∧
      0 < ‖Gy₀‖ ∧ ‖Gy₀‖ ≤ witRho ∧ witRho < 1 ∧
      IsSlackKKTFirstOrder witF witG witK witYStar witUStar witLamStar witMuStar 0 ∧
      oneShotStep witF witG witK witAlpha witYStar witUStar witLamStar witMuStar = 0 ∧
      coordGrad (doublyAugLagReducedBlock witF witG witK witAlpha witBeta) xStar =
        -(oneShotMatrixRep witAlpha witBeta Gy₀ Gu₀ ky₀ ku₀ Nyy₀ witNyuᵀ *ᵥ
          oneShotStep witF witG witK witAlpha witYStar witUStar witLamStar witMuStar) ∧
      (reducedHessian Nyy₀ witNyu Nuu₀ Gy₀ Gu₀).PosDef ∧
      ((witAlpha * witBeta) • ((deltaJacobian Gy₀)ᵀ * deltaJacobian Gy₀) -
        (1 + witBeta • Nyy₀)).PosDef ∧
      ((witAlpha * witBeta) • (ky₀ * ky₀ᵀ) - (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
      (∀ d : Fin 1 → ℝ, IsAdmissibleDiag (witAlpha • witK witYStar witUStar + witMuStar) d →
        (hTildeOne witAlpha witBeta Nyy₀ witNyu Nuu₀ Gy₀ Gu₀ ky₀ +
          hTildeTwo witAlpha ky₀ ku₀ d).PosDef ∧
        (hTildeOne witAlpha witBeta Nyy₀ witNyu Nuu₀ Gy₀ Gu₀ ky₀ +
          hTildeTwo witAlpha ky₀ ku₀ d +
          hTildeThreePhi witKyy witKyu witKuy witKuu d
            (witAlpha • witK witYStar witUStar + witMuStar)).PosDef ∧
        (multiplierPreconditioner witAlpha witBeta 0 ky₀ d).PosDef) ∧
      (∀ᶠ p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) in
          𝓝 (witYStar, witUStar, witLamStar, witMuStar),
        ∀ d : Fin 1 → ℝ, IsAdmissibleDiag (witAlpha • witK p.1 p.2.1 + p.2.2.2) d →
          (hTildeOne witAlpha witBeta (witNyy p.1 p.2.1 p.2.2.1 p.2.2.2) witNyu
            (witNuu p.1 p.2.1 p.2.2.1 p.2.2.2) (witGy p.1 p.2.1) (witGu p.1 p.2.1)
            (witKy p.1 p.2.1) +
            hTildeTwo witAlpha (witKy p.1 p.2.1) (witKu p.1 p.2.1) d +
            hTildeThreePhi witKyy witKyu witKuy witKuu d
              (witAlpha • witK p.1 p.2.1 + p.2.2.2)).PosDef) := by
  intro xStar Gy₀ Gu₀ ky₀ ku₀ Nyy₀ Nuu₀
  obtain ⟨hcf, hcg, hck⟩ := wit_contDiff
  have hGy_pos : 0 < ‖Gy₀‖ := by
    by_contra hle
    have h0 : ‖Gy₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hm0 : Gy₀ = 0 := norm_eq_zero.mp h0
    have h00 := congr_fun (congr_fun hm0 0) 0
    simp [Gy₀, witGy, witYStar] at h00
  have hkkt : IsSlackKKTFirstOrder witF witG witK witYStar witUStar witLamStar witMuStar 0 := by
    rw [isSlackKKTFirstOrder_def]
    refine ⟨?_, ?_, by ext i; fin_cases i <;> simp [witG, witYStar, witUStar],
      by ext i; fin_cases i; simp [witK, witYStar, witUStar]⟩
    · rw [wit_gradYLag_eq]
      ext i; fin_cases i <;>
        simp [witFy, witGy, witKy, witYStar, witUStar, witLamStar, witMuStar,
          deltaJacobian_def, Matrix.mulVec, dotProduct]; norm_num
    · rw [wit_gradULag_eq]
      ext i; fin_cases i <;>
        simp [witFu, witGu, witKu, witYStar, witUStar, witLamStar, witMuStar]; norm_num
  have hopt : optimalSlack (witK witYStar witUStar) witAlpha witMuStar = 0 := by
    ext i
    simp [optimalSlack_apply, witK, witYStar, witUStar, witMuStar]
  have hstep : oneShotStep witF witG witK witAlpha witYStar witUStar witLamStar witMuStar = 0 :=
    (oneShotStep_eq_zero_iff_kkt (by norm_num [witAlpha])
      (differentiableAt_shiftedLagrangian_y witLamStar witMuStar
        (hasFDerivAt_wit_f_y witYStar witUStar).differentiableAt
        (hasFDerivAt_wit_G_y witYStar witUStar).differentiableAt
        (hasFDerivAt_wit_k_y witYStar witUStar).differentiableAt)).mpr (hopt ▸ hkkt)
  have hcf2 : ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witF p.1 p.2)
      (witYStar, witUStar) := hcf.contDiffAt.of_le (by simp)
  have hcg2 : ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witG p.1 p.2)
      (witYStar, witUStar) := hcg.contDiffAt.of_le (by simp)
  have hck2 : ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witK p.1 p.2)
      (witYStar, witUStar) := hck.contDiffAt.of_le (by simp)
  have hgrad : coordGrad (doublyAugLagReducedBlock witF witG witK witAlpha witBeta) xStar =
      -(oneShotMatrixRep witAlpha witBeta Gy₀ Gu₀ ky₀ ku₀ Nyy₀ witNyuᵀ *ᵥ
        oneShotStep witF witG witK witAlpha witYStar witUStar witLamStar witMuStar) := by
    have hdiff := hasFDerivAt_doublyAugLagReducedBlock_of_contDiffAt (alpha := witAlpha)
      (by norm_num [witAlpha]) witBeta witLamStar witMuStar hcf2 hcg2 hck2
    have hgrad_all := hasFDerivAt_eq_blockDotProductCLM hdiff
    have hGy_eq : jacobianMatrix (fun y' ↦ witG y' witUStar) witYStar = Gy₀ :=
      hasFDerivAt_eq_jacobianMatrix (hasFDerivAt_wit_G_y witYStar witUStar)
    have hGu_eq : jacobianMatrix (fun u' ↦ witG witYStar u') witUStar = Gu₀ :=
      hasFDerivAt_eq_jacobianMatrix (hasFDerivAt_wit_G_u witYStar witUStar)
    have hky_eq : jacobianMatrix (fun y' ↦ witK y' witUStar) witYStar = ky₀ :=
      hasFDerivAt_eq_jacobianMatrix (hasFDerivAt_wit_k_y witYStar witUStar)
    have hku_eq : jacobianMatrix (fun u' ↦ witK witYStar u') witUStar = ku₀ :=
      hasFDerivAt_eq_jacobianMatrix (hasFDerivAt_wit_k_u witYStar witUStar)
    have hNyy_eq : jacobianMatrix (fun y' ↦ gradYShifted witF witG witK y' witUStar
        witLamStar witMuStar) witYStar = Nyy₀ := by
      have hy1 := (hasFDerivAt_wit_gradYLag_y witYStar witUStar witLamStar witMuStar).add_const
        witLamStar
      have hsub : (fun y' ↦ gradYLag witF witG witK y' witUStar witLamStar witMuStar + witLamStar) =
          fun y' ↦ gradYShifted witF witG witK y' witUStar witLamStar witMuStar := by
        ext y'
        rw [gradYLag_eq_gradYShifted_sub (differentiableAt_shiftedLagrangian_y witLamStar witMuStar
          (hasFDerivAt_wit_f_y y' witUStar).differentiableAt
          (hasFDerivAt_wit_G_y y' witUStar).differentiableAt
          (hasFDerivAt_wit_k_y y' witUStar).differentiableAt), sub_add_cancel]
      exact hasFDerivAt_eq_jacobianMatrix (hsub ▸ hy1)
    have hNuy_eq : jacobianMatrix (fun y' ↦ gradUShifted witF witG witK y' witUStar
        witLamStar witMuStar) witYStar = witNyuᵀ := by
      rw [shiftedHessian_uy_eq_transpose_yu_of_contDiffAt witLamStar witMuStar hcf2 hcg2 hck2]
      have hu1 := (hasFDerivAt_wit_gradYLag_u witYStar witUStar witLamStar witMuStar).add_const
        witLamStar
      have hsub : (fun u' ↦ gradYLag witF witG witK witYStar u' witLamStar witMuStar + witLamStar) =
          fun u' ↦ gradYShifted witF witG witK witYStar u' witLamStar witMuStar := by
        ext u'
        rw [gradYLag_eq_gradYShifted_sub (differentiableAt_shiftedLagrangian_y witLamStar witMuStar
          (hasFDerivAt_wit_f_y witYStar u').differentiableAt
          (hasFDerivAt_wit_G_y witYStar u').differentiableAt
          (hasFDerivAt_wit_k_y witYStar u').differentiableAt), sub_add_cancel]
      rw [hasFDerivAt_eq_jacobianMatrix (hsub ▸ hu1)]
    simpa only [xStar, hGy_eq, hGu_eq, hky_eq, hku_eq, hNyy_eq, hNuy_eq] using hgrad_all
  have hRed : (reducedHessian Nyy₀ witNyu Nuu₀ Gy₀ Gu₀).PosDef := by
    change (reducedHessian (witNyy witYStar witUStar witLamStar witMuStar) witNyu
      (witNuu witYStar witUStar witLamStar witMuStar) (witGy witYStar witUStar)
      (witGu witYStar witUStar)).PosDef
    rw [wit_reducedHessian_eq]
    exact wit_matrix_posDef_of_diag_pos fun i ↦ by fin_cases i <;> norm_num
  have hState : ((witAlpha * witBeta) • ((deltaJacobian Gy₀)ᵀ * deltaJacobian Gy₀) -
      (1 + witBeta • Nyy₀)).PosDef := by
    have heq : (witAlpha * witBeta) • ((deltaJacobian Gy₀)ᵀ * deltaJacobian Gy₀) -
        (1 + witBeta • Nyy₀) = Matrix.diagonal ![1, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Gy₀, Nyy₀, witGy, witNyy, witAlpha, witBeta, deltaJacobian_def, witYStar,
          witLamStar, witMuStar, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [heq]
    exact wit_matrix_posDef_of_diag_pos fun i ↦ by fin_cases i <;> norm_num
  have hkDom : ((witAlpha * witBeta) • (ky₀ * ky₀ᵀ) - (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
    have heq : (witAlpha * witBeta) • (ky₀ * ky₀ᵀ) - (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal ![47] := by
      ext i j; fin_cases i; fin_cases j
      simp [ky₀, witKy, witAlpha, witBeta, witYStar, Matrix.mul_apply]
      norm_num
    rw [heq]
    exact wit_matrix_posDef_of_diag_pos fun i ↦ by fin_cases i; norm_num
  have hz0 : witAlpha • witK witYStar witUStar + witMuStar = 0 := by
    ext i; fin_cases i; simp [witK, witYStar, witUStar, witMuStar]
  have hpoint : ∀ d : Fin 1 → ℝ,
      IsAdmissibleDiag (witAlpha • witK witYStar witUStar + witMuStar) d →
      (hTildeOne witAlpha witBeta Nyy₀ witNyu Nuu₀ Gy₀ Gu₀ ky₀ +
        hTildeTwo witAlpha ky₀ ku₀ d).PosDef ∧
      (hTildeOne witAlpha witBeta Nyy₀ witNyu Nuu₀ Gy₀ Gu₀ ky₀ +
        hTildeTwo witAlpha ky₀ ku₀ d +
        hTildeThreePhi witKyy witKyu witKuy witKuu d
          (witAlpha • witK witYStar witUStar + witMuStar)).PosDef ∧
      (multiplierPreconditioner witAlpha witBeta 0 ky₀ d).PosDef := by
    intro d hd
    have h12 := posDef_hTildeOne_add_hTildeTwo (by norm_num [witAlpha]) (by norm_num [witBeta])
      witNyu Gu₀ ky₀ ku₀ (by simp [Nyy₀, witNyy]) (by simp [Nuu₀, witNuu])
      wit_Gy_star_norm (by norm_num [witRho]) hRed hState hkDom hd
    have h3zero : hTildeThreePhi witKyy witKyu witKuy witKuu d
        (witAlpha • witK witYStar witUStar + witMuStar) = 0 :=
      hTildeThreePhi_eq_zero_of_nonpos witKyy witKyu witKuy witKuu hd (fun i ↦ by rw [hz0]; simp)
    have hB := posDef_multiplierPreconditioner_of_dom (by norm_num [witAlpha]) witBeta le_rfl ky₀
      hkDom hd
    exact ⟨h12, by simpa [h3zero] using h12, hB⟩
  have hnhds : ∀ᶠ p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) in
      𝓝 (witYStar, witUStar, witLamStar, witMuStar),
      ∀ d : Fin 1 → ℝ, IsAdmissibleDiag (witAlpha • witK p.1 p.2.1 + p.2.2.2) d →
        (hTildeOne witAlpha witBeta (witNyy p.1 p.2.1 p.2.2.1 p.2.2.2) witNyu
          (witNuu p.1 p.2.1 p.2.2.1 p.2.2.2) (witGy p.1 p.2.1) (witGu p.1 p.2.1)
          (witKy p.1 p.2.1) +
          hTildeTwo witAlpha (witKy p.1 p.2.1) (witKu p.1 p.2.1) d +
          hTildeThreePhi witKyy witKyu witKuy witKuu d
            (witAlpha • witK p.1 p.2.1 + p.2.2.2)).PosDef := by
    refine exists_nhds_posDef_fullHessian_of_z_eq_zero (X := (Fin 2 → ℝ) × (Fin 2 → ℝ) ×
        (Fin 2 → ℝ) × (Fin 1 → ℝ))
      (by norm_num [witAlpha]) (by norm_num [witBeta])
      (fun p ↦ witNyy p.1 p.2.1 p.2.2.1 p.2.2.2) (fun _ ↦ witNyu)
      (fun p ↦ witNuu p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p ↦ witGy p.1 p.2.1)
      (fun p ↦ witGu p.1 p.2.1) (fun p ↦ witKy p.1 p.2.1) (fun p ↦ witKu p.1 p.2.1)
      (fun _ ↦ witKyy) (fun _ ↦ witKyu) (fun _ ↦ witKuy) (fun _ ↦ witKuu)
      (fun p ↦ witAlpha • witK p.1 p.2.1 + p.2.2.2)
      (fun p ↦ by simp [witNyy]) (fun p ↦ by simp [witNuu])
      (fun _ l ↦ by simp [witKyy]) (fun _ l ↦ by simp [witKuu]) (fun _ l ↦ by simp [witKuy, witKyu])
      wit_continuous_blocks.1.continuousAt wit_continuous_blocks.2.continuousAt hz0
      wit_Gy_star_norm (by norm_num [witRho]) hRed hState hkDom (M := 2) (by norm_num) ?_
    refine Eventually.of_forall fun _ ↦ ⟨?_, ?_, ?_, ?_⟩
    · intro l i j; fin_cases l; fin_cases i <;> fin_cases j <;> simp [witKyy]
    · intro l i j; simp [witKyu]
    · intro l i j; simp [witKuy]
    · intro l i j; fin_cases l; fin_cases i <;> fin_cases j <;> simp [witKuu]
  exact ⟨hcf, hcg, hck, hGy_pos, wit_Gy_star_norm, by norm_num [witRho], hkkt, hstep, hgrad,
    hRed, hState, hkDom, hpoint, hnhds⟩

end NonlinearWitness

end Papers.arxiv_2606_02925

