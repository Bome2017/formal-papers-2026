module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Approximate 2D Ising Free Energy, Effective Coupling, and Elliptic Calculus

Effective coupling parameter $\eta(\beta, J, H)$, elliptic moduli $\kappa(\eta)$ and
$\kappa'(\eta)$, reduced elliptic logarithmic integral $I(\kappa)$, and small-angle approximate
dimensionless free energy $\beta F_a(\beta, J, H)$ and free energy per spin $F_a(\beta, J, H)$
for the isotropic two-dimensional square-lattice Ising model in an external magnetic field $H$
(`arXiv:2607.16735v1`, `manuscript_v6.0.tex`).

## Main declarations

* `Papers.arxiv_2607_16735.eta2D`, `Papers.arxiv_2607_16735.detaDBeta`,
  `Papers.arxiv_2607_16735.detaDH`: effective coupling
  $\eta(\beta, J, H) = \frac{1}{2}\ln(\cosh(2\beta H) e^{2\beta J})$, its partial derivatives
  $\partial_\beta \eta$ and $\partial_H \eta$, parity/positivity, and continuity.
* `Papers.arxiv_2607_16735.kappa2D`, `Papers.arxiv_2607_16735.kappaPrime2D`: elliptic modulus
  $\kappa(\eta) = 2\sinh(2\eta)/\cosh^2(2\eta)$, signed complementary modulus
  $\kappa'(\eta) = 2\tanh^2(2\eta) - 1$, Pythagorean identity $\kappa^2 + (\kappa')^2 = 1$,
  continuity, and derivatives with respect to $\eta$.
* `Papers.arxiv_2607_16735.ellipticI`, `Papers.arxiv_2607_16735.hasDerivAt_ellipticI`,
  `Papers.arxiv_2607_16735.hasDerivAt_legendreK_paper`: reduced elliptic logarithmic integral
  $I(\kappa)$, its derivative $-K(\kappa)/(\pi\kappa)$ on $(0, 1)$, and $K'(\kappa)$.
* `Papers.arxiv_2607_16735.betaFreeEnergy2DApprox`,
  `Papers.arxiv_2607_16735.freeEnergy2DApprox`,
  `Papers.arxiv_2607_16735.betaFreeEnergy2DApprox_eq_neg_half_log_sub_ellipticI`,
  `Papers.arxiv_2607_16735.betaFreeEnergy2DApprox_neg_field`,
  `Papers.arxiv_2607_16735.freeEnergy2DApprox_neg_field`,
  `Papers.arxiv_2607_16735.betaFreeEnergy2DApprox_zero_field`: approximate 2D Ising free energy,
  its `ellipticI` representation for `0 < eta2D β J H`, field parity, and $H = 0$ reduction.

## Source correspondence

* `manuscript_v6.0.tex` (`arXiv:2607.16735v1`):
  - Section III.B (`lines 290–316`):
    `ellipticI`, `kappa2D`, `betaFreeEnergy2DApprox`, `freeEnergy2DApprox`,
    `betaFreeEnergy2DApprox_eq_neg_half_log_sub_ellipticI`, `betaFreeEnergy2DApprox_zero_field`.
  - Appendix B (`\label{app:reduction}`, `lines 522–537`):
    `ellipticI`, `hasDerivAt_ellipticI`.
  - Appendix C (`\label{app:identities}`, `lines 541–587`):
    `eta2D`, `detaDBeta`, `detaDH`, `kappa2D`, `kappaPrime2D`, `hasDerivAt_legendreK_paper`,
    `hasDerivAt_kappa2D`, `hasDerivAt_kappaPrime2D`, `deriv_kappa2D_div_kappa2D`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open Real Filter MeasureTheory intervalIntegral Set
open scoped Topology

private lemma hasDerivAt_comp (x : ℝ) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun t ↦ f (g t)) (f' * g') x :=
  hf.comp x hg

private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f') x :=
  ((hf.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by push_cast; ring)

/-! ### Effective coupling $\eta$ and its partial derivatives -/

/-- Effective two-dimensional small-angle coupling parameter
$\eta(\beta, J, H) = \frac{1}{2}\ln(\cosh(2\beta H) e^{2\beta J})$. -/
noncomputable def eta2D (β J H : ℝ) : ℝ :=
  (1 / 2) * Real.log (Real.cosh (2 * β * H) * Real.exp (2 * β * J))

/-- Definitional unfolding of `eta2D`. -/
theorem eta2D_def (β J H : ℝ) :
    eta2D β J H = (1 / 2) * Real.log (Real.cosh (2 * β * H) * Real.exp (2 * β * J)) := rfl

/-- Additive decomposition $\eta(\beta, J, H) = \beta J + \frac{1}{2}\ln(\cosh(2\beta H))$. -/
theorem eta2D_eq_add_half_log_cosh (β J H : ℝ) :
    eta2D β J H = β * J + (1 / 2) * Real.log (Real.cosh (2 * β * H)) := by
  rw [eta2D_def, Real.log_mul (Real.cosh_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]; ring

@[simp, grind =]
theorem eta2D_zero_field (β J : ℝ) : eta2D β J 0 = β * J := by
  simp [eta2D_eq_add_half_log_cosh]

@[simp, grind =]
theorem eta2D_zero_beta (J H : ℝ) : eta2D 0 J H = 0 := by
  simp [eta2D_eq_add_half_log_cosh]

@[simp, grind =]
theorem eta2D_neg_field (β J H : ℝ) : eta2D β J (-H) = eta2D β J H := by
  rw [eta2D_def, eta2D_def, mul_neg, Real.cosh_neg]

/-- For positive inverse temperature `0 < β` and ferromagnetic coupling `0 < J`, the effective
parameter `eta2D β J H` is strictly positive for all external fields `H`. -/
theorem eta2D_pos {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J) (H : ℝ) : 0 < eta2D β J H := by
  rw [eta2D_eq_add_half_log_cosh]
  linarith [mul_pos hβ hJ, Real.log_nonneg (Real.one_le_cosh (2 * β * H))]

/-- Continuity of `β ↦ eta2D β J H` for fixed `J, H`. -/
theorem continuous_eta2D_beta (J H : ℝ) : Continuous fun b ↦ eta2D b J H := by
  simp_rw [eta2D_eq_add_half_log_cosh]
  exact (continuous_id.mul continuous_const).add (continuous_const.mul
    ((Real.continuous_cosh.comp (by fun_prop)).log fun _ ↦ (Real.cosh_pos _).ne'))

/-- Continuity of `H ↦ eta2D β J H` for fixed `β, J`. -/
theorem continuous_eta2D_field (β J : ℝ) : Continuous fun h ↦ eta2D β J h := by
  simp_rw [eta2D_eq_add_half_log_cosh]
  exact continuous_const.add (continuous_const.mul
    ((Real.continuous_cosh.comp (by fun_prop)).log fun _ ↦ (Real.cosh_pos _).ne'))

/-- Partial derivative $\partial\eta/\partial\beta = J + H\tanh(2\beta H)$ at fixed field $H$. -/
noncomputable def detaDBeta (β J H : ℝ) : ℝ := J + H * Real.tanh (2 * β * H)

/-- Definitional unfolding of `detaDBeta`. -/
theorem detaDBeta_def (β J H : ℝ) : detaDBeta β J H = J + H * Real.tanh (2 * β * H) := rfl

@[simp, grind =]
theorem detaDBeta_zero_field (β J : ℝ) : detaDBeta β J 0 = J := by simp [detaDBeta_def]

@[simp, grind =]
theorem detaDBeta_neg_field (β J H : ℝ) : detaDBeta β J (-H) = detaDBeta β J H := by
  rw [detaDBeta_def, detaDBeta_def, mul_neg, Real.tanh_neg]; ring

/-- Continuity of `β ↦ detaDBeta β J H` for fixed `J, H`. -/
theorem continuous_detaDBeta_beta (J H : ℝ) : Continuous fun b ↦ detaDBeta b J H := by
  simp_rw [detaDBeta_def]; fun_prop

/-- Partial derivative $\partial\eta/\partial H = \beta\tanh(2\beta H)$ at fixed $\beta, J$. -/
noncomputable def detaDH (β H : ℝ) : ℝ := β * Real.tanh (2 * β * H)

/-- Definitional unfolding of `detaDH`. -/
theorem detaDH_def (β H : ℝ) : detaDH β H = β * Real.tanh (2 * β * H) := rfl

@[simp, grind =]
theorem detaDH_zero_field (β : ℝ) : detaDH β 0 = 0 := by simp [detaDH_def]

@[simp, grind =]
theorem detaDH_neg_field (β H : ℝ) : detaDH β (-H) = -detaDH β H := by
  rw [detaDH_def, detaDH_def, mul_neg, Real.tanh_neg]; ring

/-- Derivative of `eta2D` with respect to $\beta$:
$\partial_\beta \eta(\beta, J, H) = J + H \tanh(2\beta H)$. -/
theorem hasDerivAt_eta2D_beta (β J H : ℝ) :
    HasDerivAt (fun b ↦ eta2D b J H) (detaDBeta β J H) β := by
  have hlin : HasDerivAt (fun b ↦ 2 * b * H) (2 * H) β := by
    simpa [mul_assoc] using ((hasDerivAt_id β).const_mul 2).mul_const H
  have hlog := hasDerivAt_comp β hlin (Real.hasDerivAt_log_cosh _)
  rw [funext fun b ↦ eta2D_eq_add_half_log_cosh b J H]
  exact (((hasDerivAt_id β).mul_const J).add (hlog.const_mul (1 / 2 : ℝ))).congr_deriv
    (by rw [detaDBeta_def]; ring)

/-- Derivative of `eta2D` with respect to $H$:
$\partial_H \eta(\beta, J, H) = \beta \tanh(2\beta H)$. -/
theorem hasDerivAt_eta2D_field (β J H : ℝ) :
    HasDerivAt (fun h ↦ eta2D β J h) (detaDH β H) H := by
  have hlin : HasDerivAt (fun h ↦ 2 * β * h) (2 * β) H := by
    simpa using (hasDerivAt_id H).const_mul (2 * β)
  have hlog := hasDerivAt_comp H hlin (Real.hasDerivAt_log_cosh _)
  rw [funext fun h ↦ eta2D_eq_add_half_log_cosh β J h]
  exact ((hasDerivAt_const H (β * J)).add (hlog.const_mul (1 / 2 : ℝ))).congr_deriv
    (by rw [detaDH_def]; ring)

/-! ### Elliptic moduli $\kappa(\eta), \kappa'(\eta)$ and Appendix C identities -/

/-- Elliptic modulus $\kappa(\eta) = 2\sinh(2\eta) / \cosh^2(2\eta)$. -/
noncomputable def kappa2D (η : ℝ) : ℝ := 2 * Real.sinh (2 * η) / Real.cosh (2 * η) ^ 2

/-- Definitional unfolding of `kappa2D`. -/
theorem kappa2D_def (η : ℝ) : kappa2D η = 2 * Real.sinh (2 * η) / Real.cosh (2 * η) ^ 2 := rfl

@[simp, grind =]
theorem kappa2D_zero : kappa2D 0 = 0 := by simp [kappa2D_def]

@[simp, grind =]
theorem kappa2D_neg (η : ℝ) : kappa2D (-η) = -kappa2D η := by
  rw [kappa2D_def, kappa2D_def, mul_neg, Real.sinh_neg, Real.cosh_neg]; ring

/-- Strict positivity of the elliptic modulus `kappa2D η` for `0 < η`. -/
theorem kappa2D_pos_of_pos {η : ℝ} (hη : 0 < η) : 0 < kappa2D η := by
  rw [kappa2D_def]
  exact div_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr (by linarith)))
    (pow_pos (Real.cosh_pos _) 2)

/-- Continuity of the elliptic modulus `kappa2D`. -/
theorem continuous_kappa2D : Continuous kappa2D := by
  rw [funext kappa2D_def]
  exact (by fun_prop : Continuous fun η ↦ 2 * Real.sinh (2 * η)).div (by fun_prop)
    fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'

/-- Signed complementary elliptic modulus $\kappa'(\eta) = 2\tanh^2(2\eta) - 1$. -/
noncomputable def kappaPrime2D (η : ℝ) : ℝ := 2 * Real.tanh (2 * η) ^ 2 - 1

/-- Definitional unfolding of `kappaPrime2D`. -/
theorem kappaPrime2D_def (η : ℝ) : kappaPrime2D η = 2 * Real.tanh (2 * η) ^ 2 - 1 := rfl

@[simp, grind =]
theorem kappaPrime2D_zero : kappaPrime2D 0 = -1 := by simp [kappaPrime2D_def]

@[simp, grind =]
theorem kappaPrime2D_neg (η : ℝ) : kappaPrime2D (-η) = kappaPrime2D η := by
  rw [kappaPrime2D_def, kappaPrime2D_def, mul_neg, Real.tanh_neg, neg_sq]

/-- Continuity of the signed complementary elliptic modulus `kappaPrime2D`. -/
theorem continuous_kappaPrime2D : Continuous kappaPrime2D := by
  rw [funext kappaPrime2D_def]; fun_prop

/-- Pythagorean relation $\kappa(\eta)^2 + \kappa'(\eta)^2 = 1$ for all $\eta \in \mathbb{R}$. -/
theorem kappa2D_sq_add_kappaPrime2D_sq (η : ℝ) :
    kappa2D η ^ 2 + kappaPrime2D η ^ 2 = 1 := by
  have hpyth := Real.cosh_sq_sub_sinh_sq (2 * η)
  rw [kappa2D_def, kappaPrime2D_def, Real.tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [hpyth, sq_nonneg (Real.cosh (2 * η)), sq_nonneg (Real.sinh (2 * η))]

/-- For every real $\eta$, the squared modulus satisfies $\kappa(\eta)^2 \le 1$. -/
theorem kappa2D_sq_le_one (η : ℝ) : kappa2D η ^ 2 ≤ 1 := by
  nlinarith [kappa2D_sq_add_kappaPrime2D_sq η, sq_nonneg (kappaPrime2D η)]

/-- The modulus is nonsingular ($\kappa(\eta)^2 < 1$) if and only if $\kappa'(\eta) \ne 0$. -/
theorem kappa2D_sq_lt_one_iff (η : ℝ) : kappa2D η ^ 2 < 1 ↔ kappaPrime2D η ≠ 0 := by
  have h := kappa2D_sq_add_kappaPrime2D_sq η
  exact ⟨fun _ h0 ↦ by rw [h0] at h; linarith, fun hne ↦ by linarith [sq_pos_of_ne_zero hne]⟩

/-- Square completion $1 - \kappa(\eta) = (\sinh(2\eta) - 1)^2 / \cosh^2(2\eta)$. -/
theorem one_sub_kappa2D (η : ℝ) :
    1 - kappa2D η = (Real.sinh (2 * η) - 1) ^ 2 / Real.cosh (2 * η) ^ 2 := by
  have hpyth := Real.cosh_sq_sub_sinh_sq (2 * η)
  rw [kappa2D_def]; field_simp; linarith

/-- Global upper bound $\kappa(\eta) \le 1$ for all $\eta \in \mathbb{R}$. -/
theorem kappa2D_le_one (η : ℝ) : kappa2D η ≤ 1 := by
  linarith [one_sub_kappa2D η,
    div_nonneg (sq_nonneg (Real.sinh (2 * η) - 1)) (sq_nonneg (Real.cosh (2 * η)))]

/-- Derivative of `kappa2D` with respect to $\eta$:
$\frac{d\kappa}{d\eta} = -4\kappa'(\eta)\,\mathrm{sech}(2\eta)$. -/
theorem hasDerivAt_kappa2D (η : ℝ) :
    HasDerivAt kappa2D (-4 * kappaPrime2D η / Real.cosh (2 * η)) η := by
  have h2 : HasDerivAt (fun x ↦ 2 * x) 2 η := by simpa using (hasDerivAt_id η).const_mul (2 : ℝ)
  have hs := ((hasDerivAt_comp η h2 (Real.hasDerivAt_sinh _)).const_mul 2).congr_deriv
    (show 2 * (Real.cosh (2 * η) * 2) = 4 * Real.cosh (2 * η) by ring)
  have hcsq := hasDerivAt_sq (hasDerivAt_comp η h2 (Real.hasDerivAt_cosh _))
  rw [funext kappa2D_def]
  refine (hs.div hcsq (pow_ne_zero 2 (Real.cosh_pos _).ne')).congr_deriv ?_
  rw [kappaPrime2D_def, Real.tanh_eq_sinh_div_cosh]; field_simp; ring

/-- Derivative of `kappaPrime2D` with respect to $\eta$:
$\frac{d\kappa'}{d\eta} = 4\kappa(\eta)\,\mathrm{sech}(2\eta)$. -/
theorem hasDerivAt_kappaPrime2D (η : ℝ) :
    HasDerivAt kappaPrime2D (4 * kappa2D η / Real.cosh (2 * η)) η := by
  have h2 : HasDerivAt (fun x ↦ 2 * x) 2 η := by simpa using (hasDerivAt_id η).const_mul (2 : ℝ)
  have ht := hasDerivAt_comp η h2 (Real.hasDerivAt_tanh _)
  rw [funext kappaPrime2D_def]
  refine (((hasDerivAt_sq ht).const_mul 2).sub_const 1).congr_deriv ?_
  rw [kappa2D_def, Real.tanh_eq_sinh_div_cosh]; field_simp; ring

/-- Logarithmic derivative identity $\frac{1}{\kappa}\frac{d\kappa}{d\eta} =
-2\kappa'(\eta)\coth(2\eta)$ for $\eta \ne 0$. -/
theorem deriv_kappa2D_div_kappa2D {η : ℝ} (hη : η ≠ 0) :
    deriv kappa2D η / kappa2D η = -2 * kappaPrime2D η * Real.coth (2 * η) := by
  have hs : Real.sinh (2 * η) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero two_ne_zero hη)
  rw [(hasDerivAt_kappa2D η).deriv, kappa2D_def, Real.coth_def]; field_simp [hs]; ring

/-! ### Complete elliptic integral reduction `ellipticI` and Appendix B/C derivatives -/

/-- Reduced elliptic logarithmic integral
$I(\kappa) = \frac{1}{2}\ln\left(\frac{2}{\kappa}\right) +
\frac{1}{\pi}\int_0^{\pi/2} \ln\left(1 + \sqrt{1 - \kappa^2\sin^2\theta}\right)\mathrm{d}\theta$. -/
noncomputable def ellipticI (κ : ℝ) : ℝ :=
  (1 / 2) * Real.log (2 / κ) +
    (1 / π) * ∫ θ in (0 : ℝ)..(π / 2), Real.log (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2))

/-- Definitional unfolding of `ellipticI`. -/
theorem ellipticI_def (κ : ℝ) :
    ellipticI κ = (1 / 2) * Real.log (2 / κ) +
      (1 / π) * ∫ θ in (0 : ℝ)..(π / 2), Real.log (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2)) := rfl

private theorem hasDerivAt_integral_log_one_add_sqrt {κ : ℝ} (hκ : κ ^ 2 < 1) :
    HasDerivAt
      (fun k ↦ ∫ θ in (0 : ℝ)..(π / 2), Real.log (1 + √(1 - k ^ 2 * Real.sin θ ^ 2)))
      (∫ θ in (0 : ℝ)..(π / 2),
        -(κ * Real.sin θ ^ 2 /
          (√(1 - κ ^ 2 * Real.sin θ ^ 2) * (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2))))) κ := by
  let U : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ^ 2 < 1}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  let G : ℝ × ℝ → ℝ := fun z ↦ Real.log (1 + (1 - z.1 ^ 2 * Real.sin z.2 ^ 2) ^ (1 / 2 : ℝ))
  have hG : ContDiffOn ℝ 1 G U :=
    (contDiffOn_const.add
      (TauCeti.contDiffOn_one_sub_sq_mul_sin_sq_rpow (1 / 2 : ℝ))).log fun z hz ↦ by
      linarith [Real.rpow_nonneg (TauCeti.one_sub_mul_sin_sq_pos hz z.2).le (1 / 2 : ℝ)]
  have hsub : {κ} ×ˢ Set.uIcc (0 : ℝ) (π / 2) ⊆ U := fun z hz ↦ by
    simpa [U, Set.mem_singleton_iff.mp hz.1] using hκ
  obtain ⟨-, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub
  have heq : (fun k ↦ ∫ θ in (0 : ℝ)..(π / 2), Real.log (1 + √(1 - k ^ 2 * Real.sin θ ^ 2))) =
      fun k ↦ ∫ θ in (0 : ℝ)..(π / 2), G (k, θ) := by
    funext k; exact intervalIntegral.integral_congr fun θ _ ↦ by simp [G, Real.sqrt_eq_rpow]
  rw [heq]
  refine hd.congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  have hz : (κ, θ) ∈ U := hκ
  have hGz := ((hG.differentiableOn one_ne_zero _ hz).differentiableAt
    (hU.mem_nhds hz)).hasFDerivAt
  have hslice := hGz.comp_hasDerivAt κ ((hasDerivAt_id κ).prodMk (hasDerivAt_const κ θ))
  have hΔpos : 0 < 1 - κ ^ 2 * Real.sin θ ^ 2 := TauCeti.one_sub_mul_sin_sq_pos hκ θ
  have hrpow := TauCeti.hasDerivAt_one_sub_sq_mul_sin_sq_rpow hκ (1 / 2 : ℝ) θ
  have h1pos : 0 < 1 + (1 - κ ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hΔpos.le _)
  rw [hslice.unique ((hrpow.const_add 1).log h1pos.ne'), show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.inv_sqrt_eq_rpow]
  have hsne : √(1 - κ ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hΔpos).ne'
  field_simp [hsne, (by linarith [Real.sqrt_pos.2 hΔpos] :
    1 + √(1 - κ ^ 2 * Real.sin θ ^ 2) ≠ 0)]

/-- Derivative of `ellipticI` on $(0, 1)$:
$\frac{dI}{d\kappa} = -\frac{K(\kappa)}{\pi \kappa}$. -/
theorem hasDerivAt_ellipticI {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    HasDerivAt ellipticI (-TauCeti.Real.legendreK κ / (π * κ)) κ := by
  have hκsq : κ ^ 2 < 1 := by nlinarith
  have hκne : κ ≠ 0 := hκ0.ne'
  have h1 : HasDerivAt (fun k ↦ (1 / 2 : ℝ) * Real.log (2 / k)) (-1 / (2 * κ)) κ := by
    have hdiv : HasDerivAt (fun k ↦ 2 / k) (-2 / κ ^ 2) κ := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv hκne).const_mul (2 : ℝ))
    exact (hdiv.log (div_pos two_pos hκ0).ne' |>.const_mul (1 / 2 : ℝ)).congr_deriv
      (by field_simp [hκne])
  have hint := hasDerivAt_integral_log_one_add_sqrt hκsq
  have heval : (∫ θ in (0 : ℝ)..(π / 2),
      -(κ * Real.sin θ ^ 2 /
        (√(1 - κ ^ 2 * Real.sin θ ^ 2) * (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2))))) =
      (π / 2 - TauCeti.Real.legendreK κ) / κ := by
    have hcongr : (∫ θ in (0 : ℝ)..(π / 2),
        -(κ * Real.sin θ ^ 2 /
          (√(1 - κ ^ 2 * Real.sin θ ^ 2) * (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2))))) =
        ∫ θ in (0 : ℝ)..(π / 2),
          (1 - (1 - κ ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) / κ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hΔ : 0 < 1 - κ ^ 2 * Real.sin θ ^ 2 := TauCeti.one_sub_mul_sin_sq_pos hκsq θ
      have hs : 0 < √(1 - κ ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.2 hΔ
      rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt]
      field_simp [hκne, hs.ne', (by linarith : 1 + √(1 - κ ^ 2 * Real.sin θ ^ 2) ≠ 0)]
      nlinarith [Real.sq_sqrt hΔ.le]
    rw [hcongr, intervalIntegral.integral_div,
      intervalIntegral.integral_sub intervalIntegrable_const
        (TauCeti.Real.intervalIntegrable_legendreF_integrand hκsq 0 (π / 2)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      ← TauCeti.Real.legendreF_def, ← TauCeti.Real.legendreK_def]
  rw [funext ellipticI_def]
  refine (h1.add (hint.const_mul (1 / π))).congr_deriv ?_
  rw [heval]; field_simp [hκne, Real.pi_ne_zero]; ring

/-- Modulus derivative of the complete elliptic integral of the first kind in the factored form
$\frac{dK}{d\kappa} = \frac{1}{\kappa}\left(\frac{E(\kappa)}{1 - \kappa^2} - K(\kappa)\right)$
for $\kappa \ne 0$ and $\kappa^2 < 1$. -/
theorem hasDerivAt_legendreK_paper {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : κ ^ 2 < 1) :
    HasDerivAt TauCeti.Real.legendreK
      ((TauCeti.Real.legendreEc κ / (1 - κ ^ 2) - TauCeti.Real.legendreK κ) / κ) κ :=
  (TauCeti.Real.hasDerivAt_legendreK hκ1).congr_deriv (by field_simp [hκ0, (sub_pos.mpr hκ1).ne'])

/-! ### 2D approximate free energy $\beta F_a$ and $F_a$ -/

/-- Small-angle approximate dimensionless free energy $\beta F_a(\beta, J, H)$ of the 2D Ising
model in an external magnetic field $H$. -/
noncomputable def betaFreeEnergy2DApprox (β J H : ℝ) : ℝ :=
  -Real.log (2 * Real.cosh (2 * eta2D β J H) * Real.cosh (2 * β * H)) -
    (1 / π) * ∫ θ in (0 : ℝ)..(π / 2),
      Real.log ((1 / 2) * (1 + √(1 - kappa2D (eta2D β J H) ^ 2 * Real.sin θ ^ 2)))

/-- Definitional unfolding of `betaFreeEnergy2DApprox`. -/
theorem betaFreeEnergy2DApprox_def (β J H : ℝ) :
    betaFreeEnergy2DApprox β J H =
      -Real.log (2 * Real.cosh (2 * eta2D β J H) * Real.cosh (2 * β * H)) -
        (1 / π) * ∫ θ in (0 : ℝ)..(π / 2),
          Real.log ((1 / 2) * (1 + √(1 - kappa2D (eta2D β J H) ^ 2 * Real.sin θ ^ 2))) := rfl

/-- Small-angle approximate free energy per spin $F_a(\beta, J, H) = (\beta F_a) / \beta$. -/
noncomputable def freeEnergy2DApprox (β J H : ℝ) : ℝ := betaFreeEnergy2DApprox β J H / β

/-- Definitional unfolding of `freeEnergy2DApprox`. -/
theorem freeEnergy2DApprox_def (β J H : ℝ) :
    freeEnergy2DApprox β J H = betaFreeEnergy2DApprox β J H / β := rfl

private theorem continuous_log_one_add_sqrt (k : ℝ) :
    Continuous fun θ : ℝ ↦ Real.log (1 + √(1 - k ^ 2 * Real.sin θ ^ 2)) :=
  (by fun_prop : Continuous fun θ : ℝ ↦ 1 + √(1 - k ^ 2 * Real.sin θ ^ 2)).log fun θ ↦ by
    linarith [Real.sqrt_nonneg (1 - k ^ 2 * Real.sin θ ^ 2)]

/-- Exact identity relating the `ellipticI` representation and the explicit `cosh` representation
of `betaFreeEnergy2DApprox` whenever `0 < eta2D β J H`. -/
theorem betaFreeEnergy2DApprox_eq_neg_half_log_sub_ellipticI {β J H : ℝ}
    (hη : 0 < eta2D β J H) :
    betaFreeEnergy2DApprox β J H =
      -(1 / 2) * Real.log (2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) -
        ellipticI (kappa2D (eta2D β J H)) := by
  set η := eta2D β J H
  set κ := kappa2D η
  have hsh : 0 < Real.sinh (2 * η) := Real.sinh_pos_iff.mpr (by linarith)
  have hκ : 0 < κ := kappa2D_pos_of_pos hη
  have hint : (∫ θ in (0 : ℝ)..(π / 2),
      Real.log ((1 / 2) * (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2)))) =
      -(π / 2) * Real.log 2 +
        ∫ θ in (0 : ℝ)..(π / 2), Real.log (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2)) := by
    have hsplit : (fun θ : ℝ ↦ Real.log ((1 / 2) * (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2)))) =
        fun θ : ℝ ↦ -Real.log 2 + Real.log (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2)) := by
      funext θ
      have hpos : 0 < 1 + √(1 - κ ^ 2 * Real.sin θ ^ 2) := by
        linarith [Real.sqrt_nonneg (1 - κ ^ 2 * Real.sin θ ^ 2)]
      rw [Real.log_mul (by norm_num) hpos.ne', one_div, Real.log_inv]
    rw [hsplit, intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_log_one_add_sqrt κ).intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hlog_id : -(1 / 2 : ℝ) * Real.log (2 * Real.sinh (2 * η) * Real.cosh (2 * β * H) ^ 2) -
      (1 / 2 : ℝ) * Real.log (2 / κ) =
      -Real.log (2 * Real.cosh (2 * η) * Real.cosh (2 * β * H)) + (1 / 2) * Real.log 2 := by
    have hprod : (2 * Real.sinh (2 * η) * Real.cosh (2 * β * H) ^ 2) * (2 / κ) =
        (2 * Real.cosh (2 * η) * Real.cosh (2 * β * H)) ^ 2 / 2 := by
      rw [show κ = 2 * Real.sinh (2 * η) / Real.cosh (2 * η) ^ 2 from rfl]; field_simp [hsh.ne']
    have h1 : 0 < 2 * Real.sinh (2 * η) * Real.cosh (2 * β * H) ^ 2 := by positivity
    have h2 : 0 < 2 / κ := div_pos two_pos hκ
    have h3 : 0 < 2 * Real.cosh (2 * η) * Real.cosh (2 * β * H) := by positivity
    rw [show -(1 / 2 : ℝ) * Real.log (2 * Real.sinh (2 * η) * Real.cosh (2 * β * H) ^ 2) -
        (1 / 2 : ℝ) * Real.log (2 / κ) =
        -(1 / 2 : ℝ) * Real.log ((2 * Real.sinh (2 * η) * Real.cosh (2 * β * H) ^ 2) * (2 / κ)) by
      rw [Real.log_mul h1.ne' h2.ne']; ring,
      hprod, Real.log_div (pow_pos h3 2).ne' two_ne_zero, Real.log_pow, Nat.cast_ofNat]; ring
  have hlin : (1 / π) * (-(π / 2) * Real.log 2 +
      ∫ θ in (0 : ℝ)..(π / 2), Real.log (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2))) =
      -(1 / 2) * Real.log 2 +
        (1 / π) * ∫ θ in (0 : ℝ)..(π / 2), Real.log (1 + √(1 - κ ^ 2 * Real.sin θ ^ 2)) := by
    field_simp [Real.pi_ne_zero]
  rw [betaFreeEnergy2DApprox_def, ellipticI_def, hint]; linarith [hlog_id, hlin]

@[simp, grind =]
theorem betaFreeEnergy2DApprox_neg_field (β J H : ℝ) :
    betaFreeEnergy2DApprox β J (-H) = betaFreeEnergy2DApprox β J H := by
  simp [betaFreeEnergy2DApprox_def, mul_neg]

@[simp, grind =]
theorem freeEnergy2DApprox_neg_field (β J H : ℝ) :
    freeEnergy2DApprox β J (-H) = freeEnergy2DApprox β J H := by simp [freeEnergy2DApprox_def]

/-- At $H = 0$, `betaFreeEnergy2DApprox` reduces to Onsager's zero-field dimensionless free
energy. -/
theorem betaFreeEnergy2DApprox_zero_field (β J : ℝ) :
    betaFreeEnergy2DApprox β J 0 =
      -Real.log (2 * Real.cosh (2 * (β * J))) -
        (1 / π) * ∫ θ in (0 : ℝ)..(π / 2),
          Real.log ((1 / 2) * (1 + √(1 - kappa2D (β * J) ^ 2 * Real.sin θ ^ 2))) := by
  simp [betaFreeEnergy2DApprox_def]

end Papers.arxiv_2607_16735
