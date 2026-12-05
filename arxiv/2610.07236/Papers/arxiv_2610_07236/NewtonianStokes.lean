module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural
   Network Potentials", arXiv:2610.07236 (v1), https://arxiv.org/abs/2610.07236v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07236.StokesVariational
public import Papers.arxiv_2610_07236.WellPosedness
public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Compressible Newtonian Stokes Potential and Non-Degenerate Witnesses

Formalization of Section 4.1 (`subsec:ns`, `L522-577`, `eq:newtonian_quadratic_potential`) of
arXiv:2610.07236v1 under standard Lean axioms:
- Quadratic dissipation potential $j(\alpha, \beta) = \frac{1}{2}\zeta_0 \alpha^2 + 2\eta_0\beta^2$:
  partial derivatives, $C^\infty$ smoothness, convexity/strict convexity, monotonicity in $\beta$,
  and viscous stress identity.
- Integral dissipation potential identity on $H^1(\Omega; \mathbb{R}^2)$ and Korn--Poincaré
  coercivity, strict convexity, and unique solvability of the Stokes variational problem on
  $H^1_0(\Omega; \mathbb{R}^2)$ (`existsUnique_minimizer_stokesNewtonianH10`).
- Unconditional non-degenerate joint-hypothesis witnesses instantiating Theorem 2.1, Theorem 2.2,
  Fréchet differentiability of $\mathcal{J}$ and $\mathcal{F}$, and Appendix A Theorem A.1 on the
  unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$ with the paper's benchmark parameters
  $\zeta_0 = 10$, $\eta_0 = 0.1$ (`L530`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07236

open Elasticity Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

/-! ### 1. Compressible Navier--Stokes Quadratic Potential (`subsec:ns`) -/

/-- Compressible Navier--Stokes quadratic dissipation potential
$j(\alpha, \beta) := \frac{1}{2}\zeta_0 \alpha^2 + 2\eta_0 \beta^2$
(`eq:newtonian_quadratic_potential`). -/
def newtonianPotential (ζ₀ η₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ζ₀ * p.1 ^ 2 + 2 * η₀ * p.2 ^ 2

theorem newtonianPotential_def (ζ₀ η₀ : ℝ) :
    newtonianPotential ζ₀ η₀ =
      fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ζ₀ * p.1 ^ 2 + 2 * η₀ * p.2 ^ 2 := by rfl

@[simp, grind =]
theorem newtonianPotential_apply (ζ₀ η₀ : ℝ) (p : ℝ × ℝ) :
    newtonianPotential ζ₀ η₀ p = (1 / 2 : ℝ) * ζ₀ * p.1 ^ 2 + 2 * η₀ * p.2 ^ 2 := by rfl

theorem newtonianPotential_zero (ζ₀ η₀ : ℝ) : newtonianPotential ζ₀ η₀ (0, 0) = 0 := by simp

theorem partialAlpha_newtonianPotential (ζ₀ η₀ : ℝ) (p : ℝ × ℝ) :
    partialAlpha (newtonianPotential ζ₀ η₀) p = ζ₀ * p.1 := by
  rw [partialAlpha_def]
  exact ((((hasDerivAt_pow 2 p.1).const_mul ((1 / 2 : ℝ) * ζ₀)).add_const
    (2 * η₀ * p.2 ^ 2)).congr_deriv (by simp; ring)).deriv

theorem partialBeta_newtonianPotential (ζ₀ η₀ : ℝ) (p : ℝ × ℝ) :
    partialBeta (newtonianPotential ζ₀ η₀) p = 4 * η₀ * p.2 := by
  rw [partialBeta_def]
  exact (((hasDerivAt_const p.2 ((1 / 2 : ℝ) * ζ₀ * p.1 ^ 2)).add
    ((hasDerivAt_pow 2 p.2).const_mul (2 * η₀))).congr_deriv (by simp; ring)).deriv

theorem contDiff_newtonianPotential (ζ₀ η₀ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (newtonianPotential ζ₀ η₀) := by
  rw [newtonianPotential_def]
  exact (contDiff_const.mul (contDiff_fst.pow 2)).add (contDiff_const.mul (contDiff_snd.pow 2))

private lemma newtonianPotential_affine_diff (ζ₀ η₀ : ℝ) (p₁ p₂ : ℝ × ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    a * newtonianPotential ζ₀ η₀ p₁ + b * newtonianPotential ζ₀ η₀ p₂ -
        newtonianPotential ζ₀ η₀ (a • p₁ + b • p₂) =
      a * b * newtonianPotential ζ₀ η₀ (p₁ - p₂) := by
  have hb' : b = 1 - a := eq_sub_of_add_eq' hab
  simp only [newtonianPotential_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  subst hb'; ring

theorem convexOn_newtonianPotential {ζ₀ η₀ : ℝ} (hζ : 0 ≤ ζ₀) (hη : 0 ≤ η₀) :
    ConvexOn ℝ Set.univ (newtonianPotential ζ₀ η₀) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  have hdiff := newtonianPotential_affine_diff ζ₀ η₀ p₁ p₂ hab
  have hnn : 0 ≤ a * b * newtonianPotential ζ₀ η₀ (p₁ - p₂) :=
    mul_nonneg (mul_nonneg ha hb) (by rw [newtonianPotential_apply]; positivity)
  simp only [smul_eq_mul]; linarith

theorem strictConvexOn_newtonianPotential {ζ₀ η₀ : ℝ} (hζ : 0 < ζ₀) (hη : 0 < η₀) :
    StrictConvexOn ℝ Set.univ (newtonianPotential ζ₀ η₀) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ hne a b ha hb hab ↦ ?_⟩
  have hdiff := newtonianPotential_affine_diff ζ₀ η₀ p₁ p₂ hab
  have hpos : 0 < newtonianPotential ζ₀ η₀ (p₁ - p₂) := by
    rw [newtonianPotential_apply, Prod.fst_sub, Prod.snd_sub]
    rcases ne_or_eq p₁.1 p₂.1 with h1 | h1
    · have hp : 0 < (1 / 2 : ℝ) * ζ₀ * (p₁.1 - p₂.1) ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr h1))
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * η₀) (sq_nonneg (p₁.2 - p₂.2))]
    · have hp : 0 < 2 * η₀ * (p₁.2 - p₂.2) ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr fun h2 ↦ hne (Prod.ext h1 h2)))
      linarith [mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ζ₀) (sq_nonneg (p₁.1 - p₂.1))]
  have hmul : 0 < a * b * newtonianPotential ζ₀ η₀ (p₁ - p₂) := mul_pos (mul_pos ha hb) hpos
  simp only [smul_eq_mul]; linarith

theorem monotoneOn_beta_newtonianPotential {ζ₀ η₀ : ℝ} (hη : 0 ≤ η₀) (α : ℝ) :
    MonotoneOn (fun β ↦ newtonianPotential ζ₀ η₀ (α, β)) (Set.Ici 0) :=
  fun β₁ hβ₁ β₂ hβ₂ _ ↦ by
    simp only [newtonianPotential_apply]
    have hsq : β₁ ^ 2 ≤ β₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hβ₁, Set.mem_Ici.mp hβ₂]
    linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * η₀)]

theorem potentialStress_newtonianPotential (ζ₀ η₀ : ℝ) (A : M2) :
    potentialStress (newtonianPotential ζ₀ η₀) A =
      (2 * η₀) • deviatoric A + (ζ₀ * alphaInv A) • (1 : M2) := by
  rw [potentialStress_def, partialAlpha_newtonianPotential, partialBeta_newtonianPotential]
  by_cases hβ : betaInv A = 0
  · rw [betaInv_eq_zero_iff.mp hβ, smul_zero, smul_zero, add_zero, zero_add]
  · rw [show 4 * η₀ * betaInv A / (2 * betaInv A) = 2 * η₀ by field_simp [hβ]; ring, add_comm]

theorem potentialStress_newtonianPotential_eq_viscosityStress (ζ₀ η₀ : ℝ) (A : M2) :
    potentialStress (newtonianPotential ζ₀ η₀) A =
      viscosityStress (fun _ ↦ ζ₀) (fun _ ↦ η₀) A := by
  rw [potentialStress_newtonianPotential, viscosityStress_def]

private lemma half_alphaInv_sq_add_two_betaInv_sq (A : M2) :
    (1 / 2 : ℝ) * alphaInv A ^ 2 + 2 * betaInv A ^ 2 = ‖A‖ ^ 2 := by
  rw [alphaInv_def, trace_fin_two, betaInv_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul,
    frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, deviatoric_apply, trace_fin_two, Fintype.card_fin,
    Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  norm_num; ring

private lemma integrable_alphaField_sq {Ω : Opens R2} (u : TauCeti.PDE.SobolevH1Vec Ω) :
    Integrable (fun x ↦ alphaField u x ^ 2) (volume.restrict (Ω : Set R2)) := by
  have hdiv : Integrable (fun x ↦ ‖TauCeti.PDE.sobolevDivL u x‖ ^ 2)
      (volume.restrict (Ω : Set R2)) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp (TauCeti.PDE.sobolevDivL u)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  exact hdiv.congr ((alphaField_ae_eq_sobolevDivL u).mono fun _ hx ↦ by
    dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])

private lemma integral_alphaField_sq_eq {Ω : Opens R2} (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∫ x in (Ω : Set R2), alphaField u x ^ 2 = ‖TauCeti.PDE.sobolevDivL u‖ ^ 2 := by
  have hae : (fun x ↦ alphaField u x ^ 2) =ᵐ[volume.restrict (Ω : Set R2)]
      fun x ↦ ‖TauCeti.PDE.sobolevDivL u x‖ ^ 2 :=
    (alphaField_ae_eq_sobolevDivL u).mono fun _ hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, Lp.integral_norm_sq_eq_norm_sq]

theorem dissipationPotential_newtonian_eq (Ω : Opens R2) (ζ₀ η₀ : ℝ)
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    dissipationPotential Ω (newtonianPotential ζ₀ η₀) u =
      η₀ * ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 +
        (1 / 2 : ℝ) * (ζ₀ - η₀) * ‖TauCeti.PDE.sobolevDivL u‖ ^ 2 := by
  rw [dissipationPotential_def]
  have hpt : (fun x ↦ newtonianPotential ζ₀ η₀ (alphaField u x, betaField u x)) =
      fun x ↦ η₀ * ‖strainMatAt u x‖ ^ 2 + (1 / 2 : ℝ) * (ζ₀ - η₀) * alphaField u x ^ 2 :=
    funext fun x ↦ by
      rw [alphaField_def, betaField_def, newtonianPotential_apply,
        ← half_alphaInv_sq_add_two_betaInv_sq (strainMatAt u x)]; ring
  have hadd := integral_add ((integrable_norm_strainMatAt_sq u).const_mul η₀)
    ((integrable_alphaField_sq u).const_mul ((1 / 2 : ℝ) * (ζ₀ - η₀)))
  rw [hpt, show ∫ x in (Ω : Set R2),
      (η₀ * ‖strainMatAt u x‖ ^ 2 + (1 / 2 : ℝ) * (ζ₀ - η₀) * alphaField u x ^ 2) =
      (∫ x in (Ω : Set R2), η₀ * ‖strainMatAt u x‖ ^ 2) +
        ∫ x in (Ω : Set R2), (1 / 2 : ℝ) * (ζ₀ - η₀) * alphaField u x ^ 2 from hadd]
  simp only [integral_const_mul, integral_norm_strainMatAt_sq, integral_alphaField_sq_eq]

theorem min_mul_strain_sq_le_dissipationPotential_newtonian (Ω : Opens R2) (ζ₀ η₀ : ℝ)
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    min ζ₀ η₀ * ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 ≤
      dissipationPotential Ω (newtonianPotential ζ₀ η₀) u := by
  rw [dissipationPotential_newtonian_eq]
  have hle : ‖TauCeti.PDE.sobolevDivL u‖ ^ 2 ≤ 2 * ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 := by
    rw [← integral_alphaField_sq_eq, ← integral_norm_strainMatAt_sq, ← integral_const_mul]
    refine integral_mono (integrable_alphaField_sq u)
      ((integrable_norm_strainMatAt_sq u).const_mul 2) fun x ↦ ?_
    rw [alphaField_def, alphaInv_def, trace_fin_two, ← real_inner_self_eq_norm_sq,
      frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two]
    nlinarith [sq_nonneg (strainMatAt u x 0 0 - strainMatAt u x 1 1),
      sq_nonneg (strainMatAt u x 0 1), sq_nonneg (strainMatAt u x 1 0)]
  rcases le_or_gt ζ₀ η₀ with h | h
  · rw [min_eq_left h]; nlinarith [sq_nonneg ‖TauCeti.PDE.sobolevSymmStrainL u‖]
  · rw [min_eq_right h.le]; nlinarith [sq_nonneg ‖TauCeti.PDE.sobolevDivL u‖]

private lemma stokesEnergy_newtonian_eq {Ω : Opens R2} (ζ₀ η₀ : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (Φ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ)
    (w : TauCeti.PDE.SobolevH1Vec Ω) :
    stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ w =
      η₀ * ‖TauCeti.PDE.sobolevSymmStrainL w‖ ^ 2 +
        (1 / 2 : ℝ) * (ζ₀ - η₀) * ‖TauCeti.PDE.sobolevDivL w‖ ^ 2 -
        pressureDivCLM p w - Φ w := by
  rw [stokesEnergy_def, dissipationPotential_newtonian_eq, pressureDivCLM_apply]

theorem continuous_stokesNewtonianH10 {Ω : Opens R2} (ζ₀ η₀ : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (Φ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ) :
    Continuous (fun u : TauCeti.PDE.SobolevH10Vec Ω ↦
      stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ (TauCeti.PDE.sobolevH10VecInclL u)) := by
  have hc : Continuous (fun w : TauCeti.PDE.SobolevH1Vec Ω ↦
      stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ w) := by
    rw [funext (stokesEnergy_newtonian_eq ζ₀ η₀ p Φ)]
    exact (((continuous_const.mul (TauCeti.PDE.sobolevSymmStrainL.continuous.norm.pow 2)).add
      (continuous_const.mul (TauCeti.PDE.sobolevDivL.continuous.norm.pow 2))).sub
      (pressureDivCLM p).continuous).sub Φ.continuous
  exact hc.comp TauCeti.PDE.sobolevH10VecInclL.continuous

private lemma lp2_affine_diff_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) {a b : ℝ} (hab : a + b = 1) :
    a * ‖f‖ ^ 2 + b * ‖g‖ ^ 2 - ‖a • f + b • g‖ ^ 2 = a * b * ‖f - g‖ ^ 2 := by
  have h1 : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have h2 : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp g).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have h12 : Integrable (fun x ↦ a * ‖f x‖ ^ 2 + b * ‖g x‖ ^ 2) μ :=
    (h1.const_mul a).add (h2.const_mul b)
  have h3 : Integrable (fun x ↦ ‖(a • f + b • g : Lp ℝ 2 μ) x‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp (a • f + b • g)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  rw [← Lp.integral_norm_sq_eq_norm_sq f, ← Lp.integral_norm_sq_eq_norm_sq g,
    ← Lp.integral_norm_sq_eq_norm_sq (a • f + b • g), ← Lp.integral_norm_sq_eq_norm_sq (f - g),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul a) (h2.const_mul b), ← integral_sub h12 h3]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g,
    Lp.coeFn_sub f g] with x hadd hsm1 hsm2 hsub
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs,
    sq_abs] at hadd hsm1 hsm2 hsub ⊢
  rw [hadd, hsm1, hsm2, hsub]
  have hb' : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb'; ring

private lemma strainSpace_affine_diff_eq {Ω : Opens R2}
    (x y : PiLp 2 fun _ : Fin 2 ↦ PiLp 2 fun _ : Fin 2 ↦ Lp ℝ 2 (volume.restrict (Ω : Set R2)))
    {a b : ℝ} (hab : a + b = 1) :
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.add_apply, PiLp.sub_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact lp2_affine_diff_eq (x i j) (y i j) hab

private lemma quadEnergy_min_bound {ζ₀ η₀ s d : ℝ} (hd : 0 ≤ d) (hle : d ≤ 2 * s) :
    min ζ₀ η₀ * s ≤ η₀ * s + (1 / 2 : ℝ) * (ζ₀ - η₀) * d := by
  rcases le_or_gt ζ₀ η₀ with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h.le]; nlinarith

private lemma convexOn_of_affine_diff {U : Type*} [AddCommGroup U] [Module ℝ U]
    {E Q : U → ℝ}
    (hdiff : ∀ u v : U, ∀ a b : ℝ, a + b = 1 →
      a * E u + b * E v - E (a • u + b • v) = a * b * Q (u - v))
    (hQ : ∀ u : U, 0 ≤ Q u) : ConvexOn ℝ Set.univ E := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h := hdiff u v a b hab
  have hnn : 0 ≤ a * b * Q (u - v) := mul_nonneg (mul_nonneg ha hb) (hQ (u - v))
  linarith

private lemma strictConvexOn_of_affine_diff {U : Type*} [AddCommGroup U] [Module ℝ U]
    {E Q : U → ℝ}
    (hdiff : ∀ u v : U, ∀ a b : ℝ, a + b = 1 →
      a * E u + b * E v - E (a • u + b • v) = a * b * Q (u - v))
    (hQ : ∀ u : U, u ≠ 0 → 0 < Q u) : StrictConvexOn ℝ Set.univ E := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h := hdiff u v a b hab
  have hpos : 0 < a * b * Q (u - v) := mul_pos (mul_pos ha hb) (hQ (u - v) (sub_ne_zero.mpr huv))
  linarith

private lemma clm_map_affine {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (a b : ℝ) (u v : E) :
    L (a • u + b • v) = a • L u + b • L v := by
  rw [map_add, map_smul, map_smul]

private lemma clm_real_map_affine {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (a b : ℝ) (u v : E) :
    L (a • u + b • v) = a * L u + b * L v := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma stokesNewtonian_affine_diff {Ω : Opens R2} (ζ₀ η₀ : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (Φ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ)
    (wu wv : TauCeti.PDE.SobolevH1Vec Ω) (a b : ℝ) (hab : a + b = 1) :
    a * stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ wu +
      b * stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ wv -
      stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ (a • wu + b • wv) =
    a * b * dissipationPotential Ω (newtonianPotential ζ₀ η₀) (wu - wv) := by
  have h1 := stokesEnergy_newtonian_eq ζ₀ η₀ p Φ wu
  have h2 := stokesEnergy_newtonian_eq ζ₀ η₀ p Φ wv
  have h3 := stokesEnergy_newtonian_eq ζ₀ η₀ p Φ (a • wu + b • wv)
  have h4 := dissipationPotential_newtonian_eq Ω ζ₀ η₀ (wu - wv)
  have hS1 := congrArg (fun z ↦ ‖z‖ ^ 2)
    (clm_map_affine (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω)) a b wu wv)
  have hS2 := congrArg (fun z ↦ ‖z‖ ^ 2)
    (map_sub (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω)) wu wv)
  have hD1 := congrArg (fun z ↦ ‖z‖ ^ 2)
    (clm_map_affine (TauCeti.PDE.sobolevDivL (Ω := Ω)) a b wu wv)
  have hD2 := congrArg (fun z ↦ ‖z‖ ^ 2)
    (map_sub (TauCeti.PDE.sobolevDivL (Ω := Ω)) wu wv)
  have hP1 := clm_real_map_affine (pressureDivCLM p) a b wu wv
  have hF1 := clm_real_map_affine Φ a b wu wv
  have hS := strainSpace_affine_diff_eq
    (TauCeti.PDE.sobolevSymmStrainL wu) (TauCeti.PDE.sobolevSymmStrainL wv) hab
  have hD := lp2_affine_diff_eq (TauCeti.PDE.sobolevDivL wu) (TauCeti.PDE.sobolevDivL wv) hab
  linear_combination a * h1 + b * h2 - h3 - a * b * h4 +
    η₀ * (hS - hS1 - a * b * hS2) +
    ((1 / 2 : ℝ) * (ζ₀ - η₀)) * (hD - hD1 - a * b * hD2) + hP1 + hF1

private lemma stokesNewtonianH10_affine_diff {Ω : Opens R2} (ζ₀ η₀ : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (Φ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ)
    (u v : TauCeti.PDE.SobolevH10Vec Ω) (a b : ℝ) (hab : a + b = 1) :
    a * stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ (TauCeti.PDE.sobolevH10VecInclL u) +
      b * stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ (TauCeti.PDE.sobolevH10VecInclL v) -
      stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ
        (TauCeti.PDE.sobolevH10VecInclL (a • u + b • v)) =
    a * b * dissipationPotential Ω (newtonianPotential ζ₀ η₀)
      (TauCeti.PDE.sobolevH10VecInclL (u - v)) := by
  have hE3 := congrArg (stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ)
    (clm_map_affine (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω)) a b u v)
  have hD4 := congrArg (dissipationPotential Ω (newtonianPotential ζ₀ η₀))
    (map_sub (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω)) u v)
  have hbase := stokesNewtonian_affine_diff ζ₀ η₀ p Φ
    (TauCeti.PDE.sobolevH10VecInclL u) (TauCeti.PDE.sobolevH10VecInclL v) a b hab
  linear_combination hbase - hE3 - a * b * hD4

private lemma abstract_quadEnergy_lower_bound {U W H₁ H₂ : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (incl : U →L[ℝ] W) (S : W →L[ℝ] H₁) (D : W →L[ℝ] H₂) (P F : W →L[ℝ] ℝ)
    (hincl : ∀ u : U, ‖incl u‖ = ‖u‖)
    (hdiv : ∀ w : W, ‖D w‖ ^ 2 ≤ 2 * ‖S w‖ ^ 2)
    {CK : ℝ} (hKorn : ∀ u : U, CK * ‖u‖ ^ 2 ≤ ‖S (incl u)‖ ^ 2)
    {ζ₀ η₀ : ℝ} (hζ : 0 < ζ₀) (hη : 0 < η₀) (u : U) :
    (min ζ₀ η₀ * CK) * ‖u‖ ^ 2 - (‖P‖ + ‖F‖) * ‖u‖ ≤
      η₀ * ‖S (incl u)‖ ^ 2 + (1 / 2 : ℝ) * (ζ₀ - η₀) * ‖D (incl u)‖ ^ 2 -
        P (incl u) - F (incl u) := by
  have hq := quadEnergy_min_bound (ζ₀ := ζ₀) (η₀ := η₀)
    (sq_nonneg ‖D (incl u)‖) (hdiv (incl u))
  have hJ : min ζ₀ η₀ * CK * ‖u‖ ^ 2 ≤
      η₀ * ‖S (incl u)‖ ^ 2 + (1 / 2 : ℝ) * (ζ₀ - η₀) * ‖D (incl u)‖ ^ 2 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hKorn u) (lt_min hζ hη).le).trans hq
  have hP : P (incl u) ≤ ‖P‖ * ‖u‖ := by
    rw [← hincl u]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using P.le_opNorm (incl u))
  have hF : F (incl u) ≤ ‖F‖ * ‖u‖ := by
    rw [← hincl u]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using F.le_opNorm (incl u))
  linarith

private lemma norm_sobolevDiv_sq_le_two_mul_strain {Ω : Opens R2}
    (w : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖TauCeti.PDE.sobolevDivL w‖ ^ 2 ≤ 2 * ‖TauCeti.PDE.sobolevSymmStrainL w‖ ^ 2 := by
  simpa only [Nat.cast_ofNat] using
    TauCeti.PDE.norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq w

theorem convexOn_stokesNewtonianH10 {Ω : Opens R2} {ζ₀ η₀ : ℝ} (hζ : 0 ≤ ζ₀) (hη : 0 ≤ η₀)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (Φ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun u : TauCeti.PDE.SobolevH10Vec Ω ↦
      stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ (TauCeti.PDE.sobolevH10VecInclL u)) :=
  convexOn_of_affine_diff
    (Q := fun u ↦ dissipationPotential Ω (newtonianPotential ζ₀ η₀)
      (TauCeti.PDE.sobolevH10VecInclL u))
    (stokesNewtonianH10_affine_diff ζ₀ η₀ p Φ) fun u ↦
    (mul_nonneg (le_min hζ hη) (sq_nonneg _)).trans
      (min_mul_strain_sq_le_dissipationPotential_newtonian Ω ζ₀ η₀
        (TauCeti.PDE.sobolevH10VecInclL u))

theorem strictConvexOn_stokesNewtonianH10 {Ω : Opens R2}
    (hb : Bornology.IsBounded (Ω : Set R2)) {ζ₀ η₀ : ℝ} (hζ : 0 < ζ₀) (hη : 0 < η₀)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (Φ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ) :
    StrictConvexOn ℝ Set.univ (fun u : TauCeti.PDE.SobolevH10Vec Ω ↦
      stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ (TauCeti.PDE.sobolevH10VecInclL u)) := by
  obtain ⟨CK, hCK, hKorn⟩ := TauCeti.PDE.korn_poincare_coercive_H10 hb
  refine strictConvexOn_of_affine_diff
    (Q := fun u ↦ dissipationPotential Ω (newtonianPotential ζ₀ η₀)
      (TauCeti.PDE.sobolevH10VecInclL u))
    (stokesNewtonianH10_affine_diff ζ₀ η₀ p Φ) fun u hu ↦ ?_
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  exact (mul_pos (lt_min hζ hη) (mul_pos hCK (sq_pos_of_pos hnorm))).trans_le
    ((mul_le_mul_of_nonneg_left (hKorn u) (lt_min hζ hη).le).trans
      (min_mul_strain_sq_le_dissipationPotential_newtonian Ω ζ₀ η₀
        (TauCeti.PDE.sobolevH10VecInclL u)))

private lemma stokesNewtonianH10_quad_bound {Ω : Opens R2}
    (hb : Bornology.IsBounded (Ω : Set R2)) {ζ₀ η₀ : ℝ} (hζ : 0 < ζ₀) (hη : 0 < η₀)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (Φ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ) :
    ∃ c M : ℝ, 0 < c ∧ ∀ u : TauCeti.PDE.SobolevH10Vec Ω,
      c * ‖u‖ ^ 2 - M * ‖u‖ ≤
        stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ (TauCeti.PDE.sobolevH10VecInclL u) := by
  obtain ⟨CK, hCK, hKorn⟩ := TauCeti.PDE.korn_poincare_coercive_H10 hb
  refine ⟨min ζ₀ η₀ * CK, ‖pressureDivCLM p‖ + ‖Φ‖, mul_pos (lt_min hζ hη) hCK, fun u ↦ ?_⟩
  rw [stokesEnergy_newtonian_eq]
  exact abstract_quadEnergy_lower_bound
    (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω)) (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω))
    (TauCeti.PDE.sobolevDivL (Ω := Ω)) (pressureDivCLM p) Φ TauCeti.PDE.norm_sobolevH10VecInclL
    norm_sobolevDiv_sq_le_two_mul_strain hKorn hζ hη u

theorem isSeqCoercive_stokesNewtonianH10 {Ω : Opens R2}
    (hb : Bornology.IsBounded (Ω : Set R2)) {ζ₀ η₀ : ℝ} (hζ : 0 < ζ₀) (hη : 0 < η₀)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (Φ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ) :
    IsSeqCoercive (fun u : TauCeti.PDE.SobolevH10Vec Ω ↦
      stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ (TauCeti.PDE.sobolevH10VecInclL u)) := by
  obtain ⟨c, M, hc, hquad⟩ := stokesNewtonianH10_quad_bound hb hζ hη p Φ
  rw [isSeqCoercive_iff]
  intro u hu
  rw [tendsto_atTop_atTop] at hu ⊢
  intro b
  obtain ⟨N, hN⟩ := hu (max 1 ((max b 0 + M) / c))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn' : max 1 ((max b 0 + M) / c) ≤ ‖u n‖ := hN n hn
  have h1 : 1 ≤ ‖u n‖ := (le_max_left _ _).trans hn'
  have hcn : max b 0 + M ≤ c * ‖u n‖ := by
    have hmul := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hn')
    rwa [mul_comm] at hmul
  have hb0 : 0 ≤ max b 0 := le_max_right b 0
  have hbb : b ≤ max b 0 := le_max_left b 0
  have harith : b ≤ c * ‖u n‖ ^ 2 - M * ‖u n‖ := by
    nlinarith [norm_nonneg (u n), h1, hcn, hb0, hbb]
  exact harith.trans (hquad (u n))

private theorem surjective_inclusionInDoubleDual_sobolevH10Vec (Ω : Opens R2) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.PDE.SobolevH10Vec Ω)) := by
  have hW1p : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.W1p volume Ω 2)) :=
    TauCeti.W1p.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
  have hW1p0 : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.w1p0Submodule volume Ω 2).toSubmodule) :=
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.surjective_inclusionInDoubleDual
      (TauCeti.w1p0Submodule volume Ω 2).isClosed' hW1p
  exact surjective_inclusionInDoubleDual_piLp hW1p0 2 2

/-- Existence and uniqueness of minimizers for the compressible Navier--Stokes quadratic energy on
the clamped subspace $H^1_0(\Omega; \mathbb{R}^2)$ (`subsec:ns`, `thm:well-posed`). -/
theorem existsUnique_minimizer_stokesNewtonianH10 {Ω : Opens R2}
    (hb : Bornology.IsBounded (Ω : Set R2)) {ζ₀ η₀ : ℝ} (hζ : 0 < ζ₀) (hη : 0 < η₀)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (Φ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ) :
    ∃! u₀ : TauCeti.PDE.SobolevH10Vec Ω, IsMinOn (fun u : TauCeti.PDE.SobolevH10Vec Ω ↦
      stokesEnergy Ω (newtonianPotential ζ₀ η₀) p Φ (TauCeti.PDE.sobolevH10VecInclL u))
        Set.univ u₀ := by
  have hstrict := strictConvexOn_stokesNewtonianH10 hb hζ hη p Φ
  obtain ⟨u₀, hu₀⟩ := exists_minimizer_of_reflexive
    (surjective_inclusionInDoubleDual_sobolevH10Vec Ω)
    hstrict.convexOn
    (continuous_stokesNewtonianH10 ζ₀ η₀ p Φ).lowerSemicontinuous
    (isSeqCoercive_stokesNewtonianH10 hb hζ hη p Φ)
  exact ⟨u₀, hu₀, fun u hu ↦ unique_minimizer_of_strictConvex hstrict hu hu₀⟩

/-! ### 2. Non-Degenerate Joint-Hypothesis Witnesses on $B(0, 1) \subset \mathbb{R}^2$ -/

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2.2 (`thm:properties_j`),
Fréchet differentiability of $\mathcal{J}$ (`hasFDerivAt_dissipationPotential`), and
Appendix A (`thm:isotropy`) on the unit disk $B(0, 1) \subset \mathbb{R}^2$ with the
compressible Navier--Stokes benchmark parameters $\zeta_0 = 10$, $\eta_0 = 0.1$ (`L530`). -/
theorem witness_newtonian_thm_properties_j_and_fderiv :
    let Ω : Opens R2 := ⟨Metric.ball (0 : R2) 1, Metric.isOpen_ball⟩
    let j := newtonianPotential 10 (1 / 10 : ℝ)
    IsRotationallyInvariant (potentialStress j) ∧
      (∀ M : M2, 0 ≤ ⟪potentialStress j (infinitesimalStrain M), M⟫_ℝ) ∧
      ConvexOn ℝ Set.univ (dissipationPotential Ω j) ∧
      (∀ u : TauCeti.PDE.SobolevH1Vec Ω,
        DifferentiableAt ℝ (dissipationPotential Ω j) u) := by
  intro Ω j
  have hfin : volume (Ω : Set R2) < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hconv : ConvexOn ℝ invariantHalfPlane j :=
    (convexOn_newtonianPotential (by norm_num) (by norm_num)).subset (Set.subset_univ _)
      convex_invariantHalfPlane
  have hmono : ∀ α : ℝ, MonotoneOn (fun β ↦ j (α, β)) (Set.Ici 0) :=
    monotoneOn_beta_newtonianPotential (by norm_num)
  have hcd : ContDiff ℝ 1 j := contDiff_newtonianPotential 10 (1 / 10 : ℝ)
  have hd : ∀ p ∈ invariantHalfPlane, DifferentiableAt ℝ j p :=
    fun p _ ↦ hcd.differentiable one_ne_zero p
  have h0 : partialAlpha j (0, 0) = 0 ∧ partialBeta j (0, 0) = 0 :=
    ⟨by rw [partialAlpha_newtonianPotential]; norm_num,
     by rw [partialBeta_newtonianPotential]; norm_num⟩
  have hint : ∀ u ∈ (Set.univ : Set (TauCeti.PDE.SobolevH1Vec Ω)),
      Integrable (fun x ↦ j (alphaField u x, betaField u x))
        (volume.restrict (Ω : Set R2)) := fun u _ ↦
    integrable_dissipation_of_quadratic_growth hfin
      hcd.continuous.continuousOn (C₀ := 0) (C₁ := 5) (fun p _ ↦ by
        dsimp only [j]
        rw [newtonianPotential_apply, abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg p.1, sq_nonneg p.2]) u
  have hthm := thm_properties_j convex_univ hconv hmono hd h0 hint
  have hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0 := fun α ↦ by
    dsimp only [j]; rw [partialBeta_newtonianPotential]; norm_num
  have hgrowth : ∀ p : ℝ × ℝ,
      |partialAlpha j p| ≤ (10 : ℝ) * (1 + |p.1| + |p.2|) ∧
      |partialBeta j p| ≤ (10 : ℝ) * (1 + |p.1| + |p.2|) := fun p ↦ by
    dsimp only [j]
    rw [partialAlpha_newtonianPotential, partialBeta_newtonianPotential, abs_mul, abs_mul]
    norm_num
    exact ⟨by nlinarith [abs_nonneg p.1, abs_nonneg p.2],
      by nlinarith [abs_nonneg p.1, abs_nonneg p.2]⟩
  exact ⟨hthm.1, hthm.2.1, hthm.2.2, fun u ↦
    (hasFDerivAt_dissipationPotential hfin hcd hβ0
      (by norm_num : (0 : ℝ) ≤ 10) hgrowth u).differentiableAt⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2.1 (`thm:well-posed`) via
`existsUnique_minimizer_stokesNewtonianH10` on $H^1_0(B(0, 1); \mathbb{R}^2)$ with benchmark
viscosities $\zeta_0 = 10$, $\eta_0 = 0.1$ (`L530`) and nonzero forcing functional $\Phi$. -/
theorem witness_newtonian_stokes_wellPosed :
    let Ω : Opens R2 := ⟨Metric.ball (0 : R2) 1, Metric.isOpen_ball⟩
    ∃ (p : Lp ℝ 2 (volume.restrict (Ω : Set R2)))
      (Φ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ),
      Φ ≠ 0 ∧
      ∃! u₀ : TauCeti.PDE.SobolevH10Vec Ω, IsMinOn
        (fun u : TauCeti.PDE.SobolevH10Vec Ω ↦
          stokesEnergy Ω (newtonianPotential 10 (1 / 10 : ℝ)) p Φ
            (TauCeti.PDE.sobolevH10VecInclL u)) Set.univ u₀ := by
  intro Ω
  have hfin : volume (Ω : Set R2) < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hv_ne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : R2 ↦ v 0) h
    simp at h0
  have hv0 : TauCeti.PDE.constW1pVec (Ω := Ω) hfin
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 :=
    TauCeti.PDE.constW1pVec_ne_zero hfin ⟨0, Metric.mem_ball_self zero_lt_one⟩ hv_ne
  obtain ⟨Φ, hΦ_norm, _⟩ := exists_dual_vector ℝ
    (TauCeti.PDE.constW1pVec (Ω := Ω) hfin (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    (norm_ne_zero_iff.mpr hv0)
  have hΦ_ne : Φ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hΦ_norm; exact zero_ne_one hΦ_norm
  exact ⟨0, Φ, hΦ_ne, existsUnique_minimizer_stokesNewtonianH10 Metric.isBounded_ball
    (ζ₀ := 10) (η₀ := (1 / 10 : ℝ)) (by norm_num) (by norm_num) 0 Φ⟩

end Papers.arxiv_2610_07236
