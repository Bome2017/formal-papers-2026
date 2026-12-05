module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "An
   extension of Ramanujan-Guinand identity for the Dedekind zeta function and a new formula for
   $\zeta_\mathbb{F}(2)$ and $\zeta_\mathbb{F}(2m+1)$", arXiv:2608.07094,
   https://arxiv.org/abs/2608.07094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.DedekindZetaZero
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Convolution
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LSeries.Twist

/-!
# Dedekind Zeta Completions, Laurent Expansions, and Field Divisor Sums

Zeta completions, class-number Laurent coefficients, archimedean Laurent expansions,
vertical-strip decay bounds, and generalized field divisor sums from Sections 1 and 3 of Bansal
and Maji (`arXiv:2608.07094v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_07094.riemannOmega`, `completedZetaOmega`: completed Riemann and Dedekind
  zeta functions $\Omega(s)$ and $\Omega_{\mathbb{F}}(s)$, functional equations, and Gamma
  factorizations.
* `Papers.arxiv_2608_07094.absDiscr`, `laurentLeadZero`, `zetaResidueOne`, `laurentSubleadZero`,
  `omegaZeroConst`: field invariants $D$, $C_{\mathbb{F}}$, $H_{\mathbb{F}}$, $a_1$, and the
  constant term of $\Omega_{\mathbb{F}}(s)$ at $s = 0$, with Laurent expansion
  `isBigO_completedZetaOmega_sub_laurent_zero` and strip decay
  `exists_norm_completedZetaOmega_le_exp_neg_mul`.
* `Papers.arxiv_2608_07094.divisorSumC`, `fieldDivisorSum`: generalized divisor functions
  $\sigma_z(n)$ and $\sigma_{\mathbb{F}, z}(n)$, symmetry `fieldDivisorSum_eq_cpow_mul_neg`,
  growth bounds `fieldDivisorSum_isBigO_rpow_max` and `fieldDivisorSum_isBigO_rpow`, and
  Dirichlet series `hasSum_fieldDivisorSum_div_cpow`.

## Source correspondence

* Section 1 (`arXiv:2608.07094v1`): `\label{zeta functional eqn}`,
  `\label{Dirichlet series for generalized divisor function}`.
* Section 3 (`arXiv:2608.07094v1`): `\label{zeta around 1}`,
  `\label{Omega series}`.

## Formalization Notes

* In `\label{sigma bound}`, $\sigma_{\mathbb{F}, z}(n) \ll n^{\mathrm{Re}(z) + \varepsilon}$
  requires $\mathrm{Re}(z) \ge 0$ (`fieldDivisorSum_isBigO_rpow`; counterexample for
  $\mathrm{Re}(z) + \varepsilon < 0$ in `not_fieldDivisorSum_rat_isBigO_rpow`); the sharp bound
  for all $z \in \mathbb{C}$ is $O(n^{\max(\mathrm{Re}(z), 0) + \varepsilon})$
  (`fieldDivisorSum_isBigO_rpow_max`).
-/

public section

namespace Papers.arxiv_2608_07094

open Asymptotics Complex Filter NumberField NumberField.Hecke NumberField.InfinitePlace
  NumberField.Units Set TauCeti TauCeti.LFunctions
open scoped Topology

private lemma ne_neg_nat_of_neg_one_lt_re {w : ℂ} (hw0 : w ≠ 0) (hw : -1 < w.re) (n : ℕ) :
    w ≠ -(n : ℂ) := fun h ↦ by
  rcases eq_or_ne n 0 with rfl | hn
  · exact hw0 (by simpa using h)
  · have hre := congrArg Complex.re h; simp only [neg_re, natCast_re] at hre
    linarith [Nat.one_le_cast (α := ℝ).mpr (Nat.pos_of_ne_zero hn)]

/-! ### Part 1: Completed Riemann Zeta Function $\Omega(s)$ -/

/-- Completed Riemann zeta function $\Omega(s) = \pi^{-s/2}\Gamma(s/2)\zeta(s)$. -/
noncomputable def riemannOmega (s : ℂ) : ℂ := completedRiemannZeta s

theorem riemannOmega_def : riemannOmega = completedRiemannZeta := by rfl

@[simp]
theorem riemannOmega_apply (s : ℂ) : riemannOmega s = completedRiemannZeta s := by rfl

/-- Functional equation $\Omega(1 - s) = \Omega(s)$ for the completed Riemann zeta function. -/
theorem riemannOmega_one_sub (s : ℂ) : riemannOmega (1 - s) = riemannOmega s := by
  exact completedRiemannZeta_one_sub s

/-- Away from $s = 0$, $s = 1$, and $s / 2 = -n$ ($n \in \mathbb{N}$),
$\Omega(s) = \pi^{-s/2}\Gamma(s/2)\zeta(s)$. -/
theorem riemannOmega_eq_gamma_mul_zeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hG : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) :
    riemannOmega s = (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s := by
  have hxi1 := riemannXi_eq_mul_completedRiemannZeta hs0 hs1
  have hxi2 := riemannXi_eq_mul_Gamma_mul_riemannZeta hs0 hs1 hG
  rw [add_comm (1 : ℂ), Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)] at hxi2
  have hne : (1 / 2 : ℂ) * s * (s - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)
  exact mul_left_cancel₀ hne (by rw [riemannOmega_apply, ← hxi1, hxi2]; ring)

/-- On $\mathrm{Re}(s) > 1$, $\Omega(s) = \pi^{-s/2}\Gamma(s/2)\zeta(s)$. -/
theorem riemannOmega_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannOmega s = (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h ↦ by subst h; norm_num at hs
  exact riemannOmega_eq_gamma_mul_zeta hs0 (fun h ↦ by subst h; norm_num at hs)
    (ne_neg_nat_of_neg_one_lt_re (div_ne_zero hs0 two_ne_zero)
      (by simp only [Complex.div_ofNat_re]; linarith))

/-! ### Part 2: Number Field Invariants and Completed Dedekind Zeta $\Omega_{\mathbb{F}}(s)$ -/

private lemma nrRealPlaces_rat : nrRealPlaces ℚ = 1 :=
  nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)

private lemma nrComplexPlaces_rat : nrComplexPlaces ℚ = 0 :=
  nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

private lemma zetaKernelConst_rat : zetaKernelConst ℚ = 1 / 2 :=
  Complex.ofReal_inj.mp <| by
    rw [← dedekindXi_zero, dedekindXi_rat_eq_riemannXi, riemannXi_zero]; norm_num

private lemma isOpen_compl_zero_one : IsOpen ({0, 1}ᶜ : Set ℂ) :=
  (Set.Finite.insert 0 (Set.finite_singleton (1 : ℂ))).isClosed.isOpen_compl

section NumberFieldInvariants

variable (F : Type*) [Field F] [NumberField F]

private lemma one_le_places : 1 ≤ nrRealPlaces F + nrComplexPlaces F := by
  have := card_add_two_mul_card_eq_rank F; have := Module.finrank_pos (R := ℚ) (M := F); omega

/-- Absolute discriminant $D = |d_{\mathbb{F}}|$ of a number field $\mathbb{F}$. -/
noncomputable def absDiscr : ℕ := (discr F).natAbs

theorem absDiscr_def : absDiscr F = (discr F).natAbs := by rfl

/-- The absolute discriminant of any number field is strictly positive. -/
theorem absDiscr_pos : 0 < absDiscr F := Int.natAbs_pos.mpr (discr_ne_zero F)

/-- Leading coefficient $C_{\mathbb{F}} = -R_{\mathbb{F}} h_{\mathbb{F}} / w_{\mathbb{F}}$ of
$\zeta_{\mathbb{F}}(s)$ at $s = 0$. -/
noncomputable def laurentLeadZero : ℝ :=
  -(regulator F * (classNumber F : ℝ) / (torsionOrder F : ℝ))

theorem laurentLeadZero_def :
    laurentLeadZero F = -(regulator F * (classNumber F : ℝ) / (torsionOrder F : ℝ)) := by rfl

/-- Residue $H_{\mathbb{F}} = \lim_{s \to 1} (s - 1)\zeta_{\mathbb{F}}(s)$ at $s = 1$. -/
noncomputable def zetaResidueOne : ℝ := dedekindZeta_residue F

theorem zetaResidueOne_def : zetaResidueOne F = dedekindZeta_residue F := by rfl

/-- The residue $H_{\mathbb{F}}$ of $\zeta_{\mathbb{F}}(s)$ at $s = 1$ is strictly positive. -/
theorem zetaResidueOne_pos : 0 < zetaResidueOne F := by exact dedekindZeta_residue_pos F

/-- Identity $\sqrt{D}\, H_{\mathbb{F}} = -2^{r_1}(2\pi)^{r_2} C_{\mathbb{F}}$. -/
theorem sqrt_absDiscr_mul_zetaResidueOne :
    Real.sqrt (absDiscr F : ℝ) * zetaResidueOne F =
      -(2 : ℝ) ^ nrRealPlaces F * (2 * Real.pi) ^ nrComplexPlaces F * laurentLeadZero F := by
  have hD : (0 : ℝ) < (absDiscr F : ℝ) := Nat.cast_pos.mpr (absDiscr_pos F)
  have habs : |(discr F : ℝ)| = (absDiscr F : ℝ) := by
    rw [absDiscr_def, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [zetaResidueOne_def, dedekindZeta_residue_def, habs, laurentLeadZero_def]
  field_simp [(Real.sqrt_pos.mpr hD).ne']

/-- The leading coefficient $C_{\mathbb{F}}$ at $s = 0$ is strictly negative. -/
theorem laurentLeadZero_neg : laurentLeadZero F < 0 := by
  have hlhs : 0 < Real.sqrt (absDiscr F : ℝ) * zetaResidueOne F :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (absDiscr_pos F))) (zetaResidueOne_pos F)
  rw [sqrt_absDiscr_mul_zetaResidueOne] at hlhs
  have hfac : 0 < (2 : ℝ) ^ nrRealPlaces F * (2 * Real.pi) ^ nrComplexPlaces F := by positivity
  nlinarith

/-- The leading coefficient $C_{\mathbb{F}}$ at $s = 0$ is nonzero. -/
theorem laurentLeadZero_ne_zero : laurentLeadZero F ≠ 0 := (laurentLeadZero_neg F).ne

/-- Identity $\mathrm{zetaKernelConst}(\mathbb{F}) = -2^{r_1 + r_2 - 1} C_{\mathbb{F}}$. -/
theorem zetaKernelConst_eq_mul_laurentLeadZero :
    zetaKernelConst F =
      -(2 : ℝ) ^ (nrRealPlaces F + nrComplexPlaces F - 1) * laurentLeadZero F := by
  have hrel := two_mul_zetaKernelConst_mul_pi_pow (K := F)
  rw [← absDiscr_def, ← zetaResidueOne_def, sqrt_absDiscr_mul_zetaResidueOne, mul_pow] at hrel
  have hrel' : 2 * zetaKernelConst F =
      -(2 : ℝ) ^ (nrRealPlaces F + nrComplexPlaces F) * laurentLeadZero F :=
    mul_right_cancel₀ (pow_ne_zero _ Real.pi_ne_zero) (hrel.trans (by rw [pow_add]; ring))
  conv_rhs at hrel' => rw [← Nat.sub_add_cancel (one_le_places F), pow_succ]
  linarith

/-- Analytic class number limit $\lim_{s \to 0} \zeta_{\mathbb{F}}(s) / s^{r_1 + r_2 - 1} =
C_{\mathbb{F}}$. -/
theorem tendsto_dedekindZetaC_div_pow_zero :
    Tendsto (fun s : ℂ ↦ dedekindZetaC F s / s ^ (nrRealPlaces F + nrComplexPlaces F - 1))
      (nhdsWithin 0 ({0}ᶜ)) (nhds (laurentLeadZero F : ℂ)) := by
  simpa only [laurentLeadZero_def, ofReal_neg] using tendsto_dedekindZetaC_div_pow_nhdsNE_zero F

/-- Residue limit $\lim_{s \to 1} (s - 1)\zeta_{\mathbb{F}}(s) = H_{\mathbb{F}}$. -/
theorem tendsto_sub_one_mul_dedekindZetaC_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * dedekindZetaC F s) (nhdsWithin 1 ({1}ᶜ))
      (nhds (zetaResidueOne F : ℂ)) := by
  exact tendsto_sub_one_mul_dedekindZetaC_nhdsNE_one F

/-- Two-term Laurent expansion $(s - 1)\zeta_{\mathbb{F}}(s) = H_{\mathbb{F}} +
\gamma_{\mathbb{F}}(s - 1) + O((s - 1)^2)$ as $s \to 1$. -/
theorem exists_isBigO_sub_one_mul_dedekindZetaC_one :
    ∃ γF : ℂ, (fun s : ℂ ↦ (s - 1) * dedekindZetaC F s - ((zetaResidueOne F : ℂ) + γF * (s - 1)))
      =O[nhdsWithin 1 ({1}ᶜ)] (fun s : ℂ ↦ (s - 1) ^ 2) := by
  exact exists_eq_add_isBigO_sub_one_mul_dedekindZetaC F

/-- Subleading coefficient $a_1 = \zeta_{\mathbb{F}}^{(r_1 + r_2)}(0) / (r_1 + r_2)!$ of
$\zeta_{\mathbb{F}}(s) / s^{r_1 + r_2 - 1}$ at $s = 0$. -/
noncomputable def laurentSubleadZero : ℂ :=
  iteratedDeriv (nrRealPlaces F + nrComplexPlaces F) (dedekindZetaC F) 0 /
    ((nrRealPlaces F + nrComplexPlaces F).factorial : ℂ)

theorem laurentSubleadZero_def :
    laurentSubleadZero F =
      iteratedDeriv (nrRealPlaces F + nrComplexPlaces F) (dedekindZetaC F) 0 /
        ((nrRealPlaces F + nrComplexPlaces F).factorial : ℂ) := by rfl

/-- Two-term Taylor expansion $\zeta_{\mathbb{F}}(s) / s^{r_1 + r_2 - 1} = C_{\mathbb{F}} +
a_1 s + O(s^2)$ as $s \to 0$. -/
theorem isBigO_dedekindZetaC_div_pow_sub_laurent_zero :
    (fun s : ℂ ↦ dedekindZetaC F s / s ^ (nrRealPlaces F + nrComplexPlaces F - 1) -
      ((laurentLeadZero F : ℂ) + laurentSubleadZero F * s)) =O[nhdsWithin 0 ({0}ᶜ)]
      (fun s : ℂ ↦ s ^ 2) := by
  simpa only [laurentLeadZero_def, laurentSubleadZero_def, ofReal_neg] using
    isBigO_dedekindZetaC_div_pow_nhdsNE_zero F

/-- Completed Dedekind zeta $\Omega_{\mathbb{F}}(s) = 2^{-r_2}\Lambda_{\mathbb{F}}(s)$. -/
noncomputable def completedZetaOmega (s : ℂ) : ℂ :=
  ((2 : ℂ)⁻¹) ^ nrComplexPlaces F * completedDedekindZeta F s

theorem completedZetaOmega_def :
    completedZetaOmega F =
      fun s ↦ ((2 : ℂ)⁻¹) ^ nrComplexPlaces F * completedDedekindZeta F s := by rfl

theorem completedZetaOmega_apply (s : ℂ) :
    completedZetaOmega F s = ((2 : ℂ)⁻¹) ^ nrComplexPlaces F * completedDedekindZeta F s := by rfl

/-- Functional equation $\Omega_{\mathbb{F}}(1 - s) = \Omega_{\mathbb{F}}(s)$. -/
theorem completedZetaOmega_one_sub (s : ℂ) :
    completedZetaOmega F (1 - s) = completedZetaOmega F s := by
  rw [completedZetaOmega_apply, completedZetaOmega_apply, completedDedekindZeta_one_sub]

/-- Pole decomposition of $\Omega_{\mathbb{F}}(s)$ into its entire part plus simple polar terms
at $s = 0$ and $s = 1$ with residues $\pm 2^{r_1} C_{\mathbb{F}}$. -/
theorem completedZetaOmega_eq_entire_add_poles (s : ℂ) :
    completedZetaOmega F s =
      ((2 : ℂ)⁻¹) ^ nrComplexPlaces F * completedDedekindZeta₀ F s +
        ((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)) / s -
        ((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)) / (s - 1) := by
  have h2R : 2 * zetaKernelConst F =
      -(2 : ℝ) ^ (nrRealPlaces F + nrComplexPlaces F) * laurentLeadZero F := by
    have h1 := zetaKernelConst_eq_mul_laurentLeadZero F
    conv_rhs => rw [← Nat.sub_add_cancel (one_le_places F), pow_succ]
    linarith
  have h2 : (2 * zetaKernelConst F : ℂ) =
      -(2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (laurentLeadZero F : ℂ) := by
    exact_mod_cast h2R
  have hc : ((2 : ℂ)⁻¹) ^ nrComplexPlaces F * (2 : ℂ) ^ nrComplexPlaces F = 1 := by
    rw [← mul_pow]; norm_num
  have hzk : ((2 : ℂ)⁻¹) ^ nrComplexPlaces F * (2 * zetaKernelConst F : ℂ) =
      -((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)) := by
    rw [h2, pow_add]
    linear_combination -((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)) * hc
  rw [completedZetaOmega_apply, completedDedekindZeta_eq_add_poles, mul_add, mul_sub,
    mul_div_assoc', mul_div_assoc', hzk]; ring

/-- Holomorphy of $\Omega_{\mathbb{F}}$ on $\mathbb{C} \setminus \{0, 1\}$. -/
theorem analyticOnNhd_completedZetaOmega : AnalyticOnNhd ℂ (completedZetaOmega F) ({0, 1}ᶜ) := by
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) isOpen_compl_zero_one
  have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hs (by simp [h])
  rw [funext (completedZetaOmega_eq_entire_add_poles F)]
  exact (((differentiable_completedDedekindZeta₀ s).const_mul _).add
    ((differentiableAt_const _).div differentiableAt_id hs0) |>.sub
    ((differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const 1)) hs1)
    ).differentiableWithinAt

/-- Off $s = 0, 1$, $s(s - 1)\Omega_{\mathbb{F}}(s) = 2 \cdot 2^{-r_2}\xi_{\mathbb{F}}(s)$. -/
theorem completedZetaOmega_eq_mul_dedekindXi {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    s * (s - 1) * completedZetaOmega F s =
      2 * ((2 : ℂ)⁻¹) ^ nrComplexPlaces F * dedekindXi F s := by
  rw [completedZetaOmega_apply, dedekindXi_eq_mul_completedDedekindZeta hs0 hs1]; ring

private lemma archFactor_cpow_eq (s : ℂ) :
    (((absDiscr F : ℝ) : ℂ) ^ (s / 2)) * (((Real.pi : ℂ) ^ (-s / 2)) ^ nrRealPlaces F) *
        (((2 * (Real.pi : ℂ)) ^ (-s)) ^ nrComplexPlaces F) =
      (((absDiscr F : ℝ) /
        ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ (s / 2) := by
  set D : ℝ := (absDiscr F : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (absDiscr_pos F)
  have hden : 0 < (4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F := by positivity
  have hrank : (nrRealPlaces F : ℝ) + 2 * (nrComplexPlaces F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast card_add_two_mul_card_eq_rank F
  have hcpow : ∀ {x : ℝ}, 0 < x → ∀ w : ℂ, ((x : ℝ) : ℂ) ^ w = exp ((Real.log x : ℂ) * w) :=
    fun hx w ↦ by rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]
  have h2pi_eq : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hcpow hD, hcpow Real.pi_pos, h2pi_eq, hcpow (by positivity), hcpow (div_pos hD hden),
    ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  congr 1
  have hlog : Real.log (D / ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)) =
      Real.log D - (nrRealPlaces F : ℝ) * Real.log Real.pi -
        2 * (nrComplexPlaces F : ℝ) * Real.log (2 * Real.pi) := by
    have h4 : Real.log ((4 : ℝ) ^ nrComplexPlaces F) =
        2 * (nrComplexPlaces F : ℝ) * Real.log 2 := by
      rw [Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [Real.log_div hD.ne' hden.ne', Real.log_mul (by positivity) (by positivity), h4,
      Real.log_pow, Real.log_mul two_ne_zero Real.pi_ne_zero]
    linear_combination Real.log Real.pi * hrank
  rw [hlog]; push_cast; ring

/-- Gamma factorization $\Omega_{\mathbb{F}}(s) = (D / (4^{r_2}\pi^d))^{s/2} \Gamma(s/2)^{r_1}
\Gamma(s)^{r_2} \zeta_{\mathbb{F}}(s)$ away from $s = 0, 1$ and the active Gamma poles. -/
theorem completedZetaOmega_eq_gamma_mul_zeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hG2 : ∀ n : ℕ, nrRealPlaces F ≠ 0 → s / 2 ≠ -(n : ℂ))
    (hG1 : ∀ n : ℕ, nrComplexPlaces F ≠ 0 → s ≠ -(n : ℂ)) :
    completedZetaOmega F s =
      (((absDiscr F : ℝ) /
        ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ (s / 2) *
        Gamma (s / 2) ^ nrRealPlaces F * Gamma s ^ nrComplexPlaces F * dedekindZetaC F s := by
  have hD0 : (((absDiscr F : ℝ) : ℂ)) ≠ 0 :=
    ofReal_ne_zero.mpr (Nat.cast_pos.mpr (absDiscr_pos F)).ne'
  have hD_inv : (((absDiscr F : ℝ) : ℂ)) ^ (s / 2) * (((absDiscr F : ℝ) : ℂ)) ^ (-s / 2) = 1 := by
    rw [← cpow_add _ _ hD0, show s / 2 + -s / 2 = 0 by ring, cpow_zero]
  have hGR_ne : Gammaℝ s ^ nrRealPlaces F ≠ 0 := by
    rcases eq_or_ne (nrRealPlaces F) 0 with hr | hr
    · simp [hr]
    · rw [Gammaℝ_def]
      exact pow_ne_zero _ (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr
        Real.pi_ne_zero))) (Gamma_ne_zero fun n ↦ hG2 n hr))
  have hGC_ne : Gammaℂ s ^ nrComplexPlaces F ≠ 0 := by
    rcases eq_or_ne (nrComplexPlaces F) 0 with hr | hr
    · simp [hr]
    · rw [Gammaℂ_def]
      exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr
        (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))))
        (Gamma_ne_zero fun n ↦ hG1 n hr))
  have hzeta := dedekindZetaC_eq_dedekindZetaCont_of_ne F hs0 hs1
  rw [dedekindZetaCont_def, ← absDiscr_def, inv_pow, inv_pow] at hzeta
  have hcomp : completedDedekindZeta F s = (((absDiscr F : ℝ) : ℂ) ^ (s / 2)) *
      Gammaℝ s ^ nrRealPlaces F * Gammaℂ s ^ nrComplexPlaces F * dedekindZetaC F s := by
    rw [hzeta]; field_simp [hGR_ne, hGC_ne]; rw [← neg_div]
    linear_combination completedDedekindZeta F s * hD_inv.symm
  have htwo : ((2 : ℂ)⁻¹) ^ nrComplexPlaces F * (2 : ℂ) ^ nrComplexPlaces F = 1 := by
    rw [← mul_pow]; norm_num
  rw [completedZetaOmega_apply, hcomp, Gammaℝ_def, Gammaℂ_def, mul_pow, mul_pow, mul_pow,
    ← archFactor_cpow_eq]
  linear_combination ((((absDiscr F : ℝ) : ℂ) ^ (s / 2)) *
    (((Real.pi : ℂ) ^ (-s / 2)) ^ nrRealPlaces F) *
    (((2 * (Real.pi : ℂ)) ^ (-s)) ^ nrComplexPlaces F) *
    Gamma (s / 2) ^ nrRealPlaces F * Gamma s ^ nrComplexPlaces F * dedekindZetaC F s) * htwo

/-- Gamma factorization of $\Omega_{\mathbb{F}}(s)$ on $\mathrm{Re}(s) > 1$. -/
theorem completedZetaOmega_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedZetaOmega F s =
      (((absDiscr F : ℝ) /
        ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ (s / 2) *
        Gamma (s / 2) ^ nrRealPlaces F * Gamma s ^ nrComplexPlaces F * dedekindZetaC F s := by
  have hs0 : s ≠ 0 := fun h ↦ by subst h; norm_num at hs
  exact completedZetaOmega_eq_gamma_mul_zeta F hs0 (fun h ↦ by subst h; norm_num at hs)
    (fun n _ ↦ ne_neg_nat_of_neg_one_lt_re (div_ne_zero hs0 two_ne_zero)
      (by simp only [Complex.div_ofNat_re]; linarith) n)
    (fun n _ ↦ ne_neg_nat_of_neg_one_lt_re hs0 (by linarith) n)

end NumberFieldInvariants

@[simp]
theorem absDiscr_rat : absDiscr ℚ = 1 := by rw [absDiscr_def, discr_rat]; rfl

@[simp]
theorem laurentLeadZero_rat : laurentLeadZero ℚ = -(1 / 2 : ℝ) := by
  have h := zetaKernelConst_eq_mul_laurentLeadZero ℚ
  rw [zetaKernelConst_rat, nrRealPlaces_rat, nrComplexPlaces_rat] at h; norm_num at h; linarith

@[simp]
theorem zetaResidueOne_rat : zetaResidueOne ℚ = 1 := by
  have h := sqrt_absDiscr_mul_zetaResidueOne ℚ
  rw [absDiscr_rat, nrRealPlaces_rat, nrComplexPlaces_rat, laurentLeadZero_rat] at h
  norm_num at h; linarith

@[simp]
theorem laurentSubleadZero_rat :
    laurentSubleadZero ℚ = -((Real.log (2 * Real.pi) : ℂ) / 2) := by
  rw [laurentSubleadZero_def, nrRealPlaces_rat, nrComplexPlaces_rat]
  simp only [Nat.add_zero, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one]
  have hev : dedekindZetaC ℚ =ᶠ[𝓝 (0 : ℂ)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds
      (mem_compl_singleton_iff.mpr (zero_ne_one : (0 : ℂ) ≠ 1))] with s hs
    exact dedekindZetaC_rat_eq_riemannZeta (mem_compl_singleton_iff.mp hs)
  rw [hev.deriv_eq, deriv_riemannZeta_zero,
    ofReal_log (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; push_cast; ring

@[simp]
theorem completedZetaOmega_rat (s : ℂ) : completedZetaOmega ℚ s = riemannOmega s := by
  have hpole : ∀ w : ℂ, (1 : ℂ) / (1 - w) = -((1 : ℂ) / (w - 1)) := fun w ↦ by
    rw [show (1 : ℂ) - w = -(w - 1) by ring, div_neg]
  have hev₀ : completedDedekindZeta₀ ℚ =ᶠ[𝓝 (2 : ℂ)] completedRiemannZeta₀ := by
    filter_upwards [isOpen_compl_zero_one.mem_nhds (by norm_num : (2 : ℂ) ∈ ({0, 1}ᶜ : Set ℂ))]
      with z hz
    have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
    have hz1 : z ≠ 1 := fun h ↦ hz (by simp [h])
    have h1 := completedZetaOmega_eq_mul_dedekindXi ℚ hz0 hz1
    rw [completedZetaOmega_apply, nrComplexPlaces_rat, pow_zero, one_mul, mul_one,
      dedekindXi_rat_eq_riemannXi, riemannXi_eq_mul_completedRiemannZeta hz0 hz1] at h1
    have hzc : completedDedekindZeta ℚ z = completedRiemannZeta z :=
      mul_left_cancel₀ (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) (by linear_combination h1)
    rw [completedDedekindZeta_eq_add_poles, zetaKernelConst_rat, completedRiemannZeta_eq,
      hpole] at hzc
    push_cast at hzc; linear_combination hzc
  have hall₀ : completedDedekindZeta₀ ℚ s = completedRiemannZeta₀ s :=
    ((differentiable_completedDedekindZeta₀ (K := ℚ)).differentiableOn.analyticOnNhd isOpen_univ
      ).eqOn_of_preconnected_of_eventuallyEq
      (differentiable_completedZeta₀.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (mem_univ (2 : ℂ)) hev₀ (mem_univ s)
  rw [completedZetaOmega_apply, nrComplexPlaces_rat, pow_zero, one_mul, riemannOmega_apply,
    completedDedekindZeta_eq_add_poles, zetaKernelConst_rat, hall₀, completedRiemannZeta_eq,
    hpole]
  push_cast; ring

/-! ### Part 3: Laurent Expansion of $\Omega_{\mathbb{F}}(s)$ at $s = 0$ and Vertical Decay -/

private lemma analyticAt_Gamma_one : AnalyticAt ℂ Gamma 1 :=
  DifferentiableOn.analyticOnNhd
    (fun z hz ↦ (differentiableAt_Gamma _ (ne_neg_nat_of_neg_one_lt_re
      (fun h ↦ by have hz' : 0 < z.re := hz; subst h; norm_num at hz')
      (by have hz' : 0 < z.re := hz; linarith))).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re) 1 (by norm_num : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})

private lemma analyticAt_zero_sub_taylor_two_isBigO {f : ℂ → ℂ} {f₀ f₁ : ℂ}
    (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = f₀) (h₁ : HasDerivAt f f₁ 0) :
    (fun s : ℂ ↦ f s - (f₀ + f₁ * s)) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 2) := by
  let g₁ : ℂ → ℂ := dslope f 0; let g₂ : ℂ → ℂ := dslope g₁ 0
  have hident : ∀ s : ℂ, f s - (f₀ + f₁ * s) = g₂ s * s ^ 2 := fun s ↦ by
    have hd1 : s * g₁ s = f s - f₀ := by
      simpa only [g₁, sub_zero, smul_eq_mul, h₀] using sub_smul_dslope f 0 s
    have hd2 : s * g₂ s = g₁ s - f₁ := by
      simpa only [g₁, g₂, sub_zero, dslope_same, smul_eq_mul, h₁.deriv] using
        sub_smul_dslope g₁ 0 s
    linear_combination -hd1 - s * hd2
  have hbound : g₂ =O[𝓝 (0 : ℂ)] (fun _ : ℂ ↦ (1 : ℂ)) :=
    ((hf.dslope 0).dslope 0).continuousAt.norm.isBoundedUnder_le.isBigO_const one_ne_zero
  simpa only [hident, one_mul] using hbound.mul (isBigO_refl (fun s : ℂ ↦ s ^ 2) (𝓝 0))

private lemma nat_mul_two_pow_pred (n : ℕ) :
    (n : ℂ) * (2 : ℂ) ^ (n - 1) = (n : ℂ) * (2 : ℂ) ^ n / 2 := by
  cases n with | zero => simp | succ k => simp [pow_succ]; ring

section LaurentAndDecay

variable (F : Type*) [Field F] [NumberField F]

/-- Constant term $2^{r_1} a_1 - 2^{r_1 - 1} d \gamma C_{\mathbb{F}} +
2^{r_1 - 1} C_{\mathbb{F}} \log(D / (4^{r_2}\pi^d))$ of $\Omega_{\mathbb{F}}(s)$ at $s = 0$. -/
noncomputable def omegaZeroConst : ℂ :=
  (2 : ℂ) ^ nrRealPlaces F * laurentSubleadZero F -
    ((2 : ℂ) ^ nrRealPlaces F / 2) * (Module.finrank ℚ F : ℂ) *
      (Real.eulerMascheroniConstant : ℂ) * (laurentLeadZero F : ℂ) +
    ((2 : ℂ) ^ nrRealPlaces F / 2) * (laurentLeadZero F : ℂ) *
      (Real.log ((absDiscr F : ℝ) /
        ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)) : ℂ)

theorem omegaZeroConst_def :
    omegaZeroConst F = (2 : ℂ) ^ nrRealPlaces F * laurentSubleadZero F -
      ((2 : ℂ) ^ nrRealPlaces F / 2) * (Module.finrank ℚ F : ℂ) *
        (Real.eulerMascheroniConstant : ℂ) * (laurentLeadZero F : ℂ) +
      ((2 : ℂ) ^ nrRealPlaces F / 2) * (laurentLeadZero F : ℂ) *
        (Real.log ((absDiscr F : ℝ) /
          ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)) : ℂ) := by rfl

/-- Two-term Laurent expansion $\Omega_{\mathbb{F}}(s) = 2^{r_1} C_{\mathbb{F}} / s +
\mathrm{omegaZeroConst}(\mathbb{F}) + O(s)$ as $s \to 0$ in $\mathbb{C} \setminus \{0\}$. -/
theorem isBigO_completedZetaOmega_sub_laurent_zero :
    (fun s : ℂ ↦ completedZetaOmega F s -
      (((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)) / s + omegaZeroConst F))
      =O[nhdsWithin 0 ({0}ᶜ)] (fun s : ℂ ↦ s) := by
  set r₁ := nrRealPlaces F; set r₂ := nrComplexPlaces F; set d := Module.finrank ℚ F
  set A : ℝ := (absDiscr F : ℝ) / ((4 : ℝ) ^ r₂ * Real.pi ^ d)
  have hA_pos : 0 < A := div_pos (Nat.cast_pos.mpr (absDiscr_pos F)) (by positivity)
  let f₁ : ℂ → ℂ := fun s ↦ (A : ℂ) ^ (s / 2)
  let g₂ : ℂ → ℂ := fun s ↦ 2 * Gamma (s / 2 + 1)
  let g₃ : ℂ → ℂ := fun s ↦ Gamma (s + 1)
  let G : ℂ → ℂ := fun s ↦ f₁ s * g₂ s ^ r₁ * g₃ s ^ r₂
  have hf₁_eq : f₁ = fun s ↦ exp (((Real.log A : ℂ) / 2) * s) := funext fun s ↦ by
    dsimp [f₁]; rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hA_pos.ne'), ofReal_log hA_pos.le]
    congr 1; ring
  have hf₁_an : AnalyticAt ℂ f₁ 0 := hf₁_eq ▸ (analyticAt_const.mul analyticAt_id).cexp
  have hg₂_an : AnalyticAt ℂ g₂ 0 := analyticAt_const.mul <|
    analyticAt_Gamma_one.comp_of_eq ((analyticAt_id.div analyticAt_const two_ne_zero).add
      analyticAt_const) (by norm_num)
  have hg₃_an : AnalyticAt ℂ g₃ 0 :=
    analyticAt_Gamma_one.comp_of_eq (analyticAt_id.add analyticAt_const) (by norm_num)
  have hG_an : AnalyticAt ℂ G 0 := (hf₁_an.mul (hg₂_an.pow r₁)).mul (hg₃_an.pow r₂)
  have hf₁_d : HasDerivAt f₁ ((Real.log A : ℂ) / 2) 0 := by
    rw [hf₁_eq]; simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((Real.log A : ℂ) / 2)).cexp
  have hg₂_d : HasDerivAt g₂ (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    have h1 : HasDerivAt (fun s : ℂ ↦ s / 2 + 1) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).div_const 2).add_const (1 : ℂ)
    have hG1 : HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((0 : ℂ) / 2 + 1) := by
      rw [show (0 : ℂ) / 2 + 1 = 1 by norm_num]; exact hasDerivAt_Gamma_one
    exact ((HasDerivAt.comp (0 : ℂ) hG1 h1).const_mul (2 : ℂ)).congr_deriv (by ring)
  have hg₃_d : HasDerivAt g₃ (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    have h1 : HasDerivAt (fun s : ℂ ↦ s + 1) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ)
    have hG1 : HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((0 : ℂ) + 1) := by
      rw [zero_add]; exact hasDerivAt_Gamma_one
    exact (HasDerivAt.comp (0 : ℂ) hG1 h1).congr_deriv (mul_one _)
  set g₁_coeff : ℂ :=
    ((2 : ℂ) ^ r₁ / 2) * ((Real.log A : ℂ) - (d : ℂ) * (Real.eulerMascheroniConstant : ℂ))
  have hG_d : HasDerivAt G g₁_coeff 0 := by
    have hp₂ : HasDerivAt (g₂ ^ r₁)
        ((r₁ : ℂ) * (2 : ℂ) ^ r₁ / 2 * -(Real.eulerMascheroniConstant : ℂ)) 0 :=
      (hg₂_d.pow r₁).congr_deriv (by simp [g₂, Gamma_one, nat_mul_two_pow_pred])
    have hp₃ : HasDerivAt (g₃ ^ r₂) ((r₂ : ℂ) * -(Real.eulerMascheroniConstant : ℂ)) 0 :=
      (hg₃_d.pow r₂).congr_deriv (by simp [g₃, Gamma_one])
    refine ((hf₁_d.mul hp₂).mul hp₃).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, f₁, g₂, g₃, zero_div, zero_add, cpow_zero,
      Gamma_one, mul_one, one_pow]
    have hrank : (r₁ : ℂ) + 2 * (r₂ : ℂ) = (d : ℂ) := by
      exact_mod_cast card_add_two_mul_card_eq_rank F
    dsimp [g₁_coeff]
    linear_combination -((2 : ℂ) ^ r₁ / 2 * (Real.eulerMascheroniConstant : ℂ)) * hrank
  have hGO : (fun s : ℂ ↦ G s - ((2 : ℂ) ^ r₁ + g₁_coeff * s))
      =O[nhdsWithin 0 ({0}ᶜ)] (fun s : ℂ ↦ s ^ 2) :=
    (analyticAt_zero_sub_taylor_two_isBigO hG_an (by simp [G, f₁, g₂, g₃, Gamma_one])
      hG_d).mono nhdsWithin_le_nhds
  let Z : ℂ → ℂ := fun s ↦ dedekindZetaC F s / s ^ (r₁ + r₂ - 1)
  have hZ_bdd : Z =O[nhdsWithin 0 ({0}ᶜ)] (fun _ : ℂ ↦ (1 : ℂ)) :=
    (tendsto_dedekindZetaC_div_pow_zero F).norm.isBoundedUnder_le.isBigO_const one_ne_zero
  have hlin_bdd : (fun s : ℂ ↦ (2 : ℂ) ^ r₁ + g₁_coeff * s)
      =O[nhdsWithin 0 ({0}ᶜ)] (fun _ : ℂ ↦ (1 : ℂ)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.mono_left
      nhdsWithin_le_nhds).norm.isBoundedUnder_le.isBigO_const one_ne_zero
  have hmulO : (fun s : ℂ ↦ G s * Z s -
      ((2 : ℂ) ^ r₁ * (laurentLeadZero F : ℂ) + omegaZeroConst F * s))
      =O[nhdsWithin 0 ({0}ᶜ)] (fun s : ℂ ↦ s ^ 2) := by
    have ht1 : (fun s : ℂ ↦ (G s - ((2 : ℂ) ^ r₁ + g₁_coeff * s)) * Z s)
        =O[nhdsWithin 0 ({0}ᶜ)] (fun s : ℂ ↦ s ^ 2) := by
      simpa only [mul_one] using hGO.mul hZ_bdd
    have ht2 : (fun s : ℂ ↦ ((2 : ℂ) ^ r₁ + g₁_coeff * s) *
        (Z s - ((laurentLeadZero F : ℂ) + laurentSubleadZero F * s)))
        =O[nhdsWithin 0 ({0}ᶜ)] (fun s : ℂ ↦ s ^ 2) := by
      simpa only [one_mul] using hlin_bdd.mul (isBigO_dedekindZetaC_div_pow_sub_laurent_zero F)
    have ht3 := (isBigO_refl (fun s : ℂ ↦ s ^ 2) (nhdsWithin 0 ({0}ᶜ))).const_mul_left
      (g₁_coeff * laurentSubleadZero F)
    refine ((ht1.add ht2).add ht3).congr' (Eventually.of_forall fun s ↦ ?_) .rfl
    rw [omegaZeroConst_def]; dsimp [g₁_coeff, A, r₁, r₂, d]; ring
  have hev_prod : (fun s : ℂ ↦ s * completedZetaOmega F s) =ᶠ[nhdsWithin 0 ({0}ᶜ)]
      fun s ↦ G s * Z s := by
    have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ nhdsWithin (0 : ℂ) ({0}ᶜ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hball, self_mem_nhdsWithin] with s hs_ball (hs0 : s ≠ 0)
    have hnorm : ‖s‖ < 1 / 2 := by simpa using hs_ball
    have hsre : -1 / 2 < s.re := by linarith [neg_abs_le s.re, abs_re_le_norm s]
    rw [completedZetaOmega_eq_gamma_mul_zeta F hs0 (fun h ↦ by subst h; norm_num at hnorm)
      (fun n _ ↦ ne_neg_nat_of_neg_one_lt_re (div_ne_zero hs0 two_ne_zero)
        (by simp only [Complex.div_ofNat_re]; linarith) n)
      (fun n _ ↦ ne_neg_nat_of_neg_one_lt_re hs0 (by linarith) n)]
    have hg₂_eq : g₂ s = s * Gamma (s / 2) := by
      dsimp [g₂]; rw [Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)]; ring
    have hg₃_eq : g₃ s = s * Gamma s := Gamma_add_one s hs0
    have hpow : s ^ r₁ * s ^ r₂ = s * s ^ (r₁ + r₂ - 1) := by
      rw [← pow_add]; conv_lhs => rw [← Nat.sub_add_cancel (one_le_places F), pow_succ']
    have hZ_mul : s * s ^ (r₁ + r₂ - 1) * Z s = s * dedekindZetaC F s := by
      dsimp [Z]; rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hs0)]
    dsimp [G, f₁, A, r₁, r₂, d]; rw [hg₂_eq, hg₃_eq, mul_pow, mul_pow]
    linear_combination ((A : ℂ) ^ (s / 2) * Gamma (s / 2) ^ r₁ * Gamma s ^ r₂) *
      (hZ_mul.symm - Z s * hpow)
  have hmulO' : (fun s : ℂ ↦ s * completedZetaOmega F s -
      ((2 : ℂ) ^ r₁ * (laurentLeadZero F : ℂ) + omegaZeroConst F * s))
      =O[nhdsWithin 0 ({0}ᶜ)] (fun s : ℂ ↦ s ^ 2) :=
    hmulO.congr' (hev_prod.symm.mono fun _ hs ↦ by dsimp only at hs ⊢; rw [hs]) .rfl
  refine (hmulO'.mul (isBigO_refl (fun s : ℂ ↦ s⁻¹) (nhdsWithin 0 ({0}ᶜ)))).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs0 : s ≠ 0); field_simp [hs0]
  · filter_upwards [self_mem_nhdsWithin] with s (hs0 : s ≠ 0)
    rw [sq, mul_assoc, mul_inv_cancel₀ hs0, mul_one]

/-- Residue $\lim_{s \to 0} s\,\Omega_{\mathbb{F}}(s) = 2^{r_1} C_{\mathbb{F}}$ at $s = 0$. -/
theorem tendsto_mul_completedZetaOmega_zero :
    Tendsto (fun s : ℂ ↦ s * completedZetaOmega F s) (nhdsWithin 0 ({0}ᶜ))
      (nhds ((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ))) := by
  let h : ℂ → ℂ := fun s ↦ s * (((2 : ℂ)⁻¹) ^ nrComplexPlaces F * completedDedekindZeta₀ F s -
    ((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)) / (s - 1)) +
    (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)
  have hev : (fun s : ℂ ↦ s * completedZetaOmega F s) =ᶠ[nhdsWithin 0 ({0}ᶜ)] h := by
    filter_upwards [self_mem_nhdsWithin] with s (hs0 : s ≠ 0)
    dsimp [h]; rw [completedZetaOmega_eq_entire_add_poles]; field_simp [hs0]; ring
  have hcont : ContinuousAt h 0 :=
    (continuousAt_id.mul ((differentiable_completedDedekindZeta₀.continuous.continuousAt
      |>.const_mul _).sub (continuousAt_const.div
      (continuousAt_id.sub continuousAt_const) (by norm_num)))).add continuousAt_const
  exact Tendsto.congr' hev.symm (by simpa [h] using hcont.continuousWithinAt.tendsto)

/-- Residue $\lim_{s \to 1} (s - 1)\Omega_{\mathbb{F}}(s) = -2^{r_1} C_{\mathbb{F}}$
at $s = 1$. -/
theorem tendsto_sub_one_mul_completedZetaOmega_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * completedZetaOmega F s) (nhdsWithin 1 ({1}ᶜ))
      (nhds (-((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)))) := by
  have hmap : Tendsto (fun s : ℂ ↦ 1 - s) (nhdsWithin 1 ({1}ᶜ)) (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_iff.mpr <| Eventually.of_forall
      fun s hs ↦ mem_compl_singleton_iff.mpr
        (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hs).symm)⟩
    have hc : ContinuousAt (fun s : ℂ ↦ 1 - s) 1 :=
      (continuous_const.sub continuous_id).continuousAt
    simpa only [sub_self] using hc.continuousWithinAt.tendsto
  simpa only [Function.comp_def, completedZetaOmega_one_sub, neg_mul,
    show ∀ s : ℂ, -((1 - s) * completedZetaOmega F s) = (s - 1) * completedZetaOmega F s from
      fun _ ↦ by ring] using (tendsto_mul_completedZetaOmega_zero F).neg.comp hmap

/-- Exponential vertical-strip decay of $\Omega_{\mathbb{F}}(s)$ away from the real axis at any
rate $\delta < \pi [\mathbb{F} : \mathbb{Q}] / 4$. -/
theorem exists_norm_completedZetaOmega_le_exp_neg_mul {a b δ : ℝ}
    (hδ : δ < Real.pi * (Module.finrank ℚ F : ℝ) / 4) :
    ∃ C > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖completedZetaOmega F s‖ ≤ C * Real.exp (-δ * |s.im|) := by
  obtain ⟨C₀, hC₀_pos, hXi⟩ := exists_norm_dedekindXi_le_exp_neg_mul F hδ
  refine ⟨2 * ((2 : ℝ)⁻¹) ^ nrComplexPlaces F * C₀, by positivity, fun s hsa hsb hsim ↦ ?_⟩
  have hs0 : s ≠ 0 := fun h ↦ by subst h; norm_num at hsim
  have hs1 : s ≠ 1 := fun h ↦ by subst h; norm_num at hsim
  have hns : 1 ≤ ‖s‖ := hsim.trans (abs_im_le_norm s)
  have hns1 : 1 ≤ ‖s - 1‖ :=
    ((show |(s - 1).im| = |s.im| by simp) ▸ hsim).trans (abs_im_le_norm _)
  have hprod_ge : 1 ≤ ‖s * (s - 1)‖ := by rw [norm_mul]; nlinarith
  have hnorm_eq : ‖s * (s - 1)‖ * ‖completedZetaOmega F s‖ =
      2 * ((2 : ℝ)⁻¹) ^ nrComplexPlaces F * ‖dedekindXi F s‖ := by
    rw [← norm_mul, completedZetaOmega_eq_mul_dedekindXi F hs0 hs1, norm_mul, norm_mul,
      Complex.norm_two, norm_pow, norm_inv, Complex.norm_two]
  calc ‖completedZetaOmega F s‖
      ≤ ‖s * (s - 1)‖ * ‖completedZetaOmega F s‖ := le_mul_of_one_le_left (norm_nonneg _) hprod_ge
    _ = 2 * ((2 : ℝ)⁻¹) ^ nrComplexPlaces F * ‖dedekindXi F s‖ := hnorm_eq
    _ ≤ 2 * ((2 : ℝ)⁻¹) ^ nrComplexPlaces F * (C₀ * Real.exp (-δ * |s.im|)) :=
        mul_le_mul_of_nonneg_left (hXi s hsa hsb) (by positivity)
    _ = (2 * ((2 : ℝ)⁻¹) ^ nrComplexPlaces F * C₀) * Real.exp (-δ * |s.im|) := by ring

end LaurentAndDecay

@[simp]
theorem omegaZeroConst_rat :
    omegaZeroConst ℚ =
      (((Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 : ℝ) : ℂ) := by
  rw [omegaZeroConst_def, nrRealPlaces_rat, nrComplexPlaces_rat, Module.finrank_self,
    absDiscr_rat, laurentSubleadZero_rat, laurentLeadZero_rat]
  have hlog1 : Real.log ((1 : ℝ) / ((4 : ℝ) ^ 0 * Real.pi ^ 1)) = -Real.log Real.pi := by
    rw [pow_zero, one_mul, pow_one, one_div, Real.log_inv]
  have hlog4 : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by positivity) Real.pi_ne_zero,
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  simp only [Nat.cast_one, hlog1, hlog4, Real.log_mul two_ne_zero Real.pi_ne_zero]
  push_cast; ring

/-! ### Part 4: Generalized Divisor Functions $\sigma_z(n)$ and $\sigma_{\mathbb{F}, z}(n)$ -/

open scoped LSeries.notation

/-- Classical complex-exponent divisor function $\sigma_z(n) = \sum_{d \mid n} d^z$. -/
noncomputable def divisorSumC (z : ℂ) (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (d : ℂ) ^ z

theorem divisorSumC_def : divisorSumC = fun z (n : ℕ) ↦ ∑ d ∈ n.divisors, (d : ℂ) ^ z := by rfl

theorem divisorSumC_apply (z : ℂ) (n : ℕ) : divisorSumC z n = ∑ d ∈ n.divisors, (d : ℂ) ^ z := by
  rfl

@[simp]
theorem divisorSumC_zero_right (z : ℂ) : divisorSumC z 0 = 0 := by simp [divisorSumC_apply]

@[simp]
theorem divisorSumC_zero_left (n : ℕ) : divisorSumC 0 n = (n.divisors.card : ℂ) := by
  simp [divisorSumC_apply]

/-- At natural-number exponents $k \in \mathbb{N}$, $\sigma_k(n)$ coincides with
`ArithmeticFunction.sigma k n`. -/
@[simp]
theorem divisorSumC_natCast (k n : ℕ) :
    divisorSumC (k : ℂ) n = (ArithmeticFunction.sigma k n : ℂ) := by
  rw [divisorSumC_apply, ArithmeticFunction.sigma_apply, Nat.cast_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [cpow_natCast, Nat.cast_pow]

section FieldDivisorSum

variable (F : Type*) [Field F] [NumberField F]

/-- Generalized number-field divisor function
$\sigma_{\mathbb{F}, z}(n) = \sum_{d \mid n} a_{\mathbb{F}}(d) a_{\mathbb{F}}(n / d) d^z$. -/
noncomputable def fieldDivisorSum (z : ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, (dedekindZetaCoeff F d : ℂ) * (dedekindZetaCoeff F (n / d) : ℂ) * (d : ℂ) ^ z

theorem fieldDivisorSum_def :
    fieldDivisorSum F = fun z (n : ℕ) ↦ ∑ d ∈ n.divisors,
      (dedekindZetaCoeff F d : ℂ) * (dedekindZetaCoeff F (n / d) : ℂ) * (d : ℂ) ^ z := by rfl

theorem fieldDivisorSum_apply (z : ℂ) (n : ℕ) :
    fieldDivisorSum F z n = ∑ d ∈ n.divisors,
      (dedekindZetaCoeff F d : ℂ) * (dedekindZetaCoeff F (n / d) : ℂ) * (d : ℂ) ^ z := by rfl

@[simp]
theorem fieldDivisorSum_zero_right (z : ℂ) : fieldDivisorSum F z 0 = 0 := by
  simp [fieldDivisorSum_apply]

/-- Functional symmetry $\sigma_{\mathbb{F}, z}(n) = n^z \sigma_{\mathbb{F}, -z}(n)$ for
nonzero $n$. -/
theorem fieldDivisorSum_eq_cpow_mul_neg (z : ℂ) {n : ℕ} (hn : n ≠ 0) :
    fieldDivisorSum F z n = (n : ℂ) ^ z * fieldDivisorSum F (-z) n := by
  rw [fieldDivisorSum_apply, fieldDivisorSum_apply, Finset.mul_sum]
  refine Finset.sum_bij (fun d _ ↦ n / d)
    (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩)
    (fun d₁ hd₁ d₂ hd₂ h ↦ by
      rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁) hn, h,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂) hn])
    (fun b hb ↦ ⟨n / b,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hn⟩,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hn⟩) fun d hd ↦ ?_
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hq_ne : ((n / d : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  have hn_eq : (n : ℂ) = ((d : ℝ) : ℂ) * (((n / d : ℕ) : ℝ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hpow : (n : ℂ) ^ z * ((n / d : ℕ) : ℂ) ^ (-z) = (d : ℂ) ^ z := by
    rw [hn_eq, mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg (n / d))]
    simp only [ofReal_natCast]
    rw [mul_assoc, ← cpow_add _ _ hq_ne, add_neg_cancel, cpow_zero, mul_one]
  rw [Nat.div_div_self hdvd hn]
  linear_combination (dedekindZetaCoeff F d : ℂ) * (dedekindZetaCoeff F (n / d) : ℂ) * hpow.symm

private lemma exists_dedekindZetaCoeff_le_rpow (eps : ℝ) (heps : 0 < eps) :
    ∃ Ca > 0, ∀ k : ℕ, 1 ≤ k → (dedekindZetaCoeff F k : ℝ) ≤ Ca * (k : ℝ) ^ eps := by
  obtain ⟨C₁, hC₁_pos, ha_ev⟩ := (dedekindZetaCoeff_isBigO_rpow F heps).exists_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (isBigOWith_iff.mp ha_ev)
  have hS_nn : 0 ≤ ∑ j ∈ Finset.range N₀, (dedekindZetaCoeff F j : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  set Ca : ℝ := C₁ + ∑ j ∈ Finset.range N₀, (dedekindZetaCoeff F j : ℝ) + 1
  refine ⟨Ca, by linarith, fun k hk ↦ ?_⟩
  by_cases hkN : N₀ ≤ k
  · have h := hN₀ k hkN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
    exact h.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have hle : (dedekindZetaCoeff F k : ℝ) ≤ Ca := by
      have hsum : (dedekindZetaCoeff F k : ℝ) ≤
          ∑ j ∈ Finset.range N₀, (dedekindZetaCoeff F j : ℝ) :=
        Finset.single_le_sum (f := fun j ↦ (dedekindZetaCoeff F j : ℝ))
          (fun j _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
      linarith
    exact (hle.trans_eq (mul_one Ca).symm).trans
      (mul_le_mul_of_nonneg_left (Real.one_le_rpow (Nat.one_le_cast.mpr hk) heps.le)
        (by linarith))

/-- Sharp divisor bound $\sigma_{\mathbb{F}, z}(n) = O(n^{\max(\mathrm{Re}(z), 0) + \varepsilon})$
for arbitrary $z \in \mathbb{C}$ and $\varepsilon > 0$. -/
theorem fieldDivisorSum_isBigO_rpow_max (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ fieldDivisorSum F z n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (max z.re 0 + ε)) := by
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨Ca, hCa_pos, ha_all⟩ := exists_dedekindZetaCoeff_le_rpow F (ε / 3) hε3
  obtain ⟨Cd, _, hdiv⟩ := exists_pos_card_divisors_le_rpow hε3
  rw [isBigO_iff]; refine ⟨Cd * Ca ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), fieldDivisorSum_apply]
  set B : ℝ := Ca ^ 2 * ((n : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3) * (n : ℝ) ^ max z.re 0)
  have hterm : ∀ d ∈ n.divisors,
      ‖(dedekindZetaCoeff F d : ℂ) * (dedekindZetaCoeff F (n / d) : ℂ) * (d : ℂ) ^ z‖ ≤ B :=
    fun d hd ↦ by
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hd_le : d ≤ n := Nat.divisor_le hd
      have hdz : ‖(d : ℂ) ^ z‖ ≤ (n : ℝ) ^ max z.re 0 := by
        rw [← ofReal_natCast d, norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hd_pos)]
        rcases le_or_gt 0 z.re with hz | hz
        · rw [max_eq_left hz]
          exact Real.rpow_le_rpow (Nat.cast_nonneg d) (Nat.cast_le.mpr hd_le) hz
        · rw [max_eq_right hz.le, Real.rpow_zero]
          exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hd_pos) hz.le
      rw [norm_mul, norm_mul, norm_natCast, norm_natCast]
      have ha1 := (ha_all d hd_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg d) (Nat.cast_le.mpr hd_le) hε3.le) hCa_pos.le)
      have ha2 := (ha_all (n / d) (Nat.div_pos hd_le hd_pos)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.div_le_self n d)) hε3.le)
        hCa_pos.le)
      exact (mul_le_mul (mul_le_mul ha1 ha2 (Nat.cast_nonneg _) (by positivity)) hdz
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp [B]; ring)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (n.divisors.card : ℝ) * B ≤ (Cd * (n : ℝ) ^ (ε / 3)) * B :=
        mul_le_mul_of_nonneg_right (hdiv n) (by dsimp [B]; positivity)
    _ = Cd * Ca ^ 2 * ((n : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3) * (n : ℝ) ^ (ε / 3) *
          (n : ℝ) ^ max z.re 0) := by dsimp [B]; ring
    _ = Cd * Ca ^ 2 * (n : ℝ) ^ (max z.re 0 + ε) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; ring

/-- For $\mathrm{Re}(z) \ge 0$ and $\varepsilon > 0$,
$\sigma_{\mathbb{F}, z}(n) = O(n^{\mathrm{Re}(z) + \varepsilon})$. -/
theorem fieldDivisorSum_isBigO_rpow {z : ℂ} (hz : 0 ≤ z.re) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ fieldDivisorSum F z n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (z.re + ε)) := by
  simpa only [max_eq_left hz] using fieldDivisorSum_isBigO_rpow_max F z hε

private lemma convolution_eq_fieldDivisorSum (z : ℂ) :
    ((fun n : ℕ ↦ (dedekindZetaCoeff F n : ℂ) * (n : ℂ) ^ z) ⍟
      (fun n : ℕ ↦ (dedekindZetaCoeff F n : ℂ))) = fieldDivisorSum F z := by
  ext n; rcases eq_or_ne n 0 with rfl | _
  · simp
  · rw [congr_fun (LSeries.convolution_def _ _) n,
      Nat.sum_divisorsAntidiagonal (fun d q ↦
        (dedekindZetaCoeff F d : ℂ) * (d : ℂ) ^ z * (dedekindZetaCoeff F q : ℂ)),
      fieldDivisorSum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dedekindZetaC_eq_dedekindZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaC F s = dedekindZeta F s := by
  rw [dedekindZetaC_eq_dedekindZetaCont_of_ne F (fun h ↦ by subst h; norm_num at hs)
    (fun h ↦ by subst h; norm_num at hs), dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs]

/-- Dirichlet series evaluation $\sum_{n=1}^\infty \sigma_{\mathbb{F}, z}(n) / n^s =
\zeta_{\mathbb{F}}(s)\zeta_{\mathbb{F}}(s - z)$ on $\mathrm{Re}(s) > \max(1, 1 +
\mathrm{Re}(z))$. -/
theorem hasSum_fieldDivisorSum_div_cpow (z : ℂ) {s : ℂ} (hs1 : 1 < s.re) (hsz : 1 + z.re < s.re) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else fieldDivisorSum F z n / (n : ℂ) ^ s)
      (dedekindZetaC F s * dedekindZetaC F (s - z)) := by
  let g : ℕ → ℂ := fun n ↦ (dedekindZetaCoeff F n : ℂ)
  let f : ℕ → ℂ := fun n ↦ g n * (n : ℂ) ^ (-(-z))
  have hg_sum : LSeriesSummable g s := (LSeriesSummable_dedekindZetaCoeff_iff F).mpr hs1
  have hsz_re : 1 < (s - z).re := by simp only [sub_re]; linarith
  have hf_term : LSeries.term f s = LSeries.term g (s - z) := funext fun n ↦ by
    simpa only [sub_eq_add_neg] using
      TauCeti.LSeries.term_mul_natCast_cpow_neg (f := g) (z := -z) (s := s) n
  have hg_has : LSeriesHasSum g s (dedekindZetaC F s) := by
    rw [dedekindZetaC_eq_dedekindZeta_of_one_lt_re F hs1,
      dedekindZeta_eq_LSeries_dedekindZetaCoeff]
    exact hg_sum.LSeriesHasSum
  have hf_has : LSeriesHasSum f s (dedekindZetaC F (s - z)) := by
    rw [LSeriesHasSum, hf_term, dedekindZetaC_eq_dedekindZeta_of_one_lt_re F hsz_re,
      dedekindZeta_eq_LSeries_dedekindZetaCoeff]
    exact ((LSeriesSummable_dedekindZetaCoeff_iff F).mpr hsz_re).LSeriesHasSum
  have hconv : f ⍟ g = fieldDivisorSum F z := by
    simpa only [f, g, neg_neg] using convolution_eq_fieldDivisorSum F z
  have hres : LSeriesHasSum (fieldDivisorSum F z) s
      (dedekindZetaC F s * dedekindZetaC F (s - z)) := by
    rw [← hconv, mul_comm]; exact hf_has.convolution hg_has
  rwa [LSeriesHasSum, funext (LSeries.term_def (fieldDivisorSum F z) s)] at hres

/-- Absolute convergence of $\sum_{n=1}^\infty \sigma_{\mathbb{F}, z}(n) / n^s$ on
$\mathrm{Re}(s) > \max(1, 1 + \mathrm{Re}(z))$. -/
theorem summable_norm_fieldDivisorSum_div_cpow (z : ℂ) {s : ℂ} (hs1 : 1 < s.re)
    (hsz : 1 + z.re < s.re) :
    Summable (fun n : ℕ ↦ ‖if n = 0 then 0 else fieldDivisorSum F z n / (n : ℂ) ^ s‖) :=
  (hasSum_fieldDivisorSum_div_cpow F z hs1 hsz).summable.norm

/-- `LSeries` form of the Dirichlet series identity for $\sigma_{\mathbb{F}, z}$. -/
theorem LSeries_fieldDivisorSum (z : ℂ) {s : ℂ} (hs1 : 1 < s.re) (hsz : 1 + z.re < s.re) :
    LSeries (fieldDivisorSum F z) s = dedekindZetaC F s * dedekindZetaC F (s - z) := by
  have h : LSeriesHasSum (fieldDivisorSum F z) s
      (dedekindZetaC F s * dedekindZetaC F (s - z)) := by
    rw [LSeriesHasSum, funext (LSeries.term_def (fieldDivisorSum F z) s)]
    exact hasSum_fieldDivisorSum_div_cpow F z hs1 hsz
  exact h.LSeries_eq

end FieldDivisorSum

@[simp]
theorem fieldDivisorSum_rat (z : ℂ) (n : ℕ) :
    fieldDivisorSum ℚ z n = divisorSumC z n := by
  simp [fieldDivisorSum_apply, divisorSumC_apply, dedekindZetaCoeff_rat]

/-- Functional symmetry $\sigma_z(n) = n^z \sigma_{-z}(n)$ for $n \neq 0$. -/
theorem divisorSumC_eq_cpow_mul_neg (z : ℂ) {n : ℕ} (hn : n ≠ 0) :
    divisorSumC z n = (n : ℂ) ^ z * divisorSumC (-z) n := by
  simpa only [fieldDivisorSum_rat] using fieldDivisorSum_eq_cpow_mul_neg ℚ z hn

/-- Counterexample showing that $\sigma_{\mathbb{F}, z}(n) \ll n^{\mathrm{Re}(z) + \varepsilon}$
fails when $\mathrm{Re}(z) + \varepsilon < 0$. -/
theorem not_fieldDivisorSum_rat_isBigO_rpow {x ε : ℝ} (hxz : x + ε < 0) :
    ¬ ((fun n : ℕ ↦ fieldDivisorSum ℚ (x : ℂ) n) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (((x : ℂ)).re + ε))) := by
  intro hO; simp only [ofReal_re] at hO
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (x + ε)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < -(x + ε))).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ by simp
  have hzero := hO.trans_tendsto htend
  have hge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ‖fieldDivisorSum ℚ (x : ℂ) n‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [fieldDivisorSum_rat, divisorSumC_apply]
    have hnn : ∀ d ∈ n.divisors, (0 : ℝ) ≤ ((d : ℂ) ^ (x : ℂ)).re := fun d hd ↦ by
      rw [← ofReal_natCast d, ← ofReal_cpow (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)).le,
        ofReal_re]; positivity
    have hre_ge : (1 : ℝ) ≤ (∑ d ∈ n.divisors, (d : ℂ) ^ (x : ℂ)).re := by
      rw [re_sum]; exact (show (1 : ℝ) = (((1 : ℕ) : ℂ) ^ (x : ℂ)).re by simp).trans_le
        (Finset.single_le_sum hnn (Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩))
    exact hre_ge.trans ((le_abs_self _).trans (abs_re_le_norm _))
  have hlt1 : ∀ᶠ n : ℕ in atTop, ‖fieldDivisorSum ℚ (x : ℂ) n‖ < 1 :=
    (Metric.tendsto_nhds.mp hzero 1 zero_lt_one).mono fun n hn ↦ by simpa using hn
  obtain ⟨_, hn1, hn2⟩ := (hge1.and hlt1).exists; linarith

end Papers.arxiv_2608_07094
