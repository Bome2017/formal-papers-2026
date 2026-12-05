module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "The Domb Ap'ery-limit and a
   proof of the Ramanujan Machine conjecture Z2", arXiv:2604.06239,
   https://arxiv.org/abs/2604.06239. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaTransfer
public import Papers.arxiv_2604_06239.EichlerIntegral

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Local Singularity Analysis, Square-Root Branch Expansions, and Coefficient Transfer

Formalizes Section 4 of Alex Shvets's paper *"The Domb Apéry-limit and a proof of the Ramanujan
Machine conjecture Z2"* (`arXiv:2604.06239`) under standard Lean axioms:

1. **Regular singular point $z_0 = 1/16$ and indicial exponents $0, 1/2, 1$**: simple zero of the
   leading coefficient $z^2 (4z - 1)(16z - 1)$ at $z_0 = 1/16$, the indicial polynomial
   `dombIndicialPoly r = -6 r (2r - 1)(r - 1)`, the exact Frobenius identity for
   `dombOrdinaryOperator` applied to $(1 - 16z)^r$ at $z = (1 - \varepsilon)/16$, and the root
   characterization $r \in \{0, 1/2, 1\}$.
2. **Ramification at $\tau_*$ and local square-root expansions**: ramification expansion of
   $\xi(\tau) - 1/16$ at `dombTauStar`, construction of the holomorphic local branch $\psi(\tau)$
   of $(1 - 16\xi(\tau))^{1/2}$ and its analytic local inverse $\varphi$ mapping the right
   half-disk into `dombParamDomain`, the local expansions of `dombGenSeriesExt` and
   `dombCompanionGenSeriesExt` near $z_0 = 1/16$ with constants `dombAlpha0`, `dombAlpha1`,
   `dombBeta0`, `dombBeta1`, reality and uniqueness of those constants, and the fixed-point
   derivative ratio formula for `dombBeta1 / dombAlpha1`.
3. **Flajolet–Odlyzko transfer to coefficients**: unconditional asymptotic equivalences for
   `dombNumber` and `dombCompanion` (over both `ℂ` and `ℝ`) and the branching-coefficient limit
   $\lim_{n \to \infty} B_n / D_n = \beta_1 / \alpha_1$.

## Main declarations

- `deriv_dombLeadCoeff_one_div_sixteen`, `deriv_dombLeadCoeff_one_div_sixteen_ne_zero`,
  `dombIndicialPoly`, `dombIndicialPoly_def`, `dombIndicialPoly_apply`,
  `dombIndicialPoly_eq_zero_iff`, `dombOrdinaryOperator_frobenius`,
  `tendsto_dombOrdinaryOperator_frobenius`.
- `dombLambda`, `dombLambda_def`, `dombLambda_sq`, `dombLambda_ne_zero`,
  `isBigO_dombXi_sub_dombTauStar`,
  `dombAlpha0`, `dombAlpha0_def`, `dombAlpha1`, `dombAlpha1_def`, `dombAlpha1_eq`,
  `dombAlpha1_ne_zero`, `dombBeta0`, `dombBeta0_def`, `dombBeta1`, `dombBeta1_def`,
  `isBigO_dombGenSeriesExt_local`, `isBigO_dombCompanionGenSeriesExt_local`,
  `eq_dombAlpha_of_isBigO_local`, `eq_dombBeta_of_isBigO_local`,
  `dombAlpha0_im`, `dombAlpha1_im`, `dombBeta0_im`, `dombBeta1_im`,
  `dombBeta1_div_dombAlpha1`, `dombBeta1_div_dombAlpha1_eq_dombEichler_add`,
  `dombBeta1_div_dombAlpha1_eq_normalizedDeriv`.
- `isEquivalent_dombNumber`, `isEquivalent_dombNumber_real`,
  `tendsto_dombCompanion_div_dombNumber_eq_ratio`,
  `tendsto_dombCompanion_div_dombNumber_real_eq_ratio`,
  `dombBeta1_ne_zero`, `isEquivalent_dombCompanion`, `isEquivalent_dombCompanion_real`.

## Source correspondence

- `domb_apery_lim.tex`,
  `\eqref{eq:A-B-local}`, and `\eqref{eq:ramification}` (lines 464–491):
  `deriv_dombLeadCoeff_one_div_sixteen`, `deriv_dombLeadCoeff_one_div_sixteen_ne_zero`,
  `dombIndicialPoly`, `dombIndicialPoly_eq_zero_iff`, `dombOrdinaryOperator_frobenius`,
  `tendsto_dombOrdinaryOperator_frobenius`, `isBigO_dombXi_sub_dombTauStar`,
  `isBigO_dombGenSeriesExt_local`, `isBigO_dombCompanionGenSeriesExt_local`.
- `domb_apery_lim.tex`, `\label{lem:transfer}` and
  `\eqref{eq:limit-branching}` (lines 493–517):
  `isEquivalent_dombNumber`, `isEquivalent_dombNumber_real`, `isEquivalent_dombCompanion`,
  `isEquivalent_dombCompanion_real`, `tendsto_dombCompanion_div_dombNumber_eq_ratio`,
  `tendsto_dombCompanion_div_dombNumber_real_eq_ratio`.
- `domb_apery_lim.tex`, `\label{lem:derivative-ratio}` and
  `\eqref{eq:branch-derivative-ratio}` (lines 519–545, 738–746):
  `dombBeta1_div_dombAlpha1`, `dombBeta1_div_dombAlpha1_eq_dombEichler_add`,
  `dombBeta1_div_dombAlpha1_eq_normalizedDeriv`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2604_06239

open UpperHalfPlane hiding I
open Asymptotics Combinatorics.Analytic Complex Filter Metric Real Set Derivative
open scoped Asymptotics Manifold ModularForm Topology

/-! ### 1. Regular Singular Point $z_0 = 1/16$ and Indicial Exponents $0, 1/2, 1$ -/

section IndicialExponents

/-- The leading polynomial coefficient $z^2 (4z - 1)(16z - 1)$ of `dombOrdinaryOperator` vanishes
at the dominant singularity $z_0 = 1 / 16$. -/
theorem dombLeadCoeff_eval_one_div_sixteen :
    (1 / 16 : ℂ) ^ 2 * (4 * (1 / 16 : ℂ) - 1) * (16 * (1 / 16 : ℂ) - 1) = 0 := by
  norm_num

/-- Coordinate derivative of the leading coefficient $z^2 (4z - 1)(16z - 1)$ at $z_0 = 1 / 16$,
confirming that $z_0 = 1 / 16$ is a simple zero. -/
theorem deriv_dombLeadCoeff_one_div_sixteen :
    deriv (fun z : ℂ ↦ z ^ 2 * (4 * z - 1) * (16 * z - 1)) (1 / 16) = -3 / 64 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * (1 / 16 : ℂ)) (1 / 16) := by
    simpa using hasDerivAt_pow 2 (1 / 16 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ 4 * z - 1) 4 (1 / 16) := by
    simpa using ((hasDerivAt_id (1 / 16 : ℂ)).const_mul (4 : ℂ)).sub_const (1 : ℂ)
  have h3 : HasDerivAt (fun z : ℂ ↦ 16 * z - 1) 16 (1 / 16) := by
    simpa using ((hasDerivAt_id (1 / 16 : ℂ)).const_mul (16 : ℂ)).sub_const (1 : ℂ)
  rw [((h1.fun_mul h2).fun_mul h3).deriv]
  norm_num

/-- Nonvanishing of the derivative of $z^2 (4z - 1)(16z - 1)$ at $z_0 = 1 / 16$, showing that
$z_0 = 1 / 16$ is a regular singular point of `dombOrdinaryOperator`. -/
theorem deriv_dombLeadCoeff_one_div_sixteen_ne_zero :
    deriv (fun z : ℂ ↦ z ^ 2 * (4 * z - 1) * (16 * z - 1)) (1 / 16) ≠ 0 := by
  rw [deriv_dombLeadCoeff_one_div_sixteen]
  norm_num

/-- The indicial polynomial $-6 r (2r - 1)(r - 1)$ governing the Frobenius substitution
$y(z) = (1 - 16z)^r$ in `dombOrdinaryOperator` at $z_0 = 1 / 16$. -/
def dombIndicialPoly (r : ℂ) : ℂ :=
  -6 * r * (2 * r - 1) * (r - 1)

/-- Function-level unfolding of `dombIndicialPoly`. -/
theorem dombIndicialPoly_def :
    dombIndicialPoly = fun r : ℂ ↦ -6 * r * (2 * r - 1) * (r - 1) := by rfl

@[simp, grind =]
theorem dombIndicialPoly_apply (r : ℂ) :
    dombIndicialPoly r = -6 * r * (2 * r - 1) * (r - 1) := by rfl

/-- The roots of `dombIndicialPoly` are precisely the local exponents $0$, $1 / 2$, and $1$. -/
theorem dombIndicialPoly_eq_zero_iff (r : ℂ) :
    dombIndicialPoly r = 0 ↔ r = 0 ∨ r = 1 / 2 ∨ r = 1 := by
  rw [dombIndicialPoly_apply]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left (by norm_num))
      · exact Or.inr (Or.inl (by linear_combination h2 / 2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  · rintro (rfl | rfl | rfl) <;> norm_num

private lemma hasDerivAt_one_sub_sixteen_cpow (s : ℂ) {z : ℂ}
    (hz : 1 - 16 * z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ (1 - 16 * w) ^ s) (-16 * s * (1 - 16 * z) ^ (s - 1)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - 16 * w) (-16 : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (16 : ℂ)).const_sub (1 : ℂ)
  refine ((Complex.hasStrictDerivAt_cpow_const (c := s) hz).hasDerivAt.comp z hlin).congr_deriv ?_
  ring

private lemma iteratedDeriv_one_sub_sixteen_cpow (r : ℂ) {z : ℂ}
    (hz : 1 - 16 * z ∈ Complex.slitPlane) :
    deriv (fun w : ℂ ↦ (1 - 16 * w) ^ r) z = -16 * r * (1 - 16 * z) ^ (r - 1) ∧
      iteratedDeriv 2 (fun w : ℂ ↦ (1 - 16 * w) ^ r) z =
        256 * r * (r - 1) * (1 - 16 * z) ^ (r - 2) ∧
      iteratedDeriv 3 (fun w : ℂ ↦ (1 - 16 * w) ^ r) z =
        -4096 * r * (r - 1) * (r - 2) * (1 - 16 * z) ^ (r - 3) := by
  let U : Set ℂ := {w : ℂ | 1 - 16 * w ∈ Complex.slitPlane}
  have hU : IsOpen U :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub (continuous_const.mul continuous_id))
  have hd1_on : ∀ w ∈ U,
      deriv (fun ζ : ℂ ↦ (1 - 16 * ζ) ^ r) w = -16 * r * (1 - 16 * w) ^ (r - 1) :=
    fun _ hw ↦ (hasDerivAt_one_sub_sixteen_cpow r hw).deriv
  have hd2_on : ∀ w ∈ U,
      iteratedDeriv 2 (fun ζ : ℂ ↦ (1 - 16 * ζ) ^ r) w =
        256 * r * (r - 1) * (1 - 16 * w) ^ (r - 2) := fun w hw ↦ by
    have hev : deriv (fun ζ : ℂ ↦ (1 - 16 * ζ) ^ r) =ᶠ[𝓝 w]
        fun ζ : ℂ ↦ -16 * r * (1 - 16 * ζ) ^ (r - 1) :=
      Filter.eventually_of_mem (hU.mem_nhds hw) hd1_on
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hd := (hasDerivAt_one_sub_sixteen_cpow (r - 1) hw).const_mul (-16 * r)
    rw [hd.deriv, show r - 1 - 1 = r - 2 by ring]
    ring
  have hd3_at : iteratedDeriv 3 (fun ζ : ℂ ↦ (1 - 16 * ζ) ^ r) z =
      -4096 * r * (r - 1) * (r - 2) * (1 - 16 * z) ^ (r - 3) := by
    have hev : iteratedDeriv 2 (fun ζ : ℂ ↦ (1 - 16 * ζ) ^ r) =ᶠ[𝓝 z]
        fun ζ : ℂ ↦ 256 * r * (r - 1) * (1 - 16 * ζ) ^ (r - 2) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hd2_on
    rw [iteratedDeriv_succ (n := 2), hev.deriv_eq]
    have hd := (hasDerivAt_one_sub_sixteen_cpow (r - 2) hz).const_mul (256 * r * (r - 1))
    rw [hd.deriv, show r - 2 - 1 = r - 3 by ring]
    ring
  exact ⟨hd1_on z hz, hd2_on z hz, hd3_at⟩

/-- Exact Frobenius expansion of `dombOrdinaryOperator` applied to $z \mapsto (1 - 16z)^r$ at
$z = (1 - \varepsilon) / 16$ for $\varepsilon \in \mathrm{slitPlane}$, isolating
`dombIndicialPoly r` as the coefficient of $\varepsilon^{r - 2}$. -/
theorem dombOrdinaryOperator_frobenius {ε : ℂ} (hε : ε ∈ Complex.slitPlane) (r : ℂ) :
    dombOrdinaryOperator (fun z : ℂ ↦ (1 - 16 * z) ^ r) ((1 - ε) / 16) =
      (dombIndicialPoly r + 4 * r * (5 * r ^ 2 + 1) * ε -
        2 * r * (r + 1) * (2 * r + 1) * ε ^ 2 - 4 * (r + 1) ^ 3 * ε ^ 3) *
        ε ^ (r - 2) := by
  have hz_eq : 1 - 16 * ((1 - ε) / 16) = ε := by ring
  have hz_slit : 1 - 16 * ((1 - ε) / 16) ∈ Complex.slitPlane := by rwa [hz_eq]
  obtain ⟨hd1, hd2, hd3⟩ := iteratedDeriv_one_sub_sixteen_cpow r hz_slit
  have hε_ne : ε ≠ 0 := Complex.slitPlane_ne_zero hε
  have hp_r2 : ε ^ (r - 3) * ε = ε ^ (r - 2) := by
    rw [show r - 2 = (r - 3) + 1 by ring, Complex.cpow_add _ _ hε_ne, Complex.cpow_one]
  have hp_r1 : ε ^ (r - 1) = ε ^ (r - 2) * ε := by
    rw [show r - 1 = (r - 2) + 1 by ring, Complex.cpow_add _ _ hε_ne, Complex.cpow_one]
  have hp_r0 : ε ^ r = ε ^ (r - 2) * ε ^ 2 := by
    rw [show r = (r - 1) + 1 by ring, Complex.cpow_add _ _ hε_ne, Complex.cpow_one, hp_r1]
    ring
  rw [dombOrdinaryOperator_apply, hd1, hd2, hd3, hz_eq, hp_r1, hp_r0, dombIndicialPoly_apply]
  calc
    ((1 - ε) / 16) ^ 2 * (4 * ((1 - ε) / 16) - 1) * (16 * ((1 - ε) / 16) - 1) *
          (-4096 * r * (r - 1) * (r - 2) * ε ^ (r - 3)) +
        3 * ((1 - ε) / 16) * (128 * ((1 - ε) / 16) ^ 2 - 30 * ((1 - ε) / 16) + 1) *
          (256 * r * (r - 1) * ε ^ (r - 2)) +
        (448 * ((1 - ε) / 16) ^ 2 - 68 * ((1 - ε) / 16) + 1) *
          (-16 * r * (ε ^ (r - 2) * ε)) +
        4 * (16 * ((1 - ε) / 16) - 1) * (ε ^ (r - 2) * ε ^ 2)
      = -4 * r * (r - 1) * (r - 2) * (1 - ε) ^ 2 * (3 + ε) * (ε ^ (r - 3) * ε) +
          (6 * r * (r - 1) * (1 - ε) * (-3 + 7 * ε + 4 * ε ^ 2) -
            4 * r * (-6 + 3 * ε + 7 * ε ^ 2) * ε - 4 * ε ^ 3) * ε ^ (r - 2) := by ring
    _ = (-6 * r * (2 * r - 1) * (r - 1) + 4 * r * (5 * r ^ 2 + 1) * ε -
          2 * r * (r + 1) * (2 * r + 1) * ε ^ 2 - 4 * (r + 1) ^ 3 * ε ^ 3) * ε ^ (r - 2) := by
        rw [hp_r2]; ring

/-- Dividing the Frobenius action of `dombOrdinaryOperator` on $(1 - 16z)^r$ at
$z = (1 - \varepsilon) / 16$ by $\varepsilon^{r - 2}$ converges to `dombIndicialPoly r` as
$\varepsilon \to 0$ in `Complex.slitPlane`. -/
theorem tendsto_dombOrdinaryOperator_frobenius (r : ℂ) :
    Tendsto
      (fun ε : ℂ ↦
        dombOrdinaryOperator (fun z : ℂ ↦ (1 - 16 * z) ^ r) ((1 - ε) / 16) / ε ^ (r - 2))
      (𝓝[Complex.slitPlane] 0) (𝓝 (dombIndicialPoly r)) := by
  let P : ℂ → ℂ := fun ε ↦
    dombIndicialPoly r + 4 * r * (5 * r ^ 2 + 1) * ε -
      2 * r * (r + 1) * (2 * r + 1) * ε ^ 2 - 4 * (r + 1) ^ 3 * ε ^ 3
  have hP_cont : Continuous P := by fun_prop
  have hP0 : P 0 = dombIndicialPoly r := by simp [P]
  have htend : Tendsto P (𝓝[Complex.slitPlane] 0) (𝓝 (dombIndicialPoly r)) := by
    rw [← hP0]
    exact (hP_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_ne : ε ≠ 0 := Complex.slitPlane_ne_zero hε
  have hpow_ne : ε ^ (r - 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hε_ne]
    exact Complex.exp_ne_zero _
  rw [dombOrdinaryOperator_frobenius hε r, mul_div_cancel_right₀ _ hpow_ne]

end IndicialExponents

/-! ### 2. Ramification at $\tau_*$, Holomorphic Square-Root Branch, and Local Expansions -/

section LocalExpansions

private lemma sqrt3_sq_c : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma sqrt3_ne_zero_c : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

/-- Linear scaling factor $\lambda = -i \frac{\sqrt{3}\,\pi}{2} A(\tau_*)$ of the holomorphic
branch $\varepsilon(\tau)^{1/2} = \lambda (\tau - \tau_*) + O((\tau - \tau_*)^2)$ at
`dombTauStar`. -/
def dombLambda : ℂ :=
  -Complex.I * ((Real.sqrt 3 * Real.pi / 2 : ℝ) : ℂ) * dombA dombTauStar

/-- Unfolding identity for `dombLambda`. -/
theorem dombLambda_def :
    dombLambda = -Complex.I * ((Real.sqrt 3 * Real.pi / 2 : ℝ) : ℂ) * dombA dombTauStar := by
  rfl

/-- Square identity $\lambda^2 = -\frac{3\pi^2}{4} A(\tau_*)^2$. -/
theorem dombLambda_sq :
    dombLambda ^ 2 = -(3 * (Real.pi : ℂ) ^ 2 / 4) * dombA dombTauStar ^ 2 := by
  rw [dombLambda_def]
  push_cast
  ring_nf
  rw [Complex.I_sq, sqrt3_sq_c]
  ring

/-- Relation $\lambda^2 = -8 \xi''(\tau_*)$ between `dombLambda` and the second derivative of
$\xi$ at `dombTauStar`. -/
theorem dombLambda_sq_eq_neg_eight_mul_iteratedDeriv_dombXi :
    dombLambda ^ 2 = -8 * iteratedDeriv 2 (dombXi ∘ ofComplex) (dombTauStar : ℂ) := by
  rw [dombLambda_sq, iteratedDeriv_two_dombXi_dombTauStar]
  ring

/-- Nonvanishing of `dombLambda`. -/
theorem dombLambda_ne_zero : dombLambda ≠ 0 := by
  rw [dombLambda_def]
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_)
    (dombA_ne_zero dombTauStar)
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Constant term $\alpha_0 = A(\tau_*)$ in the local expansion of $\mathcal{A}(z)$ at
$z_0 = 1 / 16$. -/
def dombAlpha0 : ℂ :=
  dombA dombTauStar

/-- Unfolding identity for `dombAlpha0`. -/
theorem dombAlpha0_def : dombAlpha0 = dombA dombTauStar := by rfl

/-- Square-root coefficient $\alpha_1 = A'(\tau_*) / \lambda$ in the local expansion of
$\mathcal{A}(z)$ at $z_0 = 1 / 16$. -/
def dombAlpha1 : ℂ :=
  deriv (dombA ∘ ofComplex) (dombTauStar : ℂ) / dombLambda

/-- Unfolding identity for `dombAlpha1`. -/
theorem dombAlpha1_def :
    dombAlpha1 = deriv (dombA ∘ ofComplex) (dombTauStar : ℂ) / dombLambda := by rfl

/-- Constant term $\beta_0 = A(\tau_*) E(\tau_*)$ in the local expansion of $\mathcal{B}(z)$ at
$z_0 = 1 / 16$. -/
def dombBeta0 : ℂ :=
  dombA dombTauStar * dombEichler dombTauStar

/-- Unfolding identity for `dombBeta0`. -/
theorem dombBeta0_def : dombBeta0 = dombA dombTauStar * dombEichler dombTauStar := by rfl

/-- Square-root coefficient $\beta_1 = (A E)'(\tau_*) / \lambda$ in the local expansion of
$\mathcal{B}(z)$ at $z_0 = 1 / 16$. -/
def dombBeta1 : ℂ :=
  deriv ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) (dombTauStar : ℂ) / dombLambda

/-- Unfolding identity for `dombBeta1`. -/
theorem dombBeta1_def :
    dombBeta1 =
      deriv ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) (dombTauStar : ℂ) / dombLambda := by
  rfl

/-- Explicit evaluation $\alpha_1 = -4 / \pi$. -/
theorem dombAlpha1_eq : dombAlpha1 = -(4 / (Real.pi : ℂ)) := by
  rw [dombAlpha1_def, deriv_dombA_dombTauStar, dombLambda_def]
  have hA : dombA dombTauStar ≠ 0 := dombA_ne_zero dombTauStar
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [Complex.I_ne_zero, sqrt3_ne_zero_c, hpi, hA]
  norm_num

/-- Nonvanishing $\alpha_1 \ne 0$. -/
theorem dombAlpha1_ne_zero : dombAlpha1 ≠ 0 := by
  rw [dombAlpha1_eq]
  exact neg_ne_zero.mpr (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- `dombAlpha0` is real (`dombAlpha0.im = 0`). -/
@[simp]
theorem dombAlpha0_im : dombAlpha0.im = 0 := by
  rw [dombAlpha0_def]
  exact dombA_dombTauStar_im

/-- `dombAlpha0` has strictly positive real part. -/
theorem dombAlpha0_re_pos : 0 < dombAlpha0.re := by
  rw [dombAlpha0_def]
  exact dombA_dombTauStar_re_pos

/-- `dombAlpha1` is real (`dombAlpha1.im = 0`). -/
@[simp]
theorem dombAlpha1_im : dombAlpha1.im = 0 := by
  rw [dombAlpha1_eq]
  have h : -(4 / (Real.pi : ℂ)) = ((-4 / Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.ofReal_im]

/-- Real part of `dombAlpha1`: $\mathrm{Re}\,\alpha_1 = -4 / \pi$. -/
theorem dombAlpha1_re : dombAlpha1.re = -4 / Real.pi := by
  rw [dombAlpha1_eq]
  have h : -(4 / (Real.pi : ℂ)) = ((-4 / Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.ofReal_re]

/-- Ratio identity expressing $\beta_1 / \alpha_1$ as the ratio of coordinate derivatives of
$A(\tau) E(\tau)$ and $A(\tau)$ at `dombTauStar`. -/
theorem dombBeta1_div_dombAlpha1 :
    dombBeta1 / dombAlpha1 =
      deriv ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) (dombTauStar : ℂ) /
        deriv (dombA ∘ ofComplex) (dombTauStar : ℂ) := by
  rw [dombBeta1_def, dombAlpha1_def, div_div_div_cancel_right₀ dombLambda_ne_zero]

/-- Product-rule expansion $\frac{\beta_1}{\alpha_1} = E(\tau_*) + \frac{E'(\tau_*)}{2i\sqrt{3}}$
at `dombTauStar`. -/
theorem dombBeta1_div_dombAlpha1_eq_dombEichler_add :
    dombBeta1 / dombAlpha1 =
      dombEichler dombTauStar +
        deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ) /
          (2 * Complex.I * Real.sqrt 3) := by
  have hA_diff : HasDerivAt (dombA ∘ ofComplex)
      (deriv (dombA ∘ ofComplex) (dombTauStar : ℂ)) (dombTauStar : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_dombA dombTauStar)).hasDerivAt
  have hE_diff : HasDerivAt (dombEichler ∘ ofComplex)
      (deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ)) (dombTauStar : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (dombEichler_mdifferentiable dombTauStar)).hasDerivAt
  have hprod : deriv ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) (dombTauStar : ℂ) =
      deriv (dombA ∘ ofComplex) (dombTauStar : ℂ) * dombEichler dombTauStar +
        dombA dombTauStar * deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ) := by
    have hd := (hA_diff.fun_mul hE_diff).deriv
    have hfun : (fun x : ℂ ↦ (dombA ∘ ofComplex) x * (dombEichler ∘ ofComplex) x) =
        ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) := rfl
    rw [← hfun, hd]
    simp only [Function.comp_apply, ofComplex_apply]
  have hA_ne : dombA dombTauStar ≠ 0 := dombA_ne_zero dombTauStar
  rw [dombBeta1_div_dombAlpha1, hprod, deriv_dombA_dombTauStar]
  field_simp [Complex.I_ne_zero, sqrt3_ne_zero_c, hA_ne]

/-- Normalized-derivative form $\frac{\beta_1}{\alpha_1} = E(\tau_*) + \frac{\pi}{\sqrt{3}}
(DE)(\tau_*)$ at `dombTauStar`. -/
theorem dombBeta1_div_dombAlpha1_eq_normalizedDeriv :
    dombBeta1 / dombAlpha1 =
      dombEichler dombTauStar +
        ((Real.pi / Real.sqrt 3 : ℝ) : ℂ) * D dombEichler dombTauStar := by
  rw [dombBeta1_div_dombAlpha1_eq_dombEichler_add, normalizedDerivOfComplex]
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  push_cast
  field_simp [h2piI, sqrt3_ne_zero_c, Complex.I_ne_zero]

private lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [sq, ← Complex.cpow_add _ _ hw, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]

private lemma cpow_half_re_pos {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (w ^ (1 / 2 : ℂ)).re := by
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have harg_ne_pi : Complex.arg w ≠ Real.pi := by
    intro hpi
    obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp hpi
    rcases Complex.mem_slitPlane_iff.mp hw with hpos | hne
    · linarith
    · exact hne him
  have harg_lt : Complex.arg w < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) harg_ne_pi
  have harg_gt : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
  have hcos_pos : 0 < Real.cos (Complex.arg w / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
  have him_eq : (Complex.log w * (1 / 2 : ℂ)).im = Complex.arg w / 2 := by
    rw [← Complex.re_add_im (Complex.log w), Complex.log_re, Complex.log_im]
    simp [Complex.mul_im]
    ring
  rw [him_eq]
  exact mul_pos (Real.exp_pos _) hcos_pos

private lemma one_sub_sq_div_sixteen_mem_dombSlitDisc {u : ℂ} (hu_norm : ‖u‖ < 1)
    (hu_re : 0 < u.re) : (1 - u ^ 2) / 16 ∈ dombSlitDisc := by
  rw [mem_dombSlitDisc_iff, show 16 * ((1 - u ^ 2) / 16) = 1 - u ^ 2 by ring,
    Combinatorics.Analytic.mem_deltaDomain_iff_re_lt_cos_mul_norm le_rfl Real.pi_pos,
    Real.cos_zero, one_mul, show 1 - u ^ 2 - 1 = -u ^ 2 by ring, norm_neg]
  refine ⟨?_, ?_⟩
  · have htr := norm_sub_le (1 : ℂ) (u ^ 2)
    rw [norm_one, norm_pow] at htr
    have hsq : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
    linarith
  · have hle : (-u ^ 2).re ≤ ‖u ^ 2‖ := by
      have h1 := Complex.re_le_norm (-u ^ 2)
      rwa [norm_neg] at h1
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hre_nn : 0 ≤ (-u ^ 2).re := by rw [heq]; exact norm_nonneg _
    have hnorm_sq : ‖u ^ 2‖ ^ 2 = (-u ^ 2).re ^ 2 + (-u ^ 2).im ^ 2 := by
      rw [← norm_neg (u ^ 2), Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    have him0 : (-u ^ 2).im = 0 := by
      have hsq_eq : (-u ^ 2).re ^ 2 = ‖u ^ 2‖ ^ 2 := by rw [heq]
      nlinarith [sq_nonneg (-u ^ 2).im]
    have him_prod : 2 * u.re * u.im = 0 := by
      have h : (-u ^ 2).im = -(2 * u.re * u.im) := by simp [sq, Complex.mul_im]; ring
      linarith
    have hu_im0 : u.im = 0 := by
      rcases mul_eq_zero.mp him_prod with h2re | him
      · exfalso; linarith
      · exact him
    have hre_val : (-u ^ 2).re = -u.re ^ 2 := by
      simp [sq, Complex.mul_re, hu_im0]
    nlinarith [sq_pos_of_pos hu_re]

private lemma dslope_two_taylor_zero {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    ∃ R₂ : ℂ → ℂ, AnalyticAt ℂ R₂ 0 ∧
      ∀ u : ℂ, G u - G 0 - deriv G 0 * u = u ^ 2 * R₂ u := by
  let R₁ : ℂ → ℂ := dslope G 0
  have hR₁_an : AnalyticAt ℂ R₁ 0 := hG.dslope 0
  let R₂ : ℂ → ℂ := dslope R₁ 0
  have hR₂_an : AnalyticAt ℂ R₂ 0 := hR₁_an.dslope 0
  refine ⟨R₂, hR₂_an, fun u ↦ ?_⟩
  have h1 : u * R₁ u = G u - G 0 := by
    simpa [smul_eq_mul] using sub_smul_dslope G 0 u
  have h2 : u * R₂ u = R₁ u - deriv G 0 := by
    simpa [R₁, dslope_same, smul_eq_mul] using sub_smul_dslope R₁ 0 u
  calc
    G u - G 0 - deriv G 0 * u = u * R₁ u - deriv G 0 * u := by rw [h1]
    _ = u * (R₁ u - deriv G 0) := by ring
    _ = u * (u * R₂ u) := by rw [h2]
    _ = u ^ 2 * R₂ u := by ring

private lemma dslope_two_vanishing_at {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hf0 : f z₀ = 0) (hdf0 : deriv f z₀ = 0) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q z₀ ∧ Q z₀ = iteratedDeriv 2 f z₀ / 2 ∧
      ∀ w : ℂ, f w = (w - z₀) ^ 2 * Q w := by
  let Q₁ : ℂ → ℂ := dslope f z₀
  have hQ₁_an : AnalyticAt ℂ Q₁ z₀ := hf.dslope z₀
  have hQ₁_z0 : Q₁ z₀ = 0 := by simp [Q₁, dslope_same, hdf0]
  let Q : ℂ → ℂ := dslope Q₁ z₀
  have hQ_an : AnalyticAt ℂ Q z₀ := hQ₁_an.dslope z₀
  have hfw : ∀ w : ℂ, f w = (w - z₀) ^ 2 * Q w := fun w ↦ by
    have h1 : (w - z₀) * Q₁ w = f w := by
      simpa [Q₁, smul_eq_mul] using sub_smul_dslope_of_zero hf0 w
    have h2 : (w - z₀) * Q w = Q₁ w := by
      simpa [Q, smul_eq_mul] using sub_smul_dslope_of_zero hQ₁_z0 w
    rw [← h1, ← h2]
    ring
  have hdf_ev : deriv f =ᶠ[𝓝 z₀] fun w ↦ 2 * (w - z₀) * Q w + (w - z₀) ^ 2 * deriv Q w := by
    filter_upwards [hQ_an.eventually_analyticAt] with w hw
    have hf_eq : f = fun u ↦ (u - z₀) ^ 2 * Q u := funext hfw
    rw [hf_eq]
    have hpow : HasDerivAt (fun u : ℂ ↦ (u - z₀) ^ 2) (2 * (w - z₀)) w := by
      refine (((hasDerivAt_id w).sub_const z₀).fun_pow 2).congr_deriv ?_
      dsimp only [id]; ring
    exact (hpow.fun_mul hw.differentiableAt.hasDerivAt).deriv
  have hd2 : iteratedDeriv 2 f z₀ = 2 * Q z₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdf_ev.deriv_eq]
    have hlin1 : HasDerivAt (fun w : ℂ ↦ 2 * (w - z₀)) 2 z₀ := by
      refine (((hasDerivAt_id z₀).sub_const z₀).const_mul (2 : ℂ)).congr_deriv ?_
      ring
    have hlin2 : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ 2) 0 z₀ := by
      refine (((hasDerivAt_id z₀).sub_const z₀).fun_pow 2).congr_deriv ?_
      dsimp only [id]; ring
    have hterm1 := hlin1.fun_mul hQ_an.differentiableAt.hasDerivAt
    have hterm2 := hlin2.fun_mul hQ_an.deriv.differentiableAt.hasDerivAt
    have hsum : HasDerivAt (fun w : ℂ ↦ 2 * (w - z₀) * Q w + (w - z₀) ^ 2 * deriv Q w)
        (2 * Q z₀) z₀ := by
      refine (hterm1.fun_add hterm2).congr_deriv ?_
      ring
    exact hsum.deriv
  exact ⟨Q, hQ_an, by rw [hd2]; ring, hfw⟩

/-- Ramification expansion of $\xi$ at `dombTauStar`:
$\xi(\tau) - \frac{1}{16} = \frac{3\pi^2}{64} A(\tau_*)^2 (\tau - \tau_*)^2 +
O((\tau - \tau_*)^3)$. -/
theorem isBigO_dombXi_sub_dombTauStar :
    (fun w : ℂ ↦ (dombXi ∘ ofComplex) w - 1 / 16 -
      (3 * (Real.pi : ℂ) ^ 2 / 64 * dombA dombTauStar ^ 2) * (w - (dombTauStar : ℂ)) ^ 2)
      =O[𝓝 (dombTauStar : ℂ)] (fun w : ℂ ↦ (w - (dombTauStar : ℂ)) ^ 3) := by
  let z₀ : ℂ := (dombTauStar : ℂ)
  let c16 : ℂ → ℂ := fun _ ↦ (1 / 16 : ℂ)
  let g : ℂ → ℂ := (dombXi ∘ ofComplex) - c16
  have hxi_an : AnalyticAt ℂ (dombXi ∘ ofComplex) z₀ :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex mdifferentiable_dombXi dombTauStar.im_pos
  have hg_an : AnalyticAt ℂ g z₀ := hxi_an.sub analyticAt_const
  have hg0 : g z₀ = 0 := by
    change (dombXi ∘ ofComplex) z₀ - 1 / 16 = 0
    dsimp only [z₀]
    rw [Function.comp_apply, ofComplex_apply, dombXi_dombTauStar, sub_self]
  have hdg0 : deriv g z₀ = 0 := by
    have hd : HasDerivAt g (deriv (dombXi ∘ ofComplex) z₀) z₀ :=
      hxi_an.differentiableAt.hasDerivAt.sub_const (1 / 16 : ℂ)
    rw [hd.deriv]
    exact deriv_dombXi_dombTauStar
  have hd2g : iteratedDeriv 2 g z₀ = (3 * (Real.pi : ℂ) ^ 2 / 32) * dombA dombTauStar ^ 2 := by
    have hc0 : iteratedDeriv 2 c16 z₀ = 0 := by dsimp only [c16]; rw [iteratedDeriv_const]; simp
    rw [show g = (dombXi ∘ ofComplex) - c16 from rfl,
      iteratedDeriv_sub hxi_an.contDiffAt analyticAt_const.contDiffAt, hc0, sub_zero]
    exact iteratedDeriv_two_dombXi_dombTauStar
  obtain ⟨Q, hQ_an, hQ_z0, hgw⟩ := dslope_two_vanishing_at hg_an hg0 hdg0
  let R₃ : ℂ → ℂ := dslope Q z₀
  have hR₃_cont : ContinuousAt R₃ z₀ := (hQ_an.dslope z₀).continuousAt
  have hQ_val : Q z₀ = 3 * (Real.pi : ℂ) ^ 2 / 64 * dombA dombTauStar ^ 2 := by
    rw [hQ_z0, hd2g]; ring
  have hid : ∀ w : ℂ, g w - (3 * (Real.pi : ℂ) ^ 2 / 64 * dombA dombTauStar ^ 2) *
      (w - z₀) ^ 2 = (w - z₀) ^ 3 * R₃ w := fun w ↦ by
    have hsub : (w - z₀) * R₃ w = Q w - Q z₀ := by
      simpa [R₃, smul_eq_mul] using sub_smul_dslope Q z₀ w
    rw [hgw w, ← hQ_val]
    linear_combination (w - z₀) ^ 2 * hsub.symm
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.eventually_nhds_iff.mp
    (hR₃_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖R₃ z₀‖)))
  refine Asymptotics.IsBigO.of_bound (‖R₃ z₀‖ + 1) ?_
  filter_upwards [Metric.ball_mem_nhds z₀ hδ_pos] with w hw
  have hr : ‖R₃ w‖ ≤ ‖R₃ z₀‖ + 1 := (hδ_bd (Metric.mem_ball.mp hw)).le
  have hgw_def : (dombXi ∘ ofComplex) w - 1 / 16 = g w := rfl
  rw [hgw_def, show (dombTauStar : ℂ) = z₀ from rfl, hid w, norm_mul, mul_comm ‖(w - z₀) ^ 3‖]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

private lemma exists_local_inverse_dombXi :
    ∃ (φ : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      AnalyticAt ℂ φ 0 ∧
      φ 0 = (dombTauStar : ℂ) ∧
      HasDerivAt φ dombLambda⁻¹ 0 ∧
      (∀ u : ℂ, ‖u‖ < δ → 0 < u.re →
        dombGenSeriesExt ((1 - u ^ 2) / 16) = (dombA ∘ ofComplex) (φ u) ∧
          dombCompanionGenSeriesExt ((1 - u ^ 2) / 16) =
            ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) (φ u)) := by
  let z₀ : ℂ := (dombTauStar : ℂ)
  let f : ℂ → ℂ := fun w ↦ 1 - 16 * (dombXi ∘ ofComplex) w
  have hxi_an : AnalyticAt ℂ (dombXi ∘ ofComplex) z₀ :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex mdifferentiable_dombXi dombTauStar.im_pos
  have hf_an : AnalyticAt ℂ f z₀ := analyticAt_const.sub (analyticAt_const.mul hxi_an)
  have hf0 : f z₀ = 0 := by
    dsimp only [f, z₀]
    rw [Function.comp_apply, ofComplex_apply, dombXi_dombTauStar]
    norm_num
  have hdf0 : deriv f z₀ = 0 := by
    have hd : HasDerivAt f (-16 * deriv (dombXi ∘ ofComplex) z₀) z₀ := by
      refine ((hxi_an.differentiableAt.hasDerivAt.const_mul (16 : ℂ)).const_sub
        (1 : ℂ)).congr_deriv ?_
      ring
    rw [hd.deriv, show z₀ = (dombTauStar : ℂ) from rfl, deriv_dombXi_dombTauStar, mul_zero]
  have hd2f : iteratedDeriv 2 f z₀ = 2 * dombLambda ^ 2 := by
    let c1 : ℂ → ℂ := fun _ ↦ (1 : ℂ)
    let f16 : ℂ → ℂ := fun w ↦ (16 : ℂ) * (dombXi ∘ ofComplex) w
    have hf16_an : AnalyticAt ℂ f16 z₀ := analyticAt_const.mul hxi_an
    have hc1_0 : iteratedDeriv 2 c1 z₀ = 0 := by dsimp only [c1]; rw [iteratedDeriv_const]; simp
    have hf_eq : f = c1 - f16 := rfl
    rw [hf_eq, iteratedDeriv_sub analyticAt_const.contDiffAt hf16_an.contDiffAt, hc1_0]
    dsimp only [f16]
    rw [iteratedDeriv_const_mul_field]
    dsimp only [z₀]
    rw [dombLambda_sq_eq_neg_eight_mul_iteratedDeriv_dombXi]
    ring
  obtain ⟨Q, hQ_an, hQ_z0, hfw⟩ := dslope_two_vanishing_at hf_an hf0 hdf0
  have hQ_lam : Q z₀ = dombLambda ^ 2 := by rw [hQ_z0, hd2f]; ring
  let q : ℂ → ℂ := fun w ↦ Q w / dombLambda ^ 2
  have hq_an : AnalyticAt ℂ q z₀ :=
    hQ_an.div analyticAt_const (pow_ne_zero 2 dombLambda_ne_zero)
  have hq_z0 : q z₀ = 1 := by
    dsimp only [q]; rw [hQ_lam, div_self (pow_ne_zero 2 dombLambda_ne_zero)]
  obtain ⟨rQ, hrQ_pos, hq_ball⟩ := hq_an.exists_ball_analyticOnNhd
  have hq_slit_ev : ∀ᶠ w in 𝓝 z₀, q w ∈ Complex.slitPlane := by
    refine hq_an.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [hq_z0, Complex.mem_slitPlane_iff]
    exact Or.inl zero_lt_one
  have him_ev : ∀ᶠ w in 𝓝 z₀, 0 < w.im :=
    isOpen_upperHalfPlaneSet.mem_nhds dombTauStar.im_pos
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := Metric.eventually_nhds_iff.mp (hq_slit_ev.and him_ev)
  let r₀ : ℝ := min rQ r₁
  have hr₀_pos : 0 < r₀ := lt_min hrQ_pos hr₁_pos
  let s : ℂ → ℂ := fun w ↦ (q w) ^ (1 / 2 : ℂ)
  have hs_diff : DifferentiableOn ℂ s (Metric.ball z₀ r₀) :=
    (hq_ball.differentiableOn.mono (Metric.ball_subset_ball (min_le_left _ _))).cpow_const
      fun w hw ↦ (hr₁_prop (Metric.mem_ball.mp
        (Metric.ball_subset_ball (min_le_right _ _) hw))).1
  have hs_an_ball : AnalyticOnNhd ℂ s (Metric.ball z₀ r₀) :=
    hs_diff.analyticOnNhd Metric.isOpen_ball
  have hs_z0 : s z₀ = 1 := by simp [s, hq_z0]
  let ψ : ℂ → ℂ := fun w ↦ dombLambda * (w - z₀) * s w
  have hψ_an_ball : AnalyticOnNhd ℂ ψ (Metric.ball z₀ r₀) := fun w hw ↦
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul (hs_an_ball w hw)
  have hψ_an : AnalyticAt ℂ ψ z₀ := hψ_an_ball z₀ (Metric.mem_ball_self hr₀_pos)
  have hψ_z0 : ψ z₀ = 0 := by simp [ψ]
  have hψ_sq : ∀ w ∈ Metric.ball z₀ r₀, ψ w ^ 2 = f w := fun w hw ↦ by
    have hq_slit : q w ∈ Complex.slitPlane :=
      (hr₁_prop (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hw))).1
    have hs2 : s w ^ 2 = Q w / dombLambda ^ 2 :=
      cpow_half_sq (Complex.slitPlane_ne_zero hq_slit)
    have hlam : dombLambda ≠ 0 := dombLambda_ne_zero
    calc
      ψ w ^ 2 = dombLambda ^ 2 * (w - z₀) ^ 2 * s w ^ 2 := by dsimp only [ψ]; ring
      _ = dombLambda ^ 2 * (w - z₀) ^ 2 * (Q w / dombLambda ^ 2) := by rw [hs2]
      _ = (w - z₀) ^ 2 * Q w := by field_simp [hlam]
      _ = f w := (hfw w).symm
  have hψ_deriv : HasDerivAt ψ dombLambda z₀ := by
    have h1 : HasDerivAt (fun w : ℂ ↦ dombLambda * (w - z₀)) dombLambda z₀ := by
      refine (((hasDerivAt_id z₀).sub_const z₀).const_mul dombLambda).congr_deriv ?_
      ring
    have h2 : HasDerivAt s (deriv s z₀) z₀ :=
      (hs_an_ball z₀ (Metric.mem_ball_self hr₀_pos)).differentiableAt.hasDerivAt
    refine (h1.fun_mul h2).congr_deriv ?_
    rw [hs_z0]; simp
  have hψ_strict : HasStrictDerivAt ψ dombLambda z₀ :=
    (hψ_an.contDiffAt (n := 1)).hasStrictDerivAt hψ_deriv one_ne_zero
  have hψ_eq := hψ_strict.hasStrictFDerivAt_equiv dombLambda_ne_zero
  let H := hψ_eq.toOpenPartialHomeomorph ψ
  let φ : ℂ → ℂ := hψ_strict.localInverse ψ dombLambda z₀ dombLambda_ne_zero
  have hφ_eq_H : φ = H.symm := rfl
  have h0_tgt : (0 : ℂ) ∈ H.target := by
    simpa [H, hψ_z0] using hψ_eq.image_mem_toOpenPartialHomeomorph_target
  have hφ_0 : φ 0 = z₀ := by
    simpa [φ, hψ_z0] using hψ_eq.localInverse_apply_image
  obtain ⟨r₂, hr₂_pos, hψ_dne⟩ := Metric.eventually_nhds_iff.mp
    (hψ_an.deriv.continuousAt.eventually_ne (by rw [hψ_deriv.deriv]; exact dombLambda_ne_zero))
  have hφ_tend : Tendsto φ (𝓝 0) (𝓝 z₀) := by
    convert (H.continuousAt_symm h0_tgt).tendsto using 2
    exact hφ_0.symm
  have hψφ_ev : ∀ᶠ u in 𝓝 (0 : ℂ), ψ (φ u) = u := by
    simpa [φ, hψ_z0] using hψ_strict.eventually_right_inverse dombLambda_ne_zero
  have hφψ_ev : ∀ᶠ w in 𝓝 z₀, φ (ψ w) = w :=
    hψ_strict.eventually_left_inverse dombLambda_ne_zero
  have h1_ev : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ H.target := H.open_target.mem_nhds h0_tgt
  have h2_ev : ∀ᶠ u in 𝓝 (0 : ℂ), φ u ∈ Metric.ball z₀ (min r₀ r₂) :=
    hφ_tend (Metric.ball_mem_nhds z₀ (lt_min hr₀_pos hr₂_pos))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := Metric.eventually_nhds_iff.mp (h1_ev.and (h2_ev.and hψφ_ev))
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hφ_diff_ball : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) δ) := fun u hu ↦ by
    have hmem := hδ₀_prop (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hu))
    have hφ_r0 : φ u ∈ Metric.ball z₀ r₀ := Metric.ball_subset_ball (min_le_left _ _) hmem.2.1
    have hψ_at : HasDerivAt ψ (deriv ψ (φ u)) (φ u) :=
      (hψ_an_ball _ hφ_r0).differentiableAt.hasDerivAt
    have hd_ne : deriv ψ (φ u) ≠ 0 :=
      hψ_dne (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hmem.2.1))
    rw [hφ_eq_H]
    exact (H.hasDerivAt_symm hmem.1 hd_ne hψ_at).differentiableAt.differentiableWithinAt
  have hφ_an_ball : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) δ) :=
    hφ_diff_ball.analyticOnNhd Metric.isOpen_ball
  have hφ_an : AnalyticAt ℂ φ 0 := hφ_an_ball 0 (Metric.mem_ball_self hδ_pos)
  have hφ_deriv0 : HasDerivAt φ dombLambda⁻¹ 0 := by
    have hφ_at := hφ_an.differentiableAt.hasDerivAt
    have hψ_at0 : HasDerivAt ψ dombLambda (φ 0) := by rwa [hφ_0]
    have hcomp := (hψ_at0.comp 0 hφ_at).deriv
    rw [(show (ψ ∘ φ) =ᶠ[𝓝 (0 : ℂ)] id from hψφ_ev).deriv_eq, deriv_id] at hcomp
    have hd_eq : deriv φ 0 = dombLambda⁻¹ :=
      mul_left_cancel₀ dombLambda_ne_zero
        (by rw [mul_inv_cancel₀ dombLambda_ne_zero]; exact hcomp.symm)
    rwa [← hd_eq]
  have hφ_xi : ∀ u : ℂ, ‖u‖ < δ → 0 < (φ u).im ∧
      (dombXi ∘ ofComplex) (φ u) = (1 - u ^ 2) / 16 := fun u hu ↦ by
    have hu_ball : u ∈ Metric.ball (0 : ℂ) δ := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    have hmem := hδ₀_prop (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hu_ball))
    have hφ_r0 : φ u ∈ Metric.ball z₀ r₀ := Metric.ball_subset_ball (min_le_left _ _) hmem.2.1
    have hφ_r1 : φ u ∈ Metric.ball z₀ r₁ := Metric.ball_subset_ball (min_le_right _ _) hφ_r0
    have him : 0 < (φ u).im := (hr₁_prop (Metric.mem_ball.mp hφ_r1)).2
    have hsq := hψ_sq (φ u) hφ_r0
    rw [hmem.2.2] at hsq
    exact ⟨him, by dsimp only [f] at hsq; linear_combination hsq / 16⟩
  refine ⟨φ, δ, hδ_pos, hδ_le1, hφ_an, hφ_0, hφ_deriv0, ?_⟩
  let Upos : Set ℂ := Metric.ball (0 : ℂ) δ ∩ {u : ℂ | 0 < u.re}
  have hUpos_open : IsOpen Upos :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hUpos_conv : Convex ℝ Upos :=
    (convex_ball (0 : ℂ) δ).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap)
  let ΦH : ℂ → ℍ := fun u ↦ ofComplex (φ u)
  have hΦH_cont : ContinuousOn ΦH Upos := fun u hu ↦ by
    have him : 0 < (φ u).im := (hφ_xi u (by simpa [dist_zero_right] using hu.1)).1
    have hof_cont : ContinuousAt ofComplex (φ u) :=
      (UpperHalfPlane.mdifferentiableAt_ofComplex him).continuousAt
    have hφ_cont : ContinuousAt φ u := (hφ_an_ball u hu.1).continuousAt
    exact (hof_cont.comp hφ_cont).continuousWithinAt
  let γ : ℝ → ℂ := fun t ↦ 1 / 2 + Complex.I * (t : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ)
  have hγ1 : γ 1 = z₀ := by simp [γ, z₀, coe_dombTauStar]
  have hγ_deriv : HasDerivAt γ (Complex.I / ((2 * Real.sqrt 3 : ℝ) : ℂ)) 1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 1 := (hasDerivAt_id (1 : ℝ)).ofReal_comp
    have h2 := ((h1.const_mul (Complex.I / ((2 * Real.sqrt 3 : ℝ) : ℂ))).const_add (1 / 2 : ℂ))
    refine (h2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    dsimp only [γ]; ring
  have hψγ_deriv : HasDerivAt (fun t : ℝ ↦ ψ (γ t))
      ((Real.pi / 4 : ℝ) * dombA dombTauStar) 1 := by
    have hcomp := (by rwa [← hγ1] at hψ_deriv : HasDerivAt ψ dombLambda (γ 1)).scomp 1 hγ_deriv
    refine hcomp.congr_deriv ?_
    rw [smul_eq_mul, dombLambda_def]
    push_cast
    field_simp [sqrt3_ne_zero_c, Complex.I_ne_zero]
    ring_nf; rw [Complex.I_sq]; ring
  have hre_deriv : HasDerivAt (fun t : ℝ ↦ (ψ (γ t)).re)
      ((Real.pi / 4) * (dombA dombTauStar).re) 1 := by
    have hc := (Complex.reCLM.hasFDerivAt.comp 1 hψγ_deriv.hasFDerivAt).hasDerivAt
    refine hc.congr_deriv ?_
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hd_pos : 0 < (Real.pi / 4) * (dombA dombTauStar).re :=
    mul_pos (div_pos Real.pi_pos (by norm_num)) dombA_dombTauStar_re_pos
  have hsl : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ • ((ψ (γ (1 + h))).re - (ψ (γ 1)).re) :=
    hre_deriv.tendsto_slope_zero_right (Ioi_mem_nhds hd_pos)
  have hγ_cont : ContinuousAt (fun h : ℝ ↦ γ (1 + h)) 0 := by
    have hc : Continuous (fun h : ℝ ↦ γ (1 + h)) := by dsimp only [γ]; fun_prop
    exact hc.continuousAt
  have hγ0_eq : (fun h : ℝ ↦ γ (1 + h)) 0 = z₀ := by simpa using hγ1
  have hγ_tend : Tendsto (fun h : ℝ ↦ γ (1 + h)) (𝓝 0) (𝓝 z₀) := by
    convert hγ_cont.tendsto using 2
    exact hγ0_eq.symm
  have hφψ_γ : ∀ᶠ h : ℝ in 𝓝 0, φ (ψ (γ (1 + h))) = γ (1 + h) :=
    hγ_tend.eventually hφψ_ev
  have hnorm_γ : ∀ᶠ h : ℝ in 𝓝 0, ‖ψ (γ (1 + h))‖ < δ := by
    have hψ_tend : Tendsto (fun h : ℝ ↦ ‖ψ (γ (1 + h))‖) (𝓝 0) (𝓝 0) := by
      have ht1 : Tendsto ψ (𝓝 z₀) (𝓝 0) := by
        simpa [hψ_z0] using hψ_an.continuousAt.tendsto
      simpa using (ht1.comp hγ_tend).norm
    exact hψ_tend.eventually (Iio_mem_nhds hδ_pos)
  have hself : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hall_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧
      0 < h⁻¹ • ((ψ (γ (1 + h))).re - (ψ (γ 1)).re) ∧
      φ (ψ (γ (1 + h))) = γ (1 + h) ∧ ‖ψ (γ (1 + h))‖ < δ :=
    hself.and (hsl.and (nhdsWithin_le_nhds (hφψ_γ.and hnorm_γ)))
  obtain ⟨h₀, hh₀_pos, hh₀_re, hh₀_inv, hh₀_norm⟩ := hall_ev.exists
  rw [hγ1, hψ_z0, Complex.zero_re, sub_zero, smul_eq_mul] at hh₀_re
  have hu₀_re : 0 < (ψ (γ (1 + h₀))).re :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hh₀_pos)).mp hh₀_re
  let u₀ : ℂ := ψ (γ (1 + h₀))
  have hu₀_mem : u₀ ∈ Upos :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hh₀_norm, hu₀_re⟩
  have hγ_geod : γ (1 + h₀) = (dombGeodesic (1 + h₀) (by positivity) : ℂ) := by
    simp [γ, coe_dombGeodesic]
  have hΦH_u0 : ΦH u₀ = dombGeodesic (1 + h₀) (by positivity) := by
    change ofComplex (φ (ψ (γ (1 + h₀)))) = _
    rw [hh₀_inv, hγ_geod]
    exact ofComplex_apply (dombGeodesic (1 + h₀) (by positivity))
  have hu0_param : ΦH u₀ ∈ dombParamDomain := by
    rw [hΦH_u0]
    exact dombGeodesic_mem_dombParamDomain (by linarith)
  have hΦH_cont_u0 : ContinuousAt ΦH u₀ :=
    (hΦH_cont u₀ hu₀_mem).continuousAt (hUpos_open.mem_nhds hu₀_mem)
  have hUpos_ev : ∀ᶠ u in 𝓝 u₀, u ∈ Upos := hUpos_open.mem_nhds hu₀_mem
  have hparam_nhds : ∀ᶠ u in 𝓝 u₀, u ∈ Upos ∧ ΦH u ∈ dombParamDomain :=
    hUpos_ev.and (hΦH_cont_u0.eventually (isOpen_dombParamDomain.mem_nhds hu0_param))
  let q16 : ℂ → ℂ := fun u ↦ (1 - u ^ 2) / 16
  have hquad_an : AnalyticOnNhd ℂ q16 Upos := fun _ _ ↦
    (analyticAt_const.sub (analyticAt_id.pow 2)).div analyticAt_const (by norm_num)
  have hquad_mem : ∀ u ∈ Upos, q16 u ∈ dombSlitDisc := fun u hu ↦
    one_sub_sq_div_sixteen_mem_dombSlitDisc
      ((by simpa [Metric.mem_ball, dist_zero_right] using hu.1 : ‖u‖ < δ).trans_le hδ_le1) hu.2
  have hLHS1_an : AnalyticOnNhd ℂ (fun u : ℂ ↦ dombGenSeriesExt (q16 u)) Upos := fun u hu ↦
    (analyticOnNhd_dombGenSeriesExt_dombSlitDisc _ (hquad_mem u hu)).comp (hquad_an u hu)
  have hLHS2_an : AnalyticOnNhd ℂ (fun u : ℂ ↦ dombCompanionGenSeriesExt (q16 u)) Upos :=
    fun u hu ↦
      (analyticOnNhd_dombCompanionGenSeriesExt_dombSlitDisc _ (hquad_mem u hu)).comp
        (hquad_an u hu)
  have hRHS1_an : AnalyticOnNhd ℂ (fun u : ℂ ↦ (dombA ∘ ofComplex) (φ u)) Upos := fun u hu ↦ by
    have him := (hφ_xi u (by simpa [Metric.mem_ball, dist_zero_right] using hu.1)).1
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex mdifferentiable_dombA him).comp
      (hφ_an_ball u hu.1)
  have hRHS2_an : AnalyticOnNhd ℂ
      (fun u : ℂ ↦ ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) (φ u)) Upos := fun u hu ↦ by
    have him := (hφ_xi u (by simpa [Metric.mem_ball, dist_zero_right] using hu.1)).1
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (mdifferentiable_dombA.mul dombEichler_mdifferentiable) him).comp (hφ_an_ball u hu.1)
  have hev1 : (fun u : ℂ ↦ dombGenSeriesExt ((1 - u ^ 2) / 16)) =ᶠ[𝓝 u₀]
      fun u : ℂ ↦ (dombA ∘ ofComplex) (φ u) := by
    filter_upwards [hparam_nhds] with u ⟨hu_in, hu_dom⟩
    have hxi_u := (hφ_xi u (by simpa [Metric.mem_ball, dist_zero_right] using hu_in.1)).2
    rw [← hxi_u]
    exact dombA_eq_dombGenSeriesExt hu_dom
  have hev2 : (fun u : ℂ ↦ dombCompanionGenSeriesExt ((1 - u ^ 2) / 16)) =ᶠ[𝓝 u₀]
      fun u : ℂ ↦ ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) (φ u) := by
    filter_upwards [hparam_nhds] with u ⟨hu_in, hu_dom⟩
    have hxi_u := (hφ_xi u (by simpa [Metric.mem_ball, dist_zero_right] using hu_in.1)).2
    rw [← hxi_u]
    exact dombA_mul_dombEichler_eq_dombCompanionGenSeriesExt hu_dom
  intro u hu_norm hu_re
  have hu_mem : u ∈ Upos :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hu_norm, hu_re⟩
  exact ⟨hLHS1_an.eqOn_of_preconnected_of_eventuallyEq hRHS1_an hUpos_conv.isPreconnected
      hu₀_mem hev1 hu_mem,
    hLHS2_an.eqOn_of_preconnected_of_eventuallyEq hRHS2_an hUpos_conv.isPreconnected
      hu₀_mem hev2 hu_mem⟩

private lemma isBigO_local_of_analytic_pullback {F G : ℂ → ℂ} {c₀ c₁ : ℂ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hG_an : AnalyticAt ℂ G 0) (hG0 : G 0 = c₀) (hdG0 : deriv G 0 = c₁)
    (hident : ∀ u : ℂ, ‖u‖ < δ → 0 < u.re → F ((1 - u ^ 2) / 16) = G u) :
    (fun z : ℂ ↦ F z - c₀ - c₁ * (1 - 16 * z) ^ (1 / 2 : ℂ))
      =O[𝓝[dombSlitDisc] (1 / 16 : ℂ)] (fun z : ℂ ↦ 1 - 16 * z) := by
  obtain ⟨R₂, hR₂_an, hG_taylor⟩ := dslope_two_taylor_zero hG_an
  obtain ⟨rR, hrR_pos, hrR_bd⟩ := Metric.eventually_nhds_iff.mp
    (hR₂_an.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖R₂ 0‖)))
  let ρ : ℝ := min δ rR
  have hρ_pos : 0 < ρ := lt_min hδ_pos hrR_pos
  refine Asymptotics.IsBigO.of_bound (‖R₂ 0‖ + 1) ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 / 16 : ℂ)
    (by positivity : 0 < ρ ^ 2 / 16)), self_mem_nhdsWithin] with z hz_ball hz_dom
  have h16_slit : 1 - 16 * z ∈ Complex.slitPlane :=
    Combinatorics.Analytic.one_sub_mem_slitPlane_of_mem_deltaDomain le_rfl
      (mem_dombSlitDisc_iff.mp hz_dom)
  let u : ℂ := (1 - 16 * z) ^ (1 / 2 : ℂ)
  have hu_sq : u ^ 2 = 1 - 16 * z := cpow_half_sq (Complex.slitPlane_ne_zero h16_slit)
  have hu_norm_lt : ‖u‖ < ρ := by
    have hz_dist : ‖z - 1 / 16‖ < ρ ^ 2 / 16 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    have hnorm_sq : ‖u‖ ^ 2 < ρ ^ 2 := by
      rw [← norm_pow, hu_sq, show 1 - 16 * z = -16 * (z - 1 / 16) by ring, norm_mul]
      have h16n : ‖(-16 : ℂ)‖ = 16 := by norm_num
      rw [h16n]; linarith
    nlinarith [norm_nonneg u]
  have hu_re : 0 < u.re := cpow_half_re_pos h16_slit
  have hu_δ : ‖u‖ < δ := hu_norm_lt.trans_le (min_le_left _ _)
  have hu_rR : ‖u‖ < rR := hu_norm_lt.trans_le (min_le_right _ _)
  have hval : F z = G u := by
    have hid := hident u hu_δ hu_re
    have hz_eq : (1 - u ^ 2) / 16 = z := by rw [hu_sq]; ring
    rwa [hz_eq] at hid
  have hr : ‖R₂ u‖ ≤ ‖R₂ 0‖ + 1 := (hrR_bd (by simpa [dist_zero_right] using hu_rR)).le
  rw [hval, ← hG0, ← hdG0, show (1 - 16 * z) ^ (1 / 2 : ℂ) = u from rfl, hG_taylor u,
    hu_sq, norm_mul, mul_comm ‖1 - 16 * z‖]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

/-- Local expansion of `dombGenSeriesExt` near the dominant singularity $z_0 = 1 / 16$:
$\mathcal{A}_{\mathrm{ext}}(z) = \alpha_0 + \alpha_1 (1 - 16z)^{1/2} + O(1 - 16z)$ on
`dombSlitDisc`. -/
theorem isBigO_dombGenSeriesExt_local :
    (fun z : ℂ ↦ dombGenSeriesExt z - dombAlpha0 - dombAlpha1 * (1 - 16 * z) ^ (1 / 2 : ℂ))
      =O[𝓝[dombSlitDisc] (1 / 16 : ℂ)] (fun z : ℂ ↦ 1 - 16 * z) := by
  obtain ⟨φ, δ, hδ_pos, _, hφ_an, hφ_0, hφ_deriv0, hφ_ident⟩ := exists_local_inverse_dombXi
  have hA_an : AnalyticAt ℂ (dombA ∘ ofComplex) (φ 0) := by
    rw [hφ_0]
    exact TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex mdifferentiable_dombA
      dombTauStar.im_pos
  refine isBigO_local_of_analytic_pullback (G := (dombA ∘ ofComplex) ∘ φ) hδ_pos
    (hA_an.comp hφ_an) ?_ ?_ (fun u hu hre ↦ (hφ_ident u hu hre).1)
  · simp [Function.comp_apply, hφ_0, dombAlpha0_def]
  · rw [(hA_an.differentiableAt.hasDerivAt.comp 0 hφ_deriv0).deriv, hφ_0, dombAlpha1_def,
      div_eq_mul_inv]

/-- Local expansion of `dombCompanionGenSeriesExt` near the dominant singularity $z_0 = 1 / 16$:
$\mathcal{B}_{\mathrm{ext}}(z) = \beta_0 + \beta_1 (1 - 16z)^{1/2} + O(1 - 16z)$ on
`dombSlitDisc`. -/
theorem isBigO_dombCompanionGenSeriesExt_local :
    (fun z : ℂ ↦ dombCompanionGenSeriesExt z - dombBeta0 -
        dombBeta1 * (1 - 16 * z) ^ (1 / 2 : ℂ))
      =O[𝓝[dombSlitDisc] (1 / 16 : ℂ)] (fun z : ℂ ↦ 1 - 16 * z) := by
  obtain ⟨φ, δ, hδ_pos, _, hφ_an, hφ_0, hφ_deriv0, hφ_ident⟩ := exists_local_inverse_dombXi
  have hAE_an : AnalyticAt ℂ ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) (φ 0) := by
    rw [hφ_0]
    exact TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (mdifferentiable_dombA.mul dombEichler_mdifferentiable) dombTauStar.im_pos
  refine isBigO_local_of_analytic_pullback
    (G := ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) ∘ φ) hδ_pos
    (hAE_an.comp hφ_an) ?_ ?_ (fun u hu hre ↦ (hφ_ident u hu hre).2)
  · simp [Function.comp_apply, hφ_0, dombBeta0_def]
  · rw [(hAE_an.differentiableAt.hasDerivAt.comp 0 hφ_deriv0).deriv, hφ_0, dombBeta1_def,
      div_eq_mul_inv]

private lemma eq_zero_of_linear_isBigO_local {c₀ c₁ : ℂ}
    (hO : (fun z : ℂ ↦ c₀ + c₁ * (1 - 16 * z) ^ (1 / 2 : ℂ))
      =O[𝓝[dombSlitDisc] (1 / 16 : ℂ)] (fun z : ℂ ↦ 1 - 16 * z)) :
    c₀ = 0 ∧ c₁ = 0 := by
  let z_of : ℝ → ℂ := fun t ↦ ((1 - t ^ 2) / 16 : ℂ)
  have hz_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, z_of t ∈ dombSlitDisc := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht0 ht1
    have ht0' : 0 < t := ht0
    have ht1' : t < 1 := ht1
    refine ball_one_div_sixteen_subset_dombSlitDisc ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hcast : z_of t = (((1 - t ^ 2) / 16 : ℝ) : ℂ) := by push_cast; ring
    have hpos : 0 < (1 - t ^ 2) / 16 := by nlinarith
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    nlinarith
  have hz_tend : Tendsto z_of (𝓝[>] 0) (𝓝[dombSlitDisc] (1 / 16 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hz_mem⟩
    have hc : Continuous z_of := by dsimp only [z_of]; fun_prop
    have h0 : z_of 0 = (1 / 16 : ℂ) := by simp [z_of]
    rw [← h0]
    exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨K, _, hK_ev⟩ := (hO.comp_tendsto hz_tend).exists_nonneg
  have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ‖c₀ + c₁ * (t : ℂ)‖ ≤ K * t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hK_ev.bound] with t ht0 hKt
    have ht0' : 0 < t := ht0
    refine ⟨ht0', ?_⟩
    have h16 : 1 - 16 * z_of t = ((t ^ 2 : ℝ) : ℂ) := by dsimp only [z_of]; push_cast; ring
    have hsqrt : ((t ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (t : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (sq_nonneg t)]
      norm_cast
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ht0'.le]
    have hn : ‖((t ^ 2 : ℝ) : ℂ)‖ = t ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
    dsimp only [Function.comp_apply] at hKt
    rwa [h16, hsqrt, hn] at hKt
  have hc0 : c₀ = 0 := by
    have hlim1 : Tendsto (fun t : ℝ ↦ ‖c₀ + c₁ * (t : ℂ)‖) (𝓝[>] 0) (𝓝 ‖c₀‖) := by
      have hc : Continuous (fun t : ℝ ↦ ‖c₀ + c₁ * (t : ℂ)‖) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun t : ℝ ↦ K * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ K * t ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hle : ‖c₀‖ ≤ 0 := le_of_tendsto_of_tendsto hlim1 hlim2 (hbd.mono fun _ h ↦ h.2)
    exact norm_le_zero_iff.mp hle
  subst hc0
  refine ⟨rfl, ?_⟩
  have hbd1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖c₁‖ ≤ K * t := by
    filter_upwards [hbd] with t ⟨ht0, ht_le⟩
    rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le] at ht_le
    nlinarith
  have hlimK : Tendsto (fun t : ℝ ↦ K * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ K * t) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hle1 : ‖c₁‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlimK hbd1
  exact norm_le_zero_iff.mp hle1

/-- Uniqueness of the local expansion coefficients $(\alpha_0, \alpha_1)$ of `dombGenSeriesExt`
at $z_0 = 1 / 16$. -/
theorem eq_dombAlpha_of_isBigO_local {a₀ a₁ : ℂ}
    (hO : (fun z : ℂ ↦ dombGenSeriesExt z - a₀ - a₁ * (1 - 16 * z) ^ (1 / 2 : ℂ))
      =O[𝓝[dombSlitDisc] (1 / 16 : ℂ)] (fun z : ℂ ↦ 1 - 16 * z)) :
    a₀ = dombAlpha0 ∧ a₁ = dombAlpha1 := by
  have hdiff : (fun z : ℂ ↦ (a₀ - dombAlpha0) + (a₁ - dombAlpha1) * (1 - 16 * z) ^ (1 / 2 : ℂ))
      =O[𝓝[dombSlitDisc] (1 / 16 : ℂ)] (fun z : ℂ ↦ 1 - 16 * z) :=
    (isBigO_dombGenSeriesExt_local.sub hO).congr_left fun z ↦ by ring
  obtain ⟨h0, h1⟩ := eq_zero_of_linear_isBigO_local hdiff
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩

/-- Uniqueness of the local expansion coefficients $(\beta_0, \beta_1)$ of
`dombCompanionGenSeriesExt` at $z_0 = 1 / 16$. -/
theorem eq_dombBeta_of_isBigO_local {b₀ b₁ : ℂ}
    (hO : (fun z : ℂ ↦ dombCompanionGenSeriesExt z - b₀ - b₁ * (1 - 16 * z) ^ (1 / 2 : ℂ))
      =O[𝓝[dombSlitDisc] (1 / 16 : ℂ)] (fun z : ℂ ↦ 1 - 16 * z)) :
    b₀ = dombBeta0 ∧ b₁ = dombBeta1 := by
  have hdiff : (fun z : ℂ ↦ (b₀ - dombBeta0) + (b₁ - dombBeta1) * (1 - 16 * z) ^ (1 / 2 : ℂ))
      =O[𝓝[dombSlitDisc] (1 / 16 : ℂ)] (fun z : ℂ ↦ 1 - 16 * z) :=
    (isBigO_dombCompanionGenSeriesExt_local.sub hO).congr_left fun z ↦ by ring
  obtain ⟨h0, h1⟩ := eq_zero_of_linear_isBigO_local hdiff
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩

private lemma dombCompanionGenSeries_ofReal_im {x : ℝ} (hx : |x| < 1 / 16) :
    (dombCompanionGenSeries (x : ℂ)).im = 0 := by
  have hball : (x : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 16) := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hx
  have hsum := Complex.imCLM.hasSum (hasSum_dombCompanionGenSeries hball)
  have hzero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
  refine hsum.unique (hzero.congr_fun fun n ↦ ?_)
  simp only [Complex.imCLM_apply]
  have hcast : (dombCompanion n : ℂ) * (x : ℂ) ^ n =
      (((dombCompanion n : ℝ) * x ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_im]

private lemma dombBeta_im_zero_pair : dombBeta0.im = 0 ∧ dombBeta1.im = 0 := by
  let z_of : ℝ → ℂ := fun t ↦ (((1 - t ^ 2) / 16 : ℝ) : ℂ)
  have hz_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, z_of t ∈ dombSlitDisc := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht0 ht1
    have ht0' : 0 < t := ht0
    have ht1' : t < 1 := ht1
    refine ball_one_div_sixteen_subset_dombSlitDisc ?_
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [z_of]
    rw [Complex.norm_real]
    have hpos : 0 < (1 - t ^ 2) / 16 := by nlinarith
    rw [Real.norm_of_nonneg hpos.le]; nlinarith
  have hz_tend : Tendsto z_of (𝓝[>] 0) (𝓝[dombSlitDisc] (1 / 16 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hz_mem⟩
    have hc : Continuous z_of := by dsimp only [z_of]; fun_prop
    have h0 : z_of 0 = (1 / 16 : ℂ) := by simp [z_of]
    rw [← h0]
    exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨K, _, hK_ev⟩ :=
    (isBigO_dombCompanionGenSeriesExt_local.comp_tendsto hz_tend).exists_nonneg
  have him_bd : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ |dombBeta0.im + dombBeta1.im * t| ≤ K * t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      hK_ev.bound] with t ht0 ht1 hKt
    have ht0' : 0 < t := ht0
    have ht1' : t < 1 := ht1
    refine ⟨ht0', ?_⟩
    have habs : |(1 - t ^ 2) / 16| < 1 / 16 := by
      rw [abs_of_pos (by nlinarith)]; nlinarith
    have hball : z_of t ∈ Metric.ball (0 : ℂ) (1 / 16) := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [z_of]
      rwa [Complex.norm_real, Real.norm_eq_abs]
    have him_ext : (dombCompanionGenSeriesExt (z_of t)).im = 0 := by
      rw [eqOn_dombCompanionGenSeriesExt_ball hball]
      exact dombCompanionGenSeries_ofReal_im habs
    have h16 : 1 - 16 * z_of t = ((t ^ 2 : ℝ) : ℂ) := by dsimp only [z_of]; push_cast; ring
    have hsqrt : ((t ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (t : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (sq_nonneg t)]
      norm_cast
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ht0'.le]
    have hn : ‖((t ^ 2 : ℝ) : ℂ)‖ = t ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
    dsimp only [Function.comp_apply] at hKt
    rw [h16, hsqrt, hn] at hKt
    have him_val : (dombCompanionGenSeriesExt (z_of t) - dombBeta0 - dombBeta1 * (t : ℂ)).im =
        -(dombBeta0.im + dombBeta1.im * t) := by
      simp [him_ext, Complex.mul_im]; ring
    calc
      |dombBeta0.im + dombBeta1.im * t|
          = |-(dombBeta0.im + dombBeta1.im * t)| := (abs_neg _).symm
      _ ≤ ‖dombCompanionGenSeriesExt (z_of t) - dombBeta0 - dombBeta1 * (t : ℂ)‖ := by
          rw [← him_val]; exact Complex.abs_im_le_norm _
      _ ≤ K * t ^ 2 := hKt
  have hb0 : dombBeta0.im = 0 := by
    have hl1 : Tendsto (fun t : ℝ ↦ |dombBeta0.im + dombBeta1.im * t|) (𝓝[>] 0)
        (𝓝 |dombBeta0.im|) := by
      have hc : Continuous (fun t : ℝ ↦ |dombBeta0.im + dombBeta1.im * t|) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hl2 : Tendsto (fun t : ℝ ↦ K * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ K * t ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hl1 hl2 (him_bd.mono fun _ h ↦ h.2))
  refine ⟨hb0, ?_⟩
  have hb1_bd : ∀ᶠ t : ℝ in 𝓝[>] 0, |dombBeta1.im| ≤ K * t := by
    filter_upwards [him_bd] with t ⟨ht0, hle⟩
    rw [hb0, zero_add, abs_mul, abs_of_pos ht0] at hle
    nlinarith
  have hlK : Tendsto (fun t : ℝ ↦ K * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ K * t) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlK hb1_bd)

/-- `dombBeta0` is real (`dombBeta0.im = 0`). -/
@[simp]
theorem dombBeta0_im : dombBeta0.im = 0 := dombBeta_im_zero_pair.1

/-- `dombBeta1` is real (`dombBeta1.im = 0`). -/
@[simp]
theorem dombBeta1_im : dombBeta1.im = 0 := dombBeta_im_zero_pair.2

end LocalExpansions

/-! ### 3. Flajolet–Odlyzko Transfer to Coefficients and Branching Ratio Limit -/

section CoefficientTransfer

private lemma neg_one_half_ne_neg_nat_complex (k : ℕ) : (-1 / 2 : ℂ) ≠ -(k : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [div_ofNat_re, neg_re, one_re, natCast_re] at hre
  rcases k with _ | k
  · norm_num at hre
  · push_cast at hre; linarith

private lemma neg_one_half_ne_neg_nat_real (k : ℕ) : (-1 / 2 : ℝ) ≠ -(k : ℝ) := by
  intro h
  rcases k with _ | k
  · norm_num at h
  · push_cast at h; linarith

private lemma real_gamma_neg_one_half : Real.Gamma (-1 / 2) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

private lemma complex_gamma_neg_one_half :
    Complex.Gamma (-1 / 2 : ℂ) = -2 * (Real.sqrt Real.pi : ℂ) := by
  have hcast : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hcast, Complex.Gamma_ofReal, real_gamma_neg_one_half]
  push_cast
  ring

private lemma isLittleO_one_sub_sixteen_deltaDomain :
    (fun z : ℂ ↦ 1 - 16 * z)
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) (Real.pi / 4) (3 / 2)]
        (1 / 16 : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (1 / 16 : ℂ)‖ ^ (1 / 2 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hnorm_tend : Tendsto (fun z : ℂ ↦ ‖1 - z / (1 / 16 : ℂ)‖)
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) (Real.pi / 4) (3 / 2)]
        (1 / 16 : ℂ)) (𝓝 0) := by
    have hcont : Continuous (fun z : ℂ ↦ ‖1 - z / (1 / 16 : ℂ)‖) := by fun_prop
    simpa using (hcont.continuousAt (x := (1 / 16 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hnorm_tend.eventually (Iio_mem_nhds (sq_pos_of_pos hc))] with z hz
  have h16 : 1 - 16 * z = 1 - z / (1 / 16 : ℂ) := by ring
  set x : ℝ := ‖1 - z / (1 / 16 : ℂ)‖
  have hx_nn : 0 ≤ x := norm_nonneg _
  rw [h16, Real.norm_of_nonneg (Real.rpow_nonneg hx_nn _)]
  change x ≤ c * x ^ (1 / 2 : ℝ)
  rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
  · rw [← hx0]; positivity
  · have hhalf_le : x ^ (1 / 2 : ℝ) ≤ c := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_left hc.le).mpr (le_of_lt hz)
    have hsplit : x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    calc
      x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := hsplit
      _ ≤ c * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hhalf_le (Real.rpow_nonneg hx_nn _)

private lemma dombGenSeriesExt_isLittleO_delta :
    (fun z : ℂ ↦ dombGenSeriesExt z - dombAlpha0 -
        dombAlpha1 * (1 - z / (1 / 16 : ℂ)) ^ (-(-1 / 2 : ℂ)))
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) (Real.pi / 4) (3 / 2)]
        (1 / 16 : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (1 / 16 : ℂ)‖ ^ (-(-1 / 2 : ℂ).re)) := by
  have hsub := rescaledDeltaDomain_subset_dombSlitDisc
    (by positivity : (0 : ℝ) ≤ Real.pi / 4) (by norm_num : (3 / 2 : ℝ) ≤ 4)
  have hO := isBigO_dombGenSeriesExt_local.mono (nhdsWithin_mono (1 / 16 : ℂ) hsub)
  have hlo := hO.trans_isLittleO isLittleO_one_sub_sixteen_deltaDomain
  refine (hlo.congr_left fun z ↦ ?_).congr_right fun z ↦ ?_
  · rw [show 1 - z / (1 / 16 : ℂ) = 1 - 16 * z by ring,
      show -(-1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num]
  · congr 1; norm_num

private lemma dombCompanionGenSeriesExt_isLittleO_delta :
    (fun z : ℂ ↦ dombCompanionGenSeriesExt z - dombBeta0 -
        dombBeta1 * (1 - z / (1 / 16 : ℂ)) ^ (-(-1 / 2 : ℂ)))
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) (Real.pi / 4) (3 / 2)]
        (1 / 16 : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (1 / 16 : ℂ)‖ ^ (-(-1 / 2 : ℂ).re)) := by
  have hsub := rescaledDeltaDomain_subset_dombSlitDisc
    (by positivity : (0 : ℝ) ≤ Real.pi / 4) (by norm_num : (3 / 2 : ℝ) ≤ 4)
  have hO := isBigO_dombCompanionGenSeriesExt_local.mono (nhdsWithin_mono (1 / 16 : ℂ) hsub)
  have hlo := hO.trans_isLittleO isLittleO_one_sub_sixteen_deltaDomain
  refine (hlo.congr_left fun z ↦ ?_).congr_right fun z ↦ ?_
  · rw [show 1 - z / (1 / 16 : ℂ) = 1 - 16 * z by ring,
      show -(-1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num]
  · congr 1; norm_num

private lemma iteratedDeriv_dombGenSeriesExt_zero_div_factorial (n : ℕ) :
    iteratedDeriv n dombGenSeriesExt 0 / (n.factorial : ℂ) = (dombNumber n : ℂ) := by
  have hev : dombGenSeriesExt =ᶠ[𝓝 (0 : ℂ)] dombGenSeries :=
    Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16)))
      fun _ hz ↦ eqOn_dombGenSeriesExt_ball hz
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_dombGenSeries_zero_div_factorial]

private lemma iteratedDeriv_dombCompanionGenSeriesExt_zero_div_factorial (n : ℕ) :
    iteratedDeriv n dombCompanionGenSeriesExt 0 / (n.factorial : ℂ) = (dombCompanion n : ℂ) := by
  have hev : dombCompanionGenSeriesExt =ᶠ[𝓝 (0 : ℂ)] dombCompanionGenSeries :=
    Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16)))
      fun _ hz ↦ eqOn_dombCompanionGenSeriesExt_ball hz
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_dombCompanionGenSeries_zero_div_factorial]

/-- Asymptotic equivalence $D_n \sim -\frac{\alpha_1}{2\sqrt{\pi}} 16^n n^{-3/2}$ for the Domb
numbers over `ℂ`. -/
theorem isEquivalent_dombNumber :
    (fun n : ℕ ↦ (dombNumber n : ℂ)) ~[atTop]
      (fun n : ℕ ↦ -dombAlpha1 / (2 * (Real.sqrt Real.pi : ℂ)) * (16 : ℂ) ^ n *
        (n : ℂ) ^ (-(3 / 2 : ℂ))) := by
  have heq := Combinatorics.Analytic.isEquivalent_iteratedDeriv_div_factorial_of_deltaDomain
    (by positivity : 0 < Real.pi / 4) (by linarith [Real.pi_pos]) (by norm_num : (1 : ℝ) < 3 / 2)
    dombAlpha1_ne_zero (by norm_num : (1 / 16 : ℂ) ≠ 0) neg_one_half_ne_neg_nat_complex
    differentiableOn_dombGenSeriesExt dombGenSeriesExt_isLittleO_delta
  refine (heq.congr_left (Eventually.of_forall
    iteratedDeriv_dombGenSeriesExt_zero_div_factorial)).congr_right
      (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have h16 : (((1 / 16 : ℂ) ^ n)⁻¹) = (16 : ℂ) ^ n := by rw [one_div, inv_pow, inv_inv]
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [h16, complex_gamma_neg_one_half, show (-1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by norm_num]
  field_simp [hsp]

/-- Asymptotic equivalence $D_n \sim -\frac{\mathrm{Re}\,\alpha_1}{2\sqrt{\pi}} 16^n n^{-3/2}$
for the Domb numbers over `ℝ`. -/
theorem isEquivalent_dombNumber_real :
    (fun n : ℕ ↦ (dombNumber n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ -dombAlpha1.re / (2 * Real.sqrt Real.pi) * (16 : ℝ) ^ n *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have ha1_re_ne : dombAlpha1.re ≠ 0 := by
    rw [dombAlpha1_re]; exact div_ne_zero (by norm_num) Real.pi_ne_zero
  have ha_sum : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ ((dombNumber n : ℝ) : ℂ) * z ^ n)
      (dombGenSeriesExt z) := by
    simpa [Complex.ofReal_natCast] using hasSum_dombGenSeriesExt_nhds_zero
  have ha0_eq : (dombAlpha0.re : ℂ) = dombAlpha0 := Complex.ext rfl dombAlpha0_im.symm
  have ha1_eq : (dombAlpha1.re : ℂ) = dombAlpha1 := Complex.ext rfl dombAlpha1_im.symm
  have hexp : (fun z : ℂ ↦ dombGenSeriesExt z - (dombAlpha0.re : ℂ) -
        (dombAlpha1.re : ℂ) * (1 - z / ((1 / 16 : ℝ) : ℂ)) ^ (-((-1 / 2 : ℝ) : ℂ)))
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain ((1 / 16 : ℝ) : ℂ) (Real.pi / 4) (3 / 2)]
        ((1 / 16 : ℝ) : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / ((1 / 16 : ℝ) : ℂ)‖ ^ (-(-1 / 2 : ℝ))) := by
    simpa [ha0_eq, ha1_eq] using dombGenSeriesExt_isLittleO_delta
  have heq := Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real
    (by positivity : 0 < Real.pi / 4) (by linarith [Real.pi_pos]) (by norm_num : (1 : ℝ) < 3 / 2)
    ha1_re_ne (by norm_num : (0 : ℝ) < 1 / 16) neg_one_half_ne_neg_nat_real ha_sum
    (by simpa using differentiableOn_dombGenSeriesExt) hexp
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have h16 : (((1 / 16 : ℝ) ^ n)⁻¹) = (16 : ℝ) ^ n := by rw [one_div, inv_pow, inv_inv]
  have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [h16, real_gamma_neg_one_half, show (-1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  field_simp [hsp]

private lemma isEquivalent_dombCompanion_of_ne_zero (hβ : dombBeta1 ≠ 0) :
    (fun n : ℕ ↦ (dombCompanion n : ℂ)) ~[atTop]
      (fun n : ℕ ↦ -dombBeta1 / (2 * (Real.sqrt Real.pi : ℂ)) * (16 : ℂ) ^ n *
        (n : ℂ) ^ (-(3 / 2 : ℂ))) := by
  have heq := Combinatorics.Analytic.isEquivalent_iteratedDeriv_div_factorial_of_deltaDomain
    (by positivity : 0 < Real.pi / 4) (by linarith [Real.pi_pos]) (by norm_num : (1 : ℝ) < 3 / 2)
    hβ (by norm_num : (1 / 16 : ℂ) ≠ 0) neg_one_half_ne_neg_nat_complex
    differentiableOn_dombCompanionGenSeriesExt dombCompanionGenSeriesExt_isLittleO_delta
  refine (heq.congr_left (Eventually.of_forall
    iteratedDeriv_dombCompanionGenSeriesExt_zero_div_factorial)).congr_right
      (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have h16 : (((1 / 16 : ℂ) ^ n)⁻¹) = (16 : ℂ) ^ n := by rw [one_div, inv_pow, inv_inv]
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [h16, complex_gamma_neg_one_half, show (-1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by norm_num]
  field_simp [hsp]

/-- Limit of the convergent ratio $\lim_{n \to \infty} B_n / D_n = \beta_1 / \alpha_1$ over
`ℂ`. -/
theorem tendsto_dombCompanion_div_dombNumber_eq_ratio :
    Tendsto (fun n : ℕ ↦ (dombCompanion n : ℂ) / (dombNumber n : ℂ)) atTop
      (𝓝 (dombBeta1 / dombAlpha1)) := by
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let scaleA : ℕ → ℂ := fun n ↦
    -dombAlpha1 / (2 * (Real.sqrt Real.pi : ℂ)) * (16 : ℂ) ^ n * (n : ℂ) ^ (-(3 / 2 : ℂ))
  have hA_ne : ∀ᶠ n : ℕ in atTop, scaleA n ≠ 0 := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpow_ne : (n : ℂ) ^ (-(3 / 2 : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hn_ne]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr dombAlpha1_ne_zero)
      (mul_ne_zero (by norm_num) hsp)) (pow_ne_zero n (by norm_num))) hpow_ne
  have hD_lim : Tendsto (fun n : ℕ ↦ (dombNumber n : ℂ) / scaleA n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hA_ne).mp isEquivalent_dombNumber
  have hinv_lim : Tendsto (fun n : ℕ ↦ scaleA n / (dombNumber n : ℂ)) atTop (𝓝 1) := by
    simpa using (hD_lim.inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
  by_cases hβ : dombBeta1 = 0
  · let Δ : Set ℂ := Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) (Real.pi / 4) (3 / 2)
    let E : ℂ → ℂ := fun z ↦ dombCompanionGenSeriesExt z - dombBeta0
    have hE_diff : DifferentiableOn ℂ E Δ :=
      differentiableOn_dombCompanionGenSeriesExt.sub (differentiableOn_const dombBeta0)
    have hE_exp : E =o[𝓝[Δ] (1 / 16 : ℂ)]
        (fun z ↦ ‖1 - z / (1 / 16 : ℂ)‖ ^ (-(-1 / 2 : ℝ))) := by
      refine (dombCompanionGenSeriesExt_isLittleO_delta.congr_left fun z ↦ ?_).congr_right
        fun _ ↦ ?_
      · dsimp only [E]; simp [hβ]
      · congr 1; norm_num
    have hE_o := Combinatorics.Analytic.isLittleO_iteratedDeriv_div_factorial_of_deltaDomain
      (by positivity : 0 < Real.pi / 4) (by linarith [Real.pi_pos])
      (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (1 / 16 : ℂ) ≠ 0) hE_diff (-1 / 2 : ℝ) hE_exp
    have hB_o : (fun n : ℕ ↦ (dombCompanion n : ℂ)) =o[atTop] scaleA := by
      have h1 : (fun n : ℕ ↦ (dombCompanion n : ℂ)) =o[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((-1 / 2 : ℝ) - 1) * (‖(1 / 16 : ℂ)‖ ^ n)⁻¹) := by
        refine hE_o.congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_ne_atTop 0] with n hn
        have han : AnalyticAt ℂ dombCompanionGenSeriesExt 0 :=
          analyticOnNhd_dombCompanionGenSeriesExt_dombSlitDisc 0 zero_mem_dombSlitDisc
        let cb0 : ℂ → ℂ := fun _ ↦ dombBeta0
        have hc0_n : iteratedDeriv n cb0 0 = 0 := by
          dsimp only [cb0]; rw [iteratedDeriv_const]; simp [hn]
        change iteratedDeriv n (dombCompanionGenSeriesExt - cb0) 0 / (n.factorial : ℂ) = _
        rw [iteratedDeriv_sub han.contDiffAt analyticAt_const.contDiffAt, hc0_n, sub_zero,
          iteratedDeriv_dombCompanionGenSeriesExt_zero_div_factorial]
      have h2 : (fun n : ℕ ↦ (n : ℝ) ^ ((-1 / 2 : ℝ) - 1) * (‖(1 / 16 : ℂ)‖ ^ n)⁻¹) =O[atTop]
          scaleA := by
        let cA : ℝ := ‖-dombAlpha1 / (2 * (Real.sqrt Real.pi : ℂ))‖
        have hcA_pos : 0 < cA := norm_pos_iff.mpr
          (div_ne_zero (neg_ne_zero.mpr dombAlpha1_ne_zero) (mul_ne_zero (by norm_num) hsp))
        refine Asymptotics.IsBigO.of_bound cA⁻¹ ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hnorm16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
        have h16r : (((1 / 16 : ℝ) ^ n)⁻¹) = (16 : ℝ) ^ n := by rw [one_div, inv_pow, inv_inv]
        dsimp only [scaleA]
        rw [hnorm16, h16r, show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (by positivity)),
          norm_mul, norm_mul, norm_pow, show ‖(16 : ℂ)‖ = 16 by norm_num,
          show ((n : ℂ) ^ (-(3 / 2 : ℂ))) = ((n : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) from rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          show (-(3 / 2 : ℂ)).re = -3 / 2 by norm_num]
        change (n : ℝ) ^ (-3 / 2 : ℝ) * (16 : ℝ) ^ n ≤
          cA⁻¹ * (cA * (16 : ℝ) ^ n * (n : ℝ) ^ (-3 / 2 : ℝ))
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcA_pos.ne']
        linarith
      exact h1.trans_isBigO h2
    have hB_div_lim : Tendsto (fun n : ℕ ↦ (dombCompanion n : ℂ) / scaleA n) atTop (𝓝 0) :=
      hB_o.tendsto_div_nhds_zero
    have hprod := hB_div_lim.mul hinv_lim
    rw [zero_mul, ← show dombBeta1 / dombAlpha1 = 0 by simp [hβ]] at hprod
    refine hprod.congr' ?_
    filter_upwards [hA_ne] with n hnA
    field_simp [hnA]
  · let scaleB : ℕ → ℂ := fun n ↦
      -dombBeta1 / (2 * (Real.sqrt Real.pi : ℂ)) * (16 : ℂ) ^ n * (n : ℂ) ^ (-(3 / 2 : ℂ))
    have hB_ne : ∀ᶠ n : ℕ in atTop, scaleB n ≠ 0 := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hpow_ne : (n : ℂ) ^ (-(3 / 2 : ℂ)) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hn_ne]; exact Complex.exp_ne_zero _
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hβ)
        (mul_ne_zero (by norm_num) hsp)) (pow_ne_zero n (by norm_num))) hpow_ne
    have hB_lim : Tendsto (fun n : ℕ ↦ (dombCompanion n : ℂ) / scaleB n) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one hB_ne).mp
        (isEquivalent_dombCompanion_of_ne_zero hβ)
    have hprod := (hB_lim.mul hinv_lim).const_mul (dombBeta1 / dombAlpha1)
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hA_ne, hB_ne] with n hnA hnB
    have hscale_ratio : scaleB n / scaleA n = dombBeta1 / dombAlpha1 := by
      dsimp only [scaleA, scaleB]
      have h16_ne : (16 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hn_pow_ne : (n : ℂ) ^ (-(3 / 2 : ℂ)) ≠ 0 := right_ne_zero_of_mul hnA
      field_simp [hsp, dombAlpha1_ne_zero, h16_ne, hn_pow_ne]
    calc
      dombBeta1 / dombAlpha1 *
          ((dombCompanion n : ℂ) / scaleB n * (scaleA n / (dombNumber n : ℂ)))
          = (scaleB n / scaleA n) *
              ((dombCompanion n : ℂ) / scaleB n * (scaleA n / (dombNumber n : ℂ))) := by
              rw [hscale_ratio]
      _ = (dombCompanion n : ℂ) / (dombNumber n : ℂ) := by field_simp [hnA, hnB]

/-- Real limit of the convergent ratio
$\lim_{n \to \infty} B_n / D_n = \mathrm{Re}(\beta_1 / \alpha_1) =
\mathrm{Re}\,\beta_1 / \mathrm{Re}\,\alpha_1$. -/
theorem tendsto_dombCompanion_div_dombNumber_real_eq_ratio :
    Tendsto (fun n : ℕ ↦ (dombCompanion n : ℝ) / (dombNumber n : ℝ)) atTop
      (𝓝 (dombBeta1.re / dombAlpha1.re)) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp
    tendsto_dombCompanion_div_dombNumber_eq_ratio
  have hrat_re : (dombBeta1 / dombAlpha1).re = dombBeta1.re / dombAlpha1.re := by
    have hb : dombBeta1 = (dombBeta1.re : ℂ) := Complex.ext rfl dombBeta1_im
    have ha : dombAlpha1 = (dombAlpha1.re : ℂ) := Complex.ext rfl dombAlpha1_im
    conv_lhs => rw [hb, ha]
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [hrat_re] at hc
  refine hc.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hcast : (((dombCompanion n : ℝ) / (dombNumber n : ℝ) : ℝ) : ℂ) =
      (dombCompanion n : ℂ) / (dombNumber n : ℂ) := by push_cast; rfl
  rw [← hcast, Complex.ofReal_re]

private lemma one_fourth_le_dombCompanion_div_dombNumber {n : ℕ} (hn : 1 ≤ n) :
    (1 / 4 : ℝ) ≤ (dombCompanion n : ℝ) / (dombNumber n : ℝ) := by
  have hrat : (1 / 4 : ℚ) ≤ dombCompanion n / (dombNumber n : ℚ) := by
    induction n with
    | zero => exact absurd hn (by decide)
    | succ m ih =>
      cases m with
      | zero => norm_num [dombCompanion_one, dombNumber_one]
      | succ k => exact (ih (Nat.succ_pos k)).trans (dombCompanion_div_lt_succ (k + 1)).le
  have hq := (Rat.cast_le (K := ℝ)).mpr hrat
  push_cast at hq
  exact hq

/-- Lower bound $\frac{1}{4} \le \mathrm{Re}\,\beta_1 / \mathrm{Re}\,\alpha_1$ for the asymptotic
branching ratio. -/
theorem one_fourth_le_dombBeta1_div_dombAlpha1_re :
    (1 / 4 : ℝ) ≤ dombBeta1.re / dombAlpha1.re :=
  ge_of_tendsto tendsto_dombCompanion_div_dombNumber_real_eq_ratio
    (eventually_ge_atTop 1 |>.mono fun _ hn ↦ one_fourth_le_dombCompanion_div_dombNumber hn)

/-- Unconditional nonvanishing $\beta_1 \ne 0$ of the companion square-root coefficient. -/
theorem dombBeta1_ne_zero : dombBeta1 ≠ 0 := by
  intro h0
  have hle := one_fourth_le_dombBeta1_div_dombAlpha1_re
  rw [h0, Complex.zero_re, zero_div] at hle
  norm_num at hle

/-- Unconditional asymptotic equivalence $B_n \sim -\frac{\beta_1}{2\sqrt{\pi}} 16^n n^{-3/2}$ for
the companion sequence over `ℂ`. -/
theorem isEquivalent_dombCompanion :
    (fun n : ℕ ↦ (dombCompanion n : ℂ)) ~[atTop]
      (fun n : ℕ ↦ -dombBeta1 / (2 * (Real.sqrt Real.pi : ℂ)) * (16 : ℂ) ^ n *
        (n : ℂ) ^ (-(3 / 2 : ℂ))) :=
  isEquivalent_dombCompanion_of_ne_zero dombBeta1_ne_zero

/-- Unconditional asymptotic equivalence
$B_n \sim -\frac{\mathrm{Re}\,\beta_1}{2\sqrt{\pi}} 16^n n^{-3/2}$ for the companion sequence
over `ℝ`. -/
theorem isEquivalent_dombCompanion_real :
    (fun n : ℕ ↦ (dombCompanion n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ -dombBeta1.re / (2 * Real.sqrt Real.pi) * (16 : ℝ) ^ n *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hb1_re_ne : dombBeta1.re ≠ 0 := fun h0 ↦
    dombBeta1_ne_zero (Complex.ext h0 dombBeta1_im)
  have hb_sum : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ ((dombCompanion n : ℝ) : ℂ) * z ^ n)
      (dombCompanionGenSeriesExt z) := by
    simpa [Complex.ofReal_ratCast] using hasSum_dombCompanionGenSeriesExt_nhds_zero
  have hb0_eq : (dombBeta0.re : ℂ) = dombBeta0 := Complex.ext rfl dombBeta0_im.symm
  have hb1_eq : (dombBeta1.re : ℂ) = dombBeta1 := Complex.ext rfl dombBeta1_im.symm
  have hexp : (fun z : ℂ ↦ dombCompanionGenSeriesExt z - (dombBeta0.re : ℂ) -
        (dombBeta1.re : ℂ) * (1 - z / ((1 / 16 : ℝ) : ℂ)) ^ (-((-1 / 2 : ℝ) : ℂ)))
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain ((1 / 16 : ℝ) : ℂ) (Real.pi / 4) (3 / 2)]
        ((1 / 16 : ℝ) : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / ((1 / 16 : ℝ) : ℂ)‖ ^ (-(-1 / 2 : ℝ))) := by
    simpa [hb0_eq, hb1_eq] using dombCompanionGenSeriesExt_isLittleO_delta
  have heq := Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real
    (by positivity : 0 < Real.pi / 4) (by linarith [Real.pi_pos]) (by norm_num : (1 : ℝ) < 3 / 2)
    hb1_re_ne (by norm_num : (0 : ℝ) < 1 / 16) neg_one_half_ne_neg_nat_real hb_sum
    (by simpa using differentiableOn_dombCompanionGenSeriesExt) hexp
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have h16 : (((1 / 16 : ℝ) ^ n)⁻¹) = (16 : ℝ) ^ n := by rw [one_div, inv_pow, inv_inv]
  have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [h16, real_gamma_neg_one_half, show (-1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  field_simp [hsp]

end CoefficientTransfer

end Papers.arxiv_2604_06239

end
