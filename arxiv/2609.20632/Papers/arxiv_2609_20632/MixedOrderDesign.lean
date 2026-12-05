module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Muolo, Hiroya Nakao, Christian
   Bick, "Physical and emergent nonpairwise interactions in oscillator networks: from
   higher-order phase reduction to coupling design", arXiv:2609.20632,
   https://arxiv.org/abs/2609.20632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20632.Defs
public import Papers.arxiv_2609_20632.Parametrization
public import Papers.arxiv_2609_20632.CubicPhaseReduction
public import Papers.arxiv_2609_20632.LinearPhaseReduction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mixed-Order ("1.5") Phase Reduction and Higher-Order Coupling Design

Mixed-order perturbative phase reduction for oscillator networks combining linear pairwise coupling
(expanded to second order in $\varepsilon$) with nonlinear nonpairwise coupling (expanded to first
order in $\eta = O(\varepsilon^2)$), qualitative separation between emergent nonpairwise (EN) and
physical nonpairwise (PN) interactions, and higher-order synchronization-engineering coupling
design canceling both $(2, -1, -1)$ and $(1, 1, -2)$ emergent harmonics, formalizing Riccardo Muolo,
Hiroya Nakao, and Christian Bick, *Physical and emergent nonpairwise interactions in oscillator
networks: from higher-order phase reduction to coupling design* (`arXiv:2609.20632`).

## Main declarations

- `mixedPerturbationField`, `isBigO_conjugacyResidual_mixedOrder_general`: general two-parameter
  perturbation field $F(x) + \varepsilon G_1(x) + \eta G_2(x)$ and $O(\varepsilon^3)$ asymptotic
  conjugacy theorem when $\eta = \kappa \varepsilon^2$.
- `mixedAsymSLCoupling`, `slMixedAsymPhase`, `slMixedAsymPhase_zero_of_unitRadius`,
  `isBigO_conjugacyResidual_mixedAsymSL`: mixed linear and asymmetric $(2, -1, -1)$ cubic
  Stuart–Landau coupling, mixed-order ("1.5") phase reduction, and
  $O(\varepsilon^3)$ conjugacy residual theorem.
- `en_simultaneous_motifs_nonzero`: simultaneous nonvanishing of asymmetric $(2, -1, -1)$ and
  symmetric $(1, 1, -2)$ emergent harmonics for non-degenerate three-oscillator networks.
- `designedAsymWeights`, `designedSymWeights`, `engineeredSLCoupling`, `slEngineeredMixedPhase`,
  `slEngineeredResidualPhase2`, `slEngineeredMixedPhase_eq_pairwise_residual`,
  `slEngineeredMixedPhase_eq_pairwise_residual_generalRadius`,
  `isBigO_conjugacyResidual_engineeredSL`: engineered Stuart–Landau coupling, scaling $\eta =
  \varepsilon^2 / (4a)$, exact cancellation of all explicit EN harmonics leaving
  purely pairwise second-order interactions, and $O(\varepsilon^3)$ conjugacy residual bound.

## Source correspondence

- `main.tex` Results lines 382–395:
  `en_simultaneous_motifs_nonzero`.
- `main.tex` `\label{eq:1.5reduction}` (Results lines 406–434,
  459): `mixedPerturbationField`, `isBigO_conjugacyResidual_mixedOrder_general`,
  `mixedAsymSLCoupling`, `slMixedAsymPhase`, `slMixedAsymPhase_zero_of_unitRadius`,
  `isBigO_conjugacyResidual_mixedAsymSL`.
- `main.tex` `\label{eq:engineered_SL_1}`,
  `\label{eq:engineering_scaling}` (Results lines 463–518): `designedAsymWeights`,
  `designedSymWeights`, `engineeredSLCoupling`, `engineeredSLCoupling_zero`,
  `engineeredSLCoupling_eq_mixed`, `slEngineeredMixedPhase`, `slEngineeredResidualPhase2`,
  `slEngineeredMixedPhase_eq_pairwise_residual`,
  `slEngineeredMixedPhase_eq_pairwise_residual_generalRadius`,
  `isBigO_conjugacyResidual_engineeredSL`.

## Formalization Notes

- Phase shift on the asymmetric designed cubic term: Results line 505 summarizes the phase-lag
  choice as $\xi = \varrho$, whereas `\label{eq:engineered_SL_1}` (lines 490–495) uses phase angle
  $0$ on $-(w_{1232} z_2^2 \bar{z}_3 + w_{1323} z_3^2 \bar{z}_2)$ and $2\varrho$ on
  $+e^{2i\varrho} w_{1213} z_2 z_3 \bar{z}_1$, matching the $(2, -1, -1)$ and $(1, 1, -2)$
  harmonics of `slMotifPathC` and `slMotifSymD` in `\label{eq:explicit_f2_first_component}`.
  `engineeredSLCoupling` follows `\label{eq:engineered_SL_1}` verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2609_20632

open scoped BigOperators
open Filter Topology Asymptotics

/-! ### 1. General Mixed-Order ("1.5") Perturbation Theory -/

section GeneralMixedOrder

variable {Θ E : Type*}

/-- Two-parameter perturbed vector field $V_{\varepsilon,\eta}(x) =
F(x) + \varepsilon G_1(x) + \eta G_2(x)$. -/
def mixedPerturbationField [Add E] [SMul ℝ E] (F G₁ G₂ : E → E) (ε η : ℝ) (x : E) : E :=
  F x + ε • G₁ x + η • G₂ x

lemma mixedPerturbationField_def [Add E] [SMul ℝ E] (F G₁ G₂ : E → E) (ε η : ℝ) (x : E) :
    mixedPerturbationField F G₁ G₂ ε η x = F x + ε • G₁ x + η • G₂ x := rfl

@[simp, grind =]
lemma mixedPerturbationField_apply [Add E] [SMul ℝ E] (F G₁ G₂ : E → E) (ε η : ℝ) (x : E) :
    mixedPerturbationField F G₁ G₂ ε η x = F x + ε • G₁ x + η • G₂ x := rfl

/-- Under $\eta = \kappa \varepsilon^2$, `mixedPerturbationField` specializes to a quadratic-order
second perturbation. -/
theorem mixedPerturbationField_eq_sq [AddCommMonoid E] [Module ℝ E] (F G₁ G₂ : E → E) (κ ε : ℝ) :
    mixedPerturbationField F G₁ G₂ ε (κ * ε ^ 2) =
      fun x ↦ F x + ε • G₁ x + ε ^ 2 • (κ • G₂ x) := by
  ext x; rw [mixedPerturbationField_apply, mul_comm κ (ε ^ 2), mul_smul]

/-- Mixed-order ("1.5") asymptotic conjugacy residual theorem: if $(e_0, f_0)$ is an unperturbed
conjugate parametrization, $(e^{(1)}_{\mathrm{lin}}, f^{(1)}_{\mathrm{lin}})$ and
$(e^{(2)}_{\mathrm{lin}}, f^{(2)}_{\mathrm{lin}})$ solve the first- and second-order homological
equations for $G_1$, and $(e^{(1)}_{\mathrm{nln}}, f^{(1)}_{\mathrm{nln}})$ solves the
first-order homological equation for $G_2$, then along $\eta = \kappa \varepsilon^2$ the mixed
truncation leaves an $O(\varepsilon^3)$ conjugacy residual. -/
theorem isBigO_conjugacyResidual_mixedOrder_general
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G₁ G₂ : E → E} {e₀ e₁Lin e₂Lin e₁Nln : Θ → E} {f₀ f₁Lin f₂Lin f₁Nln : Θ → Θ} {θ : Θ}
    (κ : ℝ) (hF : ContDiff ℝ 3 F) (hG₁ : ContDiff ℝ 2 G₁) (hG₂ : ContDiff ℝ 1 G₂)
    (he₀ : DifferentiableAt ℝ e₀ θ) (he₁Lin : DifferentiableAt ℝ e₁Lin θ)
    (he₂Lin : DifferentiableAt ℝ e₂Lin θ) (he₁Nln : DifferentiableAt ℝ e₁Nln θ)
    (hconj₀ : conjugacyResidual F e₀ f₀ θ = 0)
    (hhom₁Lin : homologicalLHS F e₀ f₀ e₁Lin f₁Lin θ = inhomogeneity1 G₁ e₀ θ)
    (hhom₂Lin : homologicalLHS F e₀ f₀ e₂Lin f₂Lin θ = inhomogeneity2 F G₁ e₀ e₁Lin f₁Lin θ)
    (hhom₁Nln : homologicalLHS F e₀ f₀ e₁Nln f₁Nln θ = inhomogeneity1 G₂ e₀ θ) :
    (fun ε : ℝ ↦
      conjugacyResidual (mixedPerturbationField F G₁ G₂ ε (κ * ε ^ 2))
        (fun ϑ ↦ e₀ ϑ + ε • e₁Lin ϑ + ε ^ 2 • e₂Lin ϑ + (κ * ε ^ 2) • e₁Nln ϑ)
        (fun ϑ ↦ f₀ ϑ + ε • f₁Lin ϑ + ε ^ 2 • f₂Lin ϑ + (κ * ε ^ 2) • f₁Nln ϑ) θ)
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  have he_eq (ε : ℝ) :
      (fun ϑ ↦ e₀ ϑ + ε • e₁Lin ϑ + ε ^ 2 • e₂Lin ϑ + (κ * ε ^ 2) • e₁Nln ϑ) =
        truncSeries2 e₀ e₁Lin (fun ϑ ↦ e₂Lin ϑ + κ • e₁Nln ϑ) ε := by
    ext ϑ; simp only [truncSeries2_apply, smul_add, smul_smul, mul_comm (ε ^ 2) κ]; abel
  have hf_eq (ε : ℝ) :
      (fun ϑ ↦ f₀ ϑ + ε • f₁Lin ϑ + ε ^ 2 • f₂Lin ϑ + (κ * ε ^ 2) • f₁Nln ϑ) =
        truncSeries2 f₀ f₁Lin (fun ϑ ↦ f₂Lin ϑ + κ • f₁Nln ϑ) ε := by
    ext ϑ; simp only [truncSeries2_apply, smul_add, smul_smul, mul_comm (ε ^ 2) κ]; abel
  simp_rw [mixedPerturbationField_eq_sq, he_eq, hf_eq]
  refine (isBigO_conjugacyResidual_mixedPerturbation_iff hF hG₁ (hG₂.const_smul κ)
    he₀ he₁Lin (he₂Lin.add (he₁Nln.const_smul κ)) hconj₀ hhom₁Lin).mpr ?_
  have hfderiv_sum :
      fderiv ℝ (fun ϑ ↦ e₂Lin ϑ + κ • e₁Nln ϑ) θ =
        fderiv ℝ e₂Lin θ + κ • fderiv ℝ e₁Nln θ :=
    (he₂Lin.hasFDerivAt.add (he₁Nln.hasFDerivAt.const_smul κ)).fderiv
  have hfun_eq : (e₂Lin + κ • e₁Nln) = fun ϑ ↦ e₂Lin ϑ + κ • e₁Nln ϑ := rfl
  rw [homologicalLHS_apply, hfun_eq, hfderiv_sum]
  change (fderiv ℝ e₂Lin θ + κ • fderiv ℝ e₁Nln θ) (f₀ θ) -
      fderiv ℝ F (e₀ θ) (e₂Lin θ + κ • e₁Nln θ) + fderiv ℝ e₀ θ (f₂Lin θ + κ • f₁Nln θ) =
    inhomogeneity2 F G₁ e₀ e₁Lin f₁Lin θ + κ • inhomogeneity1 G₂ e₀ θ
  rw [add_apply, smul_apply, map_add, map_smul, map_add, map_smul, inhomogeneity1_apply]
  have hlin :
      (fderiv ℝ e₂Lin θ (f₀ θ) - fderiv ℝ F (e₀ θ) (e₂Lin θ) + fderiv ℝ e₀ θ (f₂Lin θ)) +
        κ • (fderiv ℝ e₁Nln θ (f₀ θ) - fderiv ℝ F (e₀ θ) (e₁Nln θ) + fderiv ℝ e₀ θ (f₁Nln θ)) =
      homologicalLHS F e₀ f₀ e₂Lin f₂Lin θ + κ • homologicalLHS F e₀ f₀ e₁Nln f₁Nln θ := by
    simp only [homologicalLHS_apply]
  calc
    fderiv ℝ e₂Lin θ (f₀ θ) + κ • fderiv ℝ e₁Nln θ (f₀ θ) -
        (fderiv ℝ F (e₀ θ) (e₂Lin θ) + κ • fderiv ℝ F (e₀ θ) (e₁Nln θ)) +
        (fderiv ℝ e₀ θ (f₂Lin θ) + κ • fderiv ℝ e₀ θ (f₁Nln θ))
      = (fderiv ℝ e₂Lin θ (f₀ θ) - fderiv ℝ F (e₀ θ) (e₂Lin θ) + fderiv ℝ e₀ θ (f₂Lin θ)) +
          κ • (fderiv ℝ e₁Nln θ (f₀ θ) - fderiv ℝ F (e₀ θ) (e₁Nln θ) +
            fderiv ℝ e₀ θ (f₁Nln θ)) := by
        simp only [smul_add, smul_neg, sub_eq_add_neg]; abel
    _ = homologicalLHS F e₀ f₀ e₂Lin f₂Lin θ + κ • homologicalLHS F e₀ f₀ e₁Nln f₁Nln θ := hlin
    _ = inhomogeneity2 F G₁ e₀ e₁Lin f₁Lin θ + κ • G₂ (e₀ θ) := by
        rw [hhom₂Lin, hhom₁Nln, inhomogeneity1_apply]

end GeneralMixedOrder

/-! ### 2. Mixed-Order ("1.5") Phase Reduction for Linear + Asymmetric Cubic SL Coupling -/

section MixedAsymSL

variable (p : StuartLandauOscillator) (w : Fin 3 → Fin 3 → ℝ)
  (wAsym : Fin 3 → Fin 3 → Fin 3 → ℝ) (ρ ξ ε η : ℝ)

/-- Combined linear pairwise and asymmetric $(2, -1, -1)$ cubic physical coupling on three
Stuart–Landau oscillators. -/
noncomputable def mixedAsymSLCoupling (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j ↦ ε * linearSLCoupling w ρ z j + η * asymmetricCubicSLCoupling wAsym ξ z j

lemma mixedAsymSLCoupling_def (z : Fin 3 → ℂ) :
    mixedAsymSLCoupling w wAsym ρ ξ ε η z =
      fun j ↦ ε * linearSLCoupling w ρ z j + η * asymmetricCubicSLCoupling wAsym ξ z j := rfl

@[simp, grind =]
lemma mixedAsymSLCoupling_apply (z : Fin 3 → ℂ) (j : Fin 3) :
    mixedAsymSLCoupling w wAsym ρ ξ ε η z j =
      ε * linearSLCoupling w ρ z j + η * asymmetricCubicSLCoupling wAsym ξ z j := rfl

/-- The full three-oscillator Stuart–Landau network with `mixedAsymSLCoupling` coincides with
`mixedPerturbationField`. -/
theorem stuartLandau_mixedAsym_eq_mixedPerturbationField :
    (fun z : Fin 3 → ℂ ↦ stuartLandauNetworkField 3 p z +
        mixedAsymSLCoupling w wAsym ρ ξ ε η z) =
      mixedPerturbationField (stuartLandauNetworkField 3 p) (linearSLCoupling w ρ)
        (asymmetricCubicSLCoupling wAsym ξ) ε η := by
  ext z j; simp only [Pi.add_apply, mixedAsymSLCoupling_apply, mixedPerturbationField_apply,
    Pi.smul_apply, Complex.real_smul]; ring

/-- Mixed-order ("1.5") reduced phase velocity combining second-order linear phase reduction in
$\varepsilon$ with first-order asymmetric cubic phase reduction in $\eta$. -/
noncomputable def slMixedAsymPhase (θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ p.limitCycleFreq + ε * slLinearPhase1 p w ρ θ j +
    ε ^ 2 * slLinearPhase2 p w ρ θ j + η * slAsymmetricCubicPhase1 p wAsym ξ θ j

lemma slMixedAsymPhase_def (θ : Fin 3 → ℝ) :
    slMixedAsymPhase p w wAsym ρ ξ ε η θ =
      fun j ↦ p.limitCycleFreq + ε * slLinearPhase1 p w ρ θ j +
        ε ^ 2 * slLinearPhase2 p w ρ θ j + η * slAsymmetricCubicPhase1 p wAsym ξ θ j := rfl

@[simp, grind =]
lemma slMixedAsymPhase_apply (θ : Fin 3 → ℝ) (j : Fin 3) :
    slMixedAsymPhase p w wAsym ρ ξ ε η θ j =
      p.limitCycleFreq + ε * slLinearPhase1 p w ρ θ j +
        ε ^ 2 * slLinearPhase2 p w ρ θ j + η * slAsymmetricCubicPhase1 p wAsym ξ θ j := rfl

/-- Explicit oscillator-`0` formula for `slMixedAsymPhase` under straight isochrons ($d = 0$),
no self-coupling ($w_{jj} = 0$), and unit limit-cycle radius ($a = -c$), matching
`\label{eq:1.5reduction}`. -/
theorem slMixedAsymPhase_zero_of_unitRadius {p : StuartLandauOscillator} (hd : p.d = 0)
    (hR : p.a = -p.c) {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0)
    (wAsym : Fin 3 → Fin 3 → Fin 3 → ℝ) (ρ ξ ε η : ℝ) (θ : Fin 3 → ℝ) :
    slMixedAsymPhase p w wAsym ρ ξ ε η θ 0 =
      p.limitCycleFreq +
        ε * (w 0 1 * Real.sin (θ 1 - θ 0 + ρ) + w 0 2 * Real.sin (θ 2 - θ 0 + ρ)) +
        ε ^ 2 * slLinearPhase2 p w ρ θ 0 +
        η * (wAsym 0 1 2 * Real.sin (2 * θ 1 - θ 2 - θ 0 + ξ) +
          wAsym 0 2 1 * Real.sin (2 * θ 2 - θ 1 - θ 0 + ξ)) := by
  have h1 : slLinearPhase1 p w ρ θ 0 =
      w 0 1 * Real.sin (θ 1 - θ 0 + ρ) + w 0 2 * Real.sin (θ 2 - θ 0 + ρ) := by
    rw [slLinearPhase1_of_d_eq_zero hd, Fin.sum_univ_three, hw 0, zero_mul, zero_add]
    have ha1 : ρ + θ 1 - θ 0 = θ 1 - θ 0 + ρ := by ring
    have ha2 : ρ + θ 2 - θ 0 = θ 2 - θ 0 + ρ := by ring
    rw [ha1, ha2]
  have hasym := (slAsymmetricCubicPhase1_fin3_of_unitRadius hd hR wAsym ξ θ).1
  rw [slMixedAsymPhase_apply, h1, hasym]

/-- Asymptotic $O(\varepsilon^3)$ conjugacy residual theorem for the mixed-order ("1.5")
Stuart–Landau phase reduction along $\eta = \kappa \varepsilon^2$. -/
theorem isBigO_conjugacyResidual_mixedAsymSL {p : StuartLandauOscillator} (hd : p.d = 0)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0) (wAsym : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ ξ κ : ℝ) (θ : Fin 3 → ℝ) :
    (fun ε : ℝ ↦
      conjugacyResidual
        (fun z ↦ stuartLandauNetworkField 3 p z +
          mixedAsymSLCoupling w wAsym ρ ξ ε (κ * ε ^ 2) z)
        (fun ϑ ↦ stuartLandauTorus 3 p ϑ + ε • slLinearEmbedding1 p w ρ ϑ +
          ε ^ 2 • slLinearEmbedding2 p w ρ ϑ +
          (κ * ε ^ 2) • slCubicEmbedding1 p (asymmetricCubicWeights wAsym) ξ ϑ)
        (slMixedAsymPhase p w wAsym ρ ξ ε (κ * ε ^ 2)) θ)
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  have hf_eq (ε : ℝ) :
      slMixedAsymPhase p w wAsym ρ ξ ε (κ * ε ^ 2) =
        fun ϑ ↦ (fun _ : Fin 3 ↦ p.limitCycleFreq) + ε • slLinearPhase1 p w ρ ϑ +
          ε ^ 2 • slLinearPhase2 p w ρ ϑ +
          (κ * ε ^ 2) • slAsymmetricCubicPhase1 p wAsym ξ ϑ := by
    ext ϑ j; simp only [slMixedAsymPhase_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [stuartLandau_mixedAsym_eq_mixedPerturbationField, hf_eq]
  have he₁Nln : DifferentiableAt ℝ (slCubicEmbedding1 p (asymmetricCubicWeights wAsym) ξ) θ := by
    rw [show slCubicEmbedding1 p (asymmetricCubicWeights wAsym) ξ =
        fun ϑ ↦ slNetworkNormal 3 p ϑ
          (slCubicNormalCoord1 p (asymmetricCubicWeights wAsym) ξ ϑ) by
      ext ϑ j; rw [slCubicEmbedding1_apply]]
    have hnorm := (differentiableAt_slNetworkNormal 3 p θ).hasFDerivAt
    have hcoord := ((contDiff_slCubicNormalCoord1 p (asymmetricCubicWeights wAsym) ξ).differentiable
      (by simp) θ).hasFDerivAt
    exact (hnorm.clm_apply hcoord).differentiableAt
  have hhom₁Nln :
      homologicalLHS (stuartLandauNetworkField 3 p) (stuartLandauTorus 3 p)
          (fun _ _ ↦ p.limitCycleFreq)
          (slCubicEmbedding1 p (asymmetricCubicWeights wAsym) ξ)
          (slAsymmetricCubicPhase1 p wAsym ξ) θ =
        inhomogeneity1 (asymmetricCubicSLCoupling wAsym ξ) (stuartLandauTorus 3 p) θ := by
    rw [← cubicSLCoupling_asymmetricCubicWeights, ← slCubicPhase1_asymmetricCubicWeights]
    exact homologicalLHS_stuartLandau_cubic1 p (asymmetricCubicWeights wAsym) ξ θ
  exact isBigO_conjugacyResidual_mixedOrder_general κ
    ((contDiff_stuartLandauNetworkField 3 p).of_le (by simp))
    ((contDiff_linearSLCoupling w ρ).of_le (by simp))
    ((contDiff_asymmetricCubicSLCoupling wAsym ξ).of_le (by simp))
    (hasFDerivAt_stuartLandauTorus 3 p θ).differentiableAt
    ((contDiff_slLinearEmbedding1 p w ρ).differentiable (by simp) θ)
    ((contDiff_slLinearEmbedding2 p w ρ).differentiable (by simp) θ)
    he₁Nln (conjugacyResidual_stuartLandauNetwork_eq_zero 3 p θ)
    (homologicalLHS_stuartLandau_linear1 p w ρ θ)
    (homologicalLHS_stuartLandau_linear2 hd hw ρ θ) hhom₁Nln

end MixedAsymSL

/-! ### 3. Qualitative Separation of Emergent and Physical Nonpairwise Interactions -/

/-- Simultaneous presence of $(2, -1, -1)$ and $(1, 1, -2)$ emergent harmonics: for any
supercritical Stuart–Landau oscillator ($a > 0$) and weights $w_{01}, w_{12}, w_{02} \ne 0$, the
second-order coefficients of `slMotifPathC` and `slMotifSymD` in `slLinearPhase2` at oscillator `0`
are both strictly nonzero. -/
theorem en_simultaneous_motifs_nonzero (p : StuartLandauOscillator) {w : Fin 3 → Fin 3 → ℝ}
    (hw01 : w 0 1 ≠ 0) (hw12 : w 1 2 ≠ 0) (hw02 : w 0 2 ≠ 0) :
    (1 / (4 * p.a)) * (w 0 1 * w 1 2) ≠ 0 ∧
      -(1 / (4 * p.a)) * (2 * w 0 1 * w 0 2) ≠ 0 := by
  have ha : (1 / (4 * p.a)) ≠ 0 := one_div_ne_zero (mul_ne_zero four_ne_zero p.a_pos.ne')
  refine ⟨mul_ne_zero ha (mul_ne_zero hw01 hw12), ?_⟩
  exact mul_ne_zero (neg_ne_zero.mpr ha) (mul_ne_zero (mul_ne_zero two_ne_zero hw01) hw02)

/-! ### 4. Higher-Order Coupling Design & Exact EN Cancellation -/

section CouplingDesign

/-- Designed asymmetric cubic weights $w_{jklk} = w_{jk} w_{kl}$ matching the path-motif weights of
`slLinearPhase2`. -/
def designedAsymWeights (w : Fin 3 → Fin 3 → ℝ) (j k l : Fin 3) : ℝ := w j k * w k l

lemma designedAsymWeights_def (w : Fin 3 → Fin 3 → ℝ) (j k l : Fin 3) :
    designedAsymWeights w j k l = w j k * w k l := rfl

@[simp, grind =]
lemma designedAsymWeights_apply (w : Fin 3 → Fin 3 → ℝ) (j k l : Fin 3) :
    designedAsymWeights w j k l = w j k * w k l := rfl

/-- Designed symmetric cubic pair weights $w_{jk} w_{jl}$ (summing over $(k,l)$ and $(l,k)$ to
$w_{jkjl} = 2 w_{jk} w_{jl}$ in `\label{eq:engineered_SL_1}`). -/
def designedSymWeights (w : Fin 3 → Fin 3 → ℝ) (j k l : Fin 3) : ℝ := w j k * w j l

lemma designedSymWeights_def (w : Fin 3 → Fin 3 → ℝ) (j k l : Fin 3) :
    designedSymWeights w j k l = w j k * w j l := rfl

@[simp, grind =]
lemma designedSymWeights_apply (w : Fin 3 → Fin 3 → ℝ) (j k l : Fin 3) :
    designedSymWeights w j k l = w j k * w j l := rfl

/-- Engineered Stuart–Landau coupling combining linear pairwise coupling with compensating
asymmetric and symmetric cubic nonpairwise interactions. -/
noncomputable def engineeredSLCoupling (w : Fin 3 → Fin 3 → ℝ) (ρ ε η : ℝ) (z : Fin 3 → ℂ) :
    Fin 3 → ℂ :=
  fun j ↦
    ε * Complex.exp (Complex.I * (ρ : ℂ)) * ∑ k ∈ Finset.univ.erase j, (w j k : ℂ) * z k +
      η * (-(∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
            (designedAsymWeights w j k l : ℂ) * z k ^ 2 * star (z l)) +
          Complex.exp (Complex.I * ((2 * ρ : ℝ) : ℂ)) *
            ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
              (designedSymWeights w j k l : ℂ) * z k * z l * star (z j))

lemma engineeredSLCoupling_def (w : Fin 3 → Fin 3 → ℝ) (ρ ε η : ℝ) (z : Fin 3 → ℂ) :
    engineeredSLCoupling w ρ ε η z = fun j ↦
      ε * Complex.exp (Complex.I * (ρ : ℂ)) * ∑ k ∈ Finset.univ.erase j, (w j k : ℂ) * z k +
        η * (-(∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
              (designedAsymWeights w j k l : ℂ) * z k ^ 2 * star (z l)) +
            Complex.exp (Complex.I * ((2 * ρ : ℝ) : ℂ)) *
              ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
                (designedSymWeights w j k l : ℂ) * z k * z l * star (z j)) := rfl

@[simp, grind =]
lemma engineeredSLCoupling_apply (w : Fin 3 → Fin 3 → ℝ) (ρ ε η : ℝ) (z : Fin 3 → ℂ) (j : Fin 3) :
    engineeredSLCoupling w ρ ε η z j =
      ε * Complex.exp (Complex.I * (ρ : ℂ)) * ∑ k ∈ Finset.univ.erase j, (w j k : ℂ) * z k +
        η * (-(∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
              (designedAsymWeights w j k l : ℂ) * z k ^ 2 * star (z l)) +
            Complex.exp (Complex.I * ((2 * ρ : ℝ) : ℂ)) *
              ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
                (designedSymWeights w j k l : ℂ) * z k * z l * star (z j)) := rfl

/-- Explicit oscillator-`0` formula for `engineeredSLCoupling` matching `\label{eq:engineered_SL_1}`
verbatim with $w_{0121} = w_{01} w_{12}$, $w_{0212} = w_{02} w_{21}$, and
$w_{0102} = 2 w_{01} w_{02}$. -/
theorem engineeredSLCoupling_zero (w : Fin 3 → Fin 3 → ℝ) (ρ ε η : ℝ) (z : Fin 3 → ℂ) :
    engineeredSLCoupling w ρ ε η z 0 =
      ε * Complex.exp (Complex.I * (ρ : ℂ)) * ((w 0 1 : ℂ) * z 1 + (w 0 2 : ℂ) * z 2) +
        η * (-(((w 0 1 * w 1 2 : ℝ) : ℂ) * z 1 ^ 2 * star (z 2) +
              ((w 0 2 * w 2 1 : ℝ) : ℂ) * z 2 ^ 2 * star (z 1)) +
            Complex.exp (Complex.I * ((2 * ρ : ℝ) : ℂ)) *
              ((2 * w 0 1 * w 0 2 : ℝ) : ℂ) * z 1 * z 2 * star (z 0)) := by
  have he0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
  have he01 : ((Finset.univ.erase (0 : Fin 3)).erase 1 : Finset (Fin 3)) = {2} := by decide
  have he02 : ((Finset.univ.erase (0 : Fin 3)).erase 2 : Finset (Fin 3)) = {1} := by decide
  rw [engineeredSLCoupling_apply, he0, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), ← he0, he01, he02,
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
  simp only [designedAsymWeights_apply, designedSymWeights_apply]
  push_cast; ring

/-- Decomposition of `engineeredSLCoupling` (without self-coupling $w_{jj} = 0$) into linear,
asymmetric cubic, and symmetric cubic couplings. -/
theorem engineeredSLCoupling_eq_mixed {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0)
    (ρ ε η : ℝ) :
    engineeredSLCoupling w ρ ε η =
      fun z ↦ ε • linearSLCoupling w ρ z +
        η • (asymmetricCubicSLCoupling (fun j k l ↦ -designedAsymWeights w j k l) 0 z +
          symmetricCubicSLCoupling (designedSymWeights w) (2 * ρ) z) := by
  ext z j
  have hlin : ∑ k : Fin 3, (w j k : ℂ) * z k = ∑ k ∈ Finset.univ.erase j, (w j k : ℂ) * z k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hw j, Complex.ofReal_zero, zero_mul,
      zero_add]
  simp only [engineeredSLCoupling_apply, Pi.add_apply, Pi.smul_apply, linearSLCoupling_apply,
    asymmetricCubicSLCoupling_apply, symmetricCubicSLCoupling_apply, Complex.real_smul, hlin,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_neg, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- Mixed-order ("1.5") reduced phase velocity for `engineeredSLCoupling`. -/
noncomputable def slEngineeredMixedPhase (p : StuartLandauOscillator) (w : Fin 3 → Fin 3 → ℝ)
    (ρ ε η : ℝ) (θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ p.limitCycleFreq + ε * slLinearPhase1 p w ρ θ j +
    ε ^ 2 * slLinearPhase2 p w ρ θ j +
    η * (slAsymmetricCubicPhase1 p (fun j k l ↦ -designedAsymWeights w j k l) 0 θ j +
      slSymmetricCubicPhase1 p (designedSymWeights w) (2 * ρ) θ j)

lemma slEngineeredMixedPhase_def (p : StuartLandauOscillator) (w : Fin 3 → Fin 3 → ℝ)
    (ρ ε η : ℝ) (θ : Fin 3 → ℝ) :
    slEngineeredMixedPhase p w ρ ε η θ =
      fun j ↦ p.limitCycleFreq + ε * slLinearPhase1 p w ρ θ j +
        ε ^ 2 * slLinearPhase2 p w ρ θ j +
        η * (slAsymmetricCubicPhase1 p (fun j k l ↦ -designedAsymWeights w j k l) 0 θ j +
          slSymmetricCubicPhase1 p (designedSymWeights w) (2 * ρ) θ j) := rfl

@[simp, grind =]
lemma slEngineeredMixedPhase_apply (p : StuartLandauOscillator) (w : Fin 3 → Fin 3 → ℝ)
    (ρ ε η : ℝ) (θ : Fin 3 → ℝ) (j : Fin 3) :
    slEngineeredMixedPhase p w ρ ε η θ j =
      p.limitCycleFreq + ε * slLinearPhase1 p w ρ θ j +
        ε ^ 2 * slLinearPhase2 p w ρ θ j +
        η * (slAsymmetricCubicPhase1 p (fun j k l ↦ -designedAsymWeights w j k l) 0 θ j +
          slSymmetricCubicPhase1 p (designedSymWeights w) (2 * ρ) θ j) := rfl

/-- Residual second-order phase interaction after exact cancellation of all explicit
$(2, -1, -1)$ and $(1, 1, -2)$ nonpairwise harmonics: every remaining term depends only on a
single phase difference $\theta_k - \theta_j$ or $\theta_l - \theta_j$. -/
noncomputable def slEngineeredResidualPhase2 (p : StuartLandauOscillator) (w : Fin 3 → Fin 3 → ℝ)
    (ρ : ℝ) (θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ (1 / (4 * p.a)) *
    ((∑ k ∈ Finset.univ.erase j, w j k * w k j * slMotifDiagC ρ (θ j) (θ k)) -
      (∑ k ∈ Finset.univ.erase j, w j k ^ 2 * slMotifDiagD ρ (θ j) (θ k)) +
      (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        w j k * w k l * Real.sin (θ l - θ j + 2 * ρ)))

lemma slEngineeredResidualPhase2_def (p : StuartLandauOscillator) (w : Fin 3 → Fin 3 → ℝ)
    (ρ : ℝ) (θ : Fin 3 → ℝ) :
    slEngineeredResidualPhase2 p w ρ θ = fun j ↦ (1 / (4 * p.a)) *
      ((∑ k ∈ Finset.univ.erase j, w j k * w k j * slMotifDiagC ρ (θ j) (θ k)) -
        (∑ k ∈ Finset.univ.erase j, w j k ^ 2 * slMotifDiagD ρ (θ j) (θ k)) +
        (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          w j k * w k l * Real.sin (θ l - θ j + 2 * ρ))) := rfl

@[simp, grind =]
lemma slEngineeredResidualPhase2_apply (p : StuartLandauOscillator) (w : Fin 3 → Fin 3 → ℝ)
    (ρ : ℝ) (θ : Fin 3 → ℝ) (j : Fin 3) :
    slEngineeredResidualPhase2 p w ρ θ j = (1 / (4 * p.a)) *
      ((∑ k ∈ Finset.univ.erase j, w j k * w k j * slMotifDiagC ρ (θ j) (θ k)) -
        (∑ k ∈ Finset.univ.erase j, w j k ^ 2 * slMotifDiagD ρ (θ j) (θ k)) +
        (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          w j k * w k l * Real.sin (θ l - θ j + 2 * ρ))) := rfl

/-- General-radius exact EN cancellation theorem: for any straight-isochron supercritical
Stuart–Landau oscillator ($d = 0$, $a > 0$, $c < 0$) and any network weights $w$, setting
$\eta = \varepsilon^2 / (4a R^2)$ cancels all explicit $(2, -1, -1)$ and $(1, 1, -2)$
nonpairwise harmonics in `slEngineeredMixedPhase`, leaving purely pairwise second-order phase
interactions `slEngineeredResidualPhase2`. -/
theorem slEngineeredMixedPhase_eq_pairwise_residual_generalRadius {p : StuartLandauOscillator}
    (hd : p.d = 0) (w : Fin 3 → Fin 3 → ℝ) (ρ ε : ℝ) (θ : Fin 3 → ℝ) :
    slEngineeredMixedPhase p w ρ ε (ε ^ 2 / (4 * p.a * p.limitCycleRadius ^ 2)) θ =
      fun j ↦ p.limitCycleFreq + ε * slLinearPhase1 p w ρ θ j +
        ε ^ 2 * slEngineeredResidualPhase2 p w ρ θ j := by
  ext j
  have hR : p.limitCycleRadius ≠ 0 := limitCycleRadius_ne_zero p
  have hpref : (ε ^ 2 / (4 * p.a * p.limitCycleRadius ^ 2)) * (p.limitCycleRadius ^ 2 * 1) =
      ε ^ 2 * (1 / (4 * p.a)) := by
    calc
      (ε ^ 2 / (4 * p.a * p.limitCycleRadius ^ 2)) * (p.limitCycleRadius ^ 2 * 1)
        = (ε ^ 2 * (1 / (4 * p.a))) * (p.limitCycleRadius ^ 2 / p.limitCycleRadius ^ 2) := by
          ring
      _ = ε ^ 2 * (1 / (4 * p.a)) := by rw [div_self (pow_ne_zero 2 hR), mul_one]
  simp only [slEngineeredMixedPhase_apply, slLinearPhase2_apply,
    slAsymmetricCubicPhase1_apply, slSymmetricCubicPhase1_apply, slEngineeredResidualPhase2_apply,
    slMotifPathC_def, slMotifSymD_def, phaseGain_of_d_eq_zero hd, phaseShift_of_d_eq_zero hd,
    designedAsymWeights_apply, designedSymWeights_apply, add_zero]
  rw [mul_add, ← mul_assoc, ← mul_assoc, hpref]
  have hasym :
      (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          -(w j k * w k l) * Real.sin (2 * θ k - θ l - θ j)) =
        -(∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          w j k * w k l * Real.sin (2 * θ k - θ l - θ j)) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  rw [hasym]
  have hsplitC :
      (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          w j k * w k l *
            (Real.sin (θ l - θ j + 2 * ρ) + Real.sin (2 * θ k - θ l - θ j))) =
        (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
            w j k * w k l * Real.sin (θ l - θ j + 2 * ρ)) +
          (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
            w j k * w k l * Real.sin (2 * θ k - θ l - θ j)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplitC]
  rw [← mul_assoc _ (p.limitCycleRadius ^ 2 * 1), hpref]
  ring

/-- Unit-radius ($a = -c$, $d = 0$) exact EN cancellation theorem under the design scaling
$\eta = \varepsilon^2 / (4a)$. -/
theorem slEngineeredMixedPhase_eq_pairwise_residual {p : StuartLandauOscillator} (hd : p.d = 0)
    (hR : p.a = -p.c) (w : Fin 3 → Fin 3 → ℝ) (ρ ε : ℝ) (θ : Fin 3 → ℝ) :
    slEngineeredMixedPhase p w ρ ε (ε ^ 2 / (4 * p.a)) θ =
      fun j ↦ p.limitCycleFreq + ε * slLinearPhase1 p w ρ θ j +
        ε ^ 2 * slEngineeredResidualPhase2 p w ρ θ j := by
  have hsq : p.limitCycleRadius ^ 2 = 1 := by
    rw [sq_limitCycleRadius, hR, neg_neg, div_self p.c_ne_zero]
  have h := slEngineeredMixedPhase_eq_pairwise_residual_generalRadius hd w ρ ε θ
  rwa [hsq, mul_one] at h

/-- Asymptotic $O(\varepsilon^3)$ conjugacy residual theorem for the engineered Stuart–Landau
network under the design scaling $\eta = \varepsilon^2 / (4a)$. -/
theorem isBigO_conjugacyResidual_engineeredSL {p : StuartLandauOscillator} (hd : p.d = 0)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0) (ρ : ℝ) (θ : Fin 3 → ℝ) :
    (fun ε : ℝ ↦
      conjugacyResidual
        (fun z ↦ stuartLandauNetworkField 3 p z +
          engineeredSLCoupling w ρ ε (ε ^ 2 / (4 * p.a)) z)
        (fun ϑ ↦ stuartLandauTorus 3 p ϑ + ε • slLinearEmbedding1 p w ρ ϑ +
          ε ^ 2 • slLinearEmbedding2 p w ρ ϑ +
          (ε ^ 2 / (4 * p.a)) •
            (slCubicEmbedding1 p
                (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0 ϑ +
              slCubicEmbedding1 p (symmetricCubicWeights (designedSymWeights w)) (2 * ρ) ϑ))
        (slEngineeredMixedPhase p w ρ ε (ε ^ 2 / (4 * p.a))) θ)
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  let G₂ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z ↦
    asymmetricCubicSLCoupling (fun j k l ↦ -designedAsymWeights w j k l) 0 z +
      symmetricCubicSLCoupling (designedSymWeights w) (2 * ρ) z
  let e₁Nln : (Fin 3 → ℝ) → (Fin 3 → ℂ) := fun ϑ ↦
    slCubicEmbedding1 p (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0 ϑ +
      slCubicEmbedding1 p (symmetricCubicWeights (designedSymWeights w)) (2 * ρ) ϑ
  let f₁Nln : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ϑ ↦
    slAsymmetricCubicPhase1 p (fun j k l ↦ -designedAsymWeights w j k l) 0 ϑ +
      slSymmetricCubicPhase1 p (designedSymWeights w) (2 * ρ) ϑ
  have hfield (ε : ℝ) :
      (fun z ↦ stuartLandauNetworkField 3 p z +
          engineeredSLCoupling w ρ ε (ε ^ 2 / (4 * p.a)) z) =
        mixedPerturbationField (stuartLandauNetworkField 3 p) (linearSLCoupling w ρ) G₂ ε
          ((1 / (4 * p.a)) * ε ^ 2) := by
    ext z j
    rw [engineeredSLCoupling_eq_mixed hw]
    simp only [mixedPerturbationField_apply, Pi.add_apply, Pi.smul_apply, G₂,
      one_div_mul_eq_div]
    ring
  have hf_eq (ε : ℝ) :
      slEngineeredMixedPhase p w ρ ε (ε ^ 2 / (4 * p.a)) =
        fun ϑ ↦ (fun _ : Fin 3 ↦ p.limitCycleFreq) + ε • slLinearPhase1 p w ρ ϑ +
          ε ^ 2 • slLinearPhase2 p w ρ ϑ + ((1 / (4 * p.a)) * ε ^ 2) • f₁Nln ϑ := by
    ext ϑ j
    simp only [slEngineeredMixedPhase_apply, f₁Nln, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      one_div_mul_eq_div]
  have he_eq (ε : ℝ) :
      (fun ϑ ↦ stuartLandauTorus 3 p ϑ + ε • slLinearEmbedding1 p w ρ ϑ +
          ε ^ 2 • slLinearEmbedding2 p w ρ ϑ +
          (ε ^ 2 / (4 * p.a)) •
            (slCubicEmbedding1 p
                (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0 ϑ +
              slCubicEmbedding1 p (symmetricCubicWeights (designedSymWeights w)) (2 * ρ) ϑ)) =
        fun ϑ ↦ stuartLandauTorus 3 p ϑ + ε • slLinearEmbedding1 p w ρ ϑ +
          ε ^ 2 • slLinearEmbedding2 p w ρ ϑ + ((1 / (4 * p.a)) * ε ^ 2) • e₁Nln ϑ :=
    funext fun ϑ ↦ by dsimp only [e₁Nln]; rw [one_div_mul_eq_div]
  simp_rw [hfield, hf_eq, he_eq]
  have hG₂ : ContDiff ℝ 1 G₂ :=
    ((contDiff_asymmetricCubicSLCoupling _ 0).add
      (contDiff_symmetricCubicSLCoupling _ (2 * ρ))).of_le (by simp)
  have hd1 : DifferentiableAt ℝ
      (slCubicEmbedding1 p
        (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0) θ := by
    rw [show slCubicEmbedding1 p
        (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0 =
        fun ϑ ↦ slNetworkNormal 3 p ϑ
          (slCubicNormalCoord1 p
            (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0 ϑ) by
      ext ϑ j; rw [slCubicEmbedding1_apply]]
    have hnorm : HasFDerivAt (slNetworkNormal 3 p) (fderiv ℝ (slNetworkNormal 3 p) θ) θ :=
      (differentiableAt_slNetworkNormal 3 p θ).hasFDerivAt
    have hcoord := ((contDiff_slCubicNormalCoord1 p
      (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0).differentiable
      (by simp) θ).hasFDerivAt
    exact (HasFDerivAt.clm_apply hnorm hcoord).differentiableAt
  have hd2 : DifferentiableAt ℝ
      (slCubicEmbedding1 p (symmetricCubicWeights (designedSymWeights w)) (2 * ρ)) θ := by
    rw [show slCubicEmbedding1 p (symmetricCubicWeights (designedSymWeights w)) (2 * ρ) =
        fun ϑ ↦ slNetworkNormal 3 p ϑ
          (slCubicNormalCoord1 p (symmetricCubicWeights (designedSymWeights w)) (2 * ρ) ϑ) by
      ext ϑ j; rw [slCubicEmbedding1_apply]]
    have hnorm : HasFDerivAt (slNetworkNormal 3 p) (fderiv ℝ (slNetworkNormal 3 p) θ) θ :=
      (differentiableAt_slNetworkNormal 3 p θ).hasFDerivAt
    have hcoord := ((contDiff_slCubicNormalCoord1 p
      (symmetricCubicWeights (designedSymWeights w)) (2 * ρ)).differentiable
      (by simp) θ).hasFDerivAt
    exact (HasFDerivAt.clm_apply hnorm hcoord).differentiableAt
  have he₁Nln_diff : DifferentiableAt ℝ e₁Nln θ := hd1.add hd2
  have hhom₁Nln :
      homologicalLHS (stuartLandauNetworkField 3 p) (stuartLandauTorus 3 p)
          (fun _ _ ↦ p.limitCycleFreq) e₁Nln f₁Nln θ =
        inhomogeneity1 G₂ (stuartLandauTorus 3 p) θ := by
    have h1 := homologicalLHS_stuartLandau_cubic1 p
      (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0 θ
    have h2 := homologicalLHS_stuartLandau_cubic1 p
      (symmetricCubicWeights (designedSymWeights w)) (2 * ρ) θ
    rw [cubicSLCoupling_asymmetricCubicWeights, slCubicPhase1_asymmetricCubicWeights] at h1
    rw [cubicSLCoupling_symmetricCubicWeights, slCubicPhase1_symmetricCubicWeights] at h2
    have hfderiv_e1 : fderiv ℝ e₁Nln θ =
        fderiv ℝ (slCubicEmbedding1 p
          (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0) θ +
          fderiv ℝ (slCubicEmbedding1 p
            (symmetricCubicWeights (designedSymWeights w)) (2 * ρ)) θ :=
      (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
    rw [homologicalLHS_apply, hfderiv_e1, inhomogeneity1_apply]
    simp only [e₁Nln, f₁Nln, G₂, add_apply, map_add]
    have hsum :
        (fderiv ℝ (slCubicEmbedding1 p
            (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0) θ
            (fun _ ↦ p.limitCycleFreq) +
          fderiv ℝ (slCubicEmbedding1 p
            (symmetricCubicWeights (designedSymWeights w)) (2 * ρ)) θ
            (fun _ ↦ p.limitCycleFreq)) -
          (fderiv ℝ (stuartLandauNetworkField 3 p) (stuartLandauTorus 3 p θ)
              (slCubicEmbedding1 p
                (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0 θ) +
            fderiv ℝ (stuartLandauNetworkField 3 p) (stuartLandauTorus 3 p θ)
              (slCubicEmbedding1 p
                (symmetricCubicWeights (designedSymWeights w)) (2 * ρ) θ)) +
          (fderiv ℝ (stuartLandauTorus 3 p) θ
              (slAsymmetricCubicPhase1 p (fun j k l ↦ -designedAsymWeights w j k l) 0 θ) +
            fderiv ℝ (stuartLandauTorus 3 p) θ
              (slSymmetricCubicPhase1 p (designedSymWeights w) (2 * ρ) θ)) =
        homologicalLHS (stuartLandauNetworkField 3 p) (stuartLandauTorus 3 p)
            (fun _ _ ↦ p.limitCycleFreq)
            (slCubicEmbedding1 p
              (asymmetricCubicWeights (fun j k l ↦ -designedAsymWeights w j k l)) 0)
            (slAsymmetricCubicPhase1 p (fun j k l ↦ -designedAsymWeights w j k l) 0) θ +
          homologicalLHS (stuartLandauNetworkField 3 p) (stuartLandauTorus 3 p)
            (fun _ _ ↦ p.limitCycleFreq)
            (slCubicEmbedding1 p (symmetricCubicWeights (designedSymWeights w)) (2 * ρ))
            (slSymmetricCubicPhase1 p (designedSymWeights w) (2 * ρ)) θ := by
      simp only [homologicalLHS_apply]; abel
    rw [hsum, h1, h2, inhomogeneity1_apply, inhomogeneity1_apply]
  exact isBigO_conjugacyResidual_mixedOrder_general (1 / (4 * p.a))
    ((contDiff_stuartLandauNetworkField 3 p).of_le (by simp))
    ((contDiff_linearSLCoupling w ρ).of_le (by simp)) hG₂
    (hasFDerivAt_stuartLandauTorus 3 p θ).differentiableAt
    ((contDiff_slLinearEmbedding1 p w ρ).differentiable (by simp) θ)
    ((contDiff_slLinearEmbedding2 p w ρ).differentiable (by simp) θ)
    he₁Nln_diff (conjugacyResidual_stuartLandauNetwork_eq_zero 3 p θ)
    (homologicalLHS_stuartLandau_linear1 p w ρ θ)
    (homologicalLHS_stuartLandau_linear2 hd hw ρ θ) hhom₁Nln

end CouplingDesign

end Papers.arxiv_2609_20632
