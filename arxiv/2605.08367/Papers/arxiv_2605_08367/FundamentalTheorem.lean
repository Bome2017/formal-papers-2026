module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Maksimović, Velichka Milousheva,
   "Canonical parameters on marginally trapped surfaces in the Minkowski 4-space",
   arXiv:2605.08367 (v1), https://arxiv.org/abs/2605.08367. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08367.BonnetTheorem
public import Papers.arxiv_2605_08367.CanonicalParameters

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental Theorem in Terms of Canonical Principal Parameters

This module formalizes Section 4 (lines 442–602) of Miroslav Maksimović and Velichka Milousheva,
*"Canonical parameters on marginally trapped surfaces in the Minkowski 4-space"*
(`arXiv:2605.08367v1`), under standard Lean axioms on top of
`Papers.arxiv_2605_08367.CanonicalParameters` and
`Papers.arxiv_2605_08367.BonnetTheorem`:

1. Boundary functions $g_1(u)$ and $g_2(v)$ (`canonG1`, `canonG2`, `\eqref{eq:g1&g2}`) and the
   forward slice identities for a surface parametrized by canonical principal parameters.
2. The linear Goursat / Cauchy system (`SatisfiesCanonCauchyOn`,
   `\eqref{eq:4.1}`–`\eqref{eq:4.1-i}`) and its uniqueness theorem
   (`goursat_unique_of_satisfiesCanonCauchyOn`) proved via a weighted maximum estimate on compact
   rectangles.
3. The two second-order compatibility PDEs (`SatisfiesCanonCompatOn`, `\eqref{eq:4.3}`), together
   with Schwarz-symmetry expansions of $(\ln(|\Psi|/|\Phi|))_{uv}$.
4. Reconstruction of $\gamma_1, \gamma_2, \beta_1, \beta_2$ (`canonGamma1`–`canonBeta2`,
   `\eqref{eq:3.7}`–`\eqref{eq:3.7-a}`), algebraic verification of all six equations of
   `SatisfiesBasicSystemOn` (`satisfiesBasicSystemOn_of_canonSystem`), and the positivity
   inequalities (`canon_positivity_ineq_u`, `canon_positivity_ineq_v`).
5. Theorem 4.1 (`fundamentalTheorem_canonicalParameters_exists`,
   `fundamentalTheorem_canonicalParameters_unique`, `fundamentalTheorem_canonicalParameters`):
   local existence and uniqueness up to rigid motion in
   $\mathbb{R}^4_1$ of a marginally trapped surface of general type parametrized by canonical
   principal parameters with prescribed geometric functions $\nu, \lambda, \mu$.

## Main declarations

- `Papers.arxiv_2605_08367.canonG1`, `Papers.arxiv_2605_08367.canonG2`,
  `Papers.arxiv_2605_08367.sqrt_firstFundE_div_sqrt_firstFundG_sliceV`,
  `Papers.arxiv_2605_08367.sqrt_firstFundE_sliceV_eq_canonG1`,
  `Papers.arxiv_2605_08367.sqrt_firstFundG_sliceU_eq_canonG2`
- `Papers.arxiv_2605_08367.SatisfiesCanonCauchyOn`,
  `Papers.arxiv_2605_08367.satisfiesCanonCauchyOn_of_isCanonicalPrincipalParamOn`,
  `Papers.arxiv_2605_08367.goursat_unique_of_satisfiesCanonCauchyOn`
- `Papers.arxiv_2605_08367.SatisfiesCanonCompatOn`,
  `Papers.arxiv_2605_08367.partialV_partialU_log_abs_div`,
  `Papers.arxiv_2605_08367.partialV_partialU_log_abs_div_eq_partialU_partialV`
- `Papers.arxiv_2605_08367.canonGamma1`, `Papers.arxiv_2605_08367.canonGamma2`,
  `Papers.arxiv_2605_08367.canonBeta1`, `Papers.arxiv_2605_08367.canonBeta2`,
  `Papers.arxiv_2605_08367.satisfiesBasicSystemOn_of_canonSystem`,
  `Papers.arxiv_2605_08367.canon_positivity_ineq_u`,
  `Papers.arxiv_2605_08367.canon_positivity_ineq_v`
- `Papers.arxiv_2605_08367.fundamentalTheorem_canonicalParameters_exists`,
  `Papers.arxiv_2605_08367.fundamentalTheorem_canonicalParameters_unique`,
  `Papers.arxiv_2605_08367.fundamentalTheorem_canonicalParameters`

## Source correspondence

- `canpmts.tex`, Section 4 (lines 442–602):
  - Boundary identities and `\eqref{eq:g1&g2}` (lines 454–480): `canonG1`, `canonG2`,
    `sqrt_firstFundE_div_sqrt_firstFundG_sliceV`, `sqrt_firstFundE_sliceV_eq_canonG1`,
    `sqrt_firstFundG_sliceU_eq_canonG2`
  - Cauchy problem `\eqref{eq:4.1}`–`\eqref{eq:4.1-i}` and compatibility system `\eqref{eq:4.3}`
    (lines 486–535): `SatisfiesCanonCauchyOn`, `goursat_unique_of_satisfiesCanonCauchyOn`,
    `SatisfiesCanonCompatOn`
  - Reconstructed invariants `\eqref{eq:3.7}`–`\eqref{eq:3.7-a}`, basic system verification, and
    positivity inequalities (lines 541–595): `canonGamma1`–`canonBeta2`,
    `satisfiesBasicSystemOn_of_canonSystem`, `canon_positivity_ineq_u`, `canon_positivity_ineq_v`
  - Theorem 4.1 `\label{eq:MainTheorem}` (lines 486–602):
    `fundamentalTheorem_canonicalParameters_exists`,
    `fundamentalTheorem_canonicalParameters_unique`, `fundamentalTheorem_canonicalParameters`

## Formalization Notes

None in Section 4 (lines 442–602).
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2605_08367

section BoundaryFunctions

/-- First canonical boundary function
$g_1(u) = \exp\bigl(\int_{u_0}^u (e^{c_2 - c_1}\phi_3 + \phi_4)(t, v_0)\,dt - c_1\bigr)$
(`\eqref{eq:g1&g2}`). -/
noncomputable def canonG1 (ν lam μ : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (c₁ c₂ u : ℝ) : ℝ :=
  Real.exp
    ((∫ t in p₀.1..u,
      (Real.exp (c₂ - c₁) * phi3 ν lam μ (t, p₀.2) + phi4 ν lam μ (t, p₀.2))) - c₁)

/-- Second canonical boundary function
$g_2(v) = \exp\bigl(\int_{v_0}^v (\phi_1 + e^{c_1 - c_2}\phi_2)(u_0, t)\,dt - c_2\bigr)$
(`\eqref{eq:g1&g2}`). -/
noncomputable def canonG2 (ν lam μ : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (c₁ c₂ v : ℝ) : ℝ :=
  Real.exp
    ((∫ t in p₀.2..v,
      (phi1 ν lam μ (p₀.1, t) + Real.exp (c₁ - c₂) * phi2 ν lam μ (p₀.1, t))) - c₂)

/-- Definitional unfolding of `canonG1`. -/
theorem canonG1_def (ν lam μ : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (c₁ c₂ u : ℝ) :
    canonG1 ν lam μ p₀ c₁ c₂ u =
      Real.exp
        ((∫ t in p₀.1..u,
          (Real.exp (c₂ - c₁) * phi3 ν lam μ (t, p₀.2) + phi4 ν lam μ (t, p₀.2))) - c₁) := by
  rfl

/-- Definitional unfolding of `canonG2`. -/
theorem canonG2_def (ν lam μ : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (c₁ c₂ v : ℝ) :
    canonG2 ν lam μ p₀ c₁ c₂ v =
      Real.exp
        ((∫ t in p₀.2..v,
          (phi1 ν lam μ (p₀.1, t) + Real.exp (c₁ - c₂) * phi2 ν lam μ (p₀.1, t))) - c₂) := by
  rfl

/-- Strict positivity of `canonG1`. -/
theorem canonG1_pos (ν lam μ : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (c₁ c₂ u : ℝ) :
    0 < canonG1 ν lam μ p₀ c₁ c₂ u :=
  Real.exp_pos _

/-- Strict positivity of `canonG2`. -/
theorem canonG2_pos (ν lam μ : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (c₁ c₂ v : ℝ) :
    0 < canonG2 ν lam μ p₀ c₁ c₂ v :=
  Real.exp_pos _

/-- Basepoint evaluation $g_1(u_0) = e^{-c_1}$. -/
@[simp] theorem canonG1_base (ν lam μ : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (c₁ c₂ : ℝ) :
    canonG1 ν lam μ p₀ c₁ c₂ p₀.1 = Real.exp (-c₁) := by
  rw [canonG1_def, intervalIntegral.integral_same, zero_sub]

/-- Basepoint evaluation $g_2(v_0) = e^{-c_2}$. -/
@[simp] theorem canonG2_base (ν lam μ : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (c₁ c₂ : ℝ) :
    canonG2 ν lam μ p₀ c₁ c₂ p₀.2 = Real.exp (-c₂) := by
  rw [canonG2_def, intervalIntegral.integral_same, zero_sub]

private lemma sqrt_firstFundE_sliceV_eq_exp_integral {z : ℝ × ℝ → Minkowski31} {I J : Set ℝ}
    {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} (hz : IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀ c₁ c₂)
    {u : ℝ} (hu : u ∈ I) :
    Real.sqrt (firstFundE z (u, p₀.2)) =
      Real.exp ((∫ s in p₀.1..u, canonBeta z (s, p₀.2)) - c₁) := by
  obtain ⟨-, -, hp₀, hcan⟩ := isCanonicalPrincipalParamOn_iff.mp hz
  have hphi := (hcan (u, p₀.2) ⟨hu, hp₀.2⟩).1
  rw [canonPhi_def] at hphi
  simp only [intervalIntegral.integral_same, neg_zero, zero_sub] at hphi
  have h1 : Real.sqrt (firstFundE z (u, p₀.2)) *
      (Real.exp (-(∫ s in p₀.1..u, canonBeta z (s, p₀.2)) + c₁) *
        Real.exp ((∫ s in p₀.1..u, canonBeta z (s, p₀.2)) - c₁)) =
      1 * Real.exp ((∫ s in p₀.1..u, canonBeta z (s, p₀.2)) - c₁) := by
    rw [← mul_assoc, hphi]
  rw [← Real.exp_add, show -(∫ s in p₀.1..u, canonBeta z (s, p₀.2)) + c₁ +
      ((∫ s in p₀.1..u, canonBeta z (s, p₀.2)) - c₁) = 0 by ring,
    Real.exp_zero, mul_one, one_mul] at h1
  exact h1

private lemma sqrt_firstFundG_sliceV_eq_exp_integral {z : ℝ × ℝ → Minkowski31} {I J : Set ℝ}
    {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} (hz : IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀ c₁ c₂)
    {u : ℝ} (hu : u ∈ I) :
    Real.sqrt (firstFundG z (u, p₀.2)) =
      Real.exp ((∫ s in p₀.1..u, canonBeta z (s, p₀.2)) - c₂) := by
  obtain ⟨-, -, hp₀, hcan⟩ := isCanonicalPrincipalParamOn_iff.mp hz
  have hpsi := (hcan (u, p₀.2) ⟨hu, hp₀.2⟩).2
  rw [canonPsi_def] at hpsi
  simp only [intervalIntegral.integral_same, sub_zero] at hpsi
  have h1 : Real.sqrt (firstFundG z (u, p₀.2)) *
      (Real.exp (-(∫ s in p₀.1..u, canonBeta z (s, p₀.2)) + c₂) *
        Real.exp ((∫ s in p₀.1..u, canonBeta z (s, p₀.2)) - c₂)) =
      1 * Real.exp ((∫ s in p₀.1..u, canonBeta z (s, p₀.2)) - c₂) := by
    rw [← mul_assoc, hpsi]
  rw [← Real.exp_add, show -(∫ s in p₀.1..u, canonBeta z (s, p₀.2)) + c₂ +
      ((∫ s in p₀.1..u, canonBeta z (s, p₀.2)) - c₂) = 0 by ring,
    Real.exp_zero, mul_one, one_mul] at h1
  exact h1

private lemma sqrt_firstFundE_sliceU_eq_exp_integral {z : ℝ × ℝ → Minkowski31} {I J : Set ℝ}
    {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} (hz : IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀ c₁ c₂)
    {v : ℝ} (hv : v ∈ J) :
    Real.sqrt (firstFundE z (p₀.1, v)) =
      Real.exp ((∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) - c₁) := by
  obtain ⟨-, -, hp₀, hcan⟩ := isCanonicalPrincipalParamOn_iff.mp hz
  have hphi := (hcan (p₀.1, v) ⟨hp₀.1, hv⟩).1
  rw [canonPhi_def] at hphi
  simp only [intervalIntegral.integral_same, sub_zero] at hphi
  have h1 : Real.sqrt (firstFundE z (p₀.1, v)) *
      (Real.exp (-(∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) + c₁) *
        Real.exp ((∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) - c₁)) =
      1 * Real.exp ((∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) - c₁) := by
    rw [← mul_assoc, hphi]
  rw [← Real.exp_add, show -(∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) + c₁ +
      ((∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) - c₁) = 0 by ring,
    Real.exp_zero, mul_one, one_mul] at h1
  exact h1

private lemma sqrt_firstFundG_sliceU_eq_exp_integral {z : ℝ × ℝ → Minkowski31} {I J : Set ℝ}
    {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} (hz : IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀ c₁ c₂)
    {v : ℝ} (hv : v ∈ J) :
    Real.sqrt (firstFundG z (p₀.1, v)) =
      Real.exp ((∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) - c₂) := by
  obtain ⟨-, -, hp₀, hcan⟩ := isCanonicalPrincipalParamOn_iff.mp hz
  have hpsi := (hcan (p₀.1, v) ⟨hp₀.1, hv⟩).2
  rw [canonPsi_def] at hpsi
  simp only [intervalIntegral.integral_same, neg_zero, zero_sub] at hpsi
  have h1 : Real.sqrt (firstFundG z (p₀.1, v)) *
      (Real.exp (-(∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) + c₂) *
        Real.exp ((∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) - c₂)) =
      1 * Real.exp ((∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) - c₂) := by
    rw [← mul_assoc, hpsi]
  rw [← Real.exp_add, show -(∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) + c₂ +
      ((∫ t in p₀.2..v, canonAlpha z (p₀.1, t)) - c₂) = 0 by ring,
    Real.exp_zero, mul_one, one_mul] at h1
  exact h1

/-- Constant metric ratio $\sqrt{E(u, v_0)} / \sqrt{G(u, v_0)} = e^{c_2 - c_1}$ along the
horizontal base slice $v = v_0$ under canonical principal parameters. -/
theorem sqrt_firstFundE_div_sqrt_firstFundG_sliceV {z : ℝ × ℝ → Minkowski31} {I J : Set ℝ}
    {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} (hz : IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀ c₁ c₂) :
    ∀ u ∈ I,
      Real.sqrt (firstFundE z (u, p₀.2)) / Real.sqrt (firstFundG z (u, p₀.2)) =
        Real.exp (c₂ - c₁) := by
  intro u hu
  rw [sqrt_firstFundE_sliceV_eq_exp_integral hz hu, sqrt_firstFundG_sliceV_eq_exp_integral hz hu,
    ← Real.exp_sub]
  congr 1; ring

/-- Constant metric ratio $\sqrt{G(u_0, v)} / \sqrt{E(u_0, v)} = e^{c_1 - c_2}$ along the
vertical base slice $u = u_0$ under canonical principal parameters. -/
theorem sqrt_firstFundG_div_sqrt_firstFundE_sliceU {z : ℝ × ℝ → Minkowski31} {I J : Set ℝ}
    {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} (hz : IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀ c₁ c₂) :
    ∀ v ∈ J,
      Real.sqrt (firstFundG z (p₀.1, v)) / Real.sqrt (firstFundE z (p₀.1, v)) =
        Real.exp (c₁ - c₂) := by
  intro v hv
  rw [sqrt_firstFundG_sliceU_eq_exp_integral hz hv, sqrt_firstFundE_sliceU_eq_exp_integral hz hv,
    ← Real.exp_sub]
  congr 1; ring

/-- Forward boundary identity $\sqrt{E(u, v_0)} = g_1(u)$ under canonical principal parameters on
a rectangle `I ×ˢ J` with convex `I`. -/
theorem sqrt_firstFundE_sliceV_eq_canonG1 {z : ℝ × ℝ → Minkowski31} {I J : Set ℝ}
    (hI_conv : Convex ℝ I) {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ}
    (hz : IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀ c₁ c₂) :
    ∀ u ∈ I,
      Real.sqrt (firstFundE z (u, p₀.2)) =
        canonG1 (geomNu z) (geomLambda z) (geomMu z) p₀ c₁ c₂ u := by
  obtain ⟨-, -, hp₀, -⟩ := isCanonicalPrincipalParamOn_iff.mp hz
  intro u hu
  rw [sqrt_firstFundE_sliceV_eq_exp_integral hz hu, canonG1_def]
  congr 2
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have htI : t ∈ I := hI_conv.ordConnected.uIcc_subset hp₀.1 hu ht
  rw [canonBeta_def, sqrt_firstFundE_div_sqrt_firstFundG_sliceV hz t htI, mul_comm]

/-- Forward boundary identity $\sqrt{G(u_0, v)} = g_2(v)$ under canonical principal parameters on
a rectangle `I ×ˢ J` with convex `J`. -/
theorem sqrt_firstFundG_sliceU_eq_canonG2 {z : ℝ × ℝ → Minkowski31} {I J : Set ℝ}
    (hJ_conv : Convex ℝ J) {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ}
    (hz : IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀ c₁ c₂) :
    ∀ v ∈ J,
      Real.sqrt (firstFundG z (p₀.1, v)) =
        canonG2 (geomNu z) (geomLambda z) (geomMu z) p₀ c₁ c₂ v := by
  obtain ⟨-, -, hp₀, -⟩ := isCanonicalPrincipalParamOn_iff.mp hz
  intro v hv
  rw [sqrt_firstFundG_sliceU_eq_exp_integral hz hv, canonG2_def]
  congr 2
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have htJ : t ∈ J := hJ_conv.ordConnected.uIcc_subset hp₀.2 hv ht
  rw [canonAlpha_def, sqrt_firstFundG_div_sqrt_firstFundE_sliceU hz t htJ, mul_comm (Real.exp _)]

end BoundaryFunctions

section GoursatSystem

/-- The linear Goursat / Cauchy boundary value problem (`\eqref{eq:4.1}`–`\eqref{eq:4.1-i}`)
for $(\Phi, \Psi)$ associated to geometric functions $(\nu, \lambda, \mu)$ on `I ×ˢ J`. -/
def SatisfiesCanonCauchyOn (ν lam μ Φ Ψ : ℝ × ℝ → ℝ) (I J : Set ℝ)
    (p₀ : ℝ × ℝ) (c₁ c₂ : ℝ) : Prop :=
  (∀ p ∈ I ×ˢ J, partialV Φ p = phi1 ν lam μ p * Φ p + phi2 ν lam μ p * Ψ p) ∧
  (∀ p ∈ I ×ˢ J, partialU Ψ p = phi3 ν lam μ p * Φ p + phi4 ν lam μ p * Ψ p) ∧
  (∀ u ∈ I, Φ (u, p₀.2) = canonG1 ν lam μ p₀ c₁ c₂ u) ∧
  (∀ v ∈ J, Ψ (p₀.1, v) = canonG2 ν lam μ p₀ c₁ c₂ v)

/-- Definitional unfolding of `SatisfiesCanonCauchyOn`. -/
theorem satisfiesCanonCauchyOn_def (ν lam μ Φ Ψ : ℝ × ℝ → ℝ) (I J : Set ℝ)
    (p₀ : ℝ × ℝ) (c₁ c₂ : ℝ) :
    SatisfiesCanonCauchyOn ν lam μ Φ Ψ I J p₀ c₁ c₂ =
      ((∀ p ∈ I ×ˢ J, partialV Φ p = phi1 ν lam μ p * Φ p + phi2 ν lam μ p * Ψ p) ∧
        (∀ p ∈ I ×ˢ J, partialU Ψ p = phi3 ν lam μ p * Φ p + phi4 ν lam μ p * Ψ p) ∧
        (∀ u ∈ I, Φ (u, p₀.2) = canonG1 ν lam μ p₀ c₁ c₂ u) ∧
        (∀ v ∈ J, Ψ (p₀.1, v) = canonG2 ν lam μ p₀ c₁ c₂ v)) := by
  rfl

@[simp, grind =] theorem satisfiesCanonCauchyOn_iff {ν lam μ Φ Ψ : ℝ × ℝ → ℝ}
    {I J : Set ℝ} {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} :
    SatisfiesCanonCauchyOn ν lam μ Φ Ψ I J p₀ c₁ c₂ ↔
      (∀ p ∈ I ×ˢ J, partialV Φ p = phi1 ν lam μ p * Φ p + phi2 ν lam μ p * Ψ p) ∧
      (∀ p ∈ I ×ˢ J, partialU Ψ p = phi3 ν lam μ p * Φ p + phi4 ν lam μ p * Ψ p) ∧
      (∀ u ∈ I, Φ (u, p₀.2) = canonG1 ν lam μ p₀ c₁ c₂ u) ∧
      (∀ v ∈ J, Ψ (p₀.1, v) = canonG2 ν lam μ p₀ c₁ c₂ v) := by
  exact Iff.rfl

/-- Domain restriction of `SatisfiesCanonCauchyOn` to a sub-rectangle `I' ×ˢ J' ⊆ I ×ˢ J`. -/
theorem SatisfiesCanonCauchyOn.mono {ν lam μ Φ Ψ : ℝ × ℝ → ℝ} {I J I' J' : Set ℝ}
    {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} (h : SatisfiesCanonCauchyOn ν lam μ Φ Ψ I J p₀ c₁ c₂)
    (hI : I' ⊆ I) (hJ : J' ⊆ J) :
    SatisfiesCanonCauchyOn ν lam μ Φ Ψ I' J' p₀ c₁ c₂ :=
  ⟨fun p hp ↦ h.1 p ⟨hI hp.1, hJ hp.2⟩,
   fun p hp ↦ h.2.1 p ⟨hI hp.1, hJ hp.2⟩,
   fun u hu ↦ h.2.2.1 u (hI hu),
   fun v hv ↦ h.2.2.2 v (hJ hv)⟩

/-- Forward realization: the metric scales $(\sqrt{E}, \sqrt{G})$ of a surface in canonical
principal parameters satisfy the Goursat / Cauchy system `SatisfiesCanonCauchyOn`. -/
theorem satisfiesCanonCauchyOn_of_isCanonicalPrincipalParamOn {z : ℝ × ℝ → Minkowski31}
    {I J : Set ℝ} (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J) {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ}
    (hz : IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀ c₁ c₂) :
    SatisfiesCanonCauchyOn (geomNu z) (geomLambda z) (geomMu z)
      (fun q ↦ Real.sqrt (firstFundE z q)) (fun q ↦ Real.sqrt (firstFundG z q))
      I J p₀ c₁ c₂ := by
  obtain ⟨hz_pp, hz_gen, -, -⟩ := isCanonicalPrincipalParamOn_iff.mp hz
  exact ⟨fun _ hp ↦ hz_pp.partialV_sqrt_firstFundE_eq_phi hz_gen hp,
    fun _ hp ↦ hz_pp.partialU_sqrt_firstFundG_eq_phi hz_gen hp,
    sqrt_firstFundE_sliceV_eq_canonG1 hI_conv hz,
    sqrt_firstFundG_sliceU_eq_canonG2 hJ_conv hz⟩

private lemma abs_integral_le_of_exp_bound {a b c S : ℝ} {f : ℝ → ℝ} (hS : 0 ≤ S)
    (hf_cont : ContinuousOn f (Set.uIcc a b))
    (hf_bound : ∀ t ∈ Set.uIcc a b, |f t| ≤ c * Real.exp (c * |t - a|) * S) :
    |∫ t in a..b, f t| ≤ S * Real.exp (c * |b - a|) := by
  by_cases hab : a ≤ b
  · have hnorm : |∫ t in a..b, f t| ≤ ∫ t in a..b, |f t| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    have hg_cont : ContinuousOn (fun t ↦ c * Real.exp (c * (t - a)) * S) (Set.uIcc a b) := by
      fun_prop
    have hle : ∫ t in a..b, |f t| ≤ ∫ t in a..b, (c * Real.exp (c * (t - a)) * S) := by
      refine intervalIntegral.integral_mono_on hab hf_cont.abs.intervalIntegrable
        hg_cont.intervalIntegrable fun t ht ↦ ?_
      have htb : t ∈ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; exact ht
      have h1 := hf_bound t htb
      rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h1
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s ↦ S * Real.exp (c * (s - a)))
          (c * Real.exp (c * (t - a)) * S) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s ↦ S * Real.exp (c * (s - a)))
          (S * (Real.exp (c * (t - a)) * (c * 1))) t :=
        (((hasDerivAt_id t).sub_const a).const_mul c).exp.const_mul S
      exact (show S * (Real.exp (c * (t - a)) * (c * 1)) =
        c * Real.exp (c * (t - a)) * S by ring) ▸ hd
    have hint : ∫ t in a..b, (c * Real.exp (c * (t - a)) * S) =
        S * Real.exp (c * (b - a)) - S * Real.exp (c * (a - a)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
    rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hint
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith [hnorm, hle, hint]
  · have hba : b ≤ a := le_of_not_ge hab
    rw [intervalIntegral.integral_symm, abs_neg]
    have hnorm : |∫ t in b..a, f t| ≤ ∫ t in b..a, |f t| :=
      intervalIntegral.abs_integral_le_integral_abs hba
    have hg_cont : ContinuousOn (fun t ↦ c * Real.exp (c * (a - t)) * S) (Set.uIcc b a) := by
      fun_prop
    have hle : ∫ t in b..a, |f t| ≤ ∫ t in b..a, (c * Real.exp (c * (a - t)) * S) := by
      refine intervalIntegral.integral_mono_on hba
        (by rw [Set.uIcc_comm] at hf_cont; exact hf_cont.abs.intervalIntegrable)
        hg_cont.intervalIntegrable fun t ht ↦ ?_
      have htb : t ∈ Set.uIcc a b := by rw [Set.uIcc_of_ge hba]; exact ht
      have h1 := hf_bound t htb
      rwa [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at h1
    have hderiv : ∀ t ∈ Set.uIcc b a,
        HasDerivAt (fun s ↦ -(S * Real.exp (c * (a - s))))
          (c * Real.exp (c * (a - t)) * S) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s ↦ -(S * Real.exp (c * (a - s))))
          (-(S * (Real.exp (c * (a - t)) * (c * (0 - 1))))) t :=
        ((((hasDerivAt_const t a).sub (hasDerivAt_id t)).const_mul c).exp.const_mul S).neg
      exact (show -(S * (Real.exp (c * (a - t)) * (c * (0 - 1)))) =
        c * Real.exp (c * (a - t)) * S by ring) ▸ hd
    have hint : ∫ t in b..a, (c * Real.exp (c * (a - t)) * S) =
        -(S * Real.exp (c * (a - a))) - -(S * Real.exp (c * (a - b))) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
    rw [sub_self, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add] at hint
    rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    linarith [hnorm, hle, hint]

/-- Uniqueness for the linear Goursat / Cauchy system (`\eqref{eq:4.1}`–`\eqref{eq:4.1-i}`):
any two smooth solutions $(\Phi_1, \Psi_1)$ and $(\Phi_2, \Psi_2)$ on an open rectangle `I ×ˢ J`
with convex `I, J` and basepoint `p₀ ∈ I ×ˢ J` coincide identically on `I ×ˢ J`. -/
theorem goursat_unique_of_satisfiesCanonCauchyOn
    {I J : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) {c₁ c₂ : ℝ}
    {ν lam μ Φ₁ Ψ₁ Φ₂ Ψ₂ : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ ∞ ν (I ×ˢ J)) (hlam : ContDiffOn ℝ ∞ lam (I ×ˢ J))
    (hμ : ContDiffOn ℝ ∞ μ (I ×ˢ J))
    (hμ_ne : ∀ p ∈ I ×ˢ J, μ p ≠ 0)
    (hden : ∀ p ∈ I ×ˢ J, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0)
    (hΦ₁ : ContDiffOn ℝ ∞ Φ₁ (I ×ˢ J)) (hΨ₁ : ContDiffOn ℝ ∞ Ψ₁ (I ×ˢ J))
    (hΦ₂ : ContDiffOn ℝ ∞ Φ₂ (I ×ˢ J)) (hΨ₂ : ContDiffOn ℝ ∞ Ψ₂ (I ×ˢ J))
    (h₁ : SatisfiesCanonCauchyOn ν lam μ Φ₁ Ψ₁ I J p₀ c₁ c₂)
    (h₂ : SatisfiesCanonCauchyOn ν lam μ Φ₂ Ψ₂ I J p₀ c₁ c₂) :
    ∀ p ∈ I ×ˢ J, Φ₁ p = Φ₂ p ∧ Ψ₁ p = Ψ₂ p := by
  have hD_open : IsOpen (I ×ˢ J) := hI_open.prod hJ_open
  have hp1_cd := contDiffOn_phi1 hD_open hν hlam hμ hμ_ne hden
  have hp2_cd := contDiffOn_phi2 hD_open hν hlam hμ hμ_ne hden
  have hp3_cd := contDiffOn_phi3 hD_open hν hlam hμ hμ_ne hden
  have hp4_cd := contDiffOn_phi4 hD_open hν hlam hμ hμ_ne hden
  let δΦ : ℝ × ℝ → ℝ := fun q ↦ Φ₁ q - Φ₂ q
  let δΨ : ℝ × ℝ → ℝ := fun q ↦ Ψ₁ q - Ψ₂ q
  have hδΦ_cd : ContDiffOn ℝ ∞ δΦ (I ×ˢ J) := hΦ₁.sub hΦ₂
  have hδΨ_cd : ContDiffOn ℝ ∞ δΨ (I ×ˢ J) := hΨ₁.sub hΨ₂
  have hδΦ_v : ∀ q ∈ I ×ˢ J, partialV δΦ q = phi1 ν lam μ q * δΦ q + phi2 ν lam μ q * δΨ q := by
    intro q hq
    rw [partialV_sub (differentiableAt_sliceV_of_contDiffOn hΦ₁ hD_open hq)
      (differentiableAt_sliceV_of_contDiffOn hΦ₂ hD_open hq), h₁.1 q hq, h₂.1 q hq]
    dsimp only [δΦ, δΨ]; ring
  have hδΨ_u : ∀ q ∈ I ×ˢ J, partialU δΨ q = phi3 ν lam μ q * δΦ q + phi4 ν lam μ q * δΨ q := by
    intro q hq
    rw [partialU_sub (differentiableAt_sliceU_of_contDiffOn hΨ₁ hD_open hq)
      (differentiableAt_sliceU_of_contDiffOn hΨ₂ hD_open hq), h₁.2.1 q hq, h₂.2.1 q hq]
    dsimp only [δΦ, δΨ]; ring
  have hδΦ_0 : ∀ u ∈ I, δΦ (u, p₀.2) = 0 := fun u hu ↦ by
    dsimp only [δΦ]; rw [h₁.2.2.1 u hu, h₂.2.2.1 u hu, sub_self]
  have hδΨ_0 : ∀ v ∈ J, δΨ (p₀.1, v) = 0 := fun v hv ↦ by
    dsimp only [δΨ]; rw [h₁.2.2.2 v hv, h₂.2.2.2 v hv, sub_self]
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  let K₁ : Set ℝ := Set.uIcc p₀.1 u
  let K₂ : Set ℝ := Set.uIcc p₀.2 v
  let K : Set (ℝ × ℝ) := K₁ ×ˢ K₂
  have hK₁_sub : K₁ ⊆ I := hI_conv.ordConnected.uIcc_subset hp₀.1 hu
  have hK₂_sub : K₂ ⊆ J := hJ_conv.ordConnected.uIcc_subset hp₀.2 hv
  have hK_sub : K ⊆ I ×ˢ J := Set.prod_mono hK₁_sub hK₂_sub
  have hK_comp : IsCompact K := isCompact_uIcc.prod isCompact_uIcc
  have hK_ne : K.Nonempty := ⟨p₀, Set.left_mem_uIcc, Set.left_mem_uIcc⟩
  let B : ℝ × ℝ → ℝ := fun q ↦
    max (max |phi1 ν lam μ q| |phi2 ν lam μ q|) (max |phi3 ν lam μ q| |phi4 ν lam μ q|)
  have hB_cont : ContinuousOn B K :=
    (((hp1_cd.continuousOn.mono hK_sub).abs.sup (hp2_cd.continuousOn.mono hK_sub).abs).sup
      ((hp3_cd.continuousOn.mono hK_sub).abs.sup (hp4_cd.continuousOn.mono hK_sub).abs))
  obtain ⟨qB, hqB_mem, hqB_max⟩ := hK_comp.exists_isMaxOn hK_ne hB_cont
  let M : ℝ := B qB + 1
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ B qB := le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) (le_max_left _ _)
    linarith
  have hphi_le : ∀ q ∈ K,
      |phi1 ν lam μ q| ≤ M ∧ |phi2 ν lam μ q| ≤ M ∧
      |phi3 ν lam μ q| ≤ M ∧ |phi4 ν lam μ q| ≤ M := fun q hq ↦ by
    have hle : B q ≤ B qB := hqB_max hq
    have h12 : max |phi1 ν lam μ q| |phi2 ν lam μ q| ≤ B q := le_max_left _ _
    have h34 : max |phi3 ν lam μ q| |phi4 ν lam μ q| ≤ B q := le_max_right _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [le_max_left |phi1 ν lam μ q| |phi2 ν lam μ q|]
    · linarith [le_max_right |phi1 ν lam μ q| |phi2 ν lam μ q|]
    · linarith [le_max_left |phi3 ν lam μ q| |phi4 ν lam μ q|]
    · linarith [le_max_right |phi3 ν lam μ q| |phi4 ν lam μ q|]
  let W : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (-3 * M * (|q.1 - p₀.1| + |q.2 - p₀.2|)) * (|δΦ q| + |δΨ q|)
  have hW_cont : ContinuousOn W K := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦
        Real.exp (-3 * M * (|q.1 - p₀.1| + |q.2 - p₀.2|))) K := by fun_prop
    exact h1.mul ((hδΦ_cd.continuousOn.mono hK_sub).abs.add (hδΨ_cd.continuousOn.mono hK_sub).abs)
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_max⟩ := hK_comp.exists_isMaxOn hK_ne hW_cont
  let S : ℝ := W (x, y)
  have hS_nonneg : 0 ≤ S :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hS_dom : ∀ q ∈ K, |δΦ q| + |δΨ q| ≤
      Real.exp (3 * M * (|q.1 - p₀.1| + |q.2 - p₀.2|)) * S := fun q hq ↦ by
    have hWq : W q ≤ S := hxy_max hq
    have hexp_pos : 0 < Real.exp (3 * M * (|q.1 - p₀.1| + |q.2 - p₀.2|)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hWq hexp_pos.le
    dsimp only [W] at hmul
    rw [← mul_assoc, ← Real.exp_add, show 3 * M * (|q.1 - p₀.1| + |q.2 - p₀.2|) +
        -3 * M * (|q.1 - p₀.1| + |q.2 - p₀.2|) = 0 by ring, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hδΦ_bound : |δΦ (x, y)| ≤
      (S / 3) * Real.exp (3 * M * (|x - p₀.1| + |y - p₀.2|)) := by
    have hsubY : Set.uIcc p₀.2 y ⊆ K₂ :=
      Set.ordConnected_uIcc.uIcc_subset Set.left_mem_uIcc hxy_mem.2
    have hf_cont : ContinuousOn (fun t ↦ partialV δΦ (x, t)) (Set.uIcc p₀.2 y) :=
      ((ContDiffOn.partialV hδΦ_cd hD_open).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ hK_sub ⟨hxy_mem.1, hsubY ht⟩)
    have hftc : ∫ t in p₀.2..y, partialV δΦ (x, t) = δΦ (x, y) - δΦ (x, p₀.2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ δΦ (x, s))
        (fun t ht ↦ hasDerivAt_partialV_of_contDiffOn hδΦ_cd hD_open
          (hK_sub (Set.mk_mem_prod hxy_mem.1 (hsubY ht))))
        hf_cont.intervalIntegrable
    rw [hδΦ_0 x (hK₁_sub hxy_mem.1), sub_zero] at hftc
    rw [← hftc]
    have hstep := abs_integral_le_of_exp_bound (a := p₀.2) (b := y) (c := 3 * M)
      (S := (S / 3) * Real.exp (3 * M * |x - p₀.1|))
      (mul_nonneg (by linarith) (Real.exp_pos _).le) hf_cont fun t ht ↦ by
        have hqt : (x, t) ∈ K := ⟨hxy_mem.1, hsubY ht⟩
        have hpb := hphi_le (x, t) hqt
        have hdom := hS_dom (x, t) hqt
        rw [hδΦ_v (x, t) (hK_sub hqt)]
        have htri : |phi1 ν lam μ (x, t) * δΦ (x, t) + phi2 ν lam μ (x, t) * δΨ (x, t)| ≤
            M * (|δΦ (x, t)| + |δΨ (x, t)|) := by
          calc |phi1 ν lam μ (x, t) * δΦ (x, t) + phi2 ν lam μ (x, t) * δΨ (x, t)|
              ≤ |phi1 ν lam μ (x, t) * δΦ (x, t)| + |phi2 ν lam μ (x, t) * δΨ (x, t)| :=
                abs_add_le _ _
            _ = |phi1 ν lam μ (x, t)| * |δΦ (x, t)| + |phi2 ν lam μ (x, t)| * |δΨ (x, t)| := by
                rw [abs_mul, abs_mul]
            _ ≤ M * |δΦ (x, t)| + M * |δΨ (x, t)| :=
                add_le_add (mul_le_mul_of_nonneg_right hpb.1 (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right hpb.2.1 (abs_nonneg _))
            _ = M * (|δΦ (x, t)| + |δΨ (x, t)|) := by ring
        have hmul := mul_le_mul_of_nonneg_left hdom hM_pos.le
        have hrew : M * (Real.exp (3 * M * (|x - p₀.1| + |t - p₀.2|)) * S) =
            3 * M * Real.exp (3 * M * |t - p₀.2|) *
              (S / 3 * Real.exp (3 * M * |x - p₀.1|)) := by
          rw [show 3 * M * (|x - p₀.1| + |t - p₀.2|) =
              3 * M * |x - p₀.1| + 3 * M * |t - p₀.2| by ring, Real.exp_add]; ring
        exact htri.trans (hmul.trans_eq hrew)
    calc |∫ t in p₀.2..y, partialV δΦ (x, t)|
        ≤ (S / 3 * Real.exp (3 * M * |x - p₀.1|)) * Real.exp (3 * M * |y - p₀.2|) := hstep
      _ = S / 3 * Real.exp (3 * M * (|x - p₀.1| + |y - p₀.2|)) := by
          rw [mul_assoc, ← Real.exp_add, ← mul_add]
  have hδΨ_bound : |δΨ (x, y)| ≤
      (S / 3) * Real.exp (3 * M * (|x - p₀.1| + |y - p₀.2|)) := by
    have hsubX : Set.uIcc p₀.1 x ⊆ K₁ :=
      Set.ordConnected_uIcc.uIcc_subset Set.left_mem_uIcc hxy_mem.1
    have hf_cont : ContinuousOn (fun s ↦ partialU δΨ (s, y)) (Set.uIcc p₀.1 x) :=
      ((ContDiffOn.partialU hδΨ_cd hD_open).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ hK_sub ⟨hsubX hs, hxy_mem.2⟩)
    have hftc : ∫ s in p₀.1..x, partialU δΨ (s, y) = δΨ (x, y) - δΨ (p₀.1, y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ δΨ (s, y))
        (fun s hs ↦ hasDerivAt_partialU_of_contDiffOn hδΨ_cd hD_open
          (hK_sub (Set.mk_mem_prod (hsubX hs) hxy_mem.2)))
        hf_cont.intervalIntegrable
    rw [hδΨ_0 y (hK₂_sub hxy_mem.2), sub_zero] at hftc
    rw [← hftc]
    have hstep := abs_integral_le_of_exp_bound (a := p₀.1) (b := x) (c := 3 * M)
      (S := (S / 3) * Real.exp (3 * M * |y - p₀.2|))
      (mul_nonneg (by linarith) (Real.exp_pos _).le) hf_cont fun s hs ↦ by
        have hqs : (s, y) ∈ K := ⟨hsubX hs, hxy_mem.2⟩
        have hpb := hphi_le (s, y) hqs
        have hdom := hS_dom (s, y) hqs
        rw [hδΨ_u (s, y) (hK_sub hqs)]
        have htri : |phi3 ν lam μ (s, y) * δΦ (s, y) + phi4 ν lam μ (s, y) * δΨ (s, y)| ≤
            M * (|δΦ (s, y)| + |δΨ (s, y)|) := by
          calc |phi3 ν lam μ (s, y) * δΦ (s, y) + phi4 ν lam μ (s, y) * δΨ (s, y)|
              ≤ |phi3 ν lam μ (s, y) * δΦ (s, y)| + |phi4 ν lam μ (s, y) * δΨ (s, y)| :=
                abs_add_le _ _
            _ = |phi3 ν lam μ (s, y)| * |δΦ (s, y)| + |phi4 ν lam μ (s, y)| * |δΨ (s, y)| := by
                rw [abs_mul, abs_mul]
            _ ≤ M * |δΦ (s, y)| + M * |δΨ (s, y)| :=
                add_le_add (mul_le_mul_of_nonneg_right hpb.2.2.1 (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right hpb.2.2.2 (abs_nonneg _))
            _ = M * (|δΦ (s, y)| + |δΨ (s, y)|) := by ring
        have hmul := mul_le_mul_of_nonneg_left hdom hM_pos.le
        have hrew : M * (Real.exp (3 * M * (|s - p₀.1| + |y - p₀.2|)) * S) =
            3 * M * Real.exp (3 * M * |s - p₀.1|) *
              (S / 3 * Real.exp (3 * M * |y - p₀.2|)) := by
          rw [show 3 * M * (|s - p₀.1| + |y - p₀.2|) =
              3 * M * |s - p₀.1| + 3 * M * |y - p₀.2| by ring, Real.exp_add]; ring
        exact htri.trans (hmul.trans_eq hrew)
    calc |∫ s in p₀.1..x, partialU δΨ (s, y)|
        ≤ (S / 3 * Real.exp (3 * M * |y - p₀.2|)) * Real.exp (3 * M * |x - p₀.1|) := hstep
      _ = S / 3 * Real.exp (3 * M * (|x - p₀.1| + |y - p₀.2|)) := by
          rw [mul_assoc, ← Real.exp_add, add_comm (3 * M * |y - p₀.2|), ← mul_add]
  have hS_le : S ≤ 2 / 3 * S := by
    have hsum := add_le_add hδΦ_bound hδΨ_bound
    have hmul := mul_le_mul_of_nonneg_left hsum
      (Real.exp_pos (-3 * M * (|x - p₀.1| + |y - p₀.2|))).le
    have hcancel : Real.exp (-3 * M * (|x - p₀.1| + |y - p₀.2|)) *
        (S / 3 * Real.exp (3 * M * (|x - p₀.1| + |y - p₀.2|)) +
          S / 3 * Real.exp (3 * M * (|x - p₀.1| + |y - p₀.2|))) = 2 / 3 * S := by
      have h1 : Real.exp (-3 * M * (|x - p₀.1| + |y - p₀.2|)) *
          Real.exp (3 * M * (|x - p₀.1| + |y - p₀.2|)) = 1 := by
        rw [← Real.exp_add, show -3 * M * (|x - p₀.1| + |y - p₀.2|) +
            3 * M * (|x - p₀.1| + |y - p₀.2|) = 0 by ring, Real.exp_zero]
      calc Real.exp (-3 * M * (|x - p₀.1| + |y - p₀.2|)) *
            (S / 3 * Real.exp (3 * M * (|x - p₀.1| + |y - p₀.2|)) +
              S / 3 * Real.exp (3 * M * (|x - p₀.1| + |y - p₀.2|)))
          = 2 / 3 * S * (Real.exp (-3 * M * (|x - p₀.1| + |y - p₀.2|)) *
              Real.exp (3 * M * (|x - p₀.1| + |y - p₀.2|))) := by ring
        _ = 2 / 3 * S := by rw [h1, mul_one]
    exact hmul.trans_eq hcancel
  have hS_zero : S = 0 := le_antisymm (by linarith) hS_nonneg
  have huv_dom := hS_dom (u, v) ⟨Set.right_mem_uIcc, Set.right_mem_uIcc⟩
  rw [hS_zero, mul_zero] at huv_dom
  have hΦ_eq : δΦ (u, v) = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (δΨ (u, v))])
    (abs_nonneg _))
  have hΨ_eq : δΨ (u, v) = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (δΦ (u, v))])
    (abs_nonneg _))
  exact ⟨sub_eq_zero.mp hΦ_eq, sub_eq_zero.mp hΨ_eq⟩

end GoursatSystem

section CompatibilityPDEs

/-- The two second-order compatibility partial differential equations (`\eqref{eq:4.3}`) in
Theorem 4.1 relating $\nu, \lambda, \mu$ and the Cauchy solution $(\Phi, \Psi)$ on `D`. -/
def SatisfiesCanonCompatOn (ν lam μ Φ Ψ : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ D, 2 * lam p * μ p =
    -(1 / (Φ p * Ψ p)) *
      (partialV (fun q ↦ partialV Φ q / Ψ q) p + partialU (fun q ↦ partialU Ψ q / Φ q) p)) ∧
  (∀ p ∈ D, 2 * ν p * μ p =
    (2 / (Φ p * Ψ p)) * partialV (partialU (fun q ↦ Real.log (|Ψ q| / |Φ q|))) p)

/-- Definitional unfolding of `SatisfiesCanonCompatOn`. -/
theorem satisfiesCanonCompatOn_def (ν lam μ Φ Ψ : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    SatisfiesCanonCompatOn ν lam μ Φ Ψ D =
      ((∀ p ∈ D, 2 * lam p * μ p =
        -(1 / (Φ p * Ψ p)) *
          (partialV (fun q ↦ partialV Φ q / Ψ q) p + partialU (fun q ↦ partialU Ψ q / Φ q) p)) ∧
      (∀ p ∈ D, 2 * ν p * μ p =
        (2 / (Φ p * Ψ p)) * partialV (partialU (fun q ↦ Real.log (|Ψ q| / |Φ q|))) p)) := by
  rfl

@[simp, grind =] theorem satisfiesCanonCompatOn_iff {ν lam μ Φ Ψ : ℝ × ℝ → ℝ}
    {D : Set (ℝ × ℝ)} :
    SatisfiesCanonCompatOn ν lam μ Φ Ψ D ↔
      (∀ p ∈ D, 2 * lam p * μ p =
        -(1 / (Φ p * Ψ p)) *
          (partialV (fun q ↦ partialV Φ q / Ψ q) p + partialU (fun q ↦ partialU Ψ q / Φ q) p)) ∧
      (∀ p ∈ D, 2 * ν p * μ p =
        (2 / (Φ p * Ψ p)) * partialV (partialU (fun q ↦ Real.log (|Ψ q| / |Φ q|))) p) := by
  exact Iff.rfl

/-- Domain restriction of `SatisfiesCanonCompatOn` to a subset `D' ⊆ D`. -/
theorem SatisfiesCanonCompatOn.mono {ν lam μ Φ Ψ : ℝ × ℝ → ℝ} {D D' : Set (ℝ × ℝ)}
    (h : SatisfiesCanonCompatOn ν lam μ Φ Ψ D) (hsub : D' ⊆ D) :
    SatisfiesCanonCompatOn ν lam μ Φ Ψ D' :=
  ⟨fun p hp ↦ h.1 p (hsub hp), fun p hp ↦ h.2 p (hsub hp)⟩

private lemma contDiffOn_log_abs_div {Φ Ψ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hΦ : ContDiffOn ℝ ∞ Φ D) (hΨ : ContDiffOn ℝ ∞ Ψ D)
    (hΦ_ne : ∀ p ∈ D, Φ p ≠ 0) (hΨ_ne : ∀ p ∈ D, Ψ p ≠ 0) :
    ContDiffOn ℝ ∞ (fun q ↦ Real.log (|Ψ q| / |Φ q|)) D :=
  ((hΨ.log hΨ_ne).sub (hΦ.log hΦ_ne)).congr fun q hq ↦ by
    rw [Real.log_div (abs_ne_zero.mpr (hΨ_ne q hq)) (abs_ne_zero.mpr (hΦ_ne q hq)),
      Real.log_abs, Real.log_abs]

/-- Expansion $(\ln(|\Psi|/|\Phi|))_{uv} = (\Psi_u/\Psi)_v - (\Phi_v/\Phi)_u$ (used in the
verification of `\eqref{eq:4.3}` in Section 4) for smooth nonvanishing $\Phi, \Psi$ on an open
domain `D`. -/
theorem partialV_partialU_log_abs_div {Φ Ψ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hΦ : ContDiffOn ℝ ∞ Φ D) (hΨ : ContDiffOn ℝ ∞ Ψ D)
    (hΦ_ne : ∀ p ∈ D, Φ p ≠ 0) (hΨ_ne : ∀ p ∈ D, Ψ p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (partialU (fun q ↦ Real.log (|Ψ q| / |Φ q|))) p =
      partialV (fun q ↦ partialU Ψ q / Ψ q) p - partialU (fun q ↦ partialV Φ q / Φ q) p := by
  have heqU : partialU (fun q ↦ Real.log (|Ψ q| / |Φ q|)) =ᶠ[𝓝 p]
      fun q ↦ partialU Ψ q / Ψ q - partialU Φ q / Φ q := by
    filter_upwards [hD.mem_nhds hp] with q hq
    have heq : (fun r ↦ Real.log (|Ψ r| / |Φ r|)) =ᶠ[𝓝 q]
        fun r ↦ Real.log (Ψ r) - Real.log (Φ r) := by
      filter_upwards [hD.mem_nhds hq] with r hr
      rw [Real.log_div (abs_ne_zero.mpr (hΨ_ne r hr)) (abs_ne_zero.mpr (hΦ_ne r hr)),
        Real.log_abs, Real.log_abs]
    rw [EventuallyEq.partialU_eq heq,
      partialU_sub (differentiableAt_sliceU_of_contDiffOn (hΨ.log hΨ_ne) hD hq)
        (differentiableAt_sliceU_of_contDiffOn (hΦ.log hΦ_ne) hD hq),
      partialU_log (differentiableAt_sliceU_of_contDiffOn hΨ hD hq) (hΨ_ne q hq),
      partialU_log (differentiableAt_sliceU_of_contDiffOn hΦ hD hq) (hΦ_ne q hq)]
  have hΦ_u : (fun q ↦ partialU Φ q / Φ q) =ᶠ[𝓝 p] partialU (fun q ↦ Real.log (Φ q)) := by
    filter_upwards [hD.mem_nhds hp] with q hq
    exact (partialU_log (differentiableAt_sliceU_of_contDiffOn hΦ hD hq) (hΦ_ne q hq)).symm
  have hΦ_v : (fun q ↦ partialV Φ q / Φ q) =ᶠ[𝓝 p] partialV (fun q ↦ Real.log (Φ q)) := by
    filter_upwards [hD.mem_nhds hp] with q hq
    exact (partialV_log (differentiableAt_sliceV_of_contDiffOn hΦ hD hq) (hΦ_ne q hq)).symm
  have hCD1 : ContDiffOn ℝ ∞ (fun q ↦ partialU Ψ q / Ψ q) D :=
    (ContDiffOn.partialU hΨ hD).div hΨ hΨ_ne
  have hCD2 : ContDiffOn ℝ ∞ (fun q ↦ partialU Φ q / Φ q) D :=
    (ContDiffOn.partialU hΦ hD).div hΦ hΦ_ne
  rw [EventuallyEq.partialV_eq heqU,
    partialV_sub (differentiableAt_sliceV_of_contDiffOn hCD1 hD hp)
      (differentiableAt_sliceV_of_contDiffOn hCD2 hD hp),
    EventuallyEq.partialV_eq hΦ_u, EventuallyEq.partialU_eq hΦ_v,
    partialU_partialV_eq_partialV_partialU (hΦ.log hΦ_ne) hD hp]

/-- Schwarz symmetry for the mixed partial derivative in `\eqref{eq:4.3}`:
`partialV (partialU (log (|Ψ|/|Φ|))) = partialU (partialV (log (|Ψ|/|Φ|)))`. -/
theorem partialV_partialU_log_abs_div_eq_partialU_partialV {Φ Ψ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hΦ : ContDiffOn ℝ ∞ Φ D) (hΨ : ContDiffOn ℝ ∞ Ψ D)
    (hΦ_ne : ∀ p ∈ D, Φ p ≠ 0) (hΨ_ne : ∀ p ∈ D, Ψ p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (partialU (fun q ↦ Real.log (|Ψ q| / |Φ q|))) p =
      partialU (partialV (fun q ↦ Real.log (|Ψ q| / |Φ q|))) p :=
  (partialU_partialV_eq_partialV_partialU
    (contDiffOn_log_abs_div hΦ hΨ hΦ_ne hΨ_ne) hD hp).symm

end CompatibilityPDEs

section BasicSystemVerification

/-- Reconstructed invariant $\gamma_1 = -\Phi_v / (\Phi \Psi)$ of `\eqref{eq:3.7}`. -/
noncomputable def canonGamma1 (Φ Ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -partialV Φ p / (Φ p * Ψ p)

/-- Reconstructed invariant $\gamma_2 = -\Psi_u / (\Phi \Psi)$ of `\eqref{eq:3.7}`. -/
noncomputable def canonGamma2 (Φ Ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -partialU Ψ p / (Φ p * Ψ p)

/-- Reconstructed invariant $\beta_1 = (\Psi (\ln|\mu|)_u + 2\Psi_u) / (\Phi \Psi)$ of
`\eqref{eq:3.7-a}`. -/
noncomputable def canonBeta1 (μ Φ Ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Ψ p * partialU (fun q ↦ Real.log |μ q|) p + 2 * partialU Ψ p) / (Φ p * Ψ p)

/-- Reconstructed invariant $\beta_2 = (\Phi (\ln|\mu|)_v + 2\Phi_v) / (\Phi \Psi)$ of
`\eqref{eq:3.7-a}`. -/
noncomputable def canonBeta2 (μ Φ Ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Φ p * partialV (fun q ↦ Real.log |μ q|) p + 2 * partialV Φ p) / (Φ p * Ψ p)

/-- Definitional unfolding of `canonGamma1`. -/
theorem canonGamma1_def (Φ Ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    canonGamma1 Φ Ψ p = -partialV Φ p / (Φ p * Ψ p) := by rfl

/-- Definitional unfolding of `canonGamma2`. -/
theorem canonGamma2_def (Φ Ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    canonGamma2 Φ Ψ p = -partialU Ψ p / (Φ p * Ψ p) := by rfl

/-- Definitional unfolding of `canonBeta1`. -/
theorem canonBeta1_def (μ Φ Ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    canonBeta1 μ Φ Ψ p =
      (Ψ p * partialU (fun q ↦ Real.log |μ q|) p + 2 * partialU Ψ p) / (Φ p * Ψ p) := by rfl

/-- Definitional unfolding of `canonBeta2`. -/
theorem canonBeta2_def (μ Φ Ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    canonBeta2 μ Φ Ψ p =
      (Φ p * partialV (fun q ↦ Real.log |μ q|) p + 2 * partialV Φ p) / (Φ p * Ψ p) := by rfl

/-- Smoothness of `canonGamma1 Φ Ψ` on an open domain `D` where `Φ ≠ 0` and `Ψ ≠ 0`. -/
theorem contDiffOn_canonGamma1 {Φ Ψ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hΦ : ContDiffOn ℝ ∞ Φ D) (hΨ : ContDiffOn ℝ ∞ Ψ D)
    (hΦ_ne : ∀ p ∈ D, Φ p ≠ 0) (hΨ_ne : ∀ p ∈ D, Ψ p ≠ 0) :
    ContDiffOn ℝ ∞ (canonGamma1 Φ Ψ) D :=
  ((ContDiffOn.partialV hΦ hD).neg.div (hΦ.mul hΨ)
    fun p hp ↦ mul_ne_zero (hΦ_ne p hp) (hΨ_ne p hp)).congr fun _ _ ↦ by rfl

/-- Smoothness of `canonGamma2 Φ Ψ` on an open domain `D` where `Φ ≠ 0` and `Ψ ≠ 0`. -/
theorem contDiffOn_canonGamma2 {Φ Ψ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hΦ : ContDiffOn ℝ ∞ Φ D) (hΨ : ContDiffOn ℝ ∞ Ψ D)
    (hΦ_ne : ∀ p ∈ D, Φ p ≠ 0) (hΨ_ne : ∀ p ∈ D, Ψ p ≠ 0) :
    ContDiffOn ℝ ∞ (canonGamma2 Φ Ψ) D :=
  ((ContDiffOn.partialU hΨ hD).neg.div (hΦ.mul hΨ)
    fun p hp ↦ mul_ne_zero (hΦ_ne p hp) (hΨ_ne p hp)).congr fun _ _ ↦ by rfl

private lemma partialU_log_abs_eq {μ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hμ : ContDiffOn ℝ ∞ μ D) (hμ_ne : ∀ p ∈ D, μ p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (fun q ↦ Real.log |μ q|) p = partialU μ p / μ p := by
  simp only [Real.log_abs]
  exact partialU_log (differentiableAt_sliceU_of_contDiffOn hμ hD hp) (hμ_ne p hp)

private lemma partialV_log_abs_eq {μ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hμ : ContDiffOn ℝ ∞ μ D) (hμ_ne : ∀ p ∈ D, μ p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ Real.log |μ q|) p = partialV μ p / μ p := by
  simp only [Real.log_abs]
  exact partialV_log (differentiableAt_sliceV_of_contDiffOn hμ hD hp) (hμ_ne p hp)

/-- Smoothness of `canonBeta1 μ Φ Ψ` on an open domain `D` where `μ ≠ 0`, `Φ ≠ 0`, `Ψ ≠ 0`. -/
theorem contDiffOn_canonBeta1 {μ Φ Ψ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hμ : ContDiffOn ℝ ∞ μ D) (hΦ : ContDiffOn ℝ ∞ Φ D) (hΨ : ContDiffOn ℝ ∞ Ψ D)
    (hμ_ne : ∀ p ∈ D, μ p ≠ 0) (hΦ_ne : ∀ p ∈ D, Φ p ≠ 0) (hΨ_ne : ∀ p ∈ D, Ψ p ≠ 0) :
    ContDiffOn ℝ ∞ (canonBeta1 μ Φ Ψ) D := by
  have hlog : ContDiffOn ℝ ∞ (fun q ↦ Real.log |μ q|) D :=
    (hμ.log hμ_ne).congr fun q _ ↦ Real.log_abs (μ q)
  exact (((hΨ.mul (ContDiffOn.partialU hlog hD)).add
    ((contDiffOn_const (c := (2 : ℝ))).mul (ContDiffOn.partialU hΨ hD))).div (hΦ.mul hΨ)
    fun p hp ↦ mul_ne_zero (hΦ_ne p hp) (hΨ_ne p hp)).congr fun _ _ ↦ by rfl

/-- Smoothness of `canonBeta2 μ Φ Ψ` on an open domain `D` where `μ ≠ 0`, `Φ ≠ 0`, `Ψ ≠ 0`. -/
theorem contDiffOn_canonBeta2 {μ Φ Ψ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hμ : ContDiffOn ℝ ∞ μ D) (hΦ : ContDiffOn ℝ ∞ Φ D) (hΨ : ContDiffOn ℝ ∞ Ψ D)
    (hμ_ne : ∀ p ∈ D, μ p ≠ 0) (hΦ_ne : ∀ p ∈ D, Φ p ≠ 0) (hΨ_ne : ∀ p ∈ D, Ψ p ≠ 0) :
    ContDiffOn ℝ ∞ (canonBeta2 μ Φ Ψ) D := by
  have hlog : ContDiffOn ℝ ∞ (fun q ↦ Real.log |μ q|) D :=
    (hμ.log hμ_ne).congr fun q _ ↦ Real.log_abs (μ q)
  exact (((hΦ.mul (ContDiffOn.partialV hlog hD)).add
    ((contDiffOn_const (c := (2 : ℝ))).mul (ContDiffOn.partialV hΦ hD))).div (hΦ.mul hΨ)
    fun p hp ↦ mul_ne_zero (hΦ_ne p hp) (hΨ_ne p hp)).congr fun _ _ ↦ by rfl

private lemma partialV_sq_add_sq_sub' {ν lam : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ lam q ^ 2 + ν q ^ 2 - ν q) p =
      2 * lam p * partialV lam p + 2 * ν p * partialV ν p - partialV ν p := by
  have hd := (((hasDerivAt_partialV_of_contDiffOn hlam hD hp).pow 2).add
    ((hasDerivAt_partialV_of_contDiffOn hν hD hp).pow 2)).sub
    (hasDerivAt_partialV_of_contDiffOn hν hD hp)
  have hEq := HasDerivAt.partialV_eq (f := fun q ↦ lam q ^ 2 + ν q ^ 2 - ν q) hd
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hEq
  linarith

private lemma partialU_sq_add_sq_add' {ν lam : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (fun q ↦ lam q ^ 2 + ν q ^ 2 + ν q) p =
      2 * lam p * partialU lam p + 2 * ν p * partialU ν p + partialU ν p := by
  have hd := (((hasDerivAt_partialU_of_contDiffOn hlam hD hp).pow 2).add
    ((hasDerivAt_partialU_of_contDiffOn hν hD hp).pow 2)).add
    (hasDerivAt_partialU_of_contDiffOn hν hD hp)
  have hEq := HasDerivAt.partialU_eq (f := fun q ↦ lam q ^ 2 + ν q ^ 2 + ν q) hd
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hEq
  linarith

private lemma basicSystem_eq3_of_canon {Φ Ψ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hΦ : ContDiffOn ℝ ∞ Φ D) (hΨ : ContDiffOn ℝ ∞ Ψ D)
    (hΦ_ne : ∀ p ∈ D, Φ p ≠ 0) (hΨ_ne : ∀ p ∈ D, Ψ p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    -(1 / (Φ p * Ψ p)) *
        (partialV (fun q ↦ partialV Φ q / Ψ q) p + partialU (fun q ↦ partialU Ψ q / Φ q) p) =
      partialU (canonGamma2 Φ Ψ) p / Φ p + partialV (canonGamma1 Φ Ψ) p / Ψ p -
        (canonGamma1 Φ Ψ p ^ 2 + canonGamma2 Φ Ψ p ^ 2) := by
  have hΦp := hΦ_ne p hp; have hΨp := hΨ_ne p hp
  have hF1 : ContDiffOn ℝ ∞ (fun q ↦ partialV Φ q / Ψ q) D :=
    (ContDiffOn.partialV hΦ hD).div hΨ hΨ_ne
  have hF2 : ContDiffOn ℝ ∞ (fun q ↦ partialU Ψ q / Φ q) D :=
    (ContDiffOn.partialU hΨ hD).div hΦ hΦ_ne
  have hγ1_eq : canonGamma1 Φ Ψ =ᶠ[𝓝 p] fun q ↦ -(partialV Φ q / Ψ q) / Φ q := by
    filter_upwards [hD.mem_nhds hp] with q hq
    rw [canonGamma1_def]; field_simp [hΦ_ne q hq, hΨ_ne q hq]
  have hγ2_eq : canonGamma2 Φ Ψ =ᶠ[𝓝 p] fun q ↦ -(partialU Ψ q / Φ q) / Ψ q := by
    filter_upwards [hD.mem_nhds hp] with q hq
    rw [canonGamma2_def]; field_simp [hΦ_ne q hq, hΨ_ne q hq]
  rw [EventuallyEq.partialV_eq hγ1_eq, EventuallyEq.partialU_eq hγ2_eq,
    partialV_div (differentiableAt_sliceV_of_contDiffOn hF1.neg hD hp)
      (differentiableAt_sliceV_of_contDiffOn hΦ hD hp) hΦp,
    partialU_div (differentiableAt_sliceU_of_contDiffOn hF2.neg hD hp)
      (differentiableAt_sliceU_of_contDiffOn hΨ hD hp) hΨp,
    partialV_neg, partialU_neg, canonGamma1_def, canonGamma2_def]
  field_simp [hΦp, hΨp]; ring

private lemma basicSystem_eq6_of_canon {μ Φ Ψ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hμ : ContDiffOn ℝ ∞ μ D) (hΦ : ContDiffOn ℝ ∞ Φ D) (hΨ : ContDiffOn ℝ ∞ Ψ D)
    (hμ_ne : ∀ p ∈ D, μ p ≠ 0) (hΦ_ne : ∀ p ∈ D, Φ p ≠ 0) (hΨ_ne : ∀ p ∈ D, Ψ p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    (2 / (Φ p * Ψ p)) * partialV (partialU (fun q ↦ Real.log (|Ψ q| / |Φ q|))) p =
      -canonGamma1 Φ Ψ p * canonBeta1 μ Φ Ψ p + canonGamma2 Φ Ψ p * canonBeta2 μ Φ Ψ p -
        partialU (canonBeta2 μ Φ Ψ) p / Φ p + partialV (canonBeta1 μ Φ Ψ) p / Ψ p := by
  have hΦp := hΦ_ne p hp; have hΨp := hΨ_ne p hp
  have hlogμ : ContDiffOn ℝ ∞ (fun q ↦ Real.log |μ q|) D :=
    (hμ.log hμ_ne).congr fun q _ ↦ Real.log_abs (μ q)
  have h2U_cd : ContDiffOn ℝ ∞ (fun q ↦ 2 * (partialU Ψ q / Ψ q)) D :=
    (contDiffOn_const (c := (2 : ℝ))).mul ((ContDiffOn.partialU hΨ hD).div hΨ hΨ_ne)
  have h2V_cd : ContDiffOn ℝ ∞ (fun q ↦ 2 * (partialV Φ q / Φ q)) D :=
    (contDiffOn_const (c := (2 : ℝ))).mul ((ContDiffOn.partialV hΦ hD).div hΦ hΦ_ne)
  have hA_cd : ContDiffOn ℝ ∞
      (fun q ↦ partialU (fun r ↦ Real.log |μ r|) q + 2 * (partialU Ψ q / Ψ q)) D :=
    (ContDiffOn.partialU hlogμ hD).add h2U_cd
  have hB_cd : ContDiffOn ℝ ∞
      (fun q ↦ partialV (fun r ↦ Real.log |μ r|) q + 2 * (partialV Φ q / Φ q)) D :=
    (ContDiffOn.partialV hlogμ hD).add h2V_cd
  have hβ1_eq : canonBeta1 μ Φ Ψ =ᶠ[𝓝 p]
      fun q ↦ (partialU (fun r ↦ Real.log |μ r|) q + 2 * (partialU Ψ q / Ψ q)) / Φ q := by
    filter_upwards [hD.mem_nhds hp] with q hq
    rw [canonBeta1_def]; field_simp [hΦ_ne q hq, hΨ_ne q hq]
  have hβ2_eq : canonBeta2 μ Φ Ψ =ᶠ[𝓝 p]
      fun q ↦ (partialV (fun r ↦ Real.log |μ r|) q + 2 * (partialV Φ q / Φ q)) / Ψ q := by
    filter_upwards [hD.mem_nhds hp] with q hq
    rw [canonBeta2_def]; field_simp [hΦ_ne q hq, hΨ_ne q hq]
  have hV_β1 : partialV (canonBeta1 μ Φ Ψ) p =
      ((partialV (partialU (fun r ↦ Real.log |μ r|)) p +
          2 * partialV (fun q ↦ partialU Ψ q / Ψ q) p) * Φ p -
        (partialU (fun r ↦ Real.log |μ r|) p + 2 * (partialU Ψ p / Ψ p)) * partialV Φ p) /
        Φ p ^ 2 := by
    rw [EventuallyEq.partialV_eq hβ1_eq,
      partialV_div (differentiableAt_sliceV_of_contDiffOn hA_cd hD hp)
        (differentiableAt_sliceV_of_contDiffOn hΦ hD hp) hΦp,
      partialV_add (differentiableAt_sliceV_of_contDiffOn (ContDiffOn.partialU hlogμ hD) hD hp)
        (differentiableAt_sliceV_of_contDiffOn h2U_cd hD hp),
      partialV_const_mul]
  have hU_β2 : partialU (canonBeta2 μ Φ Ψ) p =
      ((partialU (partialV (fun r ↦ Real.log |μ r|)) p +
          2 * partialU (fun q ↦ partialV Φ q / Φ q) p) * Ψ p -
        (partialV (fun r ↦ Real.log |μ r|) p + 2 * (partialV Φ p / Φ p)) * partialU Ψ p) /
        Ψ p ^ 2 := by
    rw [EventuallyEq.partialU_eq hβ2_eq,
      partialU_div (differentiableAt_sliceU_of_contDiffOn hB_cd hD hp)
        (differentiableAt_sliceU_of_contDiffOn hΨ hD hp) hΨp,
      partialU_add (differentiableAt_sliceU_of_contDiffOn (ContDiffOn.partialV hlogμ hD) hD hp)
        (differentiableAt_sliceU_of_contDiffOn h2V_cd hD hp),
      partialU_const_mul]
  rw [partialV_partialU_log_abs_div hD hΦ hΨ hΦ_ne hΨ_ne hp, hV_β1, hU_β2,
    partialU_partialV_eq_partialV_partialU hlogμ hD hp,
    canonGamma1_def, canonGamma2_def, canonBeta1_def, canonBeta2_def]
  field_simp [hΦp, hΨp]; ring

/-- Algebraic verification of all six equations of `\eqref{eq:BasicSystem}`
(`SatisfiesBasicSystemOn`) for the reconstructed functions `canonGamma1`–`canonBeta2`
(`\eqref{eq:3.7}`–`\eqref{eq:3.7-a}`) from a smooth solution $(\Phi, \Psi)$ of `\eqref{eq:4.1}`
and `\eqref{eq:4.3}` on an open domain `D` where `Φ > 0`, `Ψ > 0`, `μ ≠ 0`, and
$4\nu^2 + 4\lambda^2 - 1 \neq 0$. -/
theorem satisfiesBasicSystemOn_of_canonSystem
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {ν lam μ Φ Ψ : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D) (hμ : ContDiffOn ℝ ∞ μ D)
    (hΦ : ContDiffOn ℝ ∞ Φ D) (hΨ : ContDiffOn ℝ ∞ Ψ D)
    (hμ_ne : ∀ p ∈ D, μ p ≠ 0)
    (hden : ∀ p ∈ D, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0)
    (hΦ_pos : ∀ p ∈ D, 0 < Φ p) (hΨ_pos : ∀ p ∈ D, 0 < Ψ p)
    (hΦ_v : ∀ p ∈ D, partialV Φ p = phi1 ν lam μ p * Φ p + phi2 ν lam μ p * Ψ p)
    (hΨ_u : ∀ p ∈ D, partialU Ψ p = phi3 ν lam μ p * Φ p + phi4 ν lam μ p * Ψ p)
    (hcompat : SatisfiesCanonCompatOn ν lam μ Φ Ψ D) :
    SatisfiesBasicSystemOn Φ Ψ ν lam μ
      (canonGamma1 Φ Ψ) (canonGamma2 Φ Ψ) (canonBeta1 μ Φ Ψ) (canonBeta2 μ Φ Ψ) D := by
  have hΦ_ne : ∀ p ∈ D, Φ p ≠ 0 := fun p hp ↦ (hΦ_pos p hp).ne'
  have hΨ_ne : ∀ p ∈ D, Ψ p ≠ 0 := fun p hp ↦ (hΨ_pos p hp).ne'
  intro p hp
  have hμp := hμ_ne p hp; have hΦp := hΦ_ne p hp; have hΨp := hΨ_ne p hp
  have hdenp := hden p hp
  have hlogU := partialU_log_abs_eq hD hμ hμ_ne hp
  have hlogV := partialV_log_abs_eq hD hμ hμ_ne hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [canonGamma2_def, canonBeta1_def, hlogU]; field_simp [hμp, hΦp, hΨp]; ring
  · rw [canonGamma1_def, canonBeta2_def, hlogV]; field_simp [hμp, hΦp, hΨp]; ring
  · rw [hcompat.1 p hp, basicSystem_eq3_of_canon hD hΦ hΨ hΦ_ne hΨ_ne hp]
  · set d := 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 with hd_def
    have hd0 : d ≠ 0 := hdenp
    rw [canonGamma1_def, canonGamma2_def, canonBeta1_def, canonBeta2_def, hlogU, hlogV,
      hΦ_v p hp, hΨ_u p hp, phi1_def, phi2_def, phi3_def, phi4_def,
      partialV_sq_add_sq_sub' hD hν hlam hp, partialU_sq_add_sq_add' hD hν hlam hp, ← hd_def]
    field_simp [hμp, hΦp, hΨp, hd0]
    rw [hd_def]; ring
  · set d := 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 with hd_def
    have hd0 : d ≠ 0 := hdenp
    rw [canonGamma1_def, canonGamma2_def, canonBeta1_def, canonBeta2_def, hlogU, hlogV,
      hΦ_v p hp, hΨ_u p hp, phi1_def, phi2_def, phi3_def, phi4_def,
      partialV_sq_add_sq_sub' hD hν hlam hp, partialU_sq_add_sq_add' hD hν hlam hp, ← hd_def]
    field_simp [hμp, hΦp, hΨp, hd0]
    rw [hd_def]; ring
  · have h6 := hcompat.2 p hp
    rw [basicSystem_eq6_of_canon hD hμ hΦ hΨ hμ_ne hΦ_ne hΨ_ne hp] at h6
    linear_combination h6

/-- First positivity inequality $\mu_u / (\mu (2\gamma_2 + \beta_1)) > 0$ (Section 4,
lines 591–594) at points where $\mu_u \neq 0$, where the quotient equals $\Phi > 0$. -/
theorem canon_positivity_ineq_u {D : Set (ℝ × ℝ)} (hD : IsOpen D) {μ Φ Ψ : ℝ × ℝ → ℝ}
    (hμ : ContDiffOn ℝ ∞ μ D) (hμ_ne : ∀ p ∈ D, μ p ≠ 0)
    (hΦ_pos : ∀ p ∈ D, 0 < Φ p) (hΨ_pos : ∀ p ∈ D, 0 < Ψ p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hμu : partialU μ p ≠ 0) :
    0 < partialU μ p / (μ p * (2 * canonGamma2 Φ Ψ p + canonBeta1 μ Φ Ψ p)) := by
  have hΦp := (hΦ_pos p hp).ne'; have hΨp := (hΨ_pos p hp).ne'; have hμp := hμ_ne p hp
  have hden : μ p * (2 * canonGamma2 Φ Ψ p + canonBeta1 μ Φ Ψ p) = partialU μ p / Φ p := by
    rw [canonGamma2_def, canonBeta1_def, partialU_log_abs_eq hD hμ hμ_ne hp]
    field_simp [hμp, hΦp, hΨp]; ring
  rw [hden, div_div_eq_mul_div, mul_div_cancel_left₀ _ hμu]
  exact hΦ_pos p hp

/-- Second positivity inequality $\mu_v / (\mu (2\gamma_1 + \beta_2)) > 0$ (Section 4,
lines 591–594) at points where $\mu_v \neq 0$, where the quotient equals $\Psi > 0$. -/
theorem canon_positivity_ineq_v {D : Set (ℝ × ℝ)} (hD : IsOpen D) {μ Φ Ψ : ℝ × ℝ → ℝ}
    (hμ : ContDiffOn ℝ ∞ μ D) (hμ_ne : ∀ p ∈ D, μ p ≠ 0)
    (hΦ_pos : ∀ p ∈ D, 0 < Φ p) (hΨ_pos : ∀ p ∈ D, 0 < Ψ p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hμv : partialV μ p ≠ 0) :
    0 < partialV μ p / (μ p * (2 * canonGamma1 Φ Ψ p + canonBeta2 μ Φ Ψ p)) := by
  have hΦp := (hΦ_pos p hp).ne'; have hΨp := (hΨ_pos p hp).ne'; have hμp := hμ_ne p hp
  have hden : μ p * (2 * canonGamma1 Φ Ψ p + canonBeta2 μ Φ Ψ p) = partialV μ p / Ψ p := by
    rw [canonGamma1_def, canonBeta2_def, partialV_log_abs_eq hD hμ hμ_ne hp]
    field_simp [hμp, hΦp, hΨp]; ring
  rw [hden, div_div_eq_mul_div, mul_div_cancel_left₀ _ hμv]
  exact hΨ_pos p hp

end BasicSystemVerification

section FundamentalTheorem

private lemma phi_congr_on_open {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {ν₁ lam₁ μ₁ ν₂ lam₂ μ₂ : ℝ × ℝ → ℝ}
    (hν : ∀ p ∈ D, ν₁ p = ν₂ p) (hlam : ∀ p ∈ D, lam₁ p = lam₂ p) (hμ : ∀ p ∈ D, μ₁ p = μ₂ p)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    phi1 ν₁ lam₁ μ₁ p = phi1 ν₂ lam₂ μ₂ p ∧
    phi2 ν₁ lam₁ μ₁ p = phi2 ν₂ lam₂ μ₂ p ∧
    phi3 ν₁ lam₁ μ₁ p = phi3 ν₂ lam₂ μ₂ p ∧
    phi4 ν₁ lam₁ μ₁ p = phi4 ν₂ lam₂ μ₂ p := by
  have heν : ν₁ =ᶠ[𝓝 p] ν₂ := Filter.eventually_of_mem (hD.mem_nhds hp) hν
  have helam : lam₁ =ᶠ[𝓝 p] lam₂ := Filter.eventually_of_mem (hD.mem_nhds hp) hlam
  have heμ : μ₁ =ᶠ[𝓝 p] μ₂ := Filter.eventually_of_mem (hD.mem_nhds hp) hμ
  have he1 : (fun q ↦ lam₁ q ^ 2 + ν₁ q ^ 2 - ν₁ q) =ᶠ[𝓝 p]
      fun q ↦ lam₂ q ^ 2 + ν₂ q ^ 2 - ν₂ q := by
    filter_upwards [heν, helam] with q h1 h2 using by rw [h1, h2]
  have he4 : (fun q ↦ lam₁ q ^ 2 + ν₁ q ^ 2 + ν₁ q) =ᶠ[𝓝 p]
      fun q ↦ lam₂ q ^ 2 + ν₂ q ^ 2 + ν₂ q := by
    filter_upwards [heν, helam] with q h1 h2 using by rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [phi1_def, phi1_def, hν p hp, hlam p hp, hμ p hp,
      EventuallyEq.partialV_eq he1, EventuallyEq.partialV_eq heμ]
  · rw [phi2_def, phi2_def, hν p hp, hlam p hp, hμ p hp,
      EventuallyEq.partialU_eq helam, EventuallyEq.partialU_eq heν, EventuallyEq.partialU_eq heμ]
  · rw [phi3_def, phi3_def, hν p hp, hlam p hp, hμ p hp,
      EventuallyEq.partialV_eq heν, EventuallyEq.partialV_eq helam, EventuallyEq.partialV_eq heμ]
  · rw [phi4_def, phi4_def, hν p hp, hlam p hp, hμ p hp,
      EventuallyEq.partialU_eq he4, EventuallyEq.partialU_eq heμ]

private lemma linear_ode_zero_of_init_zero {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a : ℝ} (ha : a ∈ I) {f g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g I)
    (hf : ∀ x ∈ I, HasDerivAt f (g x * f x) x) (h0 : f a = 0) :
    ∀ x ∈ I, f x = 0 := by
  let F : ℝ → ℝ := fun x ↦ f x * Real.exp (-(∫ t in a..x, g t))
  have hderiv : ∀ x ∈ I, HasDerivAt F 0 x := fun x hx ↦ by
    have hint : HasDerivAt (fun s ↦ ∫ t in a..s, g t) (g x) x :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg.continuousOn.mono (hI_conv.ordConnected.uIcc_subset ha hx)).intervalIntegrable)
        (hg.continuousOn.stronglyMeasurableAtFilter hI_open x hx)
        (hg.continuousOn.continuousAt (hI_open.mem_nhds hx))
    have hmul := (hf x hx).mul hint.neg.exp
    convert hmul using 1; ring
  intro x hx
  have hconst := hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv s hs).deriv) hx ha
  dsimp only [F] at hconst
  rw [h0, zero_mul] at hconst
  exact (mul_eq_zero.mp hconst).resolve_right (Real.exp_pos _).ne'

private lemma sliceV_ratio_of_canonCauchy {I J : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hJ_open : IsOpen J) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) {c₁ c₂ : ℝ}
    {ν lam μ Φ Ψ : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ ∞ ν (I ×ˢ J)) (hlam : ContDiffOn ℝ ∞ lam (I ×ˢ J))
    (hμ : ContDiffOn ℝ ∞ μ (I ×ˢ J)) (hΨ : ContDiffOn ℝ ∞ Ψ (I ×ˢ J))
    (hμ_ne : ∀ p ∈ I ×ˢ J, μ p ≠ 0)
    (hden : ∀ p ∈ I ×ˢ J, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0)
    (hΨ_pos : ∀ p ∈ I ×ˢ J, 0 < Ψ p)
    (hcauchy : SatisfiesCanonCauchyOn ν lam μ Φ Ψ I J p₀ c₁ c₂) :
    ∀ u ∈ I, Φ (u, p₀.2) / Ψ (u, p₀.2) = Real.exp (c₂ - c₁) := by
  have hD_open : IsOpen (I ×ˢ J) := hI_open.prod hJ_open
  have hp3_cd := (contDiffOn_phi3 hD_open hν hlam hμ hμ_ne hden).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦ ⟨hu, hp₀.2⟩
  have hp4_cd := (contDiffOn_phi4 hD_open hν hlam hμ hμ_ne hden).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦ ⟨hu, hp₀.2⟩
  let q : ℝ → ℝ := fun t ↦
    Real.exp (c₂ - c₁) * phi3 ν lam μ (t, p₀.2) + phi4 ν lam μ (t, p₀.2)
  have hq_cd : ContDiffOn ℝ ∞ q I := (contDiffOn_const.mul hp3_cd).add hp4_cd
  let h : ℝ → ℝ := fun u ↦ Real.exp (c₂ - c₁) * Ψ (u, p₀.2) - Φ (u, p₀.2)
  have hh_deriv : ∀ u ∈ I, HasDerivAt h (phi4 ν lam μ (u, p₀.2) * h u) u := fun u hu ↦ by
    have hdΨ : HasDerivAt (fun s ↦ Ψ (s, p₀.2))
        (phi3 ν lam μ (u, p₀.2) * Φ (u, p₀.2) + phi4 ν lam μ (u, p₀.2) * Ψ (u, p₀.2)) u := by
      have hpt : (u, p₀.2) ∈ I ×ˢ J := Set.mk_mem_prod hu hp₀.2
      rw [← hcauchy.2.1 (u, p₀.2) hpt]
      exact hasDerivAt_partialU_of_contDiffOn hΨ hD_open hpt
    have hdInt : HasDerivAt (fun s ↦ ∫ t in p₀.1..s, q t) (q u) u :=
      intervalIntegral.integral_hasDerivAt_right
        ((hq_cd.continuousOn.mono (hI_conv.ordConnected.uIcc_subset hp₀.1 hu)).intervalIntegrable)
        (hq_cd.continuousOn.stronglyMeasurableAtFilter hI_open u hu)
        (hq_cd.continuousOn.continuousAt (hI_open.mem_nhds hu))
    have hdG1 : HasDerivAt (fun s ↦ canonG1 ν lam μ p₀ c₁ c₂ s)
        (canonG1 ν lam μ p₀ c₁ c₂ u * q u) u := by
      simpa [canonG1_def, q] using (hdInt.sub_const c₁).exp
    have hev : (fun s ↦ Φ (s, p₀.2)) =ᶠ[𝓝 u] fun s ↦ canonG1 ν lam μ p₀ c₁ c₂ s :=
      Filter.eventually_of_mem (hI_open.mem_nhds hu) hcauchy.2.2.1
    have hdΦ : HasDerivAt (fun s ↦ Φ (s, p₀.2)) (Φ (u, p₀.2) * q u) u := by
      rw [hcauchy.2.2.1 u hu]; exact hdG1.congr_of_eventuallyEq hev
    have hd := (hdΨ.const_mul (Real.exp (c₂ - c₁))).sub hdΦ
    convert hd using 1; dsimp only [h, q]; ring
  have hh0 : h p₀.1 = 0 := by
    dsimp only [h]
    rw [hcauchy.2.2.1 p₀.1 hp₀.1, hcauchy.2.2.2 p₀.2 hp₀.2, canonG1_base, canonG2_base,
      ← Real.exp_add, show c₂ - c₁ + -c₂ = -c₁ by ring, sub_self]
  have hh_zero := linear_ode_zero_of_init_zero hI_open hI_conv hp₀.1 hp4_cd hh_deriv hh0
  intro u hu
  have hEq : Φ (u, p₀.2) = Real.exp (c₂ - c₁) * Ψ (u, p₀.2) :=
    (sub_eq_zero.mp (hh_zero u hu)).symm
  rw [hEq, mul_div_cancel_right₀ _ (hΨ_pos (u, p₀.2) ⟨hu, hp₀.2⟩).ne']

private lemma sliceU_ratio_of_canonCauchy {I J : Set ℝ} (hI_open : IsOpen I)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) {c₁ c₂ : ℝ}
    {ν lam μ Φ Ψ : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ ∞ ν (I ×ˢ J)) (hlam : ContDiffOn ℝ ∞ lam (I ×ˢ J))
    (hμ : ContDiffOn ℝ ∞ μ (I ×ˢ J)) (hΦ : ContDiffOn ℝ ∞ Φ (I ×ˢ J))
    (hμ_ne : ∀ p ∈ I ×ˢ J, μ p ≠ 0)
    (hden : ∀ p ∈ I ×ˢ J, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0)
    (hΦ_pos : ∀ p ∈ I ×ˢ J, 0 < Φ p)
    (hcauchy : SatisfiesCanonCauchyOn ν lam μ Φ Ψ I J p₀ c₁ c₂) :
    ∀ v ∈ J, Ψ (p₀.1, v) / Φ (p₀.1, v) = Real.exp (c₁ - c₂) := by
  have hD_open : IsOpen (I ×ˢ J) := hI_open.prod hJ_open
  have hp1_cd := (contDiffOn_phi1 hD_open hν hlam hμ hμ_ne hden).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun v hv ↦ ⟨hp₀.1, hv⟩
  have hp2_cd := (contDiffOn_phi2 hD_open hν hlam hμ hμ_ne hden).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun v hv ↦ ⟨hp₀.1, hv⟩
  let r : ℝ → ℝ := fun t ↦
    phi1 ν lam μ (p₀.1, t) + Real.exp (c₁ - c₂) * phi2 ν lam μ (p₀.1, t)
  have hr_cd : ContDiffOn ℝ ∞ r J := hp1_cd.add (contDiffOn_const.mul hp2_cd)
  let k : ℝ → ℝ := fun v ↦ Real.exp (c₁ - c₂) * Φ (p₀.1, v) - Ψ (p₀.1, v)
  have hk_deriv : ∀ v ∈ J, HasDerivAt k (phi1 ν lam μ (p₀.1, v) * k v) v := fun v hv ↦ by
    have hdΦ : HasDerivAt (fun s ↦ Φ (p₀.1, s))
        (phi1 ν lam μ (p₀.1, v) * Φ (p₀.1, v) + phi2 ν lam μ (p₀.1, v) * Ψ (p₀.1, v)) v := by
      have hpt : (p₀.1, v) ∈ I ×ˢ J := Set.mk_mem_prod hp₀.1 hv
      rw [← hcauchy.1 (p₀.1, v) hpt]
      exact hasDerivAt_partialV_of_contDiffOn hΦ hD_open hpt
    have hdInt : HasDerivAt (fun s ↦ ∫ t in p₀.2..s, r t) (r v) v :=
      intervalIntegral.integral_hasDerivAt_right
        ((hr_cd.continuousOn.mono (hJ_conv.ordConnected.uIcc_subset hp₀.2 hv)).intervalIntegrable)
        (hr_cd.continuousOn.stronglyMeasurableAtFilter hJ_open v hv)
        (hr_cd.continuousOn.continuousAt (hJ_open.mem_nhds hv))
    have hdG2 : HasDerivAt (fun s ↦ canonG2 ν lam μ p₀ c₁ c₂ s)
        (canonG2 ν lam μ p₀ c₁ c₂ v * r v) v := by
      simpa [canonG2_def, r] using (hdInt.sub_const c₂).exp
    have hev : (fun s ↦ Ψ (p₀.1, s)) =ᶠ[𝓝 v] fun s ↦ canonG2 ν lam μ p₀ c₁ c₂ s :=
      Filter.eventually_of_mem (hJ_open.mem_nhds hv) hcauchy.2.2.2
    have hdΨ : HasDerivAt (fun s ↦ Ψ (p₀.1, s)) (Ψ (p₀.1, v) * r v) v := by
      rw [hcauchy.2.2.2 v hv]; exact hdG2.congr_of_eventuallyEq hev
    have hd := (hdΦ.const_mul (Real.exp (c₁ - c₂))).sub hdΨ
    convert hd using 1; dsimp only [k, r]; ring
  have hk0 : k p₀.2 = 0 := by
    dsimp only [k]
    rw [hcauchy.2.2.1 p₀.1 hp₀.1, hcauchy.2.2.2 p₀.2 hp₀.2, canonG1_base, canonG2_base,
      ← Real.exp_add, show c₁ - c₂ + -c₁ = -c₂ by ring, sub_self]
  have hk_zero := linear_ode_zero_of_init_zero hJ_open hJ_conv hp₀.2 hp1_cd hk_deriv hk0
  intro v hv
  have hEq : Ψ (p₀.1, v) = Real.exp (c₁ - c₂) * Φ (p₀.1, v) :=
    (sub_eq_zero.mp (hk_zero v hv)).symm
  rw [hEq, mul_div_cancel_right₀ _ (hΦ_pos (p₀.1, v) ⟨hp₀.1, hv⟩).ne']

/-- Existence part of Theorem 4.1: given smooth functions
$\nu, \lambda, \mu$ on an open rectangle `I ×ˢ J` with $\mu \neq 0$ and
$4\nu^2 + 4\lambda^2 - 1 \neq 0$, together with a smooth solution $(\Phi, \Psi)$ of the Cauchy
problem `SatisfiesCanonCauchyOn` satisfying the compatibility equations `SatisfiesCanonCompatOn`,
there exists locally around `p₀` an open convex sub-rectangle `I' ×ˢ J' ⊆ I ×ˢ J` and a
marginally trapped surface `z` of general type parametrized by canonical principal parameters on
`I' ×ˢ J'` with $E = \Phi^2$, $G = \Psi^2$, and geometric functions $\nu, \lambda, \mu$. -/
theorem fundamentalTheorem_canonicalParameters_exists
    {I J : Set ℝ} (hI_open : IsOpen I) (hJ_open : IsOpen J)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) {c₁ c₂ : ℝ}
    {ν lam μ Φ Ψ : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ ∞ ν (I ×ˢ J)) (hlam : ContDiffOn ℝ ∞ lam (I ×ˢ J))
    (hμ : ContDiffOn ℝ ∞ μ (I ×ˢ J)) (hΦ : ContDiffOn ℝ ∞ Φ (I ×ˢ J))
    (hΨ : ContDiffOn ℝ ∞ Ψ (I ×ˢ J))
    (hμ_ne : ∀ p ∈ I ×ˢ J, μ p ≠ 0)
    (hden : ∀ p ∈ I ×ˢ J, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0)
    (hcauchy : SatisfiesCanonCauchyOn ν lam μ Φ Ψ I J p₀ c₁ c₂)
    (hcompat : SatisfiesCanonCompatOn ν lam μ Φ Ψ (I ×ˢ J)) :
    ∃ (I' J' : Set ℝ) (z : ℝ × ℝ → Minkowski31),
      IsOpen I' ∧ Convex ℝ I' ∧ IsOpen J' ∧ Convex ℝ J' ∧
      p₀ ∈ I' ×ˢ J' ∧ I' ×ˢ J' ⊆ I ×ˢ J ∧
      IsCanonicalPrincipalParamOn z (I' ×ˢ J') p₀ c₁ c₂ ∧
      ∀ p ∈ I' ×ˢ J',
        firstFundE z p = Φ p ^ 2 ∧
        firstFundG z p = Ψ p ^ 2 ∧
        geomNu z p = ν p ∧
        geomLambda z p = lam p ∧
        geomMu z p = μ p := by
  have hD_open : IsOpen (I ×ˢ J) := hI_open.prod hJ_open
  have hΦ0_pos : 0 < Φ p₀ := by
    rw [show Φ p₀ = Φ (p₀.1, p₀.2) from rfl, hcauchy.2.2.1 p₀.1 hp₀.1, canonG1_base]
    exact Real.exp_pos _
  have hΨ0_pos : 0 < Ψ p₀ := by
    rw [show Ψ p₀ = Ψ (p₀.1, p₀.2) from rfl, hcauchy.2.2.2 p₀.2 hp₀.2, canonG2_base]
    exact Real.exp_pos _
  have hΦ_nhds : {p | 0 < Φ p} ∈ 𝓝 p₀ :=
    (hΦ.continuousOn.continuousAt (hD_open.mem_nhds hp₀)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hΦ0_pos)
  have hΨ_nhds : {p | 0 < Ψ p} ∈ 𝓝 p₀ :=
    (hΨ.continuousOn.continuousAt (hD_open.mem_nhds hp₀)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hΨ0_pos)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hD_open.mem_nhds hp₀) (Filter.inter_mem hΦ_nhds hΨ_nhds))
  let I₀ : Set ℝ := Set.Ioo (p₀.1 - r) (p₀.1 + r)
  let J₀ : Set ℝ := Set.Ioo (p₀.2 - r) (p₀.2 + r)
  have hI₀_open : IsOpen I₀ := isOpen_Ioo
  have hJ₀_open : IsOpen J₀ := isOpen_Ioo
  have hI₀J₀_open : IsOpen (I₀ ×ˢ J₀) := hI₀_open.prod hJ₀_open
  have hp₀_0 : p₀ ∈ I₀ ×ˢ J₀ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hball : I₀ ×ˢ J₀ ⊆ Metric.ball p₀ r := fun q hq ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_sub_lt_iff.mpr ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩)
      (abs_sub_lt_iff.mpr ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩)
  have hsub0 : I₀ ×ˢ J₀ ⊆ I ×ˢ J := fun q hq ↦ (hr_sub (hball hq)).1
  have hΦ_pos0 : ∀ q ∈ I₀ ×ˢ J₀, 0 < Φ q := fun q hq ↦ (hr_sub (hball hq)).2.1
  have hΨ_pos0 : ∀ q ∈ I₀ ×ˢ J₀, 0 < Ψ q := fun q hq ↦ (hr_sub (hball hq)).2.2
  have hΦ_ne0 : ∀ q ∈ I₀ ×ˢ J₀, Φ q ≠ 0 := fun q hq ↦ (hΦ_pos0 q hq).ne'
  have hΨ_ne0 : ∀ q ∈ I₀ ×ˢ J₀, Ψ q ≠ 0 := fun q hq ↦ (hΨ_pos0 q hq).ne'
  have hμ_ne0 : ∀ q ∈ I₀ ×ˢ J₀, μ q ≠ 0 := fun q hq ↦ hμ_ne q (hsub0 hq)
  have hden0 : ∀ q ∈ I₀ ×ˢ J₀, 4 * ν q ^ 2 + 4 * lam q ^ 2 - 1 ≠ 0 :=
    fun q hq ↦ hden q (hsub0 hq)
  have hν0 := hν.mono hsub0; have hlam0 := hlam.mono hsub0; have hμ0 := hμ.mono hsub0
  have hΦ0 := hΦ.mono hsub0; have hΨ0 := hΨ.mono hsub0
  have hsys0 := satisfiesBasicSystemOn_of_canonSystem hI₀J₀_open hν0 hlam0 hμ0 hΦ0 hΨ0
    hμ_ne0 hden0 hΦ_pos0 hΨ_pos0 (fun q hq ↦ hcauchy.1 q (hsub0 hq))
    (fun q hq ↦ hcauchy.2.1 q (hsub0 hq)) (hcompat.mono hsub0)
  have hΦ_v_γ : ∀ q ∈ I₀ ×ˢ J₀, partialV Φ q = -Φ q * Ψ q * canonGamma1 Φ Ψ q := fun q hq ↦ by
    rw [canonGamma1_def]; field_simp [hΦ_ne0 q hq, hΨ_ne0 q hq]
  have hΨ_u_γ : ∀ q ∈ I₀ ×ˢ J₀, partialU Ψ q = -Φ q * Ψ q * canonGamma2 Φ Ψ q := fun q hq ↦ by
    rw [canonGamma2_def]; field_simp [hΦ_ne0 q hq, hΨ_ne0 q hq]
  obtain ⟨I', J', z, hI'_open, hI'_conv, hJ'_open, hJ'_conv, hp₀', hsub', hz_pp, hz_eq⟩ :=
    bonnet_exists_marginallyTrapped_of_basicSystem hI₀J₀_open hp₀_0
      hΦ0 hΨ0 hν0 hlam0 hμ0
      (contDiffOn_canonGamma1 hI₀J₀_open hΦ0 hΨ0 hΦ_ne0 hΨ_ne0)
      (contDiffOn_canonGamma2 hI₀J₀_open hΦ0 hΨ0 hΦ_ne0 hΨ_ne0)
      (contDiffOn_canonBeta1 hI₀J₀_open hμ0 hΦ0 hΨ0 hμ_ne0 hΦ_ne0 hΨ_ne0)
      (contDiffOn_canonBeta2 hI₀J₀_open hμ0 hΦ0 hΨ0 hμ_ne0 hΦ_ne0 hΨ_ne0)
      hΦ_pos0 hΨ_pos0 hμ_ne0 hΦ_v_γ hΨ_u_γ hsys0
  have hsub_IJ : I' ×ˢ J' ⊆ I ×ˢ J := hsub'.trans hsub0
  have hI'_sub : I' ⊆ I := fun u hu ↦ (hsub_IJ (Set.mk_mem_prod hu hp₀'.2)).1
  have hJ'_sub : J' ⊆ J := fun v hv ↦ (hsub_IJ (Set.mk_mem_prod hp₀'.1 hv)).2
  have hgen : IsGeneralTypeOn z (I' ×ˢ J') :=
    hz_pp.isGeneralTypeOn_iff_four_mul.mpr fun p hp ↦ by
      rw [(hz_eq p hp).2.2.1, (hz_eq p hp).2.2.2.1]
      exact hden p (hsub_IJ hp)
  have hsqrtE : ∀ p ∈ I' ×ˢ J', Real.sqrt (firstFundE z p) = Φ p := fun p hp ↦ by
    rw [(hz_eq p hp).1, Real.sqrt_sq (hΦ_pos0 p (hsub' hp)).le]
  have hsqrtG : ∀ p ∈ I' ×ˢ J', Real.sqrt (firstFundG z p) = Ψ p := fun p hp ↦ by
    rw [(hz_eq p hp).2.1, Real.sqrt_sq (hΨ_pos0 p (hsub' hp)).le]
  have hphi_eq : ∀ p ∈ I' ×ˢ J',
      phi1 (geomNu z) (geomLambda z) (geomMu z) p = phi1 ν lam μ p ∧
      phi2 (geomNu z) (geomLambda z) (geomMu z) p = phi2 ν lam μ p ∧
      phi3 (geomNu z) (geomLambda z) (geomMu z) p = phi3 ν lam μ p ∧
      phi4 (geomNu z) (geomLambda z) (geomMu z) p = phi4 ν lam μ p := fun p hp ↦
    phi_congr_on_open (hI'_open.prod hJ'_open) (fun q hq ↦ (hz_eq q hq).2.2.1)
      (fun q hq ↦ (hz_eq q hq).2.2.2.1) (fun q hq ↦ (hz_eq q hq).2.2.2.2.1) hp
  have hcauchy' := hcauchy.mono hI'_sub hJ'_sub
  have hratioV := sliceV_ratio_of_canonCauchy hI'_open hI'_conv hJ'_open hp₀'
    (hν.mono hsub_IJ) (hlam.mono hsub_IJ) (hμ.mono hsub_IJ) (hΨ.mono hsub_IJ)
    (fun p hp ↦ hμ_ne p (hsub_IJ hp)) (fun p hp ↦ hden p (hsub_IJ hp))
    (fun p hp ↦ hΨ_pos0 p (hsub' hp)) hcauchy'
  have hratioU := sliceU_ratio_of_canonCauchy hI'_open hJ'_open hJ'_conv hp₀'
    (hν.mono hsub_IJ) (hlam.mono hsub_IJ) (hμ.mono hsub_IJ) (hΦ.mono hsub_IJ)
    (fun p hp ↦ hμ_ne p (hsub_IJ hp)) (fun p hp ↦ hden p (hsub_IJ hp))
    (fun p hp ↦ hΦ_pos0 p (hsub' hp)) hcauchy'
  have hcanon : IsCanonicalPrincipalParamOn z (I' ×ˢ J') p₀ c₁ c₂ := by
    rw [isCanonicalPrincipalParamOn_iff]
    refine ⟨hz_pp, hgen, hp₀', ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    constructor
    · rw [canonPhi_indep_v hz_pp hgen hJ'_open hJ'_conv Set.Subset.rfl hp₀' c₁ hu hv,
        canonPhi_def, intervalIntegral.integral_same, neg_zero, zero_sub,
        hsqrtE (u, p₀.2) ⟨hu, hp₀'.2⟩, hcauchy'.2.2.1 u hu, canonG1_def]
      have hint : ∫ s in p₀.1..u, canonBeta z (s, p₀.2) =
          ∫ s in p₀.1..u,
            (Real.exp (c₂ - c₁) * phi3 ν lam μ (s, p₀.2) + phi4 ν lam μ (s, p₀.2)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hsI : s ∈ I' := hI'_conv.ordConnected.uIcc_subset hp₀'.1 hu hs
        have hpt : (s, p₀.2) ∈ I' ×ˢ J' := ⟨hsI, hp₀'.2⟩
        rw [canonBeta_def, (hphi_eq _ hpt).2.2.1, (hphi_eq _ hpt).2.2.2,
          hsqrtE _ hpt, hsqrtG _ hpt, hratioV s hsI, mul_comm]
      rw [hint, ← Real.exp_add, show (∫ t in p₀.1..u,
          (Real.exp (c₂ - c₁) * phi3 ν lam μ (t, p₀.2) + phi4 ν lam μ (t, p₀.2))) - c₁ +
          (-(∫ t in p₀.1..u,
            (Real.exp (c₂ - c₁) * phi3 ν lam μ (t, p₀.2) + phi4 ν lam μ (t, p₀.2))) + c₁) =
          0 by ring, Real.exp_zero]
    · rw [canonPsi_indep_u hz_pp hgen hI'_open hI'_conv Set.Subset.rfl hp₀' c₂ hu hv,
        canonPsi_def, intervalIntegral.integral_same, neg_zero, zero_sub,
        hsqrtG (p₀.1, v) ⟨hp₀'.1, hv⟩, hcauchy'.2.2.2 v hv, canonG2_def]
      have hint : ∫ t in p₀.2..v, canonAlpha z (p₀.1, t) =
          ∫ t in p₀.2..v,
            (phi1 ν lam μ (p₀.1, t) + Real.exp (c₁ - c₂) * phi2 ν lam μ (p₀.1, t)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        have htJ : t ∈ J' := hJ'_conv.ordConnected.uIcc_subset hp₀'.2 hv ht
        have hpt : (p₀.1, t) ∈ I' ×ˢ J' := ⟨hp₀'.1, htJ⟩
        rw [canonAlpha_def, (hphi_eq _ hpt).1, (hphi_eq _ hpt).2.1,
          hsqrtE _ hpt, hsqrtG _ hpt, hratioU t htJ, mul_comm (Real.exp _)]
      rw [hint, ← Real.exp_add, show (∫ t in p₀.2..v,
          (phi1 ν lam μ (p₀.1, t) + Real.exp (c₁ - c₂) * phi2 ν lam μ (p₀.1, t))) - c₂ +
          (-(∫ t in p₀.2..v,
            (phi1 ν lam μ (p₀.1, t) + Real.exp (c₁ - c₂) * phi2 ν lam μ (p₀.1, t))) + c₂) =
          0 by ring, Real.exp_zero]
  exact ⟨I', J', z, hI'_open, hI'_conv, hJ'_open, hJ'_conv, hp₀', hsub_IJ, hcanon,
    fun p hp ↦ ⟨(hz_eq p hp).1, (hz_eq p hp).2.1, (hz_eq p hp).2.2.1,
      (hz_eq p hp).2.2.2.1, (hz_eq p hp).2.2.2.2.1⟩⟩

/-- Uniqueness part of Theorem 4.1: two marginally trapped surfaces of
general type parametrized by canonical principal parameters on the same open convex rectangle
`I ×ˢ J` (with the same basepoint `p₀` and constants `c₁, c₂`) that have identical geometric
functions $\nu, \lambda, \mu$ are related by a rigid motion of $\mathbb{R}^4_1$. -/
theorem fundamentalTheorem_canonicalParameters_unique
    {I J : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ}
    {z₁ z₂ : ℝ × ℝ → Minkowski31}
    (hz₁ : IsCanonicalPrincipalParamOn z₁ (I ×ˢ J) p₀ c₁ c₂)
    (hz₂ : IsCanonicalPrincipalParamOn z₂ (I ×ˢ J) p₀ c₁ c₂)
    (hν : ∀ p ∈ I ×ˢ J, geomNu z₁ p = geomNu z₂ p)
    (hlam : ∀ p ∈ I ×ˢ J, geomLambda z₁ p = geomLambda z₂ p)
    (hμ : ∀ p ∈ I ×ˢ J, geomMu z₁ p = geomMu z₂ p) :
    RelatedByMinkowski31MotionOn z₁ z₂ (I ×ˢ J) := by
  obtain ⟨hz₁_pp, hz₁_gen, hp₀, -⟩ := isCanonicalPrincipalParamOn_iff.mp hz₁
  obtain ⟨hz₂_pp, -, -, -⟩ := isCanonicalPrincipalParamOn_iff.mp hz₂
  have hD_open : IsOpen (I ×ˢ J) := hI_open.prod hJ_open
  have hc₁ := satisfiesCanonCauchyOn_of_isCanonicalPrincipalParamOn hI_conv hJ_conv hz₁
  have hc₂_raw := satisfiesCanonCauchyOn_of_isCanonicalPrincipalParamOn hI_conv hJ_conv hz₂
  have hphi_eq : ∀ p ∈ I ×ˢ J,
      phi1 (geomNu z₁) (geomLambda z₁) (geomMu z₁) p =
        phi1 (geomNu z₂) (geomLambda z₂) (geomMu z₂) p ∧
      phi2 (geomNu z₁) (geomLambda z₁) (geomMu z₁) p =
        phi2 (geomNu z₂) (geomLambda z₂) (geomMu z₂) p ∧
      phi3 (geomNu z₁) (geomLambda z₁) (geomMu z₁) p =
        phi3 (geomNu z₂) (geomLambda z₂) (geomMu z₂) p ∧
      phi4 (geomNu z₁) (geomLambda z₁) (geomMu z₁) p =
        phi4 (geomNu z₂) (geomLambda z₂) (geomMu z₂) p := fun p hp ↦
    phi_congr_on_open hD_open hν hlam hμ hp
  have hc₂ : SatisfiesCanonCauchyOn (geomNu z₁) (geomLambda z₁) (geomMu z₁)
      (fun q ↦ Real.sqrt (firstFundE z₂ q)) (fun q ↦ Real.sqrt (firstFundG z₂ q))
      I J p₀ c₁ c₂ := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · rw [(hphi_eq p hp).1, (hphi_eq p hp).2.1]; exact hc₂_raw.1 p hp
    · rw [(hphi_eq p hp).2.2.1, (hphi_eq p hp).2.2.2]; exact hc₂_raw.2.1 p hp
    · rw [hc₂_raw.2.2.1 u hu, canonG1_def, canonG1_def]
      apply congr_arg fun r ↦ Real.exp (r - c₁)
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hpt : (t, p₀.2) ∈ I ×ˢ J :=
        ⟨hI_conv.ordConnected.uIcc_subset hp₀.1 hu ht, hp₀.2⟩
      rw [(hphi_eq _ hpt).2.2.1, (hphi_eq _ hpt).2.2.2]
    · rw [hc₂_raw.2.2.2 v hv, canonG2_def, canonG2_def]
      apply congr_arg fun r ↦ Real.exp (r - c₂)
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hpt : (p₀.1, t) ∈ I ×ˢ J :=
        ⟨hp₀.1, hJ_conv.ordConnected.uIcc_subset hp₀.2 hv ht⟩
      rw [(hphi_eq _ hpt).1, (hphi_eq _ hpt).2.1]
  have hS₁ := hz₁_pp.isSpacelikeSurfaceOn
  have hS₂ := hz₂_pp.isSpacelikeSurfaceOn
  have hM₁ := hz₁_pp.isMarginallyTrappedOn
  have hsqrt := goursat_unique_of_satisfiesCanonCauchyOn hI_open hI_conv hJ_open hJ_conv hp₀
    hM₁.contDiffOn_geomNu hM₁.contDiffOn_geomLambda hM₁.contDiffOn_geomMu
    (fun _ hp ↦ hz₁_pp.geomMu_ne_zero hp)
    (hz₁_pp.isGeneralTypeOn_iff_four_mul.mp hz₁_gen)
    hS₁.contDiffOn_sqrt_firstFundE hS₁.contDiffOn_sqrt_firstFundG
    hS₂.contDiffOn_sqrt_firstFundE hS₂.contDiffOn_sqrt_firstFundG hc₁ hc₂
  have hE : ∀ p ∈ I ×ˢ J, firstFundE z₁ p = firstFundE z₂ p := fun p hp ↦ by
    have hsq := congr_arg (· ^ 2) (hsqrt p hp).1
    rwa [Real.sq_sqrt (hS₁.firstFundE_pos hp).le, Real.sq_sqrt (hS₂.firstFundE_pos hp).le] at hsq
  have hG : ∀ p ∈ I ×ˢ J, firstFundG z₁ p = firstFundG z₂ p := fun p hp ↦ by
    have hsq := congr_arg (· ^ 2) (hsqrt p hp).2
    rwa [Real.sq_sqrt (hS₁.firstFundG_pos hp).le, Real.sq_sqrt (hS₂.firstFundG_pos hp).le] at hsq
  have hγ₁ : ∀ p ∈ I ×ˢ J, geomGamma1 z₁ p = geomGamma1 z₂ p := fun p hp ↦ by
    rw [hz₁_pp.geomGamma1_eq_neg_partialV_sqrt_div hp,
      hz₂_pp.geomGamma1_eq_neg_partialV_sqrt_div hp, (hsqrt p hp).1, (hsqrt p hp).2]
    have hev : (fun q ↦ Real.sqrt (firstFundE z₁ q)) =ᶠ[𝓝 p]
        fun q ↦ Real.sqrt (firstFundE z₂ q) :=
      Filter.eventually_of_mem (hD_open.mem_nhds hp) fun q hq ↦ (hsqrt q hq).1
    rw [EventuallyEq.partialV_eq hev]
  have hγ₂ : ∀ p ∈ I ×ˢ J, geomGamma2 z₁ p = geomGamma2 z₂ p := fun p hp ↦ by
    rw [hz₁_pp.geomGamma2_eq_neg_partialU_sqrt_div hp,
      hz₂_pp.geomGamma2_eq_neg_partialU_sqrt_div hp, (hsqrt p hp).1, (hsqrt p hp).2]
    have hev : (fun q ↦ Real.sqrt (firstFundG z₁ q)) =ᶠ[𝓝 p]
        fun q ↦ Real.sqrt (firstFundG z₂ q) :=
      Filter.eventually_of_mem (hD_open.mem_nhds hp) fun q hq ↦ (hsqrt q hq).2
    rw [EventuallyEq.partialU_eq hev]
  have hβ₁ : ∀ p ∈ I ×ˢ J, geomBeta1 z₁ p = geomBeta1 z₂ p := fun p hp ↦ by
    rw [hz₁_pp.geomBeta1_eq_inv_sqrt_mul_log hp, hz₂_pp.geomBeta1_eq_inv_sqrt_mul_log hp,
      (hsqrt p hp).1]
    have heμ : (fun q ↦ Real.log |geomMu z₁ q|) =ᶠ[𝓝 p] fun q ↦ Real.log |geomMu z₂ q| :=
      Filter.eventually_of_mem (hD_open.mem_nhds hp) fun q hq ↦ by dsimp only; rw [hμ q hq]
    have heG : (fun q ↦ Real.log (Real.sqrt (firstFundG z₁ q))) =ᶠ[𝓝 p]
        fun q ↦ Real.log (Real.sqrt (firstFundG z₂ q)) :=
      Filter.eventually_of_mem (hD_open.mem_nhds hp) fun q hq ↦ by dsimp only; rw [(hsqrt q hq).2]
    rw [EventuallyEq.partialU_eq heμ, EventuallyEq.partialU_eq heG]
  have hβ₂ : ∀ p ∈ I ×ˢ J, geomBeta2 z₁ p = geomBeta2 z₂ p := fun p hp ↦ by
    rw [hz₁_pp.geomBeta2_eq_inv_sqrt_mul_log hp, hz₂_pp.geomBeta2_eq_inv_sqrt_mul_log hp,
      (hsqrt p hp).2]
    have heμ : (fun q ↦ Real.log |geomMu z₁ q|) =ᶠ[𝓝 p] fun q ↦ Real.log |geomMu z₂ q| :=
      Filter.eventually_of_mem (hD_open.mem_nhds hp) fun q hq ↦ by dsimp only; rw [hμ q hq]
    have heE : (fun q ↦ Real.log (Real.sqrt (firstFundE z₁ q))) =ᶠ[𝓝 p]
        fun q ↦ Real.log (Real.sqrt (firstFundE z₂ q)) :=
      Filter.eventually_of_mem (hD_open.mem_nhds hp) fun q hq ↦ by dsimp only; rw [(hsqrt q hq).1]
    rw [EventuallyEq.partialV_eq heμ, EventuallyEq.partialV_eq heE]
  exact bonnet_unique_of_principalParam hD_open (hI_conv.prod hJ_conv).isPreconnected
    hz₁_pp hz₂_pp hE hG hν hlam hμ hγ₁ hγ₂ hβ₁ hβ₂

/-- Theorem 4.1: Bonnet-type fundamental theorem for marginally trapped
surfaces of general type in $\mathbb{R}^4_1$ in terms of canonical principal parameters. Smooth
functions $\nu, \lambda, \mu$ with $\mu \neq 0$ and $4\nu^2 + 4\lambda^2 - 1 \neq 0$, together
with a smooth solution $(\Phi, \Psi)$ of the canonical Cauchy system
(`\eqref{eq:4.1}`–`\eqref{eq:4.1-i}`) and compatibility equations (`\eqref{eq:4.3}`), determine
locally a unique (up to a rigid motion of $\mathbb{R}^4_1$) marginally trapped surface of general
type parametrized by canonical principal parameters with geometric functions
$\nu, \lambda, \mu$. -/
theorem fundamentalTheorem_canonicalParameters
    {I J : Set ℝ} (hI_open : IsOpen I) (hJ_open : IsOpen J)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) {c₁ c₂ : ℝ}
    {ν lam μ Φ Ψ : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ ∞ ν (I ×ˢ J)) (hlam : ContDiffOn ℝ ∞ lam (I ×ˢ J))
    (hμ : ContDiffOn ℝ ∞ μ (I ×ˢ J)) (hΦ : ContDiffOn ℝ ∞ Φ (I ×ˢ J))
    (hΨ : ContDiffOn ℝ ∞ Ψ (I ×ˢ J))
    (hμ_ne : ∀ p ∈ I ×ˢ J, μ p ≠ 0)
    (hden : ∀ p ∈ I ×ˢ J, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0)
    (hcauchy : SatisfiesCanonCauchyOn ν lam μ Φ Ψ I J p₀ c₁ c₂)
    (hcompat : SatisfiesCanonCompatOn ν lam μ Φ Ψ (I ×ˢ J)) :
    ∃ (I' J' : Set ℝ) (z : ℝ × ℝ → Minkowski31),
      IsOpen I' ∧ Convex ℝ I' ∧ IsOpen J' ∧ Convex ℝ J' ∧
      p₀ ∈ I' ×ˢ J' ∧ I' ×ˢ J' ⊆ I ×ˢ J ∧
      IsCanonicalPrincipalParamOn z (I' ×ˢ J') p₀ c₁ c₂ ∧
      (∀ p ∈ I' ×ˢ J',
        firstFundE z p = Φ p ^ 2 ∧
        firstFundG z p = Ψ p ^ 2 ∧
        geomNu z p = ν p ∧
        geomLambda z p = lam p ∧
        geomMu z p = μ p) ∧
      ∀ z' : ℝ × ℝ → Minkowski31,
        IsCanonicalPrincipalParamOn z' (I' ×ˢ J') p₀ c₁ c₂ →
        (∀ p ∈ I' ×ˢ J', geomNu z' p = ν p ∧ geomLambda z' p = lam p ∧ geomMu z' p = μ p) →
        RelatedByMinkowski31MotionOn z z' (I' ×ˢ J') := by
  obtain ⟨I', J', z, hI'_open, hI'_conv, hJ'_open, hJ'_conv, hp₀', hsub', hcanon, hdata⟩ :=
    fundamentalTheorem_canonicalParameters_exists hI_open hJ_open hp₀
      hν hlam hμ hΦ hΨ hμ_ne hden hcauchy hcompat
  refine ⟨I', J', z, hI'_open, hI'_conv, hJ'_open, hJ'_conv, hp₀', hsub', hcanon, hdata, ?_⟩
  intro z' hz' hdata'
  exact fundamentalTheorem_canonicalParameters_unique hI'_open hI'_conv hJ'_open hJ'_conv
    hcanon hz'
    (fun p hp ↦ (hdata p hp).2.2.1.trans (hdata' p hp).1.symm)
    (fun p hp ↦ (hdata p hp).2.2.2.1.trans (hdata' p hp).2.1.symm)
    (fun p hp ↦ (hdata p hp).2.2.2.2.trans (hdata' p hp).2.2.symm)

end FundamentalTheorem

end Papers.arxiv_2605_08367
