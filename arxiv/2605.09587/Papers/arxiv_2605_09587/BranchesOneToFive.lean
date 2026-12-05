module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Maeta, "Biharmonic rotational surfaces
   in the four-dimensional Euclidean space are minimal", arXiv:2605.09587 (v1),
   https://arxiv.org/abs/2605.09587v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_09587/README.md.
-/

public import Papers.arxiv_2605_09587.Reparametrization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch Classification and Exclusion of Non-Minimal Cases (I)–(V)

This module formalizes Section 3 (`\label{secA1}` through `\label{secB2}`) of Shun Maeta,
*Biharmonic rotational surfaces in the four-dimensional Euclidean space are minimal*
(`arXiv:2605.09587v1`):

1. **Seven-branch classification (`NonMinimalBranch`, `branch_classification`)**:
   every non-minimal `BiharmonicTauSystem` ($\neg(a \equiv 0 \land b \equiv 0 \land c \equiv 0)$)
   with $q(\tau) = (a(\tau), b(\tau)) = P\tau + Q$ falls into one of seven mutually exclusive
   branches (I)–(VII) according to whether $c \equiv 0$ and the rank/vanishing of $(P, Q)$.
2. **Exclusion of Case (I) (`not_caseI`)**:
   $c \equiv 0$ and $P = Q = 0$ contradicts non-minimality.
3. **Exclusion of Case (II) (`not_caseII`)**:
   $c \equiv 0$, $\det(P, Q) = 0$, and $(P, Q) \ne (0, 0)$ yields $r^2 \phi = 0$ on a nonempty
   open interval, contradicting $r > 0$.
4. **Exclusion of Case (III) (`not_caseIII`)**:
   $c \equiv 0$ and $\det(P, Q) \ne 0$ forces
   $r^4(\alpha^2\tau^2 + \beta^2)^3 = \mathrm{const} > 0$,
   yielding the impossible polynomial identity
   $(\alpha^2\tau^2 + \beta^2)^2 = \frac{15}{4}\alpha^4\tau^2 - \frac{3}{2}\alpha^2\beta^2$.
5. **Exclusion of Case (IV) (`not_caseIV`)**:
   $c \not\equiv 0$ and $P = Q = 0$ forces $c = -1/r = \mathrm{const} \ne 0$ on an open interval,
   contradicting $\ddot{c} = c$.
6. **Exclusion of Case (V) (`not_caseV`)**:
   $c \not\equiv 0$ and $q \equiv \mathrm{const} \ne 0$ reduces to
   $G := \dot{c}\dot{r} + c r + (\alpha^2 + c^2) r^2 \equiv 0$, whose higher-order Taylor
   relations at a critical point ($\dot{c}^2 - c^2 < 0$), zero ($\dot{c}^2 - c^2 > 0$), or
   exponential point ($\dot{c}^2 - c^2 = 0$) yield strictly positive derivatives
   $G^{(4)}(0) = \frac{56}{9} > 0$, $\ddot{G}(0) = \frac{3c_1^4}{\alpha^4} > 0$, and
   $\ddot{G}(0) = \frac{c_0^4(c_0^2+4\alpha^2)^2(c_0^2+16\alpha^2)}{8(\alpha^2+c_0^2)^5} > 0$.

## Main declarations

- `Papers.arxiv_2605_09587.NonMinimalBranch`,
  `Papers.arxiv_2605_09587.branch_classification`.
- `Papers.arxiv_2605_09587.not_caseI`, `Papers.arxiv_2605_09587.not_caseII`,
  `Papers.arxiv_2605_09587.not_caseIII`, `Papers.arxiv_2605_09587.not_caseIV`,
  `Papers.arxiv_2605_09587.not_caseV`.

## Source correspondence

- Section 3 (`\label{secA1}`,
  lines 302–597): Propositions `\ref{prop-caseA1}`, `\ref{prop-caseA23}`, `\ref{prop-caseA4}`,
  `\ref{prop-caseB1}`, and `\ref{prop-caseB2}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2605_09587

/-! ### 1. Exhaustive 7-branch classification of non-minimal systems -/

/-- The seven exhaustive non-minimal branches (I)–(VII) of a `BiharmonicTauSystem` with
$a(\tau) = A_1 \tau + A_0$ and $b(\tau) = B_1 \tau + B_0$, where $P = (A_1, B_1)$ and
$Q = (A_0, B_0)$. -/
inductive NonMinimalBranch (S : BiharmonicTauSystem) : Prop where
  | caseI :
      (∀ τ, S.c τ = 0) →
      deriv S.a 0 = 0 → deriv S.b 0 = 0 → S.a 0 = 0 → S.b 0 = 0 →
      NonMinimalBranch S
  | caseII :
      (∀ τ, S.c τ = 0) →
      deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 = 0 →
      (deriv S.a 0 ≠ 0 ∨ deriv S.b 0 ≠ 0 ∨ S.a 0 ≠ 0 ∨ S.b 0 ≠ 0) →
      NonMinimalBranch S
  | caseIII :
      (∀ τ, S.c τ = 0) →
      deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 ≠ 0 →
      NonMinimalBranch S
  | caseIV :
      (∃ τ, S.c τ ≠ 0) →
      deriv S.a 0 = 0 → deriv S.b 0 = 0 → S.a 0 = 0 → S.b 0 = 0 →
      NonMinimalBranch S
  | caseV :
      (∃ τ, S.c τ ≠ 0) →
      deriv S.a 0 = 0 → deriv S.b 0 = 0 → (S.a 0 ≠ 0 ∨ S.b 0 ≠ 0) →
      NonMinimalBranch S
  | caseVI :
      (∃ τ, S.c τ ≠ 0) →
      deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 = 0 →
      (deriv S.a 0 ≠ 0 ∨ deriv S.b 0 ≠ 0) →
      NonMinimalBranch S
  | caseVII :
      (∃ τ, S.c τ ≠ 0) →
      deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 ≠ 0 →
      NonMinimalBranch S

/-- Every `BiharmonicTauSystem` is either minimal (`S.IsMinimal`) or belongs to one of the
seven branches `NonMinimalBranch S`. -/
theorem branch_classification (S : BiharmonicTauSystem) :
    S.IsMinimal ∨ NonMinimalBranch S := by
  by_cases hc : ∀ τ, S.c τ = 0
  · by_cases hdet : deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 = 0
    · by_cases hpq : deriv S.a 0 = 0 ∧ deriv S.b 0 = 0 ∧ S.a 0 = 0 ∧ S.b 0 = 0
      · obtain ⟨ha1, hb1, ha0, hb0⟩ := hpq
        exact Or.inr (NonMinimalBranch.caseI hc ha1 hb1 ha0 hb0)
      · have hne : deriv S.a 0 ≠ 0 ∨ deriv S.b 0 ≠ 0 ∨ S.a 0 ≠ 0 ∨ S.b 0 ≠ 0 := by tauto
        exact Or.inr (NonMinimalBranch.caseII hc hdet hne)
    · exact Or.inr (NonMinimalBranch.caseIII hc hdet)
  · push Not at hc
    by_cases hdet : deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 = 0
    · by_cases hp : deriv S.a 0 = 0 ∧ deriv S.b 0 = 0
      · obtain ⟨ha1, hb1⟩ := hp
        by_cases hq : S.a 0 = 0 ∧ S.b 0 = 0
        · exact Or.inr (NonMinimalBranch.caseIV hc ha1 hb1 hq.1 hq.2)
        · have hne : S.a 0 ≠ 0 ∨ S.b 0 ≠ 0 := by tauto
          exact Or.inr (NonMinimalBranch.caseV hc ha1 hb1 hne)
      · have hne : deriv S.a 0 ≠ 0 ∨ deriv S.b 0 ≠ 0 := by tauto
        exact Or.inr (NonMinimalBranch.caseVI hc hdet hne)
    · exact Or.inr (NonMinimalBranch.caseVII hc hdet)

/-! ### 2. Planar rotation normalization helpers -/

private lemma exists_angle_unit (u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ θ : ℝ, Real.cos θ * u + Real.sin θ * v > 0 ∧
      -Real.sin θ * u + Real.cos θ * v = 0 := by
  have hnorm_sq : 0 < u ^ 2 + v ^ 2 := by
    rcases huv with hu | hv
    · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
    · nlinarith [sq_nonneg u, sq_pos_of_ne_zero hv]
  let R := Real.sqrt (u ^ 2 + v ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr hnorm_sq
  have hR2 : R ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hnorm_sq.le
  have hunit : (u / R) ^ 2 + (v / R) ^ 2 = 1 := by
    field_simp [hR.ne']; exact hR2.symm
  by_cases hv0 : 0 ≤ v
  · refine ⟨Real.arccos (u / R), ?_, ?_⟩
    · have hcos : Real.cos (Real.arccos (u / R)) = u / R := by
        apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (Real.arccos (u / R)) = v / R := by
        rw [Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq (div_nonneg hv0 hR.le)]
      rw [hcos, hsin]
      have : (u / R) * u + (v / R) * v = R := by
        field_simp [hR.ne']; exact hR2.symm
      linarith
    · have hcos : Real.cos (Real.arccos (u / R)) = u / R := by
        apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (Real.arccos (u / R)) = v / R := by
        rw [Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq (div_nonneg hv0 hR.le)]
      rw [hcos, hsin]; ring
  · push Not at hv0
    refine ⟨-Real.arccos (u / R), ?_, ?_⟩
    · have hcos : Real.cos (-Real.arccos (u / R)) = u / R := by
        rw [Real.cos_neg]; apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (-Real.arccos (u / R)) = v / R := by
        rw [Real.sin_neg, Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by linarith
        have hv_neg : 0 ≤ -(v / R) := by
          rw [← neg_div]; exact div_nonneg (neg_nonneg.mpr hv0.le) hR.le
        have hsq' : (v / R) ^ 2 = (-(v / R)) ^ 2 := by ring
        rw [hsq, hsq', Real.sqrt_sq hv_neg]; ring
      rw [hcos, hsin]
      have : (u / R) * u + (v / R) * v = R := by
        field_simp [hR.ne']; exact hR2.symm
      linarith
    · have hcos : Real.cos (-Real.arccos (u / R)) = u / R := by
        rw [Real.cos_neg]; apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (-Real.arccos (u / R)) = v / R := by
        rw [Real.sin_neg, Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by linarith
        have hv_neg : 0 ≤ -(v / R) := by
          rw [← neg_div]; exact div_nonneg (neg_nonneg.mpr hv0.le) hR.le
        have hsq' : (v / R) ^ 2 = (-(v / R)) ^ 2 := by ring
        rw [hsq, hsq', Real.sqrt_sq hv_neg]; ring
      rw [hcos, hsin]; ring

/-! ### 3. Exclusion of Case (I) -/

/-- **Exclusion of Case (I)**:
if $c \equiv 0$ and $P = Q = 0$, then $a \equiv b \equiv c \equiv 0$, so `S.IsMinimal`. -/
theorem not_caseI (S : BiharmonicTauSystem) (hnot : ¬ S.IsMinimal)
    (hc : ∀ τ, S.c τ = 0)
    (ha1 : deriv S.a 0 = 0) (hb1 : deriv S.b 0 = 0)
    (ha0 : S.a 0 = 0) (hb0 : S.b 0 = 0) : False := by
  apply hnot
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_, hc⟩
  · rw [S.a_eq_affine τ, ha1, ha0]; ring
  · rw [S.b_eq_affine τ, hb1, hb0]; ring

/-! ### 4. Exclusion of Case (II) -/

/-- **Exclusion of Case (II)**:
$c \equiv 0$, $\det(P, Q) = 0$, and $(P, Q) \ne (0, 0)$ cannot occur. -/
theorem not_caseII (S : BiharmonicTauSystem)
    (hc : ∀ τ, S.c τ = 0)
    (hdet : deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 = 0)
    (hne : deriv S.a 0 ≠ 0 ∨ deriv S.b 0 ≠ 0 ∨ S.a 0 ≠ 0 ∨ S.b 0 ≠ 0) : False := by
  have huv : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
      ∀ τ, u * S.b τ - v * S.a τ = 0 := by
    by_cases hp : deriv S.a 0 ≠ 0 ∨ deriv S.b 0 ≠ 0
    · refine ⟨deriv S.a 0, deriv S.b 0, hp, fun τ ↦ ?_⟩
      rw [S.a_eq_affine τ, S.b_eq_affine τ]
      linear_combination hdet
    · push Not at hp
      have hq : S.a 0 ≠ 0 ∨ S.b 0 ≠ 0 := by tauto
      refine ⟨S.a 0, S.b 0, hq, fun τ ↦ ?_⟩
      rw [S.a_eq_affine τ, S.b_eq_affine τ, hp.1, hp.2]
      ring
  obtain ⟨u, v, huv_ne, hcol⟩ := huv
  obtain ⟨θ, _, horth⟩ := exists_angle_unit u v huv_ne
  let S' := S.rotate (-θ)
  have hb'_zero : ∀ τ, S'.b τ = 0 := by
    intro τ
    by_cases hu0 : u = 0
    · simp only [S', BiharmonicTauSystem.rotate_b, Real.sin_neg, Real.cos_neg]
      have hv0 : v ≠ 0 := huv_ne.resolve_left (not_not.mpr hu0)
      have hcos0 : Real.cos θ = 0 := by
        have h' := horth
        rw [hu0, mul_zero, zero_add] at h'
        exact (mul_eq_zero.mp h').resolve_right hv0
      have ha0 : S.a τ = 0 := by
        have := hcol τ; rw [hu0, zero_mul, zero_sub, neg_eq_zero] at this
        exact (mul_eq_zero.mp this).resolve_left hv0
      rw [hcos0, ha0]; ring
    · have h1 := hcol τ
      have hmul : u * S'.b τ = 0 := by
        simp only [S', BiharmonicTauSystem.rotate_b, Real.sin_neg, Real.cos_neg]
        linear_combination Real.cos θ * h1 + S.a τ * horth
      exact (mul_eq_zero.mp hmul).resolve_left hu0
  have ha'_ne : ∃ τ₀, S'.a τ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmin' : S'.IsMinimal := ⟨hall, hb'_zero, hc⟩
    have hmin : S.IsMinimal := (S.isMinimal_rotate_iff (-θ)).mp hmin'
    rcases hne with h | h | h | h
    · have : deriv S.a 0 = 0 := by
        have heq : S.a = fun _ ↦ (0 : ℝ) := funext hmin.1
        rw [heq]; simp
      exact h this
    · have : deriv S.b 0 = 0 := by
        have heq : S.b = fun _ ↦ (0 : ℝ) := funext hmin.2.1
        rw [heq]; simp
      exact h this
    · exact h (hmin.1 0)
    · exact h (hmin.2.1 0)
  obtain ⟨τ₀, ha₀⟩ := ha'_ne
  have ha'_cont : Continuous S'.a := S'.contDiff_a.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (ha'_cont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds ha₀))
  have hdx_zero : ∀ τ ∈ Metric.ball τ₀ δ, deriv S'.x τ = 0 := by
    intro τ hτ
    have ha_ne : S'.a τ ≠ 0 := hball hτ
    have hcomp := S'.comp_eq τ
    have hc' : S'.c τ = 0 := hc τ
    rw [hb'_zero τ, hc'] at hcomp
    simp only [zero_mul, add_zero] at hcomp
    exact (mul_eq_zero.mp hcomp).resolve_left ha_ne
  have hddx_zero : deriv (deriv S'.x) τ₀ = 0 := by
    have hev : deriv S'.x =ᶠ[𝓝 τ₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds τ₀ hδ) hdx_zero
    rw [hev.deriv_eq]; simp
  have hddx_ne : deriv (deriv S'.x) τ₀ ≠ 0 := by
    rw [S'.ode_x τ₀]
    exact mul_ne_zero (pow_ne_zero 2 (S'.ne_zero_r τ₀)) ha₀
  exact hddx_ne hddx_zero

/-! ### 5. Exclusion of Case (III) -/

/-- **Exclusion of Case (III)**:
$c \equiv 0$ and $\det(P, Q) \ne 0$ cannot occur. -/
theorem not_caseIII (S : BiharmonicTauSystem)
    (hc : ∀ τ, S.c τ = 0)
    (hdet : deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 ≠ 0) : False := by
  have hp_ne : deriv S.a 0 ≠ 0 ∨ deriv S.b 0 ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
  obtain ⟨θ, hα_pos, hP2_zero⟩ := exists_angle_unit (deriv S.a 0) (deriv S.b 0) hp_ne
  let S₁ := S.rotate (-θ)
  have ha₁_diff : Differentiable ℝ S₁.a := S₁.contDiff_a.differentiable (by decide)
  have hb₁_diff : Differentiable ℝ S₁.b := S₁.contDiff_b.differentiable (by decide)
  have hP₁_1 : deriv S₁.a 0 = Real.cos θ * deriv S.a 0 + Real.sin θ * deriv S.b 0 := by
    have heq : S₁.a = fun u ↦ Real.cos (-θ) * S.a u - Real.sin (-θ) * S.b u :=
      funext fun u ↦ BiharmonicTauSystem.rotate_a S (-θ) u
    have hd : HasDerivAt S₁.a (Real.cos (-θ) * deriv S.a 0 - Real.sin (-θ) * deriv S.b 0) 0 := by
      rw [heq]
      exact ((S.contDiff_a.differentiable (by decide)) 0).hasDerivAt.const_mul _ |>.sub
        (((S.contDiff_b.differentiable (by decide)) 0).hasDerivAt.const_mul _)
    rw [hd.deriv, Real.cos_neg, Real.sin_neg]; ring
  have hrot : deriv S₁.b 0 = -Real.sin θ * deriv S.a 0 + Real.cos θ * deriv S.b 0 := by
    have heq : S₁.b = fun u ↦ Real.sin (-θ) * S.a u + Real.cos (-θ) * S.b u :=
      funext fun u ↦ BiharmonicTauSystem.rotate_b S (-θ) u
    have hd : HasDerivAt S₁.b (Real.sin (-θ) * deriv S.a 0 + Real.cos (-θ) * deriv S.b 0) 0 := by
      rw [heq]
      exact ((S.contDiff_a.differentiable (by decide)) 0).hasDerivAt.const_mul _ |>.add
        (((S.contDiff_b.differentiable (by decide)) 0).hasDerivAt.const_mul _)
    rw [hd.deriv, Real.cos_neg, Real.sin_neg]
  have hP₁_2 : deriv S₁.b 0 = 0 := by rw [hrot, hP2_zero]
  set α := deriv S₁.a 0
  have hα : 0 < α := by rwa [← hP₁_1] at hα_pos
  let S₂ := S₁.shift (-(S₁.a 0 / α))
  have ha₂ : ∀ τ, S₂.a τ = α * τ := by
    intro τ
    have := S₁.a_eq_affine (τ + -(S₁.a 0 / α))
    change S₁.a (τ + -(S₁.a 0 / α)) = α * τ
    rw [this]; field_simp [hα.ne']; ring
  have hb₂_const : ∀ τ, S₂.b τ = S₁.b 0 := by
    intro τ
    have := S₁.b_eq_affine (τ + -(S₁.a 0 / α))
    change S₁.b (τ + -(S₁.a 0 / α)) = S₁.b 0
    rw [this, hP₁_2]; ring
  set β := S₁.b 0
  have hβ : β ≠ 0 := by
    intro hβ0
    have hdet1 : deriv S₁.a 0 * S₁.b 0 - deriv S₁.b 0 * S₁.a 0 = 0 := by
      rw [hP₁_2]; change α * β - 0 * S₁.a 0 = 0; rw [hβ0]; ring
    have hdet_eq : deriv S₁.a 0 * S₁.b 0 - deriv S₁.b 0 * S₁.a 0 =
        deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 := by
      change α * S₁.b 0 - deriv S₁.b 0 * S₁.a 0 = _
      rw [hP₁_1, hrot]
      simp only [S₁, BiharmonicTauSystem.rotate_a, BiharmonicTauSystem.rotate_b,
        Real.cos_neg, Real.sin_neg]
      have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      linear_combination (deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0) * hsq
    rw [hdet_eq] at hdet1
    exact hdet hdet1
  let x := S₂.x; let y := S₂.y; let r := S₂.r
  have hx1 : Differentiable ℝ x := S₂.contDiff_x.differentiable (by decide)
  have hy1 : Differentiable ℝ y := S₂.contDiff_y.differentiable (by decide)
  have hr1 : Differentiable ℝ r := S₂.contDiff_r.differentiable (by decide)
  have hx2 : Differentiable ℝ (deriv x) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S₂.contDiff_x).2.2.differentiable (by decide)
  have hy2 : Differentiable ℝ (deriv y) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S₂.contDiff_y).2.2.differentiable (by decide)
  have hr2 : Differentiable ℝ (deriv r) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S₂.contDiff_r).2.2.differentiable (by decide)
  have hcomp : ∀ τ, α * τ * deriv x τ + β * deriv y τ = 0 := by
    intro τ
    have h := S₂.comp_eq τ
    rw [ha₂ τ, hb₂_const τ] at h
    have hc2 : S₂.c τ = 0 := hc _
    rw [hc2] at h
    linarith
  let lam : ℝ → ℝ := fun τ ↦ -(deriv x τ / β)
  have hlam_diff : Differentiable ℝ lam := (hx2.div_const β).neg
  have hlam_deriv : ∀ τ, deriv lam τ = -(r τ ^ 2 * α * τ / β) := by
    intro τ
    have hd : HasDerivAt lam (-(deriv (deriv x) τ / β)) τ :=
      ((hx2 τ).hasDerivAt.div_const β).neg
    rw [hd.deriv, S₂.ode_x τ, ha₂ τ]; ring
  have hdy_eq : ∀ τ, deriv y τ = lam τ * α * τ := by
    intro τ
    have := hcomp τ
    simp only [lam]; field_simp [hβ]; linarith
  have hlam_rel : ∀ τ, lam τ * α * β = r τ ^ 2 * (α ^ 2 * τ ^ 2 + β ^ 2) := by
    intro τ
    have hd1 : HasDerivAt (fun u ↦ lam u * α * u)
        ((deriv lam τ * α) * τ + (lam τ * α) * 1) τ :=
      ((hlam_diff τ).hasDerivAt.mul_const α).mul (hasDerivAt_id τ)
    have heq_y : deriv y = fun u ↦ lam u * α * u := funext hdy_eq
    have hddy : deriv (deriv y) τ = deriv lam τ * α * τ + lam τ * α := by
      rw [heq_y, hd1.deriv]; ring
    rw [S₂.ode_y τ, hb₂_const τ, hlam_deriv τ] at hddy
    change r τ ^ 2 * β = -(r τ ^ 2 * α * τ / β) * α * τ + lam τ * α at hddy
    field_simp [hβ] at hddy
    linarith
  let w : ℝ → ℝ := fun τ ↦ α ^ 2 * τ ^ 2 + β ^ 2
  have hw_pos : ∀ τ, 0 < w τ := fun τ ↦ by
    dsimp [w]; nlinarith [sq_nonneg (α * τ), sq_pos_of_ne_zero hβ]
  have hw_diff : Differentiable ℝ w :=
    ((differentiable_const _).mul (differentiable_id.pow 2)).add (differentiable_const _)
  have hw_deriv : ∀ τ, deriv w τ = 2 * α ^ 2 * τ := by
    intro τ
    have hd : HasDerivAt w (α ^ 2 * (2 * τ ^ 1) + 0) τ :=
      (((hasDerivAt_pow 2 τ).const_mul (α ^ 2)).add (hasDerivAt_const τ (β ^ 2)))
    rw [hd.deriv]; ring
  let invK2 : ℝ → ℝ := fun τ ↦ lam τ ^ 2 * w τ
  have hinvK2_deriv : ∀ τ, deriv invK2 τ = 0 := by
    intro τ
    have hd : HasDerivAt invK2
        (2 * lam τ ^ 1 * deriv lam τ * w τ + lam τ ^ 2 * deriv w τ) τ :=
      ((hlam_diff τ).hasDerivAt.pow 2).mul (hw_diff τ).hasDerivAt
    rw [hd.deriv, hlam_deriv τ, hw_deriv τ]
    have hrel := hlam_rel τ
    change lam τ * α * β = r τ ^ 2 * w τ at hrel
    field_simp [hβ]
    linear_combination 2 * lam τ * α * τ * hrel
  have hinvK2_const : ∀ τ, invK2 τ = invK2 0 := fun τ ↦
    is_const_of_deriv_eq_zero ((hlam_diff.pow 2).mul hw_diff) hinvK2_deriv τ 0
  let M := invK2 0 * α ^ 2 * β ^ 2
  have hr4w3 : ∀ τ, r τ ^ 4 * w τ ^ 3 = M := by
    intro τ
    have hrel := hlam_rel τ
    change lam τ * α * β = r τ ^ 2 * w τ at hrel
    have hk := hinvK2_const τ
    change lam τ ^ 2 * w τ = invK2 0 at hk
    calc r τ ^ 4 * w τ ^ 3 = (r τ ^ 2 * w τ) ^ 2 * w τ := by ring
      _ = (lam τ * α * β) ^ 2 * w τ := by rw [← hrel]
      _ = (lam τ ^ 2 * w τ) * α ^ 2 * β ^ 2 := by ring
      _ = M := by rw [hk]
  have h1st : ∀ τ, 4 * deriv r τ * w τ + 3 * r τ * deriv w τ = 0 := by
    intro τ
    have hd : HasDerivAt (fun u ↦ r u ^ 4 * w u ^ 3)
        (4 * r τ ^ 3 * deriv r τ * w τ ^ 3 + r τ ^ 4 * (3 * w τ ^ 2 * deriv w τ)) τ :=
      ((hr1 τ).hasDerivAt.pow 4).mul ((hw_diff τ).hasDerivAt.pow 3)
    have hconst : (fun u ↦ r u ^ 4 * w u ^ 3) = fun _ ↦ M := funext hr4w3
    have hd0 : HasDerivAt (fun u ↦ r u ^ 4 * w u ^ 3) 0 τ := by
      rw [hconst]; exact hasDerivAt_const τ M
    have heq0 := hd.unique hd0
    have hpos : r τ ^ 3 * w τ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (S₂.ne_zero_r τ)) (pow_ne_zero 2 (hw_pos τ).ne')
    have hfac : (r τ ^ 3 * w τ ^ 2) * (4 * deriv r τ * w τ + 3 * r τ * deriv w τ) = 0 := by
      linear_combination heq0
    exact (mul_eq_zero.mp hfac).resolve_left hpos
  have hw2_diff : Differentiable ℝ (deriv w) := by
    have heq : deriv w = fun τ ↦ 2 * α ^ 2 * τ := funext hw_deriv
    rw [heq]; exact (differentiable_const _).mul differentiable_id
  have hw2_deriv : ∀ τ, deriv (deriv w) τ = 2 * α ^ 2 := by
    intro τ
    have heq : deriv w = fun u ↦ 2 * α ^ 2 * u := funext hw_deriv
    rw [heq]; simp
  have h2nd : deriv (fun u ↦ 4 * deriv r u * w u + 3 * r u * deriv w u) 0 = 0 := by
    have heq : (fun u ↦ 4 * deriv r u * w u + 3 * r u * deriv w u) = fun _ ↦ (0 : ℝ) :=
      funext h1st
    rw [heq]; simp
  have hd2 : HasDerivAt (fun u ↦ 4 * deriv r u * w u + 3 * r u * deriv w u)
      ((4 * deriv (deriv r) 0 * w 0 + 4 * deriv r 0 * deriv w 0) +
        (3 * deriv r 0 * deriv w 0 + 3 * r 0 * deriv (deriv w) 0)) 0 :=
    (((hr2 0).hasDerivAt.const_mul 4).mul (hw_diff 0).hasDerivAt).add
      (((hr1 0).hasDerivAt.const_mul 3).mul (hw2_diff 0).hasDerivAt)
  rw [hd2.deriv] at h2nd
  have hddr0 : deriv (deriv r) 0 = r 0 := by
    have := S₂.ode_r 0
    have hc0 : S₂.c 0 = 0 := hc _
    rw [hc0] at this; linarith
  have hw0 : w 0 = β ^ 2 := by simp [w]
  have hdw0 : deriv w 0 = 0 := by simp [hw_deriv 0]
  have hddw0 : deriv (deriv w) 0 = 2 * α ^ 2 := hw2_deriv 0
  rw [hddr0, hw0, hdw0, hddw0] at h2nd
  have hr0 : 0 < r 0 := S₂.pos_r 0
  nlinarith [sq_pos_of_ne_zero hα.ne', sq_pos_of_ne_zero hβ]

/-! ### 6. Exclusion of Case (IV) -/

/-- **Exclusion of Case (IV)**:
$c \not\equiv 0$ and $P = Q = 0$ cannot occur. -/
theorem not_caseIV (S : BiharmonicTauSystem)
    (hc : ∃ τ, S.c τ ≠ 0)
    (ha1 : deriv S.a 0 = 0) (hb1 : deriv S.b 0 = 0)
    (ha0 : S.a 0 = 0) (hb0 : S.b 0 = 0) : False := by
  obtain ⟨τ₀, hc₀⟩ := hc
  have ha_zero : ∀ τ, S.a τ = 0 := fun τ ↦ by rw [S.a_eq_affine τ, ha1, ha0]; ring
  have hb_zero : ∀ τ, S.b τ = 0 := fun τ ↦ by rw [S.b_eq_affine τ, hb1, hb0]; ring
  have hc_cont : Continuous S.c := S.contDiff_c.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hc_cont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hc₀))
  have hdr_zero : ∀ τ ∈ Metric.ball τ₀ δ, deriv S.r τ = 0 := by
    intro τ hτ
    have hcomp := S.comp_eq τ
    rw [ha_zero τ, hb_zero τ] at hcomp
    simp only [zero_mul, zero_add] at hcomp
    exact (mul_eq_zero.mp hcomp).resolve_left (hball hτ)
  have hr_const : ∀ τ ∈ Metric.ball τ₀ δ, S.r τ = S.r τ₀ := by
    intro τ hτ
    have hr1 : Differentiable ℝ S.r := S.contDiff_r.differentiable (by decide)
    exact (convex_ball τ₀ δ).is_const_of_fderivWithin_eq_zero
      (fun u _ ↦ (hr1 u).differentiableWithinAt)
      (fun u hu ↦ by
        rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffOn u hu)]
        · ext
          rw [((hr1 u).hasDerivAt.hasFDerivAt).fderiv]
          simp [hdr_zero u hu]
        · exact hr1 u)
      hτ (Metric.mem_ball_self hδ)
  have hc_ball : ∀ τ ∈ Metric.ball τ₀ δ, S.c τ = -(1 / S.r τ₀) := by
    intro τ hτ
    have hev : deriv S.r =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hτ) hdr_zero
    have hddr : deriv (deriv S.r) τ = 0 := by rw [hev.deriv_eq]; simp
    have hode := S.ode_r τ
    rw [hddr, hr_const τ hτ] at hode
    have hr0 : S.r τ₀ ≠ 0 := S.ne_zero_r τ₀
    have hmul : S.r τ₀ * (1 + S.r τ₀ * S.c τ) = 0 := by linear_combination -hode
    have h1 : 1 + S.r τ₀ * S.c τ = 0 := (mul_eq_zero.mp hmul).resolve_left hr0
    field_simp [hr0]
    linarith
  have hddc0 : deriv (deriv S.c) τ₀ = 0 := by
    have hev : S.c =ᶠ[𝓝 τ₀] fun _ ↦ -(1 / S.r τ₀) :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds τ₀ hδ) hc_ball
    have hev1 : deriv S.c =ᶠ[𝓝 τ₀] fun _ ↦ (0 : ℝ) :=
      hev.deriv.mono fun τ hτ ↦ by simp [hτ]
    rw [hev1.deriv_eq]; simp
  rw [S.ode_c τ₀] at hddc0
  exact hc₀ hddc0

/-! ### 7. Exclusion of Case (V) -/

private lemma caseV_higher_derivs (S : BiharmonicTauSystem) {α : ℝ}
    (ha : ∀ τ, S.a τ = α) (hb : ∀ τ, S.b τ = 0) :
    let r := S.r; let c := S.c
    let r₀ := r 0; let r₁ := deriv r 0; let c₀ := c 0; let c₁ := deriv c 0
    let r₂ := r₀ + c₀ * r₀ ^ 2
    (c₁ * r₁ + c₀ * r₀ + (α ^ 2 + c₀ ^ 2) * r₀ ^ 2 = 0) ∧
    (c₀ * r₁ + c₁ * r₂ + c₁ * r₀ + c₀ * r₁ + 2 * c₀ * c₁ * r₀ ^ 2 +
      2 * (α ^ 2 + c₀ ^ 2) * r₀ * r₁ = 0) ∧
    (4 * c₁ * r₁ + 2 * c₀ * r₂ + 2 * c₀ * r₀ + 3 * (c₁ ^ 2 + c₀ ^ 2) * r₀ ^ 2 +
      10 * c₀ * c₁ * r₀ * r₁ + 2 * (α ^ 2 + c₀ ^ 2) * (r₁ ^ 2 + r₀ * r₂) = 0) := by
  intro r c r₀ r₁ c₀ c₁ r₂
  have hx1 : Differentiable ℝ S.x := S.contDiff_x.differentiable (by decide)
  have hr1 : Differentiable ℝ r := S.contDiff_r.differentiable (by decide)
  have hc1 : Differentiable ℝ c := S.contDiff_c.differentiable (by decide)
  have hx2 : Differentiable ℝ (deriv S.x) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_x).2.2.differentiable (by decide)
  have hr2 : Differentiable ℝ (deriv r) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_r).2.2.differentiable (by decide)
  have hc2 : Differentiable ℝ (deriv c) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S.contDiff_c).2.2.differentiable (by decide)
  let G : ℝ → ℝ := fun τ ↦ deriv c τ * deriv r τ + c τ * r τ + (α ^ 2 + c τ ^ 2) * r τ ^ 2
  have hG_zero : ∀ τ, G τ = 0 := by
    intro τ
    have hcomp : ∀ u, α * deriv S.x u + c u * deriv r u = 0 := fun u ↦ by
      have := S.comp_eq u; rw [ha u, hb u] at this; linarith
    have hd : HasDerivAt (fun u ↦ α * deriv S.x u + c u * deriv r u)
        (α * deriv (deriv S.x) τ + (deriv c τ * deriv r τ + c τ * deriv (deriv r) τ)) τ :=
      ((hx2 τ).hasDerivAt.const_mul α).add ((hc1 τ).hasDerivAt.mul (hr2 τ).hasDerivAt)
    have hconst : (fun u ↦ α * deriv S.x u + c u * deriv r u) = fun _ ↦ (0 : ℝ) := funext hcomp
    have hd0 : HasDerivAt (fun u ↦ α * deriv S.x u + c u * deriv r u) 0 τ := by
      rw [hconst]; exact hasDerivAt_const τ 0
    have heq0 := hd.unique hd0
    rw [S.ode_x τ, ha τ, S.ode_r τ] at heq0
    change α * (r τ ^ 2 * α) + (deriv c τ * deriv r τ + c τ * (r τ + r τ ^ 2 * c τ)) = 0 at heq0
    dsimp [G]; linarith
  have hddr_eq : deriv (deriv r) = fun τ ↦ r τ + c τ * r τ ^ 2 := funext fun τ ↦ by
    rw [S.ode_r τ]; ring
  have hddc_eq : deriv (deriv c) = c := funext S.ode_c
  have hr2_val : deriv (deriv r) 0 = r₂ := by rw [hddr_eq]
  have hG1_fn : deriv G = fun τ ↦
      c τ * deriv r τ + deriv c τ * (r τ + c τ * r τ ^ 2) +
        (deriv c τ * r τ + c τ * deriv r τ) +
        (2 * c τ * deriv c τ * r τ ^ 2 + (α ^ 2 + c τ ^ 2) * (2 * r τ * deriv r τ)) := by
    ext τ
    have hd : HasDerivAt G
        ((deriv (deriv c) τ * deriv r τ + deriv c τ * deriv (deriv r) τ) +
          (deriv c τ * r τ + c τ * deriv r τ) +
          ((0 + 2 * c τ ^ 1 * deriv c τ) * r τ ^ 2 +
            (α ^ 2 + c τ ^ 2) * (2 * r τ ^ 1 * deriv r τ))) τ :=
      (((hc2 τ).hasDerivAt.mul (hr2 τ).hasDerivAt).add
        ((hc1 τ).hasDerivAt.mul (hr1 τ).hasDerivAt)).add
        (((hasDerivAt_const τ (α ^ 2)).add ((hc1 τ).hasDerivAt.pow 2)).mul
          ((hr1 τ).hasDerivAt.pow 2))
    rw [hd.deriv, hddc_eq, hddr_eq]; ring
  have hG0 : G 0 = 0 := hG_zero 0
  have hG1 : deriv G 0 = 0 := by
    have heq : G = fun _ ↦ (0 : ℝ) := funext hG_zero
    rw [heq]; simp
  have hG2 : deriv (deriv G) 0 = 0 := by
    have heq : G = fun _ ↦ (0 : ℝ) := funext hG_zero
    have heq1 : deriv G = fun _ ↦ (0 : ℝ) := by rw [heq]; ext; simp
    rw [heq1]; simp
  have hG2_val : deriv (deriv G) 0 =
      c₁ * r₁ + c₀ * r₂ + c₀ * r₂ + c₁ * (r₁ + (c₁ * r₀ ^ 2 + 2 * c₀ * r₀ * r₁)) +
        (c₀ * r₀ + 2 * c₁ * r₁ + c₀ * r₂) +
        ((2 * c₁ ^ 2 + 2 * c₀ ^ 2) * r₀ ^ 2 + 8 * c₀ * c₁ * r₀ * r₁ +
          2 * (α ^ 2 + c₀ ^ 2) * (r₁ ^ 2 + r₀ * r₂)) := by
    rw [hG1_fn]
    have hd_a : HasDerivAt (fun τ ↦ c τ * deriv r τ) (c₁ * r₁ + c₀ * r₂) 0 := by
      convert (hc1 0).hasDerivAt.mul (hr2 0).hasDerivAt using 1
      rw [hr2_val]
    have hd_b : HasDerivAt (fun τ ↦ deriv c τ * (r τ + c τ * r τ ^ 2))
        (c₀ * r₂ + c₁ * (r₁ + (c₁ * r₀ ^ 2 + 2 * c₀ * r₀ * r₁))) 0 := by
      have hd_inner : HasDerivAt (fun τ ↦ r τ + c τ * r τ ^ 2)
          (r₁ + (c₁ * r₀ ^ 2 + 2 * c₀ * r₀ * r₁)) 0 := by
        convert (hr1 0).hasDerivAt.add ((hc1 0).hasDerivAt.mul ((hr1 0).hasDerivAt.pow 2)) using 1
        dsimp [r₀, r₁, c₀, c₁]; ring
      have hd_c2 : HasDerivAt (deriv c) c₀ 0 := by
        simpa [hddc_eq, c₀] using (hc2 0).hasDerivAt
      convert hd_c2.mul hd_inner using 1
    have hd_c : HasDerivAt (fun τ ↦ deriv c τ * r τ + c τ * deriv r τ)
        (c₀ * r₀ + 2 * c₁ * r₁ + c₀ * r₂) 0 := by
      have h1 : HasDerivAt (fun τ ↦ deriv c τ * r τ) (c₀ * r₀ + c₁ * r₁) 0 := by
        have hd_c2 : HasDerivAt (deriv c) c₀ 0 := by
          simpa [hddc_eq, c₀] using (hc2 0).hasDerivAt
        convert hd_c2.mul (hr1 0).hasDerivAt using 1
      have h2 : HasDerivAt (fun τ ↦ c τ * deriv r τ) (c₁ * r₁ + c₀ * r₂) 0 := by
        convert (hc1 0).hasDerivAt.mul (hr2 0).hasDerivAt using 1
        rw [hr2_val]
      convert h1.add h2 using 1; ring
    have hd_d : HasDerivAt
        (fun τ ↦ 2 * c τ * deriv c τ * r τ ^ 2 + (α ^ 2 + c τ ^ 2) * (2 * r τ * deriv r τ))
        ((2 * c₁ ^ 2 + 2 * c₀ ^ 2) * r₀ ^ 2 + 8 * c₀ * c₁ * r₀ * r₁ +
          2 * (α ^ 2 + c₀ ^ 2) * (r₁ ^ 2 + r₀ * r₂)) 0 := by
      have hd_c2 : HasDerivAt (deriv c) c₀ 0 := by
        simpa [hddc_eq, c₀] using (hc2 0).hasDerivAt
      have hd_p1 : HasDerivAt (fun τ ↦ 2 * c τ * deriv c τ * r τ ^ 2)
          ((2 * c₁ * c₁ + 2 * c₀ * c₀) * r₀ ^ 2 + 2 * c₀ * c₁ * (2 * r₀ * r₁)) 0 := by
        have h12 : HasDerivAt (fun τ ↦ 2 * c τ * deriv c τ) (2 * c₁ * c₁ + 2 * c₀ * c₀) 0 := by
          convert ((hc1 0).hasDerivAt.const_mul 2).mul hd_c2 using 1
        have h3 : HasDerivAt (fun τ ↦ r τ ^ 2) (2 * r₀ * r₁) 0 := by
          convert (hr1 0).hasDerivAt.pow 2 using 1
          dsimp [r₀, r₁]; ring
        convert h12.mul h3 using 1
      have hd_p2 : HasDerivAt (fun τ ↦ (α ^ 2 + c τ ^ 2) * (2 * r τ * deriv r τ))
          ((2 * c₀ * c₁) * (2 * r₀ * r₁) + (α ^ 2 + c₀ ^ 2) * (2 * r₁ * r₁ + 2 * r₀ * r₂)) 0 := by
        have h12 : HasDerivAt (fun τ ↦ α ^ 2 + c τ ^ 2) (2 * c₀ * c₁) 0 := by
          convert (hasDerivAt_const 0 (α ^ 2)).add ((hc1 0).hasDerivAt.pow 2) using 1
          dsimp [c₀, c₁]; ring
        have h3 : HasDerivAt (fun τ ↦ 2 * r τ * deriv r τ) (2 * r₁ * r₁ + 2 * r₀ * r₂) 0 := by
          convert ((hr1 0).hasDerivAt.const_mul 2).mul (hr2 0).hasDerivAt using 1
          rw [hr2_val]
        convert h12.mul h3 using 1
      convert hd_p1.add hd_p2 using 1; ring
    have hsum := ((hd_a.add hd_b).add hd_c |>.add hd_d).deriv
    convert hsum using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [G, r₀, r₁, c₀, c₁] using hG0
  · rw [hG1_fn] at hG1
    dsimp [r₂, r₀, r₁, c₀, c₁]
    linarith
  · rw [hG2_val] at hG2
    linear_combination hG2

private lemma caseV_zero_contra (S₂ : BiharmonicTauSystem) {α : ℝ} (hα : 0 < α)
    (ha₂ : ∀ τ, S₂.a τ = α) (hb₂ : ∀ τ, S₂.b τ = 0)
    (hc₂_zero : S₂.c 0 = 0) (hc₂_deriv_ne : deriv S₂.c 0 ≠ 0) : False := by
  obtain ⟨h0, h1, h2⟩ := caseV_higher_derivs S₂ ha₂ hb₂
  rw [hc₂_zero] at h0 h1 h2
  set r₀ := S₂.r 0; set r₁ := deriv S₂.r 0; set c₁ := deriv S₂.c 0
  have hr₀_pos : 0 < r₀ := S₂.pos_r 0
  have hα_ne : α ≠ 0 := hα.ne'
  have hr₁_eq : r₁ = -(c₁ / α ^ 2) := by
    have hfac : 2 * r₀ * (α ^ 2 * r₁ + c₁) = 0 := by linear_combination h1
    have : α ^ 2 * r₁ + c₁ = 0 := (mul_eq_zero.mp hfac).resolve_left (by linarith)
    field_simp [hα_ne]; linarith
  have hr₀_mul : α ^ 4 * r₀ ^ 2 = c₁ ^ 2 := by
    rw [hr₁_eq] at h0
    field_simp [hα_ne] at h0
    linarith
  rw [hr₁_eq] at h2
  have hc₁_pow4 : 6 * c₁ ^ 4 = 0 := by
    field_simp [hα_ne] at h2
    linear_combination 2 * h2 - 6 * c₁ ^ 2 * hr₀_mul - 4 * α ^ 2 * hr₀_mul
  have hc₁_sq : c₁ ^ 2 = 0 := sq_eq_zero_iff.mp (by linear_combination (1 / 6 : ℝ) * hc₁_pow4)
  exact hc₂_deriv_ne (sq_eq_zero_iff.mp hc₁_sq)

private lemma caseV_exp_contra (S₁ : BiharmonicTauSystem) {α : ℝ} (hα : 0 < α)
    (ha₁_eq : ∀ τ, S₁.a τ = α) (hb₁_eq : ∀ τ, S₁.b τ = 0)
    (hc₀_ne : S₁.c 0 ≠ 0)
    (hc_self : deriv S₁.c 0 = S₁.c 0 ∨ deriv S₁.c 0 = -S₁.c 0) : False := by
  rcases hc_self with hsig | hsig
  · obtain ⟨h0, h1, h2⟩ := caseV_higher_derivs S₁ ha₁_eq hb₁_eq
    rw [hsig] at h0 h1 h2
    set r₀ := S₁.r 0; set r₁ := deriv S₁.r 0; set c₀ := S₁.c 0
    have hr₀_pos : 0 < r₀ := S₁.pos_r 0
    have hA_pos : 0 < α ^ 2 + c₀ ^ 2 := by nlinarith [sq_pos_of_ne_zero hα.ne', sq_nonneg c₀]
    have hB_pos : 0 < c₀ ^ 2 + 4 * α ^ 2 := by nlinarith [sq_pos_of_ne_zero hα.ne', sq_nonneg c₀]
    have hr₀_eq : r₀ = -(c₀ * (c₀ ^ 2 + 4 * α ^ 2)) / (2 * (α ^ 2 + c₀ ^ 2) ^ 2) := by
      have hr₁_sub : 2 * (α ^ 2 + c₀ ^ 2) * r₁ = (2 * α ^ 2 - c₀ ^ 2) * r₀ := by
        have hfac : r₀ * (2 * (α ^ 2 + c₀ ^ 2) * r₁ - (2 * α ^ 2 - c₀ ^ 2) * r₀) = 0 := by
          linear_combination h1 - 2 * h0
        linarith [(mul_eq_zero.mp hfac).resolve_left hr₀_pos.ne']
      have hsub0 : r₀ * (2 * (α ^ 2 + c₀ ^ 2) ^ 2 * r₀ + c₀ * (c₀ ^ 2 + 4 * α ^ 2)) = 0 := by
        linear_combination 2 * (α ^ 2 + c₀ ^ 2) * h0 - c₀ * hr₁_sub
      have hlin : 2 * (α ^ 2 + c₀ ^ 2) ^ 2 * r₀ + c₀ * (c₀ ^ 2 + 4 * α ^ 2) = 0 :=
        (mul_eq_zero.mp hsub0).resolve_left hr₀_pos.ne'
      field_simp [hA_pos.ne']; linarith
    have hr₁_eq : r₁ = c₀ * (c₀ ^ 2 - 2 * α ^ 2) * (c₀ ^ 2 + 4 * α ^ 2) /
        (4 * (α ^ 2 + c₀ ^ 2) ^ 3) := by
      have hr₁_sub : 2 * (α ^ 2 + c₀ ^ 2) * r₁ = (2 * α ^ 2 - c₀ ^ 2) * r₀ := by
        have hfac : r₀ * (2 * (α ^ 2 + c₀ ^ 2) * r₁ - (2 * α ^ 2 - c₀ ^ 2) * r₀) = 0 := by
          linear_combination h1 - 2 * h0
        linarith [(mul_eq_zero.mp hfac).resolve_left hr₀_pos.ne']
      rw [hr₀_eq] at hr₁_sub
      field_simp [hA_pos.ne'] at hr₁_sub ⊢; linarith
    rw [hr₀_eq, hr₁_eq] at h2
    have hpos_num : 0 < c₀ ^ 4 * (c₀ ^ 2 + 4 * α ^ 2) ^ 2 * (c₀ ^ 2 + 16 * α ^ 2) := by
      have hc4 : 0 < c₀ ^ 4 := by
        have : 0 < c₀ ^ 2 := sq_pos_of_ne_zero hc₀_ne
        nlinarith
      have h16 : 0 < c₀ ^ 2 + 16 * α ^ 2 := by
        nlinarith [sq_pos_of_ne_zero hα.ne', sq_nonneg c₀]
      exact mul_pos (mul_pos hc4 (sq_pos_of_ne_zero hB_pos.ne')) h16
    field_simp [hA_pos.ne'] at h2
    ring_nf at h2 hpos_num
    linarith
  · obtain ⟨h0, h1, h2⟩ := caseV_higher_derivs S₁ ha₁_eq hb₁_eq
    rw [hsig] at h0 h1 h2
    set r₀ := S₁.r 0; set r₁ := deriv S₁.r 0; set c₀ := S₁.c 0
    have hr₀_pos : 0 < r₀ := S₁.pos_r 0
    have hA_pos : 0 < α ^ 2 + c₀ ^ 2 := by nlinarith [sq_pos_of_ne_zero hα.ne', sq_nonneg c₀]
    have hB_pos : 0 < c₀ ^ 2 + 4 * α ^ 2 := by nlinarith [sq_pos_of_ne_zero hα.ne', sq_nonneg c₀]
    have hr₀_eq : r₀ = -(c₀ * (c₀ ^ 2 + 4 * α ^ 2)) / (2 * (α ^ 2 + c₀ ^ 2) ^ 2) := by
      have hr₁_sub : 2 * (α ^ 2 + c₀ ^ 2) * r₁ = -(2 * α ^ 2 - c₀ ^ 2) * r₀ := by
        have hfac : r₀ * (2 * (α ^ 2 + c₀ ^ 2) * r₁ + (2 * α ^ 2 - c₀ ^ 2) * r₀) = 0 := by
          linear_combination h1 + 2 * h0
        linarith [(mul_eq_zero.mp hfac).resolve_left hr₀_pos.ne']
      have hsub0 : r₀ * (2 * (α ^ 2 + c₀ ^ 2) ^ 2 * r₀ + c₀ * (c₀ ^ 2 + 4 * α ^ 2)) = 0 := by
        linear_combination 2 * (α ^ 2 + c₀ ^ 2) * h0 + c₀ * hr₁_sub
      have hlin : 2 * (α ^ 2 + c₀ ^ 2) ^ 2 * r₀ + c₀ * (c₀ ^ 2 + 4 * α ^ 2) = 0 :=
        (mul_eq_zero.mp hsub0).resolve_left hr₀_pos.ne'
      field_simp [hA_pos.ne']; linarith
    have hr₁_eq : r₁ = -(c₀ * (c₀ ^ 2 - 2 * α ^ 2) * (c₀ ^ 2 + 4 * α ^ 2)) /
        (4 * (α ^ 2 + c₀ ^ 2) ^ 3) := by
      have hr₁_sub : 2 * (α ^ 2 + c₀ ^ 2) * r₁ = -(2 * α ^ 2 - c₀ ^ 2) * r₀ := by
        have hfac : r₀ * (2 * (α ^ 2 + c₀ ^ 2) * r₁ + (2 * α ^ 2 - c₀ ^ 2) * r₀) = 0 := by
          linear_combination h1 + 2 * h0
        linarith [(mul_eq_zero.mp hfac).resolve_left hr₀_pos.ne']
      rw [hr₀_eq] at hr₁_sub
      field_simp [hA_pos.ne'] at hr₁_sub ⊢; linarith
    rw [hr₀_eq, hr₁_eq] at h2
    have hpos_num : 0 < c₀ ^ 4 * (c₀ ^ 2 + 4 * α ^ 2) ^ 2 * (c₀ ^ 2 + 16 * α ^ 2) := by
      have hc4 : 0 < c₀ ^ 4 := by
        have : 0 < c₀ ^ 2 := sq_pos_of_ne_zero hc₀_ne
        nlinarith
      have h16 : 0 < c₀ ^ 2 + 16 * α ^ 2 := by
        nlinarith [sq_pos_of_ne_zero hα.ne', sq_nonneg c₀]
      exact mul_pos (mul_pos hc4 (sq_pos_of_ne_zero hB_pos.ne')) h16
    field_simp [hA_pos.ne'] at h2
    ring_nf at h2 hpos_num
    linarith

private lemma caseV_crit_contra (S₂ : BiharmonicTauSystem) {α : ℝ} (hα : 0 < α)
    (ha₂ : ∀ τ, S₂.a τ = α) (hb₂ : ∀ τ, S₂.b τ = 0)
    (hc₂_deriv_zero : deriv S₂.c 0 = 0) (hc₂_ne : S₂.c 0 ≠ 0) : False := by
  let r := S₂.r; let c := S₂.c
  let r₀ := r 0; let r₁ := deriv r 0; let c₀ := c 0
  have hr₀_pos : 0 < r₀ := S₂.pos_r 0
  let A := α ^ 2 + c₀ ^ 2
  have hA_pos : 0 < A := by dsimp [A]; nlinarith [sq_pos_of_ne_zero hα.ne', sq_nonneg c₀]
  obtain ⟨h0, _, h2⟩ := caseV_higher_derivs S₂ ha₂ hb₂
  rw [hc₂_deriv_zero] at h0 h2
  have hr₀_mul : A * r₀ = -c₀ := by
    have hfac : r₀ * (A * r₀ + c₀) = 0 := by dsimp [A]; linarith
    have : A * r₀ + c₀ = 0 := (mul_eq_zero.mp hfac).resolve_left hr₀_pos.ne'
    linarith
  have hr1_diff : Differentiable ℝ r := S₂.contDiff_r.differentiable (by decide)
  have hc1_diff : Differentiable ℝ c := S₂.contDiff_c.differentiable (by decide)
  have hr2_diff : Differentiable ℝ (deriv r) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S₂.contDiff_r).2.2.differentiable (by decide)
  have hc2_diff : Differentiable ℝ (deriv c) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp S₂.contDiff_c).2.2.differentiable (by decide)
  have hddr_fn : deriv (deriv r) = fun τ ↦ r τ + c τ * r τ ^ 2 := funext fun τ ↦ by
    rw [S₂.ode_r τ]; ring
  have hddc_fn : deriv (deriv c) = c := funext S₂.ode_c
  let G : ℝ → ℝ := fun τ ↦ deriv c τ * deriv r τ + c τ * r τ + (α ^ 2 + c τ ^ 2) * r τ ^ 2
  have hG_zero : ∀ τ, G τ = 0 := fun τ ↦ by
    have hcomp : ∀ u, α * deriv S₂.x u + c u * deriv r u = 0 := fun u ↦ by
      have := S₂.comp_eq u; rw [ha₂ u, hb₂ u] at this; linarith
    have hx2_diff := ((contDiff_succ_iff_deriv (n := 1)).mp S₂.contDiff_x).2.2.differentiable
      (by decide)
    have hd : HasDerivAt (fun u ↦ α * deriv S₂.x u + c u * deriv r u)
        (α * deriv (deriv S₂.x) τ + (deriv c τ * deriv r τ + c τ * deriv (deriv r) τ)) τ :=
      ((hx2_diff τ).hasDerivAt.const_mul α).add
        ((hc1_diff τ).hasDerivAt.mul (hr2_diff τ).hasDerivAt)
    have hconst : (fun u ↦ α * deriv S₂.x u + c u * deriv r u) = fun _ ↦ (0 : ℝ) :=
      funext hcomp
    have hd0 : HasDerivAt (fun u ↦ α * deriv S₂.x u + c u * deriv r u) 0 τ := by
      rw [hconst]; exact hasDerivAt_const τ 0
    have heq0 := hd.unique hd0
    rw [S₂.ode_x τ, ha₂ τ, S₂.ode_r τ] at heq0
    change α * (r τ ^ 2 * α) + (deriv c τ * deriv r τ + c τ * (r τ + r τ ^ 2 * c τ)) = 0 at heq0
    dsimp [G]; linarith
  let r₂ := r₀ + c₀ * r₀ ^ 2
  let r₃ := r₁ + 2 * c₀ * r₀ * r₁
  let r₄ := r₀ + 4 * c₀ * r₀ ^ 2 + 2 * c₀ ^ 2 * r₀ ^ 3 + 2 * c₀ * r₁ ^ 2
  have hr2_0 : deriv (deriv r) 0 = r₂ := by rw [hddr_fn]
  have hr3_fn : deriv (deriv (deriv r)) = fun τ ↦ deriv r τ + deriv c τ * r τ ^ 2 +
      2 * c τ * r τ * deriv r τ := by
    ext τ
    have hd := (hr1_diff τ).hasDerivAt.add
      ((hc1_diff τ).hasDerivAt.mul ((hr1_diff τ).hasDerivAt.pow 2))
    rw [hddr_fn]
    refine hd.deriv.trans ?_
    simp only [Pi.pow_apply]; ring
  have hr3_0 : deriv (deriv (deriv r)) 0 = r₃ := by
    rw [hr3_fn]; dsimp [r₃, r₀, r₁, c₀]; rw [hc₂_deriv_zero]; ring
  have hr4_fn : deriv (deriv (deriv (deriv r))) = fun τ ↦
      (r τ + c τ * r τ ^ 2) + c τ * r τ ^ 2 + 2 * deriv c τ * r τ * deriv r τ +
      2 * deriv c τ * r τ * deriv r τ + 2 * c τ * deriv r τ ^ 2 +
      2 * c τ * r τ * (r τ + c τ * r τ ^ 2) := by
    ext τ
    have hd1 := (hr2_diff τ).hasDerivAt
    have hd2 := (hc2_diff τ).hasDerivAt.mul ((hr1_diff τ).hasDerivAt.pow 2)
    have hd3 := (((hc1_diff τ).hasDerivAt.const_mul 2).mul (hr1_diff τ).hasDerivAt).mul
      (hr2_diff τ).hasDerivAt
    rw [hr3_fn]
    refine ((hd1.add hd2).add hd3).deriv.trans ?_
    simp only [Pi.mul_apply, Pi.pow_apply, hddc_fn, hddr_fn]; ring
  have hr4_0 : deriv (deriv (deriv (deriv r))) 0 = r₄ := by
    rw [hr4_fn]; dsimp [r₄, r₀, r₁, c₀]; rw [hc₂_deriv_zero]; ring
  have hr3_diff : Differentiable ℝ (deriv (deriv r)) := by
    rw [hddr_fn]; exact hr1_diff.add (hc1_diff.mul (hr1_diff.pow 2))
  have hc3_diff : Differentiable ℝ (deriv (deriv c)) := by rw [hddc_fn]; exact hc1_diff
  have hG3_0 : deriv (deriv (deriv G)) 0 = 0 := by
    have heq : G = fun _ ↦ (0 : ℝ) := funext hG_zero
    have h1' : deriv G = fun _ ↦ (0 : ℝ) := by rw [heq]; ext; simp
    have h2' : deriv (deriv G) = fun _ ↦ (0 : ℝ) := by rw [h1']; ext; simp
    rw [h2']; simp
  have hG4_0 : deriv (deriv (deriv (deriv G))) 0 = 0 := by
    have heq : G = fun _ ↦ (0 : ℝ) := funext hG_zero
    have h1' : deriv G = fun _ ↦ (0 : ℝ) := by rw [heq]; ext; simp
    have h2' : deriv (deriv G) = fun _ ↦ (0 : ℝ) := by rw [h1']; ext; simp
    have h3' : deriv (deriv (deriv G)) = fun _ ↦ (0 : ℝ) := by rw [h2']; ext; simp
    rw [h3']; simp
  let G₁ : ℝ → ℝ := fun τ ↦ c τ * deriv r τ + deriv c τ * (r τ + c τ * r τ ^ 2) +
      (deriv c τ * r τ + c τ * deriv r τ) +
      (2 * c τ * deriv c τ * r τ ^ 2 + (α ^ 2 + c τ ^ 2) * (2 * r τ * deriv r τ))
  have hG_d1 : deriv G = G₁ := by
    ext τ
    have hd : HasDerivAt G
        ((deriv (deriv c) τ * deriv r τ + deriv c τ * deriv (deriv r) τ) +
          (deriv c τ * r τ + c τ * deriv r τ) +
          ((0 + 2 * c τ ^ 1 * deriv c τ) * r τ ^ 2 +
            (α ^ 2 + c τ ^ 2) * (2 * r τ ^ 1 * deriv r τ))) τ :=
      (((hc2_diff τ).hasDerivAt.mul (hr2_diff τ).hasDerivAt).add
        ((hc1_diff τ).hasDerivAt.mul (hr1_diff τ).hasDerivAt)).add
        (((hasDerivAt_const τ (α ^ 2)).add ((hc1_diff τ).hasDerivAt.pow 2)).mul
          ((hr1_diff τ).hasDerivAt.pow 2))
    rw [hd.deriv, hddc_fn, hddr_fn]; dsimp [G₁]; ring
  let G₁' : ℝ → ℝ := fun τ ↦ 2 * c τ * deriv r τ + 2 * deriv c τ * r τ +
      3 * c τ * deriv c τ * r τ ^ 2 + 2 * (α ^ 2 + c τ ^ 2) * r τ * deriv r τ
  have hG₁_eq : G₁ = G₁' := by ext τ; dsimp [G₁, G₁']; ring
  let G₂' : ℝ → ℝ := fun τ ↦
      (2 * deriv c τ * deriv r τ + 2 * c τ * deriv (deriv r) τ) +
      (2 * c τ * r τ + 2 * deriv c τ * deriv r τ) +
      (3 * deriv c τ ^ 2 * r τ ^ 2 + 3 * c τ ^ 2 * r τ ^ 2 +
        6 * c τ * deriv c τ * r τ * deriv r τ) +
      (4 * c τ * deriv c τ * r τ * deriv r τ + 2 * (α ^ 2 + c τ ^ 2) * deriv r τ ^ 2 +
        2 * (α ^ 2 + c τ ^ 2) * r τ * deriv (deriv r) τ)
  have hG_d2 : deriv (deriv G) = G₂' := by
    ext τ
    have hd1 := ((hc1_diff τ).hasDerivAt.const_mul 2).mul (hr2_diff τ).hasDerivAt
    have hd2 := ((hc2_diff τ).hasDerivAt.const_mul 2).mul (hr1_diff τ).hasDerivAt
    have hd3 := (((hc1_diff τ).hasDerivAt.const_mul 3).mul (hc2_diff τ).hasDerivAt).mul
      ((hr1_diff τ).hasDerivAt.pow 2)
    have hd4 := (((hasDerivAt_const τ (α ^ 2)).add
      ((hc1_diff τ).hasDerivAt.pow 2)).const_mul 2 |>.mul
      (hr1_diff τ).hasDerivAt).mul (hr2_diff τ).hasDerivAt
    rw [hG_d1, hG₁_eq]
    refine (((hd1.add hd2).add hd3).add hd4).deriv.trans ?_
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hddc_fn]
    dsimp [G₂']; ring
  let G₂ : ℝ → ℝ := fun τ ↦
      4 * deriv c τ * deriv r τ + 2 * c τ * deriv (deriv r) τ + 2 * c τ * r τ +
      3 * (deriv c τ ^ 2 + c τ ^ 2) * r τ ^ 2 + 10 * c τ * deriv c τ * r τ * deriv r τ +
      2 * (α ^ 2 + c τ ^ 2) * (deriv r τ ^ 2 + r τ * deriv (deriv r) τ)
  have hG₂_eq : G₂' = G₂ := by ext τ; dsimp [G₂', G₂]; ring
  have hr4_diff : Differentiable ℝ (deriv (deriv (deriv r))) := by
    rw [hr3_fn]
    exact (hr2_diff.add (hc2_diff.mul (hr1_diff.pow 2))).add
      (((hc1_diff.const_mul 2).mul hr1_diff).mul hr2_diff)
  let G₃ : ℝ → ℝ := fun τ ↦
      (4 * c τ * deriv r τ + 4 * deriv c τ * deriv (deriv r) τ) +
      (2 * deriv c τ * deriv (deriv r) τ + 2 * c τ * deriv (deriv (deriv r)) τ) +
      (2 * deriv c τ * r τ + 2 * c τ * deriv r τ) +
      (12 * c τ * deriv c τ * r τ ^ 2 + 6 * (deriv c τ ^ 2 + c τ ^ 2) * r τ * deriv r τ) +
      (10 * (deriv c τ ^ 2 + c τ ^ 2) * r τ * deriv r τ +
        10 * c τ * deriv c τ * (deriv r τ ^ 2 + r τ * deriv (deriv r) τ)) +
      (4 * c τ * deriv c τ * (deriv r τ ^ 2 + r τ * deriv (deriv r) τ) +
        2 * (α ^ 2 + c τ ^ 2) *
          (3 * deriv r τ * deriv (deriv r) τ + r τ * deriv (deriv (deriv r)) τ))
  have hG_d3 : deriv (deriv (deriv G)) = G₃ := by
    ext τ
    have hd1 := ((hc2_diff τ).hasDerivAt.const_mul 4).mul (hr2_diff τ).hasDerivAt
    have hd2 := ((hc1_diff τ).hasDerivAt.const_mul 2).mul (hr3_diff τ).hasDerivAt
    have hd3 := ((hc1_diff τ).hasDerivAt.const_mul 2).mul (hr1_diff τ).hasDerivAt
    have hd4 := ((((hc2_diff τ).hasDerivAt.pow 2).add
      ((hc1_diff τ).hasDerivAt.pow 2)).const_mul 3).mul
      ((hr1_diff τ).hasDerivAt.pow 2)
    have hd5 := ((((hc1_diff τ).hasDerivAt.const_mul 10).mul (hc2_diff τ).hasDerivAt).mul
      (hr1_diff τ).hasDerivAt).mul (hr2_diff τ).hasDerivAt
    have hd6 := (((hasDerivAt_const τ (α ^ 2)).add
      ((hc1_diff τ).hasDerivAt.pow 2)).const_mul 2).mul
      (((hr2_diff τ).hasDerivAt.pow 2).add ((hr1_diff τ).hasDerivAt.mul (hr3_diff τ).hasDerivAt))
    rw [hG_d2, hG₂_eq]
    refine (((((hd1.add hd2).add hd3).add hd4).add hd5).add hd6).deriv.trans ?_
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hddc_fn]
    dsimp [G₃]; ring
  have hG₃_at0 : G₃ 0 = 0 := by rw [← hG_d3]; exact hG3_0
  dsimp [G₃] at hG₃_at0
  rw [hc₂_deriv_zero, hr2_0, hr3_0] at hG₃_at0
  change (4 * c₀ * r₁ + 4 * 0 * r₂) + (2 * 0 * r₂ + 2 * c₀ * r₃) +
    (2 * 0 * r₀ + 2 * c₀ * r₁) +
    (12 * c₀ * 0 * r₀ ^ 2 + 6 * (0 ^ 2 + c₀ ^ 2) * r₀ * r₁) +
    (10 * (0 ^ 2 + c₀ ^ 2) * r₀ * r₁ + 10 * c₀ * 0 * (r₁ ^ 2 + r₀ * r₂)) +
    (4 * c₀ * 0 * (r₁ ^ 2 + r₀ * r₂) +
      2 * (α ^ 2 + c₀ ^ 2) * (3 * r₁ * r₂ + r₀ * r₃)) = 0 at hG₃_at0
  have hr₁_zero : r₁ = 0 := by
    have hfac : 10 * c₀ ^ 3 * r₁ = 0 := by
      dsimp [r₃, r₂] at hG₃_at0
      dsimp [A] at hr₀_mul
      linear_combination -(α ^ 2 + c₀ ^ 2) * hG₃_at0 +
        (8 * (α ^ 2 + c₀ ^ 2) * r₁ + 10 * (α ^ 2 + c₀ ^ 2) * c₀ * r₀ * r₁ +
          10 * c₀ ^ 2 * r₁) * hr₀_mul
    have hc3 : 10 * c₀ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hc₂_ne)
    exact (mul_eq_zero.mp hfac).resolve_left hc3
  have hc₀_sq : c₀ ^ 2 = 2 * α ^ 2 := by
    have h2' : 4 * 0 * r₁ + 2 * c₀ * (r₀ + c₀ * r₀ ^ 2) + 2 * c₀ * r₀ +
        3 * (0 ^ 2 + c₀ ^ 2) * r₀ ^ 2 + 10 * c₀ * 0 * r₀ * r₁ +
        2 * (α ^ 2 + c₀ ^ 2) * (r₁ ^ 2 + r₀ * (r₀ + c₀ * r₀ ^ 2)) = 0 := h2
    rw [hr₁_zero] at h2'
    dsimp [A] at hr₀_mul
    have hfac : c₀ ^ 2 * (c₀ ^ 2 - 2 * α ^ 2) = 0 := by
      linear_combination (α ^ 2 + c₀ ^ 2) ^ 2 * h2' +
        (-4 * (α ^ 2 + c₀ ^ 2) * c₀ - 5 * (α ^ 2 + c₀ ^ 2) * c₀ ^ 2 * r₀ -
          2 * (α ^ 2 + c₀ ^ 2) ^ 2 * r₀ + 2 * (α ^ 2 + c₀ ^ 2) * c₀ -
          2 * (α ^ 2 + c₀ ^ 2) ^ 2 * c₀ * r₀ ^ 2 +
          2 * (α ^ 2 + c₀ ^ 2) * c₀ ^ 2 * r₀ + 3 * c₀ ^ 3) * hr₀_mul
    have hc2 : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₂_ne
    have hsub := (mul_eq_zero.mp hfac).resolve_left hc2
    linarith
  let G₃' : ℝ → ℝ := fun τ ↦
      6 * c τ * deriv r τ + 6 * deriv c τ * deriv (deriv r) τ +
      2 * c τ * deriv (deriv (deriv r)) τ + 2 * deriv c τ * r τ +
      12 * c τ * deriv c τ * r τ ^ 2 +
      16 * (deriv c τ ^ 2 + c τ ^ 2) * r τ * deriv r τ +
      14 * c τ * deriv c τ * (deriv r τ ^ 2 + r τ * deriv (deriv r) τ) +
      2 * (α ^ 2 + c τ ^ 2) *
        (3 * deriv r τ * deriv (deriv r) τ + r τ * deriv (deriv (deriv r)) τ)
  have hG₃_eq : G₃ = G₃' := by ext τ; dsimp [G₃, G₃']; ring
  have hG4_val : deriv G₃' 0 =
      6 * (0 * r₁ + c₀ * r₂) + 6 * (c₀ * r₂ + 0 * r₃) +
      2 * (0 * r₃ + c₀ * r₄) + 2 * (c₀ * r₀ + 0 * r₁) +
      12 * ((0 ^ 2 + c₀ ^ 2) * r₀ ^ 2 + c₀ * 0 * (2 * r₀ * r₁)) +
      16 * (4 * c₀ * 0 * (r₀ * r₁) + (0 ^ 2 + c₀ ^ 2) * (r₁ ^ 2 + r₀ * r₂)) +
      14 * ((0 ^ 2 + c₀ ^ 2) * (r₁ ^ 2 + r₀ * r₂) + c₀ * 0 * (3 * r₁ * r₂ + r₀ * r₃)) +
      2 * (α ^ 2 + c₀ ^ 2) * (3 * r₂ ^ 2 + 4 * r₁ * r₃ + r₀ * r₄) := by
    have hd1 := ((hc1_diff 0).hasDerivAt.const_mul 6).mul (hr2_diff 0).hasDerivAt
    have hd2 := ((hc2_diff 0).hasDerivAt.const_mul 6).mul (hr3_diff 0).hasDerivAt
    have hd3 := ((hc1_diff 0).hasDerivAt.const_mul 2).mul (hr4_diff 0).hasDerivAt
    have hd4 := ((hc2_diff 0).hasDerivAt.const_mul 2).mul (hr1_diff 0).hasDerivAt
    have hd5 := (((hc1_diff 0).hasDerivAt.const_mul 12).mul (hc2_diff 0).hasDerivAt).mul
      ((hr1_diff 0).hasDerivAt.pow 2)
    have hd6 := (((((hc2_diff 0).hasDerivAt.pow 2).add
      ((hc1_diff 0).hasDerivAt.pow 2)).const_mul 16).mul
      (hr1_diff 0).hasDerivAt).mul (hr2_diff 0).hasDerivAt
    have hd7 := (((hc1_diff 0).hasDerivAt.const_mul 14).mul (hc2_diff 0).hasDerivAt).mul
      (((hr2_diff 0).hasDerivAt.pow 2).add ((hr1_diff 0).hasDerivAt.mul (hr3_diff 0).hasDerivAt))
    have hd8 := (((hasDerivAt_const 0 (α ^ 2)).add
      ((hc1_diff 0).hasDerivAt.pow 2)).const_mul 2).mul
      ((((hr2_diff 0).hasDerivAt.const_mul 3).mul (hr3_diff 0).hasDerivAt).add
        ((hr1_diff 0).hasDerivAt.mul (hr4_diff 0).hasDerivAt))
    have hsum := (((((((hd1.add hd2).add hd3).add hd4).add hd5).add hd6).add hd7).add hd8).deriv
    refine hsum.trans ?_
    have hc1_0 : deriv c 0 = 0 := hc₂_deriv_zero
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hddc_fn, hc1_0, hr2_0, hr3_0, hr4_0]
    dsimp [r₀, r₁, c₀]; ring
  have hG4_zero' : deriv G₃' 0 = 0 := by rw [← hG₃_eq, ← hG_d3]; exact hG4_0
  rw [hG4_val, hr₁_zero] at hG4_zero'
  dsimp [r₄, r₃, r₂] at hG4_zero'
  have hA_3 : A = 3 * α ^ 2 := by dsimp [A]; linarith
  have hr₀_3 : 3 * α ^ 2 * r₀ = -c₀ := by rwa [hA_3] at hr₀_mul
  have hα_ne : α ≠ 0 := hα.ne'
  have hr0_eq : r₀ = -c₀ / (3 * α ^ 2) := by
    field_simp [hα_ne]; linarith
  rw [hr0_eq] at hG4_zero'
  field_simp [hα_ne] at hG4_zero'
  have hc4 : c₀ ^ 4 = 4 * α ^ 4 := by linear_combination (c₀ ^ 2 + 2 * α ^ 2) * hc₀_sq
  have hc6 : c₀ ^ 6 = 8 * α ^ 6 := by linear_combination c₀ ^ 2 * hc4 + 4 * α ^ 4 * hc₀_sq
  have hc8 : c₀ ^ 8 = 16 * α ^ 8 := by linear_combination c₀ ^ 2 * hc6 + 8 * α ^ 6 * hc₀_sq
  ring_nf at hG4_zero'
  rw [hc8, hc6, hc4, hc₀_sq] at hG4_zero'
  ring_nf at hG4_zero'
  have hα8 : α ^ 8 ≠ 0 := pow_ne_zero 8 hα_ne
  exact hα8 (by linarith)

/-- **Exclusion of Case (V)**:
$c \not\equiv 0$ and $q \equiv \mathrm{const} \ne 0$ cannot occur. -/
theorem not_caseV (S : BiharmonicTauSystem)
    (hc : ∃ τ, S.c τ ≠ 0)
    (ha1 : deriv S.a 0 = 0) (hb1 : deriv S.b 0 = 0)
    (hne : S.a 0 ≠ 0 ∨ S.b 0 ≠ 0) : False := by
  obtain ⟨θ, hα_pos, hq2_zero⟩ := exists_angle_unit (S.a 0) (S.b 0) hne
  let S₁ := S.rotate (-θ)
  have ha₁_eq : ∀ τ, S₁.a τ = Real.cos θ * S.a 0 + Real.sin θ * S.b 0 := by
    intro τ
    simp only [S₁, BiharmonicTauSystem.rotate_a, Real.cos_neg, Real.sin_neg,
      neg_mul, sub_neg_eq_add]
    rw [S.a_eq_affine τ, S.b_eq_affine τ, ha1, hb1]; ring
  have hb₁_eq : ∀ τ, S₁.b τ = 0 := by
    intro τ
    simp only [S₁, BiharmonicTauSystem.rotate_b, Real.cos_neg, Real.sin_neg]
    rw [S.a_eq_affine τ, S.b_eq_affine τ, ha1, hb1]
    linear_combination hq2_zero
  set α := Real.cos θ * S.a 0 + Real.sin θ * S.b 0
  have hα : 0 < α := hα_pos
  have ha₁_α : ∀ τ, S₁.a τ = α := ha₁_eq
  let Cpos := (S₁.c 0 + deriv S₁.c 0) / 2
  let Cneg := (S₁.c 0 - deriv S₁.c 0) / 2
  have hc_ne : ∃ τ, S₁.c τ ≠ 0 := hc
  have hC_ne : Cpos ≠ 0 ∨ Cneg ≠ 0 := by
    by_contra h; push Not at h
    obtain ⟨τ₀, hτ₀⟩ := hc_ne
    have := S₁.c_eq_exp τ₀
    change S₁.c τ₀ = Cpos * Real.exp τ₀ + Cneg * Real.exp (-τ₀) at this
    rw [h.1, h.2] at this; simp only [zero_mul, zero_add] at this; exact hτ₀ this
  rcases lt_trichotomy (Cpos * Cneg) 0 with hprod_neg | hprod_zero | hprod_pos
  · have hratio_pos : 0 < -(Cneg / Cpos) := by
      have hCpos_ne : Cpos ≠ 0 := fun h ↦ by
        rw [h, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
      have hdiv_neg : Cneg / Cpos < 0 := (div_neg_iff).mpr (by
        by_cases hp : 0 < Cpos
        · exact Or.inr ⟨by nlinarith [hprod_neg], hp⟩
        · push Not at hp
          have hn : Cpos < 0 := lt_of_le_of_ne hp hCpos_ne
          exact Or.inl ⟨by nlinarith [hprod_neg], hn⟩)
      linarith
    let tauStar := (1 / 2 : ℝ) * Real.log (-(Cneg / Cpos))
    let S₂ := S₁.shift tauStar
    have ha₂ : ∀ τ, S₂.a τ = α := fun τ ↦ ha₁_α (τ + tauStar)
    have hb₂ : ∀ τ, S₂.b τ = 0 := fun τ ↦ hb₁_eq (τ + tauStar)
    have hc₂_zero : S₂.c 0 = 0 := by
      change S₁.c (0 + tauStar) = 0
      rw [zero_add, S₁.c_eq_exp tauStar]
      change Cpos * Real.exp tauStar + Cneg * Real.exp (-tauStar) = 0
      have hexp2 : Real.exp tauStar ^ 2 = -(Cneg / Cpos) := by
        rw [← Real.exp_nat_mul]
        have : (2 : ℕ) * tauStar = Real.log (-(Cneg / Cpos)) := by dsimp [tauStar]; ring
        rw [this, Real.exp_log hratio_pos]
      have hexp_pos : Real.exp tauStar ≠ 0 := Real.exp_ne_zero _
      have hexp_neg : Real.exp (-tauStar) = (Real.exp tauStar)⁻¹ := Real.exp_neg tauStar
      have hCpos_ne : Cpos ≠ 0 := fun h ↦ by
        rw [h, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
      rw [hexp_neg]
      field_simp [hexp_pos, hCpos_ne] at hexp2 ⊢
      linarith
    have hc₂_deriv_ne : deriv S₂.c 0 ≠ 0 := by
      intro hd0
      obtain ⟨τ₀, hτ₀⟩ := hc_ne
      have h1 := S₂.c_eq_exp (τ₀ - tauStar)
      rw [hc₂_zero, hd0] at h1
      simp only [zero_sub, neg_zero, zero_div, zero_mul, add_zero] at h1
      have heq : S₂.c (τ₀ - tauStar) = S₁.c τ₀ := by
        change S₁.c ((τ₀ - tauStar) + tauStar) = S₁.c τ₀; ring_nf
      rw [heq] at h1
      exact hτ₀ h1
    exact caseV_zero_contra S₂ hα ha₂ hb₂ hc₂_zero hc₂_deriv_ne
  · have hc_self : deriv S₁.c 0 = S₁.c 0 ∨ deriv S₁.c 0 = -S₁.c 0 := by
      rcases mul_eq_zero.mp hprod_zero with h1 | h2
      · dsimp [Cpos] at h1; right; linarith
      · dsimp [Cneg] at h2; left; linarith
    have hc₀_ne : S₁.c 0 ≠ 0 := by
      intro h0
      have hd0 : deriv S₁.c 0 = 0 := by rcases hc_self with h | h <;> linarith
      obtain ⟨τ₀, hτ₀⟩ := hc_ne
      have h1 := S₁.c_eq_exp τ₀
      rw [h0, hd0] at h1
      simp only [zero_sub, neg_zero, zero_div, zero_mul, add_zero] at h1
      exact hτ₀ h1
    exact caseV_exp_contra S₁ hα ha₁_α hb₁_eq hc₀_ne hc_self
  · have hratio_pos : 0 < Cneg / Cpos := by
      by_cases hp : 0 < Cpos
      · exact div_pos (by nlinarith [hprod_pos]) hp
      · push Not at hp
        have hCpos_ne : Cpos ≠ 0 := fun h ↦ by
          rw [h, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
        have hn : Cpos < 0 := lt_of_le_of_ne hp hCpos_ne
        exact div_pos_of_neg_of_neg (by nlinarith [hprod_pos]) hn
    let tauStar := (1 / 2 : ℝ) * Real.log (Cneg / Cpos)
    let S₂ := S₁.shift tauStar
    have ha₂ : ∀ τ, S₂.a τ = α := fun τ ↦ ha₁_α (τ + tauStar)
    have hb₂ : ∀ τ, S₂.b τ = 0 := fun τ ↦ hb₁_eq (τ + tauStar)
    have hc₂_deriv_zero : deriv S₂.c 0 = 0 := by
      have heq_c : S₂.c = fun τ ↦
          Cpos * Real.exp (τ + tauStar) + Cneg * Real.exp (-(τ + tauStar)) :=
        funext fun τ ↦ S₁.c_eq_exp (τ + tauStar)
      have hd : HasDerivAt S₂.c
          (Cpos * (Real.exp (0 + tauStar) * 1) +
            Cneg * (Real.exp (-(0 + tauStar)) * (-1))) 0 := by
        rw [heq_c]
        exact (((Real.hasDerivAt_exp (0 + tauStar)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).add_const tauStar)).const_mul Cpos).add
          (((Real.hasDerivAt_exp (-(0 + tauStar))).comp (0 : ℝ)
            (((hasDerivAt_id (0 : ℝ)).add_const tauStar).neg)).const_mul Cneg)
      rw [hd.deriv]
      have hexp2 : Real.exp tauStar ^ 2 = Cneg / Cpos := by
        rw [← Real.exp_nat_mul]
        have : (2 : ℕ) * tauStar = Real.log (Cneg / Cpos) := by dsimp [tauStar]; ring
        rw [this, Real.exp_log hratio_pos]
      have hexp_pos : Real.exp tauStar ≠ 0 := Real.exp_ne_zero _
      have hCpos_ne : Cpos ≠ 0 := fun h ↦ by
        rw [h, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
      simp only [zero_add, mul_one, mul_neg, Real.exp_neg]
      field_simp [hexp_pos, hCpos_ne] at hexp2 ⊢
      linarith
    have hc₂_ne : S₂.c 0 ≠ 0 := by
      intro h0
      obtain ⟨τ₀, hτ₀⟩ := hc_ne
      have h1 := S₂.c_eq_exp (τ₀ - tauStar)
      rw [h0, hc₂_deriv_zero] at h1
      simp only [zero_add, sub_zero, zero_div, zero_mul] at h1
      have heq : S₂.c (τ₀ - tauStar) = S₁.c τ₀ := by
        change S₁.c ((τ₀ - tauStar) + tauStar) = S₁.c τ₀; ring_nf
      rw [heq] at h1
      exact hτ₀ h1
    exact caseV_crit_contra S₂ hα ha₂ hb₂ hc₂_deriv_zero hc₂_ne

end Papers.arxiv_2605_09587
