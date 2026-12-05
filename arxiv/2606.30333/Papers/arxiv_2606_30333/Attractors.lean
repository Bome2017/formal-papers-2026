module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debraj Banerjee, Santanu Mahapatra, Kunal N. Chaudhury,
"Local-Minima-Preserving Continuous Relaxation of Ising Problems",
arXiv:2606.30333 (v1), https://arxiv.org/abs/2606.30333.
Original paper copyright (c) 2026 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2606_30333.HypercubeOpt
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Physics-Inspired Attractor Families and Admissibility Characterizations

Definitions and analytical characterizations of the three scalar attractor families studied in the
paper (in `namespace Papers.arxiv_2606_30333`):

1. Quadratic attractor `Papers.arxiv_2606_30333.quadAttractor` (`f_{θ₁}(x) = -θ x^2`);
2. Even-power polynomial attractor `Papers.arxiv_2606_30333.polyAttractor` and its quartic case
   `Papers.arxiv_2606_30333.quarticAttractor` (`f_{θ₂}(x) = (β / 4) x^4 - (α / 2) x^2`);
3. Mean-field annealing attractor `Papers.arxiv_2606_30333.mfaAttractor`
   (`f_{θ₃}(x) = (1 / β) ∫_0^x artanh(t / λ) dt - (α / 2) x^2`).

Proves exact admissibility conditions for `quadAttractor` (`0 < θ < γ / 2`) and
`quarticAttractor` (`3 * β * r ^ 2 ≤ α < β * r ^ 2 + γ`), the failure of interior concavity and
boundary differentiability at `r` for `mfaAttractor`, and the Appendix E parameter-interval
nonemptiness / sharpness facts.

## Main declarations

- `Papers.arxiv_2606_30333.quadAttractor`, `Papers.arxiv_2606_30333.deriv_quadAttractor`,
  `Papers.arxiv_2606_30333.secondDeriv_quadAttractor`,
  `Papers.arxiv_2606_30333.isAdmissibleAttractor_quadAttractor_iff`.
- `Papers.arxiv_2606_30333.polyAttractor`, `Papers.arxiv_2606_30333.quarticAttractor`,
  `Papers.arxiv_2606_30333.deriv_quarticAttractor`,
  `Papers.arxiv_2606_30333.secondDeriv_quarticAttractor`,
  `Papers.arxiv_2606_30333.quarticAttractor_concavity_iff`,
  `Papers.arxiv_2606_30333.quarticAttractor_boundary_iff`,
  `Papers.arxiv_2606_30333.quarticAttractor_robustness_iff`,
  `Papers.arxiv_2606_30333.isAdmissibleAttractor_quarticAttractor_iff`,
  `Papers.arxiv_2606_30333.isAdmissibleAttractor_quarticAttractor_of_strict`.
- `Papers.arxiv_2606_30333.mfaAttractor`, `Papers.arxiv_2606_30333.mfaAttractor_even`,
  `Papers.arxiv_2606_30333.hasDerivAt_mfaAttractor`,
  `Papers.arxiv_2606_30333.deriv_mfaAttractor`,
  `Papers.arxiv_2606_30333.hasDerivAt_deriv_mfaAttractor`,
  `Papers.arxiv_2606_30333.exists_secondDeriv_pos_mfaAttractor`,
  `Papers.arxiv_2606_30333.not_hasDerivAt_mfaAttractor_radius`,
  `Papers.arxiv_2606_30333.tendsto_deriv_mfaAttractor_nhdsLT`.
- `Papers.arxiv_2606_30333.adaptiveInterval_nonempty_of_lt_sqrt`,
  `Papers.arxiv_2606_30333.adaptiveInterval_eq_empty_at_sqrt`.

## Source correspondence

- `\label{eq:attractor_f_ex_1}`–`\label{eq:attractor_f_ex_3}`,
  `\label{eq:attractor_mfa}` (`quadAttractor`, `polyAttractor`, `quarticAttractor`, `mfaAttractor`).
- `\label{rem:S_hat_in_corner}`,
  `\label{eq:poly_attractor_conditions}`.
- Section E: `adaptiveInterval_nonempty_of_lt_sqrt`,
  `adaptiveInterval_eq_empty_at_sqrt`.

## Formalization Notes

- `\label{rem:S_hat_in_corner}` states `α > 3 β λ^2` as an "if and only if" condition for
  interior concavity (`|x| < λ`), whereas the sharp condition on the open interval `|x| < λ` is
  `3 * β * r ^ 2 ≤ α` (`quarticAttractor_concavity_iff`).
- `\label{rem:S_star_subset_S_hat}` states that boundary attraction for `f_{θ₃}` holds when
  `α β λ > tanh⁻¹(1)`, whereas `Real.tanh y ≠ 1` for all `y : ℝ`, `mfaAttractor` is not
  differentiable at `r`, and its derivative diverges to `+∞` as `x → r⁻`
  (`not_hasDerivAt_mfaAttractor_radius`, `tendsto_deriv_mfaAttractor_nhdsLT`).
- `\label{rem:S_hat_equals_S_star}` writes `0 < α < γ` for `f_{θ₁}(x) = -θ x^2`; the exact
  condition in terms of `θ` is `0 < θ ∧ θ < γ / 2` (`isAdmissibleAttractor_quadAttractor_iff`).
- `\label{sec:appendix_param_tuning}` writes `λ = √(γ / (2 β))` together with
  `α ∈ (3 β λ^2, β λ^2 + γ)`, at which point the open interval is empty
  (`adaptiveInterval_eq_empty_at_sqrt`); strict inequality `0 < λ < √(γ / (2 β))` is needed
  (`adaptiveInterval_nonempty_of_lt_sqrt`).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2606_30333

/-! ### Quadratic attractor `f_{θ₁}` -/

section QuadraticAttractor

/-- Quadratic attractor `f_{θ₁}(x) = -θ * x ^ 2`. -/
def quadAttractor (θ x : ℝ) : ℝ := -θ * x ^ 2

/-- Definitional formula for `quadAttractor`. -/
theorem quadAttractor_def (θ x : ℝ) : quadAttractor θ x = -θ * x ^ 2 := rfl

@[simp, grind =]
theorem quadAttractor_apply (θ x : ℝ) : quadAttractor θ x = -θ * x ^ 2 := rfl

/-- `quadAttractor θ` is even. -/
theorem quadAttractor_even (θ x : ℝ) : quadAttractor θ (-x) = quadAttractor θ x := by
  simp

/-- `quadAttractor θ` is differentiable everywhere. -/
theorem differentiable_quadAttractor (θ : ℝ) : Differentiable ℝ (quadAttractor θ) := by
  intro x
  exact (((differentiableAt_id).pow 2).const_mul (-θ))

/-- First derivative of `quadAttractor θ`. -/
@[simp]
theorem deriv_quadAttractor (θ x : ℝ) : deriv (quadAttractor θ) x = -2 * θ * x := by
  have hfn : quadAttractor θ = fun y : ℝ ↦ -θ * y ^ 2 := funext (quadAttractor_apply θ)
  have hp := (hasDerivAt_pow 2 x).const_mul (-θ)
  have h : HasDerivAt (quadAttractor θ) (-2 * θ * x) x := by
    rw [hfn]
    convert hp using 1
    ring
  exact h.deriv

/-- `deriv (quadAttractor θ)` is differentiable everywhere. -/
theorem differentiable_deriv_quadAttractor (θ : ℝ) :
    Differentiable ℝ (deriv (quadAttractor θ)) := by
  rw [show deriv (quadAttractor θ) = fun x ↦ -2 * θ * x from funext (deriv_quadAttractor θ)]
  intro x
  exact (differentiableAt_id.const_mul (-2 * θ))

/-- Second derivative of `quadAttractor θ`. -/
@[simp]
theorem secondDeriv_quadAttractor (θ x : ℝ) :
    deriv (deriv (quadAttractor θ)) x = -2 * θ := by
  rw [show deriv (quadAttractor θ) = fun y ↦ -2 * θ * y from funext (deriv_quadAttractor θ)]
  have h : HasDerivAt (fun y : ℝ ↦ -2 * θ * y) (-2 * θ) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * θ)
  exact h.deriv

/-- Exact admissibility characterization for `quadAttractor θ`: `0 < θ ∧ θ < γ / 2`. -/
theorem isAdmissibleAttractor_quadAttractor_iff {θ r γ : ℝ} (hr : 0 < r) :
    IsAdmissibleAttractor r γ (quadAttractor θ) ↔ 0 < θ ∧ θ < γ / 2 := by
  rw [isAdmissibleAttractor_iff]
  constructor
  · rintro ⟨_, _, _, _, h3, h4⟩
    rw [deriv_quadAttractor] at h3 h4
    have hθ : 0 < θ := by nlinarith
    have hθγ : θ < γ / 2 := by nlinarith
    exact ⟨hθ, hθγ⟩
  · rintro ⟨hθ, hθγ⟩
    refine ⟨differentiable_quadAttractor θ, differentiable_deriv_quadAttractor θ,
      quadAttractor_even θ, fun x _ ↦ ?_, ?_, ?_⟩
    · rw [secondDeriv_quadAttractor]; linarith
    · rw [deriv_quadAttractor]; nlinarith
    · rw [deriv_quadAttractor]; nlinarith

end QuadraticAttractor

/-! ### Even-power polynomial and quartic attractors `f_{θ₂}` -/

section PolynomialAttractor

/-- General polynomial attractor `f_{θ₂}(x) = (β / (2k + 2)) x^{2k+2} - (α / (2k)) x^{2k}`. -/
noncomputable def polyAttractor (α β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (β / (2 * k + 2)) * x ^ (2 * k + 2) - (α / (2 * k)) * x ^ (2 * k)

/-- Definitional formula for `polyAttractor`. -/
theorem polyAttractor_def (α β : ℝ) (k : ℕ) (x : ℝ) :
    polyAttractor α β k x =
      (β / (2 * k + 2)) * x ^ (2 * k + 2) - (α / (2 * k)) * x ^ (2 * k) := rfl

/-- `polyAttractor α β k` is always even. -/
theorem polyAttractor_even (α β : ℝ) (k : ℕ) (x : ℝ) :
    polyAttractor α β k (-x) = polyAttractor α β k x := by
  rw [polyAttractor_def, polyAttractor_def]
  have hp1 : (-x) ^ (2 * k + 2) = x ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, neg_sq, ← pow_mul]
  have hp2 : (-x) ^ (2 * k) = x ^ (2 * k) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hp1, hp2]

/-- Quartic attractor (`k = 1`): `f(x) = (β / 4) x^4 - (α / 2) x^2`. -/
noncomputable def quarticAttractor (α β x : ℝ) : ℝ :=
  polyAttractor α β 1 x

/-- Definitional formula for `quarticAttractor`. -/
theorem quarticAttractor_def (α β x : ℝ) :
    quarticAttractor α β x = (β / 4) * x ^ 4 - (α / 2) * x ^ 2 := by
  rw [quarticAttractor, polyAttractor_def]
  norm_num

@[simp, grind =]
theorem quarticAttractor_apply (α β x : ℝ) :
    quarticAttractor α β x = (β / 4) * x ^ 4 - (α / 2) * x ^ 2 :=
  quarticAttractor_def α β x

/-- `quarticAttractor α β` is even. -/
theorem quarticAttractor_even (α β x : ℝ) :
    quarticAttractor α β (-x) = quarticAttractor α β x :=
  polyAttractor_even α β 1 x

/-- `quarticAttractor α β` is differentiable everywhere. -/
theorem differentiable_quarticAttractor (α β : ℝ) : Differentiable ℝ (quarticAttractor α β) := by
  intro x
  rw [show quarticAttractor α β = fun y ↦ (β / 4) * y ^ 4 - (α / 2) * y ^ 2 from
    funext (quarticAttractor_apply α β)]
  exact (((differentiableAt_id).pow 4).const_mul (β / 4)).sub
    (((differentiableAt_id).pow 2).const_mul (α / 2))

/-- First derivative of `quarticAttractor α β`: `β x^3 - α x`. -/
@[simp]
theorem deriv_quarticAttractor (α β x : ℝ) :
    deriv (quarticAttractor α β) x = β * x ^ 3 - α * x := by
  have hfn : quarticAttractor α β = fun y : ℝ ↦ (β / 4) * y ^ 4 - (α / 2) * y ^ 2 :=
    funext (quarticAttractor_apply α β)
  have h : HasDerivAt (quarticAttractor α β) (β * x ^ 3 - α * x) x := by
    have h1 := (hasDerivAt_pow 4 x).const_mul (β / 4)
    have h2 := (hasDerivAt_pow 2 x).const_mul (α / 2)
    rw [hfn]
    convert h1.sub h2 using 1
    ring
  exact h.deriv

/-- `deriv (quarticAttractor α β)` is differentiable everywhere. -/
theorem differentiable_deriv_quarticAttractor (α β : ℝ) :
    Differentiable ℝ (deriv (quarticAttractor α β)) := by
  rw [show deriv (quarticAttractor α β) = fun x ↦ β * x ^ 3 - α * x from
    funext (deriv_quarticAttractor α β)]
  intro x
  exact (((differentiableAt_id).pow 3).const_mul β).sub (differentiableAt_id.const_mul α)

/-- Second derivative of `quarticAttractor α β`: `3 β x^2 - α`. -/
@[simp]
theorem secondDeriv_quarticAttractor (α β x : ℝ) :
    deriv (deriv (quarticAttractor α β)) x = 3 * β * x ^ 2 - α := by
  rw [show deriv (quarticAttractor α β) = fun y ↦ β * y ^ 3 - α * y from
    funext (deriv_quarticAttractor α β)]
  have h : HasDerivAt (fun y : ℝ ↦ β * y ^ 3 - α * y) (3 * β * x ^ 2 - α) x := by
    have h1 := (hasDerivAt_pow 3 x).const_mul β
    have h2 := (hasDerivAt_id x).const_mul α
    convert h1.sub h2 using 1
    · ext y; simp
    · ring
  exact h.deriv

/-- **Sharp open-interval concavity characterization for `quarticAttractor`**: for `0 < β` and
`0 < r`, `f''(x) < 0` on `|x| < r` iff `3 * β * r ^ 2 ≤ α` (non-strict at `3 * β * r ^ 2`). -/
theorem quarticAttractor_concavity_iff {α β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    (∀ x, |x| < r → deriv (deriv (quarticAttractor α β)) x < 0) ↔ 3 * β * r ^ 2 ≤ α := by
  simp only [secondDeriv_quarticAttractor]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hpos : 0 < 3 * β * r ^ 2 - α := sub_pos.mpr hlt
    have hcont : ContinuousAt (fun x : ℝ ↦ 3 * β * x ^ 2 - α) r := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (3 * β * r ^ 2 - α) hpos
    let x : ℝ := r - min (δ / 2) (r / 2)
    have hxmin : 0 < min (δ / 2) (r / 2) := lt_min (half_pos hδ) (half_pos hr)
    have hx_abs : |x| < r := by
      rw [abs_lt]
      constructor
      · have : min (δ / 2) (r / 2) ≤ r / 2 := min_le_right _ _
        linarith
      · dsimp [x]; linarith
    have hx_dist : dist x r < δ := by
      rw [Real.dist_eq, abs_of_neg (by dsimp [x]; linarith)]
      have : min (δ / 2) (r / 2) ≤ δ / 2 := min_le_left _ _
      dsimp [x]
      linarith
    have hdiff := hball hx_dist
    rw [Real.dist_eq, abs_lt] at hdiff
    have hx_neg := h x hx_abs
    linarith [hdiff.1]
  · intro hle x hx
    have hx2 : x ^ 2 < r ^ 2 := by
      rw [← sq_abs x]
      exact pow_lt_pow_left₀ hx (abs_nonneg x) two_ne_zero
    nlinarith

/-- Boundary attraction characterization for `quarticAttractor` (`0 < r`). -/
theorem quarticAttractor_boundary_iff {α β r : ℝ} (hr : 0 < r) :
    deriv (quarticAttractor α β) r < 0 ↔ β * r ^ 2 < α := by
  rw [deriv_quarticAttractor]
  have heq : β * r ^ 3 - α * r = r * (β * r ^ 2 - α) := by ring
  rw [heq]
  constructor
  · intro h
    have : β * r ^ 2 - α < 0 := by nlinarith
    linarith
  · intro h
    nlinarith

/-- Robustness characterization for `quarticAttractor` (`0 < r`). -/
theorem quarticAttractor_robustness_iff {α β r γ : ℝ} (hr : 0 < r) :
    0 < deriv (quarticAttractor α β) r + r * γ ↔ α < β * r ^ 2 + γ := by
  rw [deriv_quarticAttractor]
  have heq : β * r ^ 3 - α * r + r * γ = r * (β * r ^ 2 + γ - α) := by ring
  rw [heq]
  constructor
  · intro h
    have : 0 < β * r ^ 2 + γ - α := by nlinarith
    linarith
  · intro h
    nlinarith

/-- **Exact admissibility characterization for `quarticAttractor`** when `0 < β` and `0 < r`:
`3 * β * r ^ 2 ≤ α ∧ α < β * r ^ 2 + γ`. -/
theorem isAdmissibleAttractor_quarticAttractor_iff {α β r γ : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    IsAdmissibleAttractor r γ (quarticAttractor α β) ↔ 3 * β * r ^ 2 ≤ α ∧ α < β * r ^ 2 + γ := by
  rw [isAdmissibleAttractor_iff]
  constructor
  · rintro ⟨_, _, _, h2, _, h4⟩
    exact ⟨(quarticAttractor_concavity_iff hβ hr).mp h2,
      (quarticAttractor_robustness_iff hr).mp h4⟩
  · rintro ⟨hlo, hhi⟩
    have hbr2 : 0 < β * r ^ 2 := mul_pos hβ (sq_pos_of_pos hr)
    have hbound : β * r ^ 2 < α := by linarith
    refine ⟨differentiable_quarticAttractor α β, differentiable_deriv_quarticAttractor α β,
      quarticAttractor_even α β, (quarticAttractor_concavity_iff hβ hr).mpr hlo,
      (quarticAttractor_boundary_iff hr).mpr hbound,
      (quarticAttractor_robustness_iff hr).mpr hhi⟩

/-- Sufficient strict parameter condition `3 * β * r ^ 2 < α < β * r ^ 2 + γ` for
`quarticAttractor` admissibility. -/
theorem isAdmissibleAttractor_quarticAttractor_of_strict {α β r γ : ℝ} (hβ : 0 < β)
    (hr : 0 < r) (hlo : 3 * β * r ^ 2 < α) (hhi : α < β * r ^ 2 + γ) :
    IsAdmissibleAttractor r γ (quarticAttractor α β) :=
  (isAdmissibleAttractor_quarticAttractor_iff hβ hr).mpr ⟨hlo.le, hhi⟩

end PolynomialAttractor

/-! ### Mean-field annealing attractor `f_{θ₃}` -/

section MeanFieldAttractor

/-- Mean-field annealing attractor `(1 / β) * ∫_0^x artanh(t / r) dt - (α / 2) * x^2`. -/
noncomputable def mfaAttractor (α β r x : ℝ) : ℝ :=
  (1 / β) * (∫ t in (0 : ℝ)..x, Real.artanh (t / r)) - (α / 2) * x ^ 2

/-- Definitional formula for `mfaAttractor`. -/
theorem mfaAttractor_def (α β r x : ℝ) :
    mfaAttractor α β r x =
      (1 / β) * (∫ t in (0 : ℝ)..x, Real.artanh (t / r)) - (α / 2) * x ^ 2 := rfl

private lemma continuousOn_artanh_div {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun t : ℝ ↦ Real.artanh (t / r)) (Ioo (-r) r) := by
  refine Real.continuousOn_artanh.comp (continuous_id.div_const r).continuousOn ?_
  intro t ht
  exact ⟨(lt_div_iff₀ hr).mpr (by linarith [ht.1]), (div_lt_iff₀ hr).mpr (by linarith [ht.2])⟩

private lemma intervalIntegrable_artanh_div {r : ℝ} (hr : 0 < r) (a b : ℝ)
    (ha : a ∈ Icc (-r) r) (hb : b ∈ Icc (-r) r) :
    IntervalIntegrable (fun t : ℝ ↦ Real.artanh (t / r)) volume a b := by
  have hint_log : IntervalIntegrable
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log (1 + t / r) - Real.log (1 - t / r))) volume a b := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.log (1 + t / r)) volume a b := by
      have hshift : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 + u)) volume (a / r) (b / r) := by
        simpa using (intervalIntegral.intervalIntegrable_log' (a := a / r + 1)
          (b := b / r + 1)).comp_add_left 1
      have hmul := hshift.comp_mul_right (c := r⁻¹)
      have ha_eq : (a / r) / r⁻¹ = a := by field_simp [hr.ne']
      have hb_eq : (b / r) / r⁻¹ = b := by field_simp [hr.ne']
      rw [ha_eq, hb_eq] at hmul
      simpa [div_eq_mul_inv] using hmul
    have h2 : IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t / r)) volume a b := by
      have hshift : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u)) volume (a / r) (b / r) := by
        simpa using (intervalIntegral.intervalIntegrable_log' (a := 1 - a / r)
          (b := 1 - b / r)).comp_sub_left 1
      have hmul := hshift.comp_mul_right (c := r⁻¹)
      have ha_eq : (a / r) / r⁻¹ = a := by field_simp [hr.ne']
      have hb_eq : (b / r) / r⁻¹ = b := by field_simp [hr.ne']
      rw [ha_eq, hb_eq] at hmul
      simpa [div_eq_mul_inv] using hmul
    exact (h1.sub h2).const_mul (1 / 2 : ℝ)
  refine hint_log.congr_ae ?_
  have hsub : uIcc a b ⊆ Icc (-r) r := Set.ordConnected_Icc.uIcc_subset ha hb
  have hdiff : ∀ t ∈ uIoc a b, t ≠ r → t ≠ -r →
      (1 / 2 : ℝ) * (Real.log (1 + t / r) - Real.log (1 - t / r)) = Real.artanh (t / r) := by
    intro t ht htr htnr
    have ht_cc : t / r ∈ Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hr).mpr (by linarith [(hsub (Set.Ioc_subset_Icc_self ht)).1]),
        (div_le_iff₀ hr).mpr (by linarith [(hsub (Set.Ioc_subset_Icc_self ht)).2])⟩
    have hpos1 : 0 < 1 + t / r := by
      have : -r < t := lt_of_le_of_ne (hsub (Set.Ioc_subset_Icc_self ht)).1 htnr.symm
      have heq : 1 + t / r = (r + t) / r := by field_simp [hr.ne']
      rw [heq]
      exact div_pos (by linarith) hr
    have hpos2 : 0 < 1 - t / r := by
      have : t < r := lt_of_le_of_ne (hsub (Set.Ioc_subset_Icc_self ht)).2 htr
      have heq : 1 - t / r = (r - t) / r := by field_simp [hr.ne']
      rw [heq]
      exact div_pos (by linarith) hr
    rw [Real.artanh_eq_half_log ht_cc, Real.log_div hpos1.ne' hpos2.ne']
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  have hnull : ({r, -r} : Set ℝ)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.mpr
      (Set.Finite.measure_zero (Set.Finite.insert r (Set.finite_singleton (-r))) _)
  filter_upwards [hnull] with t ht_not htuIoc
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht_not
  exact hdiff t htuIoc ht_not.1 ht_not.2

/-- `mfaAttractor α β r` is even on `ℝ`. -/
theorem mfaAttractor_even (α β r x : ℝ) :
    mfaAttractor α β r (-x) = mfaAttractor α β r x := by
  rw [mfaAttractor_def, mfaAttractor_def]
  have hint : (∫ t in (0 : ℝ)..(-x), Real.artanh (t / r)) =
      ∫ t in (0 : ℝ)..x, Real.artanh (t / r) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t ↦ Real.artanh (t / r)) (a := (0 : ℝ)) (b := x)
    simp only [neg_zero] at hcomp
    have heq : (∫ t in (0 : ℝ)..x, Real.artanh (-t / r)) =
        -∫ t in (0 : ℝ)..x, Real.artanh (t / r) := by
      have hfun : (fun t : ℝ ↦ Real.artanh (-t / r)) = fun t ↦ -Real.artanh (t / r) := by
        ext t
        rw [neg_div, Real.artanh_neg_eq_neg_artanh]
      rw [hfun, intervalIntegral.integral_neg]
    have hsym := intervalIntegral.integral_symm (μ := volume)
      (f := fun t ↦ Real.artanh (t / r)) (-x) 0
    linarith
  rw [hint, neg_sq]

/-- First derivative of `mfaAttractor α β r` at `x ∈ (-r, r)` (`0 < r`). -/
theorem hasDerivAt_mfaAttractor {α β r x : ℝ} (hr : 0 < r) (hx : |x| < r) :
    HasDerivAt (mfaAttractor α β r) ((1 / β) * Real.artanh (x / r) - α * x) x := by
  have hx_mem : x ∈ Ioo (-r) r := abs_lt.mp hx
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hsub : uIcc (0 : ℝ) x ⊆ Ioo (-r) r := Set.ordConnected_Ioo.uIcc_subset h0_mem hx_mem
  have hint_at : IntervalIntegrable (fun t : ℝ ↦ Real.artanh (t / r)) volume 0 x :=
    ((continuousOn_artanh_div hr).mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ ↦ Real.artanh (t / r)) (𝓝 x) volume := by
    refine ⟨Ioo (-r) r, isOpen_Ioo.mem_nhds hx_mem, ?_⟩
    exact (continuousOn_artanh_div hr).aestronglyMeasurable measurableSet_Ioo
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.artanh (t / r)) x :=
    (continuousOn_artanh_div hr).continuousAt (isOpen_Ioo.mem_nhds hx_mem)
  have hint_deriv : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, Real.artanh (t / r))
      (Real.artanh (x / r)) x :=
    intervalIntegral.integral_hasDerivAt_right hint_at hmeas hcont
  have h1 := hint_deriv.const_mul (1 / β)
  have h2 : HasDerivAt (fun y : ℝ ↦ (α / 2) * y ^ 2) (α * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (α / 2) using 1
    ring
  exact h1.sub h2

/-- Formula for `deriv (mfaAttractor α β r) x` on `|x| < r` (`0 < r`). -/
theorem deriv_mfaAttractor {α β r x : ℝ} (hr : 0 < r) (hx : |x| < r) :
    deriv (mfaAttractor α β r) x = (1 / β) * Real.artanh (x / r) - α * x :=
  (hasDerivAt_mfaAttractor hr hx).deriv

/-- Second derivative of `mfaAttractor α β r` at `x ∈ (-r, r)` (`0 < r`). -/
theorem hasDerivAt_deriv_mfaAttractor {α β r x : ℝ} (hr : 0 < r) (hx : |x| < r) :
    HasDerivAt (deriv (mfaAttractor α β r))
      ((1 / β) * ((1 - (x / r) ^ 2)⁻¹ * (1 / r)) - α) x := by
  have hx_mem : x ∈ Ioo (-r) r := abs_lt.mp hx
  have hx_div : x / r ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(lt_div_iff₀ hr).mpr (by linarith [hx_mem.1]),
      (div_lt_iff₀ hr).mpr (by linarith [hx_mem.2])⟩
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / r) (1 / r) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const r
  have hartanh := hdiv.artanh hx_div
  have hlin : HasDerivAt (fun y : ℝ ↦ α * y) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  have htot := (hartanh.const_mul (1 / β)).sub hlin
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
  exact deriv_mfaAttractor hr (abs_lt.mpr hy)

/-- **Concavity failure for `mfaAttractor`**: for every `α, β, r > 0`, there exists
an interior point `x ∈ (-r, r)` with strictly positive second derivative. -/
theorem exists_secondDeriv_pos_mfaAttractor {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) :
    ∃ x ∈ Ioo (-r) r, 0 < deriv (deriv (mfaAttractor α β r)) x := by
  let M : ℝ := α * β * r + 2
  have hM : 2 < M := by dsimp [M]; nlinarith [mul_pos (mul_pos hα hβ) hr]
  let t : ℝ := 1 / (2 * M)
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < 1 / 4 := by
    dsimp [t]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  let u : ℝ := 1 - t
  have hu_pos : 0 < u := by linarith
  have hu_lt : u < 1 := by linarith
  let x : ℝ := r * u
  have hx_mem : x ∈ Ioo (-r) r := ⟨by nlinarith, by nlinarith⟩
  have h2 := hasDerivAt_deriv_mfaAttractor (α := α) (β := β) (r := r) hr (abs_lt.mpr hx_mem)
  have hxr : x / r = u := by dsimp [x]; field_simp [hr.ne']
  have h1u2_pos : 0 < 1 - u ^ 2 := by nlinarith
  have h1u2_lt : 1 - u ^ 2 < 1 / M := by
    have heq : 1 - u ^ 2 = t * (2 - t) := by dsimp [u]; ring
    have h2t : t * (2 - t) < 2 * t := by nlinarith
    have hM2 : 2 * t = 1 / M := by dsimp [t]; field_simp [show M ≠ 0 by linarith]
    linarith
  have hinv_gt : M < (1 - u ^ 2)⁻¹ := by
    rw [lt_inv_comm₀ (by linarith) h1u2_pos]
    simpa [one_div] using h1u2_lt
  refine ⟨x, hx_mem, ?_⟩
  rw [h2.deriv, hxr]
  have hgt : α * β * r < (1 - u ^ 2)⁻¹ := by dsimp [M] at hinv_gt; linarith
  have hdiv : α < (1 - u ^ 2)⁻¹ / (β * r) := (lt_div_iff₀ (mul_pos hβ hr)).mpr (by linarith)
  have heq : (1 / β) * ((1 - u ^ 2)⁻¹ * (1 / r)) = (1 - u ^ 2)⁻¹ / (β * r) := by
    field_simp [hβ.ne', hr.ne']
  linarith

/-- **Divergence of `deriv (mfaAttractor α β r)` at the boundary `r⁻`**: as `x → r⁻`, the first
derivative tends to `+∞`. -/
theorem tendsto_deriv_mfaAttractor_nhdsLT {α β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    Tendsto (deriv (mfaAttractor α β r)) (𝓝[<] r) atTop := by
  rw [tendsto_atTop]
  intro B
  let C : ℝ := β * (B + |α| * r + 1)
  let u₀ : ℝ := Real.tanh (max C 1)
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hu₀_pos : 0 < u₀ := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono hmax_pos
  have hu₀_lt : u₀ < 1 := Real.tanh_lt_one _
  let x₀ : ℝ := u₀ * r
  have hx₀_lt : x₀ < r := by nlinarith
  filter_upwards [Ioo_mem_nhdsLT hx₀_lt] with x hx
  have hx_abs : |x| < r := abs_lt.mpr ⟨by nlinarith [hx.1, hx.2, hu₀_pos], hx.2⟩
  rw [deriv_mfaAttractor hr hx_abs]
  have hxr_mem : x / r ∈ Ioo (-1 : ℝ) 1 := by
    have := abs_lt.mp hx_abs
    exact ⟨(lt_div_iff₀ hr).mpr (by linarith), (div_lt_iff₀ hr).mpr (by linarith)⟩
  have hu₀_mem : u₀ ∈ Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have hle_u : u₀ ≤ x / r := (le_div_iff₀ hr).mpr hx.1.le
  have hart_le : max C 1 ≤ Real.artanh (x / r) := by
    calc
      max C 1 = Real.artanh u₀ := (Real.artanh_tanh _).symm
      _ ≤ Real.artanh (x / r) := (Real.artanh_le_artanh_iff hu₀_mem hxr_mem).mpr hle_u
  have hC_le : C ≤ Real.artanh (x / r) := (le_max_left C 1).trans hart_le
  have h1 : B + |α| * r + 1 ≤ (1 / β) * Real.artanh (x / r) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ]
    linarith
  have hax : α * x ≤ |α| * r := by
    calc
      α * x ≤ |α * x| := le_abs_self _
      _ = |α| * |x| := abs_mul α x
      _ ≤ |α| * r := mul_le_mul_of_nonneg_left hx_abs.le (abs_nonneg α)
  linarith

/-- `Real.tanh y` never takes the value `1`, and `mfaAttractor α β r` fails to have any finite
derivative at `x = r` for all `α, β, r > 0`. -/
theorem not_hasDerivAt_mfaAttractor_radius {α β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    (∀ y : ℝ, Real.tanh y ≠ 1) ∧ ∀ L : ℝ, ¬ HasDerivAt (mfaAttractor α β r) L r := by
  refine ⟨fun y ↦ (Real.tanh_lt_one y).ne, fun L hL ↦ ?_⟩
  let C : ℝ := β * (|L| + |α| * r + 1)
  let u₀ : ℝ := Real.tanh (max C 1)
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hu₀_pos : 0 < u₀ := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono hmax_pos
  have hu₀_lt : u₀ < 1 := Real.tanh_lt_one _
  have hu₀_mem : u₀ ∈ Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  let x₀ : ℝ := u₀ * r
  have hx₀_pos : 0 < x₀ := mul_pos hu₀_pos hr
  have hx₀_lt : x₀ < r := by nlinarith
  have hslope_lim : Tendsto (slope (mfaAttractor α β r) r) (𝓝[<] r) (𝓝 L) :=
    hL.tendsto_slope.mono_left (nhdsWithin_mono r fun _ hy ↦ ne_of_lt hy)
  have hbound_ev : ∀ᶠ x in 𝓝[<] r, slope (mfaAttractor α β r) r x < |L| + 1 / 2 :=
    hslope_lim.eventually (Iio_mem_nhds (by linarith [le_abs_self L]))
  have hge_ev : ∀ᶠ x in 𝓝[<] r, x ∈ Ioo x₀ r := Ioo_mem_nhdsLT hx₀_lt
  obtain ⟨x, hx_lt, hx_mem⟩ := (hbound_ev.and hge_ev).exists
  have hx_cc : x ∈ Icc (-r) r := ⟨by linarith [hx_mem.1, hx₀_pos], hx_mem.2.le⟩
  have hr_cc : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have h0_cc : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hint0x := intervalIntegrable_artanh_div hr 0 x h0_cc hx_cc
  have hintxr := intervalIntegrable_artanh_div hr x r hx_cc hr_cc
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint0x hintxr
  have hsub_int : (∫ t in (0 : ℝ)..r, Real.artanh (t / r)) -
      (∫ t in (0 : ℝ)..x, Real.artanh (t / r)) = ∫ t in x..r, Real.artanh (t / r) := by
    linarith
  have hint_lb : C * (r - x) ≤ ∫ t in x..r, Real.artanh (t / r) := by
    have hae : (fun _ : ℝ ↦ C) ≤ᵐ[volume.restrict (Icc x r)] fun t ↦ Real.artanh (t / r) := by
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hnull : ({r} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton r)
      filter_upwards [hnull] with t htr htIcc
      have ht_lt : t < r := lt_of_le_of_ne htIcc.2 htr
      have ht_gt : x₀ < t := lt_of_lt_of_le hx_mem.1 htIcc.1
      have htr_mem : t / r ∈ Ioo (-1 : ℝ) 1 :=
        ⟨(lt_div_iff₀ hr).mpr (by linarith [hx₀_pos, ht_gt]), (div_lt_one hr).mpr ht_lt⟩
      have hle : u₀ ≤ t / r := (le_div_iff₀ hr).mpr ht_gt.le
      calc
        C ≤ max C 1 := le_max_left _ _
        _ = Real.artanh u₀ := (Real.artanh_tanh _).symm
        _ ≤ Real.artanh (t / r) := (Real.artanh_le_artanh_iff hu₀_mem htr_mem).mpr hle
    have hmono := intervalIntegral.integral_mono_ae_restrict hx_mem.2.le intervalIntegrable_const
      hintxr hae
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  have hdiff_lb : (|L| + 1) * (r - x) ≤ mfaAttractor α β r r - mfaAttractor α β r x := by
    rw [mfaAttractor_def, mfaAttractor_def]
    have h1 : (1 / β) * (∫ t in (0 : ℝ)..r, Real.artanh (t / r)) -
        (1 / β) * (∫ t in (0 : ℝ)..x, Real.artanh (t / r)) =
        (1 / β) * (∫ t in x..r, Real.artanh (t / r)) := by
      rw [← mul_sub, hsub_int]
    have h2 : (1 / β) * C = |L| + |α| * r + 1 := by
      dsimp [C]; field_simp [hβ.ne']
    have h3 : (α / 2) * r ^ 2 - (α / 2) * x ^ 2 ≤ |α| * r * (r - x) := by
      have heq : (α / 2) * r ^ 2 - (α / 2) * x ^ 2 = (α / 2) * (r + x) * (r - x) := by ring
      rw [heq]
      have hrx : 0 ≤ r - x := sub_nonneg.mpr hx_mem.2.le
      have hsum_le : |r + x| ≤ 2 * r := by
        calc
          |r + x| ≤ |r| + |x| := abs_add_le r x
          _ ≤ r + r := add_le_add (le_of_eq (abs_of_pos hr))
              (abs_le.mpr ⟨by linarith [hx_mem.1, hx₀_pos], hx_mem.2.le⟩)
          _ = 2 * r := by ring
      have hab : (α / 2) * (r + x) ≤ |α| * r := by
        calc
          (α / 2) * (r + x) ≤ |(α / 2) * (r + x)| := le_abs_self _
          _ = (|α| / 2) * |r + x| := by
            rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (|α| / 2) * (2 * r) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = |α| * r := by ring
      exact mul_le_mul_of_nonneg_right hab hrx
    have hmul := mul_le_mul_of_nonneg_left hint_lb (by positivity : 0 ≤ 1 / β)
    rw [← mul_assoc, h2] at hmul
    linarith
  have hrx_pos : 0 < r - x := sub_pos.mpr hx_mem.2
  have hslope_eq : slope (mfaAttractor α β r) r x =
      (mfaAttractor α β r r - mfaAttractor α β r x) / (r - x) := by
    rw [slope_def_field]
    have hne : x - r ≠ 0 := by linarith
    have hne2 : r - x ≠ 0 := by linarith
    field_simp [hne, hne2]
    ring
  rw [hslope_eq, div_lt_iff₀ hrx_pos] at hx_lt
  linarith [hdiff_lb]

end MeanFieldAttractor

/-! ### Appendix E adaptive hyperparameter interval -/

section AdaptiveInterval

/-- For `0 < β`, `0 < γ₀`, and strict radius bound `0 < r < √(γ₀ / (2 * β))`, the open
quartic-attractor parameter interval `(3 β r^2, β r^2 + γ₀)` is nonempty. -/
theorem adaptiveInterval_nonempty_of_lt_sqrt {β γ₀ r : ℝ} (hβ : 0 < β) (hγ₀ : 0 < γ₀)
    (hr_pos : 0 < r) (hr_lt : r < √(γ₀ / (2 * β))) :
    (Set.Ioo (3 * β * r ^ 2) (β * r ^ 2 + γ₀)).Nonempty := by
  have hr2 : r ^ 2 < γ₀ / (2 * β) := by
    have hsq : √(γ₀ / (2 * β)) ^ 2 = γ₀ / (2 * β) := Real.sq_sqrt (by positivity)
    calc
      r ^ 2 < √(γ₀ / (2 * β)) ^ 2 := pow_lt_pow_left₀ hr_lt hr_pos.le two_ne_zero
      _ = γ₀ / (2 * β) := hsq
  have hgap : 3 * β * r ^ 2 < β * r ^ 2 + γ₀ := by
    have hmul : 2 * β * r ^ 2 < γ₀ := (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * β)).mp hr2
    linarith
  exact Set.nonempty_Ioo.mpr hgap

/-- At the boundary equality `r = √(γ / (2 * β))`, the open interval
`(3 β r^2, β r^2 + γ)` is empty. -/
theorem adaptiveInterval_eq_empty_at_sqrt {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    Set.Ioo (3 * β * (√(γ / (2 * β))) ^ 2) (β * (√(γ / (2 * β))) ^ 2 + γ) = ∅ := by
  have hsq : (√(γ / (2 * β))) ^ 2 = γ / (2 * β) := Real.sq_sqrt (by positivity)
  rw [hsq]
  have heq : 3 * β * (γ / (2 * β)) = β * (γ / (2 * β)) + γ := by
    field_simp [hβ.ne']
    ring
  rw [heq]
  simp

end AdaptiveInterval

end Papers.arxiv_2606_30333
