module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.QSklyaninIntegral

import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# Elliptic Liouville and Zero-Multiplicity Helpers

Elliptic Liouville removable-singularity lemmas (`elliptic_liouville`, `exp_two_pi_I_add_one`,
`exp_two_pi_I_add_tau`), product-torus induction, and theta pair product helpers (`thetaPairProd`)
used in the proofs of Proposition 2.11 and Lemma 2.12 of Taro Kimura, *Determinantal formulas for
Sklyanin--Whittaker integrals* (`arXiv:2603.12438v1`).
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Complex Filter Set Topology
open scoped BigOperators Real

/-! ### Elliptic Liouville, removable singularities, and root-of-unity helpers -/

/-- Elliptic Liouville theorem: an entire function periodic under `1` and `τ` (`0 < τ.im`)
is constant. -/
lemma elliptic_liouville {τ : ℂ} (hτ : 0 < τ.im) {H : ℂ → ℂ}
    (hd : Differentiable ℂ H) (hτ_per : ∀ u, H (u + τ) = H u)
    (h1_per : ∀ u, H (u + 1) = H u) (u v : ℂ) : H u = H v := by
  let L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  have hperL : ∀ w ∈ L.lattice, Function.Periodic H w := by
    intro w hw
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hp1 : Function.Periodic H τ := hτ_per
    have hp2 : Function.Periodic H 1 := h1_per
    intro z
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    rw [add_comm ((m : ℂ) * τ), ← add_assoc, hp1.int_mul m, hp2.int_mul n]
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice H hd.continuous
      fun z w hw ↦ hperL w hw z).isBounded u v

/-- Existence of an upper-half-plane modular parameter `τ` with `exp(2π i τ) = q` for
`0 < ‖q‖ < 1`. -/
lemma exists_tau_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    ∃ τ : ℂ, 0 < τ.im ∧ cexp (2 * π * I * τ) = q := by
  refine ⟨Complex.log q / (2 * π * I), ?_, ?_⟩
  · have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    have hlog : (Complex.log q).re < 0 := by
      rw [Complex.log_re]; exact Real.log_neg (norm_pos_iff.mpr hq₀) hq
    have him : (Complex.log q / (2 * π * I)).im = -(Complex.log q).re / (2 * π) := by
      rw [show (2 : ℂ) * π * I = I * ((2 * π : ℝ) : ℂ) by push_cast; ring,
        ← div_div, Complex.div_ofReal_im, Complex.div_I]
      simp [Complex.neg_im, Complex.mul_im]
    rw [him]; exact div_pos (neg_pos.mpr hlog) (by positivity)
  · have h2piI : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hq₀]

/-- For `0 < ‖q‖ < 1` and `r < 0`, `1 < ‖q‖ ^ r`. -/
lemma one_lt_norm_zpow_of_neg {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) {r : ℤ} (hr : r < 0) :
    1 < ‖q‖ ^ r := by
  rw [show ‖q‖ ^ r = (‖q‖⁻¹) ^ (-r) by rw [inv_zpow, zpow_neg, inv_inv]]
  exact one_lt_zpow₀ ((one_lt_inv₀ (norm_pos_iff.mpr hq₀)).mpr hq) (neg_pos.mpr hr)

/-- Surjectivity of `u ↦ exp(2π i u)` onto `ℂ \ {0}`. -/
lemma exists_u_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    ∃ u : ℂ, cexp (2 * π * I * u) = w := by
  have h2piI : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine ⟨Complex.log w / (2 * π * I), ?_⟩
  rw [mul_div_cancel₀ _ h2piI, Complex.exp_log hw]

/-- Zero locus of `thetaQ q`: `thetaQ q w = 0` iff `w = q ^ k` for some `k : ℤ`. -/
lemma thetaQ_exp_eq_zero_iff {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (w : ℂ) :
    thetaQ q w = 0 ↔ ∃ k : ℤ, w = q ^ k := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_contra hall
    push Not at hall
    exact TauCeti.qTheta_ne_zero hq hall h0
  · rintro ⟨k, rfl⟩
    exact thetaQ_zpow_eq_zero hq hq₀ k

/-- Holomorphy of `u ↦ thetaQ q (a * exp(2π i u))` on `ℂ` for `a ≠ 0` and `‖q‖ < 1`. -/
lemma differentiable_thetaQ_mul_exp {q a : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Differentiable ℂ fun u : ℂ ↦ thetaQ q (a * cexp (2 * π * I * u)) := by
  intro u
  rw [show (fun v : ℂ ↦ thetaQ q (a * cexp (2 * π * I * v))) =
      fun v ↦ TauCeti.qTheta q (a * cexp (2 * π * I * v)) from rfl]
  exact ((TauCeti.differentiableOn_qTheta hq).differentiableAt
    (isOpen_compl_singleton.mem_nhds (mul_ne_zero ha (exp_ne_zero _)))).comp u (by fun_prop)

/-- Derivative of `u ↦ thetaQ q (exp(2π i u) / w₀)` at a point `u₀` with `exp(2π i u₀) = w₀`. -/
lemma thetaQ_exp_hasDerivAt_of_eq {q : ℂ} (hq : ‖q‖ < 1) {w₀ u₀ : ℂ}
    (hu₀ : cexp (2 * π * I * u₀) = w₀) :
    HasDerivAt (fun u : ℂ ↦ thetaQ q (cexp (2 * π * I * u) / w₀))
      (-(2 * π * I) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) u₀ := by
  have h0 := (TauCeti.hasDerivAt_qTheta_exp_zero hq).comp_of_eq u₀
    ((hasDerivAt_id u₀).sub_const u₀) (sub_self u₀).symm
  convert h0 using 1
  · ext u
    rw [thetaQ_def, Function.comp_apply, id_eq, ← hu₀, ← Complex.exp_sub]
    congr 2; ring
  · ring

/-- Elliptic quotient constancy when `B` has only simple zeros at which `A` also vanishes. -/
lemma elliptic_quotient_eq_const {τ : ℂ} (hτ : 0 < τ.im) {A B M : ℂ → ℂ}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) (hM : Differentiable ℂ M)
    (hM_ne : ∀ u, M u ≠ 0)
    (hA1 : ∀ u, A (u + 1) = A u) (hB1 : ∀ u, B (u + 1) = B u)
    (hAτ : ∀ u, A (u + τ) = M u * A u) (hBτ : ∀ u, B (u + τ) = M u * B u)
    (hzeros : ∀ u₀, B u₀ = 0 →
      A u₀ = 0 ∧ ∃ b' : ℂ, b' ≠ 0 ∧ HasDerivAt B b' u₀)
    {u v : ℂ} (hu : B u ≠ 0) (hv : B v ≠ 0) :
    A u / B u = A v / B v := by
  classical
  let H : ℂ → ℂ := fun z ↦ if B z = 0 then deriv A z / deriv B z else A z / B z
  have hH_diff : Differentiable ℂ H := by
    intro u₀
    by_cases hB₀ : B u₀ = 0
    · obtain ⟨hA₀, b', hb', hdB⟩ := hzeros u₀ hB₀
      have hdA : HasDerivAt A (deriv A u₀) u₀ := (hA u₀).hasDerivAt
      have hB_ev : ∀ᶠ z in 𝓝[≠] u₀, B z ≠ 0 := by
        have hslope := hdB.tendsto_slope_zero
        have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t⁻¹ • (B (u₀ + t) - B u₀) ≠ 0 := hslope.eventually_ne hb'
        rw [eventually_nhdsWithin_iff] at hne ⊢
        obtain ⟨U, hU_sub, hU_open, h0U⟩ := eventually_nhds_iff.mp hne
        refine eventually_nhds_iff.mpr
          ⟨(fun z ↦ z - u₀) ⁻¹' U, fun z hz hzu ↦ ?_,
            hU_open.preimage (continuous_sub_right u₀), by simpa using h0U⟩
        have hz' := hU_sub (z - u₀) hz (sub_ne_zero.mpr hzu)
        rw [add_sub_cancel, hB₀, sub_zero, smul_eq_mul, mul_ne_zero_iff] at hz'
        exact hz'.2
      refine TauCeti.differentiableAt_of_eventuallyEq_div (c := deriv A u₀ / b')
        (hA.analyticAt u₀) (hB.analyticAt u₀) hA₀ hB₀ ?_ hdB hb' ?_ ?_
      · convert hdA using 1
        exact div_mul_cancel₀ _ hb'
      · simp [H, hB₀, hdB.deriv]
      · filter_upwards [hB_ev] with z hz
        simp [H, hz]
    · have hcont : ContinuousAt B u₀ := (hB u₀).continuousAt
      have hev : ∀ᶠ z in 𝓝 u₀, B z ≠ 0 := hcont.eventually_ne hB₀
      refine ((hA u₀).div (hB u₀) hB₀).congr_of_eventuallyEq ?_
      filter_upwards [hev] with z hz
      simp [H, hz]
  have hH1 : ∀ z, H (z + 1) = H z := by
    intro z
    have hdA1 : deriv A (z + 1) = deriv A z := by
      have h1 : HasDerivAt (A ∘ fun w ↦ w + 1) (deriv A (z + 1)) z := by
        simpa using (hA (z + 1)).hasDerivAt.comp z ((hasDerivAt_id z).add_const 1)
      have h2 : (A ∘ fun w ↦ w + 1) = A := funext hA1
      rw [h2] at h1
      exact h1.unique (hA z).hasDerivAt
    have hdB1 : deriv B (z + 1) = deriv B z := by
      have h1 : HasDerivAt (B ∘ fun w ↦ w + 1) (deriv B (z + 1)) z := by
        simpa using (hB (z + 1)).hasDerivAt.comp z ((hasDerivAt_id z).add_const 1)
      have h2 : (B ∘ fun w ↦ w + 1) = B := funext hB1
      rw [h2] at h1
      exact h1.unique (hB z).hasDerivAt
    simp only [H, hA1, hB1, hdA1, hdB1]
  have hHτ : ∀ z, H (z + τ) = H z := by
    intro z
    by_cases hBz : B z = 0
    · obtain ⟨hAz, _, _, _⟩ := hzeros z hBz
      have hBzτ : B (z + τ) = 0 := by rw [hBτ, hBz, mul_zero]
      have hdAτ : deriv A (z + τ) = M z * deriv A z := by
        have h1 : HasDerivAt (A ∘ fun w ↦ w + τ) (deriv A (z + τ)) z := by
          simpa using (hA (z + τ)).hasDerivAt.comp z ((hasDerivAt_id z).add_const τ)
        have h2 : HasDerivAt (fun w ↦ M w * A w) (deriv M z * A z + M z * deriv A z) z :=
          (hM z).hasDerivAt.mul (hA z).hasDerivAt
        have h3 : (A ∘ fun w ↦ w + τ) = fun w ↦ M w * A w := funext hAτ
        rw [h3] at h1
        rw [hAz, mul_zero, zero_add] at h2
        exact h1.unique h2
      have hdBτ : deriv B (z + τ) = M z * deriv B z := by
        have h1 : HasDerivAt (B ∘ fun w ↦ w + τ) (deriv B (z + τ)) z := by
          simpa using (hB (z + τ)).hasDerivAt.comp z ((hasDerivAt_id z).add_const τ)
        have h2 : HasDerivAt (fun w ↦ M w * B w) (deriv M z * B z + M z * deriv B z) z :=
          (hM z).hasDerivAt.mul (hB z).hasDerivAt
        have h3 : (B ∘ fun w ↦ w + τ) = fun w ↦ M w * B w := funext hBτ
        rw [h3] at h1
        rw [hBz, mul_zero, zero_add] at h2
        exact h1.unique h2
      simp only [H, hBzτ, hBz, ↓reduceIte, hdAτ, hdBτ]
      exact mul_div_mul_left _ _ (hM_ne z)
    · have hBzτ : M z * B z ≠ 0 := mul_ne_zero (hM_ne z) hBz
      simp only [H, hBzτ, hBz, ↓reduceIte, hAτ, hBτ]
      exact mul_div_mul_left _ _ (hM_ne z)
  have heq := elliptic_liouville hτ hH_diff hHτ hH1 u v
  simpa [H, hu, hv] using heq

/-- Periodicity `exp(2π i (u + 1)) = exp(2π i u)`. -/
lemma exp_two_pi_I_add_one (u : ℂ) :
    cexp (2 * π * I * (u + 1)) = cexp (2 * π * I * u) := by
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Quasi-periodicity `exp(2π i (u + τ)) = q * exp(2π i u)` when `exp(2π i τ) = q`. -/
lemma exp_two_pi_I_add_tau {q τ : ℂ} (hqτ : cexp (2 * π * I * τ) = q) (u : ℂ) :
    cexp (2 * π * I * (u + τ)) = q * cexp (2 * π * I * u) := by
  rw [mul_add, Complex.exp_add, hqτ, mul_comm]

/-- Any entire order-1 theta function transforming like `thetaQ q (c * e^{2π i u})` vanishes at
`exp(2π i u₀) = c⁻¹`. -/
lemma theta_order_one_vanish {q c τ u₀ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hc : c ≠ 0) (hτ : 0 < τ.im) (hqτ : cexp (2 * π * I * τ) = q)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF1 : ∀ u, F (u + 1) = F u)
    (hFτ : ∀ u, F (u + τ) = -c⁻¹ * cexp (-2 * π * I * u) * F u)
    (hu₀ : cexp (2 * π * I * u₀) = c⁻¹) :
    F u₀ = 0 := by
  obtain ⟨u₁, hu₁⟩ := exists_u_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc))
  let A : ℂ → ℂ := fun u ↦
    F u * thetaQ q (c * cexp (2 * π * I * u₁)) - F u₁ * thetaQ q (c * cexp (2 * π * I * u))
  let B : ℂ → ℂ := fun u ↦ thetaQ q (cexp (2 * π * I * (u - u₁)))
  let M : ℂ → ℂ := fun u ↦ -c⁻¹ * cexp (-2 * π * I * u)
  have hA_diff : Differentiable ℂ A :=
    (hF.mul_const _).sub ((differentiable_thetaQ_mul_exp hq hc).const_mul _)
  have hB_diff : Differentiable ℂ B := by
    have h1 : B = fun u ↦ thetaQ q (cexp (-2 * π * I * u₁) * cexp (2 * π * I * u)) := by
      ext u; simp only [B, ← Complex.exp_add]; congr 2; ring
    rw [h1]; exact differentiable_thetaQ_mul_exp hq (exp_ne_zero _)
  have hM_diff : Differentiable ℂ M := by fun_prop
  have hM_ne (u : ℂ) : M u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc)) (exp_ne_zero _)
  have hA1 (u : ℂ) : A (u + 1) = A u := by
    simp only [A, hF1, exp_two_pi_I_add_one]
  have hB1 (u : ℂ) : B (u + 1) = B u := by
    simp only [B, show u + 1 - u₁ = u - u₁ + 1 by ring, exp_two_pi_I_add_one]
  have hAτ (u : ℂ) : A (u + τ) = M u * A u := by
    simp only [A, hFτ, exp_two_pi_I_add_tau hqτ]
    have hsh : thetaQ q (c * (q * cexp (2 * π * I * u))) =
        M u * thetaQ q (c * cexp (2 * π * I * u)) := by
      rw [show c * (q * cexp (2 * π * I * u)) = q * (c * cexp (2 * π * I * u)) by ring,
        thetaQ_def, TauCeti.qTheta_mul_left hq hq₀ (mul_ne_zero hc (exp_ne_zero _)),
        ← thetaQ_def, mul_inv, ← Complex.exp_neg]
      congr 1; dsimp only [M]; rw [neg_mul c⁻¹]; congr 3; ring
    rw [hsh]; ring
  have hBτ (u : ℂ) : B (u + τ) = -M u * B u := by
    dsimp only [B]
    rw [show u + τ - u₁ = u - u₁ + τ by ring, exp_two_pi_I_add_tau hqτ,
      thetaQ_def, TauCeti.qTheta_mul_left hq hq₀ (exp_ne_zero _), ← thetaQ_def]
    have h1 : -(cexp (2 * π * I * (u - u₁)))⁻¹ = -M u := by
      simp only [M, ← Complex.exp_neg, show -(2 * π * I * (u - u₁)) =
        2 * π * I * u₁ + -2 * π * I * u by ring, Complex.exp_add, hu₁]
    rw [h1]
  have hA_zero_of_B_zero : ∀ z, B z = 0 → A z = 0 := by
    intro z hBz
    obtain ⟨k, hk⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hBz
    have hexp_eq : cexp (2 * π * I * z) = q ^ k * cexp (2 * π * I * u₁) := by
      calc cexp (2 * π * I * z)
        _ = cexp (2 * π * I * (z - u₁)) * cexp (2 * π * I * u₁) := by
            rw [← Complex.exp_add]; congr 1; ring
        _ = q ^ k * cexp (2 * π * I * u₁) := by rw [hk]
    have hshift_iter (n : ℕ) : A (u₁ + (n : ℂ) * τ) = 0 ∧ A (u₁ - (n : ℂ) * τ) = 0 := by
      induction n with
      | zero => simp [A]
      | succ n ih =>
        refine ⟨?_, ?_⟩
        · rw [show u₁ + ((n + 1 : ℕ) : ℂ) * τ = (u₁ + (n : ℂ) * τ) + τ by push_cast; ring,
            hAτ, ih.1, mul_zero]
        · have hstep := hAτ (u₁ - ((n + 1 : ℕ) : ℂ) * τ)
          rw [show u₁ - ((n + 1 : ℕ) : ℂ) * τ + τ = u₁ - (n : ℂ) * τ by push_cast; ring,
            ih.2] at hstep
          exact (mul_eq_zero.mp hstep.symm).resolve_left (hM_ne _)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, z = u₁ + (k : ℂ) * τ + (m : ℂ) := by
      have hdiv : cexp (2 * π * I * (z - u₁ - (k : ℂ) * τ)) = 1 := by
        rw [show 2 * π * I * (z - u₁ - (k : ℂ) * τ) =
          2 * π * I * (z - u₁) - (k : ℂ) * (2 * π * I * τ) by ring,
          Complex.exp_sub, Complex.exp_int_mul, hqτ, hk, div_self (zpow_ne_zero k hq₀)]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hdiv
      have h2piI : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      refine ⟨m, ?_⟩
      have h1 : z - u₁ - (k : ℂ) * τ = (m : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hm)
      linear_combination h1
    have hper_int (m : ℤ) (w : ℂ) : A (w + (m : ℂ)) = A w := by
      have hp : Function.Periodic A 1 := hA1
      simpa using hp.int_mul m w
    rw [hm, hper_int]
    cases k with
    | ofNat n => exact (hshift_iter n).1
    | negSucc n =>
      convert (hshift_iter (n + 1)).2 using 2; push_cast; ring
  have hzeros : ∀ z, B z = 0 → A z = 0 ∧ ∃ b' : ℂ, b' ≠ 0 ∧ HasDerivAt B b' z := by
    intro z hBz
    refine ⟨hA_zero_of_B_zero z hBz, ?_⟩
    obtain ⟨k, hk⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hBz
    have hshift_eq : B = fun w : ℂ ↦
        (-(cexp (2 * π * I * w) / (q ^ k * cexp (2 * π * I * u₁)))) ^ (-k) *
          q ^ (-(k * (k - 1) / 2)) *
          thetaQ q (cexp (2 * π * I * w) / (q ^ k * cexp (2 * π * I * u₁))) := by
      ext w
      have hw : cexp (2 * π * I * (w - u₁)) =
          (cexp (2 * π * I * w) / (q ^ k * cexp (2 * π * I * u₁))) * q ^ k := by
        have : q ^ k * cexp (2 * π * I * u₁) ≠ 0 :=
          mul_ne_zero (zpow_ne_zero k hq₀) (exp_ne_zero _)
        field_simp [this]; rw [← Complex.exp_add]; congr 1; ring
      have h0 : cexp (2 * π * I * w) / (q ^ k * cexp (2 * π * I * u₁)) ≠ 0 :=
        div_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero k hq₀) (exp_ne_zero _))
      dsimp only [B]
      rw [hw, thetaQ_shift hq hq₀ h0 k]
    have hz_eq : cexp (2 * π * I * z) = q ^ k * cexp (2 * π * I * u₁) := by
      calc cexp (2 * π * I * z)
        _ = cexp (2 * π * I * (z - u₁)) * cexp (2 * π * I * u₁) := by
            rw [← Complex.exp_add]; congr 1; ring
        _ = q ^ k * cexp (2 * π * I * u₁) := by rw [hk]
    have hd_th := thetaQ_exp_hasDerivAt_of_eq hq hz_eq
    have hd_pre : DifferentiableAt ℂ (fun w : ℂ ↦
        (-(cexp (2 * π * I * w) / (q ^ k * cexp (2 * π * I * u₁)))) ^ (-k) *
          q ^ (-(k * (k - 1) / 2))) z := by
      refine DifferentiableAt.mul_const ?_ _
      exact DifferentiableAt.zpow (by fun_prop) (Or.inl (neg_ne_zero.mpr
        (div_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero k hq₀) (exp_ne_zero _)))))
    have hdB := hd_pre.hasDerivAt.mul hd_th
    have hth_z : thetaQ q (cexp (2 * π * I * z) / (q ^ k * cexp (2 * π * I * u₁))) = 0 := by
      rw [hz_eq, div_self (mul_ne_zero (zpow_ne_zero k hq₀) (exp_ne_zero _)), thetaQ_one]
    rw [hth_z, mul_zero, zero_add] at hdB
    have hdB' : HasDerivAt B
        ((-(cexp (2 * π * I * z) / (q ^ k * cexp (2 * π * I * u₁)))) ^ (-k) *
          q ^ (-(k * (k - 1) / 2)) *
          (-(2 * π * I) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2)) z :=
      hdB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ congrFun hshift_eq w)
    refine ⟨_, ?_, hdB'⟩
    refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr
      (div_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero k hq₀) (exp_ne_zero _)))))
      (zpow_ne_zero _ hq₀)) ?_
    refine mul_ne_zero (neg_ne_zero.mpr (by simp [Real.pi_ne_zero, I_ne_zero])) ?_
    exact pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq)
  have hB_u0 : B u₀ ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h0
    have h1 : cexp (2 * π * I * u₀) = q ^ k * cexp (2 * π * I * u₁) := by
      calc cexp (2 * π * I * u₀)
        _ = cexp (2 * π * I * (u₀ - u₁)) * cexp (2 * π * I * u₁) := by
            rw [← Complex.exp_add]; congr 1; ring
        _ = q ^ k * cexp (2 * π * I * u₁) := by rw [hk]
    rw [hu₀, hu₁] at h1
    have hqk : q ^ k = -1 := by
      apply mul_right_cancel₀ (inv_ne_zero hc)
      linear_combination h1
    have hnorm := congrArg norm hqk
    rw [norm_zpow, norm_neg, norm_one] at hnorm
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : 1 < ‖q‖ ^ k := by
        rw [show ‖q‖ ^ k = (‖q‖⁻¹) ^ (-k) by rw [inv_zpow, zpow_neg, inv_inv]]
        exact one_lt_zpow₀ ((one_lt_inv₀ (norm_pos_iff.mpr hq₀)).mpr hq) (neg_pos.mpr hk0)
      linarith
    · norm_num at hqk
    · have : ‖q‖ ^ k < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hk0
      linarith
  have hB_u0τ : B (u₀ + τ) ≠ 0 := by
    rw [hBτ]; exact mul_ne_zero (neg_ne_zero.mpr (hM_ne u₀)) hB_u0
  have hq2 := elliptic_quotient_eq_const (τ := 2 * τ) (by simp [hτ]) hA_diff hB_diff
    (by fun_prop) (fun u ↦ mul_ne_zero (hM_ne (u + τ)) (hM_ne u))
    (fun u ↦ by rw [show u + 1 = u + 1 from rfl]; exact hA1 u)
    (fun u ↦ by rw [show u + 1 = u + 1 from rfl]; exact hB1 u)
    (fun u ↦ by rw [show u + 2 * τ = u + τ + τ by ring, hAτ, hAτ]; ring)
    (fun u ↦ by rw [show u + 2 * τ = u + τ + τ by ring, hBτ, hBτ]; ring)
    hzeros hB_u0 hB_u0τ
  rw [hAτ, hBτ] at hq2
  have hAu0 : A u₀ = 0 := by
    have h1 : A u₀ / B u₀ = -(A u₀ / B u₀) := by
      calc A u₀ / B u₀ = (M u₀ * A u₀) / (-M u₀ * B u₀) := hq2
        _ = -(A u₀ / B u₀) := by field_simp [hM_ne u₀, hB_u0]
    have h2 : A u₀ / B u₀ = 0 := by linear_combination (1 / 2 : ℂ) * h1
    exact (div_eq_zero_iff.mp h2).resolve_right hB_u0
  have hth_neg1 : thetaQ q (c * cexp (2 * π * I * u₁)) ≠ 0 := by
    rw [hu₁, mul_neg, mul_inv_cancel₀ hc]
    intro h0
    obtain ⟨k, hk⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h0
    have hnorm := congrArg norm hk
    rw [norm_neg, norm_one, norm_zpow] at hnorm
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : 1 < ‖q‖ ^ k := by
        rw [show ‖q‖ ^ k = (‖q‖⁻¹) ^ (-k) by rw [inv_zpow, zpow_neg, inv_inv]]
        exact one_lt_zpow₀ ((one_lt_inv₀ (norm_pos_iff.mpr hq₀)).mpr hq) (neg_pos.mpr hk0)
      linarith
    · norm_num at hk
    · have : ‖q‖ ^ k < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hk0
      linarith
  have hth_1 : thetaQ q (c * cexp (2 * π * I * u₀)) = 0 := by
    rw [hu₀, mul_inv_cancel₀ hc, thetaQ_one]
  simp only [A, hth_1, mul_zero, sub_zero] at hAu0
  exact (mul_eq_zero.mp hAu0).resolve_right hth_neg1

/-- Vanishing at `exp(2π i u₀) = c⁻¹` for an entire function `A` whose quotient `A / P` has
removable simple poles and transforms like `thetaQ q (c * e^{2π i u})`. -/
lemma theta_order_one_vanish_of_quotient {q c τ u₀ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hc : c ≠ 0) (hτ : 0 < τ.im) (hqτ : cexp (2 * π * I * τ) = q)
    {A P MP : ℂ → ℂ} (hA : Differentiable ℂ A) (hP : Differentiable ℂ P)
    (_hMP : Differentiable ℂ MP) (hMP_ne : ∀ u, MP u ≠ 0)
    (hA1 : ∀ u, A (u + 1) = A u) (hP1 : ∀ u, P (u + 1) = P u)
    (hAτ : ∀ u, A (u + τ) = (-c⁻¹ * cexp (-2 * π * I * u) * MP u) * A u)
    (hPτ : ∀ u, P (u + τ) = MP u * P u)
    (hzeros : ∀ z, P z = 0 → A z = 0 ∧ ∃ p' : ℂ, p' ≠ 0 ∧ HasDerivAt P p' z)
    (hu₀ : cexp (2 * π * I * u₀) = c⁻¹) (hPu₀ : P u₀ ≠ 0) :
    A u₀ = 0 := by
  classical
  let F : ℂ → ℂ := fun z ↦ if P z = 0 then deriv A z / deriv P z else A z / P z
  have hP_ev_ne (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, P z ≠ 0 := by
    by_cases hPz₀ : P z₀ = 0
    · obtain ⟨_, p', hp', hdP⟩ := hzeros z₀ hPz₀
      have hne := hdP.tendsto_slope_zero.eventually_ne hp'
      rw [eventually_nhdsWithin_iff] at hne ⊢
      obtain ⟨U, hU_sub, hU_open, h0U⟩ := eventually_nhds_iff.mp hne
      refine eventually_nhds_iff.mpr
        ⟨(fun z ↦ z - z₀) ⁻¹' U, fun z hz hzu ↦ ?_,
          hU_open.preimage (continuous_sub_right z₀), by simpa using h0U⟩
      have hz' := hU_sub (z - z₀) hz (sub_ne_zero.mpr hzu)
      rw [add_sub_cancel, hPz₀, sub_zero, smul_eq_mul, mul_ne_zero_iff] at hz'
      exact hz'.2
    · exact nhdsWithin_le_nhds ((hP z₀).continuousAt.eventually_ne hPz₀)
  have hF_diff : Differentiable ℂ F := by
    intro z₀
    by_cases hPz₀ : P z₀ = 0
    · obtain ⟨hAz₀, p', hp', hdP⟩ := hzeros z₀ hPz₀
      refine TauCeti.differentiableAt_of_eventuallyEq_div (c := deriv A z₀ / p')
        (hA.analyticAt z₀) (hP.analyticAt z₀) hAz₀ hPz₀ ?_ hdP hp' ?_ ?_
      · convert (hA z₀).hasDerivAt using 1
        exact div_mul_cancel₀ _ hp'
      · simp [F, hPz₀, hdP.deriv]
      · filter_upwards [hP_ev_ne z₀] with z hz
        simp [F, hz]
    · refine ((hA z₀).div (hP z₀) hPz₀).congr_of_eventuallyEq ?_
      filter_upwards [(hP z₀).continuousAt.eventually_ne hPz₀] with z hz
      simp [F, hz]
  have hF1 : ∀ z, F (z + 1) = F z := by
    intro z
    have ht1 : Tendsto (fun w ↦ F (w + 1)) (𝓝[≠] z) (𝓝 (F (z + 1))) :=
      ((hF_diff (z + 1)).continuousAt.tendsto.comp
        ((continuous_id.add continuous_const).continuousAt.tendsto)).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto F (𝓝[≠] z) (𝓝 (F z)) :=
      (hF_diff z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (ht1.congr' ?_) ht2
    filter_upwards [hP_ev_ne z] with w hw
    simp [F, hw, hA1, hP1]
  have hFτ : ∀ z, F (z + τ) = -c⁻¹ * cexp (-2 * π * I * z) * F z := by
    intro z
    have ht1 : Tendsto (fun w ↦ F (w + τ)) (𝓝[≠] z) (𝓝 (F (z + τ))) :=
      ((hF_diff (z + τ)).continuousAt.tendsto.comp
        ((continuous_id.add continuous_const).continuousAt.tendsto)).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun w ↦ -c⁻¹ * cexp (-2 * π * I * w) * F w) (𝓝[≠] z)
        (𝓝 (-c⁻¹ * cexp (-2 * π * I * z) * F z)) := by
      have hc0 : Continuous fun w : ℂ ↦ -c⁻¹ * cexp (-2 * π * I * w) := by fun_prop
      exact ((hc0.continuousAt.tendsto).mul
        (hF_diff z).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (ht1.congr' ?_) ht2
    filter_upwards [hP_ev_ne z] with w hw
    have hwτ : MP w * P w ≠ 0 := mul_ne_zero (hMP_ne w) hw
    simp only [F, hw, hwτ, ↓reduceIte, hAτ, hPτ]
    field_simp [hw, hMP_ne w]
  have hFu₀ := theta_order_one_vanish hq hq₀ hc hτ hqτ hF_diff hF1 hFτ hu₀
  simp only [F, hPu₀, ↓reduceIte] at hFu₀
  exact (div_eq_zero_iff.mp hFu₀).resolve_right hPu₀

/-- Elliptic Liouville quotient theorem allowing simple or double zeros of `B`. -/
lemma elliptic_quotient_eq_const_order2 {τ : ℂ} (hτ : 0 < τ.im) {A B M : ℂ → ℂ}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) (_hM : Differentiable ℂ M)
    (hM_ne : ∀ u, M u ≠ 0)
    (hA1 : ∀ u, A (u + 1) = A u) (hB1 : ∀ u, B (u + 1) = B u)
    (hAτ : ∀ u, A (u + τ) = M u * A u) (hBτ : ∀ u, B (u + τ) = M u * B u)
    (hzeros : ∀ u₀, B u₀ = 0 →
      (A u₀ = 0 ∧ ∃ b' : ℂ, b' ≠ 0 ∧ HasDerivAt B b' u₀) ∨
      (A u₀ = 0 ∧ HasDerivAt A 0 u₀ ∧ HasDerivAt B 0 u₀ ∧
        ∃ b'' : ℂ, b'' ≠ 0 ∧ HasDerivAt (deriv B) b'' u₀))
    {u v : ℂ} (hu : B u ≠ 0) (hv : B v ≠ 0) :
    A u / B u = A v / B v := by
  classical
  let H : ℂ → ℂ := fun z ↦
    if B z = 0 then
      (if deriv B z = 0 then
        deriv (fun w ↦ if w = z then 0 else A w / (w - z)) z / (deriv (deriv B) z / 2)
      else deriv A z / deriv B z)
    else A z / B z
  have hH_diff : Differentiable ℂ H := by
    intro u₀
    by_cases hB₀ : B u₀ = 0
    · rcases hzeros u₀ hB₀ with ⟨hA₀, b', hb', hdB⟩ | ⟨hA₀, hdA₀, hdB₀, b'', hb'', hd2B⟩
      · have hdA : HasDerivAt A (deriv A u₀) u₀ := (hA u₀).hasDerivAt
        have hB_ev : ∀ᶠ z in 𝓝[≠] u₀, B z ≠ 0 := by
          have hslope := hdB.tendsto_slope_zero
          have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t⁻¹ • (B (u₀ + t) - B u₀) ≠ 0 :=
            hslope.eventually_ne hb'
          rw [eventually_nhdsWithin_iff] at hne ⊢
          obtain ⟨U, hU_sub, hU_open, h0U⟩ := eventually_nhds_iff.mp hne
          refine eventually_nhds_iff.mpr
            ⟨(fun z ↦ z - u₀) ⁻¹' U, fun z hz hzu ↦ ?_,
              hU_open.preimage (continuous_sub_right u₀), by simpa using h0U⟩
          have hz' := hU_sub (z - u₀) hz (sub_ne_zero.mpr hzu)
          rw [add_sub_cancel, hB₀, sub_zero, smul_eq_mul, mul_ne_zero_iff] at hz'
          exact hz'.2
        refine TauCeti.differentiableAt_of_eventuallyEq_div (c := deriv A u₀ / b')
          (hA.analyticAt u₀) (hB.analyticAt u₀) hA₀ hB₀ ?_ hdB hb' ?_ ?_
        · convert hdA using 1
          exact div_mul_cancel₀ _ hb'
        · simp [H, hB₀, hdB.deriv, hb']
        · filter_upwards [hB_ev] with z hz
          simp [H, hz]
      · let A₁ : ℂ → ℂ := fun z ↦ if z = u₀ then 0 else A z / (z - u₀)
        let B₁ : ℂ → ℂ := fun z ↦ if z = u₀ then 0 else B z / (z - u₀)
        have hlin : HasDerivAt (fun z : ℂ ↦ z - u₀) 1 u₀ := (hasDerivAt_id u₀).sub_const u₀
        have hA₁_diff : Differentiable ℂ A₁ := by
          intro z
          by_cases hzu : z = u₀
          · subst hzu
            refine TauCeti.differentiableAt_of_eventuallyEq_div
              (hA.analyticAt z) (analyticAt_id.sub analyticAt_const) hA₀ (sub_self z)
              (by simpa using hdA₀) hlin one_ne_zero (by simp [A₁]) ?_
            filter_upwards [self_mem_nhdsWithin] with w hw
            simp [A₁, Set.mem_compl_singleton_iff.mp hw]
          · have hev : ∀ᶠ w in 𝓝 z, w ≠ u₀ := eventually_ne_nhds hzu
            refine (((hA z).div ((differentiable_id.sub_const u₀) z)
              (sub_ne_zero.mpr hzu))).congr_of_eventuallyEq ?_
            filter_upwards [hev] with w hw
            simp [A₁, hw]
        have hB₁_diff : Differentiable ℂ B₁ := by
          intro z
          by_cases hzu : z = u₀
          · subst hzu
            refine TauCeti.differentiableAt_of_eventuallyEq_div
              (hB.analyticAt z) (analyticAt_id.sub analyticAt_const) hB₀ (sub_self z)
              (by simpa using hdB₀) hlin one_ne_zero (by simp [B₁]) ?_
            filter_upwards [self_mem_nhdsWithin] with w hw
            simp [B₁, Set.mem_compl_singleton_iff.mp hw]
          · have hev : ∀ᶠ w in 𝓝 z, w ≠ u₀ := eventually_ne_nhds hzu
            refine (((hB z).div ((differentiable_id.sub_const u₀) z)
              (sub_ne_zero.mpr hzu))).congr_of_eventuallyEq ?_
            filter_upwards [hev] with w hw
            simp [B₁, hw]
        have hB_prod : B = fun z ↦ (z - u₀) * B₁ z := by
          ext z
          by_cases hzu : z = u₀
          · subst hzu; simp [hB₀]
          · simp [B₁, hzu, mul_div_cancel₀ _ (sub_ne_zero.mpr hzu)]
        have hderivB_eq : deriv B = fun z ↦ B₁ z + (z - u₀) * deriv B₁ z := by
          ext z
          have hd1 : HasDerivAt (fun w ↦ (w - u₀) * B₁ w)
              (1 * B₁ z + (z - u₀) * deriv B₁ z) z :=
            ((hasDerivAt_id z).sub_const u₀).mul (hB₁_diff z).hasDerivAt
          rw [← hB_prod] at hd1
          simpa using hd1.deriv
        have hd2B_calc : HasDerivAt (deriv B) (2 * deriv B₁ u₀) u₀ := by
          rw [hderivB_eq]
          have hd_dB₁ : DifferentiableAt ℂ (deriv B₁) u₀ :=
            (hB₁_diff.analyticAt u₀).deriv.differentiableAt
          have hd1 := (hB₁_diff u₀).hasDerivAt.fun_add
            (((hasDerivAt_id u₀).sub_const u₀).fun_mul hd_dB₁.hasDerivAt)
          convert hd1 using 1
          · rfl
          · have hid : id u₀ - u₀ = 0 := sub_self u₀
            rw [hid, zero_mul, add_zero]; ring
        have hb''_eq : 2 * deriv B₁ u₀ = b'' := hd2B_calc.unique hd2B
        have hdB₁_u₀ : HasDerivAt B₁ (b'' / 2) u₀ := by
          convert (hB₁_diff u₀).hasDerivAt using 1
          linear_combination -(1 / 2 : ℂ) * hb''_eq
        have hb''2_ne : b'' / 2 ≠ 0 := div_ne_zero hb'' two_ne_zero
        have hB₁_ev : ∀ᶠ z in 𝓝[≠] u₀, B₁ z ≠ 0 := by
          have hslope := hdB₁_u₀.tendsto_slope_zero
          have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t⁻¹ • (B₁ (u₀ + t) - B₁ u₀) ≠ 0 :=
            hslope.eventually_ne hb''2_ne
          rw [eventually_nhdsWithin_iff] at hne ⊢
          obtain ⟨U, hU_sub, hU_open, h0U⟩ := eventually_nhds_iff.mp hne
          refine eventually_nhds_iff.mpr
            ⟨(fun z ↦ z - u₀) ⁻¹' U, fun z hz hzu ↦ ?_,
              hU_open.preimage (continuous_sub_right u₀), by simpa using h0U⟩
          have hz' := hU_sub (z - u₀) hz (sub_ne_zero.mpr hzu)
          rw [add_sub_cancel, show B₁ u₀ = 0 by simp [B₁], sub_zero, smul_eq_mul,
            mul_ne_zero_iff] at hz'
          exact hz'.2
        refine TauCeti.differentiableAt_of_eventuallyEq_div
          (c := deriv A₁ u₀ / (b'' / 2))
          (hA₁_diff.analyticAt u₀) (hB₁_diff.analyticAt u₀) (by simp [A₁]) (by simp [B₁])
          ?_ hdB₁_u₀ hb''2_ne ?_ ?_
        · convert (hA₁_diff u₀).hasDerivAt using 1
          exact div_mul_cancel₀ _ hb''2_ne
        · simp [H, hB₀, hdB₀.deriv, hd2B.deriv, A₁]
        · filter_upwards [hB₁_ev, self_mem_nhdsWithin] with z hz1 hzu
          have hzu' := Set.mem_compl_singleton_iff.mp hzu
          have hBz_ne : B z ≠ 0 := by
            rw [hB_prod]
            exact mul_ne_zero (sub_ne_zero.mpr hzu') hz1
          simp only [H, hBz_ne, ↓reduceIte, A₁, B₁, hzu']
          rw [div_div_div_cancel_right₀ (sub_ne_zero.mpr hzu')]
    · have hcont : ContinuousAt B u₀ := (hB u₀).continuousAt
      have hev : ∀ᶠ z in 𝓝 u₀, B z ≠ 0 := hcont.eventually_ne hB₀
      refine ((hA u₀).div (hB u₀) hB₀).congr_of_eventuallyEq ?_
      filter_upwards [hev] with z hz
      simp [H, hz]
  have hB_ev_ne (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, B z ≠ 0 := by
    by_cases hBz₀ : B z₀ = 0
    · rcases hzeros z₀ hBz₀ with ⟨_, b', hb', hdB⟩ | ⟨_, _, hdB₀, b'', hb'', hd2B⟩
      · have hslope := hdB.tendsto_slope_zero
        have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t⁻¹ • (B (z₀ + t) - B z₀) ≠ 0 :=
          hslope.eventually_ne hb'
        rw [eventually_nhdsWithin_iff] at hne ⊢
        obtain ⟨U, hU_sub, hU_open, h0U⟩ := eventually_nhds_iff.mp hne
        refine eventually_nhds_iff.mpr
          ⟨(fun z ↦ z - z₀) ⁻¹' U, fun z hz hzu ↦ ?_,
            hU_open.preimage (continuous_sub_right z₀), by simpa using h0U⟩
        have hz' := hU_sub (z - z₀) hz (sub_ne_zero.mpr hzu)
        rw [add_sub_cancel, hBz₀, sub_zero, smul_eq_mul, mul_ne_zero_iff] at hz'
        exact hz'.2
      · let B₁ : ℂ → ℂ := fun z ↦ if z = z₀ then 0 else B z / (z - z₀)
        have hlin : HasDerivAt (fun z : ℂ ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
        have hB₁_diff : Differentiable ℂ B₁ := by
          intro z
          by_cases hzu : z = z₀
          · subst hzu
            refine TauCeti.differentiableAt_of_eventuallyEq_div
              (hB.analyticAt z) (analyticAt_id.sub analyticAt_const) hBz₀ (sub_self z)
              (by simpa using hdB₀) hlin one_ne_zero (by simp [B₁]) ?_
            filter_upwards [self_mem_nhdsWithin] with w hw
            simp [B₁, Set.mem_compl_singleton_iff.mp hw]
          · refine (((hB z).div ((differentiable_id.sub_const z₀) z)
              (sub_ne_zero.mpr hzu))).congr_of_eventuallyEq ?_
            filter_upwards [eventually_ne_nhds hzu] with w hw
            simp [B₁, hw]
        have hB_prod : B = fun z ↦ (z - z₀) * B₁ z := by
          ext z
          by_cases hzu : z = z₀
          · subst hzu; simp [hBz₀]
          · simp [B₁, hzu, mul_div_cancel₀ _ (sub_ne_zero.mpr hzu)]
        have hderivB_eq : deriv B = fun z ↦ B₁ z + (z - z₀) * deriv B₁ z := by
          ext z
          have hd1 : HasDerivAt (fun w ↦ (w - z₀) * B₁ w)
              (1 * B₁ z + (z - z₀) * deriv B₁ z) z :=
            ((hasDerivAt_id z).sub_const z₀).mul (hB₁_diff z).hasDerivAt
          rw [← hB_prod] at hd1
          simpa using hd1.deriv
        have hd2B_calc : HasDerivAt (deriv B) (2 * deriv B₁ z₀) z₀ := by
          rw [hderivB_eq]
          have hd_dB₁ : DifferentiableAt ℂ (deriv B₁) z₀ :=
            (hB₁_diff.analyticAt z₀).deriv.differentiableAt
          have hd1 := (hB₁_diff z₀).hasDerivAt.fun_add
            (((hasDerivAt_id z₀).sub_const z₀).fun_mul hd_dB₁.hasDerivAt)
          convert hd1 using 1
          · rfl
          · have hid : id z₀ - z₀ = 0 := sub_self z₀
            rw [hid, zero_mul, add_zero]; ring
        have hdB₁_z₀ : HasDerivAt B₁ (b'' / 2) z₀ := by
          convert (hB₁_diff z₀).hasDerivAt using 1
          linear_combination -(1 / 2 : ℂ) * (hd2B_calc.unique hd2B)
        have hslope := hdB₁_z₀.tendsto_slope_zero
        have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t⁻¹ • (B₁ (z₀ + t) - B₁ z₀) ≠ 0 :=
          hslope.eventually_ne (div_ne_zero hb'' two_ne_zero)
        rw [eventually_nhdsWithin_iff] at hne ⊢
        obtain ⟨U, hU_sub, hU_open, h0U⟩ := eventually_nhds_iff.mp hne
        refine eventually_nhds_iff.mpr
          ⟨(fun z ↦ z - z₀) ⁻¹' U, fun z hz hzu ↦ ?_,
            hU_open.preimage (continuous_sub_right z₀), by simpa using h0U⟩
        have hz' := hU_sub (z - z₀) hz (sub_ne_zero.mpr hzu)
        rw [add_sub_cancel, show B₁ z₀ = 0 by simp [B₁], sub_zero, smul_eq_mul,
          mul_ne_zero_iff] at hz'
        rw [hB_prod]
        exact mul_ne_zero (sub_ne_zero.mpr hzu) hz'.2
    · exact nhdsWithin_le_nhds ((hB z₀).continuousAt.eventually_ne hBz₀)
  have hH1 : ∀ z, H (z + 1) = H z := by
    intro z
    have ht1 : Tendsto (fun w ↦ H (w + 1)) (𝓝[≠] z) (𝓝 (H (z + 1))) :=
      ((hH_diff (z + 1)).continuousAt.tendsto.comp
        ((continuous_id.add continuous_const).continuousAt.tendsto)).mono_left
        nhdsWithin_le_nhds
    have ht2 : Tendsto H (𝓝[≠] z) (𝓝 (H z)) :=
      (hH_diff z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ w in 𝓝[≠] z, H (w + 1) = H w := by
      filter_upwards [hB_ev_ne z] with w hw
      simp [H, hw, hA1, hB1]
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  have hHτ : ∀ z, H (z + τ) = H z := by
    intro z
    have ht1 : Tendsto (fun w ↦ H (w + τ)) (𝓝[≠] z) (𝓝 (H (z + τ))) :=
      ((hH_diff (z + τ)).continuousAt.tendsto.comp
        ((continuous_id.add continuous_const).continuousAt.tendsto)).mono_left
        nhdsWithin_le_nhds
    have ht2 : Tendsto H (𝓝[≠] z) (𝓝 (H z)) :=
      (hH_diff z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ w in 𝓝[≠] z, H (w + τ) = H w := by
      filter_upwards [hB_ev_ne z] with w hw
      have hwτ : M w * B w ≠ 0 := mul_ne_zero (hM_ne w) hw
      simp only [H, hw, hwτ, ↓reduceIte, hAτ, hBτ]
      exact mul_div_mul_left _ _ (hM_ne w)
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  have heq := elliptic_liouville hτ hH_diff hHτ hH1 u v
  simpa [H, hu, hv] using heq

/-- Derivative of `u ↦ (M u).det` when only row `k` varies with `u`. -/
lemma det_updateRow_hasDerivAt {n : ℕ} (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (k : Fin n)
    (hconst : ∀ i ≠ k, ∀ j, ∀ u, M u i j = M 0 i j)
    {u₀ : ℂ} (_hzero : ∀ j, M u₀ k j = 0)
    {d : Fin n → ℂ} (hd : ∀ j, HasDerivAt (fun u ↦ M u k j) (d j) u₀) :
    HasDerivAt (fun u ↦ (M u).det) ((M u₀).updateRow k d).det u₀ := by
  have hdet_eq (u : ℂ) : (M u).det = ∑ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j ∈ Finset.univ.erase (σ⁻¹ k), M 0 (σ j) j) *
        M u k (σ⁻¹ k) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ⁻¹ k))]
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ j ∈ Finset.univ.erase (σ.symm k), M u (σ j) j =
        ∏ j ∈ Finset.univ.erase (σ.symm k), M 0 (σ j) j := by
      refine Finset.prod_congr rfl fun j hj ↦ hconst (σ j) (fun h ↦ ?_) j u
      exact (Finset.ne_of_mem_erase hj) (σ.injective (h.trans (Equiv.apply_symm_apply σ k).symm))
    rw [hprod]; ring
  have hd_sum : HasDerivAt (fun u ↦ (M u).det)
      (∑ σ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j ∈ Finset.univ.erase (σ⁻¹ k), M 0 (σ j) j) *
          d (σ⁻¹ k)) u₀ := by
    rw [show (fun u ↦ (M u).det) = _ from funext hdet_eq]
    exact HasDerivAt.fun_sum fun σ _ ↦ (hd (σ⁻¹ k)).const_mul _
  convert hd_sum using 1
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ⁻¹ k))]
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Matrix.updateRow_self,
    Units.smul_def, zsmul_eq_mul]
  have hprod : ∏ j ∈ Finset.univ.erase (σ.symm k), ((M u₀).updateRow k d) (σ j) j =
      ∏ j ∈ Finset.univ.erase (σ.symm k), M 0 (σ j) j := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : σ j ≠ k := fun h ↦
      (Finset.ne_of_mem_erase hj) (σ.injective (h.trans (Equiv.apply_symm_apply σ k).symm))
    rw [Matrix.updateRow_ne hne, hconst (σ j) hne j u₀]
  rw [hprod]; ring

/-- Complex differentiability of `u ↦ (M u).det` when only row `k` varies with `u`. -/
lemma differentiable_det_updateRow {n : ℕ} (M : ℂ → Matrix (Fin n) (Fin n) ℂ) (k : Fin n)
    (hconst : ∀ i ≠ k, ∀ j, ∀ u, M u i j = M 0 i j)
    (hdiff : ∀ j, Differentiable ℂ fun u ↦ M u k j) :
    Differentiable ℂ fun u ↦ (M u).det := by
  intro u
  rw [show (fun v ↦ (M v).det) = fun v ↦ ∑ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j ∈ Finset.univ.erase (σ⁻¹ k), M 0 (σ j) j) *
        M v k (σ⁻¹ k) from funext fun v ↦ by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ⁻¹ k))]
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ j ∈ Finset.univ.erase (σ.symm k), M v (σ j) j =
        ∏ j ∈ Finset.univ.erase (σ.symm k), M 0 (σ j) j :=
      Finset.prod_congr rfl fun j hj ↦ hconst (σ j) (fun h ↦
        (Finset.ne_of_mem_erase hj) (σ.injective (h.trans (Equiv.apply_symm_apply σ k).symm))) j v
    rw [hprod]; ring]
  exact DifferentiableAt.fun_sum fun σ _ ↦ (hdiff (σ⁻¹ k) u).const_mul _

/-- Continuity of `x ↦ thetaQ q (f x)` on `s` when `f` is continuous and nonvanishing on `s`. -/
lemma continuousOn_thetaQ_comp {α : Type*} [TopologicalSpace α] {q : ℂ} (hq : ‖q‖ < 1)
    {s : Set α} {f : α → ℂ} (hf : ContinuousOn f s) (hf₀ : ∀ x ∈ s, f x ≠ 0) :
    ContinuousOn (fun x ↦ thetaQ q (f x)) s :=
  ((TauCeti.differentiableOn_qTheta hq).continuousOn).comp hf fun x hx ↦ hf₀ x hx

/-- Continuity on `t` of a finite sum of complex-valued functions. -/
lemma continuousOn_finset_sum_complex {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {t : Set α} (f : ι → α → ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity on `t` of a finite product of complex-valued functions. -/
lemma continuousOn_finset_prod_complex {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {t : Set α} (f : ι → α → ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `x ↦ (M x).det` from entrywise continuity. -/
lemma continuousOn_det_of_entries {n : ℕ} {s : Set (Fin n → ℂ)}
    {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContinuousOn (fun x ↦ M x i j) s) :
    ContinuousOn (fun x ↦ (M x).det) s := by
  simp_rw [Matrix.det_apply]
  exact continuousOn_finset_sum_complex Finset.univ _ fun σ _ ↦
    continuousOn_const.smul (continuousOn_finset_prod_complex Finset.univ _ fun j _ ↦ hM (σ j) j)

/-- Coordinate-by-coordinate induction from a base tuple `x₀` to any tuple `x` satisfying `P`. -/
lemma eq_of_eq_at_base_elliptic {n : ℕ} {β : Type*} {P : (Fin n → ℂ) → Prop}
    {F G : (Fin n → ℂ) → β} {x₀ : Fin n → ℂ} (_hx₀ : P x₀) (hbase : F x₀ = G x₀)
    (hupd : ∀ (x : Fin n → ℂ) (k : Fin n), P x → P (Function.update x k (x₀ k)))
    (hstep : ∀ (x : Fin n → ℂ) (k : Fin n), P x →
      F (Function.update x k (x₀ k)) = G (Function.update x k (x₀ k)) → F x = G x) :
    ∀ x : Fin n → ℂ, P x → F x = G x := by
  have hind : ∀ (m : ℕ) (x : Fin n → ℂ), P x →
      (∀ i : Fin n, m ≤ i.1 → x i = x₀ i) → F x = G x := by
    intro m
    induction m with
    | zero =>
      intro x _ h0
      have : x = x₀ := funext fun i ↦ h0 i (Nat.zero_le _)
      rw [this]; exact hbase
    | succ m ih =>
      intro x hx hm
      by_cases hmn : m < n
      · let k : Fin n := ⟨m, hmn⟩
        have hPx' : P (Function.update x k (x₀ k)) := hupd x k hx
        have hih := ih (Function.update x k (x₀ k)) hPx' fun i hi ↦ by
          by_cases hik : i = k
          · subst hik; simp
          · rw [Function.update_of_ne hik]
            exact hm i (by have : i.1 ≠ m := fun h ↦ hik (Fin.ext h); omega)
        exact hstep x k hx hih
      · exact ih x hx fun i hi ↦ hm i (by omega)
  intro x hx
  exact hind n x hx fun i hi ↦ absurd i.2 (by omega)

/-- Every open real perturbation interval `(0, r)` avoids any countable subset of `ℂ`. -/
lemma exists_mem_Ioo_not_mem_countable {r : ℝ} (hr : 0 < r) {S : Set ℂ}
    (hS : S.Countable) (z₀ : ℂ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) r, z₀ + (t : ℂ) ∉ S := by
  have hinj : Function.Injective (fun t : ℝ ↦ z₀ + (t : ℂ)) :=
    (add_right_injective z₀).comp Complex.ofReal_injective
  by_contra hall
  push Not at hall
  have hcnt : (Set.Ioo (0 : ℝ) r).Countable := (hS.preimage hinj).mono fun t ht ↦ hall t ht
  have h0 : MeasureTheory.volume (Set.Ioo (0 : ℝ) r) = 0 := hcnt.measure_zero _
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- Density extension of `F = G` from generic `q`-nonresonant tuples to `(ℂ \ {0})^n`. -/
lemma eq_of_eqOn_generic_ne_zero {n : ℕ} {q : ℂ} {C : Set ℂ} (hC : C.Countable)
    {F G : (Fin n → ℂ) → ℂ}
    (hF : ContinuousOn F {x : Fin n → ℂ | ∀ i, x i ≠ 0})
    (hG : ContinuousOn G {x : Fin n → ℂ | ∀ i, x i ≠ 0})
    (hgen : ∀ y : Fin n → ℂ, (∀ i, y i ≠ 0) →
      (∀ i j, i ≠ j → ∀ r : ℤ, y i / y j ≠ q ^ r) →
      (∀ i j, i ≠ j → ∀ r : ℤ, y i * y j ≠ q ^ r) →
      (∀ i, ∀ r : ℤ, y i ^ 2 ≠ q ^ r) →
      (∀ i, ∀ r : ℤ, y i ≠ q ^ r) →
      (∀ i, ∀ c ∈ C, ∀ r : ℤ, y i ≠ q ^ r * c) →
      (∀ i, ∀ c ∈ C, ∀ r : ℤ, y i ≠ q ^ r / c) →
      F y = G y)
    {x : Fin n → ℂ} (hx : ∀ i, x i ≠ 0) :
    F x = G x := by
  classical
  have hex_seq (m : ℕ) : ∃ y : Fin n → ℂ,
      (∀ i, dist (y i) (x i) < 1 / (m + 1 : ℝ)) ∧
      (∀ i, y i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ r : ℤ, y i / y j ≠ q ^ r) ∧
      (∀ i j, i ≠ j → ∀ r : ℤ, y i * y j ≠ q ^ r) ∧
      (∀ i, ∀ r : ℤ, y i ^ 2 ≠ q ^ r) ∧
      (∀ i, ∀ r : ℤ, y i ≠ q ^ r) ∧
      (∀ i, ∀ c ∈ C, ∀ r : ℤ, y i ≠ q ^ r * c) ∧
      (∀ i, ∀ c ∈ C, ∀ r : ℤ, y i ≠ q ^ r / c) := by
    have hstep : ∀ k : ℕ, k ≤ n → ∃ y : Fin n → ℂ,
        (∀ i : Fin n, i.1 < k → dist (y i) (x i) < 1 / (m + 1 : ℝ)) ∧
        (∀ i : Fin n, i.1 < k → y i ≠ 0) ∧
        (∀ i j : Fin n, i.1 < k → j.1 < k → i ≠ j → ∀ r : ℤ, y i / y j ≠ q ^ r) ∧
        (∀ i j : Fin n, i.1 < k → j.1 < k → i ≠ j → ∀ r : ℤ, y i * y j ≠ q ^ r) ∧
        (∀ i : Fin n, i.1 < k → ∀ r : ℤ, y i ^ 2 ≠ q ^ r) ∧
        (∀ i : Fin n, i.1 < k → ∀ r : ℤ, y i ≠ q ^ r) ∧
        (∀ i : Fin n, i.1 < k → ∀ c ∈ C, ∀ r : ℤ, y i ≠ q ^ r * c) ∧
        (∀ i : Fin n, i.1 < k → ∀ c ∈ C, ∀ r : ℤ, y i ≠ q ^ r / c) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨x, fun _ h ↦ absurd h (by omega), fun _ h ↦ absurd h (by omega),
          fun _ _ h ↦ absurd h (by omega), fun _ _ h ↦ absurd h (by omega),
          fun _ h ↦ absurd h (by omega), fun _ h ↦ absurd h (by omega),
          fun _ h ↦ absurd h (by omega), fun _ h ↦ absurd h (by omega)⟩
      | succ k ih =>
        intro hk
        obtain ⟨y, hdist, hy0, hdiv, hmul, hsq, hpow, hcmul, hcdiv⟩ := ih (by omega)
        let kFin : Fin n := ⟨k, hk⟩
        let Bad : Set ℂ :=
          ({0} : Set ℂ) ∪
          (⋃ r : ℤ, {q ^ r}) ∪
          (⋃ r : ℤ, {z : ℂ | z ^ 2 = q ^ r}) ∪
          (⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), ⋃ r : ℤ, {q ^ r * y i}) ∪
          (⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), ⋃ r : ℤ, {y i / q ^ r}) ∪
          (⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), ⋃ r : ℤ, {q ^ r / y i}) ∪
          (⋃ c ∈ C, ⋃ r : ℤ, {q ^ r * c}) ∪
          (⋃ c ∈ C, ⋃ r : ℤ, {q ^ r / c})
        have hBad_cnt : Bad.Countable := by
          refine ((((((((Set.countable_singleton 0).union
            (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
            (Set.countable_iUnion fun r ↦ ?_)).union
            ((Finset.countable_toSet _).biUnion fun _ _ ↦
              Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
            ((Finset.countable_toSet _).biUnion fun _ _ ↦
              Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
            ((Finset.countable_toSet _).biUnion fun _ _ ↦
              Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
            (hC.biUnion fun _ _ ↦
              Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
            (hC.biUnion fun _ _ ↦
              Set.countable_iUnion fun _ ↦ Set.countable_singleton _))
          have hsub : {z : ℂ | z ^ 2 = q ^ r} ⊆
              ((Polynomial.X ^ 2 - Polynomial.C (q ^ r)).roots.toFinset : Set ℂ) := by
            intro z hz
            simp only [Set.mem_ofPred_eq] at hz
            simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq,
              Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C]
            refine ⟨fun h0 ↦ ?_, sub_eq_zero.mpr hz⟩
            have hdeg := congrArg Polynomial.natDegree h0
            rw [Polynomial.natDegree_zero] at hdeg
            have hdeg2 :
                (Polynomial.X ^ 2 - Polynomial.C (q ^ r) : Polynomial ℂ).natDegree = 2 := by
              rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
              · simp
              · simp
            omega
          exact (Finset.countable_toSet _).mono hsub
        obtain ⟨t, ht, hnotBad⟩ := exists_mem_Ioo_not_mem_countable
          (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)) hBad_cnt (x kFin)
        let z : ℂ := x kFin + (t : ℂ)
        have hz0 : z ≠ 0 := fun h ↦
          hnotBad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
        have hz_pow : ∀ r : ℤ, z ≠ q ^ r := fun r h ↦
          hnotBad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨r, h⟩))))))))
        have hz_sq : ∀ r : ℤ, z ^ 2 ≠ q ^ r := fun r h ↦
          hnotBad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨r, h⟩)))))))
        have hz_mul_yi : ∀ i : Fin n, i.1 < k → ∀ r : ℤ, z ≠ q ^ r * y i := fun i hi r h ↦
          hnotBad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hi⟩) (Set.mem_iUnion.mpr ⟨r, h⟩)))))))
        have hz_div_yi : ∀ i : Fin n, i.1 < k → ∀ r : ℤ, z ≠ y i / q ^ r := fun i hi r h ↦
          hnotBad (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hi⟩) (Set.mem_iUnion.mpr ⟨r, h⟩))))))
        have hz_inv_yi : ∀ i : Fin n, i.1 < k → ∀ r : ℤ, z ≠ q ^ r / y i := fun i hi r h ↦
          hnotBad (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hi⟩) (Set.mem_iUnion.mpr ⟨r, h⟩)))))
        have hz_cmul : ∀ c ∈ C, ∀ r : ℤ, z ≠ q ^ r * c := fun c hc r h ↦
          hnotBad (Or.inl (Or.inr (Set.mem_biUnion hc (Set.mem_iUnion.mpr ⟨r, h⟩))))
        have hz_cdiv : ∀ c ∈ C, ∀ r : ℤ, z ≠ q ^ r / c := fun c hc r h ↦
          hnotBad (Or.inr (Set.mem_biUnion hc (Set.mem_iUnion.mpr ⟨r, h⟩)))
        refine ⟨Function.update y kFin z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hik : i = kFin
          · subst hik
            simp only [Function.update_self, z, dist_self_add_left, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos ht.1]
            exact ht.2
          · rw [Function.update_of_ne hik]
            exact hdist i (by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega)
        · intro i hi
          by_cases hik : i = kFin
          · subst hik; simpa using hz0
          · rw [Function.update_of_ne hik]
            exact hy0 i (by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega)
        · intro i j hi hj hij r hr
          by_cases hik : i = kFin
          · subst hik
            have hjk : j ≠ kFin := hij.symm
            have hj' : j.1 < k := by have : j.1 ≠ k := fun h ↦ hjk (Fin.ext h); omega
            simp only [Function.update_self, Function.update_of_ne hjk] at hr
            exact hz_mul_yi j hj' r ((div_eq_iff (hy0 j hj')).mp hr)
          · by_cases hjk : j = kFin
            · subst hjk
              have hi' : i.1 < k := by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega
              simp only [Function.update_self, Function.update_of_ne hik] at hr
              by_cases hqr : q ^ r = 0
              · rw [hqr, div_eq_zero_iff] at hr
                rcases hr with h0 | h0
                · exact hy0 i hi' h0
                · exact hz0 h0
              · have hr' : z = y i / q ^ r := by
                  rw [eq_div_iff hqr]
                  rw [div_eq_iff hz0] at hr
                  rw [hr, mul_comm]
                exact hz_div_yi i hi' r hr'
            · simp only [Function.update_of_ne hik, Function.update_of_ne hjk] at hr
              exact hdiv i j (by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega)
                (by have : j.1 ≠ k := fun h ↦ hjk (Fin.ext h); omega) hij r hr
        · intro i j hi hj hij r hr
          by_cases hik : i = kFin
          · subst hik
            have hjk : j ≠ kFin := hij.symm
            have hj' : j.1 < k := by have : j.1 ≠ k := fun h ↦ hjk (Fin.ext h); omega
            simp only [Function.update_self, Function.update_of_ne hjk] at hr
            exact hz_inv_yi j hj' r (eq_div_of_mul_eq (hy0 j hj') hr)
          · by_cases hjk : j = kFin
            · subst hjk
              have hi' : i.1 < k := by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega
              simp only [Function.update_self, Function.update_of_ne hik] at hr
              rw [mul_comm] at hr
              exact hz_inv_yi i hi' r (eq_div_of_mul_eq (hy0 i hi') hr)
            · simp only [Function.update_of_ne hik, Function.update_of_ne hjk] at hr
              exact hmul i j (by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega)
                (by have : j.1 ≠ k := fun h ↦ hjk (Fin.ext h); omega) hij r hr
        · intro i hi r hr
          by_cases hik : i = kFin
          · subst hik; simp only [Function.update_self] at hr; exact hz_sq r hr
          · simp only [Function.update_of_ne hik] at hr
            exact hsq i (by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega) r hr
        · intro i hi r hr
          by_cases hik : i = kFin
          · subst hik; simp only [Function.update_self] at hr; exact hz_pow r hr
          · simp only [Function.update_of_ne hik] at hr
            exact hpow i (by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega) r hr
        · intro i hi c hc r hr
          by_cases hik : i = kFin
          · subst hik; simp only [Function.update_self] at hr; exact hz_cmul c hc r hr
          · simp only [Function.update_of_ne hik] at hr
            exact hcmul i (by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega) c hc r hr
        · intro i hi c hc r hr
          by_cases hik : i = kFin
          · subst hik; simp only [Function.update_self] at hr; exact hz_cdiv c hc r hr
          · simp only [Function.update_of_ne hik] at hr
            exact hcdiv i (by have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega) c hc r hr
    obtain ⟨y, hdist, hy0, hdiv, hmul, hsq, hpow, hcmul, hcdiv⟩ := hstep n le_rfl
    exact ⟨y, fun i ↦ hdist i i.2, fun i ↦ hy0 i i.2,
      fun i j hij r ↦ hdiv i j i.2 j.2 hij r,
      fun i j hij r ↦ hmul i j i.2 j.2 hij r,
      fun i r ↦ hsq i i.2 r,
      fun i r ↦ hpow i i.2 r,
      fun i c hc r ↦ hcmul i i.2 c hc r,
      fun i c hc r ↦ hcdiv i i.2 c hc r⟩
  let y : ℕ → Fin n → ℂ := fun m ↦ Classical.choose (hex_seq m)
  have hy_spec (m : ℕ) := Classical.choose_spec (hex_seq m)
  have hy_tendsto : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ((hy_spec m).1 i).le) ?_
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [one_div] using h1
  have hF_lim : Tendsto (fun m ↦ F (y m)) atTop (𝓝 (F x)) :=
    (hF x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hy_tendsto (Filter.Eventually.of_forall fun m ↦ (hy_spec m).2.1))
  have hG_lim : Tendsto (fun m ↦ G (y m)) atTop (𝓝 (G x)) :=
    (hG x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hy_tendsto (Filter.Eventually.of_forall fun m ↦ (hy_spec m).2.1))
  have heq_m (m : ℕ) : F (y m) = G (y m) := by
    obtain ⟨_, hy0, hdiv, hmul, hsq, hpow, hcmul, hcdiv⟩ := hy_spec m
    exact hgen (y m) hy0 hdiv hmul hsq hpow hcmul hcdiv
  simp_rw [heq_m] at hF_lim
  exact tendsto_nhds_unique hF_lim hG_lim

/-- Coordinate-by-coordinate induction from `x₀` along a permutation `σ : Equiv.Perm (Fin n)`. -/
lemma eq_of_eq_at_base_elliptic_perm {n : ℕ} {β : Type*} (σ : Equiv.Perm (Fin n))
    {P : (Fin n → ℂ) → Prop} {F G : (Fin n → ℂ) → β} {x₀ : Fin n → ℂ}
    (hx₀ : P x₀) (hbase : F x₀ = G x₀)
    (hupd : ∀ (x : Fin n → ℂ) (k : Fin n), P x → P (Function.update x k (x₀ k)))
    (hstep : ∀ (x : Fin n → ℂ) (k : Fin n), P x →
      F (Function.update x k (x₀ k)) = G (Function.update x k (x₀ k)) → F x = G x) :
    ∀ x : Fin n → ℂ, P x → F x = G x := by
  let P' : (Fin n → ℂ) → Prop := fun y ↦ P (fun i ↦ y (σ⁻¹ i))
  let F' : (Fin n → ℂ) → β := fun y ↦ F (fun i ↦ y (σ⁻¹ i))
  let G' : (Fin n → ℂ) → β := fun y ↦ G (fun i ↦ y (σ⁻¹ i))
  let y₀ : Fin n → ℂ := fun j ↦ x₀ (σ j)
  have hy₀_eq : (fun i ↦ y₀ (σ⁻¹ i)) = x₀ := funext fun i ↦ by simp [y₀]
  have hupd_eq (y : Fin n → ℂ) (j : Fin n) :
      (fun i ↦ Function.update y j (y₀ j) (σ⁻¹ i)) =
        Function.update (fun i ↦ y (σ⁻¹ i)) (σ j) (x₀ (σ j)) := by
    ext i
    by_cases hij : i = σ j
    · subst hij; simp [y₀]
    · have h1 : σ⁻¹ i ≠ j := fun h ↦ hij (by
        have h' : σ (σ⁻¹ i) = σ j := congrArg σ h
        simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h')
      rw [Function.update_of_ne h1, Function.update_of_ne hij]
  have hmain := eq_of_eq_at_base_elliptic (P := P') (F := F') (G := G') (x₀ := y₀)
    (by simpa only [P', hy₀_eq] using hx₀)
    (by simpa only [F', G', hy₀_eq] using hbase)
    (fun y j hy ↦ by
      dsimp only [P'] at hy ⊢
      rw [hupd_eq]
      exact hupd _ (σ j) hy)
    (fun y j hy hbk ↦ by
      dsimp only [F', G'] at hbk ⊢
      rw [hupd_eq] at hbk
      exact hstep _ (σ j) hy hbk)
  intro x hx
  have hx' : P' (fun j ↦ x (σ j)) := by simpa [P'] using hx
  simpa [F', G'] using hmain (fun j ↦ x (σ j)) hx'

/-- Permuted coordinate-by-coordinate induction from `x₀` to `y` tracking whether each untouched
coordinate equals `y m` or `x₀ m` (with `(σ⁻¹ m).1 ≠ 0`). -/
lemma eq_of_eq_at_base_elliptic_perm_orig {n : ℕ} {β : Type*} (σ : Equiv.Perm (Fin n))
    {P : (Fin n → ℂ) → Prop} {F G : (Fin n → ℂ) → β} {x₀ y : Fin n → ℂ}
    (hy : P y) (hbase : F x₀ = G x₀)
    (hupd : ∀ (z : Fin n → ℂ) (k : Fin n), P z → P (Function.update z k (x₀ k)))
    (hstep : ∀ (z : Fin n → ℂ) (k : Fin n), P z →
      (∀ m ∈ Finset.univ.erase k, z m = y m ∨ ((σ⁻¹ m).1 ≠ 0 ∧ z m = x₀ m)) →
      F (Function.update z k (x₀ k)) = G (Function.update z k (x₀ k)) → F z = G z) :
    F y = G y := by
  let z_at : ℕ → Fin n → ℂ := fun r i ↦ if r ≤ (σ⁻¹ i).1 then x₀ i else y i
  have hz_zero : z_at 0 = x₀ := funext fun i ↦ by simp [z_at]
  have hz_n : z_at n = y := funext fun i ↦ by
    dsimp only [z_at]
    split_ifs with h
    · exact absurd h (not_le.mpr (σ⁻¹ i).2)
    · rfl
  have hz_upd (r : ℕ) (hr : r < n) :
      Function.update (z_at (r + 1)) (σ ⟨r, hr⟩) (x₀ (σ ⟨r, hr⟩)) = z_at r := by
    ext i
    by_cases hik : i = σ ⟨r, hr⟩
    · subst hik
      simp [z_at]
    · rw [Function.update_of_ne hik]
      have hne : (σ⁻¹ i).1 ≠ r := fun h ↦ hik (by
        have h' : σ (σ⁻¹ i) = σ ⟨r, hr⟩ := congrArg σ (Fin.ext h)
        simpa using h')
      dsimp only [z_at]
      split_ifs <;> first | rfl | omega
  have hP_at : ∀ d : ℕ, d ≤ n → P (z_at (n - d)) := by
    intro d
    induction d with
    | zero => intro _; simpa [hz_n] using hy
    | succ d ih =>
      intro hd
      have hr : n - (d + 1) < n := by omega
      have heq : n - d = (n - (d + 1)) + 1 := by omega
      rw [← hz_upd (n - (d + 1)) hr, ← heq]
      exact hupd _ _ (ih (by omega))
  have hFG : ∀ r : ℕ, r ≤ n → F (z_at r) = G (z_at r) := by
    intro r
    induction r with
    | zero => intro _; simpa [hz_zero] using hbase
    | succ r ih =>
      intro hr1
      have hr : r < n := by omega
      have hPz : P (z_at (r + 1)) := by
        have h := hP_at (n - (r + 1)) (by omega)
        rwa [Nat.sub_sub_self hr1] at h
      refine hstep (z_at (r + 1)) (σ ⟨r, hr⟩) hPz (fun m _ ↦ ?_) ?_
      · dsimp only [z_at]
        split_ifs with hle
        · exact Or.inr ⟨by omega, rfl⟩
        · exact Or.inl rfl
      · rw [hz_upd r hr]
        exact ih (by omega)
  simpa [hz_n] using hFG n le_rfl

/-- Complex differentiability of a finite product of entire functions. -/
lemma differentiable_finset_prod_complex {ι : Type*}
    (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun u ↦ ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have heq : (fun u ↦ ∏ i ∈ insert a s, f i u) = fun u ↦ f a u * ∏ i ∈ s, f i u := by
      ext u; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Paired theta product `∏_{m ∈ S} θ(e^{2π i u} / z_m; q) θ(e^{2π i u} z_m; q)`. -/
noncomputable def thetaPairProd {n : ℕ} (q : ℂ) (S : Finset (Fin n)) (z : Fin n → ℂ)
    (u : ℂ) : ℂ :=
  ∏ m ∈ S,
    thetaQ q (cexp (2 * π * I * u) / z m) * thetaQ q (cexp (2 * π * I * u) * z m)

/-- Definitional unfolding of `thetaPairProd`. -/
theorem thetaPairProd_def {n : ℕ} (q : ℂ) (S : Finset (Fin n)) (z : Fin n → ℂ) (u : ℂ) :
    thetaPairProd q S z u =
      ∏ m ∈ S,
        thetaQ q (cexp (2 * π * I * u) / z m) * thetaQ q (cexp (2 * π * I * u) * z m) := rfl

/-- Complex differentiability of `thetaPairProd q S z` when `z m ≠ 0` on `S`. -/
lemma differentiable_thetaPairProd {n : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (S : Finset (Fin n))
    {z : Fin n → ℂ} (hz : ∀ m ∈ S, z m ≠ 0) :
    Differentiable ℂ (thetaPairProd q S z) := by
  classical
  refine differentiable_finset_prod_complex S _ fun m hm ↦ ?_
  have h1 : (fun u ↦ thetaQ q (cexp (2 * π * I * u) / z m)) =
      fun u ↦ thetaQ q ((z m)⁻¹ * cexp (2 * π * I * u)) := by
    ext u; simp only [div_eq_mul_inv, mul_comm]
  have h2 : (fun u ↦ thetaQ q (cexp (2 * π * I * u) * z m)) =
      fun u ↦ thetaQ q (z m * cexp (2 * π * I * u)) := by
    ext u; ring_nf
  have hd1 : Differentiable ℂ (fun u ↦ thetaQ q (cexp (2 * π * I * u) / z m)) := by
    rw [h1]; exact differentiable_thetaQ_mul_exp hq (inv_ne_zero (hz m hm))
  have hd2 : Differentiable ℂ (fun u ↦ thetaQ q (cexp (2 * π * I * u) * z m)) := by
    rw [h2]; exact differentiable_thetaQ_mul_exp hq (hz m hm)
  exact hd1.mul hd2

/-- Periodicity of `thetaPairProd` under `u ↦ u + 1`. -/
lemma thetaPairProd_add_one {n : ℕ} (q : ℂ) (S : Finset (Fin n)) (z : Fin n → ℂ) (u : ℂ) :
    thetaPairProd q S z (u + 1) = thetaPairProd q S z u := by
  simp [thetaPairProd, exp_two_pi_I_add_one]

/-- Quasi-periodicity of `thetaPairProd` under `u ↦ u + τ`. -/
lemma thetaPairProd_add_tau {n : ℕ} {q τ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hqτ : cexp (2 * π * I * τ) = q) (S : Finset (Fin n)) {z : Fin n → ℂ}
    (hz : ∀ m ∈ S, z m ≠ 0) (u : ℂ) :
    thetaPairProd q S z (u + τ) =
      cexp (2 * π * I * u) ^ (-((2 * S.card : ℕ) : ℤ)) * thetaPairProd q S z u := by
  simp only [thetaPairProd, exp_two_pi_I_add_tau hqτ]
  have hfac (m : Fin n) (hm : m ∈ S) :
      thetaQ q (q * cexp (2 * π * I * u) / z m) * thetaQ q (q * cexp (2 * π * I * u) * z m) =
        (cexp (2 * π * I * u))⁻¹ ^ 2 *
          (thetaQ q (cexp (2 * π * I * u) / z m) * thetaQ q (cexp (2 * π * I * u) * z m)) := by
    have hzm := hz m hm
    have h1 : thetaQ q (q * cexp (2 * π * I * u) / z m) =
        (-(cexp (2 * π * I * u) / z m)⁻¹) * thetaQ q (cexp (2 * π * I * u) / z m) := by
      rw [show q * cexp (2 * π * I * u) / z m = q * (cexp (2 * π * I * u) / z m) by ring,
        thetaQ_def, TauCeti.qTheta_mul_left hq hq₀ (div_ne_zero (exp_ne_zero _) hzm),
        ← thetaQ_def]
    have h2 : thetaQ q (q * cexp (2 * π * I * u) * z m) =
        (-(cexp (2 * π * I * u) * z m)⁻¹) * thetaQ q (cexp (2 * π * I * u) * z m) := by
      rw [show q * cexp (2 * π * I * u) * z m = q * (cexp (2 * π * I * u) * z m) by ring,
        thetaQ_def, TauCeti.qTheta_mul_left hq hq₀ (mul_ne_zero (exp_ne_zero _) hzm),
        ← thetaQ_def]
    rw [h1, h2]
    field_simp [hzm, exp_ne_zero u]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul,
    zpow_neg, zpow_natCast, inv_pow, mul_comm 2 S.card]

/-- Simple-zero characterization and nonvanishing derivative of `thetaPairProd` on generic `z`. -/
lemma thetaPairProd_zero_props {n : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (S : Finset (Fin n)) {z : Fin n → ℂ} (hz : ∀ m ∈ S, z m ≠ 0)
    (hsq : ∀ m ∈ S, ∀ r : ℤ, z m ^ 2 ≠ q ^ r)
    (hrel : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ r : ℤ, z a / z b ≠ q ^ r ∧ z a * z b ≠ q ^ r)
    {u₀ : ℂ} (hP0 : thetaPairProd q S z u₀ = 0) :
    (∃ m₀ ∈ S, ∃ r : ℤ, cexp (2 * π * I * u₀) = q ^ r * z m₀ ∨
      cexp (2 * π * I * u₀) = q ^ r * (z m₀)⁻¹) ∧
    ∃ p' : ℂ, p' ≠ 0 ∧ HasDerivAt (thetaPairProd q S z) p' u₀ := by
  classical
  obtain ⟨m₀, hm₀, hm₀_zero⟩ := Finset.prod_eq_zero_iff.mp hP0
  let f : Fin n → ℂ → ℂ := fun m u ↦
    thetaQ q (cexp (2 * π * I * u) / z m) * thetaQ q (cexp (2 * π * I * u) * z m)
  have hf_diff (m : Fin n) (hm : m ∈ S) : Differentiable ℂ (f m) := by
    have h1 : (fun u ↦ thetaQ q (cexp (2 * π * I * u) / z m)) =
        fun u ↦ thetaQ q ((z m)⁻¹ * cexp (2 * π * I * u)) := by
      ext u; simp only [div_eq_mul_inv, mul_comm]
    have h2 : (fun u ↦ thetaQ q (cexp (2 * π * I * u) * z m)) =
        fun u ↦ thetaQ q (z m * cexp (2 * π * I * u)) := by
      ext u; ring_nf
    have hd1 : Differentiable ℂ (fun u ↦ thetaQ q (cexp (2 * π * I * u) / z m)) := by
      rw [h1]; exact differentiable_thetaQ_mul_exp hq (inv_ne_zero (hz m hm))
    have hd2 : Differentiable ℂ (fun u ↦ thetaQ q (cexp (2 * π * I * u) * z m)) := by
      rw [h2]; exact differentiable_thetaQ_mul_exp hq (hz m hm)
    exact hd1.mul hd2
  have hasDeriv_theta_div (c : ℂ) (hc : c ≠ 0) (r : ℤ)
      (hw : cexp (2 * π * I * u₀) = q ^ r * c) :
      ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun u ↦ thetaQ q (cexp (2 * π * I * u) / c)) d u₀ := by
    have hth_d := thetaQ_exp_hasDerivAt_of_eq hq hw
    have hshift_eq : (fun u ↦ thetaQ q (cexp (2 * π * I * u) / c)) = fun u ↦
        ((-(cexp (2 * π * I * u) / (q ^ r * c))) ^ (-r) * q ^ (-(r * (r - 1) / 2))) *
          thetaQ q (cexp (2 * π * I * u) / (q ^ r * c)) := by
      ext u
      have hu_arg : cexp (2 * π * I * u) / c =
          (cexp (2 * π * I * u) / (q ^ r * c)) * q ^ r := by
        field_simp [hc, zpow_ne_zero r hq₀]
      have h0 : cexp (2 * π * I * u) / (q ^ r * c) ≠ 0 :=
        div_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero r hq₀) hc)
      rw [hu_arg, thetaQ_shift hq hq₀ h0 r]
    have hd_pre : DifferentiableAt ℂ (fun u ↦
        (-(cexp (2 * π * I * u) / (q ^ r * c))) ^ (-r) * q ^ (-(r * (r - 1) / 2))) u₀ := by
      refine DifferentiableAt.mul_const ?_ _
      exact DifferentiableAt.zpow (by fun_prop) (Or.inl (neg_ne_zero.mpr
        (div_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero r hq₀) hc))))
    have hd_mul := hd_pre.hasDerivAt.mul hth_d
    have hth_z : thetaQ q (cexp (2 * π * I * u₀) / (q ^ r * c)) = 0 := by
      rw [hw, div_self (mul_ne_zero (zpow_ne_zero r hq₀) hc), thetaQ_one]
    rw [hth_z, mul_zero, zero_add] at hd_mul
    have hd_mul' : HasDerivAt (fun u ↦ thetaQ q (cexp (2 * π * I * u) / c))
        ((-(cexp (2 * π * I * u₀) / (q ^ r * c))) ^ (-r) * q ^ (-(r * (r - 1) / 2)) *
          (-(2 * π * I) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2)) u₀ :=
      hd_mul.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [Pi.mul_apply]; rw [congrFun hshift_eq u])
    refine ⟨_, mul_ne_zero (mul_ne_zero
      (zpow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero (exp_ne_zero _)
        (mul_ne_zero (zpow_ne_zero r hq₀) hc))))
      (zpow_ne_zero _ hq₀))
      (mul_ne_zero (neg_ne_zero.mpr (by simp [Real.pi_ne_zero, I_ne_zero]))
        (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq))), hd_mul'⟩
  rcases mul_eq_zero.mp hm₀_zero with hdiv0 | hmul0
  · obtain ⟨r, hr⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hdiv0
    have hw : cexp (2 * π * I * u₀) = q ^ r * z m₀ := (div_eq_iff (hz m₀ hm₀)).mp hr
    have hother_ne : ∀ m ∈ S.erase m₀, f m u₀ ≠ 0 := by
      intro m hm hf0
      have hmS := Finset.mem_of_mem_erase hm
      have hne : m ≠ m₀ := Finset.ne_of_mem_erase hm
      rcases mul_eq_zero.mp hf0 with h1 | h2
      · obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h1
        rw [hw, div_eq_iff (hz m hmS)] at hl
        have hdiv : z m₀ / z m = q ^ (l - r) := by
          rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (zpow_ne_zero r hq₀)
          have h3 := congrArg (· * z m) hl
          field_simp [hz m hmS, zpow_ne_zero r hq₀] at h3 ⊢
          linear_combination h3
        exact (hrel m₀ hm₀ m hmS hne.symm (l - r)).1 hdiv
      · obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h2
        rw [hw] at hl
        have hmul : z m₀ * z m = q ^ (l - r) := by
          rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (zpow_ne_zero r hq₀)
          field_simp [zpow_ne_zero r hq₀]
          linear_combination hl
        exact (hrel m₀ hm₀ m hmS hne.symm (l - r)).2 hmul
    have hsecond_ne : thetaQ q (cexp (2 * π * I * u₀) * z m₀) ≠ 0 := by
      intro h2
      obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h2
      rw [hw] at hl
      have hsq_eq : z m₀ ^ 2 = q ^ (l - r) := by
        rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (zpow_ne_zero r hq₀)
        field_simp [zpow_ne_zero r hq₀]
        linear_combination hl
      exact hsq m₀ hm₀ (l - r) hsq_eq
    obtain ⟨d₁, hd₁_ne, hd₁⟩ := hasDeriv_theta_div (z m₀) (hz m₀ hm₀) r hw
    have hd_fm0 : HasDerivAt (f m₀) (d₁ * thetaQ q (cexp (2 * π * I * u₀) * z m₀)) u₀ := by
      have hd2 : HasDerivAt (fun u ↦ thetaQ q (cexp (2 * π * I * u) * z m₀))
          (deriv (fun u ↦ thetaQ q (cexp (2 * π * I * u) * z m₀)) u₀) u₀ := by
        have h1 : (fun u ↦ thetaQ q (cexp (2 * π * I * u) * z m₀)) =
            fun u ↦ thetaQ q (z m₀ * cexp (2 * π * I * u)) := by ext u; ring_nf
        rw [h1]; exact (differentiable_thetaQ_mul_exp hq (hz m₀ hm₀) u₀).hasDerivAt
      have hmul := hd₁.mul hd2
      rw [hdiv0, zero_mul, add_zero] at hmul
      exact hmul
    have hdP : HasDerivAt (thetaPairProd q S z)
        ((d₁ * thetaQ q (cexp (2 * π * I * u₀) * z m₀)) * ∏ m ∈ S.erase m₀, f m u₀) u₀ := by
      have hsplit : thetaPairProd q S z = fun u ↦ f m₀ u * ∏ m ∈ S.erase m₀, f m u := by
        ext u; dsimp only [thetaPairProd, f]; rw [← Finset.mul_prod_erase _ _ hm₀]
      rw [hsplit]
      have hd_rest : HasDerivAt (fun u ↦ ∏ m ∈ S.erase m₀, f m u)
          (deriv (fun u ↦ ∏ m ∈ S.erase m₀, f m u) u₀) u₀ :=
        ((differentiable_finset_prod_complex (S.erase m₀) f
          fun m hm ↦ hf_diff m (Finset.mem_of_mem_erase hm)) u₀).hasDerivAt
      have hm := hd_fm0.mul hd_rest
      have hfm0_z : f m₀ u₀ = 0 := hm₀_zero
      rw [hfm0_z, zero_mul, add_zero] at hm
      exact hm
    exact ⟨⟨m₀, hm₀, r, Or.inl hw⟩, _,
      mul_ne_zero (mul_ne_zero hd₁_ne hsecond_ne) (Finset.prod_ne_zero_iff.mpr hother_ne), hdP⟩
  · obtain ⟨r, hr⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hmul0
    have hw : cexp (2 * π * I * u₀) = q ^ r * (z m₀)⁻¹ := by
      apply mul_left_cancel₀ (hz m₀ hm₀)
      field_simp [hz m₀ hm₀]; linear_combination hr
    have hother_ne : ∀ m ∈ S.erase m₀, f m u₀ ≠ 0 := by
      intro m hm hf0
      have hmS := Finset.mem_of_mem_erase hm
      have hne : m ≠ m₀ := Finset.ne_of_mem_erase hm
      rcases mul_eq_zero.mp hf0 with h1 | h2
      · obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h1
        rw [hw, div_eq_iff (hz m hmS)] at hl
        have hmul : z m * z m₀ = q ^ (r - l) := by
          rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero l hq₀) (hz m₀ hm₀))
          have h3 := congrArg (· * (z m₀ * z m ^ 0)) hl
          field_simp [hz m₀ hm₀, zpow_ne_zero l hq₀] at h3 ⊢
          linear_combination -h3
        exact (hrel m hmS m₀ hm₀ hne (r - l)).2 hmul
      · obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h2
        rw [hw] at hl
        have hdiv : z m / z m₀ = q ^ (l - r) := by
          rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero r hq₀) (hz m₀ hm₀))
          have h3 := congrArg (· * z m₀) hl
          field_simp [hz m₀ hm₀, zpow_ne_zero r hq₀] at h3 ⊢
          linear_combination h3
        exact (hrel m hmS m₀ hm₀ hne (l - r)).1 hdiv
    have hfirst_ne : thetaQ q (cexp (2 * π * I * u₀) / z m₀) ≠ 0 := by
      intro h1
      obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h1
      rw [hw, div_eq_iff (hz m₀ hm₀)] at hl
      have hsq_eq : z m₀ ^ 2 = q ^ (r - l) := by
        rw [zpow_sub₀ hq₀]
        apply mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero l hq₀) (pow_ne_zero 2 (hz m₀ hm₀)))
        have h3 := congrArg (· * z m₀) hl
        field_simp [hz m₀ hm₀, zpow_ne_zero l hq₀] at h3 ⊢
        linear_combination -h3
      exact hsq m₀ hm₀ (r - l) hsq_eq
    have hrew : (fun u ↦ thetaQ q (cexp (2 * π * I * u) * z m₀)) =
        fun u ↦ thetaQ q (cexp (2 * π * I * u) / (z m₀)⁻¹) := by ext u; simp [div_eq_mul_inv]
    obtain ⟨d₂, hd₂_ne, hd₂⟩ :=
      hasDeriv_theta_div (z m₀)⁻¹ (inv_ne_zero (hz m₀ hm₀)) r hw
    rw [← hrew] at hd₂
    have hd_fm0 : HasDerivAt (f m₀) (thetaQ q (cexp (2 * π * I * u₀) / z m₀) * d₂) u₀ := by
      have hd1 : HasDerivAt (fun u ↦ thetaQ q (cexp (2 * π * I * u) / z m₀))
          (deriv (fun u ↦ thetaQ q (cexp (2 * π * I * u) / z m₀)) u₀) u₀ := by
        have h1 : (fun u ↦ thetaQ q (cexp (2 * π * I * u) / z m₀)) =
            fun u ↦ thetaQ q ((z m₀)⁻¹ * cexp (2 * π * I * u)) := by
          ext u; simp only [div_eq_mul_inv, mul_comm]
        rw [h1]; exact (differentiable_thetaQ_mul_exp hq (inv_ne_zero (hz m₀ hm₀)) u₀).hasDerivAt
      have hmul := hd1.mul hd₂
      rw [hmul0, mul_zero, zero_add] at hmul
      exact hmul
    have hdP : HasDerivAt (thetaPairProd q S z)
        ((thetaQ q (cexp (2 * π * I * u₀) / z m₀) * d₂) * ∏ m ∈ S.erase m₀, f m u₀) u₀ := by
      have hsplit : thetaPairProd q S z = fun u ↦ f m₀ u * ∏ m ∈ S.erase m₀, f m u := by
        ext u; dsimp only [thetaPairProd, f]; rw [← Finset.mul_prod_erase _ _ hm₀]
      rw [hsplit]
      have hd_rest : HasDerivAt (fun u ↦ ∏ m ∈ S.erase m₀, f m u)
          (deriv (fun u ↦ ∏ m ∈ S.erase m₀, f m u) u₀) u₀ :=
        ((differentiable_finset_prod_complex (S.erase m₀) f
          fun m hm ↦ hf_diff m (Finset.mem_of_mem_erase hm)) u₀).hasDerivAt
      have hm := hd_fm0.mul hd_rest
      have hfm0_z : f m₀ u₀ = 0 := hm₀_zero
      rw [hfm0_z, zero_mul, add_zero] at hm
      exact hm
    exact ⟨⟨m₀, hm₀, r, Or.inr hw⟩, _,
      mul_ne_zero (mul_ne_zero hfirst_ne hd₂_ne) (Finset.prod_ne_zero_iff.mpr hother_ne), hdP⟩

end Papers.arxiv_2603_12438
