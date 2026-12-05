module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, William
   Artiles Roqueta, "Optimal Polynomial Stabilization of the Linearized Periodic
   Whitham--Boussinesq System", arXiv:2608.25226v1, https://arxiv.org/abs/2608.25226. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.25226/README.md.
-/

public import PaperLib.Analysis.Semigroups.BorichevTomilov
public import PaperLib.Analysis.Semigroups.GearhartPruss
public import Papers.arxiv_2608_25226.QuasimodeEstimates
public import Papers.arxiv_2608_25226.ResolventUpperBound
public import Papers.arxiv_2608_25226.SpectralDamped

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic

/-!
# Failure of Exponential Stability and Optimal Polynomial Stabilization

This module establishes the main stabilization theorems for the damped linearized periodic
Whitham--Boussinesq system on `ℝ / (2πℤ)` with dispersion parameter `β > 0` and smooth real
nonnegative damping profiles `a, b ∈ C^∞(𝕋; ℝ)`, under standard Lean axioms.

## Main results

* `resolvent_not_uniformly_bounded`: under genuine localization of `a`, the imaginary-axis
  resolvent satisfies the linear lower bound `‖(i ω_N I - 𝒜_d)⁻¹‖ ≥ c_β ω_N` and is unbounded on
  `i ℝ`.
* `not_isUniformlyExponentiallyStable_damped`: failure of uniform exponential stability under
  genuine localization via the Gearhart--Prüss--Huang theorem.
* `resolvent_polynomial_exponent_sharp`: sharpness of the linear resolvent growth exponent `1`
  along the imaginary axis under genuine localization.
* `isPolynomiallyStableOfOrder_one_damped`: polynomial stability of order `1` of the damped
  contraction semigroup via the Borichev--Tomilov theorem.
* `main_polynomial_stabilization`: explicit `t⁻¹` semigroup/state decay bounds and `t⁻²` energy
  decay bound for classical data in `D(𝒜_d)`.
* `main_polynomial_stabilization_optimal`: optimality of the `t⁻¹` semigroup rate and `t⁻²`
  energy rate in the polynomial scale under genuine localization.
* `main_theorem_joint_witness`: joint satisfiability of all standing and genuine-localization
  hypotheses.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25226

open Complex Filter TauCeti TauCeti.Semigroups Topology
open scoped ContDiff InnerProductSpace TauCeti.CircleSobolev

/-! ### 1. Resolvent lower bound and failure of exponential stability -/

private theorem norm_comp_neg_resolvent_zero_eq {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    {t : ℝ} (ht : 0 ≤ t) :
    let S := (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup
    let hS := dampedSemigroup_isComplexLinear hβ ha hb
    let A_d := dampedOp hβ a b
    ‖(S.complexLinearOperator hS ⟨t, ht⟩).comp (-(A_d.resolvent 0))‖ =
      ‖S.realOperator t ∘L (A_d.resolvent 0).restrictScalars ℝ‖ := by
  intro S hS A_d
  have hcomp :
      ((S.complexLinearOperator hS ⟨t, ht⟩).comp (-(A_d.resolvent 0))).restrictScalars ℝ =
        -(S.realOperator t ∘L (A_d.resolvent 0).restrictScalars ℝ) := by
    refine ContinuousLinearMap.ext fun Z ↦ ?_
    have hreal : S.realOperator t = S ⟨t, ht⟩ := S.realOperator_coe ⟨t, ht⟩
    have hcl : S.complexLinearOperator hS ⟨t, ht⟩ (-(A_d.resolvent 0 Z)) =
        S ⟨t, ht⟩ (-(A_d.resolvent 0 Z)) :=
      S.complexLinearOperator_apply hS ⟨t, ht⟩ (-(A_d.resolvent 0 Z))
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
      neg_apply, hcl, hreal, map_neg]
  calc
    ‖(S.complexLinearOperator hS ⟨t, ht⟩).comp (-(A_d.resolvent 0))‖
      = ‖((S.complexLinearOperator hS ⟨t, ht⟩).comp (-(A_d.resolvent 0))).restrictScalars ℝ‖ :=
        (ContinuousLinearMap.norm_restrictScalars _).symm
    _ = ‖-(S.realOperator t ∘L (A_d.resolvent 0).restrictScalars ℝ)‖ := by rw [hcomp]
    _ = ‖S.realOperator t ∘L (A_d.resolvent 0).restrictScalars ℝ‖ := norm_neg _

private theorem neg_resolvent_zero_apply_dampedOp {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (h0 : (0 : ℂ) ∈ (dampedOp hβ a b).resolventSet)
    (Z₀ : (dampedOp hβ a b).domain) :
    (-(dampedOp hβ a b).resolvent 0) (dampedOp hβ a b Z₀) = (Z₀ : EnergySpace β hβ) := by
  have h := LinearPMap.resolvent_smul_sub_apply h0 Z₀
  simp only [zero_smul, zero_sub, map_neg] at h
  simpa using h

private theorem norm_dampedOp_le_dampedGraphNorm {β : ℝ} (hβ : 0 < β)
    (a b : AddCircle (2 * Real.pi) → ℝ) (Z₀ : (dampedOp hβ a b).domain) :
    ‖dampedOp hβ a b Z₀‖ ≤ dampedGraphNorm hβ a b Z₀ := by
  rw [dampedGraphNorm_def]
  have hsq : ‖dampedOp hβ a b Z₀‖ ^ 2 ≤
      ‖(Z₀ : EnergySpace β hβ)‖ ^ 2 + ‖dampedOp hβ a b Z₀‖ ^ 2 :=
    le_add_of_nonneg_left (sq_nonneg _)
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)

/-- Under genuine localization of `a` (an open set `O` with `closure O ⊆ (tsupport a)ᶜ`), the
resolvent of `𝒜_d` along the imaginary frequencies `i ω_N` grows at least like `c √N` and
`c_β ω_N`, and is therefore unbounded on the imaginary axis `i ℝ`. -/
theorem resolvent_not_uniformly_bounded {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0)
    {O : Set (AddCircle (2 * Real.pi))} (hO_open : IsOpen O) (hO_ne : O.Nonempty)
    (hO_sub : closure O ⊆ (tsupport a)ᶜ) :
    (∃ c > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * √(N : ℝ) ≤
        ‖(dampedOp hβ a b).resolvent (Complex.I * (omega β (N : ℤ) : ℂ))‖) ∧
    (∃ c_β > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c_β * omega β (N : ℤ) ≤
        ‖(dampedOp hβ a b).resolvent (Complex.I * (omega β (N : ℤ) : ℂ))‖) ∧
    (¬ BddAbove (Set.range fun τ : ℝ ↦
      ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖)) ∧
    (⨆ τ : ℝ, ENNReal.ofReal ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖ = ⊤) := by
  obtain ⟨χ, hχ, _, ⟨x₀, _, hx₀_pos⟩, hχ_supp⟩ := exists_smooth_bump_on_open hO_open hO_ne
  have hχne : ∃ x, χ x ≠ 0 := ⟨x₀, hx₀_pos.ne'⟩
  have hdisj : ∀ x, a x * χ x = 0 := fun x ↦ by
    by_cases hx : χ x = 0
    · simp [hx]
    · have hx_in : x ∈ tsupport χ := subset_tsupport χ (Function.mem_support.mpr hx)
      have hx_not_a : x ∉ tsupport a := hO_sub (subset_closure (hχ_supp hx_in))
      have ha_zero : a x = 0 := by
        by_contra ha_ne
        exact hx_not_a (subset_tsupport a (Function.mem_support.mpr ha_ne))
      simp [ha_zero]
  obtain ⟨c₀, hc₀, _, _, N₁, hnorm⟩ := quasimode_normalization hβ hχ hχne
  obtain ⟨C_err, hC_err, N₂, herr⟩ := damped_quasimode_error hβ ha hb hχ hdisj
  have himag := imag_mem_resolventSet_dampedOp hβ ha hb ha0 hb0 hane hbne
  have hsqrt_lb : ∃ c > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * √(N : ℝ) ≤
        ‖(dampedOp hβ a b).resolvent (Complex.I * (omega β (N : ℤ) : ℂ))‖ := by
    refine ⟨c₀ / C_err, div_pos hc₀ hC_err, max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
    set lam : ℂ := Complex.I * (omega β (N : ℤ) : ℂ)
    have hlam : lam ∈ (dampedOp hβ a b).resolventSet := by
      have hmem := himag (omega β (N : ℤ))
      rwa [mul_comm] at hmem
    set ZN : (dampedOp hβ a b).domain :=
      ⟨quasimode hβ hχ N, (dampedOp_domain hβ a b).symm ▸ quasimode_mem_domain hβ hχ N⟩
    have hinv := LinearPMap.resolvent_smul_sub_apply hlam ZN
    have hle1 : ‖(ZN : EnergySpace β hβ)‖ ≤
        ‖(dampedOp hβ a b).resolvent lam‖ *
          ‖lam • (ZN : EnergySpace β hβ) - dampedOp hβ a b ZN‖ := by
      calc
        ‖(ZN : EnergySpace β hβ)‖
          = ‖(dampedOp hβ a b).resolvent lam
              (lam • (ZN : EnergySpace β hβ) - dampedOp hβ a b ZN)‖ := by rw [hinv]
        _ ≤ ‖(dampedOp hβ a b).resolvent lam‖ *
              ‖lam • (ZN : EnergySpace β hβ) - dampedOp hβ a b ZN‖ :=
            ContinuousLinearMap.le_opNorm _ _
    have hle2 : c₀ ≤ ‖(dampedOp hβ a b).resolvent lam‖ * (C_err / √(N : ℝ)) :=
      (hnorm N hN1).1.trans
        (hle1.trans (mul_le_mul_of_nonneg_left (herr N hN2) (norm_nonneg _)))
    have hmul : c₀ * √(N : ℝ) ≤ ‖(dampedOp hβ a b).resolvent lam‖ * C_err := by
      have h := mul_le_mul_of_nonneg_right hle2 hsqrt_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hsqrt_pos.ne'] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hC_err]
    linarith
  obtain ⟨c, hc, N_sq, hsq_bound⟩ := hsqrt_lb
  have homega_lb : ∃ c_β > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c_β * omega β (N : ℤ) ≤
        ‖(dampedOp hβ a b).resolvent (Complex.I * (omega β (N : ℤ) : ℂ))‖ := by
    have htend := tendsto_omega_nat_div_sqrt hβ
    have hev : ∀ᶠ N : ℕ in atTop,
        omega β (N : ℤ) / (β ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ)) < 2 :=
      htend.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    rw [eventually_atTop] at hev
    obtain ⟨N_as, hN_as⟩ := hev
    refine ⟨c / (2 * β ^ (-(1 / 2 : ℝ))),
      div_pos hc (mul_pos two_pos (Real.rpow_pos_of_pos hβ _)),
      max (max N_sq N_as) 1, fun N hN ↦ ?_⟩
    have hNsq : N_sq ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hNas : N_as ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hden_pos : 0 < β ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hβ _) (Real.rpow_pos_of_pos hNpos _)
    have homega_le : omega β (N : ℤ) ≤ 2 * β ^ (-(1 / 2 : ℝ)) * √(N : ℝ) := by
      have hlt := (div_lt_iff₀ hden_pos).mp (hN_as N hNas)
      rw [Real.sqrt_eq_rpow]
      linarith
    have h1 : (c / (2 * β ^ (-(1 / 2 : ℝ)))) * omega β (N : ℤ) ≤ c * √(N : ℝ) := by
      have hpos : 0 < 2 * β ^ (-(1 / 2 : ℝ)) := mul_pos two_pos (Real.rpow_pos_of_pos hβ _)
      calc
        (c / (2 * β ^ (-(1 / 2 : ℝ)))) * omega β (N : ℤ)
          ≤ (c / (2 * β ^ (-(1 / 2 : ℝ)))) * ((2 * β ^ (-(1 / 2 : ℝ))) * √(N : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hc.le hpos.le)
              linarith
        _ = c * √(N : ℝ) := by field_simp [hpos.ne']
    exact h1.trans (hsq_bound N hNsq)
  obtain ⟨c_β, hc_β, N_om, hom_bound⟩ := homega_lb
  have hnot_bdd : ¬ BddAbove (Set.range fun τ : ℝ ↦
      ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖) := by
    rintro ⟨M, hM⟩
    have htend := tendsto_omega_nat_atTop hβ
    have hev : ∀ᶠ N : ℕ in atTop, (max M 0 + 1) / c_β < omega β (N : ℤ) :=
      htend.eventually (eventually_gt_atTop _)
    rw [eventually_atTop] at hev
    obtain ⟨N_hi, hN_hi⟩ := hev
    set N := max N_om N_hi
    have h1 : c_β * omega β (N : ℤ) ≤
        ‖(dampedOp hβ a b).resolvent (((omega β (N : ℤ) : ℝ) : ℂ) * Complex.I)‖ := by
      rw [mul_comm ((omega β (N : ℤ) : ℝ) : ℂ) Complex.I]
      exact hom_bound N (le_max_left _ _)
    have h2 : ‖(dampedOp hβ a b).resolvent (((omega β (N : ℤ) : ℝ) : ℂ) * Complex.I)‖ ≤ M :=
      hM ⟨omega β (N : ℤ), rfl⟩
    have h3 : max M 0 + 1 < c_β * omega β (N : ℤ) := by
      have h := (div_lt_iff₀ hc_β).mp (hN_hi N (le_max_right _ _))
      linarith
    linarith [le_max_left M 0]
  have hsup_top :
      ⨆ τ : ℝ, ENNReal.ofReal ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖ = ⊤ := by
    rw [iSup_eq_top]
    intro b_enn hb_lt
    by_contra hnot
    push Not at hnot
    have hbdd : BddAbove (Set.range fun τ : ℝ ↦
        ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖) := by
      refine ⟨b_enn.toReal, ?_⟩
      rintro _ ⟨τ, rfl⟩
      have hle : ENNReal.ofReal ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖ ≤ b_enn :=
        hnot τ
      have hle' := ENNReal.toReal_mono hb_lt.ne hle
      rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at hle'
    exact hnot_bdd hbdd
  exact ⟨⟨c, hc, N_sq, hsq_bound⟩, ⟨c_β, hc_β, N_om, hom_bound⟩, hnot_bdd, hsup_top⟩

/-- Under genuine localization of `a`, the damped Whitham--Boussinesq contraction semigroup is not
uniformly exponentially stable, by the Gearhart--Prüss--Huang theorem. -/
theorem not_isUniformlyExponentiallyStable_damped {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0)
    {O : Set (AddCircle (2 * Real.pi))} (hO_open : IsOpen O) (hO_ne : O.Nonempty)
    (hO_sub : closure O ⊆ (tsupport a)ᶜ) :
    ¬ (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  intro hstab
  let S := (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup
  have hS := dampedSemigroup_isComplexLinear hβ ha hb
  have hbdd :=
    (S.isUniformlyExponentiallyStable_iff_resolvent_bddAbove_imag hS
      (dampedSemigroup_hasGrowthBound_zero_one hβ ha hb)).mp hstab
  rw [dampedSemigroup_complexGenerator hβ ha hb] at hbdd
  exact (resolvent_not_uniformly_bounded hβ ha hb ha0 hb0 hane hbne hO_open hO_ne hO_sub).2.2.1
    hbdd.2

/-! ### 2. Sharpness of the polynomial resolvent exponent -/

/-- Under genuine localization of `a`, the linear resolvent growth exponent `1` along `i ℝ` is
sharp: `‖(i τ I - 𝒜_d)⁻¹‖ ≤ C |τ|` for large `|τ|`, `‖(i ω_N I - 𝒜_d)⁻¹‖ ≥ c ω_N` for large `N`,
and no bound `O(|τ|^α)` holds for any `α < 1`. -/
theorem resolvent_polynomial_exponent_sharp {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0)
    {O : Set (AddCircle (2 * Real.pi))} (hO_open : IsOpen O) (hO_ne : O.Nonempty)
    (hO_sub : closure O ⊆ (tsupport a)ᶜ) :
    (∃ C > 0, ∃ τ₀ > 0, ∀ τ : ℝ, τ₀ ≤ |τ| →
      ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖ ≤ C * |τ|) ∧
    (∃ c > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * omega β (N : ℤ) ≤
        ‖(dampedOp hβ a b).resolvent (Complex.I * (omega β (N : ℤ) : ℂ))‖) ∧
    (∀ α : ℝ, α < 1 → ¬ ∃ C > 0, ∃ τ₀ > 0, ∀ τ : ℝ, τ₀ ≤ |τ| →
      ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖ ≤ C * |τ| ^ α) := by
  obtain ⟨C_up, hC_up, τ_up, hτ_up, hup⟩ := linear_resolvent_upper_bound hβ ha hane hb
  obtain ⟨_, ⟨c_β, hc_β, N_om, hom⟩, _, _⟩ :=
    resolvent_not_uniformly_bounded hβ ha hb ha0 hb0 hane hbne hO_open hO_ne hO_sub
  refine ⟨⟨C_up, hC_up, τ_up, hτ_up, fun τ hτ ↦ (hup τ hτ).2⟩,
    ⟨c_β, hc_β, N_om, hom⟩, fun α hα ⟨C, hC, τ₀, hτ₀, hbound⟩ ↦ ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have htend_om := tendsto_omega_nat_atTop hβ
  have htend_pow : Tendsto (fun N : ℕ ↦ omega β (N : ℤ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop h1α).comp htend_om
  have hev1 : ∀ᶠ N : ℕ in atTop, max τ₀ 1 < omega β (N : ℤ) :=
    htend_om.eventually (eventually_gt_atTop _)
  have hev2 : ∀ᶠ N : ℕ in atTop, C / c_β < omega β (N : ℤ) ^ (1 - α) :=
    htend_pow.eventually (eventually_gt_atTop _)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev2
  set N := max (max N_om N₁) N₂
  have hN_om : N_om ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_1 : N₁ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_2 : N₂ ≤ N := le_max_right _ _
  have hom_gt : max τ₀ 1 < omega β (N : ℤ) := hN₁ N hN_1
  have hom_pos : 0 < omega β (N : ℤ) :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hom_gt.le)
  have hτ_le : τ₀ ≤ |omega β (N : ℤ)| := by
    rw [abs_of_pos hom_pos]
    exact le_trans (le_max_left _ _) hom_gt.le
  have hlo : c_β * omega β (N : ℤ) ≤
      ‖(dampedOp hβ a b).resolvent (((omega β (N : ℤ) : ℝ) : ℂ) * Complex.I)‖ := by
    rw [mul_comm ((omega β (N : ℤ) : ℝ) : ℂ) Complex.I]
    exact hom N hN_om
  have hhi : ‖(dampedOp hβ a b).resolvent (((omega β (N : ℤ) : ℝ) : ℂ) * Complex.I)‖ ≤
      C * omega β (N : ℤ) ^ α := by
    have hbnd := hbound (omega β (N : ℤ)) hτ_le
    rwa [abs_of_pos hom_pos] at hbnd
  have hcomb : c_β * omega β (N : ℤ) ≤ C * omega β (N : ℤ) ^ α := hlo.trans hhi
  have hpow_pos : 0 < omega β (N : ℤ) ^ α := Real.rpow_pos_of_pos hom_pos α
  have hcomb' : c_β * omega β (N : ℤ) ^ (1 - α) * omega β (N : ℤ) ^ α ≤
      C * omega β (N : ℤ) ^ α := by
    rwa [mul_assoc, ← Real.rpow_add hom_pos, sub_add_cancel, Real.rpow_one]
  have hcancel : c_β * omega β (N : ℤ) ^ (1 - α) ≤ C :=
    le_of_mul_le_mul_right hcomb' hpow_pos
  have hgt : C < c_β * omega β (N : ℤ) ^ (1 - α) := by
    have h := (div_lt_iff₀ hc_β).mp (hN₂ N hN_2)
    linarith
  linarith

/-! ### 3. Optimal polynomial stabilization via Borichev--Tomilov -/

/-- The damped Whitham--Boussinesq contraction semigroup is polynomially stable of order `1`, by
the Borichev--Tomilov theorem combined with `i ℝ ⊆ ρ(𝒜_d)` and the linear resolvent upper bound. -/
theorem isPolynomiallyStableOfOrder_one_damped {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0) :
    (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder 1 := by
  let S := (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup
  have hS := dampedSemigroup_isComplexLinear hβ ha hb
  rw [S.isPolynomiallyStableOfOrder_iff_resolvent_poly_imag hS
    (dampedSemigroup_hasGrowthBound_zero_one hβ ha hb) zero_lt_one]
  rw [dampedSemigroup_complexGenerator hβ ha hb]
  have himag := imag_mem_resolventSet_dampedOp hβ ha hb ha0 hb0 hane hbne
  refine ⟨himag, ?_⟩
  obtain ⟨C, hC, τ₀, hτ₀, hup⟩ := linear_resolvent_upper_bound hβ ha hane hb
  have hcont_res :
      Continuous (fun τ : ℝ ↦ ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖) := by
    have hlin : Continuous (fun τ : ℝ ↦ ((τ : ℂ) * Complex.I)) :=
      Complex.continuous_ofReal.mul continuous_const
    have han : ContinuousOn (dampedOp hβ a b).resolvent (dampedOp hβ a b).resolventSet :=
      (LinearPMap.analyticOnNhd_resolvent (dampedOp hβ a b)).continuousOn
    exact (han.comp_continuous hlin himag).norm
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := -τ₀) (b := τ₀)).exists_bound_of_continuousOn hcont_res.continuousOn
  set K : ℝ := max C (max M₀ 0)
  have hK_nonneg : 0 ≤ K := le_trans (le_max_right M₀ 0) (le_max_right C _)
  refine ⟨K, fun τ ↦ ?_⟩
  rw [div_one, Real.rpow_one]
  by_cases hτ : τ₀ ≤ |τ|
  · calc
      ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖
        ≤ C * |τ| := (hup τ hτ).2
      _ ≤ K * |τ| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg τ)
      _ ≤ K * (1 + |τ|) := mul_le_mul_of_nonneg_left (by linarith) hK_nonneg
  · push Not at hτ
    have hmem : τ ∈ Set.Icc (-τ₀) τ₀ := abs_le.mp hτ.le
    have hnorm_le : ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖ ≤ M₀ := by
      have h := hM₀ τ hmem
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
    calc
      ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖
        ≤ M₀ := hnorm_le
      _ ≤ K := le_trans (le_max_left M₀ 0) (le_max_right C _)
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * (1 + |τ|) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg τ]) hK_nonneg

/-- Polynomial stabilization of the damped linearized periodic Whitham--Boussinesq system:
`i ℝ ⊆ ρ(𝒜_d)`, and there exists `C > 0` such that for all `t ≥ 1`,
`‖S_d(t) 𝒜_d⁻¹‖ ≤ C / t`, `‖S_d(t) Z₀‖ ≤ (C / t) ‖𝒜_d Z₀‖ ≤ (C / t) ‖Z₀‖_{D(𝒜_d)}`, and
`E(S_d(t) Z₀) ≤ (C / t²) ‖Z₀‖_{D(𝒜_d)}²` for all `Z₀ ∈ D(𝒜_d)`. -/
theorem main_polynomial_stabilization {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0) :
    let S := (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup
    let hS := dampedSemigroup_isComplexLinear hβ ha hb
    let A_d := dampedOp hβ a b
    (∀ τ : ℝ, ((τ : ℂ) * Complex.I) ∈ A_d.resolventSet) ∧
    ∃ C > 0, ∀ (t : ℝ) (ht : 1 ≤ t),
      ‖(S.complexLinearOperator hS ⟨t, by linarith⟩).comp (-(A_d.resolvent 0))‖ ≤ C / t ∧
      (∀ Z₀ : A_d.domain,
        ‖S.realOperator t (Z₀ : EnergySpace β hβ)‖ ≤ (C / t) * ‖A_d Z₀‖) ∧
      (∀ Z₀ : A_d.domain,
        ‖S.realOperator t (Z₀ : EnergySpace β hβ)‖ ≤ (C / t) * dampedGraphNorm hβ a b Z₀) ∧
      (∀ Z₀ : A_d.domain,
        energy hβ (S.realOperator t (Z₀ : EnergySpace β hβ)) ≤
          (C / t ^ 2) * dampedGraphNorm hβ a b Z₀ ^ 2) := by
  intro S hS A_d
  have himag : ∀ τ : ℝ, ((τ : ℂ) * Complex.I) ∈ A_d.resolventSet :=
    imag_mem_resolventSet_dampedOp hβ ha hb ha0 hb0 hane hbne
  have h0 : (0 : ℂ) ∈ A_d.resolventSet := by simpa using himag 0
  have h0S : (0 : ℂ) ∈ (S.complexGenerator hS).resolventSet := by
    rwa [dampedSemigroup_complexGenerator hβ ha hb]
  have hpoly := isPolynomiallyStableOfOrder_one_damped hβ ha hb ha0 hb0 hane hbne
  obtain ⟨_, _, C₀, hC₀⟩ :=
    (S.isPolynomiallyStableOfOrder_iff_resolvent_zero hS h0S 1).mp hpoly
  rw [dampedSemigroup_complexGenerator hβ ha hb] at hC₀
  set C₁ : ℝ := max C₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C : ℝ := max C₁ (C₁ ^ 2 / 2)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨himag, C, hC_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hop_C₁ :
      ‖(S.complexLinearOperator hS ⟨t, by linarith⟩).comp (-(A_d.resolvent 0))‖ ≤ C₁ / t := by
    rw [norm_comp_neg_resolvent_zero_eq hβ ha hb (by linarith)]
    have h1 := hC₀ t (by linarith)
    rw [Real.rpow_neg_one] at h1
    have hinv : (1 + t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos (by linarith)
    calc
      ‖S.realOperator t ∘L (A_d.resolvent 0).restrictScalars ℝ‖
        ≤ C₀ * (1 + t)⁻¹ := h1
      _ ≤ C₁ * (1 + t)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C₁ * t⁻¹ := mul_le_mul_of_nonneg_left hinv hC₁_pos.le
      _ = C₁ / t := (div_eq_mul_inv C₁ t).symm
  have hop_C :
      ‖(S.complexLinearOperator hS ⟨t, by linarith⟩).comp (-(A_d.resolvent 0))‖ ≤ C / t :=
    hop_C₁.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht_pos.le)
  have hstate_C₁ : ∀ Z₀ : A_d.domain,
      ‖S.realOperator t (Z₀ : EnergySpace β hβ)‖ ≤ (C₁ / t) * ‖A_d Z₀‖ := fun Z₀ ↦ by
    have heq :
        S.realOperator t (Z₀ : EnergySpace β hβ) =
          ((S.complexLinearOperator hS ⟨t, by linarith⟩).comp (-(A_d.resolvent 0))) (A_d Z₀) := by
      rw [ContinuousLinearMap.comp_apply, neg_resolvent_zero_apply_dampedOp hβ h0 Z₀]
      have h1 : S.complexLinearOperator hS ⟨t, by linarith⟩ (Z₀ : EnergySpace β hβ) =
          S ⟨t, by linarith⟩ (Z₀ : EnergySpace β hβ) :=
        S.complexLinearOperator_apply hS ⟨t, by linarith⟩ (Z₀ : EnergySpace β hβ)
      have h2 : S.realOperator t = S ⟨t, by linarith⟩ := S.realOperator_coe ⟨t, by linarith⟩
      rw [h1, h2]
    rw [heq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hop_C₁ (norm_nonneg _))
  have hstate_C : ∀ Z₀ : A_d.domain,
      ‖S.realOperator t (Z₀ : EnergySpace β hβ)‖ ≤ (C / t) * ‖A_d Z₀‖ := fun Z₀ ↦
    (hstate_C₁ Z₀).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left _ _) ht_pos.le) (norm_nonneg _))
  have hgraph_C₁ : ∀ Z₀ : A_d.domain,
      ‖S.realOperator t (Z₀ : EnergySpace β hβ)‖ ≤ (C₁ / t) * dampedGraphNorm hβ a b Z₀ := fun Z₀ ↦
    (hstate_C₁ Z₀).trans
      (mul_le_mul_of_nonneg_left (norm_dampedOp_le_dampedGraphNorm hβ a b Z₀) (by positivity))
  have hgraph_C : ∀ Z₀ : A_d.domain,
      ‖S.realOperator t (Z₀ : EnergySpace β hβ)‖ ≤ (C / t) * dampedGraphNorm hβ a b Z₀ := fun Z₀ ↦
    (hstate_C Z₀).trans
      (mul_le_mul_of_nonneg_left (norm_dampedOp_le_dampedGraphNorm hβ a b Z₀) (by positivity))
  have henergy : ∀ Z₀ : A_d.domain,
      energy hβ (S.realOperator t (Z₀ : EnergySpace β hβ)) ≤
        (C / t ^ 2) * dampedGraphNorm hβ a b Z₀ ^ 2 := fun Z₀ ↦ by
    rw [energy_def]
    have hsq : ‖S.realOperator t (Z₀ : EnergySpace β hβ)‖ ^ 2 ≤
        ((C₁ / t) * dampedGraphNorm hβ a b Z₀) ^ 2 := by
      have h1 := hgraph_C₁ Z₀
      have hnn : 0 ≤ (C₁ / t) * dampedGraphNorm hβ a b Z₀ :=
        mul_nonneg (by positivity) (dampedGraphNorm_nonneg hβ a b Z₀)
      exact sq_le_sq' (by linarith [norm_nonneg (S.realOperator t (Z₀ : EnergySpace β hβ))]) h1
    calc
      (1 / 2 : ℝ) * ‖S.realOperator t (Z₀ : EnergySpace β hβ)‖ ^ 2
        ≤ (1 / 2 : ℝ) * ((C₁ / t) * dampedGraphNorm hβ a b Z₀) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = ((C₁ ^ 2 / 2) / t ^ 2) * dampedGraphNorm hβ a b Z₀ ^ 2 := by ring
      _ ≤ (C / t ^ 2) * dampedGraphNorm hβ a b Z₀ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg t)) (sq_nonneg _)
  exact ⟨hop_C, hstate_C, hgraph_C, henergy⟩

/-- Optimality of the polynomial stabilization rates under genuine localization of `a`: the damped
semigroup is not polynomially stable of any order `p > 1`, `‖S_d(t) 𝒜_d⁻¹‖` cannot decay like
`O(t^{-p})` for any `p > 1`, and the energy `E(S_d(t) Z₀)` cannot decay uniformly like
`O(t^{-q}) ‖Z₀‖_{D(𝒜_d)}²` for any `q > 2`. -/
theorem main_polynomial_stabilization_optimal {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0)
    {O : Set (AddCircle (2 * Real.pi))} (hO_open : IsOpen O) (hO_ne : O.Nonempty)
    (hO_sub : closure O ⊆ (tsupport a)ᶜ) :
    let S := (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup
    let hS := dampedSemigroup_isComplexLinear hβ ha hb
    let A_d := dampedOp hβ a b
    (∀ p : ℝ, 1 < p → ¬ S.IsPolynomiallyStableOfOrder p) ∧
    (∀ p : ℝ, 1 < p → ¬ ∃ C > 0, ∃ (t₀ : ℝ) (ht₀ : 1 ≤ t₀), ∀ (t : ℝ) (ht : t₀ ≤ t),
      ‖(S.complexLinearOperator hS ⟨t, by linarith⟩).comp (-(A_d.resolvent 0))‖ ≤
        C * t ^ (-p)) ∧
    (∀ q : ℝ, 2 < q → ¬ ∃ C > 0, ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ Z₀ : A_d.domain,
        energy hβ (S.realOperator t (Z₀ : EnergySpace β hβ)) ≤
          C * t ^ (-q) * dampedGraphNorm hβ a b Z₀ ^ 2) := by
  intro S hS A_d
  have hsharp :=
    (resolvent_polynomial_exponent_sharp hβ ha hb ha0 hb0 hane hbne hO_open hO_ne hO_sub).2.2
  have hnot_poly : ∀ p : ℝ, 1 < p → ¬ S.IsPolynomiallyStableOfOrder p := by
    intro p hp hstab
    have hp_pos : 0 < p := lt_trans zero_lt_one hp
    have hbt :=
      (S.isPolynomiallyStableOfOrder_iff_resolvent_poly_imag hS
        (dampedSemigroup_hasGrowthBound_zero_one hβ ha hb) hp_pos).mp hstab
    rw [dampedSemigroup_complexGenerator hβ ha hb] at hbt
    obtain ⟨_, K, hK⟩ := hbt
    have hinv_lt : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
    refine hsharp (1 / p) hinv_lt ⟨max K 1 * (2 : ℝ) ^ (1 / p), by positivity, 1, zero_lt_one,
      fun τ hτ ↦ ?_⟩
    have hK_le : K ≤ max K 1 := le_max_left K 1
    have hK1_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    have h12 : 1 + |τ| ≤ 2 * |τ| := by linarith
    have hrpow : (1 + |τ|) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) * |τ| ^ (1 / p) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg τ)]
      exact Real.rpow_le_rpow (by positivity) h12 (by positivity)
    calc
      ‖A_d.resolvent ((τ : ℂ) * Complex.I)‖
        ≤ K * (1 + |τ|) ^ (1 / p) := hK τ
      _ ≤ max K 1 * (1 + |τ|) ^ (1 / p) :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (by positivity) _)
      _ ≤ max K 1 * ((2 : ℝ) ^ (1 / p) * |τ| ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hrpow hK1_pos.le
      _ = (max K 1 * (2 : ℝ) ^ (1 / p)) * |τ| ^ (1 / p) := by ring
  have h0 : (0 : ℂ) ∈ A_d.resolventSet := by
    simpa using imag_mem_resolventSet_dampedOp hβ ha hb ha0 hb0 hane hbne 0
  have h0S : (0 : ℂ) ∈ (S.complexGenerator hS).resolventSet := by
    rwa [dampedSemigroup_complexGenerator hβ ha hb]
  have hnot_op : ∀ p : ℝ, 1 < p →
      ¬ ∃ C > 0, ∃ (t₀ : ℝ) (ht₀ : 1 ≤ t₀), ∀ (t : ℝ) (ht : t₀ ≤ t),
        ‖(S.complexLinearOperator hS ⟨t, by linarith⟩).comp (-(A_d.resolvent 0))‖ ≤
          C * t ^ (-p) := by
    intro p hp ⟨C, hC, t₀, ht₀, hbound⟩
    have hp_pos : 0 < p := lt_trans zero_lt_one hp
    refine hnot_poly p hp ?_
    rw [S.isPolynomiallyStableOfOrder_iff_resolvent_zero hS h0S p]
    rw [dampedSemigroup_complexGenerator hβ ha hb]
    refine ⟨⟨1, dampedSemigroup_hasGrowthBound_zero_one hβ ha hb⟩, hp_pos, ?_⟩
    set M₀ : ℝ := ‖A_d.resolvent 0‖
    set C' : ℝ := max (M₀ * (1 + t₀) ^ p) (C * (2 : ℝ) ^ p)
    refine ⟨C', fun t ht ↦ ?_⟩
    by_cases hle : t ≤ t₀
    · have hS_le : ‖S.realOperator t‖ ≤ 1 := by
        have hgb := (dampedSemigroup_hasGrowthBound_zero_one hβ ha hb).bound t ht
        simpa using hgb
      have hnorm : ‖S.realOperator t ∘L (A_d.resolvent 0).restrictScalars ℝ‖ ≤ M₀ := by
        calc
          ‖S.realOperator t ∘L (A_d.resolvent 0).restrictScalars ℝ‖
            ≤ ‖S.realOperator t‖ * ‖(A_d.resolvent 0).restrictScalars ℝ‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * M₀ := by
              rw [ContinuousLinearMap.norm_restrictScalars]
              exact mul_le_mul_of_nonneg_right hS_le (norm_nonneg _)
          _ = M₀ := one_mul _
      have hrpow : (1 + t₀) ^ (-p) ≤ (1 + t) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      have hcancel : (1 + t₀) ^ p * (1 + t₀) ^ (-p) = 1 := by
        rw [← Real.rpow_add (by linarith : (0 : ℝ) < 1 + t₀), add_neg_cancel, Real.rpow_zero]
      calc
        ‖S.realOperator t ∘L (A_d.resolvent 0).restrictScalars ℝ‖
          ≤ M₀ := hnorm
        _ = (M₀ * (1 + t₀) ^ p) * (1 + t₀) ^ (-p) := by rw [mul_assoc, hcancel, mul_one]
        _ ≤ (M₀ * (1 + t₀) ^ p) * (1 + t) ^ (-p) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ C' * (1 + t) ^ (-p) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
    · push Not at hle
      have ht_ge : t₀ ≤ t := hle.le
      have h1 : ‖S.realOperator t ∘L (A_d.resolvent 0).restrictScalars ℝ‖ ≤ C * t ^ (-p) := by
        rw [← norm_comp_neg_resolvent_zero_eq hβ ha hb ht]
        exact hbound t ht_ge
      have h2t : 1 + t ≤ 2 * t := by linarith
      have hrpow : (2 * t) ^ (-p) ≤ (1 + t) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) h2t (by linarith)
      have hmul_pow : (2 : ℝ) ^ p * (2 * t) ^ (-p) = t ^ (-p) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith), ← mul_assoc,
          ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      calc
        ‖S.realOperator t ∘L (A_d.resolvent 0).restrictScalars ℝ‖
          ≤ C * t ^ (-p) := h1
        _ = (C * (2 : ℝ) ^ p) * (2 * t) ^ (-p) := by rw [mul_assoc, hmul_pow]
        _ ≤ (C * (2 : ℝ) ^ p) * (1 + t) ^ (-p) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ C' * (1 + t) ^ (-p) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
  have hnot_energy : ∀ q : ℝ, 2 < q → ¬ ∃ C > 0, ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ Z₀ : A_d.domain,
        energy hβ (S.realOperator t (Z₀ : EnergySpace β hβ)) ≤
          C * t ^ (-q) * dampedGraphNorm hβ a b Z₀ ^ 2 := by
    intro q hq ⟨C, hC, t₀, ht₀, hbound⟩
    have hp : 1 < q / 2 := by linarith
    set R0 := A_d.resolvent 0
    set K := √(2 * C * (‖R0‖ ^ 2 + 1))
    have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
    refine hnot_op (q / 2) hp ⟨K, hK_pos, t₀, ht₀, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans ht₀ ht)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
    set Z₀ : A_d.domain := ⟨-(R0 F), A_d.domain.neg_mem (LinearPMap.resolvent_mem_domain h0 F)⟩
    have hAZ₀ : A_d Z₀ = F := by
      have hpos := LinearPMap.apply_resolvent h0 F
      simp only [zero_smul, zero_sub] at hpos
      have hneg : A_d Z₀ = -A_d ⟨R0 F, LinearPMap.resolvent_mem_domain h0 F⟩ := by
        change A_d.toFun (-⟨R0 F, LinearPMap.resolvent_mem_domain h0 F⟩) = _
        exact map_neg A_d.toFun _
      rw [hneg, hpos, neg_neg]
    have hZ₀_norm : ‖(Z₀ : EnergySpace β hβ)‖ ≤ ‖R0‖ * ‖F‖ := by
      change ‖-(R0 F)‖ ≤ ‖R0‖ * ‖F‖
      rw [norm_neg]
      exact R0.le_opNorm F
    have hgraph_sq : dampedGraphNorm hβ a b Z₀ ^ 2 ≤ (‖R0‖ ^ 2 + 1) * ‖F‖ ^ 2 := by
      rw [dampedGraphNorm_sq, hAZ₀]
      have hnn : 0 ≤ ‖R0‖ * ‖F‖ := mul_nonneg (norm_nonneg R0) (norm_nonneg F)
      have hsq : ‖(Z₀ : EnergySpace β hβ)‖ ^ 2 ≤ (‖R0‖ * ‖F‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (Z₀ : EnergySpace β hβ)]) hZ₀_norm
      nlinarith [mul_pow ‖R0‖ ‖F‖ 2]
    have heval :
        ((S.complexLinearOperator hS ⟨t, by linarith⟩).comp (-R0)) F =
          S.realOperator t (Z₀ : EnergySpace β hβ) := by
      rw [ContinuousLinearMap.comp_apply, neg_apply]
      have h1 : S.complexLinearOperator hS ⟨t, by linarith⟩ (-(R0 F)) =
          S ⟨t, by linarith⟩ (-(R0 F)) :=
        S.complexLinearOperator_apply hS ⟨t, by linarith⟩ (-(R0 F))
      have h2 : S.realOperator t = S ⟨t, by linarith⟩ := S.realOperator_coe ⟨t, by linarith⟩
      rw [h1, h2]
    rw [heval]
    have hen := hbound t ht Z₀
    rw [energy_def] at hen
    have hnorm_sq : ‖S.realOperator t (Z₀ : EnergySpace β hβ)‖ ^ 2 ≤
        (K * t ^ (-(q / 2)) * ‖F‖) ^ 2 := by
      have hpow_sq : (t ^ (-(q / 2))) ^ 2 = t ^ (-q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        congr 1; push_cast; ring
      have hK_sq : K ^ 2 = 2 * C * (‖R0‖ ^ 2 + 1) := Real.sq_sqrt (by positivity)
      calc
        ‖S.realOperator t (Z₀ : EnergySpace β hβ)‖ ^ 2
          ≤ 2 * (C * t ^ (-q) * dampedGraphNorm hβ a b Z₀ ^ 2) := by linarith
        _ ≤ 2 * (C * t ^ (-q) * ((‖R0‖ ^ 2 + 1) * ‖F‖ ^ 2)) := by
            gcongr
        _ = K ^ 2 * (t ^ (-(q / 2))) ^ 2 * ‖F‖ ^ 2 := by
            rw [hK_sq, hpow_sq]; ring
        _ = (K * t ^ (-(q / 2)) * ‖F‖) ^ 2 := by ring
    exact le_of_sq_le_sq hnorm_sq (by positivity)
  exact ⟨hnot_poly, hnot_op, hnot_energy⟩

/-! ### 4. Joint-hypothesis non-vacuity witness -/

private theorem zero_ne_pi_addCircle :
    (0 : AddCircle (2 * Real.pi)) ≠ (Real.pi : AddCircle (2 * Real.pi)) := by
  intro heq
  have hmem : (Real.pi : ℝ) ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
    have h := QuotientAddGroup.eq.mp heq.symm
    simpa [sub_zero] using h
  rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  have hk2 : (k : ℝ) * 2 = 1 := by
    nlinarith [Real.pi_pos]
  have hk_int : k * 2 = 1 := by exact_mod_cast hk2
  omega

/-- All standing and genuine-localization hypotheses of the main stabilization theorems are jointly
satisfiable: there exist `β > 0`, smooth nonnegative nonvanishing profiles `a, b ∈ C^∞(𝕋; ℝ)`, and
a nonempty open subset `O ⊆ 𝕋` with `closure O ⊆ (tsupport a)ᶜ`. -/
theorem main_theorem_joint_witness :
    ∃ (β : ℝ) (_ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ)
      (O : Set (AddCircle (2 * Real.pi))),
      (ContDiff ℝ ∞ fun x : ℝ ↦ a x) ∧
      (ContDiff ℝ ∞ fun x : ℝ ↦ b x) ∧
      (∀ x, 0 ≤ a x) ∧
      (∀ x, 0 ≤ b x) ∧
      (∃ x, a x ≠ 0) ∧
      (∃ x, b x ≠ 0) ∧
      IsOpen O ∧
      O.Nonempty ∧
      closure O ⊆ (tsupport a)ᶜ := by
  obtain ⟨U, V, hU_open, hV_open, h0U, hpiV, hdisj⟩ := t2_separation zero_ne_pi_addCircle
  obtain ⟨a, ha_smooth, ha0, ⟨x₀, _, hx₀_pos⟩, ha_supp⟩ :=
    exists_smooth_bump_on_open hU_open ⟨0, h0U⟩
  obtain ⟨O, hO_open, hpiO_sub, hO_clos⟩ :=
    isCompact_singleton.exists_isOpen_closure_subset
      (by simpa [nhdsSet_singleton] using hV_open.mem_nhds hpiV)
  have hpiO : (Real.pi : AddCircle (2 * Real.pi)) ∈ O := Set.singleton_subset_iff.mp hpiO_sub
  refine ⟨1, zero_lt_one, a, fun _ ↦ 1, O, ha_smooth, contDiff_const, ha0, fun _ ↦ zero_le_one,
    ⟨x₀, hx₀_pos.ne'⟩, ⟨0, one_ne_zero⟩, hO_open, ⟨(Real.pi : AddCircle (2 * Real.pi)), hpiO⟩, ?_⟩
  intro x hxO hxa
  exact Set.disjoint_left.mp hdisj (ha_supp hxa) (hO_clos hxO)

end Papers.arxiv_2608_25226
