module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11626.Case3Rate
public import Papers.arxiv_2607_11626.Case4
public import Papers.arxiv_2607_11626.Examples12

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Case 3 and Case 4 Examples and Intended-Domain Non-Vacuity Witnesses

Sections 3.3, 3.4, and 3.5 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent
Methods*, `arXiv:2607.11626v1`): explicit Case 3 convergence behavior for the Hellinger mapping
(`hellingerPotential`, Example 3.16), explicit Case 4 linear convergence bounds for the
Fermi--Dirac entropy (`fermiDiracPotential`, Example 3.20), and concrete discounted finite-MDP
witnesses realizing both mixed unique/multi-optimal-action structure
($\mathcal{S}_{=1} \neq \varnothing \wedge \mathcal{S}_{>1} \neq \varnothing$, as in Grid
World A) and purely multi-optimal-action structure ($\mathcal{S}_{>1} = \mathcal{S}$, as in
Grid World B) across Cases 1–4.

## Main declarations

- `example_hellinger_policy_convergence`, `example_hellinger_finite_time_termination`,
  `example_hellinger_local_value_bounds`, `example_hellinger_policy_rate`: Example 3.16
  (Hellinger mapping dichotomy: finite-time termination when $\mathcal{S}_{>1} = \mathcal{S}$,
  $\Theta(k^{-2})$ value bounds and $O(k^{-2})$ vs. $O(k^{-1})$ policy-rate dichotomy when
  $\mathcal{S}_{=1} \neq \varnothing$).
- `example_fermiDirac_local_value_bounds`, `example_fermiDirac_policy_convergence`,
  `example_fermiDirac_policy_rate`: Example 3.20 (Fermi--Dirac entropy: local two-sided
  exponential value bounds and unified $O(\exp(-k\eta(\Delta - 2\sigma)/2))$ policy rate).
- `mixedP`, `mixedR`, `case1_nonvacuity_mixed_sqPotential`, `case2_nonvacuity_mixed_shannon`,
  `case3_nonvacuity_mixed_hellinger`, `case4_nonvacuity_mixed_fermiDirac`, `multiOptP`,
  `multiOptR`, `case3_nonvacuity_allGt1_hellinger`: concrete multi-state discounted MDP
  non-vacuity witnesses instantiating Cases 1–4.

## Source correspondence

- `main.tex`:
  - `\label{example:Hellinger}` (lines 815–830):
    `example_hellinger_policy_convergence`, `example_hellinger_finite_time_termination`,
    `example_hellinger_local_value_bounds`, `example_hellinger_policy_rate`.
  - `\label{example:Fermi-Dirac}` (lines 881–895):
    `example_fermiDirac_local_value_bounds`, `example_fermiDirac_policy_convergence`,
    `example_fermiDirac_policy_rate`.
  - Section 3.5 MDP optimal-action structures (lines 900–904, 1057–1095):
    `mixedP`, `mixedR`, `multiOptP`, `multiOptR`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### 1. Case 3 Example 3.16: Hellinger Mapping -/

section ExampleHellinger

private lemma chiInv_hellingerPotential_of_mem_image {y : ℝ}
    (hy : y ∈ chiFun hellingerPotential '' Set.Ioo (0 : ℝ) 1) :
    chiInv hellingerPotential y =
      1 / (Real.sqrt (1 + y ^ 2) * (Real.sqrt (1 + y ^ 2) + y)) := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [chiFun_hellingerPotential_eq hx]
  have hpos : 0 < (1 - x) / Real.sqrt (1 - (1 - x) ^ 2) := by
    refine div_pos (sub_pos.mpr hx.2) (Real.sqrt_pos.mpr ?_)
    nlinarith [hx.1, hx.2]
  exact chiInv_hellingerPotential_eq hpos

private lemma hellinger_chiInv_upper {y : ℝ} (hy : 0 < y) :
    1 / (Real.sqrt (1 + y ^ 2) * (Real.sqrt (1 + y ^ 2) + y)) ≤ (1 / 2 : ℝ) * y⁻¹ ^ 2 := by
  set s : ℝ := Real.sqrt (1 + y ^ 2)
  have hs_sq : s ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs_gt_y : y < s := by
    have hlt : y ^ 2 < s ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (1 + y ^ 2)]
  have hs_pos : 0 < s := hy.trans hs_gt_y
  have hden_ge : 2 * y ^ 2 ≤ s * (s + y) := by nlinarith
  have h2y2_pos : 0 < 2 * y ^ 2 := by positivity
  calc 1 / (s * (s + y))
      ≤ 1 / (2 * y ^ 2) := one_div_le_one_div_of_le h2y2_pos hden_ge
    _ = (1 / 2 : ℝ) * y⁻¹ ^ 2 := by field_simp [hy.ne']

private lemma hellinger_chiInv_lower {y : ℝ} (hy : 1 ≤ y) :
    (1 / 4 : ℝ) * y⁻¹ ^ 2 ≤ 1 / (Real.sqrt (1 + y ^ 2) * (Real.sqrt (1 + y ^ 2) + y)) := by
  set s : ℝ := Real.sqrt (1 + y ^ 2)
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hs_sq : s ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hs_le_2y : s ≤ 2 * y := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hden_le : s * (s + y) ≤ 4 * y ^ 2 := by
    calc s * (s + y) = s ^ 2 + s * y := by ring
      _ ≤ 2 * y ^ 2 + (2 * y) * y := by nlinarith [hs_sq, hs_le_2y]
      _ = 4 * y ^ 2 := by ring
  have hden_pos : 0 < s * (s + y) := mul_pos hs_pos (add_pos hs_pos hy_pos)
  calc (1 / 4 : ℝ) * y⁻¹ ^ 2 = 1 / (4 * y ^ 2) := by field_simp [hy_pos.ne']
    _ ≤ 1 / (s * (s + y)) := one_div_le_one_div_of_le hden_pos hden_le

private lemma tsum_inv_sq_le_integral {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    Summable (fun t : ℕ ↦ (b + a * ((t : ℝ) + 1))⁻¹ ^ 2) ∧
      ∑' t : ℕ, (b + a * ((t : ℝ) + 1))⁻¹ ^ 2 ≤ (a * b)⁻¹ := by
  have hint (lo hi : ℝ) (hlo : 0 ≤ lo) (hle : lo ≤ hi) :
      IntervalIntegrable (fun u : ℝ ↦ (b + a * u)⁻¹ ^ 2) MeasureTheory.volume lo hi := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcont : ContinuousOn (fun u : ℝ ↦ b + a * u) (Set.uIcc lo hi) := by fun_prop
    refine (hcont.inv₀ fun u hu ↦ ne_of_gt ?_).pow 2
    rw [Set.uIcc_of_le hle] at hu
    nlinarith [hu.1]
  have hbd (N : ℕ) :
      ∑ t ∈ Finset.range N, (b + a * ((t : ℝ) + 1))⁻¹ ^ 2 ≤ (a * b)⁻¹ := by
    have hstep (t : ℕ) :
        (b + a * ((t : ℝ) + 1))⁻¹ ^ 2 ≤
          ∫ u in (t : ℝ)..((t : ℝ) + 1), (b + a * u)⁻¹ ^ 2 := by
      have hconst : ∫ _u in (t : ℝ)..((t : ℝ) + 1), (b + a * ((t : ℝ) + 1))⁻¹ ^ 2 =
          (b + a * ((t : ℝ) + 1))⁻¹ ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hint _ _ (Nat.cast_nonneg t) (by linarith)) fun u hu ↦ ?_
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hu_pos : 0 < b + a * u := by nlinarith [hu.1]
      have hle_lin : b + a * u ≤ b + a * ((t : ℝ) + 1) := by nlinarith [hu.2]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hu_pos hle_lin) 2
    have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.zero_le N)
      fun k _ ↦ hint (k : ℝ) ((k + 1 : ℕ) : ℝ) (Nat.cast_nonneg k) (by push_cast; linarith)
    rw [Nat.Ico_zero_eq_range] at hsum_adj
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsum_adj
    have hsum_le : ∑ t ∈ Finset.range N, (b + a * ((t : ℝ) + 1))⁻¹ ^ 2 ≤
          ∫ u in (0 : ℝ)..(N : ℝ), (b + a * u)⁻¹ ^ 2 :=
      (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq hsum_adj
    let F : ℝ → ℝ := fun u ↦ -a⁻¹ * (b + a * u)⁻¹
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (N : ℝ), HasDerivAt F ((b + a * u)⁻¹ ^ 2) u := by
      intro u hu
      rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at hu
      have hlin : HasDerivAt (fun z : ℝ ↦ b + a * z) a u :=
        ((hasDerivAt_const u b).fun_add ((hasDerivAt_const u a).fun_mul
          (hasDerivAt_id' u))).congr_deriv (by ring)
      have hpos : b + a * u ≠ 0 := ne_of_gt (by nlinarith [hu.1])
      refine ((hlin.inv hpos).const_mul (-a⁻¹)).congr_deriv ?_
      field_simp [ha.ne', hpos]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint 0 N le_rfl (Nat.cast_nonneg N))] at hsum_le
    have hF : F (N : ℝ) - F 0 = (a * b)⁻¹ - (a * (b + a * N))⁻¹ := by
      dsimp only [F]
      rw [mul_zero, add_zero]
      field_simp [ha.ne', hb.ne', (by nlinarith [Nat.cast_nonneg (α := ℝ) N] : b + a * N ≠ 0)]
      ring
    have htail_nn : 0 ≤ (a * (b + a * N))⁻¹ := by
      have : 0 ≤ b + a * N := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
      positivity
    linarith
  have hsum := summable_of_sum_range_le (fun t ↦ by positivity) hbd
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbd⟩

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

/-- Asymptotic policy convergence for the Hellinger mapping (`hellingerPotential`). -/
theorem example_hellinger_policy_convergence {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | hellingerPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ hellingerPotential η π) :
    Summable (fun k : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) ∧
      ∃ πInf : S → PMF A,
        IsOptimalPolicy P r hγ₀ hγ₁ πInf ∧
        (∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal)) ∧
        (∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0) ∧
        (∀ s ∈ statesEq1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
          (πInf s aStar).toReal = 1) ∧
        (∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
          (πInf s aStar).toReal ∈ interior {x : ℝ | hellingerPotential x ≠ ⊤}) :=
  ⟨case3_summable_value_error isAdmissiblePotential_hellingerPotential
      isCase3_hellingerPotential hη hr hπ₀ hseq,
    case3_policy_convergence isAdmissiblePotential_hellingerPotential
      isCase3_hellingerPotential hη hr hπ₀ hseq⟩

/-- Finite-time termination for the Hellinger mapping (`hellingerPotential`) when every state
admits multiple optimal actions ($\mathcal{S}_{>1} = \mathcal{S}$). -/
theorem example_hellinger_finite_time_termination {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hGt1 : ∀ s : S, s ∈ statesGt1 P r hγ₀ hγ₁) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | hellingerPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ hellingerPotential η π) :
    ∃ T_ter : ℕ, ∀ t ≥ T_ter, π t = π T_ter ∧ IsOptimalPolicy P r hγ₀ hγ₁ (π T_ter) :=
  case3_finite_time_termination isAdmissiblePotential_hellingerPotential
    isCase3_hellingerPotential hη hr hGt1 hπ₀ hseq

/-- Local $\Theta(k^{-2})$ value-error bounds for the Hellinger mapping (`hellingerPotential`)
when $\mathcal{S}_{=1} \neq \varnothing$, including both exact $\chi^{-1}$ expressions and
asymptotic $(\eta(\Delta_{=1} \pm 2\sigma) k)^{-2}$ bounds. -/
theorem example_hellinger_local_value_bounds {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | hellingerPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ hellingerPotential η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ)
      (suboptGap P r hγ₀ hγ₁ (nontrivialStates_nonempty_of_statesEq1
        isCase3_hellingerPotential.2 hπ₀ hS₁) / 2)) :
    let hS := nontrivialStates_nonempty_of_statesEq1 isCase3_hellingerPotential.2 hπ₀ hS₁
    let Δ := suboptGap P r hγ₀ hγ₁ hS
    let Δ₁ := suboptGapEq1 P r hγ₀ hγ₁ hS₁
    ∃ T₁ T₂ : ℕ, ∃ C₁ C₂ : ℝ,
      (∀ k ≥ T₁, ∀ s : S,
        let y := (k : ℝ) * η * (Δ₁ - 2 * σ) + C₁
        suboptProb P r hγ₀ hγ₁ (π k) s ≤
          1 / (Real.sqrt (1 + y ^ 2) * (Real.sqrt (1 + y ^ 2) + y))) ∧
      (∀ k ≥ T₁,
        let y := (k : ℝ) * η * (Δ₁ - 2 * σ) + C₁
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
          (1 / (1 - γ) ^ 2) *
            (1 / (Real.sqrt (1 + y ^ 2) * (Real.sqrt (1 + y ^ 2) + y)))) ∧
      (∀ k ≥ T₂,
        let y := (k : ℝ) * η * (Δ₁ + 2 * σ) + C₂
        Δ * (1 / (Real.sqrt (1 + y ^ 2) * (Real.sqrt (1 + y ^ 2) + y))) ≤
          ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) ∧
      (∃ T₁' : ℕ, 1 ≤ T₁' ∧ ∃ C_hi > 0, ∀ k ≥ T₁',
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
          C_hi * (1 / (η * (Δ₁ - 2 * σ) * (k : ℝ))) ^ 2) ∧
      (∃ T₂' : ℕ, 1 ≤ T₂' ∧ ∃ C_lo > 0, ∀ k ≥ T₂',
        C_lo * (1 / (η * (Δ₁ + 2 * σ) * (k : ℝ))) ^ 2 ≤
          ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  intro hS Δ Δ₁
  have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
  have hΔ_le : Δ ≤ Δ₁ := suboptGap_le_suboptGapEq1 P r hγ₀ hγ₁ hS hS₁
  obtain ⟨T₁, T₂, C₁, C₂, _, _, himg₁, hprob₁, hval₁, himg₂, hlow₂⟩ :=
    case3_local_value_bounds isAdmissiblePotential_hellingerPotential
      isCase3_hellingerPotential hη hr hS₁ hπ₀ hseq hσ
  have hprob_eq : ∀ k ≥ T₁, ∀ s : S,
      suboptProb P r hγ₀ hγ₁ (π k) s ≤
        1 / (Real.sqrt (1 + ((k : ℝ) * η * (Δ₁ - 2 * σ) + C₁) ^ 2) *
          (Real.sqrt (1 + ((k : ℝ) * η * (Δ₁ - 2 * σ) + C₁) ^ 2) +
            ((k : ℝ) * η * (Δ₁ - 2 * σ) + C₁))) := fun k hk s ↦ by
    have h := hprob₁ k hk s
    rwa [chiInv_hellingerPotential_of_mem_image (himg₁ k hk)] at h
  have hval_eq : ∀ k ≥ T₁,
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
        (1 / (1 - γ) ^ 2) *
          (1 / (Real.sqrt (1 + ((k : ℝ) * η * (Δ₁ - 2 * σ) + C₁) ^ 2) *
            (Real.sqrt (1 + ((k : ℝ) * η * (Δ₁ - 2 * σ) + C₁) ^ 2) +
              ((k : ℝ) * η * (Δ₁ - 2 * σ) + C₁)))) := fun k hk ↦ by
    have h := hval₁ k hk
    rwa [chiInv_hellingerPotential_of_mem_image (himg₁ k hk)] at h
  have hlow_eq : ∀ k ≥ T₂,
      Δ * (1 / (Real.sqrt (1 + ((k : ℝ) * η * (Δ₁ + 2 * σ) + C₂) ^ 2) *
          (Real.sqrt (1 + ((k : ℝ) * η * (Δ₁ + 2 * σ) + C₂) ^ 2) +
            ((k : ℝ) * η * (Δ₁ + 2 * σ) + C₂)))) ≤
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := fun k hk ↦ by
    have h := hlow₂ k hk
    rwa [chiInv_hellingerPotential_of_mem_image (himg₂ k hk)] at h
  refine ⟨T₁, T₂, C₁, C₂, hprob_eq, hval_eq, hlow_eq, ?_, ?_⟩
  · set a₁ : ℝ := η * (Δ₁ - 2 * σ)
    have ha₁ : 0 < a₁ := mul_pos hη (by linarith [hσ.2])
    let T₁' : ℕ := max (max T₁ 1) (Nat.ceil (2 * |C₁| / a₁))
    let C_hi : ℝ := 2 / (1 - γ) ^ 2
    refine ⟨T₁', (le_max_right T₁ 1).trans (le_max_left _ _), C_hi,
      by positivity [sub_pos.mpr hγ₁], fun k hk ↦ ?_⟩
    have hkT : T₁ ≤ k := ((le_max_left T₁ 1).trans (le_max_left _ _)).trans hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast ((le_max_right T₁ 1).trans (le_max_left _ _)).trans hk
    have hkC : 2 * |C₁| / a₁ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    have habsC : 2 * |C₁| ≤ (k : ℝ) * a₁ := (div_le_iff₀ ha₁).mp hkC
    have hka_pos : 0 < (k : ℝ) * a₁ := mul_pos (by linarith) ha₁
    have hy_ge : (1 / 2 : ℝ) * ((k : ℝ) * a₁) ≤ (k : ℝ) * a₁ + C₁ := by
      linarith [(abs_le.mp (le_refl |C₁|)).1]
    have hy_pos : 0 < (k : ℝ) * a₁ + C₁ := by linarith
    have hinv_le : ((k : ℝ) * a₁ + C₁)⁻¹ ≤ 2 * (a₁ * (k : ℝ))⁻¹ := by
      rw [show 2 * (a₁ * (k : ℝ))⁻¹ = ((1 / 2 : ℝ) * ((k : ℝ) * a₁))⁻¹ by
        field_simp [ha₁.ne', (show (k : ℝ) ≠ 0 by linarith)]]
      exact inv_anti₀ (by positivity) hy_ge
    have hchi_le := hellinger_chiInv_upper hy_pos
    have hsq_le : ((k : ℝ) * a₁ + C₁)⁻¹ ^ 2 ≤ 4 * (1 / (a₁ * (k : ℝ))) ^ 2 := by
      calc ((k : ℝ) * a₁ + C₁)⁻¹ ^ 2
          ≤ (2 * (a₁ * (k : ℝ))⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
        _ = 4 * (1 / (a₁ * (k : ℝ))) ^ 2 := by rw [one_div]; ring
    have hv := hval_eq k hkT
    rw [show (k : ℝ) * η * (Δ₁ - 2 * σ) = (k : ℝ) * a₁ by dsimp only [a₁]; ring] at hv
    calc ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖
        ≤ (1 / (1 - γ) ^ 2) *
            (1 / (Real.sqrt (1 + ((k : ℝ) * a₁ + C₁) ^ 2) *
              (Real.sqrt (1 + ((k : ℝ) * a₁ + C₁) ^ 2) + ((k : ℝ) * a₁ + C₁)))) := hv
      _ ≤ (1 / (1 - γ) ^ 2) * ((1 / 2 : ℝ) * ((k : ℝ) * a₁ + C₁)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hchi_le (by positivity)
      _ ≤ (1 / (1 - γ) ^ 2) * ((1 / 2 : ℝ) * (4 * (1 / (a₁ * (k : ℝ))) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) (by positivity)
      _ = C_hi * (1 / (η * (Δ₁ - 2 * σ) * (k : ℝ))) ^ 2 := by
          dsimp only [C_hi, a₁]; ring
  · set a₂ : ℝ := η * (Δ₁ + 2 * σ)
    have ha₂ : 0 < a₂ := mul_pos hη (by linarith [hσ.1])
    let T₂' : ℕ := max (max T₂ 1) (Nat.ceil ((1 + |C₂|) / a₂))
    let C_lo : ℝ := Δ / 16
    refine ⟨T₂', (le_max_right T₂ 1).trans (le_max_left _ _), C_lo, by positivity,
      fun k hk ↦ ?_⟩
    have hkT : T₂ ≤ k := ((le_max_left T₂ 1).trans (le_max_left _ _)).trans hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast ((le_max_right T₂ 1).trans (le_max_left _ _)).trans hk
    have hkC : (1 + |C₂|) / a₂ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    have hka_ge : 1 + |C₂| ≤ (k : ℝ) * a₂ := (div_le_iff₀ ha₂).mp hkC
    have hka_pos : 0 < (k : ℝ) * a₂ := by linarith [abs_nonneg C₂]
    have hy_ge1 : 1 ≤ (k : ℝ) * a₂ + C₂ := by linarith [(abs_le.mp (le_refl |C₂|)).1]
    have hy_le2 : (k : ℝ) * a₂ + C₂ ≤ 2 * ((k : ℝ) * a₂) := by
      linarith [(abs_le.mp (le_refl |C₂|)).2, abs_nonneg C₂]
    have hy_pos : 0 < (k : ℝ) * a₂ + C₂ := by linarith
    have hinv_ge : (1 / 2 : ℝ) * (a₂ * (k : ℝ))⁻¹ ≤ ((k : ℝ) * a₂ + C₂)⁻¹ := by
      rw [show (1 / 2 : ℝ) * (a₂ * (k : ℝ))⁻¹ = (2 * ((k : ℝ) * a₂))⁻¹ by
        field_simp [ha₂.ne', (show (k : ℝ) ≠ 0 by linarith)]]
      exact inv_anti₀ hy_pos hy_le2
    have hsq_ge : (1 / 4 : ℝ) * (1 / (a₂ * (k : ℝ))) ^ 2 ≤ ((k : ℝ) * a₂ + C₂)⁻¹ ^ 2 := by
      calc (1 / 4 : ℝ) * (1 / (a₂ * (k : ℝ))) ^ 2
          = ((1 / 2 : ℝ) * (a₂ * (k : ℝ))⁻¹) ^ 2 := by rw [one_div]; ring
        _ ≤ ((k : ℝ) * a₂ + C₂)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hinv_ge 2
    have hchi_ge := hellinger_chiInv_lower hy_ge1
    have hv := hlow_eq k hkT
    rw [show (k : ℝ) * η * (Δ₁ + 2 * σ) = (k : ℝ) * a₂ by dsimp only [a₂]; ring] at hv
    calc C_lo * (1 / (η * (Δ₁ + 2 * σ) * (k : ℝ))) ^ 2
        = Δ * ((1 / 4 : ℝ) * ((1 / 4 : ℝ) * (1 / (a₂ * (k : ℝ))) ^ 2)) := by
          dsimp only [C_lo, a₂]; ring
      _ ≤ Δ * ((1 / 4 : ℝ) * ((k : ℝ) * a₂ + C₂)⁻¹ ^ 2) := by gcongr
      _ ≤ Δ * (1 / (Real.sqrt (1 + ((k : ℝ) * a₂ + C₂) ^ 2) *
            (Real.sqrt (1 + ((k : ℝ) * a₂ + C₂) ^ 2) + ((k : ℝ) * a₂ + C₂)))) := by gcongr
      _ ≤ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := hv

/-- State-dependent local policy convergence rate dichotomy for the Hellinger mapping
(`hellingerPotential`) when $\mathcal{S}_{=1} \neq \varnothing$:
$O((\eta(\Delta_{=1} - 2\sigma)k)^{-2})$ on $\mathcal{S}_{=1}$ versus
$O((\eta(\Delta_{=1} - 2\sigma)^2 k)^{-1})$ on $\mathcal{S}_{>1}$. -/
theorem example_hellinger_policy_rate {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS₁ : (statesEq1 P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | hellingerPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ hellingerPotential η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ)
      (suboptGap P r hγ₀ hγ₁ (nontrivialStates_nonempty_of_statesEq1
        isCase3_hellingerPotential.2 hπ₀ hS₁) / 2)) :
    let Δ₁ := suboptGapEq1 P r hγ₀ hγ₁ hS₁
    (∃ T₁ : ℕ, 1 ≤ T₁ ∧ ∃ C₁ > 0, ∀ k ≥ T₁, ∀ s ∈ statesEq1 P r hγ₀ hγ₁,
      ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
        C₁ * (1 / (η * (Δ₁ - 2 * σ) * (k : ℝ))) ^ 2) ∧
    (∃ T₂ : ℕ, 1 ≤ T₂ ∧ ∃ C₂ > 0, ∀ k ≥ T₂, ∀ s ∈ statesGt1 P r hγ₀ hγ₁,
      ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
        C₂ * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ)))) := by
  classical
  intro Δ₁
  have hS := nontrivialStates_nonempty_of_statesEq1 isCase3_hellingerPotential.2 hπ₀ hS₁
  have hΔ : 0 < suboptGap P r hγ₀ hγ₁ hS := suboptGap_pos P r hγ₀ hγ₁ hS
  have hΔ_le : suboptGap P r hγ₀ hγ₁ hS ≤ Δ₁ :=
    suboptGap_le_suboptGapEq1 P r hγ₀ hγ₁ hS hS₁
  have hΔ₁2σ : 0 < Δ₁ - 2 * σ := by linarith [hσ.2]
  set rate : ℝ := η * (Δ₁ - 2 * σ)
  have hrate : 0 < rate := mul_pos hη hΔ₁2σ
  obtain ⟨T₁, C₁, _, himg₁, hprob₁, hval₁, heq1, hgt1⟩ :=
    case3_policy_convergence_rate isAdmissiblePotential_hellingerPotential
      isCase3_hellingerPotential contDiffOn_hellingerPotential deriv2_hellingerPotential_pos
      hη hr hS₁ hπ₀ hseq hlim hσ
  have hsum := case3_summable_value_error isAdmissiblePotential_hellingerPotential
    isCase3_hellingerPotential hη hr hπ₀ hseq
  let TBase : ℕ := max (max T₁ 1) (max (Nat.ceil (2 * |C₁| / rate)) (Nat.ceil (1 / η)))
  have hTBase_ge1 : 1 ≤ TBase := (le_max_right T₁ 1).trans (le_max_left _ _)
  have hprob_bd (k : ℕ) (hk : TBase ≤ k) (s : S) :
      suboptProb P r hγ₀ hγ₁ (π k) s ≤ 2 * (1 / (rate * (k : ℝ))) ^ 2 := by
    have hkT : T₁ ≤ k := ((le_max_left T₁ 1).trans (le_max_left _ _)).trans hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hTBase_ge1.trans hk
    have hkC : 2 * |C₁| / rate ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hk)
    have habsC : 2 * |C₁| ≤ (k : ℝ) * rate := (div_le_iff₀ hrate).mp hkC
    have hy_ge : (1 / 2 : ℝ) * ((k : ℝ) * rate) ≤ (k : ℝ) * rate + C₁ := by
      linarith [(abs_le.mp (le_refl |C₁|)).1]
    have hy_pos : 0 < (k : ℝ) * rate + C₁ := by
      have : 0 < (k : ℝ) * rate := mul_pos (by linarith) hrate
      linarith
    have hinv_le : ((k : ℝ) * rate + C₁)⁻¹ ≤ 2 * (rate * (k : ℝ))⁻¹ := by
      rw [show 2 * (rate * (k : ℝ))⁻¹ = ((1 / 2 : ℝ) * ((k : ℝ) * rate))⁻¹ by
        field_simp [hrate.ne', (show (k : ℝ) ≠ 0 by linarith)]]
      exact inv_anti₀ (by positivity) hy_ge
    have hp := hprob₁ k hkT s
    rw [chiInv_hellingerPotential_of_mem_image (himg₁ k hkT),
      show (k : ℝ) * η * (Δ₁ - 2 * σ) = (k : ℝ) * rate by dsimp only [rate]; ring] at hp
    calc suboptProb P r hγ₀ hγ₁ (π k) s
        ≤ (1 / 2 : ℝ) * ((k : ℝ) * rate + C₁)⁻¹ ^ 2 :=
          hp.trans (hellinger_chiInv_upper hy_pos)
      _ ≤ (1 / 2 : ℝ) * (2 * (rate * (k : ℝ))⁻¹) ^ 2 := by
          gcongr
      _ = 2 * (1 / (rate * (k : ℝ))) ^ 2 := by rw [one_div]; ring
  have hval_bd (k : ℕ) (hk : TBase ≤ k) (t : ℕ) :
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ ≤
        (1 / 2 : ℝ) * (1 - γ)⁻¹ ^ 2 *
          (((1 / 2 : ℝ) * ((k : ℝ) * rate)) + rate * (t : ℝ))⁻¹ ^ 2 := by
    have hkT : T₁ ≤ k + t :=
      (((le_max_left T₁ 1).trans (le_max_left _ _)).trans hk).trans (Nat.le_add_right k t)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hTBase_ge1.trans hk
    have hkC : 2 * |C₁| / rate ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hk)
    have habsC : 2 * |C₁| ≤ (k : ℝ) * rate := (div_le_iff₀ hrate).mp hkC
    have hden_le :
        (1 / 2 : ℝ) * ((k : ℝ) * rate) + rate * (t : ℝ) ≤ ((k + t : ℕ) : ℝ) * rate + C₁ := by
      push_cast; nlinarith [(abs_le.mp (le_refl |C₁|)).1]
    have hb_pos : 0 < (1 / 2 : ℝ) * ((k : ℝ) * rate) + rate * (t : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      positivity
    have hy_pos : 0 < ((k + t : ℕ) : ℝ) * rate + C₁ := lt_of_lt_of_le hb_pos hden_le
    have hinv_le : (((k + t : ℕ) : ℝ) * rate + C₁)⁻¹ ≤
        (((1 / 2 : ℝ) * ((k : ℝ) * rate)) + rate * (t : ℝ))⁻¹ :=
      inv_anti₀ hb_pos hden_le
    have hv := hval₁ (k + t) hkT
    rw [chiInv_hellingerPotential_of_mem_image (himg₁ (k + t) hkT),
      show ((k + t : ℕ) : ℝ) * η * (Δ₁ - 2 * σ) = ((k + t : ℕ) : ℝ) * rate by
        dsimp only [rate]; ring] at hv
    calc ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖
        ≤ (1 / (1 - γ) ^ 2) *
            ((1 / 2 : ℝ) * (((k + t : ℕ) : ℝ) * rate + C₁)⁻¹ ^ 2) :=
          hv.trans (mul_le_mul_of_nonneg_left (hellinger_chiInv_upper hy_pos) (by positivity))
      _ ≤ (1 / (1 - γ) ^ 2) *
            ((1 / 2 : ℝ) * (((1 / 2 : ℝ) * ((k : ℝ) * rate)) + rate * (t : ℝ))⁻¹ ^ 2) := by
          gcongr
      _ = (1 / 2 : ℝ) * (1 - γ)⁻¹ ^ 2 *
            (((1 / 2 : ℝ) * ((k : ℝ) * rate)) + rate * (t : ℝ))⁻¹ ^ 2 := by
          rw [show (1 / (1 - γ) ^ 2 : ℝ) = (1 - γ)⁻¹ ^ 2 by rw [one_div, inv_pow]]; ring
  have htail_bd (k : ℕ) (hk : TBase ≤ k) :
      η * ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ ≤
        3 * (1 - γ)⁻¹ ^ 2 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ))) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hTBase_ge1.trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    let b : ℝ := (1 / 2 : ℝ) * ((k : ℝ) * rate)
    have hb_pos : 0 < b := by positivity
    obtain ⟨hsum_tail, hle_tail⟩ := tsum_inv_sq_le_integral hb_pos hrate
    have hsum_k : Summable
        (fun t : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖) :=
      ((summable_nat_add_iff k).mpr hsum).congr fun t ↦ by rw [add_comm k t]
    have hsum_shift : Summable (fun t : ℕ ↦ (b + rate * (t : ℝ))⁻¹ ^ 2) :=
      (summable_nat_add_iff 1).mp (hsum_tail.congr fun t ↦ by push_cast; ring_nf)
    have htsum_bd : ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ ≤
        (1 / 2 : ℝ) * (1 - γ)⁻¹ ^ 2 * (b⁻¹ ^ 2 + (rate * b)⁻¹) := by
      calc ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖
          ≤ ∑' t : ℕ, (1 / 2 : ℝ) * (1 - γ)⁻¹ ^ 2 * (b + rate * (t : ℝ))⁻¹ ^ 2 :=
            hsum_k.tsum_le_tsum (hval_bd k hk) (hsum_shift.mul_left _)
        _ = (1 / 2 : ℝ) * (1 - γ)⁻¹ ^ 2 * ∑' t : ℕ, (b + rate * (t : ℝ))⁻¹ ^ 2 := tsum_mul_left
        _ = (1 / 2 : ℝ) * (1 - γ)⁻¹ ^ 2 *
              (b⁻¹ ^ 2 + ∑' t : ℕ, (b + rate * ((t : ℝ) + 1))⁻¹ ^ 2) := by
            rw [hsum_shift.tsum_eq_zero_add]; simp [mul_zero, add_zero]
        _ ≤ (1 / 2 : ℝ) * (1 - γ)⁻¹ ^ 2 * (b⁻¹ ^ 2 + (rate * b)⁻¹) := by gcongr
    have hb_sq : η * b⁻¹ ^ 2 ≤ 4 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ))) := by
      have heq : η * b⁻¹ ^ 2 = (k : ℝ)⁻¹ * (4 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ)))) := by
        dsimp only [b, rate]; field_simp [hη.ne', hΔ₁2σ.ne', hk_pos.ne']; ring
      rw [heq]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hk1) (by positivity)
    have hrb : η * (rate * b)⁻¹ = 2 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ))) := by
      dsimp only [b, rate]; field_simp [hη.ne', hΔ₁2σ.ne', hk_pos.ne']
    have hη_sum : η * (b⁻¹ ^ 2 + (rate * b)⁻¹) ≤
        6 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ))) := by
      rw [mul_add, hrb]; linarith
    calc η * ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖
        ≤ η * ((1 / 2 : ℝ) * (1 - γ)⁻¹ ^ 2 * (b⁻¹ ^ 2 + (rate * b)⁻¹)) :=
          mul_le_mul_of_nonneg_left htsum_bd hη.le
      _ = (1 / 2 : ℝ) * (1 - γ)⁻¹ ^ 2 * (η * (b⁻¹ ^ 2 + (rate * b)⁻¹)) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 - γ)⁻¹ ^ 2 * (6 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ)))) := by gcongr
      _ = 3 * (1 - γ)⁻¹ ^ 2 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ))) := by ring
  refine ⟨⟨TBase, hTBase_ge1, 2, by norm_num, fun k hk s hs ↦ ?_⟩, ?_⟩
  · have hkT : T₁ ≤ k := ((le_max_left T₁ 1).trans (le_max_left _ _)).trans hk
    rw [show η * (Δ₁ - 2 * σ) * (k : ℝ) = rate * (k : ℝ) by dsimp only [rate]]
    exact (heq1 k hkT s hs).1.trans (hprob_bd k hk s)
  · have hgt_rate : ∀ s : S, ∃ Ts : ℕ, ∃ Cs > 0, TBase ≤ Ts ∧ ∀ k ≥ Ts,
        s ∈ statesGt1 P r hγ₀ hγ₁ →
          ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
            Cs * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ))) := by
      intro s
      by_cases hs : s ∈ statesGt1 P r hγ₀ hγ₁
      · obtain ⟨Us, hUs, Ls, hLs, T₃, _, hbd⟩ := hgt1 s hs
        let Cs : ℝ := (Us / Ls) * 2 +
          (6 * Us / Ls ^ 2) * (1 + (Fintype.card A : ℝ)) * (1 - γ)⁻¹ ^ 2
        refine ⟨max TBase T₃, Cs, by positivity, le_max_left _ _, fun k hk _ ↦ ?_⟩
        have hkB : TBase ≤ k := (le_max_left _ _).trans hk
        have hk3 : T₃ ≤ k := (le_max_right _ _).trans hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hTBase_ge1.trans hkB
        have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
        have hkη : 1 ≤ (k : ℝ) * η := by
          have hceil : 1 / η ≤ (k : ℝ) := (Nat.le_ceil _).trans (by
            exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hkB)
          exact (div_le_iff₀ hη).mp hceil
        have hprob_s : suboptProb P r hγ₀ hγ₁ (π k) s ≤
            2 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ))) := by
          have heq_inv : (1 / (rate * (k : ℝ))) ^ 2 =
              ((k : ℝ) * η)⁻¹ * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ))) := by
            dsimp only [rate]; field_simp [hη.ne', hΔ₁2σ.ne', hk_pos.ne']
          calc suboptProb P r hγ₀ hγ₁ (π k) s
              ≤ 2 * (1 / (rate * (k : ℝ))) ^ 2 := hprob_bd k hkB s
            _ = 2 * (((k : ℝ) * η)⁻¹ * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ)))) := by rw [heq_inv]
            _ ≤ 2 * (1 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ)))) := by
                gcongr; exact inv_le_one_of_one_le₀ hkη
            _ = 2 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ))) := by ring
        have h1 : (Us / Ls) * suboptProb P r hγ₀ hγ₁ (π k) s ≤
            (Us / Ls) * (2 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left hprob_s (by positivity)
        have h2 : (2 * Us / Ls ^ 2) * (1 + (Fintype.card A : ℝ)) *
            (η * ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖) ≤
            (2 * Us / Ls ^ 2) * (1 + (Fintype.card A : ℝ)) *
              (3 * (1 - γ)⁻¹ ^ 2 * (1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (htail_bd k hkB) (by positivity)
        have hbd' : ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
            (Us / Ls) * suboptProb P r hγ₀ hγ₁ (π k) s +
              (2 * Us / Ls ^ 2) * (1 + (Fintype.card A : ℝ)) *
                (η * ∑' t : ℕ,
                  ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖) :=
          (hbd k hk3).trans_eq (by ring)
        exact hbd'.trans ((add_le_add h1 h2).trans_eq (by dsimp only [Cs]; ring))
      · exact ⟨TBase, 1, zero_lt_one, le_rfl, fun _ _ h ↦ absurd h hs⟩
    choose Ts Cs hCs_pos hTBase_le hgt_bd using hgt_rate
    obtain ⟨s₀, _⟩ := hS₁
    let T₂ : ℕ := Finset.univ.sup Ts
    let C₂ : ℝ := Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ Cs
    refine ⟨T₂, hTBase_ge1.trans ((hTBase_le s₀).trans (Finset.le_sup (Finset.mem_univ s₀))),
      C₂, lt_of_lt_of_le (hCs_pos s₀) (Finset.le_sup' Cs (Finset.mem_univ s₀)),
      fun k hk s hs ↦ ?_⟩
    have hks : Ts s ≤ k := (Finset.le_sup (Finset.mem_univ s)).trans hk
    have hrate_nn : 0 ≤ 1 / (η * (Δ₁ - 2 * σ) ^ 2 * (k : ℝ)) := by positivity
    exact (hgt_bd s k hks hs).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' Cs (Finset.mem_univ s)) hrate_nn)

end ExampleHellinger

/-! ### 2. Case 4 Example 3.20: Fermi--Dirac Entropy -/

section ExampleFermiDirac

private lemma mem_interior_fermiDiracPotential_iff (x : ℝ) :
    x ∈ interior {z : ℝ | fermiDiracPotential z ≠ ⊤} ↔ x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [interior_dom_fermiDiracPotential]

private lemma inv_exp_add_one_le_exp_neg (y : ℝ) :
    (Real.exp y + 1)⁻¹ ≤ Real.exp (-y) := by
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos y) (by linarith)

private lemma half_exp_neg_le_inv_exp_add_one {y : ℝ} (hy : 0 ≤ y) :
    (1 / 2 : ℝ) * Real.exp (-y) ≤ (Real.exp y + 1)⁻¹ := by
  have he : 1 ≤ Real.exp y := Real.one_le_exp hy
  have he_pos : 0 < Real.exp y := Real.exp_pos y
  rw [Real.exp_neg, show (1 / 2 : ℝ) * (Real.exp y)⁻¹ = (2 * Real.exp y)⁻¹ by ring]
  exact inv_anti₀ (by linarith) (by linarith)

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

/-- Local two-sided value-error bounds for the Fermi--Dirac entropy (`fermiDiracPotential`),
including both exact $(e^y + 1)^{-1}$ bounds from $T(\sigma)$ and local linear exponential
bounds for all sufficiently large $k$. -/
theorem example_fermiDirac_local_value_bounds {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | fermiDiracPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ fermiDiracPotential η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    let Δ := suboptGap P r hγ₀ hγ₁ hS
    let Tσ := localEntranceTime P r hγ₀ hγ₁ π σ
      (exists_norm_optValue_sub_le P r hγ₀ hγ₁ isAdmissiblePotential_fermiDiracPotential
        hη hr hπ₀ hseq hσ.1)
    ∃ C₁ C₂ : ℝ,
      (∀ k ≥ Tσ, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
        (Fintype.card A : ℝ) *
          (2 * (Real.exp ((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁)) + 1)⁻¹)) ∧
      (∀ k ≥ Tσ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
        ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
          (2 * (Real.exp ((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁)) + 1)⁻¹)) ∧
      (∀ k ≥ Tσ, Δ * (Real.exp ((k : ℝ) * η * (Δ + 2 * σ) + C₂) + 1)⁻¹ ≤
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) ∧
      (∃ T₁' : ℕ, Tσ ≤ T₁' ∧ ∀ k ≥ T₁',
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
          (2 * (Fintype.card A : ℝ) / (1 - γ) ^ 2) *
            Real.exp (-((k : ℝ) * (η * (Δ - 2 * σ) / 2)) - C₁ / 2)) ∧
      (∃ T₂' : ℕ, Tσ ≤ T₂' ∧ ∀ k ≥ T₂',
        (Δ / 2) * Real.exp (-((k : ℝ) * η * (Δ + 2 * σ)) - C₂) ≤
          ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  intro Δ Tσ
  have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
  obtain ⟨C₁, C₂, hprob₁, hval₁, hlow₂⟩ :=
    case4_local_value_bounds isAdmissiblePotential_fermiDiracPotential
      isCase4_fermiDiracPotential hη hr hS hπ₀ hseq hσ
  have hprob_eq : ∀ k ≥ Tσ, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
      (Fintype.card A : ℝ) *
        (2 * (Real.exp ((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁)) + 1)⁻¹) :=
    fun k hk s ↦ by
      have h := hprob₁ k hk s
      rwa [phiInv_fermiDiracPotential_eq, chiInv_fermiDiracPotential_eq, ← two_mul] at h
  have hval_eq : ∀ k ≥ Tσ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
      ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
        (2 * (Real.exp ((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁)) + 1)⁻¹) :=
    fun k hk ↦ by
      have h := hval₁ k hk
      rwa [phiInv_fermiDiracPotential_eq, chiInv_fermiDiracPotential_eq, ← two_mul] at h
  have hlow_eq : ∀ k ≥ Tσ, Δ * (Real.exp ((k : ℝ) * η * (Δ + 2 * σ) + C₂) + 1)⁻¹ ≤
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := fun k hk ↦ by
    have h := hlow₂ k hk
    rwa [phiInv_fermiDiracPotential_eq] at h
  refine ⟨C₁, C₂, hprob_eq, hval_eq, hlow_eq, ?_, ?_⟩
  · refine ⟨Tσ, le_rfl, fun k hkT ↦ ?_⟩
    have hexp_le := inv_exp_add_one_le_exp_neg ((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁))
    have hexp_eq :
        Real.exp (-((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁))) =
          Real.exp (-((k : ℝ) * (η * (Δ - 2 * σ) / 2)) - C₁ / 2) := by
      congr 1; ring
    calc ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖
        ≤ ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
            (2 * (Real.exp ((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁)) + 1)⁻¹) :=
          hval_eq k hkT
      _ ≤ ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
            (2 * Real.exp (-((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁)))) := by gcongr
      _ = (2 * (Fintype.card A : ℝ) / (1 - γ) ^ 2) *
            Real.exp (-((k : ℝ) * (η * (Δ - 2 * σ) / 2)) - C₁ / 2) := by
          rw [hexp_eq]; ring
  · set a₂ : ℝ := η * (Δ + 2 * σ)
    have ha₂ : 0 < a₂ := mul_pos hη (by linarith [hσ.1])
    let T₂' : ℕ := max Tσ (Nat.ceil ((-C₂) / a₂))
    refine ⟨T₂', le_max_left _ _, fun k hk ↦ ?_⟩
    have hkT : Tσ ≤ k := (le_max_left _ _).trans hk
    have hkC : (-C₂) / a₂ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right Tσ _).trans hk)
    have hy_nn : 0 ≤ (k : ℝ) * η * (Δ + 2 * σ) + C₂ := by
      have hle : -C₂ ≤ (k : ℝ) * a₂ := (div_le_iff₀ ha₂).mp hkC
      dsimp only [a₂] at hle; linarith
    have hexp_le := half_exp_neg_le_inv_exp_add_one hy_nn
    have hexp_eq :
        Real.exp (-((k : ℝ) * η * (Δ + 2 * σ) + C₂)) =
          Real.exp (-((k : ℝ) * η * (Δ + 2 * σ)) - C₂) := by
      congr 1; ring
    calc (Δ / 2) * Real.exp (-((k : ℝ) * η * (Δ + 2 * σ)) - C₂)
        = Δ * ((1 / 2 : ℝ) * Real.exp (-((k : ℝ) * η * (Δ + 2 * σ) + C₂))) := by
          rw [hexp_eq]; ring
      _ ≤ Δ * (Real.exp ((k : ℝ) * η * (Δ + 2 * σ) + C₂) + 1)⁻¹ := by gcongr
      _ ≤ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := hlow_eq k hkT

/-- Value-error summability and asymptotic policy convergence for the Fermi--Dirac entropy
(`fermiDiracPotential`). -/
theorem example_fermiDirac_policy_convergence {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | fermiDiracPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ fermiDiracPotential η π) :
    Summable (fun k : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) ∧
      ∃ πInf : S → PMF A,
        IsOptimalPolicy P r hγ₀ hγ₁ πInf ∧
        (∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal)) ∧
        (∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0) ∧
        (∀ s ∈ statesEq1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
          (πInf s aStar).toReal = 1) ∧
        (∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
          (πInf s aStar).toReal ∈ Set.Ioo (0 : ℝ) 1) := by
  have hsum := case4_summable_value_error isAdmissiblePotential_fermiDiracPotential
    isCase4_fermiDiracPotential hη hr hπ₀ hseq
  obtain ⟨πInf, hopt, hlim, hsub0, heq1, hgt1⟩ :=
    case4_policy_convergence isAdmissiblePotential_fermiDiracPotential
      isCase4_fermiDiracPotential hη hr hπ₀ hseq
  exact ⟨hsum, πInf, hopt, hlim, hsub0, heq1, fun s hs aStar haStar ↦
    (mem_interior_fermiDiracPotential_iff _).mp (hgt1 s hs aStar haStar)⟩

/-- Unified local exponential policy convergence rate across all states $s \in \mathcal{S}$ for
the Fermi--Dirac entropy (`fermiDiracPotential`):
$\|\pi_k(\cdot \mid s) - \pi_\infty(\cdot \mid s)\|_\infty \le C \exp(-k\eta(\Delta - 2\sigma)/2)$.
-/
theorem example_fermiDirac_policy_rate {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | fermiDiracPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ fermiDiracPotential η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ T : ℕ, ∃ C > 0, ∀ k ≥ T, ∀ s : S,
      ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
        C * Real.exp (-((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) / 2)) := by
  classical
  set Δ := suboptGap P r hγ₀ hγ₁ hS
  have hΔ2σ : 0 < Δ - 2 * σ := by linarith [hσ.2]
  set rate : ℝ := η * (Δ - 2 * σ) / 2
  have hrate_pos : 0 < rate := by positivity
  obtain ⟨C₁, hprob₁, hval₁, heq1, hgt1⟩ :=
    case4_policy_convergence_rate isAdmissiblePotential_fermiDiracPotential
      isCase4_fermiDiracPotential contDiffOn_fermiDiracPotential deriv2_fermiDiracPotential_pos
      hη hr hS hπ₀ hseq hlim hσ
  have hsum := case4_summable_value_error isAdmissiblePotential_fermiDiracPotential
    isCase4_fermiDiracPotential hη hr hπ₀ hseq
  set Tσ := localEntranceTime P r hγ₀ hγ₁ π σ
    (exists_norm_optValue_sub_le P r hγ₀ hγ₁ isAdmissiblePotential_fermiDiracPotential
      hη hr hπ₀ hseq hσ.1)
  let TBase : ℕ := max Tσ (Nat.ceil ((-C₁) / (η * (Δ - 2 * σ))))
  let M : ℝ := 2 * (Fintype.card A : ℝ) * Real.exp (-C₁ / 2)
  have hM_pos : 0 < M := mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos))
    (Real.exp_pos _)
  let MV : ℝ := (2 * (Fintype.card A : ℝ) / (1 - γ) ^ 2) * Real.exp (-C₁ / 2)
  have hprob_exp (k : ℕ) (hk : TBase ≤ k) (s : S) :
      suboptProb P r hγ₀ hγ₁ (π k) s ≤ M * Real.exp (-((k : ℝ) * rate)) := by
    have hkT : Tσ ≤ k := (le_max_left _ _).trans hk
    have hp := hprob₁ k hkT s
    rw [phiInv_fermiDiracPotential_eq, chiInv_fermiDiracPotential_eq, ← two_mul] at hp
    have hexp := inv_exp_add_one_le_exp_neg ((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁))
    have hexp_eq :
        Real.exp (-((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁))) =
          Real.exp (-C₁ / 2) * Real.exp (-((k : ℝ) * rate)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [rate]; ring
    calc suboptProb P r hγ₀ hγ₁ (π k) s
        ≤ (Fintype.card A : ℝ) *
            (2 * Real.exp (-((1 / 2 : ℝ) * ((k : ℝ) * η * (Δ - 2 * σ) + C₁)))) :=
          hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num))
            (Nat.cast_nonneg _))
      _ = M * Real.exp (-((k : ℝ) * rate)) := by rw [hexp_eq]; dsimp only [M]; ring
  have htail_exp (k : ℕ) (hk : TBase ≤ k) :
      ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ ≤
        (MV / (1 - Real.exp (-rate))) * Real.exp (-((k : ℝ) * rate)) := by
    have hsum_k : Summable
        (fun t : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖) :=
      ((summable_nat_add_iff k).mpr hsum).congr fun t ↦ by rw [add_comm k t]
    have hlt1 : Real.exp (-rate) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hrate_pos)
    have hterm_le (t : ℕ) :
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ ≤
          (MV * Real.exp (-((k : ℝ) * rate))) * (Real.exp (-rate)) ^ t := by
      have hkT : Tσ ≤ k + t := ((le_max_left _ _).trans hk).trans (Nat.le_add_right k t)
      have hv := hval₁ (k + t) hkT
      rw [phiInv_fermiDiracPotential_eq, chiInv_fermiDiracPotential_eq, ← two_mul] at hv
      have hexp :=
        inv_exp_add_one_le_exp_neg ((1 / 2 : ℝ) * (((k + t : ℕ) : ℝ) * η * (Δ - 2 * σ) + C₁))
      have hexp_eq :
          Real.exp (-((1 / 2 : ℝ) * (((k + t : ℕ) : ℝ) * η * (Δ - 2 * σ) + C₁))) =
            Real.exp (-C₁ / 2) * Real.exp (-((k : ℝ) * rate)) * (Real.exp (-rate)) ^ t := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [rate]; push_cast; ring
      calc ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖
          ≤ ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
              (2 * Real.exp (-((1 / 2 : ℝ) * (((k + t : ℕ) : ℝ) * η * (Δ - 2 * σ) + C₁)))) :=
            hv.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num))
              (by positivity))
        _ = (MV * Real.exp (-((k : ℝ) * rate))) * (Real.exp (-rate)) ^ t := by
            rw [hexp_eq]; dsimp only [MV]; ring
    calc ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖
        ≤ ∑' t : ℕ, (MV * Real.exp (-((k : ℝ) * rate))) * (Real.exp (-rate)) ^ t :=
          hsum_k.tsum_le_tsum hterm_le
            ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left _)
      _ = (MV * Real.exp (-((k : ℝ) * rate))) * ∑' t : ℕ, (Real.exp (-rate)) ^ t := tsum_mul_left
      _ = (MV / (1 - Real.exp (-rate))) * Real.exp (-((k : ℝ) * rate)) := by
          rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1, div_eq_mul_inv]; ring
  have hgt_rate : ∀ s : S, ∃ Ts : ℕ, ∃ Cs > 0, TBase ≤ Ts ∧ ∀ k ≥ Ts,
      s ∈ statesGt1 P r hγ₀ hγ₁ →
        ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤ Cs * Real.exp (-((k : ℝ) * rate)) := by
    intro s
    by_cases hs : s ∈ statesGt1 P r hγ₀ hγ₁
    · obtain ⟨Us, hUs, Ls, hLs, T₃, _, hbd⟩ := hgt1 s hs
      let Cs : ℝ := (Us / Ls) * M + (2 * η * Us / Ls ^ 2) * (MV / (1 - Real.exp (-rate)))
      have h1me_pos : 0 < 1 - Real.exp (-rate) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hrate_pos))
      have hMV_nn : 0 ≤ MV := by positivity [sub_pos.mpr hγ₁]
      refine ⟨max TBase T₃, Cs, by positivity, le_max_left _ _, fun k hk _ ↦ ?_⟩
      have hkB : TBase ≤ k := (le_max_left _ _).trans hk
      have hk3 : T₃ ≤ k := (le_max_right _ _).trans hk
      have hb1 : (Us / Ls) * suboptProb P r hγ₀ hγ₁ (π k) s ≤
          (Us / Ls) * (M * Real.exp (-((k : ℝ) * rate))) :=
        mul_le_mul_of_nonneg_left (hprob_exp k hkB s) (by positivity)
      have hb2 : (2 * η * Us / Ls ^ 2) *
          ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ ≤
          (2 * η * Us / Ls ^ 2) * ((MV / (1 - Real.exp (-rate))) * Real.exp (-((k : ℝ) * rate))) :=
        mul_le_mul_of_nonneg_left (htail_exp k hkB) (by positivity)
      exact (hbd k hk3).trans ((add_le_add hb1 hb2).trans_eq (by dsimp only [Cs]; ring))
    · exact ⟨TBase, 1, zero_lt_one, le_rfl, fun _ _ h ↦ absurd h hs⟩
  choose Ts Cs _ _ hgt_bd using hgt_rate
  let T : ℕ := max TBase (Finset.univ.sup Ts)
  let C : ℝ := max M (Finset.univ.sup' ⟨Classical.choose hS, Finset.mem_univ _⟩ Cs)
  refine ⟨T, C, lt_of_lt_of_le hM_pos (le_max_left _ _), fun k hk s ↦ ?_⟩
  rw [show (k : ℝ) * η * (Δ - 2 * σ) / 2 = (k : ℝ) * rate by dsimp only [rate]; ring]
  have hkB : TBase ≤ k := (le_max_left _ _).trans hk
  have hkT : Tσ ≤ k := (le_max_left _ _).trans hkB
  have hexp_nn : 0 ≤ Real.exp (-((k : ℝ) * rate)) := (Real.exp_pos _).le
  rcases mem_statesEq1_or_statesGt1 P r hγ₀ hγ₁ s with hs1 | hsgt1
  · exact ((heq1 k hkT s hs1).1.trans (hprob_exp k hkB s)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn)
  · exact (hgt_bd s k (((Finset.le_sup (Finset.mem_univ s)).trans (le_max_right _ _)).trans hk)
      hsgt1).trans (mul_le_mul_of_nonneg_right
        ((Finset.le_sup' Cs (Finset.mem_univ s)).trans (le_max_right _ _)) hexp_nn)

end ExampleFermiDirac

/-! ### 3. Concrete Intended-Domain MDP Non-Vacuity Witnesses (Cases 3 & 4) -/

section NonVacuityWitnesses

/-- Uniform initial distribution $(1/3, 1/3, 1/3)$ on `Fin 3`. -/
def uniformFin3PMF : PMF (Fin 3) :=
  PMF.ofFintype (fun _ : Fin 3 ↦ ENNReal.ofReal (1 / 3)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by norm_num),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num)

lemma uniformFin3PMF_toReal (a : Fin 3) : (uniformFin3PMF a).toReal = 1 / 3 := by
  simp [uniformFin3PMF, PMF.ofFintype_apply]

/-- Transition kernel of a two-state, three-action discounted MDP (`γ = 1/2`) realizing both
unique and multiple optimal-action states ($\mathcal{S}_{=1} \neq \varnothing$ and
$\mathcal{S}_{>1} \neq \varnothing$, as in Grid World A). -/
def mixedP : Bool → Fin 3 → PMF Bool := fun _ _ ↦ PMF.pure true

/-- Reward function of the mixed-regime MDP: at `false`, only action `0` gives reward `1`; at
`true`, both actions `0` and `1` give reward `1`. -/
def mixedR : Bool → Fin 3 → ℝ :=
  fun s a ↦ if s then (if a = 2 then 0 else 1) else (if a = 0 then 1 else 0)

lemma mixedR_mem_Icc (s : Bool) (a : Fin 3) : mixedR s a ∈ Set.Icc (0 : ℝ) 1 := by
  cases s <;> fin_cases a <;> simp [mixedR]

lemma mixed_optValue (s : Bool) :
    optValue mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) s = 2 := by
  have hle : optValue mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) s ≤ 2 := by
    have hmem := optValue_mem_Icc mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) mixedR_mem_Icc s
    linarith [hmem.2, show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num]
  let πStar : Bool → PMF (Fin 3) := fun _ ↦ PMF.pure 0
  have hge : 2 ≤ randPolicyValue mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) πStar s := by
    refine le_randPolicyValue_of_le_randPolicyBellmanOp mixedP mixedR
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) πStar
      (v := fun _ ↦ 2) (fun s' ↦ ?_) s
    rw [randPolicyBellmanOp_apply]
    have hsumA : ∑ a : Fin 3, (πStar s' a).toReal *
          bellmanActionVal mixedP mixedR (1 / 2) (fun _ ↦ 2) s' a =
        bellmanActionVal mixedP mixedR (1 / 2) (fun _ ↦ 2) s' 0 := by
      rw [Finset.sum_eq_single (0 : Fin 3)
        (fun b _ hb ↦ by simp [πStar, PMF.pure_apply, hb])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [πStar]
    rw [hsumA, bellmanActionVal_def]
    have hsumS : ∑ s'' : Bool, (mixedP s' 0 s'').toReal * (2 : ℝ) = 2 := by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hsumS]
    have hr0 : mixedR s' 0 = 1 := by cases s' <;> simp [mixedR]
    linarith
  exact le_antisymm hle (hge.trans (randPolicyValue_le_optValue _ _ _ _ _ _))

lemma mixed_optActionVal (s : Bool) (a : Fin 3) :
    optActionVal mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) s a = mixedR s a + 1 := by
  rw [optActionVal_eq_reward_add]
  have hsum : ∑ s' : Bool, (mixedP s a s').toReal *
      optValue mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) s' = 2 := by
    simp_rw [mixed_optValue, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hsum]; ring

lemma mixed_optActionSet_false :
    optActionSet mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) false = {0} := by
  ext a
  rw [mem_optActionSet_iff, mixed_optActionVal, mixed_optValue]
  fin_cases a <;> norm_num [mixedR]

lemma mixed_optActionSet_true :
    optActionSet mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) true = {0, 1} := by
  ext a
  rw [mem_optActionSet_iff, mixed_optActionVal, mixed_optValue]
  fin_cases a <;> norm_num [mixedR]

lemma mixed_false_mem_statesEq1 :
    false ∈ statesEq1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) := by
  rw [mem_statesEq1_iff, mixed_optActionSet_false, Finset.card_singleton]

lemma mixed_true_mem_statesGt1 :
    true ∈ statesGt1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) := by
  rw [mem_statesGt1_iff, mixed_optActionSet_true, Finset.card_pair (by decide)]
  norm_num

lemma mixed_nontrivialStates_nonempty :
    (nontrivialStates mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty := by
  refine ⟨false, (mem_nontrivialStates_iff _ _ _ _).mpr ?_⟩
  rw [mixed_optActionSet_false]
  intro heq
  have h1 : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := heq ▸ Finset.mem_univ 1
  simp at h1

lemma mixed_suboptGap :
    suboptGap mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) mixed_nontrivialStates_nonempty = 1 := by
  have hgap_at (s : Bool) :
      suboptGapAt mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) s = 1 := by
    have hs_nt : s ∈ nontrivialStates mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) := by
      rw [mem_nontrivialStates_iff]
      cases s
      · rw [mixed_optActionSet_false]; intro heq
        have : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := heq ▸ Finset.mem_univ 1; simp at this
      · rw [mixed_optActionSet_true]; intro heq
        have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := heq ▸ Finset.mem_univ 2; simp at this
    have hne := (suboptActionSet_nonempty_iff _ _ _ _).mpr hs_nt
    rw [suboptGapAt_def, dite_eq_left_of_eq_true (eq_true hne)]
    obtain ⟨a', ha', hmax⟩ := Finset.exists_mem_eq_sup' hne
      (fun a ↦ optActionVal mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) s a)
    rw [hmax, mixed_optValue, mixed_optActionVal]
    rw [mem_suboptActionSet_iff, mem_optActionSet_iff, mixed_optActionVal, mixed_optValue] at ha'
    have hm0 : mixedR s a' = 0 := by
      have h01 : mixedR s a' = 0 ∨ mixedR s a' = 1 := by
        cases s <;> fin_cases a' <;> simp [mixedR]
      rcases h01 with h | h
      · exact h
      · exfalso; apply ha'; rw [h]; norm_num
    rw [hm0]; norm_num
  rw [suboptGap_def]
  obtain ⟨s, _, hmin⟩ := Finset.exists_mem_eq_inf' mixed_nontrivialStates_nonempty
    (suboptGapAt mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  rw [hmin, hgap_at]

/-- Intended-domain non-vacuity witness for Case 3 (`hellingerPotential`) on a discounted MDP
($\gamma = 1/2$) where both $\mathcal{S}_{=1} \neq \varnothing$ (`false`) and
$\mathcal{S}_{>1} \neq \varnothing$ (`true`), jointly inhabiting `case3_policy_convergence_rate`
for both regimes. -/
theorem case3_nonvacuity_mixed_hellinger :
    (statesEq1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty ∧
      (statesGt1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty ∧
      let hπ₀ : ∀ _ : Bool, ∀ a : Fin 3,
          (uniformFin3PMF a).toReal ∈ interior {x : ℝ | hellingerPotential x ≠ ⊤} :=
        fun _ a ↦ by
          rw [interior_dom_hellingerPotential, uniformFin3PMF_toReal]; norm_num
      let π := pmdSeq mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_hellingerPotential 1
        (fun _ ↦ uniformFin3PMF) hπ₀
      ∃ πInf : Bool → PMF (Fin 3),
        IsOptimalPolicy mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) πInf ∧
        (∀ s ∈ statesEq1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1),
          ∃ T₁ : ℕ, 1 ≤ T₁ ∧ ∃ C₁ > 0, ∀ k ≥ T₁,
            ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤ C₁ * (1 / (1 / 2 * (k : ℝ))) ^ 2) ∧
        (∀ s ∈ statesGt1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1),
          ∃ T₂ : ℕ, 1 ≤ T₂ ∧ ∃ C₂ > 0, ∀ k ≥ T₂,
            ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
              C₂ * (1 / ((1 / 2) ^ 2 * (k : ℝ)))) := by
  have hS₁ : (statesEq1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty := ⟨false, mixed_false_mem_statesEq1⟩
  have hSgt : (statesGt1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty := ⟨true, mixed_true_mem_statesGt1⟩
  have hπ₀ : ∀ _ : Bool, ∀ a : Fin 3,
      (uniformFin3PMF a).toReal ∈ interior {x : ℝ | hellingerPotential x ≠ ⊤} := fun _ a ↦ by
    rw [interior_dom_hellingerPotential, uniformFin3PMF_toReal]; norm_num
  let π := pmdSeq mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_hellingerPotential 1
    (fun _ ↦ uniformFin3PMF) hπ₀
  have hseq := isPMDSeq_pmdSeq mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_hellingerPotential 1
    (fun _ ↦ uniformFin3PMF) hπ₀
  obtain ⟨_, πInf, hopt, hlim, _⟩ := example_hellinger_policy_convergence zero_lt_one
    mixedR_mem_Icc hπ₀ hseq
  have hS := nontrivialStates_nonempty_of_statesEq1 isCase3_hellingerPotential.2 hπ₀ hS₁
  have hΔ : suboptGap mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hS = 1 := by
    convert mixed_suboptGap using 2
  have hΔ₁ : suboptGapEq1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hS₁ = 1 := by
    have hle : 1 ≤ suboptGapEq1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hS₁ := by
      have h_le := suboptGap_le_suboptGapEq1 mixedP mixedR
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hS hS₁
      linarith
    have hge : suboptGapEq1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hS₁ ≤ 1 := by
      have h1 := suboptGapEq1_le_suboptGapAt _ _ _ _ hS₁ mixed_false_mem_statesEq1
      have hat : suboptGapAt mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) false = 1 := by
        have hne' : (suboptActionSet mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) false).Nonempty :=
          (suboptActionSet_nonempty_iff _ _ _ _).mpr
            (statesEq1_subset_nontrivialStates _ _ _ _ hS mixed_false_mem_statesEq1)
        rw [suboptGapAt_def, dite_eq_left_of_eq_true (eq_true hne')]
        obtain ⟨a', ha', hmax⟩ := Finset.exists_mem_eq_sup' hne'
          (fun a ↦ optActionVal mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) false a)
        rw [hmax, mixed_optValue, mixed_optActionVal]
        rw [mem_suboptActionSet_iff, mem_optActionSet_iff, mixed_optActionVal, mixed_optValue]
          at ha'
        have hm0 : mixedR false a' = 0 := by
          have h01 : mixedR false a' = 0 ∨ mixedR false a' = 1 := by
            fin_cases a' <;> simp [mixedR]
          rcases h01 with h | h
          · exact h
          · exfalso; apply ha'; rw [h]; norm_num
        rw [hm0]; norm_num
      linarith
    exact le_antisymm hge hle
  have hσ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (suboptGap mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hS / 2) := by
    rw [hΔ]; norm_num
  obtain ⟨⟨T₁, hT₁, C₁, hC₁, hrate1⟩, ⟨T₂, hT₂, C₂, hC₂, hrate2⟩⟩ := example_hellinger_policy_rate
    zero_lt_one mixedR_mem_Icc hS₁ hπ₀ hseq hlim hσ
  refine ⟨hS₁, hSgt, πInf, hopt, fun s hs ↦ ⟨T₁, hT₁, C₁, hC₁, fun k hk ↦ ?_⟩,
      fun s hs ↦ ⟨T₂, hT₂, C₂, hC₂, fun k hk ↦ ?_⟩⟩
  · have h := hrate1 k hk s hs
    rwa [hΔ₁, show (1 : ℝ) * (1 - 2 * (1 / 4 : ℝ)) * (k : ℝ) = 1 / 2 * (k : ℝ) by ring] at h
  · have h := hrate2 k hk s hs
    rwa [hΔ₁, show (1 : ℝ) * (1 - 2 * (1 / 4 : ℝ)) ^ 2 * (k : ℝ) = (1 / 2) ^ 2 * (k : ℝ) by ring]
      at h

/-- Intended-domain non-vacuity witness for Case 4 (`fermiDiracPotential`) on the mixed-regime
discounted MDP ($\gamma = 1/2$). -/
theorem case4_nonvacuity_mixed_fermiDirac :
    let hπ₀ : ∀ _ : Bool, ∀ a : Fin 3,
        (uniformFin3PMF a).toReal ∈ interior {x : ℝ | fermiDiracPotential x ≠ ⊤} :=
      fun _ a ↦ by
        rw [interior_dom_fermiDiracPotential, uniformFin3PMF_toReal]; norm_num
    let π := pmdSeq mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_fermiDiracPotential 1
      (fun _ ↦ uniformFin3PMF) hπ₀
    ∃ πInf : Bool → PMF (Fin 3),
      IsOptimalPolicy mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) πInf ∧
      ∃ T : ℕ, ∃ C > 0, ∀ k ≥ T, ∀ s : Bool,
        ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
          C * Real.exp (-((k : ℝ) * (1 / 4 : ℝ))) := by
  have hπ₀ : ∀ _ : Bool, ∀ a : Fin 3,
      (uniformFin3PMF a).toReal ∈ interior {x : ℝ | fermiDiracPotential x ≠ ⊤} := fun _ a ↦ by
    rw [interior_dom_fermiDiracPotential, uniformFin3PMF_toReal]; norm_num
  let π := pmdSeq mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_fermiDiracPotential 1
    (fun _ ↦ uniformFin3PMF) hπ₀
  have hseq := isPMDSeq_pmdSeq mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_fermiDiracPotential 1
    (fun _ ↦ uniformFin3PMF) hπ₀
  obtain ⟨_, πInf, hopt, hlim, _⟩ := example_fermiDirac_policy_convergence zero_lt_one
    mixedR_mem_Icc hπ₀ hseq
  have hσ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (suboptGap mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) mixed_nontrivialStates_nonempty / 2) := by
    rw [mixed_suboptGap]; norm_num
  obtain ⟨T, C, hC, hrate⟩ := example_fermiDirac_policy_rate zero_lt_one mixedR_mem_Icc
    mixed_nontrivialStates_nonempty hπ₀ hseq hlim hσ
  refine ⟨πInf, hopt, T, C, hC, fun k hk s ↦ ?_⟩
  have h := hrate k hk s
  rwa [mixed_suboptGap, show (k : ℝ) * 1 * (1 - 2 * (1 / 4 : ℝ)) / 2 = (k : ℝ) * (1 / 4 : ℝ) by
    ring] at h

/-- Intended-domain non-vacuity witness for Case 1 (`sqPotential`) on the two-state, three-action
mixed-regime discounted MDP ($\gamma = 1/2$, $\mathcal{S}_{=1} \neq \varnothing$,
$\mathcal{S}_{>1} \neq \varnothing$). -/
theorem case1_nonvacuity_mixed_sqPotential :
    (statesEq1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty ∧
      (statesGt1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty ∧
      ∃ T_ter : ℕ,
        let hπ₀ : ∀ _ : Bool, ∀ a : Fin 3,
            (uniformFin3PMF a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤} :=
          fun _ _ ↦ by rw [interior_dom_sqPotential]; exact Set.mem_univ _
        let π := pmdSeq mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_sqPotential 1
          (fun _ ↦ uniformFin3PMF) hπ₀
        (∀ t ≥ T_ter, π t = π T_ter ∧
          IsOptimalPolicy mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) (π T_ter)) := by
  have hπ₀ : ∀ _ : Bool, ∀ a : Fin 3,
      (uniformFin3PMF a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤} :=
    fun _ _ ↦ by rw [interior_dom_sqPotential]; exact Set.mem_univ _
  obtain ⟨T_ter, hterm, _, _⟩ := case1_finite_time_termination
    isAdmissiblePotential_sqPotential isCase1_sqPotential zero_lt_one mixedR_mem_Icc
    mixed_nontrivialStates_nonempty hπ₀
    (isPMDSeq_pmdSeq mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_sqPotential 1
      (fun _ ↦ uniformFin3PMF) hπ₀)
  exact ⟨⟨false, mixed_false_mem_statesEq1⟩, ⟨true, mixed_true_mem_statesGt1⟩, T_ter, hterm⟩

/-- Intended-domain non-vacuity witness for Case 2 (`shannonPotential`) on the two-state,
three-action mixed-regime discounted MDP ($\gamma = 1/2$, $\mathcal{S}_{=1} \neq \varnothing$,
$\mathcal{S}_{>1} \neq \varnothing$), jointly inhabiting policy convergence, interior optimal
support on $\mathcal{S}_{>1}$, and local exponential policy rate. -/
theorem case2_nonvacuity_mixed_shannon :
    (statesEq1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty ∧
      (statesGt1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty ∧
      let hπ₀ : ∀ _ : Bool, ∀ a : Fin 3,
          (uniformFin3PMF a).toReal ∈ interior {x : ℝ | shannonPotential x ≠ ⊤} :=
        fun _ a ↦ by
          rw [interior_dom_shannonPotential, Set.mem_Ioi, uniformFin3PMF_toReal]; norm_num
      let π := pmdSeq mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_shannonPotential 1
        (fun _ ↦ uniformFin3PMF) hπ₀
      ∃ πInf : Bool → PMF (Fin 3),
        IsOptimalPolicy mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) πInf ∧
        (∀ s ∈ statesGt1 mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1),
          ∀ aStar ∈ optActionSet mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1) s,
            0 < (πInf s aStar).toReal) ∧
        ∃ T : ℕ, ∃ C > 0, ∀ k ≥ T, ∀ s : Bool,
          ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
            C * Real.exp (-((k : ℝ) * (1 / 2 : ℝ))) := by
  have hπ₀ : ∀ _ : Bool, ∀ a : Fin 3,
      (uniformFin3PMF a).toReal ∈ interior {x : ℝ | shannonPotential x ≠ ⊤} := fun _ a ↦ by
    rw [interior_dom_shannonPotential, Set.mem_Ioi, uniformFin3PMF_toReal]; norm_num
  have hseq := isPMDSeq_pmdSeq mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_shannonPotential 1
    (fun _ ↦ uniformFin3PMF) hπ₀
  obtain ⟨_, πInf, hopt, hlim, _, _, hgt1⟩ := example_shannon_policy_convergence zero_lt_one
    mixedR_mem_Icc hπ₀ hseq
  have hσ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (suboptGap mixedP mixedR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) mixed_nontrivialStates_nonempty / 2) := by
    rw [mixed_suboptGap]; norm_num
  obtain ⟨T, C, hC, hrate⟩ := example_shannon_policy_rate zero_lt_one mixedR_mem_Icc
    mixed_nontrivialStates_nonempty hπ₀ hseq hlim hσ
  refine ⟨⟨false, mixed_false_mem_statesEq1⟩, ⟨true, mixed_true_mem_statesGt1⟩, πInf, hopt, hgt1,
    T, C, hC, fun k hk s ↦ ?_⟩
  have h := hrate k hk s
  rwa [mixed_suboptGap, show (k : ℝ) * 1 * (1 - 2 * (1 / 4 : ℝ)) = (k : ℝ) * (1 / 2 : ℝ) by
    ring] at h

/-- Transition kernel of a two-state, three-action discounted MDP (`γ = 1/2`) where every state
admits multiple optimal actions ($\mathcal{S}_{>1} = \mathcal{S}$, as in Grid World B). -/
def multiOptP : Bool → Fin 3 → PMF Bool := fun s _ ↦ PMF.pure (!s)

/-- Reward function of the all-multi-optimal-action MDP: actions `0` and `1` yield `1`, while `2`
yields `0`. -/
def multiOptR : Bool → Fin 3 → ℝ := fun _ a ↦ if a = 2 then 0 else 1

lemma multiOptR_mem_Icc (s : Bool) (a : Fin 3) : multiOptR s a ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases a <;> simp [multiOptR]

lemma multiOpt_optValue (s : Bool) :
    optValue multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) s = 2 := by
  have hle : optValue multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) s ≤ 2 := by
    have hmem := optValue_mem_Icc multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) multiOptR_mem_Icc s
    linarith [hmem.2, show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num]
  let πStar : Bool → PMF (Fin 3) := fun _ ↦ PMF.pure 0
  have hge : 2 ≤ randPolicyValue multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) πStar s := by
    refine le_randPolicyValue_of_le_randPolicyBellmanOp multiOptP multiOptR
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) πStar
      (v := fun _ ↦ 2) (fun s' ↦ ?_) s
    rw [randPolicyBellmanOp_apply]
    have hsumA : ∑ a : Fin 3, (πStar s' a).toReal *
          bellmanActionVal multiOptP multiOptR (1 / 2) (fun _ ↦ 2) s' a =
        bellmanActionVal multiOptP multiOptR (1 / 2) (fun _ ↦ 2) s' 0 := by
      rw [Finset.sum_eq_single (0 : Fin 3)
        (fun b _ hb ↦ by simp [πStar, PMF.pure_apply, hb])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [πStar]
    rw [hsumA, bellmanActionVal_def]
    have hsumS : ∑ s'' : Bool, (multiOptP s' 0 s'').toReal * (2 : ℝ) = 2 := by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hsumS]
    simp [multiOptR]; norm_num
  exact le_antisymm hle (hge.trans (randPolicyValue_le_optValue _ _ _ _ _ _))

lemma multiOpt_optActionVal (s : Bool) (a : Fin 3) :
    optActionVal multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) s a = multiOptR s a + 1 := by
  rw [optActionVal_eq_reward_add]
  have hsum : ∑ s' : Bool, (multiOptP s a s').toReal *
      optValue multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) s' = 2 := by
    simp_rw [multiOpt_optValue, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hsum]; ring

lemma multiOpt_optActionSet (s : Bool) :
    optActionSet multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) s = {0, 1} := by
  ext a
  rw [mem_optActionSet_iff, multiOpt_optActionVal, multiOpt_optValue]
  fin_cases a <;> norm_num [multiOptR]

lemma multiOpt_forall_mem_statesGt1 (s : Bool) :
    s ∈ statesGt1 multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) := by
  rw [mem_statesGt1_iff, multiOpt_optActionSet, Finset.card_pair (by decide)]
  norm_num

lemma multiOpt_nontrivialStates_nonempty :
    (nontrivialStates multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty := by
  refine ⟨false, (mem_nontrivialStates_iff _ _ _ _).mpr ?_⟩
  rw [multiOpt_optActionSet]
  intro heq
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := heq ▸ Finset.mem_univ 2
  simp at h2

/-- Intended-domain non-vacuity witness for Case 3 finite-time termination (`hellingerPotential`)
on a two-state, three-action nontrivial MDP ($\tilde{\mathcal{S}} \neq \varnothing$, $\gamma = 1/2$)
satisfying $\mathcal{S}_{>1} = \mathcal{S}$. -/
theorem case3_nonvacuity_allGt1_hellinger :
    (nontrivialStates multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).Nonempty ∧
      (∀ s : Bool, s ∈ statesGt1 multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)) ∧
      ∃ T_ter : ℕ,
        let hπ₀ : ∀ _ : Bool, ∀ a : Fin 3,
            (uniformFin3PMF a).toReal ∈ interior {x : ℝ | hellingerPotential x ≠ ⊤} :=
          fun _ a ↦ by
            rw [interior_dom_hellingerPotential, uniformFin3PMF_toReal]; norm_num
        let π := pmdSeq multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_hellingerPotential 1
          (fun _ ↦ uniformFin3PMF) hπ₀
        (∀ t ≥ T_ter, π t = π T_ter ∧
          IsOptimalPolicy multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) (π T_ter)) := by
  have hπ₀ : ∀ _ : Bool, ∀ a : Fin 3,
      (uniformFin3PMF a).toReal ∈ interior {x : ℝ | hellingerPotential x ≠ ⊤} := fun _ a ↦ by
    rw [interior_dom_hellingerPotential, uniformFin3PMF_toReal]; norm_num
  have hseq := isPMDSeq_pmdSeq multiOptP multiOptR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) isAdmissiblePotential_hellingerPotential 1
    (fun _ ↦ uniformFin3PMF) hπ₀
  obtain ⟨T_ter, hterm⟩ := example_hellinger_finite_time_termination zero_lt_one
    multiOptR_mem_Icc multiOpt_forall_mem_statesGt1 hπ₀ hseq
  exact ⟨multiOpt_nontrivialStates_nonempty, multiOpt_forall_mem_statesGt1, T_ter, hterm⟩

end NonVacuityWitnesses

end Papers.arxiv_2607_11626
