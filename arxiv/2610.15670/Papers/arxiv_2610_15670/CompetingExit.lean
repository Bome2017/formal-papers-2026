module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borsotti, "The entry-exit function
   and nilpotent corrections in multidimensional slow-fast systems", arXiv:2610.15670,
   https://arxiv.org/abs/2610.15670. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2610_15670.Asymptotics
public import Papers.arxiv_2610_15670.CompetingODE
public import Papers.arxiv_2610_15670.Defs
public import Papers.arxiv_2610_15670.UniformC1

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Competing Spectral Families: Finite-`ε` Exit Point and Asymptotic Shift

Existence, uniqueness, ODE formulation, convergence, and leading `ε log (1 / ε)` / `O(ε)`
asymptotic expansion of the finite-`ε` multibranch exit point `y_E^ε`, formalized in Lean with
standard axioms.

## Main declarations

* `CompetingNilpotentSystem.existsUnique_trueExitPoint_on_Icc`: unique root `y_ε ∈ [y₁, Y]`
  of `‖competingFastProfile ...‖ = ‖x₀‖` for small `ε > 0`.
* `CompetingNilpotentSystem.trueExitPoint`, `trueExitPoint_def`, `trueExitPoint_spec`,
  `tendsto_trueExitPoint`, `trueExitPoint_eq_on_Icc`: canonical finite-`ε` exit point `y_E^ε`
  and its convergence `y_E^ε → y_E`.
* `CompetingNilpotentSystem.existsUnique_trueExitPoint_ode`: ODE realization of `y_E^ε` and the
  exit time `t_E = ψ(y_E^ε, ε; y₀) / ε`.
* `CompetingNilpotentSystem.trueExitPoint_asymptotic`: asymptotic formula
  `y_E^ε = y_E - exitShiftCoeff * ε * log (1 / ε) + O(ε)` (`\eqref{eq:real_exit}`).
* General and unique-dominant-branch dichotomies separating the `O(ε)` regime (`d_j = 0`) from
  the genuine `ε log (1 / ε)` shift (`0 < d_j`).

## Source correspondence

Corresponds to the finite-`ε` exit-point analysis of Section 3 of Jacopo Borsotti,
*The entry-exit function and nilpotent corrections in multidimensional slow-fast systems*,
`arXiv:2610.15670`: `\eqref{eq:real_exit}` and the multibranch exit-shift dichotomy.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2610_15670

namespace CompetingNilpotentSystem

/-! ## Uniform multi-block bounds and Taylor/shift helpers -/

/-- Extracts a common positive threshold across a nonempty finset for monotone-downward
predicates. -/
theorem finset_exists_min_pos {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {P : α → ℝ → Prop} (hmono : ∀ a ∈ s, ∀ {x y : ℝ}, 0 < x → x ≤ y → P a y → P a x)
    (h : ∀ a ∈ s, ∃ ε > 0, P a ε) : ∃ ε > 0, ∀ a ∈ s, P a ε := by
  classical
  let εfn : α → ℝ := fun a ↦ if ha : a ∈ s then (h a ha).choose else 1
  have hε_pos : 0 < s.inf' hs εfn := by
    rw [Finset.lt_inf'_iff]; intro a ha; dsimp [εfn]; rw [dite_eq_left ha]
    exact (h a ha).choose_spec.1
  refine ⟨s.inf' hs εfn, hε_pos, fun a ha ↦ ?_⟩
  have hle : s.inf' hs εfn ≤ εfn a := Finset.inf'_le εfn ha
  dsimp [εfn] at hle; rw [dite_eq_left ha] at hle
  exact hmono a ha hε_pos hle (h a ha).choose_spec.2

/-- Uniform `C¹`, remainder, and derivative bounds across all active blocks of `sys` on
`[y₁, sys.Y]`. -/
theorem exists_unif_competing_bounds_on_Icc {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y₁ : ℝ} (hy₁ : y₁ ∈ Ioc sys.y₀ sys.Y) :
    ∃ ε₁ > 0, ∃ m_g > 0, ∃ M_g > 0, ∃ C_u ≥ 0,
      Icc sys.y₀ sys.Y ×ˢ Icc (-ε₁) ε₁ ⊆ sys.U ∧
      (∀ y ∈ Icc sys.y₀ sys.Y, ∀ ε ∈ Icc (-ε₁) ε₁, m_g ≤ sys.g y ε ∧ sys.g y ε ≤ M_g) ∧
      (∀ ε ∈ Icc (-ε₁) ε₁, ContinuousOn (fun s ↦ sys.g s ε) (Icc sys.y₀ sys.Y)) ∧
      (∀ j : Fin r, ∀ ε ∈ Icc (-ε₁) ε₁,
        ContinuousOn (fun s ↦ sys.lam j s ε) (Icc sys.y₀ sys.Y)) ∧
      (∀ j ∈ sys.activeBlocks, ∀ y ∈ Icc sys.y₀ sys.Y, ∀ ε ∈ Icc (-ε₁) ε₁,
        |sys.lam j y ε| ≤ C_u ∧ |sys.lam j y ε - sys.lam j y 0| ≤ C_u * |ε| ∧
        |phiInt (sys.lam j) sys.g sys.y₀ y ε - phiInt (sys.lam j) sys.g sys.y₀ y 0| ≤
          C_u * |ε|) ∧
      (∀ j ∈ sys.activeBlocks, ∀ y ∈ Icc y₁ sys.Y, ∀ ε ∈ Ioc 0 ε₁,
        |logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j) -
          (phiInt (sys.lam j) sys.g sys.y₀ y 0 / ε +
            (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * Real.log (1 / ε))| ≤ C_u ∧
        |nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)| ≤ C_u) := by
  classical
  obtain ⟨ε_g, hε_g, m_g, hm_g, M_g, hM_g, _, _, hrect_g, hg_bounds, hg_cont, _⟩ :=
    exists_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      sys.contDiffOn_g sys.g_pos
  let P (j : Fin r) (ε : ℝ) : Prop := ∃ C ≥ 0,
    (∀ y ∈ Icc sys.y₀ sys.Y, ∀ ε' ∈ Icc (-ε) ε,
      |sys.lam j y ε'| ≤ C ∧ |sys.lam j y ε' - sys.lam j y 0| ≤ C * |ε'| ∧
      |phiInt (sys.lam j) sys.g sys.y₀ y ε' - phiInt (sys.lam j) sys.g sys.y₀ y 0| ≤
        C * |ε'|) ∧
    (∀ y ∈ Icc y₁ sys.Y, ∀ ε' ∈ Ioc 0 ε,
      |logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ y ε' (sys.x₀ j) -
        (phiInt (sys.lam j) sys.g sys.y₀ y 0 / ε' +
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * Real.log (1 / ε'))| ≤ C ∧
      |nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε' (sys.x₀ j)| ≤ C)
  have heach : ∀ j ∈ sys.activeBlocks, ∃ ε > 0, P j ε := by
    intro j hj; have hj_ne := (sys.mem_activeBlocks j).mp hj
    obtain ⟨M_l, _, _, _, L_l, _, hM_b, _, hL_b⟩ :=
      exists_lipschitz_uncurry_on_Icc_prod sys.y₀_lt_Y.le hε_g hrect_g (sys.contDiffOn_lam j)
    obtain ⟨ε_p, hε_p, _, _, _, _, C_p, _, _, _, _, _, _, _, hphi_b, _⟩ :=
      exists_phiInt_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
        (sys.contDiffOn_lam j) sys.contDiffOn_g sys.g_pos
    obtain ⟨ε_r, hε_r, C_r, _, hrem⟩ :=
      exists_logNormRatio_phiZero_remainder_bound_on_Icc sys.y₀_lt_Y hy₁ sys.isOpen_U
        sys.Icc_prod_zero_subset_U (sys.contDiffOn_lam j) sys.contDiffOn_g sys.g_pos
        (sys.isNilpotent_N j) hj_ne
    obtain ⟨ε_d, hε_d, _, _, _, _, C_d, _, _, _, _, hder⟩ :=
      exists_nilpotentDerivRemainder_bound_on_Icc sys.y₀_lt_Y hy₁ sys.isOpen_U
        sys.Icc_prod_zero_subset_U sys.contDiffOn_g sys.g_pos (sys.isNilpotent_N j) hj_ne
    refine ⟨min (min ε_g ε_p) (min ε_r ε_d), lt_min (lt_min hε_g hε_p) (lt_min hε_r hε_d),
      max (max M_l L_l) (max C_p (max C_r C_d)), by positivity,
      fun y hy ε' hε' ↦ ?_, fun y hy ε' hε' ↦ ?_⟩
    · have hε'_g := Icc_subset_Icc (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
        ((min_le_left _ _).trans (min_le_left _ _)) hε'
      have hε'_p := Icc_subset_Icc (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _)))
        ((min_le_left _ _).trans (min_le_right _ _)) hε'
      have hL_0 : |sys.lam j y ε' - sys.lam j y 0| ≤ L_l * |ε'| := by
        simpa only [sub_zero] using hL_b y hy ε' hε'_g 0 ⟨by linarith, hε_g.le⟩
      refine ⟨(hM_b y hy ε' hε'_g).trans ((le_max_left _ _).trans (le_max_left _ _)),
        hL_0.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
          (abs_nonneg _)),
        (hphi_b y hy ε' hε'_p).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))⟩
    · exact ⟨(hrem y hy ε' ⟨hε'.1, hε'.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
        (hder y hy ε' ⟨hε'.1, hε'.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  obtain ⟨ε_act, hε_act, hunif⟩ := finset_exists_min_pos sys.activeBlocks sys.activeBlocks_nonempty
    (fun j _ x y _ hxy ⟨C, hC, h1, h2⟩ ↦ ⟨C, hC,
      fun s hs ε' hε' ↦ h1 s hs ε' (Icc_subset_Icc (neg_le_neg hxy) hxy hε'),
      fun s hs ε' hε' ↦ h2 s hs ε' ⟨hε'.1, hε'.2.trans hxy⟩⟩) heach
  let Cfn : Fin r → ℝ := fun j ↦ if hj : j ∈ sys.activeBlocks then (hunif j hj).choose else 0
  let C_u : ℝ := sys.activeBlocks.sup' sys.activeBlocks_nonempty Cfn
  have hC_u : 0 ≤ C_u := by
    obtain ⟨j0, hj0⟩ := sys.activeBlocks_nonempty
    have h0 : 0 ≤ Cfn j0 := by
      dsimp [Cfn]; rw [dite_eq_left hj0]; exact (hunif j0 hj0).choose_spec.1
    exact h0.trans (Finset.le_sup' Cfn hj0)
  let ε₁ := min ε_g ε_act
  have hsub_g : Icc (-ε₁) ε₁ ⊆ Icc (-ε_g) ε_g :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsub_act : Icc (-ε₁) ε₁ ⊆ Icc (-ε_act) ε_act :=
    Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hrect : Icc sys.y₀ sys.Y ×ˢ Icc (-ε₁) ε₁ ⊆ sys.U :=
    (prod_mono Subset.rfl hsub_g).trans hrect_g
  refine ⟨ε₁, lt_min hε_g hε_act, m_g, hm_g, M_g, hM_g, C_u, hC_u, hrect,
    fun y hy ε hε ↦ hg_bounds y hy ε (hsub_g hε), fun ε hε ↦ hg_cont ε (hsub_g hε),
    fun j ε hε ↦ ((sys.contDiffOn_lam j).continuousOn.mono hrect).comp
      (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hε⟩,
    fun j hj y hy ε hε ↦ ?_, fun j hj y hy ε hε ↦ ?_⟩
  · have hC_le : (hunif j hj).choose ≤ C_u := by
      have hle := Finset.le_sup' Cfn hj; dsimp [Cfn] at hle; rwa [dite_eq_left hj] at hle
    have h := (hunif j hj).choose_spec.2.1 y hy ε (hsub_act hε)
    exact ⟨h.1.trans hC_le, h.2.1.trans (mul_le_mul_of_nonneg_right hC_le (abs_nonneg _)),
      h.2.2.trans (mul_le_mul_of_nonneg_right hC_le (abs_nonneg _))⟩
  · have hC_le : (hunif j hj).choose ≤ C_u := by
      have hle := Finset.le_sup' Cfn hj; dsimp [Cfn] at hle; rwa [dite_eq_left hj] at hle
    have h := (hunif j hj).choose_spec.2.2 y hy ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
    exact ⟨h.1.trans hC_le, h.2.trans hC_le⟩

/-- Second-order Taylor expansion of `y ↦ phiInt (sys.lam j) sys.g sys.y₀ y 0` around any
point `s₀ ∈ [sys.y₀, sys.Y]`. -/
theorem exists_phiInt_taylor_at {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {ε_u m_g M_g : ℝ} (hε_u : 0 < ε_u) (hm_g : 0 < m_g)
    (hrect : Icc sys.y₀ sys.Y ×ˢ Icc (-ε_u) ε_u ⊆ sys.U)
    (hg_bounds : ∀ y ∈ Icc sys.y₀ sys.Y, ∀ ε ∈ Icc (-ε_u) ε_u, m_g ≤ sys.g y ε ∧ sys.g y ε ≤ M_g)
    (j : Fin r) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc sys.y₀ sys.Y) :
    ∃ L ≥ 0, ∀ y ∈ Icc sys.y₀ sys.Y,
      |phiInt (sys.lam j) sys.g sys.y₀ y 0 - phiInt (sys.lam j) sys.g sys.y₀ s₀ 0 -
        (sys.lam j s₀ 0 / sys.g s₀ 0) * (y - s₀)| ≤ (L / 2) * (y - s₀) ^ 2 := by
  have hV := contDiffOn_uncurry_div (sys.contDiffOn_lam j) sys.contDiffOn_g hrect
    (fun p hp ↦ (hm_g.trans_le (hg_bounds p.1 hp.1 p.2 hp.2).1).ne')
  change ContDiffOn ℝ 1 (Function.uncurry fun y ε ↦ sys.lam j y ε / sys.g y ε)
    (Icc sys.y₀ sys.Y ×ˢ Icc (-ε_u) ε_u) at hV
  obtain ⟨_, _, L_y, hL_y, _, _, _, hLip, _⟩ := exists_lipschitz_uncurry_on_Icc_prod
    sys.y₀_lt_Y.le hε_u Subset.rfl hV
  have hc : ContinuousOn (fun s ↦ sys.lam j s 0 / sys.g s 0) (Icc sys.y₀ sys.Y) :=
    (sys.continuousOn_lam_zero j).div sys.continuousOn_g_zero fun s hs ↦ (sys.g_pos s hs).ne'
  refine ⟨L_y, hL_y, fun y hy ↦ ?_⟩
  have htay := exists_integral_taylor_order_two hs₀ hc
    (fun s hs ↦ hLip s hs s₀ hs₀ 0 ⟨by linarith, hε_u.le⟩) hy
  have hsub : ∫ s in s₀..y, sys.lam j s 0 / sys.g s 0 =
      phiInt (sys.lam j) sys.g sys.y₀ y 0 - phiInt (sys.lam j) sys.g sys.y₀ s₀ 0 := by
    have hadd := phiInt_add (left_mem_Icc.mpr sys.y₀_lt_Y.le) hs₀ hy
      (sys.continuousOn_lam_zero j) sys.continuousOn_g_zero fun s hs ↦ (sys.g_pos s hs).ne'
    simp only [phiInt_def] at hadd ⊢; linarith
  rwa [hsub] at htay

/-- Upgrades a bound `|y ε - (y₀ - c * ε * log (1 / ε))| ≤ K₁ * ε + K₂ * (y ε - y₀) ^ 2` with
`y ε → y₀` as `ε → 0⁺` into `y ε - (y₀ - c * ε * log (1 / ε)) = O(ε)`. -/
theorem isBigO_sub_shift_of_ineq {y : ℝ → ℝ} {y₀ c K₁ K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (htend : Tendsto y (𝓝[>] 0) (𝓝 y₀))
    (hineq : ∀ᶠ ε in 𝓝[>] 0, |y ε - (y₀ - c * ε * Real.log (1 / ε))| ≤
      K₁ * ε + K₂ * (y ε - y₀) ^ 2) :
    (fun ε ↦ y ε - (y₀ - c * ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
  have hlog_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ Real.log (1 / ε) := by
    filter_upwards [Ioc_mem_nhdsGT (div_pos one_pos (Real.exp_pos 1))] with ε hε
    have hexp_le : Real.exp 1 ≤ 1 / ε := (le_div_iff₀ hε.1).mpr
      (by have h := (le_div_iff₀ (Real.exp_pos 1)).mp hε.2; linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have hhalf_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K₂ * |y ε - y₀| ≤ 1 / 2 := by
    have hsub : Tendsto (fun ε ↦ K₂ * |y ε - y₀|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self, abs_zero, mul_zero] using
        (((htend.sub_const y₀).abs).const_mul K₂)
    exact hsub (Iic_mem_nhds (by norm_num))
  have hbig_log : (fun ε ↦ y ε - y₀) =O[𝓝[>] 0] (fun ε ↦ ε * Real.log (1 / ε)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨2 * (|c| + |K₁| + 1), ?_⟩
    filter_upwards [hineq, hlog_ev, hhalf_ev, self_mem_nhdsWithin] with
      ε hε hlog hhalf (hεp : 0 < ε)
    have hlog_nn : 0 ≤ Real.log (1 / ε) := by linarith
    have htri : |y ε - y₀| ≤
        |y ε - (y₀ - c * ε * Real.log (1 / ε))| + |c * ε * Real.log (1 / ε)| := by
      have hsub : y ε - y₀ =
          (y ε - (y₀ - c * ε * Real.log (1 / ε))) + (-(c * ε * Real.log (1 / ε))) := by ring
      rw [hsub]; simpa only [abs_neg] using abs_add_le
        (y ε - (y₀ - c * ε * Real.log (1 / ε))) (-(c * ε * Real.log (1 / ε)))
    have h_abs_c : |c * ε * Real.log (1 / ε)| = |c| * (ε * Real.log (1 / ε)) := by
      rw [abs_mul, abs_mul, abs_of_pos hεp, abs_of_nonneg hlog_nn, mul_assoc]
    have hsq : K₂ * (y ε - y₀) ^ 2 ≤ (1 / 2) * |y ε - y₀| := by
      rw [← sq_abs, sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)
    have h1 : |y ε - y₀| ≤ |c| * (ε * Real.log (1 / ε)) + K₁ * ε + (1 / 2) * |y ε - y₀| := by
      linarith [h_abs_c ▸ htri]
    have hK1_le : K₁ * ε ≤ |K₁| * (ε * Real.log (1 / ε)) := by
      calc K₁ * ε ≤ |K₁| * ε := mul_le_mul_of_nonneg_right (le_abs_self K₁) hεp.le
        _ ≤ |K₁| * (ε * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hεp.le hlog) (abs_nonneg _)
    have hprod_nn : 0 ≤ ε * Real.log (1 / ε) := mul_nonneg hεp.le hlog_nn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hprod_nn]; linarith
  have hsq_o := isLittleO_sq_div_eps_of_isBigO_eps_mul_log_inv hbig_log
  have hsq_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (y ε - y₀) ^ 2 ≤ ε := by
    filter_upwards [(Asymptotics.isLittleO_iff.mp hsq_o) (by norm_num : (0 : ℝ) < 1),
      self_mem_nhdsWithin] with ε hε (hεp : 0 < ε)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_div,
      abs_of_nonneg (sq_nonneg _), abs_of_pos hεp, div_le_one hεp] at hε
    exact hε
  rw [Asymptotics.isBigO_iff]; refine ⟨|K₁| + K₂, ?_⟩
  filter_upwards [hineq, hsq_ev, self_mem_nhdsWithin] with ε hε hsq (hεp : 0 < ε)
  dsimp only [id]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hεp]
  exact (hε.trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self K₁) hεp.le)
    (mul_le_mul_of_nonneg_left hsq hK₂))).trans_eq (by ring)

private theorem norm_sq_le_of_phi_le {n : ℕ} {lam g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ y ε : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ≠ 0) (hε : 0 < ε) (hlog : 0 ≤ Real.log (1 / ε)) {A C : ℝ} {D : ℕ}
    (hrem : |logNormRatio lam g N y₀ y ε x₀ -
      (phiInt lam g y₀ y 0 / ε + (nilpotentOrder N x₀ : ℝ) * Real.log (1 / ε))| ≤ C)
    (hphi : phiInt lam g y₀ y 0 ≤ A) (hd : nilpotentOrder N x₀ ≤ D) :
    ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ ^ 2 ≤
      ‖x₀‖ ^ 2 * Real.exp (2 * (A / ε + (D : ℝ) * Real.log (1 / ε) + C)) := by
  rw [norm_nilpotentFastProfile_sq_eq _ _ _ _ _ _ hx₀]
  refine mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ zero_lt_two.le)) (sq_nonneg _)
  have h1 := (abs_le.mp hrem).2
  have h2 := div_le_div_of_nonneg_right hphi hε.le
  have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hd) hlog
  linarith

private theorem norm_sq_ge_of_phi_ge {n : ℕ} {lam g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ y ε : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ≠ 0) (hε : 0 < ε) (hlog : 0 ≤ Real.log (1 / ε)) {A C : ℝ}
    (hrem : |logNormRatio lam g N y₀ y ε x₀ -
      (phiInt lam g y₀ y 0 / ε + (nilpotentOrder N x₀ : ℝ) * Real.log (1 / ε))| ≤ C)
    (hphi : A ≤ phiInt lam g y₀ y 0) :
    ‖x₀‖ ^ 2 * Real.exp (2 * (A / ε - C)) ≤ ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ ^ 2 := by
  rw [norm_nilpotentFastProfile_sq_eq _ _ _ _ _ _ hx₀]
  refine mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ zero_lt_two.le)) (sq_nonneg _)
  have h1 := (abs_le.mp hrem).1
  have h2 := div_le_div_of_nonneg_right hphi hε.le
  have h3 : 0 ≤ (nilpotentOrder N x₀ : ℝ) * Real.log (1 / ε) :=
    mul_nonneg (Nat.cast_nonneg _) hlog
  linarith

private theorem tendsto_exp_neg_div_eps_mul_log_zero {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ Real.exp (-a / ε + b * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 0) := by
  have htend : Tendsto (fun ε : ℝ ↦ -a + b * (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 (-a)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := -a)).add (tendsto_eps_mul_log_inv_nhdsGT_zero.const_mul b)
  have hneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -a / ε + b * Real.log (1 / ε) ≤ (-a / 2) / ε := by
    filter_upwards [htend (Iic_mem_nhds (by linarith : -a < -a / 2)), self_mem_nhdsWithin]
      with ε hε (hεp : 0 < ε)
    have hdiv := div_le_div_of_nonneg_right hε hεp.le
    rwa [show (-a + b * (ε * Real.log (1 / ε))) / ε = -a / ε + b * Real.log (1 / ε) by
      field_simp [hεp.ne']] at hdiv
  have hexp_bound : Tendsto (fun ε : ℝ ↦ Real.exp ((-a / 2) / ε)) (𝓝[>] 0) (𝓝 0) := by
    have hinv := Tendsto.const_mul_atTop_of_neg (by linarith : -a / 2 < 0) tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_exp_atBot.comp hinv).congr fun ε ↦ by simp [div_eq_mul_inv]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (hneg.mono fun _ h ↦ Real.exp_le_exp.mpr h) hexp_bound

private theorem exists_exitPoint_window {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y₁ : ℝ} (hy₁ : y₁ ∈ Ioo sys.y₀ sys.exitPoint) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀,
      Icc (sys.exitPoint - δ) (sys.exitPoint + δ) ⊆ Ioo y₁ sys.Y ∧
      ∃ c_lam > 0, ∃ η > 0,
        (∀ j ∈ sys.dominantBlocks, ∀ y ∈ Icc (sys.exitPoint - δ) (sys.exitPoint + δ),
          c_lam ≤ sys.lam j y 0 ∧ -(η / 4) ≤ phiInt (sys.lam j) sys.g sys.y₀ y 0) ∧
        (∀ k ∈ sys.activeBlocks \ sys.dominantBlocks,
          ∀ y ∈ Icc (sys.exitPoint - δ) (sys.exitPoint + δ),
          phiInt (sys.lam k) sys.g sys.y₀ y 0 ≤ -(η / 2)) := by
  classical
  let y_E := sys.exitPoint; let M := sys.dominantBlocks; let S := sys.activeBlocks
  let η : ℝ := if h : (S \ M).Nonempty then
    -(S \ M).sup' h fun k ↦ phiInt (sys.lam k) sys.g sys.y₀ y_E 0 else 1
  have hη_pos : 0 < η := by
    by_cases h : (S \ M).Nonempty
    · simp only [η, dite_eq_left h]
      obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_sup' h
        fun k ↦ phiInt (sys.lam k) sys.g sys.y₀ y_E 0
      rw [hk_eq, neg_pos]; have hk_mem := Finset.mem_sdiff.mp hk
      have hle := sys.le_phiMax hk_mem.1 y_E
      dsimp only [y_E] at hle; rw [sys.phiMax_exitPoint] at hle
      exact lt_of_le_of_ne hle fun h0 ↦ hk_mem.2 ((sys.mem_dominantBlocks k).mpr ⟨hk_mem.1, h0⟩)
    · simp [η, h]
  have hy_E_mem : y_E ∈ Icc sys.y₀ sys.Y := Ioo_subset_Icc_self sys.exitPoint_mem_Ioo_y₀
  have hnhds : Icc sys.y₀ sys.Y ∈ 𝓝 y_E :=
    Icc_mem_nhds sys.exitPoint_mem_Ioo_y₀.1 sys.exitPoint_mem_Ioo_y₀.2
  have h_lam_each : ∀ j ∈ M, ∃ δ > 0, ∃ c > 0,
      ∀ y ∈ Icc (y_E - δ) (y_E + δ), c ≤ sys.lam j y 0 := by
    intro j hj
    have hc := (continuousWithinAt_iff_continuousAt hnhds).mp
      ((sys.continuousOn_lam_zero j).continuousWithinAt hy_E_mem)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc.eventually (Ici_mem_nhds
      (by linarith [(sys.exitPoint_mem_Ioo_mu_of_mem_dominantBlocks hj).2] :
        sys.lam j y_E 0 / 2 < sys.lam j y_E 0)))
    refine ⟨δ / 2, half_pos hδ, sys.lam j y_E 0 / 2,
      half_pos (sys.exitPoint_mem_Ioo_mu_of_mem_dominantBlocks hj).2, fun y hy ↦ hball ?_⟩
    exact Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  obtain ⟨δ_l, hδ_l, h_lunif⟩ := finset_exists_min_pos M sys.dominantBlocks_nonempty
    (fun j _ x y _ _ ⟨c, hc, h⟩ ↦ ⟨c, hc, fun s hs ↦ h s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
    h_lam_each
  let cfn : Fin r → ℝ := fun j ↦ if hj : j ∈ M then (h_lunif j hj).choose else 1
  let c_lam := M.inf' sys.dominantBlocks_nonempty cfn
  have hc_lam : 0 < c_lam := (Finset.lt_inf'_iff sys.dominantBlocks_nonempty).mpr fun j hj ↦ by
    dsimp [cfn]; rw [dite_eq_left hj]; exact (h_lunif j hj).choose_spec.1
  have hFin_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨sys.activeBlocks_nonempty.choose, Finset.mem_univ _⟩
  have h_phi_each : ∀ j : Fin r, ∃ δ > 0, ∀ y ∈ Icc (y_E - δ) (y_E + δ),
      |phiInt (sys.lam j) sys.g sys.y₀ y 0 - phiInt (sys.lam j) sys.g sys.y₀ y_E 0| ≤ η / 4 := by
    intro j
    have hc := (continuousWithinAt_iff_continuousAt hnhds).mp
      ((sys.continuousOn_phiInt_zero j).continuousWithinAt hy_E_mem)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (hc.eventually (Metric.closedBall_mem_nhds (phiInt (sys.lam j) sys.g sys.y₀ y_E 0)
        (by linarith : 0 < η / 4)))
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ Real.dist_eq .. ▸ Metric.mem_closedBall.mp ?_⟩
    exact hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]))
  obtain ⟨δ_p, hδ_p, h_punif⟩ := finset_exists_min_pos (Finset.univ : Finset (Fin r)) hFin_ne
    (fun j _ x y _ _ h s hs ↦ h s ⟨by linarith [hs.1], by linarith [hs.2]⟩) (fun j _ ↦ h_phi_each j)
  let δ₀ := min (min ((y_E - y₁) / 2) ((sys.Y - y_E) / 2)) (min δ_l δ_p)
  refine ⟨δ₀, lt_min (lt_min (half_pos (sub_pos.mpr hy₁.2))
      (half_pos (sub_pos.mpr sys.exitPoint_mem_Ioo_y₀.2))) (lt_min hδ_l hδ_p),
    fun δ hδ ↦ ⟨fun y hy ↦ ?_, c_lam, hc_lam, η, hη_pos, ?_, ?_⟩⟩
  · have h1 : δ ≤ (y_E - y₁) / 2 := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : δ ≤ (sys.Y - y_E) / 2 := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨by linarith [hy.1, hy₁.2], by linarith [hy.2, sys.exitPoint_mem_Ioo_y₀.2]⟩
  · intro j hj y hy
    have hdl : δ ≤ δ_l := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdp : δ ≤ δ_p := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hcl : c_lam ≤ (h_lunif j hj).choose := by
      have hle := Finset.inf'_le cfn hj; dsimp [cfn] at hle; rwa [dite_eq_left hj] at hle
    have hp := (abs_le.mp (h_punif j (Finset.mem_univ j) y
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)).1
    rw [((sys.mem_dominantBlocks j).mp hj).2, sub_zero] at hp
    exact ⟨hcl.trans ((h_lunif j hj).choose_spec.2 y ⟨by linarith [hy.1], by linarith [hy.2]⟩), hp⟩
  · intro k hk y hy
    have hdp : δ ≤ δ_p := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hne : (S \ M).Nonempty := ⟨k, hk⟩
    have hsup : phiInt (sys.lam k) sys.g sys.y₀ y_E 0 ≤ -η := by
      simp only [η, dite_eq_left hne, neg_neg]
      exact Finset.le_sup' (fun j ↦ phiInt (sys.lam j) sys.g sys.y₀ y_E 0) hk
    have hp := (abs_le.mp (h_punif k (Finset.mem_univ k) y
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)).2
    linarith

private theorem sum_nonDominant_norm_sq_le {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y ε C_u η : ℝ} {D_max : ℕ} (hε : 0 < ε)
    (hlog : 0 ≤ Real.log (1 / ε))
    (hD : ∀ k ∈ sys.activeBlocks \ sys.dominantBlocks, nilpotentOrder (sys.N k) (sys.x₀ k) ≤ D_max)
    (hrem : ∀ k ∈ sys.activeBlocks,
      |logNormRatio (sys.lam k) sys.g (sys.N k) sys.y₀ y ε (sys.x₀ k) -
        (phiInt (sys.lam k) sys.g sys.y₀ y 0 / ε +
          (nilpotentOrder (sys.N k) (sys.x₀ k) : ℝ) * Real.log (1 / ε))| ≤ C_u)
    (hSM : ∀ k ∈ sys.activeBlocks \ sys.dominantBlocks,
      phiInt (sys.lam k) sys.g sys.y₀ y 0 ≤ -(η / 2)) :
    ∑ k ∈ sys.activeBlocks \ sys.dominantBlocks,
        ‖nilpotentFastProfile (sys.lam k) sys.g (sys.N k) sys.y₀ y ε (sys.x₀ k)‖ ^ 2 ≤
      (sys.activeBlocks.card : ℝ) * ‖sys.x₀‖ ^ 2 *
        Real.exp (-(η / ε) + 2 * (D_max : ℝ) * Real.log (1 / ε) + 2 * C_u) := by
  have hterm : ∀ k ∈ sys.activeBlocks \ sys.dominantBlocks,
      ‖nilpotentFastProfile (sys.lam k) sys.g (sys.N k) sys.y₀ y ε (sys.x₀ k)‖ ^ 2 ≤
        ‖sys.x₀‖ ^ 2 * Real.exp (-(η / ε) + 2 * (D_max : ℝ) * Real.log (1 / ε) + 2 * C_u) := by
    intro k hk; have hk_act := (Finset.mem_sdiff.mp hk).1
    have hle := norm_sq_le_of_phi_le ((sys.mem_activeBlocks k).mp hk_act) hε hlog (hrem k hk_act)
      (hSM k hk) (hD k hk)
    have hk_x0 : ‖sys.x₀ k‖ ^ 2 ≤ ‖sys.x₀‖ ^ 2 := by
      rw [sys.norm_sq_x₀_activeBlocks]; exact Finset.single_le_sum (f := fun j ↦ ‖sys.x₀ j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) hk_act
    refine (hle.trans (mul_le_mul_of_nonneg_right hk_x0 (Real.exp_pos _).le)).trans_eq ?_
    congr 2; ring
  have hcard : ((sys.activeBlocks \ sys.dominantBlocks).card : ℝ) ≤ sys.activeBlocks.card :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  calc ∑ k ∈ sys.activeBlocks \ sys.dominantBlocks, _
      ≤ ((sys.activeBlocks \ sys.dominantBlocks).card : ℝ) * (‖sys.x₀‖ ^ 2 *
          Real.exp (-(η / ε) + 2 * (D_max : ℝ) * Real.log (1 / ε) + 2 * C_u)) :=
        (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (sys.activeBlocks.card : ℝ) * ‖sys.x₀‖ ^ 2 *
          Real.exp (-(η / ε) + 2 * (D_max : ℝ) * Real.log (1 / ε) + 2 * C_u) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)) (Real.exp_pos _).le

private theorem trueExit_deriv_pos {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {j₀ : Fin r} (hj₀ : j₀ ∈ sys.dominantBlocks)
    {y ε ε_u m_g M_g C_u c_lam η x_min_sq : ℝ} {D_max : ℕ}
    (hε : 0 < ε) (hε_le_u : ε ≤ ε_u) (hlog : 0 ≤ Real.log (1 / ε))
    (hx_min_sq : 0 < x_min_sq) (hm_g : 0 < m_g) (hM_g : 0 < M_g) (hC_u : 0 ≤ C_u)
    (hc_lam : 0 < c_lam)
    (hg_y : m_g ≤ sys.g y ε ∧ sys.g y ε ≤ M_g)
    (hM_prop : ∀ j ∈ sys.dominantBlocks, c_lam ≤ sys.lam j y 0 ∧
      -(η / 4) ≤ phiInt (sys.lam j) sys.g sys.y₀ y 0)
    (hSM_prop : ∀ k ∈ sys.activeBlocks \ sys.dominantBlocks,
      phiInt (sys.lam k) sys.g sys.y₀ y 0 ≤ -(η / 2))
    (hlam_lip : ∀ j ∈ sys.activeBlocks,
      |sys.lam j y ε| ≤ C_u ∧ |sys.lam j y ε - sys.lam j y 0| ≤ C_u * |ε|)
    (hrem_der : ∀ j ∈ sys.activeBlocks,
      |logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j) -
        (phiInt (sys.lam j) sys.g sys.y₀ y 0 / ε +
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * Real.log (1 / ε))| ≤ C_u ∧
      |nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)| ≤ C_u)
    (hD : ∀ k ∈ sys.activeBlocks \ sys.dominantBlocks, nilpotentOrder (sys.N k) (sys.x₀ k) ≤ D_max)
    (hx0_j₀ : x_min_sq ≤ ‖sys.x₀ j₀‖ ^ 2) (hL_eps : C_u * ε ≤ c_lam / 2)
    (hCd_eps : C_u * ε ≤ c_lam / (4 * M_g))
    (hexp_sm : Real.exp (-(η / 2) / ε + (2 * (D_max : ℝ)) * Real.log (1 / ε)) <
      (c_lam / (4 * M_g)) / (((sys.activeBlocks.card : ℝ) + 1) * (‖sys.x₀‖ ^ 2 / x_min_sq) *
        Real.exp (4 * C_u) * (C_u / m_g + ε_u * C_u + 1))) :
    0 < ∑ j ∈ sys.activeBlocks, 2 * ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε
      (sys.x₀ j)‖ ^ 2 * (sys.lam j y ε / (ε * sys.g y ε) +
        nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)) := by
  let M := sys.dominantBlocks; let S := sys.activeBlocks
  let c₁ := c_lam / (4 * M_g); let M_ratio := C_u / m_g + ε_u * C_u
  have hM_ratio_nn : 0 ≤ M_ratio + 1 :=
    add_nonneg (add_nonneg (div_nonneg hC_u hm_g.le)
      (mul_nonneg (hε.le.trans hε_le_u) hC_u)) zero_le_one
  have hM_ratio_pos : 0 < M_ratio + 1 := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_left (add_nonneg (div_nonneg hC_u hm_g.le)
      (mul_nonneg (hε.le.trans hε_le_u) hC_u)))
  let B_sm := ((S.card : ℝ) + 1) * (‖sys.x₀‖ ^ 2 / x_min_sq) * Real.exp (4 * C_u) * (M_ratio + 1)
  have hc₁ : 0 < c₁ := div_pos hc_lam (mul_pos (by norm_num) hM_g)
  have hB_sm : 0 < B_sm := mul_pos (mul_pos (mul_pos (by positivity)
    (div_pos (sq_pos_of_pos (norm_pos_iff.mpr sys.x₀_ne_zero)) hx_min_sq))
    (Real.exp_pos _)) hM_ratio_pos
  have hj₀_act : j₀ ∈ S := ((sys.mem_dominantBlocks j₀).mp hj₀).1
  have hj₀_ne : sys.x₀ j₀ ≠ 0 := (sys.mem_activeBlocks j₀).mp hj₀_act
  have hM_term : ∀ j ∈ M, c₁ ≤ sys.lam j y ε / sys.g y ε +
      ε * nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j) := by
    intro j hj; have hj_act := ((sys.mem_dominantBlocks j).mp hj).1
    have hlam0 := (hM_prop j hj).1
    have hlip := (abs_le.mp (hlam_lip j hj_act).2).1; rw [abs_of_pos hε] at hlip
    have hgs : 0 < sys.g y ε := hm_g.trans_le hg_y.1
    have hdiv : c_lam / (2 * M_g) ≤ sys.lam j y ε / sys.g y ε := calc
      c_lam / (2 * M_g) = (c_lam / 2) / M_g := by ring
      _ ≤ (c_lam / 2) / sys.g y ε := div_le_div_of_nonneg_left (half_pos hc_lam).le hgs hg_y.2
      _ ≤ sys.lam j y ε / sys.g y ε := div_le_div_of_nonneg_right (by linarith) hgs.le
    have hrem := (abs_le.mp (hrem_der j hj_act).2).1
    have heps_rem : -(c_lam / (4 * M_g)) ≤
        ε * nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j) := by
      have hmul := mul_le_mul_of_nonneg_left hrem hε.le; linarith [mul_comm C_u ε]
    have : c₁ = c_lam / (2 * M_g) - c_lam / (4 * M_g) := by dsimp [c₁]; ring
    linarith
  have hSM_term : ∀ k ∈ S \ M, |sys.lam k y ε / sys.g y ε +
      ε * nilpotentDerivRemainder sys.g (sys.N k) sys.y₀ y ε (sys.x₀ k)| ≤ M_ratio + 1 := by
    intro k hk; have hk_act := (Finset.mem_sdiff.mp hk).1
    have hdiv_le : |sys.lam k y ε / sys.g y ε| ≤ C_u / m_g := by
      rw [abs_div, abs_of_pos (hm_g.trans_le hg_y.1)]
      exact div_le_div₀ hC_u (hlam_lip k hk_act).1 hm_g hg_y.1
    have hrem_le : |ε * nilpotentDerivRemainder sys.g (sys.N k) sys.y₀ y ε (sys.x₀ k)| ≤
        (ε_u * C_u) := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul hε_le_u (hrem_der k hk_act).2 (abs_nonneg _) (hε.le.trans hε_le_u)
    exact ((abs_add_le _ _).trans (add_le_add hdiv_le hrem_le)).trans (by dsimp [M_ratio]; linarith)
  have hj0_lb : x_min_sq * Real.exp (-(η / 2) / ε - 2 * C_u) ≤
      ‖nilpotentFastProfile (sys.lam j₀) sys.g (sys.N j₀) sys.y₀ y ε (sys.x₀ j₀)‖ ^ 2 := by
    have hsq := norm_sq_ge_of_phi_ge hj₀_ne hε hlog (hrem_der j₀ hj₀_act).1 (hM_prop j₀ hj₀).2
    exact ((mul_le_mul_of_nonneg_right hx0_j₀ (Real.exp_pos _).le).trans hsq).trans_eq'
      (by congr 2; ring)
  have hj0_pos :
      0 < ‖nilpotentFastProfile (sys.lam j₀) sys.g (sys.N j₀) sys.y₀ y ε (sys.x₀ j₀)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (nilpotentFastProfile_ne_zero _ _ _ _ _ _ hj₀_ne))
  have hM_sum_lb :
      c₁ * ‖nilpotentFastProfile (sys.lam j₀) sys.g (sys.N j₀) sys.y₀ y ε (sys.x₀ j₀)‖ ^ 2 ≤
        ∑ j ∈ M, ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ^ 2 *
          (sys.lam j y ε / sys.g y ε +
            ε * nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)) := by
    have h1 : c₁ * ‖nilpotentFastProfile (sys.lam j₀) sys.g (sys.N j₀) sys.y₀ y ε (sys.x₀ j₀)‖ ^ 2 ≤
        ‖nilpotentFastProfile (sys.lam j₀) sys.g (sys.N j₀) sys.y₀ y ε (sys.x₀ j₀)‖ ^ 2 *
          (sys.lam j₀ y ε / sys.g y ε +
            ε * nilpotentDerivRemainder sys.g (sys.N j₀) sys.y₀ y ε (sys.x₀ j₀)) := by
      rw [mul_comm c₁]; exact mul_le_mul_of_nonneg_left (hM_term j₀ hj₀) (sq_nonneg _)
    exact h1.trans (Finset.single_le_sum
      (f := fun j ↦ ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ^ 2 *
        (sys.lam j y ε / sys.g y ε +
          ε * nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)))
      (fun j hj ↦ mul_nonneg (sq_nonneg _) (hc₁.le.trans (hM_term j hj))) hj₀)
  have hSM_sum_ub : -(c₁ * ‖nilpotentFastProfile (sys.lam j₀) sys.g (sys.N j₀) sys.y₀ y ε
      (sys.x₀ j₀)‖ ^ 2) < ∑ k ∈ S \ M, ‖nilpotentFastProfile (sys.lam k) sys.g (sys.N k)
      sys.y₀ y ε (sys.x₀ k)‖ ^ 2 * (sys.lam k y ε / sys.g y ε +
        ε * nilpotentDerivRemainder sys.g (sys.N k) sys.y₀ y ε (sys.x₀ k)) := by
    have hsum_k := sum_nonDominant_norm_sq_le sys hε hlog hD
      (fun k hk ↦ (hrem_der k hk).1) hSM_prop
    have hE := (mul_lt_mul_of_pos_left hexp_sm hB_sm).trans_eq (mul_div_cancel₀ c₁ hB_sm.ne')
    have hexp_eq : Real.exp (-(η / ε) + 2 * (D_max : ℝ) * Real.log (1 / ε) + 2 * C_u) =
        Real.exp (4 * C_u) * Real.exp (-(η / 2) / ε + 2 * (D_max : ℝ) * Real.log (1 / ε)) *
          Real.exp (-(η / 2) / ε - 2 * C_u) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hB_le : (S.card : ℝ) * (‖sys.x₀‖ ^ 2 / x_min_sq) * Real.exp (4 * C_u) *
        Real.exp (-(η / 2) / ε + 2 * (D_max : ℝ) * Real.log (1 / ε)) * (M_ratio + 1) ≤
        B_sm * Real.exp (-(η / 2) / ε + 2 * (D_max : ℝ) * Real.log (1 / ε)) := by
      have hcard : (S.card : ℝ) ≤ (S.card : ℝ) + 1 := by linarith
      have hpart : (S.card : ℝ) * (‖sys.x₀‖ ^ 2 / x_min_sq) * Real.exp (4 * C_u) *
          (M_ratio + 1) ≤ B_sm := by
        dsimp only [B_sm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (Real.exp_pos _).le) hM_ratio_nn
      rw [show (S.card : ℝ) * (‖sys.x₀‖ ^ 2 / x_min_sq) * Real.exp (4 * C_u) *
          Real.exp (-(η / 2) / ε + 2 * (D_max : ℝ) * Real.log (1 / ε)) * (M_ratio + 1) =
          ((S.card : ℝ) * (‖sys.x₀‖ ^ 2 / x_min_sq) * Real.exp (4 * C_u) * (M_ratio + 1)) *
            Real.exp (-(η / 2) / ε + 2 * (D_max : ℝ) * Real.log (1 / ε)) by ring]
      exact mul_le_mul_of_nonneg_right hpart (Real.exp_pos _).le
    have hsum_abs : |∑ k ∈ S \ M, ‖nilpotentFastProfile (sys.lam k) sys.g (sys.N k) sys.y₀ y ε
        (sys.x₀ k)‖ ^ 2 * (sys.lam k y ε / sys.g y ε +
          ε * nilpotentDerivRemainder sys.g (sys.N k) sys.y₀ y ε (sys.x₀ k))| <
        c₁ * ‖nilpotentFastProfile (sys.lam j₀) sys.g (sys.N j₀) sys.y₀ y ε (sys.x₀ j₀)‖ ^ 2 := calc
      |∑ k ∈ S \ M, _| ≤ ∑ k ∈ S \ M, |‖nilpotentFastProfile (sys.lam k) sys.g (sys.N k) sys.y₀ y ε
          (sys.x₀ k)‖ ^ 2 * (sys.lam k y ε / sys.g y ε +
            ε * nilpotentDerivRemainder sys.g (sys.N k) sys.y₀ y ε (sys.x₀ k))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S \ M, ‖nilpotentFastProfile (sys.lam k) sys.g (sys.N k) sys.y₀ y ε
          (sys.x₀ k)‖ ^ 2 * (M_ratio + 1) :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hSM_term k hk) (sq_nonneg _)
      _ ≤ (S.card : ℝ) * ‖sys.x₀‖ ^ 2 * Real.exp (-(η / ε) + 2 * (D_max : ℝ) * Real.log (1 / ε) +
            2 * C_u) * (M_ratio + 1) := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum_k hM_ratio_nn
      _ ≤ B_sm * Real.exp (-(η / 2) / ε + 2 * (D_max : ℝ) * Real.log (1 / ε)) *
            ‖nilpotentFastProfile (sys.lam j₀) sys.g (sys.N j₀) sys.y₀ y ε (sys.x₀ j₀)‖ ^ 2 := by
        rw [hexp_eq]
        have h1 : (S.card : ℝ) * ‖sys.x₀‖ ^ 2 * (Real.exp (4 * C_u) *
            Real.exp (-(η / 2) / ε + 2 * (D_max : ℝ) * Real.log (1 / ε)) *
            Real.exp (-(η / 2) / ε - 2 * C_u)) * (M_ratio + 1) =
            ((S.card : ℝ) * (‖sys.x₀‖ ^ 2 / x_min_sq) * Real.exp (4 * C_u) *
              Real.exp (-(η / 2) / ε + 2 * (D_max : ℝ) * Real.log (1 / ε)) * (M_ratio + 1)) *
              (x_min_sq * Real.exp (-(η / 2) / ε - 2 * C_u)) := by field_simp [hx_min_sq.ne']
        rw [h1]; exact mul_le_mul hB_le hj0_lb (by positivity) (by positivity)
      _ < c₁ * ‖nilpotentFastProfile (sys.lam j₀) sys.g (sys.N j₀) sys.y₀ y ε (sys.x₀ j₀)‖ ^ 2 :=
        mul_lt_mul_of_pos_right hE hj0_pos
    linarith [(abs_lt.mp hsum_abs).1]
  have hM_sub : M ⊆ S := fun j hj ↦ ((sys.mem_dominantBlocks j).mp hj).1
  have hsplit := (Finset.sum_sdiff hM_sub (f := fun j ↦ ‖nilpotentFastProfile (sys.lam j) sys.g
    (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ^ 2 * (sys.lam j y ε / sys.g y ε +
      ε * nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)))).symm
  have hfac : (∑ j ∈ S, 2 * ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε
      (sys.x₀ j)‖ ^ 2 * (sys.lam j y ε / (ε * sys.g y ε) +
        nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j))) =
      (2 / ε) * ∑ j ∈ S, ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε
        (sys.x₀ j)‖ ^ 2 * (sys.lam j y ε / sys.g y ε +
          ε * nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hε.ne']
  rw [hfac, hsplit]; exact mul_pos (div_pos zero_lt_two hε) (by linarith)

/-! ## Existence, uniqueness, and ODE formulation of `trueExitPoint` -/

private theorem existsUnique_trueExitPoint_near_exitPoint {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y₁ : ℝ} (hy₁ : y₁ ∈ Ioo sys.y₀ sys.exitPoint) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀,
      Icc (sys.exitPoint - δ) (sys.exitPoint + δ) ⊆ Ioo y₁ sys.Y ∧
      ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
        (∃! y_ε ∈ Icc y₁ sys.Y,
          ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀‖ = ‖sys.x₀‖) ∧
        (∀ y_ε ∈ Icc y₁ sys.Y,
          ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀‖ = ‖sys.x₀‖ →
          y_ε ∈ Ioo (sys.exitPoint - δ) (sys.exitPoint + δ)) := by
  obtain ⟨δ₀, hδ₀, hwin⟩ := sys.exists_exitPoint_window hy₁
  obtain ⟨ε_u, hε_u, m_g, hm_g, M_g, hM_g, C_u, hC_u, _, hg_bounds, hg_cont, hlam_cont,
      hlam_lip, hrem_der⟩ :=
    sys.exists_unif_competing_bounds_on_Icc ⟨hy₁.1, (hy₁.2.trans sys.exitPoint_mem_Ioo_y₀.2).le⟩
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨hwin_sub, c_lam, hc_lam, η, hη_pos, hM_prop, hSM_prop⟩ := hwin δ hδ
  refine ⟨hwin_sub, ?_⟩
  have h_left_sub : Icc y₁ (sys.exitPoint - δ) ⊆ Ioo sys.y₀ sys.exitPoint :=
    fun y hy ↦ ⟨hy₁.1.trans_le hy.1, hy.2.trans_lt (sub_lt_self sys.exitPoint hδ.1)⟩
  obtain ⟨y_left, hy_left_mem, hy_left_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨y₁, left_mem_Icc.mpr (hwin_sub (left_mem_Icc.mpr (by linarith [hδ.1]))).1.le⟩
    (sys.continuousOn_phiMax.mono fun y hy ↦
      Ioo_subset_Icc_self ⟨(h_left_sub hy).1, (h_left_sub hy).2.trans sys.exitPoint_mem_Ioo_y₀.2⟩)
  let η₁ : ℝ := -sys.phiMax y_left
  have hη₁ : 0 < η₁ := neg_pos.mpr
    (sys.phiMax_neg_of_lt_exitPoint (h_left_sub hy_left_mem).1 (h_left_sub hy_left_mem).2)
  obtain ⟨j₀, hj₀⟩ := sys.dominantBlocks_nonempty
  have hj₀_act : j₀ ∈ sys.activeBlocks := ((sys.mem_dominantBlocks j₀).mp hj₀).1
  have hj₀_ne : sys.x₀ j₀ ≠ 0 := (sys.mem_activeBlocks j₀).mp hj₀_act
  have hμj₀ : sys.μ j₀ < sys.exitPoint :=
    (sys.exitPoint_mem_Ioo_mu_of_mem_dominantBlocks hj₀).1.1
  have hy_E_plus : sys.exitPoint + δ ∈ Ioo sys.exitPoint sys.Y :=
    ⟨lt_add_of_pos_right sys.exitPoint hδ.1, (hwin_sub (right_mem_Icc.mpr (by linarith [hδ.1]))).2⟩
  let η₂ : ℝ := phiInt (sys.lam j₀) sys.g sys.y₀ (sys.exitPoint + δ) 0
  have hη₂ : 0 < η₂ := by
    have hlt := (phiInt_strictMonoOn_of_sign (sys.y₀_lt_μ j₀) (sys.continuousOn_lam_zero j₀)
      sys.continuousOn_g_zero sys.g_pos (sys.sign_lam j₀))
      ⟨hμj₀.le, sys.exitPoint_mem_Ioo_y₀.2.le⟩ ⟨(hμj₀.trans hy_E_plus.1).le, hy_E_plus.2.le⟩
      hy_E_plus.1
    dsimp only at hlt; rwa [((sys.mem_dominantBlocks j₀).mp hj₀).2] at hlt
  let D_max : ℕ := sys.activeBlocks.sup' sys.activeBlocks_nonempty
    fun j ↦ nilpotentOrder (sys.N j) (sys.x₀ j)
  let c₁ : ℝ := c_lam / (4 * M_g)
  have hc₁ : 0 < c₁ := div_pos hc_lam (mul_pos (by norm_num) hM_g)
  let x_min_sq : ℝ := sys.activeBlocks.inf' sys.activeBlocks_nonempty fun j ↦ ‖sys.x₀ j‖ ^ 2
  have hx_min_sq : 0 < x_min_sq := (Finset.lt_inf'_iff sys.activeBlocks_nonempty).mpr fun j hj ↦
    sq_pos_of_pos (norm_pos_iff.mpr ((sys.mem_activeBlocks j).mp hj))
  let B_sm : ℝ := ((sys.activeBlocks.card : ℝ) + 1) * (‖sys.x₀‖ ^ 2 / x_min_sq) *
    Real.exp (4 * C_u) * (C_u / m_g + ε_u * C_u + 1)
  have hB_sm : 0 < B_sm := mul_pos (mul_pos (mul_pos (by positivity)
    (div_pos (sq_pos_of_pos (norm_pos_iff.mpr sys.x₀_ne_zero)) hx_min_sq))
    (Real.exp_pos _)) (by positivity)
  have h2_tend : Tendsto (fun ε : ℝ ↦ C_u * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul C_u
  have h_log_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (D_max : ℝ) * (ε * Real.log (1 / ε)) + C_u * ε ≤ η₁ / 2 :=
    ((by simpa only [mul_zero, add_zero] using
      (tendsto_eps_mul_log_inv_nhdsGT_zero.const_mul (D_max : ℝ)).add h2_tend :
      Tendsto (fun ε : ℝ ↦ (D_max : ℝ) * (ε * Real.log (1 / ε)) + C_u * ε) (𝓝[>] 0) (𝓝 0))
      (Iic_mem_nhds (by linarith)))
  have h_right_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖sys.x₀‖ ^ 2 < ‖sys.x₀ j₀‖ ^ 2 * Real.exp (2 * (η₂ / ε - C_u)) := by
    have hdiv := Tendsto.const_mul_atTop zero_lt_two
      (tendsto_atTop_add_const_right _ (-C_u) (tendsto_inv_nhdsGT_zero.const_mul_atTop hη₂))
    have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (2 * (η₂ / ε - C_u))) (𝓝[>] 0) atTop :=
      (Real.tendsto_exp_atTop.comp hdiv).congr fun ε ↦ by
        dsimp; rw [div_eq_mul_inv, sub_eq_add_neg]
    exact (Tendsto.const_mul_atTop (sq_pos_of_pos (norm_pos_iff.mpr hj₀_ne)) hexp)
      (Filter.eventually_gt_atTop _)
  have h_exp_sm_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.exp (-(η / 2) / ε + (2 * (D_max : ℝ)) * Real.log (1 / ε)) < c₁ / B_sm :=
    (tendsto_exp_neg_div_eps_mul_log_zero (a := η / 2) (b := 2 * (D_max : ℝ))
      (half_pos hη_pos)) (Iio_mem_nhds (div_pos hc₁ hB_sm))
  have h2_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C_u * ε ≤ min (c_lam / 2) (c_lam / (4 * M_g)) :=
    h2_tend (Iic_mem_nhds (lt_min (half_pos hc_lam) hc₁))
  have h_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ∈ Ioc 0 (min ε_u 1) ∧ C_u * ε ≤ min (c_lam / 2) (c_lam / (4 * M_g)) ∧
      (D_max : ℝ) * (ε * Real.log (1 / ε)) + C_u * ε ≤ η₁ / 2 ∧
      ‖sys.x₀‖ ^ 2 < ‖sys.x₀ j₀‖ ^ 2 * Real.exp (2 * (η₂ / ε - C_u)) ∧
      Real.exp (-(η / 2) / ε + (2 * (D_max : ℝ)) * Real.log (1 / ε)) < c₁ / B_sm :=
    Filter.Eventually.and (Ioc_mem_nhdsGT (lt_min hε_u zero_lt_one))
      (h2_ev.and (h_log_ev.and (h_right_ev.and h_exp_sm_ev)))
  obtain ⟨r_ev, hr_ev, h_ev⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h_all
  refine ⟨r_ev / 2, half_pos hr_ev, fun ε hε ↦ ?_⟩
  rcases h_ev ⟨hε.1, hε.2.trans_lt (half_lt_self hr_ev)⟩ with
    ⟨hε_u1_mem, hCu_eps, hlog_eps, hright_eps, hexp_sm_eps⟩
  have hε_mem_u : ε ∈ Ioc 0 ε_u := ⟨hε.1, hε_u1_mem.2.trans (min_le_left _ _)⟩
  have hε_icc : ε ∈ Icc (-ε_u) ε_u := ⟨by linarith [hε.1, hε_u], hε_mem_u.2⟩
  have hlog1_nn : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (one_le_one_div hε.1 (hε_u1_mem.2.trans (min_le_right _ _)))
  have h_left_lt : ∀ y ∈ Icc y₁ (sys.exitPoint - δ),
      ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ < ‖sys.x₀‖ := by
    intro y hy; have hy_y1Y : y ∈ Icc y₁ sys.Y :=
      ⟨hy.1, hy.2.trans (hwin_sub (left_mem_Icc.mpr (by linarith [hδ.1]))).2.le⟩
    have hphi_le : sys.phiMax y ≤ -η₁ := by
      have hmax : sys.phiMax y ≤ sys.phiMax y_left := hy_left_max hy; dsimp only [η₁]; linarith
    have hnorm_j : ∀ j ∈ sys.activeBlocks,
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ^ 2 <
          ‖sys.x₀ j‖ ^ 2 := by
      intro j hj; have hj_ne := (sys.mem_activeBlocks j).mp hj
      have hsq := norm_sq_le_of_phi_le hj_ne hε.1 hlog1_nn (hrem_der j hj y hy_y1Y ε hε_mem_u).1
        ((sys.le_phiMax hj y).trans hphi_le)
        (Finset.le_sup' (fun k ↦ nilpotentOrder (sys.N k) (sys.x₀ k)) hj)
      have hexp_neg : 2 * (-η₁ / ε + (D_max : ℝ) * Real.log (1 / ε) + C_u) < 0 := by
        rw [show -η₁ / ε + (D_max : ℝ) * Real.log (1 / ε) + C_u =
          (-η₁ + ((D_max : ℝ) * (ε * Real.log (1 / ε)) + C_u * ε)) / ε by
            field_simp [hε.1.ne']; ring]
        exact mul_neg_of_pos_of_neg zero_lt_two (div_neg_of_neg_of_pos (by linarith) hε.1)
      exact hsq.trans_lt (mul_lt_of_lt_one_right (sq_pos_of_pos (norm_pos_iff.mpr hj_ne))
        (Real.exp_lt_one_iff.mpr hexp_neg))
    have hsq_lt :
        ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ ^ 2 < ‖sys.x₀‖ ^ 2 := by
      rw [sys.norm_sq_competingFastProfile_activeBlocks, sys.norm_sq_x₀_activeBlocks]
      exact Finset.sum_lt_sum (fun j hj ↦ (hnorm_j j hj).le) ⟨j₀, hj₀_act, hnorm_j j₀ hj₀_act⟩
    nlinarith [norm_nonneg (competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀),
      norm_nonneg sys.x₀]
  have h_right_gt : ∀ y ∈ Icc (sys.exitPoint + δ) sys.Y,
      ‖sys.x₀‖ < ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ := by
    intro y hy; have hy_y1Y : y ∈ Icc y₁ sys.Y :=
      ⟨(hwin_sub (right_mem_Icc.mpr (by linarith [hδ.1]))).1.le.trans hy.1, hy.2⟩
    have hphi_ge : η₂ ≤ phiInt (sys.lam j₀) sys.g sys.y₀ y 0 :=
      (phiInt_strictMonoOn_of_sign (sys.y₀_lt_μ j₀) (sys.continuousOn_lam_zero j₀)
        sys.continuousOn_g_zero sys.g_pos (sys.sign_lam j₀)).monotoneOn
        ⟨(hμj₀.trans hy_E_plus.1).le, hy_E_plus.2.le⟩
        ⟨(hμj₀.trans (hy_E_plus.1.trans_le hy.1)).le, hy.2⟩ hy.1
    have hsq := norm_sq_ge_of_phi_ge hj₀_ne hε.1 hlog1_nn
      (hrem_der j₀ hj₀_act y hy_y1Y ε hε_mem_u).1 hphi_ge
    have hsq_gt :
        ‖sys.x₀‖ ^ 2 < ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ ^ 2 := by
      rw [sys.norm_sq_competingFastProfile_activeBlocks]
      exact (hright_eps.trans_le hsq).trans_le (Finset.single_le_sum
        (f := fun j ↦ ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) hj₀_act)
    nlinarith [norm_nonneg (competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀),
      norm_nonneg sys.x₀]
  have hmid_y1Y : Icc (sys.exitPoint - δ) (sys.exitPoint + δ) ⊆ Icc y₁ sys.Y :=
    fun y hy ↦ ⟨(hwin_sub hy).1.le, (hwin_sub hy).2.le⟩
  have hmid_y0Y : Icc (sys.exitPoint - δ) (sys.exitPoint + δ) ⊆ Icc sys.y₀ sys.Y :=
    fun y hy ↦ ⟨hy₁.1.le.trans (hmid_y1Y hy).1, (hmid_y1Y hy).2⟩
  have hg₀ : ∀ s ∈ Icc sys.y₀ sys.Y, sys.g s ε ≠ 0 :=
    fun s hs ↦ (hm_g.trans_le (hg_bounds s hs ε hε_icc).1).ne'
  have hmid_deriv : ∀ y ∈ Icc (sys.exitPoint - δ) (sys.exitPoint + δ),
      HasDerivWithinAt (fun u ↦ ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ u ε sys.x₀‖ ^ 2)
        (∑ j ∈ sys.activeBlocks, 2 * ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε
            (sys.x₀ j)‖ ^ 2 * (sys.lam j y ε / (ε * sys.g y ε) +
              nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)))
        (Icc (sys.exitPoint - δ) (sys.exitPoint + δ)) y := fun y hy ↦
    (sys.hasDerivWithinAt_norm_sq_competingFastProfile (hmid_y0Y hy)
      (fun j ↦ hlam_cont j ε hε_icc) (hg_cont ε hε_icc) hg₀).mono hmid_y0Y
  have hmid_cont_sq : ContinuousOn
      (fun u ↦ ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ u ε sys.x₀‖ ^ 2)
      (Icc (sys.exitPoint - δ) (sys.exitPoint + δ)) :=
    fun y hy ↦ (hmid_deriv y hy).continuousWithinAt
  have hmid_mono_sq : StrictMonoOn
      (fun u ↦ ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ u ε sys.x₀‖ ^ 2)
      (Icc (sys.exitPoint - δ) (sys.exitPoint + δ)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun y ↦ ∑ j ∈ sys.activeBlocks, 2 * ‖nilpotentFastProfile (sys.lam j) sys.g
        (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ^ 2 * (sys.lam j y ε / (ε * sys.g y ε) +
          nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)))
      (convex_Icc _ _) hmid_cont_sq (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · rw [interior_Icc] at hy; exact (hmid_deriv y (Ioo_subset_Icc_self hy)).mono interior_subset
    · rw [interior_Icc] at hy; have hy_icc := Ioo_subset_Icc_self hy
      exact trueExit_deriv_pos sys hj₀ hε.1 hε_mem_u.2 hlog1_nn hx_min_sq hm_g hM_g hC_u hc_lam
        (hg_bounds y (hmid_y0Y hy_icc) ε hε_icc)
        (fun j hj ↦ hM_prop j hj y hy_icc) (fun k hk ↦ hSM_prop k hk y hy_icc)
        (fun j hj ↦ ⟨(hlam_lip j hj y (hmid_y0Y hy_icc) ε hε_icc).1,
          (hlam_lip j hj y (hmid_y0Y hy_icc) ε hε_icc).2.1⟩)
        (fun j hj ↦ hrem_der j hj y (hmid_y1Y hy_icc) ε hε_mem_u)
        (fun k hk ↦ Finset.le_sup' (fun j ↦ nilpotentOrder (sys.N j) (sys.x₀ j))
          (Finset.mem_sdiff.mp hk).1)
        (Finset.inf'_le (fun j ↦ ‖sys.x₀ j‖ ^ 2) hj₀_act)
        (hCu_eps.trans (min_le_left _ _)) (hCu_eps.trans (min_le_right _ _)) hexp_sm_eps
  have hmid_cont_sub : ContinuousOn
      (fun u ↦ ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ u ε sys.x₀‖ - ‖sys.x₀‖)
      (Icc (sys.exitPoint - δ) (sys.exitPoint + δ)) := by
    have hnorm := hmid_cont_sq.sqrt
    rw [show (fun u ↦ √(‖competingFastProfile sys.lam sys.g sys.N sys.y₀ u ε sys.x₀‖ ^ 2)) =
      fun u ↦ ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ u ε sys.x₀‖ from
      funext fun u ↦ Real.sqrt_sq (norm_nonneg _)] at hnorm
    exact hnorm.sub continuousOn_const
  have hmid_mono_sub : StrictMonoOn
      (fun u ↦ ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ u ε sys.x₀‖ - ‖sys.x₀‖)
      (Icc (sys.exitPoint - δ) (sys.exitPoint + δ)) := by
    intro a ha b hb hab; have := hmid_mono_sq ha hb hab
    have : ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ a ε sys.x₀‖ <
        ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ b ε sys.x₀‖ := by
      nlinarith [norm_nonneg (competingFastProfile sys.lam sys.g sys.N sys.y₀ a ε sys.x₀),
        norm_nonneg (competingFastProfile sys.lam sys.g sys.N sys.y₀ b ε sys.x₀)]
    linarith
  have hleft_end : ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ (sys.exitPoint - δ) ε sys.x₀‖ -
      ‖sys.x₀‖ < 0 := by
    linarith [h_left_lt (sys.exitPoint - δ)
      ⟨(hwin_sub (left_mem_Icc.mpr (by linarith [hδ.1]))).1.le, le_rfl⟩]
  have hright_end : 0 < ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ (sys.exitPoint + δ) ε
      sys.x₀‖ - ‖sys.x₀‖ := by
    linarith [h_right_gt (sys.exitPoint + δ)
      ⟨le_rfl, (hwin_sub (right_mem_Icc.mpr (by linarith [hδ.1]))).2.le⟩]
  obtain ⟨y_ε, ⟨hy_ε_Ioo, hy_ε_sub⟩, hy_ε_uniq⟩ :=
    existsUnique_zero_Ioo_of_continuousOn_strictMonoOn (by linarith [hδ.1])
      hmid_cont_sub hmid_mono_sub hleft_end hright_end
  have hmem_Ioo : ∀ y' ∈ Icc y₁ sys.Y,
      ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y' ε sys.x₀‖ = ‖sys.x₀‖ →
      y' ∈ Ioo (sys.exitPoint - δ) (sys.exitPoint + δ) := by
    intro y' hy'_Icc hy'_eq
    by_cases h1 : y' ≤ sys.exitPoint - δ
    · exact absurd hy'_eq (h_left_lt y' ⟨hy'_Icc.1, h1⟩).ne
    · by_cases h2 : sys.exitPoint + δ ≤ y'
      · exact absurd hy'_eq (h_right_gt y' ⟨h2, hy'_Icc.2⟩).ne'
      · push Not at h1 h2; exact ⟨h1, h2⟩
  exact ⟨⟨y_ε, ⟨hmid_y1Y (Ioo_subset_Icc_self hy_ε_Ioo), sub_eq_zero.mp hy_ε_sub⟩,
    fun y' ⟨hy'_Icc, hy'_eq⟩ ↦ hy_ε_uniq y' ⟨hmem_Ioo y' hy'_Icc hy'_eq, sub_eq_zero.mpr hy'_eq⟩⟩,
    hmem_Ioo⟩

/-- For any `y₁ ∈ (sys.y₀, sys.exitPoint)` and all sufficiently small `ε > 0`, there is a unique
`y_ε ∈ [y₁, sys.Y]` such that `‖competingFastProfile ... y_ε ε sys.x₀‖ = ‖sys.x₀‖`. -/
theorem existsUnique_trueExitPoint_on_Icc {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y₁ : ℝ} (hy₁ : y₁ ∈ Ioo sys.y₀ sys.exitPoint) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁, ∃! y_ε ∈ Icc y₁ sys.Y,
      ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y_ε ε sys.x₀‖ = ‖sys.x₀‖ := by
  obtain ⟨δ₀, hδ₀, hnear⟩ := sys.existsUnique_trueExitPoint_near_exitPoint hy₁
  obtain ⟨_, ε₁, hε₁, hex⟩ := hnear δ₀ ⟨hδ₀, le_rfl⟩
  exact ⟨ε₁, hε₁, fun ε hε ↦ (hex ε hε).1⟩

/-- Canonical finite-`ε` multibranch exit point `y_E^ε ∈ ((sys.y₀ + sys.minMu) / 2, sys.Y)`
solving `‖competingFastProfile ... y_E^ε ε sys.x₀‖ = ‖sys.x₀‖` for small `ε > 0`. -/
noncomputable def trueExitPoint {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (ε : ℝ) : ℝ :=
  Classical.epsilon fun y ↦ y ∈ Ioo ((sys.y₀ + sys.minMu) / 2) sys.Y ∧
    ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ = ‖sys.x₀‖

/-- Definitional unfolding of `trueExitPoint`. -/
theorem trueExitPoint_def {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n)
    (ε : ℝ) : sys.trueExitPoint ε =
      Classical.epsilon fun y ↦ y ∈ Ioo ((sys.y₀ + sys.minMu) / 2) sys.Y ∧
        ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ = ‖sys.x₀‖ := by rfl

/-- Specification of `sys.trueExitPoint` whenever a root exists in
`((sys.y₀ + sys.minMu) / 2, sys.Y)`. -/
theorem trueExitPoint_spec {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) {ε : ℝ}
    (hex : ∃ y ∈ Ioo ((sys.y₀ + sys.minMu) / 2) sys.Y,
      ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ = ‖sys.x₀‖) :
    sys.trueExitPoint ε ∈ Ioo ((sys.y₀ + sys.minMu) / 2) sys.Y ∧
      ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀‖ =
        ‖sys.x₀‖ :=
  Classical.epsilon_spec hex

/-- Eventually as `ε → 0⁺`, `sys.trueExitPoint ε ∈ ((sys.y₀ + sys.minMu) / 2, sys.Y)` and
`‖competingFastProfile ... (sys.trueExitPoint ε) ε sys.x₀‖ = ‖sys.x₀‖`. -/
theorem eventually_trueExitPoint_spec {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) :
    ∀ᶠ ε in 𝓝[>] 0, sys.trueExitPoint ε ∈ Ioo ((sys.y₀ + sys.minMu) / 2) sys.Y ∧
      ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀‖ =
        ‖sys.x₀‖ := by
  obtain ⟨δ₀, hδ₀, hnear⟩ := sys.existsUnique_trueExitPoint_near_exitPoint sys.canonicalRef_mem_Ioo
  obtain ⟨hsub, ε₁, hε₁, hex⟩ := hnear δ₀ ⟨hδ₀, le_rfl⟩
  filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
  obtain ⟨⟨y_ε, ⟨hy_Icc, hy_norm⟩, _⟩, hIoo⟩ := hex ε hε
  exact sys.trueExitPoint_spec ⟨y_ε, hsub (Ioo_subset_Icc_self (hIoo y_ε hy_Icc hy_norm)), hy_norm⟩

/-- Convergence `sys.trueExitPoint ε → sys.exitPoint` as `ε → 0⁺`. -/
theorem tendsto_trueExitPoint {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n) :
    Tendsto sys.trueExitPoint (𝓝[>] 0) (𝓝 sys.exitPoint) := by
  rw [Metric.tendsto_nhds]; intro r_b hr_b
  obtain ⟨δ₀, hδ₀, hnear⟩ := sys.existsUnique_trueExitPoint_near_exitPoint sys.canonicalRef_mem_Ioo
  obtain ⟨_, ε₁, hε₁, hex⟩ := hnear (min δ₀ (r_b / 2))
    ⟨lt_min hδ₀ (half_pos hr_b), min_le_left _ _⟩
  filter_upwards [Ioc_mem_nhdsGT hε₁, sys.eventually_trueExitPoint_spec] with ε hε hspec
  have hmem := (hex ε hε).2 (sys.trueExitPoint ε) (Ioo_subset_Icc_self hspec.1) hspec.2
  rw [Real.dist_eq, abs_lt]
  have h1 : min δ₀ (r_b / 2) ≤ r_b / 2 := min_le_right _ _
  constructor <;> linarith [hmem.1, hmem.2]

/-- For any `y₁ ∈ (sys.y₀, sys.exitPoint)`, eventually as `ε → 0⁺`, `sys.trueExitPoint ε` lies
in `(y₁, sys.Y)` and equals the unique root on `[y₁, sys.Y]`. -/
theorem trueExitPoint_eq_on_Icc {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n)
    {y₁ : ℝ} (hy₁ : y₁ ∈ Ioo sys.y₀ sys.exitPoint) :
    ∀ᶠ ε in 𝓝[>] 0, sys.trueExitPoint ε ∈ Ioo y₁ sys.Y ∧
      ∀ y ∈ Icc y₁ sys.Y,
        ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ = ‖sys.x₀‖ →
        y = sys.trueExitPoint ε := by
  let y₂ : ℝ := min y₁ ((sys.y₀ + sys.minMu) / 2)
  have hy₂ : y₂ ∈ Ioo sys.y₀ sys.exitPoint :=
    ⟨lt_min hy₁.1 sys.canonicalRef_mem_Ioo.1, (min_le_left _ _).trans_lt hy₁.2⟩
  obtain ⟨ε₂, hε₂, huniq⟩ := sys.existsUnique_trueExitPoint_on_Icc hy₂
  filter_upwards [Ioc_mem_nhdsGT hε₂, sys.eventually_trueExitPoint_spec,
    sys.tendsto_trueExitPoint (Ioo_mem_nhds hy₁.2 sys.exitPoint_mem_Ioo_y₀.2)] with ε hε hspec hwin
  refine ⟨hwin, fun y hy_Icc hy_norm ↦ ?_⟩
  obtain ⟨_, _, hy_uniq⟩ := huniq ε hε
  exact (hy_uniq y ⟨⟨(min_le_left _ _).trans hy_Icc.1, hy_Icc.2⟩, hy_norm⟩).trans
    (hy_uniq (sys.trueExitPoint ε)
      ⟨⟨(min_le_right _ _).trans hspec.1.1.le, hspec.1.2.le⟩, hspec.2⟩).symm

/-- ODE formulation of the unique finite-`ε` multibranch exit time and point. -/
theorem existsUnique_trueExitPoint_ode {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {y₁ : ℝ} (hy₁ : y₁ ∈ Ioo sys.y₀ sys.exitPoint) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
      let T := psiInt sys.g sys.y₀ sys.Y ε / ε
      ∃ x : ℝ → PiLp 2 fun j : Fin r ↦ EuclideanSpace ℝ (Fin (n j)), ∃ y : ℝ → ℝ,
        IsCompetingSlowFastODESol sys.lam sys.g sys.N ε T sys.x₀ sys.y₀ x y ∧
        (∀ t ∈ Icc 0 T, x t = competingFastProfile sys.lam sys.g sys.N sys.y₀ (y t) ε sys.x₀) ∧
        (∀ x' y', IsCompetingSlowFastODESol sys.lam sys.g sys.N ε T sys.x₀ sys.y₀ x' y' →
          (∀ t ∈ Icc 0 T, y' t ∈ Icc sys.y₀ sys.Y) →
          EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
        (∃! t_E ∈ Icc 0 T, y t_E ∈ Icc y₁ sys.Y ∧ ‖x t_E‖ = ‖sys.x₀‖) ∧
        (∀ t_E ∈ Icc 0 T, y t_E ∈ Icc y₁ sys.Y → ‖x t_E‖ = ‖sys.x₀‖ →
          y t_E = sys.trueExitPoint ε ∧
          t_E = psiInt sys.g sys.y₀ (sys.trueExitPoint ε) ε / ε) := by
  obtain ⟨ε₀, hε₀, m_g, hm_g, _, _, _, _, _, hg_bounds, hg_cont, hlam_cont, _, _⟩ :=
    sys.exists_unif_competing_bounds_on_Icc ⟨hy₁.1, (hy₁.2.trans sys.exitPoint_mem_Ioo_y₀.2).le⟩
  have h_comb : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ∈ Ioc 0 ε₀ ∧ (sys.trueExitPoint ε ∈ Ioo ((sys.y₀ + sys.minMu) / 2) sys.Y ∧
        ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ (sys.trueExitPoint ε) ε sys.x₀‖ =
          ‖sys.x₀‖) ∧ (sys.trueExitPoint ε ∈ Ioo y₁ sys.Y ∧ ∀ y ∈ Icc y₁ sys.Y,
        ‖competingFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ = ‖sys.x₀‖ →
          y = sys.trueExitPoint ε) :=
    Filter.Eventually.and (Ioc_mem_nhdsGT hε₀)
      (sys.eventually_trueExitPoint_spec.and (sys.trueExitPoint_eq_on_Icc hy₁))
  obtain ⟨r_ev, hr_ev, h_ev⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h_comb
  refine ⟨r_ev / 2, half_pos hr_ev, fun ε hε ↦ ?_⟩
  rcases h_ev ⟨hε.1, hε.2.trans_lt (half_lt_self hr_ev)⟩ with
    ⟨hε₀_mem, htrue_spec, htrue_Ioo, htrue_uniq⟩
  have hε_icc : ε ∈ Icc (-ε₀) ε₀ := ⟨by linarith [hε.1, hε₀], hε₀_mem.2⟩
  have hg_pos_ε : ∀ s ∈ Icc sys.y₀ sys.Y, 0 < sys.g s ε :=
    fun s hs ↦ hm_g.trans_le (hg_bounds s hs ε hε_icc).1
  obtain ⟨x, y, hsol, _, _, hy_inj, hy_image, hx_prof, huniq_ode⟩ :=
    existsUnique_isCompetingSlowFastODESol sys.lam sys.g sys.N sys.x₀ hε.1 sys.y₀_lt_Y
      (fun j ↦ hlam_cont j ε hε_icc) (hg_cont ε hε_icc) hg_pos_ε
  have hy_mem : ∀ t ∈ Icc 0 (psiInt sys.g sys.y₀ sys.Y ε / ε), y t ∈ Icc sys.y₀ sys.Y :=
    fun t ht ↦ hy_image ▸ mem_image_of_mem y ht
  have hpsi_bridge := isCompetingSlowFastODESol_eq_competingFastProfile
    hε.1 sys.y₀_lt_Y.le (fun j ↦ hlam_cont j ε hε_icc) (hg_cont ε hε_icc) hg_pos_ε hsol hy_mem
  have htrue_big : sys.trueExitPoint ε ∈ Icc sys.y₀ sys.Y :=
    ⟨hy₁.1.le.trans htrue_Ioo.1.le, htrue_Ioo.2.le⟩
  rw [← hy_image] at htrue_big
  obtain ⟨t_E, ht_E_mem, ht_E_eq⟩ := htrue_big
  refine ⟨x, y, hsol, hx_prof, huniq_ode, ⟨t_E, ⟨ht_E_mem, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [ht_E_eq]; exact Ioo_subset_Icc_self htrue_Ioo
  · rw [hx_prof t_E ht_E_mem, ht_E_eq, htrue_spec.2]
  · rintro t' ⟨ht'_mem, hy'_Icc, hx'_norm⟩
    have hy'_eq : y t' = sys.trueExitPoint ε := by
      apply htrue_uniq (y t') hy'_Icc; rwa [← hx_prof t' ht'_mem]
    exact hy_inj ht'_mem ht_E_mem (hy'_eq.trans ht_E_eq.symm)
  · intro t' ht'_mem hy'_Icc hx'_norm
    have hy'_eq : y t' = sys.trueExitPoint ε := by
      apply htrue_uniq (y t') hy'_Icc; rwa [← hx_prof t' ht'_mem]
    exact ⟨hy'_eq, hy'_eq ▸ (hpsi_bridge t' ht'_mem).1.symm⟩

/-! ## Asymptotic expansion `\eqref{eq:real_exit}` and dichotomies -/

private theorem trueExit_branch_ineq {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {j : Fin r} (hj : j ∈ sys.dominantBlocks)
    {y_ε ε C_u L_Φ a_min K_norm : ℝ} (hε : 0 < ε) (hL_Φ : 0 ≤ L_Φ) (ha_min : 0 < a_min)
    (hK_norm : 0 ≤ K_norm) (hC_u : 0 ≤ C_u)
    (ha_ge : a_min ≤ sys.lam j sys.exitPoint 0 / sys.g sys.exitPoint 0)
    (htay : |phiInt (sys.lam j) sys.g sys.y₀ y_ε 0 -
      (sys.lam j sys.exitPoint 0 / sys.g sys.exitPoint 0) * (y_ε - sys.exitPoint)| ≤
      (L_Φ / 2) * (y_ε - sys.exitPoint) ^ 2)
    (hrem : |logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ y_ε ε (sys.x₀ j) -
      (phiInt (sys.lam j) sys.g sys.y₀ y_ε 0 / ε +
        (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * Real.log (1 / ε))| ≤ C_u) :
    (logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ y_ε ε (sys.x₀ j) ≤ K_norm →
      y_ε - sys.exitPoint ≤ -((nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * sys.g sys.exitPoint 0 /
        sys.lam j sys.exitPoint 0) * ε * Real.log (1 / ε) + ((K_norm + C_u) / a_min) * ε +
        ((L_Φ / 2) / a_min) * (y_ε - sys.exitPoint) ^ 2) ∧
    (-K_norm ≤ logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ y_ε ε (sys.x₀ j) →
      -((nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * sys.g sys.exitPoint 0 /
        sys.lam j sys.exitPoint 0) * ε * Real.log (1 / ε) - ((K_norm + C_u) / a_min) * ε -
        ((L_Φ / 2) / a_min) * (y_ε - sys.exitPoint) ^ 2 ≤ y_ε - sys.exitPoint) := by
  have hy_E_mem : sys.exitPoint ∈ Icc sys.y₀ sys.Y := Ioo_subset_Icc_self sys.exitPoint_mem_Ioo_y₀
  let a := sys.lam j sys.exitPoint 0 / sys.g sys.exitPoint 0
  have ha : 0 < a := div_pos (sys.exitPoint_mem_Ioo_mu_of_mem_dominantBlocks hj).2
    (sys.g_pos sys.exitPoint hy_E_mem)
  have hshift_eq : (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) / a =
      (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * sys.g sys.exitPoint 0 /
        sys.lam j sys.exitPoint 0 := by
    dsimp only [a]; rw [div_div_eq_mul_div]
  have hk1 : (K_norm + C_u) / a ≤ (K_norm + C_u) / a_min :=
    div_le_div_of_nonneg_left (by linarith) ha_min ha_ge
  have hk2 : (L_Φ / 2) / a ≤ (L_Φ / 2) / a_min :=
    div_le_div_of_nonneg_left (div_nonneg hL_Φ zero_lt_two.le) ha_min ha_ge
  have hk1_e : ((K_norm + C_u) / a) * ε ≤ ((K_norm + C_u) / a_min) * ε :=
    mul_le_mul_of_nonneg_right hk1 hε.le
  have hk2_s : ((L_Φ / 2) / a) * (y_ε - sys.exitPoint) ^ 2 ≤
      ((L_Φ / 2) / a_min) * (y_ε - sys.exitPoint) ^ 2 :=
    mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
  constructor
  · intro hlog_ub
    have hphi_ub : phiInt (sys.lam j) sys.g sys.y₀ y_ε 0 / ε +
        (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * Real.log (1 / ε) ≤ K_norm + C_u := by
      linarith [(abs_le.mp hrem).1]
    have ht := (abs_le.mp htay).1
    have hlin : a * (y_ε - sys.exitPoint) / ε +
        (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * Real.log (1 / ε) ≤
        K_norm + C_u + (L_Φ / 2) * (y_ε - sys.exitPoint) ^ 2 / ε := by
      have h1 : (a * (y_ε - sys.exitPoint) - (L_Φ / 2) * (y_ε - sys.exitPoint) ^ 2) / ε ≤
          phiInt (sys.lam j) sys.g sys.y₀ y_ε 0 / ε :=
        div_le_div_of_nonneg_right (by linarith) hε.le
      rw [sub_div] at h1; linarith
    have hmul := mul_le_mul_of_nonneg_right hlin (div_pos hε ha).le
    rw [show (a * (y_ε - sys.exitPoint) / ε + (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) *
        Real.log (1 / ε)) * (ε / a) = (y_ε - sys.exitPoint) +
        ((nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) / a) * ε * Real.log (1 / ε) by
        field_simp [hε.ne', ha.ne'],
      show (K_norm + C_u + (L_Φ / 2) * (y_ε - sys.exitPoint) ^ 2 / ε) * (ε / a) =
        ((K_norm + C_u) / a) * ε + ((L_Φ / 2) / a) * (y_ε - sys.exitPoint) ^ 2 by
        field_simp [hε.ne', ha.ne']] at hmul
    rw [hshift_eq] at hmul; linarith
  · intro hlog_lb
    have hphi_lb : -(K_norm + C_u) ≤ phiInt (sys.lam j) sys.g sys.y₀ y_ε 0 / ε +
        (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * Real.log (1 / ε) := by
      linarith [(abs_le.mp hrem).2]
    have ht := (abs_le.mp htay).2
    have hlin : -(K_norm + C_u) - (L_Φ / 2) * (y_ε - sys.exitPoint) ^ 2 / ε ≤
        a * (y_ε - sys.exitPoint) / ε +
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * Real.log (1 / ε) := by
      have h1 : phiInt (sys.lam j) sys.g sys.y₀ y_ε 0 / ε ≤
          (a * (y_ε - sys.exitPoint) + (L_Φ / 2) * (y_ε - sys.exitPoint) ^ 2) / ε :=
        div_le_div_of_nonneg_right (by linarith) hε.le
      rw [add_div] at h1; linarith
    have hmul := mul_le_mul_of_nonneg_right hlin (div_pos hε ha).le
    rw [show (-(K_norm + C_u) - (L_Φ / 2) * (y_ε - sys.exitPoint) ^ 2 / ε) * (ε / a) =
        -((K_norm + C_u) / a) * ε - ((L_Φ / 2) / a) * (y_ε - sys.exitPoint) ^ 2 by
        field_simp [hε.ne', ha.ne'],
      show (a * (y_ε - sys.exitPoint) / ε + (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) *
        Real.log (1 / ε)) * (ε / a) = (y_ε - sys.exitPoint) +
        ((nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) / a) * ε * Real.log (1 / ε) by
        field_simp [hε.ne', ha.ne']] at hmul
    rw [hshift_eq] at hmul; linarith

/-- Main multibranch finite-`ε` exit-point asymptotic expansion (`\eqref{eq:real_exit}`):
`y_E^ε = y_E - exitShiftCoeff * ε * log (1 / ε) + O(ε)` as `ε → 0⁺`. -/
theorem trueExitPoint_asymptotic {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) :
    (fun ε ↦ sys.trueExitPoint ε -
        (sys.exitPoint - sys.exitShiftCoeff * ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
  classical
  let M := sys.dominantBlocks; let S := sys.activeBlocks
  let d (j : Fin r) : ℕ := nilpotentOrder (sys.N j) (sys.x₀ j)
  obtain ⟨δ₀, hδ₀, hwin⟩ := sys.exists_exitPoint_window sys.canonicalRef_mem_Ioo
  let δ := min δ₀ 1
  obtain ⟨hwin_sub, _, _, η, hη_pos, _, hSM_prop⟩ :=
    hwin δ ⟨lt_min hδ₀ zero_lt_one, min_le_left _ _⟩
  obtain ⟨ε_u, hε_u, m_g, hm_g, M_g, hM_g, C_u, hC_u, hrect, hg_bounds, _, _, _, hrem_der⟩ :=
    sys.exists_unif_competing_bounds_on_Icc
      ⟨sys.canonicalRef_mem_Ioo.1, (sys.canonicalRef_mem_Ioo.2.trans sys.exitPoint_mem_Ioo_y₀.2).le⟩
  have hy_E_mem : sys.exitPoint ∈ Icc sys.y₀ sys.Y := Ioo_subset_Icc_self sys.exitPoint_mem_Ioo_y₀
  have htay_each : ∀ j ∈ M, ∃ L ≥ 0, ∀ y ∈ Icc sys.y₀ sys.Y,
      |phiInt (sys.lam j) sys.g sys.y₀ y 0 -
        (sys.lam j sys.exitPoint 0 / sys.g sys.exitPoint 0) * (y - sys.exitPoint)| ≤
        (L / 2) * (y - sys.exitPoint) ^ 2 := by
    intro j hj
    obtain ⟨L, hL, h⟩ := sys.exists_phiInt_taylor_at hε_u hm_g hrect hg_bounds j hy_E_mem
    refine ⟨L, hL, fun y hy ↦ ?_⟩
    have hz := h y hy; rw [((sys.mem_dominantBlocks j).mp hj).2, sub_zero] at hz; exact hz
  let Lfn : Fin r → ℝ := fun j ↦ if hj : j ∈ M then (htay_each j hj).choose else 0
  let L_Φ : ℝ := M.sup' sys.dominantBlocks_nonempty Lfn
  have hL_Φ : 0 ≤ L_Φ := by
    obtain ⟨j0, hj0⟩ := sys.dominantBlocks_nonempty
    have h0 : 0 ≤ Lfn j0 := by
      dsimp [Lfn]; rw [dite_eq_left hj0]; exact (htay_each j0 hj0).choose_spec.1
    exact h0.trans (Finset.le_sup' Lfn hj0)
  have htay : ∀ j ∈ M, ∀ y ∈ Icc sys.y₀ sys.Y,
      |phiInt (sys.lam j) sys.g sys.y₀ y 0 -
        (sys.lam j sys.exitPoint 0 / sys.g sys.exitPoint 0) * (y - sys.exitPoint)| ≤
        (L_Φ / 2) * (y - sys.exitPoint) ^ 2 := by
    intro j hj y hy
    have hL_le : (htay_each j hj).choose ≤ L_Φ := by
      have hle := Finset.le_sup' Lfn hj; dsimp [Lfn] at hle; rwa [dite_eq_left hj] at hle
    exact ((htay_each j hj).choose_spec.2 y hy).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL_le zero_lt_two.le) (sq_nonneg _))
  let a (j : Fin r) : ℝ := sys.lam j sys.exitPoint 0 / sys.g sys.exitPoint 0
  have ha_pos : ∀ j ∈ M, 0 < a j := fun j hj ↦ div_pos
    (sys.exitPoint_mem_Ioo_mu_of_mem_dominantBlocks hj).2 (sys.g_pos sys.exitPoint hy_E_mem)
  let a_min : ℝ := M.inf' sys.dominantBlocks_nonempty a
  have ha_min : 0 < a_min := (Finset.lt_inf'_iff sys.dominantBlocks_nonempty).mpr ha_pos
  let x_min_sq : ℝ := S.inf' sys.activeBlocks_nonempty fun j ↦ ‖sys.x₀ j‖ ^ 2
  have hx_min_sq : 0 < x_min_sq := (Finset.lt_inf'_iff sys.activeBlocks_nonempty).mpr fun j hj ↦
    sq_pos_of_pos (norm_pos_iff.mpr ((sys.mem_activeBlocks j).mp hj))
  let D_max : ℕ := S.sup' sys.activeBlocks_nonempty d
  let K_norm : ℝ := max (Real.log (‖sys.x₀‖ / √x_min_sq)) (Real.log (√(2 * (M.card : ℝ))))
  have hK_norm_nn : 0 ≤ K_norm := by
    refine le_max_of_le_right (Real.log_nonneg (Real.one_le_sqrt.mpr ?_))
    have hM1 : (1 : ℝ) ≤ M.card := Nat.one_le_cast.mpr sys.dominantBlocks_nonempty.card_pos
    linarith
  let K₁ : ℝ := (K_norm + C_u) / a_min
  let K₂ : ℝ := (L_Φ / 2) / a_min
  have hx0_pos : 0 < ‖sys.x₀‖ := norm_pos_iff.mpr sys.x₀_ne_zero
  have hSM_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (S.card : ℝ) * ‖sys.x₀‖ ^ 2 *
        Real.exp (-(η / ε) + 2 * (D_max : ℝ) * Real.log (1 / ε) + 2 * C_u) ≤ ‖sys.x₀‖ ^ 2 / 2 := by
    let B := (S.card : ℝ) * ‖sys.x₀‖ ^ 2 * Real.exp (2 * C_u)
    have hlim := ((tendsto_exp_neg_div_eps_mul_log_zero hη_pos (b := 2 * (D_max : ℝ))).const_mul B)
    rw [mul_zero] at hlim
    have hlim' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        B * Real.exp (-η / ε + (2 * (D_max : ℝ)) * Real.log (1 / ε)) ≤ ‖sys.x₀‖ ^ 2 / 2 :=
      hlim (Iic_mem_nhds (half_pos (sq_pos_of_pos hx0_pos)))
    refine hlim'.mono fun ε hε ↦ hε.trans_eq' ?_; dsimp only [B]
    rw [mul_assoc ((S.card : ℝ) * ‖sys.x₀‖ ^ 2), ← Real.exp_add]; congr 2; ring
  obtain ⟨j_star, hj_star, hj_star_eq⟩ := Finset.exists_mem_eq_sup' sys.dominantBlocks_nonempty
    fun j ↦ (d j : ℝ) * sys.g sys.exitPoint 0 / sys.lam j sys.exitPoint 0
  have hineq : ∀ᶠ ε in 𝓝[>] 0,
      |sys.trueExitPoint ε - (sys.exitPoint - sys.exitShiftCoeff * ε * Real.log (1 / ε))| ≤
        K₁ * ε + K₂ * (sys.trueExitPoint ε - sys.exitPoint) ^ 2 := by
    filter_upwards [Ioc_mem_nhdsGT (lt_min hε_u zero_lt_one), sys.eventually_trueExitPoint_spec,
      sys.tendsto_trueExitPoint (Icc_mem_nhds (sub_lt_self sys.exitPoint (lt_min hδ₀ zero_lt_one))
        (lt_add_of_pos_right sys.exitPoint (lt_min hδ₀ zero_lt_one))), hSM_ev] with
      ε hε hspec hy_win hSM_le
    set y_ε := sys.trueExitPoint ε
    have hε_u_mem : ε ∈ Ioc 0 ε_u := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have hlog1_nn : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg (one_le_one_div hε.1 (hε.2.trans (min_le_right _ _)))
    have hy_refY : y_ε ∈ Icc ((sys.y₀ + sys.minMu) / 2) sys.Y := Ioo_subset_Icc_self hspec.1
    have hy_y0Y : y_ε ∈ Icc sys.y₀ sys.Y :=
      ⟨sys.canonicalRef_mem_Ioo.1.le.trans hy_refY.1, hy_refY.2⟩
    have hrem_y := fun j hj ↦ (hrem_der j hj y_ε hy_refY ε hε_u_mem).1
    have hj_star_ub : y_ε - sys.exitPoint ≤
        -sys.exitShiftCoeff * ε * Real.log (1 / ε) + K₁ * ε + K₂ * (y_ε - sys.exitPoint) ^ 2 := by
      have hj_act := ((sys.mem_dominantBlocks j_star).mp hj_star).1
      have hj_ne := (sys.mem_activeBlocks j_star).mp hj_act
      have hnorm_le :
          ‖nilpotentFastProfile (sys.lam j_star) sys.g (sys.N j_star)
            sys.y₀ y_ε ε (sys.x₀ j_star)‖ ≤ ‖sys.x₀‖ := by
        have hsq : ‖nilpotentFastProfile (sys.lam j_star) sys.g (sys.N j_star) sys.y₀ y_ε ε
            (sys.x₀ j_star)‖ ^ 2 ≤ ‖sys.x₀‖ ^ 2 := by
          rw [← hspec.2, sys.norm_sq_competingFastProfile_activeBlocks]
          exact Finset.single_le_sum (f := fun j ↦
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y_ε ε (sys.x₀ j)‖ ^ 2)
            (fun j _ ↦ sq_nonneg _) hj_act
        nlinarith [norm_nonneg (nilpotentFastProfile (sys.lam j_star) sys.g (sys.N j_star)
          sys.y₀ y_ε ε (sys.x₀ j_star)), norm_nonneg sys.x₀]
      have hlog_ub : logNormRatio (sys.lam j_star) sys.g (sys.N j_star) sys.y₀ y_ε ε
          (sys.x₀ j_star) ≤ K_norm := by
        rw [logNormRatio_def]
        have hx0_j : √x_min_sq ≤ ‖sys.x₀ j_star‖ :=
          Real.sqrt_le_iff.mpr ⟨norm_nonneg _, Finset.inf'_le (fun j ↦ ‖sys.x₀ j‖ ^ 2) hj_act⟩
        have hfrac : ‖nilpotentFastProfile (sys.lam j_star) sys.g (sys.N j_star) sys.y₀ y_ε ε
            (sys.x₀ j_star)‖ / ‖sys.x₀ j_star‖ ≤ ‖sys.x₀‖ / √x_min_sq :=
          div_le_div₀ (norm_nonneg _) hnorm_le (Real.sqrt_pos.mpr hx_min_sq) hx0_j
        exact (Real.log_le_log (div_pos (norm_pos_iff.mpr
          (nilpotentFastProfile_ne_zero _ _ _ _ _ _ hj_ne)) (norm_pos_iff.mpr hj_ne))
          hfrac).trans (le_max_left _ _)
      have hstep := (trueExit_branch_ineq sys hj_star hε.1 hL_Φ ha_min hK_norm_nn hC_u
        (Finset.inf'_le a hj_star) (htay j_star hj_star y_ε hy_y0Y) (hrem_y j_star hj_act)).1
        hlog_ub
      rwa [show (nilpotentOrder (sys.N j_star) (sys.x₀ j_star) : ℝ) * sys.g sys.exitPoint 0 /
          sys.lam j_star sys.exitPoint 0 = sys.exitShiftCoeff by
        rw [← hj_star_eq, sys.exitShiftCoeff_def]] at hstep
    have hj_eps_lb : -sys.exitShiftCoeff * ε * Real.log (1 / ε) - K₁ * ε -
        K₂ * (y_ε - sys.exitPoint) ^ 2 ≤ y_ε - sys.exitPoint := by
      have hSM_norm : ∑ k ∈ S \ M, ‖nilpotentFastProfile (sys.lam k) sys.g (sys.N k) sys.y₀ y_ε ε
          (sys.x₀ k)‖ ^ 2 ≤ ‖sys.x₀‖ ^ 2 / 2 :=
        (sum_nonDominant_norm_sq_le sys hε.1 hlog1_nn
          (fun k hk ↦ Finset.le_sup' d (Finset.mem_sdiff.mp hk).1) hrem_y
          (fun k hk ↦ hSM_prop k hk y_ε hy_win)).trans hSM_le
      have hM_sub : M ⊆ S := fun j hj ↦ ((sys.mem_dominantBlocks j).mp hj).1
      have hM_sum : ‖sys.x₀‖ ^ 2 / 2 ≤ ∑ j ∈ M,
          ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y_ε ε (sys.x₀ j)‖ ^ 2 := by
        have htot : ‖sys.x₀‖ ^ 2 = ∑ j ∈ M, ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j)
            sys.y₀ y_ε ε (sys.x₀ j)‖ ^ 2 + ∑ k ∈ S \ M, ‖nilpotentFastProfile (sys.lam k) sys.g
            (sys.N k) sys.y₀ y_ε ε (sys.x₀ k)‖ ^ 2 := by
          rw [← hspec.2, sys.norm_sq_competingFastProfile_activeBlocks]
          exact (Finset.sum_sdiff hM_sub (f := fun j ↦
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j)
              sys.y₀ y_ε ε (sys.x₀ j)‖ ^ 2)).symm.trans (add_comm _ _)
        linarith
      have hex_j : ∃ j_ε ∈ M, ‖sys.x₀‖ ^ 2 / (2 * (M.card : ℝ)) ≤
          ‖nilpotentFastProfile (sys.lam j_ε) sys.g (sys.N j_ε) sys.y₀ y_ε ε (sys.x₀ j_ε)‖ ^ 2 := by
        by_contra hno; push Not at hno
        have hM_pos : (0 : ℝ) < M.card := Nat.cast_pos.mpr sys.dominantBlocks_nonempty.card_pos
        have hsum_lt := Finset.sum_lt_sum_of_nonempty sys.dominantBlocks_nonempty hno
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
        have heq : (M.card : ℝ) * (‖sys.x₀‖ ^ 2 / (2 * (M.card : ℝ))) = ‖sys.x₀‖ ^ 2 / 2 := by
          field_simp [hM_pos.ne']
        linarith
      obtain ⟨j_ε, hj_ε, hj_ε_sq⟩ := hex_j
      have hj_act := ((sys.mem_dominantBlocks j_ε).mp hj_ε).1
      have hj_ne := (sys.mem_activeBlocks j_ε).mp hj_act
      have hj0_le : ‖sys.x₀ j_ε‖ ^ 2 ≤ ‖sys.x₀‖ ^ 2 := by
        rw [sys.norm_sq_x₀_activeBlocks]; exact Finset.single_le_sum (f := fun j ↦ ‖sys.x₀ j‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) hj_act
      have hpos_m : 0 < 2 * (M.card : ℝ) :=
        mul_pos zero_lt_two (Nat.cast_pos.mpr sys.dominantBlocks_nonempty.card_pos)
      have hpos_den : 0 < √(2 * (M.card : ℝ)) := Real.sqrt_pos.mpr hpos_m
      have hnorm_ge : ‖sys.x₀ j_ε‖ / √(2 * (M.card : ℝ)) ≤
          ‖nilpotentFastProfile (sys.lam j_ε) sys.g (sys.N j_ε) sys.y₀ y_ε ε (sys.x₀ j_ε)‖ := by
        have h1 : ‖sys.x₀ j_ε‖ ^ 2 / (2 * (M.card : ℝ)) ≤
            ‖nilpotentFastProfile (sys.lam j_ε) sys.g (sys.N j_ε) sys.y₀ y_ε ε (sys.x₀ j_ε)‖ ^ 2 :=
          (div_le_div_of_nonneg_right hj0_le hpos_m.le).trans hj_ε_sq
        rw [← Real.sq_sqrt hpos_m.le, ← div_pow] at h1
        exact (sq_le_sq₀ (div_nonneg (norm_nonneg _) hpos_den.le) (norm_nonneg _)).mp h1
      have hlog_lb : -K_norm ≤
          logNormRatio (sys.lam j_ε) sys.g (sys.N j_ε) sys.y₀ y_ε ε (sys.x₀ j_ε) := by
        rw [logNormRatio_def]
        have hmul_le : ‖sys.x₀ j_ε‖ ≤ ‖nilpotentFastProfile (sys.lam j_ε) sys.g (sys.N j_ε)
            sys.y₀ y_ε ε (sys.x₀ j_ε)‖ * √(2 * (M.card : ℝ)) := (div_le_iff₀ hpos_den).mp hnorm_ge
        have hdiv_ge : (√(2 * (M.card : ℝ)))⁻¹ ≤
            ‖nilpotentFastProfile (sys.lam j_ε) sys.g (sys.N j_ε) sys.y₀ y_ε ε (sys.x₀ j_ε)‖ /
              ‖sys.x₀ j_ε‖ := by
          rw [inv_eq_one_div, div_le_div_iff₀ hpos_den (norm_pos_iff.mpr hj_ne), one_mul]
          exact hmul_le
        have hlog1 := Real.log_le_log (inv_pos.mpr hpos_den) hdiv_ge
        rw [Real.log_inv] at hlog1; linarith [le_max_right (Real.log (‖sys.x₀‖ / √x_min_sq))
          (Real.log (√(2 * (M.card : ℝ))))]
      have hstep := (trueExit_branch_ineq sys hj_ε hε.1 hL_Φ ha_min hK_norm_nn hC_u
        (Finset.inf'_le a hj_ε) (htay j_ε hj_ε y_ε hy_y0Y) (hrem_y j_ε hj_act)).2 hlog_lb
      have hshift : (nilpotentOrder (sys.N j_ε) (sys.x₀ j_ε) : ℝ) * sys.g sys.exitPoint 0 /
          sys.lam j_ε sys.exitPoint 0 ≤ sys.exitShiftCoeff := by
        rw [sys.exitShiftCoeff_def]
        exact Finset.le_sup' (fun j ↦ (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) *
          sys.g sys.exitPoint 0 / sys.lam j sys.exitPoint 0) hj_ε
      have hshift_prod : ((nilpotentOrder (sys.N j_ε) (sys.x₀ j_ε) : ℝ) * sys.g sys.exitPoint 0 /
          sys.lam j_ε sys.exitPoint 0) * ε * Real.log (1 / ε) ≤
          sys.exitShiftCoeff * ε * Real.log (1 / ε) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hshift (mul_nonneg hε.1.le hlog1_nn)
      linarith
    rw [abs_le]; constructor <;> linarith
  exact isBigO_sub_shift_of_ineq (div_nonneg (div_nonneg hL_Φ zero_lt_two.le) ha_min.le)
    sys.tendsto_trueExitPoint hineq

/-- When every dominant branch at `y_E` has nilpotent order `0`, `y_E^ε = y_E + O(ε)`. -/
theorem trueExitPoint_isBigO_id_of_orders_zero {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n)
    (hd : ∀ j ∈ sys.dominantBlocks, nilpotentOrder (sys.N j) (sys.x₀ j) = 0) :
    (fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) =O[𝓝[>] 0] id := by
  simpa only [sys.exitShiftCoeff_eq_zero_iff.mpr hd, zero_mul, sub_zero] using
    sys.trueExitPoint_asymptotic

/-- General `O(ε log (1 / ε))` exit-point convergence rate. -/
theorem trueExitPoint_isBigO_eps_mul_log_inv {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) :
    (fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) =O[𝓝[>] 0] (fun ε ↦ ε * Real.log (1 / ε)) := by
  have h1 : (fun ε ↦ sys.trueExitPoint ε -
      (sys.exitPoint - sys.exitShiftCoeff * ε * Real.log (1 / ε))) =O[𝓝[>] 0]
      (fun ε ↦ ε * Real.log (1 / ε)) :=
    sys.trueExitPoint_asymptotic.trans isLittleO_id_eps_mul_log_inv.isBigO
  have h2 : (fun ε ↦ sys.exitShiftCoeff * (ε * Real.log (1 / ε))) =O[𝓝[>] 0]
      (fun ε ↦ ε * Real.log (1 / ε)) :=
    (Asymptotics.isBigO_refl _ _).const_mul_left sys.exitShiftCoeff
  have h3 : (fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) =
      fun ε ↦ (sys.trueExitPoint ε - (sys.exitPoint - sys.exitShiftCoeff * ε * Real.log (1 / ε))) -
        sys.exitShiftCoeff * (ε * Real.log (1 / ε)) := funext fun ε ↦ by ring
  rw [h3]; exact h1.sub h2

/-- When at least one dominant branch at `y_E` has positive nilpotent order, the `ε log (1 / ε)`
shift strictly exceeds `O(ε)`. -/
theorem trueExitPoint_not_isBigO_id_of_exists_order_pos {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n)
    (hd : ∃ j ∈ sys.dominantBlocks, 0 < nilpotentOrder (sys.N j) (sys.x₀ j)) :
    ¬ ((fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) =O[𝓝[>] 0] id) := by
  intro hO
  have hk_pos : 0 < sys.exitShiftCoeff := sys.exitShiftCoeff_pos_iff.mpr hd
  have hasymp : (fun ε ↦ (sys.trueExitPoint ε - sys.exitPoint) +
      sys.exitShiftCoeff * (ε * Real.log (1 / ε))) =O[𝓝[>] 0] id :=
    sys.trueExitPoint_asymptotic.congr_left fun ε ↦ by ring
  have hk_prod : (fun ε ↦ sys.exitShiftCoeff * (ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
    simpa only [add_sub_cancel_left] using hasymp.sub hO
  have hprod : (fun ε ↦ ε * Real.log (1 / ε)) =O[𝓝[>] 0] id :=
    (hk_prod.const_mul_left sys.exitShiftCoeff⁻¹).congr_left fun ε ↦ by simp [hk_pos.ne']
  have hid_little : id =o[𝓝[>] (0 : ℝ)] id := isLittleO_id_eps_mul_log_inv.trans_isBigO hprod
  obtain ⟨ε, hε_pos, hε_le⟩ := (eventually_mem_nhdsWithin.and
    ((Asymptotics.isLittleO_iff.mp hid_little) (by norm_num : (0 : ℝ) < 1 / 2))).exists
  dsimp only [id] at hε_le; rw [Real.norm_eq_abs, abs_of_pos hε_pos] at hε_le
  linarith [show (0 : ℝ) < ε from hε_pos]

/-- When a single active branch `j_star` strictly attains the maximum spectral balance at `y_E`,
`sys.dominantBlocks = {j_star}`. -/
theorem dominantBlocks_eq_singleton_of_unique {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {j_star : Fin r} (hj_star : j_star ∈ sys.activeBlocks)
    (huniq : ∀ j ∈ sys.activeBlocks, j ≠ j_star →
      phiInt (sys.lam j) sys.g sys.y₀ sys.exitPoint 0 <
        phiInt (sys.lam j_star) sys.g sys.y₀ sys.exitPoint 0) :
    sys.dominantBlocks = {j_star} := by
  have hj_dom : j_star ∈ sys.dominantBlocks := by
    obtain ⟨j₀, hj₀⟩ := sys.dominantBlocks_nonempty
    rcases eq_or_ne j₀ j_star with rfl | hne
    · exact hj₀
    · have hlt := huniq j₀ ((sys.mem_dominantBlocks j₀).mp hj₀).1 hne
      rw [((sys.mem_dominantBlocks j₀).mp hj₀).2] at hlt
      have hle := sys.le_phiMax hj_star sys.exitPoint; rw [sys.phiMax_exitPoint] at hle
      linarith
  ext j; simp only [Finset.mem_singleton]
  constructor
  · intro hj; by_contra hne
    have hlt := huniq j ((sys.mem_dominantBlocks j).mp hj).1 hne
    rw [((sys.mem_dominantBlocks j).mp hj).2, ((sys.mem_dominantBlocks j_star).mp hj_dom).2] at hlt
    exact lt_irrefl 0 hlt
  · rintro rfl; exact hj_dom

/-- Explicit evaluation of `sys.exitShiftCoeff` under a unique dominant branch `j_star`. -/
theorem exitShiftCoeff_of_unique_dominant {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {j_star : Fin r} (hj_star : j_star ∈ sys.activeBlocks)
    (huniq : ∀ j ∈ sys.activeBlocks, j ≠ j_star →
      phiInt (sys.lam j) sys.g sys.y₀ sys.exitPoint 0 <
        phiInt (sys.lam j_star) sys.g sys.y₀ sys.exitPoint 0) :
    sys.exitShiftCoeff = (nilpotentOrder (sys.N j_star) (sys.x₀ j_star) : ℝ) *
      sys.g sys.exitPoint 0 / sys.lam j_star sys.exitPoint 0 := by
  have hsing := sys.dominantBlocks_eq_singleton_of_unique hj_star huniq
  rw [sys.exitShiftCoeff_def]; simp [hsing]

/-- Unique-dominant-branch exit-point expansion. -/
theorem trueExitPoint_asymptotic_of_unique_dominant {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {j_star : Fin r} (hj_star : j_star ∈ sys.activeBlocks)
    (huniq : ∀ j ∈ sys.activeBlocks, j ≠ j_star →
      phiInt (sys.lam j) sys.g sys.y₀ sys.exitPoint 0 <
        phiInt (sys.lam j_star) sys.g sys.y₀ sys.exitPoint 0) :
    (fun ε ↦ sys.trueExitPoint ε - (sys.exitPoint -
      ((nilpotentOrder (sys.N j_star) (sys.x₀ j_star) : ℝ) * sys.g sys.exitPoint 0 /
        sys.lam j_star sys.exitPoint 0) * ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
  simpa only [sys.exitShiftCoeff_of_unique_dominant hj_star huniq] using
    sys.trueExitPoint_asymptotic

/-- Under a unique dominant branch `j_star` with nilpotent order `0`, `y_E^ε - y_E = O(ε)`. -/
theorem trueExitPoint_isBigO_id_of_unique_dominant_order_zero {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {j_star : Fin r} (hj_star : j_star ∈ sys.activeBlocks)
    (huniq : ∀ j ∈ sys.activeBlocks, j ≠ j_star →
      phiInt (sys.lam j) sys.g sys.y₀ sys.exitPoint 0 <
        phiInt (sys.lam j_star) sys.g sys.y₀ sys.exitPoint 0)
    (hd : nilpotentOrder (sys.N j_star) (sys.x₀ j_star) = 0) :
    (fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) =O[𝓝[>] 0] id := by
  refine sys.trueExitPoint_isBigO_id_of_orders_zero fun j hj ↦ ?_
  rw [sys.dominantBlocks_eq_singleton_of_unique hj_star huniq, Finset.mem_singleton] at hj
  rwa [hj]

/-- Under a unique dominant branch `j_star` with positive nilpotent order, `y_E^ε - y_E` is not
`O(ε)`. -/
theorem trueExitPoint_not_isBigO_id_of_unique_dominant_order_pos {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {j_star : Fin r} (hj_star : j_star ∈ sys.activeBlocks)
    (huniq : ∀ j ∈ sys.activeBlocks, j ≠ j_star →
      phiInt (sys.lam j) sys.g sys.y₀ sys.exitPoint 0 <
        phiInt (sys.lam j_star) sys.g sys.y₀ sys.exitPoint 0)
    (hd : 0 < nilpotentOrder (sys.N j_star) (sys.x₀ j_star)) :
    ¬ ((fun ε ↦ sys.trueExitPoint ε - sys.exitPoint) =O[𝓝[>] 0] id) := by
  refine sys.trueExitPoint_not_isBigO_id_of_exists_order_pos ⟨j_star, ?_, hd⟩
  rw [sys.dominantBlocks_eq_singleton_of_unique hj_star huniq]
  exact Finset.mem_singleton_self j_star

end CompetingNilpotentSystem

end Papers.arxiv_2610_15670
