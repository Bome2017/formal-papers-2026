module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23944.AsymptoticOpt
public import Papers.arxiv_2605_23944.Concentration
public import Papers.arxiv_2605_23944.FinitePhaseTransition
public import Papers.arxiv_2605_23944.TiltedLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2605_23944.PosteriorUtilityLimit

/-!
# Asymptotic Optimality, Finite-Dimensional Performance Gaps, and Pure-Policy Benchmarks

This module formalizes Theorem 4 (`thm:asym_opt`, Section 3.2), Theorem 5 (`thm: perf_gap`,
Section 3.3), Corollary 9 (`cor:brute_force_gap`, Section 5.1), and Corollary 10
(`cor:comm_gap`, Section 5.2) of Dong, Jhunjhunwala, and Kanoria, *Right-Sizing Communication
and Recommendation Set Size in AI-Assisted Search* (`arXiv:2605.23944v1`), together with
non-vacuity witnesses for the interaction model and asymptotic operating regimes, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23944.rhoOfKappa`: branch-free inverse of `kappaOfRho d`.
* `Papers.arxiv_2605_23944.exists_payoff_approx_uniform`,
  `Papers.arxiv_2605_23944.exists_rhoOfKappa_le_of_commCost_le`: uniform compact-box payoff
  approximation and compact-box confinement for finite-dimensional maximizers.
* `Papers.arxiv_2605_23944.tendsto_optFinitePayoff_and_asympPolicy`,
  `Papers.arxiv_2605_23944.theorem_asym_opt`: Theorem 4 (`thm:asym_opt`).
* `Papers.arxiv_2605_23944.optFinitePayoff_sub_asympPolicy_le`,
  `Papers.arxiv_2605_23944.theorem_perf_gap`: Theorem 5 (`thm: perf_gap`).
* `Papers.arxiv_2605_23944.corollary_brute_force_gap`,
  `Papers.arxiv_2605_23944.corollary_comm_gap`: Corollaries 9 and 10 (`cor:brute_force_gap`,
  `cor:comm_gap`).
* `Papers.arxiv_2605_23944.nonvacuity_model_and_regimes`: non-vacuity joint witnesses.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23944

open MeasureTheory Real Set Filter Topology

/-! ### Branch-Free Inverse of `kappaOfRho` -/

/-- Branch-free inverse of `kappaOfRho d`, sending concentration $\kappa \ge 0$ to the asymptotic
fidelity $\rho \in [0, 1)$ solving $\kappa = \frac{\rho}{1 - \rho^2}(d - 3)$. -/
def rhoOfKappa (d : ℕ) (κ : ℝ) : ℝ :=
  2 * κ / (Real.sqrt (((d : ℝ) - 3) ^ 2 + 4 * κ ^ 2) + ((d : ℝ) - 3))

theorem rhoOfKappa_def : rhoOfKappa = fun (d : ℕ) (κ : ℝ) ↦
    2 * κ / (Real.sqrt (((d : ℝ) - 3) ^ 2 + 4 * κ ^ 2) + ((d : ℝ) - 3)) := by rfl

@[simp]
theorem rhoOfKappa_apply (d : ℕ) (κ : ℝ) :
    rhoOfKappa d κ = 2 * κ / (Real.sqrt (((d : ℝ) - 3) ^ 2 + 4 * κ ^ 2) + ((d : ℝ) - 3)) := by
  rfl

/-- At zero concentration $\kappa = 0$, `rhoOfKappa d 0 = 0`. -/
theorem rhoOfKappa_zero (d : ℕ) : rhoOfKappa d 0 = 0 := by simp [rhoOfKappa_apply]

/-- For $4 \le d$ and $0 \le \kappa$, `rhoOfKappa d κ` lies in $[0, 1)$. -/
theorem rhoOfKappa_mem_Ico {d : ℕ} (hd : 4 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    rhoOfKappa d κ ∈ Ico (0 : ℝ) 1 := by
  set a : ℝ := (d : ℝ) - 3
  have ha : 0 < a := by have h4 : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  set S : ℝ := Real.sqrt (a ^ 2 + 4 * κ ^ 2)
  have hS_sq : S ^ 2 = a ^ 2 + 4 * κ ^ 2 := Real.sq_sqrt (by positivity)
  have hS_gt : 2 * κ < S := by nlinarith [Real.sqrt_nonneg (a ^ 2 + 4 * κ ^ 2), sq_pos_of_pos ha]
  have hden : 0 < S + a := by linarith [Real.sqrt_nonneg (a ^ 2 + 4 * κ ^ 2)]
  rw [rhoOfKappa_apply]
  exact ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by linarith)⟩

/-- Left-right inversion: `kappaOfRho d (rhoOfKappa d κ) = κ` for $4 \le d$. -/
theorem kappaOfRho_rhoOfKappa {d : ℕ} (hd : 4 ≤ d) (κ : ℝ) :
    kappaOfRho d (rhoOfKappa d κ) = κ := by
  set a : ℝ := (d : ℝ) - 3
  have ha : 0 < a := by have h4 : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  set S : ℝ := Real.sqrt (a ^ 2 + 4 * κ ^ 2)
  have hS_sq : S ^ 2 = a ^ 2 + 4 * κ ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 0 < S + a := by linarith [Real.sqrt_nonneg (a ^ 2 + 4 * κ ^ 2)]
  have h1r : 1 - (2 * κ / (S + a)) ^ 2 = 2 * a / (S + a) := by
    field_simp [hden.ne']; nlinarith [hS_sq]
  rw [kappaOfRho_apply, rhoOfKappa_apply]
  change (2 * κ / (S + a)) / (1 - (2 * κ / (S + a)) ^ 2) * a = κ
  rw [h1r]; field_simp [hden.ne', ha.ne']

/-- Right-left inversion: `rhoOfKappa d (kappaOfRho d ρ) = ρ` for $4 \le d$ and
$\rho \in [0, 1)$. -/
theorem rhoOfKappa_kappaOfRho {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    rhoOfKappa d (kappaOfRho d ρ) = ρ := by
  set a : ℝ := (d : ℝ) - 3
  have ha : 0 < a := by have h4 : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  set u : ℝ := 1 - ρ ^ 2
  have hu : 0 < u := by dsimp only [u]; nlinarith [hρ.1, hρ.2]
  have hS : Real.sqrt (a ^ 2 + 4 * (ρ / u * a) ^ 2) = a * (1 + ρ ^ 2) / u := by
    rw [show a ^ 2 + 4 * (ρ / u * a) ^ 2 = (a * (1 + ρ ^ 2) / u) ^ 2 by
      field_simp [hu.ne']; dsimp only [u]; ring, Real.sqrt_sq (by positivity)]
  rw [rhoOfKappa_apply, kappaOfRho_apply]
  change 2 * (ρ / u * a) / (Real.sqrt (a ^ 2 + 4 * (ρ / u * a) ^ 2) + a) = ρ
  rw [hS, show a * (1 + ρ ^ 2) / u + a = 2 * a / u by field_simp [hu.ne']; dsimp only [u]; ring]
  field_simp [hu.ne', ha.ne']

/-- For $4 \le d$, `kappaOfRho d` is strictly increasing on $[0, 1)$. -/
theorem strictMonoOn_kappaOfRho {d : ℕ} (hd : 4 ≤ d) :
    StrictMonoOn (kappaOfRho d) (Ico (0 : ℝ) 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have ha : (0 : ℝ) < (d : ℝ) - 3 := by
    have h4 : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hu₁ : 0 < 1 - ρ₁ ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  have hu₂ : 0 < 1 - ρ₂ ^ 2 := by nlinarith [hρ₂.1, hρ₂.2]
  rw [kappaOfRho_apply, kappaOfRho_apply]
  refine mul_lt_mul_of_pos_right ((div_lt_div_iff₀ hu₁ hu₂).mpr ?_) ha
  have : 0 < (ρ₂ - ρ₁) * (1 + ρ₁ * ρ₂) := mul_pos (sub_pos.mpr hlt) (by nlinarith [hρ₁.1, hρ₂.1])
  linarith

private lemma rhoOfKappa_le_iff {d : ℕ} (hd : 4 ≤ d) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) :
    rhoOfKappa d κ₁ ≤ rhoOfKappa d κ₂ ↔ κ₁ ≤ κ₂ := by
  have h := (strictMonoOn_kappaOfRho hd).le_iff_le
    (rhoOfKappa_mem_Ico hd hκ₁) (rhoOfKappa_mem_Ico hd hκ₂)
  rw [kappaOfRho_rhoOfKappa hd, kappaOfRho_rhoOfKappa hd] at h; exact h.symm

/-! ### Elementary Rate Bounds and Uniform Compact-Box Payoff Approximation -/

private lemma one_le_log_of_four_le {d : ℕ} (hd : 4 ≤ d) : (1 : ℝ) ≤ Real.log (d : ℝ) :=
  (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
    (by have h4 : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith [Real.exp_one_lt_d9]))

private lemma sqrt_log_div_pos {d : ℕ} (hd : 4 ≤ d) :
    0 < Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) :=
  Real.sqrt_pos.mpr (div_pos (by linarith [one_le_log_of_four_le hd]) (by positivity))

private lemma inv_sqrt_le_sqrt_log_div {d : ℕ} (hd : 4 ≤ d) :
    1 / Real.sqrt (d : ℝ) ≤ Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  rw [Real.sqrt_div (by linarith [one_le_log_of_four_le hd])]
  exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr (one_le_log_of_four_le hd))
    (Real.sqrt_nonneg _)

private lemma inv_le_sqrt_log_div {d : ℕ} (hd : 4 ≤ d) :
    1 / (d : ℝ) ≤ Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hsq : Real.sqrt (d : ℝ) ≤ (d : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hsq).trans
    (inv_sqrt_le_sqrt_log_div hd)

private lemma sqrt_div_cube_div {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u) :
    Real.sqrt ((d : ℝ) / u ^ 3) / (d : ℝ) = (1 / Real.sqrt (u ^ 3)) * (1 / Real.sqrt (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [Real.sqrt_div hd_pos.le]
  have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hsu : Real.sqrt (u ^ 3) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hu 3)).ne'
  field_simp [hd_pos.ne', hsd, hsu]; rw [Real.sq_sqrt hd_pos.le]

private lemma tendsto_sqrt_log_div :
    Tendsto (fun d : ℕ ↦ Real.sqrt (Real.log (d : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
  have hzero : Tendsto (fun d : ℕ ↦ Real.sqrt (2 / Real.sqrt (d : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun d : ℕ ↦ (2 : ℝ) / Real.sqrt (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hd_pos)
    rw [Real.log_sqrt hd_pos.le] at h1; linarith
  refine Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right hlog hd_pos.le).trans_eq ?_)
  have hsp : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  field_simp [hsp, hd_pos.ne']; rw [Real.sq_sqrt hd_pos.le]

private lemma exists_const_all_ge_four {f : ℕ → ℝ} {d₀ : ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hge : ∀ d, d₀ ≤ d → f d ≤ K₀ * Real.sqrt (Real.log (d : ℝ) / (d : ℝ))) :
    ∃ K > 0, ∀ d, 4 ≤ d → f d ≤ K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  let g : ℕ → ℝ := fun k ↦ max 0 (f k / Real.sqrt (Real.log (k : ℝ) / (k : ℝ)))
  let S : ℝ := ∑ k ∈ Finset.Ico 4 d₀, g k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  refine ⟨K₀ + S, by linarith, fun d hd ↦ ?_⟩
  by_cases h : d₀ ≤ d
  · exact (hge d h).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · have hmem : d ∈ Finset.Ico 4 d₀ := Finset.mem_Ico.mpr ⟨hd, by omega⟩
    have hterm : f d / Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) ≤ S :=
      (le_max_right 0 _).trans (Finset.single_le_sum (f := g) (fun _ _ ↦ le_max_left _ _) hmem)
    exact (div_le_iff₀ (sqrt_log_div_pos hd)).mp (by linarith)

private lemma floor_exp_mul_pos {d : ℕ} {α : ℝ} (hα : 0 ≤ α) : 1 ≤ ⌊Real.exp ((d : ℝ) * α)⌋₊ :=
  Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg (Nat.cast_nonneg d) hα))

private lemma floor_exp_log_div {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ⌊Real.exp ((d : ℝ) * (Real.log (n : ℝ) / (d : ℝ)))⌋₊ = n := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [mul_div_cancel₀ _ hd0, Real.exp_log hn0, Nat.floor_natCast]

private lemma search_cost_floor_approx {d : ℕ} (hd : 4 ≤ d) {α : ℝ} (hα : 0 ≤ α) :
    |(1 / (d : ℝ)) * Real.log (⌊Real.exp ((d : ℝ) * α)⌋₊ : ℝ) - α| ≤ Real.log 2 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set n : ℕ := ⌊Real.exp ((d : ℝ) * α)⌋₊
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast floor_exp_mul_pos (d := d) hα
  have hlog_ub : Real.log (n : ℝ) ≤ (d : ℝ) * α :=
    (Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hlog_lb : (d : ℝ) * α - Real.log 2 ≤ Real.log (n : ℝ) := by
    have h2n : Real.exp ((d : ℝ) * α) ≤ 2 * (n : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.exp ((d : ℝ) * α))]
    have h := Real.log_le_log (Real.exp_pos _) h2n
    rw [Real.log_exp, Real.log_mul two_ne_zero (by linarith : (n : ℝ) ≠ 0)] at h; linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le, one_div]; constructor
  · have := mul_le_mul_of_nonneg_left hlog_lb (inv_nonneg.mpr hd_pos.le)
    field_simp [hd_pos.ne'] at this ⊢; linarith
  · have := mul_le_mul_of_nonneg_left hlog_ub (inv_nonneg.mpr hd_pos.le)
    field_simp [hd_pos.ne'] at this ⊢; linarith

private lemma asympPayoff_le_optJoint {c_s c_c ρ α : ℝ} (hs : 0 < c_s) (hc : 0 < c_c)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (hα : 0 ≤ α) : asympPayoff c_s c_c ρ α ≤ optJoint c_s c_c := by
  by_cases h : (ρ, α) = (optRho c_s c_c, optAlpha c_s c_c)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact (asympPayoff_optRho_optAlpha hs hc).le
  · exact (asympPayoff_lt_optJoint_of_ne hs hc hρ hα h).le

/-- Uniform compact-box payoff approximation: for any $c_s, c_c > 0$, $\rho_{\max} \in [0, 1)$,
and $\alpha_{\max} \ge 0$, there exists $K > 0$ such that for all $d \ge 4$,
$\rho \in [0, \rho_{\max}]$, and $\alpha \in [0, \alpha_{\max}]$,
$|\mathcal{P}_d(\kappa(\rho), \lfloor e^{d\alpha} \rfloor) - \mathcal{P}_\infty(\rho, \alpha)|
\le K \sqrt{(\log d)/d}$ under exact $1/d$ cost scaling. -/
theorem exists_payoff_approx_uniform {c_s c_c ρ_max α_max : ℝ}
    (hs : 0 < c_s) (hc : 0 < c_c) (hρ_max : ρ_max ∈ Ico (0 : ℝ) 1) (hα_max : 0 ≤ α_max) :
    ∃ K > 0, ∀ (d : ℕ), 4 ≤ d → ∀ ρ ∈ Icc 0 ρ_max, ∀ α ∈ Icc 0 α_max,
      |payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) (kappaOfRho d ρ)
          ⌊Real.exp ((d : ℝ) * α)⌋₊ - asympPayoff c_s c_c ρ α| ≤
        K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  obtain ⟨d₀, hd₀, K_u, hK_u_pos, hK_u⟩ := exists_expectedMenuUtility_approx_uniform hρ_max hα_max
  set u₀ : ℝ := 1 - ρ_max ^ 2
  have hu₀ : 0 < u₀ := by dsimp only [u₀]; nlinarith [hρ_max.1, hρ_max.2]
  have hu₀_le1 : u₀ ≤ 1 := by dsimp only [u₀]; nlinarith [sq_nonneg ρ_max]
  let K_u' : ℝ := max K_u (2 * Real.sqrt (d₀ : ℝ))
  let K_s : ℝ := c_s * Real.log 2
  let K_c : ℝ := c_c * (klApproxConst / Real.sqrt (u₀ ^ 3) + Real.log (1 / u₀))
  have hK_u'_pos : 0 < K_u' := lt_of_lt_of_le hK_u_pos (le_max_left _ _)
  have hK_s_nn : 0 ≤ K_s := mul_nonneg hs.le (Real.log_nonneg (by norm_num))
  have hK_c_nn : 0 ≤ K_c := mul_nonneg hc.le (add_nonneg
    (div_nonneg klApproxConst_pos.le (Real.sqrt_nonneg _))
    (Real.log_nonneg ((one_le_div hu₀).mpr hu₀_le1)))
  refine ⟨K_u' + K_s + K_c, by linarith, fun d hd ρ hρ α hα ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hρ_ico : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1, hρ.2.trans_lt hρ_max.2⟩
  set n : ℕ := ⌊Real.exp ((d : ℝ) * α)⌋₊
  set S : ℝ := Real.sqrt (Real.log (d : ℝ) / (d : ℝ))
  have hutil : |expectedMenuUtility d (kappaOfRho d ρ) n - asympUtility ρ α| ≤ K_u' * S := by
    by_cases hge : d₀ ≤ d
    · exact (hK_u d hge ρ hρ α hα).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · have h1 := abs_expectedMenuUtility_le_one (d := d) (n := n) (by omega)
        (kappaOfRho_nonneg (d := d) (by omega) hρ_ico)
      have h2 : |asympUtility ρ α| ≤ 1 := by
        have hm := asympUtility_mem_Ico hρ_ico hα.1
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg ρ, hm.1], hm.2.le⟩
      have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
      have hS_lb : 1 / Real.sqrt (d₀ : ℝ) ≤ S := by
        rw [show 1 / Real.sqrt (d₀ : ℝ) = Real.sqrt (1 / (d₀ : ℝ)) by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
        exact Real.sqrt_le_sqrt ((one_div_le_one_div_of_le hd_pos
          (by exact_mod_cast (by omega : d ≤ d₀))).trans
          (div_le_div_of_nonneg_right (one_le_log_of_four_le hd) hd_pos.le))
      calc |expectedMenuUtility d (kappaOfRho d ρ) n - asympUtility ρ α|
            ≤ |expectedMenuUtility d (kappaOfRho d ρ) n| + |asympUtility ρ α| := abs_sub _ _
        _ ≤ 2 := by linarith
        _ = (2 * Real.sqrt (d₀ : ℝ)) * (1 / Real.sqrt (d₀ : ℝ)) := by
            field_simp [(Real.sqrt_pos.mpr hd₀_pos).ne']
        _ ≤ K_u' * S := (mul_le_mul_of_nonneg_left hS_lb (by positivity)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hsearch : |(c_s / (d : ℝ)) * Real.log (n : ℝ) - c_s * α| ≤ K_s * S := by
    rw [show (c_s / (d : ℝ)) * Real.log (n : ℝ) - c_s * α =
      c_s * ((1 / (d : ℝ)) * Real.log (n : ℝ) - α) by ring, abs_mul, abs_of_pos hs]
    calc c_s * |(1 / (d : ℝ)) * Real.log (n : ℝ) - α|
          ≤ c_s * (Real.log 2 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (search_cost_floor_approx hd hα.1) hs.le
      _ = K_s * (1 / (d : ℝ)) := by dsimp only [K_s]; ring
      _ ≤ K_s * S := mul_le_mul_of_nonneg_left (inv_le_sqrt_log_div hd) hK_s_nn
  have hkl : |(c_c / (d : ℝ)) * expectedCommKL d (kappaOfRho d ρ) +
      (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2)| ≤ K_c * S := by
    set u : ℝ := 1 - ρ ^ 2
    have hu : u₀ ≤ u := by dsimp only [u, u₀]; nlinarith [hρ.1, hρ.2]
    have hu_pos : 0 < u := lt_of_lt_of_le hu₀ hu
    have hlog_inv_u : Real.log (1 / u) = -Real.log u := by rw [one_div, Real.log_inv]
    rw [show (c_c / (d : ℝ)) * expectedCommKL d (kappaOfRho d ρ) +
        (1 / 2 : ℝ) * c_c * Real.log u =
        (c_c / (d : ℝ)) * (expectedCommKL d (kappaOfRho d ρ) -
          ((d : ℝ) - 2) / 2 * Real.log (1 / u)) -
        (c_c / (d : ℝ)) * Real.log (1 / u) by
      rw [hlog_inv_u]; field_simp [hd_pos.ne']; ring]
    have h1 : |(c_c / (d : ℝ)) * (expectedCommKL d (kappaOfRho d ρ) -
        ((d : ℝ) - 2) / 2 * Real.log (1 / u))| ≤
        c_c * (klApproxConst / Real.sqrt (u₀ ^ 3)) * S := by
      rw [abs_mul, abs_of_pos (div_pos hc hd_pos)]
      calc (c_c / (d : ℝ)) * |expectedCommKL d (kappaOfRho d ρ) -
              ((d : ℝ) - 2) / 2 * Real.log (1 / u)|
            ≤ (c_c / (d : ℝ)) * (klApproxConst * Real.sqrt ((d : ℝ) / u ^ 3)) :=
              mul_le_mul_of_nonneg_left (expectedCommKL_approx hd hρ_ico)
                (div_nonneg hc.le hd_pos.le)
        _ = c_c * (klApproxConst / Real.sqrt (u ^ 3)) * (1 / Real.sqrt (d : ℝ)) := by
            rw [show (c_c / (d : ℝ)) * (klApproxConst * Real.sqrt ((d : ℝ) / u ^ 3)) =
              c_c * klApproxConst * (Real.sqrt ((d : ℝ) / u ^ 3) / (d : ℝ)) by ring,
              sqrt_div_cube_div (by omega) hu_pos]; ring
        _ ≤ c_c * (klApproxConst / Real.sqrt (u₀ ^ 3)) * S :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left klApproxConst_pos.le (Real.sqrt_pos.mpr (pow_pos hu₀ 3))
                (Real.sqrt_le_sqrt (pow_le_pow_left₀ hu₀.le hu 3))) hc.le)
              (inv_sqrt_le_sqrt_log_div hd) (by positivity)
              (by have := klApproxConst_pos; positivity)
    have h2 : |(c_c / (d : ℝ)) * Real.log (1 / u)| ≤ c_c * Real.log (1 / u₀) * S := by
      have hlog_nn : 0 ≤ Real.log (1 / u) :=
        Real.log_nonneg ((one_le_div hu_pos).mpr (by dsimp only [u]; nlinarith [sq_nonneg ρ]))
      rw [abs_of_nonneg (mul_nonneg (div_nonneg hc.le hd_pos.le) hlog_nn),
        show (c_c / (d : ℝ)) * Real.log (1 / u) = c_c * Real.log (1 / u) * (1 / (d : ℝ)) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.log_le_log (one_div_pos.mpr hu_pos)
        (one_div_le_one_div_of_le hu₀ hu)) hc.le) (inv_le_sqrt_log_div hd) (by positivity)
        (mul_nonneg hc.le (Real.log_nonneg ((one_le_div hu₀).mpr hu₀_le1)))
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [K_c]; ring))
  rw [show payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) (kappaOfRho d ρ) n - asympPayoff c_s c_c ρ α =
      (expectedMenuUtility d (kappaOfRho d ρ) n - asympUtility ρ α) -
      ((c_s / (d : ℝ)) * Real.log (n : ℝ) - c_s * α) -
      ((c_c / (d : ℝ)) * expectedCommKL d (kappaOfRho d ρ) +
        (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2)) by rw [payoff_def, asympPayoff_apply]; ring]
  linarith [abs_sub ((expectedMenuUtility d (kappaOfRho d ρ) n - asympUtility ρ α) -
      ((c_s / (d : ℝ)) * Real.log (n : ℝ) - c_s * α))
      ((c_c / (d : ℝ)) * expectedCommKL d (kappaOfRho d ρ) +
        (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2)),
    abs_sub (expectedMenuUtility d (kappaOfRho d ρ) n - asympUtility ρ α)
      ((c_s / (d : ℝ)) * Real.log (n : ℝ) - c_s * α)]

/-- Compact-box confinement for finite-dimensional maximizers: under $d \lambda_c(d) \to c_c > 0$,
setting $\rho_{\max} = \sqrt{1 - e^{-6/c_c}} \in (0, 1)$, for all sufficiently large $d$, any
$\kappa \ge 0$ with $\lambda_c(d) D_{\mathrm{KL}}(d, \kappa) \le 1$ satisfies
`rhoOfKappa d κ ≤ ρ_max`. -/
theorem exists_rhoOfKappa_le_of_commCost_le {c_c : ℝ} (hc : 0 < c_c) {lam_c : ℕ → ℝ}
    (hlam_c : Tendsto (fun d : ℕ ↦ (d : ℝ) * lam_c d) atTop (𝓝 c_c)) :
    let ρ_max := Real.sqrt (1 - Real.exp (-6 / c_c))
    ρ_max ∈ Ioo (0 : ℝ) 1 ∧
      ∃ d₀ ≥ 4, ∀ (d : ℕ), d₀ ≤ d → ∀ κ : ℝ, 0 ≤ κ →
        lam_c d * expectedCommKL d κ ≤ 1 → rhoOfKappa d κ ≤ ρ_max := by
  intro ρ_max
  have hexp_lt : Real.exp (-6 / c_c) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hc)
  have hexp_pos : 0 < Real.exp (-6 / c_c) := Real.exp_pos _
  have hρ_max_Ioo : ρ_max ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr (by linarith),
      (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one⟩
  refine ⟨hρ_max_Ioo, ?_⟩
  have h1ρ : 1 - ρ_max ^ 2 = Real.exp (-6 / c_c) := by
    dsimp only [ρ_max]; rw [Real.sq_sqrt (by linarith)]; ring
  have hlog : Real.log (1 / (1 - ρ_max ^ 2)) = 6 / c_c := by
    rw [h1ρ, one_div, Real.log_inv, Real.log_exp]; ring
  have hkl_tend : Tendsto (fun d : ℕ ↦ expectedCommKL d (kappaOfRho d ρ_max) / (d : ℝ))
      atTop (𝓝 (3 / c_c)) := by
    have hbase : Tendsto (fun d : ℕ ↦ (((d : ℝ) - 2) / (2 * (d : ℝ))) * (6 / c_c))
        atTop (𝓝 (3 / c_c)) := by
      have h1 : Tendsto (fun d : ℕ ↦ (1 : ℝ) / 2 - 1 / (d : ℝ)) atTop (𝓝 (1 / 2 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have h2 := h1.mul_const (6 / c_c)
      rw [sub_zero, show (1 / 2 : ℝ) * (6 / c_c) = 3 / c_c by ring] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      field_simp [hd0]
    set C_err : ℝ := klApproxConst / Real.sqrt ((1 - ρ_max ^ 2) ^ 3)
    have herr_lim : Tendsto (fun d : ℕ ↦ C_err * (1 / Real.sqrt (d : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun d : ℕ ↦ (1 : ℝ) / Real.sqrt (d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa only [mul_zero] using h0.const_mul C_err
    have hbound : ∀ d : ℕ, 4 ≤ d →
        |expectedCommKL d (kappaOfRho d ρ_max) / (d : ℝ) -
          (((d : ℝ) - 2) / (2 * (d : ℝ))) * (6 / c_c)| ≤ C_err * (1 / Real.sqrt (d : ℝ)) := by
      intro d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hap := expectedCommKL_approx hd ⟨hρ_max_Ioo.1.le, hρ_max_Ioo.2⟩
      rw [hlog] at hap
      have hdiv := div_le_div_of_nonneg_right hap hd_pos.le
      rw [← abs_of_pos hd_pos, ← abs_div, abs_of_pos hd_pos,
        show (expectedCommKL d (kappaOfRho d ρ_max) - ((d : ℝ) - 2) / 2 * (6 / c_c)) / (d : ℝ) =
          expectedCommKL d (kappaOfRho d ρ_max) / (d : ℝ) -
            (((d : ℝ) - 2) / (2 * (d : ℝ))) * (6 / c_c) by ring,
        mul_div_assoc, sqrt_div_cube_div (by omega) (by rw [h1ρ]; exact hexp_pos)] at hdiv
      exact hdiv.trans_eq (by dsimp only [C_err]; ring)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hbase.sub herr_lim)
      (by simpa only [add_zero] using hbase.add herr_lim) ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℕ)] with d hd; linarith [(abs_le.mp (hbound d hd)).1]
    · filter_upwards [eventually_ge_atTop (4 : ℕ)] with d hd; linarith [(abs_le.mp (hbound d hd)).2]
  have hprod_tend : Tendsto (fun d : ℕ ↦ lam_c d * expectedCommKL d (kappaOfRho d ρ_max))
      atTop (𝓝 3) := by
    have hmul := hlam_c.mul hkl_tend
    rw [show c_c * (3 / c_c) = 3 by field_simp [hc.ne']] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp [hd0]
  have hev_gt : ∀ᶠ d : ℕ in atTop, 1 < lam_c d * expectedCommKL d (kappaOfRho d ρ_max) :=
    hprod_tend.eventually (Ioi_mem_nhds (by norm_num))
  have hev_pos : ∀ᶠ d : ℕ in atTop, 0 < (d : ℝ) * lam_c d := hlam_c.eventually (Ioi_mem_nhds hc)
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (4 : ℕ)).and (hev_gt.and hev_pos))
  refine ⟨max d₀ 4, le_max_right _ _, fun d hd κ hκ hcost ↦ ?_⟩
  obtain ⟨hd4, hgt1, hdl_pos⟩ := hd₀ d (le_trans (le_max_left _ _) hd)
  have hlc_pos : 0 < lam_c d := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    nlinarith
  by_contra hnot; push Not at hnot
  have hκ_gt : kappaOfRho d ρ_max < κ := by
    have h := strictMonoOn_kappaOfRho hd4 ⟨hρ_max_Ioo.1.le, hρ_max_Ioo.2⟩
      (rhoOfKappa_mem_Ico hd4 hκ) hnot
    rwa [kappaOfRho_rhoOfKappa hd4] at h
  have hkl_le := monotoneOn_expectedCommKL (d := d) (by omega)
    (kappaOfRho_nonneg (d := d) (by omega) ⟨hρ_max_Ioo.1.le, hρ_max_Ioo.2⟩) hκ hκ_gt.le
  linarith [mul_le_mul_of_nonneg_left hkl_le hlc_pos.le]

private lemma uniform_payoff_approx_of_tendsto {c_s c_c ρ_max α_max : ℝ}
    (hs : 0 < c_s) (hc : 0 < c_c) (hρ_max : ρ_max ∈ Ico (0 : ℝ) 1) (hα_max : 0 ≤ α_max)
    {lam_s lam_c : ℕ → ℝ}
    (hlam_s : Tendsto (fun d : ℕ ↦ (d : ℝ) * lam_s d) atTop (𝓝 c_s))
    (hlam_c : Tendsto (fun d : ℕ ↦ (d : ℝ) * lam_c d) atTop (𝓝 c_c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ ρ ∈ Icc 0 ρ_max, ∀ α ∈ Icc 0 α_max,
      |payoff d (lam_s d) (lam_c d) (kappaOfRho d ρ) ⌊Real.exp ((d : ℝ) * α)⌋₊ -
        asympPayoff c_s c_c ρ α| ≤ ε := by
  obtain ⟨K, _, hK⟩ := exists_payoff_approx_uniform hs hc hρ_max hα_max
  set u₀ : ℝ := 1 - ρ_max ^ 2
  have hu₀ : 0 < u₀ := by dsimp only [u₀]; nlinarith [hρ_max.1, hρ_max.2]
  let M_kl : ℝ := (1 / 2 : ℝ) * Real.log (1 / u₀) + klApproxConst / Real.sqrt (u₀ ^ 3)
  have h1 : ∀ᶠ d : ℕ in atTop, K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) ≤ ε / 3 := by
    have h := tendsto_sqrt_log_div.const_mul K; rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by linarith))
  have h2 : ∀ᶠ d : ℕ in atTop, |(d : ℝ) * lam_s d - c_s| * (α_max + 1) ≤ ε / 3 := by
    have h : Tendsto (fun d : ℕ ↦ |(d : ℝ) * lam_s d - c_s| * (α_max + 1)) atTop (𝓝 0) := by
      simpa using ((hlam_s.sub (tendsto_const_nhds (x := c_s))).abs).mul_const (α_max + 1)
    exact h.eventually (ge_mem_nhds (by linarith))
  have h3 : ∀ᶠ d : ℕ in atTop, |(d : ℝ) * lam_c d - c_c| * M_kl ≤ ε / 3 := by
    have h : Tendsto (fun d : ℕ ↦ |(d : ℝ) * lam_c d - c_c| * M_kl) atTop (𝓝 0) := by
      simpa using ((hlam_c.sub (tendsto_const_nhds (x := c_c))).abs).mul_const M_kl
    exact h.eventually (ge_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (4 : ℕ), h1, h2, h3] with d hd h1d h2d h3d ρ hρ α hα
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hρ_ico : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1, hρ.2.trans_lt hρ_max.2⟩
  set n : ℕ := ⌊Real.exp ((d : ℝ) * α)⌋₊
  have hn1 : 1 ≤ n := floor_exp_mul_pos hα.1
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlog_n_le : Real.log (n : ℝ) / (d : ℝ) ≤ α_max + 1 := by
    have hn_le : Real.log (n : ℝ) ≤ (d : ℝ) * α :=
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
        (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
    calc Real.log (n : ℝ) / (d : ℝ) ≤ ((d : ℝ) * α) / (d : ℝ) :=
          div_le_div_of_nonneg_right hn_le hd_pos.le
      _ = α := mul_div_cancel_left₀ α hd_pos.ne'
      _ ≤ α_max + 1 := by linarith [hα.2]
  have hkl_nn : 0 ≤ expectedCommKL d (kappaOfRho d ρ) / (d : ℝ) :=
    div_nonneg (expectedCommKL_nonneg (d := d) (by omega)
      (kappaOfRho_nonneg (d := d) (by omega) hρ_ico)) hd_pos.le
  have hkl_le : expectedCommKL d (kappaOfRho d ρ) / (d : ℝ) ≤ M_kl := by
    have hu : u₀ ≤ 1 - ρ ^ 2 := by dsimp only [u₀]; nlinarith [hρ.1, hρ.2]
    have hu_pos : 0 < 1 - ρ ^ 2 := lt_of_lt_of_le hu₀ hu
    have hlog_le := Real.log_le_log (one_div_pos.mpr hu_pos) (one_div_le_one_div_of_le hu₀ hu)
    have hlog_nn : 0 ≤ Real.log (1 / (1 - ρ ^ 2)) :=
      Real.log_nonneg ((one_le_div hu_pos).mpr (by nlinarith [sq_nonneg ρ]))
    have hsd : Real.sqrt ((d : ℝ) / (1 - ρ ^ 2) ^ 3) / (d : ℝ) ≤ 1 / Real.sqrt (u₀ ^ 3) := by
      rw [sqrt_div_cube_div (by omega) hu_pos]
      have hinv1 : 1 / Real.sqrt (d : ℝ) ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hd_pos)).mpr
        (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d)))
      exact (mul_le_of_le_one_right (by positivity) hinv1).trans
        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (pow_pos hu₀ 3))
          (Real.sqrt_le_sqrt (pow_le_pow_left₀ hu₀.le hu 3)))
    have hmain : ((d : ℝ) - 2) / 2 * Real.log (1 / (1 - ρ ^ 2)) / (d : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (1 / u₀) := by
      have hd_ratio : ((d : ℝ) - 2) / (2 * (d : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [show ((d : ℝ) - 2) / 2 * Real.log (1 / (1 - ρ ^ 2)) / (d : ℝ) =
        (((d : ℝ) - 2) / (2 * (d : ℝ))) * Real.log (1 / (1 - ρ ^ 2)) by ring]
      exact mul_le_mul hd_ratio hlog_le hlog_nn (by norm_num)
    have hdiv :=
      div_le_div_of_nonneg_right (abs_le.mp (expectedCommKL_approx hd hρ_ico)).2 hd_pos.le
    rw [sub_div] at hdiv
    have hmul_le : klApproxConst * Real.sqrt ((d : ℝ) / (1 - ρ ^ 2) ^ 3) / (d : ℝ) ≤
        klApproxConst / Real.sqrt (u₀ ^ 3) := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hsd klApproxConst_pos.le).trans_eq (by ring)
    dsimp only [M_kl]; linarith
  rw [show payoff d (lam_s d) (lam_c d) (kappaOfRho d ρ) n - asympPayoff c_s c_c ρ α =
      (payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) (kappaOfRho d ρ) n - asympPayoff c_s c_c ρ α) -
      ((d : ℝ) * lam_s d - c_s) * (Real.log (n : ℝ) / (d : ℝ)) -
      ((d : ℝ) * lam_c d - c_c) * (expectedCommKL d (kappaOfRho d ρ) / (d : ℝ)) by
    rw [payoff_def, payoff_def]; field_simp [hd_pos.ne']; ring]
  have ha1 := (hK d hd ρ hρ α hα).trans h1d
  have ha2 : |((d : ℝ) * lam_s d - c_s) * (Real.log (n : ℝ) / (d : ℝ))| ≤ ε / 3 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hlog_n_nn hd_pos.le)]
    exact (mul_le_mul_of_nonneg_left hlog_n_le (abs_nonneg _)).trans h2d
  have ha3 : |((d : ℝ) * lam_c d - c_c) * (expectedCommKL d (kappaOfRho d ρ) / (d : ℝ))| ≤
    ε / 3 := by
    rw [abs_mul, abs_of_nonneg hkl_nn]
    exact (mul_le_mul_of_nonneg_left hkl_le (abs_nonneg _)).trans h3d
  linarith [abs_sub ((payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) (kappaOfRho d ρ) n -
        asympPayoff c_s c_c ρ α) - ((d : ℝ) * lam_s d - c_s) * (Real.log (n : ℝ) / (d : ℝ)))
      (((d : ℝ) * lam_c d - c_c) * (expectedCommKL d (kappaOfRho d ρ) / (d : ℝ))),
    abs_sub (payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) (kappaOfRho d ρ) n - asympPayoff c_s c_c ρ α)
      (((d : ℝ) * lam_s d - c_s) * (Real.log (n : ℝ) / (d : ℝ)))]

private lemma exists_optPolicy_in_box {d : ℕ} (hd : 4 ≤ d) {lam_s lam_c ρ_max α_max : ℝ}
    (hls : 0 < lam_s) (hlc : 0 < lam_c) (hα_ub : 1 / ((d : ℝ) * lam_s) ≤ α_max)
    (hconf : ∀ κ : ℝ, 0 ≤ κ → lam_c * expectedCommKL d κ ≤ 1 → rhoOfKappa d κ ≤ ρ_max) :
    ∃ ρ ∈ Icc 0 ρ_max, ∃ α ∈ Icc 0 α_max,
      ρ ∈ Ico (0 : ℝ) 1 ∧
      payoff d lam_s lam_c (kappaOfRho d ρ) ⌊Real.exp ((d : ℝ) * α)⌋₊ =
        optFinitePayoff d lam_s lam_c := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨κ_d, n_d, hopt⟩ := exists_isOptimalFinitePolicy (d := d) (by omega) hls hlc
  obtain ⟨hκ_d, hn_d, hpay_eq⟩ := (IsOptimalFinitePolicy_def d lam_s lam_c κ_d n_d).mp hopt
  have hpay_nn : 0 ≤ payoff d lam_s lam_c κ_d n_d := by
    rw [hpay_eq]; exact optFinitePayoff_nonneg (d := d) (by omega) hls hlc
  have hcost_ub := payoff_le_one_sub_costs (d := d) (by omega) lam_s lam_c hκ_d hn_d
  have hlog_nn : 0 ≤ Real.log (n_d : ℝ) := Real.log_nonneg (by exact_mod_cast hn_d)
  have hkl_nn : 0 ≤ expectedCommKL d κ_d := expectedCommKL_nonneg (d := d) (by omega) hκ_d
  have hs_cost : lam_s * Real.log (n_d : ℝ) ≤ 1 := by linarith [mul_nonneg hlc.le hkl_nn]
  have hc_cost : lam_c * expectedCommKL d κ_d ≤ 1 := by linarith [mul_nonneg hls.le hlog_nn]
  refine ⟨rhoOfKappa d κ_d, ⟨(rhoOfKappa_mem_Ico hd hκ_d).1, hconf κ_d hκ_d hc_cost⟩,
    Real.log (n_d : ℝ) / (d : ℝ), ⟨div_nonneg hlog_nn hd_pos.le, ?_⟩,
    rhoOfKappa_mem_Ico hd hκ_d, ?_⟩
  · have h1 : ((d : ℝ) * lam_s) * (Real.log (n_d : ℝ) / (d : ℝ)) ≤ 1 := by
      have : ((d : ℝ) * lam_s) * (Real.log (n_d : ℝ) / (d : ℝ)) = lam_s * Real.log (n_d : ℝ) := by
        field_simp [hd_pos.ne']
      linarith
    exact ((le_div_iff₀' (mul_pos hd_pos hls)).mpr h1).trans hα_ub
  · rw [kappaOfRho_rhoOfKappa hd, floor_exp_log_div (by omega) hn_d, hpay_eq]

private lemma optRho_le_rhoMax {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    optRho c_s c_c ≤ Real.sqrt (1 - Real.exp (-6 / c_c)) ∧ optAlpha c_s c_c ≤ 2 / c_s := by
  have hpay_nn : 0 ≤ asympPayoff c_s c_c (optRho c_s c_c) (optAlpha c_s c_c) := by
    rw [asympPayoff_optRho_optAlpha hs hc]; exact (optJoint_pos hs hc).le
  obtain ⟨hρ_ub, hα_ub⟩ := asympPayoff_nonneg_imp_mem_box hs hc
    (optRho_mem_Ico hs hc) (optAlpha_nonneg c_s c_c) hpay_nn
  refine ⟨hρ_ub.trans (Real.sqrt_le_sqrt ?_),
    hα_ub.trans (div_le_div_of_nonneg_right (by norm_num) hs.le)⟩
  linarith [Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num : (-6 : ℝ) ≤ -2) hc.le)]

/-! ### Theorem 4: Asymptotics of Interaction Policy (`thm:asym_opt`) -/

/-- Theorem 4, Part 1 (`thm:asym_opt`, Convergence): under $d \lambda_s(d) \to c_s > 0$ and
$d \lambda_c(d) \to c_c > 0$, both the optimal finite-dimensional payoff and the payoff of the
asymptotically optimal policy $(\kappa^*_\infty, n^*_\infty)$ converge to
$\mathrm{OPT}_{\mathrm{Joint}}(c_s, c_c)$. -/
theorem tendsto_optFinitePayoff_and_asympPolicy {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c)
    {lam_s lam_c : ℕ → ℝ}
    (hlam_s : Tendsto (fun d : ℕ ↦ (d : ℝ) * lam_s d) atTop (𝓝 c_s))
    (hlam_c : Tendsto (fun d : ℕ ↦ (d : ℝ) * lam_c d) atTop (𝓝 c_c)) :
    Tendsto (fun d : ℕ ↦ optFinitePayoff d (lam_s d) (lam_c d))
        atTop (𝓝 (optJoint c_s c_c)) ∧
      Tendsto (fun d : ℕ ↦ payoff d (lam_s d) (lam_c d)
          (kappaOfRho d (optRho c_s c_c)) ⌊Real.exp ((d : ℝ) * optAlpha c_s c_c)⌋₊)
        atTop (𝓝 (optJoint c_s c_c)) := by
  obtain ⟨hρ_max_Ioo, d₁, _, hconf⟩ := exists_rhoOfKappa_le_of_commCost_le hc hlam_c
  set ρ_max : ℝ := Real.sqrt (1 - Real.exp (-6 / c_c))
  set α_max : ℝ := 2 / c_s
  have hρ_max_Ico : ρ_max ∈ Ico (0 : ℝ) 1 := ⟨hρ_max_Ioo.1.le, hρ_max_Ioo.2⟩
  obtain ⟨hopt_ρ_le, hopt_α_le⟩ := optRho_le_rhoMax hs hc
  have hopt_ρ_mem : optRho c_s c_c ∈ Icc 0 ρ_max := ⟨(optRho_mem_Ico hs hc).1, hopt_ρ_le⟩
  have hopt_α_mem : optAlpha c_s c_c ∈ Icc 0 α_max := ⟨optAlpha_nonneg c_s c_c, hopt_α_le⟩
  have hasymp : Tendsto (fun d : ℕ ↦ payoff d (lam_s d) (lam_c d)
      (kappaOfRho d (optRho c_s c_c)) ⌊Real.exp ((d : ℝ) * optAlpha c_s c_c)⌋₊)
      atTop (𝓝 (optJoint c_s c_c)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (uniform_payoff_approx_of_tendsto hs hc hρ_max_Ico
      (by positivity : 0 ≤ α_max) hlam_s hlam_c (half_pos hε))
    refine ⟨N, fun d hd ↦ ?_⟩
    rw [Real.dist_eq, ← asympPayoff_optRho_optAlpha hs hc]
    exact (hN d hd _ hopt_ρ_mem _ hopt_α_mem).trans_lt (half_lt_self hε)
  refine ⟨?_, hasymp⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  have hev_s : ∀ᶠ d : ℕ in atTop, c_s / 2 ≤ (d : ℝ) * lam_s d :=
    hlam_s.eventually (le_mem_nhds (half_lt_self hs))
  have hev_c : ∀ᶠ d : ℕ in atTop, 0 < (d : ℝ) * lam_c d := hlam_c.eventually (Ioi_mem_nhds hc)
  have hev_unif := uniform_payoff_approx_of_tendsto hs hc hρ_max_Ico
    (by positivity : 0 ≤ α_max) hlam_s hlam_c (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max d₁ 4)).and (hev_s.and (hev_c.and hev_unif)))
  refine ⟨N, fun d hd ↦ ?_⟩
  obtain ⟨hd_ge, hds, hdc, hunif⟩ := hN d hd
  have hd4 : 4 ≤ d := le_trans (le_max_right _ _) hd_ge
  have hdd₁ : d₁ ≤ d := le_trans (le_max_left _ _) hd_ge
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hls_pos : 0 < lam_s d := by nlinarith
  have hlc_pos : 0 < lam_c d := by nlinarith
  have hlb : optJoint c_s c_c - ε / 2 ≤ optFinitePayoff d (lam_s d) (lam_c d) := by
    have h1 := (abs_le.mp (hunif _ hopt_ρ_mem _ hopt_α_mem)).1
    rw [asympPayoff_optRho_optAlpha hs hc] at h1
    linarith [le_optFinitePayoff (d := d) (by omega) hls_pos hlc_pos
      (kappaOfRho_nonneg (d := d) (by omega) (optRho_mem_Ico hs hc))
      (floor_exp_mul_pos (d := d) (optAlpha_nonneg c_s c_c))]
  have hub : optFinitePayoff d (lam_s d) (lam_c d) ≤ optJoint c_s c_c + ε / 2 := by
    have hα_ub : 1 / ((d : ℝ) * lam_s d) ≤ α_max := by
      dsimp only [α_max]
      rw [show (2 : ℝ) / c_s = 1 / (c_s / 2) by field_simp [hs.ne']]
      exact one_div_le_one_div_of_le (half_pos hs) hds
    obtain ⟨ρ_d, hρ_d, α_d, hα_d, hρ_d_ico, hpay_eq⟩ :=
      exists_optPolicy_in_box hd4 hls_pos hlc_pos hα_ub (hconf d hdd₁)
    have h1 := (abs_le.mp (hunif ρ_d hρ_d α_d hα_d)).2
    rw [hpay_eq] at h1
    linarith [asympPayoff_le_optJoint hs hc hρ_d_ico hα_d.1]
  rw [Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hε)

/-- Theorem 4 (`thm:asym_opt`, Asymptotics of Interaction Policy): combines Part 1 (convergence of
both optimal finite-dimensional payoff and the asymptotic policy payoff to
$\mathrm{OPT}_{\mathrm{Joint}}$), Part 2 (global monotonicity and derivative signs of
$\rho^*$ and $\alpha^*$ in $(c_s, c_c)$), and Part 3 (existence of a positive search-only
threshold $\bar c_c(c_s) > 0$). -/
theorem theorem_asym_opt {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c)
    {lam_s lam_c : ℕ → ℝ}
    (hlam_s : Tendsto (fun d : ℕ ↦ (d : ℝ) * lam_s d) atTop (𝓝 c_s))
    (hlam_c : Tendsto (fun d : ℕ ↦ (d : ℝ) * lam_c d) atTop (𝓝 c_c)) :
    (Tendsto (fun d : ℕ ↦ optFinitePayoff d (lam_s d) (lam_c d))
        atTop (𝓝 (optJoint c_s c_c)) ∧
      Tendsto (fun d : ℕ ↦ payoff d (lam_s d) (lam_c d)
          (kappaOfRho d (optRho c_s c_c)) ⌊Real.exp ((d : ℝ) * optAlpha c_s c_c)⌋₊)
        atTop (𝓝 (optJoint c_s c_c))) ∧
    ((AntitoneOn (optRho c_s) (Ioi 0) ∧
      MonotoneOn (fun s ↦ optRho s c_c) (Ioi 0) ∧
      MonotoneOn (optAlpha c_s) (Ioi 0) ∧
      AntitoneOn (fun s ↦ optAlpha s c_c) (Ioi 0)) ∧
      (deriv (optRho c_s) c_c ≤ 0 ∧
      0 ≤ deriv (fun s ↦ optRho s c_c) c_s ∧
      0 ≤ deriv (optAlpha c_s) c_c ∧
      deriv (fun s ↦ optAlpha s c_c) c_s ≤ 0)) ∧
    (∃ c_bar > 0, ∀ c_c' > c_bar, optRho c_s c_c' = 0) :=
  ⟨tendsto_optFinitePayoff_and_asympPolicy hs hc hlam_s hlam_c,
    ⟨⟨antitoneOn_optRho_right hs, monotoneOn_optRho_left hc,
      monotoneOn_optAlpha_right hs, antitoneOn_optAlpha_left hc⟩,
     ⟨deriv_optRho_right_nonpos hs hc, deriv_optRho_left_nonneg hs hc,
      deriv_optAlpha_right_nonneg hs hc, deriv_optAlpha_left_nonpos hs hc⟩⟩,
    ⟨commThreshold c_s, commThreshold_pos hs, fun _ hgt ↦
      (optRho_eq_zero_iff hs (lt_trans (commThreshold_pos hs) hgt)).mpr hgt.le⟩⟩

/-! ### Theorem 5: Finite-Dimensional Performance Gap (`thm: perf_gap`) -/

private lemma tendsto_mul_div_self (c : ℝ) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * (c / (d : ℝ))) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  exact (mul_div_cancel₀ c hd0).symm

/-- Direct `optFinitePayoff` form of Theorem 5: under $\lambda_s = c_s/d$ and $\lambda_c = c_c/d$,
the performance gap between `optFinitePayoff d (c_s / d) (c_c / d)` and the asymptotic policy
$(\kappa^*_\infty, n^*_\infty)$ is $O(\sqrt{(\log d)/d})$ uniformly over all $d \ge 4$. -/
theorem optFinitePayoff_sub_asympPolicy_le {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    ∃ K > 0, ∀ (d : ℕ), 4 ≤ d →
      let κ_inf := kappaOfRho d (optRho c_s c_c)
      let n_inf := ⌊Real.exp ((d : ℝ) * optAlpha c_s c_c)⌋₊
      0 ≤ optFinitePayoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) -
          payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) κ_inf n_inf ∧
        optFinitePayoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) -
          payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) κ_inf n_inf ≤
          K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  obtain ⟨hρ_max_Ioo, d₀, _, hconf⟩ :=
    exists_rhoOfKappa_le_of_commCost_le hc (tendsto_mul_div_self c_c)
  set ρ_max : ℝ := Real.sqrt (1 - Real.exp (-6 / c_c))
  set α_max : ℝ := 2 / c_s
  have hρ_max_Ico : ρ_max ∈ Ico (0 : ℝ) 1 := ⟨hρ_max_Ioo.1.le, hρ_max_Ioo.2⟩
  obtain ⟨K₁, hK₁_pos, hK₁⟩ :=
    exists_payoff_approx_uniform hs hc hρ_max_Ico (α_max := α_max) (by positivity)
  obtain ⟨hopt_ρ_le, hopt_α_le⟩ := optRho_le_rhoMax hs hc
  have hopt_ρ_mem : optRho c_s c_c ∈ Icc 0 ρ_max := ⟨(optRho_mem_Ico hs hc).1, hopt_ρ_le⟩
  have hopt_α_mem : optAlpha c_s c_c ∈ Icc 0 α_max := ⟨optAlpha_nonneg c_s c_c, hopt_α_le⟩
  let gap : ℕ → ℝ := fun d ↦
    optFinitePayoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) -
      payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) (kappaOfRho d (optRho c_s c_c))
        ⌊Real.exp ((d : ℝ) * optAlpha c_s c_c)⌋₊
  have hgap_ge : ∀ d, max d₀ 4 ≤ d → gap d ≤ (2 * K₁) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
    intro d hd
    have hd4 : 4 ≤ d := le_trans (le_max_right _ _) hd
    have hdd₀ : d₀ ≤ d := le_trans (le_max_left _ _) hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hα_ub : 1 / ((d : ℝ) * (c_s / (d : ℝ))) ≤ α_max := by
      rw [mul_div_cancel₀ _ hd_pos.ne']; exact div_le_div_of_nonneg_right (by norm_num) hs.le
    obtain ⟨ρ_d, hρ_d, α_d, hα_d, hρ_d_ico, hpay_eq⟩ :=
      exists_optPolicy_in_box hd4 (div_pos hs hd_pos) (div_pos hc hd_pos) hα_ub (hconf d hdd₀)
    have hub_opt := (abs_le.mp (hK₁ d hd4 ρ_d hρ_d α_d hα_d)).2
    rw [hpay_eq] at hub_opt
    have hlb_inf := (abs_le.mp (hK₁ d hd4 _ hopt_ρ_mem _ hopt_α_mem)).1
    rw [asympPayoff_optRho_optAlpha hs hc] at hlb_inf
    dsimp only [gap]; linarith [asympPayoff_le_optJoint hs hc hρ_d_ico hα_d.1]
  obtain ⟨K, hK_pos, hK⟩ := exists_const_all_ge_four (by linarith : 0 < 2 * K₁) hgap_ge
  refine ⟨K, hK_pos, fun d hd ↦ ⟨?_, hK d hd⟩⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  linarith [le_optFinitePayoff (d := d) (by omega) (div_pos hs hd_pos) (div_pos hc hd_pos)
    (kappaOfRho_nonneg (d := d) (by omega) (optRho_mem_Ico hs hc))
    (floor_exp_mul_pos (d := d) (optAlpha_nonneg c_s c_c))]

/-- Theorem 5 (`thm: perf_gap`, Performance Gap): for $c_s, c_c > 0$, there exists $K > 0$
such that for all $d \ge 4$ and every optimal finite-dimensional policy $(\kappa^*_d, n^*_d)$
at $\lambda_s = c_s / d$, $\lambda_c = c_c / d$,
$0 \le \mathcal{P}_d(\kappa^*_d, n^*_d) - \mathcal{P}_d(\kappa^*_\infty, n^*_\infty)
\le K \sqrt{(\log d) / d}$. -/
theorem theorem_perf_gap {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    ∃ K > 0, ∀ (d : ℕ), 4 ≤ d → ∀ κ_d n_d,
      IsOptimalFinitePolicy d (c_s / (d : ℝ)) (c_c / (d : ℝ)) κ_d n_d →
        let κ_inf := kappaOfRho d (optRho c_s c_c)
        let n_inf := ⌊Real.exp ((d : ℝ) * optAlpha c_s c_c)⌋₊
        0 ≤ payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) κ_d n_d -
            payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) κ_inf n_inf ∧
          payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) κ_d n_d -
            payoff d (c_s / (d : ℝ)) (c_c / (d : ℝ)) κ_inf n_inf ≤
            K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := optFinitePayoff_sub_asympPolicy_le hs hc
  refine ⟨K, hK_pos, fun d hd κ_d n_d hopt ↦ ?_⟩
  have heq := ((IsOptimalFinitePolicy_def d (c_s / (d : ℝ)) (c_c / (d : ℝ)) κ_d n_d).mp hopt).2.2
  simpa only [heq] using hK d hd

/-! ### Pure Policy Performance Gaps: Corollaries 9 and 10 -/

/-- Corollary 9 (`cor:brute_force_gap`, Pure-Search Performance Gap): for $c_s > 0$, the
performance gap between $\max_n \mathcal{P}_d(0, n)$ and
$\mathcal{P}_d(0, \lfloor e^{d \alpha^*(c_s)} \rfloor)$ at $\lambda_s = c_s / d$ is
$O(\sqrt{(\log d)/d})$ uniformly over all $d \ge 4$. -/
theorem corollary_brute_force_gap {c_s : ℝ} (hs : 0 < c_s) :
    ∃ K > 0, ∀ (d : ℕ), 4 ≤ d →
      |optFinitePayoff_pureSearch d (c_s / (d : ℝ)) -
        payoff d (c_s / (d : ℝ)) 0 0 ⌊Real.exp ((d : ℝ) * optSearchAlpha c_s)⌋₊| ≤
        K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  set α_max : ℝ := max (1 / c_s) (optSearchAlpha c_s)
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_payoff_approx_uniform hs zero_lt_one
    (by simp : (0 : ℝ) ∈ Ico 0 1) (le_trans (by positivity) (le_max_left _ _) : 0 ≤ α_max)
  have hsearch_nn : 0 ≤ optSearch c_s := by
    have h0 := (isMaxOn_optSearchAlpha hs 1 le_rfl).1
    have haz : asympPayoff c_s 1 0 0 = 0 := by
      simp [asympPayoff_apply, asympUtility_zero_left le_rfl]
    linarith
  refine ⟨2 * K₁, by linarith, fun d hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hls_pos : 0 < c_s / (d : ℝ) := div_pos hs hd_pos
  have hα_star_pos : 0 < optSearchAlpha c_s := optSearchAlpha_pos hs
  set n_inf : ℕ := ⌊Real.exp ((d : ℝ) * optSearchAlpha c_s)⌋₊
  have hdiff_nn : 0 ≤ optFinitePayoff_pureSearch d (c_s / (d : ℝ)) -
      payoff d (c_s / (d : ℝ)) 0 0 n_inf := by
    linarith [le_optFinitePayoff_pureSearch (d := d) (by omega) hls_pos
      (floor_exp_mul_pos (d := d) hα_star_pos.le)]
  rw [abs_of_nonneg hdiff_nn]
  have hκ0 : kappaOfRho d 0 = 0 := by simp [kappaOfRho_apply]
  have hlb : optSearch c_s - K₁ * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) ≤
      payoff d (c_s / (d : ℝ)) 0 0 n_inf := by
    have h1 := (abs_le.mp (hK₁ d hd 0 ⟨le_rfl, le_rfl⟩ (optSearchAlpha c_s)
      ⟨hα_star_pos.le, le_max_right _ _⟩)).1
    rw [hκ0, payoff_zero_eq_pureSearch, asympPayoff_zero_optSearchAlpha hs 1] at h1; linarith
  have hub : optFinitePayoff_pureSearch d (c_s / (d : ℝ)) ≤
      optSearch c_s + K₁ * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
    rw [optFinitePayoff_pureSearch_def]
    refine csSup_le ⟨payoff d (c_s / (d : ℝ)) 0 0 1, 1, le_rfl, rfl⟩ ?_
    rintro y ⟨n, hn, rfl⟩
    by_cases hpay : 0 ≤ payoff d (c_s / (d : ℝ)) 0 0 n
    · have hcost := payoff_le_one_sub_costs (d := d) (by omega) (c_s / (d : ℝ)) 0 le_rfl hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      set α_n : ℝ := Real.log (n : ℝ) / (d : ℝ)
      have hα_n_le : α_n ≤ α_max := by
        have h1 : c_s * α_n ≤ 1 := by
          have : c_s * α_n = (c_s / (d : ℝ)) * Real.log (n : ℝ) := by dsimp only [α_n]; ring
          linarith
        exact ((le_div_iff₀' hs).mpr h1).trans (le_max_left _ _)
      have h2 := (abs_le.mp (hK₁ d hd 0 ⟨le_rfl, le_rfl⟩ α_n
        ⟨div_nonneg hlog_nn hd_pos.le, hα_n_le⟩)).2
      rw [hκ0, payoff_zero_eq_pureSearch, floor_exp_log_div (by omega) hn] at h2
      linarith [(isMaxOn_optSearchAlpha hs 1 (div_nonneg hlog_nn hd_pos.le)).1]
    · linarith [mul_nonneg hK₁_pos.le (Real.sqrt_nonneg (Real.log (d : ℝ) / (d : ℝ)))]
  linarith

/-- Corollary 10 (`cor:comm_gap`, Pure-Communication Comparison and Performance Gap): for
$c_c > 0$, $\rho^*(c_s, c_c) \le \rho^*(c_c)$ for all $c_s > 0$,
$\rho^*(c_s, c_c) \to \rho^*(c_c)$ as $c_s \to \infty$, and setting
$\kappa^*_\infty = \frac{\rho^*(c_c)}{1 - (\rho^*(c_c))^2} d$, the pure-communication
performance gap $|\max_\kappa \mathcal{P}_d(\kappa, 1) - \mathcal{P}_d(\kappa^*_\infty, 1)|$
at $\lambda_c = c_c / d$ is $O(\sqrt{(\log d)/d})$ uniformly over all $d \ge 4$. -/
theorem corollary_comm_gap {c_c : ℝ} (hc : 0 < c_c) :
    (∀ c_s > 0, optRho c_s c_c ≤ optCommRho c_c) ∧
      Tendsto (fun c_s ↦ optRho c_s c_c) atTop (𝓝 (optCommRho c_c)) ∧
      ∃ K > 0, ∀ (d : ℕ), 4 ≤ d →
        let κ_inf := optCommRho c_c / (1 - (optCommRho c_c) ^ 2) * (d : ℝ)
        |optFinitePayoff_pureComm d (c_c / (d : ℝ)) -
          payoff d 0 (c_c / (d : ℝ)) κ_inf 1| ≤
          K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  refine ⟨fun _ hs ↦ optRho_le_optCommRho hs hc, tendsto_optRho_optCommRho hc, ?_⟩
  set ρ_star : ℝ := optCommRho c_c
  have hρ_star : ρ_star ∈ Ico (0 : ℝ) 1 := optCommRho_mem_Ico hc
  have hu_star : 0 < 1 - ρ_star ^ 2 := by nlinarith [hρ_star.1, hρ_star.2]
  obtain ⟨hρ_max_Ioo, d₁, _, hconf⟩ :=
    exists_rhoOfKappa_le_of_commCost_le hc (tendsto_mul_div_self c_c)
  set ρ_max : ℝ := Real.sqrt (1 - Real.exp (-6 / c_c))
  set r_hi : ℝ := max ρ_max ((ρ_star + 1) / 2)
  have hr_hi_Ico : r_hi ∈ Ico (0 : ℝ) 1 :=
    ⟨le_trans hρ_max_Ioo.1.le (le_max_left _ _), max_lt hρ_max_Ioo.2 (by linarith [hρ_star.2])⟩
  have hρ_star_lt : ρ_star < r_hi := lt_of_lt_of_le (by linarith [hρ_star.2]) (le_max_right _ _)
  have hu_hi : 0 < 1 - r_hi ^ 2 := by nlinarith [hr_hi_Ico.1, hr_hi_Ico.2]
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_payoff_approx_uniform zero_lt_one hc hr_hi_Ico le_rfl
  have hcomm_nn : 0 ≤ optComm c_c := by
    have h0 := (isMaxOn_optCommRho 1 hc (by simp : (0 : ℝ) ∈ Ico 0 1)).1
    have haz : asympPayoff 1 c_c 0 0 = 0 := by
      simp [asympPayoff_apply, asympUtility_zero_right (by simp : (0 : ℝ) ∈ Ico 0 1)]
    linarith
  let d₂ : ℕ := max (max d₁ 4) (Nat.ceil (3 / (r_hi - ρ_star)) + 4)
  let K₀ : ℝ := 2 * K₁ + 12 * c_c / (1 - r_hi ^ 2)
  let gap : ℕ → ℝ := fun d ↦
    |optFinitePayoff_pureComm d (c_c / (d : ℝ)) -
      payoff d 0 (c_c / (d : ℝ)) (ρ_star / (1 - ρ_star ^ 2) * (d : ℝ)) 1|
  have hgap_ge : ∀ d, d₂ ≤ d → gap d ≤ K₀ * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
    intro d hd
    have hd4 : 4 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
    have hdd₁ : d₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hdm3_pos : (0 : ℝ) < (d : ℝ) - 3 := by
      have h4 : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd4; linarith
    set κ_inf : ℝ := ρ_star / (1 - ρ_star ^ 2) * (d : ℝ)
    have hκ_inf_nn : 0 ≤ κ_inf := by have := hρ_star.1; positivity
    have hdiff_nn : 0 ≤ optFinitePayoff_pureComm d (c_c / (d : ℝ)) -
        payoff d 0 (c_c / (d : ℝ)) κ_inf 1 := by
      linarith [le_optFinitePayoff_pureComm (d := d) (by omega) (div_pos hc hd_pos) hκ_inf_nn]
    dsimp only [gap]; rw [abs_of_nonneg hdiff_nn]
    have hfloor0 : ⌊Real.exp ((d : ℝ) * 0)⌋₊ = 1 := by simp
    have hub_opt : optFinitePayoff_pureComm d (c_c / (d : ℝ)) ≤
        optComm c_c + K₁ * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
      rw [optFinitePayoff_pureComm_def]
      refine csSup_le ⟨payoff d 0 (c_c / (d : ℝ)) 0 1, 0, le_rfl, rfl⟩ ?_
      rintro y ⟨κ, hκ, rfl⟩
      by_cases hpay : 0 ≤ payoff d 0 (c_c / (d : ℝ)) κ 1
      · have hcost : (c_c / (d : ℝ)) * expectedCommKL d κ ≤ 1 := by
          have := payoff_le_one_sub_costs (d := d) (by omega) 0 (c_c / (d : ℝ)) hκ le_rfl
          simp only [Nat.cast_one, Real.log_one, mul_zero, sub_zero] at this; linarith
        have hρ_mem : rhoOfKappa d κ ∈ Icc 0 r_hi :=
          ⟨(rhoOfKappa_mem_Ico hd4 hκ).1, (hconf d hdd₁ κ hκ hcost).trans (le_max_left _ _)⟩
        have h1 := (abs_le.mp (hK₁ d hd4 (rhoOfKappa d κ) hρ_mem 0 ⟨le_rfl, le_rfl⟩)).2
        rw [hfloor0, kappaOfRho_rhoOfKappa hd4, payoff_one_eq_pureComm] at h1
        linarith [(isMaxOn_optCommRho 1 hc (rhoOfKappa_mem_Ico hd4 hκ)).1]
      · linarith [mul_nonneg hK₁_pos.le (Real.sqrt_nonneg (Real.log (d : ℝ) / (d : ℝ)))]
    set ρ_d : ℝ := rhoOfKappa d κ_inf
    have hρ_d_Ico : ρ_d ∈ Ico (0 : ℝ) 1 := rhoOfKappa_mem_Ico hd4 hκ_inf_nn
    have hρ_le_ρd : ρ_star ≤ ρ_d := by
      have hκ_le : kappaOfRho d ρ_star ≤ κ_inf := by
        rw [kappaOfRho_apply]; dsimp only [κ_inf]
        exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hρ_star.1 hu_star.le)
      have := (rhoOfKappa_le_iff hd4 (kappaOfRho_nonneg (d := d) (by omega) hρ_star)
        hκ_inf_nn).mpr hκ_le
      rwa [rhoOfKappa_kappaOfRho hd4 hρ_star] at this
    have hρd_sub : ρ_d - ρ_star ≤ 3 / ((d : ℝ) - 3) := by
      have hu_d : 0 < 1 - ρ_d ^ 2 := by nlinarith [hρ_d_Ico.1, hρ_d_Ico.2]
      have hκ_eq : ρ_d / (1 - ρ_d ^ 2) * ((d : ℝ) - 3) = ρ_star / (1 - ρ_star ^ 2) * (d : ℝ) := by
        have h := kappaOfRho_rhoOfKappa hd4 κ_inf; rw [kappaOfRho_apply] at h; exact h
      have hratio : (ρ_d - ρ_star) * (1 + ρ_d * ρ_star) / (1 - ρ_d ^ 2) =
          3 * ρ_star / ((d : ℝ) - 3) := by
        field_simp [hu_d.ne', hu_star.ne', hdm3_pos.ne'] at hκ_eq ⊢
        nlinarith [hu_star]
      have hge1 : ρ_d - ρ_star ≤ (ρ_d - ρ_star) * (1 + ρ_d * ρ_star) / (1 - ρ_d ^ 2) := by
        rw [le_div_iff₀ hu_d]
        nlinarith [sub_nonneg.mpr hρ_le_ρd, mul_nonneg hρ_d_Ico.1 hρ_star.1, sq_nonneg ρ_d]
      linarith [div_le_div_of_nonneg_right (by linarith [hρ_star.2] : 3 * ρ_star ≤ 3) hdm3_pos.le]
    have hρd_le_rhi : ρ_d ≤ r_hi := by
      have hceil : (Nat.ceil (3 / (r_hi - ρ_star)) : ℝ) + 4 ≤ (d : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) hd : Nat.ceil (3 / (r_hi - ρ_star)) + 4 ≤ d)
      have h3_le : 3 / (r_hi - ρ_star) ≤ (d : ℝ) - 3 := (Nat.le_ceil _).trans (by linarith)
      have hdiv_le : 3 / ((d : ℝ) - 3) ≤ r_hi - ρ_star :=
        (div_le_iff₀ hdm3_pos).mpr (by linarith [(div_le_iff₀ (sub_pos.mpr hρ_star_lt)).mp h3_le])
      linarith
    have happrox_d := (abs_le.mp (hK₁ d hd4 ρ_d ⟨hρ_d_Ico.1, hρd_le_rhi⟩ 0 ⟨le_rfl, le_rfl⟩)).1
    rw [hfloor0, kappaOfRho_rhoOfKappa hd4, payoff_one_eq_pureComm] at happrox_d
    have hlip : optComm c_c - asympPayoff 1 c_c ρ_d 0 ≤
        12 * c_c / (1 - r_hi ^ 2) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
      rw [← asympPayoff_optCommRho_zero 1 hc, asympPayoff_apply, asympPayoff_apply,
        asympUtility_zero_right hρ_star, asympUtility_zero_right hρ_d_Ico]
      have hu_d : 1 - r_hi ^ 2 ≤ 1 - ρ_d ^ 2 := by nlinarith [hρ_d_Ico.1, hρd_le_rhi]
      have hu_d_pos : 0 < 1 - ρ_d ^ 2 := lt_of_lt_of_le hu_hi hu_d
      have hlog_sub : Real.log (1 - ρ_star ^ 2) - Real.log (1 - ρ_d ^ 2) ≤
          (ρ_d ^ 2 - ρ_star ^ 2) / (1 - ρ_d ^ 2) := by
        rw [← Real.log_div hu_star.ne' hu_d_pos.ne']
        exact (Real.log_le_sub_one_of_pos (div_pos hu_star hu_d_pos)).trans_eq
          (by field_simp [hu_d_pos.ne']; ring)
      have hsq_diff : ρ_d ^ 2 - ρ_star ^ 2 ≤ 6 / ((d : ℝ) - 3) :=
        calc ρ_d ^ 2 - ρ_star ^ 2 = (ρ_d - ρ_star) * (ρ_d + ρ_star) := by ring
          _ ≤ (3 / ((d : ℝ) - 3)) * 2 :=
              mul_le_mul hρd_sub (by linarith [hρ_d_Ico.2, hρ_star.2])
                (by linarith [hρ_d_Ico.1, hρ_star.1]) (by positivity)
          _ = 6 / ((d : ℝ) - 3) := by ring
      have hdm3_inv : 1 / ((d : ℝ) - 3) ≤ 4 / (d : ℝ) := by
        rw [div_le_div_iff₀ hdm3_pos hd_pos]
        have h4 : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd4
        linarith
      have hfrac_le : (ρ_d ^ 2 - ρ_star ^ 2) / (1 - ρ_d ^ 2) ≤
          24 / (1 - r_hi ^ 2) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) :=
        calc (ρ_d ^ 2 - ρ_star ^ 2) / (1 - ρ_d ^ 2)
              ≤ (6 / ((d : ℝ) - 3)) / (1 - r_hi ^ 2) :=
                div_le_div₀ (by positivity) hsq_diff hu_hi hu_d
          _ = 6 / (1 - r_hi ^ 2) * (1 / ((d : ℝ) - 3)) := by ring
          _ ≤ 6 / (1 - r_hi ^ 2) * (4 / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hdm3_inv (by positivity)
          _ = 24 / (1 - r_hi ^ 2) * (1 / (d : ℝ)) := by ring
          _ ≤ 24 / (1 - r_hi ^ 2) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left (inv_le_sqrt_log_div hd4) (by positivity)
      have hlog_bound : (1 / 2 : ℝ) * c_c * (Real.log (1 - ρ_star ^ 2) - Real.log (1 - ρ_d ^ 2)) ≤
          12 * c_c / (1 - r_hi ^ 2) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) :=
        ((mul_le_mul_of_nonneg_left (hlog_sub.trans hfrac_le) (by positivity)).trans_eq (by ring))
      nlinarith [hρ_star.1, hρ_le_ρd]
    dsimp only [K₀]; linarith
  exact exists_const_all_ge_four (by dsimp only [K₀]; positivity) hgap_ge

/-! ### Non-Vacuity Joint-Hypothesis Witnesses -/

/-- Non-vacuity witnesses for the interaction model and asymptotic operating regimes:
(a) at $d = 15$, the sphere carrier is nonempty, the prior and three-stage interaction laws are
probability measures, and a globally optimal finite-dimensional policy exists;
(b) at $(c_s, c_c) = (2, 1/10)$, the asymptotic optimum lies strictly in the hybrid regime with
strict gain over both pure benchmarks;
(c) at $(c_s, c_c) = (1, 2)$, the asymptotic optimum lies in the search-only regime with
$\rho^*(1, 2) = 0$ and $\mathrm{OPT}_{\mathrm{Joint}}(1, 2) = \mathrm{OPT}_{\mathrm{Search}}(1)$. -/
theorem nonvacuity_model_and_regimes :
    (Nonempty (FeatureSphere 15) ∧
      IsProbabilityMeasure (priorMeasure 15) ∧
      IsProbabilityMeasure (interactionMeasure 15 1 15) ∧
      ∃ κ n, IsOptimalFinitePolicy 15 (1 / 15) (1 / 30) κ n) ∧
    (0 < optRho 2 (1 / 10) ∧ 0 < optAlpha 2 (1 / 10) ∧
      max (optSearch 2) (optComm (1 / 10)) < optJoint 2 (1 / 10)) ∧
    (optRho 1 2 = 0 ∧ optJoint 1 2 = optSearch 1) := by
  refine ⟨⟨nonempty_featureSphere (by omega),
    isProbabilityMeasure_priorMeasure (by omega),
    isProbabilityMeasure_interactionMeasure (by omega) zero_le_one 15,
    exists_isOptimalFinitePolicy (by omega) (by norm_num) (by norm_num)⟩, ?_, ?_⟩
  · have hthr : (1 / 10 : ℝ) < commThreshold 2 := by
      set R : ℝ := 1 / 2 + Real.sqrt (1 / 4 + 1 / (2 : ℝ) ^ 2)
      have hR_gt1 : 1 < R := by
        have : (1 / 2 : ℝ) < Real.sqrt (1 / 4 + 1 / (2 : ℝ) ^ 2) :=
          Real.lt_sqrt_of_sq_lt (by norm_num)
        dsimp only [R]; linarith
      have hR_lt : R < 5 / 4 := by
        have : Real.sqrt (1 / 4 + 1 / (2 : ℝ) ^ 2) < 3 / 4 :=
          (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        dsimp only [R]; linarith
      have hexp : Real.exp (-2 * optSearchAlpha 2) = 1 / R := by
        rw [optSearchAlpha_def]; dsimp only
        rw [show -2 * ((1 / 2 : ℝ) * Real.log R) = -Real.log R by ring,
          Real.exp_neg, Real.exp_log (by linarith : 0 < R), one_div]
      have h1R_nn : 0 ≤ 1 - Real.exp (-2 * optSearchAlpha 2) := by
        rw [hexp]; exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hR_gt1.le)
      set v : ℝ := Real.sqrt (1 - Real.exp (-2 * optSearchAlpha 2))
      have hv_sq : 1 - v ^ 2 = 1 / R := by dsimp only [v]; rw [Real.sq_sqrt h1R_nn, hexp]; ring
      have hv_lt1 : v < 1 := by
        have hlt : 1 - Real.exp (-2 * optSearchAlpha 2) < 1 := by
          rw [hexp]; linarith [one_div_pos.mpr (by linarith : 0 < R)]
        exact (Real.sqrt_lt_sqrt h1R_nn hlt).trans_eq Real.sqrt_one
      have hinvR : (4 / 5 : ℝ) < 1 / R := by
        rw [show (4 / 5 : ℝ) = 1 / (5 / 4) by norm_num]
        exact one_div_lt_one_div_of_lt (by linarith) hR_lt
      rw [commThreshold_def]; dsimp only
      change (1 / 10 : ℝ) < (1 - v ^ 2) * (2 - v); rw [hv_sq]; nlinarith
    exact hybrid_regime_strict (by norm_num) (by norm_num) hthr
  · have hle : commThreshold 1 ≤ 2 :=
      (commThreshold_lt_self (by norm_num : (0 : ℝ) < 1)).le.trans (by norm_num)
    exact ⟨(optRho_eq_zero_iff (by norm_num) (by norm_num)).mpr hle,
      (optAlpha_eq_optSearchAlpha_of_le (by norm_num) hle).2⟩

/-- Non-vacuity witnesses for tilted sampling classes (`tiltedSamplingClass`, `samplingClass`),
asymptotic tilted separation (`optJoint < optTiltedPayoff`), and the weighted two-group
preference decomposition (`weightedPayoff_eq_decomp`) at $d = 15 = 7 + 8$. -/
theorem nonvacuity_tilted_and_weighted :
    ((fun m : FeatureSphere 15 ↦ tiltedKernel m (1 / 2)) ∈ tiltedSamplingClass 15 ∧
      (fun m : FeatureSphere 15 ↦ posteriorMeasure m 1) ∈ samplingClass 15) ∧
    (optJoint 2 (1 / 10) < optTiltedPayoff 2 (1 / 10) ∧
      0 < Real.sqrt (1 - tiltOptZ (1 / 10))) ∧
    weightedPayoff 7 8 (1 / 2)
        (Set.Ioo_subset_Icc_self ⟨by norm_num, by norm_num⟩) (1 / 15) (1 / 30) (1 / 30) 1 2 2 3 =
      (1 / 2 : ℝ) ^ 2 * payoff 7 ((1 / 15) / (1 / 2 : ℝ) ^ 2) ((1 / 30) / (1 / 2 : ℝ) ^ 2) 1 2 +
        (1 - (1 / 2 : ℝ) ^ 2) *
          payoff 8 ((1 / 15) / (1 - (1 / 2 : ℝ) ^ 2)) ((1 / 30) / (1 - (1 / 2 : ℝ) ^ 2)) 2 3 := by
  refine ⟨⟨tiltedKernel_mem_tiltedSamplingClass 15 ⟨by norm_num, by norm_num⟩,
    posteriorMeasure_mem_samplingClass (by omega) zero_le_one⟩,
    ⟨optJoint_lt_optTiltedPayoff_of_lt (by norm_num) (by norm_num),
      (tilted_pure_comm_regime (by norm_num : (0 : ℝ) < 1 / 10)
        (by norm_num : (1 / 10 : ℝ) < 2)).1⟩,
    weightedPayoff_eq_decomp (by omega) (by omega) ⟨by norm_num, by norm_num⟩
      (1 / 15) (1 / 30) (1 / 30) zero_le_one (by norm_num) (by omega) (by omega)⟩

end Papers.arxiv_2605_23944

end
