module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31376.GammaReduction
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Non-Endpoint Multivariate Gamma Optimization and Asymptotic Vanishing

Formalization of the second half of Section 5.4 (The hard case II: the non-endpoint Gamma bound)
of *The sharp threshold for rainbow stackings of random edge-colourings* by Hong Liu, Guorui Ma,
Yangrui Xiang, and Zhifei Yan (`rainbow_stacking.tex`,
lines 815–935), proved under standard Lean axioms.

## Main declarations

- **Continuous Gamma objective & compact region**: `gammaCoordObj`, `gammaCoordObj_one`,
  `gammaCoordObj_natCast`, `gammaProfileObj`, `gammaSumTerm_eq_exp_gammaProfileObj`,
  `nonEndpointContinuousRegion`, `mem_nonEndpointContinuousRegion_iff`,
  `invChooseTwo_mem_nonEndpointContinuousRegion`.
- **Constant-block endpoint maximization & boundary reduction**: `one_third_lt_digamma_two`,
  `digamma_two_pos`, `blockObj`, `blockObjDeriv`, `blockObjDeriv_one`, `hasDerivAt_blockObj`,
  `convexOn_blockObjDeriv`, `blockObj_le_max_endpoints`, `exists_boundary_maximizer`.
- **Boundary-vector estimates**: `eventually_gammaCoordObj_smallWeightX0_le`,
  `sum_prefix_gammaCoordObj_natCast_eq`, `sum_prefix_gammaCoordObj_natCast_le`,
  `nonEndpointLogFactDiff`, `nonEndpointEdgeDiff`, `gammaCoordObj_nonEndpointCutoffZ_sub`,
  `tendsto_sub_nonEndpointCutoffZ_div_div_log`, `tendsto_nonEndpointCutoffZ_div_natCast`,
  `tendsto_nonEndpointEdgeDiff_div`, `tendsto_nonEndpointLogFactDiff_div_sub_mul_log`,
  `tendsto_nonEndpointLogFactDiff_div`,
  `tendsto_nonEndpointEdgeDiff_div_rhoEndpoint_mul_logFactDiff`,
  `eventually_boundary_gammaProfileObj_le`, `eventually_gammaProfileObj_le`.
- **Non-endpoint vanishing & witnesses**: `card_nonEndpointWeightProfiles_le`,
  `tendsto_nonEndpoint_gammaSum_zero`, `tendsto_nonEndpoint_treeDefectSum_zero`,
  `tendsto_filter_admissibleTreeDefects_nonEndpoint_zero`,
  `tendsto_mul_nonEndpoint_treeDefectSum_zero`,
  `tendsto_mul_filter_admissibleTreeDefects_nonEndpoint_zero`,
  `exists_mem_nonEndpointContinuousRegion`, `exists_notMem_nonEndpointContinuousRegion`.

## Source correspondence

- Section 5.4 (`\label{subsec:hard_regime_non}`, lines 815–935):
  - `\label{eq:continuous-region}` (lines 824–836): `gammaCoordObj`, `gammaProfileObj`,
    `gammaSumTerm_eq_exp_gammaProfileObj`, `nonEndpointContinuousRegion`,
    `invChooseTwo_mem_nonEndpointContinuousRegion`.
  - `\label{eq:boundary-set}` (lines 838–862): `one_third_lt_digamma_two`, `blockObj`,
    `blockObjDeriv`, `hasDerivAt_blockObj`, `convexOn_blockObjDeriv`,
    `blockObj_le_max_endpoints`, `exists_boundary_maximizer`.
  - `\label{eq:x0-bound}` and `\label{eq:partial-n-negative}` (lines 864–877):
    `eventually_gammaCoordObj_smallWeightX0_le`, `gammaCoordObj_one`,
    `sum_prefix_gammaCoordObj_natCast_eq`, `sum_prefix_gammaCoordObj_natCast_le`.
  - `\label{eq:H-M-asymptotics}`, and `\label{eq:z-n-difference}`
    (lines 878–891): `nonEndpointLogFactDiff`, `nonEndpointEdgeDiff`,
    `tendsto_nonEndpointLogFactDiff_div_sub_mul_log`, `tendsto_nonEndpointLogFactDiff_div`,
    `tendsto_nonEndpointEdgeDiff_div`,
    `tendsto_nonEndpointEdgeDiff_div_rhoEndpoint_mul_logFactDiff`,
    `gammaCoordObj_nonEndpointCutoffZ_sub`.
  - `\label{eq:boundary-estimate-final}` and `\label{lem:nonendpoint-contribution-detailed}`
    (lines 893–934): `eventually_boundary_gammaProfileObj_le`, `eventually_gammaProfileObj_le`,
    `card_nonEndpointWeightProfiles_le`, `tendsto_nonEndpoint_gammaSum_zero`,
    `tendsto_nonEndpoint_treeDefectSum_zero`, `tendsto_mul_nonEndpoint_treeDefectSum_zero`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2606_31376

/-! ### 1. Continuous Gamma Objective and Compact Optimization Region -/

section ContinuousRegion

private lemma choose_two_real (m : ℕ) :
    (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

/-- Single-coordinate continuous Gamma log-objective
$g_j(x) := \frac{j + 1}{\rho} \frac{x(x - 1)}{2} - \log \Gamma(x + 1)$ (0-indexed in `j`). -/
noncomputable def gammaCoordObj (ρ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ((j + 1 : ℕ) : ℝ) / ρ * (x * (x - 1) / 2) - Real.log (Real.Gamma (x + 1))

theorem gammaCoordObj_def (ρ : ℝ) (j : ℕ) (x : ℝ) :
    gammaCoordObj ρ j x =
      ((j + 1 : ℕ) : ℝ) / ρ * (x * (x - 1) / 2) - Real.log (Real.Gamma (x + 1)) := by rfl

/-- At $x = 1$, `gammaCoordObj ρ j 1 = 0`. -/
@[simp, grind =]
theorem gammaCoordObj_one (ρ : ℝ) (j : ℕ) : gammaCoordObj ρ j 1 = 0 := by
  rw [gammaCoordObj_def, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Real.log_one]
  ring

/-- At natural arguments $x = k$, `gammaCoordObj` evaluates to
$\frac{(j + 1) \binom{k}{2}}{\rho} - \log(k!)$. -/
theorem gammaCoordObj_natCast (ρ : ℝ) (j k : ℕ) :
    gammaCoordObj ρ j (k : ℝ) =
      ((j + 1 : ℕ) : ℝ) * (k.choose 2 : ℝ) / ρ - logFact k := by
  rw [gammaCoordObj_def, ← choose_two_real, Real.Gamma_nat_eq_factorial, ← logFact_def]
  ring

/-- Multivariate continuous Gamma log-objective $\Phi(x) := \sum_{j=0}^{d-1} g_j(x_j)$. -/
noncomputable def gammaProfileObj {d : ℕ} (ρ : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, gammaCoordObj ρ j.val (x j)

theorem gammaProfileObj_def {d : ℕ} (ρ : ℝ) (x : Fin d → ℝ) :
    gammaProfileObj ρ x = ∑ j : Fin d, gammaCoordObj ρ j.val (x j) := by rfl

/-- Exact bridge between the discrete summand `gammaSumTerm ρ K` and `gammaProfileObj` evaluated
at $x_j = h(K_j)$. -/
theorem gammaSumTerm_eq_exp_gammaProfileObj {d : ℕ} (ρ : ℝ) (K : Fin d → ℕ) :
    gammaSumTerm ρ K = Real.exp (gammaProfileObj ρ (fun j ↦ invChooseTwo (K j : ℝ))) := by
  rw [gammaSumTerm_def, gammaProfileObj_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gammaCoordObj_def, invChooseTwo_mul_sub_one_div_two (Nat.cast_nonneg (K j))]
  ring

/-- Compact continuous region
$\mathcal{R}_{d, n} := \{x : \mathrm{Fin}\,d \to \mathbb{R} \mid n \ge x_1 \ge \cdots \ge x_d \ge 1,
\; x_1 \ge x_0(n), \; x_d \le z(n)\}$. -/
def nonEndpointContinuousRegion (d n : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ j : Fin d, 1 ≤ x j ∧ x j ≤ (n : ℝ)) ∧
    Antitone x ∧
    (∀ h : 0 < d, (smallWeightX0 n : ℝ) ≤ x ⟨0, h⟩) ∧
    (∀ h : 0 < d, x ⟨d - 1, Nat.sub_lt h zero_lt_one⟩ ≤ (nonEndpointCutoffZ n : ℝ))}

theorem nonEndpointContinuousRegion_def (d n : ℕ) :
    nonEndpointContinuousRegion d n =
      {x | (∀ j : Fin d, 1 ≤ x j ∧ x j ≤ (n : ℝ)) ∧
        Antitone x ∧
        (∀ h : 0 < d, (smallWeightX0 n : ℝ) ≤ x ⟨0, h⟩) ∧
        (∀ h : 0 < d, x ⟨d - 1, Nat.sub_lt h zero_lt_one⟩ ≤ (nonEndpointCutoffZ n : ℝ))} := by
  rfl

/-- Membership characterization of `nonEndpointContinuousRegion d n`. -/
@[simp, grind =]
theorem mem_nonEndpointContinuousRegion_iff {d n : ℕ} {x : Fin d → ℝ} :
    x ∈ nonEndpointContinuousRegion d n ↔
      (∀ j : Fin d, 1 ≤ x j ∧ x j ≤ (n : ℝ)) ∧
        Antitone x ∧
        (∀ h : 0 < d, (smallWeightX0 n : ℝ) ≤ x ⟨0, h⟩) ∧
        (∀ h : 0 < d, x ⟨d - 1, Nat.sub_lt h zero_lt_one⟩ ≤ (nonEndpointCutoffZ n : ℝ)) := by
  rfl

/-- Every discrete weight profile `K ∈ nonEndpointWeightProfiles d n` maps under `invChooseTwo`
into the continuous region `nonEndpointContinuousRegion d n`. -/
theorem invChooseTwo_mem_nonEndpointContinuousRegion {d n : ℕ} {K : Fin d → ℕ}
    (hK : K ∈ nonEndpointWeightProfiles d n) :
    (fun j ↦ invChooseTwo (K j : ℝ)) ∈ nonEndpointContinuousRegion d n := by
  obtain ⟨hleN, hanti, hK0, hz⟩ := mem_nonEndpointWeightProfiles_iff.mp hK
  rw [mem_nonEndpointContinuousRegion_iff]
  refine ⟨fun j ↦ ⟨one_le_invChooseTwo (Nat.cast_nonneg _), ?_⟩,
    fun i j hij ↦ invChooseTwo_mono (Nat.cast_nonneg _) (by exact_mod_cast hanti hij),
    fun hd ↦ ?_, hz⟩
  · have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
    have hN_pos : 0 < n.choose 2 := by
      rw [← edgeCount_def]
      exact lt_of_le_of_lt (Nat.zero_le _) ((hK0 hd).trans_le (hleN ⟨0, hd⟩))
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0] at hN_pos
      exact absurd hN_pos (by decide)
    exact (invChooseTwo_natCast_le_iff hn1).mpr (by rw [← edgeCount_def]; exact hleN j)
  · rcases Nat.eq_zero_or_pos (smallWeightX0 n) with hx0 | hx0
    · rw [hx0, Nat.cast_zero]
      exact (invChooseTwo_pos (Nat.cast_nonneg _)).le
    · exact ((natCast_lt_invChooseTwo_iff hx0).mpr (by
        rw [← smallWeightK0_def]; exact hK0 hd)).le

end ContinuousRegion

/-! ### 2. Constant-Block Endpoint Maximization and Boundary Reduction -/

section BoundaryReduction

/-- Quantitative positivity $\psi(2) = 1 - \gamma > 1 / 3$ of the digamma function at $2$. -/
theorem one_third_lt_digamma_two : (1 / 3 : ℝ) < Real.digamma 2 := by
  have h1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.digamma_apply_add_one h1, Real.digamma_one]
    ring
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]

/-- Strict positivity $\psi(2) > 0$. -/
theorem digamma_two_pos : 0 < Real.digamma 2 :=
  lt_trans (by norm_num) one_third_lt_digamma_two

/-- Single-variable objective $F(X) := \frac{A_0}{\rho} \frac{X(X - 1)}{2} - B_0 \log \Gamma(X + 1)$
of a constant coordinate block. -/
noncomputable def blockObj (A₀ B₀ ρ X : ℝ) : ℝ :=
  A₀ / ρ * (X * (X - 1) / 2) - B₀ * Real.log (Real.Gamma (X + 1))

theorem blockObj_def (A₀ B₀ ρ X : ℝ) :
    blockObj A₀ B₀ ρ X =
      A₀ / ρ * (X * (X - 1) / 2) - B₀ * Real.log (Real.Gamma (X + 1)) := by rfl

/-- First derivative $F'(X) := \frac{A_0 (2 X - 1)}{2 \rho} - B_0 \psi(X + 1)$ of `blockObj`. -/
noncomputable def blockObjDeriv (A₀ B₀ ρ X : ℝ) : ℝ :=
  A₀ * (2 * X - 1) / (2 * ρ) - B₀ * Real.digamma (X + 1)

theorem blockObjDeriv_def (A₀ B₀ ρ X : ℝ) :
    blockObjDeriv A₀ B₀ ρ X =
      A₀ * (2 * X - 1) / (2 * ρ) - B₀ * Real.digamma (X + 1) := by rfl

/-- Value $F'(1) = \frac{A_0}{2 \rho} - B_0 \psi(2)$ of `blockObjDeriv` at $X = 1$. -/
theorem blockObjDeriv_one (A₀ B₀ ρ : ℝ) :
    blockObjDeriv A₀ B₀ ρ 1 = A₀ / (2 * ρ) - B₀ * Real.digamma 2 := by
  rw [blockObjDeriv_def, show (1 : ℝ) + 1 = 2 by norm_num]
  ring

/-- On $(-1, \infty)$, `blockObj A₀ B₀ ρ` has derivative `blockObjDeriv A₀ B₀ ρ X` at `X`. -/
theorem hasDerivAt_blockObj (A₀ B₀ ρ : ℝ) {X : ℝ} (hX : -1 < X) :
    HasDerivAt (blockObj A₀ B₀ ρ) (blockObjDeriv A₀ B₀ ρ X) X := by
  have hquad : HasDerivAt (fun x : ℝ ↦ A₀ / ρ * (x * (x - 1) / 2))
      (A₀ * (2 * X - 1) / (2 * ρ)) X := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * (x - 1)) (1 * (X - 1) + X * 1) X :=
      (hasDerivAt_id X).mul ((hasDerivAt_id X).sub_const 1)
    have h2 := (h1.div_const 2).const_mul (A₀ / ρ)
    convert h2 using 1
    ring
  have hne : ∀ m : ℕ, X + 1 ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlg : HasDerivAt (fun x : ℝ ↦ B₀ * Real.log (Real.Gamma (x + 1)))
      (B₀ * Real.digamma (X + 1)) X := by
    have hc := (Real.hasDerivAt_log_Gamma hne).comp X ((hasDerivAt_id X).add_const 1)
    have hc' : HasDerivAt (fun x : ℝ ↦ Real.log (Real.Gamma (x + 1)))
        (Real.digamma (X + 1)) X := by
      simpa [Function.comp_def] using hc
    exact hc'.const_mul B₀
  have hsub := hquad.sub hlg
  rw [blockObjDeriv_def]
  exact hsub

/-- Because $\psi$ is concave on $(0, \infty)$, `blockObjDeriv A₀ B₀ ρ` is convex on $[1, \infty)$
whenever $B_0 \ge 0$. -/
theorem convexOn_blockObjDeriv (A₀ : ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (ρ : ℝ) :
    ConvexOn ℝ (Set.Ici 1) (blockObjDeriv A₀ B₀ ρ) := by
  refine ⟨convex_Ici 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Set.mem_Ici] at hx hy
  have hdig := Real.strictConcaveOn_digamma_Ioi.concaveOn.2
    (show (0 : ℝ) < x + 1 by linarith) (show (0 : ℝ) < y + 1 by linarith) ha hb hab
  simp only [smul_eq_mul] at hdig ⊢
  have harg : a * (x + 1) + b * (y + 1) = a * x + b * y + 1 := by linear_combination hab
  rw [harg] at hdig
  have hlin : A₀ * (2 * (a * x + b * y) - 1) / (2 * ρ) =
      a * (A₀ * (2 * x - 1) / (2 * ρ)) + b * (A₀ * (2 * y - 1) / (2 * ρ)) := by
    linear_combination (A₀ / (2 * ρ)) * hab
  rw [blockObjDeriv_def, blockObjDeriv_def, blockObjDeriv_def, hlin]
  nlinarith

/-- Endpoint maximization on $[u, v] \subseteq [1, \infty)$: whenever $B_0 \ge 0$ and
$F'(1) = \frac{A_0}{2 \rho} - B_0 \psi(2) < 0$, `blockObj A₀ B₀ ρ` attains its maximum on $[u, v]$
at one of the endpoints `u` or `v`. -/
theorem blockObj_le_max_endpoints {A₀ B₀ ρ u v x : ℝ} (hB₀ : 0 ≤ B₀)
    (h1 : A₀ / (2 * ρ) < B₀ * Real.digamma 2) (hu : 1 ≤ u) (huv : u ≤ v)
    (hx : x ∈ Set.Icc u v) :
    blockObj A₀ B₀ ρ x ≤ max (blockObj A₀ B₀ ρ u) (blockObj A₀ B₀ ρ v) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hux
  · exact le_max_left _ _
  rcases eq_or_lt_of_le hx.2 with rfl | hxv
  · exact le_max_right _ _
  by_contra hgt
  push Not at hgt
  have hfu : blockObj A₀ B₀ ρ u < blockObj A₀ B₀ ρ x := (le_max_left _ _).trans_lt hgt
  have hfv : blockObj A₀ B₀ ρ v < blockObj A₀ B₀ ρ x := (le_max_right _ _).trans_lt hgt
  have hcont₁ : ContinuousOn (blockObj A₀ B₀ ρ) (Set.Icc u x) :=
    fun z hz ↦ (hasDerivAt_blockObj A₀ B₀ ρ (by linarith [hz.1])).continuousAt.continuousWithinAt
  have hderiv₁ : ∀ z ∈ Set.Ioo u x,
      HasDerivAt (blockObj A₀ B₀ ρ) (blockObjDeriv A₀ B₀ ρ z) z :=
    fun z hz ↦ hasDerivAt_blockObj A₀ B₀ ρ (by linarith [hz.1])
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope (blockObj A₀ B₀ ρ)
    (blockObjDeriv A₀ B₀ ρ) hux hcont₁ hderiv₁
  have hc₁_pos : 0 < blockObjDeriv A₀ B₀ ρ c₁ := by
    rw [hslope₁]
    exact div_pos (sub_pos.mpr hfu) (sub_pos.mpr hux)
  have hcont₂ : ContinuousOn (blockObj A₀ B₀ ρ) (Set.Icc x v) :=
    fun z hz ↦ (hasDerivAt_blockObj A₀ B₀ ρ (by linarith [hz.1])).continuousAt.continuousWithinAt
  have hderiv₂ : ∀ z ∈ Set.Ioo x v,
      HasDerivAt (blockObj A₀ B₀ ρ) (blockObjDeriv A₀ B₀ ρ z) z :=
    fun z hz ↦ hasDerivAt_blockObj A₀ B₀ ρ (by linarith [hz.1])
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope (blockObj A₀ B₀ ρ)
    (blockObjDeriv A₀ B₀ ρ) hxv hcont₂ hderiv₂
  have hc₂_neg : blockObjDeriv A₀ B₀ ρ c₂ < 0 := by
    rw [hslope₂]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hfv) (sub_pos.mpr hxv)
  have hc₁_gt1 : 1 < c₁ := lt_of_le_of_lt hu hc₁.1
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hden_pos : 0 < c₂ - 1 := by linarith
  let t : ℝ := (c₁ - 1) / (c₂ - 1)
  have ht_pos : 0 < t := div_pos (by linarith) hden_pos
  have ht_lt1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hconv := (convexOn_blockObjDeriv A₀ hB₀ ρ).2 (le_rfl : (1 : ℝ) ≤ 1)
    (show (1 : ℝ) ≤ c₂ by linarith) (show 0 ≤ 1 - t by linarith) ht_pos.le (by ring)
  simp only [smul_eq_mul] at hconv
  have hcomb : (1 - t) * 1 + t * c₂ = c₁ := by
    dsimp only [t]
    field_simp [hden_pos.ne']
    ring
  rw [hcomb, blockObjDeriv_one] at hconv
  have hg1_neg : A₀ / (2 * ρ) - B₀ * Real.digamma 2 < 0 := sub_neg.mpr h1
  nlinarith

private noncomputable def replaceLevel {d : ℕ} (x : Fin d → ℝ) (v t : ℝ) : Fin d → ℝ :=
  fun j ↦ if x j = v then t else x j

private lemma gammaProfileObj_replaceLevel {d : ℕ} (ρ : ℝ) (x : Fin d → ℝ) (v t : ℝ) :
    gammaProfileObj ρ (replaceLevel x v t) =
      blockObj (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ x j = v), ((j.val + 1 : ℕ) : ℝ))
        ((Finset.univ.filter (fun j : Fin d ↦ x j = v)).card : ℝ) ρ t +
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ x j = v), gammaCoordObj ρ j.val (x j) := by
  classical
  rw [gammaProfileObj_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x j = v)]
  congr 1
  · have hS : ∀ j ∈ Finset.univ.filter (fun j : Fin d ↦ x j = v),
        gammaCoordObj ρ j.val (replaceLevel x v t j) =
          ((j.val + 1 : ℕ) : ℝ) / ρ * (t * (t - 1) / 2) - Real.log (Real.Gamma (t + 1)) := by
      intro j hj
      have hjv : x j = v := (Finset.mem_filter.mp hj).2
      simp [replaceLevel, hjv, gammaCoordObj_def]
    rw [Finset.sum_congr rfl hS, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.sum_div, blockObj_def]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjv : x j ≠ v := (Finset.mem_filter.mp hj).2
    simp [replaceLevel, hjv]

private lemma exists_step_boundary_reduction {d n : ℕ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : (d : ℝ) / (2 * ρ) < Real.digamma 2)
    {x : Fin d → ℝ} (hx : x ∈ nonEndpointContinuousRegion d n)
    {j₀ : Fin d}
    (hj₀ : x j₀ ∉ ({(n : ℝ), (nonEndpointCutoffZ n : ℝ), (smallWeightX0 n : ℝ), 1} : Set ℝ)) :
    ∃ y ∈ nonEndpointContinuousRegion d n,
      gammaProfileObj ρ x ≤ gammaProfileObj ρ y ∧
      ∀ B : Finset ℝ,
        ({(n : ℝ), (nonEndpointCutoffZ n : ℝ), (smallWeightX0 n : ℝ), 1} : Set ℝ) ⊆ (B : Set ℝ) →
        x j₀ ∉ B →
        ((Finset.univ.image y).filter (· ∉ B)).card <
          ((Finset.univ.image x).filter (· ∉ B)).card := by
  classical
  obtain ⟨hbnd, hanti, hx0, hz⟩ := mem_nonEndpointContinuousRegion_iff.mp hx
  have hd : 0 < d := Nat.zero_lt_of_lt j₀.isLt
  set v := x j₀
  let lowerSet : Finset ℝ :=
    insert 1 ((if x ⟨0, hd⟩ = v then {(smallWeightX0 n : ℝ)} else ∅) ∪
      ((Finset.univ.filter (fun j : Fin d ↦ x j < v)).image x))
  let upperSet : Finset ℝ :=
    insert (n : ℝ) ((if x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = v then
        {(nonEndpointCutoffZ n : ℝ)} else ∅) ∪
      ((Finset.univ.filter (fun j : Fin d ↦ v < x j)).image x))
  have hL_ne : lowerSet.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  have hU_ne : upperSet.Nonempty := ⟨(n : ℝ), Finset.mem_insert_self _ _⟩
  let L := lowerSet.max' hL_ne
  let U := upperSet.min' hU_ne
  have h1_le_L : 1 ≤ L := lowerSet.le_max' 1 (Finset.mem_insert_self 1 _)
  have hU_le_n : U ≤ (n : ℝ) := upperSet.min'_le (n : ℝ) (Finset.mem_insert_self _ _)
  have hL_lt_v : L < v := by
    have hL_mem : L ∈ lowerSet := lowerSet.max'_mem hL_ne
    simp only [lowerSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hL_mem
    rcases hL_mem with hL1 | h0 | ⟨j, hjlt, hjEq⟩
    · rw [hL1]; exact lt_of_le_of_ne (hbnd j₀).1 (fun h ↦ hj₀ (by simp [v, ← h]))
    · split_ifs at h0 with heq
      · rw [Finset.mem_singleton] at h0
        rw [h0]
        exact lt_of_le_of_ne (heq ▸ hx0 hd) (fun h ↦ hj₀ (by simp [v, ← h]))
      · exact False.elim (Finset.notMem_empty L h0)
    · exact hjEq ▸ hjlt
  have hv_lt_U : v < U := by
    have hU_mem : U ∈ upperSet := upperSet.min'_mem hU_ne
    simp only [upperSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hU_mem
    rcases hU_mem with hUn | hlast | ⟨j, hjgt, hjEq⟩
    · rw [hUn]; exact lt_of_le_of_ne (hbnd j₀).2 (fun h ↦ hj₀ (by simp [v, h]))
    · split_ifs at hlast with heq
      · rw [Finset.mem_singleton] at hlast
        rw [hlast]
        exact lt_of_le_of_ne (heq ▸ hz hd) (fun h ↦ hj₀ (by simp [v, h]))
      · exact False.elim (Finset.notMem_empty U hlast)
    · exact hjEq ▸ hjgt
  have hupd_mem : ∀ {t : ℝ}, L ≤ t → t ≤ U →
      replaceLevel x v t ∈ nonEndpointContinuousRegion d n := by
    intro t hLt htU
    rw [mem_nonEndpointContinuousRegion_iff]
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp only [replaceLevel]
      split_ifs
      · exact ⟨h1_le_L.trans hLt, htU.trans hU_le_n⟩
      · exact hbnd j
    · dsimp only [replaceLevel]
      have hxij : x j ≤ x i := hanti hij
      by_cases hi : x i = v <;> by_cases hj : x j = v
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte]
        have hlt : x j < v := lt_of_le_of_ne (hi ▸ hxij) hj
        have hmem : x j ∈ lowerSet := by
          simp only [lowerSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr (Or.inr ⟨j, hlt, rfl⟩)
        exact (lowerSet.le_max' (x j) hmem).trans hLt
      · simp only [hi, hj, ↓reduceIte]
        have hgt : v < x i := lt_of_le_of_ne (hj ▸ hxij) (Ne.symm hi)
        have hmem : x i ∈ upperSet := by
          simp only [upperSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr (Or.inr ⟨i, hgt, rfl⟩)
        exact htU.trans (upperSet.min'_le (x i) hmem)
      · simp [hi, hj, hxij]
    · have hidx : (⟨0, h⟩ : Fin d) = ⟨0, hd⟩ := rfl
      rw [hidx]; dsimp only [replaceLevel]
      split_ifs with heq
      · have hmem : (smallWeightX0 n : ℝ) ∈ lowerSet := by
          simp [lowerSet, heq]
        exact (lowerSet.le_max' _ hmem).trans hLt
      · exact hx0 hd
    · have hidx : (⟨d - 1, Nat.sub_lt h zero_lt_one⟩ : Fin d) =
          ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := rfl
      rw [hidx]; dsimp only [replaceLevel]
      split_ifs with heq
      · have hmem : (nonEndpointCutoffZ n : ℝ) ∈ upperSet := by
          simp [upperSet, heq]
        exact htU.trans (upperSet.min'_le _ hmem)
      · exact hz hd
  let S := Finset.univ.filter (fun j : Fin d ↦ x j = v)
  let A₀ := ∑ j ∈ S, ((j.val + 1 : ℕ) : ℝ)
  let B₀ := (S.card : ℝ)
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩
  have hB₀_pos : 0 < B₀ := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j₀, hj₀S⟩)
  have hA₀_le : A₀ ≤ B₀ * (d : ℝ) := by
    calc
      A₀ ≤ ∑ _j ∈ S, (d : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by exact_mod_cast j.isLt
      _ = B₀ * (d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hderiv1 : A₀ / (2 * ρ) < B₀ * Real.digamma 2 := by
    calc
      A₀ / (2 * ρ) ≤ (B₀ * (d : ℝ)) / (2 * ρ) :=
        div_le_div_of_nonneg_right hA₀_le (by positivity)
      _ = B₀ * ((d : ℝ) / (2 * ρ)) := by ring
      _ < B₀ * Real.digamma 2 := mul_lt_mul_of_pos_left hρ hB₀_pos
  have hmax := blockObj_le_max_endpoints hB₀_pos.le hderiv1 h1_le_L
    (hL_lt_v.trans hv_lt_U).le ⟨hL_lt_v.le, hv_lt_U.le⟩
  let t := if blockObj A₀ B₀ ρ U ≤ blockObj A₀ B₀ ρ L then L else U
  have ht_choice : t = L ∨ t = U := by dsimp only [t]; split_ifs <;> simp
  have ht_bounds : L ≤ t ∧ t ≤ U := by
    rcases ht_choice with hEq | hEq <;> rw [hEq]
    · exact ⟨le_rfl, (hL_lt_v.trans hv_lt_U).le⟩
    · exact ⟨(hL_lt_v.trans hv_lt_U).le, le_rfl⟩
  have hblk_le : blockObj A₀ B₀ ρ v ≤ blockObj A₀ B₀ ρ t := by
    dsimp only [t]
    split_ifs with hUL
    · exact hmax.trans (max_eq_left hUL).le
    · exact hmax.trans (max_eq_right (le_of_not_ge hUL)).le
  have hobj_le : gammaProfileObj ρ x ≤ gammaProfileObj ρ (replaceLevel x v t) := by
    have hx_id : replaceLevel x v v = x := by
      ext j; dsimp only [replaceLevel]; split_ifs with h <;> simp [h]
    calc
      gammaProfileObj ρ x
        = gammaProfileObj ρ (replaceLevel x v v) := by rw [hx_id]
      _ ≤ gammaProfileObj ρ (replaceLevel x v t) := by
          rw [gammaProfileObj_replaceLevel ρ x v v, gammaProfileObj_replaceLevel ρ x v t]
          linarith [hblk_le]
  have ht_origin :
      t ∈ ({(n : ℝ), (nonEndpointCutoffZ n : ℝ), (smallWeightX0 n : ℝ), 1} : Set ℝ) ∨
        ∃ j : Fin d, x j = t ∧ x j ≠ v := by
    rcases ht_choice with hEq | hEq
    · rw [hEq]
      have hL_mem : L ∈ lowerSet := lowerSet.max'_mem hL_ne
      simp only [lowerSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hL_mem
      rcases hL_mem with h1 | h0 | ⟨j, hjlt, hjEq⟩
      · exact Or.inl (by simp [h1])
      · split_ifs at h0 with heq
        · rw [Finset.mem_singleton] at h0; exact Or.inl (by simp [h0])
        · exact False.elim (Finset.notMem_empty L h0)
      · exact Or.inr ⟨j, hjEq, hjlt.ne⟩
    · rw [hEq]
      have hU_mem : U ∈ upperSet := upperSet.min'_mem hU_ne
      simp only [upperSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hU_mem
      rcases hU_mem with hn | hlast | ⟨j, hjgt, hjEq⟩
      · exact Or.inl (by simp [hn])
      · split_ifs at hlast with heq
        · rw [Finset.mem_singleton] at hlast; exact Or.inl (by simp [hlast])
        · exact False.elim (Finset.notMem_empty U hlast)
      · exact Or.inr ⟨j, hjEq, hjgt.ne'⟩
  have htv : t ≠ v := by
    rcases ht_choice with hEq | hEq <;> rw [hEq]
    · exact hL_lt_v.ne
    · exact hv_lt_U.ne'
  refine ⟨replaceLevel x v t, hupd_mem ht_bounds.1 ht_bounds.2, hobj_le, fun B hB hvB ↦ ?_⟩
  have hv_mem : v ∈ (Finset.univ.image x).filter (· ∉ B) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩, hvB⟩
  have hsub : (Finset.univ.image (replaceLevel x v t)).filter (· ∉ B) ⊆
      ((Finset.univ.image x).filter (· ∉ B)).erase v := by
    intro w hw
    obtain ⟨hw_img, hwB⟩ := Finset.mem_filter.mp hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw_img
    dsimp only [replaceLevel] at hwB ⊢
    split_ifs at hwB ⊢ with hjv
    · refine Finset.mem_erase.mpr ⟨htv, Finset.mem_filter.mpr ⟨?_, hwB⟩⟩
      rcases ht_origin with htB | ⟨j', hj'Eq, -⟩
      · exact False.elim (hwB (hB htB))
      · exact Finset.mem_image.mpr ⟨j', Finset.mem_univ j', hj'Eq⟩
    · exact Finset.mem_erase.mpr ⟨hjv,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, hwB⟩⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hv_mem)

/-- **Boundary Reduction**: when $\frac{d(d + 1) / 2}{2 \rho} < \psi(2)$, every point
`x ∈ nonEndpointContinuousRegion d n` is majorized in `gammaProfileObj ρ` by some vector
`y ∈ nonEndpointContinuousRegion d n` whose coordinates all belong to
`{(n : ℝ), (nonEndpointCutoffZ n : ℝ), (smallWeightX0 n : ℝ), 1}`. -/
theorem exists_boundary_maximizer {d n : ℕ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : ((d : ℝ) * ((d : ℝ) + 1) / 2) / (2 * ρ) < Real.digamma 2)
    {x : Fin d → ℝ} (hx : x ∈ nonEndpointContinuousRegion d n) :
    ∃ y ∈ nonEndpointContinuousRegion d n,
      (∀ j : Fin d,
        y j ∈ ({(n : ℝ), (nonEndpointCutoffZ n : ℝ), (smallWeightX0 n : ℝ), 1} : Set ℝ)) ∧
      gammaProfileObj ρ x ≤ gammaProfileObj ρ y := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨x, hx, fun j ↦ Fin.elim0 j, le_rfl⟩
  have hd_le : (d : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hρ_d : (d : ℝ) / (2 * ρ) < Real.digamma 2 :=
    (div_le_div_of_nonneg_right hd_le (by positivity)).trans_lt hρ
  let B : Finset ℝ := {(n : ℝ), (nonEndpointCutoffZ n : ℝ), (smallWeightX0 n : ℝ), 1}
  have hB_eq : (B : Set ℝ) =
      ({(n : ℝ), (nonEndpointCutoffZ n : ℝ), (smallWeightX0 n : ℝ), 1} : Set ℝ) := by
    simp [B]
  suffices hrec : ∀ k : ℕ, ∀ x : Fin d → ℝ, x ∈ nonEndpointContinuousRegion d n →
      ((Finset.univ.image x).filter (· ∉ B)).card ≤ k →
      ∃ y ∈ nonEndpointContinuousRegion d n,
        (∀ j : Fin d, y j ∈ (B : Set ℝ)) ∧ gammaProfileObj ρ x ≤ gammaProfileObj ρ y by
    obtain ⟨y, hy_mem, hyB, hy_le⟩ :=
      hrec ((Finset.univ.image x).filter (· ∉ B)).card x hx le_rfl
    exact ⟨y, hy_mem, fun j ↦ hB_eq ▸ hyB j, hy_le⟩
  intro k
  induction k with
  | zero =>
    intro x hx hcard
    refine ⟨x, hx, fun j ↦ ?_, le_rfl⟩
    by_contra hjB
    have hmem : x j ∈ (Finset.univ.image x).filter (· ∉ B) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩,
        fun h ↦ hjB (Finset.mem_coe.mpr h)⟩
    exact absurd (Finset.card_pos.mpr ⟨x j, hmem⟩) (by omega)
  | succ k ih =>
    intro x hx hcard
    by_cases hall : ∀ j : Fin d, x j ∈ (B : Set ℝ)
    · exact ⟨x, hx, hall, le_rfl⟩
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      obtain ⟨x', hx'_mem, hx'_le, hx'_card⟩ :=
        exists_step_boundary_reduction hρ_pos hρ_d hx (hB_eq ▸ hj₀)
      have hcard' : ((Finset.univ.image x').filter (· ∉ B)).card ≤ k := by
        have hlt := hx'_card B hB_eq.symm.subset (fun h ↦ hj₀ (Finset.mem_coe.mpr h))
        omega
      obtain ⟨y, hy_mem, hyB, hy_le⟩ := ih x' hx'_mem hcard'
      exact ⟨y, hy_mem, hyB, hx'_le.trans hy_le⟩

end BoundaryReduction

/-! ### 3. Boundary-Vector Asymptotics and Uniform Region Estimate -/

section BoundaryEstimates

private lemma tendsto_log_natCast_atTop_local :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_pow_log_div_natCast_local (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ k / (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

private lemma tendsto_natCast_div_log_atTop_local :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have h0 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_natCast_local 1
  filter_upwards [h0.eventually (gt_mem_nhds (one_div_pos.mpr hM_pos)),
      eventually_ge_atTop 3] with n hlt hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmul : M * Real.log (n : ℝ) < (n : ℝ) := by
    have := (div_lt_div_iff₀ hn_pos hM_pos).mp hlt; linarith
  exact (le_max_left B 1).trans ((le_div_iff₀ hlog_pos).mpr hmul.le)

private lemma mul_log_sub_le_logFact {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) ≤ logFact k := by
  have hrob := Real.robbinsRem_def k
  have hrob_pos : 0 < Real.robbinsRem k :=
    lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem hk)
  have hpi : 1 < 2 * Real.pi * (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hlog_pos : 0 < Real.log (2 * Real.pi * (k : ℝ)) := Real.log_pos hpi
  rw [logFact_def]
  linarith

/-- Stirling estimate at the small-weight cutoff $x_0(n) = \lceil \log n \rceil$: for $m \ge 2$ and
$\omega(n) \to \infty$, eventually $g_j(x_0(n)) \le -\frac{1}{4} \log n \log \log n$ for all
$j \in \mathrm{Fin}(m - 1)$. -/
theorem eventually_gammaCoordObj_smallWeightX0_le {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop, ∀ j : Fin (m - 1),
      gammaCoordObj (rhoEndpoint m n ω) j.val (smallWeightX0 n : ℝ) ≤
        -(1 / 4 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop_local
  have hK0_zero :
      Tendsto (fun n : ℕ ↦ (m : ℝ) * ((smallWeightK0 n : ℝ) / rhoEndpoint m n ω))
        atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_smallWeightK0_div_rhoEndpoint_zero (by omega : 1 ≤ m) hω)
  filter_upwards [
      tendsto_log_natCast_atTop_local.eventually_ge_atTop 2,
      hllog_top.eventually_ge_atTop 2,
      eventually_rhoEndpoint_pos m hω,
      hK0_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    ] with n hlog2 hllog2 hρ hK0_lt1 j
  set x₀ := smallWeightX0 n
  have hx₀_ge : Real.log (n : ℝ) ≤ (x₀ : ℝ) := le_smallWeightX0 n
  have hx₀_ge2 : (2 : ℝ) ≤ (x₀ : ℝ) := hlog2.trans hx₀_ge
  have hx₀_1 : 1 ≤ x₀ := by
    have : (1 : ℝ) ≤ (x₀ : ℝ) := by linarith
    exact_mod_cast this
  have hlog_x₀ : Real.log (Real.log (n : ℝ)) ≤ Real.log (x₀ : ℝ) :=
    Real.log_le_log (by linarith) hx₀_ge
  have hlf : (1 / 2 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ logFact x₀ := by
    have hst := mul_log_sub_le_logFact hx₀_1
    have hlog_x₀_ge2 : 2 ≤ Real.log (x₀ : ℝ) := hllog2.trans hlog_x₀
    have hprod : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        (x₀ : ℝ) * Real.log (x₀ : ℝ) :=
      mul_le_mul hx₀_ge hlog_x₀ (by linarith) (by linarith)
    nlinarith
  have hfirst : ((j.val + 1 : ℕ) : ℝ) * (smallWeightK0 n : ℝ) / rhoEndpoint m n ω ≤ 1 := by
    have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ m)
    have hquot_nn : 0 ≤ (smallWeightK0 n : ℝ) / rhoEndpoint m n ω :=
      div_nonneg (Nat.cast_nonneg _) hρ.le
    calc
      ((j.val + 1 : ℕ) : ℝ) * (smallWeightK0 n : ℝ) / rhoEndpoint m n ω
        = ((j.val + 1 : ℕ) : ℝ) * ((smallWeightK0 n : ℝ) / rhoEndpoint m n ω) :=
          mul_div_assoc _ _ _
      _ ≤ (m : ℝ) * ((smallWeightK0 n : ℝ) / rhoEndpoint m n ω) :=
          mul_le_mul_of_nonneg_right hj_le hquot_nn
      _ ≤ 1 := hK0_lt1.le
  rw [gammaCoordObj_natCast, ← smallWeightK0_def]
  nlinarith

private lemma filter_lt_eq_map {d r : ℕ} (hr : r ≤ d) :
    Finset.univ.filter (fun j : Fin d ↦ j.val < r) =
      Finset.univ.map ⟨fun k : Fin r ↦ ⟨k.val, k.isLt.trans_le hr⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩

private lemma card_filter_lt_fin {d r : ℕ} (hr : r ≤ d) :
    (Finset.univ.filter (fun j : Fin d ↦ j.val < r)).card = r := by
  rw [filter_lt_eq_map hr, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sum_range_add_one_cast (r : ℕ) :
    (∑ k ∈ Finset.range r, ((k + 1 : ℕ) : ℝ)) = (r : ℝ) * ((r : ℝ) + 1) / 2 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma sum_filter_lt_add_one {d r : ℕ} (hr : r ≤ d) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < r), ((j.val + 1 : ℕ) : ℝ)) =
      (r : ℝ) * ((r : ℝ) + 1) / 2 := by
  rw [filter_lt_eq_map hr, Finset.sum_map]
  change (∑ k : Fin r, ((k.val + 1 : ℕ) : ℝ)) = (r : ℝ) * ((r : ℝ) + 1) / 2
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) r, sum_range_add_one_cast]

/-- Exact evaluation of the $r$-prefix sum $\sum_{j < r} g_j(n) =
\frac{r(r + 1)}{2} \frac{N}{\rho} - r L$ for $r \le d$. -/
theorem sum_prefix_gammaCoordObj_natCast_eq {d : ℕ} (ρ : ℝ) (n : ℕ) {r : ℕ} (hr : r ≤ d) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < r), gammaCoordObj ρ j.val (n : ℝ) =
      ((r : ℝ) * ((r : ℝ) + 1) / 2) * (edgeCount n : ℝ) / ρ - (r : ℝ) * logFact n := by
  simp_rw [gammaCoordObj_natCast, ← edgeCount_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_lt_fin hr, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.sum_mul, sum_filter_lt_add_one hr]

/-- Prefix negativity bound: for $1 \le m$, $2 \le n$, $r \le m - 1$, and $\rho \ge R_n$,
$\sum_{j < r} g_j(n) \le -\frac{r(m - r - 1)}{m} L$. -/
theorem sum_prefix_gammaCoordObj_natCast_le {m n r : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hr : r ≤ m - 1) {ρ : ℝ} (hρ : entropyThreshold m n ≤ ρ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < r), gammaCoordObj ρ j.val (n : ℝ) ≤
      -((r : ℝ) * ((m : ℝ) - (r : ℝ) - 1) / (m : ℝ)) * logFact n := by
  have hR_pos : 0 < entropyThreshold m n := entropyThreshold_pos hm hn
  rw [sum_prefix_gammaCoordObj_natCast_eq ρ n hr]
  have hdiv : ((r : ℝ) * ((r : ℝ) + 1) / 2) * (edgeCount n : ℝ) / ρ ≤
      ((r : ℝ) * ((r : ℝ) + 1) / 2) * (edgeCount n : ℝ) / entropyThreshold m n :=
    div_le_div_of_nonneg_left (by positivity) hR_pos hρ
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (edgeCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (edgeCount_pos hn).ne'
  have hL0 : logFact n ≠ 0 := (logFact_pos hn).ne'
  have hR_eq : ((r : ℝ) * ((r : ℝ) + 1) / 2) * (edgeCount n : ℝ) / entropyThreshold m n -
      (r : ℝ) * logFact n = -((r : ℝ) * ((m : ℝ) - (r : ℝ) - 1) / (m : ℝ)) * logFact n := by
    rw [entropyThreshold_def]
    field_simp
    ring
  linarith

/-- Factorial logarithm gap $H(n) := \log(n!) - \log(z(n)!)$ between $n$ and the non-endpoint
cutoff $z(n)$. -/
noncomputable def nonEndpointLogFactDiff (n : ℕ) : ℝ :=
  logFact n - logFact (nonEndpointCutoffZ n)

theorem nonEndpointLogFactDiff_def (n : ℕ) :
    nonEndpointLogFactDiff n = logFact n - logFact (nonEndpointCutoffZ n) := by rfl

/-- Binomial edge-count gap $M(n) := N - \binom{z(n)}{2}$ between $n$ and $z(n)$. -/
noncomputable def nonEndpointEdgeDiff (n : ℕ) : ℝ :=
  (edgeCount n : ℝ) - ((nonEndpointCutoffZ n).choose 2 : ℝ)

theorem nonEndpointEdgeDiff_def (n : ℕ) :
    nonEndpointEdgeDiff n = (edgeCount n : ℝ) - ((nonEndpointCutoffZ n).choose 2 : ℝ) := by rfl

/-- Exact coordinate difference $g_j(z(n)) - g_j(n) = H(n) - \frac{(j + 1) M(n)}{\rho}$. -/
theorem gammaCoordObj_nonEndpointCutoffZ_sub (ρ : ℝ) (j n : ℕ) :
    gammaCoordObj ρ j (nonEndpointCutoffZ n : ℝ) - gammaCoordObj ρ j (n : ℝ) =
      nonEndpointLogFactDiff n - ((j + 1 : ℕ) : ℝ) * nonEndpointEdgeDiff n / ρ := by
  rw [gammaCoordObj_natCast, gammaCoordObj_natCast, nonEndpointLogFactDiff_def,
    nonEndpointEdgeDiff_def, edgeCount_def]
  ring

/-- Asymptotic equivalence $(n - z(n)) / (n / \log n) \to 1$ as $n \to \infty$. -/
theorem tendsto_sub_nonEndpointCutoffZ_div_div_log :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) - (nonEndpointCutoffZ n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 1) := by
  have herr : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_div_log_atTop_local
  have hsub : Tendsto (fun n : ℕ ↦
      (movedCutoffY n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) -
        (2 : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_movedCutoffY_div_div_log.sub herr
  refine hsub.congr' ?_
  filter_upwards [eventually_movedCutoffY_le] with n hyn
  have hz_cast : (nonEndpointCutoffZ n : ℝ) = (n : ℝ) - (movedCutoffY n : ℝ) + 2 := by
    rw [nonEndpointCutoffZ_def, Nat.cast_add, Nat.cast_sub hyn, Nat.cast_ofNat]
  rw [hz_cast, ← sub_div]
  congr 1
  ring

/-- Ratio limit $z(n) / n \to 1$ as $n \to \infty$. -/
theorem tendsto_nonEndpointCutoffZ_div_natCast :
    Tendsto (fun n : ℕ ↦ (nonEndpointCutoffZ n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hinv_log : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop_local
  have hprod : Tendsto (fun n : ℕ ↦
      (1 : ℝ) - (((n : ℝ) - (nonEndpointCutoffZ n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ))) *
        (1 / Real.log (n : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_sub_nonEndpointCutoffZ_div_div_log.mul hinv_log)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  field_simp
  ring

private lemma eventually_nonEndpointCutoffZ_lt :
    ∀ᶠ n in atTop, nonEndpointCutoffZ n < n := by
  filter_upwards [eventually_ge_atTop 3,
      tendsto_sub_nonEndpointCutoffZ_div_div_log.eventually
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn3 hdiff
  have hq_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
  have hlt_cast : (nonEndpointCutoffZ n : ℝ) < (n : ℝ) := by
    linarith [(lt_div_iff₀ hq_pos).mp hdiff]
  exact_mod_cast hlt_cast

/-- Asymptotic equivalence $M(n) / (n (n - z(n))) \to 1$ as $n \to \infty$. -/
theorem tendsto_nonEndpointEdgeDiff_div :
    Tendsto (fun n : ℕ ↦
      nonEndpointEdgeDiff n / ((n : ℝ) * ((n : ℝ) - (nonEndpointCutoffZ n : ℝ))))
      atTop (𝓝 1) := by
  have hinv_n : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦
      (1 + (nonEndpointCutoffZ n : ℝ) / (n : ℝ) - 1 / (n : ℝ)) / 2) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_nonEndpointCutoffZ_div_natCast).sub hinv_n
    convert h.div_const (2 : ℝ) using 1; norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3, eventually_nonEndpointCutoffZ_lt] with n hn3 hzn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : (n : ℝ) - (nonEndpointCutoffZ n : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_lt.mpr hzn).ne'
  rw [nonEndpointEdgeDiff_def, edgeCount_def, choose_two_real, choose_two_real]
  field_simp; ring

private lemma logFact_sub_bounds {z n : ℕ} (hz : 1 ≤ z) (hzn : z ≤ n) :
    ((n - z : ℕ) : ℝ) * Real.log (z : ℝ) ≤ logFact n - logFact z ∧
      logFact n - logFact z ≤ ((n - z : ℕ) : ℝ) * Real.log (n : ℝ) := by
  induction n, hzn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hstep : logFact (m + 1) - logFact z =
        (logFact m - logFact z) + Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [logFact_def, logFact_def, logFact_def, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]; ring
    have hsub_succ : ((m + 1 - z : ℕ) : ℝ) = ((m - z : ℕ) : ℝ) + 1 := by
      rw [Nat.succ_sub hm, Nat.cast_succ]
    have hlog_zm : Real.log (z : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hz) (by exact_mod_cast (by omega : z ≤ m + 1))
    have hlog_mm : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (hz.trans hm)) (by exact_mod_cast (by omega : m ≤ m + 1))
    rw [hstep, hsub_succ]
    exact ⟨by linarith [ih.1], by
      linarith [ih.2, mul_le_mul_of_nonneg_left hlog_mm (Nat.cast_nonneg (m - z))]⟩

/-- Asymptotic equivalence $H(n) / ((n - z(n)) \log n) \to 1$ as $n \to \infty$. -/
theorem tendsto_nonEndpointLogFactDiff_div_sub_mul_log :
    Tendsto (fun n : ℕ ↦
      nonEndpointLogFactDiff n / (((n : ℝ) - (nonEndpointCutoffZ n : ℝ)) * Real.log (n : ℝ)))
      atTop (𝓝 1) := by
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log ((nonEndpointCutoffZ n : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp
      tendsto_nonEndpointCutoffZ_div_natCast
  have hinv_log : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop_local
  have hlow : Tendsto (fun n : ℕ ↦
      (1 : ℝ) + Real.log ((nonEndpointCutoffZ n : ℝ) / (n : ℝ)) * (1 / Real.log (n : ℝ)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_ratio.mul hinv_log)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3, eventually_nonEndpointCutoffZ_lt] with n hn3 hzn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsub_pos : 0 < (n : ℝ) - (nonEndpointCutoffZ n : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr hzn)
    have hz1 : 1 ≤ nonEndpointCutoffZ n := one_le_nonEndpointCutoffZ n
    have hz_pos : (0 : ℝ) < nonEndpointCutoffZ n := Nat.cast_pos.mpr hz1
    have hb := (logFact_sub_bounds hz1 hzn.le).1
    rw [Nat.cast_sub hzn.le, ← nonEndpointLogFactDiff_def] at hb
    have hlog_split : Real.log (nonEndpointCutoffZ n : ℝ) =
        Real.log (n : ℝ) + Real.log ((nonEndpointCutoffZ n : ℝ) / (n : ℝ)) := by
      have hmul : (nonEndpointCutoffZ n : ℝ) =
          (n : ℝ) * ((nonEndpointCutoffZ n : ℝ) / (n : ℝ)) := by field_simp [hn_pos.ne']
      conv_lhs => rw [hmul]
      exact Real.log_mul hn_pos.ne' (div_pos hz_pos hn_pos).ne'
    calc
      (1 : ℝ) + Real.log ((nonEndpointCutoffZ n : ℝ) / (n : ℝ)) * (1 / Real.log (n : ℝ))
        = Real.log (nonEndpointCutoffZ n : ℝ) / Real.log (n : ℝ) := by
          rw [hlog_split]; field_simp [hlog_pos.ne']
      _ = (((n : ℝ) - (nonEndpointCutoffZ n : ℝ)) * Real.log (nonEndpointCutoffZ n : ℝ)) /
            (((n : ℝ) - (nonEndpointCutoffZ n : ℝ)) * Real.log (n : ℝ)) := by
          field_simp [hsub_pos.ne', hlog_pos.ne']
      _ ≤ nonEndpointLogFactDiff n /
            (((n : ℝ) - (nonEndpointCutoffZ n : ℝ)) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hb (mul_pos hsub_pos hlog_pos).le
  · filter_upwards [eventually_ge_atTop 3, eventually_nonEndpointCutoffZ_lt] with n hn3 hzn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsub_pos : 0 < (n : ℝ) - (nonEndpointCutoffZ n : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr hzn)
    have hb := (logFact_sub_bounds (one_le_nonEndpointCutoffZ n) hzn.le).2
    rw [Nat.cast_sub hzn.le, ← nonEndpointLogFactDiff_def] at hb
    exact (div_le_one (mul_pos hsub_pos hlog_pos)).mpr hb

/-- Asymptotic equivalence $H(n) / n \to 1$ as $n \to \infty$. -/
theorem tendsto_nonEndpointLogFactDiff_div :
    Tendsto (fun n : ℕ ↦ nonEndpointLogFactDiff n / (n : ℝ)) atTop (𝓝 1) := by
  have hprod : Tendsto (fun n : ℕ ↦
      (nonEndpointLogFactDiff n /
        (((n : ℝ) - (nonEndpointCutoffZ n : ℝ)) * Real.log (n : ℝ))) *
      (((n : ℝ) - (nonEndpointCutoffZ n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ))))
      atTop (𝓝 1) := by
    simpa using tendsto_nonEndpointLogFactDiff_div_sub_mul_log.mul
      tendsto_sub_nonEndpointCutoffZ_div_div_log
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3, eventually_nonEndpointCutoffZ_lt] with n hn3 hzn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hsub_ne : (n : ℝ) - (nonEndpointCutoffZ n : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_lt.mpr hzn).ne'
  field_simp

/-- Ratio asymptotic $\frac{M(n)}{\rho_0(n) H(n)} \to \frac{4}{m}$ for $m \ge 1$ and
$\omega(n) \to \infty$. -/
theorem tendsto_nonEndpointEdgeDiff_div_rhoEndpoint_mul_logFactDiff {m : ℕ} (hm : 1 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n : ℕ ↦
      nonEndpointEdgeDiff n / (rhoEndpoint m n ω * nonEndpointLogFactDiff n))
      atTop (𝓝 (4 / (m : ℝ))) := by
  have hden_ne : ((m : ℝ) / 4) * 1 ≠ 0 := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  have hlim : Tendsto (fun n : ℕ ↦
      ((nonEndpointEdgeDiff n / ((n : ℝ) * ((n : ℝ) - (nonEndpointCutoffZ n : ℝ)))) *
        (((n : ℝ) - (nonEndpointCutoffZ n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)))) /
      ((rhoEndpoint m n ω / ((n : ℝ) / Real.log (n : ℝ))) *
        (nonEndpointLogFactDiff n / (n : ℝ))))
      atTop (𝓝 ((1 * 1) / (((m : ℝ) / 4) * 1))) :=
    (tendsto_nonEndpointEdgeDiff_div.mul tendsto_sub_nonEndpointCutoffZ_div_div_log).div
      ((tendsto_rhoEndpoint_div_div_log m hω).mul tendsto_nonEndpointLogFactDiff_div) hden_ne
  have hval : (1 * 1 : ℝ) / (((m : ℝ) / 4) * 1) = 4 / (m : ℝ) := by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3, eventually_rhoEndpoint_pos m hω,
      eventually_nonEndpointCutoffZ_lt,
      tendsto_nonEndpointLogFactDiff_div.eventually
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn3 hρ hzn hH
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hH_pos : 0 < nonEndpointLogFactDiff n := by
    have := (lt_div_iff₀ hn_pos).mp hH; linarith
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hsub_ne : (n : ℝ) - (nonEndpointCutoffZ n : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_lt.mpr hzn).ne'
  have hρ_ne : rhoEndpoint m n ω ≠ 0 := hρ.ne'
  have hH_ne : nonEndpointLogFactDiff n ≠ 0 := hH_pos.ne'
  field_simp

private lemma filter_downward_eq_filter_lt {d : ℕ} {P : Fin d → Prop} [DecidablePred P]
    (hdown : ∀ {i j : Fin d}, i ≤ j → P j → P i) :
    Finset.univ.filter P =
      Finset.univ.filter (fun j : Fin d ↦ j.val < (Finset.univ.filter P).card) := by
  set S := Finset.univ.filter P
  set r := S.card
  have hr : r ≤ d := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_filter_le Finset.univ P
  have hsub : S ⊆ Finset.univ.filter (fun j : Fin d ↦ j.val < r) := by
    intro j hj
    have hPj : P j := (Finset.mem_filter.mp hj).2
    let J := Finset.univ.filter (fun i : Fin d ↦ i.val < j.val + 1)
    have hJ_sub : J ⊆ S := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      hdown (Fin.le_iff_val_le_val.mpr (by have := (Finset.mem_filter.mp hi).2; omega)) hPj⟩
    have hJ_card : J.card = j.val + 1 := card_filter_lt_fin j.isLt
    have hle : j.val + 1 ≤ r := hJ_card ▸ Finset.card_le_card hJ_sub
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_filter_lt_fin hr])

private lemma eventually_strict_cutoff_order :
    ∀ᶠ n in atTop,
      (1 : ℝ) < (smallWeightX0 n : ℝ) ∧
        (smallWeightX0 n : ℝ) < (nonEndpointCutoffZ n : ℝ) ∧
        (nonEndpointCutoffZ n : ℝ) < (n : ℝ) := by
  have hlog1_div : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_natCast_local 1
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [add_div] using h1.add h2
  filter_upwards [eventually_ge_atTop 3, eventually_nonEndpointCutoffZ_lt,
      tendsto_log_natCast_atTop_local.eventually_gt_atTop 1,
      hlog1_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      tendsto_nonEndpointCutoffZ_div_natCast.eventually
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn3 hzn hlog1 hx0_half hz_half
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx0_lt_half : (smallWeightX0 n : ℝ) < (1 / 2 : ℝ) * (n : ℝ) := by
    linarith [smallWeightX0_lt_add_one (n := n) (by omega), (div_lt_iff₀ hn_pos).mp hx0_half]
  exact ⟨hlog1.trans_le (le_smallWeightX0 n),
    hx0_lt_half.trans ((lt_div_iff₀ hn_pos).mp hz_half), Nat.cast_lt.mpr hzn⟩

/-- Uniform estimate on all boundary vectors in `nonEndpointContinuousRegion (m - 1) n`: for
$m \ge 2$ and $\omega(n) \to \infty$, eventually every boundary vector $y \in \mathcal{R}$
satisfies $\Phi(y) \le -\frac{1}{4} \log n \log \log n$. -/
theorem eventually_boundary_gammaProfileObj_le {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop, ∀ y ∈ nonEndpointContinuousRegion (m - 1) n,
      (∀ j : Fin (m - 1),
        y j ∈ ({(n : ℝ), (nonEndpointCutoffZ n : ℝ), (smallWeightX0 n : ℝ), 1} : Set ℝ)) →
      gammaProfileObj (rhoEndpoint m n ω) y ≤
        -(1 / 4 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hd : 0 < m - 1 := by omega
  have hllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop_local
  have hlt34 : (3 : ℝ) / (m : ℝ) < 4 / (m : ℝ) :=
    div_lt_div_of_pos_right (by norm_num) (Nat.cast_pos.mpr hm1)
  filter_upwards [
      eventually_ge_atTop 3,
      eventually_strict_cutoff_order,
      eventually_rhoEndpoint_pos m hω,
      eventually_entropyThreshold_le_rhoEndpoint m hω,
      eventually_gammaCoordObj_smallWeightX0_le hm hω,
      tendsto_logFact_div_mul_log.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      tendsto_nonEndpointLogFactDiff_div.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      tendsto_nonEndpointLogFactDiff_div.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      (tendsto_nonEndpointEdgeDiff_div_rhoEndpoint_mul_logFactDiff hm1 hω).eventually
        (lt_mem_nhds hlt34),
      tendsto_log_natCast_atTop_local.eventually_ge_atTop (8 * (m : ℝ) ^ 2),
      hllog_top.eventually_ge_atTop 1,
      (tendsto_pow_log_div_natCast_local 2).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    ] with n hn3 hord hρ hR_le hx0_est hL_half hH_low hH_high hM_ratio hlog_big hllog1 hsq_div
      y hy_reg hyB
  obtain ⟨h1_x0, hx0_z, hz_n⟩ := hord
  obtain ⟨-, hanti, hy_x0, hy_z⟩ := mem_nonEndpointContinuousRegion_iff.mp hy_reg
  have hyB' : ∀ j : Fin (m - 1),
      y j = (n : ℝ) ∨ y j = (nonEndpointCutoffZ n : ℝ) ∨
        y j = (smallWeightX0 n : ℝ) ∨ y j = 1 :=
    fun j ↦ by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hyB j
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hllog_le_log : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hlog_pos (by linarith [Real.log_le_sub_one_of_pos hn_pos])
  have hllog_prod_le_n : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) := by
    have hsq_lt : (Real.log (n : ℝ)) ^ 2 < (n : ℝ) := by
      have := (div_lt_one hn_pos).mp hsq_div; linarith
    have hmul_le : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hllog_le_log hlog_pos.le
    exact hmul_le.trans hsq_lt.le
  have hB_val_nonpos :
      -(1 / 4 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ 0 := by
    have : 0 ≤ Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
      mul_nonneg hlog_pos.le (by linarith)
    linarith
  have hH_gt_half : (1 / 2 : ℝ) * (n : ℝ) < nonEndpointLogFactDiff n :=
    (lt_div_iff₀ hn_pos).mp hH_low
  have hH_lt_two : nonEndpointLogFactDiff n < 2 * (n : ℝ) :=
    (div_lt_iff₀ hn_pos).mp hH_high
  have hH_pos : 0 < nonEndpointLogFactDiff n := by linarith
  have hM_nn : 0 ≤ nonEndpointEdgeDiff n := by
    have hzn : nonEndpointCutoffZ n ≤ n := by exact_mod_cast hz_n.le
    rw [nonEndpointEdgeDiff_def, edgeCount_def]
    exact sub_nonneg.mpr (by exact_mod_cast Nat.choose_le_choose 2 hzn)
  set ρ := rhoEndpoint m n ω
  let S_z := Finset.univ.filter (fun j : Fin (m - 1) ↦ (nonEndpointCutoffZ n : ℝ) ≤ y j)
  let r := S_z.card
  have hr_le : r ≤ m - 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin (m - 1)))
        (fun j ↦ (nonEndpointCutoffZ n : ℝ) ≤ y j)
  have hS_z_eq : S_z = Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < r) :=
    filter_downward_eq_filter_lt (fun hij hj ↦ hj.trans (hanti hij))
  have hnot_Sz_nonpos : ∀ j : Fin (m - 1), j ∉ S_z → gammaCoordObj ρ j.val (y j) ≤ 0 := by
    intro j hj
    have hlt_z : y j < (nonEndpointCutoffZ n : ℝ) := by
      by_contra hge
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hge⟩)
    rcases hyB' j with hyn | hyz | hyx0 | hy1
    · linarith
    · linarith
    · rw [hyx0]; exact (hx0_est j).trans hB_val_nonpos
    · rw [hy1, gammaCoordObj_one]
  have hSz_cases : ∀ j : Fin (m - 1), j ∈ S_z →
      y j = (n : ℝ) ∨ y j = (nonEndpointCutoffZ n : ℝ) := by
    intro j hj
    have hge_z : (nonEndpointCutoffZ n : ℝ) ≤ y j := (Finset.mem_filter.mp hj).2
    rcases hyB' j with hyn | hyz | hyx0 | hy1
    · exact Or.inl hyn
    · exact Or.inr hyz
    · linarith
    · linarith
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · -- Case `r = 0`: `S_z = ∅` and `y ⟨0, hd⟩ = smallWeightX0 n`
    let j₀ : Fin (m - 1) := ⟨0, hd⟩
    have hj₀_not : j₀ ∉ S_z := by
      rw [hS_z_eq, Finset.mem_filter]; rintro ⟨-, hlt⟩; omega
    have hy0_eq : y j₀ = (smallWeightX0 n : ℝ) := by
      have hlt_z : y j₀ < (nonEndpointCutoffZ n : ℝ) := by
        by_contra hge
        exact hj₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, not_lt.mp hge⟩)
      have hge_x0 : (smallWeightX0 n : ℝ) ≤ y j₀ := hy_x0 hd
      rcases hyB' j₀ with hyn | hyz | hyx0 | hy1 <;> first | exact hyx0 | linarith
    rw [gammaProfileObj_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hy0_eq]
    have herase_nonpos :
        ∑ j ∈ Finset.univ.erase j₀, gammaCoordObj ρ j.val (y j) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ hnot_Sz_nonpos j ?_
      rw [hS_z_eq, Finset.mem_filter]; rintro ⟨-, hlt⟩; omega
    linarith [hx0_est j₀]
  · rcases lt_or_eq_of_le hr_le with hr_lt_d | hr_eq_d
    · -- Case `1 ≤ r ≤ m - 2`
      rw [gammaProfileObj_def,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m - 1) ↦ j.val < r)]
      have htail_nonpos :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ ¬ j.val < r),
            gammaCoordObj ρ j.val (y j) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj ↦ hnot_Sz_nonpos j ?_
        rw [hS_z_eq, Finset.mem_filter]; exact fun h ↦ (Finset.mem_filter.mp hj).2 h.2
      have hhead_term : ∀ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < r),
          gammaCoordObj ρ j.val (y j) ≤
            gammaCoordObj ρ j.val (n : ℝ) + nonEndpointLogFactDiff n := by
        intro j hj
        rcases hSz_cases j (hS_z_eq.symm ▸ hj) with hyn | hyz
        · rw [hyn]; linarith
        · rw [hyz]
          have hnn : 0 ≤ ((j.val + 1 : ℕ) : ℝ) * nonEndpointEdgeDiff n / ρ := by positivity
          linarith [gammaCoordObj_nonEndpointCutoffZ_sub ρ j.val n]
      have hhead_le :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < r),
              gammaCoordObj ρ j.val (y j) ≤
            (∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < r),
              gammaCoordObj ρ j.val (n : ℝ)) + (r : ℝ) * nonEndpointLogFactDiff n := by
        refine (Finset.sum_le_sum hhead_term).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, card_filter_lt_fin hr_le, nsmul_eq_mul]
      have hpref := sum_prefix_gammaCoordObj_natCast_le hm1 (by omega : 2 ≤ n) hr_le hR_le
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
      have hm_sub_r : (1 : ℝ) ≤ (m : ℝ) - (r : ℝ) - 1 := by
        have hcast : (r : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : r + 2 ≤ m)
        linarith
      have hcoeff_ge : 1 / (m : ℝ) ≤ (r : ℝ) * ((m : ℝ) - (r : ℝ) - 1) / (m : ℝ) :=
        div_le_div_of_nonneg_right
          (by simpa using mul_le_mul hr1 hm_sub_r zero_le_one (by linarith)) hm_pos.le
      have hL_gt : (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) < logFact n :=
        (lt_div_iff₀ (mul_pos hn_pos hlog_pos)).mp hL_half
      have hL_div_ge : 4 * (m : ℝ) * (n : ℝ) ≤ (1 / (m : ℝ)) * logFact n := by
        have hmul_le : (m : ℝ) * (4 * (m : ℝ) * (n : ℝ)) ≤ logFact n := by
          calc
            (m : ℝ) * (4 * (m : ℝ) * (n : ℝ))
              = (1 / 2 : ℝ) * ((n : ℝ) * (8 * (m : ℝ) ^ 2)) := by ring
            _ ≤ (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlog_big hn_pos.le) (by norm_num)
            _ ≤ logFact n := hL_gt.le
        exact (le_div_iff₀' hm_pos).mpr hmul_le |>.trans_eq (one_div_mul_eq_div _ _).symm
      have hpref_bound :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < r),
              gammaCoordObj ρ j.val (n : ℝ) ≤ -4 * (m : ℝ) * (n : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hcoeff_ge (logFact_nonneg n)]
      have hrH_le : (r : ℝ) * nonEndpointLogFactDiff n ≤ 2 * (m : ℝ) * (n : ℝ) := by
        have hr_le_m : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : r ≤ m)
        exact (mul_le_mul hr_le_m hH_lt_two.le hH_pos.le hm_pos.le).trans_eq (by ring)
      have hmn : (n : ℝ) ≤ (m : ℝ) * (n : ℝ) := le_mul_of_one_le_left hn_pos.le (by linarith)
      linarith
    · -- Case `r = m - 1`
      let S_n := Finset.univ.filter (fun j : Fin (m - 1) ↦ (n : ℝ) ≤ y j)
      let a := S_n.card
      have ha_le : a ≤ m - 1 := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Fin (m - 1))) (fun j ↦ (n : ℝ) ≤ y j)
      have hS_n_eq : S_n = Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < a) :=
        filter_downward_eq_filter_lt (fun hij hj ↦ hj.trans (hanti hij))
      have ha_lt_d : a < m - 1 := by
        by_contra hge
        have ha_eq : a = m - 1 := by omega
        let j_last : Fin (m - 1) := ⟨m - 1 - 1, Nat.sub_lt hd zero_lt_one⟩
        have hmem : j_last ∈ S_n := by
          rw [hS_n_eq, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by dsimp [j_last]; omega⟩
        have hge_n : (n : ℝ) ≤ y j_last := (Finset.mem_filter.mp hmem).2
        linarith [hy_z hd]
      have hy_val : ∀ j : Fin (m - 1),
          gammaCoordObj ρ j.val (y j) = gammaCoordObj ρ j.val (n : ℝ) +
            if j.val < a then 0
            else gammaCoordObj ρ j.val (nonEndpointCutoffZ n : ℝ) -
              gammaCoordObj ρ j.val (n : ℝ) := by
        intro j
        have hjSz : j ∈ S_z := by
          rw [hS_z_eq, Finset.mem_filter]
          exact ⟨Finset.mem_univ j, by rw [hr_eq_d]; exact j.isLt⟩
        split_ifs with hja
        · have hjSn : j ∈ S_n := by
            rw [hS_n_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ j, hja⟩
          have hge_n : (n : ℝ) ≤ y j := (Finset.mem_filter.mp hjSn).2
          rcases hSz_cases j hjSz with hyn | hyz
          · rw [hyn, add_zero]
          · linarith
        · have hjNotSn : j ∉ S_n := by
            rw [hS_n_eq, Finset.mem_filter]; exact fun h ↦ hja h.2
          have hlt_n : y j < (n : ℝ) := by
            by_contra hge
            exact hjNotSn (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hge⟩)
          rcases hSz_cases j hjSz with hyn | hyz
          · linarith
          · rw [hyz]; ring
      let T := Finset.univ.filter (fun j : Fin (m - 1) ↦ ¬ j.val < a)
      have huniv : (Finset.univ : Finset (Fin (m - 1))) =
          Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < m - 1) := by ext j; simp
      have hphi_split : gammaProfileObj ρ y =
          (∑ j : Fin (m - 1), gammaCoordObj ρ j.val (n : ℝ)) +
            ∑ j ∈ T, (gammaCoordObj ρ j.val (nonEndpointCutoffZ n : ℝ) -
              gammaCoordObj ρ j.val (n : ℝ)) := by
        rw [gammaProfileObj_def]
        simp_rw [hy_val]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin (m - 1) ↦ j.val < a)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ j.val < a),
            (if j.val < a then (0 : ℝ)
              else gammaCoordObj ρ j.val (nonEndpointCutoffZ n : ℝ) -
                gammaCoordObj ρ j.val (n : ℝ)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
        have hT_eq : ∑ j ∈ T,
            (if j.val < a then (0 : ℝ)
              else gammaCoordObj ρ j.val (nonEndpointCutoffZ n : ℝ) -
                gammaCoordObj ρ j.val (n : ℝ)) =
            ∑ j ∈ T, (gammaCoordObj ρ j.val (nonEndpointCutoffZ n : ℝ) -
              gammaCoordObj ρ j.val (n : ℝ)) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
        rw [hzero, zero_add, hT_eq]
      have hfull_nonpos : ∑ j : Fin (m - 1), gammaCoordObj ρ j.val (n : ℝ) ≤ 0 := by
        rw [huniv]
        have hle := sum_prefix_gammaCoordObj_natCast_le hm1 (by omega : 2 ≤ n)
          (le_rfl : m - 1 ≤ m - 1) hR_le
        rw [Nat.cast_sub hm1, Nat.cast_one] at hle
        convert hle using 1; ring
      set b : ℝ := ((m - 1 : ℕ) : ℝ) - (a : ℝ)
      have hb_ge1 : 1 ≤ b := by
        have hcast : (a : ℝ) + 1 ≤ ((m - 1 : ℕ) : ℝ) :=
          by exact_mod_cast (ha_lt_d : a + 1 ≤ m - 1)
        dsimp only [b]; linarith
      have hb_nn : 0 ≤ b := by linarith
      have ha_nn : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
      have hT_card : (T.card : ℝ) = b := by
        have hc := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (m - 1)))) (p := fun j : Fin (m - 1) ↦ j.val < a)
        rw [card_filter_lt_fin ha_le, Finset.card_univ, Fintype.card_fin] at hc
        have hnat : T.card = (m - 1) - a := by dsimp only [T]; omega
        rw [hnat, Nat.cast_sub ha_le]
      have hT_sum : ∑ j ∈ T, ((j.val + 1 : ℕ) : ℝ) = b * ((a : ℝ) + (m : ℝ)) / 2 := by
        have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin (m - 1) ↦ j.val < a) (fun j : Fin (m - 1) ↦ ((j.val + 1 : ℕ) : ℝ))
        have hfull : ∑ j : Fin (m - 1), ((j.val + 1 : ℕ) : ℝ) =
            ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) + 1) / 2 := by
          conv_lhs => rw [huniv]
          exact sum_filter_lt_add_one le_rfl
        rw [sum_filter_lt_add_one ha_le, hfull] at hs
        have hd_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
        dsimp only [T, b] at hs ⊢
        rw [hd_cast] at hs ⊢
        linear_combination hs
      have hT_eval : ∑ j ∈ T, (gammaCoordObj ρ j.val (nonEndpointCutoffZ n : ℝ) -
            gammaCoordObj ρ j.val (n : ℝ)) =
          b * nonEndpointLogFactDiff n -
            (nonEndpointEdgeDiff n / ρ) * (b * ((a : ℝ) + (m : ℝ)) / 2) := by
        simp_rw [gammaCoordObj_nonEndpointCutoffZ_sub]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hT_card,
          ← Finset.sum_div, ← Finset.sum_mul, hT_sum]
        ring
      have hM_div_ge : (3 / (m : ℝ)) * nonEndpointLogFactDiff n ≤ nonEndpointEdgeDiff n / ρ := by
        rw [le_div_iff₀ hρ]
        linarith [(lt_div_iff₀ (mul_pos hρ hH_pos)).mp hM_ratio]
      have hprod_nn : 0 ≤ b * ((a : ℝ) + (m : ℝ)) / 2 :=
        div_nonneg (mul_nonneg hb_nn (add_nonneg ha_nn hm_pos.le)) (by norm_num)
      have hsub_bound : b * nonEndpointLogFactDiff n -
            (nonEndpointEdgeDiff n / ρ) * (b * ((a : ℝ) + (m : ℝ)) / 2) ≤
          -(1 / 2 : ℝ) * b * nonEndpointLogFactDiff n := by
        have hmul := mul_le_mul_of_nonneg_right hM_div_ge hprod_nn
        have hident : b * nonEndpointLogFactDiff n -
              ((3 / (m : ℝ)) * nonEndpointLogFactDiff n) * (b * ((a : ℝ) + (m : ℝ)) / 2) =
            -(1 / 2 : ℝ) * b * nonEndpointLogFactDiff n -
              (3 * (a : ℝ) / (2 * (m : ℝ))) * b * nonEndpointLogFactDiff n := by
          have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
          field_simp; ring
        have hextra_nn : 0 ≤ (3 * (a : ℝ) / (2 * (m : ℝ))) * b * nonEndpointLogFactDiff n :=
          mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) ha_nn)
            (mul_nonneg (by norm_num) hm_pos.le)) hb_nn) hH_pos.le
        linarith
      have hbH_ge : (1 / 2 : ℝ) * (n : ℝ) ≤ b * nonEndpointLogFactDiff n := by
        simpa using mul_le_mul hb_ge1 hH_gt_half.le (by norm_num) hb_nn
      rw [hphi_split, hT_eval]
      linarith

/-- **Uniform Continuous-Region Upper Bound**: for $m \ge 2$ and $\omega(n) \to \infty$, eventually
every $x \in \mathcal{R}_{m - 1, n}$ satisfies
$\Phi(x) \le -\frac{1}{4} \log n \log \log n$. -/
theorem eventually_gammaProfileObj_le {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop, ∀ x ∈ nonEndpointContinuousRegion (m - 1) n,
      gammaProfileObj (rhoEndpoint m n ω) x ≤
        -(1 / 4 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  set d := m - 1
  have hρ_big :
      ∀ᶠ n in atTop,
        ((d : ℝ) * ((d : ℝ) + 1) / 2) / (2 * rhoEndpoint m n ω) < Real.digamma 2 := by
    have hlim : Tendsto (fun n ↦
        ((d : ℝ) * ((d : ℝ) + 1) / 2) / (2 * rhoEndpoint m n ω)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_rhoEndpoint_atTop hm1 hω))
    exact hlim.eventually (gt_mem_nhds digamma_two_pos)
  filter_upwards [eventually_rhoEndpoint_pos m hω, hρ_big,
      eventually_boundary_gammaProfileObj_le hm hω] with n hρ_pos hρ_dig hbd x hx
  obtain ⟨y, hy_reg, hyB, hxy⟩ := exists_boundary_maximizer hρ_pos hρ_dig hx
  exact hxy.trans (hbd y hy_reg hyB)

end BoundaryEstimates

/-! ### 4. Synthesis of Non-Endpoint Vanishing and `[Nontrivial]` Witnesses -/

section NonEndpointSynthesis

/-- The number of non-endpoint discrete weight profiles in `nonEndpointWeightProfiles d n` is at
most $(N + 1)^d$. -/
theorem card_nonEndpointWeightProfiles_le (d n : ℕ) :
    (nonEndpointWeightProfiles d n).card ≤ (edgeCount n + 1) ^ d := by
  rw [nonEndpointWeightProfiles_def]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_Iic]

/-- **Non-Endpoint Gamma Sum Vanishing**: for $m \ge 2$ and $\omega(n) \to \infty$, the Gamma
majorant sum over `nonEndpointWeightProfiles (m - 1) n` converges to $0$. -/
theorem tendsto_nonEndpoint_gammaSum_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦ ∑ K ∈ nonEndpointWeightProfiles (m - 1) n, gammaSumTerm (rhoEndpoint m n ω) K)
      atTop (𝓝 0) := by
  have hllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop_local
  have hinv_n : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_n ?_ ?_
  · exact Eventually.of_forall fun n ↦ Finset.sum_nonneg fun K _ ↦ gammaSumTerm_nonneg _ K
  · filter_upwards [
        eventually_ge_atTop 3,
        eventually_gammaProfileObj_le hm hω,
        hllog_top.eventually_ge_atTop (4 * (((2 * (m - 1) : ℕ) : ℝ) + 1))
      ] with n hn3 hphi hllog_big
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    set B_val := -(1 / 4 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
    have hterm_le : ∀ K ∈ nonEndpointWeightProfiles (m - 1) n,
        gammaSumTerm (rhoEndpoint m n ω) K ≤ Real.exp B_val := by
      intro K hK
      rw [gammaSumTerm_eq_exp_gammaProfileObj]
      exact Real.exp_le_exp.mpr (hphi _ (invChooseTwo_mem_nonEndpointContinuousRegion hK))
    have hN1_le : ((edgeCount n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_one, edgeCount_def, choose_two_real]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have hcard_le : ((nonEndpointWeightProfiles (m - 1) n).card : ℝ) ≤
        Real.exp (((2 * (m - 1) : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      have hc : ((nonEndpointWeightProfiles (m - 1) n).card : ℝ) ≤
          ((edgeCount n + 1 : ℕ) : ℝ) ^ (m - 1) := by
        exact_mod_cast card_nonEndpointWeightProfiles_le (m - 1) n
      calc
        ((nonEndpointWeightProfiles (m - 1) n).card : ℝ)
          ≤ ((edgeCount n + 1 : ℕ) : ℝ) ^ (m - 1) := hc
        _ ≤ ((n : ℝ) ^ 2) ^ (m - 1) := pow_le_pow_left₀ (by positivity) hN1_le _
        _ = (n : ℝ) ^ (2 * (m - 1)) := (pow_mul (n : ℝ) 2 (m - 1)).symm
        _ = Real.exp (((2 * (m - 1) : ℕ) : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.exp_nat_mul, Real.exp_log hn_pos]
    calc
      ∑ K ∈ nonEndpointWeightProfiles (m - 1) n, gammaSumTerm (rhoEndpoint m n ω) K
        ≤ ∑ _K ∈ nonEndpointWeightProfiles (m - 1) n, Real.exp B_val :=
          Finset.sum_le_sum hterm_le
      _ = ((nonEndpointWeightProfiles (m - 1) n).card : ℝ) * Real.exp B_val := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (((2 * (m - 1) : ℕ) : ℝ) * Real.log (n : ℝ)) * Real.exp B_val :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)
      _ = Real.exp ((((2 * (m - 1) : ℕ) : ℝ) * Real.log (n : ℝ)) + B_val) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-Real.log (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          dsimp only [B_val]
          nlinarith
      _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]

/-- **Non-Endpoint Tree Defect Sum Vanishing**: for $m \ge 2$ and $\omega(n) \to \infty$, the sum
of `treeDefectTerm (rhoEndpoint m n ω) ft` over `nonEndpointDefects (m - 1) n` converges to
$0$. -/
theorem tendsto_nonEndpoint_treeDefectSum_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦ ∑ ft ∈ nonEndpointDefects (m - 1) n, treeDefectTerm (rhoEndpoint m n ω) ft)
      atTop (𝓝 0) := by
  have hmaj : Tendsto (fun n ↦
      (6 : ℝ) ^ (m - 1) *
        ∑ K ∈ nonEndpointWeightProfiles (m - 1) n, gammaSumTerm (rhoEndpoint m n ω) K)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (6 : ℝ) ^ (m - 1))).mul (tendsto_nonEndpoint_gammaSum_zero hm hω)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · exact Eventually.of_forall fun n ↦ Finset.sum_nonneg fun ft _ ↦ treeDefectTerm_nonneg _ ft
  · exact Eventually.of_forall fun n ↦
      nonEndpointDefects_treeDefectSum_le_gammaSum (m - 1) n (rhoEndpoint m n ω)

/-- Filter-inlined form of `tendsto_nonEndpoint_treeDefectSum_zero` directly on
`(admissibleTreeDefects (m - 1) n).filter (fun ft ↦ ¬ ∀ j, n - movedCutoffY n ≤ (ft j).1)`. -/
theorem tendsto_filter_admissibleTreeDefects_nonEndpoint_zero {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦
        ∑ ft ∈ (admissibleTreeDefects (m - 1) n).filter
            (fun ft ↦ ¬ ∀ j : Fin (m - 1), n - movedCutoffY n ≤ (ft j).1),
          treeDefectTerm (rhoEndpoint m n ω) ft)
      atTop (𝓝 0) := by
  simp_rw [← nonEndpointDefects_eq_filter_not_forall]
  exact tendsto_nonEndpoint_treeDefectSum_zero hm hω

/-- Overcount-multiplied non-endpoint vanishing: for $m \ge 2$ and $\omega(n) \to \infty$,
`treeOvercountConst m` times the non-endpoint tree defect sum converges to $0$. -/
theorem tendsto_mul_nonEndpoint_treeDefectSum_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦ (treeOvercountConst m : ℝ) *
        ∑ ft ∈ nonEndpointDefects (m - 1) n, treeDefectTerm (rhoEndpoint m n ω) ft)
      atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := (treeOvercountConst m : ℝ))).mul
      (tendsto_nonEndpoint_treeDefectSum_zero hm hω)

/-- Filter-inlined overcount-multiplied non-endpoint vanishing on `admissibleTreeDefects`. -/
theorem tendsto_mul_filter_admissibleTreeDefects_nonEndpoint_zero {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦ (treeOvercountConst m : ℝ) *
        ∑ ft ∈ (admissibleTreeDefects (m - 1) n).filter
            (fun ft ↦ ¬ ∀ j : Fin (m - 1), n - movedCutoffY n ≤ (ft j).1),
          treeDefectTerm (rhoEndpoint m n ω) ft)
      atTop (𝓝 0) := by
  simp_rw [← nonEndpointDefects_eq_filter_not_forall]
  exact tendsto_mul_nonEndpoint_treeDefectSum_zero hm hω

/-- Non-vacuity witness on the `[Nontrivial]` space `Fin 2 → ℝ` ($m = 3$ layers, $n = 4$
vertices): `nonEndpointContinuousRegion 2 4` is nonempty. -/
theorem exists_mem_nonEndpointContinuousRegion :
    ∃ x : Fin 2 → ℝ, x ∈ nonEndpointContinuousRegion 2 4 := by
  obtain ⟨K, hK⟩ := exists_mem_nonEndpointWeightProfiles
  exact ⟨fun j ↦ invChooseTwo (K j : ℝ), invChooseTwo_mem_nonEndpointContinuousRegion hK⟩

/-- Non-tautology witness on the `[Nontrivial]` space `Fin 2 → ℝ`: the zero vector does not
belong to `nonEndpointContinuousRegion 2 4`. -/
theorem exists_notMem_nonEndpointContinuousRegion :
    ∃ x : Fin 2 → ℝ, x ∉ nonEndpointContinuousRegion 2 4 := by
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [mem_nonEndpointContinuousRegion_iff]
  rintro ⟨hbnd, -⟩
  linarith [(hbnd ⟨0, by decide⟩).1]

end NonEndpointSynthesis

end Papers.arxiv_2606_31376

end
