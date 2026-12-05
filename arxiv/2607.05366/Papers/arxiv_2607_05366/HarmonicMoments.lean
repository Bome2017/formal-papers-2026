module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.NormalizerAsymptotics

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Exponential Moments of the Random Harmonic Weight Sum $\mathrm{h}_n$

This module formalizes Lemma 3.10 (label `lemme moment exponentiel h n`) of Section 3.3 in
Emmanuel Kammerer (`arXiv:2607.05366v1`), establishing:

1. Uniform polynomial bounds on arbitrary positive moments of $\mathcal{L}_n(0)$:
   $\sup_{n \ge 1,\, \beta \in [0, \beta_0]} n^{-(\beta + \delta)}
   \mathbb{E}[\mathcal{L}_n(0)^\beta] < \infty$.
2. Uniform polynomial bounds on the exponential moments of $\mathrm{h}_n$:
   $\sup_{n \ge n_0,\, \alpha \in [0, \alpha_0]} n^{-(\alpha + \varepsilon)}
   \mathbb{E}[e^{\alpha \mathrm{h}_n}] < \infty$.
3. Logarithmic moment equivalence $\log \mathbb{E}[e^{\mathrm{h}_n}] / \log n \to 1$ as
   $n \to \infty$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.bdd_integral_profileLaplace_zero_rpow`:
  Eqs. (3.10)–(3.11) positive-moment bound for $\mathcal{L}_n(0)$.
* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.bdd_integral_exp_mul_invWeightSum`,
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.tendsto_log_integral_exp_invWeightSum`:
  Lemma 3.10.

## Source correspondence

* Section 3.3, Lemma 3.10 (`depth_weighted_trees.tex`, label `lemme moment exponentiel h n`,
  lines 693–755): `bdd_integral_profileLaplace_zero_rpow`, `bdd_integral_exp_mul_invWeightSum`,
  `tendsto_log_integral_exp_invWeightSum`.

## Formalization notes

The statement of Lemma 3.10 holds verbatim; our proof establishes the moment upper bound via
negative-integer moments of $M_n(0)$ on a high-probability depth event to avoid pulling the
$\mathcal{F}_{m+1}$-measurable factor $1 + \alpha / Z_{m+1}$ out of $\mathbb{E}[\cdot \mid
\mathcal{F}_m]$.
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Elementary polynomial and weighted-mean inequalities -/

private lemma one_add_pow_le_quad {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : ∀ N : ℕ,
    (1 + y) ^ N ≤ 1 + (N : ℝ) * y + (3 : ℝ) ^ N * y ^ 2
  | 0 => by simp [sq_nonneg y]
  | N + 1 => by
    have ih := one_add_pow_le_quad hy0 hy1 N
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + y)
    have hN_le : (N : ℝ) ≤ (3 : ℝ) ^ N := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    have hpow_nn : (0 : ℝ) ≤ (3 : ℝ) ^ N := by positivity
    have hy_3 : (3 : ℝ) ^ N * y ≤ (3 : ℝ) ^ N := mul_le_of_le_one_right hpow_nn hy1
    have hexp : (1 + (N : ℝ) * y + (3 : ℝ) ^ N * y ^ 2) * (1 + y) =
        1 + ((N : ℝ) + 1) * y + ((N : ℝ) + (3 : ℝ) ^ N + (3 : ℝ) ^ N * y) * y ^ 2 := by ring
    have hcoeff : ((N : ℝ) + (3 : ℝ) ^ N + (3 : ℝ) ^ N * y) * y ^ 2 ≤
        ((3 : ℝ) ^ N * 3) * y ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)
    rw [pow_succ, pow_succ, Nat.cast_add, Nat.cast_one]
    linarith

private lemma inv_one_add_pow_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ N : ℕ,
    (1 + x)⁻¹ ^ N ≤ 1 - (N : ℝ) * x + ((N : ℝ) * ((N : ℝ) + 1) / 2) * x ^ 2
  | 0 => by simp
  | N + 1 => by
    have ih := inv_one_add_pow_le_quad hx0 hx1 N
    have h1x_pos : 0 < 1 + x := by linarith
    have hstep1 : (1 + x)⁻¹ ≤ 1 - x + x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' h1x_pos]
      have hid : (1 + x) * (1 - x + x ^ 2) = 1 + x ^ 3 := by ring
      rw [hid]; linarith [pow_nonneg hx0 3]
    have hPN_nn : 0 ≤ 1 - (N : ℝ) * x + ((N : ℝ) * ((N : ℝ) + 1) / 2) * x ^ 2 :=
      (pow_nonneg (inv_nonneg.mpr h1x_pos.le) N).trans ih
    have hprod : (1 + x)⁻¹ ^ (N + 1) ≤
        (1 - (N : ℝ) * x + ((N : ℝ) * ((N : ℝ) + 1) / 2) * x ^ 2) * (1 - x + x ^ 2) := by
      rw [pow_succ]
      exact mul_le_mul ih hstep1 (inv_nonneg.mpr h1x_pos.le) hPN_nn
    refine hprod.trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    let cN : ℝ := (N : ℝ) * ((N : ℝ) + 1) / 2
    have hcN_nn : 0 ≤ cN := by dsimp only [cN]; positivity
    have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hrem_nn : 0 ≤ x ^ 3 * ((N : ℝ) + cN * (1 - x)) :=
      mul_nonneg (pow_nonneg hx0 3) (add_nonneg hN_nn (mul_nonneg hcN_nn (by linarith)))
    have hid : (1 - ((N : ℝ) + 1) * x + (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1) / 2) * x ^ 2) -
        (1 - (N : ℝ) * x + cN * x ^ 2) * (1 - x + x ^ 2) =
        x ^ 3 * ((N : ℝ) + cN * (1 - x)) := by dsimp only [cN]; ring
    dsimp only [cN] at hid hrem_nn
    linarith

private lemma quad_prod_neg_moment_bound (N_pow : ℕ) {y_m X₂ : ℝ}
    (hy_nn : 0 ≤ y_m) (hy_le1 : y_m ≤ 1) (hX₂_nn : 0 ≤ X₂) :
    let cN : ℝ := (N_pow : ℝ) * ((N_pow : ℝ) + 1) / 2
    (1 + (N_pow : ℝ) * y_m + (3 : ℝ) ^ N_pow * y_m ^ 2) *
      (1 - (N_pow : ℝ) * y_m + cN * X₂) ≤
      1 + cN * (1 + (N_pow : ℝ) + (3 : ℝ) ^ N_pow) * X₂ +
        (3 : ℝ) ^ N_pow * y_m ^ 2 := by
  intro cN
  have hN_nn : (0 : ℝ) ≤ N_pow := Nat.cast_nonneg N_pow
  have hcN_nn : 0 ≤ cN := by dsimp only [cN]; positivity
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ N_pow := by positivity
  have hy2_le1 : y_m ^ 2 ≤ 1 := by nlinarith
  have h1 : 1 + (N_pow : ℝ) * y_m + (3 : ℝ) ^ N_pow * y_m ^ 2 ≤
      1 + (N_pow : ℝ) + (3 : ℝ) ^ N_pow := by
    have ha : (N_pow : ℝ) * y_m ≤ (N_pow : ℝ) := mul_le_of_le_one_right hN_nn hy_le1
    have hb : (3 : ℝ) ^ N_pow * y_m ^ 2 ≤ (3 : ℝ) ^ N_pow :=
      mul_le_of_le_one_right h3_pos.le hy2_le1
    linarith
  have h2 : cN * X₂ * (1 + (N_pow : ℝ) * y_m + (3 : ℝ) ^ N_pow * y_m ^ 2) ≤
      cN * (1 + (N_pow : ℝ) + (3 : ℝ) ^ N_pow) * X₂ := by
    have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg hcN_nn hX₂_nn)
    linarith
  have h3 : (3 : ℝ) ^ N_pow * y_m ^ 2 * (1 - (N_pow : ℝ) * y_m) ≤
      (3 : ℝ) ^ N_pow * y_m ^ 2 :=
    mul_le_of_le_one_right (by positivity) (by linarith [mul_nonneg hN_nn hy_nn])
  have hexp : (1 + (N_pow : ℝ) * y_m + (3 : ℝ) ^ N_pow * y_m ^ 2) *
        (1 - (N_pow : ℝ) * y_m + cN * X₂) =
      1 - ((N_pow : ℝ) * y_m) ^ 2 +
        (3 : ℝ) ^ N_pow * y_m ^ 2 * (1 - (N_pow : ℝ) * y_m) +
        cN * X₂ * (1 + (N_pow : ℝ) * y_m + (3 : ℝ) ^ N_pow * y_m ^ 2) := by ring
  linarith [sq_nonneg ((N_pow : ℝ) * y_m)]

private lemma exp_good_pointwise_bound {N_pow : ℕ} {α α₀ ε B₀ h L M : ℝ} {n : ℕ}
    (hn_pos : 0 < (n : ℝ)) (hB₀_nn : 0 ≤ B₀) (hα : α ∈ Set.Icc (0 : ℝ) α₀)
    (h2α_le : 2 * α ≤ (N_pow : ℝ)) (hL_pos : 0 < L) (hM_pos : 0 < M)
    (hh_le : Real.exp h ≤ Real.exp B₀ * (L * M⁻¹)) :
    (1 / (n : ℝ) ^ (α + ε)) * Real.exp (α * h) ≤
      Real.exp (α₀ * B₀) *
        ((1 / 2) * ((1 / (n : ℝ) ^ (2 * α + 3 * ε / 2)) * L ^ (2 * α)) +
          (1 / 2) * ((n : ℝ) ^ (-(ε / 2)) * (1 + M⁻¹ ^ N_pow))) := by
  have hrp := Real.rpow_le_rpow (Real.exp_pos h).le hh_le hα.1
  rw [← Real.exp_mul, mul_comm h α,
    Real.mul_rpow (Real.exp_pos B₀).le (mul_nonneg hL_pos.le (inv_nonneg.mpr hM_pos.le)),
    Real.mul_rpow hL_pos.le (inv_nonneg.mpr hM_pos.le),
    ← Real.exp_mul, mul_comm B₀ α, ← mul_assoc] at hrp
  have hexp_le : Real.exp (α * h) ≤ Real.exp (α₀ * B₀) * L ^ α * M⁻¹ ^ α :=
    hrp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα.2 hB₀_nn))
        (Real.rpow_nonneg hL_pos.le α))
      (Real.rpow_nonneg (inv_nonneg.mpr hM_pos.le) α))
  let u_a : ℝ := (1 / (n : ℝ) ^ (α + 3 * ε / 4)) * L ^ α
  let u_b : ℝ := (n : ℝ) ^ (-(ε / 4)) * M⁻¹ ^ α
  have hub_prod : (1 / (n : ℝ) ^ (α + ε)) * (L ^ α * M⁻¹ ^ α) = u_a * u_b := by
    have hpow : (1 / (n : ℝ) ^ (α + 3 * ε / 4)) * (n : ℝ) ^ (-(ε / 4)) =
        1 / (n : ℝ) ^ (α + ε) := by
      rw [one_div, one_div, ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_add hn_pos]
      congr 1; ring
    calc (1 / (n : ℝ) ^ (α + ε)) * (L ^ α * M⁻¹ ^ α)
        = ((1 / (n : ℝ) ^ (α + 3 * ε / 4)) * (n : ℝ) ^ (-(ε / 4))) * (L ^ α * M⁻¹ ^ α) := by
            rw [hpow]
      _ = u_a * u_b := by dsimp only [u_a, u_b]; ring
  have hua_sq : u_a ^ 2 = (1 / (n : ℝ) ^ (2 * α + 3 * ε / 2)) * L ^ (2 * α) := by
    dsimp only [u_a]
    rw [mul_pow, one_div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (L ^ α) 2, ← Real.rpow_mul hL_pos.le]
    push_cast
    have e1 : (α + 3 * ε / 4) * 2 = 2 * α + 3 * ε / 2 := by ring
    have e2 : α * 2 = 2 * α := by ring
    rw [e1, e2]
  have hub_sq : u_b ^ 2 ≤ (n : ℝ) ^ (-(ε / 2)) * (1 + M⁻¹ ^ N_pow) := by
    dsimp only [u_b]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (M⁻¹ ^ α) 2, ← Real.rpow_mul (inv_nonneg.mpr hM_pos.le)]
    push_cast
    have e1 : -(ε / 4) * 2 = -(ε / 2) := by ring
    have e2 : α * 2 = 2 * α := by ring
    rw [e1, e2, ← Real.rpow_natCast M⁻¹ N_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le _)
    rcases le_or_gt M⁻¹ 1 with hle1 | hgt1
    · have h1 : M⁻¹ ^ (2 * α) ≤ 1 :=
        Real.rpow_le_one (inv_nonneg.mpr hM_pos.le) hle1 (mul_nonneg zero_le_two hα.1)
      have h2 := Real.rpow_nonneg (inv_nonneg.mpr hM_pos.le) (N_pow : ℝ)
      linarith
    · exact (Real.rpow_le_rpow_of_exponent_le hgt1.le h2α_le).trans
        (le_add_of_nonneg_left zero_le_one)
  have hamgm : u_a * u_b ≤ (1 / 2) * u_a ^ 2 + (1 / 2) * u_b ^ 2 := by
    have hsq : 0 ≤ (u_a - u_b) ^ 2 := sq_nonneg (u_a - u_b)
    have hid : (1 / 2) * u_a ^ 2 + (1 / 2) * u_b ^ 2 - u_a * u_b =
        (1 / 2) * (u_a - u_b) ^ 2 := by ring
    linarith
  calc (1 / (n : ℝ) ^ (α + ε)) * Real.exp (α * h)
      ≤ (1 / (n : ℝ) ^ (α + ε)) * (Real.exp (α₀ * B₀) * L ^ α * M⁻¹ ^ α) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = Real.exp (α₀ * B₀) * ((1 / (n : ℝ) ^ (α + ε)) * (L ^ α * M⁻¹ ^ α)) := by ring
    _ = Real.exp (α₀ * B₀) * (u_a * u_b) := by rw [hub_prod]
    _ ≤ Real.exp (α₀ * B₀) * ((1 / 2) * u_a ^ 2 + (1 / 2) * u_b ^ 2) :=
        mul_le_mul_of_nonneg_left hamgm (Real.exp_pos _).le
    _ ≤ Real.exp (α₀ * B₀) *
          ((1 / 2) * ((1 / (n : ℝ) ^ (2 * α + 3 * ε / 2)) * L ^ (2 * α)) +
            (1 / 2) * ((n : ℝ) ^ (-(ε / 2)) * (1 + M⁻¹ ^ N_pow))) := by
        rw [hua_sq]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hub_sq (by norm_num)))
          (Real.exp_pos _).le

private lemma integral_rpow_le_rpow_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg_int : Integrable g P)
    (hg_rpow_int : ∀ {β : ℝ}, β ∈ Set.Ioo (0 : ℝ) 1 → Integrable (fun ω ↦ (g ω) ^ β) P)
    (hg_pos : ∀ ω, 0 < g ω) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ ω, (g ω) ^ β ∂P ≤ (∫ ω, g ω ∂P) ^ β := by
  let I : ℝ := ∫ ω, g ω ∂P
  have hI_pos : 0 < I := by
    refine (integral_pos_iff_support_of_nonneg (fun ω ↦ (hg_pos ω).le) hg_int).mpr ?_
    have hsupp : Function.support g = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ (hg_pos ω).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hpt : ∀ ω : Ω, (g ω) ^ β * I ^ (1 - β) ≤ β * g ω + (1 - β) * I := fun ω ↦
    Real.geom_mean_le_arith_mean2_weighted hβ.1.le (sub_nonneg.mpr hβ.2.le) (hg_pos ω).le
      hI_pos.le (add_sub_cancel β 1)
  have hint_lhs : Integrable (fun ω ↦ (g ω) ^ β * I ^ (1 - β)) P :=
    (hg_rpow_int hβ).mul_const (I ^ (1 - β))
  have hint_rhs : Integrable (fun ω ↦ β * g ω + (1 - β) * I) P :=
    (hg_int.const_mul β).add (integrable_const ((1 - β) * I))
  have hmono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_mul_const, integral_add (hg_int.const_mul β) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  have hrhs_eq : β * I + (1 - β) * I = I ^ β * I ^ (1 - β) := by
    rw [← Real.rpow_add hI_pos, add_sub_cancel, Real.rpow_one]; ring
  rw [hrhs_eq] at hmono
  exact le_of_mul_le_mul_right hmono (Real.rpow_pos_of_pos hI_pos (1 - β))

/-! ### Lemma 3.10: Exponential moments of $\mathrm{h}_n$ -/

namespace IsDepthWeightedTreeProcess

section HarmonicMoments

variable {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : (k : ℕ) → Ω → RecursiveTree k}

private lemma integrable_comp_tree_hm (hT : IsDepthWeightedTreeProcess f P T) (n : ℕ)
    (g : RecursiveTree n → ℝ) : Integrable (fun ω ↦ g (T n ω)) P := by
  have hm := ((measurable_of_countable g).comp (hT.measurable_tree n)).stronglyMeasurable
  refine (MemLp.of_bound hm.aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun t : RecursiveTree n ↦ ‖g t‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.le_sup' (fun t : RecursiveTree n ↦ ‖g t‖) (Finset.mem_univ (T n ω)))).integrable le_rfl

/-- Uniform polynomial bound on arbitrary positive moments of $\mathcal{L}_n(0)$ (Eqs. (3.10)–(3.11)
in Section 3.3): for every $\beta_0 > 0$ and $\delta > 0$,
$\sup_{n \ge 1,\, \beta \in [0, \beta_0]} n^{-(\beta + \delta)}
\mathbb{E}[\mathcal{L}_n(0)^\beta] < \infty$. -/
theorem bdd_integral_profileLaplace_zero_rpow (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {β₀ δ : ℝ} (hβ₀ : 0 < β₀) (hδ : 0 < δ) :
    ∃ B ≥ (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ β ∈ Set.Icc (0 : ℝ) β₀,
      (1 / (n : ℝ) ^ (β + δ)) * (∫ ω, ((T n ω).profileLaplace f 0).re ^ β ∂P) ≤ B := by
  have hc : 0 < c := (isBoundedWeight_iff.mp hf).1
  let θ : ℝ := min (1 / 2) (δ * c / (4 * Real.exp 1))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let ε' : ℝ := θ / (2 * β₀)
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  obtain ⟨C_ε, hCε_ge1, hCε⟩ := h_erg.exp_neg_logWeightSum_bounds hε'_pos
  obtain ⟨B_d, _, hBd⟩ := hT.bdd_integral_exp_treeDepth_div hf h_erg
    (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  let K_out : ℝ := (2 : ℝ) ^ β₀ * C_ε ^ β₀ * ((B_d + 1) ^ θ)
  refine ⟨K_out, by dsimp only [K_out]; positivity, fun n hn1 β hβ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL_pt : ∀ ω : Ω, ((T n ω).profileLaplace f 0).re ^ β ≤
      (2 : ℝ) ^ β₀ * (n : ℝ) ^ β * C_ε ^ β₀ *
        (Real.exp ((1 - 1 / 2) * ((T n ω).treeDepth : ℝ))) ^ θ := fun ω ↦ by
    have hL_ub : ((T n ω).profileLaplace f 0).re ≤
        2 * (n : ℝ) * C_ε * Real.exp (ε' * ((T n ω).treeDepth : ℝ)) := by
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, RecursiveTree.profileLaplace_ofReal_re]
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      calc ∑ v : Fin (n + 1), Real.exp (0 * ((T n ω).depth v : ℝ) -
              logWeightSum f ((T n ω).depth v))
          ≤ ∑ _v : Fin (n + 1), C_ε * Real.exp (ε' * ((T n ω).treeDepth : ℝ)) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              rw [zero_mul, zero_sub]
              exact ((hCε ((T n ω).depth v)).2).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                  (Nat.cast_le.mpr ((T n ω).depth_le_treeDepth v)) hε'_pos.le))
                (zero_le_one.trans hCε_ge1))
        _ = ((n : ℝ) + 1) * C_ε * Real.exp (ε' * ((T n ω).treeDepth : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
        _ ≤ 2 * (n : ℝ) * C_ε * Real.exp (ε' * ((T n ω).treeDepth : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hn1_le (zero_le_one.trans hCε_ge1)) (Real.exp_pos _).le
    have hL_pos : 0 < ((T n ω).profileLaplace f 0).re := by
      simpa using (T n ω).profileLaplace_real_pos f 0
    have hrpow := Real.rpow_le_rpow hL_pos.le hL_ub hβ.1
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (zero_le_one.trans hCε_ge1),
      Real.mul_rpow zero_le_two hn_pos.le, ← Real.exp_mul] at hrpow
    have h2_le : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ β₀ := Real.rpow_le_rpow_of_exponent_le one_le_two hβ.2
    have hC_le : C_ε ^ β ≤ C_ε ^ β₀ := Real.rpow_le_rpow_of_exponent_le hCε_ge1 hβ.2
    have hexp_le : Real.exp (ε' * ((T n ω).treeDepth : ℝ) * β) ≤
        (Real.exp ((1 - 1 / 2) * ((T n ω).treeDepth : ℝ))) ^ θ := by
      rw [← Real.exp_mul]
      refine Real.exp_le_exp.mpr ?_
      have hεβ : ε' * β ≤ θ / 2 := by
        dsimp only [ε']
        calc θ / (2 * β₀) * β = (θ / 2) * (β / β₀) := by ring
          _ ≤ (θ / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hβ₀).mpr hβ.2) (by positivity)
          _ = θ / 2 := mul_one _
      nlinarith [show (0 : ℝ) ≤ (T n ω).treeDepth from Nat.cast_nonneg _]
    exact hrpow.trans (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right h2_le (by positivity)) hC_le
        (by positivity) (by positivity))
      hexp_le (Real.exp_pos _).le (by positivity))
  have hint_lhs : Integrable (fun ω ↦ ((T n ω).profileLaplace f 0).re ^ β) P :=
    hT.integrable_comp_tree_hm n fun t ↦ (t.profileLaplace f 0).re ^ β
  have hint_d : Integrable (fun ω ↦ Real.exp ((1 - 1 / 2) * ((T n ω).treeDepth : ℝ))) P :=
    hT.integrable_comp_tree_hm n fun t ↦ Real.exp ((1 - 1 / 2) * (t.treeDepth : ℝ))
  have hint_dθ : Integrable
      (fun ω ↦ (Real.exp ((1 - 1 / 2) * ((T n ω).treeDepth : ℝ))) ^ θ) P :=
    hT.integrable_comp_tree_hm n fun t ↦ (Real.exp ((1 - 1 / 2) * (t.treeDepth : ℝ))) ^ θ
  have hjensen := integral_rpow_le_rpow_integral hint_d
    (fun {γ} _ ↦ hT.integrable_comp_tree_hm n
      fun t ↦ (Real.exp ((1 - 1 / 2) * (t.treeDepth : ℝ))) ^ γ)
    (fun _ ↦ Real.exp_pos _) ⟨hθ_pos, hθ_lt1⟩
  have hId_le : ∫ ω, Real.exp ((1 - 1 / 2) * ((T n ω).treeDepth : ℝ)) ∂P ≤
      (B_d + 1) * (n : ℝ) ^ (Real.exp 1 / c) := by
    have h := hBd n hn1
    rw [integral_div] at h
    have hrp := Real.rpow_pos_of_pos hn_pos (Real.exp 1 / c)
    exact ((div_le_iff₀ hrp).mp h).trans (mul_le_mul_of_nonneg_right (by linarith) hrp.le)
  have hdθ_le : ∫ ω, (Real.exp ((1 - 1 / 2) * ((T n ω).treeDepth : ℝ))) ^ θ ∂P ≤
      (B_d + 1) ^ θ * (n : ℝ) ^ (θ * (Real.exp 1 / c)) := by
    refine hjensen.trans ((Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hId_le hθ_pos.le).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
      mul_comm (Real.exp 1 / c) θ]
  have hmono := integral_mono hint_lhs
    (hint_dθ.const_mul ((2 : ℝ) ^ β₀ * (n : ℝ) ^ β * C_ε ^ β₀)) hL_pt
  rw [integral_const_mul] at hmono
  have hexp_θ : θ * (Real.exp 1 / c) ≤ δ := by
    have hθ_le : θ ≤ δ * c / (4 * Real.exp 1) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_right hθ_le (show 0 ≤ Real.exp 1 / c by positivity)
    have hsimp : (δ * c / (4 * Real.exp 1)) * (Real.exp 1 / c) = δ / 4 := by
      field_simp [hc.ne', (Real.exp_pos 1).ne']
    rw [hsimp] at hm
    linarith
  calc (1 / (n : ℝ) ^ (β + δ)) * (∫ ω, ((T n ω).profileLaplace f 0).re ^ β ∂P)
      ≤ (1 / (n : ℝ) ^ (β + δ)) *
          ((2 : ℝ) ^ β₀ * (n : ℝ) ^ β * C_ε ^ β₀ *
            ((B_d + 1) ^ θ * (n : ℝ) ^ (θ * (Real.exp 1 / c)))) :=
        mul_le_mul_of_nonneg_left
          (hmono.trans (mul_le_mul_of_nonneg_left hdθ_le (by positivity))) (by positivity)
    _ = K_out * (n : ℝ) ^ (θ * (Real.exp 1 / c) - δ) := by
        dsimp only [K_out]
        have hpow :
            (1 / (n : ℝ) ^ (β + δ)) * ((n : ℝ) ^ β * (n : ℝ) ^ (θ * (Real.exp 1 / c))) =
              (n : ℝ) ^ (θ * (Real.exp 1 / c) - δ) := by
          rw [one_div, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; ring
        calc (1 / (n : ℝ) ^ (β + δ)) *
              ((2 : ℝ) ^ β₀ * (n : ℝ) ^ β * C_ε ^ β₀ *
                ((B_d + 1) ^ θ * (n : ℝ) ^ (θ * (Real.exp 1 / c))))
            = ((2 : ℝ) ^ β₀ * C_ε ^ β₀ * (B_d + 1) ^ θ) *
                ((1 / (n : ℝ) ^ (β + δ)) *
                  ((n : ℝ) ^ β * (n : ℝ) ^ (θ * (Real.exp 1 / c)))) := by ring
          _ = _ := by rw [hpow]
    _ ≤ K_out * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos hn1_real (by linarith))
          (by dsimp only [K_out]; positivity)
    _ = K_out := mul_one _

private lemma bdd_stopped_neg_moment (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    (N_pow : ℕ) {R : ℝ} (hR_pos : 0 < R) :
    ∃ m₀ ≥ baseStep c, ∃ C_stop ≥ (0 : ℝ),
      (∀ {m : ℕ}, baseStep c ≤ m →
        Integrable (fun ω ↦ ((profileMartingale f c T m ω 0).re)⁻¹ ^ N_pow) P) ∧
      ∀ {k n : ℕ}, m₀ ≤ k → k ≤ n →
        (∫ ω in (⋂ i ∈ Finset.Icc k n,
            T i ⁻¹' {t : RecursiveTree i | (t.treeDepth : ℝ) ≤ R * Real.log (i : ℝ)}),
          ((profileMartingale f c T n ω 0).re)⁻¹ ^ N_pow ∂P) ≤
        C_stop * (k : ℝ) ^ ((N_pow : ℝ) / c) := by
  have hc : 0 < c := (isBoundedWeight_iff.mp hf).1
  let δ_R : ℝ := 1 / (8 * R)
  have hδR_pos : 0 < δ_R := by dsimp only [δ_R]; positivity
  obtain ⟨C_δ, hCδ_ge1, hCδ⟩ := h_erg.exp_neg_logWeightSum_bounds hδR_pos
  let ε_R : ℝ := 1 / (16 * R)
  have hεR_pos : 0 < ε_R := by dsimp only [ε_R]; positivity
  obtain ⟨C_e, hCe_ge1, hCe⟩ := h_erg.exp_neg_logWeightSum_bounds hεR_pos
  obtain ⟨_, _, hC₀⟩ := normProd_ofReal_asymptotic_O1 hf 0
  obtain ⟨B_h, _, hB_h⟩ := hf.invWeightSum_log_bounds
  have hexp_m0 : ∃ m₀ ≥ baseStep c, ∀ m ≥ m₀,
      C_δ ≤ (m : ℝ) ^ (1 / 8 : ℝ) ∧
        C_e * Real.exp ε_R * (m : ℝ) ^ (-(11 / 16 : ℝ)) ≤ 1 := by
    have ht1 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 / 8 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht2 : Filter.Tendsto (fun m : ℕ ↦ C_e * Real.exp ε_R * (m : ℝ) ^ (-(11 / 16 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 16)).comp
        tendsto_natCast_atTop_atTop).const_mul (C_e * Real.exp ε_R)
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop (baseStep c)).and
        ((ht1.eventually_ge_atTop C_δ).and ((tendsto_order.mp ht2).2 1 zero_lt_one)))
    exact ⟨m₀, (hm₀ m₀ le_rfl).1, fun m hm ↦ ⟨(hm₀ m hm).2.1, (hm₀ m hm).2.2.le⟩⟩
  obtain ⟨m₀, hm₀_bs, hm₀_prop⟩ := hexp_m0
  let A_R : ℕ → Set Ω := fun i ↦
    T i ⁻¹' {t : RecursiveTree i | (t.treeDepth : ℝ) ≤ R * Real.log (i : ℝ)}
  have hAR_meas_filt : ∀ i : ℕ, MeasurableSet[treeFiltration T i] (A_R i) :=
    fun i ↦ hT.measurable_tree_filtration i trivial
  let E_R : ℕ → ℕ → Set Ω := fun k m ↦ ⋂ i ∈ Finset.Icc k m, A_R i
  have hER_meas_filt : ∀ k m : ℕ, MeasurableSet[treeFiltration T m] (E_R k m) := fun k m ↦
    MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc k m)) fun i hi ↦
      (treeFiltration T).mono (Finset.mem_Icc.mp hi).2 _ (hAR_meas_filt i)
  have hER_meas : ∀ k m : ℕ, MeasurableSet (E_R k m) :=
    fun k m ↦ (treeFiltration T).le m _ (hER_meas_filt k m)
  let M_neg : ℕ → Ω → ℝ := fun m ω ↦ ((profileMartingale f c T m ω 0).re)⁻¹ ^ N_pow
  have hMneg_meas_filt : ∀ m : ℕ, Measurable[treeFiltration T m] (M_neg m) := fun m ↦
    ((Complex.continuous_re.measurable.comp
      (hT.measurable_profileMartingale_filtration c m 0)).inv).pow_const N_pow
  have hL0_ge_one : ∀ (m : ℕ) (t : RecursiveTree m), 1 ≤ (t.profileLaplace f 0).re := fun _ t ↦ by
    have h := t.exp_le_profileLaplace_ofReal_re f 0 0
    simpa using h
  have hMneg_ub : ∀ {m : ℕ}, baseStep c ≤ m → ∀ ω : Ω,
      M_neg m ω ≤ Real.exp ((N_pow : ℝ) * B_h) * (m : ℝ) ^ ((N_pow : ℝ) / c) := fun {m} hm ω ↦ by
    have hm_pos : (0 : ℝ) < m :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hf.eight_le_baseStep.trans hm))
    obtain ⟨r, _, hr_ub, hC_eq⟩ := hC₀ T ω hm 0 le_rfl
    rw [Real.exp_zero, one_mul, Complex.ofReal_zero] at hC_eq
    have hinv_le : ((profileMartingale f c T m ω 0).re)⁻¹ ≤
        Real.exp (B_h + (1 / c) * Real.log (m : ℝ)) := by
      have hL_ge : 1 ≤ ((T m ω).profileLaplace f 0).re := hL0_ge_one m (T m ω)
      have hC_pos : 0 < (normProd f c T m ω 0).re := by
        simpa using normProd_real_pos hf.pos c T m ω 0
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re,
        Complex.ofReal_zero, inv_div]
      calc (normProd f c T m ω 0).re / ((T m ω).profileLaplace f 0).re
          ≤ (normProd f c T m ω 0).re / 1 :=
            div_le_div_of_nonneg_left hC_pos.le zero_lt_one hL_ge
        _ = Real.exp (invWeightSum f c T m ω + r) := by rw [div_one, hC_eq]
        _ ≤ Real.exp (B_h + (1 / c) * Real.log (m : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith [(hB_h T hm ω).2])
    have hinv_nn : 0 ≤ ((profileMartingale f c T m ω 0).re)⁻¹ :=
      inv_nonneg.mpr (by simpa using (profileMartingale_real_pos hf.pos c T m ω 0).le)
    calc M_neg m ω
        ≤ (Real.exp (B_h + (1 / c) * Real.log (m : ℝ))) ^ N_pow :=
          pow_le_pow_left₀ hinv_nn hinv_le N_pow
      _ = Real.exp ((N_pow : ℝ) * B_h) * (m : ℝ) ^ ((N_pow : ℝ) / c) := by
          rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
          congr 1; ring
  have hMneg_int : ∀ {m : ℕ}, baseStep c ≤ m → Integrable (M_neg m) P := fun {m} hm ↦ by
    have hm_meas := ((hMneg_meas_filt m).mono ((treeFiltration T).le m) le_rfl).stronglyMeasurable
    refine (MemLp.of_bound hm_meas.aestronglyMeasurable
      (Real.exp ((N_pow : ℝ) * B_h) * (m : ℝ) ^ ((N_pow : ℝ) / c))
      (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
    have hnn : 0 ≤ M_neg m ω :=
      pow_nonneg (inv_nonneg.mpr (by simpa using (profileMartingale_real_pos hf.pos c T m ω 0).le))
        N_pow
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hMneg_ub hm ω
  let C_quad : ℝ := ((N_pow : ℝ) * ((N_pow : ℝ) + 1) / 2) *
    (1 + (N_pow : ℝ) + (3 : ℝ) ^ N_pow) * (C_e * Real.exp ε_R) ^ 2 +
    (3 : ℝ) ^ N_pow * (1 / c) ^ 2
  have hCq_pos : 0 < C_quad := by dsimp only [C_quad]; positivity
  let w_seq : ℕ → ℕ → ℝ := fun k m ↦ ∫ ω in E_R k m, M_neg m ω ∂P
  have hw_nn : ∀ k m : ℕ, 0 ≤ w_seq k m := fun k m ↦
    setIntegral_nonneg (hER_meas k m) fun ω _ ↦
      pow_nonneg (inv_nonneg.mpr (by simpa using (profileMartingale_real_pos hf.pos c T m ω 0).le))
        N_pow
  have hw_step : ∀ {k m : ℕ}, m₀ ≤ k → k ≤ m →
      w_seq k (m + 1) ≤ (1 + C_quad * (m : ℝ) ^ (-(5 / 4 : ℝ))) * w_seq k m :=
    fun {k m} hk hkm ↦ by
      have hm_m0 : m₀ ≤ m := hk.trans hkm
      have hm_bs : baseStep c ≤ m := hm₀_bs.trans hm_m0
      have hm1_ge : (1 : ℝ) ≤ m := by
        exact_mod_cast (lt_of_lt_of_le (by omega) (hf.eight_le_baseStep.trans hm_bs)).le
      have hm_pos : (0 : ℝ) < m := zero_lt_one.trans_le hm1_ge
      let ρStep : RecursiveTree (m + 1) → ℝ := fun t' ↦
        (1 + 1 / t'.init.totalWeight f) ^ N_pow *
          (((t'.profileLaplace f 0).re / (t'.init.profileLaplace f 0).re)⁻¹) ^ N_pow
      have hM_succ : M_neg (m + 1) = fun ω ↦ M_neg m ω * ρStep (T (m + 1) ω) := by
        ext ω
        dsimp only [M_neg, ρStep]
        rw [hT.init_succ m ω]
        have hC_succ : (normProd f c T (m + 1) ω 0).re =
            (normProd f c T m ω 0).re * (1 + 1 / (T m ω).totalWeight f) := by
          have hs := congrArg Complex.re (normProd_succ f c T hm_bs ω 0)
          rw [Complex.exp_zero, show (1 : ℂ) + 1 / ((T m ω).totalWeight f : ℂ) =
              ((1 + 1 / (T m ω).totalWeight f : ℝ) : ℂ) by push_cast; rfl] at hs
          simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            sub_zero] using hs
        have hL_pos : 0 < ((T m ω).profileLaplace f 0).re := by
          simpa using (T m ω).profileLaplace_real_pos f 0
        have hL1_pos : 0 < ((T (m + 1) ω).profileLaplace f 0).re := by
          simpa using (T (m + 1) ω).profileLaplace_real_pos f 0
        have hC_pos : 0 < (normProd f c T m ω 0).re := by
          simpa using normProd_real_pos hf.pos c T m ω 0
        rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re,
          profileMartingale_ofReal_re, Complex.ofReal_zero, hC_succ, ← mul_pow, ← mul_pow]
        congr 1
        field_simp [hL_pos.ne', hL1_pos.ne', hC_pos.ne']
      have hρ_int : Integrable (fun ω ↦ ρStep (T (m + 1) ω)) P :=
        hT.integrable_comp_tree_hm (m + 1) ρStep
      have hprod_int : Integrable (fun ω ↦ M_neg m ω * ρStep (T (m + 1) ω)) P := by
        rw [← hM_succ]; exact hMneg_int (hm_bs.trans (Nat.le_succ m))
      have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℝ)
        (hMneg_meas_filt m).stronglyMeasurable hprod_int hρ_int
      simp only [ContinuousLinearMap.mul_apply'] at hpull
      have hae_bd : ∀ᵐ ω ∂P, ω ∈ E_R k m →
          P[M_neg (m + 1) | treeFiltration T m] ω ≤
            (1 + C_quad * (m : ℝ) ^ (-(5 / 4 : ℝ))) * M_neg m ω := by
        filter_upwards [hpull, hT.condExp_step_real ρStep] with ω hp hs hωE
        have hωA : ω ∈ A_R m := by
          simp only [E_R, Set.mem_iInter, Finset.mem_Icc] at hωE
          exact hωE m ⟨hkm, le_rfl⟩
        set t := T m ω
        have hd_le : (t.treeDepth : ℝ) ≤ R * Real.log (m : ℝ) := hωA
        obtain ⟨hCδ_m, hCe_m⟩ := hm₀_prop m hm_m0
        have hL_ge : (m : ℝ) ^ (3 / 4 : ℝ) ≤ (t.profileLaplace f 0).re := by
          have hCδ_pos : 0 < C_δ := zero_lt_one.trans_le hCδ_ge1
          have hlb : (m : ℝ) * C_δ⁻¹ * Real.exp (-δ_R * R * Real.log (m : ℝ)) ≤
              (t.profileLaplace f 0).re := by
            rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, RecursiveTree.profileLaplace_ofReal_re]
            have hm1_le : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
            refine (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hm1_le (inv_nonneg.mpr hCδ_pos.le))
              (Real.exp_pos _).le).trans ?_
            calc ((m : ℝ) + 1) * C_δ⁻¹ * Real.exp (-δ_R * R * Real.log (m : ℝ))
                = ∑ _v : Fin (m + 1), C_δ⁻¹ * Real.exp (-δ_R * R * Real.log (m : ℝ)) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    push_cast; ring
              _ ≤ ∑ v : Fin (m + 1), Real.exp (0 * (t.depth v : ℝ) -
                    logWeightSum f (t.depth v)) := by
                    refine Finset.sum_le_sum fun v _ ↦ ?_
                    rw [zero_mul, zero_sub]
                    have hdv : ((t.depth v : ℕ) : ℝ) ≤ R * Real.log (m : ℝ) :=
                      (Nat.cast_le.mpr (t.depth_le_treeDepth v)).trans hd_le
                    exact (mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr hCδ_pos.le)).trans
                      (hCδ (t.depth v)).1
          have hδR_eq : -δ_R * R * Real.log (m : ℝ) = -(1 / 8) * Real.log (m : ℝ) := by
            dsimp only [δ_R]; field_simp [hR_pos.ne']
          have hinv_ge : (m : ℝ) ^ (-(1 / 8 : ℝ)) ≤ C_δ⁻¹ := by
            rw [Real.rpow_neg hm_pos.le]
            exact inv_anti₀ hCδ_pos hCδ_m
          calc (m : ℝ) ^ (3 / 4 : ℝ)
              = (m : ℝ) ^ ((1 : ℝ) + -(1 / 8) + -(1 / 8)) := by norm_num
            _ = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 / 8 : ℝ)) * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
                rw [Real.rpow_add hm_pos, Real.rpow_add hm_pos]
            _ = (m : ℝ) * (m : ℝ) ^ (-(1 / 8 : ℝ)) * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
                rw [Real.rpow_one]
            _ ≤ (m : ℝ) * C_δ⁻¹ * Real.exp (-δ_R * R * Real.log (m : ℝ)) := by
                rw [hδR_eq, mul_comm (-(1 / 8 : ℝ)) (Real.log (m : ℝ)),
                  ← Real.rpow_def_of_pos hm_pos]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hinv_ge hm_pos.le) (by positivity)
            _ ≤ (t.profileLaplace f 0).re := hlb
        have hZ_pos : 0 < t.totalWeight f := t.totalWeight_pos hf.pos
        have hL_pos : 0 < (t.profileLaplace f 0).re := by
          simpa using t.profileLaplace_real_pos f 0
        let p_v : Fin (m + 1) → ℝ := fun v ↦ f (t.depth v) / t.totalWeight f
        let x_v : Fin (m + 1) → ℝ := fun v ↦
          Real.exp (-logWeightSum f (t.depth v + 1)) / (t.profileLaplace f 0).re
        let y_m : ℝ := 1 / t.totalWeight f
        have hp_nn : ∀ v, 0 ≤ p_v v := fun v ↦ div_nonneg (hf.pos _).le hZ_pos.le
        have hx_nn : ∀ v, 0 ≤ x_v v := fun v ↦ div_nonneg (Real.exp_pos _).le hL_pos.le
        have hy_nn : 0 ≤ y_m := by dsimp only [y_m]; positivity
        have hy_le1 : y_m ≤ 1 := by
          dsimp only [y_m]
          have hZ_gt1 : 1 < t.totalWeight f := by
            have := hf.exp_two_lt_totalWeight hm_bs t
            have h2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
            linarith
          exact div_le_one_of_le₀ hZ_gt1.le hZ_pos.le
        have hp_sum : ∑ v : Fin (m + 1), p_v v = 1 := by
          dsimp only [p_v]; rw [← Finset.sum_div, ← t.totalWeight_def f, div_self hZ_pos.ne']
        have hpx_sum : ∑ v : Fin (m + 1), p_v v * x_v v = y_m := by
          have hterm : ∀ v : Fin (m + 1), p_v v * x_v v =
              (1 / t.totalWeight f) *
                (Real.exp (-logWeightSum f (t.depth v)) / (t.profileLaplace f 0).re) := fun v ↦ by
            dsimp only [p_v, x_v]
            have hfd := hf.pos (t.depth v)
            rw [exp_neg_logWeightSum_succ hfd]
            field_simp [hZ_pos.ne', hL_pos.ne', hfd.ne']
          simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div]
          have hsum_exp : ∑ v : Fin (m + 1), Real.exp (-logWeightSum f (t.depth v)) =
              (t.profileLaplace f 0).re := by
            rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, RecursiveTree.profileLaplace_ofReal_re]
            exact Finset.sum_congr rfl fun v _ ↦ by rw [zero_mul, zero_sub]
          rw [hsum_exp, div_self hL_pos.ne', mul_one]
        have hxv_ub_all : ∀ v : Fin (m + 1),
            x_v v ≤ C_e * Real.exp ε_R * (m : ℝ) ^ (-(11 / 16 : ℝ)) := fun v ↦ by
          have hd_v : ((t.depth v + 1 : ℕ) : ℝ) ≤ R * Real.log (m : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_one]
            linarith [show ((t.depth v : ℕ) : ℝ) ≤ (t.treeDepth : ℝ) from
              Nat.cast_le.mpr (t.depth_le_treeDepth v)]
          have hexp_ub : Real.exp (-logWeightSum f (t.depth v + 1)) ≤
              C_e * Real.exp ε_R * (m : ℝ) ^ (1 / 16 : ℝ) := by
            calc Real.exp (-logWeightSum f (t.depth v + 1))
                ≤ C_e * Real.exp (ε_R * ((t.depth v + 1 : ℕ) : ℝ)) := (hCe _).2
              _ ≤ C_e * Real.exp (ε_R * (R * Real.log (m : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd_v hεR_pos.le))
                    (zero_le_one.trans hCe_ge1)
              _ = C_e * Real.exp ε_R * (m : ℝ) ^ (1 / 16 : ℝ) := by
                  have hεR_eq : ε_R * R = 1 / 16 := by dsimp only [ε_R]; field_simp [hR_pos.ne']
                  have hlin : ε_R * (R * Real.log (m : ℝ) + 1) =
                      ε_R + Real.log (m : ℝ) * (1 / 16) := by
                    calc ε_R * (R * Real.log (m : ℝ) + 1)
                        = ε_R + (ε_R * R) * Real.log (m : ℝ) := by ring
                      _ = ε_R + Real.log (m : ℝ) * (1 / 16) := by rw [hεR_eq]; ring
                  rw [Real.rpow_def_of_pos hm_pos, mul_assoc, ← Real.exp_add, hlin]
          dsimp only [x_v]
          calc Real.exp (-logWeightSum f (t.depth v + 1)) / (t.profileLaplace f 0).re
              ≤ (C_e * Real.exp ε_R * (m : ℝ) ^ (1 / 16 : ℝ)) / (m : ℝ) ^ (3 / 4 : ℝ) :=
                div_le_div₀ (by positivity) hexp_ub (Real.rpow_pos_of_pos hm_pos _) hL_ge
            _ = C_e * Real.exp ε_R * (m : ℝ) ^ (-(11 / 16 : ℝ)) := by
                rw [mul_div_assoc, ← Real.rpow_sub hm_pos]; norm_num
        have hxv_le1 : ∀ v, x_v v ≤ 1 := fun v ↦ (hxv_ub_all v).trans hCe_m
        have hρ_attach : ∀ v : Fin (m + 1),
            ρStep (t.attach v) = (1 + y_m) ^ N_pow * (1 + x_v v)⁻¹ ^ N_pow := fun v ↦ by
          dsimp only [ρStep, x_v, y_m]
          rw [RecursiveTree.init_attach]
          have hLa : ((t.attach v).profileLaplace f 0).re =
              (t.profileLaplace f 0).re + Real.exp (-logWeightSum f (t.depth v + 1)) := by
            have h := congrArg Complex.re (t.profileLaplace_attach v f 0)
            simp only [Complex.add_re, zero_mul, zero_sub, ← Complex.ofReal_neg,
              ← Complex.ofReal_exp, Complex.ofReal_re] at h
            exact h
          rw [hLa, add_div, div_self hL_pos.ne']
        let X₂ : ℝ := ∑ v : Fin (m + 1), p_v v * (x_v v) ^ 2
        have hX₂_nn : 0 ≤ X₂ := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hp_nn v) (sq_nonneg _)
        have hX₂_ub : X₂ ≤ (C_e * Real.exp ε_R) ^ 2 * (m : ℝ) ^ (-(5 / 4 : ℝ)) := by
          calc ∑ v : Fin (m + 1), p_v v * (x_v v) ^ 2
              ≤ ∑ v : Fin (m + 1),
                  p_v v * ((C_e * Real.exp ε_R) ^ 2 * (m : ℝ) ^ (-(5 / 4 : ℝ))) := by
                refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_nn v)
                calc (x_v v) ^ 2
                    ≤ (C_e * Real.exp ε_R * (m : ℝ) ^ (-(11 / 16 : ℝ))) ^ 2 :=
                      pow_le_pow_left₀ (hx_nn v) (hxv_ub_all v) 2
                  _ = (C_e * Real.exp ε_R) ^ 2 * (m : ℝ) ^ (-(11 / 8 : ℝ)) := by
                      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le]
                      norm_num
                  _ ≤ (C_e * Real.exp ε_R) ^ 2 * (m : ℝ) ^ (-(5 / 4 : ℝ)) :=
                      mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow_of_exponent_le hm1_ge (by norm_num)) (by positivity)
            _ = (C_e * Real.exp ε_R) ^ 2 * (m : ℝ) ^ (-(5 / 4 : ℝ)) := by
                rw [← Finset.sum_mul, hp_sum, one_mul]
        have hy_sq_ub : y_m ^ 2 ≤ (1 / c) ^ 2 * (m : ℝ) ^ (-(5 / 4 : ℝ)) := by
          have hZ_lb : c * (m : ℝ) ≤ t.totalWeight f :=
            (by nlinarith : c * (m : ℝ) ≤ c * ((m : ℝ) + 1)).trans (hf.totalWeight_bounds t).1
          have hy_ub : y_m ≤ (1 / c) * (m : ℝ) ^ (-1 : ℝ) := by
            dsimp only [y_m]
            rw [Real.rpow_neg_one]
            exact (one_div_le_one_div_of_le (mul_pos hc hm_pos) hZ_lb).trans_eq (by ring)
          calc y_m ^ 2
              ≤ ((1 / c) * (m : ℝ) ^ (-1 : ℝ)) ^ 2 := pow_le_pow_left₀ hy_nn hy_ub 2
            _ = (1 / c) ^ 2 * (m : ℝ) ^ (-2 : ℝ) := by
                rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le]
                norm_num
            _ ≤ (1 / c) ^ 2 * (m : ℝ) ^ (-(5 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hm1_ge (by norm_num)) (by positivity)
        let cN : ℝ := (N_pow : ℝ) * ((N_pow : ℝ) + 1) / 2
        have hsum_inv : ∑ v : Fin (m + 1), p_v v * (1 + x_v v)⁻¹ ^ N_pow ≤
            1 - (N_pow : ℝ) * y_m + cN * X₂ := by
          calc ∑ v : Fin (m + 1), p_v v * (1 + x_v v)⁻¹ ^ N_pow
              ≤ ∑ v : Fin (m + 1), p_v v * (1 - (N_pow : ℝ) * x_v v + cN * (x_v v) ^ 2) :=
                Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
                  (inv_one_add_pow_le_quad (hx_nn v) (hxv_le1 v) N_pow) (hp_nn v)
            _ = 1 - (N_pow : ℝ) * y_m + cN * X₂ := by
                dsimp only [X₂]
                simp_rw [mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
                  Finset.sum_sub_distrib, hp_sum, ← mul_assoc,
                  mul_comm _ (N_pow : ℝ), mul_comm _ cN, mul_assoc,
                  ← Finset.mul_sum, hpx_sum]
        have hsum_inv_nn : 0 ≤ ∑ v : Fin (m + 1), p_v v * (1 + x_v v)⁻¹ ^ N_pow :=
          Finset.sum_nonneg fun v _ ↦ mul_nonneg (hp_nn v)
            (pow_nonneg (inv_nonneg.mpr (by linarith [hx_nn v])) N_pow)
        have hprod_factor : (1 + y_m) ^ N_pow *
            (∑ v : Fin (m + 1), p_v v * (1 + x_v v)⁻¹ ^ N_pow) ≤
            1 + C_quad * (m : ℝ) ^ (-(5 / 4 : ℝ)) := by
          have hy_pow := one_add_pow_le_quad hy_nn hy_le1 N_pow
          have hmul := mul_le_mul hy_pow hsum_inv hsum_inv_nn (by positivity)
          have halg := quad_prod_neg_moment_bound N_pow hy_nn hy_le1 hX₂_nn
          refine hmul.trans (halg.trans ?_)
          dsimp only [C_quad, cN]
          have hm1 := mul_le_mul_of_nonneg_left hX₂_ub
            (by positivity : 0 ≤ ((N_pow : ℝ) * ((N_pow : ℝ) + 1) / 2) *
              (1 + (N_pow : ℝ) + (3 : ℝ) ^ N_pow))
          have hm2 := mul_le_mul_of_nonneg_left hy_sq_ub
            (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ N_pow)
          calc 1 + ((N_pow : ℝ) * ((N_pow : ℝ) + 1) / 2) *
                  (1 + (N_pow : ℝ) + (3 : ℝ) ^ N_pow) * X₂ +
                (3 : ℝ) ^ N_pow * y_m ^ 2
              ≤ 1 + ((N_pow : ℝ) * ((N_pow : ℝ) + 1) / 2) *
                  (1 + (N_pow : ℝ) + (3 : ℝ) ^ N_pow) *
                    ((C_e * Real.exp ε_R) ^ 2 * (m : ℝ) ^ (-(5 / 4 : ℝ))) +
                (3 : ℝ) ^ N_pow * ((1 / c) ^ 2 * (m : ℝ) ^ (-(5 / 4 : ℝ))) :=
                add_le_add (add_le_add le_rfl hm1) hm2
            _ = _ := by ring
        rw [hM_succ, hp, hs]
        simp_rw [hρ_attach, ← mul_assoc, mul_comm _ ((1 + y_m) ^ N_pow), mul_assoc,
          ← Finset.mul_sum]
        have hMn_nn : 0 ≤ M_neg m ω :=
          pow_nonneg (inv_nonneg.mpr
            (by simpa using (profileMartingale_real_pos hf.pos c T m ω 0).le)) N_pow
        exact (mul_le_mul_of_nonneg_left hprod_factor hMn_nn).trans_eq (mul_comm _ _)
      have hsub_E : E_R k (m + 1) ⊆ E_R k m := fun ω hω ↦ by
        simp only [E_R, Set.mem_iInter, Finset.mem_Icc] at hω ⊢
        exact fun i hi ↦ hω i ⟨hi.1, Nat.le_succ_of_le hi.2⟩
      have h1 : w_seq k (m + 1) ≤ ∫ ω in E_R k m, M_neg (m + 1) ω ∂P :=
        setIntegral_mono_set (hMneg_int (hm_bs.trans (Nat.le_succ m))).integrableOn
          (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (inv_nonneg.mpr
            (by simpa using (profileMartingale_real_pos hf.pos c T (m + 1) ω 0).le)) N_pow)
          (Filter.Eventually.of_forall hsub_E)
      have h2 : ∫ ω in E_R k m, M_neg (m + 1) ω ∂P =
          ∫ ω in E_R k m, P[M_neg (m + 1) | treeFiltration T m] ω ∂P :=
        (setIntegral_condExp ((treeFiltration T).le m)
          (hMneg_int (hm_bs.trans (Nat.le_succ m))) (hER_meas_filt k m)).symm
      have h3 : ∫ ω in E_R k m, P[M_neg (m + 1) | treeFiltration T m] ω ∂P ≤
          ∫ ω in E_R k m, (1 + C_quad * (m : ℝ) ^ (-(5 / 4 : ℝ))) * M_neg m ω ∂P :=
        setIntegral_mono_ae_restrict integrable_condExp.integrableOn
          ((hMneg_int hm_bs).const_mul _).integrableOn
          ((ae_restrict_iff' (hER_meas k m)).mpr hae_bd)
      exact h1.trans (h2.trans_le (h3.trans_eq (integral_const_mul _ _)))
  have hsum_54 : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ (5 / 4 : ℝ)) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 5 / 4))
    exact h.congr fun j ↦ by push_cast; rfl
  let S_54 : ℝ := ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ (5 / 4 : ℝ)
  have hw_all : ∀ {k n : ℕ}, m₀ ≤ k → k ≤ n →
      w_seq k n ≤ Real.exp (C_quad * S_54) * w_seq k k := fun {k n} hk hkn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have hind : ∀ j : ℕ, w_seq k (k + j) ≤
        Real.exp (∑ i ∈ Finset.Ico k (k + j), C_quad * (i : ℝ) ^ (-(5 / 4 : ℝ))) *
          w_seq k k := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hkj : k ≤ k + j := Nat.le_add_right k j
        have hst := hw_step hk hkj
        let α_j : ℝ := C_quad * ((k + j : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))
        have hα_exp : 1 + α_j ≤ Real.exp α_j := by linarith [Real.add_one_le_exp α_j]
        rw [← Nat.add_assoc]
        calc w_seq k (k + j + 1)
            ≤ Real.exp α_j *
                (Real.exp (∑ i ∈ Finset.Ico k (k + j), C_quad * (i : ℝ) ^ (-(5 / 4 : ℝ))) *
                  w_seq k k) :=
              hst.trans (mul_le_mul hα_exp ih (hw_nn k (k + j)) (Real.exp_pos _).le)
          _ = Real.exp (∑ i ∈ Finset.Ico k (k + (j + 1)), C_quad * (i : ℝ) ^ (-(5 / 4 : ℝ))) *
                w_seq k k := by
              rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hkj, Real.exp_add]; ring
    refine (hind d).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hw_nn k k))
    have hshift : ∑ i ∈ Finset.Ico k (k + d), C_quad * (i : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        ∑ i ∈ Finset.Ico k (k + d), C_quad * (1 / (((i - 1 : ℕ) : ℝ) + 1) ^ (5 / 4 : ℝ)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (lt_of_lt_of_le (by omega)
        (hf.eight_le_baseStep.trans (hm₀_bs.trans (hk.trans (Finset.mem_Ico.mp hi).1)))).le
      have hi_eq : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi1
      rw [hi_eq, Real.rpow_neg (Nat.cast_nonneg i), one_div]
    refine hshift.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hCq_pos.le
    have hinj : ∀ a ∈ Finset.Ico k (k + d), ∀ b ∈ Finset.Ico k (k + d),
        a - 1 = b - 1 → a = b := fun a ha b hb hab ↦ by
      have ha1 : 1 ≤ a := (lt_of_lt_of_le (by omega)
        (hf.eight_le_baseStep.trans (hm₀_bs.trans (hk.trans (Finset.mem_Ico.mp ha).1)))).le
      have hb1 : 1 ≤ b := (lt_of_lt_of_le (by omega)
        (hf.eight_le_baseStep.trans (hm₀_bs.trans (hk.trans (Finset.mem_Ico.mp hb).1)))).le
      omega
    have himg : (∑ i ∈ Finset.Ico k (k + d), 1 / (((i - 1 : ℕ) : ℝ) + 1) ^ (5 / 4 : ℝ)) =
        ∑ j ∈ (Finset.Ico k (k + d)).image (fun i : ℕ ↦ i - 1),
          1 / ((j : ℝ) + 1) ^ (5 / 4 : ℝ) :=
      (Finset.sum_image (f := fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ (5 / 4 : ℝ))
        (g := fun i : ℕ ↦ i - 1) hinj).symm
    rw [himg]
    exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) hsum_54
  let C_stop : ℝ := Real.exp (C_quad * S_54) * Real.exp ((N_pow : ℝ) * B_h)
  refine ⟨m₀, hm₀_bs, C_stop, by dsimp only [C_stop]; positivity, hMneg_int, fun {k n} hk hkn ↦ ?_⟩
  have hk_bs : baseStep c ≤ k := hm₀_bs.trans hk
  have hw_kk : w_seq k k ≤ Real.exp ((N_pow : ℝ) * B_h) * (k : ℝ) ^ ((N_pow : ℝ) / c) := by
    calc w_seq k k
        ≤ ∫ _ω in E_R k k, Real.exp ((N_pow : ℝ) * B_h) * (k : ℝ) ^ ((N_pow : ℝ) / c) ∂P :=
          setIntegral_mono_on (hMneg_int hk_bs).integrableOn
            (integrableOn_const (measure_ne_top P _)) (hER_meas k k) fun ω _ ↦ hMneg_ub hk_bs ω
      _ = P.real (E_R k k) * (Real.exp ((N_pow : ℝ) * B_h) * (k : ℝ) ^ ((N_pow : ℝ) / c)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (Real.exp ((N_pow : ℝ) * B_h) * (k : ℝ) ^ ((N_pow : ℝ) / c)) :=
          mul_le_mul ((measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
            probReal_univ) le_rfl (by positivity) zero_le_one
      _ = _ := one_mul _
  exact (hw_all hk hkn).trans ((mul_le_mul_of_nonneg_left hw_kk (Real.exp_pos _).le).trans_eq
    (by dsimp only [C_stop]; ring))

/-- Lemma 3.10 (label `lemme moment exponentiel h n`), uniform polynomial moment bound:
for all $\varepsilon > 0$ and $\alpha_0 > 0$,
$\sup_{n \ge n_0,\, \alpha \in [0, \alpha_0]} n^{-(\alpha + \varepsilon)}
\mathbb{E}[e^{\alpha \mathrm{h}_n}] < \infty$. -/
theorem bdd_integral_exp_mul_invWeightSum (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {ε α₀ : ℝ} (hε : 0 < ε) (hα₀ : 0 < α₀) :
    ∃ B ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ α ∈ Set.Icc (0 : ℝ) α₀,
      (1 / (n : ℝ) ^ (α + ε)) * (∫ ω, Real.exp (α * invWeightSum f c T n ω) ∂P) ≤ B := by
  have hc : 0 < c := (isBoundedWeight_iff.mp hf).1
  let N_pow : ℕ := ⌈2 * α₀⌉₊ + 2
  have hN_pos : 0 < (N_pow : ℝ) := by dsimp only [N_pow]; positivity
  let η : ℝ := min (1 / 2) (c * ε / (4 * (N_pow : ℝ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let R : ℝ := 2 * (Real.exp 1 / c) + 4 * (α₀ / c + 2) / η
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  obtain ⟨B_d, hBd_nn, hBd⟩ := hT.bdd_integral_exp_treeDepth_div hf h_erg
    (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  obtain ⟨B₀, hB₀_nn, hC₀⟩ := normProd_ofReal_asymptotic_O1 hf 0
  obtain ⟨B_h, _, hB_h⟩ := hf.invWeightSum_log_bounds
  obtain ⟨B_L, _, hBL⟩ := hT.bdd_integral_profileLaplace_zero_rpow hf h_erg
    (by positivity : 0 < 2 * α₀) (by positivity : 0 < 3 * ε / 2)
  obtain ⟨m₀, hm₀_bs, C_stop, hCstop_nn, hMneg_int, hw_stop⟩ :=
    hT.bdd_stopped_neg_moment hf h_erg N_pow hR_pos
  let A_R : ℕ → Set Ω := fun i ↦
    T i ⁻¹' {t : RecursiveTree i | (t.treeDepth : ℝ) ≤ R * Real.log (i : ℝ)}
  have hAR_meas_filt : ∀ i : ℕ, MeasurableSet[treeFiltration T i] (A_R i) :=
    fun i ↦ hT.measurable_tree_filtration i trivial
  let E_R : ℕ → ℕ → Set Ω := fun k m ↦ ⋂ i ∈ Finset.Icc k m, A_R i
  have hER_meas : ∀ k m : ℕ, MeasurableSet (E_R k m) := fun k m ↦
    (treeFiltration T).le m _
      (MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc k m)) fun i hi ↦
        (treeFiltration T).mono (Finset.mem_Icc.mp hi).2 _ (hAR_meas_filt i))
  let M_neg : ℕ → Ω → ℝ := fun m ω ↦ ((profileMartingale f c T m ω 0).re)⁻¹ ^ N_pow
  have hAR_compl_prob : ∀ {i : ℕ}, 1 ≤ i →
      P.real ((A_R i)ᶜ) ≤ B_d * (i : ℝ) ^ (Real.exp 1 / c - R / 2) := fun {i} hi1 ↦ by
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
    let X : Ω → ℝ := fun ω ↦
      Real.exp ((1 - 1 / 2) * ((T i ω).treeDepth : ℝ)) / (i : ℝ) ^ (Real.exp 1 / c)
    have hX_nn : ∀ ω, 0 ≤ X ω := fun _ ↦
      div_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hi_pos _).le
    have hX_int : Integrable X P :=
      (hT.integrable_comp_tree_hm i fun t ↦
        Real.exp ((1 - 1 / 2) * (t.treeDepth : ℝ))).div_const _
    let S_x : Set Ω := {ω | (i : ℝ) ^ (R / 2 - Real.exp 1 / c) ≤ X ω}
    have hm_Sx : MeasurableSet S_x := measurableSet_le measurable_const
      (((measurable_of_countable fun t : RecursiveTree i ↦
        Real.exp ((1 - 1 / 2) * (t.treeDepth : ℝ))).comp (hT.measurable_tree i)).div_const _)
    have hsub : (A_R i)ᶜ ⊆ S_x := fun ω hω ↦ by
      simp only [A_R, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hω
      rw [Set.mem_ofPred_eq]
      dsimp only [X]
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hi_pos _), ← Real.rpow_add hi_pos,
        sub_add_cancel, Real.rpow_def_of_pos hi_pos]
      refine Real.exp_le_exp.mpr ?_
      have hrew : Real.log (i : ℝ) * (R / 2) = (1 - 1 / 2) * (R * Real.log (i : ℝ)) := by ring
      linarith
    have hrp_pos : 0 < (i : ℝ) ^ (R / 2 - Real.exp 1 / c) := Real.rpow_pos_of_pos hi_pos _
    have hmarkov : (i : ℝ) ^ (R / 2 - Real.exp 1 / c) * P.real S_x ≤ B_d := by
      calc (i : ℝ) ^ (R / 2 - Real.exp 1 / c) * P.real S_x
          = ∫ _ω in S_x, (i : ℝ) ^ (R / 2 - Real.exp 1 / c) ∂P := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in S_x, X ω ∂P :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top P _)) hX_int.integrableOn
                hm_Sx fun _ hω ↦ hω
        _ ≤ ∫ ω, X ω ∂P := setIntegral_le_integral hX_int (Filter.Eventually.of_forall hX_nn)
        _ ≤ B_d := hBd i hi1
    calc P.real ((A_R i)ᶜ)
        ≤ P.real S_x := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ B_d / (i : ℝ) ^ (R / 2 - Real.exp 1 / c) := (le_div_iff₀' hrp_pos).mpr hmarkov
      _ = B_d * (i : ℝ) ^ (Real.exp 1 / c - R / 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hi_pos.le, neg_sub]
  have hn_large_ex : ∃ N_lg ≥ m₀, ∀ n ≥ N_lg,
      (m₀ : ℝ) + 2 ≤ (n : ℝ) ^ η ∧ ⌊(n : ℝ) ^ η⌋₊ ≤ n := by
    have ht_η : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ η) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
    obtain ⟨N_lg, hN_lg⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop (max m₀ 2)).and (ht_η.eventually_ge_atTop ((m₀ : ℝ) + 2)))
    refine ⟨N_lg, (le_max_left m₀ 2).trans (hN_lg N_lg le_rfl).1, fun n hn ↦ ?_⟩
    refine ⟨(hN_lg n hn).2, ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by
      have := (le_max_right m₀ 2).trans (hN_lg n hn).1; omega)
    have hle_n : (n : ℝ) ^ η ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hη_lt1.le
    exact Nat.floor_le_of_le hle_n
  obtain ⟨N_lg, _, hNlg⟩ := hn_large_ex
  let B_good : ℝ := Real.exp (α₀ * B₀) *
    ((1 / 2) * B_L + (1 / 2) * (1 + C_stop))
  let B_bad : ℝ := Real.exp (α₀ * B_h) * 2 * B_d * (2 : ℝ) ^ (R / 2 - Real.exp 1 / c)
  let B_init : ℝ := Real.exp (α₀ * ((1 / c) * Real.log ((N_lg : ℝ) + 1) + B_h))
  let B_tot : ℝ := max B_init (B_good + B_bad)
  refine ⟨B_tot, le_trans (Real.exp_pos _).le (le_max_left _ _), fun n hn_bs α hα ↦ ?_⟩
  have hn1_ge : (1 : ℝ) ≤ n := by
    exact_mod_cast (lt_of_lt_of_le (by omega) (hf.eight_le_baseStep.trans hn_bs)).le
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1_ge
  by_cases hn_lg : n < N_lg
  · have hpt_init : ∀ ω : Ω, Real.exp (α * invWeightSum f c T n ω) ≤ B_init := fun ω ↦ by
      dsimp only [B_init]
      refine Real.exp_le_exp.mpr ?_
      have hh_nn := invWeightSum_nonneg hf.pos c T n ω
      have hh_ub : invWeightSum f c T n ω ≤ (1 / c) * Real.log ((N_lg : ℝ) + 1) + B_h :=
        ((hB_h T hn_bs ω).2).trans (add_le_add
          (mul_le_mul_of_nonneg_left
            (Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ N_lg + 1)))
            (by positivity))
          le_rfl)
      exact (mul_le_mul_of_nonneg_right hα.2 hh_nn).trans
        (mul_le_mul_of_nonneg_left hh_ub hα₀.le)
    have hm_exp := ((Real.continuous_exp.measurable.comp
      ((measurable_const (a := α)).mul (hT.measurable_invWeightSum_filtration c n))).mono
        ((treeFiltration T).le n) le_rfl).stronglyMeasurable
    have hint_exp : Integrable (fun ω ↦ Real.exp (α * invWeightSum f c T n ω)) P :=
      (MemLp.of_bound hm_exp.aestronglyMeasurable B_init
        (Filter.Eventually.of_forall fun ω ↦ by
          simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hpt_init ω)).integrable le_rfl
    have hint_le : ∫ ω, Real.exp (α * invWeightSum f c T n ω) ∂P ≤ B_init := by
      calc ∫ ω, Real.exp (α * invWeightSum f c T n ω) ∂P
          ≤ ∫ _ω, B_init ∂P := integral_mono hint_exp (integrable_const B_init) hpt_init
        _ = B_init := by simp
    have hrpow_le1 : 1 / (n : ℝ) ^ (α + ε) ≤ 1 := by
      rw [one_div]
      exact inv_le_one_of_one_le₀
        (Real.one_le_rpow hn1_ge (add_nonneg hα.1 hε.le))
    exact (mul_le_mul hrpow_le1 hint_le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      zero_le_one).trans (by rw [one_mul]; exact le_max_left _ _)
  · push Not at hn_lg
    obtain ⟨hm0_le_nη, hkn_le_n⟩ := hNlg n hn_lg
    let k_n : ℕ := ⌊(n : ℝ) ^ η⌋₊
    have hkn_ge_m0 : m₀ ≤ k_n := Nat.le_floor (by linarith)
    have hkn_ge_bs : baseStep c ≤ k_n := hm₀_bs.trans hkn_ge_m0
    have hkn_half : (1 / 2) * (n : ℝ) ^ η ≤ (k_n : ℝ) := by
      have hlt : (n : ℝ) ^ η - 1 < (k_n : ℝ) := Nat.sub_one_lt_floor _
      have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ η := by linarith [show (0 : ℝ) ≤ m₀ from Nat.cast_nonneg m₀]
      linarith
    have hint_exp : Integrable (fun ω ↦ Real.exp (α * invWeightSum f c T n ω)) P := by
      let E_sup : ℝ := Real.exp (α₀ * ((1 / c) * Real.log (n : ℝ) + B_h))
      have hm_e := ((Real.continuous_exp.measurable.comp
        ((measurable_const (a := α)).mul (hT.measurable_invWeightSum_filtration c n))).mono
          ((treeFiltration T).le n) le_rfl).stronglyMeasurable
      refine (MemLp.of_bound hm_e.aestronglyMeasurable
        E_sup (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hα.2
        (invWeightSum_nonneg hf.pos c T n ω)).trans
        (mul_le_mul_of_nonneg_left (hB_h T hn_bs ω).2 hα₀.le))
    have hsplit_int : ∫ ω, Real.exp (α * invWeightSum f c T n ω) ∂P =
        (∫ ω in E_R k_n n, Real.exp (α * invWeightSum f c T n ω) ∂P) +
          ∫ ω in (E_R k_n n)ᶜ, Real.exp (α * invWeightSum f c T n ω) ∂P :=
      (integral_add_compl (hER_meas k_n n) hint_exp).symm
    have hbad_bound : (1 / (n : ℝ) ^ (α + ε)) *
        (∫ ω in (E_R k_n n)ᶜ, Real.exp (α * invWeightSum f c T n ω) ∂P) ≤ B_bad := by
      have hexp_bad : ∀ ω : Ω, Real.exp (α * invWeightSum f c T n ω) ≤
          Real.exp (α₀ * B_h) * (n : ℝ) ^ (α₀ / c) := fun ω ↦ by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := (mul_le_mul_of_nonneg_right hα.2
          (invWeightSum_nonneg hf.pos c T n ω)).trans
          (mul_le_mul_of_nonneg_left (hB_h T hn_bs ω).2 hα₀.le)
        linarith [show α₀ * ((1 / c) * Real.log (n : ℝ) + B_h) =
          α₀ * B_h + Real.log (n : ℝ) * (α₀ / c) by ring]
      have hcompl_eq : (E_R k_n n)ᶜ = ⋃ i ∈ Finset.Icc k_n n, (A_R i)ᶜ := by
        ext ω; simp [E_R]
      have hprob_compl : P.real ((E_R k_n n)ᶜ) ≤
          2 * B_d * (2 : ℝ) ^ (R / 2 - Real.exp 1 / c) * (n : ℝ) ^ (-α₀ / c) := by
        have hunion : P ((E_R k_n n)ᶜ) ≤ ∑ i ∈ Finset.Icc k_n n, P ((A_R i)ᶜ) := by
          rw [hcompl_eq]; exact measure_biUnion_finset_le _ _
        have hsum_ne_top : (∑ i ∈ Finset.Icc k_n n, P ((A_R i)ᶜ)) ≠ ⊤ :=
          ENNReal.sum_lt_top.mpr (fun _ _ ↦ measure_lt_top P _) |>.ne
        have hreal_union : P.real ((E_R k_n n)ᶜ) ≤
            ∑ i ∈ Finset.Icc k_n n, P.real ((A_R i)ᶜ) := by
          rw [measureReal_def]
          exact (ENNReal.toReal_mono hsum_ne_top hunion).trans_eq (by
            rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
            rfl)
        have hexp_neg : Real.exp 1 / c - R / 2 < 0 := by
          dsimp only [R]
          have : 0 < 4 * (α₀ / c + 2) / η := by positivity
          linarith
        have hterm_le : ∀ i ∈ Finset.Icc k_n n, P.real ((A_R i)ᶜ) ≤
            B_d * (k_n : ℝ) ^ (Real.exp 1 / c - R / 2) := fun i hi ↦ by
          have hi_ge_kn : k_n ≤ i := (Finset.mem_Icc.mp hi).1
          have hi1 : 1 ≤ i := (lt_of_lt_of_le (by omega)
            (hf.eight_le_baseStep.trans (hkn_ge_bs.trans hi_ge_kn))).le
          have hkn_pos : (0 : ℝ) < k_n :=
            Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hf.eight_le_baseStep.trans hkn_ge_bs))
          exact (hAR_compl_prob hi1).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hkn_pos (Nat.cast_le.mpr hi_ge_kn) hexp_neg.le) hBd_nn)
        have hkn_rpow_le : (k_n : ℝ) ^ (Real.exp 1 / c - R / 2) ≤
            (2 : ℝ) ^ (R / 2 - Real.exp 1 / c) * (n : ℝ) ^ (η * (Real.exp 1 / c - R / 2)) := by
          have hhalf_pos : 0 < (1 / 2) * (n : ℝ) ^ η := by positivity
          calc (k_n : ℝ) ^ (Real.exp 1 / c - R / 2)
              ≤ ((1 / 2) * (n : ℝ) ^ η) ^ (Real.exp 1 / c - R / 2) :=
                Real.rpow_le_rpow_of_nonpos hhalf_pos hkn_half hexp_neg.le
            _ = (2 : ℝ) ^ (R / 2 - Real.exp 1 / c) *
                  (n : ℝ) ^ (η * (Real.exp 1 / c - R / 2)) := by
                rw [Real.mul_rpow (by norm_num) (by positivity),
                  show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
                  ← Real.rpow_neg zero_le_two, neg_sub, ← Real.rpow_mul hn_pos.le]
        have hcard_le : ((Finset.Icc k_n n).card : ℝ) ≤ 2 * (n : ℝ) := by
          rw [Nat.card_Icc]
          have : (n + 1 - k_n : ℕ) ≤ n + 1 := Nat.sub_le _ _
          have h1 : ((n + 1 - k_n : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
          linarith
        have hexp_R_le : 1 + η * (Real.exp 1 / c - R / 2) ≤ -α₀ / c := by
          have hηR : η * (Real.exp 1 / c - R / 2) = -2 * (α₀ / c) - 4 := by
            dsimp only [R]; field_simp [hη_pos.ne']; ring
          have hαc_nn : 0 ≤ α₀ / c := by positivity
          rw [hηR, neg_div]
          linarith
        calc P.real ((E_R k_n n)ᶜ)
            ≤ ∑ _i ∈ Finset.Icc k_n n, B_d * (k_n : ℝ) ^ (Real.exp 1 / c - R / 2) :=
              hreal_union.trans (Finset.sum_le_sum hterm_le)
          _ = ((Finset.Icc k_n n).card : ℝ) * (B_d * (k_n : ℝ) ^ (Real.exp 1 / c - R / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (n : ℝ)) *
                (B_d * ((2 : ℝ) ^ (R / 2 - Real.exp 1 / c) *
                  (n : ℝ) ^ (η * (Real.exp 1 / c - R / 2)))) :=
              mul_le_mul hcard_le
                (mul_le_mul_of_nonneg_left hkn_rpow_le hBd_nn) (by positivity) (by positivity)
          _ = 2 * B_d * (2 : ℝ) ^ (R / 2 - Real.exp 1 / c) *
                (n : ℝ) ^ (1 + η * (Real.exp 1 / c - R / 2)) := by
              have hm : (n : ℝ) * (n : ℝ) ^ (η * (Real.exp 1 / c - R / 2)) =
                  (n : ℝ) ^ (1 + η * (Real.exp 1 / c - R / 2)) := by
                rw [Real.rpow_add hn_pos, Real.rpow_one]
              calc _ = 2 * B_d * (2 : ℝ) ^ (R / 2 - Real.exp 1 / c) *
                    ((n : ℝ) * (n : ℝ) ^ (η * (Real.exp 1 / c - R / 2))) := by ring
                _ = _ := by rw [hm]
          _ ≤ 2 * B_d * (2 : ℝ) ^ (R / 2 - Real.exp 1 / c) * (n : ℝ) ^ (-α₀ / c) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hn1_ge hexp_R_le) (by positivity)
      have hint_c : ∫ ω in (E_R k_n n)ᶜ, Real.exp (α * invWeightSum f c T n ω) ∂P ≤
          Real.exp (α₀ * B_h) * (n : ℝ) ^ (α₀ / c) * P.real ((E_R k_n n)ᶜ) := by
        calc ∫ ω in (E_R k_n n)ᶜ, Real.exp (α * invWeightSum f c T n ω) ∂P
            ≤ ∫ _ω in (E_R k_n n)ᶜ, Real.exp (α₀ * B_h) * (n : ℝ) ^ (α₀ / c) ∂P :=
              setIntegral_mono_on hint_exp.integrableOn (integrableOn_const (measure_ne_top P _))
                (hER_meas k_n n).compl fun ω _ ↦ hexp_bad ω
          _ = Real.exp (α₀ * B_h) * (n : ℝ) ^ (α₀ / c) * P.real ((E_R k_n n)ᶜ) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hrp_le1 : 1 / (n : ℝ) ^ (α + ε) ≤ 1 := by
        rw [one_div]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1_ge (add_nonneg hα.1 hε.le))
      calc (1 / (n : ℝ) ^ (α + ε)) *
              (∫ ω in (E_R k_n n)ᶜ, Real.exp (α * invWeightSum f c T n ω) ∂P)
          ≤ 1 * (Real.exp (α₀ * B_h) * (n : ℝ) ^ (α₀ / c) *
              (2 * B_d * (2 : ℝ) ^ (R / 2 - Real.exp 1 / c) * (n : ℝ) ^ (-α₀ / c))) :=
            mul_le_mul hrp_le1
              (hint_c.trans (mul_le_mul_of_nonneg_left hprob_compl (by positivity)))
              (setIntegral_nonneg (hER_meas k_n n).compl fun _ _ ↦ (Real.exp_pos _).le) zero_le_one
        _ = B_bad := by
            have hcancel : (n : ℝ) ^ (α₀ / c) * (n : ℝ) ^ (-α₀ / c) = 1 := by
              rw [← Real.rpow_add hn_pos, neg_div, add_neg_cancel, Real.rpow_zero]
            calc _ = B_bad * ((n : ℝ) ^ (α₀ / c) * (n : ℝ) ^ (-α₀ / c)) := by
                  dsimp only [B_bad]; ring
              _ = B_bad := by rw [hcancel, mul_one]
    have hgood_bound : (1 / (n : ℝ) ^ (α + ε)) *
        (∫ ω in E_R k_n n, Real.exp (α * invWeightSum f c T n ω) ∂P) ≤ B_good := by
      have h2α_le : 2 * α ≤ (N_pow : ℝ) := by
        have hceil : 2 * α₀ ≤ (⌈2 * α₀⌉₊ : ℝ) := Nat.le_ceil _
        dsimp only [N_pow]; push_cast; linarith [hα.2]
      have hpt_good : ∀ ω : Ω, (1 / (n : ℝ) ^ (α + ε)) *
          Real.exp (α * invWeightSum f c T n ω) ≤
          Real.exp (α₀ * B₀) *
            ((1 / 2) * ((1 / (n : ℝ) ^ (2 * α + 3 * ε / 2)) *
              ((T n ω).profileLaplace f 0).re ^ (2 * α)) +
              (1 / 2) * ((n : ℝ) ^ (-(ε / 2)) * (1 + M_neg n ω))) := fun ω ↦ by
        obtain ⟨r, hr_lb, _, hC_eq⟩ := hC₀ T ω hn_bs 0 le_rfl
        rw [Real.exp_zero, one_mul, Complex.ofReal_zero] at hC_eq
        have hM_pos : 0 < (profileMartingale f c T n ω 0).re := by
          simpa using profileMartingale_real_pos hf.pos c T n ω 0
        have hL_pos : 0 < ((T n ω).profileLaplace f 0).re := by
          simpa using (T n ω).profileLaplace_real_pos f 0
        have hh_le_C : Real.exp (invWeightSum f c T n ω) ≤
            Real.exp B₀ * (((T n ω).profileLaplace f 0).re *
              ((profileMartingale f c T n ω 0).re)⁻¹) := by
          have h1 : Real.exp (invWeightSum f c T n ω) ≤
              Real.exp B₀ * (normProd f c T n ω 0).re := by
            rw [hC_eq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          have h2 : (normProd f c T n ω 0).re =
              ((T n ω).profileLaplace f 0).re * ((profileMartingale f c T n ω 0).re)⁻¹ := by
            rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re,
              Complex.ofReal_zero, inv_div, mul_div_cancel₀ _ hL_pos.ne']
          rwa [h2] at h1
        exact exp_good_pointwise_bound hn_pos hB₀_nn hα h2α_le hL_pos hM_pos hh_le_C
      have hint_L2α : Integrable (fun ω ↦ ((T n ω).profileLaplace f 0).re ^ (2 * α)) P :=
        hT.integrable_comp_tree_hm n fun t ↦ (t.profileLaplace f 0).re ^ (2 * α)
      have term1_int : Integrable
          (fun ω ↦ (1 / 2) * ((1 / (n : ℝ) ^ (2 * α + 3 * ε / 2)) *
            ((T n ω).profileLaplace f 0).re ^ (2 * α))) P :=
        (hint_L2α.const_mul _).const_mul _
      have hm_add : Integrable (fun ω ↦ 1 + M_neg n ω) P :=
        (integrable_const (1 : ℝ)).add (hMneg_int hn_bs)
      have term2_int : Integrable
          (fun ω ↦ (1 / 2) * ((n : ℝ) ^ (-(ε / 2)) * (1 + M_neg n ω))) P :=
        (hm_add.const_mul _).const_mul _
      have hint_rhs : IntegrableOn (fun ω ↦ Real.exp (α₀ * B₀) *
          ((1 / 2) * ((1 / (n : ℝ) ^ (2 * α + 3 * ε / 2)) *
            ((T n ω).profileLaplace f 0).re ^ (2 * α)) +
            (1 / 2) * ((n : ℝ) ^ (-(ε / 2)) * (1 + M_neg n ω)))) (E_R k_n n) P :=
        ((term1_int.add term2_int).const_mul _).integrableOn
      have hmono := setIntegral_mono_on (hint_exp.const_mul _).integrableOn hint_rhs
        (hER_meas k_n n) fun ω _ ↦ hpt_good ω
      rw [integral_const_mul] at hmono
      have hset_L : (1 / (n : ℝ) ^ (2 * α + 3 * ε / 2)) *
          (∫ ω in E_R k_n n, ((T n ω).profileLaplace f 0).re ^ (2 * α) ∂P) ≤ B_L := by
        have hle_full : ∫ ω in E_R k_n n, ((T n ω).profileLaplace f 0).re ^ (2 * α) ∂P ≤
            ∫ ω, ((T n ω).profileLaplace f 0).re ^ (2 * α) ∂P :=
          setIntegral_le_integral hint_L2α (Filter.Eventually.of_forall fun ω ↦
            Real.rpow_nonneg (by simpa using ((T n ω).profileLaplace_real_pos f 0).le) _)
        exact (mul_le_mul_of_nonneg_left hle_full (by positivity)).trans
          (hBL n (by have := hf.eight_le_baseStep; omega) (2 * α)
            ⟨by linarith [hα.1], by linarith [hα.2]⟩)
      have hset_M : (n : ℝ) ^ (-(ε / 2)) *
          (∫ ω in E_R k_n n, (1 + M_neg n ω) ∂P) ≤ 1 + C_stop := by
        rw [integral_add (integrableOn_const (measure_ne_top P _))
            (hMneg_int hn_bs).integrableOn,
          setIntegral_const, smul_eq_mul, mul_one, mul_add]
        have hP1 : P.real (E_R k_n n) ≤ 1 :=
          (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
        have hrp1 : (n : ℝ) ^ (-(ε / 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hn1_ge (by linarith)
        have ht1 : (n : ℝ) ^ (-(ε / 2)) * P.real (E_R k_n n) ≤ 1 :=
          (mul_le_mul hrp1 hP1 measureReal_nonneg zero_le_one).trans_eq (mul_one 1)
        have hkn_le_nη : (k_n : ℝ) ≤ (n : ℝ) ^ η := Nat.floor_le (by positivity)
        have hexp_η : η * ((N_pow : ℝ) / c) ≤ ε / 4 := by
          have hη_le : η ≤ c * ε / (4 * (N_pow : ℝ)) := min_le_right _ _
          have hm := mul_le_mul_of_nonneg_right hη_le (show 0 ≤ (N_pow : ℝ) / c by positivity)
          have hs : (c * ε / (4 * (N_pow : ℝ))) * ((N_pow : ℝ) / c) = ε / 4 := by
            field_simp [hc.ne', hN_pos.ne']
          rwa [hs] at hm
        have hw_n : (∫ ω in E_R k_n n, M_neg n ω ∂P) ≤ C_stop * (n : ℝ) ^ (ε / 4) := by
          calc (∫ ω in E_R k_n n, M_neg n ω ∂P)
              ≤ C_stop * (k_n : ℝ) ^ ((N_pow : ℝ) / c) := hw_stop hkn_ge_m0 hkn_le_n
            _ ≤ C_stop * ((n : ℝ) ^ η) ^ ((N_pow : ℝ) / c) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg k_n) hkn_le_nη (by positivity)) hCstop_nn
            _ ≤ C_stop * (n : ℝ) ^ (ε / 4) := by
                rw [← Real.rpow_mul hn_pos.le]
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hn1_ge hexp_η) hCstop_nn
        have hprod_n : (n : ℝ) ^ (-(ε / 2)) * (n : ℝ) ^ (ε / 4) ≤ 1 := by
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos hn1_ge (by linarith)
        have ht2 : (n : ℝ) ^ (-(ε / 2)) * (∫ ω in E_R k_n n, M_neg n ω ∂P) ≤ C_stop := by
          calc (n : ℝ) ^ (-(ε / 2)) * (∫ ω in E_R k_n n, M_neg n ω ∂P)
              ≤ (n : ℝ) ^ (-(ε / 2)) * (C_stop * (n : ℝ) ^ (ε / 4)) :=
                mul_le_mul_of_nonneg_left hw_n (by positivity)
            _ = C_stop * ((n : ℝ) ^ (-(ε / 2)) * (n : ℝ) ^ (ε / 4)) := by ring
            _ ≤ C_stop * 1 := mul_le_mul_of_nonneg_left hprod_n hCstop_nn
            _ = C_stop := mul_one _
        exact add_le_add ht1 ht2
      refine hmono.trans ?_
      rw [integral_const_mul, integral_add term1_int.integrableOn term2_int.integrableOn,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp only [B_good]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hset_L (by norm_num))
          (mul_le_mul_of_nonneg_left hset_M (by norm_num)))
        (Real.exp_pos _).le
    rw [hsplit_int, mul_add]
    exact (add_le_add hgood_bound hbad_bound).trans (le_max_right _ _)

/-- Lemma 3.10 (label `lemme moment exponentiel h n`), logarithmic equivalence:
$\log \mathbb{E}[e^{\mathrm{h}_n}] / \log n \to 1$ as $n \to \infty$. -/
theorem tendsto_log_integral_exp_invWeightSum (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (∫ ω, Real.exp (invWeightSum f c T n ω) ∂P) / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B_ub, _, hBub⟩ := hT.bdd_integral_exp_mul_invWeightSum hf h_erg
    (half_pos hε) zero_lt_one
  have ht_in_meas : TendstoInMeasure P
      (fun n : ℕ ↦ fun ω : Ω ↦ invWeightSum f c T n ω / Real.log (n : ℝ))
      Filter.atTop (fun _ ↦ (1 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (((hT.measurable_invWeightSum_filtration c n).mono
        ((treeFiltration T).le n) le_rfl).div_const _).stronglyMeasurable.aestronglyMeasurable)
      (hT.ae_tendsto_invWeightSum_div_log hf h_erg)
  have hev_prob := tendstoInMeasure_iff_norm.mp ht_in_meas (ε / 2) (half_pos hε)
  have hev_half : ∀ᶠ (n : ℕ) in Filter.atTop,
      P {ω | ε / 2 ≤ |invWeightSum f c T n ω / Real.log (n : ℝ) - 1|} < (1 / 2 : ℝ≥0∞) := by
    simpa [Real.norm_eq_abs] using (tendsto_order.mp hev_prob).2 (1 / 2) (by norm_num)
  have ht_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_c1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (B_ub + 1) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop ht_log
  have ht_c2 : Filter.Tendsto (fun n : ℕ ↦ Real.log 2 / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop ht_log
  filter_upwards [Filter.eventually_ge_atTop (max (baseStep c) 2), hev_half,
    (tendsto_order.mp ht_c1).2 (ε / 2) (half_pos hε),
    (tendsto_order.mp ht_c2).2 (ε / 2) (half_pos hε)] with n hn hP_lt hc1 hc2
  have hn_bs : baseStep c ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  obtain ⟨B_h, _, hB_h⟩ := hf.invWeightSum_log_bounds
  have hint_exp : Integrable (fun ω ↦ Real.exp (invWeightSum f c T n ω)) P := by
    have hm_e := ((Real.continuous_exp.measurable.comp
      (hT.measurable_invWeightSum_filtration c n)).mono
        ((treeFiltration T).le n) le_rfl).stronglyMeasurable
    refine (MemLp.of_bound hm_e.aestronglyMeasurable
      (Real.exp ((1 / c) * Real.log (n : ℝ) + B_h))
      (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hB_h T hn_bs ω).2
  have hI_ub : ∫ ω, Real.exp (invWeightSum f c T n ω) ∂P ≤
      (B_ub + 1) * (n : ℝ) ^ (1 + ε / 2) := by
    have h := hBub n hn_bs 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_mul] at h
    have hrp := Real.rpow_pos_of_pos hn_pos (1 + ε / 2)
    rw [one_div, inv_mul_le_iff₀ hrp] at h
    linarith
  let G_ev : Set Ω := {ω | (1 - ε / 2) * Real.log (n : ℝ) ≤ invWeightSum f c T n ω}
  have hm_G : MeasurableSet G_ev := measurableSet_le measurable_const
    ((hT.measurable_invWeightSum_filtration c n).mono ((treeFiltration T).le n) le_rfl)
  have hcompl_sub : G_evᶜ ⊆ {ω | ε / 2 ≤ |invWeightSum f c T n ω / Real.log (n : ℝ) - 1|} :=
    fun ω hω ↦ by
      simp only [G_ev, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      have hdiv := (div_lt_iff₀ hlog_pos).mpr hω
      exact le_trans (by linarith) (neg_le_abs _)
  have hPG_ge : (1 / 2 : ℝ) ≤ P.real G_ev := by
    have hPc_lt : P (G_evᶜ) < (1 / 2 : ℝ≥0∞) := (measure_mono hcompl_sub).trans_lt hP_lt
    have hPc_real : P.real (G_evᶜ) < 1 / 2 := by
      rw [measureReal_def]
      have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top P _) (by norm_num)).mpr hPc_lt
      simpa using hlt
    have hsum : P.real G_ev + P.real (G_evᶜ) = 1 := probReal_add_probReal_compl hm_G
    linarith
  have hI_lb : (1 / 2) * (n : ℝ) ^ (1 - ε / 2) ≤ ∫ ω, Real.exp (invWeightSum f c T n ω) ∂P := by
    calc (1 / 2) * (n : ℝ) ^ (1 - ε / 2)
        ≤ P.real G_ev * (n : ℝ) ^ (1 - ε / 2) :=
          mul_le_mul_of_nonneg_right hPG_ge (by positivity)
      _ = ∫ _ω in G_ev, (n : ℝ) ^ (1 - ε / 2) ∂P := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω in G_ev, Real.exp (invWeightSum f c T n ω) ∂P := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top P _)) hint_exp.integrableOn
            hm_G fun ω hω ↦ ?_
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
          exact Real.exp_le_exp.mpr hω
      _ ≤ ∫ ω, Real.exp (invWeightSum f c T n ω) ∂P :=
          setIntegral_le_integral hint_exp (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hI_pos : 0 < ∫ ω, Real.exp (invWeightSum f c T n ω) ∂P :=
    lt_of_lt_of_le (by positivity) hI_lb
  have hlog_ub : Real.log (∫ ω, Real.exp (invWeightSum f c T n ω) ∂P) / Real.log (n : ℝ) <
      1 + ε := by
    have h := Real.log_le_log hI_pos hI_ub
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos] at h
    have hdiv := (div_le_div_iff_of_pos_right hlog_pos).mpr h
    have hsplit : (Real.log (B_ub + 1) + (1 + ε / 2) * Real.log (n : ℝ)) / Real.log (n : ℝ) =
        Real.log (B_ub + 1) / Real.log (n : ℝ) + 1 + ε / 2 := by
      field_simp [hlog_pos.ne']; ring
    rw [hsplit] at hdiv
    linarith
  have hlog_lb : 1 - ε <
      Real.log (∫ ω, Real.exp (invWeightSum f c T n ω) ∂P) / Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hI_lb
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne',
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, Real.log_rpow hn_pos] at h
    have hdiv := (div_le_div_iff_of_pos_right hlog_pos).mpr h
    have hsplit : (-Real.log 2 + (1 - ε / 2) * Real.log (n : ℝ)) / Real.log (n : ℝ) =
        1 - ε / 2 - Real.log 2 / Real.log (n : ℝ) := by
      field_simp [hlog_pos.ne']; ring
    rw [hsplit] at hdiv
    linarith
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end HarmonicMoments

end IsDepthWeightedTreeProcess

end Papers.arxiv_2607_05366
