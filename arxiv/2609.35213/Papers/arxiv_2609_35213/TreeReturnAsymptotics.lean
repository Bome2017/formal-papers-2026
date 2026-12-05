module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import Papers.arxiv_2609_35213.Defs
public import Papers.arxiv_2609_35213.TreeGeneratingFunctions
public import Papers.arxiv_2609_35213.TreeRenewal
public import Papers.arxiv_2609_35213.TreeReturns

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Regular Tree Return Asymptotics and Uniform Two-Sided Bounds

This module completes the proof of the regular-tree generating function, escape, asymptotic, and
uniform two-sided return-bound lemma (`\label{lem:tree}`) of Itai Benjamini, *Very sharp distance
and range transitions for random walk bridges on Ramanujan graphs* (`arXiv:2609.35213`):

* **Sharp Wallis squeeze for normalized Catalan coefficients**:
  Combining `treeCatalanCoeff_eq_centralBinom_div` with the two-sided Wallis central binomial
  bounds from `PaperLib.Combinatorics.Enumerative.CentralBinomial` proves
  $c_j \cdot 2 \sqrt{\pi} j^{3/2} \to 1$ as $j \to \infty$.
* **Geometric-Catalan tail asymptotics along even times**:
  Using monotonicity of $c_j$ (`treeCatalanCoeff_le_of_le`) and the exact tail series
  `hasSum_treeReturnProb_two_mul_tail`, a geometric-series upper bound and truncated-$K$ lower
  bound establish $t_m \sim b_D m^{-3/2} \rho^m$ and $f_{\mathbb{T}}(m) \sim \alpha^2 t_m$ as
  $m = 2n \to \infty$.
* **Uniform global two-sided bounds on even return probabilities**:
  Explicit positive constants $0 < c_D \le C_D$ depending only on $D$ satisfy
  $c_D \rho^m / (m + 1)^{3/2} \le t_m \le C_D \rho^m / (m + 1)^{3/2}$ for all even $m \ge 0$.

## Main declarations

* `Papers.«arxiv-2609.35213».tendsto_treeCatalanCoeff_mul`: exact Wallis asymptotic
  $c_j \cdot (2 \sqrt{\pi} j^{3/2}) \to 1$.
* `Papers.«arxiv-2609.35213».treeReturnProb_even_asymptotic`: even-step return asymptotic
  $t_{2n} / (b_D (2n)^{-3/2} \rho^{2n}) \to 1$.
* `Papers.«arxiv-2609.35213».treeFirstReturnProb_two_mul_asymptotic`,
  `Papers.«arxiv-2609.35213».treeFirstReturnProb_even_asymptotic`: even-step first-return
  asymptotic $f_{\mathbb{T}}(2n) / (\alpha^2 t_{2n}) \to 1$.
* `Papers.«arxiv-2609.35213».exists_treeReturnProb_even_bounds`,
  `Papers.«arxiv-2609.35213».treeReturnProb_even_pos`: uniform global two-sided bounds and strict
  positivity for `treeReturnProb D m` across all even $m \ge 0$.
* `Papers.«arxiv-2609.35213».lemma_tree`: consolidated statement of `\label{lem:tree}` packaging
  `\label{eq:treegf}`, `\label{eq:escapes}`, `\label{eq:treeasymptotic}`, and
  `\label{eq:treebounds}`.

## Source correspondence

Corresponds to Section 3 (`\label{lem:tree}`, including `\label{eq:treegf}`, `\label{eq:escapes}`,
`\label{eq:treeasymptotic}`, and `\label{eq:treebounds}`) of
`R-bridges.tex` (`arXiv:2609.35213`), proved in Lean under standard
Lean axioms.

-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. Wallis Two-Sided Bounds and Asymptotics for `treeCatalanCoeff` -/

section CatalanAsymptotics

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow (by positivity), zero_mul]
  · rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by ring, Real.rpow_add hx_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma treeCatalanCoeff_le_inv_sqrt_pi_mul {j : ℕ} (hj : 1 ≤ j) :
    treeCatalanCoeff j ≤ 1 / (Real.sqrt (Real.pi * (j : ℝ)) * (2 * (j : ℝ) - 1)) := by
  have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  have hodd_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  have hden_pos : (0 : ℝ) < (4 : ℝ) ^ j * (2 * (j : ℝ) - 1) := mul_pos h4_pos hodd_pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (Real.pi * (j : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by linarith))
  rw [treeCatalanCoeff_eq_centralBinom_div hj]
  have hub := div_le_div_of_nonneg_right (Nat.two_mul_choose_le_four_pow_div_sqrt_pi_mul hj)
    hden_pos.le
  refine hub.trans_eq ?_
  field_simp [h4_pos.ne', hodd_pos.ne', hsqrt_pos.ne']

private lemma inv_sqrt_pi_add_half_mul_le_treeCatalanCoeff {j : ℕ} (hj : 1 ≤ j) :
    1 / (Real.sqrt (Real.pi * ((j : ℝ) + 1 / 2)) * (2 * (j : ℝ) - 1)) ≤ treeCatalanCoeff j := by
  have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  have hodd_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  have hden_pos : (0 : ℝ) < (4 : ℝ) ^ j * (2 * (j : ℝ) - 1) := mul_pos h4_pos hodd_pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (Real.pi * ((j : ℝ) + 1 / 2)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity))
  rw [treeCatalanCoeff_eq_centralBinom_div hj]
  have hlb := div_le_div_of_nonneg_right (Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose j).le
    hden_pos.le
  refine (?_ : _ = _).trans_le hlb
  field_simp [h4_pos.ne', hodd_pos.ne', hsqrt_pos.ne']

private lemma treeCatalanCoeff_mul_upper {j : ℕ} (hj : 1 ≤ j) :
    treeCatalanCoeff j * ((2 * Real.sqrt Real.pi) * (j : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) := by
  have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < j := by linarith
  have hodd_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  have hsqrt_pi : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_j : (0 : ℝ) < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj_pos
  have hfactor_nonneg : 0 ≤ (2 * Real.sqrt Real.pi) * (j : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hub := mul_le_mul_of_nonneg_right (treeCatalanCoeff_le_inv_sqrt_pi_mul hj) hfactor_nonneg
  refine hub.trans_eq ?_
  rw [rpow_three_halves_eq_mul_sqrt hj_pos.le, Real.sqrt_mul Real.pi_pos.le]
  field_simp [hodd_pos.ne', hsqrt_pi.ne', hsqrt_j.ne']

private lemma treeCatalanCoeff_mul_lower {j : ℕ} (hj : 1 ≤ j) :
    Real.sqrt ((j : ℝ) / ((j : ℝ) + 1 / 2)) ≤
      treeCatalanCoeff j * ((2 * Real.sqrt Real.pi) * (j : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < j := by linarith
  have hodd_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  have hsqrt_pi : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_jh : (0 : ℝ) < Real.sqrt ((j : ℝ) + 1 / 2) := Real.sqrt_pos.mpr (by positivity)
  have hfactor_nonneg : 0 ≤ (2 * Real.sqrt Real.pi) * (j : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hlb := mul_le_mul_of_nonneg_right (inv_sqrt_pi_add_half_mul_le_treeCatalanCoeff hj)
    hfactor_nonneg
  refine (?_ : Real.sqrt ((j : ℝ) / ((j : ℝ) + 1 / 2)) ≤ _).trans hlb
  rw [rpow_three_halves_eq_mul_sqrt hj_pos.le, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_div hj_pos.le]
  have hratio_ge_one : 1 ≤ (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) := by
    rw [one_le_div hodd_pos]
    linarith
  have halg :
      1 / (Real.sqrt Real.pi * Real.sqrt ((j : ℝ) + 1 / 2) * (2 * (j : ℝ) - 1)) *
          (2 * Real.sqrt Real.pi * ((j : ℝ) * Real.sqrt (j : ℝ))) =
        ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) *
          (Real.sqrt (j : ℝ) / Real.sqrt ((j : ℝ) + 1 / 2)) := by
    field_simp [hodd_pos.ne', hsqrt_pi.ne', hsqrt_jh.ne']
  rw [halg]
  exact le_mul_of_one_le_left (by positivity) hratio_ge_one

private lemma tendsto_two_mul_div_two_mul_sub_one :
    Tendsto (fun j : ℕ ↦ (2 * (j : ℝ)) / (2 * (j : ℝ) - 1)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) - 1 / (2 * (j : ℝ))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  rw [sub_zero] at hinv
  have hrec : Tendsto (fun j : ℕ ↦ ((1 : ℝ) - 1 / (2 * (j : ℝ)))⁻¹) atTop (𝓝 (1⁻¹)) :=
    hinv.inv₀ one_ne_zero
  rw [inv_one] at hrec
  refine hrec.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj2_ne : (2 * (j : ℝ)) ≠ 0 := by linarith
  have hodd_ne : (2 * (j : ℝ) - 1) ≠ 0 := by linarith
  field_simp [hj2_ne, hodd_ne]

private lemma tendsto_sqrt_div_add_half :
    Tendsto (fun j : ℕ ↦ Real.sqrt ((j : ℝ) / ((j : ℝ) + 1 / 2))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) + 1 / (2 * (j : ℝ))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  rw [add_zero] at hinv
  have hrec : Tendsto (fun j : ℕ ↦ ((1 : ℝ) + 1 / (2 * (j : ℝ)))⁻¹) atTop (𝓝 (1⁻¹)) :=
    hinv.inv₀ one_ne_zero
  rw [inv_one] at hrec
  have hrat : Tendsto (fun j : ℕ ↦ (j : ℝ) / ((j : ℝ) + 1 / 2)) atTop (𝓝 1) := by
    refine hrec.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hj2_ne : (2 * (j : ℝ)) ≠ 0 := by linarith
    have hjh_ne : ((j : ℝ) + 1 / 2) ≠ 0 := by linarith
    field_simp [hj2_ne, hjh_ne]
  have hcomp := (Real.continuous_sqrt.tendsto 1).comp hrat
  rw [Real.sqrt_one] at hcomp
  exact hcomp

/-- Wallis-product asymptotic for the normalized Catalan coefficient:
$c_j \cdot (2 \sqrt{\pi} j^{3/2}) \to 1$ as $j \to \infty$. -/
theorem tendsto_treeCatalanCoeff_mul :
    Tendsto
      (fun j : ℕ ↦ treeCatalanCoeff j * ((2 * Real.sqrt Real.pi) * (j : ℝ) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_sqrt_div_add_half tendsto_two_mul_div_two_mul_sub_one ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    exact treeCatalanCoeff_mul_lower hj
  · filter_upwards [eventually_ge_atTop 1] with j hj
    exact treeCatalanCoeff_mul_upper hj

end CatalanAsymptotics

/-! ### 2. Geometric-Catalan Tail Squeeze and Even-Step Return Asymptotics -/

section ReturnAsymptotics

private noncomputable def tailGeomFactor (D : ℕ) : ℝ :=
  2 * (D : ℝ) * ((D : ℝ) - 1) / ((D : ℝ) - 2) ^ 2

private lemma tailGeomFactor_pos {D : ℕ} (hD : 3 ≤ D) : 0 < tailGeomFactor D := by
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  rw [tailGeomFactor]
  exact div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))

private lemma half_mul_rho_sq_div_one_sub_rho_sq {D : ℕ} (hD : 3 ≤ D) :
    ((D : ℝ) / 2) * rho D ^ 2 / (1 - rho D ^ 2) = tailGeomFactor D := by
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := by linarith
  have hDm2 : (D : ℝ) - 2 ≠ 0 := by linarith
  have hrho2 : rho D ^ 2 = 4 * ((D : ℝ) - 1) / (D : ℝ) ^ 2 := by
    rw [rho_def, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [one_sub_rho_sq_eq hD, hrho2, tailGeomFactor]
  field_simp [hD0, hDm2]
  ring

private lemma treeReturnConst_mul_two_mul_rpow_eq {D : ℕ} {n : ℕ} (hn : 1 ≤ n) :
    treeReturnConst D * ((2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n)) =
      (tailGeomFactor D / (2 * Real.sqrt Real.pi)) *
        ((n : ℝ) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pi : (Real.sqrt Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_rpow :
      (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.mul_rpow two_pos.le hn_pos.le, ← mul_assoc, ← Real.rpow_add two_pos]
    norm_num
  rw [treeReturnConst_def, tailGeomFactor]
  calc (2 : ℝ) ^ ((3 : ℝ) / 2) * (D : ℝ) * ((D : ℝ) - 1) /
          (Real.sqrt Real.pi * ((D : ℝ) - 2) ^ 2) *
          ((2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n))
      = ((D : ℝ) * ((D : ℝ) - 1) / (Real.sqrt Real.pi * ((D : ℝ) - 2) ^ 2)) *
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * (2 * (n : ℝ)) ^ (-(3 / 2 : ℝ))) * rho D ^ (2 * n) := by
            ring
    _ = ((D : ℝ) * ((D : ℝ) - 1) / (Real.sqrt Real.pi * ((D : ℝ) - 2) ^ 2)) *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n) := by rw [h2_rpow]
    _ = (2 * (D : ℝ) * ((D : ℝ) - 1) / ((D : ℝ) - 2) ^ 2 / (2 * Real.sqrt Real.pi)) *
          ((n : ℝ) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n)) := by
            field_simp [hsqrt_pi]

private lemma treeReturnProb_two_mul_le_tailGeomFactor {D : ℕ} (hD : 3 ≤ D) (n : ℕ) :
    treeReturnProb D (2 * n) ≤
      tailGeomFactor D * treeCatalanCoeff (n + 1) * rho D ^ (2 * n) := by
  have hρ_pos : 0 < rho D := rho_pos hD
  have hρ_lt : rho D < 1 := rho_lt_one hD
  have hρ2_nonneg : 0 ≤ rho D ^ 2 := sq_nonneg (rho D)
  have hρ2_lt : rho D ^ 2 < 1 := by
    nlinarith [rho_pos hD, rho_lt_one hD]
  have htail := hasSum_treeReturnProb_two_mul_tail hD n
  have hgeom := (hasSum_geometric_of_lt_one hρ2_nonneg hρ2_lt).mul_left
    (((D : ℝ) / 2) * treeCatalanCoeff (n + 1) * rho D ^ (2 * n) * rho D ^ 2)
  have hdom : ∀ j : ℕ,
      ((D : ℝ) / 2) * (treeCatalanCoeff (n + 1 + j) * rho D ^ (2 * (n + 1 + j))) ≤
        (((D : ℝ) / 2) * treeCatalanCoeff (n + 1) * rho D ^ (2 * n) * rho D ^ 2) *
          (rho D ^ 2) ^ j := by
    intro j
    have hcat_le : treeCatalanCoeff (n + 1 + j) ≤ treeCatalanCoeff (n + 1) :=
      treeCatalanCoeff_le_of_le (Nat.succ_pos n) (Nat.le_add_right (n + 1) j)
    have hpow : rho D ^ (2 * (n + 1 + j)) = rho D ^ (2 * n) * rho D ^ 2 * (rho D ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [hpow]
    calc ((D : ℝ) / 2) * (treeCatalanCoeff (n + 1 + j) *
            (rho D ^ (2 * n) * rho D ^ 2 * (rho D ^ 2) ^ j))
        = treeCatalanCoeff (n + 1 + j) *
            (((D : ℝ) / 2) * rho D ^ (2 * n) * rho D ^ 2 * (rho D ^ 2) ^ j) := by ring
      _ ≤ treeCatalanCoeff (n + 1) *
            (((D : ℝ) / 2) * rho D ^ (2 * n) * rho D ^ 2 * (rho D ^ 2) ^ j) :=
            mul_le_mul_of_nonneg_right hcat_le (by positivity)
      _ = (((D : ℝ) / 2) * treeCatalanCoeff (n + 1) * rho D ^ (2 * n) * rho D ^ 2) *
            (rho D ^ 2) ^ j := by ring
  have hle : treeReturnProb D (2 * n) ≤
      (((D : ℝ) / 2) * treeCatalanCoeff (n + 1) * rho D ^ (2 * n) * rho D ^ 2) *
        (1 - rho D ^ 2)⁻¹ := by
    rw [← htail.tsum_eq, ← hgeom.tsum_eq]
    exact htail.summable.tsum_le_tsum hdom hgeom.summable
  refine hle.trans_eq ?_
  calc (((D : ℝ) / 2) * treeCatalanCoeff (n + 1) * rho D ^ (2 * n) * rho D ^ 2) *
          (1 - rho D ^ 2)⁻¹
      = (((D : ℝ) / 2) * rho D ^ 2 / (1 - rho D ^ 2)) *
          treeCatalanCoeff (n + 1) * rho D ^ (2 * n) := by ring
    _ = tailGeomFactor D * treeCatalanCoeff (n + 1) * rho D ^ (2 * n) := by
          rw [half_mul_rho_sq_div_one_sub_rho_sq hD]

private lemma treeReturnProb_two_mul_ge_trunc {D : ℕ} (hD : 3 ≤ D) (n K : ℕ) :
    tailGeomFactor D * (1 - (rho D ^ 2) ^ K) * treeCatalanCoeff (n + K) * rho D ^ (2 * n) ≤
      treeReturnProb D (2 * n) := by
  have hρ_pos : 0 < rho D := rho_pos hD
  have hρ2_lt : rho D ^ 2 < 1 := by nlinarith [rho_pos hD, rho_lt_one hD]
  have hρ2_ne : rho D ^ 2 - 1 ≠ 0 := by linarith
  have htail := hasSum_treeReturnProb_two_mul_tail hD n
  have hsum_le :
      (∑ j ∈ Finset.range K,
          ((D : ℝ) / 2) * (treeCatalanCoeff (n + 1 + j) * rho D ^ (2 * (n + 1 + j)))) ≤
        treeReturnProb D (2 * n) := by
    rw [← htail.tsum_eq]
    exact htail.summable.sum_le_tsum (Finset.range K) fun j _ ↦
      mul_nonneg (by positivity)
        (mul_nonneg (treeCatalanCoeff_nonneg _) (pow_nonneg hρ_pos.le _))
  have hterm_ge : ∀ j ∈ Finset.range K,
      (((D : ℝ) / 2) * treeCatalanCoeff (n + K) * rho D ^ (2 * n) * rho D ^ 2) *
          (rho D ^ 2) ^ j ≤
        ((D : ℝ) / 2) * (treeCatalanCoeff (n + 1 + j) * rho D ^ (2 * (n + 1 + j))) := by
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    have hcat_ge : treeCatalanCoeff (n + K) ≤ treeCatalanCoeff (n + 1 + j) :=
      treeCatalanCoeff_le_of_le (by omega) (by omega)
    have hpow : rho D ^ (2 * (n + 1 + j)) = rho D ^ (2 * n) * rho D ^ 2 * (rho D ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [hpow]
    calc (((D : ℝ) / 2) * treeCatalanCoeff (n + K) * rho D ^ (2 * n) * rho D ^ 2) *
            (rho D ^ 2) ^ j
        = treeCatalanCoeff (n + K) *
            (((D : ℝ) / 2) * rho D ^ (2 * n) * rho D ^ 2 * (rho D ^ 2) ^ j) := by ring
      _ ≤ treeCatalanCoeff (n + 1 + j) *
            (((D : ℝ) / 2) * rho D ^ (2 * n) * rho D ^ 2 * (rho D ^ 2) ^ j) :=
            mul_le_mul_of_nonneg_right hcat_ge (by positivity)
      _ = ((D : ℝ) / 2) *
            (treeCatalanCoeff (n + 1 + j) * (rho D ^ (2 * n) * rho D ^ 2 * (rho D ^ 2) ^ j)) := by
            ring
  have hgeom_sum :
      (∑ j ∈ Finset.range K, (rho D ^ 2) ^ j) = (1 - (rho D ^ 2) ^ K) / (1 - rho D ^ 2) := by
    rw [geom_sum_eq (by linarith : rho D ^ 2 ≠ 1)]
    have h1 : 1 - rho D ^ 2 ≠ 0 := by linarith
    field_simp [hρ2_ne, h1]
    ring
  have htrunc_eq :
      (∑ j ∈ Finset.range K,
          (((D : ℝ) / 2) * treeCatalanCoeff (n + K) * rho D ^ (2 * n) * rho D ^ 2) *
            (rho D ^ 2) ^ j) =
        tailGeomFactor D * (1 - (rho D ^ 2) ^ K) * treeCatalanCoeff (n + K) * rho D ^ (2 * n) := by
    rw [← Finset.mul_sum, hgeom_sum]
    calc (((D : ℝ) / 2) * treeCatalanCoeff (n + K) * rho D ^ (2 * n) * rho D ^ 2) *
            ((1 - (rho D ^ 2) ^ K) / (1 - rho D ^ 2))
        = (((D : ℝ) / 2) * rho D ^ 2 / (1 - rho D ^ 2)) * (1 - (rho D ^ 2) ^ K) *
            treeCatalanCoeff (n + K) * rho D ^ (2 * n) := by ring
      _ = tailGeomFactor D * (1 - (rho D ^ 2) ^ K) *
            treeCatalanCoeff (n + K) * rho D ^ (2 * n) := by
            rw [half_mul_rho_sq_div_one_sub_rho_sq hD]
  rw [← htrunc_eq]
  exact (Finset.sum_le_sum hterm_ge).trans hsum_le

private lemma tendsto_nat_div_add_rpow (K : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + (K : ℝ))) ^ ((3 : ℝ) / 2)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (K : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hinv
  have hrec : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (K : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 (1⁻¹)) :=
    hinv.inv₀ one_ne_zero
  rw [inv_one] at hrec
  have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + (K : ℝ))) atTop (𝓝 1) := by
    refine hrec.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnK_pos : (0 : ℝ) < (n : ℝ) + (K : ℝ) := by positivity
    field_simp [hn_pos.ne', hnK_pos.ne']
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2)) 1 :=
    Real.continuousAt_rpow_const 1 ((3 : ℝ) / 2) (Or.inl one_ne_zero)
  have hcomp := hcont.tendsto.comp hrat
  rw [Real.one_rpow] at hcomp
  exact hcomp

/-- Even-step return probability asymptotic:
$t_{2n} / (b_D (2n)^{-3/2} \rho^{2n}) \to 1$ as $n \to \infty$ for $3 \le D$. -/
theorem treeReturnProb_even_asymptotic {D : ℕ} (hD : 3 ≤ D) :
    Tendsto
      (fun n : ℕ ↦
        treeReturnProb D (2 * n) /
          (treeReturnConst D * ((2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n))))
      atTop (𝓝 1) := by
  let Φ : ℕ → ℝ := fun j ↦
    treeCatalanCoeff j * ((2 * Real.sqrt Real.pi) * (j : ℝ) ^ ((3 : ℝ) / 2))
  let R : ℕ → ℝ := fun n ↦
    treeReturnProb D (2 * n) /
      (treeReturnConst D * ((2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n)))
  have hΦ : Tendsto Φ atTop (𝓝 1) := tendsto_treeCatalanCoeff_mul
  have htg_pos : 0 < tailGeomFactor D := tailGeomFactor_pos hD
  have hρ_pos : 0 < rho D := rho_pos hD
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hupper_n : ∀ n : ℕ, 1 ≤ n → R n ≤ Φ (n + 1) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_rpow_pos : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hρn_pos : 0 < rho D ^ (2 * n) := pow_pos hρ_pos _
    have hden_eq := treeReturnConst_mul_two_mul_rpow_eq (D := D) hn
    have hden_pos :
        0 < (tailGeomFactor D / (2 * Real.sqrt Real.pi)) *
          ((n : ℝ) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n)) := by positivity
    dsimp only [R]
    rw [hden_eq]
    have hub := div_le_div_of_nonneg_right (treeReturnProb_two_mul_le_tailGeomFactor hD n)
      hden_pos.le
    have halg :
        (tailGeomFactor D * treeCatalanCoeff (n + 1) * rho D ^ (2 * n)) /
            ((tailGeomFactor D / (2 * Real.sqrt Real.pi)) *
              ((n : ℝ) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n))) =
          treeCatalanCoeff (n + 1) * ((2 * Real.sqrt Real.pi) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
      have hrp : ((n : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ = (n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [show (-(3 / 2 : ℝ)) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le, inv_inv]
      field_simp [htg_pos.ne', hsqrt_pi.ne', hn_rpow_pos.ne', hρn_pos.ne']
      rw [← hrp]
      field_simp [hn_rpow_pos.ne']
    have hrpow_le : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by positivity)
    exact (hub.trans_eq halg).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
        (treeCatalanCoeff_nonneg (n + 1)))
  have hlower_n : ∀ K : ℕ, ∀ n : ℕ, 1 ≤ n →
      (1 - (rho D ^ 2) ^ K) * Φ (n + K) * ((n : ℝ) / ((n : ℝ) + (K : ℝ))) ^ ((3 : ℝ) / 2) ≤
        R n := by
    intro K n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnK_pos : (0 : ℝ) < ((n + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_rpow_pos : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hnK_rpow_pos : 0 < ((n + K : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hnK_pos _
    have hρn_pos : 0 < rho D ^ (2 * n) := pow_pos hρ_pos _
    have hden_eq := treeReturnConst_mul_two_mul_rpow_eq (D := D) hn
    have hden_pos :
        0 < (tailGeomFactor D / (2 * Real.sqrt Real.pi)) *
          ((n : ℝ) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n)) := by positivity
    dsimp only [R]
    rw [hden_eq]
    have hlb := div_le_div_of_nonneg_right (treeReturnProb_two_mul_ge_trunc hD n K) hden_pos.le
    refine (?_ : _ = _).trans_le hlb
    have hrp : ((n : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (-(3 / 2 : ℝ)) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le, inv_inv]
    have hdiv_rpow :
        ((n : ℝ) / ((n : ℝ) + (K : ℝ))) ^ ((3 : ℝ) / 2) =
          (n : ℝ) ^ ((3 : ℝ) / 2) / ((n + K : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow hn_pos.le (by positivity), Nat.cast_add]
    dsimp only [Φ]
    rw [hdiv_rpow]
    field_simp [htg_pos.ne', hsqrt_pi.ne', hn_rpow_pos.ne', hnK_rpow_pos.ne', hρn_pos.ne']
    rw [← hrp]
    field_simp [hn_rpow_pos.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hρ2_nonneg : 0 ≤ rho D ^ 2 := sq_nonneg (rho D)
  have hρ2_lt : rho D ^ 2 < 1 := by nlinarith [rho_pos hD, rho_lt_one hD]
  have hpow_zero : Tendsto (fun K : ℕ ↦ (rho D ^ 2) ^ (K + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ2_nonneg hρ2_lt).comp (tendsto_add_atTop_nat 1)
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hpow_zero) (ε / 2) (half_pos hε)
  let K := K₀ + 1
  have hρK_lt : (rho D ^ 2) ^ K < ε / 2 := by
    have hd := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ2_nonneg K)] at hd
    exact hd
  have hΦ1 : Tendsto (fun n : ℕ ↦ Φ (n + 1)) atTop (𝓝 1) :=
    hΦ.comp (tendsto_add_atTop_nat 1)
  have hLK :
      Tendsto
        (fun n : ℕ ↦
          (1 - (rho D ^ 2) ^ K) * Φ (n + K) *
            ((n : ℝ) / ((n : ℝ) + (K : ℝ))) ^ ((3 : ℝ) / 2))
        atTop (𝓝 (1 - (rho D ^ 2) ^ K)) := by
    have hm :=
      ((hΦ.comp (tendsto_add_atTop_nat K)).const_mul (1 - (rho D ^ 2) ^ K)).mul
        (tendsto_nat_div_add_rpow K)
    simpa using hm
  have hev_up : ∀ᶠ n : ℕ in atTop, Φ (n + 1) < 1 + ε :=
    (tendsto_order.mp hΦ1).2 (1 + ε) (by linarith)
  have hev_low :
      ∀ᶠ n : ℕ in atTop,
        1 - ε <
          (1 - (rho D ^ 2) ^ K) * Φ (n + K) *
            ((n : ℝ) / ((n : ℝ) + (K : ℝ))) ^ ((3 : ℝ) / 2) :=
    (tendsto_order.mp hLK).1 (1 - ε) (by linarith)
  have hev_all :
      ∀ᶠ n : ℕ in atTop,
        1 ≤ n ∧ Φ (n + 1) < 1 + ε ∧
          1 - ε <
            (1 - (rho D ^ 2) ^ K) * Φ (n + K) *
              ((n : ℝ) / ((n : ℝ) + (K : ℝ))) ^ ((3 : ℝ) / 2) :=
    (eventually_ge_atTop 1).and (hev_up.and hev_low)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hup, hlow⟩ := hN₀ n hn
  have hRn_le : R n < 1 + ε := (hupper_n n hn1).trans_lt hup
  have hRn_ge : 1 - ε < R n := hlow.trans_le (hlower_n K n hn1)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Explicit even-step first-return asymptotic
$f_{\mathbb{T}}(2n) / (\alpha^2 b_D (2n)^{-3/2} \rho^{2n}) \to 1$ as $n \to \infty$ (`3 ≤ D`). -/
theorem treeFirstReturnProb_two_mul_asymptotic {D : ℕ} (hD : 3 ≤ D) :
    Tendsto
      (fun n : ℕ ↦
        treeFirstReturnProb D (2 * n) /
          (alpha D ^ 2 *
            (treeReturnConst D * ((2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n)))))
      atTop (𝓝 1) := by
  refine tendsto_treeCatalanCoeff_mul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := by linarith
  have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
  have hDm2 : (D : ℝ) - 2 ≠ 0 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_rpow_pos : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hρn_pos : 0 < rho D ^ (2 * n) := pow_pos (rho_pos hD) _
  have hsqrt_pi : (Real.sqrt Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [treeFirstReturnProb_two_mul (by omega) n, treeReturnConst_mul_two_mul_rpow_eq hn,
    alpha_def, tailGeomFactor]
  have hrp : ((n : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show (-(3 / 2 : ℝ)) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le, inv_inv]
  field_simp [hD0, hDm1, hDm2, hsqrt_pi, hn_rpow_pos.ne', hρn_pos.ne']
  rw [← hrp]
  field_simp [hn_rpow_pos.ne']

/-- Asymptotic equivalence $f_{\mathbb{T}}(2n) / (\alpha^2 t_{2n}) \to 1$ as $n \to \infty$ for
$3 \le D$. -/
theorem treeFirstReturnProb_even_asymptotic {D : ℕ} (hD : 3 ≤ D) :
    Tendsto
      (fun n : ℕ ↦ treeFirstReturnProb D (2 * n) / (alpha D ^ 2 * treeReturnProb D (2 * n)))
      atTop (𝓝 1) := by
  have hf := treeFirstReturnProb_two_mul_asymptotic hD
  have ht := treeReturnProb_even_asymptotic hD
  have hdiv := hf.div ht one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Pi.div_apply]
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  have hb_ne : treeReturnConst D ≠ 0 := (treeReturnConst_pos hD).ne'
  have hrp_ne : (2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hρ_ne : rho D ^ (2 * n) ≠ 0 := (pow_pos (rho_pos hD) _).ne'
  have hα_ne : alpha D ^ 2 ≠ 0 := pow_ne_zero 2 (alpha_pos hD).ne'
  by_cases ht_zero : treeReturnProb D (2 * n) = 0
  · simp [ht_zero]
  · field_simp [hb_ne, hrp_ne, hρ_ne, hα_ne, ht_zero]

end ReturnAsymptotics

/-! ### 3. Global Two-Sided Even-Time Return Bounds and Consolidated Tree Lemma -/

section GlobalBoundsAndConsolidated

private lemma treeCatalanCoeff_succ_le_explicit (n : ℕ) :
    treeCatalanCoeff (n + 1) ≤
      Real.sqrt (2 / Real.pi) / ((2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
  have hub := treeCatalanCoeff_le_inv_sqrt_pi_mul (Nat.succ_pos n)
  push_cast at hub
  have hodd_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hodd_eq : 2 * ((n : ℝ) + 1) - 1 = 2 * (n : ℝ) + 1 := by ring
  rw [hodd_eq] at hub
  refine hub.trans ?_
  have hle_arg : (Real.pi / 2) * (2 * (n : ℝ) + 1) ≤ Real.pi * ((n : ℝ) + 1) := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  have hsqrt_le :
      Real.sqrt (Real.pi / 2) * Real.sqrt (2 * (n : ℝ) + 1) ≤
        Real.sqrt (Real.pi * ((n : ℝ) + 1)) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hle_arg
  have hden_le :
      Real.sqrt (Real.pi / 2) * ((2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≤
        Real.sqrt (Real.pi * ((n : ℝ) + 1)) * (2 * (n : ℝ) + 1) := by
    rw [rpow_three_halves_eq_mul_sqrt hodd_pos.le]
    calc Real.sqrt (Real.pi / 2) * ((2 * (n : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1))
        = (Real.sqrt (Real.pi / 2) * Real.sqrt (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 1) := by ring
      _ ≤ Real.sqrt (Real.pi * ((n : ℝ) + 1)) * (2 * (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hsqrt_le hodd_pos.le
  have hpos_lhs :
      0 < Real.sqrt (Real.pi / 2) * ((2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)) :=
    mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos two_pos)) (Real.rpow_pos_of_pos hodd_pos _)
  have hinv_le := one_div_le_one_div_of_le hpos_lhs hden_le
  refine hinv_le.trans_eq ?_
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div zero_le_two]
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hrp : ((2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hodd_pos _).ne'
  field_simp [hsp, hs2, hrp]

private lemma explicit_le_treeCatalanCoeff_succ (n : ℕ) :
    Real.sqrt (2 / (3 * Real.pi)) / ((2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≤
      treeCatalanCoeff (n + 1) := by
  have hlb := inv_sqrt_pi_add_half_mul_le_treeCatalanCoeff (Nat.succ_pos n)
  push_cast at hlb
  have hodd_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hodd_eq : 2 * ((n : ℝ) + 1) - 1 = 2 * (n : ℝ) + 1 := by ring
  rw [hodd_eq] at hlb
  refine (?_ : _ ≤ 1 / (Real.sqrt (Real.pi * ((n : ℝ) + 1 + 1 / 2)) * (2 * (n : ℝ) + 1))).trans
    hlb
  have hle_arg :
      Real.pi * ((n : ℝ) + 1 + 1 / 2) ≤ (3 * Real.pi / 2) * (2 * (n : ℝ) + 1) := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hsqrt_le :
      Real.sqrt (Real.pi * ((n : ℝ) + 1 + 1 / 2)) ≤
        Real.sqrt (3 * Real.pi / 2) * Real.sqrt (2 * (n : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hle_arg
  have hden_le :
      Real.sqrt (Real.pi * ((n : ℝ) + 1 + 1 / 2)) * (2 * (n : ℝ) + 1) ≤
        Real.sqrt (3 * Real.pi / 2) * ((2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    rw [rpow_three_halves_eq_mul_sqrt hodd_pos.le]
    calc Real.sqrt (Real.pi * ((n : ℝ) + 1 + 1 / 2)) * (2 * (n : ℝ) + 1)
        ≤ (Real.sqrt (3 * Real.pi / 2) * Real.sqrt (2 * (n : ℝ) + 1)) * (2 * (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hsqrt_le hodd_pos.le
      _ = Real.sqrt (3 * Real.pi / 2) * ((2 * (n : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1)) := by
          ring
  have hpos_lhs : 0 < Real.sqrt (Real.pi * ((n : ℝ) + 1 + 1 / 2)) * (2 * (n : ℝ) + 1) :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity))) hodd_pos
  have hinv_le := one_div_le_one_div_of_le hpos_lhs hden_le
  refine (?_ : _ = _).trans_le hinv_le
  rw [Real.sqrt_div zero_le_two, Real.sqrt_div (by positivity)]
  have hs3p : Real.sqrt (3 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hrp : ((2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hodd_pos _).ne'
  field_simp [hs3p, hs2, hrp]

/-- Uniform global two-sided bounds on even-step tree return probabilities (`3 ≤ D`):
there exist positive constants $0 < c_D \le C_D$ depending only on $D$ such that
$c_D \rho^m / (m + 1)^{3/2} \le t_m \le C_D \rho^m / (m + 1)^{3/2}$ for all even $m \ge 0$. -/
theorem exists_treeReturnProb_even_bounds {D : ℕ} (hD : 3 ≤ D) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ m : ℕ, Even m →
        c * (rho D ^ m / ((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≤ treeReturnProb D m ∧
          treeReturnProb D m ≤ C * (rho D ^ m / ((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
  let c : ℝ := tailGeomFactor D * (1 - rho D ^ 2) * Real.sqrt (2 / (3 * Real.pi))
  let C : ℝ := tailGeomFactor D * Real.sqrt (2 / Real.pi)
  have htg_pos : 0 < tailGeomFactor D := tailGeomFactor_pos hD
  have h1mρ2_pos : 0 < 1 - rho D ^ 2 := by nlinarith [rho_pos hD, rho_lt_one hD]
  have hc_pos : 0 < c :=
    mul_pos (mul_pos htg_pos h1mρ2_pos)
      (Real.sqrt_pos.mpr (div_pos two_pos (mul_pos (by norm_num) Real.pi_pos)))
  have hbounds : ∀ m : ℕ, Even m →
      c * (rho D ^ m / ((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≤ treeReturnProb D m ∧
        treeReturnProb D m ≤ C * (rho D ^ m / ((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    intro m hm
    obtain ⟨n, hn⟩ := hm
    have hm_eq : m = 2 * n := by omega
    subst hm_eq
    have hρm_nonneg : 0 ≤ rho D ^ (2 * n) := pow_nonneg (rho_pos hD).le _
    have hcast : ((2 * n : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
    constructor
    · have h1 := treeReturnProb_two_mul_ge_trunc hD n 1
      rw [pow_one] at h1
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (explicit_le_treeCatalanCoeff_succ n)
          (mul_nonneg htg_pos.le h1mρ2_pos.le))
        hρm_nonneg
      refine (?_ : _ = _).trans_le (h2.trans h1)
      rw [hcast]
      dsimp only [c]
      ring
    · have h1 := treeReturnProb_two_mul_le_tailGeomFactor hD n
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (treeCatalanCoeff_succ_le_explicit n) htg_pos.le)
        hρm_nonneg
      refine (h1.trans h2).trans_eq ?_
      rw [hcast]
      dsimp only [C]
      ring
  have hcC : c ≤ C := by
    obtain ⟨h0l, h0u⟩ := hbounds 0 Even.zero
    simp only [pow_zero, Nat.cast_zero, zero_add, Real.one_rpow, div_one, mul_one] at h0l h0u
    exact h0l.trans h0u
  exact ⟨c, C, hc_pos, hcC, hbounds⟩

/-- For $3 \le D$ and every even $m \in \mathbb{N}$, `treeReturnProb D m` is strictly positive. -/
theorem treeReturnProb_even_pos {D m : ℕ} (hD : 3 ≤ D) (hm : Even m) :
    0 < treeReturnProb D m := by
  obtain ⟨c, _, hc_pos, _, hbounds⟩ := exists_treeReturnProb_even_bounds hD
  refine lt_of_lt_of_le ?_ (hbounds m hm).1
  exact mul_pos hc_pos
    (div_pos (pow_pos (rho_pos hD) m) (Real.rpow_pos_of_pos (by positivity) _))

/-- Consolidated generating-function, escape, asymptotic, and global two-sided bound theorem for
simple random walk returns and first returns on the $D$-regular tree $\mathbb{T}_D$ (`3 ≤ D`). -/
theorem lemma_tree {D : ℕ} (hD : 3 ≤ D) :
    (∀ z : ℝ, |z| ≤ (rho D)⁻¹ →
      treeFirstReturnGF D z =
        ((D : ℝ) / (2 * ((D : ℝ) - 1))) * (1 - Real.sqrt (1 - rho D ^ 2 * z ^ 2))) ∧
    (∀ z : ℝ, |z| ≤ (rho D)⁻¹ →
      treeReturnGF D z =
        2 * ((D : ℝ) - 1) / ((D : ℝ) - 2 + (D : ℝ) * Real.sqrt (1 - rho D ^ 2 * z ^ 2))) ∧
    (1 - treeFirstReturnGF D (rho D)⁻¹ = alpha D ∧ 1 - treeFirstReturnGF D 1 = beta D) ∧
    Tendsto
      (fun n : ℕ ↦
        treeReturnProb D (2 * n) /
          (treeReturnConst D * ((2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n))))
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ ↦ treeFirstReturnProb D (2 * n) / (alpha D ^ 2 * treeReturnProb D (2 * n)))
      atTop (𝓝 1) ∧
    (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ m : ℕ, Even m →
        c * (rho D ^ m / ((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≤ treeReturnProb D m ∧
          treeReturnProb D m ≤ C * (rho D ^ m / ((m : ℝ) + 1) ^ ((3 : ℝ) / 2))) :=
  ⟨fun _ hz ↦ treeFirstReturnGF_eq hD hz,
    fun _ hz ↦ treeReturnGF_eq hD hz,
    ⟨one_sub_treeFirstReturnGF_inv_rho hD, one_sub_treeFirstReturnGF_one hD⟩,
    treeReturnProb_even_asymptotic hD,
    treeFirstReturnProb_even_asymptotic hD,
    exists_treeReturnProb_even_bounds hD⟩

end GlobalBoundsAndConsolidated

end Papers.arxiv_2609_35213
