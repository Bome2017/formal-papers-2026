module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg N. German, "On the spectrum of
   Diophantine exponents of lattices", arXiv:2603.06016, https://arxiv.org/abs/2603.06016.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06016.PlanarWeakConstructions

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Construction B Successive Hyperbolic Minima and Two-Dimensional Spectra

Formalizes the successive hyperbolic minima characterization and growth estimates
$\|\mathbf{x}_{k+1}\| \asymp \|\mathbf{x}_k\|^\beta$ and
$\Pi(\mathbf{x}_k) \asymp \|\mathbf{x}_k\|^{(1-\beta^2)/2}$ for the Construction B planar
lattices $\Gamma_{\theta, \eta}$ ($\beta > 1$), the weak uniform exponent formula
$\bar\omega(\Gamma_{\theta, \eta}) = (\beta - \beta^{-1}) / 2$, and the two-dimensional
spectrum theorems $\boldsymbol{\Omega}_2 = [0, +\infty]$ and
$\bar{\boldsymbol{\Omega}}_2 = [0, +\infty]$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_06016.exists_successiveHyperbolicMinima_planarLattice_weakCF`:
  Construction B successive hyperbolic minima growth
  $\|\mathbf{x}_{k+1}\| \asymp \|\mathbf{x}_k\|^\beta$ and
  $\Pi(\mathbf{x}_k) \asymp \|\mathbf{x}_k\|^{(1-\beta^2)/2}$.
* `Papers.arxiv_2603_06016.weakUniformExponent_planarLattice_weakCF`:
  $\bar\omega(\Gamma_{\theta, \eta}) = ((\beta - \beta^{-1}) / 2)$ for $\beta > 1$.
* `Papers.arxiv_2603_06016.regularExponentSpectrum_two`,
  `Papers.arxiv_2603_06016.weakUniformExponentSpectrum_two`:
  $\boldsymbol{\Omega}_2 = [0, +\infty]$ and $\bar{\boldsymbol{\Omega}}_2 = [0, +\infty]$.

## Source correspondence

* Section 1, Theorems 1--2, dimension $d = 2$ cases, lines 206--219 of
  Oleg N. German, *On the spectrum of Diophantine exponents of lattices*, `arXiv:2603.06016v1`.
* Section 7, Construction B and $d = 2$ spectra, lines 1118--1139.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_06016

private theorem weakCFCombinedDen_tendsto_atTop {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun n : ℕ ↦ (weakCFCombinedDen β n : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp
    (tendsto_cfDen_atTop (weakCFDigitsA_ge_two_pub hβ))) B
  refine ⟨2 * k + 1, fun n hn ↦ ?_⟩
  rcases n with _ | m
  · omega
  · have hm_le : weakCFCombinedDen β (2 * k) ≤ weakCFCombinedDen β (m + 1) := by
      rcases k with _ | k'
      · exact weakCFCombinedDen_pos hβ (m + 1)
      · exact (weakCFCombinedDen_succ_strictMono hβ).monotone (by omega : 2 * k' + 1 ≤ m)
    have h1 : (weakCFCombinedDen β (2 * k) : ℝ) ≤ weakCFCombinedDen β (m + 1) := by
      exact_mod_cast hm_le
    rw [← cfDen_weakCFDigitsA] at h1
    exact (hk k le_rfl).trans h1

private theorem weakCFCombinedDen_ratio_tendsto_zero {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun n : ℕ ↦
      (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 1) : ℝ))
      Filter.atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (weakCFCombinedDen β n : ℝ) ^ (1 - β))
      Filter.atTop (𝓝 0) := by
    have hpow : (fun n : ℕ ↦ (weakCFCombinedDen β n : ℝ) ^ (1 - β)) =
        fun n : ℕ ↦ (weakCFCombinedDen β n : ℝ) ^ (-(β - 1)) := by
      ext n; congr 1; ring
    rw [hpow]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < β - 1)).comp
      (weakCFCombinedDen_tendsto_atTop hβ)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (by exact_mod_cast Int.le_trans zero_le_one (weakCFCombinedDen_pos hβ n))
    (by exact_mod_cast Int.le_trans zero_le_one (weakCFCombinedDen_pos hβ (n + 1)))) ?_ h1
  rw [Filter.eventually_atTop]
  refine ⟨3, fun n hn ↦ ?_⟩
  have hdn_pos : (0 : ℝ) < weakCFCombinedDen β n := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ n)
  have hdn1_pos : (0 : ℝ) < weakCFCombinedDen β (n + 1) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 1))
  have hlb := (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 1) (by omega)).1.le
  rw [show (n + 1 - 1 : ℕ) = n by omega] at hlb
  have heq : (weakCFCombinedDen β n : ℝ) ^ (1 - β) =
      (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β n : ℝ) ^ β := by
    rw [show (1 - β : ℝ) = 1 + (-β) by ring, Real.rpow_add hdn_pos, Real.rpow_one,
      Real.rpow_neg hdn_pos.le, div_eq_mul_inv]
  rw [heq]
  exact div_le_div_of_nonneg_left hdn_pos.le (Real.rpow_pos_of_pos hdn_pos _) hlb

private theorem weakCFCombinedDen_quad_gap_tendsto_zero {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun n : ℕ ↦
      (5 * (weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 3) : ℝ)) /
        ((weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ)))
      Filter.atTop (𝓝 0) := by
  have hexp_pos : 0 < (β - 1) * (β ^ 2 - 1) := mul_pos (by linarith) (by nlinarith)
  have h_rpow : Tendsto (fun n : ℕ ↦
      (10 * 2 ^ β) * (weakCFCombinedDen β n : ℝ) ^ (-((β - 1) * (β ^ 2 - 1))))
      Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hexp_pos).comp
      (weakCFCombinedDen_tendsto_atTop hβ)).const_mul (10 * 2 ^ β)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by
    have h0 : (0 : ℝ) ≤ weakCFCombinedDen β n := by
      exact_mod_cast Int.le_trans zero_le_one (weakCFCombinedDen_pos hβ n)
    have h1 : (0 : ℝ) ≤ weakCFCombinedDen β (n + 1) := by
      exact_mod_cast Int.le_trans zero_le_one (weakCFCombinedDen_pos hβ (n + 1))
    have h2 : (0 : ℝ) ≤ weakCFCombinedDen β (n + 2) := by
      exact_mod_cast Int.le_trans zero_le_one (weakCFCombinedDen_pos hβ (n + 2))
    have h3 : (0 : ℝ) ≤ weakCFCombinedDen β (n + 3) := by
      exact_mod_cast Int.le_trans zero_le_one (weakCFCombinedDen_pos hβ (n + 3))
    positivity) ?_ h_rpow
  rw [Filter.eventually_atTop]
  refine ⟨3, fun n hn ↦ ?_⟩
  have hdn_pos : (0 : ℝ) < weakCFCombinedDen β n := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ n)
  have hdn1_pos : (0 : ℝ) < weakCFCombinedDen β (n + 1) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 1))
  have hdn2_pos : (0 : ℝ) < weakCFCombinedDen β (n + 2) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 2))
  have hdn3_pos : (0 : ℝ) < weakCFCombinedDen β (n + 3) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 3))
  have h1_lb := (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 1) (by omega)).1.le
  have h2_lb := (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 2) (by omega)).1.le
  have h3_lb := (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 3) (by omega)).1.le
  have h2_ub := (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 2) (by omega)).2.le
  rw [show (n + 1 - 1 : ℕ) = n by omega] at h1_lb
  rw [show (n + 2 - 1 : ℕ) = n + 1 by omega] at h2_lb h2_ub
  rw [show (n + 3 - 1 : ℕ) = n + 2 by omega] at h3_lb
  have hdn2_ge_pow : (weakCFCombinedDen β (n + 1) : ℝ) ^ β ≤ weakCFCombinedDen β (n + 2) := h2_lb
  have hdn3_ge_pow : (weakCFCombinedDen β (n + 1) : ℝ) ^ (β ^ 2) ≤
      weakCFCombinedDen β (n + 3) := by
    calc (weakCFCombinedDen β (n + 1) : ℝ) ^ (β ^ 2)
        = ((weakCFCombinedDen β (n + 1) : ℝ) ^ β) ^ β := by
          rw [← Real.rpow_mul hdn1_pos.le, ← sq]
      _ ≤ (weakCFCombinedDen β (n + 2) : ℝ) ^ β := by gcongr
      _ ≤ weakCFCombinedDen β (n + 3) := h3_lb
  have hnum_le : 5 * (weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 3) : ℝ) ≤
      5 * (weakCFCombinedDen β (n + 1) : ℝ) ^ (1 - β ^ 2) := by
    have hdiv : (weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 3) : ℝ) ≤
        (weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 1) : ℝ) ^ (β ^ 2) :=
      div_le_div_of_nonneg_left hdn1_pos.le (Real.rpow_pos_of_pos hdn1_pos _) hdn3_ge_pow
    have heq : (weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 1) : ℝ) ^ (β ^ 2) =
        (weakCFCombinedDen β (n + 1) : ℝ) ^ (1 - β ^ 2) := by
      rw [show (1 - β ^ 2 : ℝ) = 1 + (-(β ^ 2)) by ring, Real.rpow_add hdn1_pos, Real.rpow_one,
        Real.rpow_neg hdn1_pos.le, div_eq_mul_inv]
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hdiv.trans_eq heq) (by norm_num)
  have hden_ge : (1 / (2 * 2 ^ β)) * (weakCFCombinedDen β (n + 1) : ℝ) ^ (β⁻¹ - β) ≤
      (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) := by
    have hdn1_le_inv : ((weakCFCombinedDen β (n + 1) : ℝ) / 2) ^ (β⁻¹) ≤
        weakCFCombinedDen β n := by
      have h1_ub := (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 1) (by omega)).2.le
      rw [show (n + 1 - 1 : ℕ) = n by omega] at h1_ub
      have hdiv : (weakCFCombinedDen β (n + 1) : ℝ) / 2 ≤ (weakCFCombinedDen β n : ℝ) ^ β := by
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ β⁻¹)
      rwa [← Real.rpow_mul hdn_pos.le, mul_inv_cancel₀ (by linarith), Real.rpow_one] at hpow
    have hinv_split : ((weakCFCombinedDen β (n + 1) : ℝ) / 2) ^ (β⁻¹) =
        2 ^ (-β⁻¹) * (weakCFCombinedDen β (n + 1) : ℝ) ^ (β⁻¹) := by
      rw [div_eq_mul_inv, Real.mul_rpow hdn1_pos.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, mul_comm]
    have h2inv_ge : (1 / 2 : ℝ) ≤ 2 ^ (-β⁻¹) := by
      have h1 : β⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ hβ.le
      have h2 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-β⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      simpa [Real.rpow_neg_one] using h2
    have hdn_ge' : (1 / 2 : ℝ) * (weakCFCombinedDen β (n + 1) : ℝ) ^ (β⁻¹) ≤
        weakCFCombinedDen β n := by
      have : (1 / 2 : ℝ) * (weakCFCombinedDen β (n + 1) : ℝ) ^ (β⁻¹) ≤
          2 ^ (-β⁻¹) * (weakCFCombinedDen β (n + 1) : ℝ) ^ (β⁻¹) := by gcongr
      linarith [hinv_split ▸ hdn1_le_inv]
    have hdiv_ge : ((1 / 2 : ℝ) * (weakCFCombinedDen β (n + 1) : ℝ) ^ (β⁻¹)) /
        (2 * (weakCFCombinedDen β (n + 1) : ℝ) ^ β) ≤
        (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) :=
      div_le_div₀ (by positivity) hdn_ge' (by positivity) h2_ub
    have heq : ((1 / 2 : ℝ) * (weakCFCombinedDen β (n + 1) : ℝ) ^ (β⁻¹)) /
        (2 * (weakCFCombinedDen β (n + 1) : ℝ) ^ β) =
        (1 / 4 : ℝ) * (weakCFCombinedDen β (n + 1) : ℝ) ^ (β⁻¹ - β) := by
      rw [show (β⁻¹ - β : ℝ) = β⁻¹ + (-β) by ring, Real.rpow_add hdn1_pos,
        Real.rpow_neg hdn1_pos.le]
      ring
    have h14 : (1 / (2 * 2 ^ β)) ≤ (1 / 4 : ℝ) := by
      have h2b : (2 : ℝ) < (2 : ℝ) ^ β := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβ
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc (1 / (2 * 2 ^ β)) * (weakCFCombinedDen β (n + 1) : ℝ) ^ (β⁻¹ - β)
        ≤ (1 / 4 : ℝ) * (weakCFCombinedDen β (n + 1) : ℝ) ^ (β⁻¹ - β) := by gcongr
      _ ≤ (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) := by linarith
  have hquot_le : (5 * (weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 3) : ℝ)) /
      ((weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ)) ≤
      (10 * 2 ^ β) * (weakCFCombinedDen β (n + 1) : ℝ) ^ ((1 - β ^ 2) - (β⁻¹ - β)) := by
    have hdiv := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    refine hdiv.trans_eq ?_
    rw [show (1 - β ^ 2 : ℝ) - (β⁻¹ - β) = (1 - β ^ 2) + (-(β⁻¹ - β)) by ring,
      Real.rpow_add hdn1_pos, Real.rpow_neg hdn1_pos.le]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two β).ne',
      (Real.rpow_pos_of_pos hdn1_pos (β⁻¹ - β)).ne']
    ring
  have hdn1_rpow_le :
      (weakCFCombinedDen β (n + 1) : ℝ) ^ ((1 - β ^ 2) - (β⁻¹ - β)) ≤
        (weakCFCombinedDen β n : ℝ) ^ (-((β - 1) * (β ^ 2 - 1))) := by
    have hid : (1 - β ^ 2) - (β⁻¹ - β) = -((β - 1) * (β ^ 2 - 1)) / β := by
      field_simp [(by linarith : β ≠ 0)]; ring
    rw [hid]
    have hpow_le := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hdn_pos β) h1_lb
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hexp_pos.le) (by linarith : 0 ≤ β))
    refine hpow_le.trans_eq ?_
    rw [← Real.rpow_mul hdn_pos.le, show β * (-((β - 1) * (β ^ 2 - 1)) / β) =
      -((β - 1) * (β ^ 2 - 1)) by field_simp [(by linarith : β ≠ 0)]]
  calc (5 * (weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 3) : ℝ)) /
        ((weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ))
      ≤ (10 * 2 ^ β) * (weakCFCombinedDen β (n + 1) : ℝ) ^ ((1 - β ^ 2) - (β⁻¹ - β)) := hquot_le
    _ ≤ (10 * 2 ^ β) * (weakCFCombinedDen β n : ℝ) ^ (-((β - 1) * (β ^ 2 - 1))) := by
        gcongr

private theorem isHyperbolicMinimum_weakCF_branchA {β : ℝ} (hβ : 1 < β)
    {N₀ N : ℕ} (hN₀_4 : 4 ≤ N₀) (hN_ge : N₀ ≤ N)
    (hN₀_ratio : ∀ n ≥ N₀ - 1,
      5 * (weakCFCombinedDen β n : ℝ) < 2 * (weakCFCombinedDen β (n + 1) : ℝ))
    {u v : ℤ} (huv : ¬ (u = 0 ∧ v = 0))
    (hy_min : IsHyperbolicMinimum (planarLattice (weakCFTheta β) (weakCFEta β))
      ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v])
    (hy_norm : ‖weakCFSeqVec β N‖ ≤
      ‖![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v]‖)
    (hlt0 : |(u : ℝ) * weakCFTheta β - v| < 1 / 2) :
    ∃ n ≥ N,
      ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] = weakCFSeqVec β n ∨
      ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] = -weakCFSeqVec β n := by
  have hθ1 := one_lt_weakCFTheta hβ
  have hη1 := one_lt_weakCFEta hβ
  have ha := weakCFDigitsA_ge_two_pub hβ
  have hu_ne : u ≠ 0 := by
    rintro rfl
    have : |(v : ℝ)| < 1 := by
      have : |(v : ℝ)| < 1 / 2 := by simpa using hlt0
      linarith
    exact huv ⟨rfl, int_eq_zero_of_abs_cast_lt_one this⟩
  let u' : ℤ := if 0 ≤ u then u else -u
  let v' : ℤ := if 0 ≤ u then v else -v
  have hu'_pos : 1 ≤ u' := by dsimp [u']; split_ifs <;> omega
  have hx0_eq : |(u' : ℝ) * weakCFTheta β - v'| = |(u : ℝ) * weakCFTheta β - v| := by
    dsimp [u', v']; split_ifs
    · rfl
    · rw [show ((-u : ℤ) : ℝ) * weakCFTheta β - (-v : ℤ) =
        -((u : ℝ) * weakCFTheta β - v) by push_cast; ring, abs_neg]
  have hx1_eq : |(u' : ℝ) + weakCFEta β * v'| = |(u : ℝ) + weakCFEta β * v| := by
    dsimp [u', v']; split_ifs
    · rfl
    · rw [show ((-u : ℤ) : ℝ) + weakCFEta β * (-v : ℤ) =
        -((u : ℝ) + weakCFEta β * v) by push_cast; ring, abs_neg]
  have hv'_pos : 1 ≤ v' := by
    have hx0_lt : |(u' : ℝ) * weakCFTheta β - v'| < 1 / 2 := hx0_eq.symm ▸ hlt0
    have hx0_b := abs_lt.mp hx0_lt
    have : (1 / 2 : ℝ) < v' := by nlinarith [show (1 : ℝ) ≤ u' by exact_mod_cast hu'_pos]
    exact Int.add_one_le_iff.mpr (by exact_mod_cast (show (0 : ℝ) < v' by linarith))
  have hex_k : ∃ m : ℕ, u' < cfDen (weakCFDigitsA β) m := by
    obtain ⟨m, hm⟩ :=
      (Filter.tendsto_atTop_atTop.mp (tendsto_cfDen_atTop ha)) ((u' : ℝ) + 1)
    refine ⟨m, ?_⟩
    have : (u' : ℝ) < cfDen (weakCFDigitsA β) m := by linarith [hm m le_rfl]
    exact_mod_cast this
  classical
  let m := Nat.find hex_k
  have hm_spec : u' < cfDen (weakCFDigitsA β) m := Nat.find_spec hex_k
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_zero, cfDen_zero] at hm_spec
    omega
  let k := m - 1
  have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hu'_lt_qk1 : u' < cfDen (weakCFDigitsA β) (k + 1) := by rwa [hkm]
  have hlag := cfReal_lagrange_optimality (v := v') ha hu'_pos hu'_lt_qk1
  have herr_pk := (cfReal_error_sign_and_bounds ha k).2.2
  rw [← weakCFTheta_def] at hlag herr_pk
  have hqk1_ge2 : (2 : ℝ) ≤ cfDen (weakCFDigitsA β) (k + 1) := by
    have hpow : (2 : ℤ) ≤ 2 ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : 1 ≤ k + 1)
    exact_mod_cast hpow.trans (two_pow_le_cfDen ha (k + 1))
  have hp_lt_qk_theta : (cfNum (weakCFDigitsA β) k : ℝ) <
      (cfDen (weakCFDigitsA β) k : ℝ) * weakCFTheta β + 1 / 2 := by
    have h1 : 1 / (cfDen (weakCFDigitsA β) (k + 1) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hqk1_ge2
    linarith [(abs_lt.mp (herr_pk.trans_le h1)).1]
  have hu'_ge_qk : cfDen (weakCFDigitsA β) k ≤ u' :=
    le_of_not_gt (Nat.find_min hex_k (by omega))
  by_cases hu'_eq : u' = cfDen (weakCFDigitsA β) k
  · have hv'_eq : v' = cfNum (weakCFDigitsA β) k := by
      by_contra hv_ne
      have hgap : (1 : ℝ) ≤ |((v' : ℝ) - cfNum (weakCFDigitsA β) k)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hv_ne)
      have herr_v : |(u' : ℝ) * weakCFTheta β - v'| < 1 / 2 := hx0_eq.symm ▸ hlt0
      have herr_p :
          |(cfDen (weakCFDigitsA β) k : ℝ) * weakCFTheta β - cfNum (weakCFDigitsA β) k| <
            1 / 2 := by
        rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk_pos
        · rw [← hk0] at herr_pk ⊢
          have h12 : (1 / (cfDen (weakCFDigitsA β) 1 : ℝ)) = 1 / 2 := by
            rw [cfDen_one, weakCFDigitsA_one]; norm_num
          linarith
        · have hq1_gt2 : (2 : ℝ) < cfDen (weakCFDigitsA β) (k + 1) := by
            have := two_pow_le_cfDen ha (k + 1)
            have : (4 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := by
              calc (4 : ℤ) = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by decide) (by omega)
            exact_mod_cast (by omega : (2 : ℤ) < cfDen (weakCFDigitsA β) (k + 1))
          have hlt_half : 1 / (cfDen (weakCFDigitsA β) (k + 1) : ℝ) < 1 / 2 :=
            one_div_lt_one_div_of_lt (by norm_num) hq1_gt2
          linarith
      have htri : |((v' : ℝ) - cfNum (weakCFDigitsA β) k)| ≤
          |(cfDen (weakCFDigitsA β) k : ℝ) * weakCFTheta β - cfNum (weakCFDigitsA β) k| +
            |(u' : ℝ) * weakCFTheta β - v'| := by
        rw [hu'_eq]
        have heq : (v' : ℝ) - cfNum (weakCFDigitsA β) k =
            ((cfDen (weakCFDigitsA β) k : ℝ) * weakCFTheta β - cfNum (weakCFDigitsA β) k) -
              ((cfDen (weakCFDigitsA β) k : ℝ) * weakCFTheta β - v') := by ring
        rw [heq]; exact abs_sub _ _
      linarith
    have hy_vec :
        ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] = weakCFSeqVec β (2 * k) ∨
        ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] = -weakCFSeqVec β (2 * k) := by
      rw [weakCFSeqVec_even]
      dsimp [u', v'] at hu'_eq hv'_eq
      split_ifs at hu'_eq hv'_eq with hsg
      · left; rw [weakCFVecA_def, hu'_eq, hv'_eq]
      · right; rw [weakCFVecA_def]; ext i; fin_cases i
        · simp [← hu'_eq, ← hv'_eq]; ring
        · simp [← hu'_eq, ← hv'_eq]; ring
    have h2k_ge : N ≤ 2 * k := by
      by_contra! hlt
      have h4N : 4 ≤ N := by omega
      have hnorm_lt : ‖weakCFSeqVec β (2 * k)‖ < ‖weakCFSeqVec β N‖ := by
        have h1 := (weakCFSeqVec_bounds hβ (2 * k)).2.2.1
        have h2 := (weakCFSeqVec_bounds hβ N).2.1
        have hle_den : 5 * (weakCFCombinedDen β (2 * k) : ℝ) <
            2 * (weakCFCombinedDen β N : ℝ) := by
          have h52 := hN₀_ratio (N - 1) (by omega)
          rw [show N - 1 + 1 = N by omega] at h52
          have hden_le : weakCFCombinedDen β (2 * k) ≤ weakCFCombinedDen β (N - 1) := by
            rcases eq_or_lt_of_le (Nat.zero_le (2 * k)) with h0 | hkpos
            · rw [← h0, weakCFCombinedDen_zero']; exact weakCFCombinedDen_pos hβ (N - 1)
            · have hmono := (weakCFCombinedDen_succ_strictMono hβ).monotone
                (show 2 * k - 1 ≤ N - 2 by omega)
              simpa [show 2 * k - 1 + 1 = 2 * k by omega,
                show N - 2 + 1 = N - 1 by omega] using hmono
          have hden_le_r : (weakCFCombinedDen β (2 * k) : ℝ) ≤
              weakCFCombinedDen β (N - 1) := by exact_mod_cast hden_le
          linarith
        linarith
      have hnorm_y :
          ‖![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v]‖ =
            ‖weakCFSeqVec β (2 * k)‖ := by
        rcases hy_vec with h | h <;> simp [h]
      linarith
    exact ⟨2 * k, h2k_ge, hy_vec⟩
  · exfalso
    have hu'_gt : cfDen (weakCFDigitsA β) k + 1 ≤ u' := by omega
    have h0_lt : |(weakCFVecA β k) 0| < |(u : ℝ) * weakCFTheta β - v| := by
      rw [← hx0_eq]
      exact hlag.2 (Or.inl (ne_of_gt (by omega)))
    have hv'_gt_p : cfNum (weakCFDigitsA β) k < v' := by
      have herr_v : |(u' : ℝ) * weakCFTheta β - v'| < 1 / 2 := hx0_eq.symm ▸ hlt0
      have hv_lo : (u' : ℝ) * weakCFTheta β - 1 / 2 < v' := by
        linarith [(abs_lt.mp herr_v).2]
      have hu_r : (cfDen (weakCFDigitsA β) k : ℝ) + 1 ≤ u' := by exact_mod_cast hu'_gt
      have : (cfNum (weakCFDigitsA β) k : ℝ) < (v' : ℝ) := by nlinarith
      exact_mod_cast this
    have hqk_ge1 : (1 : ℝ) ≤ cfDen (weakCFDigitsA β) k := by exact_mod_cast cfDen_pos ha k
    have hpk_ge_qk : (cfDen (weakCFDigitsA β) k : ℝ) ≤ cfNum (weakCFDigitsA β) k := by
      exact_mod_cast (cfNum_bounds (weakCFDigitsA_zero β) ha k).1
    have hA1_eq : (weakCFVecA β k) 1 =
        (cfDen (weakCFDigitsA β) k : ℝ) + weakCFEta β * cfNum (weakCFDigitsA β) k := rfl
    have hA1_pos : 0 < (weakCFVecA β k) 1 := by rw [hA1_eq]; nlinarith
    have h1_lt : |(weakCFVecA β k) 1| < |(u : ℝ) + weakCFEta β * v| := by
      rw [← hx1_eq, abs_of_pos hA1_pos, hA1_eq]
      have hu'_r : (1 : ℝ) ≤ u' := by exact_mod_cast hu'_pos
      have hv'_r : (1 : ℝ) ≤ v' := by exact_mod_cast hv'_pos
      have h1_pos' : 0 < (u' : ℝ) + weakCFEta β * v' := by nlinarith
      rw [abs_of_pos h1_pos']
      have hqu : (cfDen (weakCFDigitsA β) k : ℝ) < u' := by
        exact_mod_cast (by omega : cfDen (weakCFDigitsA β) k < u')
      have hpv : (cfNum (weakCFDigitsA β) k : ℝ) < v' := by exact_mod_cast hv'_gt_p
      nlinarith
    have hnorm_lt :
        ‖weakCFVecA β k‖ < ‖![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v]‖ := by
      have hA_norm := weakCFVecA_bounds hβ k
      have hA_eq : ‖weakCFVecA β k‖ = |(weakCFVecA β k) 1| := by
        rw [norm_fin_two, abs_of_pos hA1_pos]
        exact max_eq_right (by
          have h0lt : |(weakCFVecA β k) 0| < 1 := by
            have h2 := hA_norm.2.2.2.2
            have h1 : (1 : ℝ) ≤ weakCFCombinedDen β (2 * k + 2) := by
              exact_mod_cast weakCFCombinedDen_pos hβ (2 * k + 2)
            have hdiv : 1 / (weakCFCombinedDen β (2 * k + 2) : ℝ) ≤ 1 :=
              div_le_one_of_le₀ h1 (by positivity)
            linarith
          have h1gt : 2 ≤ (weakCFVecA β k) 1 := by rw [hA1_eq]; nlinarith
          linarith)
      rw [hA_eq, norm_fin_two]
      exact h1_lt.trans_le (le_max_right _ _)
    have hmean_lt : coordGeomMean (weakCFVecA β k) <
        coordGeomMean ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] := by
      rw [coordGeomMean_fin_two_lt_iff]
      simpa using mul_lt_mul'' h0_lt h1_lt (abs_nonneg _) (abs_nonneg _)
    exact hy_min.2.2 (weakCFVecA β k) (weakCFVecA_mem k) (weakCFVecA_bounds hβ k).1
      ⟨hnorm_lt.le, hmean_lt⟩

private theorem isHyperbolicMinimum_weakCF_branchB {β : ℝ} (hβ : 1 < β)
    {N₀ N : ℕ} (hN₀_4 : 4 ≤ N₀) (hN_ge : N₀ ≤ N)
    (hN₀_ratio : ∀ n ≥ N₀ - 1,
      5 * (weakCFCombinedDen β n : ℝ) < 2 * (weakCFCombinedDen β (n + 1) : ℝ))
    {u v : ℤ} (huv : ¬ (u = 0 ∧ v = 0))
    (hy_min : IsHyperbolicMinimum (planarLattice (weakCFTheta β) (weakCFEta β))
      ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v])
    (hy_norm : ‖weakCFSeqVec β N‖ ≤
      ‖![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v]‖)
    (hlt1 : |(u : ℝ) + weakCFEta β * v| < 1 / 2) :
    ∃ n ≥ N,
      ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] = weakCFSeqVec β n ∨
      ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] = -weakCFSeqVec β n := by
  have hθ1 := one_lt_weakCFTheta hβ
  have hη1 := one_lt_weakCFEta hβ
  have hb := weakCFDigitsB_ge_two_pub hβ
  have hv_ne : v ≠ 0 := by
    rintro rfl
    have : |(u : ℝ)| < 1 := by
      have : |(u : ℝ)| < 1 / 2 := by simpa using hlt1
      linarith
    exact huv ⟨int_eq_zero_of_abs_cast_lt_one this, rfl⟩
  let v' : ℤ := if 0 ≤ v then v else -v
  let u' : ℤ := if 0 ≤ v then -u else u
  have hv'_pos : 1 ≤ v' := by dsimp [v']; split_ifs <;> omega
  have hx1_eq : |(v' : ℝ) * weakCFEta β - u'| = |(u : ℝ) + weakCFEta β * v| := by
    dsimp [v', u']; split_ifs
    · rw [show (v : ℝ) * weakCFEta β - (-u : ℤ) = (u : ℝ) + weakCFEta β * v by push_cast; ring]
    · rw [show ((-v : ℤ) : ℝ) * weakCFEta β - (u : ℝ) =
        -((u : ℝ) + weakCFEta β * v) by push_cast; ring, abs_neg]
  have hx0_eq : |(v' : ℝ) + weakCFTheta β * u'| = |(u : ℝ) * weakCFTheta β - v| := by
    dsimp [v', u']; split_ifs
    · rw [show (v : ℝ) + weakCFTheta β * (-u : ℤ) =
        -((u : ℝ) * weakCFTheta β - v) by push_cast; ring, abs_neg]
    · rw [show ((-v : ℤ) : ℝ) + weakCFTheta β * (u : ℝ) =
        (u : ℝ) * weakCFTheta β - v by push_cast; ring]
  have hu'_pos : 1 ≤ u' := by
    have hx1_lt : |(v' : ℝ) * weakCFEta β - u'| < 1 / 2 := hx1_eq.symm ▸ hlt1
    have hx1_b := abs_lt.mp hx1_lt
    have : (1 / 2 : ℝ) < u' := by nlinarith [show (1 : ℝ) ≤ v' by exact_mod_cast hv'_pos]
    exact Int.add_one_le_iff.mpr (by exact_mod_cast (show (0 : ℝ) < u' by linarith))
  have hex_k : ∃ m : ℕ, v' < cfDen (weakCFDigitsB β) m := by
    obtain ⟨m, hm⟩ :=
      (Filter.tendsto_atTop_atTop.mp (tendsto_cfDen_atTop hb)) ((v' : ℝ) + 1)
    refine ⟨m, ?_⟩
    have : (v' : ℝ) < cfDen (weakCFDigitsB β) m := by linarith [hm m le_rfl]
    exact_mod_cast this
  classical
  let m := Nat.find hex_k
  have hm_spec : v' < cfDen (weakCFDigitsB β) m := Nat.find_spec hex_k
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_zero, cfDen_zero] at hm_spec
    omega
  let k := m - 1
  have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hv'_ge_sk : cfDen (weakCFDigitsB β) k ≤ v' :=
    le_of_not_gt (Nat.find_min hex_k (by omega))
  have hv'_lt_sk1 : v' < cfDen (weakCFDigitsB β) (k + 1) := by rwa [hkm]
  have hlag := cfReal_lagrange_optimality (v := u') hb hv'_pos hv'_lt_sk1
  have herr_rk := (cfReal_error_sign_and_bounds hb k).2.2
  rw [← weakCFEta_def] at hlag herr_rk
  have hsk1_ge3 : (3 : ℝ) ≤ cfDen (weakCFDigitsB β) (k + 1) := by
    have h1 : 3 ≤ weakCFCombinedDen β (2 * k + 3) := by
      have h3 : 3 ≤ weakCFCombinedDen β 3 := by
        have h75 := weakCFCombinedDen_ratio_ge hβ (n := 3) (by omega)
        have hd2 : weakCFCombinedDen β 2 = 2 := by
          simpa [cfDen_one] using (cfDen_weakCFDigitsA β 1).symm
        rw [show (3 - 1 : ℕ) = 2 by omega, hd2] at h75
        omega
      have hle : weakCFCombinedDen β 3 ≤ weakCFCombinedDen β (2 * k + 3) :=
        (weakCFCombinedDen_succ_strictMono hβ).monotone (by omega : 2 ≤ 2 * k + 2)
      omega
    have h2 : cfDen (weakCFDigitsB β) (k + 1) = weakCFCombinedDen β (2 * k + 3) := by
      simpa [Nat.mul_add] using cfDen_weakCFDigitsB β (k + 1)
    exact_mod_cast h2 ▸ h1
  have hr_lt_sk_eta : (cfNum (weakCFDigitsB β) k : ℝ) <
      (cfDen (weakCFDigitsB β) k : ℝ) * weakCFEta β + 1 / 3 := by
    have h1 : 1 / (cfDen (weakCFDigitsB β) (k + 1) : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hsk1_ge3
    linarith [(abs_lt.mp (herr_rk.trans_le h1)).1]
  by_cases hv'_eq : v' = cfDen (weakCFDigitsB β) k
  · have hu'_eq : u' = cfNum (weakCFDigitsB β) k := by
      by_contra hu_ne
      have hgap : (1 : ℝ) ≤ |((u' : ℝ) - cfNum (weakCFDigitsB β) k)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hu_ne)
      have herr_u : |(v' : ℝ) * weakCFEta β - u'| < 1 / 2 := hx1_eq.symm ▸ hlt1
      have herr_r :
          |(cfDen (weakCFDigitsB β) k : ℝ) * weakCFEta β - cfNum (weakCFDigitsB β) k| < 1 / 3 := by
        have h1 : 1 / (cfDen (weakCFDigitsB β) (k + 1) : ℝ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) hsk1_ge3
        linarith
      have htri : |((u' : ℝ) - cfNum (weakCFDigitsB β) k)| ≤
          |(cfDen (weakCFDigitsB β) k : ℝ) * weakCFEta β - cfNum (weakCFDigitsB β) k| +
            |(v' : ℝ) * weakCFEta β - u'| := by
        rw [hv'_eq]
        have heq : (u' : ℝ) - cfNum (weakCFDigitsB β) k =
            ((cfDen (weakCFDigitsB β) k : ℝ) * weakCFEta β - cfNum (weakCFDigitsB β) k) -
              ((cfDen (weakCFDigitsB β) k : ℝ) * weakCFEta β - u') := by ring
        rw [heq]; exact abs_sub _ _
      linarith
    have hy_vec :
        ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] = weakCFSeqVec β (2 * k + 1) ∨
        ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] =
          -weakCFSeqVec β (2 * k + 1) := by
      rw [weakCFSeqVec_odd]
      dsimp [v', u'] at hv'_eq hu'_eq
      split_ifs at hv'_eq hu'_eq with hsg
      · left; rw [weakCFVecB_def]; ext i; fin_cases i
        · simp [← hv'_eq, ← hu'_eq]
        · simp [← hv'_eq, ← hu'_eq]
      · right; rw [weakCFVecB_def]; ext i; fin_cases i
        · simp [← hv'_eq, ← hu'_eq]; ring
        · simp [← hv'_eq, ← hu'_eq]; ring
    have h2k1_ge : N ≤ 2 * k + 1 := by
      by_contra! hlt
      have h4N : 4 ≤ N := by omega
      have hnorm_lt : ‖weakCFSeqVec β (2 * k + 1)‖ < ‖weakCFSeqVec β N‖ := by
        have h1 := (weakCFSeqVec_bounds hβ (2 * k + 1)).2.2.1
        have h2 := (weakCFSeqVec_bounds hβ N).2.1
        have hle_den : 5 * (weakCFCombinedDen β (2 * k + 1) : ℝ) <
            2 * (weakCFCombinedDen β N : ℝ) := by
          have h52 := hN₀_ratio (N - 1) (by omega)
          rw [show N - 1 + 1 = N by omega] at h52
          have hden_le :
              weakCFCombinedDen β (2 * k + 1) ≤ weakCFCombinedDen β (N - 1) := by
            have hmono := (weakCFCombinedDen_succ_strictMono hβ).monotone
              (show 2 * k ≤ N - 2 by omega)
            simpa [show N - 2 + 1 = N - 1 by omega] using hmono
          have hden_le_r : (weakCFCombinedDen β (2 * k + 1) : ℝ) ≤
              weakCFCombinedDen β (N - 1) := by exact_mod_cast hden_le
          linarith
        linarith
      have hnorm_y :
          ‖![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v]‖ =
            ‖weakCFSeqVec β (2 * k + 1)‖ := by
        rcases hy_vec with h | h <;> simp [h]
      linarith
    exact ⟨2 * k + 1, h2k1_ge, hy_vec⟩
  · exfalso
    have hv'_gt : cfDen (weakCFDigitsB β) k + 1 ≤ v' := by omega
    have h1_lt : |(weakCFVecB β k) 1| < |(u : ℝ) + weakCFEta β * v| := by
      rw [← hx1_eq]
      have heq1 : (weakCFVecB β k) 1 =
          (cfDen (weakCFDigitsB β) k : ℝ) * weakCFEta β - cfNum (weakCFDigitsB β) k := by
        rw [weakCFVecB_def]; simp; ring
      rw [heq1]
      exact hlag.2 (Or.inl (ne_of_gt (by omega)))
    have hu'_gt_r : cfNum (weakCFDigitsB β) k < u' := by
      have herr_u : |(v' : ℝ) * weakCFEta β - u'| < 1 / 2 := hx1_eq.symm ▸ hlt1
      have hu_lo : (v' : ℝ) * weakCFEta β - 1 / 2 < u' := by
        linarith [(abs_lt.mp herr_u).2]
      have hv_r : (cfDen (weakCFDigitsB β) k : ℝ) + 1 ≤ v' := by exact_mod_cast hv'_gt
      have : (cfNum (weakCFDigitsB β) k : ℝ) < (u' : ℝ) := by nlinarith
      exact_mod_cast this
    have hsk_ge1 : (1 : ℝ) ≤ cfDen (weakCFDigitsB β) k := by exact_mod_cast cfDen_pos hb k
    have hrk_ge_sk : (cfDen (weakCFDigitsB β) k : ℝ) ≤ cfNum (weakCFDigitsB β) k := by
      exact_mod_cast (cfNum_bounds (weakCFDigitsB_zero β) hb k).1
    have hB0_eq : (weakCFVecB β k) 0 =
        -(cfNum (weakCFDigitsB β) k : ℝ) * weakCFTheta β - cfDen (weakCFDigitsB β) k := by
      rw [weakCFVecB_def]; simp
    have hB0_neg : (weakCFVecB β k) 0 < 0 := by rw [hB0_eq]; nlinarith
    have h0_lt : |(weakCFVecB β k) 0| < |(u : ℝ) * weakCFTheta β - v| := by
      rw [← hx0_eq, abs_of_neg hB0_neg, hB0_eq]
      have hv'_r : (1 : ℝ) ≤ v' := by exact_mod_cast hv'_pos
      have hu'_r : (1 : ℝ) ≤ u' := by exact_mod_cast hu'_pos
      have h0_pos' : 0 < (v' : ℝ) + weakCFTheta β * u' := by nlinarith
      rw [abs_of_pos h0_pos']
      have hsv : (cfDen (weakCFDigitsB β) k : ℝ) < v' := by
        exact_mod_cast (by omega : cfDen (weakCFDigitsB β) k < v')
      have hru : (cfNum (weakCFDigitsB β) k : ℝ) < u' := by exact_mod_cast hu'_gt_r
      nlinarith
    have hnorm_lt :
        ‖weakCFVecB β k‖ < ‖![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v]‖ := by
      have hB_norm := weakCFVecB_bounds hβ k
      have hB_eq : ‖weakCFVecB β k‖ = |(weakCFVecB β k) 0| := by
        rw [norm_fin_two, abs_of_neg hB0_neg]
        exact max_eq_left (by
          have h1lt : |(weakCFVecB β k) 1| < 1 := by
            have h2 := hB_norm.2.2.2.2
            have h1 : (1 : ℝ) ≤ weakCFCombinedDen β (2 * k + 3) := by
              exact_mod_cast weakCFCombinedDen_pos hβ (2 * k + 3)
            have hdiv : 1 / (weakCFCombinedDen β (2 * k + 3) : ℝ) ≤ 1 :=
              div_le_one_of_le₀ h1 (by positivity)
            linarith
          have h0gt : 2 ≤ -((weakCFVecB β k) 0) := by rw [hB0_eq]; nlinarith
          linarith)
      rw [hB_eq, norm_fin_two]
      exact h0_lt.trans_le (le_max_left _ _)
    have hmean_lt : coordGeomMean (weakCFVecB β k) <
        coordGeomMean ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] := by
      rw [coordGeomMean_fin_two_lt_iff]
      simpa using mul_lt_mul'' h0_lt h1_lt (abs_nonneg _) (abs_nonneg _)
    exact hy_min.2.2 (weakCFVecB β k) (weakCFVecB_mem k) (weakCFVecB_bounds hβ k).1
      ⟨hnorm_lt.le, hmean_lt⟩

private theorem isHyperbolicMinimum_classification_weakCF {β : ℝ} (hβ : 1 < β) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧
      (∀ n ≥ N₁,
        5 * (weakCFCombinedDen β n : ℝ) < 2 * (weakCFCombinedDen β (n + 1) : ℝ) ∧
        5 * (weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 3) : ℝ) <
          (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) ∧
        5 * (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) < 1 / 4) ∧
      (∀ n ≥ N₁, IsHyperbolicMinimum (planarLattice (weakCFTheta β) (weakCFEta β))
        (weakCFSeqVec β n)) ∧
      (∀ y : Fin 2 → ℝ, IsHyperbolicMinimum (planarLattice (weakCFTheta β) (weakCFEta β)) y →
        ‖weakCFSeqVec β N₁‖ ≤ ‖y‖ →
          ∃ n ≥ N₁, y = weakCFSeqVec β n ∨ y = -weakCFSeqVec β n) := by
  have hθ1 := one_lt_weakCFTheta hβ
  have hη1 := one_lt_weakCFEta hβ
  have ha := weakCFDigitsA_ge_two_pub hβ
  have hb := weakCFDigitsB_ge_two_pub hβ
  have hdet : weakCFTheta β * weakCFEta β + 1 ≠ 0 := by nlinarith
  let _ := planarLattice_discreteTopology hdet
  have hlat : IsZLattice ℝ (planarLattice (weakCFTheta β) (weakCFEta β)) :=
    planarLattice_isZLattice hdet
  have ev_ratio : ∀ᶠ n : ℕ in Filter.atTop,
      (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 1) : ℝ) < 2 / 5 :=
    (weakCFCombinedDen_ratio_tendsto_zero hβ).eventually (eventually_lt_nhds (by norm_num))
  have ev_gap : ∀ᶠ n : ℕ in Filter.atTop,
      (5 * (weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 3) : ℝ)) /
        ((weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ)) < 1 :=
    (weakCFCombinedDen_quad_gap_tendsto_zero hβ).eventually (eventually_lt_nhds one_pos)
  have ev_quarter : ∀ᶠ n : ℕ in Filter.atTop,
      (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) < 1 / 20 := by
    have h_two_step : Tendsto (fun n : ℕ ↦
        (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ))
        Filter.atTop (𝓝 0) := by
      have hprod : (fun n : ℕ ↦
          ((weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 1) : ℝ)) *
            ((weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ))) =
          fun n : ℕ ↦ (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) := by
        ext n
        have hdn1 : (weakCFCombinedDen β (n + 1) : ℝ) ≠ 0 := by
          exact_mod_cast (lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 1))).ne'
        field_simp [hdn1]
      rw [← hprod, show (0 : ℝ) = 0 * 0 by ring]
      exact (weakCFCombinedDen_ratio_tendsto_zero hβ).mul
        ((weakCFCombinedDen_ratio_tendsto_zero hβ).comp (tendsto_add_atTop_nat 1))
    exact h_two_step.eventually (eventually_lt_nhds (by norm_num))
  rw [Filter.eventually_atTop] at ev_ratio ev_gap ev_quarter
  obtain ⟨Na, hNa⟩ := ev_ratio
  obtain ⟨Nb, hNb⟩ := ev_gap
  obtain ⟨Nc, hNc⟩ := ev_quarter
  let N₀ : ℕ := max (max 4 (Na + 1)) (max Nb Nc)
  have hN₀_4 : 4 ≤ N₀ := (le_max_left 4 (Na + 1)).trans (le_max_left _ _)
  have hN₀_props : ∀ n ≥ N₀,
      5 * (weakCFCombinedDen β n : ℝ) < 2 * (weakCFCombinedDen β (n + 1) : ℝ) ∧
      5 * (weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 3) : ℝ) <
        (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) ∧
      5 * (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) < 1 / 4 := by
    intro n hn
    have hdn1_pos : (0 : ℝ) < weakCFCombinedDen β (n + 1) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 1))
    have hdn2_pos : (0 : ℝ) < weakCFCombinedDen β (n + 2) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 2))
    have hdn_pos : (0 : ℝ) < weakCFCombinedDen β n := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ n)
    have hr1 : (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 1) : ℝ) < 2 / 5 :=
      hNa n ((Nat.le_succ Na).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn)))
    have hr2 := hNb n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hr3 := hNc n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    refine ⟨?_, ?_, ?_⟩
    · have := (div_lt_div_iff₀ hdn1_pos (by norm_num)).mp hr1
      linarith
    · exact (div_lt_one (by positivity)).mp hr2
    · rw [mul_div_assoc]; linarith
  have hN₀_ratio_prev : ∀ n ≥ N₀ - 1,
      5 * (weakCFCombinedDen β n : ℝ) < 2 * (weakCFCombinedDen β (n + 1) : ℝ) := by
    intro n hn
    have hNa1 : Na + 1 ≤ N₀ := (le_max_right 4 (Na + 1)).trans (le_max_left _ _)
    have hdn1_pos : (0 : ℝ) < weakCFCombinedDen β (n + 1) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 1))
    have hr1 := hNa n (by omega)
    have := (div_lt_div_iff₀ hdn1_pos (by norm_num)).mp hr1
    linarith
  have hnorm_mono_N₀ : ∀ m n : ℕ, N₀ ≤ m → m < n →
      ‖weakCFSeqVec β m‖ < ‖weakCFSeqVec β n‖ := by
    have hstep : ∀ k ≥ N₀, ‖weakCFSeqVec β k‖ < ‖weakCFSeqVec β (k + 1)‖ := fun k hk ↦ by
      have h1 := (weakCFSeqVec_bounds hβ k).2.2.1
      have h2 := (weakCFSeqVec_bounds hβ (k + 1)).2.1
      have h3 := (hN₀_props k hk).1
      linarith
    intro m n hm hmn
    have hst : StrictMono (fun t : ℕ ↦ ‖weakCFSeqVec β (N₀ + t)‖) :=
      strictMono_nat_of_lt_succ fun t ↦ hstep (N₀ + t) (by omega)
    have hlt := hst (by omega : m - N₀ < n - N₀)
    simpa [Nat.add_sub_cancel' hm, Nat.add_sub_cancel' (hm.trans hmn.le)] using hlt
  have hmean_anti_N₀ : ∀ m n : ℕ, N₀ ≤ m → m < n →
      coordGeomMean (weakCFSeqVec β n) ^ 2 < coordGeomMean (weakCFSeqVec β m) ^ 2 := by
    have hstep : ∀ k ≥ N₀,
        coordGeomMean (weakCFSeqVec β (k + 1)) ^ 2 < coordGeomMean (weakCFSeqVec β k) ^ 2 :=
      fun k hk ↦ by
      have h1 := (weakCFSeqVec_bounds hβ (k + 1)).2.2.2.2
      have h2 := (weakCFSeqVec_bounds hβ k).2.2.2.1
      have h3 := (hN₀_props k hk).2.1
      linarith
    intro m n hm hmn
    have hst : StrictAnti (fun t : ℕ ↦ coordGeomMean (weakCFSeqVec β (N₀ + t)) ^ 2) :=
      strictAnti_nat_of_succ_lt fun t ↦ hstep (N₀ + t) (by omega)
    have hlt := hst (by omega : m - N₀ < n - N₀)
    simpa [Nat.add_sub_cancel' hm, Nat.add_sub_cancel' (hm.trans hmn.le)] using hlt
  let S_init : Set (Fin 2 → ℝ) :=
    {y : Fin 2 → ℝ | y ∈ planarLattice (weakCFTheta β) (weakCFEta β) ∧
      y ≠ 0 ∧ ‖y‖ ≤ ‖weakCFSeqVec β N₀‖}
  have hS_init_fin : S_init.Finite :=
    (finite_mem_and_norm_le (planarLattice (weakCFTheta β) (weakCFEta β))
      ‖weakCFSeqVec β N₀‖).subset fun _ hy ↦ ⟨hy.1, hy.2.2⟩
  have hpos_all : ∀ y ∈ planarLattice (weakCFTheta β) (weakCFEta β), y ≠ 0 →
      0 < coordGeomMean y ^ 2 := by
    intro y hyΛ hy0
    rw [mem_planarLattice_iff] at hyΛ
    obtain ⟨u, v, rfl⟩ := hyΛ
    have huv : ¬ (u = 0 ∧ v = 0) := fun h ↦ hy0 ((vec_planarLattice_eq_zero_iff hdet).mpr h)
    have h0_ne : (u : ℝ) * weakCFTheta β - v ≠ 0 := by
      intro h0
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp only [Int.cast_zero, zero_mul, zero_sub, neg_eq_zero, Int.cast_eq_zero] at h0
        exact huv ⟨rfl, h0⟩
      have hrat : cfReal (weakCFDigitsA β) = ((v : ℚ) / (u : ℚ) : ℚ) := by
        rw [← weakCFTheta_def]; push_cast; field_simp [Int.cast_ne_zero.mpr hu0]; linarith
      exact (irrational_cfReal ha).ne_rat _ hrat
    have h1_ne : (u : ℝ) + weakCFEta β * v ≠ 0 := by
      intro h1
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_eq_zero] at h1
        exact huv ⟨h1, rfl⟩
      have hrat : cfReal (weakCFDigitsB β) = ((-u : ℚ) / (v : ℚ) : ℚ) := by
        rw [← weakCFEta_def]; push_cast; field_simp [Int.cast_ne_zero.mpr hv0]; linarith
      exact (irrational_cfReal hb).ne_rat _ hrat
    have hsq : coordGeomMean ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] ^ 2 =
        |(u : ℝ) * weakCFTheta β - v| * |(u : ℝ) + weakCFEta β * v| := by
      rw [coordGeomMean_fin_two, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, Real.rpow_one]
      simp
    rw [hsq]
    exact mul_pos (abs_pos.mpr h0_ne) (abs_pos.mpr h1_ne)
  obtain ⟨m_init, hm_init_pos, hm_init⟩ :
      ∃ m_init : ℝ, 0 < m_init ∧ ∀ y ∈ S_init, m_init ≤ coordGeomMean y ^ 2 := by
    rcases S_init.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, zero_lt_one, fun y hy ↦ by simp [hempty] at hy⟩
    · obtain ⟨w, hw, hwmin⟩ := Set.exists_min_image S_init (fun z ↦ coordGeomMean z ^ 2)
        hS_init_fin hne
      exact ⟨coordGeomMean w ^ 2, hpos_all w hw.1 hw.2.1, hwmin⟩
  have h_tend_prod_zero : Tendsto (fun n : ℕ ↦
      5 * (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ))
      Filter.atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ))
        Filter.atTop (𝓝 0) := by
      have hprod : (fun n : ℕ ↦
          ((weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 1) : ℝ)) *
            ((weakCFCombinedDen β (n + 1) : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ))) =
          fun n : ℕ ↦ (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) := by
        ext n
        have hdn1 : (weakCFCombinedDen β (n + 1) : ℝ) ≠ 0 := by
          exact_mod_cast (lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 1))).ne'
        field_simp [hdn1]
      rw [← hprod, show (0 : ℝ) = 0 * 0 by ring]
      exact (weakCFCombinedDen_ratio_tendsto_zero hβ).mul
        ((weakCFCombinedDen_ratio_tendsto_zero hβ).comp (tendsto_add_atTop_nat 1))
    simpa [mul_div_assoc] using h1.const_mul 5
  obtain ⟨N₁, hN₁_ge, hN₁_small⟩ :=
    ((eventually_ge_atTop (N₀ + 1)).and
      (h_tend_prod_zero.eventually (eventually_lt_nhds hm_init_pos))).exists
  have hclass_from : ∀ N ≥ N₀, ∀ y : Fin 2 → ℝ,
      IsHyperbolicMinimum (planarLattice (weakCFTheta β) (weakCFEta β)) y →
      ‖weakCFSeqVec β N‖ ≤ ‖y‖ →
        ∃ n ≥ N, y = weakCFSeqVec β n ∨ y = -weakCFSeqVec β n := by
    intro N hN_ge y hy_min hy_norm
    have hprod_y_le : coordGeomMean y ^ 2 ≤ coordGeomMean (weakCFSeqVec β N) ^ 2 := by
      by_contra! hgt
      have h1 : coordGeomMean (weakCFSeqVec β N) < coordGeomMean y :=
        (sq_lt_sq₀ (coordGeomMean_nonneg _) (coordGeomMean_nonneg _)).mp hgt
      exact hy_min.2.2 (weakCFSeqVec β N) (weakCFSeqVec_mem N)
        (weakCFSeqVec_bounds hβ N).1 ⟨hy_norm, h1⟩
    have hprod_y_lt_quarter : coordGeomMean y ^ 2 < 1 / 4 := by
      have h1 := (weakCFSeqVec_bounds hβ N).2.2.2.2
      have h2 := (hN₀_props N hN_ge).2.2
      linarith
    obtain ⟨u, v, rfl⟩ := mem_planarLattice_iff.mp hy_min.1
    have huv : ¬ (u = 0 ∧ v = 0) :=
      fun h ↦ hy_min.2.1 ((vec_planarLattice_eq_zero_iff hdet).mpr h)
    by_cases hlt0 : |(u : ℝ) * weakCFTheta β - v| < 1 / 2
    · exact isHyperbolicMinimum_weakCF_branchA hβ hN₀_4 hN_ge hN₀_ratio_prev
        huv hy_min hy_norm hlt0
    · push Not at hlt0
      by_cases hlt1 : |(u : ℝ) + weakCFEta β * v| < 1 / 2
      · exact isHyperbolicMinimum_weakCF_branchB hβ hN₀_4 hN_ge hN₀_ratio_prev
          huv hy_min hy_norm hlt1
      · push Not at hlt1
        exfalso
        have hsq_ge : 1 / 4 ≤
            coordGeomMean ![(u : ℝ) * weakCFTheta β - v, (u : ℝ) + weakCFEta β * v] ^ 2 := by
          rw [coordGeomMean_fin_two, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, Real.rpow_one]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          nlinarith
        linarith
  have hvec_min : ∀ n ≥ N₁,
      IsHyperbolicMinimum (planarLattice (weakCFTheta β) (weakCFEta β)) (weakCFSeqVec β n) := by
    intro n hn
    refine ⟨weakCFSeqVec_mem n, (weakCFSeqVec_bounds hβ n).1, fun z hzΛ hz0 ⟨hz_norm, hz_mean⟩ ↦ ?_⟩
    obtain ⟨y, hy_min, hy_norm, hy_mean⟩ := exists_isHyperbolicMinimumWRT_le
      (normSeminorm ℝ (Fin 2 → ℝ)) (fun _ hv ↦ norm_eq_zero.mp hv)
      (planarLattice (weakCFTheta β) (weakCFEta β)) hzΛ hz0
    have hy_mean_lt : coordGeomMean y < coordGeomMean (weakCFSeqVec β n) :=
      hy_mean.trans_lt hz_mean
    have hy_sq_lt : coordGeomMean y ^ 2 < coordGeomMean (weakCFSeqVec β n) ^ 2 :=
      pow_lt_pow_left₀ hy_mean_lt (coordGeomMean_nonneg _) two_ne_zero
    have hn_N₀ : N₀ ≤ n := by omega
    have hn_sq_lt_init : coordGeomMean (weakCFSeqVec β n) ^ 2 < m_init := by
      have h1 : coordGeomMean (weakCFSeqVec β n) ^ 2 ≤ coordGeomMean (weakCFSeqVec β N₁) ^ 2 := by
        rcases eq_or_lt_of_le hn with rfl | hgt
        · exact le_rfl
        · exact (hmean_anti_N₀ N₁ n (by omega) hgt).le
      have h2 := (weakCFSeqVec_bounds hβ N₁).2.2.2.2
      linarith
    by_cases hy_small : ‖y‖ < ‖weakCFSeqVec β N₀‖
    · have hy_in : y ∈ S_init := ⟨hy_min.1, hy_min.2.1, hy_small.le⟩
      have hm_le := hm_init y hy_in
      linarith
    · push Not at hy_small
      obtain ⟨m, hm_ge, hmy⟩ := hclass_from N₀ le_rfl y hy_min hy_small
      have hnorm_y_eq : ‖y‖ = ‖weakCFSeqVec β m‖ := by
        rcases hmy with rfl | rfl <;> simp
      have hmean_y_eq : coordGeomMean y ^ 2 = coordGeomMean (weakCFSeqVec β m) ^ 2 := by
        rcases hmy with rfl | rfl <;> simp
      have hm_le_n : m ≤ n := by
        by_contra! hnm
        have hlt := hnorm_mono_N₀ n m hn_N₀ hnm
        have : ‖y‖ ≤ ‖weakCFSeqVec β n‖ := hy_norm.trans hz_norm
        linarith
      rcases eq_or_lt_of_le hm_le_n with rfl | hmn
      · linarith
      · have hlt := hmean_anti_N₀ m n hm_ge hmn
        linarith
  exact ⟨N₁, by omega, fun n hn ↦ hN₀_props n (by omega), hvec_min,
    fun y hy_min hy_norm ↦ hclass_from N₁ (by omega) y hy_min hy_norm⟩

/-- The planar lattice $\Gamma_{\theta,\eta}$ of Construction B ($\beta > 1$) is discrete and
full-rank, admits a sequence of successive hyperbolic minima $(\mathbf{x}_k)_{k \in \mathbb{N}}$
(with respect to the supremum norm) satisfying $\|\mathbf{x}_{k+1}\| \asymp \|\mathbf{x}_k\|^\beta$
and $\Pi(\mathbf{x}_k) \asymp \|\mathbf{x}_k\|^{(1 - \beta^2)/2}$. -/
theorem exists_successiveHyperbolicMinima_planarLattice_weakCF {β : ℝ} (hβ : 1 < β) :
    let θ := weakCFTheta β
    let η := weakCFEta β
    have hdet : θ * η + 1 ≠ 0 := by
      have hθ1 := one_lt_weakCFTheta hβ
      have hη1 := one_lt_weakCFEta hβ
      nlinarith
    let _ := planarLattice_discreteTopology hdet
    ∃ x : ℕ → Fin 2 → ℝ,
      IsSuccessiveHyperbolicMinimaSeq (normSeminorm ℝ (Fin 2 → ℝ)) (planarLattice θ η) x ∧
      (∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
        a₁ * ‖x k‖ ^ β ≤ ‖x (k + 1)‖ ∧ ‖x (k + 1)‖ ≤ a₂ * ‖x k‖ ^ β) ∧
      (∃ b₁ b₂ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
        b₁ * ‖x k‖ ^ ((1 - β ^ 2) / 2) ≤ coordGeomMean (x k) ∧
          coordGeomMean (x k) ≤ b₂ * ‖x k‖ ^ ((1 - β ^ 2) / 2)) := by
  intro θ η hdet hdisc
  have hlat : IsZLattice ℝ (planarLattice θ η) := planarLattice_isZLattice hdet
  have hN_zero : ∀ v : Fin 2 → ℝ, normSeminorm ℝ (Fin 2 → ℝ) v = 0 → v = 0 := fun v hv ↦
    norm_eq_zero.mp hv
  obtain ⟨N₁, hN₁_4, hN₁_props, hvec_min, hclass⟩ := isHyperbolicMinimum_classification_weakCF hβ
  have hpos : ∀ v ∈ planarLattice θ η, v ≠ 0 → 0 < coordGeomMean v := fun v hvΛ hv0 ↦ by
    by_contra! hle
    have h0 : coordGeomMean v = 0 := le_antisymm hle (coordGeomMean_nonneg v)
    obtain ⟨u, w, rfl⟩ := mem_planarLattice_iff.mp hvΛ
    have huv : ¬ (u = 0 ∧ w = 0) := fun h ↦ hv0 ((vec_planarLattice_eq_zero_iff hdet).mpr h)
    have h0_ne : (u : ℝ) * θ - w ≠ 0 := by
      intro hz
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp only [Int.cast_zero, zero_mul, zero_sub, neg_eq_zero, Int.cast_eq_zero] at hz
        exact huv ⟨rfl, hz⟩
      exact (irrational_cfReal (weakCFDigitsA_ge_two_pub hβ)).ne_rat ((w : ℚ) / (u : ℚ)) (by
        change θ = _; push_cast; field_simp [Int.cast_ne_zero.mpr hu0]; linarith)
    have h1_ne : (u : ℝ) + η * w ≠ 0 := by
      intro hz
      have hw0 : w ≠ 0 := by
        rintro rfl
        simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_eq_zero] at hz
        exact huv ⟨hz, rfl⟩
      exact (irrational_cfReal (weakCFDigitsB_ge_two_pub hβ)).ne_rat ((-u : ℚ) / (w : ℚ)) (by
        change η = _; push_cast; field_simp [Int.cast_ne_zero.mpr hw0]; linarith)
    have hsq : coordGeomMean ![(u : ℝ) * θ - w, (u : ℝ) + η * w] ^ 2 =
        |(u : ℝ) * θ - w| * |(u : ℝ) + η * w| := by
      rw [coordGeomMean_fin_two, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, Real.rpow_one]
      simp
    have hpos_sq : 0 < coordGeomMean ![(u : ℝ) * θ - w, (u : ℝ) + η * w] ^ 2 := by
      rw [hsq]; exact mul_pos (abs_pos.mpr h0_ne) (abs_pos.mpr h1_ne)
    rw [h0, sq, mul_zero] at hpos_sq
    exact lt_irrefl 0 hpos_sq
  have hsmall : ∀ ε > 0, ∃ v ∈ planarLattice θ η, v ≠ 0 ∧ coordGeomMean v < ε := by
    intro ε hε
    have hexp_neg : (1 - β ^ 2) / 2 < 0 := by nlinarith
    have h_tend_zero : Tendsto (fun t : ℝ ↦ 5 ^ ((1 : ℝ) / 2) * t ^ ((1 - β ^ 2) / 2))
        Filter.atTop (𝓝 0) := by
      have h1 : (fun t : ℝ ↦ 5 ^ ((1 : ℝ) / 2) * t ^ ((1 - β ^ 2) / 2)) =
          fun t : ℝ ↦ 5 ^ ((1 : ℝ) / 2) * t ^ (-((β ^ 2 - 1) / 2)) := by
        ext t; congr 2; ring
      rw [h1]
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (β ^ 2 - 1) / 2)).const_mul _
    have h_tend_den_seq : Tendsto (fun n : ℕ ↦
        5 ^ ((1 : ℝ) / 2) * (weakCFCombinedDen β n : ℝ) ^ ((1 - β ^ 2) / 2))
        Filter.atTop (𝓝 0) := h_tend_zero.comp (weakCFCombinedDen_tendsto_atTop hβ)
    obtain ⟨n, hn_lt, hn4⟩ :=
      ((h_tend_den_seq.eventually (eventually_lt_nhds hε)).and (eventually_ge_atTop 4)).exists
    refine ⟨weakCFSeqVec β n, weakCFSeqVec_mem n, (weakCFSeqVec_bounds hβ n).1, ?_⟩
    have hdn_pos : (0 : ℝ) < weakCFCombinedDen β n := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ n)
    have hdn2_pow : (weakCFCombinedDen β n : ℝ) ^ (β ^ 2) ≤ weakCFCombinedDen β (n + 2) := by
      have h1 := (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 1) (by omega)).1.le
      have h2 := (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 2) (by omega)).1.le
      rw [show n + 1 - 1 = n by omega] at h1
      rw [show n + 2 - 1 = n + 1 by omega] at h2
      calc (weakCFCombinedDen β n : ℝ) ^ (β ^ 2)
          = ((weakCFCombinedDen β n : ℝ) ^ β) ^ β := by
            rw [← Real.rpow_mul hdn_pos.le, ← sq]
        _ ≤ (weakCFCombinedDen β (n + 1) : ℝ) ^ β := by gcongr
        _ ≤ weakCFCombinedDen β (n + 2) := h2
    have hsq_le : coordGeomMean (weakCFSeqVec β n) ^ 2 ≤
        5 * (weakCFCombinedDen β n : ℝ) ^ (1 - β ^ 2) := by
      have hub := (weakCFSeqVec_bounds hβ n).2.2.2.2
      have hdiv : (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) ≤
          (weakCFCombinedDen β n : ℝ) ^ (1 - β ^ 2) := by
        rw [show (1 - β ^ 2 : ℝ) = 1 + (-(β ^ 2)) by ring, Real.rpow_add hdn_pos, Real.rpow_one,
          Real.rpow_neg hdn_pos.le, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (Real.rpow_pos_of_pos hdn_pos _) hdn2_pow) hdn_pos.le
      rw [mul_div_assoc] at hub
      exact hub.le.trans (mul_le_mul_of_nonneg_left hdiv (by norm_num))
    have hsqrt := Real.rpow_le_rpow (sq_nonneg _) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h1 : (coordGeomMean (weakCFSeqVec β n) ^ 2) ^ ((1 : ℝ) / 2) =
        coordGeomMean (weakCFSeqVec β n) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (coordGeomMean_nonneg _), Nat.cast_ofNat,
        mul_one_div_cancel two_ne_zero, Real.rpow_one]
    rw [h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hdn_pos.le _),
      ← Real.rpow_mul hdn_pos.le] at hsqrt
    have hpow_eq : (1 - β ^ 2) * (1 / 2 : ℝ) = (1 - β ^ 2) / 2 := by ring
    rw [hpow_eq] at hsqrt
    exact hsqrt.trans_lt hn_lt
  obtain ⟨x, hx⟩ := exists_isSuccessiveHyperbolicMinimaSeq (by decide : 1 ≤ 2) (planarLattice θ η)
    hN_zero hpos hsmall
  obtain ⟨K₀, hK₀, hK₀_min⟩ := hx.2.2 (weakCFSeqVec β N₁) (hvec_min N₁ le_rfl)
  change ‖weakCFSeqVec β N₁‖ = ‖x K₀‖ at hK₀
  have hshift : ∀ t : ℕ,
      ‖x (K₀ + t)‖ = ‖weakCFSeqVec β (N₁ + t)‖ ∧
        coordGeomMean (x (K₀ + t)) = coordGeomMean (weakCFSeqVec β (N₁ + t)) := by
    intro t
    induction t with
    | zero => exact ⟨hK₀.symm, hK₀_min.symm⟩
    | succ t ih =>
      obtain ⟨j, hjN, hj_mean⟩ := hx.2.2 (weakCFSeqVec β (N₁ + (t + 1)))
        (hvec_min (N₁ + (t + 1)) (by omega))
      change ‖weakCFSeqVec β (N₁ + (t + 1))‖ = ‖x j‖ at hjN
      have hnorm_succ : ‖x (K₀ + t)‖ < ‖x j‖ := by
        have hstep : ‖weakCFSeqVec β (N₁ + t)‖ < ‖weakCFSeqVec β (N₁ + (t + 1))‖ := by
          have h1 := (weakCFSeqVec_bounds hβ (N₁ + t)).2.2.1
          have h2 := (weakCFSeqVec_bounds hβ (N₁ + (t + 1))).2.1
          have h3 := (hN₁_props (N₁ + t) (by omega)).1
          rw [show N₁ + t + 1 = N₁ + (t + 1) by omega] at h3
          linarith
        rw [ih.1, ← hjN]; exact hstep
      have hj_gt : K₀ + t < j := hx.2.1.lt_iff_lt.mp hnorm_succ
      have hj_le : j ≤ K₀ + t + 1 := by
        by_contra! hbig
        have h_next_lt : ‖x (K₀ + t + 1)‖ < ‖x j‖ := hx.2.1 hbig
        have h_next_ge : ‖weakCFSeqVec β N₁‖ ≤ ‖x (K₀ + t + 1)‖ := by
          have h1 : ‖x K₀‖ < ‖x (K₀ + t + 1)‖ := hx.2.1 (by omega)
          change ‖x K₀‖ < ‖x (K₀ + t + 1)‖ at h1
          linarith
        obtain ⟨m, hm_ge, hxm⟩ := hclass (x (K₀ + t + 1)) (hx.1 (K₀ + t + 1)) h_next_ge
        have hnorm_eq_m : ‖x (K₀ + t + 1)‖ = ‖weakCFSeqVec β m‖ := by
          rcases hxm with h | h <;> simp [h]
        have h_btwn : ‖weakCFSeqVec β (N₁ + t)‖ < ‖weakCFSeqVec β m‖ ∧
            ‖weakCFSeqVec β m‖ < ‖weakCFSeqVec β (N₁ + (t + 1))‖ := by
          have hlt1 : ‖x (K₀ + t)‖ < ‖x (K₀ + t + 1)‖ := hx.2.1 (by omega)
          exact ⟨by rw [← ih.1, ← hnorm_eq_m]; exact hlt1,
            by rw [← hnorm_eq_m, hjN]; exact h_next_lt⟩
        have hm_gt : N₁ + t < m := by
          by_contra! hle
          have hle_n : ‖weakCFSeqVec β m‖ ≤ ‖weakCFSeqVec β (N₁ + t)‖ := by
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · have hden : weakCFCombinedDen β m ≤ weakCFCombinedDen β (N₁ + t - 1) := by
                rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
                · rw [← hm0, weakCFCombinedDen_zero']
                  exact weakCFCombinedDen_pos hβ (N₁ + t - 1)
                · have hmono := (weakCFCombinedDen_succ_strictMono hβ).monotone
                    (show m - 1 ≤ N₁ + t - 2 by omega)
                  rwa [show m - 1 + 1 = m by omega, show N₁ + t - 2 + 1 = N₁ + t - 1 by omega]
                    at hmono
              have h1 := (weakCFSeqVec_bounds hβ m).2.2.1
              have h2 := (weakCFSeqVec_bounds hβ (N₁ + t)).2.1
              have h3 := (hN₁_props (N₁ + t - 1) (by omega)).1
              rw [show N₁ + t - 1 + 1 = N₁ + t by omega] at h3
              have hden_r : (weakCFCombinedDen β m : ℝ) ≤ weakCFCombinedDen β (N₁ + t - 1) := by
                exact_mod_cast hden
              linarith
          linarith
        have hm_lt : m < N₁ + (t + 1) := by
          by_contra! hle
          have hle_n : ‖weakCFSeqVec β (N₁ + (t + 1))‖ ≤ ‖weakCFSeqVec β m‖ := by
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · have hden :
                  weakCFCombinedDen β (N₁ + (t + 1)) ≤ weakCFCombinedDen β (m - 1) := by
                have hmono := (weakCFCombinedDen_succ_strictMono hβ).monotone
                  (show N₁ + t ≤ m - 2 by omega)
                rwa [show N₁ + t + 1 = N₁ + (t + 1) by omega,
                  show m - 2 + 1 = m - 1 by omega] at hmono
              have h1 := (weakCFSeqVec_bounds hβ (N₁ + (t + 1))).2.2.1
              have h2 := (weakCFSeqVec_bounds hβ m).2.1
              have h3 := (hN₁_props (m - 1) (by omega)).1
              rw [show m - 1 + 1 = m by omega] at h3
              have hden_r : (weakCFCombinedDen β (N₁ + (t + 1)) : ℝ) ≤
                  weakCFCombinedDen β (m - 1) := by exact_mod_cast hden
              linarith
          linarith
        omega
      have hj_eq : j = K₀ + t + 1 := by omega
      rw [hj_eq] at hjN hj_mean
      exact ⟨hjN.symm, hj_mean.symm⟩
  -- Now read off `‖x (k + 1)‖ ≍ ‖x k‖^β` and `Π(x k) ≍ ‖x k‖^{(1 - β^2)/2}` for `k ≥ K₀`!
  refine ⟨x, hx, ?_, ?_⟩
  · refine ⟨(2 : ℝ) / 5 ^ β, 10 / 2 ^ β, by positivity, by positivity, K₀, fun k hk ↦ ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = K₀ + t := ⟨k - K₀, (Nat.add_sub_cancel' hk).symm⟩
    have h0 := hshift t
    have h1 := hshift (t + 1)
    have hb0 := weakCFSeqVec_bounds hβ (N₁ + t)
    have hb1 := weakCFSeqVec_bounds hβ (N₁ + (t + 1))
    have hd_rpow := weakCFCombinedDen_succ_rpow_bounds hβ (n := N₁ + t + 1) (by omega)
    rw [show N₁ + t + 1 - 1 = N₁ + t by omega] at hd_rpow
    have hdn_pos : (0 : ℝ) < weakCFCombinedDen β (N₁ + t) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (N₁ + t))
    constructor
    · calc ((2 : ℝ) / 5 ^ β) * ‖x (K₀ + t)‖ ^ β
          = ((2 : ℝ) / 5 ^ β) * ‖weakCFSeqVec β (N₁ + t)‖ ^ β := by rw [h0.1]
        _ ≤ ((2 : ℝ) / 5 ^ β) * (5 * (weakCFCombinedDen β (N₁ + t) : ℝ)) ^ β := by
            gcongr; exact hb0.2.2.1.le
        _ = 2 * (weakCFCombinedDen β (N₁ + t) : ℝ) ^ β := by
            rw [Real.mul_rpow (by norm_num) hdn_pos.le]
            field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) β).ne']
        _ ≤ 2 * (weakCFCombinedDen β (N₁ + t + 1) : ℝ) := by gcongr; exact hd_rpow.1.le
        _ ≤ ‖weakCFSeqVec β (N₁ + (t + 1))‖ := hb1.2.1.le
        _ = ‖x (K₀ + t + 1)‖ := h1.1.symm
    · calc ‖x (K₀ + t + 1)‖ = ‖weakCFSeqVec β (N₁ + (t + 1))‖ := h1.1
        _ ≤ 5 * (weakCFCombinedDen β (N₁ + t + 1) : ℝ) := hb1.2.2.1.le
        _ ≤ 5 * (2 * (weakCFCombinedDen β (N₁ + t) : ℝ) ^ β) := by gcongr; exact hd_rpow.2.le
        _ = (10 / 2 ^ β) * (2 * (weakCFCombinedDen β (N₁ + t) : ℝ)) ^ β := by
            rw [Real.mul_rpow (by norm_num) hdn_pos.le]
            field_simp [(Real.rpow_pos_of_pos zero_lt_two β).ne']; ring
        _ ≤ (10 / 2 ^ β) * ‖weakCFSeqVec β (N₁ + t)‖ ^ β := by
            gcongr; exact hb0.2.1.le
        _ = (10 / 2 ^ β) * ‖x (K₀ + t)‖ ^ β := by rw [h0.1]
  · refine ⟨((1 / 2 ^ (β + 1)) * (5 / 2 : ℝ) ^ (1 - β ^ 2)) ^ ((1 : ℝ) / 2) / 40,
        (5 * 2 ^ (β + 1)) ^ ((1 : ℝ) / 2) * 5 ^ (-(1 - β ^ 2) / 2),
        by positivity, by positivity, K₀, fun k hk ↦ ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = K₀ + t := ⟨k - K₀, (Nat.add_sub_cancel' hk).symm⟩
    have h0 := hshift t
    constructor
    · exact weakCF_product_lower_all hβ (hx.1 (K₀ + t)).1 (hx.1 (K₀ + t)).2.1
    · rw [h0.2, h0.1]
      exact weakCF_upper_on_seqVec hβ (by omega)

private theorem ereal_coe_le_of_forall_lt_weak {γ : ℝ} {M : EReal}
    (h : ∀ δ : ℝ, δ < γ → (δ : EReal) ≤ M) : (γ : EReal) ≤ M := by
  by_contra! hlt
  induction M using EReal.rec with
  | bot => exact not_le_of_gt (EReal.bot_lt_coe (γ - 1)) (h (γ - 1) (by linarith))
  | coe m =>
    have hm : m < γ := EReal.coe_lt_coe_iff.mp hlt
    have hmid := EReal.coe_le_coe_iff.mp (h ((m + γ) / 2) (by linarith))
    linarith
  | top => exact not_top_lt hlt

private theorem weakUniformExponent_eq_of_asymp {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} (hN : ∀ v, N v = 0 → v = 0)
    {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    {x : ℕ → Fin d → ℝ} (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x)
    {β : ℝ} (hβ : 1 < β)
    (hnorm_asymp : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      a₁ * (N (x k)) ^ β ≤ N (x (k + 1)) ∧ N (x (k + 1)) ≤ a₂ * (N (x k)) ^ β)
    (hprod_asymp : ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      b₁ * (N (x k)) ^ ((1 - β ^ 2) / 2) ≤ coordGeomMean (x k) ∧
        coordGeomMean (x k) ≤ b₂ * (N (x k)) ^ ((1 - β ^ 2) / 2)) :
    weakUniformExponent Λ = (((β - β⁻¹) / 2 : ℝ) : EReal) := by
  rw [weakUniformExponent_eq_sSup_of_isSuccessiveHyperbolicMinimaSeq hN hx]
  obtain ⟨a₁, a₂, ha₁, ha₂, Ka, ha⟩ := hnorm_asymp
  obtain ⟨b₁, b₂, hb₁, hb₂, Kb, hb⟩ := hprod_asymp
  have htendsto := hx.tendsto_seminorm_atTop hN
  have hNx_pos : ∀ k, 0 < N (x k) := fun k ↦ by
    by_contra! hle
    exact (hx.1 k).2.1 (hN _ (le_antisymm hle (apply_nonneg N _)))
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  let target : ℝ := (β - β⁻¹) / 2
  have htarget_pos : 0 < target := by
    have hinv : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
    dsimp [target]; linarith
  have h_prod_exp : (1 - β ^ 2) / 2 = -(β * target) := by
    dsimp [target]; field_simp [hβ_pos.ne']; ring
  refine le_antisymm ?_ ?_
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    rw [EReal.coe_le_coe_iff]
    by_contra! hgt
    obtain ⟨K, hK⟩ := hγ
    have hγ_pos : 0 < γ := htarget_pos.trans hgt
    have hexp_pos : 0 < β * (γ - target) := mul_pos hβ_pos (sub_pos.mpr hgt)
    have htend_pow :
        Tendsto (fun k ↦ b₁ * (N (x k)) ^ (β * (γ - target))) Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop hexp_pos).comp htendsto).const_mul_atTop hb₁
    obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp htend_pow) (a₁ ^ (-γ) + 1)
    let k := max (max K K₁) (max Ka Kb)
    have hkK : K ≤ k := (le_max_left _ _).trans (le_max_left _ _)
    have hkK₁ : K₁ ≤ k := (le_max_right _ _).trans (le_max_left _ _)
    have hkA : Ka ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    have hkB : Kb ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    have h_lo := (hb k hkB).1
    have h_mid := hK k hkK
    have h_hi : (N (x (k + 1))) ^ (-γ) ≤ a₁ ^ (-γ) * (N (x k)) ^ (-(β * γ)) := by
      have h1 : (N (x (k + 1))) ^ (-γ) ≤ (a₁ * (N (x k)) ^ β) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos ha₁ (Real.rpow_pos_of_pos (hNx_pos k) β))
          (ha k hkA).1 (by linarith)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow ha₁.le (Real.rpow_nonneg (hNx_pos k).le β),
        ← Real.rpow_mul (hNx_pos k).le]
      congr 2; ring
    have hcomb : b₁ * (N (x k)) ^ (-(β * target)) ≤ a₁ ^ (-γ) * (N (x k)) ^ (-(β * γ)) := by
      rw [← h_prod_exp]; exact (h_lo.trans h_mid).trans h_hi
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg (hNx_pos k).le (β * γ))
    have hL : b₁ * (N (x k)) ^ (-(β * target)) * (N (x k)) ^ (β * γ) =
        b₁ * (N (x k)) ^ (β * (γ - target)) := by
      rw [mul_assoc, ← Real.rpow_add (hNx_pos k)]; congr 2; ring
    have hR : a₁ ^ (-γ) * (N (x k)) ^ (-(β * γ)) * (N (x k)) ^ (β * γ) = a₁ ^ (-γ) := by
      rw [mul_assoc, ← Real.rpow_add (hNx_pos k), neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hL, hR] at hmul
    linarith [hK₁ k hkK₁]
  · refine ereal_coe_le_of_forall_lt_weak fun δ hδ ↦ ?_
    let γ : ℝ := max δ (target / 2)
    have hγ_pos : 0 < γ := lt_of_lt_of_le (half_pos htarget_pos) (le_max_right _ _)
    have hγ_lt : γ < target := max_lt hδ (half_lt_self htarget_pos)
    have hδ_le : (δ : EReal) ≤ (γ : EReal) := EReal.coe_le_coe_iff.mpr (le_max_left _ _)
    refine hδ_le.trans (le_sSup ⟨γ, ?_, rfl⟩)
    have hexp_pos : 0 < β * (target - γ) := mul_pos hβ_pos (sub_pos.mpr hγ_lt)
    have htend_pow :
        Tendsto (fun k ↦ (N (x k)) ^ (β * (target - γ))) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hexp_pos).comp htendsto
    obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp htend_pow) (b₂ * a₂ ^ γ)
    refine ⟨max K₁ (max Ka Kb), fun k hk ↦ ?_⟩
    have hkK₁ : K₁ ≤ k := (le_max_left _ _).trans hk
    have hkA : Ka ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    have hkB : Kb ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    have hpow_ge : b₂ * a₂ ^ γ ≤ (N (x k)) ^ (β * (target - γ)) := hK₁ k hkK₁
    have h_ub := (hb k hkB).2
    have h_lb_next : a₂ ^ (-γ) * (N (x k)) ^ (-(β * γ)) ≤ (N (x (k + 1))) ^ (-γ) := by
      have h1 : (a₂ * (N (x k)) ^ β) ^ (-γ) ≤ (N (x (k + 1))) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (hNx_pos (k + 1)) (ha k hkA).2 (by linarith)
      refine le_trans ?_ h1
      rw [Real.mul_rpow ha₂.le (Real.rpow_nonneg (hNx_pos k).le β),
        ← Real.rpow_mul (hNx_pos k).le]
      exact le_of_eq (by congr 2; ring)
    have hmid : b₂ * (N (x k)) ^ ((1 - β ^ 2) / 2) ≤ a₂ ^ (-γ) * (N (x k)) ^ (-(β * γ)) := by
      rw [h_prod_exp]
      have hmul := mul_le_mul_of_nonneg_right hpow_ge
        (Real.rpow_nonneg (hNx_pos k).le (-(β * target)))
      have hR : (N (x k)) ^ (β * (target - γ)) * (N (x k)) ^ (-(β * target)) =
          (N (x k)) ^ (-(β * γ)) := by
        rw [← Real.rpow_add (hNx_pos k)]; congr 1; ring
      rw [hR] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg ha₂.le (-γ))
      have hL2 : a₂ ^ (-γ) * (b₂ * a₂ ^ γ * (N (x k)) ^ (-(β * target))) =
          b₂ * (a₂ ^ (-γ) * a₂ ^ γ) * (N (x k)) ^ (-(β * target)) := by ring
      rw [hL2, ← Real.rpow_add ha₂, neg_add_cancel, Real.rpow_zero, mul_one] at hmul2
      exact hmul2
    exact (h_ub.trans hmid).trans h_lb_next

/-- **Construction B weak uniform exponent formula**: for every $\beta > 1$, the planar lattice
$\Gamma_{\theta, \eta}$ has weak uniform Diophantine exponent
$\bar\omega(\Gamma_{\theta,\eta}) = (\beta - \beta^{-1}) / 2$. -/
theorem weakUniformExponent_planarLattice_weakCF {β : ℝ} (hβ : 1 < β) :
    weakUniformExponent (planarLattice (weakCFTheta β) (weakCFEta β)) =
      (((β - β⁻¹) / 2 : ℝ) : EReal) := by
  let θ := weakCFTheta β
  let η := weakCFEta β
  have hdet : θ * η + 1 ≠ 0 := by
    have hθ1 := one_lt_weakCFTheta hβ
    have hη1 := one_lt_weakCFEta hβ
    nlinarith
  let _ := planarLattice_discreteTopology hdet
  obtain ⟨x, hx, hnorm_asymp, hprod_asymp⟩ :=
    exists_successiveHyperbolicMinima_planarLattice_weakCF hβ
  exact weakUniformExponent_eq_of_asymp (fun _ hv ↦ norm_eq_zero.mp hv) hx hβ
    hnorm_asymp hprod_asymp

/-- **Theorem 1, dimension $d = 2$**: $\boldsymbol{\Omega}_2 = [0, +\infty]$. -/
theorem regularExponentSpectrum_two :
    regularExponentSpectrum 2 = Set.Ici (0 : EReal) := by
  refine Set.Subset.antisymm (regularExponentSpectrum_subset_Ici (by decide)) fun ω hω ↦ ?_
  induction ω using EReal.rec with
  | bot => exfalso; exact not_le_of_gt (EReal.bot_lt_coe 0) hω
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_nonneg.mp hω
    let β : ℝ := 2 * r
    have hβ : 0 ≤ β := by positivity
    refine ⟨planarLattice (regularCFReal β) (regularCFReal β), inferInstance, inferInstance, ?_⟩
    rw [diophantineExponent_planarLattice_regularCFReal hβ]
    congr 1; dsimp [β]; ring
  | top => exact top_mem_regularExponentSpectrum (by decide)

/-- **Theorem 2, dimension $d = 2$**: $\bar{\boldsymbol{\Omega}}_2 = [0, +\infty]$. -/
theorem weakUniformExponentSpectrum_two :
    weakUniformExponentSpectrum 2 = Set.Ici (0 : EReal) := by
  refine Set.Subset.antisymm (weakUniformExponentSpectrum_subset_Ici (by decide)) fun ω hω ↦ ?_
  induction ω using EReal.rec with
  | bot => exfalso; exact not_le_of_gt (EReal.bot_lt_coe 0) hω
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_nonneg.mp hω
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · refine ⟨planarLattice (regularCFReal 0) (regularCFReal 0),
        inferInstance, inferInstance, ?_⟩
      have h0_le : (0 : EReal) ≤
          weakUniformExponent (planarLattice (regularCFReal 0) (regularCFReal 0)) :=
        zero_le_weakUniformExponent (by decide) _
      have hle_0 :
          weakUniformExponent (planarLattice (regularCFReal 0) (regularCFReal 0)) ≤ (0 : EReal) :=
        (weakUniformExponent_le_diophantineExponent _).trans_eq (by
          rw [diophantineExponent_planarLattice_regularCFReal le_rfl]; norm_num)
      exact le_antisymm hle_0 h0_le
    · let β : ℝ := r + Real.sqrt (r ^ 2 + 1)
      have hβ_gt1 : 1 < β := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (r ^ 2 + 1) :=
          Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg r])
        dsimp [β]; linarith
      let θ := weakCFTheta β
      let η := weakCFEta β
      have hdet : θ * η + 1 ≠ 0 := by
        have hθ1 := one_lt_weakCFTheta hβ_gt1
        have hη1 := one_lt_weakCFEta hβ_gt1
        nlinarith
      let _ := planarLattice_discreteTopology hdet
      have hlat : IsZLattice ℝ (planarLattice θ η) := planarLattice_isZLattice hdet
      refine ⟨planarLattice θ η, inferInstance, hlat, ?_⟩
      rw [weakUniformExponent_planarLattice_weakCF hβ_gt1]
      congr 1
      have hsq : Real.sqrt (r ^ 2 + 1) ^ 2 = r ^ 2 + 1 := Real.sq_sqrt (by positivity)
      have hprod : (r + Real.sqrt (r ^ 2 + 1)) * (Real.sqrt (r ^ 2 + 1) - r) = 1 := by
        nlinarith
      have hinv : β⁻¹ = Real.sqrt (r ^ 2 + 1) - r := by
        rw [inv_eq_of_mul_eq_one_right hprod]
      dsimp [β] at hinv ⊢
      linarith
  | top => exact top_mem_weakUniformExponentSpectrum (by decide)

end Papers.arxiv_2603_06016


