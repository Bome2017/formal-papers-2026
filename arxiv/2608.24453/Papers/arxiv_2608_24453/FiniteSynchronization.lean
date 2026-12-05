module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2608_24453.ManifoldConvergence
public import Papers.arxiv_2608_24453.OttAntonsenSynchronization
public import Papers.arxiv_2608_24453.UnstableManifoldParam

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Sort

/-!
# Finite-$N$ Synchronization Rates and Counterexamples to Naive Mean-Phase Targeting

This module formalizes Theorem `\label{conv_rate_synchro}` Part (ii) of Kuehn and Landi,
*Unstable Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold*
(`arXiv:2608.24453`), together with a compiling family of counterexamples for every even
$N = 2k \ge 4$ refuting the un-repaired target $\delta_q$ and Euclidean convergence to
$q \underline{1}$, proved under standard Lean axioms.

## Main declarations

- `distToHalfPi`, `abs_cos_eq_sin_distToHalfPi`, `dist_ansatzPhi_neg_alpha_le_of_pos`:
  pointwise circle distance bound $|\varphi_i| \le \pi \min(1, \rho / r_i)$ on $\mathbb{T}$.
- `card_distToHalfPi_le`, `distToHalfPi_sort_ge`: uniform-grid counting and sorted lower bound
  $r_{\sigma(m)} \ge \pi m / (2N)$.
- `wassersteinEDist_empirical_ansatzPhiVec_dirac_neg_rpow_le`,
  `wassersteinEDist_empirical_ansatzPhiVec_dirac_neg_one_le`: static finite-$N$ Wasserstein
  synchronization bounds against $\delta_{-\alpha}$ for $p > 1$ and $p = 1$.
- `conv_rate_synchro_finite_gt_one`, `conv_rate_synchro_finite_one`: repaired dynamic exponential
  synchronization estimates along any solution of the reduced 3D ODE system against
  $\delta_{-\alpha_N(t)}$.
- `alphaOfMeanPhase_zero_zero`, `isReduced3DSolution_const_of_A_zero`,
  `counterexample_even_real_limit`, `counterexample_even_wasserstein_tendsto`,
  `counterexample_conv_rate_synchro_ii_real_limit`,
  `counterexample_conv_rate_synchro_ii_wasserstein`,
  `counterexample_conv_rate_synchro_ii_wasserstein_one`: explicit even-$N$ counterexamples showing
  that trajectories with mean phase $q = 0$ can converge coordinatewise to $\pm \pi$ and in $W_p$
  to $\delta_\pi$ at distance $\pi$ from $\delta_0$.

## Source correspondence (`arXiv:2608.24453`)

- `MFL_CL_connection.tex`: Theorem `\label{conv_rate_synchro}` Part (ii), Steps 1–2.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24453

/-- Positivity of `2 * π` for the circle `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPosFiniteSync : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Positivity of `π` for the half-period circle `AddCircle Real.pi`. -/
local instance instFactPiPosFiniteSync : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-! ### 1. Circle Distance Bound `|\varphi_i| ≤ π min(1, ρ / r_i)` and Uniform Grid Counting -/

section CircleDistanceAndGrid

/-- Distance on `ℝ / πℤ` from `y` to `π / 2 + πℤ`, denoted `r(y)` in the proof of
Theorem `\label{conv_rate_synchro}` Part (ii). -/
noncomputable def distToHalfPi (y : ℝ) : ℝ :=
  dist (y : AddCircle Real.pi) ((Real.pi / 2 : ℝ) : AddCircle Real.pi)

theorem distToHalfPi_def (y : ℝ) :
    distToHalfPi y = dist (y : AddCircle Real.pi) ((Real.pi / 2 : ℝ) : AddCircle Real.pi) := by
  rfl

theorem distToHalfPi_nonneg (y : ℝ) : 0 ≤ distToHalfPi y := dist_nonneg

theorem distToHalfPi_le_half_pi (y : ℝ) : distToHalfPi y ≤ Real.pi / 2 := by
  rw [distToHalfPi_def, dist_eq_norm]
  simpa [abs_of_pos Real.pi_pos] using
    AddCircle.norm_le_half_period Real.pi Real.pi_pos.ne'
      (x := (y : AddCircle Real.pi) - ((Real.pi / 2 : ℝ) : AddCircle Real.pi))

private lemma addCircle_mk_add_int_mul_period (p x : ℝ) (k : ℤ) :
    ((x + (k : ℝ) * p : ℝ) : AddCircle p) = (x : AddCircle p) := by
  change QuotientAddGroup.mk (x + (k : ℝ) * p) = QuotientAddGroup.mk x
  rw [QuotientAddGroup.eq]
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, Int.cast_neg]
  ring

private lemma rep_distToHalfPi (y : ℝ) :
    let u := y - Real.pi / 2 - (⌊y / Real.pi⌋ : ℝ) * Real.pi
    u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      ((y : AddCircle Real.pi) - ((Real.pi / 2 : ℝ) : AddCircle Real.pi) =
        (u : AddCircle Real.pi)) ∧
      distToHalfPi y = |u| := by
  set k : ℤ := ⌊y / Real.pi⌋
  set u : ℝ := y - Real.pi / 2 - (k : ℝ) * Real.pi
  have hlo : (k : ℝ) * Real.pi ≤ y := by
    have := (mul_le_mul_iff_of_pos_right Real.pi_pos).mpr (Int.floor_le (y / Real.pi))
    rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
  have hhi : y < ((k : ℝ) + 1) * Real.pi := by
    have := (mul_lt_mul_iff_of_pos_right Real.pi_pos).mpr (Int.lt_floor_add_one (y / Real.pi))
    rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
  have hu_mem : u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hmk : (y : AddCircle Real.pi) - ((Real.pi / 2 : ℝ) : AddCircle Real.pi) =
      (u : AddCircle Real.pi) := by
    have hsub : (y : AddCircle Real.pi) - ((Real.pi / 2 : ℝ) : AddCircle Real.pi) =
        ((y - Real.pi / 2 : ℝ) : AddCircle Real.pi) := rfl
    rw [hsub, show y - Real.pi / 2 = u + (k : ℝ) * Real.pi by dsimp [u]; ring]
    exact addCircle_mk_add_int_mul_period Real.pi u k
  have hdist : distToHalfPi y = |u| := by
    rw [distToHalfPi_def, dist_eq_norm, hmk]
    exact (AddCircle.norm_coe_eq_abs_iff Real.pi Real.pi_pos.ne').mpr
      (by rw [abs_of_pos Real.pi_pos]; exact abs_le.mpr hu_mem)
  exact ⟨hu_mem, hmk, hdist⟩

theorem abs_cos_eq_sin_distToHalfPi (y : ℝ) : |Real.cos y| = Real.sin (distToHalfPi y) := by
  obtain ⟨hu_mem, _, hdist⟩ := rep_distToHalfPi y
  set k : ℤ := ⌊y / Real.pi⌋
  set u : ℝ := y - Real.pi / 2 - (k : ℝ) * Real.pi
  have hy : y = (u + Real.pi / 2) + (k : ℝ) * Real.pi := by dsimp [u]; ring
  have hcos : |Real.cos y| = |Real.sin u| := by
    rw [hy, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      Real.cos_add_pi_div_two, abs_neg]
  rw [hcos, hdist]
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [hu_mem.2]))]
  · rw [abs_of_neg hu0, show Real.sin u = -Real.sin (-u) by rw [Real.sin_neg, neg_neg], abs_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hu_mem.1]))]

theorem two_div_pi_mul_distToHalfPi_le_abs_cos (y : ℝ) :
    (2 / Real.pi) * distToHalfPi y ≤ |Real.cos y| := by
  rw [abs_cos_eq_sin_distToHalfPi]
  exact Real.mul_le_sin (distToHalfPi_nonneg y) (distToHalfPi_le_half_pi y)

private lemma abs_arctan_le_abs' (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have hlip : LipschitzWith 1 Real.arctan :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (Real.hasDerivAt_arctan t).differentiableAt)
      fun t ↦ by
        change ‖deriv Real.arctan t‖ ≤ 1
        rw [(Real.hasDerivAt_arctan t).deriv, Real.norm_eq_abs, one_div,
          abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + t ^ 2))]
        exact inv_le_one_of_one_le₀ (by nlinarith)
  simpa [Real.dist_eq, Real.arctan_zero] using hlip.dist_le_mul x 0

theorem dist_ansatzPhi_neg_alpha_eq (α β A ξ : ℝ) :
    dist ((ansatzPhi α β A ξ : ℝ) : AddCircle (2 * Real.pi)) (-α : AddCircle (2 * Real.pi)) =
      dist ((ansatzVarphi β A ξ : ℝ) : AddCircle (2 * Real.pi)) 0 := by
  rw [ansatzPhi_def]
  have h1 : ((ansatzVarphi β A ξ - α : ℝ) : AddCircle (2 * Real.pi)) =
      ((ansatzVarphi β A ξ : ℝ) : AddCircle (2 * Real.pi)) +
        (-α : AddCircle (2 * Real.pi)) := by
    rw [sub_eq_add_neg]; rfl
  calc dist ((ansatzVarphi β A ξ - α : ℝ) : AddCircle (2 * Real.pi))
        (-α : AddCircle (2 * Real.pi))
      = dist (((ansatzVarphi β A ξ : ℝ) : AddCircle (2 * Real.pi)) +
          (-α : AddCircle (2 * Real.pi)))
          ((0 : AddCircle (2 * Real.pi)) + (-α : AddCircle (2 * Real.pi))) := by
        rw [h1, zero_add]
    _ = dist ((ansatzVarphi β A ξ : ℝ) : AddCircle (2 * Real.pi)) 0 :=
        dist_add_right _ _ _

theorem dist_ansatzPhi_neg_alpha_le_pi (α β A ξ : ℝ) :
    dist ((ansatzPhi α β A ξ : ℝ) : AddCircle (2 * Real.pi)) (-α : AddCircle (2 * Real.pi)) ≤
      Real.pi :=
  dist_addCircle_le_pi _ _

theorem dist_ansatzPhi_neg_alpha_le_of_pos (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (A ξ : ℝ) (hr : 0 < distToHalfPi (Real.pi * ξ + A)) :
    dist ((ansatzPhi α β A ξ : ℝ) : AddCircle (2 * Real.pi)) (-α : AddCircle (2 * Real.pi)) ≤
      Real.pi * min 1 (((1 - β) / (1 + β)) / distToHalfPi (Real.pi * ξ + A)) := by
  set y : ℝ := Real.pi * ξ + A
  set ρ : ℝ := (1 - β) / (1 + β)
  have hρ_nn : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr hβ1.le) (by linarith)
  rw [mul_min_of_nonneg _ _ Real.pi_pos.le, mul_one]
  refine le_min (dist_ansatzPhi_neg_alpha_le_pi α β A ξ) ?_
  rw [dist_ansatzPhi_neg_alpha_eq]
  set k : ℤ := ⌊(y + Real.pi / 2) / Real.pi⌋
  have hlo : (k : ℝ) * Real.pi ≤ y + Real.pi / 2 := by
    have := (mul_le_mul_iff_of_pos_right Real.pi_pos).mpr
      (Int.floor_le ((y + Real.pi / 2) / Real.pi))
    rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
  have hhi : y + Real.pi / 2 < ((k : ℝ) + 1) * Real.pi := by
    have := (mul_lt_mul_iff_of_pos_right Real.pi_pos).mpr
      (Int.lt_floor_add_one ((y + Real.pi / 2) / Real.pi))
    rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
  have hne : y ≠ Real.pi * ((k : ℝ) - 1 / 2) := by
    intro heq
    have h0 : distToHalfPi y = 0 := by
      rw [distToHalfPi_def, dist_eq_zero, heq,
        show Real.pi * ((k : ℝ) - 1 / 2) = Real.pi / 2 + ((k - 1 : ℤ) : ℝ) * Real.pi by
          push_cast; ring]
      exact addCircle_mk_add_int_mul_period Real.pi (Real.pi / 2) (k - 1)
    linarith
  have hk_mem : y ∈ Set.Ioo (Real.pi * ((k : ℝ) - 1 / 2)) (Real.pi * ((k : ℝ) + 1 / 2)) :=
    ⟨lt_of_le_of_ne (by linarith) hne.symm, by linarith⟩
  have hphi := ansatzVarphi_eq_two_arctan_tan hβ0 hβ1 A ξ k hk_mem
  have hmk : ((ansatzVarphi β A ξ : ℝ) : AddCircle (2 * Real.pi)) =
      ((2 * Real.arctan (ρ * Real.tan y) : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [hphi, show 2 * Real.arctan (ρ * Real.tan y) + 2 * Real.pi * (k : ℝ) =
      2 * Real.arctan (ρ * Real.tan y) + (k : ℝ) * (2 * Real.pi) by ring]
    exact addCircle_mk_add_int_mul_period (2 * Real.pi) _ k
  have hdist_le : dist ((ansatzVarphi β A ξ : ℝ) : AddCircle (2 * Real.pi)) 0 ≤
      |2 * Real.arctan (ρ * Real.tan y)| := by
    rw [hmk, dist_zero_right]
    simpa only [Real.norm_eq_abs] using
      (QuotientAddGroup.norm_mk_le_norm (m := 2 * Real.arctan (ρ * Real.tan y)) :
        ‖((2 * Real.arctan (ρ * Real.tan y) : ℝ) : AddCircle (2 * Real.pi))‖ ≤
          ‖2 * Real.arctan (ρ * Real.tan y)‖)
  have hcos_ge : (2 / Real.pi) * distToHalfPi y ≤ |Real.cos y| :=
    two_div_pi_mul_distToHalfPi_le_abs_cos y
  have hcos_pos : 0 < |Real.cos y| := lt_of_lt_of_le (by positivity) hcos_ge
  calc dist ((ansatzVarphi β A ξ : ℝ) : AddCircle (2 * Real.pi)) 0
      ≤ |2 * Real.arctan (ρ * Real.tan y)| := hdist_le
    _ = 2 * |Real.arctan (ρ * Real.tan y)| := by rw [abs_mul, abs_of_pos zero_lt_two]
    _ ≤ 2 * |ρ * Real.tan y| := mul_le_mul_of_nonneg_left (abs_arctan_le_abs' _) zero_le_two
    _ = 2 * ρ * (|Real.sin y| / |Real.cos y|) := by
        rw [abs_mul, abs_of_nonneg hρ_nn, Real.tan_eq_sin_div_cos, abs_div]; ring
    _ ≤ 2 * ρ * (1 / |Real.cos y|) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.abs_sin_le_one y) hcos_pos.le) (by positivity)
    _ = 2 * ρ / |Real.cos y| := by ring
    _ ≤ 2 * ρ / ((2 / Real.pi) * distToHalfPi y) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcos_ge
    _ = Real.pi * (ρ / distToHalfPi y) := by field_simp [Real.pi_pos.ne', hr.ne']

private lemma abs_sub_rep_ge_pi_div_N {N : ℕ} (hN : 1 ≤ N) (A : ℝ) {i j : Fin N} (hij : i ≠ j)
    {ui uj : ℝ}
    (hui : ((Real.pi * ansatzNode N i + A : ℝ) : AddCircle Real.pi) -
        ((Real.pi / 2 : ℝ) : AddCircle Real.pi) = (ui : AddCircle Real.pi))
    (huj : ((Real.pi * ansatzNode N j + A : ℝ) : AddCircle Real.pi) -
        ((Real.pi / 2 : ℝ) : AddCircle Real.pi) = (uj : AddCircle Real.pi)) :
    Real.pi / (N : ℝ) ≤ |ui - uj| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdiff_mk : ((ui - uj : ℝ) : AddCircle Real.pi) =
      ((Real.pi * (ansatzNode N i - ansatzNode N j) : ℝ) : AddCircle Real.pi) := by
    have h1 : ((ui - uj : ℝ) : AddCircle Real.pi) =
        (ui : AddCircle Real.pi) - (uj : AddCircle Real.pi) := rfl
    rw [h1, ← hui, ← huj, sub_sub_sub_cancel_right]
    have h2 : ((Real.pi * ansatzNode N i + A : ℝ) : AddCircle Real.pi) -
        ((Real.pi * ansatzNode N j + A : ℝ) : AddCircle Real.pi) =
        (((Real.pi * ansatzNode N i + A) - (Real.pi * ansatzNode N j + A) : ℝ) :
          AddCircle Real.pi) := rfl
    rw [h2]; congr 1; ring
  have hnorm_le : ‖((ui - uj : ℝ) : AddCircle Real.pi)‖ ≤ |ui - uj| := by
    simpa only [Real.norm_eq_abs] using
      (QuotientAddGroup.norm_mk_le_norm (m := ui - uj) :
        ‖((ui - uj : ℝ) : AddCircle Real.pi)‖ ≤ ‖ui - uj‖)
  set w : ℝ := Real.pi * (ansatzNode N i - ansatzNode N j)
  set m : ℤ := ⌊(w + Real.pi / 2) / Real.pi⌋
  set v : ℝ := w - (m : ℝ) * Real.pi
  have hlo : (m : ℝ) * Real.pi ≤ w + Real.pi / 2 := by
    have := (mul_le_mul_iff_of_pos_right Real.pi_pos).mpr
      (Int.floor_le ((w + Real.pi / 2) / Real.pi))
    rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
  have hhi : w + Real.pi / 2 < ((m : ℝ) + 1) * Real.pi := by
    have := (mul_lt_mul_iff_of_pos_right Real.pi_pos).mpr
      (Int.lt_floor_add_one ((w + Real.pi / 2) / Real.pi))
    rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
  have hv_mk : (w : AddCircle Real.pi) = (v : AddCircle Real.pi) := by
    rw [show w = v + (m : ℝ) * Real.pi by dsimp [v]; ring]
    exact addCircle_mk_add_int_mul_period Real.pi v m
  have hnorm_eq : ‖(w : AddCircle Real.pi)‖ = |v| := by
    rw [hv_mk]
    exact (AddCircle.norm_coe_eq_abs_iff Real.pi Real.pi_pos.ne').mpr
      (by rw [abs_of_pos Real.pi_pos]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hw_eq : w = Real.pi * (((i : ℝ) - (j : ℝ)) / (N : ℝ)) := by
    dsimp [w]; rw [ansatzNode_def, ansatzNode_def]
    field_simp [hNpos.ne']; ring
  have hv_eq : v = (Real.pi / (N : ℝ)) * (((i : ℤ) - (j : ℤ) - m * (N : ℤ) : ℤ) : ℝ) := by
    dsimp [v]; rw [hw_eq]; push_cast; field_simp [hNpos.ne']
  have hint_ne : (i : ℤ) - (j : ℤ) - m * (N : ℤ) ≠ 0 := by
    intro h0
    have hi_lt : (i : ℤ) < (N : ℤ) := by exact_mod_cast i.isLt
    have hj_lt : (j : ℤ) < (N : ℤ) := by exact_mod_cast j.isLt
    have hij_ne : (i : ℤ) ≠ (j : ℤ) := fun h ↦ hij (Fin.ext (by omega))
    rcases lt_or_gt_of_ne (show m ≠ 0 by intro hm; rw [hm, zero_mul, sub_zero] at h0; omega) with
      hneg | hpos
    · have : m * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
      omega
    · have : (N : ℤ) ≤ m * (N : ℤ) := by nlinarith
      omega
  have habs_int : (1 : ℝ) ≤ |(((i : ℤ) - (j : ℤ) - m * (N : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hint_ne
  have hv_ge : Real.pi / (N : ℝ) ≤ |v| := by
    rw [hv_eq, abs_mul, abs_of_pos (div_pos Real.pi_pos hNpos)]
    exact le_mul_of_one_le_right (div_pos Real.pi_pos hNpos).le habs_int
  calc Real.pi / (N : ℝ) ≤ |v| := hv_ge
    _ = ‖(w : AddCircle Real.pi)‖ := hnorm_eq.symm
    _ = ‖((ui - uj : ℝ) : AddCircle Real.pi)‖ := by rw [hdiff_mk]
    _ ≤ |ui - uj| := hnorm_le

/-- Uniform-grid counting bound on `ℝ / πℤ`: at most `2R / (π/N) + 1` nodes satisfy `r_i ≤ R`. -/
theorem card_distToHalfPi_le {N : ℕ} (hN : 1 ≤ N) (A : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.univ.filter fun i : Fin N ↦
        distToHalfPi (Real.pi * ansatzNode N i + A) ≤ R).card : ℝ) ≤
      2 * R / (Real.pi / (N : ℝ)) + 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hstep_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  set S : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ distToHalfPi (Real.pi * ansatzNode N i + A) ≤ R
  by_cases hcard : S.card = 0
  · rw [hcard, Nat.cast_zero]; positivity
  have hm_pos : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr hcard
  let u : Fin N → ℝ := fun i ↦
    (Real.pi * ansatzNode N i + A) - Real.pi / 2 -
      (⌊(Real.pi * ansatzNode N i + A) / Real.pi⌋ : ℝ) * Real.pi
  have hu_prop : ∀ i : Fin N,
      ((Real.pi * ansatzNode N i + A : ℝ) : AddCircle Real.pi) -
          ((Real.pi / 2 : ℝ) : AddCircle Real.pi) = (u i : AddCircle Real.pi) ∧
        distToHalfPi (Real.pi * ansatzNode N i + A) = |u i| := fun i ↦
    (rep_distToHalfPi (Real.pi * ansatzNode N i + A)).2
  have hu_sep : ∀ {i j : Fin N}, i ≠ j → Real.pi / (N : ℝ) ≤ |u i - u j| := fun {i j} hij ↦
    abs_sub_rep_ge_pi_div_N hN A hij (hu_prop i).1 (hu_prop j).1
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    by_contra hne
    have := hu_sep hne
    rw [hij, sub_self, abs_zero] at this
    linarith
  set T : Finset ℝ := S.image u
  have hT_card : T.card = S.card := Finset.card_image_of_injective S hu_inj
  let e : Fin S.card ↪o ℝ := T.orderEmbOfFin hT_card
  have he_mem : ∀ k : Fin S.card, e k ∈ T := fun k ↦ T.orderEmbOfFin_mem hT_card k
  have he_bounds : ∀ k : Fin S.card, -R ≤ e k ∧ e k ≤ R := fun k ↦ by
    obtain ⟨i, hiS, hiu⟩ := Finset.mem_image.mp (he_mem k)
    have hri : distToHalfPi (Real.pi * ansatzNode N i + A) ≤ R := (Finset.mem_filter.mp hiS).2
    rw [(hu_prop i).2, hiu] at hri
    exact abs_le.mp hri
  have he_step : ∀ (k : ℕ) (hk : k + 1 < S.card),
      Real.pi / (N : ℝ) ≤ e ⟨k + 1, hk⟩ - e ⟨k, by omega⟩ := fun k hk ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (he_mem ⟨k + 1, hk⟩)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (he_mem ⟨k, by omega⟩)
    have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ := e.strictMono (by simp [Fin.lt_def])
    have hij : i ≠ j := fun h ↦ by subst h; linarith
    have hsep := hu_sep hij
    rw [hi, hj, abs_of_pos (sub_pos.mpr hlt)] at hsep
    exact hsep
  have he_ind : ∀ (k : ℕ) (hk : k < S.card),
      e ⟨0, by omega⟩ + (k : ℝ) * (Real.pi / (N : ℝ)) ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := he_step k hk
      push_cast
      linarith
  have hlast := he_ind (S.card - 1) (by omega)
  have hlo := (he_bounds ⟨0, by omega⟩).1
  have hhi := (he_bounds ⟨S.card - 1, by omega⟩).2
  have hspan : ((S.card - 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ)) ≤ 2 * R := by linarith
  rw [Nat.cast_sub hm_pos, Nat.cast_one] at hspan
  have hdiv := (le_div_iff₀ hstep_pos).mpr hspan
  linarith

/-- Sorted lower bound on the distances `r_i = distToHalfPi (π ξ_i + A)`: the `m`-th smallest
distance satisfies `r_{σ(m)} ≥ π m / (2N)`. -/
theorem distToHalfPi_sort_ge {N : ℕ} (hN : 1 ≤ N) (A : ℝ) (m : Fin N) :
    Real.pi * (m : ℝ) / (2 * (N : ℝ)) ≤
      distToHalfPi (Real.pi * ansatzNode N (Tuple.sort
        (fun i : Fin N ↦ distToHalfPi (Real.pi * ansatzNode N i + A)) m) + A) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set r : Fin N → ℝ := fun i ↦ distToHalfPi (Real.pi * ansatzNode N i + A)
  set σ : Equiv.Perm (Fin N) := Tuple.sort r
  have hmono : Monotone (r ∘ σ) := Tuple.monotone_sort r
  set I : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j ≤ m
  have hsub : I.image σ ⊆ Finset.univ.filter fun i : Fin N ↦ r i ≤ r (σ m) := by
    intro i hi
    obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono (Finset.mem_filter.mp hjI).2⟩
  have hI_card : I.card = m.1 + 1 := by
    have hbij : I = Finset.Iic m := by ext j; simp [I]
    rw [hbij, Fin.card_Iic]
  have hcard_ge : (m.1 + 1 : ℕ) ≤ (Finset.univ.filter fun i : Fin N ↦ r i ≤ r (σ m)).card := by
    calc m.1 + 1 = I.card := hI_card.symm
      _ = (I.image σ).card := (Finset.card_image_of_injective I σ.injective).symm
      _ ≤ (Finset.univ.filter fun i : Fin N ↦ r i ≤ r (σ m)).card := Finset.card_le_card hsub
  have hcard_le :=
    card_distToHalfPi_le hN A (distToHalfPi_nonneg (Real.pi * ansatzNode N (σ m) + A))
  have hge_real : ((m : ℝ) + 1) ≤ 2 * r (σ m) / (Real.pi / (N : ℝ)) + 1 := by
    have h1 : ((m.1 + 1 : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i : Fin N ↦ r i ≤ r (σ m)).card : ℝ) := by
      exact_mod_cast hcard_ge
    push_cast at h1
    exact h1.trans hcard_le
  have hstep_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  have h2 : (m : ℝ) * (Real.pi / (N : ℝ)) ≤ 2 * r (σ m) :=
    (le_div_iff₀ hstep_pos).mp (by linarith)
  have h3 : Real.pi * (m : ℝ) / (2 * (N : ℝ)) = (m : ℝ) * (Real.pi / (N : ℝ)) / 2 := by
    field_simp [hNpos.ne']
  linarith

end CircleDistanceAndGrid

/-! ### 2. Elementary Discrete Sum Estimates and Static Synchronization Bounds -/

section StaticSynchronization

private lemma rpow_neg_le_sub_rpow_div {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) ^ (-p)) ≤
      (((k - 1 : ℕ) : ℝ) ^ (1 - p) - (k : ℝ) ^ (1 - p)) / (p - 1) := by
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
  let g : ℝ → ℝ := fun x ↦ x ^ (1 - p) / (1 - p)
  have hg_deriv : ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ),
      HasDerivAt g (x ^ (-p)) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hk1_pos hx.1
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - p)) ((1 - p) * x ^ ((1 - p) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    refine (h1.div_const (1 - p)).congr_deriv ?_
    have hne : 1 - p ≠ 0 := by linarith
    rw [show (1 - p) - 1 = -p by ring]; field_simp [hne]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (-p)) hlt
    (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg_deriv x (Set.Ioo_subset_Icc_self hx))
  have hdiff_one : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have hc_pos : 0 < c := lt_trans hk1_pos hc_mem.1
  have hmono : (k : ℝ) ^ (-p) ≤ c ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
  refine hmono.trans_eq ?_
  rw [hc_eq, hdiff_one, div_one]
  dsimp [g]
  have hne : p - 1 ≠ 0 := by linarith
  have hne' : 1 - p ≠ 0 := by linarith
  field_simp [hne, hne']; ring

private lemma sum_Icc_rpow_neg_le {p : ℝ} (hp : 1 < p) {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.Icc (M + 1) N, (k : ℝ) ^ (-p) ≤ (M : ℝ) ^ (1 - p) / (p - 1) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have haux : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc (M + 1) n, (k : ℝ) ^ (-p) ≤
        ((M : ℝ) ^ (1 - p) - ((max M n : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
    intro n
    induction n with
    | zero =>
      have : Finset.Icc (M + 1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty, Nat.max_zero, sub_self, zero_div]
    | succ n ih =>
      by_cases hn : n < M
      · have : Finset.Icc (M + 1) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this, Finset.sum_empty, Nat.max_eq_left (by omega : n + 1 ≤ M), sub_self, zero_div]
      · push Not at hn
        have hsplit : Finset.Icc (M + 1) (n + 1) =
            insert (n + 1) (Finset.Icc (M + 1) n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : n + 1 ∉ Finset.Icc (M + 1) n := by simp
        rw [hsplit, Finset.sum_insert hnotmem, Nat.max_eq_right (by omega : M ≤ n + 1)]
        rw [Nat.max_eq_right hn] at ih
        have hstep := rpow_neg_le_sub_rpow_div hp (by omega : 2 ≤ n + 1)
        simp only [Nat.add_sub_cancel] at hstep
        have hp1 : 0 < p - 1 := sub_pos.mpr hp
        calc ((n + 1 : ℕ) : ℝ) ^ (-p) + ∑ k ∈ Finset.Icc (M + 1) n, (k : ℝ) ^ (-p)
            ≤ ((n : ℝ) ^ (1 - p) - ((n + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) +
                ((M : ℝ) ^ (1 - p) - (n : ℝ) ^ (1 - p)) / (p - 1) := add_le_add hstep ih
          _ = ((M : ℝ) ^ (1 - p) - ((n + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by ring
  refine (haux N).trans ?_
  have hnn : 0 ≤ ((max M N : ℕ) : ℝ) ^ (1 - p) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hp).le

private lemma inv_le_log_sub_log_pred {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
  rw [Real.log_div hk1_pos.ne' hk_pos.ne', Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hlog
  have hsub : ((k : ℝ) - 1) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by field_simp [hk_pos.ne']; ring
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith

private lemma sum_Icc_inv_le_log_sub {M : ℕ} (hM : 1 ≤ M) {N : ℕ} (hMN : M ≤ N) :
    ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ) - Real.log (M : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hlt : M ≤ n
    · have hsplit : Finset.Icc (M + 1) (n + 1) = insert (n + 1) (Finset.Icc (M + 1) n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc (M + 1) n := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hstep := inv_le_log_sub_log_pred (by omega : 2 ≤ n + 1)
      simp only [Nat.add_sub_cancel] at hstep
      linarith [ih hlt]
    · have hEq : n + 1 = M := by omega
      rw [hEq, Finset.Icc_eq_empty (by omega : ¬ M + 1 ≤ M), Finset.sum_empty, sub_self]

/-- Elementary finite-sum estimate for `p > 1` without invoking the Riemann zeta function. -/
theorem sum_min_one_div_rpow_le {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p) ≤
      a * (1 + 2 ^ (p - 1) / (p - 1)) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_or_ge a 1 with ha1 | ha1
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have h0 : ∀ k ∈ Finset.Icc 1 N, min (1 : ℝ) (((0 : ℝ) / (k : ℝ)) ^ p) = 0 := fun k _ ↦ by
        rw [zero_div, Real.zero_rpow hp_pos.ne', min_eq_right zero_le_one]
      rw [Finset.sum_eq_zero h0, zero_mul]
    · have h1 : ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p) ≤
          a ^ p * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by linarith [(Finset.mem_Icc.mp hk).1])
        refine (min_le_right _ _).trans_eq ?_
        rw [Real.div_rpow ha hk_pos.le, div_eq_mul_inv, Real.rpow_neg hk_pos.le]
      have h2 : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-p) ≤ 1 + 1 / (p - 1) := by
        rcases Nat.eq_zero_or_pos N with rfl | hN_pos
        · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
          positivity
        · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
          have htail := sum_Icc_rpow_neg_le hp (le_refl 1) N
          simpa using add_le_add_left htail 1
      have hap : a ^ p ≤ a := by
        calc a ^ p = a * a ^ (p - 1) := by
              rw [← Real.rpow_one_add' ha (by linarith), add_sub_cancel]
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left
              (Real.rpow_le_one ha ha1.le hp1.le) ha
          _ = a := mul_one a
      have h2p : (1 : ℝ) ≤ 2 ^ (p - 1) := Real.one_le_rpow one_le_two hp1.le
      calc ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p)
          ≤ a ^ p * (1 + 1 / (p - 1)) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ a * (1 + 1 / (p - 1)) := mul_le_mul_of_nonneg_right hap (by positivity)
        _ ≤ a * (1 + 2 ^ (p - 1) / (p - 1)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (div_le_div_of_nonneg_right h2p hp1.le)) ha
  · set M : ℕ := Nat.floor a
    have hM_ge1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast ha1)
    have hM_le_a : (M : ℝ) ≤ a := Nat.floor_le ha
    have ha_lt_2M : a / 2 < (M : ℝ) := by
      have h1 : a < (M : ℝ) + 1 := Nat.lt_floor_add_one a
      have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
      linarith
    by_cases hNM : N ≤ M
    · have hle : ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p) ≤ (N : ℝ) := by
        calc ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p)
            ≤ ∑ _k ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
          _ = (N : ℝ) := by simp
      have hN_le_a : (N : ℝ) ≤ a := le_trans (by exact_mod_cast hNM) hM_le_a
      exact hle.trans (hN_le_a.trans (le_mul_of_one_le_right ha
        (le_add_of_nonneg_right (by positivity))))
    · push Not at hNM
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          have := (Finset.mem_Icc.mp hk1).2
          have := (Finset.mem_Icc.mp hk2).1
          omega
      have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj]
      have hhead : ∑ k ∈ Finset.Icc 1 M, min (1 : ℝ) ((a / (k : ℝ)) ^ p) ≤ a := by
        calc ∑ k ∈ Finset.Icc 1 M, min (1 : ℝ) ((a / (k : ℝ)) ^ p)
            ≤ ∑ _k ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
          _ = (M : ℝ) := by simp
          _ ≤ a := hM_le_a
      have htail1 : ∑ k ∈ Finset.Icc (M + 1) N, min (1 : ℝ) ((a / (k : ℝ)) ^ p) ≤
          a ^ p * ((M : ℝ) ^ (1 - p) / (p - 1)) := by
        calc ∑ k ∈ Finset.Icc (M + 1) N, min (1 : ℝ) ((a / (k : ℝ)) ^ p)
            ≤ ∑ k ∈ Finset.Icc (M + 1) N, (a / (k : ℝ)) ^ p :=
              Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
          _ = a ^ p * ∑ k ∈ Finset.Icc (M + 1) N, (k : ℝ) ^ (-p) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by linarith [(Finset.mem_Icc.mp hk).1])
              rw [Real.div_rpow ha hk_pos.le, div_eq_mul_inv, Real.rpow_neg hk_pos.le]
          _ ≤ a ^ p * ((M : ℝ) ^ (1 - p) / (p - 1)) :=
              mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hp hM_ge1 N) (by positivity)
      have hM_rpow : (M : ℝ) ^ (1 - p) ≤ (a / 2) ^ (1 - p) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ha_lt_2M.le (by linarith)
      have hpow_eq : a ^ p * ((a / 2) ^ (1 - p) / (p - 1)) = a * (2 ^ (p - 1) / (p - 1)) := by
        have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
        rw [Real.div_rpow ha zero_le_two, mul_div_assoc', ← mul_div_assoc,
          ← Real.rpow_add ha_pos, show p + (1 - p) = 1 by ring, Real.rpow_one,
          show (2 : ℝ) ^ (1 - p) = ((2 : ℝ) ^ (p - 1))⁻¹ by
            rw [← Real.rpow_neg zero_le_two]; congr 1; ring]
        field_simp [hp1.ne']
      have htail : ∑ k ∈ Finset.Icc (M + 1) N, min (1 : ℝ) ((a / (k : ℝ)) ^ p) ≤
          a * (2 ^ (p - 1) / (p - 1)) :=
        htail1.trans ((mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hM_rpow hp1.le) (by positivity)).trans_eq hpow_eq)
      linarith

/-- Elementary finite-sum estimate for `p = 1` with `a = 2 N ρ / π` and `ρ = (1 - β) / (1 + β)`. -/
theorem sum_min_one_div_one_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let ρ := (1 - β) / (1 + β)
    let a := 2 * (N : ℝ) * ρ / Real.pi
    ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) (a / (k : ℝ)) ≤
      (2 * (N : ℝ) / Real.pi) * (1 + Real.log (2 * Real.pi)) *
        (1 - β) * (1 + |Real.log (1 - β)|) := by
  intro ρ a
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have h1p_pos : 0 < 1 + β := by linarith
  have hρ_pos : 0 < ρ := div_pos h1β_pos h1p_pos
  have hρ_le : ρ ≤ 1 - β := div_le_self h1β_pos.le (by linarith)
  have hρ_ge : (1 - β) / 2 ≤ ρ := div_le_div_of_nonneg_left h1β_pos.le h1p_pos (by linarith)
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ (2 * (N : ℝ) / Real.pi) * (1 - β) := by
    have : a = (2 * (N : ℝ) / Real.pi) * ρ := by dsimp [a]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hρ_le (by positivity)
  have hlog2pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.two_le_pi])
  have hfactor : ∀ x : ℝ, x ≤ 1 + Real.log (2 * Real.pi) + |Real.log (1 - β)| →
      a * x ≤ (2 * (N : ℝ) / Real.pi) * (1 + Real.log (2 * Real.pi)) *
        (1 - β) * (1 + |Real.log (1 - β)|) := fun x hx ↦ by
    have hprod : 1 + Real.log (2 * Real.pi) + |Real.log (1 - β)| ≤
        (1 + Real.log (2 * Real.pi)) * (1 + |Real.log (1 - β)|) := by
      have := abs_nonneg (Real.log (1 - β)); nlinarith
    have h1 := mul_le_mul_of_nonneg_left (hx.trans hprod) ha_pos.le
    have h2 := mul_le_mul_of_nonneg_right ha_le
      (mul_nonneg (by linarith : 0 ≤ 1 + Real.log (2 * Real.pi))
        (by positivity : 0 ≤ 1 + |Real.log (1 - β)|))
    exact h1.trans (h2.trans_eq (by ring))
  rcases lt_or_ge a 1 with ha1 | ha1
  · have hsum1 : ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) (a / (k : ℝ)) ≤
        a * (1 + Real.log (N : ℝ)) := by
      have hstep : ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) (a / (k : ℝ)) ≤
          a * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ (min_le_right _ _).trans_eq (by ring)
      have hharm : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
        have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have htail := sum_Icc_inv_le_log_sub (le_refl 1) hN
        simp only [Nat.cast_one, Real.log_one, sub_zero] at htail
        linarith
      exact hstep.trans (mul_le_mul_of_nonneg_left hharm ha_pos.le)
    have hN_le : (N : ℝ) ≤ 2 * Real.pi / (1 - β) := by
      have h1 : 2 * (N : ℝ) * ρ < Real.pi := (div_lt_one Real.pi_pos).mp ha1
      have h2 : (N : ℝ) * (1 - β) ≤ 2 * (N : ℝ) * ρ := by nlinarith
      have h3 : (N : ℝ) * (1 - β) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
      exact (le_div_iff₀ h1β_pos).mpr h3
    have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * Real.pi) + |Real.log (1 - β)| := by
      calc Real.log (N : ℝ)
          ≤ Real.log (2 * Real.pi / (1 - β)) := Real.log_le_log hNpos hN_le
        _ = Real.log (2 * Real.pi) - Real.log (1 - β) :=
            Real.log_div Real.two_pi_pos.ne' h1β_pos.ne'
        _ ≤ Real.log (2 * Real.pi) + |Real.log (1 - β)| := by
            linarith [neg_le_abs (Real.log (1 - β))]
    exact hsum1.trans (hfactor _ (by linarith))
  · set M : ℕ := Nat.floor a
    have hM_ge1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast ha1)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hM_le_a : (M : ℝ) ≤ a := Nat.floor_le ha_pos.le
    have ha_lt_2M : a / 2 < (M : ℝ) := by
      have h1 : a < (M : ℝ) + 1 := Nat.lt_floor_add_one a
      have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
      linarith
    by_cases hNM : N ≤ M
    · have hle : ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) (a / (k : ℝ)) ≤ a * 1 := by
        calc ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) (a / (k : ℝ))
            ≤ ∑ _k ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
          _ = (N : ℝ) := by simp
          _ ≤ (M : ℝ) := by exact_mod_cast hNM
          _ ≤ a * 1 := by linarith
      exact hle.trans (hfactor 1 (by linarith [abs_nonneg (Real.log (1 - β))]))
    · push Not at hNM
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          have := (Finset.mem_Icc.mp hk1).2
          have := (Finset.mem_Icc.mp hk2).1
          omega
      have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj]
      have hhead : ∑ k ∈ Finset.Icc 1 M, min (1 : ℝ) (a / (k : ℝ)) ≤ a := by
        calc ∑ k ∈ Finset.Icc 1 M, min (1 : ℝ) (a / (k : ℝ))
            ≤ ∑ _k ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
          _ = (M : ℝ) := by simp
          _ ≤ a := hM_le_a
      have htail : ∑ k ∈ Finset.Icc (M + 1) N, min (1 : ℝ) (a / (k : ℝ)) ≤
          a * (Real.log (N : ℝ) - Real.log (M : ℝ)) := by
        calc ∑ k ∈ Finset.Icc (M + 1) N, min (1 : ℝ) (a / (k : ℝ))
            ≤ ∑ k ∈ Finset.Icc (M + 1) N, a / (k : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
          _ = a * ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (k : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ a * (Real.log (N : ℝ) - Real.log (M : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log_sub hM_ge1 hNM.le) ha_pos.le
      have hNM_le : (N : ℝ) / (M : ℝ) ≤ 2 * Real.pi / (1 - β) := by
        have h1 : (N : ℝ) / (M : ℝ) ≤ (N : ℝ) / (a / 2) :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) ha_lt_2M.le
        have h2 : (N : ℝ) / (a / 2) = Real.pi / ρ := by
          dsimp [a]; field_simp [hNpos.ne', hρ_pos.ne', Real.pi_pos.ne']
        have h3 : Real.pi / ρ ≤ Real.pi / ((1 - β) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hρ_ge
        have h4 : Real.pi / ((1 - β) / 2) = 2 * Real.pi / (1 - β) := by
          field_simp [h1β_pos.ne']
        linarith
      have hlog_sub : Real.log (N : ℝ) - Real.log (M : ℝ) ≤
          Real.log (2 * Real.pi) + |Real.log (1 - β)| := by
        rw [← Real.log_div hNpos.ne' hM_pos.ne']
        calc Real.log ((N : ℝ) / (M : ℝ))
            ≤ Real.log (2 * Real.pi / (1 - β)) := Real.log_le_log (div_pos hNpos hM_pos) hNM_le
          _ = Real.log (2 * Real.pi) - Real.log (1 - β) :=
              Real.log_div Real.two_pi_pos.ne' h1β_pos.ne'
          _ ≤ Real.log (2 * Real.pi) + |Real.log (1 - β)| := by
              linarith [neg_le_abs (Real.log (1 - β))]
      have hsum_le : ∑ k ∈ Finset.Icc 1 M, min (1 : ℝ) (a / (k : ℝ)) +
          ∑ k ∈ Finset.Icc (M + 1) N, min (1 : ℝ) (a / (k : ℝ)) ≤
          a * (1 + (Real.log (N : ℝ) - Real.log (M : ℝ))) := by linarith
      exact hsum_le.trans (hfactor _ (by linarith))

private lemma wassersteinEDist_empirical_dirac_rpow_eq {N : ℕ} [NeZero N]
    (θ : Fin N → AddCircle (2 * Real.pi)) (q : AddCircle (2 * Real.pi)) {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) (empiricalCircleMeasure θ)
        (Measure.dirac q)).toReal ^ p =
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (θ i) q ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have : IsProbabilityMeasure (empiricalCircleMeasure θ) :=
    isProbabilityMeasure_empiricalCircleMeasure θ
  rw [wassersteinEDist_dirac_rpow_eq_integral (empiricalCircleMeasure θ) q hp,
    empiricalCircleMeasure_def]
  have hcont : Continuous (fun x : AddCircle (2 * Real.pi) ↦ dist x q ^ p) :=
    (continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hp_pos.le
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hcont.stronglyMeasurable,
    Fintype.card_fin, smul_eq_mul]

private lemma wassersteinEDist_empirical_ansatzPhiVec_dirac_neg_rpow_le_sum {N : ℕ} [NeZero N]
    (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    let a := 2 * (N : ℝ) * ((1 - β) / (1 + β)) / Real.pi
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (empiricalCircleMeasure (torusProj (ansatzPhiVec N α β A)))
        (Measure.dirac (-α : AddCircle (2 * Real.pi)))).toReal ^ p ≤
      Real.pi ^ p * (1 / (N : ℝ) +
        (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p)) := by
  intro a
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set ρ : ℝ := (1 - β) / (1 + β)
  have hρ_nn : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr hβ1.le) (by linarith)
  rw [wassersteinEDist_empirical_dirac_rpow_eq _ _ hp]
  set r : Fin N → ℝ := fun i ↦ distToHalfPi (Real.pi * ansatzNode N i + A)
  set σ : Equiv.Perm (Fin N) := Tuple.sort r
  have hreindex : ∑ i : Fin N,
      dist (torusProj (ansatzPhiVec N α β A) i) (-α : AddCircle (2 * Real.pi)) ^ p =
      ∑ m : Fin N,
        dist (torusProj (ansatzPhiVec N α β A) (σ m)) (-α : AddCircle (2 * Real.pi)) ^ p :=
    (Equiv.sum_comp σ _).symm
  rw [hreindex]
  let z0 : Fin N := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
  have h0_le :
      dist (torusProj (ansatzPhiVec N α β A) (σ z0)) (-α : AddCircle (2 * Real.pi)) ^ p ≤
        Real.pi ^ p := by
    rw [torusProj_def, ansatzPhiVec_apply, ansatzPhiNode_def]
    exact Real.rpow_le_rpow dist_nonneg (dist_ansatzPhi_neg_alpha_le_pi _ _ _ _) hp_pos.le
  have hrest_le : ∀ m ∈ Finset.univ.erase z0,
      dist (torusProj (ansatzPhiVec N α β A) (σ m)) (-α : AddCircle (2 * Real.pi)) ^ p ≤
        Real.pi ^ p * min (1 : ℝ) ((a / (m.1 : ℝ)) ^ p) := fun m hm ↦ by
    have hm_ne : m ≠ z0 := (Finset.mem_erase.mp hm).1
    have hm_pos : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦
      hm_ne (Fin.ext h))
    have hr_ge : Real.pi * (m.1 : ℝ) / (2 * (N : ℝ)) ≤ r (σ m) := distToHalfPi_sort_ge hN A m
    have hr_pos : 0 < r (σ m) := lt_of_lt_of_le (by positivity) hr_ge
    have hquot : ρ / r (σ m) ≤ a / (m.1 : ℝ) := by
      have h1 : ρ / r (σ m) ≤ ρ / (Real.pi * (m.1 : ℝ) / (2 * (N : ℝ))) :=
        div_le_div_of_nonneg_left hρ_nn (by positivity) hr_ge
      refine h1.trans_eq ?_
      dsimp [a, ρ]; field_simp [Real.pi_pos.ne', hNpos.ne', hm_pos.ne']
    have hdist : dist (torusProj (ansatzPhiVec N α β A) (σ m)) (-α : AddCircle (2 * Real.pi)) ≤
        Real.pi * min 1 (a / (m.1 : ℝ)) := by
      rw [torusProj_def, ansatzPhiVec_apply, ansatzPhiNode_def]
      exact (dist_ansatzPhi_neg_alpha_le_of_pos α hβ0 hβ1 A (ansatzNode N (σ m)) hr_pos).trans
        (mul_le_mul_of_nonneg_left (min_le_min_left 1 hquot) Real.pi_pos.le)
    have hmin_nn : 0 ≤ min (1 : ℝ) (a / (m.1 : ℝ)) :=
      le_min zero_le_one (div_nonneg (by positivity) hm_pos.le)
    calc dist (torusProj (ansatzPhiVec N α β A) (σ m)) (-α : AddCircle (2 * Real.pi)) ^ p
        ≤ (Real.pi * min 1 (a / (m.1 : ℝ))) ^ p :=
          Real.rpow_le_rpow dist_nonneg hdist hp_pos.le
      _ = Real.pi ^ p * (min (1 : ℝ) (a / (m.1 : ℝ))) ^ p :=
          Real.mul_rpow Real.pi_pos.le hmin_nn
      _ = Real.pi ^ p * min (1 : ℝ) ((a / (m.1 : ℝ)) ^ p) := by
          congr 1
          rcases le_or_gt 1 (a / (m.1 : ℝ)) with hle | hgt
          · rw [min_eq_left hle, Real.one_rpow,
              min_eq_left (Real.one_le_rpow hle hp_pos.le)]
          · rw [min_eq_right hgt.le,
              min_eq_right (Real.rpow_le_one (by positivity) hgt.le hp_pos.le)]
  have hsum_erase :
      ∑ m ∈ Finset.univ.erase z0, min (1 : ℝ) ((a / (m.1 : ℝ)) ^ p) ≤
        ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p) := by
    have hmap := Finset.sum_image (f := fun k : ℕ ↦ min (1 : ℝ) ((a / (k : ℝ)) ^ p))
      (s := Finset.univ.erase z0) (g := fun m : Fin N ↦ m.1)
      (fun x _ y _ hxy ↦ Fin.ext hxy)
    rw [← hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ le_min zero_le_one (by positivity))
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    have hm_ne : m ≠ z0 := (Finset.mem_erase.mp hm).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h ↦ hm_ne (Fin.ext h), m.isLt.le⟩
  have htot :
      dist (torusProj (ansatzPhiVec N α β A) (σ z0)) (-α : AddCircle (2 * Real.pi)) ^ p +
        ∑ m ∈ Finset.univ.erase z0,
          dist (torusProj (ansatzPhiVec N α β A) (σ m)) (-α : AddCircle (2 * Real.pi)) ^ p ≤
        Real.pi ^ p + Real.pi ^ p * ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p) := by
    have h2 : ∑ m ∈ Finset.univ.erase z0,
        dist (torusProj (ansatzPhiVec N α β A) (σ m)) (-α : AddCircle (2 * Real.pi)) ^ p ≤
        Real.pi ^ p * ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p) :=
      (Finset.sum_le_sum hrest_le).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_erase (by positivity))
    linarith
  exact (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hNpos.le)).trans_eq (by
    rw [one_div]; ring)

/-- Static finite-$N$ $p$-Wasserstein synchronization bound against $\delta_{-\alpha}$ for $p > 1$
(Theorem `\label{conv_rate_synchro}` Part (ii), Step 1). -/
theorem wassersteinEDist_empirical_ansatzPhiVec_dirac_neg_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ D_p > 0, ∀ {N : ℕ} [NeZero N] (α : ℝ) {β : ℝ}, 0 ≤ β → β < 1 → ∀ (A : ℝ),
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (empiricalCircleMeasure (torusProj (ansatzPhiVec N α β A)))
        (Measure.dirac (-α : AddCircle (2 * Real.pi)))).toReal ^ p ≤
        D_p * (1 / (N : ℝ) + (1 - β)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let C : ℝ := max 1 ((2 / Real.pi) * (1 + 2 ^ (p - 1) / (p - 1)))
  refine ⟨Real.pi ^ p * C, mul_pos (Real.rpow_pos_of_pos Real.pi_pos p)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
  intro N _ α β hβ0 hβ1 A
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set ρ : ℝ := (1 - β) / (1 + β)
  set a : ℝ := 2 * (N : ℝ) * ρ / Real.pi
  have hbase := wassersteinEDist_empirical_ansatzPhiVec_dirac_neg_rpow_le_sum (N := N) α hβ0 hβ1 A
    hp.le
  have hρ_le : ρ ≤ 1 - β := div_le_self (sub_nonneg.mpr hβ1.le) (by linarith)
  have hsum := sum_min_one_div_rpow_le hp (by positivity : 0 ≤ a) N
  have hterm : (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p) ≤
      ((2 / Real.pi) * (1 + 2 ^ (p - 1) / (p - 1))) * (1 - β) := by
    calc (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p)
        ≤ (1 / (N : ℝ)) * (a * (1 + 2 ^ (p - 1) / (p - 1))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((2 / Real.pi) * (1 + 2 ^ (p - 1) / (p - 1))) * ρ := by
          dsimp [a]; field_simp [hNpos.ne', Real.pi_pos.ne']
      _ ≤ ((2 / Real.pi) * (1 + 2 ^ (p - 1) / (p - 1))) * (1 - β) :=
          mul_le_mul_of_nonneg_left hρ_le (by positivity)
  have hcomb : 1 / (N : ℝ) +
      (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, min (1 : ℝ) ((a / (k : ℝ)) ^ p) ≤
      C * (1 / (N : ℝ) + (1 - β)) := by
    have h1 : 1 / (N : ℝ) ≤ C * (1 / (N : ℝ)) :=
      le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    have h2 : ((2 / Real.pi) * (1 + 2 ^ (p - 1) / (p - 1))) * (1 - β) ≤ C * (1 - β) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hβ1.le)
    linarith
  exact hbase.trans ((mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by ring))

/-- Static finite-$N$ $1$-Wasserstein synchronization bound against $\delta_{-\alpha}$
(Theorem `\label{conv_rate_synchro}` Part (ii), Step 1 for $p = 1$). -/
theorem wassersteinEDist_empirical_ansatzPhiVec_dirac_neg_one_le :
    ∃ D_1 > 0, ∀ {N : ℕ} [NeZero N] (α : ℝ) {β : ℝ}, 0 ≤ β → β < 1 → ∀ (A : ℝ),
      (TauCeti.wassersteinEDist 1
        (empiricalCircleMeasure (torusProj (ansatzPhiVec N α β A)))
        (Measure.dirac (-α : AddCircle (2 * Real.pi)))).toReal ≤
        D_1 * (1 / (N : ℝ) + (1 - β) * (1 + |Real.log (1 - β)|)) := by
  let C : ℝ := max 1 ((2 / Real.pi) * (1 + Real.log (2 * Real.pi)))
  refine ⟨Real.pi * C, mul_pos Real.pi_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
  intro N _ α β hβ0 hβ1 A
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hbase := wassersteinEDist_empirical_ansatzPhiVec_dirac_neg_rpow_le_sum (N := N) α hβ0 hβ1 A
    le_rfl
  simp only [ENNReal.ofReal_one, Real.rpow_one] at hbase
  have hsum := sum_min_one_div_one_le hN hβ0 hβ1
  have hterm : (1 / (N : ℝ)) *
      ∑ k ∈ Finset.Icc 1 N,
        min (1 : ℝ) (2 * (N : ℝ) * ((1 - β) / (1 + β)) / Real.pi / (k : ℝ)) ≤
      ((2 / Real.pi) * (1 + Real.log (2 * Real.pi))) *
        ((1 - β) * (1 + |Real.log (1 - β)|)) := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    field_simp [hNpos.ne', Real.pi_pos.ne']
  have hcomb : 1 / (N : ℝ) + (1 / (N : ℝ)) *
      ∑ k ∈ Finset.Icc 1 N,
        min (1 : ℝ) (2 * (N : ℝ) * ((1 - β) / (1 + β)) / Real.pi / (k : ℝ)) ≤
      C * (1 / (N : ℝ) + (1 - β) * (1 + |Real.log (1 - β)|)) := by
    have h1 : 1 / (N : ℝ) ≤ C * (1 / (N : ℝ)) :=
      le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    have h2 : ((2 / Real.pi) * (1 + Real.log (2 * Real.pi))) *
        ((1 - β) * (1 + |Real.log (1 - β)|)) ≤ C * ((1 - β) * (1 + |Real.log (1 - β)|)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (sub_nonneg.mpr hβ1.le) (by positivity))
    linarith
  exact hbase.trans ((mul_le_mul_of_nonneg_left hcomb Real.pi_pos.le).trans_eq (by ring))

end StaticSynchronization

/-! ### 3. Repaired Dynamic Theorem `\label{conv_rate_synchro}` Part (ii) -/

section DynamicSynchronization

/-- Repaired dynamic $p$-Wasserstein exponential synchronization bound for $p > 1$ along any
solution of the reduced 3D ODE system against $\delta_{-\alpha_N(t)}$
(Theorem `\label{conv_rate_synchro}` Part (ii)). -/
theorem conv_rate_synchro_finite_gt_one {K p : ℝ} (hK : 0 < K) (hp : 1 < p) :
    ∃ D_p > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {α_N β_N A_N : ℝ → ℝ},
      IsReduced3DSolution K N α_N β_N A_N → 0 < β_N 0 → ∀ {t : ℝ}, 0 ≤ t →
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
          (Measure.dirac (-α_N t : AddCircle (2 * Real.pi)))).toReal ^ p ≤
          D_p * (1 / (N : ℝ) + ((1 - β_N 0 ^ 2) / β_N 0 ^ 2) * Real.exp (-(K / 3) * t)) := by
  obtain ⟨D_p, hDp, hstat⟩ := wassersteinEDist_empirical_ansatzPhiVec_dirac_neg_rpow_le hp
  refine ⟨D_p, hDp, fun {N} _ hN {α_N β_N A_N} hsol hβ0 {t} ht ↦ ?_⟩
  have hβmem := (isReduced3DSolution_iff.mp hsol).1
  have h1 := hstat (N := N) (α_N t) (hβmem t).1 (hβmem t).2 (A_N t)
  have h2 := reduced3DSolution_one_sub_beta_le_at_nonneg hK hN hsol hβ0 ht
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hDp.le)

/-- Repaired dynamic $1$-Wasserstein exponential synchronization bound along any solution of the
reduced 3D ODE system against $\delta_{-\alpha_N(t)}$
(Theorem `\label{conv_rate_synchro}` Part (ii)). -/
theorem conv_rate_synchro_finite_one {K : ℝ} (hK : 0 < K) :
    ∃ D_1 > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {α_N β_N A_N : ℝ → ℝ},
      IsReduced3DSolution K N α_N β_N A_N → 0 < β_N 0 → ∀ {t : ℝ}, 0 ≤ t →
        (TauCeti.wassersteinEDist 1
          (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
          (Measure.dirac (-α_N t : AddCircle (2 * Real.pi)))).toReal ≤
          D_1 * (1 / (N : ℝ) + ((1 - β_N 0 ^ 2) / β_N 0 ^ 2) * Real.exp (-(K / 3) * t) *
            (1 + |Real.log ((1 - β_N 0 ^ 2) / β_N 0 ^ 2)| + (K / 3) * t)) := by
  obtain ⟨D_1, hD1, hstat⟩ := wassersteinEDist_empirical_ansatzPhiVec_dirac_neg_one_le
  refine ⟨D_1, hD1, fun {N} _ hN {α_N β_N A_N} hsol hβ0 {t} ht ↦ ?_⟩
  have hβmem := (isReduced3DSolution_iff.mp hsol).1
  have h1 := hstat (N := N) (α_N t) (hβmem t).1 (hβmem t).2 (A_N t)
  have hbt_pos : 0 < 1 - β_N t := sub_pos.mpr (hβmem t).2
  have hβ0_lt : β_N 0 < 1 := (hβmem 0).2
  have hratio_pos : 0 < (1 - β_N 0 ^ 2) / β_N 0 ^ 2 :=
    div_pos (by nlinarith) (sq_pos_of_pos hβ0)
  have hy_pos : 0 < ((1 - β_N 0 ^ 2) / β_N 0 ^ 2) * Real.exp (-(K / 3) * t) :=
    mul_pos hratio_pos (Real.exp_pos _)
  have hmono := monotoneOn_mul_one_add_abs_log hbt_pos hy_pos
    (reduced3DSolution_one_sub_beta_le_at_nonneg hK hN hsol hβ0 ht)
  dsimp only at hmono
  have hlog : |Real.log (((1 - β_N 0 ^ 2) / β_N 0 ^ 2) * Real.exp (-(K / 3) * t))| ≤
      |Real.log ((1 - β_N 0 ^ 2) / β_N 0 ^ 2)| + (K / 3) * t := by
    rw [Real.log_mul hratio_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    exact (abs_add_le _ _).trans_eq (by
      rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) ht)])
  have h2 := mul_le_mul_of_nonneg_left
    (by linarith : 1 + |Real.log (((1 - β_N 0 ^ 2) / β_N 0 ^ 2) * Real.exp (-(K / 3) * t))| ≤
      1 + |Real.log ((1 - β_N 0 ^ 2) / β_N 0 ^ 2)| + (K / 3) * t) hy_pos.le
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hmono.trans h2)) hD1.le)

end DynamicSynchronization

/-! ### 4. Compiling Counterexamples for Theorem `\label{conv_rate_synchro}` Part (ii) -/

section Counterexamples

private lemma ansatzVarphi_zero_one_sub (β ξ : ℝ) :
    ansatzVarphi β 0 (1 - ξ) = 2 * Real.pi - ansatzVarphi β 0 ξ := by
  simp only [ansatzVarphi_def, add_zero]
  have harg : 2 * (Real.pi * (1 - ξ)) = 2 * Real.pi - 2 * (Real.pi * ξ) := by ring
  rw [harg, Real.sin_two_pi_sub, Real.cos_two_pi_sub, mul_neg, neg_div, Real.arctan_neg]
  ring

private lemma ansatzNode_rev {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ansatzNode N (Fin.rev i) = 1 - ansatzNode N i := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ansatzNode_def, ansatzNode_def, Fin.val_rev, Nat.cast_sub (by omega : i.1 + 1 ≤ N),
    Nat.cast_add, Nat.cast_one]
  field_simp [hN0]; ring

/-- Symmetry identity at `q = 0, A = 0`: `alphaOfMeanPhase N 0 β 0 = π` for every `N ≥ 1`
and `β : ℝ`. -/
theorem alphaOfMeanPhase_zero_zero {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    alphaOfMeanPhase N 0 β 0 = Real.pi := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : ℝ := ∑ i : Fin N, ansatzVarphi β 0 (ansatzNode N i)
  have hrev : S = ∑ i : Fin N, ansatzVarphi β 0 (ansatzNode N (Fin.rev i)) :=
    (Equiv.sum_comp Fin.revPerm (fun i : Fin N ↦ ansatzVarphi β 0 (ansatzNode N i))).symm
  have h2S : S = (N : ℝ) * (2 * Real.pi) - S := by
    calc S = ∑ i : Fin N, (2 * Real.pi - ansatzVarphi β 0 (ansatzNode N i)) := by
            rw [hrev]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [ansatzNode_rev hN i, ansatzVarphi_zero_one_sub]
      _ = (N : ℝ) * (2 * Real.pi) - S := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
  have hS : ∑ i : Fin N, ansatzVarphi β 0 (ansatzNode N i) = (N : ℝ) * Real.pi := by linarith
  rw [alphaOfMeanPhase_def, neg_zero, zero_add, hS, inv_mul_cancel_left₀ hN0]

private lemma kuramotoDenom_neg_A (N : ℕ) (A β : ℝ) :
    kuramotoDenom N (-A) β = kuramotoDenom N A β := by
  rw [kuramotoDenom_def, kuramotoDenom_def,
    show 2 * (-A) * (N : ℝ) = -(2 * A * (N : ℝ)) by ring, Real.cos_neg]

private lemma kuramotoBN_neg_A (N : ℕ) (A β : ℝ) :
    kuramotoBN N (-A) β = kuramotoBN N A β := by
  rw [kuramotoBN_def, kuramotoBN_def, kuramotoDenom_neg_A,
    show 2 * (-A) * (N : ℝ) = -(2 * A * (N : ℝ)) by ring, Real.cos_neg]

private lemma kuramotoDN_neg_A (N : ℕ) (A β : ℝ) :
    kuramotoDN N (-A) β = -kuramotoDN N A β := by
  rw [kuramotoDN_def, kuramotoDN_def, kuramotoDenom_neg_A,
    show 2 * (-A) * (N : ℝ) = -(2 * A * (N : ℝ)) by ring, Real.sin_neg]
  ring

/-- Reflection invariance of the reduced 3D ODE system: any solution with `A(0) = 0` has constant
`α(t) = α(0)` and `A(t) = 0` for all `t : ℝ`. -/
theorem isReduced3DSolution_const_of_A_zero {K : ℝ} {N : ℕ} (hN : 3 ≤ N)
    {α β A : ℝ → ℝ} (hsol : IsReduced3DSolution K N α β A) (hA0 : A 0 = 0) :
    (∀ t, α t = α 0) ∧ (∀ t, A t = 0) := by
  obtain ⟨hβmem, hβd, hαd, hAd⟩ := isReduced3DSolution_iff.mp hsol
  let α₂ : ℝ → ℝ := fun t ↦ 2 * α 0 - α t
  let A₂ : ℝ → ℝ := fun t ↦ -A t
  have hsol₂ : IsReduced3DSolution K N α₂ β A₂ := by
    rw [isReduced3DSolution_iff]
    refine ⟨hβmem, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · simpa only [A₂, kuramotoBN_neg_A] using hβd t
    · refine ((hasDerivAt_const t (2 * α 0)).fun_sub (hαd t)).congr_deriv ?_
      simp only [A₂, kuramotoDN_neg_A]; ring
    · refine (hAd t).neg.congr_deriv ?_
      simp only [A₂, kuramotoDN_neg_A]; ring
  have huniq := isReduced3DSolution_unique hN hsol hsol₂
    (by dsimp [α₂]; ring) rfl (by dsimp [A₂]; linarith)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have h := congrFun huniq.1 t; dsimp [α₂] at h; linarith
  · have h := congrFun huniq.2.2 t; dsimp [A₂] at h; linarith

/-- Along the symmetric trajectory with `N = 2k ≥ 4`, `K = 1`, `q = 0`, `β₀ = 1/2`, `A₀ = 0`,
the first `k` oscillators converge to `-π` and the remaining `k` oscillators converge to `+π`. -/
theorem counterexample_even_real_limit {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    (i.1 < k → Tendsto (fun t ↦
        kuramotoRealFlow 1 (2 * k) t (unstableRealVec (2 * k) 0 (1 / 2) 0) i)
        atTop (𝓝 (-Real.pi))) ∧
      (k ≤ i.1 → Tendsto (fun t ↦
        kuramotoRealFlow 1 (2 * k) t (unstableRealVec (2 * k) 0 (1 / 2) 0) i)
        atTop (𝓝 Real.pi)) := by
  have hN3 : 3 ≤ 2 * k := by omega
  have hN1 : 1 ≤ 2 * k := by omega
  obtain ⟨α_N, β_N, A_N, hsol, hα0, hβ0, hA0⟩ :=
    exists_isReduced3DSolution 1 hN3 Real.pi (β₀ := 1 / 2) (by constructor <;> norm_num) 0
  have hβmem := (isReduced3DSolution_iff.mp hsol).1
  obtain ⟨hα_c, hA_c⟩ := isReduced3DSolution_const_of_A_zero hN3 hsol hA0
  have hflow : ∀ t,
      kuramotoRealFlow 1 (2 * k) t (unstableRealVec (2 * k) 0 (1 / 2) 0) =
        ansatzPhiVec (2 * k) Real.pi (β_N t) 0 := fun t ↦ by
    have hinit : unstableRealVec (2 * k) 0 (1 / 2) 0 =
        ansatzPhiVec (2 * k) (α_N 0) (β_N 0) (A_N 0) := by
      rw [unstableRealVec_def, alphaOfMeanPhase_zero_zero hN1, hα0, hβ0, hA0]
    rw [hinit, kuramotoRealFlow_ansatzPhiVec_of_isReduced3DSolution (by omega) hsol t,
      hα_c t, hα0, hA_c t]
  have hβ_lim : Tendsto β_N atTop (𝓝 1) :=
    reduced3DSolution_beta_tendsto_one_atTop zero_lt_one hN3 hsol (by linarith)
  have hρ_lim : Tendsto (fun t ↦ (1 - β_N t) / (1 + β_N t)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun t ↦ 1 - β_N t) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hβ_lim
    have hden : Tendsto (fun t ↦ 1 + β_N t) atTop (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add hβ_lim
    have hdiv : Tendsto (fun t ↦ (1 - β_N t) / (1 + β_N t)) atTop (𝓝 ((1 - 1) / (1 + 1))) :=
      hnum.div hden (by norm_num)
    simpa using hdiv
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro hik
    have hξ_mem : Real.pi * ansatzNode (2 * k) i + 0 ∈
        Set.Ioo (Real.pi * ((0 : ℤ) - 1 / 2)) (Real.pi * ((0 : ℤ) + 1 / 2)) := by
      rw [add_zero, ansatzNode_def]
      have hi_lt : (2 * (i : ℝ) + 1) < (2 * (k : ℝ)) := by
        have : 2 * i.1 + 1 < 2 * k := by omega
        exact_mod_cast this
      have hpos : 0 < (2 * (i : ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ)) := by positivity
      have hlt_half : (2 * (i : ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        push_cast; linarith
      push_cast at hpos hlt_half ⊢
      exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hlim_arc : Tendsto (fun t ↦ 2 * Real.arctan (((1 - β_N t) / (1 + β_N t)) *
        Real.tan (Real.pi * ansatzNode (2 * k) i)) - Real.pi) atTop (𝓝 (-Real.pi)) := by
      have hmul : Tendsto (fun t ↦ ((1 - β_N t) / (1 + β_N t)) *
          Real.tan (Real.pi * ansatzNode (2 * k) i)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hρ_lim.mul_const (Real.tan (Real.pi * ansatzNode (2 * k) i))
      have h1 := ((Real.continuous_arctan.tendsto 0).comp hmul).const_mul (2 : ℝ)
      simpa [Real.arctan_zero] using h1.sub_const Real.pi
    refine hlim_arc.congr fun t ↦ ?_
    rw [hflow t, ansatzPhiVec_apply, ansatzPhiNode_def, ansatzPhi_def,
      ansatzVarphi_eq_two_arctan_tan (hβmem t).1 (hβmem t).2 0 (ansatzNode (2 * k) i) 0 hξ_mem]
    simp
  · intro hik
    have hξ_mem : Real.pi * ansatzNode (2 * k) i + 0 ∈
        Set.Ioo (Real.pi * ((1 : ℤ) - 1 / 2)) (Real.pi * ((1 : ℤ) + 1 / 2)) := by
      rw [add_zero, ansatzNode_def]
      have hgt_half : 1 / 2 < (2 * (i : ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ)) := by
        rw [div_lt_div_iff₀ zero_lt_two (by positivity)]
        have : 2 * k < 2 * i.1 + 1 := by omega
        have hcast : (2 * (k : ℝ)) < 2 * (i : ℝ) + 1 := by exact_mod_cast this
        push_cast; linarith
      have hlt_one : (2 * (i : ℝ) + 1) / (2 * ((2 * k : ℕ) : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        have : 2 * i.1 + 1 < 2 * (2 * k) := by omega
        have hcast : 2 * (i : ℝ) + 1 < 2 * ((2 * k : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      push_cast at hgt_half hlt_one ⊢
      exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hlim_arc : Tendsto (fun t ↦ 2 * Real.arctan (((1 - β_N t) / (1 + β_N t)) *
        Real.tan (Real.pi * ansatzNode (2 * k) i)) + 2 * Real.pi - Real.pi) atTop (𝓝 Real.pi) := by
      have hmul : Tendsto (fun t ↦ ((1 - β_N t) / (1 + β_N t)) *
          Real.tan (Real.pi * ansatzNode (2 * k) i)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hρ_lim.mul_const (Real.tan (Real.pi * ansatzNode (2 * k) i))
      have h1 := ((Real.continuous_arctan.tendsto 0).comp hmul).const_mul (2 : ℝ)
      have h2 := (h1.add_const (2 * Real.pi)).sub_const Real.pi
      simpa [Real.arctan_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] using h2
    refine hlim_arc.congr fun t ↦ ?_
    rw [hflow t, ansatzPhiVec_apply, ansatzPhiNode_def, ansatzPhi_def,
      ansatzVarphi_eq_two_arctan_tan (hβmem t).1 (hβmem t).2 0 (ansatzNode (2 * k) i) 1 hξ_mem]
    simp

/-- Along the symmetric even-$N$ trajectory with `q = 0`, the $p$-Wasserstein distance to
$\delta_0$ converges to $\pi$ as $t \to +\infty$ for every $p \ge 1$ and $k \ge 2$. -/
theorem counterexample_even_wasserstein_tendsto {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : 1 ≤ p) :
    let : NeZero (2 * k) := ⟨by omega⟩
    Tendsto (fun t ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (empiricalCircleMeasure
        (torusProj (kuramotoRealFlow 1 (2 * k) t (unstableRealVec (2 * k) 0 (1 / 2) 0))))
      (Measure.dirac (0 : AddCircle (2 * Real.pi)))).toReal) atTop (𝓝 Real.pi) := by
  let : NeZero (2 * k) := ⟨by omega⟩
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdist_pi : dist ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) 0 = Real.pi := by
    rw [dist_zero_right]
    simpa [abs_of_pos Real.two_pi_pos] using AddCircle.norm_half_period_eq (2 * Real.pi)
  have hdist_neg_pi : dist ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) 0 = Real.pi := by
    rw [dist_zero_right]
    have : ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        -((Real.pi : ℝ) : AddCircle (2 * Real.pi)) := rfl
    rw [this, norm_neg, ← dist_zero_right, hdist_pi]
  have hcoord : ∀ i : Fin (2 * k),
      Tendsto (fun t ↦ dist (torusProj
        (kuramotoRealFlow 1 (2 * k) t (unstableRealVec (2 * k) 0 (1 / 2) 0)) i)
        (0 : AddCircle (2 * Real.pi)) ^ p) atTop (𝓝 (Real.pi ^ p)) := fun i ↦ by
    have hcont : Continuous (fun x : ℝ ↦
        dist ((x : ℝ) : AddCircle (2 * Real.pi)) 0 ^ p) :=
      (QuotientAddGroup.continuous_mk.dist continuous_const).rpow_const fun _ ↦ Or.inr hp_pos.le
    rcases lt_or_ge i.1 k with hik | hik
    · have h := (hcont.tendsto (-Real.pi)).comp ((counterexample_even_real_limit hk i).1 hik)
      rw [hdist_neg_pi] at h
      exact h.congr fun t ↦ by simp [torusProj_def]
    · have h := (hcont.tendsto Real.pi).comp ((counterexample_even_real_limit hk i).2 hik)
      rw [hdist_pi] at h
      exact h.congr fun t ↦ by simp [torusProj_def]
  have hrpow : Tendsto (fun t ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (empiricalCircleMeasure
        (torusProj (kuramotoRealFlow 1 (2 * k) t (unstableRealVec (2 * k) 0 (1 / 2) 0))))
      (Measure.dirac (0 : AddCircle (2 * Real.pi)))).toReal ^ p)
      atTop (𝓝 (Real.pi ^ p)) := by
    have hfin : Tendsto (fun t ↦ ∑ i : Fin (2 * k), dist (torusProj
        (kuramotoRealFlow 1 (2 * k) t (unstableRealVec (2 * k) 0 (1 / 2) 0)) i)
        (0 : AddCircle (2 * Real.pi)) ^ p) atTop (𝓝 (∑ _i : Fin (2 * k), Real.pi ^ p)) := by
      refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
      simpa only [Finset.sum_insert ha] using (hcoord a).add ih
    have hsum := hfin.const_mul (((2 * k : ℕ) : ℝ)⁻¹)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ h2k_ne] at hsum
    exact hsum.congr fun t ↦ (wassersteinEDist_empirical_dirac_rpow_eq _ _ hp).symm
  have hinv := hrpow.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.mpr hp_pos.le))
  rw [← Real.rpow_mul Real.pi_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hinv
  exact hinv.congr fun t ↦ by
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

/-- Counterexample refuting the Euclidean limit claim `|θ(t) - q 1| → 0` in Theorem
`\label{conv_rate_synchro}` Part (ii) at `N = 4`, `K = 1`, `q = 0`, `β₀ = 1/2`, `A₀ = 0`. -/
theorem counterexample_conv_rate_synchro_ii_real_limit :
    let θ₀ : EuclideanSpace ℝ (Fin 4) := unstableRealVec 4 0 (1 / 2) 0
    torusProj θ₀ ∈ kuramotoUnstableSet 1 4 (torusProj (incoherentEquilibrium 4 0)) ∧
      kuramotoMeanPhase θ₀ = 0 ∧
      ¬ Tendsto (fun t ↦ ‖kuramotoRealFlow 1 4 t θ₀ - coherentEquilibrium 4 0‖) atTop (𝓝 0) := by
  intro θ₀
  refine ⟨unstableParamSet_subset_kuramotoUnstableSet zero_lt_one (by norm_num) 0
      (torusProj_unstableRealVec_mem_unstableParamSet (by norm_num) 0
        (by constructor <;> norm_num) 0),
    kuramotoMeanPhase_unstableRealVec (by norm_num) 0 (1 / 2) 0, ?_⟩
  intro hlim
  have h0_zero : Tendsto (fun t ↦ kuramotoRealFlow 1 4 t θ₀ 0) atTop (𝓝 0) := by
    have hle : ∀ t, ‖kuramotoRealFlow 1 4 t θ₀ 0 - 0‖ ≤
        ‖kuramotoRealFlow 1 4 t θ₀ - coherentEquilibrium 4 0‖ := fun t ↦ by
      simpa [coherentEquilibrium_apply] using
        PiLp.norm_apply_le (kuramotoRealFlow 1 4 t θ₀ - coherentEquilibrium 4 0) (0 : Fin 4)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ by simpa using hle t) hlim)
  have h0_negpi : Tendsto (fun t ↦ kuramotoRealFlow 1 4 t θ₀ 0) atTop (𝓝 (-Real.pi)) :=
    (counterexample_even_real_limit (k := 2) le_rfl (0 : Fin 4)).1 (by decide)
  have heq : (0 : ℝ) = -Real.pi := tendsto_nhds_unique h0_zero h0_negpi
  linarith [Real.pi_pos]

/-- Counterexample refuting the un-repaired $p$-Wasserstein bound against $\delta_q$ in Theorem
`\label{conv_rate_synchro}` Part (ii) for every $p \ge 1$. -/
theorem counterexample_conv_rate_synchro_ii_wasserstein {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∃ D_p > 0, ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ (q : ℝ) (α_N β_N A_N : ℝ → ℝ),
      IsReduced3DSolution 1 N α_N β_N A_N →
      kuramotoMeanPhase (ansatzPhiVec N (α_N 0) (β_N 0) (A_N 0)) = q →
      0 < β_N 0 → ∀ t ≥ 0,
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
          (Measure.dirac (q : AddCircle (2 * Real.pi)))).toReal ^ p ≤
          D_p * (1 / (N : ℝ) + ((1 - β_N 0 ^ 2) / β_N 0 ^ 2) * Real.exp (-(1 / 3) * t)) := by
  rintro ⟨D_p, hDp, hbound⟩
  have hpi_p : 0 < Real.pi ^ p := Real.rpow_pos_of_pos Real.pi_pos p
  set k : ℕ := max 2 (Nat.ceil (D_p / Real.pi ^ p) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_gt : D_p / Real.pi ^ p < (k : ℝ) := by
    have h1 : D_p / Real.pi ^ p ≤ (Nat.ceil (D_p / Real.pi ^ p) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (D_p / Real.pi ^ p) + 1 : ℕ) ≤ k := le_max_right _ _
    have h3 : (Nat.ceil (D_p / Real.pi ^ p) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
    linarith
  let : NeZero (2 * k) := ⟨by omega⟩
  have hN3 : 3 ≤ 2 * k := by omega
  have hN1 : 1 ≤ 2 * k := by omega
  obtain ⟨α_N, β_N, A_N, hsol, hα0, hβ0, hA0⟩ :=
    exists_isReduced3DSolution 1 hN3 Real.pi (β₀ := 1 / 2) (by constructor <;> norm_num) 0
  have hinit : ansatzPhiVec (2 * k) (α_N 0) (β_N 0) (A_N 0) =
      unstableRealVec (2 * k) 0 (1 / 2) 0 := by
    rw [unstableRealVec_def, alphaOfMeanPhase_zero_zero hN1, hα0, hβ0, hA0]
  have hmean : kuramotoMeanPhase (ansatzPhiVec (2 * k) (α_N 0) (β_N 0) (A_N 0)) = 0 := by
    rw [hinit]; exact kuramotoMeanPhase_unstableRealVec hN1 0 (1 / 2) 0
  have hflow : ∀ t, ansatzPhiVec (2 * k) (α_N t) (β_N t) (A_N t) =
      kuramotoRealFlow 1 (2 * k) t (unstableRealVec (2 * k) 0 (1 / 2) 0) := fun t ↦ by
    rw [← hinit]
    exact (kuramotoRealFlow_ansatzPhiVec_of_isReduced3DSolution (by omega) hsol t).symm
  have hlhs : Tendsto (fun t ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (empiricalCircleMeasure (torusProj (ansatzPhiVec (2 * k) (α_N t) (β_N t) (A_N t))))
      (Measure.dirac ((0 : ℝ) : AddCircle (2 * Real.pi)))).toReal ^ p)
      atTop (𝓝 (Real.pi ^ p)) := by
    have h := (counterexample_even_wasserstein_tendsto hk2 hp).rpow_const (p := p)
      (Or.inr (by linarith))
    exact h.congr fun t ↦ by rw [hflow t]; rfl
  have hrhs : Tendsto (fun t ↦ D_p * (1 / ((2 * k : ℕ) : ℝ) +
      ((1 - β_N 0 ^ 2) / β_N 0 ^ 2) * Real.exp (-(1 / 3) * t)))
      atTop (𝓝 (D_p * (1 / ((2 * k : ℕ) : ℝ)))) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 3) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    have h1 := (tendsto_const_nhds (x := 1 / ((2 * k : ℕ) : ℝ))).add
      (hexp.const_mul ((1 - β_N 0 ^ 2) / β_N 0 ^ 2))
    simpa only [mul_zero, add_zero] using h1.const_mul D_p
  have hle : Real.pi ^ p ≤ D_p * (1 / ((2 * k : ℕ) : ℝ)) :=
    le_of_tendsto_of_tendsto hlhs hrhs (eventually_atTop.mpr ⟨0, fun t ht ↦
      hbound (2 * k) hN3 0 α_N β_N A_N hsol hmean (by linarith) t ht⟩)
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : Real.pi ^ p * ((2 * k : ℕ) : ℝ) ≤ D_p := by
    rwa [one_div, ← div_eq_mul_inv, le_div_iff₀ h2k_pos] at hle
  have hlt : D_p < (k : ℝ) * Real.pi ^ p := (div_lt_iff₀ hpi_p).mp hk_gt
  push_cast at hmul
  nlinarith [hpi_p]

/-- Counterexample refuting the un-repaired $1$-Wasserstein bound with logarithmic factor against
$\delta_q$ in Theorem `\label{conv_rate_synchro}` Part (ii). -/
theorem counterexample_conv_rate_synchro_ii_wasserstein_one :
    ¬ ∃ D_1 > 0, ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ (q : ℝ) (α_N β_N A_N : ℝ → ℝ),
      IsReduced3DSolution 1 N α_N β_N A_N →
      kuramotoMeanPhase (ansatzPhiVec N (α_N 0) (β_N 0) (A_N 0)) = q →
      0 < β_N 0 → ∀ t ≥ 0,
        (TauCeti.wassersteinEDist 1
          (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
          (Measure.dirac (q : AddCircle (2 * Real.pi)))).toReal ≤
          D_1 * (1 / (N : ℝ) + ((1 - β_N 0 ^ 2) / β_N 0 ^ 2) * Real.exp (-(1 / 3) * t) *
            (1 + |Real.log ((1 - β_N 0 ^ 2) / β_N 0 ^ 2)| + (1 / 3) * t)) := by
  rintro ⟨D_1, hD1, hbound⟩
  set k : ℕ := max 2 (Nat.ceil (D_1 / Real.pi) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_gt : D_1 / Real.pi < (k : ℝ) := by
    have h1 : D_1 / Real.pi ≤ (Nat.ceil (D_1 / Real.pi) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (D_1 / Real.pi) + 1 : ℕ) ≤ k := le_max_right _ _
    have h3 : (Nat.ceil (D_1 / Real.pi) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
    linarith
  let : NeZero (2 * k) := ⟨by omega⟩
  have hN3 : 3 ≤ 2 * k := by omega
  have hN1 : 1 ≤ 2 * k := by omega
  obtain ⟨α_N, β_N, A_N, hsol, hα0, hβ0, hA0⟩ :=
    exists_isReduced3DSolution 1 hN3 Real.pi (β₀ := 1 / 2) (by constructor <;> norm_num) 0
  have hinit : ansatzPhiVec (2 * k) (α_N 0) (β_N 0) (A_N 0) =
      unstableRealVec (2 * k) 0 (1 / 2) 0 := by
    rw [unstableRealVec_def, alphaOfMeanPhase_zero_zero hN1, hα0, hβ0, hA0]
  have hmean : kuramotoMeanPhase (ansatzPhiVec (2 * k) (α_N 0) (β_N 0) (A_N 0)) = 0 := by
    rw [hinit]; exact kuramotoMeanPhase_unstableRealVec hN1 0 (1 / 2) 0
  have hflow : ∀ t, ansatzPhiVec (2 * k) (α_N t) (β_N t) (A_N t) =
      kuramotoRealFlow 1 (2 * k) t (unstableRealVec (2 * k) 0 (1 / 2) 0) := fun t ↦ by
    rw [← hinit]
    exact (kuramotoRealFlow_ansatzPhiVec_of_isReduced3DSolution (by omega) hsol t).symm
  have hlhs : Tendsto (fun t ↦ (TauCeti.wassersteinEDist 1
      (empiricalCircleMeasure (torusProj (ansatzPhiVec (2 * k) (α_N t) (β_N t) (A_N t))))
      (Measure.dirac ((0 : ℝ) : AddCircle (2 * Real.pi)))).toReal)
      atTop (𝓝 Real.pi) := by
    have h := counterexample_even_wasserstein_tendsto hk2 le_rfl
    simp only [ENNReal.ofReal_one] at h
    exact h.congr fun t ↦ by rw [hflow t]; rfl
  set c : ℝ := (1 - β_N 0 ^ 2) / β_N 0 ^ 2
  have hdecay : Tendsto (fun t : ℝ ↦
      c * Real.exp (-(1 / 3) * t) * (1 + |Real.log c| + (1 / 3) * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ (1 / 3) * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
    have h1 := ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp hlin).const_mul
      (c * (1 + |Real.log c|))
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin).const_mul c
    have hsum := h1.add h2
    simp only [mul_zero, add_zero] at hsum
    exact hsum.congr fun t ↦ by
      simp only [Function.comp_apply, pow_one, neg_mul]; ring
  have hrhs : Tendsto (fun t ↦ D_1 * (1 / ((2 * k : ℕ) : ℝ) +
      c * Real.exp (-(1 / 3) * t) * (1 + |Real.log c| + (1 / 3) * t)))
      atTop (𝓝 (D_1 * (1 / ((2 * k : ℕ) : ℝ)))) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := 1 / ((2 * k : ℕ) : ℝ))).add hdecay).const_mul D_1
  have hle : Real.pi ≤ D_1 * (1 / ((2 * k : ℕ) : ℝ)) :=
    le_of_tendsto_of_tendsto hlhs hrhs (eventually_atTop.mpr ⟨0, fun t ht ↦
      hbound (2 * k) hN3 0 α_N β_N A_N hsol hmean (by linarith) t ht⟩)
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : Real.pi * ((2 * k : ℕ) : ℝ) ≤ D_1 := by
    rwa [one_div, ← div_eq_mul_inv, le_div_iff₀ h2k_pos] at hle
  have hlt : D_1 < (k : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hk_gt
  push_cast at hmul
  nlinarith [Real.pi_pos]

end Counterexamples

end Papers.arxiv_2608_24453
