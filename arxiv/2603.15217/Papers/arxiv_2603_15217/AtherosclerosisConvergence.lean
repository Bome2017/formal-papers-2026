module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Agostinelli, Keith L. Chambers,
   Helen M. Byrne, Mohit P. Dalwadi, "A multiscale discrete-to-continuum framework for
   structured population models", arXiv:2603.15217 (v3), https://arxiv.org/abs/2603.15217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CompartmentalChain
public import Papers.arxiv_2603_15217.AtherosclerosisSteady

import PaperLib.NumericalAnalysis.FiniteDifference.CenteredTaylor
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 5.3 (Part II): Discrete Steady State & Quantitative `O(N⁻¹)` `ℓ¹` Continuum Convergence

Formalization of the discrete steady-state existence/uniqueness and quantitative `O(N⁻¹)` `ℓ¹`
agreement between the discrete structured macrophage model and the composite continuum steady state
from Subsection 5.3 ("Comparison of discrete and continuum models" in `\label{sec:example}`) of
Agostinelli, Chambers, Byrne, and Dalwadi (`arXiv:2603.15217v3`):

1. **Unique nonnegative finite-chain steady state**: proves existence and uniqueness of the steady
   solution to the `(N + 1)`-compartment atherosclerosis chain (`athero_chain_steady_exists`),
   defines `atheroDiscreteSteady`, and establishes equilibrium vanishing of `structuredPopField`,
   componentwise nonnegativity, and exact total mass `1 / (2 * γ)` (`atheroDiscreteSteady_spec`,
   `atheroDiscreteSteady_unique`, `atheroDiscreteSteady_eq_steady`).
2. **Quantitative `O(N⁻¹)` `ℓ¹` discrete-to-continuum convergence**: combines Gaussian-weighted
   compact Taylor remainder bounds on the steady-state inner Fokker–Planck profile
   `atheroInnerSteady`, geometric summation over `√(N⁻¹)` grid shells, `erfc` tail bounds at
   `n = 0` and `n = N`, and M-matrix `ℓ¹` residual stability
   (`NumericalAnalysis.sum_abs_sub_le_of_chainAdvDiffOp_res`) to prove
   `∑ n, |atheroDiscreteSteady N kf kb (kf + kb) n - N⁻¹ * atheroCompositeSteady kf kb N (s_n)| ≤`
   `C / N` (`athero_discrete_continuum_l1_convergence`), the rescaled Riemann-sum comparison
   `N⁻¹ * ∑ n, |N * u_n - u^*(s_n)| ≤ C / N` matching `\label{fig:discrete vs continuum}`
   (`athero_rescaled_discrete_continuum_l1_convergence`), and `N → ∞` convergence to `0`
   (`tendsto_athero_discrete_continuum_l1`).

## Main declarations

* `athero_chain_steady_exists`, `atheroDiscreteSteady`, `atheroDiscreteSteady_def`,
  `atheroDiscreteSteady_spec`, `atheroDiscreteSteady_unique`, `atheroDiscreteSteady_eq_steady`.
* `athero_discrete_continuum_l1_convergence`, `athero_rescaled_discrete_continuum_l1_convergence`,
  `tendsto_athero_discrete_continuum_l1`, `athero_benchmark_steady_convergence_witness`.

## Source correspondence

* `main.tex` (`arXiv:2603.15217v3`, Subsection 5.3):
  - `\label{eq:parameters for discrete vs continuum}`,
    `\label{eq:inner ODE steady state specific case}`, `\label{eq:analytical solution inner}`,
    `\label{fig:discrete vs continuum}`: `athero_chain_steady_exists`, `atheroDiscreteSteady`,
    `atheroDiscreteSteady_eq_steady`, `athero_discrete_continuum_l1_convergence`,
    `athero_rescaled_discrete_continuum_l1_convergence`, `tendsto_athero_discrete_continuum_l1`,
    `athero_benchmark_steady_convergence_witness`.
-/

public section

namespace Papers.arxiv_2603_15217

open Filter Metric Real Set
open scoped ContDiff Nat Topology

noncomputable section

/-! ## 1. Finite-Chain Discrete Steady State -/

section DiscreteSteady

private lemma athero_chain_nonneg_kPlus {N : ℕ} {kf : ℝ} (hkf : 0 ≤ kf)
    (m : Fin (N + 1)) : 0 ≤ (N : ℝ) * linearKPlus kf N m.val 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp only [linearKPlus_apply]
    exact mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hkf (sub_nonneg.mpr
      ((div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp m.isLt)))))

private lemma athero_chain_nonneg_kMinus {N : ℕ} {kb : ℝ} (hkb : 0 ≤ kb)
    (m : Fin (N + 1)) : 0 ≤ (N : ℝ) * linearKMinus kb N m.val 0 := by
  simp only [linearKMinus_apply]; exact mul_nonneg (Nat.cast_nonneg N) (by positivity)

/-- Existence and uniqueness of the steady finite-chain solution for the linear-rate model. -/
theorem athero_chain_steady_exists (N : ℕ) {kf kb γ : ℝ}
    (hkf : 0 ≤ kf) (hkb : 0 ≤ kb) (hγ : 0 < γ) :
    ∃! u : Fin (N + 1) → ℝ, ∀ n : Fin (N + 1),
      NumericalAnalysis.chainAdvDiffOp N (fun m ↦ (N : ℝ) * linearKPlus kf N m.val 0)
        (fun m ↦ (N : ℝ) * linearKMinus kb N m.val 0)
        (fun m ↦ linearBeta γ m.val 0) u n + (if n.val = 0 then (1 / 2 : ℝ) else 0) = 0 := by
  simpa only [linearBeta_apply] using
    NumericalAnalysis.existsUnique_chainAdvDiffOp_steady
      (athero_chain_nonneg_kPlus hkf) (athero_chain_nonneg_kMinus hkb)
      hγ (fun _ ↦ le_rfl) (fun n : Fin (N + 1) ↦ if n.val = 0 then (1 / 2 : ℝ) else 0)

/-- Unique steady-state solution `atheroDiscreteSteady N kf kb γ : Fin (N + 1) → ℝ`. -/
def atheroDiscreteSteady (N : ℕ) (kf kb γ : ℝ) : Fin (N + 1) → ℝ :=
  if h : 0 ≤ kf ∧ 0 ≤ kb ∧ 0 < γ then
    Classical.choose (athero_chain_steady_exists N h.1 h.2.1 h.2.2).exists
  else 0

/-- Definitional expansion of `atheroDiscreteSteady`. -/
theorem atheroDiscreteSteady_def (N : ℕ) (kf kb γ : ℝ) : atheroDiscreteSteady N kf kb γ =
    if h : 0 ≤ kf ∧ 0 ≤ kb ∧ 0 < γ then
      Classical.choose (athero_chain_steady_exists N h.1 h.2.1 h.2.2).exists else 0 := by rfl

/-- Specification that `atheroDiscreteSteady N kf kb γ` solves the steady finite-chain ODE. -/
theorem atheroDiscreteSteady_spec (N : ℕ) {kf kb γ : ℝ}
    (hkf : 0 ≤ kf) (hkb : 0 ≤ kb) (hγ : 0 < γ) (n : Fin (N + 1)) :
    NumericalAnalysis.chainAdvDiffOp N (fun m ↦ (N : ℝ) * linearKPlus kf N m.val 0)
      (fun m ↦ (N : ℝ) * linearKMinus kb N m.val 0) (fun m ↦ linearBeta γ m.val 0)
      (atheroDiscreteSteady N kf kb γ) n + (if n.val = 0 then (1 / 2 : ℝ) else 0) = 0 := by
  have h : 0 ≤ kf ∧ 0 ≤ kb ∧ 0 < γ := ⟨hkf, hkb, hγ⟩
  rw [atheroDiscreteSteady_def, dite_eq_left h]
  exact Classical.choose_spec (athero_chain_steady_exists N h.1 h.2.1 h.2.2).exists n

/-- Uniqueness of `atheroDiscreteSteady N kf kb γ`. -/
theorem atheroDiscreteSteady_unique (N : ℕ) {kf kb γ : ℝ}
    (hkf : 0 ≤ kf) (hkb : 0 ≤ kb) (hγ : 0 < γ) {v : Fin (N + 1) → ℝ}
    (hv : ∀ n : Fin (N + 1),
      NumericalAnalysis.chainAdvDiffOp N (fun m ↦ (N : ℝ) * linearKPlus kf N m.val 0)
        (fun m ↦ (N : ℝ) * linearKMinus kb N m.val 0)
        (fun m ↦ linearBeta γ m.val 0) v n + (if n.val = 0 then (1 / 2 : ℝ) else 0) = 0) :
    v = atheroDiscreteSteady N kf kb γ :=
  (athero_chain_steady_exists N hkf hkb hγ).unique hv (atheroDiscreteSteady_spec N hkf hkb hγ)

/-- Steady-state verification, nonnegativity, and exact total mass `1 / (2 * γ)` for
`atheroDiscreteSteady N kf kb γ`. -/
theorem atheroDiscreteSteady_eq_steady (N : ℕ) {kf kb γ : ℝ}
    (hkf : 0 ≤ kf) (hkb : 0 ≤ kb) (hγ : 0 < γ) :
    structuredPopField N (linearKPlus kf N) (linearKMinus kb N) (linearBeta γ)
      linearRecruitLeft linearRecruitRight 0 (WithLp.toLp 2 (atheroDiscreteSteady N kf kb γ)) = 0 ∧
      (∀ n : Fin (N + 1), 0 ≤ atheroDiscreteSteady N kf kb γ n) ∧
      ∑ n : Fin (N + 1), atheroDiscreteSteady N kf kb γ n = 1 / (2 * γ) := by
  have hspec := atheroDiscreteSteady_spec N hkf hkb hγ
  refine ⟨?_, ?_, ?_⟩
  · ext n; rw [structuredPopField_eq_chainAdvDiffOp, PiLp.zero_apply]
    simp only [linearRecruitLeft_apply, linearRecruitRight_apply, ite_self, add_zero]
    exact hspec n
  · have hspec' : ∀ n : Fin (N + 1),
        NumericalAnalysis.chainAdvDiffOp N (fun m ↦ (N : ℝ) * linearKPlus kf N m.val 0)
          (fun m ↦ (N : ℝ) * linearKMinus kb N m.val 0) (fun _ ↦ γ)
          (atheroDiscreteSteady N kf kb γ) n + (if n.val = 0 then (1 / 2 : ℝ) else 0) = 0 := by
      simpa only [linearBeta_apply] using hspec
    exact NumericalAnalysis.nonneg_of_chainAdvDiffOp_add_eq_zero
      (athero_chain_nonneg_kPlus hkf) (athero_chain_nonneg_kMinus hkb)
      hγ (fun _ ↦ le_rfl) hspec' (fun n ↦ by split_ifs <;> norm_num)
  · have hsum0 : ∑ n : Fin (N + 1),
        (NumericalAnalysis.chainAdvDiffOp N (fun m ↦ (N : ℝ) * linearKPlus kf N m.val 0)
          (fun m ↦ (N : ℝ) * linearKMinus kb N m.val 0) (fun m ↦ linearBeta γ m.val 0)
          (atheroDiscreteSteady N kf kb γ) n + (if n.val = 0 then (1 / 2 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ hspec n
    rw [Finset.sum_add_distrib, NumericalAnalysis.sum_chainAdvDiffOp] at hsum0
    have hsrc_sum : (∑ n : Fin (N + 1), if n.val = 0 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [show b.val ≠ 0 from fun h ↦ hb (Fin.ext h)]
      · simp
    simp only [linearBeta_apply, ← Finset.mul_sum, hsrc_sum] at hsum0
    field_simp [hγ.ne']; linarith

end DiscreteSteady

/-! ## 2. Quantitative `O(N⁻¹)` `ℓ¹` Convergence to the Composite Continuum Steady State -/

section L1Convergence

private lemma erfc_le_two_div_sq {x : ℝ} (hx : 0 < x) : TauCeti.Real.erfc x ≤ 2 / x ^ 2 := by
  by_cases hx1 : x ≤ 1
  · have hsq : x ^ 2 ≤ 1 := by nlinarith
    calc TauCeti.Real.erfc x ≤ 2 := (TauCeti.Real.erfc_lt_two x).le
      _ = 2 / 1 := (div_one 2).symm
      _ ≤ 2 / x ^ 2 := by gcongr
  · push Not at hx1
    let f : ℝ → ℝ := fun t ↦ (1 / (√π * x)) * Real.exp (-t ^ 2) - TauCeti.Real.erfc t
    have hf_deriv_at : ∀ t : ℝ,
        HasDerivAt f ((2 / √π) * (1 - t / x) * Real.exp (-t ^ 2)) t := fun t ↦ by
      have hsq : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).neg using 1; ring
      have hπ : √π ≠ 0 := by positivity
      refine ((hsq.exp.const_mul (1 / (√π * x))).sub
        (TauCeti.Real.hasDerivAt_erfc t)).congr_deriv ?_
      field_simp [hx.ne', hπ]; ring
    have hf_anti : AntitoneOn f (Ici x) :=
      antitoneOn_of_deriv_nonpos (convex_Ici x) (by simp only [f]; fun_prop)
        (fun t _ ↦ (hf_deriv_at t).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
          rw [interior_Ici] at ht; rw [(hf_deriv_at t).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (sub_nonpos.mpr ((one_le_div hx).mpr ht.le))) (Real.exp_pos _).le)
    have hf_tend : Tendsto f atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_pow_atTop (by decide : 2 ≠ 0)))
      simpa [f] using (hexp.const_mul (1 / (√π * x))).sub TauCeti.Real.tendsto_erfc_atTop
    have herfc_exp : TauCeti.Real.erfc x ≤ (1 / (√π * x)) * Real.exp (-x ^ 2) :=
      sub_nonneg.mp (le_of_tendsto hf_tend
        (eventually_ge_atTop x |>.mono fun t ht ↦ hf_anti self_mem_Ici ht ht))
    have hπ1 : 1 ≤ √π := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have hexp_inv : Real.exp (-x ^ 2) ≤ 1 / x ^ 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (sq_pos_of_pos hx) (by linarith [Real.add_one_le_exp (x ^ 2)])
    have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith
    calc TauCeti.Real.erfc x ≤ (1 / (√π * x)) * Real.exp (-x ^ 2) := herfc_exp
      _ ≤ (1 / (1 * x)) * (1 / x ^ 2) := by gcongr
      _ = 1 / x ^ 3 := by ring
      _ ≤ 1 / x ^ 2 := by gcongr
      _ ≤ 2 / x ^ 2 := by gcongr; norm_num

private lemma gaussian_poly_bound {a : ℝ} (ha : 0 < a) (z : ℝ) :
    |z| * Real.exp (-2 * a * z ^ 2) ≤ (1 + a⁻¹) * Real.exp (-a * z ^ 2) ∧
      z ^ 2 * Real.exp (-2 * a * z ^ 2) ≤ a⁻¹ * Real.exp (-a * z ^ 2) := by
  have hsq : z ^ 2 * Real.exp (-a * z ^ 2) ≤ a⁻¹ := by
    rw [← one_div, le_div_iff₀ ha, show Real.exp (-a * z ^ 2) = (Real.exp (a * z ^ 2))⁻¹ by
      rw [← Real.exp_neg, neg_mul], show z ^ 2 * (Real.exp (a * z ^ 2))⁻¹ * a =
      (a * z ^ 2) * (Real.exp (a * z ^ 2))⁻¹ by ring]
    exact mul_inv_le_of_le_mul₀ (Real.exp_pos _).le (by positivity)
      (by linarith [Real.add_one_le_exp (a * z ^ 2)])
  have hsplit : Real.exp (-2 * a * z ^ 2) = Real.exp (-a * z ^ 2) * Real.exp (-a * z ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hz_abs : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
  refine ⟨?_, ?_⟩
  · calc |z| * Real.exp (-2 * a * z ^ 2)
        ≤ (1 + z ^ 2) * (Real.exp (-a * z ^ 2) * Real.exp (-a * z ^ 2)) :=
          hsplit ▸ mul_le_mul_of_nonneg_right hz_abs (Real.exp_pos _).le
      _ = (Real.exp (-a * z ^ 2) + z ^ 2 * Real.exp (-a * z ^ 2)) *
            Real.exp (-a * z ^ 2) := by ring
      _ ≤ (1 + a⁻¹) * Real.exp (-a * z ^ 2) := by
          gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
  · rw [hsplit, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le

private lemma gaussian_shift_bound {a : ℝ} (ha : 0 < a) {z₀ y : ℝ}
    (hy : y ∈ Icc (z₀ - 1) (z₀ + 1)) :
    Real.exp (-2 * a * y ^ 2) ≤ Real.exp (2 * a) * Real.exp (-a * z₀ ^ 2) := by
  have hy_sub : (z₀ - y) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hz_sq : z₀ ^ 2 ≤ 2 * y ^ 2 + 2 := by nlinarith [sq_nonneg (z₀ - 2 * y)]
  calc Real.exp (-2 * a * y ^ 2)
      ≤ Real.exp (2 * a + (-a * z₀ ^ 2)) := Real.exp_le_exp.mpr (by nlinarith [ha.le, hz_sq])
    _ = Real.exp (2 * a) * Real.exp (-a * z₀ ^ 2) := Real.exp_add _ _

private lemma card_grid_unit_interval_le {N : ℕ} (hN : 1 ≤ N) (c L : ℝ) :
    let δ : ℝ := Real.sqrt (N : ℝ)⁻¹
    let z : Fin (N + 1) → ℝ := fun n ↦ (gridCoord N n.val - c) / δ
    ((Finset.univ.filter (fun n : Fin (N + 1) ↦ L ≤ z n ∧ z n ≤ L + 1)).card : ℝ) ≤
      2 * δ⁻¹ := by
  intro δ z; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (inv_pos.mpr hN_pos)
  have hδ_le : δ ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN))
  have hinv_ge : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ_pos).mpr hδ_le
  set S := Finset.univ.filter (fun n : Fin (N + 1) ↦ L ≤ z n ∧ z n ≤ L + 1)
  by_cases hne : S.Nonempty
  · let nMin := S.min' hne; let nMax := S.max' hne
    have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
    have hmin_le_max : nMin.val ≤ nMax.val := Finset.min'_le S nMax (Finset.max'_mem S hne)
    have hdiff_le : ((nMax.val - nMin.val : ℕ) : ℝ) * δ ≤ 1 := by
      have hsq : (N : ℝ)⁻¹ = δ ^ 2 := (Real.sq_sqrt (inv_nonneg.mpr hN_pos.le)).symm
      have hstep : z nMax - z nMin = ((nMax.val - nMin.val : ℕ) : ℝ) * δ := by
        simp only [z, gridCoord_def, Nat.cast_sub hmin_le_max, hsq]; field_simp [hδ_pos.ne']; ring
      linarith [hmin_mem.2.1, hmax_mem.2.2]
    have hnat_le : ((nMax.val - nMin.val : ℕ) : ℝ) ≤ δ⁻¹ :=
      (le_div_iff₀ hδ_pos).mpr hdiff_le |>.trans_eq (one_div δ)
    have hcard_le : S.card ≤ (Finset.Icc nMin.val nMax.val).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      rw [Finset.coe_Icc]; exact ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
    rw [Nat.card_Icc] at hcard_le
    have hcast : (S.card : ℝ) ≤ ((nMax.val - nMin.val : ℕ) : ℝ) + 1 := by
      have hle_cast : (S.card : ℝ) ≤ ((nMax.val + 1 - nMin.val : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard_le
      have hsub_eq : nMax.val + 1 - nMin.val = (nMax.val - nMin.val) + 1 := by omega
      rw [hsub_eq, Nat.cast_add, Nat.cast_one] at hle_cast; exact hle_cast
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

private lemma sum_grid_gaussian_le {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    let δ : ℝ := Real.sqrt (N : ℝ)⁻¹
    let z : Fin (N + 1) → ℝ := fun n ↦ (gridCoord N n.val - c) / δ
    ∑ n : Fin (N + 1), δ * Real.exp (-r * z n ^ 2) ≤ 4 / (1 - Real.exp (-r)) := by
  intro δ z; have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hN))
  let bucket : Fin (N + 1) → ℕ := fun n ↦ Nat.floor |z n|
  let M : ℕ := Finset.univ.sup bucket
  have hmaps : ∀ n ∈ (Finset.univ : Finset (Fin (N + 1))), bucket n ∈ Finset.range (M + 1) :=
    fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := bucket) hn))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n ↦ δ * Real.exp (-r * z n ^ 2))]
  have hterm : ∀ k ∈ Finset.range (M + 1),
      (∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) ↦ bucket n = k),
        δ * Real.exp (-r * z n ^ 2)) ≤ 4 * (Real.exp (-r)) ^ k := fun k _ ↦ by
    let Fk := Finset.univ.filter (fun n : Fin (N + 1) ↦ bucket n = k)
    have hpt : ∀ n ∈ Fk, δ * Real.exp (-r * z n ^ 2) ≤ δ * (Real.exp (-r)) ^ k := fun n hn ↦ by
      have hk_le : (k : ℝ) ≤ |z n| :=
        (Finset.mem_filter.mp hn).2 ▸ Nat.floor_le (abs_nonneg (z n))
      have hk_sq : (k : ℝ) ≤ z n ^ 2 := by
        have hk_cast : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          exact_mod_cast (by simpa [sq] using Nat.le_mul_self k)
        exact hk_cast.trans ((sq_abs (z n)) ▸
          sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) k]) hk_le)
      have hexp_le : Real.exp (-r * z n ^ 2) ≤ (Real.exp (-r)) ^ k := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left hexp_le hδ_pos.le
    have hcard_le : (Fk.card : ℝ) ≤ 4 * δ⁻¹ := by
      let sPos := Finset.univ.filter (fun n : Fin (N + 1) ↦ (k : ℝ) ≤ z n ∧ z n ≤ (k : ℝ) + 1)
      let sNeg := Finset.univ.filter
        (fun n : Fin (N + 1) ↦ -((k : ℝ) + 1) ≤ z n ∧ z n ≤ -((k : ℝ) + 1) + 1)
      have hsub : Fk ⊆ sPos ∪ sNeg := by
        intro n hn; have hfl : Nat.floor |z n| = k := (Finset.mem_filter.mp hn).2
        have hk_le : (k : ℝ) ≤ |z n| := hfl ▸ Nat.floor_le (abs_nonneg (z n))
        have hk_lt : |z n| < (k : ℝ) + 1 := hfl ▸ Nat.lt_floor_add_one |z n|
        rw [Finset.mem_union]; rcases le_total 0 (z n) with hz | hz
        · left; rw [abs_of_nonneg hz] at hk_le hk_lt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ n, hk_le, hk_lt.le⟩
        · right; rw [abs_of_nonpos hz] at hk_le hk_lt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ n, by linarith, by linarith⟩
      have hcu : (Fk.card : ℝ) ≤ (sPos.card : ℝ) + (sNeg.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le sPos sNeg)
      linarith [card_grid_unit_interval_le hN c (k : ℝ),
        card_grid_unit_interval_le hN c (-((k : ℝ) + 1))]
    calc (∑ n ∈ Fk, δ * Real.exp (-r * z n ^ 2))
        ≤ (Fk.card : ℝ) * (δ * (Real.exp (-r)) ^ k) :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (4 * δ⁻¹) * (δ * (Real.exp (-r)) ^ k) := by gcongr
      _ = 4 * (Real.exp (-r)) ^ k := by field_simp [hδ_pos.ne']
  have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hgeom : ∑ k ∈ Finset.range (M + 1), (Real.exp (-r)) ^ k ≤ 1 / (1 - Real.exp (-r)) := by
    rw [le_div_iff₀ (sub_pos.mpr hexp_lt), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)
  calc ∑ k ∈ Finset.range (M + 1), (∑ n ∈ Finset.univ.filter
          (fun n : Fin (N + 1) ↦ bucket n = k), δ * Real.exp (-r * z n ^ 2))
      ≤ 4 * ∑ k ∈ Finset.range (M + 1), (Real.exp (-r)) ^ k :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (1 / (1 - Real.exp (-r))) := by gcongr
    _ = 4 / (1 - Real.exp (-r)) := by ring

private lemma athero_fd_algebra (kf kb c s z δ W0 Wm Wp dW d2W : ℝ)
    (hstag : kf * (1 - c) = kb * c) (hs : s = c + δ * z) :
    kf * (1 - (s - δ ^ 2)) * Wm - kf * (1 - s) * W0 +
        kb * (s + δ ^ 2) * Wp - kb * s * W0 - (kf + kb) * δ ^ 2 * W0 =
      (kb * c) * ((Wp - (W0 + δ * dW + δ ^ 2 / 2 * d2W)) +
          (Wm - (W0 + (-δ) * dW + (-δ) ^ 2 / 2 * d2W))) +
        δ * z * (kb * (Wp - (W0 + δ * dW)) - kf * (Wm - (W0 + (-δ) * dW))) +
        δ ^ 2 * (kf * (Wm - W0) + kb * (Wp - W0)) +
        δ ^ 2 * ((kb * c) * d2W + (kf + kb) * z * dW) := by
  subst hs; linear_combination (Wm - W0) * hstag

private lemma athero_fd_combine {D kf kb a r M₁ M₂ M₃ δ z E₁ E₂ T₁ T₂ Dp Dm : ℝ}
    (hD : 0 ≤ D) (hkf : 0 ≤ kf) (hkb : 0 ≤ kb) (ha : 0 < a) (hr : r = a / 2) (hδ : 0 ≤ δ)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hE₁ : |E₁| ≤ M₃ * Real.exp (-a * z ^ 2) * δ ^ 3 / 6)
    (hE₂ : |E₂| ≤ M₃ * Real.exp (-a * z ^ 2) * δ ^ 3 / 6)
    (hT₁ : |T₁| ≤ M₂ * Real.exp (-a * z ^ 2) * δ ^ 2 / 2)
    (hT₂ : |T₂| ≤ M₂ * Real.exp (-a * z ^ 2) * δ ^ 2 / 2)
    (hDp : |Dp| ≤ (M₁ + M₂ / 2) * Real.exp (-a * z ^ 2) * δ)
    (hDm : |Dm| ≤ (M₁ + M₂ / 2) * Real.exp (-a * z ^ 2) * δ) :
    |D * (E₁ + E₂) + δ * z * (kb * T₁ - kf * T₂) + δ ^ 2 * (kf * Dm + kb * Dp)| ≤
      ((D / 3) * M₃ + ((kf + kb) / 2) * M₂ * (1 + r⁻¹) +
        (kf + kb) * (M₁ + M₂ / 2)) * δ ^ 3 * Real.exp (-r * z ^ 2) := by
  let Ea := Real.exp (-a * z ^ 2); let Er := Real.exp (-r * z ^ 2)
  have ha1 : |D * (E₁ + E₂)| ≤ (D / 3) * M₃ * δ ^ 3 * Ea := by
    rw [abs_mul, abs_of_nonneg hD]
    have hE : |E₁ + E₂| ≤ M₃ * Ea * δ ^ 3 / 3 :=
      ((abs_add_le E₁ E₂).trans (add_le_add hE₁ hE₂)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hE hD).trans_eq (by ring)
  have ha2 : |δ * z * (kb * T₁ - kf * T₂)| ≤ ((kf + kb) / 2) * M₂ * δ ^ 3 * (|z| * Ea) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hδ]
    have hsub : |kb * T₁ - kf * T₂| ≤ (kb + kf) * (M₂ * Ea * δ ^ 2 / 2) := by
      calc |kb * T₁ - kf * T₂| ≤ kb * |T₁| + kf * |T₂| := (abs_sub _ _).trans_eq
            (by rw [abs_mul, abs_mul, abs_of_nonneg hkb, abs_of_nonneg hkf])
        _ ≤ kb * (M₂ * Ea * δ ^ 2 / 2) + kf * (M₂ * Ea * δ ^ 2 / 2) := by gcongr
        _ = (kb + kf) * (M₂ * Ea * δ ^ 2 / 2) := by ring
    exact (mul_le_mul_of_nonneg_left hsub (mul_nonneg hδ (abs_nonneg z))).trans_eq (by ring)
  have ha3 : |δ ^ 2 * (kf * Dm + kb * Dp)| ≤ (kf + kb) * (M₁ + M₂ / 2) * δ ^ 3 * Ea := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
    have hsum : |kf * Dm + kb * Dp| ≤ (kf + kb) * ((M₁ + M₂ / 2) * Ea * δ) := by
      calc |kf * Dm + kb * Dp| ≤ kf * |Dm| + kb * |Dp| := (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_mul, abs_of_nonneg hkf, abs_of_nonneg hkb])
        _ ≤ kf * ((M₁ + M₂ / 2) * Ea * δ) + kb * ((M₁ + M₂ / 2) * Ea * δ) := by gcongr
        _ = (kf + kb) * ((M₁ + M₂ / 2) * Ea * δ) := by ring
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg δ)).trans_eq (by ring)
  have hexp_ar : Ea ≤ Er := by
    simp only [Ea, Er, hr]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z])
  have hz_exp_ar : |z| * Ea ≤ (1 + r⁻¹) * Er := by
    simpa [Ea, Er, hr, neg_mul, show 2 * (a / 2) = a by ring] using
      (gaussian_poly_bound (half_pos ha) z).1
  calc |D * (E₁ + E₂) + δ * z * (kb * T₁ - kf * T₂) + δ ^ 2 * (kf * Dm + kb * Dp)|
      ≤ |D * (E₁ + E₂)| + |δ * z * (kb * T₁ - kf * T₂)| + |δ ^ 2 * (kf * Dm + kb * Dp)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (D / 3) * M₃ * δ ^ 3 * Ea + ((kf + kb) / 2) * M₂ * δ ^ 3 * (|z| * Ea) +
          (kf + kb) * (M₁ + M₂ / 2) * δ ^ 3 * Ea := add_le_add (add_le_add ha1 ha2) ha3
    _ ≤ (D / 3) * M₃ * δ ^ 3 * Er + ((kf + kb) / 2) * M₂ * δ ^ 3 * ((1 + r⁻¹) * Er) +
          (kf + kb) * (M₁ + M₂ / 2) * δ ^ 3 * Er := by gcongr
    _ = ((D / 3) * M₃ + ((kf + kb) / 2) * M₂ * (1 + r⁻¹) +
          (kf + kb) * (M₁ + M₂ / 2)) * δ ^ 3 * Er := by ring

private lemma chainAdvDiffOp_inner_profile_bound
    {kf kb a r M₁ M₂ M₃ : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    (ha : 0 < a) (hr : r = a / 2) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (W : ℝ → ℝ) (hW_cd : ContDiff ℝ 3 W)
    (hW_ode : ∀ z : ℝ, (1 / 2) * (kf * (1 - atheroStagnation kf kb) +
      kb * atheroStagnation kf kb) * deriv^[2] W z + (kf + kb) * z * deriv W z = 0)
    (hW_bd : ∀ z₀ y : ℝ, y ∈ Icc (z₀ - 1) (z₀ + 1) →
      |deriv W y| ≤ M₁ * Real.exp (-a * z₀ ^ 2) ∧
      |deriv^[2] W y| ≤ M₂ * Real.exp (-a * z₀ ^ 2) ∧
      |deriv^[3] W y| ≤ M₃ * Real.exp (-a * z₀ ^ 2))
    {N : ℕ} (hN : 1 ≤ N) (n : Fin (N + 1)) (hn0 : 0 < n.val) (hnN : n.val < N) :
    let δ : ℝ := Real.sqrt (N : ℝ)⁻¹; let c : ℝ := atheroStagnation kf kb
    let D : ℝ := (1 / 2) * (kf * (1 - c) + kb * c)
    let C : ℝ := (D / 3) * M₃ + ((kf + kb) / 2) * M₂ * (1 + r⁻¹) + (kf + kb) * (M₁ + M₂ / 2)
    |NumericalAnalysis.chainAdvDiffOp N (fun m ↦ (N : ℝ) * linearKPlus kf N m.val 0)
        (fun m ↦ (N : ℝ) * linearKMinus kb N m.val 0) (fun m ↦ linearBeta (kf + kb) m.val 0)
        (fun m ↦ (N : ℝ)⁻¹ * W ((gridCoord N m.val - c) / δ)) n| ≤
      C * δ ^ 3 * Real.exp (-r * ((gridCoord N n.val - c) / δ) ^ 2) := by
  intro δ c D C; have hsum : 0 < kf + kb := add_pos hkf hkb
  have hstag_eq : kf * (1 - c) = kb * c := by
    simp only [c, atheroStagnation_apply]; field_simp; ring
  have hD_eq : D = kb * c := by simp only [D, c]; linarith
  have hD_pos : 0 < kb * c := mul_pos hkb (atheroStagnation_unique hkf hkb).1.1
  have hD_pos' : 0 < D := hD_eq ▸ hD_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (inv_pos.mpr hN_pos)
  have hδ_le : δ ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN))
  have hδ_sq : δ ^ 2 = (N : ℝ)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hN_pos.le)
  have hN_inv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN_pos.ne'
  let s : ℝ := gridCoord N n.val; let z : ℝ := (s - c) / δ
  have hzp : (gridCoord N (n.val + 1) - c) / δ = z + δ := by
    rw [show gridCoord N (n.val + 1) = s + (N : ℝ)⁻¹ by
      simp only [s, gridCoord_def, Nat.cast_add, Nat.cast_one]; ring, ← hδ_sq]
    simp only [z]; field_simp [hδ_pos.ne']; ring
  have hzm : (gridCoord N (n.val - 1) - c) / δ = z - δ := by
    rw [show gridCoord N (n.val - 1) = s - (N : ℝ)⁻¹ by
      simp only [s, gridCoord_def, Nat.cast_sub hn0, Nat.cast_one]; ring, ← hδ_sq]
    simp only [z]; field_simp [hδ_pos.ne']; ring
  rw [NumericalAnalysis.chainAdvDiffOp_of_pos_of_lt hn0 hnN]
  simp only [linearKPlus_apply, linearKMinus_apply, linearBeta_apply]; rw [hzp, hzm]
  have hkp_prev :
      (N : ℝ) * (kf * (1 - ((n.val - 1 : ℕ) : ℝ) / (N : ℝ))) * ((N : ℝ)⁻¹ * W (z - δ)) =
        kf * (1 - (s - δ ^ 2)) * W (z - δ) := by
    rw [Nat.cast_sub hn0, Nat.cast_one, show ((n.val : ℝ) - 1) / (N : ℝ) = s - δ ^ 2 by
      simp only [s, gridCoord_def, hδ_sq]; ring]
    linear_combination (kf * (1 - (s - δ ^ 2)) * W (z - δ)) * hN_inv
  have hkp_curr : (N : ℝ) * (kf * (1 - (n.val : ℝ) / (N : ℝ))) * ((N : ℝ)⁻¹ * W z) =
      kf * (1 - s) * W z := by
    rw [show (n.val : ℝ) / (N : ℝ) = s by simp [s, gridCoord_def, div_eq_mul_inv]]
    linear_combination (kf * (1 - s) * W z) * hN_inv
  have hkm_next :
      (N : ℝ) * (kb * (((n.val + 1 : ℕ) : ℝ) / (N : ℝ))) * ((N : ℝ)⁻¹ * W (z + δ)) =
        kb * (s + δ ^ 2) * W (z + δ) := by
    rw [Nat.cast_add, Nat.cast_one, show ((n.val : ℝ) + 1) / (N : ℝ) = s + δ ^ 2 by
      simp only [s, gridCoord_def, hδ_sq]; ring]
    linear_combination (kb * (s + δ ^ 2) * W (z + δ)) * hN_inv
  have hkm_curr : (N : ℝ) * (kb * ((n.val : ℝ) / (N : ℝ))) * ((N : ℝ)⁻¹ * W z) =
      kb * s * W z := by
    rw [show (n.val : ℝ) / (N : ℝ) = s by simp [s, gridCoord_def, div_eq_mul_inv]]
    linear_combination (kb * s * W z) * hN_inv
  have hbeta_curr : (kf + kb) * ((N : ℝ)⁻¹ * W z) = (kf + kb) * δ ^ 2 * W z := by
    rw [← hδ_sq]; ring
  change |↑N * (kf * (1 - ↑(n.val - 1) / ↑N)) * ((↑N)⁻¹ * W (z - δ)) -
      ↑N * (kf * (1 - ↑n.val / ↑N)) * ((↑N)⁻¹ * W z) +
      ↑N * (kb * (↑(n.val + 1) / ↑N)) * ((↑N)⁻¹ * W (z + δ)) -
      ↑N * (kb * (↑n.val / ↑N)) * ((↑N)⁻¹ * W z) -
      (kf + kb) * ((↑N)⁻¹ * W z)| ≤ C * δ ^ 3 * Real.exp (-r * z ^ 2)
  rw [hkp_prev, hkp_curr, hkm_next, hkm_curr, hbeta_curr]
  have hs_eq : s = c + δ * z := by simp only [z]; field_simp [hδ_pos.ne']; ring
  have hsplit := athero_fd_algebra kf kb c s z δ (W z) (W (z - δ)) (W (z + δ))
    (deriv W z) (deriv^[2] W z) hstag_eq hs_eq
  rw [← hD_eq, hW_ode z, mul_zero, add_zero] at hsplit; rw [hsplit]
  let Ea := Real.exp (-a * z ^ 2); have hW_cd2 : ContDiff ℝ 2 W := hW_cd.of_le (by norm_num)
  have ht2_pos := NumericalAnalysis.abs_sub_taylor_order_two_le hW_cd
    (fun y hy ↦ (hW_bd z y hy).2.2) zero_le_one (by rwa [abs_of_pos hδ_pos])
  have ht2_neg := NumericalAnalysis.abs_sub_taylor_order_two_le hW_cd
    (fun y hy ↦ (hW_bd z y hy).2.2) zero_le_one (by rwa [abs_neg, abs_of_pos hδ_pos])
  have ht1_pos := NumericalAnalysis.abs_sub_taylor_order_one_le hW_cd2
    (fun y hy ↦ (hW_bd z y hy).2.1) zero_le_one (by rwa [abs_of_pos hδ_pos])
  have ht1_neg := NumericalAnalysis.abs_sub_taylor_order_one_le hW_cd2
    (fun y hy ↦ (hW_bd z y hy).2.1) zero_le_one (by rwa [abs_neg, abs_of_pos hδ_pos])
  simp only [abs_neg, abs_of_pos hδ_pos] at ht2_pos ht2_neg ht1_pos ht1_neg
  have hdw_z : |deriv W z| ≤ M₁ * Ea := (hW_bd z z ⟨by linarith, by linarith⟩).1
  have hδ_sq_le : δ ^ 2 ≤ δ := by nlinarith
  have hdiff_bd : ∀ ε : ℝ, |ε| = δ → |W (z + ε) - (W z + ε * deriv W z)| ≤ M₂ * Ea * ε ^ 2 / 2 →
      |W (z + ε) - W z| ≤ (M₁ + M₂ / 2) * Ea * δ := fun ε hε hrem ↦ by
    have htri : |W (z + ε) - W z| ≤ |W (z + ε) - (W z + ε * deriv W z)| + δ * |deriv W z| := by
      convert abs_add_le (W (z + ε) - (W z + ε * deriv W z)) (ε * deriv W z) using 1
      · congr 1; ring
      · rw [abs_mul, hε]
    have hε2 : ε ^ 2 ≤ δ := by rw [← sq_abs ε, hε]; exact hδ_sq_le
    have h1 : |W (z + ε) - (W z + ε * deriv W z)| ≤ M₂ * Ea * δ / 2 := hrem.trans (by gcongr)
    have h2 : δ * |deriv W z| ≤ δ * (M₁ * Ea) := by gcongr
    linarith
  have hdiff_pos := hdiff_bd δ (abs_of_pos hδ_pos) ht1_pos
  have hdiff_neg : |W (z - δ) - W z| ≤ (M₁ + M₂ / 2) * Ea * δ := by
    rw [sub_eq_add_neg]; exact hdiff_bd (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]) ht1_neg
  have ht1_neg' : |W (z - δ) - (W z + (-δ) * deriv W z)| ≤ M₂ * Ea * δ ^ 2 / 2 := by
    simpa [Ea, sub_eq_add_neg] using ht1_neg
  have ht2_neg' : |W (z - δ) - (W z + (-δ) * deriv W z + (-δ) ^ 2 / 2 * deriv^[2] W z)| ≤
      M₃ * Ea * δ ^ 3 / 6 := by simpa [Ea, sub_eq_add_neg] using ht2_neg
  exact athero_fd_combine hD_pos'.le hkf.le hkb.le ha hr hδ_pos.le hM₁.le hM₂.le hM₃.le
    ht2_pos ht2_neg' ht1_pos ht1_neg' hdiff_pos hdiff_neg

private lemma interior_residual_bound {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) :
    let r : ℝ := atheroInnerScale kf kb ^ 2 / 8
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → let δ : ℝ := Real.sqrt (N : ℝ)⁻¹
      let c : ℝ := atheroStagnation kf kb
      ∀ n : Fin (N + 1), 0 < n.val → n.val < N →
        |NumericalAnalysis.chainAdvDiffOp N (fun m ↦ (N : ℝ) * linearKPlus kf N m.val 0)
            (fun m ↦ (N : ℝ) * linearKMinus kb N m.val 0) (fun m ↦ linearBeta (kf + kb) m.val 0)
            (fun m ↦ (N : ℝ)⁻¹ * atheroCompositeSteady kf kb N (gridCoord N m.val)) n| ≤
          C * δ ^ 3 * Real.exp (-r * ((gridCoord N n.val - c) / δ) ^ 2) := by
  intro r; set α := atheroInnerScale kf kb; have hα_pos : 0 < α := atheroInnerScale_pos hkf hkb
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have hW_cd : ContDiff ℝ 3 (atheroInnerSteady kf kb) :=
    (atheroInnerSteady_solves_ode hkf hkb rfl).1.of_le (by simp)
  have hW_ode : ∀ z : ℝ, (1 / 2) * (kf * (1 - atheroStagnation kf kb) +
      kb * atheroStagnation kf kb) * deriv^[2] (atheroInnerSteady kf kb) z +
      (kf + kb) * z * deriv (atheroInnerSteady kf kb) z = 0 := fun z ↦ by
    simpa [sub_self, zero_mul, add_zero] using
      (atheroInnerSteady_solves_ode hkf hkb rfl).2.1 z
  set a : ℝ := α ^ 2 / 4; have ha_pos : 0 < a := by positivity
  have hr_eq : r = a / 2 := by simp only [r, a, α]; ring
  set K₁ : ℝ := 1 / (2 * kf * √π) * α; set K₂ : ℝ := 1 / (kf * √π) * α ^ 3
  set M₁ : ℝ := K₁ * Real.exp (2 * a); set M₂ : ℝ := K₂ * (1 + (2 * a)⁻¹) * Real.exp (2 * a)
  set M₃ : ℝ := K₂ * (1 + 2 * α ^ 2 * (2 * a)⁻¹) * Real.exp (2 * a)
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  have hbd_deriv : ∀ z₀ y : ℝ, y ∈ Icc (z₀ - 1) (z₀ + 1) →
      |deriv (atheroInnerSteady kf kb) y| ≤ M₁ * Real.exp (-a * z₀ ^ 2) ∧
      |deriv^[2] (atheroInnerSteady kf kb) y| ≤ M₂ * Real.exp (-a * z₀ ^ 2) ∧
      |deriv^[3] (atheroInnerSteady kf kb) y| ≤ M₃ * Real.exp (-a * z₀ ^ 2) := by
    intro z₀ y hy; let E := Real.exp (2 * a) * Real.exp (-a * z₀ ^ 2)
    have hshift : Real.exp (-2 * a * y ^ 2) ≤ E := gaussian_shift_bound ha_pos hy
    have hshift' : Real.exp (-(2 * a) * y ^ 2) ≤ E := by simpa [neg_mul] using hshift
    have hpoly := gaussian_poly_bound (by positivity : 0 < 2 * a) y
    have h4a : -α ^ 2 * y ^ 2 = -4 * a * y ^ 2 := by simp only [a]; ring
    have h4a' : -4 * a * y ^ 2 = -2 * (2 * a) * y ^ 2 := by ring
    have h2a_le : Real.exp (-2 * (2 * a) * y ^ 2) ≤ Real.exp (-2 * a * y ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
    refine ⟨?_, ?_, ?_⟩
    · rw [deriv_atheroInnerSteady kf kb]; dsimp only
      rw [show -(1 / (2 * kf * √π)) * α * Real.exp (-α ^ 2 * y ^ 2) =
          -(K₁ * Real.exp (-2 * (2 * a) * y ^ 2)) by simp only [K₁, h4a, h4a']; ring,
        abs_neg, abs_of_pos (mul_pos hK₁_pos (Real.exp_pos _))]
      exact (mul_le_mul_of_nonneg_left (h2a_le.trans hshift) hK₁_pos.le).trans_eq
        (by simp only [M₁, E]; ring)
    · rw [deriv2_atheroInnerSteady kf kb]; dsimp only
      rw [show (1 / (kf * √π)) * α ^ 3 * y * Real.exp (-α ^ 2 * y ^ 2) =
          K₂ * (y * Real.exp (-4 * a * y ^ 2)) by simp only [K₂, h4a]; ring,
        abs_mul, abs_of_pos hK₂_pos, abs_mul, abs_of_pos (Real.exp_pos _), h4a']
      exact (mul_le_mul_of_nonneg_left (hpoly.1.trans (mul_le_mul_of_nonneg_left hshift'
        (by positivity))) hK₂_pos.le).trans_eq (by simp only [M₂, E]; ring)
    · rw [deriv3_atheroInnerSteady kf kb]; dsimp only
      rw [show (1 / (kf * √π)) * α ^ 3 * (1 - 2 * α ^ 2 * y ^ 2) * Real.exp (-α ^ 2 * y ^ 2) =
          K₂ * ((1 - 2 * α ^ 2 * y ^ 2) * Real.exp (-4 * a * y ^ 2)) by simp only [K₂, h4a]; ring,
        abs_mul, abs_of_pos hK₂_pos, abs_mul, abs_of_pos (Real.exp_pos _), h4a']
      have h12 : |1 - 2 * α ^ 2 * y ^ 2| ≤ 1 + 2 * α ^ 2 * y ^ 2 :=
        (abs_sub _ _).trans_eq (by rw [abs_one, abs_of_nonneg (by positivity)])
      have hstep : |1 - 2 * α ^ 2 * y ^ 2| * Real.exp (-2 * (2 * a) * y ^ 2) ≤
          (1 + 2 * α ^ 2 * (2 * a)⁻¹) * E := by
        calc |1 - 2 * α ^ 2 * y ^ 2| * Real.exp (-2 * (2 * a) * y ^ 2)
            ≤ (1 + 2 * α ^ 2 * y ^ 2) * Real.exp (-2 * (2 * a) * y ^ 2) :=
              mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
          _ = Real.exp (-2 * (2 * a) * y ^ 2) +
                2 * α ^ 2 * (y ^ 2 * Real.exp (-2 * (2 * a) * y ^ 2)) := by ring
          _ ≤ E + 2 * α ^ 2 * ((2 * a)⁻¹ * E) := add_le_add (h2a_le.trans hshift)
              (mul_le_mul_of_nonneg_left (hpoly.2.trans (mul_le_mul_of_nonneg_left hshift'
                (by positivity))) (by positivity))
          _ = (1 + 2 * α ^ 2 * (2 * a)⁻¹) * E := by ring
      exact (mul_le_mul_of_nonneg_left hstep hK₂_pos.le).trans_eq (by simp only [M₃, E]; ring)
  let D : ℝ := (1 / 2) * (kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb)
  have hD_pos : 0 < D := by
    have hstag_eq : kf * (1 - atheroStagnation kf kb) = kb * atheroStagnation kf kb := by
      simp only [atheroStagnation_apply]; field_simp; ring
    have hkc : 0 < kb * atheroStagnation kf kb :=
      mul_pos hkb (atheroStagnation_unique hkf hkb).1.1
    dsimp [D]; linarith
  let C : ℝ := (D / 3) * M₃ + ((kf + kb) / 2) * M₂ * (1 + r⁻¹) + (kf + kb) * (M₁ + M₂ / 2)
  refine ⟨C, by positivity, fun N hN ↦ ?_⟩; intro δ c n hn0 hnN
  simpa only [atheroCompositeSteady_eq_inner hkf hkb hN] using
    chainAdvDiffOp_inner_profile_bound hkf hkb ha_pos hr_eq (by positivity) (by positivity)
      (by positivity) (atheroInnerSteady kf kb) hW_cd hW_ode hbd_deriv hN n hn0 hnN

/-- Quantitative `O(N⁻¹)` `ℓ¹` convergence of `atheroDiscreteSteady N kf kb (kf + kb)` to
`(N : ℝ)⁻¹ * atheroCompositeSteady kf kb N (gridCoord N n.val)` for `kf > 0`, `kb > 0`, `N ≥ 1`. -/
theorem athero_discrete_continuum_l1_convergence {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∑ n : Fin (N + 1),
        |atheroDiscreteSteady N kf kb (kf + kb) n -
          (N : ℝ)⁻¹ * atheroCompositeSteady kf kb N (gridCoord N n.val)| ≤ C / (N : ℝ) := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  set α := atheroInnerScale kf kb; have hα_pos : 0 < α := atheroInnerScale_pos hkf hkb
  set c := atheroStagnation kf kb
  have hc_pos : 0 < c := (atheroStagnation_unique hkf hkb).1.1
  have h1c_pos : 0 < 1 - c := sub_pos.mpr (atheroStagnation_unique hkf hkb).1.2
  set r : ℝ := α ^ 2 / 8; have hr_pos : 0 < r := by positivity
  obtain ⟨C_pt, hC_pt, hint_bd⟩ := interior_residual_bound hkf hkb
  let C₀ : ℝ := 1 / (2 * α ^ 2 * c ^ 2) + (kf + 2 * kb) / (2 * kf)
  let C_N : ℝ := kb / (2 * kf * α ^ 2 * (1 - c) ^ 2) + (2 * kf + kb) / (2 * kf)
  let C_int : ℝ := C_pt * (4 / (1 - Real.exp (-r))); let C : ℝ := (C₀ + C_N + C_int) / (kf + kb)
  have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_pos)
  refine ⟨C, by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : N ≠ 0 := by omega
  have hN_inv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN_pos.ne'
  let kPlus : Fin (N + 1) → ℝ := fun m ↦ (N : ℝ) * linearKPlus kf N m.val 0
  let kMinus : Fin (N + 1) → ℝ := fun m ↦ (N : ℝ) * linearKMinus kb N m.val 0
  let beta : Fin (N + 1) → ℝ := fun m ↦ linearBeta (kf + kb) m.val 0
  let src : Fin (N + 1) → ℝ := fun n ↦ if n.val = 0 then (1 / 2 : ℝ) else 0
  let U : ℝ → ℝ := atheroCompositeSteady kf kb N
  let w : Fin (N + 1) → ℝ := fun n ↦ (N : ℝ)⁻¹ * U (gridCoord N n.val)
  have hspec' : ∀ n : Fin (N + 1), NumericalAnalysis.chainAdvDiffOp N kPlus kMinus
      (fun _ ↦ kf + kb) (atheroDiscreteSteady N kf kb (kf + kb)) n + src n = 0 := by
    simpa only [kPlus, kMinus, linearBeta_apply, src] using
      atheroDiscreteSteady_spec N hkf.le hkb.le hsum
  have hres_stab : (kf + kb) * ∑ n : Fin (N + 1), |atheroDiscreteSteady N kf kb (kf + kb) n - w n| ≤
      ∑ n : Fin (N + 1), |NumericalAnalysis.chainAdvDiffOp N kPlus kMinus beta w n + src n| := by
    simpa only [beta, linearBeta_apply] using NumericalAnalysis.sum_abs_sub_le_of_chainAdvDiffOp_res
      (athero_chain_nonneg_kPlus hkf.le) (athero_chain_nonneg_kMinus hkb.le) hsum
      (fun _ ↦ le_rfl) hspec' w
  let res : Fin (N + 1) → ℝ :=
    fun n ↦ NumericalAnalysis.chainAdvDiffOp N kPlus kMinus beta w n + src n
  have hU_nonneg : ∀ s : ℝ, 0 ≤ U s := fun s ↦ by
    dsimp [U]; rw [atheroCompositeSteady_apply]
    exact mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le
  have hU_le : ∀ s : ℝ, U s ≤ 1 / (2 * kf) := fun s ↦ by
    dsimp [U]; rw [atheroCompositeSteady_apply]
    exact (mul_lt_mul_of_pos_left (TauCeti.Real.erfc_lt_two _) (by positivity)).le.trans_eq
      (by ring)
  have hrem_bd : ∀ a Ua Ub : ℝ,
      0 ≤ a → 0 ≤ Ua → Ua ≤ 1 / (2 * kf) → 0 ≤ Ub → Ub ≤ 1 / (2 * kf) →
      |(a * Ua - (kf + kb) * Ub) * (N : ℝ)⁻¹| ≤ ((a + kf + kb) / (2 * kf)) / (N : ℝ) :=
    fun a Ua Ub ha hUa0 hUa1 hUb0 hUb1 ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos), ← div_eq_mul_inv]; gcongr
      calc |a * Ua - (kf + kb) * Ub| ≤ |a * Ua| + |(kf + kb) * Ub| := abs_sub _ _
        _ = a * Ua + (kf + kb) * Ub := by
            rw [abs_of_nonneg (mul_nonneg ha hUa0), abs_of_nonneg (mul_nonneg hsum.le hUb0)]
        _ ≤ a * (1 / (2 * kf)) + (kf + kb) * (1 / (2 * kf)) := by gcongr
        _ = (a + kf + kb) / (2 * kf) := by ring
  let sN : ℝ := Real.sqrt (N : ℝ); have herfc_tail : ∀ d : ℝ, 0 < d →
      (1 / 4) * TauCeti.Real.erfc (d * α * sN) ≤ (1 / (2 * d ^ 2 * α ^ 2)) / (N : ℝ) :=
    fun d hd ↦ by
      have herfc := erfc_le_two_div_sq (mul_pos (mul_pos hd hα_pos) (Real.sqrt_pos.mpr hN_pos))
      rw [show (d * α * sN) ^ 2 = d ^ 2 * α ^ 2 * (N : ℝ) by
        rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]] at herfc
      calc (1 / 4) * TauCeti.Real.erfc (d * α * sN)
          ≤ (1 / 4) * (2 / (d ^ 2 * α ^ 2 * (N : ℝ))) := by gcongr
        _ = (1 / (2 * d ^ 2 * α ^ 2)) / (N : ℝ) := by ring
  have hscale_arg : ∀ s : ℝ, (s - atheroStagnation kf kb) / Real.sqrt (N : ℝ)⁻¹ *
      Real.sqrt ((kf + kb) / (kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb)) =
      (s - c) * α * sN := fun s ↦ by
    simp only [c, α, sN, atheroInnerScale_def, Real.sqrt_inv, div_inv_eq_mul]; ring
  have hres0 : |res 0| ≤ C₀ / (N : ℝ) := by
    simp only [res, src, Fin.val_zero, ↓reduceIte]
    rw [NumericalAnalysis.chainAdvDiffOp_zero hN]
    simp only [kPlus, kMinus, beta, w, linearKPlus_apply, linearKMinus_apply, linearBeta_apply,
      Fin.val_zero, Nat.cast_zero, zero_div, sub_zero, mul_one, Nat.cast_one, gridCoord_zero]
    set U₀ := U 0; set U₁ := U (gridCoord N 1); have hsplit0 : -(N : ℝ) * kf * ((N : ℝ)⁻¹ * U₀) +
        (N : ℝ) * (kb * (1 / (N : ℝ))) * ((N : ℝ)⁻¹ * U₁) - (kf + kb) * ((N : ℝ)⁻¹ * U₀) +
        1 / 2 = (1 / 2 - kf * U₀) + (kb * U₁ - (kf + kb) * U₀) * (N : ℝ)⁻¹ := by
      have h1 : (N : ℝ) * (kb * (1 / (N : ℝ))) = kb := by field_simp [hN_pos.ne']
      rw [h1]; linear_combination -(kf * U₀) * hN_inv
    rw [show |-(↑N * kf * ((↑N)⁻¹ * U₀)) + ↑N * (kb * (1 / ↑N)) * ((↑N)⁻¹ * U₁) -
        (kf + kb) * ((↑N)⁻¹ * U₀) + 1 / 2| =
        |(1 / 2 - kf * U₀) + (kb * U₁ - (kf + kb) * U₀) * (N : ℝ)⁻¹| by
      congr 1; rw [show -(↑N * kf * ((↑N)⁻¹ * U₀)) = -↑N * kf * ((↑N)⁻¹ * U₀) by ring, hsplit0]]
    have hU₀_eq : 1 / 2 - kf * U₀ = (1 / 4) * TauCeti.Real.erfc (c * α * sN) := by
      have hcomp := (atheroCompositeSteady_eq_inner hkf hkb hN 0).symm
      rw [atheroInnerSteady_apply, hscale_arg 0,
        show (0 - c) * α * sN = -(c * α * sN) by ring, TauCeti.Real.erfc_neg] at hcomp
      change U₀ = (1 / (4 * kf)) * (2 - TauCeti.Real.erfc (c * α * sN)) at hcomp
      rw [hcomp]; field_simp [hkf.ne']; ring
    have hp1 : |1 / 2 - kf * U₀| ≤ (1 / (2 * α ^ 2 * c ^ 2)) / (N : ℝ) := by
      rw [hU₀_eq, abs_of_nonneg (mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le)]
      exact (herfc_tail c hc_pos).trans_eq (by ring)
    have hp2 : |(kb * U₁ - (kf + kb) * U₀) * (N : ℝ)⁻¹| ≤
        ((kf + 2 * kb) / (2 * kf)) / (N : ℝ) :=
      (hrem_bd kb U₁ U₀ hkb.le (hU_nonneg _) (hU_le _) (hU_nonneg _) (hU_le _)).trans_eq (by ring)
    calc |(1 / 2 - kf * U₀) + (kb * U₁ - (kf + kb) * U₀) * (N : ℝ)⁻¹|
        ≤ |1 / 2 - kf * U₀| + |(kb * U₁ - (kf + kb) * U₀) * (N : ℝ)⁻¹| := abs_add_le _ _
      _ ≤ (1 / (2 * α ^ 2 * c ^ 2)) / (N : ℝ) + ((kf + 2 * kb) / (2 * kf)) / (N : ℝ) :=
          add_le_add hp1 hp2
      _ = C₀ / (N : ℝ) := by simp only [C₀]; ring
  have hresN : |res (Fin.last N)| ≤ C_N / (N : ℝ) := by
    have hlast_ne : (Fin.last N).val ≠ 0 := by simp; omega
    simp only [res, src, ite_eq_right hlast_ne, add_zero]
    rw [NumericalAnalysis.chainAdvDiffOp_last hN]
    simp only [kPlus, kMinus, beta, w, linearKPlus_apply, linearKMinus_apply, linearBeta_apply,
      Fin.val_last, div_self hN_pos.ne', gridCoord_self hN_ne]
    set U_prev := U (gridCoord N (N - 1)); set U_N := U 1
    have hkp_prev : (N : ℝ) * (kf * (1 - ((N - 1 : ℕ) : ℝ) / (N : ℝ))) = kf := by
      rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hN_pos.ne']; ring
    rw [hkp_prev]
    have hsplitN : kf * ((N : ℝ)⁻¹ * U_prev) - (N : ℝ) * (kb * 1) * ((N : ℝ)⁻¹ * U_N) -
        (kf + kb) * ((N : ℝ)⁻¹ * U_N) =
        (-kb * U_N) + (kf * U_prev - (kf + kb) * U_N) * (N : ℝ)⁻¹ := by
      linear_combination -(kb * U_N) * hN_inv
    rw [hsplitN]
    have hU_N_eq : U_N = (1 / (4 * kf)) * TauCeti.Real.erfc ((1 - c) * α * sN) := by
      have hcomp := (atheroCompositeSteady_eq_inner hkf hkb hN 1).symm
      rw [atheroInnerSteady_apply, hscale_arg 1] at hcomp; exact hcomp
    have hp1 : |-kb * U_N| ≤ (kb / (2 * kf * α ^ 2 * (1 - c) ^ 2)) / (N : ℝ) := by
      rw [show -kb * U_N = -(kb * U_N) by ring, abs_neg, abs_mul, abs_of_pos hkb, hU_N_eq,
        abs_of_nonneg (mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le)]
      calc kb * ((1 / (4 * kf)) * TauCeti.Real.erfc ((1 - c) * α * sN))
          = (kb / kf) * ((1 / 4) * TauCeti.Real.erfc ((1 - c) * α * sN)) := by ring
        _ ≤ (kb / kf) * ((1 / (2 * (1 - c) ^ 2 * α ^ 2)) / (N : ℝ)) := by
            gcongr; exact herfc_tail (1 - c) h1c_pos
        _ = (kb / (2 * kf * α ^ 2 * (1 - c) ^ 2)) / (N : ℝ) := by
            field_simp [hkf.ne', hα_pos.ne', h1c_pos.ne', hN_pos.ne']
    have hp2 : |(kf * U_prev - (kf + kb) * U_N) * (N : ℝ)⁻¹| ≤
        ((2 * kf + kb) / (2 * kf)) / (N : ℝ) :=
      (hrem_bd kf U_prev U_N hkf.le (hU_nonneg _) (hU_le _) (hU_nonneg _) (hU_le _)).trans_eq
        (by ring)
    calc |(-kb * U_N) + (kf * U_prev - (kf + kb) * U_N) * (N : ℝ)⁻¹|
        ≤ |-kb * U_N| + |(kf * U_prev - (kf + kb) * U_N) * (N : ℝ)⁻¹| := abs_add_le _ _
      _ ≤ (kb / (2 * kf * α ^ 2 * (1 - c) ^ 2)) / (N : ℝ) +
            ((2 * kf + kb) / (2 * kf)) / (N : ℝ) :=
          add_le_add hp1 hp2
      _ = C_N / (N : ℝ) := by simp only [C_N]; ring
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
  let N' : ℝ := ((M + 1 : ℕ) : ℝ); have hsum_split : ∑ n : Fin (M + 2), |res n| =
      |res 0| + (∑ m : Fin M, |res ⟨m.val + 1, by omega⟩|) + |res (Fin.last (M + 1))| := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hsucc : (Fin.last M).succ = Fin.last (M + 1) := rfl; rw [hsucc, ← add_assoc]; congr 1
  have hint_sum : (∑ m : Fin M, |res ⟨m.val + 1, by omega⟩|) ≤ C_int / N' := by
    let δ : ℝ := Real.sqrt N'⁻¹
    let z : Fin (M + 2) → ℝ := fun n ↦ (gridCoord (M + 1) n.val - c) / δ
    have hpt : ∀ m : Fin M, |res ⟨m.val + 1, by omega⟩| ≤
        (C_pt * δ ^ 2) * (δ * Real.exp (-r * z ⟨m.val + 1, by omega⟩ ^ 2)) := fun m ↦ by
      let n : Fin (M + 2) := ⟨m.val + 1, by omega⟩; have hsrc0 : src n = 0 := by simp [src, n]
      have hbd := hint_bd (M + 1) (by omega) n (by simp [n]) (by simp [n, m.isLt])
      change |NumericalAnalysis.chainAdvDiffOp (M + 1) kPlus kMinus beta w n + src n| ≤ _
      rw [hsrc0, add_zero]; exact hbd.trans_eq (by simp only [δ, z, r, c, α, N', n]; ring)
    have hsub_univ : (∑ m : Fin M, δ * Real.exp (-r * z ⟨m.val + 1, by omega⟩ ^ 2)) ≤
        ∑ n : Fin (M + 2), δ * Real.exp (-r * z n ^ 2) := by
      let f : Fin M → Fin (M + 2) := fun m ↦ ⟨m.val + 1, by omega⟩
      have hinj : Function.Injective f := fun m₁ m₂ h ↦ Fin.ext (Nat.succ.inj (Fin.ext_iff.mp h))
      rw [show (∑ m : Fin M, δ * Real.exp (-r * z (f m) ^ 2)) =
          ∑ n ∈ Finset.univ.map ⟨f, hinj⟩, δ * Real.exp (-r * z n ^ 2) by rw [Finset.sum_map]; rfl]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    have hδ_sq : δ ^ 2 = N'⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc (∑ m : Fin M, |res ⟨m.val + 1, by omega⟩|)
        ≤ (C_pt * δ ^ 2) * (∑ m : Fin M, δ * Real.exp (-r * z ⟨m.val + 1, by omega⟩ ^ 2)) :=
          (Finset.sum_le_sum fun m _ ↦ hpt m).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ (C_pt * δ ^ 2) * (4 / (1 - Real.exp (-r))) := by
          gcongr; exact hsub_univ.trans (sum_grid_gaussian_le (by omega : 1 ≤ M + 1) hr_pos c)
      _ = C_int / N' := by rw [hδ_sq]; simp only [C_int]; ring
  have hres_total : ∑ n : Fin (M + 2), |res n| ≤ (C₀ + C_N + C_int) / N' := by
    rw [hsum_split]
    calc |res 0| + (∑ m : Fin M, |res ⟨m.val + 1, by omega⟩|) + |res (Fin.last (M + 1))|
        ≤ C₀ / N' + C_int / N' + C_N / N' := by gcongr
      _ = (C₀ + C_N + C_int) / N' := by ring
  calc ∑ n : Fin (M + 2), |atheroDiscreteSteady (M + 1) kf kb (kf + kb) n -
          N'⁻¹ * atheroCompositeSteady kf kb (M + 1) (gridCoord (M + 1) n.val)|
      ≤ (∑ n : Fin (M + 2), |res n|) / (kf + kb) := (le_div_iff₀' hsum).mpr hres_stab
    _ ≤ ((C₀ + C_N + C_int) / N') / (kf + kb) := by gcongr
    _ = C / N' := by simp only [C]; ring

/-- Rescaled `O(N⁻¹)` `ℓ¹` comparison between `(N : ℝ) * atheroDiscreteSteady N kf kb (kf + kb) n`
(`ε⁻¹ u_n`) and `atheroCompositeSteady kf kb N (gridCoord N n.val)` (`u^*(s_n)`) corresponding to
`\label{fig:discrete vs continuum}`. -/
theorem athero_rescaled_discrete_continuum_l1_convergence {kf kb : ℝ}
    (hkf : 0 < kf) (hkb : 0 < kb) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ * ∑ n : Fin (N + 1),
        |(N : ℝ) * atheroDiscreteSteady N kf kb (kf + kb) n -
          atheroCompositeSteady kf kb N (gridCoord N n.val)| ≤ C / (N : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := athero_discrete_continuum_l1_convergence hkf hkb
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ n : Fin (N + 1),
      |(N : ℝ) * atheroDiscreteSteady N kf kb (kf + kb) n -
        atheroCompositeSteady kf kb N (gridCoord N n.val)| =
      (N : ℝ) * |atheroDiscreteSteady N kf kb (kf + kb) n -
        (N : ℝ)⁻¹ * atheroCompositeSteady kf kb N (gridCoord N n.val)| := fun n ↦ by
    have hmul : (N : ℝ) * atheroDiscreteSteady N kf kb (kf + kb) n -
        atheroCompositeSteady kf kb N (gridCoord N n.val) =
        (N : ℝ) * (atheroDiscreteSteady N kf kb (kf + kb) n -
          (N : ℝ)⁻¹ * atheroCompositeSteady kf kb N (gridCoord N n.val)) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
    rw [hmul, abs_mul, abs_of_pos hN_pos]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  exact hC N hN

/-- Convergence to `0` of the `ℓ¹` discrepancy between `atheroDiscreteSteady N kf kb (kf + kb)`
and `(N : ℝ)⁻¹ * atheroCompositeSteady kf kb N (gridCoord N n.val)` as `N → ∞`. -/
theorem tendsto_athero_discrete_continuum_l1 {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) : Tendsto
      (fun N : ℕ ↦ ∑ n : Fin (N + 1), |atheroDiscreteSteady N kf kb (kf + kb) n -
          (N : ℝ)⁻¹ * atheroCompositeSteady kf kb N (gridCoord N n.val)|)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := athero_discrete_continuum_l1_convergence hkf hkb
  have hbound : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun n _ ↦ abs_nonneg _)
    (eventually_atTop.mpr ⟨1, hC⟩) hbound

/-- Concrete non-vacuous specialization to the paper's benchmark parameters `kf = 1`, `kb = 1 / 2`,
`γ = kf + kb = 3 / 2` (`\label{fig:discrete vs continuum}`), jointly verifying exact discrete mass
`1 / 3`, smooth steady-state inner Fokker–Planck profile, and `O(N⁻¹)` `ℓ¹` continuum
convergence. -/
theorem athero_benchmark_steady_convergence_witness :
    (∀ N : ℕ, ∑ n : Fin (N + 1), atheroDiscreteSteady N 1 (1 / 2) (3 / 2) n = 1 / 3) ∧
    ContDiff ℝ ∞ (atheroInnerSteady 1 (1 / 2)) ∧
    Tendsto
      (fun N : ℕ ↦ ∑ n : Fin (N + 1), |atheroDiscreteSteady N 1 (1 / 2) (1 + 1 / 2) n -
          (N : ℝ)⁻¹ * atheroCompositeSteady 1 (1 / 2) N (gridCoord N n.val)|)
      atTop (𝓝 0) := by
  refine ⟨fun N ↦ ?_, (atheroInnerSteady_solves_ode one_pos (by norm_num) rfl).1,
    by simpa only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
      tendsto_athero_discrete_continuum_l1 (kf := 1) (kb := 1 / 2) one_pos (by norm_num)⟩
  have hm := (atheroDiscreteSteady_eq_steady N (kf := (1 : ℝ)) (kb := (1 / 2 : ℝ))
    (γ := (3 / 2 : ℝ)) zero_le_one (by norm_num) (by norm_num)).2.2
  norm_num at hm
  exact hm

end L1Convergence

end

end Papers.arxiv_2603_15217
