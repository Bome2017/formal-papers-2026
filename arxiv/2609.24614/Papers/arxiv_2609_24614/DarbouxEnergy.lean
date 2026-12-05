module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.DarbouxIdentity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted $L^2$ Darboux-Energy Uniqueness on the Upper Half-Plane

This module completes the weighted $L^2$ Darboux-energy uniqueness proof from Section 3.2
(`\label{lem:halfplane-unique}`) of Guangfu Cao, Li He, and Shuqing Zhang, *Compactness of
Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`):

1. **Strong $C^2$ regularity and uniform norm bounds**: first and second $r$- and $t$-derivatives
   of $U(t, r) \in X$ (`hasDerivAt_avgU_r`, `hasDerivAt_avgUt_r`, `hasDerivAt_avgUr_r`,
   `hasDerivAt_avgU_t`, `hasDerivAt_avgUt_t`, `hasDerivAt_avgUr_t`), continuity in $r$, and
   uniform bounds `avg_norms_uniform_bound` and `avg_first_order_bound`.
2. **Weighted $r^3$ energy inequality**: integration by parts in $r \in [\alpha, qt]$
   (`darbouxEnergy_ibp`), moving-boundary dissipation (`darbouxEnergy_bnd_nonpos`),
   Leibniz differentiation of $E_\alpha(t)$ (`hasDerivAt_darbouxEnergy_alpha`), and
   `abstract_energy_deriv_bound` with $C_0 = 1 + \|B\|$.
3. **Grönwall decay and uniqueness (`eq_zero_of_smooth_halfPlane_disk_avg_eq_zero`)**:
   $E(t) \le C'(t^4 + t^2) \to 0$ as $t \to 0^+$ implies $E(T) = 0$ (`darboux_energy_vanishes`)
   and $G(x, T) = 0$ on $\mathbb{H}$.

## Source correspondence

* `arXiv:2609.24614`:
  - Section 3.2 (`\label{lem:halfplane-unique}`, `\label{eq:single-energy}`,
    `\label{eq:single-gronwall}`): `eq_zero_of_smooth_halfPlane_disk_avg_eq_zero`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate SchwartzMap Interval

namespace Papers.arxiv_2609_24614

/-! ### 5. Weighted Energy Inequality, Grönwall Bound, and Uniqueness -/

section DarbouxUniqueness

private lemma hasDerivAt_avgU_r {G : ℝ × ℝ → ℂ} {C q t r₀ : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₀q : r₀ ≤ q * t) (hbounds : HalfPlaneBounds G C) :
    HasDerivAt (fun r ↦ avgU G t r) (avgUr G t r₀) r₀ := by
  rcases exists_box_bound_r hC hG hq0 hq1 ht hr₀ hr₀q hbounds with ⟨δ, hδ, M, hM0, hbox, hM⟩
  have hd := hasDerivAt_weightedDiskAvg_r (w := fun _ ↦ (1 : ℂ)) continuous_const hG hδ hM0 hbox
    fun τ hτ x ab hab ↦ ⟨(hM τ hτ x ab hab).1, (hM τ hτ x ab hab).2.1, (hM τ hτ x ab hab).2.2.1⟩
  rwa [show (fun ab : ℝ × ℝ ↦ (1 : ℂ) * (ab.1 : ℂ)) = fun ab ↦ (ab.1 : ℂ) by ext; simp,
    show (fun ab : ℝ × ℝ ↦ (1 : ℂ) * (ab.2 : ℂ)) = fun ab ↦ (ab.2 : ℂ) by ext; simp] at hd

private lemma hasDerivAt_avgUt_r {G : ℝ × ℝ → ℂ} {C q t r₀ : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₀q : r₀ ≤ q * t) (hbounds : HalfPlaneBounds G C) :
    HasDerivAt (fun r ↦ avgUt G t r) (avgUrt G t r₀) r₀ := by
  rcases exists_box_bound_r hC hG hq0 hq1 ht hr₀ hr₀q hbounds with ⟨δ, hδ, M, hM0, hbox, hM⟩
  have hd := hasDerivAt_weightedDiskAvg_r (w := fun _ ↦ (1 : ℂ)) continuous_const
    (contDiffOn_partialT hG) hδ hM0 hbox fun τ hτ x ab hab ↦
      ⟨(hM τ hτ x ab hab).2.2.1, (hM τ hτ x ab hab).2.2.2.2.2.1,
        (hM τ hτ x ab hab).2.2.2.2.2.2⟩
  rw [show (fun ab : ℝ × ℝ ↦ (1 : ℂ) * (ab.1 : ℂ)) = fun ab ↦ (ab.1 : ℂ) by ext; simp,
    show (fun ab : ℝ × ℝ ↦ (1 : ℂ) * (ab.2 : ℂ)) = fun ab ↦ (ab.2 : ℂ) by ext; simp] at hd
  have hr₀_abs : |r₀| < t := by rw [abs_of_pos hr₀]; nlinarith
  have hcomm_w :
      weightedDiskAvgWeighted (fun ab : ℝ × ℝ ↦ (ab.1 : ℂ)) (partialX (partialT G)) t r₀ =
      weightedDiskAvgWeighted (fun ab : ℝ × ℝ ↦ (ab.1 : ℂ)) (partialT (partialX G)) t r₀ :=
    weightedDiskAvgWeighted_congr fun x ab hab ↦ by
      rw [partialT_partialX_eq hG (shift_mem_upperHalfPlane_of_closedUnitDisk (x := x) hr₀_abs
        (unitOpenDisk_subset_closedUnitDisk hab))]
  rwa [hcomm_w] at hd

private lemma hasDerivAt_avgUr_r {G : ℝ × ℝ → ℂ} {C q t r₀ : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₀q : r₀ ≤ q * t) (hbounds : HalfPlaneBounds G C) :
    HasDerivAt (fun r ↦ avgUr G t r) (avgUrr G t r₀) r₀ := by
  rcases exists_box_bound_r hC hG hq0 hq1 ht hr₀ hr₀q hbounds with ⟨δ, hδ, M, hM0, hbox, hM_all⟩
  have hd1 := hasDerivAt_weightedDiskAvg_r (w := fun ab : ℝ × ℝ ↦ (ab.1 : ℂ)) (by fun_prop)
    (contDiffOn_partialX hG) hδ hM0 hbox
    fun τ hτ x ab hab ↦ ⟨(hM_all τ hτ x ab hab).2.1, (hM_all τ hτ x ab hab).2.2.2.1,
      (hM_all τ hτ x ab hab).2.2.2.2.1⟩
  have hd2 := hasDerivAt_weightedDiskAvg_r (w := fun ab : ℝ × ℝ ↦ (ab.2 : ℂ)) (by fun_prop)
    (contDiffOn_partialT hG) hδ hM0 hbox
    fun τ hτ x ab hab ↦ ⟨(hM_all τ hτ x ab hab).2.2.1, (hM_all τ hτ x ab hab).2.2.2.2.2.1,
      (hM_all τ hτ x ab hab).2.2.2.2.2.2⟩
  have hr₀_abs : |r₀| < t := by rw [abs_of_pos hr₀]; nlinarith
  have hsh0 := fun (x : ℝ) (ab : ℝ × ℝ) (hab : ab ∈ unitOpenDisk) ↦
    hbounds_shifted hC hq0 hq1 ht (by rw [abs_of_pos hr₀]; exact hr₀q) hbounds (x := x) hab
  have hmid : weightedDiskAvgWeighted (fun ab : ℝ × ℝ ↦ (ab.1 : ℂ) * (ab.2 : ℂ))
        (partialT (partialX G)) t r₀ +
      weightedDiskAvgWeighted (fun ab : ℝ × ℝ ↦ (ab.2 : ℂ) * (ab.1 : ℂ))
        (partialX (partialT G)) t r₀ =
      weightedDiskAvgWeighted (fun ab : ℝ × ℝ ↦ (2 * ab.1 * ab.2 : ℂ))
        (partialT (partialX G)) t r₀ := by
    have hswap : weightedDiskAvgWeighted (fun ab : ℝ × ℝ ↦ (ab.2 : ℂ) * (ab.1 : ℂ))
        (partialX (partialT G)) t r₀ =
        weightedDiskAvgWeighted (fun ab : ℝ × ℝ ↦ (ab.2 : ℂ) * (ab.1 : ℂ))
        (partialT (partialX G)) t r₀ :=
      weightedDiskAvgWeighted_congr fun x ab hab ↦ by
        rw [partialT_partialX_eq hG (shift_mem_upperHalfPlane_of_closedUnitDisk (x := x) hr₀_abs
          (unitOpenDisk_subset_closedUnitDisk hab))]
    rw [hswap]
    have hm1 := weightedDiskAvgWeighted_memLp (w := fun ab : ℝ × ℝ ↦ (ab.1 : ℂ) * (ab.2 : ℂ))
      (by fun_prop) (contDiffOn_partialT (contDiffOn_partialX hG)).continuousOn hr₀_abs
      fun x ab hab ↦ (hsh0 x ab hab).2.2.2.2.1
    have hm2 := weightedDiskAvgWeighted_memLp (w := fun ab : ℝ × ℝ ↦ (ab.2 : ℂ) * (ab.1 : ℂ))
      (by fun_prop) (contDiffOn_partialT (contDiffOn_partialX hG)).continuousOn hr₀_abs
      fun x ab hab ↦ (hsh0 x ab hab).2.2.2.2.1
    have hm3 := weightedDiskAvgWeighted_memLp (w := fun ab : ℝ × ℝ ↦ (2 * ab.1 * ab.2 : ℂ))
      (by fun_prop) (contDiffOn_partialT (contDiffOn_partialX hG)).continuousOn hr₀_abs
      fun x ab hab ↦ (hsh0 x ab hab).2.2.2.2.1
    rw [weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (toWeightedLineL2 _) (toWeightedLineL2 _),
      toWeightedLineL2_coeFn_ae hm1, toWeightedLineL2_coeFn_ae hm2,
      toWeightedLineL2_coeFn_ae hm3] with x ha h1 h2 h3
    rw [ha, Pi.add_apply, h1, h2, h3]; simp only [weightedDiskAvgFun_apply]
    rw [← mul_add, ← integral_add
      (integrableOn_weightedDiskAvgFun (by fun_prop)
        (contDiffOn_partialT (contDiffOn_partialX hG)).continuousOn hr₀_abs x)
      (integrableOn_weightedDiskAvgFun (by fun_prop)
        (contDiffOn_partialT (contDiffOn_partialX hG)).continuousOn hr₀_abs x)]
    congr 1; refine setIntegral_congr_fun measurableSet_unitOpenDisk fun ab _ ↦ ?_; ring
  have hd := hd1.add hd2
  have heq_d : (weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ) * (ab.1 : ℂ)) (partialX (partialX G))
        t r₀ +
      weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ) * (ab.2 : ℂ)) (partialT (partialX G)) t r₀) +
      (weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ) * (ab.1 : ℂ)) (partialX (partialT G)) t r₀ +
      weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ) * (ab.2 : ℂ)) (partialT (partialT G)) t r₀) =
      avgUrr G t r₀ := by
    rw [show (fun ab : ℝ × ℝ ↦ (ab.1 : ℂ) * (ab.1 : ℂ)) = fun ab ↦ (ab.1 ^ 2 : ℂ) by ext; ring,
      show (fun ab : ℝ × ℝ ↦ (ab.2 : ℂ) * (ab.2 : ℂ)) = fun ab ↦ (ab.2 ^ 2 : ℂ) by ext; ring]
    rw [avgUrr_apply, ← hmid]; abel
  rwa [heq_d] at hd

private lemma exists_box_bound_t {G : ℝ × ℝ → ℂ} {C q t₀ r : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (ht₀ : 0 < t₀) (hr : 0 < r) (hrq : r < q * t₀) (hbounds : HalfPlaneBounds G C) :
    ∃ δ > 0, ∃ M ≥ 0, (∀ τ ∈ Icc (-δ) δ, 0 < t₀ + τ ∧ r ≤ q * (t₀ + τ) ∧ |r| < t₀ + τ) ∧
      ∀ τ ∈ Icc (-δ) δ, ∀ (x : ℝ) (ab : ℝ × ℝ), ab ∈ unitOpenDisk →
        ‖G (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialX G (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialT G (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialX (partialX G) (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialT (partialX G) (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialX (partialT G) (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2) ∧
        ‖partialT (partialT G) (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2) := by
  let δ : ℝ := min (t₀ / 2) ((q * t₀ - r) / (2 * q))
  let M : ℝ := max C (max (2 * C * (1 - q)⁻¹ * (1 + 3 * t₀ / 2) * (t₀ / 2)⁻¹)
    (2 * C * (1 - q)⁻¹ ^ 2 * (1 + (3 * t₀ / 2) ^ 2) * ((t₀ / 2) ^ 2)⁻¹))
  have hbox : ∀ τ ∈ Icc (-δ) δ, 0 < t₀ + τ ∧ r ≤ q * (t₀ + τ) ∧ |r| < t₀ + τ := fun τ hτ ↦ by
    have : -δ ≤ τ := hτ.1; have : δ ≤ t₀ / 2 := min_le_left _ _
    have h3 : 2 * q * δ ≤ q * t₀ - r := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    refine ⟨by linarith, by nlinarith, by rw [abs_of_pos hr]; nlinarith⟩
  refine ⟨δ, lt_min (half_pos ht₀) (div_pos (by linarith) (by positivity)), M,
    le_trans hC.le (le_max_left _ _), hbox, fun τ hτ x ab hab ↦ ?_⟩
  rcases hbox τ hτ with ⟨htτ, hqτ, _⟩
  have ht_lo : t₀ / 2 ≤ t₀ + τ := by
    have : -δ ≤ τ := hτ.1; have : δ ≤ t₀ / 2 := min_le_left _ _; linarith
  have ht_hi : t₀ + τ ≤ 3 * t₀ / 2 := by
    have : τ ≤ δ := hτ.2; have : δ ≤ t₀ / 2 := min_le_left _ _; linarith
  exact hbounds_shifted_seven hG hC hq0 hq1 htτ (by rw [abs_of_pos hr]; exact hqτ)
    (le_max_left _ _)
    ((mul_le_mul (by gcongr) ((inv_le_inv₀ htτ (by positivity)).mpr ht_lo)
      (inv_nonneg.mpr htτ.le) (by positivity)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((mul_le_mul (by gcongr) ((inv_le_inv₀ (sq_pos_of_pos htτ) (by positivity)).mpr
      (pow_le_pow_left₀ (by positivity) ht_lo 2)) (inv_nonneg.mpr (sq_nonneg _))
      (by positivity)).trans ((le_max_right _ _).trans (le_max_right _ _))) hbounds hab

private lemma hasDerivAt_avgU_t {G : ℝ × ℝ → ℂ} {C q t₀ r : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (ht₀ : 0 < t₀) (hr : 0 < r) (hrq : r < q * t₀) (hbounds : HalfPlaneBounds G C) :
    HasDerivAt (fun t ↦ avgU G t r) (avgUt G t₀ r) t₀ := by
  rcases exists_box_bound_t hC hG hq0 hq1 ht₀ hr hrq hbounds with ⟨δ, hδ, M, hM0, hbox, hM⟩
  exact hasDerivAt_weightedDiskAvg_t continuous_const hG hδ hM0 (fun τ hτ ↦ (hbox τ hτ).2.2)
    fun τ hτ x ab hab ↦ ⟨(hM τ hτ x ab hab).1, (hM τ hτ x ab hab).2.1, (hM τ hτ x ab hab).2.2.1⟩

private lemma hasDerivAt_avgUt_t {G : ℝ × ℝ → ℂ} {C q t₀ r : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (ht₀ : 0 < t₀) (hr : 0 < r) (hrq : r < q * t₀) (hbounds : HalfPlaneBounds G C) :
    HasDerivAt (fun t ↦ avgUt G t r) (avgUtt G t₀ r) t₀ := by
  rcases exists_box_bound_t hC hG hq0 hq1 ht₀ hr hrq hbounds with ⟨δ, hδ, M, hM0, hbox, hM⟩
  exact hasDerivAt_weightedDiskAvg_t continuous_const (contDiffOn_partialT hG) hδ hM0
    (fun τ hτ ↦ (hbox τ hτ).2.2) fun τ hτ x ab hab ↦
      ⟨(hM τ hτ x ab hab).2.2.1, (hM τ hτ x ab hab).2.2.2.2.2.1,
        (hM τ hτ x ab hab).2.2.2.2.2.2⟩

private lemma hasDerivAt_avgUr_t {G : ℝ × ℝ → ℂ} {C q t₀ r : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (ht₀ : 0 < t₀) (hr : 0 < r) (hrq : r < q * t₀) (hbounds : HalfPlaneBounds G C) :
    HasDerivAt (fun t ↦ avgUr G t r) (avgUrt G t₀ r) t₀ := by
  rcases exists_box_bound_t hC hG hq0 hq1 ht₀ hr hrq hbounds with ⟨δ, hδ, M, hM0, hbox, hM⟩
  exact (hasDerivAt_weightedDiskAvg_t (w := fun ab : ℝ × ℝ ↦ (ab.1 : ℂ)) (by fun_prop)
      (contDiffOn_partialX hG) hδ hM0 (fun τ hτ ↦ (hbox τ hτ).2.2)
      fun τ hτ x ab hab ↦ ⟨(hM τ hτ x ab hab).2.1, (hM τ hτ x ab hab).2.2.2.1,
        (hM τ hτ x ab hab).2.2.2.2.1⟩).add
    (hasDerivAt_weightedDiskAvg_t (w := fun ab : ℝ × ℝ ↦ (ab.2 : ℂ)) (by fun_prop)
      (contDiffOn_partialT hG) hδ hM0 (fun τ hτ ↦ (hbox τ hτ).2.2)
      fun τ hτ x ab hab ↦ ⟨(hM τ hτ x ab hab).2.2.1, (hM τ hτ x ab hab).2.2.2.2.2.1,
        (hM τ hτ x ab hab).2.2.2.2.2.2⟩)

private lemma continuousAt_weightedDiskAvg_path {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H upperHalfPlaneSet) {tFn rFn : ℝ → ℝ}
    (htFn : Continuous tFn) (hrFn : Continuous rFn) {s₀ δ M : ℝ}
    (hδ : 0 < δ) (hs₀ : |rFn s₀| < tFn s₀)
    (hbox : ∀ τ ∈ Icc (-δ) δ, |rFn (s₀ + τ)| < tFn (s₀ + τ))
    (hM : ∀ τ ∈ Icc (-δ) δ, ∀ x : ℝ, ∀ ab ∈ unitOpenDisk,
      ‖H (x + rFn (s₀ + τ) * ab.1, tFn (s₀ + τ) + rFn (s₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2)) :
    ContinuousAt (fun s ↦ weightedDiskAvgWeighted w H (tFn s) (rFn s)) s₀ := by
  rw [ContinuousAt, tendsto_iff_seq_tendsto]; intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hu.sub_const s₀).eventually
    (Icc_mem_nhds (by linarith : -δ < s₀ - s₀) (by linarith : s₀ - s₀ < δ)))
  obtain ⟨Cw, hCw⟩ := isCompact_closedUnitDisk.exists_bound_of_continuousOn hw.continuousOn
  have hCw0 : 0 ≤ Cw := le_trans (norm_nonneg _) (hCw (0, 0) (by simp))
  have hbox_u : ∀ k, |rFn (u (k + N))| < tFn (u (k + N)) := fun k ↦ by
    simpa [add_sub_cancel] using hbox (u (k + N) - s₀) (hN (k + N) (Nat.le_add_left N k))
  have hM_u : ∀ k x, ∀ ab ∈ unitOpenDisk,
      ‖H (x + rFn (u (k + N)) * ab.1, tFn (u (k + N)) + rFn (u (k + N)) * ab.2)‖ ≤
        M * (1 + x ^ 2) := fun k x ab hab ↦ by
    simpa [add_sub_cancel] using hM (u (k + N) - s₀) (hN (k + N) (Nat.le_add_left N k)) x ab hab
  have hlim := tendsto_toWeightedLineL2_of_dominated
    (fun k ↦ (continuous_weightedDiskAvgFun_x hw hH (hbox_u k)).aestronglyMeasurable)
    (continuous_weightedDiskAvgFun_x hw hH hs₀).aestronglyMeasurable
    (fun k x ↦ norm_weightedDiskAvgFun_le hCw0
      (fun ab hab ↦ hCw ab (unitOpenDisk_subset_closedUnitDisk hab)) (hM_u k x))
    (fun x ↦ by
      simp only [weightedDiskAvgFun_apply]; refine tendsto_const_nhds.mul ?_
      refine tendsto_integral_of_dominated_convergence (fun _ : ℝ × ℝ ↦ (Cw * M) * (1 + x ^ 2))
        (fun k ↦ (integrableOn_weightedDiskAvgFun hw hH (hbox_u k) x).aestronglyMeasurable)
        (integrableOn_const (by rw [volume_unitOpenDisk]; exact ENNReal.ofReal_ne_top))
        (fun k ↦ ?_) ?_
      · rw [ae_restrict_iff' measurableSet_unitOpenDisk]
        exact Eventually.of_forall fun ab hab ↦ by
          rw [norm_mul, mul_assoc]
          exact mul_le_mul (hCw ab (unitOpenDisk_subset_closedUnitDisk hab))
            (hM_u k x ab hab) (norm_nonneg _) hCw0
      · rw [ae_restrict_iff' measurableSet_unitOpenDisk]
        refine Eventually.of_forall fun ab hab ↦ tendsto_const_nhds.mul ?_
        have hpt := shift_mem_upperHalfPlane_of_closedUnitDisk (x := x) hs₀
          (unitOpenDisk_subset_closedUnitDisk hab)
        have hlin : Continuous fun s : ℝ ↦ (x + rFn s * ab.1, tFn s + rFn s * ab.2) := by fun_prop
        exact ((hH.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds hpt)).tendsto.comp
          hlin.continuousAt.tendsto).comp (hu.comp (tendsto_add_atTop_nat N)))
  simp only [← weightedDiskAvgWeighted_eq] at hlim
  exact (tendsto_add_atTop_iff_nat N).mp hlim

private lemma continuousAt_weightedDiskAvg_r {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H upperHalfPlaneSet) {t r₀ δ M : ℝ}
    (hδ : 0 < δ) (hr₀ : |r₀| < t) (_hM0 : 0 ≤ M)
    (hbox : ∀ τ ∈ Icc (-δ) δ, |r₀ + τ| < t)
    (hM : ∀ τ ∈ Icc (-δ) δ, ∀ x : ℝ, ∀ ab ∈ unitOpenDisk,
      ‖H (x + (r₀ + τ) * ab.1, t + (r₀ + τ) * ab.2)‖ ≤ M * (1 + x ^ 2)) :
    ContinuousAt (fun r ↦ weightedDiskAvgWeighted w H t r) r₀ :=
  continuousAt_weightedDiskAvg_path hw hH continuous_const continuous_id hδ hr₀ hbox hM

private lemma continuousAt_weightedDiskAvg_t {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H upperHalfPlaneSet) {t₀ r δ M : ℝ}
    (hδ : 0 < δ) (hrt₀ : |r| < t₀) (_hM0 : 0 ≤ M)
    (hbox : ∀ τ ∈ Icc (-δ) δ, |r| < t₀ + τ)
    (hM : ∀ τ ∈ Icc (-δ) δ, ∀ x : ℝ, ∀ ab ∈ unitOpenDisk,
      ‖H (x + r * ab.1, t₀ + τ + r * ab.2)‖ ≤ M * (1 + x ^ 2)) :
    ContinuousAt (fun t ↦ weightedDiskAvgWeighted w H t r) t₀ :=
  continuousAt_weightedDiskAvg_path hw hH continuous_id continuous_const hδ hrt₀ hbox hM

private lemma norm_unitDisk_a_le {ab : ℝ × ℝ} (hab : ab ∈ unitOpenDisk) : ‖(ab.1 : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr (unitOpenDisk_subset_Icc hab).1

private lemma norm_unitDisk_b_le {ab : ℝ × ℝ} (hab : ab ∈ unitOpenDisk) : ‖(ab.2 : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr (unitOpenDisk_subset_Icc hab).2

private lemma avg_norms_uniform_bound {G : ℝ × ℝ → ℂ} {C q s T : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (hs : 0 < s) (hsT : s ≤ T) (hbounds : HalfPlaneBounds G C) :
    ∃ M ≥ 0, ∀ t ∈ Icc s T, ∀ r : ℝ, 0 < r → r ≤ q * t →
      ‖avgU G t r‖ ≤ M ∧ ‖avgUt G t r‖ ≤ M ∧ ‖avgUr G t r‖ ≤ M ∧
      ‖avgUtt G t r‖ ≤ M ∧ ‖avgUrt G t r‖ ≤ M ∧ ‖avgUrr G t r‖ ≤ M := by
  let K0 : ℝ := √(∫ x : ℝ, (1 + x ^ 2)⁻¹); have hK0 : 0 ≤ K0 := Real.sqrt_nonneg _
  let B0 : ℝ := max C (max (2 * C * (1 - q)⁻¹ * (1 + T) * s⁻¹)
    (2 * C * (1 - q)⁻¹ ^ 2 * (1 + T ^ 2) * (s ^ 2)⁻¹))
  have hB0 : 0 ≤ B0 := le_trans hC.le (le_max_left _ _)
  refine ⟨4 * B0 * K0, by positivity, fun t ht r hr0 hrq ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le hs ht.1
  have hr_abs : |r| ≤ q * t := by rw [abs_of_pos hr0]; exact hrq
  have hrt : |r| < t := hr_abs.trans_lt (by nlinarith)
  have hsh := fun (x : ℝ) (ab : ℝ × ℝ) (hab : ab ∈ unitOpenDisk) ↦
    hbounds_shifted hC hq0 hq1 ht_pos hr_abs hbounds (x := x) hab
  have hrate1 : 2 * C * (1 - q)⁻¹ * (1 + t) * t⁻¹ ≤ B0 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity))
      ((inv_le_inv₀ ht_pos hs).mpr ht.1) (inv_nonneg.mpr ht_pos.le)
      (mul_nonneg (by positivity) (by linarith [ht.2, ht_pos] : 0 ≤ 1 + T))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hrate2 : 2 * C * (1 - q)⁻¹ ^ 2 * (1 + t ^ 2) * (t ^ 2)⁻¹ ≤ B0 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith [ht.2, ht_pos]) (by positivity))
      ((inv_le_inv₀ (sq_pos_of_pos ht_pos) (sq_pos_of_pos hs)).mpr
        (pow_le_pow_left₀ hs.le ht.1 2)) (inv_nonneg.mpr (sq_nonneg t)) (by positivity)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hw_2ab : ∀ ab ∈ unitOpenDisk, ‖(2 * ab.1 * ab.2 : ℂ)‖ ≤ 2 := fun ab hab ↦ by
    have ha := abs_le.mpr (unitOpenDisk_subset_Icc hab).1
    have hb := abs_le.mpr (unitOpenDisk_subset_Icc hab).2
    rw [show (2 * ab.1 * ab.2 : ℂ) = ((2 * ab.1 * ab.2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg ab.1, abs_nonneg ab.2]
  have hU : ‖avgU G t r‖ ≤ B0 * K0 := by
    simpa [avgU_apply, K0] using norm_weightedDiskAvgWeighted_le continuous_const zero_le_one
      (fun _ _ ↦ by simp) hG.continuousOn hrt hB0 fun x ab hab ↦
        (hsh x ab hab).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hUt : ‖avgUt G t r‖ ≤ B0 * K0 := by
    simpa [avgUt_apply, K0] using norm_weightedDiskAvgWeighted_le continuous_const zero_le_one
      (fun _ _ ↦ by simp) (contDiffOn_partialT hG).continuousOn hrt hB0 fun x ab hab ↦
        (hsh x ab hab).2.2.2.1.trans (mul_le_mul_of_nonneg_right hrate1 (by positivity))
  have hUx : ‖weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ)) (partialX G) t r‖ ≤ B0 * K0 := by
    simpa [K0] using norm_weightedDiskAvgWeighted_le (by fun_prop) zero_le_one
      (fun _ h ↦ norm_unitDisk_a_le h) (contDiffOn_partialX hG).continuousOn hrt hB0
      fun x ab hab ↦
        (hsh x ab hab).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hUbt : ‖weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ)) (partialT G) t r‖ ≤ B0 * K0 := by
    simpa [K0] using norm_weightedDiskAvgWeighted_le (by fun_prop) zero_le_one
      (fun _ h ↦ norm_unitDisk_b_le h) (contDiffOn_partialT hG).continuousOn hrt hB0
      fun x ab hab ↦
        (hsh x ab hab).2.2.2.1.trans (mul_le_mul_of_nonneg_right hrate1 (by positivity))
  have hUtt : ‖avgUtt G t r‖ ≤ B0 * K0 := by
    simpa [avgUtt_apply, K0] using norm_weightedDiskAvgWeighted_le continuous_const zero_le_one
      (fun _ _ ↦ by simp) (contDiffOn_partialT (contDiffOn_partialT hG)).continuousOn hrt hB0
      fun x ab hab ↦
        (hsh x ab hab).2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hrate2 (by positivity))
  have hUaxt : ‖weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ))
      (partialT (partialX G)) t r‖ ≤ B0 * K0 := by
    simpa [K0] using norm_weightedDiskAvgWeighted_le (by fun_prop) zero_le_one
      (fun _ h ↦ norm_unitDisk_a_le h)
      (contDiffOn_partialT (contDiffOn_partialX hG)).continuousOn hrt hB0 fun x ab hab ↦
        (hsh x ab hab).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hrate1 (by positivity))
  have hUbtt : ‖weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ))
      (partialT (partialT G)) t r‖ ≤ B0 * K0 := by
    simpa [K0] using norm_weightedDiskAvgWeighted_le (by fun_prop) zero_le_one
      (fun _ h ↦ norm_unitDisk_b_le h)
      (contDiffOn_partialT (contDiffOn_partialT hG)).continuousOn hrt hB0 fun x ab hab ↦
        (hsh x ab hab).2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hrate2 (by positivity))
  have hUa2xx : ‖weightedDiskAvgWeighted (fun ab ↦ (ab.1 ^ 2 : ℂ))
      (partialX (partialX G)) t r‖ ≤ B0 * K0 := by
    simpa [K0] using norm_weightedDiskAvgWeighted_le (by fun_prop) zero_le_one
      (fun _ h ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_unitDisk_a_le h))
      (contDiffOn_partialX (contDiffOn_partialX hG)).continuousOn hrt hB0 fun x ab hab ↦
        (hsh x ab hab).2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hU2abxt : ‖weightedDiskAvgWeighted (fun ab ↦ (2 * ab.1 * ab.2 : ℂ))
      (partialT (partialX G)) t r‖ ≤ 2 * (B0 * K0) := by
    simpa [K0, mul_assoc] using norm_weightedDiskAvgWeighted_le (by fun_prop) (by positivity) hw_2ab
      (contDiffOn_partialT (contDiffOn_partialX hG)).continuousOn hrt hB0 fun x ab hab ↦
        (hsh x ab hab).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hrate1 (by positivity))
  have hUb2tt : ‖weightedDiskAvgWeighted (fun ab ↦ (ab.2 ^ 2 : ℂ))
      (partialT (partialT G)) t r‖ ≤ B0 * K0 := by
    simpa [K0] using norm_weightedDiskAvgWeighted_le (by fun_prop) zero_le_one
      (fun _ h ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_unitDisk_b_le h))
      (contDiffOn_partialT (contDiffOn_partialT hG)).continuousOn hrt hB0 fun x ab hab ↦
        (hsh x ab hab).2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hrate2 (by positivity))
  have hBK0 : 0 ≤ B0 * K0 := mul_nonneg hB0 hK0
  rw [avgUr_apply, avgUrt_apply, avgUrr_apply]
  exact ⟨by linarith, by linarith, (norm_add_le _ _).trans (by linarith),
    by linarith, (norm_add_le _ _).trans (by linarith),
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans (by linarith)⟩

private lemma avg_first_order_bound {G : ℝ × ℝ → ℂ} {C q : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (hbounds : HalfPlaneBounds G C) :
    ∃ M₁ ≥ 0, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → r ≤ q * t →
      ‖avgU G t r‖ ≤ M₁ * t⁻¹ ∧ ‖avgUt G t r‖ ≤ M₁ * t⁻¹ ∧ ‖avgUr G t r‖ ≤ M₁ * t⁻¹ := by
  let K0 : ℝ := √(∫ x : ℝ, (1 + x ^ 2)⁻¹); have hK0 : 0 ≤ K0 := Real.sqrt_nonneg _
  let B1 : ℝ := max C (4 * C * (1 - q)⁻¹); have hB1 : 0 ≤ B1 := le_trans hC.le (le_max_left _ _)
  refine ⟨8 * B1 * K0, by positivity, fun t ht r hr0 hrq ↦ ?_⟩
  have ht_pos : 0 < t := ht.1; have hr_abs : |r| ≤ q * t := by rw [abs_of_pos hr0]; exact hrq
  have hrt : |r| < t := hr_abs.trans_lt (by nlinarith)
  have hsh := fun (x : ℝ) (ab : ℝ × ℝ) (hab : ab ∈ unitOpenDisk) ↦
    hbounds_shifted hC hq0 hq1 ht_pos hr_abs hbounds (x := x) hab
  have hC_le : C ≤ B1 * t⁻¹ := (le_max_left C (4 * C * (1 - q)⁻¹)).trans
    (le_mul_of_one_le_right hB1 ((one_le_inv₀ ht_pos).mpr ht.2))
  have hrate1 : 2 * C * (1 - q)⁻¹ * (1 + t) * t⁻¹ ≤ B1 * t⁻¹ := by
    have h1 : 2 * C * (1 - q)⁻¹ * (1 + t) ≤ 4 * C * (1 - q)⁻¹ := by
      have : 1 + t ≤ 2 := by linarith [ht.2]
      nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hC) (inv_pos.mpr (sub_pos.mpr hq1))]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_max_right _ _)) (inv_nonneg.mpr ht_pos.le)
  have hBt : 0 ≤ B1 * t⁻¹ := mul_nonneg hB1 (inv_nonneg.mpr ht_pos.le)
  have hU : ‖avgU G t r‖ ≤ B1 * t⁻¹ * K0 := by
    simpa [avgU_apply, K0] using norm_weightedDiskAvgWeighted_le (w := fun _ ↦ (1 : ℂ))
      continuous_const zero_le_one (fun _ _ ↦ by norm_num) hG.continuousOn hrt hBt fun x ab hab ↦
        (hsh x ab hab).1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
  have hUt : ‖avgUt G t r‖ ≤ B1 * t⁻¹ * K0 := by
    simpa [avgUt_apply, K0] using norm_weightedDiskAvgWeighted_le (w := fun _ ↦ (1 : ℂ))
      continuous_const zero_le_one (fun _ _ ↦ by norm_num) (contDiffOn_partialT hG).continuousOn
      hrt hBt fun x ab hab ↦
        (hsh x ab hab).2.2.2.1.trans (mul_le_mul_of_nonneg_right hrate1 (by positivity))
  have hUx : ‖weightedDiskAvgWeighted (fun ab ↦ (ab.1 : ℂ)) (partialX G) t r‖ ≤
      B1 * t⁻¹ * K0 := by
    simpa [K0] using norm_weightedDiskAvgWeighted_le (w := fun ab : ℝ × ℝ ↦ (ab.1 : ℂ))
      (by fun_prop) zero_le_one (fun _ h ↦ norm_unitDisk_a_le h)
      (contDiffOn_partialX hG).continuousOn hrt hBt fun x ab hab ↦
        (hsh x ab hab).2.1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
  have hUbt : ‖weightedDiskAvgWeighted (fun ab ↦ (ab.2 : ℂ)) (partialT G) t r‖ ≤
      B1 * t⁻¹ * K0 := by
    simpa [K0] using norm_weightedDiskAvgWeighted_le (w := fun ab : ℝ × ℝ ↦ (ab.2 : ℂ))
      (by fun_prop) zero_le_one (fun _ h ↦ norm_unitDisk_b_le h)
      (contDiffOn_partialT hG).continuousOn hrt hBt fun x ab hab ↦
        (hsh x ab hab).2.2.2.1.trans (mul_le_mul_of_nonneg_right hrate1 (by positivity))
  have hBtK0 : 0 ≤ B1 * t⁻¹ * K0 := mul_nonneg hBt hK0
  rw [avgUr_apply]
  exact ⟨by nlinarith, by nlinarith, (norm_add_le _ _).trans (by nlinarith)⟩

private lemma real_coe_smul_weightedLineL2 (c : ℝ) (v : WeightedLineL2) :
    ((c : ℂ) • v) = c • v := by rw [← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul]

private noncomputable def darbouxEnergyDens (G : ℝ × ℝ → ℂ) (t r : ℝ) : ℝ :=
  (‖avgUt G t r‖ ^ 2 + ‖avgUr G t r‖ ^ 2 + ‖avgU G t r‖ ^ 2) * r ^ 3

private noncomputable def darbouxGradDens (G : ℝ × ℝ → ℂ) (t r : ℝ) : ℝ :=
  (2 * ⟪avgUt G t r, avgUtt G t r⟫_ℝ + 2 * ⟪avgUr G t r, avgUrt G t r⟫_ℝ +
    2 * ⟪avgU G t r, avgUt G t r⟫_ℝ) * r ^ 3

private lemma darbouxEnergyDens_nonneg (G : ℝ × ℝ → ℂ) (t r : ℝ) (hr : 0 ≤ r) :
    0 ≤ darbouxEnergyDens G t r := by dsimp only [darbouxEnergyDens]; positivity

private lemma continuousAt_darbouxEnergyDens_pos {G : ℝ × ℝ → ℂ} {C q t r : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (hr0 : 0 < r) (hrq : r ≤ q * t) (hbounds : HalfPlaneBounds G C) :
    ContinuousAt (darbouxEnergyDens G t) r :=
  (((((hasDerivAt_avgUt_r hC hG hq0 hq1 ht hr0 hrq hbounds).continuousAt.norm.pow 2).add
    ((hasDerivAt_avgUr_r hC hG hq0 hq1 ht hr0 hrq hbounds).continuousAt.norm.pow 2)).add
    ((hasDerivAt_avgU_r hC hG hq0 hq1 ht hr0 hrq hbounds).continuousAt.norm.pow 2)).mul
    (continuousAt_id.pow 3))

private lemma continuousOn_darbouxEnergyDens {G : ℝ × ℝ → ℂ} {C q t : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (hbounds : HalfPlaneBounds G C) : ContinuousOn (darbouxEnergyDens G t) (Icc 0 (q * t)) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with h0 | hr0
  · rw [← h0]
    obtain ⟨Mt, _, hMt⟩ := avg_norms_uniform_bound hC hG hq0 hq1 ht le_rfl hbounds
    have hd0 : darbouxEnergyDens G t 0 = 0 := by simp [darbouxEnergyDens]
    rw [ContinuousWithinAt, hd0]
    have hlim_rhs : Tendsto (fun ρ : ℝ ↦ (3 * Mt ^ 2) * ρ ^ 3) (𝓝[Icc 0 (q * t)] 0) (𝓝 0) := by
      have h1 := (by fun_prop : Continuous fun ρ : ℝ ↦ (3 * Mt ^ 2) * ρ ^ 3).continuousWithinAt
        (s := Icc 0 (q * t)) (x := 0)
      rw [ContinuousWithinAt] at h1; convert h1 using 2; norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (by filter_upwards [self_mem_nhdsWithin] with ρ hρ
          exact darbouxEnergyDens_nonneg G t ρ hρ.1) ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rcases eq_or_lt_of_le hρ.1 with hρ_eq | hρ0
    · rw [← hρ_eq]; simp [darbouxEnergyDens]
    · obtain ⟨hU, hUt, hUr, _⟩ := hMt t ⟨le_rfl, le_rfl⟩ ρ hρ0 hρ.2
      exact mul_le_mul_of_nonneg_right (by
        linarith [pow_le_pow_left₀ (norm_nonneg _) hUt 2, pow_le_pow_left₀ (norm_nonneg _) hUr 2,
          pow_le_pow_left₀ (norm_nonneg _) hU 2]) (pow_nonneg hρ.1 3)
  · exact (continuousAt_darbouxEnergyDens_pos hC hG hq0 hq1 ht hr0 hr.2 hbounds).continuousWithinAt

private lemma intervalIntegrable_darbouxEnergyDens {G : ℝ × ℝ → ℂ} {C q t a b : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ q * t) (hbounds : HalfPlaneBounds G C) :
    IntervalIntegrable (darbouxEnergyDens G t) volume a b :=
  ((continuousOn_darbouxEnergyDens hC hG hq0 hq1 ht hbounds).mono
    (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

private lemma continuousAt_second_order_r {G : ℝ × ℝ → ℂ} {C q t r₀ : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (hr₀ : 0 < r₀) (hr₀q : r₀ ≤ q * t) (hbounds : HalfPlaneBounds G C) :
    ContinuousAt (fun r ↦ avgUtt G t r) r₀ ∧
    ContinuousAt (fun r ↦ avgUrt G t r) r₀ ∧
    ContinuousAt (fun r ↦ avgUxx G t r) r₀ := by
  have hr₀_abs : |r₀| < t := by rw [abs_of_pos hr₀]; nlinarith
  rcases exists_box_bound_r hC hG hq0 hq1 ht hr₀ hr₀q hbounds with ⟨δ, hδ, M, hM0, hbox, hM⟩
  exact ⟨continuousAt_weightedDiskAvg_r (w := fun _ ↦ (1 : ℂ)) continuous_const
      (contDiffOn_partialT (contDiffOn_partialT hG)).continuousOn hδ hr₀_abs hM0 hbox
      fun τ hτ x ab hab ↦ (hM τ hτ x ab hab).2.2.2.2.2.2,
    (continuousAt_weightedDiskAvg_r (w := fun ab : ℝ × ℝ ↦ (ab.1 : ℂ)) (by fun_prop)
        (contDiffOn_partialT (contDiffOn_partialX hG)).continuousOn hδ hr₀_abs hM0 hbox
        fun τ hτ x ab hab ↦ (hM τ hτ x ab hab).2.2.2.2.1).add
      (continuousAt_weightedDiskAvg_r (w := fun ab : ℝ × ℝ ↦ (ab.2 : ℂ)) (by fun_prop)
        (contDiffOn_partialT (contDiffOn_partialT hG)).continuousOn hδ hr₀_abs hM0 hbox
        fun τ hτ x ab hab ↦ (hM τ hτ x ab hab).2.2.2.2.2.2),
    continuousAt_weightedDiskAvg_r (w := fun _ ↦ (1 : ℂ)) continuous_const
      (contDiffOn_partialX (contDiffOn_partialX hG)).continuousOn hδ hr₀_abs hM0 hbox
      fun τ hτ x ab hab ↦ (hM τ hτ x ab hab).2.2.2.1⟩

private lemma conv_avgU_eq_avgUxx (K : 𝓢(ℝ, ℂ)) {G : ℝ × ℝ → ℂ} {C q t r : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (hr0 : 0 < r) (hrq : r ≤ q * t) (hbounds : HalfPlaneBounds G C)
    (hband : ∀ s > 0, ∀ x : ℝ, ∫ y : ℝ, K (x - y) * G (y, s) = partialX (partialX G) (x, s)) :
    schwartzWeightedConvCLM K (avgU G t r) = avgUxx G t r := by
  have hr_abs : |r| ≤ q * t := by rw [abs_of_pos hr0]; exact hrq
  have hsh := fun (x : ℝ) (ab : ℝ × ℝ) (hab : ab ∈ unitOpenDisk) ↦
    hbounds_shifted hC hq0 hq1 ht hr_abs hbounds (x := x) hab
  exact schwartzWeightedConvCLM_weightedDiskAvg K hG hband (hr_abs.trans_lt (by nlinarith)) hC.le
    (fun x ab hab ↦ (hsh x ab hab).1) (fun x ab hab ↦ (hsh x ab hab).2.2.1)

private lemma darbouxEnergy_ibp {G : ℝ × ℝ → ℂ} {C q t α : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (hα : 0 < α) (hαq : α ≤ q * t) (hbounds : HalfPlaneBounds G C) {K : 𝓢(ℝ, ℂ)}
    (hband : ∀ s > 0, ∀ x : ℝ, ∫ y : ℝ, K (x - y) * G (y, s) = partialX (partialX G) (x, s)) :
    (1 / 2) * (∫ r in α..(q * t), darbouxGradDens G t r) =
      ⟪avgUt G t (q * t), avgUr G t (q * t)⟫_ℝ * (q * t) ^ 3 -
      ⟪avgUt G t α, avgUr G t α⟫_ℝ * α ^ 3 +
      ∫ r in α..(q * t),
        ⟪avgUt G t r, avgU G t r - schwartzWeightedConvCLM K (avgU G t r)⟫_ℝ * r ^ 3 := by
  let φ : ℝ → ℝ := fun r ↦ ⟪avgUt G t r, avgUr G t r⟫_ℝ * r ^ 3
  let ψ : ℝ → ℝ := fun r ↦
    (⟪avgUrt G t r, avgUr G t r⟫_ℝ + ⟪avgUt G t r, avgUtt G t r⟫_ℝ +
      ⟪avgUt G t r, avgUxx G t r⟫_ℝ) * r ^ 3
  have hφ_deriv : ∀ r ∈ uIcc α (q * t), HasDerivAt φ (ψ r) r := by
    intro r hr; rw [uIcc_of_le hαq] at hr; have hr0 : 0 < r := lt_of_lt_of_le hα hr.1
    have hd_prod := ((hasDerivAt_avgUt_r hC hG hq0 hq1 ht hr0 hr.2 hbounds).inner ℝ
      (hasDerivAt_avgUr_r hC hG hq0 hq1 ht hr0 hr.2 hbounds)).mul
      (by simpa using (hasDerivAt_pow 3 r))
    have hsmul : ⟪avgUt G t r, ((3 / r : ℝ) : ℂ) • avgUr G t r⟫_ℝ * r ^ 3 =
        ⟪avgUt G t r, avgUr G t r⟫_ℝ * (3 * r ^ 2) := by
      rw [real_coe_smul_weightedLineL2, real_inner_smul_right]; field_simp [hr0.ne']
    have h1 : ⟪avgUt G t r, avgUrr G t r⟫_ℝ * r ^ 3 +
        ⟪avgUt G t r, ((3 / r : ℝ) : ℂ) • avgUr G t r⟫_ℝ * r ^ 3 =
        (⟪avgUt G t r, avgUtt G t r⟫_ℝ + ⟪avgUt G t r, avgUxx G t r⟫_ℝ) * r ^ 3 := by
      rw [← add_mul, ← inner_add_right, darboux_weighted hC hG hq0 hq1 ht hr0 hr.2 hbounds,
        inner_add_right, add_comm ⟪avgUt G t r, avgUxx G t r⟫_ℝ]
    convert hd_prod using 1; rw [← hsmul]; dsimp only [ψ]; linarith [h1]
  have hψ_cont : ContinuousOn ψ (Icc α (q * t)) := fun r hr ↦ by
    have hr0 : 0 < r := lt_of_lt_of_le hα hr.1
    obtain ⟨hc3, hc4, hc5⟩ := continuousAt_second_order_r hC hG hq0 hq1 ht hr0 hr.2 hbounds
    exact ((((hc4.inner (hasDerivAt_avgUr_r hC hG hq0 hq1 ht hr0 hr.2 hbounds).continuousAt).add
      ((hasDerivAt_avgUt_r hC hG hq0 hq1 ht hr0 hr.2 hbounds).continuousAt.inner hc3)).add
      ((hasDerivAt_avgUt_r hC hG hq0 hq1 ht hr0 hr.2 hbounds).continuousAt.inner hc5)).mul
      (continuousAt_id.pow 3)).continuousWithinAt
  have hrem_cont : ContinuousOn
      (fun r ↦ ⟪avgUt G t r, avgU G t r - avgUxx G t r⟫_ℝ * r ^ 3) (Icc α (q * t)) :=
    fun r hr ↦ by
      have hr0 : 0 < r := lt_of_lt_of_le hα hr.1
      obtain ⟨_, _, hc5⟩ := continuousAt_second_order_r hC hG hq0 hq1 ht hr0 hr.2 hbounds
      exact (((hasDerivAt_avgUt_r hC hG hq0 hq1 ht hr0 hr.2 hbounds).continuousAt.inner
        ((hasDerivAt_avgU_r hC hG hq0 hq1 ht hr0 hr.2 hbounds).continuousAt.sub hc5)).mul
        (continuousAt_id.pow 3)).continuousWithinAt
  have hcongr_lhs : (1 / 2) * (∫ r in α..(q * t), darbouxGradDens G t r) =
      ∫ r in α..(q * t), (ψ r + ⟪avgUt G t r, avgU G t r - avgUxx G t r⟫_ℝ * r ^ 3) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r _ ↦ ?_)
    dsimp only [darbouxGradDens, ψ]
    rw [inner_sub_right, real_inner_comm (avgU G t r) (avgUt G t r),
      real_inner_comm (avgUrt G t r) (avgUr G t r)]; ring
  have hcongr_rhs : (∫ r in α..(q * t),
      ⟪avgUt G t r, avgU G t r - schwartzWeightedConvCLM K (avgU G t r)⟫_ℝ * r ^ 3) =
      ∫ r in α..(q * t), ⟪avgUt G t r, avgU G t r - avgUxx G t r⟫_ℝ * r ^ 3 := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hαq] at hr
    rw [conv_avgU_eq_avgUxx K hC hG hq0 hq1 ht (lt_trans hα hr.1) hr.2 hbounds hband]
  rw [hcongr_lhs, hcongr_rhs,
    intervalIntegral.integral_add ((hψ_cont.mono (by rw [uIcc_of_le hαq])).intervalIntegrable)
      ((hrem_cont.mono (by rw [uIcc_of_le hαq])).intervalIntegrable),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
      ((hψ_cont.mono (by rw [uIcc_of_le hαq])).intervalIntegrable)]

private lemma darbouxEnergy_bnd_nonpos {G : ℝ × ℝ → ℂ} {C q t : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (havg : ∀ x : ℝ, ∀ s > 0,
      ∫ p in upperHalfPlaneDisk x s (q * s), G p ∂upperHalfPlaneMeasure = 0)
    (hbounds : HalfPlaneBounds G C) :
    ⟪avgUt G t (q * t), avgUr G t (q * t)⟫_ℝ * (q * t) ^ 3 +
      (1 / 2) * q * darbouxEnergyDens G t (q * t) ≤ 0 := by
  have hU0 : avgU G t (q * t) = 0 := weightedDiskAvg_eq_zero_of_havg hC hG.continuousOn
    hq0 hq1 ht hbounds (fun x ↦ havg x t ht)
  have hUt_eq : avgUt G t (q * t) = (-q) • avgUr G t (q * t) := by
    have h1 := eq_neg_of_add_eq_zero_left
      (moving_boundary_eq_zero hC hG hq0 hq1 ht hbounds havg)
    rwa [real_coe_smul_weightedLineL2, ← neg_smul] at h1
  have hin : ⟪avgUt G t (q * t), avgUr G t (q * t)⟫_ℝ = (-q) * ‖avgUr G t (q * t)‖ ^ 2 := by
    rw [hUt_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hUt_sq : ‖avgUt G t (q * t)‖ ^ 2 = q ^ 2 * ‖avgUr G t (q * t)‖ ^ 2 := by
    rw [hUt_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hq0, mul_pow]
  have hU_sq : ‖avgU G t (q * t)‖ ^ 2 = 0 := by rw [hU0]; simp
  rw [show ⟪avgUt G t (q * t), avgUr G t (q * t)⟫_ℝ * (q * t) ^ 3 +
      (1 / 2) * q * darbouxEnergyDens G t (q * t) =
      (-(1 / 2) * q * (1 - q) * (1 + q)) * (‖avgUr G t (q * t)‖ ^ 2 * (q * t) ^ 3) by
    dsimp only [darbouxEnergyDens]; rw [hin, hUt_sq, hU_sq]; ring]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
    (mul_nonneg (sq_nonneg _) (pow_nonneg (mul_pos hq0 ht).le 3))

private lemma hasDerivAt_darbouxEnergy_alpha {G : ℝ × ℝ → ℂ} {C q α t₀ : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (ht₀_pos : 0 < t₀) (hαq₀ : α < q * t₀) (hbounds : HalfPlaneBounds G C) :
    HasDerivAt (fun t ↦ (1 / 2) * ∫ r in α..(q * t), darbouxEnergyDens G t r)
      ((1 / 2) * (∫ r in α..(q * t₀), darbouxGradDens G t₀ r) +
        (1 / 2) * q * darbouxEnergyDens G t₀ (q * t₀)) t₀ := by
  let q' : ℝ := (1 + q) / 2
  have hq'0 : 0 < q' := by dsimp [q']; linarith
  have hq'1 : q' < 1 := by dsimp [q']; linarith
  have hqq' : q < q' := by dsimp [q']; linarith
  let δ₀ : ℝ := min (t₀ / 2) (min ((q * t₀ - α) / (2 * q)) ((q' - q) * t₀ / (4 * q')))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos ht₀_pos)
    (lt_min (div_pos (by linarith) (by positivity))
      (div_pos (mul_pos (sub_pos.mpr hqq') ht₀_pos) (by positivity)))
  obtain ⟨Mg0, hMg0, hMg⟩ := avg_norms_uniform_bound hC hG hq'0 hq'1
    (s := t₀ / 2) (T := t₀ + δ₀) (half_pos ht₀_pos) (by linarith) hbounds
  let Mg : ℝ := (6 * Mg0 ^ 2) * (q' * (t₀ + δ₀)) ^ 3
  have hball_props : ∀ t ∈ Metric.ball t₀ δ₀,
      t ∈ Icc (t₀ / 2) (t₀ + δ₀) ∧ 0 < t ∧ α < q * t ∧ q * t₀ < q' * t ∧ q * t < q' * t₀ := by
    intro t ht; rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have h1 : t₀ / 2 ≤ t := by have : δ₀ ≤ t₀ / 2 := min_le_left _ _; linarith [ht.2]
    have h2 : t ≤ t₀ + δ₀ := by linarith [ht.1]
    have hle : 2 * q * δ₀ ≤ q * t₀ - α :=
      (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
    have hle_gap : 4 * q' * δ₀ ≤ (q' - q) * t₀ :=
      (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    have hq_δ : q * δ₀ ≤ q' * δ₀ := mul_le_mul_of_nonneg_right hqq'.le hδ₀.le
    exact ⟨⟨h1, h2⟩, by linarith, by nlinarith [ht.2], by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hg_bound : ∀ t ∈ Metric.ball t₀ δ₀, ∀ r : ℝ, α / 2 ≤ r → r ≤ q' * t →
      ‖darbouxGradDens G t r‖ ≤ Mg := by
    intro t ht r hr_lo hr_hi; rcases hball_props t ht with ⟨ht_mem, _, _, _, _⟩
    have hr0 : 0 < r := by linarith
    obtain ⟨hU, hUt, hUr, hUtt, hUrt, _⟩ := hMg t ht_mem r hr0 hr_hi
    have hi1 : |⟪avgUt G t r, avgUtt G t r⟫_ℝ| ≤ Mg0 ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hUt hUtt (norm_nonneg _) hMg0).trans_eq (sq Mg0).symm)
    have hi2 : |⟪avgUr G t r, avgUrt G t r⟫_ℝ| ≤ Mg0 ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hUr hUrt (norm_nonneg _) hMg0).trans_eq (sq Mg0).symm)
    have hi3 : |⟪avgU G t r, avgUt G t r⟫_ℝ| ≤ Mg0 ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hU hUt (norm_nonneg _) hMg0).trans_eq (sq Mg0).symm)
    dsimp only [darbouxGradDens]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0.le 3)]
    have habs : |2 * ⟪avgUt G t r, avgUtt G t r⟫_ℝ + 2 * ⟪avgUr G t r, avgUrt G t r⟫_ℝ +
        2 * ⟪avgU G t r, avgUt G t r⟫_ℝ| ≤ 6 * Mg0 ^ 2 := by
      have htri := (abs_add_le (2 * ⟪avgUt G t r, avgUtt G t r⟫_ℝ +
        2 * ⟪avgUr G t r, avgUrt G t r⟫_ℝ) (2 * ⟪avgU G t r, avgUt G t r⟫_ℝ)).trans
        (add_le_add_left (abs_add_le _ _) _)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri; linarith
    exact mul_le_mul habs
      (pow_le_pow_left₀ hr0.le (hr_hi.trans (mul_le_mul_of_nonneg_left ht_mem.2 hq'0.le)) 3)
      (pow_nonneg hr0.le 3) (by positivity)
  have hpart1 : HasDerivAt (fun t ↦ ∫ r in α..(q * t₀), darbouxEnergyDens G t r)
      (∫ r in α..(q * t₀), darbouxGradDens G t₀ r) t₀ := by
    have hc_grad : ContinuousOn (darbouxGradDens G t₀) (Ioc α (q * t₀)) := fun r hr ↦ by
      have hr0 : 0 < r := lt_trans hα hr.1
      obtain ⟨hc3, hc4, _⟩ := continuousAt_second_order_r hC hG hq0 hq1 ht₀_pos hr0 hr.2 hbounds
      exact (((((continuousAt_const (y := (2 : ℝ))).mul
          ((hasDerivAt_avgUt_r hC hG hq0 hq1 ht₀_pos hr0 hr.2 hbounds).continuousAt.inner hc3)).add
        ((continuousAt_const (y := (2 : ℝ))).mul
          ((hasDerivAt_avgUr_r hC hG hq0 hq1 ht₀_pos hr0 hr.2 hbounds).continuousAt.inner hc4))).add
        ((continuousAt_const (y := (2 : ℝ))).mul
          ((hasDerivAt_avgU_r hC hG hq0 hq1 ht₀_pos hr0 hr.2 hbounds).continuousAt.inner
            (hasDerivAt_avgUt_r hC hG hq0 hq1 ht₀_pos hr0 hr.2 hbounds).continuousAt))).mul
        ((continuousAt_id (x := r)).pow 3)).continuousWithinAt
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball t₀ δ₀) (bound := fun _ ↦ Mg) (Metric.ball_mem_nhds t₀ hδ₀) ?_
      (intervalIntegrable_darbouxEnergyDens hC hG hq0 hq1 ht₀_pos hα.le hαq₀.le le_rfl hbounds)
      (by rw [uIoc_of_le hαq₀.le]; exact hc_grad.aestronglyMeasurable measurableSet_Ioc)
      ?_ intervalIntegrable_const ?_).2
    · filter_upwards [Metric.ball_mem_nhds t₀ hδ₀] with t ht
      rcases hball_props t ht with ⟨_, ht_pos, _, hqt₀_q't, _⟩; rw [uIoc_of_le hαq₀.le]
      exact ((continuousOn_darbouxEnergyDens hC hG hq'0 hq'1 ht_pos hbounds).mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hα.le hqt₀_q't.le))).aestronglyMeasurable
        measurableSet_Ioc
    · refine Eventually.of_forall fun r hr t ht ↦ ?_; rw [uIoc_of_le hαq₀.le] at hr
      rcases hball_props t ht with ⟨_, _, _, hqt₀_q't, _⟩
      exact hg_bound t ht r (by linarith [hr.1]) (hr.2.trans hqt₀_q't.le)
    · refine Eventually.of_forall fun r hr t ht ↦ ?_; rw [uIoc_of_le hαq₀.le] at hr
      rcases hball_props t ht with ⟨_, ht_pos, _, hqt₀_q't, _⟩
      have hr0 : 0 < r := lt_trans hα hr.1; have hrq't : r < q' * t := lt_of_le_of_lt hr.2 hqt₀_q't
      exact (((hasDerivAt_avgUt_t hC hG hq'0 hq'1 ht_pos hr0 hrq't hbounds).norm_sq.add
        (hasDerivAt_avgUr_t hC hG hq'0 hq'1 ht_pos hr0 hrq't hbounds).norm_sq).add
        (hasDerivAt_avgU_t hC hG hq'0 hq'1 ht_pos hr0 hrq't hbounds).norm_sq).mul_const (r ^ 3)
  have hpart2_main : HasDerivAt (fun t ↦ ∫ r in (q * t₀)..(q * t), darbouxEnergyDens G t₀ r)
      (q * darbouxEnergyDens G t₀ (q * t₀)) t₀ := by
    have hr0_qt : 0 < q * t₀ := mul_pos hq0 ht₀_pos
    have hc_at : ∀ r ∈ Ioo (0 : ℝ) (q' * t₀), ContinuousAt (darbouxEnergyDens G t₀) r := fun r hr ↦
      continuousAt_darbouxEnergyDens_pos hC hG hq'0 hq'1 ht₀_pos hr.1 hr.2.le hbounds
    have hmem_ioo : q * t₀ ∈ Ioo (0 : ℝ) (q' * t₀) := ⟨hr0_qt, mul_lt_mul_of_pos_right hqq' ht₀_pos⟩
    have hright := intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_darbouxEnergyDens hC hG hq0 hq1 ht₀_pos hr0_qt.le le_rfl le_rfl hbounds)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hc_at (q * t₀) hmem_ioo)
      (hc_at (q * t₀) hmem_ioo)
    convert hright.comp t₀ ((hasDerivAt_id t₀).const_mul q) using 1 <;> [rfl; ring]
  let rem : ℝ → ℝ := fun t ↦
    ∫ r in (q * t₀)..(q * t), (darbouxEnergyDens G t r - darbouxEnergyDens G t₀ r)
  have hpart2_rem : HasDerivAt rem 0 t₀ := by
    let δ₁ : ℝ := min (δ₀ / 2) ((q' - q) * t₀ / (4 * q'))
    have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ₀)
      (div_pos (mul_pos (sub_pos.mpr hqq') ht₀_pos) (by positivity))
    have hrem_quad : ∀ t ∈ Metric.ball t₀ δ₁, ‖rem t‖ ≤ (Mg * q) * |t - t₀| ^ 2 := by
      intro t ht; rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
      have hδ₁_le₀ : δ₁ ≤ δ₀ / 2 := min_le_left _ _
      have hδ₁_mul : 4 * q' * δ₁ ≤ (q' - q) * t₀ :=
        (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
      have ht_lo : t₀ - δ₁ < t := by linarith [ht.2]
      have ht_hi : t < t₀ + δ₁ := by linarith [ht.1]
      have ht_ball₀ : t ∈ Metric.ball t₀ δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
      have hseg_sub : Icc (min t t₀) (max t t₀) ⊆ Metric.ball t₀ δ₀ := fun τ hτ ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        have hlo := lt_of_lt_of_le (lt_min ht_lo (by linarith)) hτ.1
        have hhi := lt_of_le_of_lt hτ.2 (max_lt ht_hi (by linarith))
        exact ⟨by linarith, by linarith⟩
      have hpt_bound : ∀ r ∈ uIcc (q * t₀) (q * t),
          ‖darbouxEnergyDens G t r - darbouxEnergyDens G t₀ r‖ ≤ Mg * |t - t₀| := by
        intro r hr; rcases hball_props t ht_ball₀ with ⟨_, _, hαqt, _, _⟩
        have hr_lo : α / 2 ≤ r := by linarith [hr.1, le_min hαq₀.le hαqt.le]
        have hr0 : 0 < r := by linarith
        have hr_hi_tau : ∀ τ ∈ Icc (min t t₀) (max t t₀), r < q' * τ := fun τ hτ ↦ by
          have hτ_lo : t₀ - δ₁ < τ := lt_of_lt_of_le (lt_min ht_lo (by linarith)) hτ.1
          have hq'τ : q' * (t₀ - δ₁) < q' * τ := mul_lt_mul_of_pos_left hτ_lo hq'0
          have hqt_lt : q * t < q * (t₀ + δ₁) := mul_lt_mul_of_pos_left ht_hi hq0
          have hq_δ : q * δ₁ ≤ q' * δ₁ := mul_le_mul_of_nonneg_right hqq'.le hδ₁.le
          exact lt_of_le_of_lt hr.2
            (max_lt (by nlinarith) ((hqt_lt.trans_le (by nlinarith)).trans hq'τ))
        have hmvt := (convex_Icc (min t t₀) (max t t₀)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ hτ ↦ by
            rcases hball_props τ (hseg_sub hτ) with ⟨_, hτ_pos, _, _, _⟩
            have hd1 := (hasDerivAt_avgUt_t hC hG hq'0 hq'1 hτ_pos hr0
              (hr_hi_tau τ hτ) hbounds).norm_sq
            have hd2 := (hasDerivAt_avgUr_t hC hG hq'0 hq'1 hτ_pos hr0
              (hr_hi_tau τ hτ) hbounds).norm_sq
            have hd3 := (hasDerivAt_avgU_t hC hG hq'0 hq'1 hτ_pos hr0
              (hr_hi_tau τ hτ) hbounds).norm_sq
            exact ((hd1.add hd2).add hd3 |>.mul_const (r ^ 3)).hasDerivWithinAt)
          (fun τ hτ ↦ hg_bound τ (hseg_sub hτ) r (by linarith) (hr_hi_tau τ hτ).le)
          (right_mem_Icc.mpr min_le_max) (left_mem_Icc.mpr min_le_max)
        dsimp only [Pi.add_apply, darbouxEnergyDens, Real.norm_eq_abs] at hmvt ⊢
        rcases le_total t t₀ with hle | hle
        · rwa [min_eq_left hle, max_eq_right hle] at hmvt
        · rw [min_eq_right hle, max_eq_left hle] at hmvt
          rwa [abs_sub_comm _ ((‖avgUt G t r‖ ^ 2 + ‖avgUr G t r‖ ^ 2 + ‖avgU G t r‖ ^ 2) * r ^ 3),
            abs_sub_comm t₀ t] at hmvt
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r hr ↦ hpt_bound r (uIoc_subset_uIcc hr))
      have hlen : |q * t - q * t₀| = q * |t - t₀| := by rw [← mul_sub, abs_mul, abs_of_pos hq0]
      calc ‖rem t‖ ≤ Mg * |t - t₀| * |q * t - q * t₀| := hint_norm
        _ = (Mg * q) * |t - t₀| ^ 2 := by rw [hlen]; ring
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((((continuous_const : Continuous fun _ : ℝ ↦ Mg * q).mul continuous_abs).tendsto'
        0 0 (by simp)).mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₁),
      self_mem_nhdsWithin] with h hh hh0
    have hball_h : t₀ + h ∈ Metric.ball t₀ δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, show rem t₀ = 0 by simp [rem], sub_zero]
    have hq_le := hrem_quad (t₀ + h) hball_h; rw [add_sub_cancel_left] at hq_le
    calc |h|⁻¹ * ‖rem (t₀ + h)‖ ≤ |h|⁻¹ * ((Mg * q) * |h| ^ 2) :=
          mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr (abs_nonneg h))
      _ = (Mg * q) * |h| := by field_simp [abs_ne_zero.mpr hh0]
  have hpart2 : HasDerivAt (fun t ↦ ∫ r in (q * t₀)..(q * t), darbouxEnergyDens G t r)
      (q * darbouxEnergyDens G t₀ (q * t₀)) t₀ := by
    have heq_f : (fun t ↦ ∫ r in (q * t₀)..(q * t), darbouxEnergyDens G t r) =ᶠ[𝓝 t₀]
        (fun t ↦ (∫ r in (q * t₀)..(q * t), darbouxEnergyDens G t₀ r) + rem t) := by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ₀] with t ht
      rcases hball_props t ht with ⟨_, ht_pos, _, hqt₀_q't, hqt_q't₀⟩
      have hi1 := ((continuousOn_darbouxEnergyDens hC hG hq'0 hq'1 ht_pos hbounds).mono
        (uIcc_subset_Icc ⟨by positivity, hqt₀_q't.le⟩
          ⟨by positivity, mul_le_mul_of_nonneg_right hqq'.le ht_pos.le⟩)).intervalIntegrable
        (μ := volume)
      have hi2 := ((continuousOn_darbouxEnergyDens hC hG hq'0 hq'1 ht₀_pos hbounds).mono
        (uIcc_subset_Icc ⟨by positivity, mul_le_mul_of_nonneg_right hqq'.le ht₀_pos.le⟩
          ⟨by positivity, hqt_q't₀.le⟩)).intervalIntegrable (μ := volume)
      dsimp only [rem]; rw [← intervalIntegral.integral_add hi2 (hi1.sub hi2)]
      exact intervalIntegral.integral_congr_ae
        (Eventually.of_forall fun _ _ ↦ (add_sub_cancel _ _).symm)
    simpa using (hpart2_main.add hpart2_rem).congr_of_eventuallyEq heq_f
  have heq_all : (fun t ↦ (1 / 2) * ∫ r in α..(q * t), darbouxEnergyDens G t r) =ᶠ[𝓝 t₀]
      (fun t ↦ (1 / 2) * ((∫ r in α..(q * t₀), darbouxEnergyDens G t r) +
        (∫ r in (q * t₀)..(q * t), darbouxEnergyDens G t r))) := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ₀] with t ht
    rcases hball_props t ht with ⟨_, ht_pos, _, hqt₀_q't, _⟩
    rw [intervalIntegral.integral_add_adjacent_intervals
      (((continuousOn_darbouxEnergyDens hC hG hq'0 hq'1 ht_pos hbounds).mono
        (uIcc_subset_Icc ⟨hα.le, hαq₀.le.trans hqt₀_q't.le⟩
          ⟨hα.le.trans hαq₀.le, hqt₀_q't.le⟩)).intervalIntegrable)
      (((continuousOn_darbouxEnergyDens hC hG hq'0 hq'1 ht_pos hbounds).mono
        (uIcc_subset_Icc ⟨by positivity, hqt₀_q't.le⟩
          ⟨by positivity, mul_le_mul_of_nonneg_right hqq'.le ht_pos.le⟩)).intervalIntegrable)]
  simpa [mul_add, mul_assoc] using
    ((hpart1.add hpart2).const_mul (1 / 2)).congr_of_eventuallyEq heq_all

private lemma inner_sub_bound_of_opNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u ut ur w : E) {c : ℝ} (hc : 0 ≤ c) (hw : ‖w‖ ≤ c * ‖u‖) :
    ⟪ut, w⟫_ℝ ≤ (1 / 2) * c * (‖ut‖ ^ 2 + ‖ur‖ ^ 2 + ‖u‖ ^ 2) := by
  have h1 : ⟪ut, w⟫_ℝ ≤ ‖ut‖ * (c * ‖u‖) :=
    (real_inner_le_norm ut w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg ut))
  have h2 : ‖ut‖ * ‖u‖ ≤ (1 / 2) * (‖ut‖ ^ 2 + ‖ur‖ ^ 2 + ‖u‖ ^ 2) := by
    nlinarith [sq_nonneg (‖ut‖ - ‖u‖), sq_nonneg ‖ur‖]
  calc ⟪ut, w⟫_ℝ ≤ c * (‖ut‖ * ‖u‖) := by linarith
    _ ≤ c * ((1 / 2) * (‖ut‖ ^ 2 + ‖ur‖ ^ 2 + ‖u‖ ^ 2)) := mul_le_mul_of_nonneg_left h2 hc
    _ = (1 / 2) * c * (‖ut‖ ^ 2 + ‖ur‖ ^ 2 + ‖u‖ ^ 2) := by ring

private lemma abstract_energy_deriv_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u ut ur Bu : ℝ → E) (gradDens energyDens : ℝ → ℝ)
    {q α b opB M_st : ℝ} (hα : 0 < α) (hαb : α ≤ b) (hopB : 0 ≤ opB)
    (hM_st0 : 0 ≤ M_st) (hUt_α : ‖ut α‖ ≤ M_st) (hUr_α : ‖ur α‖ ≤ M_st)
    (hBu : ∀ r ∈ Icc α b, ‖Bu r‖ ≤ opB * ‖u r‖)
    (henergy_def : ∀ r : ℝ, energyDens r = (‖ut r‖ ^ 2 + ‖ur r‖ ^ 2 + ‖u r‖ ^ 2) * r ^ 3)
    (hibp : (1 / 2) * (∫ r in α..b, gradDens r) =
      ⟪ut b, ur b⟫_ℝ * b ^ 3 - ⟪ut α, ur α⟫_ℝ * α ^ 3 +
      ∫ r in α..b, ⟪ut r, u r - Bu r⟫_ℝ * r ^ 3)
    (hbnd : ⟪ut b, ur b⟫_ℝ * b ^ 3 + (1 / 2) * q * energyDens b ≤ 0)
    (hrem_int : IntervalIntegrable (fun r ↦ ⟪ut r, u r - Bu r⟫_ℝ * r ^ 3) volume α b)
    (henergy_int : IntervalIntegrable energyDens volume α b) :
    (1 / 2) * (∫ r in α..b, gradDens r) + (1 / 2) * q * energyDens b ≤
      (1 + opB) * ((1 / 2) * ∫ r in α..b, energyDens r) + M_st ^ 2 * α ^ 3 := by
  have hα_err : -⟪ut α, ur α⟫_ℝ * α ^ 3 ≤ M_st ^ 2 * α ^ 3 :=
    mul_le_mul_of_nonneg_right ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hUt_α hUr_α (norm_nonneg _) hM_st0).trans_eq (sq M_st).symm)))
      (pow_nonneg hα.le 3)
  have hint_le : (∫ r in α..b, ⟪ut r, u r - Bu r⟫_ℝ * r ^ 3) ≤
      (1 + opB) * ((1 / 2) * ∫ r in α..b, energyDens r) := by
    have hpt : ∀ r ∈ Icc α b,
        ⟪ut r, u r - Bu r⟫_ℝ * r ^ 3 ≤ (1 / 2) * (1 + opB) * energyDens r := fun r hr ↦ by
      have hdiff_n : ‖u r - Bu r‖ ≤ (1 + opB) * ‖u r‖ :=
        (norm_sub_le _ _).trans ((add_le_add_right (hBu r hr) _).trans_eq (by ring))
      have hcs := inner_sub_bound_of_opNorm (u r) (ut r) (ur r) (u r - Bu r) (by positivity) hdiff_n
      rw [henergy_def r]
      calc ⟪ut r, u r - Bu r⟫_ℝ * r ^ 3
          ≤ ((1 / 2) * (1 + opB) * (‖ut r‖ ^ 2 + ‖ur r‖ ^ 2 + ‖u r‖ ^ 2)) * r ^ 3 :=
            mul_le_mul_of_nonneg_right hcs (pow_nonneg (lt_of_lt_of_le hα hr.1).le 3)
        _ = (1 / 2) * (1 + opB) * ((‖ut r‖ ^ 2 + ‖ur r‖ ^ 2 + ‖u r‖ ^ 2) * r ^ 3) := by ring
    calc (∫ r in α..b, ⟪ut r, u r - Bu r⟫_ℝ * r ^ 3)
        ≤ ∫ r in α..b, (1 / 2) * (1 + opB) * energyDens r :=
          intervalIntegral.integral_mono_on hαb hrem_int (henergy_int.const_mul _) hpt
      _ = (1 + opB) * ((1 / 2) * ∫ r in α..b, energyDens r) := by
          rw [intervalIntegral.integral_const_mul]; ring
  linarith

private lemma darboux_energy_vanishes {G : ℝ × ℝ → ℂ} {C q T : ℝ} (hC : 0 < C)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T)
    (havg : ∀ x : ℝ, ∀ t > 0,
      ∫ p in upperHalfPlaneDisk x t (q * t), G p ∂upperHalfPlaneMeasure = 0)
    (hbounds : HalfPlaneBounds G C) {K : 𝓢(ℝ, ℂ)}
    (hband : ∀ t > 0, ∀ x : ℝ, ∫ y : ℝ, K (x - y) * G (y, t) = partialX (partialX G) (x, t)) :
    ∀ r ∈ Ioo (0 : ℝ) (q * T), avgU G T r = 0 := by
  let B : WeightedLineL2 →L[ℂ] WeightedLineL2 := schwartzWeightedConvCLM K
  let C₀ : ℝ := 1 + ‖B‖; have hC₀ : 0 < C₀ := by positivity
  let eDens : ℝ → ℝ → ℝ := darbouxEnergyDens G
  let energy : ℝ → ℝ := fun t ↦ (1 / 2) * ∫ r in (0 : ℝ)..(q * t), eDens t r
  have hgronwall_seq : ∀ {s : ℝ}, 0 < s → s < T →
      Real.exp (-C₀ * T) * energy T ≤ Real.exp (-C₀ * s) * energy s := by
    intro s hs hsT
    obtain ⟨M_st, hM_st0, hM_st⟩ := avg_norms_uniform_bound hC hG hq0 hq1 hs hsT.le hbounds
    have hstep_alpha : ∀ {α : ℝ}, 0 < α → α < q * s →
        Real.exp (-C₀ * T) * ((1 / 2) * ∫ r in α..(q * T), eDens T r) - M_st ^ 2 * α ^ 3 * T ≤
        Real.exp (-C₀ * s) * ((1 / 2) * ∫ r in α..(q * s), eDens s r) - M_st ^ 2 * α ^ 3 * s := by
      intro α hα hαs
      let Eα : ℝ → ℝ := fun t ↦ (1 / 2) * ∫ r in α..(q * t), eDens t r
      let dEα : ℝ → ℝ := fun t ↦
        (1 / 2) * (∫ r in α..(q * t), darbouxGradDens G t r) + (1 / 2) * q * eDens t (q * t)
      have hEα_deriv : ∀ t₀ ∈ Icc s T, HasDerivAt Eα (dEα t₀) t₀ := fun t₀ ht₀ ↦
        hasDerivAt_darbouxEnergy_alpha hC hG hq0 hq1 hα (lt_of_lt_of_le hs ht₀.1)
          (lt_of_lt_of_le hαs (mul_le_mul_of_nonneg_left ht₀.1 hq0.le)) hbounds
      have hdEα_le : ∀ t₀ ∈ Icc s T, dEα t₀ ≤ C₀ * Eα t₀ + M_st ^ 2 * α ^ 3 := by
        intro t₀ ht₀; have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hs ht₀.1
        have hαq₀ : α ≤ q * t₀ := hαs.le.trans (mul_le_mul_of_nonneg_left ht₀.1 hq0.le)
        obtain ⟨_, hUt_α, hUr_α, _⟩ := hM_st t₀ ht₀ α hα hαq₀
        have hc : ContinuousOn (fun r ↦ ⟪avgUt G t₀ r, avgU G t₀ r - avgUxx G t₀ r⟫_ℝ * r ^ 3)
            (Icc α (q * t₀)) := fun r hr ↦ by
          have hr0 : 0 < r := lt_of_lt_of_le hα hr.1
          obtain ⟨_, _, hc5⟩ := continuousAt_second_order_r hC hG hq0 hq1 ht₀_pos hr0 hr.2 hbounds
          exact (((hasDerivAt_avgUt_r hC hG hq0 hq1 ht₀_pos hr0 hr.2 hbounds).continuousAt.inner
            ((hasDerivAt_avgU_r hC hG hq0 hq1 ht₀_pos hr0 hr.2 hbounds).continuousAt.sub hc5)).mul
            (continuousAt_id.pow 3)).continuousWithinAt
        have hrem_int : IntervalIntegrable
            (fun r ↦ ⟪avgUt G t₀ r, avgU G t₀ r - B (avgU G t₀ r)⟫_ℝ * r ^ 3)
            volume α (q * t₀) := by
          refine ((hc.mono (by rw [uIcc_of_le hαq₀])).intervalIntegrable).congr_ae
            (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ ?_)
          rw [uIoc_of_le hαq₀] at hr; dsimp only
          rw [conv_avgU_eq_avgUxx K hC hG hq0 hq1 ht₀_pos (lt_trans hα hr.1) hr.2 hbounds hband]
        exact abstract_energy_deriv_bound (avgU G t₀) (avgUt G t₀) (avgUr G t₀)
          (fun r ↦ B (avgU G t₀ r)) (darbouxGradDens G t₀) (darbouxEnergyDens G t₀)
          hα hαq₀ (norm_nonneg B) hM_st0 hUt_α hUr_α (fun r _ ↦ B.le_opNorm _) (fun _ ↦ rfl)
          (darbouxEnergy_ibp hC hG hq0 hq1 ht₀_pos hα hαq₀ hbounds hband)
          (darbouxEnergy_bnd_nonpos hC hG hq0 hq1 ht₀_pos havg hbounds) hrem_int
          (intervalIntegrable_darbouxEnergyDens hC hG hq0 hq1 ht₀_pos hα.le hαq₀ le_rfl hbounds)
      let Fα : ℝ → ℝ := fun t ↦ Real.exp (-C₀ * t) * Eα t - M_st ^ 2 * α ^ 3 * t
      let dFα : ℝ → ℝ := fun t ↦ Real.exp (-C₀ * t) * (dEα t - C₀ * Eα t) - M_st ^ 2 * α ^ 3
      have hFα_deriv : ∀ t₀ ∈ Icc s T, HasDerivAt Fα (dFα t₀) t₀ := fun t₀ ht₀ ↦ by
        have hexp : HasDerivAt (fun t ↦ Real.exp (-C₀ * t)) (Real.exp (-C₀ * t₀) * (-C₀)) t₀ := by
          simpa [Function.comp_def, mul_one] using
            (Real.hasDerivAt_exp (-C₀ * t₀)).comp t₀ ((hasDerivAt_id t₀).const_mul (-C₀))
        have hlin : HasDerivAt (fun t : ℝ ↦ M_st ^ 2 * α ^ 3 * t) (M_st ^ 2 * α ^ 3) t₀ := by
          simpa using (hasDerivAt_id t₀).const_mul (M_st ^ 2 * α ^ 3)
        convert (hexp.mul (hEα_deriv t₀ ht₀)).sub hlin using 1; dsimp only [dFα]; ring
      have hFα_anti : AntitoneOn Fα (Icc s T) := antitoneOn_of_deriv_nonpos (convex_Icc s T)
        (fun t ht ↦ (hFα_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hFα_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht_mem : t ∈ Icc s T := interior_subset ht
          rw [(hFα_deriv t ht_mem).deriv]; dsimp only [dFα]
          have hexp_le : Real.exp (-C₀ * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [lt_of_lt_of_le hs ht_mem.1])
          have h1 := mul_le_mul_of_nonneg_left (show dEα t - C₀ * Eα t ≤ M_st ^ 2 * α ^ 3 by
            linarith [hdEα_le t ht_mem]) (Real.exp_pos (-C₀ * t)).le
          have h2 := mul_le_mul_of_nonneg_right hexp_le (show 0 ≤ M_st ^ 2 * α ^ 3 by positivity)
          linarith
      exact hFα_anti ⟨le_rfl, hsT.le⟩ ⟨hsT.le, le_rfl⟩ hsT.le
    let αn : ℕ → ℝ := fun n ↦ (q * s) / (n + 2 : ℝ)
    have hαn_pos : ∀ n, 0 < αn n := fun n ↦ div_pos (mul_pos hq0 hs) (by positivity)
    have hαn_lt : ∀ n, αn n < q * s := fun n ↦ by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hq0 hs, Nat.cast_nonneg (α := ℝ) n]
    have hαn_tendsto : Tendsto αn atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrhs_le : ∀ n, Real.exp (-C₀ * s) * ((1 / 2) * ∫ r in (αn n)..(q * s), eDens s r) -
        M_st ^ 2 * (αn n) ^ 3 * s ≤ Real.exp (-C₀ * s) * energy s := fun n ↦ by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_darbouxEnergyDens hC hG hq0 hq1 hs le_rfl (hαn_pos n).le
          (hαn_lt n).le hbounds)
        (intervalIntegrable_darbouxEnergyDens hC hG hq0 hq1 hs (hαn_pos n).le
          (hαn_lt n).le le_rfl hbounds)
      have hnonneg0 : 0 ≤ ∫ r in (0 : ℝ)..(αn n), eDens s r :=
        intervalIntegral.integral_nonneg (hαn_pos n).le
          fun r hr ↦ darbouxEnergyDens_nonneg G s r hr.1
      have h1 := mul_le_mul_of_nonneg_left (show (1 / 2) * ∫ r in (αn n)..(q * s), eDens s r ≤
        energy s by dsimp only [energy]; linarith) (Real.exp_pos (-C₀ * s)).le
      have h2 : 0 ≤ M_st ^ 2 * (αn n) ^ 3 * s := by positivity
      linarith
    obtain ⟨MT_e, hMT_e⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_darbouxEnergyDens hC hG hq0 hq1 hT hbounds)
    have htail_zero : Tendsto (fun n ↦ ∫ r in (0 : ℝ)..(αn n), eDens T r) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := MT_e)).mul hαn_tendsto)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
      have hαT : αn n ≤ q * T := (hαn_lt n).le.trans (mul_le_mul_of_nonneg_left hsT.le hq0.le)
      have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (C := MT_e)
        (a := (0 : ℝ)) (b := αn n) fun r hr ↦ by
          rw [uIoc_of_le (hαn_pos n).le] at hr; exact hMT_e r ⟨hr.1.le, hr.2.trans hαT⟩
      rwa [sub_zero, abs_of_pos (hαn_pos n)] at hbnd
    have hint_tendsto : Tendsto (fun n ↦ ∫ r in (αn n)..(q * T), eDens T r) atTop
        (𝓝 (∫ r in (0 : ℝ)..(q * T), eDens T r)) := by
      have heq_seq : (fun n ↦ (∫ r in (0 : ℝ)..(q * T), eDens T r) -
          (∫ r in (0 : ℝ)..(αn n), eDens T r)) = fun n ↦ ∫ r in (αn n)..(q * T), eDens T r := by
        ext n
        have hαT : αn n ≤ q * T := (hαn_lt n).le.trans (mul_le_mul_of_nonneg_left hsT.le hq0.le)
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_darbouxEnergyDens hC hG hq0 hq1 hT le_rfl (hαn_pos n).le hαT hbounds)
          (intervalIntegrable_darbouxEnergyDens hC hG hq0 hq1 hT (hαn_pos n).le hαT le_rfl hbounds)
        linarith
      rw [← heq_seq]; simpa using tendsto_const_nhds.sub htail_zero
    have hlhs_tendsto : Tendsto (fun n ↦
        Real.exp (-C₀ * T) * ((1 / 2) * ∫ r in (αn n)..(q * T), eDens T r) -
          M_st ^ 2 * (αn n) ^ 3 * T) atTop
        (𝓝 (Real.exp (-C₀ * T) * ((1 / 2) * ∫ r in (0 : ℝ)..(q * T), eDens T r) - 0)) :=
      ((tendsto_const_nhds (x := Real.exp (-C₀ * T))).mul
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hint_tendsto)).sub
        (by simpa using ((tendsto_const_nhds (x := M_st ^ 2)).mul (hαn_tendsto.pow 3)).mul_const T :
          Tendsto (fun n ↦ M_st ^ 2 * (αn n) ^ 3 * T) atTop (𝓝 0))
    simpa [energy] using le_of_tendsto hlhs_tendsto (Eventually.of_forall fun n ↦
      (hstep_alpha (hαn_pos n) (hαn_lt n)).trans (hrhs_le n))
  obtain ⟨M₁, hM₁0, hM₁⟩ := avg_first_order_bound hC hG hq0 hq1 hbounds
  have henergy_small : ∀ s ∈ Ioc (0 : ℝ) 1, energy s ≤ (3 * M₁ ^ 2 * q ^ 4 / 8) * s ^ 2 := by
    intro s hs; have hs_pos : 0 < s := hs.1
    have hpt : ∀ r ∈ Icc (0 : ℝ) (q * s),
        eDens s r ≤ (3 * M₁ ^ 2 * s⁻¹ ^ 2) * r ^ 3 := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with h0 | hr0
      · rw [← h0]; simp [eDens, darbouxEnergyDens]
      · obtain ⟨hU, hUt, hUr⟩ := hM₁ s hs r hr0 hr.2
        exact mul_le_mul_of_nonneg_right (by
          nlinarith [norm_nonneg (avgUt G s r), norm_nonneg (avgUr G s r), norm_nonneg (avgU G s r),
            mul_nonneg hM₁0 (inv_nonneg.mpr hs_pos.le)]) (pow_nonneg hr.1 3)
    have hmono := intervalIntegral.integral_mono_on (mul_pos hq0 hs_pos).le
      (intervalIntegrable_darbouxEnergyDens hC hG hq0 hq1 hs_pos le_rfl
        (mul_pos hq0 hs_pos).le le_rfl hbounds)
      (((continuous_pow 3).intervalIntegrable 0 (q * s)).const_mul _) hpt
    rw [intervalIntegral.integral_const_mul, integral_pow] at hmono; norm_num at hmono
    dsimp only [energy]; have hs_ne : s ≠ 0 := hs_pos.ne'
    have hrew : (1 / 2) * (3 * M₁ ^ 2 * (s ^ 2)⁻¹ * ((q * s) ^ 4 / 4)) =
        (3 * M₁ ^ 2 * q ^ 4 / 8) * s ^ 2 := by field_simp [hs_ne]; ring
    linarith
  let sn : ℕ → ℝ := fun n ↦ min (T / 2) 1 / (n + 2 : ℝ)
  have hsn_pos : ∀ n, 0 < sn n := fun n ↦ div_pos (lt_min (half_pos hT) zero_lt_one) (by positivity)
  have hsn_le_min : ∀ n, sn n ≤ min (T / 2) 1 := fun n ↦
    div_le_self (le_min (half_pos hT).le zero_le_one) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsn_tendsto : Tendsto sn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have henergy_T_le : Real.exp (-C₀ * T) * energy T ≤ 0 := by
    have hneg_le : 0 ≤ -(Real.exp (-C₀ * T) * energy T) := by
      refine le_of_tendsto (by simpa using
        ((tendsto_const_nhds (x := 3 * M₁ ^ 2 * q ^ 4 / 8)).mul (hsn_tendsto.pow 2)).neg)
        (Eventually.of_forall fun n ↦ ?_)
      have hnonneg_s : 0 ≤ energy (sn n) := mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg (mul_pos hq0 (hsn_pos n)).le
          fun r hr ↦ darbouxEnergyDens_nonneg G (sn n) r hr.1)
      have hbound_n : Real.exp (-C₀ * T) * energy T ≤ (3 * M₁ ^ 2 * q ^ 4 / 8) * (sn n) ^ 2 :=
        (hgronwall_seq (hsn_pos n) (lt_of_le_of_lt ((hsn_le_min n).trans (min_le_left _ _))
          (half_lt_self hT))).trans ((mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by nlinarith [hsn_pos n])) hnonneg_s).trans
          ((one_mul _).trans_le (henergy_small (sn n)
            ⟨hsn_pos n, (hsn_le_min n).trans (min_le_right _ _)⟩)))
      linarith
    linarith
  have henergy_T_nonneg : 0 ≤ energy T := mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg (mul_pos hq0 hT).le
      fun r hr ↦ darbouxEnergyDens_nonneg G T r hr.1)
  have hint_T_zero : ∫ r in (0 : ℝ)..(q * T), eDens T r = 0 := by
    have hle0 := nonpos_of_mul_nonpos_right henergy_T_le (Real.exp_pos (-C₀ * T))
    dsimp only [energy] at henergy_T_nonneg hle0; linarith
  have hae_zero : eDens T =ᵐ[volume.restrict (Ioc 0 (q * T))] 0 := by
    rw [intervalIntegral.integral_of_le (mul_pos hq0 hT).le] at hint_T_zero
    refine (integral_eq_zero_iff_of_nonneg_ae ?_
      ((intervalIntegrable_darbouxEnergyDens hC hG hq0 hq1 hT le_rfl
        (mul_pos hq0 hT).le le_rfl hbounds).1)).mp hint_T_zero
    change ∀ᵐ r ∂volume.restrict (Ioc 0 (q * T)), 0 ≤ eDens T r
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun r hr ↦ darbouxEnergyDens_nonneg G T r hr.1.le
  intro r hr
  have hae_open : (Ioo 0 (q * T)).EqOn (eDens T) 0 := fun x hx ↦ by
    by_contra hne
    have hpos : 0 < eDens T x :=
      lt_of_le_of_ne (darbouxEnergyDens_nonneg G T x hx.1.le) (Ne.symm hne)
    have hmeas_pos := (((continuousOn_darbouxEnergyDens hC hG hq0 hq1 hT hbounds).mono
      Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi).measure_pos volume
      ⟨x, hx, hpos⟩
    have hae_ioo : ∀ᵐ y ∂volume, y ∈ Ioo 0 (q * T) → eDens T y = 0 := by
      rw [← ae_restrict_iff' measurableSet_Ioo]
      exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae_zero
    have hnull : volume {y | ¬ (y ∈ Ioo 0 (q * T) → eDens T y = 0)} = 0 := ae_iff.mp hae_ioo
    exact hmeas_pos.ne' (measure_mono_null (t := {y | ¬ (y ∈ Ioo 0 (q * T) → eDens T y = 0)})
      (fun y hy h_imp ↦ (h_imp hy.1).not_gt hy.2) hnull)
  have hr_eq := hae_open hr; dsimp only [eDens, darbouxEnergyDens] at hr_eq
  rcases mul_eq_zero.mp hr_eq with hsum0 | hr3_0
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖avgUt G T r‖, sq_nonneg ‖avgUr G T r‖, sq_nonneg ‖avgU G T r‖]))
  · exact absurd hr3_0 (pow_pos hr.1 3).ne'

end DarbouxUniqueness

/-- **Weighted $L^2$ Darboux-Energy Uniqueness**: If $G$ is smooth on the upper half-plane,
satisfies the horizontal/vertical derivative growth bounds, has $x$-second derivative realized by
convolution with a Schwartz kernel $K$, and has vanishing disk averages on $D(x, t, q t)$ for
all $x \in \mathbb{R}$ and $t > 0$, then $G \equiv 0$ on the upper half-plane. -/
theorem eq_zero_of_smooth_halfPlane_disk_avg_eq_zero {G : ℝ × ℝ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (havg : ∀ x : ℝ, ∀ t > 0,
      ∫ p in upperHalfPlaneDisk x t (q * t), G p ∂upperHalfPlaneMeasure = 0)
    (hbounds : ∃ C > 0, ∀ x : ℝ, ∀ t > 0,
      ‖G (x, t)‖ + ‖deriv (fun u ↦ G (u, t)) x‖ +
        ‖iteratedDeriv 2 (fun u ↦ G (u, t)) x‖ ≤ C ∧
      ‖deriv (fun v ↦ G (x, v)) t‖ ≤ C * (1 + |x|) / t ∧
      ‖deriv (fun v ↦ deriv (fun u ↦ G (u, v)) x) t‖ ≤ C * (1 + |x|) / t ∧
      ‖iteratedDeriv 2 (fun v ↦ G (x, v)) t‖ ≤ C * (1 + x ^ 2) / t ^ 2)
    (hband : ∃ K : 𝓢(ℝ, ℂ), ∀ t > 0, ∀ x : ℝ,
      ∫ y : ℝ, K (x - y) * G (y, t) = iteratedDeriv 2 (fun u ↦ G (u, t)) x) :
    ∀ x : ℝ, ∀ t > 0, G (x, t) = 0 := by
  obtain ⟨C, hC, hbounds'⟩ := hbounds; obtain ⟨K, hband'⟩ := hband
  have hband'' : ∀ t > 0, ∀ x : ℝ,
      ∫ y : ℝ, K (x - y) * G (y, t) = partialX (partialX G) (x, t) := fun t ht x ↦ by
    rw [hband' t ht x, iteratedDeriv_succ, iteratedDeriv_one]; rfl
  intro x₀ T hT
  have hU_zero := darboux_energy_vanishes hC hG hq0 hq1 hT havg hbounds' hband''
  let rn : ℕ → ℝ := fun n ↦ (q * T) / (n + 2 : ℝ)
  have hrn_pos : ∀ n, 0 < rn n := fun n ↦ div_pos (mul_pos hq0 hT) (by positivity)
  have hrn_lt : ∀ n, rn n < q * T := fun n ↦ by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hq0 hT, Nat.cast_nonneg (α := ℝ) n]
  have hrn_abs : ∀ n, |rn n| < T := fun n ↦ by rw [abs_of_pos (hrn_pos n)]; nlinarith [hrn_lt n]
  have hrn_tendsto : Tendsto rn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsh_rn : ∀ n (x : ℝ) (ab : ℝ × ℝ), ab ∈ unitOpenDisk →
      ‖G (x + rn n * ab.1, T + rn n * ab.2)‖ ≤ C * (1 + x ^ 2) := fun n x ab hab ↦
    (hbounds_shifted hC hq0 hq1 hT (by rw [abs_of_pos (hrn_pos n)]; exact (hrn_lt n).le)
      hbounds' (x := x) hab).1
  have hG_slice_cont : Continuous (fun x : ℝ ↦ G (x, T)) := continuous_iff_continuousAt.mpr fun x ↦
    (hG.continuousOn.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds
      (by rw [mem_upperHalfPlaneSet_iff]; exact hT))).tendsto.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ T)).continuousAt.tendsto
  have hG_slice_bound : ∀ x : ℝ, ‖G (x, T)‖ ≤ C * (1 + x ^ 2) := fun x ↦ by
    have h1 := (hbounds' x T hT).1
    have h2 : ‖G (x, T)‖ ≤ C := by
      linarith [norm_nonneg (deriv (fun u ↦ G (u, T)) x),
        norm_nonneg (iteratedDeriv 2 (fun u ↦ G (u, T)) x)]
    nlinarith [sq_nonneg x]
  let F : ℕ → ℝ → ℂ := fun n x ↦ weightedDiskAvgFun (fun _ ↦ 1) G x T (rn n)
  let f : ℝ → ℂ := fun x ↦ G (x, T)
  have hf_meas : AEStronglyMeasurable f volume := hG_slice_cont.aestronglyMeasurable
  have hlim := tendsto_toWeightedLineL2_of_dominated
    (fun n ↦ (continuous_weightedDiskAvgFun_x continuous_const hG.continuousOn
      (hrn_abs n)).aestronglyMeasurable) hf_meas
    (fun n x ↦ norm_weightedDiskAvgFun_le (w := fun _ ↦ (1 : ℂ)) zero_le_one
      (fun _ _ ↦ by norm_num) (hsh_rn n x))
    (fun x ↦ by
      have hf_rew : f x = (Real.pi : ℂ)⁻¹ * ∫ _ in unitOpenDisk, (1 : ℂ) * G (x, T) := by
        rw [setIntegral_const, Measure.real, volume_unitOpenDisk,
          ENNReal.toReal_ofReal Real.pi_pos.le, one_mul, Complex.real_smul, ← mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]
      rw [hf_rew]
      change Tendsto (fun n ↦ (Real.pi : ℂ)⁻¹ * ∫ ab in unitOpenDisk,
          (1 : ℂ) * G (x + rn n * ab.1, T + rn n * ab.2)) atTop
        (𝓝 ((Real.pi : ℂ)⁻¹ * ∫ _ in unitOpenDisk, (1 : ℂ) * G (x, T)))
      refine tendsto_const_nhds.mul ?_
      refine tendsto_integral_of_dominated_convergence (fun _ : ℝ × ℝ ↦ (1 * C) * (1 + x ^ 2))
        (fun n ↦ (integrableOn_weightedDiskAvgFun continuous_const hG.continuousOn
          (hrn_abs n) x).aestronglyMeasurable)
        (integrableOn_const (by rw [volume_unitOpenDisk]; exact ENNReal.ofReal_ne_top))
        (fun n ↦ ?_) ?_
      · rw [ae_restrict_iff' measurableSet_unitOpenDisk]
        refine Eventually.of_forall fun ab hab ↦ ?_
        rw [norm_mul, norm_one, one_mul, one_mul]; exact hsh_rn n x ab hab
      · rw [ae_restrict_iff' measurableSet_unitOpenDisk]
        refine Eventually.of_forall fun ab _ ↦ tendsto_const_nhds.mul ?_
        have hlin : Continuous fun r : ℝ ↦ (x + r * ab.1, T + r * ab.2) := by fun_prop
        have h1 : ContinuousAt G (x, T) :=
          hG.continuousOn.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds
            (by rw [mem_upperHalfPlaneSet_iff]; exact hT))
        have h2 : Tendsto (fun r : ℝ ↦ G (x + r * ab.1, T + r * ab.2)) (𝓝 0) (𝓝 (G (x, T))) := by
          have hlim0 := h1.tendsto.comp (by simpa using (hlin.continuousAt (x := 0)).tendsto)
          exact hlim0
        exact h2.comp hrn_tendsto)
  have hseq_zero : (fun n ↦ toWeightedLineL2 (F n)) = fun _ ↦ 0 :=
    funext fun n ↦ hU_zero (rn n) ⟨hrn_pos n, hrn_lt n⟩
  rw [hseq_zero] at hlim
  have hf_lp_zero : toWeightedLineL2 f = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hae_w : f =ᵐ[halfPlaneWeightMeasure] 0 := by
    filter_upwards [toWeightedLineL2_coeFn_ae (memLp_weighted_of_poly_bound hf_meas hG_slice_bound),
      Lp.coeFn_zero ℂ 2 halfPlaneWeightMeasure] with x hx1 hx2
    rw [← hx1, hf_lp_zero, hx2]
  exact congr_fun ((Continuous.ae_eq_iff_eq volume hG_slice_cont continuous_const).mp
    (volume_absolutelyContinuous_halfPlaneWeightMeasure hae_w)) x₀

end Papers.arxiv_2609_24614
