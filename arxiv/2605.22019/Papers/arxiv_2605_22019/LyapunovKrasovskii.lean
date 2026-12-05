module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, "Stability Analysis of
   Pantograph Delay Differential Equations", arXiv:2605.22019, https://arxiv.org/abs/2605.22019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_22019.PantographEquation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov--Krasovskii Stability, Region 1 Asymptotic Stability, and Boundary Analysis

Formalization of the Lyapunov--Krasovskii asymptotic stability theorem for the scalar pantograph
equation $\dot{x}(t) = a x(t) + b x(qt)$ ($0 < q < 1$), the proof of the full Region 1 asymptotic
stability conjecture ($a < 0$, $a < b < -a$, $0 < q < 1$), the critical boundary $b = -a$
(Lyapunov stable but not asymptotically stable), and explicit Region 1 stability witnesses.

## Main declarations

- **Lyapunov--Krasovskii functional and matrix**: `Pantograph.lyapunovKrasovskii`,
  `Pantograph.lyapunovKrasovskii_def`, `Pantograph.lyapunovKrasovskii_apply`,
  `Pantograph.lyapunovKrasovskii_zero`, `Pantograph.sq_le_lyapunovKrasovskii`,
  `Pantograph.lyapunovMatrix`, `Pantograph.lyapunovMatrix_def`,
  `Pantograph.lyapunovMatrix_isSymm`, `Pantograph.det_lyapunovMatrix_eq`,
  `Pantograph.dotProduct_lyapunovMatrix_mulVec`,
  `Pantograph.hasDerivWithinAt_lyapunovKrasovskii`, `Pantograph.lyapunovMatrix_neg_def`,
  `Pantograph.pantograph_asympStable_of_lyapunovKrasovskii`.
- **Full Region 1 asymptotic stability**: `Pantograph.abs_le_initial_of_abs_lt_neg`,
  `Pantograph.pantograph_asympStable_of_abs_lt_neg`.
- **Boundary $b = -a$ and parameter witnesses**: `Pantograph.pantographSeries_neg_self`,
  `Pantograph.isLyapunovStable_neg_self`, `Pantograph.not_isAsympStable_neg_self`,
  `Pantograph.asympStable_fig6_witness`, `Pantograph.asympStable_fig7_witness`,
  `Pantograph.asympStable_fig8_witness`.

## Source correspondence

- `main.tex` (`arXiv:2605.22019`):
  - Section 2.3, `\label{LyTh}` (lines 140--221): `Pantograph.lyapunovKrasovskii`,
    `Pantograph.lyapunovMatrix`, `Pantograph.hasDerivWithinAt_lyapunovKrasovskii`,
    `Pantograph.lyapunovMatrix_neg_def`,
    `Pantograph.pantograph_asympStable_of_lyapunovKrasovskii`.
  - Section 2.3 Note (line 223), Section 2.5.2 Region 1 (line 306), Section 4 (line 544):
    `Pantograph.abs_le_initial_of_abs_lt_neg`,
    `Pantograph.pantograph_asympStable_of_abs_lt_neg`,
    `Pantograph.pantographSeries_neg_self`, `Pantograph.isLyapunovStable_neg_self`,
    `Pantograph.not_isAsympStable_neg_self`.
  - Section 2.5.1--2.5.2, `\label{f08}` (lines 297, 319, 324):
    `Pantograph.asympStable_fig6_witness`, `Pantograph.asympStable_fig7_witness`,
    `Pantograph.asympStable_fig8_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Matrix Set Topology

namespace Pantograph

/-! ### 1. Lyapunov--Krasovskii Functional and Matrix -/

section LyapunovKrasovskii

/-- The Lyapunov--Krasovskii functional
$V(x)(t) = x(t)^2 + \mu \int_{qt}^{t} x(s)^2\,ds$ for the scalar pantograph equation. -/
noncomputable def lyapunovKrasovskii (μ q : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t ^ 2 + μ * ∫ s in (q * t)..t, x s ^ 2

lemma lyapunovKrasovskii_def (μ q : ℝ) (x : ℝ → ℝ) :
    lyapunovKrasovskii μ q x = fun t ↦ x t ^ 2 + μ * ∫ s in (q * t)..t, x s ^ 2 :=
  rfl

@[simp, grind =]
lemma lyapunovKrasovskii_apply (μ q : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    lyapunovKrasovskii μ q x t = x t ^ 2 + μ * ∫ s in (q * t)..t, x s ^ 2 :=
  rfl

/-- At $t = 0$, the Lyapunov--Krasovskii functional reduces to $x(0)^2$. -/
lemma lyapunovKrasovskii_zero (μ q : ℝ) (x : ℝ → ℝ) :
    lyapunovKrasovskii μ q x 0 = x 0 ^ 2 := by
  simp

/-- For $\mu \ge 0$, $q \le 1$, and $t \ge 0$, the squared state is bounded above by the
Lyapunov--Krasovskii functional. -/
lemma sq_le_lyapunovKrasovskii {μ q : ℝ} (hμ : 0 ≤ μ) (hq : q ≤ 1) (x : ℝ → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    x t ^ 2 ≤ lyapunovKrasovskii μ q x t := by
  rw [lyapunovKrasovskii_apply]
  have hqt : q * t ≤ t := mul_le_of_le_one_left ht hq
  have hint : 0 ≤ ∫ s in (q * t)..t, x s ^ 2 :=
    intervalIntegral.integral_nonneg hqt fun s _ ↦ sq_nonneg (x s)
  linarith [mul_nonneg hμ hint]

/-- Symmetric $2 \times 2$ matrix
$\begin{bmatrix} 2a + \mu & b \\ b & -\mu q \end{bmatrix}$ associated with the derivative of the
Lyapunov--Krasovskii functional along pantograph trajectories. -/
def lyapunovMatrix (a b μ q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * a + μ, b], ![b, -(μ * q)]]

lemma lyapunovMatrix_def (a b μ q : ℝ) :
    lyapunovMatrix a b μ q = Matrix.of ![![2 * a + μ, b], ![b, -(μ * q)]] :=
  rfl

/-- The Lyapunov--Krasovskii matrix `lyapunovMatrix a b μ q` is symmetric. -/
lemma lyapunovMatrix_isSymm (a b μ q : ℝ) : (lyapunovMatrix a b μ q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant formula for `lyapunovMatrix a b μ q`. -/
lemma det_lyapunovMatrix_eq (a b μ q : ℝ) :
    (lyapunovMatrix a b μ q).det = -(2 * a + μ) * (μ * q) - b ^ 2 := by
  rw [lyapunovMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Quadratic form expansion for `lyapunovMatrix a b μ q`. -/
lemma dotProduct_lyapunovMatrix_mulVec (a b μ q u v : ℝ) :
    ![u, v] ⬝ᵥ (lyapunovMatrix a b μ q *ᵥ ![u, v]) =
      (2 * a + μ) * u ^ 2 + 2 * b * u * v - μ * q * v ^ 2 := by
  rw [lyapunovMatrix_def]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma hasDerivWithinAt_integral_sq {x : ℝ → ℝ} (hx : ContinuousOn x (Set.Ici 0))
    {v : ℝ} (hv0 : 0 ≤ v) :
    HasDerivWithinAt (fun w ↦ ∫ s in (0 : ℝ)..w, x s ^ 2) (x v ^ 2) (Set.Ici 0) v := by
  have hf_cont : ContinuousOn (fun s ↦ x s ^ 2) (Set.Ici 0) := hx.pow 2
  have hInt : IntervalIntegrable (fun s ↦ x s ^ 2) volume 0 v :=
    (hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hv0
  rcases hv0.eq_or_lt with rfl | hv_pos
  · refine intervalIntegral.integral_hasDerivWithinAt_right hInt ?_ ?_
    · exact (hf_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi 0
    · exact (hf_cont 0 le_rfl).mono Set.Ioi_subset_Ici_self
  · have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 v := Ioi_mem_nhds hv_pos
    have hf_ioi : ContinuousOn (fun s ↦ x s ^ 2) (Set.Ioi 0) :=
      hf_cont.mono Set.Ioi_subset_Ici_self
    have hcontAt : ContinuousAt (fun s ↦ x s ^ 2) v := hf_ioi.continuousAt hmem
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ x s ^ 2) (𝓝 v) :=
      hf_ioi.stronglyMeasurableAtFilter isOpen_Ioi v hv_pos
    exact (intervalIntegral.integral_hasDerivAt_right hInt hmeas hcontAt).hasDerivWithinAt

/-- Derivative of `lyapunovKrasovskii μ q x` within $[0, \infty)$ along any pantograph solution
for $0 \le q \le 1$. -/
theorem hasDerivWithinAt_lyapunovKrasovskii {a b μ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {x : ℝ → ℝ} (hx : IsPantographSol a b q x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (lyapunovKrasovskii μ q x)
      (![x t, x (q * t)] ⬝ᵥ (lyapunovMatrix a b μ q *ᵥ ![x t, x (q * t)])) (Set.Ici 0) t := by
  have hx_cont : ContinuousOn x (Set.Ici 0) := hx.continuousOn_Ici
  have hf_cont : ContinuousOn (fun s ↦ x s ^ 2) (Set.Ici 0) := hx_cont.pow 2
  let T : ℝ := t + 1
  have hT_nonneg : 0 ≤ T := by linarith
  have hf_int_T : IntervalIntegrable (fun s ↦ x s ^ 2) volume 0 T :=
    (hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT_nonneg
  let F : ℝ → ℝ := fun w ↦ ∫ s in (0 : ℝ)..w, x s ^ 2
  let G : ℝ → ℝ := fun u ↦ x u ^ 2 + μ * (F u - F (q * u))
  have h_eq : lyapunovKrasovskii μ q x =ᶠ[𝓝[Set.Ici 0] t] G := by
    have hIio : Set.Iio T ∈ 𝓝 t := Iio_mem_nhds (lt_add_one t)
    filter_upwards [nhdsWithin_le_nhds hIio, self_mem_nhdsWithin] with u huT hu0
    have hqu0 : 0 ≤ q * u := mul_nonneg hq0 hu0
    have hqu_le : q * u ≤ u := mul_le_of_le_one_left hu0 hq1
    have hqu_mem : q * u ∈ Set.uIcc (0 : ℝ) T :=
      Set.mem_uIcc_of_le hqu0 (hqu_le.trans huT.le)
    have hu_uicc : u ∈ Set.uIcc (0 : ℝ) T := Set.mem_uIcc_of_le hu0 huT.le
    have h1 : IntervalIntegrable (fun s ↦ x s ^ 2) volume 0 (q * u) :=
      hf_int_T.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hqu_mem)
    have h2 : IntervalIntegrable (fun s ↦ x s ^ 2) volume (q * u) u :=
      hf_int_T.mono_set (Set.uIcc_subset_uIcc hqu_mem hu_uicc)
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [lyapunovKrasovskii_apply]
    dsimp only [G, F]
    rw [← hadj, add_sub_cancel_left]
  have hG_at_t : lyapunovKrasovskii μ q x t = G t := h_eq.eq_of_nhdsWithin ht
  have hF_t : HasDerivWithinAt F (x t ^ 2) (Set.Ici 0) t :=
    hasDerivWithinAt_integral_sq hx_cont ht
  have hqt0 : 0 ≤ q * t := mul_nonneg hq0 ht
  have hF_qt : HasDerivWithinAt F (x (q * t) ^ 2) (Set.Ici 0) (q * t) :=
    hasDerivWithinAt_integral_sq hx_cont hqt0
  have hq_lin : HasDerivWithinAt (fun u ↦ q * u) q (Set.Ici 0) t := by
    have h := ((hasDerivAt_id t).const_mul q).hasDerivWithinAt (s := Set.Ici 0)
    simpa only [id_eq, mul_one] using h
  have hMaps : MapsTo (fun u ↦ q * u) (Set.Ici 0) (Set.Ici 0) :=
    fun u hu ↦ mul_nonneg hq0 hu
  have hF_comp : HasDerivWithinAt (fun u ↦ F (q * u)) (x (q * t) ^ 2 * q) (Set.Ici 0) t :=
    hF_qt.comp t hq_lin hMaps
  have hx_sq : HasDerivWithinAt (fun u ↦ x u ^ 2)
      (2 * x t * (a * x t + b * x (q * t))) (Set.Ici 0) t := by
    convert (hx.hasDerivWithinAt ht).pow 2 using 1
    ring
  have hG_deriv : HasDerivWithinAt G
      (2 * x t * (a * x t + b * x (q * t)) + μ * (x t ^ 2 - x (q * t) ^ 2 * q)) (Set.Ici 0) t :=
    hx_sq.add ((hF_t.sub hF_comp).const_mul μ)
  have hderiv_eq : 2 * x t * (a * x t + b * x (q * t)) + μ * (x t ^ 2 - x (q * t) ^ 2 * q) =
      ![x t, x (q * t)] ⬝ᵥ (lyapunovMatrix a b μ q *ᵥ ![x t, x (q * t)]) := by
    rw [dotProduct_lyapunovMatrix_mulVec]
    ring
  rw [← hderiv_eq]
  exact hG_deriv.congr_of_eventuallyEq h_eq hG_at_t

/-- For $a < 0$ and $b^2 / a^2 < q$, choosing $\mu = -a$ makes `lyapunovMatrix a b (-a) q`
strictly negative definite with spectral gap $\lambda = \frac{a^2 q - b^2}{-a(1 + q)} > 0$. -/
theorem lyapunovMatrix_neg_def {a b q : ℝ} (ha : a < 0) (hq : b ^ 2 / a ^ 2 < q) :
    0 < (a ^ 2 * q - b ^ 2) / (-a * (1 + q)) ∧
      ∀ u v : ℝ,
        ![u, v] ⬝ᵥ (lyapunovMatrix a b (-a) q *ᵥ ![u, v]) ≤
          -((a ^ 2 * q - b ^ 2) / (-a * (1 + q))) * (u ^ 2 + v ^ 2) := by
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne
  have hq_pos : 0 < q := lt_of_le_of_lt (div_nonneg (sq_nonneg b) ha2_pos.le) hq
  have hnum_pos : 0 < a ^ 2 * q - b ^ 2 := by
    have hmul : b ^ 2 < q * a ^ 2 := (div_lt_iff₀ ha2_pos).mp hq
    linarith
  have h1q_pos : 0 < 1 + q := by linarith
  have hden_pos : 0 < -a * (1 + q) := mul_pos (neg_pos.mpr ha) h1q_pos
  let lam : ℝ := (a ^ 2 * q - b ^ 2) / (-a * (1 + q))
  have hlam_pos : 0 < lam := div_pos hnum_pos hden_pos
  refine ⟨hlam_pos, fun u v ↦ ?_⟩
  rw [dotProduct_lyapunovMatrix_mulVec]
  let A : ℝ := -a - lam
  let C : ℝ := -a * q - lam
  have hA_eq : A = (a ^ 2 + b ^ 2) / (-a * (1 + q)) := by
    dsimp only [A, lam]
    field_simp [ha.ne, h1q_pos.ne']
    ring
  have hA_pos : 0 < A := by
    rw [hA_eq]
    exact div_pos (by positivity) hden_pos
  have hAC : A * C - b ^ 2 = lam ^ 2 := by
    dsimp only [A, C, lam]
    field_simp [ha.ne, h1q_pos.ne']
    ring
  have hquad_mul : A * (A * u ^ 2 - 2 * b * u * v + C * v ^ 2) =
      (A * u - b * v) ^ 2 + lam ^ 2 * v ^ 2 := by
    rw [← hAC]
    ring
  have hquad_nonneg : 0 ≤ A * u ^ 2 - 2 * b * u * v + C * v ^ 2 := by
    have hprod_nonneg : 0 ≤ A * (A * u ^ 2 - 2 * b * u * v + C * v ^ 2) := by
      rw [hquad_mul]
      positivity
    exact nonneg_of_mul_nonneg_right hprod_nonneg hA_pos
  dsimp only [A, C] at hquad_nonneg
  linarith

private lemma barbalat_sq_tendsto_zero {x : ℝ → ℝ} {L B : ℝ} (hL : 0 ≤ L)
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hlip : ∀ u ≥ 0, ∀ v ≥ 0, |x u ^ 2 - x v ^ 2| ≤ L * |u - v|)
    (hint_bdd : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, x s ^ 2 ≤ B) :
    Tendsto x atTop (𝓝 0) := by
  have hf_cont : ContinuousOn (fun s ↦ x s ^ 2) (Set.Ici 0) := hx_cont.pow 2
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, x s ^ 2
  have hI_mono : MonotoneOn I (Set.Ici 0) := by
    intro s hs t ht hst
    have hInt_t : IntervalIntegrable (fun u ↦ x u ^ 2) volume 0 t :=
      (hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hs_mem : s ∈ Set.uIcc (0 : ℝ) t := Set.mem_uIcc_of_le hs hst
    have hInt_s : IntervalIntegrable (fun u ↦ x u ^ 2) volume 0 s :=
      hInt_t.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hs_mem)
    have hInt_st : IntervalIntegrable (fun u ↦ x u ^ 2) volume s t :=
      hInt_t.mono_set (Set.uIcc_subset_uIcc hs_mem Set.right_mem_uIcc)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hInt_s hInt_st
    have hnonneg : 0 ≤ ∫ u in s..t, x u ^ 2 :=
      intervalIntegral.integral_nonneg hst fun u _ ↦ sq_nonneg (x u)
    dsimp only [I]
    linarith
  have hS_ne : (I '' Set.Ici 0).Nonempty := ⟨I 0, 0, le_rfl, rfl⟩
  have hS_bdd : BddAbove (I '' Set.Ici 0) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hint_bdd t ht
  have hsq_tend : Tendsto (fun t ↦ x t ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (2 * (L + 1))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hLδ : L * δ < ε / 2 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    have hsup_lt : sSup (I '' Set.Ici 0) - (ε / 2) * δ < sSup (I '' Set.Ici 0) := by
      have : 0 < (ε / 2) * δ := mul_pos (half_pos hε) hδ_pos
      linarith
    obtain ⟨_, ⟨T, hT0, rfl⟩, hT_gt⟩ := exists_lt_of_lt_csSup hS_ne hsup_lt
    refine ⟨T, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := hT0.trans ht
    have htd0 : 0 ≤ t + δ := by linarith
    have h_diff_lt : ∫ s in t..(t + δ), x s ^ 2 < (ε / 2) * δ := by
      have hInt_td : IntervalIntegrable (fun s ↦ x s ^ 2) volume 0 (t + δ) :=
        (hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc htd0
      have ht_mem : t ∈ Set.uIcc (0 : ℝ) (t + δ) := Set.mem_uIcc_of_le ht0 (by linarith)
      have hInt_0t : IntervalIntegrable (fun s ↦ x s ^ 2) volume 0 t :=
        hInt_td.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht_mem)
      have hInt_ttd : IntervalIntegrable (fun s ↦ x s ^ 2) volume t (t + δ) :=
        hInt_td.mono_set (Set.uIcc_subset_uIcc ht_mem Set.right_mem_uIcc)
      have hadj := intervalIntegral.integral_add_adjacent_intervals hInt_0t hInt_ttd
      have hIT_le : I T ≤ I t := hI_mono hT0 ht0 ht
      have hItd_le : I (t + δ) ≤ sSup (I '' Set.Ici 0) :=
        le_csSup hS_bdd ⟨t + δ, htd0, rfl⟩
      dsimp only [I] at hIT_le hItd_le hT_gt
      linarith
    have hxt_lt : x t ^ 2 < ε := by
      by_contra hge
      push Not at hge
      have hInt_ttd : IntervalIntegrable (fun s ↦ x s ^ 2) volume t (t + δ) :=
        (hf_cont.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr ht0))).intervalIntegrable_of_Icc (by linarith)
      have hInt_const : IntervalIntegrable (fun _ : ℝ ↦ ε / 2) volume t (t + δ) :=
        intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on (by linarith : t ≤ t + δ) hInt_const hInt_ttd
        fun s hs ↦ by
          have hs0 : 0 ≤ s := ht0.trans hs.1
          have hst : |s - t| ≤ δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2]
          have hlip_s := hlip s hs0 t ht0
          have hsub_le : x t ^ 2 - x s ^ 2 ≤ L * δ := by
            have h1 : x t ^ 2 - x s ^ 2 ≤ |x s ^ 2 - x t ^ 2| := by
              rw [abs_sub_comm]
              exact le_abs_self _
            exact h1.trans (hlip_s.trans (mul_le_mul_of_nonneg_left hst hL))
          linarith
      have hconst_eq : ∫ _ in t..(t + δ), (ε / 2) = (ε / 2) * δ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (x t))]
    exact hxt_lt
  rw [Metric.tendsto_atTop] at hsq_tend ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hsq_tend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hsq_lt : x t ^ 2 < ε ^ 2 := by
    have ht' := hT t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (x t))] at ht'
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq_lt hε.le)

/-- **Lyapunov--Krasovskii asymptotic stability criterion**: if $a < 0$, $a < b < -a$, and
$b^2 / a^2 < q < 1$, then the scalar pantograph equation is asymptotically stable. -/
theorem pantograph_asympStable_of_lyapunovKrasovskii {a b q : ℝ} (ha : a < 0)
    (hab_lo : a < b) (hab_hi : b < -a) (hq_lo : b ^ 2 / a ^ 2 < q) (hq_hi : q < 1) :
    IsAsympStable a b q := by
  have hμ_pos : 0 < -a := neg_pos.mpr ha
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne
  have hq0 : 0 ≤ q := (div_nonneg (sq_nonneg b) ha2_pos.le).trans hq_lo.le
  have hq1 : q ≤ 1 := hq_hi.le
  have h_abs_b : |b| < -a := abs_lt.mpr ⟨by rw [neg_neg]; exact hab_lo, hab_hi⟩
  obtain ⟨hlam_pos, hneg_def⟩ := lyapunovMatrix_neg_def ha hq_lo
  let lam : ℝ := (a ^ 2 * q - b ^ 2) / (-a * (1 + q))
  have h_energy : ∀ x : ℝ → ℝ, IsPantographSol a b q x →
      ∀ t ≥ 0, x t ^ 2 ≤ x 0 ^ 2 ∧ lam * ∫ s in (0 : ℝ)..t, x s ^ 2 ≤ x 0 ^ 2 := by
    intro x hx
    have hx_cont : ContinuousOn x (Set.Ici 0) := hx.continuousOn_Ici
    let V : ℝ → ℝ := lyapunovKrasovskii (-a) q x
    let W : ℝ → ℝ := fun t ↦ V t + lam * ∫ s in (0 : ℝ)..t, x s ^ 2
    have hW_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt W
        (![x t, x (q * t)] ⬝ᵥ (lyapunovMatrix a b (-a) q *ᵥ ![x t, x (q * t)]) + lam * x t ^ 2)
        (Set.Ici 0) t := by
      intro t ht
      have hV := hasDerivWithinAt_lyapunovKrasovskii (μ := -a) hq0 hq1 hx ht
      have hI := (hasDerivWithinAt_integral_sq hx_cont ht).const_mul lam
      exact hV.add hI
    have hW_cont : ContinuousOn W (Set.Ici 0) :=
      fun t ht ↦ (hW_deriv t ht).continuousWithinAt
    have hW_anti : AntitoneOn W (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ)) (f' := fun t ↦
          ![x t, x (q * t)] ⬝ᵥ (lyapunovMatrix a b (-a) q *ᵥ ![x t, x (q * t)]) + lam * x t ^ 2)
        hW_cont ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        exact (hW_deriv t ht.le).mono interior_subset
      · intro t ht
        have hbd := hneg_def (x t) (x (q * t))
        have hv_nonneg : 0 ≤ lam * x (q * t) ^ 2 := mul_nonneg hlam_pos.le (sq_nonneg _)
        linarith
    intro t ht
    have hWt_le : W t ≤ W 0 := hW_anti (le_refl 0) ht ht
    have hW0 : V 0 + lam * ∫ s in (0 : ℝ)..0, x s ^ 2 = x 0 ^ 2 := by
      simp [V]
    have hV_lb : x t ^ 2 ≤ V t := sq_le_lyapunovKrasovskii hμ_pos.le hq1 x ht
    have hint_nonneg : 0 ≤ lam * ∫ s in (0 : ℝ)..t, x s ^ 2 :=
      mul_nonneg hlam_pos.le (intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg (x s))
    dsimp only [W] at hWt_le
    rw [hW0] at hWt_le
    refine ⟨by linarith, by linarith [sq_nonneg (x t)]⟩
  rw [isAsympStable_iff]
  refine ⟨?_, 1, zero_lt_one, fun x hx _ ↦ ?_⟩
  · rw [isLyapunovStable_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx hx0 t ht ↦ ?_⟩
    have hsq : x t ^ 2 ≤ x 0 ^ 2 := (h_energy x hx t ht).1
    have habs : |x t| ≤ |x 0| := sq_le_sq.mp hsq
    exact habs.trans_lt hx0
  · have hx_cont : ContinuousOn x (Set.Ici 0) := hx.continuousOn_Ici
    have hbound_x : ∀ t ≥ 0, |x t| ≤ |x 0| := fun t ht ↦ sq_le_sq.mp (h_energy x hx t ht).1
    let L : ℝ := (-4 * a) * x 0 ^ 2
    have hL_nonneg : 0 ≤ L := mul_nonneg (by linarith) (sq_nonneg (x 0))
    have hsq_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ x s ^ 2) (2 * x t * (a * x t + b * x (q * t))) (Set.Ici 0) t := by
      intro t ht
      convert (hx.hasDerivWithinAt ht).pow 2 using 1
      ring
    have hsq_bound : ∀ t ∈ Set.Ici (0 : ℝ),
        ‖2 * x t * (a * x t + b * x (q * t))‖ ≤ L := by
      intro t ht
      have hqt : 0 ≤ q * t := mul_nonneg hq0 ht
      have hxt : |x t| ≤ |x 0| := hbound_x t ht
      have hxqt : |x (q * t)| ≤ |x 0| := hbound_x (q * t) hqt
      have hdx : |a * x t + b * x (q * t)| ≤ (-2 * a) * |x 0| := by
        calc |a * x t + b * x (q * t)|
            ≤ |a * x t| + |b * x (q * t)| := abs_add_le _ _
          _ = |a| * |x t| + |b| * |x (q * t)| := by rw [abs_mul, abs_mul]
          _ ≤ (-a) * |x 0| + (-a) * |x 0| := by
              rw [abs_of_neg ha]
              gcongr
          _ = (-2 * a) * |x 0| := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      calc 2 * |x t| * |a * x t + b * x (q * t)|
          ≤ 2 * |x 0| * ((-2 * a) * |x 0|) := by gcongr
        _ = (-4 * a) * (|x 0| * |x 0|) := by ring
        _ = L := by rw [← sq, sq_abs]
    have hlip : ∀ u ≥ 0, ∀ v ≥ 0, |x u ^ 2 - x v ^ 2| ≤ L * |u - v| := by
      intro u hu v hv
      simpa only [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hsq_deriv hsq_bound hv hu
    have hint_bdd : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, x s ^ 2 ≤ x 0 ^ 2 / lam := fun t ht ↦
      (le_div_iff₀ hlam_pos).mpr (by rw [mul_comm]; exact (h_energy x hx t ht).2)
    exact barbalat_sq_tendsto_zero hL_nonneg hx_cont hlip hint_bdd

end LyapunovKrasovskii

/-! ### 2. Full Region 1 Asymptotic Stability -/

section RegionOne

/-- **Maximum principle on $[0, \infty)$ in Region 1**: if $a < 0$, $|b| < -a$, and $0 < q < 1$,
then every solution of $\dot{x}(t) = a x(t) + b x(qt)$ satisfies $|x(t)| \le |x(0)|$ for all
$t \ge 0$. -/
theorem abs_le_initial_of_abs_lt_neg {a b q : ℝ} (ha : a < 0) (hb : |b| < -a)
    (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ → ℝ} (hx : IsPantographSol a b q x) :
    ∀ t ≥ 0, |x t| ≤ |x 0| := by
  intro T hT
  by_contra hnot
  push Not at hnot
  have hsq_lt : x 0 ^ 2 < x T ^ 2 := sq_lt_sq.mpr hnot
  have hx_cont : ContinuousOn x (Set.Ici 0) := hx.continuousOn_Ici
  have hsq_cont : ContinuousOn (fun s ↦ x s ^ 2) (Set.Icc 0 T) :=
    (hx_cont.mono Set.Icc_subset_Ici_self).pow 2
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hsq_cont
  have hxT_le : x T ^ 2 ≤ x t₁ ^ 2 := ht₁_max (right_mem_Icc.mpr hT)
  have hxt1_gt : x 0 ^ 2 < x t₁ ^ 2 := hsq_lt.trans_le hxT_le
  have ht1_pos : 0 < t₁ := by
    rcases ht₁_mem.1.eq_or_lt with h0 | hpos
    · rw [← h0] at hxt1_gt
      exact absurd hxt1_gt (lt_irrefl _)
    · exact hpos
  have hxt1_sq_pos : 0 < x t₁ ^ 2 := lt_of_le_of_lt (sq_nonneg _) hxt1_gt
  have hderiv_x : HasDerivAt x (a * x t₁ + b * x (q * t₁)) t₁ :=
    (hx.hasDerivWithinAt ht₁_mem.1).hasDerivAt (Ici_mem_nhds ht1_pos)
  have hderiv_sq : HasDerivAt (fun s ↦ x s ^ 2) (2 * x t₁ * (a * x t₁ + b * x (q * t₁))) t₁ := by
    convert hderiv_x.pow 2 using 1
    ring
  have hslope_ge : 0 ≤ 2 * x t₁ * (a * x t₁ + b * x (q * t₁)) := by
    have htend : Tendsto (slope (fun s ↦ x s ^ 2) t₁) (𝓝[<] t₁)
        (𝓝 (2 * x t₁ * (a * x t₁ + b * x (q * t₁)))) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_sq).mono_left
        (nhdsWithin_mono t₁ fun _ hs ↦ ne_of_lt hs)
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT ht1_pos] with s hs
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht₁_mem.2⟩
    have h_num : x s ^ 2 - x t₁ ^ 2 ≤ 0 := sub_nonpos.mpr (ht₁_max hs_mem)
    have h_den : s - t₁ < 0 := sub_neg.mpr hs.2
    rw [slope_def_field]
    exact div_nonneg_of_nonpos h_num h_den.le
  have hqt1_mem : q * t₁ ∈ Set.Icc 0 T :=
    ⟨mul_nonneg hq0.le ht₁_mem.1, (mul_le_of_le_one_left ht₁_mem.1 hq1.le).trans ht₁_mem.2⟩
  have hqt1_abs : |x (q * t₁)| ≤ |x t₁| := sq_le_sq.mp (ht₁_max hqt1_mem)
  have hderiv_lt : 2 * x t₁ * (a * x t₁ + b * x (q * t₁)) < 0 := by
    have h_abs_a : |a| = -a := abs_of_neg ha
    have h1 : 2 * b * x t₁ * x (q * t₁) ≤ 2 * |b| * x t₁ ^ 2 := by
      calc 2 * b * x t₁ * x (q * t₁)
          ≤ |2 * b * x t₁ * x (q * t₁)| := le_abs_self _
        _ = 2 * |b| * |x t₁| * |x (q * t₁)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_two]
        _ ≤ 2 * |b| * |x t₁| * |x t₁| := by gcongr
        _ = 2 * |b| * x t₁ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    have h2 : 2 * (|b| - |a|) * x t₁ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith [hb, h_abs_a]) hxt1_sq_pos
    calc 2 * x t₁ * (a * x t₁ + b * x (q * t₁))
        = -2 * |a| * x t₁ ^ 2 + 2 * b * x t₁ * x (q * t₁) := by rw [h_abs_a]; ring
      _ ≤ -2 * |a| * x t₁ ^ 2 + 2 * |b| * x t₁ ^ 2 := by linarith
      _ = 2 * (|b| - |a|) * x t₁ ^ 2 := by ring
      _ < 0 := h2
  linarith

/-- **Full Region 1 asymptotic stability**: for every $a < 0$, $a < b < -a$, and $0 < q < 1$,
the scalar pantograph equation $\dot{x}(t) = a x(t) + b x(qt)$ is asymptotically stable. -/
theorem pantograph_asympStable_of_abs_lt_neg {a b q : ℝ} (ha : a < 0)
    (hab_lo : a < b) (hab_hi : b < -a) (hq0 : 0 < q) (hq1 : q < 1) :
    IsAsympStable a b q := by
  have hb : |b| < -a := abs_lt.mpr ⟨by rw [neg_neg]; exact hab_lo, hab_hi⟩
  have h_stab : IsLyapunovStable a b q := by
    rw [isLyapunovStable_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx hx0 t ht ↦ ?_⟩
    exact (abs_le_initial_of_abs_lt_neg ha hb hq0 hq1 hx t ht).trans_lt hx0
  rw [isAsympStable_iff]
  refine ⟨h_stab, 1, zero_lt_one, fun x hx _ ↦ ?_⟩
  have hneg_a_pos : 0 < -a := neg_pos.mpr ha
  let κ : ℝ := |b| / (-a)
  have hκ_nonneg : 0 ≤ κ := div_nonneg (abs_nonneg b) hneg_a_pos.le
  have hκ_lt : κ < 1 := (div_lt_one hneg_a_pos).mpr hb
  let r : ℝ := (κ + 1) / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    linarith
  have hr_nonneg : 0 ≤ r := hr_pos.le
  have hκ_lt_r : κ < r := by
    dsimp only [r]
    linarith
  have hr_lt : r < 1 := by
    dsimp only [r]
    linarith
  have hx_cont : ContinuousOn x (Set.Ici 0) := hx.continuousOn_Ici
  have hstep : ∀ M > 0, ∀ T₀ ≥ 0, (∀ s ≥ T₀, |x s| ≤ M) →
      ∃ T' ≥ 0, ∀ t ≥ T', |x t| ≤ r * M := by
    intro M hM T₀ hT₀ hbound
    let T₁ : ℝ := T₀ / q
    have hT₁_nonneg : 0 ≤ T₁ := div_nonneg hT₀ hq0.le
    have h_int_bound : ∀ t ≥ T₁,
        |x t| ≤ Real.exp (a * (t - T₁)) * |x T₁| + κ * M := by
      intro t ht
      let g : ℝ → ℝ := fun s ↦ Real.exp (-a * s) * x s
      have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt g (b * Real.exp (-a * s) * x (q * s)) (Set.Ici 0) s := by
        intro s hs
        have he : HasDerivWithinAt (fun u ↦ Real.exp (-a * u)) (-a * Real.exp (-a * s))
            (Set.Ici 0) s := by
          have h := ((hasDerivAt_id s).const_mul (-a)).exp.hasDerivWithinAt (s := Set.Ici 0)
          simpa only [id_eq, mul_one, mul_comm (Real.exp (-a * s)) (-a)] using h
        have hmul := he.mul (hx.hasDerivWithinAt hs)
        convert hmul using 1
        ring
      have hsub : Set.Icc T₁ t ⊆ Set.Ici 0 := fun s hs ↦ hT₁_nonneg.trans hs.1
      have hexp_cont : Continuous (fun s ↦ Real.exp (-a * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hg_cont : ContinuousOn g (Set.Icc T₁ t) :=
        hexp_cont.continuousOn.mul (hx_cont.mono hsub)
      have hh_cont : ContinuousOn (fun s ↦ b * Real.exp (-a * s) * x (q * s)) (Set.Icc T₁ t) := by
        have hmaps : MapsTo (fun s ↦ q * s) (Set.Icc T₁ t) (Set.Ici 0) :=
          fun s hs ↦ mul_nonneg hq0.le (hT₁_nonneg.trans hs.1)
        exact (continuousOn_const.mul hexp_cont.continuousOn).mul
          (hx_cont.comp (continuous_const.mul continuous_id).continuousOn hmaps)
      have hftc : ∫ s in T₁..t, b * Real.exp (-a * s) * x (q * s) = g t - g T₁ := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont ?_
          (hh_cont.intervalIntegrable_of_Icc ht)
        intro s hs
        exact (hg_deriv s (hT₁_nonneg.trans hs.1.le)).hasDerivAt
          (Ici_mem_nhds (lt_of_le_of_lt hT₁_nonneg hs.1))
      have hx_eq : x t = Real.exp (a * (t - T₁)) * x T₁ +
          Real.exp (a * t) * ∫ s in T₁..t, b * Real.exp (-a * s) * x (q * s) := by
        rw [hftc]
        dsimp only [g]
        have h1 : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
          rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
        have h2 : Real.exp (a * t) * Real.exp (-a * T₁) = Real.exp (a * (t - T₁)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc x t = (Real.exp (a * t) * Real.exp (-a * t)) * x t := by rw [h1, one_mul]
          _ = Real.exp (a * (t - T₁)) * x T₁ +
                Real.exp (a * t) * (Real.exp (-a * t) * x t - Real.exp (-a * T₁) * x T₁) := by
              rw [← h2]
              ring
      have hint_abs : |∫ s in T₁..t, b * Real.exp (-a * s) * x (q * s)| ≤
          (|b| * M) * ∫ s in T₁..t, Real.exp (-a * s) := by
        have hnorm : |∫ s in T₁..t, b * Real.exp (-a * s) * x (q * s)| ≤
            ∫ s in T₁..t, |b * Real.exp (-a * s) * x (q * s)| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun s ↦ b * Real.exp (-a * s) * x (q * s)) ht
        have hrhs_int : IntervalIntegrable (fun s ↦ (|b| * M) * Real.exp (-a * s)) volume T₁ t :=
          (continuousOn_const.mul hexp_cont.continuousOn).intervalIntegrable_of_Icc ht
        have hmono : ∫ s in T₁..t, |b * Real.exp (-a * s) * x (q * s)| ≤
            ∫ s in T₁..t, (|b| * M) * Real.exp (-a * s) := by
          refine intervalIntegral.integral_mono_on ht (hh_cont.abs.intervalIntegrable_of_Icc ht)
            hrhs_int ?_
          intro s hs
          have hqs : T₀ ≤ q * s := by
            have : q * T₁ = T₀ := mul_div_cancel₀ T₀ hq0.ne'
            calc T₀ = q * T₁ := this.symm
              _ ≤ q * s := mul_le_mul_of_nonneg_left hs.1 hq0.le
          have hxs : |x (q * s)| ≤ M := hbound (q * s) hqs
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |b| * Real.exp (-a * s) * |x (q * s)|
              ≤ |b| * Real.exp (-a * s) * M := by gcongr
            _ = (|b| * M) * Real.exp (-a * s) := by ring
        rw [intervalIntegral.integral_const_mul] at hmono
        exact hnorm.trans hmono
      have hint_exp : ∫ s in T₁..t, Real.exp (-a * s) =
          (Real.exp (-a * t) - Real.exp (-a * T₁)) / (-a) := by
        have hder : ∀ s ∈ Set.uIcc T₁ t,
            HasDerivAt (fun u ↦ Real.exp (-a * u) / (-a)) (Real.exp (-a * s)) s := by
          intro s _
          have h := (((hasDerivAt_id' s).const_mul (-a)).exp).div_const (-a)
          convert h using 1
          rw [mul_one, mul_div_cancel_right₀ _ hneg_a_pos.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hexp_cont.intervalIntegrable T₁ t),
          sub_div]
      have hexp_bound : Real.exp (a * t) * ((|b| * M) * ∫ s in T₁..t, Real.exp (-a * s)) ≤
          κ * M := by
        rw [hint_exp]
        have h1 : Real.exp (a * t) * ((Real.exp (-a * t) - Real.exp (-a * T₁)) / (-a)) =
            (1 - Real.exp (a * (t - T₁))) / (-a) := by
          have hsum1 : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
            rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
          have hsum2 : Real.exp (a * t) * Real.exp (-a * T₁) = Real.exp (a * (t - T₁)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [mul_div_assoc', mul_sub, hsum1, hsum2]
        have h2 : (1 - Real.exp (a * (t - T₁))) / (-a) ≤ 1 / (-a) := by
          refine div_le_div_of_nonneg_right ?_ hneg_a_pos.le
          linarith [Real.exp_pos (a * (t - T₁))]
        have hbm_nonneg : 0 ≤ |b| * M := mul_nonneg (abs_nonneg _) hM.le
        calc Real.exp (a * t) * ((|b| * M) * ((Real.exp (-a * t) - Real.exp (-a * T₁)) / (-a)))
            = (|b| * M) *
                (Real.exp (a * t) * ((Real.exp (-a * t) - Real.exp (-a * T₁)) / (-a))) := by
              ring
          _ = (|b| * M) * ((1 - Real.exp (a * (t - T₁))) / (-a)) := by rw [h1]
          _ ≤ (|b| * M) * (1 / (-a)) := mul_le_mul_of_nonneg_left h2 hbm_nonneg
          _ = κ * M := by dsimp only [κ]; ring
      calc |x t|
          = |Real.exp (a * (t - T₁)) * x T₁ +
              Real.exp (a * t) * ∫ s in T₁..t, b * Real.exp (-a * s) * x (q * s)| := by
            rw [hx_eq]
        _ ≤ |Real.exp (a * (t - T₁)) * x T₁| +
              |Real.exp (a * t) * ∫ s in T₁..t, b * Real.exp (-a * s) * x (q * s)| :=
            abs_add_le _ _
        _ = Real.exp (a * (t - T₁)) * |x T₁| +
              Real.exp (a * t) * |∫ s in T₁..t, b * Real.exp (-a * s) * x (q * s)| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (a * (t - T₁)) * |x T₁| +
              Real.exp (a * t) * ((|b| * M) * ∫ s in T₁..t, Real.exp (-a * s)) := by
            gcongr
        _ ≤ Real.exp (a * (t - T₁)) * |x T₁| + κ * M := by linarith
    have htend_exp : Tendsto (fun t ↦ Real.exp (a * (t - T₁)) * |x T₁|) atTop (𝓝 0) := by
      have hsub : Tendsto (fun t ↦ t - T₁) atTop atTop := by
        simpa only [id_eq, sub_eq_add_neg] using
          tendsto_atTop_add_const_right atTop (-T₁) tendsto_id
      have harg : Tendsto (fun t ↦ a * (t - T₁)) atTop atBot :=
        (tendsto_id.const_mul_atTop_of_neg ha).comp hsub
      simpa only [Function.comp_apply, zero_mul] using
        (Real.tendsto_exp_atBot.comp harg).mul_const |x T₁|
    have hδ_pos : 0 < (r - κ) * M := mul_pos (sub_pos.mpr hκ_lt_r) hM
    obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp htend_exp) ((r - κ) * M) hδ_pos
    refine ⟨max T₁ T₂, le_trans hT₁_nonneg (le_max_left _ _), fun t ht ↦ ?_⟩
    have ht_T₁ : T₁ ≤ t := (le_max_left T₁ T₂).trans ht
    have ht_T₂ : T₂ ≤ t := (le_max_right T₁ T₂).trans ht
    have hexp_lt : Real.exp (a * (t - T₁)) * |x T₁| < (r - κ) * M := by
      have hdist := hT₂ t ht_T₂
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
        at hdist
    linarith [h_int_bound t ht_T₁]
  rcases eq_or_lt_of_le (abs_nonneg (x 0)) with hx0_zero | hx0_pos
  · have h_all_zero : ∀ t ≥ 0, x t = 0 := fun t ht ↦ by
      have hle : |x t| ≤ 0 :=
        (abs_le_initial_of_abs_lt_neg ha hb hq0 hq1 hx t ht).trans_eq hx0_zero.symm
      exact abs_nonpos_iff.mp hle
    exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (h_all_zero t ht).symm)
  · have hiter : ∀ n : ℕ, ∃ T ≥ 0, ∀ t ≥ T, |x t| ≤ r ^ n * |x 0| := by
      intro n
      induction n with
      | zero =>
        refine ⟨0, le_rfl, fun t ht ↦ ?_⟩
        simpa only [pow_zero, one_mul] using abs_le_initial_of_abs_lt_neg ha hb hq0 hq1 hx t ht
      | succ n ih =>
        obtain ⟨T, hT0, hT⟩ := ih
        have hM_pos : 0 < r ^ n * |x 0| := mul_pos (pow_pos hr_pos n) hx0_pos
        obtain ⟨T', hT'0, hT'⟩ := hstep (r ^ n * |x 0|) hM_pos T hT0 hT
        refine ⟨T', hT'0, fun t ht ↦ ?_⟩
        have hle := hT' t ht
        rwa [pow_succ', mul_assoc]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hr_tend : Tendsto (fun n : ℕ ↦ r ^ n * |x 0|) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).mul_const |x 0|
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_tend) ε hε
    have hN_lt : r ^ N * |x 0| < ε := by
      have hdist := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr_nonneg N) hx0_pos.le)]
        at hdist
    obtain ⟨T, _, hT⟩ := hiter N
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hT t ht).trans_lt hN_lt

end RegionOne

/-! ### 3. Boundary `b = -a` and Region 1 Parameter Witnesses -/

section BoundaryAndWitnesses

/-- Along the critical boundary $b = -a$, the canonical power-series solution is identically $1$. -/
theorem pantographSeries_neg_self (a q t : ℝ) : pantographSeries a (-a) q t = 1 := by
  have hprod_succ : ∀ k : ℕ, pantographProd a (-a) q (k + 1) = 0 := by
    intro k
    rw [pantographProd_def]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) ?_
    simp
  have hterm : (fun n : ℕ ↦ pantographCoeff a (-a) q n * t ^ n) =
      fun n ↦ if n = 0 then (1 : ℝ) else 0 := by
    ext n
    cases n with
    | zero => simp
    | succ k => rw [pantographCoeff_def, hprod_succ k, zero_div, zero_mul]; simp
  rw [pantographSeries_apply, hterm, tsum_ite_eq]

/-- Along the critical boundary $b = -a$ with $0 \le q \le 1$, the zero solution is Lyapunov
stable. -/
theorem isLyapunovStable_neg_self (a : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsLyapunovStable a (-a) q := by
  rw [isLyapunovStable_iff_bddAbove hq0 hq1]
  refine ⟨1, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  dsimp only
  rw [pantographSeries_neg_self]
  norm_num

/-- Along the critical boundary $b = -a$, the zero solution is not asymptotically stable. -/
theorem not_isAsympStable_neg_self (a q : ℝ) : ¬ IsAsympStable a (-a) q := by
  rw [isAsympStable_iff]
  rintro ⟨_, δ, hδ, hconv⟩
  let x : ℝ → ℝ := fun _ ↦ δ / 2
  have hx_sol : IsPantographSol a (-a) q x := by
    intro t _
    have hconst := hasDerivWithinAt_const t (Set.Ici 0) (δ / 2)
    simpa only [x, neg_mul, add_neg_cancel] using hconst
  have hx0 : |x 0| < δ := by
    simp only [x, abs_of_pos (half_pos hδ)]
    linarith
  have htend := hconv x hx_sol hx0
  have hconst_tend : Tendsto x atTop (𝓝 (δ / 2)) := tendsto_const_nhds
  have heq : δ / 2 = 0 := tendsto_nhds_unique hconst_tend htend
  linarith

/-- Region 1 asymptotic stability witness for $a = -6$, $b = -5$, and $q = 0.8 > b^2 / a^2$. -/
theorem asympStable_fig6_witness : IsAsympStable (-6) (-5) (4 / 5) :=
  pantograph_asympStable_of_lyapunovKrasovskii
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Region 1 asymptotic stability witness for $a = -6$, $b = -5$, and $q = 0.65 < b^2 / a^2$. -/
theorem asympStable_fig7_witness : IsAsympStable (-6) (-5) (13 / 20) :=
  pantograph_asympStable_of_abs_lt_neg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Region 1 asymptotic stability witness for $a = -6$, $b = 4$, and $q = 0.2 < b^2 / a^2$. -/
theorem asympStable_fig8_witness : IsAsympStable (-6) 4 (1 / 5) :=
  pantograph_asympStable_of_abs_lt_neg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BoundaryAndWitnesses

end Pantograph
