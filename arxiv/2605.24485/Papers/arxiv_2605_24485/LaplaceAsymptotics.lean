/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.LaplaceMethod
public import Papers.arxiv_2605_24485.LowTempConcentration
public import Papers.arxiv_2605_24485.ThreeForms

/-!
# Nondegenerate Laplace Asymptotics (`Proposition \ref{laplace_prop}`)

Formalization of `Proposition \ref{laplace_prop}` (`\eqref{laplace_integral}`,
`\eqref{laplace_h}`, `\eqref{laplace_a}`, `\eqref{laplace_u}`, `\eqref{laplace_V}`) of
Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer for non-convex
optimization* (`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `laplaceConst`: the Laplace normalization prefactor `C_* = (2π)^{d/2} / √(det H_*)`.
* `laplace_partitionFunc`: leading-order Laplace expansion of the partition function `M_λ`.
* `laplace_integral`, `laplace_h`, `laplace_a`, `laplace_u`, `laplace_V`: uniform multidimensional
  Laplace asymptotics on compact subsets `K ⊆ [0, T) × ℝ^d` (`Proposition \ref{laplace_prop}`).

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Proposition `\ref{laplace_prop}` (`lines 1091–1141`): `laplaceConst`, `laplace_integral`,
  `laplace_h`, `laplace_a`, `laplace_u`, `laplace_V`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 3. Laplace Asymptotics (`Prop \ref{laplace_prop}`, `Cor \ref{laplace_covariance}`) -/

section LaplaceAsymptotics

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Laplace normalization constant `C_* = (2π)^{d/2} / √(det H_*)` at `xStar`, where
`H_* = D²f(xStar)`. -/
@[expose] def laplaceConst (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * π) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix f xStar).det

/-- Definitional unfolding of `laplaceConst`. -/
theorem laplaceConst_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    laplaceConst f xStar = (2 * π) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix f xStar).det := rfl

/-- `laplaceConst f xStar > 0` whenever `(hessianMatrix f xStar).PosDef`. -/
theorem laplaceConst_pos {xStar : EuclideanSpace ℝ (Fin d)}
    (hH : (hessianMatrix f xStar).PosDef) : 0 < laplaceConst f xStar := by
  rw [laplaceConst_def]; exact div_pos (by positivity) (Real.sqrt_pos.2 hH.det_pos)

/-- Leading-order Laplace asymptotic for the partition function `M_λ`:
`M_λ = exp(-α_λ f_*) α_λ^{-d/2} C_* (1 + O(λ))` as `λ ↓ 0`. -/
theorem laplace_partitionFunc {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0,
      |partitionFunc f T β lam -
        Real.exp (-invTemp T β lam * f xStar) *
          (invTemp T β lam) ^ (-(d : ℝ) / 2) * laplaceConst f xStar| ≤
        C * (Real.exp (-invTemp T β lam * f xStar) *
          (invTemp T β lam) ^ (-(d : ℝ) / 2) * lam) := by
  obtain ⟨C, hC, hev⟩ := uniform_laplace_weighted hf hT hβ isCompact_singleton
    (W := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ rfl) (m := 0) (fun _ ↦ by simp)
    (g := fun (_ : Unit) _ ↦ (1 : ℝ)) (fun _ _ ↦ continuous_const) zero_le_one
    (fun _ _ α hα _ ↦ by simp [Real.rpow_zero]) zero_lt_one zero_le_one le_rfl le_rfl
    (fun _ _ ↦ contDiffOn_const) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with lam hlam
  have h1 := hlam () (mem_singleton ())
  simp only [one_mul, mul_one, integral_exp_neg_half_quadForm hf.posDef_hessian,
    ← laplaceConst_def] at h1
  rwa [partitionFunc_def]

/-- **Proposition 3.12(1) (`Proposition \ref{laplace_prop}`, `\eqref{laplace_integral}`).**
Uniformly for `(t, x) ∈ K` (`K ⊆ [0, T) × ℝ^d` compact),
`∫ G_{T-t}(x - y) exp(-α_λ f(y)) dy = exp(-α_λ f_*) α_λ^{-d/2} C_* G_{T-t}(x - x^*) (1 + O(λ))`. -/
theorem laplace_integral {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      |(∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y)) -
        Real.exp (-invTemp T β lam * f xStar) *
          (invTemp T β lam) ^ (-(d : ℝ) / 2) * laplaceConst f xStar *
          diffHeatKernel β (T - p.1) (p.2 - xStar)| ≤
        C * (Real.exp (-invTemp T β lam * f xStar) *
          (invTemp T β lam) ^ (-(d : ℝ) / 2) *
          diffHeatKernel β (T - p.1) (p.2 - xStar) * lam) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨g_min, hg_min, G₀, hG₀, G₁, hG₁, G₂, hG₂, _, _, hg_min_bd, hg_b0, hg_b1, hg_b2, _⟩ :=
      exists_diffHeatKernel_compact_bounds hβ hK hKne hKT xStar
    obtain ⟨C₀, _, hev⟩ := uniform_laplace_weighted hf hT hβ hK
      (W := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ rfl) (m := 0) (fun _ ↦ by simp)
      (g := fun p y ↦ diffHeatKernel β (T - p.1) (p.2 - y))
      (fun p _ ↦ (contDiff_diffHeatKernel (d := d) (k := 0) β (T - p.1)).continuous.comp
        (continuous_const.sub continuous_id))
      hG₀ (fun p hp _ _ y ↦ by
        rw [one_mul, abs_of_pos (diffHeatKernel_pos hβ (sub_pos.2 (hKT hp).1) _), Nat.cast_zero,
          zero_div, Real.rpow_zero, mul_one]; exact hg_b0 p hp y)
      zero_lt_one hG₀ hG₁ hG₂
      (fun p _ ↦ ((contDiff_diffHeatKernel (d := d) (k := 2) β (T - p.1)).comp
        (contDiff_const.sub contDiff_id)).contDiffOn)
      (fun p hp y _ ↦ by
        rw [abs_of_pos (diffHeatKernel_pos hβ (sub_pos.2 (hKT hp).1) _)]; exact hg_b0 p hp y)
      hg_b1 hg_b2
    refine ⟨C₀ / g_min + 1, by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hev] with lam (hlam : 0 < lam) hlam_bd p hp
    have h1 := hlam_bd p hp
    simp only [one_mul, integral_exp_neg_half_quadForm hf.posDef_hessian, ← laplaceConst_def] at h1
    have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam
    have hE_nn : 0 ≤ Real.exp (-invTemp T β lam * f xStar) *
        (invTemp T β lam) ^ (-(d : ℝ) / 2) := by positivity
    have hgm : g_min ≤ diffHeatKernel β (T - p.1) (p.2 - xStar) := hg_min_bd p hp
    have hC_le : C₀ ≤ (C₀ / g_min + 1) * diffHeatKernel β (T - p.1) (p.2 - xStar) := by
      have hdiv : C₀ = (C₀ / g_min) * g_min := by field_simp [hg_min.ne']
      nlinarith [div_nonneg (by positivity) hg_min.le]
    calc |(∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y)) -
            Real.exp (-invTemp T β lam * f xStar) * (invTemp T β lam) ^ (-(d : ℝ) / 2) *
              laplaceConst f xStar * diffHeatKernel β (T - p.1) (p.2 - xStar)|
        ≤ C₀ * (Real.exp (-invTemp T β lam * f xStar) *
            (invTemp T β lam) ^ (-(d : ℝ) / 2) * lam) := h1
      _ ≤ ((C₀ / g_min + 1) * diffHeatKernel β (T - p.1) (p.2 - xStar)) *
            (Real.exp (-invTemp T β lam * f xStar) * (invTemp T β lam) ^ (-(d : ℝ) / 2) * lam) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (C₀ / g_min + 1) * (Real.exp (-invTemp T β lam * f xStar) *
            (invTemp T β lam) ^ (-(d : ℝ) / 2) *
            diffHeatKernel β (T - p.1) (p.2 - xStar) * lam) := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]
    exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hp ↦ False.elim hp⟩

/-- **Proposition 3.12(2) (`Proposition \ref{laplace_prop}`, `\eqref{laplace_h}`).**
Uniformly for `(t, x) ∈ K` (`K ⊆ [0, T) × ℝ^d` compact),
`h_λ(t, x) = G_{T-t}(x - x^*) (1 + O(λ))` as `λ ↓ 0`. -/
theorem laplace_h {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      |hLambda f T β lam p.1 p.2 - diffHeatKernel β (T - p.1) (p.2 - xStar)| ≤
        C * (diffHeatKernel β (T - p.1) (p.2 - xStar) * lam) := by
  obtain ⟨C_I, hCI, hev_I⟩ := laplace_integral hf hT hβ hK hKT
  obtain ⟨C_M, hCM, hev_M⟩ := laplace_partitionFunc hf hT hβ
  set C_star : ℝ := laplaceConst f xStar
  have hCs : 0 < C_star := laplaceConst_pos hf.posDef_hessian
  set C₁ : ℝ := C_I / C_star
  set C₂ : ℝ := C_M / C_star
  have hC₁ : 0 < C₁ := div_pos hCI hCs
  have hC₂ : 0 < C₂ := div_pos hCM hCs
  refine ⟨2 * (C₁ + C₂), by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < 1 / (2 * C₂)), hev_I, hev_M] with
    lam ⟨hlam, hlam_le⟩ hI hM p hp
  have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam
  set E₀ : ℝ := Real.exp (-invTemp T β lam * f xStar) *
    (invTemp T β lam) ^ (-(d : ℝ) / 2) * C_star
  have hE₀ : 0 < E₀ := by positivity
  set I_lam : ℝ := ∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y)
  set G_0 : ℝ := diffHeatKernel β (T - p.1) (p.2 - xStar)
  have hG0 : 0 < G_0 := diffHeatKernel_pos hβ (sub_pos.2 (hKT hp).1) _
  have hM_pos : 0 < partitionFunc f T β lam := partitionFunc_pos hf.uniqueMin.basic hT hβ hlam
  have hM_bd : |partitionFunc f T β lam - E₀| ≤ C₂ * (E₀ * lam) := by
    calc |partitionFunc f T β lam - E₀|
        ≤ C_M * (Real.exp (-invTemp T β lam * f xStar) *
            (invTemp T β lam) ^ (-(d : ℝ) / 2) * lam) := hM
      _ = C₂ * (E₀ * lam) := by dsimp only [C₂, E₀]; field_simp [hCs.ne']
  have hC₂_lam : C₂ * lam ≤ 1 / 2 := by
    calc C₂ * lam ≤ C₂ * (1 / (2 * C₂)) := mul_le_mul_of_nonneg_left hlam_le hC₂.le
      _ = 1 / 2 := by field_simp [hC₂.ne']
  have hM_low : (1 / 2 : ℝ) * E₀ ≤ partitionFunc f T β lam := by
    have h1 := (abs_le.1 hM_bd).1
    nlinarith
  have hI_bd : |I_lam - E₀ * G_0| ≤ C₁ * (E₀ * G_0 * lam) := by
    calc |I_lam - E₀ * G_0|
        ≤ C_I * (Real.exp (-invTemp T β lam * f xStar) *
            (invTemp T β lam) ^ (-(d : ℝ) / 2) * G_0 * lam) := hI p hp
      _ = C₁ * (E₀ * G_0 * lam) := by dsimp only [C₁, E₀]; field_simp [hCs.ne']
  have hh_eq : hLambda f T β lam p.1 p.2 = I_lam / partitionFunc f T β lam := by
    rw [hLambda_eq_integral]; simp only [gibbsDensity_def, mul_div_assoc', integral_div, I_lam]
  have hnum : |I_lam - G_0 * partitionFunc f T β lam| ≤ (C₁ + C₂) * E₀ * (G_0 * lam) := by
    have hsp : I_lam - G_0 * partitionFunc f T β lam =
        (I_lam - E₀ * G_0) + G_0 * (E₀ - partitionFunc f T β lam) := by ring
    rw [hsp]
    have h2 : |G_0 * (E₀ - partitionFunc f T β lam)| ≤ G_0 * (C₂ * (E₀ * lam)) := by
      rw [abs_mul, abs_of_pos hG0, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hM_bd hG0.le
    have htri := (abs_add_le _ _).trans (add_le_add hI_bd h2)
    linarith [show C₁ * (E₀ * G_0 * lam) + G_0 * (C₂ * (E₀ * lam)) =
      (C₁ + C₂) * E₀ * (G_0 * lam) by ring]
  rw [hh_eq, div_sub' hM_pos.ne', abs_div, abs_of_pos hM_pos]
  calc |I_lam - partitionFunc f T β lam * G_0| / partitionFunc f T β lam
      = |I_lam - G_0 * partitionFunc f T β lam| / partitionFunc f T β lam := by ring_nf
    _ ≤ ((C₁ + C₂) * E₀ * (G_0 * lam)) / ((1 / 2 : ℝ) * E₀) :=
        div_le_div₀ (by positivity) hnum (by positivity) hM_low
    _ = (2 * (C₁ + C₂)) * (G_0 * lam) := by field_simp [hE₀.ne']

/-- Uniform asymptotic ratio bound `|N_λ(p) / I_λ(p) - A(p) / G_{T-t}(x - x^*)| ≤ C λ`. -/
theorem laplace_ratio_bound {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ)
    (N : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) {M_A C_N : ℝ}
    (hMA : 0 ≤ M_A) (hCN : 0 < C_N) (hA_bd : ∀ p ∈ K, |A p| ≤ M_A)
    (hN_ev : ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      |N lam p - Real.exp (-invTemp T β lam * f xStar) *
        (invTemp T β lam) ^ (-(d : ℝ) / 2) * laplaceConst f xStar * A p| ≤
        C_N * (Real.exp (-invTemp T β lam * f xStar) *
          (invTemp T β lam) ^ (-(d : ℝ) / 2) * lam)) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      |N lam p / (∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y)) -
        A p / diffHeatKernel β (T - p.1) (p.2 - xStar)| ≤ C * lam := by
  by_cases hKne : K.Nonempty
  · obtain ⟨g_min, hg_min, _, _, _, _, _, _, _, _, hg_min_bd, _, _, _, _⟩ :=
      exists_diffHeatKernel_compact_bounds hβ hK hKne hKT xStar
    obtain ⟨C_I, hCI, hev_I⟩ := laplace_integral hf hT hβ hK hKT
    set C_star : ℝ := laplaceConst f xStar
    have hCs : 0 < C_star := laplaceConst_pos hf.posDef_hessian
    set C₁ : ℝ := C_I / C_star
    set C₂ : ℝ := C_N / C_star
    have hC₁ : 0 < C₁ := div_pos hCI hCs
    have hC₂ : 0 < C₂ := div_pos hCN hCs
    refine ⟨2 * (C₂ + M_A * C₁) / g_min + 1, by positivity, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < 1 / (2 * C₁)), hev_I, hN_ev] with
      lam ⟨hlam, hlam_le⟩ hI hN p hp
    have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam
    set E₀ : ℝ := Real.exp (-invTemp T β lam * f xStar) *
      (invTemp T β lam) ^ (-(d : ℝ) / 2) * C_star
    have hE₀ : 0 < E₀ := by positivity
    set G_0 : ℝ := diffHeatKernel β (T - p.1) (p.2 - xStar)
    have hG0_ge : g_min ≤ G_0 := hg_min_bd p hp
    have hG0 : 0 < G_0 := lt_of_lt_of_le hg_min hG0_ge
    set I_lam : ℝ := ∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y)
    have hC₁_lam : C₁ * lam ≤ 1 / 2 := by
      calc C₁ * lam ≤ C₁ * (1 / (2 * C₁)) := mul_le_mul_of_nonneg_left hlam_le hC₁.le
        _ = 1 / 2 := by field_simp [hC₁.ne']
    have hI_bd : |I_lam - E₀ * G_0| ≤ C₁ * (E₀ * G_0 * lam) := by
      calc |I_lam - E₀ * G_0|
          ≤ C_I * (Real.exp (-invTemp T β lam * f xStar) *
              (invTemp T β lam) ^ (-(d : ℝ) / 2) * G_0 * lam) := hI p hp
        _ = C₁ * (E₀ * G_0 * lam) := by dsimp only [C₁, E₀]; field_simp [hCs.ne']
    have hI_low : (1 / 2 : ℝ) * (E₀ * G_0) ≤ I_lam := by
      have h1 := (abs_le.1 hI_bd).1
      nlinarith [show C₁ * (E₀ * G_0 * lam) = (C₁ * lam) * (E₀ * G_0) by ring,
        mul_le_mul_of_nonneg_right hC₁_lam (by positivity : 0 ≤ E₀ * G_0)]
    have hI_pos : 0 < I_lam := lt_of_lt_of_le (by positivity) hI_low
    have hN_bd : |N lam p - E₀ * A p| ≤ C₂ * (E₀ * lam) := by
      calc |N lam p - E₀ * A p|
          ≤ C_N * (Real.exp (-invTemp T β lam * f xStar) *
              (invTemp T β lam) ^ (-(d : ℝ) / 2) * lam) := hN p hp
        _ = C₂ * (E₀ * lam) := by dsimp only [C₂, E₀]; field_simp [hCs.ne']
    have hnum : |N lam p * G_0 - A p * I_lam| ≤ (C₂ + M_A * C₁) * E₀ * G_0 * lam := by
      have hsp : N lam p * G_0 - A p * I_lam =
          G_0 * (N lam p - E₀ * A p) + A p * (E₀ * G_0 - I_lam) := by ring
      rw [hsp]
      have h1 : |G_0 * (N lam p - E₀ * A p)| ≤ G_0 * (C₂ * (E₀ * lam)) := by
        rw [abs_mul, abs_of_pos hG0]; exact mul_le_mul_of_nonneg_left hN_bd hG0.le
      have h2 : |A p * (E₀ * G_0 - I_lam)| ≤ M_A * (C₁ * (E₀ * G_0 * lam)) := by
        rw [abs_mul, abs_sub_comm]; exact mul_le_mul (hA_bd p hp) hI_bd (abs_nonneg _) hMA
      have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
      linarith [show G_0 * (C₂ * (E₀ * lam)) + M_A * (C₁ * (E₀ * G_0 * lam)) =
        (C₂ + M_A * C₁) * E₀ * G_0 * lam by ring]
    rw [div_sub_div _ _ hI_pos.ne' hG0.ne', abs_div, abs_of_pos (mul_pos hI_pos hG0)]
    have hden_low : (1 / 2 : ℝ) * E₀ * g_min * G_0 ≤ I_lam * G_0 := by
      have h1 : (1 / 2 : ℝ) * (E₀ * g_min) ≤ I_lam :=
        le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG0_ge hE₀.le) (by norm_num))
          hI_low
      calc (1 / 2 : ℝ) * E₀ * g_min * G_0 = ((1 / 2 : ℝ) * (E₀ * g_min)) * G_0 := by ring
        _ ≤ I_lam * G_0 := mul_le_mul_of_nonneg_right h1 hG0.le
    calc |N lam p * G_0 - I_lam * A p| / (I_lam * G_0)
        = |N lam p * G_0 - A p * I_lam| / (I_lam * G_0) := by ring_nf
      _ ≤ ((C₂ + M_A * C₁) * E₀ * G_0 * lam) / ((1 / 2 : ℝ) * E₀ * g_min * G_0) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_low
      _ = (2 * (C₂ + M_A * C₁) / g_min) * lam := by field_simp [hE₀.ne', hG0.ne', hg_min.ne']
      _ ≤ (2 * (C₂ + M_A * C₁) / g_min + 1) * lam := by nlinarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]
    exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hp ↦ False.elim hp⟩

/-- **Proposition 3.12(3) (`Proposition \ref{laplace_prop}`, `\eqref{laplace_a}`).**
Uniformly for `(t, x) ∈ K` (`K ⊆ [0, T) × ℝ^d` compact),
`a_λ(t, x) = x^* + O(λ)` as `λ ↓ 0`. -/
theorem laplace_a {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      ‖barycenter f T β lam p.1 p.2 - xStar‖ ≤ C * lam := by
  by_cases hKne : K.Nonempty
  · obtain ⟨_, _, G₀, hG₀, G₁, hG₁, G₂, hG₂, B₂, hB₂, _, hg_b0, hg_b1, hg_b2, hg_mom2⟩ :=
      exists_diffHeatKernel_compact_bounds hβ hK hKne hKT xStar
    have hcoord : ∀ i : Fin d, ∃ C_i > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
        |(∫ y, (y i - xStar i) * diffHeatKernel β (T - p.1) (p.2 - y) *
            Real.exp (-invTemp T β lam * f y)) /
          (∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y))| ≤
          C_i * lam := fun i ↦ by
      obtain ⟨C_N, hCN, hev_N⟩ := uniform_laplace_weighted hf hT hβ hK
        (W := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ rfl) (m := 0) (fun _ ↦ by simp)
        (g := fun p y ↦ (y i - xStar i) * diffHeatKernel β (T - p.1) (p.2 - y))
        (fun p _ ↦ ((EuclideanSpace.proj i).continuous.sub continuous_const).mul
          ((contDiff_diffHeatKernel (d := d) (k := 0) β (T - p.1)).continuous.comp
            (continuous_const.sub continuous_id)))
        (B₀ := G₀ + B₂) (by positivity)
        (fun p hp _ _ y ↦ by
          have ht_pos : 0 < T - p.1 := sub_pos.2 (hKT hp).1
          rw [one_mul, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one, abs_mul,
            abs_of_pos (diffHeatKernel_pos hβ ht_pos _)]
          have hy_le : |y i - xStar i| ≤ 1 + ‖y - xStar‖ ^ 2 := by
            have h1 : |y i - xStar i| ≤ ‖y - xStar‖ := PiLp.norm_apply_le (y - xStar) i
            nlinarith [sq_nonneg (‖y - xStar‖ - 1), norm_nonneg (y - xStar)]
          calc |y i - xStar i| * diffHeatKernel β (T - p.1) (p.2 - y)
              ≤ (1 + ‖y - xStar‖ ^ 2) * diffHeatKernel β (T - p.1) (p.2 - y) :=
                mul_le_mul_of_nonneg_right hy_le (diffHeatKernel_pos hβ ht_pos _).le
            _ = diffHeatKernel β (T - p.1) (p.2 - y) +
                  ‖y - xStar‖ ^ 2 * diffHeatKernel β (T - p.1) (p.2 - y) := by ring
            _ ≤ G₀ + B₂ := add_le_add (hg_b0 p hp y) (hg_mom2 p hp y))
        zero_lt_one hG₀ (by positivity) (by positivity)
        (fun p hp ↦ (coord_diff_mul_diffHeatKernel_bounds hβ (sub_pos.2 (hKT hp).1) hG₀ hG₁ hG₂
          (hg_b0 p hp) (hg_b1 p hp) (hg_b2 p hp) i).1)
        (fun p hp y hy ↦ (coord_diff_mul_diffHeatKernel_bounds hβ (sub_pos.2 (hKT hp).1) hG₀ hG₁ hG₂
          (hg_b0 p hp) (hg_b1 p hp) (hg_b2 p hp) i).2.1 y hy)
        (fun p hp y hy ↦ (coord_diff_mul_diffHeatKernel_bounds hβ (sub_pos.2 (hKT hp).1) hG₀ hG₁ hG₂
          (hg_b0 p hp) (hg_b1 p hp) (hg_b2 p hp) i).2.2.1 y hy)
        (fun p hp y hy ↦ (coord_diff_mul_diffHeatKernel_bounds hβ (sub_pos.2 (hKT hp).1) hG₀ hG₁ hG₂
          (hg_b0 p hp) (hg_b1 p hp) (hg_b2 p hp) i).2.2.2 y hy)
      have hev_N' : ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
          |(∫ y, (y i - xStar i) * diffHeatKernel β (T - p.1) (p.2 - y) *
              Real.exp (-invTemp T β lam * f y)) -
            Real.exp (-invTemp T β lam * f xStar) *
              (invTemp T β lam) ^ (-(d : ℝ) / 2) * laplaceConst f xStar * 0| ≤
            C_N * (Real.exp (-invTemp T β lam * f xStar) *
              (invTemp T β lam) ^ (-(d : ℝ) / 2) * lam) := by
        filter_upwards [hev_N] with lam hlam p hp
        have h1 := hlam p hp
        simp only [one_mul, sub_self, zero_mul, mul_zero] at h1 ⊢
        exact h1
      obtain ⟨C_i, hCi, hev_i⟩ := laplace_ratio_bound hf hT hβ hK hKT
        (fun lam p ↦ ∫ y, (y i - xStar i) * diffHeatKernel β (T - p.1) (p.2 - y) *
          Real.exp (-invTemp T β lam * f y)) (fun _ ↦ 0) le_rfl hCN
        (fun _ _ ↦ by simp) hev_N'
      refine ⟨C_i, hCi, ?_⟩
      filter_upwards [hev_i] with lam hlam p hp
      simpa only [zero_div, sub_zero] using hlam p hp
    choose C_vec hC_pos hev_vec using hcoord
    have hC_sum_nn : 0 ≤ ∑ i : Fin d, C_vec i := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
    refine ⟨(∑ i : Fin d, C_vec i) + 1, by linarith, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_all.2 hev_vec] with
      lam (hlam : 0 < lam) hvec p hp
    have ht_lt : p.1 < T := (hKT hp).1
    have hcoord_diff : ∀ i : Fin d, (barycenter f T β lam p.1 p.2 - xStar) i =
        (∫ y, (y i - xStar i) * diffHeatKernel β (T - p.1) (p.2 - y) *
          Real.exp (-invTemp T β lam * f y)) /
        (∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y)) :=
      fun i ↦ by
      have hint_d := integrable_condTermDensity hf.uniqueMin.basic hT hβ hlam ht_lt p.2
      have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          condTermDensity f T β lam p.1 p.2 y • y) := by
        have hfun : condTermDensity f T β lam p.1 p.2 = fun y ↦
            diffHeatKernel β (T - p.1) (p.2 - y) *
              (Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam) /
              hLambda f T β lam p.1 p.2 :=
            funext fun y ↦ by rw [condTermDensity_def, gibbsDensity_def]
        have hcont_d : Continuous (condTermDensity f T β lam p.1 p.2) := by
          rw [hfun]
          exact (((contDiff_diffHeatKernel (d := d) (k := 0) β (T - p.1)).continuous.comp
            (continuous_const.sub continuous_id)).mul
            ((Real.continuous_exp.comp (continuous_const.mul
              hf.uniqueMin.basic.contDiff.continuous)).div_const _)).div_const _
        refine (integrable_norm_pow_mul_condTermDensity hf.uniqueMin.basic hT hβ hlam ht_lt p.2 1
          ).mono' (hcont_d.smul continuous_id).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (condTermDensity_pos hf.uniqueMin.basic
          hT hβ hlam ht_lt p.2 y), pow_one, mul_comm]
      have hproj : (∫ y, condTermDensity f T β lam p.1 p.2 y • y) i =
          ∫ y, condTermDensity f T β lam p.1 p.2 y * y i := by
        simpa [EuclideanSpace.coe_proj] using
          ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_y).symm
      have hint_yi : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
          condTermDensity f T β lam p.1 p.2 y * y i := by
        simpa [EuclideanSpace.coe_proj] using
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint_y
      have hconst : xStar i = ∫ y, condTermDensity f T β lam p.1 p.2 y * xStar i := by
        rw [integral_mul_const, integral_condTermDensity hf.uniqueMin.basic hT hβ hlam ht_lt p.2,
          one_mul]
      conv_lhs =>
        rw [PiLp.sub_apply, barycenter_eq_integral hf.uniqueMin.basic hT hβ hlam ht_lt p.2,
          hproj, hconst, ← integral_sub hint_yi (hint_d.mul_const _)]
      have hM_ne : partitionFunc f T β lam ≠ 0 :=
        (partitionFunc_pos hf.uniqueMin.basic hT hβ hlam).ne'
      have hh_eq : hLambda f T β lam p.1 p.2 =
          (∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y)) /
          partitionFunc f T β lam := by
        rw [hLambda_eq_integral]; simp only [gibbsDensity_def, mul_div_assoc', integral_div]
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [condTermDensity_def, gibbsDensity_def, hh_eq]
      field_simp [hM_ne]
    have hnorm_l1 : ‖barycenter f T β lam p.1 p.2 - xStar‖ ≤
        ∑ i : Fin d, |(barycenter f T β lam p.1 p.2 - xStar) i| := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      simpa only [Real.norm_eq_abs] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun i : Fin d ↦ |(barycenter f T β lam p.1 p.2 - xStar) i|)
          (fun _ _ ↦ abs_nonneg _)
    calc ‖barycenter f T β lam p.1 p.2 - xStar‖
        ≤ ∑ i : Fin d, |(barycenter f T β lam p.1 p.2 - xStar) i| := hnorm_l1
      _ ≤ ∑ i : Fin d, C_vec i * lam := Finset.sum_le_sum fun i _ ↦ by
          rw [hcoord_diff i]; exact hvec i p hp
      _ = (∑ i : Fin d, C_vec i) * lam := (Finset.sum_mul _ _ _).symm
      _ ≤ ((∑ i : Fin d, C_vec i) + 1) * lam := by nlinarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]
    exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hp ↦ False.elim hp⟩

/-- **Proposition 3.12(4) (`Proposition \ref{laplace_prop}`, `\eqref{laplace_u}`).**
Uniformly for `(t, x) ∈ K` (`K ⊆ [0, T) × ℝ^d` compact),
`u_λ^*(t, x) = -(x - x^*) / (T - t) + O(λ)` as `λ ↓ 0`. -/
theorem laplace_u {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      ‖optimalDrift f T β lam p.1 p.2 - (-((T - p.1)⁻¹ • (p.2 - xStar)))‖ ≤ C * lam := by
  by_cases hKne : K.Nonempty
  · obtain ⟨C_a, hCa, hev_a⟩ := laplace_a hf hT hβ hK hKT
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      hK.exists_isMinOn hKne
        ((continuous_const : Continuous fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ T).sub
          continuous_fst).continuousOn
    set δ_K : ℝ := T - p₀.1
    have hδ_K : 0 < δ_K := sub_pos.2 (hKT hp₀_mem).1
    refine ⟨δ_K⁻¹ * C_a, by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hev_a] with lam (hlam : 0 < lam) ha p hp
    have ht_lt : p.1 < T := (hKT hp).1
    have ht_low : δ_K ≤ T - p.1 := hp₀_min hp
    have hdiff : optimalDrift f T β lam p.1 p.2 - (-((T - p.1)⁻¹ • (p.2 - xStar))) =
        (T - p.1)⁻¹ • (barycenter f T β lam p.1 p.2 - xStar) := by
      rw [optimalDrift_eq_barycentric hf.uniqueMin.basic hT hβ hlam ht_lt p.2, one_div]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sub_pos.2 ht_lt))]
    have hinv_le : (T - p.1)⁻¹ ≤ δ_K⁻¹ := inv_anti₀ hδ_K ht_low
    calc (T - p.1)⁻¹ * ‖barycenter f T β lam p.1 p.2 - xStar‖
        ≤ δ_K⁻¹ * (C_a * lam) := mul_le_mul hinv_le (ha p hp) (norm_nonneg _) (by positivity)
      _ = (δ_K⁻¹ * C_a) * lam := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]
    exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hp ↦ False.elim hp⟩

/-- **Proposition 3.12(5) (`Proposition \ref{laplace_prop}`, `\eqref{laplace_V}`).**
Uniformly for `(t, x) ∈ K` (`K ⊆ [0, T) × ℝ^d` compact),
`V_λ(t, x) = f_* + (2λβ / T) ((d/2) log α_λ - log(C_* G_{T-t}(x - x^*))) + O(λ²)` as `λ ↓ 0`. -/
theorem laplace_V {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : NondegenerateAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      |valueFun f T β lam p.1 p.2 -
        (f xStar + (2 * lam * β / T) *
          ((d : ℝ) / 2 * Real.log (invTemp T β lam) -
            Real.log (laplaceConst f xStar * diffHeatKernel β (T - p.1) (p.2 - xStar))))| ≤
        C * lam ^ 2 := by
  obtain ⟨C_I, hCI, hev_I⟩ := laplace_integral hf hT hβ hK hKT
  set C_star : ℝ := laplaceConst f xStar
  have hCs : 0 < C_star := laplaceConst_pos hf.posDef_hessian
  set C₁ : ℝ := C_I / C_star
  have hC₁ : 0 < C₁ := div_pos hCI hCs
  refine ⟨4 * β * C₁ / T + 1, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < 1 / (2 * C₁)), hev_I] with
    lam ⟨hlam, hlam_le⟩ hI p hp
  have ht_lt : p.1 < T := (hKT hp).1
  set α : ℝ := invTemp T β lam
  have hα : 0 < α := invTemp_pos hT hβ hlam
  set G_0 : ℝ := diffHeatKernel β (T - p.1) (p.2 - xStar)
  have hG0 : 0 < G_0 := diffHeatKernel_pos hβ (sub_pos.2 ht_lt) _
  set P₀ : ℝ := Real.exp (-α * f xStar) * α ^ (-(d : ℝ) / 2) * (C_star * G_0)
  have hP₀ : 0 < P₀ := by positivity
  set I_lam : ℝ := ∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-α * f y)
  have hI_bd : |I_lam - P₀| ≤ C₁ * lam * P₀ := by
    calc |I_lam - P₀|
        ≤ C_I * (Real.exp (-α * f xStar) * α ^ (-(d : ℝ) / 2) * G_0 * lam) := by
          simpa only [P₀, C_star, G_0, α, mul_assoc] using hI p hp
      _ = C₁ * lam * P₀ := by dsimp only [C₁, P₀]; field_simp [hCs.ne']
  have hC₁_lam : C₁ * lam ≤ 1 / 2 := by
    calc C₁ * lam ≤ C₁ * (1 / (2 * C₁)) := mul_le_mul_of_nonneg_left hlam_le hC₁.le
      _ = 1 / 2 := by field_simp [hC₁.ne']
  have hratio_low : (1 / 2 : ℝ) ≤ I_lam / P₀ := by
    rw [le_div_iff₀ hP₀]
    have h1 := (abs_le.1 hI_bd).1
    nlinarith [mul_le_mul_of_nonneg_right hC₁_lam hP₀.le]
  have hI_pos : 0 < I_lam := by
    have : (1 / 2 : ℝ) * P₀ ≤ I_lam := (le_div_iff₀ hP₀).1 hratio_low
    linarith
  have hratio_sub : |I_lam / P₀ - 1| ≤ C₁ * lam := by
    rw [div_sub_one hP₀.ne', abs_div, abs_of_pos hP₀, div_le_iff₀ hP₀]
    exact hI_bd
  have hlog_bd : |Real.log (I_lam / P₀)| ≤ 2 * C₁ * lam := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hpos_r : 0 < I_lam / P₀ := by linarith
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hpos_r)
      rw [Real.log_inv] at h1
      have h2 : (I_lam / P₀)⁻¹ - 1 ≤ 2 * C₁ * lam := by
        rw [inv_eq_one_div, div_sub_one hpos_r.ne', div_le_iff₀ hpos_r]
        have h3 : 1 - I_lam / P₀ ≤ C₁ * lam := by linarith [(abs_le.1 hratio_sub).1]
        nlinarith [mul_nonneg hC₁.le hlam.le]
      linarith
    · exact (Real.log_le_sub_one_of_pos (by linarith)).trans
        (by linarith [(abs_le.1 hratio_sub).2, mul_nonneg hC₁.le hlam.le])
  have hlogP₀ : Real.log P₀ =
      -α * f xStar + (-(d : ℝ) / 2) * Real.log α + Real.log (C_star * G_0) := by
    dsimp only [P₀]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_rpow hα]
  have hV_eq : valueFun f T β lam p.1 p.2 = -(2 * lam * β / T) * Real.log I_lam :=
    valueFun_eq_neg_log_integral hf.uniqueMin.basic hT hβ hlam ht_lt p.2
  have hα_prod : (2 * lam * β / T) * α = 1 := by
    dsimp only [α, invTemp_def]; field_simp [hT.ne', hβ.ne', hlam.ne']
  have hlog_sub : Real.log I_lam -
      (-α * f xStar + (-(d : ℝ) / 2) * Real.log α + Real.log (C_star * G_0)) =
      Real.log (I_lam / P₀) := by
    rw [Real.log_div hI_pos.ne' hP₀.ne', hlogP₀]
  have hdiff_eq :
      valueFun f T β lam p.1 p.2 -
        (f xStar + (2 * lam * β / T) *
          ((d : ℝ) / 2 * Real.log α - Real.log (C_star * G_0))) =
      -(2 * lam * β / T) * Real.log (I_lam / P₀) := by
    rw [hV_eq]
    calc -(2 * lam * β / T) * Real.log I_lam -
          (f xStar + (2 * lam * β / T) *
            ((d : ℝ) / 2 * Real.log α - Real.log (C_star * G_0)))
        = ((2 * lam * β / T) * α - 1) * f xStar -
            (2 * lam * β / T) * (Real.log I_lam -
              (-α * f xStar + (-(d : ℝ) / 2) * Real.log α + Real.log (C_star * G_0))) := by ring
      _ = -(2 * lam * β / T) * Real.log (I_lam / P₀) := by rw [hα_prod, hlog_sub]; ring
  rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * lam * β / T)]
  calc (2 * lam * β / T) * |Real.log (I_lam / P₀)|
      ≤ (2 * lam * β / T) * (2 * C₁ * lam) :=
        mul_le_mul_of_nonneg_left hlog_bd (by positivity)
    _ = (4 * β * C₁ / T) * lam ^ 2 := by ring
    _ ≤ (4 * β * C₁ / T + 1) * lam ^ 2 := by nlinarith [sq_nonneg lam]

end LaplaceAsymptotics

end Papers.arxiv_2605_24485

end
