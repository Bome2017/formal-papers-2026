module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, P. -C. Hang, "Equal-Phase
   Monotonicity for Weighted Jacobi-Radau Functions and Jacobi Lebesgue Constants",
   arXiv:2609.13030, https://arxiv.org/abs/2609.13030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_13030/README.md.
-/

public import Papers.arxiv_2609_13030.PruferPhase

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# Equal-Phase Monotonicity and Comparison for Weighted Jacobi–Radau Functions

Formalizes Section 4 (`\ref{sec:comparison}`) of K. Castillo and P.-C. Hang, *Equal-Phase
Monotonicity for Weighted Jacobi--Radau Functions and Jacobi Lebesgue Constants*
(`arXiv:2609.13030`).

## Main declarations and source correspondence

All declarations live in `namespace Papers.arxiv_2609_13030` and correspond to Sections 4.1–4.2
(`\ref{sec:comparison}`) of `JacobiLebesgue.tex` (with the global
damping comparison, continuous equal-phase amplitude comparison, and extrema monotonicity
formalized in `Papers.arxiv_2609_13030.EqualPhaseComparison`, and small-phase sharpness
formalized in `Papers.arxiv_2609_13030.EqualPhaseSharpness`):

* Ordering of consecutive Prüfer phases and their inverses (`\ref{lem:phase-comparison}`,
  `\eqref{eq:phase-ordering}`, `\eqref{eq:inverse-ordering}`):
  `pruferPhase_lt_succ`, `pruferPhaseInv_succ_lt`.
* Normalised damping coefficient and phase speed (`\eqref{eq:qD-definition}`,
  `\eqref{eq:D-positive}`):
  `normDamping`, `normDamping_def`, `normDamping_pos`, `phaseSpeedFactor`,
  `phaseSpeedFactor_def`, `phaseSpeedFactor_eq_deriv_div`, `phaseSpeedFactor_pos`,
  `hasDerivAt_pruferPhaseInv_eq`.
* Small-phase Taylor expansions and local phase-inverse existence (`\eqref{eq:H-left-expansion}`,
  `\eqref{eq:phase-left-expansion}`, `\eqref{eq:boundary-H-expansion}`,
  `\eqref{eq:boundary-phase-expansion}`):
  `isBigO_radauDamping_one`, `isBigO_radauDamping_three`, `isBigO_radauDamping_five`,
  `isBigO_pruferPhase_id`, `isBigO_pruferPhase_five`, `isBigO_pruferPhase_boundary_seven`,
  `exists_local_inv_pruferPhase`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13030

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

section OrderingThePhases

private lemma radauFreq_lt_succ {β : ℝ} (hβ : -1 < β) (m : ℕ) :
    radauFreq β m < radauFreq β (m + 1) := by
  have hsq : radauFreq β m ^ 2 < radauFreq β (m + 1) ^ 2 := by
    rw [radauFreq_sq hβ m, radauFreq_sq hβ (m + 1)]
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  nlinarith [radauFreq_def β m ▸ Real.sqrt_nonneg ((m : ℝ) * ((m : ℝ) + β)),
    radauFreq_def β (m + 1) ▸ Real.sqrt_nonneg (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + β))]

private lemma pruferTerminalPhase_lt_succ (m : ℕ) :
    pruferTerminalPhase m < pruferTerminalPhase (m + 1) := by
  rw [pruferTerminalPhase_def, pruferTerminalPhase_def]
  push_cast
  nlinarith [Real.pi_pos]

private lemma pruferIntegrand_zero {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    pruferIntegrand β m 0 = radauFreq β m / 2 := by
  simp only [pruferIntegrand_def, Real.cos_zero, mul_one, radauAngular_zero, one_pow,
    deriv_radauAngular_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    deriv_jacobiRadau_one hβ hm]
  field_simp [(radauFreq_pos hβ hm).ne']
  ring

private lemma deriv_le_zero_of_pos_left {f : ℝ → ℝ} {a θ₀ c : ℝ} (ha : a < θ₀)
    (hf : HasDerivAt f c θ₀) (hf0 : f θ₀ = 0) (hpos : ∀ x ∈ Set.Ico a θ₀, 0 < f x) : c ≤ 0 := by
  refine le_of_tendsto_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt (Set.mem_Iio.mp hx))) tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with x hx
  rw [slope_def_field, hf0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos x ⟨hx.1.le, hx.2⟩).le (sub_nonpos.mpr hx.2.le)

/-- **Phase ordering** (`\ref{lem:phase-comparison}`, `\eqref{eq:phase-ordering}`):
for `-1 / 3 ≤ β`, `1 ≤ m`, and `θ ∈ (0, π]`, `ϕ_m(θ) < ϕ_{m+1}(θ)`. -/
theorem pruferPhase_lt_succ {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 Real.pi) :
    pruferPhase β m θ < pruferPhase β (m + 1) θ := by
  have hβ1 : -1 < β := by linarith
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt_pi
  · rw [pruferPhase_pi, pruferPhase_pi]
    exact pruferTerminalPhase_lt_succ m
  · let d : ℝ → ℝ := fun t ↦ pruferPhase β (m + 1) t - pruferPhase β m t
    have hd0 : d 0 = 0 := by simp [d]
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
    have hd_deriv0 : HasDerivAt d ((radauFreq β (m + 1) - radauFreq β m) / 2) 0 := by
      refine ((hasDerivAt_pruferPhase hβ1 (by omega) h0_mem).sub
        (hasDerivAt_pruferPhase hβ1 hm h0_mem)).congr_deriv ?_
      rw [pruferIntegrand_zero hβ1 (by omega), pruferIntegrand_zero hβ1 hm]
      ring
    have hslope_pos : 0 < (radauFreq β (m + 1) - radauFreq β m) / 2 :=
      half_pos (sub_pos.mpr (radauFreq_lt_succ hβ1 m))
    obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp hd_deriv0).eventually (Ioi_mem_nhds hslope_pos)))
    by_contra hle
    push Not at hle
    have hdθ : d θ ≤ 0 := sub_nonpos.mpr hle
    let t₁ : ℝ := min (η / 2) (θ / 2)
    have ht₁_pos : 0 < t₁ := lt_min (half_pos hη_pos) (half_pos hθ.1)
    have ht₁_lt_θ : t₁ < θ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hθ.1)
    have ht₁_lt_η : t₁ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
    have hdt₁_pos : 0 < d t₁ := by
      have hs := hη (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]; exact ht₁_lt_η)
        ht₁_pos.ne'
      rw [slope_def_field, hd0, sub_zero, sub_zero] at hs
      exact (div_pos_iff_of_pos_right ht₁_pos).mp hs
    have hd_cont : ContinuousOn d (Set.Icc t₁ θ) :=
      ((continuousOn_pruferPhase_Icc hβ (by omega)).sub
        (continuousOn_pruferPhase_Icc hβ hm)).mono
        fun _ hx ↦ ⟨le_trans ht₁_pos.le hx.1, le_trans hx.2 hθ.2⟩
    let Z : Set ℝ := Set.Icc t₁ θ ∩ d ⁻¹' {0}
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' ht₁_lt_θ.le hd_cont ⟨hdθ, hdt₁_pos.le⟩
    have hZ_bdd : BddBelow Z := ⟨t₁, fun _ hx ↦ hx.1.1⟩
    have hθ₀_mem : sInf Z ∈ Z :=
      (hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
        ⟨c, hc_mem, hc0⟩ hZ_bdd
    set θ₀ := sInf Z
    have ht₁_lt_θ₀ : t₁ < θ₀ := lt_of_le_of_ne hθ₀_mem.1.1 fun heq ↦ by
      have h0 : d θ₀ = 0 := hθ₀_mem.2
      rw [← heq] at h0
      linarith
    have hθ₀_Ioo : θ₀ ∈ Set.Ioo 0 Real.pi :=
      ⟨lt_trans ht₁_pos ht₁_lt_θ₀, lt_of_le_of_lt hθ₀_mem.1.2 hlt_pi⟩
    have hθ₀_Ioo' : θ₀ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hθ₀_Ioo.1, Real.pi_pos], hθ₀_Ioo.2⟩
    have hd_deriv : HasDerivAt d (radauFreq β (m + 1) - radauFreq β m) θ₀ := by
      have h1 : HasDerivAt (fun t ↦ pruferPhase β (m + 1) t - pruferPhase β m t)
          (pruferIntegrand β (m + 1) θ₀ - pruferIntegrand β m θ₀) θ₀ :=
        (hasDerivAt_pruferPhase hβ1 (by omega) hθ₀_Ioo').sub
          (hasDerivAt_pruferPhase hβ1 hm hθ₀_Ioo')
      have h1' : deriv (pruferPhase β (m + 1)) θ₀ = pruferIntegrand β (m + 1) θ₀ :=
        (hasDerivAt_pruferPhase hβ1 (by omega) hθ₀_Ioo').deriv
      have h2' : deriv (pruferPhase β m) θ₀ = pruferIntegrand β m θ₀ :=
        (hasDerivAt_pruferPhase hβ1 hm hθ₀_Ioo').deriv
      have hϕ_eq : pruferPhase β (m + 1) θ₀ = pruferPhase β m θ₀ := sub_eq_zero.mp hθ₀_mem.2
      refine h1.congr_deriv ?_
      rw [← h1', ← h2', deriv_pruferPhase_eq hβ1 (by omega) hθ₀_Ioo,
        deriv_pruferPhase_eq hβ1 hm hθ₀_Ioo, hϕ_eq]
      ring
    have hle_zero := deriv_le_zero_of_pos_left ht₁_lt_θ₀ hd_deriv hθ₀_mem.2 fun x hx ↦ by
      by_contra hx_le
      push Not at hx_le
      obtain ⟨e, he_mem, he0⟩ := intermediate_value_Icc' hx.1
        (hd_cont.mono fun _ hy ↦ ⟨hy.1, le_trans hy.2 (le_trans hx.2.le hθ₀_mem.1.2)⟩)
        ⟨hx_le, hdt₁_pos.le⟩
      linarith [csInf_le hZ_bdd (⟨⟨he_mem.1, le_trans he_mem.2 (le_trans hx.2.le hθ₀_mem.1.2)⟩,
        he0⟩ : e ∈ Z), he_mem.2, hx.2]
    linarith [radauFreq_lt_succ hβ1 m]

/-- **Inverse phase ordering** (`\ref{lem:phase-comparison}`, `\eqref{eq:inverse-ordering}`):
for `-1 / 3 ≤ β`, `1 ≤ m`, and `s ∈ (0, S_m]`, `Θ_{m+1}(s) < Θ_m(s)`. -/
theorem pruferPhaseInv_succ_lt {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 (pruferTerminalPhase m)) :
    pruferPhaseInv β (m + 1) s < pruferPhaseInv β m s := by
  have hs_m : s ∈ Set.Icc 0 (pruferTerminalPhase m) := ⟨hs.1.le, hs.2⟩
  have hs_m1 : s ∈ Set.Icc 0 (pruferTerminalPhase (m + 1)) :=
    ⟨hs.1.le, le_trans hs.2 (pruferTerminalPhase_lt_succ m).le⟩
  obtain ⟨hθm_mem, hϕm⟩ := pruferPhase_pruferPhaseInv hβ hm hs_m
  obtain ⟨hθm1_mem, hϕm1⟩ := pruferPhase_pruferPhaseInv hβ (by omega) hs_m1
  have hθm_pos : 0 < pruferPhaseInv β m s := lt_of_le_of_ne hθm_mem.1 fun h0 ↦ by
    rw [← h0, pruferPhase_zero] at hϕm
    linarith [hs.1]
  have hlt_ϕ : pruferPhase β (m + 1) (pruferPhaseInv β (m + 1) s) <
      pruferPhase β (m + 1) (pruferPhaseInv β m s) := by
    calc pruferPhase β (m + 1) (pruferPhaseInv β (m + 1) s)
        = s := hϕm1
      _ = pruferPhase β m (pruferPhaseInv β m s) := hϕm.symm
      _ < pruferPhase β (m + 1) (pruferPhaseInv β m s) :=
          pruferPhase_lt_succ hβ hm ⟨hθm_pos, hθm_mem.2⟩
  by_contra hle
  push Not at hle
  have hmono := (strictMonoOn_pruferPhase_Icc (m := m + 1) hβ (by omega)).monotoneOn
    hθm_mem hθm1_mem hle
  linarith [hlt_ϕ, hmono]

end OrderingThePhases

section NormalisedDampingAndPhaseSpeed

/-- Normalised damping coefficient `q_m(s) = H_β(Θ_m(s)) / ω_m` (`\eqref{eq:qD-definition}`). -/
@[expose] def normDamping (β : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  radauDamping β (pruferPhaseInv β m s) / radauFreq β m

/-- Definitional expansion of `normDamping`. -/
theorem normDamping_def (β : ℝ) (m : ℕ) (s : ℝ) :
    normDamping β m s = radauDamping β (pruferPhaseInv β m s) / radauFreq β m :=
  rfl

/-- Normalised phase-speed factor `D_m(s) = 1 - q_m(s) sin s cos s`
(`\eqref{eq:qD-definition}`). -/
@[expose] def phaseSpeedFactor (β : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  1 - normDamping β m s * Real.sin s * Real.cos s

/-- Definitional expansion of `phaseSpeedFactor`. -/
theorem phaseSpeedFactor_def (β : ℝ) (m : ℕ) (s : ℝ) :
    phaseSpeedFactor β m s = 1 - normDamping β m s * Real.sin s * Real.cos s :=
  rfl

private lemma pruferPhaseInv_mem_Ioo_of_mem_Ioo {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m)) :
    pruferPhaseInv β m s ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨hmem, heq⟩ := pruferPhase_pruferPhaseInv hβ hm (Set.Ioo_subset_Icc_self hs)
  exact ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ by rw [← h0, pruferPhase_zero] at heq; linarith [hs.1],
    lt_of_le_of_ne hmem.2 fun hpi ↦ by rw [hpi, pruferPhase_pi] at heq; linarith [hs.2]⟩

/-- Phase-speed identity `D_m(s) = ϕ_m'(Θ_m(s)) / ω_m` on `(0, S_m)` (`\eqref{eq:D-positive}`). -/
theorem phaseSpeedFactor_eq_deriv_div {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m)) :
    phaseSpeedFactor β m s =
      deriv (pruferPhase β m) (pruferPhaseInv β m s) / radauFreq β m := by
  have hβ1 : -1 < β := by linarith
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ1 hm).ne'
  have hθ := pruferPhaseInv_mem_Ioo_of_mem_Ioo hβ hm hs
  have hϕ := (pruferPhase_pruferPhaseInv hβ hm (Set.Ioo_subset_Icc_self hs)).2
  rw [deriv_pruferPhase_eq hβ1 hm hθ, hϕ, phaseSpeedFactor_def, normDamping_def]
  field_simp [hω]

/-- Strict positivity `0 < D_m(s)` on `(0, S_m)` (`\eqref{eq:D-positive}`). -/
theorem phaseSpeedFactor_pos {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m)) :
    0 < phaseSpeedFactor β m s := by
  rw [phaseSpeedFactor_eq_deriv_div hβ hm hs]
  exact div_pos (deriv_pruferPhase_pos hβ hm (pruferPhaseInv_mem_Ioo_of_mem_Ioo hβ hm hs))
    (radauFreq_pos (by linarith) hm)

/-- Positivity of `normDamping β m s` on `(0, S_m)` for `-1 / 3 ≤ β` and `1 ≤ m`. -/
lemma normDamping_pos {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m)) :
    0 < normDamping β m s :=
  div_pos (radauDamping_pos (by linarith) (pruferPhaseInv_mem_Ioo_of_mem_Ioo hβ hm hs))
    (radauFreq_pos (by linarith) hm)

/-- Derivative of `pruferPhaseInv β m` on `(0, S_m)` in terms of `phaseSpeedFactor`. -/
lemma hasDerivAt_pruferPhaseInv_eq {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m)) :
    HasDerivAt (pruferPhaseInv β m) (1 / (radauFreq β m * phaseSpeedFactor β m s)) s := by
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos (by linarith) hm).ne'
  refine (hasDerivAt_pruferPhaseInv hβ hm hs).congr_deriv ?_
  rw [phaseSpeedFactor_eq_deriv_div hβ hm hs]
  field_simp [hω]

end NormalisedDampingAndPhaseSpeed

section SmallPhaseExpansionsAndLocalComparison

/-- Monomial dominance `x^k = O(x^n)` as `x → 0+` when `n ≤ k`. -/
lemma isBigO_pow_of_le {n k : ℕ} (hnk : n ≤ k) :
    (fun x : ℝ ↦ x ^ k) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ n) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos (pow_pos hx.1 k),
    abs_of_pos (pow_pos hx.1 n)]
  exact pow_le_pow_of_le_one hx.1.le hx.2.le hnk

/-- Triangle combination for asymptotic expansions at `0+`. -/
lemma isBigO_sub_of_taylor {f P Q : ℝ → ℝ} {k : ℕ}
    (hf : (fun x ↦ f x - P x) =O[𝓝[>] 0] (fun x ↦ x ^ k))
    (hPQ : (fun x ↦ P x - Q x) =O[𝓝[>] 0] (fun x ↦ x ^ k)) :
    (fun x ↦ f x - Q x) =O[𝓝[>] 0] (fun x ↦ x ^ k) :=
  (hf.add hPQ).congr_left fun x ↦ by ring

/-- Bounded remainder factor `R(θ) θ^k = O(θ^k)` as `θ → 0+`. -/
lemma isBigO_mul_pow_of_bounded {R : ℝ → ℝ} (k : ℕ)
    (hR : ∃ C : ℝ, ∀ θ ∈ Set.Ioo 0 1, |R θ| ≤ C) :
    (fun θ : ℝ ↦ R θ * θ ^ k) =O[𝓝[>] 0] (fun θ ↦ θ ^ k) := by
  obtain ⟨C, hC⟩ := hR
  refine isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hθ.1 k)]
  exact mul_le_mul_of_nonneg_right ((hC θ hθ).trans (le_max_left C 0)) (pow_nonneg hθ.1.le k)

/-- Elementary uniform bound on `|c₀ + c₂ θ^2 + c₄ θ^4|` for `θ ∈ (0, 1)`. -/
lemma abs_poly4_le (c₀ c₂ c₄ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    |c₀ + c₂ * θ ^ 2 + c₄ * θ ^ 4| ≤ |c₀| + |c₂| + |c₄| := by
  have hθ2 : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
  have hθ4 : θ ^ 4 ≤ 1 := by nlinarith [hθ.1, hθ.2, sq_nonneg θ]
  have h1 := abs_add_le (c₀ + c₂ * θ ^ 2) (c₄ * θ ^ 4)
  have h2 := abs_add_le c₀ (c₂ * θ ^ 2)
  rw [abs_mul, abs_of_nonneg (sq_nonneg θ)] at h2
  rw [abs_mul, abs_of_nonneg (pow_nonneg hθ.1.le 4)] at h1
  nlinarith [abs_nonneg c₂, abs_nonneg c₄]

/-- Integrating an `O(x^k)` derivative bound from `0` yields `O(x^{k+1})`. -/
lemma isBigO_of_deriv_le_pow {f f' : ℝ → ℝ} {δ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Icc 0 δ))
    (hf_deriv : ∀ x ∈ Set.Ioo 0 δ, HasDerivAt f (f' x) x)
    (hf' : f' =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ k)) :
    f =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (k + 1)) := by
  obtain ⟨C, hC_ev⟩ := isBigO_iff.mp hf'
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC_ev)
  let δ' : ℝ := min δ η
  have hδ'_pos : 0 < δ' := lt_min hδ hη_pos
  refine isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ'_pos] with s hs
  have hs_lt_δ : s < δ := lt_of_lt_of_le hs.2 (min_le_left _ _)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hs.1
    (hf_cont.mono fun x hx ↦ ⟨hx.1, le_trans hx.2 hs_lt_δ.le⟩)
    (fun x hx ↦ hf_deriv x ⟨hx.1, lt_trans hx.2 hs_lt_δ⟩)
  rw [hf0, sub_zero, sub_zero] at hc_eq
  have hc_lt_η : c < η := lt_trans hc_mem.2 (lt_of_lt_of_le hs.2 (min_le_right _ _))
  have hc_bound := hη (by rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]; exact hc_lt_η) hc_mem.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hc_mem.1 k)] at hc_bound
  have hfs : |f s| = |f' c| * s := by
    rw [show f s = f' c * s by field_simp [hs.1.ne'] at hc_eq; linarith, abs_mul,
      abs_of_pos hs.1]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs.1 (k + 1)), hfs, pow_succ]
  have h1 : |f' c| ≤ max C 0 * c ^ k :=
    hc_bound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hc_mem.1.le k))
  have h2 : max C 0 * c ^ k ≤ max C 0 * s ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_mem.1.le hc_mem.2.le k) (le_max_right C 0)
  exact (mul_le_mul_of_nonneg_right (h1.trans h2) hs.1.le).trans_eq (by ring)

private lemma tendsto_two_mul_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ 2 * u) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((continuous_id.const_mul (2 : ℝ)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0)),
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hu ↦ mul_pos two_pos hu)⟩

private lemma isBigO_sin_quintic_nhds :
    (fun u : ℝ ↦ Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120)) =O[𝓝 0] (fun u ↦ u ^ 7) := by
  have htay : ∀ u : ℝ, taylorWithinEval Real.sin 6 Set.univ 0 u = u - u ^ 3 / 6 + u ^ 5 / 120 := by
    intro u
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ, iteratedDeriv_zero, Real.sin_zero, sub_zero,
      iteratedDeriv_succ, Real.deriv_sin, Real.deriv_cos, Real.cos_zero, neg_zero, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  refine isBigO_iff.mpr ⟨(1 : ℝ) / ((Nat.factorial 7 : ℕ) : ℝ), Eventually.of_forall fun u ↦ ?_⟩
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := Real.sin) (n := 6) (M := 1)
    (x₀ := 0) (x := u)
    (fun _ _ ↦ (Real.contDiff_sin.of_le le_top).contDiffAt)
    (fun t _ ↦ by
      simp [iteratedDeriv_succ, iteratedDeriv_zero, Real.abs_cos_le_one])
  rw [htay, sub_zero] at hrem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  norm_num [Nat.factorial] at hrem ⊢
  linarith

private lemma isBigO_cos_quartic_nhds :
    (fun u : ℝ ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24)) =O[𝓝 0] (fun u ↦ u ^ 6) := by
  have htay : ∀ u : ℝ, taylorWithinEval Real.cos 5 Set.univ 0 u = 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    intro u
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ, iteratedDeriv_zero, Real.cos_zero, sub_zero,
      iteratedDeriv_succ, Real.deriv_cos, Real.sin_zero, neg_zero, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  refine isBigO_iff.mpr ⟨(1 : ℝ) / ((Nat.factorial 6 : ℕ) : ℝ), Eventually.of_forall fun u ↦ ?_⟩
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := Real.cos) (n := 5) (M := 1)
    (x₀ := 0) (x := u)
    (fun _ _ ↦ (Real.contDiff_cos.of_le le_top).contDiffAt)
    (fun t _ ↦ by
      simp [iteratedDeriv_succ, iteratedDeriv_zero, Real.abs_cos_le_one])
  rw [htay, sub_zero] at hrem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  norm_num [Nat.factorial] at hrem ⊢
  linarith

private lemma isBigO_sin_mul_cos_quintic_nhds :
    (fun u : ℝ ↦ Real.sin u * Real.cos u - (u - 2 / 3 * u ^ 3 + 2 / 15 * u ^ 5))
      =O[𝓝 0] (fun u ↦ u ^ 7) := by
  have h2u : Tendsto (fun u : ℝ ↦ 2 * u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.const_mul (2 : ℝ)).tendsto (0 : ℝ)
  have h7 : ((fun u : ℝ ↦ u ^ 7) ∘ fun u : ℝ ↦ 2 * u) =O[𝓝 0] (fun u : ℝ ↦ u ^ 7) :=
    isBigO_iff.mpr ⟨128, Eventually.of_forall fun u ↦ by
      dsimp only [Function.comp_def]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_mul, abs_of_pos two_pos]
      linarith [show (2 * |u|) ^ 7 = 128 * |u| ^ 7 by ring]⟩
  refine (((isBigO_sin_quintic_nhds.comp_tendsto h2u).const_mul_left (1 / 2 : ℝ)).trans
    h7).congr_left fun u ↦ ?_
  dsimp only [Function.comp_def]
  have h2 := Real.sin_two_mul u
  linarith

private lemma isBigO_sin_mul_cos_cubic :
    (fun u : ℝ ↦ Real.sin u * Real.cos u - (u - 2 / 3 * u ^ 3))
      =O[𝓝[>] 0] (fun u ↦ u ^ 5) :=
  isBigO_sub_of_taylor
    ((isBigO_sin_mul_cos_quintic_nhds.mono nhdsWithin_le_nhds).trans
      (isBigO_pow_of_le (by norm_num)))
    ((isBigO_pow_of_le (le_refl 5)).const_mul_left (2 / 15) |>.congr'
      (Eventually.of_forall fun u ↦ by ring) EventuallyEq.rfl)

private lemma isBigO_sin_mul_cos_linear :
    (fun u : ℝ ↦ Real.sin u * Real.cos u - u) =O[𝓝[>] 0] (fun u ↦ u ^ 3) :=
  isBigO_sub_of_taylor (isBigO_sin_mul_cos_cubic.trans (isBigO_pow_of_le (by norm_num)))
    ((isBigO_pow_of_le (le_refl 3)).const_mul_left (-2 / 3) |>.congr'
      (Eventually.of_forall fun u ↦ by ring) EventuallyEq.rfl)

/-- Quadratic Taylor expansion `sin^2 u = u^2 + O(u^4)` as `u → 0+`. -/
lemma isBigO_sin_sq_quadratic :
    (fun u : ℝ ↦ Real.sin u ^ 2 - u ^ 2) =O[𝓝[>] 0] (fun u ↦ u ^ 4) := by
  have hcos := ((isBigO_cos_quartic_nhds.mono nhdsWithin_le_nhds).comp_tendsto
    tendsto_two_mul_nhdsGT_zero).const_mul_left (-1 / 2 : ℝ)
  have h4_scale : ((fun u : ℝ ↦ u ^ 4) ∘ fun u : ℝ ↦ 2 * u) =O[𝓝[>] 0] (fun u : ℝ ↦ u ^ 4) :=
    isBigO_iff.mpr ⟨16, Eventually.of_forall fun u ↦ by
      dsimp only [Function.comp_def]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_mul, abs_of_pos two_pos]
      linarith [show (2 * |u|) ^ 4 = 16 * |u| ^ 4 by ring]⟩
  have h4 : (fun u : ℝ ↦ Real.sin u ^ 2 - (u ^ 2 - 1 / 3 * u ^ 4)) =O[𝓝[>] 0] (fun u ↦ u ^ 4) := by
    refine ((hcos.trans ((isBigO_pow_of_le (n := 4) (k := 6) (by norm_num)).comp_tendsto
      tendsto_two_mul_nhdsGT_zero)).trans h4_scale).congr_left fun u ↦ ?_
    dsimp only [Function.comp_def]
    have hc := Real.cos_two_mul u
    have hsc := Real.sin_sq_add_cos_sq u
    linarith
  exact isBigO_sub_of_taylor h4 ((isBigO_pow_of_le (le_refl 4)).const_mul_left (-1 / 3) |>.congr'
    (Eventually.of_forall fun u ↦ by ring) EventuallyEq.rfl)

private lemma isBigO_exp_sub_one :
    (fun u : ℝ ↦ Real.exp u - 1) =O[𝓝 0] (fun u ↦ u) := by
  simpa using (Real.hasDerivAt_exp 0).isBigO_sub

/-- Second-order Taylor remainder `exp u - (1 + u) = O(u^2)` at `0`. -/
lemma isBigO_exp_sub_linear :
    (fun u : ℝ ↦ Real.exp u - (1 + u)) =O[𝓝 0] (fun u ↦ u ^ 2) := by
  refine isBigO_iff.mpr ⟨Real.exp 1 / 2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hu
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := Real.exp) (n := 1) (M := Real.exp 1)
    (x₀ := 0) (x := u)
    (fun _ _ ↦ (Real.contDiff_exp.of_le le_top).contDiffAt)
    (fun t ht ↦ by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, Real.deriv_exp]
      rw [abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr (le_trans ht.2.le (max_le zero_le_one hu.2.le)))
  rw [taylorWithinEval_succ, taylor_within_zero_eval] at hrem
  simp only [iteratedDerivWithin_univ, Real.exp_zero, sub_zero, smul_eq_mul] at hrem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
  norm_num [Nat.factorial] at hrem
  linarith

private lemma isBigO_inv_sin_nhdsGT_zero :
    (fun θ : ℝ ↦ (Real.sin θ)⁻¹) =O[𝓝[>] 0] (fun θ ↦ θ⁻¹) := by
  refine isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
  have hsin_gt : θ - θ ^ 3 / 6 < Real.sin θ := Real.sin_gt_sub_cube hθ.1
  have hsin_ge : θ / 2 ≤ Real.sin θ := by nlinarith [hθ.1, hθ.2, sq_nonneg θ]
  have hsin_pos : 0 < Real.sin θ := by linarith [hθ.1]
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_pos),
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ.1),
    inv_le_comm₀ hsin_pos (mul_pos two_pos (inv_pos.mpr hθ.1))]
  have : (2 * θ⁻¹)⁻¹ = θ / 2 := by field_simp [hθ.1.ne']
  linarith

/-- Fifth-order small-angle expansion of `H_β(θ)` (`\eqref{eq:boundary-H-expansion}`). -/
lemma isBigO_radauDamping_five (β : ℝ) :
    (fun θ : ℝ ↦ radauDamping β θ -
        (1 / θ + (3 * β + 1) / 6 * θ + (15 * β + 7) / 360 * θ ^ 3))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 5) := by
  let Q : ℝ → ℝ := fun θ ↦ (3 * β + 1) / 6 * θ + (15 * β + 7) / 360 * θ ^ 3
  have hnum : (fun θ : ℝ ↦ (β + 1 - β * Real.cos θ) -
      (1 + β / 2 * θ ^ 2 - β / 24 * θ ^ 4)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 6) := by
    refine ((isBigO_cos_quartic_nhds.mono nhdsWithin_le_nhds).const_mul_left (-β)).congr_left
      fun θ ↦ ?_
    ring
  have hfactor : (fun θ : ℝ ↦ 1 / θ + Q θ) =O[𝓝[>] 0] (fun θ ↦ θ⁻¹) := by
    refine isBigO_iff.mpr ⟨1 + |3 * β + 1| / 6 + |15 * β + 7| / 360, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ.1)]
    have h1 : |1 / θ| = θ⁻¹ := by rw [one_div, abs_of_pos (inv_pos.mpr hθ.1)]
    have h2 : |Q θ| ≤ (|3 * β + 1| / 6 + |15 * β + 7| / 360) * θ⁻¹ := by
      dsimp only [Q]
      have hθ_le : θ ≤ θ⁻¹ := by
        have := (one_le_inv₀ hθ.1).mpr hθ.2.le
        linarith [hθ.2]
      have hθ3_le : θ ^ 3 ≤ θ⁻¹ := le_trans (by nlinarith [hθ.1, hθ.2, sq_nonneg θ]) hθ_le
      calc |(3 * β + 1) / 6 * θ + (15 * β + 7) / 360 * θ ^ 3|
          ≤ |(3 * β + 1) / 6 * θ| + |(15 * β + 7) / 360 * θ ^ 3| := abs_add_le _ _
        _ = |3 * β + 1| / 6 * θ + |15 * β + 7| / 360 * θ ^ 3 := by
            rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
              abs_of_pos (by norm_num : (0 : ℝ) < 360), abs_of_pos hθ.1,
              abs_of_pos (pow_pos hθ.1 3)]
        _ ≤ (|3 * β + 1| / 6 + |15 * β + 7| / 360) * θ⁻¹ := by
            nlinarith [abs_nonneg (3 * β + 1), abs_nonneg (15 * β + 7)]
    calc |1 / θ + Q θ| ≤ |1 / θ| + |Q θ| := abs_add_le _ _
      _ ≤ (1 + |3 * β + 1| / 6 + |15 * β + 7| / 360) * θ⁻¹ := by linarith
  have hprod1 : (fun θ : ℝ ↦ (Real.sin θ - (θ - θ ^ 3 / 6 + θ ^ 5 / 120)) * (1 / θ + Q θ))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 6) := by
    refine ((isBigO_sin_quintic_nhds.mono nhdsWithin_le_nhds).mul hfactor).congr'
      EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
    field_simp [hθ']
  have hprod2 : (fun θ : ℝ ↦ (θ - θ ^ 3 / 6 + θ ^ 5 / 120) * (1 / θ + Q θ) -
      (1 + β / 2 * θ ^ 2 - β / 24 * θ ^ 4)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 6) := by
    refine (isBigO_mul_pow_of_bounded 6 ⟨|-(3 * β + 2) / 1080| + |(15 * β + 7) / 43200| + |0|,
        fun _ hθ ↦ abs_poly4_le (-(3 * β + 2) / 1080) ((15 * β + 7) / 43200) 0 hθ⟩).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
    have hsplit : (θ - θ ^ 3 / 6 + θ ^ 5 / 120) * (1 / θ + Q θ) =
        (1 - θ ^ 2 / 6 + θ ^ 4 / 120) + (θ - θ ^ 3 / 6 + θ ^ 5 / 120) * Q θ := by
      field_simp [hθ']
    rw [hsplit]; dsimp only [Q]; ring
  have hsin_prod : (fun θ : ℝ ↦ Real.sin θ * (1 / θ + Q θ) -
      (1 + β / 2 * θ ^ 2 - β / 24 * θ ^ 4)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 6) :=
    (hprod1.add hprod2).congr_left fun θ ↦ by ring
  have hdiff_sin : (fun θ : ℝ ↦ Real.sin θ * (radauDamping β θ - (1 / θ + Q θ)))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 6) := by
    refine (hnum.sub hsin_prod).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    rw [radauDamping_def, mul_sub, mul_div_cancel₀ _ hsin_ne]
    ring
  refine (isBigO_inv_sin_nhdsGT_zero.mul hdiff_sin).congr' ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    dsimp only [Q]
    rw [← mul_assoc, inv_mul_cancel₀ hsin_ne, one_mul]
    ring
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
    field_simp [hθ']

/-- Third-order small-angle expansion of `H_β(θ)` (`\eqref{eq:H-left-expansion}`). -/
lemma isBigO_radauDamping_three (β : ℝ) :
    (fun θ : ℝ ↦ radauDamping β θ - (1 / θ + (3 * β + 1) / 6 * θ))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 3) :=
  isBigO_sub_of_taylor ((isBigO_radauDamping_five β).trans (isBigO_pow_of_le (by norm_num)))
    ((isBigO_pow_of_le (n := 3) (k := 3) (le_refl 3)).const_mul_left ((15 * β + 7) / 360) |>.congr'
      (Eventually.of_forall fun θ ↦ by ring) EventuallyEq.rfl)

/-- First-order small-angle expansion `H_β(θ) = 1 / θ + O(θ)`. -/
lemma isBigO_radauDamping_one (β : ℝ) :
    (fun θ : ℝ ↦ radauDamping β θ - 1 / θ) =O[𝓝[>] 0] (fun θ ↦ θ) := by
  have h1 : (fun θ : ℝ ↦ (1 / θ + (3 * β + 1) / 6 * θ) - 1 / θ) =O[𝓝[>] 0] (fun θ ↦ θ ^ 1) :=
    ((isBigO_pow_of_le (n := 1) (k := 1) (le_refl 1)).const_mul_left ((3 * β + 1) / 6)).congr'
      (Eventually.of_forall fun θ ↦ by ring) EventuallyEq.rfl
  simpa only [pow_one] using isBigO_sub_of_taylor
    ((isBigO_radauDamping_three β).trans (isBigO_pow_of_le (n := 1) (k := 3) (by norm_num))) h1

/-- Linear bound `ϕ_m(θ) = O(θ)` as `θ → 0+`. -/
lemma isBigO_pruferPhase_id {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    pruferPhase β m =O[𝓝[>] 0] (fun θ : ℝ ↦ θ) := by
  have hd := (hasDerivAt_pruferPhase hβ hm
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩).isBigO_sub.mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa [pruferPhase_zero] using hd

private lemma isBigO_sin_mul_cos_sub_id_sub :
    (fun p : ℝ × ℝ ↦
        (Real.sin p.1 * Real.cos p.1 - p.1) - (Real.sin p.2 * Real.cos p.2 - p.2))
      =O[𝓝 ((0 : ℝ), (0 : ℝ))] (fun p ↦ max |p.1| |p.2| ^ 2 * |p.1 - p.2|) := by
  refine isBigO_iff.mpr ⟨2, Eventually.of_forall fun p ↦ ?_⟩
  let h : ℝ → ℝ := fun x ↦ Real.sin x * Real.cos x - x
  let h' : ℝ → ℝ := fun x ↦ Real.cos (2 * x) - 1
  have hderiv : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x ↦ by
    refine ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x) |>.sub
      (hasDerivAt_id x)).congr_deriv ?_
    dsimp only [h']
    have hc := Real.cos_two_mul x
    have hsc := Real.sin_sq_add_cos_sq x
    linarith
  have hbound : ∀ x : ℝ, |h' x| ≤ 2 * x ^ 2 := fun x ↦ by
    dsimp only [h']
    have hc := Real.cos_two_mul x
    have hsc := Real.sin_sq_add_cos_sq x
    have h1 : Real.cos (2 * x) - 1 = -2 * Real.sin x ^ 2 := by linarith
    rw [h1, abs_mul, abs_neg, abs_of_pos two_pos, abs_pow]
    have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x)) 2
    rw [sq_abs (Real.sin x), sq_abs x] at hs
    rw [sq_abs (Real.sin x)]
    linarith
  have hc_bound : ∀ {a b c : ℝ}, a < c → c < b → |c| ≤ max |a| |b| := fun {a b c} hac hcb ↦
    abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ max |p.1| |p.2| ^ 2 * |p.1 - p.2|)]
  change |h p.1 - h p.2| ≤ 2 * (max |p.1| |p.2| ^ 2 * |p.1 - p.2|)
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h h' hlt
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) (fun x _ ↦ hderiv x)
    have hdiff : |h p.1 - h p.2| = |h' c| * |p.1 - p.2| := by
      have hsub : h p.2 - h p.1 = h' c * (p.2 - p.1) := by
        field_simp [(sub_ne_zero.mpr hlt.ne')] at hc_eq; linarith
      rw [abs_sub_comm (h p.1), hsub, abs_mul, abs_sub_comm p.2]
    rw [hdiff]
    have hc_sq : c ^ 2 ≤ max |p.1| |p.2| ^ 2 := by
      rw [← sq_abs c]
      exact pow_le_pow_left₀ (abs_nonneg c) (hc_bound hc_mem.1 hc_mem.2) 2
    exact (mul_le_mul_of_nonneg_right
      ((hbound c).trans (mul_le_mul_of_nonneg_left hc_sq two_pos.le))
      (abs_nonneg (p.1 - p.2))).trans_eq (by ring)
  · simp [h, heq]
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h h' hgt
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) (fun x _ ↦ hderiv x)
    have hdiff : |h p.1 - h p.2| = |h' c| * |p.1 - p.2| := by
      have hsub : h p.1 - h p.2 = h' c * (p.1 - p.2) := by
        field_simp [(sub_ne_zero.mpr hgt.ne')] at hc_eq; linarith
      rw [hsub, abs_mul]
    rw [hdiff]
    have hc_sq : c ^ 2 ≤ max |p.1| |p.2| ^ 2 := by
      rw [← sq_abs c, max_comm |p.1| |p.2|]
      exact pow_le_pow_left₀ (abs_nonneg c) (hc_bound hc_mem.1 hc_mem.2) 2
    exact (mul_le_mul_of_nonneg_right
      ((hbound c).trans (mul_le_mul_of_nonneg_left hc_sq two_pos.le))
      (abs_nonneg (p.1 - p.2))).trans_eq (by ring)

private lemma isBigO_pruferPhase_step {β : ℝ} (hβ : -1 < β) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {P P' : ℝ → ℝ} (_hP0 : P 0 = 0)
    (hP_cont : ContinuousOn P (Set.Icc 0 (Real.pi / 2)))
    (hP_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivAt P (P' θ) θ)
    (hP_id : P =O[𝓝[>] 0] (fun θ ↦ θ))
    (hP_ode : (fun θ ↦ P' θ + radauDamping β θ * (Real.sin (P θ) * Real.cos (P θ)) -
        radauFreq β m) =O[𝓝[>] 0] (fun θ ↦ θ ^ (2 * n)))
    (hu_prev : (fun θ ↦ pruferPhase β m θ - P θ) =O[𝓝[>] 0] (fun θ ↦ θ ^ (2 * n - 1))) :
    (fun θ ↦ pruferPhase β m θ - P θ) =O[𝓝[>] 0] (fun θ ↦ θ ^ (2 * n + 1)) := by
  let u : ℝ → ℝ := fun θ ↦ pruferPhase β m θ - P θ
  let g : ℝ → ℝ := fun θ ↦ θ * u θ
  let g' : ℝ → ℝ := fun θ ↦ u θ + θ * (deriv (pruferPhase β m) θ - P' θ)
  have hg0 : g 0 = 0 := by simp [g]
  have hϕ_cont : ContinuousOn (pruferPhase β m) (Set.Icc 0 (Real.pi / 2)) := fun θ hθ ↦
    (hasDerivAt_pruferPhase hβ hm ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2, Real.pi_pos]⟩).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) :=
    continuousOn_id.mul (hϕ_cont.sub hP_cont)
  have hg_deriv : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt g (g' θ) θ := fun θ hθ ↦ by
    have hθ' : θ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hϕd := hasDerivAt_pruferPhase hβ hm hθ'
    have hϕd' : HasDerivAt (pruferPhase β m) (deriv (pruferPhase β m) θ) θ := by rwa [hϕd.deriv]
    refine ((hasDerivAt_id θ).mul (hϕd'.sub (hP_deriv θ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)))
      |>.congr_deriv ?_
    dsimp only [g', u, Pi.sub_apply, id_eq]; ring
  have hθH_sub : (fun θ : ℝ ↦ θ * radauDamping β θ - 1) =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
    refine ((isBigO_refl (fun θ : ℝ ↦ θ) (𝓝[>] 0)).mul (isBigO_radauDamping_one β)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
      field_simp [hθ']
    · filter_upwards with θ; ring
  have hθH_one : (fun θ : ℝ ↦ θ * radauDamping β θ) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    have h1 := hθH_sub.trans (isBigO_pow_of_le (n := 0) (k := 2) (Nat.zero_le 2))
    simpa using h1.add (isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0))
  have ht1 : (fun θ : ℝ ↦ -θ * (P' θ + radauDamping β θ * (Real.sin (P θ) * Real.cos (P θ)) -
      radauFreq β m)) =O[𝓝[>] 0] (fun θ ↦ θ ^ (2 * n + 1)) := by
    refine (((isBigO_refl (fun θ : ℝ ↦ θ) (𝓝[>] 0)).neg_left).mul hP_ode).congr'
      EventuallyEq.rfl ?_
    filter_upwards with θ
    rw [pow_succ']
  have ht3 : (fun θ : ℝ ↦ -(θ * radauDamping β θ - 1) * u θ)
      =O[𝓝[>] 0] (fun θ ↦ θ ^ (2 * n + 1)) := by
    refine ((hθH_sub.neg_left).mul hu_prev).congr' EventuallyEq.rfl ?_
    filter_upwards with θ
    rw [← pow_add, show 2 + (2 * n - 1) = 2 * n + 1 by omega]
  have h0_tend : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hpair_tend : Tendsto (fun θ : ℝ ↦ (pruferPhase β m θ, P θ)) (𝓝[>] 0)
      (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    ((isBigO_pruferPhase_id hβ hm).trans_tendsto h0_tend).prodMk_nhds
      (hP_id.trans_tendsto h0_tend)
  have hsc_diff : (fun θ : ℝ ↦
      (Real.sin (pruferPhase β m θ) * Real.cos (pruferPhase β m θ) - pruferPhase β m θ) -
        (Real.sin (P θ) * Real.cos (P θ) - P θ))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ (2 * n + 1)) := by
    have hcomp := isBigO_sin_mul_cos_sub_id_sub.comp_tendsto hpair_tend
    obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp (isBigO_pruferPhase_id hβ hm)
    obtain ⟨C₂, hC₂⟩ := isBigO_iff.mp hP_id
    let M : ℝ := max (max C₁ C₂) 0
    have hmax_sq : (fun θ : ℝ ↦ max |pruferPhase β m θ| |P θ| ^ 2)
        =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
      refine isBigO_iff.mpr ⟨M ^ 2, ?_⟩
      filter_upwards [hC₁, hC₂, self_mem_nhdsWithin] with θ h1 h2 hθ
      have hθ_pos : 0 < θ := Set.mem_Ioi.mp hθ
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1 h2 ⊢
      rw [abs_of_pos hθ_pos] at h1 h2
      rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hθ_pos 2)]
      have hm_le : max |pruferPhase β m θ| |P θ| ≤ M * θ :=
        max_le (h1.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) hθ_pos.le))
          (h2.trans (mul_le_mul_of_nonneg_right
            (le_trans (le_max_right _ _) (le_max_left _ _)) hθ_pos.le))
      have hsq := pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hm_le 2
      linarith [show (M * θ) ^ 2 = M ^ 2 * θ ^ 2 by ring]
    refine hcomp.trans ((hmax_sq.mul hu_prev.norm_left).congr' ?_ ?_)
    · filter_upwards with θ
      dsimp only [Function.comp_def, u]
      rw [Real.norm_eq_abs]
    · filter_upwards with θ
      rw [← pow_add, show 2 + (2 * n - 1) = 2 * n + 1 by omega]
  have ht2 : (fun θ : ℝ ↦ -(θ * radauDamping β θ) *
      (Real.sin (pruferPhase β m θ) * Real.cos (pruferPhase β m θ) -
        Real.sin (P θ) * Real.cos (P θ) - u θ))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ (2 * n + 1)) := by
    refine ((hθH_one.neg_left).mul hsc_diff).congr' ?_ ?_
    · filter_upwards with θ; dsimp only [u]; ring
    · filter_upwards with θ; ring
  have hg'_big : g' =O[𝓝[>] 0] (fun θ ↦ θ ^ (2 * n + 1)) := by
    refine ((ht1.add ht2).add ht3).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with θ hθ
    have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    dsimp only [g', u]
    rw [deriv_pruferPhase_eq hβ hm hθ_Ioo]
    ring
  have hg_big := isBigO_of_deriv_le_pow (half_pos Real.pi_pos) hg0 hg_cont hg_deriv hg'_big
  refine ((isBigO_refl (fun θ : ℝ ↦ θ⁻¹) (𝓝[>] 0)).mul hg_big).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
    dsimp only [g, u]
    field_simp [hθ']
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
    rw [pow_succ']
    field_simp [hθ']

private lemma isBigO_pruferPhase_three {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    (fun θ : ℝ ↦ pruferPhase β m θ - radauFreq β m / 2 * θ) =O[𝓝[>] 0] (fun θ ↦ θ ^ 3) := by
  let ω := radauFreq β m
  have hlin : (fun θ : ℝ ↦ ω / 2 * θ) =O[𝓝[>] 0] (fun θ ↦ θ) :=
    (isBigO_refl (fun θ : ℝ ↦ θ) (𝓝[>] 0)).const_mul_left (ω / 2)
  refine isBigO_pruferPhase_step hβ hm (n := 1) (le_refl 1) (P := fun θ ↦ ω / 2 * θ)
    (P' := fun _ ↦ ω / 2) (by ring)
    (continuousOn_const.mul continuousOn_id)
    (fun θ _ ↦ ((hasDerivAt_id θ).const_mul (ω / 2)).congr_deriv (by ring))
    hlin ?_ (by simpa using (isBigO_pruferPhase_id hβ hm).sub hlin)
  have hsc : (fun θ : ℝ ↦ Real.sin (ω / 2 * θ) * Real.cos (ω / 2 * θ) - ω / 2 * θ)
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 3) := by
    have ht : Tendsto (fun θ : ℝ ↦ ω / 2 * θ) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_id.const_mul (ω / 2)).tendsto (0 : ℝ)).mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi 0)),
          eventually_nhdsWithin_iff.mpr
            (Eventually.of_forall fun _ hθ ↦ mul_pos (half_pos (radauFreq_pos hβ hm)) hθ)⟩
    exact (isBigO_sin_mul_cos_linear.comp_tendsto ht).trans (hlin.pow 3)
  have hH_inv : (fun θ : ℝ ↦ 1 / θ) =O[𝓝[>] 0] (fun θ ↦ θ⁻¹) := by
    simpa [one_div] using isBigO_refl (fun θ : ℝ ↦ θ⁻¹) (𝓝[>] 0)
  have hp1 : (fun θ : ℝ ↦ (radauDamping β θ - 1 / θ) * (ω / 2 * θ))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) :=
    ((isBigO_radauDamping_one β).mul hlin).congr' EventuallyEq.rfl
      (Eventually.of_forall fun θ ↦ by ring)
  have hp2 : (fun θ : ℝ ↦ (1 / θ) * (Real.sin (ω / 2 * θ) * Real.cos (ω / 2 * θ) - ω / 2 * θ))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) :=
    (hH_inv.mul hsc).congr' EventuallyEq.rfl (by
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
      field_simp [hθ'])
  have hp3 : (fun θ : ℝ ↦ (radauDamping β θ - 1 / θ) *
      (Real.sin (ω / 2 * θ) * Real.cos (ω / 2 * θ) - ω / 2 * θ)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) :=
    ((isBigO_radauDamping_one β).mul hsc).trans
      ((isBigO_pow_of_le (n := 2) (k := 4) (by norm_num)).congr'
        (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl)
  refine ((hp1.add hp2).add hp3).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
  dsimp only [ω]
  field_simp [hθ']; ring

/-- Fifth-order small-angle expansion of `ϕ_m(θ)` (`\eqref{eq:phase-left-expansion}`). -/
lemma isBigO_pruferPhase_five {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    (fun θ : ℝ ↦ pruferPhase β m θ -
        (radauFreq β m / 2 * θ +
          radauFreq β m * (radauFreq β m ^ 2 - 3 * β - 1) / 48 * θ ^ 3))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 5) := by
  let ω := radauFreq β m
  let a₁ : ℝ := ω / 2
  let a₃ : ℝ := ω * (ω ^ 2 - 3 * β - 1) / 48
  let P : ℝ → ℝ := fun θ ↦ a₁ * θ + a₃ * θ ^ 3
  let P' : ℝ → ℝ := fun θ ↦ a₁ + 3 * a₃ * θ ^ 2
  have hP_id : P =O[𝓝[>] 0] (fun θ ↦ θ) :=
    ((isBigO_refl (fun θ : ℝ ↦ θ) (𝓝[>] 0)).const_mul_left a₁).add
      (((isBigO_pow_of_le (n := 1) (k := 3) (by norm_num)).const_mul_left a₃).congr'
        (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ by ring))
  have hu3 : (fun θ : ℝ ↦ pruferPhase β m θ - P θ) =O[𝓝[>] 0] (fun θ ↦ θ ^ 3) :=
    isBigO_sub_of_taylor (isBigO_pruferPhase_three hβ hm)
      (((isBigO_pow_of_le (n := 3) (k := 3) (le_refl 3)).const_mul_left (-a₃)).congr'
        (Eventually.of_forall fun θ ↦ by dsimp only [P, a₁]; ring) EventuallyEq.rfl)
  refine isBigO_pruferPhase_step hβ hm (n := 2) (by norm_num) (P := P) (P' := P')
    (by simp [P])
    ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul (continuousOn_pow 3)))
    (fun θ _ ↦ (((hasDerivAt_id θ).const_mul a₁).add
      (((hasDerivAt_id θ).pow 3).const_mul a₃)).congr_deriv (by dsimp only [P', id_eq]; ring))
    hP_id ?_ hu3
  have hP_tend : Tendsto P (𝓝[>] 0) (𝓝 0) :=
    hP_id.trans_tendsto (continuous_id.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hsc_nhds : (fun u : ℝ ↦ Real.sin u * Real.cos u - (u - 2 / 3 * u ^ 3))
      =O[𝓝 0] (fun u ↦ u ^ 5) :=
    (isBigO_sin_mul_cos_quintic_nhds.trans (by
      refine isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
      exact pow_le_pow_of_le_one (abs_nonneg u) (abs_lt.mpr hu).le (by norm_num))).add
      ((isBigO_refl (fun u : ℝ ↦ u ^ 5) (𝓝 0)).const_mul_left (2 / 15)) |>.congr_left
        fun u ↦ by ring
  have hsc1 : (fun θ : ℝ ↦ Real.sin (P θ) * Real.cos (P θ) - (P θ - 2 / 3 * P θ ^ 3))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 5) :=
    (hsc_nhds.comp_tendsto hP_tend).trans (hP_id.pow 5)
  have hsc2 : (fun θ : ℝ ↦ (P θ - 2 / 3 * P θ ^ 3) -
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 5) := by
    refine (isBigO_mul_pow_of_bounded 5 ⟨|-2 * a₁ ^ 2 * a₃| + |-2 * a₁ * a₃ ^ 2| +
        |-2 / 3 * a₃ ^ 3|, fun _ hθ ↦ abs_poly4_le _ _ _ hθ⟩).congr' ?_ EventuallyEq.rfl
    filter_upwards with θ
    dsimp only [P]; ring
  have hsc : (fun θ : ℝ ↦ Real.sin (P θ) * Real.cos (P θ) -
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 5) :=
    isBigO_sub_of_taylor hsc1 hsc2
  have hH_inv : (fun θ : ℝ ↦ 1 / θ) =O[𝓝[>] 0] (fun θ ↦ θ⁻¹) := by
    simpa [one_div] using isBigO_refl (fun θ : ℝ ↦ θ⁻¹) (𝓝[>] 0)
  have hsc_id : (fun θ : ℝ ↦ a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3) =O[𝓝[>] 0] (fun θ ↦ θ) :=
    ((isBigO_refl (fun θ : ℝ ↦ θ) (𝓝[>] 0)).const_mul_left a₁).add
      (((isBigO_pow_of_le (n := 1) (k := 3) (by norm_num)).const_mul_left
        (a₃ - 2 / 3 * a₁ ^ 3)).congr'
        (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ by ring))
  have hp1 : (fun θ : ℝ ↦ (radauDamping β θ - (1 / θ + (3 * β + 1) / 6 * θ)) *
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 4) :=
    ((isBigO_radauDamping_three β).mul hsc_id).congr' EventuallyEq.rfl
      (Eventually.of_forall fun θ ↦ by ring)
  have hp2 : (fun θ : ℝ ↦ (1 / θ) * (Real.sin (P θ) * Real.cos (P θ) -
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3))) =O[𝓝[>] 0] (fun θ ↦ θ ^ 4) :=
    (hH_inv.mul hsc).congr' EventuallyEq.rfl (by
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
      field_simp [hθ'])
  have hp3 : (fun θ : ℝ ↦ (1 / θ + (3 * β + 1) / 6 * θ) *
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3) -
      (a₁ + (a₃ - 2 / 3 * a₁ ^ 3 + (3 * β + 1) / 6 * a₁) * θ ^ 2))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 4) := by
    refine ((isBigO_pow_of_le (n := 4) (k := 4) (le_refl 4)).const_mul_left
      ((3 * β + 1) / 6 * (a₃ - 2 / 3 * a₁ ^ 3))).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
      field_simp [hθ']; ring
    · filter_upwards with θ; ring
  have hp4 : (fun θ : ℝ ↦ (radauDamping β θ - 1 / θ) * (Real.sin (P θ) * Real.cos (P θ) -
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3))) =O[𝓝[>] 0] (fun θ ↦ θ ^ 4) :=
    ((isBigO_radauDamping_one β).mul hsc).trans
      ((isBigO_pow_of_le (n := 4) (k := 6) (by norm_num)).congr'
        (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl)
  refine ((hp1.add hp2).add (hp3.add hp4)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
  dsimp only [P', a₁, a₃, ω]
  field_simp [hθ']; ring

/-- Seventh-order small-angle expansion of `ϕ_m(θ)` at `β = -1/3`
(`\eqref{eq:boundary-phase-expansion}`). -/
lemma isBigO_pruferPhase_boundary_seven {m : ℕ} (hm : 1 ≤ m) :
    (fun θ : ℝ ↦ pruferPhase (-1 / 3) m θ -
        (radauFreq (-1 / 3) m / 2 * θ + radauFreq (-1 / 3) m ^ 3 / 48 * θ ^ 3 +
          (radauFreq (-1 / 3) m ^ 5 / 960 - radauFreq (-1 / 3) m / 2160) * θ ^ 5))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 7) := by
  have hβ : (-1 : ℝ) < -1 / 3 := by norm_num
  let ω := radauFreq (-1 / 3) m
  let a₁ : ℝ := ω / 2
  let a₃ : ℝ := ω ^ 3 / 48
  let a₅ : ℝ := ω ^ 5 / 960 - ω / 2160
  let P : ℝ → ℝ := fun θ ↦ a₁ * θ + a₃ * θ ^ 3 + a₅ * θ ^ 5
  let P' : ℝ → ℝ := fun θ ↦ a₁ + 3 * a₃ * θ ^ 2 + 5 * a₅ * θ ^ 4
  have hP_id : P =O[𝓝[>] 0] (fun θ ↦ θ) :=
    (((isBigO_refl (fun θ : ℝ ↦ θ) (𝓝[>] 0)).const_mul_left a₁).add
      (((isBigO_pow_of_le (n := 1) (k := 3) (by norm_num)).const_mul_left a₃).congr'
        (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ by ring))).add
      (((isBigO_pow_of_le (n := 1) (k := 5) (by norm_num)).const_mul_left a₅).congr'
        (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ by ring))
  have hu5 : (fun θ : ℝ ↦ pruferPhase (-1 / 3) m θ - P θ) =O[𝓝[>] 0] (fun θ ↦ θ ^ 5) := by
    have h5 := isBigO_pruferPhase_five hβ hm
    have ha3 : radauFreq (-1 / 3) m * (radauFreq (-1 / 3) m ^ 2 - 3 * (-1 / 3) - 1) / 48 = a₃ := by
      dsimp only [a₃, ω]; ring
    rw [ha3] at h5
    exact isBigO_sub_of_taylor h5
      (((isBigO_pow_of_le (n := 5) (k := 5) (le_refl 5)).const_mul_left (-a₅)).congr'
        (Eventually.of_forall fun θ ↦ by dsimp only [P, a₁]; ring) EventuallyEq.rfl)
  refine isBigO_pruferPhase_step hβ hm (n := 3) (by norm_num) (P := P) (P' := P')
    (by simp [P])
    (((continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.mul (continuousOn_pow 3))).add
      (continuousOn_const.mul (continuousOn_pow 5)))
    (fun θ _ ↦ ((((hasDerivAt_id θ).const_mul a₁).add
      (((hasDerivAt_id θ).pow 3).const_mul a₃)).add
      (((hasDerivAt_id θ).pow 5).const_mul a₅)).congr_deriv (by dsimp only [P', id_eq]; ring))
    hP_id ?_ hu5
  have hP_tend : Tendsto P (𝓝[>] 0) (𝓝 0) :=
    hP_id.trans_tendsto (continuous_id.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hsc1 : (fun θ : ℝ ↦ Real.sin (P θ) * Real.cos (P θ) -
      (P θ - 2 / 3 * P θ ^ 3 + 2 / 15 * P θ ^ 5)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 7) :=
    (isBigO_sin_mul_cos_quintic_nhds.comp_tendsto hP_tend).trans (hP_id.pow 7)
  have hP_sub3 : (fun θ : ℝ ↦ P θ - a₁ * θ) =O[𝓝[>] 0] (fun θ ↦ θ ^ 3) :=
    (((isBigO_pow_of_le (n := 3) (k := 3) (le_refl 3)).const_mul_left a₃).add
      ((isBigO_pow_of_le (n := 3) (k := 5) (by norm_num)).const_mul_left a₅)).congr_left
      fun θ ↦ by dsimp only [P]; ring
  have hcube : (fun θ : ℝ ↦ P θ ^ 3 - (a₁ ^ 3 * θ ^ 3 + 3 * a₁ ^ 2 * a₃ * θ ^ 5))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 7) := by
    let B : ℝ → ℝ := fun θ ↦ a₃ + a₅ * θ ^ 2
    let M : ℝ := |a₃| + |a₅|
    refine (isBigO_mul_pow_of_bounded
        (R := fun θ ↦ 3 * a₁ ^ 2 * a₅ + 3 * a₁ * B θ ^ 2 + B θ ^ 3 * θ ^ 2) 7
        ⟨3 * a₁ ^ 2 * |a₅| + 3 * |a₁| * M ^ 2 + M ^ 3, fun θ hθ ↦ ?_⟩).congr'
      ?_ EventuallyEq.rfl
    · have hθ2 : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
      have hB : |B θ| ≤ M := by
        dsimp only [B, M]
        have h1 := abs_add_le a₃ (a₅ * θ ^ 2)
        rw [abs_mul, abs_of_nonneg (sq_nonneg θ)] at h1
        nlinarith [abs_nonneg a₅]
      have hB2 : |B θ| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hB 2
      have hB3 : |B θ| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hB 3
      have hB3_le : |B θ| ^ 3 * θ ^ 2 ≤ M ^ 3 := by
        calc |B θ| ^ 3 * θ ^ 2 ≤ |B θ| ^ 3 * 1 :=
              mul_le_mul_of_nonneg_left hθ2 (pow_nonneg (abs_nonneg _) 3)
          _ = |B θ| ^ 3 := mul_one _
          _ ≤ M ^ 3 := hB3
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hB
      have h1 := abs_add_le (3 * a₁ ^ 2 * a₅ + 3 * a₁ * B θ ^ 2) (B θ ^ 3 * θ ^ 2)
      have h2 := abs_add_le (3 * a₁ ^ 2 * a₅) (3 * a₁ * B θ ^ 2)
      rw [abs_mul (3 * a₁ ^ 2), abs_mul 3, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        sq_abs, abs_mul (3 * a₁), abs_mul 3, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_pow] at h2
      rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg θ)] at h1
      nlinarith [abs_nonneg a₁, abs_nonneg a₅]
    · filter_upwards with θ
      have hP_eq : P θ = a₁ * θ + B θ * θ ^ 3 := by dsimp only [P, B]; ring
      rw [hP_eq]; dsimp only [B]; ring
  have hfifth : (fun θ : ℝ ↦ P θ ^ 5 - a₁ ^ 5 * θ ^ 5) =O[𝓝[>] 0] (fun θ ↦ θ ^ 7) := by
    have ha_id : (fun θ : ℝ ↦ a₁ * θ) =O[𝓝[>] 0] (fun θ ↦ θ) :=
      (isBigO_refl (fun θ : ℝ ↦ θ) (𝓝[>] 0)).const_mul_left a₁
    have h4 : (fun θ : ℝ ↦ P θ ^ 4 + P θ ^ 3 * (a₁ * θ) + P θ ^ 2 * (a₁ * θ) ^ 2 +
        P θ * (a₁ * θ) ^ 3 + (a₁ * θ) ^ 4) =O[𝓝[>] 0] (fun θ ↦ θ ^ 4) :=
      ((((hP_id.pow 4).add ((hP_id.pow 3).mul ha_id |>.congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ by ring))).add ((hP_id.pow 2).mul (ha_id.pow 2) |>.congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring))).add
        (hP_id.mul (ha_id.pow 3) |>.congr' EventuallyEq.rfl
          (Eventually.of_forall fun _ ↦ by ring))).add (ha_id.pow 4)
    refine (hP_sub3.mul h4).congr' ?_ ?_
    · filter_upwards with θ; ring
    · filter_upwards with θ; ring
  have hsc2 : (fun θ : ℝ ↦ (P θ - 2 / 3 * P θ ^ 3 + 2 / 15 * P θ ^ 5) -
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3 +
        (a₅ - 2 * a₁ ^ 2 * a₃ + 2 / 15 * a₁ ^ 5) * θ ^ 5)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 7) :=
    ((hcube.const_mul_left (-2 / 3)).add (hfifth.const_mul_left (2 / 15))).congr_left
      fun θ ↦ by dsimp only [P]; ring
  have hsc : (fun θ : ℝ ↦ Real.sin (P θ) * Real.cos (P θ) -
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3 +
        (a₅ - 2 * a₁ ^ 2 * a₃ + 2 / 15 * a₁ ^ 5) * θ ^ 5)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 7) :=
    isBigO_sub_of_taylor hsc1 hsc2
  have hH_bnd : (fun θ : ℝ ↦ radauDamping (-1 / 3) θ - (1 / θ + 1 / 180 * θ ^ 3))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 5) :=
    (isBigO_radauDamping_five (-1 / 3)).congr'
      (Eventually.of_forall fun θ ↦ by ring) EventuallyEq.rfl
  have hH_inv : (fun θ : ℝ ↦ 1 / θ) =O[𝓝[>] 0] (fun θ ↦ θ⁻¹) := by
    simpa [one_div] using isBigO_refl (fun θ : ℝ ↦ θ⁻¹) (𝓝[>] 0)
  have hsc_id : (fun θ : ℝ ↦ a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3 +
      (a₅ - 2 * a₁ ^ 2 * a₃ + 2 / 15 * a₁ ^ 5) * θ ^ 5) =O[𝓝[>] 0] (fun θ ↦ θ) :=
    (((isBigO_refl (fun θ : ℝ ↦ θ) (𝓝[>] 0)).const_mul_left a₁).add
      (((isBigO_pow_of_le (n := 1) (k := 3) (by norm_num)).const_mul_left
        (a₃ - 2 / 3 * a₁ ^ 3)).congr'
        (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ by ring))).add
      (((isBigO_pow_of_le (n := 1) (k := 5) (by norm_num)).const_mul_left
        (a₅ - 2 * a₁ ^ 2 * a₃ + 2 / 15 * a₁ ^ 5)).congr'
        (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ by ring))
  have hp1 : (fun θ : ℝ ↦ (radauDamping (-1 / 3) θ - (1 / θ + 1 / 180 * θ ^ 3)) *
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3 +
        (a₅ - 2 * a₁ ^ 2 * a₃ + 2 / 15 * a₁ ^ 5) * θ ^ 5)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 6) :=
    (hH_bnd.mul hsc_id).congr' EventuallyEq.rfl (Eventually.of_forall fun θ ↦ by ring)
  have hp2 : (fun θ : ℝ ↦ (1 / θ) * (Real.sin (P θ) * Real.cos (P θ) -
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3 +
        (a₅ - 2 * a₁ ^ 2 * a₃ + 2 / 15 * a₁ ^ 5) * θ ^ 5))) =O[𝓝[>] 0] (fun θ ↦ θ ^ 6) :=
    (hH_inv.mul hsc).congr' EventuallyEq.rfl (by
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
      field_simp [hθ'])
  have hp3 : (fun θ : ℝ ↦ (1 / θ + 1 / 180 * θ ^ 3) *
      (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3 +
        (a₅ - 2 * a₁ ^ 2 * a₃ + 2 / 15 * a₁ ^ 5) * θ ^ 5) -
      (a₁ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 2 +
        (a₅ - 2 * a₁ ^ 2 * a₃ + 2 / 15 * a₁ ^ 5 + a₁ / 180) * θ ^ 4))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 6) := by
    refine (isBigO_mul_pow_of_bounded 6 ⟨|1 / 180 * (a₃ - 2 / 3 * a₁ ^ 3)| +
        |1 / 180 * (a₅ - 2 * a₁ ^ 2 * a₃ + 2 / 15 * a₁ ^ 5)| + |0|,
        fun _ hθ ↦ abs_poly4_le _ _ _ hθ⟩).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
    field_simp [hθ']; ring
  have hp4 : (fun θ : ℝ ↦ (radauDamping (-1 / 3) θ - 1 / θ) *
      (Real.sin (P θ) * Real.cos (P θ) -
        (a₁ * θ + (a₃ - 2 / 3 * a₁ ^ 3) * θ ^ 3 +
          (a₅ - 2 * a₁ ^ 2 * a₃ + 2 / 15 * a₁ ^ 5) * θ ^ 5))) =O[𝓝[>] 0] (fun θ ↦ θ ^ 6) :=
    ((isBigO_radauDamping_one (-1 / 3)).mul hsc).trans
      ((isBigO_pow_of_le (n := 6) (k := 8) (by norm_num)).congr'
        (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl)
  refine ((hp1.add hp2).add (hp3.add hp4)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
  dsimp only [P', a₁, a₃, a₅, ω]
  field_simp [hθ']; ring

private lemma pruferPhase_pos_on_Ioo {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < pruferPhase β m θ := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hd0 := hasDerivAt_pruferPhase hβ hm h0_mem
  rw [pruferIntegrand_zero hβ hm] at hd0
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hd0).eventually
      (Ioi_mem_nhds (half_pos (radauFreq_pos hβ hm)))))
  by_contra hle
  push Not at hle
  let t₁ : ℝ := min (η / 2) (θ / 2)
  have ht₁_pos : 0 < t₁ := lt_min (half_pos hη_pos) (half_pos hθ.1)
  have ht₁_lt_θ : t₁ < θ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hθ.1)
  have hϕt₁_pos : 0 < pruferPhase β m t₁ := by
    have hdist : dist t₁ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
    have hne : t₁ ∈ ({0} : Set ℝ)ᶜ := Set.mem_compl_singleton_iff.mpr ht₁_pos.ne'
    have hs := hη hdist hne
    rw [slope_def_field, pruferPhase_zero, sub_zero, sub_zero] at hs
    exact (div_pos_iff_of_pos_right ht₁_pos).mp hs
  have hϕ_cont : ContinuousOn (pruferPhase β m) (Set.Icc t₁ θ) := fun x hx ↦
    (hasDerivAt_pruferPhase hβ hm ⟨by linarith [hx.1, ht₁_pos, Real.pi_pos],
      lt_of_le_of_lt hx.2 hθ.2⟩).continuousAt.continuousWithinAt
  let Z : Set ℝ := Set.Icc t₁ θ ∩ pruferPhase β m ⁻¹' {0}
  obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' ht₁_lt_θ.le hϕ_cont ⟨hle, hϕt₁_pos.le⟩
  have hZ_bdd : BddBelow Z := ⟨t₁, fun _ hx ↦ hx.1.1⟩
  have hθ₀_mem : sInf Z ∈ Z :=
    (hϕ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
      ⟨c, hc_mem, hc0⟩ hZ_bdd
  set θ₀ := sInf Z
  have ht₁_lt_θ₀ : t₁ < θ₀ := lt_of_le_of_ne hθ₀_mem.1.1 fun heq ↦ by
    have h0 : pruferPhase β m θ₀ = 0 := hθ₀_mem.2
    rw [← heq] at h0
    linarith
  have hθ₀_Ioo : θ₀ ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_trans ht₁_pos ht₁_lt_θ₀, lt_of_le_of_lt hθ₀_mem.1.2 hθ.2⟩
  have hθ₀_Ioo' : θ₀ ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [hθ₀_Ioo.1, Real.pi_pos], hθ₀_Ioo.2⟩
  have hd_θ₀ : HasDerivAt (pruferPhase β m) (radauFreq β m) θ₀ := by
    refine (hasDerivAt_pruferPhase hβ hm hθ₀_Ioo').congr_deriv ?_
    rw [← (hasDerivAt_pruferPhase hβ hm hθ₀_Ioo').deriv,
      deriv_pruferPhase_eq hβ hm hθ₀_Ioo, hθ₀_mem.2]
    simp
  have hle_zero := deriv_le_zero_of_pos_left ht₁_lt_θ₀ hd_θ₀ hθ₀_mem.2 fun x hx ↦ by
    by_contra hx_le
    push Not at hx_le
    obtain ⟨e, he_mem, he0⟩ := intermediate_value_Icc' hx.1
      (hϕ_cont.mono fun _ hy ↦ ⟨hy.1, le_trans hy.2 (le_trans hx.2.le hθ₀_mem.1.2)⟩)
      ⟨hx_le, hϕt₁_pos.le⟩
    linarith [csInf_le hZ_bdd (⟨⟨he_mem.1, le_trans he_mem.2 (le_trans hx.2.le hθ₀_mem.1.2)⟩,
      he0⟩ : e ∈ Z), he_mem.2, hx.2]
  linarith [radauFreq_pos hβ hm]

private lemma isBigO_rpow_inv {r : ℝ} :
    (fun ε : ℝ ↦ (ε ^ r)⁻¹) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-r)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg (Set.mem_Ioi.mp hε).le, one_mul]

/-- Local strict monotonicity and right-inverse property of `pruferPhaseInv β m` near `0`
for all `-1 < β` and `1 ≤ m`. -/
lemma exists_local_inv_pruferPhase {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    ∃ η s₀ : ℝ, 0 < η ∧ η < Real.pi / 2 ∧ 0 < s₀ ∧
      StrictMonoOn (pruferPhase β m) (Set.Icc 0 η) ∧
      (∀ s ∈ Set.Ico 0 s₀, pruferPhaseInv β m s ∈ Set.Ico 0 η ∧
        pruferPhase β m (pruferPhaseInv β m s) = s) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hI_cont : ContinuousOn (fun θ ↦ deriv (pruferPhase β m) θ) (Set.Ioo (-Real.pi) Real.pi) := by
    have hcont : ContinuousOn (pruferIntegrand β m) (Set.Ioo (-Real.pi) Real.pi) := by
      refine continuousOn_const.add (((((continuous_const.sub
        (continuous_const.mul Real.continuous_cos)).continuousOn.mul continuousOn_const).mul
        ((contDiffOn_radauAngular β m).continuousOn)).mul
        (((contDiffOn_jacobiRadau β m).deriv_of_isOpen isOpen_Ioi (m := ⊤)
          (by simp)).continuousOn.comp Real.continuous_cos.continuousOn fun _ hθ ↦
          Set.mem_Ioi.mpr (by linarith [TauCeti.one_add_cos_pos hθ.1 hθ.2])).neg).div
        ((continuousOn_const.mul ((contDiffOn_radauAngular β m).continuousOn.pow 2)).add
          ((((contDiffOn_radauAngular β m).deriv_of_isOpen isOpen_Ioo (m := ⊤)
            (by simp)).continuousOn).pow 2))
        fun θ hθ ↦ ?_)
      have hω_pos := radauFreq_pos hβ hm
      have hpos_nonneg : ∀ {t : ℝ}, t ∈ Set.Ico 0 Real.pi →
          0 < radauFreq β m ^ 2 * radauAngular β m t ^ 2 + deriv (radauAngular β m) t ^ 2 := by
        intro t ht
        have hmul := mul_pos (sq_pos_of_pos hω_pos) (sq_pos_of_pos (radauRadius_pos hβ hm ht))
        rw [radauRadius_def, Real.sq_sqrt (add_nonneg (sq_nonneg _)
          (div_nonneg (sq_nonneg _) (sq_nonneg _)))] at hmul
        have heq : radauFreq β m ^ 2 *
            (radauAngular β m t ^ 2 + deriv (radauAngular β m) t ^ 2 / radauFreq β m ^ 2) =
            radauFreq β m ^ 2 * radauAngular β m t ^ 2 + deriv (radauAngular β m) t ^ 2 := by
          field_simp [hω_pos.ne']
        linarith
      rcases le_or_gt 0 θ with hge | hlt
      · exact (hpos_nonneg ⟨hge, hθ.2⟩).ne'
      · have h1 := hpos_nonneg (t := -θ) ⟨by linarith, by linarith [hθ.1]⟩
        have hd_neg : deriv (radauAngular β m) (-θ) = -deriv (radauAngular β m) θ := by
          have hev : (fun t ↦ radauAngular β m (-t)) = radauAngular β m :=
            funext (radauAngular_even β m)
          have hcomp := (((contDiffOn_radauAngular β m (-θ)
            ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩).contDiffAt
            (isOpen_Ioo.mem_nhds ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩))
            |>.differentiableAt (by simp) |>.hasDerivAt.comp θ (hasDerivAt_neg θ))
          rw [Function.comp_def, hev] at hcomp
          linarith [hcomp.unique ((contDiffOn_radauAngular β m θ hθ).contDiffAt
            (isOpen_Ioo.mem_nhds hθ) |>.differentiableAt (by simp) |>.hasDerivAt)]
        rw [radauAngular_even, hd_neg, neg_sq] at h1
        exact h1.ne'
    exact hcont.congr fun θ hθ ↦ (hasDerivAt_pruferPhase hβ hm hθ).deriv
  have hd0_val : deriv (pruferPhase β m) 0 = radauFreq β m / 2 := by
    rw [(hasDerivAt_pruferPhase hβ hm h0_mem).deriv, pruferIntegrand_zero hβ hm]
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.eventually_nhds_iff.mp
    (((hI_cont.continuousAt (isOpen_Ioo.mem_nhds h0_mem)).eventually
      (Ioi_mem_nhds (by dsimp only; rw [hd0_val]; exact half_pos (radauFreq_pos hβ hm)))))
  let η : ℝ := min (η₀ / 2) (Real.pi / 4)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (by linarith [Real.pi_pos])
  have hη_lt : η < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hderiv_pos : ∀ θ ∈ Set.Icc 0 η, 0 < deriv (pruferPhase β m) θ := fun θ hθ ↦ by
    refine hη₀ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]; exact
      lt_of_le_of_lt hθ.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₀_pos)))
  have hϕ_cont_Icc : ContinuousOn (pruferPhase β m) (Set.Icc 0 η) := fun θ hθ ↦
    (hasDerivAt_pruferPhase hβ hm ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2, hη_lt, Real.pi_pos]⟩).continuousAt.continuousWithinAt
  have hϕ_mono : StrictMonoOn (pruferPhase β m) (Set.Icc 0 η) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 η) hϕ_cont_Icc fun θ hθ ↦
      hderiv_pos θ (interior_subset hθ)
  have hϕ_η_pos : 0 < pruferPhase β m η := by
    simpa using hϕ_mono ⟨le_rfl, hη_pos.le⟩ ⟨hη_pos.le, le_rfl⟩ hη_pos
  have hcos_tend : Tendsto (fun ε : ℝ ↦ Real.cos (pruferPhase β m (Real.pi - ε)))
      (𝓝[>] 0) (𝓝 0) := by
    have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ hm).ne'
    have hρ : radauRho β ≠ 0 := (radauRho_pos hβ).ne'
    have hC : radauRightConst β m ≠ 0 := radauRightConst_ne_zero hβ m
    let AY : ℝ → ℝ := fun ε ↦ radauAngular β m (Real.pi - ε) / ε ^ radauRho β
    let AdY : ℝ → ℝ := fun ε ↦ deriv (radauAngular β m) (Real.pi - ε) / ε ^ (radauRho β - 1)
    have hAY : Tendsto AY (𝓝[>] 0) (𝓝 (radauRightConst β m)) := by
      have h2 : (fun ε : ℝ ↦ AY ε - radauRightConst β m) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
        refine ((isBigO_radauAngular_pi_sub β m).mul
          (isBigO_rpow_inv (r := radauRho β))).congr' ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          dsimp only [AY]
          rw [sub_mul, div_eq_mul_inv, mul_assoc,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hε) _).ne', mul_one]
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast ε 2,
            ← Real.rpow_add (Set.mem_Ioi.mp hε),
            show radauRho β + ((2 : ℕ) : ℝ) + -radauRho β = ((2 : ℕ) : ℝ) by ring]
      simpa using (h2.trans_tendsto (by
        simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0)))).add_const (radauRightConst β m)
    have hAdY : Tendsto AdY (𝓝[>] 0) (𝓝 (-radauRho β * radauRightConst β m)) := by
      have h2 : (fun ε : ℝ ↦ AdY ε - (-radauRho β * radauRightConst β m))
          =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
        refine ((isBigO_deriv_radauAngular_pi_sub β hm).mul
          (isBigO_rpow_inv (r := radauRho β - 1))).congr' ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          dsimp only [AdY]
          rw [sub_mul, div_eq_mul_inv, mul_assoc,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hε) _).ne', mul_one]
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_add (Set.mem_Ioi.mp hε),
            show radauRho β + 1 + -(radauRho β - 1) = ((2 : ℕ) : ℝ) by ring]
      simpa using (h2.trans_tendsto (by
        simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0)))).add_const (-radauRho β * radauRightConst β m)
    have hlim_ne : -radauRho β * radauRightConst β m ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hρ) hC
    have hev_AdY := hAdY.eventually (eventually_ne_nhds hlim_ne)
    have hcot : Tendsto (fun ε : ℝ ↦
        Real.cos (pruferPhase β m (Real.pi - ε)) / Real.sin (pruferPhase β m (Real.pi - ε)))
        (𝓝[>] 0) (𝓝 0) := by
      have hlim0 : Tendsto (fun ε : ℝ ↦ ε * (-radauFreq β m * AY ε / AdY ε))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuous_id.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul
          (((tendsto_const_nhds (x := -radauFreq β m)).mul hAY).div hAdY hlim_ne)
      refine hlim0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos, hev_AdY] with ε hε hAdY_ne
      have hp1 : ε ^ (radauRho β - 1) ≠ 0 := (Real.rpow_pos_of_pos hε.1 _).ne'
      have hpi_sub : Real.pi - ε ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hε.2, by linarith [hε.1]⟩
      have hsin_ne : Real.sin (pruferPhase β m (Real.pi - ε)) ≠ 0 := fun hs0 ↦ hAdY_ne <| by
        dsimp only [AdY]
        rw [deriv_radauAngular_eq_neg_mul_sin hβ hm ⟨hpi_sub.1.le, hpi_sub.2⟩, hs0]; simp
      dsimp only [AY, AdY]
      rw [radauAngular_eq_radauRadius_mul_cos hβ hm ⟨hpi_sub.1.le, hpi_sub.2⟩,
        deriv_radauAngular_eq_neg_mul_sin hβ hm ⟨hpi_sub.1.le, hpi_sub.2⟩,
        show ε ^ radauRho β = ε * ε ^ (radauRho β - 1) by
          nth_rw 1 [show radauRho β = 1 + (radauRho β - 1) by ring]
          rw [Real.rpow_add hε.1, Real.rpow_one]]
      field_simp [hω, (radauRadius_pos hβ hm ⟨hpi_sub.1.le, hpi_sub.2⟩).ne', hsin_ne,
        hε.1.ne', hp1]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hcot.norm))
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos, hev_AdY] with ε hε hAdY_ne
    have hpi_sub : Real.pi - ε ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hε.2, by linarith [hε.1]⟩
    have hsin_ne : Real.sin (pruferPhase β m (Real.pi - ε)) ≠ 0 := fun hs0 ↦ hAdY_ne <| by
      dsimp only [AdY]
      rw [deriv_radauAngular_eq_neg_mul_sin hβ hm ⟨hpi_sub.1.le, hpi_sub.2⟩, hs0]; simp
    rw [Real.norm_eq_abs]
    calc |Real.cos (pruferPhase β m (Real.pi - ε))|
        = |Real.cos (pruferPhase β m (Real.pi - ε))| / 1 := (div_one _).symm
      _ ≤ |Real.cos (pruferPhase β m (Real.pi - ε))| /
            |Real.sin (pruferPhase β m (Real.pi - ε))| :=
          div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hsin_ne) (Real.abs_sin_le_one _)
  obtain ⟨δ_π, hδπ_pos, hδπ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hcos_tend.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))))
  let b : ℝ := max η (Real.pi - min (δ_π / 2) (Real.pi / 4))
  have hb_lt_pi : b < Real.pi := max_lt (by linarith [hη_lt, Real.pi_pos])
    (sub_lt_self _ (lt_min (half_pos hδπ_pos) (by linarith [Real.pi_pos])))
  have hϕ_cont_mid : ContinuousOn (pruferPhase β m) (Set.Icc η b) := fun θ hθ ↦
    (hasDerivAt_pruferPhase hβ hm ⟨by linarith [hθ.1, hη_pos, Real.pi_pos],
      lt_of_le_of_lt hθ.2 hb_lt_pi⟩).continuousAt.continuousWithinAt
  obtain ⟨c_mid, hc_mid_mem, hc_mid_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_max_left _ _)) hϕ_cont_mid
  have hc_mid_pos : 0 < pruferPhase β m c_mid :=
    pruferPhase_pos_on_Ioo hβ hm ⟨lt_of_lt_of_le hη_pos hc_mid_mem.1,
      lt_of_le_of_lt hc_mid_mem.2 hb_lt_pi⟩
  let s₀ : ℝ := min (pruferPhase β m η) (min (pruferPhase β m c_mid)
    (min (Real.pi / 3) (pruferTerminalPhase m)))
  have hs₀_pos : 0 < s₀ :=
    lt_min hϕ_η_pos (lt_min hc_mid_pos (lt_min (by positivity) (pruferTerminalPhase_pos hm)))
  have h_le_eta : ∀ s ∈ Set.Ico 0 s₀, ∀ θ ∈ Set.Icc 0 Real.pi,
      pruferPhase β m θ ≤ s → θ ≤ η := by
    intro s hs θ hθ hϕθ
    by_contra hgt
    push Not at hgt
    have hs_lt : pruferPhase β m θ < s₀ := lt_of_le_of_lt hϕθ hs.2
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt_pi
    · rw [pruferPhase_pi] at hs_lt
      linarith [min_le_right (pruferPhase β m η)
        (min (pruferPhase β m c_mid) (min (Real.pi / 3) (pruferTerminalPhase m))),
        min_le_right (pruferPhase β m c_mid) (min (Real.pi / 3) (pruferTerminalPhase m)),
        min_le_right (Real.pi / 3) (pruferTerminalPhase m)]
    · rcases le_or_gt θ b with hle_b | hgt_b
      · have hmin := isMinOn_iff.mp hc_mid_min θ ⟨hgt.le, hle_b⟩
        linarith [min_le_right (pruferPhase β m η)
          (min (pruferPhase β m c_mid) (min (Real.pi / 3) (pruferTerminalPhase m))),
          min_le_left (pruferPhase β m c_mid) (min (Real.pi / 3) (pruferTerminalPhase m))]
      · have hε_pos : 0 < Real.pi - θ := sub_pos.mpr hlt_pi
        have hε_lt : Real.pi - θ < δ_π := by
          have := le_max_right η (Real.pi - min (δ_π / 2) (Real.pi / 4))
          have := min_le_left (δ_π / 2) (Real.pi / 4)
          linarith
        have hcos_lt := hδπ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt) hε_pos
        rw [Real.dist_eq, sub_zero, sub_sub_cancel, abs_lt] at hcos_lt
        have hϕ_gt_pi3 : Real.pi / 3 < pruferPhase β m θ := by
          by_contra hle_pi3
          push Not at hle_pi3
          have hϕ_pos := pruferPhase_pos_on_Ioo hβ hm ⟨by linarith [hgt, hη_pos], hlt_pi⟩
          have hcos_ge := Real.strictAntiOn_cos.antitoneOn ⟨hϕ_pos.le, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hle_pi3
          rw [Real.cos_pi_div_three] at hcos_ge
          linarith [hcos_lt.2]
        linarith [min_le_right (pruferPhase β m η)
          (min (pruferPhase β m c_mid) (min (Real.pi / 3) (pruferTerminalPhase m))),
          min_le_right (pruferPhase β m c_mid) (min (Real.pi / 3) (pruferTerminalPhase m)),
          min_le_left (Real.pi / 3) (pruferTerminalPhase m)]
  refine ⟨η, s₀, hη_pos, hη_lt, hs₀_pos, hϕ_mono, fun s hs ↦ ?_⟩
  let Eη : Set ℝ := Set.Icc 0 η ∩ pruferPhase β m ⁻¹' Set.Iic s
  have hE_eq : (Set.Icc 0 Real.pi ∩ pruferPhase β m ⁻¹' Set.Iic s) = Eη :=
    Set.Subset.antisymm (fun θ hθ ↦ ⟨⟨hθ.1.1, h_le_eta s hs θ hθ.1 hθ.2⟩, hθ.2⟩)
      (fun θ hθ ↦ ⟨⟨hθ.1.1, le_trans hθ.1.2 (by linarith [hη_lt])⟩, hθ.2⟩)
  have hm' : pruferPhaseInv β m s ∈ Eη := by
    rw [pruferPhaseInv_def,
      show {θ ∈ Set.Icc 0 Real.pi | pruferPhase β m θ ≤ s} =
        (Set.Icc 0 Real.pi ∩ pruferPhase β m ⁻¹' Set.Iic s) from rfl, hE_eq]
    exact (hϕ_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
      ⟨0, ⟨le_rfl, hη_pos.le⟩, by simp [hs.1]⟩ ⟨η, fun _ hz ↦ hz.1.2⟩
  have hϕeq : pruferPhase β m (pruferPhaseInv β m s) = s := by
    refine le_antisymm hm'.2 ?_
    by_contra hlt; push Not at hlt
    have hlt_η : pruferPhaseInv β m s < η := lt_of_le_of_ne hm'.1.2 fun heq ↦ by
      rw [heq] at hlt
      linarith [hs.2, min_le_left (pruferPhase β m η)
        (min (pruferPhase β m c_mid) (min (Real.pi / 3) (pruferTerminalPhase m)))]
    obtain ⟨θ', hϕθ', hθ'_mem⟩ :=
      (((hϕ_cont_Icc _ hm'.1).eventually (Iio_mem_nhds hlt)).filter_mono
        (nhdsWithin_le_of_mem (by
          filter_upwards [Ioo_mem_nhdsGT hlt_η] with z hz
          exact ⟨le_trans hm'.1.1 hz.1.le, hz.2.le⟩))
        |>.and (Ioo_mem_nhdsGT hlt_η)).exists
    have hle_sup : θ' ≤ pruferPhaseInv β m s := by
      rw [pruferPhaseInv_def,
        show {θ ∈ Set.Icc 0 Real.pi | pruferPhase β m θ ≤ s} =
          (Set.Icc 0 Real.pi ∩ pruferPhase β m ⁻¹' Set.Iic s) from rfl, hE_eq]
      exact le_csSup ⟨η, fun _ hz ↦ hz.1.2⟩
        ⟨⟨le_trans hm'.1.1 hθ'_mem.1.le, hθ'_mem.2.le⟩, hϕθ'.le⟩
    linarith [hle_sup, hθ'_mem.1]
  refine ⟨⟨hm'.1.1, lt_of_le_of_ne hm'.1.2 fun heq ↦ ?_⟩, hϕeq⟩
  rw [heq] at hϕeq
  linarith [hs.2, min_le_left (pruferPhase β m η)
    (min (pruferPhase β m c_mid) (min (Real.pi / 3) (pruferTerminalPhase m)))]

end SmallPhaseExpansionsAndLocalComparison

end Papers.arxiv_2609_13030
