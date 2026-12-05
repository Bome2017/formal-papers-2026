module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Sy Mai, Richard J. La, Abdella Battou,
   Abderrahim Amlou, Cory Nunn, "On the Swapping Capacity of a Quantum Repeater",
   arXiv:2608.11429 (v1), https://arxiv.org/abs/2608.11429v1. Original paper licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode); copyright (c) 2026 the author(s).
   Source notice: "Any mention of commercial products in this paper is for information only; it
   does not imply any recommendation or endorsement by NIST. U.S. Government work not protected
   by U.S. copyright." Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or NIST is implied.
   See README.md.
-/

public import Papers.arxiv_2608_11429.OptimalHoldingTimes
public import Papers.arxiv_2608_11429.QuantumNoiseFidelity

import Mathlib.Topology.Order.IntermediateValue

/-!
# General Memory Noise Model and Optimal Maximum Holding Times

Formalization of Section V-D ("More General Memory Noise Model") of Van Sy Mai, Richard J. La,
Abdella Battou,
Abderrahim Amlou, and Cory Nunn, *"On the Swapping Capacity of a Quantum Repeater"*
(arXiv:2608.11429v1, `Final.tex`, lines 1104–1126), proved under
standard Lean axioms.

## Main declarations

* `generalE2EFidelity`, `re_trace_e2eState_eq_generalE2EFidelity`,
  `generalE2EFidelity_markovian_eq`.
* `generalE2EFidelity_antitone`, `generalE2EFidelity_le_zero`,
  `generalE2EFidelity_left_strictAntiOn`, `generalE2EFidelity_right_strictAntiOn`.
* `existsUnique_pos_eq_of_strictAntiOn_continuousOn`, `existsUnique_pos_eq_of_tendsto_atTop`,
  `existsUnique_generalOptMHT0`, `existsUnique_generalOptMHT1`.
* `general_fidelity_constraint_iff_le_optMHT`, `unitFidelityFeasibleSet`,
  `multiFidelityFeasibleSet`, `OptMHTSolution`, `generalNoise_unitMemory_mht_optimal`,
  `generalNoise_multiMemory_mht_optimal`, `generalE2EFidelity_unitMemory_mht_optimal`,
  `generalE2EFidelity_multiMemory_mht_optimal`.
* `existsUnique_generalOptMHT_markovian_depol_dephasing`,
  `generalOptMHT_markovian_depol_dephasing_unitMemory_optimal`,
  `generalOptMHT_markovian_depol_dephasing_multiMemory_optimal`,
  `existsUnique_generalOptMHT_gaussian_dephasing`,
  `generalOptMHT_gaussian_dephasing_unitMemory_optimal`,
  `generalOptMHT_gaussian_dephasing_multiMemory_optimal`, and
  `exists_generalMemoryNoise_witness`.

## Source correspondence

Corresponds to `Final.tex` (arXiv:2608.11429v1), Section V-D
(lines 1104–1126).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology

namespace Papers.arxiv_2608_11429

/-! ### 1. General time-dependent memory noise fidelity and monotonicity -/

section GeneralFidelity

/-- End-to-end fidelity `f_{e2e}(δ₁L, δ₁R)` under general time-dependent memory noise profiles
`(v₀, v₁, v₂, w₀, w₁, w₂)` with qubit ages `a₁L = τ₀₁ + δ₁L`, `a₀R = a₁L + T_swp + ℓ₀₁`,
`a₁R = τ₁₂ + δ₁R`, and `a₂L = a₁R + T_swp + ℓ₁₂`. -/
def generalE2EFidelity (v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ)
    (v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R : ℝ) : ℝ :=
  let a₁L := τ₀₁ + δ₁L
  let a₀R := a₁L + T_swp + ℓ₀₁
  let a₁R := τ₁₂ + δ₁R
  let a₂L := a₁R + T_swp + ℓ₁₂
  e2eFidelityFormula
    (v02 v₀ v₁ v₂ v01B v12B β₁ a₀R a₁L a₁R a₂L)
    (w02 w₀ w₁ w₂ w01B w12B a₀R a₁L a₁R a₂L)

/-- Definitional expansion of `generalE2EFidelity`. -/
theorem generalE2EFidelity_def (v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ)
    (v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R : ℝ) :
    generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂ v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R =
      e2eFidelityFormula
        (v02 v₀ v₁ v₂ v01B v12B β₁ (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
          (τ₁₂ + δ₁R + T_swp + ℓ₁₂))
        (w02 w₀ w₁ w₂ w01B w12B (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
          (τ₁₂ + δ₁R + T_swp + ℓ₁₂)) := rfl

/-- Exact density-matrix fidelity identity: `generalE2EFidelity` equals the real part of
`Tr(ρ_{Ψ⁺} ρ₀₂)` for the heralded two-qubit state `e2eState`. -/
theorem re_trace_e2eState_eq_generalE2EFidelity (v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ)
    (v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R : ℝ) :
    ((bellStatePsiPlus *
        e2eState v₀ v₁ v₂ w₀ w₁ w₂ v01B v12B w01B w12B β₁
          (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
          (τ₁₂ + δ₁R + T_swp + ℓ₁₂)).trace).re =
      generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂ v01B v12B w01B w12B β₁
        ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R := by
  rw [re_trace_e2eState, generalE2EFidelity_def]

/-- Markovian dephasing specialization recovers `markovianE2EFidelity` and `totalAgeBase`. -/
theorem generalE2EFidelity_markovian_eq (γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂
    δ₁L δ₁R : ℝ) :
    generalE2EFidelity (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
        v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R =
      markovianE2EFidelity (v01B * v12B * β₁) w01B w12B
        (totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ +
          (γ₀ + γ₁) * δ₁L + (γ₁ + γ₂) * δ₁R) := by
  rw [generalE2EFidelity_def, v02_def, v02B_def, w02_markovian, markovianE2EFidelity_eq,
    e2eFidelityFormula_def, totalAgeBase_def]
  congr 2; ring_nf

/-- Joint antitonicity of `generalE2EFidelity` in `(δ₁L, δ₁R) ∈ [0, ∞)²` when all memory decay
profiles are nonnegative and antitone on `[0, ∞)`. -/
theorem generalE2EFidelity_antitone {v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ}
    {v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁L' δ₁R δ₁R' : ℝ}
    (hv0_nn : ∀ t ≥ 0, 0 ≤ v₀ t) (hv1_nn : ∀ t ≥ 0, 0 ≤ v₁ t) (hv2_nn : ∀ t ≥ 0, 0 ≤ v₂ t)
    (hw0_nn : ∀ t ≥ 0, 0 ≤ w₀ t) (hw1_nn : ∀ t ≥ 0, 0 ≤ w₁ t) (hw2_nn : ∀ t ≥ 0, 0 ≤ w₂ t)
    (hv0_anti : AntitoneOn v₀ (Ici 0)) (hv1_anti : AntitoneOn v₁ (Ici 0))
    (hv2_anti : AntitoneOn v₂ (Ici 0)) (hw0_anti : AntitoneOn w₀ (Ici 0))
    (hw1_anti : AntitoneOn w₁ (Ici 0)) (hw2_anti : AntitoneOn w₂ (Ici 0))
    (hv01 : 0 ≤ v01B) (hv12 : 0 ≤ v12B) (hw01 : 0 ≤ w01B) (hw12 : 0 ≤ w12B) (hβ : 0 ≤ β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂)
    (hL0 : 0 ≤ δ₁L) (hL : δ₁L ≤ δ₁L') (hR0 : 0 ≤ δ₁R) (hR : δ₁R ≤ δ₁R') :
    generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂ v01B v12B w01B w12B β₁
        ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L' δ₁R' ≤
      generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂ v01B v12B w01B w12B β₁
        ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R := by
  have h1L : 0 ≤ τ₀₁ + δ₁L := by linarith
  have h1L' : 0 ≤ τ₀₁ + δ₁L' := by linarith
  have h0R : 0 ≤ τ₀₁ + δ₁L + T_swp + ℓ₀₁ := by linarith
  have h0R' : 0 ≤ τ₀₁ + δ₁L' + T_swp + ℓ₀₁ := by linarith
  have h1R : 0 ≤ τ₁₂ + δ₁R := by linarith
  have h1R' : 0 ≤ τ₁₂ + δ₁R' := by linarith
  have h2L : 0 ≤ τ₁₂ + δ₁R + T_swp + ℓ₁₂ := by linarith
  have h2L' : 0 ≤ τ₁₂ + δ₁R' + T_swp + ℓ₁₂ := by linarith
  have hv_le : v02 v₀ v₁ v₂ v01B v12B β₁ (τ₀₁ + δ₁L' + T_swp + ℓ₀₁) (τ₀₁ + δ₁L') (τ₁₂ + δ₁R')
        (τ₁₂ + δ₁R' + T_swp + ℓ₁₂) ≤
      v02 v₀ v₁ v₂ v01B v12B β₁ (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
        (τ₁₂ + δ₁R + T_swp + ℓ₁₂) := by
    rw [v02_def, v02_def, v02B_def, v02B_def]
    have c1 := hv0_anti h0R h0R' (by linarith)
    have c2 := hv2_anti h2L h2L' (by linarith)
    have c3 := hv1_anti h1L h1L' (by linarith)
    have c4 := hv1_anti h1R h1R' (by linarith)
    have n1 := hv0_nn _ h0R'
    have n2 := hv2_nn _ h2L'
    have n3 := hv1_nn _ h1L'
    have n4 := hv1_nn _ h1R'
    exact mul_le_mul (mul_le_mul c1 c2 n2 (hv0_nn _ h0R))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left c3 (mul_nonneg hv01 hv12)) c4 n4
          (mul_nonneg (mul_nonneg hv01 hv12) (hv1_nn _ h1L))) hβ)
      (by positivity) (mul_nonneg (hv0_nn _ h0R) (hv2_nn _ h2L))
  have hw_le : w02 w₀ w₁ w₂ w01B w12B (τ₀₁ + δ₁L' + T_swp + ℓ₀₁) (τ₀₁ + δ₁L') (τ₁₂ + δ₁R')
        (τ₁₂ + δ₁R' + T_swp + ℓ₁₂) ≤
      w02 w₀ w₁ w₂ w01B w12B (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
        (τ₁₂ + δ₁R + T_swp + ℓ₁₂) := by
    rw [w02_def, w02_def, w02B_def, w02B_def]
    have c1 := hw0_anti h0R h0R' (by linarith)
    have c2 := hw2_anti h2L h2L' (by linarith)
    have c3 := hw1_anti h1L h1L' (by linarith)
    have c4 := hw1_anti h1R h1R' (by linarith)
    have n1 := hw0_nn _ h0R'
    have n2 := hw2_nn _ h2L'
    have n3 := hw1_nn _ h1L'
    have n4 := hw1_nn _ h1R'
    exact mul_le_mul (mul_le_mul c1 c2 n2 (hw0_nn _ h0R))
      (mul_le_mul (mul_le_mul_of_nonneg_left c3 (mul_nonneg hw01 hw12)) c4 n4
        (mul_nonneg (mul_nonneg hw01 hw12) (hw1_nn _ h1L)))
      (by positivity) (mul_nonneg (hw0_nn _ h0R) (hw2_nn _ h2L))
  have hv_nn' : 0 ≤ v02 v₀ v₁ v₂ v01B v12B β₁ (τ₀₁ + δ₁L' + T_swp + ℓ₀₁) (τ₀₁ + δ₁L') (τ₁₂ + δ₁R')
      (τ₁₂ + δ₁R' + T_swp + ℓ₁₂) := by
    rw [v02_def, v02B_def]
    have := hv0_nn _ h0R'
    have := hv1_nn _ h1L'
    have := hv1_nn _ h1R'
    have := hv2_nn _ h2L'
    positivity
  have hw_nn : 0 ≤ w02 w₀ w₁ w₂ w01B w12B (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
      (τ₁₂ + δ₁R + T_swp + ℓ₁₂) := by
    rw [w02_def, w02B_def]
    have := hw0_nn _ h0R
    have := hw1_nn _ h1L
    have := hw1_nn _ h1R
    have := hw2_nn _ h2L
    positivity
  rw [generalE2EFidelity_def, generalE2EFidelity_def]
  exact e2eFidelityFormula_mono hv_nn' hv_le hw_nn hw_le

/-- Under antitone nonnegative memory decay profiles, maximum E2E fidelity is attained at
`(δ₁L, δ₁R) = (0, 0)`: `f_{e2e}(δ₁L, δ₁R) ≤ f_{e2e}(0, 0)`. -/
theorem generalE2EFidelity_le_zero {v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ}
    {v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R : ℝ}
    (hv0_nn : ∀ t ≥ 0, 0 ≤ v₀ t) (hv1_nn : ∀ t ≥ 0, 0 ≤ v₁ t) (hv2_nn : ∀ t ≥ 0, 0 ≤ v₂ t)
    (hw0_nn : ∀ t ≥ 0, 0 ≤ w₀ t) (hw1_nn : ∀ t ≥ 0, 0 ≤ w₁ t) (hw2_nn : ∀ t ≥ 0, 0 ≤ w₂ t)
    (hv0_anti : AntitoneOn v₀ (Ici 0)) (hv1_anti : AntitoneOn v₁ (Ici 0))
    (hv2_anti : AntitoneOn v₂ (Ici 0)) (hw0_anti : AntitoneOn w₀ (Ici 0))
    (hw1_anti : AntitoneOn w₁ (Ici 0)) (hw2_anti : AntitoneOn w₂ (Ici 0))
    (hv01 : 0 ≤ v01B) (hv12 : 0 ≤ v12B) (hw01 : 0 ≤ w01B) (hw12 : 0 ≤ w12B) (hβ : 0 ≤ β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂)
    (hL0 : 0 ≤ δ₁L) (hR0 : 0 ≤ δ₁R) :
    generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂ v01B v12B w01B w12B β₁
        ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R ≤
      generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂ v01B v12B w01B w12B β₁
        ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0 :=
  generalE2EFidelity_antitone hv0_nn hv1_nn hv2_nn hw0_nn hw1_nn hw2_nn
    hv0_anti hv1_anti hv2_anti hw0_anti hw1_anti hw2_anti
    hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂ le_rfl hL0 le_rfl hR0

/-- Strict antitonicity of `δ₁L ↦ f_{e2e}(δ₁L, 0)` on `[0, ∞)` when all profiles are positive and
antitone on `[0, ∞)` and at least one link-`0` profile (`v₀`, `v₁`, `w₀`, or `w₁`) is strictly
antitone on `[0, ∞)`. -/
theorem generalE2EFidelity_left_strictAntiOn {v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ}
    {v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ : ℝ}
    (hv0_pos : ∀ t ≥ 0, 0 < v₀ t) (hv1_pos : ∀ t ≥ 0, 0 < v₁ t) (hv2_pos : ∀ t ≥ 0, 0 < v₂ t)
    (hw0_pos : ∀ t ≥ 0, 0 < w₀ t) (hw1_pos : ∀ t ≥ 0, 0 < w₁ t) (hw2_pos : ∀ t ≥ 0, 0 < w₂ t)
    (hv0_anti : AntitoneOn v₀ (Ici 0)) (hv1_anti : AntitoneOn v₁ (Ici 0))
    (hw0_anti : AntitoneOn w₀ (Ici 0)) (hw1_anti : AntitoneOn w₁ (Ici 0))
    (hstrict : StrictAntiOn v₀ (Ici 0) ∨ StrictAntiOn v₁ (Ici 0) ∨
      StrictAntiOn w₀ (Ici 0) ∨ StrictAntiOn w₁ (Ici 0))
    (hv01 : 0 < v01B) (hv12 : 0 < v12B) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hβ : 0 < β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂) :
    StrictAntiOn (fun δ₁L ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L 0) (Ici 0) := by
  intro a ha b hb hab
  dsimp only
  have ha0 : 0 ≤ a := mem_Ici.mp ha
  have hb0 : 0 ≤ b := mem_Ici.mp hb
  have h1La : 0 ≤ τ₀₁ + a := by linarith
  have h1Lb : 0 ≤ τ₀₁ + b := by linarith
  have h0Ra : 0 ≤ τ₀₁ + a + T_swp + ℓ₀₁ := by linarith
  have h0Rb : 0 ≤ τ₀₁ + b + T_swp + ℓ₀₁ := by linarith
  have h1R : 0 ≤ τ₁₂ + 0 := by linarith
  have h2L : 0 ≤ τ₁₂ + 0 + T_swp + ℓ₁₂ := by linarith
  have hcv : 0 < v₂ (τ₁₂ + 0 + T_swp + ℓ₁₂) * v01B * v12B * v₁ (τ₁₂ + 0) * β₁ := by
    have := hv2_pos _ h2L
    have := hv1_pos _ h1R
    positivity
  have hcw : 0 < w₂ (τ₁₂ + 0 + T_swp + ℓ₁₂) * w01B * w12B * w₁ (τ₁₂ + 0) := by
    have := hw2_pos _ h2L
    have := hw1_pos _ h1R
    positivity
  have hv_le : v₀ (τ₀₁ + b + T_swp + ℓ₀₁) * v₁ (τ₀₁ + b) ≤
      v₀ (τ₀₁ + a + T_swp + ℓ₀₁) * v₁ (τ₀₁ + a) :=
    mul_le_mul (hv0_anti h0Ra h0Rb (by linarith)) (hv1_anti h1La h1Lb (by linarith))
      (hv1_pos _ h1Lb).le (hv0_pos _ h0Ra).le
  have hw_le : w₀ (τ₀₁ + b + T_swp + ℓ₀₁) * w₁ (τ₀₁ + b) ≤
      w₀ (τ₀₁ + a + T_swp + ℓ₀₁) * w₁ (τ₀₁ + a) :=
    mul_le_mul (hw0_anti h0Ra h0Rb (by linarith)) (hw1_anti h1La h1Lb (by linarith))
      (hw1_pos _ h1Lb).le (hw0_pos _ h0Ra).le
  have hvp_pos : 0 < v₀ (τ₀₁ + b + T_swp + ℓ₀₁) * v₁ (τ₀₁ + b) :=
    mul_pos (hv0_pos _ h0Rb) (hv1_pos _ h1Lb)
  have hwp_pos : 0 < w₀ (τ₀₁ + b + T_swp + ℓ₀₁) * w₁ (τ₀₁ + b) :=
    mul_pos (hw0_pos _ h0Rb) (hw1_pos _ h1Lb)
  have hv_eq : ∀ t, v02 v₀ v₁ v₂ v01B v12B β₁ (τ₀₁ + t + T_swp + ℓ₀₁) (τ₀₁ + t) (τ₁₂ + 0)
        (τ₁₂ + 0 + T_swp + ℓ₁₂) =
      (v₀ (τ₀₁ + t + T_swp + ℓ₀₁) * v₁ (τ₀₁ + t)) *
        (v₂ (τ₁₂ + 0 + T_swp + ℓ₁₂) * v01B * v12B * v₁ (τ₁₂ + 0) * β₁) := fun t ↦ by
    rw [v02_def, v02B_def]; ring
  have hw_eq : ∀ t, w02 w₀ w₁ w₂ w01B w12B (τ₀₁ + t + T_swp + ℓ₀₁) (τ₀₁ + t) (τ₁₂ + 0)
        (τ₁₂ + 0 + T_swp + ℓ₁₂) =
      (w₀ (τ₀₁ + t + T_swp + ℓ₀₁) * w₁ (τ₀₁ + t)) *
        (w₂ (τ₁₂ + 0 + T_swp + ℓ₁₂) * w01B * w12B * w₁ (τ₁₂ + 0)) := fun t ↦ by
    rw [w02_def, w02B_def]; ring
  rw [generalE2EFidelity_def, generalE2EFidelity_def, e2eFidelityFormula_def,
    e2eFidelityFormula_def, hv_eq a, hv_eq b, hw_eq a, hw_eq b]
  have hVb_pos : 0 < v₀ (τ₀₁ + b + T_swp + ℓ₀₁) * v₁ (τ₀₁ + b) *
      (v₂ (τ₁₂ + 0 + T_swp + ℓ₁₂) * v01B * v12B * v₁ (τ₁₂ + 0) * β₁) := mul_pos hvp_pos hcv
  have hWb_pos : 0 < w₀ (τ₀₁ + b + T_swp + ℓ₀₁) * w₁ (τ₀₁ + b) *
      (w₂ (τ₁₂ + 0 + T_swp + ℓ₁₂) * w01B * w12B * w₁ (τ₁₂ + 0)) := mul_pos hwp_pos hcw
  have hV_le : v₀ (τ₀₁ + b + T_swp + ℓ₀₁) * v₁ (τ₀₁ + b) *
        (v₂ (τ₁₂ + 0 + T_swp + ℓ₁₂) * v01B * v12B * v₁ (τ₁₂ + 0) * β₁) ≤
      v₀ (τ₀₁ + a + T_swp + ℓ₀₁) * v₁ (τ₀₁ + a) *
        (v₂ (τ₁₂ + 0 + T_swp + ℓ₁₂) * v01B * v12B * v₁ (τ₁₂ + 0) * β₁) :=
    mul_le_mul_of_nonneg_right hv_le hcv.le
  have hW_le : w₀ (τ₀₁ + b + T_swp + ℓ₀₁) * w₁ (τ₀₁ + b) *
        (w₂ (τ₁₂ + 0 + T_swp + ℓ₁₂) * w01B * w12B * w₁ (τ₁₂ + 0)) ≤
      w₀ (τ₀₁ + a + T_swp + ℓ₀₁) * w₁ (τ₀₁ + a) *
        (w₂ (τ₁₂ + 0 + T_swp + ℓ₁₂) * w01B * w12B * w₁ (τ₁₂ + 0)) :=
    mul_le_mul_of_nonneg_right hw_le hcw.le
  rcases hstrict with hs | hs | hs | hs
  · have hlt : v₀ (τ₀₁ + b + T_swp + ℓ₀₁) * v₁ (τ₀₁ + b) <
        v₀ (τ₀₁ + a + T_swp + ℓ₀₁) * v₁ (τ₀₁ + a) :=
      (mul_lt_mul_of_pos_right (hs h0Ra h0Rb (by linarith)) (hv1_pos _ h1Lb)).trans_le
        (mul_le_mul_of_nonneg_left (hv1_anti h1La h1Lb (by linarith)) (hv0_pos _ h0Ra).le)
    have hV_lt := mul_lt_mul_of_pos_right hlt hcv
    nlinarith
  · have hlt : v₀ (τ₀₁ + b + T_swp + ℓ₀₁) * v₁ (τ₀₁ + b) <
        v₀ (τ₀₁ + a + T_swp + ℓ₀₁) * v₁ (τ₀₁ + a) :=
      (mul_le_mul_of_nonneg_right (hv0_anti h0Ra h0Rb (by linarith)) (hv1_pos _ h1Lb).le).trans_lt
        (mul_lt_mul_of_pos_left (hs h1La h1Lb (by linarith)) (hv0_pos _ h0Ra))
    have hV_lt := mul_lt_mul_of_pos_right hlt hcv
    nlinarith
  · have hlt : w₀ (τ₀₁ + b + T_swp + ℓ₀₁) * w₁ (τ₀₁ + b) <
        w₀ (τ₀₁ + a + T_swp + ℓ₀₁) * w₁ (τ₀₁ + a) :=
      (mul_lt_mul_of_pos_right (hs h0Ra h0Rb (by linarith)) (hw1_pos _ h1Lb)).trans_le
        (mul_le_mul_of_nonneg_left (hw1_anti h1La h1Lb (by linarith)) (hw0_pos _ h0Ra).le)
    have hW_lt := mul_lt_mul_of_pos_right hlt hcw
    nlinarith
  · have hlt : w₀ (τ₀₁ + b + T_swp + ℓ₀₁) * w₁ (τ₀₁ + b) <
        w₀ (τ₀₁ + a + T_swp + ℓ₀₁) * w₁ (τ₀₁ + a) :=
      (mul_le_mul_of_nonneg_right (hw0_anti h0Ra h0Rb (by linarith)) (hw1_pos _ h1Lb).le).trans_lt
        (mul_lt_mul_of_pos_left (hs h1La h1Lb (by linarith)) (hw0_pos _ h0Ra))
    have hW_lt := mul_lt_mul_of_pos_right hlt hcw
    nlinarith

/-- Strict antitonicity of `δ₁R ↦ f_{e2e}(0, δ₁R)` on `[0, ∞)` under analogous hypotheses on
link-`1` profiles (`v₂`, `v₁`, `w₂`, or `w₁`). -/
theorem generalE2EFidelity_right_strictAntiOn {v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ}
    {v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ : ℝ}
    (hv0_pos : ∀ t ≥ 0, 0 < v₀ t) (hv1_pos : ∀ t ≥ 0, 0 < v₁ t) (hv2_pos : ∀ t ≥ 0, 0 < v₂ t)
    (hw0_pos : ∀ t ≥ 0, 0 < w₀ t) (hw1_pos : ∀ t ≥ 0, 0 < w₁ t) (hw2_pos : ∀ t ≥ 0, 0 < w₂ t)
    (hv2_anti : AntitoneOn v₂ (Ici 0)) (hv1_anti : AntitoneOn v₁ (Ici 0))
    (hw2_anti : AntitoneOn w₂ (Ici 0)) (hw1_anti : AntitoneOn w₁ (Ici 0))
    (hstrict : StrictAntiOn v₂ (Ici 0) ∨ StrictAntiOn v₁ (Ici 0) ∨
      StrictAntiOn w₂ (Ici 0) ∨ StrictAntiOn w₁ (Ici 0))
    (hv01 : 0 < v01B) (hv12 : 0 < v12B) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hβ : 0 < β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂) :
    StrictAntiOn (fun δ₁R ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 δ₁R) (Ici 0) := by
  have hsym := generalE2EFidelity_left_strictAntiOn hv2_pos hv1_pos hv0_pos hw2_pos hw1_pos hw0_pos
    hv2_anti hv1_anti hw2_anti hw1_anti hstrict hv12 hv01 hw12 hw01 hβ hℓ₁₂ hℓ₀₁ hT hτ₁₂ hτ₀₁
  have heq : (fun δ₁R ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
        v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 δ₁R) =
      (fun δ₁R ↦ generalE2EFidelity v₂ v₁ v₀ w₂ w₁ w₀
        v12B v01B w12B w01B β₁ ℓ₁₂ ℓ₀₁ T_swp τ₁₂ τ₀₁ δ₁R 0) := by
    funext δ₁R
    rw [generalE2EFidelity_def, generalE2EFidelity_def, v02_def, v02_def, v02B_def, v02B_def,
      w02_def, w02_def, w02B_def, w02B_def]
    congr 1 <;> ring
  rwa [heq]

end GeneralFidelity

/-! ### 2. Unique MHT thresholds and reduction to Theorem 3 -/

section UniqueThresholdsAndReduction

/-- Existence and uniqueness of a positive root `Wbar` of a continuous strictly antitone function
on `[0, ∞)` when `f(M) ≤ F_req < f(0)` for some `M ≥ 0`. -/
theorem existsUnique_pos_eq_of_strictAntiOn_continuousOn {f : ℝ → ℝ} {F_req : ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (hF_hi : F_req < f 0) (hF_lo : ∃ M ≥ 0, f M ≤ F_req) :
    ∃! Wbar : ℝ, 0 < Wbar ∧ f Wbar = F_req := by
  rcases hF_lo with ⟨M, hM0, hFM⟩
  have hsub : Icc 0 M ⊆ Ici 0 := fun _ hx ↦ hx.1
  have hmem : F_req ∈ Icc (f M) (f 0) := ⟨hFM, hF_hi.le⟩
  rcases intermediate_value_Icc' hM0 (hcont.mono hsub) hmem with ⟨Wbar, hWbar_mem, hWbar_eq⟩
  have hWbar_pos : 0 < Wbar := lt_of_le_of_ne hWbar_mem.1 fun h0 ↦ by
    rw [← h0] at hWbar_eq; linarith
  refine ⟨Wbar, ⟨hWbar_pos, hWbar_eq⟩, fun W ⟨hW_pos, hW_eq⟩ ↦ ?_⟩
  exact hanti.injOn (mem_Ici.mpr hW_pos.le) (mem_Ici.mpr hWbar_pos.le) (hW_eq.trans hWbar_eq.symm)

/-- Existence and uniqueness of a positive root `Wbar` when `f(t) → L < F_req` as `t → ∞`. -/
theorem existsUnique_pos_eq_of_tendsto_atTop {f : ℝ → ℝ} {L F_req : ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (hlim : Tendsto f atTop (𝓝 L)) (hF_lo : L < F_req) (hF_hi : F_req < f 0) :
    ∃! Wbar : ℝ, 0 < Wbar ∧ f Wbar = F_req := by
  have hev : ∀ᶠ t in atTop, f t < F_req := hlim.eventually (gt_mem_nhds hF_lo)
  rcases (Filter.eventually_atTop.mp hev) with ⟨M, hM⟩
  exact existsUnique_pos_eq_of_strictAntiOn_continuousOn hcont hanti hF_hi
    ⟨max M 0, le_max_right _ _, (hM _ (le_max_left _ _)).le⟩

/-- Existence and uniqueness of `Wbar₀ > 0` solving `f_{e2e}(Wbar₀, 0) = F_req` under general
memory noise. -/
theorem existsUnique_generalOptMHT0 {v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ}
    {v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ F_req : ℝ}
    (hcont : ContinuousOn (fun δ₁L ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L 0) (Ici 0))
    (hanti : StrictAntiOn (fun δ₁L ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L 0) (Ici 0))
    (hF_hi : F_req < generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0)
    (hF_lo : ∃ M ≥ 0, generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ M 0 ≤ F_req) :
    ∃! Wbar₀ : ℝ, 0 < Wbar₀ ∧ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ Wbar₀ 0 = F_req :=
  existsUnique_pos_eq_of_strictAntiOn_continuousOn hcont hanti hF_hi hF_lo

/-- Existence and uniqueness of `Wbar₁ > 0` solving `f_{e2e}(0, Wbar₁) = F_req` under general
memory noise. -/
theorem existsUnique_generalOptMHT1 {v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ}
    {v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ F_req : ℝ}
    (hcont : ContinuousOn (fun δ₁R ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 δ₁R) (Ici 0))
    (hanti : StrictAntiOn (fun δ₁R ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 δ₁R) (Ici 0))
    (hF_hi : F_req < generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0)
    (hF_lo : ∃ M ≥ 0, generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 M ≤ F_req) :
    ∃! Wbar₁ : ℝ, 0 < Wbar₁ ∧ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 Wbar₁ = F_req :=
  existsUnique_pos_eq_of_strictAntiOn_continuousOn hcont hanti hF_hi hF_lo

/-- Exact equivalence between guaranteeing `f(δ₁L, δ₁R) ≥ F_req` for all valid waiting pairs
`0 ≤ δ₁L ≤ W₀`, `0 ≤ δ₁R ≤ W₁`, `δ₁L * δ₁R = 0` and the decoupled bounds
`W₀ ≤ Wbar₀ ∧ W₁ ≤ Wbar₁`. -/
theorem general_fidelity_constraint_iff_le_optMHT {f : ℝ → ℝ → ℝ} {F_req Wbar₀ Wbar₁ W₀ W₁ : ℝ}
    (hanti0 : StrictAntiOn (fun t ↦ f t 0) (Ici 0))
    (hanti1 : StrictAntiOn (fun t ↦ f 0 t) (Ici 0))
    (hWbar₀ : 0 ≤ Wbar₀) (hWbar₁ : 0 ≤ Wbar₁) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (h0 : f Wbar₀ 0 = F_req) (h1 : f 0 Wbar₁ = F_req) :
    (∀ δ₁L δ₁R, 0 ≤ δ₁L → δ₁L ≤ W₀ → 0 ≤ δ₁R → δ₁R ≤ W₁ → δ₁L * δ₁R = 0 →
      F_req ≤ f δ₁L δ₁R) ↔ W₀ ≤ Wbar₀ ∧ W₁ ≤ Wbar₁ := by
  constructor
  · intro hall
    have hL : f Wbar₀ 0 ≤ f W₀ 0 := by
      rw [h0]; exact hall W₀ 0 hW₀ le_rfl le_rfl hW₁ (mul_zero _)
    have hR : f 0 Wbar₁ ≤ f 0 W₁ := by
      rw [h1]; exact hall 0 W₁ le_rfl hW₀ hW₁ le_rfl (zero_mul _)
    exact ⟨(hanti0.le_iff_ge (mem_Ici.mpr hWbar₀) (mem_Ici.mpr hW₀)).mp hL,
      (hanti1.le_iff_ge (mem_Ici.mpr hWbar₁) (mem_Ici.mpr hW₁)).mp hR⟩
  · rintro ⟨hle0, hle1⟩ δ₁L δ₁R hL0 hLW hR0 hRW hprod
    rcases mul_eq_zero.mp hprod with rfl | rfl
    · rw [← h1]
      exact hanti1.antitoneOn (mem_Ici.mpr hR0) (mem_Ici.mpr hWbar₁) (hRW.trans hle1)
    · rw [← h0]
      exact hanti0.antitoneOn (mem_Ici.mpr hL0) (mem_Ici.mpr hWbar₀) (hLW.trans hle0)

/-- Nonnegative holding-time pairs `(W₀, W₁)` under which every valid waiting-time pair
`(δ₁L, δ₁R)` (`0 ≤ δ₁L ≤ W₀`, `0 ≤ δ₁R ≤ W₁`, `δ₁L * δ₁R = 0`) achieves fidelity at least
`F_req`. -/
def unitFidelityFeasibleSet (f : ℝ → ℝ → ℝ) (F_req : ℝ) : Set (ℝ × ℝ) :=
  {W : ℝ × ℝ | 0 ≤ W.1 ∧ 0 ≤ W.2 ∧
    ∀ δ₁L δ₁R, 0 ≤ δ₁L → δ₁L ≤ W.1 → 0 ≤ δ₁R → δ₁R ≤ W.2 → δ₁L * δ₁R = 0 →
      F_req ≤ f δ₁L δ₁R}

/-- Definitional expansion of `unitFidelityFeasibleSet`. -/
theorem unitFidelityFeasibleSet_def (f : ℝ → ℝ → ℝ) (F_req : ℝ) :
    unitFidelityFeasibleSet f F_req =
      {W : ℝ × ℝ | 0 ≤ W.1 ∧ 0 ≤ W.2 ∧
        ∀ δ₁L δ₁R, 0 ≤ δ₁L → δ₁L ≤ W.1 → 0 ≤ δ₁R → δ₁R ≤ W.2 → δ₁L * δ₁R = 0 →
          F_req ≤ f δ₁L δ₁R} := rfl

/-- Positive holding-time pairs `(W₀, W₁)` under which every valid waiting-time pair `(δ₁L, δ₁R)`
(`0 ≤ δ₁L ≤ W₀`, `0 ≤ δ₁R ≤ W₁`, `δ₁L * δ₁R = 0`) achieves fidelity at least `F_req`. -/
def multiFidelityFeasibleSet (f : ℝ → ℝ → ℝ) (F_req : ℝ) : Set (ℝ × ℝ) :=
  {W : ℝ × ℝ | 0 < W.1 ∧ 0 < W.2 ∧
    ∀ δ₁L δ₁R, 0 ≤ δ₁L → δ₁L ≤ W.1 → 0 ≤ δ₁R → δ₁R ≤ W.2 → δ₁L * δ₁R = 0 →
      F_req ≤ f δ₁L δ₁R}

/-- Definitional expansion of `multiFidelityFeasibleSet`. -/
theorem multiFidelityFeasibleSet_def (f : ℝ → ℝ → ℝ) (F_req : ℝ) :
    multiFidelityFeasibleSet f F_req =
      {W : ℝ × ℝ | 0 < W.1 ∧ 0 < W.2 ∧
        ∀ δ₁L δ₁R, 0 ≤ δ₁L → δ₁L ≤ W.1 → 0 ≤ δ₁R → δ₁R ≤ W.2 → δ₁L * δ₁R = 0 →
          F_req ≤ f δ₁L δ₁R} := rfl

/-- Corner-point optimality for the unit-memory swapping rate under a general strictly antitone
fidelity profile: `(Wbar₀, Wbar₁)` uniquely maximizes `unitMemoryRate` over
`unitFidelityFeasibleSet f F_req`. -/
theorem generalNoise_unitMemory_mht_optimal {f : ℝ → ℝ → ℝ}
    {q lam₀ lam₁ T₀ T₁ T_swp F_req Wbar₀ Wbar₁ : ℝ}
    (hq : 0 < q) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp)
    (hanti0 : StrictAntiOn (fun t ↦ f t 0) (Ici 0))
    (hanti1 : StrictAntiOn (fun t ↦ f 0 t) (Ici 0))
    (hWbar₀ : 0 ≤ Wbar₀) (hWbar₁ : 0 ≤ Wbar₁) (h0 : f Wbar₀ 0 = F_req) (h1 : f 0 Wbar₁ = F_req) :
    let S := unitFidelityFeasibleSet f F_req
    (Wbar₀, Wbar₁) ∈ S ∧
      IsMaxOn (fun W : ℝ × ℝ ↦ unitMemoryRate q lam₀ lam₁ W.1 W.2 T₀ T₁ T_swp)
        S (Wbar₀, Wbar₁) ∧
      ∀ W ∈ S, W ≠ (Wbar₀, Wbar₁) →
        unitMemoryRate q lam₀ lam₁ W.1 W.2 T₀ T₁ T_swp <
          unitMemoryRate q lam₀ lam₁ Wbar₀ Wbar₁ T₀ T₁ T_swp := by
  intro S
  have hS : S = Icc 0 Wbar₀ ×ˢ Icc 0 Wbar₁ := by
    ext ⟨W₀, W₁⟩
    simp only [S, unitFidelityFeasibleSet_def, Set.mem_ofPred_eq, mem_prod, mem_Icc]
    constructor
    · rintro ⟨hW₀, hW₁, hall⟩
      have ⟨hL, hR⟩ := (general_fidelity_constraint_iff_le_optMHT hanti0 hanti1
        hWbar₀ hWbar₁ hW₀ hW₁ h0 h1).mp hall
      exact ⟨⟨hW₀, hL⟩, ⟨hW₁, hR⟩⟩
    · rintro ⟨⟨hW₀, hL⟩, ⟨hW₁, hR⟩⟩
      exact ⟨hW₀, hW₁, (general_fidelity_constraint_iff_le_optMHT hanti0 hanti1
        hWbar₀ hWbar₁ hW₀ hW₁ h0 h1).mpr ⟨hL, hR⟩⟩
  have hopt := theorem3_unitMemory_mht_optimal hq hlam₀ hlam₁ hWbar₀ hWbar₁ hT₀ hT₁ hT_swp
  exact ⟨hS.symm ▸ ⟨⟨hWbar₀, le_rfl⟩, ⟨hWbar₁, le_rfl⟩⟩, hS.symm ▸ hopt.1, hS.symm ▸ hopt.2⟩

/-- Corner-point optimality for the multiple-memory birth–death swapping rate under a general
strictly antitone fidelity profile: `(Wbar₀, Wbar₁)` uniquely maximizes `bdpThroughput` over
`multiFidelityFeasibleSet f F_req`. -/
theorem generalNoise_multiMemory_mht_optimal {f : ℝ → ℝ → ℝ}
    {q F_req Wbar₀ Wbar₁ : ℝ} {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    (hq : 0 < q) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (hlam₀0 : 0 < lam₀ 0) (hlam₁0 : 0 < lam₁ 0)
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k ∧ lam₀ k ≤ lam₀ 0)
    (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k ∧ lam₁ k ≤ lam₁ 0)
    (hanti0 : StrictAntiOn (fun t ↦ f t 0) (Ici 0))
    (hanti1 : StrictAntiOn (fun t ↦ f 0 t) (Ici 0))
    (hWbar₀ : 0 < Wbar₀) (hWbar₁ : 0 < Wbar₁)
    (h0 : f Wbar₀ 0 = F_req) (h1 : f 0 Wbar₁ = F_req) :
    let S := multiFidelityFeasibleSet f F_req
    (Wbar₀, Wbar₁) ∈ S ∧
      IsMaxOn (fun W : ℝ × ℝ ↦ bdpThroughput q K₀ K₁ lam₀ lam₁ W.1 W.2) S (Wbar₀, Wbar₁) ∧
      ∀ W ∈ S, W ≠ (Wbar₀, Wbar₁) →
        bdpThroughput q K₀ K₁ lam₀ lam₁ W.1 W.2 <
          bdpThroughput q K₀ K₁ lam₀ lam₁ Wbar₀ Wbar₁ := by
  intro S
  have hS : S = Ioc 0 Wbar₀ ×ˢ Ioc 0 Wbar₁ := by
    ext ⟨W₀, W₁⟩
    simp only [S, multiFidelityFeasibleSet_def, Set.mem_ofPred_eq, mem_prod, mem_Ioc]
    constructor
    · rintro ⟨hW₀, hW₁, hall⟩
      have ⟨hL, hR⟩ := (general_fidelity_constraint_iff_le_optMHT hanti0 hanti1
        hWbar₀.le hWbar₁.le hW₀.le hW₁.le h0 h1).mp hall
      exact ⟨⟨hW₀, hL⟩, ⟨hW₁, hR⟩⟩
    · rintro ⟨⟨hW₀, hL⟩, ⟨hW₁, hR⟩⟩
      exact ⟨hW₀, hW₁, (general_fidelity_constraint_iff_le_optMHT hanti0 hanti1
        hWbar₀.le hWbar₁.le hW₀.le hW₁.le h0 h1).mpr ⟨hL, hR⟩⟩
  have hopt := theorem3_multiMemory_mht_optimal hq hK₀ hK₁ hlam₀0 hlam₁0 hlam₀ hlam₁ hWbar₀ hWbar₁
  exact ⟨hS.symm ▸ ⟨⟨hWbar₀, le_rfl⟩, ⟨hWbar₁, le_rfl⟩⟩, hS.symm ▸ hopt.1, hS.symm ▸ hopt.2⟩

/-- Predicate asserting that `(Wbar₀, Wbar₁)` is a pair of strictly positive holding-time bounds
uniquely solving `fid W₀ 0 = F_req` on `(0, ∞)` and `fid 0 W₁ = F_req` on `(0, ∞)` and uniquely
maximizing the rate objective `rate` over `S`. -/
def OptMHTSolution (fid : ℝ → ℝ → ℝ) (F_req : ℝ) (S : Set (ℝ × ℝ))
    (rate : ℝ × ℝ → ℝ) (Wbar₀ Wbar₁ : ℝ) : Prop :=
  0 < Wbar₀ ∧ 0 < Wbar₁ ∧
    (∀ W₀ : ℝ, (0 < W₀ ∧ fid W₀ 0 = F_req) ↔ W₀ = Wbar₀) ∧
    (∀ W₁ : ℝ, (0 < W₁ ∧ fid 0 W₁ = F_req) ↔ W₁ = Wbar₁) ∧
    (Wbar₀, Wbar₁) ∈ S ∧ IsMaxOn rate S (Wbar₀, Wbar₁) ∧
    ∀ W ∈ S, W ≠ (Wbar₀, Wbar₁) → rate W < rate (Wbar₀, Wbar₁)

/-- Definitional expansion of `OptMHTSolution`. -/
theorem optMHTSolution_def (fid : ℝ → ℝ → ℝ) (F_req : ℝ) (S : Set (ℝ × ℝ))
    (rate : ℝ × ℝ → ℝ) (Wbar₀ Wbar₁ : ℝ) :
    OptMHTSolution fid F_req S rate Wbar₀ Wbar₁ ↔
      0 < Wbar₀ ∧ 0 < Wbar₁ ∧
        (∀ W₀ : ℝ, (0 < W₀ ∧ fid W₀ 0 = F_req) ↔ W₀ = Wbar₀) ∧
        (∀ W₁ : ℝ, (0 < W₁ ∧ fid 0 W₁ = F_req) ↔ W₁ = Wbar₁) ∧
        (Wbar₀, Wbar₁) ∈ S ∧ IsMaxOn rate S (Wbar₀, Wbar₁) ∧
        ∀ W ∈ S, W ≠ (Wbar₀, Wbar₁) → rate W < rate (Wbar₀, Wbar₁) := Iff.rfl

/-- End-to-end unit-memory MHT optimality under general time-dependent memory noise: for continuous
strictly antitone end-to-end fidelity slices satisfying the intermediate-value bracketing
conditions, there exist unique positive holding-time bounds `Wbar₀, Wbar₁` solving the exact
density-matrix fidelity equation `Re Tr(ρ_{Ψ⁺} ρ₀₂) = F_req`, and `(Wbar₀, Wbar₁)` uniquely
maximizes `unitMemoryRate` over `unitFidelityFeasibleSet fid F_req`. -/
theorem generalE2EFidelity_unitMemory_mht_optimal {v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ}
    {v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ F_req q lam₀ lam₁ T₀ T₁ : ℝ}
    (hq : 0 < q) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp)
    (hcont0 : ContinuousOn (fun δ₁L ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L 0) (Ici 0))
    (hcont1 : ContinuousOn (fun δ₁R ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 δ₁R) (Ici 0))
    (hanti0 : StrictAntiOn (fun δ₁L ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L 0) (Ici 0))
    (hanti1 : StrictAntiOn (fun δ₁R ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 δ₁R) (Ici 0))
    (hF_hi : F_req < generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0)
    (hF_lo0 : ∃ M ≥ 0, generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ M 0 ≤ F_req)
    (hF_lo1 : ∃ M ≥ 0, generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 M ≤ F_req) :
    let fid := fun δ₁L δ₁R ↦ ((bellStatePsiPlus *
      e2eState v₀ v₁ v₂ w₀ w₁ w₂ v01B v12B w01B w12B β₁
        (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
        (τ₁₂ + δ₁R + T_swp + ℓ₁₂)).trace).re
    ∃ Wbar₀ Wbar₁ : ℝ, OptMHTSolution fid F_req (unitFidelityFeasibleSet fid F_req)
      (fun W : ℝ × ℝ ↦ unitMemoryRate q lam₀ lam₁ W.1 W.2 T₀ T₁ T_swp) Wbar₀ Wbar₁ := by
  intro fid
  have hfid : fid = generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ := by
    funext δ₁L δ₁R
    exact re_trace_e2eState_eq_generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R
  obtain ⟨Wbar₀, ⟨hWbar₀_pos, hWbar₀_eq⟩, hWbar₀_uniq⟩ :=
    existsUnique_generalOptMHT0 hcont0 hanti0 hF_hi hF_lo0
  obtain ⟨Wbar₁, ⟨hWbar₁_pos, hWbar₁_eq⟩, hWbar₁_uniq⟩ :=
    existsUnique_generalOptMHT1 hcont1 hanti1 hF_hi hF_lo1
  have hopt := generalNoise_unitMemory_mht_optimal hq hlam₀ hlam₁ hT₀ hT₁ hT_swp
    hanti0 hanti1 hWbar₀_pos.le hWbar₁_pos.le hWbar₀_eq hWbar₁_eq
  refine ⟨Wbar₀, Wbar₁, hWbar₀_pos, hWbar₁_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro W₀
    rw [hfid]
    exact ⟨fun h ↦ hWbar₀_uniq W₀ h, fun h ↦ h ▸ ⟨hWbar₀_pos, hWbar₀_eq⟩⟩
  · intro W₁
    rw [hfid]
    exact ⟨fun h ↦ hWbar₁_uniq W₁ h, fun h ↦ h ▸ ⟨hWbar₁_pos, hWbar₁_eq⟩⟩
  · simpa only [hfid] using hopt.1
  · simpa only [hfid] using hopt.2.1
  · simpa only [hfid] using hopt.2.2

/-- End-to-end multiple-memory birth–death MHT optimality under general time-dependent memory
noise: there exist unique positive holding-time bounds `Wbar₀, Wbar₁` solving the exact
density-matrix fidelity equation `Re Tr(ρ_{Ψ⁺} ρ₀₂) = F_req`, and `(Wbar₀, Wbar₁)` uniquely
maximizes `bdpThroughput` over `multiFidelityFeasibleSet fid F_req`. -/
theorem generalE2EFidelity_multiMemory_mht_optimal {v₀ v₁ v₂ w₀ w₁ w₂ : ℝ → ℝ}
    {v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ F_req q : ℝ}
    {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    (hq : 0 < q) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (hlam₀0 : 0 < lam₀ 0) (hlam₁0 : 0 < lam₁ 0)
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k ∧ lam₀ k ≤ lam₀ 0)
    (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k ∧ lam₁ k ≤ lam₁ 0)
    (hcont0 : ContinuousOn (fun δ₁L ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L 0) (Ici 0))
    (hcont1 : ContinuousOn (fun δ₁R ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 δ₁R) (Ici 0))
    (hanti0 : StrictAntiOn (fun δ₁L ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L 0) (Ici 0))
    (hanti1 : StrictAntiOn (fun δ₁R ↦ generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 δ₁R) (Ici 0))
    (hF_hi : F_req < generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0)
    (hF_lo0 : ∃ M ≥ 0, generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ M 0 ≤ F_req)
    (hF_lo1 : ∃ M ≥ 0, generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 M ≤ F_req) :
    let fid := fun δ₁L δ₁R ↦ ((bellStatePsiPlus *
      e2eState v₀ v₁ v₂ w₀ w₁ w₂ v01B v12B w01B w12B β₁
        (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
        (τ₁₂ + δ₁R + T_swp + ℓ₁₂)).trace).re
    ∃ Wbar₀ Wbar₁ : ℝ, OptMHTSolution fid F_req (multiFidelityFeasibleSet fid F_req)
      (fun W : ℝ × ℝ ↦ bdpThroughput q K₀ K₁ lam₀ lam₁ W.1 W.2) Wbar₀ Wbar₁ := by
  intro fid
  have hfid : fid = generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ := by
    funext δ₁L δ₁R
    exact re_trace_e2eState_eq_generalE2EFidelity v₀ v₁ v₂ w₀ w₁ w₂
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ δ₁L δ₁R
  obtain ⟨Wbar₀, ⟨hWbar₀_pos, hWbar₀_eq⟩, hWbar₀_uniq⟩ :=
    existsUnique_generalOptMHT0 hcont0 hanti0 hF_hi hF_lo0
  obtain ⟨Wbar₁, ⟨hWbar₁_pos, hWbar₁_eq⟩, hWbar₁_uniq⟩ :=
    existsUnique_generalOptMHT1 hcont1 hanti1 hF_hi hF_lo1
  have hopt := generalNoise_multiMemory_mht_optimal hq hK₀ hK₁ hlam₀0 hlam₁0 hlam₀ hlam₁
    hanti0 hanti1 hWbar₀_pos hWbar₁_pos hWbar₀_eq hWbar₁_eq
  refine ⟨Wbar₀, Wbar₁, hWbar₀_pos, hWbar₁_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro W₀
    rw [hfid]
    exact ⟨fun h ↦ hWbar₀_uniq W₀ h, fun h ↦ h ▸ ⟨hWbar₀_pos, hWbar₀_eq⟩⟩
  · intro W₁
    rw [hfid]
    exact ⟨fun h ↦ hWbar₁_uniq W₁ h, fun h ↦ h ▸ ⟨hWbar₁_pos, hWbar₁_eq⟩⟩
  · simpa only [hfid] using hopt.1
  · simpa only [hfid] using hopt.2.1
  · simpa only [hfid] using hopt.2.2

end UniqueThresholdsAndReduction

/-! ### 3. Concrete Markovian and Gaussian instantiations -/

section ConcreteInstantiations

private lemma markovianDecay_strictAntiOn {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (markovianDecay μ) (Ici 0) := fun _ _ _ _ h ↦ by
  rw [markovianDecay_def, markovianDecay_def]; exact Real.exp_lt_exp.mpr (by nlinarith)

private lemma gaussianDecay_strictAntiOn {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (gaussianDecay γ) (Ici 0) := fun a ha b hb h ↦ by
  rw [gaussianDecay_def, gaussianDecay_def]
  have ha0 : 0 ≤ a := mem_Ici.mp ha
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  exact Real.exp_lt_exp.mpr (by nlinarith [sq_pos_of_pos hγ])

private lemma tendsto_exp_neg_lin {r c : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(r * t + c))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -(r * t + c)) atTop atBot := by
    have hm : Tendsto (fun t : ℝ ↦ r * t) atTop atTop :=
      Tendsto.const_mul_atTop hr tendsto_id
    have ha : Tendsto (fun t : ℝ ↦ r * t + c) atTop atTop :=
      hm.atTop_add tendsto_const_nhds
    exact tendsto_neg_atTop_atBot.comp ha
  exact Real.tendsto_exp_atBot.comp h1

private lemma tendsto_exp_neg_quad {a b c : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(a * t ^ 2 + b * t + c))) atTop (𝓝 0) := by
  have hquad : Tendsto (fun t : ℝ ↦ a * t ^ 2 + b * t + c) atTop atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ a * t + b) atTop atTop :=
      (Tendsto.const_mul_atTop ha tendsto_id).atTop_add tendsto_const_nhds
    have hmul : Tendsto (fun t : ℝ ↦ (a * t + b) * t) atTop atTop :=
      hlin.atTop_mul_atTop₀ tendsto_id
    have hadd : Tendsto (fun t : ℝ ↦ (a * t + b) * t + c) atTop atTop :=
      hmul.atTop_add tendsto_const_nhds
    exact hadd.congr fun t ↦ by ring
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hquad)

private lemma exists_nonneg_le_of_tendsto {f : ℝ → ℝ} {L F_req : ℝ}
    (hlim : Tendsto f atTop (𝓝 L)) (hF_lo : L < F_req) : ∃ M ≥ 0, f M ≤ F_req := by
  rcases Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hF_lo)) with ⟨M, hM⟩
  exact ⟨max M 0, le_max_right _ _, (hM _ (le_max_left _ _)).le⟩

private lemma markovian_depol_dephasing_props
    {μ₀ μ₁ μ₂ γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ : ℝ}
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hv01 : 0 < v01B) (hv12 : 0 < v12B) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hβ : 0 < β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂) :
    let f := generalE2EFidelity (markovianDecay μ₀) (markovianDecay μ₁) (markovianDecay μ₂)
      (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂
    ContinuousOn (fun t ↦ f t 0) (Ici 0) ∧ ContinuousOn (fun t ↦ f 0 t) (Ici 0) ∧
      StrictAntiOn (fun t ↦ f t 0) (Ici 0) ∧ StrictAntiOn (fun t ↦ f 0 t) (Ici 0) ∧
      Tendsto (fun t ↦ f t 0) atTop (𝓝 (1 / 4)) ∧
      Tendsto (fun t ↦ f 0 t) atTop (𝓝 (1 / 4)) := by
  intro f
  have hantiL := generalE2EFidelity_left_strictAntiOn
    (fun t _ ↦ markovianDecay_pos μ₀ t) (fun t _ ↦ markovianDecay_pos μ₁ t)
    (fun t _ ↦ markovianDecay_pos μ₂ t) (fun t _ ↦ markovianDecay_pos γ₀ t)
    (fun t _ ↦ markovianDecay_pos γ₁ t) (fun t _ ↦ markovianDecay_pos γ₂ t)
    (markovianDecay_antitoneOn hμ₀.le) (markovianDecay_antitoneOn hμ₁.le)
    (markovianDecay_antitoneOn hγ₀) (markovianDecay_antitoneOn hγ₁)
    (Or.inl (markovianDecay_strictAntiOn hμ₀)) hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂
  have hantiR := generalE2EFidelity_right_strictAntiOn
    (fun t _ ↦ markovianDecay_pos μ₀ t) (fun t _ ↦ markovianDecay_pos μ₁ t)
    (fun t _ ↦ markovianDecay_pos μ₂ t) (fun t _ ↦ markovianDecay_pos γ₀ t)
    (fun t _ ↦ markovianDecay_pos γ₁ t) (fun t _ ↦ markovianDecay_pos γ₂ t)
    (markovianDecay_antitoneOn hμ₂.le) (markovianDecay_antitoneOn hμ₁.le)
    (markovianDecay_antitoneOn hγ₂) (markovianDecay_antitoneOn hγ₁)
    (Or.inl (markovianDecay_strictAntiOn hμ₂)) hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂
  have hL_eq : ∀ δ₁L, f δ₁L 0 =
      (1 + (v01B * v12B * β₁ *
          Real.exp (-((μ₀ + μ₁) * δ₁L + totalAgeBase μ₀ μ₁ μ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂))) *
        (1 + 2 * (w01B * w12B *
          Real.exp (-((γ₀ + γ₁) * δ₁L + totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂))))) / 4 := by
    intro δ₁L
    dsimp only [f]
    rw [generalE2EFidelity_def, e2eFidelityFormula_def, v02_markovian,
      w02_markovian, totalAgeBase_def, totalAgeBase_def]
    congr 2; ring_nf
  have hR_eq : ∀ δ₁R, f 0 δ₁R =
      (1 + (v01B * v12B * β₁ *
          Real.exp (-((μ₁ + μ₂) * δ₁R + totalAgeBase μ₀ μ₁ μ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂))) *
        (1 + 2 * (w01B * w12B *
          Real.exp (-((γ₁ + γ₂) * δ₁R + totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂))))) / 4 := by
    intro δ₁R
    dsimp only [f]
    rw [generalE2EFidelity_def, e2eFidelityFormula_def, v02_markovian,
      w02_markovian, totalAgeBase_def, totalAgeBase_def]
    congr 2; ring_nf
  have hcontL : Continuous (fun δ₁L ↦ f δ₁L 0) := by
    rw [show (fun δ₁L ↦ f δ₁L 0) = _ from funext hL_eq]; fun_prop
  have hcontR : Continuous (fun δ₁R ↦ f 0 δ₁R) := by
    rw [show (fun δ₁R ↦ f 0 δ₁R) = _ from funext hR_eq]; fun_prop
  have hAγ : 0 ≤ totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ := by
    rw [totalAgeBase_def]; positivity
  have hlimL : Tendsto (fun δ₁L ↦ f δ₁L 0) atTop (𝓝 (1 / 4)) := by
    have hhi : Tendsto (fun δ₁L : ℝ ↦ (1 + (v01B * v12B * β₁ * (1 + 2 * (w01B * w12B))) *
        Real.exp (-((μ₀ + μ₁) * δ₁L + totalAgeBase μ₀ μ₁ μ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂))) / 4)
        atTop (𝓝 (1 / 4)) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds.add
          ((tendsto_exp_neg_lin (add_pos hμ₀ hμ₁)).const_mul
            (v01B * v12B * β₁ * (1 + 2 * (w01B * w12B))))).div_const 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.eventually_atTop.mpr ⟨0, fun δ hδ ↦ ?_⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun δ hδ ↦ ?_⟩)
    · rw [hL_eq δ]
      have : 0 < v01B * v12B * β₁ *
          Real.exp (-((μ₀ + μ₁) * δ + totalAgeBase μ₀ μ₁ μ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂)) := by
        positivity
      have : 0 < w01B * w12B *
          Real.exp (-((γ₀ + γ₁) * δ + totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂)) := by
        positivity
      nlinarith
    · rw [hL_eq δ]
      have hw1 : Real.exp (-((γ₀ + γ₁) * δ + totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hv_pos : 0 < v01B * v12B * β₁ *
          Real.exp (-((μ₀ + μ₁) * δ + totalAgeBase μ₀ μ₁ μ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂)) := by
        positivity
      have hinner : 1 + 2 * (w01B * w12B *
            Real.exp (-((γ₀ + γ₁) * δ + totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂))) ≤
          1 + 2 * (w01B * w12B) := by nlinarith [mul_pos hw01 hw12]
      have hprod := mul_le_mul_of_nonneg_left hinner hv_pos.le
      linarith
  have hlimR : Tendsto (fun δ₁R ↦ f 0 δ₁R) atTop (𝓝 (1 / 4)) := by
    have hhi : Tendsto (fun δ₁R : ℝ ↦ (1 + (v01B * v12B * β₁ * (1 + 2 * (w01B * w12B))) *
        Real.exp (-((μ₁ + μ₂) * δ₁R + totalAgeBase μ₀ μ₁ μ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂))) / 4)
        atTop (𝓝 (1 / 4)) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds.add
          ((tendsto_exp_neg_lin (add_pos hμ₁ hμ₂)).const_mul
            (v01B * v12B * β₁ * (1 + 2 * (w01B * w12B))))).div_const 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.eventually_atTop.mpr ⟨0, fun δ hδ ↦ ?_⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun δ hδ ↦ ?_⟩)
    · rw [hR_eq δ]
      have : 0 < v01B * v12B * β₁ *
          Real.exp (-((μ₁ + μ₂) * δ + totalAgeBase μ₀ μ₁ μ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂)) := by
        positivity
      have : 0 < w01B * w12B *
          Real.exp (-((γ₁ + γ₂) * δ + totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂)) := by
        positivity
      nlinarith
    · rw [hR_eq δ]
      have hw1 : Real.exp (-((γ₁ + γ₂) * δ + totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hv_pos : 0 < v01B * v12B * β₁ *
          Real.exp (-((μ₁ + μ₂) * δ + totalAgeBase μ₀ μ₁ μ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂)) := by
        positivity
      have hinner : 1 + 2 * (w01B * w12B *
            Real.exp (-((γ₁ + γ₂) * δ + totalAgeBase γ₀ γ₁ γ₂ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂))) ≤
          1 + 2 * (w01B * w12B) := by nlinarith [mul_pos hw01 hw12]
      have hprod := mul_le_mul_of_nonneg_left hinner hv_pos.le
      linarith
  exact ⟨hcontL.continuousOn, hcontR.continuousOn, hantiL, hantiR, hlimL, hlimR⟩

private lemma gaussian_dephasing_props
    {γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hv01 : 0 < v01B) (hv12 : 0 < v12B) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hβ : 0 < β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂) :
    let f := generalE2EFidelity (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (gaussianDecay γ₀) (gaussianDecay γ₁) (gaussianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂
    ContinuousOn (fun t ↦ f t 0) (Ici 0) ∧ ContinuousOn (fun t ↦ f 0 t) (Ici 0) ∧
      StrictAntiOn (fun t ↦ f t 0) (Ici 0) ∧ StrictAntiOn (fun t ↦ f 0 t) (Ici 0) ∧
      Tendsto (fun t ↦ f t 0) atTop (𝓝 ((1 + v01B * v12B * β₁) / 4)) ∧
      Tendsto (fun t ↦ f 0 t) atTop (𝓝 ((1 + v01B * v12B * β₁) / 4)) := by
  intro f
  have hantiL := generalE2EFidelity_left_strictAntiOn
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    (fun t _ ↦ gaussianDecay_pos γ₀ t) (fun t _ ↦ gaussianDecay_pos γ₁ t)
    (fun t _ ↦ gaussianDecay_pos γ₂ t)
    antitoneOn_const antitoneOn_const
    (gaussianDecay_antitoneOn γ₀) (gaussianDecay_antitoneOn γ₁)
    (Or.inr (Or.inr (Or.inl (gaussianDecay_strictAntiOn hγ₀))))
    hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂
  have hantiR := generalE2EFidelity_right_strictAntiOn
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    (fun t _ ↦ gaussianDecay_pos γ₀ t) (fun t _ ↦ gaussianDecay_pos γ₁ t)
    (fun t _ ↦ gaussianDecay_pos γ₂ t)
    antitoneOn_const antitoneOn_const
    (gaussianDecay_antitoneOn γ₂) (gaussianDecay_antitoneOn γ₁)
    (Or.inr (Or.inr (Or.inl (gaussianDecay_strictAntiOn hγ₂))))
    hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂
  have hL_eq : ∀ δ₁L, f δ₁L 0 =
      (1 + v01B * v12B * β₁ * (1 + 2 * (w01B * w12B *
        Real.exp (-((γ₀ ^ 2 + γ₁ ^ 2) * δ₁L ^ 2 +
          (2 * γ₀ ^ 2 * (τ₀₁ + T_swp + ℓ₀₁) + 2 * γ₁ ^ 2 * τ₀₁) * δ₁L +
          (γ₀ ^ 2 * (τ₀₁ + T_swp + ℓ₀₁) ^ 2 + γ₂ ^ 2 * (τ₁₂ + T_swp + ℓ₁₂) ^ 2 +
            γ₁ ^ 2 * (τ₀₁ ^ 2 + τ₁₂ ^ 2))))))) / 4 := fun δ₁L ↦ by
    dsimp only [f]
    rw [generalE2EFidelity_def, e2eFidelityFormula_def, v02_def, v02B_def, w02_gaussian]
    congr 2; ring_nf
  have hR_eq : ∀ δ₁R, f 0 δ₁R =
      (1 + v01B * v12B * β₁ * (1 + 2 * (w01B * w12B *
        Real.exp (-((γ₁ ^ 2 + γ₂ ^ 2) * δ₁R ^ 2 +
          (2 * γ₂ ^ 2 * (τ₁₂ + T_swp + ℓ₁₂) + 2 * γ₁ ^ 2 * τ₁₂) * δ₁R +
          (γ₀ ^ 2 * (τ₀₁ + T_swp + ℓ₀₁) ^ 2 + γ₂ ^ 2 * (τ₁₂ + T_swp + ℓ₁₂) ^ 2 +
            γ₁ ^ 2 * (τ₀₁ ^ 2 + τ₁₂ ^ 2))))))) / 4 := fun δ₁R ↦ by
    dsimp only [f]
    rw [generalE2EFidelity_def, e2eFidelityFormula_def, v02_def, v02B_def, w02_gaussian]
    congr 2; ring_nf
  have hcontL : Continuous (fun δ₁L ↦ f δ₁L 0) := by
    rw [show (fun δ₁L ↦ f δ₁L 0) = _ from funext hL_eq]; fun_prop
  have hcontR : Continuous (fun δ₁R ↦ f 0 δ₁R) := by
    rw [show (fun δ₁R ↦ f 0 δ₁R) = _ from funext hR_eq]; fun_prop
  have hlimL : Tendsto (fun δ₁L ↦ f δ₁L 0) atTop (𝓝 ((1 + v01B * v12B * β₁) / 4)) := by
    rw [show (fun δ₁L ↦ f δ₁L 0) = _ from funext hL_eq]
    have hexp := tendsto_exp_neg_quad (a := γ₀ ^ 2 + γ₁ ^ 2)
      (b := 2 * γ₀ ^ 2 * (τ₀₁ + T_swp + ℓ₀₁) + 2 * γ₁ ^ 2 * τ₀₁)
      (c := γ₀ ^ 2 * (τ₀₁ + T_swp + ℓ₀₁) ^ 2 + γ₂ ^ 2 * (τ₁₂ + T_swp + ℓ₁₂) ^ 2 +
        γ₁ ^ 2 * (τ₀₁ ^ 2 + τ₁₂ ^ 2)) (by positivity)
    simpa only [mul_zero, add_zero, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add
        (((tendsto_const_nhds (x := (1 : ℝ))).add
          ((hexp.const_mul (w01B * w12B)).const_mul 2)).const_mul
          (v01B * v12B * β₁))).div_const 4)
  have hlimR : Tendsto (fun δ₁R ↦ f 0 δ₁R) atTop (𝓝 ((1 + v01B * v12B * β₁) / 4)) := by
    rw [show (fun δ₁R ↦ f 0 δ₁R) = _ from funext hR_eq]
    have hexp := tendsto_exp_neg_quad (a := γ₁ ^ 2 + γ₂ ^ 2)
      (b := 2 * γ₂ ^ 2 * (τ₁₂ + T_swp + ℓ₁₂) + 2 * γ₁ ^ 2 * τ₁₂)
      (c := γ₀ ^ 2 * (τ₀₁ + T_swp + ℓ₀₁) ^ 2 + γ₂ ^ 2 * (τ₁₂ + T_swp + ℓ₁₂) ^ 2 +
        γ₁ ^ 2 * (τ₀₁ ^ 2 + τ₁₂ ^ 2)) (by positivity)
    simpa only [mul_zero, add_zero, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add
        (((tendsto_const_nhds (x := (1 : ℝ))).add
          ((hexp.const_mul (w01B * w12B)).const_mul 2)).const_mul
          (v01B * v12B * β₁))).div_const 4)
  exact ⟨hcontL.continuousOn, hcontR.continuousOn, hantiL, hantiR, hlimL, hlimR⟩

/-- Under Markovian depolarizing-and-dephasing memory noise with positive depolarizing rates
`μ₀, μ₁, μ₂` and nonnegative dephasing rates `γ₀, γ₁, γ₂`, any target fidelity
`1 / 4 < F_req < F_max` yields unique positive MHT bounds `Wbar₀, Wbar₁`. -/
theorem existsUnique_generalOptMHT_markovian_depol_dephasing
    {μ₀ μ₁ μ₂ γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ F_req : ℝ}
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hv01 : 0 < v01B) (hv12 : 0 < v12B) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hβ : 0 < β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂)
    (hF_lo : (1 / 4 : ℝ) < F_req)
    (hF_hi : F_req < generalE2EFidelity (markovianDecay μ₀) (markovianDecay μ₁) (markovianDecay μ₂)
      (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0) :
    (∃! Wbar₀ : ℝ, 0 < Wbar₀ ∧ generalE2EFidelity (markovianDecay μ₀) (markovianDecay μ₁)
      (markovianDecay μ₂) (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ Wbar₀ 0 = F_req) ∧
    (∃! Wbar₁ : ℝ, 0 < Wbar₁ ∧ generalE2EFidelity (markovianDecay μ₀) (markovianDecay μ₁)
      (markovianDecay μ₂) (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 Wbar₁ = F_req) := by
  obtain ⟨hcontL, hcontR, hantiL, hantiR, hlimL, hlimR⟩ := markovian_depol_dephasing_props
    hμ₀ hμ₁ hμ₂ hγ₀ hγ₁ hγ₂ hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂
  exact ⟨existsUnique_pos_eq_of_tendsto_atTop hcontL hantiL hlimL hF_lo hF_hi,
    existsUnique_pos_eq_of_tendsto_atTop hcontR hantiR hlimR hF_lo hF_hi⟩

/-- End-to-end unit-memory MHT optimality under Markovian depolarizing-and-dephasing memory noise:
any target fidelity `1 / 4 < F_req < F_max` determines unique positive thresholds `Wbar₀, Wbar₁`
solving `Re Tr(ρ_{Ψ⁺} ρ₀₂) = F_req` that uniquely maximize `unitMemoryRate` over
`unitFidelityFeasibleSet fid F_req`. -/
theorem generalOptMHT_markovian_depol_dephasing_unitMemory_optimal
    {μ₀ μ₁ μ₂ γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ F_req q lam₀ lam₁ T₀ T₁ : ℝ}
    (hq : 0 < q) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hv01 : 0 < v01B) (hv12 : 0 < v12B) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hβ : 0 < β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂)
    (hF_lo : (1 / 4 : ℝ) < F_req)
    (hF_hi : F_req < generalE2EFidelity (markovianDecay μ₀) (markovianDecay μ₁) (markovianDecay μ₂)
      (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0) :
    let fid := fun δ₁L δ₁R ↦ ((bellStatePsiPlus *
      e2eState (markovianDecay μ₀) (markovianDecay μ₁) (markovianDecay μ₂)
        (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
        v01B v12B w01B w12B β₁
        (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
        (τ₁₂ + δ₁R + T_swp + ℓ₁₂)).trace).re
    ∃ Wbar₀ Wbar₁ : ℝ, OptMHTSolution fid F_req (unitFidelityFeasibleSet fid F_req)
      (fun W : ℝ × ℝ ↦ unitMemoryRate q lam₀ lam₁ W.1 W.2 T₀ T₁ T_swp) Wbar₀ Wbar₁ := by
  obtain ⟨hcontL, hcontR, hantiL, hantiR, hlimL, hlimR⟩ := markovian_depol_dephasing_props
    hμ₀ hμ₁ hμ₂ hγ₀ hγ₁ hγ₂ hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂
  exact generalE2EFidelity_unitMemory_mht_optimal hq hlam₀ hlam₁ hT₀ hT₁ hT
    hcontL hcontR hantiL hantiR hF_hi
    (exists_nonneg_le_of_tendsto hlimL hF_lo) (exists_nonneg_le_of_tendsto hlimR hF_lo)

/-- End-to-end multiple-memory birth–death MHT optimality under Markovian depolarizing-and-dephasing
memory noise: any target fidelity `1 / 4 < F_req < F_max` determines unique positive thresholds
`Wbar₀, Wbar₁` solving `Re Tr(ρ_{Ψ⁺} ρ₀₂) = F_req` that uniquely maximize `bdpThroughput` over
`multiFidelityFeasibleSet fid F_req`. -/
theorem generalOptMHT_markovian_depol_dephasing_multiMemory_optimal
    {μ₀ μ₁ μ₂ γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ F_req q : ℝ}
    {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    (hq : 0 < q) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (hlam₀0 : 0 < lam₀ 0) (hlam₁0 : 0 < lam₁ 0)
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k ∧ lam₀ k ≤ lam₀ 0)
    (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k ∧ lam₁ k ≤ lam₁ 0)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hv01 : 0 < v01B) (hv12 : 0 < v12B) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hβ : 0 < β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂)
    (hF_lo : (1 / 4 : ℝ) < F_req)
    (hF_hi : F_req < generalE2EFidelity (markovianDecay μ₀) (markovianDecay μ₁) (markovianDecay μ₂)
      (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0) :
    let fid := fun δ₁L δ₁R ↦ ((bellStatePsiPlus *
      e2eState (markovianDecay μ₀) (markovianDecay μ₁) (markovianDecay μ₂)
        (markovianDecay γ₀) (markovianDecay γ₁) (markovianDecay γ₂)
        v01B v12B w01B w12B β₁
        (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
        (τ₁₂ + δ₁R + T_swp + ℓ₁₂)).trace).re
    ∃ Wbar₀ Wbar₁ : ℝ, OptMHTSolution fid F_req (multiFidelityFeasibleSet fid F_req)
      (fun W : ℝ × ℝ ↦ bdpThroughput q K₀ K₁ lam₀ lam₁ W.1 W.2) Wbar₀ Wbar₁ := by
  obtain ⟨hcontL, hcontR, hantiL, hantiR, hlimL, hlimR⟩ := markovian_depol_dephasing_props
    hμ₀ hμ₁ hμ₂ hγ₀ hγ₁ hγ₂ hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂
  exact generalE2EFidelity_multiMemory_mht_optimal hq hK₀ hK₁ hlam₀0 hlam₁0 hlam₀ hlam₁
    hcontL hcontR hantiL hantiR hF_hi
    (exists_nonneg_le_of_tendsto hlimL hF_lo) (exists_nonneg_le_of_tendsto hlimR hF_lo)

/-- Under Gaussian dephasing memory noise (`v_i ≡ 1`, `w_i(t) = exp(-(γ_i^2 t^2))`) with positive
`γ₀, γ₁, γ₂`, any target fidelity `(1 + v01B * v12B * β₁) / 4 < F_req < F_max` yields unique
positive MHT bounds `Wbar₀, Wbar₁`. -/
theorem existsUnique_generalOptMHT_gaussian_dephasing
    {γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ F_req : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hv01 : 0 < v01B) (hv12 : 0 < v12B) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hβ : 0 < β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂)
    (hF_lo : (1 + v01B * v12B * β₁) / 4 < F_req)
    (hF_hi : F_req < generalE2EFidelity (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (gaussianDecay γ₀) (gaussianDecay γ₁) (gaussianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0) :
    (∃! Wbar₀ : ℝ, 0 < Wbar₀ ∧ generalE2EFidelity (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (gaussianDecay γ₀) (gaussianDecay γ₁) (gaussianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ Wbar₀ 0 = F_req) ∧
    (∃! Wbar₁ : ℝ, 0 < Wbar₁ ∧ generalE2EFidelity (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (gaussianDecay γ₀) (gaussianDecay γ₁) (gaussianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 Wbar₁ = F_req) := by
  obtain ⟨hcontL, hcontR, hantiL, hantiR, hlimL, hlimR⟩ := gaussian_dephasing_props
    hγ₀ hγ₁ hγ₂ hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂
  exact ⟨existsUnique_pos_eq_of_tendsto_atTop hcontL hantiL hlimL hF_lo hF_hi,
    existsUnique_pos_eq_of_tendsto_atTop hcontR hantiR hlimR hF_lo hF_hi⟩

/-- End-to-end unit-memory MHT optimality under Gaussian dephasing memory noise: any target fidelity
`(1 + v01B * v12B * β₁) / 4 < F_req < F_max` determines unique positive thresholds `Wbar₀, Wbar₁`
solving `Re Tr(ρ_{Ψ⁺} ρ₀₂) = F_req` that uniquely maximize `unitMemoryRate` over
`unitFidelityFeasibleSet fid F_req`. -/
theorem generalOptMHT_gaussian_dephasing_unitMemory_optimal
    {γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ F_req q lam₀ lam₁ T₀ T₁ : ℝ}
    (hq : 0 < q) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁)
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hv01 : 0 < v01B) (hv12 : 0 < v12B) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hβ : 0 < β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂)
    (hF_lo : (1 + v01B * v12B * β₁) / 4 < F_req)
    (hF_hi : F_req < generalE2EFidelity (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (gaussianDecay γ₀) (gaussianDecay γ₁) (gaussianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0) :
    let fid := fun δ₁L δ₁R ↦ ((bellStatePsiPlus *
      e2eState (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (gaussianDecay γ₀) (gaussianDecay γ₁) (gaussianDecay γ₂)
        v01B v12B w01B w12B β₁
        (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
        (τ₁₂ + δ₁R + T_swp + ℓ₁₂)).trace).re
    ∃ Wbar₀ Wbar₁ : ℝ, OptMHTSolution fid F_req (unitFidelityFeasibleSet fid F_req)
      (fun W : ℝ × ℝ ↦ unitMemoryRate q lam₀ lam₁ W.1 W.2 T₀ T₁ T_swp) Wbar₀ Wbar₁ := by
  obtain ⟨hcontL, hcontR, hantiL, hantiR, hlimL, hlimR⟩ := gaussian_dephasing_props
    hγ₀ hγ₁ hγ₂ hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂
  exact generalE2EFidelity_unitMemory_mht_optimal hq hlam₀ hlam₁ hT₀ hT₁ hT
    hcontL hcontR hantiL hantiR hF_hi
    (exists_nonneg_le_of_tendsto hlimL hF_lo) (exists_nonneg_le_of_tendsto hlimR hF_lo)

/-- End-to-end multiple-memory birth–death MHT optimality under Gaussian dephasing memory noise:
any target fidelity `(1 + v01B * v12B * β₁) / 4 < F_req < F_max` determines unique positive
thresholds `Wbar₀, Wbar₁` solving `Re Tr(ρ_{Ψ⁺} ρ₀₂) = F_req` that uniquely maximize
`bdpThroughput` over `multiFidelityFeasibleSet fid F_req`. -/
theorem generalOptMHT_gaussian_dephasing_multiMemory_optimal
    {γ₀ γ₁ γ₂ v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ F_req q : ℝ}
    {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    (hq : 0 < q) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (hlam₀0 : 0 < lam₀ 0) (hlam₁0 : 0 < lam₁ 0)
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k ∧ lam₀ k ≤ lam₀ 0)
    (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k ∧ lam₁ k ≤ lam₁ 0)
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hv01 : 0 < v01B) (hv12 : 0 < v12B) (hw01 : 0 < w01B) (hw12 : 0 < w12B) (hβ : 0 < β₁)
    (hℓ₀₁ : 0 ≤ ℓ₀₁) (hℓ₁₂ : 0 ≤ ℓ₁₂) (hT : 0 ≤ T_swp) (hτ₀₁ : 0 ≤ τ₀₁) (hτ₁₂ : 0 ≤ τ₁₂)
    (hF_lo : (1 + v01B * v12B * β₁) / 4 < F_req)
    (hF_hi : F_req < generalE2EFidelity (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (gaussianDecay γ₀) (gaussianDecay γ₁) (gaussianDecay γ₂)
      v01B v12B w01B w12B β₁ ℓ₀₁ ℓ₁₂ T_swp τ₀₁ τ₁₂ 0 0) :
    let fid := fun δ₁L δ₁R ↦ ((bellStatePsiPlus *
      e2eState (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (gaussianDecay γ₀) (gaussianDecay γ₁) (gaussianDecay γ₂)
        v01B v12B w01B w12B β₁
        (τ₀₁ + δ₁L + T_swp + ℓ₀₁) (τ₀₁ + δ₁L) (τ₁₂ + δ₁R)
        (τ₁₂ + δ₁R + T_swp + ℓ₁₂)).trace).re
    ∃ Wbar₀ Wbar₁ : ℝ, OptMHTSolution fid F_req (multiFidelityFeasibleSet fid F_req)
      (fun W : ℝ × ℝ ↦ bdpThroughput q K₀ K₁ lam₀ lam₁ W.1 W.2) Wbar₀ Wbar₁ := by
  obtain ⟨hcontL, hcontR, hantiL, hantiR, hlimL, hlimR⟩ := gaussian_dephasing_props
    hγ₀ hγ₁ hγ₂ hv01 hv12 hw01 hw12 hβ hℓ₀₁ hℓ₁₂ hT hτ₀₁ hτ₁₂
  exact generalE2EFidelity_multiMemory_mht_optimal hq hK₀ hK₁ hlam₀0 hlam₁0 hlam₀ hlam₁
    hcontL hcontR hantiL hantiR hF_hi
    (exists_nonneg_le_of_tendsto hlimL hF_lo) (exists_nonneg_le_of_tendsto hlimR hF_lo)

end ConcreteInstantiations

/-! ### 4. Intended-domain non-vacuity witness -/

section Witnesses

/-- Concrete physical witness under Gaussian dephasing (`γ = (5, 10, 10)`) on the asymmetric
`32 km / 18 km` path with `F_req = 22 / 25`: yields unique positive MHT bounds `Wbar₀, Wbar₁`
solving `Re Tr(ρ_{Ψ⁺} ρ₀₂) = 22 / 25` that uniquely maximize both the unit-memory swapping rate
`unitMemoryRate` and the multiplexed multiple-memory birth–death throughput `bdpThroughput` over
their respective `e2eState` fidelity-constrained feasible sets. -/
theorem exists_generalMemoryNoise_witness :
    let w01B : ℝ := Real.exp (-32 / 500)
    let w12B : ℝ := Real.exp (-18 / 500)
    let fid : ℝ → ℝ → ℝ := fun δ₁L δ₁R ↦ ((bellStatePsiPlus *
      e2eState (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (gaussianDecay 5) (gaussianDecay 10) (gaussianDecay 10)
        (97 / 100) (98 / 100) w01B w12B 1
        (17 / 100000 + δ₁L + 34 / 100000 + 17 / 100000) (17 / 100000 + δ₁L)
        (1 / 10000 + δ₁R) (1 / 10000 + δ₁R + 34 / 100000 + 1 / 10000)).trace).re
    ∃ Wbar₀ Wbar₁ : ℝ,
      OptMHTSolution fid (22 / 25) (unitFidelityFeasibleSet fid (22 / 25))
        (fun W : ℝ × ℝ ↦
          unitMemoryRate (1 / 2) 2 3 W.1 W.2 (1 / 1000) (1 / 1000) (34 / 100000))
        Wbar₀ Wbar₁ ∧
      OptMHTSolution fid (22 / 25) (multiFidelityFeasibleSet fid (22 / 25))
        (fun W : ℝ × ℝ ↦
          bdpThroughput (1 / 2) 3 2 (muxArrivalRate 3 2) (muxArrivalRate 2 3) W.1 W.2)
        Wbar₀ Wbar₁ := by
  intro w01B w12B fid
  have hF_lo : (1 + (97 / 100 : ℝ) * (98 / 100) * 1) / 4 < 22 / 25 := by norm_num
  have hF_hi : (22 / 25 : ℝ) < generalE2EFidelity (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (gaussianDecay 5) (gaussianDecay 10) (gaussianDecay 10)
      (97 / 100) (98 / 100) w01B w12B 1 (17 / 100000) (1 / 10000) (34 / 100000)
      (17 / 100000) (1 / 10000) 0 0 := by
    rw [generalE2EFidelity_def, e2eFidelityFormula_def, v02_def, v02B_def, w02_gaussian]
    have hprod : 2 * (w01B * w12B * Real.exp (-(5 ^ 2 * (17 / 100000 + 0 + 34 / 100000 +
          17 / 100000) ^ 2 + 10 ^ 2 * (1 / 10000 + 0 + 34 / 100000 + 1 / 10000) ^ 2 +
          10 ^ 2 * ((17 / 100000 + 0) ^ 2 + (1 / 10000 + 0) ^ 2)))) =
        2 * Real.exp (-(1 / 10 + 5 ^ 2 * (68 / 100000) ^ 2 + 10 ^ 2 * (54 / 100000) ^ 2 +
          10 ^ 2 * ((17 / 100000) ^ 2 + (1 / 10000) ^ 2))) := by
      dsimp only [w01B, w12B]
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; norm_num
    have hbound : (-(11 / 100 : ℝ)) ≤ -(1 / 10 + 5 ^ 2 * (68 / 100000) ^ 2 +
        10 ^ 2 * (54 / 100000) ^ 2 + 10 ^ 2 * ((17 / 100000) ^ 2 + (1 / 10000) ^ 2)) := by
      norm_num
    have hexp_ge : (89 / 100 : ℝ) ≤ Real.exp (-(1 / 10 + 5 ^ 2 * (68 / 100000) ^ 2 +
        10 ^ 2 * (54 / 100000) ^ 2 + 10 ^ 2 * ((17 / 100000) ^ 2 + (1 / 10000) ^ 2))) :=
      (by linarith [Real.add_one_le_exp (-(11 / 100 : ℝ))] :
          (89 / 100 : ℝ) ≤ Real.exp (-(11 / 100))).trans (Real.exp_le_exp.mpr hbound)
    have hprod' : (1 : ℝ) * 1 * (97 / 100 * (98 / 100) * 1 * 1 * 1) =
        97 / 100 * (98 / 100) := by ring
    rw [hprod', hprod]; nlinarith
  obtain ⟨Wbar₀, Wbar₁, hum⟩ :=
    generalOptMHT_gaussian_dephasing_unitMemory_optimal (q := 1 / 2) (lam₀ := 2) (lam₁ := 3)
      (T₀ := 1 / 1000) (T₁ := 1 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Real.exp_pos _) (Real.exp_pos _) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hF_lo hF_hi
  obtain ⟨Wbar₀', Wbar₁', hmm⟩ :=
    generalOptMHT_gaussian_dephasing_multiMemory_optimal (q := 1 / 2) (K₀ := 3) (K₁ := 2)
      (lam₀ := muxArrivalRate 3 2) (lam₁ := muxArrivalRate 2 3)
      (by norm_num) (by decide) (by decide)
      (muxArrivalRate_pos (by decide) (by norm_num))
      (muxArrivalRate_pos (by decide) (by norm_num))
      (fun k hk ↦ ⟨(muxArrivalRate_pos hk (by norm_num)).le,
        muxArrivalRate_le_zero 3 k (by norm_num)⟩)
      (fun k hk ↦ ⟨(muxArrivalRate_pos hk (by norm_num)).le,
        muxArrivalRate_le_zero 2 k (by norm_num)⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Real.exp_pos _) (Real.exp_pos _) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hF_lo hF_hi
  have h0eq : Wbar₀ = Wbar₀' := ((hum.2.2.1 Wbar₀').mp ((hmm.2.2.1 Wbar₀').mpr rfl)).symm
  have h1eq : Wbar₁ = Wbar₁' := ((hum.2.2.2.1 Wbar₁').mp ((hmm.2.2.2.1 Wbar₁').mpr rfl)).symm
  subst h0eq h1eq
  exact ⟨Wbar₀, Wbar₁, hum, hmm⟩

end Witnesses

end Papers.arxiv_2608_11429
