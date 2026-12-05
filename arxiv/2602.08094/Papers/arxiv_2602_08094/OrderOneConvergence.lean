module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08094.DecoupledConvergence

/-!
# Order-1 Global ODE Convergence of Decoupled α-Methods, A-search, and A-1

Global `O(h)` convergence theorems against exact Banach-space ODE flows `TauCeti.flowOfLipschitz`
from Section 4.1 (`main.tex:680–681`) and Section 4.4 (`main.tex:822–824`) of
*Energy-Controllable Time Integration for Elastodynamic Contact* (`arXiv:2602.08094v1`):

1. `decoupledSeq_orderOne_flowOfLipschitz_convergence` and
   `decoupled_orderOne_flowOfLipschitz_convergence`: global `O(h)` convergence for any `IsOrderOne`
   Butcher tableau `T` and adaptive bounded `αSeq ∈ [α_min, α_max]` under
   `h₀ * (T.weightNorm + T.rowSumNorm) * K ≤ θ < 1` (with zero Lipschitz condition on `αSeq`).
2. `aSearch_orderOne_flowOfLipschitz_convergence` and
   `a1_orderOne_flowOfLipschitz_convergence`: sharp A-search and A-1 global `O(h)` convergence
   under the tight implicit-Euler contraction bound `h₀ * K ≤ θ < 1`.
3. `aSearchVelStep_eq_decoupled_rkFlow`: identification of velocity-form `aSearchVelStep` with the
   `rkFlow` decoupled step on `hamiltonianVecField` via `legendreTransformMap`.

## Source correspondence

- `main.tex` (`arXiv:2602.08094v1`):
  - Section 4.1 (L680–681) & Section 4.4 (L822–824):
    `decoupledSeq_orderOne_flowOfLipschitz_convergence`,
    `decoupled_orderOne_flowOfLipschitz_convergence`,
    `aSearch_orderOne_flowOfLipschitz_convergence`,
    `a1_orderOne_flowOfLipschitz_convergence`, `aSearchVelStep_eq_decoupled_rkFlow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08094

open ButcherTableau NumericalAnalysis Filter
open scoped NNReal Topology

/-! ### 1. Global O(h) Convergence for Arbitrary Order-1 Decoupled Schemes, A-search, and A-1 -/

section OrderOneConvergence

/-- Global `O(h)` convergence against `TauCeti.flowOfLipschitz` for any `IsOrderOne` tableau `T`
with adaptive bounded `αSeq m u_m ∈ [α_min, α_max]` under `h₀ * (T.weightNorm + T.rowSumNorm) * K
≤ θ < 1`. Requires no Lipschitz regularity on `αSeq`. -/
theorem decoupledSeq_orderOne_flowOfLipschitz_convergence {s : ℕ}
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    (T : ButcherTableau s) {f : P × Q → P × Q} {K : NNReal} (hv : LipschitzWith K f)
    (αSeq : ℕ → P × Q → ℝ) {h₀ θ M₁ T_end h α_min α_max : ℝ} {n : ℕ} (u₀ x₀ : P × Q)
    (h1 : T.IsOrderOne) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh₀ : h₀ * (T.weightNorm + T.rowSumNorm) * K ≤ θ)
    (hM₁ : ∀ t ∈ Set.Icc 0 T_end, ‖f (TauCeti.flowOfLipschitz f hv t x₀)‖ ≤ M₁)
    (hα_mem : ∀ m < n,
      let hf_lip : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
      let Φ := rkFlow T hf_lip K.coe_nonneg hθ
      let ΦStar := rkFlow T.symmAdjoint hf_lip K.coe_nonneg hθ
      αSeq m (decoupledSeq Φ ΦStar αSeq h u₀ m) ∈ Set.Icc α_min α_max)
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T_end) :
    let hf_lip : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
    let Φ := rkFlow T hf_lip K.coe_nonneg hθ
    let ΦStar := rkFlow T.symmAdjoint hf_lip K.coe_nonneg hθ
    let Mα := max |α_min| |α_max|
    let Λ := T.weightNorm * K / (1 - θ)
    let Λd := (1 + 2 * Mα) * Λ
    let C := (T.weightNorm * T.rowSumNorm / (1 - θ) + 1) * K * M₁
    let CStar := (T.weightNorm * (T.weightNorm + T.rowSumNorm) / (1 - θ) + 1) * K * M₁
    let Cd := Mα * CStar + (1 + Mα) * C
    ‖decoupledSeq Φ ΦStar αSeq h u₀ n - TauCeti.flowOfLipschitz f hv (n * h) x₀‖ ≤
      Real.exp (Λd * (n * h)) * ‖u₀ - x₀‖ + Cd * h * gronwallEnvelope Λd (n * h) := by
  intro hf_lip Φ ΦStar Mα Λ Λd C CStar Cd
  have hh₀_nn : 0 ≤ h₀ := hh.1.le.trans hh.2
  have hwn : 0 ≤ T.weightNorm := T.weightNorm_nonneg
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hT_contr : h₀ * T.rowSumNorm * K ≤ θ := by
    have hle : T.rowSumNorm ≤ T.weightNorm + T.rowSumNorm := le_add_of_nonneg_left hwn
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hh₀_nn) hK).trans hh₀
  have hS_contr : h₀ * T.symmAdjoint.rowSumNorm * K ≤ θ := by
    have hle : T.symmAdjoint.rowSumNorm ≤ T.weightNorm + T.rowSumNorm := symmAdjoint_rowSumNorm_le T
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hh₀_nn) hK).trans hh₀
  have hΦ := hasLipschitzIncrement_rkFlow T hf_lip K.coe_nonneg hθ hT_contr
  have hΦStar := hasLipschitzIncrement_rkFlow T.symmAdjoint hf_lip K.coe_nonneg hθ hS_contr
  have hM₁_nn : 0 ≤ M₁ := by
    have h0T : (0 : ℝ) ∈ Set.Icc 0 T_end := ⟨le_rfl, le_trans (mul_nonneg (Nat.cast_nonneg n)
      hh.1.le) hnT⟩
    exact (norm_nonneg _).trans (hM₁ 0 h0T)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hΛ_nn : 0 ≤ Λ := div_nonneg (mul_nonneg hwn hK) h1θ.le
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (add_nonneg (div_nonneg
    (mul_nonneg hwn T.rowSumNorm_nonneg) h1θ.le) zero_le_one) hK) hM₁_nn
  have hMα_nn : 0 ≤ Mα := le_trans (abs_nonneg _) (le_max_left _ _)
  have hC_le_CStar : C ≤ CStar := by
    dsimp only [C, CStar]
    have h1θ_nn : 0 ≤ 1 - θ := h1θ.le
    have hle : T.rowSumNorm ≤ T.weightNorm + T.rowSumNorm := le_add_of_nonneg_left hwn
    gcongr
  have hΛd_eq : max Λ (Mα * Λ + (1 + Mα) * Λ) = Λd := by
    rw [max_eq_right (by nlinarith [hMα_nn, hΛ_nn])]
    dsimp only [Λd]; ring
  have hCd_eq : max C (Mα * CStar + (1 + Mα) * C) = Cd :=
    max_eq_right (by nlinarith [hMα_nn, hC_nn, hC_le_CStar])
  have hmain := decoupledSeq_sub_flowOfLipschitz_le_gronwallEnvelope (hv := hv) αSeq
    (C := C) (CStar := CStar) (p := 1) (n := n) u₀ x₀ hΦ hΦStar hΛ_nn
    (by simpa [symmAdjoint_weightNorm] using hΛ_nn) hC_nn hα_mem
    (fun τ hτ t ht ↦ ?_) (fun τ hτ t ht ↦ ?_) hh hnT
  · simp only [pow_one, symmAdjoint_weightNorm] at hmain
    rwa [hΛd_eq, hCd_eq] at hmain
  · have hτ_contr : τ * T.rowSumNorm * K ≤ θ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ.2 T.rowSumNorm_nonneg)
        hK).trans hT_contr
    refine norm_rkFlow_local_error_le_of_isOrderOne T hv hθ hτ.1.le hτ_contr h1 _ fun u hu ↦ ?_
    rw [← Flow.map_add]
    exact hM₁ (u + t) ⟨add_nonneg hu.1 ht.1, by linarith [hu.2, ht.2]⟩
  · have hτ_contr : τ * T.symmAdjoint.rowSumNorm * K ≤ θ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ.2
        T.symmAdjoint.rowSumNorm_nonneg) hK).trans hS_contr
    have hlocS := norm_rkFlow_local_error_le_of_isOrderOne T.symmAdjoint hv hθ hτ.1.le hτ_contr
      (symmAdjoint_isOrderOne h1) (TauCeti.flowOfLipschitz f hv t x₀) fun u hu ↦ by
        rw [← Flow.map_add]
        exact hM₁ (u + t) ⟨add_nonneg hu.1 ht.1, by linarith [hu.2, ht.2]⟩
    refine hlocS.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ hK) hM₁_nn) (pow_nonneg hτ.1.le 2))
    rw [symmAdjoint_weightNorm]
    have h1θ_nn : 0 ≤ 1 - θ := h1θ.le
    have hle : T.symmAdjoint.rowSumNorm ≤ T.weightNorm + T.rowSumNorm := symmAdjoint_rowSumNorm_le T
    gcongr

/-- Fixed-`α` global `O(h)` convergence against `TauCeti.flowOfLipschitz` for any `IsOrderOne`
tableau `T`. -/
theorem decoupled_orderOne_flowOfLipschitz_convergence {s : ℕ}
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    (T : ButcherTableau s) {f : P × Q → P × Q} {K : NNReal} (hv : LipschitzWith K f)
    (α : ℝ) {h₀ θ M₁ T_end h : ℝ} {n : ℕ} (u₀ x₀ : P × Q)
    (h1 : T.IsOrderOne) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh₀ : h₀ * (T.weightNorm + T.rowSumNorm) * K ≤ θ)
    (hM₁ : ∀ t ∈ Set.Icc 0 T_end, ‖f (TauCeti.flowOfLipschitz f hv t x₀)‖ ≤ M₁)
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T_end) :
    let hf_lip : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
    let Φ := rkFlow T hf_lip K.coe_nonneg hθ
    let ΦStar := rkFlow T.symmAdjoint hf_lip K.coe_nonneg hθ
    let Λ := T.weightNorm * K / (1 - θ)
    let Λd := (1 + 2 * |α|) * Λ
    let C := (T.weightNorm * T.rowSumNorm / (1 - θ) + 1) * K * M₁
    let CStar := (T.weightNorm * (T.weightNorm + T.rowSumNorm) / (1 - θ) + 1) * K * M₁
    let Cd := |α| * CStar + (1 + |α|) * C
    ‖(fun w ↦ decoupledStep α (Φ h w) (ΦStar h w))^[n] u₀ -
        TauCeti.flowOfLipschitz f hv (n * h) x₀‖ ≤
      Real.exp (Λd * (n * h)) * ‖u₀ - x₀‖ + Cd * h * gronwallEnvelope Λd (n * h) := by
  intro hf_lip Φ ΦStar Λ Λd C CStar Cd
  have hmain := decoupledSeq_orderOne_flowOfLipschitz_convergence T hv (fun _ _ ↦ α) u₀ x₀ h1 hθ
    hh₀ hM₁ (α_min := α) (α_max := α) (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hh hnT
  simpa only [decoupledSeq_const, max_self] using hmain

/-- Global `O(h)` convergence of **A-search** against `TauCeti.flowOfLipschitz` with adaptive
`αSeq m u_m ∈ [α_min, α_max]` under the sharp implicit-Euler contraction condition
`h₀ * K ≤ θ < 1` (since `forwardEulerTableau.rowSumNorm = 0`). -/
theorem aSearch_orderOne_flowOfLipschitz_convergence
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {f : P × Q → P × Q} {K : NNReal} (hv : LipschitzWith K f)
    (αSeq : ℕ → P × Q → ℝ) {h₀ θ M₁ T_end h α_min α_max : ℝ} {n : ℕ} (u₀ x₀ : P × Q)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh₀ : h₀ * K ≤ θ)
    (hM₁ : ∀ t ∈ Set.Icc 0 T_end, ‖f (TauCeti.flowOfLipschitz f hv t x₀)‖ ≤ M₁)
    (hα_mem : ∀ m < n,
      let hf_lip : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
      let Φ := rkFlow backwardEulerTableau hf_lip K.coe_nonneg hθ
      let ΦStar := rkFlow forwardEulerTableau hf_lip K.coe_nonneg hθ
      αSeq m (decoupledSeq Φ ΦStar αSeq h u₀ m) ∈ Set.Icc α_min α_max)
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T_end) :
    let hf_lip : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
    let Φ := rkFlow backwardEulerTableau hf_lip K.coe_nonneg hθ
    let ΦStar := rkFlow forwardEulerTableau hf_lip K.coe_nonneg hθ
    let Mα := max |α_min| |α_max|
    let Λ := (K : ℝ) / (1 - θ)
    let Λd := (1 + 2 * Mα) * Λ
    let C := (1 / (1 - θ) + 1) * K * M₁
    let CStar := (K : ℝ) * M₁
    let Cd := Mα * CStar + (1 + Mα) * C
    ‖decoupledSeq Φ ΦStar αSeq h u₀ n - TauCeti.flowOfLipschitz f hv (n * h) x₀‖ ≤
      Real.exp (Λd * (n * h)) * ‖u₀ - x₀‖ + Cd * h * gronwallEnvelope Λd (n * h) := by
  intro hf_lip Φ ΦStar Mα Λ Λd C CStar Cd
  have hB_contr : h₀ * backwardEulerTableau.rowSumNorm * K ≤ θ := by
    simpa [backwardEulerTableau_rowSumNorm] using hh₀
  have hF_contr : h₀ * forwardEulerTableau.rowSumNorm * K ≤ θ := by
    simpa [forwardEulerTableau_rowSumNorm] using hθ.1
  have hΦ := hasLipschitzIncrement_rkFlow backwardEulerTableau hf_lip K.coe_nonneg hθ hB_contr
  have hΦStar := hasLipschitzIncrement_rkFlow forwardEulerTableau hf_lip K.coe_nonneg hθ hF_contr
  rw [backwardEulerTableau_weightNorm, one_mul] at hΦ
  rw [forwardEulerTableau_weightNorm, one_mul] at hΦStar
  have hM₁_nn : 0 ≤ M₁ := by
    have h0T : (0 : ℝ) ∈ Set.Icc 0 T_end := ⟨le_rfl, le_trans (mul_nonneg (Nat.cast_nonneg n)
      hh.1.le) hnT⟩
    exact (norm_nonneg _).trans (hM₁ 0 h0T)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hΛ_nn : 0 ≤ Λ := div_nonneg K.coe_nonneg h1θ.le
  have hC_nn : 0 ≤ C :=
    mul_nonneg (mul_nonneg (add_nonneg (div_nonneg zero_le_one h1θ.le) zero_le_one) K.coe_nonneg)
      hM₁_nn
  have hCStar_nn : 0 ≤ CStar := mul_nonneg K.coe_nonneg hM₁_nn
  have hMα_nn : 0 ≤ Mα := le_trans (abs_nonneg _) (le_max_left _ _)
  have hΛd_eq : max Λ (Mα * Λ + (1 + Mα) * Λ) = Λd := by
    rw [max_eq_right (by nlinarith [hMα_nn, hΛ_nn])]
    dsimp only [Λd]; ring
  have hCd_eq : max C (Mα * CStar + (1 + Mα) * C) = Cd :=
    max_eq_right (by nlinarith [hMα_nn, hC_nn, hCStar_nn])
  have hmain := decoupledSeq_sub_flowOfLipschitz_le_gronwallEnvelope (hv := hv) αSeq
    (C := C) (CStar := CStar) (p := 1) (n := n) u₀ x₀ hΦ hΦStar hΛ_nn hΛ_nn hC_nn hα_mem
    (fun τ hτ t ht ↦ ?_) (fun τ hτ t ht ↦ ?_) hh hnT
  · simp only [pow_one] at hmain
    rwa [hΛd_eq, hCd_eq] at hmain
  · have hτ_contr : τ * backwardEulerTableau.rowSumNorm * K ≤ θ := by
      rw [backwardEulerTableau_rowSumNorm, mul_one]
      exact (mul_le_mul_of_nonneg_right hτ.2 K.coe_nonneg).trans hh₀
    have hloc := norm_rkFlow_local_error_le_of_isOrderOne backwardEulerTableau hv hθ hτ.1.le
      hτ_contr backwardEulerTableau_isOrderOne (TauCeti.flowOfLipschitz f hv t x₀) fun u hu ↦ by
        rw [← Flow.map_add]
        exact hM₁ (u + t) ⟨add_nonneg hu.1 ht.1, by linarith [hu.2, ht.2]⟩
    simpa [backwardEulerTableau_weightNorm, backwardEulerTableau_rowSumNorm, C] using hloc
  · have hτ_contr : τ * forwardEulerTableau.rowSumNorm * K ≤ θ := by
      simpa [forwardEulerTableau_rowSumNorm] using hθ.1
    have hloc := norm_rkFlow_local_error_le_of_isOrderOne forwardEulerTableau hv hθ hτ.1.le
      hτ_contr forwardEulerTableau_isOrderOne (TauCeti.flowOfLipschitz f hv t x₀) fun u hu ↦ by
        rw [← Flow.map_add]
        exact hM₁ (u + t) ⟨add_nonneg hu.1 ht.1, by linarith [hu.2, ht.2]⟩
    simpa [forwardEulerTableau_weightNorm, forwardEulerTableau_rowSumNorm, CStar] using hloc

/-- Global `O(h)` convergence of **A-1** (`α = 1`) against `TauCeti.flowOfLipschitz`. -/
theorem a1_orderOne_flowOfLipschitz_convergence
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {f : P × Q → P × Q} {K : NNReal} (hv : LipschitzWith K f)
    {h₀ θ M₁ T_end h : ℝ} {n : ℕ} (u₀ x₀ : P × Q)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh₀ : h₀ * K ≤ θ)
    (hM₁ : ∀ t ∈ Set.Icc 0 T_end, ‖f (TauCeti.flowOfLipschitz f hv t x₀)‖ ≤ M₁)
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T_end) :
    let hf_lip : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
    let Φ := rkFlow backwardEulerTableau hf_lip K.coe_nonneg hθ
    let ΦStar := rkFlow forwardEulerTableau hf_lip K.coe_nonneg hθ
    let Λd := 3 * ((K : ℝ) / (1 - θ))
    let Cd := (K : ℝ) * M₁ + 2 * ((1 / (1 - θ) + 1) * K * M₁)
    ‖(fun w ↦ decoupledStep 1 (Φ h w) (ΦStar h w))^[n] u₀ -
        TauCeti.flowOfLipschitz f hv (n * h) x₀‖ ≤
      Real.exp (Λd * (n * h)) * ‖u₀ - x₀‖ + Cd * h * gronwallEnvelope Λd (n * h) := by
  intro hf_lip Φ ΦStar Λd Cd
  have hmain := aSearch_orderOne_flowOfLipschitz_convergence hv (fun _ _ ↦ 1) u₀ x₀ hθ hh₀ hM₁
    (α_min := 1) (α_max := 1) (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hh hnT
  dsimp only at hmain
  have hΛd_eq : (1 + 2 * max |(1 : ℝ)| |(1 : ℝ)|) * ((K : ℝ) / (1 - θ)) = Λd := by
    rw [max_self, abs_one]; dsimp only [Λd]; ring
  have hCd_eq : max |(1 : ℝ)| |(1 : ℝ)| * ((K : ℝ) * M₁) +
      (1 + max |(1 : ℝ)| |(1 : ℝ)|) * ((1 / (1 - θ) + 1) * (K : ℝ) * M₁) = Cd := by
    rw [max_self, abs_one]; dsimp only [Cd]; ring
  rw [decoupledSeq_const, hΛd_eq, hCd_eq] at hmain
  exact hmain

/-- Under the contraction bound `|h| * L ≤ θ < 1`, any velocity-form implicit Euler solution
`x₁ = x₀ + h • (v₀ - h • Minv (gradP x₁))` agrees under `legendreTransformMap M` with
`decoupledStep α` applied to `rkFlow backwardEulerTableau` and `rkFlow forwardEulerTableau` on
`hamiltonianVecField Minv gradP`. -/
theorem aSearchVelStep_eq_decoupled_rkFlow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (M Minv : E →L[ℝ] E) (gradP : E → E)
    (hMinvM : ∀ u : E, Minv (M u) = u) (hMMinv : ∀ u : E, M (Minv u) = u)
    {L θ : ℝ}
    (hf : ∀ u v : E × E,
      ‖hamiltonianVecField Minv gradP u - hamiltonianVecField Minv gradP v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) {h : ℝ} (hh : |h| * L ≤ θ)
    (α : ℝ) (x₀ v₀ x₁ : E) (hx₁ : x₁ = x₀ + h • (v₀ - h • Minv (gradP x₁))) :
    legendreTransformMap M (aSearchVelStep Minv gradP h α x₀ v₀ x₁) =
      decoupledStep α
        (rkFlow backwardEulerTableau hf hL hθ h (legendreTransformMap M (x₀, v₀)))
        (rkFlow forwardEulerTableau hf hL hθ h (legendreTransformMap M (x₀, v₀))) := by
  set F := hamiltonianVecField Minv gradP
  set z₀ := legendreTransformMap M (x₀, v₀)
  set z₁ := legendreTransformMap M (x₁, v₀ - h • Minv (gradP x₁))
  have hcontr : |h| * backwardEulerTableau.rowSumNorm * L ≤ θ := by
    simpa [backwardEulerTableau_rowSumNorm] using hh
  have hstage : backwardEulerTableau.IsStageSolution F h z₀ (fun _ ↦ z₁) := by
    rw [isStageSolution_iff_forall]
    intro i
    rw [Fin.sum_univ_one, backwardEulerTableau_matrix_apply, one_smul]
    ext
    · simp only [z₀, z₁, F, legendreTransformMap_apply, Prod.fst_add, Prod.smul_fst,
        hamiltonianVecField_apply, hMinvM]
      exact hx₁.symm
    · simp only [z₀, z₁, F, legendreTransformMap_apply, Prod.snd_add, Prod.smul_snd,
        hamiltonianVecField_apply, map_sub, map_smul, hMMinv]
      module
  have hstages_eq : backwardEulerTableau.stages hf hL hθ hcontr z₀ = fun _ ↦ z₁ :=
    (backwardEulerTableau.eq_stages_of_isStageSolution hf hL hθ hcontr hstage).symm
  have hbe_out : rkFlow backwardEulerTableau hf hL hθ h z₀ =
      backwardEulerTableau.stageOut F h z₀ (fun _ ↦ z₁) := by
    rw [rkFlow_of_le backwardEulerTableau hf hL hθ hcontr, rkStep_apply, hstages_eq, stageOut_apply]
  have hfe : rkFlow forwardEulerTableau hf hL hθ h z₀ =
      forwardEulerTableau.stageOut F h z₀ (fun _ ↦ z₀) := by
    simp only [rkFlow_forwardEuler, stageOut_apply, Fin.sum_univ_one,
      forwardEulerTableau_weights_apply, one_smul, F]
  rw [hbe_out, hfe]
  exact aSearchVelStep_eq_decoupledStep M Minv gradP hMinvM hMMinv h α x₀ v₀ x₁ hx₁

end OrderOneConvergence

end Papers.arxiv_2602_08094
