module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Burke, Ciaran McGoldrick, "Quantum
   Search without Global Diffusion", arXiv:2604.15435, https://arxiv.org/abs/2604.15435.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15435.SpectralCollapse
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Search without Global Diffusion — Exact Stage Dynamics & Sequential Protocol

Exact closed-form stage success probability, optimal-iteration lower bounds, 1-qubit obstruction,
penultimate-iterate ceiling monotonicity, and the oracle-restriction theorem for the sequential
multi-stage measurement-and-reinitialisation protocol of `arXiv:2604.15435`
(`main.tex:79,94,96,127,187,189,203,205,211,215`).

## Main definitions

- `optimalStageIters`: canonical optimal iteration count `⌊π / (4 γ)⌋₊`.
- `snocProd`, `qubitStatePerp`: bipartite tensor embedding across the outermost reduced qubit.
- `snocRegState`: bipartite tensor embedding across the outermost register of `RegSpace ι`.
- `prefixSuccessProb`, `overallSuccessProb`: truncated and full product success probabilities of
  the sequential multi-stage protocol (`main.tex:127,205`).

## Main results

- `stage_success_prob_eq`: exact stage target probability on `RegSpace ι` for any number of
  registers `m = k + 1 ≥ 1`, any `RegisterSetup x ψ` with `θ_i ∈ (0, π / 4)`, any intermediate
  schedule `ts` with `γ_k > 0`, and any iteration count `t`.
- `stageProbFormula_optimal_ge_cos_sq`, `stage_success_prob_optimal_ge_cos_sq`: unconditional
  lower bound `≥ cos² θ_{m-1} = 1 - sin² θ_{m-1}` at `t = ⌊π / (4 γ_k)⌋₊`.
- `stageProbFormula_le_ceiling`, `stageProbFormula_ceiling_strictMono`: stage probability ceiling
  and strict monotonicity in `γ` (penultimate-iterate ceiling boost, `main.tex:205`).
- `stageProbFormula_pi_div_four`: exact 1-qubit obstruction (`θ = π / 4` yields constant `1 / 2`,
  `main.tex:96,215`).
- `phaseOracle_snocRegState_target`, `stageIterate_pow_snocRegState_target`: oracle restriction and
  exact reduction of the sequential protocol from `m` registers to `m - 1` registers after
  measuring the outermost register in its target state (`main.tex:94,203`).
- `prefixSuccessProb`, `overallSuccessProb`, `prefixSuccessProb_full`: prefix and overall sequential
  success probabilities (`main.tex:127,205`).
-/

public section

namespace Papers.arxiv_2604_15435

open scoped ComplexOrder InnerProductSpace

/-! ### Analytic properties of `stageProbFormula` -/

private theorem linearIsometryEquiv_mul_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U V : E ≃ₗᵢ[ℂ] E) (v : E) :
    (U * V) v = U (V v) := rfl

section StageFormula

/-- Canonical optimal iteration count `⌊π / (4 γ)⌋₊` for a stage with effective angle `γ`. -/
public noncomputable def optimalStageIters (γ : ℝ) : ℕ :=
  Nat.floor (Real.pi / (4 * γ))

/-- Definitional expansion of `optimalStageIters`. -/
public theorem optimalStageIters_eq (γ : ℝ) :
    optimalStageIters γ = Nat.floor (Real.pi / (4 * γ)) := by rfl

/-- At `t = 0`, `stageProbFormula γ α 0` equals the initial target probability `sin² α`. -/
public theorem stageProbFormula_zero {γ α : ℝ} (hcos : Real.cos (2 * γ) ≠ 0) :
    stageProbFormula γ α 0 = Real.sin α ^ 2 := by
  rw [stageProbFormula_eq]
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one, div_mul_cancel₀ _ hcos]
  have hcos2 : Real.cos (2 * α) = Real.cos α ^ 2 - Real.sin α ^ 2 := Real.cos_two_mul' α
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  linarith

/-- **1-Qubit Obstruction** (`main.tex:96,215`): when a single-qubit register has uniform local
overlap `sin θ = 1 / √2` (`θ = π / 4`), `cos(2 θ) = 0` and the stage probability is identically
`1 / 2` for every effective angle `γ` and every iteration count `t` (zero amplification). -/
public theorem stageProbFormula_pi_div_four (γ : ℝ) (t : ℕ) :
    stageProbFormula γ (Real.pi / 4) t = 1 / 2 := by
  rw [stageProbFormula_eq]
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h2, Real.cos_pi_div_two, zero_div, zero_mul, sub_zero]

/-- Universal upper ceiling of `stageProbFormula γ α t` for `γ, α ∈ (0, π / 4)`:
`stageProbFormula γ α t ≤ (1 + cos(2 α) / cos(2 γ)) / 2`. -/
public theorem stageProbFormula_le_ceiling {γ α : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4))
    (hα : α ∈ Set.Ioo 0 (Real.pi / 4)) (t : ℕ) :
    stageProbFormula γ α t ≤ (1 + Real.cos (2 * α) / Real.cos (2 * γ)) / 2 := by
  rw [stageProbFormula_eq]
  have hcos_γ : 0 < Real.cos (2 * γ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hγ.1, Real.pi_pos], by linarith [hγ.2]⟩
  have hcos_α : 0 < Real.cos (2 * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
  have hratio : 0 < Real.cos (2 * α) / Real.cos (2 * γ) := div_pos hcos_α hcos_γ
  have hneg1 : -1 ≤ Real.cos (2 * (2 * (t : ℝ) + 1) * γ) := Real.neg_one_le_cos _
  nlinarith

/-- The upper ceiling `(1 + cos(2 α) / cos(2 γ)) / 2` is strictly increasing in `γ ∈ (0, π / 4)`
(`main.tex:205`: increasing the penultimate stage's amplification raises `γ` and hence increases
the maximum attainable probability of the outermost stage). -/
public theorem stageProbFormula_ceiling_strictMono {α γ₁ γ₂ : ℝ}
    (hα : α ∈ Set.Ioo 0 (Real.pi / 4))
    (hγ₁ : γ₁ ∈ Set.Ioo 0 (Real.pi / 4)) (hγ₂ : γ₂ ∈ Set.Ioo 0 (Real.pi / 4))
    (hlt : γ₁ < γ₂) :
    (1 + Real.cos (2 * α) / Real.cos (2 * γ₁)) / 2 <
      (1 + Real.cos (2 * α) / Real.cos (2 * γ₂)) / 2 := by
  have hcos_α : 0 < Real.cos (2 * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
  have hcos₁ : 0 < Real.cos (2 * γ₁) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hγ₁.1, Real.pi_pos], by linarith [hγ₁.2]⟩
  have hcos₂ : 0 < Real.cos (2 * γ₂) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hγ₂.1, Real.pi_pos], by linarith [hγ₂.2]⟩
  have hcos_lt : Real.cos (2 * γ₂) < Real.cos (2 * γ₁) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hγ₁.1]) (by linarith [hγ₂.2, Real.pi_pos])
      (by linarith)
  have hdiv : Real.cos (2 * α) / Real.cos (2 * γ₁) < Real.cos (2 * α) / Real.cos (2 * γ₂) :=
    div_lt_div_of_pos_left hcos_α hcos₂ hcos_lt
  linarith

/-- **Unconditional Optimal-Iteration Stage Lower Bound**:
At `t* = optimalStageIters γ = ⌊π / (4 γ)⌋₊`, for all `γ ∈ (0, π / 4)` and `α ∈ (0, π / 4)`,
`stageProbFormula γ α t* ≥ cos² α = 1 - sin² α`. -/
public theorem stageProbFormula_optimal_ge_cos_sq {γ α : ℝ}
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (hα : α ∈ Set.Ioo 0 (Real.pi / 4)) :
    Real.cos α ^ 2 ≤ stageProbFormula γ α (optimalStageIters γ) := by
  rw [stageProbFormula_eq, optimalStageIters]
  have h4γ : 0 < 4 * γ := by linarith [hγ.1]
  have hq_nonneg : 0 ≤ Real.pi / (4 * γ) := div_nonneg Real.pi_pos.le h4γ.le
  have hfl_le : (Nat.floor (Real.pi / (4 * γ)) : ℝ) ≤ Real.pi / (4 * γ) :=
    Nat.floor_le hq_nonneg
  have hfl_gt : Real.pi / (4 * γ) < (Nat.floor (Real.pi / (4 * γ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h4t_le : 4 * (Nat.floor (Real.pi / (4 * γ)) : ℝ) * γ ≤ Real.pi := by
    have h1 := (le_div_iff₀ h4γ).mp hfl_le
    linarith
  have h4t_gt : Real.pi < 4 * ((Nat.floor (Real.pi / (4 * γ)) : ℝ) + 1) * γ := by
    have h1 := (div_lt_iff₀ h4γ).mp hfl_gt
    linarith
  let φ : ℝ := 2 * (2 * (Nat.floor (Real.pi / (4 * γ)) : ℝ) + 1) * γ - Real.pi
  have hφ_le : φ ≤ 2 * γ := by dsimp only [φ]; linarith
  have hφ_ge : -(2 * γ) ≤ φ := by dsimp only [φ]; linarith
  have hφ_abs : |φ| ≤ 2 * γ := abs_le.mpr ⟨hφ_ge, hφ_le⟩
  have hcos_φ : Real.cos (2 * γ) ≤ Real.cos φ := by
    rw [← Real.cos_abs φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith [hγ.2, Real.pi_pos]) hφ_abs
  have hcos_arg : Real.cos (2 * (2 * (Nat.floor (Real.pi / (4 * γ)) : ℝ) + 1) * γ) =
      -Real.cos φ := by
    have harg : 2 * (2 * (Nat.floor (Real.pi / (4 * γ)) : ℝ) + 1) * γ = φ + Real.pi := by
      dsimp only [φ]; ring
    rw [harg, Real.cos_add_pi]
  have hcos_γ : 0 < Real.cos (2 * γ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hγ.1, Real.pi_pos], by linarith [hγ.2]⟩
  have hcos_α : 0 < Real.cos (2 * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
  have hratio : 0 < Real.cos (2 * α) / Real.cos (2 * γ) := div_pos hcos_α hcos_γ
  have hprod : Real.cos (2 * α) ≤
      (Real.cos (2 * α) / Real.cos (2 * γ)) * Real.cos φ := by
    calc Real.cos (2 * α)
        = (Real.cos (2 * α) / Real.cos (2 * γ)) * Real.cos (2 * γ) :=
          (div_mul_cancel₀ _ hcos_γ.ne').symm
      _ ≤ (Real.cos (2 * α) / Real.cos (2 * γ)) * Real.cos φ :=
          mul_le_mul_of_nonneg_left hcos_φ hratio.le
  have hcos2α : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := Real.cos_two_mul α
  rw [hcos_arg]
  linarith

end StageFormula

/-! ### Abstract Euler decomposition for a product of two involutions -/

section AbstractEuler

/-- For any two involutions `W, S` (`W² = S² = 1`) whose cosine operator
`C = (W S + S W) / 2` satisfies `C² = cos²(2 γ) • 1` with `γ ∈ (0, π / 4)`, the normalized
operators `σ = (cos 2 γ)⁻¹ • C` and `J = (sin 2 γ)⁻¹ • ((S W - W S) / 2)` satisfy `σ² = 1`,
`J² = -1`, `σ J = J σ`, and the Euler power formula
`(S W)^t = ((cos 2 t γ) • 1 + (sin 2 t γ) • (σ J)) * σ^t`. -/
private theorem stage_euler_decomp {E : Type*} [AddCommGroup E] [Module ℂ E]
    {W S : Module.End ℂ E} (hW : W * W = 1) (hS : S * S = 1)
    {γ : ℝ} (hcos_ne : (Real.cos (2 * γ) : ℂ) ≠ 0) (hsin_ne : (Real.sin (2 * γ) : ℂ) ≠ 0)
    (hC_sq : (((1 / 2 : ℂ)) • (W * S + S * W)) * (((1 / 2 : ℂ)) • (W * S + S * W)) =
      ((Real.cos (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ E)) (t : ℕ) :
    let C : Module.End ℂ E := ((1 / 2 : ℂ)) • (W * S + S * W)
    let D : Module.End ℂ E := ((1 / 2 : ℂ)) • (S * W - W * S)
    let σ : Module.End ℂ E := ((Real.cos (2 * γ) : ℂ)⁻¹) • C
    let J : Module.End ℂ E := ((Real.sin (2 * γ) : ℂ)⁻¹) • D
    σ * σ = 1 ∧ σ * J = J * σ ∧
      (S * W) ^ t =
        ((Real.cos (2 * (t : ℝ) * γ) : ℂ) • (1 : Module.End ℂ E) +
          (Real.sin (2 * (t : ℝ) * γ) : ℂ) • (σ * J)) * σ ^ t := by
  intro C D σ J
  let G : Module.End ℂ E := S * W
  let Ginv : Module.End ℂ E := W * S
  have hGGinv : G * Ginv = 1 := by
    dsimp only [G, Ginv]
    calc S * W * (W * S) = S * (W * W) * S := by simp only [mul_assoc]
      _ = S * S := by rw [hW, mul_one]
      _ = 1 := hS
  have hGinvG : Ginv * G = 1 := by
    dsimp only [G, Ginv]
    calc W * S * (S * W) = W * (S * S) * W := by simp only [mul_assoc]
      _ = W * W := by rw [hS, mul_one]
      _ = 1 := hW
  have hCD_comm : C * D = D * C := by
    change ((1 / 2 : ℂ) • (Ginv + G)) * ((1 / 2 : ℂ) • (G - Ginv)) =
      ((1 / 2 : ℂ) • (G - Ginv)) * ((1 / 2 : ℂ) • (Ginv + G))
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    simp only [add_mul, mul_add, sub_mul, mul_sub, hGGinv, hGinvG]
    abel
  have hC2_sub_D2 : C * C - D * D = 1 := by
    change ((1 / 2 : ℂ) • (Ginv + G)) * ((1 / 2 : ℂ) • (Ginv + G)) -
      ((1 / 2 : ℂ) • (G - Ginv)) * ((1 / 2 : ℂ) • (G - Ginv)) = 1
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← smul_sub]
    have h4 : (Ginv + G) * (Ginv + G) - (G - Ginv) * (G - Ginv) =
        (4 : ℂ) • (1 : Module.End ℂ E) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, hGGinv, hGinvG]
      have h14 : (4 : ℂ) • (1 : Module.End ℂ E) = (1 + 1) + (1 + 1) := by
        have h : (4 : ℂ) = 1 + 1 + (1 + 1) := by norm_num
        rw [h, add_smul, add_smul, one_smul]
      rw [h14]
      abel
    rw [h4, smul_smul]
    norm_num
  have hD_sq : D * D = -(((Real.sin (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ E)) := by
    have h1 : D * D = C * C - 1 := by
      have := congrArg (fun X : Module.End ℂ E ↦ X + D * D - 1) hC2_sub_D2
      simpa [sub_add_cancel] using this.symm
    rw [h1, hC_sq]
    have hsc : (Real.sin (2 * γ) : ℂ) ^ 2 + (Real.cos (2 * γ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (2 * γ)
    calc ((Real.cos (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ E) - 1
        = ((Real.cos (2 * γ) ^ 2 : ℂ) - 1) • (1 : Module.End ℂ E) := by rw [sub_smul, one_smul]
      _ = (-((Real.sin (2 * γ) : ℂ) ^ 2)) • (1 : Module.End ℂ E) := by
          congr 1; linear_combination hsc
      _ = -(((Real.sin (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ E)) := neg_smul _ _
  have hσ_sq : σ * σ = 1 := by
    dsimp only [σ]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hC_sq, smul_smul]
    have h1 : (Real.cos (2 * γ) : ℂ)⁻¹ * (Real.cos (2 * γ) : ℂ)⁻¹ *
        (Real.cos (2 * γ) : ℂ) ^ 2 = 1 := by field_simp [hcos_ne]
    rw [h1, one_smul]
  have hJ_sq : J * J = -1 := by
    dsimp only [J]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hD_sq, smul_neg, smul_smul]
    have h1 : (Real.sin (2 * γ) : ℂ)⁻¹ * (Real.sin (2 * γ) : ℂ)⁻¹ *
        (Real.sin (2 * γ) : ℂ) ^ 2 = 1 := by field_simp [hsin_ne]
    rw [h1, one_smul]
  have hσJ_comm : σ * J = J * σ := by
    have h1 : σ * J = ((Real.cos (2 * γ) : ℂ)⁻¹ * (Real.sin (2 * γ) : ℂ)⁻¹) • (C * D) := by
      dsimp only [σ, J]; rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have h2 : J * σ = ((Real.sin (2 * γ) : ℂ)⁻¹ * (Real.cos (2 * γ) : ℂ)⁻¹) • (D * C) := by
      dsimp only [σ, J]; rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [h1, h2, mul_comm, hCD_comm]
  have hG_decomp : G = (Real.cos (2 * γ) : ℂ) • σ + (Real.sin (2 * γ) : ℂ) • J := by
    have h1 : (Real.cos (2 * γ) : ℂ) • σ = C := by
      dsimp only [σ]; rw [smul_smul, mul_inv_cancel₀ hcos_ne, one_smul]
    have h2 : (Real.sin (2 * γ) : ℂ) • J = D := by
      dsimp only [J]; rw [smul_smul, mul_inv_cancel₀ hsin_ne, one_smul]
    rw [h1, h2]
    change G = ((1 / 2 : ℂ) • (Ginv + G)) + ((1 / 2 : ℂ) • (G - Ginv))
    rw [← smul_add]
    have h2G : (Ginv + G) + (G - Ginv) = (2 : ℂ) • G := by rw [two_smul]; abel
    rw [h2G, smul_smul]
    norm_num
  have hcomm_pow : σ ^ t * ((Real.cos (2 * (t : ℝ) * γ) : ℂ) • (1 : Module.End ℂ E) +
      (Real.sin (2 * (t : ℝ) * γ) : ℂ) • (σ * J)) =
      ((Real.cos (2 * (t : ℝ) * γ) : ℂ) • (1 : Module.End ℂ E) +
        (Real.sin (2 * (t : ℝ) * γ) : ℂ) • (σ * J)) * σ ^ t := by
    have hσ_comm_pow : ∀ n : ℕ, σ ^ n * (σ * J) = (σ * J) * σ ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
          calc σ ^ (n + 1) * (σ * J) = σ * (σ ^ n * (σ * J)) := by rw [pow_succ', mul_assoc]
            _ = σ * ((σ * J) * σ ^ n) := by rw [ihn]
            _ = (σ * (σ * J)) * σ ^ n := (mul_assoc _ _ _).symm
            _ = (σ * (J * σ)) * σ ^ n := by rw [hσJ_comm]
            _ = ((σ * J) * σ) * σ ^ n := by rw [← mul_assoc σ J σ]
            _ = (σ * J) * σ ^ (n + 1) := by rw [mul_assoc, ← pow_succ']
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hσ_comm_pow]
  refine ⟨hσ_sq, hσJ_comm, ?_⟩
  change G ^ t = _
  rw [hG_decomp, euler_pow_of_comm_involution hσ_sq hJ_sq hσJ_comm γ t, hcomm_pow]

end AbstractEuler

/-! ### Bipartite reduced tensor states and exact reduced dynamics -/

section ReducedDynamics

/-- Orthogonal partner `cos α |true⟩ - sin α |false⟩` of `qubitState α` in `EuclideanSpace ℂ Bool`.
-/
public noncomputable def qubitStatePerp (α : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ if b then (Real.cos α : ℂ) else -(Real.sin α : ℂ)

@[simp]
public theorem qubitStatePerp_apply (α : ℝ) (b : Bool) :
    (qubitStatePerp α).ofLp b = if b then (Real.cos α : ℂ) else -(Real.sin α : ℂ) := by rfl

/-- Tensor product of an inner `(k + 1)`-qubit reduced vector `u` with an outermost qubit `q`
inside `EuclideanSpace ℂ (Fin (k + 2) → Bool)`. -/
public def snocProd {k : ℕ} (u : EuclideanSpace ℂ (Fin (k + 1) → Bool))
    (q : EuclideanSpace ℂ Bool) : EuclideanSpace ℂ (Fin (k + 2) → Bool) :=
  WithLp.toLp 2 fun b ↦ u.ofLp (Fin.init b) * q.ofLp (b (Fin.last (k + 1)))

@[simp]
public theorem snocProd_apply {k : ℕ} (u : EuclideanSpace ℂ (Fin (k + 1) → Bool))
    (q : EuclideanSpace ℂ Bool) (b : Fin (k + 2) → Bool) :
    (snocProd u q).ofLp b = u.ofLp (Fin.init b) * q.ofLp (b (Fin.last (k + 1))) := by rfl

@[simp]
public theorem lastSlice_snocProd {k : ℕ} (d : Bool)
    (u : EuclideanSpace ℂ (Fin (k + 1) → Bool)) (q : EuclideanSpace ℂ Bool) :
    lastSlice d (snocProd u q) = q.ofLp d • u := by
  ext b
  simp only [lastSlice_apply, snocProd_apply, Fin.init_snoc, Fin.snoc_last, PiLp.smul_apply,
    smul_eq_mul, mul_comm]

public theorem snocProd_add_left {k : ℕ} (u₁ u₂ : EuclideanSpace ℂ (Fin (k + 1) → Bool))
    (q : EuclideanSpace ℂ Bool) :
    snocProd (u₁ + u₂) q = snocProd u₁ q + snocProd u₂ q := by
  ext b; simp [add_mul]

public theorem snocProd_smul_left {k : ℕ} (c : ℂ) (u : EuclideanSpace ℂ (Fin (k + 1) → Bool))
    (q : EuclideanSpace ℂ Bool) :
    snocProd (c • u) q = c • snocProd u q := by
  ext b; simp [mul_assoc]

/-- The reduced initial state `reducedInitState θ` on `k + 2` qubits splits as
`snocProd (reducedInitState (θ ∘ Fin.castSucc)) (qubitState (θ (Fin.last (k + 1))))`. -/
public theorem reducedInitState_eq_snocProd {k : ℕ} (θ : Fin (k + 2) → ℝ) :
    reducedInitState θ =
      snocProd (reducedInitState (θ ∘ Fin.castSucc)) (qubitState (θ (Fin.last (k + 1)))) := by
  ext b
  rw [reducedInitState_apply, snocProd_apply, reducedInitState_apply, qubitState_apply,
    Fin.prod_univ_castSucc]
  rfl

/-- The norm of `reducedInitState θ` is `1`. -/
public theorem norm_reducedInitState {m : ℕ} (θ : Fin m → ℝ) :
    ‖reducedInitState θ‖ = 1 := by
  have hsq : ‖reducedInitState θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ b : Fin m → Bool,
        ‖(reducedInitState θ).ofLp b‖ ^ 2 =
          ∏ i : Fin m, if b i then Real.sin (θ i) ^ 2 else Real.cos (θ i) ^ 2 := by
      intro b
      rw [reducedInitState_apply, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases b i <;>
        simp only [↓reduceIte, Bool.false_eq_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    rw [← Fintype.prod_sum
      (fun (i : Fin m) (d : Bool) ↦ if d then Real.sin (θ i) ^ 2 else Real.cos (θ i) ^ 2)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    simp
  have hnn := norm_nonneg (reducedInitState θ)
  nlinarith

/-- Measurement probability that the outermost qubit `Fin.last (k + 1)` equals `true` is
`‖lastSlice true v‖²`. -/
public theorem measureProb_last_true_eq_norm_sq_lastSlice {k : ℕ}
    (v : EuclideanSpace ℂ (Fin (k + 2) → Bool)) :
    Cslib.Quantum.measureProb v
        (Finset.univ.filter fun b : Fin (k + 2) → Bool ↦ b (Fin.last (k + 1)) = true) =
      ‖lastSlice true v‖ ^ 2 := by
  rw [Cslib.Quantum.measureProb, EuclideanSpace.norm_sq_eq]
  let snocEq : ((Fin (k + 1) → Bool) × Bool) ≃ (Fin (k + 2) → Bool) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun b ↦ (Fin.init b, b (Fin.last (k + 1)))
      left_inv := fun ⟨b, d⟩ ↦ by simp
      right_inv := fun b ↦ Fin.snoc_init_self b }
  rw [Finset.sum_filter]
  calc ∑ b : Fin (k + 2) → Bool,
        (if b (Fin.last (k + 1)) = true then ‖v.ofLp b‖ ^ 2 else 0)
      = ∑ p : (Fin (k + 1) → Bool) × Bool,
          (if p.2 = true then ‖v.ofLp (Fin.snoc p.1 p.2)‖ ^ 2 else 0) :=
        (Fintype.sum_equiv snocEq
          (fun p : (Fin (k + 1) → Bool) × Bool ↦
            if p.2 = true then ‖v.ofLp (Fin.snoc p.1 p.2)‖ ^ 2 else 0)
          (fun b : Fin (k + 2) → Bool ↦
            if b (Fin.last (k + 1)) = true then ‖v.ofLp b‖ ^ 2 else 0)
          (fun p ↦ by simp [snocEq])).symm
    _ = ∑ b : Fin (k + 1) → Bool, ∑ d : Bool,
          (if d = true then ‖v.ofLp (Fin.snoc b d)‖ ^ 2 else 0) := Fintype.sum_prod_type _
    _ = ∑ b : Fin (k + 1) → Bool, ‖(lastSlice true v).ofLp b‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Fintype.sum_bool]
        simp [lastSlice_apply]

/-- Outermost diffuser `S_{k+1}` fixes `snocProd u (qubitState α)`. -/
private theorem reducedLocalDiffuser_last_snocProd_qubitState {k : ℕ} (θ : Fin (k + 2) → ℝ)
    (u : EuclideanSpace ℂ (Fin (k + 1) → Bool)) :
    reducedLocalDiffuser θ (Fin.last (k + 1))
        (snocProd u (qubitState (θ (Fin.last (k + 1))))) =
      snocProd u (qubitState (θ (Fin.last (k + 1)))) := by
  let α := θ (Fin.last (k + 1))
  have hS := lastSlice_reducedLocalDiffuser_last θ (snocProd u (qubitState α))
  have hcos2 : (Real.cos (2 * θ (Fin.last (k + 1))) : ℂ) =
      (Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2 := by
    dsimp only [α]; exact_mod_cast Real.cos_two_mul' α
  have hsin2 : (Real.sin (2 * θ (Fin.last (k + 1))) : ℂ) =
      2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) := by
    dsimp only [α]; exact_mod_cast Real.sin_two_mul α
  have hsc : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  have ht : lastSlice true (reducedLocalDiffuser θ (Fin.last (k + 1))
      (snocProd u (qubitState α))) = lastSlice true (snocProd u (qubitState α)) := by
    rw [hS.1, lastSlice_snocProd, lastSlice_snocProd]
    ext b
    simp only [qubitState_apply, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [hcos2, hsin2]
    linear_combination (Real.sin α : ℂ) * u.ofLp b * hsc
  have hf : lastSlice false (reducedLocalDiffuser θ (Fin.last (k + 1))
      (snocProd u (qubitState α))) = lastSlice false (snocProd u (qubitState α)) := by
    rw [hS.2, lastSlice_snocProd, lastSlice_snocProd]
    ext b
    simp only [qubitState_apply, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [hcos2, hsin2]
    linear_combination (Real.cos α : ℂ) * u.ofLp b * hsc
  ext b
  have hsnoc : Fin.snoc (Fin.init b) (b (Fin.last (k + 1))) = b := Fin.snoc_init_self b
  cases hb : b (Fin.last (k + 1))
  · have h := congrArg (fun w : EuclideanSpace ℂ (Fin (k + 1) → Bool) ↦ w.ofLp (Fin.init b)) hf
    simpa only [lastSlice_apply, ← hb, hsnoc] using h
  · have h := congrArg (fun w : EuclideanSpace ℂ (Fin (k + 1) → Bool) ↦ w.ofLp (Fin.init b)) ht
    simpa only [lastSlice_apply, ← hb, hsnoc] using h

/-- Outermost diffuser `S_{k+1}` negates `snocProd u (qubitStatePerp α)`. -/
private theorem reducedLocalDiffuser_last_snocProd_qubitStatePerp {k : ℕ} (θ : Fin (k + 2) → ℝ)
    (u : EuclideanSpace ℂ (Fin (k + 1) → Bool)) :
    reducedLocalDiffuser θ (Fin.last (k + 1))
        (snocProd u (qubitStatePerp (θ (Fin.last (k + 1))))) =
      -snocProd u (qubitStatePerp (θ (Fin.last (k + 1)))) := by
  let α := θ (Fin.last (k + 1))
  have hS := lastSlice_reducedLocalDiffuser_last θ (snocProd u (qubitStatePerp α))
  have hcos2 : (Real.cos (2 * θ (Fin.last (k + 1))) : ℂ) =
      (Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2 := by
    dsimp only [α]; exact_mod_cast Real.cos_two_mul' α
  have hsin2 : (Real.sin (2 * θ (Fin.last (k + 1))) : ℂ) =
      2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) := by
    dsimp only [α]; exact_mod_cast Real.sin_two_mul α
  have hsc : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  have ht : lastSlice true (reducedLocalDiffuser θ (Fin.last (k + 1))
      (snocProd u (qubitStatePerp α))) = lastSlice true (-snocProd u (qubitStatePerp α)) := by
    rw [hS.1, lastSlice_snocProd, lastSlice_snocProd]
    ext b
    simp only [lastSlice_apply, PiLp.neg_apply, snocProd_apply, Fin.init_snoc, Fin.snoc_last,
      qubitStatePerp_apply, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [hcos2, hsin2]
    linear_combination -(Real.cos α : ℂ) * u.ofLp b * hsc
  have hf : lastSlice false (reducedLocalDiffuser θ (Fin.last (k + 1))
      (snocProd u (qubitStatePerp α))) = lastSlice false (-snocProd u (qubitStatePerp α)) := by
    rw [hS.2, lastSlice_snocProd, lastSlice_snocProd]
    ext b
    simp only [lastSlice_apply, PiLp.neg_apply, snocProd_apply, Fin.init_snoc, Fin.snoc_last,
      qubitStatePerp_apply, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [hcos2, hsin2]
    linear_combination (Real.sin α : ℂ) * u.ofLp b * hsc
  ext b
  have hsnoc : Fin.snoc (Fin.init b) (b (Fin.last (k + 1))) = b := Fin.snoc_init_self b
  cases hb : b (Fin.last (k + 1))
  · have h := congrArg (fun w : EuclideanSpace ℂ (Fin (k + 1) → Bool) ↦ w.ofLp (Fin.init b)) hf
    simpa only [lastSlice_apply, ← hb, hsnoc] using h
  · have h := congrArg (fun w : EuclideanSpace ℂ (Fin (k + 1) → Bool) ↦ w.ofLp (Fin.init b)) ht
    simpa only [lastSlice_apply, ← hb, hsnoc] using h

/-- Action of a block operator `blockLastOp A B` on `snocProd u (qubitState α)`, decomposed in
the orthonormal basis `{qubitState α, qubitStatePerp α}` of the outermost qubit. -/
private theorem blockLastOp_snocProd_qubitState {k : ℕ}
    (A B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) (α : ℝ)
    (u : EuclideanSpace ℂ (Fin (k + 1) → Bool)) :
    let s : ℂ := (Real.sin α : ℂ)
    let c : ℂ := (Real.cos α : ℂ)
    let PA : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := ((1 / 2 : ℂ)) • (1 + A)
    let PB : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := ((1 / 2 : ℂ)) • (1 + B)
    let K1 : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := (s ^ 2) • PA + (c ^ 2) • PB
    blockLastOp A B (snocProd u (qubitState α)) =
      snocProd (((2 : ℂ) • K1 - 1) u) (qubitState α) +
        snocProd (((Real.sin (2 * α) : ℂ) • (PA - PB)) u) (qubitStatePerp α) := by
  intro s c PA PB K1
  have hsin2 : (Real.sin (2 * α) : ℂ) = 2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) := by
    exact_mod_cast Real.sin_two_mul α
  have hsc : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  have ht : lastSlice true (blockLastOp A B (snocProd u (qubitState α))) =
      lastSlice true (snocProd (((2 : ℂ) • K1 - 1) u) (qubitState α) +
        snocProd (((Real.sin (2 * α) : ℂ) • (PA - PB)) u) (qubitStatePerp α)) := by
    rw [lastSlice_blockLastOp_true, lastSlice_add, lastSlice_snocProd, lastSlice_snocProd,
      lastSlice_snocProd, map_smul]
    ext b
    dsimp only [K1, PA, PB, s, c]
    simp only [qubitState_apply, qubitStatePerp_apply, ↓reduceIte, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, hsin2]
    linear_combination -(Real.sin α : ℂ) * (A u).ofLp b * hsc - (Real.sin α : ℂ) * u.ofLp b * hsc
  have hf : lastSlice false (blockLastOp A B (snocProd u (qubitState α))) =
      lastSlice false (snocProd (((2 : ℂ) • K1 - 1) u) (qubitState α) +
        snocProd (((Real.sin (2 * α) : ℂ) • (PA - PB)) u) (qubitStatePerp α)) := by
    rw [lastSlice_blockLastOp_false, lastSlice_add, lastSlice_snocProd, lastSlice_snocProd,
      lastSlice_snocProd, map_smul]
    ext b
    dsimp only [K1, PA, PB, s, c]
    simp only [qubitState_apply, qubitStatePerp_apply, Bool.false_eq_true, ↓reduceIte,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsin2]
    linear_combination -(Real.cos α : ℂ) * (B u).ofLp b * hsc - (Real.cos α : ℂ) * u.ofLp b * hsc
  ext b
  have hsnoc : Fin.snoc (Fin.init b) (b (Fin.last (k + 1))) = b := Fin.snoc_init_self b
  cases hb : b (Fin.last (k + 1))
  · have h := congrArg (fun w : EuclideanSpace ℂ (Fin (k + 1) → Bool) ↦ w.ofLp (Fin.init b)) hf
    simpa only [lastSlice_apply, ← hb, hsnoc] using h
  · have h := congrArg (fun w : EuclideanSpace ℂ (Fin (k + 1) → Bool) ↦ w.ofLp (Fin.init b)) ht
    simpa only [lastSlice_apply, ← hb, hsnoc] using h

private theorem isSymmetric_of_involution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : E ≃ₗᵢ[ℂ] E) (hU : U.symm = U) :
    U.toLinearMap.IsSymmetric := by
  intro a b
  have hUb : U (U b) = b := by simpa [hU] using U.symm_apply_apply b
  change ⟪U a, b⟫_ℂ = ⟪a, U b⟫_ℂ
  calc ⟪U a, b⟫_ℂ = ⟪U a, U (U b)⟫_ℂ := by rw [hUb]
    _ = ⟪a, U b⟫_ℂ := U.inner_map_map a (U b)

private theorem isSymmetric_real_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : Module.End ℂ E} (hT : T.IsSymmetric) (r : ℝ) :
    ((r : ℂ) • T).IsSymmetric := by
  intro a b
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hT a b]

private theorem norm_of_isSymmetric_involution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : Module.End ℂ E} (hTs : T.IsSymmetric) (hT2 : T * T = 1)
    (u : E) : ‖T u‖ = ‖u‖ := by
  have hsqC : ((‖T u‖ : ℂ) ^ 2) = ((‖u‖ : ℂ) ^ 2) := by
    calc ((‖T u‖ : ℂ) ^ 2) = ⟪T u, T u⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (T u)).symm
      _ = ⟪u, T (T u)⟫_ℂ := hTs u (T u)
      _ = ⟪u, (T * T) u⟫_ℂ := rfl
      _ = ⟪u, u⟫_ℂ := by rw [hT2, one_apply_eq_self]
      _ = ((‖u‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  have hsq : ‖T u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast hsqC
  have h1 := norm_nonneg (T u)
  have h2 := norm_nonneg u
  nlinarith

/-- Exact single-register (`m = 1`) reduced dynamics:
`G_0^t |ψ⟩ = sin((2t+1)θ₀)|1⟩ + cos((2t+1)θ₀)|0⟩`. -/
public theorem reduced_stage_success_prob_one (θ : Fin 1 → ℝ) (ts : Fin 1 → ℕ) (t : ℕ) :
    Cslib.Quantum.measureProb
        (((reducedStageIterate θ ts 0 (Nat.lt_succ_self 0)) ^ t) (reducedInitState θ))
        (Finset.univ.filter fun b : Fin 1 → Bool ↦ b (Fin.last 0) = true) =
      Real.sin ((2 * (t : ℝ) + 1) * θ 0) ^ 2 := by
  let α := θ 0
  let G := reducedStageIterate θ ts 0 (Nat.lt_succ_self 0)
  have hne : (fun _ : Fin 1 ↦ true) ≠ fun _ ↦ false := fun h ↦ by
    have := congrFun h 0; cases this
  have hW : ∀ w : EuclideanSpace ℂ (Fin 1 → Bool),
      (reducedOracle 1 w).ofLp (fun _ ↦ true) = -w.ofLp (fun _ ↦ true) ∧
      (reducedOracle 1 w).ofLp (fun _ ↦ false) = w.ofLp (fun _ ↦ false) := by
    intro w
    have h1 : reducedOracle 1 (Cslib.Quantum.ket (fun _ : Fin 1 ↦ true)) =
        -Cslib.Quantum.ket (fun _ : Fin 1 ↦ true) := by
      rw [reducedOracle_ket]; simp
    have h0 : reducedOracle 1 (Cslib.Quantum.ket (fun _ : Fin 1 ↦ false)) =
        Cslib.Quantum.ket (fun _ : Fin 1 ↦ false) := by
      rw [reducedOracle_ket]; simp [hne.symm]
    have hw : w = w.ofLp (fun _ ↦ true) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ true) +
        w.ofLp (fun _ ↦ false) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ false) := by
      ext b
      have hb : b = (fun _ ↦ true) ∨ b = (fun _ ↦ false) := by
        cases h0b : b 0
        · right; funext i; fin_cases i; exact h0b
        · left; funext i; fin_cases i; exact h0b
      rcases hb with rfl | rfl <;> simp [Cslib.Quantum.ket_apply, hne, hne.symm]
    have hOw : reducedOracle 1 w =
        -w.ofLp (fun _ ↦ true) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ true) +
        w.ofLp (fun _ ↦ false) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ false) := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, h1, h0, smul_neg, neg_smul]
    rw [hOw]
    constructor
    · simp [Cslib.Quantum.ket_apply, hne]
    · simp [Cslib.Quantum.ket_apply, hne.symm]
  have hS : ∀ w : EuclideanSpace ℂ (Fin 1 → Bool),
      (reducedLocalDiffuser θ 0 w).ofLp (fun _ ↦ true) =
        -(Real.cos (2 * α) : ℂ) * w.ofLp (fun _ ↦ true) +
          (Real.sin (2 * α) : ℂ) * w.ofLp (fun _ ↦ false) ∧
      (reducedLocalDiffuser θ 0 w).ofLp (fun _ ↦ false) =
        (Real.sin (2 * α) : ℂ) * w.ofLp (fun _ ↦ true) +
          (Real.cos (2 * α) : ℂ) * w.ofLp (fun _ ↦ false) := by
    intro w
    have hupd : ∀ (c : Fin 1 → Bool) (d : Bool), Function.update c 0 d = fun _ ↦ d := by
      intro c d; funext i; fin_cases i; simp
    constructor
    · rw [reducedLocalDiffuser_apply_ofLp, (reflection_qubitState_apply α _).1]
      simp only [registerSlice_apply, hupd]
    · rw [reducedLocalDiffuser_apply_ofLp, (reflection_qubitState_apply α _).2]
      simp only [registerSlice_apply, hupd]
  have hstate : ∀ n : ℕ,
      ((G ^ n) (reducedInitState θ)).ofLp (fun _ ↦ true) =
        (Real.sin ((2 * (n : ℝ) + 1) * α) : ℂ) ∧
      ((G ^ n) (reducedInitState θ)).ofLp (fun _ ↦ false) =
        (Real.cos ((2 * (n : ℝ) + 1) * α) : ℂ) := by
    intro n
    induction n with
    | zero =>
        simp [reducedInitState_apply, α]
    | succ n ih =>
        rw [pow_succ', linearIsometryEquiv_mul_apply]
        have hGstep : ∀ v : EuclideanSpace ℂ (Fin 1 → Bool),
            G v = reducedLocalDiffuser θ 0 (reducedOracle 1 v) := fun v ↦ by
          dsimp only [G]
          rw [reducedStageIterate_eq, linearIsometryEquiv_mul_apply,
            reducedRecursiveReflection_zero]
          rfl
        rw [hGstep]
        constructor
        · rw [(hS _).1, (hW _).1, (hW _).2, ih.1, ih.2]
          have hadd : (2 * ((n + 1 : ℕ) : ℝ) + 1) * α = (2 * (n : ℝ) + 1) * α + 2 * α := by
            push_cast; ring
          rw [hadd, Real.sin_add]
          push_cast; ring
        · rw [(hS _).2, (hW _).1, (hW _).2, ih.1, ih.2]
          have hadd : (2 * ((n + 1 : ℕ) : ℝ) + 1) * α = (2 * (n : ℝ) + 1) * α + 2 * α := by
            push_cast; ring
          rw [hadd, Real.cos_add]
          push_cast; ring
  have hfilt : (Finset.univ.filter fun b : Fin 1 → Bool ↦ b (Fin.last 0) = true) =
      {fun _ : Fin 1 ↦ true} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.last_zero]
    constructor
    · intro hb; funext i; fin_cases i; exact hb
    · intro hb; rw [hb]
  rw [Cslib.Quantum.measureProb, hfilt, Finset.sum_singleton, (hstate t).1,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

private noncomputable def innerA {k : ℕ} (θ : Fin (k + 2) → ℝ) (ts : Fin (k + 2) → ℕ) :
    Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) :=
  let θ' := θ ∘ Fin.castSucc
  let ts' := ts ∘ Fin.castSucc
  let Wk := reducedRecursiveReflection θ' ts' k (Nat.lt_succ_self k)
  let Sk := reducedLocalDiffuser θ' (Fin.last k)
  let Uk := (Wk * Sk) ^ ts (Fin.castSucc (Fin.last k))
  (Uk * Sk * Uk.symm).toLinearMap

private noncomputable def innerB {k : ℕ} (θ : Fin (k + 2) → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) :=
  (reducedLocalDiffuser (θ ∘ Fin.castSucc) (Fin.last k)).toLinearMap

private noncomputable def innerSigmaOp {k : ℕ}
    (A B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) (α γ : ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) :=
  let PA : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := ((1 / 2 : ℂ)) • (1 + A)
  let PB : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := ((1 / 2 : ℂ)) • (1 + B)
  let K1 : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) :=
    ((Real.sin α : ℂ) ^ 2) • PA + ((Real.cos α : ℂ) ^ 2) • PB
  ((Real.cos (2 * γ) : ℂ)⁻¹) • ((2 : ℂ) • K1 - 1)

private noncomputable def innerJOp {k : ℕ}
    (A B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))) (α γ : ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) :=
  let PA : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := ((1 / 2 : ℂ)) • (1 + A)
  let PB : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := ((1 / 2 : ℂ)) • (1 + B)
  (-((Real.sin (2 * α) / Real.sin (2 * γ) : ℝ) : ℂ)) • (PA - PB)

/-- Inner-block projection identities for `PA, PB` on `EuclideanSpace ℂ (Fin (k + 1) → Bool)`:
`(PA - PB)² = sin²(2 t_k γ_k) • 1` together with symmetry, involution, and anticommutator laws
for `σ_in` and `J_in`. -/
private theorem inner_sigma_J_relations {k : ℕ} (θ : Fin (k + 2) → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) (ts : Fin (k + 2) → ℕ)
    (hγpos : 0 < recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1))) :
    let α := θ (Fin.last (k + 1))
    let γ := recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1))
    let σ_in := innerSigmaOp (innerA θ ts) (innerB θ) α γ
    let J_in := innerJOp (innerA θ ts) (innerB θ) α γ
    σ_in.IsSymmetric ∧ J_in.IsSymmetric ∧ σ_in * σ_in = 1 ∧ J_in * J_in = 1 ∧
      σ_in * J_in + J_in * σ_in =
        ((2 * Real.cos (2 * α) * Real.sin (2 * γ) / (Real.sin (2 * α) * Real.cos (2 * γ)) : ℝ) :
          ℂ) • (1 : Module.End ℂ _) := by
  intro α γ σ_in J_in
  let θ' := θ ∘ Fin.castSucc
  let ts' := ts ∘ Fin.castSucc
  let Wk := reducedRecursiveReflection θ' ts' k (Nat.lt_succ_self k)
  let Sk := reducedLocalDiffuser θ' (Fin.last k)
  let tk := ts (Fin.castSucc (Fin.last k))
  let Uk := (Wk * Sk) ^ tk
  let A : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := innerA θ ts
  let B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := innerB θ
  let PA : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := ((1 / 2 : ℂ)) • (1 + A)
  let PB : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := ((1 / 2 : ℂ)) • (1 + B)
  let K1 : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) :=
    ((Real.sin α : ℂ) ^ 2) • PA + ((Real.cos α : ℂ) ^ 2) • PB
  have hσ_def : σ_in = ((Real.cos (2 * γ) : ℂ)⁻¹) • ((2 : ℂ) • K1 - 1) := rfl
  have hJ_def : J_in = (-((Real.sin (2 * α) / Real.sin (2 * γ) : ℝ) : ℂ)) • (PA - PB) := rfl
  have hA_def : A = (Uk * Sk * Uk.symm).toLinearMap := rfl
  have hB_def : B = Sk.toLinearMap := rfl
  have hθ' : ∀ i : Fin (k + 1), θ' i ∈ Set.Ioo 0 (Real.pi / 4) := fun i ↦ hθ i.castSucc
  have hγ_mem := (recursiveAngle_bounds hθ ts (k + 1) (Nat.lt_succ_self (k + 1))).1
  have hα_mem := hθ (Fin.last (k + 1))
  have hsin2γ_pos : 0 < Real.sin (2 * γ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hγ_mem.2, Real.pi_pos])
  have hcos2γ_pos : 0 < Real.cos (2 * γ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hγ_mem.2]⟩
  have hsin2α_pos : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα_mem.1]) (by linarith [hα_mem.2, Real.pi_pos])
  have hA_iso_symm : (Uk * Sk * Uk.symm).symm = Uk * Sk * Uk.symm := by
    rw [← LinearIsometryEquiv.inv_def, mul_inv_rev, mul_inv_rev, LinearIsometryEquiv.inv_def,
      LinearIsometryEquiv.inv_def, LinearIsometryEquiv.inv_def, LinearIsometryEquiv.symm_symm,
      reducedLocalDiffuser_symm, mul_assoc]
  have hB_iso_symm : Sk.symm = Sk := reducedLocalDiffuser_symm θ' (Fin.last k)
  have hA_isSymm : A.IsSymmetric := by
    rw [hA_def]; exact isSymmetric_of_involution (Uk * Sk * Uk.symm) hA_iso_symm
  have hB_isSymm : B.IsSymmetric := by
    rw [hB_def]; exact isSymmetric_of_involution Sk hB_iso_symm
  have hA_sq : A * A = 1 := by
    refine LinearMap.ext fun v ↦ ?_
    simpa [hA_def, hA_iso_symm] using (Uk * Sk * Uk.symm).symm_apply_apply v
  have hB_sq : B * B = 1 := by
    refine LinearMap.ext fun v ↦ ?_
    simpa [hB_def, hB_iso_symm] using Sk.symm_apply_apply v
  have hPA_idemp : PA * PA = PA := half_one_add_involution_idemp hA_sq
  have hPB_idemp : PB * PB = PB := half_one_add_involution_idemp hB_sq
  have hOne_symm : (1 : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))).IsSymmetric :=
    fun _ _ ↦ rfl
  have hPA_symm : PA.IsSymmetric := by
    simpa [PA] using isSymmetric_real_smul (hOne_symm.add hA_isSymm) (1 / 2 : ℝ)
  have hPB_symm : PB.IsSymmetric := by
    simpa [PB] using isSymmetric_real_smul (hOne_symm.add hB_isSymm) (1 / 2 : ℝ)
  have hσ_in_symm : σ_in.IsSymmetric := by
    have hK1 : K1.IsSymmetric := by
      have hs2 : ((Real.sin α ^ 2 : ℝ) : ℂ) = (Real.sin α : ℂ) ^ 2 := by push_cast; rfl
      have hc2 : ((Real.cos α ^ 2 : ℝ) : ℂ) = (Real.cos α : ℂ) ^ 2 := by push_cast; rfl
      dsimp only [K1]
      rw [← hs2, ← hc2]
      exact (isSymmetric_real_smul hPA_symm (Real.sin α ^ 2)).add
        (isSymmetric_real_smul hPB_symm (Real.cos α ^ 2))
    have h2K : ((2 : ℂ) • K1 - 1).IsSymmetric := by
      have h2 : ((2 : ℝ) : ℂ) • K1 = (2 : ℂ) • K1 := by simp
      rw [← h2]
      exact (isSymmetric_real_smul hK1 2).sub hOne_symm
    have hinv : ((Real.cos (2 * γ) : ℂ)⁻¹) = (((Real.cos (2 * γ))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hσ_def, hinv]
    exact isSymmetric_real_smul h2K (Real.cos (2 * γ))⁻¹
  have hJ_in_symm : J_in.IsSymmetric := by
    simpa [hJ_def] using isSymmetric_real_smul (hPA_symm.sub hPB_symm)
      (-(Real.sin (2 * α) / Real.sin (2 * γ)))
  let γprev := recursiveAngle θ' ts' k (Nat.lt_succ_self k)
  have hdiff_sq : (PA - PB) * (PA - PB) =
      ((Real.sin (2 * (tk : ℝ) * γprev) ^ 2 : ℂ)) • (1 : Module.End ℂ _) := by
    have hWk_sq : Wk.toLinearMap * Wk.toLinearMap = 1 := by
      refine LinearMap.ext fun v ↦ ?_
      have hsym := reducedRecursiveReflection_symm θ' ts' k (Nat.lt_succ_self k)
      simpa [Wk, hsym] using Wk.symm_apply_apply v
    have hAeq : A = (Wk.toLinearMap * B) ^ tk * B * (B * Wk.toLinearMap) ^ tk := by
      rw [hA_def, hB_def]
      dsimp only [Uk]
      rw [linearIsometryEquiv_pow_symm_eq _ _
        (reducedRecursiveReflection_symm θ' ts' k (Nat.lt_succ_self k)) hB_iso_symm]
      have hlm : ∀ (X Y : EuclideanSpace ℂ (Fin (k + 1) → Bool) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (Fin (k + 1) → Bool)),
          (X * Y).toLinearMap = X.toLinearMap * Y.toLinearMap := fun _ _ ↦ rfl
      rw [hlm, hlm, linearIsometryEquiv_toLinearMap_pow, linearIsometryEquiv_toLinearMap_pow,
        hlm, hlm]
    have hAB_sum : A * B + B * A =
        ((2 * Real.cos (4 * (tk : ℝ) * γprev) : ℂ)) • (1 : Module.End ℂ _) := by
      rw [hAeq]
      have hconj := involution_conj_mul (W := Wk.toLinearMap) hB_sq tk
      rw [hconj.1, hconj.2]
      have hUV : (Wk.toLinearMap * B) * (B * Wk.toLinearMap) = 1 := by
        calc Wk.toLinearMap * B * (B * Wk.toLinearMap)
            = Wk.toLinearMap * (B * B) * Wk.toLinearMap := by simp only [mul_assoc]
          _ = Wk.toLinearMap * Wk.toLinearMap := by rw [hB_sq, mul_one]
          _ = 1 := hWk_sq
      have hVU : (B * Wk.toLinearMap) * (Wk.toLinearMap * B) = 1 := by
        calc B * Wk.toLinearMap * (Wk.toLinearMap * B)
            = B * (Wk.toLinearMap * Wk.toLinearMap) * B := by simp only [mul_assoc]
          _ = B * B := by rw [hWk_sq, mul_one]
          _ = 1 := hB_sq
      exact chebyshev_even_pow hUV hVU (reduced_cosineOp_sq k θ' hθ' ts') tk
    rw [reflection_diff_sq hA_sq hB_sq]
    have hsub : (2 : ℂ) • (1 : Module.End ℂ _) - A * B - B * A =
        (2 : ℂ) • (1 : Module.End ℂ _) - (A * B + B * A) := by abel
    rw [hsub, hAB_sum, ← sub_smul, smul_smul]
    congr 1
    have hr : (1 / 4 : ℝ) * (2 - 2 * Real.cos (4 * (tk : ℝ) * γprev)) =
        Real.sin (2 * (tk : ℝ) * γprev) ^ 2 := by
      have h := Real.cos_two_mul' (2 * (tk : ℝ) * γprev)
      have h4 : 2 * (2 * (tk : ℝ) * γprev) = 4 * (tk : ℝ) * γprev := by ring
      rw [h4] at h
      have hsc := Real.sin_sq_add_cos_sq (2 * (tk : ℝ) * γprev)
      linarith
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hr
    simpa using hc
  have hsin2_rec : Real.sin (2 * γ) ^ 2 =
      Real.sin (2 * (tk : ℝ) * γprev) ^ 2 * Real.sin (2 * α) ^ 2 := by
    have hrec := (recursiveAngle_bounds hθ ts k (Nat.lt_succ_of_lt (Nat.lt_succ_self k))).2
      (Nat.lt_succ_self (k + 1))
    have hcast := recursiveAngle_castSucc θ ts k (Nat.lt_succ_self k)
    dsimp only [γ, α, tk, γprev]
    rw [hrec, mul_pow, sq_abs, ← hcast]
    rfl
  have hσ_in_sq : σ_in * σ_in = 1 := by
    have hq := projection_mix_sq_sub hPA_idemp hPB_idemp α
    have h2K_sq : ((2 : ℂ) • K1 - 1) * ((2 : ℂ) • K1 - 1) =
        ((Real.cos (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ _) := by
      have h1 : ((2 : ℂ) • K1 - 1) * ((2 : ℂ) • K1 - 1) = 1 + (4 : ℂ) • (K1 * K1 - K1) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
          smul_smul]
        have h22 : (2 : ℂ) * 2 = 4 := by norm_num
        have h4' : (4 : ℂ) • K1 = (2 : ℂ) • K1 + (2 : ℂ) • K1 := by rw [← add_smul]; norm_num
        rw [h22, h4']
        abel
      calc ((2 : ℂ) • K1 - 1) * ((2 : ℂ) • K1 - 1)
          = (1 : ℂ) • (1 : Module.End ℂ _) + (4 : ℂ) • (K1 * K1 - K1) := by rw [h1, one_smul]
        _ = ((1 : ℂ) + 4 * -((Real.sin α : ℂ) * (Real.cos α : ℂ)) ^ 2 *
              ((Real.sin (2 * (tk : ℝ) * γprev) ^ 2 : ℂ))) • (1 : Module.End ℂ _) := by
            rw [hq, hdiff_sq, smul_smul, smul_smul, ← add_smul]
        _ = ((Real.cos (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ _) := by
            congr 1
            have hsin2a : (Real.sin (2 * α) : ℂ) = 2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) := by
              exact_mod_cast Real.sin_two_mul α
            have hsc_γ : (Real.sin (2 * γ) : ℂ) ^ 2 + (Real.cos (2 * γ) : ℂ) ^ 2 = 1 := by
              exact_mod_cast Real.sin_sq_add_cos_sq (2 * γ)
            have hsn : (Real.sin (2 * γ) : ℂ) ^ 2 =
                (Real.sin (2 * (tk : ℝ) * γprev) : ℂ) ^ 2 * (Real.sin (2 * α) : ℂ) ^ 2 := by
              exact_mod_cast hsin2_rec
            rw [hsin2a] at hsn
            linear_combination -hsc_γ + hsn
    rw [hσ_def, smul_mul_assoc, mul_smul_comm, smul_smul, h2K_sq, smul_smul]
    have hcosC_ne : (Real.cos (2 * γ) : ℂ) ≠ 0 := by exact_mod_cast hcos2γ_pos.ne'
    have h1 : (Real.cos (2 * γ) : ℂ)⁻¹ * (Real.cos (2 * γ) : ℂ)⁻¹ *
        (Real.cos (2 * γ) : ℂ) ^ 2 = 1 := by field_simp [hcosC_ne]
    rw [h1, one_smul]
  have hJ_in_sq : J_in * J_in = 1 := by
    rw [hJ_def, smul_mul_assoc, mul_smul_comm, smul_smul, hdiff_sq, smul_smul]
    have hcoef : (-(Real.sin (2 * α) / Real.sin (2 * γ) : ℝ)) *
        (-(Real.sin (2 * α) / Real.sin (2 * γ) : ℝ)) *
        Real.sin (2 * (tk : ℝ) * γprev) ^ 2 = 1 := by
      have hne : Real.sin (2 * γ) ≠ 0 := hsin2γ_pos.ne'
      field_simp [hne]
      linarith [hsin2_rec]
    have hcoefC : (-((Real.sin (2 * α) / Real.sin (2 * γ) : ℝ) : ℂ)) *
        (-((Real.sin (2 * α) / Real.sin (2 * γ) : ℝ) : ℂ)) *
        ((Real.sin (2 * (tk : ℝ) * γprev) ^ 2 : ℂ)) = 1 := by exact_mod_cast hcoef
    rw [hcoefC, one_smul]
  have hanticomm : σ_in * J_in + J_in * σ_in =
      ((2 * Real.cos (2 * α) * Real.sin (2 * γ) / (Real.sin (2 * α) * Real.cos (2 * γ)) : ℝ) :
        ℂ) • (1 : Module.End ℂ _) := by
    have ha := projection_mix_anticomm hPA_idemp hPB_idemp α
    rw [hσ_def, hJ_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_smul, mul_comm (-((Real.sin (2 * α) / Real.sin (2 * γ) : ℝ) : ℂ)), ← smul_add, ha,
      hdiff_sq, smul_smul, smul_smul]
    congr 1
    have hreal : (Real.cos (2 * γ))⁻¹ * (-(Real.sin (2 * α) / Real.sin (2 * γ))) *
        (-(2 * Real.cos (2 * α)) * Real.sin (2 * (tk : ℝ) * γprev) ^ 2) =
        2 * Real.cos (2 * α) * Real.sin (2 * γ) / (Real.sin (2 * α) * Real.cos (2 * γ)) := by
      have h1 : Real.sin (2 * γ) ≠ 0 := hsin2γ_pos.ne'
      have h2 : Real.cos (2 * γ) ≠ 0 := hcos2γ_pos.ne'
      have h3 : Real.sin (2 * α) ≠ 0 := hsin2α_pos.ne'
      field_simp [h1, h2, h3]
      rw [hsin2_rec]
      ring
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    simpa [mul_assoc] using hc
  exact ⟨hσ_in_symm, hJ_in_symm, hσ_in_sq, hJ_in_sq, hanticomm⟩

/-- Norm-squared formula for `a • σ_in^t u + b • J_in (σ_in (σ_in^t u))` under symmetric
involutions with scalar anticommutator `σ_in J_in + J_in σ_in = c • 1`. -/
private lemma norm_sq_lincomb_of_symm_involutions {k : ℕ}
    {σ_in J_in : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))}
    (hσ_symm : σ_in.IsSymmetric) (hJ_symm : J_in.IsSymmetric)
    (hσ_sq : σ_in * σ_in = 1) (hJ_sq : J_in * J_in = 1) {c : ℝ}
    (hanti : σ_in * J_in + J_in * σ_in = (c : ℂ) • (1 : Module.End ℂ _))
    {u : EuclideanSpace ℂ (Fin (k + 1) → Bool)} (hu : ‖u‖ = 1) (t : ℕ) (a b : ℝ) :
    ‖(a : ℂ) • ((σ_in ^ t) u) + (b : ℂ) • (J_in (σ_in ((σ_in ^ t) u)))‖ ^ 2 =
      a ^ 2 + b ^ 2 + a * b * c := by
  let u1 : EuclideanSpace ℂ (Fin (k + 1) → Bool) := (σ_in ^ t) u
  let u2 : EuclideanSpace ℂ (Fin (k + 1) → Bool) := J_in (σ_in u1)
  have hnorm_u1 : ‖u1‖ = 1 := by
    have hpow : ∀ n : ℕ, ‖(σ_in ^ n) u‖ = ‖u‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
          rw [pow_succ', mul_apply_eq_comp,
            norm_of_isSymmetric_involution hσ_symm hσ_sq, ihn]
    rw [hpow, hu]
  have hnorm_u2 : ‖u2‖ = 1 := by
    dsimp only [u2]
    rw [norm_of_isSymmetric_involution hJ_symm hJ_sq,
      norm_of_isSymmetric_involution hσ_symm hσ_sq, hnorm_u1]
  have hcross : ⟪u1, u2⟫_ℂ + ⟪u2, u1⟫_ℂ = (c : ℂ) := by
    have h21 : ⟪u2, u1⟫_ℂ = ⟪u1, σ_in (J_in u1)⟫_ℂ := by
      dsimp only [u2]
      calc ⟪J_in (σ_in u1), u1⟫_ℂ = ⟪σ_in u1, J_in u1⟫_ℂ := hJ_symm _ _
        _ = ⟪u1, σ_in (J_in u1)⟫_ℂ := hσ_symm _ _
    have hsum : ⟪u1, u2⟫_ℂ + ⟪u2, u1⟫_ℂ = ⟪u1, (σ_in * J_in + J_in * σ_in) u1⟫_ℂ := by
      rw [h21, ← inner_add_right, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      exact congrArg (inner ℂ u1) (add_comm u2 _)
    rw [hsum, hanti, LinearMap.smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u1, hnorm_u1]
    simp
  have hC : (((‖(a : ℂ) • u1 + (b : ℂ) • u2‖ ^ 2 : ℝ) : ℂ)) =
      ((a ^ 2 + b ^ 2 + a * b * c : ℝ) : ℂ) := by
    have hinner : ((‖(a : ℂ) • u1 + (b : ℂ) • u2‖ ^ 2 : ℝ) : ℂ) =
        ⟪(a : ℂ) • u1 + (b : ℂ) • u2, (a : ℂ) • u1 + (b : ℂ) • u2⟫_ℂ := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((a : ℂ) • u1 + (b : ℂ) • u2)
      exact_mod_cast h.symm
    rw [hinner, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u1, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u2,
      hnorm_u1, hnorm_u2, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one]
    have hrearr :
        (a : ℂ) * ((a : ℂ) * (1 : ℂ) ^ 2) + (a : ℂ) * ((b : ℂ) * ⟪u1, u2⟫_ℂ) +
          ((b : ℂ) * ((a : ℂ) * ⟪u2, u1⟫_ℂ) + (b : ℂ) * ((b : ℂ) * (1 : ℂ) ^ 2)) =
        (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (a : ℂ) * (b : ℂ) * (⟪u1, u2⟫_ℂ + ⟪u2, u1⟫_ℂ) := by ring
    rw [hrearr, hcross]
    push_cast
    rfl
  exact_mod_cast hC

/-- Trigonometric simplification from the inner-operator quadratic form to `stageProbFormula`. -/
private lemma stageProbFormula_trig_identity {γ α : ℝ}
    (hne_s : Real.sin (2 * α) ≠ 0) (hne_c : Real.cos (2 * γ) ≠ 0) (t : ℕ) :
    (Real.cos (2 * (t : ℝ) * γ) * Real.sin α) ^ 2 +
        (Real.sin (2 * (t : ℝ) * γ) * Real.cos α) ^ 2 +
        (Real.cos (2 * (t : ℝ) * γ) * Real.sin α) *
          (Real.sin (2 * (t : ℝ) * γ) * Real.cos α) *
          (2 * Real.cos (2 * α) * Real.sin (2 * γ) / (Real.sin (2 * α) * Real.cos (2 * γ))) =
      stageProbFormula γ α t := by
  rw [stageProbFormula_eq]
  have hsin2a : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
  have hcos2a : Real.cos (2 * α) = Real.cos α ^ 2 - Real.sin α ^ 2 := Real.cos_two_mul' α
  have hsca : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hsin4t : Real.sin (4 * (t : ℝ) * γ) =
      2 * Real.sin (2 * (t : ℝ) * γ) * Real.cos (2 * (t : ℝ) * γ) := by
    have h4 : 4 * (t : ℝ) * γ = 2 * (2 * (t : ℝ) * γ) := by ring
    rw [h4, Real.sin_two_mul]
  have hcos4t : Real.cos (4 * (t : ℝ) * γ) =
      Real.cos (2 * (t : ℝ) * γ) ^ 2 - Real.sin (2 * (t : ℝ) * γ) ^ 2 := by
    have h4 : 4 * (t : ℝ) * γ = 2 * (2 * (t : ℝ) * γ) := by ring
    rw [h4, Real.cos_two_mul']
  have hsct : Real.sin (2 * (t : ℝ) * γ) ^ 2 + Real.cos (2 * (t : ℝ) * γ) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hcos_add : Real.cos (2 * γ * (2 * (t : ℝ) + 1)) =
      Real.cos (4 * (t : ℝ) * γ) * Real.cos (2 * γ) -
        Real.sin (4 * (t : ℝ) * γ) * Real.sin (2 * γ) := by
    have harg : 2 * γ * (2 * (t : ℝ) + 1) = 4 * (t : ℝ) * γ + 2 * γ := by ring
    rw [harg, Real.cos_add]
  field_simp [hne_s, hne_c]
  rw [hcos_add, hsin4t, hcos4t, hsin2a, hcos2a]
  linear_combination
    (2 * Real.sin α * Real.cos α * Real.cos (2 * γ)) *
      (Real.cos (2 * (t : ℝ) * γ) ^ 2 * hsca + Real.sin (2 * (t : ℝ) * γ) ^ 2 * hsca + hsct)

/-- Generic Euler-power action of `(S * W)^t` on `snocProd u (qubitState α)` when
`W = blockLastOp A B` and `S` fixes `qubitState α` and negates `qubitStatePerp α`. -/
private lemma stage_pow_action_snocProd {k : ℕ}
    {W S : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool))}
    {A B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))}
    {α γ : ℝ} (hW_sq : W * W = 1) (hS_sq : S * S = 1)
    (hcosC_ne : (Real.cos (2 * γ) : ℂ) ≠ 0) (hsinC_ne : (Real.sin (2 * γ) : ℂ) ≠ 0)
    (hC_sq : (((1 / 2 : ℂ)) • (W * S + S * W)) * (((1 / 2 : ℂ)) • (W * S + S * W)) =
      ((Real.cos (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ _))
    (hW_block : W = blockLastOp A B)
    (hS_q : ∀ w, S (snocProd w (qubitState α)) = snocProd w (qubitState α))
    (hS_qp : ∀ w, S (snocProd w (qubitStatePerp α)) = -snocProd w (qubitStatePerp α))
    (u : EuclideanSpace ℂ (Fin (k + 1) → Bool)) (t : ℕ) :
    ((S * W) ^ t) (snocProd u (qubitState α)) =
      (Real.cos (2 * (t : ℝ) * γ) : ℂ) •
          snocProd (((innerSigmaOp A B α γ) ^ t) u) (qubitState α) +
        (Real.sin (2 * (t : ℝ) * γ) : ℂ) •
          snocProd (innerJOp A B α γ (innerSigmaOp A B α γ (((innerSigmaOp A B α γ) ^ t) u)))
            (qubitStatePerp α) := by
  let PA : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := ((1 / 2 : ℂ)) • (1 + A)
  let PB : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) := ((1 / 2 : ℂ)) • (1 + B)
  let K1 : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool)) :=
    ((Real.sin α : ℂ) ^ 2) • PA + ((Real.cos α : ℂ) ^ 2) • PB
  let σ_in := innerSigmaOp A B α γ
  let J_in := innerJOp A B α γ
  have hσ_def : σ_in = ((Real.cos (2 * γ) : ℂ)⁻¹) • ((2 : ℂ) • K1 - 1) := rfl
  have hJ_def : J_in = (-((Real.sin (2 * α) / Real.sin (2 * γ) : ℝ) : ℂ)) • (PA - PB) := rfl
  have hEuler := stage_euler_decomp hW_sq hS_sq hcosC_ne hsinC_ne hC_sq t
  let C : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) := ((1 / 2 : ℂ)) • (W * S + S * W)
  let D : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) := ((1 / 2 : ℂ)) • (S * W - W * S)
  let σ : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) := ((Real.cos (2 * γ) : ℂ)⁻¹) • C
  let J : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) := ((Real.sin (2 * γ) : ℂ)⁻¹) • D
  have hσJ_comm : σ * J = J * σ := hEuler.2.1
  have hG_pow : (S * W) ^ t =
      ((Real.cos (2 * (t : ℝ) * γ) : ℂ) • (1 : Module.End ℂ _) +
        (Real.sin (2 * (t : ℝ) * γ) : ℂ) • (σ * J)) * σ ^ t := hEuler.2.2
  have hAct : ∀ w : EuclideanSpace ℂ (Fin (k + 1) → Bool),
      σ (snocProd w (qubitState α)) = snocProd (σ_in w) (qubitState α) ∧
      J (snocProd w (qubitState α)) = snocProd (J_in w) (qubitStatePerp α) := by
    intro w
    let v1 := snocProd (((2 : ℂ) • K1 - 1) w) (qubitState α)
    let v2 := snocProd (((Real.sin (2 * α) : ℂ) • (PA - PB)) w) (qubitStatePerp α)
    have hSw : S (snocProd w (qubitState α)) = snocProd w (qubitState α) := hS_q w
    have hWw : W (snocProd w (qubitState α)) = v1 + v2 := by
      rw [hW_block]; exact blockLastOp_snocProd_qubitState A B α w
    have hSWw : S (W (snocProd w (qubitState α))) = v1 - v2 := by
      rw [hWw, map_add, hS_q, hS_qp]; exact (sub_eq_add_neg v1 v2).symm
    constructor
    · have hCw : C (snocProd w (qubitState α)) = v1 := by
        dsimp only [C]
        rw [LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
          hSw, hSWw, hWw]
        have h2 : (v1 + v2) + (v1 - v2) = (2 : ℂ) • v1 := by rw [two_smul]; abel
        rw [h2, smul_smul]; norm_num
      dsimp only [σ]
      rw [hσ_def, LinearMap.smul_apply, hCw, LinearMap.smul_apply, snocProd_smul_left]
    · have hDw : D (snocProd w (qubitState α)) = -v2 := by
        dsimp only [D]
        rw [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
          hSw, hSWw, hWw]
        have h2 : (v1 - v2) - (v1 + v2) = (-2 : ℂ) • v2 := by rw [neg_smul, two_smul]; abel
        rw [h2, smul_smul]; norm_num
      dsimp only [J]
      rw [hJ_def, LinearMap.smul_apply, hDw, LinearMap.smul_apply, smul_neg]
      dsimp only [v2]
      rw [LinearMap.smul_apply, snocProd_smul_left, snocProd_smul_left, ← neg_smul, smul_smul]
      congr 1; push_cast; ring
  have hσ_pow_act : ∀ (n : ℕ) (w : EuclideanSpace ℂ (Fin (k + 1) → Bool)),
      (σ ^ n) (snocProd w (qubitState α)) = snocProd ((σ_in ^ n) w) (qubitState α) := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
        intro w
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, (hAct _).1]
  rw [hG_pow, mul_apply_eq_comp, hσ_pow_act]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, mul_apply_eq_comp]
  congr 2
  rw [← mul_apply_eq_comp σ J, hσJ_comm, mul_apply_eq_comp, (hAct _).1, (hAct _).2]

/-- Abstract outermost target probability for `(S * W)^t (snocProd u (qubitState α))` given
block-diagonal `W = blockLastOp A B`, Euler `C² = cos²(2γ) • 1`, and inner `(σ_in, J_in)`
relations. -/
private lemma stage_measureProb_of_block_relations {k : ℕ}
    {W S : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool))}
    {A B : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 1) → Bool))}
    {α γ : ℝ} (hW_sq : W * W = 1) (hS_sq : S * S = 1)
    (hcosC_ne : (Real.cos (2 * γ) : ℂ) ≠ 0) (hsinC_ne : (Real.sin (2 * γ) : ℂ) ≠ 0)
    (hne_s : Real.sin (2 * α) ≠ 0) (hne_c : Real.cos (2 * γ) ≠ 0)
    (hC_sq : (((1 / 2 : ℂ)) • (W * S + S * W)) * (((1 / 2 : ℂ)) • (W * S + S * W)) =
      ((Real.cos (2 * γ) ^ 2 : ℂ)) • (1 : Module.End ℂ _))
    (hW_block : W = blockLastOp A B)
    (hS_q : ∀ w, S (snocProd w (qubitState α)) = snocProd w (qubitState α))
    (hS_qp : ∀ w, S (snocProd w (qubitStatePerp α)) = -snocProd w (qubitStatePerp α))
    (hRel :
      let σ_in := innerSigmaOp A B α γ
      let J_in := innerJOp A B α γ
      σ_in.IsSymmetric ∧ J_in.IsSymmetric ∧ σ_in * σ_in = 1 ∧ J_in * J_in = 1 ∧
        σ_in * J_in + J_in * σ_in =
          ((2 * Real.cos (2 * α) * Real.sin (2 * γ) /
            (Real.sin (2 * α) * Real.cos (2 * γ)) : ℝ) : ℂ) • (1 : Module.End ℂ _))
    {u : EuclideanSpace ℂ (Fin (k + 1) → Bool)} (hu : ‖u‖ = 1) (t : ℕ) :
    Cslib.Quantum.measureProb
        (((S * W) ^ t) (snocProd u (qubitState α)))
        (Finset.univ.filter fun b : Fin (k + 2) → Bool ↦ b (Fin.last (k + 1)) = true) =
      stageProbFormula γ α t := by
  have hGt_vec := stage_pow_action_snocProd hW_sq hS_sq hcosC_ne hsinC_ne hC_sq hW_block
    hS_q hS_qp u t
  rcases hRel with ⟨hσ_in_symm, hJ_in_symm, hσ_in_sq, hJ_in_sq, hanticomm⟩
  rw [measureProb_last_true_eq_norm_sq_lastSlice, hGt_vec, lastSlice_add, lastSlice_smul,
    lastSlice_smul, lastSlice_snocProd, lastSlice_snocProd]
  simp only [qubitState_apply, qubitStatePerp_apply, ↓reduceIte]
  have hsmul : ∀ (c₁ c₂ : ℝ) (v : EuclideanSpace ℂ (Fin (k + 1) → Bool)),
      (c₁ : ℂ) • ((c₂ : ℂ) • v) = ((c₁ * c₂ : ℝ) : ℂ) • v := fun c₁ c₂ v ↦ by
    rw [smul_smul, Complex.ofReal_mul]
  rw [hsmul, hsmul]
  exact (norm_sq_lincomb_of_symm_involutions hσ_in_symm hJ_in_symm hσ_in_sq hJ_in_sq
    hanticomm hu t (Real.cos (2 * (t : ℝ) * γ) * Real.sin α)
    (Real.sin (2 * (t : ℝ) * γ) * Real.cos α)).trans
    (stageProbFormula_trig_identity hne_s hne_c t)

/-- Block decomposition of `reducedRecursiveReflection` in terms of `innerA` and `innerB`. -/
private lemma reducedRecursiveReflection_eq_blockLast_inner {k : ℕ}
    (θ : Fin (k + 2) → ℝ) (ts : Fin (k + 2) → ℕ) :
    (reducedRecursiveReflection θ ts (k + 1) (Nat.lt_succ_self (k + 1))).toLinearMap =
      blockLastOp (innerA θ ts) (innerB θ) := by
  have hb := reducedRecursiveReflection_last_blockLast θ ts
  have hAeq : innerA θ ts =
      ((reducedRecursiveReflection (θ ∘ Fin.castSucc) (ts ∘ Fin.castSucc) k
          (Nat.lt_succ_self k)).toLinearMap * innerB θ) ^ ts (Fin.castSucc (Fin.last k)) *
        innerB θ *
        (innerB θ *
          (reducedRecursiveReflection (θ ∘ Fin.castSucc) (ts ∘ Fin.castSucc) k
            (Nat.lt_succ_self k)).toLinearMap) ^ ts (Fin.castSucc (Fin.last k)) := by
    dsimp only [innerA, innerB]
    rw [linearIsometryEquiv_pow_symm_eq _ _
      (reducedRecursiveReflection_symm (θ ∘ Fin.castSucc) (ts ∘ Fin.castSucc) k
        (Nat.lt_succ_self k))
      (reducedLocalDiffuser_symm (θ ∘ Fin.castSucc) (Fin.last k))]
    have hlm : ∀ (X Y : EuclideanSpace ℂ (Fin (k + 1) → Bool) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (k + 1) → Bool)),
        (X * Y).toLinearMap = X.toLinearMap * Y.toLinearMap := fun _ _ ↦ rfl
    rw [hlm, hlm, linearIsometryEquiv_toLinearMap_pow, linearIsometryEquiv_toLinearMap_pow,
      hlm, hlm]
  rw [hAeq]
  exact hb

/-- **Exact Multi-Register Reduced Stage Probability Theorem** (`main.tex:79,94,187,189,205,211`):
For `m = k + 2 ≥ 2` registers, ANY unit inner state `u` (`‖u‖ = 1`), local angles
`θ i ∈ (0, π / 4)`, intermediate schedule `ts` with `γ = recursiveAngle θ ts (k + 1) _ > 0`, and
any iteration count `t : ℕ`, applying `G_{k+1}^t` to `snocProd u (qubitState (θ (Fin.last (k+1))))`
yields exact outermost target probability `stageProbFormula γ (θ (Fin.last (k + 1))) t`. -/
public theorem reduced_stage_success_prob_succ {k : ℕ} (θ : Fin (k + 2) → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) (ts : Fin (k + 2) → ℕ)
    (hγpos : 0 < recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1)))
    (u : EuclideanSpace ℂ (Fin (k + 1) → Bool)) (hu : ‖u‖ = 1) (t : ℕ) :
    Cslib.Quantum.measureProb
        (((reducedStageIterate θ ts (k + 1) (Nat.lt_succ_self (k + 1))) ^ t)
          (snocProd u (qubitState (θ (Fin.last (k + 1))))))
        (Finset.univ.filter fun b : Fin (k + 2) → Bool ↦ b (Fin.last (k + 1)) = true) =
      stageProbFormula
        (recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1)))
        (θ (Fin.last (k + 1))) t := by
  let α := θ (Fin.last (k + 1))
  let γ := recursiveAngle θ ts (k + 1) (Nat.lt_succ_self (k + 1))
  have hγ_mem := (recursiveAngle_bounds hθ ts (k + 1) (Nat.lt_succ_self (k + 1))).1
  have hα_mem := hθ (Fin.last (k + 1))
  have hsin2γ_pos : 0 < Real.sin (2 * γ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hγ_mem.2, Real.pi_pos])
  have hcos2γ_pos : 0 < Real.cos (2 * γ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hγ_mem.2]⟩
  have hsin2α_pos : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα_mem.1]) (by linarith [hα_mem.2, Real.pi_pos])
  let W_iso := reducedRecursiveReflection θ ts (k + 1) (Nat.lt_succ_self (k + 1))
  let S_iso := reducedLocalDiffuser θ (Fin.last (k + 1))
  let W : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) := W_iso.toLinearMap
  let S : Module.End ℂ (EuclideanSpace ℂ (Fin (k + 2) → Bool)) := S_iso.toLinearMap
  have hW_sq : W * W = 1 := by
    refine LinearMap.ext fun v ↦ ?_
    have hsym := reducedRecursiveReflection_symm θ ts (k + 1) (Nat.lt_succ_self (k + 1))
    simpa [W, W_iso, hsym] using W_iso.symm_apply_apply v
  have hS_sq : S * S = 1 := by
    refine LinearMap.ext fun v ↦ ?_
    have hsym := reducedLocalDiffuser_symm θ (Fin.last (k + 1))
    simpa [S, S_iso, hsym] using S_iso.symm_apply_apply v
  have hcosC_ne : (Real.cos (2 * γ) : ℂ) ≠ 0 := by exact_mod_cast hcos2γ_pos.ne'
  have hsinC_ne : (Real.sin (2 * γ) : ℂ) ≠ 0 := by exact_mod_cast hsin2γ_pos.ne'
  have hGt_iso : (((reducedStageIterate θ ts (k + 1) (Nat.lt_succ_self (k + 1))) ^ t)
      (snocProd u (qubitState α))) = ((S * W) ^ t) (snocProd u (qubitState α)) := by
    have hGeq : (reducedStageIterate θ ts (k + 1) (Nat.lt_succ_self (k + 1))).toLinearMap =
        S * W := by rw [reducedStageIterate_eq]; rfl
    have hpow : ((reducedStageIterate θ ts (k + 1) (Nat.lt_succ_self (k + 1))) ^ t).toLinearMap =
        (S * W) ^ t := by rw [linearIsometryEquiv_toLinearMap_pow, hGeq]
    exact LinearMap.congr_fun hpow _
  rw [hGt_iso]
  exact stage_measureProb_of_block_relations hW_sq hS_sq hcosC_ne hsinC_ne hsin2α_pos.ne'
    hcos2γ_pos.ne' (reduced_cosineOp_sq (k + 1) θ hθ ts)
    (reducedRecursiveReflection_eq_blockLast_inner θ ts)
    (reducedLocalDiffuser_last_snocProd_qubitState θ)
    (reducedLocalDiffuser_last_snocProd_qubitStatePerp θ)
    (inner_sigma_J_relations θ hθ ts hγpos) hu t

end ReducedDynamics

/-! ### Main stage probability theorem on `RegSpace ι` -/

section FullRegDynamics

/-- **Main Stage Target Probability Theorem** (`main.tex:79,94,187,189,205,211`):
For any `m = k + 1 ≥ 1` partitioned registers satisfying `RegisterSetup x ψ` with local angles
`θ_i = localAngle x ψ i ∈ (0, π / 4)` and intermediate schedule `ts` having effective angle
`γ = recursiveAngle θ ts k _ > 0`, running `t` iterations of `stageIterate x ψ ts k _` from
`tensorState ψ` produces exact outermost target probability `stageProbFormula γ (θ (Fin.last k)) t`.
-/
public theorem stage_success_prob_eq {k : ℕ} {ι : Fin (k + 1) → Type*} [∀ i, Fintype (ι i)]
    {x ψ : ∀ i : Fin (k + 1), EuclideanSpace ℂ (ι i)} (h : RegisterSetup x ψ)
    (hθ : ∀ i, localAngle x ψ i ∈ Set.Ioo 0 (Real.pi / 4)) (ts : Fin (k + 1) → ℕ)
    (hγpos : 0 < recursiveAngle (localAngle x ψ) ts k (Nat.lt_succ_self k)) (t : ℕ) :
    regTargetProb (Fin.last k) (x (Fin.last k))
        (((stageIterate x ψ ts k (Nat.lt_succ_self k)) ^ t) (tensorState ψ)) =
      stageProbFormula
        (recursiveAngle (localAngle x ψ) ts k (Nat.lt_succ_self k))
        (localAngle x ψ (Fin.last k)) t := by
  rw [← reducedEmbed_initState h, stageIterate_pow_reducedEmbed, regTargetProb_reducedEmbed]
  cases k with
  | zero =>
      rw [reduced_stage_success_prob_one, recursiveAngle_zero, Fin.last_zero]
      have hα := hθ 0
      have hcos : Real.cos (2 * localAngle x ψ 0) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩).ne'
      exact (stageProbFormula_self hcos t).symm
  | succ k =>
      rw [reducedInitState_eq_snocProd]
      exact reduced_stage_success_prob_succ (localAngle x ψ) hθ ts hγpos
        (reducedInitState (localAngle x ψ ∘ Fin.castSucc))
        (norm_reducedInitState _) t

/-- Unconditional optimal-iteration lower bound on `RegSpace ι`: at `t* = ⌊π / (4 γ_k)⌋₊`,
the outermost register target probability is at least `cos² θ_{m-1} = 1 - sin² θ_{m-1}`. -/
public theorem stage_success_prob_optimal_ge_cos_sq {k : ℕ} {ι : Fin (k + 1) → Type*}
    [∀ i, Fintype (ι i)] {x ψ : ∀ i : Fin (k + 1), EuclideanSpace ℂ (ι i)}
    (h : RegisterSetup x ψ) (hθ : ∀ i, localAngle x ψ i ∈ Set.Ioo 0 (Real.pi / 4))
    (ts : Fin (k + 1) → ℕ)
    (hγpos : 0 < recursiveAngle (localAngle x ψ) ts k (Nat.lt_succ_self k)) :
    Real.cos (localAngle x ψ (Fin.last k)) ^ 2 ≤
      regTargetProb (Fin.last k) (x (Fin.last k))
        (((stageIterate x ψ ts k (Nat.lt_succ_self k)) ^
            optimalStageIters (recursiveAngle (localAngle x ψ) ts k (Nat.lt_succ_self k)))
          (tensorState ψ)) := by
  rw [stage_success_prob_eq h hθ ts hγpos]
  have hγmem := (recursiveAngle_bounds hθ ts k (Nat.lt_succ_self k)).1
  exact stageProbFormula_optimal_ge_cos_sq ⟨hγpos, hγmem.2⟩ (hθ (Fin.last k))

end FullRegDynamics

/-! ### Oracle restriction and sequential multi-stage protocol (`main.tex:94,127,203,205`) -/

section SequentialProtocol

/-- Bipartite tensor embedding of an inner `(k + 1)`-register state
`u : RegSpace (fun i ↦ ι i.castSucc)` and an outermost register state
`q : EuclideanSpace ℂ (ι (Fin.last (k + 1)))` into `RegSpace ι`. -/
public def snocRegState {k : ℕ} {ι : Fin (k + 2) → Type*}
    (u : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc))
    (q : EuclideanSpace ℂ (ι (Fin.last (k + 1)))) : RegSpace ι :=
  WithLp.toLp 2 fun c ↦
    u.ofLp (fun i : Fin (k + 1) ↦ c i.castSucc) * q.ofLp (c (Fin.last (k + 1)))

@[simp]
public theorem snocRegState_apply {k : ℕ} {ι : Fin (k + 2) → Type*}
    (u : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc))
    (q : EuclideanSpace ℂ (ι (Fin.last (k + 1)))) (c : ∀ i : Fin (k + 2), ι i) :
    (snocRegState u q).ofLp c =
      u.ofLp (fun i : Fin (k + 1) ↦ c i.castSucc) * q.ofLp (c (Fin.last (k + 1))) := by rfl

public theorem snocRegState_add_left {k : ℕ} {ι : Fin (k + 2) → Type*}
    (u₁ u₂ : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc))
    (q : EuclideanSpace ℂ (ι (Fin.last (k + 1)))) :
    snocRegState (u₁ + u₂) q = snocRegState u₁ q + snocRegState u₂ q := by
  ext c; simp [add_mul]

public theorem snocRegState_smul_left {k : ℕ} {ι : Fin (k + 2) → Type*}
    (a : ℂ) (u : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc))
    (q : EuclideanSpace ℂ (ι (Fin.last (k + 1)))) :
    snocRegState (a • u) q = a • snocRegState u q := by
  ext c; simp [mul_assoc]

/-- Product states factor under `snocRegState`. -/
public theorem tensorState_eq_snocRegState {k : ℕ} {ι : Fin (k + 2) → Type*}
    (φ : ∀ i : Fin (k + 2), EuclideanSpace ℂ (ι i)) :
    tensorState φ = snocRegState (tensorState (fun i : Fin (k + 1) ↦ φ i.castSucc))
      (φ (Fin.last (k + 1))) := by
  ext c
  simp only [tensorState_apply, snocRegState_apply, Fin.prod_univ_castSucc]

/-- Inner product of two `snocRegState` vectors factors across the inner and outermost registers. -/
public theorem inner_snocRegState {k : ℕ} {ι : Fin (k + 2) → Type*} [∀ i, Fintype (ι i)]
    (u₁ u₂ : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc))
    (q₁ q₂ : EuclideanSpace ℂ (ι (Fin.last (k + 1)))) :
    ⟪snocRegState u₁ q₁, snocRegState u₂ q₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪q₁, q₂⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    snocRegState_apply, Complex.star_def, map_mul]
  let eqv : ((∀ i : Fin (k + 1), ι i.castSucc) × ι (Fin.last (k + 1))) ≃
      (∀ i : Fin (k + 2), ι i) :=
    { toFun := fun p i ↦ Fin.lastCases p.2 (fun j ↦ p.1 j) i
      invFun := fun c ↦ (fun j ↦ c j.castSucc, c (Fin.last (k + 1)))
      left_inv := fun ⟨a, b⟩ ↦ by
        ext
        · simp
        · simp
      right_inv := fun c ↦ by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp }
  calc ∑ c : ∀ i : Fin (k + 2), ι i,
        u₂.ofLp (fun i ↦ c i.castSucc) * q₂.ofLp (c (Fin.last (k + 1))) *
          ((starRingEnd ℂ) (u₁.ofLp (fun i ↦ c i.castSucc)) *
            (starRingEnd ℂ) (q₁.ofLp (c (Fin.last (k + 1)))))
      = ∑ p : (∀ i : Fin (k + 1), ι i.castSucc) × ι (Fin.last (k + 1)),
          (u₂.ofLp p.1 * (starRingEnd ℂ) (u₁.ofLp p.1)) *
            (q₂.ofLp p.2 * (starRingEnd ℂ) (q₁.ofLp p.2)) := by
        rw [← Fintype.sum_equiv eqv]
        intro ⟨a, b⟩
        simp only [eqv, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]
        ring
    _ = (∑ a : ∀ i : Fin (k + 1), ι i.castSucc, u₂.ofLp a * (starRingEnd ℂ) (u₁.ofLp a)) *
          (∑ b : ι (Fin.last (k + 1)), q₂.ofLp b * (starRingEnd ℂ) (q₁.ofLp b)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]

/-- **Oracle Restriction Lemma** (`main.tex:94,203`):
When the outermost register is measured and fixed to its target state `x (Fin.last (k + 1))`
(unit norm), the `(k + 2)`-register global phase oracle `phaseOracle x` restricts on
`snocRegState u (x (Fin.last (k + 1)))` identically to the `(k + 1)`-register phase oracle
`phaseOracle (fun i ↦ x i.castSucc)` acting on `u`. -/
public theorem phaseOracle_snocRegState_target {k : ℕ} {ι : Fin (k + 2) → Type*}
    [∀ i, Fintype (ι i)] (x : ∀ i : Fin (k + 2), EuclideanSpace ℂ (ι i))
    (hx : ∀ i, ‖x i‖ = 1) (u : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc)) :
    phaseOracle x (snocRegState u (x (Fin.last (k + 1)))) =
      snocRegState (phaseOracle (fun i : Fin (k + 1) ↦ x i.castSucc) u)
        (x (Fin.last (k + 1))) := by
  let x' : ∀ i : Fin (k + 1), EuclideanSpace ℂ (ι i.castSucc) := fun i ↦ x i.castSucc
  have hnorm_x : ‖tensorState x‖ = 1 := by
    rw [norm_tensorState]; exact Finset.prod_eq_one fun i _ ↦ hx i
  have hnorm_x' : ‖tensorState x'‖ = 1 := by
    rw [norm_tensorState]; exact Finset.prod_eq_one fun i _ ↦ hx i.castSucc
  have hinner_last : ⟪x (Fin.last (k + 1)), x (Fin.last (k + 1))⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hx (Fin.last (k + 1))]; simp
  have hinner : ⟪tensorState x, snocRegState u (x (Fin.last (k + 1)))⟫_ℂ =
      ⟪tensorState x', u⟫_ℂ := by
    rw [tensorState_eq_snocRegState x, inner_snocRegState, hinner_last, mul_one]
  rw [phaseOracle_apply, phaseOracle_apply, hnorm_x, hnorm_x', hinner,
    tensorState_eq_snocRegState x]
  simp only [one_pow, Complex.ofReal_one, div_one]
  ext c
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, snocRegState_apply]
  ring

/-- Inner local diffusers `localDiffuser ψ j.castSucc` act purely on the inner factor of
`snocRegState u q`, leaving the outermost register `q` untouched. -/
public theorem localDiffuser_castSucc_snocRegState {k : ℕ} {ι : Fin (k + 2) → Type*}
    [∀ i, Fintype (ι i)] (ψ : ∀ i : Fin (k + 2), EuclideanSpace ℂ (ι i)) (j : Fin (k + 1))
    (u : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc))
    (q : EuclideanSpace ℂ (ι (Fin.last (k + 1)))) :
    localDiffuser ψ j.castSucc (snocRegState u q) =
      snocRegState (localDiffuser (fun i : Fin (k + 1) ↦ ψ i.castSucc) j u) q := by
  ext c
  have hslice : registerSlice j.castSucc c (snocRegState u q) =
      q.ofLp (c (Fin.last (k + 1))) •
        registerSlice j (fun i : Fin (k + 1) ↦ c i.castSucc) u := by
    ext a
    simp only [registerSlice_apply, snocRegState_apply, PiLp.smul_apply, smul_eq_mul,
      Function.update_of_ne (Fin.castSucc_ne_last j).symm]
    rw [mul_comm]
    congr 1
    refine congrArg u.ofLp ?_
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective _ h)
      simp [Function.update_of_ne hne, Function.update_of_ne hij]
  rw [snocRegState_apply, localDiffuser_apply_ofLp, localDiffuser_apply_ofLp, hslice, map_smul,
    PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Recursive reflections `W_r` for `r ≤ k` on `(k + 2)` registers restrict identically to `W_r`
on the inner `(k + 1)` registers when the outermost register is fixed to `x (Fin.last (k + 1))`. -/
public theorem recursiveReflection_snocRegState_target {k : ℕ} {ι : Fin (k + 2) → Type*}
    [∀ i, Fintype (ι i)] (x ψ : ∀ i : Fin (k + 2), EuclideanSpace ℂ (ι i))
    (hx : ∀ i, ‖x i‖ = 1) (ts : Fin (k + 2) → ℕ) :
    ∀ (r : ℕ) (hr : r < k + 1) (u : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc)),
      recursiveReflection x ψ ts r (Nat.lt_succ_of_lt hr) (snocRegState u (x (Fin.last (k + 1)))) =
        snocRegState
          (recursiveReflection (fun i ↦ x i.castSucc) (fun i ↦ ψ i.castSucc)
            (ts ∘ Fin.castSucc) r hr u)
          (x (Fin.last (k + 1))) := by
  intro r
  induction r with
  | zero =>
      intro hr u
      rw [recursiveReflection_zero, recursiveReflection_zero]
      exact phaseOracle_snocRegState_target x hx u
  | succ r ih =>
      intro hr u
      have hr' := Nat.lt_of_succ_lt hr
      let W := recursiveReflection x ψ ts r (Nat.lt_succ_of_lt hr')
      let S := localDiffuser ψ ⟨r, Nat.lt_succ_of_lt hr'⟩
      let W' := recursiveReflection (fun i ↦ x i.castSucc) (fun i ↦ ψ i.castSucc)
        (ts ∘ Fin.castSucc) r hr'
      let S' := localDiffuser (fun i ↦ ψ i.castSucc) ⟨r, hr'⟩
      have hWS_pow : ∀ (n : ℕ) (v : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc)),
          ((W * S) ^ n) (snocRegState v (x (Fin.last (k + 1)))) =
            snocRegState (((W' * S') ^ n) v) (x (Fin.last (k + 1))) := by
        intro n
        induction n with
        | zero => intro v; simp
        | succ n ihn =>
            intro v
            rw [pow_succ', pow_succ', linearIsometryEquiv_mul_apply, linearIsometryEquiv_mul_apply,
              ihn, linearIsometryEquiv_mul_apply, linearIsometryEquiv_mul_apply]
            have hSact : S (snocRegState (((W' * S') ^ n) v) (x (Fin.last (k + 1)))) =
                snocRegState (S' (((W' * S') ^ n) v)) (x (Fin.last (k + 1))) :=
              localDiffuser_castSucc_snocRegState ψ ⟨r, hr'⟩ _ _
            rw [hSact]
            exact ih hr' _
      have hSW_pow : ∀ (n : ℕ) (v : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc)),
          ((S * W) ^ n) (snocRegState v (x (Fin.last (k + 1)))) =
            snocRegState (((S' * W') ^ n) v) (x (Fin.last (k + 1))) := by
        intro n
        induction n with
        | zero => intro v; simp
        | succ n ihn =>
            intro v
            rw [pow_succ', pow_succ', linearIsometryEquiv_mul_apply, linearIsometryEquiv_mul_apply,
              ihn, linearIsometryEquiv_mul_apply, linearIsometryEquiv_mul_apply, ih hr']
            exact localDiffuser_castSucc_snocRegState ψ ⟨r, hr'⟩ _ _
      rw [recursiveReflection_succ, recursiveReflection_succ]
      rw [linearIsometryEquiv_pow_symm_eq _ _ (recursiveReflection_symm x ψ ts r _)
        (localDiffuser_symm ψ _)]
      rw [linearIsometryEquiv_pow_symm_eq _ _
        (recursiveReflection_symm (fun i ↦ x i.castSucc) (fun i ↦ ψ i.castSucc)
          (ts ∘ Fin.castSucc) r hr')
        (localDiffuser_symm (fun i ↦ ψ i.castSucc) ⟨r, hr'⟩)]
      simp only [linearIsometryEquiv_mul_apply]
      change ((W * S) ^ ts ⟨r, Nat.lt_succ_of_lt hr'⟩)
        (S (((S * W) ^ ts ⟨r, Nat.lt_succ_of_lt hr'⟩) (snocRegState u (x (Fin.last (k + 1)))))) =
        snocRegState (((W' * S') ^ ts ⟨r, Nat.lt_succ_of_lt hr'⟩)
          (S' (((S' * W') ^ ts ⟨r, Nat.lt_succ_of_lt hr'⟩) u))) (x (Fin.last (k + 1)))
      rw [hSW_pow]
      have hSact : S (snocRegState (((S' * W') ^ ts ⟨r, Nat.lt_succ_of_lt hr'⟩) u)
          (x (Fin.last (k + 1)))) =
          snocRegState (S' (((S' * W') ^ ts ⟨r, Nat.lt_succ_of_lt hr'⟩) u))
            (x (Fin.last (k + 1))) :=
        localDiffuser_castSucc_snocRegState ψ ⟨r, hr'⟩ _ _
      rw [hSact, hWS_pow]

/-- **Sequential Stage Reduction Theorem** (`main.tex:94,203`):
After measuring the outermost register in `x (Fin.last (k + 1))` and reinitialising the remaining
`k + 1` registers, `t` iterations of the `k`-th stage iterate on the full `(k + 2)`-register
space act identically to `t` iterations of the `(k + 1)`-register top stage iterate on the inner
registers while preserving the measured outermost register state `x (Fin.last (k + 1))`. -/
public theorem stageIterate_pow_snocRegState_target {k : ℕ} {ι : Fin (k + 2) → Type*}
    [∀ i, Fintype (ι i)] (x ψ : ∀ i : Fin (k + 2), EuclideanSpace ℂ (ι i))
    (hx : ∀ i, ‖x i‖ = 1) (ts : Fin (k + 2) → ℕ) (t : ℕ)
    (u : RegSpace (fun i : Fin (k + 1) ↦ ι i.castSucc)) :
    ((stageIterate x ψ ts k (Nat.lt_succ_of_lt (Nat.lt_succ_self k))) ^ t)
        (snocRegState u (x (Fin.last (k + 1)))) =
      snocRegState
        (((stageIterate (fun i ↦ x i.castSucc) (fun i ↦ ψ i.castSucc) (ts ∘ Fin.castSucc)
            k (Nat.lt_succ_self k)) ^ t) u)
        (x (Fin.last (k + 1))) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ', pow_succ', linearIsometryEquiv_mul_apply, linearIsometryEquiv_mul_apply, ih]
      simp only [stageIterate_eq, linearIsometryEquiv_mul_apply]
      rw [recursiveReflection_snocRegState_target x ψ hx ts k (Nat.lt_succ_self k)]
      exact localDiffuser_castSucc_snocRegState ψ (Fin.last k) _ _

/-- Product success probability of the first `r` outermost stages (`k = m - 1, ..., m - r`) of the
sequential measurement-and-reinitialisation protocol (`main.tex:127,205`), where stage `j` runs
`stageIters j` iterations of `G_j` using intermediate amplification schedule `ts`. -/
public noncomputable def prefixSuccessProb {m : ℕ} (θ : Fin m → ℝ) (ts stageIters : Fin m → ℕ)
    (r : ℕ) : ℝ :=
  ∏ j : Fin m, if m - r ≤ j.1 then
    stageProbFormula (recursiveAngle θ ts j.1 j.2) (θ j) (stageIters j)
  else 1

/-- Overall success probability of all `m` sequential stages (`main.tex:127,205`):
`P_overall = ∏_{j=0}^{m-1} P_j(stageIters j)`. -/
public noncomputable def overallSuccessProb {m : ℕ} (θ : Fin m → ℝ)
    (ts stageIters : Fin m → ℕ) : ℝ :=
  ∏ j : Fin m, stageProbFormula (recursiveAngle θ ts j.1 j.2) (θ j) (stageIters j)

/-- Unfolding equation for `prefixSuccessProb`. -/
public theorem prefixSuccessProb_eq {m : ℕ} (θ : Fin m → ℝ) (ts stageIters : Fin m → ℕ) (r : ℕ) :
    prefixSuccessProb θ ts stageIters r =
      ∏ j : Fin m, if m - r ≤ j.1 then
        stageProbFormula (recursiveAngle θ ts j.1 j.2) (θ j) (stageIters j)
      else 1 := by
  rfl

/-- Unfolding equation for `overallSuccessProb`. -/
public theorem overallSuccessProb_eq {m : ℕ} (θ : Fin m → ℝ) (ts stageIters : Fin m → ℕ) :
    overallSuccessProb θ ts stageIters =
      ∏ j : Fin m, stageProbFormula (recursiveAngle θ ts j.1 j.2) (θ j) (stageIters j) := by
  rfl

/-- Taking `r = m` in `prefixSuccessProb` recovers `overallSuccessProb`. -/
public theorem prefixSuccessProb_full {m : ℕ} (θ : Fin m → ℝ) (ts stageIters : Fin m → ℕ) :
    prefixSuccessProb θ ts stageIters m = overallSuccessProb θ ts stageIters := by
  rw [prefixSuccessProb, overallSuccessProb]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

end SequentialProtocol

end Papers.arxiv_2604_15435
