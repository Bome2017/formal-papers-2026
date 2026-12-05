module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.FlowMap
public import Papers.arxiv_2602_13169.ReLUApprox

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Topology.MetricSpace.Lipschitz.Extension

/-!
# Flow-Map Approximation and Fixed-Grid Augmented Flow Map

Domain embedding, diagonal affine cube transport, sharp ReLU approximation for
`ParametricMFGFamily.flowMap` (Corollary 4.3), and the fixed-grid
augmented flow map `ParametricMFGFamily.augmentedFlowMap` (Appendix G) for `arXiv:2602.13169v1`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_13169

/-! ## 1. Domain Embedding and Affine Cube Transport -/

/-- Natural coordinate embedding of `(t, η, κ)` into `Fin (d + k + 1) → ℝ`: `t` at index `0`,
`η_i` at index `i + 1`, and `κ_j` at index `d + 1 + j`. -/
def flowMapInput {d k : ℕ} (t : ℝ) (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)) :
    Fin (d + k + 1) → ℝ :=
  fun i ↦ if h0 : i.val = 0 then t
    else if hd : i.val < d + 1 then (η : EuclideanSpace ℝ (Fin d)).ofLp ⟨i.val - 1, by omega⟩
    else κ.ofLp ⟨i.val - (d + 1), by omega⟩

theorem flowMapInput_def {d k : ℕ} (t : ℝ) (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)) :
    flowMapInput t η κ = fun i ↦ if h0 : i.val = 0 then t
      else if hd : i.val < d + 1 then (η : EuclideanSpace ℝ (Fin d)).ofLp ⟨i.val - 1, by omega⟩
      else κ.ofLp ⟨i.val - (d + 1), by omega⟩ := rfl

/-- Time component of a raw input vector `x : Fin (d + k + 1) → ℝ`. -/
def rawTime {d k : ℕ} (x : Fin (d + k + 1) → ℝ) : ℝ := x ⟨0, by omega⟩

/-- Initial-distribution component of a raw input vector `x : Fin (d + k + 1) → ℝ`. -/
def rawMeasure {d k : ℕ} (x : Fin (d + k + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ x ⟨i.val + 1, by omega⟩)

/-- Parameter component of a raw input vector `x : Fin (d + k + 1) → ℝ`. -/
def rawParam {d k : ℕ} (x : Fin (d + k + 1) → ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j : Fin k ↦ x ⟨d + 1 + j.val, by omega⟩)

@[simp, grind =] theorem rawTime_flowMapInput {d k : ℕ} (t : ℝ) (η : ProbSimplex d)
    (κ : EuclideanSpace ℝ (Fin k)) : rawTime (flowMapInput t η κ) = t := by
  simp [rawTime, flowMapInput]

@[simp, grind =] theorem rawMeasure_flowMapInput {d k : ℕ} (t : ℝ) (η : ProbSimplex d)
    (κ : EuclideanSpace ℝ (Fin k)) :
    rawMeasure (flowMapInput t η κ) = (η : EuclideanSpace ℝ (Fin d)) := by
  ext i; change flowMapInput t η κ ⟨i.val + 1, by omega⟩ = _; simp [flowMapInput]

@[simp, grind =] theorem rawParam_flowMapInput {d k : ℕ} (t : ℝ) (η : ProbSimplex d)
    (κ : EuclideanSpace ℝ (Fin k)) : rawParam (flowMapInput t η κ) = κ := by
  ext j; change flowMapInput t η κ ⟨d + 1 + j.val, by omega⟩ = _
  have h2 : ¬ d + 1 + j.val < d + 1 := by omega
  simp [flowMapInput, h2]

/-- Raw domain set `[0, T] × probSimplexSet d × paramSet` embedded in `Fin (d + k + 1) → ℝ`. -/
def flowMapDomainSet {d k : ℕ} (family : ParametricMFGFamily d k) : Set (Fin (d + k + 1) → ℝ) :=
  {x | rawTime x ∈ Icc 0 family.horizon ∧
    rawMeasure x ∈ probSimplexSet d ∧ rawParam x ∈ family.paramSet}

theorem flowMapDomainSet_def {d k : ℕ} (family : ParametricMFGFamily d k) :
    flowMapDomainSet family = {x | rawTime x ∈ Icc 0 family.horizon ∧
      rawMeasure x ∈ probSimplexSet d ∧ rawParam x ∈ family.paramSet} := rfl

@[simp, grind =] theorem mem_flowMapDomainSet_iff {d k : ℕ} {family : ParametricMFGFamily d k}
    {x : Fin (d + k + 1) → ℝ} :
    x ∈ flowMapDomainSet family ↔ rawTime x ∈ Icc 0 family.horizon ∧
      rawMeasure x ∈ probSimplexSet d ∧ rawParam x ∈ family.paramSet := Iff.rfl

theorem flowMapInput_mem_flowMapDomainSet {d k : ℕ} {family : ParametricMFGFamily d k}
    {t : ℝ} (ht : t ∈ Icc 0 family.horizon) (η : ProbSimplex d)
    {κ : EuclideanSpace ℝ (Fin k)} (hκ : κ ∈ family.paramSet) :
    flowMapInput t η κ ∈ flowMapDomainSet family := by simp [ht, η.2, hκ]

theorem flowMapInput_raw_eq {d k : ℕ} {x : Fin (d + k + 1) → ℝ}
    (hη : rawMeasure x ∈ probSimplexSet d) :
    flowMapInput (rawTime x) ⟨rawMeasure x, hη⟩ (rawParam x) = x := by
  ext i; dsimp only [flowMapInput, rawTime, rawMeasure, rawParam]
  split_ifs with h0 hd
  · exact congrArg x (Fin.ext (by simp [h0]))
  · exact congrArg x (Fin.ext (by dsimp only; omega))
  · exact congrArg x (Fin.ext (by dsimp only; omega))

/-- Flow map evaluated on raw coordinate vectors `x : Fin (d + k + 1) → ℝ` (`0` off simplex). -/
def ParametricMFGFamily.flowMapRaw {d k : ℕ} (family : ParametricMFGFamily d k)
    (x : Fin (d + k + 1) → ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hη : rawMeasure x ∈ probSimplexSet d then
    family.flowMap (rawTime x) ⟨rawMeasure x, hη⟩ (rawParam x) else 0

theorem ParametricMFGFamily.flowMapRaw_def {d k : ℕ} (family : ParametricMFGFamily d k)
    (x : Fin (d + k + 1) → ℝ) :
    family.flowMapRaw x = by
      classical
      exact if hη : rawMeasure x ∈ probSimplexSet d then
        family.flowMap (rawTime x) ⟨rawMeasure x, hη⟩ (rawParam x) else 0 := rfl

@[simp, grind =] theorem ParametricMFGFamily.flowMapRaw_flowMapInput {d k : ℕ}
    (family : ParametricMFGFamily d k) (t : ℝ) (η : ProbSimplex d)
    (κ : EuclideanSpace ℝ (Fin k)) :
    family.flowMapRaw (flowMapInput t η κ) = family.flowMap t η κ := by
  classical
  have hη : rawMeasure (flowMapInput t η κ) ∈ probSimplexSet d := by simp [η.2]
  simp only [flowMapRaw, hη, ↓reduceDIte, rawTime_flowMapInput, rawParam_flowMapInput]
  rw [show (⟨rawMeasure (flowMapInput t η κ), hη⟩ : ProbSimplex d) = η from
    Subtype.ext (rawMeasure_flowMapInput t η κ)]

/-! ### Shared Affine Cube Rescaling & ReLU Approximation Helper -/

private theorem exists_affine_relu_approx {n m : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) {B : ℝ} (hB : 0 < B)
    (g : Fin m → (Fin n → ℝ) → ℝ) (hg_bdd : ∀ r z, |g r z| ≤ B)
    (hg_lip : ∀ r z₁ z₂, |g r z₁ - g r z₂| ≤ B * Finset.univ.fold max 0 (fun i ↦ |z₁ i - z₂ i|)) :
    ∃ c > 0, ∃ C > 0,
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {W L : ℕ}, c * (m : ℝ) * K ^ ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ≤ (W : ℝ) →
        2 * ⌈Real.log (n : ℝ)⌉₊ + 2 ≤ L →
        ∃ Ψ : ReLUNetwork n m L, InNNClass Ψ W K ∧
          ∀ x, M.mulVec x + v ∈ unitCube n → ∀ r : Fin m,
            |g r (M.mulVec x + v) - Ψ.eval x r| ≤ C * K ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, happ⟩ := jiao_approx_bound_vector hn m
  let A : ℝ := max (augMatrixNorm M v) 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  let S : ℝ := A * B; have hS_pos : 0 < S := mul_pos hA_pos hB
  let α : ℝ := (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)
  let β_e : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  let c : ℝ := c₀ * max 1 (S ^ (-α)) + 1
  let C : ℝ := max (B * C₀ * S ^ β_e) (B * (max S 1) ^ β_e)
  refine ⟨c, by dsimp [c]; positivity, C,
    lt_of_lt_of_le (by dsimp [β_e]; positivity) (le_max_left _ _), fun {K} hK {W L} hW hL ↦ ?_⟩
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  by_cases hKS : S ≤ K
  · cases L with
    | zero => omega
    | succ L' =>
      have hunit : ∀ r : Fin m, InUnitLipschitzBall n (fun z ↦ B⁻¹ * g r z) := fun r ↦ by
        rw [inUnitLipschitzBall_def]; refine ⟨fun z _ ↦ ?_, fun z₁ _ z₂ _ ↦ ?_⟩
        · rw [abs_mul, abs_of_pos (inv_pos.mpr hB)]
          exact (inv_mul_le_iff₀ hB).mpr (by rw [mul_one]; exact hg_bdd r z)
        · rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hB)]
          exact (inv_mul_le_iff₀ hB).mpr (hg_lip r z₁ z₂)
      have hW_sub : (m : ℝ) * (c₀ * (K / S) ^ α + 1) ≤ (W : ℝ) := by
        have h1 : (K / S) ^ α ≤ max 1 (S ^ (-α)) * K ^ α := by
          rw [div_eq_mul_inv, Real.mul_rpow hK_pos.le (inv_nonneg.mpr hS_pos.le),
            Real.inv_rpow hS_pos.le, ← Real.rpow_neg hS_pos.le, mul_comm (K ^ α)]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        have h2 : c₀ * (K / S) ^ α + 1 ≤ c * K ^ α := by
          dsimp only [c]; rw [add_mul, one_mul, mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hc₀.le)
            (Real.one_le_rpow hK (by dsimp [α]; positivity))
        exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)).trans (by linarith)
      obtain ⟨Ψ₀, hΨ₀_in, hΨ₀_err⟩ := happ ((one_le_div hS_pos).mpr hKS) hW_sub hL hunit
      let Ψ : ReLUNetwork n m (L' + 1) := (Ψ₀.precomposeAffine M v).scaleOutput B
      rw [inNNClass_def] at hΨ₀_in
      refine ⟨Ψ, ⟨by simpa [Ψ] using hΨ₀_in.1, ?_⟩, fun x hx r ↦ ?_⟩
      · dsimp only [Ψ]; rw [ReLUNetwork.scaleOutput_weightNormProd, abs_of_pos hB]
        exact (mul_le_mul_of_nonneg_left ((Ψ₀.precomposeAffine_weightNormProd_le M v).trans
          (mul_le_mul_of_nonneg_right hΨ₀_in.2 hA_pos.le)) hB.le).trans_eq
          (by dsimp only [A, S]; field_simp [hA_pos.ne', hB.ne'])
      · have heval : Ψ.eval x r = B * Ψ₀.eval (M.mulVec x + v) r := by
          dsimp only [Ψ]; rw [ReLUNetwork.scaleOutput_eval, Pi.smul_apply, smul_eq_mul,
            ReLUNetwork.precomposeAffine_eval]
        rw [heval, show g r (M.mulVec x + v) - B * Ψ₀.eval (M.mulVec x + v) r =
            B * (B⁻¹ * g r (M.mulVec x + v) - Ψ₀.eval (M.mulVec x + v) r) by field_simp [hB.ne'],
          abs_mul, abs_of_pos hB]
        refine (mul_le_mul_of_nonneg_left (hΨ₀_err _ hx r) hB.le).trans ?_
        rw [div_eq_mul_inv, Real.mul_rpow hK_pos.le (inv_nonneg.mpr hS_pos.le),
          Real.inv_rpow hS_pos.le, ← Real.rpow_neg hS_pos.le,
          show -(-(1 : ℝ) / ((n : ℝ) + 1)) = β_e by dsimp [β_e]; ring,
          show B * (C₀ * (K ^ (-(1 : ℝ) / ((n : ℝ) + 1)) * S ^ β_e)) =
            (B * C₀ * S ^ β_e) * K ^ (-(1 : ℝ) / ((n : ℝ) + 1)) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hKS
    refine ⟨zeroNetwork n m L, zeroNetwork_inNNClass n m L W hK_pos.le, fun x _ r ↦ ?_⟩
    rw [zeroNetwork_eval, Pi.zero_apply, sub_zero]
    have hm_pos : 0 < max S 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h1_le : 1 ≤ (max S 1) ^ β_e * K ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := by
      have hz : -(1 : ℝ) / ((n : ℝ) + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      have hp := Real.rpow_le_rpow_of_nonpos hK_pos (hKS.le.trans (le_max_left S 1)) hz
      have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hm_pos.le β_e)
      rwa [← Real.rpow_add hm_pos, show β_e + -(1 : ℝ) / ((n : ℝ) + 1) = 0 by dsimp [β_e]; ring,
        Real.rpow_zero] at hmul
    have hmax := mul_le_mul_of_nonneg_right (le_max_right (B * C₀ * S ^ β_e)
      (B * (max S 1) ^ β_e)) (Real.rpow_nonneg hK_pos.le (-(1 : ℝ) / ((n : ℝ) + 1)))
    exact (hg_bdd r _).trans ((by simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1_le hB.le :
      B ≤ B * (max S 1) ^ β_e * K ^ (-(1 : ℝ) / ((n : ℝ) + 1))).trans
      (by simpa [C, mul_assoc] using hmax))

/-! ### Diagonal Affine Cube Encoding / Decoding -/

/-- Diagonal scaling matrix encoding `[0, T] × [0, 1]^d × B_R(κ₀)` into `[0, 1]^{d + k + 1}`. -/
def encMat {d k : ℕ} (T R : ℝ) : Matrix (Fin (d + k + 1)) (Fin (d + k + 1)) ℝ :=
  Matrix.diagonal fun i ↦ if i.val = 0 then T⁻¹ else if i.val < d + 1 then 1 else (2 * R)⁻¹

/-- Shift vector encoding `[0, T] × [0, 1]^d × B_R(κ₀)` into `[0, 1]^{d + k + 1}`. -/
def encShiftVec {d k : ℕ} (κ₀ : EuclideanSpace ℝ (Fin k)) (R : ℝ) : Fin (d + k + 1) → ℝ :=
  fun i ↦ if h0 : i.val = 0 then 0 else if hd : i.val < d + 1 then 0
    else (R - κ₀.ofLp ⟨i.val - (d + 1), by omega⟩) / (2 * R)

/-- Diagonal scaling matrix decoding `[0, 1]^{d + k + 1}` back to `(t, η, κ)` coordinates. -/
def decMat {d k : ℕ} (T R : ℝ) : Matrix (Fin (d + k + 1)) (Fin (d + k + 1)) ℝ :=
  Matrix.diagonal fun i ↦ if i.val = 0 then T else if i.val < d + 1 then 1 else 2 * R

/-- Shift vector decoding `[0, 1]^{d + k + 1}` back to `(t, η, κ)` coordinates. -/
def decShiftVec {d k : ℕ} (κ₀ : EuclideanSpace ℝ (Fin k)) (R : ℝ) : Fin (d + k + 1) → ℝ :=
  fun i ↦ if h0 : i.val = 0 then 0 else if hd : i.val < d + 1 then 0
    else κ₀.ofLp ⟨i.val - (d + 1), by omega⟩ - R

/-- Forward affine map encoding raw `(t, η, κ)` inputs into the unit cube `[0, 1]^{d + k + 1}`. -/
def encodeRaw {d k : ℕ} (T : ℝ) (κ₀ : EuclideanSpace ℝ (Fin k)) (R : ℝ)
    (x : Fin (d + k + 1) → ℝ) : Fin (d + k + 1) → ℝ :=
  (encMat (d := d) (k := k) T R).mulVec x + encShiftVec (d := d) (k := k) κ₀ R

/-- Inverse affine map decoding unit-cube coordinates back to raw `(t, η, κ)` tuples. -/
def decodeRaw {d k : ℕ} (T : ℝ) (κ₀ : EuclideanSpace ℝ (Fin k)) (R : ℝ)
    (z : Fin (d + k + 1) → ℝ) : Fin (d + k + 1) → ℝ :=
  (decMat (d := d) (k := k) T R).mulVec z + decShiftVec (d := d) (k := k) κ₀ R

theorem decodeRaw_encodeRaw {d k : ℕ} {T R : ℝ} (hT : T ≠ 0) (hR : R ≠ 0)
    (κ₀ : EuclideanSpace ℝ (Fin k)) (x : Fin (d + k + 1) → ℝ) :
    decodeRaw T κ₀ R (encodeRaw T κ₀ R x) = x := by
  ext i; simp only [decodeRaw, encodeRaw, decMat, encMat, Pi.add_apply, Matrix.mulVec_diagonal,
    decShiftVec, encShiftVec]
  split_ifs with h0 hd <;> [simp [hT]; simp; (field_simp [hR]; ring)]

theorem encodeRaw_decodeRaw {d k : ℕ} {T R : ℝ} (hT : T ≠ 0) (hR : R ≠ 0)
    (κ₀ : EuclideanSpace ℝ (Fin k)) (z : Fin (d + k + 1) → ℝ) :
    encodeRaw T κ₀ R (decodeRaw T κ₀ R z) = z := by
  ext i; simp only [decodeRaw, encodeRaw, decMat, encMat, Pi.add_apply, Matrix.mulVec_diagonal,
    decShiftVec, encShiftVec]
  split_ifs with h0 hd <;> [simp [hT]; simp; (field_simp [hR]; ring)]

theorem continuous_encodeRaw {d k : ℕ} (T : ℝ) (κ₀ : EuclideanSpace ℝ (Fin k)) (R : ℝ) :
    Continuous (encodeRaw (d := d) (k := k) T κ₀ R) :=
  continuous_pi fun i ↦ by
    simp only [encodeRaw, encMat, Pi.add_apply, Matrix.mulVec_diagonal]
    exact (continuous_const.mul (continuous_apply i)).add continuous_const

theorem continuous_decodeRaw {d k : ℕ} (T : ℝ) (κ₀ : EuclideanSpace ℝ (Fin k)) (R : ℝ) :
    Continuous (decodeRaw (d := d) (k := k) T κ₀ R) :=
  continuous_pi fun i ↦ by
    simp only [decodeRaw, decMat, Pi.add_apply, Matrix.mulVec_diagonal]
    exact (continuous_const.mul (continuous_apply i)).add continuous_const

theorem encodeRaw_mem_unitCube {d k : ℕ} {family : ParametricMFGFamily d k}
    {κ₀ : EuclideanSpace ℝ (Fin k)} {R : ℝ} (hT : 0 < family.horizon) (hR : 0 < R)
    (hball : family.paramSet ⊆ closedBall κ₀ R) {x : Fin (d + k + 1) → ℝ}
    (hx : x ∈ flowMapDomainSet family) :
    encodeRaw family.horizon κ₀ R x ∈ unitCube (d + k + 1) := by
  obtain ⟨ht, hη, hκ⟩ := hx; intro i
  simp only [encodeRaw, encMat, Pi.add_apply, Matrix.mulVec_diagonal, encShiftVec]
  split_ifs with h0 hd
  · rw [show x i = rawTime x from congrArg x (Fin.ext (by simpa using h0)), add_zero,
      ← div_eq_inv_mul]
    exact ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  · rw [show x i = (rawMeasure x).ofLp ⟨i.val - 1, by omega⟩ from
      congrArg x (Fin.ext (by dsimp only; omega)), one_mul, add_zero]
    exact ⟨hη.1 _, ODE.coord_le_of_mem_massSimplex hη _⟩
  · let j : Fin k := ⟨i.val - (d + 1), by omega⟩
    have hdist₁ : |(rawParam x).ofLp j - κ₀.ofLp j| ≤ ‖rawParam x - κ₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (rawParam x - κ₀) j
    have hdist₂ : ‖rawParam x - κ₀‖ ≤ R := by simpa [dist_eq_norm] using hball hκ
    have hdist : |(rawParam x).ofLp j - κ₀.ofLp j| ≤ R := hdist₁.trans hdist₂
    rw [show x i = (rawParam x).ofLp j from congrArg x (Fin.ext (by dsimp [j]; omega)),
      ← div_eq_inv_mul, ← add_div]
    have h2R : 0 < 2 * R := by positivity
    rw [abs_le] at hdist
    exact ⟨div_nonneg (by linarith) h2R.le, (div_le_one h2R).mpr (by linarith)⟩

theorem decodeRaw_rawComponents_dist {d k : ℕ} {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (κ₀ : EuclideanSpace ℝ (Fin k)) (z₁ z₂ : Fin (d + k + 1) → ℝ) :
    |rawTime (decodeRaw T κ₀ R z₁) - rawTime (decodeRaw T κ₀ R z₂)| +
        ‖rawMeasure (decodeRaw T κ₀ R z₁) - rawMeasure (decodeRaw T κ₀ R z₂)‖ +
        ‖rawParam (decodeRaw T κ₀ R z₁) - rawParam (decodeRaw T κ₀ R z₂)‖ ≤
      (T + Real.sqrt (d : ℝ) + 2 * R * Real.sqrt (k : ℝ)) *
        Finset.univ.fold max 0 (fun i ↦ |z₁ i - z₂ i|) := by
  set D : ℝ := Finset.univ.fold max 0 (fun i ↦ |z₁ i - z₂ i|)
  have hD0 : 0 ≤ D := fold_max_zero_nonneg _ _
  have htime : |rawTime (decodeRaw T κ₀ R z₁) - rawTime (decodeRaw T κ₀ R z₂)| ≤ T * D := by
    rw [show rawTime (decodeRaw T κ₀ R z₁) - rawTime (decodeRaw T κ₀ R z₂) =
        T * (z₁ ⟨0, by omega⟩ - z₂ ⟨0, by omega⟩) by
      simp [rawTime, decodeRaw, decMat, Matrix.mulVec_diagonal, decShiftVec]; ring,
      abs_mul, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left (le_fold_max_zero (fun i ↦ |z₁ i - z₂ i|) ⟨0, by omega⟩) hT.le
  have hmeas : ‖rawMeasure (decodeRaw T κ₀ R z₁) - rawMeasure (decodeRaw T κ₀ R z₂)‖ ≤
      Real.sqrt (d : ℝ) * D :=
    norm_le_sqrt_mul_of_abs_ofLp_le hD0 fun r ↦ by
      rw [show (rawMeasure (decodeRaw T κ₀ R z₁) - rawMeasure (decodeRaw T κ₀ R z₂)).ofLp r =
          z₁ ⟨r.val + 1, by omega⟩ - z₂ ⟨r.val + 1, by omega⟩ by
        change decodeRaw T κ₀ R z₁ ⟨r.val + 1, by omega⟩ -
          decodeRaw T κ₀ R z₂ ⟨r.val + 1, by omega⟩ = _
        simp [decodeRaw, decMat, Matrix.mulVec_diagonal, decShiftVec]]
      exact le_fold_max_zero (fun i ↦ |z₁ i - z₂ i|) ⟨r.val + 1, by omega⟩
  have hparam : ‖rawParam (decodeRaw T κ₀ R z₁) - rawParam (decodeRaw T κ₀ R z₂)‖ ≤
      2 * R * Real.sqrt (k : ℝ) * D := by
    have h2R : 0 < 2 * R := by positivity
    have hbd := norm_le_sqrt_mul_of_abs_ofLp_le (mul_nonneg h2R.le hD0) fun j : Fin k ↦ by
      rw [show (rawParam (decodeRaw T κ₀ R z₁) - rawParam (decodeRaw T κ₀ R z₂)).ofLp j =
          (2 * R) * (z₁ ⟨d + 1 + j.val, by omega⟩ - z₂ ⟨d + 1 + j.val, by omega⟩) by
        change decodeRaw T κ₀ R z₁ ⟨d + 1 + j.val, by omega⟩ -
          decodeRaw T κ₀ R z₂ ⟨d + 1 + j.val, by omega⟩ = _
        simp only [decodeRaw, decMat, decShiftVec, Pi.add_apply, Matrix.mulVec_diagonal]
        split_ifs <;> [omega; omega; ring],
        abs_mul, abs_of_pos h2R]
      exact mul_le_mul_of_nonneg_left
        (le_fold_max_zero (fun i ↦ |z₁ i - z₂ i|) ⟨d + 1 + j.val, by omega⟩) h2R.le
    linarith
  linarith

theorem exists_lipschitz_cube_extension {d k : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family) (hne : family.paramSet.Nonempty) :
    ∃ (κ₀ : EuclideanSpace ℝ (Fin k)) (R B_ext : ℝ)
      (Φ_ext : (Fin (d + k + 1) → ℝ) → EuclideanSpace ℝ (Fin d)),
      κ₀ ∈ family.paramSet ∧ 0 < R ∧ 0 < B_ext ∧ family.paramSet ⊆ closedBall κ₀ R ∧
        (∀ x ∈ flowMapDomainSet family,
          Φ_ext (encodeRaw family.horizon κ₀ R x) = family.flowMapRaw x) ∧
        (∀ z, ∀ r : Fin d, |(Φ_ext z).ofLp r| ≤ B_ext) ∧
        (∀ z₁ z₂, ∀ r : Fin d,
          |(Φ_ext z₁).ofLp r - (Φ_ext z₂).ofLp r| ≤
            B_ext * Finset.univ.fold max 0 (fun i ↦ |z₁ i - z₂ i|)) ∧
        Continuous Φ_ext := by
  obtain ⟨κ₀, hκ₀⟩ := hne
  have hreg_c := hreg; obtain ⟨hK_comp, hT_pos, _⟩ := hreg_c
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall κ₀
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hball : family.paramSet ⊆ closedBall κ₀ R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := family.norm_flowMap_le hreg
  obtain ⟨C_lip, hClip_pos, hClip⟩ := family.flowMap_jointly_lipschitz hreg
  let E := encodeRaw family.horizon κ₀ R '' flowMapDomainSet family
  let B_ext : ℝ := max B₀ (C_lip * (family.horizon + Real.sqrt (d : ℝ) + 2 * R * Real.sqrt (k : ℝ)))
  have hBext_pos : 0 < B_ext := lt_of_lt_of_le hB₀_pos (le_max_left _ _)
  have hraw_eq : ∀ x (hx : x ∈ flowMapDomainSet family),
      family.flowMapRaw x = family.flowMap (rawTime x) ⟨rawMeasure x, hx.2.1⟩ (rawParam x) := by
    intro x hx; conv_lhs => rw [← flowMapInput_raw_eq hx.2.1]
    exact family.flowMapRaw_flowMapInput _ _ _
  have hcoord_ext : ∀ r : Fin d, ∃ g : (Fin (d + k + 1) → ℝ) → ℝ,
      LipschitzWith B_ext.toNNReal g ∧
        EqOn (fun z ↦ (family.flowMapRaw (decodeRaw family.horizon κ₀ R z)).ofLp r) g E ∧
        ∀ z, g z ∈ Icc (-B_ext) B_ext := fun r ↦ by
    have hlip_on : LipschitzOnWith B_ext.toNNReal
        (fun z ↦ (family.flowMapRaw (decodeRaw family.horizon κ₀ R z)).ofLp r) E := by
      refine LipschitzOnWith.of_dist_le_mul fun _ hx₁_mem _ hx₂_mem ↦ ?_
      rcases hx₁_mem with ⟨x₁, hx₁, rfl⟩; rcases hx₂_mem with ⟨x₂, hx₂, rfl⟩
      have hd1 := decodeRaw_encodeRaw hT_pos.ne' hR_pos.ne' κ₀ x₁
      have hd2 := decodeRaw_encodeRaw hT_pos.ne' hR_pos.ne' κ₀ x₂
      rw [Real.dist_eq, Real.coe_toNNReal _ hBext_pos.le, hd1, hd2]
      have h1 : |(family.flowMapRaw x₁).ofLp r - (family.flowMapRaw x₂).ofLp r| ≤
          ‖family.flowMapRaw x₁ - family.flowMapRaw x₂‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (family.flowMapRaw x₁ - family.flowMapRaw x₂) r
      have h2 := hClip _ hx₁.1 _ hx₂.1 ⟨rawMeasure x₁, hx₁.2.1⟩ ⟨rawMeasure x₂, hx₂.2.1⟩
        _ hx₁.2.2 _ hx₂.2.2
      rw [← hraw_eq x₁ hx₁, ← hraw_eq x₂ hx₂] at h2
      have h3 := decodeRaw_rawComponents_dist hT_pos hR_pos κ₀
        (encodeRaw family.horizon κ₀ R x₁) (encodeRaw family.horizon κ₀ R x₂)
      rw [hd1, hd2] at h3
      have h4 : Finset.univ.fold max 0
          (fun i ↦ |encodeRaw family.horizon κ₀ R x₁ i - encodeRaw family.horizon κ₀ R x₂ i|) ≤
          dist (encodeRaw family.horizon κ₀ R x₁) (encodeRaw family.horizon κ₀ R x₂) :=
        (fold_max_zero_le_iff _ _).mpr ⟨dist_nonneg, fun i ↦ by
          rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ i⟩
      have hcomb : C_lip * ((family.horizon + Real.sqrt (d : ℝ) + 2 * R * Real.sqrt (k : ℝ)) *
          Finset.univ.fold max 0 (fun i ↦
            |encodeRaw family.horizon κ₀ R x₁ i - encodeRaw family.horizon κ₀ R x₂ i|)) ≤
          B_ext * dist (encodeRaw family.horizon κ₀ R x₁) (encodeRaw family.horizon κ₀ R x₂) := by
        rw [← mul_assoc]
        exact mul_le_mul (le_max_right _ _) h4 (fold_max_zero_nonneg _ _) hBext_pos.le
      exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left h3 hClip_pos.le).trans hcomb)
    refine hlip_on.extend_real_mem_Icc (by linarith) fun _ hx_mem ↦ ?_
    rcases hx_mem with ⟨x, hx, rfl⟩
    rw [decodeRaw_encodeRaw hT_pos.ne' hR_pos.ne' κ₀ x, hraw_eq x hx]
    have hle : |(family.flowMap (rawTime x) ⟨rawMeasure x, hx.2.1⟩ (rawParam x)).ofLp r| ≤
        ‖family.flowMap (rawTime x) ⟨rawMeasure x, hx.2.1⟩ (rawParam x)‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (family.flowMap (rawTime x) ⟨rawMeasure x, hx.2.1⟩ (rawParam x)) r
    exact abs_le.mp ((hle.trans (hB₀ _ hx.1 _ _ hx.2.2)).trans (le_max_left _ _))
  choose g hg_lip hg_eq hg_mem using hcoord_ext
  refine ⟨κ₀, R, B_ext, fun z ↦ WithLp.toLp 2 (fun r ↦ g r z), hκ₀, hR_pos, hBext_pos, hball,
    fun x hx ↦ ?_, fun z r ↦ abs_le.mpr (hg_mem r z), fun z₁ z₂ r ↦ ?_,
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ (hg_lip r).continuous)⟩
  · ext r; have hEq := (hg_eq r ⟨x, hx, rfl⟩).symm
    dsimp only at hEq; rwa [decodeRaw_encodeRaw hT_pos.ne' hR_pos.ne' κ₀ x] at hEq
  · have hdist := (hg_lip r).dist_le_mul z₁ z₂
    rw [Real.dist_eq, Real.coe_toNNReal _ hBext_pos.le] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left ((dist_pi_le_iff (fold_max_zero_nonneg _ _)).mpr
      fun i ↦ by rw [Real.dist_eq]; exact le_fold_max_zero (fun j ↦ |z₁ j - z₂ j|) i) hBext_pos.le)

/-! ## 2. Corollary 4.3: ReLU Approximation of the Flow Map -/

/-- **Sharp ReLU approximation of the flow map** (`\label{cor:appx-flow-map}`, $\varepsilon$-free
form): under `IsParametricRegular family`, there exist constants `c, C > 0` such that for every
`K ≥ 1`, `W ≥ c * d * K ^ ((2*(d+k)+3)/(2*(d+k)+4))`, and `L ≥ 2 * ⌈log (d+k+1)⌉₊ + 2`, there is a
network `Ψ ∈ nnClass (d + k + 1) d W L K` acting directly on raw `(t, η, κ)` tuples with uniform
Euclidean error `≤ C * K ^ (-1 / (d + k + 2))` on `[0, T] × ProbSimplex d × paramSet`. -/
theorem ParametricMFGFamily.appx_flow_map_exact {d k : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family) :
    ∃ c > 0, ∃ C > 0,
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {W L : ℕ},
        c * (d : ℝ) * K ^ ((2 * ((d : ℝ) + (k : ℝ)) + 3) / (2 * ((d : ℝ) + (k : ℝ)) + 4)) ≤
          (W : ℝ) →
        2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 2 ≤ L →
        ∃ Ψ : ReLUNetwork (d + k + 1) d L, InNNClass Ψ W K ∧
          ∀ t ∈ Icc 0 family.horizon, ∀ η : ProbSimplex d, ∀ κ ∈ family.paramSet,
            ‖family.flowMap t η κ - Ψ.evalEuclidean (WithLp.toLp 2 (flowMapInput t η κ))‖ ≤
              C * K ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)) := by
  by_cases hne : family.paramSet.Nonempty
  swap
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun {K} hK {W L} _ _ ↦
      ⟨zeroNetwork (d + k + 1) d L, zeroNetwork_inNNClass _ _ _ _ (by linarith),
        fun _ _ _ κ hκ ↦ absurd ⟨κ, hκ⟩ hne⟩⟩
  have hT_pos : 0 < family.horizon := hreg.2.1
  obtain ⟨κ₀, R, B_ext, Φ_ext, _, hR_pos, hB_pos, hball, hΦ_eq, hΦ_bdd, hΦ_lip, _⟩ :=
    exists_lipschitz_cube_extension hreg hne
  obtain ⟨c, hc, C₀, hC₀, happ⟩ := exists_affine_relu_approx (n := d + k + 1) (m := d) (by omega)
    (encMat (d := d) (k := k) family.horizon R) (encShiftVec (d := d) (k := k) κ₀ R) hB_pos
    (fun r z ↦ (Φ_ext z).ofLp r) (fun r z ↦ hΦ_bdd z r) (fun r z₁ z₂ ↦ hΦ_lip z₁ z₂ r)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨c, hc, Real.sqrt (d : ℝ) * C₀, mul_pos (Real.sqrt_pos.mpr hd_pos) hC₀, ?_⟩
  intro K hK W L hW hL
  have hα_eq : (2 * ((d + k + 1 : ℕ) : ℝ) + 1) / (2 * ((d + k + 1 : ℕ) : ℝ) + 2) =
      (2 * ((d : ℝ) + (k : ℝ)) + 3) / (2 * ((d : ℝ) + (k : ℝ)) + 4) := by push_cast; ring
  have hpow_eq : -(1 : ℝ) / (((d + k + 1 : ℕ) : ℝ) + 1) =
      -(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 2) := by push_cast; ring
  obtain ⟨Ψ, hΨ_in, hΨ_err⟩ := happ hK (by rwa [hα_eq]) hL
  refine ⟨Ψ, hΨ_in, fun t ht η κ hκ ↦ ?_⟩
  have hx_dom := flowMapInput_mem_flowMapDomainSet ht η hκ
  have hz_cube := encodeRaw_mem_unitCube hT_pos hR_pos hball hx_dom
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hbd := norm_le_sqrt_mul_of_abs_ofLp_le
    (v := family.flowMap t η κ - Ψ.evalEuclidean (WithLp.toLp 2 (flowMapInput t η κ)))
    (B := C₀ * K ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 2))) (by positivity) fun r ↦ by
      rw [PiLp.sub_apply, ReLUNetwork.ofLp_evalEuclidean, ← family.flowMapRaw_flowMapInput t η κ,
        ← hΦ_eq _ hx_dom, ← hpow_eq]
      exact hΨ_err (flowMapInput t η κ) hz_cube r
  exact hbd.trans_eq (by ring)

/-- **ReLU approximation of the flow map** (`\label{cor:appx-flow-map}`, paper form with `+ ε`). -/
theorem ParametricMFGFamily.appx_flow_map {d k : ℕ} {family : ParametricMFGFamily d k} [NeZero d]
    (hreg : IsParametricRegular family) :
    ∃ c > 0, ∃ C > 0,
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {W L : ℕ},
        c * (d : ℝ) * K ^ ((2 * ((d : ℝ) + (k : ℝ)) + 3) / (2 * ((d : ℝ) + (k : ℝ)) + 4)) ≤
          (W : ℝ) →
        2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 2 ≤ L →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ Ψ : ReLUNetwork (d + k + 1) d L, InNNClass Ψ W K ∧
          ∀ t ∈ Icc 0 family.horizon, ∀ η : ProbSimplex d, ∀ κ ∈ family.paramSet,
            ‖family.flowMap t η κ - Ψ.evalEuclidean (WithLp.toLp 2 (flowMapInput t η κ))‖ ≤
              C * K ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)) + ε := by
  obtain ⟨c, hc, C, hC, hexact⟩ := family.appx_flow_map_exact hreg
  refine ⟨c, hc, C, hC, fun {K} hK {W L} hW hL {ε} hε ↦ ?_⟩
  obtain ⟨Ψ, hΨ_in, hΨ_err⟩ := hexact hK hW hL
  exact ⟨Ψ, hΨ_in, fun t ht η κ hκ ↦ (hΨ_err t ht η κ hκ).trans (by linarith)⟩


/-! ## 3. Appendix G: Fixed-Grid Augmented Flow Map -/

/-- Fixed-grid **augmented flow map** (`\label{sec:additional-exps}`, Appendix G): maps `(η, κ)` to
the discrete-time value trajectory `(u^{η, κ}(j * T / M))_{j = 0}^M`. -/
def ParametricMFGFamily.augmentedFlowMap {d k : ℕ} (family : ParametricMFGFamily d k) (M : ℕ)
    (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)) :
    Fin (M + 1) → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ family.flowMap (discreteTimeGrid family.horizon M j) η κ

theorem ParametricMFGFamily.augmentedFlowMap_def {d k : ℕ} (family : ParametricMFGFamily d k)
    (M : ℕ) (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)) :
    family.augmentedFlowMap M η κ =
      fun j ↦ family.flowMap (discreteTimeGrid family.horizon M j) η κ := rfl

@[simp, grind =] theorem ParametricMFGFamily.augmentedFlowMap_apply {d k : ℕ}
    (family : ParametricMFGFamily d k) (M : ℕ) (η : ProbSimplex d)
    (κ : EuclideanSpace ℝ (Fin k)) (j : Fin (M + 1)) :
    family.augmentedFlowMap M η κ j =
      family.flowMap (discreteTimeGrid family.horizon M j) η κ := rfl

private theorem discreteTimeGrid_mem_Icc {T : ℝ} (hT : 0 ≤ T) {M : ℕ} (hM : 1 ≤ M)
    (j : Fin (M + 1)) : discreteTimeGrid T M j ∈ Icc 0 T := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  change (j : ℝ) * (T / (M : ℝ)) ∈ Icc 0 T
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg hT hM_pos.le), ?_⟩
  calc (j : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hj_le (div_nonneg hT hM_pos.le)
    _ = T := mul_div_cancel₀ _ hM_pos.ne'

/-- Joint Lipschitz regularity of `ParametricMFGFamily.augmentedFlowMap` on
`ProbSimplex d × paramSet` uniformly across all grid points `j : Fin (M + 1)` (Appendix G). -/
theorem ParametricMFGFamily.augmentedFlowMap_jointly_lipschitz {d k : ℕ}
    {family : ParametricMFGFamily d k} [NeZero d] (hreg : IsParametricRegular family)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ C > 0, ∀ η₁ η₂ : ProbSimplex d, ∀ κ₁ ∈ family.paramSet, ∀ κ₂ ∈ family.paramSet,
      ∀ j : Fin (M + 1),
        ‖family.augmentedFlowMap M η₁ κ₁ j - family.augmentedFlowMap M η₂ κ₂ j‖ ≤
          C * (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ‖κ₁ - κ₂‖) := by
  have hT_pos : 0 < family.horizon := hreg.2.1
  obtain ⟨C, hC_pos, hC⟩ := family.flowMap_jointly_lipschitz hreg
  refine ⟨C, hC_pos, fun η₁ η₂ κ₁ hκ₁ κ₂ hκ₂ j ↦ ?_⟩
  have hj := discreteTimeGrid_mem_Icc hT_pos.le hM j
  simpa [augmentedFlowMap_apply, sub_self, abs_zero, zero_add] using
    hC _ hj _ hj η₁ η₂ κ₁ hκ₁ κ₂ hκ₂

/-- Coordinate embedding of `(η, κ)` into `Fin (d + k) → ℝ` for the augmented flow map. -/
def augmentedFlowMapInput {d k : ℕ} (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)) :
    Fin (d + k) → ℝ :=
  fun i ↦ if hd : i.val < d then (η : EuclideanSpace ℝ (Fin d)).ofLp ⟨i.val, hd⟩
    else κ.ofLp ⟨i.val - d, by omega⟩

theorem augmentedFlowMapInput_def {d k : ℕ} (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)) :
    augmentedFlowMapInput η κ = fun i ↦
      if hd : i.val < d then (η : EuclideanSpace ℝ (Fin d)).ofLp ⟨i.val, hd⟩
      else κ.ofLp ⟨i.val - d, by omega⟩ := rfl

/-- Flattened coordinate vector of `family.augmentedFlowMap M η κ` in `Fin ((M + 1) * d) → ℝ`. -/
def ParametricMFGFamily.augmentedFlowMapFlat {d k : ℕ} (family : ParametricMFGFamily d k) (M : ℕ)
    (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)) : Fin ((M + 1) * d) → ℝ :=
  fun idx ↦ (family.augmentedFlowMap M η κ (finProdFinEquiv.symm idx).1).ofLp
    (finProdFinEquiv.symm idx).2

theorem ParametricMFGFamily.augmentedFlowMapFlat_apply {d k : ℕ} (family : ParametricMFGFamily d k)
    (M : ℕ) (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)) (j : Fin (M + 1)) (r : Fin d) :
    family.augmentedFlowMapFlat M η κ (finProdFinEquiv (j, r)) =
      (family.augmentedFlowMap M η κ j).ofLp r := by
  simp [augmentedFlowMapFlat]

private def augDiagEncVec {d k : ℕ} (R : ℝ) : Fin (d + k) → ℝ :=
  fun i ↦ if i.val < d then 1 else (2 * R)⁻¹

private def augEncShiftVec {d k : ℕ} (κ₀ : EuclideanSpace ℝ (Fin k)) (R : ℝ) : Fin (d + k) → ℝ :=
  fun i ↦ if hd : i.val < d then 0 else (R - κ₀.ofLp ⟨i.val - d, by omega⟩) / (2 * R)

private def augEncode {d k : ℕ} (κ₀ : EuclideanSpace ℝ (Fin k)) (R : ℝ)
    (x : Fin (d + k) → ℝ) : Fin (d + k) → ℝ :=
  (Matrix.diagonal (augDiagEncVec (d := d) (k := k) R)).mulVec x + augEncShiftVec κ₀ R

private theorem augEncode_mem_unitCube {d k : ℕ} {κ₀ : EuclideanSpace ℝ (Fin k)} {R : ℝ}
    (hR : 0 < R) {η : ProbSimplex d} {κ : EuclideanSpace ℝ (Fin k)} (hκ : κ ∈ closedBall κ₀ R) :
    augEncode κ₀ R (augmentedFlowMapInput η κ) ∈ unitCube (d + k) := by
  intro i; simp only [augEncode, Pi.add_apply, Matrix.mulVec_diagonal, augDiagEncVec,
    augEncShiftVec, augmentedFlowMapInput]
  split_ifs with hd
  · rw [one_mul, add_zero]; exact ⟨η.nonneg _, η.le_one _⟩
  · let j : Fin k := ⟨i.val - d, by omega⟩
    have hdist₁ : |κ.ofLp j - κ₀.ofLp j| ≤ ‖κ - κ₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (κ - κ₀) j
    have hdist₂ : ‖κ - κ₀‖ ≤ R := by simpa [dist_eq_norm] using hκ
    have hdist : |κ.ofLp j - κ₀.ofLp j| ≤ R := hdist₁.trans hdist₂
    rw [← div_eq_inv_mul, ← add_div]
    have h2R : 0 < 2 * R := by positivity
    rw [abs_le] at hdist
    exact ⟨div_nonneg (by linarith) h2R.le, (div_le_one h2R).mpr (by linarith)⟩

/-- **ReLU approximation of the fixed-grid augmented flow map** (Appendix G): for `M ≥ 1`, `K ≥ 1`,
`W ≥ c * ((M + 1) * d) * K ^ ((2*(d+k)+1)/(2*(d+k)+2))`, and `L ≥ 2 * ⌈log (d + k)⌉₊ + 2`, there
exists `Ψ ∈ nnClass (d + k) ((M + 1) * d) W L K` uniformly approximating `family.augmentedFlowMap M`
at rate `O(K ^ (-1 / (d + k + 1)))`. -/
theorem ParametricMFGFamily.appx_augmentedFlowMap {d k : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family) {M : ℕ} (hM : 1 ≤ M) :
    ∃ c > 0, ∃ C > 0,
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {W L : ℕ},
        c * (((M + 1) * d : ℕ) : ℝ) *
            K ^ ((2 * ((d : ℝ) + (k : ℝ)) + 1) / (2 * ((d : ℝ) + (k : ℝ)) + 2)) ≤ (W : ℝ) →
        2 * ⌈Real.log ((d + k : ℕ) : ℝ)⌉₊ + 2 ≤ L →
        ∃ Ψ : ReLUNetwork (d + k) ((M + 1) * d) L, InNNClass Ψ W K ∧
          ∀ η : ProbSimplex d, ∀ κ ∈ family.paramSet, ∀ j : Fin (M + 1),
            ‖family.augmentedFlowMap M η κ j -
                WithLp.toLp 2 (fun r : Fin d ↦
                  Ψ.eval (augmentedFlowMapInput η κ) (finProdFinEquiv (j, r)))‖ ≤
              C * K ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 1)) := by
  by_cases hne : family.paramSet.Nonempty
  swap
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun {K} hK {W L} _ _ ↦
      ⟨zeroNetwork (d + k) ((M + 1) * d) L, zeroNetwork_inNNClass _ _ _ _ (by linarith),
        fun _ κ hκ ↦ absurd ⟨κ, hκ⟩ hne⟩⟩
  have hT_pos : 0 < family.horizon := hreg.2.1
  obtain ⟨κ₀, R, B_ext, Φ_ext, _, hR_pos, hB_pos, hball, hΦ_eq, hΦ_bdd, hΦ_lip, _⟩ :=
    exists_lipschitz_cube_extension hreg hne
  let liftZ (j : Fin (M + 1)) (z : Fin (d + k) → ℝ) : Fin (d + k + 1) → ℝ :=
    fun i ↦ if h0 : i.val = 0 then discreteTimeGrid family.horizon M j / family.horizon
      else z ⟨i.val - 1, by omega⟩
  let g (idx : Fin ((M + 1) * d)) (z : Fin (d + k) → ℝ) : ℝ :=
    (Φ_ext (liftZ (finProdFinEquiv.symm idx).1 z)).ofLp (finProdFinEquiv.symm idx).2
  have hdk1 : 1 ≤ d + k := by have := Nat.pos_of_ne_zero (NeZero.ne d); omega
  obtain ⟨c, hc, C₀, hC₀, happ⟩ := exists_affine_relu_approx (n := d + k) (m := (M + 1) * d) hdk1
    (Matrix.diagonal (augDiagEncVec (d := d) (k := k) R)) (augEncShiftVec (d := d) (k := k) κ₀ R)
    hB_pos g (fun idx z ↦ hΦ_bdd _ _) fun idx z₁ z₂ ↦ by
      refine (hΦ_lip _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hB_pos.le)
      refine (fold_max_zero_le_iff _ _).mpr ⟨fold_max_zero_nonneg _ _, fun i ↦ ?_⟩
      dsimp only [liftZ]; split_ifs with h0
      · rw [sub_self, abs_zero]; exact fold_max_zero_nonneg _ _
      · exact le_fold_max_zero (fun q ↦ |z₁ q - z₂ q|) ⟨i.val - 1, by omega⟩
  have hlift_eq : ∀ (j : Fin (M + 1)) (η : ProbSimplex d) (κ : EuclideanSpace ℝ (Fin k)),
      liftZ j (augEncode κ₀ R (augmentedFlowMapInput η κ)) =
        encodeRaw family.horizon κ₀ R (flowMapInput (discreteTimeGrid family.horizon M j) η κ) := by
    intro j η κ; ext i
    simp only [liftZ, augEncode, encodeRaw, encMat, augDiagEncVec, augEncShiftVec, encShiftVec,
      augmentedFlowMapInput, flowMapInput, Pi.add_apply, Matrix.mulVec_diagonal]
    by_cases h0 : i.val = 0
    · simp [h0, div_eq_inv_mul]
    · by_cases hd : i.val < d + 1
      · have hlt : i.val - 1 < d := by omega
        simp [h0, hd, hlt]
      · have hlt : ¬ i.val - 1 < d := by omega
        have hidx : (⟨i.val - 1 - d, by omega⟩ : Fin k) = ⟨i.val - (d + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [h0, hd, hlt, ↓reduceDIte, ↓reduceIte, hidx]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨c, hc, Real.sqrt (d : ℝ) * C₀, mul_pos (Real.sqrt_pos.mpr hd_pos) hC₀, ?_⟩
  intro K hK W L hW hL
  have hα_eq : (2 * ((d + k : ℕ) : ℝ) + 1) / (2 * ((d + k : ℕ) : ℝ) + 2) =
      (2 * ((d : ℝ) + (k : ℝ)) + 1) / (2 * ((d : ℝ) + (k : ℝ)) + 2) := by push_cast; ring
  have hpow_eq : -(1 : ℝ) / (((d + k : ℕ) : ℝ) + 1) =
      -(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 1) := by push_cast; ring
  obtain ⟨Ψ, hΨ_in, hΨ_err⟩ := happ hK (by rwa [hα_eq]) hL
  refine ⟨Ψ, hΨ_in, fun η κ hκ j ↦ ?_⟩
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hbd := norm_le_sqrt_mul_of_abs_ofLp_le
    (v := family.augmentedFlowMap M η κ j -
      WithLp.toLp 2 (fun r : Fin d ↦ Ψ.eval (augmentedFlowMapInput η κ) (finProdFinEquiv (j, r))))
    (B := C₀ * K ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 1))) (by positivity) fun r ↦ by
      let idx := finProdFinEquiv (j, r)
      have hx_dom :=
        flowMapInput_mem_flowMapDomainSet (discreteTimeGrid_mem_Icc hT_pos.le hM j) η hκ
      have hflow : (family.augmentedFlowMap M η κ j).ofLp r =
          g idx (augEncode κ₀ R (augmentedFlowMapInput η κ)) := by
        dsimp only [g, idx]
        rw [Equiv.symm_apply_apply, hlift_eq, hΦ_eq _ hx_dom, family.flowMapRaw_flowMapInput]; rfl
      change |(family.augmentedFlowMap M η κ j).ofLp r - Ψ.eval (augmentedFlowMapInput η κ) idx| ≤ _
      rw [hflow, ← hpow_eq]
      exact hΨ_err (augmentedFlowMapInput η κ) (augEncode_mem_unitCube hR_pos (hball hκ)) idx
  exact hbd.trans_eq (by ring)


end Papers.arxiv_2602_13169
