module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2605_08170.McShaneNetwork

/-!
# Explicit `O(δ^{-N})` ReLU Approximation of Lipschitz Functions on Cubes

This module formalizes the finite-dimensional ReLU Lipschitz approximation lemma invoked in
Section 4 (, Theorem 3 Step 4, `main.tex:297-308`) of Nicole Hao,
*Quantitative Sobolev Approximation Bounds for Neural Operators with Empirical Validation on
Burgers' Equation* (`arXiv:2605.08170v2`) under standard Lean axioms.

Using the constant-width `O(N)` serial running-max McShane–Whitney ReLU architecture `serialMaxNet`
from `McShaneNetwork.lean` over a uniform axis-aligned grid of `(m + 1)^N` points in `[-B, B]^N`,
we construct explicit ReLU neural networks approximating any `L`-Lipschitz scalar or vector-valued
function on `[-B, B]^N` to uniform accuracy `< δ` with `O(δ^{-N})` parameters.

## Main declarations

* `Papers.arxiv_2605_08170.exists_relu_approx_lipschitz_cube`: scalar `O(δ^{-N})` ReLU
  approximation of `L`-Lipschitz functions on `[-B, B]^N`.
* `Papers.arxiv_2605_08170.exists_relu_multi_approx_lipschitz_cube`: vector-valued `O(δ^{-N})`
  ReLU approximation on `[-B, B]^N`.

## Source correspondence

* Section 4 (, Theorem 3 Step 4, `main.tex:297-308`, finite-
  dimensional ReLU approximation of Lipschitz coordinate maps `g_j` on compact subsets of `ℝ^N`):
  `exists_relu_approx_lipschitz_cube`, `exists_relu_multi_approx_lipschitz_cube`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open Bornology Filter MeasureTheory Metric Set TopologicalSpace NeuralNetwork
open scoped ENNReal InnerProductSpace NNReal Topology

section CubeLipschitzApproximation

/-- Uniform 1D grid coordinate in `[-B, B]` for `j : Fin (m + 1)`. -/
private def gridCoord (B : ℝ) (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  -B + (2 * (j.1 : ℝ) + 1) * (B / ((m : ℝ) + 1))

private lemma abs_gridCoord_le {B : ℝ} (hB : 0 ≤ B) (m : ℕ) (j : Fin (m + 1)) :
    |gridCoord B m j| ≤ B := by
  dsimp [gridCoord]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hj1 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  have hj2 : (j.1 : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast j.2
  have h1 : 0 ≤ (2 * (j.1 : ℝ) + 1) * (B / ((m : ℝ) + 1)) :=
    mul_nonneg (by positivity) (div_nonneg hB hm1.le)
  have h2 : (2 * (j.1 : ℝ) + 1) * (B / ((m : ℝ) + 1)) ≤ 2 * B := by
    rw [← mul_div_assoc, div_le_iff₀ hm1]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

private lemma exists_gridCoord_close {B : ℝ} (hB : 0 ≤ B) (m : ℕ) {t : ℝ}
    (ht1 : -B ≤ t) (ht2 : t ≤ B) :
    ∃ j : Fin (m + 1), |t - gridCoord B m j| ≤ 2 * B / ((m : ℝ) + 1) := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · refine ⟨⟨0, Nat.zero_lt_succ m⟩, ?_⟩
    have ht0 : t = 0 := by linarith
    simp [gridCoord, ht0]
  · have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let u : ℝ := (t + B) * ((m : ℝ) + 1) / (2 * B)
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hm1.le) (by positivity)
    have hu_le : u ≤ (m : ℝ) + 1 := by
      dsimp [u]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    let k : ℕ := min m ⌊u⌋₊
    have hk_lt : k < m + 1 := Nat.lt_succ_of_le (Nat.min_le_left m ⌊u⌋₊)
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    have hdiff : t - gridCoord B m ⟨k, hk_lt⟩ =
        (B / ((m : ℝ) + 1)) * (2 * u - (2 * (k : ℝ) + 1)) := by
      dsimp [gridCoord, u]
      field_simp [hBpos.ne', hm1.ne']
      ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hBpos hm1)]
    have habs_le : |2 * u - (2 * (k : ℝ) + 1)| ≤ 2 := by
      by_cases hfl : ⌊u⌋₊ ≤ m
      · have hk_eq : (k : ℝ) = (⌊u⌋₊ : ℝ) := by simp [k, Nat.min_eq_right hfl]
        rw [hk_eq]
        have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nn
        have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
        rw [abs_le]
        constructor <;> linarith
      · have hm_lt_fl : m + 1 ≤ ⌊u⌋₊ := Nat.not_le.mp hfl
        have hk_eq : (k : ℝ) = (m : ℝ) := by
          simp [k, Nat.min_eq_left (show m ≤ ⌊u⌋₊ by omega)]
        rw [hk_eq]
        have h1 : (m : ℝ) + 1 ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hm_lt_fl
        have h2 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nn
        rw [abs_le]
        constructor <;> linarith
    have hpos_div : 0 ≤ B / ((m : ℝ) + 1) := div_nonneg hBpos.le hm1.le
    calc (B / ((m : ℝ) + 1)) * |2 * u - (2 * (k : ℝ) + 1)|
        ≤ (B / ((m : ℝ) + 1)) * 2 := mul_le_mul_of_nonneg_left habs_le hpos_div
      _ = 2 * B / ((m : ℝ) + 1) := by ring

/-- Explicit scalar McShane–Whitney cube approximation network. -/
private def cubeApproxNet1D (N : ℕ) (B δ : ℝ) (L : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) : ANN :=
  let m : ℕ := Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) / δ)
  let K : ℕ := Fintype.card (Fin N → Fin (m + 1))
  have hK_pos : 0 < K := by
    have : K = (m + 1) ^ N := by simp [K]
    rw [this]
    exact Nat.pow_pos (Nat.succ_pos m)
  let eqv : Fin K ≃ (Fin N → Fin (m + 1)) := (Fintype.equivFin (Fin N → Fin (m + 1))).symm
  let gridPt : Fin K → (Fin N → ℝ) := fun idx i ↦ gridCoord B m (eqv idx i)
  let p₀ : Fin N → ℝ := gridPt ⟨0, hK_pos⟩
  let c₀ : ℝ := f (WithLp.toLp 2 p₀)
  let c_init : ℝ := c₀ - 4 * (L : ℝ) * (N : ℝ) * B
  let restList : List ((Fin N → ℝ) × ℝ) :=
    (List.finRange K).tail.map fun idx ↦ (gridPt idx, f (WithLp.toLp 2 (gridPt idx)))
  serialMaxNet N (L : ℝ) c_init p₀ c₀ restList

private lemma inDim_cubeApproxNet1D (N : ℕ) (B δ : ℝ) (L : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    (cubeApproxNet1D N B δ L f).inDim = N :=
  inDim_serialMaxNet N _ _ _ _ _

private lemma outDim_cubeApproxNet1D (N : ℕ) (B δ : ℝ) (L : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    (cubeApproxNet1D N B δ L f).outDim = 1 :=
  outDim_serialMaxNet N _ _ _ _ _

private lemma length_cubeApproxNet1D (N : ℕ) (B δ : ℝ) (L : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    (cubeApproxNet1D N B δ L f).length =
      2 * ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) / δ) + 1) ^ N - 1) + 4 := by
  dsimp [cubeApproxNet1D]
  rw [length_serialMaxNet]
  simp

private lemma dims_cubeApproxNet1D_eq (N : ℕ) (B δ : ℝ) (L : ℝ≥0)
    (f g : EuclideanSpace ℝ (Fin N) → ℝ) :
    (cubeApproxNet1D N B δ L f).dims = (cubeApproxNet1D N B δ L g).dims := by
  dsimp [cubeApproxNet1D]
  exact dims_serialMaxNet_eq (by simp)

private lemma list_finRange_eq_cons_tail {K : ℕ} (hK : 0 < K) :
    List.finRange K = ⟨0, hK⟩ :: (List.finRange K).tail := by
  rcases Nat.exists_eq_succ_of_ne_zero hK.ne' with ⟨K', rfl⟩
  simp [List.finRange_succ]

private lemma cubeApproxNet1D_spec
    {N : ℕ} {B δ : ℝ} (L : ℝ≥0) (hB : 0 ≤ B) (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : LipschitzWith L f) :
    (∀ x : Fin N → ℝ, (∀ i : Fin N, |x i| ≤ B) →
      |f (WithLp.toLp 2 x) -
        (cubeApproxNet1D N B δ L f).realizeAt relu
          (inDim_cubeApproxNet1D N B δ L f) (outDim_cubeApproxNet1D N B δ L f) x (0 : Fin 1)| < δ) ∧
    ((cubeApproxNet1D N B δ L f).paramCount : ℝ) ≤
      28 * ((N : ℝ) + 1) ^ 2 *
        ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) / δ) : ℝ) + 1) ^ N := by
  have hf_norm : ∀ x y : EuclideanSpace ℝ (Fin N), |f x - f y| ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y
    simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul x y
  let m : ℕ := Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) / δ)
  let K : ℕ := Fintype.card (Fin N → Fin (m + 1))
  have hK_card : K = (m + 1) ^ N := by simp [K]
  have hK_pos : 0 < K := by
    rw [hK_card]
    exact Nat.pow_pos (Nat.succ_pos m)
  let eqv : Fin K ≃ (Fin N → Fin (m + 1)) := (Fintype.equivFin (Fin N → Fin (m + 1))).symm
  let gridPt : Fin K → (Fin N → ℝ) := fun idx i ↦ gridCoord B m (eqv idx i)
  let p₀ : Fin N → ℝ := gridPt ⟨0, hK_pos⟩
  let c₀ : ℝ := f (WithLp.toLp 2 p₀)
  let c_init : ℝ := c₀ - 4 * (L : ℝ) * (N : ℝ) * B
  let restList : List ((Fin N → ℝ) × ℝ) :=
    (List.finRange K).tail.map fun idx ↦ (gridPt idx, f (WithLp.toLp 2 (gridPt idx)))
  have hrest_len : restList.length = K - 1 := by
    simp [restList, List.length_tail]
  have hnet_eq : cubeApproxNet1D N B δ L f = serialMaxNet N (L : ℝ) c_init p₀ c₀ restList := rfl
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hreal_eq :
        (cubeApproxNet1D N B δ L f).realizeAt relu
          (inDim_cubeApproxNet1D N B δ L f) (outDim_cubeApproxNet1D N B δ L f) x (0 : Fin 1) =
        ((p₀, c₀) :: restList).foldl (fun acc pc ↦ max acc (mcShaneTent (L : ℝ) pc.1 pc.2 x))
          c_init :=
      realizeAt_serialMaxNet N (L : ℝ) c_init p₀ c₀ restList x
    rw [hreal_eq]
    have hfull_eq : ((p₀, c₀) :: restList) =
        (List.finRange K).map fun idx ↦ (gridPt idx, f (WithLp.toLp 2 (gridPt idx))) := by
      conv_rhs => rw [list_finRange_eq_cons_tail hK_pos]
      rfl
    have hc_init_le : c_init ≤ f (WithLp.toLp 2 x) := by
      have hp₀_bound : ∀ i : Fin N, |x i - p₀ i| ≤ 2 * B := fun i ↦ by
        have h1 := hx i
        have h2 : |p₀ i| ≤ B := abs_gridCoord_le hB m _
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
      have hsum_le : ∑ i : Fin N, |x i - p₀ i| ≤ (N : ℝ) * (2 * B) := by
        calc ∑ i : Fin N, |x i - p₀ i| ≤ ∑ _ : Fin N, (2 * B) :=
              Finset.sum_le_sum fun i _ ↦ hp₀_bound i
          _ = (N : ℝ) * (2 * B) := by simp
      have htent_le := mcShaneTent_le_of_lipschitz L.2 hf_norm p₀ x
      rw [mcShaneTent_eq_abs] at htent_le
      have hprod_le : (L : ℝ) * ∑ i : Fin N, |x i - p₀ i| ≤ (L : ℝ) * ((N : ℝ) * (2 * B)) :=
        mul_le_mul_of_nonneg_left hsum_le L.2
      dsimp [c_init, c₀]
      have h2B : (L : ℝ) * ((N : ℝ) * (2 * B)) ≤ 4 * (L : ℝ) * (N : ℝ) * B := by
        have : 0 ≤ (L : ℝ) * (N : ℝ) * B := by positivity
        nlinarith
      have hbound : (L : ℝ) * ∑ i, |x i - p₀ i| ≤ 4 * (L : ℝ) * (N : ℝ) * B :=
        hprod_le.trans h2B
      exact (sub_le_sub_left hbound _).trans htent_le
    have hupper : ((p₀, c₀) :: restList).foldl
        (fun acc pc ↦ max acc (mcShaneTent (L : ℝ) pc.1 pc.2 x)) c_init ≤
        f (WithLp.toLp 2 x) := by
      rw [hfull_eq]
      refine foldl_max_le_of_forall
        (fun pc : (Fin N → ℝ) × ℝ ↦ mcShaneTent (L : ℝ) pc.1 pc.2 x)
        (f (WithLp.toLp 2 x))
        ((List.finRange K).map fun idx ↦ (gridPt idx, f (WithLp.toLp 2 (gridPt idx))))
        c_init hc_init_le ?_
      intro pc hpc
      rcases List.mem_map.mp hpc with ⟨idx, _, rfl⟩
      exact mcShaneTent_le_of_lipschitz L.2 hf_norm (gridPt idx) x
    have hex_q : ∀ i : Fin N, ∃ j : Fin (m + 1), |x i - gridCoord B m j| ≤ 2 * B / ((m : ℝ) + 1) :=
      fun i ↦ exists_gridCoord_close hB m (abs_le.mp (hx i)).1 (abs_le.mp (hx i)).2
    choose q hq using hex_q
    let idx₀ : Fin K := eqv.symm q
    have hp_idx₀ : gridPt idx₀ = fun i ↦ gridCoord B m (q i) := by
      ext i; simp [gridPt, idx₀]
    have hmem_idx₀ : (gridPt idx₀, f (WithLp.toLp 2 (gridPt idx₀))) ∈ (p₀, c₀) :: restList := by
      rw [hfull_eq]
      exact List.mem_map.mpr ⟨idx₀, List.mem_finRange idx₀, rfl⟩
    have hlower : mcShaneTent (L : ℝ) (gridPt idx₀) (f (WithLp.toLp 2 (gridPt idx₀))) x ≤
        ((p₀, c₀) :: restList).foldl
          (fun acc pc ↦ max acc (mcShaneTent (L : ℝ) pc.1 pc.2 x)) c_init :=
      (le_foldl_max_of_mem (fun pc : (Fin N → ℝ) × ℝ ↦ mcShaneTent (L : ℝ) pc.1 pc.2 x)
        ((p₀, c₀) :: restList) c_init).2 _ hmem_idx₀
    have hclose_diff : f (WithLp.toLp 2 x) -
        mcShaneTent (L : ℝ) (gridPt idx₀) (f (WithLp.toLp 2 (gridPt idx₀))) x ≤
        2 * (L : ℝ) * (N : ℝ) * (2 * B / ((m : ℝ) + 1)) :=
      sub_mcShaneTent_le_of_close L.2 hf_norm fun i ↦ by rw [hp_idx₀]; exact hq i
    have hstep_lt : 2 * (L : ℝ) * (N : ℝ) * (2 * B / ((m : ℝ) + 1)) < δ := by
      have hnum_nn : 0 ≤ 4 * B * (L : ℝ) * (N : ℝ) := by positivity
      rcases eq_or_lt_of_le hnum_nn with hzero | hpos
      · have heq : 2 * (L : ℝ) * (N : ℝ) * (2 * B / ((m : ℝ) + 1)) =
            (4 * B * (L : ℝ) * (N : ℝ)) / ((m : ℝ) + 1) := by ring
        rw [heq, ← hzero, zero_div]
        exact hδ
      · have hceil : 4 * B * (L : ℝ) * (N : ℝ) / δ ≤ (m : ℝ) := Nat.le_ceil _
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hlt_m1 : 4 * B * (L : ℝ) * (N : ℝ) / δ < (m : ℝ) + 1 := by linarith
        have heq : 2 * (L : ℝ) * (N : ℝ) * (2 * B / ((m : ℝ) + 1)) =
            (4 * B * (L : ℝ) * (N : ℝ)) / ((m : ℝ) + 1) := by ring
        rw [heq, div_lt_iff₀ hm1_pos]
        have hmul := (div_lt_iff₀ hδ).mp hlt_m1
        linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hupper)]
    linarith
  · rw [hnet_eq]
    have hpc := paramCount_serialMaxNet_le N (L : ℝ) c_init p₀ c₀ restList
    have hlen_plus : restList.length + 1 = (m + 1) ^ N := by omega
    rw [hlen_plus] at hpc
    exact_mod_cast hpc

/-- **Explicit `O(δ^{-N})` ReLU Approximation of Lipschitz Functions on Cubes**:
for any `L`-Lipschitz scalar function `f : EuclideanSpace ℝ (Fin N) → ℝ`, box radius `B ≥ 0`,
and tolerance `δ > 0`, there exists a ReLU neural network `Φ : NeuralNetwork.ANN` with `inDim = N`,
`outDim = 1`, uniform error `< δ` on `[-B, B]^N`, and parameter count bounded by
`28 * (N + 1)^2 * (⌈4 B L N / δ⌉ + 1)^N` (`O(δ^{-N})` for `0 < δ ≤ 1`). -/
theorem exists_relu_approx_lipschitz_cube
    {N : ℕ} {B δ : ℝ} (L : ℝ≥0) (hB : 0 ≤ B) (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : LipschitzWith L f) :
    ∃ Φ : ANN, ∃ (hin : Φ.inDim = N) (hout : Φ.outDim = 1),
      Φ.length = 2 * ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) / δ) + 1) ^ N - 1) + 4 ∧
      (∀ x : Fin N → ℝ, (∀ i : Fin N, |x i| ≤ B) →
        |f (WithLp.toLp 2 x) - Φ.realizeAt relu hin hout x (0 : Fin 1)| < δ) ∧
      (Φ.paramCount : ℝ) ≤
        28 * ((N : ℝ) + 1) ^ 2 *
          ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) / δ) : ℝ) + 1) ^ N ∧
      (δ ≤ 1 → (Φ.paramCount : ℝ) ≤
        28 * ((N : ℝ) + 1) ^ 2 * (4 * B * (L : ℝ) * (N : ℝ) + 2) ^ N * δ ^ (-(N : ℝ))) := by
  obtain ⟨herr, hpc⟩ := cubeApproxNet1D_spec L hB hδ hf
  refine ⟨cubeApproxNet1D N B δ L f, inDim_cubeApproxNet1D N B δ L f,
    outDim_cubeApproxNet1D N B δ L f, length_cubeApproxNet1D N B δ L f, herr, hpc, ?_⟩
  intro hδ1
  let m : ℕ := Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) / δ)
  have hnonneg : 0 ≤ 4 * B * (L : ℝ) * (N : ℝ) / δ :=
    div_nonneg (by positivity) hδ.le
  have hm_lt : (m : ℝ) < 4 * B * (L : ℝ) * (N : ℝ) / δ + 1 := Nat.ceil_lt_add_one hnonneg
  have h1_le_inv : (1 : ℝ) ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hm1_le : (m : ℝ) + 1 ≤ (4 * B * (L : ℝ) * (N : ℝ) + 2) * δ⁻¹ := by
    have hdiv : 4 * B * (L : ℝ) * (N : ℝ) / δ = (4 * B * (L : ℝ) * (N : ℝ)) * δ⁻¹ :=
      div_eq_mul_inv _ _
    linarith
  have hpow_le : ((m : ℝ) + 1) ^ N ≤ (4 * B * (L : ℝ) * (N : ℝ) + 2) ^ N * δ ^ (-(N : ℝ)) := by
    calc ((m : ℝ) + 1) ^ N
        ≤ ((4 * B * (L : ℝ) * (N : ℝ) + 2) * δ⁻¹) ^ N :=
          pow_le_pow_left₀ (by positivity) hm1_le N
      _ = (4 * B * (L : ℝ) * (N : ℝ) + 2) ^ N * (δ⁻¹) ^ N := mul_pow _ _ N
      _ = (4 * B * (L : ℝ) * (N : ℝ) + 2) ^ N * δ ^ (-(N : ℝ)) := by
          rw [Real.rpow_neg hδ.le, Real.rpow_natCast, inv_pow]
  calc ((cubeApproxNet1D N B δ L f).paramCount : ℝ)
      ≤ 28 * ((N : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ N := hpc
    _ ≤ 28 * ((N : ℝ) + 1) ^ 2 * ((4 * B * (L : ℝ) * (N : ℝ) + 2) ^ N * δ ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = 28 * ((N : ℝ) + 1) ^ 2 * (4 * B * (L : ℝ) * (N : ℝ) + 2) ^ N * δ ^ (-(N : ℝ)) := by ring

private lemma paramCount_parallelizeConstInOut_le {M L d p : ℕ} (hpos : 1 ≤ L)
    (Φ : Fin M → ANN) (hL : ∀ k, (Φ k).length = L)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = p)
    (Φ₀ : ANN) (hL₀ : Φ₀.length = L)
    (hdim : ∀ k j, (Φ k).dimAt j = Φ₀.dimAt j) :
    (ANN.parallelizeConstInOut L d p Φ hL hin hout).paramCount ≤ M ^ 2 * Φ₀.paramCount := by
  set P := ANN.parallelizeConstInOut L d p Φ hL hin hout with hPdef
  have hP_len : P.length = L := ANN.length_parallelizeConstInOut hpos d p Φ hL hin hout
  have hP_dim : ∀ j ≤ L, P.dimAt j = M * Φ₀.dimAt j := fun j hj ↦ by
    rw [hPdef, ANN.dimAt_parallelizeConstInOut hpos d p Φ hL hin hout hj]
    simp [hdim]
  rw [ANN.paramCount_eq_sum_dimAt, ANN.paramCount_eq_sum_dimAt, hP_len, hL₀, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [hP_dim (k + 1) (by omega), hP_dim k (by omega)]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have h3 : M * Φ₀.dimAt k + 1 ≤ M * (Φ₀.dimAt k + 1) := by
      calc M * Φ₀.dimAt k + 1 ≤ M * Φ₀.dimAt k + M := Nat.add_le_add_left hM _
        _ = M * (Φ₀.dimAt k + 1) := by ring
    calc (M * Φ₀.dimAt (k + 1)) * (M * Φ₀.dimAt k + 1)
        ≤ (M * Φ₀.dimAt (k + 1)) * (M * (Φ₀.dimAt k + 1)) := Nat.mul_le_mul_left _ h3
      _ = M ^ 2 * (Φ₀.dimAt (k + 1) * (Φ₀.dimAt k + 1)) := by ring

private lemma paramCount_comp_extensionANN_le {N M : ℕ} (hM : 1 ≤ M) (Φ_par : ANN)
    (h : Φ_par.inDim = (ANN.extensionANN N M).outDim) :
    (Φ_par.comp (ANN.extensionANN N M) h).paramCount ≤ Φ_par.paramCount := by
  rw [ANN.paramCount_eq_sum_dimAt, ANN.paramCount_eq_sum_dimAt, ANN.length_comp,
    ANN.length_extensionANN]
  have hlen : Φ_par.length + 1 - 1 = Φ_par.length := by omega
  rw [hlen]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hdim1 : (Φ_par.comp (ANN.extensionANN N M) h).dimAt (k + 1) = Φ_par.dimAt (k + 1) := by
    rw [ANN.dimAt_comp_of_le Φ_par (ANN.extensionANN N M) h (by simp)]
    simp
  rw [hdim1]
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 1)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [ANN.dimAt_comp_of_lt Φ_par (ANN.extensionANN N M) h (by simp), ANN.dimAt_zero,
      ANN.inDim_extensionANN, ANN.dimAt_zero, h, ANN.outDim_extensionANN]
    exact Nat.le_mul_of_pos_left N hM
  · rw [ANN.dimAt_comp_of_le Φ_par (ANN.extensionANN N M) h (by simp; omega)]
    simp

/-- **Multi-Output `O(δ^{-N})` ReLU Approximation on Cubes**:
for any `L`-Lipschitz vector-valued map `F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)`,
box radius `B ≥ 0`, and tolerance `δ > 0`, there exists a ReLU neural network `Φ : ANN` with
`inDim = N` and `outDim = M` achieving uniform Euclidean error `< δ` on `[-B, B]^N` with
parameter count bounded by `2 * (M + 1)^2 * 28 * (N + 1)^2 * (⌈4 B L N (M + 1) / δ⌉ + 1)^N`. -/
theorem exists_relu_multi_approx_lipschitz_cube
    {N M : ℕ} {B δ : ℝ} (L : ℝ≥0) (hB : 0 ≤ B) (hδ : 0 < δ)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    (hF : LipschitzWith L F) :
    ∃ Φ : ANN, ∃ (hin : Φ.inDim = N) (hout : Φ.outDim = M),
      (∀ x : Fin N → ℝ, (∀ i : Fin N, |x i| ≤ B) →
        ‖F (WithLp.toLp 2 x) - WithLp.toLp 2 (Φ.realizeAt relu hin hout x)‖ < δ) ∧
      (Φ.paramCount : ℝ) ≤
        2 * ((M : ℝ) + 1) ^ 2 *
          (28 * ((N : ℝ) + 1) ^ 2 *
            ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) * ((M : ℝ) + 1) / δ) : ℝ) + 1) ^ N) := by
  let δ' : ℝ := δ / ((M : ℝ) + 1)
  have hδ' : 0 < δ' := by dsimp [δ']; positivity
  have hF_coord : ∀ j : Fin M, LipschitzWith L (fun x ↦ F x j) := by
    intro j
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have h1 : dist (F x j) (F y j) ≤ dist (F x) (F y) := PiLp.dist_apply_le _ _ j
    exact h1.trans (hF.dist_le_mul x y)
  let L_net : ℕ := 2 * ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) / δ') + 1) ^ N - 1) + 4
  let Φj : Fin M → ANN := fun j ↦ cubeApproxNet1D N B δ' L (fun x ↦ F x j)
  have hinj : ∀ j, (Φj j).inDim = N := fun j ↦ inDim_cubeApproxNet1D N B δ' L (fun x ↦ F x j)
  have houtj : ∀ j, (Φj j).outDim = 1 := fun j ↦ outDim_cubeApproxNet1D N B δ' L (fun x ↦ F x j)
  have hlenj : ∀ j, (Φj j).length = L_net := fun j ↦ length_cubeApproxNet1D N B δ' L (fun x ↦ F x j)
  have hspecj : ∀ j,
      (∀ x : Fin N → ℝ, (∀ i : Fin N, |x i| ≤ B) →
        |F (WithLp.toLp 2 x) j - (Φj j).realizeAt relu (hinj j) (houtj j) x (0 : Fin 1)| < δ') ∧
      (((Φj j).paramCount : ℝ) ≤
        28 * ((N : ℝ) + 1) ^ 2 *
          ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) / δ') : ℝ) + 1) ^ N) :=
    fun j ↦ cubeApproxNet1D_spec L hB hδ' (hF_coord j)
  let Φ_par : ANN := ANN.parallelizeConstInOut L_net N 1 Φj hlenj hinj houtj
  have hcomp_dim : Φ_par.inDim = (ANN.extensionANN N M).outDim := by
    rw [ANN.inDim_parallelizeConstInOut, ANN.outDim_extensionANN]
  let Φ : ANN := Φ_par.comp (ANN.extensionANN N M) hcomp_dim
  have hin : Φ.inDim = N := rfl
  have hout : Φ.outDim = M := by
    rw [ANN.outDim_comp, ANN.outDim_parallelizeConstInOut]
    simp
  refine ⟨Φ, hin, hout, ?_, ?_⟩
  · intro x hx
    have hnorm_le : ‖F (WithLp.toLp 2 x) - WithLp.toLp 2 (Φ.realizeAt relu hin hout x)‖ ≤
        ∑ j : Fin M, |F (WithLp.toLp 2 x) j - Φ.realizeAt relu hin hout x j| := by
      calc ‖F (WithLp.toLp 2 x) - WithLp.toLp 2 (Φ.realizeAt relu hin hout x)‖
          ≤ ∑ j : Fin M, |(F (WithLp.toLp 2 x) -
              WithLp.toLp 2 (Φ.realizeAt relu hin hout x)).ofLp j| := norm_euclid_le_sum_abs _
        _ = ∑ j : Fin M, |F (WithLp.toLp 2 x) j - Φ.realizeAt relu hin hout x j| := rfl
    have hcoord_eq : ∀ j : Fin M,
        Φ.realizeAt relu hin hout x j = (Φj j).realizeAt relu (hinj j) (houtj j) x (0 : Fin 1) := by
      intro j
      rw [ANN.realizeAt_apply]
      have hcast_in : castVec hin x = x := rfl
      rw [hcast_in]
      have hidx : j.cast hout.symm = finProdFinEquiv (j, (0 : Fin 1)) := by
        apply Fin.ext; simp [finProdFinEquiv_apply_val]
      change (Φ_par.comp (ANN.extensionANN N M) hcomp_dim).realize relu x (j.cast hout.symm) = _
      rw [hidx, ANN.realize_comp_extensionANN]
      have hcv : castVec hcomp_dim (concatVec fun _ : Fin M ↦ x) =
          concatVec fun _ : Fin M ↦ x := rfl
      rw [hcv]
      dsimp [Φ_par]
      rw [ANN.realize_parallelizeConstInOut, concatVec_apply]
      rfl
    have hsum_lt : ∑ j : Fin M, |F (WithLp.toLp 2 x) j - Φ.realizeAt relu hin hout x j| < δ := by
      calc ∑ j : Fin M, |F (WithLp.toLp 2 x) j - Φ.realizeAt relu hin hout x j|
          = ∑ j : Fin M, |F (WithLp.toLp 2 x) j -
              (Φj j).realizeAt relu (hinj j) (houtj j) x (0 : Fin 1)| := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hcoord_eq j]
        _ ≤ ∑ _ : Fin M, δ' := Finset.sum_le_sum fun j _ ↦ ((hspecj j).1 x hx).le
        _ = (M : ℝ) * (δ / ((M : ℝ) + 1)) := by simp [δ']
        _ < ((M : ℝ) + 1) * (δ / ((M : ℝ) + 1)) := by
            gcongr; linarith
        _ = δ := mul_div_cancel₀ _ (by positivity)
    exact hnorm_le.trans_lt hsum_lt
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · have hdim_succ : ∀ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) = 0 := fun k hk ↦ by
        rw [Finset.mem_range, ANN.length_comp, ANN.length_extensionANN] at hk
        have hi_ge : (ANN.extensionANN N 0).length ≤ k + 1 := by
          rw [ANN.length_extensionANN]; omega
        rw [ANN.dimAt_comp_of_le Φ_par (ANN.extensionANN N 0) hcomp_dim hi_ge]
        dsimp [Φ_par] at hk ⊢
        rw [ANN.length_parallelizeConstInOut (by omega : 1 ≤ L_net)] at hk
        rw [ANN.dimAt_parallelizeConstInOut (by omega : 1 ≤ L_net) N 1 Φj hlenj hinj houtj
          (by omega)]
        simp
      have hpc0 : Φ.paramCount = 0 := by
        rw [ANN.paramCount_eq_sum_dimAt]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [hdim_succ k hk, zero_mul]
      rw [hpc0, Nat.cast_zero]
      positivity
    · refine (Nat.cast_le.mpr (paramCount_comp_extensionANN_le hM Φ_par hcomp_dim)).trans ?_
      let j₀ : Fin M := ⟨0, hM⟩
      have hdim_eq : ∀ k i, (Φj k).dimAt i = (Φj j₀).dimAt i := fun k i ↦
        ANN.dimAt_eq_of_dims_eq (dims_cubeApproxNet1D_eq N B δ' L _ _) i
      have hpar_le := paramCount_parallelizeConstInOut_le (by omega : 1 ≤ L_net) Φj hlenj hinj
        houtj (Φj j₀) (hlenj j₀) hdim_eq
      have hdiv_eq : 4 * B * (L : ℝ) * (N : ℝ) / δ' =
          4 * B * (L : ℝ) * (N : ℝ) * ((M : ℝ) + 1) / δ := by
        dsimp [δ']
        field_simp [hδ.ne']
      have hpcj0 : ((Φj j₀).paramCount : ℝ) ≤
          28 * ((N : ℝ) + 1) ^ 2 *
            ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) * ((M : ℝ) + 1) / δ) : ℝ) + 1) ^ N := by
        simpa [hdiv_eq] using (hspecj j₀).2
      calc (Φ_par.paramCount : ℝ)
          ≤ ((M : ℝ) ^ 2) * ((Φj j₀).paramCount : ℝ) := by exact_mod_cast hpar_le
        _ ≤ 2 * ((M : ℝ) + 1) ^ 2 *
              (28 * ((N : ℝ) + 1) ^ 2 *
                ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) * ((M : ℝ) + 1) / δ) : ℝ) + 1) ^ N) := by
            have hM_le : ((M : ℝ) ^ 2) ≤ 2 * ((M : ℝ) + 1) ^ 2 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) M]
            exact mul_le_mul hM_le hpcj0 (Nat.cast_nonneg _) (by positivity)

end CubeLipschitzApproximation

end Papers.arxiv_2605_08170
