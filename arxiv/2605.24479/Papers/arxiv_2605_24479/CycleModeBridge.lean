/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24479.CycleInterpolation
public import Papers.arxiv_2605_24479.Defs
public import Papers.arxiv_2605_24479.RankOneSpectral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cycle Eigenbasis Variational Bounds and Piecewise-Sobolev First-Harmonic Bridge

Variational Rayleigh-quotient upper bounds (`\eqref{eq:lambda1_upper_for_later}`,
`\eqref{eq:lambda2_upper_for_later}`), orthogonal mode selection for `eigInc L 2` and `eigInc L 3`,
and the piecewise-linear-to-periodic-Sobolev harmonic projection bridge used in Appendix A.2 of
Jiarong Deng, Liu Chang, and Quanshun Yang, *Single-Chord Augmentation of Weighted Cycles for
Algebraic Connectivity and Network Coherence*.

## Main declarations (in `Papers.«arxiv-2605.24479»`)

- **Variational & eigenbasis bounds**: `algConn_weightedCycle_le_of_discParam`,
  `eigInc_two_weightedCycle_le_of_discParam`, `four_le_of_discParam_le`,
  `exists_unit_second_eigenvector_orth`, `exists_unit_orth_pair_le_eigInc_three`.
- **Piecewise-$H^1$ & first-harmonic identities**: `cycleInterpToSobolev_sub`,
  `shiftedSinMode_add_pi_div_two`, `norm_shiftedSinMode_toL2`, `norm_sq_constOne`,
  `sub_periodicMean_constOne`, `inner_periodicFluctProj_toL2`,
  `periodicGradEnergy_periodicFluctProj`, `periodicGradEnergy_smul`,
  `cycleInterp_linear_sobolev_id`, `norm_sq_firstHarmonicProj_add_perp`,
  `periodicGradEnergy_sub_mem_firstHarmonicSubspace_le`, `inner_sub_firstHarmonicProj_eq_zero`,
  `firstHarmonicProj_eq_inner_shiftedModes`, `orth_add_smul_norm_sq`, `orth_two_mode_norm_sq`,
  `norm_sq_firstHarmonicProj_shiftedModes`, `exists_phase_sign_of_firstHarmonicProj`.
-/

public section

open ElectricalNetwork Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2605_24479

/-! ### 1. Eigenbasis Variational Estimates and Sinusoidal Rayleigh Bounds -/

section EigenbasisVariational

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans <| Real.sqrt_sq_eq_abs a ▸ Real.sqrt_sq hb ▸ Real.sqrt_le_sqrt h

private lemma symm_dotProduct_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : Fin n → ℝ) : x ⬝ᵥ M.mulVec y = M.mulVec x ⬝ᵥ y := by
  have hT : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose]; conv_lhs => rw [← hT]

private lemma ascBasis_dot {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (i j : Fin n) : (ascEigenvectorBasis hL i).ofLp ⬝ᵥ (ascEigenvectorBasis hL j).ofLp =
      if i.val = j.val then 1 else 0 := by
  simpa [Fin.ext_iff] using dotProduct_ascEigenvectorBasis hL i j

private lemma dotProduct_ascBasis_linComb3 {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    (a₁ • (ascEigenvectorBasis hL ⟨i, hi⟩).ofLp + a₂ • (ascEigenvectorBasis hL ⟨j, hj⟩).ofLp +
        a₃ • (ascEigenvectorBasis hL ⟨k, hk⟩).ofLp) ⬝ᵥ
      (b₁ • (ascEigenvectorBasis hL ⟨i, hi⟩).ofLp + b₂ • (ascEigenvectorBasis hL ⟨j, hj⟩).ofLp +
        b₃ • (ascEigenvectorBasis hL ⟨k, hk⟩).ofLp) = a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    ascBasis_dot hL, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, ↓reduceIte]; ring

private lemma dotProduct_eq_sum_ascBasis {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (x y : Fin n → ℝ) : x ⬝ᵥ y = ∑ k : Fin n,
      ((ascEigenvectorBasis hL k).ofLp ⬝ᵥ x) * ((ascEigenvectorBasis hL k).ofLp ⬝ᵥ y) := by
  rw [← show ⟪(ascEigenvectorBasis hL).repr (WithLp.toLp 2 x),
      (ascEigenvectorBasis hL).repr (WithLp.toLp 2 y)⟫_ℝ = x ⬝ᵥ y by
    rw [LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp, dotProduct_comm], PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, mul_comm]

/-- A vector is orthogonal to the 0-th ascending Laplacian eigenvector of a connected resistor
network if and only if its entries sum to zero. -/
theorem ascBasis_zero_dotProduct_iff_sum_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {N : ResistorNetwork (Fin n)} (hconn : N.Connected) (x : Fin n → ℝ) :
    (ascEigenvectorBasis N.isHermitian_laplacianMatrix ⟨0, hn⟩).ofLp ⬝ᵥ x = 0 ↔
      ∑ i : Fin n, x i = 0 := by
  have hL := N.isHermitian_laplacianMatrix; let b₀ := (ascEigenvectorBasis hL ⟨0, hn⟩).ofLp
  obtain ⟨c₀, hc₀⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn b₀).mp (by
    rw [mulVec_ascEigenvectorBasis hL ⟨0, hn⟩, eigInc_zero_of_mulVec_one hn
      N.posSemidef_laplacianMatrix (N.laplacianMatrix_mulVec_const 1), zero_smul])
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by
    have h0 : b₀ ⬝ᵥ b₀ = 1 := by simp [b₀, ascBasis_dot]
    simp [dotProduct, hc₀, h] at h0
  simp only [b₀, dotProduct, hc₀, ← Finset.mul_sum, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hc₀_ne, Or.inr⟩

private lemma eigInc_le_rayleighQuotient_of_orth {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) {m : ℕ} {y : Fin n → ℝ} (hy : 0 < y ⬝ᵥ y)
    (horth : ∀ k : Fin n, k.val < m → (ascEigenvectorBasis hL k).ofLp ⬝ᵥ y = 0) :
    eigInc L m ≤ Matrix.rayleighQuotient L y := by
  rw [Matrix.rayleighQuotient_def, le_div_iff₀ hy, dotProduct_eq_sum_ascBasis hL y y,
    dotProduct_eq_sum_ascBasis hL y (L.mulVec y), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [symm_dotProduct_mulVec hL, mulVec_ascEigenvectorBasis hL k, smul_dotProduct, smul_eq_mul]
  by_cases hk : k.val < m
  · simp [horth k hk]
  · nlinarith [eigInc_mono hL (show m ≤ k.val by omega) k.isLt,
      sq_nonneg ((ascEigenvectorBasis hL k).ofLp ⬝ᵥ y)]

private lemma exists_unit_R2_orth (p q : ℝ) : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a * p + b * q = 0 := by
  by_cases h0 : p ^ 2 + q ^ 2 = 0
  · exact ⟨1, 0, by norm_num, by nlinarith [sq_nonneg p, sq_nonneg q]⟩
  · have hp : 0 < p ^ 2 + q ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    let R := Real.sqrt (p ^ 2 + q ^ 2); have hR : R ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    exact ⟨-q / R, p / R, by field_simp [hR]; rw [Real.sq_sqrt hp.le]; ring, by ring⟩

/-- Rayleigh upper bound on `algConn L` when `discParam c ≤ sinTestThreshold`. -/
theorem algConn_weightedCycle_le_of_discParam {n : ℕ} (hn : 3 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hδ : discParam c ≤ sinTestThreshold) :
    algConn (weightedCycleNetwork hn c hc).laplacianMatrix ≤
      meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + sinTestConst * discParam c) := by
  let _ : NeZero n := ⟨by omega⟩; have hbds := centeredSinTestVec_rayleigh_bounds hn hc hδ 0
  rw [algConn_def]; refine (eigInc_le_rayleighQuotient_of_orth
    (weightedCycleNetwork hn c hc).isHermitian_laplacianMatrix (by linarith [hbds.1]) fun k hk ↦ ?_
    ).trans hbds.2.2
  rw [show k = ⟨0, by omega⟩ from Fin.ext (Nat.lt_one_iff.mp hk),
    ascBasis_zero_dotProduct_iff_sum_eq_zero (by omega) (weightedCycleNetwork_connected hn c hc)]
  exact sum_centeredSinTestVec c 0

/-- Rayleigh upper bound on `eigInc L 2` when `discParam c ≤ sinTestThreshold`. -/
theorem eigInc_two_weightedCycle_le_of_discParam {n : ℕ} (hn : 3 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hδ : discParam c ≤ sinTestThreshold) :
    eigInc (weightedCycleNetwork hn c hc).laplacianMatrix 2 ≤
      meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + sinTestConst * discParam c) := by
  let _ : NeZero n := ⟨by omega⟩; set N := weightedCycleNetwork hn c hc
  have hL := N.isHermitian_laplacianMatrix
  obtain ⟨a, b, hab_sq, hab_orth⟩ := exists_unit_R2_orth
    ((ascEigenvectorBasis hL ⟨1, by omega⟩).ofLp ⬝ᵥ centeredSinTestVec c (Real.pi / 2))
    ((ascEigenvectorBasis hL ⟨1, by omega⟩).ofLp ⬝ᵥ centeredSinTestVec c 0)
  obtain ⟨ψ, r, hr_sq, hy_eq⟩ := exists_smul_centeredSinTestVec_of_linear_comb c a b
  rw [hab_sq] at hr_sq; have hbds := centeredSinTestVec_rayleigh_bounds hn hc hδ ψ
  let y := a • centeredSinTestVec c (Real.pi / 2) + b • centeredSinTestVec c 0
  have hy_ray : y ⬝ᵥ y = centeredSinTestVec c ψ ⬝ᵥ centeredSinTestVec c ψ ∧ Matrix.rayleighQuotient
      N.laplacianMatrix y = Matrix.rayleighQuotient N.laplacianMatrix (centeredSinTestVec c ψ) := by
    rw [show y = r • centeredSinTestVec c ψ from hy_eq, Matrix.rayleighQuotient_def,
      Matrix.rayleighQuotient_def, Matrix.mulVec_smul]; simp [← mul_assoc, ← sq, hr_sq]
  refine ((eigInc_le_rayleighQuotient_of_orth hL (by linarith [hbds.1, hy_ray.1]) fun k hk ↦ ?_
    ).trans_eq hy_ray.2).trans hbds.2.2
  rcases (by omega : k.val = 0 ∨ k.val = 1) with hk0 | hk1
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, ascBasis_zero_dotProduct_iff_sum_eq_zero
      (by omega) (weightedCycleNetwork_connected hn c hc)]
    simp [y, Finset.sum_add_distrib, ← Finset.mul_sum, sum_centeredSinTestVec]
  · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]
    simpa [y, dotProduct_add, dotProduct_smul, smul_eq_mul] using hab_orth

/-- `discParam c ≤ sinTestThreshold` forces `4 ≤ n` on a positive-conductance cycle. -/
theorem four_le_of_discParam_le {n : ℕ} (hn : 3 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hδ : discParam c ≤ sinTestThreshold) : 4 ≤ n := by
  let _ : NeZero n := ⟨by omega⟩
  have h1 : (n : ℝ)⁻¹ ≤ discParam c := by
    rw [discParam_def]; linarith [inv_natCast_le_maxEdgeRatio hc,
      relDiscrepancy_nonneg fun i ↦ (hc i).le]
  have hlt : (n : ℝ)⁻¹ < 1 / 4 := (h1.trans hδ).trans_lt (by
    rw [sinTestThreshold_def, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three])
  rw [inv_eq_one_div, div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)] at hlt
  exact_mod_cast (by linarith : (4 : ℝ) < (n : ℝ)).le

/-- Existence of a unit eigenvector for `eigInc L 2` orthogonal to a given unit Fiedler vector. -/
theorem exists_unit_second_eigenvector_orth {n : ℕ} (hn : 3 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) {u₁ : Fin n → ℝ}
    (hu₁_eig : (weightedCycleNetwork hn c hc).laplacianMatrix *ᵥ u₁ =
      algConn (weightedCycleNetwork hn c hc).laplacianMatrix • u₁) :
    let L := (weightedCycleNetwork hn c hc).laplacianMatrix
    ∃ u₂ : Fin n → ℝ, L *ᵥ u₂ = eigInc L 2 • u₂ ∧ u₂ ⬝ᵥ u₂ = 1 ∧ u₂ ⬝ᵥ u₁ = 0 := by
  intro L; have hL := (weightedCycleNetwork hn c hc).isHermitian_laplacianMatrix
  let v₁ := (ascEigenvectorBasis hL ⟨1, by omega⟩).ofLp
  let v₂ := (ascEigenvectorBasis hL ⟨2, by omega⟩).ofLp
  rcases eq_or_lt_of_le (eigInc_mono hL (by omega : 1 ≤ 2) (by omega)) with heq | hlt
  · obtain ⟨a, b, hab_sq, hab_orth⟩ := exists_unit_R2_orth (v₁ ⬝ᵥ u₁) (v₂ ⬝ᵥ u₁)
    refine ⟨a • v₁ + b • v₂, by simp only [L, v₁, v₂, Matrix.mulVec_add, Matrix.mulVec_smul,
        mulVec_ascEigenvectorBasis hL]; rw [← heq]; module, ?_,
      by simp [add_dotProduct, smul_dotProduct, hab_orth]⟩
    have h := dotProduct_ascBasis_linComb3 hL (by omega : 1 < n) (by omega : 2 < n)
      (by omega : 0 < n) (by omega) (by omega) (by omega) a b 0 a b 0
    simp only [zero_smul, add_zero, mul_zero] at h
    change (a • v₁ + b • v₂) ⬝ᵥ _ = 1; linarith [h, hab_sq]
  · refine ⟨v₂, mulVec_ascEigenvectorBasis hL ⟨2, by omega⟩, by simp [v₂, ascBasis_dot], ?_⟩
    have hbal : eigInc L 2 * (v₂ ⬝ᵥ u₁) = algConn L * (v₂ ⬝ᵥ u₁) := by
      rw [← smul_eq_mul, ← smul_dotProduct, ← mulVec_ascEigenvectorBasis hL ⟨2, by omega⟩,
        ← symm_dotProduct_mulVec hL v₂ u₁, hu₁_eig, dotProduct_smul, smul_eq_mul]
    exact (mul_eq_zero.mp (by rw [algConn_def] at hbal; linarith)).resolve_left
      (sub_ne_zero.mpr hlt.ne')

/-- Existence of a unit zero-sum vector orthogonal to two given vectors `u₁, u₂` in the span of
the first three nontrivial eigenmodes, satisfying `xᵀ L x ≤ eigInc L 3`. -/
theorem exists_unit_orth_pair_le_eigInc_three {n : ℕ} (hn : 4 ≤ n)
    {N : ResistorNetwork (Fin n)} (hconn : N.Connected) (u₁ u₂ : Fin n → ℝ) :
    let L := N.laplacianMatrix
    ∃ x : Fin n → ℝ, (∑ i : Fin n, x i = 0) ∧ x ⬝ᵥ x = 1 ∧
      x ⬝ᵥ u₁ = 0 ∧ x ⬝ᵥ u₂ = 0 ∧ x ⬝ᵥ L.mulVec x ≤ eigInc L 3 := by
  intro L; have hL := N.isHermitian_laplacianMatrix; let b := ascEigenvectorBasis hL
  let w₁ := (b ⟨1, by omega⟩).ofLp; let w₂ := (b ⟨2, by omega⟩).ofLp
  let w₃ := (b ⟨3, by omega⟩).ofLp
  let p₁ := w₁ ⬝ᵥ u₁; let p₂ := w₂ ⬝ᵥ u₁; let p₃ := w₃ ⬝ᵥ u₁
  let q₁ := w₁ ⬝ᵥ u₂; let q₂ := w₂ ⬝ᵥ u₂; let q₃ := w₃ ⬝ᵥ u₂
  obtain ⟨a₁, a₂, a₃, hpos, hp, hq⟩ : ∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ∧
      p₁ * a₁ + p₂ * a₂ + p₃ * a₃ = 0 ∧ q₁ * a₁ + q₂ * a₂ + q₃ * a₃ = 0 := by
    let d₁ := p₂ * q₃ - p₃ * q₂; let d₂ := p₃ * q₁ - p₁ * q₃; let d₃ := p₁ * q₂ - p₂ * q₁
    by_cases hd : 0 < d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2
    · exact ⟨d₁, d₂, d₃, hd, by ring, by ring⟩
    · have hd₃ : d₃ = 0 := by nlinarith [not_lt.mp hd, sq_nonneg d₁, sq_nonneg d₂, sq_nonneg d₃]
      by_cases hp12 : 0 < p₁ ^ 2 + p₂ ^ 2
      · exact ⟨-p₂, p₁, 0, by linarith, by ring, by dsimp [d₃] at hd₃; linarith⟩
      · obtain ⟨b₁, b₂, _, hb_q⟩ := exists_unit_R2_orth q₁ q₂
        exact ⟨b₁, b₂, 0, by linarith, by simp [(by nlinarith [sq_nonneg p₁, sq_nonneg p₂] :
          p₁ = 0), (by nlinarith [sq_nonneg p₁, sq_nonneg p₂] : p₂ = 0)], by linarith⟩
  let R := Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2); have hR : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  let c₁ := a₁ / R; let c₂ := a₂ / R; let c₃ := a₃ / R
  have hc : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 1 := by
    dsimp [c₁, c₂, c₃]; field_simp [hR]; rw [Real.sq_sqrt hpos.le]
  let x := c₁ • w₁ + c₂ • w₂ + c₃ • w₃
  have h123 := dotProduct_ascBasis_linComb3 hL (by omega : 1 < n) (by omega : 2 < n)
    (by omega : 3 < n) (by omega) (by omega) (by omega)
  refine ⟨x, (ascBasis_zero_dotProduct_iff_sum_eq_zero (by omega) hconn x).mp
      (by simp [x, dotProduct_add, dotProduct_smul, w₁, w₂, w₃, b, ascBasis_dot]),
    by change (c₁ • w₁ + c₂ • w₂ + c₃ • w₃) ⬝ᵥ _ = 1; linarith [h123 c₁ c₂ c₃ c₁ c₂ c₃, hc],
    by simp [x, add_dotProduct, smul_dotProduct, smul_eq_mul, c₁, c₂, c₃]
       field_simp [hR]; linarith,
    by simp [x, add_dotProduct, smul_dotProduct, smul_eq_mul, c₁, c₂, c₃]
       field_simp [hR]; linarith,
    ?_⟩
  have hLx : L.mulVec x = (c₁ * eigInc L 1) • w₁ + (c₂ * eigInc L 2) • w₂ +
      (c₃ * eigInc L 3) • w₃ := by
    simp only [x, w₁, w₂, w₃, b, L, Matrix.mulVec_add, Matrix.mulVec_smul,
      mulVec_ascEigenvectorBasis hL, smul_smul]
  have hdot : x ⬝ᵥ L.mulVec x =
      c₁ ^ 2 * eigInc L 1 + c₂ ^ 2 * eigInc L 2 + c₃ ^ 2 * eigInc L 3 := by
    rw [hLx]; linarith [h123 c₁ c₂ c₃ (c₁ * eigInc L 1) (c₂ * eigInc L 2) (c₃ * eigInc L 3)]
  have hm13 := mul_le_mul_of_nonneg_left (eigInc_mono hL (by omega : 1 ≤ 3) (by omega))
    (sq_nonneg c₁)
  have hm23 := mul_le_mul_of_nonneg_left (eigInc_mono hL (by omega : 2 ≤ 3) (by omega))
    (sq_nonneg c₂)
  have hsum : c₁ ^ 2 * eigInc L 3 + c₂ ^ 2 * eigInc L 3 + c₃ ^ 2 * eigInc L 3 = eigInc L 3 := by
    rw [← add_mul, ← add_mul, hc, one_mul]
  linarith only [hdot, hm13, hm23, hsum]

end EigenbasisVariational

/-! ### 2. Piecewise-$H^1$ Sobolev Bridge, Fluctuation Projection, and First-Harmonic API -/

section PiecewiseSobolevBridge

private lemma periodicSobolev_ext_ae {S : ℝ} [hS : Fact (0 < S)]
    {u v : UnitAddTorus.PeriodicSobolev 1 S 1}
    (h : (u.toL2 : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] v.toL2) : u = v :=
  UnitAddTorus.PeriodicSobolev.val_injective <| by
    rw [← UnitAddTorus.PeriodicSobolev.toL2_apply, ← UnitAddTorus.PeriodicSobolev.toL2_apply,
      Lp.ext_iff]; exact (UnitAddTorus.ae_periodicBoxMeasure_iff hS.out).2 h

private lemma coeFn_toL2_linear2 {S : ℝ} [hS : Fact (0 < S)]
    {u₁ u₂ : UnitAddTorus.PeriodicSobolev 1 S 1} {f₁ f₂ : ℝ → ℝ}
    (h₁ : (u₁.toL2 : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] periodicCircleLift S f₁)
    (h₂ : (u₂.toL2 : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] periodicCircleLift S f₂) (a b : ℝ) :
    ((a • u₁ + b • u₂).toL2 : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      periodicCircleLift S (fun t ↦ a * f₁ t + b * f₂ t) := by
  have hae {p : UnitAddTorus (Fin 1) → Prop} :=
    UnitAddTorus.ae_periodicBoxMeasure_iff (p := p) hS.out
  rw [map_add, map_smul, map_smul]
  filter_upwards [hae.1 (Lp.coeFn_add (a • u₁.toL2) (b • u₂.toL2)),
    hae.1 (Lp.coeFn_smul a u₁.toL2), hae.1 (Lp.coeFn_smul b u₂.toL2), h₁, h₂]
    with z ha hs1 hs2 hz1 hz2
  let t := AddCircle.equivIco (1 : ℝ) 0 (z 0)
  have hl (f : ℝ → ℝ) : periodicCircleLift S f z = f (S * (t : ℝ)) := by
    rw [show z = fun _ ↦ ((t : ℝ) : UnitAddCircle) from funext fun i ↦
      (Subsingleton.elim i 0).symm ▸ (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)).symm,
      periodicCircleLift_coe _ (by simpa using t.2)]
  simp only [ha, hs1, hs2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz1, hz2, hl]

/-- Linearity of `cycleInterpToSobolev` with respect to subtraction. -/
theorem cycleInterpToSobolev_sub {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [Fact (0 < totalRes c)] (u v : Fin n → ℝ) :
    cycleInterpToSobolev hc u - cycleInterpToSobolev hc v = cycleInterpToSobolev hc (u - v) := by
  refine periodicSobolev_ext_ae ?_
  have h0 := coeFn_toL2_linear2 (coeFn_toL2_cycleInterpToSobolev hc u)
    (coeFn_toL2_cycleInterpToSobolev hc v) 1 (-1)
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at h0
  filter_upwards [h0, coeFn_toL2_cycleInterpToSobolev hc (u - v)] with z hz1 hz2
  rw [hz1, hz2]; simp only [periodicCircleLift_def]; congr 2; ext t
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg, ← Pi.sub_apply, cycleInterp_sub]

private lemma shiftedSinMode_eq (S φ : ℝ) [Fact (0 < S)] :
    shiftedSinMode S φ = Real.sqrt (2 / S) •
      (Real.cos φ • firstHarmonicSinMode S + Real.sin φ • firstHarmonicCosMode S) := rfl

private lemma shiftedCosMode_eq (S φ : ℝ) [Fact (0 < S)] :
    shiftedCosMode S φ = Real.sqrt (2 / S) •
      (Real.cos φ • firstHarmonicCosMode S - Real.sin φ • firstHarmonicSinMode S) := rfl

/-- Phase shift identity `shiftedSinMode S (φ + π / 2) = shiftedCosMode S φ`. -/
theorem shiftedSinMode_add_pi_div_two {S : ℝ} [Fact (0 < S)] (φ : ℝ) :
    shiftedSinMode S (φ + Real.pi / 2) = shiftedCosMode S φ := by
  simp only [shiftedSinMode_eq, shiftedCosMode_eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    neg_smul, add_comm, ← sub_eq_add_neg]

/-- Unit `L²` norm of `shiftedSinMode S φ`. -/
theorem norm_shiftedSinMode_toL2 {S : ℝ} [Fact (0 < S)] (φ : ℝ) :
    ‖(shiftedSinMode S φ).toL2‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), (orthonormal_shiftedModes (S := S) φ).1, Real.sqrt_one]

private lemma coeFn_toL2_shiftedSinMode (S φ : ℝ) [hS : Fact (0 < S)] :
    ((shiftedSinMode S φ).toL2 : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      periodicCircleLift S (fun t ↦ Real.sqrt (2 / S) * Real.sin (2 * Real.pi * t / S + φ)) := by
  have hmk {u : UnitAddTorus.PeriodicSobolev 1 S 1} (f f' : ℝ → ℝ)
      (hc : Continuous f) (hf' : Continuous f') (hp : f 0 = f S)
      (hd : ∀ t, HasDerivAt f (f' t) t)
      (hu : u = toPeriodicSobolev hc.continuousOn hp (hf'.intervalIntegrable 0 S)
        ((hf'.pow 2).intervalIntegrable 0 S) fun a b _ _ ↦
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
            (hf'.intervalIntegrable a b)).symm) :
      (u.toL2 : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] periodicCircleLift S f :=
    hu ▸ coeFn_toL2_toPeriodicSobolev hc.continuousOn hp _ _ _
  have hcos := hmk (u := firstHarmonicCosMode S) (fun t ↦ Real.cos (2 * Real.pi * t / S))
    (fun t ↦ -(2 * Real.pi / S) * Real.sin (2 * Real.pi * t / S)) (by fun_prop) (by fun_prop)
    (by simp [mul_div_cancel_right₀ _ hS.out.ne', Real.cos_two_pi]) (fun t ↦ by
      simpa [mul_comm, neg_mul, mul_div_assoc] using
        (((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const S).cos) rfl
  have hsin := hmk (u := firstHarmonicSinMode S) (fun t ↦ Real.sin (2 * Real.pi * t / S))
    (fun t ↦ (2 * Real.pi / S) * Real.cos (2 * Real.pi * t / S)) (by fun_prop) (by fun_prop)
    (by simp [mul_div_cancel_right₀ _ hS.out.ne', Real.sin_two_pi]) (fun t ↦ by
      simpa [mul_comm, mul_div_assoc] using
        (((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const S).sin) rfl
  have hlin := coeFn_toL2_linear2 hsin hcos (Real.sqrt (2 / S) * Real.cos φ)
    (Real.sqrt (2 / S) * Real.sin φ)
  rw [← smul_smul, ← smul_smul, ← smul_add] at hlin
  filter_upwards [hlin] with z hz
  change (Real.sqrt (2 / S) • (Real.cos φ • firstHarmonicSinMode S +
    Real.sin φ • firstHarmonicCosMode S)).toL2 z = _
  rw [hz]; simp only [periodicCircleLift_def]; congr 2; ext t; rw [Real.sin_add]; ring

/-- Squared `L²` norm, periodic gradient energy, and periodic mean of the constant-`1`
interpolant `cycleInterpToSobolev hc (fun _ ↦ 1)`. -/
theorem norm_sq_constOne {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [hS : Fact (0 < totalRes c)] :
    ‖(cycleInterpToSobolev hc (fun _ ↦ 1)).toL2‖ ^ 2 = totalRes c ∧
      UnitAddTorus.periodicGradEnergy 1 (totalRes c) (cycleInterpToSobolev hc (fun _ ↦ 1)) = 0 ∧
      UnitAddTorus.periodicMean (cycleInterpToSobolev hc (fun _ ↦ 1)).toL2 = 1 :=
  ⟨by rw [norm_sq_toL2_cycleInterpToSobolev, cycleInterp_const]; simp,
   by rw [periodicGradEnergy_cycleInterpToSobolev]; simp [cycleInterpDeriv_const],
   by rw [periodicMean_toL2_cycleInterpToSobolev, cycleInterp_const]; simp [hS.out.ne']⟩

/-- Subtracting the periodic mean times the constant-`1` interpolant yields `periodicFluctProj`. -/
theorem sub_periodicMean_constOne {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [hS : Fact (0 < totalRes c)] (u : UnitAddTorus.PeriodicSobolev 1 (totalRes c) 1) :
    u - UnitAddTorus.periodicMean u.toL2 • cycleInterpToSobolev hc (fun _ ↦ 1) =
      UnitAddTorus.periodicFluctProj 1 (totalRes c) 1 u := by
  let c1 := cycleInterpToSobolev hc (fun _ ↦ 1); have h0 := (norm_sq_constOne hc).2
  have hc1 (k : Fin 1 → ℤ) : UnitAddTorus.torusCosCoeff c1.val k = (if k = 0 then 1 else 0) ∧
      UnitAddTorus.torusSinCoeff c1.val k = 0 := by
    by_cases hk0 : k = 0
    · subst hk0; refine ⟨?_, UnitAddTorus.torusSinCoeff_zero _⟩
      rw [← UnitAddTorus.periodicMean_def, ← UnitAddTorus.PeriodicSobolev.toL2_apply, h0.2]; simp
    · have hle := le_hasSum (h0.1 ▸ UnitAddTorus.hasSum_periodicGradEnergy c1) k fun j _ ↦
        mul_nonneg (mul_nonneg (pow_nonneg hS.out.le 1) (UnitAddTorus.periodicFreqSq_nonneg _ j))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hsq := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp (le_antisymm
        (nonpos_of_mul_nonpos_right hle (mul_pos (pow_pos hS.out 1)
          (UnitAddTorus.periodicFreqSq_pos_of_ne_zero hS.out.ne' hk0))) (by positivity))
      simp only [sq_eq_zero_iff] at hsq; exact ⟨by simp [hk0, hsq.1], hsq.2⟩
  refine UnitAddTorus.PeriodicSobolev.val_injective (UnitAddTorus.eq_of_torusCoeff_eq_periodic
    hS.out (fun k ↦ ?_) (fun k ↦ ?_)) <;> simp only [UnitAddTorus.PeriodicSobolev.val_sub,
      UnitAddTorus.PeriodicSobolev.val_smul, UnitAddTorus.torusCosCoeff_sub_periodic hS.out,
      UnitAddTorus.torusSinCoeff_sub_periodic hS.out,
      UnitAddTorus.torusCosCoeff_smul_periodic hS.out,
      UnitAddTorus.torusSinCoeff_smul_periodic hS.out, UnitAddTorus.torusCosCoeff_periodicFluctProj,
      UnitAddTorus.torusSinCoeff_periodicFluctProj, UnitAddTorus.PeriodicSobolev.toL2_apply,
      UnitAddTorus.periodicMean_def]
  · rw [(hc1 k).1]; by_cases hk0 : k = 0 <;> simp [hk0]
  · rw [(hc1 k).2]; by_cases hk0 : k = 0 <;> simp [hk0, UnitAddTorus.torusSinCoeff_zero]

/-- `L²` inner product of fluctuation projections of two `PeriodicSobolev` functions. -/
theorem inner_periodicFluctProj_toL2 {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [Fact (0 < totalRes c)] (u v : UnitAddTorus.PeriodicSobolev 1 (totalRes c) 1) :
    ⟪(UnitAddTorus.periodicFluctProj 1 (totalRes c) 1 u).toL2,
        (UnitAddTorus.periodicFluctProj 1 (totalRes c) 1 v).toL2⟫_ℝ = ⟪u.toL2, v.toL2⟫_ℝ -
      totalRes c * UnitAddTorus.periodicMean u.toL2 * UnitAddTorus.periodicMean v.toL2 := by
  let c1 := cycleInterpToSobolev hc (fun _ ↦ 1)
  have horth (w : UnitAddTorus.PeriodicSobolev 1 (totalRes c) 1) :
      ⟪(UnitAddTorus.periodicFluctProj 1 (totalRes c) 1 w).toL2, c1.toL2⟫_ℝ = 0 := by
    rw [UnitAddTorus.toL2_periodicFluctProj, UnitAddTorus.inner_periodicFluctProjL2_left,
      ← UnitAddTorus.toL2_periodicFluctProj, ← sub_periodicMean_constOne hc c1,
      (norm_sq_constOne hc).2.2, one_smul, sub_self, map_zero, inner_zero_right]
  have hdec (w : UnitAddTorus.PeriodicSobolev 1 (totalRes c) 1) : w.toL2 =
      (UnitAddTorus.periodicFluctProj 1 (totalRes c) 1 w).toL2 +
        UnitAddTorus.periodicMean w.toL2 • c1.toL2 := by
    rw [← map_smul, ← map_add, ← sub_periodicMean_constOne hc w, sub_add_cancel]
  have h1 : ⟪c1.toL2, (UnitAddTorus.periodicFluctProj 1 (totalRes c) 1 v).toL2⟫_ℝ = 0 :=
    real_inner_comm _ c1.toL2 ▸ horth v
  have huv : ⟪u.toL2, v.toL2⟫_ℝ = ⟪(UnitAddTorus.periodicFluctProj 1 (totalRes c) 1 u).toL2,
      (UnitAddTorus.periodicFluctProj 1 (totalRes c) 1 v).toL2⟫_ℝ +
      totalRes c * UnitAddTorus.periodicMean u.toL2 * UnitAddTorus.periodicMean v.toL2 := by
    conv_lhs => rw [hdec u, hdec v]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, horth u, h1,
      real_inner_self_eq_norm_sq, show ‖c1.toL2‖ ^ 2 = totalRes c from (norm_sq_constOne hc).1]
    ring
  linarith only [huv]

/-- Periodic gradient energy is invariant under `periodicFluctProj`. -/
theorem periodicGradEnergy_periodicFluctProj {S : ℝ} [Fact (0 < S)]
    (u : UnitAddTorus.PeriodicSobolev 1 S 1) :
    UnitAddTorus.periodicGradEnergy 1 S (UnitAddTorus.periodicFluctProj 1 S 1 u) =
      UnitAddTorus.periodicGradEnergy 1 S u :=
  (UnitAddTorus.hasSum_periodicGradEnergy _).unique <|
    (UnitAddTorus.hasSum_periodicGradEnergy u).congr_fun fun k ↦ by
      rw [UnitAddTorus.torusCosCoeff_periodicFluctProj,
        UnitAddTorus.torusSinCoeff_periodicFluctProj]
      by_cases hk0 : k = 0 <;> simp [hk0, UnitAddTorus.periodicFreqSq_zero]

/-- Quadratic scaling of `periodicGradEnergy` under scalar multiplication. -/
theorem periodicGradEnergy_smul {S : ℝ} [hS : Fact (0 < S)] (a : ℝ)
    (u : UnitAddTorus.PeriodicSobolev 1 S 1) :
    UnitAddTorus.periodicGradEnergy 1 S (a • u) = a ^ 2 * UnitAddTorus.periodicGradEnergy 1 S u :=
  (UnitAddTorus.hasSum_periodicGradEnergy (a • u)).unique <|
    ((UnitAddTorus.hasSum_periodicGradEnergy u).mul_left (a ^ 2)).congr_fun fun k ↦ by
      rw [UnitAddTorus.PeriodicSobolev.val_smul, UnitAddTorus.torusCosCoeff_smul_periodic hS.out,
        UnitAddTorus.torusSinCoeff_smul_periodic hS.out]; ring

/-- `L²` norm identity and pointwise Sobolev supremum bound for linear combinations of a
piecewise-linear interpolant, constant `1`, and a shifted first-harmonic sine mode. -/
theorem cycleInterp_linear_sobolev_id {n : ℕ} [NeZero n] {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) [hS : Fact (0 < totalRes c)] (x : Fin n → ℝ) (α β γ θ : ℝ) :
    let S := totalRes c
    let h := fun t ↦
      α * cycleInterp hc x t + β + γ * Real.sqrt (2 / S) * Real.sin (2 * Real.pi * t / S + θ)
    let u := α • cycleInterpToSobolev hc x +
      β • cycleInterpToSobolev hc (fun _ ↦ 1) + γ • shiftedSinMode S θ
    ‖u.toL2‖ ^ 2 = ∫ t in (0 : ℝ)..S, (h t) ^ 2 ∧ ∀ t ∈ Icc (0 : ℝ) S, |h t| ≤
      S ^ (-(1 / 2 : ℝ)) * ‖u.toL2‖ +
        S ^ (1 / 2 : ℝ) * Real.sqrt (UnitAddTorus.periodicGradEnergy 1 S u) := by
  intro S h u
  let g₂ := fun t ↦ γ * Real.sqrt (2 / S) * (2 * Real.pi / S) * Real.cos (2 * Real.pi * t / S + θ)
  let h' := fun t ↦ α * cycleInterpDeriv c x t + g₂ t
  have hcont : ContinuousOn h (Icc 0 S) :=
    Continuous.continuousOn <| by have := continuous_cycleInterp hc x; dsimp [h]; fun_prop
  have hper : h 0 = h S := by
    dsimp [h]; rw [cycleInterp_periodic_endpoints hc x, mul_zero, zero_div, zero_add,
      mul_div_cancel_right₀ _ hS.out.ne', add_comm (2 * Real.pi) θ, Real.sin_add_two_pi]
  have hg₁ := (intervalIntegrable_cycleInterpDeriv c x 0 S).const_mul α
  have hg₂_c : Continuous g₂ := by dsimp [g₂]; fun_prop
  have hint := hg₁.add (hg₂_c.intervalIntegrable 0 S)
  have hint_sq : IntervalIntegrable (fun t ↦ (h' t) ^ 2) volume 0 S :=
    ((((intervalIntegrable_cycleInterpDeriv_sq c x 0 S).const_mul (α ^ 2)).add
      ((hg₁.mul_continuousOn hg₂_c.continuousOn).const_mul 2)).add
      ((hg₂_c.pow 2).intervalIntegrable 0 S)).congr_ae
      (Filter.Eventually.of_forall fun t ↦ by dsimp [h']; ring)
  have hftc : ∀ a b, a ∈ Icc (0 : ℝ) S → b ∈ Icc (0 : ℝ) S → h b - h a = ∫ t in a..b, h' t :=
    fun a b ha hb ↦ by
      have hd (t : ℝ) : HasDerivAt (fun u : ℝ ↦
          γ * Real.sqrt (2 / S) * Real.sin (2 * Real.pi * u / S + θ)) (g₂ t) t :=
        (((((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const S).add_const θ).sin.const_mul
          (γ * Real.sqrt (2 / S))).congr_deriv (by dsimp [g₂]; ring)
      rw [intervalIntegral.integral_add
          (hg₁.mono_set ((Set.uIcc_of_le hS.out.le).symm ▸ Set.uIcc_subset_Icc ha hb))
          (hg₂_c.intervalIntegrable a b), intervalIntegral.integral_const_mul,
        ← cycleInterp_ftc hc x ha hb, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hd t) (hg₂_c.intervalIntegrable a b)]; dsimp [h]; ring
  have hu_eq : toPeriodicSobolev hcont hper hint hint_sq hftc = u := by
    refine periodicSobolev_ext_ae ?_
    have h123 := coeFn_toL2_linear2 (coeFn_toL2_linear2 (coeFn_toL2_cycleInterpToSobolev hc x)
      (coeFn_toL2_cycleInterpToSobolev hc (fun _ ↦ 1)) α β) (coeFn_toL2_shiftedSinMode S θ) 1 γ
    rw [one_smul] at h123
    filter_upwards [coeFn_toL2_toPeriodicSobolev hcont hper hint hint_sq hftc, h123] with z hzf hzu
    rw [hzf, hzu]; simp only [periodicCircleLift_def, cycleInterp_const]; congr 2; ext t
    dsimp [h, S]; ring
  refine ⟨by rw [← hu_eq, norm_sq_toL2_toPeriodicSobolev], fun t ht ↦ ?_⟩
  have hsup := abs_le_periodic_sobolev_sup hS.out hcont hint hint_sq hftc t ht
  rwa [← norm_sq_toL2_toPeriodicSobolev hcont hper hint hint_sq hftc, Real.sqrt_sq (norm_nonneg _),
    ← periodicGradEnergy_toPeriodicSobolev hcont hper hint hint_sq hftc, hu_eq] at hsup

/-- Pythagorean decomposition `‖P_U g‖² + ‖g - P_U g‖² = ‖g‖²`. -/
theorem norm_sq_firstHarmonicProj_add_perp {S : ℝ} [Fact (0 < S)]
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) :
    ‖(firstHarmonicProj S g).toL2‖ ^ 2 + ‖(g - firstHarmonicProj S g).toL2‖ ^ 2 = ‖g.toL2‖ ^ 2 := by
  let p := (firstHarmonicSubspaceL2 S).starProjection g.toL2
  have horth : ⟪p, g.toL2 - p⟫_ℝ = 0 := real_inner_comm p (g.toL2 - p) ▸
    Submodule.starProjection_inner_eq_zero g.toL2 p (Submodule.starProjection_apply_mem _ _)
  rw [map_sub, ← starProjection_firstHarmonicSubspaceL2 g]; change ‖p‖ ^ 2 + ‖g.toL2 - p‖ ^ 2 = _
  conv_rhs => rw [← add_sub_cancel p g.toL2, ← real_inner_self_eq_norm_sq]
  rw [real_inner_add_add_self, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth]; ring

/-- Gradient energy bound when subtracting an element `ψ ∈ firstHarmonicSubspace S`. -/
theorem periodicGradEnergy_sub_mem_firstHarmonicSubspace_le {S : ℝ} [Fact (0 < S)]
    (g ψ : UnitAddTorus.PeriodicSobolev 1 S 1) (hψ : ψ ∈ firstHarmonicSubspace S) :
    UnitAddTorus.periodicGradEnergy 1 S (g - ψ) ≤
      UnitAddTorus.periodicGradEnergy 1 S (g - firstHarmonicProj S g) +
        (2 * Real.pi / S) ^ 2 * ‖(g - ψ).toL2‖ ^ 2 := by
  have hproj_ψ : firstHarmonicProj S ψ = ψ :=
    (starProjection_firstHarmonicSubspace ψ).symm ▸ Submodule.starProjection_eq_self_iff.mpr hψ
  have hsplit := periodicGradEnergy_sub_firstHarmonicProj (g - ψ)
  rw [show g - ψ - firstHarmonicProj S (g - ψ) = g - firstHarmonicProj S g by
    rw [map_sub, hproj_ψ]; abel] at hsplit
  have hnorm_le : ‖(firstHarmonicProj S (g - ψ)).toL2‖ ^ 2 ≤ ‖(g - ψ).toL2‖ ^ 2 := by
    rw [← starProjection_firstHarmonicSubspaceL2 (g - ψ)]
    exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2
  linarith [mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg (2 * Real.pi / S))]

/-- The projection residual `g - P_U g` is `L²`-orthogonal to every `w ∈ firstHarmonicSubspace S`.
-/
theorem inner_sub_firstHarmonicProj_eq_zero {S : ℝ} [Fact (0 < S)]
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) {w : UnitAddTorus.PeriodicSobolev 1 S 1}
    (hw : w ∈ firstHarmonicSubspace S) : ⟪(g - firstHarmonicProj S g).toL2, w.toL2⟫_ℝ = 0 := by
  rw [map_sub, ← starProjection_firstHarmonicSubspaceL2 g]
  obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hw
  refine Submodule.starProjection_inner_eq_zero g.toL2 w.toL2 ?_
  rw [← hc, map_add, map_smul, map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Expansion of `firstHarmonicProj S g` in the orthonormal rotated basis
`{shiftedSinMode S φ, shiftedCosMode S φ}`. -/
theorem firstHarmonicProj_eq_inner_shiftedModes {S : ℝ} [Fact (0 < S)] (φ : ℝ)
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) :
    firstHarmonicProj S g = ⟪g.toL2, (shiftedSinMode S φ).toL2⟫_ℝ • shiftedSinMode S φ +
      ⟪g.toL2, (shiftedCosMode S φ).toL2⟫_ℝ • shiftedCosMode S φ := by
  let ψs := shiftedSinMode S φ; let ψc := shiftedCosMode S φ
  obtain ⟨hs_sq, hc_sq, hsc⟩ := orthonormal_shiftedModes (S := S) φ
  have hcs : ⟪ψc.toL2, ψs.toL2⟫_ℝ = 0 := real_inner_comm ψs.toL2 ψc.toL2 ▸ hsc
  let r := Real.sqrt (2 / S); have hS_pos : 0 < S := Fact.out
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1s : r • firstHarmonicSinMode S = Real.cos φ • ψs - Real.sin φ • ψc := by
    rw [← mul_one r, ← Real.cos_sq_add_sin_sq φ]
    simp only [ψs, ψc, shiftedSinMode_eq, shiftedCosMode_eq, r]; module
  have h1c : r • firstHarmonicCosMode S = Real.sin φ • ψs + Real.cos φ • ψc := by
    rw [← mul_one r, ← Real.cos_sq_add_sin_sq φ]
    simp only [ψs, ψc, shiftedSinMode_eq, shiftedCosMode_eq, r]; module
  let c₀ := 2 * UnitAddTorus.torusCosCoeff g.val (fun _ ↦ 1)
  let s₀ := -(2 * UnitAddTorus.torusSinCoeff g.val (fun _ ↦ 1))
  have hcs₀ : firstHarmonicProj S g = c₀ • firstHarmonicCosMode S + s₀ • firstHarmonicSinMode S :=
    firstHarmonicProj_eq_smul_add_smul g
  let a := c₀ * r⁻¹ * Real.sin φ + s₀ * r⁻¹ * Real.cos φ
  let b := c₀ * r⁻¹ * Real.cos φ - s₀ * r⁻¹ * Real.sin φ
  have hab : firstHarmonicProj S g = a • ψs + b • ψc := by
    rw [hcs₀, show firstHarmonicCosMode S = r⁻¹ • (Real.sin φ • ψs + Real.cos φ • ψc) by
        rw [← h1c, smul_smul, inv_mul_cancel₀ hr, one_smul],
      show firstHarmonicSinMode S = r⁻¹ • (Real.cos φ • ψs - Real.sin φ • ψc) by
        rw [← h1s, smul_smul, inv_mul_cancel₀ hr, one_smul]]
    dsimp [a, b]; module
  have hdot {w₀ w₁ : UnitAddTorus.PeriodicSobolev 1 S 1} (hw₀ : w₀ ∈ firstHarmonicSubspace S)
      (hw01 : ⟪w₁.toL2, w₀.toL2⟫_ℝ = 0) (hw00 : ‖w₀.toL2‖ ^ 2 = 1) (c₁ c₂ : ℝ)
      (hp : firstHarmonicProj S g = c₁ • w₀ + c₂ • w₁) : c₁ = ⟪g.toL2, w₀.toL2⟫_ℝ := by
    have h0 := inner_sub_firstHarmonicProj_eq_zero g hw₀
    rw [map_sub, inner_sub_left, sub_eq_zero, hp, map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw00, hw01,
      mul_one, mul_zero, add_zero] at h0; exact h0.symm
  rw [hab, hdot (shiftedSinMode_mem φ) hcs hs_sq a b hab,
    hdot (shiftedCosMode_mem φ) hsc hc_sq b a (hab.trans (add_comm _ _))]

/-- Pythagoras identity `‖h + a • e‖² = a² + ‖h‖²` for unit `e` orthogonal to `h`. -/
theorem orth_add_smul_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e h : E} (hee : ‖e‖ ^ 2 = 1) (hhe : ⟪h, e⟫_ℝ = 0) (a : ℝ) :
    ‖h + a • e‖ ^ 2 = a ^ 2 + ‖h‖ ^ 2 := by
  have heh : ⟪e, h⟫_ℝ = 0 := real_inner_comm h e ▸ hhe
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hee, hhe, heh]; ring

/-- Pythagoras identity `‖h + a • e₁ + b • e₂‖² = a² + b² + ‖h‖²` for orthonormal `e₁, e₂ ⊥ h`. -/
theorem orth_two_mode_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ h : E} (h11 : ‖e₁‖ ^ 2 = 1) (h22 : ‖e₂‖ ^ 2 = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    (hh1 : ⟪h, e₁⟫_ℝ = 0) (hh2 : ⟪h, e₂⟫_ℝ = 0) (a b : ℝ) :
    ‖h + a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 + ‖h‖ ^ 2 := by
  have h12' : ⟪h + a • e₁, e₂⟫_ℝ = 0 := by
    rw [inner_add_left, real_inner_smul_left, hh2, h12, mul_zero, add_zero]
  rw [orth_add_smul_norm_sq h22 h12' b, orth_add_smul_norm_sq h11 hh1 a]; ring

/-- Parseval identity for `‖(firstHarmonicProj S g).toL2‖²` in the rotated basis. -/
theorem norm_sq_firstHarmonicProj_shiftedModes {S : ℝ} [Fact (0 < S)] (φ : ℝ)
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) : ‖(firstHarmonicProj S g).toL2‖ ^ 2 =
      ⟪g.toL2, (shiftedSinMode S φ).toL2⟫_ℝ ^ 2 + ⟪g.toL2, (shiftedCosMode S φ).toL2⟫_ℝ ^ 2 := by
  obtain ⟨hs_sq, hc_sq, hsc⟩ := orthonormal_shiftedModes (S := S) φ
  rw [firstHarmonicProj_eq_inner_shiftedModes φ g, map_add, map_smul, map_smul,
    ← zero_add (_ • _ + _ • _), ← add_assoc,
    orth_two_mode_norm_sq hs_sq hc_sq hsc (inner_zero_left _) (inner_zero_left _)]; simp

/-- Representation of `firstHarmonicProj S g` as a nonnegative amplitude times
`σ • shiftedSinMode S φ`. -/
theorem exists_phase_sign_of_firstHarmonicProj {S : ℝ} [Fact (0 < S)]
    (g : UnitAddTorus.PeriodicSobolev 1 S 1) : ∃ φ : ℝ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      firstHarmonicProj S g = ‖(firstHarmonicProj S g).toL2‖ • (σ • shiftedSinMode S φ) := by
  let a := ⟪g.toL2, (shiftedSinMode S 0).toL2⟫_ℝ; let b := ⟪g.toL2, (shiftedCosMode S 0).toL2⟫_ℝ
  obtain ⟨φ, σ, hσ, hcomb⟩ := exists_phase_sign_of_firstHarmonic b a
  let R := Real.sqrt (b ^ 2 + a ^ 2)
  have hnorm : ‖(firstHarmonicProj S g).toL2‖ = R := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_firstHarmonicProj_shiftedModes 0 g, add_comm]
  have ha_eq : a = σ * R * Real.cos φ := by
    simpa [R, add_comm (Real.pi / 2), Real.sin_add_pi_div_two] using hcomb (Real.pi / 2)
  have hb_eq : b = σ * R * Real.sin φ := by simpa [R] using hcomb 0
  refine ⟨φ, σ, hσ, ?_⟩; rw [hnorm, firstHarmonicProj_eq_inner_shiftedModes 0 g]
  change a • _ + b • _ = _; rw [ha_eq, hb_eq]
  simp only [shiftedSinMode_eq, shiftedCosMode_eq, Real.cos_zero, Real.sin_zero, one_smul,
    zero_smul, add_zero, sub_zero, smul_add, smul_smul]
  exact congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring))

end PiecewiseSobolevBridge

end Papers.arxiv_2605_24479

end
