module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Caglar Oskay, "A
   Variational Quantum Algorithm for Nonlinear Finite Element Analysis of Hyperelastic
   Materials", arXiv:2605.29181 (v2), https://arxiv.org/abs/2605.29181, DOI:
   https://doi.org/10.13140/RG.2.2.21331.75040. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29181.QuantumPrimitives

import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace
import Papers.arxiv_2605_29181.ApproximationAndFEM

/-!
# Direct-Expansion QNPU Circuit Decompositions for First-Order Finite Elements

Quantum Nonlinear Processing Unit (QNPU) direct-expansion decompositions for the first-order
(`P¹`) Taylor-series Neo-Hookean energy functional up to third order: quadratic strain energy,
cubic strain energy, two-point Gauss–Legendre body-force quadrature, boundary traction, the
assembled `p1TaylorEnergy 3` variational quantum cost, and Section 7 uniform-mesh auxiliary
superposition reductions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29181.m1Vec`, `mMinus1Vec`, `m2Vec`, `m3Vec`, `m4Vec`, `m5Vec`, `m6Vec`,
  `p1BodyCoeff`, `p1BodyInteriorVec`: direct-expansion weight and body-force vectors.
- `Papers.arxiv_2605_29181.p1QuadEnergy_eq_directExpansion_raw`, `p1QuadEnergy_eq_qnpu`,
  `p1HigherEnergy_three_eq_directExpansion_raw`, `p1HigherEnergy_three_eq_qnpu`,
  `p1BodyForceQuadrature_eq_directExpansion`, `p1BodyForceQuadrature_eq_qnpu`,
  `p1BoundaryTraction_eq_qnpu`, `p1TaylorEnergy_three_eq_qnpu`: QNPU energy decompositions.
- `Papers.arxiv_2605_29181.normalizeReg_m3Vec_uniform`, `normalizeReg_m4Vec_uniform`,
  `normalizeReg_m5Vec_uniform`, `normalizeReg_m6Vec_uniform`: Section 7 uniform-mesh auxiliary
  superposition reductions.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: Section `\ref{sec:Direct_expansion}` (`main.tex:824–1018`,
  inside Section `\ref{sec:discrete_integral_circuits}`) and Section `\ref{sec:challenges}`
  (`main.tex:1454`).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2605_29181

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Weight Vectors and Non-Vanishing Lemmas -/

private theorem reg_ne_zero_of_pos {N : ℕ} {v : RealReg N} (i : Fin N) (hi : 0 < v.ofLp i) :
    v ≠ 0 := fun h0 ↦ hi.ne' (congrArg (fun x : RealReg N ↦ x.ofLp i) h0)

/-- First basis weight vector `m^{(1)} = [1, 0, …, 0]` in `RealReg N`. -/
noncomputable def m1Vec (N : ℕ) : RealReg N :=
  WithLp.toLp 2 fun i : Fin N ↦ if i.val = 0 then (1 : ℝ) else 0
theorem m1Vec_def (N : ℕ) :
    m1Vec N = WithLp.toLp 2 fun i : Fin N ↦ if i.val = 0 then (1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem m1Vec_apply (N : ℕ) (i : Fin N) :
    (m1Vec N).ofLp i = if i.val = 0 then 1 else 0 := by rfl

/-- For nonzero register dimension `N`, `m1Vec N` coincides with `ketBasis N 0`. -/
theorem m1Vec_eq_ketBasis (N : ℕ) [NeZero N] : m1Vec N = ketBasis N 0 := by
  ext i; rw [m1Vec_apply, ketBasis_apply]
  by_cases hi : i = 0; · subst hi; simp
  · simp [hi, show i.val ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]

/-- For nonzero register dimension `N`, `‖m1Vec N‖ = 1`. -/
@[simp] theorem norm_m1Vec (N : ℕ) [NeZero N] : ‖m1Vec N‖ = 1 := by
  rw [m1Vec_eq_ketBasis, norm_ketBasis]

/-- For nonzero register dimension `N`, `m1Vec N` is nonzero. -/
theorem m1Vec_ne_zero (N : ℕ) [NeZero N] : m1Vec N ≠ 0 :=
  fun h0 ↦ by simpa [h0] using norm_m1Vec N

/-- Last basis weight vector `m^{(-1)} = [0, …, 0, 1]` in `RealReg N`. -/
noncomputable def mMinus1Vec (N : ℕ) [NeZero N] : RealReg N :=
  ketBasis N ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
theorem mMinus1Vec_def (N : ℕ) [NeZero N] :
    mMinus1Vec N = ketBasis N ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by rfl
@[simp, grind =] theorem mMinus1Vec_apply (N : ℕ) [NeZero N] (i : Fin N) :
    (mMinus1Vec N).ofLp i = if i.val = N - 1 then 1 else 0 := by
  rw [mMinus1Vec_def, ketBasis_apply]
  by_cases hi : i = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩; · subst hi; simp
  · simp [hi, show i.val ≠ N - 1 from fun h0 ↦ hi (Fin.ext h0)]

/-- For nonzero register dimension `N`, `‖mMinus1Vec N‖ = 1`. -/
@[simp] theorem norm_mMinus1Vec (N : ℕ) [NeZero N] : ‖mMinus1Vec N‖ = 1 := by
  rw [mMinus1Vec_def, norm_ketBasis]

/-- For nonzero register dimension `N`, `mMinus1Vec N` is nonzero. -/
theorem mMinus1Vec_ne_zero (N : ℕ) [NeZero N] : mMinus1Vec N ≠ 0 :=
  fun h0 ↦ by simpa [h0] using norm_mMinus1Vec N

/-- Quadratic diagonal weight vector `m^{(2)}` for element step sizes `h : Fin N → ℝ`. -/
noncomputable def m2Vec {N : ℕ} (h : Fin N → ℝ) : RealReg N := WithLp.toLp 2 fun i : Fin N ↦
  if hi : i.val + 1 < N then 1 / h i + 1 / h ⟨i.val + 1, hi⟩ else 1 / h i
theorem m2Vec_def {N : ℕ} (h : Fin N → ℝ) : m2Vec h = WithLp.toLp 2 fun i : Fin N ↦
    if hi : i.val + 1 < N then 1 / h i + 1 / h ⟨i.val + 1, hi⟩ else 1 / h i := by rfl
@[simp, grind =] theorem m2Vec_apply {N : ℕ} (h : Fin N → ℝ) (i : Fin N) : (m2Vec h).ofLp i =
    if hi : i.val + 1 < N then 1 / h i + 1 / h ⟨i.val + 1, hi⟩ else 1 / h i := by rfl

/-- For positive element lengths `h` and nonzero `N`, `m2Vec h` is nonzero. -/
theorem m2Vec_ne_zero {N : ℕ} [NeZero N] {h : Fin N → ℝ} (hh : ∀ e, 0 < h e) : m2Vec h ≠ 0 :=
  reg_ne_zero_of_pos ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ <| by
    rw [m2Vec_apply, dite_eq_right (by dsimp; omega)]; exact one_div_pos.mpr (hh _)

/-- Quadratic cross-term weight vector `m^{(3)}` for element step sizes `h : Fin N → ℝ`. -/
noncomputable def m3Vec {N : ℕ} (h : Fin N → ℝ) : RealReg N :=
  WithLp.toLp 2 fun i : Fin N ↦ if hi : i.val + 1 < N then 1 / h ⟨i.val + 1, hi⟩ else 0
theorem m3Vec_def {N : ℕ} (h : Fin N → ℝ) : m3Vec h = WithLp.toLp 2 fun i : Fin N ↦
    if hi : i.val + 1 < N then 1 / h ⟨i.val + 1, hi⟩ else 0 := by rfl
@[simp, grind =] theorem m3Vec_apply {N : ℕ} (h : Fin N → ℝ) (i : Fin N) :
    (m3Vec h).ofLp i = if hi : i.val + 1 < N then 1 / h ⟨i.val + 1, hi⟩ else 0 := by rfl

/-- For `2 ≤ N` and positive element lengths `h`, `m3Vec h` is nonzero. -/
theorem m3Vec_ne_zero {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ} (hh : ∀ e, 0 < h e) :
    m3Vec h ≠ 0 := reg_ne_zero_of_pos ⟨0, by omega⟩ <| by
  rw [m3Vec_apply, dite_eq_left (by simp; omega)]; exact one_div_pos.mpr (hh ⟨1, by omega⟩)

/-- Cubic diagonal weight vector `m^{(4)}` with `1/h_i^2 - 1/h_{i+1}^2`. -/
noncomputable def m4Vec {N : ℕ} (h : Fin N → ℝ) : RealReg N := WithLp.toLp 2 fun i : Fin N ↦
  if hi : i.val + 1 < N then 1 / (h i) ^ 2 - 1 / (h ⟨i.val + 1, hi⟩) ^ 2 else 1 / (h i) ^ 2
theorem m4Vec_def {N : ℕ} (h : Fin N → ℝ) : m4Vec h = WithLp.toLp 2 fun i : Fin N ↦
    if hi : i.val + 1 < N then 1 / (h i) ^ 2 - 1 / (h ⟨i.val + 1, hi⟩) ^ 2
    else 1 / (h i) ^ 2 := by rfl
@[simp, grind =] theorem m4Vec_apply {N : ℕ} (h : Fin N → ℝ) (i : Fin N) : (m4Vec h).ofLp i =
    if hi : i.val + 1 < N then 1 / (h i) ^ 2 - 1 / (h ⟨i.val + 1, hi⟩) ^ 2
    else 1 / (h i) ^ 2 := by rfl

/-- For positive element lengths `h` and nonzero `N`, `m4Vec h` is nonzero. -/
theorem m4Vec_ne_zero {N : ℕ} [NeZero N] {h : Fin N → ℝ} (hh : ∀ e, 0 < h e) : m4Vec h ≠ 0 :=
  reg_ne_zero_of_pos ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ <| by
    rw [m4Vec_apply, dite_eq_right (by dsimp; omega)]
    exact one_div_pos.mpr (sq_pos_of_pos (hh _))

/-- Cubic forward-shift cross weight vector `m^{(5)}` (`1/h_{i+1}^2` for `i + 1 < N`, else `0`). -/
noncomputable def m5Vec {N : ℕ} (h : Fin N → ℝ) : RealReg N :=
  WithLp.toLp 2 fun i : Fin N ↦ if hi : i.val + 1 < N then 1 / (h ⟨i.val + 1, hi⟩) ^ 2 else 0
theorem m5Vec_def {N : ℕ} (h : Fin N → ℝ) : m5Vec h = WithLp.toLp 2 fun i : Fin N ↦
    if hi : i.val + 1 < N then 1 / (h ⟨i.val + 1, hi⟩) ^ 2 else 0 := by rfl
@[simp, grind =] theorem m5Vec_apply {N : ℕ} (h : Fin N → ℝ) (i : Fin N) :
    (m5Vec h).ofLp i = if hi : i.val + 1 < N then 1 / (h ⟨i.val + 1, hi⟩) ^ 2 else 0 := by rfl

/-- For `2 ≤ N` and positive element lengths `h`, `m5Vec h` is nonzero. -/
theorem m5Vec_ne_zero {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ} (hh : ∀ e, 0 < h e) :
    m5Vec h ≠ 0 := reg_ne_zero_of_pos ⟨0, by omega⟩ <| by
  rw [m5Vec_apply, dite_eq_left (by simp; omega)]
  exact one_div_pos.mpr (sq_pos_of_pos (hh _))

/-- Cubic predecessor-shift cross weight vector `m^{(6)}` (`0` at `0`, `1/h_i^2` for `1 ≤ i`). -/
noncomputable def m6Vec {N : ℕ} (h : Fin N → ℝ) : RealReg N :=
  WithLp.toLp 2 fun i : Fin N ↦ if i.val = 0 then 0 else 1 / (h i) ^ 2
theorem m6Vec_def {N : ℕ} (h : Fin N → ℝ) : m6Vec h = WithLp.toLp 2 fun i : Fin N ↦
    if i.val = 0 then 0 else 1 / (h i) ^ 2 := by rfl
@[simp, grind =] theorem m6Vec_apply {N : ℕ} (h : Fin N → ℝ) (i : Fin N) :
    (m6Vec h).ofLp i = if i.val = 0 then 0 else 1 / (h i) ^ 2 := by rfl

/-- For `2 ≤ N` and positive element lengths `h`, `m6Vec h` is nonzero. -/
theorem m6Vec_ne_zero {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ} (hh : ∀ e, 0 < h e) :
    m6Vec h ≠ 0 := reg_ne_zero_of_pos ⟨1, by omega⟩ <| by
  rw [m6Vec_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by simp)]
  exact one_div_pos.mpr (sq_pos_of_pos (hh _))

/-- Nodal body-force coefficient `b_i` assembled from `FiniteElement.globalHatBasis`. -/
noncomputable def p1BodyCoeff {M : ℕ} (X : Fin (M + 2) → ℝ) (B : ℝ → ℝ) (i : Fin (M + 2)) : ℝ :=
  ∑ e : Fin (M + 1), ∑ g : Fin 2,
    (meshStep X e / 2) * B (elemGaussCoord X e g) *
      FiniteElement.globalHatBasis X i (elemGaussCoord X e g)
theorem p1BodyCoeff_def {M : ℕ} (X : Fin (M + 2) → ℝ) (B : ℝ → ℝ) : p1BodyCoeff X B = fun i ↦
    ∑ e : Fin (M + 1), ∑ g : Fin 2, (meshStep X e / 2) * B (elemGaussCoord X e g) *
      FiniteElement.globalHatBasis X i (elemGaussCoord X e g) := by rfl
@[simp, grind =] theorem p1BodyCoeff_apply {M : ℕ} (X : Fin (M + 2) → ℝ) (B : ℝ → ℝ)
    (i : Fin (M + 2)) : p1BodyCoeff X B i = ∑ e : Fin (M + 1), ∑ g : Fin 2,
      (meshStep X e / 2) * B (elemGaussCoord X e g) *
        FiniteElement.globalHatBasis X i (elemGaussCoord X e g) := by rfl

/-- Interior body-force coefficient vector `(b_1, …, b_{M+1})` in `RealReg (M + 1)`. -/
noncomputable def p1BodyInteriorVec {M : ℕ} (X : Fin (M + 2) → ℝ) (B : ℝ → ℝ) :
    RealReg (M + 1) := WithLp.toLp 2 fun k : Fin (M + 1) ↦ p1BodyCoeff X B k.succ
theorem p1BodyInteriorVec_def {M : ℕ} (X : Fin (M + 2) → ℝ) (B : ℝ → ℝ) :
    p1BodyInteriorVec X B = WithLp.toLp 2 fun k : Fin (M + 1) ↦ p1BodyCoeff X B k.succ := by rfl
@[simp, grind =] theorem p1BodyInteriorVec_apply {M : ℕ} (X : Fin (M + 2) → ℝ) (B : ℝ → ℝ)
    (k : Fin (M + 1)) : (p1BodyInteriorVec X B).ofLp k = p1BodyCoeff X B k.succ := by rfl

/-! ### 2. Private Inner-Product and QNPU Contraction Helpers -/

private theorem inner_m1Vec {N : ℕ} [NeZero N] (v : RealReg N) : ⟪v, m1Vec N⟫_ℝ = v.ofLp 0 := by
  rw [m1Vec_eq_ketBasis, ketBasis_def, real_inner_comm, EuclideanSpace.inner_single_left]; simp

private theorem inner_mMinus1Vec {N : ℕ} [NeZero N] (v : RealReg N) :
    ⟪v, mMinus1Vec N⟫_ℝ = v.ofLp ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by
  rw [mMinus1Vec_def, ketBasis_def, real_inner_comm, EuclideanSpace.inner_single_left]; simp

private theorem sum_mul_mul_eq_inner_diagOp {N : ℕ} {q : RealReg N} (hq : q ≠ 0)
    (v w : RealReg N) :
    (∑ i : Fin N, q.ofLp i * v.ofLp i * w.ofLp i) = ‖q‖ * ⟪v, diagOp (normalizeReg q) w⟫_ℝ := by
  have hqn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, diagOp_apply, normalizeReg_apply]; field_simp [hqn]

private theorem sum_smul_diagOp_pow_eq {N : ℕ} {q : RealReg N} (hq : q ≠ 0) (c : ℝ)
    (v w : RealReg N) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    (∑ i : Fin N, q.ofLp i * (c • v).ofLp i ^ k * w.ofLp i) =
      c ^ k * (‖q‖ * ⟪v, diagOp (normalizeReg q) (if k = 1 then w else diagOp v w)⟫_ℝ) := by
  rcases hk with rfl | rfl
  · simp only [pow_one, ↓reduceIte, ← sum_mul_mul_eq_inner_diagOp hq v w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show (c • v).ofLp i = c * v.ofLp i from rfl]; ring
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte,
      ← sum_mul_mul_eq_inner_diagOp hq v (diagOp v w), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [diagOp_apply, show (c • v).ofLp i = c * v.ofLp i from rfl]; ring

private theorem sum_smul_diagOp_shift_pow_eq {N : ℕ} {q : RealReg N} (hq : q ≠ 0) (c : ℝ)
    (T : RealReg N →ₗ[ℝ] RealReg N) (v : RealReg N) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    (∑ i : Fin N, q.ofLp i * (c • v).ofLp i ^ k * (T (c • v)).ofLp i) =
      c ^ (k + 1) * (‖q‖ * ⟪v, diagOp (normalizeReg q)
        (if k = 1 then T v else diagOp v (T v))⟫_ℝ) := by
  rw [map_smul]
  have h1 := sum_smul_diagOp_pow_eq hq c v (T v) k hk
  calc _ = c * ∑ i : Fin N, q.ofLp i * (c • v).ofLp i ^ k * (T v).ofLp i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show (c • T v).ofLp i = c * (T v).ofLp i from rfl]; ring
    _ = _ := by rw [h1, pow_succ]; ring

private theorem sum_shift_succ_eq {M : ℕ} (w : Fin M → ℝ) (v : RealReg (M + 1))
    (g : Fin (M + 1) → ℝ) (hg : ∀ i : Fin (M + 1),
      (if hi : i.val + 1 < M + 1 then w ⟨i.val, Nat.succ_lt_succ_iff.mp hi⟩ * v.ofLp i else 0) =
        g i) :
    (∑ i : Fin (M + 1), g i * (cyclicShiftOp (M + 1) v).ofLp i) =
      ∑ j : Fin M, w j * v.ofLp j.castSucc * v.ofLp j.succ := by
  simp_rw [← hg]; rw [Fin.sum_univ_castSucc, dite_eq_right (by simp), zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.castSucc.val + 1 < M + 1 := Nat.succ_lt_succ j.isLt
  have hcs : cyclicShiftIndex j.castSucc = j.succ := by
    ext; rw [cyclicShiftIndex_val, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega)]
  rw [dite_eq_left hj, cyclicShiftOp_apply, hcs]; rfl

private theorem sum_diag_split_eq {M : ℕ} (c : Fin (M + 1) → ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (f : Fin (M + 1) → ℝ) (hf : ∀ i : Fin (M + 1),
      f i = c i + s * if hi : i.val + 1 < M + 1 then c ⟨i.val + 1, hi⟩ else 0)
    (g : Fin (M + 1) → ℝ) :
    (∑ i : Fin (M + 1), f i * g i) =
      g 0 * c 0 + ∑ j : Fin M, (g j.succ + s * g j.castSucc) * c j.succ := by
  have hterm : ∀ i : Fin (M + 1), f i * g i = g i * c i +
      if hi : i.val + 1 < M + 1 then s * g i * c ⟨i.val + 1, hi⟩ else 0 := fun i ↦ by
    rw [hf i]; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, dite_eq_right (by simp), add_zero]
  have hd : (∑ j : Fin M, if hi : j.castSucc.val + 1 < M + 1 then
      s * g j.castSucc * c ⟨j.castSucc.val + 1, hi⟩ else 0) =
      ∑ j : Fin M, s * g j.castSucc * c j.succ := Finset.sum_congr rfl fun j _ ↦ by
    rw [dite_eq_left (by simp [j.isLt])]
    exact congrArg (s * g j.castSucc * c ·) (Fin.ext rfl)
  rw [hd, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (g 0 * c 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rcases hs with rfl | rfl <;> ring

private theorem m2Vec_sum_sq {M : ℕ} (h : Fin (M + 1) → ℝ) (v : RealReg (M + 1)) :
    (∑ i : Fin (M + 1), (m2Vec h).ofLp i * v.ofLp i ^ 2) = v.ofLp 0 ^ 2 / h 0 +
      ∑ j : Fin M, (v.ofLp j.succ ^ 2 + v.ofLp j.castSucc ^ 2) / h j.succ := by
  rw [sum_diag_split_eq (fun i ↦ 1 / h i) 1 (Or.inl rfl) (fun i ↦ (m2Vec h).ofLp i)
    (fun i ↦ by rw [m2Vec_apply]; split_ifs <;> ring) (fun i ↦ v.ofLp i ^ 2)]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)

private theorem m3Vec_sum_cross {M : ℕ} (h : Fin (M + 1) → ℝ) (v : RealReg (M + 1)) :
    (∑ i : Fin (M + 1), (m3Vec h).ofLp i * v.ofLp i * (cyclicShiftOp (M + 1) v).ofLp i) =
      ∑ j : Fin M, v.ofLp j.castSucc * v.ofLp j.succ / h j.succ := by
  rw [sum_shift_succ_eq (fun j ↦ 1 / h j.succ) v (fun i ↦ (m3Vec h).ofLp i * v.ofLp i)
    fun i ↦ by
      rw [m3Vec_apply]; split_ifs with hi
      · rw [show (⟨i.val + 1, hi⟩ : Fin (M + 1)) =
          (⟨i.val, Nat.succ_lt_succ_iff.mp hi⟩ : Fin M).succ from Fin.ext rfl]
      · simp]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem m4Vec_sum_cube {M : ℕ} (h : Fin (M + 1) → ℝ) (v : RealReg (M + 1)) :
    (∑ i : Fin (M + 1), (m4Vec h).ofLp i * v.ofLp i ^ 3) =
      v.ofLp 0 ^ 3 / (h 0) ^ 2 +
        ∑ j : Fin M, (v.ofLp j.succ ^ 3 - v.ofLp j.castSucc ^ 3) / (h j.succ) ^ 2 := by
  rw [sum_diag_split_eq (fun i ↦ 1 / (h i) ^ 2) (-1) (Or.inr rfl) (fun i ↦ (m4Vec h).ofLp i)
    (fun i ↦ by rw [m4Vec_apply]; split_ifs <;> ring) (fun i ↦ v.ofLp i ^ 3)]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)

private theorem m5Vec_sum_cross {M : ℕ} (h : Fin (M + 1) → ℝ) (v : RealReg (M + 1)) :
    (∑ i : Fin (M + 1), (m5Vec h).ofLp i * v.ofLp i ^ 2 * (cyclicShiftOp (M + 1) v).ofLp i) =
      ∑ j : Fin M, v.ofLp j.castSucc ^ 2 * v.ofLp j.succ / (h j.succ) ^ 2 := by
  rw [sum_shift_succ_eq (fun j ↦ (1 / (h j.succ) ^ 2) * v.ofLp j.castSucc) v
    (fun i ↦ (m5Vec h).ofLp i * v.ofLp i ^ 2) fun i ↦ by
      rw [m5Vec_apply]; split_ifs with hi
      · rw [show (⟨i.val + 1, hi⟩ : Fin (M + 1)) =
          (⟨i.val, Nat.succ_lt_succ_iff.mp hi⟩ : Fin M).succ from Fin.ext rfl,
          show (⟨i.val, Nat.succ_lt_succ_iff.mp hi⟩ : Fin M).castSucc = i from Fin.ext rfl]; ring
      · simp]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem m6Vec_sum_cross {M : ℕ} (h : Fin (M + 1) → ℝ) (v : RealReg (M + 1)) :
    (∑ i : Fin (M + 1), (m6Vec h).ofLp i * v.ofLp i ^ 2 *
        ((cyclicShiftMat (M + 1))ᵀ.toEuclideanLin v).ofLp i) =
      ∑ j : Fin M, v.ofLp j.succ ^ 2 * v.ofLp j.castSucc / (h j.succ) ^ 2 := by
  rw [Fin.sum_univ_succ, m6Vec_apply, Fin.val_zero,
    ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0, zero_mul, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpred : (⟨(j.succ.val + (M + 1) - 1) % (M + 1),
      Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos j.succ).ne')⟩ : Fin (M + 1)) = j.castSucc := by
    ext; simp only [Fin.val_succ, Fin.val_castSucc]
    rw [show j.val + 1 + (M + 1) - 1 = j.val + (M + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [m6Vec_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by simp),
    transpose_cyclicShiftMat_toEuclideanLin_apply, hpred]; ring

/-! ### 3. Quadratic Energy E₂ Direct-Expansion Decomposition -/

/-- Raw direct-expansion decomposition of `p1QuadEnergy` under left Dirichlet partitioning, with
`-` sign on the cross term and forward cyclic shift `cyclicShiftOp N`. -/
theorem p1QuadEnergy_eq_directExpansion_raw {N : ℕ} [NeZero N] (μ uBar : ℝ) {h : Fin N → ℝ}
    (hh : ∀ e, h e ≠ 0) (v : RealReg N) :
    p1QuadEnergy μ h (extendLeftDirichlet uBar v) =
      μ * (uBar ^ 2 / h 0 - (2 * uBar / h 0) * v.ofLp 0 +
        (∑ i : Fin N, (m2Vec h).ofLp i * v.ofLp i ^ 2) -
        2 * ∑ i : Fin N, (m3Vec h).ofLp i * v.ofLp i * (cyclicShiftOp N v).ofLp i) := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne N) with ⟨M, rfl⟩
  rw [p1QuadEnergy_apply, Fin.sum_univ_succ, m2Vec_sum_sq, m3Vec_sum_cross]
  have h0 : h 0 * (p1ElemDeriv h (extendLeftDirichlet uBar v) 0) ^ 2 =
      uBar ^ 2 / h 0 - (2 * uBar / h 0) * v.ofLp 0 + v.ofLp 0 ^ 2 / h 0 := by
    rw [p1ElemDeriv_apply, Fin.succ_zero_eq_one, Fin.castSucc_zero, extendLeftDirichlet_zero,
      show (1 : Fin (M + 2)) = (0 : Fin (M + 1)).succ from rfl, extendLeftDirichlet_succ]
    field_simp [hh 0]; ring
  have hrest : (∑ j : Fin M, h j.succ * (p1ElemDeriv h (extendLeftDirichlet uBar v) j.succ) ^ 2) =
      ∑ j : Fin M, ((v.ofLp j.succ ^ 2 + v.ofLp j.castSucc ^ 2) / h j.succ -
        2 * (v.ofLp j.castSucc * v.ofLp j.succ / h j.succ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [p1ElemDeriv_apply, Fin.castSucc_succ, extendLeftDirichlet_succ,
        extendLeftDirichlet_succ]; field_simp [hh j.succ]; ring
  rw [h0, hrest, Finset.sum_sub_distrib, Finset.mul_sum]; ring

/-- QNPU circuit decomposition of `p1QuadEnergy` for `2 ≤ N` and `v = lam0 • vHat`. -/
theorem p1QuadEnergy_eq_qnpu {N : ℕ} [NeZero N] (hN : 2 ≤ N) (μ uBar lam0 : ℝ) {h : Fin N → ℝ}
    (hh : ∀ e, 0 < h e) (vHat : RealReg N) :
    p1QuadEnergy μ h (extendLeftDirichlet uBar (lam0 • vHat)) =
      μ * (uBar ^ 2 / h 0 - (2 * uBar * lam0 / h 0) * ⟪vHat, m1Vec N⟫_ℝ +
        lam0 ^ 2 * ‖m2Vec h‖ * ⟪vHat, diagOp (normalizeReg (m2Vec h)) vHat⟫_ℝ -
        2 * lam0 ^ 2 * ‖m3Vec h‖ *
          ⟪vHat, diagOp (normalizeReg (m3Vec h)) (cyclicShiftOp N vHat)⟫_ℝ) := by
  have h2 := sum_smul_diagOp_shift_pow_eq (m2Vec_ne_zero hh) lam0 LinearMap.id vHat 1 (Or.inl rfl)
  have h3 := sum_smul_diagOp_shift_pow_eq (m3Vec_ne_zero hN hh) lam0 (cyclicShiftOp N) vHat 1
    (Or.inl rfl)
  simp only [pow_one, LinearMap.id_apply, ↓reduceIte, show (1 + 1 : ℕ) = 2 by rfl] at h2 h3
  rw [p1QuadEnergy_eq_directExpansion_raw μ uBar (fun e ↦ (hh e).ne'), inner_m1Vec,
    show (∑ i : Fin N, (m2Vec h).ofLp i * (lam0 • vHat).ofLp i ^ 2) =
      lam0 ^ 2 * (‖m2Vec h‖ * ⟪vHat, diagOp (normalizeReg (m2Vec h)) vHat⟫_ℝ) from by
      simpa only [sq, mul_assoc] using h2,
    h3, show (lam0 • vHat).ofLp 0 = lam0 * vHat.ofLp 0 from rfl]
  set a := ‖m2Vec h‖; set b := ‖m3Vec h‖; ring

/-! ### 4. Cubic Energy E₃ Direct-Expansion Decomposition -/

/-- Raw direct-expansion decomposition of `p1HigherEnergy 3` under left Dirichlet partitioning. -/
theorem p1HigherEnergy_three_eq_directExpansion_raw {N : ℕ} [NeZero N] (μ uBar : ℝ)
    {h : Fin N → ℝ} (hh : ∀ e, h e ≠ 0) (v : RealReg N) :
    p1HigherEnergy 3 μ h (extendLeftDirichlet uBar v) =
      -(μ / 3) * (-uBar ^ 3 / h 0 ^ 2 + (3 * uBar ^ 2 / h 0 ^ 2) * v.ofLp 0 -
        (3 * uBar / h 0 ^ 2) * v.ofLp 0 ^ 2 + (∑ i : Fin N, (m4Vec h).ofLp i * v.ofLp i ^ 3) +
        3 * (∑ i : Fin N, (m5Vec h).ofLp i * v.ofLp i ^ 2 * (cyclicShiftOp N v).ofLp i) -
        3 * ∑ i : Fin N, (m6Vec h).ofLp i * v.ofLp i ^ 2 *
          ((cyclicShiftMat N)ᵀ.toEuclideanLin v).ofLp i) := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne N) with ⟨M, rfl⟩
  rw [p1HigherEnergy_apply, Fin.sum_univ_succ, m4Vec_sum_cube, m5Vec_sum_cross,
    m6Vec_sum_cross]
  have h0 : h 0 * (p1ElemDeriv h (extendLeftDirichlet uBar v) 0) ^ 3 =
      -uBar ^ 3 / h 0 ^ 2 + (3 * uBar ^ 2 / h 0 ^ 2) * v.ofLp 0 -
        (3 * uBar / h 0 ^ 2) * v.ofLp 0 ^ 2 + v.ofLp 0 ^ 3 / h 0 ^ 2 := by
    rw [p1ElemDeriv_apply, Fin.succ_zero_eq_one, Fin.castSucc_zero, extendLeftDirichlet_zero,
      show (1 : Fin (M + 2)) = (0 : Fin (M + 1)).succ from rfl, extendLeftDirichlet_succ]
    field_simp [hh 0]; ring
  have hrest : (∑ j : Fin M, h j.succ * (p1ElemDeriv h (extendLeftDirichlet uBar v) j.succ) ^ 3) =
      ∑ j : Fin M, ((v.ofLp j.succ ^ 3 - v.ofLp j.castSucc ^ 3) / h j.succ ^ 2 +
        3 * (v.ofLp j.castSucc ^ 2 * v.ofLp j.succ / h j.succ ^ 2) -
        3 * (v.ofLp j.succ ^ 2 * v.ofLp j.castSucc / h j.succ ^ 2)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [p1ElemDeriv_apply, Fin.castSucc_succ, extendLeftDirichlet_succ,
        extendLeftDirichlet_succ]; field_simp [hh j.succ]; ring
  rw [h0, hrest, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  norm_num; ring

/-- QNPU circuit decomposition of `p1HigherEnergy 3` for `2 ≤ N` and `v = lam0 • vHat`. -/
theorem p1HigherEnergy_three_eq_qnpu {N : ℕ} [NeZero N] (hN : 2 ≤ N) (μ uBar lam0 : ℝ)
    {h : Fin N → ℝ} (hh : ∀ e, 0 < h e) (vHat : RealReg N) :
    p1HigherEnergy 3 μ h (extendLeftDirichlet uBar (lam0 • vHat)) =
      -(μ / 3) * (-uBar ^ 3 / h 0 ^ 2 + (3 * uBar ^ 2 * lam0 / h 0 ^ 2) * ⟪vHat, m1Vec N⟫_ℝ -
        (3 * uBar * lam0 ^ 2 / h 0 ^ 2) * ⟪vHat, m1Vec N⟫_ℝ ^ 2 +
        lam0 ^ 3 * ‖m4Vec h‖ * ⟪vHat, diagOp (normalizeReg (m4Vec h)) (diagOp vHat vHat)⟫_ℝ +
        3 * lam0 ^ 3 * ‖m5Vec h‖ *
          ⟪vHat, diagOp (normalizeReg (m5Vec h)) (diagOp vHat (cyclicShiftOp N vHat))⟫_ℝ -
        3 * lam0 ^ 3 * ‖m6Vec h‖ * ⟪vHat, diagOp (normalizeReg (m6Vec h))
          (diagOp vHat ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat))⟫_ℝ) := by
  have h4 := sum_smul_diagOp_shift_pow_eq (m4Vec_ne_zero hh) lam0 LinearMap.id vHat 2 (Or.inr rfl)
  have h5 := sum_smul_diagOp_shift_pow_eq (m5Vec_ne_zero hN hh) lam0 (cyclicShiftOp N) vHat 2
    (Or.inr rfl)
  have h6 := sum_smul_diagOp_shift_pow_eq (m6Vec_ne_zero hN hh) lam0
    (cyclicShiftMat N)ᵀ.toEuclideanLin vHat 2 (Or.inr rfl)
  simp only [LinearMap.id_apply, OfNat.ofNat_ne_one, ↓reduceIte] at h4 h5 h6
  simp only [pow_succ, mul_assoc] at h4; simp only [← pow_succ, ← mul_assoc] at h4
  rw [p1HigherEnergy_three_eq_directExpansion_raw μ uBar (fun e ↦ (hh e).ne'), inner_m1Vec,
    h4, h5, h6, show (lam0 • vHat).ofLp 0 = lam0 * vHat.ofLp 0 from rfl]
  set x4 := ‖m4Vec h‖ * ⟪vHat, diagOp (normalizeReg (m4Vec h)) (diagOp vHat vHat)⟫_ℝ
  set x5 := ‖m5Vec h‖ *
    ⟪vHat, diagOp (normalizeReg (m5Vec h)) (diagOp vHat (cyclicShiftOp N vHat))⟫_ℝ
  set x6 := ‖m6Vec h‖ * ⟪vHat, diagOp (normalizeReg (m6Vec h))
    (diagOp vHat ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat))⟫_ℝ
  ring

/-! ### 5. Body Force, Boundary Traction, and Full `p1TaylorEnergy 3` QNPU Cost -/

/-- Element `(e, g)` contributes zero to `p1BodyCoeff X B i` whenever `i` is not an endpoint of
element `e`. -/
theorem p1BodyCoeff_eq_zero_of_ne_endpoints {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (B : ℝ → ℝ) {i : Fin (M + 2)} {e : Fin (M + 1)} (h1 : i ≠ e.castSucc) (h2 : i ≠ e.succ)
    (g : Fin 2) :
    (meshStep X e / 2) * B (elemGaussCoord X e g) *
      FiniteElement.globalHatBasis X i (elemGaussCoord X e g) = 0 := by
  have hstep : 0 < X e.succ - X e.castSucc := sub_pos.mpr (hX e.castSucc_lt_succ)
  obtain ⟨hu0, hu1⟩ := Quadrature.gaussLegendreUnitNodes_mem_Ioo 1 g
  have hcell : elemGaussCoord X e g ∈ FiniteElement.elemCell X e := by
    rw [FiniteElement.mem_elemCell_iff, elemGaussCoord_eq_unitNode, meshStep_apply]
    exact ⟨by nlinarith, by nlinarith⟩
  rw [FiniteElement.globalHatBasis_eq_zero_of_ne_endpoints hX h1 h2 hcell, mul_zero]

/-- Direct-expansion decomposition of `p1BodyForceQuadrature` into boundary term
`p1BodyCoeff X B 0 * uBar` plus interior nodal dot product with `p1BodyInteriorVec X B`. -/
theorem p1BodyForceQuadrature_eq_directExpansion {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (B : ℝ → ℝ) (uBar : ℝ) (v : RealReg (M + 1)) :
    p1BodyForceQuadrature X B (extendLeftDirichlet uBar v) =
      p1BodyCoeff X B 0 * uBar +
        ∑ k : Fin (M + 1), (p1BodyInteriorVec X B).ofLp k * v.ofLp k := by
  let u := extendLeftDirichlet uBar v
  have hquad : p1BodyForceQuadrature X B u = ∑ i : Fin (M + 2), p1BodyCoeff X B i * u i := by
    rw [p1BodyForceQuadrature_apply]
    have hrow : ∀ e g, (meshStep X e / 2) * B (elemGaussCoord X e g) *
          (u e.castSucc * alphaI 0 g + u e.succ * alphaI 1 g) =
        ∑ i, (meshStep X e / 2) * B (elemGaussCoord X e g) *
          FiniteElement.globalHatBasis X i (elemGaussCoord X e g) * u i := fun e g ↦ by
      rw [← p1Field_elemGaussCoord hX u e g, p1Field_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hrow, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))
      (t := (Finset.univ : Finset (Fin (M + 2))))]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p1BodyCoeff_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hquad, Fin.sum_univ_succ]
  simp only [u, extendLeftDirichlet_zero, extendLeftDirichlet_succ, p1BodyInteriorVec_apply]

/-- QNPU inner-product realization of `p1BodyForceQuadrature` for `v = lam0 • vHat`. -/
theorem p1BodyForceQuadrature_eq_qnpu {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (B : ℝ → ℝ) (uBar lam0 : ℝ) (vHat : RealReg (M + 1)) :
    p1BodyForceQuadrature X B (extendLeftDirichlet uBar (lam0 • vHat)) =
      p1BodyCoeff X B 0 * uBar +
        lam0 * ‖p1BodyInteriorVec X B‖ * ⟪normalizeReg (p1BodyInteriorVec X B), vHat⟫_ℝ := by
  rw [p1BodyForceQuadrature_eq_directExpansion hX B uBar (lam0 • vHat), PiLp.inner_apply,
    Finset.mul_sum]
  refine congrArg (p1BodyCoeff X B 0 * uBar + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hk : ‖p1BodyInteriorVec X B‖ * (normalizeReg (p1BodyInteriorVec X B)).ofLp k =
      (p1BodyInteriorVec X B).ofLp k :=
    congrArg (fun x : RealReg (M + 1) ↦ x.ofLp k) (norm_smul_normalizeReg _)
  rw [show (lam0 • vHat).ofLp k = lam0 * vHat.ofLp k from rfl, RCLike.inner_apply, conj_trivial,
    ← hk]; ring

/-- QNPU inner-product realization of the right-endpoint boundary traction term
`pBar * u (Fin.last N)`. -/
theorem p1BoundaryTraction_eq_qnpu {N : ℕ} [NeZero N] (pBar uBar lam0 : ℝ) (vHat : RealReg N) :
    pBar * (extendLeftDirichlet uBar (lam0 • vHat)) (Fin.last N) =
      pBar * lam0 * ⟪vHat, mMinus1Vec N⟫_ℝ := by
  have hlast : (Fin.last N : Fin (N + 1)) =
      (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ : Fin N).succ := by
    ext; simp; have hpos := NeZero.pos N; omega
  rw [hlast, extendLeftDirichlet_succ, inner_mMinus1Vec]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Complete QNPU direct-expansion cost identity for `p1TaylorEnergy 3` evaluated at the
variational ansatz `ansatzPrepare V lam0 lam`. -/
theorem p1TaylorEnergy_three_eq_qnpu {M m : ℕ} (hM : 1 ≤ M) (μ pBar uBar : ℝ)
    {X : Fin (M + 2) → ℝ} (hX : StrictMono X) (B : ℝ → ℝ)
    (V : (Fin m → ℝ) → (RealReg (M + 1) ≃ₗᵢ[ℝ] RealReg (M + 1))) (lam0 : ℝ) (lam : Fin m → ℝ) :
    let h := meshStep X
    let vHat := V lam (ketBasis (M + 1) 0)
    vqaCost (fun v ↦ p1TaylorEnergy 3 μ pBar X B (extendLeftDirichlet uBar v)) V lam0 lam =
      -(p1BodyCoeff X B 0 * uBar +
          lam0 * ‖p1BodyInteriorVec X B‖ * ⟪normalizeReg (p1BodyInteriorVec X B), vHat⟫_ℝ) +
        μ * (uBar ^ 2 / h 0 - (2 * uBar * lam0 / h 0) * ⟪vHat, m1Vec (M + 1)⟫_ℝ +
          lam0 ^ 2 * ‖m2Vec h‖ * ⟪vHat, diagOp (normalizeReg (m2Vec h)) vHat⟫_ℝ -
          2 * lam0 ^ 2 * ‖m3Vec h‖ *
            ⟪vHat, diagOp (normalizeReg (m3Vec h)) (cyclicShiftOp (M + 1) vHat)⟫_ℝ) -
        (μ / 3) * (-uBar ^ 3 / h 0 ^ 2 +
          (3 * uBar ^ 2 * lam0 / h 0 ^ 2) * ⟪vHat, m1Vec (M + 1)⟫_ℝ -
          (3 * uBar * lam0 ^ 2 / h 0 ^ 2) * ⟪vHat, m1Vec (M + 1)⟫_ℝ ^ 2 +
          lam0 ^ 3 * ‖m4Vec h‖ * ⟪vHat, diagOp (normalizeReg (m4Vec h)) (diagOp vHat vHat)⟫_ℝ +
          3 * lam0 ^ 3 * ‖m5Vec h‖ * ⟪vHat, diagOp (normalizeReg (m5Vec h))
            (diagOp vHat (cyclicShiftOp (M + 1) vHat))⟫_ℝ -
          3 * lam0 ^ 3 * ‖m6Vec h‖ * ⟪vHat, diagOp (normalizeReg (m6Vec h))
            (diagOp vHat ((cyclicShiftMat (M + 1))ᵀ.toEuclideanLin vHat))⟫_ℝ) -
        pBar * lam0 * ⟪vHat, mMinus1Vec (M + 1)⟫_ℝ := by
  dsimp only
  have hh : ∀ e : Fin (M + 1), 0 < meshStep X e := fun e ↦ by
    rw [meshStep_apply]; exact sub_pos.mpr (hX e.castSucc_lt_succ)
  rw [vqaCost_apply, ansatzPrepare_def, p1TaylorEnergy_apply, p1BodyEnergy_apply,
    show Finset.Icc (3 : ℕ) 3 = {3} by decide, Finset.sum_singleton,
    p1BodyForceQuadrature_eq_qnpu hX B uBar lam0 _,
    p1QuadEnergy_eq_qnpu (by omega : 2 ≤ M + 1) μ uBar lam0 hh _,
    p1HigherEnergy_three_eq_qnpu (by omega : 2 ≤ M + 1) μ uBar lam0 hh _,
    p1BoundaryTraction_eq_qnpu pBar uBar lam0 _]
  ring

/-! ### 6. Uniform-Mesh Auxiliary Superposition Reductions -/

private theorem normalizeReg_eq_uniform_superposition {N : ℕ} (S : Finset (Fin N))
    (hSne : S.Nonempty) {c : ℝ} (hc : 0 < c) (v : RealReg N)
    (hv : ∀ i : Fin N, v.ofLp i = if i ∈ S then c else 0) :
    normalizeReg v = (1 / Real.sqrt (S.card : ℝ)) • ∑ j ∈ S, ketBasis N j := by
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hsqrt : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr hcard
  have hsq : ‖v‖ ^ 2 = (c * Real.sqrt (S.card : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin N, ‖v.ofLp i‖ ^ 2 = if i ∈ S then c ^ 2 else 0 := fun i ↦ by
      rw [hv i, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [mul_pow, Real.sq_sqrt hcard.le]; ring
  have hnorm : ‖v‖ = c * Real.sqrt (S.card : ℝ) := by
    nlinarith [norm_nonneg v, mul_nonneg hc.le hsqrt.le]
  ext i
  rw [normalizeReg_apply, hv i, hnorm, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply]
  by_cases hi : i ∈ S
  · have hsum : (∑ j ∈ S, (ketBasis N j).ofLp i) = 1 := by
      rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj ↦ by simp [ketBasis_apply, hj.symm])]
      simp [ketBasis_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), hsum, mul_one, one_div, mul_inv, mul_comm c⁻¹,
      mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  · have hsum : (∑ j ∈ S, (ketBasis N j).ofLp i) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [ketBasis_apply, show i ≠ j from fun heq ↦ hi (heq ▸ hj)]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), hsum, mul_zero, mul_zero]

private theorem card_filter_ne {N : ℕ} (p : Fin N → Prop) [DecidablePred p] (k : Fin N)
    (hp : ∀ j : Fin N, p j ↔ j ≠ k) :
    ((Finset.univ.filter p).card : ℝ) = (N : ℝ) - 1 := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (Fin.pos k).ne'
  have hSeq : Finset.univ.filter p = Finset.univ.erase k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact hp j
  rw [hSeq, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
    Nat.cast_sub hN, Nat.cast_one]

/-- On a uniform mesh `h ≡ h₀ > 0` with `2 ≤ N`, `normalizeReg (m3Vec h)` reduces to the
uniform superposition over `{j : Fin N | j + 1 < N}` (`N - 1` states). -/
theorem normalizeReg_m3Vec_uniform {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ} {h₀ : ℝ}
    (hh₀ : 0 < h₀) (hh : ∀ e : Fin N, h e = h₀) :
    normalizeReg (m3Vec h) =
      (1 / Real.sqrt ((N : ℝ) - 1)) •
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), ketBasis N j := by
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N)
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩,
    (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)⟩
  have hcard : (S.card : ℝ) = (N : ℝ) - 1 :=
    card_filter_ne (fun j : Fin N ↦ j.val + 1 < N) ⟨N - 1, by omega⟩
      fun j ↦ by simp only [ne_eq, Fin.ext_iff]; omega
  have hv : ∀ i : Fin N, (m3Vec h).ofLp i = if i ∈ S then 1 / h₀ else 0 := fun i ↦ by
    rw [m3Vec_apply]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi
    · rw [hh ⟨i.val + 1, hi⟩]
    · rfl
  have hres := normalizeReg_eq_uniform_superposition S hSne (one_div_pos.mpr hh₀) (m3Vec h) hv
  rw [hcard] at hres
  exact hres

/-- On a uniform mesh `h ≡ h₀ > 0` with `NeZero N`, `normalizeReg (m4Vec h)` reduces to
`mMinus1Vec N = ketBasis N ⟨N - 1, _⟩` (the uniform superposition on the singleton `{N - 1}`). -/
theorem normalizeReg_m4Vec_uniform {N : ℕ} [NeZero N] {h : Fin N → ℝ} {h₀ : ℝ}
    (hh₀ : 0 < h₀) (hh : ∀ e : Fin N, h e = h₀) :
    normalizeReg (m4Vec h) = mMinus1Vec N := by
  have hN : 0 < N := NeZero.pos N
  have hm4 : m4Vec h = (1 / h₀ ^ 2) • mMinus1Vec N := by
    ext i
    have hi := i.isLt
    rw [m4Vec_apply, PiLp.smul_apply, smul_eq_mul, mMinus1Vec_apply]
    split_ifs with h1 h2
    · omega
    · rw [hh i, hh ⟨i.val + 1, h1⟩, sub_self, mul_zero]
    · rw [hh i, mul_one]
    · omega
  have hc : 0 < 1 / h₀ ^ 2 := one_div_pos.mpr (sq_pos_of_pos hh₀)
  rw [hm4, normalizeReg_def, norm_smul, norm_mMinus1Vec, mul_one, Real.norm_of_nonneg hc.le,
    smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- On a uniform mesh `h ≡ h₀ > 0` with `2 ≤ N`, `normalizeReg (m5Vec h)` reduces to the
uniform superposition over `{j : Fin N | j + 1 < N}` (`N - 1` states). -/
theorem normalizeReg_m5Vec_uniform {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ} {h₀ : ℝ}
    (hh₀ : 0 < h₀) (hh : ∀ e : Fin N, h e = h₀) :
    normalizeReg (m5Vec h) =
      (1 / Real.sqrt ((N : ℝ) - 1)) •
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), ketBasis N j := by
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N)
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩,
    (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)⟩
  have hcard : (S.card : ℝ) = (N : ℝ) - 1 :=
    card_filter_ne (fun j : Fin N ↦ j.val + 1 < N) ⟨N - 1, by omega⟩
      fun j ↦ by simp only [ne_eq, Fin.ext_iff]; omega
  have hv : ∀ i : Fin N, (m5Vec h).ofLp i = if i ∈ S then 1 / h₀ ^ 2 else 0 := fun i ↦ by
    rw [m5Vec_apply]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi
    · rw [hh ⟨i.val + 1, hi⟩]
    · rfl
  have hres := normalizeReg_eq_uniform_superposition S hSne
    (one_div_pos.mpr (sq_pos_of_pos hh₀)) (m5Vec h) hv
  rw [hcard] at hres
  exact hres

/-- On a uniform mesh `h ≡ h₀ > 0` with `2 ≤ N`, `normalizeReg (m6Vec h)` reduces to the
uniform superposition over `{j : Fin N | 1 ≤ j}` (`N - 1` states). -/
theorem normalizeReg_m6Vec_uniform {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ} {h₀ : ℝ}
    (hh₀ : 0 < h₀) (hh : ∀ e : Fin N, h e = h₀) :
    normalizeReg (m6Vec h) =
      (1 / Real.sqrt ((N : ℝ) - 1)) •
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 1 ≤ j.val), ketBasis N j := by
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ 1 ≤ j.val)
  have hSne : S.Nonempty := ⟨⟨1, by omega⟩,
    (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)⟩
  have hcard : (S.card : ℝ) = (N : ℝ) - 1 :=
    card_filter_ne (fun j : Fin N ↦ 1 ≤ j.val) ⟨0, by omega⟩
      fun j ↦ by simp only [ne_eq, Fin.ext_iff]; omega
  have hv : ∀ i : Fin N, (m6Vec h).ofLp i = if i ∈ S then 1 / h₀ ^ 2 else 0 := fun i ↦ by
    rw [m6Vec_apply]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1 h2
    · omega
    · rfl
    · rw [hh i]
    · omega
  have hres := normalizeReg_eq_uniform_superposition S hSne
    (one_div_pos.mpr (sq_pos_of_pos hh₀)) (m6Vec h) hv
  rw [hcard] at hres
  exact hres

end Papers.arxiv_2605_29181
