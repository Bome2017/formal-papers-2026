module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Xiao-Yun Wang, Zhigang Zhu,
   Xiaofeng Zhang, Li Zhang, "Image Encryption via Data-Identified Discrete Chaotic Maps",
   arXiv:2605.21118, https://arxiv.org/abs/2605.21118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Iterate

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Chaotic Maps and Sequence Generation (`arXiv:2605.21118`)

Formalizes the discrete chaotic dynamical systems and iterative sequence generation used in
Wenyuan Li, Xiao-Yun Wang, Zhigang Zhu, Xiaofeng Zhang, and Li Zhang,
*Image Encryption via Data-Identified Discrete Chaotic Maps* (`arXiv:2605.21118`),
covering Section 2.1 (Eq. 1), Section 3.1–3.2 (Eq. 6), Section 4.2 (Eq. 10),
and Section 5.8 (Table 9).

## Main definitions

- `Papers.arxiv_2605_21118.henonMap`: the 2D Hénon map `(x, y) ↦ (1 + y - a x^2, b x)`
  (Eq. 1, `main.tex:88-94`).
- `Papers.arxiv_2605_21118.stdHenonMap`: the classical chaotic Hénon map with
  `a = 1.4` and `b = 0.3` (`main.tex:95`).
- `Papers.arxiv_2605_21118.logistic3DMap`: the 3D coupled logistic map (Table 9,
  `main.tex:634-640`).
- `Papers.arxiv_2605_21118.loziMap` and `Papers.arxiv_2605_21118.stdLoziMap`: the 2D
  piecewise-linear Lozi map `(x, y) ↦ (1 - a |x| + y, b x)` with standard parameters
  `a = 1.7`, `b = 0.5` (Table 9, `main.tex:642-648`).
- `Papers.arxiv_2605_21118.discreteOrbit`, `Papers.arxiv_2605_21118.seqLength`,
  `Papers.arxiv_2605_21118.rowChaoticSeq`, `Papers.arxiv_2605_21118.colChaoticSeq`,
  and `Papers.arxiv_2605_21118.diffusionChaoticSeq`: iterative trajectory generation and
  keystream slicing for an `M × N` image (`main.tex:137`, `main.tex:268-274`).

## Main results

- `Papers.arxiv_2605_21118.henonMapEquiv` and `Papers.arxiv_2605_21118.loziMapEquiv`:
  explicit bijectivity of the Hénon and Lozi maps whenever `b ≠ 0`.
- `Papers.arxiv_2605_21118.henonFixedPoint_iff`: characterization of fixed points of the
  Hénon map.
- `Papers.arxiv_2605_21118.seqLength_ge_two_round`: verifies that the sequence length
  `L = M + N + 2 * (M * N) + 500` accommodates row scrambling, column scrambling, and
  two-round diffusion (`main.tex:268-274`).
-/

public section

namespace Papers.arxiv_2605_21118

/-! ### Classical Hénon Map (Section 2.1, Eq. 1) -/

/-- The two-dimensional Hénon map `(x, y) ↦ (1 + y - a x^2, b x)` (`main.tex:88-94`, Eq. 1). -/
noncomputable def henonMap (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 + p.2 - a * p.1 ^ 2, b * p.1)

/-- First coordinate of the Hénon map (`main.tex:90`, Eq. 1). -/
@[simp]
theorem henonMap_fst (a b : ℝ) (p : ℝ × ℝ) :
    (henonMap a b p).1 = 1 + p.2 - a * p.1 ^ 2 := by rfl

/-- Second coordinate of the Hénon map (`main.tex:91`, Eq. 1). -/
@[simp]
theorem henonMap_snd (a b : ℝ) (p : ℝ × ℝ) :
    (henonMap a b p).2 = b * p.1 := by rfl

/-- Standard chaotic Hénon map with parameters `a = 1.4 = 7/5` and `b = 0.3 = 3/10`
(`main.tex:95`, Table 1). -/
noncomputable def stdHenonMap (p : ℝ × ℝ) : ℝ × ℝ :=
  henonMap (7 / 5) (3 / 10) p

/-- First coordinate of the standard chaotic Hénon map. -/
@[simp]
theorem stdHenonMap_fst (p : ℝ × ℝ) :
    (stdHenonMap p).1 = 1 + p.2 - (7 / 5 : ℝ) * p.1 ^ 2 := by rfl

/-- Second coordinate of the standard chaotic Hénon map. -/
@[simp]
theorem stdHenonMap_snd (p : ℝ × ℝ) :
    (stdHenonMap p).2 = (3 / 10 : ℝ) * p.1 := by rfl

/-- Explicit inverse of the Hénon map when `b ≠ 0`. -/
noncomputable def henonMapInv (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 / b, p.1 - 1 + a * (p.2 / b) ^ 2)

/-- First coordinate of the inverse Hénon map. -/
@[simp]
theorem henonMapInv_fst (a b : ℝ) (p : ℝ × ℝ) :
    (henonMapInv a b p).1 = p.2 / b := by rfl

/-- Second coordinate of the inverse Hénon map. -/
@[simp]
theorem henonMapInv_snd (a b : ℝ) (p : ℝ × ℝ) :
    (henonMapInv a b p).2 = p.1 - 1 + a * (p.2 / b) ^ 2 := by rfl

/-- Left-inverse identity for the Hénon map when `b ≠ 0`. -/
theorem henonMapInv_henonMap (a : ℝ) {b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ) :
    henonMapInv a b (henonMap a b p) = p := by
  ext
  · simp only [henonMapInv_fst, henonMap_snd]
    field_simp [hb]
  · simp only [henonMapInv_snd, henonMap_fst, henonMap_snd]
    field_simp [hb]
    ring

/-- Right-inverse identity for the Hénon map when `b ≠ 0`. -/
theorem henonMap_henonMapInv (a : ℝ) {b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ) :
    henonMap a b (henonMapInv a b p) = p := by
  ext
  · simp only [henonMap_fst, henonMapInv_fst, henonMapInv_snd]
    ring
  · simp only [henonMap_snd, henonMapInv_fst]
    field_simp [hb]

/-- The Hénon map as an equivalence on `ℝ × ℝ` for any nonzero `b`. -/
noncomputable def henonMapEquiv (a : ℝ) {b : ℝ} (hb : b ≠ 0) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := henonMap a b
  invFun := henonMapInv a b
  left_inv := henonMapInv_henonMap a hb
  right_inv := henonMap_henonMapInv a hb

/-- Forward evaluation of `henonMapEquiv`. -/
@[simp]
theorem henonMapEquiv_apply (a : ℝ) {b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ) :
    henonMapEquiv a hb p = henonMap a b p := by rfl

/-- Inverse evaluation of `henonMapEquiv`. -/
@[simp]
theorem henonMapEquiv_symm_apply (a : ℝ) {b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ) :
    (henonMapEquiv a hb).symm p = henonMapInv a b p := by rfl

/-- Fixed-point characterization for the Hénon map. -/
theorem henonFixedPoint_iff (a b : ℝ) (p : ℝ × ℝ) :
    henonMap a b p = p ↔ p.2 = b * p.1 ∧ a * p.1 ^ 2 + (1 - b) * p.1 - 1 = 0 := by
  constructor
  · intro h
    have h1 : 1 + p.2 - a * p.1 ^ 2 = p.1 := congrArg Prod.fst h
    have h2 : b * p.1 = p.2 := congrArg Prod.snd h
    refine ⟨h2.symm, ?_⟩
    linarith
  · rintro ⟨h2, h1⟩
    ext
    · simp only [henonMap_fst]
      linarith
    · simp only [henonMap_snd]
      exact h2.symm

/-! ### Three-Dimensional Coupled Logistic Map (Section 5.8, Table 9) -/

/-- The three-dimensional coupled logistic map from Table 9 (`main.tex:634-640`):
`x' = 3.8 x (1 - x) + 0.01 y^2 x + 0.01 z^3`,
`y' = 3.8 y (1 - x) + 0.01 z^2 y + 0.01 x^3`,
`z' = 3.8 z (1 - z) + 0.01 x^2 z + 0.01 y^3`. -/
noncomputable def logistic3DMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let x := p.1
  let y := p.2.1
  let z := p.2.2
  ( (19 / 5 : ℝ) * x * (1 - x) + (1 / 100 : ℝ) * y ^ 2 * x + (1 / 100 : ℝ) * z ^ 3
  , (19 / 5 : ℝ) * y * (1 - x) + (1 / 100 : ℝ) * z ^ 2 * y + (1 / 100 : ℝ) * x ^ 3
  , (19 / 5 : ℝ) * z * (1 - z) + (1 / 100 : ℝ) * x ^ 2 * z + (1 / 100 : ℝ) * y ^ 3 )

/-- First coordinate of the 3D logistic map (`main.tex:636`, Table 9). -/
@[simp]
theorem logistic3DMap_fst (p : ℝ × ℝ × ℝ) :
    (logistic3DMap p).1 =
      (19 / 5 : ℝ) * p.1 * (1 - p.1) + (1 / 100 : ℝ) * p.2.1 ^ 2 * p.1 +
        (1 / 100 : ℝ) * p.2.2 ^ 3 := by rfl

/-- Second coordinate of the 3D logistic map (`main.tex:637`, Table 9). -/
@[simp]
theorem logistic3DMap_snd_fst (p : ℝ × ℝ × ℝ) :
    (logistic3DMap p).2.1 =
      (19 / 5 : ℝ) * p.2.1 * (1 - p.1) + (1 / 100 : ℝ) * p.2.2 ^ 2 * p.2.1 +
        (1 / 100 : ℝ) * p.1 ^ 3 := by rfl

/-- Third coordinate of the 3D logistic map (`main.tex:638`, Table 9). -/
@[simp]
theorem logistic3DMap_snd_snd (p : ℝ × ℝ × ℝ) :
    (logistic3DMap p).2.2 =
      (19 / 5 : ℝ) * p.2.2 * (1 - p.2.2) + (1 / 100 : ℝ) * p.1 ^ 2 * p.2.2 +
        (1 / 100 : ℝ) * p.2.1 ^ 3 := by rfl

/-! ### Two-Dimensional Piecewise-Linear Lozi Map (Section 5.8, Table 9) -/

/-- The two-dimensional piecewise-linear Lozi map `(x, y) ↦ (1 - a |x| + y, b x)`
(`main.tex:642-648`, Table 9). -/
noncomputable def loziMap (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - a * |p.1| + p.2, b * p.1)

/-- First coordinate of the Lozi map (`main.tex:644`, Table 9). -/
@[simp]
theorem loziMap_fst (a b : ℝ) (p : ℝ × ℝ) :
    (loziMap a b p).1 = 1 - a * |p.1| + p.2 := by rfl

/-- Second coordinate of the Lozi map (`main.tex:645`, Table 9). -/
@[simp]
theorem loziMap_snd (a b : ℝ) (p : ℝ × ℝ) :
    (loziMap a b p).2 = b * p.1 := by rfl

/-- Standard chaotic Lozi map with `a = 1.7 = 17/10` and `b = 0.5 = 1/2`
(`main.tex:644-645`, Table 9). -/
noncomputable def stdLoziMap (p : ℝ × ℝ) : ℝ × ℝ :=
  loziMap (17 / 10) (1 / 2) p

/-- First coordinate of the standard Lozi map. -/
@[simp]
theorem stdLoziMap_fst (p : ℝ × ℝ) :
    (stdLoziMap p).1 = 1 - (17 / 10 : ℝ) * |p.1| + p.2 := by rfl

/-- Second coordinate of the standard Lozi map. -/
@[simp]
theorem stdLoziMap_snd (p : ℝ × ℝ) :
    (stdLoziMap p).2 = (1 / 2 : ℝ) * p.1 := by rfl

/-- Explicit inverse of the Lozi map when `b ≠ 0`. -/
noncomputable def loziMapInv (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 / b, p.1 - 1 + a * |p.2 / b|)

/-- First coordinate of the inverse Lozi map. -/
@[simp]
theorem loziMapInv_fst (a b : ℝ) (p : ℝ × ℝ) :
    (loziMapInv a b p).1 = p.2 / b := by rfl

/-- Second coordinate of the inverse Lozi map. -/
@[simp]
theorem loziMapInv_snd (a b : ℝ) (p : ℝ × ℝ) :
    (loziMapInv a b p).2 = p.1 - 1 + a * |p.2 / b| := by rfl

/-- Left-inverse identity for the Lozi map when `b ≠ 0`. -/
theorem loziMapInv_loziMap (a : ℝ) {b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ) :
    loziMapInv a b (loziMap a b p) = p := by
  ext
  · simp only [loziMapInv_fst, loziMap_snd]
    field_simp [hb]
  · simp only [loziMapInv_snd, loziMap_fst, loziMap_snd]
    have hdiv : b * p.1 / b = p.1 := by field_simp [hb]
    rw [hdiv]
    ring

/-- Right-inverse identity for the Lozi map when `b ≠ 0`. -/
theorem loziMap_loziMapInv (a : ℝ) {b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ) :
    loziMap a b (loziMapInv a b p) = p := by
  ext
  · simp only [loziMap_fst, loziMapInv_fst, loziMapInv_snd]
    ring
  · simp only [loziMap_snd, loziMapInv_fst]
    field_simp [hb]

/-- The Lozi map as an equivalence on `ℝ × ℝ` for any nonzero `b`. -/
noncomputable def loziMapEquiv (a : ℝ) {b : ℝ} (hb : b ≠ 0) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := loziMap a b
  invFun := loziMapInv a b
  left_inv := loziMapInv_loziMap a hb
  right_inv := loziMap_loziMapInv a hb

/-- Forward evaluation of `loziMapEquiv`. -/
@[simp]
theorem loziMapEquiv_apply (a : ℝ) {b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ) :
    loziMapEquiv a hb p = loziMap a b p := by rfl

/-- Inverse evaluation of `loziMapEquiv`. -/
@[simp]
theorem loziMapEquiv_symm_apply (a : ℝ) {b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ) :
    (loziMapEquiv a hb).symm p = loziMapInv a b p := by rfl

/-! ### Discrete-Time Orbit Generation & Keystream Slicing (Sections 3.1 & 4.2) -/

/-- Iterative state trajectory `n ↦ F^[n] init` of a discrete dynamical map (`main.tex:137`,
`main.tex:260-266`). -/
def discreteOrbit {α : Type*} (F : α → α) (init : α) (n : ℕ) : α :=
  F^[n] init

/-- The zeroth iterate of a discrete orbit is the initial state. -/
@[simp]
theorem discreteOrbit_zero {α : Type*} (F : α → α) (init : α) :
    discreteOrbit F init 0 = init := by rfl

/-- Step recurrence of a discrete orbit: `x_{n+1} = F(x_n)`. -/
@[simp]
theorem discreteOrbit_succ {α : Type*} (F : α → α) (init : α) (n : ℕ) :
    discreteOrbit F init (n + 1) = F (discreteOrbit F init n) :=
  Function.iterate_succ_apply' F n init

/-- Total chaotic sequence length `L = M + N + 2 P + 500` with `P = M * N` specified in
Section 4.2 (`main.tex:268`). -/
def seqLength (M N : ℕ) : ℕ :=
  M + N + 2 * (M * N) + 500

/-- Formula for `seqLength`. -/
theorem seqLength_eq (M N : ℕ) :
    seqLength M N = M + N + 2 * (M * N) + 500 := by rfl

/-- The sequence length `L = M + N + 2 P + 500` covers the row, column, and two-round diffusion
segments simultaneously (`main.tex:268-274`). -/
theorem seqLength_ge_two_round (M N : ℕ) :
    M + N + 2 * (M * N) ≤ seqLength M N :=
  Nat.le_add_right _ 500

/-- Row scrambling chaotic sequence `R = [x_1, ..., x_M]` extracted from the first `M` iterates
(`main.tex:270`). -/
def rowChaoticSeq {α : Type*} (F : α → α) (obsX : α → ℝ) (init : α) (M : ℕ) (i : Fin M) : ℝ :=
  obsX (discreteOrbit F init (i.val + 1))

/-- Column scrambling chaotic sequence `C = [y_1, ..., y_N]` extracted from the first `N`
iterates (`main.tex:272`). -/
def colChaoticSeq {α : Type*} (F : α → α) (obsY : α → ℝ) (init : α) (N : ℕ) (j : Fin N) : ℝ :=
  obsY (discreteOrbit F init (j.val + 1))

/-- Chaotic diffusion sequence extracted starting after `offset` iterates (`main.tex:274`). -/
def diffusionChaoticSeq {α : Type*} (F : α → α) (obsX : α → ℝ) (init : α)
    (offset P : ℕ) (k : Fin P) : ℝ :=
  obsX (discreteOrbit F init (offset + k.val + 1))

/-- Evaluation of the row chaotic sequence at index `i`. -/
theorem rowChaoticSeq_apply {α : Type*} (F : α → α) (obsX : α → ℝ) (init : α) (M : ℕ)
    (i : Fin M) :
    rowChaoticSeq F obsX init M i = obsX (discreteOrbit F init (i.val + 1)) := by rfl

/-- Evaluation of the column chaotic sequence at index `j`. -/
theorem colChaoticSeq_apply {α : Type*} (F : α → α) (obsY : α → ℝ) (init : α) (N : ℕ)
    (j : Fin N) :
    colChaoticSeq F obsY init N j = obsY (discreteOrbit F init (j.val + 1)) := by rfl

/-- Evaluation of a diffusion chaotic sequence at index `k`. -/
theorem diffusionChaoticSeq_apply {α : Type*} (F : α → α) (obsX : α → ℝ) (init : α)
    (offset P : ℕ) (k : Fin P) :
    diffusionChaoticSeq F obsX init offset P k =
      obsX (discreteOrbit F init (offset + k.val + 1)) := by rfl

/-- Concrete first-iterate witness for the standard Hénon map from the paper's training initial
condition `(x_0, y_0) = (0.1, 0.1)` (`main.tex:143-149`, Eq. 6). -/
theorem stdHenonMap_training_step :
    discreteOrbit stdHenonMap (1 / 10, 1 / 10) 1 = (543 / 500, 3 / 100) := by
  ext
  · simp only [discreteOrbit_succ, discreteOrbit_zero, stdHenonMap_fst]
    norm_num
  · simp only [discreteOrbit_succ, discreteOrbit_zero, stdHenonMap_snd]
    norm_num

/-- Concrete first-iterate witness for the standard Hénon map from the paper's encryption key
`(x_0, y_0) = (0.2, 0.3)` (`main.tex:329`). -/
theorem stdHenonMap_key_step :
    discreteOrbit stdHenonMap (1 / 5, 3 / 10) 1 = (311 / 250, 3 / 50) := by
  ext
  · simp only [discreteOrbit_succ, discreteOrbit_zero, stdHenonMap_fst]
    norm_num
  · simp only [discreteOrbit_succ, discreteOrbit_zero, stdHenonMap_snd]
    norm_num

/-- Concrete first-iterate witness for the standard Lozi map from `(0.2, 0.3)`. -/
theorem stdLoziMap_key_step :
    discreteOrbit stdLoziMap (1 / 5, 3 / 10) 1 = (24 / 25, 1 / 10) := by
  ext
  · simp only [discreteOrbit_succ, discreteOrbit_zero, stdLoziMap_fst]
    norm_num
  · simp only [discreteOrbit_succ, discreteOrbit_zero, stdLoziMap_snd]
    norm_num

end Papers.arxiv_2605_21118
