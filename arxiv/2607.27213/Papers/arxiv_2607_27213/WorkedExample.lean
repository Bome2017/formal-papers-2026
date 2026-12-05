module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Souza, Wagner da Rocha, Carlile
   Lavor, "A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem",
   arXiv:2607.27213, https://arxiv.org/abs/2607.27213. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27213.Defs
public import Papers.arxiv_2607_27213.GeneratorsAndViolations
public import Papers.arxiv_2607_27213.Lateration
public import Papers.arxiv_2607_27213.Results
public import Papers.arxiv_2607_27213.WorkedExampleCombo
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Seven-Vertex Example: Planar Realization

This module formalizes the geometric half of Section 7 (`example.tex`) of Souza, da Rocha,
and Lavor (`arXiv:2607.27213`), instantiating the Rank-Count Theorem on a
concrete realization in `ℝ^2` and proving `|Ξ| = 8`.

## Main declarations

- `Papers.arxiv_2607_27213.exX0`, `Papers.arxiv_2607_27213.exRefPos`,
  `Papers.arxiv_2607_27213.exD`, `Papers.arxiv_2607_27213.exD_values`:
  Concrete planar seed, reference coordinates, and edge weights.
- `Papers.arxiv_2607_27213.exNondegenerate`,
  `Papers.arxiv_2607_27213.exMirrorSeparated`: Nondegeneracy and mirror separation across all
  32 branch codes.
- `Papers.arxiv_2607_27213.exDeform_g5_violates`,
  `Papers.arxiv_2607_27213.exDeform_g4_violates`,
  `Papers.arxiv_2607_27213.exDeform_g6_violates`,
  `Papers.arxiv_2607_27213.exKernelShift_c1_feasible`: Physical violation and kernel
  cancellation mechanics.
- `Papers.arxiv_2607_27213.exFullSolutionSet_natCard`: Exact count `|Ξ| = 8` via
  `rank_count_theorem`.

## Source correspondence

- `example.tex` Section 7.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27213

/-! ### Reference coordinates and edge weights -/

/-- Planar Euclidean point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def exVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma exVec2_ofLp_zero (x y : ℝ) : (exVec2 x y).ofLp 0 = x :=
  rfl

private lemma exVec2_ofLp_one (x y : ℝ) : (exVec2 x y).ofLp 1 = y :=
  rfl

private lemma exEq_vec2_of_coords {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (h0 : x.ofLp 0 = a) (h1 : x.ofLp 1 = b) : x = exVec2 a b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Reference coordinate embedding in `ℝ^2` from Section 7.2:
`v₁=(0,0), v₂=(-2,0), v₃=(0,2), v₄=(1,1), v₅=(2,2), v₆=(2,0), v₇=(-1,1)`. -/
def exRefPos : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => exVec2 0 0
  | 1 => exVec2 (-2) 0
  | 2 => exVec2 0 2
  | 3 => exVec2 1 1
  | 4 => exVec2 2 2
  | 5 => exVec2 2 0
  | 6 => exVec2 (-1) 1

/-- Seed embedding `x₀` on `V₀ = {v₁, v₂}`. -/
def exX0 : {i : Fin 7 // i.val < 2} → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ exRefPos i.1

/-- Edge weights `d : Sym2 (Fin 7) → ℝ` determined by `exRefPos`. -/
noncomputable def exD : Sym2 (Fin 7) → ℝ :=
  Sym2.lift ⟨fun a b ↦ dist (exRefPos a) (exRefPos b), fun _ _ ↦ dist_comm _ _⟩

@[simp]
theorem exD_mk (a b : Fin 7) : exD s(a, b) = dist (exRefPos a) (exRefPos b) := by
  unfold exD
  rfl

private lemma dist_sq_coords {x y : EuclideanSpace ℝ (Fin 2)} :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma dist_eq_iff_coords {x : EuclideanSpace ℝ (Fin 2)} {a b r : ℝ} (hr : 0 ≤ r) :
    dist x (exVec2 a b) = r ↔ (x.ofLp 0 - a) ^ 2 + (x.ofLp 1 - b) ^ 2 = r ^ 2 := by
  have hsq : dist x (exVec2 a b) ^ 2 = (x.ofLp 0 - a) ^ 2 + (x.ofLp 1 - b) ^ 2 :=
    dist_sq_coords
  constructor
  · intro h
    rw [← hsq, h]
  · intro h
    have hd : dist x (exVec2 a b) ^ 2 = r ^ 2 := hsq.trans h
    nlinarith [dist_nonneg (x := x) (y := exVec2 a b)]

private lemma dist_vec2_eq_sqrt {x₁ y₁ x₂ y₂ s : ℝ} (hs : 0 ≤ s)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = s) :
    dist (exVec2 x₁ y₁) (exVec2 x₂ y₂) = Real.sqrt s := by
  rw [dist_eq_iff_coords (Real.sqrt_nonneg s), Real.sq_sqrt hs]
  exact h

/-- Explicit distance values: discretization distances
`d₁₃=2, d₂₃=2√2, d₁₄=d₃₄=d₁₇=d₂₇=√2, d₁₅=2√2, d₃₅=2, d₁₆=2, d₄₆=√2` and pruning distances
`d₃₆=2√2, d₄₅=√2`. -/
theorem exD_values :
    exD s(0, 1) = 2 ∧ exD s(0, 2) = 2 ∧ exD s(1, 2) = 2 * Real.sqrt 2 ∧
      exD s(0, 3) = Real.sqrt 2 ∧ exD s(2, 3) = Real.sqrt 2 ∧
      exD s(0, 4) = 2 * Real.sqrt 2 ∧ exD s(2, 4) = 2 ∧
      exD s(0, 5) = 2 ∧ exD s(3, 5) = Real.sqrt 2 ∧
      exD s(0, 6) = Real.sqrt 2 ∧ exD s(1, 6) = Real.sqrt 2 ∧
      exD s(2, 5) = 2 * Real.sqrt 2 ∧ exD s(3, 4) = Real.sqrt 2 := by
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  simp only [exD_mk, exRefPos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hsqrt4] using dist_vec2_eq_sqrt (x₁ := 0) (y₁ := 0) (x₂ := -2) (y₂ := 0) (s := 4)
      (by norm_num) (by norm_num)
  · simpa [hsqrt4] using dist_vec2_eq_sqrt (x₁ := 0) (y₁ := 0) (x₂ := 0) (y₂ := 2) (s := 4)
      (by norm_num) (by norm_num)
  · simpa [hsqrt8] using dist_vec2_eq_sqrt (x₁ := -2) (y₁ := 0) (x₂ := 0) (y₂ := 2) (s := 8)
      (by norm_num) (by norm_num)
  · exact dist_vec2_eq_sqrt (by norm_num) (by norm_num)
  · exact dist_vec2_eq_sqrt (by norm_num) (by norm_num)
  · simpa [hsqrt8] using dist_vec2_eq_sqrt (x₁ := 0) (y₁ := 0) (x₂ := 2) (y₂ := 2) (s := 8)
      (by norm_num) (by norm_num)
  · simpa [hsqrt4] using dist_vec2_eq_sqrt (x₁ := 0) (y₁ := 2) (x₂ := 2) (y₂ := 2) (s := 4)
      (by norm_num) (by norm_num)
  · simpa [hsqrt4] using dist_vec2_eq_sqrt (x₁ := 0) (y₁ := 0) (x₂ := 2) (y₂ := 0) (s := 4)
      (by norm_num) (by norm_num)
  · exact dist_vec2_eq_sqrt (by norm_num) (by norm_num)
  · exact dist_vec2_eq_sqrt (by norm_num) (by norm_num)
  · exact dist_vec2_eq_sqrt (by norm_num) (by norm_num)
  · simpa [hsqrt8] using dist_vec2_eq_sqrt (x₁ := 0) (y₁ := 2) (x₂ := 2) (y₂ := 0) (s := 8)
      (by norm_num) (by norm_num)
  · exact dist_vec2_eq_sqrt (by norm_num) (by norm_num)

/-! ### Lateration solutions across all 32 branch codes -/

/-- Real sign `±1` corresponding to a branch bit in `ZMod 2` (`0 ↦ -1`, `1 ↦ 1`). -/
def exSign (b : ZMod 2) : ℝ :=
  if b = 0 then -1 else 1

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

private lemma exSign_sq (b : ZMod 2) : exSign b ^ 2 = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> simp [exSign]

private lemma exSign_ne_zero (b : ZMod 2) : exSign b ≠ 0 := by
  rcases zmod2_cases b with rfl | rfl <;> simp [exSign]

private lemma orientationDet_two (p : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    orientationDet (by decide : 1 ≤ 2) p x =
      ((p 1).ofLp 0 - (p 0).ofLp 0) * (x.ofLp 1 - (p 0).ofLp 1) -
        ((p 1).ofLp 1 - (p 0).ofLp 1) * (x.ofLp 0 - (p 0).ofLp 0) := by
  rw [orientationDet_def, Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  have hidx0 : finCongr (by lia : (2 - 1) + 1 = 2) (0 : Fin 2) = (0 : Fin 1).castSucc := by
    ext; rfl
  have hidx1 : finCongr (by lia : (2 - 1) + 1 = 2) (1 : Fin 2) = Fin.last 1 := by
    ext; rfl
  have hp0 : ∀ h, p ⟨0, h⟩ = p 0 := fun _ ↦ rfl
  have hp1 : ∀ h, p ⟨1, h⟩ = p 1 := fun _ ↦ rfl
  rw [hidx0, hidx1, Fin.snoc_castSucc, Fin.snoc_last]
  simp only [PiLp.sub_apply, Fin.val_zero, hp0, hp1]
  ring

private lemma orientationBit_of_sign {p : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {b : ZMod 2} {c : ℝ} (hc : 0 < c)
    (hdet : orientationDet (by decide : 1 ≤ 2) p x = -(c * exSign b)) :
    orientationBit (by decide : 1 ≤ 2) p x = b := by
  rw [orientationBit_def]
  rcases zmod2_cases b with rfl | rfl
  · rw [ite_eq_left_iff]
    intro hnot
    exfalso
    apply hnot
    rw [hdet]
    simp only [exSign, ↓reduceIte]
    linarith
  · rw [ite_eq_right_iff]
    intro hle
    exfalso
    rw [hdet] at hle
    simp only [exSign, one_ne_zero, ↓reduceIte] at hle
    linarith

private lemma predEnum_pair {i a b : Fin 7} (hi : 2 ≤ i.1) (hUi : exU i = {a, b}) (hab : a < b) :
    predEnum exOrder hi 0 = a ∧ predEnum exOrder hi 1 = b := by
  have h0 := predEnum_mem exOrder hi 0
  have h1 := predEnum_mem exOrder hi 1
  have hlt : predEnum exOrder hi 0 < predEnum exOrder hi 1 :=
    predEnum_strictMono exOrder hi (by decide : (0 : Fin 2) < 1)
  rw [hUi, Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b
  · rw [h0a, h1a] at hlt; exact absurd hlt (lt_irrefl _)
  · exact ⟨h0a, h1b⟩
  · rw [h0b, h1a] at hlt; exact absurd (hab.trans hlt) (lt_irrefl _)
  · rw [h0b, h1b] at hlt; exact absurd hlt (lt_irrefl _)

private lemma fin2_fun_eq {α : Type*} (f : Fin 2 → α) {x y : α} (h0 : f 0 = x) (h1 : f 1 = y) :
    f = ![x, y] := by
  ext j
  fin_cases j <;> simp [h0, h1]

private lemma sphereInter_two_iff (p : Fin 2 → EuclideanSpace ℝ (Fin 2)) (r : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ sphereInter p r ↔ dist x (p 0) = r 0 ∧ dist x (p 1) = r 1 := by
  rw [mem_sphereInter]
  exact Fin.forall_fin_two

private lemma sphereInter_v3 :
    sphereInter ![exVec2 0 0, exVec2 (-2) 0] ![2, 2 * Real.sqrt 2] =
      {exVec2 0 2, exVec2 0 (-2)} := by
  ext x
  rw [sphereInter_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_fin_one,
    dist_eq_iff_coords (by norm_num), dist_eq_iff_coords (by positivity),
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq]
  constructor
  · rintro ⟨h1, h2⟩
    have hx0 : x.ofLp 0 = 0 := by linarith
    have hx1sq : x.ofLp 1 ^ 2 = 2 ^ 2 := by rw [hx0] at h1; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1sq with hy | hy
    · left; exact exEq_vec2_of_coords hx0 hy
    · right; exact exEq_vec2_of_coords hx0 hy
  · rintro (rfl | rfl) <;> simp [exVec2_ofLp_zero, exVec2_ofLp_one] <;> norm_num

private lemma sphereInter_v7 :
    sphereInter ![exVec2 0 0, exVec2 (-2) 0] ![Real.sqrt 2, Real.sqrt 2] =
      {exVec2 (-1) 1, exVec2 (-1) (-1)} := by
  ext x
  rw [sphereInter_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_fin_one,
    dist_eq_iff_coords (Real.sqrt_nonneg 2), dist_eq_iff_coords (Real.sqrt_nonneg 2),
    Real.sq_sqrt (by norm_num), Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hx0 : x.ofLp 0 = -1 := by linarith
    have hx1sq : x.ofLp 1 ^ 2 = 1 ^ 2 := by rw [hx0] at h1; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1sq with hy | hy
    · left; exact exEq_vec2_of_coords hx0 hy
    · right; exact exEq_vec2_of_coords hx0 hy
  · rintro (rfl | rfl) <;> simp [exVec2_ofLp_zero, exVec2_ofLp_one] <;> norm_num

private lemma sphereInter_v4 (b₃ : ZMod 2) :
    sphereInter ![exVec2 0 0, exVec2 0 (2 * exSign b₃)] ![Real.sqrt 2, Real.sqrt 2] =
      {exVec2 1 (exSign b₃), exVec2 (-1) (exSign b₃)} := by
  have hs := exSign_sq b₃
  ext x
  rw [sphereInter_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_fin_one,
    dist_eq_iff_coords (Real.sqrt_nonneg 2), dist_eq_iff_coords (Real.sqrt_nonneg 2),
    Real.sq_sqrt (by norm_num), Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hdiff : x.ofLp 1 * exSign b₃ = 1 := by
      have : -4 * exSign b₃ * x.ofLp 1 + 4 * exSign b₃ ^ 2 = 0 := by linarith
      rw [hs] at this
      linarith
    have hx1 : x.ofLp 1 = exSign b₃ := by
      calc x.ofLp 1 = x.ofLp 1 * exSign b₃ ^ 2 := by rw [hs, mul_one]
        _ = (x.ofLp 1 * exSign b₃) * exSign b₃ := by ring
        _ = exSign b₃ := by rw [hdiff, one_mul]
    have hx0sq : x.ofLp 0 ^ 2 = 1 ^ 2 := by
      have : x.ofLp 0 ^ 2 + exSign b₃ ^ 2 = 2 := by rw [← hx1]; linarith
      rw [hs] at this
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0sq with hx0 | hx0
    · left; exact exEq_vec2_of_coords hx0 hx1
    · right; exact exEq_vec2_of_coords hx0 hx1
  · rintro (rfl | rfl) <;> simp [exVec2_ofLp_zero, exVec2_ofLp_one] <;> constructor <;>
      nlinarith [hs]

private lemma sphereInter_v5 (b₃ : ZMod 2) :
    sphereInter ![exVec2 0 0, exVec2 0 (2 * exSign b₃)] ![2 * Real.sqrt 2, 2] =
      {exVec2 2 (2 * exSign b₃), exVec2 (-2) (2 * exSign b₃)} := by
  have hs := exSign_sq b₃
  ext x
  rw [sphereInter_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_fin_one,
    dist_eq_iff_coords (by positivity), dist_eq_iff_coords (by norm_num)]
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hdiff : x.ofLp 1 * exSign b₃ = 2 := by
      have : -4 * exSign b₃ * x.ofLp 1 + 4 * exSign b₃ ^ 2 = -4 := by linarith
      rw [hs] at this
      linarith
    have hx1 : x.ofLp 1 = 2 * exSign b₃ := by
      calc x.ofLp 1 = x.ofLp 1 * exSign b₃ ^ 2 := by rw [hs, mul_one]
        _ = (x.ofLp 1 * exSign b₃) * exSign b₃ := by ring
        _ = 2 * exSign b₃ := by rw [hdiff]
    have hx0sq : x.ofLp 0 ^ 2 = 2 ^ 2 := by
      have : x.ofLp 0 ^ 2 + (2 * exSign b₃) ^ 2 = 8 := by rw [← hx1]; linarith
      nlinarith [hs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0sq with hx0 | hx0
    · left; exact exEq_vec2_of_coords hx0 hx1
    · right; exact exEq_vec2_of_coords hx0 hx1
  · rintro (rfl | rfl) <;> simp [exVec2_ofLp_zero, exVec2_ofLp_one] <;> nlinarith [hs]

private lemma sphereInter_v6 (b₃ b₄ : ZMod 2) :
    sphereInter ![exVec2 0 0, exVec2 (exSign b₃ * exSign b₄) (exSign b₃)] ![2, Real.sqrt 2] =
      {exVec2 (2 * exSign b₃ * exSign b₄) 0, exVec2 0 (2 * exSign b₃)} := by
  have hs3 := exSign_sq b₃
  have hs4 := exSign_sq b₄
  let τ := exSign b₃ * exSign b₄
  let σ := exSign b₃
  have hτ : τ ^ 2 = 1 := by dsimp only [τ]; nlinarith [hs3, hs4]
  have hσ : σ ^ 2 = 1 := hs3
  ext x
  rw [sphereInter_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_fin_one,
    dist_eq_iff_coords (by norm_num), dist_eq_iff_coords (Real.sqrt_nonneg 2),
    Real.sq_sqrt (by norm_num), Set.mem_insert_iff, Set.mem_singleton_iff,
    show exSign b₃ * exSign b₄ = τ from rfl, show exSign b₃ = σ from rfl,
    show 2 * exSign b₃ * exSign b₄ = 2 * τ from by dsimp only [τ]; ring,
    show 2 * exSign b₃ = 2 * σ from rfl]
  constructor
  · rintro ⟨h1, h2⟩
    have hlin : τ * x.ofLp 0 + σ * x.ofLp 1 = 2 := by
      have : -2 * τ * x.ofLp 0 - 2 * σ * x.ofLp 1 + (τ ^ 2 + σ ^ 2) = -2 := by linarith
      rw [hτ, hσ] at this
      linarith
    have hx1 : σ * x.ofLp 1 = 2 - τ * x.ofLp 0 := by linarith
    have hquad : x.ofLp 0 * (x.ofLp 0 - 2 * τ) = 0 := by
      have hx1sq : x.ofLp 1 ^ 2 = (2 - τ * x.ofLp 0) ^ 2 := by
        calc x.ofLp 1 ^ 2 = σ ^ 2 * x.ofLp 1 ^ 2 := by rw [hσ, one_mul]
          _ = (σ * x.ofLp 1) ^ 2 := by ring
          _ = (2 - τ * x.ofLp 0) ^ 2 := by rw [hx1]
      have : x.ofLp 0 ^ 2 + (2 - τ * x.ofLp 0) ^ 2 = 4 := by rw [← hx1sq]; linarith
      nlinarith [hτ]
    rcases mul_eq_zero.mp hquad with hx0 | hx0
    · right
      have hy : x.ofLp 1 = 2 * σ := by
        have hσx : σ * x.ofLp 1 = 2 := by rw [hx0, mul_zero, sub_zero] at hx1; exact hx1
        calc x.ofLp 1 = σ ^ 2 * x.ofLp 1 := by rw [hσ, one_mul]
          _ = σ * (σ * x.ofLp 1) := by ring
          _ = 2 * σ := by rw [hσx]; ring
      exact exEq_vec2_of_coords hx0 hy
    · left
      have hx0' : x.ofLp 0 = 2 * τ := by linarith
      have hy : x.ofLp 1 = 0 := by
        have hσx : σ * x.ofLp 1 = 0 := by rw [hx0'] at hx1; nlinarith [hτ]
        calc x.ofLp 1 = σ ^ 2 * x.ofLp 1 := by rw [hσ, one_mul]
          _ = σ * (σ * x.ofLp 1) := by ring
          _ = 0 := by rw [hσx, mul_zero]
      exact exEq_vec2_of_coords hx0' hy
  · rintro (rfl | rfl) <;> simp [exVec2_ofLp_zero, exVec2_ofLp_one] <;> constructor <;>
      nlinarith [hτ, hσ]

/-- Explicit closed-form coordinates `exPos s i` of every vertex `i : Fin 7` under branch code
`s : ↥B → ZMod 2`. -/
def exPos (s : ↥(branchVertices 2 7) → ZMod 2) : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => exVec2 0 0
  | 1 => exVec2 (-2) 0
  | 2 => exVec2 0 (2 * exSign (s ⟨2, by rw [exBranchVertices]; decide⟩))
  | 3 =>
    exVec2
      (exSign (s ⟨2, by rw [exBranchVertices]; decide⟩) *
        exSign (s ⟨3, by rw [exBranchVertices]; decide⟩))
      (exSign (s ⟨2, by rw [exBranchVertices]; decide⟩))
  | 4 =>
    exVec2
      (2 * exSign (s ⟨2, by rw [exBranchVertices]; decide⟩) *
        exSign (s ⟨4, by rw [exBranchVertices]; decide⟩))
      (2 * exSign (s ⟨2, by rw [exBranchVertices]; decide⟩))
  | 5 =>
    if s ⟨3, by rw [exBranchVertices]; decide⟩ = s ⟨5, by rw [exBranchVertices]; decide⟩ then
      exVec2
        (2 * exSign (s ⟨2, by rw [exBranchVertices]; decide⟩) *
          exSign (s ⟨3, by rw [exBranchVertices]; decide⟩))
        0
    else
      exVec2 0 (2 * exSign (s ⟨2, by rw [exBranchVertices]; decide⟩))
  | 6 => exVec2 (-1) (exSign (s ⟨6, by rw [exBranchVertices]; decide⟩))

private lemma exLaterate_pair {p : Fin 2 → EuclideanSpace ℝ (Fin 2)} {r : Fin 2 → ℝ}
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hsph : sphereInter p r = {a, b})
    {bit : ZMod 2} {y : EuclideanSpace ℝ (Fin 2)} (hy : y = a ∨ y = b)
    (hbit : orientationBit (by decide : 1 ≤ 2) p y = bit) :
    laterate (by decide : 1 ≤ 2) p r bit = y := by
  have h1 := affineIndependent_of_two_mem_sphereInter (by decide : 1 ≤ 2) hab hsph
  have hsph' : sphereInter p r = {b, a} := by rw [hsph, Set.pair_comm]
  have h2 := affineIndependent_of_two_mem_sphereInter (by decide : 1 ≤ 2) hab.symm hsph'
  rcases hy with rfl | rfl
  · exact laterate_eq_of_mem_sphereInter (by decide : 1 ≤ 2) h1.1
      (by rw [hsph]; exact Set.mem_insert _ _) h1.2.1 hbit
  · exact laterate_eq_of_mem_sphereInter (by decide : 1 ≤ 2) h2.1
      (by rw [hsph']; exact Set.mem_insert _ _) h2.2.1 hbit

private lemma exStep_v2 (s : ↥(branchVertices 2 7) → ZMod 2) :
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![exPos s 0, exPos s 1]
    let r : Fin 2 → ℝ := ![exD s(0, 2), exD s(1, 2)]
    sphereInter p r = {exVec2 0 2, exVec2 0 (-2)} ∧
      exVec2 0 2 ≠ exVec2 0 (-2) ∧
      laterate (by decide : 1 ≤ 2) p r (s ⟨2, by rw [exBranchVertices]; decide⟩) = exPos s 2 := by
  intro p r
  have hp : p = ![exVec2 0 0, exVec2 (-2) 0] := rfl
  have hr : r = ![2, 2 * Real.sqrt 2] :=
    fin2_fun_eq r exD_values.2.1 exD_values.2.2.1
  have hsph : sphereInter p r = {exVec2 0 2, exVec2 0 (-2)} := by
    rw [hp, hr]; exact sphereInter_v3
  have hne : exVec2 0 2 ≠ exVec2 0 (-2) := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
    norm_num [exVec2_ofLp_one] at this
  refine ⟨hsph, hne, ?_⟩
  have hdet : orientationDet (by decide : 1 ≤ 2) p (exPos s 2) =
      -(4 * exSign (s ⟨2, by rw [exBranchVertices]; decide⟩)) := by
    rw [orientationDet_two, hp]
    simp only [exPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      exVec2_ofLp_zero, exVec2_ofLp_one]
    ring
  have hbit := orientationBit_of_sign (by norm_num) hdet
  have hor : exPos s 2 = exVec2 0 2 ∨ exPos s 2 = exVec2 0 (-2) := by
    rcases zmod2_cases (s ⟨2, by rw [exBranchVertices]; decide⟩) with h2 | h2
    · right; simp [exPos, exSign, h2]
    · left; simp [exPos, exSign, h2]
  exact exLaterate_pair hne hsph hor hbit

private lemma exStep_v3 (s : ↥(branchVertices 2 7) → ZMod 2) :
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![exPos s 0, exPos s 2]
    let r : Fin 2 → ℝ := ![exD s(0, 3), exD s(2, 3)]
    let b₂ := s ⟨2, by rw [exBranchVertices]; decide⟩
    sphereInter p r = {exVec2 1 (exSign b₂), exVec2 (-1) (exSign b₂)} ∧
      exVec2 1 (exSign b₂) ≠ exVec2 (-1) (exSign b₂) ∧
      laterate (by decide : 1 ≤ 2) p r (s ⟨3, by rw [exBranchVertices]; decide⟩) = exPos s 3 := by
  intro p r b₂
  have hp : p = ![exVec2 0 0, exVec2 0 (2 * exSign b₂)] := rfl
  have hr : r = ![Real.sqrt 2, Real.sqrt 2] :=
    fin2_fun_eq r exD_values.2.2.2.1 exD_values.2.2.2.2.1
  have hsph : sphereInter p r = {exVec2 1 (exSign b₂), exVec2 (-1) (exSign b₂)} := by
    rw [hp, hr]; exact sphereInter_v4 b₂
  have hne : exVec2 1 (exSign b₂) ≠ exVec2 (-1) (exSign b₂) := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    norm_num [exVec2_ofLp_zero] at this
  refine ⟨hsph, hne, ?_⟩
  have hdet : orientationDet (by decide : 1 ≤ 2) p (exPos s 3) =
      -(2 * exSign (s ⟨3, by rw [exBranchVertices]; decide⟩)) := by
    rw [orientationDet_two, hp]
    simp only [exPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      exVec2_ofLp_zero, exVec2_ofLp_one]
    have hsq := exSign_sq b₂
    dsimp only [b₂] at hsq ⊢
    linear_combination -2 * exSign (s ⟨3, by rw [exBranchVertices]; decide⟩) * hsq
  have hbit := orientationBit_of_sign (by norm_num) hdet
  have hor : exPos s 3 = exVec2 1 (exSign b₂) ∨ exPos s 3 = exVec2 (-1) (exSign b₂) := by
    rcases zmod2_cases (s ⟨2, by rw [exBranchVertices]; decide⟩) with h2 | h2 <;>
      rcases zmod2_cases (s ⟨3, by rw [exBranchVertices]; decide⟩) with h3 | h3
    · left; simp [exPos, exSign, h2, h3, b₂]
    · right; simp [exPos, exSign, h2, h3, b₂]
    · right; simp [exPos, exSign, h2, h3, b₂]
    · left; simp [exPos, exSign, h2, h3, b₂]
  exact exLaterate_pair hne hsph hor hbit

private lemma exStep_v4 (s : ↥(branchVertices 2 7) → ZMod 2) :
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![exPos s 0, exPos s 2]
    let r : Fin 2 → ℝ := ![exD s(0, 4), exD s(2, 4)]
    let b₂ := s ⟨2, by rw [exBranchVertices]; decide⟩
    sphereInter p r = {exVec2 2 (2 * exSign b₂), exVec2 (-2) (2 * exSign b₂)} ∧
      exVec2 2 (2 * exSign b₂) ≠ exVec2 (-2) (2 * exSign b₂) ∧
      laterate (by decide : 1 ≤ 2) p r (s ⟨4, by rw [exBranchVertices]; decide⟩) = exPos s 4 := by
  intro p r b₂
  have hp : p = ![exVec2 0 0, exVec2 0 (2 * exSign b₂)] := rfl
  have hr : r = ![2 * Real.sqrt 2, 2] :=
    fin2_fun_eq r exD_values.2.2.2.2.2.1 exD_values.2.2.2.2.2.2.1
  have hsph : sphereInter p r = {exVec2 2 (2 * exSign b₂), exVec2 (-2) (2 * exSign b₂)} := by
    rw [hp, hr]; exact sphereInter_v5 b₂
  have hne : exVec2 2 (2 * exSign b₂) ≠ exVec2 (-2) (2 * exSign b₂) := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    norm_num [exVec2_ofLp_zero] at this
  refine ⟨hsph, hne, ?_⟩
  have hdet : orientationDet (by decide : 1 ≤ 2) p (exPos s 4) =
      -(4 * exSign (s ⟨4, by rw [exBranchVertices]; decide⟩)) := by
    rw [orientationDet_two, hp]
    simp only [exPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      exVec2_ofLp_zero, exVec2_ofLp_one]
    have hsq := exSign_sq b₂
    dsimp only [b₂] at hsq ⊢
    linear_combination -4 * exSign (s ⟨4, by rw [exBranchVertices]; decide⟩) * hsq
  have hbit := orientationBit_of_sign (by norm_num) hdet
  have hor :
      exPos s 4 = exVec2 2 (2 * exSign b₂) ∨ exPos s 4 = exVec2 (-2) (2 * exSign b₂) := by
    rcases zmod2_cases (s ⟨2, by rw [exBranchVertices]; decide⟩) with h2 | h2 <;>
      rcases zmod2_cases (s ⟨4, by rw [exBranchVertices]; decide⟩) with h4 | h4
    · left; simp [exPos, exSign, h2, h4, b₂]
    · right; simp [exPos, exSign, h2, h4, b₂]
    · right; simp [exPos, exSign, h2, h4, b₂]
    · left; simp [exPos, exSign, h2, h4, b₂]
  exact exLaterate_pair hne hsph hor hbit

private lemma exStep_v5 (s : ↥(branchVertices 2 7) → ZMod 2) :
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![exPos s 0, exPos s 3]
    let r : Fin 2 → ℝ := ![exD s(0, 5), exD s(3, 5)]
    let b₂ := s ⟨2, by rw [exBranchVertices]; decide⟩
    let b₃ := s ⟨3, by rw [exBranchVertices]; decide⟩
    sphereInter p r = {exVec2 (2 * exSign b₂ * exSign b₃) 0, exVec2 0 (2 * exSign b₂)} ∧
      exVec2 (2 * exSign b₂ * exSign b₃) 0 ≠ exVec2 0 (2 * exSign b₂) ∧
      laterate (by decide : 1 ≤ 2) p r (s ⟨5, by rw [exBranchVertices]; decide⟩) = exPos s 5 := by
  intro p r b₂ b₃
  have hp : p = ![exVec2 0 0, exVec2 (exSign b₂ * exSign b₃) (exSign b₂)] := rfl
  have hr : r = ![2, Real.sqrt 2] :=
    fin2_fun_eq r exD_values.2.2.2.2.2.2.2.1 exD_values.2.2.2.2.2.2.2.2.1
  have hsph :
      sphereInter p r = {exVec2 (2 * exSign b₂ * exSign b₃) 0, exVec2 0 (2 * exSign b₂)} := by
    rw [hp, hr]; exact sphereInter_v6 b₂ b₃
  have hne : exVec2 (2 * exSign b₂ * exSign b₃) 0 ≠ exVec2 0 (2 * exSign b₂) := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp only [exVec2_ofLp_zero] at h0
    have hnz : (2 : ℝ) * exSign b₂ * exSign b₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (exSign_ne_zero b₂)) (exSign_ne_zero b₃)
    exact hnz h0
  refine ⟨hsph, hne, ?_⟩
  have hdet : orientationDet (by decide : 1 ≤ 2) p (exPos s 5) =
      -(2 * exSign (s ⟨5, by rw [exBranchVertices]; decide⟩)) := by
    rw [orientationDet_two, hp]
    simp only [exPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    dsimp only [b₂, b₃]
    rcases zmod2_cases (s ⟨2, by rw [exBranchVertices]; decide⟩) with h2 | h2 <;>
      rcases zmod2_cases (s ⟨3, by rw [exBranchVertices]; decide⟩) with h3 | h3 <;>
      rcases zmod2_cases (s ⟨5, by rw [exBranchVertices]; decide⟩) with h5 | h5 <;>
      simp [h2, h3, h5, exSign, exVec2_ofLp_zero, exVec2_ofLp_one]
  have hbit := orientationBit_of_sign (by norm_num) hdet
  have hor : exPos s 5 = exVec2 (2 * exSign b₂ * exSign b₃) 0 ∨
      exPos s 5 = exVec2 0 (2 * exSign b₂) := by
    by_cases h35 : s ⟨3, by rw [exBranchVertices]; decide⟩ =
        s ⟨5, by rw [exBranchVertices]; decide⟩
    · left; simp [exPos, h35, b₂, b₃]
    · right; simp [exPos, h35, b₂]
  exact exLaterate_pair hne hsph hor hbit

private lemma exStep_v6 (s : ↥(branchVertices 2 7) → ZMod 2) :
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![exPos s 0, exPos s 1]
    let r : Fin 2 → ℝ := ![exD s(0, 6), exD s(1, 6)]
    sphereInter p r = {exVec2 (-1) 1, exVec2 (-1) (-1)} ∧
      exVec2 (-1) 1 ≠ exVec2 (-1) (-1) ∧
      laterate (by decide : 1 ≤ 2) p r (s ⟨6, by rw [exBranchVertices]; decide⟩) = exPos s 6 := by
  intro p r
  have hp : p = ![exVec2 0 0, exVec2 (-2) 0] := rfl
  have hr : r = ![Real.sqrt 2, Real.sqrt 2] :=
    fin2_fun_eq r exD_values.2.2.2.2.2.2.2.2.2.1 exD_values.2.2.2.2.2.2.2.2.2.2.1
  have hsph : sphereInter p r = {exVec2 (-1) 1, exVec2 (-1) (-1)} := by
    rw [hp, hr]; exact sphereInter_v7
  have hne : exVec2 (-1) 1 ≠ exVec2 (-1) (-1) := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
    norm_num [exVec2_ofLp_one] at this
  refine ⟨hsph, hne, ?_⟩
  have hdet : orientationDet (by decide : 1 ≤ 2) p (exPos s 6) =
      -(2 * exSign (s ⟨6, by rw [exBranchVertices]; decide⟩)) := by
    rw [orientationDet_two, hp]
    simp only [exPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      exVec2_ofLp_zero, exVec2_ofLp_one]
    ring
  have hbit := orientationBit_of_sign (by norm_num) hdet
  have hor : exPos s 6 = exVec2 (-1) 1 ∨ exPos s 6 = exVec2 (-1) (-1) := by
    rcases zmod2_cases (s ⟨6, by rw [exBranchVertices]; decide⟩) with h6 | h6
    · right; simp [exPos, exSign, h6]
    · left; simp [exPos, exSign, h6]
  exact exLaterate_pair hne hsph hor hbit

private lemma pred_frame_eq {i a b : Fin 7} (hUi : exU i = {a, b}) (hi : 2 ≤ i.1) (hab : a < b)
    (f : Fin 7 → EuclideanSpace ℝ (Fin 2)) :
    (fun j : Fin 2 ↦ f (predEnum exOrder hi j)) = ![f a, f b] := by
  have hpe := predEnum_pair hi hUi hab
  ext j; fin_cases j <;> simp [hpe.1, hpe.2]

private lemma pred_dist_eq {i a b : Fin 7} (hUi : exU i = {a, b}) (hi : 2 ≤ i.1) (hab : a < b) :
    (fun j : Fin 2 ↦ exD s(predEnum exOrder hi j, i)) = ![exD s(a, i), exD s(b, i)] := by
  have hpe := predEnum_pair hi hUi hab
  ext j; fin_cases j <;> simp [hpe.1, hpe.2]

private lemma exBranchEmbedding_eq (s : ↥(branchVertices 2 7) → ZMod 2) (i : Fin 7) :
    branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s i = exPos s i := by
  have h0 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 0 = exPos s 0 := by
    rw [branchEmbedding_seed (by decide : 1 ≤ 2) exOrder exX0 exD s (by decide)]; rfl
  have h1 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 1 = exPos s 1 := by
    rw [branchEmbedding_seed (by decide : 1 ≤ 2) exOrder exX0 exD s (by decide)]; rfl
  have h2 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 2 = exPos s 2 := by
    rw [branchEmbedding_succ (by decide : 1 ≤ 2) exOrder exX0 exD s (by decide),
      pred_frame_eq exU_2 (by decide) (by decide), pred_dist_eq exU_2 (by decide) (by decide),
      h0, h1]
    exact (exStep_v2 s).2.2
  have h3 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 3 = exPos s 3 := by
    rw [branchEmbedding_succ (by decide : 1 ≤ 2) exOrder exX0 exD s (by decide),
      pred_frame_eq exU_3 (by decide) (by decide), pred_dist_eq exU_3 (by decide) (by decide),
      h0, h2]
    exact (exStep_v3 s).2.2
  have h4 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 4 = exPos s 4 := by
    rw [branchEmbedding_succ (by decide : 1 ≤ 2) exOrder exX0 exD s (by decide),
      pred_frame_eq exU_4 (by decide) (by decide), pred_dist_eq exU_4 (by decide) (by decide),
      h0, h2]
    exact (exStep_v4 s).2.2
  have h5 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 5 = exPos s 5 := by
    rw [branchEmbedding_succ (by decide : 1 ≤ 2) exOrder exX0 exD s (by decide),
      pred_frame_eq exU_5 (by decide) (by decide), pred_dist_eq exU_5 (by decide) (by decide),
      h0, h3]
    exact (exStep_v5 s).2.2
  have h6 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 6 = exPos s 6 := by
    rw [branchEmbedding_succ (by decide : 1 ≤ 2) exOrder exX0 exD s (by decide),
      pred_frame_eq exU_6 (by decide) (by decide), pred_dist_eq exU_6 (by decide) (by decide),
      h0, h1]
    exact (exStep_v6 s).2.2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- Nondegeneracy holds across all 32 branch codes of the
worked example. -/
theorem exNondegenerate : IsNondegenerateParams (by decide : 1 ≤ 2) exOrder exX0 exD := by
  rw [isNondegenerateParams_def]
  intro s i hi
  dsimp only
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    fin_cases i <;> simp
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · rw [pred_frame_eq exU_2 hi (by decide), pred_dist_eq exU_2 hi (by decide)]
    simp only [exBranchEmbedding_eq]
    exact ⟨_, _, (exStep_v2 s).2.1, (exStep_v2 s).1⟩
  · rw [pred_frame_eq exU_3 hi (by decide), pred_dist_eq exU_3 hi (by decide)]
    simp only [exBranchEmbedding_eq]
    exact ⟨_, _, (exStep_v3 s).2.1, (exStep_v3 s).1⟩
  · rw [pred_frame_eq exU_4 hi (by decide), pred_dist_eq exU_4 hi (by decide)]
    simp only [exBranchEmbedding_eq]
    exact ⟨_, _, (exStep_v4 s).2.1, (exStep_v4 s).1⟩
  · rw [pred_frame_eq exU_5 hi (by decide), pred_dist_eq exU_5 hi (by decide)]
    simp only [exBranchEmbedding_eq]
    exact ⟨_, _, (exStep_v5 s).2.1, (exStep_v5 s).1⟩
  · rw [pred_frame_eq exU_6 hi (by decide), pred_dist_eq exU_6 hi (by decide)]
    simp only [exBranchEmbedding_eq]
    exact ⟨_, _, (exStep_v6 s).2.1, (exStep_v6 s).1⟩

/-- The reference branch code `s* = (1, 1, 1, 1, 1)` producing `exRefPos`. -/
def exRefCode : ↥(branchVertices 2 7) → ZMod 2 :=
  fun _ ↦ 1

/-- Evaluating `branchEmbedding` at `exRefCode` recovers the reference positions `exRefPos`. -/
theorem exBranchEmbedding_refCode (i : Fin 7) :
    branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD exRefCode i = exRefPos i := by
  rw [exBranchEmbedding_eq]
  fin_cases i <;> simp [exRefPos, exPos, exRefCode, exSign]

/-- The reference branch code `exRefCode` lies in `fullSolutionSet`. -/
theorem exRefCode_mem_fullSolutionSet :
    exRefCode ∈ fullSolutionSet (by decide : 1 ≤ 2) exOrder exX0 exD := by
  rw [mem_fullSolutionSet]
  intro e _ a b hab
  rw [exBranchEmbedding_refCode a, exBranchEmbedding_refCode b, hab, exD_mk]

/-- The worked-example full solution set `Ξ` is nonempty. -/
theorem exNonempty_fullSolutionSet :
    (fullSolutionSet (by decide : 1 ≤ 2) exOrder exX0 exD).Nonempty :=
  ⟨exRefCode, exRefCode_mem_fullSolutionSet⟩

/-! ### Mirror separation -/

private lemma exPruningDist_34 (s : ↥(branchVertices 2 7) → ZMod 2) :
    dist (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 3)
        (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 4) ^ 2 =
      if s ⟨3, by rw [exBranchVertices]; decide⟩ = s ⟨4, by rw [exBranchVertices]; decide⟩ then 2
      else 10 := by
  rw [exBranchEmbedding_eq, exBranchEmbedding_eq, dist_sq_coords]
  simp only [exPos, exVec2_ofLp_zero, exVec2_ofLp_one]
  rcases zmod2_cases (s ⟨2, by rw [exBranchVertices]; decide⟩) with h2 | h2 <;>
    rcases zmod2_cases (s ⟨3, by rw [exBranchVertices]; decide⟩) with h3 | h3 <;>
    rcases zmod2_cases (s ⟨4, by rw [exBranchVertices]; decide⟩) with h4 | h4 <;>
    simp [h2, h3, h4, exSign] <;> norm_num

private lemma exPruningDist_25 (s : ↥(branchVertices 2 7) → ZMod 2) :
    dist (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 2)
        (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 5) ^ 2 =
      if s ⟨3, by rw [exBranchVertices]; decide⟩ = s ⟨5, by rw [exBranchVertices]; decide⟩ then 8
      else 0 := by
  rw [exBranchEmbedding_eq, exBranchEmbedding_eq, dist_sq_coords]
  simp only [exPos, exVec2_ofLp_zero, exVec2_ofLp_one]
  by_cases h35 : s ⟨3, by rw [exBranchVertices]; decide⟩ = s ⟨5, by rw [exBranchVertices]; decide⟩
  · simp only [h35, ↓reduceIte, exVec2_ofLp_zero, exVec2_ofLp_one]
    have hsq2 := exSign_sq (s ⟨2, by rw [exBranchVertices]; decide⟩)
    have hsq5 := exSign_sq (s ⟨5, by rw [exBranchVertices]; decide⟩)
    nlinarith [hsq2, hsq5]
  · simp only [h35, ↓reduceIte, exVec2_ofLp_zero, exVec2_ofLp_one]
    ring

/-- Mirror separation holds for the concrete worked-example
realization: any shift `h ∉ K_F` changes the squared distance of either `{v₄,v₅}` or `{v₃,v₆}`
for every branch code `s`. -/
theorem exMirrorSeparated : IsMirrorSeparated (by decide : 1 ≤ 2) exOrder exX0 exD := by
  rw [isMirrorSeparated_iff]
  intro h hh s
  rw [exMem_feasibleShiftSpace] at hh
  have hmem3 : (3 : Fin 7) ∈ constrainedBranches 2 exG exU := by
    rw [exConstrainedBranches]; decide
  have hmem4 : (4 : Fin 7) ∈ constrainedBranches 2 exG exU := by
    rw [exConstrainedBranches]; decide
  have hmem5 : (5 : Fin 7) ∈ constrainedBranches 2 exG exU := by
    rw [exConstrainedBranches]; decide
  have hnot : h (exBcEquiv 1) ≠ h (exBcEquiv 2) ∨ h (exBcEquiv 1) ≠ h (exBcEquiv 3) := by
    by_contra hboth
    push Not at hboth
    exact hh ⟨hboth.1, hboth.1.symm.trans hboth.2⟩
  rcases hnot with h34 | h35
  · refine ⟨s(3, 4), exActiveEdge_34, 3, 4, rfl, ?_⟩
    rw [exPruningDist_34, exPruningDist_34]
    have ha : (s + extendZero 2 exG exU h) ⟨3, by rw [exBranchVertices]; decide⟩ =
        s ⟨3, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 1) := by
      rw [Pi.add_apply, extendZero_apply_of_mem h hmem3]
      congr 2
      exact Subtype.ext (by simp [exBcEquiv_val])
    have hb : (s + extendZero 2 exG exU h) ⟨4, by rw [exBranchVertices]; decide⟩ =
        s ⟨4, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 2) := by
      rw [Pi.add_apply, extendZero_apply_of_mem h hmem4]
      congr 2
      exact Subtype.ext (by simp [exBcEquiv_val])
    rw [ha, hb]
    have hne : ((s ⟨3, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 1) =
        s ⟨4, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 2)) ↔
        s ⟨3, by rw [exBranchVertices]; decide⟩ ≠ s ⟨4, by rw [exBranchVertices]; decide⟩) := by
      rcases zmod2_cases (h (exBcEquiv 1)) with h1 | h1 <;>
        rcases zmod2_cases (h (exBcEquiv 2)) with h2 | h2
      · exact absurd (h1.trans h2.symm) h34
      · rcases zmod2_cases (s ⟨3, by rw [exBranchVertices]; decide⟩) with hs3 | hs3 <;>
          rcases zmod2_cases (s ⟨4, by rw [exBranchVertices]; decide⟩) with hs4 | hs4 <;>
          (rw [h1, h2, hs3, hs4]; decide)
      · rcases zmod2_cases (s ⟨3, by rw [exBranchVertices]; decide⟩) with hs3 | hs3 <;>
          rcases zmod2_cases (s ⟨4, by rw [exBranchVertices]; decide⟩) with hs4 | hs4 <;>
          (rw [h1, h2, hs3, hs4]; decide)
      · exact absurd (h1.trans h2.symm) h34
    by_cases hL : s ⟨3, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 1) =
        s ⟨4, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 2)
    · rw [ite_eq_left hL, ite_eq_right (hne.mp hL)]
      norm_num
    · rw [ite_eq_right hL, ite_eq_left (not_not.mp (hne.not.mp hL))]
      norm_num
  · refine ⟨s(2, 5), exActiveEdge_25, 2, 5, rfl, ?_⟩
    rw [exPruningDist_25, exPruningDist_25]
    have ha : (s + extendZero 2 exG exU h) ⟨3, by rw [exBranchVertices]; decide⟩ =
        s ⟨3, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 1) := by
      rw [Pi.add_apply, extendZero_apply_of_mem h hmem3]
      congr 2
      exact Subtype.ext (by simp [exBcEquiv_val])
    have hb : (s + extendZero 2 exG exU h) ⟨5, by rw [exBranchVertices]; decide⟩ =
        s ⟨5, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 3) := by
      rw [Pi.add_apply, extendZero_apply_of_mem h hmem5]
      congr 2
      exact Subtype.ext (by simp [exBcEquiv_val])
    rw [ha, hb]
    have hne : ((s ⟨3, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 1) =
        s ⟨5, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 3)) ↔
        s ⟨3, by rw [exBranchVertices]; decide⟩ ≠ s ⟨5, by rw [exBranchVertices]; decide⟩) := by
      rcases zmod2_cases (h (exBcEquiv 1)) with h1 | h1 <;>
        rcases zmod2_cases (h (exBcEquiv 3)) with h3 | h3
      · exact absurd (h1.trans h3.symm) h35
      · rcases zmod2_cases (s ⟨3, by rw [exBranchVertices]; decide⟩) with hs3 | hs3 <;>
          rcases zmod2_cases (s ⟨5, by rw [exBranchVertices]; decide⟩) with hs5 | hs5 <;>
          (rw [h1, h3, hs3, hs5]; decide)
      · rcases zmod2_cases (s ⟨3, by rw [exBranchVertices]; decide⟩) with hs3 | hs3 <;>
          rcases zmod2_cases (s ⟨5, by rw [exBranchVertices]; decide⟩) with hs5 | hs5 <;>
          (rw [h1, h3, hs3, hs5]; decide)
      · exact absurd (h1.trans h3.symm) h35
    by_cases hL : s ⟨3, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 1) =
        s ⟨5, by rw [exBranchVertices]; decide⟩ + h (exBcEquiv 3)
    · rw [ite_eq_left hL, ite_eq_right (hne.mp hL)]
      norm_num
    · rw [ite_eq_right hL, ite_eq_left (not_not.mp (hne.not.mp hL))]
      norm_num

/-! ### Physical generator deformations and rank-count verification (`|Ξ| = 8`) -/

/-- Deforming the reference solution by the violating cone generator `g₅` maps `v₅` to `(-2, 2)`
and violates edge `{v₄, v₅}` (`dist = √10 ≠ √2`). -/
theorem exDeform_g5_violates :
    let s := exRefCode + extendZero 2 exG exU (genMask 2 exG exU (exGenEquiv 2))
    branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 4 = exVec2 (-2) 2 ∧
      dist (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 3)
          (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 4) = Real.sqrt 10 ∧
      Real.sqrt 10 ≠ exD s(3, 4) := by
  intro s
  have hs2 : s ⟨2, by rw [exBranchVertices]; decide⟩ = 1 := by
    simp [s, exRefCode, extendZero_apply_of_mem, genMask_apply, exGenSupport_eq,
      exConstrainedBranches]
  have hs3 : s ⟨3, by rw [exBranchVertices]; decide⟩ = 1 := by
    simp [s, exRefCode, extendZero_apply_of_mem, genMask_apply, exGenSupport_eq,
      exConstrainedBranches]
  have hs4 : s ⟨4, by rw [exBranchVertices]; decide⟩ = 0 := by
    simp only [s, Pi.add_apply, exRefCode]
    rw [extendZero_apply_of_mem _ (by rw [exConstrainedBranches]; decide), genMask_apply,
      exGenSupport_eq]
    decide
  have hpos4 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 4 = exVec2 (-2) 2 := by
    rw [exBranchEmbedding_eq]
    simp [exPos, hs2, hs4, exSign]
  refine ⟨hpos4, ?_, ?_⟩
  · rw [exBranchEmbedding_eq, hpos4]
    simpa [exPos, hs2, hs3, exSign] using
      dist_vec2_eq_sqrt (x₁ := 1) (y₁ := 1) (x₂ := -2) (y₂ := 2) (s := 10)
        (by norm_num) (by norm_num)
  · rw [exD_values.2.2.2.2.2.2.2.2.2.2.2.2]
    intro h
    have hsq : Real.sqrt 10 ^ 2 = Real.sqrt 2 ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Deforming the reference solution by the violating cone generator `g₄` yields
`v₄'=(-1,1), v₆'=(-2,0)`, preserving `{v₃,v₆}` while violating `{v₄,v₅}` (`dist = √10 ≠ √2`). -/
theorem exDeform_g4_violates :
    let s := exRefCode + extendZero 2 exG exU (genMask 2 exG exU (exGenEquiv 1))
    branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 3 = exVec2 (-1) 1 ∧
      branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 5 = exVec2 (-2) 0 ∧
      dist (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 2)
          (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 5) = exD s(2, 5) ∧
      dist (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 3)
          (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 4) = Real.sqrt 10 := by
  intro s
  have hs2 : s ⟨2, by rw [exBranchVertices]; decide⟩ = 1 := by
    simp [s, exRefCode, extendZero_apply_of_mem, genMask_apply, exGenSupport_eq,
      exConstrainedBranches]
  have hs3 : s ⟨3, by rw [exBranchVertices]; decide⟩ = 0 := by
    simp only [s, Pi.add_apply, exRefCode]
    rw [extendZero_apply_of_mem _ (by rw [exConstrainedBranches]; decide), genMask_apply,
      exGenSupport_eq]
    decide
  have hs4 : s ⟨4, by rw [exBranchVertices]; decide⟩ = 1 := by
    simp [s, exRefCode, extendZero_apply_of_mem, genMask_apply, exGenSupport_eq,
      exConstrainedBranches]
  have hs5 : s ⟨5, by rw [exBranchVertices]; decide⟩ = 0 := by
    simp only [s, Pi.add_apply, exRefCode]
    rw [extendZero_apply_of_mem _ (by rw [exConstrainedBranches]; decide), genMask_apply,
      exGenSupport_eq]
    decide
  have hpos3 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 3 = exVec2 (-1) 1 := by
    rw [exBranchEmbedding_eq]; simp [exPos, hs2, hs3, exSign]
  have hpos5 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 5 = exVec2 (-2) 0 := by
    rw [exBranchEmbedding_eq]; simp [exPos, hs2, hs3, hs5, exSign]
  refine ⟨hpos3, hpos5, ?_, ?_⟩
  · rw [exBranchEmbedding_eq, hpos5, exD_values.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [exPos, hs2, exSign]
    have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      have : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    simpa [hsqrt8] using dist_vec2_eq_sqrt (x₁ := 0) (y₁ := 2) (x₂ := -2) (y₂ := 0) (s := 8)
      (by norm_num) (by norm_num)
  · rw [hpos3, exBranchEmbedding_eq]
    simpa [exPos, hs2, hs4, exSign] using
      dist_vec2_eq_sqrt (x₁ := -1) (y₁ := 1) (x₂ := 2) (y₂ := 2) (s := 10)
        (by norm_num) (by norm_num)

/-- Deforming the reference solution by the violating cone generator `g₆` yields `v₆' = (0, 2)`,
collapsing `{v₃, v₆}` to length `0 ≠ 2√2`. -/
theorem exDeform_g6_violates :
    let s := exRefCode + extendZero 2 exG exU (genMask 2 exG exU (exGenEquiv 3))
    branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 5 = exVec2 0 2 ∧
      dist (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 2)
          (branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 5) = 0 := by
  intro s
  have hs2 : s ⟨2, by rw [exBranchVertices]; decide⟩ = 1 := by
    simp [s, exRefCode, extendZero_apply_of_mem, genMask_apply, exGenSupport_eq,
      exConstrainedBranches]
  have hs3 : s ⟨3, by rw [exBranchVertices]; decide⟩ = 1 := by
    simp [s, exRefCode, extendZero_apply_of_mem, genMask_apply, exGenSupport_eq,
      exConstrainedBranches]
  have hs5 : s ⟨5, by rw [exBranchVertices]; decide⟩ = 0 := by
    simp only [s, Pi.add_apply, exRefCode]
    rw [extendZero_apply_of_mem _ (by rw [exConstrainedBranches]; decide), genMask_apply,
      exGenSupport_eq]
    decide
  have hpos5 : branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 5 = exVec2 0 2 := by
    rw [exBranchEmbedding_eq]; simp [exPos, hs2, hs3, hs5, exSign]
  refine ⟨hpos5, ?_⟩
  rw [hpos5, exBranchEmbedding_eq]
  simp [exPos, hs2, exSign]

/-- Applying the kernel-compatible shift `g₄ ⊕ g₅` (equivalently `g_{C₁}`) produces
`v₄'=(-1,1), v₅'=(-2,2), v₆'=(-2,0)`, yielding a valid realization in `Ξ_F`. -/
theorem exKernelShift_c1_feasible :
    let h := genMask 2 exG exU (exGenEquiv 1) + genMask 2 exG exU (exGenEquiv 2)
    let s := exRefCode + extendZero 2 exG exU h
    h = genMask 2 exG exU (exGenEquiv 5) ∧
      branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 3 = exVec2 (-1) 1 ∧
      branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 4 = exVec2 (-2) 2 ∧
      branchEmbedding (by decide : 1 ≤ 2) exOrder exX0 exD s 5 = exVec2 (-2) 0 ∧
      restrictToConstrained 2 exG exU s ∈
        constrainedSolutionSet (by decide : 1 ≤ 2) exOrder exX0 exD := by
  intro h s
  have hh : h = genMask 2 exG exU (exGenEquiv 5) := by
    ext q
    dsimp only [h]
    rw [Pi.add_apply, genMask_apply, genMask_apply, genMask_apply, exGenSupport_eq,
      exGenSupport_eq, exGenSupport_eq]
    obtain ⟨i, rfl⟩ := exBcEquiv.surjective q
    fin_cases i <;> simp [exBcEquiv_val]
  have hs2 : s ⟨2, by rw [exBranchVertices]; decide⟩ = 1 := by
    simp [s, hh, exRefCode, extendZero_apply_of_mem, genMask_apply, exGenSupport_eq,
      exConstrainedBranches]
  have hs3 : s ⟨3, by rw [exBranchVertices]; decide⟩ = 0 := by
    simp only [s, hh, Pi.add_apply, exRefCode]
    rw [extendZero_apply_of_mem _ (by rw [exConstrainedBranches]; decide), genMask_apply,
      exGenSupport_eq]
    decide
  have hs4 : s ⟨4, by rw [exBranchVertices]; decide⟩ = 0 := by
    simp only [s, hh, Pi.add_apply, exRefCode]
    rw [extendZero_apply_of_mem _ (by rw [exConstrainedBranches]; decide), genMask_apply,
      exGenSupport_eq]
    decide
  have hs5 : s ⟨5, by rw [exBranchVertices]; decide⟩ = 0 := by
    simp only [s, hh, Pi.add_apply, exRefCode]
    rw [extendZero_apply_of_mem _ (by rw [exConstrainedBranches]; decide), genMask_apply,
      exGenSupport_eq]
    decide
  refine ⟨hh, ?_, ?_, ?_, ?_⟩
  · rw [exBranchEmbedding_eq]; simp [exPos, hs2, hs3, exSign]
  · rw [exBranchEmbedding_eq]; simp [exPos, hs2, hs4, exSign]
  · rw [exBranchEmbedding_eq]; simp [exPos, hs2, hs3, hs5, exSign]
  · have hres : restrictToConstrained 2 exG exU s =
        restrictToConstrained 2 exG exU exRefCode + h := by
      ext q
      rw [restrictToConstrained_apply]
      dsimp only [s]
      rw [Pi.add_apply, extendZero_apply_of_mem h q.2,
        ← restrictToConstrained_apply 2 exG exU exRefCode q]
      rfl
    have href_c := (mem_fullSolutionSet_iff exNondegenerate exNonempty_fullSolutionSet
      exRefCode).mp exRefCode_mem_fullSolutionSet
    have hh_mem : h ∈ feasibleShiftSpace 2 exG exU := by
      rw [hh, exMem_feasibleShiftSpace]
      simp [genMask_apply, exGenSupport_eq, exBcEquiv_val]
    rw [mem_feasibleShiftSpace] at hh_mem
    rcases hh_mem with ⟨α, hα, hM⟩
    rw [hres, ← hM]
    exact zero_violation_preservation exNondegenerate hα href_c

/-- Exact solution-count verification: instantiating the Rank-Count
Theorem yields `|Ξ| = 2^(1 + 4 - 2) = 8`. -/
theorem exFullSolutionSet_natCard :
    Nat.card (fullSolutionSet (by decide : 1 ≤ 2) exOrder exX0 exD) = 8 := by
  rw [rank_count_theorem (by decide : 2 ≤ 2) exNondegenerate exMirrorSeparated
    exNonempty_fullSolutionSet, exFreeBranchCount, exRank_fromRows, exRank_violationMatrix]
  norm_num

end Papers.arxiv_2607_27213
