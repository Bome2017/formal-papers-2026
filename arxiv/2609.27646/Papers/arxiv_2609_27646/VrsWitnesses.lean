module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27646.VariableReturnsModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Three-Input Non-Constant-Exponent VRS Cobb--Douglas Witnesses

Intended-domain non-vacuity witnesses on the open convex cone
`Papers.arxiv_2609_27646.witnessDomain3` in `EuclideanSpace ℝ (Fin 3)` for `arXiv:2609.27646`,
exhibiting variable-returns-to-scale Cobb--Douglas models with genuinely non-constant degree-zero
exponent fields (`witnessExpSq3` and `witnessExpDegOne3`) whose local return-to-scale indices are
constant (`2` and `1`).

## Main declarations

- `Papers.arxiv_2609_27646.witnessDomain3`,
  `Papers.arxiv_2609_27646.mem_witnessDomain3_iff`,
  `Papers.arxiv_2609_27646.witnessDomain3_subset_posOrthant`,
  `Papers.arxiv_2609_27646.isOpen_witnessDomain3`,
  `Papers.arxiv_2609_27646.convex_witnessDomain3`,
  `Papers.arxiv_2609_27646.isPreconnected_witnessDomain3`,
  `Papers.arxiv_2609_27646.witnessDomain3_nonempty`.
- `Papers.arxiv_2609_27646.witnessExpSq3`,
  `Papers.arxiv_2609_27646.localReturnToScaleIndex_witnessExpSq3`,
  `Papers.arxiv_2609_27646.localReturnToScaleIndex_witnessExpSq3_apply`,
  `Papers.arxiv_2609_27646.isVrsCobbDouglas_witnessPowerLinear3`,
  `Papers.arxiv_2609_27646.exists_ne_witnessExpSq3_zero`,
  `Papers.arxiv_2609_27646.not_const_witnessExpSq3_zero`.
- `Papers.arxiv_2609_27646.witnessExpDegOne3`,
  `Papers.arxiv_2609_27646.localReturnToScaleIndex_witnessDegOne3`,
  `Papers.arxiv_2609_27646.localReturnToScaleIndex_witnessDegOne3_apply`,
  `Papers.arxiv_2609_27646.isVrsCobbDouglas_witnessDegOne3`,
  `Papers.arxiv_2609_27646.exists_ne_witnessExpDegOne3_zero`,
  `Papers.arxiv_2609_27646.not_const_witnessExpDegOne3_zero`.

## Source correspondence

Supports non-vacuity and sharpness checks for Section 2, Section 3,
and Section 6 of
`A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_27646

noncomputable section

open Set
open scoped ContDiff

private lemma contDiffOn_coord_witness {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ∞ω}
    (α : Fin n) : ContDiffOn ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ x α) U := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj α
  have h : (fun x : EuclideanSpace ℝ (Fin n) ↦ x α) = ⇑L := rfl
  rw [h]
  exact L.contDiff.contDiffOn

/-- Open convex cone `U = {x ∈ ℝ₊³ | x₂ < x₀}` used for non-constant variable-exponent
witnesses in dimension `3`. -/
def witnessDomain3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ posOrthant 3 | x 2 < x 0}

@[simp]
theorem mem_witnessDomain3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ witnessDomain3 ↔ x ∈ posOrthant 3 ∧ x 2 < x 0 :=
  Iff.rfl

/-- The cone `witnessDomain3` lies in the positive orthant `posOrthant 3`. -/
theorem witnessDomain3_subset_posOrthant : witnessDomain3 ⊆ posOrthant 3 :=
  fun _ hx ↦ hx.1

private lemma witnessDomain3_eq_inter :
    witnessDomain3 = posOrthant 3 ∩ {x : EuclideanSpace ℝ (Fin 3) | x 2 < x 0} := by
  ext x
  simp

/-- The witness cone `witnessDomain3` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_witnessDomain3 : IsOpen witnessDomain3 := by
  rw [witnessDomain3_eq_inter]
  refine (isOpen_posOrthant 3).inter ?_
  exact isOpen_lt (EuclideanSpace.proj 2).continuous (EuclideanSpace.proj 0).continuous

/-- The witness cone `witnessDomain3` is convex over `ℝ`. -/
theorem convex_witnessDomain3 : Convex ℝ witnessDomain3 := by
  rw [witnessDomain3_eq_inter]
  refine (convex_posOrthant 3).inter ?_
  intro x hx y hy a b ha hb hab
  have hDiff : 0 < a * (x 0 - x 2) + b * (y 0 - y 2) := by
    have hxPos : 0 < x 0 - x 2 := sub_pos.mpr hx
    have hyPos : 0 < y 0 - y 2 := sub_pos.mpr hy
    rcases eq_or_lt_of_le ha with rfl | haPos
    · have hbOne : b = 1 := by linarith
      simpa [hbOne] using hyPos
    · exact add_pos_of_pos_of_nonneg (mul_pos haPos hxPos) (mul_nonneg hb hyPos.le)
  change (a • x + b • y) 2 < (a • x + b • y) 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- The witness cone `witnessDomain3` is preconnected. -/
theorem isPreconnected_witnessDomain3 : IsPreconnected witnessDomain3 :=
  convex_witnessDomain3.isPreconnected

/-- The witness cone `witnessDomain3` is nonempty. -/
theorem witnessDomain3_nonempty : witnessDomain3.Nonempty := by
  refine ⟨!₂[2, 1, 1], ?_, ?_⟩
  · intro α
    fin_cases α <;> simp
  · simp

private lemma witnessDomain3_log_ratio_pos {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ witnessDomain3) :
    0 < Real.log (x 0 / x 2) := by
  have hxPos := hx.1
  have hGtOne : 1 < x 0 / x 2 := (one_lt_div (hxPos 2)).mpr hx.2
  exact Real.log_pos hGtOne

/-- Non-constant degree-zero variable exponents representing `(x₀ + x₁ + x₂)²` on
`witnessDomain3`. -/
def witnessExpSq3 : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0 => fun x ↦ 2 * Real.log ((x 0 + x 1 + x 2) / x 2) / Real.log (x 0 / x 2)
  | 1 => fun _ ↦ 0
  | 2 => fun x ↦ 2 - 2 * Real.log ((x 0 + x 1 + x 2) / x 2) / Real.log (x 0 / x 2)

@[simp]
theorem witnessExpSq3_zero (x : EuclideanSpace ℝ (Fin 3)) :
    witnessExpSq3 0 x = 2 * Real.log ((x 0 + x 1 + x 2) / x 2) / Real.log (x 0 / x 2) :=
  rfl

@[simp]
theorem witnessExpSq3_one (x : EuclideanSpace ℝ (Fin 3)) : witnessExpSq3 1 x = 0 :=
  rfl

@[simp]
theorem witnessExpSq3_two (x : EuclideanSpace ℝ (Fin 3)) :
    witnessExpSq3 2 x = 2 - 2 * Real.log ((x 0 + x 1 + x 2) / x 2) / Real.log (x 0 / x 2) :=
  rfl

/-- The local return-to-scale index of `witnessExpSq3` is identically `2`. -/
theorem localReturnToScaleIndex_witnessExpSq3 :
    localReturnToScaleIndex witnessExpSq3 = 2 := by
  funext x
  simp only [localReturnToScaleIndex_apply, Fin.sum_univ_three, witnessExpSq3_zero,
    witnessExpSq3_one, witnessExpSq3_two, Pi.ofNat_apply]
  ring

/-- Pointwise return-to-scale index of `witnessExpSq3` equals `2`. -/
theorem localReturnToScaleIndex_witnessExpSq3_apply (x : EuclideanSpace ℝ (Fin 3)) :
    localReturnToScaleIndex witnessExpSq3 x = 2 :=
  congrFun localReturnToScaleIndex_witnessExpSq3 x

/-- `(x₀ + x₁ + x₂)²` with exponents `witnessExpSq3` is a `VRS` Cobb--Douglas model on
`witnessDomain3`. -/
theorem isVrsCobbDouglas_witnessPowerLinear3 :
    IsVrsCobbDouglas witnessDomain3 1 witnessExpSq3 (fun x ↦ (x 0 + x 1 + x 2) ^ 2) := by
  have hf0Cont : ContDiffOn ℝ 2 (witnessExpSq3 0) witnessDomain3 := by
    have hNum : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦
        2 * Real.log ((x 0 + x 1 + x 2) / x 2)) witnessDomain3 := by
      refine contDiffOn_const.mul (ContDiffOn.log ?_ fun x hx ↦ ?_)
      · refine (((contDiffOn_coord_witness 0).add (contDiffOn_coord_witness 1)).add
          (contDiffOn_coord_witness 2)).div
          (contDiffOn_coord_witness 2) fun x hx ↦ (hx.1 2).ne'
      · have hPosSum : 0 < x 0 + x 1 + x 2 := by linarith [hx.1 0, hx.1 1, hx.1 2]
        exact (div_pos hPosSum (hx.1 2)).ne'
    have hDen : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Real.log (x 0 / x 2)) witnessDomain3 := by
      refine ContDiffOn.log ?_ fun x hx ↦ (div_pos (hx.1 0) (hx.1 2)).ne'
      exact (contDiffOn_coord_witness 0).div (contDiffOn_coord_witness 2)
        fun x hx ↦ (hx.1 2).ne'
    exact (hNum.div hDen fun x hx ↦ (witnessDomain3_log_ratio_pos hx).ne').congr
      fun x _ ↦ (witnessExpSq3_zero x).symm
  have hf0Hom : IsHomogeneousOn witnessDomain3 0 (witnessExpSq3 0) := by
    intro x hx t ht _
    simp only [witnessExpSq3_zero, Real.rpow_zero, one_mul, PiLp.smul_apply, smul_eq_mul]
    have hNum : (t * x 0 + t * x 1 + t * x 2) / (t * x 2) = (x 0 + x 1 + x 2) / x 2 := by
      field_simp [ht.ne', (hx.1 2).ne']
    have hDen : (t * x 0) / (t * x 2) = x 0 / x 2 := by
      field_simp [ht.ne', (hx.1 2).ne']
    rw [hNum, hDen]
  refine ⟨isOpen_witnessDomain3, isPreconnected_witnessDomain3, witnessDomain3_subset_posOrthant,
    zero_lt_one, ?_, ?_, ?_⟩
  · intro α
    fin_cases α
    · exact hf0Cont
    · exact contDiffOn_const
    · exact contDiffOn_const.sub hf0Cont
  · intro α
    fin_cases α
    · exact hf0Hom
    · intro x _ t _ _
      simp
    · intro x hx t ht htx
      have h0 := hf0Hom x hx t ht htx
      simp only [witnessExpSq3_zero, Real.rpow_zero, one_mul] at h0
      rw [Real.rpow_zero, one_mul]
      change witnessExpSq3 2 (t • x) = witnessExpSq3 2 x
      rw [witnessExpSq3_two, witnessExpSq3_two, h0]
  · intro x hx
    have hx0 : 0 < x 0 := hx.1 0
    have hx1 : 0 < x 1 := hx.1 1
    have hx2 : 0 < x 2 := hx.1 2
    have hSumPos : 0 < x 0 + x 1 + x 2 := by linarith
    have hLogSub : Real.log (x 0) - Real.log (x 2) ≠ 0 := by
      rw [← Real.log_div hx0.ne' hx2.ne']
      exact (witnessDomain3_log_ratio_pos hx).ne'
    rw [cobbDouglasFun_apply, one_mul, Fin.prod_univ_three, witnessExpSq3_one, Real.rpow_zero,
      mul_one, Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx2, ← Real.exp_add]
    have hArg : Real.log (x 0) * witnessExpSq3 0 x + Real.log (x 2) * witnessExpSq3 2 x =
        2 * Real.log (x 0 + x 1 + x 2) := by
      rw [witnessExpSq3_zero, witnessExpSq3_two,
        Real.log_div hSumPos.ne' hx2.ne', Real.log_div hx0.ne' hx2.ne']
      field_simp [hLogSub]
      ring
    rw [hArg, show (2 : ℝ) * Real.log (x 0 + x 1 + x 2) =
      ((2 : ℕ) : ℝ) * Real.log (x 0 + x 1 + x 2) by norm_num,
      Real.exp_nat_mul, Real.exp_log hSumPos]

/-- There exist two points in `witnessDomain3` where `witnessExpSq3 0` takes distinct values. -/
theorem exists_ne_witnessExpSq3_zero :
    ∃ x ∈ witnessDomain3, ∃ y ∈ witnessDomain3, witnessExpSq3 0 x ≠ witnessExpSq3 0 y := by
  let x : EuclideanSpace ℝ (Fin 3) := !₂[2, 1, 1]
  let y : EuclideanSpace ℝ (Fin 3) := !₂[2, 2, 1]
  have hxMem : x ∈ witnessDomain3 := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · fin_cases α <;> simp [x]
    · simp [x]
  have hyMem : y ∈ witnessDomain3 := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · fin_cases α <;> simp [y]
    · simp [y]
  have hxVal : witnessExpSq3 0 x = 2 * Real.log 4 / Real.log 2 := by
    simp [x]
    norm_num
  have hyVal : witnessExpSq3 0 y = 2 * Real.log 5 / Real.log 2 := by
    simp [y]
    norm_num
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNumLt : 2 * Real.log 4 < 2 * Real.log 5 :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) two_pos
  have hLt : witnessExpSq3 0 x < witnessExpSq3 0 y := by
    rw [hxVal, hyVal]
    exact div_lt_div_of_pos_right hNumLt hLog2Pos
  exact ⟨x, hxMem, y, hyMem, hLt.ne⟩

/-- The exponent field `witnessExpSq3 0` is non-constant on `witnessDomain3`. -/
theorem not_const_witnessExpSq3_zero :
    ¬ ∃ c : ℝ, ∀ x ∈ witnessDomain3, witnessExpSq3 0 x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hxMem, y, hyMem, hne⟩ := exists_ne_witnessExpSq3_zero
  exact hne ((hc x hxMem).trans (hc y hyMem).symm)

/-- Non-constant degree-zero variable exponents representing `√(x₀² + x₁²)` on `witnessDomain3`. -/
def witnessExpDegOne3 : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0 => fun x ↦ Real.log ((x 0 ^ 2 + x 1 ^ 2) / x 2 ^ 2) / (2 * Real.log (x 0 / x 2))
  | 1 => fun _ ↦ 0
  | 2 => fun x ↦ 1 - Real.log ((x 0 ^ 2 + x 1 ^ 2) / x 2 ^ 2) / (2 * Real.log (x 0 / x 2))

@[simp]
theorem witnessExpDegOne3_zero (x : EuclideanSpace ℝ (Fin 3)) :
    witnessExpDegOne3 0 x =
      Real.log ((x 0 ^ 2 + x 1 ^ 2) / x 2 ^ 2) / (2 * Real.log (x 0 / x 2)) :=
  rfl

@[simp]
theorem witnessExpDegOne3_one (x : EuclideanSpace ℝ (Fin 3)) : witnessExpDegOne3 1 x = 0 :=
  rfl

@[simp]
theorem witnessExpDegOne3_two (x : EuclideanSpace ℝ (Fin 3)) :
    witnessExpDegOne3 2 x =
      1 - Real.log ((x 0 ^ 2 + x 1 ^ 2) / x 2 ^ 2) / (2 * Real.log (x 0 / x 2)) :=
  rfl

/-- The local return-to-scale index of `witnessExpDegOne3` is identically `1`. -/
theorem localReturnToScaleIndex_witnessDegOne3 :
    localReturnToScaleIndex witnessExpDegOne3 = 1 := by
  funext x
  simp only [localReturnToScaleIndex_apply, Fin.sum_univ_three, witnessExpDegOne3_zero,
    witnessExpDegOne3_one, witnessExpDegOne3_two, Pi.one_apply]
  ring

/-- Pointwise return-to-scale index of `witnessExpDegOne3` equals `1`. -/
theorem localReturnToScaleIndex_witnessDegOne3_apply (x : EuclideanSpace ℝ (Fin 3)) :
    localReturnToScaleIndex witnessExpDegOne3 x = 1 :=
  congrFun localReturnToScaleIndex_witnessDegOne3 x

/-- `√(x₀² + x₁²)` with exponents `witnessExpDegOne3` is a `VRS` Cobb--Douglas model on
`witnessDomain3`. -/
theorem isVrsCobbDouglas_witnessDegOne3 :
    IsVrsCobbDouglas witnessDomain3 1 witnessExpDegOne3 (fun x ↦ √(x 0 ^ 2 + x 1 ^ 2)) := by
  have hg0Cont : ContDiffOn ℝ 2 (witnessExpDegOne3 0) witnessDomain3 := by
    have hNum : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Real.log ((x 0 ^ 2 + x 1 ^ 2) / x 2 ^ 2)) witnessDomain3 := by
      refine ContDiffOn.log ?_ fun x hx ↦ ?_
      · refine (((contDiffOn_coord_witness 0).pow 2).add
          ((contDiffOn_coord_witness 1).pow 2)).div
          ((contDiffOn_coord_witness 2).pow 2) fun x hx ↦ pow_ne_zero 2 (hx.1 2).ne'
      · have hSqPos : 0 < x 0 ^ 2 + x 1 ^ 2 := by positivity [hx.1 0, hx.1 1]
        have hx2SqPos : 0 < x 2 ^ 2 := pow_pos (hx.1 2) 2
        exact (div_pos hSqPos hx2SqPos).ne'
    have hDen : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦
        2 * Real.log (x 0 / x 2)) witnessDomain3 := by
      refine contDiffOn_const.mul (ContDiffOn.log ?_ fun x hx ↦ (div_pos (hx.1 0) (hx.1 2)).ne')
      exact (contDiffOn_coord_witness 0).div (contDiffOn_coord_witness 2)
        fun x hx ↦ (hx.1 2).ne'
    refine (hNum.div hDen fun x hx ↦ ?_).congr fun x _ ↦ (witnessExpDegOne3_zero x).symm
    exact mul_ne_zero two_ne_zero (witnessDomain3_log_ratio_pos hx).ne'
  have hg0Hom : IsHomogeneousOn witnessDomain3 0 (witnessExpDegOne3 0) := by
    intro x hx t ht _
    simp only [witnessExpDegOne3_zero, Real.rpow_zero, one_mul, PiLp.smul_apply, smul_eq_mul]
    have hNum : ((t * x 0) ^ 2 + (t * x 1) ^ 2) / (t * x 2) ^ 2 =
        (x 0 ^ 2 + x 1 ^ 2) / x 2 ^ 2 := by
      field_simp [ht.ne', (hx.1 2).ne']
    have hDen : (t * x 0) / (t * x 2) = x 0 / x 2 := by
      field_simp [ht.ne', (hx.1 2).ne']
    rw [hNum, hDen]
  refine ⟨isOpen_witnessDomain3, isPreconnected_witnessDomain3, witnessDomain3_subset_posOrthant,
    zero_lt_one, ?_, ?_, ?_⟩
  · intro α
    fin_cases α
    · exact hg0Cont
    · exact contDiffOn_const
    · exact contDiffOn_const.sub hg0Cont
  · intro α
    fin_cases α
    · exact hg0Hom
    · intro x _ t _ _
      simp
    · intro x hx t ht htx
      have h0 := hg0Hom x hx t ht htx
      simp only [witnessExpDegOne3_zero, Real.rpow_zero, one_mul] at h0
      rw [Real.rpow_zero, one_mul]
      change witnessExpDegOne3 2 (t • x) = witnessExpDegOne3 2 x
      rw [witnessExpDegOne3_two, witnessExpDegOne3_two, h0]
  · intro x hx
    have hx0 : 0 < x 0 := hx.1 0
    have hx1 : 0 < x 1 := hx.1 1
    have hx2 : 0 < x 2 := hx.1 2
    have hSqPos : 0 < x 0 ^ 2 + x 1 ^ 2 := add_pos (pow_pos hx0 2) (pow_pos hx1 2)
    have hLogSub : Real.log (x 0) - Real.log (x 2) ≠ 0 := by
      rw [← Real.log_div hx0.ne' hx2.ne']
      exact (witnessDomain3_log_ratio_pos hx).ne'
    rw [cobbDouglasFun_apply, one_mul, Fin.prod_univ_three, witnessExpDegOne3_one, Real.rpow_zero,
      mul_one, Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx2, ← Real.exp_add]
    have hArg : Real.log (x 0) * witnessExpDegOne3 0 x + Real.log (x 2) * witnessExpDegOne3 2 x =
        Real.log (x 0 ^ 2 + x 1 ^ 2) * (1 / 2) := by
      rw [witnessExpDegOne3_zero, witnessExpDegOne3_two,
        Real.log_div hSqPos.ne' (pow_ne_zero 2 hx2.ne'), Real.log_pow, Real.log_div hx0.ne' hx2.ne']
      push_cast
      field_simp [hLogSub]
      ring
    rw [hArg, ← Real.rpow_def_of_pos hSqPos, ← Real.sqrt_eq_rpow]

/-- There exist two points in `witnessDomain3` where `witnessExpDegOne3 0` takes distinct
values. -/
theorem exists_ne_witnessExpDegOne3_zero :
    ∃ x ∈ witnessDomain3, ∃ y ∈ witnessDomain3,
      witnessExpDegOne3 0 x ≠ witnessExpDegOne3 0 y := by
  let x : EuclideanSpace ℝ (Fin 3) := !₂[2, 1, 1]
  let y : EuclideanSpace ℝ (Fin 3) := !₂[2, 2, 1]
  have hxMem : x ∈ witnessDomain3 := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · fin_cases α <;> simp [x]
    · simp [x]
  have hyMem : y ∈ witnessDomain3 := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · fin_cases α <;> simp [y]
    · simp [y]
  have hxVal : witnessExpDegOne3 0 x = Real.log 5 / (2 * Real.log 2) := by
    simp [x]
    norm_num
  have hyVal : witnessExpDegOne3 0 y = Real.log 8 / (2 * Real.log 2) := by
    simp [y]
    norm_num
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDenPos : 0 < 2 * Real.log 2 := mul_pos two_pos hLog2Pos
  have hNumLt : Real.log 5 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
  have hLt : witnessExpDegOne3 0 x < witnessExpDegOne3 0 y := by
    rw [hxVal, hyVal]
    exact div_lt_div_of_pos_right hNumLt hDenPos
  exact ⟨x, hxMem, y, hyMem, hLt.ne⟩

/-- The exponent field `witnessExpDegOne3 0` is non-constant on `witnessDomain3`. -/
theorem not_const_witnessExpDegOne3_zero :
    ¬ ∃ c : ℝ, ∀ x ∈ witnessDomain3, witnessExpDegOne3 0 x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hxMem, y, hyMem, hne⟩ := exists_ne_witnessExpDegOne3_zero
  exact hne ((hc x hxMem).trans (hc y hyMem).symm)

end

end Papers.arxiv_2609_27646
