module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2608_01420.TreeExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Posterior Contrasts and Finite-State Witness

Formalizes the finite-state posterior witness and quantity-of-interest consequences from
Section 6 (`\label{sec:consequences}`, lines 451–534) and Appendix C (lines 1159–1342) of
Ratan Bahadur Thapa, "Local Second-Order Bounds for Aggregation-Order Variation in Density Fusion"
(`arXiv:2608.01420`). The dominated continuous normal example lives in
`NormalExample.lean`.

## Main declarations

- `threeStateRef`, `threeStateWeights`, `threeStateDir`, `threeStateZeroSecond`,
  `threeStateFamily`: three-state reference density `p = (1/3, 1/3, 1/3)` on `Fin 3` under
  `Measure.count` with equal weights and zero-sum directions `h_1, h_2, h_3`.
- `threeStateFamily_pos`, `threeStateFamily_integral_one`, `localChartPerturbation_threeState`,
  `treeN3_eq_left_or_right`, `isAdmissibleTree_treeLeft3`, `isAdmissibleTree_treeRight3`:
  positivity for `|ε| < 1 / (6 * |α|)`, mass normalization, local chart perturbation, and
  admissibility across all `3`-leaf binary trees.
- `treeLeft3`, `treeRight3`, `threeStateSecondCoeff_left`, `threeStateSecondCoeff_right`,
  `threeStateRotationCurvature_eq`, `thm_witness`: explicit second-order coefficients
  `B^{(12)3}`, `B^{1(23)}`, their difference `-(3 α^2 / 4)(f'''(1)/f''(1))(1, 0, -1)`, and the
  `o(ε^2)` tree-contrast witness.
- `smoothDivergenceGen_klFun`, `secondDerivAtOne_klFun`, `thirdDerivAtOne_klFun`,
  `threeStateContrast`, `kl_threeState_diff`, `kl_threeState_contrast`: Kullback--Leibler
  specialization (`f''(1) = 1`, `f'''(1) = -1`) yielding `(3 α^2 / 2) ε^2 + o(ε^2)` against
  `(1, 0, -1)`.
- `pInfLittleO2_to_tvNorm_isLittleO`, `prop_qoi`, `prop_qoi_unitBall`: bridge from `‖·‖_{p,∞}`
  to `L^1(μ)`, leading-order functional pairing, and `L^1`--`L^∞` unit-ball supremum `‖Ξ‖_1`.

## Source correspondence

- Finite-state witness (`\label{thm:witness}`, lines 455–496, 1163–1303): `threeStateRef`,
  `threeStateWeights`, `threeStateDir`, `threeStateZeroSecond`, `threeStateFamily`,
  `localChartPerturbation_threeState`, `treeN3_eq_left_or_right`, `isAdmissibleTree_treeLeft3`,
  `isAdmissibleTree_treeRight3`, `threeStateSecondCoeff_left`, `threeStateSecondCoeff_right`,
  `thm_witness`.
- Kullback--Leibler specialization (lines 499–509, 1304–1312): `smoothDivergenceGen_klFun`,
  `secondDerivAtOne_klFun`, `thirdDerivAtOne_klFun`, `threeStateContrast`, `kl_threeState_diff`,
  `kl_threeState_contrast`.
- Quantity-of-interest pairing (`\label{prop:qoi}`, lines 511–529, 1314–1342): `prop_qoi`,
  `prop_qoi_unitBall`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics BinaryTree

public section

/-! ### Three-State Witness Setup (Section 6, lines 455–462, Appendix C.1, lines 1165–1170) -/

private lemma integral_count_fin3 (g : Fin 3 → ℝ) :
    ∫ ω, g ω ∂Measure.count = g 0 + g 1 + g 2 := by
  rw [MeasureTheory.integral_count g, Fin.sum_univ_three]

/-- Uniform reference density `p = (1/3, 1/3, 1/3)` on `Fin 3`. -/
@[expose] noncomputable def threeStateRef : Fin 3 → ℝ := fun _ ↦ 1 / 3

@[simp] theorem threeStateRef_apply (ω : Fin 3) : threeStateRef ω = 1 / 3 := rfl

/-- `threeStateRef` is a strictly positive probability density under `Measure.count`. -/
theorem probDensity_threeStateRef : ProbDensity Measure.count threeStateRef := by
  rw [probDensity_iff]
  refine ⟨measurable_of_finite _, fun _ ↦ by norm_num, Integrable.of_finite, ?_⟩
  rw [integral_count_fin3]
  norm_num

/-- Equal transformed leaf weights `G = (1, 1, 1)` corresponding to `w = (1, 1, 1)`. -/
@[expose] def threeStateWeights : Fin 3 → ℝ := fun _ ↦ 1

@[simp] theorem threeStateWeights_apply (i : Fin 3) : threeStateWeights i = 1 := rfl

/-- Zero-sum first-order directions `h_1 = α(2, -1, -1)`, `h_2 = α(-1, 2, -1)`,
`h_3 = α(-1, -1, 2)`. -/
@[expose] noncomputable def threeStateDir (α : ℝ) (i ω : Fin 3) : ℝ :=
  ![![2 * α, -α, -α], ![-α, 2 * α, -α], ![-α, -α, 2 * α]] i ω

@[simp] theorem threeStateDir_apply (α : ℝ) (i ω : Fin 3) :
    threeStateDir α i ω = ![![2 * α, -α, -α], ![-α, 2 * α, -α], ![-α, -α, 2 * α]] i ω := rfl

/-- Zero second-order leaf coefficients `B_i = 0`. -/
@[expose] def threeStateZeroSecond (_ _ : Fin 3) : ℝ := 0

@[simp] theorem threeStateZeroSecond_apply (i ω : Fin 3) : threeStateZeroSecond i ω = 0 := rfl

/-- Linear three-state perturbation family `p_i^ε = p + ε h_i`. -/
@[expose] noncomputable def threeStateFamily (α : ℝ) (i : Fin 3) (ε : ℝ) (ω : Fin 3) : ℝ :=
  threeStateRef ω + ε * threeStateDir α i ω

@[simp] theorem threeStateFamily_apply (α : ℝ) (i : Fin 3) (ε : ℝ) (ω : Fin 3) :
    threeStateFamily α i ε ω = threeStateRef ω + ε * threeStateDir α i ω := rfl

private lemma threeStateDir_integral_zero (α : ℝ) (i : Fin 3) :
    ∫ ω, threeStateDir α i ω ∂Measure.count = 0 := by
  rw [integral_count_fin3]
  fin_cases i <;> simp <;> ring

private lemma threeStateDir_abs_le (α : ℝ) (i ω : Fin 3) :
    |threeStateDir α i ω| ≤ 2 * |α| := by
  fin_cases i <;> fin_cases ω <;> simp [abs_mul] <;> linarith [abs_nonneg α]

/-- Strict positivity of `p_i^ε = p + ε h_i` for `|ε| < 1 / (6 * |α|)` when `α ≠ 0`. -/
theorem threeStateFamily_pos {α : ℝ} (hα : α ≠ 0) (i : Fin 3)
    {ε : ℝ} (hε : |ε| < 1 / (6 * |α|)) (ω : Fin 3) :
    0 < threeStateFamily α i ε ω := by
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hdir : |threeStateDir α i ω| ≤ 2 * |α| := threeStateDir_abs_le α i ω
  have hprod : |ε * threeStateDir α i ω| < 1 / 3 := by
    rw [abs_mul]
    calc |ε| * |threeStateDir α i ω|
        ≤ |ε| * (2 * |α|) := mul_le_mul_of_nonneg_left hdir (abs_nonneg ε)
      _ < (1 / (6 * |α|)) * (2 * |α|) :=
          mul_lt_mul_of_pos_right hε (by positivity)
      _ = 1 / 3 := by
          have hne : |α| ≠ 0 := ne_of_gt hα_pos
          field_simp [hne]
          norm_num
  have hneg : -(1 / 3 : ℝ) < ε * threeStateDir α i ω := (abs_lt.mp hprod).1
  simp only [threeStateFamily_apply, threeStateRef_apply]
  linarith

/-- Total mass of `p_i^ε = p + ε h_i` equals `1` under `Measure.count`. -/
theorem threeStateFamily_integral_one (α : ℝ) (i : Fin 3) (ε : ℝ) :
    ∫ ω, threeStateFamily α i ε ω ∂Measure.count = 1 := by
  have href1 : ∫ ω, threeStateRef ω ∂Measure.count = 1 :=
    ((probDensity_iff Measure.count threeStateRef).mp probDensity_threeStateRef).2.2.2
  simp only [threeStateFamily_apply]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, href1, threeStateDir_integral_zero α i]
  ring

/-- Each three-state perturbation family `p_i^ε` satisfies `LocalChartPerturbation`. -/
theorem localChartPerturbation_threeState (α : ℝ) (i : Fin 3) :
    LocalChartPerturbation Measure.count threeStateRef
      (threeStateDir α i) (threeStateZeroSecond i) (threeStateFamily α i) := by
  rw [localChartPerturbation_iff, pInfLittleO2_iff]
  have hrem_zero : ∀ ε : ℝ,
      (fun ω ↦ threeStateFamily α i ε ω -
        (threeStateRef ω + ε * threeStateDir α i ω + ε ^ 2 * threeStateZeroSecond i ω)) =
      fun _ ↦ 0 := fun ε ↦ by
    ext ω
    simp [threeStateFamily_apply, threeStateZeroSecond_apply]
  refine ⟨PInfBounded.of_ae_le probDensity_threeStateRef (measurable_of_finite _)
      (C := 6 * |α|) (Filter.Eventually.of_forall fun ω ↦ ?_),
    PInfBounded.zero Measure.count threeStateRef,
    threeStateDir_integral_zero α i,
    by simp [threeStateZeroSecond_apply],
    fun _ ↦ measurable_of_finite _,
    Filter.Eventually.of_forall fun ε ↦ ?_, ?_⟩
  · have hdir := threeStateDir_abs_le α i ω
    simp only [threeStateRef_apply]
    linarith
  · rw [hrem_zero ε]
    exact PInfBounded.zero Measure.count threeStateRef
  · simp_rw [hrem_zero]
    have hnorm0 : (fun _ : ℝ ↦ pInfNorm Measure.count threeStateRef (fun _ : Fin 3 ↦ 0)) =
        fun _ ↦ 0 := by
      ext ε
      rw [pInfNorm_def]
      simp
    rw [hnorm0]
    exact Asymptotics.isLittleO_zero _ _

/-! ### Full Admissibility and Explicit Tree Coefficients (Appendix C.1, lines 1171–1303) -/

/-- Left-associated 3-leaf tree `((12)3)`. -/
@[expose] def treeLeft3 : TreeN 3 := ⟨(.nil △ .nil) △ .nil, rfl⟩

/-- Right-associated 3-leaf tree `1(23)`. -/
@[expose] def treeRight3 : TreeN 3 := ⟨.nil △ (.nil △ .nil), rfl⟩

private lemma binaryTree_numLeaves_eq_one {T : BinaryTree Unit} (hT : T.numLeaves = 1) :
    T = .nil := by
  cases T with
  | nil => rfl
  | node u l r =>
    have hl := BinaryTree.numLeaves_pos l
    have hr := BinaryTree.numLeaves_pos r
    change l.numLeaves + r.numLeaves = 1 at hT
    omega

private lemma binaryTree_numLeaves_eq_two {T : BinaryTree Unit} (hT : T.numLeaves = 2) :
    T = .nil △ .nil := by
  cases T with
  | nil => simp at hT
  | node u l r =>
    cases u
    have hl := BinaryTree.numLeaves_pos l
    have hr := BinaryTree.numLeaves_pos r
    change l.numLeaves + r.numLeaves = 2 at hT
    have hl1 : l.numLeaves = 1 := by omega
    have hr1 : r.numLeaves = 1 := by omega
    rw [binaryTree_numLeaves_eq_one hl1, binaryTree_numLeaves_eq_one hr1]

/-- Every full ordered binary tree with `3` leaves is either `((12)3)` or `1(23)`. -/
theorem treeN3_eq_left_or_right (T : TreeN 3) : T = treeLeft3 ∨ T = treeRight3 := by
  rcases T with ⟨t, ht⟩
  cases t with
  | nil => simp at ht
  | node u l r =>
    cases u
    have hl := BinaryTree.numLeaves_pos l
    have hr := BinaryTree.numLeaves_pos r
    change l.numLeaves + r.numLeaves = 3 at ht
    by_cases hl2 : l.numLeaves = 2
    · left
      apply Subtype.ext
      dsimp only [treeLeft3]
      congr 1
      · exact binaryTree_numLeaves_eq_two hl2
      · exact binaryTree_numLeaves_eq_one (by omega)
    · right
      apply Subtype.ext
      dsimp only [treeRight3]
      congr 1
      · exact binaryTree_numLeaves_eq_one (by omega)
      · exact binaryTree_numLeaves_eq_two (by omega)

private lemma threeState_quadMoment_lower01 (α : ℝ) :
    quadraticMoment Measure.count threeStateRef (threeStateDir α 0) (threeStateDir α 1) =
      54 * α ^ 2 := by
  rw [quadraticMoment_def, integral_count_fin3]
  simp [contrastRatio_apply, ratioPerturb_apply]
  ring

private lemma threeState_quadMoment_lower12 (α : ℝ) :
    quadraticMoment Measure.count threeStateRef (threeStateDir α 1) (threeStateDir α 2) =
      54 * α ^ 2 := by
  rw [quadraticMoment_def, integral_count_fin3]
  simp [contrastRatio_apply, ratioPerturb_apply]
  ring

private lemma subtreeFirstCoeff_two {Ω : Type*} (G : Fin (.nil △ .nil).numLeaves → ℝ)
    (hG : ∀ i, 0 < G i) (h : Fin (.nil △ .nil).numLeaves → Ω → ℝ) (ω : Ω) :
    subtreeFirstCoeff (.nil △ .nil) G h ω =
      (G (Fin.castAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
            ⟨0, BinaryTree.numLeaves_pos _⟩) *
          h (Fin.castAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
            ⟨0, BinaryTree.numLeaves_pos _⟩) ω +
        G (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
            ⟨0, BinaryTree.numLeaves_pos _⟩) *
          h (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
            ⟨0, BinaryTree.numLeaves_pos _⟩) ω) /
        (G (Fin.castAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
            ⟨0, BinaryTree.numLeaves_pos _⟩) +
          G (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
            ⟨0, BinaryTree.numLeaves_pos _⟩)) := by
  set z0 : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves := ⟨0, BinaryTree.numLeaves_pos _⟩
  set i0 : Fin (.nil △ .nil).numLeaves :=
    Fin.castAdd (BinaryTree.nil : BinaryTree Unit).numLeaves z0
  set i1 : Fin (.nil △ .nil).numLeaves :=
    Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves z0
  have hG0 : 0 < G i0 := hG i0
  have hG1 : 0 < G i1 := hG i1
  have hsum_pos : 0 < G i0 + G i1 := add_pos hG0 hG1
  have hsum_ne : G i0 + G i1 ≠ 0 := ne_of_gt hsum_pos
  have hG0_ne : G i0 ≠ 0 := ne_of_gt hG0
  have hG1_ne : G i1 ≠ 0 := ne_of_gt hG1
  have hnode :=
    congrFun (subtreeFirstCoeff_node (.nil : BinaryTree Unit) (.nil : BinaryTree Unit) G h) ω
  rw [hnode, firstOrderMerge_apply]
  change (1 - leadingRoot (G i0 ^ 2) (G i1 ^ 2)) * h i0 ω +
      leadingRoot (G i0 ^ 2) (G i1 ^ 2) * h i1 ω =
    (G i0 * h i0 ω + G i1 * h i1 ω) / (G i0 + G i1)
  rw [leadingRoot_sq_weights hG0 hG1]
  field_simp [hsum_ne]
  ring

private lemma threeState_H12 (α : ℝ) (ω : Fin 3) :
    subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
      (fun i : Fin 2 ↦ threeStateDir α (Fin.castAdd 1 i)) ω =
      (α / 2) * (![1, 1, -2] ω) := by
  have h := subtreeFirstCoeff_two (fun _ : Fin (.nil △ .nil).numLeaves ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one)
    (fun i : Fin (.nil △ .nil).numLeaves ↦ threeStateDir α (Fin.castAdd 1 i)) ω
  change subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ (1 : ℝ))
      (fun i : Fin (.nil △ .nil).numLeaves ↦ threeStateDir α (Fin.castAdd 1 i)) ω = _
  rw [h]
  fin_cases ω <;> simp <;> ring

private lemma threeState_H23 (α : ℝ) (ω : Fin 3) :
    subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
      (fun j : Fin 2 ↦ threeStateDir α (Fin.natAdd 1 j)) ω =
      (α / 2) * (![-2, 1, 1] ω) := by
  have h := subtreeFirstCoeff_two (fun _ : Fin (.nil △ .nil).numLeaves ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one)
    (fun j : Fin (.nil △ .nil).numLeaves ↦
      threeStateDir α (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j)) ω
  change subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ (1 : ℝ))
      (fun j : Fin (.nil △ .nil).numLeaves ↦
        threeStateDir α (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j)) ω = _
  rw [h]
  fin_cases ω <;> simp <;> ring

private lemma threeState_quadMoment_upperLeft (α : ℝ) :
    quadraticMoment Measure.count threeStateRef
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun i : Fin 2 ↦ threeStateDir α (Fin.castAdd 1 i)))
      (threeStateDir α 2) = (81 / 2 : ℝ) * α ^ 2 := by
  rw [quadraticMoment_def, integral_count_fin3]
  simp [contrastRatio_apply, ratioPerturb_apply, threeState_H12 α]
  ring

private lemma threeState_quadMoment_upperRight (α : ℝ) :
    quadraticMoment Measure.count threeStateRef
      (threeStateDir α 0)
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun j : Fin 2 ↦ threeStateDir α (Fin.natAdd 1 j))) =
      (81 / 2 : ℝ) * α ^ 2 := by
  rw [quadraticMoment_def, integral_count_fin3]
  simp [contrastRatio_apply, ratioPerturb_apply, threeState_H23 α]
  ring

/-- `treeLeft3` is admissible when `α ≠ 0`. -/
theorem isAdmissibleTree_treeLeft3 {α : ℝ} (hα : α ≠ 0) :
    IsAdmissibleTree Measure.count threeStateRef treeLeft3.1
      threeStateWeights (threeStateDir α) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hlow : 0 < quadraticMoment Measure.count threeStateRef
      (threeStateDir α 0) (threeStateDir α 1) := by
    rw [threeState_quadMoment_lower01]; positivity
  have hup : 0 < quadraticMoment Measure.count threeStateRef
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun i : Fin 2 ↦ threeStateDir α (Fin.castAdd 1 i)))
      (threeStateDir α 2) := by
    rw [threeState_quadMoment_upperLeft]; positivity
  exact ⟨⟨trivial, trivial, hlow⟩, trivial, hup⟩

/-- `treeRight3` is admissible when `α ≠ 0`. -/
theorem isAdmissibleTree_treeRight3 {α : ℝ} (hα : α ≠ 0) :
    IsAdmissibleTree Measure.count threeStateRef treeRight3.1
      threeStateWeights (threeStateDir α) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hlow : 0 < quadraticMoment Measure.count threeStateRef
      (threeStateDir α 1) (threeStateDir α 2) := by
    rw [threeState_quadMoment_lower12]; positivity
  have hup : 0 < quadraticMoment Measure.count threeStateRef
      (threeStateDir α 0)
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun j : Fin 2 ↦ threeStateDir α (Fin.natAdd 1 j))) := by
    rw [threeState_quadMoment_upperRight]; positivity
  exact ⟨trivial, ⟨trivial, trivial, hlow⟩, hup⟩

private lemma threeState_cubicMoment_lower01 (α : ℝ) :
    cubicMoment Measure.count threeStateRef (threeStateDir α 0) (threeStateDir α 1) = 0 := by
  rw [cubicMoment_def, integral_count_fin3]
  simp [contrastRatio_apply, ratioPerturb_apply]
  ring

private lemma threeState_cubicMoment_lower12 (α : ℝ) :
    cubicMoment Measure.count threeStateRef (threeStateDir α 1) (threeStateDir α 2) = 0 := by
  rw [cubicMoment_def, integral_count_fin3]
  simp [contrastRatio_apply, ratioPerturb_apply]
  ring

private lemma threeState_cubicMoment_upperLeft (α : ℝ) :
    cubicMoment Measure.count threeStateRef
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun i : Fin 2 ↦ threeStateDir α (Fin.castAdd 1 i)))
      (threeStateDir α 2) = (729 / 4 : ℝ) * α ^ 3 := by
  rw [cubicMoment_def, integral_count_fin3]
  simp [contrastRatio_apply, ratioPerturb_apply, threeState_H12 α]
  ring

private lemma threeState_cubicMoment_upperRight (α : ℝ) :
    cubicMoment Measure.count threeStateRef
      (threeStateDir α 0)
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun j : Fin 2 ↦ threeStateDir α (Fin.natAdd 1 j))) =
      -(729 / 4 : ℝ) * α ^ 3 := by
  rw [cubicMoment_def, integral_count_fin3]
  simp [contrastRatio_apply, ratioPerturb_apply, threeState_H23 α]
  ring

private lemma threeState_tau_lower01 (f : ℝ → ℝ) (α : ℝ) :
    tauCoeff Measure.count f threeStateRef 1 1 (threeStateDir α 0) (threeStateDir α 1) = 0 := by
  rw [tauCoeff_def]
  dsimp only
  rw [threeState_cubicMoment_lower01]
  simp

private lemma threeState_tau_lower12 (f : ℝ → ℝ) (α : ℝ) :
    tauCoeff Measure.count f threeStateRef 1 1 (threeStateDir α 1) (threeStateDir α 2) = 0 := by
  rw [tauCoeff_def]
  dsimp only
  rw [threeState_cubicMoment_lower12]
  simp

private lemma threeState_leadingRoot_4_1 : leadingRoot 4 1 = 1 / 3 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  have h1 : (1 : ℝ) = 1 ^ 2 := by norm_num
  rw [h4, h1, leadingRoot_sq_weights (by norm_num) (by norm_num)]
  norm_num

private lemma threeState_leadingRoot_1_4 : leadingRoot 1 4 = 2 / 3 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  have h1 : (1 : ℝ) = 1 ^ 2 := by norm_num
  rw [h4, h1, leadingRoot_sq_weights (by norm_num) (by norm_num)]
  norm_num

private lemma threeState_tau_upperLeft {f : ℝ → ℝ} (hf2 : secondDerivAtOne f ≠ 0)
    {α : ℝ} (hα : α ≠ 0) :
    tauCoeff Measure.count f threeStateRef 4 1
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun i : Fin 2 ↦ threeStateDir α (Fin.castAdd 1 i)))
      (threeStateDir α 2) =
      (thirdDerivAtOne f / (3 * secondDerivAtOne f)) * (α / 2) := by
  rw [tauCoeff_def]
  dsimp only
  rw [threeState_leadingRoot_4_1, threeState_cubicMoment_upperLeft,
    threeState_quadMoment_upperLeft, coeffA3_def, coeffA2_def]
  field_simp [hf2, hα]
  ring

private lemma threeState_tau_upperRight {f : ℝ → ℝ} (hf2 : secondDerivAtOne f ≠ 0)
    {α : ℝ} (hα : α ≠ 0) :
    tauCoeff Measure.count f threeStateRef 1 4
      (threeStateDir α 0)
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun j : Fin 2 ↦ threeStateDir α (Fin.natAdd 1 j))) =
      -(thirdDerivAtOne f / (3 * secondDerivAtOne f)) * (α / 2) := by
  rw [tauCoeff_def]
  dsimp only
  rw [threeState_leadingRoot_1_4, threeState_cubicMoment_upperRight,
    threeState_quadMoment_upperRight, coeffA3_def, coeffA2_def]
  field_simp [hf2, hα]
  ring

/-- Explicit second-order coefficient `B^{(12)3} = k α^2 (-3/4, -3/4, 3/2)` where
`k = f'''(1) / (3 f''(1))` (Appendix C.1, line 1229). -/
theorem threeStateSecondCoeff_left {f : ℝ → ℝ} (hf2 : secondDerivAtOne f ≠ 0)
    {α : ℝ} (hα : α ≠ 0) (ω : Fin 3) :
    subtreeSecondCoeff Measure.count f threeStateRef treeLeft3.1
      threeStateWeights (threeStateDir α) threeStateZeroSecond ω =
      (thirdDerivAtOne f / (3 * secondDerivAtOne f)) * α ^ 2 * (![-3 / 4, -3 / 4, 3 / 2] ω) := by
  have h1 := congrFun (subtreeSecondCoeff_node Measure.count f threeStateRef (.nil △ .nil) .nil
    threeStateWeights (threeStateDir α) threeStateZeroSecond) ω
  have h2 := subtreeSecondCoeff_node Measure.count f threeStateRef .nil .nil
    (fun i : Fin (.nil △ .nil).numLeaves ↦ threeStateWeights (Fin.castAdd 1 i))
    (fun i : Fin (.nil △ .nil).numLeaves ↦ threeStateDir α (Fin.castAdd 1 i))
    (fun i : Fin (.nil △ .nil).numLeaves ↦ threeStateZeroSecond (Fin.castAdd 1 i))
  have hstep : subtreeSecondCoeff Measure.count f threeStateRef ((.nil △ .nil) △ .nil)
      threeStateWeights (threeStateDir α) threeStateZeroSecond ω =
      secondOrderMerge Measure.count f threeStateRef
        ((subtreeMass (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ 1)) ^ 2)
        ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
        (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ 1)
          (fun i : Fin (.nil △ .nil).numLeaves ↦ threeStateDir α (Fin.castAdd 1 i)))
        (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
          (fun j : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
            threeStateDir α (Fin.natAdd (.nil △ .nil).numLeaves j)))
        (secondOrderMerge Measure.count f threeStateRef
          ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
          ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
          (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
            (fun i : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
              threeStateDir α
                (Fin.castAdd 1 (Fin.castAdd (BinaryTree.nil : BinaryTree Unit).numLeaves i))))
          (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
            (fun j : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
              threeStateDir α
                (Fin.castAdd 1 (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j))))
          (fun _ ↦ 0) (fun _ ↦ 0))
        (fun _ ↦ 0) ω :=
    h1.trans (congrArg (fun x ↦ secondOrderMerge Measure.count f threeStateRef _ _ _ _ x _ ω) h2)
  change subtreeSecondCoeff Measure.count f threeStateRef ((.nil △ .nil) △ .nil)
      threeStateWeights (threeStateDir α) threeStateZeroSecond ω = _
  rw [hstep]
  simp only [secondOrderMerge_apply]
  have hmL :
      (subtreeMass (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ (1 : ℝ))) ^ 2 = 4 := by
    change (1 + 1 : ℝ) ^ 2 = 4; norm_num
  have hm1 :
      (subtreeMass .nil
        (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ (1 : ℝ))) ^ 2 = 1 := by
    change (1 : ℝ) ^ 2 = 1; norm_num
  have hlow : tauCoeff Measure.count f threeStateRef
      ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
      ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
      (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
        (fun i : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
          threeStateDir α
            (Fin.castAdd 1 (Fin.castAdd (BinaryTree.nil : BinaryTree Unit).numLeaves i))))
      (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
        (fun j : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
          threeStateDir α
            (Fin.castAdd 1 (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j)))) = 0 := by
    rw [hm1]
    exact threeState_tau_lower01 f α
  rw [hlow]
  simp only [zero_mul, add_zero, mul_zero, zero_add]
  have hup : tauCoeff Measure.count f threeStateRef
      ((subtreeMass (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ 1)) ^ 2)
      ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ 1)
        (fun i : Fin (.nil △ .nil).numLeaves ↦ threeStateDir α (Fin.castAdd 1 i)))
      (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
        (fun j : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
          threeStateDir α (Fin.natAdd (.nil △ .nil).numLeaves j))) =
      (thirdDerivAtOne f / (3 * secondDerivAtOne f)) * (α / 2) := by
    rw [hmL, hm1]
    exact threeState_tau_upperLeft hf2 hα
  have hH12 : subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ 1)
      (fun i : Fin (.nil △ .nil).numLeaves ↦ threeStateDir α (Fin.castAdd 1 i)) ω =
      (α / 2) * (![1, 1, -2] ω) := threeState_H12 α ω
  have hH3 : subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
      (fun j : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
        threeStateDir α (Fin.natAdd (.nil △ .nil).numLeaves j)) ω =
      threeStateDir α 2 ω := rfl
  rw [hup, hH12, hH3]
  fin_cases ω <;> simp <;> ring

/-- Explicit second-order coefficient `B^{1(23)} = k α^2 (3/2, -3/4, -3/4)` where
`k = f'''(1) / (3 f''(1))` (Appendix C.1, line 1295). -/
theorem threeStateSecondCoeff_right {f : ℝ → ℝ} (hf2 : secondDerivAtOne f ≠ 0)
    {α : ℝ} (hα : α ≠ 0) (ω : Fin 3) :
    subtreeSecondCoeff Measure.count f threeStateRef treeRight3.1
      threeStateWeights (threeStateDir α) threeStateZeroSecond ω =
      (thirdDerivAtOne f / (3 * secondDerivAtOne f)) * α ^ 2 * (![3 / 2, -3 / 4, -3 / 4] ω) := by
  have h1 := congrFun (subtreeSecondCoeff_node Measure.count f threeStateRef .nil (.nil △ .nil)
    threeStateWeights (threeStateDir α) threeStateZeroSecond) ω
  have h2 := subtreeSecondCoeff_node Measure.count f threeStateRef .nil .nil
    (fun j : Fin (.nil △ .nil).numLeaves ↦
      threeStateWeights (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j))
    (fun j : Fin (.nil △ .nil).numLeaves ↦
      threeStateDir α (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j))
    (fun j : Fin (.nil △ .nil).numLeaves ↦
      threeStateZeroSecond (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j))
  have hmR :
      (subtreeMass (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ (1 : ℝ))) ^ 2 = 4 := by
    change (1 + 1 : ℝ) ^ 2 = 4; norm_num
  have hm1 :
      (subtreeMass .nil
        (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ (1 : ℝ))) ^ 2 = 1 := by
    change (1 : ℝ) ^ 2 = 1; norm_num
  have hinner :
      secondOrderMerge Measure.count f threeStateRef
        ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
        ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
        (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
          (fun i : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
            threeStateDir α (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
              (Fin.castAdd (BinaryTree.nil : BinaryTree Unit).numLeaves i))))
        (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
          (fun j : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
            threeStateDir α (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
              (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j))))
        (fun _ ↦ 0) (fun _ ↦ 0) =
      fun _ ↦ 0 := by
    ext x
    simp only [secondOrderMerge_apply]
    have hlow : tauCoeff Measure.count f threeStateRef
        ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
        ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
        (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
          (fun i : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
            threeStateDir α (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
              (Fin.castAdd (BinaryTree.nil : BinaryTree Unit).numLeaves i))))
        (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
          (fun j : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
            threeStateDir α (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
              (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j)))) = 0 := by
      rw [hm1]
      exact threeState_tau_lower12 f α
    rw [hlow]
    ring
  have hstep : subtreeSecondCoeff Measure.count f threeStateRef (.nil △ (.nil △ .nil))
      threeStateWeights (threeStateDir α) threeStateZeroSecond ω =
      secondOrderMerge Measure.count f threeStateRef
        ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
        ((subtreeMass (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ 1)) ^ 2)
        (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
          (fun i : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
            threeStateDir α (Fin.castAdd (.nil △ .nil).numLeaves i)))
        (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ 1)
          (fun j : Fin (.nil △ .nil).numLeaves ↦
            threeStateDir α (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j)))
        (fun _ ↦ 0) (fun _ ↦ 0) ω :=
    h1.trans (congrArg (fun x ↦ secondOrderMerge Measure.count f threeStateRef _ _ _ _ _ x ω)
      (h2.trans hinner))
  change subtreeSecondCoeff Measure.count f threeStateRef (.nil △ (.nil △ .nil))
      threeStateWeights (threeStateDir α) threeStateZeroSecond ω = _
  rw [hstep]
  simp only [secondOrderMerge_apply]
  have hup : tauCoeff Measure.count f threeStateRef
      ((subtreeMass .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)) ^ 2)
      ((subtreeMass (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ 1)) ^ 2)
      (subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
        (fun i : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
          threeStateDir α (Fin.castAdd (.nil △ .nil).numLeaves i)))
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ 1)
        (fun j : Fin (.nil △ .nil).numLeaves ↦
          threeStateDir α (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j))) =
      -(thirdDerivAtOne f / (3 * secondDerivAtOne f)) * (α / 2) := by
    rw [hm1, hmR]
    exact threeState_tau_upperRight hf2 hα
  have hH1 : subtreeFirstCoeff .nil (fun _ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦ 1)
      (fun i : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves ↦
        threeStateDir α (Fin.castAdd (.nil △ .nil).numLeaves i)) ω =
      threeStateDir α 0 ω := rfl
  have hH23 : subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ 1)
      (fun j : Fin (.nil △ .nil).numLeaves ↦
        threeStateDir α (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves j)) ω =
      (α / 2) * (![-2, 1, 1] ω) := threeState_H23 α ω
  rw [hup, hH1, hH23]
  fin_cases ω <;> simp <;> ring

/-- Posterior contrast vector `φ = (1, 0, -1)` on `Fin 3` (Section 6, line 504). -/
@[expose] noncomputable def threeStateContrast : Fin 3 → ℝ := ![1, 0, -1]

@[simp] theorem threeStateContrast_apply (ω : Fin 3) : threeStateContrast ω = ![1, 0, -1] ω := rfl

/-- Explicit rotation curvature `B^{(12)3} - B^{1(23)} = -(3 α^2 / 4)(f'''(1) / f''(1))(1, 0, -1)`
(Appendix C.1, line 1302). -/
theorem threeStateRotationCurvature_eq {f : ℝ → ℝ} (hf2 : secondDerivAtOne f ≠ 0)
    {α : ℝ} (hα : α ≠ 0) (ω : Fin 3) :
    rotationCurvature Measure.count f threeStateRef .nil .nil .nil rfl rfl
      threeStateWeights (threeStateDir α) threeStateZeroSecond ω =
      -(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) * threeStateContrast ω := by
  change subtreeSecondCoeff Measure.count f threeStateRef treeLeft3.1
      threeStateWeights (threeStateDir α) threeStateZeroSecond ω -
    subtreeSecondCoeff Measure.count f threeStateRef treeRight3.1
      threeStateWeights (threeStateDir α) threeStateZeroSecond ω = _
  rw [threeStateSecondCoeff_left hf2 hα ω, threeStateSecondCoeff_right hf2 hα ω]
  fin_cases ω <;> simp <;> field_simp [hf2] <;> ring

/-- Theorem (`\label{thm:witness}`, Section 6, lines 463–469): for the three-state witness with
`α ≠ 0`, `SmoothDivergenceGen f`, and `f'''(1) ≠ 0`, the aggregation-order difference satisfies
`F_{(12)3}^ε - F_{1(23)}^ε = -ε^2 (3 α^2 / 4)(f'''(1) / f''(1))(1, 0, -1) + o(ε^2)` in `‖·‖_{p,∞}`,
with nonzero leading coefficient. -/
theorem thm_witness {f : ℝ → ℝ} (hf : SmoothDivergenceGen f) (hf3 : thirdDerivAtOne f ≠ 0)
    {α : ℝ} (hα : α ≠ 0) :
    PInfLittleO2 Measure.count threeStateRef (fun ε ω ↦
      protocolOutput Measure.count f treeLeft3 threeStateWeights (threeStateFamily α) ε ω -
      protocolOutput Measure.count f treeRight3 threeStateWeights (threeStateFamily α) ε ω -
      ε ^ 2 * (-(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) *
        threeStateContrast ω)) ∧
    -(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) ≠ 0 := by
  have hf_unpacked := (smoothDivergenceGen_iff f).mp hf
  have hf2_pos : 0 < secondDerivAtOne f := by
    rw [secondDerivAtOne_def]
    exact hf_unpacked.2.2.2.2
  have hf2_ne : secondDerivAtOne f ≠ 0 := ne_of_gt hf2_pos
  have hrot := prop_rotation_diff .nil .nil .nil rfl rfl
    probDensity_threeStateRef hf (G := threeStateWeights) (fun _ ↦ zero_lt_one)
    (localChartPerturbation_threeState α)
    (isAdmissibleTree_treeLeft3 hα) (isAdmissibleTree_treeRight3 hα)
  dsimp only at hrot
  have hcurv :
      PInfLittleO2 Measure.count threeStateRef (fun ε ω ↦
        protocolOutput Measure.count f treeLeft3 threeStateWeights (threeStateFamily α) ε ω -
        protocolOutput Measure.count f treeRight3 threeStateWeights (threeStateFamily α) ε ω -
        ε ^ 2 * (-(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) *
          threeStateContrast ω)) := by
    convert hrot using 3
    rw [threeStateRotationCurvature_eq hf2_ne hα]
    rfl
  refine ⟨hcurv, ?_⟩
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hneg : -(3 * α ^ 2 / 4) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hdiv : thirdDerivAtOne f / secondDerivAtOne f ≠ 0 := div_ne_zero hf3 hf2_ne
  exact mul_ne_zero hneg hdiv

/-! ### Kullback--Leibler Specialization and Contrast (Section 6, lines 499–509, 1304–1312) -/

/-- The centered Kullback--Leibler generator `f(u) = u log u + 1 - u` (`InformationTheory.klFun`)
is a smooth normalized divergence generator. -/
theorem smoothDivergenceGen_klFun : SmoothDivergenceGen InformationTheory.klFun := by
  rw [smoothDivergenceGen_iff]
  have hfn : InformationTheory.klFun = fun x : ℝ ↦ x * Real.log x + 1 - x :=
    funext InformationTheory.klFun_apply
  have hcont : ContDiffAt ℝ 3 InformationTheory.klFun 1 := by
    rw [hfn]
    exact ((contDiffAt_id.mul (Real.contDiffAt_log.mpr (by norm_num : (1 : ℝ) ≠ 0))).add
      contDiffAt_const).sub contDiffAt_id
  refine ⟨InformationTheory.convexOn_Ioi_klFun, hcont, InformationTheory.klFun_one, ?_, ?_⟩
  · rw [InformationTheory.deriv_klFun, Real.log_one]
  · rw [InformationTheory.deriv_klFun, Real.deriv_log]
    norm_num

/-- `f''(1) = 1` for `InformationTheory.klFun` (Section 6, line 499). -/
theorem secondDerivAtOne_klFun : secondDerivAtOne InformationTheory.klFun = 1 := by
  rw [secondDerivAtOne_def, InformationTheory.deriv_klFun, Real.deriv_log, inv_one]

/-- `f'''(1) = -1` for `InformationTheory.klFun` (Section 6, line 499). -/
theorem thirdDerivAtOne_klFun : thirdDerivAtOne InformationTheory.klFun = -1 := by
  rw [thirdDerivAtOne_def, InformationTheory.deriv_klFun]
  have hev : deriv Real.log =ᶠ[𝓝 (1 : ℝ)] (fun x : ℝ ↦ x⁻¹) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact Real.deriv_log x
  rw [hev.deriv_eq]
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(1 ^ 2)⁻¹) 1 :=
    hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [hinv.deriv]
  norm_num

/-- Specialization of `thm_witness` to `InformationTheory.klFun` (Section 6, line 501). -/
theorem kl_threeState_diff {α : ℝ} (hα : α ≠ 0) :
    PInfLittleO2 Measure.count threeStateRef (fun ε ω ↦
      protocolOutput Measure.count InformationTheory.klFun treeLeft3 threeStateWeights
        (threeStateFamily α) ε ω -
      protocolOutput Measure.count InformationTheory.klFun treeRight3 threeStateWeights
        (threeStateFamily α) ε ω -
      ε ^ 2 * ((3 * α ^ 2 / 4) * threeStateContrast ω)) := by
  have hw := (thm_witness smoothDivergenceGen_klFun
    (by rw [thirdDerivAtOne_klFun]; norm_num) hα).1
  rw [secondDerivAtOne_klFun, thirdDerivAtOne_klFun] at hw
  have hfn :
      (fun ε ω ↦
        protocolOutput Measure.count InformationTheory.klFun treeLeft3 threeStateWeights
          (threeStateFamily α) ε ω -
        protocolOutput Measure.count InformationTheory.klFun treeRight3 threeStateWeights
          (threeStateFamily α) ε ω -
        ε ^ 2 * (-(3 * α ^ 2 / 4) * (-1 / 1) * threeStateContrast ω)) =
      fun ε ω ↦
        protocolOutput Measure.count InformationTheory.klFun treeLeft3 threeStateWeights
          (threeStateFamily α) ε ω -
        protocolOutput Measure.count InformationTheory.klFun treeRight3 threeStateWeights
          (threeStateFamily α) ε ω -
        ε ^ 2 * ((3 * α ^ 2 / 4) * threeStateContrast ω) := by
    ext ε ω
    ring
  rwa [hfn] at hw

/-! ### Quantity-of-Interest Pairing (`\label{prop:qoi}`, lines 511–529, 1314–1342) -/

/-- Any `o(ε^2)` remainder in `‖·‖_{p,∞}` is `μ`-integrable near `0` and `o(ε^2)` in `L^1(μ)`. -/
theorem pInfLittleO2_to_tvNorm_isLittleO {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → ℝ} {r : ℝ → Ω → ℝ} (hp : ProbDensity μ p) (hr : PInfLittleO2 μ p r) :
    (∀ᶠ ε in 𝓝 (0 : ℝ), Integrable (r ε) μ) ∧
      (fun ε ↦ tvNorm μ (r ε)) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have hp_unpacked := (probDensity_iff μ p).mp hp
  rw [pInfLittleO2_iff] at hr
  obtain ⟨hr_b, hr_o⟩ := hr
  refine ⟨hr_b.mono fun ε hε ↦ hε.integrable hp, ?_⟩
  rw [Asymptotics.isLittleO_iff] at hr_o ⊢
  intro c hc
  filter_upwards [hr_b, hr_o hc] with ε hε_b hε_o
  rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _)] at hε_o
  rw [Real.norm_of_nonneg (tvNorm_nonneg μ _)]
  have hle : tvNorm μ (r ε) ≤ pInfNorm μ p (r ε) := by
    rw [tvNorm_def]
    calc ∫ ω, |r ε ω| ∂μ
        ≤ ∫ ω, pInfNorm μ p (r ε) * p ω ∂μ :=
          integral_mono_ae (hε_b.integrable hp).abs (hp_unpacked.2.2.1.const_mul _) (hε_b.ae_le hp)
      _ = pInfNorm μ p (r ε) * ∫ ω, p ω ∂μ := integral_const_mul _ _
      _ = pInfNorm μ p (r ε) := by rw [hp_unpacked.2.2.2, mul_one]
  exact hle.trans hε_o

/-- Pairing the KL three-state difference with `φ = (1, 0, -1)` under `Measure.count` yields
`(3 α^2 / 2) ε^2 + o(ε^2)` (Section 6, line 506, Appendix C.1, line 1310). -/
theorem kl_threeState_contrast {α : ℝ} (hα : α ≠ 0) :
    (fun ε ↦
      (∫ ω, threeStateContrast ω *
        (protocolOutput Measure.count InformationTheory.klFun treeLeft3 threeStateWeights
          (threeStateFamily α) ε ω -
        protocolOutput Measure.count InformationTheory.klFun treeRight3 threeStateWeights
          (threeStateFamily α) ε ω) ∂Measure.count) -
      (3 * α ^ 2 / 2) * ε ^ 2) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  obtain ⟨_, hr_tv⟩ :=
    pInfLittleO2_to_tvNorm_isLittleO probDensity_threeStateRef (kl_threeState_diff hα)
  set r : ℝ → Fin 3 → ℝ := fun ε ω ↦
    protocolOutput Measure.count InformationTheory.klFun treeLeft3 threeStateWeights
      (threeStateFamily α) ε ω -
    protocolOutput Measure.count InformationTheory.klFun treeRight3 threeStateWeights
      (threeStateFamily α) ε ω -
    ε ^ 2 * ((3 * α ^ 2 / 4) * threeStateContrast ω)
  have hid : ∀ ε : ℝ,
      (∫ ω, threeStateContrast ω *
        (protocolOutput Measure.count InformationTheory.klFun treeLeft3 threeStateWeights
          (threeStateFamily α) ε ω -
        protocolOutput Measure.count InformationTheory.klFun treeRight3 threeStateWeights
          (threeStateFamily α) ε ω) ∂Measure.count) -
      (3 * α ^ 2 / 2) * ε ^ 2 =
      ∫ ω, threeStateContrast ω * r ε ω ∂Measure.count := by
    intro ε
    rw [integral_count_fin3, integral_count_fin3]
    simp [r, threeStateContrast_apply]
    ring
  simp_rw [hid]
  rw [Asymptotics.isLittleO_iff] at hr_tv ⊢
  intro c hc
  filter_upwards [hr_tv hc] with ε hε_o
  rw [Real.norm_of_nonneg (tvNorm_nonneg Measure.count _), tvNorm_def, integral_count_fin3] at hε_o
  rw [Real.norm_eq_abs, integral_count_fin3]
  calc |threeStateContrast 0 * r ε 0 + threeStateContrast 1 * r ε 1 +
          threeStateContrast 2 * r ε 2|
      = |r ε 0 - r ε 2| := by simp [threeStateContrast_apply, sub_eq_add_neg]
    _ ≤ |r ε 0| + |r ε 2| := abs_sub _ _
    _ ≤ |r ε 0| + |r ε 1| + |r ε 2| := by linarith [abs_nonneg (r ε 1)]
    _ ≤ c * ‖ε ^ 2‖ := hε_o

/-- Proposition (`\label{prop:qoi}`, part 1, lines 514–519, 1316–1332): if
`F_T - F_{T'} = ε^2 Ξ + r^ε` with `‖r^ε‖_1 = o(ε^2)` and `φ` is bounded measurable with
`∫ φ Ξ dμ ≠ 0`, then `|∫ φ (F_T - F_{T'}) dμ| = ε^2 |∫ φ Ξ dμ| + o(ε^2)` with nonzero leading
coefficient. -/
theorem prop_qoi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {FT FT' : ℝ → Ω → ℝ} {Ξ : Ω → ℝ} {r : ℝ → Ω → ℝ}
    (h_decomp : ∀ ε ω, FT ε ω - FT' ε ω = ε ^ 2 * Ξ ω + r ε ω)
    (hΞ_int : Integrable Ξ μ)
    (hr_int : ∀ᶠ ε in 𝓝 (0 : ℝ), Integrable (r ε) μ)
    (hr_o : (fun ε ↦ tvNorm μ (r ε)) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2))
    {φ : Ω → ℝ} (hφ_meas : Measurable φ) (hφ_bound : ∃ M, ∀ ω, |φ ω| ≤ M)
    (hφΞ : ∫ ω, φ ω * Ξ ω ∂μ ≠ 0) :
    ((fun ε ↦ |∫ ω, φ ω * (FT ε ω - FT' ε ω) ∂μ| - ε ^ 2 * |∫ ω, φ ω * Ξ ω ∂μ|)
      =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
    0 < |∫ ω, φ ω * Ξ ω ∂μ| := by
  obtain ⟨M, hM⟩ := hφ_bound
  set M₀ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM₀ : ∀ ω, |φ ω| ≤ M₀ := fun ω ↦ (hM ω).trans (le_max_left M 1)
  have hφΞ_int : Integrable (fun ω ↦ φ ω * Ξ ω) μ := by
    refine (hΞ_int.norm.const_mul M₀).mono'
      (hφ_meas.aestronglyMeasurable.mul hΞ_int.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₀ ω) (abs_nonneg _)
  refine ⟨?_, abs_pos.mpr hφΞ⟩
  rw [Asymptotics.isLittleO_iff] at hr_o ⊢
  intro c hc
  have hcM : 0 < c / M₀ := div_pos hc hM₀_pos
  filter_upwards [hr_int, hr_o hcM] with ε hε_int hε_o
  rw [Real.norm_of_nonneg (tvNorm_nonneg μ _)] at hε_o
  have hφr_int : Integrable (fun ω ↦ φ ω * r ε ω) μ := by
    refine (hε_int.norm.const_mul M₀).mono'
      (hφ_meas.aestronglyMeasurable.mul hε_int.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₀ ω) (abs_nonneg _)
  have hint_eq : ∫ ω, φ ω * (FT ε ω - FT' ε ω) ∂μ =
      ε ^ 2 * (∫ ω, φ ω * Ξ ω ∂μ) + ∫ ω, φ ω * r ε ω ∂μ := by
    have hfn : (fun ω ↦ φ ω * (FT ε ω - FT' ε ω)) =
        fun ω ↦ ε ^ 2 * (φ ω * Ξ ω) + φ ω * r ε ω := by
      ext ω
      rw [h_decomp ε ω]
      ring
    rw [hfn, integral_add (hφΞ_int.const_mul _) hφr_int, integral_const_mul]
  have hrem_le : |∫ ω, φ ω * r ε ω ∂μ| ≤ M₀ * tvNorm μ (r ε) := by
    rw [tvNorm_def]
    calc |∫ ω, φ ω * r ε ω ∂μ|
        ≤ ∫ ω, |φ ω * r ε ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, M₀ * |r ε ω| ∂μ := by
          refine integral_mono hφr_int.abs (hε_int.abs.const_mul M₀) fun ω ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hM₀ ω) (abs_nonneg _)
      _ = M₀ * ∫ ω, |r ε ω| ∂μ := integral_const_mul _ _
  have habs_diff :
      |(|∫ ω, φ ω * (FT ε ω - FT' ε ω) ∂μ| - ε ^ 2 * |∫ ω, φ ω * Ξ ω ∂μ|)| ≤
        |∫ ω, φ ω * r ε ω ∂μ| := by
    have hε2 : ε ^ 2 * |∫ ω, φ ω * Ξ ω ∂μ| = |ε ^ 2 * ∫ ω, φ ω * Ξ ω ∂μ| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    rw [hint_eq, hε2]
    set u := ε ^ 2 * ∫ ω, φ ω * Ξ ω ∂μ
    set v := ∫ ω, φ ω * r ε ω ∂μ
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := abs_sub_abs_le_abs_sub u (u + v)
      have h2 : |u - (u + v)| = |v| := by ring_nf; exact abs_neg v
      linarith
    · have h1 := abs_sub_abs_le_abs_sub (u + v) u
      have h2 : |(u + v) - u| = |v| := by ring_nf
      linarith
  rw [Real.norm_eq_abs]
  calc |(|∫ ω, φ ω * (FT ε ω - FT' ε ω) ∂μ| - ε ^ 2 * |∫ ω, φ ω * Ξ ω ∂μ|)|
      ≤ |∫ ω, φ ω * r ε ω ∂μ| := habs_diff
    _ ≤ M₀ * tvNorm μ (r ε) := hrem_le
    _ ≤ M₀ * (c / M₀ * ‖ε ^ 2‖) := mul_le_mul_of_nonneg_left hε_o (le_of_lt hM₀_pos)
    _ = c * ‖ε ^ 2‖ := by rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hM₀_pos)]

/-- Proposition (`\label{prop:qoi}`, part 2, lines 520, 1334–1342): over the unit ball of
`L^∞(μ)`, the optimal leading coefficient is `‖Ξ‖_1 = tvNorm μ Ξ`. -/
theorem prop_qoi_unitBall {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Ξ : Ω → ℝ} (hΞ_meas : Measurable Ξ) (hΞ_int : Integrable Ξ μ) :
    sSup { r : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, |φ ω| ≤ 1) ∧
      r = |∫ ω, φ ω * Ξ ω ∂μ| } = tvNorm μ Ξ :=
  tvNorm_eq_sSup_unitBall μ hΞ_meas hΞ_int

end

end Papers.arxiv_2608_01420
