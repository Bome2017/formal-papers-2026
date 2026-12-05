module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17075.QuaternionicPolyhedralDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Systems of Imprimitivity for Polyhedral Reflection Groups

Proves the complete classification of systems of imprimitivity for all 15 exceptional
quaternionic imprimitive reflection groups $G_K(L, H)$ ($K \in \{\mathcal{T}, \mathcal{O},
\mathcal{I}\}$, Theorem `TOIsys`, parts `(a)`–`(d)` and the 8 unique-system groups, matching
Table `QuaternionicSystems-table`), and proves the explicit unitary conjugacy
$G_{\mathcal{O}}(L_{14}^{\mathcal{O}}, 1) \cong_{\mathbb{H}}
G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, C_2)$ via $(1, (j - k)/\sqrt{2})$ (Example `sysimpconjex`).

## Main declarations

* `isImprimitivitySystem_grpT_L12_1_iff`, `isImprimitivitySystem_grpT_L12_C2_iff`,
  `isImprimitivitySystem_grpT_TQ8_iff`, `isImprimitivitySystem_grpT_TT_iff`: complete
  classification for the 4 tetrahedral reflection groups (Theorem `TOIsys`).
* `isImprimitivitySystem_grpO_L14_1_iff`, `isImprimitivitySystem_grpO_L18_1_iff`,
  `isImprimitivitySystem_grpO_L20_C2_iff`, `isImprimitivitySystem_grpO_L32_Q8_iff`,
  `isImprimitivitySystem_grpO_OT_iff`, `isImprimitivitySystem_grpO_OO_iff`: complete
  classification for the 6 octahedral reflection groups (Theorem `TOIsys`).
* `isImprimitivitySystem_grpI_L30_1_iff`, `isImprimitivitySystem_grpI_L32_C2_iff`,
  `isImprimitivitySystem_grpI_L20_1_iff`, `isImprimitivitySystem_grpI_L20_C2_iff`,
  `isImprimitivitySystem_grpI_II_iff`: complete classification for the 5 icosahedral reflection
  groups (Theorem `TOIsys`).
* `reflSysL12T`, `reflSysL14O`, `natCard_reflSysL12T`, `reflSysL14O_eq`, `natCard_reflSysL14O`,
  `jkConjMat`, `jkConjMat_mem_unitary`, `jkConjUnit`, `jkConjUnit_conj_swapRefl_jkDiag`,
  `jkConjUnit_conj_swapRefl_of_mem_reflSysL12T`, `conj_grpO_L14_1_eq_grpT_L12_C2`,
  `areConjugate_grpO_L14_1_grpT_L12_C2`: reflection systems $L_{12}^{\mathcal{T}},
  L_{14}^{\mathcal{O}}$ and explicit unitary conjugacy (Example `sysimpconjex`).

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`):
  - Section 5:
    Theorem `TOIsys` and Example `sysimpconjex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2601_17075

/-! ### 1. Theorem `TOIsys`: Systems of Imprimitivity for All 15 Groups -/

section Classification

private lemma sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma isImprimitivitySystem_imprimitiveReflGroup_zero
    (L H : Set (unitary ℍ[ℝ])) :
    IsImprimitivitySystem (imprimitiveReflGroup L H) (orthSystem (0 : ℍ[ℝ])) := by
  rw [imprimitiveReflGroup_def, isImprimitivitySystem_closure_iff]
  refine ⟨(isOrthogonalSystem_orthSystem_quat 0).isDecomposition, ?_⟩
  rintro g (⟨b, _, rfl⟩ | ⟨h, _, rfl⟩)
  · exact (preserves_orthSystem_zero_iff_isMonomialMatrix (swapRefl b)).mpr
      ((isMonomialMatrix_of_unitary_iff (swapRefl_mem_unitary b)).mpr (Or.inl rfl))
  · exact (preserves_orthSystem_zero_iff_isMonomialMatrix (diagRefl h)).mpr
      ((isMonomialMatrix_of_unitary_iff (diagRefl_mem_unitary h)).mpr
        (Or.inr (by simp)))

private lemma normSq_smul_unit (α : ℝ) (u : unitary ℍ[ℝ]) :
    Quaternion.normSq (α • (u : ℍ[ℝ])) = α ^ 2 := by
  have hu : Quaternion.normSq (u : ℍ[ℝ]) = 1 :=
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mp u.2
  rw [Quaternion.normSq_smul, hu, mul_one]

private lemma smul_unit_ne_zero {α : ℝ} (hα : α ≠ 0) (u : unitary ℍ[ℝ]) :
    α • (u : ℍ[ℝ]) ≠ 0 := by
  intro hz
  have h := normSq_smul_unit α u
  rw [hz, map_zero] at h
  exact hα (sq_eq_zero_iff.mp h.symm)

private lemma exists_canon_alpha_of_smul_unit (u : unitary ℍ[ℝ]) {α : ℝ}
    (hα : α ^ 2 ≤ 1) :
    ∃ β : ℝ, -1 < β ∧ β ≤ 1 ∧ orthSystem (α • (u : ℍ[ℝ])) = orthSystem (β • (u : ℍ[ℝ])) := by
  have hle : -1 ≤ α ∧ α ≤ 1 := by
    constructor <;> nlinarith
  by_cases hm1 : α = -1
  · subst hm1
    refine ⟨1, by norm_num, le_rfl, ?_⟩
    have hu : Quaternion.normSq ((-1 : ℝ) • (u : ℍ[ℝ])) = 1 := by
      rw [normSq_smul_unit]; norm_num
    rw [doublecountinprop_quat.2.2 ((-1 : ℝ) • (u : ℍ[ℝ])) ((1 : ℝ) • (u : ℍ[ℝ]))
      (by rw [hu]) (by rw [normSq_smul_unit]; norm_num)]
    right; refine ⟨hu, ?_⟩
    ext <;> simp
  · exact ⟨α, lt_of_le_of_ne hle.1 (Ne.symm hm1), hle.2, rfl⟩

private lemma jkDiag_ne_zero : (jkDiag : ℍ[ℝ]) ≠ 0 := by
  simpa using smul_unit_ne_zero one_ne_zero jkDiag

private lemma icosGen3_ne_zero : (icosGen3 : ℍ[ℝ]) ≠ 0 := by
  simpa using smul_unit_ne_zero one_ne_zero icosGen3

private lemma neg_one_unit_ne_one : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) ≠ 1 := by
  intro h
  have := congrArg QuaternionAlgebra.re h
  simp [Unitary.coe_neg] at this
  norm_num at this

/-- **Theorem `TOIsys` (c) for $G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, 1)$**. -/
theorem isImprimitivitySystem_grpT_L12_1_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpT_L12_1 S ↔
      ∃ α : ℝ, -1 < α ∧ α ≤ 1 ∧ S = orthSystem (α • (jkDiag : ℍ[ℝ])) := by
  constructor
  · intro hS
    have horth := isOrthogonalSystem_of_isIrreducible_unitary_quat
      isUnitarySubgroup_grpT_L12_1 isIrreducible_grpT_L12_1 hS
    obtain ⟨q, hqle, rfl⟩ := doublecountinprop_quat.1 S horth
    by_cases hq0 : q = 0
    · subst hq0; exact ⟨0, by norm_num, by norm_num, by simp⟩
    · rw [grpT_L12_1_def] at hS
      have ⟨hL, _⟩ := (isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _ hq0).mp hS
      have hc1 := hL 1 (by simp)
      have hci := hL Quaternion.unitI (by simp)
      have hch := hL hurwitzGen (by simp)
      have hrei : ((Quaternion.unitI : ℍ[ℝ]) * q).re = -q.imI := by simp
      have hreh : ((hurwitzGen : ℍ[ℝ]) * q).re = (q.re - q.imI - q.imJ - q.imK) / 2 := by
        simp [coe_hurwitzGen]; ring
      have hre1 : q.re = 0 := by
        rcases hc1 with h | h | h
        · simpa using h
        · exfalso
          have hq1 : q = 1 := by simpa using h
          rw [hq1] at hch
          rcases hch with h1 | h2 | h3
          · simp [coe_hurwitzGen] at h1
          · have := congrArg QuaternionAlgebra.re h2
            simp [coe_hurwitzGen] at this
          · have := congrArg QuaternionAlgebra.re h3
            simp [coe_hurwitzGen] at this; norm_num at this
        · exfalso
          have hqm1 : q = -1 := by simpa using h
          rw [hqm1] at hch
          rcases hch with h1 | h2 | h3
          · simp [coe_hurwitzGen] at h1
          · have := congrArg QuaternionAlgebra.re h2
            simp [coe_hurwitzGen] at this; norm_num at this
          · have := congrArg QuaternionAlgebra.re h3
            simp [coe_hurwitzGen] at this
      have himI : q.imI = 0 := by
        rcases hci with h | h | h
        · rw [hrei] at h; linarith
        · exfalso
          have hqi : q = -(Quaternion.unitI : ℍ[ℝ]) := by simpa using h
          rw [hqi] at hch
          rcases hch with h1 | h2 | h3
          · simp [coe_hurwitzGen] at h1
          · have := congrArg QuaternionAlgebra.re h2
            simp [coe_hurwitzGen] at this
          · have := congrArg QuaternionAlgebra.re h3
            simp [coe_hurwitzGen] at this
        · exfalso
          have hqi : q = (Quaternion.unitI : ℍ[ℝ]) := by simpa using h
          rw [hqi] at hch
          rcases hch with h1 | h2 | h3
          · simp [coe_hurwitzGen] at h1
          · have := congrArg QuaternionAlgebra.re h2
            simp [coe_hurwitzGen] at this
          · have := congrArg QuaternionAlgebra.re h3
            simp [coe_hurwitzGen] at this
      have hsum : q.imJ + q.imK = 0 := by
        rcases hch with h | h | h
        · rw [hreh, hre1, himI] at h; linarith
        · exfalso; have := congrArg QuaternionAlgebra.re h
          simp [hre1, coe_hurwitzGen] at this
        · exfalso; have := congrArg QuaternionAlgebra.re h
          simp [hre1, coe_hurwitzGen] at this
      have hq_eq : q = (Real.sqrt 2 * q.imJ) • (jkDiag : ℍ[ℝ]) := by
        ext <;> simp only [hre1, himI, show q.imK = -q.imJ by linarith, coe_jkDiag,
          QuaternionAlgebra.smul_mk, smul_eq_mul, mul_zero]
        · ring_nf; rw [sq_sqrt2]; ring
        · ring_nf; rw [sq_sqrt2]; ring
      rw [hq_eq] at hqle ⊢
      rw [normSq_smul_unit] at hqle
      exact exists_canon_alpha_of_smul_unit jkDiag hqle
  · rintro ⟨α, _, _, rfl⟩
    by_cases hα : α = 0
    · subst hα; rw [zero_smul, grpT_L12_1_def]
      exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _
    · rw [grpT_L12_1_def, isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        (smul_unit_ne_zero hα jkDiag)]
      refine ⟨fun β hβ ↦ Or.inl ?_, fun _ hh _ ↦ False.elim hh⟩
      rcases hβ with rfl | rfl | rfl
      · simp [coe_jkDiag]
      · simp [coe_jkDiag]
      · simp [coe_jkDiag, coe_hurwitzGen]; ring

/-- **Theorem `TOIsys` (a) for $G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, C_2)$**. -/
theorem isImprimitivitySystem_grpT_L12_C2_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpT_L12_C2 S ↔
      S = orthSystem 0 ∨ S = orthSystem (jkDiag : ℍ[ℝ]) := by
  constructor
  · intro hS
    obtain ⟨α, hαlo, hαhi, rfl⟩ :=
      (isImprimitivitySystem_grpT_L12_1_iff S).mp (hS.anti grpT_L12_1_le_grpT_L12_C2)
    by_cases hα : α = 0
    · left; subst hα; simp
    · right
      rw [grpT_L12_C2_def] at hS
      have hcond := ((isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        (smul_unit_ne_zero hα jkDiag)).mp hS).2 (-1) (by simp) neg_one_unit_ne_one
      have hre := congrArg QuaternionAlgebra.re hcond
      simp only [Unitary.coe_neg, OneMemClass.coe_one, Quaternion.re_neg, Quaternion.re_one,
        Quaternion.re_coe, normSq_smul_unit] at hre
      have hα1 : α = 1 := by nlinarith
      subst hα1; simp
  · rintro (rfl | rfl)
    · rw [grpT_L12_C2_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _
    · have h1 := (isImprimitivitySystem_grpT_L12_1_iff (orthSystem (jkDiag : ℍ[ℝ]))).mpr
        ⟨1, by norm_num, le_rfl, by simp⟩
      rw [grpT_L12_1_def] at h1
      have hL := ((isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        jkDiag_ne_zero).mp h1).1
      rw [grpT_L12_C2_def, isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        jkDiag_ne_zero]
      refine ⟨hL, fun h hh _ ↦ ?_⟩
      simp only [Set.mem_singleton_iff] at hh; subst hh
      have hns : Quaternion.normSq (jkDiag : ℍ[ℝ]) = 1 :=
        (Quaternion.mem_unitary_iff_normSq_eq_one _).mp jkDiag.2
      rw [hns]; simp [Unitary.coe_neg]

/-- **Theorem `TOIsys` (unique system) for $G_{\mathcal{T}}(\mathcal{T}, Q_8)$**. -/
theorem isImprimitivitySystem_grpT_TQ8_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpT_TQ8 S ↔ S = orthSystem 0 := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ by
    rw [hS, grpT_TQ8_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _⟩
  rcases (isImprimitivitySystem_grpT_L12_C2_iff S).mp
    (hS.anti grpT_L12_C2_le_grpT_TQ8) with rfl | rfl
  · rfl
  · exfalso
    rw [grpT_TQ8_def] at hS
    have hL := ((isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
      jkDiag_ne_zero).mp hS).1
    have hj := hL Quaternion.unitJ (by simp)
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rcases hj with h1 | h2 | h3
    · simp only [Quaternion.coe_unitJ, coe_jkDiag, Quaternion.re_mul] at h1; linarith
    · have := congrArg QuaternionAlgebra.imK h2
      simp only [coe_jkDiag, Quaternion.coe_unitJ, Quaternion.imK_star] at this; linarith
    · have := congrArg QuaternionAlgebra.imK h3
      simp only [coe_jkDiag, Quaternion.coe_unitJ, Quaternion.imK_neg, Quaternion.imK_star] at this
      linarith

/-- **Theorem `TOIsys` (unique system) for $G_{\mathcal{T}}(\mathcal{T}, \mathcal{T})$**. -/
theorem isImprimitivitySystem_grpT_TT_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpT_TT S ↔ S = orthSystem 0 :=
  ⟨fun hS ↦ (isImprimitivitySystem_grpT_TQ8_iff S).mp (hS.anti grpT_TQ8_le_grpT_TT),
   fun hS ↦ by rw [hS, grpT_TT_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _⟩

/-- **Theorem `TOIsys` (a) for $G_{\mathcal{O}}(L_{14}^{\mathcal{O}}, 1)$**. -/
theorem isImprimitivitySystem_grpO_L14_1_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpO_L14_1 S ↔
      S = orthSystem 0 ∨ S = orthSystem (jkDiag : ℍ[ℝ]) := by
  constructor
  · intro hS
    obtain ⟨α, hαlo, hαhi, rfl⟩ :=
      (isImprimitivitySystem_grpT_L12_1_iff S).mp (hS.anti grpT_L12_1_le_grpO_L14_1)
    by_cases hα : α = 0
    · left; subst hα; simp
    · right
      rw [grpO_L14_1_def] at hS
      have hL := ((isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        (smul_unit_ne_zero hα jkDiag)).mp hS).1
      rcases hL jkDiag (by simp) with h1 | h2 | h3
      · exfalso
        have hns : ((jkDiag : ℍ[ℝ]) * (α • (jkDiag : ℍ[ℝ]))).re = -α := by
          simp only [coe_jkDiag, Quaternion.re_mul, Quaternion.re_smul, Quaternion.imI_smul,
            Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
          ring_nf; rw [sq_sqrt2]; ring
        rw [hns] at h1; exact hα (by linarith)
      · exfalso
        have := congrArg QuaternionAlgebra.imJ h2
        have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        simp only [coe_jkDiag, Quaternion.imJ_smul, Quaternion.imJ_star, smul_eq_mul] at this
        have hαm1 : α = -1 := by nlinarith
        linarith
      · have := congrArg QuaternionAlgebra.imJ h3
        have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        simp only [coe_jkDiag, Quaternion.imJ_smul, Quaternion.imJ_neg, Quaternion.imJ_star,
          smul_eq_mul] at this
        have hα1 : α = 1 := by nlinarith
        subst hα1; simp
  · rintro (rfl | rfl)
    · rw [grpO_L14_1_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _
    · have h1 := (isImprimitivitySystem_grpT_L12_1_iff (orthSystem (jkDiag : ℍ[ℝ]))).mpr
        ⟨1, by norm_num, le_rfl, by simp⟩
      rw [grpT_L12_1_def] at h1
      have hL := ((isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        jkDiag_ne_zero).mp h1).1
      rw [grpO_L14_1_def, isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        jkDiag_ne_zero]
      refine ⟨fun β hβ ↦ ?_, fun _ hh _ ↦ False.elim hh⟩
      rcases hβ with rfl | rfl | rfl | rfl
      · exact hL 1 (by simp)
      · exact hL Quaternion.unitI (by simp)
      · exact hL hurwitzGen (by simp)
      · right; right; ext <;> simp [coe_jkDiag]

/-- **Theorem `TOIsys` (c) for $G_{\mathcal{O}}(L_{18}^{\mathcal{O}}, 1)$**. -/
theorem isImprimitivitySystem_grpO_L18_1_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpO_L18_1 S ↔
      ∃ α : ℝ, -1 < α ∧ α ≤ 1 ∧ S = orthSystem (α • (jkDiag : ℍ[ℝ])) := by
  constructor
  · intro hS
    have horth := isOrthogonalSystem_of_isIrreducible_unitary_quat
      isUnitarySubgroup_grpO_L18_1 isIrreducible_grpO_L18_1 hS
    obtain ⟨q, hqle, rfl⟩ := doublecountinprop_quat.1 S horth
    by_cases hq0 : q = 0
    · subst hq0; exact ⟨0, by norm_num, by norm_num, by simp⟩
    · rw [grpO_L18_1_def] at hS
      have ⟨hL, _⟩ := (isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _ hq0).mp hS
      have hc1 := hL 1 (by simp)
      have hco := hL octGen1 (by simp)
      have hch := hL hurwitzGen (by simp)
      have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hreo : ((octGen1 : ℍ[ℝ]) * q).re = (Real.sqrt 2 / 2) * (q.re - q.imI) := by
        simp [coe_octGen1]; ring
      have hreh : ((hurwitzGen : ℍ[ℝ]) * q).re = (q.re - q.imI - q.imJ - q.imK) / 2 := by
        simp [coe_hurwitzGen]; ring
      have hre1 : q.re = 0 := by
        rcases hc1 with h | h | h
        · simpa using h
        · exfalso; have hq1 : q = 1 := by simpa using h
          rw [hq1] at hco
          rcases hco with h1 | h2 | h3
          · simp only [mul_one, coe_octGen1] at h1
            linarith
          · have := congrArg QuaternionAlgebra.re h2
            simp only [Quaternion.re_one, coe_octGen1, Quaternion.re_star] at this
            nlinarith [sq_sqrt2]
          · have := congrArg QuaternionAlgebra.re h3
            simp only [Quaternion.re_one, coe_octGen1, Quaternion.re_neg, Quaternion.re_star]
              at this
            nlinarith [sq_sqrt2]
        · exfalso; have hqm1 : q = -1 := by simpa using h
          rw [hqm1] at hco
          rcases hco with h1 | h2 | h3
          · simp only [coe_octGen1, Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one,
              Quaternion.imI_neg, Quaternion.imI_one, Quaternion.imJ_neg, Quaternion.imJ_one,
              Quaternion.imK_neg, Quaternion.imK_one] at h1
            linarith
          · have := congrArg QuaternionAlgebra.re h2
            simp only [Quaternion.re_neg, Quaternion.re_one, coe_octGen1, Quaternion.re_star]
              at this
            nlinarith [sq_sqrt2]
          · have := congrArg QuaternionAlgebra.re h3
            simp only [Quaternion.re_neg, Quaternion.re_one, coe_octGen1, Quaternion.re_star]
              at this
            nlinarith [sq_sqrt2]
      have himI : q.imI = 0 := by
        rcases hco with h | h | h
        · rw [hreo, hre1] at h; nlinarith
        · exfalso; have := congrArg QuaternionAlgebra.re h
          simp only [hre1, coe_octGen1, Quaternion.re_star] at this; linarith
        · exfalso; have := congrArg QuaternionAlgebra.re h
          simp only [hre1, coe_octGen1, Quaternion.re_neg, Quaternion.re_star] at this; linarith
      have hsum : q.imJ + q.imK = 0 := by
        rcases hch with h | h | h
        · rw [hreh, hre1, himI] at h; linarith
        · exfalso; have := congrArg QuaternionAlgebra.re h
          simp [hre1, coe_hurwitzGen] at this
        · exfalso; have := congrArg QuaternionAlgebra.re h
          simp [hre1, coe_hurwitzGen] at this
      have hq_eq : q = (Real.sqrt 2 * q.imJ) • (jkDiag : ℍ[ℝ]) := by
        ext <;> simp only [hre1, himI, show q.imK = -q.imJ by linarith, coe_jkDiag,
          QuaternionAlgebra.smul_mk, smul_eq_mul, mul_zero]
        · ring_nf; rw [sq_sqrt2]; ring
        · ring_nf; rw [sq_sqrt2]; ring
      rw [hq_eq] at hqle ⊢
      rw [normSq_smul_unit] at hqle
      exact exists_canon_alpha_of_smul_unit jkDiag hqle
  · rintro ⟨α, _, _, rfl⟩
    by_cases hα : α = 0
    · subst hα; rw [zero_smul, grpO_L18_1_def]
      exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _
    · rw [grpO_L18_1_def, isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        (smul_unit_ne_zero hα jkDiag)]
      refine ⟨fun β hβ ↦ Or.inl ?_, fun _ hh _ ↦ False.elim hh⟩
      rcases hβ with rfl | rfl | rfl
      · simp [coe_jkDiag]
      · simp [coe_jkDiag, coe_octGen1]
      · simp [coe_jkDiag, coe_hurwitzGen]; ring

/-- **Theorem `TOIsys` (a) for $G_{\mathcal{O}}(L_{20}^{\mathcal{O}}, C_2)$**. -/
theorem isImprimitivitySystem_grpO_L20_C2_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpO_L20_C2 S ↔
      S = orthSystem 0 ∨ S = orthSystem (jkDiag : ℍ[ℝ]) := by
  constructor
  · intro hS
    exact (isImprimitivitySystem_grpO_L14_1_iff S).mp (hS.anti grpO_L14_1_le_grpO_L20_C2)
  · rintro (rfl | rfl)
    · rw [grpO_L20_C2_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _
    · have h1 := (isImprimitivitySystem_grpO_L18_1_iff (orthSystem (jkDiag : ℍ[ℝ]))).mpr
        ⟨1, by norm_num, le_rfl, by simp⟩
      rw [grpO_L18_1_def] at h1
      have hL := ((isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        jkDiag_ne_zero).mp h1).1
      rw [grpO_L20_C2_def, isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        jkDiag_ne_zero]
      refine ⟨fun β hβ ↦ ?_, fun _ hh _ ↦ False.elim hh⟩
      rcases hβ with rfl | rfl | rfl | rfl
      · exact hL 1 (by simp)
      · exact hL octGen1 (by simp)
      · exact hL hurwitzGen (by simp)
      · right; right; ext <;> simp [coe_jkDiag]

/-- **Theorem `TOIsys` (unique system) for $G_{\mathcal{O}}(L_{32}^{\mathcal{O}}, Q_8)$**. -/
theorem isImprimitivitySystem_grpO_L32_Q8_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpO_L32_Q8 S ↔ S = orthSystem 0 := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ by
    rw [hS, grpO_L32_Q8_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _⟩
  rcases (isImprimitivitySystem_grpO_L20_C2_iff S).mp
    (hS.anti grpO_L20_C2_le_grpO_L32_Q8) with rfl | rfl
  · rfl
  · exfalso
    rw [grpO_L32_Q8_def] at hS
    have hL := ((isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
      jkDiag_ne_zero).mp hS).1
    have hj := hL Quaternion.unitJ (by simp)
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rcases hj with h1 | h2 | h3
    · simp only [Quaternion.coe_unitJ, coe_jkDiag, Quaternion.re_mul] at h1; linarith
    · have := congrArg QuaternionAlgebra.imK h2
      simp only [coe_jkDiag, Quaternion.coe_unitJ, Quaternion.imK_star] at this; linarith
    · have := congrArg QuaternionAlgebra.imK h3
      simp only [coe_jkDiag, Quaternion.coe_unitJ, Quaternion.imK_neg, Quaternion.imK_star] at this
      linarith

/-- **Theorem `TOIsys` (unique system) for $G_{\mathcal{O}}(\mathcal{O}, \mathcal{T})$**. -/
theorem isImprimitivitySystem_grpO_OT_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpO_OT S ↔ S = orthSystem 0 :=
  ⟨fun hS ↦ (isImprimitivitySystem_grpO_L32_Q8_iff S).mp (hS.anti grpO_L32_Q8_le_grpO_OT),
   fun hS ↦ by rw [hS, grpO_OT_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _⟩

/-- **Theorem `TOIsys` (unique system) for $G_{\mathcal{O}}(\mathcal{O}, \mathcal{O})$**. -/
theorem isImprimitivitySystem_grpO_OO_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpO_OO S ↔ S = orthSystem 0 :=
  ⟨fun hS ↦ (isImprimitivitySystem_grpO_OT_iff S).mp (hS.anti grpO_OT_le_grpO_OO),
   fun hS ↦ by rw [hS, grpO_OO_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _⟩

/-- **Theorem `TOIsys` (d) for $G_{\mathcal{I}}(L_{30}^{\mathcal{I}}, 1)$**. -/
theorem isImprimitivitySystem_grpI_L30_1_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpI_L30_1 S ↔
      ∃ α : ℝ, -1 < α ∧ α ≤ 1 ∧ S = orthSystem (α • (icosGen3 : ℍ[ℝ])) := by
  constructor
  · intro hS
    have horth := isOrthogonalSystem_of_isIrreducible_unitary_quat
      isUnitarySubgroup_grpI_L30_1 isIrreducible_grpI_L30_1 hS
    obtain ⟨q, hqle, rfl⟩ := doublecountinprop_quat.1 S horth
    by_cases hq0 : q = 0
    · subst hq0; exact ⟨0, by norm_num, by norm_num, by simp⟩
    · rw [grpI_L30_1_def] at hS
      have ⟨hL, _⟩ := (isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _ hq0).mp hS
      have hc1 := hL 1 (by simp)
      have hch := hL hurwitzGen (by simp)
      have hci1 := hL icosGen1 (by simp)
      have hreh : ((hurwitzGen : ℍ[ℝ]) * q).re = (q.re - q.imI - q.imJ - q.imK) / 2 := by
        simp [coe_hurwitzGen]; ring
      have hrei1 : ((icosGen1 : ℍ[ℝ]) * q).re =
          (tauReal * q.re - sigmaReal * q.imI + q.imJ) / 2 := by
        simp [coe_icosGen1]; ring
      have hre1 : q.re = 0 := by
        rcases hc1 with h | h | h
        · simpa using h
        · exfalso; have hq1 : q = 1 := by simpa using h
          rw [hq1] at hch
          rcases hch with h1 | h2 | h3
          · simp [coe_hurwitzGen] at h1
          · have := congrArg QuaternionAlgebra.re h2
            simp [coe_hurwitzGen] at this
          · have := congrArg QuaternionAlgebra.re h3
            simp [coe_hurwitzGen] at this; norm_num at this
        · exfalso; have hqm1 : q = -1 := by simpa using h
          rw [hqm1] at hch
          rcases hch with h1 | h2 | h3
          · simp [coe_hurwitzGen] at h1
          · have := congrArg QuaternionAlgebra.re h2
            simp [coe_hurwitzGen] at this; norm_num at this
          · have := congrArg QuaternionAlgebra.re h3
            simp [coe_hurwitzGen] at this
      have hsum : q.imI + q.imJ + q.imK = 0 := by
        rcases hch with h | h | h
        · rw [hreh, hre1] at h; linarith
        · exfalso; have := congrArg QuaternionAlgebra.re h
          simp [hre1, coe_hurwitzGen] at this
        · exfalso; have := congrArg QuaternionAlgebra.re h
          simp [hre1, coe_hurwitzGen] at this
      have hjrel : q.imJ = sigmaReal * q.imI := by
        rcases hci1 with h | h | h
        · rw [hrei1, hre1] at h; linarith
        · exfalso; have := congrArg QuaternionAlgebra.re h
          simp only [hre1, coe_icosGen1, Quaternion.re_star] at this; linarith [tauReal_pos]
        · exfalso; have := congrArg QuaternionAlgebra.re h
          simp only [hre1, coe_icosGen1, Quaternion.re_neg, Quaternion.re_star] at this
          linarith [tauReal_pos]
      have hkrel : q.imK = -sigmaReal ^ 2 * q.imI := by
        have hsq := sigmaReal_sq
        calc q.imK = -(q.imI + q.imJ) := by linarith
          _ = -(1 + sigmaReal) * q.imI := by rw [hjrel]; ring
          _ = -sigmaReal ^ 2 * q.imI := by rw [hsq]; ring
      have hq_eq : q = (2 * sigmaReal * q.imI) • (icosGen3 : ℍ[ℝ]) := by
        have hprod := tauReal_mul_sigmaReal
        ext <;> simp only [hre1, hjrel, hkrel, coe_icosGen3, QuaternionAlgebra.smul_mk,
          smul_eq_mul, mul_zero]
        · calc q.imI = -(tauReal * sigmaReal) * q.imI := by rw [hprod]; ring
            _ = (2 * sigmaReal * q.imI) * (-tauReal / 2) := by ring
        · ring
        · ring
      rw [hq_eq] at hqle ⊢
      rw [normSq_smul_unit] at hqle
      exact exists_canon_alpha_of_smul_unit icosGen3 hqle
  · rintro ⟨α, _, _, rfl⟩
    by_cases hα : α = 0
    · subst hα; rw [zero_smul, grpI_L30_1_def]
      exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _
    · rw [grpI_L30_1_def, isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        (smul_unit_ne_zero hα icosGen3)]
      refine ⟨fun β hβ ↦ Or.inl ?_, fun _ hh _ ↦ False.elim hh⟩
      rcases hβ with rfl | rfl | rfl
      · simp [coe_icosGen3]
      · simp only [coe_icosGen3, coe_hurwitzGen, Quaternion.re_mul, Quaternion.re_smul,
          Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
        calc 1 / 2 * (α * 0) - 1 / 2 * (α * (-tauReal / 2)) - 1 / 2 * (α * (1 / 2)) -
              1 / 2 * (α * (-sigmaReal / 2))
            = α * (tauReal + sigmaReal - 1) / 4 := by ring
          _ = 0 := by rw [tauReal_add_sigmaReal]; ring
      · simp only [coe_icosGen3, coe_icosGen1, Quaternion.re_mul, Quaternion.re_smul,
          Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
        calc tauReal / 2 * (α * 0) - sigmaReal / 2 * (α * (-tauReal / 2)) -
              -1 / 2 * (α * (1 / 2)) - 0 * (α * (-sigmaReal / 2))
            = α * (tauReal * sigmaReal + 1) / 4 := by ring
          _ = 0 := by rw [tauReal_mul_sigmaReal]; ring

/-- **Theorem `TOIsys` (b) for $G_{\mathcal{I}}(L_{32}^{\mathcal{I}}, C_2)$**. -/
theorem isImprimitivitySystem_grpI_L32_C2_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpI_L32_C2 S ↔
      S = orthSystem 0 ∨ S = orthSystem (icosGen3 : ℍ[ℝ]) := by
  constructor
  · intro hS
    obtain ⟨α, hαlo, hαhi, rfl⟩ :=
      (isImprimitivitySystem_grpI_L30_1_iff S).mp (hS.anti grpI_L30_1_le_grpI_L32_C2)
    by_cases hα : α = 0
    · left; subst hα; simp
    · right
      rw [grpI_L32_C2_def] at hS
      have hL := ((isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        (smul_unit_ne_zero hα icosGen3)).mp hS).1
      rcases hL icosGen3 (by simp) with h1 | h2 | h3
      · exfalso
        have hns : ((icosGen3 : ℍ[ℝ]) * (α • (icosGen3 : ℍ[ℝ]))).re = -α := by
          have hsq : Quaternion.normSq (icosGen3 : ℍ[ℝ]) = 1 :=
            (Quaternion.mem_unitary_iff_normSq_eq_one _).mp icosGen3.2
          simp only [Quaternion.normSq_def', coe_icosGen3] at hsq
          simp only [coe_icosGen3, Quaternion.re_mul, Quaternion.re_smul, Quaternion.imI_smul,
            Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
          calc 0 * (α * 0) - -tauReal / 2 * (α * (-tauReal / 2)) -
                1 / 2 * (α * (1 / 2)) - -sigmaReal / 2 * (α * (-sigmaReal / 2))
              = -α * (0 ^ 2 + (-tauReal / 2) ^ 2 + (1 / 2) ^ 2 + (-sigmaReal / 2) ^ 2) := by ring
            _ = -α * 1 := by rw [hsq]
            _ = -α := by ring
        rw [hns] at h1; exact hα (by linarith)
      · exfalso
        have := congrArg QuaternionAlgebra.imJ h2
        simp only [coe_icosGen3, Quaternion.imJ_smul, Quaternion.imJ_star, smul_eq_mul] at this
        linarith
      · have := congrArg QuaternionAlgebra.imJ h3
        simp only [coe_icosGen3, Quaternion.imJ_smul, Quaternion.imJ_neg, Quaternion.imJ_star,
          smul_eq_mul] at this
        have hα1 : α = 1 := by linarith
        subst hα1; simp
  · rintro (rfl | rfl)
    · rw [grpI_L32_C2_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _
    · have h1 := (isImprimitivitySystem_grpI_L30_1_iff (orthSystem (icosGen3 : ℍ[ℝ]))).mpr
        ⟨1, by norm_num, le_rfl, by simp⟩
      rw [grpI_L30_1_def] at h1
      have hL := ((isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        icosGen3_ne_zero).mp h1).1
      rw [grpI_L32_C2_def, isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
        icosGen3_ne_zero]
      refine ⟨fun β hβ ↦ ?_, fun _ hh _ ↦ False.elim hh⟩
      rcases hβ with rfl | rfl | rfl | rfl
      · exact hL 1 (by simp)
      · exact hL hurwitzGen (by simp)
      · exact hL icosGen1 (by simp)
      · right; right; ext <;> simp [coe_icosGen3]

/-- **Theorem `TOIsys` (unique system) for $G_{\mathcal{I}}(L_{20}^{\mathcal{I}}, 1)$**. -/
theorem isImprimitivitySystem_grpI_L20_1_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpI_L20_1 S ↔ S = orthSystem 0 := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ by
    rw [hS, grpI_L20_1_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _⟩
  obtain ⟨α, _, _, rfl⟩ :=
    (isImprimitivitySystem_grpT_L12_1_iff S).mp (hS.anti grpT_L12_1_le_grpI_L20_1)
  by_cases hα : α = 0
  · subst hα; simp
  · exfalso
    rw [grpI_L20_1_def] at hS
    have hL := ((isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _
      (smul_unit_ne_zero hα jkDiag)).mp hS).1
    rcases hL icosGen2 (by simp) with h1 | h2 | h3
    · have hre : ((icosGen2 : ℍ[ℝ]) * (α • (jkDiag : ℍ[ℝ]))).re =
          α * (Real.sqrt 5 * Real.sqrt 2 / 4) := by
        simp only [coe_icosGen2, coe_jkDiag, Quaternion.re_mul, Quaternion.re_smul,
          Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
        calc 0 * (α * 0) - 1 / 2 * (α * 0) - sigmaReal / 2 * (α * (Real.sqrt 2 / 2)) -
              tauReal / 2 * (α * (-Real.sqrt 2 / 2))
            = α * ((tauReal - sigmaReal) * Real.sqrt 2 / 4) := by ring
          _ = α * (Real.sqrt 5 * Real.sqrt 2 / 4) := by rw [tauReal_sub_sigmaReal]
      rw [hre] at h1
      have hpos : 0 < Real.sqrt 5 * Real.sqrt 2 / 4 := by
        have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
        positivity
      rcases mul_eq_zero.mp h1 with h0 | h0
      · exact hα h0
      · linarith
    · have := congrArg QuaternionAlgebra.imI h2
      simp only [coe_jkDiag, coe_icosGen2, Quaternion.imI_smul, Quaternion.imI_star,
        smul_eq_mul, mul_zero] at this
      norm_num at this
    · have := congrArg QuaternionAlgebra.imI h3
      simp only [coe_jkDiag, coe_icosGen2, Quaternion.imI_smul, Quaternion.imI_neg,
        Quaternion.imI_star, smul_eq_mul, mul_zero] at this
      norm_num at this

/-- **Theorem `TOIsys` (unique system) for $G_{\mathcal{I}}(L_{20}^{\mathcal{I}}, C_2)$**. -/
theorem isImprimitivitySystem_grpI_L20_C2_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpI_L20_C2 S ↔ S = orthSystem 0 :=
  ⟨fun hS ↦ (isImprimitivitySystem_grpI_L20_1_iff S).mp (hS.anti grpI_L20_1_le_grpI_L20_C2),
   fun hS ↦ by rw [hS, grpI_L20_C2_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _⟩

/-- **Theorem `TOIsys` (unique system) for $G_{\mathcal{I}}(\mathcal{I}, \mathcal{I})$**. -/
theorem isImprimitivitySystem_grpI_II_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem grpI_II S ↔ S = orthSystem 0 :=
  ⟨fun hS ↦ (isImprimitivitySystem_grpI_L20_C2_iff S).mp (hS.anti grpI_L20_C2_le_grpI_II),
   fun hS ↦ by rw [hS, grpI_II_def]; exact isImprimitivitySystem_imprimitiveReflGroup_zero _ _⟩

end Classification

/-! ### 2. Example `sysimpconjex`: Reflection Systems and Conjugacy -/

section ConjugacyExample

/-- The 12-element reflection system $L_{12}^{\mathcal{T}}$ generated by
$\{1, i, (1+i+j+k)/2\}$. -/
noncomputable def reflSysL12T : Set ℍ[ℝ] :=
  {x | reflSystemClosure {1, (Quaternion.unitI : ℍ[ℝ]), (hurwitzGen : ℍ[ℝ])} x}

/-- The 14-element reflection system $L_{14}^{\mathcal{O}}$ generated by
$\{1, i, (1+i+j+k)/2, (j-k)/\sqrt{2}\}$. -/
noncomputable def reflSysL14O : Set ℍ[ℝ] :=
  {x | reflSystemClosure
    {1, (Quaternion.unitI : ℍ[ℝ]), (hurwitzGen : ℍ[ℝ]), (jkDiag : ℍ[ℝ])} x}

private noncomputable def l12List : List (unitary ℍ[ℝ]) :=
  [1, -1, Quaternion.unitI, -Quaternion.unitI,
   hurwitzGen, -hurwitzGen, hurwitzGen⁻¹, -hurwitzGen⁻¹,
   hurwitzGen * Quaternion.unitI * hurwitzGen,
   -(hurwitzGen * Quaternion.unitI * hurwitzGen),
   (hurwitzGen * Quaternion.unitI * hurwitzGen)⁻¹,
   -(hurwitzGen * Quaternion.unitI * hurwitzGen)⁻¹]

private lemma l12List_nodup : l12List.Nodup := by
  have hneq {u v : unitary ℍ[ℝ]}
      (h : (u : ℍ[ℝ]).re ≠ (v : ℍ[ℝ]).re ∨ (u : ℍ[ℝ]).imI ≠ (v : ℍ[ℝ]).imI ∨
        (u : ℍ[ℝ]).imJ ≠ (v : ℍ[ℝ]).imJ ∨ (u : ℍ[ℝ]).imK ≠ (v : ℍ[ℝ]).imK) : u ≠ v := by
    intro huv; subst huv
    rcases h with h | h | h | h <;> exact h rfl
  rw [l12List]
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
    List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
    List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
    List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false]; push Not)
  all_goals
    repeat' constructor
    all_goals
      apply hneq
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_neg,
        OneMemClass.coe_one, Quaternion.coe_unitI, coe_hurwitzGen, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
        Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg,
        Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_one,
        Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
      norm_num

private lemma l12List_imJ_eq_imK :
    ∀ u ∈ l12List, (u : ℍ[ℝ]).imJ = (u : ℍ[ℝ]).imK := by
  intro u hu
  simp only [l12List, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_neg,
      OneMemClass.coe_one, Quaternion.coe_unitI, coe_hurwitzGen, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.imJ_star,
      Quaternion.imK_star, Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.imJ_one,
      Quaternion.imK_one] <;> norm_num

private lemma reflSysL12T_eq_image :
    reflSysL12T = (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ])) '' {u | u ∈ l12List} := by
  have hi_tet : Quaternion.unitI ∈ Quaternion.binaryTetrahedralSubgroup := by
    rw [← waldronT_eq_binaryTetrahedralSubgroup]
    exact Subgroup.subset_closure (Set.mem_insert _ _)
  have hmem_tet : ∀ u ∈ l12List, u ∈ Quaternion.binaryTetrahedralSubgroup := by
    have hneg {x : unitary ℍ[ℝ]} (hx : x ∈ Quaternion.binaryTetrahedralSubgroup) :
        -x ∈ Quaternion.binaryTetrahedralSubgroup := by
      have : (-1 : unitary ℍ[ℝ]) * x = -x := by ext <;> simp [Unitary.coe_neg]
      exact this ▸ mul_mem Quaternion.neg_one_mem_binaryTetrahedralSubgroup hx
    have hh := hurwitzGen_mem_binaryTetrahedralSubgroup
    have hhih := mul_mem (mul_mem hh hi_tet) hh
    intro u hu
    simp only [l12List, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact Quaternion.neg_one_mem_binaryTetrahedralSubgroup
    · exact hi_tet
    · exact hneg hi_tet
    · exact hh
    · exact hneg hh
    · exact inv_mem hh
    · exact hneg (inv_mem hh)
    · exact hhih
    · exact hneg hhih
    · exact inv_mem hhih
    · exact hneg (inv_mem hhih)
  have htet_re : ∀ v ∈ Quaternion.binaryTetrahedralSubgroup,
      (v : ℍ[ℝ]).re = 1 ∨ (v : ℍ[ℝ]).re = -1 ∨ (v : ℍ[ℝ]).re = 0 ∨
        (v : ℍ[ℝ]).re = 1 / 2 ∨ (v : ℍ[ℝ]).re = -1 / 2 := by
    intro v hv
    by_contra hx
    let P : ℝ → Prop := fun r ↦ r = 1 ∨ r = -1 ∨ r = 0 ∨ r = 1 / 2 ∨ r = -1 / 2
    have hsum := Quaternion.sum_binaryTetrahedralSubgroup_re (fun r ↦ if P r then (0 : ℕ) else 1)
    have hge : 1 ≤ ∑ y : Quaternion.binaryTetrahedralSubgroup,
        (if P (y.1 : ℍ[ℝ]).re then (0 : ℕ) else 1) := by
      have hpos : 0 < (if P (v : ℍ[ℝ]).re then (0 : ℕ) else 1) := by
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]; norm_num
      exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := fun y : Quaternion.binaryTetrahedralSubgroup ↦
          if P (y.1 : ℍ[ℝ]).re then (0 : ℕ) else 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨v, hv⟩)))
    rw [hsum] at hge; simp only [P] at hge; norm_num at hge
  have hcomplete : ∀ u ∈ Quaternion.binaryTetrahedralSubgroup,
      (u : ℍ[ℝ]).imJ = (u : ℍ[ℝ]).imK → u ∈ l12List := by
    intro u hu hjk
    have hns : Quaternion.normSq (u : ℍ[ℝ]) = 1 :=
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mp u.2
    simp only [Quaternion.normSq_def', hjk] at hns
    have hre_vals := htet_re u hu
    have him_neg := htet_re (u * Quaternion.unitI) (mul_mem hu hi_tet)
    simp only [Submonoid.coe_mul, Quaternion.coe_unitI, Quaternion.re_mul,
      mul_zero, mul_one, zero_sub, sub_zero] at him_neg
    have him_vals : (u : ℍ[ℝ]).imI = 1 ∨ (u : ℍ[ℝ]).imI = -1 ∨ (u : ℍ[ℝ]).imI = 0 ∨
        (u : ℍ[ℝ]).imI = 1 / 2 ∨ (u : ℍ[ℝ]).imI = -1 / 2 := by
      rcases him_neg with h | h | h | h | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    have hk_tet : Quaternion.unitK ∈ Quaternion.binaryTetrahedralSubgroup := by
      rw [← waldronT_eq_binaryTetrahedralSubgroup]
      have hj_tet : Quaternion.unitJ ∈ waldronT :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hi_w : Quaternion.unitI ∈ waldronT :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have hij : Quaternion.unitI * Quaternion.unitJ = Quaternion.unitK := by ext <;> simp
      exact hij ▸ mul_mem hi_w hj_tet
    have himk_neg := htet_re (u * Quaternion.unitK) (mul_mem hu hk_tet)
    simp only [Submonoid.coe_mul, Quaternion.coe_unitK, Quaternion.re_mul,
      mul_zero, mul_one, zero_sub, sub_zero] at himk_neg
    have himk_vals : (u : ℍ[ℝ]).imK = 1 ∨ (u : ℍ[ℝ]).imK = -1 ∨ (u : ℍ[ℝ]).imK = 0 ∨
        (u : ℍ[ℝ]).imK = 1 / 2 ∨ (u : ℍ[ℝ]).imK = -1 / 2 := by
      rcases himk_neg with h | h | h | h | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    have hval_hhih : ((hurwitzGen * Quaternion.unitI * hurwitzGen : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        ⟨-1 / 2, 1 / 2, -1 / 2, -1 / 2⟩ := by
      rw [Submonoid.coe_mul, Submonoid.coe_mul]
      ext <;> simp only [coe_hurwitzGen, Quaternion.coe_unitI, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> norm_num
    have hmk_eq {v : unitary ℍ[ℝ]}
        (h : (u : ℍ[ℝ]).re = (v : ℍ[ℝ]).re ∧ (u : ℍ[ℝ]).imI = (v : ℍ[ℝ]).imI ∧
          (u : ℍ[ℝ]).imJ = (v : ℍ[ℝ]).imJ ∧ (u : ℍ[ℝ]).imK = (v : ℍ[ℝ]).imK) : u = v := by
      apply Subtype.ext; ext <;> [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
    simp only [l12List, List.mem_cons, List.not_mem_nil, or_false]
    rcases hre_vals with hr | hr | hr | hr | hr <;>
      rcases him_vals with hi | hi | hi | hi | hi <;>
      rcases himk_vals with hk | hk | hk | hk | hk <;>
      try (exfalso; rw [hr, hi, hk] at hns; norm_num at hns; done)
    · left; exact hmk_eq (by simp [hr, hi, hjk, hk])
    · right; left; exact hmk_eq (by simp [Unitary.coe_neg, hr, hi, hjk, hk])
    · right; right; left; exact hmk_eq (by simp [hr, hi, hjk, hk])
    · right; right; right; left; exact hmk_eq (by simp [Unitary.coe_neg, hr, hi, hjk, hk])
    · right; right; right; right; left; exact hmk_eq (by simp [coe_hurwitzGen, hr, hi, hjk, hk])
    · right; right; right; right; right; right; right; right; right; right; right
      exact hmk_eq (by
        rw [Unitary.coe_neg, ← Unitary.star_eq_inv, Unitary.coe_star, hval_hhih]
        simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
          Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
          hr, hi, hjk, hk]; norm_num)
    · right; right; right; right; right; right; right; right; right; left
      exact hmk_eq (by
        rw [Unitary.coe_neg, hval_hhih]
        simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
          hr, hi, hjk, hk]; norm_num)
    · right; right; right; right; right; right; left
      exact hmk_eq (by
        rw [← Unitary.star_eq_inv, Unitary.coe_star]
        simp only [coe_hurwitzGen, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star, hr, hi, hjk, hk]; norm_num)
    · right; right; right; right; right; right; right; left
      exact hmk_eq (by
        rw [Unitary.coe_neg, ← Unitary.star_eq_inv, Unitary.coe_star]
        simp only [coe_hurwitzGen, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
          Quaternion.imK_neg, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star, hr, hi, hjk, hk]; norm_num)
    · right; right; right; right; right; right; right; right; left
      exact hmk_eq (by rw [hval_hhih]; simp [hr, hi, hjk, hk])
    · right; right; right; right; right; right; right; right; right; right; left
      exact hmk_eq (by
        rw [← Unitary.star_eq_inv, Unitary.coe_star, hval_hhih]
        simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star, hr, hi, hjk, hk]; norm_num)
    · right; right; right; right; right; left
      exact hmk_eq (by
        simp only [Unitary.coe_neg, coe_hurwitzGen, Quaternion.re_neg, Quaternion.imI_neg,
          Quaternion.imJ_neg, Quaternion.imK_neg, hr, hi, hjk, hk]; norm_num)
  refine le_antisymm ?_ ?_
  · intro x hx
    induction hx with
    | of hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, by simp [l12List], rfl⟩
      · exact ⟨Quaternion.unitI, by simp [l12List], rfl⟩
      · exact ⟨hurwitzGen, by simp [l12List], rfl⟩
    | op _ _ iha ihb =>
      rcases iha with ⟨a, ha, rfl⟩
      rcases ihb with ⟨b, hb, rfl⟩
      refine ⟨a * b⁻¹ * a, hcomplete _
        (mul_mem (mul_mem (hmem_tet a ha) (inv_mem (hmem_tet b hb))) (hmem_tet a ha)) ?_, ?_⟩
      · have hajk := l12List_imJ_eq_imK a ha
        have hbjk := l12List_imJ_eq_imK b hb
        simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
          Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hajk, hbjk]
        ring
      · change ((a * b⁻¹ * a : unitary ℍ[ℝ]) : ℍ[ℝ]) = reflOp (a : ℍ[ℝ]) (b : ℍ[ℝ])
        rw [reflOp_unitary a b, Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
          Unitary.coe_star]
  · rintro _ ⟨u, hu, rfl⟩
    have h1 : (1 : ℍ[ℝ]) ∈ reflSysL12T := reflSystemClosure.of (Or.inl rfl)
    have hi : (Quaternion.unitI : ℍ[ℝ]) ∈ reflSysL12T :=
      reflSystemClosure.of (Or.inr (Or.inl rfl))
    have hh : (hurwitzGen : ℍ[ℝ]) ∈ reflSysL12T :=
      reflSystemClosure.of (Or.inr (Or.inr rfl))
    have hni : -(Quaternion.unitI : ℍ[ℝ]) ∈ reflSysL12T := by
      have : reflOp 1 (Quaternion.unitI : ℍ[ℝ]) = -(Quaternion.unitI : ℍ[ℝ]) := by
        simpa using reflOp_unitary 1 Quaternion.unitI
      exact this ▸ reflSystemClosure.op h1 hi
    have hm1 : (-1 : ℍ[ℝ]) ∈ reflSysL12T := by
      have : reflOp (Quaternion.unitI : ℍ[ℝ]) 1 = -1 := by
        have h := reflOp_unitary Quaternion.unitI 1
        simp only [OneMemClass.coe_one, star_one, mul_one] at h
        rw [h]; ext <;> simp
      exact this ▸ reflSystemClosure.op hi h1
    have hhinv : ((hurwitzGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈ reflSysL12T := by
      have : reflOp 1 (hurwitzGen : ℍ[ℝ]) = ((hurwitzGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
        have h := reflOp_unitary 1 hurwitzGen
        simp only [OneMemClass.coe_one, one_mul, mul_one] at h
        rw [h, ← Unitary.star_eq_inv, Unitary.coe_star]
      exact this ▸ reflSystemClosure.op h1 hh
    have hnhinv : -((hurwitzGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈ reflSysL12T := by
      have : reflOp (hurwitzGen : ℍ[ℝ]) 1 = -((hurwitzGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
        have h0 := reflOp_unitary hurwitzGen 1
        simp only [OneMemClass.coe_one, star_one, mul_one] at h0
        rw [h0, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> simp only [coe_hurwitzGen, Quaternion.re_mul, Quaternion.imI_mul,
          Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg,
          Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star] <;> norm_num
      exact this ▸ reflSystemClosure.op hh h1
    have hnh : -(hurwitzGen : ℍ[ℝ]) ∈ reflSysL12T := by
      have : reflOp 1 (-((hurwitzGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ])) = -(hurwitzGen : ℍ[ℝ]) := by
        have h := reflOp_unitary 1 (-hurwitzGen⁻¹)
        simp only [OneMemClass.coe_one, Unitary.coe_neg, one_mul, mul_one, star_neg,
          ← Unitary.star_eq_inv, Unitary.coe_star, star_star] at h
        exact h
      exact this ▸ reflSystemClosure.op h1 hnhinv
    have hhih : ((hurwitzGen * Quaternion.unitI * hurwitzGen : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈
        reflSysL12T := by
      have : reflOp (hurwitzGen : ℍ[ℝ]) (-(Quaternion.unitI : ℍ[ℝ])) =
          ((hurwitzGen * Quaternion.unitI * hurwitzGen : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
        have h := reflOp_unitary hurwitzGen (-Quaternion.unitI)
        simp only [Unitary.coe_neg, star_neg] at h
        rw [h, Submonoid.coe_mul, Submonoid.coe_mul]
        have hsi : -star (Quaternion.unitI : ℍ[ℝ]) = (Quaternion.unitI : ℍ[ℝ]) := by ext <;> simp
        rw [hsi]
      exact this ▸ reflSystemClosure.op hh hni
    have hnhih : -((hurwitzGen * Quaternion.unitI * hurwitzGen : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈
        reflSysL12T := by
      have : reflOp (hurwitzGen : ℍ[ℝ]) (Quaternion.unitI : ℍ[ℝ]) =
          -((hurwitzGen * Quaternion.unitI * hurwitzGen : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
        rw [reflOp_unitary hurwitzGen Quaternion.unitI, Submonoid.coe_mul, Submonoid.coe_mul]
        have hsi : star (Quaternion.unitI : ℍ[ℝ]) = -(Quaternion.unitI : ℍ[ℝ]) := by ext <;> simp
        rw [hsi, mul_neg, neg_mul]
      exact this ▸ reflSystemClosure.op hh hi
    have hhihinv : (((hurwitzGen * Quaternion.unitI * hurwitzGen)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈
        reflSysL12T := by
      have : reflOp 1 ((hurwitzGen * Quaternion.unitI * hurwitzGen : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          (((hurwitzGen * Quaternion.unitI * hurwitzGen)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
        have h := reflOp_unitary 1 (hurwitzGen * Quaternion.unitI * hurwitzGen)
        simp only [OneMemClass.coe_one, one_mul, mul_one] at h
        rw [h, ← Unitary.star_eq_inv, Unitary.coe_star]
      exact this ▸ reflSystemClosure.op h1 hhih
    have hnhihinv : -(((hurwitzGen * Quaternion.unitI * hurwitzGen)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈
        reflSysL12T := by
      have : reflOp 1 (-((hurwitzGen * Quaternion.unitI * hurwitzGen : unitary ℍ[ℝ]) : ℍ[ℝ])) =
          -(((hurwitzGen * Quaternion.unitI * hurwitzGen)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
        have h := reflOp_unitary 1 (-(hurwitzGen * Quaternion.unitI * hurwitzGen))
        simp only [OneMemClass.coe_one, Unitary.coe_neg, one_mul, mul_one, star_neg] at h
        rw [h, ← Unitary.star_eq_inv, Unitary.coe_star]
      exact this ▸ reflSystemClosure.op h1 hnhih
    simp only [Set.mem_ofPred_eq, l12List, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact hm1
    · exact hi
    · exact hni
    · exact hh
    · exact hnh
    · exact hhinv
    · exact hnhinv
    · exact hhih
    · exact hnhih
    · exact hhihinv
    · exact hnhihinv

/-- The reflection system $L_{12}^{\mathcal{T}}$ has cardinality $12$. -/
theorem natCard_reflSysL12T : Nat.card reflSysL12T = 12 := by
  classical
  have heq : {u : unitary ℍ[ℝ] | u ∈ l12List} = (l12List.toFinset : Set (unitary ℍ[ℝ])) := by
    ext u; simp
  rw [reflSysL12T_eq_image, heq, Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup l12List_nodup]
  rfl

private lemma imJ_eq_imK_of_mem_reflSysL12T {x : ℍ[ℝ]}
    (hx : x ∈ reflSysL12T) : x.imJ = x.imK := by
  rw [reflSysL12T_eq_image] at hx
  rcases hx with ⟨u, hu, rfl⟩
  exact l12List_imJ_eq_imK u hu

private lemma neg_mem_reflSysL12T {x : ℍ[ℝ]} (hx : x ∈ reflSysL12T) :
    -x ∈ reflSysL12T := by
  rw [reflSysL12T_eq_image] at hx ⊢
  rcases hx with ⟨u, hu, rfl⟩
  refine ⟨-u, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, l12List, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private lemma jkDiag_mul_eq_mul_star_of_imJ_eq_imK {b : ℍ[ℝ]} (hjk : b.imJ = b.imK) :
    (jkDiag : ℍ[ℝ]) * b = star b * (jkDiag : ℍ[ℝ]) := by
  ext <;> simp only [coe_jkDiag, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, hjk] <;> ring

private lemma mul_jkDiag_eq_jkDiag_mul_star_of_imJ_eq_imK {b : ℍ[ℝ]} (hjk : b.imJ = b.imK) :
    b * (jkDiag : ℍ[ℝ]) = (jkDiag : ℍ[ℝ]) * star b := by
  ext <;> simp only [coe_jkDiag, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, hjk] <;> ring

private lemma jkDiag_mul_self : (jkDiag : ℍ[ℝ]) * (jkDiag : ℍ[ℝ]) = -1 := by
  ext <;> simp only [coe_jkDiag, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one]
  · ring_nf; rw [sq_sqrt2]; ring
  · ring
  · ring
  · ring

/-- $L_{14}^{\mathcal{O}} = L_{12}^{\mathcal{T}} \cup \{(j-k)/\sqrt{2}, (k-j)/\sqrt{2}\}$
(Example `sysimpconjex`). -/
theorem reflSysL14O_eq :
    reflSysL14O = reflSysL12T ∪ {(jkDiag : ℍ[ℝ]), -(jkDiag : ℍ[ℝ])} := by
  have hunit12 : ∀ y ∈ reflSysL12T, y ∈ unitary ℍ[ℝ] :=
    (isReflectionSystem_reflSystemClosure (S := {1, (Quaternion.unitI : ℍ[ℝ]),
      (hurwitzGen : ℍ[ℝ])}) (by
      rintro y (rfl | rfl | rfl)
      · exact one_mem _
      · exact Quaternion.unitI.2
      · exact hurwitzGen.2)).1
  have hjk_star : star (jkDiag : ℍ[ℝ]) = -(jkDiag : ℍ[ℝ]) := by
    ext <;> simp [coe_jkDiag]
  have hjk_sq := jkDiag_mul_self
  refine le_antisymm ?_ ?_
  · intro x hx
    induction hx with
    | of hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl (reflSystemClosure.of (Or.inl rfl))
      · exact Or.inl (reflSystemClosure.of (Or.inr (Or.inl rfl)))
      · exact Or.inl (reflSystemClosure.of (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl rfl)
    | @op a b _ _ iha ihb =>
      rcases iha with ha12 | rfl | rfl <;> rcases ihb with hb12 | rfl | rfl
      · exact Or.inl (reflSystemClosure.op ha12 hb12)
      · right; right
        have hjk := imJ_eq_imK_of_mem_reflSysL12T ha12
        have hunit := hunit12 a ha12
        rw [Set.mem_singleton_iff, reflOp_unitary ⟨a, hunit⟩ jkDiag]
        change a * star (jkDiag : ℍ[ℝ]) * a = -(jkDiag : ℍ[ℝ])
        rw [hjk_star, mul_neg, mul_jkDiag_eq_jkDiag_mul_star_of_imJ_eq_imK hjk,
          neg_mul, mul_assoc, hunit.1, mul_one]
      · right; left
        have hjk := imJ_eq_imK_of_mem_reflSysL12T ha12
        have hunit := hunit12 a ha12
        have h := reflOp_unitary ⟨a, hunit⟩ (-jkDiag)
        simp only [Unitary.coe_neg, star_neg, hjk_star, neg_neg] at h
        rw [h, mul_jkDiag_eq_jkDiag_mul_star_of_imJ_eq_imK hjk, mul_assoc, hunit.1, mul_one]
      · left
        have hunit := hunit12 b hb12
        have heq : reflOp (jkDiag : ℍ[ℝ]) b = -b := by
          rw [reflOp_unitary jkDiag ⟨b, hunit⟩]
          change (jkDiag : ℍ[ℝ]) * star b * (jkDiag : ℍ[ℝ]) = -b
          rw [mul_assoc, ← jkDiag_mul_eq_mul_star_of_imJ_eq_imK
            (imJ_eq_imK_of_mem_reflSysL12T hb12), ← mul_assoc, hjk_sq, neg_one_mul]
        rw [heq]; exact neg_mem_reflSysL12T hb12
      · right; left
        rw [reflOp_unitary jkDiag jkDiag, hjk_star, mul_neg, hjk_sq, neg_neg, one_mul]
      · right; right
        rw [Set.mem_singleton_iff]
        have h := reflOp_unitary jkDiag (-jkDiag)
        simp only [Unitary.coe_neg, star_neg, hjk_star, neg_neg] at h
        rw [h, hjk_sq, neg_one_mul]
      · left
        have hunit := hunit12 b hb12
        have heq : reflOp (-(jkDiag : ℍ[ℝ])) b = -b := by
          have h := reflOp_unitary (-jkDiag) ⟨b, hunit⟩
          simp only [Unitary.coe_neg, neg_mul, mul_neg, neg_neg] at h
          rw [h, mul_assoc,
            ← jkDiag_mul_eq_mul_star_of_imJ_eq_imK (imJ_eq_imK_of_mem_reflSysL12T hb12),
            ← mul_assoc, hjk_sq, neg_one_mul]
        rw [heq]; exact neg_mem_reflSysL12T hb12
      · right; left
        have h := reflOp_unitary (-jkDiag) jkDiag
        simp only [Unitary.coe_neg, hjk_star, neg_mul, mul_neg, neg_neg, hjk_sq, one_mul] at h
        exact h
      · right; right
        rw [Set.mem_singleton_iff]
        have h := reflOp_unitary (-jkDiag) (-jkDiag)
        simp only [Unitary.coe_neg, star_neg, hjk_star, neg_neg, neg_mul, mul_neg,
          hjk_sq, one_mul] at h
        exact h
  · intro x hx
    rcases hx with hx | rfl | hneg
    · have hsub : reflSysL12T ⊆ reflSysL14O := by
        intro y hy
        induction hy with
        | of hy =>
          rcases hy with rfl | rfl | rfl
          · exact reflSystemClosure.of (Or.inl rfl)
          · exact reflSystemClosure.of (Or.inr (Or.inl rfl))
          · exact reflSystemClosure.of (Or.inr (Or.inr (Or.inl rfl)))
        | op _ _ iha ihb => exact reflSystemClosure.op iha ihb
      exact hsub hx
    · exact reflSystemClosure.of (Or.inr (Or.inr (Or.inr rfl)))
    · rw [Set.mem_singleton_iff] at hneg; subst hneg
      have h1 : (1 : ℍ[ℝ]) ∈ reflSysL14O := reflSystemClosure.of (Or.inl rfl)
      have hjk : (jkDiag : ℍ[ℝ]) ∈ reflSysL14O :=
        reflSystemClosure.of (Or.inr (Or.inr (Or.inr rfl)))
      have : reflOp 1 (jkDiag : ℍ[ℝ]) = -(jkDiag : ℍ[ℝ]) := by
        have h := reflOp_unitary 1 jkDiag
        simp only [OneMemClass.coe_one, one_mul, mul_one, hjk_star] at h
        exact h
      exact this ▸ reflSystemClosure.op h1 hjk

/-- The reflection system $L_{14}^{\mathcal{O}}$ has cardinality $14$. -/
theorem natCard_reflSysL14O : Nat.card reflSysL14O = 14 := by
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hjk_not : (jkDiag : ℍ[ℝ]) ∉ reflSysL12T := fun h ↦ by
    have hjk := imJ_eq_imK_of_mem_reflSysL12T h
    simp [coe_jkDiag] at hjk; linarith
  have hnjk_not : -(jkDiag : ℍ[ℝ]) ∉ reflSysL12T := fun h ↦ by
    have := neg_mem_reflSysL12T h; rw [neg_neg] at this; exact hjk_not this
  have hne : (jkDiag : ℍ[ℝ]) ≠ -(jkDiag : ℍ[ℝ]) := fun h ↦ by
    have := congrArg QuaternionAlgebra.imJ h; simp [coe_jkDiag] at this; linarith
  have hfin : reflSysL12T.Finite := by
    classical
    have heq : {u : unitary ℍ[ℝ] | u ∈ l12List} = (l12List.toFinset : Set (unitary ℍ[ℝ])) := by
      ext u; simp
    rw [reflSysL12T_eq_image, heq]; exact Set.toFinite _
  rw [reflSysL14O_eq, Nat.card_coe_set_eq, Set.ncard_union_eq (by
      rw [Set.disjoint_iff]
      rintro x ⟨hx1, rfl | rfl⟩
      · exact hjk_not hx1
      · exact hnjk_not hx1) hfin (Set.toFinite _),
    ← Nat.card_coe_set_eq, natCard_reflSysL12T,
    Set.ncard_pair hne]

/-- Change-of-basis matrix
$U = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & (j-k)/\sqrt{2} \\ (j-k)/\sqrt{2} & 1 \end{pmatrix}$
from Example `sysimpconjex`. -/
noncomputable def jkConjMat : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  (Real.sqrt 2)⁻¹ • mat2 1 (jkDiag : ℍ[ℝ]) (jkDiag : ℍ[ℝ]) 1

private lemma jkConjMat_conjTranspose :
    jkConjMatᴴ = (Real.sqrt 2)⁻¹ • mat2 1 (-(jkDiag : ℍ[ℝ])) (-(jkDiag : ℍ[ℝ])) 1 := by
  rw [jkConjMat, mat2_smul, mat2_conjTranspose, mat2_smul]
  refine mat2_eq_iff.mpr ⟨by ext <;> simp, ?_, ?_, by ext <;> simp⟩ <;>
    (ext <;> simp [coe_jkDiag])

private lemma inv_sqrt2_mul_self : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `jkConjMat` is a unitary quaternionic matrix. -/
theorem jkConjMat_mem_unitary :
    jkConjMat ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hjk_sq := jkDiag_mul_self
  have h1 : jkConjMatᴴ * jkConjMat = 1 := by
    rw [jkConjMat_conjTranspose, jkConjMat, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, inv_sqrt2_mul_self, mat2_mul, mat2_smul, mat2_one]
    refine mat2_eq_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · simp only [one_mul, neg_mul, hjk_sq, neg_neg]; ext <;> simp; norm_num
    · ext <;> simp
    · ext <;> simp
    · simp only [mul_one, neg_mul, hjk_sq, neg_neg]; ext <;> simp; norm_num
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Unitary matrix `jkConjMat` packaged as a unit in $\mathrm{GL}_2(\mathbb{H})$. -/
noncomputable def jkConjUnit : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  unitOfUnitary jkConjMat jkConjMat_mem_unitary

/-- Conjugating $M_{(j-k)/\sqrt{2}}$ by $U$ yields $D_{-1}$ (Example `sysimpconjex`). -/
theorem jkConjUnit_conj_swapRefl_jkDiag :
    jkConjUnit⁻¹ * swapRefl jkDiag * jkConjUnit = diagRefl (-1) := by
  apply Units.ext
  have hjk_star : star (jkDiag : ℍ[ℝ]) = -(jkDiag : ℍ[ℝ]) := by ext <;> simp [coe_jkDiag]
  have hjk_sq := jkDiag_mul_self
  have hinv : jkConjUnit⁻¹.1 = jkConjMatᴴ := unitary_inv_val jkConjMat_mem_unitary
  rw [Units.val_mul, Units.val_mul, hinv, val_swapRefl, val_diagRefl, jkConjUnit,
    val_unitOfUnitary, jkConjMat_conjTranspose, jkConjMat,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt2_mul_self,
    mat2_mul, mat2_mul, mat2_smul]
  refine mat2_eq_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [hjk_star, mul_zero, zero_add, add_zero, one_mul, mul_one,
      neg_mul, mul_neg, neg_neg, hjk_sq, Unitary.coe_neg, OneMemClass.coe_one]
    ext <;> simp; norm_num
  · simp only [hjk_star, mul_zero, zero_add, add_zero, one_mul, mul_one,
      neg_mul, mul_neg, neg_neg, hjk_sq, neg_add_cancel, smul_zero]
  · simp only [hjk_star, mul_zero, zero_add, add_zero, one_mul, mul_one,
      neg_mul, mul_neg, neg_neg, hjk_sq]
    rw [neg_add_cancel, smul_zero]
  · simp only [hjk_star, mul_zero, zero_add, add_zero, one_mul, mul_one,
      neg_mul, mul_neg, neg_neg, hjk_sq]
    ext <;> simp; norm_num

/-- Conjugating $M_b$ by $U$ fixes $M_b$ for every $b \in L_{12}^{\mathcal{T}}$
(Example `sysimpconjex`). -/
theorem jkConjUnit_conj_swapRefl_of_mem_reflSysL12T (b : unitary ℍ[ℝ])
    (hb : (b : ℍ[ℝ]) ∈ reflSysL12T) :
    jkConjUnit⁻¹ * swapRefl b * jkConjUnit = swapRefl b := by
  apply Units.ext
  have hjk := imJ_eq_imK_of_mem_reflSysL12T hb
  have hcomm1 := jkDiag_mul_eq_mul_star_of_imJ_eq_imK hjk
  have hcomm3 : (jkDiag : ℍ[ℝ]) * star (b : ℍ[ℝ]) = (b : ℍ[ℝ]) * (jkDiag : ℍ[ℝ]) := by
    have hs : (star (b : ℍ[ℝ])).imJ = (star (b : ℍ[ℝ])).imK := by simp [hjk]
    simpa only [star_star] using jkDiag_mul_eq_mul_star_of_imJ_eq_imK hs
  have hcomm4 : star (b : ℍ[ℝ]) * (jkDiag : ℍ[ℝ]) = (jkDiag : ℍ[ℝ]) * (b : ℍ[ℝ]) := hcomm1.symm
  have hjk_sq := jkDiag_mul_self
  have hinv : jkConjUnit⁻¹.1 = jkConjMatᴴ := unitary_inv_val jkConjMat_mem_unitary
  rw [Units.val_mul, Units.val_mul, hinv, val_swapRefl, jkConjUnit,
    val_unitOfUnitary, jkConjMat_conjTranspose, jkConjMat,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt2_mul_self,
    mat2_mul, mat2_mul, mat2_smul]
  refine mat2_eq_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [one_mul, mul_one, mul_zero, add_zero, zero_add, neg_mul]
    rw [hcomm3, neg_add_cancel, smul_zero]
  · simp only [one_mul, mul_one, mul_zero, add_zero, zero_add, neg_mul]
    rw [hcomm3, mul_assoc, hjk_sq, mul_neg_one, neg_neg]
    ext <;> simp <;> linarith
  · simp only [one_mul, mul_one, mul_zero, add_zero, zero_add, neg_mul]
    rw [← hcomm4, mul_assoc, hjk_sq, mul_neg_one, neg_neg]
    ext <;> simp <;> linarith
  · simp only [one_mul, mul_one, mul_zero, add_zero, zero_add, neg_mul]
    rw [hcomm4, add_neg_cancel, smul_zero]

private lemma swapRefl_mem_imprimitiveReflGroup {L H : Set (unitary ℍ[ℝ])} {b : unitary ℍ[ℝ]}
    (hb : b ∈ L) : swapRefl b ∈ imprimitiveReflGroup L H := by
  rw [imprimitiveReflGroup_def]
  exact Subgroup.subset_closure (Or.inl ⟨b, hb, rfl⟩)

private lemma diagRefl_mem_imprimitiveReflGroup {L H : Set (unitary ℍ[ℝ])} {h : unitary ℍ[ℝ]}
    (hh : h ∈ H) : diagRefl h ∈ imprimitiveReflGroup L H := by
  rw [imprimitiveReflGroup_def]
  exact Subgroup.subset_closure (Or.inr ⟨h, hh, rfl⟩)

/-- Explicit subgroup conjugacy $U^{-1} G_{\mathcal{O}}(L_{14}^{\mathcal{O}}, 1) U =
G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, C_2)$ (Example `sysimpconjex`). -/
theorem conj_grpO_L14_1_eq_grpT_L12_C2 :
    grpO_L14_1.map (MulAut.conj jkConjUnit⁻¹).toMonoidHom = grpT_L12_C2 := by
  have h1 : (1 : ℍ[ℝ]) ∈ reflSysL12T := reflSystemClosure.of (Or.inl rfl)
  have hi : (Quaternion.unitI : ℍ[ℝ]) ∈ reflSysL12T :=
    reflSystemClosure.of (Or.inr (Or.inl rfl))
  have hh : (hurwitzGen : ℍ[ℝ]) ∈ reflSysL12T :=
    reflSystemClosure.of (Or.inr (Or.inr rfl))
  have hconj (g : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
      (MulAut.conj jkConjUnit⁻¹) g = jkConjUnit⁻¹ * g * jkConjUnit := by
    simp
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap, grpO_L14_1_def, imprimitiveReflGroup_def, Subgroup.closure_le]
    rintro g (⟨b, hb, rfl⟩ | ⟨_, hh', _⟩)
    · change (MulAut.conj jkConjUnit⁻¹).toMonoidHom (swapRefl b) ∈ grpT_L12_C2
      rw [MulEquiv.coe_toMonoidHom, hconj, grpT_L12_C2_def]
      rcases hb with rfl | rfl | rfl | rfl
      · rw [jkConjUnit_conj_swapRefl_of_mem_reflSysL12T 1 h1]
        exact swapRefl_mem_imprimitiveReflGroup (by simp)
      · rw [jkConjUnit_conj_swapRefl_of_mem_reflSysL12T Quaternion.unitI hi]
        exact swapRefl_mem_imprimitiveReflGroup (by simp)
      · rw [jkConjUnit_conj_swapRefl_of_mem_reflSysL12T hurwitzGen hh]
        exact swapRefl_mem_imprimitiveReflGroup (by simp)
      · rw [jkConjUnit_conj_swapRefl_jkDiag]
        exact diagRefl_mem_imprimitiveReflGroup (by simp)
    · exact False.elim hh'
  · rw [grpT_L12_C2_def, imprimitiveReflGroup_def, Subgroup.closure_le]
    rintro g (⟨b, hb, rfl⟩ | ⟨h, hh', rfl⟩)
    · rcases hb with rfl | rfl | rfl
      · refine ⟨swapRefl 1,
          by rw [grpO_L14_1_def]; exact swapRefl_mem_imprimitiveReflGroup (by simp), ?_⟩
        rw [MulEquiv.coe_toMonoidHom, hconj,
          jkConjUnit_conj_swapRefl_of_mem_reflSysL12T 1 h1]
      · refine ⟨swapRefl Quaternion.unitI,
          by rw [grpO_L14_1_def]; exact swapRefl_mem_imprimitiveReflGroup (by simp), ?_⟩
        rw [MulEquiv.coe_toMonoidHom, hconj,
          jkConjUnit_conj_swapRefl_of_mem_reflSysL12T Quaternion.unitI hi]
      · refine ⟨swapRefl hurwitzGen,
          by rw [grpO_L14_1_def]; exact swapRefl_mem_imprimitiveReflGroup (by simp), ?_⟩
        rw [MulEquiv.coe_toMonoidHom, hconj,
          jkConjUnit_conj_swapRefl_of_mem_reflSysL12T hurwitzGen hh]
    · simp only [Set.mem_singleton_iff] at hh'; subst hh'
      refine ⟨swapRefl jkDiag,
        by rw [grpO_L14_1_def]; exact swapRefl_mem_imprimitiveReflGroup (by simp), ?_⟩
      rw [MulEquiv.coe_toMonoidHom, hconj, jkConjUnit_conj_swapRefl_jkDiag]

/-- $G_{\mathcal{O}}(L_{14}^{\mathcal{O}}, 1) \cong_{\mathbb{H}}
G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, C_2)$ (Example `sysimpconjex`). -/
theorem areConjugate_grpO_L14_1_grpT_L12_C2 :
    AreConjugate ℍ[ℝ] grpO_L14_1 grpT_L12_C2 :=
  ⟨jkConjUnit⁻¹, conj_grpO_L14_1_eq_grpT_L12_C2⟩

end ConjugacyExample

end Papers.arxiv_2601_17075
end
