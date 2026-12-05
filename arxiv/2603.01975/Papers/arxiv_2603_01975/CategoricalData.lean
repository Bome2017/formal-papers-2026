module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raquel Bosch-Romeu, Antonio Falcó,
   José-Antonio Rodríguez-Gallego, "Density-Matrix Spectral Embeddings for Categorical Data:
   Operator Structure and Stability", arXiv:2603.01975 (v1), https://arxiv.org/abs/2603.01975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin

/-!
# Categorical Data Representation and Density-Matrix Construction

This module formalizes Sections 2 and 3 of `arXiv:2603.01975v1` on blockwise one-hot categorical
survey spaces, labeled outer-product tensor encodings, class-conditional frequency aggregation,
entrywise square-root amplitude lifting, and the induced count-based density matrix `ρ_D`.

## Main declarations

- `surveyDim`: ambient dimension `d = ∑ i : Fin q, m i` of `q` categorical questions with modality
  counts `m : Fin q → ℕ`.
- `IsOneHotVec`, `surveyBlockSpace`, `surveyOutcomeSpace`, `IsConcatSurveyVec`,
  `surveyConcatSpace`: admissible one-hot block vectors, Cartesian product state space `𝒳_d`,
  and concatenated one-hot survey vectors `x ∈ {0, 1}^d` with `q` active entries (one per block).
- `labelSpace`, `tensorEncode`: one-hot label space `𝒴_k` and rank-one outer product `x ⊗ e_y`.
- `freqVector`, `freqMatrix`, `amplitudeMatrix`, `densityMatrix`, `datasetDensityMatrix`:
  class-conditional frequency vectors `f_y`, frequency matrix `F`, entrywise square-root lifting
  `X = √F`, and density matrix `ρ_D = X Xᵀ / tr(X Xᵀ)`.
- `densityMatrix_isSymm`, `densityMatrix_posSemidef`, `densityMatrix_trace`,
  `densityMatrix_isDensityMatrix`, `datasetDensityMatrix_isDensityMatrix`: density-matrix axioms
  for `ρ_D` (under `X ≠ 0` / positive total frequency so `tr(X Xᵀ) > 0`).
- `densityMatrix_rank_le`, `datasetDensityMatrix_rank_le`: intrinsic rank bound `rank(ρ_D) ≤ k`.

## Source correspondence

- `\label{sec:categorical_rep}` (`DMM_paper_v1.tex:257-350`): `surveyDim`, `IsOneHotVec`,
  `surveyBlockSpace`, `surveyOutcomeSpace`, `surveyConcat`, `IsConcatSurveyVec`,
  `surveyConcatSpace`, `labelSpace`, `tensorEncode`, `LabeledDataset`.
- `\label{sec:density_construction}` (`DMM_paper_v1.tex:355-415`):
  - `freqVector`, `freqMatrix`, `amplitudeMatrix`
  - `\label{def:density_matrix}` -> `densityMatrix`
  - `\label{prop:density_axioms}` -> `densityMatrix_isSymm`, `densityMatrix_posSemidef`,
    `densityMatrix_trace`, `densityMatrix_isDensityMatrix`
  - `\label{prop:rank_bound_mdpi}` -> `densityMatrix_rank_le`
-/

@[expose] public section

namespace Papers.arxiv_2603_01975

open scoped BigOperators Matrix

/-! ### Section 2: Categorical Survey Space and One-Hot Encodings -/

/-- Ambient one-hot dimension `d = ∑ i : Fin q, m i` for `q` categorical questions where question
`i` has `m i` mutually exclusive modalities. -/
def surveyDim {q : ℕ} (m : Fin q → ℕ) : ℕ :=
  ∑ i : Fin q, m i

/-- Unfolding lemma for `surveyDim`. -/
theorem surveyDim_def {q : ℕ} (m : Fin q → ℕ) :
    surveyDim m = ∑ i : Fin q, m i := rfl

/-- Canonical one-hot basis vector `e_c` in `ℝ^m` for modality `c : Fin m`. -/
def oneHot {m : ℕ} (c : Fin m) : Fin m → ℝ :=
  Pi.single c 1

/-- Unfolding lemma for `oneHot`. -/
theorem oneHot_def {m : ℕ} (c : Fin m) :
    oneHot c = Pi.single c 1 := rfl

/-- Entrywise evaluation of `oneHot c`. -/
@[simp, grind =]
theorem oneHot_apply {m : ℕ} (c j : Fin m) :
    oneHot c j = if j = c then 1 else 0 := by
  simp only [oneHot, Pi.single_apply]

/-- Each `oneHot c` takes values in `{0, 1}`. -/
theorem oneHot_mem_zero_one {m : ℕ} (c j : Fin m) :
    oneHot c j = 0 ∨ oneHot c j = 1 := by
  by_cases h : j = c <;> simp [h]

/-- Each `oneHot c` has unit `ℓ₁` sum `∑ j, oneHot c j = 1`. -/
theorem sum_oneHot {m : ℕ} (c : Fin m) :
    ∑ j : Fin m, oneHot c j = 1 := by
  simp [oneHot]

/-- Each `oneHot c` has squared Euclidean norm `∑ j, (oneHot c j) ^ 2 = 1`. -/
theorem sum_sq_oneHot {m : ℕ} (c : Fin m) :
    ∑ j : Fin m, oneHot c j ^ 2 = 1 := by
  simp [oneHot, Pi.single_apply]

/-- `oneHot` is injective on `Fin m`. -/
theorem oneHot_injective {m : ℕ} : Function.Injective (oneHot (m := m)) := by
  intro a b h
  have h1 := congrFun h a
  simp only [oneHot_apply, ↓reduceIte] at h1
  split_ifs at h1 with ha
  · exact ha
  · norm_num at h1

/-- Categorical state space `𝒳_{m_i}`: the set of canonical one-hot vectors `{e_1, ..., e_{m_i}}`
inside `ℝ^{m_i}`. -/
def surveyBlockSpace (m : ℕ) : Set (Fin m → ℝ) :=
  Set.range (oneHot (m := m))

/-- Unfolding lemma for `surveyBlockSpace`. -/
theorem surveyBlockSpace_def (m : ℕ) :
    surveyBlockSpace m = Set.range (oneHot (m := m)) := rfl

/-- Membership characterization for `surveyBlockSpace`. -/
@[simp, grind =]
theorem mem_surveyBlockSpace_iff {m : ℕ} (v : Fin m → ℝ) :
    v ∈ surveyBlockSpace m ↔ ∃ c : Fin m, v = oneHot c := by
  simp [surveyBlockSpace, eq_comm]

/-- Admissible single-block binary vector predicate: `v` has entries in `{0, 1}` summing to `1`
(equivalent to membership in `surveyBlockSpace m`). -/
def IsOneHotVec {m : ℕ} (v : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, v j = 0 ∨ v j = 1) ∧ ∑ j : Fin m, v j = 1

/-- Unfolding lemma for `IsOneHotVec`. -/
theorem isOneHotVec_def {m : ℕ} (v : Fin m → ℝ) :
    IsOneHotVec v ↔ (∀ j : Fin m, v j = 0 ∨ v j = 1) ∧ ∑ j : Fin m, v j = 1 := Iff.rfl

/-- Every `oneHot c` satisfies `IsOneHotVec`. -/
theorem isOneHotVec_oneHot {m : ℕ} (c : Fin m) : IsOneHotVec (oneHot c) :=
  ⟨oneHot_mem_zero_one c, sum_oneHot c⟩

/-- Equivalence between `{0, 1}`-vectors summing to `1` and `surveyBlockSpace m`. -/
theorem isOneHotVec_iff_mem_surveyBlockSpace {m : ℕ} (v : Fin m → ℝ) :
    IsOneHotVec v ↔ v ∈ surveyBlockSpace m := by
  refine ⟨fun ⟨h01, hsum⟩ ↦ ?_, fun hv ↦ ?_⟩
  · have hex : ∃ c : Fin m, v c ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hs : ∑ j : Fin m, v j = 0 := Finset.sum_eq_zero fun j _ ↦ hnone j
      linarith
    obtain ⟨c, hc⟩ := hex
    have hvc : v c = 1 := (h01 c).resolve_left hc
    refine ⟨c, funext fun j ↦ ?_⟩
    by_cases hjc : j = c
    · subst hjc; simp [hvc]
    · have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ v i := fun i _ ↦ by
        rcases h01 i with h | h <;> linarith
      have hsub : v j + v c ≤ ∑ i : Fin m, v i := by
        have hpair := Finset.add_sum_erase Finset.univ v (Finset.mem_univ c)
        have hjmem : j ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hjc, Finset.mem_univ j⟩
        have hle := Finset.single_le_sum (fun i hi ↦ hnonneg i (Finset.mem_of_mem_erase hi)) hjmem
        linarith
      have hvj0 : v j ≤ 0 := by linarith
      have hvj_eq0 : v j = 0 := le_antisymm hvj0 (hnonneg j (Finset.mem_univ j))
      simp [hjc, hvj_eq0]
  · obtain ⟨c, rfl⟩ := (mem_surveyBlockSpace_iff v).mp hv
    exact isOneHotVec_oneHot c

/-- Binary example: when `m = 2`, a vector belongs to `surveyBlockSpace 2` iff it is `oneHot 0`
or `oneHot 1`. -/
theorem mem_surveyBlockSpace_two_iff (v : Fin 2 → ℝ) :
    v ∈ surveyBlockSpace 2 ↔ v = oneHot 0 ∨ v = oneHot 1 := by
  rw [mem_surveyBlockSpace_iff]
  constructor
  · rintro ⟨c, rfl⟩
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Full Cartesian product survey outcome space `𝒳_d = 𝒳_{m_1} × ⋯ × 𝒳_{m_q}` represented as
block-indexed vectors `(i : Fin q) → (Fin (m i) → ℝ)`. -/
def surveyOutcomeSpace {q : ℕ} (m : Fin q → ℕ) : Set ((i : Fin q) → Fin (m i) → ℝ) :=
  {X | ∀ i : Fin q, X i ∈ surveyBlockSpace (m i)}

/-- Unfolding lemma for `surveyOutcomeSpace`. -/
theorem surveyOutcomeSpace_def {q : ℕ} (m : Fin q → ℕ) :
    surveyOutcomeSpace m = {X | ∀ i : Fin q, X i ∈ surveyBlockSpace (m i)} := rfl

/-- Membership characterization for `surveyOutcomeSpace`. -/
@[simp, grind =]
theorem mem_surveyOutcomeSpace_iff {q : ℕ} {m : Fin q → ℕ}
    (X : (i : Fin q) → Fin (m i) → ℝ) :
    X ∈ surveyOutcomeSpace m ↔ ∀ i : Fin q, X i ∈ surveyBlockSpace (m i) := Iff.rfl

/-- Canonical coordinate equivalence between sigma pairs `(i : Fin q) × Fin (m i)` and the
flattened index `Fin (surveyDim m)`. -/
def surveyIndexEquiv {q : ℕ} (m : Fin q → ℕ) :
    (Σ i : Fin q, Fin (m i)) ≃ Fin (surveyDim m) :=
  finSigmaFinEquiv

/-- Block offset `∑_{j < i} m j` of question `i` inside the concatenated survey vector. -/
def blockOffset {q : ℕ} (m : Fin q → ℕ) (i : Fin q) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), m j

/-- Block-concatenation map `x(ω) = (X_1(ω), ..., X_q(ω)) ∈ ℝ^{surveyDim m}`. -/
def surveyConcat {q : ℕ} (m : Fin q → ℕ)
    (X : (i : Fin q) → Fin (m i) → ℝ) : Fin (surveyDim m) → ℝ :=
  fun idx ↦
    let p := (surveyIndexEquiv m).symm idx
    X p.1 p.2

/-- Unfolding lemma for `surveyConcat`. -/
theorem surveyConcat_def {q : ℕ} (m : Fin q → ℕ)
    (X : (i : Fin q) → Fin (m i) → ℝ) :
    surveyConcat m X = fun idx ↦
      let p := (surveyIndexEquiv m).symm idx
      X p.1 p.2 := rfl

/-- Evaluation of `surveyConcat` at the image of block `i` and modality `j`. -/
@[simp, grind =]
theorem surveyConcat_apply_equiv {q : ℕ} (m : Fin q → ℕ)
    (X : (i : Fin q) → Fin (m i) → ℝ) (i : Fin q) (j : Fin (m i)) :
    surveyConcat m X (surveyIndexEquiv m ⟨i, j⟩) = X i j := by
  dsimp [surveyConcat]
  rw [Equiv.symm_apply_apply]

/-- Embedded one-hot survey space `𝒳_d ⊆ ℝ^d` as the image of `surveyOutcomeSpace m` under
block-concatenation `surveyConcat m`. -/
def surveyConcatSpace {q : ℕ} (m : Fin q → ℕ) : Set (Fin (surveyDim m) → ℝ) :=
  surveyConcat m '' surveyOutcomeSpace m

/-- Unfolding lemma for `surveyConcatSpace`. -/
theorem surveyConcatSpace_def {q : ℕ} (m : Fin q → ℕ) :
    surveyConcatSpace m = surveyConcat m '' surveyOutcomeSpace m := rfl

/-- Equivalent entrywise characterization of a blockwise one-hot concatenated vector `x ∈ ℝ^d`:
every entry belongs to `{0, 1}` and each question block sums to `1`. -/
def IsConcatSurveyVec {q : ℕ} (m : Fin q → ℕ) (x : Fin (surveyDim m) → ℝ) : Prop :=
  (∀ idx : Fin (surveyDim m), x idx = 0 ∨ x idx = 1) ∧
    ∀ i : Fin q, ∑ j : Fin (m i), x (surveyIndexEquiv m ⟨i, j⟩) = 1

/-- Unfolding lemma for `IsConcatSurveyVec`. -/
theorem isConcatSurveyVec_def {q : ℕ} (m : Fin q → ℕ) (x : Fin (surveyDim m) → ℝ) :
    IsConcatSurveyVec m x ↔
      (∀ idx : Fin (surveyDim m), x idx = 0 ∨ x idx = 1) ∧
        ∀ i : Fin q, ∑ j : Fin (m i), x (surveyIndexEquiv m ⟨i, j⟩) = 1 := Iff.rfl

/-- `x` lies in `surveyConcatSpace m` if and only if `IsConcatSurveyVec m x`. -/
theorem mem_surveyConcatSpace_iff {q : ℕ} {m : Fin q → ℕ} (x : Fin (surveyDim m) → ℝ) :
    x ∈ surveyConcatSpace m ↔ IsConcatSurveyVec m x := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨fun idx ↦ ?_, fun i ↦ ?_⟩
    · have h01 :=
        (isOneHotVec_iff_mem_surveyBlockSpace (X ((surveyIndexEquiv m).symm idx).1)).mpr (hX _)
      exact h01.1 _
    · simp_rw [surveyConcat_apply_equiv]
      exact ((isOneHotVec_iff_mem_surveyBlockSpace (X i)).mpr (hX i)).2
  · rintro ⟨h01, hblock⟩
    let X : (i : Fin q) → Fin (m i) → ℝ := fun i j ↦ x (surveyIndexEquiv m ⟨i, j⟩)
    refine ⟨X, fun i ↦ (isOneHotVec_iff_mem_surveyBlockSpace (X i)).mp ?_, ?_⟩
    · exact ⟨fun j ↦ h01 _, hblock i⟩
    · ext idx
      change X ((surveyIndexEquiv m).symm idx).1 ((surveyIndexEquiv m).symm idx).2 = x idx
      simp only [X]
      exact congrArg x ((surveyIndexEquiv m).apply_symm_apply idx)

/-- Concatenation of one-hot modality choices `c : (i : Fin q) → Fin (m i)`. -/
def surveyVecOfChoices {q : ℕ} (m : Fin q → ℕ)
    (c : (i : Fin q) → Fin (m i)) : Fin (surveyDim m) → ℝ :=
  surveyConcat m (fun i ↦ oneHot (c i))

/-- Every `surveyVecOfChoices m c` belongs to `surveyConcatSpace m`. -/
theorem surveyVecOfChoices_mem {q : ℕ} (m : Fin q → ℕ) (c : (i : Fin q) → Fin (m i)) :
    surveyVecOfChoices m c ∈ surveyConcatSpace m :=
  ⟨fun i ↦ oneHot (c i), fun i ↦ ⟨c i, rfl⟩, rfl⟩

/-- Every vector `x ∈ surveyConcatSpace m` has entries in `{0, 1}`. -/
theorem surveyConcatSpace_zero_one {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) (idx : Fin (surveyDim m)) :
    x idx = 0 ∨ x idx = 1 :=
  ((mem_surveyConcatSpace_iff x).mp hx).1 idx

/-- Every vector `x ∈ surveyConcatSpace m` has entries in `[0, 1]`. -/
theorem surveyConcatSpace_mem_Icc {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) (idx : Fin (surveyDim m)) :
    x idx ∈ Set.Icc (0 : ℝ) 1 := by
  rcases surveyConcatSpace_zero_one hx idx with h | h <;> simp [h]

/-- Total sum identity: any `x ∈ surveyConcatSpace m` has `∑ idx, x idx = q`. -/
theorem sum_surveyConcatSpace {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) :
    ∑ idx : Fin (surveyDim m), x idx = (q : ℝ) := by
  rw [← (surveyIndexEquiv m).sum_comp, Fintype.sum_sigma]
  have hblock := ((mem_surveyConcatSpace_iff x).mp hx).2
  simp_rw [hblock]
  simp

/-- Squared Euclidean norm identity: any `x ∈ surveyConcatSpace m` has `∑ idx, (x idx)^2 = q`. -/
theorem sum_sq_surveyConcatSpace {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) :
    ∑ idx : Fin (surveyDim m), (x idx) ^ 2 = (q : ℝ) := by
  have hsq : ∀ idx : Fin (surveyDim m), (x idx) ^ 2 = x idx := fun idx ↦ by
    rcases surveyConcatSpace_zero_one hx idx with h | h <;> simp [h]
  simp_rw [hsq]
  exact sum_surveyConcatSpace hx

/-- Squared Euclidean norm in `EuclideanSpace ℝ (Fin d)` of any `x ∈ surveyConcatSpace m`
equals `q`. -/
theorem norm_sq_surveyConcatSpace {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) :
    ‖WithLp.toLp 2 x‖ ^ 2 = (q : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact sum_sq_surveyConcatSpace hx

/-- Euclidean norm of any `x ∈ surveyConcatSpace m` equals `√q`. -/
theorem norm_surveyConcatSpace {q : ℕ} {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (q : ℝ) := by
  have hsq := norm_sq_surveyConcatSpace hx
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-! ### Section 2.1: Label Encoding and Outer-Product Tensor Representation -/

/-- One-hot label space `𝒴_k = {e_1, ..., e_k} ⊆ ℝ^k`. -/
def labelSpace (k : ℕ) : Set (Fin k → ℝ) :=
  surveyBlockSpace k

/-- Unfolding lemma for `labelSpace`. -/
theorem labelSpace_def (k : ℕ) :
    labelSpace k = surveyBlockSpace k := rfl

/-- Membership characterization for `labelSpace`. -/
@[simp, grind =]
theorem mem_labelSpace_iff {k : ℕ} (v : Fin k → ℝ) :
    v ∈ labelSpace k ↔ ∃ y : Fin k, v = oneHot y :=
  mem_surveyBlockSpace_iff v

/-- Outer-product tensor encoding `x ⊗ e_y := x e_yᵀ ∈ ℝ^{d × k}` (`Matrix.vecMulVec x (oneHot y)`),
having column `y` equal to `x` and all other columns zero. -/
def tensorEncode {d k : ℕ} (x : Fin d → ℝ) (y : Fin k) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.vecMulVec x (oneHot y)

/-- Unfolding lemma for `tensorEncode`. -/
theorem tensorEncode_def {d k : ℕ} (x : Fin d → ℝ) (y : Fin k) :
    tensorEncode x y = Matrix.vecMulVec x (oneHot y) := rfl

/-- Entrywise evaluation of `tensorEncode x y`. -/
@[simp, grind =]
theorem tensorEncode_apply {d k : ℕ} (x : Fin d → ℝ) (y : Fin k) (i : Fin d) (j : Fin k) :
    tensorEncode x y i j = if j = y then x i else 0 := by
  simp only [tensorEncode, Matrix.vecMulVec_apply, oneHot_apply]
  split_ifs <;> ring

/-- Column `y` of `tensorEncode x y` equals `x`, and all other columns vanish. -/
theorem tensorEncode_col {d k : ℕ} (x : Fin d → ℝ) (y j : Fin k) :
    (fun i ↦ tensorEncode x y i j) = if j = y then x else 0 := by
  ext i
  by_cases h : j = y <;> simp [h]

/-- The tensor state space `𝒳_d ⊗ 𝒴_k` of outer products of admissible survey vectors and
one-hot class labels. -/
def tensorStateSpace {q : ℕ} (m : Fin q → ℕ) (k : ℕ) :
    Set (Matrix (Fin (surveyDim m)) (Fin k) ℝ) :=
  {M | ∃ x ∈ surveyConcatSpace m, ∃ y : Fin k, M = tensorEncode x y}

/-- Membership characterization for `tensorStateSpace`. -/
@[simp, grind =]
theorem mem_tensorStateSpace_iff {q : ℕ} {m : Fin q → ℕ} {k : ℕ}
    (M : Matrix (Fin (surveyDim m)) (Fin k) ℝ) :
    M ∈ tensorStateSpace m k ↔ ∃ x ∈ surveyConcatSpace m, ∃ y : Fin k, M = tensorEncode x y :=
  Iff.rfl

/-- A finite labeled dataset `(x^(j), y^(j))_{j=1}^n` in ambient dimension `d` and `k` classes. -/
structure LabeledDataset (d k : ℕ) where
  /-- Number of training observations `n`. -/
  size : ℕ
  /-- Survey vectors `x^(j) ∈ ℝ^d`. -/
  features : Fin size → (Fin d → ℝ)
  /-- Class labels `y^(j) ∈ Fin k`. -/
  labels : Fin size → Fin k

/-- Survey-validity predicate: every observation in `D` belongs to the one-hot survey space
`surveyConcatSpace m`. -/
def LabeledDataset.ValidSurvey {q k : ℕ} (m : Fin q → ℕ)
    (D : LabeledDataset (surveyDim m) k) : Prop :=
  ∀ j : Fin D.size, D.features j ∈ surveyConcatSpace m

/-- Unfolding lemma for `LabeledDataset.ValidSurvey`. -/
theorem LabeledDataset.validSurvey_def {q k : ℕ} (m : Fin q → ℕ)
    (D : LabeledDataset (surveyDim m) k) :
    D.ValidSurvey m ↔ ∀ j : Fin D.size, D.features j ∈ surveyConcatSpace m := Iff.rfl

/-- Tensor representation of training sample `j` in `D`. -/
def LabeledDataset.tensorSample {d k : ℕ} (D : LabeledDataset d k) (j : Fin D.size) :
    Matrix (Fin d) (Fin k) ℝ :=
  tensorEncode (D.features j) (D.labels j)

/-- Sum of all outer-product tensors over the dataset `D`, whose columns are the class-conditional
frequency vectors `f_y`. -/
def LabeledDataset.tensorSum {d k : ℕ} (D : LabeledDataset d k) : Matrix (Fin d) (Fin k) ℝ :=
  ∑ j : Fin D.size, D.tensorSample j

/-! ### Section 3: Frequency Matrix, Amplitude Lifting, and Density Matrix -/

/-- Class-conditional frequency vector `f_y := ∑_{j : y^(j) = y} x^(j) ∈ ℝ^d` for class `y`. -/
def freqVector {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) : Fin d → ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ D.labels j = y), D.features j

/-- Unfolding lemma for `freqVector`. -/
theorem freqVector_def {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) :
    freqVector D y = ∑ j ∈ Finset.univ.filter (fun j ↦ D.labels j = y), D.features j := rfl

/-- Entrywise formula for `freqVector D y i`. -/
@[simp, grind =]
theorem freqVector_apply {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) (i : Fin d) :
    freqVector D y i =
      ∑ j : Fin D.size, if D.labels j = y then D.features j i else 0 := by
  simp only [freqVector, Finset.sum_apply, Finset.sum_filter]

/-- Frequency matrix `F := [f_1 | f_2 | ... | f_k] ∈ ℝ^{d × k}` whose `y`-th column is `f_y`. -/
def freqMatrix {d k : ℕ} (D : LabeledDataset d k) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i y ↦ freqVector D y i

/-- Unfolding lemma for `freqMatrix`. -/
theorem freqMatrix_def {d k : ℕ} (D : LabeledDataset d k) :
    freqMatrix D = Matrix.of fun i y ↦ freqVector D y i := rfl

/-- Entrywise evaluation of `freqMatrix D`. -/
@[simp, grind =]
theorem freqMatrix_apply {d k : ℕ} (D : LabeledDataset d k) (i : Fin d) (y : Fin k) :
    freqMatrix D i y = freqVector D y i := rfl

/-- Tensor-sum characterization: `freqMatrix D` equals `D.tensorSum = ∑ j, x^(j) ⊗ e_{y^(j)}`. -/
theorem freqMatrix_eq_tensorSum {d k : ℕ} (D : LabeledDataset d k) :
    freqMatrix D = D.tensorSum := by
  ext i y
  simp only [freqMatrix_apply, freqVector_apply, LabeledDataset.tensorSum,
    LabeledDataset.tensorSample, Matrix.sum_apply, tensorEncode_apply, eq_comm]

/-- For a valid survey dataset, all entries of `freqMatrix D` are nonnegative. -/
theorem freqMatrix_nonneg {q k : ℕ} {m : Fin q → ℕ} {D : LabeledDataset (surveyDim m) k}
    (hD : D.ValidSurvey m) (i : Fin (surveyDim m)) (y : Fin k) :
    0 ≤ freqMatrix D i y := by
  rw [freqMatrix_apply, freqVector_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact (surveyConcatSpace_mem_Icc (hD j) i).1
  · exact le_rfl

/-- Class count `n_y` of training observations with label `y`. -/
def classCount {d k : ℕ} (D : LabeledDataset d k) (y : Fin k) : ℕ :=
  (Finset.univ.filter (fun j : Fin D.size ↦ D.labels j = y)).card

/-- Total frequency mass in class `y` of a valid survey dataset equals `q * n_y`. -/
theorem sum_freqVector_eq {q k : ℕ} {m : Fin q → ℕ} {D : LabeledDataset (surveyDim m) k}
    (hD : D.ValidSurvey m) (y : Fin k) :
    ∑ i : Fin (surveyDim m), freqVector D y i = (q : ℝ) * (classCount D y : ℝ) := by
  classical
  simp_rw [freqVector_apply]
  rw [Finset.sum_comm]
  have hsum : ∀ j : Fin D.size,
      (∑ i : Fin (surveyDim m), if D.labels j = y then D.features j i else 0) =
        if D.labels j = y then (q : ℝ) else 0 := fun j ↦ by
    split_ifs with h
    · exact sum_surveyConcatSpace (hD j)
    · simp
  simp_rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, classCount]
  ring

/-- Entrywise square-root amplitude lifting `X := √F ∈ ℝ^{d × k}` defined for any matrix `F`. -/
noncomputable def amplitudeMatrix {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  F.map Real.sqrt

/-- Unfolding lemma for `amplitudeMatrix`. -/
theorem amplitudeMatrix_def {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) :
    amplitudeMatrix F = F.map Real.sqrt := rfl

/-- Entrywise evaluation of `amplitudeMatrix F`. -/
@[simp, grind =]
theorem amplitudeMatrix_apply {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (i : Fin d) (y : Fin k) :
    amplitudeMatrix F i y = Real.sqrt (F i y) := rfl

/-- Every entry of `amplitudeMatrix F` is nonnegative. -/
theorem amplitudeMatrix_nonneg {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (i : Fin d) (y : Fin k) :
    0 ≤ amplitudeMatrix F i y :=
  Real.sqrt_nonneg _

/-- Entrywise square identity `(amplitudeMatrix F i y) ^ 2 = F i y` when `0 ≤ F i y`. -/
theorem amplitudeMatrix_sq_eq {d k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : ∀ i y, 0 ≤ F i y) (i : Fin d) (y : Fin k) :
    amplitudeMatrix F i y ^ 2 = F i y :=
  Real.sq_sqrt (hF i y)

/-- Density matrix `ρ(X) := (X Xᵀ) / tr(X Xᵀ) ∈ ℝ^{d × d}` induced by amplitude matrix `X`.
For dataset `D`, apply to `X = amplitudeMatrix (freqMatrix D)`. -/
noncomputable def densityMatrix {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (X * Xᵀ).trace⁻¹ • (X * Xᵀ)

/-- Unfolding lemma for `densityMatrix`. -/
theorem densityMatrix_def {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    densityMatrix X = (X * Xᵀ).trace⁻¹ • (X * Xᵀ) := rfl

/-- Entrywise evaluation of `densityMatrix X`. -/
@[simp, grind =]
theorem densityMatrix_apply {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) (i j : Fin d) :
    densityMatrix X i j = (X * Xᵀ).trace⁻¹ * (X * Xᵀ) i j := rfl

/-- Dataset density operator `ρ_D := densityMatrix (amplitudeMatrix (freqMatrix D))`. -/
noncomputable def datasetDensityMatrix {d k : ℕ} (D : LabeledDataset d k) :
    Matrix (Fin d) (Fin d) ℝ :=
  densityMatrix (amplitudeMatrix (freqMatrix D))

/-- Unfolding lemma for `datasetDensityMatrix`. -/
theorem datasetDensityMatrix_def {d k : ℕ} (D : LabeledDataset d k) :
    datasetDensityMatrix D = densityMatrix (amplitudeMatrix (freqMatrix D)) := rfl

/-- Trace formula `(X * Xᵀ).trace = ∑ i, ∑ y, (X i y) ^ 2`. -/
private theorem trace_mul_transpose_eq_sum_sq {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    (X * Xᵀ).trace = ∑ i : Fin d, ∑ y : Fin k, X i y ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- For nonnegative `F`, `(amplitudeMatrix F * (amplitudeMatrix F)ᵀ).trace` equals the total sum
`∑ i, ∑ y, F i y`. -/
theorem trace_amplitudeMatrix_mul_transpose {d k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : ∀ i y, 0 ≤ F i y) :
    (amplitudeMatrix F * (amplitudeMatrix F)ᵀ).trace = ∑ i : Fin d, ∑ y : Fin k, F i y := by
  rw [trace_mul_transpose_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  exact amplitudeMatrix_sq_eq hF i y

/-- For any dataset `D` satisfying `D.ValidSurvey m`, the trace of `X Xᵀ` equals `q * D.size`. -/
theorem trace_amplitudeMatrix_freqMatrix {q k : ℕ} {m : Fin q → ℕ}
    {D : LabeledDataset (surveyDim m) k} (hD : D.ValidSurvey m) :
    (amplitudeMatrix (freqMatrix D) * (amplitudeMatrix (freqMatrix D))ᵀ).trace =
      (q : ℝ) * (D.size : ℝ) := by
  rw [trace_amplitudeMatrix_mul_transpose (freqMatrix_nonneg hD)]
  have hcomm : (∑ i : Fin (surveyDim m), ∑ y : Fin k, freqMatrix D i y) =
      ∑ y : Fin k, ∑ i : Fin (surveyDim m), freqMatrix D i y := Finset.sum_comm
  rw [hcomm]
  have hy : ∀ y : Fin k, ∑ i : Fin (surveyDim m), freqMatrix D i y =
      (q : ℝ) * (classCount D y : ℝ) := fun y ↦ by
    simp_rw [freqMatrix_apply]
    exact sum_freqVector_eq hD y
  simp_rw [hy, ← Finset.mul_sum, ← Nat.cast_sum]
  have hcard : ∑ y : Fin k, classCount D y = D.size := by
    simp only [classCount, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  rw [hcard]

/-- `X * Xᵀ` is symmetric. -/
theorem mul_transpose_isSymm {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    (X * Xᵀ).IsSymm := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

/-- `X * Xᵀ` is positive semidefinite. -/
theorem mul_transpose_posSemidef {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    (X * Xᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    Matrix.posSemidef_conjTranspose_mul_self Xᵀ

/-- `(X * Xᵀ).trace` is nonnegative, and strictly positive whenever `X ≠ 0`. -/
theorem trace_mul_transpose_nonneg {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    0 ≤ (X * Xᵀ).trace :=
  (mul_transpose_posSemidef X).trace_nonneg

/-- Strict positivity of `(X * Xᵀ).trace` when `X ≠ 0`. -/
theorem trace_mul_transpose_pos {d k : ℕ} {X : Matrix (Fin d) (Fin k) ℝ} (hX : X ≠ 0) :
    0 < (X * Xᵀ).trace := by
  refine lt_of_le_of_ne (trace_mul_transpose_nonneg X) ?_
  intro h0
  have hXXt : X * Xᵀ = 0 := ((mul_transpose_posSemidef X).trace_eq_zero_iff).mp h0.symm
  have htr : (Xᵀ * X).trace = 0 := by
    rw [Matrix.trace_mul_comm, hXXt, Matrix.trace_zero]
  have htr0 : (Xᴴ * X).trace = 0 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using htr
  exact hX (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr0)

/-- Density-matrix axiom 1: `densityMatrix X` is symmetric. -/
theorem densityMatrix_isSymm {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    (densityMatrix X).IsSymm := by
  rw [densityMatrix_def]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- Density-matrix axiom 2: `densityMatrix X` is Hermitian (equivalent to symmetry over `ℝ`). -/
theorem densityMatrix_isHermitian {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    (densityMatrix X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact densityMatrix_isSymm X

/-- Density-matrix axiom 3: `densityMatrix X` is positive semidefinite. -/
theorem densityMatrix_posSemidef {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    (densityMatrix X).PosSemidef :=
  (mul_transpose_posSemidef X).smul (inv_nonneg.mpr (trace_mul_transpose_nonneg X))

/-- Density-matrix axiom 4: `densityMatrix X` has unit trace whenever `X ≠ 0` (i.e. `tr(X Xᵀ) > 0`).
-/
theorem densityMatrix_trace {d k : ℕ} {X : Matrix (Fin d) (Fin k) ℝ} (hX : X ≠ 0) :
    (densityMatrix X).trace = 1 := by
  have hpos : 0 < (X * Xᵀ).trace := trace_mul_transpose_pos hX
  rw [densityMatrix_def, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']

/-- Full density-matrix bundle: `densityMatrix X` satisfies `Matrix.IsDensityMatrix` whenever
`X ≠ 0`. -/
theorem densityMatrix_isDensityMatrix {d k : ℕ} {X : Matrix (Fin d) (Fin k) ℝ} (hX : X ≠ 0) :
    (densityMatrix X).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨densityMatrix_posSemidef X, densityMatrix_trace hX⟩

/-- Dataset-level density-matrix axioms for `datasetDensityMatrix D`: when `D.ValidSurvey m` with
`0 < q` and `0 < D.size`, `datasetDensityMatrix D` is a real density matrix. -/
theorem datasetDensityMatrix_isDensityMatrix {q k : ℕ} {m : Fin q → ℕ}
    {D : LabeledDataset (surveyDim m) k} (hD : D.ValidSurvey m) (hq : 0 < q) (hn : 0 < D.size) :
    (datasetDensityMatrix D).IsDensityMatrix := by
  have htr : 0 < (amplitudeMatrix (freqMatrix D) * (amplitudeMatrix (freqMatrix D))ᵀ).trace := by
    rw [trace_amplitudeMatrix_freqMatrix hD]
    exact mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hn)
  refine densityMatrix_isDensityMatrix ?_
  intro h0
  rw [h0, Matrix.zero_mul, Matrix.trace_zero] at htr
  exact lt_irrefl 0 htr

/-- Intrinsic rank bound: `rank (densityMatrix X) ≤ k`. -/
theorem densityMatrix_rank_le {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) :
    (densityMatrix X).rank ≤ k := by
  rw [densityMatrix_def]
  have hle_smul : ((X * Xᵀ).trace⁻¹ • (X * Xᵀ)).rank ≤ (X * Xᵀ).rank := by
    by_cases h0 : (X * Xᵀ).trace⁻¹ = 0
    · rw [h0, zero_smul, Matrix.rank_zero]
      exact Nat.zero_le _
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h0)]
  calc
    (densityMatrix X).rank ≤ (X * Xᵀ).rank := hle_smul
    _ ≤ X.rank := Matrix.rank_mul_le_left X Xᵀ
    _ ≤ k := by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width X

/-- Dataset-level intrinsic rank bound: `rank (datasetDensityMatrix D) ≤ k`. -/
theorem datasetDensityMatrix_rank_le {d k : ℕ} (D : LabeledDataset d k) :
    (datasetDensityMatrix D).rank ≤ k :=
  densityMatrix_rank_le (amplitudeMatrix (freqMatrix D))

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Uniform binary survey choices `m_i = 2` for 2 questions (`d = 4`) witnessing nontrivial
multi-question multi-class categorical data. -/
def binarySurveyDims : Fin 2 → ℕ := fun _ ↦ 2

/-- Non-degenerate 2-question (`m = fun _ ↦ 2`, `d = 4`), 2-class (`k = 2`), 2-sample valid survey
dataset witnessing `LabeledDataset.ValidSurvey`, `datasetDensityMatrix_isDensityMatrix`, and
`datasetDensityMatrix_rank_le` with nontrivial mixed entries. -/
def sampleWitnessDataset : LabeledDataset (surveyDim binarySurveyDims) 2 where
  size := 2
  features := fun j ↦ match j with
    | ⟨0, _⟩ => surveyVecOfChoices binarySurveyDims fun _ ↦ (0 : Fin 2)
    | ⟨1, _⟩ => surveyVecOfChoices binarySurveyDims fun i ↦ match i with
      | ⟨0, _⟩ => (1 : Fin 2)
      | ⟨1, _⟩ => (0 : Fin 2)
  labels := fun j ↦ match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1

/-- The sample witness dataset satisfies `ValidSurvey`, its density matrix is a valid
density matrix with `rank ≤ 2` and positive trace `4` before normalization. -/
theorem sampleWitnessDataset_valid_and_density :
    sampleWitnessDataset.ValidSurvey binarySurveyDims ∧
      (datasetDensityMatrix sampleWitnessDataset).IsDensityMatrix ∧
      (datasetDensityMatrix sampleWitnessDataset).rank ≤ 2 := by
  have hvalid : sampleWitnessDataset.ValidSurvey binarySurveyDims := fun j ↦ by
    fin_cases j
    · exact surveyVecOfChoices_mem binarySurveyDims (fun _ ↦ (0 : Fin 2))
    · exact surveyVecOfChoices_mem binarySurveyDims
        (fun i ↦ match i with | ⟨0, _⟩ => (1 : Fin 2) | ⟨1, _⟩ => (0 : Fin 2))
  exact ⟨hvalid, datasetDensityMatrix_isDensityMatrix hvalid (by decide) (by decide),
    datasetDensityMatrix_rank_le sampleWitnessDataset⟩

end Papers.arxiv_2603_01975
