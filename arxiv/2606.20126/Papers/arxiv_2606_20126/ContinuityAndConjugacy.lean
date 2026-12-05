module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.GLIntervalAction
public import Papers.arxiv_2606_20126.UnitIntervalRigidity

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Continuity and General Linear Conjugacy on Matrix Intervals

Formalization of Corollaries `\ref{crev}`, `\ref{zrev}`, `\ref{verc}`, `\ref{verc2}`,
Remark `\ref{ysr}`, and Proposition `\ref{aqaq}` in Section 3 of Peter Šemrl's paper, proved under
standard Lean axioms:

* Every order embedding `φ : [0, I] → S_n` (`n ≥ 2`) fixing `0` and `I` and continuous at `0` and
  `I` equals `φ_T` for some `T ∈ GL(n, ℝ)` (`\ref{crev}`).
* On each rank-one ray `[0, 1] • (x xᵀ)`, an order embedding `φ : [0, I] → S_n` (`n ≥ 2`) with
  `φ(0) = 0` continuous at `0` and `I` takes the Möbius form `(a t / (b t + 1)) u uᵀ` with
  `a > 0`, `b > -1` (`\ref{zrev}`), and the coefficients `(a, b)` are uniquely determined by any
  initial subinterval `[0, δ]` (`0 < δ ≤ 1`, `\ref{ysr}`).
* Continuity at endpoints propagates to continuity on `[0, I]` (`\ref{verc}`), and via the affine
  congruence isomorphism `intervalAffineHomeo` (`X ↦ (B - A)^{1/2} X (B - A)^{1/2} + A`) to
  `[A, B]` (`\ref{verc2}`), yielding everywhere continuity of order embeddings on matrix domains
  (`\ref{aqaq}`).

## Main declarations

* `continuous_symmConj`, `symmConj_le_iff_of_isUnit`, `continuous_phiGLSymm`: continuity and
  order-isomorphism properties of congruence `symmConj` and the `GL(n, ℝ)` action `phiGLSymm`.
* `corollary_crev`: `φ = phiGLSymm T` on `[0, I]` (`\ref{crev}`).
* `corollary_zrev`: rank-one ray Möbius formula (`\ref{zrev}`, incl. Remark at L1012–1016).
* `remark_ysr`: uniqueness of Möbius ray parameters on `[0, δ]` (`\ref{ysr}`).
* `corollary_verc`, `intervalAffineOrderIso`, `intervalAffineHomeo`, `corollary_verc2`:
  continuity on closed matrix intervals (`\ref{verc}`, `\ref{verc2}`).
* `proposition_aqaq`: continuity of order embeddings on matrix domains (`\ref{aqaq}`).

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 3):
* Corollary `\ref{crev}` (lines 994–1001): `corollary_crev`.
* Corollary `\ref{zrev}` & Remark (lines 1004–1037): `corollary_zrev`.
* Remark `\ref{ysr}` (lines 1039–1041): `remark_ysr`.
* Corollary `\ref{verc}` (lines 1042–1048): `corollary_verc`.
* Lines 1050–1055 & Corollary `\ref{verc2}`: `intervalAffineOrderIso`, `intervalAffineHomeo`,
  `corollary_verc2`.
* Proposition `\ref{aqaq}` (lines 1057–1065): `proposition_aqaq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section ConjugationAndGLContinuity

private lemma isUnit_transpose_of_isUnit' {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R) : IsUnit Rᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hR

private lemma isHermitian_congruence' {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) : (T * M * Tᵀ).IsHermitian := by
  have h := Matrix.isHermitian_conjTranspose_mul_mul Tᵀ hM
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma isUnit_of_orthogonalGroup {n : ℕ} (O : Matrix.orthogonalGroup (Fin n) ℝ) :
    IsUnit (O : Matrix (Fin n) (Fin n) ℝ) := by
  have h1 : (O : Matrix (Fin n) (Fin n) ℝ) * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp O.2
  have h2 : (O : Matrix (Fin n) (Fin n) ℝ)ᵀ * (O : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp O.2
  exact ⟨⟨(O : Matrix (Fin n) (Fin n) ℝ), (O : Matrix (Fin n) (Fin n) ℝ)ᵀ, h1, h2⟩, rfl⟩

/-- `symmConj R` is continuous on `SymmetricMatrix n`. -/
theorem continuous_symmConj {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (symmConj R) := by
  refine continuous_induced_rng.mpr ?_
  have hfun : (fun X : SymmetricMatrix n ↦
      ((symmConj R X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) =
      fun X : SymmetricMatrix n ↦ R * (X : Matrix (Fin n) (Fin n) ℝ) * Rᵀ := by
    ext X i j; rw [coe_symmConj]
  change Continuous (fun X : SymmetricMatrix n ↦
    ((symmConj R X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))
  rw [hfun]
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

@[simp]
theorem symmConj_one_left {n : ℕ} (X : SymmetricMatrix n) :
    symmConj (1 : Matrix (Fin n) (Fin n) ℝ) X = X := by
  apply ext_symm; simp

@[simp]
theorem symmConj_add {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (X Y : SymmetricMatrix n) :
    symmConj R (X + Y) = symmConj R X + symmConj R Y := by
  apply ext_symm; simp [Matrix.mul_add, Matrix.add_mul]

@[simp]
theorem symmConj_sub {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (X Y : SymmetricMatrix n) :
    symmConj R (X - Y) = symmConj R X - symmConj R Y := by
  apply ext_symm; simp [Matrix.mul_sub, Matrix.sub_mul]

theorem symmConj_mul {n : ℕ} (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ) (X : SymmetricMatrix n) :
    symmConj (R₁ * R₂) X = symmConj R₁ (symmConj R₂ X) := by
  apply ext_symm
  simp only [coe_symmConj, Matrix.transpose_mul, Matrix.mul_assoc]

@[simp]
theorem symmConj_inv_self {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    (X : SymmetricMatrix n) :
    symmConj R⁻¹ (symmConj R X) = X := by
  let _ : Invertible R := hR.invertible
  rw [← symmConj_mul, Matrix.inv_mul_of_invertible, symmConj_one_left]

@[simp]
theorem symmConj_self_inv {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    (X : SymmetricMatrix n) :
    symmConj R (symmConj R⁻¹ X) = X := by
  let _ : Invertible R := hR.invertible
  rw [← symmConj_mul, Matrix.mul_inv_of_invertible, symmConj_one_left]

/-- For an invertible matrix `R`, `symmConj R` preserves and reflects the Loewner order `≤`. -/
theorem symmConj_le_iff_of_isUnit {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    (X Y : SymmetricMatrix n) :
    symmConj R X ≤ symmConj R Y ↔ X ≤ Y := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [symm_le_iff] at hle ⊢
    simp only [coe_symmConj] at hle
    let _ : Invertible R := hR.invertible
    let _ : Invertible Rᵀ := (isUnit_transpose_of_isUnit' hR).invertible
    have hconj := hle.conjTranspose_mul_mul_same (R⁻¹)ᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hconj
    have hmat : R⁻¹ * (R * (Y : Matrix (Fin n) (Fin n) ℝ) * Rᵀ - R * X * Rᵀ) * (R⁻¹)ᵀ =
        (Y : Matrix (Fin n) (Fin n) ℝ) - X := by
      rw [Matrix.transpose_nonsing_inv, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rwa [hmat] at hconj
  · rw [symm_le_iff] at hle ⊢
    simp only [coe_symmConj]
    have hmat : R * (Y : Matrix (Fin n) (Fin n) ℝ) * Rᵀ - R * X * Rᵀ =
        R * ((Y : Matrix (Fin n) (Fin n) ℝ) - X) * Rᵀ := by
      noncomm_ring
    rw [hmat]
    have hconj := hle.conjTranspose_mul_mul_same Rᵀ
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hconj

/-- For an invertible matrix `R`, `symmConj R` preserves and reflects strict Loewner order `<`. -/
theorem symmConj_strictlyLoewnerLT_iff_of_isUnit {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R) (X Y : SymmetricMatrix n) :
    StrictlyLoewnerLT (symmConj R X) (symmConj R Y) ↔ StrictlyLoewnerLT X Y := by
  have hconj : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      IsUnit M → A.IsHermitian → A.PosDef → (M * A * Mᵀ).PosDef := fun M A hM hA hpos ↦ by
    let _ : Invertible Mᵀ := (isUnit_transpose_of_isUnit' hM).invertible
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_congruence' M hA) fun v hv ↦ ?_
    have hv' : Mᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv (by
      have h := congr_arg ((Mᵀ)⁻¹ *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec] using h)
    have hq := hpos.dotProduct_mulVec_pos hv'
    have hquad : star v ⬝ᵥ (M * A * Mᵀ) *ᵥ v = star (Mᵀ *ᵥ v) ⬝ᵥ A *ᵥ (Mᵀ *ᵥ v) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rwa [hquad]
  rw [strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  simp only [coe_symmConj]
  have hmat : R * (Y : Matrix (Fin n) (Fin n) ℝ) * Rᵀ - R * X * Rᵀ =
      R * ((Y : Matrix (Fin n) (Fin n) ℝ) - X) * Rᵀ := by
    noncomm_ring
  rw [hmat]
  have hXY_herm : ((Y : Matrix (Fin n) (Fin n) ℝ) - X).IsHermitian :=
    (symm_isHermitian Y).sub (symm_isHermitian X)
  refine ⟨fun h ↦ ?_, fun h ↦ hconj R _ hR hXY_herm h⟩
  let _ : Invertible R := hR.invertible
  let _ : Invertible Rᵀ := (isUnit_transpose_of_isUnit' hR).invertible
  have h_inv := hconj R⁻¹ _ (Matrix.isUnit_nonsing_inv_iff.mpr hR)
    (isHermitian_congruence' R hXY_herm) h
  have hmat2 : R⁻¹ * (R * ((Y : Matrix (Fin n) (Fin n) ℝ) - X) * Rᵀ) * (R⁻¹)ᵀ =
      (Y : Matrix (Fin n) (Fin n) ℝ) - X := by
    rw [Matrix.transpose_nonsing_inv]
    simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rwa [hmat2] at h_inv

/-- For `phiGLSymm 1`, the action on `[0, I]` is the identity. -/
@[simp]
theorem phiGLSymm_one_left {n : ℕ} (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    phiGLSymm (1 : Matrix (Fin n) (Fin n) ℝ) isUnit_one X = X.1 := by
  apply ext_symm
  simp [coe_phiGLSymm, phiGLMat_def, mobiusMat_def]

/-- `phiGLSymm T hT` is continuous on `[0, I]` for every invertible matrix `T`. -/
theorem continuous_phiGLSymm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T) :
    Continuous (phiGLSymm T hT) := by
  let A : SymmetricMatrix n := symmOf (Tᵀ * T - 1) (isHermitian_transpose_mul_sub_one T)
  let ι : Set.Icc (0 : SymmetricMatrix n) 1 → domainW A := fun X ↦
    ⟨X.1, domainU_subset_domainW A (Icc_zero_one_subset_domainU_gramSub hT X.2)⟩
  have hι : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have hfun : phiGLSymm T hT = fun X ↦ symmConj T (psiSymm A (ι X)) := by
    ext X i j
    simp [coe_phiGLSymm, phiGLMat_def, mobiusMat_def, coe_symmConj, coe_psiSymm, psiMat_def, A, ι,
      Matrix.mul_assoc]
  rw [hfun]
  exact (continuous_symmConj T).comp ((continuous_psiSymm A).comp hι)

/-- For `0 < S` in the strict Loewner order, `CFC.sqrt (S : Matrix _ _ ℝ)` is invertible. -/
theorem isUnit_cfcSqrt_of_strictlyLoewnerLT {n : ℕ} {S : SymmetricMatrix n}
    (hS : StrictlyLoewnerLT 0 S) :
    IsUnit (CFC.sqrt (S : Matrix (Fin n) (Fin n) ℝ)) := by
  have hS_pd : (S : Matrix (Fin n) (Fin n) ℝ).PosDef := by
    simpa [strictlyLoewnerLT_iff] using hS
  exact hS_pd.isStrictlyPositive.isUnit_cfcSqrt _

/-- For `0 < S`, `symmConj (CFC.sqrt S) 1 = S`. -/
theorem symmConj_cfcSqrt_one {n : ℕ} {S : SymmetricMatrix n} (hS : StrictlyLoewnerLT 0 S) :
    symmConj (CFC.sqrt (S : Matrix (Fin n) (Fin n) ℝ)) 1 = S := by
  have hS_pd : (S : Matrix (Fin n) (Fin n) ℝ).PosDef := by
    simpa [strictlyLoewnerLT_iff] using hS
  apply ext_symm
  simpa [coe_symmConj] using hS_pd.posSemidef.sqrt_mul_transpose_sqrt

/-- For `0 < S`, `symmConj (CFC.sqrt S)⁻¹ S = 1`. -/
theorem symmConj_inv_cfcSqrt {n : ℕ} {S : SymmetricMatrix n} (hS : StrictlyLoewnerLT 0 S) :
    symmConj (CFC.sqrt (S : Matrix (Fin n) (Fin n) ℝ))⁻¹ S = 1 := by
  conv_lhs =>
    rhs
    rw [← symmConj_cfcSqrt_one hS]
  exact symmConj_inv_self (isUnit_cfcSqrt_of_strictlyLoewnerLT hS) 1

end ConjugationAndGLContinuity

section CorollaryCrev

private lemma exists_mem_dense_Ioo' {C : Set ℝ}
    (hcount : (Set.Ioo (0 : ℝ) 1 \ C).Countable) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ r ∈ C, r ∈ Set.Ioo a b := by
  have hdense : Dense (Set.Ioo (0 : ℝ) 1 \ C)ᶜ := hcount.dense_compl ℝ
  obtain ⟨r, hr_comp, hr_ab⟩ :=
    hdense.exists_mem_open (isOpen_Ioo : IsOpen (Set.Ioo a b))
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
  refine ⟨r, ?_, hr_ab⟩
  by_contra hnot; exact hr_comp ⟨⟨ha.trans_lt hr_ab.1, hr_ab.2.trans_le hb⟩, hnot⟩

private lemma continuousAt_of_open_subtype_eq {α γ : Type*}
    [TopologicalSpace α] [TopologicalSpace γ]
    (U₀ V₀ : Set α) (hU₀_open : IsOpen U₀)
    (f : V₀ → γ) (f₀ : U₀ → γ)
    (heq : ∀ (a : α) (haU : a ∈ U₀) (haV : a ∈ V₀), f ⟨a, haV⟩ = f₀ ⟨a, haU⟩)
    {x₀ : α} (hx₀U : x₀ ∈ U₀) (hx₀V : x₀ ∈ V₀)
    (hcont : ContinuousAt f₀ ⟨x₀, hx₀U⟩) :
    ContinuousAt f ⟨x₀, hx₀V⟩ := by
  rw [ContinuousAt, Filter.tendsto_def]
  intro W hW
  rw [heq x₀ hx₀U hx₀V] at hW
  have hpre : f₀ ⁻¹' W ∈ nhds (⟨x₀, hx₀U⟩ : U₀) := hcont hW
  rw [nhds_subtype_eq_comap] at hpre
  obtain ⟨S, hS_nhds, hS_sub⟩ := Filter.mem_comap.mp hpre
  rw [nhds_subtype_eq_comap]
  refine Filter.mem_comap.mpr ⟨S ∩ U₀, Filter.inter_mem hS_nhds (hU₀_open.mem_nhds hx₀U), ?_⟩
  rintro ⟨a, haV⟩ ⟨haS, haU⟩
  have hfa : f₀ ⟨a, haU⟩ ∈ W := hS_sub haS
  change f ⟨a, haV⟩ ∈ W
  rwa [heq a haU haV]

private lemma half_one_mem_openMatrixInterval {n : ℕ} :
    ((1 / 2 : ℝ) • (1 : SymmetricMatrix n)) ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := by
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  refine ⟨?_, ?_⟩
  · rw [coe_zero_symm, sub_zero, coe_smul_symm, coe_one_symm]
    exact Matrix.PosDef.one.smul (by norm_num)
  · have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
        ((1 / 2 : ℝ) • (1 : SymmetricMatrix n) : SymmetricMatrix n) = (1 / 2 : ℝ) • 1 := by
      ext i j; simp; ring
    rw [hmat]
    exact Matrix.PosDef.one.smul (by norm_num)

/-- **Corollary `crev`**: Every order embedding `φ : [0, I] → S_n` (`n ≥ 2`) fixing `0` and `I`
and continuous at `0` and `I` coincides with `phiGLSymm T` for some `T ∈ GL(n, ℝ)`. -/
theorem corollary_crev {n : ℕ} (hn : 2 ≤ n)
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    (hcont1 : ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩) :
    ∃ T : Matrix.GeneralLinearGroup (Fin n) ℝ,
      ∀ X : Set.Icc (0 : SymmetricMatrix n) 1,
        φ X = phiGLSymm (T : Matrix (Fin n) (Fin n) ℝ) T.isUnit X := by
  let φ₀ : OpenMatrixInterval (0 : SymmetricMatrix n) 1 → SymmetricMatrix n :=
    fun X ↦ φ ⟨X.1, openMatrixInterval_subset_Icc 0 1 X.2⟩
  have hφ₀ : IsOrderEmbeddingOn (OpenMatrixInterval 0 1) φ₀ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    exact isOrderEmbeddingOn_iff.mp hφ ⟨X.1, openMatrixInterval_subset_Icc 0 1 X.2⟩
      ⟨Y.1, openMatrixInterval_subset_Icc 0 1 Y.2⟩
  obtain ⟨t₀, ht₀_cont, ht₀⟩ :=
    exists_mem_dense_Ioo' (lemma_automcont hφ₀) le_rfl (by norm_num : (0 : ℝ) < 1) le_rfl
  obtain ⟨ht₀_mem, ht₀_contAt⟩ := ht₀_cont
  let X₀_open : OpenMatrixInterval (0 : SymmetricMatrix n) 1 := scalarIntervalPt ⟨t₀, ht₀_mem⟩
  let X₀ : Set.Icc (0 : SymmetricMatrix n) 1 :=
    ⟨X₀_open.1, openMatrixInterval_subset_Icc 0 1 X₀_open.2⟩
  have hcontX₀ : ContinuousAt φ X₀ :=
    continuousAt_of_open_subtype_eq (OpenMatrixInterval (0 : SymmetricMatrix n) 1)
      (Set.Icc (0 : SymmetricMatrix n) 1) (isOpen_openMatrixInterval 0 1) φ φ₀
      (fun _ _ _ ↦ rfl) X₀_open.2 X₀.2 ht₀_contAt
  have hφX₀_mem : φ X₀ ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := by
    rw [mem_openMatrixInterval_iff]
    refine ⟨strictlyLoewnerLT_zero_of_orderEmbedding_Icc hφ h0 hcont0 X₀_open.2.1, ?_⟩
    let invMap : Set.Icc (0 : SymmetricMatrix n) 1 → Set.Icc (0 : SymmetricMatrix n) 1 :=
      fun Z ↦ ⟨1 - Z.1, one_sub_mem_Icc_zero_one_iff.mpr Z.2⟩
    let η : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun Z ↦ 1 - φ (invMap Z)
    have hη_emb : IsOrderEmbeddingOn (Set.Icc 0 1) η := by
      rw [isOrderEmbeddingOn_iff]; intro Z₁ Z₂
      dsimp only [η, invMap]; rw [sub_le_sub_iff_left, ← isOrderEmbeddingOn_iff.mp hφ]
      change (Z₁ : SymmetricMatrix n) ≤ Z₂ ↔ 1 - (Z₂ : SymmetricMatrix n) ≤ 1 - Z₁
      rw [sub_le_sub_iff_left]
    have hη0 : η ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by
      have heq : invMap ⟨0, zero_mem_Icc_zero_one⟩ = ⟨1, one_mem_Icc_zero_one⟩ :=
        Subtype.ext (sub_zero 1)
      dsimp only [η]; rw [heq, h1, sub_self]
    have hinv_cont : Continuous invMap :=
      Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
    have hη_cont0 : ContinuousAt η ⟨0, zero_mem_Icc_zero_one⟩ := by
      have heq : invMap ⟨0, zero_mem_Icc_zero_one⟩ = ⟨1, one_mem_Icc_zero_one⟩ :=
        Subtype.ext (sub_zero 1)
      exact continuousAt_const.sub
        (ContinuousAt.comp (g := φ) (heq ▸ hcont1) hinv_cont.continuousAt)
    have hlt_1X₀ : StrictlyLoewnerLT 0 (invMap X₀).1 := by
      simpa [strictlyLoewnerLT_iff, invMap] using strictlyLoewnerLT_iff.mp X₀_open.2.2
    have hη_pos := strictlyLoewnerLT_zero_of_orderEmbedding_Icc hη_emb hη0 hη_cont0 hlt_1X₀
    have heq_inv : invMap (invMap X₀) = X₀ := Subtype.ext (sub_sub_cancel 1 X₀.1)
    dsimp only [η] at hη_pos; rw [heq_inv] at hη_pos
    simpa [strictlyLoewnerLT_iff] using hη_pos
  obtain ⟨S₂, hS₂, hS₂_eq⟩ := exists_isUnit_phiGLMat_eq half_one_mem_openMatrixInterval X₀_open.2
  obtain ⟨S₁, hS₁, hS₁_eq⟩ := exists_isUnit_phiGLMat_eq hφX₀_mem half_one_mem_openMatrixInterval
  have hφ_Icc : ∀ Y : Set.Icc (0 : SymmetricMatrix n) 1,
      φ Y ∈ Set.Icc (0 : SymmetricMatrix n) 1 := fun Y ↦
    ⟨h0 ▸ (isOrderEmbeddingOn_iff.mp hφ ⟨0, zero_mem_Icc_zero_one⟩ Y).mp Y.2.1,
     h1 ▸ (isOrderEmbeddingOn_iff.mp hφ Y ⟨1, one_mem_Icc_zero_one⟩).mp Y.2.2⟩
  let ψ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun X ↦
    phiGLSymm S₁ hS₁ ⟨φ ⟨phiGLSymm S₂ hS₂ X, phiGLSymm_mem_Icc_zero_one S₂ hS₂ X⟩,
      hφ_Icc ⟨phiGLSymm S₂ hS₂ X, phiGLSymm_mem_Icc_zero_one S₂ hS₂ X⟩⟩
  have hψ_emb : IsOrderEmbeddingOn (Set.Icc 0 1) ψ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    have hMZ₁ := (lemma_MZ hS₁).2
      ⟨φ ⟨phiGLSymm S₂ hS₂ X, phiGLSymm_mem_Icc_zero_one S₂ hS₂ X⟩, hφ_Icc _⟩
      ⟨φ ⟨phiGLSymm S₂ hS₂ Y, phiGLSymm_mem_Icc_zero_one S₂ hS₂ Y⟩, hφ_Icc _⟩
    have hMZ₂ := (lemma_MZ hS₂).2 X Y
    have hφ_le := isOrderEmbeddingOn_iff.mp hφ
      ⟨phiGLSymm S₂ hS₂ X, phiGLSymm_mem_Icc_zero_one S₂ hS₂ X⟩
      ⟨phiGLSymm S₂ hS₂ Y, phiGLSymm_mem_Icc_zero_one S₂ hS₂ Y⟩
    exact hMZ₂.trans (hφ_le.trans hMZ₁)
  have hS₂_0 : (⟨phiGLSymm S₂ hS₂ ⟨0, zero_mem_Icc_zero_one⟩,
      phiGLSymm_mem_Icc_zero_one S₂ hS₂ ⟨0, zero_mem_Icc_zero_one⟩⟩ :
      Set.Icc (0 : SymmetricMatrix n) 1) = ⟨0, zero_mem_Icc_zero_one⟩ :=
    Subtype.ext (phiGLSymm_zero hS₂ zero_mem_Icc_zero_one)
  have hS₂_1 : (⟨phiGLSymm S₂ hS₂ ⟨1, one_mem_Icc_zero_one⟩,
      phiGLSymm_mem_Icc_zero_one S₂ hS₂ ⟨1, one_mem_Icc_zero_one⟩⟩ :
      Set.Icc (0 : SymmetricMatrix n) 1) = ⟨1, one_mem_Icc_zero_one⟩ :=
    Subtype.ext (phiGLSymm_one hS₂ one_mem_Icc_zero_one)
  have hS₂_half : (⟨phiGLSymm S₂ hS₂ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩,
      phiGLSymm_mem_Icc_zero_one S₂ hS₂ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩⟩ :
      Set.Icc (0 : SymmetricMatrix n) 1) = X₀ := by
    apply Subtype.ext; apply ext_symm; rw [coe_phiGLSymm]; exact hS₂_eq
  have hψ0 : ψ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by
    dsimp only [ψ]; rw [hS₂_0]
    have h0' : (⟨φ ⟨0, zero_mem_Icc_zero_one⟩, hφ_Icc ⟨0, zero_mem_Icc_zero_one⟩⟩ :
        Set.Icc (0 : SymmetricMatrix n) 1) = ⟨0, zero_mem_Icc_zero_one⟩ := Subtype.ext h0
    rw [h0', phiGLSymm_zero]
  have hψ1 : ψ ⟨1, one_mem_Icc_zero_one⟩ = 1 := by
    dsimp only [ψ]; rw [hS₂_1]
    have h1' : (⟨φ ⟨1, one_mem_Icc_zero_one⟩, hφ_Icc ⟨1, one_mem_Icc_zero_one⟩⟩ :
        Set.Icc (0 : SymmetricMatrix n) 1) = ⟨1, one_mem_Icc_zero_one⟩ := Subtype.ext h1
    rw [h1', phiGLSymm_one]
  have hψhalf : ψ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ = (1 / 2 : ℝ) • 1 := by
    dsimp only [ψ]; rw [hS₂_half]; apply ext_symm; rw [coe_phiGLSymm]; exact hS₁_eq
  let g₂ : Set.Icc (0 : SymmetricMatrix n) 1 → Set.Icc (0 : SymmetricMatrix n) 1 :=
    fun X ↦ ⟨phiGLSymm S₂ hS₂ X, phiGLSymm_mem_Icc_zero_one S₂ hS₂ X⟩
  have hg₂_cont : Continuous g₂ :=
    Continuous.subtype_mk (continuous_phiGLSymm S₂ hS₂) _
  have hψ_contAt : ∀ {A : Set.Icc (0 : SymmetricMatrix n) 1}
      {B : Set.Icc (0 : SymmetricMatrix n) 1},
      g₂ A = B → ContinuousAt φ B → ContinuousAt ψ A := fun {A} {B} hAB hcontB ↦ by
    let g₁ : Set.Icc (0 : SymmetricMatrix n) 1 → Set.Icc (0 : SymmetricMatrix n) 1 :=
      fun Y ↦ ⟨φ Y, hφ_Icc Y⟩
    have hg₁_contAt : ContinuousAt g₁ B := by
      rw [ContinuousAt, tendsto_subtype_rng]; exact hcontB
    have hg₂_contAt : ContinuousAt g₂ A := hg₂_cont.continuousAt
    have hφg₂_contAt : ContinuousAt (g₁ ∘ g₂) A := (hAB ▸ hg₁_contAt).comp hg₂_contAt
    exact (continuous_phiGLSymm S₁ hS₁).continuousAt.comp hφg₂_contAt
  have hψ_cont0 : ContinuousAt ψ ⟨0, zero_mem_Icc_zero_one⟩ := hψ_contAt hS₂_0 hcont0
  have hψ_conthalf : ContinuousAt ψ ⟨(1 / 2 : ℝ) • 1, half_one_mem_Icc_zero_one⟩ :=
    hψ_contAt hS₂_half hcontX₀
  have hψ_cont1 : ContinuousAt ψ ⟨1, one_mem_Icc_zero_one⟩ := hψ_contAt hS₂_1 hcont1
  have hexO : ∃ O : Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ X : Set.Icc (0 : SymmetricMatrix n) 1,
        (ψ X : Matrix (Fin n) (Fin n) ℝ) =
          (O : Matrix (Fin n) (Fin n) ℝ) * X.1 * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    by_cases hn2 : n = 2
    · subst hn2
      exact proposition_nice2 hψ_emb hψ0 hψhalf hψ1 hψ_cont0 hψ_conthalf hψ_cont1
    · exact proposition_nice (by omega : 3 ≤ n) hψ_emb hψ0 hψhalf hψ1 hψ_cont0 hψ_conthalf
        hψ_cont1
  obtain ⟨O, hO⟩ := hexO
  have hS₁_inv : IsUnit S₁⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS₁
  have hS₂_inv : IsUnit S₂⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS₂
  have hO_unit : IsUnit (O : Matrix (Fin n) (Fin n) ℝ) := isUnit_of_orthogonalGroup O
  let Tmat : Matrix (Fin n) (Fin n) ℝ := S₁⁻¹ * (O : Matrix (Fin n) (Fin n) ℝ) * S₂⁻¹
  have hTmat : IsUnit Tmat := (hS₁_inv.mul hO_unit).mul hS₂_inv
  let T : Matrix.GeneralLinearGroup (Fin n) ℝ := hTmat.unit
  refine ⟨T, fun Y ↦ ?_⟩
  let _ : Invertible S₁ := hS₁.invertible
  let _ : Invertible S₂ := hS₂.invertible
  let X : Set.Icc (0 : SymmetricMatrix n) 1 :=
    ⟨phiGLSymm S₂⁻¹ hS₂_inv Y, phiGLSymm_mem_Icc_zero_one S₂⁻¹ hS₂_inv Y⟩
  have hS₂X : (⟨phiGLSymm S₂ hS₂ X, phiGLSymm_mem_Icc_zero_one S₂ hS₂ X⟩ :
      Set.Icc (0 : SymmetricMatrix n) 1) = Y := by
    apply Subtype.ext
    change phiGLSymm S₂ hS₂ X = Y.1
    rw [← phiGLSymm_mul hS₂ hS₂_inv Y]
    have h1_eq : S₂ * S₂⁻¹ = 1 := Matrix.mul_inv_of_invertible S₂
    have hphi_eq : phiGLSymm (S₂ * S₂⁻¹) (hS₂.mul hS₂_inv) Y =
        phiGLSymm 1 isUnit_one Y := by
      apply ext_symm; simp only [coe_phiGLSymm, h1_eq]
    exact hphi_eq.trans (phiGLSymm_one_left Y)
  have hψX_left : ψ X = phiGLSymm S₁ hS₁ ⟨φ Y, hφ_Icc Y⟩ := by
    dsimp only [ψ]; rw [hS₂X]
  have hψX_right : ψ X = phiGLSymm (O : Matrix (Fin n) (Fin n) ℝ) hO_unit X := by
    apply ext_symm
    conv_rhs => rw [coe_phiGLSymm, phiGLMat_orthogonal]
    exact hO X
  have hmemL : phiGLSymm S₁ hS₁ ⟨φ Y, hφ_Icc Y⟩ ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
    phiGLSymm_mem_Icc_zero_one S₁ hS₁ ⟨φ Y, hφ_Icc Y⟩
  have hmemR : phiGLSymm (O : Matrix (Fin n) (Fin n) ℝ) hO_unit X ∈
      Set.Icc (0 : SymmetricMatrix n) 1 :=
    phiGLSymm_mem_Icc_zero_one _ hO_unit X
  have hsub_eq : (⟨phiGLSymm S₁ hS₁ ⟨φ Y, hφ_Icc Y⟩, hmemL⟩ : Set.Icc (0 : SymmetricMatrix n) 1) =
      ⟨phiGLSymm (O : Matrix (Fin n) (Fin n) ℝ) hO_unit X, hmemR⟩ :=
    Subtype.ext (hψX_left.symm.trans hψX_right)
  have hconj := congrArg (phiGLSymm S₁⁻¹ hS₁_inv) hsub_eq
  have hL : phiGLSymm S₁⁻¹ hS₁_inv ⟨phiGLSymm S₁ hS₁ ⟨φ Y, hφ_Icc Y⟩, hmemL⟩ = φ Y := by
    rw [← phiGLSymm_mul hS₁_inv hS₁ ⟨φ Y, hφ_Icc Y⟩]
    have h1_eq : S₁⁻¹ * S₁ = 1 := Matrix.inv_mul_of_invertible S₁
    have hphi_eq : phiGLSymm (S₁⁻¹ * S₁) (hS₁_inv.mul hS₁) ⟨φ Y, hφ_Icc Y⟩ =
        phiGLSymm 1 isUnit_one ⟨φ Y, hφ_Icc Y⟩ := by
      apply ext_symm; simp only [coe_phiGLSymm, h1_eq]
    exact hphi_eq.trans (phiGLSymm_one_left ⟨φ Y, hφ_Icc Y⟩)
  have hR : phiGLSymm S₁⁻¹ hS₁_inv
      ⟨phiGLSymm (O : Matrix (Fin n) (Fin n) ℝ) hO_unit X, hmemR⟩ =
      phiGLSymm (T : Matrix (Fin n) (Fin n) ℝ) T.isUnit Y := by
    rw [← phiGLSymm_mul hS₁_inv hO_unit X]
    dsimp only [X]
    rw [← phiGLSymm_mul (hS₁_inv.mul hO_unit) hS₂_inv Y]
    apply ext_symm; simp only [coe_phiGLSymm, T, IsUnit.unit_spec, Tmat]
  exact hL.symm.trans (hconj.trans hR)

end CorollaryCrev

section CorollaryZrevAndRemarkYsr

private lemma vecMulVec_mul_symm_mul_vecMulVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.vecMulVec x.ofLp x.ofLp * A * Matrix.vecMulVec x.ofLp x.ofLp =
      (x.ofLp ⬝ᵥ A *ᵥ x.ofLp) • Matrix.vecMulVec x.ofLp x.ofLp := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec]
  calc ∑ k : Fin n, (∑ l : Fin n, x.ofLp i * x.ofLp l * A l k) * (x.ofLp k * x.ofLp j)
    _ = ∑ k : Fin n, ∑ l : Fin n, x.ofLp l * (A l k * x.ofLp k) * (x.ofLp i * x.ofLp j) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l : Fin n, ∑ k : Fin n, x.ofLp l * (A l k * x.ofLp k) * (x.ofLp i * x.ofLp j) :=
        Finset.sum_comm
    _ = ∑ l : Fin n, x.ofLp l * (∑ k : Fin n, A l k * x.ofLp k) * (x.ofLp i * x.ofLp j) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ l : Fin n, x.ofLp l * ∑ k : Fin n, A l k * x.ofLp k) * (x.ofLp i * x.ofLp j) := by
        rw [Finset.sum_mul]

private lemma mul_vecMulVec_transpose {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    T * Matrix.vecMulVec x x * Tᵀ = Matrix.vecMulVec (T *ᵥ x) (T *ᵥ x) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma corollary_zrev_normalized {n : ℕ} (hn : 2 ≤ n)
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    (hcont1 : ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (a b : ℝ),
      0 < a ∧ -1 < b ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        φ ⟨t • (rankOneProjOfUnitVec x hx).1, smul_proj_mem_Icc_zero_one _ ht⟩ =
          (a * t / (b * t + 1)) • (rankOneProjOfUnitVec u hu).1 := by
  obtain ⟨T, hT⟩ := corollary_crev hn hφ h0 h1 hcont0 hcont1
  let Tmat : Matrix (Fin n) (Fin n) ℝ := T
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Tmat *ᵥ x.ofLp)
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hmul0 : Tmat *ᵥ x.ofLp = 0 := funext fun i ↦ congr_fun (congrArg WithLp.ofLp hy0) i
    let _ : Invertible Tmat := T.isUnit.invertible
    have hx0 : x.ofLp = 0 := by
      have h := congr_arg (Tmat⁻¹ *ᵥ ·) hmul0
      simpa [Matrix.mulVec_mulVec] using h
    have hx' : x = 0 := PiLp.ext fun i ↦ congr_fun hx0 i
    rw [hx', norm_zero] at hx; norm_num at hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  let u : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hy_pos.ne']
  let a : ℝ := ‖y‖ ^ 2
  let b : ℝ := a - 1
  have ha : 0 < a := sq_pos_of_pos hy_pos
  have hb : -1 < b := by dsimp only [b]; linarith
  refine ⟨u, hu, a, b, ha, hb, fun t ht ↦ ?_⟩
  let P := rankOneProjOfUnitVec x hx
  have hφ_eq := hT ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩
  let A : Matrix (Fin n) (Fin n) ℝ := Tmatᵀ * Tmat - 1
  have hxx : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have h := real_inner_self_eq_norm_sq x
    rw [hx, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct] using h
  have hyy : y.ofLp ⬝ᵥ y.ofLp = a := by
    have h := real_inner_self_eq_norm_sq y
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [a, dotProduct] using h
  have hxAx : x.ofLp ⬝ᵥ A *ᵥ x.ofLp = b := by
    have h1' : x.ofLp ⬝ᵥ (Tmatᵀ * Tmat) *ᵥ x.ofLp = y.ofLp ⬝ᵥ y.ofLp := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    dsimp only [A, b]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, h1', hyy, hxx]
  let M : Matrix (Fin n) (Fin n) ℝ := (t • (P.1 : Matrix (Fin n) (Fin n) ℝ)) * A + 1
  have hMP : M * (P.1 : Matrix (Fin n) (Fin n) ℝ) =
      (b * t + 1) • (P.1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [M, P]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
      coe_rankOneProjOfUnitVec, vecMulVec_mul_symm_mul_vecMulVec, hxAx, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdenom_pos : 0 < b * t + 1 := by
    have hbt : b * t + 1 = a * t + (1 - t) := by dsimp only [b]; ring
    rw [hbt]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith
    · linarith [mul_pos ha ht0, sub_nonneg.mpr ht.2]
  have hM_unit : IsUnit M := by
    have hW := domainU_subset_domainW _
      (Icc_zero_one_subset_domainU_gramSub T.isUnit (smul_proj_mem_Icc_zero_one P ht))
    simpa [mem_domainW_iff, M, A, Tmat] using hW
  let _ : Invertible M := hM_unit.invertible
  have hMinvP : M⁻¹ * (P.1 : Matrix (Fin n) (Fin n) ℝ) =
      (b * t + 1)⁻¹ • (P.1 : Matrix (Fin n) (Fin n) ℝ) := by
    calc M⁻¹ * (P.1 : Matrix (Fin n) (Fin n) ℝ)
      _ = M⁻¹ * ((b * t + 1)⁻¹ • ((b * t + 1) • (P.1 : Matrix (Fin n) (Fin n) ℝ))) := by
          rw [smul_smul, inv_mul_cancel₀ hdenom_pos.ne', one_smul]
      _ = (b * t + 1)⁻¹ • (M⁻¹ * (M * P.1)) := by rw [← hMP, Matrix.mul_smul]
      _ = (b * t + 1)⁻¹ • (P.1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hTP : Tmat * (P.1 : Matrix (Fin n) (Fin n) ℝ) * Tmatᵀ =
      a • ((rankOneProjOfUnitVec u hu).1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [P]
    rw [coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec, mul_vecMulVec_transpose]
    have hy_eq : Tmat *ᵥ x.ofLp = ‖y‖ • u.ofLp := by
      ext i; simp only [u, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
    rw [hy_eq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, a]
    ring
  apply ext_symm
  rw [hφ_eq, coe_phiGLSymm, phiGLMat_def, mobiusMat_def, coe_smul_symm, coe_smul_symm]
  change Tmat * M⁻¹ * (t • (P.1 : Matrix (Fin n) (Fin n) ℝ)) * Tmatᵀ = _
  calc Tmat * M⁻¹ * (t • (P.1 : Matrix (Fin n) (Fin n) ℝ)) * Tmatᵀ
    _ = t • (Tmat * (M⁻¹ * (P.1 : Matrix (Fin n) (Fin n) ℝ)) * Tmatᵀ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (t * (b * t + 1)⁻¹) • (Tmat * (P.1 : Matrix (Fin n) (Fin n) ℝ) * Tmatᵀ) := by
        rw [hMinvP, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = (t * (b * t + 1)⁻¹ * a) • ((rankOneProjOfUnitVec u hu).1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [hTP, smul_smul]
    _ = (a * t / (b * t + 1)) • ((rankOneProjOfUnitVec u hu).1 : Matrix (Fin n) (Fin n) ℝ) := by
        congr 1; ring

/-- **Corollary `zrev`**: Let `n ≥ 2` and `φ : [0, I] → S_n` be an order embedding with
`φ(0) = 0`, continuous at `0` and `I`. Then for every unit vector `x ∈ ℝ^n` there exist a unit
vector `u ∈ ℝ^n` and scalars `a > 0`, `b > -1` such that
`φ(t x xᵀ) = (a t / (b t + 1)) u uᵀ` for all `t ∈ [0, 1]`. (As noted in the remark following
`\ref{zrev}`, this refines the ray functions `f_P` from Proposition `\ref{predmain}` / Corollary
`\ref{posl2}` to concrete rational Möbius functions.) -/
theorem corollary_zrev {n : ℕ} (hn : 2 ≤ n)
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    (hcont1 : ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩) :
    ∀ (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1),
      ∃ (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (a b : ℝ),
        0 < a ∧ -1 < b ∧
        ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
          φ ⟨t • (rankOneProjOfUnitVec x hx).1, smul_proj_mem_Icc_zero_one _ ht⟩ =
            (a * t / (b * t + 1)) • (rankOneProjOfUnitVec u hu).1 := by
  let S : SymmetricMatrix n := φ ⟨1, one_mem_Icc_zero_one⟩
  have hS : StrictlyLoewnerLT 0 S :=
    strictlyLoewnerLT_zero_of_orderEmbedding_Icc hφ h0 hcont0 strictlyLoewnerLT_zero_one
  have hC_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hS
  have hCinv_S := symmConj_inv_cfcSqrt hS
  let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (S : Matrix (Fin n) (Fin n) ℝ)
  let ψ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun X ↦ symmConj C⁻¹ (φ X)
  have hψ_emb : IsOrderEmbeddingOn (Set.Icc 0 1) ψ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    exact (isOrderEmbeddingOn_iff.mp hφ X Y).trans
      (symmConj_le_iff_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hC_unit) _ _).symm
  have hψ0 : ψ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by simp [ψ, h0]
  have hψ1 : ψ ⟨1, one_mem_Icc_zero_one⟩ = 1 := hCinv_S
  have hψ_cont0 : ContinuousAt ψ ⟨0, zero_mem_Icc_zero_one⟩ :=
    (continuous_symmConj C⁻¹).continuousAt.comp hcont0
  have hψ_cont1 : ContinuousAt ψ ⟨1, one_mem_Icc_zero_one⟩ :=
    (continuous_symmConj C⁻¹).continuousAt.comp hcont1
  intro x hx
  obtain ⟨u₀, hu₀, a₀, b₀, ha₀, hb₀, hray⟩ :=
    corollary_zrev_normalized hn hψ_emb hψ0 hψ1 hψ_cont0 hψ_cont1 x hx
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (C *ᵥ u₀.ofLp)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hmul0 : C *ᵥ u₀.ofLp = 0 := funext fun i ↦ congr_fun (congrArg WithLp.ofLp hw0) i
    let _ : Invertible C := hC_unit.invertible
    have hu0 : u₀.ofLp = 0 := by
      have h := congr_arg (C⁻¹ *ᵥ ·) hmul0
      simpa [Matrix.mulVec_mulVec] using h
    have hu' : u₀ = 0 := PiLp.ext fun i ↦ congr_fun hu0 i
    rw [hu', norm_zero] at hu₀; norm_num at hu₀
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
  refine ⟨u, hu, a₀ * ‖w‖ ^ 2, b₀, mul_pos ha₀ (sq_pos_of_pos hw_pos), hb₀, fun t ht ↦ ?_⟩
  have hconj := congr_arg (symmConj C) (hray t ht)
  dsimp only [ψ] at hconj
  rw [symmConj_self_inv hC_unit, symmConj_smul] at hconj
  have hCu : symmConj C (rankOneProjOfUnitVec u₀ hu₀).1 =
      ‖w‖ ^ 2 • (rankOneProjOfUnitVec u hu).1 := by
    apply ext_symm
    rw [coe_symmConj, coe_smul_symm, coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec,
      mul_vecMulVec_transpose]
    have hw_eq : C *ᵥ u₀.ofLp = ‖w‖ • u.ofLp := by
      ext i; simp only [u, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
    rw [hw_eq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hconj, hCu, smul_smul]; congr 1; ring

/-- **Remark `ysr`**: If `a, b > 0`, `c, d > -1`, and `0 < δ ≤ 1`, then agreement of
`t ↦ a t / (c t + 1)` and `t ↦ b t / (d t + 1)` on `[0, δ]` implies `a = b` and `c = d`. -/
theorem remark_ysr {a b c d δ : ℝ} (ha : 0 < a) (_hb : 0 < b) (hc : -1 < c) (hd : -1 < d)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) δ, a * t / (c * t + 1) = b * t / (d * t + 1)) :
    a = b ∧ c = d := by
  have hcδ_pos : 0 < c * δ + 1 := by
    have : c * δ + 1 = (c + 1) * δ + (1 - δ) := by ring
    nlinarith [mul_pos (by linarith : 0 < c + 1) hδ0, sub_nonneg.mpr hδ1]
  have hdδ_pos : 0 < d * δ + 1 := by
    have : d * δ + 1 = (d + 1) * δ + (1 - δ) := by ring
    nlinarith [mul_pos (by linarith : 0 < d + 1) hδ0, sub_nonneg.mpr hδ1]
  have hc2_pos : 0 < c * (δ / 2) + 1 := by nlinarith
  have hd2_pos : 0 < d * (δ / 2) + 1 := by nlinarith
  have h1 := heq δ ⟨hδ0.le, le_rfl⟩
  have h2 := heq (δ / 2) ⟨by positivity, by linarith⟩
  rw [div_eq_div_iff hcδ_pos.ne' hdδ_pos.ne'] at h1
  rw [div_eq_div_iff hc2_pos.ne' hd2_pos.ne'] at h2
  have h1' : a * (d * δ + 1) = b * (c * δ + 1) := by
    have hmul : (a * (d * δ + 1) - b * (c * δ + 1)) * δ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hδ0.ne')
  have h2' : a * (d * (δ / 2) + 1) = b * (c * (δ / 2) + 1) := by
    have hmul : (a * (d * (δ / 2) + 1) - b * (c * (δ / 2) + 1)) * (δ / 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by positivity))
  have hab : a = b := by linarith
  refine ⟨hab, ?_⟩
  subst hab
  have hcd : a * (d - c) * δ = 0 := by linarith
  have hdc : d - c = 0 :=
    ((mul_eq_zero.mp ((mul_eq_zero.mp hcd).resolve_right hδ0.ne')).resolve_left ha.ne')
  linarith

end CorollaryZrevAndRemarkYsr

section IntervalAffineAndContinuity

/-- **Corollary `verc`**: Every order embedding `φ : [0, I] → S_n` (`n ≥ 2`) continuous at `0`
and `I` is continuous on `[0, I]`. -/
theorem corollary_verc {n : ℕ} (hn : 2 ≤ n)
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    (hcont1 : ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩) :
    Continuous φ := by
  let K : SymmetricMatrix n := φ ⟨0, zero_mem_Icc_zero_one⟩
  let φ₀ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun X ↦ φ X - K
  have hφ₀ : IsOrderEmbeddingOn (Set.Icc 0 1) φ₀ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [φ₀]; rw [sub_le_sub_iff_right]; exact isOrderEmbeddingOn_iff.mp hφ X Y
  have hφ₀0 : φ₀ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by simp [φ₀, K]
  have hφ₀_cont0 : ContinuousAt φ₀ ⟨0, zero_mem_Icc_zero_one⟩ := hcont0.sub continuousAt_const
  have hφ₀_cont1 : ContinuousAt φ₀ ⟨1, one_mem_Icc_zero_one⟩ := hcont1.sub continuousAt_const
  let S : SymmetricMatrix n := φ₀ ⟨1, one_mem_Icc_zero_one⟩
  have hS : StrictlyLoewnerLT 0 S :=
    strictlyLoewnerLT_zero_of_orderEmbedding_Icc hφ₀ hφ₀0 hφ₀_cont0 strictlyLoewnerLT_zero_one
  have hC_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hS
  have hCinv_S := symmConj_inv_cfcSqrt hS
  let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (S : Matrix (Fin n) (Fin n) ℝ)
  let ψ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun X ↦ symmConj C⁻¹ (φ₀ X)
  have hψ_emb : IsOrderEmbeddingOn (Set.Icc 0 1) ψ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    exact (isOrderEmbeddingOn_iff.mp hφ₀ X Y).trans
      (symmConj_le_iff_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hC_unit) _ _).symm
  have hψ0 : ψ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by simp [ψ, hφ₀0]
  have hψ1 : ψ ⟨1, one_mem_Icc_zero_one⟩ = 1 := hCinv_S
  have hψ_cont0 : ContinuousAt ψ ⟨0, zero_mem_Icc_zero_one⟩ :=
    (continuous_symmConj C⁻¹).continuousAt.comp hφ₀_cont0
  have hψ_cont1 : ContinuousAt ψ ⟨1, one_mem_Icc_zero_one⟩ :=
    (continuous_symmConj C⁻¹).continuousAt.comp hφ₀_cont1
  obtain ⟨T, hT⟩ := corollary_crev hn hψ_emb hψ0 hψ1 hψ_cont0 hψ_cont1
  have hψ_cont : Continuous ψ := by
    have hfun : ψ = phiGLSymm (T : Matrix (Fin n) (Fin n) ℝ) T.isUnit := funext hT
    rw [hfun]
    exact continuous_phiGLSymm (T : Matrix (Fin n) (Fin n) ℝ) T.isUnit
  have hφ_eq : φ = fun X ↦ symmConj C (ψ X) + K := by
    ext X i j; dsimp only [ψ, φ₀]; rw [symmConj_self_inv hC_unit, sub_add_cancel]
  rw [hφ_eq]
  exact ((continuous_symmConj C).comp hψ_cont).add continuous_const

theorem intervalAffineFwd_mem {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) X.1 + A ∈
      Set.Icc A B := by
  let R := CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
  have hBA : StrictlyLoewnerLT 0 (B - A) := by
    simpa [strictlyLoewnerLT_iff] using strictlyLoewnerLT_iff.mp hAB
  have hR_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hBA
  have hR1 := symmConj_cfcSqrt_one hBA
  refine ⟨?_, ?_⟩
  · have h0 : symmConj R 0 ≤ symmConj R X.1 :=
      (symmConj_le_iff_of_isUnit hR_unit 0 X.1).mpr X.2.1
    rw [symmConj_zero] at h0
    exact le_add_of_nonneg_left h0
  · have h1 : symmConj R X.1 ≤ symmConj R 1 :=
      (symmConj_le_iff_of_isUnit hR_unit X.1 1).mpr X.2.2
    rw [hR1] at h1
    exact (add_le_add h1 (le_rfl : A ≤ A)).trans_eq (sub_add_cancel B A)

theorem intervalAffineInv_mem {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (Y : Set.Icc A B) :
    symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))⁻¹ (Y.1 - A) ∈
      Set.Icc (0 : SymmetricMatrix n) 1 := by
  let R := CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
  have hBA : StrictlyLoewnerLT 0 (B - A) := by
    simpa [strictlyLoewnerLT_iff] using strictlyLoewnerLT_iff.mp hAB
  have hR_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hBA
  have hRinv := symmConj_inv_cfcSqrt hBA
  have hRinv_unit : IsUnit R⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hR_unit
  refine ⟨?_, ?_⟩
  · have h0 : symmConj R⁻¹ 0 ≤ symmConj R⁻¹ (Y.1 - A) :=
      (symmConj_le_iff_of_isUnit hRinv_unit 0 (Y.1 - A)).mpr (sub_nonneg.mpr Y.2.1)
    rwa [symmConj_zero] at h0
  · have h1 : symmConj R⁻¹ (Y.1 - A) ≤ symmConj R⁻¹ (B - A) :=
      (symmConj_le_iff_of_isUnit hRinv_unit (Y.1 - A) (B - A)).mpr (sub_le_sub_right Y.2.2 A)
    rwa [hRinv] at h1

theorem intervalAffine_left_inv {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    (⟨symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))⁻¹
        ((symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) X.1 +
          A) - A),
      intervalAffineInv_mem hAB ⟨_, intervalAffineFwd_mem hAB X⟩⟩ :
      Set.Icc (0 : SymmetricMatrix n) 1) = X := by
  have hBA : StrictlyLoewnerLT 0 (B - A) := by
    simpa [strictlyLoewnerLT_iff] using strictlyLoewnerLT_iff.mp hAB
  have hR_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hBA
  apply Subtype.ext
  change symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))⁻¹
    ((symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) X.1 +
      A) - A) = X.1
  rw [add_sub_cancel_right, symmConj_inv_self hR_unit]

theorem intervalAffine_right_inv {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (Y : Set.Icc A B) :
    (⟨symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))
        (symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))⁻¹
          (Y.1 - A)) + A,
      intervalAffineFwd_mem hAB ⟨_, intervalAffineInv_mem hAB Y⟩⟩ :
      Set.Icc A B) = Y := by
  have hBA : StrictlyLoewnerLT 0 (B - A) := by
    simpa [strictlyLoewnerLT_iff] using strictlyLoewnerLT_iff.mp hAB
  have hR_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hBA
  apply Subtype.ext
  change symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))
    (symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))⁻¹
      (Y.1 - A)) + A = Y.1
  rw [symmConj_self_inv hR_unit, sub_add_cancel]

/-- For `A < B`, the affine congruence map `X ↦ (B - A)^{1/2} X (B - A)^{1/2} + A` is an order
isomorphism from `[0, I]` onto `[A, B]`. -/
@[expose] noncomputable def intervalAffineOrderIso {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) :
    Set.Icc (0 : SymmetricMatrix n) 1 ≃o Set.Icc A B where
  toFun X :=
    ⟨symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) X.1 + A,
      intervalAffineFwd_mem hAB X⟩
  invFun Y :=
    ⟨symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))⁻¹ (Y.1 - A),
      intervalAffineInv_mem hAB Y⟩
  left_inv := intervalAffine_left_inv hAB
  right_inv := intervalAffine_right_inv hAB
  map_rel_iff' {X Y} := by
    have hBA : StrictlyLoewnerLT 0 (B - A) := by
      simpa [strictlyLoewnerLT_iff] using strictlyLoewnerLT_iff.mp hAB
    have hR_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hBA
    change symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) X.1 + A ≤
      symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) Y.1 + A ↔
      X.1 ≤ Y.1
    rw [add_le_add_iff_right, symmConj_le_iff_of_isUnit hR_unit]

/-- For `A < B`, the affine congruence map `X ↦ (B - A)^{1/2} X (B - A)^{1/2} + A` is a
homeomorphism from `[0, I]` onto `[A, B]`. -/
@[expose] noncomputable def intervalAffineHomeo {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) :
    Set.Icc (0 : SymmetricMatrix n) 1 ≃ₜ Set.Icc A B where
  toEquiv := (intervalAffineOrderIso hAB).toEquiv
  continuous_toFun := by
    let R := CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
    exact Continuous.subtype_mk
      (((continuous_symmConj R).comp continuous_subtype_val).add continuous_const) _
  continuous_invFun := by
    let R := CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
    exact Continuous.subtype_mk
      ((continuous_symmConj R⁻¹).comp (continuous_subtype_val.sub continuous_const)) _

@[simp]
theorem coe_intervalAffineOrderIso {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    ((intervalAffineOrderIso hAB X : Set.Icc A B) : SymmetricMatrix n) =
      symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) X.1 + A :=
  rfl

@[simp]
theorem coe_intervalAffineOrderIso_symm {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (Y : Set.Icc A B) :
    (((intervalAffineOrderIso hAB).symm Y : Set.Icc (0 : SymmetricMatrix n) 1) :
      SymmetricMatrix n) =
      symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))⁻¹
        (Y.1 - A) :=
  rfl

@[simp]
theorem coe_intervalAffineHomeo {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    ((intervalAffineHomeo hAB X : Set.Icc A B) : SymmetricMatrix n) =
      symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) X.1 + A :=
  rfl

@[simp]
theorem coe_intervalAffineHomeo_symm {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (Y : Set.Icc A B) :
    (((intervalAffineHomeo hAB).symm Y : Set.Icc (0 : SymmetricMatrix n) 1) :
      SymmetricMatrix n) =
      symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ))⁻¹
        (Y.1 - A) :=
  rfl

theorem intervalAffineHomeo_eq_orderIso {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    intervalAffineHomeo hAB X = intervalAffineOrderIso hAB X :=
  rfl

theorem intervalAffineHomeo_symm_eq_orderIso {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (Y : Set.Icc A B) :
    (intervalAffineHomeo hAB).symm Y = (intervalAffineOrderIso hAB).symm Y :=
  rfl

@[simp]
theorem intervalAffineHomeo_zero {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) :
    intervalAffineHomeo hAB ⟨0, zero_mem_Icc_zero_one⟩ = ⟨A, Set.left_mem_Icc.mpr hAB.le⟩ := by
  apply Subtype.ext; simp

@[simp]
theorem intervalAffineHomeo_one {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) :
    intervalAffineHomeo hAB ⟨1, one_mem_Icc_zero_one⟩ = ⟨B, Set.right_mem_Icc.mpr hAB.le⟩ := by
  have hBA : StrictlyLoewnerLT 0 (B - A) := by
    simpa [strictlyLoewnerLT_iff] using strictlyLoewnerLT_iff.mp hAB
  have hR1 := symmConj_cfcSqrt_one hBA
  apply Subtype.ext
  rw [coe_intervalAffineHomeo]
  change symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)) 1 + A = B
  rw [hR1, sub_add_cancel]

theorem intervalAffineHomeo_mem_openMatrixInterval_iff {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    (intervalAffineHomeo hAB X : SymmetricMatrix n) ∈ OpenMatrixInterval A B ↔
      X.1 ∈ OpenMatrixInterval 0 1 := by
  have hBA : StrictlyLoewnerLT 0 (B - A) := by
    simpa [strictlyLoewnerLT_iff] using strictlyLoewnerLT_iff.mp hAB
  have hR_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hBA
  have hR1 := symmConj_cfcSqrt_one hBA
  let R := CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
  rw [mem_openMatrixInterval_iff, mem_openMatrixInterval_iff, coe_intervalAffineHomeo]
  have h1 : StrictlyLoewnerLT A (symmConj R X.1 + A) ↔ StrictlyLoewnerLT 0 X.1 := by
    calc StrictlyLoewnerLT A (symmConj R X.1 + A)
      _ ↔ StrictlyLoewnerLT (symmConj R 0) (symmConj R X.1) := by
          simp [strictlyLoewnerLT_iff]
      _ ↔ StrictlyLoewnerLT 0 X.1 := symmConj_strictlyLoewnerLT_iff_of_isUnit hR_unit 0 X.1
  have h2 : StrictlyLoewnerLT (symmConj R X.1 + A) B ↔ StrictlyLoewnerLT X.1 1 := by
    have hB : symmConj R 1 + A = B := by rw [hR1, sub_add_cancel]
    calc StrictlyLoewnerLT (symmConj R X.1 + A) B
      _ ↔ StrictlyLoewnerLT (symmConj R X.1 + A) (symmConj R 1 + A) := by rw [hB]
      _ ↔ StrictlyLoewnerLT (symmConj R X.1) (symmConj R 1) := by
          simp [strictlyLoewnerLT_iff, add_sub_add_right_eq_sub]
      _ ↔ StrictlyLoewnerLT X.1 1 := symmConj_strictlyLoewnerLT_iff_of_isUnit hR_unit X.1 1
  exact and_congr h1 h2

/-- **Corollary `verc2`**: Let `n ≥ 2` and `A < B` in `S_n`. Every order embedding
`φ : [A, B] → S_n` continuous at `A` and `B` is continuous on `[A, B]`. -/
theorem corollary_verc2 {n : ℕ} (hn : 2 ≤ n)
    {A B : SymmetricMatrix n} (hAB : StrictlyLoewnerLT A B)
    {φ : Set.Icc A B → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc A B) φ)
    (hcontA : ContinuousAt φ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩)
    (hcontB : ContinuousAt φ ⟨B, Set.right_mem_Icc.mpr hAB.le⟩) :
    Continuous φ := by
  let ψ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n :=
    φ ∘ intervalAffineHomeo hAB
  have hψ_emb : IsOrderEmbeddingOn (Set.Icc 0 1) ψ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [ψ, Function.comp_apply]
    have h1 := (intervalAffineOrderIso hAB).map_rel_iff (a := X) (b := Y)
    have h2 := isOrderEmbeddingOn_iff.mp hφ (intervalAffineHomeo hAB X) (intervalAffineHomeo hAB Y)
    exact h1.symm.trans h2
  have hψ_cont0 : ContinuousAt ψ ⟨0, zero_mem_Icc_zero_one⟩ :=
    ((intervalAffineHomeo_zero hAB).symm ▸ hcontA).comp
      (intervalAffineHomeo hAB).continuous.continuousAt
  have hψ_cont1 : ContinuousAt ψ ⟨1, one_mem_Icc_zero_one⟩ :=
    ((intervalAffineHomeo_one hAB).symm ▸ hcontB).comp
      (intervalAffineHomeo hAB).continuous.continuousAt
  have hψ_cont : Continuous ψ := corollary_verc hn hψ_emb hψ_cont0 hψ_cont1
  have hφ_eq : φ = ψ ∘ (intervalAffineHomeo hAB).symm := by
    ext Y; simp [ψ]
  rw [hφ_eq]
  exact hψ_cont.comp (intervalAffineHomeo hAB).symm.continuous

/-- **Proposition `aqaq`**: Every order embedding `φ : U → S_n` on a matrix domain `U ⊆ S_n`
(`n ≥ 2`) is continuous. -/
theorem proposition_aqaq {n : ℕ} (hn : 2 ≤ n)
    {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U)
    {φ : U → SymmetricMatrix n} (hφ : IsOrderEmbeddingOn U φ) :
    Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro X₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU.isOpen X₀.1 X₀.2
  let L : SymmetricMatrix n := X₀.1 - ε • 1
  let R : SymmetricMatrix n := X₀.1 + ε • 1
  have hLR_sub : OpenMatrixInterval L R ⊆ U := fun Y hY ↦ hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    exact (mem_openMatrixInterval_smul_one_iff hε).mp hY)
  let τFun : SymmetricMatrix n → SymmetricMatrix n := fun Z ↦ (2 * ε) • Z + L
  have hτ_mem : ∀ Z ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1,
      τFun Z ∈ OpenMatrixInterval L R := fun Z hZ ↦ by
    rw [mem_openMatrixInterval_iff] at hZ ⊢
    refine ⟨?_, ?_⟩
    · have h0 : StrictlyLoewnerLT (0 : SymmetricMatrix n) ((2 * ε) • Z) := by
        simpa using hZ.1.smul_pos (by positivity : 0 < 2 * ε)
      simpa [τFun, add_comm] using h0.add_left L
    · have h1 : StrictlyLoewnerLT ((2 * ε) • Z) ((2 * ε) • 1) :=
        hZ.2.smul_pos (by positivity : 0 < 2 * ε)
      have hR_eq : (2 * ε) • (1 : SymmetricMatrix n) + L = R := by
        apply ext_symm; ext i j; simp [L, R]; ring
      simpa [τFun, hR_eq] using h1.add_right L
  let σFun : SymmetricMatrix n → SymmetricMatrix n := fun Y ↦ (2 * ε)⁻¹ • (Y - L)
  have hσ_mem : ∀ Y ∈ OpenMatrixInterval L R,
      σFun Y ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := fun Y hY ↦ by
    rw [mem_openMatrixInterval_iff] at hY ⊢
    refine ⟨?_, ?_⟩
    · have h0 : StrictlyLoewnerLT (0 : SymmetricMatrix n) (Y - L) := by
        simpa [strictlyLoewnerLT_iff] using strictlyLoewnerLT_iff.mp hY.1
      simpa [σFun] using h0.smul_pos (by positivity : 0 < (2 * ε)⁻¹)
    · have hR_eq : R - L = (2 * ε) • (1 : SymmetricMatrix n) := by
        apply ext_symm; ext i j; simp [L, R]; ring
      have h1 : StrictlyLoewnerLT (Y - L) ((2 * ε) • 1) := by
        rw [← hR_eq]; simpa [strictlyLoewnerLT_iff] using strictlyLoewnerLT_iff.mp hY.2
      have h2 := h1.smul_pos (by positivity : 0 < (2 * ε)⁻¹)
      have h_eq : (2 * ε)⁻¹ • ((2 * ε) • (1 : SymmetricMatrix n)) = 1 := by
        rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rwa [h_eq] at h2
  have hτ_cont : Continuous
      (fun Z : OpenMatrixInterval (0 : SymmetricMatrix n) 1 ↦
        (⟨τFun Z.1, hτ_mem Z.1 Z.2⟩ : OpenMatrixInterval L R)) := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const : Continuous fun _ : OpenMatrixInterval 0 1 ↦ 2 * ε).smul
      continuous_subtype_val).add continuous_const
  have hσ_cont : Continuous
      (fun Y : OpenMatrixInterval L R ↦
        (⟨σFun Y.1, hσ_mem Y.1 Y.2⟩ : OpenMatrixInterval (0 : SymmetricMatrix n) 1)) := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const : Continuous fun _ : OpenMatrixInterval L R ↦ (2 * ε)⁻¹).smul
      (continuous_subtype_val.sub continuous_const)
  let τHomeo : OpenMatrixInterval (0 : SymmetricMatrix n) 1 ≃ₜ OpenMatrixInterval L R :=
    { toFun := fun Z ↦ ⟨τFun Z.1, hτ_mem Z.1 Z.2⟩
      invFun := fun Y ↦ ⟨σFun Y.1, hσ_mem Y.1 Y.2⟩
      left_inv := fun Z ↦ Subtype.ext (by
        dsimp only [σFun, τFun]
        rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (by positivity), one_smul])
      right_inv := fun Y ↦ Subtype.ext (by
        dsimp only [τFun, σFun]
        rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, sub_add_cancel])
      continuous_toFun := hτ_cont
      continuous_invFun := hσ_cont }
  let τ : OpenMatrixInterval (0 : SymmetricMatrix n) 1 → U :=
    fun Z ↦ ⟨(τHomeo Z).1, hLR_sub (τHomeo Z).2⟩
  have hτ_emb : IsOrderEmbeddingOn (OpenMatrixInterval (0 : SymmetricMatrix n) 1) (φ ∘ τ) := by
    rw [isOrderEmbeddingOn_iff]; intro Z₁ Z₂
    dsimp only [Function.comp_apply]
    rw [← isOrderEmbeddingOn_iff.mp hφ (τ Z₁) (τ Z₂)]
    change Z₁.1 ≤ Z₂.1 ↔ (2 * ε) • Z₁.1 + L ≤ (2 * ε) • Z₂.1 + L
    rw [add_le_add_iff_right, symm_le_iff, symm_le_iff]
    have hsmul : (((2 * ε) • Z₂.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
        ((2 * ε) • Z₁.1 : SymmetricMatrix n) =
        (2 * ε) • ((Z₂.1 : Matrix (Fin n) (Fin n) ℝ) - Z₁.1) := by
      rw [coe_smul_symm, coe_smul_symm, smul_sub]
    rw [hsmul]
    refine ⟨fun h ↦ h.smul (by positivity), fun h ↦ ?_⟩
    have h' := h.smul (by positivity : 0 ≤ (2 * ε)⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h'
  have hcount := lemma_automcont hτ_emb
  obtain ⟨t₁, ht₁_cont, ht₁_Ioo⟩ :=
    exists_mem_dense_Ioo' hcount le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨t₂, ht₂_cont, ht₂_Ioo⟩ :=
    exists_mem_dense_Ioo' hcount (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      le_rfl
  obtain ⟨ht₁_01, hcont_t₁⟩ := ht₁_cont
  obtain ⟨ht₂_01, hcont_t₂⟩ := ht₂_cont
  let A_pt : U := τ (scalarIntervalPt ⟨t₁, ht₁_01⟩)
  let B_pt : U := τ (scalarIntervalPt ⟨t₂, ht₂_01⟩)
  let A : SymmetricMatrix n := A_pt.1
  let B : SymmetricMatrix n := B_pt.1
  have hAX₀ : StrictlyLoewnerLT A X₀.1 := by
    have hdiff : (X₀.1 : Matrix (Fin n) (Fin n) ℝ) - A = ((1 - 2 * t₁) * ε) • 1 := by
      change ((X₀.1 - ((2 * ε) • (scalarIntervalPt ⟨t₁, ht₁_01⟩).1 + L) :
        SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = _
      rw [coe_scalarIntervalPt]
      ext i j; simp [L]; ring
    rw [strictlyLoewnerLT_iff, hdiff]
    exact Matrix.PosDef.one.smul (mul_pos (by linarith [ht₁_Ioo.2]) hε)
  have hX₀B : StrictlyLoewnerLT X₀.1 B := by
    have hdiff : (B : Matrix (Fin n) (Fin n) ℝ) - X₀.1 = ((2 * t₂ - 1) * ε) • 1 := by
      change ((((2 * ε) • (scalarIntervalPt ⟨t₂, ht₂_01⟩).1 + L) - X₀.1 :
        SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = _
      rw [coe_scalarIntervalPt]
      ext i j; simp [L]; ring
    rw [strictlyLoewnerLT_iff, hdiff]
    exact Matrix.PosDef.one.smul (mul_pos (by linarith [ht₂_Ioo.1]) hε)
  have hAB : StrictlyLoewnerLT A B := hAX₀.trans hX₀B
  have hIcc_AB : Set.Icc A B ⊆ U := fun Y hY ↦ by
    have hLA : StrictlyLoewnerLT L A := (τHomeo (scalarIntervalPt ⟨t₁, ht₁_01⟩)).2.1
    have hBR : StrictlyLoewnerLT B R := (τHomeo (scalarIntervalPt ⟨t₂, ht₂_01⟩)).2.2
    exact hLR_sub ⟨hLA.trans_le hY.1, StrictlyLoewnerLT.le_trans hY.2 hBR⟩
  let φ_AB : Set.Icc A B → SymmetricMatrix n := fun Y ↦ φ ⟨Y.1, hIcc_AB Y.2⟩
  have hφ_AB_emb : IsOrderEmbeddingOn (Set.Icc A B) φ_AB := by
    rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂
    exact isOrderEmbeddingOn_iff.mp hφ ⟨Y₁.1, hIcc_AB Y₁.2⟩ ⟨Y₂.1, hIcc_AB Y₂.2⟩
  have hcont_at_pt : ∀ {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1),
      ContinuousAt (φ ∘ τ) (scalarIntervalPt ⟨t, ht⟩) →
      ContinuousAt φ (τ (scalarIntervalPt ⟨t, ht⟩)) := fun {t} ht hct ↦ by
    let φ_LR : OpenMatrixInterval L R → SymmetricMatrix n := fun Y ↦ φ ⟨Y.1, hLR_sub Y.2⟩
    have hφ_LR_eq : φ_LR = (φ ∘ τ) ∘ τHomeo.symm := by
      ext Y; simp [φ_LR, τ]
    have hcont_LR : ContinuousAt φ_LR (τHomeo (scalarIntervalPt ⟨t, ht⟩)) := by
      rw [hφ_LR_eq]
      have hsymm_eq : τHomeo.symm (τHomeo (scalarIntervalPt ⟨t, ht⟩)) =
          scalarIntervalPt ⟨t, ht⟩ := τHomeo.left_inv _
      exact (hsymm_eq ▸ hct).comp τHomeo.symm.continuous.continuousAt
    exact continuousAt_of_open_subtype_eq (OpenMatrixInterval L R) U
      (isOpen_openMatrixInterval L R) φ φ_LR (fun _ _ _ ↦ rfl)
      (τHomeo (scalarIntervalPt ⟨t, ht⟩)).2 (τ (scalarIntervalPt ⟨t, ht⟩)).2 hcont_LR
  have hcontA_U : ContinuousAt φ A_pt := hcont_at_pt ht₁_01 hcont_t₁
  have hcontB_U : ContinuousAt φ B_pt := hcont_at_pt ht₂_01 hcont_t₂
  have hcont_incl : Continuous (fun Y : Set.Icc A B ↦ (⟨Y.1, hIcc_AB Y.2⟩ : U)) :=
    Continuous.subtype_mk continuous_subtype_val _
  have hcontA : ContinuousAt φ_AB ⟨A, Set.left_mem_Icc.mpr hAB.le⟩ :=
    hcontA_U.comp hcont_incl.continuousAt
  have hcontB : ContinuousAt φ_AB ⟨B, Set.right_mem_Icc.mpr hAB.le⟩ :=
    hcontB_U.comp hcont_incl.continuousAt
  have hφ_AB_cont : Continuous φ_AB := corollary_verc2 hn hAB hφ_AB_emb hcontA hcontB
  let φ_openAB : OpenMatrixInterval A B → SymmetricMatrix n :=
    fun Y ↦ φ_AB ⟨Y.1, openMatrixInterval_subset_Icc A B Y.2⟩
  have hcont_openAB : ContinuousAt φ_openAB ⟨X₀.1, hAX₀, hX₀B⟩ :=
    (hφ_AB_cont.comp (Continuous.subtype_mk continuous_subtype_val _)).continuousAt
  exact continuousAt_of_open_subtype_eq (OpenMatrixInterval A B) U
    (isOpen_openMatrixInterval A B) φ φ_openAB (fun _ _ _ ↦ rfl)
    ⟨hAX₀, hX₀B⟩ X₀.2 hcont_openAB

end IntervalAffineAndContinuity

end Papers.arxiv_2606_20126
