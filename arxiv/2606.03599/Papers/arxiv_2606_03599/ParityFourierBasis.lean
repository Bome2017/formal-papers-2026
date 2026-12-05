module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03599.ParityBlocking
public import Papers.arxiv_2606_03599.ParityFourierOrbits

/-!
# Parity-Block Fourier Bases on Even 3D Grids

Formalization of parity folding vectors `f_r^{(σ)}`, folding matrices `F_σ`, orthonormal
parity-block Fourier bases `T_σ = T * F_σ`, completeness and subspace range of `I₃ ⊗ₖ T_σ`, and
specialization of the parity-blocked generalized eigenvalue equivalence and determinant
factorization to `Q_σ = I₃ ⊗ₖ T_σ`.

## Main declarations

- `Papers.arxiv_2606_03599.foldingVec`, `Papers.arxiv_2606_03599.foldingMat`,
  `Papers.arxiv_2606_03599.blockFourierBasis`,
  `Papers.arxiv_2606_03599.foldingMat_conjTranspose_mul_self`,
  `Papers.arxiv_2606_03599.foldingMat_conjTranspose_mul_of_ne`,
  `Papers.arxiv_2606_03599.sum_foldingMat_mul_conjTranspose`,
  `Papers.arxiv_2606_03599.blockFourierBasis_conjTranspose_mul_self`,
  `Papers.arxiv_2606_03599.blockFourierBasis_conjTranspose_mul_of_ne`,
  `Papers.arxiv_2606_03599.sum_blockFourierBasis_mul_conjTranspose`,
  `Papers.arxiv_2606_03599.parityOp12_mul_blockFourierBasis`,
  `Papers.arxiv_2606_03599.parityOp13_mul_blockFourierBasis`,
  `Papers.arxiv_2606_03599.one_kronecker_blockFourierBasis_conjTranspose_mul_self`,
  `Papers.arxiv_2606_03599.range_mulVecLin_one_kronecker_blockFourierBasis`,
  `Papers.arxiv_2606_03599.blockFourierBasis_reduced_gep_iff`,
  `Papers.arxiv_2606_03599.det_sub_smul_eq_prod_blockFourierBasis_det`,
  `Papers.arxiv_2606_03599.exists_generalizedEigenpair_iff_exists_blockFourierBasis`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 5.2, with Section 4 parity block
  reduction (`\label{eq:V_sigma_main}`–`\label{eq:reduced_eig_main}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker

section FoldingBasis
variable {n₁ n₂ n₃ : ℕ} [NeZero n₁] [NeZero n₂] [NeZero n₃]

/-- Parity folding vector `f_r^{(σ)}` supported on `parityOrbit r` with normalization `1 / 2`. -/
noncomputable def foldingVec (σ : ParityPair) (r : Grid3D n₁ n₂ n₃) : Grid3D n₁ n₂ n₃ → ℂ :=
  fun m ↦ (1 / 2 : ℂ) * ((if m = r then 1 else 0) +
    σ.1.toSign * (if m = halfShift12 n₁ n₂ n₃ r then 1 else 0) +
    σ.2.toSign * (if m = halfShift13 n₁ n₂ n₃ r then 1 else 0) +
    (σ.1.toSign * σ.2.toSign) * (if m = halfShift23 n₁ n₂ n₃ r then 1 else 0))
/-- Definitional unfolding of `foldingVec`. -/
lemma foldingVec_def (σ : ParityPair) (r : Grid3D n₁ n₂ n₃) : foldingVec σ r = fun m ↦
    (1 / 2 : ℂ) * ((if m = r then 1 else 0) +
      σ.1.toSign * (if m = halfShift12 n₁ n₂ n₃ r then 1 else 0) +
      σ.2.toSign * (if m = halfShift13 n₁ n₂ n₃ r then 1 else 0) +
      (σ.1.toSign * σ.2.toSign) * (if m = halfShift23 n₁ n₂ n₃ r then 1 else 0)) := by rfl
/-- Entrywise evaluation of `foldingVec`. -/
@[simp] lemma foldingVec_apply (σ : ParityPair) (r m : Grid3D n₁ n₂ n₃) :
    foldingVec σ r m = (1 / 2 : ℂ) * ((if m = r then 1 else 0) +
      σ.1.toSign * (if m = halfShift12 n₁ n₂ n₃ r then 1 else 0) +
      σ.2.toSign * (if m = halfShift13 n₁ n₂ n₃ r then 1 else 0) +
      (σ.1.toSign * σ.2.toSign) * (if m = halfShift23 n₁ n₂ n₃ r then 1 else 0)) := by rfl

private lemma foldingVec_eq_zero_of_not_mem (σ : ParityPair) {r m : Grid3D n₁ n₂ n₃}
    (hm : m ∉ parityOrbit r) : foldingVec σ r m = 0 := by
  rw [mem_parityOrbit_iff, not_or, not_or, not_or] at hm
  rw [foldingVec_apply]
  simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, ↓reduceIte]; ring

private lemma foldingVec_self (hn₁ : Even n₁) (hn₂ : Even n₂) (σ : ParityPair)
    (r : Grid3D n₁ n₂ n₃) : foldingVec σ r r = 1 / 2 := by
  obtain ⟨h01, h02, h03, _, _, _⟩ := parityOrbit_pairwise_ne hn₁ hn₂ r
  rw [foldingVec_apply]
  simp only [↓reduceIte, h01, h02, h03]; ring

private lemma foldingVec_halfShift12 (hn₁ : Even n₁) (hn₂ : Even n₂) (σ : ParityPair)
    (r : Grid3D n₁ n₂ n₃) :
    foldingVec σ r (halfShift12 n₁ n₂ n₃ r) = (1 / 2 : ℂ) * σ.1.toSign := by
  obtain ⟨h01, _, _, h12, h13, _⟩ := parityOrbit_pairwise_ne hn₁ hn₂ r
  rw [foldingVec_apply]
  simp only [h01.symm, ↓reduceIte, h12, h13]; ring

private lemma foldingVec_halfShift13 (hn₁ : Even n₁) (hn₂ : Even n₂) (σ : ParityPair)
    (r : Grid3D n₁ n₂ n₃) :
    foldingVec σ r (halfShift13 n₁ n₂ n₃ r) = (1 / 2 : ℂ) * σ.2.toSign := by
  obtain ⟨_, h02, _, h12, _, h23⟩ := parityOrbit_pairwise_ne hn₁ hn₂ r
  rw [foldingVec_apply]
  simp only [h02.symm, h12.symm, ↓reduceIte, h23]; ring

private lemma foldingVec_halfShift23 (hn₁ : Even n₁) (hn₂ : Even n₂) (σ : ParityPair)
    (r : Grid3D n₁ n₂ n₃) :
    foldingVec σ r (halfShift23 n₁ n₂ n₃ r) = (1 / 2 : ℂ) * (σ.1.toSign * σ.2.toSign) := by
  obtain ⟨_, _, h03, _, h13, h23⟩ := parityOrbit_pairwise_ne hn₁ hn₂ r
  rw [foldingVec_apply]
  simp only [h03.symm, h13.symm, h23.symm, ↓reduceIte]; ring

private lemma star_toSign (a : ParityLabel) : star a.toSign = a.toSign := by cases a <;> simp
private lemma toSign_mul_self (a : ParityLabel) : a.toSign * a.toSign = 1 := by cases a <;> simp
private lemma toSign_mul_of_ne {a b : ParityLabel} (hab : a ≠ b) : a.toSign * b.toSign = -1 := by
  cases a <;> cases b <;> simp_all

private lemma foldingVec_halfShift12_arg (hn₁ : Even n₁) (hn₂ : Even n₂) (σ : ParityPair)
    (r m : Grid3D n₁ n₂ n₃) :
    foldingVec σ r (halfShift12 n₁ n₂ n₃ m) = σ.1.toSign * foldingVec σ r m := by
  have heq : ∀ x y : Grid3D n₁ n₂ n₃, halfShift12 n₁ n₂ n₃ x = y ↔ x = halfShift12 n₁ n₂ n₃ y :=
    fun x y ↦ ⟨fun h ↦ by rw [← h, halfShift12_invol hn₁ hn₂],
      fun h ↦ by rw [h, halfShift12_invol hn₁ hn₂]⟩
  simp only [foldingVec_apply, heq]
  have h12 : halfShift12 n₁ n₂ n₃ (halfShift12 n₁ n₂ n₃ r) = r := halfShift12_invol hn₁ hn₂ r
  have h13 : halfShift12 n₁ n₂ n₃ (halfShift13 n₁ n₂ n₃ r) = halfShift23 n₁ n₂ n₃ r := by
    have hfin : ∀ {p : ℕ} [NeZero p] (hp : Even p) (a : Fin p),
        a + Fin.ofNat p (p / 2) + Fin.ofNat p (p / 2) = a := fun {p} _ hp a ↦ by
      have hh := halfShift12_invol hp hp ((⟨0, Nat.zero_lt_of_ne_zero (NeZero.ne p)⟩, (a, a)) :
        Grid3D p p p)
      rw [halfShift12_apply, halfShift12_apply] at hh
      exact congrArg (fun x ↦ x.2.2) hh
    simp only [halfShift12_apply, halfShift13_apply, halfShift23_apply, hfin hn₁]
  have h23 : halfShift12 n₁ n₂ n₃ (halfShift23 n₁ n₂ n₃ r) = halfShift13 n₁ n₂ n₃ r := by
    rw [← h13, halfShift12_invol hn₁ hn₂]
  rw [h12, h13, h23]
  cases σ.1 <;> simp only [ParityLabel.toSign_pos, ParityLabel.toSign_neg] <;> ring

private lemma foldingVec_halfShift13_arg (hn₁ : Even n₁) (hn₃ : Even n₃) (σ : ParityPair)
    (r m : Grid3D n₁ n₂ n₃) :
    foldingVec σ r (halfShift13 n₁ n₂ n₃ m) = σ.2.toSign * foldingVec σ r m := by
  have heq : ∀ x y : Grid3D n₁ n₂ n₃, halfShift13 n₁ n₂ n₃ x = y ↔ x = halfShift13 n₁ n₂ n₃ y :=
    fun x y ↦ ⟨fun h ↦ by rw [← h, halfShift13_invol hn₁ hn₃],
      fun h ↦ by rw [h, halfShift13_invol hn₁ hn₃]⟩
  simp only [foldingVec_apply, heq]
  have h13 : halfShift13 n₁ n₂ n₃ (halfShift13 n₁ n₂ n₃ r) = r := halfShift13_invol hn₁ hn₃ r
  have h12 : halfShift13 n₁ n₂ n₃ (halfShift12 n₁ n₂ n₃ r) = halfShift23 n₁ n₂ n₃ r := by
    have hfin : ∀ {p : ℕ} [NeZero p] (hp : Even p) (a : Fin p),
        a + Fin.ofNat p (p / 2) + Fin.ofNat p (p / 2) = a := fun {p} _ hp a ↦ by
      have hh := halfShift12_invol hp hp ((⟨0, Nat.zero_lt_of_ne_zero (NeZero.ne p)⟩, (a, a)) :
        Grid3D p p p)
      rw [halfShift12_apply, halfShift12_apply] at hh
      exact congrArg (fun x ↦ x.2.2) hh
    simp only [halfShift13_apply, halfShift12_apply, halfShift23_apply, hfin hn₁]
  have h23 : halfShift13 n₁ n₂ n₃ (halfShift23 n₁ n₂ n₃ r) = halfShift12 n₁ n₂ n₃ r := by
    rw [← h12, halfShift13_invol hn₁ hn₃]
  rw [h12, h13, h23]
  cases σ.2 <;> simp only [ParityLabel.toSign_pos, ParityLabel.toSign_neg] <;> ring

/-- Parity folding matrix `F_σ ∈ ℂ^{n × |R|}` whose columns are `foldingVec σ r` for `r ∈ R`. -/
noncomputable def foldingMat (R : Finset (Grid3D n₁ n₂ n₃)) (σ : ParityPair) :
    Matrix (Grid3D n₁ n₂ n₃) R ℂ := Matrix.of fun m r ↦ foldingVec σ r.1 m
/-- Definitional unfolding of `foldingMat`. -/
lemma foldingMat_def (R : Finset (Grid3D n₁ n₂ n₃)) (σ : ParityPair) :
    foldingMat R σ = Matrix.of fun m r ↦ foldingVec σ r.1 m := by rfl
/-- Entrywise evaluation of `foldingMat`. -/
@[simp] lemma foldingMat_apply (R : Finset (Grid3D n₁ n₂ n₃)) (σ : ParityPair)
    (m : Grid3D n₁ n₂ n₃) (r : R) : foldingMat R σ m r = foldingVec σ r.1 m := by rfl

/-- Parity-block Fourier basis matrix `T_σ := T * F_σ ∈ ℂ^{n × |R|}`. -/
noncomputable def blockFourierBasis (φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃))
    (σ : ParityPair) : Matrix (Grid3D n₁ n₂ n₃) R ℂ := blochDFT3D n₁ n₂ n₃ φ * foldingMat R σ
/-- Definitional unfolding of `blockFourierBasis`. -/
lemma blockFourierBasis_def (φ : Fin 3 → ℝ) (R : Finset (Grid3D n₁ n₂ n₃)) (σ : ParityPair) :
    blockFourierBasis φ R σ = blochDFT3D n₁ n₂ n₃ φ * foldingMat R σ := by rfl

private lemma sum_star_foldingVec_mul_self (hn₁ : Even n₁) (hn₂ : Even n₂) (σ σ' : ParityPair)
    (r : Grid3D n₁ n₂ n₃) : ∑ m : Grid3D n₁ n₂ n₃, star (foldingVec σ r m) * foldingVec σ' r m =
      (1 / 4 : ℂ) * (1 + σ.1.toSign * σ'.1.toSign) * (1 + σ.2.toSign * σ'.2.toSign) := by
  rw [← Finset.sum_subset (Finset.subset_univ (parityOrbit r))
    (fun m _ hm ↦ by rw [foldingVec_eq_zero_of_not_mem σ hm, star_zero, zero_mul])]
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := parityOrbit_pairwise_ne hn₁ hn₂ r
  rw [parityOrbit_def, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · rw [foldingVec_self hn₁ hn₂, foldingVec_self hn₁ hn₂, foldingVec_halfShift12 hn₁ hn₂,
      foldingVec_halfShift12 hn₁ hn₂, foldingVec_halfShift13 hn₁ hn₂,
      foldingVec_halfShift13 hn₁ hn₂, foldingVec_halfShift23 hn₁ hn₂,
      foldingVec_halfShift23 hn₁ hn₂]
    simp only [star_mul', star_toSign, show star (1 / 2 : ℂ) = 1 / 2 by norm_num]; ring
  · simp only [Finset.mem_singleton]; exact h23
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02, h03⟩

private lemma foldingMat_conjTranspose_mul_eq (hn₁ : Even n₁) (hn₂ : Even n₂)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (σ σ' : ParityPair) :
    (foldingMat R σ)ᴴ * foldingMat R σ' = if σ = σ' then 1 else 0 := by
  ext r₁ r₂; rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply, foldingMat_apply]
  by_cases hr : r₁ = r₂
  · subst hr; rw [sum_star_foldingVec_mul_self hn₁ hn₂ σ σ' r₁.1]
    by_cases hσ : σ = σ'
    · subst hσ; simp [toSign_mul_self]; norm_num
    · have hz : (1 + σ.1.toSign * σ'.1.toSign) * (1 + σ.2.toSign * σ'.2.toSign) = 0 := by
        by_cases h1 : σ.1 = σ'.1
        · rw [toSign_mul_of_ne (fun h2 ↦ hσ (Prod.ext h1 h2))]; ring
        · rw [toSign_mul_of_ne h1]; ring
      simp [hσ, mul_assoc, hz]
  · have hdisj := isQuotientRepSet_disjoint hR r₁.2 r₂.2 (fun h ↦ hr (Subtype.ext h))
    rw [Finset.sum_eq_zero fun m _ ↦ by
      by_cases hm : m ∈ parityOrbit r₁.1
      · rw [foldingVec_eq_zero_of_not_mem σ' (Finset.disjoint_left.mp hdisj hm), mul_zero]
      · rw [foldingVec_eq_zero_of_not_mem σ hm, star_zero, zero_mul]]
    split_ifs <;> simp [hr]

/-- The folding matrix `foldingMat R σ` has orthonormal columns (`F_σᴴ * F_σ = 1`). -/
theorem foldingMat_conjTranspose_mul_self (hn₁ : Even n₁) (hn₂ : Even n₂)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (σ : ParityPair) :
    (foldingMat R σ)ᴴ * foldingMat R σ = 1 := by
  simpa using foldingMat_conjTranspose_mul_eq hn₁ hn₂ hR σ σ

/-- Folding matrices for distinct parity sectors are mutually orthogonal. -/
theorem foldingMat_conjTranspose_mul_of_ne (hn₁ : Even n₁) (hn₂ : Even n₂)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) {σ σ' : ParityPair} (h : σ ≠ σ') :
    (foldingMat R σ)ᴴ * foldingMat R σ' = 0 := by
  simpa [h] using foldingMat_conjTranspose_mul_eq hn₁ hn₂ hR σ σ'

/-- The four folding-matrix projectors form a resolution of the identity on `Grid3D n₁ n₂ n₃`. -/
theorem sum_foldingMat_mul_conjTranspose (hn₁ : Even n₁) (hn₂ : Even n₂)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) :
    ∑ σ : ParityPair, foldingMat R σ * (foldingMat R σ)ᴴ = 1 := by
  ext m₁ m₂; rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, foldingMat_apply, Matrix.one_apply]
  obtain ⟨r₁, ⟨hr₁R, hm₁⟩, hr₁_uniq⟩ := (isQuotientRepSet_iff.mp hR) m₁
  simp_rw [show ∀ σ : ParityPair, ∑ r : R, foldingVec σ r.1 m₁ * star (foldingVec σ r.1 m₂) =
      foldingVec σ r₁ m₁ * star (foldingVec σ r₁ m₂) from fun σ ↦
    Finset.sum_eq_single (⟨r₁, hr₁R⟩ : R) (fun r _ hrne ↦ by
      rw [foldingVec_eq_zero_of_not_mem σ
        (fun hm' ↦ hrne (Subtype.ext (hr₁_uniq r.1 ⟨r.2, hm'⟩))), zero_mul]) (by simp)]
  by_cases hm₂ : m₂ ∈ parityOrbit r₁
  · have huniv : (Finset.univ : Finset ParityLabel) = {.pos, .neg} := by ext x; cases x <;> simp
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := parityOrbit_pairwise_ne hn₁ hn₂ r₁
    rw [Fintype.sum_prod_type]
    simp only [huniv, Finset.sum_pair (by decide : ParityLabel.pos ≠ .neg)]
    rw [mem_parityOrbit_iff] at hm₁ hm₂
    rcases hm₁ with rfl | rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl | rfl | rfl
    all_goals simp only [foldingVec_self hn₁ hn₂, foldingVec_halfShift12 hn₁ hn₂,
      foldingVec_halfShift13 hn₁ hn₂, foldingVec_halfShift23 hn₁ hn₂,
      ParityLabel.toSign_pos, ParityLabel.toSign_neg, star_mul',
      show star (1 / 2 : ℂ) = 1 / 2 by norm_num, h01, h01.symm, h02, h02.symm, h03, h03.symm,
      h12, h12.symm, h13, h13.symm, h23, h23.symm, ↓reduceIte]; norm_num
  · rw [ite_eq_right (fun heq : m₁ = m₂ ↦ hm₂ (heq ▸ hm₁))]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      rw [foldingVec_eq_zero_of_not_mem σ hm₂, star_zero, mul_zero]

/-- The block Fourier basis `T_σ` has orthonormal columns (`T_σᴴ * T_σ = 1`). -/
theorem blockFourierBasis_conjTranspose_mul_self (hn₁ : Even n₁) (hn₂ : Even n₂) (φ : Fin 3 → ℝ)
    {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (σ : ParityPair) :
    (blockFourierBasis φ R σ)ᴴ * blockFourierBasis φ R σ = 1 := by
  rw [blockFourierBasis_def, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (blochDFT3D n₁ n₂ n₃ φ)ᴴ, blochDFT3D_conjTranspose_mul_self,
    Matrix.one_mul, foldingMat_conjTranspose_mul_self hn₁ hn₂ hR σ]

/-- Block Fourier bases for distinct parity sectors are mutually orthogonal. -/
theorem blockFourierBasis_conjTranspose_mul_of_ne (hn₁ : Even n₁) (hn₂ : Even n₂)
    (φ : Fin 3 → ℝ) {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R)
    {σ σ' : ParityPair} (h : σ ≠ σ') :
    (blockFourierBasis φ R σ)ᴴ * blockFourierBasis φ R σ' = 0 := by
  rw [blockFourierBasis_def, blockFourierBasis_def, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (blochDFT3D n₁ n₂ n₃ φ)ᴴ, blochDFT3D_conjTranspose_mul_self,
    Matrix.one_mul, foldingMat_conjTranspose_mul_of_ne hn₁ hn₂ hR h]

/-- The four block Fourier projectors `T_σ * T_σᴴ` sum to the identity on `Grid3D n₁ n₂ n₃`. -/
theorem sum_blockFourierBasis_mul_conjTranspose (hn₁ : Even n₁) (hn₂ : Even n₂)
    (φ : Fin 3 → ℝ) {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) :
    ∑ σ : ParityPair, blockFourierBasis φ R σ * (blockFourierBasis φ R σ)ᴴ = 1 := by
  simp only [blockFourierBasis_def, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    ← Finset.sum_mul]
  rw [show ∑ σ : ParityPair, blochDFT3D n₁ n₂ n₃ φ * foldingMat R σ * (foldingMat R σ)ᴴ =
      blochDFT3D n₁ n₂ n₃ φ by
    simp only [Matrix.mul_assoc, ← Finset.mul_sum,
      sum_foldingMat_mul_conjTranspose hn₁ hn₂ hR, Matrix.mul_one],
    blochDFT3D_mul_conjTranspose_self]

private lemma parityOp_mul_blockFourierBasis_aux (φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (σ : ParityPair)
    (G : Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ) (e : Grid3D n₁ n₂ n₃ ≃ Grid3D n₁ n₂ n₃)
    (s : ℂ) (hG : ∀ m, G *ᵥ blochDFTFun n₁ n₂ n₃ φ m = blochDFTFun n₁ n₂ n₃ φ (e m))
    (hF : ∀ r m, foldingVec σ r (e.symm m) = s * foldingVec σ r m) :
    G * blockFourierBasis φ R σ = s • blockFourierBasis φ R σ := by
  rw [blockFourierBasis_def]; ext x r
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Finset.mul_sum]
  have hcol : ∀ m, (G * blochDFT3D n₁ n₂ n₃ φ) x m = blochDFT3D n₁ n₂ n₃ φ x (e m) := fun m ↦ by
    rw [show (G * blochDFT3D n₁ n₂ n₃ φ) x m = (G *ᵥ fun y ↦ blochDFT3D n₁ n₂ n₃ φ y m) x by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct],
      show (fun y ↦ blochDFT3D n₁ n₂ n₃ φ y m) = blochDFTFun n₁ n₂ n₃ φ m from
        funext fun y ↦ blochDFT3D_eq_blochDFTFun n₁ n₂ n₃ φ y m, hG m,
      ← blochDFT3D_eq_blochDFTFun]
  simp_rw [hcol, foldingMat_apply]; rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Equiv.apply_symm_apply, hF r.1 m]; ring

/-- Left multiplication of `T_σ` by `parityOp12` scales `T_σ` by `σ₁₂`. -/
theorem parityOp12_mul_blockFourierBasis (hn₁ : Even n₁) (hn₂ : Even n₂) (φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (σ : ParityPair) :
    parityOp12 n₁ n₂ n₃ * blockFourierBasis φ R σ = σ.1.toSign • blockFourierBasis φ R σ :=
  parityOp_mul_blockFourierBasis_aux φ R σ (parityOp12 n₁ n₂ n₃)
    ⟨halfShift12 n₁ n₂ n₃, halfShift12 n₁ n₂ n₃,
      halfShift12_invol hn₁ hn₂, halfShift12_invol hn₁ hn₂⟩
    σ.1.toSign (parityOp12_mulVec_blochDFTFun n₁ n₂ n₃ hn₁ hn₂ φ)
    (foldingVec_halfShift12_arg hn₁ hn₂ σ)

/-- Left multiplication of `T_σ` by `parityOp13` scales `T_σ` by `σ₁₃`. -/
theorem parityOp13_mul_blockFourierBasis (hn₁ : Even n₁) (hn₃ : Even n₃) (φ : Fin 3 → ℝ)
    (R : Finset (Grid3D n₁ n₂ n₃)) (σ : ParityPair) :
    parityOp13 n₁ n₂ n₃ * blockFourierBasis φ R σ = σ.2.toSign • blockFourierBasis φ R σ :=
  parityOp_mul_blockFourierBasis_aux φ R σ (parityOp13 n₁ n₂ n₃)
    ⟨halfShift13 n₁ n₂ n₃, halfShift13 n₁ n₂ n₃,
      halfShift13_invol hn₁ hn₃, halfShift13_invol hn₁ hn₃⟩
    σ.2.toSign (parityOp13_mulVec_blochDFTFun n₁ n₂ n₃ hn₁ hn₃ φ)
    (foldingVec_halfShift13_arg hn₁ hn₃ σ)

/-- The lifted block Fourier basis `I₃ ⊗ₖ T_σ` has orthonormal columns. -/
theorem one_kronecker_blockFourierBasis_conjTranspose_mul_self (hn₁ : Even n₁) (hn₂ : Even n₂)
    (φ : Fin 3 → ℝ) {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R) (σ : ParityPair) :
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ blockFourierBasis φ R σ)ᴴ *
        ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ blockFourierBasis φ R σ) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, blockFourierBasis_conjTranspose_mul_self hn₁ hn₂ φ hR σ,
    Matrix.one_kronecker_one]

/-- The columns of `I₃ ⊗ₖ T_σ` span the invariant parity subspace `paritySubspace n₁ n₂ n₃ σ`. -/
theorem range_mulVecLin_one_kronecker_blockFourierBasis (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (φ : Fin 3 → ℝ) {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R)
    (σ : ParityPair) :
    LinearMap.range (((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ blockFourierBasis φ R σ).mulVecLin) =
      paritySubspace n₁ n₂ n₃ σ := by
  let Q := fun σ' ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ blockFourierBasis φ R σ'
  have h12 : ∀ σ', velParityOp12 n₁ n₂ n₃ * Q σ' = σ'.1.toSign • Q σ' := fun σ' ↦ by
    rw [velParityOp12_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      parityOp12_mul_blockFourierBasis hn₁ hn₂ φ R σ', Matrix.kronecker_smul]
  have h13 : ∀ σ', velParityOp13 n₁ n₂ n₃ * Q σ' = σ'.2.toSign • Q σ' := fun σ' ↦ by
    rw [velParityOp13_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      parityOp13_mul_blockFourierBasis hn₁ hn₃ φ R σ', Matrix.kronecker_smul]
  ext v; rw [LinearMap.mem_range, mem_paritySubspace_iff]; simp only [Matrix.mulVecLin_apply]
  refine ⟨by rintro ⟨y, rfl⟩; exact ⟨by rw [Matrix.mulVec_mulVec, h12 σ, Matrix.smul_mulVec],
      by rw [Matrix.mulVec_mulVec, h13 σ, Matrix.smul_mulVec]⟩, ?_⟩
  rintro ⟨hv12, hv13⟩
  have hsumQ : ∑ σ' : ParityPair, Q σ' * (Q σ')ᴴ = 1 := by
    have hK : ∑ σ' : ParityPair, (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ
          (blockFourierBasis φ R σ' * (blockFourierBasis φ R σ')ᴴ) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ
          ∑ σ' : ParityPair, blockFourierBasis φ R σ' * (blockFourierBasis φ R σ')ᴴ := by
      ext ⟨u, x⟩ ⟨w, y⟩; simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]
    simp_rw [show ∀ σ' : ParityPair, Q σ' * (Q σ')ᴴ = (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ
        (blockFourierBasis φ R σ' * (blockFourierBasis φ R σ')ᴴ) from fun σ' ↦ by
      simp only [Q, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul],
      hK, sum_blockFourierBasis_mul_conjTranspose hn₁ hn₂ φ hR, Matrix.one_kronecker_one]
  have hsub : ∀ {a b : ParityLabel}, a ≠ b → a.toSign - b.toSign ≠ 0 := by
    intro a b hab; cases a <;> cases b <;> simp_all; norm_num
  have hkill : ∀ σ' : ParityPair, σ' ≠ σ → (Q σ')ᴴ *ᵥ v = 0 := fun σ' hne ↦ by
    by_cases h1 : σ'.1 = σ.1
    · have h13H : (Q σ')ᴴ * velParityOp13 n₁ n₂ n₃ = σ'.2.toSign • (Q σ')ᴴ := by
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
          (isHermitian_velParityOp13 n₁ n₂ n₃).eq, star_toSign] using
          congrArg Matrix.conjTranspose (h13 σ')
      have hd : (σ'.2.toSign - σ.2.toSign) • ((Q σ')ᴴ *ᵥ v) = 0 := by
        rw [sub_smul, ← Matrix.smul_mulVec, ← h13H, ← Matrix.mulVec_mulVec, hv13,
          Matrix.mulVec_smul, sub_self]
      exact (smul_eq_zero.mp hd).resolve_left (hsub fun h2 ↦ hne (Prod.ext h1 h2))
    · have h12H : (Q σ')ᴴ * velParityOp12 n₁ n₂ n₃ = σ'.1.toSign • (Q σ')ᴴ := by
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
          (isHermitian_velParityOp12 n₁ n₂ n₃).eq, star_toSign] using
          congrArg Matrix.conjTranspose (h12 σ')
      have hd : (σ'.1.toSign - σ.1.toSign) • ((Q σ')ᴴ *ᵥ v) = 0 := by
        rw [sub_smul, ← Matrix.smul_mulVec, ← h12H, ← Matrix.mulVec_mulVec, hv12,
          Matrix.mulVec_smul, sub_self]
      exact (smul_eq_zero.mp hd).resolve_left (hsub h1)
  have hsum_vec : ∑ σ' : ParityPair, (Q σ' * (Q σ')ᴴ) *ᵥ v = (Q σ * (Q σ)ᴴ) *ᵥ v :=
    Finset.sum_eq_single σ
      (fun σ' _ hne ↦ by rw [← Matrix.mulVec_mulVec, hkill σ' hne, Matrix.mulVec_zero])
      (fun h ↦ absurd (Finset.mem_univ σ) h)
  refine ⟨(Q σ)ᴴ *ᵥ v, ?_⟩
  calc Q σ *ᵥ ((Q σ)ᴴ *ᵥ v)
      = (Q σ * (Q σ)ᴴ) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = ∑ σ' : ParityPair, (Q σ' * (Q σ')ᴴ) *ᵥ v := hsum_vec.symm
    _ = (∑ σ' : ParityPair, Q σ' * (Q σ')ᴴ) *ᵥ v := (Matrix.sum_mulVec _ _ _).symm
    _ = v := by rw [hsumQ, Matrix.one_mulVec]

end FoldingBasis

section ParityBlockGEP
variable (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
  (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) (φ : Fin 3 → ℝ)
  {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R)
include hn₁ hn₂ hn₃ hR

/-- Direct specialization of the block-reduced generalized eigenvalue equivalence to the block
Fourier basis `Q_σ = I₃ ⊗ₖ T_σ`. -/
theorem blockFourierBasis_reduced_gep_iff (σ : ParityPair)
    {A M : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    (hAP : Commute A (parityProjector n₁ n₂ n₃ σ))
    (hMP : Commute M (parityProjector n₁ n₂ n₃ σ)) (lam : ℂ) (y : Fin 3 × R → ℂ) :
    let Q := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ blockFourierBasis φ R σ
    IsGeneralizedEigenpair (Qᴴ * A * Q) (Qᴴ * M * Q) lam y ↔
      IsGeneralizedEigenpair A M lam (Q *ᵥ y) :=
  block_reduced_gep_iff σ
    (one_kronecker_blockFourierBasis_conjTranspose_mul_self hn₁ hn₂ φ hR σ)
    (range_mulVecLin_one_kronecker_blockFourierBasis hn₁ hn₂ hn₃ φ hR σ) hAP hMP lam y

/-- Determinant factorization in the block Fourier bases `I₃ ⊗ₖ T_σ`. -/
theorem det_sub_smul_eq_prod_blockFourierBasis_det
    {A M : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    (hAP : ∀ σ, Commute A (parityProjector n₁ n₂ n₃ σ))
    (hMP : ∀ σ, Commute M (parityProjector n₁ n₂ n₃ σ)) (lam : ℂ) :
    let Q := fun σ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ blockFourierBasis φ R σ
    (A - lam • M).det =
      ∏ σ : ParityPair, ((Q σ)ᴴ * A * Q σ - lam • ((Q σ)ᴴ * M * Q σ)).det :=
  det_sub_smul_eq_prod_block_det _
    (fun σ ↦ one_kronecker_blockFourierBasis_conjTranspose_mul_self hn₁ hn₂ φ hR σ)
    (fun σ ↦ range_mulVecLin_one_kronecker_blockFourierBasis hn₁ hn₂ hn₃ φ hR σ) hAP hMP lam

/-- Spectrum recovery equivalence across the four block Fourier bases `I₃ ⊗ₖ T_σ`. -/
theorem exists_generalizedEigenpair_iff_exists_blockFourierBasis
    {A M : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    (hAP : ∀ σ, Commute A (parityProjector n₁ n₂ n₃ σ))
    (hMP : ∀ σ, Commute M (parityProjector n₁ n₂ n₃ σ)) (lam : ℂ) :
    let Q := fun σ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ blockFourierBasis φ R σ
    (∃ v : VelIdx n₁ n₂ n₃ → ℂ, IsGeneralizedEigenpair A M lam v) ↔
      ∃ σ : ParityPair, ∃ y : Fin 3 × R → ℂ,
        IsGeneralizedEigenpair ((Q σ)ᴴ * A * Q σ) ((Q σ)ᴴ * M * Q σ) lam y :=
  exists_generalizedEigenpair_iff_exists_block _
    (fun σ ↦ one_kronecker_blockFourierBasis_conjTranspose_mul_self hn₁ hn₂ φ hR σ)
    (fun σ ↦ range_mulVecLin_one_kronecker_blockFourierBasis hn₁ hn₂ hn₃ φ hR σ) hAP hMP lam
end ParityBlockGEP

end Papers.arxiv_2606_03599
