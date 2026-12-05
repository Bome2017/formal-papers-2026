module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic

import Mathlib.Data.Finset.Powerset
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Projectors, Selectors, Objectives, and Nondegeneracy for D-Optimal Placement

Core matrix and objective definitions for D-optimal sensor placement under orthogonal projector
perturbations: rank-`K` orthogonal projectors, orthonormal column bases, row and diagonal
selectors, compressed projector `C_s(S)`, information matrix `H_s(S)`, extended-real
log-determinant objectives `F_s` and `F_s^{ov}`, maximizer sets `argmaxConfig`, and undersampled
nondegeneracy.

## Main declarations

- `IsRankKOrthProj`, `IsOrthonormalBasisFor`, `isRankKOrthProj_of_isOrthonormalBasisFor`,
  `exists_isOrthonormalBasisFor`: rank-`K` real orthogonal projectors and orthonormal column bases.
- `rowSelector`, `diagSelector`, `compressedProj`, `infoMatrix`: row selection, diagonal
  projection, compressed projector `C_s(S)`, and information matrix `H_s(S)`.
- `undersampledObj`, `oversampledObj`, `undersampledObj_eq_oversampledObj_of_card_eq`:
  extended-real log-determinant objectives and boundary agreement at `m = K`.
- `argmaxConfig`, `argmaxConfig_nonempty`, `nondegenerate_undersampled`: maximizer sets and
  undersampled determinant positivity.

## Source correspondence

`ArXivPaper1_Final.tex`, Section 2.2 (`\label{subsec:setup}`):
- Orthogonal projectors and orthonormal bases (L242–244): `IsRankKOrthProj`,
  `IsOrthonormalBasisFor`, `isRankKOrthProj_of_isOrthonormalBasisFor`,
  `exists_isOrthonormalBasisFor`.
- Selectors and determinant objectives (L248–260): `rowSelector`, `diagSelector`,
  `compressedProj`, `infoMatrix`, `undersampledObj`, `oversampledObj`,
  `undersampledObj_eq_oversampledObj_of_card_eq`.
- Definition 2.3 (`\label{def:optimizers}`): `argmaxConfig`, `argmaxConfig_nonempty`.
- Lemma 2.4 (`\label{lem:nondegenerate}`): `nondegenerate_undersampled`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2610_08152

/-! ### 1. Orthogonal Projectors and Orthonormal Bases -/

section OrthProjDefs

variable {V : Type*} [Fintype V]

/-- A real square matrix `Proj : Matrix V V ℝ` is an orthogonal projector of rank `K` if it is
symmetric, idempotent, and has matrix rank `K`. -/
def IsRankKOrthProj (Proj : Matrix V V ℝ) (K : ℕ) : Prop :=
  Proj.IsSymm ∧ Proj * Proj = Proj ∧ Proj.rank = K

theorem isRankKOrthProj_def {Proj : Matrix V V ℝ} {K : ℕ} :
    IsRankKOrthProj Proj K ↔ Proj.IsSymm ∧ Proj * Proj = Proj ∧ Proj.rank = K :=
  Iff.rfl

/-- `U : Matrix V (Fin K) ℝ` is an orthonormal column basis for `Proj : Matrix V V ℝ` if
`Uᵀ * U = 1` and `U * Uᵀ = Proj`. -/
def IsOrthonormalBasisFor (Proj : Matrix V V ℝ) {K : ℕ} (U : Matrix V (Fin K) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ U * Uᵀ = Proj

theorem isOrthonormalBasisFor_def {Proj : Matrix V V ℝ} {K : ℕ} {U : Matrix V (Fin K) ℝ} :
    IsOrthonormalBasisFor Proj U ↔ Uᵀ * U = 1 ∧ U * Uᵀ = Proj :=
  Iff.rfl

/-- Any matrix `U : Matrix V (Fin K) ℝ` with orthonormal columns determines a rank-`K` orthogonal
projector `U * Uᵀ`. -/
theorem isRankKOrthProj_of_isOrthonormalBasisFor {Proj : Matrix V V ℝ} {K : ℕ}
    {U : Matrix V (Fin K) ℝ} (hU : IsOrthonormalBasisFor Proj U) :
    IsRankKOrthProj Proj K := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hU.2, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · calc Proj * Proj = (U * Uᵀ) * (U * Uᵀ) := by rw [hU.2]
      _ = U * ((Uᵀ * U) * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = Proj := by rw [hU.1, Matrix.one_mul, hU.2]
  · have hUrank : U.rank = K := by
      have h1 : K ≤ U.rank := by
        have hid : (1 : Matrix (Fin K) (Fin K) ℝ).rank = K := by simp
        conv_lhs => rw [← hid, ← hU.1]
        exact Matrix.rank_mul_le_right Uᵀ U
      exact le_antisymm (by simpa using Matrix.rank_le_card_width U) h1
    have hrank1 : K ≤ (U * Uᵀ).rank := by
      have hUt : Uᵀ * (U * Uᵀ) = Uᵀ := by
        rw [← Matrix.mul_assoc, hU.1, Matrix.one_mul]
      calc K = U.rank := hUrank.symm
        _ = Uᵀ.rank := (Matrix.rank_transpose U).symm
        _ = (Uᵀ * (U * Uᵀ)).rank := by rw [hUt]
        _ ≤ (U * Uᵀ).rank := Matrix.rank_mul_le_right Uᵀ (U * Uᵀ)
    have hrank2 : (U * Uᵀ).rank ≤ K :=
      (Matrix.rank_mul_le_left U Uᵀ).trans hUrank.le
    rw [← hU.2]
    exact le_antisymm hrank2 hrank1

end OrthProjDefs

section OrthProjSpectral

variable {V : Type*} [Fintype V]

/-- Every rank-`K` real orthogonal projector `Proj` admits an orthonormal column basis
`U : Matrix V (Fin K) ℝ` with `Uᵀ * U = 1` and `U * Uᵀ = Proj`. -/
theorem exists_isOrthonormalBasisFor {Proj : Matrix V V ℝ} {K : ℕ}
    (hProj : IsRankKOrthProj Proj K) :
    ∃ U : Matrix V (Fin K) ℝ, IsOrthonormalBasisFor Proj U := by
  classical
  rcases hProj with ⟨hsymm, hidem, hrank⟩
  have hherm : Proj.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm.eq
  let Umat : Matrix V V ℝ := (hherm.eigenvectorUnitary : Matrix V V ℝ)
  have hUunit : Umat * Umatᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hherm.eigenvectorUnitary
    simpa [Umat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using h
  have hUunit' : Umatᵀ * Umat = 1 := by
    have h := Unitary.coe_star_mul_self hherm.eigenvectorUnitary
    simpa [Umat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using h
  let d : V → ℝ := hherm.eigenvalues
  have hspec : Proj = Umat * Matrix.diagonal d * Umatᵀ := by
    have h := hherm.spectral_theorem
    simpa [Umat, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  have h01 : ∀ i : V, d i = 0 ∨ d i = 1 := by
    intro i
    have hdiag_idem : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
      have h1 : Umatᵀ * (Proj * Proj) * Umat = Umatᵀ * Proj * Umat := by rw [hidem]
      have h2 : Umatᵀ * Proj * Umat = Matrix.diagonal d := by
        calc Umatᵀ * Proj * Umat
            = (Umatᵀ * Umat) * Matrix.diagonal d * (Umatᵀ * Umat) := by
              rw [hspec]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal d := by rw [hUunit', Matrix.one_mul, Matrix.mul_one]
      have h3 : Umatᵀ * (Proj * Proj) * Umat =
          (Umatᵀ * Proj * Umat) * (Umatᵀ * Proj * Umat) := by
        calc Umatᵀ * (Proj * Proj) * Umat
            = Umatᵀ * Proj * 1 * Proj * Umat := by simp [Matrix.mul_assoc]
          _ = Umatᵀ * Proj * (Umat * Umatᵀ) * Proj * Umat := by rw [hUunit]
          _ = (Umatᵀ * Proj * Umat) * (Umatᵀ * Proj * Umat) := by simp [Matrix.mul_assoc]
      rw [h3, h2] at h1
      exact h1
    have hi := congrFun (congrFun hdiag_idem i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
    have hfac : d i * (d i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S1 : Finset V := Finset.univ.filter (fun i ↦ d i = 1)
  have hcard : S1.card = K := by
    have hrank_diag : (Matrix.diagonal d).rank = S1.card := by
      rw [Matrix.rank_diagonal]
      have heq_sub : {i : V // d i ≠ 0} ≃ S1 :=
        Equiv.subtypeEquivRight fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1]
          rcases h01 i with h0 | h1
          · simp [h0]
          · simp [h1]
      simpa using Fintype.card_congr heq_sub
    have hrank_eq : Proj.rank = (Matrix.diagonal d).rank := by
      rw [hspec]
      have hU_det : IsUnit Umat.det :=
        ⟨⟨Umat.det, Umatᵀ.det, by rw [← Matrix.det_mul, hUunit, Matrix.det_one],
          by rw [← Matrix.det_mul, hUunit', Matrix.det_one]⟩, rfl⟩
      have hUt_det : IsUnit Umatᵀ.det :=
        ⟨⟨Umatᵀ.det, Umat.det, by rw [← Matrix.det_mul, hUunit', Matrix.det_one],
          by rw [← Matrix.det_mul, hUunit, Matrix.det_one]⟩, rfl⟩
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUt_det,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU_det]
    omega
  let e : Fin K ≃ S1 := (S1.equivFin.trans (finCongr hcard)).symm
  let U : Matrix V (Fin K) ℝ := Matrix.of fun v j ↦ Umat v (e j).1
  refine ⟨U, ?_, ?_⟩
  · ext j₁ j₂
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have h := congrFun (congrFun hUunit' (e j₁).1) (e j₂).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    rw [h]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · have he : (e j₁).1 ≠ (e j₂).1 := fun hval ↦ hj (e.injective (Subtype.ext hval))
      simp [hj, he]
  · ext u v
    rw [hspec]
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    have hsum_left : ∑ j : Fin K, Umat u (e j).1 * Umat v (e j).1 =
        ∑ i ∈ S1, Umat u i * Umat v i := by
      rw [← Finset.sum_coe_sort S1 (fun i ↦ Umat u i * Umat v i)]
      exact Equiv.sum_comp e (fun x : S1 ↦ Umat u x.1 * Umat v x.1)
    rw [hsum_left]
    have hsum_right : ∑ x : V,
        (∑ x_1 : V, Umat u x_1 * if x_1 = x then d x_1 else 0) * Umat v x =
        ∑ x : V, Umat u x * d x * Umat v x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp
    rw [hsum_right, ← Finset.sum_subset (Finset.subset_univ S1)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hd1 : d x = 1 := (Finset.mem_filter.mp hx).2
      rw [hd1, mul_one]
    · intro x _ hxS1
      have hdne : d x ≠ 1 := fun h1 ↦ hxS1 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
      have hd0 : d x = 0 := (h01 x).resolve_right hdne
      simp [hd0]

/-- An orthogonal projector `Proj` is positive semidefinite. -/
theorem IsRankKOrthProj.posSemidef {Proj : Matrix V V ℝ} {K : ℕ}
    (hProj : IsRankKOrthProj Proj K) :
    Proj.PosSemidef := by
  rcases exists_isOrthonormalBasisFor hProj with ⟨U, _, rfl⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose U

/-- For an orthogonal projector `Proj`, `1 - Proj` is positive semidefinite. -/
theorem IsRankKOrthProj.one_sub_posSemidef [DecidableEq V] {Proj : Matrix V V ℝ} {K : ℕ}
    (hProj : IsRankKOrthProj Proj K) :
    (1 - Proj).PosSemidef := by
  rcases hProj with ⟨hsymm, hidem, _⟩
  have hsymm' : (1 - Proj).IsSymm := Matrix.isSymm_one.sub hsymm
  have hidem' : (1 - Proj) * (1 - Proj) = 1 - Proj := by
    calc (1 - Proj) * (1 - Proj) = 1 - Proj - Proj + Proj * Proj := by noncomm_ring
      _ = 1 - Proj := by rw [hidem]; abel
  have hself : (1 - Proj) * (1 - Proj)ᴴ = 1 - Proj := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm'.eq, hidem']
  rw [← hself]
  exact Matrix.posSemidef_self_mul_conjTranspose (1 - Proj)

end OrthProjSpectral

/-! ### 2. Row Selectors, Compressed Projector, Information Matrix, and Objectives -/

section Selectors

variable {V : Type*} [DecidableEq V]

/-- Row-selector matrix `R_S : Matrix S V ℝ` selecting rows indexed by `S : Finset V`. -/
def rowSelector (S : Finset V) : Matrix S V ℝ :=
  Matrix.of fun s v ↦ if s.1 = v then 1 else 0

theorem rowSelector_def (S : Finset V) :
    rowSelector S = Matrix.of fun s v ↦ if s.1 = v then 1 else 0 :=
  rfl

@[simp]
theorem rowSelector_apply (S : Finset V) (s : S) (v : V) :
    rowSelector S s v = if s.1 = v then 1 else 0 :=
  rfl

/-- Diagonal binary selector `D_S = R_Sᵀ * R_S : Matrix V V ℝ` with `1` on `S` and `0` outside. -/
def diagSelector (S : Finset V) : Matrix V V ℝ :=
  (rowSelector S)ᵀ * rowSelector S

theorem diagSelector_def (S : Finset V) :
    diagSelector S = (rowSelector S)ᵀ * rowSelector S :=
  rfl

@[simp]
theorem diagSelector_apply (S : Finset V) (u v : V) :
    diagSelector S u v = if u = v ∧ u ∈ S then 1 else 0 := by
  simp only [diagSelector, Matrix.mul_apply, Matrix.transpose_apply, rowSelector_apply]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, hu⟩
    rw [Finset.sum_eq_single (⟨u, hu⟩ : S)]
    · simp
    · intro x _ hx
      have hne : x.1 ≠ u := fun h ↦ hx (Subtype.ext h)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ (⟨u, hu⟩ : S))).elim
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h1 h2
    · exact (hcond ⟨h1.symm.trans h2, h1 ▸ x.2⟩).elim
    · simp
    · simp
    · simp

/-- `R_S` has orthonormal rows: `R_S * R_Sᵀ = 1`. -/
theorem rowSelector_mul_transpose [Fintype V] (S : Finset V) :
    rowSelector S * (rowSelector S)ᵀ = 1 := by
  ext s₁ s₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rowSelector_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single s₁.1]
  · by_cases h : s₁ = s₂
    · subst h; simp
    · have hne : s₁.1 ≠ s₂.1 := fun hval ↦ h (Subtype.ext hval)
      simp [h, Ne.symm hne]
  · intro v _ hv
    simp [Ne.symm hv]
  · intro hmem
    exact (hmem (Finset.mem_univ s₁.1)).elim

end Selectors

section CompressedDef

variable {V : Type*}

/-- Compressed projector `C_s(S) = (Proj_s)_{SS} = R_S Proj_s R_Sᵀ : Matrix S S ℝ`. -/
def compressedProj (Proj : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  Proj.submatrix (fun s : S ↦ s.1) (fun s : S ↦ s.1)

theorem compressedProj_def (Proj : Matrix V V ℝ) (S : Finset V) :
    compressedProj Proj S = Proj.submatrix (fun s : S ↦ s.1) (fun s : S ↦ s.1) :=
  rfl

@[simp]
theorem compressedProj_apply (Proj : Matrix V V ℝ) (S : Finset V) (s₁ s₂ : S) :
    compressedProj Proj S s₁ s₂ = Proj s₁.1 s₂.1 :=
  rfl

/-- `C_s(S)` is symmetric when `Proj` is symmetric. -/
theorem compressedProj_isSymm {Proj : Matrix V V ℝ} (hProj : Proj.IsSymm) (S : Finset V) :
    (compressedProj Proj S).IsSymm := by
  ext s₁ s₂
  simpa [compressedProj_apply] using congrFun (congrFun hProj.eq s₁.1) s₂.1

/-- `C_s(S)` is positive semidefinite when `Proj` is positive semidefinite. -/
theorem compressedProj_posSemidef {Proj : Matrix V V ℝ} (hProj : Proj.PosSemidef) (S : Finset V) :
    (compressedProj Proj S).PosSemidef :=
  hProj.submatrix (fun s : S ↦ s.1)

/-- `0 ≤ (compressedProj Proj S).det` when `Proj` is positive semidefinite. -/
theorem det_compressedProj_nonneg [DecidableEq V] {Proj : Matrix V V ℝ} (hProj : Proj.PosSemidef)
    (S : Finset V) :
    0 ≤ (compressedProj Proj S).det :=
  (compressedProj_posSemidef hProj S).det_nonneg

end CompressedDef

section Objectives

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `C_s(S) = R_S * Proj * R_Sᵀ`. -/
theorem compressedProj_eq_rowSelector_mul (Proj : Matrix V V ℝ) (S : Finset V) :
    compressedProj Proj S = rowSelector S * Proj * (rowSelector S)ᵀ := by
  ext s₁ s₂
  simp only [compressedProj_apply, Matrix.mul_apply, Matrix.transpose_apply, rowSelector_apply]
  rw [Finset.sum_eq_single s₂.1]
  · rw [Finset.sum_eq_single s₁.1]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · intro hmem
      exact (hmem (Finset.mem_univ s₁.1)).elim
  · intro v _ hv
    simp [Ne.symm hv]
  · intro hmem
    exact (hmem (Finset.mem_univ s₂.1)).elim

/-- Information matrix `H_s(S) = U_sᵀ D_S U_s : Matrix (Fin K) (Fin K) ℝ`. -/
def infoMatrix {K : ℕ} (U : Matrix V (Fin K) ℝ) (S : Finset V) : Matrix (Fin K) (Fin K) ℝ :=
  Uᵀ * diagSelector S * U

theorem infoMatrix_def {K : ℕ} (U : Matrix V (Fin K) ℝ) (S : Finset V) :
    infoMatrix U S = Uᵀ * diagSelector S * U :=
  rfl

/-- `H_s(S) = U_{s,S}ᵀ * U_{s,S}` where `U_{s,S} = R_S * U_s`. -/
theorem infoMatrix_eq_submatrix_transpose_mul {K : ℕ} (U : Matrix V (Fin K) ℝ) (S : Finset V) :
    infoMatrix U S =
      (U.submatrix (fun s : S ↦ s.1) id)ᵀ * U.submatrix (fun s : S ↦ s.1) id := by
  ext a b
  simp only [infoMatrix, Matrix.mul_apply, Matrix.transpose_apply, diagSelector_apply,
    Matrix.submatrix_apply, id_eq]
  have hlhs : ∑ x : V, (∑ x_1 : V, U x_1 a * if x_1 = x ∧ x_1 ∈ S then 1 else 0) * U x b =
      ∑ x ∈ S, U x a * U x b := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.sum_eq_single v]
      · simp [hv]
      · intro u _ huv
        simp [huv]
      · intro hmem; exact (hmem (Finset.mem_univ v)).elim
    · intro v _ hvS
      have hzero : ∀ u : V, (U u a * if u = v ∧ u ∈ S then 1 else 0) = 0 := fun u ↦ by
        by_cases huv : u = v
        · subst huv; simp [hvS]
        · simp [huv]
      simp [hzero]
  rw [hlhs, ← Finset.sum_coe_sort S (fun v ↦ U v a * U v b)]

/-- `H_s(S)` is positive semidefinite for any `U` and `S`. -/
theorem infoMatrix_posSemidef {K : ℕ} (U : Matrix V (Fin K) ℝ) (S : Finset V) :
    (infoMatrix U S).PosSemidef := by
  rw [infoMatrix_eq_submatrix_transpose_mul]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (U.submatrix (fun s : S ↦ s.1) id)

/-- `0 ≤ (infoMatrix U S).det` for any `U` and `S`. -/
theorem det_infoMatrix_nonneg {K : ℕ} (U : Matrix V (Fin K) ℝ) (S : Finset V) :
    0 ≤ (infoMatrix U S).det :=
  (infoMatrix_posSemidef U S).det_nonneg

/-- When `S.card = K` and `Proj = U * Uᵀ`, `det C_s(S) = det H_s(S)`. -/
theorem det_compressedProj_eq_det_infoMatrix_of_card_eq {Proj : Matrix V V ℝ} {K : ℕ}
    {U : Matrix V (Fin K) ℝ} (hU : Proj = U * Uᵀ) {S : Finset V} (hcard : S.card = K) :
    (compressedProj Proj S).det = (infoMatrix U S).det := by
  let US : Matrix S (Fin K) ℝ := U.submatrix (fun s : S ↦ s.1) id
  have hCS : compressedProj Proj S = US * USᵀ := by
    ext s₁ s₂
    rw [compressedProj_apply, hU]
    simp [US, Matrix.mul_apply, Matrix.transpose_apply]
  have hHS : infoMatrix U S = USᵀ * US := infoMatrix_eq_submatrix_transpose_mul U S
  let e : S ≃ Fin K := S.equivFin.trans (finCongr hcard)
  let B : Matrix (Fin K) (Fin K) ℝ := US.submatrix e.symm id
  have hdet1 : (US * USᵀ).det = (B * Bᵀ).det := by
    have hsub : (US * USᵀ).submatrix e.symm e.symm = B * Bᵀ := by
      ext i j; simp [B, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  have hdet2 : (USᵀ * US).det = (Bᵀ * B).det := by
    have hmul : Bᵀ * B = USᵀ * US := by
      ext i j
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact Equiv.sum_comp e.symm (fun s : S ↦ US s i * US s j)
    rw [hmul]
  rw [hCS, hHS, hdet1, hdet2, Matrix.det_mul_comm]

/-- Undersampled D-optimality log-determinant objective `F_s(S) = log det C_s(S)` in `EReal`,
taking value `⊥` (`-∞`) when `C_s(S)` is singular (`det C_s(S) ≤ 0`). -/
def undersampledObj {W : Type*} [DecidableEq W] (Proj : Matrix W W ℝ) (S : Finset W) : EReal :=
  if 0 < (compressedProj Proj S).det then
    (Real.log (compressedProj Proj S).det : EReal)
  else ⊥

theorem undersampledObj_def {W : Type*} [DecidableEq W] (Proj : Matrix W W ℝ) (S : Finset W) :
    undersampledObj Proj S =
      if 0 < (compressedProj Proj S).det then
        (Real.log (compressedProj Proj S).det : EReal)
      else ⊥ :=
  rfl

@[simp]
theorem undersampledObj_of_det_pos {W : Type*} [DecidableEq W] {Proj : Matrix W W ℝ}
    {S : Finset W} (hdet : 0 < (compressedProj Proj S).det) :
    undersampledObj Proj S = (Real.log (compressedProj Proj S).det : EReal) := by
  simp [undersampledObj, hdet]

@[simp]
theorem undersampledObj_of_det_nonpos {W : Type*} [DecidableEq W] {Proj : Matrix W W ℝ}
    {S : Finset W} (hdet : (compressedProj Proj S).det ≤ 0) :
    undersampledObj Proj S = ⊥ := by
  simp [undersampledObj, not_lt.mpr hdet]

/-- Oversampled D-optimality log-determinant objective `F_s^{ov}(S) = log det H_s(S)` in `EReal`,
taking value `⊥` (`-∞`) when `H_s(S)` is singular (`det H_s(S) ≤ 0`). -/
def oversampledObj {K : ℕ} (U : Matrix V (Fin K) ℝ) (S : Finset V) : EReal :=
  if 0 < (infoMatrix U S).det then (Real.log (infoMatrix U S).det : EReal) else ⊥

theorem oversampledObj_def {K : ℕ} (U : Matrix V (Fin K) ℝ) (S : Finset V) :
    oversampledObj U S =
      if 0 < (infoMatrix U S).det then (Real.log (infoMatrix U S).det : EReal) else ⊥ :=
  rfl

@[simp]
theorem oversampledObj_of_det_pos {K : ℕ} {U : Matrix V (Fin K) ℝ} {S : Finset V}
    (hdet : 0 < (infoMatrix U S).det) :
    oversampledObj U S = (Real.log (infoMatrix U S).det : EReal) := by
  simp [oversampledObj, hdet]

@[simp]
theorem oversampledObj_of_det_nonpos {K : ℕ} {U : Matrix V (Fin K) ℝ} {S : Finset V}
    (hdet : (infoMatrix U S).det ≤ 0) :
    oversampledObj U S = ⊥ := by
  simp [oversampledObj, not_lt.mpr hdet]

/-- At `m = K`, the undersampled and oversampled log-determinant objectives agree. -/
theorem undersampledObj_eq_oversampledObj_of_card_eq {Proj : Matrix V V ℝ} {K : ℕ}
    {U : Matrix V (Fin K) ℝ} (hU : Proj = U * Uᵀ) {S : Finset V} (hcard : S.card = K) :
    undersampledObj Proj S = oversampledObj U S := by
  simp [undersampledObj, oversampledObj,
    det_compressedProj_eq_det_infoMatrix_of_card_eq hU hcard]

end Objectives

/-! ### 3. Maximizers and Undersampled Nondegeneracy (Definition 2.3, Lemma 2.4) -/

section Optimizers

/-- The set `arg max_{|S| = m} f(S)` of `m`-subset configurations maximizing `f : Finset V → EReal`.
-/
def argmaxConfig {V : Type*} (f : Finset V → EReal) (m : ℕ) : Set (Finset V) :=
  {S | S.card = m ∧ ∀ S' : Finset V, S'.card = m → f S' ≤ f S}

theorem mem_argmaxConfig_iff {V : Type*} {f : Finset V → EReal} {m : ℕ} {S : Finset V} :
    S ∈ argmaxConfig f m ↔ S.card = m ∧ ∀ S' : Finset V, S'.card = m → f S' ≤ f S :=
  Iff.rfl

/-- Definition 2.3 (`\label{def:optimizers}`): `argmaxConfig f m` is nonempty whenever
`m ≤ Fintype.card V`. -/
theorem argmaxConfig_nonempty {V : Type*} [Fintype V] (f : Finset V → EReal) {m : ℕ}
    (hm : m ≤ Fintype.card V) :
    (argmaxConfig f m).Nonempty := by
  classical
  have hne : ((Finset.univ : Finset V).powersetCard m).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simpa using hm
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image _ f hne
  refine ⟨S, (Finset.mem_powersetCard.mp hSmem).2, fun S' hS' ↦ ?_⟩
  exact hSmax S' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S', hS'⟩)

/-- Helper: a matrix `M : Matrix ι (Fin K) ℝ` of rank `K` admits `K` linearly independent rows
indexed by an injection `f : Fin K ↪ ι` whose `K × K` submatrix has nonzero determinant. -/
private theorem exists_emb_submatrix_det_ne_zero_of_rank_eq {ι : Type*} [Finite ι]
    {K : ℕ} (M : Matrix ι (Fin K) ℝ) (hrank : M.rank = K) :
    ∃ f : Fin K ↪ ι, (M.submatrix f id).det ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hrow_rank : Mᵀ.rank = K := by rwa [Matrix.rank_transpose]
  have hfinrank : Module.finrank ℝ (Submodule.span ℝ (Set.range Mᵀ.col)) = K := by
    rw [← Matrix.rank_eq_finrank_span_cols, hrow_rank]
  obtain ⟨s, hs_sub, hs_span, (hs_li : LinearIndependent ℝ (Subtype.val : s → Fin K → ℝ))⟩ :=
    exists_linearIndependent ℝ (Set.range Mᵀ.col)
  have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range _) hs_sub
  let sFin : Finset (Fin K → ℝ) := hs_fin.toFinset
  have hsFin_li : LinearIndependent ℝ (Subtype.val : sFin → Fin K → ℝ) :=
    hs_li.comp (fun v : sFin ↦ ⟨v.1, hs_fin.mem_toFinset.mp v.2⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : s → Fin K → ℝ) h))
  have hs_card : sFin.card = K := by
    have h1 := finrank_span_eq_card hsFin_li
    have hrange : (Set.range (Subtype.val : sFin → Fin K → ℝ)) = s := by
      ext x; simp [sFin]
    rw [hrange, hs_span, hfinrank] at h1
    simpa using h1.symm
  have hchoose : ∀ v : sFin, ∃ i : ι, Mᵀ.col i = v.1 := fun v ↦
    hs_sub (hs_fin.mem_toFinset.mp v.2)
  choose idx hidx using hchoose
  have hidx_inj : Function.Injective idx := fun v₁ v₂ h ↦ by
    have hv : v₁.1 = v₂.1 := by rw [← hidx v₁, ← hidx v₂, h]
    exact Subtype.ext hv
  let e : Fin K ≃ sFin := (sFin.equivFin.trans (finCongr hs_card)).symm
  let f : Fin K ↪ ι := ⟨fun j ↦ idx (e j), hidx_inj.comp e.injective⟩
  refine ⟨f, ?_⟩
  let B : Matrix (Fin K) (Fin K) ℝ := M.submatrix f id
  have hB_li : LinearIndependent ℝ B.row := by
    have hcols : LinearIndependent ℝ (fun v : sFin ↦ Mᵀ.col (idx v)) := by
      have : (fun v : sFin ↦ Mᵀ.col (idx v)) = (fun v : sFin ↦ v.1) := funext hidx
      rw [this]
      exact hs_li.comp (fun v : sFin ↦ ⟨v.1, hs_fin.mem_toFinset.mp v.2⟩)
        (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : s → Fin K → ℝ) h))
    have hrows : B.row = fun j : Fin K ↦ Mᵀ.col (idx (e j)) := by
      ext j k
      simp [B, f, Matrix.row_apply, Matrix.col_apply]
    rw [hrows]
    exact hcols.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det B).mp (Matrix.linearIndependent_row_iff_isUnit.mp hB_li)
    |>.ne_zero

/-- Lemma 2.4 (`\label{lem:nondegenerate}`): If `Proj` is an orthogonal projector of rank `K` and
`m ≤ K`, then some `m`-subset `S` has `0 < (compressedProj Proj S).det`, and consequently every
reference maximizer `S_star ∈ argmaxConfig (undersampledObj Proj) m` satisfies
`0 < (compressedProj Proj S_star).det` and
`undersampledObj Proj S_star = (Real.log (compressedProj Proj S_star).det : EReal)`. -/
theorem nondegenerate_undersampled {V : Type*} [Fintype V] [DecidableEq V]
    {Proj : Matrix V V ℝ} {K m : ℕ}
    (hProj : IsRankKOrthProj Proj K) (hmk : m ≤ K) :
    (∃ S : Finset V, S.card = m ∧ 0 < (compressedProj Proj S).det) ∧
    ∀ S_star ∈ argmaxConfig (undersampledObj Proj) m,
      0 < (compressedProj Proj S_star).det ∧
      undersampledObj Proj S_star = (Real.log (compressedProj Proj S_star).det : EReal) := by
  obtain ⟨U, hU⟩ := exists_isOrthonormalBasisFor hProj
  have hUrank : U.rank = K := by
    have h1 : K ≤ U.rank := by
      have hid : (1 : Matrix (Fin K) (Fin K) ℝ).rank = K := by simp
      conv_lhs => rw [← hid, ← hU.1]
      exact Matrix.rank_mul_le_right Uᵀ U
    exact le_antisymm (by simpa using Matrix.rank_le_card_width U) h1
  obtain ⟨f, hfdet⟩ := exists_emb_submatrix_det_ne_zero_of_rank_eq U hUrank
  let T : Finset V := Finset.univ.map f
  have hTcard : T.card = K := by simp [T]
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (hTcard.symm ▸ hmk)
  have hex : ∃ S : Finset V, S.card = m ∧ 0 < (compressedProj Proj S).det := by
    refine ⟨S, hScard, ?_⟩
    have hpsd := compressedProj_posSemidef hProj.posSemidef S
    refine lt_of_le_of_ne hpsd.det_nonneg (Ne.symm ?_)
    let UT : Matrix (Fin K) (Fin K) ℝ := U.submatrix f id
    let US : Matrix S (Fin K) ℝ := U.submatrix (fun s : S ↦ s.1) id
    have hCS : compressedProj Proj S = US * USᵀ := by
      ext s₁ s₂
      rw [compressedProj_apply, ← hU.2]
      simp [US, Matrix.mul_apply, Matrix.transpose_apply]
    have hUT_li : LinearIndependent ℝ UT.row :=
      Matrix.linearIndependent_row_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det UT).mpr (Ne.isUnit hfdet))
    have hUS_li : LinearIndependent ℝ US.row := by
      have hmem : ∀ s : S, ∃ j : Fin K, f j = s.1 := fun s ↦ by
        rcases Finset.mem_map.mp (hST s.2) with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      choose g hg using hmem
      have hg_inj : Function.Injective g := fun s₁ s₂ h ↦ by
        have hv : s₁.1 = s₂.1 := by rw [← hg s₁, ← hg s₂, h]
        exact Subtype.ext hv
      have hrows : US.row = UT.row ∘ g := by
        ext s k; simp [US, UT, hg s, Matrix.row_apply]
      rw [hrows]
      exact hUT_li.comp g hg_inj
    intro hdet0
    rw [hCS] at hdet0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hUSv : USᵀ *ᵥ v = 0 := by
      have hdot : dotProduct v ((US * USᵀ) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hdot
      exact dotProduct_self_eq_zero.mp hdot
    have hlin : ∑ s : S, v s • US.row s = 0 := by
      ext k
      have hk := congrFun hUSv k
      simpa [Matrix.mulVec, Matrix.transpose_apply, Matrix.row_apply, dotProduct, mul_comm] using hk
    have hv_all := Fintype.linearIndependent_iff.mp hUS_li v hlin
    exact hv0 (funext hv_all)
  refine ⟨hex, fun S_star hS_star ↦ ?_⟩
  obtain ⟨S₀, hS₀card, hS₀det⟩ := hex
  have hle : undersampledObj Proj S₀ ≤ undersampledObj Proj S_star := hS_star.2 S₀ hS₀card
  rw [undersampledObj_of_det_pos hS₀det] at hle
  have hdet_pos : 0 < (compressedProj Proj S_star).det := by
    by_contra hnp
    rw [undersampledObj_of_det_nonpos (not_lt.mp hnp)] at hle
    exact not_le_of_gt (EReal.bot_lt_coe _) hle
  exact ⟨hdet_pos, undersampledObj_of_det_pos hdet_pos⟩

end Optimizers

end Papers.arxiv_2610_08152
