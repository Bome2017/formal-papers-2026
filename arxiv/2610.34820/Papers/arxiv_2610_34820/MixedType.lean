module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanlin Guan, Yuqin Guo, "Constant Chern
   holomorphic sectional curvature on two-step solvmanifolds", arXiv:2610.34820,
   https://arxiv.org/abs/2610.34820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34820.MixedTypeTrace

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace

/-!
# Mixed Freibert–Swann Type: Annihilator, Block Vanishing, and Non-Existence

Formalizes Lemmas 5.4 and 5.5 (Eqs. (46)–(52)) and Theorem 1.2 (`thm:mixed`) of Section 5 of
`arXiv:2610.34820`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_34820.mixedMatS`, `mixedMatZ`, `mixedMatQa`, `mixedMatE`, `mixedMatH0`:
  block structure-constant and metric matrices of Eqs. (46) and (50).
- `Papers.arxiv_2610_34820.lem_annihilator`: Lemma 5.4 (Eqs. (47)–(49)), showing `u^T G z = 0`
  for `u ∈ A^2`, `z ∈ Ann(A)`, and hence `A^2 = 0` on `(V, ∘)`.
- `Papers.arxiv_2610_34820.lem_E_zero`: Lemma 5.5 (Eqs. (51)–(52)), showing `E_a = 0` for every
  `W`-index `a`.
- `Papers.arxiv_2610_34820.thm_mixed`: Theorem 1.2, proving that no unimodular two-step
  solvable Hermitian Lie algebra of mixed Freibert–Swann type admits constant Chern holomorphic
  sectional curvature.

## Source correspondence

- Section 1 & Section 5 (`arXiv:2610.34820`):
  - Eqs. (46) and (50): `mixedMatS`, `mixedMatZ`, `mixedMatQa`, `mixedMatE`, `mixedMatH0`.
  - Lemma 5.4 (Eqs. (47)–(49)): `lem_annihilator`.
  - Eqs. (51)–(52) and Lemma 5.5: `lem_E_zero`.
  - Theorem 1.2 (`thm:mixed`): `thm_mixed`.
-/

public section

open scoped TensorProduct ComplexOrder Matrix

namespace Papers.arxiv_2610_34820

section MixedBlockMatrices

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
variable {h : IsHermitianLieAlgebra J g}

/-- The `q × q` block `S_a = (D_{αβ}^a)` for each `W`-index `a` (Eq. (46)). -/
noncomputable def mixedMatS (F : AdmissibleFrame h) (a : Fin F.m) :
    Matrix (Fin F.q) (Fin F.q) ℂ :=
  Matrix.of fun α β ↦ structD h F.basis (fsIdxV α) (fsIdxV β) (fsIdxW a)

@[simp] theorem mixedMatS_apply (F : AdmissibleFrame h) (a : Fin F.m) (α β : Fin F.q) :
    mixedMatS F a α β = structD h F.basis (fsIdxV α) (fsIdxV β) (fsIdxW a) := by simp [mixedMatS]

/-- The `r × r` block `Z_a = (D_{ij}^a)` for each `W`-index `a` (Eq. (50)). -/
noncomputable def mixedMatZ (F : AdmissibleFrame h) (a : Fin F.m) :
    Matrix (Fin F.r) (Fin F.r) ℂ :=
  Matrix.of fun i j ↦ structD h F.basis (fsIdxH i) (fsIdxH j) (fsIdxW a)

@[simp] theorem mixedMatZ_apply (F : AdmissibleFrame h) (a : Fin F.m) (i j : Fin F.r) :
    mixedMatZ F a i j = structD h F.basis (fsIdxH i) (fsIdxH j) (fsIdxW a) := by simp [mixedMatZ]

/-- The `r × q` block `Q^{(a)} = (D_{iα}^a)` for each `W`-index `a` (Eq. (50)). -/
noncomputable def mixedMatQa (F : AdmissibleFrame h) (a : Fin F.m) :
    Matrix (Fin F.r) (Fin F.q) ℂ :=
  Matrix.of fun i α ↦ structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a)

@[simp] theorem mixedMatQa_apply (F : AdmissibleFrame h) (a : Fin F.m)
    (i : Fin F.r) (α : Fin F.q) :
    mixedMatQa F a i α = structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a) := by simp [mixedMatQa]

/-- The `(r + q) × (r + q)` block `E_a = (D_{pk}^a)` for each `W`-index `a` (Eq. (50)). -/
noncomputable def mixedMatE (F : AdmissibleFrame h) (a : Fin F.m) :
    Matrix (Fin F.r ⊕ Fin F.q) (Fin F.r ⊕ Fin F.q) ℂ :=
  Matrix.of fun p k ↦
    structD h F.basis (Sum.elim fsIdxH fsIdxV p) (Sum.elim fsIdxH fsIdxV k) (fsIdxW a)

@[simp] theorem mixedMatE_apply (F : AdmissibleFrame h) (a : Fin F.m)
    (p k : Fin F.r ⊕ Fin F.q) :
    mixedMatE F a p k =
      structD h F.basis (Sum.elim fsIdxH fsIdxV p) (Sum.elim fsIdxH fsIdxV k) (fsIdxW a) := by
  simp [mixedMatE]

/-- The `(r + q) × (r + q)` block metric matrix `ℋ_0 = diag(I_r, G)` (Eq. (50)). -/
noncomputable def mixedMatH0 (F : AdmissibleFrame h) :
    Matrix (Fin F.r ⊕ Fin F.q) (Fin F.r ⊕ Fin F.q) ℂ :=
  Matrix.fromBlocks 1 0 0 (vGram F)

theorem mixedMatH0_def (F : AdmissibleFrame h) :
    mixedMatH0 F = Matrix.fromBlocks 1 0 0 (vGram F) := by rw [mixedMatH0]

@[simp] theorem mixedMatH0_apply_inl_inl (F : AdmissibleFrame h) (i j : Fin F.r) :
    mixedMatH0 F (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [mixedMatH0, Matrix.one_apply]

@[simp] theorem mixedMatH0_apply_inl_inr (F : AdmissibleFrame h) (i : Fin F.r) (α : Fin F.q) :
    mixedMatH0 F (Sum.inl i) (Sum.inr α) = 0 := by simp [mixedMatH0]

@[simp] theorem mixedMatH0_apply_inr_inl (F : AdmissibleFrame h) (α : Fin F.q) (i : Fin F.r) :
    mixedMatH0 F (Sum.inr α) (Sum.inl i) = 0 := by simp [mixedMatH0]

@[simp] theorem mixedMatH0_apply_inr_inr (F : AdmissibleFrame h) (α β : Fin F.q) :
    mixedMatH0 F (Sum.inr α) (Sum.inr β) = vGram F α β := by simp [mixedMatH0]

end MixedBlockMatrices

section MixedMiddleCurvature

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
variable {h : IsHermitianLieAlgebra J g}

private lemma posDef_star_dotProduct_nonneg {κ : Type*} [Fintype κ] {M : Matrix κ κ ℂ}
    (hM : M.PosDef) (v : κ → ℂ) :
    0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re ∧ (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos := Complex.lt_def.mp (hM.dotProduct_mulVec_pos hv)
    exact ⟨hpos.1.le, hpos.2.symm⟩

private lemma posDef_star_dotProduct_eq_zero_iff {κ : Type*} [Fintype κ] {M : Matrix κ κ ℂ}
    (hM : M.PosDef) (v : κ → ℂ) : star v ⬝ᵥ (M *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun hz ↦ by_contra fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hpos := Complex.lt_def.mp (hM.dotProduct_mulVec_pos hv)
  rw [hz, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos.1

private lemma star_dotProduct_vGram_mulVec (F : AdmissibleFrame h) (v w : Fin F.q → ℂ) :
    star (v ⬝ᵥ (vGram F *ᵥ w)) = (vGram F *ᵥ star v) ⬝ᵥ star w := by
  have hherm : ∀ α β : Fin F.q, star (vGram F α β) = vGram F β α := fun α β ↦ by
    simpa [Matrix.conjTranspose_apply] using Matrix.ext_iff.mpr (vGram_conjTranspose F) β α
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', hherm,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring

private lemma metricMat_transpose_fsIdxH_col (F : AdmissibleFrame h) (i : Fin F.r)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    (metricMat h F.basis)ᵀ s (fsIdxH i) = if s = fsIdxH i then 1 else 0 := by
  rw [Matrix.transpose_apply]
  rcases s with j | (α | a)
  · simpa [fsIdxH_def, eq_comm] using metricMat_fsIdxH_fsIdxH F i j
  · exact metricMat_fsIdxH_fsIdxV F i α
  · exact metricMat_fsIdxH_fsIdxW F i a

private lemma metricMat_transpose_fsIdxV_col (F : AdmissibleFrame h) (α : Fin F.q)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    (metricMat h F.basis)ᵀ s (fsIdxV α) = match s with
      | Sum.inr (Sum.inl β) => vGram F α β
      | _ => 0 := by
  rw [Matrix.transpose_apply]
  rcases s with j | (β | a)
  · exact metricMat_fsIdxV_fsIdxH F α j
  · exact metricMat_fsIdxV_fsIdxV F α β
  · exact metricMat_fsIdxV_fsIdxW F α a

private lemma metricMat_transpose_fsIdxW_col (F : AdmissibleFrame h) (a : Fin F.m)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    (metricMat h F.basis)ᵀ s (fsIdxW a) = if s = fsIdxW a then 1 else 0 := by
  rw [Matrix.transpose_apply]
  rcases s with j | (α | b)
  · exact metricMat_fsIdxW_fsIdxH F a j
  · exact metricMat_fsIdxW_fsIdxV F a α
  · simpa [fsIdxW_def, eq_comm] using metricMat_fsIdxW_fsIdxW F a b

private lemma metricMat_transpose_inv_fsIdxH_row (F : AdmissibleFrame h) (i : Fin F.r)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) s = if s = fsIdxH i then 1 else 0 := by
  rcases s with j | (α | a) <;> simp [fsIdxH_def, eq_comm]

private lemma metricMat_transpose_inv_fsIdxW_row (F : AdmissibleFrame h) (a : Fin F.m)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxW a) s = if s = fsIdxW a then 1 else 0 := by
  rcases s with j | (α | b) <;> simp [fsIdxW_def, eq_comm]

private lemma structD_fsIdxH_fsIdxV_fsIdxV_eq_zero (F : AdmissibleFrame h)
    (hF0 : ∀ z : Fin F.q → ℝ, mixedMatF F z = 0) (i : Fin F.r) (α γ : Fin F.q) :
    structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV γ) = 0 := by
  classical
  have h0 := congrFun (congrFun (hF0 (Pi.single α (1 : ℝ))) i) γ
  have hs : ∀ β : Fin F.q, ((Pi.single α (1 : ℝ) : Fin F.q → ℝ) β : ℂ) =
      if β = α then 1 else 0 := fun β ↦ by simp only [Pi.single_apply]; split_ifs <;> simp
  simp only [mixedMatF_apply, hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.zero_apply] at h0
  exact h0

private noncomputable def vMatLC (F : AdmissibleFrame h) (α : Fin F.q) :
    Matrix (Fin F.q) (Fin F.q) ℂ := (vMatL F α).map Complex.ofReal

private noncomputable def vMatLxC (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    Matrix (Fin F.q) (Fin F.q) ℂ := (vMatLx F x).map Complex.ofReal

private lemma vMatLxC_eq_sum (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    vMatLxC F x = ∑ α : Fin F.q, (x α : ℂ) • vMatLC F α := by
  ext γ β; simp [vMatLxC, vMatLC, vMatLx_apply, Matrix.sum_apply, Matrix.smul_apply]

private lemma vGram_mulVec_dotProduct_inv_mul (F : AdmissibleFrame h)
    (N : Matrix (Fin F.q) (Fin F.q) ℂ) (v w : Fin F.q → ℂ) :
    (vGram F *ᵥ v) ⬝ᵥ ((((vGram F)ᵀ)⁻¹ * N) *ᵥ w) = v ⬝ᵥ (N *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose (vGram F) v,
    Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (vGram_transpose_det_isUnit F),
    Matrix.vecMul_one]

private lemma sum_of_add_hom {α κ : Type*} [AddCommMonoid α] (f : α → ℂ)
    (h0 : f 0 = 0) (hadd : ∀ x y : α, f (x + y) = f x + f y) (s : Finset κ) (Z : κ → α) :
    f (∑ i ∈ s, Z i) = ∑ i ∈ s, f (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]

variable [FiniteDimensional ℝ L]

private lemma chernCurv4_sum_one (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z : κ → oneZeroSpace h.isComplex) (W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h (∑ i ∈ s, Z i) W U V = ∑ i ∈ s, chernCurv4 h (Z i) W U V :=
  sum_of_add_hom (fun X ↦ chernCurv4 h X W U V) (by simpa using chernCurv4_smul_one h 0 0 W U V)
    (fun X Y ↦ chernCurv4_add_one h X Y W U V) s Z

private lemma chernCurv4_sum_two (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z : oneZeroSpace h.isComplex) (W : κ → oneZeroSpace h.isComplex)
    (U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z (∑ i ∈ s, W i) U V = ∑ i ∈ s, chernCurv4 h Z (W i) U V :=
  sum_of_add_hom (fun X ↦ chernCurv4 h Z X U V) (by simpa using chernCurv4_smul_two h 0 Z 0 U V)
    (fun X Y ↦ chernCurv4_add_two h Z X Y U V) s W

private lemma chernCurv4_sum_three (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z W : oneZeroSpace h.isComplex) (U : κ → oneZeroSpace h.isComplex)
    (V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W (∑ i ∈ s, U i) V = ∑ i ∈ s, chernCurv4 h Z W (U i) V :=
  sum_of_add_hom (fun X ↦ chernCurv4 h Z W X V) (by simpa using chernCurv4_smul_three h 0 Z W 0 V)
    (fun X Y ↦ chernCurv4_add_three h Z W X Y V) s U

private lemma chernCurv4_sum_four (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z W U : oneZeroSpace h.isComplex) (V : κ → oneZeroSpace h.isComplex) :
    chernCurv4 h Z W U (∑ i ∈ s, V i) = ∑ i ∈ s, chernCurv4 h Z W U (V i) :=
  sum_of_add_hom (fun X ↦ chernCurv4 h Z W U X) (by simpa using chernCurv4_smul_four h 0 Z W U 0)
    (fun X Y ↦ chernCurv4_add_four h Z W U X Y) s V

private lemma connMatA_fsIdxV_fsIdxV_row (htwo : IsTwoStepSolvable L)
    (F : AdmissibleFrame h) (hF0 : ∀ z : Fin F.q → ℝ, mixedMatF F z = 0)
    (α δ : Fin F.q) (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    connMatA h F.basis (fsIdxV α) (fsIdxV δ) s = match s with
      | Sum.inr (Sum.inl θ) =>
          Complex.I * (((vGram F)ᵀ)⁻¹ * (vMatLC F α)ᵀ * (vGram F)ᵀ) δ θ
      | _ => 0 := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [metricMat_transpose_inv_fsIdxV_fsIdxH, zero_mul, Finset.sum_const_zero, zero_add,
    metricMat_transpose_inv_fsIdxV_fsIdxW, add_zero, metricMat_transpose_inv_fsIdxV_fsIdxV]
  have hmid : ∀ ε : Fin F.q,
      ((dMat h F.basis (fsIdxV α))ᵀ * (metricMat h F.basis)ᵀ) (fsIdxV ε) s =
        match s with
        | Sum.inr (Sum.inl θ) =>
            ∑ ζ : Fin F.q, Complex.I * (vMatLC F α)ᵀ ε ζ * (vGram F)ᵀ ζ θ
        | _ => 0 := fun ε ↦ by
    rw [Matrix.mul_apply]
    rcases s with j | (θ | a)
    · simp_rw [metricMat_transpose_fsIdxH_col F j, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply, dMat_apply]
      exact structD_fsIdxH_fsIdxV_fsIdxV_eq_zero F hF0 j α ε
    · simp_rw [metricMat_transpose_fsIdxV_col F θ]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Matrix.transpose_apply, dMat_apply, mul_zero, Finset.sum_const_zero, zero_add,
        add_zero]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      rw [structD_fsIdxV_middle_eq F htwo α ε ζ]; simp [vMatLC, vMatL_apply]
    · simp_rw [metricMat_transpose_fsIdxW_col F a, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply, dMat_apply,
        structD_fsIdxW]
  simp_rw [hmid]
  rcases s with j | (θ | a)
  · simp
  · dsimp only; rw [Matrix.mul_apply, Finset.mul_sum]
    simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_congr rfl fun ε _ ↦ by ring
  · simp

private lemma connMatA_fsIdxV_fsIdxH_fsIdxV (htwo : IsTwoStepSolvable L)
    (F : AdmissibleFrame h) (α : Fin F.q) (i : Fin F.r) (γ : Fin F.q) :
    connMatA h F.basis (fsIdxV α) (fsIdxH i) (fsIdxV γ) = 0 := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [metricMat_transpose_inv_fsIdxH_row F i, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mul_apply,
    metricMat_transpose_fsIdxV_col F γ]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, dMat_apply, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero]
  exact Finset.sum_eq_zero fun ζ _ ↦ by rw [structD_fsIdxV_fsIdxV_fsIdxH F htwo, zero_mul]

omit [FiniteDimensional ℝ L] in
private lemma connMatA_fsIdxV_fsIdxW_fsIdxV (F : AdmissibleFrame h) (α : Fin F.q)
    (a : Fin F.m) (γ : Fin F.q) :
    connMatA h F.basis (fsIdxV α) (fsIdxW a) (fsIdxV γ) =
      ∑ ζ : Fin F.q, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [metricMat_transpose_inv_fsIdxW_row F a, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mul_apply,
    metricMat_transpose_fsIdxV_col F γ]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, dMat_apply, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero, mixedMatS_apply]

private lemma curvMat_fsIdxV_four (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h)
    (hF0 : ∀ z : Fin F.q → ℝ, mixedMatF F z = 0) (α β δ γ : Fin F.q) :
    curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxV δ) (fsIdxV γ) =
      -(((vGram F)ᵀ)⁻¹ * (vMatLC F α)ᵀ * (vGram F)ᵀ * vMatLC F β) δ γ +
        (vMatLC F β * ((vGram F)ᵀ)⁻¹ * (vMatLC F α)ᵀ * (vGram F)ᵀ) δ γ +
        (∑ a : Fin F.m, star (mixedMatS F a δ β) *
          ∑ ζ : Fin F.q, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ) -
        (∑ ζ : Fin F.q, (vStructA F α β ζ : ℂ) *
          (((vGram F)ᵀ)⁻¹ * (vMatLC F ζ)ᵀ * (vGram F)ᵀ) δ γ) -
        ∑ ζ : Fin F.q, (vStructA F α β ζ : ℂ) * vMatLC F ζ δ γ := by
  rw [curvMat_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hI1 : ∀ a b : ℂ, (Complex.I * a) * -(-Complex.I * b) = -(a * b) := fun a b ↦ by
    calc (Complex.I * a) * -(-Complex.I * b) = (Complex.I * Complex.I) * (a * b) := by ring
      _ = -(a * b) := by rw [Complex.I_mul_I]; ring
  have hI2 : ∀ a b : ℂ, -(-Complex.I * a) * (Complex.I * b) = -(a * b) := fun a b ↦ by
    calc -(-Complex.I * a) * (Complex.I * b) = (Complex.I * Complex.I) * (a * b) := by ring
      _ = -(a * b) := by rw [Complex.I_mul_I]; ring
  have hI3 : ∀ a b : ℂ, (-Complex.I * a) * (Complex.I * b) = a * b := fun a b ↦ by
    calc (-Complex.I * a) * (Complex.I * b) = -(Complex.I * Complex.I) * (a * b) := by ring
      _ = a * b := by rw [Complex.I_mul_I]; ring
  have hAB : (connMatA h F.basis (fsIdxV α) * connMatB h F.basis (fsIdxV β))
        (fsIdxV δ) (fsIdxV γ) =
      -(((vGram F)ᵀ)⁻¹ * (vMatLC F α)ᵀ * (vGram F)ᵀ * vMatLC F β) δ γ := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [connMatA_fsIdxV_fsIdxV_row htwo F hF0, connMatB_apply, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero]
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [← fsIdxV_def θ, structD_fsIdxV_middle_eq F htwo β γ θ]
    simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have hv : (vStructA F β γ θ : ℂ) = vMatLC F β θ γ := by simp [vMatLC, vMatL_apply]
    rw [hv]; exact hI1 _ _
  have hBA : (connMatB h F.basis (fsIdxV β) * connMatA h F.basis (fsIdxV α))
        (fsIdxV δ) (fsIdxV γ) =
      -(vMatLC F β * ((vGram F)ᵀ)⁻¹ * (vMatLC F α)ᵀ * (vGram F)ᵀ) δ γ -
        (∑ a : Fin F.m, star (mixedMatS F a δ β) *
          ∑ ζ : Fin F.q, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hH : ∑ i : Fin F.r, connMatB h F.basis (fsIdxV β) (fsIdxV δ) (fsIdxH i) *
        connMatA h F.basis (fsIdxV α) (fsIdxH i) (fsIdxV γ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [connMatA_fsIdxV_fsIdxH_fsIdxV htwo F α i γ, mul_zero]
    have hV : ∑ ε : Fin F.q, connMatB h F.basis (fsIdxV β) (fsIdxV δ) (fsIdxV ε) *
        connMatA h F.basis (fsIdxV α) (fsIdxV ε) (fsIdxV γ) =
        -(vMatLC F β * ((vGram F)ᵀ)⁻¹ * (vMatLC F α)ᵀ * (vGram F)ᵀ) δ γ := by
      rw [Matrix.mul_assoc (vMatLC F β), Matrix.mul_assoc (vMatLC F β), Matrix.mul_apply,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [connMatB_apply, connMatA_fsIdxV_fsIdxV_row htwo F hF0]; dsimp only
      rw [structD_fsIdxV_middle_eq F htwo β ε δ]
      simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      have hv : (vStructA F β ε δ : ℂ) = vMatLC F β δ ε := by simp [vMatLC, vMatL_apply]
      rw [hv]; exact hI2 _ _
    have hW : ∑ a : Fin F.m, connMatB h F.basis (fsIdxV β) (fsIdxV δ) (fsIdxW a) *
        connMatA h F.basis (fsIdxV α) (fsIdxW a) (fsIdxV γ) =
        -(∑ a : Fin F.m, star (mixedMatS F a δ β) *
          ∑ ζ : Fin F.q, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [connMatB_apply, connMatA_fsIdxV_fsIdxW_fsIdxV F α a γ, mixedMatS_apply, neg_mul]
    rw [hH, hV, hW, zero_add, ← sub_eq_add_neg]
  have hT3 : ∑ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      star (structD h F.basis p (fsIdxV β) (fsIdxV α)) *
        connMatA h F.basis p (fsIdxV δ) (fsIdxV γ) =
      ∑ ζ : Fin F.q, (vStructA F α β ζ : ℂ) *
        (((vGram F)ᵀ)⁻¹ * (vMatLC F ζ)ᵀ * (vGram F)ᵀ) δ γ := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [structD_fsIdxH_fsIdxV_fsIdxV_eq_zero F hF0, structD_fsIdxW, star_zero, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [structD_fsIdxV_middle_eq F htwo β α ζ, vStructA_comm F htwo β α ζ,
      connMatA_fsIdxV_fsIdxV_row htwo F hF0]; dsimp only
    simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; exact hI3 _ _
  have hT4 : ∑ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      structD h F.basis p (fsIdxV α) (fsIdxV β) *
        connMatB h F.basis p (fsIdxV δ) (fsIdxV γ) =
      -(∑ ζ : Fin F.q, (vStructA F α β ζ : ℂ) * vMatLC F ζ δ γ) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [structD_fsIdxH_fsIdxV_fsIdxV_eq_zero F hF0, structD_fsIdxW, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [structD_fsIdxV_middle_eq F htwo α β ζ, connMatB_apply,
      structD_fsIdxV_middle_eq F htwo ζ γ δ]
    simp only [vMatLC, Matrix.map_apply, vMatL_apply, star_mul', Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]
    exact hI1 _ _
  rw [hAB, hBA, hT3, hT4]; ring

private lemma chernCurv4_mixedVec_four (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    let xℂ : Fin F.q → ℂ := fun α ↦ (x α : ℂ)
    let C : Matrix (Fin F.q) (Fin F.q) ℂ := Matrix.of fun δ γ ↦
      ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxV δ) (fsIdxV γ)
    chernCurv4 h (mixedVec F x) (mixedVec F x) (mixedVec F x) (mixedVec F x) =
      (vGram F *ᵥ xℂ) ⬝ᵥ (C *ᵥ xℂ) := by
  intro xℂ C
  rw [mixedVec_def, chernCurv4_sum_one h]
  simp_rw [chernCurv4_smul_one h, chernCurv4_sum_two h, chernCurv4_smul_two h,
    chernCurv4_sum_three h, chernCurv4_smul_three h, chernCurv4_sum_four h,
    chernCurv4_smul_four h, Complex.star_def, Complex.conj_ofReal]
  have hbasis : ∀ α β γ η,
      chernCurv4 h (F.basis (fsIdxV α)) (F.basis (fsIdxV β))
        (F.basis (fsIdxV γ)) (F.basis (fsIdxV η)) =
      ∑ δ : Fin F.q, vGram F δ η *
        curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxV δ) (fsIdxV γ) := fun α β γ η ↦ by
    rw [chernCurv4_basis, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply, metricMat_fsIdxH_fsIdxV F, metricMat_fsIdxW_fsIdxV F,
      metricMat_fsIdxV_fsIdxV F, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  simp_rw [hbasis, Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, C, Matrix.of_apply]
  simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hpull : ∀ (f : Fin F.q → Fin F.q → Fin F.q → Fin F.q → Fin F.q → ℂ),
      (∑ α, ∑ β, ∑ γ, ∑ η, ∑ δ, f α β γ η δ) = ∑ δ, ∑ η, ∑ γ, ∑ α, ∑ β, f α β γ η δ := by
    intro f
    have sw : ∀ g : Fin F.q → Fin F.q → ℂ, (∑ a, ∑ b, g a b) = ∑ b, ∑ a, g a b :=
      fun _ ↦ Finset.sum_comm
    simp_rw [fun α β γ ↦ sw (f α β γ), fun α β ↦ sw fun γ δ ↦ ∑ η, f α β γ η δ,
      fun α ↦ sw fun β δ ↦ ∑ γ, ∑ η, f α β γ η δ]
    rw [sw]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
    simp_rw [fun α β ↦ sw (f α β · · δ), fun α ↦ sw fun β η ↦ ∑ γ, f α β γ η δ]
    rw [sw]; refine Finset.sum_congr rfl fun η _ ↦ ?_
    simp_rw [fun α ↦ sw (f α · · η δ)]; exact sw _
  rw [hpull]
  exact Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun η _ ↦
    Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun β _ ↦ by dsimp only [xℂ]; ring

private lemma chernCurv4_mixedVec_diag_eq48 (htwo : IsTwoStepSolvable L)
    (F : AdmissibleFrame h) (hF0 : ∀ z : Fin F.q → ℝ, mixedMatF F z = 0)
    (x : Fin F.q → ℝ) :
    let xℂ : Fin F.q → ℂ := fun α ↦ (x α : ℂ)
    let Lxℂ : Matrix (Fin F.q) (Fin F.q) ℂ := (vMatLx F x).map Complex.ofReal
    let u : Fin F.q → ℂ := Lxℂᵀ *ᵥ ((vGram F)ᵀ *ᵥ xℂ)
    let lx : Fin F.q → ℂ := fun γ ↦ ((vMatLx F x *ᵥ x) γ : ℂ)
    let lxx : Fin F.q → ℂ := fun γ ↦ ((vMatLx F x *ᵥ (vMatLx F x *ᵥ x)) γ : ℂ)
    chernCurv4 h (mixedVec F x) (mixedVec F x) (mixedVec F x) (mixedVec F x) =
      (star u ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ u)) +
        ∑ a : Fin F.m, (Complex.normSq (xℂ ⬝ᵥ ((vGram F * mixedMatS F a) *ᵥ xℂ)) : ℂ) -
        (lx ⬝ᵥ (vGram F *ᵥ lx)) -
        ((2 * (xℂ ⬝ᵥ (vGram F *ᵥ lxx)).re : ℝ) : ℂ) := by
  intro xℂ Lxℂ u lx lxx
  let Lyℂ : Matrix (Fin F.q) (Fin F.q) ℂ := (vMatLx F (vMatLx F x *ᵥ x)).map Complex.ofReal
  have hlx : lx = Lxℂ *ᵥ xℂ := by ext γ; simp [lx, Lxℂ, xℂ, Matrix.mulVec, dotProduct]
  have hlxx : lxx = Lxℂ *ᵥ lx := by ext γ; simp [lxx, Lxℂ, lx, Matrix.mulVec, dotProduct]
  have hLy_x : Lyℂ *ᵥ xℂ = lxx := by
    rw [hlxx]; ext δ
    have hLy_entry : ∀ γ, Lyℂ δ γ = ∑ ζ, lx ζ * (vStructA F ζ γ δ : ℂ) := fun γ ↦ by
      simp only [Lyℂ, lx, Matrix.map_apply, vMatLx_apply, vMatL_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
    have hLx_entry : ∀ ζ, Lxℂ δ ζ = ∑ γ, xℂ γ * (vStructA F γ ζ δ : ℂ) := fun ζ ↦ by
      simp only [Lxℂ, xℂ, Matrix.map_apply, vMatLx_apply, vMatL_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
    simp only [Matrix.mulVec, dotProduct, hLy_entry, hLx_entry, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [vStructA_comm F htwo ζ γ δ]; ring
  let Smat : Matrix (Fin F.q) (Fin F.q) ℂ := Matrix.of fun δ γ ↦
    ∑ a : Fin F.m, (∑ β : Fin F.q, (x β : ℂ) * star (mixedMatS F a δ β)) *
      (∑ α : Fin F.q, (x α : ℂ) * ∑ ζ : Fin F.q, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ)
  let C : Matrix (Fin F.q) (Fin F.q) ℂ := Matrix.of fun δ γ ↦
    ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
      curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxV δ) (fsIdxV γ)
  have hC_eq : C = -(((vGram F)ᵀ)⁻¹ * Lxℂᵀ * (vGram F)ᵀ * Lxℂ) +
      Lxℂ * ((vGram F)ᵀ)⁻¹ * Lxℂᵀ * (vGram F)ᵀ + Smat -
      (((vGram F)ᵀ)⁻¹ * Lyℂᵀ * (vGram F)ᵀ + Lyℂ) := by
    have hLx : Lxℂ = ∑ α : Fin F.q, (x α : ℂ) • vMatLC F α := vMatLxC_eq_sum F x
    have hLy : Lyℂ = ∑ α : Fin F.q, ∑ β : Fin F.q,
        ((x α : ℂ) * (x β : ℂ)) • ∑ ζ : Fin F.q, (vStructA F α β ζ : ℂ) • vMatLC F ζ := by
      ext δ γ
      simp only [Lyℂ, vMatLC, Matrix.map_apply, vMatLx_apply, vMatL_apply, Matrix.mulVec,
        dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun ζ _ ↦ by ring)
    have ht1 : (∑ α : Fin F.q, ∑ β : Fin F.q, ((x α : ℂ) * (x β : ℂ)) •
          (((vGram F)ᵀ)⁻¹ * (vMatLC F α)ᵀ * (vGram F)ᵀ * vMatLC F β)) =
        ((vGram F)ᵀ)⁻¹ * Lxℂᵀ * (vGram F)ᵀ * Lxℂ := by
      conv_rhs =>
        rw [hLx, Matrix.transpose_sum]
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.transpose_smul, Matrix.mul_smul,
          Matrix.smul_mul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        rw [mul_comm (x α : ℂ) (x β : ℂ)]
    have ht2 : (∑ α : Fin F.q, ∑ β : Fin F.q, ((x α : ℂ) * (x β : ℂ)) •
          (vMatLC F β * ((vGram F)ᵀ)⁻¹ * (vMatLC F α)ᵀ * (vGram F)ᵀ)) =
        Lxℂ * ((vGram F)ᵀ)⁻¹ * Lxℂᵀ * (vGram F)ᵀ := by
      rw [hLx, Matrix.transpose_sum]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.transpose_smul, Matrix.mul_smul,
        Matrix.smul_mul, Finset.smul_sum, smul_smul]
    have ht4 : (∑ α : Fin F.q, ∑ β : Fin F.q, ((x α : ℂ) * (x β : ℂ)) •
          ∑ ζ : Fin F.q, (vStructA F α β ζ : ℂ) •
            (((vGram F)ᵀ)⁻¹ * (vMatLC F ζ)ᵀ * (vGram F)ᵀ)) =
        ((vGram F)ᵀ)⁻¹ * Lyℂᵀ * (vGram F)ᵀ := by
      rw [hLy, Matrix.transpose_sum]
      simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
    ext δ γ
    simp only [C, Matrix.of_apply, curvMat_fsIdxV_four htwo F hF0]
    have ht1' := congrFun (congrFun ht1 δ) γ
    have ht2' := congrFun (congrFun ht2 δ) γ
    have ht4' := congrFun (congrFun ht4 δ) γ
    have ht5' := congrFun (congrFun hLy δ) γ
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at ht1' ht2' ht4' ht5'
    have ht3' : (∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
          ∑ a : Fin F.m, star (mixedMatS F a δ β) *
            ∑ ζ : Fin F.q, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ) = Smat δ γ := by
      simp only [Smat, Matrix.of_apply]
      have hswap : ∀ α : Fin F.q, (∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
            ∑ a : Fin F.m, star (mixedMatS F a δ β) *
              ∑ ζ : Fin F.q, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ) =
          ∑ a : Fin F.m, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
            (star (mixedMatS F a δ β) *
              ∑ ζ : Fin F.q, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ) := fun α ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
      simp_rw [hswap]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
      have hlhs : ∀ β α, (x α : ℂ) * (x β : ℂ) *
          (star (mixedMatS F a δ β) * ∑ ζ, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ) =
          ∑ ζ, (x α : ℂ) * (x β : ℂ) *
            (star (mixedMatS F a δ β) * (mixedMatS F a ζ α * (vGram F)ᵀ ζ γ)) :=
        fun β α ↦ by rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hlhs, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦
        Finset.sum_congr rfl fun ζ _ ↦ by ring
    simp only [mul_sub, mul_add, mul_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
    rw [ht1', ht2', ht3', ht4', ← ht5']; ring
  have hfour : chernCurv4 h (mixedVec F x) (mixedVec F x) (mixedVec F x) (mixedVec F x) =
      (vGram F *ᵥ xℂ) ⬝ᵥ (C *ᵥ xℂ) := chernCurv4_mixedVec_four F x
  rw [hfour, hC_eq]
  have hp1 : (vGram F *ᵥ xℂ) ⬝ᵥ ((-(((vGram F)ᵀ)⁻¹ * Lxℂᵀ * (vGram F)ᵀ * Lxℂ)) *ᵥ xℂ) =
      -(lx ⬝ᵥ (vGram F *ᵥ lx)) := by
    have hassoc : -(((vGram F)ᵀ)⁻¹ * Lxℂᵀ * (vGram F)ᵀ * Lxℂ) =
        ((vGram F)ᵀ)⁻¹ * (-(Lxℂᵀ * ((vGram F)ᵀ * Lxℂ))) := by simp [Matrix.mul_assoc]
    rw [hassoc, vGram_mulVec_dotProduct_inv_mul F _ xℂ xℂ, Matrix.neg_mulVec, dotProduct_neg,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← hlx,
      ← Matrix.mulVec_mulVec, ← hlx, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm]
  have hp2 : (vGram F *ᵥ xℂ) ⬝ᵥ ((Lxℂ * ((vGram F)ᵀ)⁻¹ * Lxℂᵀ * (vGram F)ᵀ) *ᵥ xℂ) =
      star u ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ u) := by
    have hassoc : Lxℂ * ((vGram F)ᵀ)⁻¹ * Lxℂᵀ * (vGram F)ᵀ =
        Lxℂ * (((vGram F)ᵀ)⁻¹ * (Lxℂᵀ * (vGram F)ᵀ)) := by simp [Matrix.mul_assoc]
    have hleft : (vGram F *ᵥ xℂ) ᵥ* Lxℂ = star u := by
      ext α
      have hherm : ∀ β γ : Fin F.q, star ((vGram F)ᵀ β γ) = vGram F β γ := fun β γ ↦ by
        simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
          Matrix.ext_iff.mpr (vGram_conjTranspose F) β γ
      have hL : ∀ β, star (Lxℂᵀ α β) = Lxℂᵀ α β := fun β ↦ by simp [Lxℂ]
      have hx : ∀ γ, star (xℂ γ) = xℂ γ := fun γ ↦ by simp [xℂ]
      simp only [u, Pi.star_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul',
        hherm, hL, hx]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [mul_comm]; rfl
    rw [hassoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hleft,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hp34 : (vGram F *ᵥ xℂ) ⬝ᵥ ((((vGram F)ᵀ)⁻¹ * Lyℂᵀ * (vGram F)ᵀ + Lyℂ) *ᵥ xℂ) =
      ((2 * (xℂ ⬝ᵥ (vGram F *ᵥ lxx)).re : ℝ) : ℂ) := by
    have h3 : (vGram F *ᵥ xℂ) ⬝ᵥ ((((vGram F)ᵀ)⁻¹ * Lyℂᵀ * (vGram F)ᵀ) *ᵥ xℂ) =
        xℂ ⬝ᵥ (vGram F *ᵥ lxx) := by
      have hassoc : ((vGram F)ᵀ)⁻¹ * Lyℂᵀ * (vGram F)ᵀ =
          ((vGram F)ᵀ)⁻¹ * (Lyℂᵀ * (vGram F)ᵀ) := Matrix.mul_assoc _ _ _
      rw [hassoc, vGram_mulVec_dotProduct_inv_mul F _ xℂ xℂ, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hLy_x,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have h4 : (vGram F *ᵥ xℂ) ⬝ᵥ (Lyℂ *ᵥ xℂ) = star (xℂ ⬝ᵥ (vGram F *ᵥ lxx)) := by
      have hrx : star xℂ = xℂ := funext fun α ↦ Complex.conj_ofReal _
      have hrl : star lxx = lxx := funext fun α ↦ Complex.conj_ofReal _
      rw [hLy_x, star_dotProduct_vGram_mulVec F xℂ lxx, hrx, hrl]
    rw [Matrix.add_mulVec, dotProduct_add, h3, h4, ← starRingEnd_apply, Complex.add_conj]
  have hS_part : (vGram F *ᵥ xℂ) ⬝ᵥ (Smat *ᵥ xℂ) =
      ∑ a : Fin F.m, (Complex.normSq (xℂ ⬝ᵥ ((vGram F * mixedMatS F a) *ᵥ xℂ)) : ℂ) := by
    have h1 : ∀ a : Fin F.m, (Complex.normSq (xℂ ⬝ᵥ ((vGram F * mixedMatS F a) *ᵥ xℂ)) : ℂ) =
        ∑ δ : Fin F.q, ∑ γ : Fin F.q, (vGram F *ᵥ xℂ) δ *
          ((∑ β, (x β : ℂ) * star (mixedMatS F a δ β)) *
            (∑ α, (x α : ℂ) * ∑ ζ, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ) * xℂ γ) := fun a ↦ by
      rw [← Complex.mul_conj, starRingEnd_apply, mul_comm]
      have hfac1 : (xℂ ⬝ᵥ ((vGram F * mixedMatS F a) *ᵥ xℂ)) =
          ∑ γ : Fin F.q, (∑ α : Fin F.q, (x α : ℂ) *
            ∑ ζ : Fin F.q, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ) * xℂ γ := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, xℂ]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [mul_comm]; congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun ζ _ ↦ by
          rw [Matrix.transpose_apply]; ring
      have hfac2 : star (xℂ ⬝ᵥ ((vGram F * mixedMatS F a) *ᵥ xℂ)) =
          ∑ δ : Fin F.q, (vGram F *ᵥ xℂ) δ *
            (∑ β : Fin F.q, (x β : ℂ) * star (mixedMatS F a δ β)) := by
        have hrx : star xℂ = xℂ := funext fun α ↦ Complex.conj_ofReal _
        rw [← Matrix.mulVec_mulVec, star_dotProduct_vGram_mulVec, hrx]
        refine Finset.sum_congr rfl fun δ _ ↦ congrArg _ ?_
        have hxb : ∀ β : Fin F.q, star (xℂ β) = xℂ β := fun β ↦ by simp [xℂ]
        simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', hxb]
        exact Finset.sum_congr rfl fun β _ ↦ by dsimp only [xℂ]; ring
      rw [hfac2, hfac1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun δ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
    have hL : (vGram F *ᵥ xℂ) ⬝ᵥ (Smat *ᵥ xℂ) =
        ∑ δ : Fin F.q, ∑ γ : Fin F.q, ∑ a : Fin F.m, (vGram F *ᵥ xℂ) δ *
          ((∑ β, (x β : ℂ) * star (mixedMatS F a δ β)) *
            (∑ α, (x α : ℂ) * ∑ ζ, mixedMatS F a ζ α * (vGram F)ᵀ ζ γ) * xℂ γ) := by
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      change (vGram F *ᵥ xℂ) δ * (∑ γ : Fin F.q, Smat δ γ * xℂ γ) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [Smat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [hL]
    simp_rw [h1]
    exact (Finset.sum_congr rfl fun δ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_add, hp1, hp2, hS_part, hp34]; ring

end MixedMiddleCurvature

section MixedMainTheorems

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
variable {h : IsHermitianLieAlgebra J g}

omit [FiniteDimensional ℝ L] in
private lemma vMul_repr_eq_vMatLx_mulVec (F : AdmissibleFrame h) (y u : fsV J g) :
    (fun γ ↦ F.vBasis.repr (vMul F y u) γ) =
      vMatLx F (fun α ↦ F.vBasis.repr y α) *ᵥ (fun β ↦ F.vBasis.repr u β) := by
  ext γ
  conv_lhs => rw [← F.vBasis.sum_repr y, ← F.vBasis.sum_repr u]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, vMul_basis,
    Finset.sum_apply', Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.mulVec, dotProduct, vMatLx_apply, vMatL_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring

omit [FiniteDimensional ℝ L] in
private lemma vMatLx_add (F : AdmissibleFrame h) (x y : Fin F.q → ℝ) :
    vMatLx F (x + y) = vMatLx F x + vMatLx F y := by
  ext γ β; simp [vMatLx_apply, add_mul, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ L] in
private lemma vMatLx_smul (F : AdmissibleFrame h) (t : ℝ) (x : Fin F.q → ℝ) :
    vMatLx F (t • x) = t • vMatLx F x := by
  ext γ β; simp [vMatLx_apply, Finset.mul_sum, mul_assoc]

omit [FiniteDimensional ℝ L] in
private lemma vStructA_eq_zero_of_vPow_two_eq_bot (F : AdmissibleFrame h) (hpow2 : vPow F 2 = ⊥)
    (α β γ : Fin F.q) : vStructA F α β γ = 0 := by
  have hm : vMul F (F.vBasis α) (F.vBasis β) = 0 := by
    have hmem : vMul F (F.vBasis α) (F.vBasis β) ∈ vPow F 2 := by
      rw [vPow_two]; exact Submodule.subset_span ⟨F.vBasis α, F.vBasis β, rfl⟩
    rwa [hpow2, Submodule.mem_bot] at hmem
  simpa [vMul_basis, Module.Basis.repr_self, Finsupp.single_apply] using
    congrArg (fun v ↦ F.vBasis.repr v γ) hm

private lemma chernCurv4_diag_eq_zero_of_const0 (h : IsHermitianLieAlgebra J g)
    (hc0 : HasConstChernHSC h 0) (Z : oneZeroSpace h.isComplex) :
    chernCurv4 h Z Z Z Z = 0 := by
  by_cases hZ : Z = 0
  · subst hZ; rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_one, zero_mul]
  · have hsc := hc0 Z hZ
    rw [chernHSC_def] at hsc
    have hre : (chernCurv4 h Z Z Z Z).re = 0 := by
      rw [div_eq_zero_iff] at hsc
      exact hsc.resolve_right (pow_ne_zero 2 (normSqOneZero_pos_of_ne_zero h hZ).ne')
    exact Complex.ext hre (chernCurv4_self_im h Z)

/-- **Lemma 5.4 (`arXiv:2610.34820`, Eqs. (47)–(49))**: Under unimodularity, two-step solvability,
mixed Freibert–Swann type, and constant Chern HSC, every `u ∈ vPow F 2` and `z : fsV J g` with
`∀ w, vMul F w z = 0` satisfy `u^T G z = 0`, and consequently `vPow F 2 = ⊥`. -/
theorem lem_annihilator [LieAlgebra.IsUnimodular ℝ L]
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hmix : IsMixedFreibertSwannType L J g) {c : ℝ} (hc : HasConstChernHSC h c)
    (F : AdmissibleFrame h) :
    (∀ u ∈ vPow F 2, ∀ z : fsV J g, (∀ w : fsV J g, vMul F w z = 0) →
      (fun α ↦ (F.vBasis.repr u α : ℂ)) ⬝ᵥ
        (vGram F *ᵥ fun α ↦ (F.vBasis.repr z α : ℂ)) = 0) ∧
    vPow F 2 = ⊥ := by
  obtain ⟨hc0, _, _⟩ := lem_mixed_zero h htwo hmix hc
  obtain ⟨hnil, hnil_mat⟩ := lem_nilpotent h htwo hmix hc F
  have hF0 : ∀ z : Fin F.q → ℝ, mixedMatF F z = 0 := fun z ↦ (hnil_mat z).1
  have hconst0 : HasConstChernHSC h 0 := hc0 ▸ hc
  have hcurv0 : ∀ x : Fin F.q → ℝ,
      chernCurv4 h (mixedVec F x) (mixedVec F x) (mixedVec F x) (mixedVec F x) = 0 :=
    fun x ↦ chernCurv4_diag_eq_zero_of_const0 h hconst0 (mixedVec F x)
  have heq47 : ∀ u ∈ vPow F 2, ∀ z : fsV J g, (∀ w : fsV J g, vMul F w z = 0) →
      (fun α ↦ (F.vBasis.repr u α : ℂ)) ⬝ᵥ
        (vGram F *ᵥ fun α ↦ (F.vBasis.repr z α : ℂ)) = 0 := by
    intro u hu z hz_ann
    let zv : Fin F.q → ℝ := fun α ↦ F.vBasis.repr z α
    let zℂ : Fin F.q → ℂ := fun α ↦ (zv α : ℂ)
    have hLy_z : ∀ y : Fin F.q → ℝ, vMatLx F y *ᵥ zv = 0 := fun y ↦ by
      let yw : fsV J g := ∑ α : Fin F.q, y α • F.vBasis α
      have hyw : (fun α ↦ F.vBasis.repr yw α) = y := by
        ext α; simp [yw, Module.Basis.repr_self, Finsupp.single_apply]
      have h0 := vMul_repr_eq_vMatLx_mulVec F yw z
      rw [hz_ann yw, hyw] at h0
      ext γ; simpa using (congrFun h0 γ).symm
    have hLz : vMatLx F zv = 0 := by
      ext γ β
      have h0 := hLy_z (Pi.single β (1 : ℝ))
      have hcomm : vMatLx F zv *ᵥ Pi.single β (1 : ℝ) =
          vMatLx F (Pi.single β (1 : ℝ)) *ᵥ zv := by
        ext δ; simp only [Matrix.mulVec, dotProduct, vMatLx_apply, vMatL_apply]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun ε _ ↦ by
          rw [vStructA_comm F htwo α ε δ]; ring
      have h1 := congrFun hcomm γ
      rw [h0] at h1
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
    have heq49 : ∀ a : Fin F.m, zℂ ⬝ᵥ ((vGram F * mixedMatS F a) *ᵥ zℂ) = 0 := by
      have h48z := chernCurv4_mixedVec_diag_eq48 htwo F hF0 zv
      have hLxC : (vMatLx F zv).map Complex.ofReal = 0 := by rw [hLz]; simp
      have hlx : (fun γ ↦ ((vMatLx F zv *ᵥ zv) γ : ℂ)) = 0 := by ext γ; simp [hLz]
      have hlxx : (fun γ ↦ ((vMatLx F zv *ᵥ (vMatLx F zv *ᵥ zv)) γ : ℂ)) = 0 := by
        ext γ; simp [hLz]
      rw [hcurv0 zv, hLxC, hlx, hlxx] at h48z
      simp only [Matrix.transpose_zero, Matrix.zero_mulVec, star_zero, Matrix.mulVec_zero,
        dotProduct_zero, zero_add, Complex.zero_re, mul_zero, Complex.ofReal_zero,
        sub_zero] at h48z
      have hre := congrArg Complex.re h48z
      simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at hre
      exact fun a ↦ Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        Complex.normSq_nonneg _).mp hre.symm a (Finset.mem_univ a))
    have huz_zero : ∀ y : Fin F.q → ℝ,
        ((vMatLx F y).map Complex.ofReal)ᵀ *ᵥ ((vGram F)ᵀ *ᵥ zℂ) = 0 := by
      intro y
      let yℂ : Fin F.q → ℂ := fun α ↦ (y α : ℂ)
      let Lyℂ : Matrix (Fin F.q) (Fin F.q) ℂ := (vMatLx F y).map Complex.ofReal
      let uy : Fin F.q → ℂ := Lyℂᵀ *ᵥ ((vGram F)ᵀ *ᵥ yℂ)
      let uz : Fin F.q → ℂ := Lyℂᵀ *ᵥ ((vGram F)ᵀ *ᵥ zℂ)
      let ly : Fin F.q → ℂ := fun γ ↦ ((vMatLx F y *ᵥ y) γ : ℂ)
      let lyy : Fin F.q → ℂ := fun γ ↦ ((vMatLx F y *ᵥ (vMatLx F y *ᵥ y)) γ : ℂ)
      let M : Fin F.m → Matrix (Fin F.q) (Fin F.q) ℂ := fun a ↦ vGram F * mixedMatS F a
      let A : Fin F.m → ℂ := fun a ↦ yℂ ⬝ᵥ (M a *ᵥ yℂ)
      let B : Fin F.m → ℂ := fun a ↦ yℂ ⬝ᵥ (M a *ᵥ zℂ) + zℂ ⬝ᵥ (M a *ᵥ yℂ)
      let C0 : ℂ := (star uy ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ uy)) +
        ∑ a : Fin F.m, (Complex.normSq (A a) : ℂ) - (ly ⬝ᵥ (vGram F *ᵥ ly)) -
        ((2 * (yℂ ⬝ᵥ (vGram F *ᵥ lyy)).re : ℝ) : ℂ)
      let C1 : ℂ := (star uy ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ uz) + star uz ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ uy)) +
        ∑ a : Fin F.m, (A a * star (B a) + B a * star (A a)) -
        ((2 * (zℂ ⬝ᵥ (vGram F *ᵥ lyy)).re : ℝ) : ℂ)
      let C2 : ℂ := (star uz ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ uz)) +
        ∑ a : Fin F.m, (Complex.normSq (B a) : ℂ)
      have hquad : ∀ t : ℝ, (0 : ℂ) = C0 + (t : ℂ) * C1 + (t : ℂ) ^ 2 * C2 := by
        intro t
        have h48 := chernCurv4_mixedVec_diag_eq48 htwo F hF0 (y + t • zv)
        rw [hcurv0 (y + t • zv)] at h48
        have hL_xt : vMatLx F (y + t • zv) = vMatLx F y := by
          rw [vMatLx_add, vMatLx_smul, hLz, smul_zero, add_zero]
        have hlx_xt : vMatLx F (y + t • zv) *ᵥ (y + t • zv) = vMatLx F y *ᵥ y := by
          rw [hL_xt, Matrix.mulVec_add, Matrix.mulVec_smul, hLy_z y, smul_zero, add_zero]
        have hxℂ_xt : (fun α ↦ ((y + t • zv) α : ℂ)) = yℂ + (t : ℂ) • zℂ := by
          ext α; simp [yℂ, zℂ, zv]
        have hu_xt : ((vMatLx F (y + t • zv)).map Complex.ofReal)ᵀ *ᵥ
              ((vGram F)ᵀ *ᵥ fun α ↦ ((y + t • zv) α : ℂ)) = uy + (t : ℂ) • uz := by
          rw [hL_xt, hxℂ_xt]; change Lyℂᵀ *ᵥ ((vGram F)ᵀ *ᵥ (yℂ + (t : ℂ) • zℂ)) = uy + (t : ℂ) • uz
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
        have hu_term : star (uy + (t : ℂ) • uz) ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ (uy + (t : ℂ) • uz)) =
            (star uy ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ uy)) +
              (t : ℂ) * (star uy ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ uz) +
                star uz ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ uy)) +
              (t : ℂ) ^ 2 * (star uz ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ uz)) := by
          have hst : star (uy + (t : ℂ) • uz) = star uy + (t : ℂ) • star uz :=
            funext fun α ↦ by simp
          rw [hst, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
            add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
          simp only [smul_eq_mul]; ring
        have hS_term : ∀ a : Fin F.m,
            (Complex.normSq ((yℂ + (t : ℂ) • zℂ) ⬝ᵥ (M a *ᵥ (yℂ + (t : ℂ) • zℂ))) : ℂ) =
              (Complex.normSq (A a) : ℂ) + (t : ℂ) * (A a * star (B a) + B a * star (A a)) +
                (t : ℂ) ^ 2 * (Complex.normSq (B a) : ℂ) := fun a ↦ by
          have hlin :
              (yℂ + (t : ℂ) • zℂ) ⬝ᵥ (M a *ᵥ (yℂ + (t : ℂ) • zℂ)) = A a + (t : ℂ) * B a := by
            have hz0 : zℂ ⬝ᵥ (M a *ᵥ zℂ) = 0 := heq49 a
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
              add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
              hz0]
            simp only [A, B, smul_eq_mul]; ring
          rw [hlin, ← Complex.mul_conj, ← Complex.mul_conj (A a), ← Complex.mul_conj (B a)]
          simp only [map_add, map_mul, Complex.conj_ofReal, ← Complex.star_def]; ring
        have hre_term : ((2 * ((yℂ + (t : ℂ) • zℂ) ⬝ᵥ (vGram F *ᵥ lyy)).re : ℝ) : ℂ) =
            ((2 * (yℂ ⬝ᵥ (vGram F *ᵥ lyy)).re : ℝ) : ℂ) +
              (t : ℂ) * ((2 * (zℂ ⬝ᵥ (vGram F *ᵥ lyy)).re : ℝ) : ℂ) := by
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
          push_cast; ring
        rw [h48]; dsimp only [M] at hS_term ⊢
        rw [hu_xt, hxℂ_xt, hlx_xt, hL_xt, hu_term, hre_term]
        simp_rw [hS_term]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, C0, C1, C2]; ring
      have hc2 : C2 = 0 := by
        have hcomb : (2 : ℂ) * C2 = 0 := by
          have h1 := hquad 1; have hm1 := hquad (-1); have h0 := hquad 0
          calc (2 : ℂ) * C2
              = (C0 + (1 : ℝ) * C1 + ((1 : ℝ) : ℂ) ^ 2 * C2) +
                  (C0 + ((-1 : ℝ) : ℂ) * C1 + ((-1 : ℝ) : ℂ) ^ 2 * C2) -
                  2 * (C0 + ((0 : ℝ) : ℂ) * C1 + ((0 : ℝ) : ℂ) ^ 2 * C2) := by push_cast; ring
            _ = 0 := by rw [← h1, ← hm1, ← h0]; ring
        exact (mul_eq_zero.mp hcomb).resolve_left two_ne_zero
      have hre := congrArg Complex.re hc2
      simp only [C2, Complex.add_re, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
      have huz_nn := posDef_star_dotProduct_nonneg (vGram_transpose_inv_posDef F) uz
      have huz_re0 : (star uz ⬝ᵥ (((vGram F)ᵀ)⁻¹ *ᵥ uz)).re = 0 := by
        linarith [Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ Complex.normSq_nonneg (B a)]
      exact (posDef_star_dotProduct_eq_zero_iff (vGram_transpose_inv_posDef F) uz).mp
        (Complex.ext huz_re0 huz_nn.2)
    have hmul_zero : ∀ y w : fsV J g,
        (fun α ↦ (F.vBasis.repr (vMul F y w) α : ℂ)) ⬝ᵥ (vGram F *ᵥ zℂ) = 0 := by
      intro y w
      let yv : Fin F.q → ℝ := fun α ↦ F.vBasis.repr y α
      let wℂ : Fin F.q → ℂ := fun α ↦ (F.vBasis.repr w α : ℂ)
      let aℂ : Fin F.q → ℂ := fun α ↦ (F.vBasis.repr (vMul F y w) α : ℂ)
      have ha_eq : aℂ = (vMatLx F yv).map Complex.ofReal *ᵥ wℂ := by
        have hm := congrFun (vMul_repr_eq_vMatLx_mulVec F y w)
        ext α; have hmα := hm α
        simp only [aℂ, yv, wℂ, Matrix.mulVec, dotProduct, Matrix.map_apply] at hmα ⊢
        exact_mod_cast hmα
      have hdot0 : aℂ ⬝ᵥ ((vGram F)ᵀ *ᵥ zℂ) = 0 := by
        rw [ha_eq, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
          huz_zero yv, dotProduct_zero]
      have hra : star aℂ = aℂ := funext fun α ↦ Complex.conj_ofReal _
      have hrz : star zℂ = zℂ := funext fun α ↦ Complex.conj_ofReal _
      have hconj : star (aℂ ⬝ᵥ (vGram F *ᵥ zℂ)) = aℂ ⬝ᵥ ((vGram F)ᵀ *ᵥ zℂ) := by
        rw [star_dotProduct_vGram_mulVec F aℂ zℂ, hra, hrz, dotProduct_comm,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      rw [hdot0, star_eq_zero] at hconj; exact hconj
    rw [vPow_two] at hu
    induction hu using Submodule.span_induction with
    | mem _ hmem => rcases hmem with ⟨y, w, rfl⟩; exact hmul_zero y w
    | zero => simp
    | add u₁ u₂ _ _ ih1 ih2 =>
      have hlin : (fun α ↦ (F.vBasis.repr (u₁ + u₂) α : ℂ)) =
          (fun α ↦ (F.vBasis.repr u₁ α : ℂ)) + (fun α ↦ (F.vBasis.repr u₂ α : ℂ)) :=
        funext fun α ↦ by simp
      rw [hlin, add_dotProduct, ih1, ih2, add_zero]
    | smul r u₁ _ ih1 =>
      have hlin : (fun α ↦ (F.vBasis.repr (r • u₁) α : ℂ)) =
          (r : ℂ) • (fun α ↦ (F.vBasis.repr u₁ α : ℂ)) := funext fun α ↦ by simp
      rw [hlin, smul_dotProduct, ih1, smul_zero]
  refine ⟨heq47, ?_⟩
  by_contra hne
  obtain ⟨z, hz_mem, hz0, hz_ann⟩ := exists_annihilator_of_vPow_two_ne_bot F hnil hne
  have hzz := heq47 z hz_mem z hz_ann
  rw [vGram_real_eq_zero_iff F] at hzz
  apply hz0; apply F.vBasis.repr.injective; ext α; simp [congrFun hzz α]

private lemma mixed_H0_mul_E_skew [LieAlgebra.IsUnimodular ℝ L]
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hmix : IsMixedFreibertSwannType L J g) {c : ℝ} (hc : HasConstChernHSC h c)
    (F : AdmissibleFrame h) (a : Fin F.m) :
    (mixedMatH0 F * mixedMatE F a)ᵀ = -(mixedMatH0 F * mixedMatE F a) := by
  classical
  obtain ⟨hc0, _, hZ_skew⟩ := lem_mixed_zero h htwo hmix hc
  obtain ⟨_, hnil_mat⟩ := lem_nilpotent h htwo hmix hc F
  have hF0 : ∀ z : Fin F.q → ℝ, mixedMatF F z = 0 := fun z ↦ (hnil_mat z).1
  have hpow2 : vPow F 2 = ⊥ := (lem_annihilator h htwo hmix hc F).2
  have hconst0 : HasConstChernHSC h 0 := hc0 ▸ hc
  have hL0 : ∀ x : Fin F.q → ℝ, vMatLx F x = 0 := by
    intro x; ext γ β
    have hA' : ∀ δ, vStructA F β δ γ = 0 := fun δ ↦ by
      have hm : vMul F (F.vBasis β) (F.vBasis δ) = 0 := by
        have hmem : vMul F (F.vBasis β) (F.vBasis δ) ∈ vPow F 2 := by
          rw [vPow_two]; exact Submodule.subset_span ⟨F.vBasis β, F.vBasis δ, rfl⟩
        rwa [hpow2, Submodule.mem_bot] at hmem
      simpa [vMul_basis, Module.Basis.repr_self, Finsupp.single_apply] using
        congrArg (fun v ↦ F.vBasis.repr v γ) hm
    simp only [vMatLx_apply, vMatL_apply]
    exact Finset.sum_eq_zero fun δ _ ↦ by rw [vStructA_comm F htwo δ β γ, hA' δ, mul_zero]
  have hsingle : ∀ u : Fin F.q,
      (fun γ ↦ ((Pi.single u (1 : ℝ) : Fin F.q → ℝ) γ : ℂ)) = Pi.single u (1 : ℂ) :=
    fun u ↦ funext fun γ ↦ by simp only [Pi.single_apply]; split_ifs <;> simp
  have hGS_skew : (vGram F * mixedMatS F a)ᵀ = -(vGram F * mixedMatS F a) := by
    have hquad0 : ∀ x : Fin F.q → ℝ,
        (fun α ↦ (x α : ℂ)) ⬝ᵥ ((vGram F * mixedMatS F a) *ᵥ fun α ↦ (x α : ℂ)) = 0 := by
      intro x
      have hx0 := chernCurv4_diag_eq_zero_of_const0 h hconst0 (mixedVec F x)
      have h48 := chernCurv4_mixedVec_diag_eq48 htwo F hF0 x
      rw [hx0] at h48
      have hLxC : (vMatLx F x).map Complex.ofReal = 0 := by rw [hL0 x]; simp
      have hlx : (fun γ ↦ ((vMatLx F x *ᵥ x) γ : ℂ)) = 0 := funext fun γ ↦ by simp [hL0 x]
      have hlxx : (fun γ ↦ ((vMatLx F x *ᵥ (vMatLx F x *ᵥ x)) γ : ℂ)) = 0 :=
        funext fun γ ↦ by simp [hL0 x]
      rw [hLxC, hlx, hlxx] at h48
      simp only [Matrix.transpose_zero, Matrix.zero_mulVec, star_zero, Matrix.mulVec_zero,
        dotProduct_zero, zero_add, Complex.zero_re, mul_zero, Complex.ofReal_zero, sub_zero] at h48
      have hre := congrArg Complex.re h48
      simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at hre
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        Complex.normSq_nonneg _).mp hre.symm a (Finset.mem_univ a))
    have hdiag : ∀ α : Fin F.q, (vGram F * mixedMatS F a) α α = 0 := fun α ↦ by
      have h0 := hquad0 (Pi.single α (1 : ℝ))
      rw [hsingle α] at h0; simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h0
    ext α β
    have h0 := hquad0 (Pi.single α (1 : ℝ) + Pi.single β (1 : ℝ))
    have hvec : (fun γ ↦ (((Pi.single α (1 : ℝ) + Pi.single β (1 : ℝ) : Fin F.q → ℝ) γ) : ℂ)) =
        Pi.single α (1 : ℂ) + Pi.single β (1 : ℂ) := by
      rw [← hsingle α, ← hsingle β]; ext γ; simp
    rw [hvec, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct] at h0
    have hp : ∀ u v : Fin F.q,
        (Pi.single u (1 : ℂ) : Fin F.q → ℂ) ⬝ᵥ
          ((vGram F * mixedMatS F a) *ᵥ Pi.single v (1 : ℂ)) =
          (vGram F * mixedMatS F a) u v :=
      fun u v ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hp α α, hp α β, hp β α, hp β β, hdiag α, hdiag β, zero_add, add_zero] at h0
    rw [Matrix.transpose_apply, Matrix.neg_apply]; exact eq_neg_of_add_eq_zero_left h0
  have hQ_eq : ∀ (i : Fin F.r) (α : Fin F.q),
      mixedMatQa F a i α = -(vGram F * mixedMatK F a) α i := fun i α ↦ by
    have h0 := congrFun (congrFun (hnil_mat (Pi.single α (1 : ℝ))).2 i) a
    have hsingle' : ∀ β : Fin F.q, ((Pi.single α (1 : ℝ) : Fin F.q → ℝ) β : ℂ) =
        if β = α then 1 else 0 := fun β ↦ by
      have hs := congrFun (hsingle α) β; simpa [Pi.single_apply] using hs
    simp only [Matrix.add_apply, mixedMatQ_apply, mixedMatXi_apply, hsingle',
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.zero_apply] at h0
    rw [mixedMatQa_apply]; exact eq_neg_of_add_eq_zero_left h0
  have hentry : ∀ p k : Fin F.r ⊕ Fin F.q,
      (mixedMatH0 F * mixedMatE F a) p k = match p, k with
        | Sum.inl i, Sum.inl j => mixedMatZ F a i j
        | Sum.inl i, Sum.inr α => mixedMatQa F a i α
        | Sum.inr α, Sum.inl i => (vGram F * mixedMatK F a) α i
        | Sum.inr α, Sum.inr β => (vGram F * mixedMatS F a) α β := fun p k ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases p with i | α <;> rcases k with j | β <;> simp [Finset.sum_ite_eq, Matrix.mul_apply]
  ext p k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, hentry]
  rcases p with i | α <;> rcases k with j | β <;> dsimp only
  · simp only [mixedMatZ_apply]; exact hZ_skew F a i j
  · rw [hQ_eq i β, neg_neg]
  · rw [hQ_eq j α]
  · exact congrFun (congrFun hGS_skew α) β

@[instance_reducible]
private noncomputable def oneZeroCore (h : IsHermitianLieAlgebra J g) :
    InnerProductSpace.Core ℂ (oneZeroSpace h.isComplex) where
  inner X Y := hermitianMetric h.isComplex g Y X
  conj_inner_symm X Y := by
    rw [starRingEnd_apply]; exact (hermitianMetric_conj_symm h.isSymm X Y).symm
  re_inner_nonneg := normSqOneZero_nonneg h
  add_left X Y Z := hermitianMetric_add_right Z X Y
  smul_left X Y c := by rw [starRingEnd_apply]; exact hermitianMetric_smul_right c Y X
  definite X hX := (normSqOneZero_eq_zero_iff h).mp (by
    rw [← Complex.ofReal_eq_zero, coe_normSqOneZero_eq_hermitianMetric h.isSymm X]; exact hX)

omit [FiniteDimensional ℝ L] in
private lemma coe_sum_oneZero {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    {κ : Type*} (s : Finset κ) (f : κ → oneZeroSpace hJ) :
    ((∑ i ∈ s, f i : oneZeroSpace hJ) : ℂ ⊗[ℝ] L) = ∑ i ∈ s, (f i : ℂ ⊗[ℝ] L) :=
  map_sum (oneZeroSpace hJ).toSubmodule.subtype f s

omit [FiniteDimensional ℝ L] in
private lemma coe_basis_repr {ι : Type*} [Fintype ι]
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    (e : Module.Basis ι ℂ (oneZeroSpace hJ)) (Z : oneZeroSpace hJ) :
    (Z : ℂ ⊗[ℝ] L) = ∑ s : ι, e.repr Z s • (e s : ℂ ⊗[ℝ] L) := by
  have h0 := congrArg Subtype.val (e.sum_repr Z).symm
  rwa [coe_sum_oneZero] at h0

omit [FiniteDimensional ℝ L] in
private lemma sum_lie_finset {κ : Type*} (s : Finset κ) (f : κ → ℂ ⊗[ℝ] L) (w : ℂ ⊗[ℝ] L) :
    ⁅∑ r ∈ s, f r, w⁆ = ∑ r ∈ s, ⁅f r, w⁆ := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih =>
    simp [h, add_lie, ih]

omit [FiniteDimensional ℝ L] in
private lemma lie_sum_finset {κ : Type*} (s : Finset κ) (w : ℂ ⊗[ℝ] L) (f : κ → ℂ ⊗[ℝ] L) :
    ⁅w, ∑ r ∈ s, f r⁆ = ∑ r ∈ s, ⁅w, f r⁆ := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih =>
    simp [h, lie_add, ih]

omit [FiniteDimensional ℝ L] in
private lemma fsDeriv_sup_map_J_invariant
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    ∀ x ∈ fsDeriv L ⊔ (fsDeriv L).map J, J x ∈ fsDeriv L ⊔ (fsDeriv L).map J := by
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, ⟨b₀, hb₀, rfl⟩, rfl⟩
  rw [map_add, hJ.apply_apply]
  exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨a, ha, rfl⟩)
    (Submodule.mem_sup_left ((fsDeriv L).neg_mem hb₀))

omit [FiniteDimensional ℝ L] in
private lemma hermitianMetric_orthogonal_sup_fsW (h : IsHermitianLieAlgebra J g)
    {Z W : oneZeroSpace h.isComplex}
    (hZ : Z ∈ oneZeroSub h.isComplex (fsDeriv L ⊔ (fsDeriv L).map J)
      (fsDeriv_sup_map_J_invariant h.isComplex))
    (hW : W ∈ oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)) :
    hermitianMetric h.isComplex g Z W = 0 := by
  rw [mem_oneZeroSub_iff] at hZ hW
  rw [← oneZeroVec_realPart h.isComplex Z, ← oneZeroVec_realPart h.isComplex W,
    hermitianMetric_oneZeroVec h, (mem_fsW.mp hW) _ hZ, (mem_fsW.mp (fsW_J_mem h _ hW)) _ hZ]
  simp

omit [FiniteDimensional ℝ L] in
private lemma projOneZero_bracket_mem_sup
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (u v : ℂ ⊗[ℝ] L) :
    projOneZero hJ ⁅u, v⁆ ∈ oneZeroSub hJ (fsDeriv L ⊔ (fsDeriv L).map J)
      (fsDeriv_sup_map_J_invariant hJ) := by
  have hbr : ⁅u, v⁆ ∈ complexSub (fsDeriv L) := bracket_mem_complexSub_fsDeriv u v
  rw [mem_complexSub_iff] at hbr
  obtain ⟨x, y, hxy⟩ := TauCeti.exists_one_tmul_add_I_tmul ⁅u, v⁆
  have hx : x ∈ fsDeriv L := by simpa [hxy, TauCeti.realPart_tmul] using hbr.1
  have hy : y ∈ fsDeriv L := by simpa [hxy, TauCeti.imaginaryPart_tmul] using hbr.2
  rw [mem_oneZeroSub_iff, projOneZero_apply_coe, hxy, LinearMap.map_add,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  have hsm : ∀ (c : ℂ) (w : L), c • ((1 : ℂ) ⊗ₜ[ℝ] w) = c ⊗ₜ[ℝ] w := fun c w ↦ by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hcalc : (2⁻¹ : ℂ) • (((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) -
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] J x + Complex.I ⊗ₜ[ℝ] J y)) =
      (2⁻¹ : ℂ) ⊗ₜ[ℝ] (x + J y) + ((2⁻¹ : ℂ) * Complex.I) ⊗ₜ[ℝ] (y - J x) := by
    rw [← hsm 2⁻¹ (x + J y), ← hsm (2⁻¹ * Complex.I) (y - J x), TensorProduct.tmul_add,
      TensorProduct.tmul_sub, ← hsm Complex.I y, ← hsm Complex.I (J y), smul_add,
      ← smul_assoc, smul_eq_mul, Complex.I_mul_I, neg_one_smul, mul_smul]; module
  rw [hcalc, map_add, TauCeti.realPart_tmul, TauCeti.realPart_tmul]
  have hre1 : (2⁻¹ : ℂ).re = (2⁻¹ : ℝ) := by norm_num
  have hre2 : ((2⁻¹ : ℂ) * Complex.I).re = 0 := by norm_num
  rw [hre1, hre2, zero_smul, add_zero]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.mem_sup_left hx)
    (Submodule.mem_sup_right ⟨y, hy, rfl⟩))

omit [FiniteDimensional ℝ L] in
private lemma hermitianMetric_sum_left_finset
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J} {κ : Type*}
    (s : Finset κ) (u : κ → oneZeroSpace hJ) (W : oneZeroSpace hJ) :
    hermitianMetric hJ g (∑ i ∈ s, u i) W = ∑ i ∈ s, hermitianMetric hJ g (u i) W :=
  sum_of_add_hom (fun Z ↦ hermitianMetric hJ g Z W) (hermitianMetric_zero_left _)
    (fun X Y ↦ hermitianMetric_add_left X Y W) s u

omit [FiniteDimensional ℝ L] in
private lemma hermitianMetric_sum_right_finset
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J} {κ : Type*}
    (s : Finset κ) (W : oneZeroSpace hJ) (u : κ → oneZeroSpace hJ) :
    hermitianMetric hJ g W (∑ j ∈ s, u j) = ∑ j ∈ s, hermitianMetric hJ g W (u j) :=
  sum_of_add_hom (hermitianMetric hJ g W) (hermitianMetric_zero_right _)
    (fun X Y ↦ hermitianMetric_add_right W X Y) s u

private lemma exists_orthonormal_oneZeroSub (h : IsHermitianLieAlgebra J g)
    (S : Submodule ℝ L) (hSJ : ∀ x ∈ S, J x ∈ S) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ (oneZeroSub h.isComplex S hSJ))) ℂ
      (oneZeroSub h.isComplex S hSJ),
      ∀ i j, hermitianMetric h.isComplex g (b i).1 (b j).1 = if i = j then 1 else 0 := by
  classical
  have : FiniteDimensional ℂ (oneZeroSpace h.isComplex) :=
    (inferInstance : FiniteDimensional ℂ (oneZeroSpace h.isComplex).toSubmodule)
  let : NormedAddCommGroup (oneZeroSpace h.isComplex) := (oneZeroCore h).toNormedAddCommGroup
  let : InnerProductSpace ℂ (oneZeroSpace h.isComplex) :=
    InnerProductSpace.ofCore (oneZeroCore h).toCore
  let sub := oneZeroSub h.isComplex S hSJ
  have : FiniteDimensional ℂ sub := FiniteDimensional.finiteDimensional_submodule sub
  let ob : OrthonormalBasis (Fin (Module.finrank ℂ sub)) ℂ sub := stdOrthonormalBasis ℂ sub
  refine ⟨ob.toBasis, fun i j ↦ ?_⟩
  have ho := (orthonormal_iff_ite.mp ob.orthonormal) j i
  rw [Submodule.coe_inner] at ho
  change hermitianMetric h.isComplex g (ob i : oneZeroSpace h.isComplex) (ob j) =
    if j = i then 1 else 0 at ho
  by_cases hij : i = j
  · subst hij; simpa using ho
  · simp only [hij, Ne.symm hij, ↓reduceIte] at ho ⊢; exact ho

private lemma matrix_mul_eq_one_of_basis_repr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommGroup M] [Module ℂ M] (b₁ b₂ : Module.Basis ι ℂ M)
    (A B : Matrix ι ι ℂ) (hA : ∀ k p, A k p = b₁.repr (b₂ p) k)
    (hB : ∀ r m, B r m = b₂.repr (b₁ m) r) : B * A = 1 := by
  ext r p; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum := congrArg (b₂.coord r) (b₁.sum_repr (b₂ p))
  simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul] at hsum
  by_cases hrp : r = p
  · subst hrp; simp only [↓reduceIte] at hsum ⊢; rw [← hsum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hA, hB, mul_comm]
  · simp only [hrp, Ne.symm hrp, ↓reduceIte] at hsum ⊢; rw [← hsum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hA, hB, mul_comm]

omit [FiniteDimensional ℝ L] in
private lemma fsIdx_elim_injective {F : AdmissibleFrame h} :
    Function.Injective (Sum.elim (fsIdxH (r := F.r) (q := F.q) (m := F.m)) fsIdxV) := by
  rintro (i | α) (j | β) hpq
  · simpa [fsIdxH_def] using hpq
  · simp [fsIdxH_def, fsIdxV_def] at hpq
  · simp [fsIdxH_def, fsIdxV_def] at hpq
  · simpa [fsIdxV_def] using hpq

private lemma exists_unitary_block_frame (h : IsHermitianLieAlgebra J g) (F : AdmissibleFrame h) :
    ∃ (e' : Module.Basis (Fin F.r ⊕ Fin F.q ⊕ Fin F.m) ℂ (oneZeroSpace h.isComplex))
      (T U : Matrix (Fin F.r ⊕ Fin F.q) (Fin F.r ⊕ Fin F.q) ℂ),
      metricMat h e' = 1 ∧
      (∀ a : Fin F.m, e' (fsIdxW a) = F.basis (fsIdxW a)) ∧
      (∀ p : Fin F.r ⊕ Fin F.q,
        e' (Sum.elim fsIdxH fsIdxV p) = ∑ k : Fin F.r ⊕ Fin F.q,
          T k p • F.basis (Sum.elim fsIdxH fsIdxV k)) ∧
      (∀ m : Fin F.r ⊕ Fin F.q,
        F.basis (Sum.elim fsIdxH fsIdxV m) = ∑ r : Fin F.r ⊕ Fin F.q,
          U r m • e' (Sum.elim fsIdxH fsIdxV r)) ∧
      U * T = 1 ∧ T * U = 1 ∧ Tᵀ * mixedMatH0 F * T.map star = 1 := by
  classical
  let S0 : Submodule ℝ L := fsDeriv L ⊔ (fsDeriv L).map J
  have hS0J : ∀ x ∈ S0, J x ∈ S0 := fsDeriv_sup_map_J_invariant h.isComplex
  let sub0 := oneZeroSub h.isComplex S0 hS0J
  have hcard0 : Fintype.card (Fin F.r ⊕ Fin F.q) = Module.finrank ℂ sub0 := by
    have h2 : 2 * Module.finrank ℂ sub0 = Module.finrank ℝ S0 :=
      two_mul_finrank_oneZeroSub h.isComplex S0 hS0J
    have hS0_eq : S0 = fsH J ⊔ (fsV J g ⊔ (fsV J g).map J) := fsDeriv_sup_map_J_eq h
    have hfin1 := Submodule.finrank_sup_add_finrank_inf_eq (fsH J) (fsV J g ⊔ (fsV J g).map J)
    rw [← hS0_eq, (disjoint_fsH_fsV_sup_map_J h).eq_bot, finrank_bot, add_zero] at hfin1
    have hfin2 := Submodule.finrank_sup_add_finrank_inf_eq (fsV J g) ((fsV J g).map J)
    rw [(disjoint_fsV_map_J h).eq_bot, finrank_bot, add_zero] at hfin2
    have hJV : Module.finrank ℝ ((fsV J g).map J) = Module.finrank ℝ (fsV J g) :=
      (Submodule.equivMapOfInjective J
        (fun x y hxy ↦ by simpa [h.J_apply_J] using congrArg J hxy) (fsV J g)).symm.finrank_eq
    have hr := F.two_mul_r_eq; have hq := F.q_eq
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨b0, hb0_unit⟩ := exists_orthonormal_oneZeroSub h S0 hS0J
  let eqv : (Fin F.r ⊕ Fin F.q) ≃ Fin (Module.finrank ℂ sub0) :=
    Fintype.equivFinOfCardEq hcard0
  let e0Basis : Module.Basis (Fin F.r ⊕ Fin F.q) ℂ sub0 := b0.reindex eqv.symm
  have he0_unit : ∀ p q : Fin F.r ⊕ Fin F.q,
      hermitianMetric h.isComplex g (e0Basis p).1 (e0Basis q).1 = if p = q then 1 else 0 := by
    intro p q; simp only [e0Basis, Module.Basis.reindex_apply, Equiv.symm_symm, hb0_unit]
    by_cases hpq : p = q <;> simp [hpq]
  let idx0 : Fin F.r ⊕ Fin F.q → Fin F.r ⊕ Fin F.q ⊕ Fin F.m := Sum.elim fsIdxH fsIdxV
  have hidx0_inj : Function.Injective idx0 := fsIdx_elim_injective
  have hB0_mem : ∀ p : Fin F.r ⊕ Fin F.q, F.basis (idx0 p) ∈ sub0 := fun p ↦ by
    rcases p with i | α
    · exact mem_oneZeroSub_iff.mpr (Submodule.mem_sup_left (fsH_le_fsDeriv (F.h_mem i)))
    · dsimp only [idx0]; rw [Sum.elim_inr, F.v_eq α, halfOneZeroVec_mem_oneZeroSub_iff]
      exact Submodule.mem_sup_left (fsV_le_fsDeriv (F.vBasis α).2)
  let b0Vecs : Fin F.r ⊕ Fin F.q → sub0 := fun p ↦ ⟨F.basis (idx0 p), hB0_mem p⟩
  have hb0_li : LinearIndependent ℂ b0Vecs := by
    rw [Fintype.linearIndependent_iff]; intro c hc p
    have hc' : ∑ q : Fin F.r ⊕ Fin F.q, c q • F.basis (idx0 q) = 0 := by
      simpa [b0Vecs, map_sum, map_smul] using congrArg sub0.subtype hc
    exact Fintype.linearIndependent_iff.mp (F.basis.linearIndependent.comp idx0 hidx0_inj) c hc' p
  let B0 : Module.Basis (Fin F.r ⊕ Fin F.q) ℂ sub0 :=
    basisOfLinearIndependentOfCardEqFinrank' b0Vecs hb0_li hcard0
  have hB0_apply : ∀ p, B0 p = b0Vecs p :=
    fun p ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' b0Vecs hb0_li hcard0) p
  let e'Vecs : Fin F.r ⊕ Fin F.q ⊕ Fin F.m → oneZeroSpace h.isComplex :=
    fun s ↦ match s with
      | Sum.inl i => (e0Basis (Sum.inl i)).1
      | Sum.inr (Sum.inl α) => (e0Basis (Sum.inr α)).1
      | Sum.inr (Sum.inr a) => F.basis (fsIdxW a)
  have he'_met : ∀ s t : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      hermitianMetric h.isComplex g (e'Vecs s) (e'Vecs t) = if s = t then 1 else 0 := by
    have horth : ∀ (p : Fin F.r ⊕ Fin F.q) (a : Fin F.m),
        hermitianMetric h.isComplex g (e0Basis p).1 (F.basis (fsIdxW a)) = 0 := fun p a ↦
      hermitianMetric_orthogonal_sup_fsW h (e0Basis p).2 (mem_oneZeroSub_iff.mpr (F.w_mem a))
    have horth' : ∀ (a : Fin F.m) (p : Fin F.r ⊕ Fin F.q),
        hermitianMetric h.isComplex g (F.basis (fsIdxW a)) (e0Basis p).1 = 0 := fun a p ↦ by
      rw [hermitianMetric_conj_symm h.isSymm, horth p a, star_zero]
    intro s t
    rcases s with i₁ | (α₁ | a₁) <;> rcases t with i₂ | (α₂ | a₂) <;>
      simp [e'Vecs, he0_unit, horth, horth', F.w_unitary]
  have he'_li : LinearIndependent ℂ e'Vecs := by
    rw [Fintype.linearIndependent_iff]; intro c hc s
    have h0 := congrArg (fun Z ↦ hermitianMetric h.isComplex g Z (e'Vecs s)) hc
    rw [hermitianMetric_sum_left_finset, hermitianMetric_zero_left] at h0
    simpa [he'_met] using h0
  have hcard' : Fintype.card (Fin F.r ⊕ Fin F.q ⊕ Fin F.m) =
      Module.finrank ℂ (oneZeroSpace h.isComplex) :=
    (Module.finrank_eq_card_basis F.basis).symm
  let e' : Module.Basis (Fin F.r ⊕ Fin F.q ⊕ Fin F.m) ℂ (oneZeroSpace h.isComplex) :=
    basisOfLinearIndependentOfCardEqFinrank' e'Vecs he'_li hcard'
  have he'_apply : ∀ s, e' s = e'Vecs s :=
    fun s ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' e'Vecs he'_li hcard') s
  let T : Matrix (Fin F.r ⊕ Fin F.q) (Fin F.r ⊕ Fin F.q) ℂ :=
    Matrix.of fun k p ↦ B0.repr (e0Basis p) k
  let U : Matrix (Fin F.r ⊕ Fin F.q) (Fin F.r ⊕ Fin F.q) ℂ :=
    Matrix.of fun r m ↦ e0Basis.repr (B0 m) r
  have hB0_val : ∀ k, (B0 k).1 = F.basis (idx0 k) := fun k ↦ by rw [hB0_apply k]
  have he0_val : ∀ p, (e0Basis p).1 = e' (idx0 p) := fun p ↦ by
    rw [he'_apply (idx0 p)]; rcases p with i | α <;> rfl
  have hcoe : ∀ (s : Finset (Fin F.r ⊕ Fin F.q)) (f : Fin F.r ⊕ Fin F.q → sub0),
      ((∑ i ∈ s, f i : sub0) : oneZeroSpace h.isComplex) =
        ∑ i ∈ s, (f i : oneZeroSpace h.isComplex) := fun s f ↦ map_sum sub0.subtype f s
  have hUT : U * T = 1 :=
    matrix_mul_eq_one_of_basis_repr B0 e0Basis T U (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hTU : T * U = 1 :=
    matrix_mul_eq_one_of_basis_repr e0Basis B0 U T (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hH0_metric : ∀ k l : Fin F.r ⊕ Fin F.q,
      hermitianMetric h.isComplex g (B0 k).1 (B0 l).1 = mixedMatH0 F k l := fun k l ↦ by
    rw [hB0_val k, hB0_val l]
    rcases k with i | α <;> rcases l with j | β
    · simpa [idx0] using F.h_unitary i j
    · simpa [idx0, metricMat_apply] using metricMat_fsIdxH_fsIdxV F i β
    · simpa [idx0, metricMat_apply] using metricMat_fsIdxV_fsIdxH F α j
    · simp [idx0, vGram_apply]
  have hTHT : Tᵀ * mixedMatH0 F * T.map star = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, ← he0_unit p q]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have he0_exp : ∀ r, (e0Basis r).1 = ∑ k, T k r • (B0 k).1 := fun r ↦ by
      rw [← B0.sum_repr (e0Basis r), hcoe]; rfl
    conv_rhs => rw [he0_exp p, he0_exp q]
    rw [hermitianMetric_sum_left_finset]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hermitianMetric_sum_right_finset]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hermitianMetric_smul_left, hermitianMetric_smul_right, hH0_metric k l]
    simp only [Matrix.transpose_apply, Matrix.map_apply]; ring
  refine ⟨e', T, U, ?_, fun a ↦ he'_apply (fsIdxW a), fun p ↦ ?_, fun m ↦ ?_, hUT, hTU, hTHT⟩
  · ext s t; rw [metricMat_apply, he'_apply s, he'_apply t, he'_met s t, Matrix.one_apply]
  · rw [← he0_val p, ← B0.sum_repr (e0Basis p), hcoe]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [SetLike.val_smul, hB0_val k]; rfl
  · rw [← hB0_val m, ← e0Basis.sum_repr (B0 m), hcoe]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [SetLike.val_smul, he0_val r]; rfl

/-- **Lemma 5.5 (`arXiv:2610.34820`)**: If `HasConstChernHSC h 0`, `D_{pa}^b = 0` for all `p` and
`W`-indices `a, b`, and `(ℋ_0 E_a)^T = -ℋ_0 E_a`, then `E_a = 0` for every `W`-index `a`. -/
theorem lem_E_zero (h : IsHermitianLieAlgebra J g) (F : AdmissibleFrame h)
    (hc0 : HasConstChernHSC h 0)
    (hW0 : ∀ (p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (a b : Fin F.m),
      structD h F.basis p (fsIdxW a) (fsIdxW b) = 0)
    (hskew : ∀ a : Fin F.m,
      (mixedMatH0 F * mixedMatE F a)ᵀ = -(mixedMatH0 F * mixedMatE F a)) :
    ∀ a : Fin F.m, mixedMatE F a = 0 := by
  classical
  obtain ⟨e', T, U, he'_unit, he'_W, he'_T, hB_U, hUT, hTU, hTHT⟩ :=
    exists_unitary_block_frame h F
  let idx0 : Fin F.r ⊕ Fin F.q → Fin F.r ⊕ Fin F.q ⊕ Fin F.m := Sum.elim fsIdxH fsIdxV
  have hidx0_inj : Function.Injective idx0 := fsIdx_elim_injective
  have hTstarUstar : T.map star * U.map star = 1 := by
    ext k l
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg star (Matrix.ext_iff.mpr hTU k l)
  have hUstar_eq : U.map star = Tᵀ * mixedMatH0 F := by
    calc U.map star = (Tᵀ * mixedMatH0 F * T.map star) * U.map star := by rw [hTHT, Matrix.one_mul]
      _ = (Tᵀ * mixedMatH0 F) * (T.map star * U.map star) := Matrix.mul_assoc _ _ _
      _ = Tᵀ * mixedMatH0 F := by rw [hTstarUstar, Matrix.mul_one]
  have he'_D_W_upper : ∀ (b : Fin F.m) (q p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m),
      structD h e' (fsIdxW b) q p = 0 := by
    intro b q p
    let Z : oneZeroSpace h.isComplex :=
      projOneZero h.isComplex ⁅(e' p : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e' q : ℂ ⊗[ℝ] L)⁆
    have hZS : Z ∈ oneZeroSub h.isComplex (fsDeriv L ⊔ (fsDeriv L).map J)
        (fsDeriv_sup_map_J_invariant h.isComplex) := projOneZero_bracket_mem_sup h.isComplex _ _
    have hZW : e' (fsIdxW b) ∈ oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h) := by
      rw [he'_W b]; exact mem_oneZeroSub_iff.mpr (F.w_mem b)
    have hcoord : hermitianMetric h.isComplex g Z (e' (fsIdxW b)) = e'.repr Z (fsIdxW b) := by
      conv_lhs => rw [← e'.sum_repr Z]
      rw [hermitianMetric_sum_left_finset]
      have hterm : ∀ s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
          hermitianMetric h.isComplex g (e'.repr Z s • e' s) (e' (fsIdxW b)) =
            if s = fsIdxW b then e'.repr Z (fsIdxW b) else 0 := fun s ↦ by
        rw [hermitianMetric_smul_left, ← metricMat_apply h e', he'_unit, Matrix.one_apply]
        split_ifs with hs <;> simp [hs]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [structD_def]; change star (e'.repr Z (fsIdxW b)) = 0
    rw [← hcoord, hermitianMetric_orthogonal_sup_fsW h hZS hZW, star_zero]
  have he'_D_WW : ∀ (q : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (b c : Fin F.m),
      structD h e' q (fsIdxW b) (fsIdxW c) = 0 := by
    intro q b c
    let Wbc : oneZeroSpace h.isComplex := projOneZero h.isComplex
      ⁅(F.basis (fsIdxW c) : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (F.basis (fsIdxW b) : ℂ ⊗[ℝ] L)⁆
    have hWbc0 : Wbc = 0 := by
      apply F.basis.repr.injective; ext p
      have hp := hW0 p b c
      rw [structD_def, star_eq_zero] at hp; simpa [Wbc] using hp
    rw [structD_def, he'_W c, he'_W b]; change star (e'.repr Wbc q) = 0
    rw [hWbc0, map_zero, Finsupp.zero_apply, star_zero]
  intro a
  let E' : Matrix (Fin F.r ⊕ Fin F.q) (Fin F.r ⊕ Fin F.q) ℂ :=
    Matrix.of fun p k ↦ structD h e' (idx0 p) (idx0 k) (fsIdxW a)
  have hE'_eq : E' = U.map star * mixedMatE F a * T := by
    ext p k
    have hk_coe : (e' (idx0 k) : ℂ ⊗[ℝ] L) =
        ∑ l : Fin F.r ⊕ Fin F.q, T l k • (F.basis (idx0 l) : ℂ ⊗[ℝ] L) := by
      have hs := congrArg (fun W : oneZeroSpace h.isComplex ↦ (W : ℂ ⊗[ℝ] L)) (he'_T k)
      rw [Submodule.coe_sum] at hs
      simpa [idx0, SetLike.val_smul] using hs
    let Z : Fin F.r ⊕ Fin F.q → oneZeroSpace h.isComplex := fun l ↦ projOneZero h.isComplex
      ⁅(F.basis (fsIdxW a) : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (F.basis (idx0 l) : ℂ ⊗[ℝ] L)⁆
    have hZ_sum : projOneZero h.isComplex
          ⁅(e' (fsIdxW a) : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e' (idx0 k) : ℂ ⊗[ℝ] L)⁆ =
        ∑ l : Fin F.r ⊕ Fin F.q, star (T l k) • Z l := by
      rw [he'_W a, hk_coe, map_sum, lie_sum_finset, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smulₛₗ, starRingEnd_apply, lie_smul, map_smul]
    have hZ_repr : ∀ l : Fin F.r ⊕ Fin F.q,
        e'.repr (Z l) (idx0 p) = ∑ m : Fin F.r ⊕ Fin F.q, star (mixedMatE F a m l) * U p m := by
      intro l
      have hZl : Z l = ∑ m : Fin F.r ⊕ Fin F.q, star (mixedMatE F a m l) • F.basis (idx0 m) := by
        conv_lhs => rw [← F.basis.sum_repr (Z l)]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hW : ∑ b : Fin F.m, F.basis.repr (Z l) (fsIdxW b) • F.basis (fsIdxW b) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            have hb := structD_fsIdxW F b (idx0 l) (fsIdxW a)
            rw [structD_def, star_eq_zero] at hb
            change F.basis.repr (Z l) (fsIdxW b) • F.basis (fsIdxW b) = 0; rw [hb, zero_smul]
        rw [hW, add_zero]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
          simp [Z, mixedMatE_apply, idx0, structD_def]
      rw [hZl, map_sum, Finset.sum_apply']
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hB_U m, map_sum, Finset.sum_apply']
      have hterm : ∀ r : Fin F.r ⊕ Fin F.q,
          e'.repr (U r m • e' (idx0 r)) (idx0 p) = if r = p then U p m else 0 := fun r ↦ by
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hrp : r = p <;> simp [hrp, (fun h : r ≠ p ↦ hidx0_inj.ne h)]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun hnp ↦ False.elim (hnp (Finset.mem_univ p))]
    simp only [E', Matrix.of_apply, structD_def]
    rw [hZ_sum, map_sum, Finset.sum_apply', star_sum]
    simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hZ_repr l, star_mul', star_star, star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [star_mul', star_star, Matrix.map_apply]; ring
  have hE'_skew : E'ᵀ = -E' := by
    rw [show E' = Tᵀ * (mixedMatH0 F * mixedMatE F a) * T by
        rw [hE'_eq, hUstar_eq]; simp [Matrix.mul_assoc],
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hskew a]
    simp [Matrix.mul_assoc]
  have hsum_k : ∀ k : Fin F.r ⊕ Fin F.q, ∑ p : Fin F.r ⊕ Fin F.q,
      (structD h e' (idx0 k) (fsIdxW a) (idx0 p) *
          star (structD h e' (idx0 k) (fsIdxW a) (idx0 p)) -
        structD h e' (idx0 p) (fsIdxW a) (idx0 k) *
          star (structD h e' (idx0 p) (fsIdxW a) (idx0 k)) +
        (Complex.normSq (E' p k) : ℂ)) = 0 := by
    intro k
    have h4 : (4 : ℂ) * symmChernCurv4 h (e' (fsIdxW a)) (e' (fsIdxW a))
        (e' (idx0 k)) (e' (idx0 k)) = 0 := by
      rw [(hasConstChernHSC_iff_symmChernCurv4 h 0).mp hc0]; simp
    rw [symmChernCurv4_def, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul] at h4
    rw [chernCurv4_unitary h e' he'_unit (fsIdxW a) (fsIdxW a) (idx0 k) (idx0 k),
      chernCurv4_unitary h e' he'_unit (idx0 k) (fsIdxW a) (fsIdxW a) (idx0 k),
      chernCurv4_unitary h e' he'_unit (fsIdxW a) (idx0 k) (idx0 k) (fsIdxW a),
      chernCurv4_unitary h e' he'_unit (idx0 k) (idx0 k) (fsIdxW a) (fsIdxW a)] at h4
    simp only [he'_D_W_upper a, he'_D_WW _ a a, zero_mul, mul_zero, star_zero, sub_zero, zero_sub]
      at h4
    rw [← h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsplit : ∀ f : (Fin F.r ⊕ Fin F.q ⊕ Fin F.m) → ℂ,
        (∑ s, f s) = ∑ p, f (idx0 p) + ∑ b, f (fsIdxW b) := fun f ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc, Fintype.sum_sum_type]; rfl
    rw [hsplit]
    have hW0_zero : (∑ b : Fin F.m, (structD h e' (idx0 k) (fsIdxW a) (fsIdxW b) *
          star (structD h e' (idx0 k) (fsIdxW a) (fsIdxW b)) -
        structD h e' (fsIdxW b) (fsIdxW a) (idx0 k) *
          star (structD h e' (fsIdxW b) (fsIdxW a) (idx0 k)) +
        -(structD h e' (fsIdxW b) (idx0 k) (fsIdxW a) *
          star (structD h e' (idx0 k) (fsIdxW b) (fsIdxW a))) +
        -(star (structD h e' (fsIdxW b) (idx0 k) (fsIdxW a)) *
          structD h e' (idx0 k) (fsIdxW b) (fsIdxW a)) +
        -(structD h e' (fsIdxW b) (idx0 k) (fsIdxW a) *
          star (structD h e' (fsIdxW b) (idx0 k) (fsIdxW a))))) = 0 := by
      simp only [he'_D_WW (idx0 k) a _, he'_D_W_upper _, mul_zero, zero_mul, star_zero, sub_zero,
        neg_zero, add_zero, Finset.sum_const_zero]
    rw [hW0_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hkp : E' k p = -E' p k := by
      simpa [Matrix.transpose_apply] using Matrix.ext_iff.mpr hE'_skew p k
    have hmul : E' p k * star (E' p k) = (Complex.normSq (E' p k) : ℂ) := by
      rw [← Complex.mul_conj, starRingEnd_apply]
    have hE_def : ∀ r s, structD h e' (idx0 r) (idx0 s) (fsIdxW a) = E' r s := fun r s ↦ rfl
    rw [hE_def p k, hE_def k p, hkp, star_neg, ← hmul]; ring
  have hsum_all : ∑ k : Fin F.r ⊕ Fin F.q, ∑ p : Fin F.r ⊕ Fin F.q,
      (Complex.normSq (E' p k) : ℂ) = 0 := by
    have h0 := Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦ hsum_k k
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h0
    rwa [Finset.sum_comm (f := fun k p ↦ structD h e' (idx0 k) (fsIdxW a) (idx0 p) *
      star (structD h e' (idx0 k) (fsIdxW a) (idx0 p))), sub_self, zero_add] at h0
  have hE'_zero : E' = 0 := by
    have hre := congrArg Complex.re hsum_all
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    ext p k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      Finset.sum_nonneg fun p' _ ↦ Complex.normSq_nonneg _).mp hre k (Finset.mem_univ k)
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦
      Complex.normSq_nonneg _).mp hk p (Finset.mem_univ p))
  calc mixedMatE F a = (T.map star * U.map star) * mixedMatE F a * (T * U) := by
          rw [hTstarUstar, hTU, Matrix.one_mul, Matrix.mul_one]
    _ = T.map star * (U.map star * mixedMatE F a * T) * U := by simp [Matrix.mul_assoc]
    _ = T.map star * E' * U := by rw [← hE'_eq]
    _ = 0 := by rw [hE'_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- **Theorem 1.2 (`arXiv:2610.34820`, `thm:mixed`)**: No unimodular two-step solvable Hermitian
Lie algebra of mixed Freibert–Swann type admits constant Chern holomorphic sectional curvature. -/
theorem thm_mixed [LieAlgebra.IsUnimodular ℝ L]
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hmix : IsMixedFreibertSwannType L J g) :
    ¬ HasConstantChernHSC h := by
  rintro ⟨c, hc⟩
  obtain ⟨F⟩ := exists_admissibleFrame h
  obtain ⟨hc0, hW0, _⟩ := lem_mixed_zero h htwo hmix hc
  have hpow2 : vPow F 2 = ⊥ := (lem_annihilator h htwo hmix hc F).2
  have hE0 : ∀ a : Fin F.m, mixedMatE F a = 0 :=
    lem_E_zero h F (hc0 ▸ hc) (hW0 F) (mixed_H0_mul_E_skew h htwo hmix hc F)
  have hA0 : ∀ α β γ : Fin F.q, vStructA F α β γ = 0 :=
    vStructA_eq_zero_of_vPow_two_eq_bot F hpow2
  have hD_V : ∀ (α : Fin F.q) (p q : Fin F.r ⊕ Fin F.q ⊕ Fin F.m),
      structD h F.basis (fsIdxV α) p q = 0 := by
    intro α p q
    rcases p with i | (β | b) <;> rcases q with j | (γ | a)
    · exact structD_fsIdxH F htwo (fsIdxV α) j i
    · exact structD_fsIdxV_fsIdxH F htwo (fsIdxV α) i γ
    · simpa [mixedMatE_apply, fsIdxV_def, fsIdxH_def] using
        Matrix.ext_iff.mpr (hE0 a) (Sum.inr α) (Sum.inl i)
    · exact structD_fsIdxV_fsIdxV_fsIdxH F htwo α β j
    · rw [structD_fsIdxV_middle_eq F htwo β γ α, hA0 β γ α]; simp
    · simpa [mixedMatE_apply, fsIdxV_def] using
        Matrix.ext_iff.mpr (hE0 a) (Sum.inr α) (Sum.inr β)
    · rw [← fsIdxW_def b, ← fsIdxH_def j, structD_fsIdxV_skew]
      have he := Matrix.ext_iff.mpr (hE0 b) (Sum.inr α) (Sum.inl j)
      simpa [mixedMatE_apply] using he
    · rw [← fsIdxW_def b, ← fsIdxV_def γ, structD_fsIdxV_skew]
      have he := Matrix.ext_iff.mpr (hE0 b) (Sum.inr α) (Sum.inr γ)
      simpa [mixedMatE_apply] using he
    · exact hW0 F (fsIdxV α) b a
  have hbr_bilin : ∀ (U : oneZeroSpace h.isComplex) (W : ℂ ⊗[ℝ] L)
      (c : Fin F.r ⊕ Fin F.q ⊕ Fin F.m → ℂ) (W₀ : Fin F.r ⊕ Fin F.q ⊕ Fin F.m → ℂ ⊗[ℝ] L),
      W = ∑ q, c q • W₀ q → (∀ p q α, F.basis.repr (projOneZero h.isComplex
        ⁅(F.basis p : ℂ ⊗[ℝ] L), W₀ q⁆) (fsIdxV α) = 0) →
      ∀ α, F.basis.repr (projOneZero h.isComplex ⁅(U : ℂ ⊗[ℝ] L), W⁆) (fsIdxV α) = 0 := by
    intro U W c W₀ hW h0 α
    rw [coe_basis_repr F.basis U, hW, sum_lie_finset, map_sum, map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [smul_lie, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, lie_sum_finset, map_sum,
      map_sum, Finset.sum_apply']
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ ↦ by
      rw [lie_smul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, h0 p q α, mul_zero])
  have hbr_10 : ∀ (U V : oneZeroSpace h.isComplex) (α : Fin F.q),
      F.basis.repr (projOneZero h.isComplex ⁅(U : ℂ ⊗[ℝ] L), (V : ℂ ⊗[ℝ] L)⁆) (fsIdxV α) = 0 :=
    fun U V ↦ hbr_bilin U V (F.basis.repr V) (fun q ↦ (F.basis q : ℂ ⊗[ℝ] L))
      (coe_basis_repr F.basis V) fun p q α ↦ by
        have hpq : projOneZero h.isComplex ⁅(F.basis p : ℂ ⊗[ℝ] L), (F.basis q : ℂ ⊗[ℝ] L)⁆ =
            ⁅F.basis p, F.basis q⁆ :=
          Subtype.ext (projOneZero_of_mem h.isComplex (⁅F.basis p, F.basis q⁆).2)
        rw [hpq, ← structC_def h, structC_fsIdxV]
  have hbr_conj : ∀ (U V : oneZeroSpace h.isComplex) (α : Fin F.q),
      F.basis.repr (projOneZero h.isComplex
        ⁅(U : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (V : ℂ ⊗[ℝ] L)⁆) (fsIdxV α) = 0 :=
    fun U V ↦ hbr_bilin U _ (fun q ↦ star (F.basis.repr V q))
      (fun q ↦ TauCeti.tmulConj L (F.basis q : ℂ ⊗[ℝ] L))
      (by conv_lhs => rw [coe_basis_repr F.basis V]
          rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smulₛₗ, starRingEnd_apply])
      fun p q α ↦ by have hd := hD_V α q p; rwa [structD_def, star_eq_zero] at hd
  have hbr_real : ∀ (x y : L) (α : Fin F.q),
      F.basis.repr (projOneZero h.isComplex ((1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆)) (fsIdxV α) = 0 := by
    intro x y α
    let X := halfOneZeroVec h.isComplex x; let Y := halfOneZeroVec h.isComplex y
    have hbr : (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ = ⁅X.1, Y.1⁆ + ⁅X.1, TauCeti.tmulConj L Y.1⁆ -
        ⁅Y.1, TauCeti.tmulConj L X.1⁆ + ⁅TauCeti.tmulConj L X.1, TauCeti.tmulConj L Y.1⁆ := by
      have hx := (halfOneZeroVec_add_conj h.isComplex x).symm
      have hy := (halfOneZeroVec_add_conj h.isComplex y).symm
      have h1 : (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆ := by
        simp [LieAlgebra.ExtendScalars.bracket_tmul]
      rw [h1, hx, hy, add_lie, lie_add, lie_add, ← lie_skew (TauCeti.tmulConj L X.1) Y.1]
      dsimp only [X, Y]; abel
    have h01 : projOneZero h.isComplex ⁅TauCeti.tmulConj L X.1, TauCeti.tmulConj L Y.1⁆ = 0 :=
      projOneZero_zeroOne h.isComplex ((zeroOneSpace h.isComplex).lie_mem
        ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr X.2)
        ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr Y.2))
    simp only [hbr, map_add, map_sub, h01, add_zero, Finsupp.add_apply,
      Finsupp.sub_apply, hbr_10 X Y α, hbr_conj X Y α, hbr_conj Y X α, sub_self]
  have hderiv : ∀ w ∈ fsDeriv L, ∀ α : Fin F.q,
      F.basis.repr (projOneZero h.isComplex ((1 : ℂ) ⊗ₜ[ℝ] w)) (fsIdxV α) = 0 := by
    intro w hw
    replace hw : w ∈ Submodule.span ℝ {⁅x, y⁆ | (x : L) (y : L)} := by
      rwa [← LieAlgebra.coe_derivedSeries_one_eq]
    induction hw using Submodule.span_induction with
    | mem _ hmem => rcases hmem with ⟨x, y, rfl⟩; exact hbr_real x y
    | zero => intro α; simp
    | add u v _ _ ihu ihv =>
      intro α
      rw [TensorProduct.tmul_add, map_add, map_add, Finsupp.add_apply, ihu α, ihv α, add_zero]
    | smul r u _ ihu =>
      intro α
      have hsm : (1 : ℂ) ⊗ₜ[ℝ] (r • u) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] u) := by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ r]; rfl
      rw [hsm, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ihu α, mul_zero]
  let α₀ : Fin F.q := ⟨0, F.q_pos_iff.mpr hmix.2.1⟩
  have hcontra := hderiv (F.vBasis α₀).1 (fsV_le_fsDeriv (F.vBasis α₀).2) α₀
  rw [projOneZero_one_tmul, ← F.v_eq α₀, Module.Basis.repr_self, Finsupp.single_eq_same] at hcontra
  exact one_ne_zero hcontra

end MixedMainTheorems

end Papers.arxiv_2610_34820
