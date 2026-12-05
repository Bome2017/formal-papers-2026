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

public import Papers.arxiv_2610_34820.MixedTypeZero

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace

/-!
# Mixed Freibert–Swann Type: Trace Identity and Nilpotence

Formalizes Lemmas 5.2 and 5.3 (Eqs. (40)–(45)) of Section 5 of `arXiv:2610.34820`.

## Main declarations

- `Papers.arxiv_2610_34820.lem_trace_identity`: Lemma 5.2 (Eqs. (40)–(44)).
- `Papers.arxiv_2610_34820.lem_nilpotent`: Lemma 5.3 (Eq. (45)).

## Source correspondence

- Section 5 (`arXiv:2610.34820`):
  - Lemma 5.2 (Eqs. (40)–(44)): `lem_trace_identity`.
  - Lemma 5.3 (Eq. (45)): `lem_nilpotent`.
-/

public section

open scoped TensorProduct ComplexOrder Matrix

namespace Papers.arxiv_2610_34820

section MixedTraceIdentity

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} {h : IsHermitianLieAlgebra J g}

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
  rw [hz, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos.1

omit [FiniteDimensional ℝ L] in
private lemma metricMat_transpose_fsIdxH_row (F : AdmissibleFrame h) (i : Fin F.r)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    (metricMat h F.basis)ᵀ (fsIdxH i) s = if s = fsIdxH i then 1 else 0 := by
  rw [Matrix.transpose_apply]
  rcases s with j | (α | a)
  · rw [metricMat_fsIdxH_fsIdxH F j i]
    simp [fsIdxH_def, eq_comm]
  · rw [metricMat_fsIdxV_fsIdxH F α i]
    simp [fsIdxH_def]
  · rw [metricMat_fsIdxW_fsIdxH F a i]
    simp [fsIdxH_def]

omit [FiniteDimensional ℝ L] in
private lemma metricMat_transpose_fsIdxH_col (F : AdmissibleFrame h) (i : Fin F.r)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    (metricMat h F.basis)ᵀ s (fsIdxH i) = if s = fsIdxH i then 1 else 0 := by
  rw [Matrix.transpose_apply]
  rcases s with j | (α | a)
  · rw [metricMat_fsIdxH_fsIdxH F i j]; simp [fsIdxH_def, eq_comm]
  · rw [metricMat_fsIdxH_fsIdxV F i α]; simp [fsIdxH_def]
  · rw [metricMat_fsIdxH_fsIdxW F i a]; simp [fsIdxH_def]

omit [FiniteDimensional ℝ L] in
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

omit [FiniteDimensional ℝ L] in
private lemma metricMat_transpose_inv_fsIdxH_row (F : AdmissibleFrame h) (i : Fin F.r)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) s = if s = fsIdxH i then 1 else 0 := by
  rcases s with j | (α | a)
  · simp [fsIdxH_def, eq_comm]
  · simp [fsIdxH_def]
  · simp [fsIdxH_def]

omit [FiniteDimensional ℝ L] in
private lemma metricMat_transpose_fsIdxW_col (F : AdmissibleFrame h) (a : Fin F.m)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    (metricMat h F.basis)ᵀ s (fsIdxW a) = if s = fsIdxW a then 1 else 0 := by
  rw [Matrix.transpose_apply]
  rcases s with j | (α | b)
  · rw [metricMat_fsIdxW_fsIdxH F a j]; simp [fsIdxW_def]
  · rw [metricMat_fsIdxW_fsIdxV F a α]; simp [fsIdxW_def]
  · rw [metricMat_fsIdxW_fsIdxW F a b]; simp [fsIdxW_def, eq_comm]

omit [FiniteDimensional ℝ L] in
private lemma metricMat_transpose_inv_fsIdxW_row (F : AdmissibleFrame h) (a : Fin F.m)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxW a) s = if s = fsIdxW a then 1 else 0 := by
  rcases s with j | (α | b)
  · simp [fsIdxW_def]
  · simp [fsIdxW_def]
  · simp [fsIdxW_def, eq_comm]

omit [FiniteDimensional ℝ L] in
private lemma connMatA_fsIdxH_row_fsIdxH (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h)
    (i k : Fin F.r) (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    connMatA h F.basis (fsIdxH i) (fsIdxH k) s = 0 := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∀ t, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH k) t *
      ((dMat h F.basis (fsIdxH i))ᵀ * (metricMat h F.basis)ᵀ) t s =
      if t = fsIdxH k then
        ((dMat h F.basis (fsIdxH i))ᵀ * (metricMat h F.basis)ᵀ) (fsIdxH k) s else 0 := fun t ↦ by
    rw [metricMat_transpose_inv_fsIdxH_row F k t]; split_ifs with ht <;> simp [ht]
  rw [Finset.sum_congr rfl fun t _ ↦ hrow t, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Matrix.mul_apply, Matrix.transpose_apply, dMat_apply,
    structD_fsIdxH F htwo, zero_mul, Finset.sum_const_zero]

private lemma vMatL_mul (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h) (α β : Fin F.q) :
    vMatL F α * vMatL F β = ∑ γ : Fin F.q, vStructA F α β γ • vMatL F γ := by
  ext δ ε
  have hassoc := congrArg (F.vBasis.repr · δ)
    (vMul_assoc F htwo (F.vBasis α) (F.vBasis β) (F.vBasis ε))
  simp only [vMul_basis, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, Finset.sum_apply', Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hassoc
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, vMatL_apply]
  rw [hassoc]
  exact Finset.sum_congr rfl fun η _ ↦ mul_comm _ _

private lemma connMatA_fsIdxV_fsIdxH_row (htwo : IsTwoStepSolvable L)
    (F : AdmissibleFrame h) (α : Fin F.q) (i : Fin F.r)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    connMatA h F.basis (fsIdxV α) (fsIdxH i) s = match s with
      | Sum.inl j => structD h F.basis (fsIdxH j) (fsIdxV α) (fsIdxH i)
      | _ => 0 := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∀ t, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) t *
      ((dMat h F.basis (fsIdxV α))ᵀ * (metricMat h F.basis)ᵀ) t s =
      if t = fsIdxH i then
        ((dMat h F.basis (fsIdxV α))ᵀ * (metricMat h F.basis)ᵀ) (fsIdxH i) s else 0 := fun t ↦ by
    rw [metricMat_transpose_inv_fsIdxH_row F i t]; split_ifs with ht <;> simp [ht]
  rw [Finset.sum_congr rfl fun t _ ↦ hrow t, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Matrix.mul_apply]
  rcases s with j | (β | a)
  · have hcol : ∀ u, (dMat h F.basis (fsIdxV α))ᵀ (fsIdxH i) u *
        (metricMat h F.basis)ᵀ u (fsIdxH j) =
        if u = fsIdxH j then structD h F.basis (fsIdxH j) (fsIdxV α) (fsIdxH i) else 0 :=
      fun u ↦ by
        rw [metricMat_transpose_fsIdxH_col F j u, Matrix.transpose_apply, dMat_apply]
        split_ifs with hu <;> simp [hu]
    rw [Finset.sum_congr rfl fun u _ ↦ hcol u, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
  · simp_rw [metricMat_transpose_fsIdxV_col F β]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply, dMat_apply, mul_zero, Finset.sum_const_zero, zero_add,
      add_zero]
    exact Finset.sum_eq_zero fun γ _ ↦ by
      rw [structD_fsIdxV_fsIdxV_fsIdxH F htwo, zero_mul]
  · have hcol : ∀ u, (dMat h F.basis (fsIdxV α))ᵀ (fsIdxH i) u *
        (metricMat h F.basis)ᵀ u (fsIdxW a) =
        if u = fsIdxW a then structD h F.basis (fsIdxW a) (fsIdxV α) (fsIdxH i) else 0 :=
      fun u ↦ by
        rw [metricMat_transpose_fsIdxW_col F a u, Matrix.transpose_apply, dMat_apply]
        split_ifs with hu <;> simp [hu]
    rw [Finset.sum_congr rfl fun u _ ↦ hcol u, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, structD_fsIdxW]

omit [FiniteDimensional ℝ L] in
private lemma connMatA_fsIdxV_fsIdxV_fsIdxH (F : AdmissibleFrame h) (α γ : Fin F.q)
    (i : Fin F.r) :
    connMatA h F.basis (fsIdxV α) (fsIdxV γ) (fsIdxH i) =
      ∑ δ : Fin F.q, ((vGram F)ᵀ)⁻¹ γ δ *
        structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV δ) := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [metricMat_transpose_inv_fsIdxV_fsIdxH, zero_mul, Finset.sum_const_zero, zero_add,
    metricMat_transpose_inv_fsIdxV_fsIdxW, add_zero, metricMat_transpose_inv_fsIdxV_fsIdxV]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [Matrix.mul_apply]
  have hcol : ∀ u, (dMat h F.basis (fsIdxV α))ᵀ (fsIdxV δ) u *
      (metricMat h F.basis)ᵀ u (fsIdxH i) =
      if u = fsIdxH i then structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV δ) else 0 :=
    fun u ↦ by
      rw [metricMat_transpose_fsIdxH_col F i u, Matrix.transpose_apply, dMat_apply]
      split_ifs with hu <;> simp [hu]
  rw [Finset.sum_congr rfl fun u _ ↦ hcol u, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]

omit [FiniteDimensional ℝ L] in
private lemma connMatA_fsIdxV_fsIdxW_fsIdxH (F : AdmissibleFrame h) (α : Fin F.q)
    (a : Fin F.m) (i : Fin F.r) :
    connMatA h F.basis (fsIdxV α) (fsIdxW a) (fsIdxH i) =
      structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a) := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∀ t, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxW a) t *
      ((dMat h F.basis (fsIdxV α))ᵀ * (metricMat h F.basis)ᵀ) t (fsIdxH i) =
      if t = fsIdxW a then
        ((dMat h F.basis (fsIdxV α))ᵀ * (metricMat h F.basis)ᵀ) (fsIdxW a) (fsIdxH i)
      else 0 := fun t ↦ by
    rw [metricMat_transpose_inv_fsIdxW_row F a t]; split_ifs with ht <;> simp [ht]
  rw [Finset.sum_congr rfl fun t _ ↦ hrow t, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Matrix.mul_apply]
  have hcol : ∀ u, (dMat h F.basis (fsIdxV α))ᵀ (fsIdxW a) u *
      (metricMat h F.basis)ᵀ u (fsIdxH i) =
      if u = fsIdxH i then structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a) else 0 :=
    fun u ↦ by
      rw [metricMat_transpose_fsIdxH_col F i u, Matrix.transpose_apply, dMat_apply]
      split_ifs with hu <;> simp [hu]
  rw [Finset.sum_congr rfl fun u _ ↦ hcol u, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]

omit [FiniteDimensional ℝ L] in
private lemma connMatA_fsIdxH_fsIdxV_row (htwo : IsTwoStepSolvable L)
    (F : AdmissibleFrame h) (i : Fin F.r) (γ : Fin F.q)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    connMatA h F.basis (fsIdxH i) (fsIdxV γ) s = 0 := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [metricMat_transpose_inv_fsIdxV_fsIdxH, zero_mul, Finset.sum_const_zero, zero_add,
    metricMat_transpose_inv_fsIdxV_fsIdxW, add_zero]
  refine Finset.sum_eq_zero fun δ _ ↦ ?_
  rw [Matrix.mul_apply, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [Matrix.transpose_apply, dMat_apply, structD_fsIdxV_fsIdxH F htwo, zero_mul]

omit [FiniteDimensional ℝ L] in
private lemma connMatA_fsIdxH_fsIdxW_fsIdxV (F : AdmissibleFrame h) (i : Fin F.r)
    (a : Fin F.m) (α : Fin F.q) :
    connMatA h F.basis (fsIdxH i) (fsIdxW a) (fsIdxV α) = (vGram F * mixedMatK F a) α i := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∀ t, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxW a) t *
      ((dMat h F.basis (fsIdxH i))ᵀ * (metricMat h F.basis)ᵀ) t (fsIdxV α) =
      if t = fsIdxW a then
        ((dMat h F.basis (fsIdxH i))ᵀ * (metricMat h F.basis)ᵀ) (fsIdxW a) (fsIdxV α)
      else 0 := fun t ↦ by
    rw [metricMat_transpose_inv_fsIdxW_row F a t]; split_ifs with ht <;> simp [ht]
  rw [Finset.sum_congr rfl fun t _ ↦ hrow t, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Matrix.mul_apply]
  simp_rw [metricMat_transpose_fsIdxV_col F α]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, dMat_apply, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero, mixedMatK_apply]
  exact Finset.sum_congr rfl fun γ _ ↦ mul_comm _ _

private lemma sum_curvMat_fsIdxV_fsIdxH [LieAlgebra.IsUnimodular ℝ L]
    (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h) (α β : Fin F.q) :
    ∑ i : Fin F.r, curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH i) (fsIdxH i) =
      ((Matrix.trace (vMatL F α * vMatL F β) : ℝ) : ℂ) +
        (∑ i : Fin F.r, ∑ δ : Fin F.q, ∑ η : Fin F.q,
          star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxV δ)) *
            ((vGram F)ᵀ)⁻¹ δ η * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV η)) +
        (∑ i : Fin F.r, ∑ a : Fin F.m,
          star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
            structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a)) := by
  let p : Fin F.q → ℂ := fun γ ↦
    ∑ i : Fin F.r, structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)
  have hterm : ∀ i : Fin F.r,
      curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH i) (fsIdxH i) =
        (∑ k : Fin F.r, structD h F.basis (fsIdxH k) (fsIdxV α) (fsIdxH i) *
          (-star (structD h F.basis (fsIdxH k) (fsIdxV β) (fsIdxH i)))) -
        (∑ k : Fin F.r, (-star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxH k))) *
          structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH k)) +
        (∑ δ : Fin F.q, ∑ η : Fin F.q,
          star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxV δ)) *
            ((vGram F)ᵀ)⁻¹ δ η * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV η)) +
        (∑ a : Fin F.m,
          star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
            structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a)) +
        Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
          structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i) -
        Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
          star (structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)) := fun i ↦ by
    rw [curvMat_def]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hAB : (connMatA h F.basis (fsIdxV α) * connMatB h F.basis (fsIdxV β))
          (fsIdxH i) (fsIdxH i) =
        ∑ k : Fin F.r, structD h F.basis (fsIdxH k) (fsIdxV α) (fsIdxH i) *
          (-star (structD h F.basis (fsIdxH k) (fsIdxV β) (fsIdxH i))) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [connMatA_fsIdxV_fsIdxH_row htwo F, connMatB_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
    have hBA : (connMatB h F.basis (fsIdxV β) * connMatA h F.basis (fsIdxV α))
          (fsIdxH i) (fsIdxH i) =
        (∑ k : Fin F.r, (-star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxH k))) *
          structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH k)) -
        (∑ δ : Fin F.q, ∑ η : Fin F.q,
          star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxV δ)) *
            ((vGram F)ᵀ)⁻¹ δ η * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV η)) -
        (∑ a : Fin F.m,
          star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
            structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a)) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hH : ∑ k : Fin F.r, connMatB h F.basis (fsIdxV β) (fsIdxH i) (fsIdxH k) *
          connMatA h F.basis (fsIdxV α) (fsIdxH k) (fsIdxH i) =
          ∑ k : Fin F.r, (-star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxH k))) *
            structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [connMatB_apply, connMatA_fsIdxV_fsIdxH_row htwo F]
      have hV : ∑ δ : Fin F.q, connMatB h F.basis (fsIdxV β) (fsIdxH i) (fsIdxV δ) *
          connMatA h F.basis (fsIdxV α) (fsIdxV δ) (fsIdxH i) =
          -(∑ δ : Fin F.q, ∑ η : Fin F.q,
            star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxV δ)) *
              ((vGram F)ᵀ)⁻¹ δ η * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV η)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [connMatB_apply, connMatA_fsIdxV_fsIdxV_fsIdxH, neg_mul, neg_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ ↦ by ring
      have hW : ∑ a : Fin F.m, connMatB h F.basis (fsIdxV β) (fsIdxH i) (fsIdxW a) *
          connMatA h F.basis (fsIdxV α) (fsIdxW a) (fsIdxH i) =
          -(∑ a : Fin F.m,
            star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
              structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [connMatB_apply, connMatA_fsIdxV_fsIdxW_fsIdxH, neg_mul]
      rw [hH, hV, hW]; ring
    have hT3 : ∑ q : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
        star (structD h F.basis q (fsIdxV β) (fsIdxV α)) *
          connMatA h F.basis q (fsIdxH i) (fsIdxH i) =
        -Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
          structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ k : Fin F.r, star (structD h F.basis (fsIdxH k) (fsIdxV β) (fsIdxV α)) *
          connMatA h F.basis (fsIdxH k) (fsIdxH i) (fsIdxH i) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [connMatA_fsIdxH_row_fsIdxH htwo F, mul_zero]
      have h2 : ∑ γ : Fin F.q, star (structD h F.basis (fsIdxV γ) (fsIdxV β) (fsIdxV α)) *
          connMatA h F.basis (fsIdxV γ) (fsIdxH i) (fsIdxH i) =
          -Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
            structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ by
          rw [structD_fsIdxV_middle_eq F htwo β α γ, vStructA_comm F htwo β α γ,
            connMatA_fsIdxV_fsIdxH_row htwo F]
          simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
          ring
      have h3 : ∑ a : Fin F.m, star (structD h F.basis (fsIdxW a) (fsIdxV β) (fsIdxV α)) *
          connMatA h F.basis (fsIdxW a) (fsIdxH i) (fsIdxH i) = 0 := by
        simp
      rw [h1, h2, h3, zero_add, add_zero]
    have hT4 : ∑ q : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
        structD h F.basis q (fsIdxV α) (fsIdxV β) *
          connMatB h F.basis q (fsIdxH i) (fsIdxH i) =
        -Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
          star (structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ k : Fin F.r, structD h F.basis (fsIdxH k) (fsIdxV α) (fsIdxV β) *
          connMatB h F.basis (fsIdxH k) (fsIdxH i) (fsIdxH i) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [connMatB_apply, structD_fsIdxH F htwo]
      have h2 : ∑ γ : Fin F.q, structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV β) *
          connMatB h F.basis (fsIdxV γ) (fsIdxH i) (fsIdxH i) =
          -Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
            star (structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ by
          rw [structD_fsIdxV_middle_eq F htwo α β γ, connMatB_apply]; ring
      have h3 : ∑ a : Fin F.m, structD h F.basis (fsIdxW a) (fsIdxV α) (fsIdxV β) *
          connMatB h F.basis (fsIdxW a) (fsIdxH i) (fsIdxH i) = 0 := by simp
      rw [h1, h2, h3, zero_add, add_zero]
    rw [hAB, hBA, hT3, hT4]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcancel : (∑ i : Fin F.r, ∑ k : Fin F.r,
        structD h F.basis (fsIdxH k) (fsIdxV α) (fsIdxH i) *
          (-star (structD h F.basis (fsIdxH k) (fsIdxV β) (fsIdxH i)))) -
      (∑ i : Fin F.r, ∑ k : Fin F.r,
        (-star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxH k))) *
          structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH k)) = 0 := by
    rw [sub_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hL : (∑ i : Fin F.r, Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
        structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)) -
      (∑ i : Fin F.r, Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
        star (structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i))) =
      ((Matrix.trace (vMatL F α * vMatL F β) : ℝ) : ℂ) := by
    have htr : ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
        (Complex.I * (p γ - star (p γ))) =
        ((Matrix.trace (vMatL F α * vMatL F β) : ℝ) : ℂ) := by
      rw [vMatL_mul htwo F α β, Matrix.trace_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by
        rw [mixed_trace_p_sub_conj htwo F γ, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul]
    rw [← htr]
    have hp1 : (∑ i : Fin F.r, Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
          structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i)) =
        ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) * (Complex.I * p γ) := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [p, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hp2 : (∑ i : Fin F.r, Complex.I * ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) *
          star (structD h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH i))) =
        ∑ γ : Fin F.q, (vStructA F α β γ : ℂ) * (Complex.I * star (p γ)) := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [p, star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hp1, hp2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun γ _ ↦ by ring
  rw [hcancel, zero_add]
  linear_combination hL

private lemma chernCurv4_fsIdxH_fsIdxV_eq (htwo : IsTwoStepSolvable L)
    (F : AdmissibleFrame h) (i : Fin F.r) (α β : Fin F.q) :
    chernCurv4 h (F.basis (fsIdxH i)) (F.basis (fsIdxV β))
        (F.basis (fsIdxV α)) (F.basis (fsIdxH i)) =
      ∑ a : Fin F.m, star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
        (vGram F * mixedMatK F a) α i := by
  rw [chernCurv4_basis, Matrix.mul_apply]
  have hrow : (∑ s, (metricMat h F.basis)ᵀ (fsIdxH i) s *
      curvMat h F.basis (fsIdxH i) (fsIdxV β) s (fsIdxV α)) =
      curvMat h F.basis (fsIdxH i) (fsIdxV β) (fsIdxH i) (fsIdxV α) := by
    rw [Finset.sum_congr rfl fun s _ ↦ by rw [metricMat_transpose_fsIdxH_row F i s]]
    simp
  rw [hrow, curvMat_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hAB : (connMatA h F.basis (fsIdxH i) * connMatB h F.basis (fsIdxV β))
      (fsIdxH i) (fsIdxV α) = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun s _ ↦ by
      rw [connMatA_fsIdxH_row_fsIdxH htwo F i i s, zero_mul]
  have hBA : (connMatB h F.basis (fsIdxV β) * connMatA h F.basis (fsIdxH i))
        (fsIdxH i) (fsIdxV α) =
      -∑ a : Fin F.m, star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
        (vGram F * mixedMatK F a) α i := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hH : ∑ k : Fin F.r, connMatB h F.basis (fsIdxV β) (fsIdxH i) (fsIdxH k) *
        connMatA h F.basis (fsIdxH i) (fsIdxH k) (fsIdxV α) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [connMatA_fsIdxH_row_fsIdxH htwo F i k, mul_zero]
    have hV : ∑ γ : Fin F.q, connMatB h F.basis (fsIdxV β) (fsIdxH i) (fsIdxV γ) *
        connMatA h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxV α) = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ by rw [connMatA_fsIdxH_fsIdxV_row htwo F i γ, mul_zero]
    have hW : ∑ a : Fin F.m, connMatB h F.basis (fsIdxV β) (fsIdxH i) (fsIdxW a) *
        connMatA h F.basis (fsIdxH i) (fsIdxW a) (fsIdxV α) =
        -∑ a : Fin F.m, star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
          (vGram F * mixedMatK F a) α i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [connMatB_apply, connMatA_fsIdxH_fsIdxW_fsIdxV F i a α, neg_mul]
    rw [hH, hV, hW, zero_add, zero_add]
  have hT3 : ∑ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      star (structD h F.basis p (fsIdxV β) (fsIdxH i)) *
        connMatA h F.basis p (fsIdxH i) (fsIdxV α) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ k : Fin F.r, star (structD h F.basis (fsIdxH k) (fsIdxV β) (fsIdxH i)) *
        connMatA h F.basis (fsIdxH k) (fsIdxH i) (fsIdxV α) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [connMatA_fsIdxH_row_fsIdxH htwo F k i, mul_zero]
    have h2 : ∑ γ : Fin F.q, star (structD h F.basis (fsIdxV γ) (fsIdxV β) (fsIdxH i)) *
        connMatA h F.basis (fsIdxV γ) (fsIdxH i) (fsIdxV α) = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ by
        rw [structD_fsIdxV_fsIdxV_fsIdxH F htwo, star_zero, zero_mul]
    have h3 : ∑ a : Fin F.m, star (structD h F.basis (fsIdxW a) (fsIdxV β) (fsIdxH i)) *
        connMatA h F.basis (fsIdxW a) (fsIdxH i) (fsIdxV α) = 0 := by simp
    rw [h1, h2, h3, add_zero, add_zero]
  have hT4 : ∑ p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
      structD h F.basis p (fsIdxH i) (fsIdxV β) *
        connMatB h F.basis p (fsIdxH i) (fsIdxV α) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ k : Fin F.r, structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxV β) *
        connMatB h F.basis (fsIdxH k) (fsIdxH i) (fsIdxV α) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [structD_fsIdxV_fsIdxH F htwo, zero_mul]
    have h2 : ∑ γ : Fin F.q, structD h F.basis (fsIdxV γ) (fsIdxH i) (fsIdxV β) *
        connMatB h F.basis (fsIdxV γ) (fsIdxH i) (fsIdxV α) = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ by rw [structD_fsIdxV_fsIdxH F htwo, zero_mul]
    have h3 : ∑ a : Fin F.m, structD h F.basis (fsIdxW a) (fsIdxH i) (fsIdxV β) *
        connMatB h F.basis (fsIdxW a) (fsIdxH i) (fsIdxV α) = 0 := by simp
    rw [h1, h2, h3, add_zero, add_zero]
  rw [hAB, hBA, hT3, hT4]; ring

private lemma chernCurv4_fsIdxH_fsIdxH_fsIdxV (htwo : IsTwoStepSolvable L)
    (F : AdmissibleFrame h) (i : Fin F.r) (α β : Fin F.q) :
    chernCurv4 h (F.basis (fsIdxH i)) (F.basis (fsIdxH i))
        (F.basis (fsIdxV α)) (F.basis (fsIdxV β)) =
      ∑ a : Fin F.m, star ((vGram F * mixedMatK F a) β i) *
        (vGram F * mixedMatK F a) α i := by
  rw [chernCurv4_basis, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hH : ∑ k : Fin F.r, (metricMat h F.basis)ᵀ (fsIdxV β) (fsIdxH k) *
      curvMat h F.basis (fsIdxH i) (fsIdxH i) (fsIdxH k) (fsIdxV α) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Matrix.transpose_apply, metricMat_fsIdxH_fsIdxV, zero_mul]
  have hW : ∑ a : Fin F.m, (metricMat h F.basis)ᵀ (fsIdxV β) (fsIdxW a) *
      curvMat h F.basis (fsIdxH i) (fsIdxH i) (fsIdxW a) (fsIdxV α) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      rw [Matrix.transpose_apply, metricMat_fsIdxW_fsIdxV, zero_mul]
  rw [hH, hW, zero_add, add_zero]
  have hcurv : ∀ γ : Fin F.q,
      curvMat h F.basis (fsIdxH i) (fsIdxH i) (fsIdxV γ) (fsIdxV α) =
        ∑ a : Fin F.m, star (mixedMatK F a γ i) * (vGram F * mixedMatK F a) α i := fun γ ↦ by
    rw [curvMat_def]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      structD_fsIdxH F htwo, star_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero]
    have hAB : (connMatA h F.basis (fsIdxH i) * connMatB h F.basis (fsIdxH i))
        (fsIdxV γ) (fsIdxV α) = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [connMatA_fsIdxH_fsIdxV_row htwo F i γ s, zero_mul]
    have hBA : (connMatB h F.basis (fsIdxH i) * connMatA h F.basis (fsIdxH i))
          (fsIdxV γ) (fsIdxV α) =
        -∑ a : Fin F.m, star (mixedMatK F a γ i) * (vGram F * mixedMatK F a) α i := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ k : Fin F.r, connMatB h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxH k) *
          connMatA h F.basis (fsIdxH i) (fsIdxH k) (fsIdxV α) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [connMatA_fsIdxH_row_fsIdxH htwo F i k, mul_zero]
      have h2 : ∑ δ : Fin F.q, connMatB h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxV δ) *
          connMatA h F.basis (fsIdxH i) (fsIdxV δ) (fsIdxV α) = 0 :=
        Finset.sum_eq_zero fun δ _ ↦ by rw [connMatA_fsIdxH_fsIdxV_row htwo F i δ, mul_zero]
      have h3 : ∑ a : Fin F.m, connMatB h F.basis (fsIdxH i) (fsIdxV γ) (fsIdxW a) *
          connMatA h F.basis (fsIdxH i) (fsIdxW a) (fsIdxV α) =
          -∑ a : Fin F.m, star (mixedMatK F a γ i) * (vGram F * mixedMatK F a) α i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [connMatB_apply, connMatA_fsIdxH_fsIdxW_fsIdxV F i a α, mixedMatK_apply, neg_mul]
      rw [h1, h2, h3, zero_add, zero_add]
    rw [hAB, hBA, zero_sub, neg_neg]
  simp_rw [hcurv, Matrix.transpose_apply, metricMat_fsIdxV_fsIdxV, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  have hherm : ∀ γ : Fin F.q, vGram F γ β = star (vGram F β γ) := fun γ ↦ by
    have hv := Matrix.ext_iff.mpr (vGram_conjTranspose F) γ β
    simpa [Matrix.conjTranspose_apply] using hv.symm
  simp_rw [hherm, ← star_mul', ← star_sum, Matrix.mul_apply]

private lemma chernCurv4_zero_one' (h : IsHermitianLieAlgebra J g)
    (W U V : oneZeroSpace h.isComplex) : chernCurv4 h 0 W U V = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_one, zero_mul]

private lemma chernCurv4_zero_two' (h : IsHermitianLieAlgebra J g)
    (Z U V : oneZeroSpace h.isComplex) : chernCurv4 h Z 0 U V = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_two, star_zero, zero_mul]

private lemma chernCurv4_zero_three' (h : IsHermitianLieAlgebra J g)
    (Z W V : oneZeroSpace h.isComplex) : chernCurv4 h Z W 0 V = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_three, zero_mul]

private lemma chernCurv4_zero_four' (h : IsHermitianLieAlgebra J g)
    (Z W U : oneZeroSpace h.isComplex) : chernCurv4 h Z W U 0 = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_four, star_zero, zero_mul]

private lemma chernCurv4_sum_one' (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z : κ → oneZeroSpace h.isComplex) (W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h (∑ i ∈ s, Z i) W U V = ∑ i ∈ s, chernCurv4 h (Z i) W U V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_one']
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_sum_two' (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z : oneZeroSpace h.isComplex) (W : κ → oneZeroSpace h.isComplex)
    (U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z (∑ i ∈ s, W i) U V = ∑ i ∈ s, chernCurv4 h Z (W i) U V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_two']
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_sum_three' (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z W : oneZeroSpace h.isComplex) (U : κ → oneZeroSpace h.isComplex)
    (V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W (∑ i ∈ s, U i) V = ∑ i ∈ s, chernCurv4 h Z W (U i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_three']
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_sum_four' (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z W U : oneZeroSpace h.isComplex) (V : κ → oneZeroSpace h.isComplex) :
    chernCurv4 h Z W U (∑ i ∈ s, V i) = ∑ i ∈ s, chernCurv4 h Z W U (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_four']
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_mixedVec_one_two (F : AdmissibleFrame h) (x : Fin F.q → ℝ)
    (U V : oneZeroSpace h.isComplex) :
    chernCurv4 h (mixedVec F x) (mixedVec F x) U V =
      ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        chernCurv4 h (F.basis (fsIdxV α)) (F.basis (fsIdxV β)) U V := by
  rw [mixedVec_def, chernCurv4_sum_one']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [chernCurv4_smul_one, chernCurv4_sum_two', Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [chernCurv4_smul_two, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma chernCurv4_mixedVec_three_two (F : AdmissibleFrame h) (x : Fin F.q → ℝ)
    (Z V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z (mixedVec F x) (mixedVec F x) V =
      ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        chernCurv4 h Z (F.basis (fsIdxV β)) (F.basis (fsIdxV α)) V := by
  rw [mixedVec_def, chernCurv4_sum_three']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [chernCurv4_smul_three, chernCurv4_sum_two', Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [chernCurv4_smul_two, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma chernCurv4_mixedVec_three_four (F : AdmissibleFrame h) (x : Fin F.q → ℝ)
    (Z W : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W (mixedVec F x) (mixedVec F x) =
      ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        chernCurv4 h Z W (F.basis (fsIdxV α)) (F.basis (fsIdxV β)) := by
  rw [mixedVec_def, chernCurv4_sum_three']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [chernCurv4_smul_three, chernCurv4_sum_four', Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [chernCurv4_smul_four, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma trace_eq_sum_eq41 [LieAlgebra.IsUnimodular ℝ L]
    (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    ∑ i : Fin F.r, chernCurv4 h (mixedVec F x) (mixedVec F x)
        (F.basis (fsIdxH i)) (F.basis (fsIdxH i)) =
      ((Matrix.trace (vMatLx F x * vMatLx F x) : ℝ) : ℂ) +
        Matrix.trace ((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x) +
        ((∑ i : Fin F.r, ∑ a : Fin F.m, Complex.normSq (mixedMatQ F x i a) : ℝ) : ℂ) := by
  have h4 : ∀ i : Fin F.r, chernCurv4 h (mixedVec F x) (mixedVec F x)
        (F.basis (fsIdxH i)) (F.basis (fsIdxH i)) =
      ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH i) (fsIdxH i) := fun i ↦ by
    rw [chernCurv4_mixedVec_one_two F x (F.basis (fsIdxH i)) (F.basis (fsIdxH i))]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [chernCurv4_basis, Matrix.mul_apply]
    have hrow : (∑ s, (metricMat h F.basis)ᵀ (fsIdxH i) s *
        curvMat h F.basis (fsIdxV α) (fsIdxV β) s (fsIdxH i)) =
        curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH i) (fsIdxH i) := by
      rw [Finset.sum_congr rfl fun s _ ↦ by rw [metricMat_transpose_fsIdxH_row F i s]]
      simp
    rw [hrow]
  simp_rw [h4]
  rw [Finset.sum_comm]
  have hswap : (∑ α : Fin F.q, ∑ i : Fin F.r, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH i) (fsIdxH i)) =
      ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        ∑ i : Fin F.r, curvMat h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH i) (fsIdxH i) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ by rw [← Finset.mul_sum]
  rw [hswap]
  simp_rw [sum_curvMat_fsIdxV_fsIdxH htwo F, mul_add, Finset.sum_add_distrib]
  have hL : (∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        ((Matrix.trace (vMatL F α * vMatL F β) : ℝ) : ℂ)) =
      ((Matrix.trace (vMatLx F x * vMatLx F x) : ℝ) : ℂ) := by
    have hv : vMatLx F x = ∑ α : Fin F.q, x α • vMatL F α := by
      ext γ β; simp [vMatLx_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hv, Finset.sum_mul, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_mul]
  have hU : (∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        ∑ i : Fin F.r, ∑ δ : Fin F.q, ∑ η : Fin F.q,
          star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxV δ)) *
            ((vGram F)ᵀ)⁻¹ δ η * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV η)) =
      Matrix.trace ((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x) := by
    rw [Matrix.trace]
    have hdiag : ∀ i : Fin F.r,
        ((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x) i i =
        ∑ δ : Fin F.q, ∑ η : Fin F.q,
          star (mixedMatF F x i δ) * ((vGram F)ᵀ)⁻¹ δ η * mixedMatF F x i η := fun i ↦ by
      rw [Matrix.mul_apply]
      conv_lhs => arg 2; ext η; rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, mixedMatU_apply]
    have hxstar : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ by simp
    simp only [Matrix.diag_apply, hdiag, mixedMatF_apply, star_sum, star_mul', hxstar]
    have h1 : ∀ i : Fin F.r,
        (∑ δ : Fin F.q, ∑ η : Fin F.q,
          (∑ β : Fin F.q,
              (x β : ℂ) * star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxV δ))) *
            ((vGram F)ᵀ)⁻¹ δ η *
            (∑ α : Fin F.q, (x α : ℂ) * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV η))) =
        ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
          ∑ δ : Fin F.q, ∑ η : Fin F.q,
            star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxV δ)) *
              ((vGram F)ᵀ)⁻¹ δ η * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV η) := by
      intro i
      have hLHS : (∑ δ : Fin F.q, ∑ η : Fin F.q,
            (∑ β : Fin F.q,
                (x β : ℂ) * star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxV δ))) *
              ((vGram F)ᵀ)⁻¹ δ η *
              (∑ α : Fin F.q,
                (x α : ℂ) * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV η))) =
          ∑ δ : Fin F.q, ∑ η : Fin F.q, ∑ α : Fin F.q, ∑ β : Fin F.q,
            (x α : ℂ) * (x β : ℂ) *
              (star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxV δ)) *
                ((vGram F)ᵀ)⁻¹ δ η * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV η)) := by
        refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
      rw [hLHS]
      conv_lhs => arg 2; ext δ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext α; arg 2; ext δ; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun δ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ by rw [← Finset.mul_sum]
  have hQ : (∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        ∑ i : Fin F.r, ∑ a : Fin F.m,
          star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
            structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a)) =
      ((∑ i : Fin F.r, ∑ a : Fin F.m, Complex.normSq (mixedMatQ F x i a) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, ← Complex.mul_conj, mixedMatQ_apply, map_sum, map_mul,
      Complex.conj_ofReal, ← Complex.star_def]
    have hswap1 : ∀ i : Fin F.r, ∀ a : Fin F.m,
        (∑ α : Fin F.q, (x α : ℂ) * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a)) *
          (∑ β : Fin F.q,
            (x β : ℂ) * star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a))) =
        ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
          (star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
            structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a)) := fun i a ↦ by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    simp_rw [hswap1]
    conv_rhs =>
      arg 2; ext i; rw [Finset.sum_comm]
    conv_rhs =>
      rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; ext α; arg 2; ext i; rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; ext α; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hL, hU, hQ]

private lemma trace_eq_sum_eq42 (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h)
    (x : Fin F.q → ℝ) :
    ∑ i : Fin F.r, chernCurv4 h (F.basis (fsIdxH i)) (mixedVec F x)
        (mixedVec F x) (F.basis (fsIdxH i)) =
      ∑ i : Fin F.r, ∑ a : Fin F.m, star (mixedMatQ F x i a) * mixedMatXi F x i a := by
  have h4 : ∀ i : Fin F.r, chernCurv4 h (F.basis (fsIdxH i)) (mixedVec F x)
        (mixedVec F x) (F.basis (fsIdxH i)) =
      ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        ∑ a : Fin F.m, star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
          (vGram F * mixedMatK F a) α i := fun i ↦ by
    rw [chernCurv4_mixedVec_three_two F x (F.basis (fsIdxH i)) (F.basis (fsIdxH i))]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [chernCurv4_fsIdxH_fsIdxV_eq htwo F i α β]
  have hxstar : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ by simp
  simp_rw [h4, mixedMatQ_apply, mixedMatXi_apply, star_sum, star_mul', hxstar]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hswap : ∀ a : Fin F.m,
      (∑ β : Fin F.q, (x β : ℂ) * star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a))) *
        (∑ α : Fin F.q, (x α : ℂ) * (vGram F * mixedMatK F a) α i) =
      ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        (star (structD h F.basis (fsIdxH i) (fsIdxV β) (fsIdxW a)) *
          (vGram F * mixedMatK F a) α i) := fun a ↦ by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [Finset.sum_congr rfl fun a _ ↦ hswap a]
  rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ Finset.mul_sum _ _ _]
  rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm]
  exact Finset.sum_comm

private lemma trace_eq_sum_eq44 (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h)
    (x : Fin F.q → ℝ) :
    ∑ i : Fin F.r, chernCurv4 h (F.basis (fsIdxH i)) (F.basis (fsIdxH i))
        (mixedVec F x) (mixedVec F x) =
      ((∑ i : Fin F.r, ∑ a : Fin F.m, Complex.normSq (mixedMatXi F x i a) : ℝ) : ℂ) := by
  have h4 : ∀ i : Fin F.r, chernCurv4 h (F.basis (fsIdxH i)) (F.basis (fsIdxH i))
        (mixedVec F x) (mixedVec F x) =
      ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        ∑ a : Fin F.m, star ((vGram F * mixedMatK F a) β i) *
          (vGram F * mixedMatK F a) α i := fun i ↦ by
    rw [chernCurv4_mixedVec_three_four F x (F.basis (fsIdxH i)) (F.basis (fsIdxH i))]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [chernCurv4_fsIdxH_fsIdxH_fsIdxV htwo F i α β]
  simp_rw [h4, Complex.ofReal_sum, ← Complex.mul_conj, mixedMatXi_apply, map_sum, map_mul,
    Complex.conj_ofReal, ← Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hswap : ∀ a : Fin F.m,
      (∑ α : Fin F.q, (x α : ℂ) * (vGram F * mixedMatK F a) α i) *
        (∑ β : Fin F.q, (x β : ℂ) * star ((vGram F * mixedMatK F a) β i)) =
      ∑ α : Fin F.q, ∑ β : Fin F.q, (x α : ℂ) * (x β : ℂ) *
        (star ((vGram F * mixedMatK F a) β i) * (vGram F * mixedMatK F a) α i) := fun a ↦ by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [Finset.sum_congr rfl fun a _ ↦ hswap a]
  rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ Finset.mul_sum _ _ _]
  rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm]
  exact Finset.sum_comm

/-- **Lemma 5.2 (`arXiv:2610.34820`, Eq. (40))**: Under unimodularity and two-step solvability,
`4 ∑_i \widehat{R}_{x \bar x i \bar i} = tr(L_x^2) + tr(U_x^* G^{-T} U_x) + ‖Q_x + Ξ_x‖_HS^2`
for every real middle vector `x : Fin F.q → ℝ`. -/
theorem lem_trace_identity [LieAlgebra.IsUnimodular ℝ L]
    (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    (4 : ℂ) * ∑ i : Fin F.r, symmChernCurv4 h (mixedVec F x) (mixedVec F x)
        (F.basis (fsIdxH i)) (F.basis (fsIdxH i)) =
      ((Matrix.trace (vMatLx F x * vMatLx F x) : ℝ) : ℂ) +
        Matrix.trace ((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x) +
        ((∑ i : Fin F.r, ∑ a : Fin F.m,
          Complex.normSq ((mixedMatQ F x + mixedMatXi F x) i a) : ℝ) : ℂ) := by
  have h43 : ∑ i : Fin F.r, chernCurv4 h (mixedVec F x) (F.basis (fsIdxH i))
        (F.basis (fsIdxH i)) (mixedVec F x) =
      ∑ i : Fin F.r, ∑ a : Fin F.m, star (mixedMatXi F x i a) * mixedMatQ F x i a := by
    have hconj : ∀ i : Fin F.r, chernCurv4 h (mixedVec F x) (F.basis (fsIdxH i))
          (F.basis (fsIdxH i)) (mixedVec F x) =
        star (chernCurv4 h (F.basis (fsIdxH i)) (mixedVec F x)
          (mixedVec F x) (F.basis (fsIdxH i))) := fun i ↦
      chernCurv4_conj_symm h _ _ _ _
    simp_rw [hconj, ← star_sum, trace_eq_sum_eq42 htwo F x, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hnorm : ((∑ i : Fin F.r, ∑ a : Fin F.m,
        Complex.normSq ((mixedMatQ F x + mixedMatXi F x) i a) : ℝ) : ℂ) =
      ((∑ i : Fin F.r, ∑ a : Fin F.m, Complex.normSq (mixedMatQ F x i a) : ℝ) : ℂ) +
        (∑ i : Fin F.r, ∑ a : Fin F.m, star (mixedMatQ F x i a) * mixedMatXi F x i a) +
        (∑ i : Fin F.r, ∑ a : Fin F.m, star (mixedMatXi F x i a) * mixedMatQ F x i a) +
        ((∑ i : Fin F.r, ∑ a : Fin F.m, Complex.normSq (mixedMatXi F x i a) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, ← Complex.mul_conj, Matrix.add_apply, map_add,
      ← Complex.star_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hsplit : (4 : ℂ) * ∑ i : Fin F.r, symmChernCurv4 h (mixedVec F x) (mixedVec F x)
        (F.basis (fsIdxH i)) (F.basis (fsIdxH i)) =
      (∑ i : Fin F.r, chernCurv4 h (mixedVec F x) (mixedVec F x)
        (F.basis (fsIdxH i)) (F.basis (fsIdxH i))) +
      (∑ i : Fin F.r, chernCurv4 h (F.basis (fsIdxH i)) (mixedVec F x)
        (mixedVec F x) (F.basis (fsIdxH i))) +
      (∑ i : Fin F.r, chernCurv4 h (mixedVec F x) (F.basis (fsIdxH i))
        (F.basis (fsIdxH i)) (mixedVec F x)) +
      (∑ i : Fin F.r, chernCurv4 h (F.basis (fsIdxH i)) (F.basis (fsIdxH i))
        (mixedVec F x) (mixedVec F x)) := by
    rw [Finset.mul_sum]
    simp only [symmChernCurv4_def, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℂ) ≠ 0),
      one_mul, Finset.sum_add_distrib]
  rw [hsplit, trace_eq_sum_eq41 htwo F x, trace_eq_sum_eq42 htwo F x, h43,
    trace_eq_sum_eq44 htwo F x, hnorm]
  ring

omit [FiniteDimensional ℝ L] in
private lemma vMatLx_eq_sum (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    vMatLx F x = ∑ α : Fin F.q, x α • vMatL F α := by
  ext γ β
  simp [vMatLx_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

@[ext] private structure VAlg (F : AdmissibleFrame h) (htwo : IsTwoStepSolvable L) where
  val : fsV J g

@[instance_reducible]
private noncomputable def VAlg.instNonUnitalCommRing (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) : NonUnitalCommRing (VAlg F htwo) :=
  let : AddCommGroup (VAlg F htwo) :=
    let : Zero (VAlg F htwo) := ⟨⟨0⟩⟩
    let : Add (VAlg F htwo) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
    let : Neg (VAlg F htwo) := ⟨fun a ↦ ⟨-a.val⟩⟩
    let : Sub (VAlg F htwo) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
    let : SMul ℕ (VAlg F htwo) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
    let : SMul ℤ (VAlg F htwo) := ⟨fun z a ↦ ⟨z • a.val⟩⟩
    (by rintro ⟨_⟩ ⟨_⟩ rfl; rfl :
        Function.Injective (VAlg.val : VAlg F htwo → fsV J g)).addCommGroup
      VAlg.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  { mul := fun a b ↦ ⟨vMul F a.val b.val⟩
    left_distrib := fun a b c ↦ VAlg.ext (map_add (vMul F a.val) b.val c.val)
    right_distrib := fun a b c ↦ VAlg.ext (by
      change vMul F (a.val + b.val) c.val = vMul F a.val c.val + vMul F b.val c.val
      simp only [map_add, LinearMap.add_apply])
    zero_mul := fun a ↦ VAlg.ext (by change vMul F 0 a.val = 0; simp)
    mul_zero := fun a ↦ VAlg.ext (by change vMul F a.val 0 = 0; simp)
    mul_assoc := fun a b c ↦ VAlg.ext (vMul_assoc F htwo a.val b.val c.val)
    mul_comm := fun a b ↦ VAlg.ext (vMul_comm F htwo a.val b.val) }

attribute [local instance] VAlg.instNonUnitalCommRing

@[instance_reducible]
private def VAlg.instModule (F : AdmissibleFrame h) (htwo : IsTwoStepSolvable L) :
    Module ℝ (VAlg F htwo) where
  smul := fun r a ↦ ⟨r • a.val⟩
  one_smul := fun _ ↦ VAlg.ext (one_smul ℝ _)
  mul_smul := fun _ _ _ ↦ VAlg.ext (mul_smul _ _ _)
  smul_zero := fun _ ↦ VAlg.ext (smul_zero _)
  smul_add := fun _ _ _ ↦ VAlg.ext (smul_add _ _ _)
  add_smul := fun _ _ _ ↦ VAlg.ext (add_smul _ _ _)
  zero_smul := fun _ ↦ VAlg.ext (zero_smul ℝ _)

attribute [local instance] VAlg.instModule

private theorem VAlg.instIsScalarTower (F : AdmissibleFrame h) (htwo : IsTwoStepSolvable L) :
    IsScalarTower ℝ (VAlg F htwo) (VAlg F htwo) :=
  ⟨fun r a b ↦ VAlg.ext (by
    change vMul F (r • a.val) b.val = r • vMul F a.val b.val
    rw [map_smul, LinearMap.smul_apply])⟩

private theorem VAlg.instSMulCommClass (F : AdmissibleFrame h) (htwo : IsTwoStepSolvable L) :
    SMulCommClass ℝ (VAlg F htwo) (VAlg F htwo) :=
  ⟨fun r a b ↦ VAlg.ext (by
    change r • vMul F a.val b.val = vMul F a.val (r • b.val)
    rw [map_smul])⟩

attribute [local instance] VAlg.instIsScalarTower VAlg.instSMulCommClass

private noncomputable def vAlgEquiv (F : AdmissibleFrame h) (htwo : IsTwoStepSolvable L) :
    fsV J g ≃ₗ[ℝ] VAlg F htwo where
  toFun v := ⟨v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl

private lemma toMatrix_mulLeft_vAlg (F : AdmissibleFrame h) (htwo : IsTwoStepSolvable L)
    (x : fsV J g) :
    let b := F.vBasis.map (vAlgEquiv F htwo)
    LinearMap.toMatrix b b (LinearMap.mulLeft ℝ (⟨x⟩ : VAlg F htwo)) =
      vMatLx F (fun α ↦ F.vBasis.repr x α) := by
  intro b
  rw [vMatLx_eq_sum]
  ext γ β
  rw [LinearMap.toMatrix_apply, Module.Basis.map_apply, vAlgEquiv]
  simp only [LinearEquiv.coe_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vMatL_apply]
  change b.repr ⟨vMul F x (F.vBasis β)⟩ γ = _
  have hrepr : ∀ y : fsV J g, b.repr ⟨y⟩ γ = F.vBasis.repr y γ := fun _ ↦ rfl
  rw [hrepr, ← F.vBasis.sum_repr x, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, vMul_basis,
    map_sum, Finset.sum_apply']
  simp [Module.Basis.repr_self, Finsupp.single_apply, mul_comm]

private lemma trace_vMatLx_eq_zero_of_algPow_eq_bot (F : AdmissibleFrame h)
    (htwo : IsTwoStepSolvable L) {N : ℕ} (_hN : 1 ≤ N) (hbot : algPow (VAlg F htwo) N = ⊥)
    (x : Fin F.q → ℝ) :
    Matrix.trace (vMatLx F x) = 0 ∧ Matrix.trace (vMatLx F x * vMatLx F x) = 0 := by
  let u : fsV J g := ∑ α : Fin F.q, x α • F.vBasis α
  let b := F.vBasis.map (vAlgEquiv F htwo)
  have hu_repr : ∀ α : Fin F.q, F.vBasis.repr u α = x α := fun α ↦ by
    simp [u, Module.Basis.repr_self, Finsupp.single_apply]
  have hmat : LinearMap.toMatrix b b (LinearMap.mulLeft ℝ (⟨u⟩ : VAlg F htwo)) = vMatLx F x := by
    rw [toMatrix_mulLeft_vAlg]
    congr 1; ext α; exact hu_repr α
  have hpow_mem : ∀ (k : ℕ) (z : VAlg F htwo),
      ((LinearMap.mulLeft ℝ (⟨u⟩ : VAlg F htwo)) ^ k) z ∈ algPow (VAlg F htwo) (k + 1) := by
    intro k z
    induction k with
    | zero =>
      rw [pow_zero]
      change z ∈ algPow (VAlg F htwo) 1
      rw [algPow_one]
      exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ']
      change (⟨u⟩ : VAlg F htwo) * ((LinearMap.mulLeft ℝ (⟨u⟩ : VAlg F htwo)) ^ k) z ∈ _
      exact mul_mem_algPow (VAlg F htwo) (Nat.succ_pos k) ih
  have hpow0 : (LinearMap.mulLeft ℝ (⟨u⟩ : VAlg F htwo)) ^ N = 0 := by
    refine LinearMap.ext fun z ↦ ?_
    have hmem : ((LinearMap.mulLeft ℝ (⟨u⟩ : VAlg F htwo)) ^ N) z ∈ algPow (VAlg F htwo) N :=
      algPow_antitone (VAlg F htwo) (Nat.le_succ N) (hpow_mem N z)
    rwa [hbot, Submodule.mem_bot] at hmem
  have hmat_pow : (vMatLx F x) ^ N = 0 := by
    rw [← hmat, LinearMap.toMatrix_pow, hpow0, map_zero]
  have hnil1 : IsNilpotent (Matrix.toLin' (vMatLx F x)) :=
    ⟨N, by rw [← Matrix.toLin'_pow, hmat_pow, map_zero]⟩
  have hnil2 : IsNilpotent (Matrix.toLin' (vMatLx F x * vMatLx F x)) :=
    ⟨N, by
      rw [← Matrix.toLin'_pow, ← sq, ← pow_mul, mul_comm 2 N, pow_mul, hmat_pow,
        zero_pow two_ne_zero, map_zero]⟩
  have htr1 : LinearMap.trace ℝ (Fin F.q → ℝ) (Matrix.toLin' (vMatLx F x)) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil1).eq_zero
  have htr2 : LinearMap.trace ℝ (Fin F.q → ℝ) (Matrix.toLin' (vMatLx F x * vMatLx F x)) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil2).eq_zero
  rw [Matrix.trace_toLin'_eq] at htr1 htr2
  exact ⟨htr1, htr2⟩

/-- **Lemma 5.3 (`arXiv:2610.34820`, Eq. (45))**: In the mixed Freibert–Swann type under
unimodularity and constant Chern HSC, `(V, ∘)` is nilpotent and for every real `x : Fin F.q → ℝ`,
`F_x = 0` and `Q_x + Ξ_x = 0`. -/
theorem lem_nilpotent [LieAlgebra.IsUnimodular ℝ L]
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hmix : IsMixedFreibertSwannType L J g) {c : ℝ} (hc : HasConstChernHSC h c)
    (F : AdmissibleFrame h) :
    (∃ N : ℕ, 1 ≤ N ∧ vPow F N = ⊥) ∧
      (∀ x : Fin F.q → ℝ, mixedMatF F x = 0 ∧ mixedMatQ F x + mixedMatXi F x = 0) := by
  obtain ⟨hc0, _, _⟩ := lem_mixed_zero h htwo hmix hc
  have hconst0 : HasConstChernHSC h 0 := hc0 ▸ hc
  have hsymm0 : ∀ Z W U V : oneZeroSpace h.isComplex, symmChernCurv4 h Z W U V = 0 := by
    intro Z W U V
    have hp := (hasConstChernHSC_iff_symmChernCurv4 h 0).mp hconst0 Z W U V
    simpa using hp
  have hU_nonneg : ∀ x : Fin F.q → ℝ,
      0 ≤ (Matrix.trace ((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x)).re ∧
      ((Matrix.trace ((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x)).re = 0 →
        mixedMatF F x = 0) := by
    intro x
    have hdiag : ∀ i : Fin F.r,
        ((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x) i i =
          (star fun γ ↦ mixedMatU F x γ i) ⬝ᵥ
            (((vGram F)ᵀ)⁻¹ *ᵥ fun γ ↦ mixedMatU F x γ i) := fun i ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Matrix.conjTranspose_apply, Pi.star_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hnonneg_i : ∀ i : Fin F.r,
        0 ≤ (((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x) i i).re := fun i ↦ by
      rw [hdiag i]
      exact (posDef_star_dotProduct_nonneg (vGram_transpose_inv_posDef F) _).1
    refine ⟨?_, fun hz ↦ ?_⟩
    · rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦ hnonneg_i i
    · rw [Matrix.trace, Complex.re_sum] at hz
      have h0 : ∀ i : Fin F.r,
          (((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x) i i).re = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg_i j).mp hz i (Finset.mem_univ i)
      ext i γ
      have hcol := h0 i
      rw [hdiag i] at hcol
      have him := (posDef_star_dotProduct_nonneg (vGram_transpose_inv_posDef F)
        (fun δ ↦ mixedMatU F x δ i)).2
      have hcz : (star fun δ ↦ mixedMatU F x δ i) ⬝ᵥ
          (((vGram F)ᵀ)⁻¹ *ᵥ fun δ ↦ mixedMatU F x δ i) = 0 := Complex.ext hcol him
      rw [posDef_star_dotProduct_eq_zero_iff (vGram_transpose_inv_posDef F)] at hcz
      simpa using congrFun hcz γ
  have hid_all : ∀ x : Fin F.q → ℝ,
      Matrix.trace (vMatLx F x * vMatLx F x) +
        (Matrix.trace ((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x)).re +
        ∑ i : Fin F.r, ∑ a : Fin F.m, Complex.normSq ((mixedMatQ F x + mixedMatXi F x) i a) =
      0 := fun x ↦ by
    have hti := lem_trace_identity htwo F x
    have hlhs : (4 : ℂ) * ∑ i : Fin F.r, symmChernCurv4 h (mixedVec F x) (mixedVec F x)
        (F.basis (fsIdxH i)) (F.basis (fsIdxH i)) = 0 := by
      simp [hsymm0]
    rw [hlhs] at hti
    have hre := congrArg Complex.re hti
    simpa only [Complex.zero_re, Complex.add_re, Complex.ofReal_re] using hre.symm
  have halg_nil : ∃ N : ℕ, 1 ≤ N ∧ algPow (VAlg F htwo) N = ⊥ := by
    by_contra hnot
    have _ : FiniteDimensional ℝ (VAlg F htwo) := Module.Finite.equiv (vAlgEquiv F htwo)
    obtain ⟨y, hy_sq, _, hy_pos⟩ := lem_algebra_exists_idempotent_of_not_nilpotent hnot
    let yv : Fin F.q → ℝ := fun α ↦ F.vBasis.repr y.val α
    let b := F.vBasis.map (vAlgEquiv F htwo)
    have hL_mat : LinearMap.toMatrix b b (LinearMap.mulLeft ℝ y) = vMatLx F yv := by
      simpa only [yv] using toMatrix_mulLeft_vAlg F htwo y.val
    have htr : vMatLx F yv * vMatLx F yv = vMatLx F yv := by
      rw [← hL_mat, ← LinearMap.toMatrix_mul b (LinearMap.mulLeft ℝ y) (LinearMap.mulLeft ℝ y)]
      have hm : LinearMap.mulLeft ℝ y * LinearMap.mulLeft ℝ y = LinearMap.mulLeft ℝ y := by
        apply LinearMap.ext; intro z; change y * (y * z) = y * z; rw [← mul_assoc, hy_sq]
      rw [hm]
    have hy_tr_pos : 0 < Matrix.trace (vMatLx F yv) := by
      rw [← hL_mat, ← LinearMap.trace_eq_matrix_trace ℝ b]; exact hy_pos
    have hidy := hid_all yv
    rw [htr] at hidy
    have hU := (hU_nonneg yv).1
    have hQ : 0 ≤ ∑ i : Fin F.r, ∑ a : Fin F.m,
        Complex.normSq ((mixedMatQ F yv + mixedMatXi F yv) i a) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ Complex.normSq_nonneg _
    linarith
  obtain ⟨N, hN, hbot⟩ := halg_nil
  have hnil : ∃ N' : ℕ, 1 ≤ N' ∧ vPow F N' = ⊥ := by
    refine vPow_nilpotent_of_trace_eq_zero F htwo fun α ↦ ?_
    have hsingle : vMatLx F (Pi.single α (1 : ℝ)) = vMatL F α := by
      rw [vMatLx_eq_sum]
      simp [Pi.single_apply]
    rw [← hsingle]
    exact (trace_vMatLx_eq_zero_of_algPow_eq_bot F htwo hN hbot (Pi.single α 1)).1
  refine ⟨hnil, fun x ↦ ?_⟩
  have htr0 := (trace_vMatLx_eq_zero_of_algPow_eq_bot F htwo hN hbot x).2
  have hidx := hid_all x
  rw [htr0, zero_add] at hidx
  have hU_nn := (hU_nonneg x).1
  have hQ_nn : 0 ≤ ∑ i : Fin F.r, ∑ a : Fin F.m,
      Complex.normSq ((mixedMatQ F x + mixedMatXi F x) i a) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ Complex.normSq_nonneg _
  have hU0 : (Matrix.trace ((mixedMatU F x)ᴴ * ((vGram F)ᵀ)⁻¹ * mixedMatU F x)).re = 0 := by
    linarith
  have hQ0 : ∑ i : Fin F.r, ∑ a : Fin F.m,
      Complex.normSq ((mixedMatQ F x + mixedMatXi F x) i a) = 0 := by
    linarith
  refine ⟨(hU_nonneg x).2 hU0, ?_⟩
  ext i a
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg _).mp hQ0 i (Finset.mem_univ i)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ Complex.normSq_nonneg _).mp hi
    a (Finset.mem_univ a)
  exact Complex.normSq_eq_zero.mp ha

end MixedTraceIdentity

end Papers.arxiv_2610_34820
