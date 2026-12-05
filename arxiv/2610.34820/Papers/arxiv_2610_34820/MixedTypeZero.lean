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

public import Papers.arxiv_2610_34820.AdmissibleFrame

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace

/-!
# Mixed Freibert–Swann Type: Zero Curvature and Block Matrices

Formalizes Lemma 5.1 (Eq. (35)) and the middle-direction block matrices together with the
unimodularity trace relation (Eqs. (38)–(39)) of Section 5 of `arXiv:2610.34820`.

## Main declarations

- `Papers.arxiv_2610_34820.lem_mixed_zero`: Lemma 5.1 (Eq. (35)).
- `Papers.arxiv_2610_34820.mixedVec`, `vMatLx`, `mixedMatP`, `mixedMatF`, `mixedMatQ`,
  `mixedMatY`, `mixedMatU`, `mixedMatK`, `mixedMatXi`: real middle linear combinations and block
  structure-constant matrices.
- `Papers.arxiv_2610_34820.mixed_trace_p_sub_conj`: Eq. (39) unimodularity trace identity.

## Source correspondence

- Section 5 (`arXiv:2610.34820`):
  - Lemma 5.1 (Eq. (35)): `lem_mixed_zero`.
  - Eqs. (38)–(39): `mixedMatK`, `mixedMatXi`, `mixed_trace_p_sub_conj`.
-/

public section

open scoped TensorProduct ComplexOrder Matrix

namespace Papers.arxiv_2610_34820

section MixedZero

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}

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

private lemma coe_sum_oneZero {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    {κ : Type*} (s : Finset κ) (f : κ → oneZeroSpace hJ) :
    ((∑ i ∈ s, f i : oneZeroSpace hJ) : ℂ ⊗[ℝ] L) = ∑ i ∈ s, (f i : ℂ ⊗[ℝ] L) :=
  map_sum (oneZeroSpace hJ).toSubmodule.subtype f s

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

private lemma metricMat_transpose_fsIdxH_row {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (i : Fin F.r) (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    (metricMat h F.basis)ᵀ (fsIdxH i) s = if s = fsIdxH i then 1 else 0 := by
  rw [Matrix.transpose_apply]
  rcases s with j | (α | a)
  · rw [metricMat_fsIdxH_fsIdxH F j i]
    simp [fsIdxH_def, eq_comm]
  · rw [metricMat_fsIdxV_fsIdxH F α i]
    simp [fsIdxH_def]
  · rw [metricMat_fsIdxW_fsIdxH F a i]
    simp [fsIdxH_def]

private lemma metricMat_transpose_fsIdxW_row {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (a : Fin F.m) (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    (metricMat h F.basis)ᵀ (fsIdxW a) s = if s = fsIdxW a then 1 else 0 := by
  rw [Matrix.transpose_apply]
  rcases s with j | (α | b)
  · rw [metricMat_fsIdxH_fsIdxW F j a]
    simp [fsIdxW_def]
  · rw [metricMat_fsIdxV_fsIdxW F α a]
    simp [fsIdxW_def]
  · rw [metricMat_fsIdxW_fsIdxW F b a]
    simp [fsIdxW_def, eq_comm]

private lemma metricMat_transpose_fsIdxW_col {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (a : Fin F.m) (t : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    (metricMat h F.basis)ᵀ t (fsIdxW a) = if t = fsIdxW a then 1 else 0 := by
  rw [Matrix.transpose_apply]
  rcases t with j | (α | b)
  · rw [metricMat_fsIdxW_fsIdxH F a j]
    simp [fsIdxW_def]
  · rw [metricMat_fsIdxW_fsIdxV F a α]
    simp [fsIdxW_def]
  · rw [metricMat_fsIdxW_fsIdxW F a b]
    simp [fsIdxW_def, eq_comm]

private lemma connMatA_fsIdxH_row_fsIdxH {h : IsHermitianLieAlgebra J g}
    (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h) (i k : Fin F.r)
    (s : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    connMatA h F.basis (fsIdxH i) (fsIdxH k) s = 0 := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hinv : ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH k) t =
      if t = fsIdxH k then 1 else 0 := by
    rcases t with j | (α | a)
    · simp [fsIdxH_def, eq_comm]
    · simp [fsIdxH_def]
    · simp [fsIdxH_def]
  rw [hinv]
  split_ifs with ht
  · subst ht
    rw [one_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [Matrix.transpose_apply, dMat_apply, structD_fsIdxH F htwo, zero_mul]
  · rw [zero_mul]

variable [FiniteDimensional ℝ L]

private lemma connMatA_col_fsIdxW_eq_zero {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m)
    (q : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (a : Fin F.m) :
    connMatA h F.basis p q (fsIdxW a) = 0 := by
  rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Matrix.mul_apply, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [metricMat_transpose_fsIdxW_col F a t]
  split_ifs with ht
  · subst ht
    rw [Matrix.transpose_apply, dMat_apply, structD_fsIdxW F a p s, zero_mul]
  · rw [mul_zero]

private lemma connMatB_row_fsIdxW_eq_zero {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m)
    (a : Fin F.m) (q : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    connMatB h F.basis p (fsIdxW a) q = 0 := by
  simp [connMatB_apply]

private lemma chernCurv4_zero_one (h : IsHermitianLieAlgebra J g)
    (W U V : oneZeroSpace h.isComplex) : chernCurv4 h 0 W U V = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_one, zero_mul]

private lemma chernCurv4_zero_two (h : IsHermitianLieAlgebra J g)
    (Z U V : oneZeroSpace h.isComplex) : chernCurv4 h Z 0 U V = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_two, star_zero, zero_mul]

private lemma chernCurv4_zero_three (h : IsHermitianLieAlgebra J g)
    (Z W V : oneZeroSpace h.isComplex) : chernCurv4 h Z W 0 V = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_three, zero_mul]

private lemma chernCurv4_zero_four (h : IsHermitianLieAlgebra J g)
    (Z W U : oneZeroSpace h.isComplex) : chernCurv4 h Z W U 0 = 0 := by
  rw [← zero_smul ℂ (0 : oneZeroSpace h.isComplex), chernCurv4_smul_four, star_zero, zero_mul]

private lemma chernCurv4_sum_one (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z : κ → oneZeroSpace h.isComplex) (W U V : oneZeroSpace h.isComplex) :
    chernCurv4 h (∑ i ∈ s, Z i) W U V = ∑ i ∈ s, chernCurv4 h (Z i) W U V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_one]
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_sum_two (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z : oneZeroSpace h.isComplex) (W : κ → oneZeroSpace h.isComplex)
    (U V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z (∑ i ∈ s, W i) U V = ∑ i ∈ s, chernCurv4 h Z (W i) U V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_two]
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_sum_three (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z W : oneZeroSpace h.isComplex) (U : κ → oneZeroSpace h.isComplex)
    (V : oneZeroSpace h.isComplex) :
    chernCurv4 h Z W (∑ i ∈ s, U i) V = ∑ i ∈ s, chernCurv4 h Z W (U i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_three]
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_sum_four (h : IsHermitianLieAlgebra J g) {κ : Type*} (s : Finset κ)
    (Z W U : oneZeroSpace h.isComplex) (V : κ → oneZeroSpace h.isComplex) :
    chernCurv4 h Z W U (∑ i ∈ s, V i) = ∑ i ∈ s, chernCurv4 h Z W U (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chernCurv4_zero_four]
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma chernCurv4_fsIdxH {h : IsHermitianLieAlgebra J g}
    (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h) (i j k l : Fin F.r) :
    chernCurv4 h (F.basis (fsIdxH i)) (F.basis (fsIdxH j))
        (F.basis (fsIdxH k)) (F.basis (fsIdxH l)) =
      ∑ a : Fin F.m, structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW a) *
        star (structD h F.basis (fsIdxH l) (fsIdxH j) (fsIdxW a)) := by
  rw [chernCurv4_basis, Matrix.mul_apply]
  have hrow : (∑ s, (metricMat h F.basis)ᵀ (fsIdxH l) s *
      curvMat h F.basis (fsIdxH i) (fsIdxH j) s (fsIdxH k)) =
      curvMat h F.basis (fsIdxH i) (fsIdxH j) (fsIdxH l) (fsIdxH k) := by
    rw [Finset.sum_congr rfl fun s _ ↦ by
      rw [metricMat_transpose_fsIdxH_row F l s]]
    simp
  rw [hrow, curvMat_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    structD_fsIdxH F htwo, star_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero]
  have hAB : (connMatA h F.basis (fsIdxH i) * connMatB h F.basis (fsIdxH j))
      (fsIdxH l) (fsIdxH k) = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun s _ ↦ by
      rw [connMatA_fsIdxH_row_fsIdxH htwo F i l s, zero_mul]
  rw [hAB, zero_sub, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hH : ∑ p : Fin F.r, connMatB h F.basis (fsIdxH j) (fsIdxH l) (fsIdxH p) *
      connMatA h F.basis (fsIdxH i) (fsIdxH p) (fsIdxH k) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      simp [connMatB_apply, structD_fsIdxH F htwo]
  have hV : ∑ α : Fin F.q, connMatB h F.basis (fsIdxH j) (fsIdxH l) (fsIdxV α) *
      connMatA h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH k) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by
      simp [connMatB_apply, structD_fsIdxV_fsIdxH F htwo]
  rw [hH, hV, zero_add, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change -(connMatB h F.basis (fsIdxH j) (fsIdxH l) (fsIdxW a) *
      connMatA h F.basis (fsIdxH i) (fsIdxW a) (fsIdxH k)) = _
  have hA : ((((metricMat h F.basis)ᵀ)⁻¹ * (dMat h F.basis (fsIdxH i))ᵀ) *
      (metricMat h F.basis)ᵀ) (fsIdxW a) (fsIdxH k) =
      structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW a) := by
    have hinvW : ∀ s, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxW a) s =
        if s = fsIdxW a then 1 else 0 := fun s ↦ by
      rcases s with p | (α | b)
      · simp [fsIdxW_def]
      · simp [fsIdxW_def]
      · simp [fsIdxW_def, eq_comm]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hinvW, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply]
    have hcol : ∀ t, (metricMat h F.basis)ᵀ t (fsIdxH k) =
        if t = fsIdxH k then 1 else 0 := fun t ↦ by
      rw [Matrix.transpose_apply]
      rcases t with p | (α | b)
      · rw [metricMat_fsIdxH_fsIdxH]; simp [fsIdxH_def, eq_comm]
      · rw [metricMat_fsIdxH_fsIdxV]; simp [fsIdxH_def]
      · rw [metricMat_fsIdxH_fsIdxW]; simp [fsIdxH_def]
    simp_rw [hcol]
    simp only [Matrix.transpose_apply, dMat_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [connMatB_apply, connMatA_def, hA]; ring

private lemma chernCurv4_fsIdxW_diag {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (a : Fin F.m) :
    let d : (Fin F.r ⊕ Fin F.q ⊕ Fin F.m) → ℂ :=
      fun q ↦ structD h F.basis q (fsIdxW a) (fsIdxW a)
    chernCurv4 h (F.basis (fsIdxW a)) (F.basis (fsIdxW a))
        (F.basis (fsIdxW a)) (F.basis (fsIdxW a)) =
      -(star (star d) ⬝ᵥ ((metricMat h F.basis)ᵀ *ᵥ star d)) := by
  intro d
  rw [chernCurv4_basis, Matrix.mul_apply]
  have hrow : (∑ s, (metricMat h F.basis)ᵀ (fsIdxW a) s *
      curvMat h F.basis (fsIdxW a) (fsIdxW a) s (fsIdxW a)) =
      curvMat h F.basis (fsIdxW a) (fsIdxW a) (fsIdxW a) (fsIdxW a) := by
    rw [Finset.sum_congr rfl fun s _ ↦ by rw [metricMat_transpose_fsIdxW_row F a s]]
    simp
  rw [hrow, curvMat_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    connMatB_row_fsIdxW_eq_zero, mul_zero, Finset.sum_const_zero, add_zero]
  have hBA : (connMatB h F.basis (fsIdxW a) * connMatA h F.basis (fsIdxW a))
      (fsIdxW a) (fsIdxW a) = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun s _ ↦ by rw [connMatB_row_fsIdxW_eq_zero, zero_mul]
  have hAs : ∑ p, star (structD h F.basis p (fsIdxW a) (fsIdxW a)) *
      connMatA h F.basis p (fsIdxW a) (fsIdxW a) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [connMatA_col_fsIdxW_eq_zero, mul_zero]
  rw [hBA, hAs, sub_zero, sub_zero, Matrix.mul_apply]
  have hArow : ∀ p, connMatA h F.basis (fsIdxW a) (fsIdxW a) p =
      ∑ q, d q * (metricMat h F.basis)ᵀ q p := fun p ↦ by
    rw [connMatA_def, Matrix.mul_assoc, Matrix.mul_apply]
    have hinvW : ∀ s, ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxW a) s =
        if s = fsIdxW a then 1 else 0 := fun s ↦ by
      rcases s with j | (α | b)
      · simp [fsIdxW_def]
      · simp [fsIdxW_def]
      · simp [fsIdxW_def, eq_comm]
    simp only [hinvW, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.mul_apply, Matrix.transpose_apply, dMat_apply]
    rfl
  simp_rw [hArow, connMatB_apply, star_star, dotProduct, Matrix.mulVec, dotProduct]
  symm
  simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Pi.star_apply]; dsimp only [d]; ring



private lemma exists_admissibleFrame_with_first_W {h : IsHermitianLieAlgebra J g}
    (F₀ : AdmissibleFrame h) (hm : 0 < F₀.m)
    (u : oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h))
    (hu : hermitianMetric h.isComplex g u.1 u.1 = 1) :
    ∃ F : AdmissibleFrame h, ∃ hm' : F.m = F₀.m,
      F.basis (fsIdxW ⟨0, hm' ▸ hm⟩) = u.1 := by
  classical
  have : FiniteDimensional ℂ (oneZeroSpace h.isComplex) :=
    (inferInstance : FiniteDimensional ℂ (oneZeroSpace h.isComplex).toSubmodule)
  let : NormedAddCommGroup (oneZeroSpace h.isComplex) := (oneZeroCore h).toNormedAddCommGroup
  let : InnerProductSpace ℂ (oneZeroSpace h.isComplex) :=
    InnerProductSpace.ofCore (oneZeroCore h).toCore
  let SW := oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)
  have : FiniteDimensional ℂ SW := FiniteDimensional.finiteDimensional_submodule SW
  let i0 : Fin F₀.m := ⟨0, hm⟩
  let v : Fin F₀.m → SW := fun a ↦ if a = i0 then u else 0
  have hv_ortho : Orthonormal ℂ (({i0} : Set (Fin F₀.m)).domRestrict v) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Set.mem_singleton_iff] at ha hb; subst ha hb
    simp only [Set.domRestrict_apply, v, ↓reduceIte]
    exact hu
  obtain ⟨bW, hbW⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [← F₀.m_eq, Fintype.card_fin])
  have hbW_unit : ∀ a b : Fin F₀.m,
      hermitianMetric h.isComplex g (bW a).1 (bW b).1 = if a = b then 1 else 0 := fun a b ↦ by
    have ho := (orthonormal_iff_ite.mp bW.orthonormal) b a
    rw [Submodule.coe_inner] at ho
    change hermitianMetric h.isComplex g (bW a).1 (bW b).1 = if b = a then 1 else 0 at ho
    simpa [eq_comm] using ho
  have hbW_span : Submodule.span ℂ (Set.range fun a : Fin F₀.m ↦ (bW a).1) = SW := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro Z ⟨a, rfl⟩; exact (bW a).2
    · intro Z hZ
      have hrepr : Z = ∑ a : Fin F₀.m,
          (bW.toBasis.repr ⟨Z, hZ⟩ a) • (bW a : oneZeroSpace h.isComplex) := by
        simpa using (congrArg Subtype.val (bW.toBasis.sum_repr ⟨Z, hZ⟩)).symm
      rw [hrepr]
      exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  let vecs : Fin F₀.r ⊕ Fin F₀.q ⊕ Fin F₀.m → oneZeroSpace h.isComplex :=
    Sum.elim (fun i ↦ F₀.basis (fsIdxH i))
      (Sum.elim (fun α ↦ F₀.basis (fsIdxV α)) (fun a ↦ (bW a).1))
  have hvecs_span : ⊤ ≤ Submodule.span ℂ (Set.range vecs) := by
    intro Z _
    rw [← F₀.basis.sum_repr Z]
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    rcases p with i | (α | a)
    · exact Submodule.subset_span ⟨fsIdxH i, rfl⟩
    · exact Submodule.subset_span ⟨fsIdxV α, rfl⟩
    · have haSW : F₀.basis (fsIdxW a) ∈ SW := mem_oneZeroSub_iff.mpr (F₀.w_mem a)
      rw [← hbW_span] at haSW
      have hle : Submodule.span ℂ (Set.range fun b : Fin F₀.m ↦ (bW b).1) ≤
          Submodule.span ℂ (Set.range vecs) := by
        rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        exact Submodule.subset_span ⟨fsIdxW b, rfl⟩
      exact hle haSW
  have hcard : Fintype.card (Fin F₀.r ⊕ Fin F₀.q ⊕ Fin F₀.m) =
      Module.finrank ℂ (oneZeroSpace h.isComplex) := by
    rw [Module.finrank_eq_card_basis F₀.basis]
  let b : Module.Basis (Fin F₀.r ⊕ Fin F₀.q ⊕ Fin F₀.m) ℂ (oneZeroSpace h.isComplex) :=
    basisOfTopLeSpanOfCardEqFinrank vecs hvecs_span hcard
  have hb_apply : ∀ p, b p = vecs p :=
    fun p ↦ congrFun (coe_basisOfTopLeSpanOfCardEqFinrank vecs hvecs_span hcard) p
  refine ⟨{
    r := F₀.r
    q := F₀.q
    m := F₀.m
    basis := b
    vBasis := F₀.vBasis
    h_mem := fun i ↦ by simp [hb_apply, vecs, fsIdxH_def, F₀.h_mem i]
    h_span := by
      have heq : (Set.range fun i : Fin F₀.r ↦ b (fsIdxH i)) =
          (Set.range fun i : Fin F₀.r ↦ F₀.basis (fsIdxH i)) := by
        ext Z; simp [hb_apply, vecs, fsIdxH_def]
      rw [heq, F₀.h_span]
    h_unitary := fun i j ↦ by simp [hb_apply, vecs, fsIdxH_def, F₀.h_unitary i j]
    v_eq := fun α ↦ by simp [hb_apply, vecs, fsIdxV_def, F₀.v_eq α]
    w_mem := fun a ↦ by
      simpa [hb_apply, vecs, fsIdxW_def] using mem_oneZeroSub_iff.mp (bW a).2
    w_span := by
      have heq : (Set.range fun a : Fin F₀.m ↦ b (fsIdxW a)) =
          (Set.range fun a : Fin F₀.m ↦ (bW a).1) := by
        ext Z; simp [hb_apply, vecs, fsIdxW_def]
      rw [heq, hbW_span]
    w_unitary := fun a b ↦ by simpa [hb_apply, vecs, fsIdxW_def] using hbW_unit a b
  }, rfl, ?_⟩
  simp only [hb_apply, vecs, fsIdxW_def, Sum.elim_inr]
  exact congrArg Subtype.val (by simpa [v] using hbW i0 (Set.mem_singleton i0))

private lemma bracket_conj_oneZeroSub_W_eq_zero {h : IsHermitianLieAlgebra J g}
    (hc0 : HasConstChernHSC h 0) (F₀ : AdmissibleFrame h) (hm : 0 < F₀.m) :
    ∀ Z₁ Z₂ : oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h),
      projOneZero h.isComplex ⁅(Z₁ : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (Z₂ : ℂ ⊗[ℝ] L)⁆ = 0 := by
  let SW := oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)
  let Q : SW → SW → oneZeroSpace h.isComplex := fun Z₁ Z₂ ↦
    projOneZero h.isComplex ⁅(Z₁ : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (Z₂ : ℂ ⊗[ℝ] L)⁆
  have hdiag : ∀ Z : SW, Q Z Z = 0 := by
    intro Z
    by_cases hZ0 : Z = 0
    · subst hZ0; simp [Q]
    · have hZ_ne : (Z : oneZeroSpace h.isComplex) ≠ 0 := fun h0 ↦ hZ0 (Subtype.ext h0)
      have hn_pos : 0 < normSqOneZero h.isComplex g Z.1 := normSqOneZero_pos_of_ne_zero h hZ_ne
      let nr : ℝ := Real.sqrt (normSqOneZero h.isComplex g Z.1)
      have hnr_pos : 0 < nr := Real.sqrt_pos.mpr hn_pos
      have hnr_sq : nr ^ 2 = normSqOneZero h.isComplex g Z.1 := Real.sq_sqrt hn_pos.le
      let c : ℂ := (nr⁻¹ : ℝ)
      let u : SW := c • Z
      have hu_metric : hermitianMetric h.isComplex g u.1 u.1 = 1 := by
        have hu1 : u.1 = c • Z.1 := rfl
        rw [hu1, hermitianMetric_smul_left, hermitianMetric_smul_right,
          ← coe_normSqOneZero_eq_hermitianMetric h.isSymm Z.1]
        dsimp only [c]; rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul]
        norm_cast; rw [← hnr_sq]; field_simp [hnr_pos.ne']
      obtain ⟨F', hm', hF'⟩ := exists_admissibleFrame_with_first_W F₀ hm u hu_metric
      let i0 : Fin F'.m := ⟨0, hm' ▸ hm⟩
      have hF'0 : F'.basis (fsIdxW i0) = u.1 := hF'
      have hu_ne : u.1 ≠ 0 := fun h0 ↦ by simp [h0] at hu_metric
      have hcurv0 : chernCurv4 h u.1 u.1 u.1 u.1 = 0 := by
        have hsc := hc0 u.1 hu_ne
        rw [chernHSC_def] at hsc
        have hns1 : normSqOneZero h.isComplex g u.1 = 1 := by
          rw [← Complex.ofReal_inj, coe_normSqOneZero_eq_hermitianMetric h.isSymm u.1,
            hu_metric]; rfl
        rw [hns1, one_pow, div_one] at hsc
        exact Complex.ext hsc (chernCurv4_self_im h u.1)
      have hd0 : ∀ p, structD h F'.basis p (fsIdxW i0) (fsIdxW i0) = 0 := by
        have hdiagF := chernCurv4_fsIdxW_diag F' i0
        rw [hF'0, hcurv0, eq_comm, neg_eq_zero,
          posDef_star_dotProduct_eq_zero_iff (metricMat_transpose_posDef h F'.basis)] at hdiagF
        intro p
        have hp := congrFun hdiagF p
        exact star_eq_zero.mp hp
      have hQu : Q u u = 0 := by
        apply F'.basis.repr.injective
        ext p
        have hp := hd0 p
        rw [structD_def, hF'0, star_eq_zero] at hp
        simpa [Q] using hp
      have hc0_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hnr_pos.ne')
      have hQu_eq : Q u u = (c * star c) • Q Z Z := by
        dsimp only [Q, u]
        have hconj : TauCeti.tmulConj L (c • (Z.1 : ℂ ⊗[ℝ] L)) =
            star c • TauCeti.tmulConj L (Z.1 : ℂ ⊗[ℝ] L) := by
          rw [map_smulₛₗ, starRingEnd_apply]
        change projOneZero h.isComplex
            ⁅c • (Z.1 : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (c • (Z.1 : ℂ ⊗[ℝ] L))⁆ =
          (c * star c) • projOneZero h.isComplex ⁅(Z.1 : ℂ ⊗[ℝ] L), TauCeti.tmulConj L Z.1⁆
        rw [smul_lie, map_smul, hconj, lie_smul, map_smul, smul_smul]
      rw [hQu, eq_comm, smul_eq_zero] at hQu_eq
      exact hQu_eq.resolve_left (mul_ne_zero hc0_ne (star_ne_zero.mpr hc0_ne))
  have hadd1 : ∀ A B C : SW, Q (A + B) C = Q A C + Q B C := fun A B C ↦ by
    dsimp only [Q]
    change projOneZero h.isComplex ⁅(A.1 : ℂ ⊗[ℝ] L) + B.1, _⁆ = _
    rw [add_lie, map_add]
  have hsmul1 : ∀ (c : ℂ) (A B : SW), Q (c • A) B = c • Q A B := fun c A B ↦ by
    dsimp only [Q]
    change projOneZero h.isComplex ⁅c • (A.1 : ℂ ⊗[ℝ] L), _⁆ = _
    rw [smul_lie, map_smul]
  have hadd2 : ∀ A B C : SW, Q A (B + C) = Q A B + Q A C := fun A B C ↦ by
    dsimp only [Q]
    change projOneZero h.isComplex ⁅_, TauCeti.tmulConj L ((B.1 : ℂ ⊗[ℝ] L) + C.1)⁆ = _
    rw [map_add, lie_add, map_add]
  have hsmul2 : ∀ (c : ℂ) (A B : SW), Q A (c • B) = star c • Q A B := fun c A B ↦ by
    dsimp only [Q]
    change projOneZero h.isComplex ⁅_, TauCeti.tmulConj L (c • (B.1 : ℂ ⊗[ℝ] L))⁆ = _
    rw [map_smulₛₗ, starRingEnd_apply, lie_smul, map_smul]
  intro Z₁ Z₂
  have h1 := hdiag (Z₁ + Z₂)
  have h2 := hdiag (Z₁ - Z₂)
  have h3 := hdiag (Z₁ + Complex.I • Z₂)
  have h4 := hdiag (Z₁ - Complex.I • Z₂)
  have hsub : ∀ A B : SW, Q (A - B) (A - B) = Q A A - Q A B - Q B A + Q B B := fun A B ↦ by
    have hneg1 : ∀ U V : SW, Q (-U) V = -Q U V := fun U V ↦ by simpa using hsmul1 (-1) U V
    have hneg2 : ∀ U V : SW, Q U (-V) = -Q U V := fun U V ↦ by simpa using hsmul2 (-1) U V
    rw [sub_eq_add_neg, hadd1, hadd2, hadd2, hneg1, hneg2, hneg2, hneg1]; abel
  rw [hadd1, hadd2, hadd2, hdiag Z₁, hdiag Z₂, zero_add, add_zero] at h1
  rw [hsub Z₁ Z₂, hdiag Z₁, hdiag Z₂, zero_sub, add_zero] at h2
  rw [hadd1, hadd2, hadd2, hsmul1, hsmul2, hsmul1, hsmul2, hdiag Z₁, hdiag Z₂, smul_zero,
    smul_zero, zero_add, add_zero] at h3
  rw [hsub Z₁ (Complex.I • Z₂), hsmul1, hsmul2, hsmul1, hsmul2, hdiag Z₁, hdiag Z₂, smul_zero,
    smul_zero, zero_sub, add_zero] at h4
  have hI : star Complex.I = -Complex.I := by simp
  rw [hI] at h3 h4
  have hdiff1 : Q Z₁ Z₂ + Q Z₂ Z₁ = 0 := by
    have h := congrArg₂ (· - ·) h1 h2
    rw [sub_zero] at h
    have h2' : (2 : ℂ) • (Q Z₁ Z₂ + Q Z₂ Z₁) = 0 := by
      have h2'' : Q Z₁ Z₂ + Q Z₂ Z₁ - (-Q Z₁ Z₂ - Q Z₂ Z₁) = (2 : ℂ) • (Q Z₁ Z₂ + Q Z₂ Z₁) := by
        module
      rwa [← h2'']
    exact (smul_eq_zero.mp h2').resolve_left two_ne_zero
  have hdiff2 : Q Z₁ Z₂ - Q Z₂ Z₁ = 0 := by
    have h := congrArg (Complex.I • ·) (congrArg₂ (· - ·) h3 h4)
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    simp only [sub_zero, smul_zero, neg_smul, neg_neg, smul_neg, smul_sub, smul_add,
      smul_smul, hI2] at h
    have h2' : (2 : ℂ) • (Q Z₁ Z₂ - Q Z₂ Z₁) = 0 := by
      rw [← h]; module
    exact (smul_eq_zero.mp h2').resolve_left two_ne_zero
  have hsum : (2 : ℂ) • Q Z₁ Z₂ = 0 := by
    have h := congrArg₂ (· + ·) hdiff1 hdiff2
    rw [add_zero] at h
    rw [← h]; module
  exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero

/-- **Lemma 5.1 (`arXiv:2610.34820`)**: In the mixed Freibert–Swann type, if the Chern
holomorphic sectional curvature is constant `c`, then `c = 0`, `D_{pa}^b = 0` for all `W`-indices
`a, b` and all `p`, and `Z_a = (D_{ij}^a)` is skew-symmetric for every `W`-index `a`. -/
theorem lem_mixed_zero {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hmix : IsMixedFreibertSwannType L J g) {c : ℝ} (hc : HasConstChernHSC h c) :
    c = 0 ∧
      (∀ (F : AdmissibleFrame h) (p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (a b : Fin F.m),
        structD h F.basis p (fsIdxW a) (fsIdxW b) = 0) ∧
      (∀ (F : AdmissibleFrame h) (a : Fin F.m) (i j : Fin F.r),
        structD h F.basis (fsIdxH j) (fsIdxH i) (fsIdxW a) =
          -structD h F.basis (fsIdxH i) (fsIdxH j) (fsIdxW a)) := by
  obtain ⟨F₀⟩ := exists_admissibleFrame h
  have hr0 : 0 < F₀.r := F₀.r_pos_iff.mpr hmix.1
  have hm0 : 0 < F₀.m := F₀.m_pos_iff.mpr hmix.2.2
  have hc_nonneg : 0 ≤ c := by
    let i0 : Fin F₀.r := ⟨0, hr0⟩
    have hi0_ne : F₀.basis (fsIdxH i0) ≠ 0 := F₀.basis.ne_zero _
    have hns1 : normSqOneZero h.isComplex g (F₀.basis (fsIdxH i0)) = 1 := by
      rw [← Complex.ofReal_inj, coe_normSqOneZero_eq_hermitianMetric h.isSymm, F₀.h_unitary i0 i0]
      simp
    have hsc := hc (F₀.basis (fsIdxH i0)) hi0_ne
    rw [chernHSC_def, hns1, one_pow, div_one] at hsc
    rw [← hsc, chernCurv4_fsIdxH htwo F₀ i0 i0 i0 i0]
    have hsum_re : (∑ a : Fin F₀.m, structD h F₀.basis (fsIdxH i0) (fsIdxH i0) (fsIdxW a) *
        star (structD h F₀.basis (fsIdxH i0) (fsIdxH i0) (fsIdxW a))).re =
        ∑ a : Fin F₀.m, Complex.normSq (structD h F₀.basis (fsIdxH i0) (fsIdxH i0) (fsIdxW a)) := by
      simp [Complex.mul_conj, Complex.re_sum]
    rw [hsum_re]
    exact Finset.sum_nonneg fun a _ ↦ Complex.normSq_nonneg _
  have hc_nonpos : c ≤ 0 := by
    let a0 : Fin F₀.m := ⟨0, hm0⟩
    have ha0_ne : F₀.basis (fsIdxW a0) ≠ 0 := F₀.basis.ne_zero _
    have hns1 : normSqOneZero h.isComplex g (F₀.basis (fsIdxW a0)) = 1 := by
      rw [← Complex.ofReal_inj, coe_normSqOneZero_eq_hermitianMetric h.isSymm, F₀.w_unitary a0 a0]
      simp
    have hsc := hc (F₀.basis (fsIdxW a0)) ha0_ne
    rw [chernHSC_def, hns1, one_pow, div_one] at hsc
    rw [← hsc, chernCurv4_fsIdxW_diag F₀ a0, Complex.neg_re, neg_nonpos]
    exact (posDef_star_dotProduct_nonneg (metricMat_transpose_posDef h F₀.basis) _).1
  have hc0 : c = 0 := le_antisymm hc_nonpos hc_nonneg
  have hconst0 : HasConstChernHSC h 0 := hc0 ▸ hc
  refine ⟨hc0, fun F p a b ↦ ?_, fun F a i j ↦ ?_⟩
  · have hbr := bracket_conj_oneZeroSub_W_eq_zero hconst0 F₀ hm0
      ⟨F.basis (fsIdxW b), mem_oneZeroSub_iff.mpr (F.w_mem b)⟩
      ⟨F.basis (fsIdxW a), mem_oneZeroSub_iff.mpr (F.w_mem a)⟩
    have hp := congrArg (fun Z ↦ star (F.basis.repr Z p)) hbr
    simpa [structD_def] using hp
  · have hquad : ∀ u : Fin F.r → ℂ,
        ∑ i : Fin F.r, ∑ k : Fin F.r,
          u i * u k * structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW a) = 0 := by
      intro u
      let U : oneZeroSpace h.isComplex := ∑ i : Fin F.r, u i • F.basis (fsIdxH i)
      have hU0 : chernCurv4 h U U U U = 0 := by
        by_cases hU : U = 0
        · rw [hU]; simpa using chernCurv4_smul_one h 0 0 0 0 0
        · have hsc := hconst0 U hU
          rw [chernHSC_def] at hsc
          have hns_pos := normSqOneZero_pos_of_ne_zero h hU
          have hre : (chernCurv4 h U U U U).re = 0 := by
            rw [div_eq_zero_iff] at hsc
            exact hsc.resolve_right (pow_ne_zero 2 hns_pos.ne')
          exact Complex.ext hre (chernCurv4_self_im h U)
      have hexp : chernCurv4 h U U U U =
          ∑ b : Fin F.m, (Complex.normSq (∑ i : Fin F.r, ∑ k : Fin F.r,
            u i * u k * structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW b)) : ℂ) := by
        dsimp only [U]
        rw [chernCurv4_sum_one h]
        simp_rw [chernCurv4_smul_one h, chernCurv4_sum_two h, chernCurv4_smul_two h,
          chernCurv4_sum_three h, chernCurv4_smul_three h, chernCurv4_sum_four h,
          chernCurv4_smul_four h, chernCurv4_fsIdxH htwo F, Finset.mul_sum]
        have hswap2 : ∀ f : Fin F.r → Fin F.r → Fin F.r → Fin F.r → Fin F.m → ℂ,
            (∑ i, ∑ j, ∑ k, ∑ l, ∑ b, f i j k l b) =
              ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l b := by
          intro f
          have h4 : ∀ i j k, (∑ l, ∑ b, f i j k l b) = ∑ b, ∑ l, f i j k l b :=
            fun _ _ _ ↦ Finset.sum_comm
          have h3 : ∀ i j, (∑ k, ∑ l, ∑ b, f i j k l b) = ∑ b, ∑ k, ∑ l, f i j k l b :=
            fun i j ↦ by simp_rw [h4 i j]; exact Finset.sum_comm
          have h2 : ∀ i, (∑ j, ∑ k, ∑ l, ∑ b, f i j k l b) =
              ∑ b, ∑ j, ∑ k, ∑ l, f i j k l b :=
            fun i ↦ by simp_rw [h3 i]; exact Finset.sum_comm
          simp_rw [h2]; exact Finset.sum_comm
        have hswap1 : ∀ b : Fin F.m,
            (∑ i : Fin F.r, ∑ j : Fin F.r, ∑ k : Fin F.r, ∑ l : Fin F.r,
              u i * (star (u j) * (u k * (star (u l) *
                (structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW b) *
                  star (structD h F.basis (fsIdxH l) (fsIdxH j) (fsIdxW b))))))) =
            (Complex.normSq (∑ i : Fin F.r, ∑ k : Fin F.r,
              u i * u k * structD h F.basis (fsIdxH k) (fsIdxH i) (fsIdxW b)) : ℂ) := by
          intro b
          symm
          rw [← Complex.mul_conj, map_sum]
          simp_rw [map_sum, map_mul, ← starRingEnd_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun l _ ↦ by ring
        calc _ = _ := hswap2 _
          _ = _ := Finset.sum_congr rfl fun b _ ↦ hswap1 b
      rw [hU0] at hexp
      have hre0 := congrArg Complex.re hexp
      simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at hre0
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ Complex.normSq_nonneg _).mp
        hre0.symm a (Finset.mem_univ a)
      exact Complex.normSq_eq_zero.mp hterm
    have hdiag_i : ∀ p : Fin F.r,
        structD h F.basis (fsIdxH p) (fsIdxH p) (fsIdxW a) = 0 := fun p ↦ by
      have hp := hquad (Pi.single p 1)
      simpa [Pi.single_apply] using hp
    have hsum_ij := hquad (Pi.single i 1 + Pi.single j 1)
    by_cases hij : i = j
    · subst hij; rw [hdiag_i i, neg_zero]
    · simp only [Pi.add_apply, add_mul, mul_add] at hsum_ij
      simp_rw [Finset.sum_add_distrib] at hsum_ij
      have hpair : ∀ p q : Fin F.r,
          (∑ x : Fin F.r, ∑ y : Fin F.r,
            (Pi.single p (1 : ℂ) : Fin F.r → ℂ) x * (Pi.single q (1 : ℂ) : Fin F.r → ℂ) y *
              structD h F.basis (fsIdxH y) (fsIdxH x) (fsIdxW a)) =
          structD h F.basis (fsIdxH q) (fsIdxH p) (fsIdxW a) := fun p q ↦ by
        simp [Pi.single_apply, ite_mul, mul_ite]
      rw [hpair i i, hpair j i, hpair i j, hpair j j, hdiag_i i, hdiag_i j, zero_add,
        add_zero] at hsum_ij
      exact eq_neg_of_add_eq_zero_right hsum_ij


end MixedZero

section MixedMatrices

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
variable {h : IsHermitianLieAlgebra J g}

/-- Real linear combination `∑ α, x_α e_α` in `oneZeroSpace h.isComplex`. -/
noncomputable def mixedVec (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    oneZeroSpace h.isComplex :=
  ∑ α : Fin F.q, (x α : ℂ) • F.basis (fsIdxV α)

theorem mixedVec_def (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    mixedVec F x = ∑ α : Fin F.q, (x α : ℂ) • F.basis (fsIdxV α) := by rw [mixedVec]

/-- The real multiplication matrix `L_x = ∑ α, x_α L_α` on `V`. -/
noncomputable def vMatLx (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    Matrix (Fin F.q) (Fin F.q) ℝ :=
  ∑ α : Fin F.q, x α • vMatL F α

@[simp] theorem vMatLx_apply (F : AdmissibleFrame h) (x : Fin F.q → ℝ) (γ β : Fin F.q) :
    vMatLx F x γ β = ∑ α : Fin F.q, x α * vMatL F α γ β := by
  simp [vMatLx, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The `r × r` block `P_x = ∑ α, x_α P_α` with `(P_α)_{ij} = D_{iα}^j`. -/
noncomputable def mixedMatP (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    Matrix (Fin F.r) (Fin F.r) ℂ :=
  Matrix.of fun i j ↦ ∑ α : Fin F.q, (x α : ℂ) * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH j)

@[simp] theorem mixedMatP_apply (F : AdmissibleFrame h) (x : Fin F.q → ℝ) (i j : Fin F.r) :
    mixedMatP F x i j =
      ∑ α : Fin F.q, (x α : ℂ) * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH j) := by
  simp [mixedMatP]

/-- The `r × q` block `F_x = ∑ α, x_α F_α` with `(F_α)_{iγ} = D_{iα}^γ`. -/
noncomputable def mixedMatF (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    Matrix (Fin F.r) (Fin F.q) ℂ :=
  Matrix.of fun i γ ↦ ∑ α : Fin F.q, (x α : ℂ) * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV γ)

@[simp] theorem mixedMatF_apply (F : AdmissibleFrame h) (x : Fin F.q → ℝ)
    (i : Fin F.r) (γ : Fin F.q) :
    mixedMatF F x i γ =
      ∑ α : Fin F.q, (x α : ℂ) * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxV γ) := by
  simp [mixedMatF]

/-- The `r × m` block `Q_x = ∑ α, x_α Q_α` with `(Q_α)_{ia} = D_{iα}^a`. -/
noncomputable def mixedMatQ (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    Matrix (Fin F.r) (Fin F.m) ℂ :=
  Matrix.of fun i a ↦ ∑ α : Fin F.q, (x α : ℂ) * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a)

@[simp] theorem mixedMatQ_apply (F : AdmissibleFrame h) (x : Fin F.q → ℝ)
    (i : Fin F.r) (a : Fin F.m) :
    mixedMatQ F x i a =
      ∑ α : Fin F.q, (x α : ℂ) * structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxW a) := by
  simp [mixedMatQ]

/-- The `q × m` block `Y_x = ∑ α, x_α Y_α` with `(Y_α)_{γa} = D_{γα}^a`. -/
noncomputable def mixedMatY (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    Matrix (Fin F.q) (Fin F.m) ℂ :=
  Matrix.of fun γ a ↦ ∑ α : Fin F.q, (x α : ℂ) * structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxW a)

@[simp] theorem mixedMatY_apply (F : AdmissibleFrame h) (x : Fin F.q → ℝ)
    (γ : Fin F.q) (a : Fin F.m) :
    mixedMatY F x γ a =
      ∑ α : Fin F.q, (x α : ℂ) * structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxW a) := by
  simp [mixedMatY]

/-- The `q × r` transpose matrix `U_x = F_x^T`. -/
noncomputable def mixedMatU (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    Matrix (Fin F.q) (Fin F.r) ℂ :=
  (mixedMatF F x)ᵀ

@[simp] theorem mixedMatU_apply (F : AdmissibleFrame h) (x : Fin F.q → ℝ)
    (γ : Fin F.q) (i : Fin F.r) :
    mixedMatU F x γ i = mixedMatF F x i γ := by
  simp [mixedMatU]

/-- The `q × r` matrix `(K_a)_{αi} = D_{αi}^a` for each `W`-index `a` (Eq. (38)). -/
noncomputable def mixedMatK (F : AdmissibleFrame h) (a : Fin F.m) :
    Matrix (Fin F.q) (Fin F.r) ℂ :=
  Matrix.of fun α i ↦ structD h F.basis (fsIdxV α) (fsIdxH i) (fsIdxW a)

@[simp] theorem mixedMatK_apply (F : AdmissibleFrame h) (a : Fin F.m)
    (α : Fin F.q) (i : Fin F.r) :
    mixedMatK F a α i = structD h F.basis (fsIdxV α) (fsIdxH i) (fsIdxW a) := by
  simp [mixedMatK]

/-- The `r × m` matrix `(Ξ_x)_{ia} = ∑ α, x_α (G K_a)_{αi}` (Eq. (38)). -/
noncomputable def mixedMatXi (F : AdmissibleFrame h) (x : Fin F.q → ℝ) :
    Matrix (Fin F.r) (Fin F.m) ℂ :=
  Matrix.of fun i a ↦ ∑ α : Fin F.q, (x α : ℂ) * (vGram F * mixedMatK F a) α i

@[simp] theorem mixedMatXi_apply (F : AdmissibleFrame h) (x : Fin F.q → ℝ)
    (i : Fin F.r) (a : Fin F.m) :
    mixedMatXi F x i a = ∑ α : Fin F.q, (x α : ℂ) * (vGram F * mixedMatK F a) α i := by
  simp [mixedMatXi]

/-- **Eq. (39)**: Under unimodularity and two-step solvability,
`i (p_α - \overline{p_α}) = tr L_α` where `p_α = ∑ i, D_{iα}^i`. -/
theorem mixed_trace_p_sub_conj [FiniteDimensional ℝ L] [LieAlgebra.IsUnimodular ℝ L]
    (htwo : IsTwoStepSolvable L) (F : AdmissibleFrame h) (α : Fin F.q) :
    let pα := ∑ i : Fin F.r, structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH i)
    Complex.I * (pα - star pα) = ((Matrix.trace (vMatL F α) : ℝ) : ℂ) := by
  intro pα
  have hunim := (isUnimodular_iff_sum_structC_add_structD h F.basis).mp
    (inferInstance : LieAlgebra.IsUnimodular ℝ L) (fsIdxV α)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hunim
  have hH : ∑ i : Fin F.r, (structC h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH i) +
      structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH i)) = pα - star pα := by
    simp_rw [structC_fsIdxH_fsIdxV F htwo, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← star_sum]
    change -star pα + pα = pα - star pα
    ring
  have hV : ∑ γ : Fin F.q, (structC h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV γ) +
      structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV γ)) =
      Complex.I * ((Matrix.trace (vMatL F α) : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [structC_fsIdxV, zero_add, structD_fsIdxV_middle_eq F htwo α γ γ, Matrix.diag_apply,
      vMatL_apply]
  have hW : ∑ a : Fin F.m, (structC h F.basis (fsIdxW a) (fsIdxV α) (fsIdxW a) +
      structD h F.basis (fsIdxW a) (fsIdxV α) (fsIdxW a)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp
  rw [hH, hV, hW, add_zero] at hunim
  have hmul := congrArg (Complex.I * ·) hunim
  rw [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul, mul_zero] at hmul
  exact eq_of_sub_eq_zero hmul

end MixedMatrices

end Papers.arxiv_2610_34820
