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

public import Papers.arxiv_2610_34820.FreibertSwann

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

/-!
# Admissible Frames, Block Metrics, and Two-Step Solvable Structure Relations

Constructs Chen–Zheng admissible `(1,0)` frames adapted to the Freibert–Swann decomposition
`𝔤 = 𝔥 ⊕ (V ⊕ JV) ⊕ W`, derives the block metric matrix `ℋ = diag(I_r, G, I_m)` and its
transpose inverse, establishes all two-step solvable structure-constant relations of Eqs. (20)
and (32)–(34), and develops the commutative associative algebra `(V, ∘)` used in Sections 4–5.

## Main declarations

- `Papers.arxiv_2610_34820.exists_admissibleFrame`, `AdmissibleFrame.r_eq`, `two_mul_r_eq`,
  `r_eq_zero_iff`, `r_pos_iff`, `q_eq`, `q_eq_zero_iff`, `q_pos_iff`, `m_eq`, `two_mul_m_eq`,
  `m_eq_zero_iff`, `m_pos_iff`: existence and dimension characterizations of admissible frames.
- `Papers.arxiv_2610_34820.vGram`, `vGram_posDef`, `vGram_transpose_posDef`,
  `vGram_transpose_inv_posDef`, `metricMat_transpose_inv_eq`: block metric Eq. (31) and inverse.
- `Papers.arxiv_2610_34820.structC_fsIdxV`, `structC_fsIdxW`, `structD_fsIdxW`,
  `structD_fsIdxV_skew`, `structC_fsIdxH_fsIdxH`, `structD_fsIdxH`, `structD_fsIdxV_fsIdxH`,
  `structD_fsIdxV_fsIdxV_fsIdxH`, `structC_fsIdxH_fsIdxV`, `structD_fsIdxV_middle_symm`,
  `structD_fsIdxV_middle_re`: two-step solvable structure relations of Eqs. (20) and (32)–(34).
- `Papers.arxiv_2610_34820.vStructA`, `vMatL`, `vMatL_comm`, `vMul`, `vMul_comm`, `vMul_assoc`,
  `vPow`, `vMul_nilpotent_of_trace_eq_zero`, `exists_vMatL_idempotent_of_not_nilpotent`,
  `exists_vMatL_idempotent_of_sq_eq_top`: the commutative associative algebra `(V, ∘)` and its
  Lemma 2.2 consequences.

## Source correspondence

- Section 4 (`arXiv:2610.34820`, Eq. (20)–(22), Prop. 4.1): `structC_fsIdxV`, `structD_fsIdxH`,
  `structD_fsIdxV_fsIdxV_fsIdxH`, `structC_fsIdxH_fsIdxV`, `structD_fsIdxV_middle_symm`,
  `vStructA`, `vMul`, `vMatL`, `vMatL_comm`.
- Section 5 (`arXiv:2610.34820`, Eqs. (31)–(34), (36)–(37)): `vGram`, `metricMat_transpose_inv_eq`,
  `structC_fsIdxW`, `structD_fsIdxW`, `structD_fsIdxV_skew`, `structD_fsIdxV_fsIdxH`.
-/

public section

open scoped TensorProduct ComplexOrder Matrix

namespace Papers.arxiv_2610_34820

/-- Definitional expansion of the `𝔥^{1,0}` index embedding `fsIdxH`. -/
theorem fsIdxH_def {r q m : ℕ} (i : Fin r) :
    (fsIdxH i : Fin r ⊕ Fin q ⊕ Fin m) = Sum.inl i := rfl

/-- Definitional expansion of the middle `V` index embedding `fsIdxV`. -/
theorem fsIdxV_def {r q m : ℕ} (α : Fin q) :
    (fsIdxV α : Fin r ⊕ Fin q ⊕ Fin m) = Sum.inr (Sum.inl α) := rfl

/-- Definitional expansion of the `W^{1,0}` index embedding `fsIdxW`. -/
theorem fsIdxW_def {r q m : ℕ} (a : Fin m) :
    (fsIdxW a : Fin r ⊕ Fin q ⊕ Fin m) = Sum.inr (Sum.inr a) := rfl

section FrameExistenceAndDimensions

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

private lemma hermitianMetric_sum_left_finset
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J} {κ : Type*}
    (s : Finset κ) (u : κ → oneZeroSpace hJ) (W : oneZeroSpace hJ) :
    hermitianMetric hJ g (∑ i ∈ s, u i) W = ∑ i ∈ s, hermitianMetric hJ g (u i) W := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

private lemma hermitianMetric_sum_right_finset
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J} {κ : Type*}
    (s : Finset κ) (W : oneZeroSpace hJ) (u : κ → oneZeroSpace hJ) :
    hermitianMetric hJ g W (∑ j ∈ s, u j) = ∑ j ∈ s, hermitianMetric hJ g W (u j) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

private lemma hermitianMetric_eq_zero_of_realPart_mem
    (h : IsHermitianLieAlgebra J g) {Z₁ Z₂ : oneZeroSpace h.isComplex}
    {S₁ S₂ : Submodule ℝ L} (hS₂J : ∀ x ∈ S₂, J x ∈ S₂)
    (hz₁ : TauCeti.realPart L (Z₁ : ℂ ⊗[ℝ] L) ∈ S₁)
    (hz₂ : TauCeti.realPart L (Z₂ : ℂ ⊗[ℝ] L) ∈ S₂)
    (horth : ∀ x ∈ S₁, ∀ y ∈ S₂, g x y = 0) :
    hermitianMetric h.isComplex g Z₁ Z₂ = 0 := by
  have h1 : Z₁ = oneZeroVec h.isComplex (TauCeti.realPart L Z₁.1) :=
    (oneZeroVec_realPart h.isComplex Z₁).symm
  have h2 : Z₂ = oneZeroVec h.isComplex (TauCeti.realPart L Z₂.1) :=
    (oneZeroVec_realPart h.isComplex Z₂).symm
  rw [h1, h2, hermitianMetric_oneZeroVec h,
    horth _ hz₁ _ hz₂, horth _ hz₁ _ (hS₂J _ hz₂)]
  simp

private lemma hermitianMetric_fsH_fsV (h : IsHermitianLieAlgebra J g)
    {Z₁ Z₂ : oneZeroSpace h.isComplex}
    (h₁ : TauCeti.realPart L (Z₁ : ℂ ⊗[ℝ] L) ∈ fsH J)
    (h₂ : TauCeti.realPart L (Z₂ : ℂ ⊗[ℝ] L) ∈ fsV J g) :
    hermitianMetric h.isComplex g Z₁ Z₂ = 0 := by
  have h1 : Z₁ = oneZeroVec h.isComplex (TauCeti.realPart L Z₁.1) :=
    (oneZeroVec_realPart h.isComplex Z₁).symm
  have h2 : Z₂ = oneZeroVec h.isComplex (TauCeti.realPart L Z₂.1) :=
    (oneZeroVec_realPart h.isComplex Z₂).symm
  rw [h1, h2, hermitianMetric_oneZeroVec h,
    g_eq_zero_of_mem_fsH_fsV h₁ h₂, g_eq_zero_of_mem_fsH_J_fsV h h₁ h₂]
  simp

private lemma hermitianMetric_fsH_fsW (h : IsHermitianLieAlgebra J g)
    {Z₁ Z₂ : oneZeroSpace h.isComplex}
    (h₁ : TauCeti.realPart L (Z₁ : ℂ ⊗[ℝ] L) ∈ fsH J)
    (h₂ : TauCeti.realPart L (Z₂ : ℂ ⊗[ℝ] L) ∈ fsW J g) :
    hermitianMetric h.isComplex g Z₁ Z₂ = 0 :=
  hermitianMetric_eq_zero_of_realPart_mem h (fsW_J_mem h) h₁ h₂
    fun _ hx _ hy ↦ g_eq_zero_of_mem_fsH_fsW hx hy

private lemma hermitianMetric_halfV_fsW (h : IsHermitianLieAlgebra J g) {v : L}
    (hv : v ∈ fsV J g) {Z₂ : oneZeroSpace h.isComplex}
    (h₂ : TauCeti.realPart L (Z₂ : ℂ ⊗[ℝ] L) ∈ fsW J g) :
    hermitianMetric h.isComplex g (halfOneZeroVec h.isComplex v) Z₂ = 0 := by
  have h2 : Z₂ = oneZeroVec h.isComplex (TauCeti.realPart L Z₂.1) :=
    (oneZeroVec_realPart h.isComplex Z₂).symm
  have hhalf : halfOneZeroVec h.isComplex v = (2⁻¹ : ℝ) • oneZeroVec h.isComplex v := rfl
  rw [hhalf, ← algebraMap_smul ℂ (2⁻¹ : ℝ), hermitianMetric_smul_left, h2,
    hermitianMetric_oneZeroVec h, g_eq_zero_of_mem_fsV_fsW hv h₂,
    g_eq_zero_of_mem_fsV_fsW hv (fsW_J_mem h _ h₂)]
  simp

variable [FiniteDimensional ℝ L]

private lemma exists_orthonormal_oneZeroSub (h : IsHermitianLieAlgebra J g)
    (S : Submodule ℝ L) (hSJ : ∀ x ∈ S, J x ∈ S) :
    let sub := oneZeroSub h.isComplex S hSJ
    ∃ b : Fin (Module.finrank ℂ sub) → sub,
      (Submodule.span ℂ (Set.range fun i ↦ (b i : oneZeroSpace h.isComplex)) = sub) ∧
      (∀ i j, hermitianMetric h.isComplex g (b i : oneZeroSpace h.isComplex) (b j) =
        if i = j then 1 else 0) := by
  classical
  have : FiniteDimensional ℂ (oneZeroSpace h.isComplex) :=
    (inferInstance : FiniteDimensional ℂ (oneZeroSpace h.isComplex).toSubmodule)
  let : NormedAddCommGroup (oneZeroSpace h.isComplex) := (oneZeroCore h).toNormedAddCommGroup
  let : InnerProductSpace ℂ (oneZeroSpace h.isComplex) :=
    InnerProductSpace.ofCore (oneZeroCore h).toCore
  let sub := oneZeroSub h.isComplex S hSJ
  have : FiniteDimensional ℂ sub := FiniteDimensional.finiteDimensional_submodule sub
  let ob : OrthonormalBasis (Fin (Module.finrank ℂ sub)) ℂ sub := stdOrthonormalBasis ℂ sub
  refine ⟨ob, ?_, fun i j ↦ ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro Z ⟨i, rfl⟩; exact (ob i).2
    · intro Z hZ
      have hrepr : Z = ∑ i, (ob.toBasis.repr ⟨Z, hZ⟩ i) • (ob i : oneZeroSpace h.isComplex) := by
        have h0 := congrArg Subtype.val (ob.toBasis.sum_repr ⟨Z, hZ⟩)
        simpa using h0.symm
      rw [hrepr]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have ho := (orthonormal_iff_ite.mp ob.orthonormal) j i
    rw [Submodule.coe_inner] at ho
    change hermitianMetric h.isComplex g (ob i : oneZeroSpace h.isComplex) (ob j) =
      if j = i then 1 else 0 at ho
    by_cases hij : i = j
    · subst hij; simpa using ho
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte] at ho ⊢
      exact ho

/-- Every finite-dimensional Hermitian Lie algebra `(L, J, g)` admits an admissible `(1,0)` frame
adapted to the Freibert–Swann decomposition `L = 𝔥 ⊕ (V ⊕ JV) ⊕ W`. -/
theorem exists_admissibleFrame (h : IsHermitianLieAlgebra J g) :
    Nonempty (AdmissibleFrame h) := by
  classical
  let SH := oneZeroSub h.isComplex (fsH J) (fsH_J_mem h.isComplex)
  let SW := oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)
  let r : ℕ := Module.finrank ℂ SH
  let q : ℕ := Module.finrank ℝ (fsV J g)
  let m : ℕ := Module.finrank ℂ SW
  obtain ⟨bH, hbH_span, hbH_unit⟩ := exists_orthonormal_oneZeroSub h (fsH J) (fsH_J_mem h.isComplex)
  let vBasis : Module.Basis (Fin q) ℝ (fsV J g) := Module.finBasis ℝ (fsV J g)
  obtain ⟨bW, hbW_span, hbW_unit⟩ := exists_orthonormal_oneZeroSub h (fsW J g) (fsW_J_mem h)
  let vecs : Fin r ⊕ Fin q ⊕ Fin m → oneZeroSpace h.isComplex := Sum.elim
    (fun i ↦ (bH i).1)
    (Sum.elim (fun α ↦ halfOneZeroVec h.isComplex (vBasis α).1) (fun a ↦ (bW a).1))
  have hvecs_li : LinearIndependent ℂ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hc_sum : (∑ i : Fin r, c (fsIdxH i) • (bH i).1) +
        (∑ α : Fin q, c (fsIdxV α) • halfOneZeroVec h.isComplex (vBasis α).1) +
        (∑ a : Fin m, c (fsIdxW a) • (bW a).1) = 0 := by
      simpa [vecs, Fintype.sum_sum_type, fsIdxH_def, fsIdxV_def, fsIdxW_def, add_assoc] using hc
    have hcW : ∀ a : Fin m, c (fsIdxW a) = 0 := fun a ↦ by
      have hm := congrArg (fun Z ↦ hermitianMetric h.isComplex g Z (bW a).1) hc_sum
      rw [hermitianMetric_add_left, hermitianMetric_add_left, hermitianMetric_sum_left_finset,
        hermitianMetric_sum_left_finset, hermitianMetric_sum_left_finset] at hm
      have h1 : ∀ i : Fin r, hermitianMetric h.isComplex g (c (fsIdxH i) • (bH i).1)
          (bW a).1 = 0 := fun i ↦ by
        rw [hermitianMetric_smul_left, hermitianMetric_fsH_fsW h (mem_oneZeroSub_iff.mp (bH i).2)
          (mem_oneZeroSub_iff.mp (bW a).2), mul_zero]
      have h2 : ∀ α : Fin q, hermitianMetric h.isComplex g
          (c (fsIdxV α) • halfOneZeroVec h.isComplex (vBasis α).1) (bW a).1 = 0 := fun α ↦ by
        rw [hermitianMetric_smul_left, hermitianMetric_halfV_fsW h (vBasis α).2
          (mem_oneZeroSub_iff.mp (bW a).2), mul_zero]
      have h3 : ∀ b : Fin m, hermitianMetric h.isComplex g (c (fsIdxW b) • (bW b).1)
          (bW a).1 = if b = a then c (fsIdxW a) else 0 := fun b ↦ by
        rw [hermitianMetric_smul_left, hbW_unit b a]
        split_ifs with hb <;> simp [hb]
      simp only [h1, h2, h3, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hermitianMetric_zero_left] at hm
      exact hm
    have hcH : ∀ i : Fin r, c (fsIdxH i) = 0 := fun i ↦ by
      have hm := congrArg (fun Z ↦ hermitianMetric h.isComplex g Z (bH i).1) hc_sum
      rw [hermitianMetric_add_left, hermitianMetric_add_left, hermitianMetric_sum_left_finset,
        hermitianMetric_sum_left_finset, hermitianMetric_sum_left_finset] at hm
      have h1 : ∀ j : Fin r, hermitianMetric h.isComplex g (c (fsIdxH j) • (bH j).1)
          (bH i).1 = if j = i then c (fsIdxH i) else 0 := fun j ↦ by
        rw [hermitianMetric_smul_left, hbH_unit j i]
        split_ifs with hj <;> simp [hj]
      have h2 : ∀ α : Fin q, hermitianMetric h.isComplex g
          (c (fsIdxV α) • halfOneZeroVec h.isComplex (vBasis α).1) (bH i).1 = 0 := fun α ↦ by
        rw [hermitianMetric_smul_left]
        have hhalf : halfOneZeroVec h.isComplex (vBasis α).1 =
            (2⁻¹ : ℝ) • oneZeroVec h.isComplex (vBasis α).1 := rfl
        rw [hhalf, ← algebraMap_smul ℂ (2⁻¹ : ℝ), hermitianMetric_smul_left,
          hermitianMetric_conj_symm h.isSymm,
          hermitianMetric_fsH_fsV h (mem_oneZeroSub_iff.mp (bH i).2)
            (by rw [realPart_oneZeroVec]; exact (vBasis α).2),
          star_zero, mul_zero, mul_zero]
      have h3 : ∀ a : Fin m, hermitianMetric h.isComplex g (c (fsIdxW a) • (bW a).1)
          (bH i).1 = 0 := fun a ↦ by rw [hcW a, zero_smul, hermitianMetric_zero_left]
      simp only [h1, h2, h3, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hermitianMetric_zero_left] at hm
      exact hm
    have hcV_sum : ∑ α : Fin q, c (fsIdxV α) • halfOneZeroVec h.isComplex (vBasis α).1 = 0 := by
      rw [← hc_sum]
      have h0H : ∑ i : Fin r, c (fsIdxH i) • (bH i).1 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hcH i, zero_smul]
      have h0W : ∑ a : Fin m, c (fsIdxW a) • (bW a).1 = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [hcW a, zero_smul]
      rw [h0H, h0W, zero_add, add_zero]
    have hre : (∑ α : Fin q, (2⁻¹ * (c (fsIdxV α)).re) • (vBasis α).1) +
        (∑ α : Fin q, (2⁻¹ * (c (fsIdxV α)).im) • J (vBasis α).1) = 0 := by
      have hr := congrArg (fun Z : oneZeroSpace h.isComplex ↦
        TauCeti.realPart L (Z : ℂ ⊗[ℝ] L)) hcV_sum
      rw [coe_sum_oneZero, map_sum, Submodule.coe_zero, map_zero] at hr
      have hterm : ∀ α : Fin q, TauCeti.realPart L
          ((c (fsIdxV α) • halfOneZeroVec h.isComplex (vBasis α).1 : oneZeroSpace h.isComplex) :
            ℂ ⊗[ℝ] L) =
          (2⁻¹ * (c (fsIdxV α)).re) • (vBasis α).1 +
            (2⁻¹ * (c (fsIdxV α)).im) • J (vBasis α).1 := fun α ↦ by
        rw [SetLike.val_smul, coe_halfOneZeroVec, smul_smul, smul_sub,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
          mul_one, map_sub, TauCeti.realPart_tmul, TauCeti.realPart_tmul]
        have hre1 : (c (fsIdxV α) * (2⁻¹ : ℂ)).re = 2⁻¹ * (c (fsIdxV α)).re := by
          simp [Complex.mul_re]; ring
        have hre2 : (c (fsIdxV α) * (2⁻¹ : ℂ) * Complex.I).re =
            -(2⁻¹ * (c (fsIdxV α)).im) := by
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [hre1, hre2, neg_smul, sub_neg_eq_add]
      simpa only [hterm, Finset.sum_add_distrib] using hr
    have hv1 : ∑ α : Fin q, (2⁻¹ * (c (fsIdxV α)).re) • (vBasis α).1 = 0 := by
      refine Submodule.disjoint_def.mp (disjoint_fsV_map_J h) _
        (Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (vBasis α).2) ?_
      rw [eq_neg_of_add_eq_zero_left hre]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _ ⟨(vBasis α).1, (vBasis α).2, rfl⟩)
    have hv2 : ∑ α : Fin q, (2⁻¹ * (c (fsIdxV α)).im) • J (vBasis α).1 = 0 := by
      rwa [hv1, zero_add] at hre
    have hre0 : ∀ α : Fin q, (c (fsIdxV α)).re = 0 := fun α ↦ by
      have hv1' : ∑ β : Fin q, (2⁻¹ * (c (fsIdxV β)).re) • vBasis β = 0 :=
        Subtype.ext (by simpa [Submodule.coe_sum, SetLike.val_smul] using hv1)
      have hcoord := congrArg (vBasis.coord α) hv1'
      simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, map_zero] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_left (by norm_num)
    have him0 : ∀ α : Fin q, (c (fsIdxV α)).im = 0 := fun α ↦ by
      have hJsum : J (∑ β : Fin q, (2⁻¹ * (c (fsIdxV β)).im) • (vBasis β).1) = 0 := by
        simpa [map_sum, map_smul] using hv2
      have hJ0 : ∑ β : Fin q, (2⁻¹ * (c (fsIdxV β)).im) • (vBasis β).1 = 0 := by
        have hJJ := congrArg J hJsum
        simpa [h.J_apply_J] using hJJ
      have hv2' : ∑ β : Fin q, (2⁻¹ * (c (fsIdxV β)).im) • vBasis β = 0 :=
        Subtype.ext (by simpa [Submodule.coe_sum, SetLike.val_smul] using hJ0)
      have hcoord := congrArg (vBasis.coord α) hv2'
      simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, map_zero] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_left (by norm_num)
    rcases p with i | (α | a)
    · exact hcH i
    · exact Complex.ext (hre0 α) (him0 α)
    · exact hcW a
  have hcard : Module.finrank ℂ (oneZeroSpace h.isComplex) =
      Fintype.card (Fin r ⊕ Fin q ⊕ Fin m) := by
    have hr2 : 2 * r = Module.finrank ℝ (fsH J) :=
      two_mul_finrank_oneZeroSub h.isComplex (fsH J) (fsH_J_mem h.isComplex)
    have hm2 : 2 * m = Module.finrank ℝ (fsW J g) :=
      two_mul_finrank_oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)
    have hdim : Module.finrank ℝ L =
        Module.finrank ℝ (fsH J) + 2 * q + Module.finrank ℝ (fsW J g) :=
      finrank_fs_decomp h
    have h10 := finrank_oneZeroSpace h.isComplex
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have : FiniteDimensional ℂ (oneZeroSpace h.isComplex) :=
    (inferInstance : FiniteDimensional ℂ (oneZeroSpace h.isComplex).toSubmodule)
  have hspan_top : Submodule.span ℂ (Set.range vecs) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hvecs_li).trans hcard.symm)
  let basis := Module.Basis.mk hvecs_li (le_of_eq hspan_top.symm)
  have hbasis_apply : ∀ p, basis p = vecs p := fun p ↦ Module.Basis.mk_apply hvecs_li _ p
  refine ⟨{
    r := r
    q := q
    m := m
    basis := basis
    vBasis := vBasis
    h_mem := fun i ↦ by
      simpa [hbasis_apply, vecs, fsIdxH_def] using mem_oneZeroSub_iff.mp (bH i).2
    h_span := by
      have heq : (Set.range fun i : Fin r ↦ basis (fsIdxH i)) =
          (Set.range fun i : Fin r ↦ (bH i : oneZeroSpace h.isComplex)) := by
        ext Z; simp [hbasis_apply, vecs, fsIdxH_def]
      rw [heq, hbH_span]
    h_unitary := fun i j ↦ by
      rw [hbasis_apply, hbasis_apply, fsIdxH_def, fsIdxH_def]; dsimp only [vecs, Sum.elim_inl]
      exact hbH_unit i j
    v_eq := fun α ↦ by simp [hbasis_apply, vecs, fsIdxV_def]
    w_mem := fun a ↦ by
      simpa [hbasis_apply, vecs, fsIdxW_def] using mem_oneZeroSub_iff.mp (bW a).2
    w_span := by
      have heq : (Set.range fun a : Fin m ↦ basis (fsIdxW a)) =
          (Set.range fun a : Fin m ↦ (bW a : oneZeroSpace h.isComplex)) := by
        ext Z; simp [hbasis_apply, vecs, fsIdxW_def]
      rw [heq, hbW_span]
    w_unitary := fun a b ↦ by
      rw [hbasis_apply, hbasis_apply, fsIdxW_def, fsIdxW_def]; dsimp only [vecs, Sum.elim_inr]
      exact hbW_unit a b
  }⟩

namespace AdmissibleFrame

variable {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)

omit [FiniteDimensional ℝ L] in
theorem r_eq : F.r = Module.finrank ℂ (oneZeroSub h.isComplex (fsH J) (fsH_J_mem h.isComplex)) := by
  let SH := oneZeroSub h.isComplex (fsH J) (fsH_J_mem h.isComplex)
  have hli : LinearIndependent ℂ (fun i : Fin F.r ↦ (⟨F.basis (fsIdxH i),
      mem_oneZeroSub_iff.mpr (F.h_mem i)⟩ : SH)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ j : Fin F.r, c j • F.basis (fsIdxH j) = 0 := by
      simpa [map_sum, map_smul] using congrArg SH.subtype hc
    have hli0 := F.basis.linearIndependent.comp fsIdxH Sum.inl_injective
    exact Fintype.linearIndependent_iff.mp hli0 c hc' i
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin F.r ↦
      (⟨F.basis (fsIdxH i), mem_oneZeroSub_iff.mpr (F.h_mem i)⟩ : SH)) := by
    intro Z _
    have hmem : ∀ u : oneZeroSpace h.isComplex,
        u ∈ Submodule.span ℂ (Set.range fun i : Fin F.r ↦ F.basis (fsIdxH i)) →
        ∀ hu : u ∈ SH, (⟨u, hu⟩ : SH) ∈ Submodule.span ℂ (Set.range fun i : Fin F.r ↦
          (⟨F.basis (fsIdxH i), mem_oneZeroSub_iff.mpr (F.h_mem i)⟩ : SH)) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx => rcases hx with ⟨i, rfl⟩; intro _; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => intro _; exact Submodule.zero_mem _
      | add x y hx_s hy_s hx hy =>
        intro _
        have hx' : x ∈ SH := by dsimp only [SH]; rw [← F.h_span]; exact hx_s
        have hy' : y ∈ SH := by dsimp only [SH]; rw [← F.h_span]; exact hy_s
        exact Submodule.add_mem _ (hx hx') (hy hy')
      | smul c x hx_s hx =>
        intro _
        have hx' : x ∈ SH := by dsimp only [SH]; rw [← F.h_span]; exact hx_s
        exact Submodule.smul_mem _ c (hx hx')
    exact hmem Z.1 (by rw [F.h_span]; exact Z.2) Z.2
  let b : Module.Basis (Fin F.r) ℂ SH := Module.Basis.mk hli hsp
  exact (Module.finrank_eq_card_basis b).trans (Fintype.card_fin F.r) |>.symm

theorem two_mul_r_eq : 2 * F.r = Module.finrank ℝ (fsH J) := by
  rw [F.r_eq, two_mul_finrank_oneZeroSub]

theorem r_eq_zero_iff : F.r = 0 ↔ fsH J = ⊥ := by
  have hr := F.two_mul_r_eq
  rw [← Submodule.finrank_eq_zero (R := ℝ) (M := L)]
  omega

theorem r_pos_iff : 0 < F.r ↔ fsH J ≠ ⊥ := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, F.r_eq_zero_iff]

omit [FiniteDimensional ℝ L] in
theorem q_eq : F.q = Module.finrank ℝ (fsV J g) :=
  ((Module.finrank_eq_card_basis F.vBasis).trans (Fintype.card_fin F.q)).symm

theorem q_eq_zero_iff : F.q = 0 ↔ fsV J g = ⊥ := by
  rw [F.q_eq, Submodule.finrank_eq_zero]

theorem q_pos_iff : 0 < F.q ↔ fsV J g ≠ ⊥ := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, F.q_eq_zero_iff]

omit [FiniteDimensional ℝ L] in
theorem m_eq : F.m = Module.finrank ℂ (oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)) := by
  let SW := oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)
  have hli : LinearIndependent ℂ (fun a : Fin F.m ↦ (⟨F.basis (fsIdxW a),
      mem_oneZeroSub_iff.mpr (F.w_mem a)⟩ : SW)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hc' : ∑ b : Fin F.m, c b • F.basis (fsIdxW b) = 0 := by
      simpa [map_sum, map_smul] using congrArg SW.subtype hc
    have hinj : Function.Injective (fsIdxW (r := F.r) (q := F.q) (m := F.m)) :=
      Sum.inr_injective.comp Sum.inr_injective
    have hli0 := F.basis.linearIndependent.comp fsIdxW hinj
    exact Fintype.linearIndependent_iff.mp hli0 c hc' a
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun a : Fin F.m ↦
      (⟨F.basis (fsIdxW a), mem_oneZeroSub_iff.mpr (F.w_mem a)⟩ : SW)) := by
    intro Z _
    have hmem : ∀ u : oneZeroSpace h.isComplex,
        u ∈ Submodule.span ℂ (Set.range fun a : Fin F.m ↦ F.basis (fsIdxW a)) →
        ∀ hu : u ∈ SW, (⟨u, hu⟩ : SW) ∈ Submodule.span ℂ (Set.range fun a : Fin F.m ↦
          (⟨F.basis (fsIdxW a), mem_oneZeroSub_iff.mpr (F.w_mem a)⟩ : SW)) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx => rcases hx with ⟨a, rfl⟩; intro _; exact Submodule.subset_span ⟨a, rfl⟩
      | zero => intro _; exact Submodule.zero_mem _
      | add x y hx_s hy_s hx hy =>
        intro _
        have hx' : x ∈ SW := by dsimp only [SW]; rw [← F.w_span]; exact hx_s
        have hy' : y ∈ SW := by dsimp only [SW]; rw [← F.w_span]; exact hy_s
        exact Submodule.add_mem _ (hx hx') (hy hy')
      | smul c x hx_s hx =>
        intro _
        have hx' : x ∈ SW := by dsimp only [SW]; rw [← F.w_span]; exact hx_s
        exact Submodule.smul_mem _ c (hx hx')
    exact hmem Z.1 (by rw [F.w_span]; exact Z.2) Z.2
  let b : Module.Basis (Fin F.m) ℂ SW := Module.Basis.mk hli hsp
  exact (Module.finrank_eq_card_basis b).trans (Fintype.card_fin F.m) |>.symm

theorem two_mul_m_eq : 2 * F.m = Module.finrank ℝ (fsW J g) := by
  rw [F.m_eq, two_mul_finrank_oneZeroSub]

theorem m_eq_zero_iff : F.m = 0 ↔ fsW J g = ⊥ := by
  have hm := F.two_mul_m_eq
  rw [← Submodule.finrank_eq_zero (R := ℝ) (M := L)]
  omega

theorem m_pos_iff : 0 < F.m ↔ fsW J g ≠ ⊥ := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, F.m_eq_zero_iff]

end AdmissibleFrame

end FrameExistenceAndDimensions

section BlockMetricMatrix

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
variable {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)

/-- The `q × q` Hermitian metric matrix `G_{αβ} = h(e_α, e_β)` on the middle block `V`. -/
noncomputable def vGram : Matrix (Fin F.q) (Fin F.q) ℂ :=
  Matrix.of fun α β ↦ hermitianMetric h.isComplex g (F.basis (fsIdxV α)) (F.basis (fsIdxV β))

@[simp] theorem vGram_apply (α β : Fin F.q) :
    vGram F α β = hermitianMetric h.isComplex g (F.basis (fsIdxV α)) (F.basis (fsIdxV β)) := by
  rw [vGram, Matrix.of_apply]

theorem vGram_isHermitian : (vGram F).IsHermitian := by
  ext α β
  rw [Matrix.conjTranspose_apply, vGram_apply, vGram_apply, ← hermitianMetric_conj_symm h.isSymm]

@[simp] theorem vGram_conjTranspose : (vGram F)ᴴ = vGram F := vGram_isHermitian F

theorem vGram_posDef : (vGram F).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (vGram_isHermitian F) fun x hx ↦ ?_
  let Z : oneZeroSpace h.isComplex := ∑ α : Fin F.q, star (x α) • F.basis (fsIdxV α)
  have hZ : Z ≠ 0 := fun h0 ↦ hx (funext fun α ↦ by
    have hi : F.basis.coord (fsIdxV α) Z = 0 := by simp [h0]
    simp only [Z, map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hi
    have hi' : star (x α) = 0 := by
      simpa [fsIdxV_def, Sum.inr.injEq, Sum.inl.injEq] using hi
    exact star_eq_zero.mp hi')
  have hdot : star x ⬝ᵥ (vGram F *ᵥ x) = hermitianMetric h.isComplex g Z Z := by
    change (∑ α : Fin F.q, star (x α) * ∑ β : Fin F.q, vGram F α β * x β) =
      hermitianMetric h.isComplex g (∑ α : Fin F.q, star (x α) • F.basis (fsIdxV α))
        (∑ β : Fin F.q, star (x β) • F.basis (fsIdxV β))
    rw [hermitianMetric_sum_left_finset]
    simp_rw [hermitianMetric_sum_right_finset, hermitianMetric_smul_left,
      hermitianMetric_smul_right, star_star, vGram_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hdot, ← coe_normSqOneZero_eq_hermitianMetric h.isSymm Z, Complex.zero_lt_real]
  exact normSqOneZero_pos_of_ne_zero h hZ

theorem vGram_transpose_posDef : (vGram F)ᵀ.PosDef := (vGram_posDef F).transpose
theorem vGram_transpose_isUnit : IsUnit (vGram F)ᵀ := (vGram_transpose_posDef F).isUnit
theorem vGram_transpose_det_isUnit : IsUnit (vGram F)ᵀ.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (vGram_transpose_isUnit F)
theorem vGram_transpose_inv_posDef : ((vGram F)ᵀ⁻¹).PosDef := (vGram_transpose_posDef F).inv

theorem vGram_real_pos (v : Fin F.q → ℝ) (hv : v ≠ 0) :
    0 < ((fun α ↦ (v α : ℂ)) ⬝ᵥ (vGram F *ᵥ fun α ↦ (v α : ℂ))).re := by
  let vc : Fin F.q → ℂ := fun α ↦ (v α : ℂ)
  have hvc : vc ≠ 0 := fun h0 ↦ hv (funext fun α ↦ by
    have := congrFun h0 α; exact Complex.ofReal_eq_zero.mp this)
  have hstar : star vc = vc := funext fun α ↦ Complex.conj_ofReal _
  have hpos := (vGram_posDef F).dotProduct_mulVec_pos hvc
  rw [hstar] at hpos
  simpa using (Complex.lt_def.mp hpos).1

theorem vGram_real_eq_zero_iff (v : Fin F.q → ℝ) :
    ((fun α ↦ (v α : ℂ)) ⬝ᵥ (vGram F *ᵥ fun α ↦ (v α : ℂ))) = 0 ↔ v = 0 := by
  refine ⟨fun hz ↦ by_contra fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hpos := vGram_real_pos F v hv
  rw [hz, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem metricMat_fsIdxH_fsIdxH (i j : Fin F.r) :
    metricMat h F.basis (fsIdxH i) (fsIdxH j) = if i = j then 1 else 0 := by
  rw [metricMat_apply]; exact F.h_unitary i j

theorem metricMat_fsIdxH_fsIdxV (i : Fin F.r) (α : Fin F.q) :
    metricMat h F.basis (fsIdxH i) (fsIdxV α) = 0 := by
  rw [metricMat_apply, F.v_eq α]
  have hhalf : halfOneZeroVec h.isComplex (F.vBasis α).1 =
      (2⁻¹ : ℝ) • oneZeroVec h.isComplex (F.vBasis α).1 := rfl
  rw [hhalf, ← algebraMap_smul ℂ (2⁻¹ : ℝ), hermitianMetric_smul_right,
    hermitianMetric_fsH_fsV h (F.h_mem i) (by rw [realPart_oneZeroVec]; exact (F.vBasis α).2),
    mul_zero]

theorem metricMat_fsIdxH_fsIdxW (i : Fin F.r) (a : Fin F.m) :
    metricMat h F.basis (fsIdxH i) (fsIdxW a) = 0 := by
  rw [metricMat_apply]; exact hermitianMetric_fsH_fsW h (F.h_mem i) (F.w_mem a)

theorem metricMat_fsIdxV_fsIdxH (α : Fin F.q) (i : Fin F.r) :
    metricMat h F.basis (fsIdxV α) (fsIdxH i) = 0 := by
  rw [metricMat_apply, hermitianMetric_conj_symm h.isSymm, ← metricMat_apply h,
    metricMat_fsIdxH_fsIdxV F, star_zero]

theorem metricMat_fsIdxV_fsIdxV (α β : Fin F.q) :
    metricMat h F.basis (fsIdxV α) (fsIdxV β) = vGram F α β := by
  rw [metricMat_apply, vGram_apply]

theorem metricMat_fsIdxV_fsIdxW (α : Fin F.q) (a : Fin F.m) :
    metricMat h F.basis (fsIdxV α) (fsIdxW a) = 0 := by
  rw [metricMat_apply, F.v_eq α]
  exact hermitianMetric_halfV_fsW h (F.vBasis α).2 (F.w_mem a)

theorem metricMat_fsIdxW_fsIdxH (a : Fin F.m) (i : Fin F.r) :
    metricMat h F.basis (fsIdxW a) (fsIdxH i) = 0 := by
  rw [metricMat_apply, hermitianMetric_conj_symm h.isSymm, ← metricMat_apply h,
    metricMat_fsIdxH_fsIdxW F, star_zero]

theorem metricMat_fsIdxW_fsIdxV (a : Fin F.m) (α : Fin F.q) :
    metricMat h F.basis (fsIdxW a) (fsIdxV α) = 0 := by
  rw [metricMat_apply, hermitianMetric_conj_symm h.isSymm, ← metricMat_apply h,
    metricMat_fsIdxV_fsIdxW F, star_zero]

theorem metricMat_fsIdxW_fsIdxW (a b : Fin F.m) :
    metricMat h F.basis (fsIdxW a) (fsIdxW b) = if a = b then 1 else 0 := by
  rw [metricMat_apply]; exact F.w_unitary a b

/-- Explicit block-diagonal matrix `diag(I_r, G^{-T}, I_m)` representing `(ℋ^T)^{-1}`. -/
noncomputable def invMetricTranspose :
    Matrix (Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (Fin F.r ⊕ Fin F.q ⊕ Fin F.m) ℂ :=
  Matrix.of fun p q ↦ match p, q with
    | Sum.inl i, Sum.inl j => if i = j then 1 else 0
    | Sum.inr (Sum.inl α), Sum.inr (Sum.inl β) => ((vGram F)ᵀ)⁻¹ α β
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => if a = b then 1 else 0
    | _, _ => 0

theorem metricMat_transpose_inv_eq :
    ((metricMat h F.basis)ᵀ)⁻¹ = invMetricTranspose F := by
  apply Matrix.inv_eq_left_inv
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hi : ∀ i j : Fin F.r, (∑ s : Fin F.r, (if i = s then (1 : ℂ) else 0) *
      (if j = s then 1 else 0)) = if i = j then 1 else 0 := fun i j ↦ by
    simp [Finset.sum_ite_eq]
  have ha : ∀ a b : Fin F.m, (∑ s : Fin F.m, (if a = s then (1 : ℂ) else 0) *
      (if b = s then 1 else 0)) = if a = b then 1 else 0 := fun a b ↦ by
    simp [Finset.sum_ite_eq]
  have hG : ((vGram F)ᵀ)⁻¹ * (vGram F)ᵀ = 1 :=
    Matrix.nonsing_inv_mul _ (vGram_transpose_det_isUnit F)
  rcases p with i | (α | a) <;> rcases q with j | (β | b) <;>
    simp only [invMetricTranspose, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply,
      metricMat_fsIdxH_fsIdxH F, metricMat_fsIdxH_fsIdxV F, metricMat_fsIdxH_fsIdxW F,
      metricMat_fsIdxV_fsIdxH F, metricMat_fsIdxV_fsIdxV F, metricMat_fsIdxV_fsIdxW F,
      metricMat_fsIdxW_fsIdxH F, metricMat_fsIdxW_fsIdxV F, metricMat_fsIdxW_fsIdxW F,
      Sum.inl.injEq, Sum.inr.injEq, zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
  · exact hi i j
  · simp
  · simp
  · simp
  · have hαβ := Matrix.ext_iff.mpr hG α β
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hαβ
  · simp
  · simp
  · simp
  · exact ha a b

@[simp] theorem metricMat_transpose_inv_fsIdxH_fsIdxH (i j : Fin F.r) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) (fsIdxH j) = if i = j then 1 else 0 := by
  rw [metricMat_transpose_inv_eq]; simp [invMetricTranspose]

@[simp] theorem metricMat_transpose_inv_fsIdxH_fsIdxV (i : Fin F.r) (α : Fin F.q) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) (fsIdxV α) = 0 := by
  rw [metricMat_transpose_inv_eq]; simp [invMetricTranspose]

@[simp] theorem metricMat_transpose_inv_fsIdxH_fsIdxW (i : Fin F.r) (a : Fin F.m) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxH i) (fsIdxW a) = 0 := by
  rw [metricMat_transpose_inv_eq]; simp [invMetricTranspose]

@[simp] theorem metricMat_transpose_inv_fsIdxV_fsIdxH (α : Fin F.q) (i : Fin F.r) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxV α) (fsIdxH i) = 0 := by
  rw [metricMat_transpose_inv_eq]; simp [invMetricTranspose]

@[simp] theorem metricMat_transpose_inv_fsIdxV_fsIdxV (α β : Fin F.q) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxV α) (fsIdxV β) = ((vGram F)ᵀ)⁻¹ α β := by
  rw [metricMat_transpose_inv_eq]; simp [invMetricTranspose]

@[simp] theorem metricMat_transpose_inv_fsIdxV_fsIdxW (α : Fin F.q) (a : Fin F.m) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxV α) (fsIdxW a) = 0 := by
  rw [metricMat_transpose_inv_eq]; simp [invMetricTranspose]

@[simp] theorem metricMat_transpose_inv_fsIdxW_fsIdxH (a : Fin F.m) (i : Fin F.r) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxW a) (fsIdxH i) = 0 := by
  rw [metricMat_transpose_inv_eq]; simp [invMetricTranspose]

@[simp] theorem metricMat_transpose_inv_fsIdxW_fsIdxV (a : Fin F.m) (α : Fin F.q) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxW a) (fsIdxV α) = 0 := by
  rw [metricMat_transpose_inv_eq]; simp [invMetricTranspose]

@[simp] theorem metricMat_transpose_inv_fsIdxW_fsIdxW (a b : Fin F.m) :
    ((metricMat h F.basis)ᵀ)⁻¹ (fsIdxW a) (fsIdxW b) = if a = b then 1 else 0 := by
  rw [metricMat_transpose_inv_eq]; simp [invMetricTranspose]

end BlockMetricMatrix

section TwoStepStructureRelations

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
variable {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)

private lemma repr_eq_zero_of_mem_oneZeroSub_fsH
    {Z : oneZeroSpace h.isComplex}
    (hZ : Z ∈ oneZeroSub h.isComplex (fsH J) (fsH_J_mem h.isComplex)) :
    (∀ α : Fin F.q, F.basis.repr Z (fsIdxV α) = 0) ∧
      (∀ a : Fin F.m, F.basis.repr Z (fsIdxW a) = 0) := by
  have hspan : Z ∈ Submodule.span ℂ (Set.range fun i : Fin F.r ↦ F.basis (fsIdxH i)) := by
    rw [F.h_span]; exact hZ
  clear hZ
  induction hspan using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨i, rfl⟩
    refine ⟨fun α ↦ ?_, fun a ↦ ?_⟩ <;> simp [F.basis.repr_self, fsIdxH_def, fsIdxV_def, fsIdxW_def]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, Finsupp.add_apply]
    exact ⟨fun α ↦ by rw [hx.1, hy.1, add_zero], fun a ↦ by rw [hx.2, hy.2, add_zero]⟩
  | smul c x _ hx =>
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact ⟨fun α ↦ by rw [hx.1, mul_zero], fun a ↦ by rw [hx.2, mul_zero]⟩

private lemma repr_oneZeroVec_fsH_eq_zero {x : L} (hx : x ∈ fsH J) :
    (∀ α : Fin F.q, F.basis.repr (oneZeroVec h.isComplex x) (fsIdxV α) = 0) ∧
      (∀ a : Fin F.m, F.basis.repr (oneZeroVec h.isComplex x) (fsIdxW a) = 0) :=
  repr_eq_zero_of_mem_oneZeroSub_fsH F (oneZeroVec_mem_oneZeroSub_iff.mpr hx)

variable [FiniteDimensional ℝ L]

private lemma repr_complexSub_fsDeriv_fsIdxW
    {u : ℂ ⊗[ℝ] L} (hu : u ∈ complexSub (fsDeriv L)) (a : Fin F.m) :
    F.basis.repr (projOneZero h.isComplex u) (fsIdxW a) = 0 := by
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨x, hxD, rfl⟩
    have hxHV : x ∈ fsH J ⊔ fsV J g := by rw [← fsDeriv_eq_fsH_sup_fsV h]; exact hxD
    rcases Submodule.mem_sup.mp hxHV with ⟨xH, hxH, xV, hxV, rfl⟩
    dsimp only
    rw [TensorProduct.tmul_add, map_add, map_add, Finsupp.add_apply,
      projOneZero_one_tmul, projOneZero_one_tmul]
    have hH0 : F.basis.repr (halfOneZeroVec h.isComplex xH) (fsIdxW a) = 0 :=
      (repr_eq_zero_of_mem_oneZeroSub_fsH F (halfOneZeroVec_mem_oneZeroSub_iff.mpr hxH)).2 a
    have hV_repr : ∃ c : Fin F.q → ℝ, ⟨xV, hxV⟩ = ∑ α : Fin F.q, c α • F.vBasis α :=
      ⟨fun α ↦ F.vBasis.repr ⟨xV, hxV⟩ α, (F.vBasis.sum_repr ⟨xV, hxV⟩).symm⟩
    obtain ⟨c, hc⟩ := hV_repr
    have hxV_eq : xV = ∑ α : Fin F.q, c α • (F.vBasis α).1 := by
      have h0 := congrArg Subtype.val hc
      simpa using h0
    have hV0 : F.basis.repr (halfOneZeroVec h.isComplex xV) (fsIdxW a) = 0 := by
      rw [hxV_eq, map_sum, map_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [map_smul, ← algebraMap_smul ℂ, map_smul, ← F.v_eq α, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply]
      simp [fsIdxV_def, fsIdxW_def]
    rw [hH0, hV0, add_zero]
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]

omit [FiniteDimensional ℝ L] in
@[simp] theorem structC_fsIdxV (p q : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (α : Fin F.q) :
    structC h F.basis p q (fsIdxV α) = 0 := by
  rw [structC_def]
  exact (repr_eq_zero_of_mem_oneZeroSub_fsH F (mem_oneZeroSub_fsH_of_mem_complexSub_fsDeriv
    (bracket_mem_complexSub_fsDeriv _ _))).1 α

omit [FiniteDimensional ℝ L] in
@[simp] theorem structC_fsIdxW (p q : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (a : Fin F.m) :
    structC h F.basis p q (fsIdxW a) = 0 := by
  rw [structC_def]
  exact (repr_eq_zero_of_mem_oneZeroSub_fsH F (mem_oneZeroSub_fsH_of_mem_complexSub_fsDeriv
    (bracket_mem_complexSub_fsDeriv _ _))).2 a

@[simp] theorem structD_fsIdxW (a : Fin F.m) (p q : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    structD h F.basis (fsIdxW a) p q = 0 := by
  rw [structD_def, repr_complexSub_fsDeriv_fsIdxW F (bracket_mem_complexSub_fsDeriv _ _) a,
    star_zero]

private lemma bracket_conj_fsIdxV_eq
    {u : ℂ ⊗[ℝ] L} (hu : u ∈ complexSub (fsDeriv L)) (α : Fin F.q) :
    F.basis.repr (projOneZero h.isComplex u) (fsIdxV α) =
      star (F.basis.repr (projOneZero h.isComplex (TauCeti.tmulConj L u)) (fsIdxV α)) := by
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨x, hxD, rfl⟩
    have hxHV : x ∈ fsH J ⊔ fsV J g := by rw [← fsDeriv_eq_fsH_sup_fsV h]; exact hxD
    rcases Submodule.mem_sup.mp hxHV with ⟨xH, hxH, xV, hxV, rfl⟩
    have hconj : TauCeti.tmulConj L ((1 : ℂ) ⊗ₜ[ℝ] (xH + xV)) = (1 : ℂ) ⊗ₜ[ℝ] (xH + xV) := by
      simp
    rw [hconj]
    have hre : (F.basis.repr (projOneZero h.isComplex ((1 : ℂ) ⊗ₜ[ℝ] (xH + xV)))
        (fsIdxV α)).im = 0 := by
      rw [projOneZero_one_tmul, map_add, map_add, Finsupp.add_apply]
      have hH0 : F.basis.repr (halfOneZeroVec h.isComplex xH) (fsIdxV α) = 0 :=
        (repr_eq_zero_of_mem_oneZeroSub_fsH F (halfOneZeroVec_mem_oneZeroSub_iff.mpr hxH)).1 α
      have hxV_eq : xV = ∑ β : Fin F.q, F.vBasis.repr ⟨xV, hxV⟩ β • (F.vBasis β).1 := by
        have h0 := congrArg Subtype.val (F.vBasis.sum_repr ⟨xV, hxV⟩)
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h0.symm
      have hV_real : F.basis.repr (halfOneZeroVec h.isComplex xV) (fsIdxV α) =
          (F.vBasis.repr ⟨xV, hxV⟩ α : ℂ) := by
        conv_lhs => rw [hxV_eq]
        rw [map_sum, map_sum, Finset.sum_apply']
        have hterm : ∀ β : Fin F.q, F.basis.repr (halfOneZeroVec h.isComplex
            (F.vBasis.repr ⟨xV, hxV⟩ β • (F.vBasis β).1)) (fsIdxV α) =
            if β = α then (F.vBasis.repr ⟨xV, hxV⟩ α : ℂ) else 0 := fun β ↦ by
          rw [map_smul, ← algebraMap_smul ℂ (F.vBasis.repr ⟨xV, hxV⟩ β), map_smul, ← F.v_eq β,
            Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
          simp only [fsIdxV_def, Sum.inr.injEq, Sum.inl.injEq]
          split_ifs with hβα <;> simp [hβα]
        rw [Finset.sum_congr rfl fun β _ ↦ hterm β]
        simp
      rw [hH0, zero_add, hV_real, Complex.ofReal_im]
    exact (Complex.conj_eq_iff_im.mpr hre).symm
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx =>
    simp only [map_smul, map_smulₛₗ, Finsupp.smul_apply, smul_eq_mul, hx, star_mul',
      starRingEnd_apply, star_star]

/-- Eq. (33): `D_{αy}^x = -\overline{D_{αx}^y}` for any middle index `α` and full-frame `x, y`. -/
theorem structD_fsIdxV_skew (α : Fin F.q) (x y : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    structD h F.basis (fsIdxV α) y x = -star (structD h F.basis (fsIdxV α) x y) := by
  have hc := bracket_conj_fsIdxV_eq F (bracket_mem_complexSub_fsDeriv
    (F.basis x : ℂ ⊗[ℝ] L) (TauCeti.tmulConj L (F.basis y : ℂ ⊗[ℝ] L))) α
  have hconj : TauCeti.tmulConj L ⁅(F.basis x : ℂ ⊗[ℝ] L),
      TauCeti.tmulConj L (F.basis y : ℂ ⊗[ℝ] L)⁆ =
      -⁅(F.basis y : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (F.basis x : ℂ ⊗[ℝ] L)⁆ := by
    rw [LieAlgebra.tmulConj_lie, TauCeti.tmulConj_tmulConj, ← lie_skew]
  rw [hconj, map_neg, map_neg, Finsupp.neg_apply, star_neg] at hc
  rw [structD_def, structD_def, hc, star_neg, star_star]

omit [FiniteDimensional ℝ L] in
private lemma mem_complexSub_fsH_of_mem_fsH {Z : ℂ ⊗[ℝ] L} (hZ : Z ∈ complexSub (fsH J)) :
    Z ∈ complexSub (fsDeriv L) := by
  rw [mem_complexSub_iff] at hZ ⊢
  exact ⟨fsH_le_fsDeriv hZ.1, fsH_le_fsDeriv hZ.2⟩

omit [FiniteDimensional ℝ L] in
private lemma fsIdxH_mem_complexSub_fsH (i : Fin F.r) :
    (F.basis (fsIdxH i) : ℂ ⊗[ℝ] L) ∈ complexSub (fsH J) :=
  coe_mem_complexSub_of_mem_oneZeroSub (hSJ := fsH_J_mem h.isComplex)
    (mem_oneZeroSub_iff.mpr (F.h_mem i))

section TwoStepSolvableOnly

omit [FiniteDimensional ℝ L] in
theorem structC_fsIdxH_fsIdxH (htwo : IsTwoStepSolvable L) (i j : Fin F.r)
    (p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) :
    structC h F.basis (fsIdxH i) (fsIdxH j) p = 0 := by
  have hbr : ⁅(F.basis (fsIdxH i) : ℂ ⊗[ℝ] L), (F.basis (fsIdxH j) : ℂ ⊗[ℝ] L)⁆ = 0 :=
    complexSub_fsDeriv_bracket_eq_zero htwo
      (mem_complexSub_fsH_of_mem_fsH (fsIdxH_mem_complexSub_fsH F i))
      (mem_complexSub_fsH_of_mem_fsH (fsIdxH_mem_complexSub_fsH F j))
  have hsub : ⁅F.basis (fsIdxH i), F.basis (fsIdxH j)⁆ = 0 := Subtype.ext hbr
  rw [structC_def, hsub, map_zero, Finsupp.zero_apply]

omit [FiniteDimensional ℝ L] in
theorem structD_fsIdxH (htwo : IsTwoStepSolvable L)
    (p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (i j : Fin F.r) :
    structD h F.basis p (fsIdxH j) (fsIdxH i) = 0 := by
  have hbr : ⁅(F.basis (fsIdxH i) : ℂ ⊗[ℝ] L),
      TauCeti.tmulConj L (F.basis (fsIdxH j) : ℂ ⊗[ℝ] L)⁆ = 0 :=
    complexSub_fsDeriv_bracket_eq_zero htwo
      (mem_complexSub_fsH_of_mem_fsH (fsIdxH_mem_complexSub_fsH F i))
      (mem_complexSub_fsH_of_mem_fsH (tmulConj_mem_complexSub (fsIdxH_mem_complexSub_fsH F j)))
  rw [structD_def, hbr, map_zero, map_zero, Finsupp.zero_apply, star_zero]

omit [FiniteDimensional ℝ L] in
private lemma bracket_fsIdxV_conj_fsIdxH_mem_zeroOne (htwo : IsTwoStepSolvable L)
    (α : Fin F.q) (i : Fin F.r) :
    ⁅(F.basis (fsIdxV α) : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (F.basis (fsIdxH i) : ℂ ⊗[ℝ] L)⁆ ∈
      zeroOneSpace h.isComplex := by
  have hv : (1 : ℂ) ⊗ₜ[ℝ] (F.vBasis α).1 ∈ complexSub (fsDeriv L) :=
    tmul_mem_complexSub (fsV_le_fsDeriv (F.vBasis α).2)
  have h0 : ⁅(1 : ℂ) ⊗ₜ[ℝ] (F.vBasis α).1,
      TauCeti.tmulConj L (F.basis (fsIdxH i) : ℂ ⊗[ℝ] L)⁆ = 0 :=
    complexSub_fsDeriv_bracket_eq_zero htwo hv
      (mem_complexSub_fsH_of_mem_fsH (tmulConj_mem_complexSub (fsIdxH_mem_complexSub_fsH F i)))
  have hsum : (F.basis (fsIdxV α) : ℂ ⊗[ℝ] L) +
      TauCeti.tmulConj L (F.basis (fsIdxV α) : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (F.vBasis α).1 := by
    rw [F.v_eq α]; exact halfOneZeroVec_add_conj h.isComplex (F.vBasis α).1
  have hneg : ⁅(F.basis (fsIdxV α) : ℂ ⊗[ℝ] L),
        TauCeti.tmulConj L (F.basis (fsIdxH i) : ℂ ⊗[ℝ] L)⁆ =
      -⁅TauCeti.tmulConj L (F.basis (fsIdxV α) : ℂ ⊗[ℝ] L),
        TauCeti.tmulConj L (F.basis (fsIdxH i) : ℂ ⊗[ℝ] L)⁆ := by
    have hadd := congrArg (fun Z ↦ ⁅Z, TauCeti.tmulConj L (F.basis (fsIdxH i) : ℂ ⊗[ℝ] L)⁆) hsum
    rw [add_lie, h0] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  rw [hneg]
  exact (zeroOneSpace h.isComplex).neg_mem ((zeroOneSpace h.isComplex).lie_mem
    ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr (F.basis (fsIdxV α)).2)
    ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr (F.basis (fsIdxH i)).2))

omit [FiniteDimensional ℝ L] in
theorem structD_fsIdxV_fsIdxH (htwo : IsTwoStepSolvable L)
    (p : Fin F.r ⊕ Fin F.q ⊕ Fin F.m) (i : Fin F.r) (α : Fin F.q) :
    structD h F.basis p (fsIdxH i) (fsIdxV α) = 0 := by
  have hmem := bracket_fsIdxV_conj_fsIdxH_mem_zeroOne F htwo α i
  rw [structD_def, projOneZero_zeroOne h.isComplex hmem, map_zero, Finsupp.zero_apply, star_zero]

theorem structD_fsIdxV_fsIdxV_fsIdxH (htwo : IsTwoStepSolvable L)
    (α β : Fin F.q) (i : Fin F.r) :
    structD h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH i) = 0 := by
  rw [structD_fsIdxV_skew, structD_fsIdxV_fsIdxH F htwo, star_zero, neg_zero]

theorem structC_fsIdxH_fsIdxV (htwo : IsTwoStepSolvable L) (j i : Fin F.r) (α : Fin F.q) :
    structC h F.basis (fsIdxH j) (fsIdxV α) (fsIdxH i) =
      -star (structD h F.basis (fsIdxH i) (fsIdxV α) (fsIdxH j)) := by
  have hv : (1 : ℂ) ⊗ₜ[ℝ] (F.vBasis α).1 ∈ complexSub (fsDeriv L) :=
    tmul_mem_complexSub (fsV_le_fsDeriv (F.vBasis α).2)
  have h0 : ⁅(F.basis (fsIdxH j) : ℂ ⊗[ℝ] L), (1 : ℂ) ⊗ₜ[ℝ] (F.vBasis α).1⁆ = 0 :=
    complexSub_fsDeriv_bracket_eq_zero htwo
      (mem_complexSub_fsH_of_mem_fsH (fsIdxH_mem_complexSub_fsH F j)) hv
  have hsum : (F.basis (fsIdxV α) : ℂ ⊗[ℝ] L) +
      TauCeti.tmulConj L (F.basis (fsIdxV α) : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (F.vBasis α).1 := by
    rw [F.v_eq α]; exact halfOneZeroVec_add_conj h.isComplex (F.vBasis α).1
  have hbr : ⁅(F.basis (fsIdxH j) : ℂ ⊗[ℝ] L), (F.basis (fsIdxV α) : ℂ ⊗[ℝ] L)⁆ =
      -∑ k : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
        star (structD h F.basis k (fsIdxV α) (fsIdxH j)) • (F.basis k : ℂ ⊗[ℝ] L) := by
    have hadd := congrArg (fun Z ↦ ⁅(F.basis (fsIdxH j) : ℂ ⊗[ℝ] L), Z⁆) hsum
    rw [lie_add, h0] at hadd
    have hneg := eq_neg_of_add_eq_zero_left hadd
    rw [hneg, lie_skew, ← TauCeti.tmulConj_tmulConj L (F.basis (fsIdxH j) : ℂ ⊗[ℝ] L),
      ← LieAlgebra.tmulConj_lie]
    rw [bracket_oneZero_conj_basis h F.basis (fsIdxV α) (fsIdxH j), map_sum]
    simp only [structD_fsIdxV_fsIdxH F htwo, star_zero, zero_smul, zero_sub, map_neg, map_smulₛₗ,
      starRingEnd_apply, TauCeti.tmulConj_tmulConj, Finset.sum_neg_distrib]
  have hsub : ⁅F.basis (fsIdxH j), F.basis (fsIdxV α)⁆ =
      -∑ k : Fin F.r ⊕ Fin F.q ⊕ Fin F.m,
        star (structD h F.basis k (fsIdxV α) (fsIdxH j)) • F.basis k := Subtype.ext (by
    change ⁅(F.basis (fsIdxH j) : ℂ ⊗[ℝ] L), (F.basis (fsIdxV α) : ℂ ⊗[ℝ] L)⁆ = _
    simpa [coe_sum_oneZero, SetLike.val_smul] using hbr)
  rw [structC_def, hsub, map_neg, map_sum, Finsupp.neg_apply, Finset.sum_apply']
  simp [Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]

private lemma middle_bracket_v_decomp (htwo : IsTwoStepSolvable L) (α β : Fin F.q) :
    ∃ h_part ∈ fsH J, ∃ c : Fin F.q → ℝ,
      ⁅J (F.vBasis α).1, (F.vBasis β).1⁆ = h_part + ∑ γ : Fin F.q, c γ • (F.vBasis γ).1 ∧
      ∀ γ : Fin F.q,
        structD h F.basis (fsIdxV γ) (fsIdxV β) (fsIdxV α) = Complex.I * ((c γ / 2 : ℝ) : ℂ) := by
  let x := (F.vBasis α).1
  let y := (F.vBasis β).1
  have hxy : ⁅x, y⁆ = 0 :=
    fsDeriv_bracket_eq_zero htwo (fsV_le_fsDeriv (F.vBasis α).2) (fsV_le_fsDeriv (F.vBasis β).2)
  have hN : ⁅J x, J y⁆ - J ⁅J x, y⁆ - J ⁅x, J y⁆ - ⁅x, y⁆ = 0 := by
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun h.isComplex.2 x) y
    rwa [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ h.isComplex.1,
      LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply,
      LieAlgebra.lieBracket_apply, LinearMap.zero_apply] at h1
  have hJJ : ⁅J x, J y⁆ = J (⁅J x, y⁆ + ⁅x, J y⁆) := by
    rw [hxy, sub_zero] at hN
    rw [map_add]
    exact eq_of_sub_eq_zero (by rw [← hN]; abel)
  let u := ⁅J x, y⁆ + ⁅x, J y⁆
  have huH : u ∈ fsH J := by
    rw [mem_fsH_iff_J h.isComplex]
    exact ⟨(fsDeriv L).add_mem (lie_mem_fsDeriv _ _) (lie_mem_fsDeriv _ _),
      by rw [← hJJ]; exact lie_mem_fsDeriv _ _⟩
  have hJJH : ⁅J x, J y⁆ ∈ fsH J := by rw [hJJ]; exact fsH_J_mem h.isComplex u huH
  have hbrHV : ⁅J x, y⁆ ∈ fsH J ⊔ fsV J g := by
    rw [← fsDeriv_eq_fsH_sup_fsV h]; exact lie_mem_fsDeriv _ _
  rcases Submodule.mem_sup.mp hbrHV with ⟨h₁, hh₁, v₁, hv₁, hsum₁⟩
  let c : Fin F.q → ℝ := fun γ ↦ F.vBasis.repr ⟨v₁, hv₁⟩ γ
  have hv₁_eq : v₁ = ∑ γ : Fin F.q, c γ • (F.vBasis γ).1 := by
    have h0 := congrArg Subtype.val (F.vBasis.sum_repr ⟨v₁, hv₁⟩)
    simpa only [c, Submodule.coe_sum, SetLike.val_smul] using h0.symm
  have hdiff : ⁅x, J y⁆ - ⁅J x, y⁆ = (u - (2 : ℝ) • h₁) + (-2 : ℝ) • v₁ := by
    dsimp only [u]; rw [← hsum₁]; module
  have hbr_c : ⁅(F.basis (fsIdxV α) : ℂ ⊗[ℝ] L),
      TauCeti.tmulConj L (F.basis (fsIdxV β) : ℂ ⊗[ℝ] L)⁆ =
      (4⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] ⁅J x, J y⁆ + Complex.I ⊗ₜ[ℝ] (u - (2 : ℝ) • h₁) +
        (-2 * Complex.I) • ∑ γ : Fin F.q, (c γ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (F.vBasis γ).1)) := by
    have ha : (F.basis (fsIdxV α) : ℂ ⊗[ℝ] L) =
        (2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x) := by
      rw [F.v_eq α, coe_halfOneZeroVec]
    have hb : TauCeti.tmulConj L (F.basis (fsIdxV β) : ℂ ⊗[ℝ] L) =
        (2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] y + Complex.I ⊗ₜ[ℝ] J y) := by
      rw [F.v_eq β, coe_halfOneZeroVec, map_smulₛₗ, map_inv₀, map_ofNat, map_sub,
        TauCeti.tmulConj_tmul, TauCeti.tmulConj_tmul, map_one, Complex.conj_I,
        TensorProduct.neg_tmul, sub_neg_eq_add]
    have hsm : (-2 * Complex.I) • ∑ γ : Fin F.q, (c γ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (F.vBasis γ).1) =
        Complex.I ⊗ₜ[ℝ] ((-2 : ℝ) • ∑ γ : Fin F.q, c γ • (F.vBasis γ).1) := by
      rw [Finset.smul_sum, Finset.smul_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [smul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      conv_rhs =>
        rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
          Complex.real_smul, Complex.real_smul]
      congr 1; push_cast; ring
    have hbr_expand : ⁅(1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x,
          (1 : ℂ) ⊗ₜ[ℝ] y + Complex.I ⊗ₜ[ℝ] J y⁆ =
        (1 : ℂ) ⊗ₜ[ℝ] ⁅J x, J y⁆ + Complex.I ⊗ₜ[ℝ] (⁅x, J y⁆ - ⁅J x, y⁆) := by
      simp only [sub_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, hxy,
        TensorProduct.tmul_zero, one_mul, mul_one, Complex.I_mul_I, TensorProduct.neg_tmul,
        TensorProduct.tmul_sub]
      module
    have h4 : (2⁻¹ : ℂ) * (2⁻¹ : ℂ) = (4⁻¹ : ℂ) := by norm_num
    rw [ha, hb, smul_lie, lie_smul, smul_smul, h4]
    congr 1
    rw [hbr_expand, hdiff, TensorProduct.tmul_add, hv₁_eq, ← hsm, add_assoc]
  refine ⟨h₁, hh₁, c, hsum₁.symm.trans (by rw [hv₁_eq]), fun γ ↦ ?_⟩
  rw [structD_def, hbr_c]
  simp only [map_smul, map_add, Finsupp.smul_apply, Finsupp.add_apply]
  have h10_H1 : (F.basis.repr (projOneZero h.isComplex ((1 : ℂ) ⊗ₜ[ℝ] ⁅J x, J y⁆)))
      (fsIdxV γ) = 0 := by
    rw [projOneZero_one_tmul]
    exact (repr_eq_zero_of_mem_oneZeroSub_fsH F (halfOneZeroVec_mem_oneZeroSub_iff.mpr hJJH)).1 γ
  have h10_H2 : (F.basis.repr (projOneZero h.isComplex
      (Complex.I ⊗ₜ[ℝ] (u - (2 : ℝ) • h₁)))) (fsIdxV γ) = 0 := by
    have hI : Complex.I ⊗ₜ[ℝ] (u - (2 : ℝ) • h₁) =
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (u - (2 : ℝ) • h₁)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hI, map_smul, map_smul, Finsupp.smul_apply, projOneZero_one_tmul,
      (repr_eq_zero_of_mem_oneZeroSub_fsH F (halfOneZeroVec_mem_oneZeroSub_iff.mpr
        ((fsH J).sub_mem huH ((fsH J).smul_mem 2 hh₁)))).1 γ, smul_zero]
  have h10_V : (F.basis.repr (projOneZero h.isComplex (∑ ε : Fin F.q,
      (c ε : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (F.vBasis ε).1)))) (fsIdxV γ) = (c γ : ℂ) := by
    rw [map_sum, map_sum, Finset.sum_apply']
    have hterm : ∀ ε : Fin F.q, F.basis.repr (projOneZero h.isComplex
        ((c ε : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (F.vBasis ε).1))) (fsIdxV γ) =
        if ε = γ then (c γ : ℂ) else 0 := fun ε ↦ by
      rw [map_smul, map_smul, projOneZero_one_tmul, ← F.v_eq ε, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      simp only [fsIdxV_def, Sum.inr.injEq, Sum.inl.injEq]
      split_ifs with hε <;> simp [hε]
    rw [Finset.sum_congr rfl fun ε _ ↦ hterm ε]
    simp
  rw [h10_H1, h10_H2, h10_V]
  simp only [zero_add, smul_eq_mul, star_mul', star_inv₀, star_ofNat, star_neg, Complex.conj_I,
    Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

theorem structD_fsIdxV_middle_re (htwo : IsTwoStepSolvable L) (α β γ : Fin F.q) :
    (structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV β)).re = 0 := by
  obtain ⟨_, _, c, _, hD⟩ := middle_bracket_v_decomp F htwo β α
  rw [hD γ]; simp

/-- Real structure constants `a_{αβ}^γ` defined by `D_{γα}^β = i a_{αβ}^γ` (Eqs. (21), (36)). -/
noncomputable def vStructA (α β γ : Fin F.q) : ℝ :=
  (structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV β)).im

omit [FiniteDimensional ℝ L] in
theorem vStructA_def (α β γ : Fin F.q) :
    vStructA F α β γ = (structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV β)).im := by
  rw [vStructA]

theorem structD_fsIdxV_middle_eq (htwo : IsTwoStepSolvable L) (α β γ : Fin F.q) :
    structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV β) = Complex.I * (vStructA F α β γ : ℂ) := by
  apply Complex.ext
  · simp [structD_fsIdxV_middle_re F htwo]
  · simp [vStructA]

theorem structD_fsIdxV_middle_symm (htwo : IsTwoStepSolvable L) (α β γ : Fin F.q) :
    structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxV β) =
      structD h F.basis (fsIdxV γ) (fsIdxV β) (fsIdxV α) := by
  rw [structD_fsIdxV_skew F γ (fsIdxV β) (fsIdxV α),
    structD_fsIdxV_middle_eq F htwo β α γ]
  simp

theorem vStructA_comm (htwo : IsTwoStepSolvable L) (α β γ : Fin F.q) :
    vStructA F α β γ = vStructA F β α γ := by
  simp only [vStructA, structD_fsIdxV_middle_symm F htwo]

/-- Multiplication matrix `(L_α)_{γβ} = a_{αβ}^γ` on `V`. -/
noncomputable def vMatL (α : Fin F.q) : Matrix (Fin F.q) (Fin F.q) ℝ :=
  Matrix.of fun γ β ↦ vStructA F α β γ

omit [FiniteDimensional ℝ L] in
@[simp] theorem vMatL_apply (α γ β : Fin F.q) : vMatL F α γ β = vStructA F α β γ := by
  simp [vMatL]

theorem vMatL_comm (htwo : IsTwoStepSolvable L) (α β : Fin F.q) :
    vMatL F α * vMatL F β = vMatL F β * vMatL F α := by
  ext γ δ
  have hjac := jacobi_eq6 h F.basis (fsIdxV α) (fsIdxV γ) (fsIdxV β) (fsIdxV δ)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hjac
  have hH : ∑ m : Fin F.r, (structC h F.basis (fsIdxV α) (fsIdxV β) (fsIdxH m) *
        structD h F.basis (fsIdxV γ) (fsIdxH m) (fsIdxV δ) +
      structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxH m) *
        structD h F.basis (fsIdxH m) (fsIdxV β) (fsIdxV δ) -
      structD h F.basis (fsIdxV γ) (fsIdxV β) (fsIdxH m) *
        structD h F.basis (fsIdxH m) (fsIdxV α) (fsIdxV δ)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      simp [structD_fsIdxV_fsIdxH F htwo, structD_fsIdxV_fsIdxV_fsIdxH F htwo]
  have hW : ∑ a : Fin F.m, (structC h F.basis (fsIdxV α) (fsIdxV β) (fsIdxW a) *
        structD h F.basis (fsIdxV γ) (fsIdxW a) (fsIdxV δ) +
      structD h F.basis (fsIdxV γ) (fsIdxV α) (fsIdxW a) *
        structD h F.basis (fsIdxW a) (fsIdxV β) (fsIdxV δ) -
      structD h F.basis (fsIdxV γ) (fsIdxV β) (fsIdxW a) *
        structD h F.basis (fsIdxW a) (fsIdxV α) (fsIdxV δ)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp
  rw [hH, hW, zero_add, add_zero] at hjac
  simp only [structC_fsIdxV, zero_mul, zero_add, structD_fsIdxV_middle_eq F htwo] at hjac
  have hre := congrArg Complex.re hjac
  simp only [Complex.re_sum, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, one_mul,
    zero_add, Complex.zero_re, zero_sub, Finset.sum_neg_distrib, neg_inj, Finset.sum_sub_distrib,
    sub_eq_zero] at hre
  simpa only [Matrix.mul_apply, vMatL_apply] using hre

/-- The commutative associative product `x ∘ y` on `V = fsV J g` given by
`x_α ∘ x_β = ∑_γ a_{αβ}^γ x_γ` (Eqs. (22), (36)). -/
noncomputable def vMul : fsV J g →ₗ[ℝ] fsV J g →ₗ[ℝ] fsV J g where
  toFun x :=
    { toFun := fun y ↦ ∑ α : Fin F.q, ∑ β : Fin F.q, ∑ γ : Fin F.q,
        (F.vBasis.repr x α * F.vBasis.repr y β * vStructA F α β γ) • F.vBasis γ
      map_add' := fun y₁ y₂ ↦ by
        simp only [map_add, Finsupp.add_apply, mul_add, add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
          Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [smul_smul]; congr 1; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Finsupp.add_apply,
      add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [smul_smul]; congr 1; ring

omit [FiniteDimensional ℝ L] in
theorem vMul_basis (α β : Fin F.q) :
    vMul F (F.vBasis α) (F.vBasis β) = ∑ γ : Fin F.q, vStructA F α β γ • F.vBasis γ := by
  simp [vMul, F.vBasis.repr_self, Finsupp.single_apply]

theorem vMul_comm (htwo : IsTwoStepSolvable L) (x y : fsV J g) : vMul F x y = vMul F y x := by
  simp only [vMul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [vStructA_comm F htwo α β γ, mul_comm (F.vBasis.repr x α)]

theorem vMul_assoc (htwo : IsTwoStepSolvable L) (x y z : fsV J g) :
    vMul F (vMul F x y) z = vMul F x (vMul F y z) := by
  have hbas : ∀ α β δ : Fin F.q,
      vMul F (vMul F (F.vBasis α) (F.vBasis β)) (F.vBasis δ) =
        vMul F (F.vBasis α) (vMul F (F.vBasis β) (F.vBasis δ)) := fun α β δ ↦ by
    apply F.vBasis.repr.injective
    ext γ
    have h1 : F.vBasis.repr (vMul F (vMul F (F.vBasis α) (F.vBasis β)) (F.vBasis δ)) γ =
        (vMatL F δ * vMatL F α) γ β := by
      rw [vMul_basis, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_apply']
      simp only [LinearMap.smul_apply, map_smul, vMul_basis, map_sum, Finset.sum_apply',
        Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [vMatL_apply, vMatL_apply, vStructA_comm F htwo δ ε γ, mul_comm]
    have h2 : F.vBasis.repr (vMul F (F.vBasis α) (vMul F (F.vBasis β) (F.vBasis δ))) γ =
        (vMatL F α * vMatL F δ) γ β := by
      rw [vMul_basis, map_sum, map_sum, Finset.sum_apply']
      simp only [map_smul, vMul_basis, map_sum, Finset.sum_apply', Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [vMatL_apply, vMatL_apply, vStructA_comm F htwo β δ ε, mul_comm]
    rw [h1, h2, vMatL_comm F htwo δ α]
  have hx := F.vBasis.sum_repr x
  have hy := F.vBasis.sum_repr y
  have hz := F.vBasis.sum_repr z
  rw [← hx, ← hy, ← hz]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [hbas δ β α]; congr 1; ring

theorem vBracket_sub_two_smul_vMul_mem_fsH (htwo : IsTwoStepSolvable L) (x y : fsV J g) :
    ⁅J x.1, y.1⁆ - (2 : ℝ) • (vMul F x y).1 ∈ fsH J := by
  have hbas : ∀ α β : Fin F.q,
      ⁅J (F.vBasis α).1, (F.vBasis β).1⁆ -
        (2 : ℝ) • (vMul F (F.vBasis α) (F.vBasis β)).1 ∈ fsH J := fun α β ↦ by
    obtain ⟨h₁, hh₁, c, hsum₁, hD⟩ := middle_bracket_v_decomp F htwo α β
    have hc : ∀ γ : Fin F.q, c γ = 2 * vStructA F α β γ := fun γ ↦ by
      have him := congrArg Complex.im (hD γ)
      have hvA : (structD h F.basis (fsIdxV γ) (fsIdxV β) (fsIdxV α)).im =
          vStructA F β α γ := by rw [vStructA]
      rw [hvA, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add, vStructA_comm F htwo β α γ] at him
      linarith
    have hv_eq : (vMul F (F.vBasis α) (F.vBasis β)).1 =
        ∑ γ : Fin F.q, vStructA F α β γ • (F.vBasis γ).1 := by
      have h0 := congrArg Subtype.val (vMul_basis F α β)
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h0
    rw [hsum₁, hv_eq, Finset.smul_sum]
    have hsm : (2 : ℝ) • ∑ γ : Fin F.q, vStructA F α β γ • (F.vBasis γ).1 =
        ∑ γ : Fin F.q, c γ • (F.vBasis γ).1 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [smul_smul, hc γ]
    rw [← Finset.smul_sum, hsm, add_sub_cancel_right]
    exact hh₁
  have hx_eq : x.1 = ∑ α : Fin F.q, F.vBasis.repr x α • (F.vBasis α).1 := by
    have h0 := congrArg Subtype.val (F.vBasis.sum_repr x)
    simpa only [Submodule.coe_sum, SetLike.val_smul] using h0.symm
  have hy_eq : y.1 = ∑ β : Fin F.q, F.vBasis.repr y β • (F.vBasis β).1 := by
    have h0 := congrArg Subtype.val (F.vBasis.sum_repr y)
    simpa only [Submodule.coe_sum, SetLike.val_smul] using h0.symm
  have h1 : ⁅J x.1, y.1⁆ = ∑ α : Fin F.q, ∑ β : Fin F.q,
      (F.vBasis.repr x α * F.vBasis.repr y β) • ⁅J (F.vBasis α).1, (F.vBasis β).1⁆ := by
    conv_lhs => rw [hx_eq, hy_eq, map_sum, sum_lie]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, smul_lie, lie_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [lie_smul, smul_smul]
  have h2 : (2 : ℝ) • (vMul F x y).1 = ∑ α : Fin F.q, ∑ β : Fin F.q,
      (F.vBasis.repr x α * F.vBasis.repr y β) •
        ((2 : ℝ) • (vMul F (F.vBasis α) (F.vBasis β)).1) := by
    conv_lhs => rw [← F.vBasis.sum_repr x, ← F.vBasis.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Submodule.coe_sum,
      SetLike.val_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [smul_smul]; congr 1; ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine (fsH J).sum_mem fun α _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine (fsH J).sum_mem fun β _ ↦ ?_
  rw [← smul_sub]
  exact (fsH J).smul_mem _ (hbas α β)

/-- Submodules `(vPow F n)` of powers `A^n` inside `fsV J g` under `vMul F`. -/
noncomputable def vPow : ℕ → Submodule ℝ (fsV J g)
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => Submodule.span ℝ {z : fsV J g | ∃ x : fsV J g, ∃ y ∈ vPow (n + 1), z = vMul F x y}

omit [FiniteDimensional ℝ L] in
@[simp] theorem vPow_zero : vPow F 0 = ⊤ := by rw [vPow]
omit [FiniteDimensional ℝ L] in
@[simp] theorem vPow_one : vPow F 1 = ⊤ := by rw [vPow]
omit [FiniteDimensional ℝ L] in
theorem vPow_two : vPow F 2 = Submodule.span ℝ {z : fsV J g | ∃ x y : fsV J g, z = vMul F x y} := by
  simp [vPow]

end TwoStepSolvableOnly

end TwoStepStructureRelations

@[ext] private structure VAlgWrap {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} {h : IsHermitianLieAlgebra J g}
    (F : AdmissibleFrame h) (htwo : IsTwoStepSolvable L) where
  val : fsV J g

section TwoStepStructureRelations

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
variable {h : IsHermitianLieAlgebra J g} (F : AdmissibleFrame h)
variable [FiniteDimensional ℝ L]

section TwoStepSolvableOnly

section VAlgWrapInstances

@[instance_reducible]
private noncomputable def VAlgWrap.instNonUnitalCommRing (htwo : IsTwoStepSolvable L) :
    NonUnitalCommRing (VAlgWrap F htwo) :=
  let : AddCommGroup (VAlgWrap F htwo) :=
    let : Zero (VAlgWrap F htwo) := ⟨⟨0⟩⟩
    let : Add (VAlgWrap F htwo) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
    let : Neg (VAlgWrap F htwo) := ⟨fun a ↦ ⟨-a.val⟩⟩
    let : Sub (VAlgWrap F htwo) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
    let : SMul ℕ (VAlgWrap F htwo) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
    let : SMul ℤ (VAlgWrap F htwo) := ⟨fun z a ↦ ⟨z • a.val⟩⟩
    (by rintro ⟨_⟩ ⟨_⟩ rfl; rfl :
        Function.Injective (VAlgWrap.val : VAlgWrap F htwo → fsV J g)).addCommGroup
      VAlgWrap.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
  { mul := fun a b ↦ ⟨vMul F a.val b.val⟩
    left_distrib := fun a b c ↦ VAlgWrap.ext (map_add (vMul F a.val) b.val c.val)
    right_distrib := fun a b c ↦ VAlgWrap.ext (by
      change vMul F (a.val + b.val) c.val = vMul F a.val c.val + vMul F b.val c.val
      simp only [map_add, LinearMap.add_apply])
    zero_mul := fun a ↦ VAlgWrap.ext (by change vMul F 0 a.val = 0; simp)
    mul_zero := fun a ↦ VAlgWrap.ext (by change vMul F a.val 0 = 0; simp)
    mul_assoc := fun a b c ↦ VAlgWrap.ext (vMul_assoc F htwo a.val b.val c.val)
    mul_comm := fun a b ↦ VAlgWrap.ext (vMul_comm F htwo a.val b.val) }

attribute [local instance] VAlgWrap.instNonUnitalCommRing

@[instance_reducible]
private def VAlgWrap.instModule (htwo : IsTwoStepSolvable L) :
    Module ℝ (VAlgWrap F htwo) where
  smul := fun r a ↦ ⟨r • a.val⟩
  one_smul := fun _ ↦ VAlgWrap.ext (one_smul ℝ _)
  mul_smul := fun _ _ _ ↦ VAlgWrap.ext (mul_smul _ _ _)
  smul_zero := fun _ ↦ VAlgWrap.ext (smul_zero _)
  smul_add := fun _ _ _ ↦ VAlgWrap.ext (smul_add _ _ _)
  add_smul := fun _ _ _ ↦ VAlgWrap.ext (add_smul _ _ _)
  zero_smul := fun _ ↦ VAlgWrap.ext (zero_smul ℝ _)

attribute [local instance] VAlgWrap.instModule

private theorem VAlgWrap.instIsScalarTower (htwo : IsTwoStepSolvable L) :
    IsScalarTower ℝ (VAlgWrap F htwo) (VAlgWrap F htwo) :=
  ⟨fun r a b ↦ VAlgWrap.ext (by
    change vMul F (r • a.val) b.val = r • vMul F a.val b.val
    rw [map_smul, LinearMap.smul_apply])⟩

private theorem VAlgWrap.instSMulCommClass (htwo : IsTwoStepSolvable L) :
    SMulCommClass ℝ (VAlgWrap F htwo) (VAlgWrap F htwo) :=
  ⟨fun r a b ↦ VAlgWrap.ext (by
    change r • vMul F a.val b.val = vMul F a.val (r • b.val)
    rw [map_smul])⟩

attribute [local instance] VAlgWrap.instIsScalarTower VAlgWrap.instSMulCommClass

private noncomputable def vAlgLinEquiv (htwo : IsTwoStepSolvable L) :
    fsV J g ≃ₗ[ℝ] VAlgWrap F htwo where
  toFun v := ⟨v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl

private lemma toMatrix_mulLeft_vAlgWrap (htwo : IsTwoStepSolvable L) (x : fsV J g) :
    let b := F.vBasis.map (vAlgLinEquiv F htwo)
    LinearMap.toMatrix b b (LinearMap.mulLeft ℝ (⟨x⟩ : VAlgWrap F htwo)) =
      ∑ α : Fin F.q, F.vBasis.repr x α • vMatL F α := by
  intro b
  ext γ β
  rw [LinearMap.toMatrix_apply, Module.Basis.map_apply, vAlgLinEquiv]
  simp only [LinearEquiv.coe_mk, Matrix.sum_apply]
  change b.repr ⟨vMul F x (F.vBasis β)⟩ γ = _
  have hrepr : ∀ y : fsV J g, b.repr ⟨y⟩ γ = F.vBasis.repr y γ := fun _ ↦ rfl
  rw [hrepr, ← F.vBasis.sum_repr x, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, vMul_basis,
    map_sum, Finset.sum_apply']
  simp [Module.Basis.repr_self, Finsupp.single_apply, Matrix.smul_apply, smul_eq_mul,
    vMatL_apply]

private lemma trace_mulLeft_vAlgWrap (htwo : IsTwoStepSolvable L) (x : fsV J g) :
    LinearMap.trace ℝ (VAlgWrap F htwo) (LinearMap.mulLeft ℝ (⟨x⟩ : VAlgWrap F htwo)) =
      ∑ α : Fin F.q, F.vBasis.repr x α * Matrix.trace (vMatL F α) := by
  let b := F.vBasis.map (vAlgLinEquiv F htwo)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, toMatrix_mulLeft_vAlgWrap F htwo x,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by rw [Matrix.trace_smul, smul_eq_mul]

private lemma map_vPow_eq_algPow (htwo : IsTwoStepSolvable L) (n : ℕ) :
    (vPow F n).map (vAlgLinEquiv F htwo).toLinearMap = algPow (VAlgWrap F htwo) n := by
  induction n with
  | zero => simp [LinearEquiv.range]
  | succ k ih =>
    cases k with
    | zero => simp [LinearEquiv.range]
    | succ m =>
      rw [vPow, algPow_succ_of_pos _ (Nat.succ_pos m), Submodule.map_span]
      congr 1; ext a; constructor
      · rintro ⟨z, ⟨x, y, hy, rfl⟩, rfl⟩
        exact ⟨⟨x⟩, ⟨y⟩, ih ▸ ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨⟨x⟩, ⟨y⟩, hy, rfl⟩
        have hy' : y ∈ vPow F (m + 1) := by
          rw [← ih] at hy; rcases hy with ⟨y', hy', heq⟩
          obtain rfl : y' = y := congrArg VAlgWrap.val heq; exact hy'
        exact ⟨vMul F x y, ⟨x, y, hy', rfl⟩, rfl⟩

theorem vPow_nilpotent_of_trace_eq_zero (htwo : IsTwoStepSolvable L)
    (htr : ∀ α : Fin F.q, Matrix.trace (vMatL F α) = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ vPow F N = ⊥ := by
  have _ : FiniteDimensional ℝ (VAlgWrap F htwo) := Module.Finite.equiv (vAlgLinEquiv F htwo)
  obtain ⟨N, hN, hbot⟩ := lem_algebra_nilpotent_of_trace_eq_zero (A := VAlgWrap F htwo) fun a ↦ by
    rw [show a = ⟨a.val⟩ from rfl, trace_mulLeft_vAlgWrap F htwo a.val]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [htr α, mul_zero]
  refine ⟨N, hN, eq_bot_iff.mpr fun z hz ↦ ?_⟩
  have hz' : (vAlgLinEquiv F htwo) z ∈ algPow (VAlgWrap F htwo) N := by
    rw [← map_vPow_eq_algPow F htwo N]; exact ⟨z, hz, rfl⟩
  rw [hbot] at hz'
  exact Subtype.ext (congrArg Subtype.val (congrArg VAlgWrap.val hz'))

theorem exists_vMatL_idempotent_of_not_nilpotent (htwo : IsTwoStepSolvable L)
    (hnot : ¬ ∃ N : ℕ, 1 ≤ N ∧ vPow F N = ⊥) :
    ∃ y : Fin F.q → ℝ,
      let Ly := ∑ α : Fin F.q, y α • vMatL F α
      Ly * Ly = Ly ∧ Ly ≠ 0 ∧ 0 < Matrix.trace Ly := by
  by_contra hnone
  have htr : ∀ α : Fin F.q, Matrix.trace (vMatL F α) = 0 := by
    have _ : FiniteDimensional ℝ (VAlgWrap F htwo) := Module.Finite.equiv (vAlgLinEquiv F htwo)
    have hnot' : ¬ ∃ N : ℕ, 1 ≤ N ∧ algPow (VAlgWrap F htwo) N = ⊥ := fun ⟨N, hN, hbot⟩ ↦
      hnot ⟨N, hN, eq_bot_iff.mpr fun z hz ↦ by
        have hz' : (vAlgLinEquiv F htwo) z ∈ algPow (VAlgWrap F htwo) N := by
          rw [← map_vPow_eq_algPow F htwo N]; exact ⟨z, hz, rfl⟩
        rw [hbot] at hz'
        exact Subtype.ext (congrArg Subtype.val (congrArg VAlgWrap.val hz'))⟩
    obtain ⟨a, ha_sq, ha_ne, ha_tr⟩ := lem_algebra_exists_idempotent_of_not_nilpotent hnot'
    exfalso
    apply hnone
    let y : Fin F.q → ℝ := fun α ↦ F.vBasis.repr a.val α
    let b := F.vBasis.map (vAlgLinEquiv F htwo)
    have hL_mat : LinearMap.toMatrix b b (LinearMap.mulLeft ℝ a) =
        ∑ α : Fin F.q, y α • vMatL F α :=
      toMatrix_mulLeft_vAlgWrap F htwo a.val
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [← hL_mat, ← LinearMap.toMatrix_mul b (LinearMap.mulLeft ℝ a) (LinearMap.mulLeft ℝ a)]
      have hm : LinearMap.mulLeft ℝ a * LinearMap.mulLeft ℝ a = LinearMap.mulLeft ℝ a := by
        apply LinearMap.ext; intro z
        change a * (a * z) = a * z
        rw [← mul_assoc, ha_sq]
      rw [hm]
    · intro h0
      rw [← hL_mat] at h0
      exact ha_ne ((LinearMap.toMatrix b b).injective (by simpa using h0))
    · rw [← hL_mat, ← LinearMap.trace_eq_matrix_trace ℝ b]
      exact ha_tr
  exact hnot (vPow_nilpotent_of_trace_eq_zero F htwo htr)

end VAlgWrapInstances

theorem exists_vMatL_idempotent_of_sq_eq_top (htwo : IsTwoStepSolvable L)
    (hV : fsV J g ≠ ⊥) (hsq : vPow F 2 = ⊤) :
    ∃ y : Fin F.q → ℝ,
      let Ly := ∑ α : Fin F.q, y α • vMatL F α
      Ly * Ly = Ly ∧ Ly ≠ 0 ∧ 0 < Matrix.trace Ly := by
  have hall : ∀ n : ℕ, 1 ≤ n → vPow F n = ⊤ := fun n hn ↦ by
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; exact vPow_one F
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hstep : vPow F (k + 1) =
            Submodule.span ℝ {z : fsV J g | ∃ x : fsV J g, ∃ w ∈ vPow F k, z = vMul F x w} := by
          cases k with | zero => omega | succ _ => rfl
        rw [hstep, ih hk1]
        simpa only [Submodule.mem_top, true_and] using (vPow_two F).symm.trans hsq
  refine exists_vMatL_idempotent_of_not_nilpotent F htwo ?_
  rintro ⟨N, hN, hbot⟩
  have hnt : Nontrivial (fsV J g) := Submodule.nontrivial_iff_ne_bot.mpr hV
  exact top_ne_bot ((hall N hN).symm.trans hbot)

omit [FiniteDimensional ℝ L] in
theorem exists_annihilator_of_vPow_two_ne_bot
    (hnil : ∃ N : ℕ, 1 ≤ N ∧ vPow F N = ⊥) (hne : vPow F 2 ≠ ⊥) :
    ∃ z ∈ vPow F 2, z ≠ 0 ∧ ∀ x : fsV J g, vMul F x z = 0 := by
  classical
  have hex : ∃ n : ℕ, 2 ≤ n ∧ vPow F n ≠ ⊥ ∧ vPow F (n + 1) = ⊥ := by
    by_contra hnone; push Not at hnone
    have hall : ∀ k : ℕ, vPow F (k + 2) ≠ ⊥ := fun k ↦ by
      induction k with
      | zero => exact hne
      | succ k ih => exact hnone (k + 2) (by omega) ih
    obtain ⟨N, hN, hbot⟩ := hnil
    have hle : N ≤ 2 ∨ 2 ≤ N := le_total N 2
    rcases hle with h2 | h2
    · have hsub : vPow F 2 ≤ vPow F N := by
        interval_cases N
        · rw [vPow_one]; exact le_top
        · exact le_rfl
      rw [hbot, le_bot_iff] at hsub; exact hne hsub
    · exact hall (N - 2) (by rwa [Nat.sub_add_cancel h2])
  obtain ⟨n, hn2, hne_n, hbot_n⟩ := hex
  have hanti : ∀ m n : ℕ, m ≤ n → vPow F n ≤ vPow F m := fun m n hmn ↦ by
    have hstep : ∀ k : ℕ, vPow F (k + 1) ≤ vPow F k := fun k ↦ by
      induction k with
      | zero => rw [vPow_one, vPow_zero]
      | succ k ih =>
        cases k with
        | zero => rw [vPow_one]; exact le_top
        | succ k' =>
          have hs : vPow F (k' + 3) = Submodule.span ℝ
              {z : fsV J g | ∃ x : fsV J g, ∃ y ∈ vPow F (k' + 2), z = vMul F x y} := rfl
          rw [hs, Submodule.span_le]; rintro z ⟨x, y, hy, rfl⟩
          have hs' : vPow F (k' + 2) = Submodule.span ℝ
              {z : fsV J g | ∃ x : fsV J g, ∃ w ∈ vPow F (k' + 1), z = vMul F x w} := rfl
          rw [hs']; exact Submodule.subset_span ⟨x, y, ih hy, rfl⟩
    induction hmn with | refl => exact le_rfl | step _ ih => exact (hstep _).trans ih
  have hle : vPow F n ≤ vPow F 2 := hanti 2 n hn2
  obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_n
  refine ⟨z, hle hz_mem, hz0, fun x ↦ ?_⟩
  have hprod : vMul F x z ∈ vPow F (n + 1) := by
    cases n with
    | zero => omega
    | succ k =>
      have hs : vPow F (k + 2) = Submodule.span ℝ
          {w : fsV J g | ∃ a : fsV J g, ∃ b ∈ vPow F (k + 1), w = vMul F a b} := rfl
      rw [hs]; exact Submodule.subset_span ⟨x, z, hz_mem, rfl⟩
  rwa [hbot_n, Submodule.mem_bot] at hprod

end TwoStepSolvableOnly

end TwoStepStructureRelations

end Papers.arxiv_2610_34820
