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

public import Papers.arxiv_2601_17075.ComplexPrimitiveDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitive Complex Reflection Groups $G_4, \dots, G_{22}$: Irreducibility and Lemma `G4..G22sys`

Proves irreducibility over $\mathbb{C}$ and $\mathbb{H}$ for all 19 rank-two primitive Shephard–Todd
complex reflection groups $G_4, \dots, G_{22}$, classifies the orthogonal systems preserved by the
common imprimitive subgroup $H_0$, proves complex primitivity for all 19 groups, and proves
Lemma `G4..G22sys` (every quaternionic system of imprimitivity of $G_4, \dots, G_{22}$ has the
form `orthSystem (z j)` with $|z| = 1$).

## Main declarations

* `isIrreducible_commonPrimSubgroupC`, `isIrreducible_groupG4Q`–`isIrreducible_groupG22Q`,
  `isIrreducible_groupG4C`–`isIrreducible_groupG22C`: irreducibility over $\mathbb{H}$ and
  $\mathbb{C}$.
* `commonPrimSubgroupQ_orthSystem_cases`: orthogonal systems preserved by $H_0$ are
  `orthSystem 0`, `orthSystem 1`, `orthSystem i`, and `orthSystem (z j)` ($|z| = 1$).
* `lemma_G4_to_G22_sys_of_commonSubgroup`, `lemma_G4_sys`, `lemma_G8_sys`, `lemma_G12_sys`,
  `lemma_G16_sys`, `lemma_G22_sys`: Lemma `G4..G22sys` and complex primitivity for the five minimal
  primitive groups.
* `no_complex_imprimitivitySystem_groupG4C`–`no_complex_imprimitivitySystem_groupG22C`: complex
  primitivity of all 19 groups $G_4, \dots, G_{22}$.

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`, Section 4.2):
  - Lemma `\label{G4..G22sys}` (lines 1269–1294).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix ComplexReflectionGroup

namespace Papers.arxiv_2601_17075

/-! ### 5. Irreducibility Over $\mathbb{H}$ and $\mathbb{C}$ -/

section Irreducibility

/-- Any proper nonzero right $\mathbb{H}$-subspace of $\mathbb{H}^2$ invariant under
`commonPrimSubgroupQ` is spanned by $(1, z j)$ with $|z|^2 = 1$. -/
private lemma commonPrimSubgroupQ_inv_submodule_eq
    {V : Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])} (hbot : V ≠ ⊥) (htop : V ≠ ⊤)
    (hV : ∀ g ∈ commonPrimSubgroupQ, V.map (mulVecRightLinear ℍ[ℝ] g.1) ≤ V) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧
      V = ℍ[ℝ]ᵐᵒᵖ ∙ (![1, Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])] : Fin 2 → ℍ[ℝ]) := by
  have hD_mem : complexLinEquivToQuatUnit diagIGL ∈ commonPrimSubgroupQ :=
    ⟨diagIGL, Subgroup.subset_closure (by simp), rfl⟩
  have hX_mem : complexLinEquivToQuatUnit swapIGL ∈ commonPrimSubgroupQ :=
    ⟨swapIGL, Subgroup.subset_closure (by simp), rfl⟩
  have hD : ∀ w ∈ V, ![(Quaternion.unitI : ℍ[ℝ]) * w 0, -(Quaternion.unitI : ℍ[ℝ]) * w 1] ∈ V :=
    fun w hw ↦ by
      have h := hV _ hD_mem ⟨w, hw, rfl⟩
      rw [mulVecRightLinear_apply, val_diagIGL_quat, mat2_mulVec] at h
      simpa only [zero_mul, add_zero, zero_add] using h
  have hX : ∀ w ∈ V, ![(Quaternion.unitI : ℍ[ℝ]) * w 1, (Quaternion.unitI : ℍ[ℝ]) * w 0] ∈ V :=
    fun w hw ↦ by
      have h := hV _ hX_mem ⟨w, hw, rfl⟩
      rw [mulVecRightLinear_apply, val_swapIGL_quat, mat2_mulVec] at h
      simpa only [zero_mul, add_zero, zero_add] using h
  have he_top : (![1, 0] : Fin 2 → ℍ[ℝ]) ∈ V → False := fun he0 ↦ htop <| by
    have he1 : (![0, 1] : Fin 2 → ℍ[ℝ]) ∈ V := by
      have h := hX _ he0
      have hsc : MulOpposite.op (-(Quaternion.unitI : ℍ[ℝ])) •
          (![(Quaternion.unitI : ℍ[ℝ]) * 0, (Quaternion.unitI : ℍ[ℝ]) * 1] : Fin 2 → ℍ[ℝ]) =
          ![0, 1] := vec2_ext (by simp) (by ext <;> simp)
      exact hsc ▸ V.smul_mem _ h
    rw [eq_top_iff]; intro x _
    have hx : x = MulOpposite.op (x 0) • (![1, 0] : Fin 2 → ℍ[ℝ]) +
        MulOpposite.op (x 1) • (![0, 1] : Fin 2 → ℍ[ℝ]) := vec2_ext (by simp) (by simp)
    rw [hx]; exact V.add_mem (V.smul_mem _ he0) (V.smul_mem _ he1)
  have h1d (u : Fin 2 → ℍ[ℝ]) (hu : u ∈ V) (hu0 : u ≠ 0) : V = ℍ[ℝ]ᵐᵒᵖ ∙ u := by
    have hle : ℍ[ℝ]ᵐᵒᵖ ∙ u ≤ V := (Submodule.span_singleton_le_iff_mem _ _).mpr hu
    let eOpp : (Fin 2 → ℍ[ℝ]ᵐᵒᵖ) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
      { toFun := fun w i ↦ MulOpposite.unop (w i), invFun := fun w i ↦ MulOpposite.op (w i),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have : Module.Finite ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]) := Module.Finite.equiv eOpp
    have hdim2 : Module.finrank ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]) = 2 := by
      rw [← eOpp.finrank_eq, Module.finrank_fin_fun]
    have hlt2 : Module.finrank ℍ[ℝ]ᵐᵒᵖ V < 2 := by
      rcases lt_or_eq_of_le ((Submodule.finrank_le V).trans hdim2.le) with hlt | heq
      · exact hlt
      · exfalso; exact htop (Submodule.eq_top_of_finrank_eq (heq.trans hdim2.symm))
    have hge1 : 1 ≤ Module.finrank ℍ[ℝ]ᵐᵒᵖ (ℍ[ℝ]ᵐᵒᵖ ∙ u) :=
      Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp fun hb ↦
        hu0 ((Submodule.mem_bot _).mp (hb ▸ Submodule.mem_span_singleton_self u)))
    have hleV : Module.finrank ℍ[ℝ]ᵐᵒᵖ (ℍ[ℝ]ᵐᵒᵖ ∙ u) ≤ Module.finrank ℍ[ℝ]ᵐᵒᵖ V :=
      Submodule.finrank_mono hle
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hv0_ne : v 0 ≠ 0 := by
    intro h0
    have hv1_ne : v 1 ≠ 0 := fun h1 ↦ hv0 (vec2_ext h0 h1)
    have hXv := hX v hv
    have he0 : (![1, 0] : Fin 2 → ℍ[ℝ]) ∈ V := by
      have hsc : MulOpposite.op ((v 1)⁻¹ * (-(Quaternion.unitI : ℍ[ℝ]))) •
          (![(Quaternion.unitI : ℍ[ℝ]) * v 1, (Quaternion.unitI : ℍ[ℝ]) * v 0] : Fin 2 → ℍ[ℝ]) =
          ![1, 0] := by
        refine vec2_ext ?_ (by simp [h0])
        simp only [Pi.smul_apply, Matrix.cons_val_zero, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op]
        rw [mul_assoc, ← mul_assoc (v 1), mul_inv_cancel₀ hv1_ne, one_mul]
        ext <;> simp
      exact hsc ▸ V.smul_mem _ hXv
    exact he_top he0
  let q : ℍ[ℝ] := v 1 * (v 0)⁻¹
  have hq_mem : (![1, q] : Fin 2 → ℍ[ℝ]) ∈ V := by
    have hsc : MulOpposite.op (v 0)⁻¹ • v = ![1, q] := vec2_ext (by simp [hv0_ne]) (by simp [q])
    exact hsc ▸ V.smul_mem _ hv
  have hV_eq : V = ℍ[ℝ]ᵐᵒᵖ ∙ (![1, q] : Fin 2 → ℍ[ℝ]) :=
    h1d ![1, q] hq_mem (fun h ↦ one_ne_zero (congr_fun h 0))
  have hDq : ![(Quaternion.unitI : ℍ[ℝ]), -(Quaternion.unitI : ℍ[ℝ]) * q] ∈
      ℍ[ℝ]ᵐᵒᵖ ∙ (![1, q] : Fin 2 → ℍ[ℝ]) := by simpa [hV_eq] using hD ![1, q] hq_mem
  rcases Submodule.mem_span_singleton.mp hDq with ⟨cD, hcD⟩
  have hcD0 : MulOpposite.unop cD = (Quaternion.unitI : ℍ[ℝ]) := by simpa using congr_fun hcD 0
  have hcD1 : q * (Quaternion.unitI : ℍ[ℝ]) = -(Quaternion.unitI : ℍ[ℝ]) * q := by
    simpa [hcD0] using congr_fun hcD 1
  have hre0 : q.re = 0 := by
    have h := congrArg QuaternionAlgebra.imI hcD1; simp at h; linarith
  have himI0 : q.imI = 0 := by
    have h := congrArg QuaternionAlgebra.re hcD1; simp at h; linarith
  let z : ℂ := ⟨q.imJ, q.imK⟩
  have hqz : q = Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]) := by
    ext <;> simp [z, hre0, himI0, Quaternion.coe_ofComplex, Quaternion.coeComplex]
  have hXq : ![(Quaternion.unitI : ℍ[ℝ]) * q, (Quaternion.unitI : ℍ[ℝ])] ∈
      ℍ[ℝ]ᵐᵒᵖ ∙ (![1, q] : Fin 2 → ℍ[ℝ]) := by simpa [hV_eq] using hX ![1, q] hq_mem
  rcases Submodule.mem_span_singleton.mp hXq with ⟨cX, hcX⟩
  have hcX0 : MulOpposite.unop cX = (Quaternion.unitI : ℍ[ℝ]) * q := by simpa using congr_fun hcX 0
  have hcX1 : q * ((Quaternion.unitI : ℍ[ℝ]) * q) = (Quaternion.unitI : ℍ[ℝ]) := by
    simpa [hcX0] using congr_fun hcX 1
  have hnz1 : Complex.normSq z = 1 := by
    rw [hqz] at hcX1
    have h := congrArg QuaternionAlgebra.imI hcX1
    simp only [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.coe_ofComplex, Quaternion.coeComplex, Quaternion.coe_unitI, Quaternion.coe_unitJ,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul] at h
    rw [Complex.normSq_apply]; linarith
  exact ⟨z, hnz1, hqz ▸ hV_eq⟩

/-- Irreducibility criterion: any subgroup `G ≤ GL₂(ℍ)` containing `commonPrimSubgroupQ` and a
complex matrix `g` whose entries satisfy `d ≠ star a ∨ c ≠ -star b` is irreducible over `ℍ`. -/
private lemma isIrreducible_of_commonPrimSubgroupQ_and_witness
    {G : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ} (hH : commonPrimSubgroupQ ≤ G)
    {g : GL2C} (hg : complexLinEquivToQuatUnit g ∈ G)
    (hwit : (complexLinEquivToComplexGL g).1 1 1 ≠ star ((complexLinEquivToComplexGL g).1 0 0) ∨
      (complexLinEquivToComplexGL g).1 1 0 ≠ -star ((complexLinEquivToComplexGL g).1 0 1)) :
    IsIrreducible G := by
  intro V hV
  by_cases hbot : V = ⊥
  · exact Or.inl hbot
  by_cases htop : V = ⊤
  · exact Or.inr htop
  exfalso
  obtain ⟨z, hnz1, hV_eq⟩ := commonPrimSubgroupQ_inv_submodule_eq hbot htop
    (fun x hx ↦ hV x (hH hx))
  set a : ℂ := (complexLinEquivToComplexGL g).1 0 0
  set b : ℂ := (complexLinEquivToComplexGL g).1 0 1
  set c : ℂ := (complexLinEquivToComplexGL g).1 1 0
  set d : ℂ := (complexLinEquivToComplexGL g).1 1 1
  let q : ℍ[ℝ] := Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])
  have hmem : (complexLinEquivToQuatUnit g).1 *ᵥ ![1, q] ∈ ℍ[ℝ]ᵐᵒᵖ ∙ (![1, q] : Fin 2 → ℍ[ℝ]) := by
    have h := hV _ hg ⟨![1, q], hV_eq ▸ Submodule.mem_span_singleton_self _, rfl⟩
    rwa [hV_eq] at h
  rcases Submodule.mem_span_singleton.mp hmem with ⟨w, hw⟩
  have h0 : MulOpposite.unop w = Quaternion.ofComplex a + Quaternion.ofComplex b * q := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b] using congr_fun hw 0
  have h1 : q * (Quaternion.ofComplex a + Quaternion.ofComplex b * q) =
      Quaternion.ofComplex c + Quaternion.ofComplex d * q := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, c, d] using congr_fun hw 1
  have hcb : c = -star b := by
    have hre := congrArg QuaternionAlgebra.re h1
    have him := congrArg QuaternionAlgebra.imI h1
    simp only [q, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.coe_ofComplex, Quaternion.coeComplex, Quaternion.coe_unitJ,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one] at hre him
    rw [Complex.normSq_apply] at hnz1
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
      linear_combination -b.re * hnz1 - hre
    · simp only [Complex.neg_im, Complex.star_def, Complex.conj_im]
      linear_combination b.im * hnz1 - him
  have hda : d = star a := by
    have hj := congrArg QuaternionAlgebra.imJ h1
    have hk := congrArg QuaternionAlgebra.imK h1
    simp only [q, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.coe_ofComplex, Quaternion.coeComplex, Quaternion.coe_unitJ,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one] at hj hk
    have hmul : (d - star a) * z = 0 := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.zero_re]; nlinarith
      · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.zero_im]; nlinarith
    have hz0 : z ≠ 0 := fun hz ↦ by simp [hz] at hnz1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hz0)
  rcases hwit with h | h
  · exact h hda
  · exact h hcb

/-- `commonPrimSubgroupC` is already irreducible over $\mathbb{C}$. -/
theorem isIrreducible_commonPrimSubgroupC : IsIrreducible commonPrimSubgroupC := by
  intro V hV
  by_cases hbot : V = ⊥
  · exact Or.inl hbot
  by_cases htop : V = ⊤
  · exact Or.inr htop
  exfalso
  have hD : ∀ w ∈ V, ![Complex.I * w 0, -Complex.I * w 1] ∈ V := fun w hw ↦ by
    have h := hV _ ⟨diagIGL, Subgroup.subset_closure (by simp), rfl⟩ ⟨w, hw, rfl⟩
    rw [mulVecRightLinear_apply, val_diagIGL_complex, mat2_mulVec] at h
    simpa only [zero_mul, add_zero, zero_add] using h
  have hX : ∀ w ∈ V, ![Complex.I * w 1, Complex.I * w 0] ∈ V := fun w hw ↦ by
    have h := hV _ ⟨swapIGL, Subgroup.subset_closure (by simp), rfl⟩ ⟨w, hw, rfl⟩
    rw [mulVecRightLinear_apply, val_swapIGL_complex, mat2_mulVec] at h
    simpa only [zero_mul, add_zero, zero_add] using h
  have he_top : (![1, 0] : Fin 2 → ℂ) ∈ V → False := fun he0 ↦ htop <| by
    have he1 : (![0, 1] : Fin 2 → ℂ) ∈ V := by
      have h := hX _ he0
      have hsc : MulOpposite.op (-Complex.I) •
          (![Complex.I * 0, Complex.I * 1] : Fin 2 → ℂ) = ![0, 1] :=
        vec2_ext (by simp) (by simp)
      exact hsc ▸ V.smul_mem _ h
    rw [eq_top_iff]; intro x _
    have hx : x = MulOpposite.op (x 0) • (![1, 0] : Fin 2 → ℂ) +
        MulOpposite.op (x 1) • (![0, 1] : Fin 2 → ℂ) := vec2_ext (by simp) (by simp)
    rw [hx]; exact V.add_mem (V.smul_mem _ he0) (V.smul_mem _ he1)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  by_cases hv0z : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv0 (vec2_ext hv0z h1)
    have he0 : (![1, 0] : Fin 2 → ℂ) ∈ V := by
      have hsc : MulOpposite.op ((v 1)⁻¹ * (-Complex.I)) •
          (![Complex.I * v 1, Complex.I * v 0] : Fin 2 → ℂ) = ![1, 0] := by
        refine vec2_ext ?_ (by simp [hv0z])
        simp only [Pi.smul_apply, Matrix.cons_val_zero, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op]
        calc Complex.I * v 1 * ((v 1)⁻¹ * -Complex.I)
            = (v 1 * (v 1)⁻¹) * (-Complex.I * Complex.I) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hv1]; simp
      exact hsc ▸ V.smul_mem _ (hX v hv)
    exact he_top he0
  · have he0 : (![1, 0] : Fin 2 → ℂ) ∈ V := by
      have hadd := V.add_mem (V.smul_mem (MulOpposite.op Complex.I) hv) (hD v hv)
      have hsc : MulOpposite.op ((2 * Complex.I * v 0)⁻¹) •
          (MulOpposite.op Complex.I • v + ![Complex.I * v 0, -Complex.I * v 1]) = ![1, 0] := by
        refine vec2_ext ?_ ?_
        · simp only [Pi.smul_apply, Pi.add_apply, Matrix.cons_val_zero,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          have hne : 2 * Complex.I * v 0 ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hv0z
          calc (v 0 * Complex.I + Complex.I * v 0) * (2 * Complex.I * v 0)⁻¹
              = (2 * Complex.I * v 0) * (2 * Complex.I * v 0)⁻¹ := by ring
            _ = 1 := mul_inv_cancel₀ hne
        · simp only [Pi.smul_apply, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          ring
      exact hsc ▸ V.smul_mem _ hadd
    exact he_top he0

theorem isIrreducible_groupG4Q : IsIrreducible groupG4Q := by
  refine isIrreducible_of_commonPrimSubgroupQ_and_witness
    (Subgroup.map_mono commonPrimSubgroup_le_groupG4)
    ⟨ComplexReflectionGroup.zaunerMatrix, Subgroup.subset_closure (by simp), rfl⟩ (Or.inl ?_)
  rw [val_zaunerC]
  intro h
  simp only [Matrix.smul_apply, mat2_00, mat2_11, smul_eq_mul, mul_one, Complex.star_def,
    map_div₀, map_add, map_mul, map_sub, map_one, map_ofNat, ComplexReflectionGroup.conj_cSqrt3,
    Complex.conj_I] at h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.add_re, Complex.sub_re,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.I_re, Complex.I_im, Complex.mul_im,
    Complex.div_ofNat_im, Complex.add_im, Complex.sub_im, Complex.one_im,
    ComplexReflectionGroup.cSqrt3_def, Complex.ofReal_re, Complex.ofReal_im] at hre
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem isIrreducible_groupG8Q : IsIrreducible groupG8Q := by
  refine isIrreducible_of_commonPrimSubgroupQ_and_witness
    (Subgroup.map_mono commonPrimSubgroup_le_groupG8)
    ⟨ComplexReflectionGroup.phaseMatrix, Subgroup.subset_closure (by simp), rfl⟩ (Or.inl ?_)
  rw [val_phaseC]; intro h; have := congrArg Complex.re h; simp at this

theorem isIrreducible_groupG12Q : IsIrreducible groupG12Q := by
  refine isIrreducible_of_commonPrimSubgroupQ_and_witness
    (Subgroup.map_mono commonPrimSubgroup_le_groupG12)
    ⟨ComplexReflectionGroup.fourierMatrix, Subgroup.subset_closure (by simp), rfl⟩ (Or.inl ?_)
  rw [val_fourierC]; intro h
  have h2ne : ComplexReflectionGroup.cSqrt2⁻¹ ≠ 0 :=
    inv_ne_zero ComplexReflectionGroup.cSqrt2_ne_zero
  simp only [Matrix.smul_apply, mat2_00, mat2_11, smul_eq_mul, mul_one, mul_neg,
    Complex.star_def, map_inv₀, ComplexReflectionGroup.conj_cSqrt2] at h
  exact h2ne (by linear_combination -h / 2)

theorem isIrreducible_groupG16Q : IsIrreducible groupG16Q := by
  refine isIrreducible_of_commonPrimSubgroupQ_and_witness
    (Subgroup.map_mono commonPrimSubgroup_le_groupG16)
    ⟨ComplexReflectionGroup.icosahedralMatrix, Subgroup.subset_closure (by simp), rfl⟩ (Or.inr ?_)
  rw [val_icosahedralC]; intro h
  simp only [Matrix.smul_apply, mat2_01, mat2_10, smul_eq_mul, Complex.star_def, map_mul,
    map_sub, map_one, ComplexReflectionGroup.conj_goldenRatio,
    ComplexReflectionGroup.icosahedralScale_def,
    ComplexReflectionGroup.icosahedralHalfScale_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    map_div₀, map_add, map_neg, map_mul, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
    ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def,
    ComplexReflectionGroup.icosahedralSin_def, Complex.ofReal_re, Complex.ofReal_im] at him
  have h5gt1 : 1 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have h5lt3 : Real.sqrt 5 < 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have hspos : 0 < Real.sqrt (3 - (1 + Real.sqrt 5) / 2) := Real.sqrt_pos.mpr (by linarith)
  nlinarith

theorem isIrreducible_groupG22Q : IsIrreducible groupG22Q := by
  refine isIrreducible_of_commonPrimSubgroupQ_and_witness
    (Subgroup.map_mono commonPrimSubgroup_le_groupG22)
    ⟨ComplexReflectionGroup.phaseMatrix ^ 2, Subgroup.subset_closure (by simp), rfl⟩ (Or.inl ?_)
  rw [val_phaseSqC]; intro h; have := congrArg Complex.re h; norm_num at this

theorem isIrreducible_groupG5Q : IsIrreducible groupG5Q :=
  isIrreducible_groupG4Q.mono groupG4Q_le_groupG5Q
theorem isIrreducible_groupG6Q : IsIrreducible groupG6Q :=
  isIrreducible_groupG4Q.mono groupG4Q_le_groupG6Q
theorem isIrreducible_groupG7Q : IsIrreducible groupG7Q :=
  isIrreducible_groupG5Q.mono groupG5Q_le_groupG7Q
theorem isIrreducible_groupG9Q : IsIrreducible groupG9Q :=
  isIrreducible_groupG8Q.mono groupG8Q_le_groupG9Q
theorem isIrreducible_groupG10Q : IsIrreducible groupG10Q :=
  isIrreducible_groupG8Q.mono groupG8Q_le_groupG10Q
theorem isIrreducible_groupG11Q : IsIrreducible groupG11Q :=
  isIrreducible_groupG9Q.mono groupG9Q_le_groupG11Q
theorem isIrreducible_groupG13Q : IsIrreducible groupG13Q :=
  isIrreducible_groupG12Q.mono groupG12Q_le_groupG13Q
theorem isIrreducible_groupG14Q : IsIrreducible groupG14Q :=
  isIrreducible_groupG12Q.mono groupG12Q_le_groupG14Q
theorem isIrreducible_groupG15Q : IsIrreducible groupG15Q :=
  isIrreducible_groupG13Q.mono groupG13Q_le_groupG15Q
theorem isIrreducible_groupG17Q : IsIrreducible groupG17Q :=
  isIrreducible_groupG16Q.mono groupG16Q_le_groupG17Q
theorem isIrreducible_groupG18Q : IsIrreducible groupG18Q :=
  isIrreducible_groupG16Q.mono groupG16Q_le_groupG18Q
theorem isIrreducible_groupG19Q : IsIrreducible groupG19Q :=
  isIrreducible_groupG17Q.mono groupG17Q_le_groupG19Q
theorem isIrreducible_groupG20Q : IsIrreducible groupG20Q :=
  isIrreducible_groupG4Q.mono groupG4Q_le_groupG20Q
theorem isIrreducible_groupG21Q : IsIrreducible groupG21Q :=
  isIrreducible_groupG20Q.mono groupG20Q_le_groupG21Q

theorem isIrreducible_groupG4C : IsIrreducible groupG4C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG4)
theorem isIrreducible_groupG5C : IsIrreducible groupG5C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG5)
theorem isIrreducible_groupG6C : IsIrreducible groupG6C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG6)
theorem isIrreducible_groupG7C : IsIrreducible groupG7C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG7)
theorem isIrreducible_groupG8C : IsIrreducible groupG8C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG8)
theorem isIrreducible_groupG9C : IsIrreducible groupG9C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG9)
theorem isIrreducible_groupG10C : IsIrreducible groupG10C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG10)
theorem isIrreducible_groupG11C : IsIrreducible groupG11C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG11)
theorem isIrreducible_groupG12C : IsIrreducible groupG12C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG12)
theorem isIrreducible_groupG13C : IsIrreducible groupG13C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG13)
theorem isIrreducible_groupG14C : IsIrreducible groupG14C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG14)
theorem isIrreducible_groupG15C : IsIrreducible groupG15C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG15)
theorem isIrreducible_groupG16C : IsIrreducible groupG16C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG16)
theorem isIrreducible_groupG17C : IsIrreducible groupG17C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG17)
theorem isIrreducible_groupG18C : IsIrreducible groupG18C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG18)
theorem isIrreducible_groupG19C : IsIrreducible groupG19C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG19)
theorem isIrreducible_groupG20C : IsIrreducible groupG20C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG20)
theorem isIrreducible_groupG21C : IsIrreducible groupG21C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG21)
theorem isIrreducible_groupG22C : IsIrreducible groupG22C :=
  isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono commonPrimSubgroup_le_groupG22)

end Irreducibility

/-! ### 6. Lemma `G4..G22sys` and Complex Primitivity -/

section LemmaG4toG22

/-- **Lemma `abcdq-lemma` on $H_0$** (lines 1278–1294): Any quaternionic orthogonal system
`orthSystem q` preserved by `commonPrimSubgroupQ` is either one of the three complex systems
`orthSystem 0`, `orthSystem 1`, `orthSystem Quaternion.unitI`, or `orthSystem (z j)` with
`z ∈ ℂ` and `|z| = 1`. -/
theorem commonPrimSubgroupQ_orthSystem_cases (q : ℍ[ℝ])
    (hsys : IsImprimitivitySystem commonPrimSubgroupQ (orthSystem q)) :
    orthSystem q = orthSystem (0 : ℍ[ℝ]) ∨
      orthSystem q = orthSystem (1 : ℍ[ℝ]) ∨
      orthSystem q = orthSystem (Quaternion.unitI : ℍ[ℝ]) ∨
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        orthSystem q = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) := by
  rw [commonPrimSubgroupQ_eq_closure, isImprimitivitySystem_orthSystem_iff_abcdq _ (by
    rintro g (rfl | rfl)
    · exact diagIGL_mem_unitary_quat
    · exact swapIGL_mem_unitary_quat)] at hsys
  have hD := hsys (complexLinEquivToQuatUnit diagIGL) (by simp)
  have hX := hsys (complexLinEquivToQuatUnit swapIGL) (by simp)
  simp only [val_diagIGL_quat, val_swapIGL_quat, mat2_00, mat2_01, mat2_10, mat2_11,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hD hX
  rcases hX with hX1 | hX2
  · have hre : q.re = 0 := by
      have h := congrArg QuaternionAlgebra.imI hX1; simp at h; linarith
    have hj : q.imJ = 0 := by
      have h := congrArg QuaternionAlgebra.imK hX1; simp at h; linarith
    have hk : q.imK = 0 := by
      have h := congrArg QuaternionAlgebra.imJ hX1; simp at h; linarith
    rcases hD with hD1 | hD2
    · have hsq : 1 - q.imI * q.imI = 0 := by
        have h := congrArg QuaternionAlgebra.imI hD1
        simp only [Quaternion.imI_add, Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, Quaternion.imI_neg, Quaternion.re_neg, Quaternion.imJ_neg,
          Quaternion.imK_neg, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star, Quaternion.coe_unitI, hre, hj, hk, Quaternion.imI_zero] at h
        linarith
      have hpm : q.imI = 1 ∨ q.imI = -1 := by
        have : (q.imI - 1) * (q.imI + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      rcases hpm with h1 | hm1
      · right; right; left
        have hq : q = (Quaternion.unitI : ℍ[ℝ]) := by ext <;> simp [hre, h1, hj, hk]
        rw [hq]
      · right; right; left
        have hq : q = -(Quaternion.unitI : ℍ[ℝ]) := by ext <;> simp [hre, hm1, hj, hk]
        rw [hq, orthSystem_eq_iff_quat]; right; ext <;> simp
    · have hi : q.imI = 0 := by
        have h := congrArg QuaternionAlgebra.re hD2; simp [hre, hj, hk] at h; linarith
      left
      have hq : q = 0 := by ext <;> simp [hre, hi, hj, hk]
      rw [hq]
  · rcases hD with hD1 | hD2
    · have hqiq : q * (Quaternion.unitI : ℍ[ℝ]) * q = (Quaternion.unitI : ℍ[ℝ]) :=
        sub_eq_zero.mp hX2
      have hsq : star q * (Quaternion.unitI : ℍ[ℝ]) * q = (Quaternion.unitI : ℍ[ℝ]) := by
        have h1 : (Quaternion.unitI : ℍ[ℝ]) + star q * (-(Quaternion.unitI : ℍ[ℝ])) * q = 0 := hD1
        have h2 : star q * (Quaternion.unitI : ℍ[ℝ]) * q =
            -(star q * (-(Quaternion.unitI : ℍ[ℝ])) * q) := by
          simp only [mul_neg, neg_mul, neg_neg]
        rw [h2, eq_neg_of_add_eq_zero_right h1, neg_neg]
      have hqne : q ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hqiq
        exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg QuaternionAlgebra.imI hqiq.symm)
      have hqeq : q = star q := by
        have hmul : (q - star q) * ((Quaternion.unitI : ℍ[ℝ]) * q) = 0 := by
          rw [sub_mul, ← mul_assoc, ← mul_assoc, hqiq, hsq, sub_self]
        have hiq : (Quaternion.unitI : ℍ[ℝ]) * q ≠ 0 :=
          mul_ne_zero (fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
            (by simpa using congrArg QuaternionAlgebra.imI h)) hqne
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hiq)
      have hi : q.imI = 0 := by
        have h := congrArg QuaternionAlgebra.imI hqeq; simp at h; linarith
      have hj : q.imJ = 0 := by
        have h := congrArg QuaternionAlgebra.imJ hqeq; simp at h; linarith
      have hk : q.imK = 0 := by
        have h := congrArg QuaternionAlgebra.imK hqeq; simp at h; linarith
      have hre2 : q.re * q.re = 1 := by
        have h := congrArg QuaternionAlgebra.imI hqiq; simp [hi, hj, hk] at h; linarith
      have hpm : q.re = 1 ∨ q.re = -1 := by
        have : (q.re - 1) * (q.re + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      rcases hpm with h1 | hm1
      · right; left
        have hq : q = 1 := by ext <;> simp [h1, hi, hj, hk]
        rw [hq]
      · right; left
        have hq : q = -1 := by ext <;> simp [hm1, hi, hj, hk]
        rw [hq, orthSystem_eq_iff_quat]; right; simp
    · have hre : q.re = 0 := by
        have h := congrArg QuaternionAlgebra.imI hD2; simp at h; linarith
      have hi : q.imI = 0 := by
        have h := congrArg QuaternionAlgebra.re hD2; simp at h; linarith
      let z : ℂ := ⟨q.imJ, q.imK⟩
      have hqz : q = Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]) := by
        ext <;> simp [z, hre, hi, Quaternion.coe_ofComplex, Quaternion.coeComplex]
      have hnz1 : Complex.normSq z = 1 := by
        rw [hqz] at hX2
        have h := congrArg QuaternionAlgebra.imI hX2
        simp only [Quaternion.imI_sub, Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, Quaternion.coe_ofComplex, Quaternion.coeComplex,
          Quaternion.coe_unitI, Quaternion.coe_unitJ, Quaternion.imI_zero,
          mul_zero, add_zero, zero_add, sub_zero, zero_sub, mul_one] at h
        rw [Complex.normSq_apply]; linarith
      exact Or.inr (Or.inr (Or.inr ⟨z, hnz1, hqz ▸ rfl⟩))

private lemma not_preserves_orthSystem_of_mem_complex
    {G : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ} (hU : IsUnitarySubgroup G)
    {g : GL2C} (hg : complexLinEquivToQuatUnit g ∈ G) (w : ℂ)
    (h1 : (complexLinEquivToComplexGL g).1 0 0 + (complexLinEquivToComplexGL g).1 0 1 * w +
      star w * (complexLinEquivToComplexGL g).1 1 0 +
      star w * (complexLinEquivToComplexGL g).1 1 1 * w ≠ 0)
    (h2 : w * (complexLinEquivToComplexGL g).1 0 0 + w * (complexLinEquivToComplexGL g).1 0 1 * w -
      (complexLinEquivToComplexGL g).1 1 0 - (complexLinEquivToComplexGL g).1 1 1 * w ≠ 0) :
    ¬ IsImprimitivitySystem G (orthSystem (Quaternion.ofComplex w)) := by
  intro hsys
  have hcond := (unitary_preserves_orthSystem_iff (Quaternion.ofComplex w) (hU _ hg)).mp
    (hsys.2 _ hg)
  have hentry (i j : Fin 2) : (complexLinEquivToQuatUnit g).1 i j =
      Quaternion.ofComplex ((complexLinEquivToComplexGL g).1 i j) := rfl
  simp only [hentry, star_ofComplex, ← map_mul, ← map_add, ← map_sub] at hcond
  rcases hcond with h | h
  · exact h1 (Quaternion.ofComplex.injective (h.trans (map_zero _).symm))
  · exact h2 (Quaternion.ofComplex.injective (h.trans (map_zero _).symm))

private lemma g4Q_not_complex_orthSystems :
    ¬ IsImprimitivitySystem groupG4Q (orthSystem (0 : ℍ[ℝ])) ∧
    ¬ IsImprimitivitySystem groupG4Q (orthSystem (1 : ℍ[ℝ])) ∧
    ¬ IsImprimitivitySystem groupG4Q (orthSystem (Quaternion.unitI : ℍ[ℝ])) := by
  have hZ : complexLinEquivToQuatUnit ComplexReflectionGroup.zaunerMatrix ∈ groupG4Q :=
    ⟨ComplexReflectionGroup.zaunerMatrix, Subgroup.subset_closure (by simp), rfl⟩
  have hofI : Quaternion.ofComplex Complex.I = (Quaternion.unitI : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.ofComplex_I, Quaternion.coe_unitI]
  have h3gt1 : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hz_ne : (1 + ComplexReflectionGroup.cSqrt3 +
      (ComplexReflectionGroup.cSqrt3 - 1) * Complex.I) / 4 ≠ 0 := by
    intro h; have hre := congrArg Complex.re h
    simp [ComplexReflectionGroup.cSqrt3_def] at hre; linarith
  have hfac1 (a b c d s w : ℂ) :
      (s • mat2 a b c d) 0 0 + (s • mat2 a b c d) 0 1 * w +
        star w * (s • mat2 a b c d) 1 0 + star w * (s • mat2 a b c d) 1 1 * w =
      s * (a + b * w + star w * c + star w * d * w) := by
    simp only [Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul]; ring
  have hfac2 (a b c d s w : ℂ) :
      w * (s • mat2 a b c d) 0 0 + w * (s • mat2 a b c d) 0 1 * w -
        (s • mat2 a b c d) 1 0 - (s • mat2 a b c d) 1 1 * w =
      s * (w * a + w * b * w - c - d * w) := by
    simp only [Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_zero Quaternion.ofComplex]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG4Q hZ 0 ?_ ?_
    · rw [val_zaunerC, hfac1]; intro h
      have h0 := (mul_eq_zero.mp h).resolve_left hz_ne; simp at h0
    · rw [val_zaunerC, hfac2]; intro h
      have h0 := (mul_eq_zero.mp h).resolve_left hz_ne; simp at h0
  · rw [← map_one Quaternion.ofComplex]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG4Q hZ 1 ?_ ?_
    · rw [val_zaunerC, hfac1]; intro h
      have h0 := (mul_eq_zero.mp h).resolve_left hz_ne
      have hre := congrArg Complex.re h0; simp at hre
    · rw [val_zaunerC, hfac2]; intro h
      have h0 := (mul_eq_zero.mp h).resolve_left hz_ne
      have hre := congrArg Complex.re h0; simp at hre
  · rw [← hofI]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG4Q hZ Complex.I ?_ ?_
    · rw [val_zaunerC, hfac1]; intro h
      have h0 := (mul_eq_zero.mp h).resolve_left hz_ne
      have him := congrArg Complex.im h0; simp at him
    · rw [val_zaunerC, hfac2]; intro h
      have h0 := (mul_eq_zero.mp h).resolve_left hz_ne
      have him := congrArg Complex.im h0; simp at him

private lemma g8Q_not_complex_orthSystems :
    ¬ IsImprimitivitySystem groupG8Q (orthSystem (0 : ℍ[ℝ])) ∧
    ¬ IsImprimitivitySystem groupG8Q (orthSystem (1 : ℍ[ℝ])) ∧
    ¬ IsImprimitivitySystem groupG8Q (orthSystem (Quaternion.unitI : ℍ[ℝ])) := by
  have hR : complexLinEquivToQuatUnit ComplexReflectionGroup.phaseMatrix ∈ groupG8Q :=
    ⟨ComplexReflectionGroup.phaseMatrix, Subgroup.subset_closure (by simp), rfl⟩
  have hpF : complexLinEquivToQuatUnit ComplexReflectionGroup.phaseConjF ∈ groupG8Q :=
    ⟨ComplexReflectionGroup.phaseConjF, Subgroup.subset_closure (by simp), rfl⟩
  have hofI : Quaternion.ofComplex Complex.I = (Quaternion.unitI : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.ofComplex_I, Quaternion.coe_unitI]
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_zero Quaternion.ofComplex]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG8Q hpF 0 ?_ ?_ <;>
      (rw [val_phaseConjFC]; intro h; have hre := congrArg Complex.re h; simp at hre)
  · rw [← map_one Quaternion.ofComplex]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG8Q hR 1 ?_ ?_ <;>
      (rw [val_phaseC]; intro h; have hre := congrArg Complex.re h; simp at hre)
  · rw [← hofI]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG8Q hR Complex.I ?_ ?_ <;>
      (rw [val_phaseC]; intro h; have hre := congrArg Complex.re h; simp at hre)

private lemma g12Q_not_complex_orthSystems :
    ¬ IsImprimitivitySystem groupG12Q (orthSystem (0 : ℍ[ℝ])) ∧
    ¬ IsImprimitivitySystem groupG12Q (orthSystem (1 : ℍ[ℝ])) ∧
    ¬ IsImprimitivitySystem groupG12Q (orthSystem (Quaternion.unitI : ℍ[ℝ])) := by
  have hF : complexLinEquivToQuatUnit ComplexReflectionGroup.fourierMatrix ∈ groupG12Q :=
    ⟨ComplexReflectionGroup.fourierMatrix, Subgroup.subset_closure (by simp), rfl⟩
  have hfZ : complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZ ∈ groupG12Q :=
    ⟨ComplexReflectionGroup.fourierConjZ, Subgroup.subset_closure (by simp), rfl⟩
  have hofI : Quaternion.ofComplex Complex.I = (Quaternion.unitI : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.ofComplex_I, Quaternion.coe_unitI]
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_zero Quaternion.ofComplex]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG12Q hF 0 ?_ ?_ <;>
      (rw [val_fourierC]; intro h; have hre := congrArg Complex.re h
       simp [ComplexReflectionGroup.cSqrt2_def] at hre)
  · rw [← map_one Quaternion.ofComplex]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG12Q hF 1 ?_ ?_ <;>
      (rw [val_fourierC]; intro h; have hre := congrArg Complex.re h
       simp [ComplexReflectionGroup.cSqrt2_def] at hre)
  · rw [← hofI]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG12Q hfZ Complex.I ?_ ?_
    · rw [val_fourierConjZC]; intro h; have hre := congrArg Complex.re h
      simp [ComplexReflectionGroup.cSqrt2_def] at hre
    · rw [val_fourierConjZC]; intro h; have him := congrArg Complex.im h
      simp [ComplexReflectionGroup.cSqrt2_def] at him

private lemma g22Q_not_complex_orthSystems :
    ¬ IsImprimitivitySystem groupG22Q (orthSystem (0 : ℍ[ℝ])) ∧
    ¬ IsImprimitivitySystem groupG22Q (orthSystem (1 : ℍ[ℝ])) ∧
    ¬ IsImprimitivitySystem groupG22Q (orthSystem (Quaternion.unitI : ℍ[ℝ])) := by
  have hpM : complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjM ∈ groupG22Q :=
    ⟨ComplexReflectionGroup.phaseSqConjM, Subgroup.subset_closure (by simp), rfl⟩
  have hofI : Quaternion.ofComplex Complex.I = (Quaternion.unitI : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.ofComplex_I, Quaternion.coe_unitI]
  have h5gt2 : 2 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_zero Quaternion.ofComplex]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG22Q hpM 0 ?_ ?_
    · rw [val_phaseSqConjMC]; intro h; have hre := congrArg Complex.re h
      simp [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def] at hre
      linarith
    · rw [val_phaseSqConjMC]; intro h; have hre := congrArg Complex.re h
      simp [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def] at hre
  · rw [← map_one Quaternion.ofComplex]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG22Q hpM 1 ?_ ?_ <;>
      (rw [val_phaseSqConjMC]; intro h; have hre := congrArg Complex.re h
       simp [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def] at hre
       linarith)
  · rw [← hofI]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG22Q hpM Complex.I ?_ ?_
      <;>
      (rw [val_phaseSqConjMC]; intro h; have hre := congrArg Complex.re h
       simp [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def] at hre
       linarith)

private lemma g16Q_not_complex_orthSystems :
    ¬ IsImprimitivitySystem groupG16Q (orthSystem (0 : ℍ[ℝ])) ∧
    ¬ IsImprimitivitySystem groupG16Q (orthSystem (1 : ℍ[ℝ])) ∧
    ¬ IsImprimitivitySystem groupG16Q (orthSystem (Quaternion.unitI : ℍ[ℝ])) := by
  have hM : complexLinEquivToQuatUnit ComplexReflectionGroup.icosahedralMatrix ∈ groupG16Q :=
    ⟨ComplexReflectionGroup.icosahedralMatrix, Subgroup.subset_closure (by simp), rfl⟩
  have hofI : Quaternion.ofComplex Complex.I = (Quaternion.unitI : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.ofComplex_I, Quaternion.coe_unitI]
  have h5gt2 : 2 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have hlam : ComplexReflectionGroup.icosahedralScale ≠ 0 :=
    ComplexReflectionGroup.icosahedralScale_ne_zero
  have hM_eq (a b c d w : ℂ) :
      (ComplexReflectionGroup.icosahedralScale • mat2 a b c d) 0 0 +
        (ComplexReflectionGroup.icosahedralScale • mat2 a b c d) 0 1 * w +
        star w * (ComplexReflectionGroup.icosahedralScale • mat2 a b c d) 1 0 +
        star w * (ComplexReflectionGroup.icosahedralScale • mat2 a b c d) 1 1 * w =
      ComplexReflectionGroup.icosahedralScale * (a + b * w + star w * c + star w * d * w) := by
    simp only [Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul]; ring
  have hM_eq2 (a b c d w : ℂ) :
      w * (ComplexReflectionGroup.icosahedralScale • mat2 a b c d) 0 0 +
        w * (ComplexReflectionGroup.icosahedralScale • mat2 a b c d) 0 1 * w -
        (ComplexReflectionGroup.icosahedralScale • mat2 a b c d) 1 0 -
        (ComplexReflectionGroup.icosahedralScale • mat2 a b c d) 1 1 * w =
      ComplexReflectionGroup.icosahedralScale * (w * a + w * b * w - c - d * w) := by
    simp only [Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_zero Quaternion.ofComplex]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG16Q hM 0 ?_ ?_
    · rw [val_icosahedralC, hM_eq]; intro h
      have hre := congrArg Complex.re ((mul_eq_zero.mp h).resolve_left hlam)
      simp [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def] at hre
      linarith
    · rw [val_icosahedralC, hM_eq2]; intro h
      have hre := congrArg Complex.re ((mul_eq_zero.mp h).resolve_left hlam)
      simp [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def] at hre
      linarith
  · rw [← map_one Quaternion.ofComplex]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG16Q hM 1 ?_ ?_
    · rw [val_icosahedralC, hM_eq]; intro h
      have hre := congrArg Complex.re ((mul_eq_zero.mp h).resolve_left hlam)
      simp [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def] at hre
      linarith
    · rw [val_icosahedralC, hM_eq2]; intro h
      have him := congrArg Complex.im ((mul_eq_zero.mp h).resolve_left hlam)
      simp [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def] at him
  · rw [← hofI]
    refine not_preserves_orthSystem_of_mem_complex isUnitarySubgroup_groupG16Q hM Complex.I ?_ ?_
    · rw [val_icosahedralC, hM_eq]; intro h
      have hre := congrArg Complex.re ((mul_eq_zero.mp h).resolve_left hlam)
      simp [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def] at hre
      linarith
    · rw [val_icosahedralC, hM_eq2]; intro h
      have hre := congrArg Complex.re ((mul_eq_zero.mp h).resolve_left hlam)
      simp [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def] at hre
      linarith

/-- Generic **Lemma `G4..G22sys`** and complex primitivity deduction. -/
theorem lemma_G4_to_G22_sys_of_commonSubgroup
    {G : Subgroup GL2C} (hU : ∀ g ∈ G, g.IsUnitary) (hH : commonPrimSubgroup ≤ G)
    (hirrQ : IsIrreducible (primGroupQ G))
    (h0 : ¬ IsImprimitivitySystem (primGroupQ G) (orthSystem (0 : ℍ[ℝ])))
    (h1 : ¬ IsImprimitivitySystem (primGroupQ G) (orthSystem (1 : ℍ[ℝ])))
    (hI : ¬ IsImprimitivitySystem (primGroupQ G) (orthSystem (Quaternion.unitI : ℍ[ℝ]))) :
    (¬ ∃ S : Set (Submodule ℂᵐᵒᵖ (Fin 2 → ℂ)), IsImprimitivitySystem (primGroupC G) S) ∧
    (∀ S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])), IsImprimitivitySystem (primGroupQ G) S →
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) := by
  have hUQ := isUnitarySubgroup_primGroupQ hU
  have hUC := isUnitarySubgroup_primGroupC hU
  have hQ_res : ∀ S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])),
      IsImprimitivitySystem (primGroupQ G) S →
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) := by
    intro S hS
    have horth := isOrthogonalSystem_of_isIrreducible_unitary_quat hUQ hirrQ hS
    obtain ⟨q, _, rfl⟩ := doublecountinprop_quat.1 S horth
    rcases commonPrimSubgroupQ_orthSystem_cases q (hS.anti (Subgroup.map_mono hH)) with
      hq0 | hq1 | hqI | ⟨z, hnz, hqz⟩
    · exact absurd (hq0 ▸ hS) h0
    · exact absurd (hq1 ▸ hS) h1
    · exact absurd (hqI ▸ hS) hI
    · exact ⟨z, hnz, hqz⟩
  refine ⟨?_, hQ_res⟩
  rintro ⟨S, hS⟩
  have hirrC : IsIrreducible (primGroupC G) :=
    isIrreducible_commonPrimSubgroupC.mono (Subgroup.map_mono hH)
  obtain ⟨w, _, rfl⟩ := doublecountinprop_complex.1 S
    (isOrthogonalSystem_of_isIrreducible_unitary_complex hUC hirrC hS)
  have hSq : IsImprimitivitySystem (primGroupQ G) (orthSystem (Quaternion.ofComplex w)) := by
    rw [primGroupQ_eq_map_complexToQuatGL]
    exact (isImprimitivitySystem_map_complexToQuatGL_orthSystem_iff hUC w).mpr hS
  obtain ⟨z, hnz, heq⟩ := hQ_res _ hSq
  rw [orthSystem_eq_iff_quat] at heq
  rcases heq with h | h
  · have hj := congrArg QuaternionAlgebra.imJ h
    have hk := congrArg QuaternionAlgebra.imK h
    have hz0 : z = 0 := Complex.ext
      (by simpa [Quaternion.coe_ofComplex, Quaternion.coeComplex] using hj)
      (by simpa [Quaternion.coe_ofComplex, Quaternion.coeComplex] using hk)
    simp [hz0] at hnz
  · have hre := congrArg QuaternionAlgebra.re h
    simp [Quaternion.coe_ofComplex, Quaternion.coeComplex] at hre

theorem lemma_G4_sys :
    (¬ ∃ S, IsImprimitivitySystem groupG4C S) ∧
    (∀ S, IsImprimitivitySystem groupG4Q S →
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) :=
  lemma_G4_to_G22_sys_of_commonSubgroup
    (fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG4 h)
    commonPrimSubgroup_le_groupG4 isIrreducible_groupG4Q
    g4Q_not_complex_orthSystems.1 g4Q_not_complex_orthSystems.2.1 g4Q_not_complex_orthSystems.2.2

theorem lemma_G8_sys :
    (¬ ∃ S, IsImprimitivitySystem groupG8C S) ∧
    (∀ S, IsImprimitivitySystem groupG8Q S →
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) :=
  lemma_G4_to_G22_sys_of_commonSubgroup
    (fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG8 h)
    commonPrimSubgroup_le_groupG8 isIrreducible_groupG8Q
    g8Q_not_complex_orthSystems.1 g8Q_not_complex_orthSystems.2.1 g8Q_not_complex_orthSystems.2.2

theorem lemma_G12_sys :
    (¬ ∃ S, IsImprimitivitySystem groupG12C S) ∧
    (∀ S, IsImprimitivitySystem groupG12Q S →
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) :=
  lemma_G4_to_G22_sys_of_commonSubgroup
    (fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG12 h)
    commonPrimSubgroup_le_groupG12 isIrreducible_groupG12Q
    g12Q_not_complex_orthSystems.1 g12Q_not_complex_orthSystems.2.1
    g12Q_not_complex_orthSystems.2.2

theorem lemma_G16_sys :
    (¬ ∃ S, IsImprimitivitySystem groupG16C S) ∧
    (∀ S, IsImprimitivitySystem groupG16Q S →
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) :=
  lemma_G4_to_G22_sys_of_commonSubgroup
    (fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG16 h)
    commonPrimSubgroup_le_groupG16 isIrreducible_groupG16Q
    g16Q_not_complex_orthSystems.1 g16Q_not_complex_orthSystems.2.1
    g16Q_not_complex_orthSystems.2.2

theorem lemma_G22_sys :
    (¬ ∃ S, IsImprimitivitySystem groupG22C S) ∧
    (∀ S, IsImprimitivitySystem groupG22Q S →
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) :=
  lemma_G4_to_G22_sys_of_commonSubgroup
    (fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG22 h)
    commonPrimSubgroup_le_groupG22 isIrreducible_groupG22Q
    g22Q_not_complex_orthSystems.1 g22Q_not_complex_orthSystems.2.1
    g22Q_not_complex_orthSystems.2.2

/-- **Complex primitivity** for all 19 groups $G_4, \dots, G_{22}$. -/
theorem no_complex_imprimitivitySystem_groupG4C : ¬ ∃ S, IsImprimitivitySystem groupG4C S :=
  lemma_G4_sys.1
theorem no_complex_imprimitivitySystem_groupG5C : ¬ ∃ S, IsImprimitivitySystem groupG5C S :=
  fun ⟨S, h⟩ ↦ lemma_G4_sys.1 ⟨S, h.anti groupG4C_le_groupG5C⟩
theorem no_complex_imprimitivitySystem_groupG6C : ¬ ∃ S, IsImprimitivitySystem groupG6C S :=
  fun ⟨S, h⟩ ↦ lemma_G4_sys.1 ⟨S, h.anti groupG4C_le_groupG6C⟩
theorem no_complex_imprimitivitySystem_groupG7C : ¬ ∃ S, IsImprimitivitySystem groupG7C S :=
  fun ⟨S, h⟩ ↦ no_complex_imprimitivitySystem_groupG5C ⟨S, h.anti groupG5C_le_groupG7C⟩
theorem no_complex_imprimitivitySystem_groupG8C : ¬ ∃ S, IsImprimitivitySystem groupG8C S :=
  lemma_G8_sys.1
theorem no_complex_imprimitivitySystem_groupG9C : ¬ ∃ S, IsImprimitivitySystem groupG9C S :=
  fun ⟨S, h⟩ ↦ lemma_G8_sys.1 ⟨S, h.anti groupG8C_le_groupG9C⟩
theorem no_complex_imprimitivitySystem_groupG10C : ¬ ∃ S, IsImprimitivitySystem groupG10C S :=
  fun ⟨S, h⟩ ↦ lemma_G8_sys.1 ⟨S, h.anti groupG8C_le_groupG10C⟩
theorem no_complex_imprimitivitySystem_groupG11C : ¬ ∃ S, IsImprimitivitySystem groupG11C S :=
  fun ⟨S, h⟩ ↦ no_complex_imprimitivitySystem_groupG9C ⟨S, h.anti groupG9C_le_groupG11C⟩
theorem no_complex_imprimitivitySystem_groupG12C : ¬ ∃ S, IsImprimitivitySystem groupG12C S :=
  lemma_G12_sys.1
theorem no_complex_imprimitivitySystem_groupG13C : ¬ ∃ S, IsImprimitivitySystem groupG13C S :=
  fun ⟨S, h⟩ ↦ lemma_G12_sys.1 ⟨S, h.anti groupG12C_le_groupG13C⟩
theorem no_complex_imprimitivitySystem_groupG14C : ¬ ∃ S, IsImprimitivitySystem groupG14C S :=
  fun ⟨S, h⟩ ↦ lemma_G12_sys.1 ⟨S, h.anti groupG12C_le_groupG14C⟩
theorem no_complex_imprimitivitySystem_groupG15C : ¬ ∃ S, IsImprimitivitySystem groupG15C S :=
  fun ⟨S, h⟩ ↦ no_complex_imprimitivitySystem_groupG13C ⟨S, h.anti groupG13C_le_groupG15C⟩
theorem no_complex_imprimitivitySystem_groupG16C : ¬ ∃ S, IsImprimitivitySystem groupG16C S :=
  lemma_G16_sys.1
theorem no_complex_imprimitivitySystem_groupG17C : ¬ ∃ S, IsImprimitivitySystem groupG17C S :=
  fun ⟨S, h⟩ ↦ lemma_G16_sys.1 ⟨S, h.anti groupG16C_le_groupG17C⟩
theorem no_complex_imprimitivitySystem_groupG18C : ¬ ∃ S, IsImprimitivitySystem groupG18C S :=
  fun ⟨S, h⟩ ↦ lemma_G16_sys.1 ⟨S, h.anti groupG16C_le_groupG18C⟩
theorem no_complex_imprimitivitySystem_groupG19C : ¬ ∃ S, IsImprimitivitySystem groupG19C S :=
  fun ⟨S, h⟩ ↦ no_complex_imprimitivitySystem_groupG17C ⟨S, h.anti groupG17C_le_groupG19C⟩
theorem no_complex_imprimitivitySystem_groupG20C : ¬ ∃ S, IsImprimitivitySystem groupG20C S :=
  fun ⟨S, h⟩ ↦ lemma_G4_sys.1 ⟨S, h.anti groupG4C_le_groupG20C⟩
theorem no_complex_imprimitivitySystem_groupG21C : ¬ ∃ S, IsImprimitivitySystem groupG21C S :=
  fun ⟨S, h⟩ ↦ no_complex_imprimitivitySystem_groupG20C ⟨S, h.anti groupG20C_le_groupG21C⟩
theorem no_complex_imprimitivitySystem_groupG22C : ¬ ∃ S, IsImprimitivitySystem groupG22C S :=
  lemma_G22_sys.1

end LemmaG4toG22

end Papers.arxiv_2601_17075
end
