module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Mauricio Montes, "Categorical
   Perspectives on Chemical Reaction Networks", arXiv:2604.04919,
   https://arxiv.org/abs/2604.04919v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04919.SchurComplement

/-!
# Kernel and Cokernel Decompositions for Block Schur Complements

This module formalizes the induced product and quotient linear equivalences on kernels and
cokernels of a $2 \times 2$ block operator $S = \begin{bmatrix} a_{11} & a_{12} \\ a_{21} &
a_{22} \end{bmatrix}$ under the Schur-complement compatibility hypotheses
$\ker(a_{11}) \le \ker(a_{21})$ and $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$,
together with their Moore–Penrose specializations on finite-dimensional real inner product spaces.

## Main declarations

* `Papers.arxiv_2604_04919.ker_blockLin_equiv_prod`,
  `Papers.arxiv_2604_04919.ker_blockLin_quot_equiv_relational`,
  `Papers.arxiv_2604_04919.ker_blockLin_quot_equiv`: product decomposition
  $\ker S \simeq \ker a_{11} \times \ker \sigma$ and quotient isomorphism
  $\ker S / \ker a_{11} \simeq \ker \sigma$.
* `Papers.arxiv_2604_04919.coker_blockLin_equiv_prod`,
  `Papers.arxiv_2604_04919.coker_blockLin_quot_equiv`: product decomposition
  $\mathrm{coker}\, S \simeq \mathrm{coker}\, a_{11} \times \mathrm{coker}\, \sigma$ and
  quotient isomorphism
  $\mathrm{coker}\, S / \mathrm{coker}\, a_{11} \simeq \mathrm{coker}\, \sigma$.
* `Papers.arxiv_2604_04919.ker_blockLin_equiv_prod_moorePenrose`,
  `Papers.arxiv_2604_04919.ker_blockLin_quot_equiv_moorePenrose`,
  `Papers.arxiv_2604_04919.coker_blockLin_equiv_prod_moorePenrose`,
  `Papers.arxiv_2604_04919.coker_blockLin_quot_equiv_moorePenrose`: Moore–Penrose
  specializations with $\sigma = a_{22} - a_{21} a_{11}^+ a_{12}$.

## Source correspondence

* Section 4.1 (`prop:Schur`) and Section 4 (`thm:reduction`, `thm:Cat_Schur` algebraic core) of
  `arXiv:2604.04919`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04919

universe u

section KernelAndCokernel

variable {R : Type*} [Ring R]
  {C₁int : Type*} [AddCommGroup C₁int] [Module R C₁int]
  {C₁ext : Type*} [AddCommGroup C₁ext] [Module R C₁ext]
  {C₀int : Type*} [AddCommGroup C₀int] [Module R C₀int]
  {C₀ext : Type*} [AddCommGroup C₀ext] [Module R C₀ext]

/-- Canonical injective linear embedding $x_1 \mapsto (x_1, 0)$ of $\ker(a_{11})$ into $\ker(S)$
under $\ker(a_{11}) \le \ker(a_{21})$. -/
def internalKerEmb (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) :
    LinearMap.ker a₁₁ →ₗ[R] LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂) where
  toFun u := ⟨(u.1, 0), by
    rw [LinearMap.mem_ker, blockLin_apply]
    have hu₁ : a₁₁ u.1 = 0 := LinearMap.mem_ker.mp u.2
    have hu₂ : a₂₁ u.1 = 0 := LinearMap.mem_ker.mp (hker u.2)
    simp [hu₁, hu₂]⟩
  map_add' u v := by ext <;> simp
  map_smul' r u := by ext <;> simp

/-- Underlying pair of `internalKerEmb`. -/
@[simp, grind =]
theorem coe_internalKerEmb_apply (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) (u : LinearMap.ker a₁₁) :
    (internalKerEmb a₁₁ a₁₂ a₂₁ a₂₂ hker u : C₁int × C₁ext) = (u.1, 0) := rfl

/-- `internalKerEmb` is injective. -/
theorem internalKerEmb_injective (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) :
    Function.Injective (internalKerEmb a₁₁ a₁₂ a₂₁ a₂₂ hker) := by
  intro u v huv; ext
  exact congrArg (fun z : LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂) => z.1.1) huv

/-- Submodule of $\ker(S)$ supported on the internal block, image of $x_1 \mapsto (x_1, 0)$. -/
def internalKerSubmodule (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) :
    Submodule R (LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) :=
  LinearMap.range (internalKerEmb a₁₁ a₁₂ a₂₁ a₂₂ hker)

/-- An element of $\ker(S)$ lies in `internalKerSubmodule` iff its external coordinate vanishes. -/
@[simp, grind =]
theorem mem_internalKerSubmodule_iff (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (z : LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) :
    z ∈ internalKerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ hker ↔ z.1.2 = 0 := by
  constructor
  · rintro ⟨u, rfl⟩; rfl
  · intro hz₂
    have hfst : a₁₁ z.1.1 + a₁₂ z.1.2 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp z.2)
    have hz₁ : a₁₁ z.1.1 = 0 := by rw [hz₂, map_zero, add_zero] at hfst; exact hfst
    refine ⟨⟨z.1.1, LinearMap.mem_ker.mpr hz₁⟩, ?_⟩
    ext
    · rfl
    · exact hz₂.symm

/-- Linear equivalence $\ker(a_{11}) \simeq_R \mathrm{internalKerSubmodule}$. -/
noncomputable def internalKerEquiv (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) :
    LinearMap.ker a₁₁ ≃ₗ[R] internalKerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ hker :=
  LinearEquiv.ofInjective (internalKerEmb a₁₁ a₁₂ a₂₁ a₂₂ hker)
    (internalKerEmb_injective a₁₁ a₁₂ a₂₁ a₂₂ hker)

/-- Direct-product decomposition $\ker(S) \simeq_R \ker(a_{11}) \times \ker(\sigma_g)$ induced by
the unitriangular automorphism $L_g^{-1}$. -/
def ker_blockLin_equiv_prod (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ≃ₗ[R]
      (LinearMap.ker a₁₁ × LinearMap.ker (genSchurComplement g a₁₂ a₂₁ a₂₂)) :=
  let fwd : LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂) →ₗ[R]
      (LinearMap.ker a₁₁ × LinearMap.ker (genSchurComplement g a₁₂ a₂₁ a₂₂)) :=
    { toFun := fun z =>
        (⟨z.1.1 + g (a₁₂ z.1.2), by
            have hdiag := DFunLike.congr_fun
              (genSchurRight_comp_blockLin_comp_genSchurLeft a₁₁ a₁₂ a₂₁ a₂₂ hg hker hrange)
              ((genSchurLeftEquiv g a₁₂).symm z.1)
            have hz : blockLin a₁₁ a₁₂ a₂₁ a₂₂ z.1 = 0 := LinearMap.mem_ker.mp z.2
            rw [LinearMap.mem_ker]
            simpa [hz] using congrArg Prod.fst hdiag.symm⟩,
         ⟨z.1.2, by
            have hdiag := DFunLike.congr_fun
              (genSchurRight_comp_blockLin_comp_genSchurLeft a₁₁ a₁₂ a₂₁ a₂₂ hg hker hrange)
              ((genSchurLeftEquiv g a₁₂).symm z.1)
            have hz : blockLin a₁₁ a₁₂ a₂₁ a₂₂ z.1 = 0 := LinearMap.mem_ker.mp z.2
            rw [LinearMap.mem_ker]
            simpa [hz] using congrArg Prod.snd hdiag.symm⟩)
      map_add' := fun z w => Prod.ext (Subtype.ext (by simp; abel)) (Subtype.ext rfl)
      map_smul' := fun r z => Prod.ext (Subtype.ext (by simp [smul_add])) (Subtype.ext rfl) }
  let bwd : (LinearMap.ker a₁₁ × LinearMap.ker (genSchurComplement g a₁₂ a₂₁ a₂₂)) →ₗ[R]
      LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂) :=
    { toFun := fun u =>
        ⟨genSchurLeftEquiv g a₁₂ (u.1.1, u.2.1), by
          rw [LinearMap.mem_ker]
          apply (genSchurRightEquiv a₂₁ g).injective
          rw [map_zero]
          have h := DFunLike.congr_fun
            (genSchurRight_comp_blockLin_comp_genSchurLeft a₁₁ a₁₂ a₂₁ a₂₂ hg hker hrange)
            (u.1.1, u.2.1)
          simpa [LinearMap.mem_ker.mp u.1.2, LinearMap.mem_ker.mp u.2.2] using h⟩
      map_add' := fun u v => Subtype.ext (Prod.ext (by simp; abel) (by simp))
      map_smul' := fun r u => Subtype.ext (Prod.ext (by simp [smul_sub]) (by simp)) }
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun ⟨u₁, u₂⟩ =>
      Prod.ext (Subtype.ext (by simp [fwd, bwd])) (Subtype.ext (by simp [fwd, bwd])))
    (LinearMap.ext fun z => by
      ext
      · simp [fwd, bwd]
      · simp [fwd, bwd])

/-- First component of `ker_blockLin_equiv_prod`. -/
@[simp]
theorem ker_blockLin_equiv_prod_fst (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁)
    (z : LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) :
    ((ker_blockLin_equiv_prod a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange z).1 : C₁int) =
      z.1.1 + g (a₁₂ z.1.2) := rfl

/-- Second component of `ker_blockLin_equiv_prod`. -/
@[simp]
theorem ker_blockLin_equiv_prod_snd (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁)
    (z : LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) :
    ((ker_blockLin_equiv_prod a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange z).2 : C₁ext) = z.1.2 := rfl

/-- Canonical projection $\ker(S) \to_R \ker(\sigma)$ onto the external coordinate, defined
without choosing a generalized inverse. -/
def kerBlockLinProjExt (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂) →ₗ[R]
      LinearMap.ker (relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange) where
  toFun z := ⟨z.1.2, by
    rw [LinearMap.mem_ker]
    have hz := LinearMap.mem_ker.mp z.2
    have h₁ : a₁₁ (-z.1.1) = a₁₂ z.1.2 := by
      have hfst : a₁₁ z.1.1 + a₁₂ z.1.2 = 0 := congrArg Prod.fst hz
      rw [map_neg, eq_neg_of_add_eq_zero_left hfst, neg_neg]
    rw [relationalSchurComplement_apply_of_eq a₁₁ a₁₂ a₂₁ a₂₂ hker hrange h₁,
      map_neg, sub_neg_eq_add, add_comm]
    exact congrArg Prod.snd hz⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `kerBlockLinProjExt` is surjective under $\ker(a_{11}) \le \ker(a_{21})$ and
$\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$. -/
theorem kerBlockLinProjExt_surjective (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    Function.Surjective (kerBlockLinProjExt a₁₁ a₁₂ a₂₁ a₂₂ hker hrange) := by
  intro u₂
  obtain ⟨y, hy⟩ := exists_lift_of_range_le hrange u₂.1
  have hu₂ : a₂₂ u₂.1 - a₂₁ y = 0 := by
    rw [← relationalSchurComplement_apply_of_eq a₁₁ a₁₂ a₂₁ a₂₂ hker hrange hy]
    exact LinearMap.mem_ker.mp u₂.2
  refine ⟨⟨(-y, u₂.1), ?_⟩, Subtype.ext rfl⟩
  rw [LinearMap.mem_ker, blockLin_apply, map_neg, map_neg, hy, neg_add_cancel,
    neg_add_eq_sub, hu₂]; rfl

/-- The kernel of `kerBlockLinProjExt` is `internalKerSubmodule`. -/
theorem ker_kerBlockLinProjExt (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    LinearMap.ker (kerBlockLinProjExt a₁₁ a₁₂ a₂₁ a₂₂ hker hrange) =
      internalKerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ hker := by
  ext z; rw [LinearMap.mem_ker, Subtype.ext_iff, mem_internalKerSubmodule_iff]; rfl

/-- Canonical quotient isomorphism $\ker(S) / \ker(a_{11}) \simeq_R \ker(\sigma)$ onto the kernel
of `relationalSchurComplement`. -/
noncomputable def ker_blockLin_quot_equiv_relational
    (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    (LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ⧸
      internalKerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ hker) ≃ₗ[R]
      LinearMap.ker (relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange) :=
  LinearEquiv.ofBijective
    ((internalKerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ hker).liftQ
      (kerBlockLinProjExt a₁₁ a₁₂ a₂₁ a₂₂ hker hrange)
      (ker_kerBlockLinProjExt a₁₁ a₁₂ a₂₁ a₂₂ hker hrange).symm.le)
    ⟨by rw [← LinearMap.ker_eq_bot]
        exact (internalKerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ hker).ker_liftQ_eq_bot _
          (ker_kerBlockLinProjExt a₁₁ a₁₂ a₂₁ a₂₂ hker hrange).symm.le
          (ker_kerBlockLinProjExt a₁₁ a₁₂ a₂₁ a₂₂ hker hrange).le,
     by rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]
        exact kerBlockLinProjExt_surjective a₁₁ a₁₂ a₂₁ a₂₂ hker hrange⟩

/-- Pointwise action of `ker_blockLin_quot_equiv_relational` on quotient classes. -/
@[simp]
theorem ker_blockLin_quot_equiv_relational_mk
    (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁)
    (z : LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) :
    (ker_blockLin_quot_equiv_relational a₁₁ a₁₂ a₂₁ a₂₂ hker hrange
      (Submodule.Quotient.mk z) : C₁ext) = z.1.2 := rfl

/-- Quotient isomorphism $\ker(S) / \ker(a_{11}) \simeq_R \ker(\sigma_g)$ for any generalized
inverse $g$ ($a_{11} \circ g \circ a_{11} = a_{11}$). -/
noncomputable def ker_blockLin_quot_equiv (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    (LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ⧸
      internalKerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ hker) ≃ₗ[R]
      LinearMap.ker (genSchurComplement g a₁₂ a₂₁ a₂₂) :=
  (ker_blockLin_quot_equiv_relational a₁₁ a₁₂ a₂₁ a₂₂ hker hrange).trans
    (LinearEquiv.ofEq _ _
      (congrArg LinearMap.ker
        (genSchurComplement_eq_relational a₁₁ a₁₂ a₂₁ a₂₂ hg hker hrange).symm))

/-- Direct-product cokernel decomposition
$((C_0^{\mathrm{int}} \times C_0^{\mathrm{ext}}) \mathbin{\!/\!} \mathrm{range}\, S) \simeq_R
(C_0^{\mathrm{int}} \mathbin{\!/\!} \mathrm{range}\, a_{11}) \times
(C_0^{\mathrm{ext}} \mathbin{\!/\!} \mathrm{range}\, \sigma_g)$ induced by $R_g$. -/
def coker_blockLin_equiv_prod (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    ((C₀int × C₀ext) ⧸ LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) ≃ₗ[R]
      ((C₀int ⧸ LinearMap.range a₁₁) ×
        (C₀ext ⧸ LinearMap.range (genSchurComplement g a₁₂ a₂₁ a₂₂))) :=
  LinearEquiv.ofLinearMap
    ((LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)).liftQ
      (((LinearMap.range a₁₁).mkQ.prodMap
          (LinearMap.range (genSchurComplement g a₁₂ a₂₁ a₂₂)).mkQ) ∘ₗ
        (genSchurRightEquiv a₂₁ g).toLinearMap)
      (by
        have h₁₂ := comp_genInverse_comp_eq_of_range_le hg hrange
        have h₂₁ := comp_genInverse_comp_eq_of_ker_le hg hker
        rintro _ ⟨⟨x₁, x₂⟩, rfl⟩
        rw [LinearMap.mem_ker]
        have hx₂ : a₁₁ (g (a₁₂ x₂)) = a₁₂ x₂ := DFunLike.congr_fun h₁₂ x₂
        have hx₁ : a₂₁ (g (a₁₁ x₁)) = a₂₁ x₁ := DFunLike.congr_fun h₂₁ x₁
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, blockLin_apply,
          genSchurRightEquiv_apply, LinearMap.prodMap_apply, Submodule.mkQ_apply]
        refine Prod.ext ?_ ?_
        · change (LinearMap.range a₁₁).mkQ (a₁₁ x₁ + a₁₂ x₂) = 0
          rw [← hx₂, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨x₁ + g (a₁₂ x₂), rfl⟩
        · change (LinearMap.range (genSchurComplement g a₁₂ a₂₁ a₂₂)).mkQ
            ((a₂₁ x₁ + a₂₂ x₂) - a₂₁ (g (a₁₁ x₁ + a₁₂ x₂))) = 0
          have heq : (a₂₁ x₁ + a₂₂ x₂) - a₂₁ (g (a₁₁ x₁ + a₁₂ x₂)) =
              genSchurComplement g a₁₂ a₂₁ a₂₂ x₂ := by
            rw [map_add, map_add, hx₁, genSchurComplement_apply]; abel
          rw [heq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨x₂, rfl⟩))
    (((LinearMap.range a₁₁).liftQ
        ((LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)).mkQ ∘ₗ
          (genSchurRightEquiv a₂₁ g).symm.toLinearMap ∘ₗ LinearMap.inl R C₀int C₀ext)
        (by
          have hdiag :=
            genSchurRight_comp_blockLin_comp_genSchurLeft a₁₁ a₁₂ a₂₁ a₂₂ hg hker hrange
          rintro _ ⟨x₁, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          refine ⟨genSchurLeftEquiv g a₁₂ (x₁, 0), ?_⟩
          apply (genSchurRightEquiv a₂₁ g).injective
          simpa using DFunLike.congr_fun hdiag (x₁, 0))).coprod
      ((LinearMap.range (genSchurComplement g a₁₂ a₂₁ a₂₂)).liftQ
        ((LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)).mkQ ∘ₗ
          (genSchurRightEquiv a₂₁ g).symm.toLinearMap ∘ₗ LinearMap.inr R C₀int C₀ext)
        (by
          have hdiag :=
            genSchurRight_comp_blockLin_comp_genSchurLeft a₁₁ a₁₂ a₂₁ a₂₂ hg hker hrange
          rintro _ ⟨x₂, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          refine ⟨genSchurLeftEquiv g a₁₂ (0, x₂), ?_⟩
          apply (genSchurRightEquiv a₂₁ g).injective
          simpa using DFunLike.congr_fun hdiag (0, x₂))))
    (LinearMap.ext fun ⟨q₁, q₂⟩ =>
      Submodule.Quotient.induction_on _ q₁ fun y₁ =>
        Submodule.Quotient.induction_on _ q₂ fun y₂ =>
          Prod.ext (by simp) (by simp))
    (LinearMap.ext fun q =>
      Submodule.Quotient.induction_on _ q fun ⟨y₁, y₂⟩ => by
        simp only [LinearMap.comp_apply, Submodule.liftQ_apply, LinearMap.prodMap_apply,
          Submodule.mkQ_apply, LinearMap.coprod_apply, LinearMap.inl_apply, LinearMap.inr_apply,
          LinearMap.id_apply]
        rw [← Submodule.Quotient.mk_add]
        congr 1
        refine Prod.ext ?_ ?_ <;> simp)

/-- Pointwise evaluation of `coker_blockLin_equiv_prod` on quotient classes. -/
@[simp]
theorem coker_blockLin_equiv_prod_mk (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) (y : C₀int × C₀ext) :
    coker_blockLin_equiv_prod a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange (Submodule.Quotient.mk y) =
      (Submodule.Quotient.mk y.1, Submodule.Quotient.mk (y.2 - a₂₁ (g y.1))) := by
  change (Submodule.Quotient.mk ((genSchurRightEquiv a₂₁ g y).1),
      Submodule.Quotient.mk ((genSchurRightEquiv a₂₁ g y).2)) = _
  simp

/-- Inverse evaluation of `coker_blockLin_equiv_prod` on pairs of quotient classes. -/
@[simp]
theorem coker_blockLin_equiv_prod_symm_mk (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) (y₁ : C₀int) (y₂ : C₀ext) :
    (coker_blockLin_equiv_prod a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange).symm
      (Submodule.Quotient.mk y₁, Submodule.Quotient.mk y₂) =
      Submodule.Quotient.mk (y₁, y₂ + a₂₁ (g y₁)) := by
  change (Submodule.Quotient.mk ((genSchurRightEquiv a₂₁ g).symm (y₁, 0)) :
        (C₀int × C₀ext) ⧸ LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) +
      Submodule.Quotient.mk ((genSchurRightEquiv a₂₁ g).symm (0, y₂)) =
    Submodule.Quotient.mk (y₁, y₂ + a₂₁ (g y₁))
  rw [← Submodule.Quotient.mk_add]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp [add_comm]

/-- Injective embedding of the internal cokernel into the total cokernel. -/
def internalCokerEmb (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    (C₀int ⧸ LinearMap.range a₁₁) →ₗ[R]
      ((C₀int × C₀ext) ⧸ LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) :=
  (coker_blockLin_equiv_prod a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange).symm.toLinearMap ∘ₗ
    LinearMap.inl R (C₀int ⧸ LinearMap.range a₁₁)
      (C₀ext ⧸ LinearMap.range (genSchurComplement g a₁₂ a₂₁ a₂₂))

/-- `internalCokerEmb` is injective. -/
theorem internalCokerEmb_injective (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    Function.Injective (internalCokerEmb a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange) :=
  (coker_blockLin_equiv_prod a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange).symm.injective.comp
    LinearMap.inl_injective

/-- Embedded internal cokernel summand inside the total cokernel. -/
def internalCokerSubmodule (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    Submodule R ((C₀int × C₀ext) ⧸ LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) :=
  LinearMap.range (internalCokerEmb a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange)

/-- Linear equivalence identifying $C_0^{\mathrm{int}} \mathbin{\!/\!} \mathrm{range}\, a_{11}$
with `internalCokerSubmodule`. -/
noncomputable def internalCokerEquiv (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    (C₀int ⧸ LinearMap.range a₁₁) ≃ₗ[R]
      internalCokerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange :=
  LinearEquiv.ofInjective (internalCokerEmb a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange)
    (internalCokerEmb_injective a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange)

/-- Quotient isomorphism identifying $\mathrm{coker}\, S / \mathrm{coker}\, a_{11}$ with
$\mathrm{coker}\, \sigma_g$. -/
noncomputable def coker_blockLin_quot_equiv (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (g : C₀int →ₗ[R] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    (((C₀int × C₀ext) ⧸ LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) ⧸
      internalCokerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange) ≃ₗ[R]
      (C₀ext ⧸ LinearMap.range (genSchurComplement g a₁₂ a₂₁ a₂₂)) := by
  let e := coker_blockLin_equiv_prod a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange
  let p := internalCokerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange
  let π := LinearMap.snd R (C₀int ⧸ LinearMap.range a₁₁)
    (C₀ext ⧸ LinearMap.range (genSchurComplement g a₁₂ a₂₁ a₂₂)) ∘ₗ e.toLinearMap
  have hp : p = LinearMap.ker π := by
    ext q; constructor
    · rintro ⟨q₁, rfl⟩; simp [π, e, internalCokerEmb]
    · intro hq
      rw [LinearMap.mem_ker] at hq
      refine ⟨(e q).1, ?_⟩
      apply e.injective; ext
      · simp [e, internalCokerEmb]
      · simpa [π, e, internalCokerEmb] using hq.symm
  refine LinearEquiv.ofBijective (p.liftQ π hp.le) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot]; exact p.ker_liftQ_eq_bot π hp.le hp.ge
  · rw [← LinearMap.range_eq_top, p.range_liftQ, LinearMap.range_eq_top]
    exact (LinearMap.snd_surjective (R := R)).comp e.surjective

/-- Canonical generalized-inverse-independent projection on cokernels induced by `LinearMap.fst`. -/
def cokerBlockLinProjInt (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    ((C₀int × C₀ext) ⧸ LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) →ₗ[R]
      (C₀int ⧸ LinearMap.range a₁₁) :=
  Submodule.mapQ (LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) (LinearMap.range a₁₁)
    (LinearMap.fst R C₀int C₀ext)
    (by
      rintro _ ⟨⟨x₁, x₂⟩, rfl⟩
      rw [Submodule.mem_comap, LinearMap.fst_apply, blockLin_apply]
      exact add_mem ⟨x₁, rfl⟩ (hrange ⟨x₂, rfl⟩))

/-- `cokerBlockLinProjInt` is surjective. -/
theorem cokerBlockLinProjInt_surjective (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    Function.Surjective (cokerBlockLinProjInt a₁₁ a₁₂ a₂₁ a₂₂ hrange) :=
  fun q₁ => Submodule.Quotient.induction_on _ q₁ fun y₁ => ⟨Submodule.Quotient.mk (y₁, 0), rfl⟩

/-- Canonical generalized-inverse-independent inclusion of the external cokernel. -/
noncomputable def cokerBlockLinInrExt (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    (C₀ext ⧸ LinearMap.range (relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange)) →ₗ[R]
      ((C₀int × C₀ext) ⧸ LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) :=
  Submodule.mapQ (LinearMap.range (relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange))
    (LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂))
    (LinearMap.inr R C₀int C₀ext)
    (by
      rintro _ ⟨x₂, rfl⟩
      rw [Submodule.mem_comap, LinearMap.inr_apply]
      obtain ⟨y, hy⟩ := exists_lift_of_range_le hrange x₂
      refine ⟨(-y, x₂), ?_⟩
      rw [blockLin_apply, map_neg, map_neg, hy, neg_add_cancel,
        relationalSchurComplement_apply_of_eq a₁₁ a₁₂ a₂₁ a₂₂ hker hrange hy, neg_add_eq_sub])

/-- `cokerBlockLinInrExt` is injective, with image equal to the kernel of `cokerBlockLinProjInt`. -/
theorem cokerBlockLinInrExt_injective_and_range_eq_ker
    (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    Function.Injective (cokerBlockLinInrExt a₁₁ a₁₂ a₂₁ a₂₂ hker hrange) ∧
      LinearMap.range (cokerBlockLinInrExt a₁₁ a₁₂ a₂₁ a₂₂ hker hrange) =
        LinearMap.ker (cokerBlockLinProjInt a₁₁ a₁₂ a₂₁ a₂₂ hrange) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    refine Submodule.Quotient.induction_on _ q (fun y₂ => ?_) hq
    intro hy₂
    rw [LinearMap.mem_ker] at hy₂
    change Submodule.Quotient.mk ((0 : C₀int), y₂) = (0 : _ ⧸ _) at hy₂
    rw [Submodule.Quotient.mk_eq_zero] at hy₂
    obtain ⟨⟨x₁, x₂⟩, hx⟩ := hy₂
    have hx₁ : a₁₁ (-x₁) = a₁₂ x₂ := by
      have hfst : a₁₁ x₁ + a₁₂ x₂ = 0 := congrArg Prod.fst hx
      rw [map_neg, eq_neg_of_add_eq_zero_left hfst, neg_neg]
    have hx₂ : relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange x₂ = y₂ := by
      rw [relationalSchurComplement_apply_of_eq a₁₁ a₁₂ a₂₁ a₂₂ hker hrange hx₁,
        map_neg, sub_neg_eq_add, add_comm]
      exact congrArg Prod.snd hx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]; exact ⟨x₂, hx₂⟩
  · ext q
    refine Submodule.Quotient.induction_on _ q fun ⟨y₁, y₂⟩ => ?_
    constructor
    · rintro ⟨q₂, hq₂⟩
      refine Submodule.Quotient.induction_on _ q₂ (fun z₂ hz₂ => ?_) hq₂
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk ((0 : C₀int), z₂) = Submodule.Quotient.mk (y₁, y₂) at hz₂
      have h := congrArg (cokerBlockLinProjInt a₁₁ a₁₂ a₂₁ a₂₂ hrange) hz₂
      simpa [cokerBlockLinProjInt] using h.symm
    · intro hq
      rw [LinearMap.mem_ker] at hq
      change Submodule.Quotient.mk y₁ = (0 : C₀int ⧸ LinearMap.range a₁₁) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨x₁, rfl⟩ := hq
      refine ⟨Submodule.Quotient.mk (y₂ - a₂₁ x₁), ?_⟩
      change Submodule.Quotient.mk ((0 : C₀int), y₂ - a₂₁ x₁) =
        Submodule.Quotient.mk (a₁₁ x₁, y₂)
      rw [Submodule.Quotient.eq]
      exact ⟨(-x₁, 0), by simp [sub_eq_add_neg, add_comm]⟩

end KernelAndCokernel

section MoorePenroseKernelAndCokernel

variable {C₁int C₀int : Type u}
  [NormedAddCommGroup C₁int] [InnerProductSpace ℝ C₁int] [FiniteDimensional ℝ C₁int]
  [NormedAddCommGroup C₀int] [InnerProductSpace ℝ C₀int] [FiniteDimensional ℝ C₀int]
  {C₁ext C₀ext : Type u}
  [AddCommGroup C₁ext] [Module ℝ C₁ext]
  [AddCommGroup C₀ext] [Module ℝ C₀ext]

/-- Moore–Penrose specialization of the kernel direct-product decomposition. -/
noncomputable def ker_blockLin_equiv_prod_moorePenrose (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ≃ₗ[ℝ]
      (LinearMap.ker a₁₁ × LinearMap.ker (moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂)) :=
  ker_blockLin_equiv_prod a₁₁ a₁₂ a₂₁ a₂₂ a₁₁.moorePenroseInverse
    a₁₁.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self hker hrange

/-- Moore–Penrose specialization of the kernel quotient isomorphism. -/
noncomputable def ker_blockLin_quot_equiv_moorePenrose (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    (LinearMap.ker (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ⧸
      internalKerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ hker) ≃ₗ[ℝ]
      LinearMap.ker (moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂) :=
  ker_blockLin_quot_equiv a₁₁ a₁₂ a₂₁ a₂₂ a₁₁.moorePenroseInverse
    a₁₁.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self hker hrange

/-- Moore–Penrose specialization of the cokernel direct-product decomposition. -/
noncomputable def coker_blockLin_equiv_prod_moorePenrose (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    ((C₀int × C₀ext) ⧸ LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) ≃ₗ[ℝ]
      ((C₀int ⧸ LinearMap.range a₁₁) ×
        (C₀ext ⧸ LinearMap.range (moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂))) :=
  coker_blockLin_equiv_prod a₁₁ a₁₂ a₂₁ a₂₂ a₁₁.moorePenroseInverse
    a₁₁.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self hker hrange

/-- Moore–Penrose specialization of the cokernel quotient isomorphism. -/
noncomputable def coker_blockLin_quot_equiv_moorePenrose (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    (((C₀int × C₀ext) ⧸ LinearMap.range (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) ⧸
      internalCokerSubmodule a₁₁ a₁₂ a₂₁ a₂₂ a₁₁.moorePenroseInverse
        a₁₁.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self hker hrange) ≃ₗ[ℝ]
      (C₀ext ⧸ LinearMap.range (moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂)) :=
  coker_blockLin_quot_equiv a₁₁ a₁₂ a₂₁ a₂₂ a₁₁.moorePenroseInverse
    a₁₁.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self hker hrange

end MoorePenroseKernelAndCokernel

end Papers.arxiv_2604_04919
