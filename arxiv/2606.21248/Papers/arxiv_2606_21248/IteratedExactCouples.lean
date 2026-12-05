module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kopylov, Max Zinchenko, "Some
   remarks about integral categories", arXiv:2606.21248, https://arxiv.org/abs/2606.21248, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.08.014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Abelian.Preabelian.Basic
public import PaperLib.CategoryTheory.Abelian.Preabelian.Exactness
public import PaperLib.CategoryTheory.Abelian.Preabelian.Hierarchy
public import PaperLib.CategoryTheory.Abelian.Preabelian.Strictness
public import Mathlib.CategoryTheory.Endomorphism
public import Papers.arxiv_2606_21248.ExactCoupleDefs
public import Papers.arxiv_2606_21248.ExactCoupleTheorems

/-!
# Iterated Derivation of Exact Couples (Theorem 4.2) and Non-Vacuity Witnesses

This module formalizes Theorem 4.2 (`\label{THM-2}`, `[KW2, Theorem 2]`) of Section 4 of *Some
Remarks about Integral Categories* (`arXiv:2606.21248`,
`integral_cat.tex`, line 282) under standard Lean axioms, together
with explicit non-vacuity witnesses on the non-abelian quasi-abelian category `TorsionFreeAb`:

1. **`FullBinaryTree`**: complete full binary trees of depth `n`, with `root`, `leafCount = 2^n`,
   and `nodeCount = 2^(n+1) - 1`.
2. **Permanence of the Theorem 4.2 hypotheses**: strictness of `β₁^∓`, `γ₁^∓`, and `(α₁)^k`,
   plus semi-stability of `ker γ₁^∓` and `cok β₁^∓` (`isIterablyDerivable_leftDerived`,
   `isIterablyDerivable_rightDerived`).
3. **Theorem 4.2**: `ExactCouple.derivedCoupleTree` and `thm_4_2`.
4. **Non-vacuity witnesses on `TorsionFreeAb`**:
   - `torsionFreeStrictCouple`: a nontrivial strict exact couple satisfying Theorem 4.2 for every
     depth `n` (witnessing Theorems 4.1 and 4.2).
   - `torsionFreeNonStrictCouple`: an exact couple with strict `α` and non-strict `β` (witnessing
     Theorems 4.3 and 4.4 strictly beyond Theorem 4.1).

## Formalization Notes

None.
-/

universe v u

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory.Preabelian Opposite
open scoped ZeroObject

namespace Papers.arxiv_2606_21248

public section

noncomputable section

/-! ### Complete full binary trees of depth `n` -/

/-- A complete full binary tree of depth `n` with node labels in `α`. -/
inductive FullBinaryTree (α : Type u) : ℕ → Type u
  | leaf (val : α) : FullBinaryTree α 0
  | node {n : ℕ} (val : α) (left right : FullBinaryTree α n) : FullBinaryTree α (n + 1)

namespace FullBinaryTree

/-- The root label of a complete full binary tree. -/
def root {α : Type u} : ∀ {n : ℕ}, FullBinaryTree α n → α
  | 0, .leaf val => val
  | _ + 1, .node val _ _ => val

/-- Total number of nodes in a complete full binary tree. -/
def nodeCount {α : Type u} : ∀ {n : ℕ}, FullBinaryTree α n → ℕ
  | 0, .leaf _ => 1
  | _ + 1, .node _ l r => 1 + l.nodeCount + r.nodeCount

/-- Number of leaves in a complete full binary tree. -/
def leafCount {α : Type u} : ∀ {n : ℕ}, FullBinaryTree α n → ℕ
  | 0, .leaf _ => 1
  | _ + 1, .node _ l r => l.leafCount + r.leafCount

/-- Every complete full binary tree of depth `n` has `2 ^ n` leaves. -/
@[simp]
theorem leafCount_eq {α : Type u} : ∀ {n : ℕ} (t : FullBinaryTree α n), t.leafCount = 2 ^ n
  | 0, .leaf _ => by rfl
  | n + 1, .node _ l r => by
    simp [leafCount, leafCount_eq l, leafCount_eq r, pow_succ, mul_two]

/-- Every complete full binary tree of depth `n` has `2 ^ (n + 1) - 1` nodes. -/
@[simp]
theorem nodeCount_eq {α : Type u} :
    ∀ {n : ℕ} (t : FullBinaryTree α n), t.nodeCount = 2 ^ (n + 1) - 1
  | 0, .leaf _ => by rfl
  | n + 1, .node _ l r => by
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    simp only [nodeCount, nodeCount_eq l, nodeCount_eq r]
    omega

end FullBinaryTree

/-! ### Auxiliary semi-stability iso-transport lemmas -/

section SemiStabilityTransport

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]

private lemma isSemiStableKernel_of_arrowIso {X Y X' Y' : 𝒜} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (e : Arrow.mk f ≅ Arrow.mk f') (hf : IsSemiStableKernel f) :
    IsSemiStableKernel f' := by
  let eL : X ≅ X' := Arrow.leftFunc.mapIso e
  let eR : Y ≅ Y' := Arrow.rightFunc.mapIso e
  have hw : f ≫ eR.hom = eL.hom ≫ f' := e.hom.w.symm
  have hw' : eL.inv ≫ f ≫ eR.hom = f' := by rw [hw, Iso.inv_hom_id_assoc]
  rw [isSemiStableKernel_iff] at hf ⊢
  refine ⟨?_, ?_⟩
  · obtain ⟨nm⟩ := hf.1
    refine ⟨{ Z := nm.Z, g := eR.inv ≫ nm.g
              w := by rw [← hw', Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, nm.w,
                comp_zero]
              isLimit := KernelFork.IsLimit.ofι _ _
                (fun {T} u hu ↦ nm.isLimit.lift
                  (KernelFork.ofι (u ≫ eR.inv) (by simpa [Category.assoc] using hu)) ≫ eL.hom)
                (fun {T} u hu ↦ by
                  rw [Category.assoc, ← hw, ← Category.assoc]
                  have hfac := nm.isLimit.fac
                    (KernelFork.ofι (u ≫ eR.inv) (by simpa [Category.assoc] using hu))
                    WalkingParallelPair.zero
                  dsimp at hfac
                  rw [hfac, Category.assoc, Iso.inv_hom_id, Category.comp_id])
                (fun {T} u hu m hm ↦ by
                  rw [← cancel_mono eL.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
                  exact nm.isLimit.uniq
                    (KernelFork.ofι (u ≫ eR.inv) (by simpa [Category.assoc] using hu))
                    (m ≫ eL.inv) (fun j ↦ by
                      cases j with
                      | zero =>
                        dsimp
                        rw [← cancel_mono eR.hom, Category.assoc, Category.assoc,
                          Category.assoc u, Iso.inv_hom_id, Category.comp_id, hw', hm]
                      | one =>
                        dsimp [KernelFork.ofι]
                        rw [Category.assoc, nm.w, comp_zero, Category.assoc, hu, comp_zero])) }⟩
  · intro Z P g f'' g' sq
    have sq' : IsPushout f (eL.hom ≫ g) (eR.hom ≫ g') f'' :=
      { w := by rw [Category.assoc, ← sq.w, ← Category.assoc, hw, Category.assoc]
        isColimit' := ⟨PushoutCocone.IsColimit.mk _
          (fun s ↦ sq.desc (eR.inv ≫ s.inl) s.inr (by
            rw [← cancel_epi eL.hom, ← Category.assoc, ← Category.assoc, ← hw,
              Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, s.condition, Category.assoc]))
          (fun s ↦ by rw [Category.assoc, sq.inl_desc, Iso.hom_inv_id_assoc])
          (fun s ↦ sq.inr_desc _ _ _)
          (fun s m h1 h2 ↦ sq.hom_ext
            (by
              rw [sq.inl_desc, ← cancel_epi eR.hom, Iso.hom_inv_id_assoc]
              simpa [Category.assoc] using h1)
            (by simpa using h2))⟩ }
    exact hf.2 sq'

private lemma isSemiStableCokernel_of_arrowIso {X Y X' Y' : 𝒜} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (e : Arrow.mk f ≅ Arrow.mk f') (hf : IsSemiStableCokernel f) :
    IsSemiStableCokernel f' := by
  rw [isSemiStableCokernel_iff_isSemiStableKernel_op] at hf ⊢
  let eL : X ≅ X' := Arrow.leftFunc.mapIso e
  let eR : Y ≅ Y' := Arrow.rightFunc.mapIso e
  have hw : f ≫ eR.hom = eL.hom ≫ f' := e.hom.w.symm
  refine isSemiStableKernel_of_arrowIso
    (Arrow.isoMk eR.symm.op eL.symm.op ?_) hf
  change (eR.inv).op ≫ f'.op = f.op ≫ (eL.inv).op
  rw [← op_comp, ← op_comp]
  congr 1
  rw [← cancel_epi eL.hom, ← cancel_mono eR.hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc, hw]

private lemma isSemiStableKernel_of_normalMono_iso_comp {X Y Z : 𝒜} {f : X ⟶ Y} {g : Z ⟶ Y}
    (e : X ≅ Z) (he : e.hom ≫ g = f) (hf : IsSemiStableKernel f) :
    IsSemiStableKernel g :=
  isSemiStableKernel_of_arrowIso (Arrow.isoMk e (Iso.refl Y) (by simpa using he)) hf

private lemma isSemiStableCokernel_of_comp_iso {X Y Z : 𝒜} {f : X ⟶ Y} {g : X ⟶ Z}
    (e : Y ≅ Z) (he : f ≫ e.hom = g) (hf : IsSemiStableCokernel f) :
    IsSemiStableCokernel g :=
  isSemiStableCokernel_of_arrowIso (Arrow.isoMk (Iso.refl X) e (by simpa using he.symm)) hf

end SemiStabilityTransport

/-! ### Iterated derivation and Theorem 4.2 -/

namespace ExactCouple

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]

/-- The `k`-th power of an endomorphism `f : X ⟶ X` as a morphism `X ⟶ X`. -/
abbrev endPow {X : 𝒜} (f : X ⟶ X) (k : ℕ) : X ⟶ X :=
  End.asHom ((End.of f) ^ k)

/-- Inductive derivation hypotheses of Theorem 4.2 for `n` steps: `β` and `γ` are strict,
`ker γ` and `cok β` are semi-stable, and `α^k` is strict for `1 ≤ k ≤ n`. -/
def IsIterablyDerivable (n : ℕ) (c : ExactCouple 𝒜) : Prop :=
  IsStrictMorphism c.β ∧
    IsStrictMorphism c.γ ∧
    IsSemiStableKernel (kernel.ι c.γ) ∧
    IsSemiStableCokernel (cokernel.π c.β) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → IsStrictMorphism (endPow c.α k)

/-- Expansion of `IsIterablyDerivable`. -/
theorem isIterablyDerivable_iff (n : ℕ) (c : ExactCouple 𝒜) :
    c.IsIterablyDerivable n ↔
      IsStrictMorphism c.β ∧
      IsStrictMorphism c.γ ∧
      IsSemiStableKernel (kernel.ι c.γ) ∧
      IsSemiStableCokernel (cokernel.π c.β) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → IsStrictMorphism (endPow c.α k) := Iff.rfl

omit [Preadditive 𝒜] [IsPreabelian 𝒜] in
private lemma endPow_zero {X : 𝒜} (f : X ⟶ X) : endPow f 0 = 𝟙 X := by
  simp [endPow, End.one_asHom]

omit [Preadditive 𝒜] [IsPreabelian 𝒜] in
private lemma endPow_one {X : 𝒜} (f : X ⟶ X) : endPow f 1 = f := by
  simp [endPow]

omit [Preadditive 𝒜] [IsPreabelian 𝒜] in
private lemma endPow_succ {X : 𝒜} (f : X ⟶ X) (k : ℕ) :
    endPow f (k + 1) = endPow f k ≫ f := by
  simp only [endPow, pow_succ', End.mul_asHom]

omit [Preadditive 𝒜] [IsPreabelian 𝒜] in
private lemma endPow_succ_left {X : 𝒜} (f : X ⟶ X) (k : ℕ) :
    endPow f (k + 1) = f ≫ endPow f k := by
  simp only [endPow, pow_succ, End.mul_asHom]

private lemma σ_comp_α₁_pow_comp_ρ (c : ExactCouple 𝒜) :
    ∀ k : ℕ, 1 ≤ k → c.σ ≫ endPow c.α₁ k ≫ c.ρ = endPow c.α (k + 1) := by
  intro k hk
  cases k with
  | zero => exact (Nat.not_succ_le_zero 0 hk).elim
  | succ m =>
    induction m with
    | zero =>
      simp [endPow_zero, endPow_succ, α₁_def, Category.assoc]
    | succ m ih =>
      rw [endPow_succ c.α₁ (m + 1), endPow_succ c.α (m + 2),
        ← ih (Nat.succ_le_succ (Nat.zero_le m))]
      simp only [α₁_def, Category.assoc, σ_comp_ρ]

omit [Preadditive 𝒜] [IsPreabelian 𝒜] in
private lemma endPow_op {X : 𝒜} (f : X ⟶ X) :
    ∀ k : ℕ, endPow f.op k = (endPow f k).op := by
  intro k
  induction k with
  | zero => simp [endPow_zero]
  | succ k ih =>
    rw [endPow_succ, endPow_succ_left, ih, ← op_comp]

/-- Opposite duality of `IsIterablyDerivable`. -/
theorem isIterablyDerivable_op_iff (n : ℕ) (c : ExactCouple 𝒜) :
    c.op.IsIterablyDerivable n ↔ c.IsIterablyDerivable n := by
  simp only [isIterablyDerivable_iff, isStrictMorphism_op_iff]
  have hker : IsSemiStableKernel (kernel.ι c.β.op) ↔ IsSemiStableCokernel (cokernel.π c.β) := by
    rw [isSemiStableCokernel_iff_isSemiStableKernel_op]
    constructor
    · intro h
      exact isSemiStableKernel_of_normalMono_iso_comp (kernelOpIso c.β)
        (kernelOpIso_hom_comp_op_cokernel_π c.β) h
    · intro h
      exact isSemiStableKernel_of_normalMono_iso_comp (kernelOpIso c.β).symm
        (kernelOpIso_inv_comp_kernel_ι c.β) h
  have hcok : IsSemiStableCokernel (cokernel.π c.γ.op) ↔ IsSemiStableKernel (kernel.ι c.γ) := by
    rw [isSemiStableKernel_iff_isSemiStableCokernel_op]
    constructor
    · intro h
      exact isSemiStableCokernel_of_comp_iso (cokernelOpIso c.γ)
        (cokernel_π_comp_cokernelOpIso_hom c.γ) h
    · intro h
      exact isSemiStableCokernel_of_comp_iso (cokernelOpIso c.γ).symm
        (op_kernel_ι_comp_cokernelOpIso_inv c.γ) h
  rw [hker, hcok]
  constructor
  · rintro ⟨hγ, hβ, hcβ, hkγ, hαk⟩
    refine ⟨hβ, hγ, hkγ, hcβ, fun k hk1 hkn ↦ ?_⟩
    have h := hαk k hk1 hkn
    rw [endPow_op c.α k, isStrictMorphism_op_iff] at h
    exact h
  · rintro ⟨hβ, hγ, hkγ, hcβ, hαk⟩
    refine ⟨hγ, hβ, hcβ, hkγ, fun k hk1 hkn ↦ ?_⟩
    rw [endPow_op c.α k, isStrictMorphism_op_iff]
    exact hαk k hk1 hkn

private lemma isStrictMorphism_and_semiStable_β₁Left [IsSemiAbelian 𝒜] (c : ExactCouple 𝒜)
    (hα : IsStrictMorphism c.α) (hβ : IsStrictMorphism c.β)
    (hkγ : IsSemiStableKernel (kernel.ι c.γ)) :
    IsStrictMorphism c.β₁Left ∧ IsSemiStableKernel (kernel.ι c.γ₁Left) := by
  have hkerγ' : IsSemiStableKernel (kernel.ι c.γ') := by
    have hcomp : IsSemiStableKernel (kernel.ι c.γ' ≫ c.ρ') := by
      refine isSemiStableKernel_of_normalMono_iso_comp
        (kernelIsoOfIsPullback c.isPullback_left).symm ?_ hkγ
      rw [Iso.symm_hom, Iso.inv_comp_eq, kernelIsoOfIsPullback_hom_comp_ι]
    exact IsSemiStableKernel.of_comp_normalMono
      ⟨{ Z := c.D₁, g := c.γ', w := kernel.condition c.γ', isLimit := kernelIsKernel c.γ' }⟩
      c.nonempty_normalMono_ρ' hcomp
  obtain ⟨eIm, heIm⟩ := (isPreabelianExact_iff_exists_iso c.β' c.γ').mp c.exact_β'_γ'
  have himβ' : IsSemiStableKernel (Abelian.image.ι c.β') :=
    isSemiStableKernel_of_normalMono_iso_comp eIm.symm
      (by rw [Iso.symm_hom, Iso.inv_comp_eq, heIm]) hkerγ'
  have hβ' : IsStrictMorphism c.β' := c.isStrictMorphism_β' hβ
  have : IsIso (Abelian.coimageImageComparison c.β') := (isStrictMorphism_iff c.β').mp hβ'
  let p : c.D ⟶ Abelian.coimage c.β' := Abelian.coimage.π c.β'
  let i : Abelian.coimage c.β' ⟶ c.Eρ :=
    Abelian.coimageImageComparison c.β' ≫ Abelian.image.ι c.β'
  have hfac : p ≫ i = c.β' := Abelian.coimage_image_factorisation c.β'
  have hi_ss : IsSemiStableKernel i :=
    isSemiStableKernel_of_normalMono_iso_comp (asIso (Abelian.coimageImageComparison c.β')).symm
      (by simp [i]) himβ'
  let B' : 𝒜 := pushout p c.σ
  let σI : Abelian.coimage c.β' ⟶ B' := pushout.inl p c.σ
  let p₁ : c.D₁ ⟶ B' := pushout.inr p c.σ
  have sq₁ : IsPushout p c.σ σI p₁ := IsPushout.of_hasPushout p c.σ
  let i₁ : B' ⟶ c.E₁Left := pushout.desc (i ≫ c.σ') c.β₁Left (by
    rw [← Category.assoc, hfac, c.σ_comp_β₁Left])
  have hσI : σI ≫ i₁ = i ≫ c.σ' := pushout.inl_desc _ _ _
  have hp₁i₁ : p₁ ≫ i₁ = c.β₁Left := pushout.inr_desc _ _ _
  have sq_outer : IsPushout (p ≫ i) c.σ c.σ' (p₁ ≫ i₁) := by
    simpa only [hfac, hp₁i₁] using c.isPushout_left.flip
  have sq₂ : IsPushout i σI c.σ' i₁ := IsPushout.of_left sq_outer hσI.symm sq₁
  have hp₁_ne : Nonempty (NormalEpi p₁) :=
    nonempty_normalEpi_inr_of_isPushout sq₁ ⟨normalEpiCoimagePi c.β'⟩
  have hi₁_ss : IsSemiStableKernel i₁ := hi_ss.of_isPushout sq₂
  have hi₁_nm : Nonempty (NormalMono i₁) := ((isSemiStableKernel_iff i₁).mp hi₁_ss).1
  have hβ₁_strict : IsStrictMorphism c.β₁Left :=
    (isStrictMorphism_iff_exists_normalEpi_normalMono c.β₁Left).mpr
      ⟨B', p₁, i₁, hp₁_ne, hi₁_nm, hp₁i₁⟩
  obtain ⟨np₁⟩ := hp₁_ne
  obtain ⟨ni₁⟩ := hi₁_nm
  have : Epi p₁ := inferInstance
  let eI₁ : B' ≅ Abelian.image c.β₁Left :=
    imageIsoOfEpiNormalMonoFactorisation p₁ i₁ ni₁ hp₁i₁
  have heI₁ : eI₁.hom ≫ Abelian.image.ι c.β₁Left = i₁ :=
    imageIsoOfEpiNormalMonoFactorisation_hom_comp_image_ι p₁ i₁ ni₁ hp₁i₁
  have himβ₁ : IsSemiStableKernel (Abelian.image.ι c.β₁Left) :=
    isSemiStableKernel_of_normalMono_iso_comp eI₁ heI₁ hi₁_ss
  obtain ⟨eK₁, heK₁⟩ :=
    (isPreabelianExact_iff_exists_iso c.β₁Left c.γ₁Left).mp (c.exact_β₁Left_γ₁Left hα)
  have hkerγ₁ : IsSemiStableKernel (kernel.ι c.γ₁Left) :=
    isSemiStableKernel_of_normalMono_iso_comp eK₁ heK₁ himβ₁
  exact ⟨hβ₁_strict, hkerγ₁⟩

private lemma isStrictMorphism_and_semiStable_γ₁Left [IsSemiAbelian 𝒜] (c : ExactCouple 𝒜)
    (hα : IsStrictMorphism c.α) (hγ : IsStrictMorphism c.γ)
    (hcβ : IsSemiStableCokernel (cokernel.π c.β)) :
    IsStrictMorphism c.γ₁Left ∧ IsSemiStableCokernel (cokernel.π c.β₁Left) := by
  obtain ⟨eC, heC⟩ := (isPreabelianCoexact_iff_exists_iso c.β c.γ).mp c.coexact_βγ
  have hcoimγ : IsSemiStableCokernel (Abelian.coimage.π c.γ) :=
    isSemiStableCokernel_of_comp_iso eC heC hcβ
  have : IsIso (Abelian.coimageImageComparison c.γ) := (isStrictMorphism_iff c.γ).mp hγ
  let pγ : c.E ⟶ Abelian.coimage c.γ := Abelian.coimage.π c.γ
  let iγ : Abelian.coimage c.γ ⟶ c.D :=
    Abelian.coimageImageComparison c.γ ≫ Abelian.image.ι c.γ
  have hfacγ : pγ ≫ iγ = c.γ := Abelian.coimage_image_factorisation c.γ
  have hiγ_nm : Nonempty (NormalMono iγ) := by
    let nm := normalMonoImageIota c.γ
    refine ⟨{ Z := nm.Z, g := nm.g, w := by simp [iγ, nm.w], isLimit := ?_ }⟩
    exact KernelFork.IsLimit.ofι _ _
      (fun {W} u hu ↦ nm.isLimit.lift (KernelFork.ofι u hu) ≫
        inv (Abelian.coimageImageComparison c.γ))
      (fun {W} u hu ↦ by
        rw [Category.assoc, IsIso.inv_hom_id_assoc]
        exact nm.isLimit.fac (KernelFork.ofι u hu) WalkingParallelPair.zero)
      (fun {W} u hu m hm ↦ by
        rw [← cancel_mono (Abelian.coimageImageComparison c.γ), Category.assoc,
          IsIso.inv_hom_id, Category.comp_id]
        exact nm.isLimit.uniq (KernelFork.ofι u hu) (m ≫ Abelian.coimageImageComparison c.γ)
          (fun j ↦ by
            cases j with
            | zero => simpa [iγ, Category.assoc] using hm
            | one =>
              dsimp [KernelFork.ofι]
              rw [Category.assoc, nm.w, comp_zero, hu, comp_zero]))
  let P : 𝒜 := pullback iγ c.ρ
  let ρP : P ⟶ Abelian.coimage c.γ := pullback.fst iγ c.ρ
  let i' : P ⟶ c.D₁ := pullback.snd iγ c.ρ
  have sq₂ : IsPullback ρP i' iγ c.ρ := IsPullback.of_hasPullback iγ c.ρ
  let p' : c.Eρ ⟶ P := pullback.lift (c.ρ' ≫ pγ) c.γ' (by
    rw [Category.assoc, hfacγ, c.ρ'_comp_γ])
  have hp'ρP : p' ≫ ρP = c.ρ' ≫ pγ := pullback.lift_fst _ _ _
  have hp'i' : p' ≫ i' = c.γ' := pullback.lift_snd _ _ _
  have sq_outer : IsPullback c.ρ' (p' ≫ i') (pγ ≫ iγ) c.ρ := by
    simpa only [hp'i', hfacγ] using c.isPullback_left
  have sq₁ : IsPullback c.ρ' p' pγ ρP :=
    (IsPullback.of_right sq_outer.flip hp'ρP sq₂.flip).flip
  have hp'_ss : IsSemiStableCokernel p' := hcoimγ.of_isPullback sq₁
  have hp'_ne : Nonempty (NormalEpi p') := ((isSemiStableCokernel_iff p').mp hp'_ss).1
  have hi'_nm : Nonempty (NormalMono i') := nonempty_normalMono_snd_of_isPullback sq₂ hiγ_nm
  have hγ'_strict : IsStrictMorphism c.γ' :=
    (isStrictMorphism_iff_exists_normalEpi_normalMono c.γ').mpr
      ⟨P, p', i', hp'_ne, hi'_nm, hp'i'⟩
  have hγ₁_strict : IsStrictMorphism c.γ₁Left :=
    IsStrictMorphism.of_normalEpi_comp (c.nonempty_normalEpi_σ' hα)
      (by simpa [c.σ'_comp_γ₁Left] using hγ'_strict)
  obtain ⟨np'⟩ := hp'_ne
  obtain ⟨ni'⟩ := hi'_nm
  have : Mono i' := inferInstance
  let eC' : Abelian.coimage c.γ' ≅ P := coimageIsoOfNormalEpiMonoFactorisation p' i' np' hp'i'
  have heC' : Abelian.coimage.π c.γ' ≫ eC'.hom = p' :=
    coimage_π_comp_coimageIsoOfNormalEpiMonoFactorisation_hom p' i' np' hp'i'
  have hcoimγ' : IsSemiStableCokernel (Abelian.coimage.π c.γ') :=
    isSemiStableCokernel_of_comp_iso eC'.symm
      (by rw [Iso.symm_hom, Iso.comp_inv_eq, heC']) hp'_ss
  let e3 : Abelian.coimage (c.σ' ≫ c.γ₁Left) ≅ Abelian.coimage c.γ₁Left :=
    coimageNormalEpiCompIso (c.nonempty_normalEpi_σ' hα) c.γ₁Left
  have he3 : Abelian.coimage.π (c.σ' ≫ c.γ₁Left) ≫ e3.hom = c.σ' ≫ Abelian.coimage.π c.γ₁Left :=
    coimage_π_comp_coimageNormalEpiCompIso_hom (c.nonempty_normalEpi_σ' hα) c.γ₁Left
  let e3' : Abelian.coimage c.γ' ≅ Abelian.coimage c.γ₁Left :=
    eqToIso (congrArg (fun f : c.Eρ ⟶ c.D₁ ↦ Abelian.coimage f) c.σ'_comp_γ₁Left.symm) ≪≫ e3
  have he3' : Abelian.coimage.π c.γ' ≫ e3'.hom = c.σ' ≫ Abelian.coimage.π c.γ₁Left := by
    have hpi : ∀ {f g : c.Eρ ⟶ c.D₁} (h : f = g),
        Abelian.coimage.π f ≫
          (eqToIso (congrArg (fun t : c.Eρ ⟶ c.D₁ ↦ Abelian.coimage t) h)).hom =
          Abelian.coimage.π g := by
      rintro f _ rfl; simp
    rw [Iso.trans_hom, reassoc_of% (hpi c.σ'_comp_γ₁Left.symm), he3]
  have hcomp_ss : IsSemiStableCokernel (c.σ' ≫ Abelian.coimage.π c.γ₁Left) :=
    isSemiStableCokernel_of_comp_iso e3' he3' hcoimγ'
  have hcoimγ₁ : IsSemiStableCokernel (Abelian.coimage.π c.γ₁Left) :=
    IsSemiStableCokernel.of_normalEpi_comp (c.nonempty_normalEpi_σ' hα)
      ⟨normalEpiCoimagePi c.γ₁Left⟩ hcomp_ss
  obtain ⟨eC₁, heC₁⟩ := (isPreabelianCoexact_iff_exists_iso c.β₁Left c.γ₁Left).mp <|
    (isPreabelianExact_iff_isPreabelianCoexact _ _).mp (c.exact_β₁Left_γ₁Left hα)
  have hcokβ₁ : IsSemiStableCokernel (cokernel.π c.β₁Left) :=
    isSemiStableCokernel_of_comp_iso eC₁.symm
      (by rw [Iso.symm_hom, Iso.comp_inv_eq, heC₁]) hcoimγ₁
  exact ⟨hγ₁_strict, hcokβ₁⟩

/-- Preservation of `IsIterablyDerivable` under left derivation (decreasing depth by 1). -/
theorem isIterablyDerivable_leftDerived [IsSemiAbelian 𝒜] {n : ℕ} (c : ExactCouple 𝒜)
    (h : c.IsIterablyDerivable (n + 1)) :
    have h' := (c.isIterablyDerivable_iff (n + 1)).mp h
    have hα : IsStrictMorphism c.α := by
      simpa [endPow_one] using h'.2.2.2.2 1 (le_refl 1) (Nat.succ_le_succ (Nat.zero_le n))
    (c.leftDerived hα h'.1 h'.2.1).IsIterablyDerivable n := by
  have h' := (c.isIterablyDerivable_iff (n + 1)).mp h
  have hα : IsStrictMorphism c.α := by
    simpa [endPow_one] using h'.2.2.2.2 1 (le_refl 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hβ₁ := c.isStrictMorphism_and_semiStable_β₁Left hα h'.1 h'.2.2.1
  have hγ₁ := c.isStrictMorphism_and_semiStable_γ₁Left hα h'.2.1 h'.2.2.2.1
  rw [isIterablyDerivable_iff]
  refine ⟨hβ₁.1, hγ₁.1, hβ₁.2, hγ₁.2, fun k hk1 hkn ↦ ?_⟩
  have hpow : IsStrictMorphism (endPow c.α (k + 1)) :=
    h'.2.2.2.2 (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ hkn)
  rw [← c.σ_comp_α₁_pow_comp_ρ k hk1] at hpow
  exact (hpow.of_normalEpi_comp (c.nonempty_normalEpi_σ hα)).of_comp_normalMono
    c.nonempty_normalMono_ρ

/-- Preservation of `IsIterablyDerivable` under right derivation (decreasing depth by 1). -/
theorem isIterablyDerivable_rightDerived [IsSemiAbelian 𝒜] {n : ℕ} (c : ExactCouple 𝒜)
    (h : c.IsIterablyDerivable (n + 1)) :
    have h' := (c.isIterablyDerivable_iff (n + 1)).mp h
    have hα : IsStrictMorphism c.α := by
      simpa [endPow_one] using h'.2.2.2.2 1 (le_refl 1) (Nat.succ_le_succ (Nat.zero_le n))
    (c.rightDerived hα h'.1 h'.2.1).IsIterablyDerivable n := by
  have h' := (c.isIterablyDerivable_iff (n + 1)).mp h
  have hα : IsStrictMorphism c.α := by
    simpa [endPow_one] using h'.2.2.2.2 1 (le_refl 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hop : c.op.IsIterablyDerivable (n + 1) := (c.isIterablyDerivable_op_iff (n + 1)).mpr h
  have hL := (isIterablyDerivable_iff n _).mp (c.op.isIterablyDerivable_leftDerived hop)
  have hβ_strict : IsStrictMorphism c.β₁Right := by
    rw [← isStrictMorphism_op_iff]
    exact hL.2.1.of_arrowIso (Arrow.isoMk (c.E₁LeftOpIso hα) (c.D₁OpIso hα)
      (c.E₁LeftOpIso_hom_comp_β₁Right_op hα))
  have hγ_strict : IsStrictMorphism c.γ₁Right := by
    rw [← isStrictMorphism_op_iff]
    exact hL.1.of_arrowIso (Arrow.isoMk (c.D₁OpIso hα) (c.E₁LeftOpIso hα)
      (c.β₁Left_op_comp_E₁LeftOpIso_hom hα).symm)
  have hkerγ : IsSemiStableKernel (kernel.ι c.γ₁Right) := by
    rw [isSemiStableKernel_iff_isSemiStableCokernel_op]
    have hss : IsSemiStableCokernel (cokernel.π c.op.β₁Left) := hL.2.2.2.1
    have hcolim : IsColimit (CokernelCofork.ofπ (f := c.γ₁Right.op)
        ((c.E₁LeftOpIso hα).inv ≫ cokernel.π c.op.β₁Left) (by
          rw [← cancel_epi (c.D₁OpIso hα).hom, comp_zero, ← Category.assoc,
            ← c.β₁Left_op_comp_E₁LeftOpIso_hom hα, Category.assoc, Iso.hom_inv_id_assoc,
            cokernel.condition])) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun {W} u hu ↦ cokernel.desc c.op.β₁Left ((c.E₁LeftOpIso hα).hom ≫ u) (by
          rw [c.β₁Left_op_comp_E₁LeftOpIso_hom_assoc hα, hu, comp_zero]))
        (fun {W} u hu ↦ by rw [Category.assoc, cokernel.π_desc, Iso.inv_hom_id_assoc])
        (fun {W} u hu m hm ↦ by
          rw [← cancel_epi (cokernel.π c.op.β₁Left), cokernel.π_desc,
            ← cancel_epi (c.E₁LeftOpIso hα).inv, ← Category.assoc, ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp]
          exact hm)
    let eC : cokernel c.op.β₁Left ≅ cokernel c.γ₁Right.op :=
      IsColimit.coconePointUniqueUpToIso hcolim (colimit.isColimit _)
    have heC : (c.E₁LeftOpIso hα).inv ≫ cokernel.π c.op.β₁Left ≫ eC.hom =
        cokernel.π c.γ₁Right.op := by
      rw [← Category.assoc]
      exact IsColimit.comp_coconePointUniqueUpToIso_hom hcolim (colimit.isColimit _)
        WalkingParallelPair.one
    have hcok_op : IsSemiStableCokernel (cokernel.π c.γ₁Right.op) :=
      isSemiStableCokernel_of_arrowIso
        (Arrow.isoMk (c.E₁LeftOpIso hα) eC (by
          change (c.E₁LeftOpIso hα).hom ≫ cokernel.π c.γ₁Right.op =
            cokernel.π c.op.β₁Left ≫ eC.hom
          rw [← heC, Iso.hom_inv_id_assoc])) hss
    exact isSemiStableCokernel_of_comp_iso (cokernelOpIso c.γ₁Right)
      (cokernel_π_comp_cokernelOpIso_hom c.γ₁Right) hcok_op
  have hcokβ : IsSemiStableCokernel (cokernel.π c.β₁Right) := by
    rw [isSemiStableCokernel_iff_isSemiStableKernel_op]
    have hss : IsSemiStableKernel (kernel.ι c.op.γ₁Left) := hL.2.2.1
    have hlim : IsLimit (KernelFork.ofι (f := c.β₁Right.op)
        (kernel.ι c.op.γ₁Left ≫ (c.E₁LeftOpIso hα).hom) (by
          rw [Category.assoc, c.E₁LeftOpIso_hom_comp_β₁Right_op hα, kernel.condition_assoc,
            zero_comp])) :=
      KernelFork.IsLimit.ofι _ _
        (fun {W} u hu ↦ kernel.lift c.op.γ₁Left (u ≫ (c.E₁LeftOpIso hα).inv) (by
          rw [← cancel_mono (c.D₁OpIso hα).hom, zero_comp, Category.assoc, Category.assoc,
            ← c.E₁LeftOpIso_hom_comp_β₁Right_op hα, Iso.inv_hom_id_assoc, hu]))
        (fun {W} u hu ↦ by rw [← Category.assoc, kernel.lift_ι, Category.assoc, Iso.inv_hom_id,
          Category.comp_id])
        (fun {W} u hu m hm ↦ by
          rw [← cancel_mono (kernel.ι c.op.γ₁Left), kernel.lift_ι,
            ← cancel_mono (c.E₁LeftOpIso hα).hom, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
          exact hm)
    let eK : kernel c.op.γ₁Left ≅ kernel c.β₁Right.op :=
      IsLimit.conePointUniqueUpToIso hlim (limit.isLimit _)
    have heK : eK.hom ≫ kernel.ι c.β₁Right.op =
        kernel.ι c.op.γ₁Left ≫ (c.E₁LeftOpIso hα).hom :=
      IsLimit.conePointUniqueUpToIso_hom_comp hlim (limit.isLimit _) WalkingParallelPair.zero
    have hker_op : IsSemiStableKernel (kernel.ι c.β₁Right.op) :=
      isSemiStableKernel_of_arrowIso
        (Arrow.isoMk eK (c.E₁LeftOpIso hα) heK) hss
    exact isSemiStableKernel_of_normalMono_iso_comp (kernelOpIso c.β₁Right)
      (kernelOpIso_hom_comp_op_cokernel_π c.β₁Right) hker_op
  rw [isIterablyDerivable_iff]
  refine ⟨hβ_strict, hγ_strict, hkerγ, hcokβ, fun k hk1 hkn ↦ ?_⟩
  have hpow : IsStrictMorphism (endPow c.α (k + 1)) :=
    h'.2.2.2.2 (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ hkn)
  rw [← c.σ_comp_α₁_pow_comp_ρ k hk1] at hpow
  exact (hpow.of_normalEpi_comp (c.nonempty_normalEpi_σ hα)).of_comp_normalMono
    c.nonempty_normalMono_ρ

/-- Predicate asserting that every internal node of a complete full binary tree of exact couples
has its left and right children equal to the left and right Eckmann–Hilton derived exact couples
of its parent. -/
def IsDerivedCoupleTree [IsSemiAbelian 𝒜] :
    ∀ {n : ℕ}, FullBinaryTree (ExactCouple 𝒜) n → Prop
  | 0, .leaf _ => True
  | _ + 1, .node c l r =>
    ∃ (hα : IsStrictMorphism c.α) (hβ : IsStrictMorphism c.β) (hγ : IsStrictMorphism c.γ),
      l.root = c.leftDerived hα hβ hγ ∧
      r.root = c.rightDerived hα hβ hγ ∧
      IsDerivedCoupleTree l ∧
      IsDerivedCoupleTree r

/-- Recursive construction of the complete full binary tree of depth `n` of iterated
Eckmann–Hilton derived exact couples. -/
def derivedCoupleTree [IsSemiAbelian 𝒜] :
    ∀ (n : ℕ) (c : ExactCouple 𝒜), c.IsIterablyDerivable n → FullBinaryTree (ExactCouple 𝒜) n
  | 0, c, _ => .leaf c
  | n + 1, c, h =>
    have h' := (c.isIterablyDerivable_iff (n + 1)).mp h
    have hα : IsStrictMorphism c.α := by
      simpa [endPow_one] using h'.2.2.2.2 1 (le_refl 1) (Nat.succ_le_succ (Nat.zero_le n))
    .node c
      (derivedCoupleTree n (c.leftDerived hα h'.1 h'.2.1) (c.isIterablyDerivable_leftDerived h))
      (derivedCoupleTree n (c.rightDerived hα h'.1 h'.2.1) (c.isIterablyDerivable_rightDerived h))

/-- The root of `derivedCoupleTree n c h` is `c`. -/
@[simp]
theorem derivedCoupleTree_root [IsSemiAbelian 𝒜] :
    ∀ (n : ℕ) (c : ExactCouple 𝒜) (h : c.IsIterablyDerivable n),
      (derivedCoupleTree n c h).root = c
  | 0, _, _ => by rfl
  | _ + 1, _, _ => by rfl

/-- Every internal node of `derivedCoupleTree n c h` has its left and right children given by
the left and right Eckmann–Hilton derived exact couples. -/
theorem isDerivedCoupleTree_derivedCoupleTree [IsSemiAbelian 𝒜] :
    ∀ (n : ℕ) (c : ExactCouple 𝒜) (h : c.IsIterablyDerivable n),
      IsDerivedCoupleTree (derivedCoupleTree n c h)
  | 0, _, _ => trivial
  | n + 1, c, h =>
    have h' := (c.isIterablyDerivable_iff (n + 1)).mp h
    have hα : IsStrictMorphism c.α := by
      simpa [endPow_one] using h'.2.2.2.2 1 (le_refl 1) (Nat.succ_le_succ (Nat.zero_le n))
    ⟨hα, h'.1, h'.2.1,
      derivedCoupleTree_root n _ _,
      derivedCoupleTree_root n _ _,
      isDerivedCoupleTree_derivedCoupleTree n _ _,
      isDerivedCoupleTree_derivedCoupleTree n _ _⟩

end ExactCouple

/-- **Theorem 4.2 (`\label{THM-2}`, `[KW2, Theorem 2]`)**:
In a semi-abelian category, if `β` and `γ` are strict, `ker γ` and `cok β` are semi-stable, and
`α^k` is strict for `1 ≤ k ≤ n`, then the Eckmann–Hilton derivation process can be performed `n`
times, producing a complete full binary tree of depth `n` of exact couples rooted at `c`. -/
theorem thm_4_2 {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]
    [IsSemiAbelian 𝒜] (n : ℕ) (c : ExactCouple 𝒜)
    (hβ : IsStrictMorphism c.β) (hγ : IsStrictMorphism c.γ)
    (hkγ : IsSemiStableKernel (kernel.ι c.γ))
    (hcβ : IsSemiStableCokernel (cokernel.π c.β))
    (hαk : ∀ k : ℕ, 1 ≤ k → k ≤ n → IsStrictMorphism (ExactCouple.endPow c.α k)) :
    ∃ T : FullBinaryTree (ExactCouple 𝒜) n,
      T.root = c ∧ ExactCouple.IsDerivedCoupleTree T ∧ T.leafCount = 2 ^ n := by
  have h : c.IsIterablyDerivable n :=
    (c.isIterablyDerivable_iff n).mpr ⟨hβ, hγ, hkγ, hcβ, hαk⟩
  refine ⟨ExactCouple.derivedCoupleTree n c h,
    ExactCouple.derivedCoupleTree_root n c h,
    ExactCouple.isDerivedCoupleTree_derivedCoupleTree n c h,
    FullBinaryTree.leafCount_eq _⟩

/-! ### Non-vacuity witnesses on the non-abelian quasi-abelian category `TorsionFreeAb` -/

section NonVacuityWitnesses

private def isKernel_biprod_inl_snd {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]
    [HasBinaryBiproducts 𝒜] (X Y : 𝒜) :
    IsLimit (KernelFork.ofι (biprod.inl : X ⟶ X ⊞ Y) biprod.inl_snd) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} u _ ↦ u ≫ biprod.fst)
    (fun {W} u hu ↦ by
      apply biprod.hom_ext
      · simp
      · simp [hu])
    (fun {W} u _ m hm ↦ by
      rw [← hm, Category.assoc, biprod.inl_fst, Category.comp_id])

private def isKernel_biprod_inr_fst {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]
    [HasBinaryBiproducts 𝒜] (X Y : 𝒜) :
    IsLimit (KernelFork.ofι (biprod.inr : Y ⟶ X ⊞ Y) biprod.inr_fst) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} u _ ↦ u ≫ biprod.snd)
    (fun {W} u hu ↦ by
      apply biprod.hom_ext
      · simp [hu]
      · simp)
    (fun {W} u _ m hm ↦ by
      rw [← hm, Category.assoc, biprod.inr_snd, Category.comp_id])

private def isCokernel_biprod_inr_fst {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]
    [HasBinaryBiproducts 𝒜] (X Y : 𝒜) :
    IsColimit (CokernelCofork.ofπ (biprod.fst : X ⊞ Y ⟶ X) biprod.inr_fst) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} u _ ↦ biprod.inl ≫ u)
    (fun {W} u hu ↦ by
      apply biprod.hom_ext'
      · simp
      · simp [hu])
    (fun {W} u _ m hm ↦ by
      rw [← hm, ← Category.assoc, biprod.inl_fst, Category.id_comp])

private def isCokernel_biprod_inl_snd {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]
    [HasBinaryBiproducts 𝒜] (X Y : 𝒜) :
    IsColimit (CokernelCofork.ofπ (biprod.snd : X ⊞ Y ⟶ Y) biprod.inl_snd) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} u _ ↦ biprod.inr ≫ u)
    (fun {W} u hu ↦ by
      apply biprod.hom_ext'
      · simp [hu]
      · simp)
    (fun {W} u _ m hm ↦ by
      rw [← hm, ← Category.assoc, biprod.inr_snd, Category.id_comp])

private lemma isPreabelianExact_zero_comp_mono {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]
    [IsPreabelian 𝒜] {X Y Z : 𝒜} (g : Y ⟶ Z) [Mono g] :
    IsPreabelianExact (0 : X ⟶ Y) g := by
  have hlim : IsLimit (KernelFork.ofι (0 : (0 : 𝒜) ⟶ Y)
      (zero_comp : (0 : (0 : 𝒜) ⟶ Y) ≫ g = 0)) :=
    KernelFork.IsLimit.ofι _ _
      (fun {W} _ _ ↦ 0)
      (fun {W} u hu ↦ by
        apply (cancel_mono g).mp
        simpa using hu.symm)
      (fun {W} _ _ m _ ↦ (isZero_zero 𝒜).eq_of_tgt _ _)
  exact isPreabelianExact_of_epi_comp_kernel (0 : X ⟶ 0) (0 : (0 : 𝒜) ⟶ Y)
    (zero_comp : (0 : (0 : 𝒜) ⟶ Y) ≫ g = 0) hlim (by simp)

private lemma isPreabelianExact_epi_comp_zero {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]
    [IsPreabelian 𝒜] {X Y Z : 𝒜} (f : X ⟶ Y) [Epi f] :
    IsPreabelianExact f (0 : Y ⟶ Z) := by
  have hlim : IsLimit (KernelFork.ofι (𝟙 Y) (by simp : 𝟙 Y ≫ (0 : Y ⟶ Z) = 0)) :=
    KernelFork.IsLimit.ofι _ _
      (fun {W} u _ ↦ u)
      (fun {W} _ _ ↦ Category.comp_id _)
      (fun {W} _ _ m hm ↦ by simpa using hm)
  exact isPreabelianExact_of_epi_comp_kernel f (𝟙 Y) (by simp) hlim (Category.comp_id f)

private lemma isPreabelianExact_biprod_inl_snd {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]
    [IsPreabelian 𝒜] (X Y : 𝒜) :
    IsPreabelianExact (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y) := by
  have : Epi (𝟙 X) := inferInstance
  exact isPreabelianExact_of_epi_comp_kernel (𝟙 X) biprod.inl biprod.inl_snd
    (isKernel_biprod_inl_snd X Y) (Category.id_comp _)

private lemma isPreabelianExact_biprod_inr_fst {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]
    [IsPreabelian 𝒜] (X Y : 𝒜) :
    IsPreabelianExact (biprod.inr : Y ⟶ X ⊞ Y) (biprod.fst : X ⊞ Y ⟶ X) := by
  have : Epi (𝟙 Y) := inferInstance
  exact isPreabelianExact_of_epi_comp_kernel (𝟙 Y) biprod.inr biprod.inr_fst
    (isKernel_biprod_inr_fst X Y) (Category.id_comp _)

private lemma isStrictMorphism_zero {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]
    [IsPreabelian 𝒜] (X Y : 𝒜) : IsStrictMorphism (0 : X ⟶ Y) := by
  rw [isStrictMorphism_iff_exists_normalEpi_normalMono]
  refine ⟨0, 0, 0,
    ⟨{ W := X, g := 𝟙 X, w := by simp
       isColimit := CokernelCofork.IsColimit.ofπ _ _
         (fun {W} _ _ ↦ 0)
         (fun {W} u hu ↦ by simpa using hu.symm)
         (fun {W} _ _ m _ ↦ (isZero_zero 𝒜).eq_of_src _ _) }⟩,
    ⟨{ Z := Y, g := 𝟙 Y, w := by simp
       isLimit := KernelFork.IsLimit.ofι _ _
         (fun {W} _ _ ↦ 0)
         (fun {W} u hu ↦ by simpa using hu.symm)
         (fun {W} _ _ m _ ↦ (isZero_zero 𝒜).eq_of_tgt _ _) }⟩,
    by simp⟩

/-- A nontrivial strict exact couple `(ℤ ⊞ ℤ, ℤ ⊞ ℤ, fst ≫ inr, fst ≫ inl, snd ≫ inr)` in the
non-abelian quasi-abelian category `TorsionFreeAb`, witnessing Theorems 4.1 and 4.2 for every
depth `n`. -/
def torsionFreeStrictCouple : ExactCouple TorsionFreeAb where
  D := torsionFreeInt ⊞ torsionFreeInt
  E := torsionFreeInt ⊞ torsionFreeInt
  α := biprod.fst ≫ biprod.inr
  β := biprod.fst ≫ biprod.inl
  γ := biprod.snd ≫ biprod.inr
  exact_αβ := by
    let p : torsionFreeInt ⊞ torsionFreeInt ⟶ torsionFreeInt := biprod.fst
    let i : torsionFreeInt ⟶ torsionFreeInt ⊞ torsionFreeInt := biprod.inr
    let j : torsionFreeInt ⟶ torsionFreeInt ⊞ torsionFreeInt := biprod.inl
    have h1 : IsPreabelianExact i p :=
      isPreabelianExact_biprod_inr_fst torsionFreeInt torsionFreeInt
    have h2 : IsPreabelianExact (p ≫ i) p :=
      (isPreabelianExact_iff_isPreabelianCoexact _ _).mpr <|
        (isPreabelianCoexact_epi_comp_iff p i p).mpr <|
          (isPreabelianExact_iff_isPreabelianCoexact _ _).mp h1
    exact (isPreabelianExact_comp_mono_iff (p ≫ i) p j).mpr h2
  exact_βγ := by
    let p : torsionFreeInt ⊞ torsionFreeInt ⟶ torsionFreeInt := biprod.fst
    let q : torsionFreeInt ⊞ torsionFreeInt ⟶ torsionFreeInt := biprod.snd
    let j : torsionFreeInt ⟶ torsionFreeInt ⊞ torsionFreeInt := biprod.inl
    let i : torsionFreeInt ⟶ torsionFreeInt ⊞ torsionFreeInt := biprod.inr
    have h1 : IsPreabelianExact j q :=
      isPreabelianExact_biprod_inl_snd torsionFreeInt torsionFreeInt
    have h2 : IsPreabelianExact (p ≫ j) q :=
      (isPreabelianExact_iff_isPreabelianCoexact _ _).mpr <|
        (isPreabelianCoexact_epi_comp_iff p j q).mpr <|
          (isPreabelianExact_iff_isPreabelianCoexact _ _).mp h1
    exact (isPreabelianExact_comp_mono_iff (p ≫ j) q i).mpr h2
  exact_γα := by
    let p : torsionFreeInt ⊞ torsionFreeInt ⟶ torsionFreeInt := biprod.fst
    let q : torsionFreeInt ⊞ torsionFreeInt ⟶ torsionFreeInt := biprod.snd
    let i : torsionFreeInt ⟶ torsionFreeInt ⊞ torsionFreeInt := biprod.inr
    have h1 : IsPreabelianExact i p :=
      isPreabelianExact_biprod_inr_fst torsionFreeInt torsionFreeInt
    have h2 : IsPreabelianExact (q ≫ i) p :=
      (isPreabelianExact_iff_isPreabelianCoexact _ _).mpr <|
        (isPreabelianCoexact_epi_comp_iff q i p).mpr <|
          (isPreabelianExact_iff_isPreabelianCoexact _ _).mp h1
    exact (isPreabelianExact_comp_mono_iff (q ≫ i) p i).mpr h2

/-- `torsionFreeStrictCouple` satisfies all hypotheses of Theorem 4.2 for every depth `n`,
producing a complete full binary tree of exact couples of depth `n` in the non-abelian
quasi-abelian category `TorsionFreeAb`. -/
theorem torsionFreeStrictCouple_isIterablyDerivable (n : ℕ) :
    torsionFreeStrictCouple.IsIterablyDerivable n := by
  have hfst_ne : Nonempty (NormalEpi
      (biprod.fst : torsionFreeInt ⊞ torsionFreeInt ⟶ torsionFreeInt)) :=
    ⟨{ W := torsionFreeInt, g := biprod.inr, w := biprod.inr_fst
       isColimit := isCokernel_biprod_inr_fst torsionFreeInt torsionFreeInt }⟩
  have hsnd_ne : Nonempty (NormalEpi
      (biprod.snd : torsionFreeInt ⊞ torsionFreeInt ⟶ torsionFreeInt)) :=
    ⟨{ W := torsionFreeInt, g := biprod.inl, w := biprod.inl_snd
       isColimit := isCokernel_biprod_inl_snd torsionFreeInt torsionFreeInt }⟩
  have hinl_nm : Nonempty (NormalMono
      (biprod.inl : torsionFreeInt ⟶ torsionFreeInt ⊞ torsionFreeInt)) :=
    ⟨{ Z := torsionFreeInt, g := biprod.snd, w := biprod.inl_snd
       isLimit := isKernel_biprod_inl_snd torsionFreeInt torsionFreeInt }⟩
  have hinr_nm : Nonempty (NormalMono
      (biprod.inr : torsionFreeInt ⟶ torsionFreeInt ⊞ torsionFreeInt)) :=
    ⟨{ Z := torsionFreeInt, g := biprod.fst, w := biprod.inr_fst
       isLimit := isKernel_biprod_inr_fst torsionFreeInt torsionFreeInt }⟩
  have hα : IsStrictMorphism torsionFreeStrictCouple.α :=
    (isStrictMorphism_iff_exists_normalEpi_normalMono _).mpr
      ⟨torsionFreeInt, biprod.fst, biprod.inr, hfst_ne, hinr_nm, rfl⟩
  have hβ : IsStrictMorphism torsionFreeStrictCouple.β :=
    (isStrictMorphism_iff_exists_normalEpi_normalMono _).mpr
      ⟨torsionFreeInt, biprod.fst, biprod.inl, hfst_ne, hinl_nm, rfl⟩
  have hγ : IsStrictMorphism torsionFreeStrictCouple.γ :=
    (isStrictMorphism_iff_exists_normalEpi_normalMono _).mpr
      ⟨torsionFreeInt, biprod.snd, biprod.inr, hsnd_ne, hinr_nm, rfl⟩
  have hkγ : IsSemiStableKernel (kernel.ι torsionFreeStrictCouple.γ) :=
    IsSemiStableKernel.of_isRightQuasiAbelian
      ⟨{ Z := torsionFreeStrictCouple.D, g := torsionFreeStrictCouple.γ,
         w := kernel.condition _, isLimit := kernelIsKernel _ }⟩
  have hcβ : IsSemiStableCokernel (cokernel.π torsionFreeStrictCouple.β) :=
    IsSemiStableCokernel.of_isLeftQuasiAbelian
      ⟨{ W := torsionFreeStrictCouple.D, g := torsionFreeStrictCouple.β,
         w := cokernel.condition _, isColimit := cokernelIsCokernel _ }⟩
  have hα2 : ExactCouple.endPow torsionFreeStrictCouple.α 2 = 0 := by
    rw [ExactCouple.endPow_succ, ExactCouple.endPow_one]
    change (biprod.fst ≫ biprod.inr) ≫ (biprod.fst ≫ biprod.inr) = 0
    rw [Category.assoc, biprod.inr_fst_assoc, zero_comp, comp_zero]
    rfl
  have hpow0 : ∀ m : ℕ, ExactCouple.endPow torsionFreeStrictCouple.α (2 + m) = 0 := by
    intro m
    induction m with
    | zero => exact hα2
    | succ m ih =>
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, ExactCouple.endPow_succ, ih, zero_comp]
  rw [ExactCouple.isIterablyDerivable_iff]
  refine ⟨hβ, hγ, hkγ, hcβ, fun k hk1 _ ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · simpa [ExactCouple.endPow_one] using hα
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk2
    rw [hpow0 m]
    exact isStrictMorphism_zero _ _

/-- The doubling endomorphism `𝟙 ℤ + 𝟙 ℤ` in `TorsionFreeAb` is a non-strict bimorphism. -/
private def twiceInt : torsionFreeInt ⟶ torsionFreeInt :=
  𝟙 torsionFreeInt + 𝟙 torsionFreeInt

private lemma mono_twiceInt : Mono twiceInt := by
  refine Preadditive.mono_of_cancel_zero _ fun {Z} f hf ↦ ?_
  have h2 : f + f = 0 := by simpa [twiceInt, Preadditive.comp_add] using hf
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : f.hom x + f.hom x = 0 := congrArg (fun g : Z ⟶ torsionFreeInt ↦ g.hom x) h2
  have htf : IsAddTorsionFree torsionFreeInt.obj :=
    (torsionFreeProperty_iff torsionFreeInt.obj).mp torsionFreeInt.property
  have hns : (2 : ℕ) • (f.hom x) = (2 : ℕ) • (0 : torsionFreeInt.obj) := by
    rw [two_nsmul, smul_zero]
    exact hx
  exact htf.hasUniqueDiv.nsmul_right_injective (by decide : (2 : ℕ) ≠ 0) hns

private lemma epi_twiceInt : Epi twiceInt := by
  refine Preadditive.epi_of_cancel_zero _ fun {Z} f hf ↦ ?_
  have h2 : f + f = 0 := by simpa [twiceInt, Preadditive.add_comp] using hf
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : f.hom x + f.hom x = 0 := congrArg (fun g : torsionFreeInt ⟶ Z ↦ g.hom x) h2
  have htf : IsAddTorsionFree Z.obj := (torsionFreeProperty_iff Z.obj).mp Z.property
  have hns : (2 : ℕ) • (f.hom x) = (2 : ℕ) • (0 : Z.obj) := by
    rw [two_nsmul, smul_zero]
    exact hx
  exact htf.hasUniqueDiv.nsmul_right_injective (by decide : (2 : ℕ) ≠ 0) hns

private lemma not_isIso_twiceInt : ¬ IsIso twiceInt := by
  intro h
  let e : torsionFreeInt.obj ≅ ModuleCat.of ℤ ℤ := eqToIso torsionFreeInt_obj
  let one : torsionFreeInt.obj := e.inv (1 : ℤ)
  have h1 : e.hom ((inv twiceInt ≫ twiceInt).hom one) = (1 : ℤ) := by
    rw [IsIso.inv_hom_id]
    change (e.inv ≫ e.hom) (1 : ℤ) = (1 : ℤ)
    rw [Iso.inv_hom_id]
    rfl
  have hadd : inv twiceInt ≫ twiceInt = inv twiceInt + inv twiceInt := by
    simp [twiceInt, Preadditive.comp_add]
  have h2 : e.hom ((inv twiceInt ≫ twiceInt).hom one) =
      e.hom ((inv twiceInt).hom one) + e.hom ((inv twiceInt).hom one) := by
    have hpt : (inv twiceInt ≫ twiceInt).hom one =
        (inv twiceInt).hom one + (inv twiceInt).hom one :=
      congrArg (fun g : torsionFreeInt ⟶ torsionFreeInt ↦ g.hom one) hadd
    rw [hpt, map_add]
  let a : ℤ := e.hom ((inv twiceInt).hom one)
  have h3 : (1 : ℤ) = a + a := h1.symm.trans h2
  omega

/-- An exact couple `(ℤ, ℤ ⊞ ℤ, 0, (𝟙 ℤ + 𝟙 ℤ) ≫ inl, snd)` in the non-abelian integral and
quasi-abelian category `TorsionFreeAb` whose `α` is strict while `β` is not strict, witnessing
Theorems 4.3 and 4.4 strictly beyond the hypotheses of Theorem 4.1. -/
def torsionFreeNonStrictCouple : ExactCouple TorsionFreeAb where
  D := torsionFreeInt
  E := torsionFreeInt ⊞ torsionFreeInt
  α := 0
  β := twiceInt ≫ biprod.inl
  γ := biprod.snd
  exact_αβ := by
    let j : torsionFreeInt ⟶ torsionFreeInt ⊞ torsionFreeInt := biprod.inl
    have : Mono twiceInt := mono_twiceInt
    have : Mono (twiceInt ≫ j) := mono_comp _ _
    exact isPreabelianExact_zero_comp_mono (twiceInt ≫ j)
  exact_βγ := by
    let j : torsionFreeInt ⟶ torsionFreeInt ⊞ torsionFreeInt := biprod.inl
    let q : torsionFreeInt ⊞ torsionFreeInt ⟶ torsionFreeInt := biprod.snd
    have : Epi twiceInt := epi_twiceInt
    exact (isPreabelianExact_iff_isPreabelianCoexact _ _).mpr <|
      (isPreabelianCoexact_epi_comp_iff twiceInt j q).mpr <|
        (isPreabelianExact_iff_isPreabelianCoexact _ _).mp
          (isPreabelianExact_biprod_inl_snd torsionFreeInt torsionFreeInt)
  exact_γα := by
    have : Epi (biprod.snd : torsionFreeInt ⊞ torsionFreeInt ⟶ torsionFreeInt) := inferInstance
    exact isPreabelianExact_epi_comp_zero _

/-- In `torsionFreeNonStrictCouple`, `α` is strict while `β` is not strict. -/
theorem torsionFreeNonStrictCouple_witness :
    IsStrictMorphism torsionFreeNonStrictCouple.α ∧
      ¬ IsStrictMorphism torsionFreeNonStrictCouple.β := by
  refine ⟨isStrictMorphism_zero _ _, fun hβ ↦ ?_⟩
  have hinl_nm : Nonempty (NormalMono
      (biprod.inl : torsionFreeInt ⟶ torsionFreeInt ⊞ torsionFreeInt)) :=
    ⟨{ Z := torsionFreeInt, g := biprod.snd, w := biprod.inl_snd
       isLimit := isKernel_biprod_inl_snd torsionFreeInt torsionFreeInt }⟩
  have htw : IsStrictMorphism twiceInt := hβ.of_comp_normalMono hinl_nm
  have : Mono twiceInt := mono_twiceInt
  have : Epi twiceInt := epi_twiceInt
  have : IsIso (Abelian.coimageImageComparison twiceInt) := (isStrictMorphism_iff twiceInt).mp htw
  have : Mono (Abelian.coimage.π twiceInt) := mono_of_mono_fac (Abelian.coimage.fac twiceInt)
  have : Epi (Abelian.image.ι twiceInt) := epi_of_epi_fac (Abelian.image.fac twiceInt)
  have : IsIso (Abelian.coimage.π twiceInt) :=
    isIso_of_mono_of_normalEpi (f := Abelian.coimage.π twiceInt) ⟨normalEpiCoimagePi twiceInt⟩
  have : IsIso (Abelian.image.ι twiceInt) :=
    isIso_of_epi_of_normalMono (f := Abelian.image.ι twiceInt) ⟨normalMonoImageIota twiceInt⟩
  have : IsIso twiceInt := by
    rw [← Abelian.coimage_image_factorisation twiceInt]
    infer_instance
  exact not_isIso_twiceInt inferInstance

end NonVacuityWitnesses

end

end

end Papers.arxiv_2606_21248
