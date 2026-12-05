module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2608_20152.ExpectationFormula
public import Papers.arxiv_2608_20152.Model

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProductMeasure

/-!
# The Generalized Random Access Problem: Information-Preserving Automorphisms

Formalizes under standard Lean axioms the information-preserving automorphism group `Aut_info(G)`,
the induced information-coordinate permutation subgroup `Π(G) ≤ S_k`, orbit-reduction formulas for
worst-case and average expected recovery times, and `m`-homogeneity uniformity and monotonicity
from Section 3.4 of Gruica, Petrillo, and Zullo, "The Generalized Random Access Problem for Linear
Codes" (`arXiv:2608.20152v1`).

## Main declarations

- **Information-preserving automorphisms**: `InfoAut`, `InfoAut.infoPerm`,
  `inducedInfoPermGroup`, `isRecoveringSet_image_infoPerm`, `alphaCount_image_infoPerm`,
  `expectedRecoveryTime_image_infoPerm`.
- **Orbit-reduction formulas**: `instMulActionInfoPermSubset`,
  `maxExpectedRecoveryTime_eq_sup_orbitQuotient`, `maxExpectedRecoveryTime_eq_sSup_orbitQuotient`,
  `avgExpectedRecoveryTime_eq_sum_orbitQuotient`, `maxExpectedRecoveryTime_eq_sup_orbitPartition`,
  `avgExpectedRecoveryTime_eq_sum_orbitPartition`, `exists_orbitPartition`.
- **Uniformity under `m`-homogeneity**: `expectedRecoveryTime_eq_of_isPretransitive`,
  `maxExpectedRecoveryTime_and_avgExpectedRecoveryTime_eq_of_isPretransitive`,
  `expectedRecoveryTime_le_of_isPretransitive`.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 3.4:
    - Proposition 3.9: `InfoAut`, `InfoAut.infoPerm`,
      `inducedInfoPermGroup`, `alphaCount_image_infoPerm`, `expectedRecoveryTime_image_infoPerm`.
    - Corollary 3.10:
      `maxExpectedRecoveryTime_eq_sup_orbitQuotient`,
      `maxExpectedRecoveryTime_eq_sSup_orbitQuotient`,
      `avgExpectedRecoveryTime_eq_sum_orbitQuotient`,
      `maxExpectedRecoveryTime_eq_sup_orbitPartition`,
      `avgExpectedRecoveryTime_eq_sum_orbitPartition`, `exists_orbitPartition`.
    - Corollary 3.11:
      `expectedRecoveryTime_eq_of_isPretransitive`,
      `maxExpectedRecoveryTime_and_avgExpectedRecoveryTime_eq_of_isPretransitive`,
      `expectedRecoveryTime_le_of_isPretransitive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_20152

open Finset Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

section Automorphisms
variable {F : Type*} [Field F] {k n : ℕ}

/-- The information-preserving automorphism group `Aut_info(G)` of a `k × n` matrix `G`,
consisting of pairs `(A, σ) ∈ GL_k(F) × S_n` such that `A` permutes the column lines of `G` via
`σ` and permutes the coordinate lines `⟨e_i⟩`. -/
@[ext]
structure InfoAut (G : Matrix (Fin k) (Fin n) F) where
  /-- Invertible row-transformation matrix `A ∈ GL_k(F)`. -/
  toGL : Matrix.GeneralLinearGroup (Fin k) F
  /-- Column permutation `σ ∈ S_n`. -/
  perm : Equiv.Perm (Fin n)
  /-- `A` maps each column `G.col j` to a nonzero scalar multiple of `G.col (σ j)`. -/
  col_equiv : ∀ j : Fin n,
    ∃ c : Fˣ, (toGL : Matrix (Fin k) (Fin k) F) *ᵥ G.col j = (c : F) • G.col (perm j)
  /-- `A` permutes the coordinate lines `⟨e_i⟩`. -/
  basis_equiv : ∃ π : Equiv.Perm (Fin k), ∀ i : Fin k,
    ∃ d : Fˣ, (toGL : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single i (1 : F) =
      (d : F) • Pi.single (π i) (1 : F)

/-- Extensionality characterization of `InfoAut G`. -/
theorem InfoAut.ext_iff' {G : Matrix (Fin k) (Fin n) F} (x y : InfoAut G) :
    x = y ↔ x.toGL = y.toGL ∧ x.perm = y.perm :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ InfoAut.ext h1 h2⟩

namespace InfoAut

private lemma gl_inv_mulVec {A : Matrix.GeneralLinearGroup (Fin k) F} {u v : Fin k → F}
    {c : Fˣ} (h : (A : Matrix (Fin k) (Fin k) F) *ᵥ u = (c : F) • v) :
    ((A⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F) *ᵥ v =
      ((c⁻¹ : Fˣ) : F) • u := by
  have h1 : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F) *ᵥ
      ((A : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F) *ᵥ u = u := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at h1
  rw [← h1, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, one_smul]

/-- Group structure on `InfoAut G` given by matrix multiplication in `GL_k(F)` and permutation
composition in `S_n`. -/
instance instGroup (G : Matrix (Fin k) (Fin n) F) : Group (InfoAut G) where
  mul x y :=
    { toGL := x.toGL * y.toGL, perm := x.perm * y.perm
      col_equiv := fun j ↦ by
        obtain ⟨c₁, hc₁⟩ := y.col_equiv j; obtain ⟨c₂, hc₂⟩ := x.col_equiv (y.perm j)
        exact ⟨c₁ * c₂, by rw [Units.val_mul, ← Matrix.mulVec_mulVec, hc₁, Matrix.mulVec_smul,
          hc₂, smul_smul, Units.val_mul, Equiv.Perm.mul_apply]⟩
      basis_equiv := by
        obtain ⟨π₁, hπ₁⟩ := y.basis_equiv; obtain ⟨π₂, hπ₂⟩ := x.basis_equiv
        refine ⟨π₂ * π₁, fun i ↦ ?_⟩
        obtain ⟨d₁, hd₁⟩ := hπ₁ i; obtain ⟨d₂, hd₂⟩ := hπ₂ (π₁ i)
        exact ⟨d₁ * d₂, by rw [Units.val_mul, ← Matrix.mulVec_mulVec, hd₁, Matrix.mulVec_smul,
          hd₂, smul_smul, Units.val_mul, Equiv.Perm.mul_apply]⟩ }
  one :=
    { toGL := 1, perm := 1, col_equiv := fun j ↦ ⟨1, by simp⟩
      basis_equiv := ⟨1, fun i ↦ ⟨1, by
        simp only [Units.val_one, one_smul, Equiv.Perm.one_apply, Matrix.one_mulVec]⟩⟩ }
  inv x :=
    { toGL := x.toGL⁻¹, perm := x.perm⁻¹
      col_equiv := fun j ↦ by
        obtain ⟨c, hc⟩ := x.col_equiv (x.perm⁻¹ j)
        rw [Equiv.Perm.inv_def, x.perm.apply_symm_apply, ← Equiv.Perm.inv_def] at hc
        exact ⟨c⁻¹, gl_inv_mulVec hc⟩
      basis_equiv := by
        obtain ⟨π, hπ⟩ := x.basis_equiv; refine ⟨π⁻¹, fun i ↦ ?_⟩
        obtain ⟨d, hd⟩ := hπ (π⁻¹ i)
        rw [Equiv.Perm.inv_def, π.apply_symm_apply, ← Equiv.Perm.inv_def] at hd
        exact ⟨d⁻¹, gl_inv_mulVec hd⟩ }
  mul_assoc x y z := by exact InfoAut.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul x := by exact InfoAut.ext (one_mul _) (one_mul _)
  mul_one x := by exact InfoAut.ext (mul_one _) (mul_one _)
  inv_mul_cancel x := by exact InfoAut.ext (inv_mul_cancel _) (inv_mul_cancel _)

@[simp] theorem one_toGL (G : Matrix (Fin k) (Fin n) F) : (1 : InfoAut G).toGL = 1 := rfl
@[simp] theorem one_perm (G : Matrix (Fin k) (Fin n) F) : (1 : InfoAut G).perm = 1 := rfl
@[simp] theorem mul_toGL {G : Matrix (Fin k) (Fin n) F} (x y : InfoAut G) :
    (x * y).toGL = x.toGL * y.toGL := rfl
@[simp] theorem mul_perm {G : Matrix (Fin k) (Fin n) F} (x y : InfoAut G) :
    (x * y).perm = x.perm * y.perm := rfl
@[simp] theorem inv_toGL {G : Matrix (Fin k) (Fin n) F} (x : InfoAut G) :
    x⁻¹.toGL = x.toGL⁻¹ := rfl
@[simp] theorem inv_perm {G : Matrix (Fin k) (Fin n) F} (x : InfoAut G) :
    x⁻¹.perm = x.perm⁻¹ := rfl

private lemma unique_basis_perm {G : Matrix (Fin k) (Fin n) F} (x : InfoAut G)
    {π₁ π₂ : Equiv.Perm (Fin k)}
    (h₁ : ∀ i : Fin k, ∃ d : Fˣ, (x.toGL : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single i (1 : F) =
      (d : F) • Pi.single (π₁ i) (1 : F))
    (h₂ : ∀ i : Fin k, ∃ d : Fˣ, (x.toGL : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single i (1 : F) =
      (d : F) • Pi.single (π₂ i) (1 : F)) : π₁ = π₂ := by
  ext i; obtain ⟨d₁, hd₁⟩ := h₁ i; obtain ⟨d₂, hd₂⟩ := h₂ i
  have heq : ((d₁ : F) • Pi.single (π₁ i) (1 : F) : Fin k → F) (π₁ i) =
      ((d₂ : F) • Pi.single (π₂ i) (1 : F) : Fin k → F) (π₁ i) := by rw [← hd₁, ← hd₂]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    ↓reduceIte] at heq
  by_contra hne
  have hne' : π₁ i ≠ π₂ i := fun h ↦ hne (congrArg Fin.val h)
  rw [ite_eq_right hne'] at heq; exact d₁.ne_zero heq

private theorem infoPerm_eq_iff_spec {G : Matrix (Fin k) (Fin n) F} (x : InfoAut G)
    (π : Equiv.Perm (Fin k)) :
    Classical.choose x.basis_equiv = π ↔
      ∀ i : Fin k, ∃ d : Fˣ, (x.toGL : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single i (1 : F) =
        (d : F) • Pi.single (π i) (1 : F) :=
  ⟨fun h ↦ h ▸ Classical.choose_spec x.basis_equiv,
    fun h ↦ unique_basis_perm x (Classical.choose_spec x.basis_equiv) h⟩

/-- The group homomorphism sending `(A, σ) ∈ Aut_info(G)` to the induced permutation `π ∈ S_k`
of the information coordinates. -/
noncomputable def infoPerm (G : Matrix (Fin k) (Fin n) F) :
    InfoAut G →* Equiv.Perm (Fin k) where
  toFun x := Classical.choose x.basis_equiv
  map_one' := by
    exact (infoPerm_eq_iff_spec (1 : InfoAut G) 1).mpr fun i ↦ ⟨1, by
      simp only [one_toGL, Units.val_one, one_smul, Equiv.Perm.one_apply, Matrix.one_mulVec]⟩
  map_mul' x y := by
    refine (infoPerm_eq_iff_spec (x * y)
      (Classical.choose x.basis_equiv * Classical.choose y.basis_equiv)).mpr fun i ↦ ?_
    obtain ⟨d₁, hd₁⟩ := Classical.choose_spec y.basis_equiv i
    obtain ⟨d₂, hd₂⟩ := Classical.choose_spec x.basis_equiv (Classical.choose y.basis_equiv i)
    exact ⟨d₁ * d₂, by rw [mul_toGL, Units.val_mul, ← Matrix.mulVec_mulVec, hd₁,
      Matrix.mulVec_smul, hd₂, smul_smul, Units.val_mul, Equiv.Perm.mul_apply]⟩

/-- Defining property of `InfoAut.infoPerm G x`. -/
theorem infoPerm_spec {G : Matrix (Fin k) (Fin n) F} (x : InfoAut G) (i : Fin k) :
    ∃ d : Fˣ, (x.toGL : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single i (1 : F) =
      (d : F) • Pi.single (infoPerm G x i) (1 : F) :=
  Classical.choose_spec x.basis_equiv i

/-- Uniqueness characterization of `InfoAut.infoPerm G x`. -/
theorem infoPerm_eq_iff {G : Matrix (Fin k) (Fin n) F} (x : InfoAut G) (π : Equiv.Perm (Fin k)) :
    infoPerm G x = π ↔
      ∀ i : Fin k, ∃ d : Fˣ, (x.toGL : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single i (1 : F) =
        (d : F) • Pi.single (π i) (1 : F) :=
  infoPerm_eq_iff_spec x π

/-- Projective characterization: `A` maps `⟨e_i⟩` to `⟨e_j⟩` iff `A *ᵥ e_i = d • e_j` for
some unit `d : Fˣ`. -/
theorem exists_unit_mulVec_single_eq_iff_submodule_map (A : Matrix.GeneralLinearGroup (Fin k) F)
    (i j : Fin k) :
    (∃ d : Fˣ, (A : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single i (1 : F) =
      (d : F) • Pi.single j (1 : F)) ↔
      Submodule.map (A : Matrix (Fin k) (Fin k) F).mulVecLin
        (fundamentalPoint (F := F) i).submodule = (fundamentalPoint (F := F) j).submodule := by
  rw [submodule_fundamentalPoint, submodule_fundamentalPoint, Submodule.map_span,
    Set.image_singleton, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨d, hd⟩; rw [hd]; exact Submodule.span_singleton_smul_eq d.isUnit _
  · intro h
    have hmem : Pi.single j (1 : F) ∈ F ∙ ((A : Matrix (Fin k) (Fin k) F) *ᵥ Pi.single i 1) := by
      rw [h]; exact Submodule.subset_span rfl
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact single_one_ne_zero j hc.symm
    refine ⟨(IsUnit.mk0 c hc0).unit⁻¹, ?_⟩
    rw [← hc, smul_smul]; simp [inv_mul_cancel₀ hc0]

end InfoAut

/-- The subgroup `Π(G) ≤ S_k` of information-coordinate permutations induced by `Aut_info(G)`. -/
noncomputable def inducedInfoPermGroup (G : Matrix (Fin k) (Fin n) F) :
    Subgroup (Equiv.Perm (Fin k)) :=
  (InfoAut.infoPerm G).range

/-- Definitional unfolding of `inducedInfoPermGroup`. -/
theorem inducedInfoPermGroup_def (G : Matrix (Fin k) (Fin n) F) :
    inducedInfoPermGroup G = (InfoAut.infoPerm G).range := rfl

/-- Membership in `inducedInfoPermGroup G`. -/
@[simp, grind =]
theorem mem_inducedInfoPermGroup (G : Matrix (Fin k) (Fin n) F) (π : Equiv.Perm (Fin k)) :
    π ∈ inducedInfoPermGroup G ↔ ∃ x : InfoAut G, InfoAut.infoPerm G x = π :=
  Iff.rfl

private noncomputable def glMulVecLinearEquiv (A : Matrix.GeneralLinearGroup (Fin k) F) :
    (Fin k → F) ≃ₗ[F] (Fin k → F) where
  toLinearMap := (A : Matrix (Fin k) (Fin k) F).mulVecLin
  invFun v := (A⁻¹ : Matrix (Fin k) (Fin k) F) *ᵥ v
  left_inv v := by simp [Matrix.mulVec_mulVec]
  right_inv v := by simp [Matrix.mulVec_mulVec]

/-- An automorphism `x : InfoAut G` maps `I`-recovering sets `S` bijectively to
`I.image (infoPerm G x)`-recovering sets `S.image x.perm`. -/
theorem isRecoveringSet_image_infoPerm {G : Matrix (Fin k) (Fin n) F} (x : InfoAut G)
    (I : Finset (Fin k)) (S : Finset (Fin n)) :
    IsRecoveringSet G I S ↔
      IsRecoveringSet G (I.image (InfoAut.infoPerm G x)) (S.image x.perm) := by
  let eA := glMulVecLinearEquiv x.toGL
  have himg : G.col '' ((S.image x.perm : Finset (Fin n)) : Set (Fin n)) =
      (fun j ↦ G.col (x.perm j)) '' (S : Set (Fin n)) := by
    rw [Finset.coe_image, Set.image_image]
  have hspan : Submodule.map eA.toLinearMap (Submodule.span F (G.col '' (S : Set (Fin n)))) =
      Submodule.span F (G.col '' ((S.image x.perm : Finset (Fin n)) : Set (Fin n))) := by
    rw [himg, Submodule.map_span, Set.image_image, Submodule.span_eq_iSup_of_singleton_spans,
      Submodule.span_eq_iSup_of_singleton_spans, iSup_image, iSup_image]
    refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
    obtain ⟨c, hc⟩ := x.col_equiv j
    change F ∙ eA (G.col j) = F ∙ G.col (x.perm j)
    have heAj : eA (G.col j) = (c : F) • G.col (x.perm j) := hc
    rw [heAj]; exact Submodule.span_singleton_smul_eq c.isUnit _
  rw [isRecoveringSet_iff, isRecoveringSet_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun i _ ↦ ?_
  have hmem : Pi.single i (1 : F) ∈ Submodule.span F (G.col '' (S : Set (Fin n))) ↔
      eA (Pi.single i (1 : F)) ∈
        Submodule.map eA.toLinearMap (Submodule.span F (G.col '' (S : Set (Fin n)))) := by
    have h := Submodule.mem_map_equiv (e := eA) (Submodule.span F (G.col '' (S : Set (Fin n))))
      (x := eA (Pi.single i (1 : F)))
    simp only [LinearEquiv.symm_apply_apply] at h; exact h.symm
  rw [hmem, hspan]
  obtain ⟨d, hd⟩ := InfoAut.infoPerm_spec x i
  have heAi : eA (Pi.single i (1 : F)) = (d : F) • Pi.single (InfoAut.infoPerm G x i) (1 : F) := hd
  rw [heAi]; exact ⟨fun h ↦ by simpa [smul_smul] using Submodule.smul_mem _ (d⁻¹ : F) h,
    fun h ↦ Submodule.smul_mem _ (d : F) h⟩

/-- Invariance of `alphaCount G I s` under `Π(G)` for any matrix `G`. -/
theorem alphaCount_image_infoPerm (G : Matrix (Fin k) (Fin n) F) {π : Equiv.Perm (Fin k)}
    (hπ : π ∈ inducedInfoPermGroup G) (I : Finset (Fin k)) (s : ℕ) :
    alphaCount G I s = alphaCount G (I.image π) s := by
  classical
  obtain ⟨x, rfl⟩ := (mem_inducedInfoPermGroup G π).mp hπ
  rw [alphaCount_def, alphaCount_def]
  refine Finset.card_bij (fun S _ ↦ S.image x.perm) (fun S hS ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.image_injective x.perm.injective h) (fun T hT ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    exact ⟨⟨Finset.subset_univ _, (Finset.card_image_of_injective S x.perm.injective).trans hS.1.2⟩,
      (isRecoveringSet_image_infoPerm x I S).mp hS.2⟩
  · rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨T.image x.perm.symm, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_image_of_injective T x.perm.symm.injective).trans hT.1.2⟩,
      ?_⟩, ?_⟩
    · rw [isRecoveringSet_image_infoPerm x I, Finset.image_image]
      simpa [Function.comp_def] using hT.2
    · rw [Finset.image_image]; simp [Function.comp_def]

private lemma map_perm_uniformFinMeasure (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (uniformFinMeasure n).map σ = uniformFinMeasure n := by
  ext s hs; have hmeas : Measurable (σ : Fin n → Fin n) := measurable_of_finite _
  rw [uniformFinMeasure_def, Measure.map_smul _ hmeas.aemeasurable, smul_apply, smul_apply,
    Measure.map_apply hmeas hs, Measure.count_apply (hs.preimage hmeas), Measure.count_apply hs,
    Set.encard_preimage_of_bijective σ.bijective]

private lemma map_comp_samplingMeasure (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (samplingMeasure n).map (fun ω : ℕ → Fin n ↦ σ ∘ ω) = samplingMeasure n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext s _; rw [Set.eq_empty_of_isEmpty s, measure_empty, measure_empty]
  · rw [samplingMeasure_def]
    change (Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure n).map (fun ω r ↦ σ (ω r)) =
      Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure n
    rw [@Measure.infinitePi_map_pi ℕ (fun _ ↦ Fin n) _ (fun _ ↦ uniformFinMeasure n)
      (fun _ ↦ isProbabilityMeasure_uniformFinMeasure hn) (fun _ ↦ Fin n) _
      (fun _ ↦ (σ : Fin n → Fin n)) (fun _ ↦ measurable_of_finite _)]
    simp_rw [map_perm_uniformFinMeasure n σ]

/-- Invariance of `expectedRecoveryTime G I` under `Π(G)` for any matrix `G`. -/
theorem expectedRecoveryTime_image_infoPerm (G : Matrix (Fin k) (Fin n) F)
    {π : Equiv.Perm (Fin k)} (hπ : π ∈ inducedInfoPermGroup G) (I : Finset (Fin k)) :
    expectedRecoveryTime G I = expectedRecoveryTime G (I.image π) := by
  obtain ⟨x, rfl⟩ := (mem_inducedInfoPermGroup G π).mp hπ
  have hobs : ∀ (ω : ℕ → Fin n) (r : ℕ),
      observedSet (x.perm ∘ ω) r = (observedSet ω r).image x.perm := fun ω r ↦ by
    rw [observedSet_def, observedSet_def, Finset.image_image]
  have htau : ∀ ω : ℕ → Fin n,
      recoveryTimeENat G (I.image (InfoAut.infoPerm G x)) (x.perm ∘ ω) =
        recoveryTimeENat G I ω := fun ω ↦ by
    simp only [recoveryTimeENat_def, hobs, ← isRecoveringSet_image_infoPerm x I]
  have hmeas : Measurable (fun ω : ℕ → Fin n ↦ x.perm ∘ ω) :=
    measurable_pi_iff.mpr fun r ↦ (measurable_of_finite x.perm).comp (measurable_pi_apply r)
  have hmeas_tau : Measurable (fun ω : ℕ → Fin n ↦
      (recoveryTimeENat G (I.image (InfoAut.infoPerm G x)) ω).toENNReal) :=
    (measurable_of_countable ENat.toENNReal).comp (measurable_recoveryTimeENat G _)
  rw [expectedRecoveryTime_def, expectedRecoveryTime_def]; congr 1
  calc ∫⁻ ω, (recoveryTimeENat G I ω).toENNReal ∂(samplingMeasure n)
      = ∫⁻ ω, (recoveryTimeENat G (I.image (InfoAut.infoPerm G x)) (x.perm ∘ ω)).toENNReal
          ∂(samplingMeasure n) := by simp_rw [htau]
    _ = ∫⁻ ω, (recoveryTimeENat G (I.image (InfoAut.infoPerm G x)) ω).toENNReal
          ∂((samplingMeasure n).map (fun ω ↦ x.perm ∘ ω)) := (lintegral_map hmeas_tau hmeas).symm
    _ = ∫⁻ ω, (recoveryTimeENat G (I.image (InfoAut.infoPerm G x)) ω).toENNReal
          ∂(samplingMeasure n) := by rw [map_comp_samplingMeasure]

/-- Action of `inducedInfoPermGroup G` on `m`-subsets of `Fin k`. -/
noncomputable instance instMulActionInfoPermSubset (G : Matrix (Fin k) (Fin n) F) (m : ℕ) :
    MulAction (inducedInfoPermGroup G) {I : Finset (Fin k) // I.card = m} where
  smul g x := ⟨x.1.image g.1, (Finset.card_image_of_injective x.1 g.1.injective).trans x.2⟩
  one_smul x := by exact Subtype.ext Finset.image_id
  mul_smul g h x := by
    ext i; change i ∈ x.1.image (g * h).1 ↔ i ∈ (x.1.image h.1).image g.1; simp [Finset.mem_image]

@[simp]
theorem smul_val_infoPermSubset (G : Matrix (Fin k) (Fin n) F) {m : ℕ}
    (g : inducedInfoPermGroup G) (x : {I : Finset (Fin k) // I.card = m}) :
    (g • x).1 = x.1.image g.1 := rfl

private lemma expectedRecoveryTime_eq_of_orbitRel {G : Matrix (Fin k) (Fin n) F} {m : ℕ}
    {x y : {I : Finset (Fin k) // I.card = m}}
    (h : (MulAction.orbitRel (inducedInfoPermGroup G) {I : Finset (Fin k) // I.card = m}) x y) :
    expectedRecoveryTime G x.1 = expectedRecoveryTime G y.1 := by
  obtain ⟨g, rfl⟩ := h; exact (expectedRecoveryTime_image_infoPerm G g.2 y.1).symm

private lemma sSup_range_eq_sup'_univ {Ω : Type*} [Fintype Ω]
    (H₀ : (Finset.univ : Finset Ω).Nonempty) (f : Ω → ℝ) :
    sSup (Set.range f) = Finset.univ.sup' H₀ f := by
  obtain ⟨O₀, _⟩ := H₀
  refine le_antisymm (csSup_le ⟨_, ⟨O₀, rfl⟩⟩ ?_) (Finset.sup'_le _ _ fun O _ ↦ ?_)
  · rintro _ ⟨O, rfl⟩; exact Finset.le_sup' f (Finset.mem_univ O)
  · exact le_csSup (Set.Finite.bddAbove (Set.finite_range f)) ⟨O, rfl⟩

/-- Orbit-reduction finite maximum formula for `maxExpectedRecoveryTime G m` when `m ≤ k`. -/
theorem maxExpectedRecoveryTime_eq_sup_orbitQuotient (G : Matrix (Fin k) (Fin n) F) {m : ℕ}
    (hm : m ≤ k)
    [Fintype (Quotient (MulAction.orbitRel (inducedInfoPermGroup G)
      {I : Finset (Fin k) // I.card = m}))] :
    maxExpectedRecoveryTime G m =
      (Finset.univ : Finset (Quotient (MulAction.orbitRel (inducedInfoPermGroup G)
        {I : Finset (Fin k) // I.card = m}))).sup'
        (by
          have hpos : 0 < ((Finset.univ : Finset (Fin k)).powersetCard m).card := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_pos hm
          obtain ⟨I₀, hI₀⟩ := Finset.card_pos.mp hpos
          exact ⟨Quotient.mk _ ⟨I₀, (Finset.mem_powersetCard.mp hI₀).2⟩, Finset.mem_univ _⟩)
        fun O ↦ expectedRecoveryTime G (Quotient.out O).1 := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun O _ ↦
    expectedRecoveryTime_le_maxExpectedRecoveryTime G (Quotient.out O).2)
  refine maxExpectedRecoveryTime_le G hm fun I hI ↦ ?_
  let s := MulAction.orbitRel (inducedInfoPermGroup G) {I : Finset (Fin k) // I.card = m}
  let O : Quotient s := Quotient.mk s ⟨I, hI⟩
  have hrel : s (Quotient.out O) ⟨I, hI⟩ := Quotient.exact (Quotient.out_eq (s := s) O)
  have heq : expectedRecoveryTime G I = expectedRecoveryTime G (Quotient.out O).1 :=
    (expectedRecoveryTime_eq_of_orbitRel (G := G) hrel).symm
  rw [heq]
  exact Finset.le_sup' (fun O : Quotient s ↦ expectedRecoveryTime G (Quotient.out O).1)
    (Finset.mem_univ O)

/-- Orbit-reduction `sSup` formula for `maxExpectedRecoveryTime G m` over `Π(G)`-orbits. -/
theorem maxExpectedRecoveryTime_eq_sSup_orbitQuotient (G : Matrix (Fin k) (Fin n) F) (m : ℕ) :
    maxExpectedRecoveryTime G m =
      sSup (Set.range fun O : Quotient (MulAction.orbitRel (inducedInfoPermGroup G)
        {I : Finset (Fin k) // I.card = m}) ↦ expectedRecoveryTime G (Quotient.out O).1) := by
  classical
  by_cases hm : m ≤ k
  · let Ω := Quotient (MulAction.orbitRel (inducedInfoPermGroup G)
      {I : Finset (Fin k) // I.card = m})
    let _ : Fintype Ω := Fintype.ofFinite Ω
    rw [@maxExpectedRecoveryTime_eq_sup_orbitQuotient F _ k n G m hm _]
    exact (sSup_range_eq_sup'_univ _ _).symm
  · have hemp : IsEmpty {I : Finset (Fin k) // I.card = m} :=
      ⟨fun x ↦ hm (x.2 ▸ (Finset.card_le_univ x.1).trans_eq (Fintype.card_fin k))⟩
    have hempQ : IsEmpty (Quotient (MulAction.orbitRel (inducedInfoPermGroup G)
        {I : Finset (Fin k) // I.card = m})) :=
      ⟨fun O ↦ hemp.false (Quotient.out O)⟩
    have hpow : ((Finset.univ : Finset (Fin k)).powersetCard m : Set (Finset (Fin k))) = ∅ := by
      ext I; simp only [Finset.mem_coe, Finset.mem_powersetCard, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro _ hI; exact hm (hI ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin k))
    rw [maxExpectedRecoveryTime_def, hpow, Set.image_empty, Set.range_eq_empty]

/-- Orbit-reduction formula for `avgExpectedRecoveryTime G m` over `Π(G)`-orbits. -/
theorem avgExpectedRecoveryTime_eq_sum_orbitQuotient (G : Matrix (Fin k) (Fin n) F) (m : ℕ)
    [Fintype (Quotient (MulAction.orbitRel (inducedInfoPermGroup G)
      {I : Finset (Fin k) // I.card = m}))] :
    avgExpectedRecoveryTime G m =
      (∑ O : Quotient (MulAction.orbitRel (inducedInfoPermGroup G)
          {I : Finset (Fin k) // I.card = m}),
        (Nat.card {x : {I : Finset (Fin k) // I.card = m} // Quotient.mk _ x = O} : ℝ) *
          expectedRecoveryTime G (Quotient.out O).1) / (k.choose m : ℝ) := by
  classical
  rw [avgExpectedRecoveryTime_def]; congr 1
  let q : {I : Finset (Fin k) // I.card = m} →
      Quotient (MulAction.orbitRel (inducedInfoPermGroup G) {I : Finset (Fin k) // I.card = m}) :=
    Quotient.mk _
  have hsub : ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard m, expectedRecoveryTime G I =
      ∑ x : {I : Finset (Fin k) // I.card = m}, expectedRecoveryTime G x.1 :=
    Finset.sum_bij (fun I hI ↦ ⟨I, (Finset.mem_powersetCard.mp hI).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun x _ ↦ ⟨x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub, ← Finset.sum_fiberwise Finset.univ q
    (fun x : {I : Finset (Fin k) // I.card = m} ↦ expectedRecoveryTime G x.1)]
  refine Finset.sum_congr rfl fun O _ ↦ ?_
  have hcongr : ∑ x ∈ Finset.univ.filter (fun x : {I : Finset (Fin k) // I.card = m} ↦ q x = O),
      expectedRecoveryTime G x.1 =
      ∑ _x ∈ Finset.univ.filter (fun x : {I : Finset (Fin k) // I.card = m} ↦ q x = O),
        expectedRecoveryTime G (Quotient.out O).1 :=
    Finset.sum_congr rfl fun x hx ↦ expectedRecoveryTime_eq_of_orbitRel
      (Quotient.exact ((Finset.mem_filter.mp hx).2.trans (Quotient.out_eq O).symm))
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]; congr 1
  rw [Fintype.card_subtype]

private lemma expectedRecoveryTime_eq_on_orbitPartition (G : Matrix (Fin k) (Fin n) F)
    {r : ℕ} (O : Fin r → Finset (Finset (Fin k)))
    (horbit : ∀ a : Fin r, ∃ I₀ ∈ O a,
      ∀ J : Finset (Fin k), J ∈ O a ↔ ∃ π ∈ inducedInfoPermGroup G, J = I₀.image π)
    (rep : Fin r → Finset (Fin k)) (hrep : ∀ a : Fin r, rep a ∈ O a)
    (a : Fin r) {J : Finset (Fin k)} (hJ : J ∈ O a) :
    expectedRecoveryTime G J = expectedRecoveryTime G (rep a) := by
  obtain ⟨I₀, _, hI₀⟩ := horbit a
  obtain ⟨π₁, hπ₁, rfl⟩ := (hI₀ J).mp hJ
  obtain ⟨π₂, hπ₂, hrep_eq⟩ := (hI₀ (rep a)).mp (hrep a)
  rw [hrep_eq, ← expectedRecoveryTime_image_infoPerm G hπ₁ I₀,
    ← expectedRecoveryTime_image_infoPerm G hπ₂ I₀]

/-- Orbit-partition maximum formula for `maxExpectedRecoveryTime G m`. -/
theorem maxExpectedRecoveryTime_eq_sup_orbitPartition (G : Matrix (Fin k) (Fin n) F)
    {m r : ℕ} (hr : 0 < r) (O : Fin r → Finset (Finset (Fin k)))
    (hpart : Finset.univ.biUnion O = (Finset.univ : Finset (Fin k)).powersetCard m)
    (horbit : ∀ a : Fin r, ∃ I₀ ∈ O a,
      ∀ J : Finset (Fin k), J ∈ O a ↔ ∃ π ∈ inducedInfoPermGroup G, J = I₀.image π)
    (rep : Fin r → Finset (Fin k)) (hrep : ∀ a : Fin r, rep a ∈ O a) :
    maxExpectedRecoveryTime G m =
      (Finset.univ : Finset (Fin r)).sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        fun a ↦ expectedRecoveryTime G (rep a) := by
  have hmem_pow : ∀ a : Fin r, (rep a).card = m := fun a ↦
    (Finset.mem_powersetCard.mp (hpart ▸ Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_univ a, hrep a⟩)).2
  refine le_antisymm ?_ (Finset.sup'_le ⟨⟨0, hr⟩, Finset.mem_univ _⟩ _ fun a _ ↦
    expectedRecoveryTime_le_maxExpectedRecoveryTime G (hmem_pow a))
  apply maxExpectedRecoveryTime_le G
    ((hmem_pow ⟨0, hr⟩).symm.trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)))
  intro I hI
  obtain ⟨a, _, haI⟩ := Finset.mem_biUnion.mp
    (hpart ▸ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩)
  rw [expectedRecoveryTime_eq_on_orbitPartition G O horbit rep hrep a haI]
  exact Finset.le_sup' (fun b : Fin r ↦ expectedRecoveryTime G (rep b)) (Finset.mem_univ a)

/-- Orbit-partition average formula for `avgExpectedRecoveryTime G m`. -/
theorem avgExpectedRecoveryTime_eq_sum_orbitPartition (G : Matrix (Fin k) (Fin n) F)
    {m r : ℕ} (O : Fin r → Finset (Finset (Fin k)))
    (hpart : Finset.univ.biUnion O = (Finset.univ : Finset (Fin k)).powersetCard m)
    (hdisj : Pairwise (Disjoint on O))
    (horbit : ∀ a : Fin r, ∃ I₀ ∈ O a,
      ∀ J : Finset (Fin k), J ∈ O a ↔ ∃ π ∈ inducedInfoPermGroup G, J = I₀.image π)
    (rep : Fin r → Finset (Fin k)) (hrep : ∀ a : Fin r, rep a ∈ O a) :
    avgExpectedRecoveryTime G m =
      (∑ a : Fin r, ((O a).card : ℝ) * expectedRecoveryTime G (rep a)) / (k.choose m : ℝ) := by
  rw [avgExpectedRecoveryTime_def, ← hpart, Finset.sum_biUnion (fun a _ b _ hab ↦ hdisj hab)]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.sum_congr rfl (fun J hJ ↦
      expectedRecoveryTime_eq_on_orbitPartition G O horbit rep hrep a hJ),
      Finset.sum_const, nsmul_eq_mul]

/-- Existence of a finite orbit partition of `m`-subsets of `[k]` under `Π(G)`. -/
theorem exists_orbitPartition (G : Matrix (Fin k) (Fin n) F) (m : ℕ) :
    ∃ (r : ℕ) (O : Fin r → Finset (Finset (Fin k))),
      Finset.univ.biUnion O = (Finset.univ : Finset (Fin k)).powersetCard m ∧
      Pairwise (Disjoint on O) ∧
      (∀ a : Fin r, ∃ I₀ ∈ O a,
        ∀ J : Finset (Fin k), J ∈ O a ↔ ∃ π ∈ inducedInfoPermGroup G, J = I₀.image π) := by
  classical
  let Ω := Quotient (MulAction.orbitRel (inducedInfoPermGroup G) {I : Finset (Fin k) // I.card = m})
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  let O : Fin (Fintype.card Ω) → Finset (Finset (Fin k)) := fun a ↦
    ((Finset.univ : Finset (Fin k)).powersetCard m).filter
      fun I ↦ ∃ hI : I.card = m, Quotient.mk (MulAction.orbitRel (inducedInfoPermGroup G)
        {I : Finset (Fin k) // I.card = m}) ⟨I, hI⟩ = e a
  refine ⟨Fintype.card Ω, O, ?_, ?_, ?_⟩
  · ext I; dsimp only [O]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun ⟨a, hI, _⟩ ↦ hI, fun hI ↦ ⟨e.symm (Quotient.mk _ ⟨I, hI⟩), hI, hI, by simp⟩⟩
  · intro a b hab; rw [Function.onFun, Finset.disjoint_left]; intro I ha hb
    obtain ⟨_, hI₁, he₁⟩ := Finset.mem_filter.mp ha; obtain ⟨_, hI₂, he₂⟩ := Finset.mem_filter.mp hb
    have hsub : (⟨I, hI₁⟩ : {I : Finset (Fin k) // I.card = m}) = ⟨I, hI₂⟩ := rfl
    rw [hsub] at he₁; exact hab (e.injective (he₁.symm.trans he₂))
  · intro a
    let x₀ : {I : Finset (Fin k) // I.card = m} := Quotient.out (e a)
    have hx₀ : x₀.1 ∈ O a := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x₀.2⟩, x₀.2, Quotient.out_eq (e a)⟩
    refine ⟨x₀.1, hx₀, fun J ↦ ⟨fun hJ ↦ ?_, fun ⟨π, hπ, hJeq⟩ ↦ ?_⟩⟩
    · obtain ⟨_, hJcard, hJq⟩ := Finset.mem_filter.mp hJ
      have hrel : MulAction.orbitRel (inducedInfoPermGroup G) {I : Finset (Fin k) // I.card = m}
          x₀ ⟨J, hJcard⟩ := Quotient.exact ((Quotient.out_eq (e a)).trans hJq.symm)
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hrel
      change g • (⟨J, hJcard⟩ : {I : Finset (Fin k) // I.card = m}) = x₀ at hg
      have hact : g⁻¹ • (g • (⟨J, hJcard⟩ : {I : Finset (Fin k) // I.card = m})) = ⟨J, hJcard⟩ :=
        inv_smul_smul g _
      rw [hg] at hact; exact ⟨g⁻¹.1, g⁻¹.2, (Subtype.ext_iff.mp hact).symm⟩
    · rw [hJeq]
      have hJcard : (x₀.1.image π).card = m :=
        (Finset.card_image_of_injective x₀.1 π.injective).trans x₀.2
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩, hJcard, ?_⟩
      have hrel : MulAction.orbitRel (inducedInfoPermGroup G) {I : Finset (Fin k) // I.card = m}
          ⟨x₀.1.image π, hJcard⟩ x₀ := MulAction.orbitRel_apply.mpr ⟨⟨π, hπ⟩, rfl⟩
      exact (Quotient.sound hrel).trans (Quotient.out_eq (e a))

/-- If `Π(G)` acts transitively on `m`-subsets of `[k]`, then `𝔼[τ_I(G)]` depends only on `m`. -/
theorem expectedRecoveryTime_eq_of_isPretransitive (G : Matrix (Fin k) (Fin n) F) (m : ℕ)
    [MulAction.IsPretransitive (inducedInfoPermGroup G) {I : Finset (Fin k) // I.card = m}]
    {I J : Finset (Fin k)} (hI : I.card = m) (hJ : J.card = m) :
    expectedRecoveryTime G I = expectedRecoveryTime G J := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (inducedInfoPermGroup G)
    (⟨I, hI⟩ : {K : Finset (Fin k) // K.card = m}) ⟨J, hJ⟩
  have himg : J = I.image g.1 := (Subtype.ext_iff.mp hg).symm
  rw [himg]; exact expectedRecoveryTime_image_infoPerm G g.2 I

/-- If `Π(G)` acts transitively on `m`-subsets of `[k]`, then
`T_max^{(m)}(G) = T_avg^{(m)}(G) = 𝔼[τ_I(G)]` for any `I` with `|I| = m`. -/
theorem maxExpectedRecoveryTime_and_avgExpectedRecoveryTime_eq_of_isPretransitive
    (G : Matrix (Fin k) (Fin n) F) (m : ℕ)
    [MulAction.IsPretransitive (inducedInfoPermGroup G) {I : Finset (Fin k) // I.card = m}]
    {I : Finset (Fin k)} (hI : I.card = m) :
    maxExpectedRecoveryTime G m = expectedRecoveryTime G I ∧
      avgExpectedRecoveryTime G m = expectedRecoveryTime G I := by
  have hm : m ≤ k := hI ▸ (Finset.card_le_univ I).trans_eq (Fintype.card_fin k)
  refine ⟨le_antisymm ?_ (expectedRecoveryTime_le_maxExpectedRecoveryTime G hI), ?_⟩
  · refine maxExpectedRecoveryTime_le G hm fun J hJ ↦ ?_
    exact (expectedRecoveryTime_eq_of_isPretransitive G m hJ hI).le
  · rw [avgExpectedRecoveryTime_def]
    have hsum : ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard m, expectedRecoveryTime G J =
        ∑ _J ∈ (Finset.univ : Finset (Fin k)).powersetCard m, expectedRecoveryTime G I :=
      Finset.sum_congr rfl fun J hJ ↦
        expectedRecoveryTime_eq_of_isPretransitive G m (Finset.mem_powersetCard.mp hJ).2 hI
    rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')]

/-- If `G` has rank `k` and `Π(G)` is `m`-homogeneous for all `1 ≤ m ≤ k`, then
`𝔼[τ_{I₁}(G)] ≤ 𝔼[τ_{I₂}(G)]` whenever `1 ≤ |I₁| ≤ |I₂| ≤ k`. -/
theorem expectedRecoveryTime_le_of_isPretransitive (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k)
    (htrans : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      MulAction.IsPretransitive (inducedInfoPermGroup G) {I : Finset (Fin k) // I.card = m})
    {I₁ I₂ : Finset (Fin k)} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ k)
    (hI₁ : I₁.card = m₁) (hI₂ : I₂.card = m₂) :
    expectedRecoveryTime G I₁ ≤ expectedRecoveryTime G I₂ := by
  have : MulAction.IsPretransitive (inducedInfoPermGroup G)
    {I : Finset (Fin k) // I.card = m₁} := htrans m₁ hm₁ (hm₁₂.trans hm₂)
  obtain ⟨J, hJI₂, hJcard⟩ := Finset.exists_subset_card_eq (hI₂ ▸ hm₁₂)
  rw [expectedRecoveryTime_eq_of_isPretransitive G m₁ hI₁ hJcard]
  exact expectedRecoveryTime_mono_left G hG hJI₂

end Automorphisms

end Papers.arxiv_2608_20152
