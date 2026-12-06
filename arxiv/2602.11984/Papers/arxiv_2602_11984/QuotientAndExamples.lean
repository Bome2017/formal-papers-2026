module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrey Mamontov, Sergey Shpectorov, and Victor
Zhelyabin, "Radicals in primitive axial algebras", arXiv:2602.11984 (v1),
https://arxiv.org/abs/2602.11984. Original paper copyright (c) 2026 Andrey Mamontov, Sergey
Shpectorov, Victor Zhelyabin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/
public import PaperLib.Algebra.NonAssociative.Axial.MonsterType
public import PaperLib.Algebra.NonAssociative.Axial.Structure
public import PaperLib.Algebra.NonAssociative.Ideal
public import Papers.arxiv_2602_11984.RadicalsAndBlocks

/-!
# Ideal-Subalgebra Axes, Quotient Axial Algebras, and Ryba-Type Benchmark Algebras

Foundational ideal-subalgebra, quotient-algebra, Frobenius-descent, and concrete benchmark theory
supporting the radical and semisimplicity decomposition of primitive axial algebras:

1. **Ideal-subalgebra axes, Miyamoto restriction, and complementary-ideal subalgebras**:
   inheritance of eigenspaces, eigenspace sums, axes, primitive axes, Miyamoto involutions,
   restricted Frobenius forms, Majorana structures, primitive axial generation, and simplicity on
   two-sided ideals `I : NonAssocAlgebra.Ideal K A`.
2. **Quotient axial algebras and induced Frobenius forms**:
   descent of eigenspaces, eigenspace sums, axes, primitive axes, axial / primitive axial algebra
   structures, and Frobenius bilinear forms to quotient algebras `A ⧸ I`.
3. **Two-dimensional `{1, -1}`-axial benchmark algebra `Ryba2D` over `ℚ`**:
   explicit non-associative two-axis simple primitive axial algebra with positive-definite Frobenius
   form over a fusion law `rybaFusionLaw` with `0 ∉ rybaFusionLaw.carrier`, providing both
   non-vacuity and zero-form hypothesis-sharpness witnesses (including non-simplicity of
   `Ryba2D ⧸ frobeniusRadicalIdeal hB0` for `B = 0`).

## Main declarations

- **Ideal-subalgebra axes and complementary summands**:
  `Papers.arxiv_2602_11984.mem_eigenspace_ideal_subtype_iff`,
  `Papers.arxiv_2602_11984.mem_eigenspaceSum_ideal_subtype_of_mem`,
  `Papers.arxiv_2602_11984.isAxis_ideal_subtype`,
  `Papers.arxiv_2602_11984.isPrimitiveAxis_ideal_subtype`,
  `Papers.arxiv_2602_11984.miyamoto_ideal_subtype_coe`,
  `Papers.arxiv_2602_11984.restrictBilinForm`,
  `Papers.arxiv_2602_11984.isFrobeniusForm_restrictBilinForm`,
  `Papers.arxiv_2602_11984.isMajoranaAlgebra_ideal_subtype`,
  `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_ideal_of_isCompl`,
  `Papers.arxiv_2602_11984.isSimple_ideal_of_isCompl`,
  `Papers.arxiv_2602_11984.zero_mem_and_zero_mem_star_of_mul_eq_zero`.
- **Quotient axial algebras and Frobenius form descent**:
  `Papers.arxiv_2602_11984.quotientAxes`,
  `Papers.arxiv_2602_11984.eigenspace_mkQ_eq_map`,
  `Papers.arxiv_2602_11984.eigenspaceSum_mkQ_eq_map`,
  `Papers.arxiv_2602_11984.isAxis_mkQ_of_notMem`,
  `Papers.arxiv_2602_11984.isPrimitiveAxis_mkQ_of_notMem`,
  `Papers.arxiv_2602_11984.isAxialAlgebra_quotient`,
  `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_quotient`,
  `Papers.arxiv_2602_11984.frobeniusQuotientForm`,
  `Papers.arxiv_2602_11984.isFrobeniusForm_frobeniusQuotientForm`,
  `Papers.arxiv_2602_11984.frobeniusQuotientForm_ne_zero_iff`,
  `Papers.arxiv_2602_11984.frobeniusRadical_frobeniusQuotientForm_eq_bot`.
- **Two-dimensional `{1, -1}`-axial algebra `Ryba2D`**:
  `Papers.arxiv_2602_11984.rybaFusionLaw`,
  `Papers.arxiv_2602_11984.zero_notMem_rybaFusionLaw`,
  `Papers.arxiv_2602_11984.Ryba2D`, `Papers.arxiv_2602_11984.Ryba2D.swapEquiv`,
  `Papers.arxiv_2602_11984.Ryba2D.isPrimitiveAxis_a0`,
  `Papers.arxiv_2602_11984.Ryba2D.isPrimitiveAxis_a1`,
  `Papers.arxiv_2602_11984.Ryba2D.isPrimitiveAxialAlgebra`,
  `Papers.arxiv_2602_11984.Ryba2D.isSimple`,
  `Papers.arxiv_2602_11984.Ryba2D.frobeniusForm`,
  `Papers.arxiv_2602_11984.Ryba2D.isFrobeniusForm`,
  `Papers.arxiv_2602_11984.Ryba2D.frobeniusForm_ne_zero`,
  `Papers.arxiv_2602_11984.Ryba2D.pos_def_frobeniusForm`,
  `Papers.arxiv_2602_11984.Ryba2D.frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.Ryba2D.not_isSimple_quotient_top`,
  `Papers.arxiv_2602_11984.Ryba2D.not_mul_assoc`,
  `Papers.arxiv_2602_11984.Ryba2D.not_isSimple_quotient_frobeniusRadical_zero`.

## Source correspondence

- `Radical.tex` (`arXiv:2602.11984v1`):
  - Section 2:
    `Papers.arxiv_2602_11984.zero_mem_and_zero_mem_star_of_mul_eq_zero`.
  - Sections 5--6:
    `Papers.arxiv_2602_11984.isPrimitiveAxis_ideal_subtype`,
    `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_ideal_of_isCompl`,
    `Papers.arxiv_2602_11984.isSimple_ideal_of_isCompl`.
  - Sections 7--8:
    `Papers.arxiv_2602_11984.quotientAxes`,
    `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_quotient`,
    `Papers.arxiv_2602_11984.frobeniusQuotientForm`,
    `Papers.arxiv_2602_11984.isFrobeniusForm_frobeniusQuotientForm`,
    `Papers.arxiv_2602_11984.frobeniusRadical_frobeniusQuotientForm_eq_bot`,
    `Papers.arxiv_2602_11984.isMajoranaAlgebra_ideal_subtype`,
    `Papers.arxiv_2602_11984.rybaFusionLaw`, `Papers.arxiv_2602_11984.Ryba2D`,
    `Papers.arxiv_2602_11984.Ryba2D.isPrimitiveAxialAlgebra`,
    `Papers.arxiv_2602_11984.Ryba2D.isSimple`,
    `Papers.arxiv_2602_11984.Ryba2D.isFrobeniusForm`,
    `Papers.arxiv_2602_11984.Ryba2D.not_isSimple_quotient_top`,
    `Papers.arxiv_2602_11984.Ryba2D.not_mul_assoc`,
    `Papers.arxiv_2602_11984.Ryba2D.not_isSimple_quotient_frobeniusRadical_zero`.

## Formalization Notes

- **Formalization note on Section 7, Corollary 7.2**: In Section 2 (lines 107, 236--239), the
  paper allows the zero bilinear form $B = 0$ as a Frobenius form (for which $A^\perp = A$), while
  Corollary 7.2 asserts that if $0 \notin \mathcal{F}$ or $0 \notin 0 \ast 0$ and $A$ admits a
  Frobenius form, then $A / A^\perp$ is a simple algebra. Under the standard convention that simple
  algebras have non-zero multiplication (`NonAssocAlgebra.IsSimple`), $B = 0$ gives the zero
  quotient $A / A = \{0\}$, which is not simple (witnessed explicitly on `Ryba2D` by
  `Papers.arxiv_2602_11984.Ryba2D.not_isSimple_quotient_top` and
  `Papers.arxiv_2602_11984.Ryba2D.not_isSimple_quotient_frobeniusRadical_zero`), whereas any
  non-zero Frobenius form $B \neq 0$ satisfies $A^\perp \neq A$ and yields a genuine simple
  quotient (witnessed on `Ryba2D` by `Papers.arxiv_2602_11984.Ryba2D.frobeniusForm`).
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2602_11984

private theorem isScalarTower_of_comm {K A : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] :
    IsScalarTower K A A :=
  ⟨fun r x y ↦ by
    change (r • x) * y = r • (x * y)
    rw [mul_comm, mul_smul_comm, mul_comm]⟩

private theorem adjoin_insert_zero {K B : Type*} [CommRing K] [NonUnitalNonAssocSemiring B]
    [Module K B] [IsScalarTower K B B] [SMulCommClass K B B] (S : Set B) :
    NonUnitalAlgebra.adjoin K (insert (0 : B) S) = NonUnitalAlgebra.adjoin K S := by
  refine le_antisymm (NonUnitalAlgebra.adjoin_le_iff.mpr ?_)
    (NonUnitalAlgebra.adjoin_mono (Set.subset_insert 0 S))
  rintro x (rfl | hx)
  · exact zero_mem (NonUnitalAlgebra.adjoin K S)
  · exact NonUnitalAlgebra.subset_adjoin K hx

/-! ### 1. Ideal-subalgebra axes, Miyamoto restriction, and complementary-ideal subalgebras -/

section IdealEigenspaceBasic
variable {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]
/-- Membership of `x : ↥I` in the `μ`-eigenspace of `a : ↥I` inside a two-sided ideal `I` agrees
with membership of `(x : A)` in the `μ`-eigenspace of `(a : A)` in `A`. -/
theorem mem_eigenspace_ideal_subtype_iff {I : NonAssocAlgebra.Ideal K A} {a x : ↥I} {μ : K} :
    x ∈ AxialAlgebra.eigenspace K a μ ↔ (x : A) ∈ AxialAlgebra.eigenspace K (a : A) μ := by
  rw [AxialAlgebra.mem_eigenspace_iff, AxialAlgebra.mem_eigenspace_iff, Subtype.ext_iff]; rfl
private theorem coe_mem_eigenspaceSum_of_mem {I : NonAssocAlgebra.Ideal K A} {a z : ↥I}
    {T : Set K} (hz : z ∈ AxialAlgebra.eigenspaceSum K a T) :
    (z : A) ∈ AxialAlgebra.eigenspaceSum K (a : A) T :=
  AxialAlgebra.eigenspaceSum_induction K
    (motive := fun w : ↥I ↦ (w : A) ∈ AxialAlgebra.eigenspaceSum K (a : A) T) hz
    (fun _ hμ _ hy ↦ AxialAlgebra.mem_eigenspaceSum_of_mem K hμ
      (mem_eigenspace_ideal_subtype_iff.mp hy))
    (Submodule.zero_mem _) fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂
end IdealEigenspaceBasic

section IdealAxesAndMiyamoto
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]
/-- If `a : ↥I` is an `F`-axis in the ambient algebra `A` and `T ⊆ F.carrier`, any `z : ↥I` whose
ambient image lies in `eigenspaceSum K (a : A) T` already lies in `eigenspaceSum K a T` inside
`↥I`. -/
theorem mem_eigenspaceSum_ideal_subtype_of_mem {F : AxialAlgebra.FusionLaw K}
    {I : NonAssocAlgebra.Ideal K A} {a : ↥I} (ha : AxialAlgebra.IsAxis F (a : A))
    {T : Set K} (hT : T ⊆ F.carrier) {z : ↥I}
    (hz : (z : A) ∈ AxialAlgebra.eigenspaceSum K (a : A) T) :
    z ∈ AxialAlgebra.eigenspaceSum K a T := by
  classical
  obtain ⟨S, _, _, hsum⟩ := AxialAlgebra.exists_finset_sum_eigenProj ha (z : A)
  have hnotT : ∀ ω ∉ T, AxialAlgebra.eigenProj ha ω (z : A) = 0 := fun ω hωT ↦
    AxialAlgebra.eigenspaceSum_induction K
      (motive := fun w ↦ AxialAlgebra.eigenProj ha ω w = 0) hz
      (fun ν hν _ hy ↦ AxialAlgebra.eigenProj_eq_zero_of_mem_other ha (hT hν)
        (fun hEq ↦ hωT (by rwa [hEq])) hy)
      (map_zero _) fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]
  have hmemI : ∀ ω : K, AxialAlgebra.eigenProj ha ω (z : A) ∈ I := fun ω ↦
    AxialAlgebra.eigenProj_mem_of_mul_mem ha (I := I.toSubmodule)
      (fun x hx ↦ I.mul_mem_left (a : A) hx) z.2 ω
  let p : K → ↥I := fun ω ↦ ⟨AxialAlgebra.eigenProj ha ω (z : A), hmemI ω⟩
  have hp_sum : ∑ ω ∈ S, p ω = z := Subtype.ext <| by
    simpa only [NonAssocAlgebra.Ideal.subtype_apply] using (map_sum I.subtype p S).trans hsum
  rw [← hp_sum]; refine Submodule.sum_mem _ fun ω _ ↦ ?_
  by_cases hωT : ω ∈ T
  · exact AxialAlgebra.mem_eigenspaceSum_of_mem K hωT
      (mem_eigenspace_ideal_subtype_iff.mpr (AxialAlgebra.eigenProj_mem_eigenspace ha ω (z : A)))
  · rw [show p ω = 0 from Subtype.ext (hnotT ω hωT)]; exact Submodule.zero_mem _
/-- An element `a : ↥I` of a two-sided ideal `I` that is an `F`-axis in `A` is also an `F`-axis in
the ideal subalgebra `↥I`. -/
theorem isAxis_ideal_subtype {F : AxialAlgebra.FusionLaw K} {I : NonAssocAlgebra.Ideal K A}
    {a : ↥I} (ha : AxialAlgebra.IsAxis F (a : A)) :
    AxialAlgebra.IsAxis F a := by
  refine AxialAlgebra.isAxis_iff.mpr ⟨ha.one_mem, fun h0 ↦ ha.ne_zero (congrArg Subtype.val h0),
    Subtype.ext ha.mul_self, ?_, fun μ hμ ν hν x hx y hy ↦ ?_⟩
  · rw [eq_top_iff]; intro z _
    exact mem_eigenspaceSum_ideal_subtype_of_mem ha subset_rfl
      (ha.eigenspaceSum_eq_top ▸ Submodule.mem_top)
  · exact mem_eigenspaceSum_ideal_subtype_of_mem ha (F.star_subset_carrier μ ν)
      (ha.mul_mem_eigenspaceSum hμ hν (mem_eigenspace_ideal_subtype_iff.mp hx)
        (mem_eigenspace_ideal_subtype_iff.mp hy))
/-- An element `a : ↥I` of a two-sided ideal `I` that is a primitive `F`-axis in `A` is also a
primitive `F`-axis in the ideal subalgebra `↥I`. -/
theorem isPrimitiveAxis_ideal_subtype {F : AxialAlgebra.FusionLaw K}
    {I : NonAssocAlgebra.Ideal K A} {a : ↥I}
    (ha : AxialAlgebra.IsPrimitiveAxis F (a : A)) :
    AxialAlgebra.IsPrimitiveAxis F a := by
  have haI := isAxis_ideal_subtype ha.isAxis
  refine AxialAlgebra.isPrimitiveAxis_iff_isAxis_and_eigenspace_one.mpr ⟨haI, le_antisymm ?_ ?_⟩
  · intro x hx
    have hxA : (x : A) ∈ K ∙ (a : A) :=
      ha.eigenspace_one ▸ mem_eigenspace_ideal_subtype_iff.mp hx
    rcases Submodule.mem_span_singleton.mp hxA with ⟨r, hr⟩
    exact Submodule.mem_span_singleton.mpr ⟨r, Subtype.ext hr⟩
  · intro x hx; rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    exact Submodule.smul_mem _ r haI.self_mem_eigenspace_one
/-- The Miyamoto involution on an ideal `↥I` associated to `a : ↥I` is the restriction of the
ambient Miyamoto involution of `(a : A)` on `A`. -/
@[grind =] theorem miyamoto_ideal_subtype_coe {G : AxialAlgebra.GradedFusionLaw K}
    {I : NonAssocAlgebra.Ideal K A} {a : ↥I}
    (ha : AxialAlgebra.IsPrimitiveAxis G.toFusionLaw (a : A)) (x : ↥I) :
    (AxialAlgebra.miyamoto (isPrimitiveAxis_ideal_subtype ha) x : A) =
      AxialAlgebra.miyamoto ha (x : A) := by
  set haI := isPrimitiveAxis_ideal_subtype ha
  obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl
    (AxialAlgebra.isCompl_posSubspace_negSubspace haI) x
  have huA : (u.1 : A) ∈ AxialAlgebra.posSubspace G (a : A) :=
    AxialAlgebra.posSubspace_def G (a : A) ▸
      coe_mem_eigenspaceSum_of_mem (AxialAlgebra.posSubspace_def G a ▸ u.2)
  have hvA : (v.1 : A) ∈ AxialAlgebra.negSubspace G (a : A) :=
    AxialAlgebra.negSubspace_def G (a : A) ▸
      coe_mem_eigenspaceSum_of_mem (AxialAlgebra.negSubspace_def G a ▸ v.2)
  change (AxialAlgebra.miyamoto haI (u.1 + v.1) : A) =
    AxialAlgebra.miyamoto ha ((u.1 : A) + (v.1 : A))
  rw [map_add, map_add, AxialAlgebra.miyamoto_apply_of_mem_posSubspace haI u.2,
    AxialAlgebra.miyamoto_apply_of_mem_negSubspace haI v.2,
    AxialAlgebra.miyamoto_apply_of_mem_posSubspace ha huA,
    AxialAlgebra.miyamoto_apply_of_mem_negSubspace ha hvA,
    AddMemClass.coe_add, NegMemClass.coe_neg]
/-- If `I` and `J` are complementary two-sided ideals of a primitive `F`-axial algebra `(A, X)`
such that every axis in `X` belongs either to `I` or to `J`, then `↥I` is a primitive `F`-axial
algebra generated by `{x : ↥I | (x : A) ∈ X}`. -/
theorem isPrimitiveAxialAlgebra_ideal_of_isCompl {F : AxialAlgebra.FusionLaw K} {X : Set A}
    {I J : NonAssocAlgebra.Ideal K A} (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hsplit : ∀ b ∈ X, b ∈ I ∨ b ∈ J) :
    AxialAlgebra.IsPrimitiveAxialAlgebra K F {x : ↥I | (x : A) ∈ X} := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  let π : A →ₙₐ[K] ↥I :=
    (NonAssocAlgebra.Ideal.quotientEquivOfIsCompl hIJ).toNonUnitalAlgHom.comp J.mkQ
  have hπ_surj : Function.Surjective π :=
    (NonAssocAlgebra.Ideal.quotientEquivOfIsCompl hIJ).surjective.comp J.mkQ_surjective
  have hmap_top : NonUnitalAlgebra.adjoin K (π '' X) = ⊤ := by
    rw [← NonUnitalAlgHom.map_adjoin, hAX.adjoin_eq_top, NonUnitalAlgebra.map_top,
      NonUnitalAlgebra.range_eq_top]; exact hπ_surj
  have himg_sub : π '' X ⊆ insert (0 : ↥I) {x : ↥I | (x : A) ∈ X} := by
    rintro _ ⟨b, hbX, rfl⟩
    rcases hsplit b hbX with hbI | hbJ
    · right
      rw [show π b = ⟨b, hbI⟩ from
        NonAssocAlgebra.Ideal.quotientEquivOfIsCompl_mkQ_coe hIJ ⟨b, hbI⟩]
      exact hbX
    · left; change NonAssocAlgebra.Ideal.quotientEquivOfIsCompl hIJ (J.mkQ b) = 0
      rw [NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr hbJ, map_zero]
  have hadj : NonUnitalAlgebra.adjoin K {x : ↥I | (x : A) ∈ X} = ⊤ := by
    refine top_unique ?_
    rw [← adjoin_insert_zero (K := K) {x : ↥I | (x : A) ∈ X}, ← hmap_top]
    exact NonUnitalAlgebra.adjoin_mono himg_sub
  exact AxialAlgebra.isPrimitiveAxialAlgebra_iff.mpr
    ⟨fun _ hx ↦ isPrimitiveAxis_ideal_subtype (hAX.isPrimitiveAxis hx), hadj⟩
/-- Two `F`-axes (more generally, an `F`-axis `a` and a nonzero idempotent `b`) that annihilate
one another force `0 ∈ F.carrier` and `0 ∈ F.star 0 0`. -/
theorem zero_mem_and_zero_mem_star_of_mul_eq_zero {F : AxialAlgebra.FusionLaw K} {a b : A}
    (ha : AxialAlgebra.IsAxis F a) (hb0 : b ≠ 0) (hbb : b * b = b) (hab : a * b = 0) :
    (0 : K) ∈ F.carrier ∧ (0 : K) ∈ F.star 0 0 := by
  have hb_eig : b ∈ AxialAlgebra.eigenspace K a 0 :=
    (AxialAlgebra.mem_eigenspace_iff K).mpr (by rw [hab, zero_smul])
  have h0_mem : (0 : K) ∈ F.carrier := by
    by_contra h0
    have hdisj := AxialAlgebra.disjoint_eigenspaceSum (a := a) (Set.disjoint_singleton_left.mpr h0)
    rw [AxialAlgebra.eigenspaceSum_singleton, ha.eigenspaceSum_eq_top, disjoint_top] at hdisj
    exact hb0 ((Submodule.mem_bot K).mp (hdisj ▸ hb_eig))
  refine ⟨h0_mem, ?_⟩; by_contra h00
  have hb_star : b ∈ AxialAlgebra.eigenspaceSum K a (F.star 0 0) :=
    hbb ▸ ha.mul_mem_eigenspaceSum h0_mem h0_mem hb_eig hb_eig
  have hdisj := AxialAlgebra.disjoint_eigenspaceSum (a := a) (Set.disjoint_singleton_left.mpr h00)
  rw [AxialAlgebra.eigenspaceSum_singleton] at hdisj
  exact hb0 ((Submodule.mem_bot K).mp (hdisj.le_bot ⟨hb_eig, hb_star⟩))
end IdealAxesAndMiyamoto

section RestrictBilinForm
variable {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A] [Module K A]
/-- Restriction of an ambient `K`-bilinear form `B` on `A` to a two-sided ideal `I`. -/
@[expose] def restrictBilinForm (I : NonAssocAlgebra.Ideal K A) (B : LinearMap.BilinForm K A) :
    LinearMap.BilinForm K ↥I :=
  B.compl₁₂ (NonAssocAlgebra.Ideal.homToLinearMap I.subtype)
    (NonAssocAlgebra.Ideal.homToLinearMap I.subtype)
/-- Unfolding characterization of `Papers.arxiv_2602_11984.restrictBilinForm`. -/
theorem restrictBilinForm_def (I : NonAssocAlgebra.Ideal K A) (B : LinearMap.BilinForm K A) :
    restrictBilinForm I B =
      B.compl₁₂ (NonAssocAlgebra.Ideal.homToLinearMap I.subtype)
        (NonAssocAlgebra.Ideal.homToLinearMap I.subtype) := rfl
@[simp, grind =] theorem restrictBilinForm_apply (I : NonAssocAlgebra.Ideal K A)
    (B : LinearMap.BilinForm K A) (x y : ↥I) :
    restrictBilinForm I B x y = B (x : A) (y : A) := rfl
/-- Restricting a Frobenius form on `A` to a two-sided ideal `I` yields a Frobenius form on `↥I`. -/
theorem isFrobeniusForm_restrictBilinForm (I : NonAssocAlgebra.Ideal K A)
    {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B) :
    AxialAlgebra.IsFrobeniusForm (restrictBilinForm I B) :=
  AxialAlgebra.isFrobeniusForm_iff.mpr
    ⟨⟨fun x y ↦ hB.isSymm.eq (x : A) (y : A)⟩, fun x y z ↦ hB.mul_left (x : A) (y : A) (z : A)⟩
end RestrictBilinForm

section IdealMajorana
variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
/-- Every two-sided ideal `I` of a Majorana algebra `(A, X, B)` that is generated as a non-unital
`ℝ`-algebra by `{x : ↥I | (x : A) ∈ X}` inherits a Majorana algebra structure via
`restrictBilinForm I B`. -/
theorem isMajoranaAlgebra_ideal_subtype {X : Set A} {B : LinearMap.BilinForm ℝ A}
    {I : NonAssocAlgebra.Ideal ℝ A} (hM : AxialAlgebra.IsMajoranaAlgebra X B)
    (hadj : NonUnitalAlgebra.adjoin ℝ {x : ↥I | (x : A) ∈ X} = ⊤) :
    AxialAlgebra.IsMajoranaAlgebra {x : ↥I | (x : A) ∈ X} (restrictBilinForm I B) := by
  refine AxialAlgebra.isMajoranaAlgebra_iff.mpr
    ⟨⟨fun _ ha ↦ isPrimitiveAxis_ideal_subtype (hM.isPrimitiveAxis ha), hadj, fun a ha b hb ↦ ?_⟩,
      isFrobeniusForm_restrictBilinForm I hM.isFrobeniusForm,
      fun x hx ↦ hM.pos_def fun h0 ↦ hx (Subtype.ext h0),
      fun _ ha ↦ hM.apply_self_eq_one ha, fun x y ↦ hM.norton_ineq (x : A) (y : A)⟩
  change (AxialAlgebra.miyamoto (isPrimitiveAxis_ideal_subtype (hM.isPrimitiveAxis ha)) b : A) ∈ X
  rw [miyamoto_ideal_subtype_coe]; exact hM.miyamoto_mem ha hb
end IdealMajorana

section IdealSimpleOfIsCompl
variable {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
/-- If `I` and `J` are complementary two-sided ideals of `A`, `J` is maximal, and `↥I` has nonzero
multiplication, then `↥I` is a simple `K`-algebra. -/
theorem isSimple_ideal_of_isCompl {I J : NonAssocAlgebra.Ideal K A}
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) (hmax : J.IsMaximal)
    (hmul : ∃ x y : ↥I, x * y ≠ 0) :
    NonAssocAlgebra.IsSimple K ↥I := by
  rcases hmul with ⟨x, y, hxy⟩
  have hnotJ : (x : A) * (y : A) ∉ J := fun hmemJ ↦ by
    have hmem : ((x * y : ↥I) : A) ∈ I.toSubmodule ⊓ J.toSubmodule := ⟨(x * y).2, hmemJ⟩
    rw [hIJ.inf_eq_bot, Submodule.mem_bot] at hmem; exact hxy (Subtype.ext hmem)
  exact (NonAssocAlgebra.isSimple_congr (NonAssocAlgebra.Ideal.quotientEquivOfIsCompl hIJ)).mp
    (J.isSimple_quotient_of_isMaximal hmax ⟨x, y, hnotJ⟩)
end IdealSimpleOfIsCompl

/-! ### 2. Quotient axial algebras and induced Frobenius forms -/

section QuotientAxesDef
variable {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
/-- Image in `A ⧸ I` of the generating axes in `X` lying outside the two-sided ideal `I`. -/
@[expose] def quotientAxes (I : NonAssocAlgebra.Ideal K A) (X : Set A) : Set (A ⧸ I) :=
  I.mkQ '' (X \ (I : Set A))
/-- Unfolding characterization of `Papers.arxiv_2602_11984.quotientAxes`. -/
theorem quotientAxes_def (I : NonAssocAlgebra.Ideal K A) (X : Set A) :
    quotientAxes I X = I.mkQ '' (X \ (I : Set A)) := rfl
@[simp, grind =] theorem mem_quotientAxes_iff {I : NonAssocAlgebra.Ideal K A} {X : Set A}
    {y : A ⧸ I} :
    y ∈ quotientAxes I X ↔ ∃ a ∈ X, a ∉ I ∧ I.mkQ a = y := by
  simp only [quotientAxes_def, Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, and_assoc]
end QuotientAxesDef

section QuotientAxial
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]
/-- For any `F`-axis `a : A` and two-sided ideal `I`, the `μ`-eigenspace of `I.mkQ a` in `A ⧸ I`
is the image under `I.mkQ` of the `μ`-eigenspace of `a` in `A`. -/
theorem eigenspace_mkQ_eq_map {F : AxialAlgebra.FusionLaw K} (I : NonAssocAlgebra.Ideal K A)
    {a : A} (ha : AxialAlgebra.IsAxis F a) (μ : K) :
    AxialAlgebra.eigenspace K (I.mkQ a) μ =
      (AxialAlgebra.eigenspace K a μ).map (NonAssocAlgebra.Ideal.homToLinearMap I.mkQ) := by
  refine le_antisymm (fun y hy ↦ ?_) ?_
  · classical
    obtain ⟨u, rfl⟩ := I.mkQ_surjective y
    set w : A := a * u - μ • u
    have hw : w ∈ I := NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mp <| by
      rw [map_sub, map_mul, map_smul, (AxialAlgebra.mem_eigenspace_iff K).mp hy, sub_self]
    obtain ⟨S, hS, hzero, hsum⟩ := AxialAlgebra.exists_finset_sum_eigenProj ha u
    have hw_sum : ∑ ν ∈ S, (ν - μ) • AxialAlgebra.eigenProj ha ν u = w := by
      simp only [w, sub_smul, Finset.sum_sub_distrib]
      rw [← Finset.smul_sum,
        Finset.sum_congr rfl fun ν _ ↦ (AxialAlgebra.mul_eigenProj ha ν u).symm,
        ← Finset.mul_sum, hsum]
    have hproj_mem : ∀ ν ∈ S, ν ≠ μ → AxialAlgebra.eigenProj ha ν u ∈ I := fun ν hνS hνμ ↦ by
      have hproj_w : AxialAlgebra.eigenProj ha ν w = (ν - μ) • AxialAlgebra.eigenProj ha ν u := by
        simp only [AxialAlgebra.eigenProj_eq_of_sum ha hS
          (fun τ _ ↦ Submodule.smul_mem _ _ (AxialAlgebra.eigenProj_mem_eigenspace ha τ u)) hw_sum,
          hνS, ↓reduceIte]
      have hwν : (ν - μ) • AxialAlgebra.eigenProj ha ν u ∈ I :=
        hproj_w ▸ AxialAlgebra.eigenProj_mem_of_mul_mem ha (I := I.toSubmodule)
          (fun x hx ↦ I.mul_mem_left a hx) hw ν
      simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hνμ)] using I.smul_mem (ν - μ)⁻¹ hwν
    have hdiff_mem : u - AxialAlgebra.eigenProj ha μ u ∈ I := by
      by_cases hμS : μ ∈ S
      · rw [show u - AxialAlgebra.eigenProj ha μ u =
            ∑ ν ∈ S.erase μ, AxialAlgebra.eigenProj ha ν u by
          nth_rw 1 [← hsum]; exact (Finset.sum_erase_eq_sub hμS).symm]
        exact I.toSubmodule.sum_mem fun ν hν ↦
          hproj_mem ν (Finset.mem_of_mem_erase hν) (Finset.ne_of_mem_erase hν)
      · rw [hzero μ hμS, sub_zero, ← hsum]
        exact I.toSubmodule.sum_mem fun ν hνS ↦ hproj_mem ν hνS fun hEq ↦ hμS (hEq ▸ hνS)
    refine ⟨AxialAlgebra.eigenProj ha μ u, AxialAlgebra.eigenProj_mem_eigenspace ha μ u, ?_⟩
    rw [NonAssocAlgebra.Ideal.homToLinearMap_apply, eq_comm, ← sub_eq_zero, ← map_sub]
    exact NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr hdiff_mem
  · rintro _ ⟨x, hx, rfl⟩
    rw [NonAssocAlgebra.Ideal.homToLinearMap_apply, AxialAlgebra.mem_eigenspace_iff, ← map_mul,
      (AxialAlgebra.mem_eigenspace_iff K).mp hx, map_smul]
/-- For any `F`-axis `a : A`, two-sided ideal `I`, and subset `T : Set K`, the `T`-eigenspace sum
of `I.mkQ a` in `A ⧸ I` is the image under `I.mkQ` of `eigenspaceSum K a T`. -/
theorem eigenspaceSum_mkQ_eq_map {F : AxialAlgebra.FusionLaw K} (I : NonAssocAlgebra.Ideal K A)
    {a : A} (ha : AxialAlgebra.IsAxis F a) (T : Set K) :
    AxialAlgebra.eigenspaceSum K (I.mkQ a) T =
      (AxialAlgebra.eigenspaceSum K a T).map (NonAssocAlgebra.Ideal.homToLinearMap I.mkQ) := by
  simp only [AxialAlgebra.eigenspaceSum_def, eigenspace_mkQ_eq_map I ha, Submodule.map_iSup]
/-- If `a : A` is an `F`-axis and `a ∉ I`, then `I.mkQ a` is an `F`-axis in `A ⧸ I`. -/
theorem isAxis_mkQ_of_notMem {F : AxialAlgebra.FusionLaw K} {I : NonAssocAlgebra.Ideal K A}
    {a : A} (ha : AxialAlgebra.IsAxis F a) (haI : a ∉ I) :
    AxialAlgebra.IsAxis F (I.mkQ a) := by
  refine AxialAlgebra.isAxis_iff.mpr
    ⟨ha.one_mem, fun h0 ↦ haI (NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mp h0),
      by rw [← map_mul, ha.mul_self], ?_, fun μ hμ ν hν x hx y hy ↦ ?_⟩
  · rw [eigenspaceSum_mkQ_eq_map I ha, ha.eigenspaceSum_eq_top, Submodule.map_top,
      LinearMap.range_eq_top]; exact I.mkQ_surjective
  · rw [eigenspace_mkQ_eq_map I ha μ] at hx; rw [eigenspace_mkQ_eq_map I ha ν] at hy
    rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    rw [eigenspaceSum_mkQ_eq_map I ha]
    exact ⟨x₀ * y₀, ha.mul_mem_eigenspaceSum hμ hν hx₀ hy₀, map_mul I.mkQ x₀ y₀⟩
/-- If `a : A` is a primitive `F`-axis and `a ∉ I`, then `I.mkQ a` is a primitive `F`-axis in
`A ⧸ I`. -/
theorem isPrimitiveAxis_mkQ_of_notMem {F : AxialAlgebra.FusionLaw K}
    {I : NonAssocAlgebra.Ideal K A} {a : A} (ha : AxialAlgebra.IsPrimitiveAxis F a)
    (haI : a ∉ I) :
    AxialAlgebra.IsPrimitiveAxis F (I.mkQ a) := by
  refine AxialAlgebra.isPrimitiveAxis_iff_isAxis_and_eigenspace_one.mpr
    ⟨isAxis_mkQ_of_notMem ha.isAxis haI, ?_⟩
  rw [eigenspace_mkQ_eq_map I ha.isAxis 1, ha.eigenspace_one, Submodule.map_span,
    Set.image_singleton, NonAssocAlgebra.Ideal.homToLinearMap_apply]
private theorem adjoin_quotientAxes_eq_top (I : NonAssocAlgebra.Ideal K A) {X : Set A}
    (hadj : let _ : IsScalarTower K A A := isScalarTower_of_comm
      NonUnitalAlgebra.adjoin K X = ⊤) :
    NonUnitalAlgebra.adjoin K (quotientAxes I X) = ⊤ := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  have hmap_top : NonUnitalAlgebra.adjoin K (I.mkQ '' X) = ⊤ := by
    rw [← NonUnitalAlgHom.map_adjoin, hadj, NonUnitalAlgebra.map_top,
      NonUnitalAlgebra.range_eq_top]; exact I.mkQ_surjective
  have himg_sub : I.mkQ '' X ⊆ insert (0 : A ⧸ I) (quotientAxes I X) := by
    rintro _ ⟨a, haX, rfl⟩; by_cases haI : a ∈ I
    · exact Or.inl (NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr haI)
    · exact Or.inr (mem_quotientAxes_iff.mpr ⟨a, haX, haI, rfl⟩)
  refine top_unique ?_
  rw [← adjoin_insert_zero (K := K) (quotientAxes I X), ← hmap_top]
  exact NonUnitalAlgebra.adjoin_mono himg_sub
/-- Every quotient `A ⧸ I` of an `F`-axial algebra `(A, X)` is an `F`-axial algebra generated by
`quotientAxes I X`. -/
theorem isAxialAlgebra_quotient {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsAxialAlgebra K F X) (I : NonAssocAlgebra.Ideal K A) :
    AxialAlgebra.IsAxialAlgebra K F (quotientAxes I X) := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  refine AxialAlgebra.isAxialAlgebra_iff.mpr ⟨?_, adjoin_quotientAxes_eq_top I hAX.adjoin_eq_top⟩
  intro y hy; rcases mem_quotientAxes_iff.mp hy with ⟨a, haX, haI, rfl⟩
  exact isAxis_mkQ_of_notMem (hAX.isAxis haX) haI
/-- Every quotient `A ⧸ I` of a primitive `F`-axial algebra `(A, X)` is a primitive `F`-axial
algebra generated by `quotientAxes I X`. -/
theorem isPrimitiveAxialAlgebra_quotient {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) (I : NonAssocAlgebra.Ideal K A) :
    AxialAlgebra.IsPrimitiveAxialAlgebra K F (quotientAxes I X) := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  refine AxialAlgebra.isPrimitiveAxialAlgebra_iff.mpr
    ⟨?_, adjoin_quotientAxes_eq_top I hAX.adjoin_eq_top⟩
  intro y hy; rcases mem_quotientAxes_iff.mp hy with ⟨a, haX, haI, rfl⟩
  exact isPrimitiveAxis_mkQ_of_notMem (hAX.isPrimitiveAxis haX) haI
end QuotientAxial

section FrobeniusQuotientForm
variable {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A] [Module K A]
/-- Induced `K`-bilinear form on `A ⧸ I` descended from a Frobenius form `B` on `A` whose radical
contains `I`. -/
@[expose] def frobeniusQuotientForm (I : NonAssocAlgebra.Ideal K A) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B)
    (hI : I.toSubmodule ≤ AxialAlgebra.frobeniusRadical B) :
    LinearMap.BilinForm K (A ⧸ I) :=
  have hker_right : ∀ x : A, I.toSubmodule ≤ LinearMap.ker (B x) := fun x y hy ↦ by
    rw [LinearMap.mem_ker, hB.isSymm.eq x y]
    exact AxialAlgebra.mem_frobeniusRadical_iff.mp (hI hy) x
  let Φ : A →ₗ[K] (A ⧸ I) →ₗ[K] K :=
    { toFun := fun x ↦ I.toSubmodule.liftQ (B x) (hker_right x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext <| I.mkQ_surjective.forall.mpr fun y ↦ by
        change B (x₁ + x₂) y = B x₁ y + B x₂ y; rw [map_add, LinearMap.add_apply]
      map_smul' := fun r x ↦ LinearMap.ext <| I.mkQ_surjective.forall.mpr fun y ↦ by
        change B (r • x) y = r • B x y; rw [map_smul, LinearMap.smul_apply] }
  I.toSubmodule.liftQ Φ fun x hx ↦ LinearMap.mem_ker.mpr <|
    LinearMap.ext <| I.mkQ_surjective.forall.mpr fun y ↦
      AxialAlgebra.mem_frobeniusRadical_iff.mp (hI hx) y
@[simp, grind =] theorem frobeniusQuotientForm_mkQ (I : NonAssocAlgebra.Ideal K A)
    {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B)
    (hI : I.toSubmodule ≤ AxialAlgebra.frobeniusRadical B) (x y : A) :
    frobeniusQuotientForm I hB hI (I.mkQ x) (I.mkQ y) = B x y := rfl
/-- The induced bilinear form `frobeniusQuotientForm I hB hI` on `A ⧸ I` is a Frobenius form. -/
theorem isFrobeniusForm_frobeniusQuotientForm (I : NonAssocAlgebra.Ideal K A)
    {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B)
    (hI : I.toSubmodule ≤ AxialAlgebra.frobeniusRadical B) :
    AxialAlgebra.IsFrobeniusForm (frobeniusQuotientForm I hB hI) := by
  refine AxialAlgebra.isFrobeniusForm_iff.mpr
    ⟨⟨I.mkQ_surjective.forall₂.mpr fun x y ↦ hB.isSymm.eq x y⟩,
      I.mkQ_surjective.forall₃.mpr fun x y z ↦ ?_⟩
  rw [← map_mul, ← map_mul, frobeniusQuotientForm_mkQ, frobeniusQuotientForm_mkQ]
  exact hB.mul_left x y z
@[simp, grind =] theorem frobeniusQuotientForm_eq_zero_iff (I : NonAssocAlgebra.Ideal K A)
    {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B)
    (hI : I.toSubmodule ≤ AxialAlgebra.frobeniusRadical B) :
    frobeniusQuotientForm I hB hI = 0 ↔ B = 0 := by
  refine ⟨fun h0 ↦ LinearMap.BilinForm.ext fun x y ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← frobeniusQuotientForm_mkQ I hB hI x y, h0]; simp only [LinearMap.zero_apply]
  · refine LinearMap.BilinForm.ext (I.mkQ_surjective.forall₂.mpr fun x y ↦ ?_)
    rw [frobeniusQuotientForm_mkQ, h0]; simp only [LinearMap.zero_apply]
/-- The induced Frobenius form on `A ⧸ I` is nonzero if and only if `B` is nonzero. -/
theorem frobeniusQuotientForm_ne_zero_iff (I : NonAssocAlgebra.Ideal K A)
    {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B)
    (hI : I.toSubmodule ≤ AxialAlgebra.frobeniusRadical B) :
    frobeniusQuotientForm I hB hI ≠ 0 ↔ B ≠ 0 :=
  not_congr (frobeniusQuotientForm_eq_zero_iff I hB hI)
/-- When `I.toSubmodule = AxialAlgebra.frobeniusRadical B`, the induced Frobenius form on
`A ⧸ I` has trivial radical (`⊥`). -/
theorem frobeniusRadical_frobeniusQuotientForm_eq_bot (I : NonAssocAlgebra.Ideal K A)
    {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B)
    (hEq : I.toSubmodule = AxialAlgebra.frobeniusRadical B) :
    AxialAlgebra.frobeniusRadical (frobeniusQuotientForm I hB hEq.le) = ⊥ := by
  rw [Submodule.eq_bot_iff]; refine I.mkQ_surjective.forall.mpr fun x hx ↦ ?_
  have hx_rad : x ∈ AxialAlgebra.frobeniusRadical B :=
    AxialAlgebra.mem_frobeniusRadical_iff.mpr fun y ↦ by
      simpa only [frobeniusQuotientForm_mkQ] using
        AxialAlgebra.mem_frobeniusRadical_iff.mp hx (I.mkQ y)
  exact NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr
    (NonAssocAlgebra.Ideal.mem_toSubmodule.mp (hEq.symm ▸ hx_rad))
end FrobeniusQuotientForm

/-! ### 3. Two-dimensional `{1, -1}`-axial algebra `Ryba2D` over `ℚ` -/

section RybaFusionLaw
/-- Group-type fusion law on `{1, -1} ⊆ ℚ` with `1 ⋆ 1 = (-1) ⋆ (-1) = {1}` and
`1 ⋆ (-1) = (-1) ⋆ 1 = {-1}`. -/
@[expose] def rybaFusionLaw : AxialAlgebra.FusionLaw ℚ where
  carrier := {1, -1}
  star μ ν :=
    {ω | ((μ = 1 ∧ ν = 1) ∨ (μ = -1 ∧ ν = -1)) ∧ ω = 1 ∨
         ((μ = 1 ∧ ν = -1) ∨ (μ = -1 ∧ ν = 1)) ∧ ω = -1}
  star_symm _ _ := by ext; simp only [Set.mem_ofPred_eq]; grind
  star_subset_carrier _ _ _ hω := by
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hω ⊢; grind
  star_eq_empty_of_notMem_left _ _ hμ := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hμ; grind
@[simp, grind =] theorem rybaFusionLaw_carrier : rybaFusionLaw.carrier = {1, -1} := rfl
/-- The eigenvalue `0` does not belong to `rybaFusionLaw.carrier`. -/
theorem zero_notMem_rybaFusionLaw : (0 : ℚ) ∉ rybaFusionLaw.carrier := by norm_num
@[simp, grind =] theorem rybaFusionLaw_star_one_one : rybaFusionLaw.star 1 1 = {1} := by
  ext; simp only [rybaFusionLaw, Set.mem_ofPred_eq, Set.mem_singleton_iff]; norm_num
@[simp, grind =] theorem rybaFusionLaw_star_one_neg_one : rybaFusionLaw.star 1 (-1) = {-1} := by
  ext; simp only [rybaFusionLaw, Set.mem_ofPred_eq, Set.mem_singleton_iff]; norm_num
@[simp, grind =] theorem rybaFusionLaw_star_neg_one_one : rybaFusionLaw.star (-1) 1 = {-1} := by
  ext; simp only [rybaFusionLaw, Set.mem_ofPred_eq, Set.mem_singleton_iff]; norm_num
@[simp, grind =] theorem rybaFusionLaw_star_neg_one_neg_one :
    rybaFusionLaw.star (-1) (-1) = {1} := by
  ext; simp only [rybaFusionLaw, Set.mem_ofPred_eq, Set.mem_singleton_iff]; norm_num
end RybaFusionLaw

/-- Two-dimensional commutative nonassociative `ℚ`-algebra `Ryba2D` (`3C(-1)` / para-Hurwitz
algebra of `ℚ(√-3)`), with product
`(x₁, y₁) * (x₂, y₂) = (x₁ x₂ - (3/4) y₁ y₂, -(x₁ y₂ + y₁ x₂))`. -/
@[ext]
structure Ryba2D where
  /-- First rational coordinate (along the axis `a0`). -/
  x : ℚ
  /-- Second rational coordinate (along the `-1`-eigenvector `v0`). -/
  y : ℚ

namespace Ryba2D
/-- Coordinate injection `Ryba2D → (ℚ × ℚ)`. -/
@[expose] def toProd (u : Ryba2D) : ℚ × ℚ := (u.x, u.y)
/-- `Ryba2D.toProd` is injective. -/
theorem toProd_injective : Function.Injective toProd :=
  fun _ _ h ↦ Ryba2D.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
/-- Zero vector `(0, 0)` in `Ryba2D`. -/
instance instZero : Zero Ryba2D := ⟨⟨0, 0⟩⟩
/-- Componentwise addition on `Ryba2D`. -/
instance instAdd : Add Ryba2D := ⟨fun u w ↦ ⟨u.x + w.x, u.y + w.y⟩⟩
/-- Componentwise negation on `Ryba2D`. -/
instance instNeg : Neg Ryba2D := ⟨fun u ↦ ⟨-u.x, -u.y⟩⟩
/-- Componentwise subtraction on `Ryba2D`. -/
instance instSub : Sub Ryba2D := ⟨fun u w ↦ ⟨u.x - w.x, u.y - w.y⟩⟩
/-- Componentwise scalar multiplication on `Ryba2D`. -/
instance instSMul {S : Type*} [SMul S ℚ] : SMul S Ryba2D :=
  ⟨fun s u ↦ ⟨s • u.x, s • u.y⟩⟩
/-- Para-Hurwitz commutative nonassociative multiplication on `Ryba2D`. -/
instance instMul : Mul Ryba2D :=
  ⟨fun u w ↦ ⟨u.x * w.x - (3 / 4 : ℚ) * u.y * w.y, -(u.x * w.y + u.y * w.x)⟩⟩
@[simp, grind =] theorem zero_x : (0 : Ryba2D).x = 0 := rfl
@[simp, grind =] theorem zero_y : (0 : Ryba2D).y = 0 := rfl
@[simp, grind =] theorem add_x (u w : Ryba2D) : (u + w).x = u.x + w.x := rfl
@[simp, grind =] theorem add_y (u w : Ryba2D) : (u + w).y = u.y + w.y := rfl
@[simp, grind =] theorem neg_x (u : Ryba2D) : (-u).x = -u.x := rfl
@[simp, grind =] theorem neg_y (u : Ryba2D) : (-u).y = -u.y := rfl
@[simp, grind =] theorem sub_x (u w : Ryba2D) : (u - w).x = u.x - w.x := rfl
@[simp, grind =] theorem sub_y (u w : Ryba2D) : (u - w).y = u.y - w.y := rfl
@[simp, grind =] theorem smul_x {S : Type*} [SMul S ℚ] (s : S) (u : Ryba2D) :
    (s • u).x = s • u.x := rfl
@[simp, grind =] theorem smul_y {S : Type*} [SMul S ℚ] (s : S) (u : Ryba2D) :
    (s • u).y = s • u.y := rfl
@[simp, grind =] theorem mul_x (u w : Ryba2D) :
    (u * w).x = u.x * w.x - (3 / 4 : ℚ) * u.y * w.y := rfl
@[simp, grind =] theorem mul_y (u w : Ryba2D) :
    (u * w).y = -(u.x * w.y + u.y * w.x) := rfl
/-- Additive abelian group structure on `Ryba2D`. -/
instance instAddCommGroup : AddCommGroup Ryba2D :=
  toProd_injective.addCommGroup toProd rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Non-unital commutative nonassociative ring structure on `Ryba2D`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing Ryba2D where
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
/-- `ℚ`-vector space structure on `Ryba2D`. -/
instance instModule : Module ℚ Ryba2D :=
  Function.Injective.module ℚ ⟨⟨toProd, rfl⟩, fun _ _ ↦ rfl⟩ toProd_injective fun _ _ ↦ rfl
/-- Right scalar commutativity on `Ryba2D`. -/
@[expose] instance instSMulCommClass : SMulCommClass ℚ Ryba2D Ryba2D where
  smul_comm _ _ _ := by ext <;> simp <;> ring
/-- Left scalar associativity on `Ryba2D`. -/
@[expose] instance instIsScalarTower : IsScalarTower ℚ Ryba2D Ryba2D where
  smul_assoc _ _ _ := by ext <;> simp <;> ring
/-- First generating primitive axis `a0 = (1, 0)` of `Ryba2D`. -/
@[expose] def a0 : Ryba2D := ⟨1, 0⟩
/-- Basis `-1`-eigenvector `v0 = (0, 1)` of `a0` in `Ryba2D`. -/
@[expose] def v0 : Ryba2D := ⟨0, 1⟩
/-- Second generating primitive axis `a1 = (-1/2, 1)` of `Ryba2D`. -/
@[expose] def a1 : Ryba2D := ⟨-1 / 2, 1⟩
/-- Two-element generating set `{a0, a1}` of primitive axes in `Ryba2D`. -/
@[expose] def axes : Set Ryba2D := {a0, a1}
/-- Unfolding characterization of `Ryba2D.axes`. -/
theorem axes_def : axes = ({a0, a1} : Set Ryba2D) := rfl
@[simp, grind =] theorem a0_x : a0.x = 1 := rfl
@[simp, grind =] theorem a0_y : a0.y = 0 := rfl
@[simp, grind =] theorem v0_x : v0.x = 0 := rfl
@[simp, grind =] theorem v0_y : v0.y = 1 := rfl
@[simp, grind =] theorem a1_x : a1.x = -1 / 2 := rfl
@[simp, grind =] theorem a1_y : a1.y = 1 := rfl
/-- `Ryba2D` is nontrivial (`0 ≠ a0`). -/
@[expose] instance instNontrivial : Nontrivial Ryba2D :=
  ⟨⟨0, a0, fun h ↦ zero_ne_one (congrArg x h)⟩⟩
@[simp, grind =] theorem a0_mul_a0 : a0 * a0 = a0 := by ext <;> norm_num
@[simp, grind =] theorem a0_mul_v0 : a0 * v0 = -v0 := by ext <;> norm_num
@[simp, grind =] theorem v0_mul_v0 : v0 * v0 = (-3 / 4 : ℚ) • a0 := by ext <;> norm_num
/-- Involutive `ℚ`-algebra automorphism of `Ryba2D` exchanging `a0` and `a1`. -/
@[expose] def swapEquiv : Ryba2D ≃ₙₐ[ℚ] Ryba2D where
  toFun u := ⟨-(1 / 2 : ℚ) * u.x + (3 / 4 : ℚ) * u.y, u.x + (1 / 2 : ℚ) * u.y⟩
  invFun u := ⟨-(1 / 2 : ℚ) * u.x + (3 / 4 : ℚ) * u.y, u.x + (1 / 2 : ℚ) * u.y⟩
  left_inv u := by ext <;> simp <;> ring
  right_inv u := by ext <;> simp <;> ring
  map_add' u w := by ext <;> simp <;> ring
  map_smul' r u := by ext <;> simp <;> ring
  map_mul' u w := by ext <;> simp <;> ring
@[simp, grind =] theorem swapEquiv_x (u : Ryba2D) :
    (swapEquiv u).x = -(1 / 2 : ℚ) * u.x + (3 / 4 : ℚ) * u.y := rfl
@[simp, grind =] theorem swapEquiv_y (u : Ryba2D) :
    (swapEquiv u).y = u.x + (1 / 2 : ℚ) * u.y := rfl
@[simp] theorem swapEquiv_symm : swapEquiv.symm = swapEquiv := rfl
@[simp, grind =] theorem swapEquiv_a0 : swapEquiv a0 = a1 := by ext <;> norm_num
@[simp, grind =] theorem swapEquiv_a1 : swapEquiv a1 = a0 := by ext <;> norm_num
private theorem eq_smul_a0_add_smul_v0 (u : Ryba2D) : u = u.x • a0 + u.y • v0 := by ext <;> simp
private theorem eigenspace_a0_one : AxialAlgebra.eigenspace ℚ a0 1 = ℚ ∙ a0 := by
  refine le_antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [AxialAlgebra.mem_eigenspace_iff] at hu
    have hy : -u.y = u.y := by simpa using congrArg y hu
    have hy0 : u.y = 0 := by linarith
    exact Submodule.mem_span_singleton.mpr ⟨u.x, by ext <;> simp [hy0]⟩
  · rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    exact Submodule.smul_mem _ r (by rw [AxialAlgebra.mem_eigenspace_iff, a0_mul_a0, one_smul])
private theorem eigenspace_a0_neg_one : AxialAlgebra.eigenspace ℚ a0 (-1) = ℚ ∙ v0 := by
  refine le_antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [AxialAlgebra.mem_eigenspace_iff] at hu
    have hx : u.x = -u.x := by simpa using congrArg x hu
    have hx0 : u.x = 0 := by linarith
    exact Submodule.mem_span_singleton.mpr ⟨u.y, by ext <;> simp [hx0]⟩
  · rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    exact Submodule.smul_mem _ r
      (by rw [AxialAlgebra.mem_eigenspace_iff, a0_mul_v0, neg_one_smul])

/-- `a0` is a primitive `rybaFusionLaw`-axis in `Ryba2D`. -/
theorem isPrimitiveAxis_a0 : AxialAlgebra.IsPrimitiveAxis rybaFusionLaw a0 := by
  have ha0_mem : a0 ∈ AxialAlgebra.eigenspace ℚ a0 1 := by
    rw [AxialAlgebra.mem_eigenspace_iff, a0_mul_a0, one_smul]
  have hv0_mem : v0 ∈ AxialAlgebra.eigenspace ℚ a0 (-1) := by
    rw [AxialAlgebra.mem_eigenspace_iff, a0_mul_v0, neg_one_smul]
  refine AxialAlgebra.isPrimitiveAxis_iff.mpr
    ⟨by simp, fun h ↦ one_ne_zero (congrArg x h), a0_mul_a0, eigenspace_a0_one, ?_, ?_⟩
  · rw [eq_top_iff]; intro u _; rw [eq_smul_a0_add_smul_v0 u]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (AxialAlgebra.mem_eigenspaceSum_of_mem ℚ (by simp) ha0_mem))
      (Submodule.smul_mem _ _ (AxialAlgebra.mem_eigenspaceSum_of_mem ℚ (by simp) hv0_mem))
  · intro μ hμ ν hν u hu w hw
    simp only [rybaFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν
    rcases hμ with rfl | rfl <;> rcases hν with rfl | rfl
    · rw [eigenspace_a0_one, Submodule.mem_span_singleton] at hu hw
      rcases hu with ⟨r, rfl⟩; rcases hw with ⟨s, rfl⟩
      rw [rybaFusionLaw_star_one_one, AxialAlgebra.eigenspaceSum_singleton, smul_mul_assoc,
        mul_smul_comm, a0_mul_a0, smul_smul]; exact Submodule.smul_mem _ _ ha0_mem
    · rw [eigenspace_a0_one, Submodule.mem_span_singleton] at hu
      rw [eigenspace_a0_neg_one, Submodule.mem_span_singleton] at hw
      rcases hu with ⟨r, rfl⟩; rcases hw with ⟨s, rfl⟩
      rw [rybaFusionLaw_star_one_neg_one, AxialAlgebra.eigenspaceSum_singleton, smul_mul_assoc,
        mul_smul_comm, a0_mul_v0]
      exact Submodule.smul_mem _ r (Submodule.smul_mem _ s (Submodule.neg_mem _ hv0_mem))
    · rw [eigenspace_a0_neg_one, Submodule.mem_span_singleton] at hu
      rw [eigenspace_a0_one, Submodule.mem_span_singleton] at hw
      rcases hu with ⟨r, rfl⟩; rcases hw with ⟨s, rfl⟩
      rw [rybaFusionLaw_star_neg_one_one, AxialAlgebra.eigenspaceSum_singleton, smul_mul_assoc,
        mul_smul_comm, mul_comm v0 a0, a0_mul_v0]
      exact Submodule.smul_mem _ r (Submodule.smul_mem _ s (Submodule.neg_mem _ hv0_mem))
    · rw [eigenspace_a0_neg_one, Submodule.mem_span_singleton] at hu hw
      rcases hu with ⟨r, rfl⟩; rcases hw with ⟨s, rfl⟩
      rw [rybaFusionLaw_star_neg_one_neg_one, AxialAlgebra.eigenspaceSum_singleton, smul_mul_assoc,
        mul_smul_comm, v0_mul_v0, smul_smul, smul_smul]; exact Submodule.smul_mem _ _ ha0_mem
/-- `a1` is a primitive `rybaFusionLaw`-axis in `Ryba2D`, transported from `a0` by `swapEquiv`. -/
theorem isPrimitiveAxis_a1 : AxialAlgebra.IsPrimitiveAxis rybaFusionLaw a1 := by
  simpa only [NonAssocAlgebra.toLinearEquiv_apply, swapEquiv_a0] using
    isPrimitiveAxis_a0.map_equiv (NonAssocAlgebra.toLinearEquiv swapEquiv) (map_mul swapEquiv)
/-- `Ryba2D` is a primitive `rybaFusionLaw`-axial algebra generated by `Ryba2D.axes`. -/
theorem isPrimitiveAxialAlgebra :
    AxialAlgebra.IsPrimitiveAxialAlgebra ℚ rybaFusionLaw axes := by
  refine AxialAlgebra.isPrimitiveAxialAlgebra_iff.mpr ⟨fun a ha ↦ ?_, ?_⟩
  · rcases ha with rfl | rfl; exacts [isPrimitiveAxis_a0, isPrimitiveAxis_a1]
  · rw [eq_top_iff]; intro u _
    rw [show u = (u.x + (1 / 2 : ℚ) * u.y) • a0 + u.y • a1 by ext <;> simp; ring]
    exact add_mem
      (SMulMemClass.smul_mem _ (NonUnitalAlgebra.subset_adjoin ℚ (Set.mem_insert a0 {a1})))
      (SMulMemClass.smul_mem _ (NonUnitalAlgebra.subset_adjoin ℚ
        (Set.mem_insert_of_mem a0 (Set.mem_singleton a1))))
/-- `Ryba2D` is a simple nonassociative `ℚ`-algebra. -/
theorem isSimple : NonAssocAlgebra.IsSimple ℚ Ryba2D := by
  rw [NonAssocAlgebra.isSimple_iff, NonAssocAlgebra.isNonZeroMul_iff]
  refine ⟨⟨a0, a0, by rw [a0_mul_a0]; exact fun h ↦ one_ne_zero (congrArg x h)⟩, fun I hI ↦ ?_⟩
  rw [or_iff_not_imp_left]; intro hI_ne
  obtain ⟨u, huI, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
  have hau : a0 * u ∈ I := hI.1 a0 u huI
  have hx_mem : (2 * u.x) • a0 ∈ I :=
    (show u + a0 * u = (2 * u.x) • a0 by ext <;> simp; ring) ▸ I.add_mem huI hau
  have hy_mem : (2 * u.y) • v0 ∈ I :=
    (show u - a0 * u = (2 * u.y) • v0 by ext <;> simp; ring) ▸ I.sub_mem huI hau
  have ha0v0 : a0 ∈ I ∧ v0 ∈ I := by
    by_cases hux : u.x = 0
    · have huy : u.y ≠ 0 := fun huy ↦ hu0 (by ext <;> simp [hux, huy])
      have hv0I : v0 ∈ I := by
        simpa only [inv_smul_smul₀ (mul_ne_zero two_ne_zero huy)] using
          I.smul_mem (2 * u.y)⁻¹ hy_mem
      have hv0sq : (-3 / 4 : ℚ) • a0 ∈ I := v0_mul_v0 ▸ hI.1 v0 v0 hv0I
      exact ⟨by simpa only [inv_smul_smul₀ (by norm_num : (-3 / 4 : ℚ) ≠ 0)] using
        I.smul_mem (-3 / 4 : ℚ)⁻¹ hv0sq, hv0I⟩
    · have ha0I : a0 ∈ I := by
        simpa only [inv_smul_smul₀ (mul_ne_zero two_ne_zero hux)] using
          I.smul_mem (2 * u.x)⁻¹ hx_mem
      have hv0a0 : -v0 ∈ I := (by rw [mul_comm, a0_mul_v0] : v0 * a0 = -v0) ▸ hI.1 v0 a0 ha0I
      exact ⟨ha0I, by simpa only [neg_neg] using I.neg_mem hv0a0⟩
  rw [eq_top_iff]; intro w _; rw [eq_smul_a0_add_smul_v0 w]
  exact I.add_mem (I.smul_mem w.x ha0v0.1) (I.smul_mem w.y ha0v0.2)
/-- Positive-definite Frobenius form `B(u, w) = u.x * w.x + (3/4) * u.y * w.y` on `Ryba2D`. -/
@[expose] def frobeniusForm : LinearMap.BilinForm ℚ Ryba2D :=
  LinearMap.mk₂ ℚ (fun u w ↦ u.x * w.x + (3 / 4 : ℚ) * u.y * w.y)
    (fun _ _ _ ↦ by simp only [add_x, add_y]; ring)
    (fun _ _ _ ↦ by simp only [smul_x, smul_y, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [add_x, add_y]; ring)
    (fun _ _ _ ↦ by simp only [smul_x, smul_y, smul_eq_mul]; ring)
@[simp, grind =] theorem frobeniusForm_apply (u w : Ryba2D) :
    frobeniusForm u w = u.x * w.x + (3 / 4 : ℚ) * u.y * w.y := rfl
/-- `Ryba2D.frobeniusForm` is a Frobenius form on `Ryba2D`. -/
theorem isFrobeniusForm : AxialAlgebra.IsFrobeniusForm frobeniusForm :=
  AxialAlgebra.isFrobeniusForm_iff.mpr
    ⟨⟨fun _ _ ↦ by simp only [frobeniusForm_apply]; ring⟩,
      fun _ _ _ ↦ by simp only [frobeniusForm_apply, mul_x, mul_y]; ring⟩
/-- `Ryba2D.frobeniusForm` is nonzero (`frobeniusForm a0 a0 = 1`). -/
theorem frobeniusForm_ne_zero : frobeniusForm ≠ 0 := fun h0 ↦ by
  have h10 : frobeniusForm a0 a0 = 0 := by rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]
  norm_num [a0] at h10
/-- `Ryba2D.frobeniusForm` is strictly positive definite over `ℚ`. -/
theorem pos_def_frobeniusForm (u : Ryba2D) (hu : u ≠ 0) : 0 < frobeniusForm u u := by
  rw [frobeniusForm_apply]
  by_cases hx : u.x = 0
  · have hy : u.y ≠ 0 := fun hy ↦ hu (by ext <;> simp [hx, hy])
    rw [hx, zero_mul, zero_add]; linarith [mul_self_pos.mpr hy]
  · linarith [mul_self_pos.mpr hx, mul_self_nonneg u.y]
/-- Because `Ryba2D.frobeniusForm` is positive definite, its Frobenius radical is `⊥`. -/
theorem frobeniusRadical_eq_bot : AxialAlgebra.frobeniusRadical frobeniusForm = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu; by_contra hu0
  exact (ne_of_gt (pos_def_frobeniusForm u hu0)) (AxialAlgebra.mem_frobeniusRadical_iff.mp hu u)
/-- Zero-form sharpness witness on `Ryba2D`: `(0 : LinearMap.BilinForm ℚ Ryba2D)` is a Frobenius
form whose radical equals `(⊤ : NonAssocAlgebra.Ideal ℚ Ryba2D).toSubmodule`, while the quotient
`Ryba2D ⧸ (⊤ : NonAssocAlgebra.Ideal ℚ Ryba2D)` is not simple. -/
theorem not_isSimple_quotient_top :
    AxialAlgebra.IsFrobeniusForm (0 : LinearMap.BilinForm ℚ Ryba2D) ∧
      (⊤ : NonAssocAlgebra.Ideal ℚ Ryba2D).toSubmodule =
        AxialAlgebra.frobeniusRadical (0 : LinearMap.BilinForm ℚ Ryba2D) ∧
      ¬ NonAssocAlgebra.IsSimple ℚ (Ryba2D ⧸ (⊤ : NonAssocAlgebra.Ideal ℚ Ryba2D)) := by
  refine ⟨AxialAlgebra.isFrobeniusForm_iff.mpr ⟨⟨fun _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩, ?_, ?_⟩
  · ext u; simp
  · rw [NonAssocAlgebra.isSimple_iff, NonAssocAlgebra.isNonZeroMul_iff]
    rintro ⟨⟨u, w, huw⟩, -⟩
    exact huw (Subsingleton.elim (α := Ryba2D ⧸ (⊤ : Submodule ℚ Ryba2D)) (u * w) 0)
/-- `Ryba2D` is genuinely non-associative: `(a0 * a0) * v0 = -v0 ≠ v0 = a0 * (a0 * v0)`. -/
theorem not_mul_assoc : ∃ x y z : Ryba2D, (x * y) * z ≠ x * (y * z) := by
  refine ⟨a0, a0, v0, fun h ↦ ?_⟩
  rw [a0_mul_a0, a0_mul_v0, mul_neg, a0_mul_v0, neg_neg] at h
  have hy := congrArg y h
  norm_num at hy
/-- For the zero Frobenius form `B = 0` on `Ryba2D`, the quotient
`Ryba2D ⧸ frobeniusRadicalIdeal hB0` has trivial multiplication and is therefore not simple. -/
theorem not_isSimple_quotient_frobeniusRadical_zero :
    ∃ hB0 : AxialAlgebra.IsFrobeniusForm (0 : LinearMap.BilinForm ℚ Ryba2D),
      ¬ NonAssocAlgebra.IsSimple ℚ (Ryba2D ⧸ frobeniusRadicalIdeal hB0) := by
  refine ⟨not_isSimple_quotient_top.1, ?_⟩
  rw [NonAssocAlgebra.isSimple_iff, NonAssocAlgebra.isNonZeroMul_iff]
  rintro ⟨⟨u, _w, huw⟩, -⟩
  obtain ⟨x, rfl⟩ := (frobeniusRadicalIdeal not_isSimple_quotient_top.1).mkQ_surjective u
  have hx : x ∈ frobeniusRadicalIdeal not_isSimple_quotient_top.1 :=
    (mem_frobeniusRadicalIdeal_iff not_isSimple_quotient_top.1).mpr fun _ ↦ rfl
  rw [NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr hx, zero_mul] at huw
  exact huw rfl
end Ryba2D

end Papers.arxiv_2602_11984
