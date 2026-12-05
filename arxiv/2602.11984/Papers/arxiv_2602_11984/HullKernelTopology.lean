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
Papers/arxiv_2602_11984/README.md.
-/
public import Papers.arxiv_2602_11984.QuotientAndExamples
public import Papers.arxiv_2602_11984.RadicalsAndBlocks

/-!
# Semisimplicity Modulo the Jacobson Radical and Discrete Hull-Kernel Topology

Structure theory of primitive axial algebras modulo the Jacobson radical and the induced
hull-kernel topology on maximal two-sided ideals, over arbitrary fields and without any Frobenius
form assumption:

1. **Perfection and hull-kernel closure**: every axial algebra is perfect ($A^2 = A$), so the
   topological closure of any subset of `NonAssocAlgebra.MaximalIdeal K A` coincides with its
   hull-kernel closure `NonAssocAlgebra.hullKernelClosure`.
2. **Semisimplicity when $J(A) = 0$**: in any primitive $\mathcal{F}$-axial algebra `(A, X)` with
   trivial Jacobson radical, every block `blockOfClass K X c` has a complementary maximal ideal in
   `A`, is a simple primitive $\mathcal{F}$-axial algebra generated precisely by the axes in `c`,
   and `A` decomposes as the internal direct sum of its blocks.
3. **Semisimplicity modulo $J(A)$**: for any primitive $\mathcal{F}$-axial algebra `(A, X)`, the
   quotient `A ⧸ NonAssocAlgebra.jacobsonRadical K A` is the internal direct sum of its simple
   primitive $\mathcal{F}$-axial block ideals.
4. **Discreteness of the hull-kernel topology**: every subset of
   `NonAssocAlgebra.MaximalIdeal K A` equals its hull-kernel closure, and the hull-kernel topology
   on `NonAssocAlgebra.MaximalIdeal K A` is discrete for every primitive $\mathcal{F}$-axial
   algebra `A`.

## Main declarations

- **Perfection and hull-kernel closure**:
  `Papers.arxiv_2602_11984.isPerfect_of_isAxialAlgebra`,
  `Papers.arxiv_2602_11984.closure_eq_hullKernelClosure_of_isAxialAlgebra`.
- **Semisimplicity under trivial Jacobson radical**:
  `Papers.arxiv_2602_11984.exists_isMaximal_isCompl_blockOfClass_of_jacobsonRadical_eq_bot`,
  `Papers.arxiv_2602_11984.isSimple_blockOfClass_of_jacobsonRadical_eq_bot`,
  `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_blockOfClass_of_jacobsonRadical_eq_bot`,
  `Papers.arxiv_2602_11984.mem_blockOfClass_iff_mk_eq_of_jacobsonRadical_eq_bot`,
  `Papers.arxiv_2602_11984.blockOfClass_axes_eq_of_jacobsonRadical_eq_bot`,
  `Papers.arxiv_2602_11984.inf_blockOfClass_eq_bot_of_ne_of_jacobsonRadical_eq_bot`,
  `Papers.arxiv_2602_11984.mul_eq_zero_of_mem_blockOfClass_of_jacobsonRadical_eq_bot`,
  `Papers.arxiv_2602_11984.isInternal_blockOfClass_of_jacobsonRadical_eq_bot`,
  `Papers.arxiv_2602_11984.semisimple_of_jacobsonRadical_eq_bot`.
- **Semisimplicity modulo the Jacobson radical**:
  `Papers.arxiv_2602_11984.isSimple_quotient_jacobsonRadical_block`,
  `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_quotient_jacobsonRadical_block`,
  `Papers.arxiv_2602_11984.isInternal_quotient_jacobsonRadical_block`,
  `Papers.arxiv_2602_11984.semisimple_quotient_jacobsonRadical`.
- **Discreteness of the hull-kernel topology**:
  `Papers.arxiv_2602_11984.hullKernelClosure_eq_self`,
  `Papers.arxiv_2602_11984.discreteTopology_maximalIdeal`.

## Source correspondence

- `Radical.tex` (arXiv:2602.11984v1, Section 8, lines 694--783):
  - Hull-kernel closure definition (Definition 8.1, lines 699--707):
    `Papers.arxiv_2602_11984.isPerfect_of_isAxialAlgebra`,
    `Papers.arxiv_2602_11984.closure_eq_hullKernelClosure_of_isAxialAlgebra`.
  - Semisimplicity when $J(A) = 0$ (Proposition 8.2, lines 718--760):
    `Papers.arxiv_2602_11984.exists_isMaximal_isCompl_blockOfClass_of_jacobsonRadical_eq_bot`,
    `Papers.arxiv_2602_11984.isSimple_blockOfClass_of_jacobsonRadical_eq_bot`,
    `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_blockOfClass_of_jacobsonRadical_eq_bot`,
    `Papers.arxiv_2602_11984.mem_blockOfClass_iff_mk_eq_of_jacobsonRadical_eq_bot`,
    `Papers.arxiv_2602_11984.blockOfClass_axes_eq_of_jacobsonRadical_eq_bot`,
    `Papers.arxiv_2602_11984.inf_blockOfClass_eq_bot_of_ne_of_jacobsonRadical_eq_bot`,
    `Papers.arxiv_2602_11984.mul_eq_zero_of_mem_blockOfClass_of_jacobsonRadical_eq_bot`,
    `Papers.arxiv_2602_11984.isInternal_blockOfClass_of_jacobsonRadical_eq_bot`,
    `Papers.arxiv_2602_11984.semisimple_of_jacobsonRadical_eq_bot`.
  - Semisimplicity of $A / J(A)$ (`\label{modulo Jacobson}`, Corollary 8.3, lines 764--767):
    `Papers.arxiv_2602_11984.isSimple_quotient_jacobsonRadical_block`,
    `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_quotient_jacobsonRadical_block`,
    `Papers.arxiv_2602_11984.isInternal_quotient_jacobsonRadical_block`,
    `Papers.arxiv_2602_11984.semisimple_quotient_jacobsonRadical`.
  - Discreteness of the hull-kernel topology (Proposition 8.4, lines 771--783):
    `Papers.arxiv_2602_11984.hullKernelClosure_eq_self`,
    `Papers.arxiv_2602_11984.discreteTopology_maximalIdeal`.

## Formalization Notes

None.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2602_11984

/-! ### 1. Perfection and hull-kernel closure on axial algebras -/

section HullKernelClosure
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]

/-- Every $\mathcal{F}$-axial algebra `A` is perfect ($A^2 = A$). -/
theorem isPerfect_of_isAxialAlgebra {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsAxialAlgebra K F X) :
    NonAssocAlgebra.IsPerfect K A := by
  rw [NonAssocAlgebra.isPerfect_iff, eq_top_iff, ← hAX.span_mul_eq_top, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  exact NonAssocAlgebra.mul_mem_squareSubmodule x y

/-- In any $\mathcal{F}$-axial algebra `A`, the topological closure of a subset `S` of maximal
two-sided ideals coincides with its hull-kernel closure
$\{J \mid \bigcap_{I \in S} I \subseteq J\}$. -/
theorem closure_eq_hullKernelClosure_of_isAxialAlgebra {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsAxialAlgebra K F X) (S : Set (NonAssocAlgebra.MaximalIdeal K A)) :
    closure S = NonAssocAlgebra.hullKernelClosure S :=
  NonAssocAlgebra.closure_eq_hullKernelClosure (isPerfect_of_isAxialAlgebra hAX) S

end HullKernelClosure

/-! ### 2. Semisimplicity when the Jacobson radical is trivial -/

section ComapMaximalHelper
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]

private lemma sup_eq_top_of_isMaximal_of_not_le {I J : NonAssocAlgebra.Ideal K A}
    (hJmax : J.IsMaximal) (hIJ : ¬ I ≤ J) :
    I ⊔ J = ⊤ :=
  ((NonAssocAlgebra.Ideal.isMaximal_iff J).mp hJmax).2 (I ⊔ J)
    (lt_of_le_of_ne le_sup_right fun hEq ↦ hIJ (le_sup_left.trans hEq.symm.le))

private lemma isMaximal_comap_subtype_of_not_le (hperf : NonAssocAlgebra.IsPerfect K A)
    {I J : NonAssocAlgebra.Ideal K A} (hJmax : J.IsMaximal) (hIJ : ¬ I ≤ J) :
    (J.comap I.subtype).IsMaximal := by
  have hsup : I.toSubmodule ⊔ J.toSubmodule = ⊤ := by
    simpa only [← NonAssocAlgebra.Ideal.toSubmodule_sup, NonAssocAlgebra.Ideal.toSubmodule_top]
      using congrArg NonAssocAlgebra.Ideal.toSubmodule (sup_eq_top_of_isMaximal_of_not_le hJmax hIJ)
  let K₀ : NonAssocAlgebra.Ideal K ↥I := J.comap I.subtype
  let f : ↥I →ₙₐ[K] A ⧸ J := J.mkQ.comp I.subtype
  have hker : K₀ ≤ NonAssocAlgebra.Ideal.ker f := fun x hx ↦
    NonAssocAlgebra.Ideal.mem_ker.mpr
      (NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr (NonAssocAlgebra.Ideal.mem_comap.mp hx))
  let g : (↥I ⧸ K₀) →ₙₐ[K] A ⧸ J := K₀.liftQ f hker
  have hg_inj : Function.Injective g :=
    K₀.mkQ_surjective.forall₂.mpr fun x₁ x₂ hEq ↦ by
      have hsub : f (x₁ - x₂) = 0 := by
        rw [← K₀.liftQ_mkQ f hker (x₁ - x₂), map_sub]
        exact sub_eq_zero.mpr hEq
      have hmem : x₁ - x₂ ∈ K₀ :=
        NonAssocAlgebra.Ideal.mem_comap.mpr (NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mp hsub)
      exact sub_eq_zero.mp (NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr hmem)
  have hg_surj : Function.Surjective g := fun q ↦ by
    obtain ⟨z, rfl⟩ := J.mkQ_surjective q
    rcases Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : z ∈ _) with ⟨x, hx, y, hy, rfl⟩
    refine ⟨K₀.mkQ ⟨x, hx⟩, ?_⟩
    change J.mkQ x = J.mkQ (x + y)
    rw [map_add, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr hy, add_zero]
  let e : (↥I ⧸ K₀) ≃ₙₐ[K] A ⧸ J :=
    { toEquiv := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
      map_mul' := map_mul g
      map_add' := map_add g
      map_smul' := map_smul g }
  exact K₀.isMaximal_of_isSimple_quotient
    ((NonAssocAlgebra.isSimple_congr e).mpr
      (J.isSimple_quotient_of_isMaximal_of_isPerfect hperf hJmax))

end ComapMaximalHelper

section SemisimpleOfJacobsonEqBot
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]

private lemma exists_isMaximal_isCompl_axialBlock_of_jacobsonRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hJ : NonAssocAlgebra.jacobsonRadical K A = ⊥) {a : A} (ha : a ∈ X) :
    ∃ J : NonAssocAlgebra.Ideal K A, J.IsMaximal ∧
      IsCompl (axialBlock K a).toSubmodule J.toSubmodule := by
  set I := axialBlock K a
  have ha_prim := hAX.isPrimitiveAxis ha
  have hperf := isPerfect_of_isAxialAlgebra hAX.isAxialAlgebra
  have haI : a ∈ I := self_mem_axialBlock a
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦
    ha_prim.ne_zero (NonAssocAlgebra.Ideal.mem_bot.mp (hbot ▸ haI))
  have hnot_le_jac : ¬ I ≤ NonAssocAlgebra.jacobsonRadical K A := fun hle ↦
    hI_ne_bot (le_bot_iff.mp (hJ ▸ hle))
  rw [NonAssocAlgebra.le_jacobsonRadical_iff] at hnot_le_jac
  push Not at hnot_le_jac
  rcases hnot_le_jac with ⟨J, hJmax, hIJ⟩
  have hJ_comap : (J.comap I.subtype).IsMaximal := isMaximal_comap_subtype_of_not_le hperf hJmax hIJ
  have hinf_le_all : ∀ J' : NonAssocAlgebra.Ideal K A, J'.IsMaximal → I ⊓ J ≤ J' :=
    fun J' hJ'max ↦ by
      by_cases hIJ' : I ≤ J'
      · exact inf_le_left.trans hIJ'
      · have hJ'_comap : (J'.comap I.subtype).IsMaximal :=
          isMaximal_comap_subtype_of_not_le hperf hJ'max hIJ'
        have hEq_comap : J.comap I.subtype = J'.comap I.subtype := by
          by_contra hne
          have hnot_le_comap : ¬ J'.comap I.subtype ≤ J.comap I.subtype := fun hle ↦
            hne ((eq_or_lt_of_le hle).elim Eq.symm fun hlt ↦
              (hJ_comap.ne_top
                (((NonAssocAlgebra.Ideal.isMaximal_iff _).mp hJ'_comap).2 _ hlt)).elim)
          have hsup_comap : (⨆ b : Bool, cond b (J.comap I.subtype) (J'.comap I.subtype)) = ⊤ := by
            rw [iSup_bool_eq, sup_comm]
            exact sup_eq_top_of_isMaximal_of_not_le hJ_comap hnot_le_comap
          let a₀ : ↥I := ⟨a, self_mem_axialBlock a⟩
          obtain ⟨b, hb⟩ :=
            exists_mem_of_iSup_eq_top (isPrimitiveAxis_ideal_subtype (a := a₀) ha_prim) hsup_comap
          cases b
          · exact hIJ' (axialBlock_le_iff.mpr (NonAssocAlgebra.Ideal.mem_comap.mp hb))
          · exact hIJ (axialBlock_le_iff.mpr (NonAssocAlgebra.Ideal.mem_comap.mp hb))
        intro x hx
        rcases NonAssocAlgebra.Ideal.mem_inf.mp hx with ⟨hxI, hxJ⟩
        have hmem : (⟨x, hxI⟩ : ↥I) ∈ J'.comap I.subtype :=
          hEq_comap ▸ NonAssocAlgebra.Ideal.mem_comap.mpr hxJ
        exact NonAssocAlgebra.Ideal.mem_comap.mp hmem
  have hinf_bot : I ⊓ J = ⊥ :=
    le_bot_iff.mp (hJ ▸ NonAssocAlgebra.le_jacobsonRadical_iff.mpr hinf_le_all)
  have hsup_top : I ⊔ J = ⊤ := sup_eq_top_of_isMaximal_of_not_le hJmax hIJ
  refine ⟨J, hJmax, IsCompl.of_eq ?_ ?_⟩
  · rw [← NonAssocAlgebra.Ideal.toSubmodule_inf, hinf_bot, NonAssocAlgebra.Ideal.toSubmodule_bot]
  · rw [← NonAssocAlgebra.Ideal.toSubmodule_sup, hsup_top, NonAssocAlgebra.Ideal.toSubmodule_top]

/-- In a primitive $\mathcal{F}$-axial algebra `(A, X)` with trivial Jacobson radical, every block
`blockOfClass K X c` admits a complementary maximal two-sided ideal in `A`. -/
theorem exists_isMaximal_isCompl_blockOfClass_of_jacobsonRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hJ : NonAssocAlgebra.jacobsonRadical K A = ⊥)
    (c : Quotient (axisEquivSetoid K X)) :
    ∃ J : NonAssocAlgebra.Ideal K A, J.IsMaximal ∧
      IsCompl (blockOfClass K X c).toSubmodule J.toSubmodule := by
  refine Quotient.inductionOn c fun ⟨a, ha⟩ ↦ ?_
  rw [blockOfClass_mk]
  exact exists_isMaximal_isCompl_axialBlock_of_jacobsonRadical_eq_bot hAX hJ ha

/-- In a primitive $\mathcal{F}$-axial algebra `(A, X)` with trivial Jacobson radical, every block
`blockOfClass K X c` is a simple `K`-algebra. -/
theorem isSimple_blockOfClass_of_jacobsonRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hJ : NonAssocAlgebra.jacobsonRadical K A = ⊥)
    (c : Quotient (axisEquivSetoid K X)) :
    NonAssocAlgebra.IsSimple K ↥(blockOfClass K X c) := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exists_rep c
  obtain ⟨J, hJmax, hCompl⟩ :=
    exists_isMaximal_isCompl_blockOfClass_of_jacobsonRadical_eq_bot hAX hJ
      (Quotient.mk (axisEquivSetoid K X) ⟨a, ha⟩)
  have ha_mem : a ∈ blockOfClass K X (Quotient.mk (axisEquivSetoid K X) ⟨a, ha⟩) := by
    rw [blockOfClass_mk]; exact self_mem_axialBlock a
  let a₀ : ↥(blockOfClass K X (Quotient.mk (axisEquivSetoid K X) ⟨a, ha⟩)) := ⟨a, ha_mem⟩
  refine isSimple_ideal_of_isCompl hCompl hJmax ⟨a₀, a₀, fun h0 ↦ ?_⟩
  have hmul : (a₀ : A) * (a₀ : A) = 0 := congrArg Subtype.val h0
  rw [(hAX.isPrimitiveAxis ha).mul_self] at hmul
  exact (hAX.isPrimitiveAxis ha).ne_zero hmul

/-- In a primitive $\mathcal{F}$-axial algebra `(A, X)` with trivial Jacobson radical, every block
`blockOfClass K X c` is a primitive $\mathcal{F}$-axial algebra generated by the axes of `X` lying
in `blockOfClass K X c`. -/
theorem isPrimitiveAxialAlgebra_blockOfClass_of_jacobsonRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hJ : NonAssocAlgebra.jacobsonRadical K A = ⊥)
    (c : Quotient (axisEquivSetoid K X)) :
    AxialAlgebra.IsPrimitiveAxialAlgebra K F
      {x : ↥(blockOfClass K X c) | (x : A) ∈ X} := by
  obtain ⟨J, -, hCompl⟩ := exists_isMaximal_isCompl_blockOfClass_of_jacobsonRadical_eq_bot hAX hJ c
  refine isPrimitiveAxialAlgebra_ideal_of_isCompl hCompl hAX fun b hbX ↦ ?_
  have hsup : (⨆ d : Bool, cond d (blockOfClass K X c) J) = ⊤ := by
    rw [iSup_bool_eq, ← NonAssocAlgebra.Ideal.toSubmodule_inj,
      NonAssocAlgebra.Ideal.toSubmodule_sup, NonAssocAlgebra.Ideal.toSubmodule_top]
    exact hCompl.sup_eq_top
  obtain ⟨d, hd⟩ := exists_mem_of_iSup_eq_top (hAX.isPrimitiveAxis hbX) hsup
  cases d
  · exact Or.inr hd
  · exact Or.inl hd

/-- In a primitive $\mathcal{F}$-axial algebra `(A, X)` with trivial Jacobson radical, a generating
axis `b ∈ X` belongs to `blockOfClass K X c` if and only if its equivalence class equals `c`. -/
theorem mem_blockOfClass_iff_mk_eq_of_jacobsonRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hJ : NonAssocAlgebra.jacobsonRadical K A = ⊥)
    {c : Quotient (axisEquivSetoid K X)} {b : A} (hb : b ∈ X) :
    b ∈ blockOfClass K X c ↔ Quotient.mk (axisEquivSetoid K X) ⟨b, hb⟩ = c := by
  refine ⟨fun hbI ↦ ?_, fun hEq ↦ ?_⟩
  · set I := blockOfClass K X c
    have hS := isSimple_blockOfClass_of_jacobsonRadical_eq_bot hAX hJ c
    let K₀ : NonAssocAlgebra.Ideal K ↥I := (axialBlock K b).comap I.subtype
    have hK₀_ne_bot : K₀.toSubmodule ≠ ⊥ := fun hbot ↦ by
      have hmem : (⟨b, hbI⟩ : ↥I) ∈ K₀.toSubmodule :=
        NonAssocAlgebra.Ideal.mem_toSubmodule.mpr
          (NonAssocAlgebra.Ideal.mem_comap.mpr (self_mem_axialBlock b))
      rw [hbot, Submodule.mem_bot] at hmem
      exact (hAX.isPrimitiveAxis hb).ne_zero (congrArg Subtype.val hmem)
    have hK₀_top : K₀.toSubmodule = ⊤ :=
      (((NonAssocAlgebra.isSimple_iff K ↥I).mp hS).2 K₀.toSubmodule
        K₀.isTwoSidedIdealSubmodule_toSubmodule).resolve_left hK₀_ne_bot
    have hI_le : I ≤ axialBlock K b := fun x hxI ↦
      NonAssocAlgebra.Ideal.mem_comap.mp
        (NonAssocAlgebra.Ideal.mem_toSubmodule.mp
          (hK₀_top ▸ Submodule.mem_top : (⟨x, hxI⟩ : ↥I) ∈ _))
    have hEq_block : axialBlock K b = I := le_antisymm (axialBlock_le_iff.mpr hbI) hI_le
    obtain ⟨⟨a, ha⟩, hrep⟩ := Quotient.exists_rep c
    have hEq_ax : axialBlock K b = axialBlock K a := by
      calc axialBlock K b = blockOfClass K X c := hEq_block
        _ = blockOfClass K X (Quotient.mk (axisEquivSetoid K X) ⟨a, ha⟩) := by rw [← hrep]
        _ = axialBlock K a := blockOfClass_mk ⟨a, ha⟩
    exact (Quotient.sound ((axisEquivSetoid_rel_iff K).mpr
      (axisEquivalent_iff.mpr hEq_ax))).trans hrep
  · subst hEq
    rw [blockOfClass_mk]
    exact self_mem_axialBlock b

/-- When `jacobsonRadical K A = ⊥`, the generating axes of `blockOfClass K X c` inherited from `X`
are precisely the representatives of the equivalence class `c`. -/
theorem blockOfClass_axes_eq_of_jacobsonRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hJ : NonAssocAlgebra.jacobsonRadical K A = ⊥)
    (c : Quotient (axisEquivSetoid K X)) :
    {x : ↥(blockOfClass K X c) | (x : A) ∈ X} =
      {x : ↥(blockOfClass K X c) |
        ∃ hx : (x : A) ∈ X, Quotient.mk (axisEquivSetoid K X) ⟨(x : A), hx⟩ = c} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ ⟨hx, (mem_blockOfClass_iff_mk_eq_of_jacobsonRadical_eq_bot hAX hJ hx).mp x.2⟩,
    fun ⟨hx, _⟩ ↦ hx⟩

/-- In a primitive $\mathcal{F}$-axial algebra `(A, X)` with trivial Jacobson radical, distinct
blocks have trivial intersection (`⊥`). -/
theorem inf_blockOfClass_eq_bot_of_ne_of_jacobsonRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hJ : NonAssocAlgebra.jacobsonRadical K A = ⊥)
    {c c' : Quotient (axisEquivSetoid K X)} (hne : c ≠ c') :
    blockOfClass K X c ⊓ blockOfClass K X c' = ⊥ := by
  set I := blockOfClass K X c
  set I' := blockOfClass K X c'
  have hS := isSimple_blockOfClass_of_jacobsonRadical_eq_bot hAX hJ c
  let K₀ : NonAssocAlgebra.Ideal K ↥I := I'.comap I.subtype
  rcases ((NonAssocAlgebra.isSimple_iff K ↥I).mp hS).2 K₀.toSubmodule
    K₀.isTwoSidedIdealSubmodule_toSubmodule with hbot | htop
  · ext z
    rw [NonAssocAlgebra.Ideal.mem_inf, NonAssocAlgebra.Ideal.mem_bot]
    refine ⟨fun ⟨hzI, hzI'⟩ ↦ ?_, fun hz ↦ hz ▸ ⟨I.zero_mem, I'.zero_mem⟩⟩
    have hmem : (⟨z, hzI⟩ : ↥I) ∈ K₀.toSubmodule :=
      NonAssocAlgebra.Ideal.mem_toSubmodule.mpr (NonAssocAlgebra.Ideal.mem_comap.mpr hzI')
    rw [hbot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · exfalso
    obtain ⟨⟨a, ha⟩, hrep⟩ := Quotient.exists_rep c
    have haI : a ∈ I := by
      change a ∈ blockOfClass K X c
      rw [← hrep, blockOfClass_mk]
      exact self_mem_axialBlock a
    have haI' : a ∈ I' :=
      NonAssocAlgebra.Ideal.mem_comap.mp
        (NonAssocAlgebra.Ideal.mem_toSubmodule.mp
          (htop ▸ Submodule.mem_top : (⟨a, haI⟩ : ↥I) ∈ _))
    have hEq' : Quotient.mk (axisEquivSetoid K X) ⟨a, ha⟩ = c' :=
      (mem_blockOfClass_iff_mk_eq_of_jacobsonRadical_eq_bot hAX hJ ha).mp haI'
    exact hne (hrep.symm.trans hEq')

/-- In a primitive $\mathcal{F}$-axial algebra `(A, X)` with trivial Jacobson radical, elements of
distinct blocks annihilate one another. -/
theorem mul_eq_zero_of_mem_blockOfClass_of_jacobsonRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hJ : NonAssocAlgebra.jacobsonRadical K A = ⊥)
    {c c' : Quotient (axisEquivSetoid K X)} (hne : c ≠ c')
    {x y : A} (hx : x ∈ blockOfClass K X c) (hy : y ∈ blockOfClass K X c') :
    x * y = 0 := by
  have hmem : x * y ∈ blockOfClass K X c ⊓ blockOfClass K X c' :=
    NonAssocAlgebra.Ideal.mem_inf.mpr
      ⟨(blockOfClass K X c).mul_mem_right hx y, (blockOfClass K X c').mul_mem_left x hy⟩
  rwa [inf_blockOfClass_eq_bot_of_ne_of_jacobsonRadical_eq_bot hAX hJ hne,
    NonAssocAlgebra.Ideal.mem_bot] at hmem

/-- Every primitive $\mathcal{F}$-axial algebra `(A, X)` with trivial Jacobson radical decomposes as
the internal direct sum of its block ideals `blockOfClass K X c`. -/
theorem isInternal_blockOfClass_of_jacobsonRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    {instDec : DecidableEq (Quotient (axisEquivSetoid K X))}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hJ : NonAssocAlgebra.jacobsonRadical K A = ⊥) :
    DirectSum.IsInternal
      (fun c : Quotient (axisEquivSetoid K X) ↦ (blockOfClass K X c).toSubmodule) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.mpr fun c ↦ Submodule.disjoint_def.mpr fun u hu hu_other ↦ ?_, ?_⟩
  · have hmul_zero : ∀ y ∈ blockOfClass K X c, u * y = 0 := fun y hy ↦
      Submodule.iSup_induction
        (fun c' : Quotient (axisEquivSetoid K X) ↦
          ⨆ (_ : c' ≠ c), (blockOfClass K X c').toSubmodule)
        (motive := fun w ↦ w * y = 0) hu_other
        (fun c' w hw ↦ by
          by_cases hc' : c' = c
          · subst hc'
            simp only [ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hw
            rw [hw, zero_mul]
          · rw [iSup_pos hc'] at hw
            exact mul_eq_zero_of_mem_blockOfClass_of_jacobsonRadical_eq_bot hAX hJ hc' hw hy)
        (zero_mul y)
        fun w₁ w₂ hw₁ hw₂ ↦ by rw [add_mul, hw₁, hw₂, add_zero]
    have hann :
        (⟨u, hu⟩ : ↥(blockOfClass K X c)) ∈
          NonAssocAlgebra.annihilator K ↥(blockOfClass K X c) :=
      NonAssocAlgebra.mem_annihilator_iff.mpr fun z ↦
        ⟨Subtype.ext (hmul_zero (z : A) z.2),
          Subtype.ext ((mul_comm (z : A) u).trans (hmul_zero (z : A) z.2))⟩
    rw [NonAssocAlgebra.IsSimple.annihilator_eq_bot
      (isSimple_blockOfClass_of_jacobsonRadical_eq_bot hAX hJ c), Submodule.mem_bot] at hann
    exact congrArg Subtype.val hann
  · simpa only [← NonAssocAlgebra.Ideal.toSubmodule_iSup, NonAssocAlgebra.Ideal.toSubmodule_top]
      using congrArg NonAssocAlgebra.Ideal.toSubmodule
        (biSup_blockOfClass_eq_top hAX.isAxialAlgebra)

/-- Semisimplicity of primitive axial algebras with trivial Jacobson radical: every block
`blockOfClass K X c` is a simple primitive $\mathcal{F}$-axial algebra, and `A` is the internal
direct sum of its blocks. -/
theorem semisimple_of_jacobsonRadical_eq_bot
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    {instDec : DecidableEq (Quotient (axisEquivSetoid K X))}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (hJ : NonAssocAlgebra.jacobsonRadical K A = ⊥) :
    (∀ c : Quotient (axisEquivSetoid K X),
      NonAssocAlgebra.IsSimple K ↥(blockOfClass K X c) ∧
      AxialAlgebra.IsPrimitiveAxialAlgebra K F
        {x : ↥(blockOfClass K X c) | (x : A) ∈ X}) ∧
    DirectSum.IsInternal
      (fun c : Quotient (axisEquivSetoid K X) ↦ (blockOfClass K X c).toSubmodule) :=
  ⟨fun c ↦
      ⟨isSimple_blockOfClass_of_jacobsonRadical_eq_bot hAX hJ c,
        isPrimitiveAxialAlgebra_blockOfClass_of_jacobsonRadical_eq_bot hAX hJ c⟩,
    isInternal_blockOfClass_of_jacobsonRadical_eq_bot hAX hJ⟩

end SemisimpleOfJacobsonEqBot

/-! ### 3. Semisimplicity modulo the Jacobson radical -/

section ModuloJacobsonRadical
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]

/-- For any primitive $\mathcal{F}$-axial algebra `(A, X)`, every block of the quotient
`A ⧸ NonAssocAlgebra.jacobsonRadical K A` with respect to
`quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X` is a simple `K`-algebra. -/
theorem isSimple_quotient_jacobsonRadical_block {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (c : Quotient (axisEquivSetoid K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X))) :
    NonAssocAlgebra.IsSimple K
      ↥(blockOfClass K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X) c) :=
  isSimple_blockOfClass_of_jacobsonRadical_eq_bot
    (isPrimitiveAxialAlgebra_quotient hAX (NonAssocAlgebra.jacobsonRadical K A))
    NonAssocAlgebra.jacobsonRadical_quotient_eq_bot c

/-- For any primitive $\mathcal{F}$-axial algebra `(A, X)`, every block of the quotient
`A ⧸ NonAssocAlgebra.jacobsonRadical K A` is a primitive $\mathcal{F}$-axial algebra generated by
the quotient axes lying inside that block. -/
theorem isPrimitiveAxialAlgebra_quotient_jacobsonRadical_block
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (c : Quotient (axisEquivSetoid K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X))) :
    AxialAlgebra.IsPrimitiveAxialAlgebra K F
      {x : ↥(blockOfClass K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X) c) |
        (x : A ⧸ NonAssocAlgebra.jacobsonRadical K A) ∈
          quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X} :=
  isPrimitiveAxialAlgebra_blockOfClass_of_jacobsonRadical_eq_bot
    (isPrimitiveAxialAlgebra_quotient hAX (NonAssocAlgebra.jacobsonRadical K A))
    NonAssocAlgebra.jacobsonRadical_quotient_eq_bot c

/-- For any primitive $\mathcal{F}$-axial algebra `(A, X)`, the quotient
`A ⧸ NonAssocAlgebra.jacobsonRadical K A` decomposes as the internal direct sum of its block
ideals. -/
theorem isInternal_quotient_jacobsonRadical_block {F : AxialAlgebra.FusionLaw K} {X : Set A}
    {instDec : DecidableEq
      (Quotient (axisEquivSetoid K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X)))}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) :
    DirectSum.IsInternal
      (fun c : Quotient
          (axisEquivSetoid K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X)) ↦
        (blockOfClass K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X) c).toSubmodule) :=
  isInternal_blockOfClass_of_jacobsonRadical_eq_bot
    (isPrimitiveAxialAlgebra_quotient hAX (NonAssocAlgebra.jacobsonRadical K A))
    NonAssocAlgebra.jacobsonRadical_quotient_eq_bot

/-- Every quotient `A ⧸ NonAssocAlgebra.jacobsonRadical K A` of a primitive $\mathcal{F}$-axial
algebra `(A, X)` is the internal direct sum of its simple primitive $\mathcal{F}$-axial block
ideals. -/
theorem semisimple_quotient_jacobsonRadical {F : AxialAlgebra.FusionLaw K} {X : Set A}
    {instDec : DecidableEq
      (Quotient (axisEquivSetoid K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X)))}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) :
    (∀ c : Quotient (axisEquivSetoid K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X)),
      NonAssocAlgebra.IsSimple K
        ↥(blockOfClass K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X) c) ∧
      AxialAlgebra.IsPrimitiveAxialAlgebra K F
        {x : ↥(blockOfClass K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X) c) |
          (x : A ⧸ NonAssocAlgebra.jacobsonRadical K A) ∈
            quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X}) ∧
    DirectSum.IsInternal
      (fun c : Quotient
          (axisEquivSetoid K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X)) ↦
        (blockOfClass K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X) c).toSubmodule) :=
  semisimple_of_jacobsonRadical_eq_bot
    (isPrimitiveAxialAlgebra_quotient hAX (NonAssocAlgebra.jacobsonRadical K A))
    NonAssocAlgebra.jacobsonRadical_quotient_eq_bot

end ModuloJacobsonRadical

/-! ### 4. Discreteness of the hull-kernel topology -/

section DiscreteHullKernel
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]

/-- For any primitive $\mathcal{F}$-axial algebra `A`, the hull-kernel topology on
`NonAssocAlgebra.MaximalIdeal K A` is discrete. -/
theorem discreteTopology_maximalIdeal {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) :
    DiscreteTopology (NonAssocAlgebra.MaximalIdeal K A) := by
  classical
  have hdiscQ :
      DiscreteTopology
        (NonAssocAlgebra.MaximalIdeal K (A ⧸ NonAssocAlgebra.jacobsonRadical K A)) :=
    NonAssocAlgebra.discreteTopology_maximalIdeal_of_isInternal
      (blockOfClass K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X))
      (isInternal_quotient_jacobsonRadical_block hAX)
      (isSimple_quotient_jacobsonRadical_block hAX)
  exact @Homeomorph.discreteTopology _ _ _ _ hdiscQ
    (NonAssocAlgebra.maximalIdealQuotientHomeomorph (R := K) (A := A)).symm

/-- In any primitive $\mathcal{F}$-axial algebra `A`, every subset `S` of
`NonAssocAlgebra.MaximalIdeal K A` equals its hull-kernel closure. -/
theorem hullKernelClosure_eq_self {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (S : Set (NonAssocAlgebra.MaximalIdeal K A)) :
    NonAssocAlgebra.hullKernelClosure S = S := by
  rw [← closure_eq_hullKernelClosure_of_isAxialAlgebra hAX.isAxialAlgebra S]
  exact @closure_discrete _ _ (discreteTopology_maximalIdeal hAX) S

end DiscreteHullKernel

end Papers.arxiv_2602_11984
