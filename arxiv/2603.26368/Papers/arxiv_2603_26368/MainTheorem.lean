module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Minimal
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2603_26368.IntersectionAlgebra
public import Papers.arxiv_2603_26368.TightRelations
public import TauCeti.RepresentationTheory.Induction.Restriction
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import TauCeti.RepresentationTheory.GroupAlgebra.Average
import TauCeti.RepresentationTheory.Invariants

/-!
# Parabolic Subgroups, Kernel of `Φ_F(M)`, and Main Functor Morphing Theorem

Formalization of Section 4 of Meir (*The Image of Functor Morphing*, `arXiv:2603.26368v1`):
1. **Definition 4.6 (`parabolicSubgroup`, $P_G$)**: subgroup `{φ ∈ Aut F | range (φ - 𝟙 F) ≤ G}`,
   monotonicity, conjugation `g P_G g⁻¹ = P_{g(G)}`, and boundary cases `P_⊥ = ⊥`, `P_⊤ = ⊤`.
2. **Averaging idempotent (`parabolicAvgIdem`, $e_{P_G}$)**: antipode self-duality, idempotence,
   and annihilation characterization via `P_G`-invariants.
3. **Splitting, alternating sums, and Proposition 4.8**: projection `tightProj` from relation
   chains to `K[Aut F]`, non-vanishing of `altCoeff (graphSubfunctor α ⊔ sndSubfunctor G) α`
   for semisimple `G`, explicit `tightProj (altSumFinsupp K H)` formulas, and exact generator
   description of `ker (phiMap K M F)` as a two-sided ideal.
4. **Theorem B (Part 2), Theorem 4.9 (`thm:main`), Corollary 4.10, and Lemma 4.11**:
   explicit parabolic-invariants criterion for `IsFunctorMorphing K M F U`, bijectivity of
   `phiMap K M F` for large multiplicities, trivial-representation criterion for all simple
   representations to functor-morph, and reduction to minimal `Z`-redundant semisimple
   subfunctors.

## Source correspondence
* `arXiv:2603.26368v1`, Intro (Theorems 1.2–1.3), Section 2.1 (Theorem B part 2), and
  Section 4 (Definition 4.6, Remark 4.7, Proposition 4.8, Theorem 4.9, Corollary 4.10,
  Lemma 4.11).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe w u v

/-! ### 1. Definition 4.6: Parabolic Subgroups `P_G ⊆ Aut F` -/

section ParabolicSubgroup

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

/-- **Definition 4.6 (`P_G`)**: subgroup of `Aut F` consisting of automorphisms `φ` satisfying
`AddSubfunctor.range (φ.asIso.hom - 𝟙 F) ≤ G`. -/
@[expose] def parabolicSubgroup {F : AddFunctorCat M_fam} (G : AddSubfunctor F) :
    Subgroup (Aut F) where
  carrier := { φ : Aut F | AddSubfunctor.range (φ.asIso.hom - 𝟙 F) ≤ G }
  one_mem' N y hy := by
    obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
    simp [(G.obj N).zero_mem]
  mul_mem' {φ ψ} hφ hψ N y hy := by
    obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
    rw [AddFunctorCat.hom_sub_app_apply, aut_mul_asIso_hom, AddFunctorCat.hom_comp_app_apply,
      AddFunctorCat.hom_id_app_apply]
    have h1 : φ.asIso.hom.hom.app N (ψ.asIso.hom.hom.app N x) - ψ.asIso.hom.hom.app N x ∈
        G.obj N := hφ N (AddSubfunctor.mem_range.mpr ⟨ψ.asIso.hom.hom.app N x, rfl⟩)
    have h2 : ψ.asIso.hom.hom.app N x - x ∈ G.obj N :=
      hψ N (AddSubfunctor.mem_range.mpr ⟨x, rfl⟩)
    simpa [sub_add_sub_cancel] using (G.obj N).add_mem h1 h2
  inv_mem' {φ} hφ N y hy := by
    obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
    let z := φ.asIso.inv.hom.app N x
    have hxz : φ.asIso.hom.hom.app N z = x := by
      rw [← AddFunctorCat.hom_comp_app_apply, φ.asIso.inv_hom_id,
        AddFunctorCat.hom_id_app_apply]
    have heq : (φ⁻¹.asIso.hom - 𝟙 F).hom.app N x = -((φ.asIso.hom - 𝟙 F).hom.app N z) := by
      rw [AddFunctorCat.hom_sub_app_apply, aut_inv_asIso_hom, AddFunctorCat.hom_id_app_apply,
        AddFunctorCat.hom_sub_app_apply, AddFunctorCat.hom_id_app_apply, hxz, neg_sub]
    rw [heq]
    exact (G.obj N).neg_mem (hφ N (AddSubfunctor.mem_range.mpr ⟨z, rfl⟩))

@[simp] theorem mem_parabolicSubgroup_iff {F : AddFunctorCat M_fam} {G : AddSubfunctor F}
    {φ : Aut F} :
    φ ∈ parabolicSubgroup G ↔ AddSubfunctor.range (φ.asIso.hom - 𝟙 F) ≤ G :=
  Iff.rfl

theorem parabolicSubgroup_mono {F : AddFunctorCat M_fam} {G₁ G₂ : AddSubfunctor F} (h : G₁ ≤ G₂) :
    parabolicSubgroup G₁ ≤ parabolicSubgroup G₂ :=
  fun _ hφ ↦ le_trans hφ h

/-- Conjugation formula `g P_G g⁻¹ = P_{g(G)}` (Section 4). -/
theorem conj_parabolicSubgroup {F : AddFunctorCat M_fam} (g : Aut F) (G : AddSubfunctor F)
    (φ : Aut F) :
    g * φ * g⁻¹ ∈ parabolicSubgroup (AddSubfunctor.map g.asIso.hom G) ↔
      φ ∈ parabolicSubgroup G := by
  rw [mem_parabolicSubgroup_iff, mem_parabolicSubgroup_iff]
  have hbij : ∀ N : AddSpan M_fam, Function.Bijective (g.asIso.hom.hom.app N) :=
    (AddFunctorCat.isIso_iff_bijective_app g.asIso.hom).mp inferInstance
  have hdiff (N : AddSpan M_fam) (x : F.1.obj N) :
      ((g * φ * g⁻¹).asIso.hom - 𝟙 F).hom.app N x =
        g.asIso.hom.hom.app N ((φ.asIso.hom - 𝟙 F).hom.app N (g.asIso.inv.hom.app N x)) := by
    have hgi : g.asIso.hom.hom.app N (g.asIso.inv.hom.app N x) = x := by
      rw [← AddFunctorCat.hom_comp_app_apply, g.asIso.inv_hom_id,
        AddFunctorCat.hom_id_app_apply]
    simp only [AddFunctorCat.hom_sub_app_apply, aut_mul_asIso_hom, aut_inv_asIso_hom,
      AddFunctorCat.hom_comp_app_apply, AddFunctorCat.hom_id_app_apply, map_sub]
    rw [hgi]
  refine ⟨fun h N y hy ↦ ?_, fun h N y hy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
    have hmem := h N (AddSubfunctor.mem_range.mpr ⟨g.asIso.hom.hom.app N x, rfl⟩)
    rw [hdiff, show g.asIso.inv.hom.app N (g.asIso.hom.hom.app N x) = x by
      rw [← AddFunctorCat.hom_comp_app_apply, g.asIso.hom_inv_id,
        AddFunctorCat.hom_id_app_apply]] at hmem
    obtain ⟨z, hz, hzeq⟩ := AddSubfunctor.mem_map.mp hmem
    exact (hbij N).1 hzeq.symm ▸ hz
  · obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
    rw [hdiff]
    exact AddSubfunctor.mem_map.mpr
      ⟨_, h N (AddSubfunctor.mem_range.mpr ⟨g.asIso.inv.hom.app N x, rfl⟩), rfl⟩

@[simp] theorem parabolicSubgroup_bot (F : AddFunctorCat M_fam) :
    parabolicSubgroup (⊥ : AddSubfunctor F) = ⊥ := by
  ext φ
  rw [mem_parabolicSubgroup_iff, Subgroup.mem_bot]
  refine ⟨fun h ↦ Aut.ext (Iso.ext (by
    ext N x
    have hx0 := AddSubgroup.mem_bot.mp (h N (AddSubfunctor.mem_range.mpr ⟨x, rfl⟩))
    exact sub_eq_zero.mp hx0)), fun h N y hy ↦ by
    subst h
    obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
    rw [AddFunctorCat.hom_sub_app_apply, aut_one_asIso_hom, sub_self]
    simp⟩

@[simp] theorem parabolicSubgroup_top (F : AddFunctorCat M_fam) :
    parabolicSubgroup (⊤ : AddSubfunctor F) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ by rw [mem_parabolicSubgroup_iff]; exact le_top

end ParabolicSubgroup

/-! ### 2. Averaging Idempotent `e_{P_G}` in `K[Aut F]` -/

section ParabolicAvgIdem

variable {R : Type u} [Ring R] {ι : Type w} [Finite ι] {M_fam : ι → ModuleCat.{u} R}

/-- Averaging idempotent `e_{P_G} = |P_G|⁻¹ ∑_{γ ∈ P_G} [γ]` in `MonoidAlgebra K (Aut F)`. -/
@[expose] noncomputable def parabolicAvgIdem (K : Type v) [Field K] {F : AddFunctorCat M_fam}
    (G : AddSubfunctor F) : MonoidAlgebra K (Aut F) :=
  (Nat.card (parabolicSubgroup G) : K)⁻¹ •
    ∑ γ ∈ (Set.univ : Set (parabolicSubgroup G)).toFinite.toFinset,
      MonoidAlgebra.single (γ : Aut F) (1 : K)

private lemma parabolicAvgIdem_eq_mapDomain (K : Type v) [Field K]
    {F : AddFunctorCat M_fam} (G : AddSubfunctor F) [Fintype (parabolicSubgroup G)]
    [Invertible (Fintype.card (parabolicSubgroup G) : K)] :
    parabolicAvgIdem K G =
      MonoidAlgebra.mapDomainAlgHom K K (parabolicSubgroup G).subtype
        (GroupAlgebra.average K (parabolicSubgroup G)) := by
  have hfin : (Set.univ : Set (parabolicSubgroup G)).toFinite.toFinset = Finset.univ := by
    ext x; simp
  rw [parabolicAvgIdem, hfin, Nat.card_eq_fintype_card, GroupAlgebra.average, map_smul, map_sum,
    invOf_eq_inv]
  congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply]

private lemma unop_sum' {α β : Type*} [AddCommMonoid α] (s : Finset β) (f : β → αᵐᵒᵖ) :
    MulOpposite.unop (∑ x ∈ s, f x) = ∑ x ∈ s, MulOpposite.unop (f x) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `parabolicAvgIdem K G` is fixed by the antipode `groupAlgebraAntipode`. -/
theorem groupAlgebraAntipode_parabolicAvgIdem (K : Type v) [Field K] {F : AddFunctorCat M_fam}
    (G : AddSubfunctor F) :
    (groupAlgebraAntipode K (Aut F) (parabolicAvgIdem K G)).unop = parabolicAvgIdem K G := by
  rw [parabolicAvgIdem, map_smul, MulOpposite.unop_smul, map_sum, unop_sum']
  congr 1
  simp only [groupAlgebraAntipode_single_one]
  refine Finset.sum_bij (fun γ _ ↦ γ⁻¹)
    (fun γ _ ↦ (Set.univ : Set (parabolicSubgroup G)).toFinite.mem_toFinset.mpr trivial)
    (fun _ _ _ _ h ↦ inv_injective h)
    (fun γ _ ↦ ⟨γ⁻¹, (Set.univ : Set (parabolicSubgroup G)).toFinite.mem_toFinset.mpr trivial,
      inv_inv γ⟩)
    (fun _ _ ↦ rfl)

/-- `parabolicAvgIdem K G` is an idempotent element of `MonoidAlgebra K (Aut F)`. -/
theorem parabolicAvgIdem_mul_self (K : Type v) [Field K] [CharZero K] {F : AddFunctorCat M_fam}
    (G : AddSubfunctor F) :
    parabolicAvgIdem K G * parabolicAvgIdem K G = parabolicAvgIdem K G := by
  let _ : Fintype (parabolicSubgroup G) := Fintype.ofFinite (parabolicSubgroup G)
  let _ : Invertible (Fintype.card (parabolicSubgroup G) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [parabolicAvgIdem_eq_mapDomain, ← map_mul,
    (GroupAlgebra.isIdempotentElem_average K (parabolicSubgroup G)).eq]

theorem asAlgebraHom_parabolicAvgIdem_eq_averageMap (K : Type v) [Field K]
    {F : AddFunctorCat M_fam} (G : AddSubfunctor F) (U : FDRep K (Aut F))
    [Fintype (parabolicSubgroup G)]
    [Invertible (Fintype.card (parabolicSubgroup G) : K)] :
    Representation.asAlgebraHom U.ρ (parabolicAvgIdem K G) =
      Representation.averageMap (U.ρ.comp (parabolicSubgroup G).subtype) := by
  rw [parabolicAvgIdem_eq_mapDomain, Representation.averageMap, ← AlgHom.comp_apply]
  have hcomp : (Representation.asAlgebraHom U.ρ).comp
      (MonoidAlgebra.mapDomainAlgHom K K (parabolicSubgroup G).subtype) =
      Representation.asAlgebraHom (U.ρ.comp (parabolicSubgroup G).subtype) := by
    apply MonoidAlgebra.algHom_ext
    · intro γ
      simp [MonoidAlgebra.mapDomainAlgHom_apply]
    · ext
  exact congrFun (congrArg DFunLike.coe hcomp) _

/-- `parabolicAvgIdem K G` annihilates `U` iff `U` has trivial `P_G`-invariants. -/
theorem asAlgebraHom_parabolicAvgIdem_eq_zero_iff_invariants (K : Type v) [Field K] [CharZero K]
    {F : AddFunctorCat M_fam} (G : AddSubfunctor F) (U : FDRep K (Aut F)) :
    Representation.asAlgebraHom U.ρ (parabolicAvgIdem K G) = 0 ↔
      Representation.invariants (U.ρ.comp (parabolicSubgroup G).subtype) = ⊥ := by
  let _ : Fintype (parabolicSubgroup G) := Fintype.ofFinite (parabolicSubgroup G)
  let _ : Invertible (Fintype.card (parabolicSubgroup G) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [asAlgebraHom_parabolicAvgIdem_eq_averageMap]
  have hproj := Representation.isProj_averageMap (U.ρ.comp (parabolicSubgroup G).subtype)
  refine ⟨fun h0 ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun hbot ↦ LinearMap.ext fun x ↦ ?_⟩
  · rw [← hproj.map_id x hx, h0, LinearMap.zero_apply]; rfl
  · have hx := hproj.map_mem x
    rwa [hbot, Submodule.mem_bot] at hx

private lemma invariants_comp_eq_bot_iff_subsingleton_hom {K : Type v} [Field K]
    {G : Type*} [Group G] (H : Subgroup G) (U : FDRep K G) :
    Representation.invariants (U.ρ.comp H.subtype) = ⊥ ↔
      Subsingleton (𝟙_ (FDRep K H) ⟶ Subgroup.resFDRep H U) := by
  have h1 : Representation.invariants (U.ρ.comp H.subtype) = ⊥ ↔
      Representation.invariants (Subgroup.resFDRep H U).ρ = ⊥ := Iff.rfl
  rw [h1, ← Submodule.subsingleton_iff_eq_bot]
  exact (fdRepHomOneEquivInvariants (Subgroup.resFDRep H U)).toEquiv.subsingleton_congr.symm

/-- `parabolicAvgIdem K G` annihilates `U` iff `Hom_{P_G}(𝟙, U| P_G)` is subsingleton. -/
theorem asAlgebraHom_parabolicAvgIdem_eq_zero_iff (K : Type v) [Field K] [CharZero K]
    {F : AddFunctorCat M_fam} (G : AddSubfunctor F) (U : FDRep K (Aut F)) :
    Representation.asAlgebraHom U.ρ (parabolicAvgIdem K G) = 0 ↔
      Subsingleton (𝟙_ (FDRep K (parabolicSubgroup G)) ⟶
        Subgroup.resFDRep (parabolicSubgroup G) U) :=
  (asAlgebraHom_parabolicAvgIdem_eq_zero_iff_invariants K G U).trans
    (invariants_comp_eq_bot_iff_subsingleton_hom (parabolicSubgroup G) U)

end ParabolicAvgIdem

/-! ### 3. Projection `tightProj`, Non-vanishing of `altCoeff`, and Proposition 4.8 -/

section TightProjAndProp48

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

/-- Projection `(AddSubfunctor (F ⊞ F) →₀ K) →ₗ[K] MonoidAlgebra K (Aut F)` sending
`single (graphSubfunctor α) c ↦ c • of α` and non-`F`-tight generators to `0`. -/
@[expose] noncomputable def tightProj (K : Type v) [Field K] (F : AddFunctorCat M_fam) :
    (AddSubfunctor (F ⊞ F) →₀ K) →ₗ[K] MonoidAlgebra K (Aut F) := by
  classical
  exact Finsupp.linearCombination K fun H : AddSubfunctor (F ⊞ F) ↦
    if hT : IsFTight H then
      MonoidAlgebra.of K (Aut F) ((graphSubfunctorEquiv F).symm ⟨H, hT⟩)
    else 0

@[simp] theorem tightProj_single_graphSubfunctor (K : Type v) [Field K] {F : AddFunctorCat M_fam}
    (α : Aut F) (c : K) :
    tightProj K F (Finsupp.single (graphSubfunctor α) c) = c • MonoidAlgebra.of K (Aut F) α := by
  classical
  have hT := isFTight_graphSubfunctor α
  have hsymm : (graphSubfunctorEquiv F).symm ⟨graphSubfunctor α, hT⟩ = α := by
    have h1 : (⟨graphSubfunctor α, hT⟩ : { H // IsFTight H }) = graphSubfunctorEquiv F α := by
      ext; simp [graphSubfunctorEquiv_apply]
    rw [h1, Equiv.symm_apply_apply]
  rw [tightProj, Finsupp.linearCombination_single, dite_eq_left_of_eq_true (eq_true hT), hsymm]

theorem tightProj_single_of_not_isFTight (K : Type v) [Field K] {F : AddFunctorCat M_fam}
    {H : AddSubfunctor (F ⊞ F)} (hNot : ¬ IsFTight H) (c : K) :
    tightProj K F (Finsupp.single H c) = 0 := by
  classical
  rw [tightProj, Finsupp.linearCombination_single, dite_eq_right_of_eq_false (eq_false hNot),
    smul_zero]

private noncomputable def tightLift (K : Type v) [Field K] (F : AddFunctorCat M_fam) :
    MonoidAlgebra K (Aut F) →ₗ[K] (AddSubfunctor (F ⊞ F) →₀ K) where
  toFun r := Finsupp.mapDomain graphSubfunctor r.coeff
  map_add' r₁ r₂ := by
    change Finsupp.mapDomain graphSubfunctor (r₁.coeff + r₂.coeff) = _
    rw [Finsupp.mapDomain_add]
  map_smul' c r := by
    change Finsupp.mapDomain graphSubfunctor (c • r.coeff) = _
    rw [Finsupp.mapDomain_smul]; rfl

private lemma tightProj_tightLift (K : Type v) [Field K] {F : AddFunctorCat M_fam}
    (r : MonoidAlgebra K (Aut F)) : tightProj K F (tightLift K F r) = r := by
  induction r using MonoidAlgebra.induction_on with
  | of α =>
    have h1 : tightLift K F (MonoidAlgebra.of K (Aut F) α) =
        Finsupp.single (graphSubfunctor α) (1 : K) := by
      change Finsupp.mapDomain graphSubfunctor
        (MonoidAlgebra.of K (Aut F) α).coeff = _
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
    rw [h1, tightProj_single_graphSubfunctor, one_smul]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul _ _ ha => rw [map_smul, map_smul, ha]

private lemma barHomSpanEval_single [Finite ι] [∀ i, Finite (M_fam i)]
    (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ F)) (c : K) :
    barHomSpanEval K M F (Finsupp.single H c) = c • barHomSpanOp K M H := by
  change Finsupp.linearCombination K (fun H ↦ barHomSpanOp K M H) (Finsupp.single H c) = _
  rw [Finsupp.linearCombination_single]

private lemma barHomSpanOp_eq [Finite ι] [∀ i, Finite (M_fam i)]
    (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ F)) :
    barHomSpanOp K M H = thetaMap K M F (End.of (homSpanOp K M H)) := rfl

theorem phiMap_comp_tightProj [Finite ι] [∀ i, Finite (M_fam i)] (K : Type v) [Field K]
    [CharZero K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam)
    (y : AddSubfunctor (F ⊞ F) →₀ K) :
    phiMap K M F (tightProj K F y) = barHomSpanEval K M F y := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | single H c =>
    rw [barHomSpanEval_single]
    by_cases hT : IsFTight H
    · obtain ⟨α, hα⟩ := (graphSubfunctorEquiv F).surjective ⟨H, hT⟩
      have hH : H = graphSubfunctor α := by
        simpa [graphSubfunctorEquiv_apply] using (congrArg Subtype.val hα).symm
      rw [hH, tightProj_single_graphSubfunctor, map_smul, phiMap_of, barHomSpanOp_eq,
        homSpanOp_graphSubfunctor]
    · rw [tightProj_single_of_not_isFTight K hT c, map_zero, barHomSpanOp_eq,
        thetaMap_homSpanOp_eq_zero_of_not_isFTight K M hT, smul_zero]

section AlternatingRelations

private lemma biprodObjAddEquiv_map_app' {A B C D : AddFunctorCat M_fam} (f : A ⟶ B) (g : C ⟶ D)
    (N : AddSpan M_fam) (w : (A ⊞ C).1.obj N) :
    biprodObjAddEquiv B D N ((biprod.map f g).hom.app N w) =
      (f.hom.app N (biprodObjAddEquiv A C N w).1,
        g.hom.app N (biprodObjAddEquiv A C N w).2) := by
  rw [biprodObjAddEquiv_apply, biprodObjAddEquiv_apply, ← AddFunctorCat.hom_comp_app_apply,
    ← AddFunctorCat.hom_comp_app_apply, biprod.map_fst, biprod.map_snd]; rfl

private lemma sndSubfunctor_eq {F : AddFunctorCat M_fam} (G : AddSubfunctor F) :
    sndSubfunctor G = AddSubfunctor.map (biprod.inr : F ⟶ F ⊞ F) G := rfl

private lemma map_biprod_fst_aut_graphSubfunctor {F : AddFunctorCat M_fam} (α γ : Aut F) :
    AddSubfunctor.map (biprod.map α.asIso.hom (𝟙 F)) (graphSubfunctor (γ * α)) =
      graphSubfunctor γ := by
  ext N w
  rw [AddSubfunctor.mem_map, mem_graphSubfunctor_iff]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_graphSubfunctor_iff, aut_mul_asIso_hom, AddFunctorCat.hom_comp_app_apply] at hu
    rw [biprodObjAddEquiv_map_app', AddFunctorCat.hom_id_app_apply, hu]
  · let u := (biprodObjAddEquiv F F N).symm
      (α.asIso.inv.hom.app N (biprodObjAddEquiv F F N w).1, (biprodObjAddEquiv F F N w).2)
    refine ⟨u, (mem_graphSubfunctor_symm_iff (γ * α) N _ _).mpr ?_,
      (biprodObjAddEquiv F F N).injective ?_⟩
    · rw [aut_mul_asIso_hom, AddFunctorCat.hom_comp_app_apply,
        ← AddFunctorCat.hom_comp_app_apply α.asIso.inv α.asIso.hom, α.asIso.inv_hom_id,
        AddFunctorCat.hom_id_app_apply, hw]
    · rw [biprodObjAddEquiv_map_app', AddFunctorCat.hom_id_app_apply]
      simp only [u, AddEquiv.apply_symm_apply, ← AddFunctorCat.hom_comp_app_apply,
        α.asIso.inv_hom_id, AddFunctorCat.hom_id_app_apply, Prod.mk.eta]

private lemma map_biprod_fst_aut_sndSubfunctor {F : AddFunctorCat M_fam} (α : Aut F)
    (G : AddSubfunctor F) :
    AddSubfunctor.map (biprod.map α.asIso.hom (𝟙 F)) (sndSubfunctor G) = sndSubfunctor G := by
  rw [sndSubfunctor_eq, ← AddSubfunctor.map_comp, biprod.inr_map, Category.id_comp]

private lemma map_iso_covBy_iff' {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂)
    (K H : AddSubfunctor F₁) :
    AddSubfunctor.map e.hom K ⋖ AddSubfunctor.map e.hom H ↔ K ⋖ H :=
  ⟨fun h ↦ ⟨(AddSubfunctor.map_iso_lt_iff e).mp h.1, fun _ h1 h2 ↦ h.2
    ((AddSubfunctor.map_iso_lt_iff e).mpr h1) ((AddSubfunctor.map_iso_lt_iff e).mpr h2)⟩,
   fun h ↦ ⟨(AddSubfunctor.map_iso_lt_iff e).mpr h.1, fun _ h1 h2 ↦ h.2
    (by simpa [← AddSubfunctor.map_comp, e.hom_inv_id] using
      (AddSubfunctor.map_iso_lt_iff e.symm).mpr h1) (by simpa [← AddSubfunctor.map_comp,
      e.hom_inv_id] using (AddSubfunctor.map_iso_lt_iff e.symm).mpr h2)⟩⟩

private noncomputable def quotientGraphSubfunctorIso {F : AddFunctorCat M_fam}
    {H : AddSubfunctor (F ⊞ F)} {α : Aut F} (hα : graphSubfunctor α ≤ H) :
    (AddSubfunctor.comap H.ι (graphSubfunctor α)).quotient ≅
      (AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H).toFunctor := by
  let G := AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H
  let ψ₀ : F ⊞ F ⟶ F := biprod.snd - biprod.fst ≫ α.asIso.hom
  have hψ₀ (N : AddSpan M_fam) (w : (F ⊞ F).1.obj N) :
      ψ₀.hom.app N w = (biprodObjAddEquiv F F N w).2 -
        α.asIso.hom.hom.app N (biprodObjAddEquiv F F N w).1 := by
    simp [ψ₀, biprodObjAddEquiv_apply]
  have hrange : AddSubfunctor.range (H.ι ≫ ψ₀) ≤ G := by
    intro N y hy
    obtain ⟨w', rfl⟩ := AddSubfunctor.mem_range.mp hy
    let w := w'.1
    let x := (biprodObjAddEquiv F F N w).1
    let w₁ := (biprodObjAddEquiv F F N).symm (x, α.asIso.hom.hom.app N x)
    have hw₁ : w₁ ∈ (graphSubfunctor α).obj N := (mem_graphSubfunctor_symm_iff α N _ _).mpr rfl
    have hinr : (biprod.inr : F ⟶ F ⊞ F).hom.app N (ψ₀.hom.app N w) = w - w₁ :=
      (biprodObjAddEquiv F F N).injective <| by
        simp [w, x, w₁, hψ₀, map_sub, Prod.ext_iff]
    rw [AddFunctorCat.hom_comp_app_apply, show H.ι.hom.app N w' = w from rfl,
      AddSubfunctor.mem_comap, hinr]
    exact (H.obj N).sub_mem w'.2 (hα N hw₁)
  let q : H.toFunctor ⟶ G.toFunctor := G.lift (H.ι ≫ ψ₀) hrange
  have hqEpi : Epi q := (AddFunctorCat.epi_iff_surjective_app q).mpr fun N y ↦ by
    let w := (biprod.inr : F ⟶ F ⊞ F).hom.app N y.1
    have hwH : w ∈ H.obj N := AddSubfunctor.mem_comap.mp y.2
    let w' : H.toFunctor.1.obj N := (⟨w, hwH⟩ : H.obj N)
    refine ⟨w', Subtype.ext ?_⟩
    rw [AddSubfunctor.lift_app_coe, AddFunctorCat.hom_comp_app_apply,
      show H.ι.hom.app N w' = w from rfl, hψ₀]
    simp [w]
  have hker : AddSubfunctor.ker q = AddSubfunctor.comap H.ι (graphSubfunctor α) := by
    ext N w'
    rw [AddSubfunctor.mem_ker, AddSubfunctor.mem_comap]
    have hq0 : q.hom.app N w' = 0 ↔ ((q.hom.app N w').1 : F.1.obj N) = 0 :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext h⟩
    have hι : H.ι.hom.app N w' = w'.1 := rfl
    rw [hq0, AddSubfunctor.lift_app_coe, AddFunctorCat.hom_comp_app_apply, hι,
      hψ₀, sub_eq_zero, mem_graphSubfunctor_iff, eq_comm]
  exact eqToIso (congrArg AddSubfunctor.quotient hker.symm) ≪≫ AddSubfunctor.quotientKerIsoOfEpi q

variable [Finite ι]

private lemma altCoeff_eq {F : AddFunctorCat M_fam}
    (H : AddSubfunctor (F ⊞ F)) (β : Aut F) :
    altCoeff H β = by
      classical
      exact ∑ s ∈ (maximalProperSubfunctors H).powerset,
        (-1 : ℤ) ^ s.card * if H ⊓ s.inf id = graphSubfunctor β then 1 else 0 := rfl

private lemma altSumFinsupp_eq (K : Type v) [Field K] {F : AddFunctorCat M_fam}
    (H : AddSubfunctor (F ⊞ F)) :
    altSumFinsupp K H = ∑ s ∈ (maximalProperSubfunctors H).powerset,
      (-1 : K) ^ s.card • Finsupp.single (H ⊓ s.inf id) (1 : K) := rfl

private lemma altCoeff_map_iso {F : AddFunctorCat M_fam} (e : F ⊞ F ≅ F ⊞ F)
    (H : AddSubfunctor (F ⊞ F)) {α β : Aut F}
    (hmap : AddSubfunctor.map e.hom (graphSubfunctor α) = graphSubfunctor β) :
    altCoeff (AddSubfunctor.map e.hom H) β = altCoeff H α := by
  classical
  let gMap := Finset.image (AddSubfunctor.map e.hom)
  have hMaxIm : gMap (maximalProperSubfunctors H) =
      maximalProperSubfunctors (AddSubfunctor.map e.hom H) := by
    ext K
    simp only [gMap, Finset.mem_image, mem_maximalProperSubfunctors]
    refine ⟨fun ⟨K₀, hK₀, h⟩ ↦ h ▸ (map_iso_covBy_iff' e K₀ H).mpr hK₀, fun hK ↦
      ⟨AddSubfunctor.map e.inv K, (map_iso_covBy_iff' e _ H).mp (by
        simpa [← AddSubfunctor.map_comp, e.hom_inv_id] using hK),
        by simp [← AddSubfunctor.map_comp, e.inv_hom_id]⟩⟩
  have hImage : (maximalProperSubfunctors (AddSubfunctor.map e.hom H)).powerset =
      (maximalProperSubfunctors H).powerset.image gMap := by
    rw [← hMaxIm, Finset.powerset_image]
  have hinf (s : Finset (AddSubfunctor (F ⊞ F))) :
      AddSubfunctor.map e.hom H ⊓ (gMap s).inf id = AddSubfunctor.map e.hom (H ⊓ s.inf id) := by
    rw [AddSubfunctor.map_iso_inf]
    congr 1
    induction s using Finset.induction_on with
    | empty => simp [gMap]
    | insert a s ha ih => simp [gMap, ih, AddSubfunctor.map_iso_inf]
  rw [altCoeff_eq, altCoeff_eq, hImage, Finset.sum_image (fun _ _ _ _ h ↦
    Finset.image_injective (AddSubfunctor.map_iso_injective e) h)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have heq : (AddSubfunctor.map e.hom H ⊓ (gMap s).inf id = graphSubfunctor β) ↔
      (H ⊓ s.inf id = graphSubfunctor α) := by
    rw [hinf s, ← hmap]
    exact (AddSubfunctor.map_iso_injective e).eq_iff
  dsimp only [gMap] at heq
  simp only [Finset.card_image_of_injective s (AddSubfunctor.map_iso_injective e), heq]

/-- **Proposition 4.5 (section-4 `altCoeff` form)**: for any `α : Aut F` and semisimple
`G : AddSubfunctor F`, `altCoeff (graphSubfunctor α ⊔ sndSubfunctor G) α ≠ 0`. -/
theorem altCoeff_graphSupSnd_ne_zero {F : AddFunctorCat M_fam} (α : Aut F)
    {G : AddSubfunctor F} (hSS : IsSemisimpleFunctor G.toFunctor) :
    altCoeff (graphSubfunctor α ⊔ sndSubfunctor G) α ≠ 0 := by
  classical
  let H₁ := graphSubfunctor (1 : Aut F) ⊔ sndSubfunctor G
  let e : F ⊞ F ≅ F ⊞ F := biprod.mapIso α.asIso (Iso.refl F)
  have heHom : e.hom = biprod.map α.asIso.hom (𝟙 F) := rfl
  have hmapH : AddSubfunctor.map e.hom (graphSubfunctor α ⊔ sndSubfunctor G) = H₁ := by
    rw [(AddSubfunctor.gc_map_comap e.hom).l_sup, heHom,
      show graphSubfunctor α = graphSubfunctor (1 * α) by simp,
      map_biprod_fst_aut_graphSubfunctor, map_biprod_fst_aut_sndSubfunctor]
  have hcoeff : altCoeff (graphSubfunctor α ⊔ sndSubfunctor G) α = altCoeff H₁ (1 : Aut F) := by
    rw [← altCoeff_map_iso e (graphSubfunctor α ⊔ sndSubfunctor G)
        (by rw [heHom]; simpa using map_biprod_fst_aut_graphSubfunctor α (1 : Aut F)), hmapH]
  rw [hcoeff]
  have hcomap : AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H₁ = G :=
    comap_inr_graphSubfunctor_sup_sndSubfunctor 1 G
  have hSSq : IsSemisimpleFunctor
      (AddSubfunctor.comap H₁.ι (graphSubfunctor (1 : Aut F))).quotient :=
    hSS.of_iso (eqToIso (congrArg AddSubfunctor.toFunctor hcomap.symm) ≪≫
      (quotientGraphSubfunctorIso (le_sup_left : graphSubfunctor (1 : Aut F) ≤ H₁)).symm)
  have hq := altSum_ne_zero_of_isSemisimple_quotient ℚ H₁ (graphSubfunctor (1 : Aut F))
    le_sup_left hSSq (maximalProperSubfunctors H₁) (fun _ ↦ mem_maximalProperSubfunctors)
  have hcast : ((altCoeff H₁ (1 : Aut F) : ℤ) : ℚ) =
      ∑ t ∈ (maximalProperSubfunctors H₁).powerset,
        (-1 : ℚ) ^ t.card * if H₁ ⊓ t.inf id = graphSubfunctor (1 : Aut F) then 1 else 0 := by
    rw [altCoeff_eq, Int.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : H₁ ⊓ t.inf id = graphSubfunctor (1 : Aut F) <;> simp [h]
  intro h0
  rw [h0, Int.cast_zero] at hcast
  exact hq hcast.symm

private lemma altCoeff_eq_zero_of_not_graphSubfunctor_le {F : AddFunctorCat M_fam}
    {H : AddSubfunctor (F ⊞ F)} {β : Aut F} (hnot : ¬ graphSubfunctor β ≤ H) :
    altCoeff H β = 0 := by
  classical
  rw [altCoeff_eq]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hne : H ⊓ s.inf id ≠ graphSubfunctor β := fun heq ↦
    hnot (heq ▸ inf_le_left)
  simp [hne]

theorem tightProj_altSumFinsupp_eq_sum_altCoeff (K : Type v) [Field K]
    {F : AddFunctorCat M_fam} [Fintype (Aut F)] (H : AddSubfunctor (F ⊞ F)) :
    tightProj K F (altSumFinsupp K H) =
      ∑ β : Aut F, (altCoeff H β : K) • MonoidAlgebra.of K (Aut F) β := by
  classical
  rw [altSumFinsupp_eq, map_sum]
  have hterm s (_ : s ∈ (maximalProperSubfunctors H).powerset) :
      tightProj K F ((-1 : K) ^ s.card • Finsupp.single (H ⊓ s.inf id) (1 : K)) =
        ∑ β : Aut F, (((-1 : ℤ) ^ s.card *
          if H ⊓ s.inf id = graphSubfunctor β then 1 else 0 : ℤ) : K) •
          MonoidAlgebra.of K (Aut F) β := by
    rw [map_smul]
    by_cases hT : IsFTight (H ⊓ s.inf id)
    · obtain ⟨β₀, hβ₀⟩ := (graphSubfunctorEquiv F).surjective ⟨H ⊓ s.inf id, hT⟩
      have heq : H ⊓ s.inf id = graphSubfunctor β₀ := by
        simpa [graphSubfunctorEquiv_apply] using (congrArg Subtype.val hβ₀).symm
      rw [Finset.sum_eq_single β₀]
      · simp [heq, tightProj_single_graphSubfunctor]
      · intro β _ hne
        simp [show H ⊓ s.inf id ≠ graphSubfunctor β from
          fun h ↦ hne (graphSubfunctor_injective (h.symm.trans heq))]
      · exact fun hnot ↦ absurd (Finset.mem_univ β₀) hnot
    · rw [tightProj_single_of_not_isFTight K hT, smul_zero]; symm
      exact Finset.sum_eq_zero fun β _ ↦ by
        simp [show H ⊓ s.inf id ≠ graphSubfunctor β from
          fun h ↦ hT (h ▸ isFTight_graphSubfunctor β)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ by simp only [altCoeff_eq, Int.cast_sum, Finset.sum_smul]

/-- If `H` contains no `graphSubfunctor β`, `tightProj K F (altSumFinsupp K H) = 0`. -/
theorem tightProj_altSumFinsupp_eq_zero_of_disjoint (K : Type v) [Field K]
    {F : AddFunctorCat M_fam} {H : AddSubfunctor (F ⊞ F)}
    (hdisj : ∀ β : Aut F, ¬ graphSubfunctor β ≤ H) :
    tightProj K F (altSumFinsupp K H) = 0 := by
  let _ := fintypeAddFunctorCatAut M_fam F
  rw [tightProj_altSumFinsupp_eq_sum_altCoeff]
  exact Finset.sum_eq_zero fun β _ ↦ by
    rw [altCoeff_eq_zero_of_not_graphSubfunctor_le (hdisj β), Int.cast_zero, zero_smul]

/-- If `H.comap biprod.inr` is not semisimple, `tightProj K F (altSumFinsupp K H) = 0`. -/
theorem tightProj_altSumFinsupp_eq_zero_of_not_isSemisimple (K : Type v) [Field K]
    {F : AddFunctorCat M_fam} {H : AddSubfunctor (F ⊞ F)}
    (hNot : ¬ IsSemisimpleFunctor (AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H).toFunctor) :
    tightProj K F (altSumFinsupp K H) = 0 := by
  let _ := fintypeAddFunctorCatAut M_fam F
  rw [tightProj_altSumFinsupp_eq_sum_altCoeff]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  have hzero : altCoeff H β = 0 := by
    classical
    rw [altCoeff_eq]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    by_cases heq : H ⊓ s.inf id = graphSubfunctor β
    · exfalso; apply hNot
      have hβ : graphSubfunctor β ≤ H := heq ▸ inf_le_left
      have hSS := isSemisimpleFunctor_quotient_inf_maximalProperSubfunctors H
        (Finset.mem_powerset.mp hs)
      rw [heq] at hSS
      exact hSS.of_iso (quotientGraphSubfunctorIso hβ)
    · simp [heq]
  rw [hzero, Int.cast_zero, zero_smul]

/-- When `graphSubfunctor α ≤ H` and `G = H.comap biprod.inr` is semisimple, `tightProj` sends
`altSumFinsupp K H` to a nonzero scalar multiple of `parabolicAvgIdem K G * of α`. -/
theorem tightProj_altSumFinsupp_of_contains_graph (K : Type v) [Field K] [CharZero K]
    {F : AddFunctorCat M_fam} {H : AddSubfunctor (F ⊞ F)} {α : Aut F}
    (hle : graphSubfunctor α ≤ H)
    (hSS : IsSemisimpleFunctor (AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H).toFunctor) :
    let G := AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H
    tightProj K F (altSumFinsupp K H) =
      ((altCoeff H α : K) * (Nat.card (parabolicSubgroup G) : K)) •
        (parabolicAvgIdem K G * MonoidAlgebra.of K (Aut F) α) := by
  classical
  have _ := hSS
  let G := AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H
  let _ := fintypeAddFunctorCatAut M_fam F
  let _ : Fintype (parabolicSubgroup G) := Fintype.ofFinite (parabolicSubgroup G)
  have hH : H = graphSubfunctor α ⊔ sndSubfunctor G := (split_of_graphSubfunctor_le hle).1
  have hmem_iff (β : Aut F) :
      graphSubfunctor β ≤ H ↔ ∃ γ ∈ parabolicSubgroup G, γ * α = β := by
    rw [hH, (graphSubfunctor_le_iff_range_sub_le α β G).1]
    have hrange_eq : AddSubfunctor.range ((β * α⁻¹).asIso.hom - 𝟙 F) =
        AddSubfunctor.range (α.asIso.hom - β.asIso.hom) := by
      ext N y
      simp only [AddSubfunctor.mem_range, AddFunctorCat.hom_sub_app_apply, aut_mul_asIso_hom,
        aut_inv_asIso_hom, AddFunctorCat.hom_comp_app_apply, AddFunctorCat.hom_id_app_apply]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨-(α.asIso.inv.hom.app N x), ?_⟩,
        fun ⟨z, hz⟩ ↦ ⟨-(α.asIso.hom.hom.app N z), ?_⟩⟩
      · rw [map_neg, map_neg, neg_sub_neg,
          ← AddFunctorCat.hom_comp_app_apply α.asIso.inv α.asIso.hom, α.asIso.inv_hom_id,
          AddFunctorCat.hom_id_app_apply, hx]
      · rw [map_neg, ← AddFunctorCat.hom_comp_app_apply α.asIso.hom α.asIso.inv,
          α.asIso.hom_inv_id, AddFunctorCat.hom_id_app_apply, map_neg, neg_sub_neg, hz]
    refine ⟨fun h ↦ ⟨β * α⁻¹, mem_parabolicSubgroup_iff.mpr (hrange_eq.symm ▸ h), by simp⟩,
      fun ⟨γ, hγ, hγα⟩ ↦ ?_⟩
    rw [← hrange_eq, ← hγα, mul_inv_cancel_right]
    exact mem_parabolicSubgroup_iff.mp hγ
  have hcoeff_eq (γ : Aut F) (hγ : γ ∈ parabolicSubgroup G) :
      altCoeff H (γ * α) = altCoeff H α := by
    let e : F ⊞ F ≅ F ⊞ F := biprod.mapIso α.asIso (Iso.refl F)
    have heHom : e.hom = biprod.map α.asIso.hom (𝟙 F) := rfl
    let H₁ := graphSubfunctor (1 : Aut F) ⊔ sndSubfunctor G
    have hmapH : AddSubfunctor.map e.hom H = H₁ := by
      rw [hH, (AddSubfunctor.gc_map_comap e.hom).l_sup, heHom,
        show graphSubfunctor α = graphSubfunctor (1 * α) by simp,
        map_biprod_fst_aut_graphSubfunctor, map_biprod_fst_aut_sndSubfunctor]
    have h1 : altCoeff H (γ * α) = altCoeff H₁ γ := by
      rw [← altCoeff_map_iso e H (by rw [heHom]; exact map_biprod_fst_aut_graphSubfunctor α γ),
        hmapH]
    have h2 : altCoeff H α = altCoeff H₁ 1 := by
      rw [← altCoeff_map_iso e H
          (by rw [heHom]; simpa using map_biprod_fst_aut_graphSubfunctor α 1), hmapH]
    have hγ1 : graphSubfunctor γ ≤ H₁ :=
      (graphSubfunctor_le_iff_range_sub_le (1 : Aut F) γ G).1.mpr (by
        intro N y hy
        obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
        have hx := (mem_parabolicSubgroup_iff.mp hγ) N (AddSubfunctor.mem_range.mpr ⟨x, rfl⟩)
        rw [AddFunctorCat.hom_sub_app_apply, AddFunctorCat.hom_id_app_apply] at hx
        rw [AddFunctorCat.hom_sub_app_apply, aut_one_asIso_hom, AddFunctorCat.hom_id_app_apply,
          ← neg_sub]
        exact (G.obj N).neg_mem hx)
    rw [h1, h2, altCoeff_eq_of_graphSubfunctor_le le_sup_left hγ1 le_sup_left]
  rw [tightProj_altSumFinsupp_eq_sum_altCoeff]
  have hsub :
      (∑ β : Aut F, (altCoeff H β : K) • MonoidAlgebra.of K (Aut F) β) =
        ∑ β ∈ Finset.univ.filter (fun β : Aut F ↦ graphSubfunctor β ≤ H),
          (altCoeff H β : K) • MonoidAlgebra.of K (Aut F) β := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun β : Aut F ↦ graphSubfunctor β ≤ H)]
    have h0 : ∑ β ∈ Finset.univ.filter (fun β : Aut F ↦ ¬ graphSubfunctor β ≤ H),
        (altCoeff H β : K) • MonoidAlgebra.of K (Aut F) β = 0 :=
      Finset.sum_eq_zero fun β hβ ↦ by
        rw [altCoeff_eq_zero_of_not_graphSubfunctor_le (Finset.mem_filter.mp hβ).2,
          Int.cast_zero, zero_smul]
    rw [h0, add_zero]
  rw [hsub]
  have hbij :
      (∑ β ∈ Finset.univ.filter (fun β : Aut F ↦ graphSubfunctor β ≤ H),
          (altCoeff H β : K) • MonoidAlgebra.of K (Aut F) β) =
        ∑ γ : parabolicSubgroup G, (altCoeff H α : K) •
          MonoidAlgebra.of K (Aut F) ((γ : Aut F) * α) := by
    symm
    refine Finset.sum_bij (fun γ _ ↦ (γ : Aut F) * α) ?_ ?_ ?_ ?_
    · intro γ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff _).mpr ⟨γ, γ.2, rfl⟩⟩
    · intro γ₁ _ γ₂ _ h; exact Subtype.ext (mul_right_cancel h)
    · intro β hβ
      obtain ⟨γ, hγ, rfl⟩ := (hmem_iff β).mp (Finset.mem_filter.mp hβ).2
      exact ⟨⟨γ, hγ⟩, Finset.mem_univ _, rfl⟩
    · intro γ _; rw [hcoeff_eq γ γ.2]
  rw [hbij]
  have hcard : (Nat.card (parabolicSubgroup G) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Nat.card_pos)
  have havg : (Nat.card (parabolicSubgroup G) : K) • parabolicAvgIdem K G =
      ∑ γ : parabolicSubgroup G, MonoidAlgebra.of K (Aut F) (γ : Aut F) := by
    unfold parabolicAvgIdem
    rw [smul_smul, mul_inv_cancel₀ hcard, one_smul,
      show (Set.univ : Set (parabolicSubgroup G)).toFinite.toFinset = Finset.univ from by
        ext x; simp]
    simp [MonoidAlgebra.of_apply]
  calc ∑ γ : parabolicSubgroup G, (altCoeff H α : K) •
          MonoidAlgebra.of K (Aut F) ((γ : Aut F) * α)
      = (altCoeff H α : K) • ∑ γ : parabolicSubgroup G,
          (MonoidAlgebra.of K (Aut F) (γ : Aut F) * MonoidAlgebra.of K (Aut F) α) := by
        simp_rw [map_mul, Finset.smul_sum]
    _ = (altCoeff H α : K) •
          ((∑ γ : parabolicSubgroup G, MonoidAlgebra.of K (Aut F) (γ : Aut F)) *
            MonoidAlgebra.of K (Aut F) α) := by
        rw [Finset.sum_mul]
    _ = ((altCoeff H α : K) * (Nat.card (parabolicSubgroup G) : K)) •
          (parabolicAvgIdem K G * MonoidAlgebra.of K (Aut F) α) := by
        rw [← havg, smul_mul_assoc, smul_smul]

end AlternatingRelations

private lemma isDirectSummand_of_iso_left {M X₁ X₂ : AddSpan M_fam} (e : X₁ ≅ X₂) :
    IsDirectSummand X₁ M ↔ IsDirectSummand X₂ M := by
  rw [isDirectSummand_def, isDirectSummand_def]
  exact ⟨fun ⟨s, _⟩ ↦ ⟨e.inv ≫ s, IsSplitMono.mk' ⟨retraction s ≫ e.hom, by simp⟩⟩,
    fun ⟨s, _⟩ ↦ ⟨e.hom ≫ s, IsSplitMono.mk' ⟨retraction s ≫ e.inv, by simp⟩⟩⟩

private lemma isMRedundant_iff_not_isDirectSummand_projCoverObj [Finite ι] [∀ i, Finite (M_fam i)]
    (hIndec : ∀ i, Indecomposable (M_fam i)) (Z : AddSpan M_fam) (G : AddFunctorCat M_fam) :
    IsMRedundant Z G ↔ ¬ IsDirectSummand (projCoverObj M_fam hIndec G) Z := by
  obtain ⟨X₁, Y₁, f₁, p₁, hMin₁⟩ := exists_isMinimalPresentation M_fam hIndec G
  obtain ⟨e⟩ := ((isMinimalPresentation_def f₁ p₁).mp hMin₁).2.1.exists_iso
    (isProjectiveCover_projCover M_fam hIndec G)
  rw [isMRedundant_iff_not_isDirectSummand hIndec hMin₁ Z, not_iff_not,
    isDirectSummand_of_iso_left e]

private lemma isDirectSummand_projCoverObj_iff [Finite ι] [∀ i, Finite (M_fam i)]
    (hIndec : ∀ i, Indecomposable (M_fam i)) (Z : AddSpan M_fam) (G : AddFunctorCat M_fam) :
    IsDirectSummand (projCoverObj M_fam hIndec G) Z ↔
      ∀ {Z_G : AddSpan M_fam} {q : homFunctor M_fam Z_G ⟶ G},
        IsProjectiveCover q → IsDirectSummand Z_G Z := by
  refine ⟨fun h {Z_G} {q} hq ↦ ?_, fun h ↦ h (isProjectiveCover_projCover M_fam hIndec G)⟩
  obtain ⟨e⟩ := hq.exists_iso (isProjectiveCover_projCover M_fam hIndec G)
  exact (isDirectSummand_of_iso_left e).mpr h

/-- **Proposition 4.8**: `ker (phiMap K M F)` is the two-sided ideal generated by
`parabolicAvgIdem K G` over all semisimple `Z`-redundant subfunctors `G ≤ F`. -/
theorem ker_phiMap_eq_twoSidedIdeal_span [Finite ι] [∀ i, Finite (M_fam i)]
    (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K] [CharZero K]
    {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p) :
    TwoSidedIdeal.ker (phiMap K M F) =
      TwoSidedIdeal.span { e | ∃ G : AddSubfunctor F,
        IsSemisimpleFunctor G.toFunctor ∧
        ¬ IsDirectSummand (projCoverObj M_fam hIndec G.toFunctor) Z ∧
        e = parabolicAvgIdem K G } := by
  let S : Set (MonoidAlgebra K (Aut F)) :=
    { e | ∃ G : AddSubfunctor F, IsSemisimpleFunctor G.toFunctor ∧
      ¬ IsDirectSummand (projCoverObj M_fam hIndec G.toFunctor) Z ∧ e = parabolicAvgIdem K G }
  let I := TwoSidedIdeal.span S
  refine le_antisymm ?_ (TwoSidedIdeal.span_le.mpr ?_)
  · intro r hr
    rw [TwoSidedIdeal.mem_ker] at hr
    have hyKer : tightLift K F r ∈ LinearMap.ker (barHomSpanEval K M F) := by
      rw [LinearMap.mem_ker, ← phiMap_comp_tightProj, tightProj_tightLift, hr]
    rw [(proposition_3_13_relations hIndec K M F).2] at hyKer
    have hyMem : ∀ z ∈ Submodule.span K
        ({ x : AddSubfunctor (F ⊞ F) →₀ K | ∃ H, ¬ IsFTight H ∧ x = Finsupp.single H 1 } ∪
          { x : AddSubfunctor (F ⊞ F) →₀ K | ∃ H, IsMRedundant M H.toFunctor ∧
            x = altSumFinsupp K H }),
        tightProj K F z ∈ I := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨H, hNot, rfl⟩ | ⟨H, hRed, rfl⟩
        · rw [tightProj_single_of_not_isFTight K hNot]; exact I.zero_mem
        · by_cases hGraph : ∃ α : Aut F, graphSubfunctor α ≤ H
          · obtain ⟨α, hα⟩ := hGraph
            let G := AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H
            by_cases hSS : IsSemisimpleFunctor G.toFunctor
            · rw [tightProj_altSumFinsupp_of_contains_graph K hα hSS, Algebra.smul_def]
              have hRedG : IsMRedundant Z G.toFunctor :=
                (isMRedundant_graphSupSnd_iff hIndec eM hMin α G
                  (split_of_graphSubfunctor_le hα).1).mp hRed
              have hNotDS : ¬ IsDirectSummand (projCoverObj M_fam hIndec G.toFunctor) Z :=
                (isMRedundant_iff_not_isDirectSummand_projCoverObj hIndec Z G.toFunctor).mp hRedG
              exact I.mul_mem_left _ _ (I.mul_mem_right _ _
                (TwoSidedIdeal.subset_span ⟨G, hSS, hNotDS, rfl⟩))
            · rw [tightProj_altSumFinsupp_eq_zero_of_not_isSemisimple K hSS]; exact I.zero_mem
          · push Not at hGraph
            rw [tightProj_altSumFinsupp_eq_zero_of_disjoint K hGraph]; exact I.zero_mem
      | zero => simp [I.zero_mem]
      | add x₁ x₂ _ _ hx₁ hx₂ => rw [map_add]; exact I.add_mem hx₁ hx₂
      | smul c x _ hx => rw [map_smul, Algebra.smul_def]; exact I.mul_mem_left _ _ hx
    rw [← tightProj_tightLift K r]
    exact hyMem (tightLift K F r) hyKer
  · rintro _ ⟨G, hSS, hNotDS, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    let H := graphSubfunctor (1 : Aut F) ⊔ sndSubfunctor G
    have hRedG : IsMRedundant Z G.toFunctor :=
      (isMRedundant_iff_not_isDirectSummand_projCoverObj hIndec Z G.toFunctor).mpr hNotDS
    have hRedH : IsMRedundant M H.toFunctor :=
      (isMRedundant_graphSupSnd_iff hIndec eM hMin 1 G rfl).mpr hRedG
    have hEval0 : barHomSpanEval K M F (altSumFinsupp K H) = 0 := by
      have hm : altSumFinsupp K H ∈ LinearMap.ker (barHomSpanEval K M F) := by
        rw [(proposition_3_13_relations hIndec K M F).2]
        exact Submodule.subset_span (Or.inr ⟨H, hRedH, rfl⟩)
      exact LinearMap.mem_ker.mp hm
    have hcomap : AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H = G :=
      comap_inr_graphSubfunctor_sup_sndSubfunctor 1 G
    have hSS' : IsSemisimpleFunctor (AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H).toFunctor :=
      hcomap ▸ hSS
    have hPhi0 : phiMap K M F (tightProj K F (altSumFinsupp K H)) = 0 := by
      rw [phiMap_comp_tightProj, hEval0]
    rw [tightProj_altSumFinsupp_of_contains_graph K le_sup_left hSS', hcomap] at hPhi0
    simp only [map_one, mul_one, map_smul] at hPhi0
    have hcoeff : ((altCoeff H (1 : Aut F) : K) * (Nat.card (parabolicSubgroup G) : K)) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (altCoeff_graphSupSnd_ne_zero 1 hSS))
        (Nat.cast_ne_zero.mpr (ne_of_gt Nat.card_pos))
    exact smul_eq_zero.mp hPhi0 |>.resolve_left hcoeff

/-- `RingHom.ker` membership form of **Proposition 4.8**. -/
theorem mem_ker_phiMap_iff_mem_twoSidedIdeal_span [Finite ι] [∀ i, Finite (M_fam i)]
    (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K] [CharZero K]
    {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    (r : MonoidAlgebra K (Aut F)) :
    r ∈ RingHom.ker (phiMap K M F) ↔
      r ∈ TwoSidedIdeal.span { e | ∃ G : AddSubfunctor F,
        IsSemisimpleFunctor G.toFunctor ∧
        ¬ IsDirectSummand (projCoverObj M_fam hIndec G.toFunctor) Z ∧
        e = parabolicAvgIdem K G } := by
  rw [RingHom.mem_ker, ← TwoSidedIdeal.mem_ker (phiMap K M F),
    ker_phiMap_eq_twoSidedIdeal_span hIndec K eM hMin]

/-- Arbitrary-projective-cover formulation of **Proposition 4.8**. -/
theorem ker_phiMap_eq_twoSidedIdeal_span_isProjectiveCover [Finite ι] [∀ i, Finite (M_fam i)]
    (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K] [CharZero K]
    {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p) :
    TwoSidedIdeal.ker (phiMap K M F) =
      TwoSidedIdeal.span { e | ∃ (G : AddSubfunctor F) (Z_G : AddSpan M_fam)
        (q : homFunctor M_fam Z_G ⟶ G.toFunctor),
        IsSemisimpleFunctor G.toFunctor ∧ IsProjectiveCover q ∧
        ¬ IsDirectSummand Z_G Z ∧ e = parabolicAvgIdem K G } := by
  rw [ker_phiMap_eq_twoSidedIdeal_span hIndec K eM hMin]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨G, hSS, hNot, he⟩ ↦ ⟨G, projCoverObj M_fam hIndec G.toFunctor,
      projCover M_fam hIndec G.toFunctor, hSS, isProjectiveCover_projCover M_fam hIndec G.toFunctor,
      hNot, he⟩,
    fun ⟨G, Z_G, q, hSS, hq, hNot, he⟩ ↦ ⟨G, hSS, fun hDS ↦ hNot
      (((isDirectSummand_projCoverObj_iff hIndec Z G.toFunctor).mp hDS) hq), he⟩⟩

end TightProjAndProp48

/-! ### 4. Main Theorems: Theorem 4.9, Intro Theorem 1.2, and Theorem B (Part 2) -/

section MainTheoremSection

variable {R : Type u} [Ring R] {ι : Type w} [Finite ι] {M_fam : ι → ModuleCat.{u} R}
  [∀ i, Finite (M_fam i)]

/-- **Theorem 4.9 (`thm:main`, using chosen `projCoverObj`)**: a simple `U : FDRep K (Aut F)`
arises by functor morphing from `M ≅ X ⊞ Z` iff every semisimple `G ≤ F` whose projective cover
is not a direct summand of `Z` has trivial invariants (`Hom_{P_G}(𝟙, U|P_G) = 0`). -/
theorem isFunctorMorphing_iff_forall_semisimple_projCoverObj
    (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K] [CharZero K]
    [IsAlgClosed K] {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    (U : FDRep K (Aut F)) [Simple U] :
    IsFunctorMorphing K M F U ↔
      ∀ (G : AddSubfunctor F), IsSemisimpleFunctor G.toFunctor →
        ¬ IsDirectSummand (projCoverObj M_fam hIndec G.toFunctor) Z →
        Subsingleton (𝟙_ (FDRep K (parabolicSubgroup G)) ⟶
          Subgroup.resFDRep (parabolicSubgroup G) U) := by
  let ψ : MonoidAlgebra K (Aut F) →+* (Module.End K U)ᵐᵒᵖ :=
    { toFun := fun r ↦
        MulOpposite.op (Representation.asAlgebraHom U.ρ (groupAlgebraAntipode K (Aut F) r).unop)
      map_one' := by simp
      map_mul' := fun r₁ r₂ ↦ by simp [MulOpposite.unop_mul]
      map_zero' := by simp
      map_add' := fun r₁ r₂ ↦ by simp [MulOpposite.unop_add] }
  have h_op_zero (a : Module.End K U) : MulOpposite.op a = 0 ↔ a = 0 :=
    ⟨fun h ↦ congrArg MulOpposite.unop h, fun h ↦ h ▸ MulOpposite.op_zero⟩
  have hker_iff : (∀ r ∈ RingHom.ker (phiMap K M F),
      Representation.asAlgebraHom U.ρ (groupAlgebraAntipode K (Aut F) r).unop = 0) ↔
      TwoSidedIdeal.ker (phiMap K M F) ≤ TwoSidedIdeal.ker ψ := by
    refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
    · rw [TwoSidedIdeal.mem_ker] at hr ⊢
      exact (h_op_zero _).mpr (h r (RingHom.mem_ker.mpr hr))
    · have hmem : r ∈ TwoSidedIdeal.ker ψ :=
        h ((TwoSidedIdeal.mem_ker (phiMap K M F)).mpr (RingHom.mem_ker.mp hr))
      exact (h_op_zero _).mp ((TwoSidedIdeal.mem_ker ψ).mp hmem)
  rw [isFunctorMorphing_iff_ker_phiMap_le hIndec K M F U, hker_iff,
    ker_phiMap_eq_twoSidedIdeal_span hIndec K eM hMin, TwoSidedIdeal.span_le]
  refine ⟨fun h G hSS hNotDS ↦ ?_, fun h _ ⟨G, hSS, hNotDS, he⟩ ↦ ?_⟩
  · have hmem := h ⟨G, hSS, hNotDS, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker] at hmem
    have h0 := (h_op_zero _).mp hmem
    rw [groupAlgebraAntipode_parabolicAvgIdem] at h0
    exact (asAlgebraHom_parabolicAvgIdem_eq_zero_iff K G U).mp h0
  · subst he
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    refine (h_op_zero _).mpr ?_
    rw [groupAlgebraAntipode_parabolicAvgIdem]
    exact (asAlgebraHom_parabolicAvgIdem_eq_zero_iff K G U).mpr (h G hSS hNotDS)

/-- **Theorem 4.9 (`thm:main`) & Intro Theorem 1.2**: arbitrary-projective-cover formulation. -/
theorem theorem_4_9_main (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K]
    [CharZero K] [IsAlgClosed K] {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z)
    {F : AddFunctorCat M_fam} {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F}
    (hMin : IsMinimalPresentation f p) (U : FDRep K (Aut F)) [Simple U] :
    IsFunctorMorphing K M F U ↔
      ∀ (G : AddSubfunctor F), IsSemisimpleFunctor G.toFunctor →
        ∀ {Z_G : AddSpan M_fam} {q : homFunctor M_fam Z_G ⟶ G.toFunctor},
          IsProjectiveCover q → ¬ IsDirectSummand Z_G Z →
          Subsingleton (𝟙_ (FDRep K (parabolicSubgroup G)) ⟶
            Subgroup.resFDRep (parabolicSubgroup G) U) := by
  rw [isFunctorMorphing_iff_forall_semisimple_projCoverObj hIndec K eM hMin U]
  refine ⟨fun h G hSS Z_G q hq hNotDS ↦ h G hSS fun hDS ↦ hNotDS ?_,
    fun h G hSS hNotDS ↦ h G hSS (isProjectiveCover_projCover M_fam hIndec G.toFunctor) hNotDS⟩
  exact ((isDirectSummand_projCoverObj_iff hIndec Z G.toFunctor).mp hDS) hq

/-- Representation-invariants form of **Theorem 4.9**. -/
theorem isFunctorMorphing_iff_forall_invariants_eq_bot
    (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K] [CharZero K]
    [IsAlgClosed K] {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    (U : FDRep K (Aut F)) [Simple U] :
    IsFunctorMorphing K M F U ↔
      ∀ (G : AddSubfunctor F), IsSemisimpleFunctor G.toFunctor →
        ¬ IsDirectSummand (projCoverObj M_fam hIndec G.toFunctor) Z →
        Representation.invariants (U.ρ.comp (parabolicSubgroup G).subtype) = ⊥ := by
  rw [isFunctorMorphing_iff_forall_semisimple_projCoverObj hIndec K eM hMin U]
  simp_rw [invariants_comp_eq_bot_iff_subsingleton_hom]

/-- Projective cover of any subfunctor `G ≤ socle F` is a direct summand of the projective cover
of `(socle F).toFunctor` (used in Theorem B Part 2 and Corollary 4.10). -/
theorem isDirectSummand_projCoverObj_le_socle (hIndec : ∀ i, Indecomposable (M_fam i))
    {F : AddFunctorCat M_fam} {G : AddSubfunctor F} (hG : G ≤ socle F) :
    IsDirectSummand (projCoverObj M_fam hIndec G.toFunctor)
      (projCoverObj M_fam hIndec (socle F).toFunctor) := by
  let G' : AddSubfunctor (socle F).toFunctor := AddSubfunctor.comap (socle F).ι G
  have hRange : AddSubfunctor.range (G'.ι ≫ (socle F).ι) = G := by
    ext N x
    simp only [AddSubfunctor.mem_range, AddFunctorCat.hom_comp_app_apply]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hz1 : G'.ι.hom.app N z = z.1 := rfl
      rw [hz1] at hz
      exact hz ▸ AddSubfunctor.mem_comap.mp z.2
    · let y : (socle F).toFunctor.1.obj N := (⟨x, hG N hx⟩ : (socle F).obj N)
      have hyG' : y ∈ G'.obj N := AddSubfunctor.mem_comap.mpr hx
      exact ⟨(⟨y, hyG'⟩ : G'.obj N), rfl⟩
  let eGG' : G'.toFunctor ≅ G.toFunctor :=
    AddSubfunctor.rangeIsoOfMono (G'.ι ≫ (socle F).ι) ≪≫
      eqToIso (congrArg AddSubfunctor.toFunctor hRange)
  have hSS : IsSemisimpleFunctor G.toFunctor :=
    ((isSemisimpleFunctor_socle F).toFunctor G').of_iso eGG'
  obtain ⟨C, ⟨eGC⟩⟩ := exists_biprod_iso_socle_of_isSemisimpleFunctor hSS
  let ZG := projCoverObj M_fam hIndec G.toFunctor
  let ZC := projCoverObj M_fam hIndec C.toFunctor
  let pBiprod : homFunctor M_fam (ZG ⊞ ZC) ⟶ (socle F).toFunctor :=
    (homFunctorBiprodIso M_fam ZG ZC).hom ≫
      biprod.map (projCover M_fam hIndec G.toFunctor) (projCover M_fam hIndec C.toFunctor) ≫
      eGC.hom
  have hpBiprod : IsProjectiveCover pBiprod := by
    have hcov := (isProjectiveCover_projCover M_fam hIndec G.toFunctor).biprod
      (isProjectiveCover_projCover M_fam hIndec C.toFunctor)
    obtain ⟨hEpi, hMinCov⟩ := (isProjectiveCover_def _).mp hcov
    have hEpiP : Epi pBiprod := by
      dsimp only [pBiprod]
      rw [← Category.assoc]
      exact epi_comp _ eGC.hom
    refine (isProjectiveCover_def pBiprod).mpr ⟨hEpiP, fun φ hφ ↦ hMinCov φ ?_⟩
    rw [← cancel_mono eGC.hom, Category.assoc, Category.assoc]
    simpa [pBiprod, Category.assoc] using hφ
  obtain ⟨eCov⟩ := hpBiprod.exists_iso
    (isProjectiveCover_projCover M_fam hIndec (socle F).toFunctor)
  exact (isDirectSummand_def _ _).mpr ⟨biprod.inl ≫ eCov.hom, IsSplitMono.mk'
    ⟨eCov.inv ≫ biprod.fst, by
      rw [Category.assoc, Iso.hom_inv_id_assoc, biprod.inl_fst]⟩⟩

omit [Finite ι] [∀ i, Finite (M_fam i)] in
private theorem isDirectSummand_trans {A B C : AddSpan M_fam}
    (hAB : IsDirectSummand A B) (hBC : IsDirectSummand B C) : IsDirectSummand A C := by
  obtain ⟨s₁, _⟩ := (isDirectSummand_def A B).mp hAB
  obtain ⟨s₂, _⟩ := (isDirectSummand_def B C).mp hBC
  exact (isDirectSummand_def A C).mpr
    ⟨s₁ ≫ s₂, IsSplitMono.mk' ⟨retraction s₂ ≫ retraction s₁, by simp⟩⟩

/-- **Theorem B (Part 2, kernel triviality)**: when `M ≅ X ⊞ Z` with minimal presentation
`(f : X ⟶ Y, p)` of `F` and `Z` contains the cover of `socle F`, `ker (phiMap K M F) = ⊥`. -/
theorem ker_phiMap_eq_bot_of_isDirectSummand_projCover_socle
    (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K] [CharZero K]
    {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    (hSoc : IsDirectSummand (projCoverObj M_fam hIndec (socle F).toFunctor) Z) :
    TwoSidedIdeal.ker (phiMap K M F) = ⊥ := by
  rw [ker_phiMap_eq_twoSidedIdeal_span hIndec K eM hMin]
  have hemp : { e : MonoidAlgebra K (Aut F) | ∃ G : AddSubfunctor F,
      IsSemisimpleFunctor G.toFunctor ∧
      ¬ IsDirectSummand (projCoverObj M_fam hIndec G.toFunctor) Z ∧
      e = parabolicAvgIdem K G } = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨G, hSS, hNot, _⟩ ↦
    hNot (isDirectSummand_trans
      (isDirectSummand_projCoverObj_le_socle hIndec (le_socle_of_isSemisimpleFunctor hSS)) hSoc)
  rw [hemp, eq_bot_iff, TwoSidedIdeal.span_le]
  simp

/-- **Theorem B (Part 2, bijectivity)**: `phiMap K M F` is an isomorphism whenever the projective
cover of `socle F` is a direct summand of `Z` in `M ≅ X ⊞ Z`. -/
theorem phiMap_bijective_of_isDirectSummand_projCover_socle
    (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K] [CharZero K]
    {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    (hSoc : IsDirectSummand (projCoverObj M_fam hIndec (socle F).toFunctor) Z) :
    Function.Bijective (phiMap K M F) :=
  ⟨(TwoSidedIdeal.ker_eq_bot (phiMap K M F)).mp
      (ker_phiMap_eq_bot_of_isDirectSummand_projCover_socle hIndec K eM hMin hSoc),
    phiMap_surjective hIndec K M F⟩

/-- **Theorem B (Part 2, large-multiplicity form)**: if the multiplicities `M.mult i` bound
`(projCoverObj F).mult i + (projCoverObj (socle F)).mult i`, `phiMap K M F` is bijective. -/
theorem phiMap_bijective_of_large_mult (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam)
    (hle : ∀ i, (projCoverObj M_fam hIndec F).mult i +
      (projCoverObj M_fam hIndec (socle F).toFunctor).mult i ≤ M.mult i) :
    Function.Bijective (phiMap K M F) := by
  obtain ⟨X₀, Y₀, f₀, p₀, hMin₀⟩ := exists_isMinimalPresentation M_fam hIndec F
  obtain ⟨eX⟩ := ((isMinimalPresentation_def f₀ p₀).mp hMin₀).2.1.exists_iso
    (isProjectiveCover_projCover M_fam hIndec F)
  let X := projCoverObj M_fam hIndec F
  let X₁ := projCoverObj M_fam hIndec (socle F).toFunctor
  let Z := AddSpan.ofMult M_fam (fun i ↦ M.mult i - X.mult i)
  let W := AddSpan.ofMult M_fam (fun i ↦ M.mult i - (X.mult i + X₁.mult i))
  have hlei (i : ι) : X.mult i + X₁.mult i ≤ M.mult i := hle i
  have hM : X.add Z = M := AddSpan.ext (funext fun i ↦
    Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) (hlei i)))
  have hZ : X₁.add W = Z := AddSpan.ext (funext fun i ↦ by
    change X₁.mult i + (M.mult i - (X.mult i + X₁.mult i)) = M.mult i - X.mult i
    have := hlei i; omega)
  let eM : M ≅ X₀ ⊞ Z :=
    (biprodAddIso X Z ≪≫ eqToIso hM).symm ≪≫ biprod.mapIso eX.symm (Iso.refl Z)
  let eZ : X₁ ⊞ W ≅ Z := biprodAddIso X₁ W ≪≫ eqToIso hZ
  have hSoc : IsDirectSummand X₁ Z := (isDirectSummand_def X₁ Z).mpr
    ⟨biprod.inl ≫ eZ.hom, IsSplitMono.mk' ⟨eZ.inv ≫ biprod.fst, by simp⟩⟩
  exact phiMap_bijective_of_isDirectSummand_projCover_socle hIndec K eM hMin₀ hSoc

end MainTheoremSection

/-! ### 5. Corollary 4.10 and Intro Corollary 1.3 -/

section Corollary410

variable {R : Type u} [Ring R] {ι : Type w} [Finite ι] {M_fam : ι → ModuleCat.{u} R}
  [∀ i, Finite (M_fam i)]

omit [Finite ι] [∀ i, Finite (M_fam i)] in
private lemma not_subsingleton_hom_res_tensorUnit (K : Type v) [Field K]
    {F : AddFunctorCat M_fam} (G : AddSubfunctor F) :
    ¬ Subsingleton (𝟙_ (FDRep K (parabolicSubgroup G)) ⟶
      Subgroup.resFDRep (parabolicSubgroup G) (𝟙_ (FDRep K (Aut F)))) := by
  let V := Subgroup.resFDRep (parabolicSubgroup G) (𝟙_ (FDRep K (Aut F)))
  let v₁ : V := (1 : K)
  have hv₁ : v₁ ∈ Representation.invariants V.ρ := fun γ ↦ by
    change (𝟙_ (FDRep K (Aut F))).ρ (γ : Aut F) (1 : K) = (1 : K)
    rw [FDRep.tensorUnit_ρ, LinearMap.id_apply]
  let f₀ : 𝟙_ (FDRep K (parabolicSubgroup G)) ⟶ V :=
    (fdRepHomOneEquivInvariants V).symm ⟨v₁, hv₁⟩
  let z₀ : 𝟙_ (FDRep K (parabolicSubgroup G)) ⟶ V := 0
  intro hSub
  have h1 : fdRepHomLinearMap f₀ (1 : K) = fdRepHomLinearMap z₀ (1 : K) := by
    rw [@Subsingleton.elim _ hSub f₀ z₀]
  have hf0 : fdRepHomLinearMap f₀ (1 : K) = v₁ :=
    fdRepHomOneEquivInvariants_symm_one V ⟨v₁, hv₁⟩
  rw [show z₀ = 0 from rfl, fdRepHomLinearMap_zero, LinearMap.zero_apply] at h1
  have h10 : (1 : K) = 0 := hf0.symm.trans h1
  exact one_ne_zero h10

/-- **Corollary 4.10 & Intro Corollary 1.3**: equivalence of (1) every simple `Aut F`-rep
functor-morphs from `M`, (2) the trivial representation `𝟙` functor-morphs from `M`, and
(3) the projective cover of `socle F` is a direct summand of `Z`. -/
theorem all_simple_isFunctorMorphing_tfae (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {M X Y Z : AddSpan M_fam}
    (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam} {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F}
    (hMin : IsMinimalPresentation f p) :
    List.TFAE
      [ ∀ U : FDRep K (Aut F), Simple U → IsFunctorMorphing K M F U,
        IsFunctorMorphing K M F (𝟙_ (FDRep K (Aut F))),
        IsDirectSummand (projCoverObj M_fam hIndec (socle F).toFunctor) Z ] := by
  tfae_have 1 → 2 := fun h ↦ h _ inferInstance
  tfae_have 2 → 3 := fun htriv ↦ by
    by_contra hNot
    have hmain := (isFunctorMorphing_iff_forall_semisimple_projCoverObj hIndec K eM hMin
      (𝟙_ (FDRep K (Aut F)))).mp htriv (socle F) (isSemisimpleFunctor_socle F) hNot
    exact not_subsingleton_hom_res_tensorUnit K (socle F) hmain
  tfae_have 3 → 1 := fun hSoc U _ ↦
    (isFunctorMorphing_iff_forall_semisimple_projCoverObj hIndec K eM hMin U).mpr
      fun G hSS hNot ↦ absurd
        (isDirectSummand_trans
          (isDirectSummand_projCoverObj_le_socle hIndec (le_socle_of_isSemisimpleFunctor hSS))
          hSoc)
        hNot
  tfae_finish

/-- Arbitrary-projective-cover formulation of **Corollary 4.10**. -/
theorem all_simple_isFunctorMorphing_tfae_of_isProjectiveCover
    (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K] [CharZero K]
    [IsAlgClosed K] {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    {X₁ : AddSpan M_fam} {q : homFunctor M_fam X₁ ⟶ (socle F).toFunctor}
    (hq : IsProjectiveCover q) :
    List.TFAE
      [ ∀ U : FDRep K (Aut F), Simple U → IsFunctorMorphing K M F U,
        IsFunctorMorphing K M F (𝟙_ (FDRep K (Aut F))),
        IsDirectSummand X₁ Z ] := by
  obtain ⟨e⟩ := hq.exists_iso (isProjectiveCover_projCover M_fam hIndec (socle F).toFunctor)
  have htfae := all_simple_isFunctorMorphing_tfae hIndec K eM hMin
  have hiff : IsDirectSummand (projCoverObj M_fam hIndec (socle F).toFunctor) Z ↔
      IsDirectSummand X₁ Z := isDirectSummand_of_iso_left e.symm
  simpa [hiff] using htfae

end Corollary410

/-! ### 6. Lemma 4.11 (`lem:functor.inclusion`): Reduction to Minimal Semisimple Functors -/

section Lemma411

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

/-- If `G₁ ≤ G₂` and `Hom_{P_{G₁}}(𝟙, U|P_{G₁}) = 0`, then `Hom_{P_{G₂}}(𝟙, U|P_{G₂}) = 0`. -/
theorem subsingleton_hom_parabolic_of_le (K : Type v) [Field K] {F : AddFunctorCat M_fam}
    {G₁ G₂ : AddSubfunctor F} (hle : G₁ ≤ G₂) (U : FDRep K (Aut F))
    (h1 : Subsingleton (𝟙_ (FDRep K (parabolicSubgroup G₁)) ⟶
      Subgroup.resFDRep (parabolicSubgroup G₁) U)) :
    Subsingleton (𝟙_ (FDRep K (parabolicSubgroup G₂)) ⟶
      Subgroup.resFDRep (parabolicSubgroup G₂) U) := by
  rw [← invariants_comp_eq_bot_iff_subsingleton_hom] at h1 ⊢
  exact eq_bot_iff.mpr fun x hx ↦
    eq_bot_iff.mp h1 fun γ ↦ hx ⟨γ.1, parabolicSubgroup_mono hle γ.2⟩

/-- **Lemma 4.11 (`lem:functor.inclusion`)**: in Theorem 4.9 it suffices to check
`Hom_{P_G}(𝟙, U) = 0` only on the inclusion-minimal semisimple `Z`-redundant subfunctors. -/
theorem isFunctorMorphing_iff_minimal_semisimple [Finite ι] [∀ i, Finite (M_fam i)]
    (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K] [CharZero K]
    [IsAlgClosed K] {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    (U : FDRep K (Aut F)) [Simple U] :
    IsFunctorMorphing K M F U ↔
      ∀ (G : AddSubfunctor F),
        Minimal (· ∈ { G : AddSubfunctor F | IsSemisimpleFunctor G.toFunctor ∧
          ¬ IsDirectSummand (projCoverObj M_fam hIndec G.toFunctor) Z }) G →
        Subsingleton (𝟙_ (FDRep K (parabolicSubgroup G)) ⟶
          Subgroup.resFDRep (parabolicSubgroup G) U) := by
  let S : Set (AddSubfunctor F) := { G : AddSubfunctor F | IsSemisimpleFunctor G.toFunctor ∧
    ¬ IsDirectSummand (projCoverObj M_fam hIndec G.toFunctor) Z }
  rw [isFunctorMorphing_iff_forall_semisimple_projCoverObj hIndec K eM hMin U]
  refine ⟨fun h G hmin ↦ h G hmin.prop.1 hmin.prop.2, fun h G hSS hNotDS ↦ ?_⟩
  have : WellFoundedLT (AddSubfunctor F) := Finite.to_wellFoundedLT
  obtain ⟨G₁, ⟨hG₁S, hG₁G⟩, hmin⟩ :=
    wellFounded_lt.has_min { G₁ : AddSubfunctor F | G₁ ∈ S ∧ G₁ ≤ G } ⟨G, ⟨hSS, hNotDS⟩, le_rfl⟩
  have hG₁min : Minimal (· ∈ S) G₁ :=
    ⟨hG₁S, fun G' hG' hle ↦ by
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact absurd hlt (hmin G' ⟨hG', hle.trans hG₁G⟩)
      · exact le_rfl⟩
  exact subsingleton_hom_parabolic_of_le K hG₁G U (h G₁ hG₁min)

end Lemma411

end Papers.arxiv_2603_26368
