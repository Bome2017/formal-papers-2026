module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thu Hang, Nguyen Thi Thanh Tam,
   Thanh Vu, "Ordered alternating paths and the depth of symbolic powers of cover ideals of
   graphs", arXiv:2607.04231v1, https://arxiv.org/abs/2607.04231v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Papers.arxiv_2607_04231.ForestRegularity
public import Papers.arxiv_2607_04231.SquarefreeAlexanderDuality

import PaperLib.RingTheory.GradedResolution.DisjointSum
import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
import PaperLib.RingTheory.GradedResolution.MinimalResolution
import PaperLib.RingTheory.GradedResolution.MonomialDepth
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Colon Monotonicity and Invalid Koszul Subcomplex Duality

This module establishes Rauf colon projective-dimension monotonicity for monomial ideals,
induced-subgraph cover-ideal projective-dimension monotonicity, and the exact Boolean-cube
connecting isomorphism identifying `(multidegKoszulStrand (indicatorFinsupp W) I).homology (m + 1)`
with `(invalidKoszulStrand (indicatorFinsupp W) I).homology m` when `W` is nonempty, proved in
Lean with standard Lean axioms.

## Main declarations

- **Colon and induced-subgraph `polyPd` monotonicity**: `coverIdeal_colon_singleton_X`,
  `polyPd_quotientIdealObj_colon_X_le`, `polyPd_quotientIdealObj_coverIdeal_induce_le`.
- **Invalid Koszul subcomplex & connecting isomorphism**: `InvalidKoszulSubset`,
  `invalidKoszulD`, `invalidKoszulD_apply`, `invalidKoszulStrand`,
  `validHomologySuccEquivInvalidHomology`.

## Source correspondence

Supports Section 2.1 and Section 2.4 of
`Depth_Powers_Cover_Tree.tex` (`arXiv:2607.04231v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2607_04231

open CategoryTheory CategoryTheory.Abelian TauCeti

/-! ### 1. Rauf colon and induced-subgraph projective-dimension monotonicity -/

section ColonAndInducedPd

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Equality of homogeneous ideals yields equal `polyPd` of their quotient modules. -/
theorem polyPd_quotientIdealObj_of_eq {V k : Type u} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (mvPolynomialGrade V k)) (heq : I₁ = I₂) :
    polyPd (quotientIdealObj V k I₁ h₁) = polyPd (quotientIdealObj V k I₂ h₂) := by
  subst heq
  exact TauCeti.polyPd_of_iso (CategoryTheory.eqToIso rfl)

/-- If `I₁, I₂` are proper homogeneous ideals with
`depth (S / I₁) ≤ depth (S / I₂)`, then `polyPd (S / I₂) ≤ polyPd (S / I₁)`. -/
theorem polyPd_quotientIdealObj_le_of_depth_le {V k : Type u} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (mvPolynomialGrade V k))
    (hI₁ : I₁ ≠ ⊤) (hI₂ : I₂ ≠ ⊤)
    (hdepth : (MvPolynomial.idealOfVars V k).depth
        (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I₁)) ≤
      (MvPolynomial.idealOfVars V k).depth
        (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I₂))) :
    polyPd (quotientIdealObj V k I₂ h₂) ≤ polyPd (quotientIdealObj V k I₁ h₁) := by
  have : Fintype V := Fintype.ofFinite V
  let M₁ := quotientIdealObj V k I₁ h₁
  let M₂ := quotientIdealObj V k I₂ h₂
  have : Nontrivial M₁ := Ideal.Quotient.nontrivial_iff.mpr hI₁
  have : Nontrivial M₂ := Ideal.Quotient.nontrivial_iff.mpr hI₂
  have hab₁ := TauCeti.polyPd_add_depth_eq_card M₁
  have hab₂ := TauCeti.polyPd_add_depth_eq_card M₂
  cases hp₁ : polyPd M₁ with
  | bot => exact absurd ((TauCeti.polyPd_eq_bot_iff M₁).mp hp₁) (not_subsingleton M₁)
  | coe p₁ =>
      cases hp₂ : polyPd M₂ with
      | bot => exact absurd ((TauCeti.polyPd_eq_bot_iff M₂).mp hp₂) (not_subsingleton M₂)
      | coe p₂ =>
          rw [hp₁] at hab₁
          rw [hp₂] at hab₂
          have hab₁' : (p₁ : ℕ∞) + (MvPolynomial.idealOfVars V k).depth
              (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I₁)) = Fintype.card V :=
            WithBot.coe_eq_coe.mp hab₁
          have hab₂' : (p₂ : ℕ∞) + (MvPolynomial.idealOfVars V k).depth
              (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I₂)) = Fintype.card V :=
            WithBot.coe_eq_coe.mp hab₂
          cases hd₁ : (MvPolynomial.idealOfVars V k).depth
              (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I₁)) with
          | top =>
              rw [hd₁] at hab₁'
              exact absurd hab₁' (ENat.top_ne_natCast _)
          | coe d₁ =>
              cases hd₂ : (MvPolynomial.idealOfVars V k).depth
                  (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I₂)) with
              | top =>
                  rw [hd₂] at hab₂'
                  exact absurd hab₂' (ENat.top_ne_natCast _)
              | coe d₂ =>
                  rw [hd₁] at hab₁'
                  rw [hd₂] at hab₂'
                  rw [hd₁, hd₂, ENat.natCast_le_natCast] at hdepth
                  have heq₁ : p₁ + d₁ = Fintype.card V :=
                    ENat.natCast_inj.mp (by norm_cast at hab₁' ⊢)
                  have heq₂ : p₂ + d₂ = Fintype.card V :=
                    ENat.natCast_inj.mp (by norm_cast at hab₂' ⊢)
                  exact WithBot.coe_le_coe.mpr (by omega)

lemma isMonomialIdeal_colon_singleton_X {V k : Type*} [CommSemiring k]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) (v : V) :
    MvPolynomial.IsMonomialIdeal (I.colon {MvPolynomial.X v}) := by
  have hsing : ({MvPolynomial.X v} : Set (MvPolynomial V k)) =
      {MvPolynomial.monomial (Finsupp.single v 1) (1 : k)} := by
    rw [MvPolynomial.X]
  rw [hsing]
  exact hI.isMonomialIdeal_colon_singleton_monomial (Finsupp.single v 1)

lemma isMonomialIdeal_map_rename {V' V k : Type*} [CommSemiring k] (f : V' → V)
    {I : Ideal (MvPolynomial V' k)} (hI : MvPolynomial.IsMonomialIdeal I) :
    MvPolynomial.IsMonomialIdeal (Ideal.map (MvPolynomial.rename f).toRingHom I) := by
  have hspan : Ideal.map (MvPolynomial.rename f).toRingHom I =
      Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) ''
        ((Finsupp.mapDomain f) '' (MvPolynomial.monomialUpperSet I : Set (V' →₀ ℕ)))) := by
    conv_lhs => rw [hI.eq_span_monomial]
    rw [Ideal.map_span]
    congr 1
    ext p
    simp only [Set.mem_image, exists_exists_and_eq_and]
    refine exists_congr fun a ↦ and_congr Iff.rfl ?_
    change MvPolynomial.rename f (MvPolynomial.monomial a (1 : k)) = p ↔ _
    rw [MvPolynomial.rename_monomial]
  rw [hspan]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- Taking the colon of `H.coverIdeal k` by `{MvPolynomial.X v}` coincides with mapping the cover
ideal of the vertex-deleted subgraph `H.comap (Subtype.val : {u : V // u ≠ v} → V)` into
`MvPolynomial V k`. -/
theorem coverIdeal_colon_singleton_X {V : Type*} (k : Type*) [Field k]
    (H : SimpleGraph V) (v : V) :
    (H.coverIdeal k).colon {MvPolynomial.X v} =
      Ideal.map (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
        ((H.comap (Subtype.val : {u : V // u ≠ v} → V)).coverIdeal k) := by
  classical
  let H' := H.comap (Subtype.val : {u : V // u ≠ v} → V)
  have hL : MvPolynomial.IsMonomialIdeal ((H.coverIdeal k).colon {MvPolynomial.X v}) :=
    isMonomialIdeal_colon_singleton_X (isMonomialIdeal_coverIdeal k H) v
  have hR : MvPolynomial.IsMonomialIdeal
      (Ideal.map (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
        (H'.coverIdeal k)) :=
    isMonomialIdeal_map_rename Subtype.val (isMonomialIdeal_coverIdeal k H')
  refine (hL.ext_iff hR).mpr fun α ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  have hmul_eq : MvPolynomial.monomial α (1 : k) * MvPolynomial.X v =
      MvPolynomial.monomial (α + Finsupp.single v 1) (1 : k) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmul_eq, ← MvPolynomial.mem_monomialUpperSet_iff, mem_monomialUpperSet_coverIdeal_iff]
  constructor
  · intro hcov
    let α' : {u : V // u ≠ v} →₀ ℕ :=
      α.comapDomain (Subtype.val : {u : V // u ≠ v} → V) Subtype.val_injective.injOn
    have hα'_mem : MvPolynomial.monomial α' (1 : k) ∈ H'.coverIdeal k := by
      rw [← MvPolynomial.mem_monomialUpperSet_iff, mem_monomialUpperSet_coverIdeal_iff]
      intro a b hab
      rcases hcov hab with ha | hb
      · rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.single_eq_of_ne a.2, add_zero] at ha
        exact Or.inl (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by
          simpa [α', Finsupp.comapDomain_apply] using ha)))
      · rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.single_eq_of_ne b.2, add_zero] at hb
        exact Or.inr (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by
          simpa [α', Finsupp.comapDomain_apply] using hb)))
    have hmap_mem := Ideal.mem_map_of_mem
      (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom hα'_mem
    change MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)
      (MvPolynomial.monomial α' (1 : k)) ∈ _ at hmap_mem
    rw [MvPolynomial.rename_monomial] at hmap_mem
    have hle : α'.mapDomain (Subtype.val : {u : V // u ≠ v} → V) ≤ α := by
      intro x
      by_cases hxv : x = v
      · have h0 : (α'.mapDomain (Subtype.val : {u : V // u ≠ v} → V)) x = 0 :=
          Finsupp.mapDomain_of_notMem_range α' x (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hy hxv)
        rw [h0]; exact Nat.zero_le _
      · have hval : (α'.mapDomain (Subtype.val : {u : V // u ≠ v} → V)) x = α' ⟨x, hxv⟩ := by
          rw [Finsupp.mapDomain_apply]
          refine (Finsupp.sum_eq_single (⟨x, hxv⟩ : {u : V // u ≠ v})
            (g := fun (a : {u : V // u ≠ v}) (m : ℕ) ↦ (Finsupp.single (↑a) m) x)
            (fun a _ ha ↦ Finsupp.single_eq_of_ne (fun h ↦ ha (Subtype.ext h.symm)))
            (fun _ ↦ by simp)).trans ?_
          simp
        rw [hval]
        simp [α', Finsupp.comapDomain_apply]
    rw [← MvPolynomial.mem_monomialUpperSet_iff] at hmap_mem ⊢
    exact (MvPolynomial.monomialUpperSet _).upper hle hmap_mem
  · intro hmem a b hab
    rw [← MvPolynomial.mem_monomialUpperSet_iff] at hmem
    let S : Set (V →₀ ℕ) :=
      {β : V →₀ ℕ | ∀ x y, H.Adj x y → x ∈ β.support ∨ y ∈ β.support ∨ x = v ∨ y = v}
    have hsub : Ideal.map (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
        (H'.coverIdeal k) ≤
        Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) '' S) := by
      rw [Ideal.map_le_iff_le_comap]
      conv_lhs => rw [(isMonomialIdeal_coverIdeal k H').eq_span_monomial]
      rw [Ideal.span_le]
      rintro _ ⟨β', hβ', rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      change MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)
        (MvPolynomial.monomial β' (1 : k)) ∈ _
      rw [MvPolynomial.rename_monomial]
      refine Ideal.subset_span ⟨β'.mapDomain (Subtype.val : {u : V // u ≠ v} → V), ?_, rfl⟩
      intro x y hxy
      by_cases hxv : x = v
      · exact Or.inr (Or.inr (Or.inl hxv))
      · by_cases hyv : y = v
        · exact Or.inr (Or.inr (Or.inr hyv))
        · have hcov' := (mem_monomialUpperSet_coverIdeal_iff (k := k) H' β').mp hβ'
          rcases hcov' (by exact hxy : H'.Adj ⟨x, hxv⟩ ⟨y, hyv⟩) with hx | hy
          · left
            rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
            rw [Finsupp.mem_support_iff]
            have hmapx : (β'.mapDomain (Subtype.val : {u : V // u ≠ v} → V)) x = β' ⟨x, hxv⟩ := by
              rw [Finsupp.mapDomain_apply]
              refine (Finsupp.sum_eq_single (⟨x, hxv⟩ : {u : V // u ≠ v})
                (g := fun (a : {u : V // u ≠ v}) (m : ℕ) ↦ (Finsupp.single (↑a) m) x)
                (fun a _ ha ↦ Finsupp.single_eq_of_ne (fun h ↦ ha (Subtype.ext h.symm)))
                (fun _ ↦ by simp)).trans ?_
              simp
            rwa [hmapx]
          · right; left
            rw [Finset.mem_coe, Finsupp.mem_support_iff] at hy
            rw [Finsupp.mem_support_iff]
            have hmapy : (β'.mapDomain (Subtype.val : {u : V // u ≠ v} → V)) y = β' ⟨y, hyv⟩ := by
              rw [Finsupp.mapDomain_apply]
              refine (Finsupp.sum_eq_single (⟨y, hyv⟩ : {u : V // u ≠ v})
                (g := fun (a : {u : V // u ≠ v}) (m : ℕ) ↦ (Finsupp.single (↑a) m) y)
                (fun a _ ha ↦ Finsupp.single_eq_of_ne (fun h ↦ ha (Subtype.ext h.symm)))
                (fun _ ↦ by simp)).trans ?_
              simp
            rwa [hmapy]
    have hmon := hsub hmem
    have hsupp_one : ∀ β : V →₀ ℕ, (MvPolynomial.monomial β (1 : k)).support = {β} := fun β ↦ by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
    have hex_supp : ∀ p ∈ Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : k)) '' S),
        ∀ γ ∈ p.support, ∃ β ∈ S, β ≤ γ := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨β, hβS, rfl⟩ γ hγ
        rw [hsupp_one, Finset.mem_singleton] at hγ
        subst γ; exact ⟨β, hβS, le_rfl⟩
      · intro γ hγ; simp at hγ
      · intro p₁ p₂ _ _ ih₁ ih₂ γ hγ
        rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with hγ₁ | hγ₂
        · exact ih₁ γ hγ₁
        · exact ih₂ γ hγ₂
      · intro c p₁ _ ih γ hγ
        obtain ⟨δ, _, η, hη, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hγ)
        obtain ⟨β, hβS, hβη⟩ := ih η hη
        exact ⟨β, hβS, hβη.trans le_add_self⟩
    obtain ⟨β, hβ_cov, hβ_le⟩ := hex_supp _ hmon α
      (by rw [hsupp_one]; exact Finset.mem_singleton_self α)
    rcases hβ_cov a b hab with ha | hb | hav | hbv
    · left
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]
      have ha0 : 0 < β a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
      have ha1 := hβ_le a
      omega
    · right
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]
      have hb0 : 0 < β b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
      have hb1 := hβ_le b
      omega
    · left
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply, hav, Finsupp.single_eq_same]
      omega
    · right
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply, hbv, Finsupp.single_eq_same]
      omega

/-- For any monomial ideal `I` and variable `v : V` such that `I.colon {X v} ≠ ⊤`,
`polyPd (S / (I.colon {X v})) ≤ polyPd (S / I)`. -/
theorem polyPd_quotientIdealObj_colon_X_le {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) (v : V)
    (hne : I.colon {MvPolynomial.X v} ≠ ⊤) :
    polyPd (quotientIdealObj V k (I.colon {MvPolynomial.X v})
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
          (isMonomialIdeal_colon_singleton_X hI v))) ≤
      polyPd (quotientIdealObj V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) := by
  have : Fintype V := Fintype.ofFinite V
  have hI_ne : I ≠ ⊤ := fun htop ↦ hne (by simp [htop])
  exact polyPd_quotientIdealObj_le_of_depth_le _ _ hI_ne hne
    (hI.depth_idealOfVars_quotient_le_colon_X v)

/-- Deleting a single vertex `v : V` does not increase `polyPd (S / H.coverIdeal k)`. -/
theorem polyPd_quotientIdealObj_coverIdeal_comap_le {V k : Type u} [Field k] [Finite V]
    (H : SimpleGraph V) (v : V) :
    polyPd (quotientIdealObj {u : V // u ≠ v} k ((H.comap Subtype.val).coverIdeal k)
        (isHomogeneous_coverIdeal k (H.comap Subtype.val))) ≤
      polyPd (quotientIdealObj V k (H.coverIdeal k) (isHomogeneous_coverIdeal k H)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let H' := H.comap (Subtype.val : {u : V // u ≠ v} → V)
  by_cases hH'_top : H'.coverIdeal k = ⊤
  · have hsub : Subsingleton
        (quotientIdealObj {u : V // u ≠ v} k (H'.coverIdeal k)
          (isHomogeneous_coverIdeal k H')) :=
      Submodule.Quotient.subsingleton_iff.mpr hH'_top
    rw [(TauCeti.polyPd_eq_bot_iff _).mpr hsub]
    exact bot_le
  · have hcol_eq : (H.coverIdeal k).colon {MvPolynomial.X v} =
        Ideal.map (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
          (H'.coverIdeal k) :=
      coverIdeal_colon_singleton_X k H v
    have hne : (H.coverIdeal k).colon {MvPolynomial.X v} ≠ ⊤ := by
      rw [hcol_eq]
      intro htop
      have h1 : (1 : MvPolynomial V k) ∈
          Ideal.map (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
            (H'.coverIdeal k) := htop ▸ Submodule.mem_top
      let proj : MvPolynomial V k →+* MvPolynomial {u : V // u ≠ v} k :=
        (MvPolynomial.aeval fun u : V ↦
          if h : u = v then 0 else MvPolynomial.X ⟨u, h⟩).toRingHom
      have hproj_comp : proj.comp
          (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom =
          RingHom.id _ :=
        MvPolynomial.ringHom_ext (fun c ↦ by simp [proj])
          fun ⟨u, hu⟩ ↦ by simp [proj, dite_eq_right hu]
      have h1' : (1 : MvPolynomial {u : V // u ≠ v} k) ∈ H'.coverIdeal k := by
        have hm := Ideal.mem_map_of_mem proj h1
        rw [map_one, Ideal.map_map, hproj_comp, Ideal.map_id] at hm
        exact hm
      exact hH'_top (Ideal.eq_top_of_isUnit_mem _ h1' isUnit_one)
    calc
      polyPd (quotientIdealObj {u : V // u ≠ v} k (H'.coverIdeal k)
          (isHomogeneous_coverIdeal k H')) =
        polyPd (quotientIdealObj V k
          (Ideal.map (MvPolynomial.rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
            (H'.coverIdeal k))
          (TauCeti.isHomogeneous_map_rename Subtype.val
            (isHomogeneous_coverIdeal k H'))) :=
        (TauCeti.polyPd_quotientIdealObj_rename_subtype_val v (H'.coverIdeal k)
          (isHomogeneous_coverIdeal k H')).symm
      _ = polyPd (quotientIdealObj V k ((H.coverIdeal k).colon {MvPolynomial.X v})
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
              (isMonomialIdeal_colon_singleton_X (isMonomialIdeal_coverIdeal k H) v))) :=
        polyPd_quotientIdealObj_of_eq _ _ hcol_eq.symm
      _ ≤ polyPd (quotientIdealObj V k (H.coverIdeal k) (isHomogeneous_coverIdeal k H)) :=
        polyPd_quotientIdealObj_colon_X_le (isMonomialIdeal_coverIdeal k H) v hne

/-- Restricting to any induced subgraph `H.comap (Subtype.val : {x : V // x ∈ W} → V)` does not
increase `polyPd (S / H.coverIdeal k)`. -/
theorem polyPd_quotientIdealObj_coverIdeal_induce_le {V k : Type u} [Field k] [Finite V]
    (H : SimpleGraph V) (W : Finset V) :
    polyPd (quotientIdealObj {x : V // x ∈ W} k
        ((H.comap (Subtype.val : {x : V // x ∈ W} → V)).coverIdeal k)
        (isHomogeneous_coverIdeal k (H.comap _))) ≤
      polyPd (quotientIdealObj V k (H.coverIdeal k) (isHomogeneous_coverIdeal k H)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (n : ℕ) (V' : Type u) [Fintype V'] (H' : SimpleGraph V') (W' : Finset V'),
      (Finset.univ \ W').card = n →
      polyPd (quotientIdealObj {x : V' // x ∈ W'} k
          ((H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k)
          (isHomogeneous_coverIdeal k (H'.comap _))) ≤
        polyPd (quotientIdealObj V' k (H'.coverIdeal k) (isHomogeneous_coverIdeal k H')) from
    h (Finset.univ \ W).card V H W rfl
  intro n
  induction n with
  | zero =>
      intro V' _ H' W' hcard
      have hW'_univ : ∀ x : V', x ∈ W' := fun x ↦ by
        by_contra hx
        have hmem : x ∈ Finset.univ \ W' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        have hpos : 0 < (Finset.univ \ W').card := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      let e : {x : V' // x ∈ W'} ≃ V' := Equiv.subtypeUnivEquiv hW'_univ
      have hmap : Ideal.map (MvPolynomial.rename e).toRingHom
          ((H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k) =
          H'.coverIdeal k := by
        have hL : MvPolynomial.IsMonomialIdeal (Ideal.map (MvPolynomial.rename e).toRingHom
            ((H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k)) :=
          isMonomialIdeal_map_rename e (isMonomialIdeal_coverIdeal k _)
        refine (hL.ext_iff (isMonomialIdeal_coverIdeal k H')).mpr fun α ↦ ?_
        have hpre : MvPolynomial.monomial α (1 : k) ∈
            Ideal.map (MvPolynomial.rename e).toRingHom
              ((H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k) ↔
            MvPolynomial.monomial (α.comapDomain e e.injective.injOn) (1 : k) ∈
              (H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k := by
          have heq_m : MvPolynomial.rename e
              (MvPolynomial.monomial (α.comapDomain e e.injective.injOn) (1 : k)) =
              MvPolynomial.monomial α (1 : k) := by
            rw [MvPolynomial.rename_monomial, Finsupp.mapDomain_comapDomain e e.injective _
              (fun x _ ↦ ⟨e.symm x, e.apply_symm_apply x⟩)]
          refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
          · have hm' := Ideal.mem_map_of_mem (MvPolynomial.rename e.symm).toRingHom hm
            rw [Ideal.map_map] at hm'
            have hcomp : (MvPolynomial.rename e.symm).toRingHom.comp
                (MvPolynomial.rename e).toRingHom = RingHom.id _ :=
              MvPolynomial.ringHom_ext (fun _ : k ↦ by simp) (fun _ ↦ by simp)
            rw [hcomp, Ideal.map_id] at hm'
            have hsymm : MvPolynomial.rename e.symm (MvPolynomial.monomial α (1 : k)) =
                MvPolynomial.monomial (α.comapDomain e e.injective.injOn) (1 : k) := by
              apply MvPolynomial.rename_injective e e.injective
              have hcomp2 : MvPolynomial.rename e (MvPolynomial.rename e.symm
                  (MvPolynomial.monomial α (1 : k))) = MvPolynomial.monomial α (1 : k) := by
                simp [MvPolynomial.rename_rename]
              exact hcomp2.trans heq_m.symm
            change MvPolynomial.rename e.symm (MvPolynomial.monomial α (1 : k)) ∈ _ at hm'
            rwa [hsymm] at hm'
          · have hm' := Ideal.mem_map_of_mem (MvPolynomial.rename e).toRingHom hm
            change MvPolynomial.rename e
              (MvPolynomial.monomial (α.comapDomain e e.injective.injOn) (1 : k)) ∈ _ at hm'
            rwa [heq_m] at hm'
        rw [hpre, ← MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.mem_monomialUpperSet_iff,
          mem_monomialUpperSet_coverIdeal_iff, mem_monomialUpperSet_coverIdeal_iff]
        refine ⟨fun hcov a b hab ↦ ?_, fun hcov a b hab ↦ ?_⟩
        · rcases hcov (by exact hab : (H'.comap _).Adj ⟨a, hW'_univ a⟩ ⟨b, hW'_univ b⟩) with ha | hb
          · rw [Finset.mem_coe, Finsupp.mem_support_iff,
              Finsupp.comapDomain_apply] at ha
            exact Or.inl (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr ha))
          · rw [Finset.mem_coe, Finsupp.mem_support_iff,
              Finsupp.comapDomain_apply] at hb
            exact Or.inr (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hb))
        · rcases hcov hab with ha | hb
          · exact Or.inl (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by
              simpa [Finsupp.comapDomain_apply, e] using Finset.mem_coe.mp ha)))
          · exact Or.inr (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by
              simpa [Finsupp.comapDomain_apply, e] using Finset.mem_coe.mp hb)))
      rw [← TauCeti.polyPd_quotientIdealObj_renameEquiv e
          ((H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k)
          (isHomogeneous_coverIdeal k (H'.comap _)),
        polyPd_quotientIdealObj_of_eq
          (TauCeti.isHomogeneous_map_rename e (isHomogeneous_coverIdeal k (H'.comap _)))
          (isHomogeneous_coverIdeal k H') hmap]
  | succ m ih =>
      intro V' _ H' W' hcard
      obtain ⟨v, hv_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ W').card)
      have hv_not : v ∉ W' := (Finset.mem_sdiff.mp hv_sdiff).2
      let V₁ : Type u := {u : V' // u ≠ v}
      let H₁ : SimpleGraph V₁ := H'.comap Subtype.val
      let W₁ : Finset V₁ := W'.subtype (fun u ↦ u ≠ v)
      have hcard₁ : (Finset.univ \ W₁).card = m := by
        have hbij : (Finset.univ \ W₁).card = ((Finset.univ \ W').erase v).card := by
          refine Finset.card_bij (fun u _ ↦ u.1)
            (fun u hu ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, fun hmem ↦ (Finset.mem_sdiff.mp hu).2
                (Finset.mem_subtype.mpr hmem)⟩⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun u hu ↦ ?_)
          obtain ⟨huv, hu_sd⟩ := Finset.mem_erase.mp hu
          refine ⟨⟨u, huv⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hsub ↦
            (Finset.mem_sdiff.mp hu_sd).2 (Finset.mem_subtype.mp hsub)⟩, rfl⟩
        rw [hbij, Finset.card_erase_of_mem hv_sdiff, hcard]; omega
      let e : {x : V' // x ∈ W'} ≃ {y : V₁ // y ∈ W₁} :=
        { toFun := fun x ↦ ⟨⟨x.1, fun h_eq ↦ hv_not (h_eq ▸ x.2)⟩,
            Finset.mem_subtype.mpr x.2⟩
          invFun := fun y ↦ ⟨y.1.1, Finset.mem_subtype.mp y.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      have hmap : Ideal.map (MvPolynomial.rename e).toRingHom
          ((H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k) =
          (H₁.comap (Subtype.val : {y : V₁ // y ∈ W₁} → V₁)).coverIdeal k := by
        have hL : MvPolynomial.IsMonomialIdeal (Ideal.map (MvPolynomial.rename e).toRingHom
            ((H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k)) :=
          isMonomialIdeal_map_rename e (isMonomialIdeal_coverIdeal k _)
        refine (hL.ext_iff (isMonomialIdeal_coverIdeal k _)).mpr fun α ↦ ?_
        have hpre : MvPolynomial.monomial α (1 : k) ∈
            Ideal.map (MvPolynomial.rename e).toRingHom
              ((H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k) ↔
            MvPolynomial.monomial (α.comapDomain e e.injective.injOn) (1 : k) ∈
              (H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k := by
          have heq_m : MvPolynomial.rename e
              (MvPolynomial.monomial (α.comapDomain e e.injective.injOn) (1 : k)) =
              MvPolynomial.monomial α (1 : k) := by
            rw [MvPolynomial.rename_monomial, Finsupp.mapDomain_comapDomain e e.injective _
              (fun x _ ↦ ⟨e.symm x, e.apply_symm_apply x⟩)]
          refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
          · have hm' := Ideal.mem_map_of_mem (MvPolynomial.rename e.symm).toRingHom hm
            rw [Ideal.map_map] at hm'
            have hcomp : (MvPolynomial.rename e.symm).toRingHom.comp
                (MvPolynomial.rename e).toRingHom = RingHom.id _ :=
              MvPolynomial.ringHom_ext (fun _ : k ↦ by simp) (fun _ ↦ by simp)
            rw [hcomp, Ideal.map_id] at hm'
            have hsymm : MvPolynomial.rename e.symm (MvPolynomial.monomial α (1 : k)) =
                MvPolynomial.monomial (α.comapDomain e e.injective.injOn) (1 : k) := by
              apply MvPolynomial.rename_injective e e.injective
              have hcomp2 : MvPolynomial.rename e (MvPolynomial.rename e.symm
                  (MvPolynomial.monomial α (1 : k))) = MvPolynomial.monomial α (1 : k) := by
                simp [MvPolynomial.rename_rename]
              exact hcomp2.trans heq_m.symm
            change MvPolynomial.rename e.symm (MvPolynomial.monomial α (1 : k)) ∈ _ at hm'
            rwa [hsymm] at hm'
          · have hm' := Ideal.mem_map_of_mem (MvPolynomial.rename e).toRingHom hm
            change MvPolynomial.rename e
              (MvPolynomial.monomial (α.comapDomain e e.injective.injOn) (1 : k)) ∈ _ at hm'
            rwa [heq_m] at hm'
        rw [hpre, ← MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.mem_monomialUpperSet_iff,
          mem_monomialUpperSet_coverIdeal_iff, mem_monomialUpperSet_coverIdeal_iff]
        refine ⟨fun hcov a b hab ↦ ?_, fun hcov a b hab ↦ ?_⟩
        · rcases hcov (by exact hab : (H'.comap _).Adj (e.symm a) (e.symm b)) with ha | hb
          · rw [Finset.mem_coe, Finsupp.mem_support_iff,
              Finsupp.comapDomain_apply] at ha
            exact Or.inl (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by simpa using ha)))
          · rw [Finset.mem_coe, Finsupp.mem_support_iff,
              Finsupp.comapDomain_apply] at hb
            exact Or.inr (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by simpa using hb)))
        · rcases hcov (by exact hab : (H₁.comap _).Adj (e a) (e b)) with ha | hb
          · exact Or.inl (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by
              simpa [Finsupp.comapDomain_apply] using Finset.mem_coe.mp ha)))
          · exact Or.inr (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by
              simpa [Finsupp.comapDomain_apply] using Finset.mem_coe.mp hb)))
      calc
        polyPd (quotientIdealObj {x : V' // x ∈ W'} k
            ((H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k)
            (isHomogeneous_coverIdeal k (H'.comap _))) =
          polyPd (quotientIdealObj {y : V₁ // y ∈ W₁} k
            ((H₁.comap (Subtype.val : {y : V₁ // y ∈ W₁} → V₁)).coverIdeal k)
            (isHomogeneous_coverIdeal k (H₁.comap _))) := by
          rw [← TauCeti.polyPd_quotientIdealObj_renameEquiv e
              ((H'.comap (Subtype.val : {x : V' // x ∈ W'} → V')).coverIdeal k)
              (isHomogeneous_coverIdeal k (H'.comap _)),
            polyPd_quotientIdealObj_of_eq _ _ hmap]
        _ ≤ polyPd (quotientIdealObj V₁ k (H₁.coverIdeal k) (isHomogeneous_coverIdeal k H₁)) :=
          ih V₁ H₁ W₁ (by convert hcard₁)
        _ ≤ polyPd (quotientIdealObj V' k (H'.coverIdeal k) (isHomogeneous_coverIdeal k H')) :=
          polyPd_quotientIdealObj_coverIdeal_comap_le H' v

end ColonAndInducedPd

/-! ### 2. Boolean-cube complement duality and Terai's identity -/

section BooleanCubeDuality

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- For every simple graph `H` and nonempty `W : Finset V`, the top-degree homology
`H_{|W|}(K_•(S / H.edgeIdeal k)_{1_W})` vanishes. -/
theorem multidegKoszulStrand_edgeIdeal_top_homology_subsingleton
    {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) {W : Finset V} (hW_ne : W.Nonempty) :
    Subsingleton
      ((multidegKoszulStrand (indicatorFinsupp W) (H.edgeIdeal k)).homology W.card) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hW_ne
  obtain ⟨m, hm⟩ : ∃ m, W.card = m + 1 :=
    ⟨W.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨v₀, hv₀⟩)).symm⟩
  rw [hm]
  have hsub_q : Subsingleton
      (LinearMap.ker
        ((multidegKoszulStrand (indicatorFinsupp W) (H.edgeIdeal k)).d (m + 1) m).hom ⧸
        (LinearMap.range
          ((multidegKoszulStrand (indicatorFinsupp W) (H.edgeIdeal k)).d (m + 2) (m + 1)).hom).comap
            (LinearMap.ker
              ((multidegKoszulStrand (indicatorFinsupp W) (H.edgeIdeal k)).d
                (m + 1) m).hom).subtype) := by
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
    rintro ⟨c, hc⟩ _
    suffices hc0 : c = 0 by
      subst hc0; exact Submodule.zero_mem _
    funext s
    have hsW : s.1.val = W := by
      have hsub : s.1.val ⊆ W :=
        Finset.coe_subset.mp (by simpa [support_indicatorFinsupp] using s.2.1)
      exact Finset.eq_of_subset_of_card_le hsub (by rw [s.1.2, hm])
    have ht_card : (W.erase v₀).card = m := by
      rw [Finset.card_erase_of_mem hv₀, hm]; omega
    have ht_sub : ((W.erase v₀ : Finset V) : Set V) ⊆
        ((indicatorFinsupp W).support : Set V) := by
      rw [support_indicatorFinsupp]; exact Finset.coe_subset.mpr (Finset.erase_subset v₀ W)
    have ht_notMem : indicatorFinsupp W - indicatorFinsupp (W.erase v₀) ∉
        MvPolynomial.monomialUpperSet (H.edgeIdeal k) := by
      rw [mem_monomialUpperSet_edgeIdeal_iff, not_not,
        indicatorFinsupp_tsub_eq (Finset.erase_subset v₀ W), support_indicatorFinsupp,
        Finset.sdiff_erase_self hv₀, Finset.coe_singleton]
      intro a ha b hb hab
      exact absurd ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm) hab
    let t₀ : ValidKoszulSubset (indicatorFinsupp W) (H.edgeIdeal k) m :=
      ⟨⟨W.erase v₀, ht_card⟩, ⟨ht_sub, ht_notMem⟩⟩
    let c' : ValidKoszulSubset (indicatorFinsupp W) (H.edgeIdeal k) (m + 1) → k := c
    have hc_ker : multidegKoszulD (indicatorFinsupp W) (H.edgeIdeal k) m c' = 0 := by
      rw [multidegKoszulStrand_d] at hc
      exact LinearMap.mem_ker.mp hc
    have hd_eval : multidegKoszulD (indicatorFinsupp W) (H.edgeIdeal k) m c' t₀ = 0 :=
      congrFun hc_ker t₀
    rw [multidegKoszulD_apply] at hd_eval
    rw [Finset.sum_eq_single s] at hd_eval
    · have hsign_sq : koszulSign (k := k) m s.1 t₀.1 * koszulSign (k := k) m s.1 t₀.1 = 1 :=
        koszulSign_sq_eq_one (k := k) m (hsW ▸ hv₀) (by simp [t₀, hsW])
      have hmul := congrArg (fun x ↦ koszulSign (k := k) m s.1 t₀.1 * x) hd_eval
      rw [← mul_assoc, hsign_sq, one_mul, mul_zero] at hmul
      exact hmul
    · intro s' _ hs's
      exfalso
      have hs'W : s'.1.val = W := by
        have hsub : s'.1.val ⊆ W :=
          Finset.coe_subset.mp (by simpa [support_indicatorFinsupp] using s'.2.1)
        exact Finset.eq_of_subset_of_card_le hsub (by rw [s'.1.2, hm])
      exact hs's (Subtype.ext (Subtype.ext (hs'W.trans hsW.symm)))
    · intro hnot; exact absurd (Finset.mem_univ s) hnot
  exact @Equiv.subsingleton _ _
    (chainHomologySuccEquiv
      (multidegKoszulStrand (indicatorFinsupp W) (H.edgeIdeal k)) m).toEquiv hsub_q

/-- Subsets `s ⊆ b.support` of cardinality `q` that are *invalid*
(`b - 1_s ∈ monomialUpperSet I`). -/
abbrev InvalidKoszulSubset {V k : Type u} [Field k] (b : V →₀ ℕ)
    (I : Ideal (MvPolynomial V k)) (q : ℕ) : Type u :=
  {s : Set.powersetCard V q //
    (s.val : Set V) ⊆ (b.support : Set V) ∧
      b - indicatorFinsupp s.val ∈ MvPolynomial.monomialUpperSet I}

/-- The Koszul differential restricted to invalid subsets
(`b - 1_s ∈ monomialUpperSet I`). -/
noncomputable def invalidKoszulD {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ) :
    (InvalidKoszulSubset b I (q + 1) → k) →ₗ[k] (InvalidKoszulSubset b I q → k) where
  toFun c t := by
    classical
    exact ∑ s : InvalidKoszulSubset b I (q + 1), koszulSign (k := k) q s.1 t.1 * c s
  map_add' _ _ := funext fun _ ↦ by
    classical
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    classical
    simp [mul_left_comm, Finset.mul_sum]

@[simp]
theorem invalidKoszulD_apply {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (c : InvalidKoszulSubset b I (q + 1) → k) (t : InvalidKoszulSubset b I q) :
    invalidKoszulD b I q c t =
      by
        classical
        exact ∑ s : InvalidKoszulSubset b I (q + 1), koszulSign (k := k) q s.1 t.1 * c s := by
  rfl

theorem invalidKoszulD_comp {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ) :
    (invalidKoszulD b I q).comp (invalidKoszulD b I (q + 1)) = 0 := by
  classical
  apply LinearMap.ext; intro c; funext u
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, invalidKoszulD,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← Finset.sum_mul]
  suffices hsum : (∑ t : InvalidKoszulSubset b I (q + 1),
      koszulSign (k := k) q t.1 u.1 * koszulSign (k := k) (q + 1) s.1 t.1) = 0 by
    rw [hsum, zero_mul]
  have hsub_sum : (∑ t : Set.powersetCard V (q + 1),
      if (t.val : Set V) ⊆ (b.support : Set V) ∧
          b - indicatorFinsupp t.val ∈ MvPolynomial.monomialUpperSet I then
        koszulSign (k := k) q t u.1 * koszulSign (k := k) (q + 1) s.1 t
      else 0) =
      ∑ t : Set.powersetCard V (q + 1),
        koszulSign (k := k) q t u.1 * koszulSign (k := k) (q + 1) s.1 t := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with ht
    · rfl
    · by_cases hts : ∃ v ∈ s.1.val, t.val = s.1.val.erase v
      · obtain ⟨v, hv, hteq⟩ := hts
        by_cases hut : ∃ w ∈ t.val, u.1.val = t.val.erase w
        · obtain ⟨w, _, _⟩ := hut
          exfalso; apply ht; refine ⟨?_, ?_⟩
          · rw [hteq]; exact (Finset.coe_subset.mpr (Finset.erase_subset v _)).trans s.2.1
          · refine (MvPolynomial.monomialUpperSet I).upper ?_ s.2.2
            intro z
            simp only [Finsupp.tsub_apply, indicatorFinsupp_apply, hteq]
            by_cases hzv : z = v
            · subst hzv; simp [hv]
            · simp [Finset.mem_erase, hzv]
        · have hzero : koszulSign (k := k) q t u.1 = 0 := by
            rw [koszulSign_def]
            refine Finset.sum_eq_zero fun w hw ↦ ite_eq_right_iff.mpr fun hueq ↦
              absurd ⟨w, hw, hueq⟩ hut
          rw [hzero, zero_mul]
      · have hzero : koszulSign (k := k) (q + 1) s.1 t = 0 := by
          rw [koszulSign_def]
          refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun hteq ↦
            absurd ⟨v, hv, hteq⟩ hts
        rw [hzero, mul_zero]
  have hsub_eq : (∑ t : InvalidKoszulSubset b I (q + 1),
      koszulSign (k := k) q t.1 u.1 * koszulSign (k := k) (q + 1) s.1 t.1) =
    ∑ t : Set.powersetCard V (q + 1),
      if (t.val : Set V) ⊆ (b.support : Set V) ∧
          b - indicatorFinsupp t.val ∈ MvPolynomial.monomialUpperSet I then
        koszulSign (k := k) q t u.1 * koszulSign (k := k) (q + 1) s.1 t
      else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun t : Set.powersetCard V (q + 1) ↦
      (t.val : Set V) ⊆ (b.support : Set V) ∧
        b - indicatorFinsupp t.val ∈ MvPolynomial.monomialUpperSet I)
      (fun _ ↦ by simp)
      (fun t ↦ koszulSign (k := k) q t u.1 * koszulSign (k := k) (q + 1) s.1 t),
      Finset.sum_filter]
  rw [hsub_eq, hsub_sum]
  exact koszulSign_comp_eq_zero q s.1 u.1

/-- The subcomplex of the Koszul strand supported on invalid subsets
(`b - 1_s ∈ monomialUpperSet I`). -/
@[expose] noncomputable def invalidKoszulStrand {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) :
    ChainComplex (ModuleCat.{u} k) ℕ :=
  ChainComplex.of (fun q ↦ ModuleCat.of k (InvalidKoszulSubset b I q → k))
    (fun q ↦ ModuleCat.ofHom (invalidKoszulD b I q))
    fun q ↦ ModuleCat.hom_ext (invalidKoszulD_comp b I q)

lemma invalidKoszulStrand_X {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ) :
    (invalidKoszulStrand b I).X q = ModuleCat.of k (InvalidKoszulSubset b I q → k) := by
  rfl

lemma invalidKoszulStrand_d {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ) :
    (invalidKoszulStrand b I).d (q + 1) q = ModuleCat.ofHom (invalidKoszulD b I q) := by
  simp [invalidKoszulStrand]

private noncomputable def extVal {V k : Type u} [Field k]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (c : ValidKoszulSubset b I q → k) :
    ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) q → k := fun s ↦ by
  classical
  exact if hs : b - indicatorFinsupp s.1.val ∉ MvPolynomial.monomialUpperSet I then
    c ⟨s.1, ⟨s.2.1, hs⟩⟩
  else 0

private noncomputable def extInv {V k : Type u} [Field k]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (z : InvalidKoszulSubset b I q → k) :
    ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) q → k := fun s ↦ by
  classical
  exact if hs : b - indicatorFinsupp s.1.val ∈ MvPolynomial.monomialUpperSet I then
    z ⟨s.1, ⟨s.2.1, hs⟩⟩
  else 0

private noncomputable def resVal {V k : Type u} [Field k]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (f : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) q → k) :
    ValidKoszulSubset b I q → k := fun s ↦
  f ⟨s.1, ⟨s.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩

private noncomputable def resInv {V k : Type u} [Field k]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (f : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) q → k) :
    InvalidKoszulSubset b I q → k := fun s ↦
  f ⟨s.1, ⟨s.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩

private lemma extVal_of_notMem {V k : Type u} [Field k]
    {b : V →₀ ℕ} {I : Ideal (MvPolynomial V k)} {q : ℕ}
    (c : ValidKoszulSubset b I q → k)
    (s : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) q)
    (hs : b - indicatorFinsupp s.1.val ∉ MvPolynomial.monomialUpperSet I) :
    extVal b I q c s = c ⟨s.1, ⟨s.2.1, hs⟩⟩ := by
  classical
  exact dite_eq_left hs

private lemma extVal_of_mem {V k : Type u} [Field k]
    {b : V →₀ ℕ} {I : Ideal (MvPolynomial V k)} {q : ℕ}
    (c : ValidKoszulSubset b I q → k)
    (s : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) q)
    (hs : b - indicatorFinsupp s.1.val ∈ MvPolynomial.monomialUpperSet I) :
    extVal b I q c s = 0 := by
  classical
  exact dite_eq_right (not_not_intro hs)

private lemma extInv_of_mem {V k : Type u} [Field k]
    {b : V →₀ ℕ} {I : Ideal (MvPolynomial V k)} {q : ℕ}
    (z : InvalidKoszulSubset b I q → k)
    (s : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) q)
    (hs : b - indicatorFinsupp s.1.val ∈ MvPolynomial.monomialUpperSet I) :
    extInv b I q z s = z ⟨s.1, ⟨s.2.1, hs⟩⟩ := by
  classical
  exact dite_eq_left hs

private lemma extInv_of_notMem {V k : Type u} [Field k]
    {b : V →₀ ℕ} {I : Ideal (MvPolynomial V k)} {q : ℕ}
    (z : InvalidKoszulSubset b I q → k)
    (s : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) q)
    (hs : b - indicatorFinsupp s.1.val ∉ MvPolynomial.monomialUpperSet I) :
    extInv b I q z s = 0 := by
  classical
  exact dite_eq_right hs

private lemma cube_d_split {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (f : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) (q + 1) → k)
    (t : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) q) :
    multidegKoszulD b ⊥ q f t =
      by
        classical
        exact (∑ s : ValidKoszulSubset b I (q + 1),
          koszulSign (k := k) q s.1 t.1 * resVal b I (q + 1) f s) +
        (∑ s : InvalidKoszulSubset b I (q + 1),
          koszulSign (k := k) q s.1 t.1 * resInv b I (q + 1) f s) := by
  classical
  rw [multidegKoszulD_apply]
  dsimp only [resVal, resInv]
  let P : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) (q + 1) → Prop :=
    fun s ↦ b - indicatorFinsupp s.1.val ∉ MvPolynomial.monomialUpperSet I
  have hsplit := (Fintype.sum_subtype_add_sum_subtype (p := P)
    (fun s : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) (q + 1) ↦
      koszulSign (k := k) q s.1 t.1 * f s)).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun s _ ↦ ⟨s.1.1, ⟨s.1.2.1, s.2⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.val) h))))
      (fun s _ ↦ ⟨⟨⟨s.1, ⟨s.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩, s.2.2⟩,
        Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.sum_bij (fun s _ ↦ ⟨s.1.1, ⟨s.1.2.1, not_not.mp s.2⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.val) h))))
      (fun s _ ↦ ⟨⟨⟨s.1, ⟨s.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩,
        not_not_intro s.2.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

lemma koszulSign_eq_zero_of_valid_to_invalid {V k : Type u} [Field k]
    [LinearOrder V] {b : V →₀ ℕ} {I : Ideal (MvPolynomial V k)} {q : ℕ}
    (s : InvalidKoszulSubset b I (q + 1)) (t : ValidKoszulSubset b I q) :
    koszulSign (k := k) q s.1 t.1 = 0 := by
  rw [koszulSign_def]
  refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right fun hteq ↦ t.2.2 ?_
  refine (MvPolynomial.monomialUpperSet I).upper ?_ s.2.2
  intro w
  simp only [Finsupp.tsub_apply, indicatorFinsupp_apply, hteq]
  by_cases hwv : w = v
  · subst hwv; simp [hv]
  · simp [Finset.mem_erase, hwv]

private lemma resVal_cube_d_extInv {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (z : InvalidKoszulSubset b I (q + 1) → k) (t : ValidKoszulSubset b I q) :
    resVal b I q (multidegKoszulD b ⊥ q (extInv b I (q + 1) z)) t = 0 := by
  classical
  dsimp only [resVal]
  rw [cube_d_split b I q]
  have h1 : (∑ s : ValidKoszulSubset b I (q + 1),
      koszulSign (k := k) q s.1 t.1 *
        resVal b I (q + 1) (extInv b I (q + 1) z) s) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      dsimp only [resVal, extInv]
      rw [dite_eq_right s.2.2, mul_zero]
  have h2 : (∑ s : InvalidKoszulSubset b I (q + 1),
      koszulSign (k := k) q s.1 t.1 *
        resInv b I (q + 1) (extInv b I (q + 1) z) s) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      rw [koszulSign_eq_zero_of_valid_to_invalid s t, zero_mul]
  rw [h1, h2, add_zero]

private lemma resInv_cube_d_extInv {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (z : InvalidKoszulSubset b I (q + 1) → k) :
    resInv b I q (multidegKoszulD b ⊥ q (extInv b I (q + 1) z)) =
      invalidKoszulD b I q z := by
  classical
  funext t
  dsimp only [resInv, invalidKoszulD, LinearMap.coe_mk, AddHom.coe_mk]
  rw [cube_d_split b I q]
  have h1 : (∑ s : ValidKoszulSubset b I (q + 1),
      koszulSign (k := k) q s.1 t.1 *
        resVal b I (q + 1) (extInv b I (q + 1) z) s) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      dsimp only [resVal, extInv]
      rw [dite_eq_right s.2.2, mul_zero]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [resInv, extInv]
  rw [dite_eq_left s.2.2]

private lemma resVal_cube_d_extVal {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (c : ValidKoszulSubset b I (q + 1) → k) :
    resVal b I q (multidegKoszulD b ⊥ q (extVal b I (q + 1) c)) =
      multidegKoszulD b I q c := by
  classical
  funext t
  dsimp only [resVal]
  rw [cube_d_split b I q]
  have h2 : (∑ s : InvalidKoszulSubset b I (q + 1),
      koszulSign (k := k) q s.1 t.1 *
        resInv b I (q + 1) (extVal b I (q + 1) c) s) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      dsimp only [resInv, extVal]
      rw [dite_eq_right (not_not_intro s.2.2), mul_zero]
  rw [h2, add_zero, multidegKoszulD_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [resVal, extVal]
  rw [dite_eq_left s.2.2]

private noncomputable def connectingD {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (m : ℕ) :
    (ValidKoszulSubset b I (m + 1) → k) →ₗ[k] (InvalidKoszulSubset b I m → k) where
  toFun c := resInv b I m (multidegKoszulD b ⊥ m (extVal b I (m + 1) c))
  map_add' c₁ c₂ := by
    classical
    funext t
    have hext : extVal b I (m + 1) (c₁ + c₂) =
        extVal b I (m + 1) c₁ + extVal b I (m + 1) c₂ := by
      funext s
      by_cases hs : b - indicatorFinsupp s.1.val ∈ MvPolynomial.monomialUpperSet I
      · simp [extVal_of_mem _ _ hs]
      · simp [extVal_of_notMem _ _ hs]
    dsimp only [resInv]
    rw [hext, map_add]; rfl
  map_smul' r c := by
    classical
    funext t
    have hext : extVal b I (m + 1) (r • c) = r • extVal b I (m + 1) c := by
      funext s
      by_cases hs : b - indicatorFinsupp s.1.val ∈ MvPolynomial.monomialUpperSet I
      · simp [extVal_of_mem _ _ hs]
      · simp [extVal_of_notMem _ _ hs]
    dsimp only [resInv]
    rw [hext, map_smul]; rfl

private lemma cube_exact_of_nonempty {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    {W : Finset V} (hW_ne : W.Nonempty) (q : ℕ)
    (f : ValidKoszulSubset (indicatorFinsupp W) (⊥ : Ideal (MvPolynomial V k)) (q + 1) → k)
    (hf : multidegKoszulD (indicatorFinsupp W) ⊥ q f = 0) :
    ∃ g : ValidKoszulSubset (indicatorFinsupp W) (⊥ : Ideal (MvPolynomial V k)) (q + 2) → k,
      multidegKoszulD (indicatorFinsupp W) ⊥ (q + 1) g = f := by
  classical
  let b := indicatorFinsupp W
  have : Subsingleton ((multidegKoszulStrand b ⊥).homology (q + 1)) :=
    multidegKoszulStrand_bot_homology_subsingleton (k := k) hW_ne (q + 1)
  have heq0 : (chainHomologySuccEquiv (multidegKoszulStrand b ⊥) q).symm
      (Submodule.Quotient.mk ⟨f, by
        rw [multidegKoszulStrand_d]; exact LinearMap.mem_ker.mpr hf⟩) = 0 :=
    Subsingleton.elim _ _
  have hq0 := congrArg (chainHomologySuccEquiv (multidegKoszulStrand b ⊥) q) heq0
  rw [LinearEquiv.apply_symm_apply, map_zero, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype, multidegKoszulStrand_d] at hq0
  exact hq0

private lemma connectingD_mem_ker {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (c : LinearMap.ker (multidegKoszulD b I (q + 1))) :
    connectingD b I (q + 1) c.1 ∈ LinearMap.ker (invalidKoszulD b I q) := by
  classical
  have hc_ker : multidegKoszulD b I (q + 1) c.1 = 0 := LinearMap.mem_ker.mp c.2
  have hd_eq : multidegKoszulD b ⊥ (q + 1) (extVal b I (q + 2) c.1) =
      extInv b I (q + 1) (connectingD b I (q + 1) c.1) := by
    funext t
    by_cases ht : b - indicatorFinsupp t.1.val ∈ MvPolynomial.monomialUpperSet I
    · rw [extInv_of_mem _ _ ht]; rfl
    · rw [extInv_of_notMem _ _ ht]
      have h0 := congrFun (resVal_cube_d_extVal b I (q + 1) c.1) ⟨t.1, ⟨t.2.1, ht⟩⟩
      rw [hc_ker] at h0
      exact h0
  rw [LinearMap.mem_ker]
  have hdd := congrFun (LinearMap.ext_iff.mp (multidegKoszulD_comp b ⊥ q)
    (extVal b I (q + 2) c.1))
  rw [← resInv_cube_d_extInv b I q (connectingD b I (q + 1) c.1)]
  funext t
  have h0 := hdd ⟨t.1, ⟨t.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply] at h0
  rw [hd_eq] at h0
  exact h0

private lemma connectingD_mem_range_iff {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    {W : Finset V} (hW_ne : W.Nonempty) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (c : ValidKoszulSubset (indicatorFinsupp W) I (q + 1) → k)
    (hc_ker : multidegKoszulD (indicatorFinsupp W) I q c = 0) :
    connectingD (indicatorFinsupp W) I q c ∈
        LinearMap.range (invalidKoszulD (indicatorFinsupp W) I q) ↔
      c ∈ LinearMap.range (multidegKoszulD (indicatorFinsupp W) I (q + 1)) := by
  classical
  let b := indicatorFinsupp W
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨h, hh⟩
    have hd_zero : multidegKoszulD b ⊥ q
        (extVal b I (q + 1) c - extInv b I (q + 1) h) = 0 := by
      rw [map_sub]
      funext t
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      by_cases ht : b - indicatorFinsupp t.1.val ∈ MvPolynomial.monomialUpperSet I
      · have h1 := congrFun hh ⟨t.1, ⟨t.2.1, ht⟩⟩
        have h2 := congrFun (resInv_cube_d_extInv b I q h) ⟨t.1, ⟨t.2.1, ht⟩⟩
        dsimp only [connectingD, LinearMap.coe_mk, AddHom.coe_mk, resInv] at h1
        dsimp only [resInv] at h2
        have ht_eq : (⟨t.1, ⟨t.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩ :
            ValidKoszulSubset b ⊥ q) = t := Subtype.ext (Subtype.ext rfl)
        rw [← ht_eq]
        exact h1.symm.trans h2.symm
      · have h1 := congrFun (resVal_cube_d_extVal b I q c) ⟨t.1, ⟨t.2.1, ht⟩⟩
        have h2 := resVal_cube_d_extInv b I q h ⟨t.1, ⟨t.2.1, ht⟩⟩
        rw [hc_ker] at h1
        exact h1.trans h2.symm
    obtain ⟨g, hg⟩ := cube_exact_of_nonempty hW_ne q
      (extVal b I (q + 1) c - extInv b I (q + 1) h) hd_zero
    refine ⟨resVal b I (q + 2) g, ?_⟩
    funext s
    have hg_s := congrFun hg ⟨s.1, ⟨s.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩
    simp only [Pi.sub_apply, extVal, extInv] at hg_s
    rw [dite_eq_left s.2.2, dite_eq_right s.2.2, sub_zero] at hg_s
    rw [← hg_s, cube_d_split b I (q + 1)]
    have h2 : (∑ u : InvalidKoszulSubset b I (q + 2),
        koszulSign (k := k) (q + 1) u.1 s.1 * resInv b I (q + 2) g u) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        rw [koszulSign_eq_zero_of_valid_to_invalid u s, zero_mul]
    rw [h2, add_zero]
    rfl
  · rintro ⟨g, rfl⟩
    let z_err : InvalidKoszulSubset b I (q + 1) → k := fun s ↦
      multidegKoszulD b ⊥ (q + 1) (extVal b I (q + 2) g)
        ⟨s.1, ⟨s.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩
    have hdecomp : multidegKoszulD b ⊥ (q + 1) (extVal b I (q + 2) g) =
        extVal b I (q + 1) (multidegKoszulD b I (q + 1) g) + extInv b I (q + 1) z_err := by
      funext s
      simp only [Pi.add_apply]
      by_cases hs : b - indicatorFinsupp s.1.val ∈ MvPolynomial.monomialUpperSet I
      · dsimp only [extVal, extInv]
        rw [dite_eq_right (not_not_intro hs), dite_eq_left hs, zero_add]
      · dsimp only [extVal, extInv]
        rw [dite_eq_left hs, dite_eq_right hs, add_zero]
        exact congrFun (resVal_cube_d_extVal b I (q + 1) g) ⟨s.1, ⟨s.2.1, hs⟩⟩
    refine ⟨-z_err, ?_⟩
    rw [map_neg]
    funext t
    have hdd := congrFun (LinearMap.ext_iff.mp (multidegKoszulD_comp b ⊥ q)
      (extVal b I (q + 2) g)) ⟨t.1, ⟨t.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply] at hdd
    rw [hdecomp, map_add] at hdd
    simp only [Pi.add_apply] at hdd
    have h1 : resInv b I q (multidegKoszulD b ⊥ q
        (extVal b I (q + 1) (multidegKoszulD b I (q + 1) g))) t =
        connectingD b I q (multidegKoszulD b I (q + 1) g) t := rfl
    have h2 := congrFun (resInv_cube_d_extInv b I q z_err) t
    dsimp only [resInv] at h1 h2
    rw [h1, h2] at hdd
    simp only [Pi.neg_apply]
    linear_combination -hdd

private lemma connectingD_surj_aux {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (z : InvalidKoszulSubset b I q → k)
    (f : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) (q + 1) → k)
    (hf : multidegKoszulD b ⊥ q f = extInv b I q z) :
    resVal b I (q + 1) f ∈ LinearMap.ker (multidegKoszulD b I q) ∧
      connectingD b I q (resVal b I (q + 1) f) - z ∈ LinearMap.range (invalidKoszulD b I q) := by
  classical
  refine ⟨?_, ⟨-resInv b I (q + 1) f, ?_⟩⟩
  · rw [LinearMap.mem_ker]
    funext t
    have hf_t := congrFun hf ⟨t.1, ⟨t.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩
    rw [cube_d_split b I q] at hf_t
    have h2 : (∑ s : InvalidKoszulSubset b I (q + 1),
        koszulSign (k := k) q s.1 t.1 * resInv b I (q + 1) f s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        rw [koszulSign_eq_zero_of_valid_to_invalid s t, zero_mul]
    dsimp only [extInv] at hf_t
    rw [h2, add_zero, dite_eq_right t.2.2] at hf_t
    exact hf_t
  · funext t
    have hf_t := congrFun hf ⟨t.1, ⟨t.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩
    dsimp only [extInv] at hf_t
    rw [cube_d_split b I q, dite_eq_left t.2.2] at hf_t
    change ∑ s : InvalidKoszulSubset b I (q + 1),
        koszulSign (k := k) q s.1 t.1 * -resInv b I (q + 1) f s =
      multidegKoszulD b ⊥ q (extVal b I (q + 1) (resVal b I (q + 1) f))
        ⟨t.1, ⟨t.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩ - z t
    rw [cube_d_split b I q]
    have hdiff_eq : (∑ s : ValidKoszulSubset b I (q + 1),
        koszulSign (k := k) q s.1 t.1 *
          resVal b I (q + 1) (extVal b I (q + 1) (resVal b I (q + 1) f)) s) =
        ∑ s : ValidKoszulSubset b I (q + 1),
          koszulSign (k := k) q s.1 t.1 * resVal b I (q + 1) f s := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [resVal, extVal]
      rw [dite_eq_left s.2.2]
    have hzero_eq : (∑ s : InvalidKoszulSubset b I (q + 1),
        koszulSign (k := k) q s.1 t.1 *
          resInv b I (q + 1) (extVal b I (q + 1) (resVal b I (q + 1) f)) s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        dsimp only [resInv, extVal]
        rw [dite_eq_right (not_not_intro s.2.2), mul_zero]
    have hneg : (∑ s : InvalidKoszulSubset b I (q + 1),
        koszulSign (k := k) q s.1 t.1 * -resInv b I (q + 1) f s) =
        -(∑ s : InvalidKoszulSubset b I (q + 1),
          koszulSign (k := k) q s.1 t.1 * resInv b I (q + 1) f s) := by
      simp [mul_neg, Finset.sum_neg_distrib]
    rw [hdiff_eq, hzero_eq, add_zero, hneg]
    linear_combination -hf_t

/-- When `W.Nonempty`, the exact Boolean cube `0 → Invalid_• → Cube_• → Valid_• → 0` yields a
`k`-linear isomorphism `(Valid_•).homology (m + 1) ≃ₗ[k] (Invalid_•).homology m`. -/
noncomputable def validHomologySuccEquivInvalidHomology
    {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    {W : Finset V} (hW_ne : W.Nonempty) (I : Ideal (MvPolynomial V k)) (m : ℕ) :
    (multidegKoszulStrand (indicatorFinsupp W) I).homology (m + 1) ≃ₗ[k]
      (invalidKoszulStrand (indicatorFinsupp W) I).homology m := by
  classical
  let b := indicatorFinsupp W
  cases m with
  | zero =>
      let toQuot0 : LinearMap.ker (multidegKoszulD b I 0) →ₗ[k]
          ((InvalidKoszulSubset b I 0 → k) ⧸ LinearMap.range (invalidKoszulD b I 0)) :=
        (Submodule.mkQ _).comp ((connectingD b I 0).domRestrict _)
      have hker0 : LinearMap.ker toQuot0 =
          (LinearMap.range (multidegKoszulD b I 1)).comap
            (LinearMap.ker (multidegKoszulD b I 0)).subtype := by
        ext ⟨c, hc⟩
        simp only [toQuot0, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.domRestrict_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.coe_subtype]
        exact connectingD_mem_range_iff hW_ne I 0 c (LinearMap.mem_ker.mp hc)
      have hsurj0 : Function.Surjective toQuot0 := by
        intro q_elt
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q_elt
        have : Subsingleton ((multidegKoszulStrand b ⊥).homology 0) :=
          multidegKoszulStrand_bot_homology_subsingleton (k := k) hW_ne 0
        have heq0 : (chainHomologyZeroEquiv (multidegKoszulStrand b ⊥)).symm
            (Submodule.Quotient.mk (extInv b I 0 z)) = 0 := Subsingleton.elim _ _
        have hq0 := congrArg (chainHomologyZeroEquiv (multidegKoszulStrand b ⊥)) heq0
        rw [LinearEquiv.apply_symm_apply, map_zero] at hq0
        obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq0
        rw [multidegKoszulStrand_d] at hf
        obtain ⟨hc_ker, hdiff⟩ := connectingD_surj_aux b I 0 z f hf
        exact ⟨⟨resVal b I 1 f, hc_ker⟩, (Submodule.Quotient.eq _).mpr hdiff⟩
      let e0 := (Submodule.quotEquivOfEq _ _ hker0).symm.trans
        (toQuot0.quotKerEquivOfSurjective hsurj0)
      have hV0 := chainHomologySuccEquiv (multidegKoszulStrand b I) 0
      rw [multidegKoszulStrand_d, multidegKoszulStrand_d] at hV0
      have hI0 := chainHomologyZeroEquiv (invalidKoszulStrand b I)
      rw [invalidKoszulStrand_d] at hI0
      exact hV0.trans (e0.trans hI0.symm)
  | succ p =>
      let toQuotSucc : LinearMap.ker (multidegKoszulD b I (p + 1)) →ₗ[k]
          (LinearMap.ker (invalidKoszulD b I p) ⧸
            (LinearMap.range (invalidKoszulD b I (p + 1))).comap
              (LinearMap.ker (invalidKoszulD b I p)).subtype) :=
        (Submodule.mkQ _).comp
          (((connectingD b I (p + 1)).domRestrict _).codRestrict _ (connectingD_mem_ker b I p))
      have hkerSucc : LinearMap.ker toQuotSucc =
          (LinearMap.range (multidegKoszulD b I (p + 2))).comap
            (LinearMap.ker (multidegKoszulD b I (p + 1))).subtype := by
        ext ⟨c, hc⟩
        simp only [toQuotSucc, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
        exact connectingD_mem_range_iff hW_ne I (p + 1) c (LinearMap.mem_ker.mp hc)
      have hsurjSucc : Function.Surjective toQuotSucc := by
        intro q_elt
        obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q_elt
        have hex_f : ∃ f : ValidKoszulSubset b (⊥ : Ideal (MvPolynomial V k)) (p + 2) → k,
            multidegKoszulD b ⊥ (p + 1) f = extInv b I (p + 1) z := by
          refine cube_exact_of_nonempty hW_ne p (extInv b I (p + 1) z) ?_
          rw [LinearMap.mem_ker] at hz
          funext t
          by_cases ht : b - indicatorFinsupp t.1.val ∈ MvPolynomial.monomialUpperSet I
          · have ht_eq : (⟨t.1, ⟨t.2.1, by simp [MvPolynomial.monomialUpperSet_bot]⟩⟩ :
                ValidKoszulSubset b ⊥ p) = t := Subtype.ext (Subtype.ext rfl)
            rw [← ht_eq]
            exact (congrFun (resInv_cube_d_extInv b I p z) ⟨t.1, ⟨t.2.1, ht⟩⟩).trans
              (congrFun hz ⟨t.1, ⟨t.2.1, ht⟩⟩)
          · exact resVal_cube_d_extInv b I p z ⟨t.1, ⟨t.2.1, ht⟩⟩
        obtain ⟨f, hf⟩ := hex_f
        obtain ⟨hc_ker, hdiff⟩ := connectingD_surj_aux b I (p + 1) z f hf
        exact ⟨⟨resVal b I (p + 2) f, hc_ker⟩, (Submodule.Quotient.eq _).mpr hdiff⟩
      let eSucc := (Submodule.quotEquivOfEq _ _ hkerSucc).symm.trans
        (toQuotSucc.quotKerEquivOfSurjective hsurjSucc)
      have hVp := chainHomologySuccEquiv (multidegKoszulStrand b I) (p + 1)
      rw [multidegKoszulStrand_d, multidegKoszulStrand_d] at hVp
      have hIp := chainHomologySuccEquiv (invalidKoszulStrand b I) p
      rw [invalidKoszulStrand_d, invalidKoszulStrand_d] at hIp
      exact hVp.trans (eSucc.trans hIp.symm)

end BooleanCubeDuality

end Papers.arxiv_2607_04231

end
