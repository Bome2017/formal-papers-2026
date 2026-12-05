module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Math Dicker, "Adolf Hurwitz and the
   Fundamental Theorem of Galois Theorie: The Königsberg Lectures of 1890-1891",
   arXiv:2604.16122 (v1), https://arxiv.org/abs/2604.16122v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2604_16122.Correspondence
public import Papers.arxiv_2604_16122.PrimitiveInvariant
import PaperLib.FieldTheory.Galois.HurwitzResolvent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational

/-!
# Concrete Degree-4 Quartic Specialization and Biquadratic Witness

Formalization of Hurwitz's concrete degree-4 quartic specialization over `ℚ` (`artikel1.tex:89-123`)
and non-vacuity verification on the biquadratic field `ℚ(√2, √3)` with proper intermediate
subfield `ℚ(√2)`, under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2604_16122.quartic_hurwitz_galois_theorem`: concrete degree-4 quartic main
  theorem over `ℚ` given a factored separable quartic polynomial and its splitting field `L`.
- `Papers.arxiv_2604_16122.quartic_hurwitz_galois_theorem_of_distinct_roots`: literal
  distinct-roots form matching `artikel1.tex:90-91`, deriving separability and complete linear
  factorization automatically from four distinct roots of a degree-4 polynomial `f ∈ ℚ[X]`.
- `Papers.arxiv_2604_16122.nonVacuity_quartic_biquadratic_galois`: concrete Galois-theoretic
  verification on `L = ℚ(√2, √3)` and `R = ℚ(√2)` via
  `quartic_hurwitz_galois_theorem_of_distinct_roots`.

## Source correspondence

- `artikel1.tex:89-123` (Concrete degree-4 quartic setting over `ℚ`)
- `artikel1.tex:273-297, 473-477` (Properties I–IV, Galois group isomorphism, and correspondence)
-/

namespace Papers.arxiv_2604_16122

public section

open scoped BigOperators

section QuarticSpecializationAndWitness

private noncomputable def algEquivSubfieldMulEquiv {L : Type*} [Field L] [Algebra ℚ L]
    (R : IntermediateField ℚ L) : (L ≃ₐ[↥R.toSubfield] L) ≃* (L ≃ₐ[↥R] L) where
  toFun τ :=
    { τ.toRingEquiv with
      commutes' := fun r ↦ τ.commutes r }
  invFun τ :=
    { τ.toRingEquiv with
      commutes' := fun r ↦ τ.commutes r }
  left_inv τ := by ext; rfl
  right_inv τ := by ext; rfl
  map_mul' _ _ := by ext; rfl

private noncomputable def algEquivRatBotMulEquiv {L : Type*} [Field L]
    [Algebra ℚ L] : (L ≃ₐ[↥(⊥ : Subfield L)] L) ≃* (L ≃ₐ[ℚ] L) where
  toFun τ :=
    { τ.toRingEquiv with
      commutes' := fun q ↦ by
        have hmem : algebraMap ℚ L q ∈ (⊥ : Subfield L) := by
          rw [eq_ratCast (algebraMap ℚ L) q]
          exact SubfieldClass.ratCast_mem (⊥ : Subfield L) q
        exact τ.commutes ⟨algebraMap ℚ L q, hmem⟩ }
  invFun τ :=
    { τ.toRingEquiv with
      commutes' := fun r ↦ by
        have hr : r.1 ∈ RingHom.fieldRange (algebraMap ℚ L) :=
          bot_le (a := RingHom.fieldRange (algebraMap ℚ L)) r.2
        obtain ⟨q, hq⟩ := hr
        change τ r.1 = r.1
        rw [← hq]
        exact τ.commutes q }
  left_inv τ := by ext; rfl
  right_inv τ := by ext; rfl
  map_mul' _ _ := by ext; rfl

private noncomputable def intermediateFieldBotOrderIso {L : Type*} [Field L]
    [Algebra ℚ L] : IntermediateField ℚ L ≃o IntermediateField ↥(⊥ : Subfield L) L where
  toFun E :=
    { E.toSubfield with
      algebraMap_mem' := fun r ↦ by
        have hr : r.1 ∈ RingHom.fieldRange (algebraMap ℚ L) :=
          bot_le (a := RingHom.fieldRange (algebraMap ℚ L)) r.2
        obtain ⟨q, hq⟩ := hr
        change r.1 ∈ E
        rw [← hq]
        exact E.algebraMap_mem q }
  invFun E :=
    { E.toSubfield with
      algebraMap_mem' := fun q ↦ by
        have hmem : algebraMap ℚ L q ∈ (⊥ : Subfield L) := by
          rw [eq_ratCast (algebraMap ℚ L) q]
          exact SubfieldClass.ratCast_mem (⊥ : Subfield L) q
        exact E.algebraMap_mem ⟨algebraMap ℚ L q, hmem⟩ }
  left_inv E := by ext; rfl
  right_inv E := by ext; rfl
  map_rel_iff' {E₁ E₂} := Iff.rfl

private lemma adjoin_range_eq_top_of_isSplittingField_quartic {L : Type*} [Field L]
    [Algebra ℚ L] (f : Polynomial ℚ) (hf_deg : f.natDegree = 4)
    (hsf : Polynomial.IsSplittingField ℚ L f) {x : Fin 4 → L}
    (hx_prod : f.map (algebraMap ℚ L) =
      Polynomial.C (algebraMap ℚ L f.leadingCoeff) *
        ∏ i : Fin 4, (Polynomial.X - Polynomial.C (x i))) :
    IntermediateField.adjoin ℚ (Set.range x) = ⊤ := by
  have hf_ne : f ≠ 0 := by
    intro h0
    simp [h0] at hf_deg
  have hlc_ne : algebraMap ℚ L f.leadingCoeff ≠ 0 :=
    (map_ne_zero (algebraMap ℚ L)).mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
  have hroot : f.rootSet L = Set.range x := by
    ext z
    rw [Polynomial.mem_rootSet_of_ne hf_ne, Polynomial.aeval_def, ← Polynomial.eval_map,
      hx_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, mul_eq_zero,
      or_iff_right hlc_ne, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  exact Polynomial.adjoin_range_eq_top_of_isSplittingField_distinct f hsf hroot

private lemma adjoin_bot_eq_top_of_adjoin_rat_eq_top {n : ℕ} {L : Type*} [Field L]
    [Algebra ℚ L] {x : Fin n → L} (hadj : IntermediateField.adjoin ℚ (Set.range x) = ⊤) :
    IntermediateField.adjoin ↥(⊥ : Subfield L) (Set.range x) = ⊤ := by
  let M : IntermediateField ℚ L :=
    { (IntermediateField.adjoin ↥(⊥ : Subfield L) (Set.range x)).toSubfield with
      algebraMap_mem' := fun q ↦ by
        have hmem : algebraMap ℚ L q ∈ (⊥ : Subfield L) := by
          rw [eq_ratCast (algebraMap ℚ L) q]
          exact SubfieldClass.ratCast_mem (⊥ : Subfield L) q
        exact IntermediateField.algebraMap_mem _
          (⟨algebraMap ℚ L q, hmem⟩ : ↥(⊥ : Subfield L)) }
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ M :=
    IntermediateField.adjoin_le_iff.mpr fun z hz ↦
      IntermediateField.subset_adjoin ↥(⊥ : Subfield L) (Set.range x) hz
  rw [eq_top_iff]
  intro z _
  exact hle (by rw [hadj]; trivial)

private lemma quartic_splitting_bridge_alg {L : Type*} [Field L] [CharZero L] [inst : Algebra ℚ L]
    (f : Polynomial ℚ) (hf_deg : f.natDegree = 4) (hf_sep : f.Separable) {x : Fin 4 → L}
    (hx_prod : f.map (algebraMap ℚ L) =
      Polynomial.C (algebraMap ℚ L f.leadingCoeff) *
        ∏ i : Fin 4, (Polynomial.X - Polynomial.C (x i))) :
    Function.Injective x ∧
      (∀ (R : Subfield L) (k : ℕ),
        MvPolynomial.eval x (MvPolynomial.esymm (Fin 4) L k) ∈ R) := by
  have heq : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [heq] at hx_prod
  obtain ⟨hx_inj, hesymm, _⟩ := quartic_splitting_bridge f hf_deg hf_sep hx_prod
  exact ⟨hx_inj, hesymm⟩

/-- Concrete degree-4 quartic main theorem (`artikel1.tex:89-123, 273-297, 473-477`):
given any separable quartic `f ∈ ℚ[X]` with splitting field `L` and roots `x : Fin 4 → L`, there
exist natural weights `a : Fin 4 → ℕ` yielding `24` distinct values `V_σ` such that every
intermediate subfield `R : IntermediateField ℚ L` satisfies Hurwitz's Properties I–IV,
`G(R) ≃* (L ≃ₐ[↥R] L)`, and `L^{G(R)} = R`, and `IntermediateField ℚ L` is order-reversingly
isomorphic to `Subgroup (L ≃ₐ[ℚ] L)`. -/
theorem quartic_hurwitz_galois_theorem {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
    (f : Polynomial ℚ) (hf_deg : f.natDegree = 4) (hf_sep : f.Separable)
    (hsf : Polynomial.IsSplittingField ℚ L f) (x : Fin 4 → L)
    (hx_prod : f.map (algebraMap ℚ L) =
      Polynomial.C (algebraMap ℚ L f.leadingCoeff) *
        ∏ i : Fin 4, (Polynomial.X - Polynomial.C (x i))) :
    ∃ (n : Fin 4 → ℕ)
      (ha_inj : Function.Injective (fun σ : Equiv.Perm (Fin 4) ↦
        hurwitzLinearForm x (fun k ↦ (n k : ℤ)) σ)),
      Nat.card (Set.range (fun σ : Equiv.Perm (Fin 4) ↦
        hurwitzLinearForm x (fun k ↦ (n k : ℤ)) σ)) = 24 ∧
      (∀ R : IntermediateField ℚ L,
        ∃ (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin 4) L k) ∈ R.toSubfield)
          (hadj : IntermediateField.adjoin ↥R.toSubfield (Set.range x) = ⊤),
          (∀ P Q : MvPolynomial (Fin 4) ↥R.toSubfield,
            MvPolynomial.eval x (MvPolynomial.map R.toSubfield.subtype Q) ≠ 0 →
            ((∀ σ ∈ hurwitzSubgroup x R.toSubfield hx_symm (fun k ↦ (n k : ℤ)) ha_inj,
              AdmitsSubst R.toSubfield x P Q σ) ↔ evalRatExpr R.toSubfield P Q x ∈ R)) ∧
          (∀ s : Equiv.Perm (Fin 4),
            s ∈ hurwitzSubgroup x R.toSubfield hx_symm (fun k ↦ (n k : ℤ)) ha_inj ↔
              ∀ P Q : MvPolynomial (Fin 4) ↥R.toSubfield,
                MvPolynomial.eval x (MvPolynomial.map R.toSubfield.subtype Q) ≠ 0 →
                evalRatExpr R.toSubfield P Q x ∈ R → AdmitsSubst R.toSubfield x P Q s) ∧
          (∃ e : hurwitzSubgroup x R.toSubfield hx_symm (fun k ↦ (n k : ℤ)) ha_inj ≃*
              (L ≃ₐ[↥R] L),
            ∀ σ k, e σ (x k) = x (σ.1 k)) ∧
          hurwitzFixedSubfield x R.toSubfield hx_symm (fun k ↦ (n k : ℤ)) ha_inj hadj =
            R.toSubfield) ∧
      ∃ e : IntermediateField ℚ L ≃o (Subgroup (L ≃ₐ[ℚ] L))ᵒᵈ,
        (∀ E, (e E).ofDual = E.fixingSubgroup) ∧
        ∀ U, e.symm (OrderDual.toDual U) = IntermediateField.fixedField U := by
  obtain ⟨hx_inj, hesymm⟩ := quartic_splitting_bridge_alg f hf_deg hf_sep hx_prod
  obtain ⟨n, ha_inj, hcard⟩ := exists_nat_injective_hurwitzLinearForm_four hx_inj
  let a : Fin 4 → ℤ := fun k ↦ (n k : ℤ)
  have hadj_rat : IntermediateField.adjoin ℚ (Set.range x) = ⊤ :=
    adjoin_range_eq_top_of_isSplittingField_quartic f hf_deg hsf hx_prod
  have hadj_bot : IntermediateField.adjoin ↥(⊥ : Subfield L) (Set.range x) = ⊤ :=
    adjoin_bot_eq_top_of_adjoin_rat_eq_top hadj_rat
  have hesymm_bot :
      ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin 4) L k) ∈ (⊥ : Subfield L) :=
    hesymm (⊥ : Subfield L)
  refine ⟨n, ha_inj, hcard, ?_, ?_⟩
  · intro R
    have hbot_le : (⊥ : Subfield L) ≤ R.toSubfield := bot_le
    have hx_symm_R : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin 4) L k) ∈ R.toSubfield :=
      hesymm R.toSubfield
    have hadj_R : IntermediateField.adjoin ↥R.toSubfield (Set.range x) = ⊤ :=
      adjoin_range_eq_top_of_le hbot_le hadj_bot
    refine ⟨hx_symm_R, hadj_R, ?_, ?_, ?_, ?_⟩
    · intro P Q hQ
      exact hurwitz_evalRatExpr_mem_iff x R.toSubfield hx_symm_R a ha_inj P Q hQ
    · intro s
      exact hurwitz_property_IV x R.toSubfield hx_symm_R a ha_inj s
    · refine ⟨(hurwitzSubgroupEquivGal x R.toSubfield hx_symm_R a ha_inj hadj_R).trans
          (algEquivSubfieldMulEquiv R), fun σ k ↦ ?_⟩
      change (hurwitzSubgroupEquivGal x R.toSubfield hx_symm_R a ha_inj hadj_R σ) (x k) =
        x (σ.1 k)
      rw [hurwitzSubgroupEquivGal_apply, hurwitzPermToAlgEquiv_apply_root]
    · exact hurwitz_fixedField_eq x R.toSubfield hx_symm_R a ha_inj hadj_R
  · let e₀ := hurwitz_galois_correspondence x (⊥ : Subfield L) hesymm_bot a ha_inj hadj_bot
    let e_sub := subgroupOrderIsoOfMulEquiv (algEquivRatBotMulEquiv (L := L))
    let e : IntermediateField ℚ L ≃o (Subgroup (L ≃ₐ[ℚ] L))ᵒᵈ :=
      (intermediateFieldBotOrderIso (L := L)).trans (e₀.trans e_sub.dual)
    refine ⟨e, fun E ↦ ?_, fun U ↦ ?_⟩
    · have hof := hurwitz_galois_correspondence_apply_ofDual x (⊥ : Subfield L)
        hesymm_bot a ha_inj hadj_bot (intermediateFieldBotOrderIso E)
      have heE : (e E).ofDual =
          ((e₀ (intermediateFieldBotOrderIso E)).ofDual).map
            (algEquivRatBotMulEquiv (L := L)).toMonoidHom := by
        simp [e, e_sub]
      ext τ
      rw [heE, hof, Subgroup.mem_map, IntermediateField.mem_fixingSubgroup_iff]
      constructor
      · rintro ⟨τ₀, hτ₀, rfl⟩ y hy
        rw [IntermediateField.mem_fixingSubgroup_iff] at hτ₀
        exact hτ₀ y hy
      · intro hτ
        refine ⟨(algEquivRatBotMulEquiv (L := L)).symm τ, ?_, ?_⟩
        · rw [IntermediateField.mem_fixingSubgroup_iff]
          intro y hy
          exact hτ y hy
        · exact (algEquivRatBotMulEquiv (L := L)).apply_symm_apply τ
    · have hsymm := hurwitz_galois_correspondence_symm_apply x (⊥ : Subfield L)
        hesymm_bot a ha_inj hadj_bot (U.comap (algEquivRatBotMulEquiv (L := L)).toMonoidHom)
      have heU : e.symm (OrderDual.toDual U) =
          (intermediateFieldBotOrderIso (L := L)).symm
            (e₀.symm (OrderDual.toDual
              (U.comap (algEquivRatBotMulEquiv (L := L)).toMonoidHom))) := by
        simp [e, e_sub, subgroupOrderIsoOfMulEquiv_symm_apply]
      ext y
      rw [heU]
      change y ∈ e₀.symm (OrderDual.toDual
          (U.comap (algEquivRatBotMulEquiv (L := L)).toMonoidHom)) ↔
        y ∈ IntermediateField.fixedField U
      rw [hsymm, IntermediateField.mem_fixedField_iff, IntermediateField.mem_fixedField_iff]
      constructor
      · intro hy τ hτ
        exact hy ((algEquivRatBotMulEquiv (L := L)).symm τ) hτ
      · intro hy τ₀ hτ₀
        exact hy (algEquivRatBotMulEquiv τ₀) hτ₀

/-- Literal distinct-roots degree-4 quartic main theorem (`artikel1.tex:90-91, 273-297, 473-477`):
given any degree-4 polynomial `f ∈ ℚ[X]` with four pairwise distinct roots `x : Fin 4 → L` in its
splitting field `L`, both `f.Separable` and the complete linear factorization of `f` over `L`
follow automatically, yielding Hurwitz's Properties I–IV, `G(R) ≃* (L ≃ₐ[↥R] L)`, `L^{G(R)} = R`
for every intermediate field `R`, and the order-reversing Galois correspondence for `L / ℚ`. -/
theorem quartic_hurwitz_galois_theorem_of_distinct_roots {L : Type*} [Field L] [CharZero L]
    [Algebra ℚ L] (f : Polynomial ℚ) (hf_deg : f.natDegree = 4)
    (hsf : Polynomial.IsSplittingField ℚ L f) (x : Fin 4 → L)
    (hx_inj : Function.Injective x) (hx_root : ∀ i, Polynomial.aeval (x i) f = 0) :
    ∃ (n : Fin 4 → ℕ)
      (ha_inj : Function.Injective (fun σ : Equiv.Perm (Fin 4) ↦
        hurwitzLinearForm x (fun k ↦ (n k : ℤ)) σ)),
      Nat.card (Set.range (fun σ : Equiv.Perm (Fin 4) ↦
        hurwitzLinearForm x (fun k ↦ (n k : ℤ)) σ)) = 24 ∧
      (∀ R : IntermediateField ℚ L,
        ∃ (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin 4) L k) ∈ R.toSubfield)
          (hadj : IntermediateField.adjoin ↥R.toSubfield (Set.range x) = ⊤),
          (∀ P Q : MvPolynomial (Fin 4) ↥R.toSubfield,
            MvPolynomial.eval x (MvPolynomial.map R.toSubfield.subtype Q) ≠ 0 →
            ((∀ σ ∈ hurwitzSubgroup x R.toSubfield hx_symm (fun k ↦ (n k : ℤ)) ha_inj,
              AdmitsSubst R.toSubfield x P Q σ) ↔ evalRatExpr R.toSubfield P Q x ∈ R)) ∧
          (∀ s : Equiv.Perm (Fin 4),
            s ∈ hurwitzSubgroup x R.toSubfield hx_symm (fun k ↦ (n k : ℤ)) ha_inj ↔
              ∀ P Q : MvPolynomial (Fin 4) ↥R.toSubfield,
                MvPolynomial.eval x (MvPolynomial.map R.toSubfield.subtype Q) ≠ 0 →
                evalRatExpr R.toSubfield P Q x ∈ R → AdmitsSubst R.toSubfield x P Q s) ∧
          (∃ e : hurwitzSubgroup x R.toSubfield hx_symm (fun k ↦ (n k : ℤ)) ha_inj ≃*
              (L ≃ₐ[↥R] L),
            ∀ σ k, e σ (x k) = x (σ.1 k)) ∧
          hurwitzFixedSubfield x R.toSubfield hx_symm (fun k ↦ (n k : ℤ)) ha_inj hadj =
            R.toSubfield) ∧
      ∃ e : IntermediateField ℚ L ≃o (Subgroup (L ≃ₐ[ℚ] L))ᵒᵈ,
        (∀ E, (e E).ofDual = E.fixingSubgroup) ∧
        ∀ U, e.symm (OrderDual.toDual U) = IntermediateField.fixedField U := by
  have hf_ne : f ≠ 0 := by
    intro h0
    simp [h0] at hf_deg
  have hf_sep : f.Separable :=
    Polynomial.separable_of_distinct_roots_natDegree_eq f hf_ne hf_deg hx_inj hx_root
  have hx_prod : f.map (algebraMap ℚ L) =
      Polynomial.C (algebraMap ℚ L f.leadingCoeff) *
        ∏ i : Fin 4, (Polynomial.X - Polynomial.C (x i)) :=
    Polynomial.map_eq_prod_of_distinct_roots_natDegree_eq f hf_deg hx_inj hx_root
  exact quartic_hurwitz_galois_theorem f hf_deg hf_sep hsf x hx_prod

private lemma nonVacuityQuartic_root_two_not_mem :
    nonVacuityQuarticRoots 2 ∉ nonVacuityQuarticSubfield := by
  intro hmem
  let R_if : IntermediateField ℚ nonVacuityQuarticField :=
    IntermediateField.adjoin ℚ {nonVacuityQuarticRoots 0}
  have hR : nonVacuityQuarticSubfield = R_if.toSubfield := nonVacuityQuarticSubfield_def
  rw [hR] at hmem
  have hx0 : nonVacuityQuarticRoots 0 ∈ R_if := IntermediateField.subset_adjoin ℚ _ rfl
  have hx1 : nonVacuityQuarticRoots 1 ∈ R_if := by
    have h1 : nonVacuityQuarticRoots 1 = -nonVacuityQuarticRoots 0 := Subtype.ext (by simp)
    rw [h1]
    exact R_if.neg_mem hx0
  have hx3 : nonVacuityQuarticRoots 3 ∈ R_if := by
    have h3 : nonVacuityQuarticRoots 3 = -nonVacuityQuarticRoots 2 := Subtype.ext (by simp)
    rw [h3]
    exact R_if.neg_mem hmem
  have hrange : Set.range nonVacuityQuarticRoots ⊆ (R_if : Set nonVacuityQuarticField) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hmem
    · exact hx3
  have htop : R_if = ⊤ := by
    rw [eq_top_iff, ← nonVacuityQuartic_adjoin_eq_top, IntermediateField.adjoin_le_iff]
    exact hrange
  apply nonVacuityQuarticSubfield_ne_top
  rw [hR]
  exact congrArg IntermediateField.toSubfield htop

private lemma nonVacuity_finrank_rat_subfield :
    Module.finrank ℚ
      (IntermediateField.adjoin ℚ {nonVacuityQuarticRoots 0} :
        IntermediateField ℚ nonVacuityQuarticField) = 2 := by
  let p₁ : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hp₁_monic : p₁.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hp₁_deg : p₁.natDegree = 2 := by rw [Polynomial.natDegree_X_pow_sub_C]
  have hp₁_no_root : ∀ q : ℚ, ¬ p₁.IsRoot q := by
    intro q hq
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hq
    have hreal : ((|q| : ℚ) : ℝ) = Real.sqrt 2 := by
      have hsq : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast hq
      push_cast
      rw [← Real.sqrt_sq (abs_nonneg (q : ℝ)), sq_abs, hsq]
    exact irrational_sqrt_two ⟨|q|, hreal⟩
  have hp₁_irred : Irreducible p₁ :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hp₁_deg]; decide) hp₁_no_root
  have hsq : nonVacuityQuarticRoots 0 ^ 2 = algebraMap ℚ nonVacuityQuarticField 2 := by
    apply Subtype.ext
    push_cast
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have haeval : Polynomial.aeval (nonVacuityQuarticRoots 0) p₁ = 0 := by
    simp [p₁, hsq]
  have hmin : minpoly ℚ (nonVacuityQuarticRoots 0) = p₁ :=
    (minpoly.eq_of_irreducible_of_monic hp₁_irred haeval hp₁_monic).symm
  have hint : IsIntegral ℚ (nonVacuityQuarticRoots 0) :=
    ⟨p₁, hp₁_monic, haeval⟩
  rw [IntermediateField.adjoin.finrank hint, hmin, hp₁_deg]

private lemma nonVacuity_finrank_subfield_top :
    let R_if : IntermediateField ℚ nonVacuityQuarticField :=
      IntermediateField.adjoin ℚ {nonVacuityQuarticRoots 0}
    Module.finrank ↥R_if nonVacuityQuarticField = 2 := by
  intro R_if
  let p₂ : Polynomial ↥R_if := Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ ↥R_if 3)
  have hp₂_monic : p₂.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hp₂_deg : p₂.natDegree = 2 := by rw [Polynomial.natDegree_X_pow_sub_C]
  have hsq : nonVacuityQuarticRoots 2 ^ 2 = algebraMap ℚ nonVacuityQuarticField 3 := by
    apply Subtype.ext
    push_cast
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have haeval : Polynomial.aeval (nonVacuityQuarticRoots 2) p₂ = 0 := by
    simp only [p₂, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [← IsScalarTower.algebraMap_apply ℚ ↥R_if nonVacuityQuarticField, hsq, sub_self]
  have hp₂_no_root : ∀ r : ↥R_if, ¬ p₂.IsRoot r := by
    intro r hr
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    have hrL : (r : nonVacuityQuarticField) ^ 2 = nonVacuityQuarticRoots 2 ^ 2 := by
      have hr' := congrArg (algebraMap ↥R_if nonVacuityQuarticField) hr
      simpa [IsScalarTower.algebraMap_apply ℚ ↥R_if nonVacuityQuarticField, hsq] using hr'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrL with hpos | hneg
    · apply nonVacuityQuartic_root_two_not_mem
      rw [nonVacuityQuarticSubfield_def, ← hpos]
      exact r.2
    · apply nonVacuityQuartic_root_two_not_mem
      have heq : nonVacuityQuarticRoots 2 = -(r : nonVacuityQuarticField) := by
        rw [hneg, neg_neg]
      rw [nonVacuityQuarticSubfield_def, heq]
      exact R_if.neg_mem r.2
  have hp₂_irred : Irreducible p₂ :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hp₂_deg]; decide) hp₂_no_root
  have hmin : minpoly ↥R_if (nonVacuityQuarticRoots 2) = p₂ :=
    (minpoly.eq_of_irreducible_of_monic hp₂_irred haeval hp₂_monic).symm
  have hadj : IntermediateField.adjoin ↥R_if {nonVacuityQuarticRoots 2} = ⊤ := by
    let M : IntermediateField ℚ nonVacuityQuarticField :=
      { (IntermediateField.adjoin ↥R_if {nonVacuityQuarticRoots 2}).toSubfield with
        algebraMap_mem' := fun q ↦
          IntermediateField.algebraMap_mem
            (IntermediateField.adjoin ↥R_if {nonVacuityQuarticRoots 2}) (algebraMap ℚ ↥R_if q) }
    have hx0 : nonVacuityQuarticRoots 0 ∈ M :=
      IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ↥R_if {nonVacuityQuarticRoots 2})
        ⟨nonVacuityQuarticRoots 0, IntermediateField.subset_adjoin ℚ _ rfl⟩
    have hx1 : nonVacuityQuarticRoots 1 ∈ M := by
      have h1 : nonVacuityQuarticRoots 1 = -nonVacuityQuarticRoots 0 := Subtype.ext (by simp)
      rw [h1]
      exact M.neg_mem hx0
    have hx2 : nonVacuityQuarticRoots 2 ∈ M :=
      IntermediateField.subset_adjoin ↥R_if {nonVacuityQuarticRoots 2} rfl
    have hx3 : nonVacuityQuarticRoots 3 ∈ M := by
      have h3 : nonVacuityQuarticRoots 3 = -nonVacuityQuarticRoots 2 := Subtype.ext (by simp)
      rw [h3]
      exact M.neg_mem hx2
    have hle : IntermediateField.adjoin ℚ (Set.range nonVacuityQuarticRoots) ≤ M := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> assumption
    rw [eq_top_iff]
    intro z _
    exact hle (by rw [nonVacuityQuartic_adjoin_eq_top]; trivial)
  have hint : IsIntegral ↥R_if (nonVacuityQuarticRoots 2) := ⟨p₂, hp₂_monic, haeval⟩
  have hfin : Module.finrank ↥R_if
      (IntermediateField.adjoin ↥R_if {nonVacuityQuarticRoots 2}) = 2 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, hp₂_deg]
  have heq_fin : Module.finrank ↥R_if
      (IntermediateField.adjoin ↥R_if {nonVacuityQuarticRoots 2}) =
      Module.finrank ↥R_if nonVacuityQuarticField :=
    LinearEquiv.finrank_eq
      ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv).toLinearEquiv
  rwa [← heq_fin]

/-- Concrete verification of Hurwitz's Galois correspondence on the biquadratic field
`L = ℚ(√2, √3)` with proper intermediate subfield `R = ℚ(√2)`:
`f = (X^2 - 2)(X^2 - 3)` satisfies all hypotheses of
`quartic_hurwitz_galois_theorem_of_distinct_roots`, `Gal(L/ℚ)` has order `4`, `Gal(L/R)` has
order `2`, `⊥ < R < ⊤`, and `L^{G(R)} = R` (`artikel1.tex:89-123, 273-297, 473-477`). -/
theorem nonVacuity_quartic_biquadratic_galois :
    nonVacuityQuarticPoly.natDegree = 4 ∧
      Polynomial.IsSplittingField ℚ nonVacuityQuarticField nonVacuityQuarticPoly ∧
      Function.Injective nonVacuityQuarticRoots ∧
      (∀ i : Fin 4, Polynomial.aeval (nonVacuityQuarticRoots i) nonVacuityQuarticPoly = 0) ∧
      Nat.card (nonVacuityQuarticField ≃ₐ[ℚ] nonVacuityQuarticField) = 4 ∧
      Nat.card (nonVacuityQuarticField ≃ₐ[↥nonVacuityQuarticSubfield] nonVacuityQuarticField) =
        2 ∧
      (⊥ : Subfield nonVacuityQuarticField) < nonVacuityQuarticSubfield ∧
      nonVacuityQuarticSubfield < ⊤ ∧
      ∃ (n : Fin 4 → ℕ)
        (ha_inj : Function.Injective (fun σ : Equiv.Perm (Fin 4) ↦
          hurwitzLinearForm nonVacuityQuarticRoots (fun k ↦ (n k : ℤ)) σ))
        (hx_symm : ∀ k, MvPolynomial.eval nonVacuityQuarticRoots
          (MvPolynomial.esymm (Fin 4) nonVacuityQuarticField k) ∈ nonVacuityQuarticSubfield)
        (hadj : IntermediateField.adjoin ↥nonVacuityQuarticSubfield
          (Set.range nonVacuityQuarticRoots) = ⊤),
        Nat.card (Set.range (fun σ : Equiv.Perm (Fin 4) ↦
          hurwitzLinearForm nonVacuityQuarticRoots (fun k ↦ (n k : ℤ)) σ)) = 24 ∧
        hurwitzFixedSubfield nonVacuityQuarticRoots nonVacuityQuarticSubfield hx_symm
          (fun k ↦ (n k : ℤ)) ha_inj hadj = nonVacuityQuarticSubfield ∧
        Nonempty (hurwitzSubgroup nonVacuityQuarticRoots nonVacuityQuarticSubfield hx_symm
          (fun k ↦ (n k : ℤ)) ha_inj ≃*
          (nonVacuityQuarticField ≃ₐ[↥nonVacuityQuarticSubfield] nonVacuityQuarticField)) := by
  let L := nonVacuityQuarticField
  let R_if : IntermediateField ℚ L := IntermediateField.adjoin ℚ {nonVacuityQuarticRoots 0}
  have hx_inj : Function.Injective nonVacuityQuarticRoots :=
    nonVacuity_quartic_biquadratic.2.2.2.2.2.1
  have hx_root :
      ∀ i : Fin 4, Polynomial.aeval (nonVacuityQuarticRoots i) nonVacuityQuarticPoly = 0 := by
    intro i
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, nonVacuityQuarticPoly_map_eq_prod,
      Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have : Polynomial.IsSplittingField ℚ L nonVacuityQuarticPoly :=
    nonVacuityQuartic_isSplittingField
  have hgal_Q : IsGalois ℚ L :=
    IsGalois.of_separable_splitting_field (p := nonVacuityQuarticPoly)
      nonVacuityQuarticPoly_separable
  have hgal_R : IsGalois ↥R_if L := IsGalois.tower_top_intermediateField R_if
  have hfd_Q : FiniteDimensional ℚ L := nonVacuityQuartic_isSplittingField.finiteDimensional
  have hfd_R : FiniteDimensional ↥R_if L := Module.Finite.of_restrictScalars_finite ℚ ↥R_if L
  have hfin_R : Module.finrank ↥R_if L = 2 := nonVacuity_finrank_subfield_top
  have hfin_Q : Module.finrank ℚ L = 4 := by
    rw [← Module.finrank_mul_finrank ℚ ↥R_if L, nonVacuity_finrank_rat_subfield, hfin_R]
  have hcard_Q : Nat.card (L ≃ₐ[ℚ] L) = 4 := by
    rw [IsGalois.card_aut_eq_finrank, hfin_Q]
  have hcard_R_if : Nat.card (L ≃ₐ[↥R_if] L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfin_R]
  have heq : R_if.toSubfield = nonVacuityQuarticSubfield := nonVacuityQuarticSubfield_def.symm
  have hcard_R : Nat.card (L ≃ₐ[↥nonVacuityQuarticSubfield] L) = 2 := by
    rw [← heq, Nat.card_congr (algEquivSubfieldMulEquiv R_if).toEquiv, hcard_R_if]
  have hbot_lt : (⊥ : Subfield L) < nonVacuityQuarticSubfield :=
    lt_of_le_of_ne bot_le nonVacuityQuarticSubfield_ne_bot.symm
  have hlt_top : nonVacuityQuarticSubfield < ⊤ :=
    lt_of_le_of_ne le_top nonVacuityQuarticSubfield_ne_top
  obtain ⟨n, ha_inj, h24, hR_all, _⟩ :=
    quartic_hurwitz_galois_theorem_of_distinct_roots nonVacuityQuarticPoly
      nonVacuityQuarticPoly_natDegree nonVacuityQuartic_isSplittingField
      nonVacuityQuarticRoots hx_inj hx_root
  obtain ⟨hx_symm, hadj, _, _, ⟨e, _⟩, hfix⟩ := hR_all R_if
  refine ⟨nonVacuityQuarticPoly_natDegree, nonVacuityQuartic_isSplittingField, hx_inj, hx_root,
    hcard_Q, hcard_R, hbot_lt, hlt_top, n, ha_inj, ?_⟩
  rw [← heq]
  exact ⟨hx_symm, hadj, h24, hfix, ⟨e.trans (algEquivSubfieldMulEquiv R_if).symm⟩⟩

end QuarticSpecializationAndWitness

end

end Papers.arxiv_2604_16122
