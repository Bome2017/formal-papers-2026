module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyen Duy
   Tân, "Sums of units in finite rings and applications to Cayley graphs", arXiv:2607.00404,
   https://arxiv.org/abs/2607.00404v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UnitaryCayley
public import PaperLib.NumberTheory.UnitEquation.ExceptionalUnit
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2607_00404.MatrixTwoSum

import PaperLib.Combinatorics.SimpleGraph.FactorCritical
import PaperLib.RingTheory.Jacobson.Quotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.MonoidAlgebra.Augmentation
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Equivalent Conditions for the `2`-Sum Property and Sums of Two Units in Finite Rings

This module formalizes Section 2.1 and the first half of Section 2.2 of
`arxiv.tex` under standard Lean axioms.

## Main declarations

* `hasTwoSumProperty_tfae`, `hasTwoSumProperty_iff_no_zmod_two_quotient`,
  `hasTwoSumProperty_iff_exists_isExceptionalUnit`,
  `hasTwoSumProperty_iff_not_isBipartite_unitaryCayley`: four-way equivalence for a finite
  nontrivial ring `R` between having no `ZMod 2` quotient, having the `2`-sum property,
  possessing an exceptional unit, and its unitary Cayley graph not being bipartite.
* `HasTwoSumProperty.of_ringHom`: ring homomorphisms into finite rings preserve
  `HasTwoSumProperty`, with counterexamples to the converse (`ZMod 2 × ZMod 3 →+* ZMod 3` and
  the diagonal embeddings `ZMod 2 × ZMod 2 →+* M₂(ZMod 2)` and `ZMod 2 →+* ZMod 2 × ZMod 2`).
* `addCayley_connected_iff_closure_eq_top`, `unitaryCayley_connected_iff_closure_eq_top`,
  `addSubgroup_closure_units_eq_top_of_surjective`, `unitaryCayley_connected_of_surjective`:
  additive generation by units, connectedness of `unitaryCayley R`, and quotient preservation.
* `monoidAlgebra_closure_units_eq_top_iff`, `monoidAlgebra_hasTwoSumProperty_iff`,
  `field_monoidAlgebra_closure_units_eq_top`, `field_monoidAlgebra_hasTwoSumProperty_iff`,
  `zmod_two_monoidAlgebra_no_prod_quotient`: group rings `S[G]` and `F[G]`.
* `isLocalHom_of_surjective_of_isNilpotent_ker`,
  `hasTwoSumProperty_of_surjective_of_isNilpotent_ker`,
  `hasTwoSumProperty_of_surjective_of_isNilpotent_ideal_ker`: lifting `HasTwoSumProperty` across
  infinitesimal extensions.
* `sum_eq_zero_of_hasTwoSumProperty_of_left_stable`,
  `sum_eq_zero_of_hasTwoSumProperty_of_right_stable`, `sum_units_eq_zero_of_hasTwoSumProperty`:
  vanishing of sums over unit-stable sets when `R` has `HasTwoSumProperty`.
* `zmodTwoFactorNum`, `zmodTwoFactorProj`, `zmodTwoFactorProj_surjective`,
  `mem_ker_zmodTwoFactorProj_iff_exists_unit_add_unit`, `ker_zmodTwoFactorProj_eq_iInf`,
  `mul_sum_eq_zero_of_mem_ker_of_left_stable`, `sum_mul_eq_zero_of_mem_ker_of_right_stable`,
  `zmod_four_witness`: Artin–Wedderburn projection `Φ : R →+* 𝔽₂ʳ`, characterization of sums of
  two units as `ker Φ`, annihilation of unit-stable sums, and concrete `ZMod 4` witness.

## Source correspondence

Corresponds to Section 2.1 and the first half of Section 2.2 of
`arxiv.tex`:
* Theorem `\label{thm:main-conditions}`: `hasTwoSumProperty_tfae` and equivalence corollaries.
* Corollary `\label{cor:2-property-quotient}` and Remark: `HasTwoSumProperty.of_ringHom`,
  `surjective_snd_zmod_two_prod_zmod_three_witness`, `diagProdZModTwoToMatrix_injective_witness`,
  `diagZModTwoToProd_injective_witness`.
* Proposition `\label{prop:quotient-generated}`: `addSubgroup_closure_units_eq_top_of_surjective`,
  `unitaryCayley_connected_of_surjective`.
* Group-ring Proposition, Corollary `\label{cor:F[G]}`, and Remark:
  `monoidAlgebra_closure_units_eq_top_iff`, `monoidAlgebra_hasTwoSumProperty_iff`,
  `field_monoidAlgebra_closure_units_eq_top`, `field_monoidAlgebra_hasTwoSumProperty_iff`,
  `zmod_two_monoidAlgebra_no_prod_quotient`.
* Infinitesimal extension Proposition: `hasTwoSumProperty_of_surjective_of_isNilpotent_ker`,
  `hasTwoSumProperty_of_surjective_of_isNilpotent_ideal_ker`.
* Proposition `\label{prop:sum-units}`: `sum_eq_zero_of_hasTwoSumProperty_of_left_stable`,
  `sum_eq_zero_of_hasTwoSumProperty_of_right_stable`, `sum_units_eq_zero_of_hasTwoSumProperty`.
* Proposition `\label{prop:which-element-sum-2}` and Corollary: `zmodTwoFactorNum`,
  `zmodTwoFactorProj`, `zmodTwoFactorProj_surjective`,
  `mem_ker_zmodTwoFactorProj_iff_exists_unit_add_unit`, `ker_zmodTwoFactorProj_eq_iInf`,
  `mul_sum_eq_zero_of_mem_ker_of_left_stable`, `sum_mul_eq_zero_of_mem_ker_of_right_stable`,
  `zmod_four_witness`.
-/

universe u

public section

namespace Papers.arxiv_2607_00404

/-! ### 1. Preliminary Lifting, Quotient, and Cayley Connectedness Lemmas -/

section Preliminary

/-- Any subsingleton semiring trivially has the `2`-sum property (`0 = 0 + 0` with `0 = 1`
a unit). -/
theorem hasTwoSumProperty_of_subsingleton (R : Type*) [Semiring R] [Subsingleton R] :
    HasTwoSumProperty R := by
  rw [hasTwoSumProperty_iff]
  intro x
  refine ⟨0, 0, ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩,
    ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩, Subsingleton.elim _ _⟩

/-- If `Φ : R →+* R'` is a surjective local ring homomorphism (`IsLocalHom Φ`) and `R'` has the
`2`-sum property, then `R` also has the `2`-sum property. -/
theorem hasTwoSumProperty_of_surjective_of_isLocalHom {R R' : Type*} [Ring R] [Ring R']
    (Φ : R →+* R') [IsLocalHom Φ] (hΦ : Function.Surjective Φ) (hR' : HasTwoSumProperty R') :
    HasTwoSumProperty R := by
  rw [hasTwoSumProperty_iff] at hR' ⊢
  intro x
  obtain ⟨ubar, vbar, hubar, hvbar, huv⟩ := hR' (Φ x)
  obtain ⟨u, hu_eq⟩ := hΦ ubar
  have hu : IsUnit u := (isUnit_map_iff Φ u).mp (hu_eq ▸ hubar)
  have hv_eq : Φ (x - u) = vbar := by
    rw [map_sub, hu_eq, ← huv, add_sub_cancel_left]
  have hv : IsUnit (x - u) := (isUnit_map_iff Φ (x - u)).mp (hv_eq ▸ hvbar)
  exact ⟨u, x - u, hu, hv, add_sub_cancel u x⟩

/-- Over any ring `R`, if `R ⧸ Ring.jacobson R` has the `2`-sum property, then `R` also has the
`2`-sum property. -/
theorem hasTwoSumProperty_of_quotient_jacobson (R : Type*) [Ring R]
    (hQ : HasTwoSumProperty (R ⧸ Ring.jacobson R)) : HasTwoSumProperty R := by
  have : IsLocalHom (Ideal.Quotient.mk (Ring.jacobson R)) :=
    ⟨fun _ ha ↦ (Ring.isUnit_quotient_jacobson_iff (R := R)).mp ha⟩
  exact hasTwoSumProperty_of_surjective_of_isLocalHom (Ideal.Quotient.mk (Ring.jacobson R))
    Ideal.Quotient.mk_surjective hQ

/-- Over any ring `R`, `R` has the `2`-sum property if and only if `R ⧸ Ring.jacobson R` has the
`2`-sum property. -/
theorem hasTwoSumProperty_iff_quotient_jacobson (R : Type*) [Ring R] :
    HasTwoSumProperty R ↔ HasTwoSumProperty (R ⧸ Ring.jacobson R) :=
  ⟨hasTwoSumProperty_of_surjective (Ideal.Quotient.mk (Ring.jacobson R))
    Ideal.Quotient.mk_surjective, hasTwoSumProperty_of_quotient_jacobson R⟩

/-- For any additive group `A` and generating set `S : Set A`, the additive Cayley graph
`SimpleGraph.addCayley S` is connected if and only if `AddSubgroup.closure S = ⊤`. -/
theorem addCayley_connected_iff_closure_eq_top {A : Type*} [AddGroup A] (S : Set A) :
    (SimpleGraph.addCayley S).Connected ↔ AddSubgroup.closure S = ⊤ := by
  refine ⟨fun hconn ↦ ?_, SimpleGraph.addCayley_connected_of_closure_eq_top⟩
  refine top_unique fun y _ ↦ ?_
  obtain ⟨p⟩ := hconn 0 y
  suffices hwalk : ∀ {u v : A}, (SimpleGraph.addCayley S).Walk u v →
      u ∈ AddSubgroup.closure S → v ∈ AddSubgroup.closure S from
    hwalk p (AddSubgroup.zero_mem _)
  intro u v p
  induction p with
  | nil => exact fun hu ↦ hu
  | @cons a b c hab _ ih =>
    intro ha
    apply ih
    have hadj := (SimpleGraph.addCayley_adj S a b).mp hab
    have hstep : -a + b ∈ AddSubgroup.closure S := by
      rcases hadj.2 with h1 | h2
      · exact AddSubgroup.subset_closure h1
      · have hneg : -(-b + a) ∈ AddSubgroup.closure S :=
          AddSubgroup.neg_mem _ (AddSubgroup.subset_closure h2)
        simpa [neg_add_rev] using hneg
    simpa using AddSubgroup.add_mem _ ha hstep

/-- Over any ring `R`, the unitary Cayley graph `SimpleGraph.unitaryCayley R` is connected if and
only if `R` is additively generated by its units. -/
theorem unitaryCayley_connected_iff_closure_eq_top (R : Type*) [Ring R] :
    (SimpleGraph.unitaryCayley R).Connected ↔ AddSubgroup.closure {u : R | IsUnit u} = ⊤ := by
  rw [SimpleGraph.unitaryCayley_def]
  exact addCayley_connected_iff_closure_eq_top {u : R | IsUnit u}

/-- If `Φ : R →+* R'` is surjective and `R` is additively generated by its units, then `R'` is
also additively generated by its units. -/
theorem addSubgroup_closure_units_eq_top_of_surjective {R R' : Type*} [Ring R] [Ring R']
    (Φ : R →+* R') (hΦ : Function.Surjective Φ)
    (hgen : AddSubgroup.closure {u : R | IsUnit u} = ⊤) :
    AddSubgroup.closure {u : R' | IsUnit u} = ⊤ := by
  refine top_unique fun y _ ↦ ?_
  obtain ⟨x, rfl⟩ := hΦ y
  have hx : x ∈ AddSubgroup.closure {u : R | IsUnit u} := hgen ▸ trivial
  have hmap : Φ x ∈ AddSubgroup.map Φ.toAddMonoidHom (AddSubgroup.closure {u : R | IsUnit u}) :=
    AddSubgroup.mem_map_of_mem _ hx
  rw [AddMonoidHom.map_closure] at hmap
  refine AddSubgroup.closure_mono ?_ hmap
  rintro _ ⟨u, hu, rfl⟩
  exact hu.map Φ

/-- If `Φ : R →+* R'` is surjective and `SimpleGraph.unitaryCayley R` is connected, then
`SimpleGraph.unitaryCayley R'` is also connected. -/
theorem unitaryCayley_connected_of_surjective {R R' : Type*} [Ring R] [Ring R']
    (Φ : R →+* R') (hΦ : Function.Surjective Φ)
    (hconn : (SimpleGraph.unitaryCayley R).Connected) :
    (SimpleGraph.unitaryCayley R').Connected := by
  rcases subsingleton_or_nontrivial R' with hsub | hnt
  · exact ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
  · let f : SimpleGraph.unitaryCayley R →g SimpleGraph.unitaryCayley R' :=
      { toFun := Φ
        map_rel' := by
          intro x y hxy
          rw [SimpleGraph.unitaryCayley_adj_of_ring] at hxy
          exact SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial.mpr
            (by simpa [map_sub] using hxy.2.map Φ) }
    exact ⟨hconn.preconnected.map f hΦ⟩

end Preliminary

/-! ### 2. Main Characterization of the `2`-Sum Property and Quotient Stability -/

section MainConditions

/-- Artin–Wedderburn decomposition of the semisimplification `R ⧸ Ring.jacobson R` of a finite
ring `R` into a finite product of matrix rings over finite division rings. -/
theorem exists_quotient_jacobson_pi_matrix_divisionRing (R : Type u) [Ring R] [Finite R] :
    ∃ (n : ℕ) (D : Fin n → Type u) (d : Fin n → ℕ) (_ : ∀ i, DivisionRing (D i))
      (_ : ∀ i, Finite (D i)) (_ : ∀ i, NeZero (d i)),
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
  classical
  let Q := R ⧸ Ring.jacobson R
  have : IsArtinianRing R := isArtinianRing_iff.mpr isArtinian_of_finite
  have : IsSemisimpleRing Q := inferInstance
  have : Finite Q := Quotient.finite _
  obtain ⟨n, D, d, hD, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing Q
  have hfinD : ∀ i, Finite (D i) := fun i ↦ by
    let _ : Ring (D i) := (hD i).toRing
    have : Finite (∀ j, Matrix (Fin (d j)) (Fin (d j)) (D j)) := Finite.of_equiv Q e.toEquiv
    have : NeZero (d i) := hd i
    let eval0 : (∀ j, Matrix (Fin (d j)) (Fin (d j)) (D j)) → D i :=
      fun f ↦ f i (0 : Fin (d i)) (0 : Fin (d i))
    exact Finite.of_surjective eval0 fun x ↦
      ⟨fun j _ _ ↦ if h : j = i then h ▸ x else 0, by simp [eval0]⟩
  exact ⟨n, D, d, hD, hfinD, hd, ⟨e⟩⟩

/-- Ring equivalence `Matrix (Fin d) (Fin d) D ≃+* D` when `d = 1`. -/
def finUniqueMatrixEquiv (D : Type*) [Semiring D] {d : ℕ} (hd : d = 1) :
    Matrix (Fin d) (Fin d) D ≃+* D :=
  hd ▸
    { toFun := fun M ↦ M 0 0
      invFun := fun x _ _ ↦ x
      left_inv := fun M ↦ by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      right_inv := fun _ ↦ rfl
      map_mul' := fun M N ↦ by simp [Matrix.mul_apply]
      map_add' := fun _ _ ↦ rfl }

/-- Any finite division ring of cardinality `2` is ring-isomorphic to `ZMod 2`. -/
theorem exists_zmod_two_ringEquiv_of_divisionRing (D : Type*) [DivisionRing D] [Finite D]
    (hcard : Nat.card D = 2) : Nonempty (D ≃+* ZMod 2) := by
  have : Fintype D := Fintype.ofFinite D
  have hfc : Fintype.card D = 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  exact ⟨(ZMod.ringEquivOfPrime D Nat.prime_two hfc).symm⟩

/-- For any finite division ring `D` and `2 ≤ d`, `Matrix (Fin d) (Fin d) D` has the `2`-sum
property. -/
theorem hasTwoSumProperty_matrix_of_divisionRing (D : Type*) [DivisionRing D] [Finite D]
    {d : ℕ} (hge2 : 2 ≤ d) : HasTwoSumProperty (Matrix (Fin d) (Fin d) D) :=
  let _ : Field D := littleWedderburn D
  matrix_hasTwoSumProperty hge2

/-- Any finite division ring `D` of cardinality `≠ 2` has the `2`-sum property. -/
theorem hasTwoSumProperty_divisionRing_of_card_ne_two (D : Type*) [DivisionRing D] [Finite D]
    (hne2 : Nat.card D ≠ 2) : HasTwoSumProperty D :=
  let _ : Field D := littleWedderburn D
  hasTwoSumProperty_of_field hne2

private lemma not_exists_surjective_zmodTwo_of_hasTwoSumProperty_helper {R : Type*} [Ring R]
    [Finite R] (hno : ¬ ∃ Φ : R →+* ZMod 2, Function.Surjective Φ) :
    HasTwoSumProperty R := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact hasTwoSumProperty_of_subsingleton R
  · rw [hasTwoSumProperty_iff_quotient_jacobson]
    let π := Ideal.Quotient.mk (Ring.jacobson R)
    obtain ⟨n, D, d, hD, hfinD, hd, ⟨e⟩⟩ := exists_quotient_jacobson_pi_matrix_divisionRing R
    refine hasTwoSumProperty_of_ringEquiv e.symm (hasTwoSumProperty_pi fun i ↦ ?_)
    let _ : DivisionRing (D i) := hD i
    have : Finite (D i) := hfinD i
    have hdi_pos : 1 ≤ d i := Nat.pos_of_ne_zero (hd i).ne
    rcases eq_or_lt_of_le hdi_pos with hdi1 | hdi2
    · let eM := finUniqueMatrixEquiv (D i) hdi1.symm
      have hne2 : Nat.card (D i) ≠ 2 := by
        intro hcard2
        obtain ⟨e2⟩ := exists_zmod_two_ringEquiv_of_divisionRing (D i) hcard2
        let Φ : R →+* ZMod 2 :=
          e2.toRingHom.comp (eM.toRingHom.comp
            ((Pi.evalRingHom (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) (D j)) i).comp
              (e.toRingHom.comp π)))
        have hΦ_surj : Function.Surjective Φ :=
          e2.surjective.comp (eM.surjective.comp
            ((Function.surjective_eval i).comp (e.surjective.comp Ideal.Quotient.mk_surjective)))
        exact hno ⟨Φ, hΦ_surj⟩
      exact hasTwoSumProperty_of_ringEquiv eM.symm
        (hasTwoSumProperty_divisionRing_of_card_ne_two (D i) hne2)
    · exact hasTwoSumProperty_matrix_of_divisionRing (D i) hdi2

/-- For a finite nontrivial ring `R`, the following four conditions are equivalent:
1. `R` admits no surjective ring homomorphism onto `ZMod 2`.
2. `R` has the `2`-sum property (`HasTwoSumProperty R`).
3. `R` contains at least one exceptional unit (`Ring.IsExceptionalUnit u`).
4. The unitary Cayley graph `SimpleGraph.unitaryCayley R` is not bipartite. -/
theorem hasTwoSumProperty_tfae (R : Type*) [Ring R] [Finite R] [Nontrivial R] :
    List.TFAE
      [¬ ∃ Φ : R →+* ZMod 2, Function.Surjective Φ,
       HasTwoSumProperty R,
       ∃ u : R, Ring.IsExceptionalUnit u,
       ¬ (SimpleGraph.unitaryCayley R).IsBipartite] := by
  tfae_have 1 → 2 := fun h ↦ not_exists_surjective_zmodTwo_of_hasTwoSumProperty_helper h
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨u, v, hu, hv, huv⟩ := (hasTwoSumProperty_iff R).mp h 1
    refine ⟨u, hu, ?_⟩
    have hsub : 1 - u = v := sub_eq_of_eq_add' huv.symm
    exact hsub ▸ hv
  tfae_have 3 → 4 := fun ⟨u, hu⟩ hb ↦ by
    obtain ⟨c⟩ := hb
    have h1u : (SimpleGraph.unitaryCayley R).Adj 1 u :=
      SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial.mpr hu.2
    have h1_1u : (SimpleGraph.unitaryCayley R).Adj 1 (1 + u) :=
      SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial.mpr (by simpa using hu.1.neg)
    have hu_1u : (SimpleGraph.unitaryCayley R).Adj u (1 + u) :=
      SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial.mpr (by simp)
    have hc1 := c.valid h1u
    have hc2 := c.valid h1_1u
    have hc3 := c.valid hu_1u
    omega
  tfae_have 4 → 1 := fun hnb ⟨Φ, hΦ⟩ ↦ by
    apply hnb
    refine ⟨⟨fun x ↦ ⟨(Φ x).val, ZMod.val_lt (Φ x)⟩, ?_⟩⟩
    intro x y hxy heq
    rw [SimpleGraph.unitaryCayley_adj_of_ring] at hxy
    have hu : IsUnit (Φ (x - y)) := hxy.2.map Φ
    have hne0 : Φ (x - y) ≠ 0 := hu.ne_zero
    have hval : (Φ x).val = (Φ y).val := congrArg Fin.val heq
    have hxyΦ : Φ x = Φ y := ZMod.val_injective 2 hval
    exact hne0 (by rw [map_sub, hxyΦ, sub_self])
  tfae_finish

/-- A finite nontrivial ring `R` has the `2`-sum property if and only if it has no `ZMod 2`
quotient. -/
theorem hasTwoSumProperty_iff_no_zmod_two_quotient (R : Type*) [Ring R] [Finite R]
    [Nontrivial R] :
    HasTwoSumProperty R ↔ ¬ ∃ Φ : R →+* ZMod 2, Function.Surjective Φ :=
  (hasTwoSumProperty_tfae R).out 2 1

/-- A finite nontrivial ring `R` has the `2`-sum property if and only if it possesses an
exceptional unit (`Ring.IsExceptionalUnit u`). -/
theorem hasTwoSumProperty_iff_exists_isExceptionalUnit (R : Type*) [Ring R] [Finite R]
    [Nontrivial R] : HasTwoSumProperty R ↔ ∃ u : R, Ring.IsExceptionalUnit u :=
  (hasTwoSumProperty_tfae R).out 2 3

/-- A finite nontrivial ring `R` has the `2`-sum property if and only if its unitary Cayley graph
is not bipartite. -/
theorem hasTwoSumProperty_iff_not_isBipartite_unitaryCayley (R : Type*) [Ring R] [Finite R]
    [Nontrivial R] : HasTwoSumProperty R ↔ ¬ (SimpleGraph.unitaryCayley R).IsBipartite :=
  (hasTwoSumProperty_tfae R).out 2 4

/-- Any ring homomorphism `Φ : R →+* R'` into a finite ring `R'` preserves `HasTwoSumProperty`
(using exceptional units, without requiring surjectivity of `Φ`). -/
theorem HasTwoSumProperty.of_ringHom {R R' : Type*} [Ring R] [Ring R'] [Finite R']
    (Φ : R →+* R') (hR : HasTwoSumProperty R) : HasTwoSumProperty R' := by
  rcases subsingleton_or_nontrivial R' with hsub | hnt
  · exact hasTwoSumProperty_of_subsingleton R'
  · obtain ⟨u, v, hu, hv, huv⟩ := (hasTwoSumProperty_iff R).mp hR 1
    have hsub1 : 1 - u = v := sub_eq_of_eq_add' huv.symm
    have hxu : Ring.IsExceptionalUnit u := ⟨hu, hsub1 ▸ hv⟩
    exact (hasTwoSumProperty_iff_exists_isExceptionalUnit R').mpr ⟨Φ u, hxu.map Φ⟩

/-- For any ring `R'`, the product `ZMod 2 × R'` fails `HasTwoSumProperty`, since it admits the
first projection onto `ZMod 2`. -/
theorem not_hasTwoSumProperty_zmod_two_prod (R' : Type*) [Ring R'] :
    ¬ HasTwoSumProperty (ZMod 2 × R') := fun h ↦
  not_hasTwoSumProperty_zmod_two
    (hasTwoSumProperty_of_surjective (RingHom.fst (ZMod 2) R') Prod.fst_surjective h)

/-- Counterexample to the converse of `HasTwoSumProperty.of_ringHom`: the projection
`ZMod 2 × ZMod 3 →+* ZMod 3` is surjective onto a ring with `HasTwoSumProperty`, while
`ZMod 2 × ZMod 3` fails `HasTwoSumProperty`. -/
theorem surjective_snd_zmod_two_prod_zmod_three_witness :
    Function.Surjective (RingHom.snd (ZMod 2) (ZMod 3)) ∧
      HasTwoSumProperty (ZMod 3) ∧ ¬ HasTwoSumProperty (ZMod 2 × ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : HasTwoSumProperty (ZMod 3) :=
    hasTwoSumProperty_of_field (F := ZMod 3) (by simp)
  exact ⟨Prod.snd_surjective, h3, not_hasTwoSumProperty_zmod_two_prod (ZMod 3)⟩

/-- Diagonal embedding of `ZMod 2 × ZMod 2` into `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
def diagProdZModTwoToMatrix : ZMod 2 × ZMod 2 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun p := Matrix.diagonal ![p.1, p.2]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Subring counterexample to the converse of `HasTwoSumProperty.of_ringHom`:
`diagProdZModTwoToMatrix` injectively embeds `ZMod 2 × ZMod 2` into `M₂(ZMod 2)`, where the
codomain has `HasTwoSumProperty` while the domain does not. -/
theorem diagProdZModTwoToMatrix_injective_witness :
    Function.Injective diagProdZModTwoToMatrix ∧
      HasTwoSumProperty (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ¬ HasTwoSumProperty (ZMod 2 × ZMod 2) := by
  have hinj : Function.Injective diagProdZModTwoToMatrix := fun p q hpq ↦
    Prod.ext (congrArg (fun M ↦ M 0 0) hpq) (congrArg (fun M ↦ M 1 1) hpq)
  exact ⟨hinj, matrix_two_zmod_two_hasTwoSumProperty.2,
    not_hasTwoSumProperty_zmod_two_prod (ZMod 2)⟩

/-- The unique unit of `ZMod 2` is `1`. -/
theorem zmod_two_unit_eq_one {x : ZMod 2} (hx : IsUnit x) : x = 1 := by
  fin_cases x
  · exact absurd hx not_isUnit_zero
  · rfl

/-- Counterexample showing that non-surjective ring homomorphisms need not preserve additive
generation by units: the diagonal embedding `ZMod 2 →+* ZMod 2 × ZMod 2` is injective, `ZMod 2`
is additively generated by its units, yet `ZMod 2 × ZMod 2` is not. -/
theorem diagZModTwoToProd_injective_witness :
    let δ : ZMod 2 →+* ZMod 2 × ZMod 2 := (RingHom.id (ZMod 2)).prod (RingHom.id (ZMod 2))
    Function.Injective δ ∧
      AddSubgroup.closure {u : ZMod 2 | IsUnit u} = ⊤ ∧
      AddSubgroup.closure {u : ZMod 2 × ZMod 2 | IsUnit u} ≠ ⊤ := by
  intro δ
  refine ⟨fun a b h ↦ congrArg Prod.fst h, ?_, ?_⟩
  · refine top_unique fun x _ ↦ ?_
    fin_cases x
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure isUnit_one
  · intro htop
    have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈
        AddSubgroup.closure {u : ZMod 2 × ZMod 2 | IsUnit u} :=
      htop ▸ trivial
    have hdiag : ∀ x ∈ AddSubgroup.closure {u : ZMod 2 × ZMod 2 | IsUnit u}, x.1 = x.2 := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem u hu =>
        have hpu := Prod.isUnit_iff.mp hu
        rw [zmod_two_unit_eq_one hpu.1, zmod_two_unit_eq_one hpu.2]
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | neg x _ hx => simp [hx]
    exact (by decide : (1 : ZMod 2) ≠ 0) (hdiag _ h10)

end MainConditions

/-! ### 3. Group Rings and Infinitesimal Extensions -/

section GroupRingsAndInfinitesimal

private lemma monoidAlgebra_isUnit_single {S G : Type*} [Ring S] [Group G] (g : G) {t : S}
    (ht : IsUnit t) : IsUnit (MonoidAlgebra.single g t) := by
  obtain ⟨u, rfl⟩ := ht
  refine ⟨⟨MonoidAlgebra.single g (u : S), MonoidAlgebra.single g⁻¹ (↑u⁻¹ : S), ?_, ?_⟩, rfl⟩
  · simp [MonoidAlgebra.one_def]
  · simp [MonoidAlgebra.one_def]

/-- A group ring `MonoidAlgebra S G` is additively generated by its units if and only if the
coefficient ring `S` is additively generated by its units. -/
theorem monoidAlgebra_closure_units_eq_top_iff (S G : Type*) [Ring S] [Group G] :
    AddSubgroup.closure {u : MonoidAlgebra S G | IsUnit u} = ⊤ ↔
      AddSubgroup.closure {u : S | IsUnit u} = ⊤ := by
  constructor
  · intro htop
    exact addSubgroup_closure_units_eq_top_of_surjective (MonoidAlgebra.augmentation S G)
      (fun s ↦ ⟨MonoidAlgebra.single 1 s, by simp⟩) htop
  · intro hS
    have hmem : ∀ α : MonoidAlgebra S G,
        α ∈ AddSubgroup.closure {u : MonoidAlgebra S G | IsUnit u} :=
      fun α ↦ by
        induction α using MonoidAlgebra.induction_linear with
        | zero => exact AddSubgroup.zero_mem _
        | add x y hx hy => exact AddSubgroup.add_mem _ hx hy
        | single g s =>
          have hs : s ∈ AddSubgroup.closure {u : S | IsUnit u} := hS ▸ trivial
          induction hs using AddSubgroup.closure_induction with
          | mem u hu => exact AddSubgroup.subset_closure (monoidAlgebra_isUnit_single g hu)
          | zero => simp
          | add a b _ _ ha hb =>
            simpa [MonoidAlgebra.single_add] using AddSubgroup.add_mem _ ha hb
          | neg a _ ha => simpa [MonoidAlgebra.single_neg] using AddSubgroup.neg_mem _ ha
    exact top_unique fun α _ ↦ hmem α

/-- For a finite group `G` and finite ring `S`, the group ring `MonoidAlgebra S G` has
`HasTwoSumProperty` if and only if `S` has `HasTwoSumProperty`. -/
theorem monoidAlgebra_hasTwoSumProperty_iff (S G : Type*) [Ring S] [Finite S] [Group G]
    [Finite G] :
    HasTwoSumProperty (MonoidAlgebra S G) ↔ HasTwoSumProperty S := by
  have : Finite (MonoidAlgebra S G) := by
    let e : MonoidAlgebra S G ≃ (G → S) :=
      MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite
    exact Finite.of_equiv (G → S) e.symm
  constructor
  · intro hSG
    exact hasTwoSumProperty_of_surjective (MonoidAlgebra.augmentation S G)
      (fun s ↦ ⟨MonoidAlgebra.single 1 s, by simp⟩) hSG
  · intro hS
    exact HasTwoSumProperty.of_ringHom (MonoidAlgebra.singleOneRingHom (R := S) (M := G)) hS

/-- For any field `F` and group `G`, the group algebra `MonoidAlgebra F G` is additively
generated by its units. -/
theorem field_monoidAlgebra_closure_units_eq_top (F G : Type*) [Field F] [Group G] :
    AddSubgroup.closure {u : MonoidAlgebra F G | IsUnit u} = ⊤ := by
  rw [monoidAlgebra_closure_units_eq_top_iff]
  refine top_unique fun x _ ↦ ?_
  by_cases hx : x = 0
  · subst hx; exact AddSubgroup.zero_mem _
  · exact AddSubgroup.subset_closure (isUnit_iff_ne_zero.mpr hx)

/-- For a finite field `F` and finite group `G`, `MonoidAlgebra F G` has `HasTwoSumProperty` if
and only if `Nat.card F ≠ 2`. -/
theorem field_monoidAlgebra_hasTwoSumProperty_iff (F G : Type*) [Field F] [Finite F] [Group G]
    [Finite G] :
    HasTwoSumProperty (MonoidAlgebra F G) ↔ Nat.card F ≠ 2 := by
  rw [monoidAlgebra_hasTwoSumProperty_iff]
  constructor
  · intro hF hcard2
    obtain ⟨e2⟩ := exists_zmod_two_ringEquiv_of_divisionRing F hcard2
    exact not_hasTwoSumProperty_zmod_two (hasTwoSumProperty_of_ringEquiv e2 hF)
  · exact hasTwoSumProperty_of_field

private lemma ringHom_zmodTwo_monoidAlgebra_eq_augmentation {G : Type*} [Group G]
    (Θ : MonoidAlgebra (ZMod 2) G →+* ZMod 2) :
    Θ = MonoidAlgebra.augmentation (ZMod 2) G := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    fin_cases r
    · change Θ (MonoidAlgebra.single 1 (0 : ZMod 2)) =
        (MonoidAlgebra.augmentation (ZMod 2) G) (MonoidAlgebra.single 1 (0 : ZMod 2))
      rw [MonoidAlgebra.single_zero, map_zero, map_zero]
    · change Θ (MonoidAlgebra.single 1 (1 : ZMod 2)) =
        (MonoidAlgebra.augmentation (ZMod 2) G) (MonoidAlgebra.single 1 (1 : ZMod 2))
      rw [← MonoidAlgebra.one_def, map_one, map_one]
  · intro g
    have hu : IsUnit (Θ (MonoidAlgebra.single g (1 : ZMod 2))) :=
      (monoidAlgebra_isUnit_single g isUnit_one).map Θ
    rw [zmod_two_unit_eq_one hu, MonoidAlgebra.augmentation_single]

/-- For any group `G`, `MonoidAlgebra (ZMod 2) G` has no surjective ring homomorphism onto
`ZMod 2 × ZMod 2`. -/
theorem zmod_two_monoidAlgebra_no_prod_quotient (G : Type*) [Group G] :
    ¬ ∃ Φ : MonoidAlgebra (ZMod 2) G →+* ZMod 2 × ZMod 2, Function.Surjective Φ := by
  rintro ⟨Φ, hΦ⟩
  have h1 := ringHom_zmodTwo_monoidAlgebra_eq_augmentation
    ((RingHom.fst (ZMod 2) (ZMod 2)).comp Φ)
  have h2 := ringHom_zmodTwo_monoidAlgebra_eq_augmentation
    ((RingHom.snd (ZMod 2) (ZMod 2)).comp Φ)
  obtain ⟨α, hα⟩ := hΦ (1, 0)
  have hf1 : ((RingHom.fst (ZMod 2) (ZMod 2)).comp Φ) α = 1 := by simp [hα]
  have hf2 : ((RingHom.snd (ZMod 2) (ZMod 2)).comp Φ) α = 0 := by simp [hα]
  rw [h1] at hf1
  rw [h2] at hf2
  rw [hf1] at hf2
  exact (by decide : (1 : ZMod 2) ≠ 0) hf2

/-- Any surjective ring homomorphism `Φ : R →+* R'` whose kernel consists of nilpotent elements
is a local homomorphism (units lift across `Φ`). -/
theorem isLocalHom_of_surjective_of_isNilpotent_ker {R R' : Type*} [Ring R] [Ring R']
    (Φ : R →+* R') (hΦ : Function.Surjective Φ) (hnil : ∀ x ∈ RingHom.ker Φ, IsNilpotent x) :
    IsLocalHom Φ := by
  refine Ring.isLocalHom_of_surjective_of_ker_le_jacobson hΦ fun x hx ↦ ?_
  refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ?_
  exact hnil (y * x) ((RingHom.ker Φ).mul_mem_left y hx)

/-- If `Φ : R →+* R'` is a surjective ring homomorphism with nilpotent-element kernel and `R'`
has `HasTwoSumProperty`, then `R` also has `HasTwoSumProperty`. -/
theorem hasTwoSumProperty_of_surjective_of_isNilpotent_ker {R R' : Type*} [Ring R] [Ring R']
    (Φ : R →+* R') (hΦ : Function.Surjective Φ) (hnil : ∀ x ∈ RingHom.ker Φ, IsNilpotent x)
    (hR' : HasTwoSumProperty R') : HasTwoSumProperty R := by
  have : IsLocalHom Φ := isLocalHom_of_surjective_of_isNilpotent_ker Φ hΦ hnil
  exact hasTwoSumProperty_of_surjective_of_isLocalHom Φ hΦ hR'

/-- If `Φ : R →+* R'` is a surjective ring homomorphism whose kernel is a nilpotent ideal
(`IsNilpotent (RingHom.ker Φ)`) and `R'` has `HasTwoSumProperty`, then `R` also has
`HasTwoSumProperty`. -/
theorem hasTwoSumProperty_of_surjective_of_isNilpotent_ideal_ker {R R' : Type*} [Ring R]
    [Ring R'] (Φ : R →+* R') (hΦ : Function.Surjective Φ)
    (hnil : IsNilpotent (RingHom.ker Φ)) (hR' : HasTwoSumProperty R') :
    HasTwoSumProperty R := by
  refine hasTwoSumProperty_of_surjective_of_isNilpotent_ker Φ hΦ (fun x hx ↦ ?_) hR'
  obtain ⟨n, hn⟩ := hnil
  refine ⟨n, ?_⟩
  have hxpow : x ^ n ∈ (RingHom.ker Φ) ^ n := Ideal.pow_mem_pow hx n
  rwa [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at hxpow

end GroupRingsAndInfinitesimal

/-! ### 4. Sums Over Unit-Stable Sets and the `𝔽₂ʳ` Projection -/

section UnitSumsAndZModTwoProjection

private lemma unit_mul_sum_finset_eq {R : Type*} [Ring R] (T : Finset R)
    (hT : ∀ u : Rˣ, ∀ s ∈ T, (u : R) * s ∈ T) (w : Rˣ) :
    (w : R) * ∑ s ∈ T, s = ∑ s ∈ T, s := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun s _ ↦ (w : R) * s) (fun s hs ↦ hT w s hs)
    (fun a _ b _ hab ↦ w.mulLeft_bijective.injective hab)
    (fun b hb ↦ ⟨(↑w⁻¹ : R) * b, by simpa [Units.val_mul] using hT w⁻¹ b hb, by
      rw [← mul_assoc, Units.mul_inv, one_mul]⟩) (fun _ _ ↦ rfl)

private lemma sum_finset_mul_unit_eq {R : Type*} [Ring R] (T : Finset R)
    (hT : ∀ u : Rˣ, ∀ s ∈ T, s * (u : R) ∈ T) (w : Rˣ) :
    (∑ s ∈ T, s) * (w : R) = ∑ s ∈ T, s := by
  rw [Finset.sum_mul]
  refine Finset.sum_bij (fun s _ ↦ s * (w : R)) (fun s hs ↦ hT w s hs)
    (fun a _ b _ hab ↦ w.mulRight_bijective.injective hab)
    (fun b hb ↦ ⟨b * (↑w⁻¹ : R), by simpa [Units.val_mul] using hT w⁻¹ b hb, by
      rw [mul_assoc, Units.inv_mul, mul_one]⟩) (fun _ _ ↦ rfl)

private lemma exists_unit_sub_one_isUnit_of_hasTwoSumProperty {R : Type*} [Ring R]
    (hR : HasTwoSumProperty R) : ∃ u : Rˣ, IsUnit ((u : R) - 1) := by
  obtain ⟨u, v, hu, hv, huv⟩ := (hasTwoSumProperty_iff R).mp hR 1
  have heq : (hu.unit : R) - 1 = -v := by rw [hu.unit_spec, ← huv]; abel
  exact ⟨hu.unit, heq ▸ hv.neg⟩

/-- If a ring `R` has `HasTwoSumProperty` and `T : Finset R` is left-stable under `Rˣ`,
then `∑ s ∈ T, s = 0`. -/
theorem sum_finset_eq_zero_of_hasTwoSumProperty_of_left_stable {R : Type*} [Ring R]
    (hR : HasTwoSumProperty R) (T : Finset R) (hT : ∀ u : Rˣ, ∀ s ∈ T, (u : R) * s ∈ T) :
    ∑ s ∈ T, s = 0 := by
  obtain ⟨u, hu1⟩ := exists_unit_sub_one_isUnit_of_hasTwoSumProperty hR
  have hzero : ((u : R) - 1) * ∑ s ∈ T, s = 0 := by
    rw [sub_mul, one_mul, unit_mul_sum_finset_eq T hT u, sub_self]
  calc
    ∑ s ∈ T, s = (↑hu1.unit⁻¹ : R) * ((hu1.unit : R) * ∑ s ∈ T, s) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑hu1.unit⁻¹ : R) * (((u : R) - 1) * ∑ s ∈ T, s) := by rw [hu1.unit_spec]
    _ = 0 := by rw [hzero, mul_zero]

/-- If a ring `R` has `HasTwoSumProperty` and `T : Finset R` is right-stable under `Rˣ`,
then `∑ s ∈ T, s = 0`. -/
theorem sum_finset_eq_zero_of_hasTwoSumProperty_of_right_stable {R : Type*} [Ring R]
    (hR : HasTwoSumProperty R) (T : Finset R) (hT : ∀ u : Rˣ, ∀ s ∈ T, s * (u : R) ∈ T) :
    ∑ s ∈ T, s = 0 := by
  obtain ⟨u, hu1⟩ := exists_unit_sub_one_isUnit_of_hasTwoSumProperty hR
  have hzero : (∑ s ∈ T, s) * ((u : R) - 1) = 0 := by
    rw [mul_sub, mul_one, sum_finset_mul_unit_eq T hT u, sub_self]
  calc
    ∑ s ∈ T, s = ((∑ s ∈ T, s) * (hu1.unit : R)) * (↑hu1.unit⁻¹ : R) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = ((∑ s ∈ T, s) * ((u : R) - 1)) * (↑hu1.unit⁻¹ : R) := by rw [hu1.unit_spec]
    _ = 0 := by rw [hzero, zero_mul]

/-- If a finite ring `R` has `HasTwoSumProperty` and `S : Set R` is left-stable under `Rˣ`,
then `∑ s ∈ Finset.univ.filter (· ∈ S), s = 0`. -/
theorem sum_eq_zero_of_hasTwoSumProperty_of_left_stable {R : Type*} [Ring R] [Fintype R]
    (hR : HasTwoSumProperty R) (S : Set R) [DecidablePred (· ∈ S)]
    (hS : ∀ u : Rˣ, ∀ s ∈ S, (u : R) * s ∈ S) :
    ∑ s ∈ Finset.univ.filter (· ∈ S), s = 0 :=
  sum_finset_eq_zero_of_hasTwoSumProperty_of_left_stable hR _ fun u s hs ↦ by
    rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hS u s hs.2⟩

/-- If a finite ring `R` has `HasTwoSumProperty` and `S : Set R` is right-stable under `Rˣ`,
then `∑ s ∈ Finset.univ.filter (· ∈ S), s = 0`. -/
theorem sum_eq_zero_of_hasTwoSumProperty_of_right_stable {R : Type*} [Ring R] [Fintype R]
    (hR : HasTwoSumProperty R) (S : Set R) [DecidablePred (· ∈ S)]
    (hS : ∀ u : Rˣ, ∀ s ∈ S, s * (u : R) ∈ S) :
    ∑ s ∈ Finset.univ.filter (· ∈ S), s = 0 :=
  sum_finset_eq_zero_of_hasTwoSumProperty_of_right_stable hR _ fun u s hs ↦ by
    rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hS u s hs.2⟩

/-- If a finite ring `R` has `HasTwoSumProperty`, then the sum of all units in `R` is zero. -/
theorem sum_units_eq_zero_of_hasTwoSumProperty {R : Type*} [Ring R] [Finite R] [Fintype Rˣ]
    (hR : HasTwoSumProperty R) : ∑ u : Rˣ, (u : R) = 0 := by
  classical
  have : Fintype R := Fintype.ofFinite R
  have hbij : ∑ u : Rˣ, (u : R) = ∑ s ∈ Finset.univ.filter (fun x : R ↦ IsUnit x), s :=
    Finset.sum_bij (fun u _ ↦ (u : R)) (fun u _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, u.isUnit⟩) (fun _ _ _ _ hab ↦ Units.ext hab)
      (fun _ hx ↦ ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hbij]
  exact sum_eq_zero_of_hasTwoSumProperty_of_left_stable hR {x : R | IsUnit x}
    (fun u _ hs ↦ u.isUnit.mul hs)

/-- Artin–Wedderburn decomposition of the semisimplification `R ⧸ Ring.jacobson R` of any finite
ring `R` into `(Fin r → ZMod 2) × R₀`, where `R₀` is a finite ring having `HasTwoSumProperty`. -/
theorem exists_surjective_zmodTwo_pi_decomposition (R : Type u) [Ring R] [Finite R] :
    ∃ (r : ℕ) (R₀ : Type u) (_ : Ring R₀) (_ : Finite R₀),
      HasTwoSumProperty R₀ ∧ Nonempty ((R ⧸ Ring.jacobson R) ≃+* (Fin r → ZMod 2) × R₀) := by
  classical
  obtain ⟨n, D, d, hD, hfinD, hd, ⟨e⟩⟩ := exists_quotient_jacobson_pi_matrix_divisionRing R
  let p : Fin n → Prop := fun i ↦ d i = 1 ∧ Nat.card (D i) = 2
  let e_split := RingEquiv.piEquivPiSubtypeProd p (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i))
  let r := Fintype.card {i : Fin n // p i}
  let e_idx : {i : Fin n // p i} ≃ Fin r := Fintype.equivFin {i : Fin n // p i}
  let e_left : (∀ i : {i : Fin n // p i}, Matrix (Fin (d i.1)) (Fin (d i.1)) (D i.1)) ≃+*
      (Fin r → ZMod 2) :=
    (RingEquiv.piCongrRight fun i ↦ by
      let _ : DivisionRing (D i.1) := hD i.1
      have : Finite (D i.1) := hfinD i.1
      let e2 : D i.1 ≃+* ZMod 2 :=
        (exists_zmod_two_ringEquiv_of_divisionRing (D i.1) i.2.2).some
      exact (finUniqueMatrixEquiv (D i.1) i.2.1).trans e2).trans
        (RingEquiv.piCongrLeft' (fun _ ↦ ZMod 2) e_idx)
  let R₀ := ∀ i : {i : Fin n // ¬ p i}, Matrix (Fin (d i.1)) (Fin (d i.1)) (D i.1)
  have hfinR₀ : Finite R₀ := by
    have : ∀ i : {i : Fin n // ¬ p i}, Finite (Matrix (Fin (d i.1)) (Fin (d i.1)) (D i.1)) :=
      fun i ↦ by
        have : Finite (D i.1) := hfinD i.1
        exact Finite.of_equiv (Fin (d i.1) → Fin (d i.1) → D i.1) (Equiv.refl _)
    exact Pi.finite
  have h2sumR₀ : HasTwoSumProperty R₀ := by
    refine hasTwoSumProperty_pi fun i ↦ ?_
    let _ : DivisionRing (D i.1) := hD i.1
    have : Finite (D i.1) := hfinD i.1
    have hpos : 1 ≤ d i.1 := Nat.pos_of_ne_zero (hd i.1).ne
    rcases eq_or_lt_of_le hpos with h1 | h2
    · exact hasTwoSumProperty_of_ringEquiv (finUniqueMatrixEquiv (D i.1) h1.symm).symm
        (hasTwoSumProperty_divisionRing_of_card_ne_two (D i.1) fun hc ↦ i.2 ⟨h1.symm, hc⟩)
    · exact hasTwoSumProperty_matrix_of_divisionRing (D i.1) h2
  refine ⟨r, R₀, inferInstance, hfinR₀, h2sumR₀, ⟨?_⟩⟩
  exact e.trans (e_split.trans (RingEquiv.prodCongr e_left (RingEquiv.refl R₀)))

private structure ZModTwoDecomp (R : Type u) [Ring R] [Finite R] where
  r : ℕ
  R₀ : Type u
  [instRing : Ring R₀]
  [instFinite : Finite R₀]
  hasTwoSum : HasTwoSumProperty R₀
  equiv : (R ⧸ Ring.jacobson R) ≃+* (Fin r → ZMod 2) × R₀

attribute [local instance] ZModTwoDecomp.instRing ZModTwoDecomp.instFinite

private noncomputable def zmodTwoDecomp (R : Type u) [Ring R] [Finite R] : ZModTwoDecomp R :=
  Classical.choice <|
    let ⟨r, R₀, hRing, hFin, h2sum, ⟨e⟩⟩ := exists_surjective_zmodTwo_pi_decomposition R
    ⟨@ZModTwoDecomp.mk R _ _ r R₀ hRing hFin h2sum e⟩

/-- Number of `ZMod 2` factors in the Artin–Wedderburn decomposition of `R ⧸ Ring.jacobson R`. -/
noncomputable def zmodTwoFactorNum (R : Type u) [Ring R] [Finite R] : ℕ :=
  (zmodTwoDecomp R).r

/-- Canonical projection `R →+* (Fin (zmodTwoFactorNum R) → ZMod 2)` factoring through
`R ⧸ Ring.jacobson R ≃+* 𝔽₂ʳ × R₀`. -/
noncomputable def zmodTwoFactorProj (R : Type u) [Ring R] [Finite R] :
    R →+* (Fin (zmodTwoFactorNum R) → ZMod 2) :=
  (RingHom.fst (Fin (zmodTwoFactorNum R) → ZMod 2) (zmodTwoDecomp R).R₀).comp
    ((zmodTwoDecomp R).equiv.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson R)))

/-- The projection `zmodTwoFactorProj R : R →+* (Fin (zmodTwoFactorNum R) → ZMod 2)` is
surjective. -/
theorem zmodTwoFactorProj_surjective (R : Type u) [Ring R] [Finite R] :
    Function.Surjective (zmodTwoFactorProj R) :=
  Prod.fst_surjective.comp
    ((zmodTwoDecomp R).equiv.surjective.comp Ideal.Quotient.mk_surjective)

/-- An element of a finite ring `R` is a sum of two units if and only if it belongs to
`RingHom.ker (zmodTwoFactorProj R)`. -/
theorem mem_ker_zmodTwoFactorProj_iff_exists_unit_add_unit {R : Type u} [Ring R] [Finite R]
    {x : R} :
    x ∈ RingHom.ker (zmodTwoFactorProj R) ↔ ∃ u v : R, IsUnit u ∧ IsUnit v ∧ u + v = x := by
  let D := zmodTwoDecomp R
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  constructor
  · intro hx
    rw [RingHom.mem_ker] at hx
    change (D.equiv (π x)).1 = 0 at hx
    set p := D.equiv (π x)
    obtain ⟨u₁, u₂, hu₁, hu₂, hu12⟩ := (hasTwoSumProperty_iff D.R₀).mp D.hasTwoSum p.2
    have hunit1 : IsUnit ((1 : Fin (zmodTwoFactorNum R) → ZMod 2), u₁) :=
      Prod.isUnit_iff.mpr ⟨isUnit_one, hu₁⟩
    have hunit2 : IsUnit ((1 : Fin (zmodTwoFactorNum R) → ZMod 2), u₂) :=
      Prod.isUnit_iff.mpr ⟨isUnit_one, hu₂⟩
    have hsum_bar : ((1 : Fin (zmodTwoFactorNum R) → ZMod 2), u₁) + (1, u₂) = p := by
      ext i
      · change (1 : ZMod 2) + 1 = p.1 i
        rw [hx, Pi.zero_apply]
        decide
      · exact hu12
    obtain ⟨v₁, hv₁_eq⟩ := Ideal.Quotient.mk_surjective (D.equiv.symm (1, u₁))
    obtain ⟨v₂, hv₂_eq⟩ := Ideal.Quotient.mk_surjective (D.equiv.symm (1, u₂))
    have hv₁_unit : IsUnit v₁ := (Ring.isUnit_quotient_jacobson_iff (R := R)).mp
      (hv₁_eq ▸ hunit1.map D.equiv.symm)
    have hπv₁v₂ : π (v₁ + v₂) = π x := by
      apply D.equiv.injective
      rw [map_add, hv₁_eq, hv₂_eq, map_add, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply]
      exact hsum_bar
    have hπv₃ : π (x - v₁) = π v₂ := by
      rw [map_sub, ← hπv₁v₂, map_add, add_sub_cancel_left]
    have hv₃_unit : IsUnit (x - v₁) := (Ring.isUnit_quotient_jacobson_iff (R := R)).mp
      (hπv₃ ▸ hv₂_eq ▸ hunit2.map D.equiv.symm)
    exact ⟨v₁, x - v₁, hv₁_unit, hv₃_unit, add_sub_cancel v₁ x⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    rw [RingHom.mem_ker, map_add]
    have hunit_eq_one : ∀ w : Fin (zmodTwoFactorNum R) → ZMod 2, IsUnit w → w = 1 :=
      fun w hw ↦ funext fun i ↦ zmod_two_unit_eq_one (hw.apply i)
    rw [hunit_eq_one _ (hu.map (zmodTwoFactorProj R)),
      hunit_eq_one _ (hv.map (zmodTwoFactorProj R))]
    ext i
    exact (by decide : (1 : ZMod 2) + 1 = 0)

/-- The kernel of `zmodTwoFactorProj R` equals the intersection of the kernels of all ring
homomorphisms `R →+* ZMod 2`, and is therefore canonical. -/
theorem ker_zmodTwoFactorProj_eq_iInf (R : Type u) [Ring R] [Finite R] :
    RingHom.ker (zmodTwoFactorProj R) = ⨅ (ψ : R →+* ZMod 2), RingHom.ker ψ := by
  ext x
  rw [Ideal.mem_iInf]
  constructor
  · intro hx ψ
    obtain ⟨u, v, hu, hv, rfl⟩ := mem_ker_zmodTwoFactorProj_iff_exists_unit_add_unit.mp hx
    rw [RingHom.mem_ker, map_add, zmod_two_unit_eq_one (hu.map ψ),
      zmod_two_unit_eq_one (hv.map ψ)]
    exact (by decide : (1 : ZMod 2) + 1 = 0)
  · intro hx
    rw [RingHom.mem_ker]
    ext i
    have hi := hx ((Pi.evalRingHom (fun _ ↦ ZMod 2) i).comp (zmodTwoFactorProj R))
    simpa [RingHom.mem_ker] using hi

/-- Existential form of the `𝔽₂ʳ` projection characterizing sums of two units in any finite ring
`R`. -/
theorem exists_zmodTwo_quotient_ker_iff (R : Type u) [Ring R] [Finite R] :
    ∃ (r : ℕ) (Φ : R →+* (Fin r → ZMod 2)),
      Function.Surjective Φ ∧
        (∀ x : R, x ∈ RingHom.ker Φ ↔ ∃ u v : R, IsUnit u ∧ IsUnit v ∧ u + v = x) :=
  ⟨zmodTwoFactorNum R, zmodTwoFactorProj R, zmodTwoFactorProj_surjective R,
    fun _ ↦ mem_ker_zmodTwoFactorProj_iff_exists_unit_add_unit⟩

private lemma exists_units_sub_eq_of_mem_ker {R : Type u} [Ring R] [Finite R] {a : R}
    (ha : a ∈ RingHom.ker (zmodTwoFactorProj R)) : ∃ u v : Rˣ, a = (u : R) - (v : R) := by
  obtain ⟨u, v, hu, hv, huv⟩ := mem_ker_zmodTwoFactorProj_iff_exists_unit_add_unit.mp ha
  exact ⟨hu.unit, hv.neg.unit, by rw [hu.unit_spec, hv.neg.unit_spec, sub_neg_eq_add, huv]⟩

/-- For any left-stable subset `S : Set R` under `Rˣ` and any
`a ∈ RingHom.ker (zmodTwoFactorProj R)`, left multiplication by `a` annihilates
`∑ s ∈ Finset.univ.filter (· ∈ S), s`. -/
theorem mul_sum_eq_zero_of_mem_ker_of_left_stable {R : Type u} [Ring R] [Fintype R]
    (S : Set R) [DecidablePred (· ∈ S)] (hS : ∀ u : Rˣ, ∀ s ∈ S, (u : R) * s ∈ S)
    {a : R} (ha : a ∈ RingHom.ker (zmodTwoFactorProj R)) :
    a * ∑ s ∈ Finset.univ.filter (· ∈ S), s = 0 := by
  obtain ⟨u, v, rfl⟩ := exists_units_sub_eq_of_mem_ker ha
  have hT : ∀ w : Rˣ, ∀ s ∈ Finset.univ.filter (· ∈ S), (w : R) * s ∈
      Finset.univ.filter (· ∈ S) := fun w s hs ↦ by
    rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hS w s hs.2⟩
  rw [sub_mul, unit_mul_sum_finset_eq _ hT u, unit_mul_sum_finset_eq _ hT v, sub_self]

/-- For any right-stable subset `S : Set R` under `Rˣ` and any
`a ∈ RingHom.ker (zmodTwoFactorProj R)`, right multiplication by `a` annihilates
`∑ s ∈ Finset.univ.filter (· ∈ S), s`. -/
theorem sum_mul_eq_zero_of_mem_ker_of_right_stable {R : Type u} [Ring R] [Fintype R]
    (S : Set R) [DecidablePred (· ∈ S)] (hS : ∀ u : Rˣ, ∀ s ∈ S, s * (u : R) ∈ S)
    {a : R} (ha : a ∈ RingHom.ker (zmodTwoFactorProj R)) :
    (∑ s ∈ Finset.univ.filter (· ∈ S), s) * a = 0 := by
  obtain ⟨u, v, rfl⟩ := exists_units_sub_eq_of_mem_ker ha
  have hT : ∀ w : Rˣ, ∀ s ∈ Finset.univ.filter (· ∈ S), s * (w : R) ∈
      Finset.univ.filter (· ∈ S) := fun w s hs ↦ by
    rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hS w s hs.2⟩
  rw [mul_sub, sum_finset_mul_unit_eq _ hT u, sum_finset_mul_unit_eq _ hT v, sub_self]

/-- Concrete witness for `mem_ker_zmodTwoFactorProj_iff_exists_unit_add_unit`: over `ZMod 4`,
`¬ HasTwoSumProperty (ZMod 4)`, `∑ u : (ZMod 4)ˣ, (u : ZMod 4) = 0`, and
`2 ∈ RingHom.ker (zmodTwoFactorProj (ZMod 4))`. -/
theorem zmod_four_witness :
    ¬ HasTwoSumProperty (ZMod 4) ∧
      (∑ u : (ZMod 4)ˣ, (u : ZMod 4)) = 0 ∧
      (2 : ZMod 4) ∈ RingHom.ker (zmodTwoFactorProj (ZMod 4)) := by
  have hnot : ¬ HasTwoSumProperty (ZMod 4) := fun h4 ↦
    not_hasTwoSumProperty_zmod_two (hasTwoSumProperty_of_surjective
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
      (ZMod.castHom_surjective (by decide : 2 ∣ 4)) h4)
  have hsum : ∑ u : (ZMod 4)ˣ, (u : ZMod 4) = 0 := by decide
  have hker : (2 : ZMod 4) ∈ RingHom.ker (zmodTwoFactorProj (ZMod 4)) := by
    rw [mem_ker_zmodTwoFactorProj_iff_exists_unit_add_unit]
    exact ⟨1, 1, isUnit_one, isUnit_one, by decide⟩
  exact ⟨hnot, hsum, hker⟩

end UnitSumsAndZModTwoProjection

end Papers.arxiv_2607_00404
