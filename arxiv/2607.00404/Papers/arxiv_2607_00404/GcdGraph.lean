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

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2607_00404.MatrixTwoSum
public import Papers.arxiv_2607_00404.SumOfUnits

import PaperLib.RingTheory.Jacobson.Quotient
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Classification of `T_{Rˣ} ≠ 0`, Connectedness of GCD-Graphs, and Total GCD-Graphs

This module formalizes the second half of Section 2.2 of
`arxiv.tex` under standard Lean axioms: the exact evaluation and
complete classification of finite rings whose sum of units is nonzero, double cosets and the
connectedness theorem for gcd-graphs, and the connectedness equivalence for total gcd-graphs.

## Main declarations

* `sum_units_eq_zero_of_two_ne_zero`, `sum_units_eq_of_char_two_of_card_jacobson_eq_two`,
  `sum_units_eq_of_ringEquiv_zmodTwo_pi`, `sum_units_ne_zero_iff`: explicit evaluation of
  `∑ u : Rˣ, (u : R)` and complete classification of when it is nonzero.
* `doubleCosetSetoid`, `doubleCoset`, `doubleCosetClass`, `idealOfDoubleCoset`,
  `isGcdSet_iff_eq_biUnion_doubleCosetClass`: `Rˣ × Rˣ` double cosets on `R`, well-defined
  principal two-sided ideals on double-coset classes, and decomposition of gcd-sets into unions of
  double cosets.
* `addCayley_gcd_connected_iff_of_ker`, `addCayley_gcd_connected_iff`,
  `addCayley_gcd_connected_iff_iSup`: connectedness criterion for gcd-graphs `Γ(R, S)` via
  `TwoSidedIdeal.span S = ⊤` (or `⨆ c ∈ I, idealOfDoubleCoset c = ⊤`) and connectedness of the
  cube-like projection `Γ(𝔽₂ʳ, Φ(S))`.
* `totalGcdGraph`, `totalGcdGraph_connected_iff_closure_eq_top`,
  `addCayley_connected_tfae_totalGcdGraph`: total gcd-graphs `T(R, S)` and the three-way
  connectedness equivalence with `Γ(R, S)` and additive generation.
* `trivSqZeroExt_zmod_two_witness`, `zmod_two_prod_sum_units_witness`,
  `zmod_two_prod_gcd_graph_witness`: concrete non-vacuity and sharpness witnesses.

## Source correspondence

Corresponds to the second half of Section 2.2 (lines 475–589) of
`arxiv.tex`:
* Classification and explicit calculation of `T_{Rˣ} ≠ 0` (lines 475–518):
  `sum_units_eq_zero_of_two_ne_zero`, `sum_units_eq_of_char_two_of_card_jacobson_eq_two`,
  `sum_units_eq_of_ringEquiv_zmodTwo_pi`, `sum_units_ne_zero_iff`.
* Double cosets and connectedness of gcd-graphs `Γ(R, S)` (lines 519–564): `doubleCosetSetoid`,
  `doubleCoset`, `doubleCosetClass`, `idealOfDoubleCoset`,
  `isGcdSet_iff_eq_biUnion_doubleCosetClass`, `addCayley_gcd_connected_iff`,
  `addCayley_gcd_connected_iff_iSup`.
* Total gcd-graphs `T(R, S)` and connectedness equivalence (lines 566–588): `totalGcdGraph`,
  `totalGcdGraph_connected_iff_closure_eq_top`, `addCayley_connected_tfae_totalGcdGraph`.
-/

universe u

public section

namespace Papers.arxiv_2607_00404

/-! ### 1. Exact Evaluation and Classification of `T_{Rˣ} ≠ 0` -/

section SumOfAllUnits

@[instance_reducible]
private def fin_fun_zmodTwo_units_unique (r : ℕ) : Unique (Fin r → ZMod 2)ˣ :=
  ⟨⟨1⟩, fun u ↦ Units.ext <| funext fun i ↦ zmod_two_unit_eq_one (u.isUnit.apply i)⟩

private lemma odd_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, Nat.odd_mul, ih]

private lemma sum_units_prod {R₁ R₂ : Type*} [Ring R₁] [Fintype R₁ˣ]
    [Ring R₂] [Fintype R₂ˣ] [Fintype (R₁ × R₂)ˣ] :
    ∑ u : (R₁ × R₂)ˣ, (u : R₁ × R₂) =
      ((Nat.card R₂ˣ) • ∑ u₁ : R₁ˣ, (u₁ : R₁), (Nat.card R₁ˣ) • ∑ u₂ : R₂ˣ, (u₂ : R₂)) := by
  have heq : ∑ u : (R₁ × R₂)ˣ, (u : R₁ × R₂) =
      ∑ p : R₁ˣ × R₂ˣ, ((p.1 : R₁), (p.2 : R₂)) :=
    Fintype.sum_equiv (MulEquiv.prodUnits (M := R₁) (N := R₂)).toEquiv
      (fun u ↦ (u : R₁ × R₂)) (fun p ↦ ((p.1 : R₁), (p.2 : R₂))) (fun _ ↦ rfl)
  rw [heq, Fintype.sum_prod_type]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    simp_rw [Prod.fst_sum]
    simp [Finset.sum_const, Nat.card_eq_fintype_card, Finset.smul_sum]
  · rw [Prod.snd_sum]
    simp_rw [Prod.snd_sum]
    rw [Finset.sum_comm]
    simp [Finset.sum_const, Nat.card_eq_fintype_card, Finset.smul_sum]

private lemma sum_units_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Fintype (A i)ˣ] [Fintype (∀ i, A i)ˣ]
    (i : ι) :
    (∑ u : (∀ j, A j)ˣ, (u : ∀ j, A j)) i =
      (∏ j ∈ Finset.univ.erase i, Nat.card (A j)ˣ) • ∑ u : (A i)ˣ, (u : A i) := by
  classical
  have : Fintype (∀ j, (A j)ˣ) := inferInstance
  have heq : (∑ u : (∀ j, A j)ˣ, (u : ∀ j, A j)) i =
      ∑ u : (∀ j, (A j)ˣ), (u i : A i) := by
    rw [Finset.sum_apply]
    exact Fintype.sum_equiv (MulEquiv.piUnits (M := A)).toEquiv
      (fun u ↦ (u : ∀ j, A j) i) (fun u ↦ (u i : A i)) (fun _ ↦ rfl)
  rw [heq, ← Finset.sum_fiberwise (Finset.univ : Finset (∀ j, (A j)ˣ)) (fun u ↦ u i)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ui _ ↦ ?_
  have hconst : ∑ u ∈ Finset.univ.filter (fun u : ∀ j, (A j)ˣ ↦ u i = ui), (u i : A i) =
      ∑ _u ∈ Finset.univ.filter (fun u : ∀ j, (A j)ˣ ↦ u i = ui), (ui : A i) :=
    Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
  rw [hconst, Finset.sum_const]
  congr 1
  let equivFiber : {u : ∀ j, (A j)ˣ // u i = ui} ≃ ∀ j : {j : ι // j ≠ i}, (A j.1)ˣ :=
    { toFun := fun ⟨u, _⟩ j ↦ u j.1
      invFun := fun v ↦ ⟨fun j ↦ if h : j = i then h ▸ ui else v ⟨j, h⟩, by simp⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        ext j
        by_cases h : j = i
        · subst h; simp [hu]
        · simp [h]
      right_inv := fun v ↦ by ext ⟨j, hj⟩; simp [hj] }
  have hcard1 : (Finset.univ.filter (fun u : ∀ j, (A j)ˣ ↦ u i = ui)).card =
      Nat.card (∀ j : {j : ι // j ≠ i}, (A j.1)ˣ) := by
    rw [← Fintype.card_subtype (fun u : ∀ j, (A j)ˣ ↦ u i = ui), Nat.card_eq_fintype_card]
    exact Fintype.card_congr equivFiber
  rw [hcard1, Nat.card_pi]
  let equivSubtype : Finset.univ.erase i ≃ {j : ι // j ≠ i} :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  symm
  rw [← Finset.prod_coe_sort (Finset.univ.erase i) (fun j ↦ Nat.card (A j)ˣ)]
  exact Fintype.prod_equiv equivSubtype _ _ (fun _ ↦ rfl)

private lemma sum_fintype_of_invol_add_const {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (f : ι → M) (τ : ι → ι) (c : M) (hτ_invol : ∀ x, τ (τ x) = x) (hτ_ne : ∀ x, τ x ≠ x)
    (hsum : ∀ x, f x + f (τ x) = c) :
    ∑ x : ι, f x = (Fintype.card ι / 2) • c := by
  classical
  let s : Setoid ι :=
    { r := fun x y ↦ x = y ∨ x = τ y
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun {x y} h ↦ h.elim (fun h' ↦ Or.inl h'.symm)
            (fun h' ↦ Or.inr (by rw [h', hτ_invol]))
          trans := fun {x y z} h1 h2 ↦ by
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (hτ_invol _) } }
  have hfilt_eq : ∀ a : ι, Finset.univ.filter (fun x : ι ↦ Quotient.mk s x = Quotient.mk s a) =
      {a, τ a} := fun a ↦ by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq, Finset.mem_insert,
      Finset.mem_singleton]
    exact Iff.rfl
  have hq_card : 2 * Fintype.card (Quotient s) = Fintype.card ι := by
    have hsum_two : Fintype.card ι = ∑ q : Quotient s,
        (Finset.univ.filter (fun x : ι ↦ Quotient.mk s x = q)).card := by
      rw [← Finset.card_univ]
      simpa [Finset.sum_const, smul_eq_mul, mul_one] using
        (Finset.sum_fiberwise (Finset.univ : Finset ι) (Quotient.mk s) (fun _ ↦ (1 : ℕ))).symm
    have hpair : ∀ q : Quotient s,
        (Finset.univ.filter (fun x : ι ↦ Quotient.mk s x = q)).card = 2 := fun q ↦ by
      induction q using Quotient.inductionOn with
      | h a => rw [hfilt_eq a, Finset.card_pair (hτ_ne a).symm]
    rw [hsum_two]
    simp [hpair, mul_comm]
  have hdiv2 : Fintype.card ι / 2 = Fintype.card (Quotient s) := by omega
  rw [hdiv2, ← Finset.sum_fiberwise (Finset.univ : Finset ι) (Quotient.mk s)]
  calc
    ∑ q : Quotient s, ∑ x ∈ Finset.univ.filter (fun x : ι ↦ Quotient.mk s x = q), f x
        = ∑ _q : Quotient s, c := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn with
      | h a => rw [hfilt_eq a, Finset.sum_pair (hτ_ne a).symm, hsum a]
    _ = (Fintype.card (Quotient s)) • c := by simp [Finset.sum_const]

/-- In any ring `R` with finitely many units where `(2 : R) ≠ 0`, pairing each unit `u` with `-u`
shows that `∑ u : Rˣ, (u : R) = 0`. -/
theorem sum_units_eq_zero_of_two_ne_zero {R : Type*} [Ring R] [Fintype Rˣ]
    (h2 : (2 : R) ≠ 0) : ∑ u : Rˣ, (u : R) = 0 := by
  have hne : ∀ u : Rˣ, -u ≠ u := fun u h ↦ by
    have hval : (u : R) = -(u : R) := (congrArg Units.val h).symm
    have h2u : (2 : R) * (u : R) = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hval
    apply h2
    calc (2 : R) = ((2 : R) * (u : R)) * (↑u⁻¹ : R) := by rw [mul_assoc, u.mul_inv, mul_one]
      _ = 0 := by rw [h2u, zero_mul]
  rw [sum_fintype_of_invol_add_const (fun u : Rˣ ↦ (u : R)) (fun u ↦ -u) 0
    (fun u ↦ neg_neg u) hne (fun u ↦ by simp), smul_zero]

private lemma natCard_zmodTwo_pow {A : Type*} [AddCommGroup A] [Finite A]
    (h2 : ∀ x : A, x + x = 0) : ∃ k : ℕ, Nat.card A = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Multiplicative A) :=
    isPGroup_iff_pow_pow_eq_one.mpr fun g ↦
      ⟨1, by rw [pow_one, ← ofAdd_toAdd g, ← ofAdd_nsmul, two_nsmul, h2, ofAdd_zero]⟩
  have hcard : Nat.card (Multiplicative A) = Nat.card A := Nat.card_congr Multiplicative.toAdd
  simpa [hcard] using IsPGroup.iff_card.mp hp

private lemma char_two_odd_card_units {F : Type*} [Field F] [Finite F] (hchar : CharP F 2) :
    Odd (Nat.card Fˣ) := by
  obtain ⟨k, hk⟩ := natCard_zmodTwo_pow (A := F) (fun x ↦ @CharTwo.add_self_eq_zero F _ hchar x)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero] at hk
    have hlt : 1 < Nat.card F := Finite.one_lt_card
    omega
  have hq_even : Even (Nat.card F) := by
    rw [hk]; exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  rw [Nat.card_units]
  obtain ⟨m, hm⟩ := hq_even
  have hm_pos : 1 ≤ m := by have hlt : 1 < Nat.card F := Finite.one_lt_card; omega
  exact ⟨m - 1, by omega⟩

private lemma card_units_quotient_jacobson_mul {R : Type*} [Ring R] :
    Nat.card Rˣ = Nat.card (Ring.jacobson R) * Nat.card (R ⧸ Ring.jacobson R)ˣ := by
  classical
  let J := Ring.jacobson R
  let π := Ideal.Quotient.mk J
  let φ : Rˣ →* (R ⧸ J)ˣ := Units.map π.toMonoidHom
  have hsurj : Function.Surjective φ := fun ubar ↦ by
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (ubar : R ⧸ J)
    have hunit : IsUnit u := (Ring.isUnit_quotient_jacobson_iff (R := R)).mp (hu ▸ ubar.isUnit)
    exact ⟨hunit.unit, Units.ext hu⟩
  have hker_card : Nat.card φ.ker = Nat.card J := by
    let e_ker : φ.ker ≃ J :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨(u : R) - 1, by
          have hπ : π (u : R) = 1 := congrArg Units.val hu
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hπ, map_one, sub_self]⟩
        invFun := fun ⟨m, hm⟩ ↦ by
          have hm_unit : IsUnit (1 + m) := by
            simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hm) 1
          refine ⟨hm_unit.unit, ?_⟩
          apply Units.ext
          change π (1 + m) = 1
          rw [map_add, map_one, (Ideal.Quotient.eq_zero_iff_mem).mpr hm, add_zero]
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext (by simp))
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }
    exact Nat.card_congr e_ker
  have hmul : Nat.card φ.ker * φ.ker.index = Nat.card Rˣ := Subgroup.card_mul_index φ.ker
  have hidx : φ.ker.index = Nat.card (R ⧸ J)ˣ := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  rw [← hmul, hker_card, hidx]

private lemma even_card_matrix_units_of_divisionRing (D : Type*) [DivisionRing D] [Finite D]
    (h2 : (2 : D) = 0) {n : ℕ} (hn : 2 ≤ n) : Even (Nat.card (Matrix (Fin n) (Fin n) D)ˣ) := by
  let _ : Field D := littleWedderburn D
  have : Fintype D := Fintype.ofFinite D
  have : CharP D 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have hq : Even (Fintype.card D) := by
    obtain ⟨k, hk⟩ := natCard_zmodTwo_pow (A := D) (fun x ↦ CharTwo.add_self_eq_zero x)
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero] at hk
      have hlt : 1 < Nat.card D := Finite.one_lt_card
      omega
    rw [← Nat.card_eq_fintype_card, hk]
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have heq : Nat.card (Matrix (Fin n) (Fin n) D)ˣ =
      ∏ i : Fin n, (Fintype.card D ^ n - Fintype.card D ^ (i : ℕ)) :=
    Matrix.card_GL_field (𝔽 := D) n
  rw [heq]
  have h1mem : (⟨1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hdvd_term : 2 ∣ Fintype.card D ^ n - Fintype.card D ^ ((⟨1, by omega⟩ : Fin n) : ℕ) :=
    Nat.dvd_sub (dvd_pow (even_iff_two_dvd.mp hq) (by omega))
      (by simpa using even_iff_two_dvd.mp hq)
  exact even_iff_two_dvd.mpr (dvd_trans hdvd_term (Finset.dvd_prod_of_mem _ h1mem))

private lemma sum_units_char_two_of_mem_jacobson_ne_zero {R : Type*} [Ring R] [Fintype Rˣ]
    (h2 : (2 : R) = 0) {e : R} (heJ : e ∈ Ring.jacobson R) (he0 : e ≠ 0) :
    ∑ u : Rˣ, (u : R) = (Nat.card Rˣ / 2) • e := by
  have hdouble : ∀ x : R, x + x = 0 := fun x ↦ by rw [← two_mul, h2, zero_mul]
  let addE : Rˣ → Rˣ := fun u ↦
    have hu : IsUnit ((u : R) + e) := by
      refine (Ring.isUnit_quotient_jacobson_iff (R := R)).mp ?_
      have hπ : Ideal.Quotient.mk (Ring.jacobson R) ((u : R) + e) =
          Ideal.Quotient.mk (Ring.jacobson R) (u : R) := by
        rw [map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr heJ, add_zero]
      exact hπ ▸ u.isUnit.map (Ideal.Quotient.mk (Ring.jacobson R))
    hu.unit
  have haddE_val : ∀ u : Rˣ, (addE u : R) = (u : R) + e := fun _ ↦ rfl
  have haddE_invol : ∀ u : Rˣ, addE (addE u) = u := fun u ↦ by
    apply Units.ext; rw [haddE_val, haddE_val, add_assoc, hdouble e, add_zero]
  have haddE_ne : ∀ u : Rˣ, addE u ≠ u := fun u h ↦ by
    have hval : (u : R) + e = (u : R) := congrArg Units.val h
    exact he0 (by simpa using congrArg (fun x ↦ -(u : R) + x) hval)
  rw [Nat.card_eq_fintype_card]
  exact sum_fintype_of_invol_add_const (fun u : Rˣ ↦ (u : R)) addE e haddE_invol haddE_ne
    fun u ↦ by rw [haddE_val, ← add_assoc, hdouble, zero_add]

/-- Explicit value in Case (1) of `sum_units_ne_zero_iff`: when `(2 : R) = 0`,
`Nat.card (Ring.jacobson R) = 2`, and `R ⧸ Ring.jacobson R` is isomorphic to a finite product of
finite fields of characteristic `2`, the sum of all units equals the unique nonzero element `e` of
`Ring.jacobson R`. -/
theorem sum_units_eq_of_char_two_of_card_jacobson_eq_two {R : Type u} [Ring R] [Fintype Rˣ]
    (h2 : (2 : R) = 0) (hJ : Nat.card (Ring.jacobson R) = 2)
    {d : ℕ} {F : Fin d → Type u} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    (hchar : ∀ i, CharP (F i) 2) (eIso : (R ⧸ Ring.jacobson R) ≃+* ∀ i, F i)
    {e : R} (heJ : e ∈ Ring.jacobson R) (he0 : e ≠ 0) :
    ∑ u : Rˣ, (u : R) = e := by
  have hdouble : ∀ x : R, x + x = 0 := fun x ↦ by rw [← two_mul, h2, zero_mul]
  rw [sum_units_char_two_of_mem_jacobson_ne_zero h2 heJ he0]
  have hcard_Q : Odd (Nat.card (R ⧸ Ring.jacobson R)ˣ) := by
    have heq : Nat.card (R ⧸ Ring.jacobson R)ˣ = ∏ i : Fin d, Nat.card (F i)ˣ := by
      rw [Nat.card_congr (Units.mapEquiv eIso.toMulEquiv).toEquiv,
        Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi]
    rw [heq, odd_prod_iff]
    exact fun i _ ↦ char_two_odd_card_units (hchar i)
  have hcard_div : Nat.card Rˣ / 2 = Nat.card (R ⧸ Ring.jacobson R)ˣ := by
    have hc := card_units_quotient_jacobson_mul (R := R)
    rw [hJ] at hc
    omega
  rw [hcard_div]
  obtain ⟨m, hm⟩ := hcard_Q
  rw [hm, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, hdouble, smul_zero, zero_add]

/-- Explicit value in Case (2) of `sum_units_ne_zero_iff`: when
`e : R ≃+* ((Fin r → ZMod 2) × ∀ i : Fin t, F i)` with finite fields `F i` of characteristic `2`
and cardinality `> 2`, the sum of all units equals `e.symm (1, 0)`. -/
theorem sum_units_eq_of_ringEquiv_zmodTwo_pi {R : Type u} [Ring R] [Fintype Rˣ]
    {r t : ℕ} {F : Fin t → Type u} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    (hchar : ∀ i, CharP (F i) 2) (hgt : ∀ i, 2 < Nat.card (F i))
    (e : R ≃+* ((Fin r → ZMod 2) × ∀ i, F i)) :
    ∑ u : Rˣ, (u : R) = e.symm (1, 0) := by
  classical
  let R₁ := Fin r → ZMod 2
  let R₂ := ∀ i : Fin t, F i
  have : Fintype R₁ˣ := inferInstance
  have : Finite R₂ := Pi.finite
  have : Fintype R₂ˣ := Fintype.ofFinite R₂ˣ
  have : Fintype (R₁ × R₂)ˣ := Fintype.ofFinite (R₁ × R₂)ˣ
  have hsum_equiv : ∑ u : Rˣ, (u : R) = e.symm (∑ u : (R₁ × R₂)ˣ, (u : R₁ × R₂)) := by
    apply e.injective
    rw [e.apply_symm_apply, map_sum]
    exact Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv).toEquiv
      (fun u ↦ e (u : R)) (fun u ↦ (u : R₁ × R₂)) (fun _ ↦ rfl)
  rw [hsum_equiv, sum_units_prod]
  let _ : Unique R₁ˣ := fin_fun_zmodTwo_units_unique r
  have h1_card : Nat.card R₁ˣ = 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  have h1_sum : ∑ u : R₁ˣ, (u : R₁) = 1 := by rw [Fintype.sum_unique]; rfl
  have h2_sum : ∑ u : R₂ˣ, (u : R₂) = 0 :=
    sum_units_eq_zero_of_hasTwoSumProperty
      (hasTwoSumProperty_pi fun i ↦ hasTwoSumProperty_of_field (hgt i).ne')
  have h2_card_odd : Odd (Nat.card R₂ˣ) := by
    rw [Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi, odd_prod_iff]
    exact fun i _ ↦ char_two_odd_card_units (hchar i)
  rw [h1_card, h1_sum, h2_sum, smul_zero]
  obtain ⟨m, hm⟩ := h2_card_odd
  have h2R1 : 2 • (1 : R₁) = 0 := funext fun _ ↦ (by decide : 2 • (1 : ZMod 2) = 0)
  have h1_nsmul : (Nat.card R₂ˣ) • (1 : R₁) = 1 := by
    rw [hm, add_nsmul, mul_nsmul, h2R1, smul_zero, zero_add, one_nsmul]
  rw [h1_nsmul]

/-- Complete classification of when `∑ u : Rˣ, (u : R) ≠ 0` in a finite nontrivial ring `R`. -/
theorem sum_units_ne_zero_iff (R : Type u) [Ring R] [Finite R] [Nontrivial R] [Fintype Rˣ] :
    ∑ u : Rˣ, (u : R) ≠ 0 ↔
      ((2 : R) = 0 ∧ Nat.card (Ring.jacobson R) = 2 ∧
        ∃ (d : ℕ) (F : Fin d → Type u) (_ : ∀ i, Field (F i)) (_ : ∀ i, Finite (F i)),
          (∀ i, CharP (F i) 2) ∧ Nonempty ((R ⧸ Ring.jacobson R) ≃+* ∀ i, F i)) ∨
      (Ring.jacobson R = ⊥ ∧
        ∃ (r t : ℕ) (_ : 1 ≤ r) (F : Fin t → Type u) (_ : ∀ i, Field (F i))
          (_ : ∀ i, Finite (F i)),
          (∀ i, CharP (F i) 2 ∧ 2 < Nat.card (F i)) ∧
          Nonempty (R ≃+* ((Fin r → ZMod 2) × ∀ i, F i))) := by
  classical
  constructor
  · intro hne
    have h2 : (2 : R) = 0 := by
      by_contra h2ne; exact hne (sum_units_eq_zero_of_two_ne_zero h2ne)
    have : CharP R 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    have hdouble : ∀ x : R, x + x = 0 := fun x ↦ CharTwo.add_self_eq_zero x
    obtain ⟨n, D, d, hD, hfinD, hd, ⟨e⟩⟩ := exists_quotient_jacobson_pi_matrix_divisionRing R
    have hcharD : ∀ i, @OfNat.ofNat (D i) 2 instOfNatAtLeastTwo = (0 : D i) := fun i ↦ by
      let _ : DivisionRing (D i) := hD i
      let πi : R →+* Matrix (Fin (d i)) (Fin (d i)) (D i) :=
        (Pi.evalRingHom (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) (D j)) i).comp
          (e.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson R)))
      have h2M : (1 + 1 : Matrix (Fin (d i)) (Fin (d i)) (D i)) = 0 := by
        rw [one_add_one_eq_two, ← map_ofNat πi 2, h2, map_zero]
      have : NeZero (d i) := hd i
      have h00 := congrArg (fun M : Matrix (Fin (d i)) (Fin (d i)) (D i) ↦ M 0 0) h2M
      rw [← one_add_one_eq_two]
      simpa using h00
    by_cases hJ : Ring.jacobson R = ⊥
    · right
      refine ⟨hJ, ?_⟩
      let eR : R ≃+* (R ⧸ Ring.jacobson R) :=
        (RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq hJ.symm)
      let eRM : R ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i) := eR.trans e
      let A := fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i)
      have : ∀ i, Fintype (A i)ˣ := fun i ↦
        have : Finite (D i) := hfinD i
        have : Finite (A i) := Finite.of_equiv (Fin (d i) → Fin (d i) → D i) (Equiv.refl _)
        Fintype.ofFinite (A i)ˣ
      have : Fintype (∀ i, A i)ˣ :=
        have : ∀ i, Finite (A i) := fun i ↦
          have : Finite (D i) := hfinD i
          Finite.of_equiv (Fin (d i) → Fin (d i) → D i) (Equiv.refl _)
        Fintype.ofFinite (∀ i, A i)ˣ
      have hall_one : ∀ i : Fin n, d i = 1 := fun i ↦ by
        by_contra hne1
        have hpos : 1 ≤ d i := Nat.pos_of_ne_zero (hd i).ne
        have hge2 : 2 ≤ d i := by omega
        have hsum_zero : ∑ u : (∀ j, A j)ˣ, (u : ∀ j, A j) = 0 := by
          funext j
          rw [sum_units_pi_apply]
          by_cases hj : j = i
          · subst hj
            have h2sumAi : HasTwoSumProperty (A j) :=
              @hasTwoSumProperty_matrix_of_divisionRing (D j) (hD j) (hfinD j) (d j) hge2
            rw [sum_units_eq_zero_of_hasTwoSumProperty
              (hR := h2sumAi) (R := A j), smul_zero]
            rfl
          · have himem : i ∈ Finset.univ.erase j :=
              Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩
            have heven_i : Even (Nat.card (A i)ˣ) :=
              @even_card_matrix_units_of_divisionRing (D i) (hD i) (hfinD i) (hcharD i) (d i) hge2
            obtain ⟨m, hm⟩ := even_iff_two_dvd.mpr
              (dvd_trans (even_iff_two_dvd.mp heven_i)
                (Finset.dvd_prod_of_mem (fun k ↦ Nat.card (A k)ˣ) himem))
            have h2Aj : ∀ x : A j, x + x = 0 := fun x ↦ by
              let _ : DivisionRing (D j) := hD j
              refine Matrix.ext fun a b ↦ ?_
              change x a b + x a b = 0
              rw [← two_mul, hcharD j, zero_mul]
            rw [hm, add_nsmul, h2Aj]
            rfl
        apply hne
        apply eRM.injective
        rw [map_zero, map_sum]
        have heq : ∑ u : Rˣ, eRM (u : R) = ∑ u : (∀ j, A j)ˣ, (u : ∀ j, A j) :=
          Fintype.sum_equiv (Units.mapEquiv eRM.toMulEquiv).toEquiv
            (fun u ↦ eRM (u : R)) (fun u ↦ (u : ∀ j, A j)) (fun _ ↦ rfl)
        rw [heq, hsum_zero]
      let eRD : R ≃+* ∀ i : Fin n, D i :=
        eRM.trans (RingEquiv.piCongrRight fun i ↦ finUniqueMatrixEquiv (D i) (hall_one i))
      let p : Fin n → Prop := fun i ↦ Nat.card (D i) = 2
      let e_split := RingEquiv.piEquivPiSubtypeProd p D
      let r := Fintype.card {i : Fin n // p i}
      let t := Fintype.card {i : Fin n // ¬ p i}
      have hr_pos : 1 ≤ r := by
        by_contra hr0
        have hr0' : r = 0 := by omega
        have : IsEmpty {i : Fin n // p i} := Fintype.card_eq_zero_iff.mp hr0'
        have h2sum_right : HasTwoSumProperty (∀ i : {i : Fin n // ¬ p i}, D i.1) :=
          hasTwoSumProperty_pi fun i ↦
            @hasTwoSumProperty_divisionRing_of_card_ne_two (D i.1) (hD i.1) (hfinD i.1) i.2
        have h2sum_all : HasTwoSumProperty ((∀ i : {i : Fin n // p i}, D i.1) ×
            ∀ i : {i : Fin n // ¬ p i}, D i.1) :=
          (HasNSumProperty.prod (hasTwoSumProperty_of_subsingleton _) h2sum_right).mono
            fun ⟨_, _⟩ ⟨ha, hb⟩ ↦ Prod.isUnit_iff.mpr ⟨ha, hb⟩
        exact hne (sum_units_eq_zero_of_hasTwoSumProperty
          (hasTwoSumProperty_of_ringEquiv (eRD.trans e_split).symm h2sum_all))
      let e_idxL : {i : Fin n // p i} ≃ Fin r := Fintype.equivFin _
      let e_idxR : {i : Fin n // ¬ p i} ≃ Fin t := Fintype.equivFin _
      let e_left : (∀ i : {i : Fin n // p i}, D i.1) ≃+* (Fin r → ZMod 2) :=
        (RingEquiv.piCongrRight fun i ↦
          (@exists_zmod_two_ringEquiv_of_divisionRing
            (D i.1) (hD i.1) (hfinD i.1) i.2).some).trans
          (RingEquiv.piCongrLeft' (fun _ ↦ ZMod 2) e_idxL)
      let F' : Fin t → Type u := fun j ↦ D (e_idxR.symm j).1
      let hF'_field : ∀ j, Field (F' j) := fun j ↦
        @littleWedderburn (D (e_idxR.symm j).1) (hD _) (hfinD _)
      have hF'_fin : ∀ j, Finite (F' j) := fun j ↦ hfinD _
      have hF'_char_gt : ∀ j, @CharP (F' j) (hF'_field j).toAddMonoidWithOne 2 ∧
          2 < Nat.card (F' j) := fun j ↦ by
        let _ := hF'_field j
        have := hF'_fin j
        have hchar_j : CharP (F' j) 2 :=
          CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (hcharD _)
        have hne2 : Nat.card (F' j) ≠ 2 := (e_idxR.symm j).2
        have hgt1 : 1 < Nat.card (F' j) := Finite.one_lt_card
        exact ⟨hchar_j, by omega⟩
      let _ : ∀ j, Field (F' j) := hF'_field
      let e_right : (∀ i : {i : Fin n // ¬ p i}, D i.1) ≃+* (∀ j : Fin t, F' j) :=
        RingEquiv.piCongrLeft' (fun i ↦ D i.1) e_idxR
      exact ⟨r, t, hr_pos, F', hF'_field, hF'_fin, hF'_char_gt,
        ⟨eRD.trans (e_split.trans (RingEquiv.prodCongr e_left e_right))⟩⟩
    · left
      obtain ⟨eJ, heJ_mem, heJ_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      have hsum_val := sum_units_char_two_of_mem_jacobson_ne_zero h2 heJ_mem heJ_ne0
      rw [hsum_val] at hne
      have hdiv2_odd : Odd (Nat.card Rˣ / 2) := by
        by_contra hnot
        rw [Nat.not_odd_iff_even] at hnot
        obtain ⟨m, hm⟩ := hnot
        apply hne
        rw [hm, ← two_mul, mul_nsmul, two_nsmul, hdouble, smul_zero]
      obtain ⟨k, hk⟩ := natCard_zmodTwo_pow (A := Ring.jacobson R) fun ⟨x, _⟩ ↦
        Subtype.ext (hdouble x)
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', pow_zero] at hk
        have : Nontrivial (Ring.jacobson R) :=
          ⟨⟨⟨0, (Ring.jacobson R).zero_mem⟩, ⟨eJ, heJ_mem⟩, fun h ↦
            heJ_ne0 (congrArg Subtype.val h).symm⟩⟩
        have h1lt : 1 < Nat.card (Ring.jacobson R) := Finite.one_lt_card
        omega
      have hk1 : k = 1 := by
        by_contra hkne1
        have hk2 : 2 ≤ k := by omega
        have hdvd4 : 4 ∣ Nat.card (Ring.jacobson R) := by
          rw [hk]; exact dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 hk2)
        have hmul := card_units_quotient_jacobson_mul (R := R)
        obtain ⟨m, hm⟩ := hdvd4
        have heven : Even (Nat.card Rˣ / 2) := by
          refine ⟨m * Nat.card (R ⧸ Ring.jacobson R)ˣ, ?_⟩
          have hcardR : Nat.card Rˣ = 2 * (2 * (m * Nat.card (R ⧸ Ring.jacobson R)ˣ)) := by
            rw [hmul, hm]; ring
          omega
        exact (Nat.not_even_iff_odd.mpr hdiv2_odd) heven
      have hcardJ2 : Nat.card (Ring.jacobson R) = 2 := by rw [hk, hk1, pow_one]
      have hQ_odd : Odd (Nat.card (R ⧸ Ring.jacobson R)ˣ) := by
        have hmul := card_units_quotient_jacobson_mul (R := R)
        rw [hcardJ2] at hmul
        have hdiv : Nat.card Rˣ / 2 = Nat.card (R ⧸ Ring.jacobson R)ˣ := by omega
        rwa [← hdiv]
      have hall_one : ∀ i : Fin n, d i = 1 := fun i ↦ by
        by_contra hne1
        have hpos : 1 ≤ d i := Nat.pos_of_ne_zero (hd i).ne
        have hge2 : 2 ≤ d i := by omega
        have heven_i : Even (Nat.card (Matrix (Fin (d i)) (Fin (d i)) (D i))ˣ) :=
          @even_card_matrix_units_of_divisionRing (D i) (hD i) (hfinD i) (hcharD i) (d i) hge2
        have hprod : Nat.card (R ⧸ Ring.jacobson R)ˣ =
            ∏ j : Fin n, Nat.card (Matrix (Fin (d j)) (Fin (d j)) (D j))ˣ := by
          rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv,
            Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi]
        have heven_Q : Even (Nat.card (R ⧸ Ring.jacobson R)ˣ) := by
          rw [hprod]
          exact even_iff_two_dvd.mpr
            (dvd_trans (even_iff_two_dvd.mp heven_i)
              (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
        exact (Nat.not_even_iff_odd.mpr hQ_odd) heven_Q
      let hF_field : ∀ i, Field (D i) := fun i ↦ @littleWedderburn (D i) (hD i) (hfinD i)
      let _ : ∀ i, Field (D i) := hF_field
      have hF_char : ∀ i, CharP (D i) 2 := fun i ↦
        CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (hcharD i)
      let eQD : (R ⧸ Ring.jacobson R) ≃+* ∀ i : Fin n, D i :=
        e.trans (RingEquiv.piCongrRight fun i ↦ finUniqueMatrixEquiv (D i) (hall_one i))
      exact ⟨h2, hcardJ2, n, D, hF_field, hfinD, hF_char, ⟨eQD⟩⟩
  · rintro (⟨h2, hcardJ2, d, F, hF_field, hF_fin, hF_char, ⟨eIso⟩⟩ |
        ⟨_, r, t, hr, F, hF_field, hF_fin, hF_char_gt, ⟨eIso⟩⟩)
    · have h1lt : 1 < Nat.card (Ring.jacobson R) := by omega
      have : Nontrivial (Ring.jacobson R) := Finite.one_lt_card_iff_nontrivial.mp h1lt
      obtain ⟨⟨e, heJ⟩, he_ne⟩ := exists_ne (0 : Ring.jacobson R)
      have he0 : e ≠ 0 := fun h ↦ he_ne (Subtype.ext h)
      rw [sum_units_eq_of_char_two_of_card_jacobson_eq_two h2 hcardJ2 hF_char eIso heJ he0]
      exact he0
    · rw [sum_units_eq_of_ringEquiv_zmodTwo_pi (fun i ↦ (hF_char_gt i).1)
        (fun i ↦ (hF_char_gt i).2) eIso]
      intro hzero
      have h10 : ((1 : Fin r → ZMod 2), (0 : ∀ i : Fin t, F i)) = 0 := by
        apply eIso.symm.injective; simpa using hzero
      have h0_eq : (1 : ZMod 2) = 0 := congrFun (congrArg Prod.fst h10) ⟨0, hr⟩
      exact (by decide : (1 : ZMod 2) ≠ 0) h0_eq

end SumOfAllUnits

/-! ### 2. Double Cosets, Connectedness of GCD-Graphs, and Total GCD-Graphs -/

section GcdGraphsAndTotalGcdGraphs

/-- The double-coset equivalence relation on `R` induced by left and right multiplication by
`Rˣ`. -/
def doubleCosetSetoid (R : Type*) [Ring R] : Setoid R where
  r x y := ∃ u v : Rˣ, (u : R) * x * (v : R) = y
  iseqv :=
    { refl := fun x ↦ ⟨1, 1, by simp⟩
      symm := fun ⟨u, v, huv⟩ ↦ ⟨u⁻¹, v⁻¹, by rw [← huv]; simp [mul_assoc]⟩
      trans := fun ⟨u₁, v₁, h1⟩ ⟨u₂, v₂, h2⟩ ↦ ⟨u₂ * u₁, v₁ * v₂, by
        rw [← h2, ← h1]; simp [mul_assoc]⟩ }

/-- Characterization of the relation in `doubleCosetSetoid R`. -/
@[simp, grind =]
theorem doubleCosetSetoid_rel {R : Type*} [Ring R] {x y : R} :
    (doubleCosetSetoid R).r x y ↔ ∃ u v : Rˣ, (u : R) * x * (v : R) = y := by
  rfl

/-- Quotient equality characterization for `doubleCosetSetoid R`. -/
theorem quotient_mk_doubleCosetSetoid_eq_iff {R : Type*} [Ring R] {x y : R} :
    Quotient.mk (doubleCosetSetoid R) x = Quotient.mk (doubleCosetSetoid R) y ↔
      ∃ u v : Rˣ, (u : R) * x * (v : R) = y := by
  exact Quotient.eq

/-- The double coset `Rˣ * x * Rˣ` of `x : R`. -/
def doubleCoset {R : Type*} [Ring R] (x : R) : Set R :=
  {y : R | ∃ u v : Rˣ, (u : R) * x * (v : R) = y}

/-- Definitional unfolding of `doubleCoset`. -/
theorem doubleCoset_def {R : Type*} [Ring R] (x : R) :
    doubleCoset x = {y : R | ∃ u v : Rˣ, (u : R) * x * (v : R) = y} := by
  rfl

/-- Membership characterization for `doubleCoset`. -/
@[simp, grind =]
theorem mem_doubleCoset_iff {R : Type*} [Ring R] {x y : R} :
    y ∈ doubleCoset x ↔ ∃ u v : Rˣ, (u : R) * x * (v : R) = y := by
  rfl

/-- The orbit subset corresponding to a double-coset equivalence class `c`. -/
def doubleCosetClass {R : Type*} [Ring R] (c : Quotient (doubleCosetSetoid R)) : Set R :=
  {x : R | Quotient.mk (doubleCosetSetoid R) x = c}

/-- Definitional unfolding of `doubleCosetClass`. -/
theorem doubleCosetClass_def {R : Type*} [Ring R] (c : Quotient (doubleCosetSetoid R)) :
    doubleCosetClass c = {x : R | Quotient.mk (doubleCosetSetoid R) x = c} := by
  rfl

/-- Membership characterization for `doubleCosetClass`. -/
@[simp, grind =]
theorem mem_doubleCosetClass_iff {R : Type*} [Ring R] {c : Quotient (doubleCosetSetoid R)}
    {x : R} : x ∈ doubleCosetClass c ↔ Quotient.mk (doubleCosetSetoid R) x = c := by
  rfl

/-- Elements in the same `Rˣ × Rˣ` double coset generate the same two-sided ideal. -/
theorem twoSidedIdeal_span_singleton_eq_of_mem_doubleCoset {R : Type*} [Ring R] {x y : R}
    (hxy : y ∈ doubleCoset x) :
    TwoSidedIdeal.span ({y} : Set R) = TwoSidedIdeal.span ({x} : Set R) := by
  obtain ⟨u, v, huxv⟩ := mem_doubleCoset_iff.mp hxy
  refine le_antisymm ?_ ?_
  · rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, ← huxv]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
  · rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]
    have hx : x = (↑u⁻¹ : R) * y * (↑v⁻¹ : R) := by rw [← huxv]; simp [mul_assoc]
    rw [hx]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span (Set.mem_singleton y)))

/-- Well-defined two-sided ideal attached to each double-coset class in
`Quotient (doubleCosetSetoid R)`. -/
def idealOfDoubleCoset {R : Type*} [Ring R] :
    Quotient (doubleCosetSetoid R) → TwoSidedIdeal R :=
  Quotient.lift (fun x ↦ TwoSidedIdeal.span ({x} : Set R))
    (fun _ _ h ↦ by
      exact (twoSidedIdeal_span_singleton_eq_of_mem_doubleCoset
        (mem_doubleCoset_iff.mpr (doubleCosetSetoid_rel.mp h))).symm)

/-- Value of `idealOfDoubleCoset` on a representative `x : R`. -/
@[simp, grind =]
theorem idealOfDoubleCoset_mk {R : Type*} [Ring R] (x : R) :
    idealOfDoubleCoset (Quotient.mk (doubleCosetSetoid R) x) =
      TwoSidedIdeal.span ({x} : Set R) := by
  rfl

/-- A subset `S : Set R` is a gcd-set if and only if it is a union of double-coset classes. -/
theorem isGcdSet_iff_eq_biUnion_doubleCosetClass {R : Type*} [Ring R] (S : Set R) :
    IsGcdSet R S ↔ ∃ I : Set (Quotient (doubleCosetSetoid R)),
      S = ⋃ c ∈ I, doubleCosetClass c := by
  constructor
  · intro hS
    refine ⟨Quotient.mk (doubleCosetSetoid R) '' S, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop, mem_doubleCosetClass_iff]
    constructor
    · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      obtain ⟨u, v, rfl⟩ := quotient_mk_doubleCosetSetoid_eq_iff.mp hxy.symm
      exact hS u v y hy
  · rintro ⟨I, rfl⟩ u v s hs
    simp only [Set.mem_iUnion, mem_doubleCosetClass_iff, exists_prop] at hs ⊢
    obtain ⟨c, hcI, hcs⟩ := hs
    refine ⟨c, hcI, ?_⟩
    rw [← hcs]
    exact (quotient_mk_doubleCosetSetoid_eq_iff.mpr ⟨u, v, rfl⟩).symm

/-- Connectedness criterion for gcd-graphs with respect to any surjective map
`Φ : R →+* (Fin r → ZMod 2)` whose kernel is `{x | ∃ u v, IsUnit u ∧ IsUnit v ∧ u + v = x}`. -/
theorem addCayley_gcd_connected_iff_of_ker {R : Type*} [Ring R] {r : ℕ}
    (Φ : R →+* (Fin r → ZMod 2)) (hΦ : Function.Surjective Φ)
    (hker : ∀ x : R, x ∈ RingHom.ker Φ ↔ ∃ u v : R, IsUnit u ∧ IsUnit v ∧ u + v = x)
    {S : Set R} (hS : IsGcdSet R S) :
    (SimpleGraph.addCayley S).Connected ↔
      TwoSidedIdeal.span S = ⊤ ∧ (SimpleGraph.addCayley (Φ '' S)).Connected := by
  rw [addCayley_connected_iff_closure_eq_top, addCayley_connected_iff_closure_eq_top]
  constructor
  · intro hclosure
    constructor
    · refine TwoSidedIdeal.eq_top _ ?_
      have hsub : (AddSubgroup.closure S : Set R) ⊆ TwoSidedIdeal.span S :=
        (AddSubgroup.closure_le (TwoSidedIdeal.span S).asIdeal.toAddSubgroup).mpr
          TwoSidedIdeal.subset_span
      exact hsub (hclosure ▸ trivial)
    · rw [show (Φ '' S) = (Φ.toAddMonoidHom '' S) from rfl, ← AddMonoidHom.map_closure, hclosure,
        AddSubgroup.map_top_of_surjective _ hΦ]
  · rintro ⟨hspan, hΦ_closure⟩
    let H := AddSubgroup.closure S
    have hker_sub : ∀ t ∈ RingHom.ker Φ, t ∈ H := by
      intro t ht
      have h1_mem : Φ 1 ∈ AddSubgroup.map Φ.toAddMonoidHom H := by
        rw [AddMonoidHom.map_closure]; exact hΦ_closure ▸ trivial
      obtain ⟨h₁, hh₁, hΦh₁⟩ := AddSubgroup.mem_map.mp h1_mem
      set p := 1 - h₁
      have hp_ker : p ∈ RingHom.ker Φ := by
        rw [RingHom.mem_ker, map_sub]
        simpa using sub_eq_zero.mpr hΦh₁.symm
      have hth₁ : t * h₁ ∈ H := by
        obtain ⟨u, v, hu, hv, huv⟩ := (hker t).mp ht
        have hmul_mem : ∀ s ∈ S, t * s ∈ H := fun s hs ↦ by
          rw [← huv, add_mul]
          exact H.add_mem (AddSubgroup.subset_closure (hS.mul_left hu.unit hs))
            (AddSubgroup.subset_closure (hS.mul_left hv.unit hs))
        have hmap_le : H.map (AddMonoidHom.mulLeft t) ≤ H := by
          rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
          exact fun s hs ↦ hmul_mem s hs
        exact hmap_le (AddSubgroup.mem_map_of_mem _ hh₁)
      have htp : t * p ∈ H := by
        let M : AddSubgroup R :=
          { carrier := {z : R | t * z * p ∈ H}
            zero_mem' := by simp [H.zero_mem]
            add_mem' := fun {a b} ha hb ↦ by simpa [mul_add, add_mul] using H.add_mem ha hb
            neg_mem' := fun {a} ha ↦ by simpa [mul_neg, neg_mul] using H.neg_mem ha }
        have hsub : (TwoSidedIdeal.span S : Set R) ⊆ M := by
          refine TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff.mpr fun a x hx b ↦ ?_
          have hta : t * a ∈ RingHom.ker Φ := (RingHom.ker Φ).mul_mem_right a ht
          have hbp : b * p ∈ RingHom.ker Φ := (RingHom.ker Φ).mul_mem_left b hp_ker
          obtain ⟨u₁, u₂, hu₁, hu₂, hu12⟩ := (hker (t * a)).mp hta
          obtain ⟨v₁, v₂, hv₁, hv₂, hv12⟩ := (hker (b * p)).mp hbp
          change t * (a * x * b) * p ∈ H
          have hrearr : t * (a * x * b) * p = (t * a) * x * (b * p) := by simp [mul_assoc]
          rw [hrearr, ← hu12, ← hv12, add_mul, mul_add, add_mul, add_mul]
          refine H.add_mem (H.add_mem ?_ ?_) (H.add_mem ?_ ?_)
          · exact AddSubgroup.subset_closure (hS hu₁.unit hv₁.unit x hx)
          · exact AddSubgroup.subset_closure (hS hu₂.unit hv₁.unit x hx)
          · exact AddSubgroup.subset_closure (hS hu₁.unit hv₂.unit x hx)
          · exact AddSubgroup.subset_closure (hS hu₂.unit hv₂.unit x hx)
        have h1M : (1 : R) ∈ M := hsub (hspan ▸ TwoSidedIdeal.mem_top R)
        simpa [M] using h1M
      have hdecomp : t = t * h₁ + t * p := by
        calc t = t * (h₁ + (1 - h₁)) := by simp
          _ = t * h₁ + t * p := by rw [mul_add]
      rw [hdecomp]
      exact H.add_mem hth₁ htp
    refine top_unique fun x _ ↦ ?_
    have hx_mem : Φ x ∈ AddSubgroup.map Φ.toAddMonoidHom H := by
      rw [AddMonoidHom.map_closure]; exact hΦ_closure ▸ trivial
    obtain ⟨h, hh, hΦh⟩ := AddSubgroup.mem_map.mp hx_mem
    have hdiff : x - h ∈ RingHom.ker Φ := by
      rw [RingHom.mem_ker, map_sub]
      simpa using sub_eq_zero.mpr hΦh.symm
    have hx_eq : x = (x - h) + h := (sub_add_cancel x h).symm
    rw [hx_eq]
    exact H.add_mem (hker_sub _ hdiff) hh

/-- A gcd-graph `SimpleGraph.addCayley S` over a finite ring `R` is connected if and only if
`TwoSidedIdeal.span S = ⊤` and the cube-like graph
`SimpleGraph.addCayley (zmodTwoFactorProj R '' S)` is connected. -/
theorem addCayley_gcd_connected_iff {R : Type u} [Ring R] [Finite R] {S : Set R}
    (hS : IsGcdSet R S) :
    (SimpleGraph.addCayley S).Connected ↔
      TwoSidedIdeal.span S = ⊤ ∧
        (SimpleGraph.addCayley (zmodTwoFactorProj R '' S)).Connected :=
  addCayley_gcd_connected_iff_of_ker (zmodTwoFactorProj R) (zmodTwoFactorProj_surjective R)
    (fun _ ↦ mem_ker_zmodTwoFactorProj_iff_exists_unit_add_unit) hS

/-- Double-coset union formulation of `addCayley_gcd_connected_iff`: when
`S = ⋃ c ∈ I, doubleCosetClass c`, `SimpleGraph.addCayley S` is connected if and only if
`⨆ c ∈ I, idealOfDoubleCoset c = ⊤` and `SimpleGraph.addCayley (zmodTwoFactorProj R '' S)`
is connected. -/
theorem addCayley_gcd_connected_iff_iSup {R : Type u} [Ring R] [Finite R]
    (I : Set (Quotient (doubleCosetSetoid R)))
    {S : Set R} (hS : S = ⋃ c ∈ I, doubleCosetClass c) :
    (SimpleGraph.addCayley S).Connected ↔
      (⨆ c ∈ I, idealOfDoubleCoset c) = ⊤ ∧
        (SimpleGraph.addCayley (zmodTwoFactorProj R '' S)).Connected := by
  have hgcd : IsGcdSet R S := (isGcdSet_iff_eq_biUnion_doubleCosetClass S).mpr ⟨I, hS⟩
  have hspan_eq : TwoSidedIdeal.span S = ⨆ c ∈ I, idealOfDoubleCoset c := by
    refine le_antisymm ?_ ?_
    · rw [TwoSidedIdeal.span_le, hS]
      intro x hx
      simp only [Set.mem_iUnion, mem_doubleCosetClass_iff, exists_prop] at hx
      obtain ⟨c, hcI, rfl⟩ := hx
      have hle : idealOfDoubleCoset (Quotient.mk (doubleCosetSetoid R) x) ≤
          ⨆ c ∈ I, idealOfDoubleCoset c :=
        le_iSup₂ (f := fun c (_ : c ∈ I) ↦ idealOfDoubleCoset c) _ hcI
      exact hle (by rw [idealOfDoubleCoset_mk]; exact TwoSidedIdeal.subset_span rfl)
    · refine iSup₂_le fun c hcI ↦ ?_
      induction c using Quotient.inductionOn with
      | h x =>
        rw [idealOfDoubleCoset_mk, TwoSidedIdeal.span_le, Set.singleton_subset_iff]
        apply TwoSidedIdeal.subset_span
        rw [hS]
        exact Set.mem_biUnion hcI (mem_doubleCosetClass_iff.mpr rfl)
  rw [addCayley_gcd_connected_iff hgcd, hspan_eq]

/-- The total gcd-graph `T(R, S)` on a ring `R` with connection set `S`: distinct vertices `a, b`
are adjacent if and only if `a + b ∈ S`. -/
def totalGcdGraph (R : Type*) [Add R] (S : Set R) : SimpleGraph R :=
  SimpleGraph.fromRel (fun a b ↦ a + b ∈ S)

/-- Definitional unfolding of `totalGcdGraph`. -/
theorem totalGcdGraph_def (R : Type*) [Add R] (S : Set R) :
    totalGcdGraph R S = SimpleGraph.fromRel (fun a b ↦ a + b ∈ S) := by
  rfl

/-- Logical characterization of adjacency in `totalGcdGraph R S` for general `[Add R]`. -/
theorem totalGcdGraph_adj' {R : Type*} [Add R] {S : Set R} {a b : R} :
    (totalGcdGraph R S).Adj a b ↔ a ≠ b ∧ (a + b ∈ S ∨ b + a ∈ S) := by
  simp [totalGcdGraph_def]

/-- Logical characterization of adjacency in `totalGcdGraph R S` for `[AddCommMonoid R]`. -/
@[simp, grind =]
theorem totalGcdGraph_adj {R : Type*} [AddCommMonoid R] {S : Set R} {a b : R} :
    (totalGcdGraph R S).Adj a b ↔ a ≠ b ∧ a + b ∈ S := by
  rw [totalGcdGraph_adj', add_comm b a, or_self]

/-- For an additive commutative group `A` and symmetric subset `S : Set A` (`∀ s ∈ S, -s ∈ S`),
the total gcd-graph `totalGcdGraph A S` is connected if and only if
`AddSubgroup.closure S = ⊤`. -/
theorem totalGcdGraph_connected_iff_closure_eq_top {A : Type*} [AddCommGroup A] {S : Set A}
    (hsym : ∀ s ∈ S, -s ∈ S) :
    (totalGcdGraph A S).Connected ↔ AddSubgroup.closure S = ⊤ := by
  constructor
  · intro hconn
    refine top_unique fun y _ ↦ ?_
    obtain ⟨p⟩ := hconn 0 y
    suffices hwalk : ∀ {u v : A}, (totalGcdGraph A S).Walk u v →
        u ∈ AddSubgroup.closure S → v ∈ AddSubgroup.closure S from
      hwalk p (AddSubgroup.zero_mem _)
    intro u v p
    induction p with
    | nil => exact fun hu ↦ hu
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      have hsum : a + b ∈ AddSubgroup.closure S :=
        AddSubgroup.subset_closure ((totalGcdGraph_adj.mp hab).2)
      rw [(add_sub_cancel_left a b).symm]
      exact AddSubgroup.sub_mem _ hsum ha
  · intro hclosure
    let negHom : totalGcdGraph A S →g totalGcdGraph A S :=
      { toFun := fun x ↦ -x
        map_rel' := by
          intro a b hab
          rw [totalGcdGraph_adj] at hab ⊢
          refine ⟨fun hneg ↦ hab.1 (neg_inj.mp hneg), ?_⟩
          have heq : -a + -b = -(a + b) := by abel
          rw [heq]
          exact hsym _ hab.2 }
    have hneg_reach : ∀ x : A, (totalGcdGraph A S).Reachable 0 x →
        (totalGcdGraph A S).Reachable 0 (-x) := fun x hx ↦ by
      simpa [negHom] using hx.map negHom
    have hstep : ∀ y ∈ AddSubgroup.closure S, ∀ x : A,
        (totalGcdGraph A S).Reachable 0 x → (totalGcdGraph A S).Reachable 0 (x + y) := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem s hs =>
        intro x hx
        have hnx := hneg_reach x hx
        by_cases heq : -x = x + s
        · exact heq ▸ hnx
        · have hadj : (totalGcdGraph A S).Adj (-x) (x + s) := by
            rw [totalGcdGraph_adj]
            exact ⟨heq, by simpa [add_assoc] using hs⟩
          exact hnx.trans hadj.reachable
      | zero => intro x hx; simpa using hx
      | add y₁ y₂ _ _ hy₁ hy₂ => intro x hx; simpa [add_assoc] using hy₂ (x + y₁) (hy₁ x hx)
      | neg y₁ _ hy₁ =>
        intro x hx
        have heq : -((-x) + y₁) = x + (-y₁) := by abel
        rw [← heq]
        exact hneg_reach (-x + y₁) (hy₁ (-x) (hneg_reach x hx))
    refine ⟨fun u v ↦ ?_⟩
    have hu : (totalGcdGraph A S).Reachable 0 u := by
      simpa using hstep u (hclosure ▸ trivial) 0 (SimpleGraph.Reachable.refl 0)
    have hv : (totalGcdGraph A S).Reachable 0 v := by
      simpa using hstep v (hclosure ▸ trivial) 0 (SimpleGraph.Reachable.refl 0)
    exact hu.symm.trans hv

/-- Over any ring `R` and gcd-set `S : Set R`, connectedness of `SimpleGraph.addCayley S`,
additive generation `AddSubgroup.closure S = ⊤`, and connectedness of `totalGcdGraph R S` are all
equivalent. -/
theorem addCayley_connected_tfae_totalGcdGraph (R : Type*) [Ring R] {S : Set R}
    (hS : IsGcdSet R S) :
    List.TFAE
      [(SimpleGraph.addCayley S).Connected,
       AddSubgroup.closure S = ⊤,
       (totalGcdGraph R S).Connected] := by
  tfae_have 1 ↔ 2 := addCayley_connected_iff_closure_eq_top S
  tfae_have 2 ↔ 3 := (totalGcdGraph_connected_iff_closure_eq_top (fun _ hs ↦ hS.neg_mem hs)).symm
  tfae_finish

end GcdGraphsAndTotalGcdGraphs

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete witness for Case (1) of `sum_units_ne_zero_iff`: in the `4`-element ring
`TrivSqZeroExt (ZMod 2) (ZMod 2)`, `(2 : R) = 0` and `∑ u : Rˣ, (u : R) = inr 1 ≠ 0`. -/
theorem trivSqZeroExt_zmod_two_witness :
    let R := TrivSqZeroExt (ZMod 2) (ZMod 2)
    ∃ (_ : Finite R) (_ : Fintype Rˣ),
      (2 : R) = 0 ∧
        (∑ u : Rˣ, (u : R)) = TrivSqZeroExt.inr 1 ∧
        (∑ u : Rˣ, (u : R)) ≠ 0 := by
  dsimp only
  let equivProd : TrivSqZeroExt (ZMod 2) (ZMod 2) ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun x ↦ (x.fst, x.snd)
      invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun x ↦ TrivSqZeroExt.ext (by simp) (by simp)
      right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
  let instFinR : Fintype (TrivSqZeroExt (ZMod 2) (ZMod 2)) :=
    Fintype.ofEquiv (ZMod 2 × ZMod 2) equivProd.symm
  let instDecR : DecidableEq (TrivSqZeroExt (ZMod 2) (ZMod 2)) := equivProd.decidableEq
  let instFinU : Fintype (TrivSqZeroExt (ZMod 2) (ZMod 2))ˣ :=
    @instFintypeUnitsOfDecidableEq (TrivSqZeroExt (ZMod 2) (ZMod 2)) _ instFinR instDecR
  have h2 : (2 : TrivSqZeroExt (ZMod 2) (ZMod 2)) = 0 :=
    TrivSqZeroExt.ext (by decide) (by decide)
  let u₀ : (TrivSqZeroExt (ZMod 2) (ZMod 2))ˣ := 1
  let w : TrivSqZeroExt (ZMod 2) (ZMod 2) := 1 + TrivSqZeroExt.inr 1
  have hw_sq : w * w = 1 :=
    TrivSqZeroExt.ext (by simp [w]) (by simpa [w] using (by decide : (1 : ZMod 2) + 1 = 0))
  let u₁ : (TrivSqZeroExt (ZMod 2) (ZMod 2))ˣ := ⟨w, w, hw_sq, hw_sq⟩
  have huniq : ∀ u : (TrivSqZeroExt (ZMod 2) (ZMod 2))ˣ, u = u₀ ∨ u = u₁ := by
    intro u
    have hfst : IsUnit u.1.fst := by
      refine ⟨⟨u.1.fst, (↑u⁻¹ : TrivSqZeroExt (ZMod 2) (ZMod 2)).fst, ?_, ?_⟩, rfl⟩
      · have h := congrArg TrivSqZeroExt.fst u.val_inv
        rwa [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one] at h
      · have h := congrArg TrivSqZeroExt.fst u.inv_val
        rwa [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one] at h
    have hfst1 : u.1.fst = 1 := zmod_two_unit_eq_one hfst
    have hsnd01 : u.1.snd = 0 ∨ u.1.snd = 1 := by
      generalize u.1.snd = b
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hsnd01 with hsnd0 | hsnd1
    · left
      exact Units.ext (TrivSqZeroExt.ext (by simp [u₀, hfst1]) (by simp [u₀, hsnd0]))
    · right
      exact Units.ext (TrivSqZeroExt.ext (by simp [u₁, w, hfst1]) (by simp [u₁, w, hsnd1]))
  have hne_units : u₀ ≠ u₁ := fun h ↦ by
    have hsnd_eq := congrArg (fun u : (TrivSqZeroExt (ZMod 2) (ZMod 2))ˣ ↦ u.1.snd) h
    simp only [u₀, u₁, w, Units.val_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inr, zero_add] at hsnd_eq
    exact (by decide : (0 : ZMod 2) ≠ 1) hsnd_eq
  have huniv : (@Finset.univ _ instFinU) = {u₀, u₁} := by
    ext u; simp [huniq u]
  have hsum : @Finset.sum _ _ _ (@Finset.univ _ instFinU) (fun u ↦ u.1) =
      TrivSqZeroExt.inr 1 := by
    rw [huniv, Finset.sum_pair hne_units]
    exact TrivSqZeroExt.ext
      (by simpa [u₀, u₁, w, ← add_assoc] using (by decide : (1 : ZMod 2) + 1 = 0))
      (by simp [u₀, u₁, w])
  have hne0 : (TrivSqZeroExt.inr (1 : ZMod 2) : TrivSqZeroExt (ZMod 2) (ZMod 2)) ≠ 0 :=
    fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa using congrArg TrivSqZeroExt.snd h)
  exact ⟨instFinR.finite, instFinU, h2, hsum, hsum ▸ hne0⟩

/-- Concrete witness for Case (2) of `sum_units_ne_zero_iff`: in `ZMod 2 × ZMod 2`,
`∑ u : (ZMod 2 × ZMod 2)ˣ, (u : ZMod 2 × ZMod 2) = (1, 1) ≠ 0`. -/
theorem zmod_two_prod_sum_units_witness :
    (∑ u : (ZMod 2 × ZMod 2)ˣ, (u : ZMod 2 × ZMod 2)) = (1, 1) ∧
      (∑ u : (ZMod 2 × ZMod 2)ˣ, (u : ZMod 2 × ZMod 2)) ≠ 0 := by
  let _ : Unique (ZMod 2 × ZMod 2)ˣ :=
    ⟨⟨1⟩, fun u ↦ Units.ext <| Prod.ext
      (zmod_two_unit_eq_one (Prod.isUnit_iff.mp u.isUnit).1)
      (zmod_two_unit_eq_one (Prod.isUnit_iff.mp u.isUnit).2)⟩
  have hsum : (∑ u : (ZMod 2 × ZMod 2)ˣ, (u : ZMod 2 × ZMod 2)) = (1, 1) := by
    rw [Fintype.sum_unique]; rfl
  exact ⟨hsum, by rw [hsum]; decide⟩

/-- Sharpness witness for `addCayley_gcd_connected_iff` and
`addCayley_connected_tfae_totalGcdGraph`: in `R = ZMod 2 × ZMod 2`, `S₁ = {(1, 0), (0, 1)}` is a
gcd-set whose Cayley graph and total gcd-graph are connected, whereas `S₂ = {(1, 1)}` is a gcd-set
spanning `⊤` as a two-sided ideal whose Cayley graph and total gcd-graph are disconnected. -/
theorem zmod_two_prod_gcd_graph_witness :
    let R := ZMod 2 × ZMod 2
    let S₁ : Set R := {(1, 0), (0, 1)}
    let S₂ : Set R := {(1, 1)}
    IsGcdSet R S₁ ∧ (SimpleGraph.addCayley S₁).Connected ∧ (totalGcdGraph R S₁).Connected ∧
      IsGcdSet R S₂ ∧ TwoSidedIdeal.span S₂ = ⊤ ∧
        ¬ (SimpleGraph.addCayley S₂).Connected ∧ ¬ (totalGcdGraph R S₂).Connected := by
  intro R S₁ S₂
  have hunit_eq : ∀ u : Rˣ, (u : R) = 1 := fun u ↦ Prod.ext
    (zmod_two_unit_eq_one (Prod.isUnit_iff.mp u.isUnit).1)
    (zmod_two_unit_eq_one (Prod.isUnit_iff.mp u.isUnit).2)
  have hS1 : IsGcdSet R S₁ := fun u v s hs ↦ by
    rw [hunit_eq u, hunit_eq v, one_mul, mul_one]; exact hs
  have hS2 : IsGcdSet R S₂ := fun u v s hs ↦ by
    rw [hunit_eq u, hunit_eq v, one_mul, mul_one]; exact hs
  have h10_mem : ((1 : ZMod 2), (0 : ZMod 2)) ∈ S₁ := Set.mem_insert _ _
  have h01_mem : ((0 : ZMod 2), (1 : ZMod 2)) ∈ S₁ :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hcl1 : AddSubgroup.closure S₁ = ⊤ := by
    refine top_unique fun ⟨a, b⟩ _ ↦ ?_
    fin_cases a <;> fin_cases b
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure h01_mem
    · exact AddSubgroup.subset_closure h10_mem
    · exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure h10_mem)
        (AddSubgroup.subset_closure h01_mem)
  have hspan2 : TwoSidedIdeal.span S₂ = ⊤ :=
    TwoSidedIdeal.eq_top _ (TwoSidedIdeal.subset_span rfl)
  have hcl2_ne : AddSubgroup.closure S₂ ≠ ⊤ := by
    intro htop
    have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.closure S₂ := htop ▸ trivial
    have hdiag : ∀ x ∈ AddSubgroup.closure S₂, x.1 = x.2 := fun x hx ↦ by
      induction hx using AddSubgroup.closure_induction with
      | mem s hs => rw [Set.mem_singleton_iff.mp hs]
      | zero => rfl
      | add x y _ _ hx hy => rw [Prod.fst_add, Prod.snd_add, hx, hy]
      | neg x _ hx => rw [Prod.fst_neg, Prod.snd_neg, hx]
    exact (by decide : (1 : ZMod 2) ≠ 0) (hdiag _ h10)
  have hconn1 := ((addCayley_connected_tfae_totalGcdGraph R hS1).out 1 2).mpr hcl1
  have htconn1 := ((addCayley_connected_tfae_totalGcdGraph R hS1).out 2 3).mp hcl1
  have hnot2 : ¬ (SimpleGraph.addCayley S₂).Connected := fun h ↦
    hcl2_ne (((addCayley_connected_tfae_totalGcdGraph R hS2).out 1 2).mp h)
  have htnot2 : ¬ (totalGcdGraph R S₂).Connected := fun h ↦
    hcl2_ne (((addCayley_connected_tfae_totalGcdGraph R hS2).out 3 2).mp h)
  exact ⟨hS1, hconn1, htconn1, hS2, hspan2, hnot2, htnot2⟩

end Witnesses

end Papers.arxiv_2607_00404
