module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Local structure of étale
   algebra", arXiv:2601.04143v1, https://arxiv.org/abs/2601.04143v1. Original paper copyright (c)
   2026 Thierry Coquand, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Unramified.Basic

import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Finite Subalgebra Reduction and Residue Field Splitting

This module formalizes Sections 1 and 2 of Thierry Coquand's "Local structure of étale algebra"
(`arXiv:2601.04143v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_04143.exists_finite_subalgebra_away_bijective`:
  Given a finite-type formally unramified `R`-algebra `E`, constructs a single module-finite
  `R`-subalgebra `B ≤ E` and elements `s : Fin m → B` generating the unit ideal in `E` such that
  `B[1 / s i] → E[1 / s i]` is bijective for every `i`.
* `Papers.arxiv_2601_04143.exists_finite_subalgebra_residue_field_splitting`:
  Over a local ring `(R, m)` with residue field `k`, refines `s` and discards trivial residue
  fibers so that the images in `E / mE` remain comaximal, `B[1 / s i] → E[1 / s i]` stays
  bijective, and each `(B / mB)[1 / s i]` is isomorphic over `k` to `AdjoinRoot p` for a monic,
  irreducible, separable polynomial `p : k[X]` with nonzero constant coefficient.
* `Papers.arxiv_2601_04143.exists_idempotent_away_equiv_of_finite`:
  In a finite `k`-algebra `A`, any `s : A` yields `u : A` and `N : ℕ` with
  `s ^ N * (1 - s * u) = 0`, an idempotent `e = (s * u) ^ N`, and `A[1 / e] ≃ₐ[A] A[1 / s]`.
* `Papers.arxiv_2601_04143.exists_monic_separable_coeff_zero_ne_zero`:
  Every finite separable field extension `K / k` is isomorphic to `AdjoinRoot p` for a monic,
  irreducible, separable polynomial `p : k[X]` with `p.coeff 0 ≠ 0`.
* `Papers.arxiv_2601_04143.exists_idempotent_eq_mul_adjoin_and_mul_mem_adjoin`:
  In `A = B / mB`, given an idempotent `e` and an isomorphism `AdjoinRoot p ≃ₐ[k] A[1 / e]`
  with `p.coeff 0 ≠ 0` and a lifted generator `yBar` satisfying `yBar * e = yBar`, shows
  `e ∈ yBar * k[yBar]` and `A * e ⊆ k[yBar]`.
* `Papers.arxiv_2601_04143.exists_adjoin_generator_lift_of_away_algEquiv`:
  Lifts `yBar` and `e` to elements `y : B` and `eLift : Algebra.adjoin R {y}` such that
  `eLift ≡ e (mod mB)`, `eLift * B ⊆ R[y] + mB`, and `AdjoinRoot.liftAlgHom` into `A[1 / e]`
  at `yBar` is bijective.
* `Papers.arxiv_2601_04143.exists_adjoin_generator_lift_of_idempotent_away_algEquiv`:
  Composes the preceding lift with an explicit isomorphism `A[1 / e] ≃ₐ[A] A[1 / s]`.

## Source correspondence

* Section 1 (`sec:1`, lines 36–61 of `zmt3.tex`): `exists_finite_subalgebra_away_bijective` and
  `exists_finite_subalgebra_residue_field_splitting`.
* Section 2, Lemma 1 (`sec:2`, lines 64–77 of `zmt3.tex`): `exists_idempotent_away_equiv_of_finite`.
* Section 2, constant-coefficient normalization and generator lifting (`sec:2`, lines 79–85):
  `exists_monic_separable_coeff_zero_ne_zero`,
  `exists_idempotent_eq_mul_adjoin_and_mul_mem_adjoin`,
  `exists_adjoin_generator_lift_of_away_algEquiv`, and
  `exists_adjoin_generator_lift_of_idempotent_away_algEquiv`.
-/

public section

namespace Papers.arxiv_2601_04143

open Polynomial
open scoped IntermediateField

/-- Canonical `ResidueField R`-algebra structure on `B / mB` induced from `R / m`. -/
scoped instance instAlgebraResidueFieldQuotientMap (R B : Type*) [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B] :
    Algebra (IsLocalRing.ResidueField R)
      (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) :=
  inferInstanceAs <| Algebra (R ⧸ IsLocalRing.maximalIdeal R) _

/-- Scalar tower `R → ResidueField R → B / mB` compatible with the quotient map. -/
scoped instance instIsScalarTowerResidueFieldQuotientMap (R B : Type*) [CommRing R]
    [IsLocalRing R] [CommRing B] [Algebra R B] :
    IsScalarTower R (IsLocalRing.ResidueField R)
      (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) :=
  inferInstanceAs <| IsScalarTower R (R ⧸ IsLocalRing.maximalIdeal R) _

/-- Every finite separable field extension `K / k` is generated by a nonzero primitive element,
giving a monic, irreducible, separable minimal polynomial `p : k[X]` with nonzero constant term
such that `AdjoinRoot p ≃ₐ[k] K`. -/
theorem exists_monic_separable_coeff_zero_ne_zero {k K : Type*} [Field k] [Field K]
    [Algebra k K] [Module.Finite k K] [Algebra.IsSeparable k K] :
    ∃ p : k[X], p.Monic ∧ Irreducible p ∧ p.Separable ∧ p.coeff 0 ≠ 0 ∧
      Nonempty (AdjoinRoot p ≃ₐ[k] K) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k K
  obtain ⟨x, hx0, hx⟩ : ∃ x : K, x ≠ 0 ∧ k⟮x⟯ = ⊤ := by
    by_cases h0 : α = 0
    · refine ⟨1, one_ne_zero, eq_top_iff.mpr ?_⟩
      rw [← hα, h0, IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact zero_mem _
    · exact ⟨α, h0, hα⟩
  have hxint : IsIntegral k x := .of_finite k x
  let p := minpoly k x
  have hpM : p.Monic := minpoly.monic hxint
  have hpirr : Irreducible p := minpoly.irreducible hxint
  have hpsep : p.Separable := Algebra.IsSeparable.isSeparable k x
  have hp0 : p.coeff 0 ≠ 0 := by
    intro hp0
    have hdvd : X ∣ p := X_dvd_iff.mpr hp0
    have hassoc : Associated X p :=
      irreducible_X.associated_of_dvd hpirr hdvd
    have hpeq : p = X := eq_of_monic_of_associated hpM monic_X hassoc.symm
    have hxzero : x = 0 := by
      simpa [p, hpeq] using minpoly.aeval k x
    exact hx0 hxzero
  have heq : AdjoinRoot p ≃ₐ[k] K :=
    (IntermediateField.adjoinRootEquivAdjoin k hxint).trans
      ((IntermediateField.equivOfEq hx).trans IntermediateField.topEquiv)
  exact ⟨p, hpM, hpirr, hpsep, hp0, ⟨heq⟩⟩

/-- Global finite subalgebra reduction for finite-type formally unramified algebras: there exists
a module-finite `R`-subalgebra `B ≤ E` and elements `s : Fin m → B` generating the unit ideal of
`E` such that `B[1 / s i] → E[1 / s i]` is bijective for every `i`. -/
theorem exists_finite_subalgebra_away_bijective {R E : Type*} [CommRing R] [CommRing E]
    [Algebra R E] [Algebra.FiniteType R E] [Algebra.FormallyUnramified R E] :
    ∃ (B : Subalgebra R E) (m : ℕ) (s : Fin m → B),
      Module.Finite R B ∧
      Ideal.span (Set.range fun i => (s i : E)) = ⊤ ∧
      ∀ i, Function.Bijective (Localization.awayMap B.val.toRingHom (s i)) := by
  classical
  have : Algebra.EssFiniteType R E := inferInstance
  have : Algebra.QuasiFinite R E := inferInstance
  have hloc (P : PrimeSpectrum E) :
      ∃ B : Subalgebra R E, B.toSubmodule.FG ∧ ∃ r : B,
        (r : E) ∉ P.asIdeal ∧ Function.Bijective (Localization.awayMap B.val.toRingHom r) :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective P.asIdeal
  choose B₀ hB₀ r₀ hr₀ hbij₀ using hloc
  have hspan_all : Ideal.span (Set.range fun P : PrimeSpectrum E => (r₀ P : E)) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hr₀ ⟨M, hM.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨u, hu_sub, hu_span⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan_all
  choose P hP using fun x : u => hu_sub x.2
  have hP' (x : u) : (r₀ (P x) : E) = x := hP x
  choose t ht using fun x : u => hB₀ (P x)
  let B : Subalgebra R E := Algebra.adjoin R (⋃ x : u, (t x : Set E))
  have hle (x : u) : B₀ (P x) ≤ B := by
    intro y hy
    have hmem : y ∈ Submodule.span R (t x : Set E) := by
      rw [ht x]
      exact hy
    exact Algebra.span_le_adjoin R _ (Submodule.span_mono (Set.subset_iUnion _ x) hmem)
  have huB : (u : Set E) ⊆ B := fun y hy => by
    simpa [hP' ⟨y, hy⟩] using hle ⟨y, hy⟩ (r₀ (P ⟨y, hy⟩)).2
  have hBfg : B.toSubmodule.FG := by
    refine fg_adjoin_of_finite (Set.finite_iUnion fun x => (t x).finite_toSet) ?_
    simp only [Set.mem_iUnion]
    rintro y ⟨x, hy⟩
    have hmem : y ∈ Submodule.span R (t x : Set E) := Submodule.subset_span hy
    rw [ht x] at hmem
    exact IsIntegral.of_mem_of_fg (B₀ (P x)) (hB₀ (P x)) y hmem
  have hBfin : Module.Finite R B := ⟨(Submodule.fg_top _).mpr hBfg⟩
  let e_u : u ≃ Fin u.card := Finset.equivFin u
  let s : Fin u.card → B := fun i => ⟨(e_u.symm i : E), huB (e_u.symm i).2⟩
  refine ⟨B, u.card, s, hBfin, ?_, ?_⟩
  · have hrange : (Set.range fun i => (s i : E)) = (u : Set E) := by
      ext y
      simp only [Set.mem_range, s, SetLike.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e_u.symm i).2
      · intro hy
        exact ⟨e_u ⟨y, hy⟩, by simp⟩
    rw [hrange]
    exact hu_span
  · intro i
    let x : u := e_u.symm i
    have hbij_i := hbij₀ (P x)
    refine ⟨IsLocalization.map_injective_of_injective _ _ _ Subtype.val_injective, ?_⟩
    rw [Localization.awayMap_surjective_iff]
    intro a
    obtain ⟨b₀, n, hb₀⟩ := Localization.awayMap_surjective_iff.mp hbij_i.2 a
    refine ⟨⟨(b₀ : E), hle x b₀.2⟩, n, ?_⟩
    change (b₀ : E) = (s i : E) ^ n * a
    simpa [s, x, hP' x] using hb₀

private lemma quotient_map_ideal_bijective_awayMap {R E : Type*} [CommRing R] [IsLocalRing R]
    [CommRing E] [Algebra R E] (B : Subalgebra R E) (s₀ : B)
    (hbij : Function.Bijective (Localization.awayMap B.val.toRingHom s₀)) :
    let m := IsLocalRing.maximalIdeal R
    let mB := m.map (algebraMap R B)
    let mE := m.map (algebraMap R E)
    have hmBE : mB ≤ mE.comap B.val.toRingHom := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
      simp [mE]
    let fBar := Ideal.quotientMap mE B.val.toRingHom hmBE
    Function.Bijective (Localization.awayMap fBar (Ideal.Quotient.mk mB s₀)) := by
  intro m mB mE hmBE fBar
  refine ⟨?_, ?_⟩
  · rw [Localization.awayMap_injective_iff]
    intro aBar haBar
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective aBar
    have haE : (a : E) ∈ mE := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [fBar] using haBar
    have hlift : ∀ x ∈ mE, ∃ N : ℕ, ∃ b ∈ mB, (s₀ : E) ^ N * x = (b : E) := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro y ⟨r, hr, rfl⟩
        exact ⟨0, algebraMap R B r, Ideal.mem_map_of_mem _ hr, by simp⟩
      · exact ⟨0, 0, mB.zero_mem, by simp⟩
      · rintro x₁ x₂ _ _ ⟨N₁, b₁, hb₁, h₁⟩ ⟨N₂, b₂, hb₂, h₂⟩
        refine ⟨N₁ + N₂, s₀ ^ N₂ * b₁ + s₀ ^ N₁ * b₂,
          mB.add_mem (mB.mul_mem_left _ hb₁) (mB.mul_mem_left _ hb₂), ?_⟩
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
        calc
          (s₀ : E) ^ (N₁ + N₂) * (x₁ + x₂)
            = (s₀ : E) ^ N₂ * ((s₀ : E) ^ N₁ * x₁) +
              (s₀ : E) ^ N₁ * ((s₀ : E) ^ N₂ * x₂) := by ring
          _ = (s₀ : E) ^ N₂ * (b₁ : E) + (s₀ : E) ^ N₁ * (b₂ : E) := by rw [h₁, h₂]
      · rintro e x _ ⟨N₁, b₁, hb₁, h₁⟩
        obtain ⟨be, N₂, hbe⟩ := Localization.awayMap_surjective_iff.mp hbij.2 e
        refine ⟨N₁ + N₂, be * b₁, mB.mul_mem_left _ hb₁, ?_⟩
        have hbe' : (be : E) = (s₀ : E) ^ N₂ * e := hbe
        simp only [Subalgebra.coe_mul, smul_eq_mul]
        calc
          (s₀ : E) ^ (N₁ + N₂) * (e * x)
            = ((s₀ : E) ^ N₂ * e) * ((s₀ : E) ^ N₁ * x) := by ring
          _ = (be : E) * (b₁ : E) := by rw [hbe', h₁]
    obtain ⟨N, b, hb, hEq⟩ := hlift (a : E) haE
    refine ⟨N, ?_⟩
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have hB : s₀ ^ N * a = b := Subtype.val_injective (by simpa using hEq)
    rw [hB]
    exact hb
  · rw [Localization.awayMap_surjective_iff]
    intro eBar
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective eBar
    obtain ⟨b, N, hb⟩ := Localization.awayMap_surjective_iff.mp hbij.2 e
    refine ⟨Ideal.Quotient.mk mB b, N, ?_⟩
    have hb' : (b : E) = (s₀ : E) ^ N * e := hb
    change Ideal.Quotient.mk mE (b : E) =
      (Ideal.Quotient.mk mE (s₀ : E)) ^ N * Ideal.Quotient.mk mE e
    rw [hb', map_mul, map_pow]

private lemma isLocalization_away_factor_of_prod {k Bbar : Type*} [Field k] [CommRing Bbar]
    [Algebra k Bbar] {I : Type*} [DecidableEq I] {K : I → Type*} [∀ i, Field (K i)]
    [∀ i, Algebra k (K i)] {sBar : Bbar}
    (e : Localization.Away sBar ≃ₐ[k] Π i, K i) (j : I) (n : ℕ) (a : Bbar)
    (ha : e.symm (Pi.single j 1) * algebraMap Bbar (Localization.Away sBar) sBar ^ n =
      algebraMap Bbar (Localization.Away sBar) a)
    [Algebra Bbar (K j)]
    (hπ_alg : ∀ r : Bbar, algebraMap Bbar (K j) r =
      ((Pi.evalAlgHom k K j).comp e.toAlgHom).comp
        (IsScalarTower.toAlgHom k Bbar (Localization.Away sBar)) r) :
    IsLocalization.Away (sBar * a) (K j) := by
  let π := ((Pi.evalAlgHom k K j).comp e.toAlgHom).comp
    (IsScalarTower.toAlgHom k Bbar (Localization.Away sBar))
  have hπ_s : IsUnit (π sBar) :=
    ((IsLocalization.Away.algebraMap_isUnit sBar).map e.toRingHom).map (Pi.evalRingHom K j)
  have ha_eval : ∀ l : I,
      e (algebraMap Bbar (Localization.Away sBar) a) l =
        Pi.single j (e (algebraMap Bbar (Localization.Away sBar) sBar ^ n) j) l := by
    intro l
    have h1 := congrArg (fun z => e z l) ha
    simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply] at h1
    by_cases hl : l = j
    · subst hl
      simpa using h1.symm
    · simpa [hl] using h1.symm
  have hπ_ta : π (sBar * a) = π sBar ^ (n + 1) := by
    have h0 := ha_eval j
    simp only [Pi.single_eq_same, map_pow, Pi.pow_apply] at h0
    simp only [map_mul, π, AlgHom.coe_comp, Function.comp_apply, Pi.evalAlgHom_apply,
      IsScalarTower.coe_toAlgHom']
    change (e (algebraMap Bbar (Localization.Away sBar) sBar)) j *
        (e (algebraMap Bbar (Localization.Away sBar) a)) j =
      (e (algebraMap Bbar (Localization.Away sBar) sBar)) j ^ (n + 1)
    rw [h0, pow_succ']
  refine IsLocalization.Away.mk (sBar * a) ?_ ?_ ?_
  · rw [hπ_alg, hπ_ta]
    exact hπ_s.pow (n + 1)
  · intro z
    obtain ⟨m, c, hmc⟩ := IsLocalization.Away.surj sBar (e.symm (Pi.single j z))
    refine ⟨m, c * sBar ^ (m * n), ?_⟩
    rw [hπ_alg, hπ_alg, hπ_ta, ← pow_mul, map_mul, map_pow]
    have hm1 := congrArg (fun w => e w j) hmc
    simp only [map_mul, map_pow, AlgEquiv.apply_symm_apply, Pi.mul_apply] at hm1
    have hπc : π c = z * π sBar ^ m := by
      simpa [π] using hm1.symm
    calc
      z * π sBar ^ ((n + 1) * m)
        = z * (π sBar ^ m * π sBar ^ (m * n)) := by rw [← pow_add]; congr 2; ring
      _ = (z * π sBar ^ m) * π sBar ^ (m * n) := by rw [mul_assoc]
      _ = π c * π sBar ^ (m * n) := by rw [hπc]
  · intro x y hxy
    rw [hπ_alg, hπ_alg] at hxy
    have heq_prod :
        e (algebraMap Bbar (Localization.Away sBar) (a * x)) =
          e (algebraMap Bbar (Localization.Away sBar) (a * y)) := by
      ext l
      simp only [map_mul]
      by_cases hl : l = j
      · subst hl
        exact congrArg (e (algebraMap Bbar (Localization.Away sBar) a) l * ·) hxy
      · simp [ha_eval l, hl]
    have heq_loc :
        algebraMap Bbar (Localization.Away sBar) (a * x) =
          algebraMap Bbar (Localization.Away sBar) (a * y) :=
      e.injective heq_prod
    obtain ⟨M, hM⟩ := IsLocalization.Away.exists_of_eq sBar heq_loc
    refine ⟨M + 1, ?_⟩
    calc
      (sBar * a) ^ (M + 1) * x
        = (sBar * a ^ M) * (sBar ^ M * (a * x)) := by ring
      _ = (sBar * a ^ M) * (sBar ^ M * (a * y)) := by rw [hM]
      _ = (sBar * a) ^ (M + 1) * y := by ring

/-- Residue splitting over a local ring: given a finite-type formally unramified `R`-algebra `E`
over a local ring `R` with residue field `k`, there exist a finite `R`-subalgebra `B ≤ E` and
elements `s : Fin n → B` whose images are comaximal in `E / mE`, such that
`B[1 / s i] → E[1 / s i]` is bijective and each `(B / mB)[1 / s i]` is `k`-isomorphic to
`AdjoinRoot p` for a monic, irreducible, separable `p : k[X]` with `p.coeff 0 ≠ 0`. -/
theorem exists_finite_subalgebra_residue_field_splitting {R E : Type*} [CommRing R]
    [IsLocalRing R] [CommRing E] [Algebra R E] [Algebra.FiniteType R E]
    [Algebra.FormallyUnramified R E] :
    ∃ (B : Subalgebra R E) (n : ℕ) (s : Fin n → B),
      Module.Finite R B ∧
      Ideal.span (Set.range fun i =>
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R E)) (s i : E)) = ⊤ ∧
      ∀ i, Function.Bijective (Localization.awayMap B.val.toRingHom (s i)) ∧
      ∃ (p : (IsLocalRing.ResidueField R)[X]), p.Monic ∧ Irreducible p ∧ p.Separable ∧
        p.coeff 0 ≠ 0 ∧
        Nonempty (AdjoinRoot p ≃ₐ[IsLocalRing.ResidueField R]
          Localization.Away (Ideal.Quotient.mk
            ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) (s i))) := by
  classical
  obtain ⟨B, m₀, s₀, hBfin, hspan₀, hbij₀⟩ :=
    exists_finite_subalgebra_away_bijective (R := R) (E := E)
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let mB := m.map (algebraMap R B)
  let mE := m.map (algebraMap R E)
  let Bbar := B ⧸ mB
  let Ebar := E ⧸ mE
  have hmBE : mB ≤ mE.comap B.val.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    simp [mE]
  let fBar : Bbar →ₐ[k] Ebar :=
    { __ := Ideal.quotientMap mE B.val.toRingHom hmBE
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
        rfl }
  have : Algebra.FiniteType R Ebar :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom R E Ebar)
      Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType k Ebar :=
    Algebra.FiniteType.of_restrictScalars_finiteType R k Ebar
  have : Algebra.FormallyUnramified k Ebar :=
    inferInstanceAs (Algebra.FormallyUnramified (R ⧸ m) (E ⧸ m.map (algebraMap R E)))
  have hψbij (i : Fin m₀) :
      Function.Bijective (Localization.awayMap fBar.toRingHom (Ideal.Quotient.mk mB (s₀ i))) :=
    quotient_map_ideal_bijective_awayMap B (s₀ i) (hbij₀ i)
  let ψ (i : Fin m₀) :
      Localization.Away (Ideal.Quotient.mk mB (s₀ i)) ≃ₐ[k]
        Localization.Away (Ideal.Quotient.mk mE (s₀ i : E)) :=
    AlgEquiv.ofBijective (Localization.awayMapₐ fBar (Ideal.Quotient.mk mB (s₀ i))) (hψbij i)
  have hEtale (i : Fin m₀) :
      Algebra.Etale k (Localization.Away (Ideal.Quotient.mk mB (s₀ i))) := by
    have : Algebra.FiniteType k (Localization.Away (Ideal.Quotient.mk mE (s₀ i : E))) :=
      Algebra.FiniteType.trans inferInstance
        (inferInstance : Algebra.FiniteType Ebar
          (Localization.Away (Ideal.Quotient.mk mE (s₀ i : E))))
    have : Algebra.FiniteType k (Localization.Away (Ideal.Quotient.mk mB (s₀ i))) :=
      Algebra.FiniteType.equiv inferInstance (ψ i).symm
    have : Algebra.FormallyUnramified k (Localization.Away (Ideal.Quotient.mk mB (s₀ i))) :=
      Algebra.FormallyUnramified.of_equiv (ψ i).symm
    have : Algebra.FinitePresentation k (Localization.Away (Ideal.Quotient.mk mB (s₀ i))) :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have : Algebra.EssFiniteType k (Localization.Away (Ideal.Quotient.mk mB (s₀ i))) :=
      Algebra.EssFiniteType.of_finiteType k (Localization.Away (Ideal.Quotient.mk mB (s₀ i)))
    have : Algebra.FormallyEtale k (Localization.Away (Ideal.Quotient.mk mB (s₀ i))) :=
      Algebra.FormallyEtale.iff_formallyUnramified_of_field.mpr inferInstance
    exact ⟨inferInstance, inferInstance⟩
  have hprod (i : Fin m₀) :=
    (Algebra.Etale.iff_exists_algEquiv_prod k
      (Localization.Away (Ideal.Quotient.mk mB (s₀ i)))).mp (hEtale i)
  choose I hIfin K hKfield hKalg e_i hKprop using hprod
  have : ∀ i : Fin m₀, Fintype (I i) := fun i => Fintype.ofFinite (I i)
  let u (i : Fin m₀) (j : I i) : Localization.Away (Ideal.Quotient.mk mB (s₀ i)) :=
    (e_i i).symm (Pi.single j 1)
  have hsurj (i : Fin m₀) (j : I i) :
      ∃ (n : ℕ) (a : Bbar),
        u i j * algebraMap Bbar _ (Ideal.Quotient.mk mB (s₀ i)) ^ n = algebraMap Bbar _ a :=
    IsLocalization.Away.surj (Ideal.Quotient.mk mB (s₀ i)) (u i j)
  choose n_ij a_ij ha_ij using hsurj
  choose b_ij hb_ij using fun (i : Fin m₀) (j : I i) =>
    Ideal.Quotient.mk_surjective (I := mB) (a_ij i j)
  let t (i : Fin m₀) (j : I i) : B := s₀ i * b_ij i j
  let idxEquiv : (Σ i : Fin m₀, I i) ≃ Fin (Fintype.card (Σ i : Fin m₀, I i)) :=
    Fintype.equivFin _
  refine ⟨B, Fintype.card (Σ i : Fin m₀, I i),
    fun r => t (idxEquiv.symm r).1 (idxEquiv.symm r).2, hBfin, ?_, ?_⟩
  · by_contra hne
    obtain ⟨Q, hQmax, hQle⟩ := Ideal.exists_le_maximal _ hne
    have hspanE :
        Ideal.span (Set.range fun i => Ideal.Quotient.mk mE (s₀ i : E)) = ⊤ := by
      have hmap := congrArg (Ideal.map (Ideal.Quotient.mk mE)) hspan₀
      rw [Ideal.map_span, Ideal.map_top] at hmap
      convert hmap
      ext x
      simp
    have hnot_all : ¬ ∀ i : Fin m₀, Ideal.Quotient.mk mE (s₀ i : E) ∈ Q := by
      intro hall
      apply hQmax.ne_top
      rw [eq_top_iff, ← hspanE, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i
    push Not at hnot_all
    obtain ⟨i, hiQ⟩ := hnot_all
    have hdisj : Disjoint (Submonoid.powers (Ideal.Quotient.mk mE (s₀ i : E)) : Set Ebar) Q := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, rfl⟩ hmem
      exact hiQ (hQmax.isPrime.mem_of_pow_mem r hmem)
    let Ei := Localization.Away (Ideal.Quotient.mk mE (s₀ i : E))
    let Qloc : Ideal Ei := Q.map (algebraMap Ebar Ei)
    have hQloc_ne : Qloc ≠ ⊤ :=
      (IsLocalization.map_algebraMap_ne_top_iff_disjoint _ _ _).mpr hdisj
    have huQ (j : I i) : ψ i (u i j) ∈ Qloc := by
      have ht_mem : Ideal.Quotient.mk mE (t i j : E) ∈ Q :=
        hQle (Ideal.subset_span ⟨idxEquiv ⟨i, j⟩, by dsimp only; rw [Equiv.symm_apply_apply]⟩)
      have ht_loc : algebraMap Ebar Ei (Ideal.Quotient.mk mE (t i j : E)) ∈ Qloc :=
        Ideal.mem_map_of_mem _ ht_mem
      have hEq_B :
          algebraMap Bbar _ (Ideal.Quotient.mk mB (t i j)) =
            u i j * algebraMap Bbar _ (Ideal.Quotient.mk mB (s₀ i)) ^ (n_ij i j + 1) := by
        have htbar : Ideal.Quotient.mk mB (t i j) = Ideal.Quotient.mk mB (s₀ i) * a_ij i j := by
          simp [t, hb_ij]
        rw [htbar, map_mul, ← ha_ij i j]
        ring
      have hEq_E :
          algebraMap Ebar Ei (Ideal.Quotient.mk mE (t i j : E)) =
            ψ i (u i j) *
              algebraMap Ebar Ei (Ideal.Quotient.mk mE (s₀ i : E)) ^ (n_ij i j + 1) := by
        have hψt :
            ψ i (algebraMap Bbar _ (Ideal.Quotient.mk mB (t i j))) =
              algebraMap Ebar Ei (Ideal.Quotient.mk mE (t i j : E)) :=
          IsLocalization.map_eq
            (T := Submonoid.powers (fBar.toRingHom (Ideal.Quotient.mk mB (s₀ i))))
            (Q := Localization.Away (fBar.toRingHom (Ideal.Quotient.mk mB (s₀ i))))
            (g := fBar.toRingHom) (Submonoid.powers_le.mpr (Submonoid.mem_powers _))
            (Ideal.Quotient.mk mB (t i j))
        have hψs :
            ψ i (algebraMap Bbar _ (Ideal.Quotient.mk mB (s₀ i))) =
              algebraMap Ebar Ei (Ideal.Quotient.mk mE (s₀ i : E)) :=
          IsLocalization.map_eq
            (T := Submonoid.powers (fBar.toRingHom (Ideal.Quotient.mk mB (s₀ i))))
            (Q := Localization.Away (fBar.toRingHom (Ideal.Quotient.mk mB (s₀ i))))
            (g := fBar.toRingHom) (Submonoid.powers_le.mpr (Submonoid.mem_powers _))
            (Ideal.Quotient.mk mB (s₀ i))
        rw [← hψt, hEq_B, map_mul, map_pow, hψs]
      rw [hEq_E] at ht_loc
      have hunit :
          IsUnit (algebraMap Ebar Ei (Ideal.Quotient.mk mE (s₀ i : E)) ^ (n_ij i j + 1)) :=
        IsLocalization.Away.algebraMap_pow_isUnit _ _
      rw [mul_comm] at ht_loc
      exact (Qloc.unit_mul_mem_iff_mem hunit).mp ht_loc
    have hsum_u : ∑ j : I i, u i j = 1 := by
      have hsum_pi : (∑ j : I i, Pi.single j (1 : K i j)) = 1 := by
        ext l
        simp
      simpa [u] using congrArg (e_i i).symm hsum_pi
    have h1 : (1 : Ei) ∈ Qloc := by
      have hsum_ψ : (∑ j : I i, ψ i (u i j)) = 1 := by
        rw [← map_sum, hsum_u, map_one]
      rw [← hsum_ψ]
      exact Qloc.sum_mem fun j _ => huQ j
    exact hQloc_ne ((Ideal.eq_top_iff_one _).mpr h1)
  · intro r
    let i := (idxEquiv.symm r).1
    let j := (idxEquiv.symm r).2
    refine ⟨Localization.awayMap_bijective_of_dvd _ (dvd_mul_right _ _) (hbij₀ i), ?_⟩
    let π := ((Pi.evalAlgHom k (K i) j).comp (e_i i).toAlgHom).comp
      (IsScalarTower.toAlgHom k Bbar (Localization.Away (Ideal.Quotient.mk mB (s₀ i))))
    let : Algebra Bbar (K i j) := π.toRingHom.toAlgebra
    have : IsScalarTower k Bbar (K i j) :=
      IsScalarTower.of_algebraMap_eq' π.comp_algebraMap.symm
    have : IsLocalization.Away (Ideal.Quotient.mk mB (t i j)) (K i j) := by
      have htbar : Ideal.Quotient.mk mB (t i j) = Ideal.Quotient.mk mB (s₀ i) * a_ij i j := by
        simp [t, hb_ij]
      rw [htbar]
      exact isLocalization_away_factor_of_prod (e_i i) j (n_ij i j) (a_ij i j) (ha_ij i j)
        fun _ => rfl
    let hlocK :
        Localization.Away (Ideal.Quotient.mk mB (t i j)) ≃ₐ[k] K i j :=
      (IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk mB (t i j)))
        (Localization.Away (Ideal.Quotient.mk mB (t i j))) (K i j)).restrictScalars k
    have : Module.Finite k (K i j) := (hKprop i j).1
    have : Algebra.IsSeparable k (K i j) := (hKprop i j).2
    obtain ⟨p, hpM, hpirr, hpsep, hp0, ⟨hpEq⟩⟩ :=
      exists_monic_separable_coeff_zero_ne_zero (k := k) (K := K i j)
    exact ⟨p, hpM, hpirr, hpsep, hp0, ⟨hpEq.trans hlocK.symm⟩⟩

/-- In a finite `k`-algebra `A`, any element `s : A` admits `u : A` and `N : ℕ` such that
`s ^ N * (1 - s * u) = 0`, making `e := (s * u) ^ N` an idempotent with
`Localization.Away e ≃ₐ[A] Localization.Away s`. -/
theorem exists_idempotent_away_equiv_of_finite {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Module.Finite k A] (s : A) :
    ∃ (u : A) (N : ℕ), s ^ N * (1 - s * u) = 0 ∧ IsIdempotentElem ((s * u) ^ N) ∧
      Nonempty (Localization.Away ((s * u) ^ N) ≃ₐ[A] Localization.Away s) := by
  by_cases hnil : IsNilpotent s
  · obtain ⟨N, hN⟩ := hnil
    refine ⟨0, N + 1, by simp [pow_succ, hN], by simp [IsIdempotentElem], ⟨?_⟩⟩
    have h0 : s ^ (N + 1) = 0 := by rw [pow_succ, hN, zero_mul]
    have : Subsingleton (Localization.Away ((s * 0) ^ (N + 1))) :=
      IsLocalization.subsingleton (M := Submonoid.powers ((s * 0) ^ (N + 1))) ⟨1, by simp⟩
    have : Subsingleton (Localization.Away s) :=
      IsLocalization.subsingleton (M := Submonoid.powers s) ⟨N + 1, h0⟩
    have hu₁ : IsUnit (algebraMap A (Localization.Away s) ((s * 0) ^ (N + 1))) := by
      rw [Subsingleton.elim (algebraMap A (Localization.Away s) ((s * 0) ^ (N + 1))) 1]
      exact isUnit_one
    have hu₂ : IsUnit (algebraMap A (Localization.Away ((s * 0) ^ (N + 1))) s) := by
      rw [Subsingleton.elim (algebraMap A (Localization.Away ((s * 0) ^ (N + 1))) s) 1]
      exact isUnit_one
    let φ : Localization.Away ((s * 0) ^ (N + 1)) →ₐ[A] Localization.Away s :=
      IsLocalization.Away.liftAlgHom (A := A)
        (f := Algebra.ofId A (Localization.Away s)) ((s * 0) ^ (N + 1)) hu₁
    let ψ : Localization.Away s →ₐ[A] Localization.Away ((s * 0) ^ (N + 1)) :=
      IsLocalization.Away.liftAlgHom (A := A)
        (f := Algebra.ofId A (Localization.Away ((s * 0) ^ (N + 1)))) s hu₂
    exact AlgEquiv.ofAlgHom φ ψ
      (AlgHom.ext fun _ => Subsingleton.elim _ _) (AlgHom.ext fun _ => Subsingleton.elim _ _)
  · have hsint : IsIntegral k s := Algebra.IsIntegral.isIntegral s
    let f := minpoly k s
    have hfne : f ≠ 0 := (minpoly.monic hsint).ne_zero
    let N := f.natTrailingDegree
    have hdvd : X ^ N ∣ f :=
      X_pow_dvd_iff.mpr fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
    obtain ⟨g, hg⟩ := hdvd
    have hc : g.coeff 0 ≠ 0 := by
      have hcoeff : f.coeff N = g.coeff 0 := by
        rw [hg, coeff_X_pow_mul']
        simp
      rw [← hcoeff]
      exact coeff_natTrailingDegree_ne_zero.mpr hfne
    let c := g.coeff 0
    let P : k[X] := -(C c⁻¹ * g.divX)
    have hgP : C c⁻¹ * g = 1 - X * P := by
      have hdiv := X_mul_divX_add g
      have hc' : g.coeff 0 = c := rfl
      rw [hc'] at hdiv
      calc
        C c⁻¹ * g = C c⁻¹ * (X * g.divX + C c) := by rw [hdiv]
        _ = C c⁻¹ * C c + X * (C c⁻¹ * g.divX) := by ring
        _ = 1 - X * P := by
          rw [← C_mul, inv_mul_cancel₀ hc, C_1]
          simp [P]
    let u := aeval s P
    have hrel : s ^ N * (1 - s * u) = 0 := by
      have hfs : aeval s f = 0 := minpoly.aeval k s
      have hgs : s ^ N * aeval s g = 0 := by
        simpa [hg] using hfs
      calc
        s ^ N * (1 - s * u) = s ^ N * aeval s (1 - X * P) := by simp [u]
        _ = s ^ N * aeval s (C c⁻¹ * g) := by rw [← hgP]
        _ = algebraMap k A c⁻¹ * (s ^ N * aeval s g) := by
          simp only [map_mul, aeval_C]
          ring
        _ = 0 := by rw [hgs, mul_zero]
    have hsu1 : s ^ N * (s * u) = s ^ N := by
      rw [← sub_eq_zero]
      calc
        s ^ N * (s * u) - s ^ N = -(s ^ N * (1 - s * u)) := by ring
        _ = 0 := by rw [hrel, neg_zero]
    have hsu_pow : ∀ m : ℕ, s ^ N * (s * u) ^ m = s ^ N := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mul_assoc, ih, hsu1]
    have he_idem : IsIdempotentElem ((s * u) ^ N) := by
      change (s * u) ^ N * (s * u) ^ N = (s * u) ^ N
      calc
        (s * u) ^ N * (s * u) ^ N = u ^ N * (s ^ N * (s * u) ^ N) := by
          rw [mul_pow]
          ring
        _ = u ^ N * s ^ N := by rw [hsu_pow N]
        _ = (s * u) ^ N := by rw [mul_pow, mul_comm]
    refine ⟨u, N, hrel, he_idem, ⟨?_⟩⟩
    let e := (s * u) ^ N
    have h_e_unit_s : IsUnit (algebraMap A (Localization.Away s) e) := by
      have hsN_unit : IsUnit (algebraMap A (Localization.Away s) (s ^ N)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit s).pow N
      have h1 : algebraMap A (Localization.Away s) (s ^ N) *
          (1 - algebraMap A (Localization.Away s) (s * u)) = 0 := by
        simpa [map_sub, map_one] using congrArg (algebraMap A (Localization.Away s)) hrel
      have h2 : 1 - algebraMap A (Localization.Away s) (s * u) = 0 :=
        hsN_unit.mul_right_injective (by simpa [mul_zero] using h1)
      have h3 : algebraMap A (Localization.Away s) (s * u) = 1 :=
        (sub_eq_zero.mp h2).symm
      have he1 : algebraMap A (Localization.Away s) e = 1 := by
        simp [e, map_pow, h3]
      rw [he1]
      exact isUnit_one
    have h_s_unit_e : IsUnit (algebraMap A (Localization.Away e) s) := by
      cases hN : N with
      | zero =>
        have hsu : s * u = 1 := by
          rw [hN, pow_zero, one_mul, sub_eq_zero] at hrel
          exact hrel.symm
        exact IsUnit.map _ (IsUnit.of_mul_eq_one u hsu)
      | succ M =>
        have hdvd_e : s ∣ e := ⟨u * (s * u) ^ M, by dsimp [e]; rw [hN, pow_succ']; ring⟩
        exact IsLocalization.Away.isUnit_of_dvd e hdvd_e
    let φ : Localization.Away e →ₐ[A] Localization.Away s :=
      IsLocalization.Away.liftAlgHom (A := A) (f := Algebra.ofId A (Localization.Away s))
        e h_e_unit_s
    let ψ : Localization.Away s →ₐ[A] Localization.Away e :=
      IsLocalization.Away.liftAlgHom (A := A) (f := Algebra.ofId A (Localization.Away e))
        s h_s_unit_e
    refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
    · apply AlgHom.toRingHom_injective
      exact IsLocalization.ringHom_ext (.powers s) (by ext x; simp [φ, ψ])
    · apply AlgHom.toRingHom_injective
      exact IsLocalization.ringHom_ext (.powers e) (by ext x; simp [φ, ψ])

/-- Helper in `A = B / mB`: given an idempotent `e : A`, a polynomial `p : k[X]` with nonzero
constant coefficient, an isomorphism `φ : AdjoinRoot p ≃ₐ[k] Localization.Away e`, and an element
`yBar : A` satisfying `yBar * e = yBar` and mapping to `φ (AdjoinRoot.root p)` in
`Localization.Away e`, we have `e ∈ yBar * k[yBar]` and `A * e ⊆ k[yBar]`. -/
theorem exists_idempotent_eq_mul_adjoin_and_mul_mem_adjoin {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] {e : A} (he : IsIdempotentElem e) {p : k[X]} (hp0 : p.coeff 0 ≠ 0)
    (φ : AdjoinRoot p ≃ₐ[k] Localization.Away e) {yBar : A} (hy_mul : yBar * e = yBar)
    (hy_loc : algebraMap A (Localization.Away e) yBar = φ (AdjoinRoot.root p)) :
    (∃ q ∈ Algebra.adjoin k ({yBar} : Set A), e = yBar * q) ∧
      ∀ a : A, a * e ∈ Algebra.adjoin k ({yBar} : Set A) := by
  have he_p : e * aeval yBar p = 0 := by
    have hloc_zero : algebraMap A (Localization.Away e) (aeval yBar p) = 0 := by
      have h1 : algebraMap A (Localization.Away e) (aeval yBar p) =
          aeval (algebraMap A (Localization.Away e) yBar) p := by
        rw [← IsScalarTower.coe_toAlgHom' k A (Localization.Away e), aeval_algHom_apply]
      have h2 : aeval (φ (AdjoinRoot.root p)) p = φ (aeval (AdjoinRoot.root p) p) :=
        aeval_algHom_apply φ.toAlgHom (AdjoinRoot.root p) p
      rw [h1, hy_loc, h2]
      simp [AdjoinRoot.aeval_eq]
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq e (a := aeval yBar p) (b := 0)
      (by rw [hloc_zero, map_zero])
    cases n with
    | zero =>
      rw [pow_zero, one_mul, mul_zero] at hn
      rw [hn, mul_zero]
    | succ m =>
      rw [he.pow_succ_eq, mul_zero] at hn
      exact hn
  have hdiv : p = X * p.divX + C (p.coeff 0) := (X_mul_divX_add p).symm
  have h_eq : p.coeff 0 • e = -(yBar * aeval yBar p.divX) := by
    have h0 := he_p
    conv_lhs at h0 => rw [hdiv]
    simp only [map_add, map_mul, aeval_X, aeval_C, mul_add, ← mul_assoc] at h0
    have hey : e * yBar = yBar := by rw [mul_comm, hy_mul]
    rw [hey] at h0
    have h0' : yBar * aeval yBar p.divX + p.coeff 0 • e = 0 := by
      simpa only [Algebra.smul_def, mul_comm (algebraMap k A (p.coeff 0)) e] using h0
    exact eq_neg_of_add_eq_zero_right h0'
  let q₀ : A := (p.coeff 0)⁻¹ • (-(aeval yBar p.divX))
  have hq₀_mem : q₀ ∈ Algebra.adjoin k ({yBar} : Set A) :=
    Subalgebra.smul_mem _ (Subalgebra.neg_mem _ (aeval_mem_adjoin_singleton k yBar)) _
  have he_eq : e = yBar * q₀ := by
    calc
      e = (p.coeff 0)⁻¹ • (p.coeff 0 • e) := by rw [← mul_smul, inv_mul_cancel₀ hp0, one_smul]
      _ = (p.coeff 0)⁻¹ • (-(yBar * aeval yBar p.divX)) := by rw [h_eq]
      _ = yBar * q₀ := by simp [q₀, mul_neg, Algebra.mul_smul_comm]
  have he_mem : e ∈ Algebra.adjoin k ({yBar} : Set A) := by
    rw [he_eq]
    exact Subalgebra.mul_mem _ (Algebra.self_mem_adjoin_singleton k yBar) hq₀_mem
  refine ⟨⟨q₀, hq₀_mem, he_eq⟩, fun a => ?_⟩
  obtain ⟨z, hz⟩ := φ.surjective (algebraMap A (Localization.Away e) a)
  induction z using AdjoinRoot.induction_on with
  | ih f =>
    have hfa :
        algebraMap A (Localization.Away e) (aeval yBar f) =
          algebraMap A (Localization.Away e) a := by
      have h1 : algebraMap A (Localization.Away e) (aeval yBar f) =
          aeval (algebraMap A (Localization.Away e) yBar) f := by
        rw [← IsScalarTower.coe_toAlgHom' k A (Localization.Away e), aeval_algHom_apply]
      have h2 : aeval (φ (AdjoinRoot.root p)) f = φ (aeval (AdjoinRoot.root p) f) :=
        aeval_algHom_apply φ.toAlgHom (AdjoinRoot.root p) f
      rw [h1, hy_loc, h2, AdjoinRoot.aeval_eq, hz]
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq e hfa
    have h_ae : a * e = aeval yBar f * e := by
      cases n with
      | zero => simpa [mul_comm] using congrArg (· * e) hn.symm
      | succ m =>
        have hpow : e ^ (m + 1) = e := he.pow_succ_eq m
        simpa [hpow, mul_comm] using hn.symm
    rw [h_ae]
    exact Subalgebra.mul_mem _ (aeval_mem_adjoin_singleton k yBar) he_mem

/-- Generator and idempotent lifting from `A = B / mB` back to `B`: given an idempotent `e : A`
and an isomorphism `φ : AdjoinRoot p ≃ₐ[k] A[1 / e]` with `p.coeff 0 ≠ 0`, there exist `y : B`
and `eLift : Algebra.adjoin R {y}` such that `eLift` lifts `e`, `eLift * b ∈ R[y] + mB` for
all `b : B`, and `AdjoinRoot.liftAlgHom` at the image of `y` in `A[1 / e]` is bijective. -/
theorem exists_adjoin_generator_lift_of_away_algEquiv {R B : Type*} [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B]
    (e : B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B))
    (he : IsIdempotentElem e) (p : (IsLocalRing.ResidueField R)[X]) (hp0 : p.coeff 0 ≠ 0)
    (φ : AdjoinRoot p ≃ₐ[IsLocalRing.ResidueField R] Localization.Away e) :
    let mB := (IsLocalRing.maximalIdeal R).map (algebraMap R B)
    let A := B ⧸ mB
    ∃ (y : B) (eLift : Algebra.adjoin R ({y} : Set B)),
      Ideal.Quotient.mk mB (eLift : B) = e ∧
      (∀ b : B, ∃ q ∈ Algebra.adjoin R ({y} : Set B), (eLift : B) * b - q ∈ mB) ∧
      ∃ (hy : aeval (algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB y)) p = 0),
        Function.Bijective (AdjoinRoot.liftAlgHom p
          (Algebra.ofId (IsLocalRing.ResidueField R) (Localization.Away e))
          (algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB y))
          (by simpa [Polynomial.aeval_def] using hy)) := by
  intro mB A
  let k := IsLocalRing.ResidueField R
  obtain ⟨xBar, hxBar⟩ :=
    IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he (φ (AdjoinRoot.root p))
  let yBar : A := xBar * e
  have hy_mul : yBar * e = yBar := by
    simp [yBar, mul_assoc, he.eq]
  have he_loc_one : algebraMap A (Localization.Away e) e = 1 := by
    have he_sq :
        algebraMap A (Localization.Away e) e * algebraMap A (Localization.Away e) e =
          algebraMap A (Localization.Away e) e * 1 := by
      rw [← map_mul, he.eq, mul_one]
    exact (IsLocalization.Away.algebraMap_isUnit e).mul_left_cancel he_sq
  have hy_loc : algebraMap A (Localization.Away e) yBar = φ (AdjoinRoot.root p) := by
    dsimp [yBar]
    rw [map_mul, he_loc_one, mul_one]
    exact hxBar
  obtain ⟨⟨q₀, hq₀_mem, hq₀_eq⟩, hmul_mem⟩ :=
    exists_idempotent_eq_mul_adjoin_and_mul_mem_adjoin he hp0 φ hy_mul hy_loc
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := mB) yBar
  have lift_adjoin :
      ∀ z ∈ Algebra.adjoin k ({yBar} : Set A),
        ∃ w ∈ Algebra.adjoin R ({y} : Set B), Ideal.Quotient.mk mB w = z := by
    intro z hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨P, rfl⟩ := hz
    obtain ⟨Q, hQ⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective P
    refine ⟨aeval y Q, aeval_mem_adjoin_singleton R y, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk R mB, ← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      ← aeval_map_algebraMap k, hy]
    change aeval yBar (Q.map (IsLocalRing.residue R)) = aeval yBar P
    rw [hQ]
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := lift_adjoin q₀ hq₀_mem
  let eLift : Algebra.adjoin R ({y} : Set B) :=
    ⟨y * w₀, Subalgebra.mul_mem _ (Algebra.self_mem_adjoin_singleton R y) hw₀_mem⟩
  refine ⟨y, eLift, ?_, ?_, ?_⟩
  · change Ideal.Quotient.mk mB (y * w₀) = e
    rw [map_mul, hy, hw₀_eq, ← hq₀_eq]
  · intro b
    obtain ⟨q, hq_mem, hq_eq⟩ := lift_adjoin (Ideal.Quotient.mk mB b * e) (hmul_mem _)
    refine ⟨q, hq_mem, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hq_eq]
    have heLift_eq : Ideal.Quotient.mk mB (eLift : B) = e := by
      change Ideal.Quotient.mk mB (y * w₀) = e
      rw [map_mul, hy, hw₀_eq, ← hq₀_eq]
    rw [heLift_eq, mul_comm e _, sub_self]
  · have hy_loc' :
        algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB y) = φ (AdjoinRoot.root p) := by
      rw [hy, hy_loc]
    have hroot : aeval (algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB y)) p = 0 := by
      have h2 : aeval (φ (AdjoinRoot.root p)) p = φ (aeval (AdjoinRoot.root p) p) :=
        aeval_algHom_apply φ.toAlgHom (AdjoinRoot.root p) p
      rw [hy_loc', h2]
      simp [AdjoinRoot.aeval_eq]
    refine ⟨hroot, ?_⟩
    have hroot' : p.eval₂ (Algebra.ofId (IsLocalRing.ResidueField R) (Localization.Away e))
        (algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB y)) = 0 := by
      simpa [Polynomial.aeval_def] using hroot
    have hlift_eq :
        AdjoinRoot.liftAlgHom p (Algebra.ofId (IsLocalRing.ResidueField R) (Localization.Away e))
          (algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB y)) hroot' = φ.toAlgHom := by
      apply AdjoinRoot.algHom_ext
      simpa using hy_loc'
    convert φ.bijective using 1
    exact congrArg DFunLike.coe hlift_eq

/-- Variant of `exists_adjoin_generator_lift_of_away_algEquiv` taking an isomorphism
`AdjoinRoot p ≃ₐ[k] A[1 / s]` together with `A[1 / e] ≃ₐ[A] A[1 / s]`. -/
theorem exists_adjoin_generator_lift_of_idempotent_away_algEquiv {R B : Type*} [CommRing R]
    [IsLocalRing R] [CommRing B] [Algebra R B] (s : B)
    (e : B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B))
    (he : IsIdempotentElem e)
    (hloc : Localization.Away e ≃ₐ[B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)]
      Localization.Away (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) s))
    (p : (IsLocalRing.ResidueField R)[X]) (hp0 : p.coeff 0 ≠ 0)
    (φ : AdjoinRoot p ≃ₐ[IsLocalRing.ResidueField R]
      Localization.Away
        (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R B)) s)) :
    let mB := (IsLocalRing.maximalIdeal R).map (algebraMap R B)
    let A := B ⧸ mB
    ∃ (y : B) (eLift : Algebra.adjoin R ({y} : Set B)),
      Ideal.Quotient.mk mB (eLift : B) = e ∧
      (∀ b : B, ∃ q ∈ Algebra.adjoin R ({y} : Set B), (eLift : B) * b - q ∈ mB) ∧
      ∃ (hy : aeval (algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB y)) p = 0),
        Function.Bijective (AdjoinRoot.liftAlgHom p
          (Algebra.ofId (IsLocalRing.ResidueField R) (Localization.Away e))
          (algebraMap A (Localization.Away e) (Ideal.Quotient.mk mB y))
          (by simpa [Polynomial.aeval_def] using hy)) := by
  let ψ : AdjoinRoot p ≃ₐ[IsLocalRing.ResidueField R] Localization.Away e :=
    φ.trans (hloc.symm.restrictScalars (IsLocalRing.ResidueField R))
  exact exists_adjoin_generator_lift_of_away_algEquiv e he p hp0 ψ

end Papers.arxiv_2601_04143
