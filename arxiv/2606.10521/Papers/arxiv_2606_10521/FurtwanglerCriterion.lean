module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Digambar Patil, "Unique
   decomposition of orders", arXiv:2606.10521 (v1), https://arxiv.org/abs/2606.10521. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.NormValuation
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder

import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Papers.arxiv_2606_10521.OstrowskiOverrings

/-!
# Furtwängler's Criterion for Conductors of Orders and Relative Orders

Formalization of Section 4, Part 2 ("Furtwängler Criterion for Orders and R-Algebras", lines
696–734) of `Part1-FTO.tex` (`arXiv:2606.10521v1`).
All declarations live inside `namespace Papers.arxiv_2606_10521`.

## Main declarations

- `intAddIdealOrder`, `mem_intAddIdealOrder`, `mem_toRingOfIntegers_intAddIdealOrder`,
  `le_conductor_intAddIdealOrder`, `intAddIdealOrder_le_of_le_conductor`,
  `exists_order_conductor_eq_iff_intAddIdealOrder`: minimal order `ℤ + c` for nonzero `c`.
- `IsFurtwanglerConductor`, `isFurtwanglerConductor_def`, `isFurtwanglerConductor_iff_disj`,
  `exists_order_conductor_eq_iff_isFurtwanglerConductor`: Furtwängler's criterion over `ℤ`.
- `not_exists_order_conductor_mul_prime_quotient_sq`: non-existence remark (`|O/(v*w)| = p^2`).
- `primesOverRel`, `mem_primesOverRel_iff`, `map_heightOneSpectrum_eq_prod_ramificationIdx`,
  `log_absNorm_div_log_absNorm_eq_inertiaDeg`: prime factorization and logarithmic inertia
  degree in a number-field extension `K / J`.
- `IsRelFurtwanglerConductor`, `isRelFurtwanglerConductor_def`,
  `isRelFurtwanglerConductor_iff_disj`,
  `exists_relOrder_conductor_eq_iff_isRelFurtwanglerConductor`: criterion for `𝓞 J`-algebras.
- `exists_counterexample_relFurtwangler_nonDedekind`: counterexample in `ℚ(i)` for non-Dedekind
  base ring `R = ℤ + 2 𝓞 K` and `c = (4)`.

## Source correspondence

- Minimal order `ℤ + c` (lines 705–706): `intAddIdealOrder`, `le_conductor_intAddIdealOrder`,
  `intAddIdealOrder_le_of_le_conductor`.
- Furtwängler's criterion over `ℤ` (Theorem, lines 707–715): `IsFurtwanglerConductor`,
  `isFurtwanglerConductor_iff_disj`, `exists_order_conductor_eq_iff_isFurtwanglerConductor`.
- Non-existence remark (lines 716–718): `not_exists_order_conductor_mul_prime_quotient_sq`.
- Generalized Furtwängler criterion for `R`-algebras (Theorem, lines 721–733):
  `map_heightOneSpectrum_eq_prod_ramificationIdx`,
  `log_absNorm_div_log_absNorm_eq_inertiaDeg`, `IsRelFurtwanglerConductor`,
  `exists_relOrder_conductor_eq_iff_isRelFurtwanglerConductor`,
  `exists_counterexample_relFurtwangler_nonDedekind`.

## Formalization Notes

- In the generalized Furtwängler theorem for `R`-algebra orders (lines 721–733 of
  `arXiv:2606.10521v1`), `R` is stated as an arbitrary subring (order) inside `𝓞 K`, under which
  the criterion fails: in `K = ℚ(i)` with `R = ℤ + 2 𝓞 K` (`ℤ[2i]`) and `c = (4) = v^4`
  (`v = (1 - i)`), the prime `ρ = v ∩ R` satisfies `ρ 𝓞 K = v^2` (`e_{R,v} = 2`) and
  `f_{R,v} = 1` with `v(c) = 4 ≢ 1 [MOD 2]`, yet `2 ∈ O.conductor` for every `R`-algebra order `O`
  so `O.conductor ≠ (4)` (`exists_counterexample_relFurtwangler_nonDedekind`). The theorem is
  repaired by taking `R = 𝓞 J` for a subfield `J ⊆ K` (so `R` is a Dedekind domain).
-/

@[expose] public section

namespace Papers.arxiv_2606_10521

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped NumberField

section MinimalRelOrder


private def relAddIdealSubalgebra (R K : Type*) [CommRing R] [Field K]
    [Algebra R (𝓞 K)] [Algebra R K] [IsScalarTower R (𝓞 K) K] (c : Ideal (𝓞 K)) :
    Subalgebra ℤ K where
  carrier := {x : K | ∃ r : R, ∃ y ∈ c, x = algebraMap R K r + (y : K)}
  mul_mem' := by
    rintro _ _ ⟨r₁, y₁, hy₁, rfl⟩ ⟨r₂, y₂, hy₂, rfl⟩
    refine ⟨r₁ * r₂, algebraMap R (𝓞 K) r₁ * y₂ + algebraMap R (𝓞 K) r₂ * y₁ + y₁ * y₂,
      c.add_mem (c.add_mem (c.mul_mem_left _ hy₂) (c.mul_mem_left _ hy₁))
        (c.mul_mem_left _ hy₂), ?_⟩
    have h₁ : ((algebraMap R (𝓞 K) r₁ : 𝓞 K) : K) = algebraMap R K r₁ :=
      (IsScalarTower.algebraMap_apply R (𝓞 K) K r₁).symm
    have h₂ : ((algebraMap R (𝓞 K) r₂ : 𝓞 K) : K) = algebraMap R K r₂ :=
      (IsScalarTower.algebraMap_apply R (𝓞 K) K r₂).symm
    simp only [map_mul, map_add, RingOfIntegers.coe_eq_algebraMap, h₁, h₂]; ring
  add_mem' := by
    rintro _ _ ⟨r₁, y₁, hy₁, rfl⟩ ⟨r₂, y₂, hy₂, rfl⟩
    exact ⟨r₁ + r₂, y₁ + y₂, c.add_mem hy₁ hy₂, by simp only [map_add]; ring⟩
  algebraMap_mem' a := ⟨(a : R), 0, c.zero_mem, by simp⟩

private noncomputable def relAddIdealOrder (R K : Type*) [CommRing R] [Field K] [NumberField K]
    [Algebra R (𝓞 K)] [Algebra R K] [IsScalarTower R (𝓞 K) K]
    (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) : NumberFieldOrder K where
  toSubalgebra := relAddIdealSubalgebra R K c
  finite := by
    have hle : relAddIdealSubalgebra R K c ≤ integralClosure ℤ K := fun _ ⟨r, y, _, hr⟩ ↦ by
      rw [hr, IsScalarTower.algebraMap_apply R (𝓞 K) K]
      exact add_mem (algebraMap R (𝓞 K) r).2 y.2
    have : Module.Finite ℤ (integralClosure ℤ K) := inferInstanceAs (Module.Finite ℤ (𝓞 K))
    exact Module.Finite.of_injective (Subalgebra.inclusion hle).toLinearMap
      (Subalgebra.inclusion_injective hle)
  spans := by
    obtain ⟨x, hx, hx0⟩ := c.ne_bot_iff.mp hc
    have hxK0 : (x : K) ≠ 0 := fun h ↦ hx0 (RingOfIntegers.coe_injective (by simpa using h))
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz : (x : K)⁻¹ * z ∈ Submodule.span ℚ (integralClosure ℤ K : Set K) := by
      rw [← maximalNumberFieldOrder_toSubalgebra K, (maximalNumberFieldOrder K).spans]
      exact Submodule.mem_top
    have hle : ((LinearMap.mulLeft ℚ (x : K)) '' (integralClosure ℤ K : Set K)) ⊆
        (relAddIdealSubalgebra R K c : Set K) := fun _ ⟨y, hy, h⟩ ↦ h ▸ by
      let yO : 𝓞 K := ⟨y, hy⟩
      refine ⟨0, x * yO, c.mul_mem_right _ hx, ?_⟩
      simp only [LinearMap.mulLeft_apply, map_zero, zero_add]; rfl
    have hmem : (x : K) * ((x : K)⁻¹ * z) ∈
        Submodule.span ℚ (relAddIdealSubalgebra R K c : Set K) :=
      Submodule.span_mono hle (by rw [Submodule.span_image]; exact ⟨_, hz, rfl⟩)
    simpa [mul_inv_cancel_left₀ hxK0] using hmem

/-- **The minimal order `ℤ + c`** attached to a nonzero ideal `c` of `𝓞 K`. -/
noncomputable def intAddIdealOrder (K : Type*) [Field K] [NumberField K]
    (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) : NumberFieldOrder K :=
  let S : Subalgebra ℤ K :=
    { carrier := {x : K | ∃ a : ℤ, ∃ y ∈ c, x = (a : K) + (y : K)}
      mul_mem' := by
        rintro _ _ ⟨a₁, y₁, hy₁, rfl⟩ ⟨a₂, y₂, hy₂, rfl⟩
        refine ⟨a₁ * a₂, (a₁ : 𝓞 K) * y₂ + (a₂ : 𝓞 K) * y₁ + y₁ * y₂, c.add_mem
          (c.add_mem (c.mul_mem_left _ hy₂) (c.mul_mem_left _ hy₁)) (c.mul_mem_left _ hy₂), ?_⟩
        simp only [map_add, map_mul, map_intCast, RingOfIntegers.coe_eq_algebraMap]; push_cast; ring
      add_mem' := fun ⟨a₁, y₁, hy₁, h₁⟩ ⟨a₂, y₂, hy₂, h₂⟩ ↦
        ⟨a₁ + a₂, y₁ + y₂, c.add_mem hy₁ hy₂, by rw [h₁, h₂]; push_cast; ring⟩
      algebraMap_mem' a := ⟨a, 0, c.zero_mem, by simp⟩ }
  { toSubalgebra := S
    finite := by
      have hle : S ≤ integralClosure ℤ K := fun _ ⟨a, y, _, hr⟩ ↦
        hr ▸ add_mem (Subalgebra.intCast_mem _ a) y.2
      have : Module.Finite ℤ (integralClosure ℤ K) := inferInstanceAs (Module.Finite ℤ (𝓞 K))
      exact Module.Finite.of_injective (Subalgebra.inclusion hle).toLinearMap
        (Subalgebra.inclusion_injective hle)
    spans := by
      obtain ⟨x, hx, hx0⟩ := c.ne_bot_iff.mp hc
      have hxK0 : (x : K) ≠ 0 := fun h ↦ hx0 (RingOfIntegers.coe_injective (by simpa using h))
      refine eq_top_iff.mpr fun z _ ↦ ?_
      have hz : (x : K)⁻¹ * z ∈ Submodule.span ℚ (integralClosure ℤ K : Set K) := by
        rw [← maximalNumberFieldOrder_toSubalgebra K, (maximalNumberFieldOrder K).spans]
        exact Submodule.mem_top
      have hle : ((LinearMap.mulLeft ℚ (x : K)) '' (integralClosure ℤ K : Set K)) ⊆
          (S : Set K) := fun _ ⟨y, hy, h⟩ ↦ h ▸ by
        let yO : 𝓞 K := ⟨y, hy⟩
        refine ⟨0, x * yO, c.mul_mem_right _ hx, ?_⟩
        simp only [LinearMap.mulLeft_apply, Int.cast_zero, zero_add]; rfl
      have hmem : (x : K) * ((x : K)⁻¹ * z) ∈ Submodule.span ℚ (S : Set K) :=
        Submodule.span_mono hle (by rw [Submodule.span_image]; exact ⟨_, hz, rfl⟩)
      simpa [mul_inv_cancel_left₀ hxK0] using hmem }

private lemma intAddIdealOrder_eq_relAddIdealOrder {K : Type*} [Field K] [NumberField K]
    (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) : intAddIdealOrder K c hc = relAddIdealOrder ℤ K c hc :=
  NumberFieldOrder.ext (Subalgebra.ext fun _ ↦ Iff.rfl)


variable {K : Type*} [Field K] [NumberField K]

/-- An element of `K` lies in `ℤ + c` iff it is a rational integer plus an element of `c`. -/
@[simp, grind =] theorem mem_intAddIdealOrder {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {x : K} :
    x ∈ (intAddIdealOrder K c hc).toSubalgebra ↔ ∃ a : ℤ, ∃ y ∈ c, x = (a : K) + (y : K) :=
  Iff.rfl

/-- An algebraic integer lies in `(ℤ + c).toRingOfIntegers` iff it is a rational integer plus an
element of `c`. -/
theorem mem_toRingOfIntegers_intAddIdealOrder {c : Ideal (𝓞 K)} (hc : c ≠ ⊥)
    {x : 𝓞 K} :
    x ∈ (intAddIdealOrder K c hc).toRingOfIntegers ↔ ∃ a : ℤ, ∃ y ∈ c, x = (a : 𝓞 K) + y := by
  rw [mem_toRingOfIntegers, mem_intAddIdealOrder hc]
  exact exists_congr fun a ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ by
    rw [← RingOfIntegers.coe_injective.eq_iff]; simp

/-- The ideal `c` is contained in the conductor of `ℤ + c`. -/
theorem le_conductor_intAddIdealOrder (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) :
    c ≤ (intAddIdealOrder K c hc).conductor :=
  ((intAddIdealOrder K c hc).le_conductor_iff c).mpr fun x hx ↦
    (mem_intAddIdealOrder hc).mpr ⟨0, x, hx, by simp⟩

/-- Minimality of `ℤ + c`: any order whose conductor contains `c` contains `ℤ + c`. -/
theorem intAddIdealOrder_le_of_le_conductor {c : Ideal (𝓞 K)} (hc : c ≠ ⊥)
    (O : NumberFieldOrder K) (h : c ≤ O.conductor) :
    (intAddIdealOrder K c hc).toSubalgebra ≤ O.toSubalgebra := fun _ hx ↦ by
  obtain ⟨a, y, hy, rfl⟩ := (mem_intAddIdealOrder hc).mp hx
  exact O.toSubalgebra.add_mem (O.toSubalgebra.algebraMap_mem a) (O.conductor_le_order (h hy))

/-- A nonzero ideal `c` of `𝓞 K` is the conductor of some order in `K` if and only if it is the
conductor of `ℤ + c`. -/
theorem exists_order_conductor_eq_iff_intAddIdealOrder {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) :
    (∃ O : NumberFieldOrder K, O.conductor = c) ↔ (intAddIdealOrder K c hc).conductor = c :=
  ⟨fun ⟨O, hO⟩ ↦ le_antisymm
      ((conductor_mono (intAddIdealOrder_le_of_le_conductor hc O hO.symm.le)).trans hO.le)
      (le_conductor_intAddIdealOrder c hc),
    fun h ↦ ⟨intAddIdealOrder K c hc, h⟩⟩



end MinimalRelOrder

section RelativeRamificationAndInertia


variable (J K : Type*) [Field J] [NumberField J] [Field K] [NumberField K] [Algebra J K]

/-- The set of height-one prime ideals of `𝓞 K` lying over a height-one prime `ρ` of `𝓞 J` is
finite. -/
theorem finite_setOf_liesOver_ringOfIntegers
    (ρ : IsDedekindDomain.HeightOneSpectrum (𝓞 J)) :
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | v.asIdeal.LiesOver ρ.asIdeal}.Finite := by
  have : ρ.asIdeal.IsMaximal := ρ.isPrime.isMaximal ρ.ne_bot
  have hfin : (ρ.asIdeal.primesOver (𝓞 K)).Finite := by
    rw [← IsDedekindDomain.coe_primesOverFinset ρ.ne_bot]
    exact (IsDedekindDomain.primesOverFinset ρ.asIdeal (𝓞 K)).finite_toSet
  exact (hfin.preimage IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn).subset
    fun v hv ↦ ⟨v.isPrime, hv⟩

/-- The finite set of height-one prime ideals of `𝓞 K` lying over a height-one prime `ρ` of
`𝓞 J`. -/
noncomputable def primesOverRel (ρ : IsDedekindDomain.HeightOneSpectrum (𝓞 J)) :
    Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  (finite_setOf_liesOver_ringOfIntegers J K ρ).toFinset

/-- Unfolding lemma for `primesOverRel`. -/
lemma primesOverRel_def (ρ : IsDedekindDomain.HeightOneSpectrum (𝓞 J)) :
    primesOverRel J K ρ = (finite_setOf_liesOver_ringOfIntegers J K ρ).toFinset := rfl

variable {J K}

/-- Membership in `primesOverRel J K ρ` characterizes lying over `ρ.asIdeal`. -/
@[simp, grind =] theorem mem_primesOverRel_iff
    {ρ : IsDedekindDomain.HeightOneSpectrum (𝓞 J)}
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} :
    v ∈ primesOverRel J K ρ ↔ v.asIdeal.LiesOver ρ.asIdeal :=
  Set.Finite.mem_toFinset _

/-- Prime factorization of an extended height-one prime `ρ` of `𝓞 J` in `𝓞 K`:
`ρ 𝓞 K = ∏ v, v ^ e_{J, v}` over all `v ∈ primesOverRel J K ρ`. -/
theorem map_heightOneSpectrum_eq_prod_ramificationIdx
    (ρ : IsDedekindDomain.HeightOneSpectrum (𝓞 J)) :
    ρ.asIdeal.map (algebraMap (𝓞 J) (𝓞 K)) =
      ∏ v ∈ primesOverRel J K ρ, v.asIdeal ^ v.asIdeal.ramificationIdx (𝓞 J) := by
  classical
  have hmap_ne : ρ.asIdeal.map (algebraMap (𝓞 J) (𝓞 K)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).not.mpr ρ.ne_bot
  let s := UniqueFactorizationMonoid.normalizedFactors (ρ.asIdeal.map (algebraMap (𝓞 J) (𝓞 K)))
  rw [← Ideal.prod_normalizedFactors_eq_self hmap_ne, Finset.prod_multiset_count]
  let f : Ideal (𝓞 K) → Ideal (𝓞 K) := fun P ↦ P ^ s.count P
  let T := (primesOverRel J K ρ).image IsDedekindDomain.HeightOneSpectrum.asIdeal
  have hsub : ∏ P ∈ s.toFinset, f P = ∏ P ∈ s.toFinset ∪ T, f P :=
    Finset.prod_subset Finset.subset_union_left fun P _ hPn ↦ by
      simp [f, Multiset.count_eq_zero.mpr (by simpa using hPn)]
  have hsup : ∏ P ∈ T, f P = ∏ P ∈ s.toFinset ∪ T, f P := by
    refine Finset.prod_subset Finset.subset_union_right fun P hPu hPn ↦ ?_
    have hPs : P ∈ s := (Finset.mem_union.mp hPu).elim Multiset.mem_toFinset.mp (absurd · hPn)
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hPs
    have : ρ.asIdeal.IsMaximal := ρ.isPrime.isMaximal ρ.ne_bot
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨P, Ideal.isPrime_of_prime hp, by simpa [Ideal.zero_eq_bot] using hp.ne_zero⟩
    have hlo : P.LiesOver ρ.asIdeal := (Ideal.liesOver_iff_dvd_map v.isPrime.ne_top).mpr
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPs)
    exact False.elim (hPn (Finset.mem_image.mpr ⟨v, mem_primesOverRel_iff.mpr hlo, rfl⟩))
  change ∏ P ∈ s.toFinset, f P = _
  rw [hsub, ← hsup, Finset.prod_image (fun _ _ _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have : v.asIdeal.LiesOver ρ.asIdeal := mem_primesOverRel_iff.mp hv
  change v.asIdeal ^ s.count v.asIdeal = v.asIdeal ^ v.asIdeal.ramificationIdx (𝓞 J)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count ρ.asIdeal v.asIdeal hmap_ne]

/-- Logarithmic inertia formula for a prime `v` of `𝓞 K` lying over a prime `ρ` of `𝓞 J`:
`log(Nm(v)) / log(Nm(ρ)) = f_{J, v}`. -/
theorem log_absNorm_div_log_absNorm_eq_inertiaDeg
    {ρ : IsDedekindDomain.HeightOneSpectrum (𝓞 J)}
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal.LiesOver ρ.asIdeal) :
    Real.log (Ideal.absNorm v.asIdeal) / Real.log (Ideal.absNorm ρ.asIdeal) =
      (v.asIdeal.inertiaDeg (𝓞 J) : ℝ) := by
  have : Finite (𝓞 J ⧸ ρ.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient ρ.ne_bot
  have : Nontrivial (𝓞 J ⧸ ρ.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr ρ.isPrime.ne_top
  have hlog_pos : 0 < Real.log (Ideal.absNorm ρ.asIdeal) :=
    Real.log_pos (by rw [Ideal.absNorm_eq_natCard]; exact_mod_cast Finite.one_lt_card)
  have hcast : (Ideal.absNorm v.asIdeal : ℝ) =
      (Ideal.absNorm ρ.asIdeal : ℝ) ^ v.asIdeal.inertiaDeg (𝓞 J) := by
    exact_mod_cast (Ideal.absNorm_pow_inertiaDeg ρ.asIdeal v.asIdeal).symm
  rw [hcast, Real.log_pow, mul_div_cancel_right₀ _ hlog_pos.ne']


end RelativeRamificationAndInertia

section UnifiedFurtwanglerEngine


open IsDedekindDomain UniqueFactorizationMonoid

private lemma comap_ne_bot_of_ne_bot' {R K : Type*} [CommRing R] [Nontrivial R]
    [Field K] [Algebra R (𝓞 K)] [Module.Finite R (𝓞 K)]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    I.comap (algebraMap R (𝓞 K)) ≠ ⊥ := by
  obtain ⟨x, hxI, hx0⟩ := I.ne_bot_iff.mp hI
  exact Ideal.under_ne_bot_of_algebraic_mem hx0 hxI
    ((Algebra.IsIntegral.of_finite R (𝓞 K)).isIntegral x).isAlgebraic

private lemma multiset_prod_comap_le {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (t : Multiset (Ideal B)) : (t.map (Ideal.comap f)).prod ≤ t.prod.comap f := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons P t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
    rw [Ideal.mem_comap, map_mul]; exact Ideal.mul_mem_mul ha (ih hb)

private lemma erase_prod_spec {K : Type*} [Field K] [NumberField K]
    {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal ∣ c) :
    let I_v := ((normalizedFactors c).erase v.asIdeal).prod
    v.asIdeal * I_v = c ∧ I_v ≠ ⊥ ∧ c ≤ I_v ∧
      (normalizedFactors I_v).count v.asIdeal = (normalizedFactors c).count v.asIdeal - 1 ∧
      ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v →
        (normalizedFactors I_v).count w.asIdeal = (normalizedFactors c).count w.asIdeal := by
  have hv_mem : v.asIdeal ∈ normalizedFactors c :=
    (mem_normalizedFactors_iff hc).mpr ⟨v.prime, hv⟩
  have hnf : normalizedFactors ((normalizedFactors c).erase v.asIdeal).prod =
      (normalizedFactors c).erase v.asIdeal :=
    normalizedFactors_prod_of_prime fun Q hQ ↦
      prime_of_normalized_factor Q (Multiset.erase_subset _ _ hQ)
  have hvI : v.asIdeal * ((normalizedFactors c).erase v.asIdeal).prod = c := by
    rw [← Multiset.prod_cons, Multiset.cons_erase hv_mem, Ideal.prod_normalizedFactors_eq_self hc]
  refine ⟨hvI, fun h0 ↦ hc (by rw [← hvI, h0, Ideal.mul_bot]), ?_, ?_, ?_⟩
  · conv_lhs => rw [← hvI]
    exact Ideal.mul_le_right
  · rw [hnf, Multiset.count_erase_self]
  · intro w hw; rw [hnf, Multiset.count_erase_of_ne (fun h ↦ hw (HeightOneSpectrum.ext h))]

private lemma finite_ideal_quotient_ideal {S : Type*} [CommRing S] [Ring.HasFiniteQuotients S]
    {I J : Ideal S} (hJ : J ≠ ⊥) : Finite (↥I ⧸ Submodule.comap I.subtype J) := by
  have hinj : Function.Injective
      (Submodule.mapQ (Submodule.comap I.subtype J) J I.subtype (fun _ hr ↦ hr)) := by
    rw [← LinearMap.ker_eq_bot]; refine eq_bot_iff.mpr fun q hq ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr hq
  have hfin : Finite (S ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  exact Finite.of_injective _ hinj

private lemma natCard_quotient_ideal_div_mul (S : Type*) [CommRing S] [IsDedekindDomain S]
    [Infinite S] [Ring.HasFiniteQuotients S] {I P : Ideal S} (hI : I ≠ ⊥) :
    Nat.card (↥I ⧸ Submodule.comap I.subtype (P * I)) = Nat.card (S ⧸ P) := by
  have hle : (P * I : Submodule S S) ≤ I := (Ideal.mul_le_right : P * I ≤ I)
  let f : ↥I →ₗ[S] Submodule.map (P * I).mkQ I :=
    { toFun := fun x ↦ ⟨(P * I).mkQ x.1, Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1)
      map_smul' := fun s a ↦ Subtype.ext (map_smul _ s a.1) }
  have hsurj : Function.Surjective f := fun ⟨_, ⟨z, hz, rfl⟩⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext rfl⟩
  have hker : LinearMap.ker f = Submodule.comap I.subtype (P * I) := by
    ext x; rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero]
    change (P * I).mkQ x.1 = 0 ↔ x.1 ∈ P * I
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)
  have hcard := Submodule.card_quotient_mul_card_quotient I (P * I) hle
  rw [← Nat.card_congr e.toEquiv, ← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard,
    map_mul Ideal.absNorm, Ideal.absNorm_eq_natCard P, Ideal.absNorm_eq_natCard I] at hcard
  have hfin : Finite (S ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hcard

private lemma multiset_eq_cons_of_le_of_le_cons {α : Type*}
    {A B : Multiset α} {a : α} (hle₁ : A ≤ B) (hle₂ : B ≤ a ::ₘ A) (hne : A ≠ B) :
    B = a ::ₘ A := by
  classical
  let D := B - A
  have hDA : D + A = B := tsub_add_cancel_of_le hle₁
  have hD_ne : D ≠ 0 := fun h0 ↦ hne (by rw [← hDA, h0, zero_add])
  have hD_le : D ≤ {a} := by
    rw [← hDA, ← Multiset.singleton_add, add_comm {a} A, add_comm D A] at hle₂
    exact (add_le_add_iff_left A).mp hle₂
  have hD_card : D.card = 1 := le_antisymm
    ((Multiset.card_le_card hD_le).trans_eq (Multiset.card_singleton a))
    (Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hD_ne))
  obtain ⟨q, hq⟩ := Multiset.card_eq_one.mp hD_card
  have hqa : q = a :=
    Multiset.mem_singleton.mp ((Multiset.subset_of_le hD_le) (hq ▸ Multiset.mem_singleton_self q))
  rw [← hDA, hq, hqa, Multiset.singleton_add]

private lemma count_map_span_singleton_eq {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [NumberField K] [Algebra R (𝓞 K)] [Module.Finite R (𝓞 K)]
    [FaithfulSMul R (𝓞 K)]
    {r : R} (hr : r ≠ 0) (w : HeightOneSpectrum (𝓞 K)) :
    (normalizedFactors (Ideal.span {(algebraMap R (𝓞 K) r)})).count w.asIdeal =
      (normalizedFactors (Ideal.span {r})).count (w.asIdeal.under R) *
        w.asIdeal.ramificationIdx R := by
  have : Algebra.IsIntegral R (𝓞 K) := Algebra.IsIntegral.of_finite R (𝓞 K)
  let ρ := w.asIdeal.under R
  have hρ_ne : ρ ≠ ⊥ := (w.under R).ne_bot
  have hρ_max : ρ.IsMaximal := (w.under R).isPrime.isMaximal hρ_ne
  have hrI : Ideal.span {r} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hr
  obtain ⟨𝔟, hcop, hfac⟩ := Ideal.eq_prime_pow_mul_coprime hrI ρ
  set k := (normalizedFactors (Ideal.span {r})).count ρ
  have hinj := FaithfulSMul.algebraMap_injective R (𝓞 K)
  have hmap_ρ_ne : ρ.map (algebraMap R (𝓞 K)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hρ_ne
  have hmap_𝔟_ne : 𝔟.map (algebraMap R (𝓞 K)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr fun h0 ↦ hrI (by rw [hfac, h0, Ideal.mul_bot])
  have hcop_w : w.asIdeal ⊔ 𝔟.map (algebraMap R (𝓞 K)) = ⊤ := eq_top_iff.mpr
    ((by rw [← Ideal.map_sup, hcop, Ideal.map_top] :
      ρ.map (algebraMap R (𝓞 K)) ⊔ 𝔟.map (algebraMap R (𝓞 K)) = ⊤).symm.trans_le
      (sup_le_sup_right (Ideal.map_le_iff_le_comap.mpr le_rfl) _))
  have hcnt_𝔟 : (normalizedFactors (𝔟.map (algebraMap R (𝓞 K)))).count w.asIdeal = 0 :=
    Multiset.count_eq_zero.mpr fun hmem ↦ w.isPrime.ne_top (by
      rw [← hcop_w, sup_of_le_left (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hmem))])
  have hmap_eq : Ideal.span {algebraMap R (𝓞 K) r} =
      (ρ.map (algebraMap R (𝓞 K))) ^ k * (𝔟.map (algebraMap R (𝓞 K))) := by
    rw [← show (Ideal.span {r}).map (algebraMap R (𝓞 K)) = Ideal.span {algebraMap R (𝓞 K) r} by
      simp [Ideal.map_span], hfac, Ideal.map_mul, Ideal.map_pow]
  rw [hmap_eq, normalizedFactors_mul (pow_ne_zero k hmap_ρ_ne) hmap_𝔟_ne, Multiset.count_add,
    hcnt_𝔟, add_zero, normalizedFactors_pow, Multiset.count_nsmul,
    ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count ρ w.asIdeal hmap_ρ_ne]

private lemma count_comap_le_iff {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [NumberField K] [Algebra R (𝓞 K)] [Module.Finite R (𝓞 K)]
    [FaithfulSMul R (𝓞 K)]
    {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (ρ : HeightOneSpectrum R) (m : ℕ) :
    (normalizedFactors (J.comap (algebraMap R (𝓞 K)))).count ρ.asIdeal ≤ m ↔
      ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver ρ.asIdeal →
        (normalizedFactors J).count w.asIdeal ≤ m * w.asIdeal.ramificationIdx R := by
  classical
  have : Algebra.IsIntegral R (𝓞 K) := Algebra.IsIntegral.of_finite R (𝓞 K)
  have hinj := FaithfulSMul.algebraMap_injective R (𝓞 K)
  let J_R := J.comap (algebraMap R (𝓞 K)); have hJR_ne : J_R ≠ ⊥ := comap_ne_bot_of_ne_bot' hJ
  refine ⟨fun hcnt w hw ↦ ?_, fun hall ↦ ?_⟩
  · set k := (normalizedFactors J_R).count ρ.asIdeal
    have hnot_le : ¬ J_R ≤ ρ.asIdeal ^ (k + 1) := fun hle ↦ by
      have hcnt_le := (Multiset.le_iff_count.mp ((dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero (k + 1) ρ.ne_bot) hJR_ne).mp (Ideal.dvd_iff_le.mpr hle))) ρ.asIdeal
      rw [normalizedFactors_pow, normalizedFactors_irreducible ρ.irreducible, normalize_eq,
        Multiset.nsmul_singleton, Multiset.count_replicate_self] at hcnt_le; omega
    obtain ⟨r, hrJ, hrnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hr0 : r ≠ 0 := fun h0 ↦ hrnot (h0 ▸ (ρ.asIdeal ^ (k + 1)).zero_mem)
    have hr_cnt : (normalizedFactors (Ideal.span {r})).count ρ.asIdeal ≤ k := by
      by_contra! hgt
      have hdvd : ρ.asIdeal ^ (k + 1) ∣ Ideal.span {r} := by
        rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero (k + 1) ρ.ne_bot)
          (by simpa [Ideal.span_singleton_eq_bot] using hr0), normalizedFactors_pow,
          normalizedFactors_irreducible ρ.irreducible, normalize_eq, Multiset.nsmul_singleton,
          ← Multiset.le_count_iff_replicate_le]; omega
      exact hrnot ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdvd))
    have hc_le := Ideal.count_le_of_ideal_ge
      ((Ideal.span_singleton_le_iff_mem J).mpr (Ideal.mem_comap.mp hrJ))
      (by simpa [Ideal.span_singleton_eq_bot] using fun h0 ↦ hr0 (hinj (by simpa using h0)))
      w.asIdeal
    rw [count_map_span_singleton_eq hr0 w, ← Ideal.over_def w.asIdeal ρ.asIdeal] at hc_le
    exact hc_le.trans (Nat.mul_le_mul_right _ (hr_cnt.trans hcnt))
  · let s := normalizedFactors J
    let s₁ := s.filter (fun P ↦ P.under R = ρ.asIdeal)
    let s₂ := s.filter (fun P ↦ P.under R ≠ ρ.asIdeal)
    have hJ₁₂ : s₁.prod * s₂.prod = J := by
      rw [← Multiset.prod_add,
        Multiset.filter_add_not (fun P : Ideal (𝓞 K) ↦ P.under R = ρ.asIdeal) s,
        Ideal.prod_normalizedFactors_eq_self hJ]
    have hJ₁_ne : s₁.prod ≠ ⊥ := fun h0 ↦ hJ (by rw [← hJ₁₂, h0, Ideal.bot_mul])
    have hs₁_prime : ∀ P ∈ s₁, Prime P :=
      fun P hP ↦ prime_of_normalized_factor P (Multiset.filter_subset _ s hP)
    have hle_J₁ : (ρ.asIdeal ^ m).map (algebraMap R (𝓞 K)) ≤ s₁.prod := by
      rw [Ideal.map_pow, ← Ideal.dvd_iff_le,
        dvd_iff_normalizedFactors_le_normalizedFactors hJ₁_ne
          (pow_ne_zero m ((Ideal.map_eq_bot_iff_of_injective hinj).not.mpr ρ.ne_bot)),
        normalizedFactors_prod_of_prime hs₁_prime, Multiset.le_iff_count]
      intro P; by_cases hP : P ∈ s₁
      · have hp := hs₁_prime P hP
        let w : HeightOneSpectrum (𝓞 K) :=
          ⟨P, Ideal.isPrime_of_prime hp, by simpa [Ideal.zero_eq_bot] using hp.ne_zero⟩
        have : P.LiesOver ρ.asIdeal := ⟨(Multiset.mem_filter.mp hP).2.symm⟩
        have hmap_ρ_ne : ρ.asIdeal.map (algebraMap R (𝓞 K)) ≠ ⊥ :=
          (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr ρ.ne_bot
        rw [normalizedFactors_pow, Multiset.count_nsmul,
          ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count ρ.asIdeal P hmap_ρ_ne]
        exact (Multiset.count_le_of_le _ (Multiset.filter_le _ _)).trans (hall w this)
      · rw [Multiset.count_eq_zero.mpr hP]; exact Nat.zero_le _
    let 𝔟 := s₂.prod.comap (algebraMap R (𝓞 K))
    have h𝔟_ne : 𝔟 ≠ ⊥ := comap_ne_bot_of_ne_bot' fun h0 ↦ hJ (by rw [← hJ₁₂, h0, Ideal.mul_bot])
    have h𝔟_not_le : ¬ 𝔟 ≤ ρ.asIdeal := fun hle ↦ by
      obtain ⟨I, hI_mem, hI_le⟩ := ρ.isPrime.multiset_prod_le.mp
        ((multiset_prod_comap_le (algebraMap R (𝓞 K)) s₂).trans hle)
      obtain ⟨P, hPs₂, rfl⟩ := Multiset.mem_map.mp hI_mem
      have hp := prime_of_normalized_factor P (Multiset.filter_subset _ s hPs₂)
      have hcomap_max : (P.comap (algebraMap R (𝓞 K))).IsMaximal :=
        ((Ideal.isPrime_of_prime hp).comap (algebraMap R (𝓞 K))).isMaximal
          (comap_ne_bot_of_ne_bot' (by simpa [Ideal.zero_eq_bot] using hp.ne_zero))
      exact (Multiset.mem_filter.mp hPs₂).2 (hcomap_max.eq_of_le ρ.isPrime.ne_top hI_le)
    have hcnt_𝔟 : (normalizedFactors 𝔟).count ρ.asIdeal = 0 :=
      Multiset.count_eq_zero.mpr fun hmem ↦
        h𝔟_not_le (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hmem))
    have hcnt_le := Ideal.count_le_of_ideal_ge (by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_mul, ← hJ₁₂]
      exact Ideal.mul_mono hle_J₁ Ideal.map_comap_le : ρ.asIdeal ^ m * 𝔟 ≤ J_R)
      (mul_ne_zero (pow_ne_zero m ρ.ne_bot) h𝔟_ne) ρ.asIdeal
    rw [normalizedFactors_mul (pow_ne_zero m ρ.ne_bot) h𝔟_ne, Multiset.count_add, hcnt_𝔟,
      add_zero, normalizedFactors_pow, normalizedFactors_irreducible ρ.irreducible, normalize_eq,
      Multiset.nsmul_singleton, Multiset.count_replicate_self] at hcnt_le
    exact hcnt_le

private def IsDedekindFurtwangler (R : Type*) {K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [NumberField K] [Algebra R (𝓞 K)] [Algebra.IsIntegral R (𝓞 K)]
    (c : Ideal (𝓞 K)) : Prop :=
  c ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ c → v.asIdeal.inertiaDeg R = 1 →
    (normalizedFactors c).count v.asIdeal ≡ 1 [MOD v.asIdeal.ramificationIdx R] →
    ∃ w : HeightOneSpectrum (𝓞 K), w ≠ v ∧ w.asIdeal.LiesOver (v.under R).asIdeal ∧
      (((normalizedFactors c).count v.asIdeal : ℚ) - 1) / (v.asIdeal.ramificationIdx R : ℚ) <
        ((normalizedFactors c).count w.asIdeal : ℚ) / (w.asIdeal.ramificationIdx R : ℚ)

private lemma mem_conductor_relAddIdealOrder_iff {R K : Type*} [CommRing R]
    [Field K] [NumberField K] [Algebra R (𝓞 K)] [Algebra R K] [IsScalarTower R (𝓞 K) K]
    {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) (I : Ideal (𝓞 K)) :
    I ≤ (relAddIdealOrder R K c hc).conductor ↔
      ∀ x ∈ I, ∃ r : R, algebraMap R (𝓞 K) r - x ∈ c := by
  rw [(relAddIdealOrder R K c hc).le_conductor_iff I]
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨r, y, hy, hxy⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hrx⟩ ↦ ?_⟩
  · have hx : x = algebraMap R (𝓞 K) r + y := RingOfIntegers.coe_injective (by
      rw [map_add, ← IsScalarTower.algebraMap_apply R (𝓞 K) K]; exact hxy)
    simpa [hx] using c.neg_mem hy
  · exact ⟨r, x - algebraMap R (𝓞 K) r, by simpa using c.neg_mem hrx,
      by rw [IsScalarTower.algebraMap_apply R (𝓞 K) K]; simp⟩

private def quotComapAddHom {R K : Type*} [CommRing R] [Field K]
    [Algebra R (𝓞 K)] (I c : Ideal (𝓞 K)) :
    ↥(I.comap (algebraMap R (𝓞 K))) ⧸
        (Submodule.comap (I.comap (algebraMap R (𝓞 K))).subtype
          (c.comap (algebraMap R (𝓞 K)))).toAddSubgroup →+
      ↥I ⧸ Submodule.comap I.subtype c :=
  let ι := algebraMap R (𝓞 K)
  QuotientAddGroup.lift (Submodule.comap (I.comap ι).subtype (c.comap ι)).toAddSubgroup
    { toFun := fun r ↦ Submodule.Quotient.mk (⟨ι r.1, r.2⟩ : ↥I)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add ι a.1 b.1) }
    fun r hr ↦ by
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap] at hr
      change Submodule.Quotient.mk (⟨ι r.1, r.2⟩ : ↥I) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; exact hr

private lemma quotComapAddHom_injective {R K : Type*} [CommRing R] [Field K]
    [Algebra R (𝓞 K)] (I c : Ideal (𝓞 K)) : Function.Injective (quotComapAddHom (R := R) I c) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  refine Quotient.inductionOn q (fun r hq' ↦ ?_) hq
  change Submodule.Quotient.mk (⟨algebraMap R (𝓞 K) r.1, r.2⟩ : ↥I) = 0 at hq'
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq'
  exact (QuotientAddGroup.eq_zero_iff _).mpr hq'

private lemma quotComapAddHom_surjective_iff {R K : Type*} [CommRing R] [Field K] [NumberField K]
    [Algebra R (𝓞 K)] [Algebra R K] [IsScalarTower R (𝓞 K) K]
    {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {I : Ideal (𝓞 K)} (hle : c ≤ I) :
    Function.Surjective (quotComapAddHom (R := R) I c) ↔
      I ≤ (relAddIdealOrder R K c hc).conductor := by
  rw [mem_conductor_relAddIdealOrder_iff hc I]
  refine ⟨fun hsurj x hx ↦ ?_, fun hle' q ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hsurj (Submodule.Quotient.mk (⟨x, hx⟩ : ↥I))
    refine Quotient.inductionOn q (fun r hq' ↦ ?_) hq
    change Submodule.Quotient.mk (⟨algebraMap R (𝓞 K) r.1, r.2⟩ : ↥I) =
      Submodule.Quotient.mk (⟨x, hx⟩ : ↥I) at hq'
    rw [Submodule.Quotient.eq, Submodule.mem_comap] at hq'; exact ⟨r.1, hq'⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q; obtain ⟨r, hrx⟩ := hle' x hx
    have hr_mem : r ∈ I.comap (algebraMap R (𝓞 K)) := by
      change algebraMap R (𝓞 K) r ∈ I; simpa using I.add_mem (hle hrx) hx
    refine ⟨QuotientAddGroup.mk (⟨r, hr_mem⟩ : ↥(I.comap (algebraMap R (𝓞 K)))), ?_⟩
    change Submodule.Quotient.mk (⟨algebraMap R (𝓞 K) r, hr_mem⟩ : ↥I) =
      Submodule.Quotient.mk (⟨x, hx⟩ : ↥I)
    rw [Submodule.Quotient.eq, Submodule.mem_comap]; exact hrx

private lemma card_quotComap_eq {R K : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]
    [Ring.HasFiniteQuotients R] [Field K] [NumberField K] [Algebra R (𝓞 K)]
    {I c : Ideal (𝓞 K)} {v : HeightOneSpectrum (𝓞 K)}
    {ρ : HeightOneSpectrum R} (hI : I ≠ ⊥) (hvI : v.asIdeal * I = c)
    (hJI : I.comap (algebraMap R (𝓞 K)) ≠ ⊥)
    (hJc : c.comap (algebraMap R (𝓞 K)) = ρ.asIdeal * I.comap (algebraMap R (𝓞 K))) :
    Nat.card (↥(I.comap (algebraMap R (𝓞 K))) ⧸
        (Submodule.comap (I.comap (algebraMap R (𝓞 K))).subtype
          (c.comap (algebraMap R (𝓞 K)))).toAddSubgroup) = Ideal.absNorm ρ.asIdeal ∧
      Nat.card (↥I ⧸ Submodule.comap I.subtype c) = Ideal.absNorm v.asIdeal := by
  have h1 : Nat.card (↥(I.comap (algebraMap R (𝓞 K))) ⧸
      (Submodule.comap (I.comap (algebraMap R (𝓞 K))).subtype
        (c.comap (algebraMap R (𝓞 K)))).toAddSubgroup) = Ideal.absNorm ρ.asIdeal := by
    change Nat.card (↥(I.comap (algebraMap R (𝓞 K))) ⧸
      Submodule.comap (I.comap (algebraMap R (𝓞 K))).subtype
        (c.comap (algebraMap R (𝓞 K)))) = _
    rw [hJc, natCard_quotient_ideal_div_mul R hJI, Ideal.absNorm_eq_natCard]
  exact ⟨h1, by rw [← hvI, natCard_quotient_ideal_div_mul (𝓞 K) hI, Ideal.absNorm_eq_natCard]⟩

private lemma sub_one_div_eq_of_eq_mul_add_one {a m e : ℕ} (he : 0 < e) (h : a = m * e + 1) :
    ((a : ℚ) - 1) / (e : ℚ) = (m : ℚ) := by
  rw [h]; push_cast; field_simp [(by exact_mod_cast he.ne' : (e : ℚ) ≠ 0)]; ring

section

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]
  [Ring.HasFiniteQuotients R] [Field K] [NumberField K]
  [Algebra R (𝓞 K)] [Algebra R K] [IsScalarTower R (𝓞 K) K]
  [Module.Finite R (𝓞 K)] [FaithfulSMul R (𝓞 K)]
  [Algebra.IsIntegral R (𝓞 K)]

private lemma le_conductor_erase_of_local_failure {c : Ideal (𝓞 K)} (hc : c ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal ∣ c)
    (hle : ((normalizedFactors c).erase v.asIdeal).prod ≤ (relAddIdealOrder R K c hc).conductor) :
    v.asIdeal.inertiaDeg R = 1 ∧
      (normalizedFactors c).count v.asIdeal ≡ 1 [MOD v.asIdeal.ramificationIdx R] ∧
      ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.asIdeal.LiesOver (v.under R).asIdeal →
        ((normalizedFactors c).count w.asIdeal : ℚ) / (w.asIdeal.ramificationIdx R : ℚ) ≤
          (((normalizedFactors c).count v.asIdeal : ℚ) - 1) /
            (v.asIdeal.ramificationIdx R : ℚ) := by
  classical
  obtain ⟨hvI, hI_ne, hc_le_I, hcnt_v, hcnt_ne⟩ := erase_prod_spec hc v hv
  let I_v := ((normalizedFactors c).erase v.asIdeal).prod
  let J_I := I_v.comap (algebraMap R (𝓞 K)); let J_c := c.comap (algebraMap R (𝓞 K))
  have hJI_ne : J_I ≠ ⊥ := comap_ne_bot_of_ne_bot' hI_ne
  have hJc_ne : J_c ≠ ⊥ := comap_ne_bot_of_ne_bot' hc
  have hgQ_inj := quotComapAddHom_injective (R := R) I_v c
  have hgQ_surj := (quotComapAddHom_surjective_iff (R := R) hc hc_le_I).mpr hle
  let ρ := v.under R; have : v.asIdeal.LiesOver ρ.asIdeal := ⟨rfl⟩
  have hev_pos : 0 < v.asIdeal.ramificationIdx R := Ideal.ramificationIdx_pos R v.asIdeal
  have hρJI_le : ρ.asIdeal * J_I ≤ J_c := Ideal.mul_le.mpr fun s hs r hr ↦ by
    change algebraMap R (𝓞 K) (s * r) ∈ c; rw [map_mul, ← hvI]; exact Ideal.mul_mem_mul hs hr
  have hJc_ne_JI : J_c ≠ J_I := fun heq ↦ by
    have : Subsingleton (↥J_I ⧸ (Submodule.comap J_I.subtype J_c).toAddSubgroup) :=
      QuotientAddGroup.subsingleton_iff.mpr (eq_top_iff.mpr fun r _ ↦ heq.symm.le r.2)
    have : Subsingleton (↥I_v ⧸ Submodule.comap I_v.subtype c) :=
      (Equiv.ofBijective (quotComapAddHom (R := R) I_v c) ⟨hgQ_inj, hgQ_surj⟩).symm.subsingleton
    have hcard_one : Nat.card (↥I_v ⧸ Submodule.comap I_v.subtype c) = 1 := Nat.card_unique
    rw [← hvI, natCard_quotient_ideal_div_mul (𝓞 K) hI_ne,
      ← Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_one_iff] at hcard_one
    exact v.isPrime.ne_top hcard_one
  have hnf_Jc : normalizedFactors J_c = ρ.asIdeal ::ₘ normalizedFactors J_I :=
    multiset_eq_cons_of_le_of_le_cons
      ((dvd_iff_normalizedFactors_le_normalizedFactors hJI_ne hJc_ne).mp
        (Ideal.dvd_iff_le.mpr (Ideal.comap_mono hc_le_I)))
      (by
        have h := (dvd_iff_normalizedFactors_le_normalizedFactors hJc_ne
          (mul_ne_zero ρ.ne_bot hJI_ne)).mp (Ideal.dvd_iff_le.mpr hρJI_le)
        rwa [normalizedFactors_mul ρ.ne_bot hJI_ne, normalizedFactors_irreducible ρ.irreducible,
          normalize_eq, Multiset.singleton_add] at h)
      (fun h ↦ hJc_ne_JI ((Ideal.prod_normalizedFactors_eq_self hJc_ne).symm.trans
        (h ▸ Ideal.prod_normalizedFactors_eq_self hJI_ne)))
  have hJc_eq : J_c = ρ.asIdeal * J_I := by
    rw [← Ideal.prod_normalizedFactors_eq_self hJc_ne, hnf_Jc, Multiset.prod_cons,
      Ideal.prod_normalizedFactors_eq_self hJI_ne]
  have hf_eq : v.asIdeal.inertiaDeg R = 1 := by
    obtain ⟨h1, h2⟩ := card_quotComap_eq hI_ne hvI hJI_ne hJc_eq
    have hcard_eq := Nat.card_congr (Equiv.ofBijective _ ⟨hgQ_inj, hgQ_surj⟩)
    rw [h1, h2] at hcard_eq
    have hpow := Ideal.absNorm_pow_inertiaDeg ρ.asIdeal v.asIdeal; rw [← hcard_eq] at hpow
    have : Finite (R ⧸ ρ.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient ρ.ne_bot
    have : Nontrivial (R ⧸ ρ.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr ρ.isPrime.ne_top
    have hgt : 1 < Ideal.absNorm ρ.asIdeal := by
      rw [Ideal.absNorm_eq_natCard]; exact Finite.one_lt_card
    exact Nat.pow_right_injective hgt (by simpa using hpow)
  set m := (normalizedFactors J_I).count ρ.asIdeal
  have hm_Jc : (normalizedFactors J_c).count ρ.asIdeal = m + 1 := by
    rw [hnf_Jc, Multiset.count_cons_self]
  have hI_all := (count_comap_le_iff hI_ne ρ m).mp le_rfl
  have hc_not : ¬ (normalizedFactors J_c).count ρ.asIdeal ≤ m := by omega
  rw [count_comap_le_iff hc ρ m] at hc_not; push Not at hc_not
  obtain ⟨w₀, hw₀_lo, hw₀_lt⟩ := hc_not
  have hw₀_eq : w₀ = v := by
    by_contra hne; have hle_w₀ := hI_all w₀ hw₀_lo; rw [hcnt_ne w₀ hne] at hle_w₀; omega
  rw [hw₀_eq] at hw₀_lt
  have hv_le : (normalizedFactors c).count v.asIdeal - 1 ≤ m * v.asIdeal.ramificationIdx R := by
    simpa [hcnt_v] using hI_all v ⟨rfl⟩
  have hv_eq : (normalizedFactors c).count v.asIdeal = m * v.asIdeal.ramificationIdx R + 1 := by
    omega
  refine ⟨hf_eq, by rw [hv_eq, Nat.ModEq, Nat.mul_add_mod_self_right], fun w hw_ne hw_lo ↦ ?_⟩
  have hew_pos : 0 < w.asIdeal.ramificationIdx R := Ideal.ramificationIdx_pos R w.asIdeal
  have hle_q : ((normalizedFactors c).count w.asIdeal : ℚ) / (w.asIdeal.ramificationIdx R : ℚ) ≤
      (m : ℚ) := by
    rw [div_le_iff₀ (by exact_mod_cast hew_pos)]
    exact_mod_cast (by simpa [hcnt_ne w hw_ne] using hI_all w hw_lo)
  exact hle_q.trans_eq (sub_one_div_eq_of_eq_mul_add_one hev_pos hv_eq).symm

private lemma local_failure_imp_le_conductor_erase {c : Ideal (𝓞 K)} (hc : c ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal ∣ c) (hf_eq : v.asIdeal.inertiaDeg R = 1)
    (hmod : (normalizedFactors c).count v.asIdeal ≡ 1 [MOD v.asIdeal.ramificationIdx R])
    (hall_le : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.asIdeal.LiesOver (v.under R).asIdeal →
      ((normalizedFactors c).count w.asIdeal : ℚ) / (w.asIdeal.ramificationIdx R : ℚ) ≤
        (((normalizedFactors c).count v.asIdeal : ℚ) - 1) / (v.asIdeal.ramificationIdx R : ℚ)) :
    ((normalizedFactors c).erase v.asIdeal).prod ≤ (relAddIdealOrder R K c hc).conductor := by
  classical
  obtain ⟨hvI, hI_ne, hc_le_I, hcnt_v, hcnt_ne⟩ := erase_prod_spec hc v hv
  let I_v := ((normalizedFactors c).erase v.asIdeal).prod
  have hv_pos : 1 ≤ (normalizedFactors c).count v.asIdeal :=
    Multiset.count_pos.mpr ((mem_normalizedFactors_iff hc).mpr ⟨v.prime, hv⟩)
  let J_I := I_v.comap (algebraMap R (𝓞 K)); let J_c := c.comap (algebraMap R (𝓞 K))
  have hJI_ne : J_I ≠ ⊥ := comap_ne_bot_of_ne_bot' hI_ne
  have hJc_ne : J_c ≠ ⊥ := comap_ne_bot_of_ne_bot' hc
  let ρ := v.under R; have : v.asIdeal.LiesOver ρ.asIdeal := ⟨rfl⟩
  have hev_pos : 0 < v.asIdeal.ramificationIdx R := Ideal.ramificationIdx_pos R v.asIdeal
  obtain ⟨m, hm⟩ : v.asIdeal.ramificationIdx R ∣ (normalizedFactors c).count v.asIdeal - 1 :=
    Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq, Nat.add_mod] using
      (Nat.ModEq.add_right_cancel' 1 (by rwa [Nat.sub_add_cancel hv_pos] :
        (normalizedFactors c).count v.asIdeal - 1 + 1 ≡ 1 [MOD v.asIdeal.ramificationIdx R])))
  have hv_eq : (normalizedFactors c).count v.asIdeal = m * v.asIdeal.ramificationIdx R + 1 := by
    rw [← Nat.sub_add_cancel hv_pos, hm, mul_comm]
  have hw_nat_le : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.asIdeal.LiesOver ρ.asIdeal →
      (normalizedFactors c).count w.asIdeal ≤ m * w.asIdeal.ramificationIdx R := fun w hne hlo ↦ by
    have hew_pos : 0 < w.asIdeal.ramificationIdx R := Ideal.ramificationIdx_pos R w.asIdeal
    have hq := (hall_le w hne hlo).trans_eq (sub_one_div_eq_of_eq_mul_add_one hev_pos hv_eq)
    rw [div_le_iff₀ (by exact_mod_cast hew_pos)] at hq; exact_mod_cast hq
  have hJI_le : (normalizedFactors J_I).count ρ.asIdeal ≤ m := by
    rw [count_comap_le_iff hI_ne ρ m]; intro w hw_lo; by_cases hw_eq : w = v
    · subst hw_eq; rw [hcnt_v, hv_eq]; omega
    · rw [hcnt_ne w hw_eq]; exact hw_nat_le w hw_eq hw_lo
  have hJI_eq : (normalizedFactors J_I).count ρ.asIdeal = m := by
    by_cases hm0 : m = 0
    · subst hm0; omega
    · have hnot : ¬ (normalizedFactors J_I).count ρ.asIdeal ≤ m - 1 := by
        rw [count_comap_le_iff hI_ne ρ (m - 1)]; push Not; refine ⟨v, ⟨rfl⟩, ?_⟩
        rw [hcnt_v, hv_eq, Nat.add_sub_cancel]
        exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos) hev_pos
      omega
  have hJc_le' : (normalizedFactors J_c).count ρ.asIdeal ≤ m + 1 := by
    rw [count_comap_le_iff hc ρ (m + 1)]; intro w hw_lo; by_cases hw_eq : w = v
    · subst hw_eq; rw [hv_eq, Nat.add_mul, one_mul]; omega
    · exact (hw_nat_le w hw_eq hw_lo).trans (Nat.mul_le_mul_right _ (Nat.le_succ m))
  have hJc_not : ¬ (normalizedFactors J_c).count ρ.asIdeal ≤ m := by
    rw [count_comap_le_iff hc ρ m]; push Not; exact ⟨v, ⟨rfl⟩, by omega⟩
  have hJc_eq : J_c = ρ.asIdeal * J_I := by
    have hnf : normalizedFactors J_c = ρ.asIdeal ::ₘ normalizedFactors J_I := by
      ext q; rw [Multiset.count_cons]; split_ifs with hq
      · subst hq; omega
      · by_cases hqp : q.IsPrime ∧ q ≠ ⊥
        · let σ : HeightOneSpectrum R := ⟨q, hqp.1, hqp.2⟩
          have heq_iff : ∀ n : ℕ, (normalizedFactors J_c).count q ≤ n ↔
              (normalizedFactors J_I).count q ≤ n := fun n ↦ by
            change (normalizedFactors J_c).count σ.asIdeal ≤ n ↔
              (normalizedFactors J_I).count σ.asIdeal ≤ n
            rw [count_comap_le_iff hc σ n, count_comap_le_iff hI_ne σ n]
            refine forall₂_congr fun w _ ↦ ?_
            have hw_ne : w ≠ v := fun h ↦ hq ((Ideal.over_def w.asIdeal σ.asIdeal).trans
              (congrArg (fun u : HeightOneSpectrum (𝓞 K) ↦ u.asIdeal.under R) h))
            rw [hcnt_ne w hw_ne]
          exact le_antisymm ((heq_iff _).mpr le_rfl) ((heq_iff _).mp le_rfl)
        · have hnot : ∀ J : Ideal R, q ∉ normalizedFactors J := fun J hmem ↦ by
            have hp := prime_of_normalized_factor q hmem
            exact hqp ⟨Ideal.isPrime_of_prime hp, by simpa [Ideal.zero_eq_bot] using hp.ne_zero⟩
          rw [Multiset.count_eq_zero.mpr (hnot J_c), Multiset.count_eq_zero.mpr (hnot J_I)]
    rw [← Ideal.prod_normalizedFactors_eq_self hJc_ne, hnf, Multiset.prod_cons,
      Ideal.prod_normalizedFactors_eq_self hJI_ne]
  obtain ⟨h1, h2⟩ := card_quotComap_eq hI_ne hvI hJI_ne hJc_eq
  have hcard_eq : Nat.card (↥J_I ⧸ (Submodule.comap J_I.subtype J_c).toAddSubgroup) =
      Nat.card (↥I_v ⧸ Submodule.comap I_v.subtype c) := by
    rw [h1, h2, ← Ideal.absNorm_pow_inertiaDeg ρ.asIdeal v.asIdeal, hf_eq, pow_one]
  have : Finite (↥J_I ⧸ (Submodule.comap J_I.subtype J_c).toAddSubgroup) :=
    finite_ideal_quotient_ideal hJc_ne
  have : Finite (↥I_v ⧸ Submodule.comap I_v.subtype c) := finite_ideal_quotient_ideal hc
  let _ := Fintype.ofFinite (↥J_I ⧸ (Submodule.comap J_I.subtype J_c).toAddSubgroup)
  let _ := Fintype.ofFinite (↥I_v ⧸ Submodule.comap I_v.subtype c)
  exact (quotComapAddHom_surjective_iff (R := R) hc hc_le_I).mp
    ((Fintype.bijective_iff_injective_and_card (quotComapAddHom (R := R) I_v c)).mpr
      ⟨quotComapAddHom_injective (R := R) I_v c,
        by simpa [Nat.card_eq_fintype_card] using hcard_eq⟩).2

private lemma relAddIdealOrder_conductor_eq_iff {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) :
    (relAddIdealOrder R K c hc).conductor = c ↔ IsDedekindFurtwangler R c := by
  have hle_cond : c ≤ (relAddIdealOrder R K c hc).conductor :=
    ((relAddIdealOrder R K c hc).le_conductor_iff c).mpr fun x hx ↦ ⟨0, x, hx, by simp⟩
  have hne_iff : (relAddIdealOrder R K c hc).conductor ≠ c ↔
      ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ c ∧
        ((normalizedFactors c).erase v.asIdeal).prod ≤ (relAddIdealOrder R K c hc).conductor := by
    refine ⟨fun hne ↦ ?_, fun ⟨v, hv, hI_le⟩ heq ↦ ?_⟩
    · set 𝔞 := (relAddIdealOrder R K c hc).conductor
      have h𝔞_ne : 𝔞 ≠ ⊥ := (relAddIdealOrder R K c hc).conductor_ne_bot
      have hnf_le : normalizedFactors 𝔞 ≤ normalizedFactors c :=
        (dvd_iff_normalizedFactors_le_normalizedFactors h𝔞_ne hc).mp (Ideal.dvd_iff_le.mpr hle_cond)
      have hlt : normalizedFactors 𝔞 < normalizedFactors c := lt_of_le_of_ne hnf_le fun heq ↦ hne
        (by rw [← Ideal.prod_normalizedFactors_eq_self h𝔞_ne, heq,
          Ideal.prod_normalizedFactors_eq_self hc])
      obtain ⟨P, hP_lt⟩ : ∃ P, (normalizedFactors 𝔞).count P < (normalizedFactors c).count P := by
        by_contra! hge; exact hlt.not_ge (Multiset.le_iff_count.mpr hge)
      have hP_mem : P ∈ normalizedFactors c := Multiset.count_pos.mp (Nat.zero_lt_of_lt hP_lt)
      have hp := prime_of_normalized_factor P hP_mem
      let v : HeightOneSpectrum (𝓞 K) :=
        ⟨P, Ideal.isPrime_of_prime hp, by simpa [Ideal.zero_eq_bot] using hp.ne_zero⟩
      obtain ⟨-, hI_ne, -, _, _⟩ := erase_prod_spec hc v (dvd_of_mem_normalizedFactors hP_mem)
      refine ⟨v, dvd_of_mem_normalizedFactors hP_mem, ?_⟩
      rw [← Ideal.dvd_iff_le, dvd_iff_normalizedFactors_le_normalizedFactors h𝔞_ne hI_ne,
        normalizedFactors_prod_of_prime fun Q hQ ↦
          prime_of_normalized_factor Q (Multiset.erase_subset _ _ hQ), Multiset.le_iff_count]
      intro Q; by_cases hQ : Q = P
      · subst hQ; rw [Multiset.count_erase_self]; omega
      · rw [Multiset.count_erase_of_ne hQ]; exact Multiset.le_iff_count.mp hnf_le Q
    · obtain ⟨-, -, hc_le_I, _, _⟩ := erase_prod_spec hc v hv
      have hc_eq_I : c = ((normalizedFactors c).erase v.asIdeal).prod :=
        le_antisymm hc_le_I (by rwa [heq] at hI_le)
      have hcnt := congrArg (fun L : Ideal (𝓞 K) ↦ (normalizedFactors L).count v.asIdeal) hc_eq_I
      have hpos : 0 < (normalizedFactors c).count v.asIdeal :=
        Multiset.count_pos.mpr ((mem_normalizedFactors_iff hc).mpr ⟨v.prime, hv⟩)
      omega
  rw [← not_iff_not]
  change (relAddIdealOrder R K c hc).conductor ≠ c ↔ ¬ IsDedekindFurtwangler R c
  rw [hne_iff, IsDedekindFurtwangler]
  simp only [not_and, imp_iff_right hc, not_forall, not_exists, not_lt]
  refine exists_congr fun v ↦ ?_
  by_cases hv : v.asIdeal ∣ c
  · have hiff : ((normalizedFactors c).erase v.asIdeal).prod ≤
        (relAddIdealOrder R K c hc).conductor ↔ _ :=
      ⟨le_conductor_erase_of_local_failure hc v hv,
        fun ⟨hf, hm, hall⟩ ↦ local_failure_imp_le_conductor_erase hc v hv hf hm hall⟩
    simp only [hv, true_and, hiff]; tauto
  · simp [hv]

end


end UnifiedFurtwanglerEngine

section MainTheorems


open IsDedekindDomain UniqueFactorizationMonoid

variable {K : Type*} [Field K] [NumberField K]

/-! ### Part 1: Furtwängler's Criterion over `ℤ` -/

/-- **Furtwängler conductor predicate** for an ideal `c` of `𝓞 K`: `c ≠ ⊥`, and for every
height-one prime `v ∣ c` (lying over `p`) with `f_v = 1` and `v(c) ≡ 1 [MOD e_v]`, there exists
another height-one prime `w ≠ v` over `p` with `w(c) / e_w > (v(c) - 1) / e_v`. -/
def IsFurtwanglerConductor (c : Ideal (𝓞 K)) : Prop :=
  c ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ c →
    ∀ p : ℕ, v ∈ NumberField.primesOverNat K p → NumberField.inertiaDegNat K p v = 1 →
      (normalizedFactors c).count v.asIdeal ≡ 1 [MOD NumberField.ramificationIdxNat K p v] →
      ∃ w ∈ NumberField.primesOverNat K p, w ≠ v ∧
        (((normalizedFactors c).count v.asIdeal : ℚ) - 1) /
          (NumberField.ramificationIdxNat K p v : ℚ) <
          ((normalizedFactors c).count w.asIdeal : ℚ) /
            (NumberField.ramificationIdxNat K p w : ℚ)

/-- Definitional characterization of `IsFurtwanglerConductor`. -/
lemma isFurtwanglerConductor_def (c : Ideal (𝓞 K)) :
    IsFurtwanglerConductor c ↔
      c ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ c →
        ∀ p : ℕ, v ∈ NumberField.primesOverNat K p → NumberField.inertiaDegNat K p v = 1 →
          (normalizedFactors c).count v.asIdeal ≡ 1 [MOD NumberField.ramificationIdxNat K p v] →
          ∃ w ∈ NumberField.primesOverNat K p, w ≠ v ∧
            (((normalizedFactors c).count v.asIdeal : ℚ) - 1) /
              (NumberField.ramificationIdxNat K p v : ℚ) <
              ((normalizedFactors c).count w.asIdeal : ℚ) /
                (NumberField.ramificationIdxNat K p w : ℚ) := Iff.rfl

/-- The unit ideal `⊤` always satisfies `IsFurtwanglerConductor`. -/
@[simp] theorem isFurtwanglerConductor_top : IsFurtwanglerConductor (⊤ : Ideal (𝓞 K)) :=
  ⟨top_ne_bot, fun v hv ↦ False.elim
    (v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ((Ideal.dvd_iff_le.mp hv) Submodule.mem_top)))⟩

/-- The zero ideal `⊥` never satisfies `IsFurtwanglerConductor`. -/
@[simp] theorem not_isFurtwanglerConductor_bot : ¬ IsFurtwanglerConductor (⊥ : Ideal (𝓞 K)) :=
  fun h ↦ h.1 rfl

/-- Equivalence between `IsFurtwanglerConductor` and the paper's disjunction form for nonzero
ideals `c ≠ ⊥`. -/
theorem isFurtwanglerConductor_iff_disj {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) :
    IsFurtwanglerConductor c ↔
      (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ c →
        ∀ p : ℕ, v ∈ NumberField.primesOverNat K p →
          2 ≤ NumberField.inertiaDegNat K p v ∨
            ¬ ((normalizedFactors c).count v.asIdeal ≡
              1 [MOD NumberField.ramificationIdxNat K p v])) ∨
      (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ c →
        ∀ p : ℕ, v ∈ NumberField.primesOverNat K p → NumberField.inertiaDegNat K p v = 1 →
          (normalizedFactors c).count v.asIdeal ≡ 1 [MOD NumberField.ramificationIdxNat K p v] →
          ∃ w ∈ NumberField.primesOverNat K p, w ≠ v ∧
            (((normalizedFactors c).count v.asIdeal : ℚ) - 1) /
              (NumberField.ramificationIdxNat K p v : ℚ) <
              ((normalizedFactors c).count w.asIdeal : ℚ) /
                (NumberField.ramificationIdxNat K p w : ℚ)) := by
  rw [isFurtwanglerConductor_def]
  refine ⟨fun h ↦ Or.inr h.2, fun h ↦ ⟨hc, h.elim (fun h1 v hv p hp hf hmod ↦ ?_) id⟩⟩
  have : 0 < NumberField.inertiaDegNat K p v := NumberField.inertiaDegNat_pos hp
  rcases h1 v hv p hp with hge2 | hnot
  · omega
  · exact absurd hmod hnot

private lemma isDedekindFurtwangler_int_iff {c : Ideal (𝓞 K)} :
    IsDedekindFurtwangler ℤ c ↔ IsFurtwanglerConductor c := by
  have : Algebra.IsIntegral ℤ (𝓞 K) := Algebra.IsIntegral.of_finite ℤ (𝓞 K)
  refine and_congr_right fun _ ↦ ⟨fun h v hv p hp hf hmod ↦ ?_, fun h v hv hf hmod ↦ ?_⟩
  · have : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
      NumberField.mem_primesOverNat_iff.mp hp
    have hv_under : (v.under ℤ).asIdeal = Ideal.span ({(p : ℤ)} : Set ℤ) :=
      (Ideal.over_def v.asIdeal _).symm
    rw [NumberField.inertiaDegNat_of_mem hp] at hf
    rw [NumberField.ramificationIdxNat_of_mem hp] at hmod
    obtain ⟨w, hw_ne, _, hlt⟩ := h v hv hf hmod
    have hw_mem : w ∈ NumberField.primesOverNat K p :=
      NumberField.mem_primesOverNat_iff.mpr (by rwa [← hv_under])
    refine ⟨w, hw_mem, hw_ne, ?_⟩
    rwa [NumberField.ramificationIdxNat_of_mem hp, NumberField.ramificationIdxNat_of_mem hw_mem]
  · let p_ideal := v.asIdeal.under ℤ
    obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal p_ideal
    have hz_ne : z ≠ 0 := fun h0 ↦
      (v.under ℤ).ne_bot (by simp [p_ideal, hz, h0])
    have hp_prime' : p_ideal.IsPrime := (v.under ℤ).isPrime; rw [hz] at hp_prime'
    have hz_prime : Prime z := (Ideal.span_singleton_prime hz_ne).mp hp_prime'
    let p := z.natAbs
    have hp_span : p_ideal = Ideal.span ({(p : ℤ)} : Set ℤ) := by
      rw [hz, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs z
    have hv_mem : v ∈ NumberField.primesOverNat K p :=
      NumberField.mem_primesOverNat_iff.mpr ⟨hp_span.symm⟩
    rw [← NumberField.inertiaDegNat_of_mem hv_mem] at hf
    rw [← NumberField.ramificationIdxNat_of_mem hv_mem] at hmod
    obtain ⟨w, hw_mem, hw_ne, hlt⟩ := h v hv p hv_mem hf hmod
    have hw_lo : w.asIdeal.LiesOver (v.under ℤ).asIdeal := by
      change w.asIdeal.LiesOver p_ideal; rw [hp_span]
      exact NumberField.mem_primesOverNat_iff.mp hw_mem
    rw [NumberField.ramificationIdxNat_of_mem hv_mem,
      NumberField.ramificationIdxNat_of_mem hw_mem] at hlt
    exact ⟨w, hw_ne, hw_lo, hlt⟩

/-- **Furtwängler's Criterion over `ℤ`**: an ideal `c` of `𝓞 K` is the conductor of some order
`O : NumberFieldOrder K` if and only if `IsFurtwanglerConductor c`. -/
theorem exists_order_conductor_eq_iff_isFurtwanglerConductor (c : Ideal (𝓞 K)) :
    (∃ O : NumberFieldOrder K, O.conductor = c) ↔ IsFurtwanglerConductor c := by
  by_cases hc : c = ⊥
  · subst hc; simp only [not_isFurtwanglerConductor_bot, iff_false, not_exists]
    exact fun O ↦ O.conductor_ne_bot
  · rw [exists_order_conductor_eq_iff_intAddIdealOrder hc, intAddIdealOrder_eq_relAddIdealOrder,
      relAddIdealOrder_conductor_eq_iff hc, isDedekindFurtwangler_int_iff]

/-! ### Part 2: Non-existence remark -/

/-- **Non-existence remark**: for a prime `p` and `v, w ∈ primesOverNat K p` with
`inertiaDegNat K p v = 1` and `inertiaDegNat K p w = 1`, there is no `O : NumberFieldOrder K`
with `O.conductor = v.asIdeal * w.asIdeal` and `|O / (O.conductor ∩ O)| = p ^ 2` (the
quotient-cardinality obstruction depends only on `f_v = f_w = 1` and holds in particular when
`v ≠ w` and `e_v = e_w = 1`). -/
theorem not_exists_order_conductor_mul_prime_quotient_sq
    {p : ℕ} (hp : p.Prime) {v w : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ NumberField.primesOverNat K p) (hw : w ∈ NumberField.primesOverNat K p)
    (hfv : NumberField.inertiaDegNat K p v = 1) (hfw : NumberField.inertiaDegNat K p w = 1) :
    ¬ ∃ O : NumberFieldOrder K, O.conductor = v.asIdeal * w.asIdeal ∧
      Nat.card (O.toRingOfIntegers ⧸
        O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)) = p ^ 2 := by
  rintro ⟨O, hcond, hcard⟩
  let ι : O.toRingOfIntegers →+* 𝓞 K := O.toRingOfIntegers.val
  let φ : O.toRingOfIntegers ⧸ O.conductor.comap ι →+* 𝓞 K ⧸ O.conductor :=
    Ideal.quotientMap O.conductor ι le_rfl
  have hcard_top : Nat.card (𝓞 K ⧸ O.conductor) = p ^ 2 := by
    rw [← Ideal.absNorm_eq_natCard, hcond, map_mul Ideal.absNorm,
      NumberField.absNorm_eq_pow_inertiaDegNat hv,
      NumberField.absNorm_eq_pow_inertiaDegNat hw, hfv, hfw, pow_one, sq]
  have : Finite (O.toRingOfIntegers ⧸ O.conductor.comap ι) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 2 hp.ne_zero)
  have : Finite (𝓞 K ⧸ O.conductor) :=
    Nat.finite_of_card_ne_zero (hcard_top ▸ pow_ne_zero 2 hp.ne_zero)
  let _ := Fintype.ofFinite (O.toRingOfIntegers ⧸ O.conductor.comap ι)
  let _ := Fintype.ofFinite (𝓞 K ⧸ O.conductor)
  have hbij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨Ideal.quotientMap_injective, by
    simpa [Nat.card_eq_fintype_card] using hcard.trans hcard_top.symm⟩
  have htop : O.toRingOfIntegers = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨q, hq⟩ := hbij.2 (Ideal.Quotient.mk O.conductor x)
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact O.mem_toRingOfIntegers_of_mk_eq o.2 hq.symm
  have hOmax : O = maximalNumberFieldOrder K := toRingOfIntegers_injective (by
    rw [htop]; ext x; simp only [mem_toRingOfIntegers, maximalNumberFieldOrder_toSubalgebra]
    exact ⟨fun _ ↦ x.2, fun _ ↦ Algebra.mem_top⟩)
  have hcond_top : O.conductor = ⊤ := by rw [hOmax, conductor_maximal]
  rw [hcond] at hcond_top
  exact v.isPrime.ne_top (top_le_iff.mp (hcond_top.symm.le.trans Ideal.mul_le_left))

/-! ### Part 3: Generalized Furtwängler Criterion for `𝓞 J`-algebra orders -/

/-- **Relative Furtwängler conductor predicate** for an ideal `c` of `𝓞 K` over an intermediate
number field `J` (`R = 𝓞 J`): `c ≠ ⊥`, and for every height-one prime `v ∣ c` with `f_{J,v} = 1`
and `v(c) ≡ 1 [MOD e_{J,v}]`, there exists another height-one prime `w ≠ v` lying over
`v ∩ 𝓞 J` with `w(c) / e_{J,w} > (v(c) - 1) / e_{J,v}`. -/
def IsRelFurtwanglerConductor (J : Type*) [Field J]
    [Algebra J K] (c : Ideal (𝓞 K)) : Prop :=
  c ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ c → v.asIdeal.inertiaDeg (𝓞 J) = 1 →
    (normalizedFactors c).count v.asIdeal ≡ 1 [MOD v.asIdeal.ramificationIdx (𝓞 J)] →
    ∃ w : HeightOneSpectrum (𝓞 K), w ≠ v ∧ w.asIdeal.LiesOver (v.under (𝓞 J)).asIdeal ∧
      (((normalizedFactors c).count v.asIdeal : ℚ) - 1) / (v.asIdeal.ramificationIdx (𝓞 J) : ℚ) <
        ((normalizedFactors c).count w.asIdeal : ℚ) / (w.asIdeal.ramificationIdx (𝓞 J) : ℚ)

/-- Definitional characterization of `IsRelFurtwanglerConductor`. -/
lemma isRelFurtwanglerConductor_def (J : Type*) [Field J]
    [Algebra J K] (c : Ideal (𝓞 K)) :
    IsRelFurtwanglerConductor J c ↔
      c ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ c → v.asIdeal.inertiaDeg (𝓞 J) = 1 →
        (normalizedFactors c).count v.asIdeal ≡ 1 [MOD v.asIdeal.ramificationIdx (𝓞 J)] →
        ∃ w : HeightOneSpectrum (𝓞 K), w ≠ v ∧ w.asIdeal.LiesOver (v.under (𝓞 J)).asIdeal ∧
          (((normalizedFactors c).count v.asIdeal : ℚ) - 1) /
            (v.asIdeal.ramificationIdx (𝓞 J) : ℚ) <
            ((normalizedFactors c).count w.asIdeal : ℚ) /
              (w.asIdeal.ramificationIdx (𝓞 J) : ℚ) := Iff.rfl

/-- The unit ideal `⊤` always satisfies `IsRelFurtwanglerConductor J`. -/
@[simp] theorem isRelFurtwanglerConductor_top (J : Type*) [Field J]
    [Algebra J K] : IsRelFurtwanglerConductor J (⊤ : Ideal (𝓞 K)) :=
  ⟨top_ne_bot, fun v hv ↦ False.elim
    (v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ((Ideal.dvd_iff_le.mp hv) Submodule.mem_top)))⟩

/-- The zero ideal `⊥` never satisfies `IsRelFurtwanglerConductor J`. -/
@[simp] theorem not_isRelFurtwanglerConductor_bot (J : Type*) [Field J]
    [Algebra J K] : ¬ IsRelFurtwanglerConductor J (⊥ : Ideal (𝓞 K)) := fun h ↦ h.1 rfl

/-- Equivalence between `IsRelFurtwanglerConductor J` and the paper's disjunction form for
nonzero ideals `c ≠ ⊥`. -/
theorem isRelFurtwanglerConductor_iff_disj (J : Type*) [Field J] [NumberField J] [Algebra J K]
    {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) :
    IsRelFurtwanglerConductor J c ↔
      (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ c → 2 ≤ v.asIdeal.inertiaDeg (𝓞 J) ∨
        ¬ ((normalizedFactors c).count v.asIdeal ≡ 1 [MOD v.asIdeal.ramificationIdx (𝓞 J)])) ∨
      (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ c → v.asIdeal.inertiaDeg (𝓞 J) = 1 →
        (normalizedFactors c).count v.asIdeal ≡ 1 [MOD v.asIdeal.ramificationIdx (𝓞 J)] →
        ∃ w : HeightOneSpectrum (𝓞 K), w ≠ v ∧ w.asIdeal.LiesOver (v.under (𝓞 J)).asIdeal ∧
          (((normalizedFactors c).count v.asIdeal : ℚ) - 1) /
            (v.asIdeal.ramificationIdx (𝓞 J) : ℚ) <
            ((normalizedFactors c).count w.asIdeal : ℚ) /
              (w.asIdeal.ramificationIdx (𝓞 J) : ℚ)) := by
  rw [isRelFurtwanglerConductor_def]
  refine ⟨fun h ↦ Or.inr h.2, fun h ↦ ⟨hc, h.elim (fun h1 v hv hf hmod ↦ ?_) id⟩⟩
  have : 0 < v.asIdeal.inertiaDeg (𝓞 J) := Ideal.inertiaDeg_pos v.asIdeal (𝓞 J)
  rcases h1 v hv with hge2 | hnot
  · omega
  · exact absurd hmod hnot

/-- **Generalized Furtwängler Criterion for `𝓞 J`-algebra orders**: for an intermediate number field
`J` (`[Algebra J K]`), an ideal `c` of `𝓞 K` is the conductor of an order `O : NumberFieldOrder K`
containing `𝓞 J` if and only if `IsRelFurtwanglerConductor J c`. -/
theorem exists_relOrder_conductor_eq_iff_isRelFurtwanglerConductor (J : Type*) [Field J]
    [NumberField J] [Algebra J K] (c : Ideal (𝓞 K)) :
    (∃ O : NumberFieldOrder K,
      (∀ r : 𝓞 J, algebraMap (𝓞 J) K r ∈ O.toSubalgebra) ∧ O.conductor = c) ↔
      IsRelFurtwanglerConductor J c := by
  by_cases hc : c = ⊥
  · subst hc; simp only [not_isRelFurtwanglerConductor_bot, iff_false, not_exists, not_and]
    exact fun O _ ↦ O.conductor_ne_bot
  · have hord_iff : (∃ O : NumberFieldOrder K,
        (∀ r : 𝓞 J, algebraMap (𝓞 J) K r ∈ O.toSubalgebra) ∧ O.conductor = c) ↔
        (relAddIdealOrder (𝓞 J) K c hc).conductor = c := by
      refine ⟨fun ⟨O, hRO, hO⟩ ↦ ?_, fun hcond ↦ ⟨relAddIdealOrder (𝓞 J) K c hc, fun r ↦ ?_, hcond⟩⟩
      · have hle : (relAddIdealOrder (𝓞 J) K c hc).toSubalgebra ≤ O.toSubalgebra := by
          rintro _ ⟨r, y, hy, rfl⟩
          exact O.toSubalgebra.add_mem (hRO r) (O.conductor_le_order (hO ▸ hy))
        exact le_antisymm ((conductor_mono hle).trans hO.le)
          (((relAddIdealOrder (𝓞 J) K c hc).le_conductor_iff c).mpr fun x hx ↦ ⟨0, x, hx, by simp⟩)
      · exact ⟨r, 0, c.zero_mem, by simp⟩
    rw [hord_iff, relAddIdealOrder_conductor_eq_iff hc]; rfl

/-! ### Part 4: Erratum 4 compiling counterexample (`R = ℤ + 2 𝓞 K` in `ℚ(i)`) -/

private lemma cyclotomicFour_prime_two_facts :
    let K := CyclotomicField 4 ℚ
    ∃ (ζO : 𝓞 K) (v : HeightOneSpectrum (𝓞 K)),
      ζO ^ 2 = -1 ∧ IsUnit ζO ∧ (2 : 𝓞 K) = ζO * (1 - ζO) ^ 2 ∧
      v.asIdeal = Ideal.span {1 - ζO} ∧ Ideal.absNorm v.asIdeal = 2 ∧
      Ideal.span {(2 : 𝓞 K)} = v.asIdeal ^ 2 := by
  classical
  let K' := CyclotomicField 4 ℚ
  have : IsCyclotomicExtension ({2 ^ 2} : Set ℕ) ℚ K' := CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ : K' := IsCyclotomicExtension.zeta 4 ℚ K'
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K'
  let ζO : 𝓞 K' := hζ.toInteger; let x : 𝓞 K' := 1 - ζO
  have hfinrank : Module.finrank ℚ K' = 2 := by
    rw [IsCyclotomicExtension.finrank K'
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]; decide
  have hnorm_rat : Algebra.norm ℚ (1 - ζ) = 2 := by
    have hsub : Algebra.norm ℚ (ζ - 1) = 2 := by
      simpa [ζ] using IsCyclotomicExtension.norm_zeta_pow_sub_one_two (K := ℚ) (L := K') (k := 2)
        (le_refl 2) (Polynomial.cyclotomic.irreducible_rat (n := 2 ^ 2) (by decide))
    rw [show (1 : K') - ζ = algebraMap ℚ K' (-1) * (ζ - 1) by simp, map_mul,
      Algebra.norm_algebraMap, hfinrank, hsub]; norm_num
  have hnorm_int : Algebra.norm ℤ x = 2 := RingHom.injective_int (algebraMap ℤ ℚ) (by
    rw [← Algebra.norm_localization (Sₘ := K') ℤ (nonZeroDivisors ℤ),
      show algebraMap (𝓞 K') K' x = 1 - ζ from rfl, hnorm_rat]; norm_num)
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, Algebra.norm_zero] at hnorm_int; norm_num at hnorm_int
  have hx_absNorm : Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K'))) = 2 := by
    rw [Ideal.absNorm_span_singleton, hnorm_int]; rfl
  let v : HeightOneSpectrum (𝓞 K') := ⟨Ideal.span {x},
    Ideal.isPrime_of_irreducible_absNorm (hx_absNorm ▸ Nat.prime_two),
    by simpa [Ideal.span_singleton_eq_bot] using hx_ne⟩
  have hζsq : ζ ^ 2 = -1 := (mul_eq_zero.mp (show (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 by
    linear_combination hζ.pow_eq_one)).elim
    (fun h ↦ absurd (sub_eq_zero.mp h) (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)))
    eq_neg_of_add_eq_zero_left
  have hζOsq : ζO ^ 2 = -1 := RingOfIntegers.coe_injective (by
    simpa [map_pow, show (ζO : K') = ζ from rfl] using hζsq)
  have htwo_eq : (2 : 𝓞 K') = ζO * x ^ 2 := RingOfIntegers.coe_injective (by
    simp only [map_ofNat, map_mul, map_pow, show (ζO : K') = ζ from rfl,
      show (x : K') = 1 - ζ from rfl]; linear_combination (2 - ζ) * hζsq)
  have hζO_unit : IsUnit ζO := isUnit_iff_exists_inv.mpr ⟨ζO ^ 3, by
    simpa [pow_succ'] using (RingOfIntegers.coe_injective (by
      simpa [map_pow, show (ζO : K') = ζ from rfl] using hζ.pow_eq_one) : ζO ^ 4 = 1)⟩
  have htwo_span : Ideal.span {(2 : 𝓞 K')} = v.asIdeal ^ 2 := by
    change Ideal.span {(2 : 𝓞 K')} = Ideal.span ({x} : Set (𝓞 K')) ^ 2
    rw [htwo_eq, Ideal.span_singleton_pow, Ideal.span_singleton_mul_left_unit hζO_unit]
  exact ⟨ζO, v, hζOsq, hζO_unit, htwo_eq, rfl, hx_absNorm, htwo_span⟩

private lemma cyclotomicFour_not_dedekind_two :
    let K := CyclotomicField 4 ℚ
    ¬ IsDedekindDomain (intAddMulOrder K 2).toSubalgebra.toSubring ∧
      ¬ IsDedekindDomain (intAddMulOrder K 2).toRingOfIntegers := by
  let K' := CyclotomicField 4 ℚ
  let R : Subalgebra ℤ (𝓞 K') := (intAddMulOrder K' 2).toRingOfIntegers
  obtain ⟨ζO, v, hζOsq, hζO_unit, htwo_eq, hv_span, -, htwo_span⟩ := cyclotomicFour_prime_two_facts
  let x : 𝓞 K' := 1 - ζO
  have hζO_notMem_R : ζO ∉ R := fun hmem ↦ by
    obtain ⟨a, y, hy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hmem
    rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.dvd_iff_le.mp (dvd_trans
        (Ideal.dvd_iff_le.mpr (htwo_span ▸ Ideal.pow_le_self (by decide)))
        (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
          ⟨(k : 𝓞 K') + y, by rw [hy, hk]; push_cast; ring⟩))
        (Ideal.mem_span_singleton_self ζO)) hζO_unit)
    · have hx_eq : x = (2 : 𝓞 K') * (-(k : 𝓞 K') - y) := by
        change 1 - ζO = _; rw [hy, hk]; push_cast; ring
      have hx_ne : x ≠ 0 := fun h0 ↦
        v.ne_bot (by rw [hv_span, show 1 - ζO = x from rfl, h0, Ideal.span_singleton_zero])
      have h1 : 1 = ζO * (-(k : 𝓞 K') - y) * x := mul_right_cancel₀ hx_ne (by
        simpa using calc x = (2 : 𝓞 K') * (-(k : 𝓞 K') - y) := hx_eq
          _ = (ζO * x ^ 2) * (-(k : 𝓞 K') - y) := by rw [htwo_eq]
          _ = (ζO * (-(k : 𝓞 K') - y) * x) * x := by ring)
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        (hv_span ▸ Ideal.mem_span_singleton_self x)
        (isUnit_iff_exists_inv.mpr ⟨ζO * (-(k : 𝓞 K') - y), by linear_combination -h1⟩))
  refine ⟨fun hdd ↦ ?_, fun hdd ↦ ?_⟩
  · have : IsFractionRing (intAddMulOrder K' 2).toSubalgebra.toSubring K' :=
      IsFractionRing.of_field _ K' fun z ↦ by
        obtain ⟨a, b, _, hab⟩ :=
          IsFractionRing.div_surjective (A := (intAddMulOrder K' 2).toSubalgebra) z
        exact ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, hab.symm⟩
    exact hζO_notMem_R ((intAddMulOrder K' 2).mem_toRingOfIntegers.mpr
      (ringOfIntegers_le_of_isDedekindDomain
        (intAddMulOrder K' 2).toSubalgebra.toSubring ζO.2))
  · have hIC : IsIntegrallyClosed R := inferInstance
    let a2 : R := ⟨(2 : 𝓞 K'), mem_toRingOfIntegers_intAddMulOrder.mpr ⟨2, 0, by simp⟩⟩
    let b : R := ⟨2 * ζO, mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, ζO, by simp⟩⟩
    let ιR := algebraMap R (FractionRing R); let w := ιR b / ιR a2
    have ha2_frac : ιR a2 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr fun h0 ↦ by
        have h0' : (2 : 𝓞 K') = 0 := congrArg Subtype.val h0; norm_num at h0'
    have hb2 : b ^ 2 = -(a2 ^ 2) := Subtype.ext (by
      change (2 * ζO) ^ 2 = -((2 : 𝓞 K') ^ 2); rw [mul_pow, hζOsq]; ring)
    have hw_sq : w ^ 2 + 1 = 0 := (mul_eq_zero.mp (by
      calc (ιR a2) ^ 2 * (w ^ 2 + 1) = (ιR a2 * w) ^ 2 + (ιR a2) ^ 2 := by ring
        _ = ιR (b ^ 2 + a2 ^ 2) := by
          rw [mul_div_cancel₀ _ ha2_frac, ιR.map_add, ιR.map_pow, ιR.map_pow]
        _ = 0 := by rw [hb2, neg_add_cancel, ιR.map_zero])).resolve_left (pow_ne_zero 2 ha2_frac)
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp hIC
      ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by decide), by simpa using hw_sq⟩
    have hmul_R : a2 * y = b := IsFractionRing.injective R (FractionRing R)
      (by rw [ιR.map_mul, hy, mul_div_cancel₀ _ ha2_frac])
    exact hζO_notMem_R
      ((mul_left_cancel₀ (by norm_num : (2 : 𝓞 K') ≠ 0) (congrArg Subtype.val hmul_R)) ▸ y.2)

/-- **Counterexample to the generalized Furtwängler criterion for non-Dedekind base rings `R`**:
in `K = CyclotomicField 4 ℚ` (`ℚ(i)`), let `R = (intAddMulOrder K 2).toRingOfIntegers`
(`ℤ + 2 𝓞 K`, i.e., `ℤ[2i]`) and `c = Ideal.span {(4 : 𝓞 K)}`. Then `Frac(R) = K`, neither the
subring `ℤ + 2 𝓞 K ≤ K` nor `R` is a Dedekind domain, `c ≠ ⊥`, and `c = v ^ 4` for a unique
height-one prime `v = (1 - i)` of `𝓞 K` whose contraction `ρ = v ∩ R` satisfies `ρ 𝓞 K = v ^ 2`,
`e_{R, v} = 2`, `|𝓞 K / v| = |R / ρ| = 2`, `f_{R, v} = 1`, and `v(c) = 4 ≢ 1 [MOD 2]` (satisfying
the local Furtwängler condition), yet `(2 : 𝓞 K) ∈ O.conductor` and `(2 : 𝓞 K) ∉ c` for every
`R`-algebra order `O : NumberFieldOrder K`, so `O.conductor ≠ c`. -/
theorem exists_counterexample_relFurtwangler_nonDedekind :
    let K := CyclotomicField 4 ℚ
    let R : Subalgebra ℤ (𝓞 K) := (intAddMulOrder K 2).toRingOfIntegers
    let c : Ideal (𝓞 K) := Ideal.span {(4 : 𝓞 K)}
    IsFractionRing (intAddMulOrder K 2).toSubalgebra K ∧
      ¬ IsDedekindDomain (intAddMulOrder K 2).toSubalgebra.toSubring ∧
      ¬ IsDedekindDomain R ∧ c ≠ ⊥ ∧
      ∃ v : HeightOneSpectrum (𝓞 K),
        c = v.asIdeal ^ 4 ∧
        (∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ c → w = v) ∧
        (normalizedFactors c).count v.asIdeal = 4 ∧
        let ρ : Ideal R := v.asIdeal.comap (R.val : R →+* 𝓞 K)
        ρ.IsPrime ∧ ρ.map (R.val : R →+* 𝓞 K) = v.asIdeal ^ 2 ∧
        v.asIdeal.ramificationIdx R = 2 ∧
        Nat.card (𝓞 K ⧸ v.asIdeal) = 2 ∧ Nat.card (R ⧸ ρ) = 2 ∧
        v.asIdeal.inertiaDeg R = 1 ∧
        ¬ ((normalizedFactors c).count v.asIdeal ≡ 1 [MOD v.asIdeal.ramificationIdx R]) ∧
        (∀ O : NumberFieldOrder K, R ≤ O.toRingOfIntegers →
          (2 : 𝓞 K) ∈ O.conductor ∧ (2 : 𝓞 K) ∉ c ∧ O.conductor ≠ c) := by
  classical
  let K' := CyclotomicField 4 ℚ
  let R : Subalgebra ℤ (𝓞 K') := (intAddMulOrder K' 2).toRingOfIntegers
  let c : Ideal (𝓞 K') := Ideal.span {(4 : 𝓞 K')}
  obtain ⟨_, v, _, _, _, _, hv_absNorm, htwo_span⟩ := cyclotomicFour_prime_two_facts
  obtain ⟨hnot_dd_sub, hnot_dd_R⟩ := cyclotomicFour_not_dedekind_two
  have : v.asIdeal.IsPrime := v.isPrime; have : v.asIdeal.IsMaximal := v.isMaximal
  have hc_eq : c = v.asIdeal ^ 4 := by
    have h4 : (4 : 𝓞 K') = (2 : 𝓞 K') ^ 2 := by norm_num
    change Ideal.span {(4 : 𝓞 K')} = v.asIdeal ^ 4
    rw [h4, ← Ideal.span_singleton_pow, htwo_span, ← pow_mul]
  have hcnt_v : (normalizedFactors c).count v.asIdeal = 4 := by
    rw [hc_eq, normalizedFactors_pow, normalizedFactors_irreducible v.irreducible, normalize_eq,
      Multiset.nsmul_singleton, Multiset.count_replicate_self]
  have hv_uniq : ∀ w : HeightOneSpectrum (𝓞 K'), w.asIdeal ∣ c → w = v := fun w hw ↦ by
    rw [hc_eq] at hw; exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top
      (Ideal.dvd_iff_le.mp (w.prime.dvd_of_dvd_pow hw))).symm
  let ρ : Ideal R := v.asIdeal.comap (R.val : R →+* 𝓞 K')
  have hv_mem_two : (2 : 𝓞 K') ∈ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mp (htwo_span ▸ Ideal.pow_le_self (by decide))
  have hv_comap_int : v.asIdeal.comap (algebraMap ℤ (𝓞 K')) = Ideal.span {(2 : ℤ)} := by
    simpa [hv_absNorm] using
      (Ideal.span_singleton_absNorm (I := v.asIdeal) (hv_absNorm ▸ Nat.prime_two)).symm
  have hmem_ρ_iff : ∀ r : R, ∀ a : ℤ, ∀ y : 𝓞 K', (r : 𝓞 K') = a + 2 * y →
      (r ∈ ρ ↔ (2 : ℤ) ∣ a) := fun r a y hr ↦ by
    change (r : 𝓞 K') ∈ v.asIdeal ↔ (2 : ℤ) ∣ a
    rw [hr, Ideal.add_mem_iff_left v.asIdeal (v.asIdeal.mul_mem_right y hv_mem_two),
      ← Ideal.mem_span_singleton, ← hv_comap_int, Ideal.mem_comap, eq_intCast]
  have hρ_map : ρ.map (R.val : R →+* 𝓞 K') = v.asIdeal ^ 2 := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_) ?_
    · obtain ⟨a, y, ha⟩ := mem_toRingOfIntegers_intAddMulOrder.mp r.2
      obtain ⟨k, hk⟩ := (hmem_ρ_iff r a y ha).mp hr
      rw [Ideal.mem_comap, ← htwo_span, Ideal.mem_span_singleton]
      exact ⟨(k : 𝓞 K') + y, by change (r : 𝓞 K') = _; rw [ha, hk]; push_cast; ring⟩
    · rw [← htwo_span, Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem _ ((hmem_ρ_iff ⟨2, mem_toRingOfIntegers_intAddMulOrder.mpr
        ⟨2, 0, by simp⟩⟩ 2 0 (by simp)).mpr dvd_rfl)
  have hram : v.asIdeal.ramificationIdx R = 2 := by
    have : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K') v.ne_bot _
    have : v.asIdeal.LiesOver ρ := ⟨rfl⟩
    refine Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow ρ v.asIdeal 2 ?_
    trans Ideal.map (algebraMap (𝓞 K') (Localization.AtPrime v.asIdeal))
      (ρ.map (R.val : R →+* 𝓞 K'))
    · rw [Ideal.map_map]; congr 1
    · rw [hρ_map, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal]
  have hcard_v : Nat.card (𝓞 K' ⧸ v.asIdeal) = 2 := by rw [← Ideal.absNorm_eq_natCard, hv_absNorm]
  let ψ : ℤ →+* R ⧸ ρ := Int.castRingHom (R ⧸ ρ)
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, y, ha⟩ := mem_toRingOfIntegers_intAddMulOrder.mp r.2; refine ⟨a, ?_⟩
    rw [eq_intCast, ← map_intCast (Ideal.Quotient.mk ρ) a, eq_comm, Ideal.Quotient.eq]
    exact (hmem_ρ_iff (r - a) 0 y (by
      change (r : 𝓞 K') - (a : 𝓞 K') = _; rw [ha]; push_cast; ring)).mpr (dvd_zero 2)
  have hψ_ker : RingHom.ker ψ = Ideal.span {(2 : ℤ)} := by
    ext a; rw [RingHom.mem_ker, eq_intCast, ← map_intCast (Ideal.Quotient.mk ρ) a,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hmem_ρ_iff (a : R) a 0 (by simp)
  have hquot_equiv : R ⧸ ρ ≃+* ZMod 2 :=
    ((RingHom.quotientKerEquivOfSurjective hψ_surj).symm.trans (Ideal.quotEquivOfEq hψ_ker)).trans
      (Int.quotientSpanNatEquivZMod 2)
  have hcard_ρ : Nat.card (R ⧸ ρ) = 2 := by rw [Nat.card_congr hquot_equiv.toEquiv, Nat.card_zmod]
  have : ρ.IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (hquot_equiv.toMulEquiv.isField (Field.toIsField (ZMod 2)))
  have hinertia : v.asIdeal.inertiaDeg R = 1 := by
    have : v.asIdeal.LiesOver ρ := ⟨rfl⟩
    have : Module.Finite ℤ R :=
      Module.Finite.of_injective (R.val : R →ₐ[ℤ] 𝓞 K').toLinearMap Subtype.val_injective
    have : Module.Finite R (𝓞 K') := Module.Finite.of_restrictScalars_finite ℤ R (𝓞 K')
    have hpow := Ideal.cardQuot_pow_inertiaDeg ρ v.asIdeal
    rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply, hcard_ρ, hcard_v] at hpow
    exact (Nat.pow_right_injective (by decide : 1 < 2) (by simpa using hpow.symm)).symm
  have hobst : ∀ O : NumberFieldOrder K', R ≤ O.toRingOfIntegers →
      (2 : 𝓞 K') ∈ O.conductor ∧ (2 : 𝓞 K') ∉ c ∧ O.conductor ≠ c := fun O hRO ↦ by
    have h2_cond : (2 : 𝓞 K') ∈ O.conductor := by
      rw [O.mem_conductor_iff]; intro y
      have hy_O : 2 * y ∈ O.toRingOfIntegers :=
        hRO (mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, y, by simp⟩)
      simpa using O.mem_toRingOfIntegers.mp hy_O
    have h2_notMem_c : (2 : 𝓞 K') ∉ c := fun hmem ↦ by
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
      have h1 : (1 : 𝓞 K') = 2 * z := mul_left_cancel₀ (by norm_num : (2 : 𝓞 K') ≠ 0)
        (by calc (2 : 𝓞 K') * 1 = 2 := mul_one _
          _ = 4 * z := hz
          _ = 2 * (2 * z) := by ring)
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hv_mem_two
        (isUnit_iff_exists_inv.mpr ⟨z, h1.symm⟩))
    exact ⟨h2_cond, h2_notMem_c, fun heq ↦ h2_notMem_c (heq ▸ h2_cond)⟩
  exact ⟨inferInstance, hnot_dd_sub, hnot_dd_R, (show c ≠ ⊥ from hc_eq ▸ pow_ne_zero 4 v.ne_bot), v,
    hc_eq, hv_uniq, hcnt_v, v.isPrime.comap _, hρ_map, hram, hcard_v, hcard_ρ, hinertia,
    (by rw [hcnt_v, hram]; decide), hobst⟩


end MainTheorems

end Papers.arxiv_2606_10521
