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

public import Papers.arxiv_2606_10521.IrreducibleOrderInvariants
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder

import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Papers.arxiv_2606_10521.FundamentalTheoremOfOrders
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Local Completion Bijection for Irreducible Orders and Erratum Counterexamples

Formalization of Section 4, Part 2b (lines 683–695 of
`Part1-FTO.tex`, `arXiv:2606.10521v1`) inside
`namespace Papers.arxiv_2606_10521`:

- **Sharp bijection** (`irreducibleOrderEquivProperOpenLocalSubring`): for any nonempty finite set
  `S` of height-one primes of `𝓞 K`, irreducible orders `O` with conductor radical
  `∏ v ∈ S, v.asIdeal` correspond bijectively to proper open local subrings `A` of
  `CompletionProd K S := ∀ v : S, AdicCompletion v.1.asIdeal (𝓞 K)`, via the completion embedding
  `orderCompletionEmbedding` and diagonal contraction `A.comap (diagToCompletionProd K S)`.
- **Non-vacuity witness** (`cyclotomic4_localCompletion_witness`): realized on `CyclotomicField 4 ℚ`
  with `intAddMulOrder (CyclotomicField 4 ℚ) 2`.
- **Source erratum counterexamples** (`erratum_localCompletion_top_not_irreducible` and
  `erratum_localCompletion_nonOpen_not_order`): showing that both properness (`A < ⊤`) and openness
  are necessary in Proposition L689–695.

All results are proved under standard Lean axioms.

## Source correspondence

- Discussion and Proposition (lines 683–695): `CompletionProd`, `diagToCompletionProd`,
  `IsProperOpenLocalSubring`, `IsIrreducibleOrderWithConductorRadical`,
  `orderCompletionEmbedding`, `orderCompletionEmbedding_injective`,
  `irreducibleOrderEquivProperOpenLocalSubring`, `adicCompletionEquivLocalSubring`,
  `cyclotomic4_localCompletion_witness`, `erratum_localCompletion_top_not_irreducible`,
  `erratum_localCompletion_nonOpen_not_order`.
-/

public section

namespace Papers.arxiv_2606_10521

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped NumberField

section Definitions

/-- The finite product `∏ v ∈ S, AdicCompletion v.asIdeal (𝓞 K)` of `v`-adic completions of `𝓞 K`.
-/
abbrev CompletionProd (K : Type*) [Field K] (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  ∀ v : S, AdicCompletion v.1.asIdeal (𝓞 K)

/-- The diagonal ring homomorphism `𝓞 K →+* CompletionProd K S`. -/
noncomputable def diagToCompletionProd (K : Type*) [Field K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : 𝓞 K →+* CompletionProd K S :=
  RingHom.pi fun v : S ↦ algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K))

/-- Definitional characterization of `diagToCompletionProd`. -/
lemma diagToCompletionProd_def (K : Type*) [Field K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    diagToCompletionProd K S =
      RingHom.pi (fun v : S ↦ algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K))) := by
  rfl

@[simp, grind =] lemma diagToCompletionProd_apply (K : Type*) [Field K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (x : 𝓞 K) (v : S) :
    diagToCompletionProd K S x v = AdicCompletion.of v.1.asIdeal (𝓞 K) x := by
  rw [diagToCompletionProd_def, RingHom.pi_apply, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- A subring `A` of `CompletionProd K S` is a proper open local subring if `A` is a local ring,
`A < ⊤`, and `A` contains a product of positive powers of the maximal ideals of the factors. -/
def IsProperOpenLocalSubring (K : Type*) [Field K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (A : Subring (CompletionProd K S)) : Prop :=
  IsLocalRing A ∧ A < ⊤ ∧
    ∃ a : S → ℕ, (∀ v, 1 ≤ a v) ∧
      ∀ x : CompletionProd K S,
        (∀ v : S,
          x v ∈ (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a v) →
        x ∈ A

/-- Definitional characterization of `IsProperOpenLocalSubring`. -/
lemma isProperOpenLocalSubring_def (K : Type*) [Field K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (A : Subring (CompletionProd K S)) :
    IsProperOpenLocalSubring K S A =
      (IsLocalRing A ∧ A < ⊤ ∧
        ∃ a : S → ℕ, (∀ v, 1 ≤ a v) ∧
          ∀ x : CompletionProd K S,
            (∀ v : S,
              x v ∈
                (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a v) →
            x ∈ A) := by rfl

/-- Characterization of `IsProperOpenLocalSubring` as an equivalence. -/
theorem isProperOpenLocalSubring_iff (K : Type*) [Field K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (A : Subring (CompletionProd K S)) :
    IsProperOpenLocalSubring K S A ↔
      IsLocalRing A ∧ A < ⊤ ∧
        ∃ a : S → ℕ, (∀ v, 1 ≤ a v) ∧
          ∀ x : CompletionProd K S,
            (∀ v : S,
              x v ∈
                (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a v) →
            x ∈ A := by rfl

/-- An order `O` in `K` is an irreducible order with conductor radical `∏ v ∈ S, v.asIdeal`. -/
def IsIrreducibleOrderWithConductorRadical (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (O : NumberFieldOrder K) : Prop :=
  IsIrreducibleOrder O ∧ O.conductor.radical = ∏ v ∈ S, v.asIdeal

/-- Definitional characterization of `IsIrreducibleOrderWithConductorRadical`. -/
lemma isIrreducibleOrderWithConductorRadical_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (O : NumberFieldOrder K) :
    IsIrreducibleOrderWithConductorRadical K S O =
      (IsIrreducibleOrder O ∧ O.conductor.radical = ∏ v ∈ S, v.asIdeal) := by rfl

/-- Characterization of `IsIrreducibleOrderWithConductorRadical` as an equivalence. -/
theorem isIrreducibleOrderWithConductorRadical_iff (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (O : NumberFieldOrder K) :
    IsIrreducibleOrderWithConductorRadical K S O ↔
      IsIrreducibleOrder O ∧ O.conductor.radical = ∏ v ∈ S, v.asIdeal := by rfl

/-- Extract irreducibility from `IsIrreducibleOrderWithConductorRadical`. -/
theorem IsIrreducibleOrderWithConductorRadical.isIrreducible {K : Type*} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {O : NumberFieldOrder K}
    (hO : IsIrreducibleOrderWithConductorRadical K S O) :
    IsIrreducibleOrder O :=
  ((isIrreducibleOrderWithConductorRadical_iff K S O).mp hO).1

/-- Extract the conductor radical equality from `IsIrreducibleOrderWithConductorRadical`. -/
theorem IsIrreducibleOrderWithConductorRadical.conductor_radical {K : Type*} [Field K]
    [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))} {O : NumberFieldOrder K}
    (hO : IsIrreducibleOrderWithConductorRadical K S O) :
    O.conductor.radical = ∏ v ∈ S, v.asIdeal :=
  ((isIrreducibleOrderWithConductorRadical_iff K S O).mp hO).2

end Definitions

section AdicHelpers

variable {K : Type*} [Field K] [NumberField K]

private lemma factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  have h1 := x.2 hle
  have hle_m : I ^ m • (⊤ : Ideal R) ≤ I ^ m := by rw [Ideal.smul_top_eq_map]; simp
  have h2 : Ideal.Quotient.factor hle_m (AdicCompletion.transitionMap I R hle (x.1 n)) =
      AdicCompletion.evalₐ I m x := by
    rw [h1]
    exact AdicCompletion.factor_eval_eq_evalₐ I x hle_m
  rw [← h2]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hr' : x.1 n = Ideal.Quotient.mk (I ^ n • (⊤ : Ideal R)) r := by
    have hge_n : I ^ n ≤ I ^ n • (⊤ : Ideal R) := by rw [Ideal.smul_top_eq_map]; simp
    have hfac := AdicCompletion.factor_evalₐ_eq_eval I x hge_n
    rw [← hr] at hfac
    simpa [AdicCompletion.eval] using hfac.symm
  rw [← hr, hr']
  change Ideal.Quotient.factor _ (Ideal.Quotient.mk (I ^ n) r) =
    Ideal.Quotient.factor hle_m
      (AdicCompletion.transitionMap I R hle (Ideal.Quotient.mk (I ^ n • (⊤ : Ideal R)) r))
  rw [AdicCompletion.transitionMap_ideal_mk]
  rfl

private lemma mem_map_pow_iff_evalₐ_eq_zero (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (x : AdicCompletion v.asIdeal (𝓞 K)) :
    x ∈ (v.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.asIdeal (𝓞 K)))) ^ n ↔
      AdicCompletion.evalₐ v.asIdeal n x = 0 := by
  have hfg : v.asIdeal.FG := IsNoetherian.noetherian v.asIdeal
  rw [← Ideal.map_pow, ← AdicCompletion.ker_evalₐ_eq_map_pow hfg n, RingHom.mem_ker]

private lemma isLocalRing_adicCompletion_of_isMaximal {R : Type*} [CommRing R] [IsNoetherianRing R]
    (m : Ideal R) [m.IsMaximal] : IsLocalRing (AdicCompletion m R) := by
  have hfg : m.FG := IsNoetherian.noetherian m
  have hmax : (m.map (algebraMap R (AdicCompletion m R))).IsMaximal :=
    AdicCompletion.isMaximal_map_of_le m m le_rfl hfg
  have hcomp : IsAdicComplete (m.map (algebraMap R (AdicCompletion m R))) (AdicCompletion m R) :=
    AdicCompletion.isAdicComplete_self m hfg
  exact isLocalRing_of_isAdicComplete_maximal (m.map (algebraMap R (AdicCompletion m R)))

private lemma isLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    (e : R ≃+* S) : IsLocalRing S := by
  have hnt : Nontrivial S := e.injective.nontrivial
  exact IsLocalRing.of_surjective' e.toRingHom e.surjective

omit [NumberField K] in
private lemma nontrivial_adicCompletion_prime (v : HeightOneSpectrum (𝓞 K)) :
    Nontrivial (AdicCompletion v.asIdeal (𝓞 K)) := by
  have hnt : Nontrivial (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr v.isPrime.ne_top
  exact RingHom.domain_nontrivial (AdicCompletion.evalOneₐ v.asIdeal).toRingHom

private lemma exists_diag_sub_mem_ker (S : Finset (HeightOneSpectrum (𝓞 K))) (a : S → ℕ)
    (x : CompletionProd K S) :
    ∃ r : 𝓞 K, ∀ v : S,
      x v - diagToCompletionProd K S r v ∈
        (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a v := by
  have hpair : Pairwise (Function.onFun IsCoprime fun v : S ↦ v.1.asIdeal ^ a v) := by
    intro v w hne
    have hcop := pairwise_isCoprime_asIdeal S v.2 w.2 (fun h ↦ hne (Subtype.ext h))
    exact hcop.pow
  let e := Ideal.quotientInfRingEquivPiQuotient (fun v : S ↦ v.1.asIdeal ^ a v) hpair
  let target : ∀ v : S, 𝓞 K ⧸ v.1.asIdeal ^ a v :=
    fun v ↦ AdicCompletion.evalₐ v.1.asIdeal (a v) (x v)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e.symm target)
  refine ⟨r, fun v ↦ ?_⟩
  rw [mem_map_pow_iff_evalₐ_eq_zero, map_sub, diagToCompletionProd_apply, AdicCompletion.evalₐ_of,
    sub_eq_zero]
  have hv := congrFun (e.apply_symm_apply target) v
  rw [← hr, Ideal.quotientInfRingEquivPiQuotient_mk_apply] at hv
  exact hv.symm

private lemma eq_of_open_of_comap_eq {S : Finset (HeightOneSpectrum (𝓞 K))}
    {A₁ A₂ : Subring (CompletionProd K S)} {a₁ a₂ : S → ℕ}
    (h₁ : ∀ x : CompletionProd K S,
      (∀ v : S,
        x v ∈ (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a₁ v) →
      x ∈ A₁)
    (h₂ : ∀ x : CompletionProd K S,
      (∀ v : S,
        x v ∈ (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a₂ v) →
      x ∈ A₂)
    (hcomap : A₁.comap (diagToCompletionProd K S) = A₂.comap (diagToCompletionProd K S)) :
    A₁ = A₂ := by
  let a : S → ℕ := fun v ↦ max (a₁ v) (a₂ v)
  have hA₁ : ∀ x : CompletionProd K S,
      (∀ v : S,
        x v ∈ (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a v) →
      x ∈ A₁ := fun x hx ↦
    h₁ x fun v ↦ Ideal.pow_le_pow_right (le_max_left _ _) (hx v)
  have hA₂ : ∀ x : CompletionProd K S,
      (∀ v : S,
        x v ∈ (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a v) →
      x ∈ A₂ := fun x hx ↦
    h₂ x fun v ↦ Ideal.pow_le_pow_right (le_max_right _ _) (hx v)
  ext x
  obtain ⟨r, hr⟩ := exists_diag_sub_mem_ker S a x
  have h1 : x - diagToCompletionProd K S r ∈ A₁ := hA₁ _ hr
  have h2 : x - diagToCompletionProd K S r ∈ A₂ := hA₂ _ hr
  constructor
  · intro hx
    have hr1 : diagToCompletionProd K S r ∈ A₁ := by
      have hsub := A₁.sub_mem hx h1
      simpa using hsub
    have hr2 : diagToCompletionProd K S r ∈ A₂ := by
      have hmem : r ∈ A₁.comap (diagToCompletionProd K S) := hr1
      rw [hcomap] at hmem
      exact hmem
    have hadd := A₂.add_mem hr2 h2
    simpa using hadd
  · intro hx
    have hr2 : diagToCompletionProd K S r ∈ A₂ := by
      have hsub := A₂.sub_mem hx h2
      simpa using hsub
    have hr1 : diagToCompletionProd K S r ∈ A₁ := by
      have hmem : r ∈ A₂.comap (diagToCompletionProd K S) := hr2
      rw [← hcomap] at hmem
      exact hmem
    have hadd := A₁.add_mem hr1 h1
    simpa using hadd

private lemma uniqueSingularPrimeFiberFinset_eq_of_radical {S : Finset (HeightOneSpectrum (𝓞 K))}
    (O : NumberFieldOrder K) (hO : IsIrreducibleOrderWithConductorRadical K S O) :
    uniqueSingularPrimeFiberFinset O hO.isIrreducible = S := by
  have hrad : (∏ v ∈ uniqueSingularPrimeFiberFinset O hO.isIrreducible, v.asIdeal) =
      ∏ v ∈ S, v.asIdeal := by
    rw [← conductor_radical_eq_prod O hO.isIrreducible, hO.conductor_radical]
  ext w
  have h1 := prod_pow_le_prime_iff (uniqueSingularPrimeFiberFinset O hO.isIrreducible)
    (fun _ ↦ 1) (fun _ _ ↦ le_rfl) w
  have h2 := prod_pow_le_prime_iff S (fun _ ↦ 1) (fun _ _ ↦ le_rfl) w
  simp only [pow_one] at h1 h2
  rw [← h1, hrad, h2]

private lemma comap_conductor_pow_le_conductorContraction_pow (O : NumberFieldOrder K) (k : ℕ) :
    (O.conductor ^ (k + 1)).comap (orderToRingOfIntegersHom O) ≤
      O.conductorContraction ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, conductorContraction_eq_comap_conductor]
    exact le_rfl
  | succ k ih =>
    intro y hy
    rw [Ideal.mem_comap] at hy
    have hmain : ∀ w ∈ O.conductor ^ (k + 1 + 1),
        ∃ z ∈ O.conductorContraction ^ (k + 1 + 1), orderToRingOfIntegersHom O z = w := by
      intro w hw
      rw [pow_succ'] at hw
      refine Submodule.mul_induction_on hw ?_ ?_
      · intro a ha b hb
        have haO : (a : K) ∈ O.toSubalgebra := O.conductor_le_order ha
        let a' : O.toSubalgebra := ⟨(a : K), haO⟩
        have ha'_eq : orderToRingOfIntegersHom O a' = a :=
          Subtype.ext (coe_orderToRingOfIntegersHom_apply O a')
        have ha'_mem : a' ∈ O.conductorContraction := by
          rw [conductorContraction_eq_comap_conductor, Ideal.mem_comap, ha'_eq]
          exact ha
        have hb_cond : b ∈ O.conductor := Ideal.pow_le_self (Nat.succ_ne_zero k) hb
        have hbO : (b : K) ∈ O.toSubalgebra := O.conductor_le_order hb_cond
        let b' : O.toSubalgebra := ⟨(b : K), hbO⟩
        have hb'_eq : orderToRingOfIntegersHom O b' = b :=
          Subtype.ext (coe_orderToRingOfIntegersHom_apply O b')
        have hb'_mem : b' ∈ O.conductorContraction ^ (k + 1) := by
          apply ih
          rw [Ideal.mem_comap, hb'_eq]
          exact hb
        refine ⟨a' * b', ?_, by rw [map_mul, ha'_eq, hb'_eq]⟩
        rw [pow_succ']
        exact Ideal.mul_mem_mul ha'_mem hb'_mem
      · rintro x₁ x₂ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
        exact ⟨z₁ + z₂, Ideal.add_mem _ hz₁ hz₂, (orderToRingOfIntegersHom O).map_add z₁ z₂⟩
    obtain ⟨z, hz, hzy⟩ := hmain _ hy
    exact (orderToRingOfIntegersHom_injective O hzy) ▸ hz

private lemma comap_conductor_pow_le_uniqueSingularPrime_pow (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrder O) (k : ℕ) :
    (O.conductor ^ k).comap (orderToRingOfIntegersHom O) ≤
      (uniqueSingularPrime O hO).asIdeal ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    have hle : O.conductorContraction ≤ (uniqueSingularPrime O hO).asIdeal :=
      (mem_singularPrimes_order_iff O (uniqueSingularPrime O hO)).mp
        (uniqueSingularPrime_mem_singularPrimes O hO)
    exact (comap_conductor_pow_le_conductorContraction_pow O k).trans
      (Ideal.pow_right_mono hle (k + 1))

end AdicHelpers

section ForwardMap

variable {K : Type*} [Field K] [NumberField K]
variable {S : Finset (HeightOneSpectrum (𝓞 K))}

private lemma comap_asIdeal_eq_uniqueSingularPrime (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) (v : S) :
    v.1.asIdeal.comap (orderToRingOfIntegersHom O) =
      (uniqueSingularPrime O hO.isIrreducible).asIdeal := by
  have hv_mem : v.1 ∈ uniqueSingularPrimeFiberFinset O hO.isIrreducible := by
    rw [uniqueSingularPrimeFiberFinset_eq_of_radical O hO]
    exact v.2
  exact comap_asIdeal_eq_of_mem_primeFiberOK O (uniqueSingularPrime O hO.isIrreducible)
    ((mem_uniqueSingularPrimeFiberFinset_iff O hO.isIrreducible).mp hv_mem)

private lemma uniqueSingularPrime_pow_le_comap (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) (v : S) (n : ℕ) :
    (uniqueSingularPrime O hO.isIrreducible).asIdeal ^ n ≤
      (v.1.asIdeal ^ n).comap (orderToRingOfIntegersHom O) := by
  have h1 : (uniqueSingularPrime O hO.isIrreducible).asIdeal ≤
      v.1.asIdeal.comap (orderToRingOfIntegersHom O) :=
    (comap_asIdeal_eq_uniqueSingularPrime O hO v).ge
  have h2 : (uniqueSingularPrime O hO.isIrreducible).asIdeal.map (orderToRingOfIntegersHom O) ≤
      v.1.asIdeal := Ideal.map_le_iff_le_comap.mpr h1
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono h2 n

private lemma orderCompletionComponentHom_compat (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) (v : S) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow v.1.asIdeal hle).comp
      ((Ideal.quotientMap (v.1.asIdeal ^ n) (orderToRingOfIntegersHom O)
        (uniqueSingularPrime_pow_le_comap O hO v n)).comp
          (AdicCompletion.evalₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal n).toRingHom) =
      (Ideal.quotientMap (v.1.asIdeal ^ m) (orderToRingOfIntegersHom O)
        (uniqueSingularPrime_pow_le_comap O hO v m)).comp
          (AdicCompletion.evalₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal m).toRingHom := by
  ext x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal n x)
  have hrm : AdicCompletion.evalₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal m x =
      Ideal.Quotient.mk ((uniqueSingularPrime O hO.isIrreducible).asIdeal ^ m) r := by
    rw [← factorPow_evalₐ _ hle x, ← hr]
    rfl
  rw [← hr, hrm]
  rfl

private noncomputable def orderCompletionComponentHom (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) (v : S) :
    AdicCompletion (uniqueSingularPrime O hO.isIrreducible).asIdeal O.toSubalgebra →+*
      AdicCompletion v.1.asIdeal (𝓞 K) :=
  AdicCompletion.liftRingHom v.1.asIdeal
    (fun n ↦ (Ideal.quotientMap (v.1.asIdeal ^ n) (orderToRingOfIntegersHom O)
      (uniqueSingularPrime_pow_le_comap O hO v n)).comp
        (AdicCompletion.evalₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal n).toRingHom)
    (fun hle ↦ orderCompletionComponentHom_compat O hO v hle)

/-- The canonical embedding `AdicCompletion ρ.asIdeal O.toSubalgebra →+* CompletionProd K S`
for an irreducible order `O` with conductor radical `∏ v ∈ S, v.asIdeal`. -/
noncomputable def orderCompletionEmbedding (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) :
    AdicCompletion (uniqueSingularPrime O hO.isIrreducible).asIdeal O.toSubalgebra →+*
      CompletionProd K S :=
  RingHom.pi fun v ↦ orderCompletionComponentHom O hO v

private lemma evalₐ_orderCompletionEmbedding (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) (v : S) (n : ℕ)
    (x : AdicCompletion (uniqueSingularPrime O hO.isIrreducible).asIdeal O.toSubalgebra) :
    AdicCompletion.evalₐ v.1.asIdeal n (orderCompletionEmbedding O hO x v) =
      Ideal.quotientMap (v.1.asIdeal ^ n) (orderToRingOfIntegersHom O)
        (uniqueSingularPrime_pow_le_comap O hO v n)
        (AdicCompletion.evalₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal n x) := by
  exact AdicCompletion.evalₐ_liftRingHom v.1.asIdeal _
    (fun hle ↦ orderCompletionComponentHom_compat O hO v hle) n x

/-- `orderCompletionEmbedding` agrees with `diagToCompletionProd` on `O.toSubalgebra`. -/
theorem orderCompletionEmbedding_of (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) (x : O.toSubalgebra) :
    orderCompletionEmbedding O hO
        (AdicCompletion.of (uniqueSingularPrime O hO.isIrreducible).asIdeal O.toSubalgebra x) =
      diagToCompletionProd K S (orderToRingOfIntegersHom O x) := by
  funext v
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_orderCompletionEmbedding, AdicCompletion.evalₐ_of, diagToCompletionProd_apply,
    AdicCompletion.evalₐ_of]
  rfl

/-- `orderCompletionEmbedding O hO` is injective. -/
theorem orderCompletionEmbedding_injective (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) :
    Function.Injective (orderCompletionEmbedding O hO) := by
  intro x₁ x₂ hxy
  suffices h0 : ∀ x, orderCompletionEmbedding O hO x = 0 → x = 0 from
    sub_eq_zero.mp (h0 (x₁ - x₂) (by rw [(orderCompletionEmbedding O hO).map_sub, hxy, sub_self]))
  intro x hx
  obtain ⟨a, ha_pos, hcond⟩ := exists_conductor_eq_prod_pow O hO.isIrreducible
  rw [uniqueSingularPrimeFiberFinset_eq_of_radical O hO] at ha_pos hcond
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [map_zero]
  let m : ℕ := max n (S.sup fun v ↦ n * a v)
  have hnm : n ≤ m := le_max_left _ _
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal m x)
  have hrc : ∀ k ≤ m,
      AdicCompletion.evalₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal k x =
        Ideal.Quotient.mk ((uniqueSingularPrime O hO.isIrreducible).asIdeal ^ k) r := by
    intro k hkm
    rw [← factorPow_evalₐ _ hkm x, ← hr]
    rfl
  have hmem_v : ∀ v ∈ S, orderToRingOfIntegersHom O r ∈ v.asIdeal ^ (n * a v) := by
    intro v hv
    have hle : n * a v ≤ m :=
      (Finset.le_sup (f := fun w ↦ n * a w) hv).trans (le_max_right _ _)
    have hev := evalₐ_orderCompletionEmbedding O hO ⟨v, hv⟩ (n * a v) x
    rw [hx, Pi.zero_apply, map_zero, hrc (n * a v) hle] at hev
    exact Ideal.Quotient.eq_zero_iff_mem.mp hev.symm
  have hmem_In : orderToRingOfIntegersHom O r ∈ O.conductor ^ n := by
    rw [hcond, ← Finset.prod_pow]
    have hpow_eq : (∏ v ∈ S, (v.asIdeal ^ a v) ^ n) = ∏ v ∈ S, v.asIdeal ^ (n * a v) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← pow_mul, mul_comm]
    rw [hpow_eq, prod_pow_eq_iInf_pow]
    exact Ideal.mem_iInf.mpr fun v ↦ Ideal.mem_iInf.mpr fun hv ↦ hmem_v v hv
  have hr_rho : r ∈ (uniqueSingularPrime O hO.isIrreducible).asIdeal ^ n :=
    comap_conductor_pow_le_uniqueSingularPrime_pow O hO.isIrreducible n hmem_In
  rw [hrc n hnm, Ideal.Quotient.eq_zero_iff_mem]
  exact hr_rho

/-- The diagonal contraction of the range of `orderCompletionEmbedding O hO` equals
`O.toRingOfIntegers.toSubring`. -/
theorem comap_range_orderCompletionEmbedding (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) :
    (orderCompletionEmbedding O hO).range.comap (diagToCompletionProd K S) =
      O.toRingOfIntegers.toSubring := by
  obtain ⟨a, _, hcond⟩ := exists_conductor_eq_prod_pow O hO.isIrreducible
  rw [uniqueSingularPrimeFiberFinset_eq_of_radical O hO] at hcond
  ext x
  simp only [Subring.mem_comap, RingHom.mem_range, Subalgebra.mem_toSubring]
  constructor
  · rintro ⟨ξ, hξ⟩
    let m : ℕ := S.sup a
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal m ξ)
    have hrc : ∀ k ≤ m,
        AdicCompletion.evalₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal k ξ =
          Ideal.Quotient.mk ((uniqueSingularPrime O hO.isIrreducible).asIdeal ^ k) r := by
      intro k hkm
      rw [← factorPow_evalₐ _ hkm ξ, ← hr]
      rfl
    have hsub_cond : x - orderToRingOfIntegersHom O r ∈ O.conductor := by
      rw [hcond, prod_pow_eq_iInf_pow]
      refine Ideal.mem_iInf.mpr fun v ↦ Ideal.mem_iInf.mpr fun hv ↦ ?_
      have hle : a v ≤ m := Finset.le_sup (f := a) hv
      have hev := evalₐ_orderCompletionEmbedding O hO ⟨v, hv⟩ (a v) ξ
      rw [hξ, diagToCompletionProd_apply, AdicCompletion.evalₐ_of, hrc (a v) hle] at hev
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hev
    have hsub_mem : x - orderToRingOfIntegersHom O r ∈ O.toRingOfIntegers :=
      O.conductor_le_toRingOfIntegers hsub_cond
    have hr_mem : orderToRingOfIntegersHom O r ∈ O.toRingOfIntegers := by
      rw [NumberFieldOrder.mem_toRingOfIntegers, coe_orderToRingOfIntegersHom_apply]
      exact r.2
    have hadd := O.toRingOfIntegers.add_mem hr_mem hsub_mem
    simpa using hadd
  · intro hx
    refine ⟨AdicCompletion.of (uniqueSingularPrime O hO.isIrreducible).asIdeal O.toSubalgebra
      (O.toRingOfIntegersEquiv ⟨x, hx⟩), ?_⟩
    rw [orderCompletionEmbedding_of]
    congr 1
    exact Subtype.ext ((coe_orderToRingOfIntegersHom_apply O _).trans
      (O.coe_toRingOfIntegersEquiv ⟨x, hx⟩))

/-- The range of `orderCompletionEmbedding O hO` is a proper open local subring of
`CompletionProd K S`. -/
theorem isProperOpenLocalSubring_range_orderCompletionEmbedding (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) :
    IsProperOpenLocalSubring K S (orderCompletionEmbedding O hO).range := by
  have hS_ne : S.Nonempty := by
    rw [← uniqueSingularPrimeFiberFinset_eq_of_radical O hO]
    exact uniqueSingularPrimeFiberFinset_nonempty O hO.isIrreducible
  have hnoeth : IsNoetherianRing O.toSubalgebra := by
    have hfin : Module.Finite ℤ O.toSubalgebra := O.finite
    have hnz : IsNoetherian ℤ O.toSubalgebra :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ O.toSubalgebra
    exact isNoetherian_of_tower ℤ hnz
  have hmax : (uniqueSingularPrime O hO.isIrreducible).asIdeal.IsMaximal :=
    O.isMaximal_of_isPrime_ne_bot (uniqueSingularPrime O hO.isIrreducible).ne_bot
  have hloc_dom : IsLocalRing
      (AdicCompletion (uniqueSingularPrime O hO.isIrreducible).asIdeal O.toSubalgebra) :=
    isLocalRing_adicCompletion_of_isMaximal (uniqueSingularPrime O hO.isIrreducible).asIdeal
  let e : AdicCompletion (uniqueSingularPrime O hO.isIrreducible).asIdeal O.toSubalgebra ≃+*
      (orderCompletionEmbedding O hO).range :=
    RingEquiv.ofBijective (orderCompletionEmbedding O hO).rangeRestrict
      ⟨fun _ _ hab ↦ orderCompletionEmbedding_injective O hO (congrArg Subtype.val hab),
        (orderCompletionEmbedding O hO).rangeRestrict_surjective⟩
  have hloc : IsLocalRing (orderCompletionEmbedding O hO).range :=
    isLocalRing_of_ringEquiv e
  have hlt : (orderCompletionEmbedding O hO).range < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hcomap : O.toRingOfIntegers.toSubring = ⊤ := by
      rw [← comap_range_orderCompletionEmbedding O hO, htop, Subring.comap_top]
    have hcond_top : O.conductor = ⊤ := by
      rw [Ideal.eq_top_iff_one, NumberFieldOrder.mem_conductor_iff]
      intro y
      have hy : y ∈ O.toRingOfIntegers := by
        have hmem : y ∈ O.toRingOfIntegers.toSubring := hcomap ▸ Subring.mem_top y
        exact hmem
      simpa using (NumberFieldOrder.mem_toRingOfIntegers O).mp hy
    obtain ⟨v₀, hv₀⟩ := hS_ne
    have hle_v₀ : O.conductor ≤ v₀.asIdeal := by
      rw [conductor_le_iff_mem_uniqueSingularPrimeFiberFinset O hO.isIrreducible,
        uniqueSingularPrimeFiberFinset_eq_of_radical O hO]
      exact hv₀
    exact v₀.isPrime.ne_top (top_le_iff.mp (hcond_top ▸ hle_v₀))
  obtain ⟨a, ha_pos, hcond⟩ := exists_conductor_eq_prod_pow O hO.isIrreducible
  rw [uniqueSingularPrimeFiberFinset_eq_of_radical O hO] at ha_pos hcond
  refine (isProperOpenLocalSubring_iff K S _).mpr
    ⟨hloc, hlt, fun v ↦ a v.1, fun v ↦ ha_pos v.1 v.2, fun x hx ↦ ?_⟩
  have hchoose : ∀ n : ℕ, ∃ y : O.toSubalgebra,
      n = 0 ∨ ∀ v : S,
        Ideal.Quotient.mk (v.1.asIdeal ^ (n * a v.1)) (orderToRingOfIntegersHom O y) =
          AdicCompletion.evalₐ v.1.asIdeal (n * a v.1) (x v) := by
    intro n
    cases n with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ k =>
      obtain ⟨z, hz⟩ := exists_diag_sub_mem_ker S (fun v ↦ (k + 1) * a v.1) x
      have hz_eq : ∀ v : S,
          Ideal.Quotient.mk (v.1.asIdeal ^ ((k + 1) * a v.1)) z =
            AdicCompletion.evalₐ v.1.asIdeal ((k + 1) * a v.1) (x v) := by
        intro v
        have hzv := (mem_map_pow_iff_evalₐ_eq_zero v.1 ((k + 1) * a v.1) _).mp (hz v)
        rw [map_sub, diagToCompletionProd_apply, AdicCompletion.evalₐ_of, sub_eq_zero] at hzv
        exact hzv.symm
      have hz_cond : z ∈ O.conductor := by
        rw [hcond, prod_pow_eq_iInf_pow]
        refine Ideal.mem_iInf.mpr fun v ↦ Ideal.mem_iInf.mpr fun hv ↦ ?_
        have hle : a v ≤ (k + 1) * a v := Nat.le_mul_of_pos_left (a v) (Nat.succ_pos k)
        have hfac := congrArg (Ideal.Quotient.factorPow v.asIdeal hle) (hz_eq ⟨v, hv⟩)
        rw [factorPow_evalₐ _ hle] at hfac
        have hzero : AdicCompletion.evalₐ v.asIdeal (a v) (x ⟨v, hv⟩) = 0 :=
          (mem_map_pow_iff_evalₐ_eq_zero v (a v) _).mp (hx ⟨v, hv⟩)
        rw [hzero] at hfac
        exact Ideal.Quotient.eq_zero_iff_mem.mp hfac
      refine ⟨⟨(z : K), O.conductor_le_order hz_cond⟩, Or.inr fun v ↦ ?_⟩
      have heq : orderToRingOfIntegersHom O ⟨(z : K), O.conductor_le_order hz_cond⟩ = z :=
        Subtype.ext (coe_orderToRingOfIntegersHom_apply O _)
      rw [heq]
      exact hz_eq v
  choose y hy using hchoose
  have hcauchy : ∀ n : ℕ,
      y n ≡ y (n + 1)
        [SMOD ((uniqueSingularPrime O hO.isIrreducible).asIdeal ^ n •
          (⊤ : Submodule O.toSubalgebra O.toSubalgebra))] := by
    intro n
    cases n with
    | zero =>
      refine SModEq.sub_mem.mpr ?_
      simp
    | succ k =>
      refine SModEq.sub_mem.mpr ?_
      simp only [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
        Submodule.restrictScalars_mem]
      have hy1 := (hy (k + 1)).resolve_left (Nat.succ_ne_zero k)
      have hy2 := (hy (k + 2)).resolve_left (Nat.succ_ne_zero (k + 1))
      have hdiff_cond :
          orderToRingOfIntegersHom O (y (k + 1) - y (k + 2)) ∈ O.conductor ^ (k + 1) := by
        rw [hcond, ← Finset.prod_pow]
        have hpow_eq : (∏ v ∈ S, (v.asIdeal ^ a v) ^ (k + 1)) =
            ∏ v ∈ S, v.asIdeal ^ ((k + 1) * a v) :=
          Finset.prod_congr rfl fun v _ ↦ by rw [← pow_mul, mul_comm]
        rw [hpow_eq, prod_pow_eq_iInf_pow]
        refine Ideal.mem_iInf.mpr fun v ↦ Ideal.mem_iInf.mpr fun hv ↦ ?_
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero, hy1 ⟨v, hv⟩]
        have hle : (k + 1) * a v ≤ (k + 2) * a v :=
          Nat.mul_le_mul_right (a v) (Nat.le_succ (k + 1))
        have hfac := congrArg (Ideal.Quotient.factorPow v.asIdeal hle) (hy2 ⟨v, hv⟩)
        rw [factorPow_evalₐ _ hle] at hfac
        exact hfac.symm
      exact comap_conductor_pow_le_uniqueSingularPrime_pow O hO.isIrreducible (k + 1) hdiff_cond
  let seq :
      AdicCompletion.AdicCauchySequence (uniqueSingularPrime O hO.isIrreducible).asIdeal
        O.toSubalgebra :=
    AdicCompletion.AdicCauchySequence.mk (uniqueSingularPrime O hO.isIrreducible).asIdeal
      O.toSubalgebra y hcauchy
  refine ⟨AdicCompletion.mkₐ (uniqueSingularPrime O hO.isIrreducible).asIdeal seq, ?_⟩
  funext v
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  cases n with
  | zero =>
    have hsub : Subsingleton (𝓞 K ⧸ v.1.asIdeal ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Subsingleton.elim _ _
  | succ k =>
    rw [evalₐ_orderCompletionEmbedding, AdicCompletion.evalₐ_mkₐ]
    have hyn : seq.val (k + 1) = y (k + 1) := rfl
    rw [hyn]
    have hle : k + 1 ≤ (k + 1) * a v.1 := Nat.le_mul_of_pos_right (k + 1) (ha_pos v.1 v.2)
    have hfac := congrArg (Ideal.Quotient.factorPow v.1.asIdeal hle)
      ((hy (k + 1)).resolve_left (Nat.succ_ne_zero k) v)
    rw [factorPow_evalₐ _ hle] at hfac
    exact hfac

end ForwardMap

section InverseMap

variable {K : Type*} [Field K] [NumberField K]
variable {S : Finset (HeightOneSpectrum (𝓞 K))}

omit [NumberField K] in
private lemma prod_pow_ne_bot (S : Finset (HeightOneSpectrum (𝓞 K))) (a : S → ℕ) :
    (∏ v ∈ S.attach, v.1.asIdeal ^ a v) ≠ ⊥ := by
  classical
  have hne : ∀ v ∈ S.attach, v.1.asIdeal ^ a v ≠ ⊥ := fun v _ ↦ pow_ne_zero (a v) v.1.ne_bot
  exact Finset.prod_ne_zero_iff.mpr hne

private lemma exists_pos_natCast_mem_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ m : ℕ, 0 < m ∧ (m : 𝓞 K) ∈ I := by
  have hfin : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (n : 𝓞 K ⧸ I))
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, Nat.cast_sub hlt.le, heq, sub_self]
  · refine ⟨a - b, Nat.sub_pos_of_lt hgt, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, Nat.cast_sub hgt.le, heq, sub_self]

private noncomputable def orderOfOpenSubring (A : Subring (CompletionProd K S))
    (a : S → ℕ)
    (ha_open : ∀ x : CompletionProd K S,
      (∀ v : S,
        x v ∈ (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a v) →
      x ∈ A) : NumberFieldOrder K := by
  classical
  let B : Subring (𝓞 K) := A.comap (diagToCompletionProd K S)
  let R : Subalgebra ℤ K :=
    { (B.map (algebraMap (𝓞 K) K)) with
      algebraMap_mem' := fun z ↦ ⟨(z : 𝓞 K), intCast_mem B z, by simp⟩ }
  let I : Ideal (𝓞 K) := ∏ v ∈ S.attach, v.1.asIdeal ^ a v
  have hI_le_B : ∀ r ∈ I, r ∈ B := by
    intro r hr
    refine ha_open _ fun v ↦ ?_
    rw [mem_map_pow_iff_evalₐ_eq_zero, diagToCompletionProd_apply, AdicCompletion.evalₐ_of,
      Ideal.Quotient.eq_zero_iff_mem]
    have hle : I ≤ v.1.asIdeal ^ a v := by
      have hprod : I = ∏ w ∈ S, w.asIdeal ^ (if hw : w ∈ S then a ⟨w, hw⟩ else 0) := by
        dsimp only [I]
        rw [← Finset.prod_attach (s := S)
          (f := fun w ↦ w.asIdeal ^ (if hw : w ∈ S then a ⟨w, hw⟩ else 0))]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        simp [w.2]
      rw [hprod, prod_pow_eq_iInf_pow]
      have hle' := iInf₂_le (f := fun w (_ : w ∈ S) ↦
        w.asIdeal ^ (if hw : w ∈ S then a ⟨w, hw⟩ else 0)) v.1 v.2
      simpa [v.2] using hle'
    exact hle hr
  have hle_OK : R ≤ integralClosure ℤ K := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  have hfin : Module.Finite ℤ R := by
    let f : R →ₗ[ℤ] 𝓞 K :=
      { toFun := fun x ↦ ⟨x.1, hle_OK x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective f := fun x y h ↦
      Subtype.ext (congrArg (fun z : 𝓞 K ↦ (z : K)) h)
    have hnoeth : IsNoetherian ℤ (𝓞 K) :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ (𝓞 K)
    have hfg : (LinearMap.range f).FG := IsNoetherian.noetherian (LinearMap.range f)
    have hfin_range : Module.Finite ℤ (LinearMap.range f) :=
      Module.Finite.iff_fg.mpr hfg
    exact Module.Finite.equiv (LinearEquiv.ofInjective f hinj).symm
  have hspans : Submodule.span ℚ (R : Set K) = ⊤ := by
    obtain ⟨m, hm_pos, hm_mem⟩ := exists_pos_natCast_mem_of_ne_bot (prod_pow_ne_bot S a)
    have htop := (maximalNumberFieldOrder K).spans
    rw [maximalNumberFieldOrder_toSubalgebra] at htop
    refine top_le_iff.mp (htop ▸ Submodule.span_le.mpr fun x hx ↦ ?_)
    let xOK : 𝓞 K := ⟨x, hx⟩
    have hmx_I : (m : 𝓞 K) * xOK ∈ I := I.mul_mem_right xOK hm_mem
    have hmx_R : (m : K) * x ∈ R := ⟨(m : 𝓞 K) * xOK, hI_le_B _ hmx_I, by
      rw [map_mul, map_natCast]; rfl⟩
    have hmx_span : (m : K) * x ∈ Submodule.span ℚ (R : Set K) := Submodule.subset_span hmx_R
    have hsmul := (Submodule.span ℚ (R : Set K)).smul_mem ((m : ℚ)⁻¹) hmx_span
    have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have heq : (m : ℚ)⁻¹ • ((m : K) * x) = x := by
      rw [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hm_ne]
    rwa [heq] at hsmul
  exact { toSubalgebra := R, finite := hfin, spans := hspans }

private lemma toRingOfIntegers_orderOfOpenSubring (A : Subring (CompletionProd K S)) (a : S → ℕ)
    (ha_open : ∀ x : CompletionProd K S,
      (∀ v : S,
        x v ∈ (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a v) →
      x ∈ A) :
    (orderOfOpenSubring A a ha_open).toRingOfIntegers.toSubring =
      A.comap (diagToCompletionProd K S) := by
  ext x
  simp only [Subalgebra.mem_toSubring, NumberFieldOrder.mem_toRingOfIntegers]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have heq : y = x := Subtype.ext hyx
    exact heq ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private lemma idempotent_eq_zero_or_one_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R]
    {e : R} (he : e * e = e) : e = 0 ∨ e = 1 := by
  have hprod : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel e 1) with hu | hu
  · right
    have h0 : 1 - e = 0 := (hu.mul_right_eq_zero).mp hprod
    exact (sub_eq_zero.mp h0).symm
  · left
    exact (hu.mul_left_eq_zero).mp hprod

private lemma isIrreducibleOrderWithConductorRadical_orderOfOpenSubring (hS : S.Nonempty)
    (A : Subring (CompletionProd K S)) (hA : IsProperOpenLocalSubring K S A)
    (a : S → ℕ) (ha_pos : ∀ v, 1 ≤ a v)
    (ha_open : ∀ x : CompletionProd K S,
      (∀ v : S,
        x v ∈ (v.1.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.1.asIdeal (𝓞 K)))) ^ a v) →
      x ∈ A) :
    IsIrreducibleOrderWithConductorRadical K S (orderOfOpenSubring A a ha_open) := by
  classical
  have hA' := (isProperOpenLocalSubring_iff K S A).mp hA
  let O := orderOfOpenSubring A a ha_open
  have hO_comap : O.toRingOfIntegers.toSubring = A.comap (diagToCompletionProd K S) :=
    toRingOfIntegers_orderOfOpenSubring A a ha_open
  let aExt : HeightOneSpectrum (𝓞 K) → ℕ := fun w ↦ if hw : w ∈ S then a ⟨w, hw⟩ else 0
  let I : Ideal (𝓞 K) := ∏ w ∈ S, w.asIdeal ^ aExt w
  have hI_inf : I = ⨅ w ∈ S, w.asIdeal ^ aExt w := prod_pow_eq_iInf_pow S aExt
  have hI_le_O : ∀ r ∈ I, r ∈ O.toRingOfIntegers := by
    intro r hr
    have hmem : r ∈ A.comap (diagToCompletionProd K S) := by
      refine ha_open _ fun v ↦ ?_
      rw [mem_map_pow_iff_evalₐ_eq_zero, diagToCompletionProd_apply, AdicCompletion.evalₐ_of,
        Ideal.Quotient.eq_zero_iff_mem]
      rw [hI_inf] at hr
      have hrv := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hr v.1) v.2
      simpa [aExt, v.2] using hrv
    have hmem' : r ∈ O.toRingOfIntegers.toSubring := hO_comap.symm ▸ hmem
    exact hmem'
  have hI_le_cond : I ≤ O.conductor := by
    intro r hr
    rw [NumberFieldOrder.mem_conductor_iff]
    intro y
    have hry : r * y ∈ O.toRingOfIntegers := hI_le_O _ (I.mul_mem_right y hr)
    exact (NumberFieldOrder.mem_toRingOfIntegers O).mp hry
  have hcond_le_v : ∀ v ∈ S, O.conductor ≤ v.asIdeal := by
    intro v₀ hv₀
    by_contra hnot
    have hcop_v₀ : IsCoprime O.conductor (v₀.asIdeal ^ aExt v₀) := by
      have hcop1 : IsCoprime O.conductor v₀.asIdeal := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        have heq : v₀.asIdeal = O.conductor ⊔ v₀.asIdeal :=
          v₀.isMaximal.eq_of_le hne le_sup_right
        exact hnot (heq ▸ le_sup_left)
      exact hcop1.pow_right
    by_cases hother : ∃ v₁ ∈ S, v₁ ≠ v₀
    · obtain ⟨v₁, hv₁, hne10⟩ := hother
      have hpair : Pairwise (Function.onFun IsCoprime fun v : S ↦ v.1.asIdeal ^ a v) := by
        intro v w hne
        exact (pairwise_isCoprime_asIdeal S v.2 w.2 (fun h ↦ hne (Subtype.ext h))).pow
      let eCRT := Ideal.quotientInfRingEquivPiQuotient (fun v : S ↦ v.1.asIdeal ^ a v) hpair
      let target : ∀ v : S, 𝓞 K ⧸ v.1.asIdeal ^ a v := fun v ↦ if v.1 = v₀ then 1 else 0
      obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective (eCRT.symm target)
      have hr₀_v : ∀ v : S,
          Ideal.Quotient.mk (v.1.asIdeal ^ a v) r₀ = if v.1 = v₀ then 1 else 0 := by
        intro v
        have hv := congrFun (eCRT.apply_symm_apply target) v
        rw [← hr₀, Ideal.quotientInfRingEquivPiQuotient_mk_apply] at hv
        exact hv
      obtain ⟨c, hc, u, hu, hcu⟩ := Ideal.isCoprime_iff_exists.mp hcop_v₀
      have hcr₀_mem : c * r₀ ∈ O.toRingOfIntegers :=
        O.conductor_le_toRingOfIntegers (O.conductor.mul_mem_right r₀ hc)
      have hcr₀_A : diagToCompletionProd K S (c * r₀) ∈ A := by
        have hmem : c * r₀ ∈ O.toRingOfIntegers.toSubring := hcr₀_mem
        rw [hO_comap] at hmem
        exact hmem
      let idem : CompletionProd K S := fun v ↦ if v.1 = v₀ then 1 else 0
      have hidem_sub : idem - diagToCompletionProd K S (c * r₀) ∈ A := by
        refine ha_open _ fun v ↦ ?_
        rw [mem_map_pow_iff_evalₐ_eq_zero, Pi.sub_apply, map_sub, diagToCompletionProd_apply,
          AdicCompletion.evalₐ_of, sub_eq_zero]
        by_cases hvv : v.1 = v₀
        · have hc_mk : Ideal.Quotient.mk (v.1.asIdeal ^ a v) c = 1 := by
            have hu' : u ∈ v.1.asIdeal ^ a v := by
              have hu'' : u ∈ v₀.asIdeal ^ a ⟨v₀, hv₀⟩ := by simpa [aExt, hv₀] using hu
              cases v with
              | mk vval hvmem =>
                dsimp only at hvv
                subst hvv
                exact hu''
            rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
              Ideal.Quotient.eq_zero_iff_mem]
            have hcu' : c - 1 = -u := by linear_combination hcu
            rw [hcu']
            exact Submodule.neg_mem _ hu'
          have hr_mk : Ideal.Quotient.mk (v.1.asIdeal ^ a v) r₀ = 1 := by
            simpa [hvv] using hr₀_v v
          simp only [idem, hvv, ↓reduceIte, map_one, map_mul, hc_mk, hr_mk, mul_one]
        · have hr_mk : Ideal.Quotient.mk (v.1.asIdeal ^ a v) r₀ = 0 := by
            simpa [hvv] using hr₀_v v
          simp only [idem, hvv, ↓reduceIte, map_zero, map_mul, hr_mk, mul_zero]
      have hidem_A : idem ∈ A := by
        have hadd := A.add_mem hcr₀_A hidem_sub
        simpa using hadd
      have hlocA : IsLocalRing A := hA'.1
      have hidem_sq : (⟨idem, hidem_A⟩ : A) * ⟨idem, hidem_A⟩ = ⟨idem, hidem_A⟩ := by
        ext v
        by_cases hvv : v.1 = v₀ <;> simp [idem, hvv]
      rcases idempotent_eq_zero_or_one_of_isLocalRing hidem_sq with h0 | h1
      · have hv0_eq : idem ⟨v₀, hv₀⟩ = 0 := congrFun (congrArg Subtype.val h0) ⟨v₀, hv₀⟩
        simp only [idem, ↓reduceIte] at hv0_eq
        have hnt := nontrivial_adicCompletion_prime v₀
        exact one_ne_zero hv0_eq
      · have hv1_eq : idem ⟨v₁, hv₁⟩ = 1 := congrFun (congrArg Subtype.val h1) ⟨v₁, hv₁⟩
        simp only [idem, hne10, ↓reduceIte] at hv1_eq
        have hnt := nontrivial_adicCompletion_prime v₁
        exact zero_ne_one hv1_eq
    · push Not at hother
      have hcond_top : O.conductor = ⊤ := by
        by_contra hne_top
        obtain ⟨M, hMmax, hleM⟩ := Ideal.exists_le_maximal O.conductor hne_top
        have hMne : M ≠ ⊥ := fun h0 ↦ O.conductor_ne_bot (le_bot_iff.mp (h0 ▸ hleM))
        let w : HeightOneSpectrum (𝓞 K) := ⟨M, hMmax.isPrime, hMne⟩
        have hw_mem : w ∈ S := by
          have hIw : I ≤ w.asIdeal := hI_le_cond.trans hleM
          exact (prod_pow_le_prime_iff S aExt
            (fun v hv ↦ by simpa [aExt, hv] using ha_pos ⟨v, hv⟩) w).mp hIw
        have hweq : w = v₀ := hother w hw_mem
        exact hnot (hweq ▸ hleM)
      have hcomap_top : A.comap (diagToCompletionProd K S) = ⊤ := by
        rw [← hO_comap, eq_top_iff]
        intro x _
        have h1 : (1 : 𝓞 K) ∈ O.conductor := hcond_top ▸ Submodule.mem_top
        have hx : x * 1 ∈ O.conductor := O.conductor.mul_mem_left x h1
        simpa using O.conductor_le_toRingOfIntegers hx
      have hA_top : A = ⊤ := eq_of_open_of_comap_eq (a₂ := a) ha_open (fun _ _ ↦ Subring.mem_top _)
        (by rw [hcomap_top, Subring.comap_top])
      exact hA'.2.1.ne hA_top
  have hcond_le_iff : ∀ w : HeightOneSpectrum (𝓞 K), O.conductor ≤ w.asIdeal ↔ w ∈ S := by
    intro w
    constructor
    · intro hle
      exact (prod_pow_le_prime_iff S aExt
        (fun v hv ↦ by simpa [aExt, hv] using ha_pos ⟨v, hv⟩) w).mp (hI_le_cond.trans hle)
    · exact hcond_le_v w
  have hrad : O.conductor.radical = ∏ v ∈ S, v.asIdeal :=
    radical_eq_prod_of_le_iff O.conductor_ne_bot S hcond_le_iff
  refine (isIrreducibleOrderWithConductorRadical_iff K S O).mpr ⟨?_, hrad⟩
  rw [isIrreducibleOrder_iff, isIrreducibleDomain_iff]
  obtain ⟨v₀, hv₀⟩ := hS
  let ρ₀ : HeightOneSpectrum O.toSubalgebra :=
    ⟨v₀.asIdeal.comap (orderToRingOfIntegersHom O), Ideal.comap_isPrime _ _,
      comap_prime_ne_bot_of_order O v₀⟩
  have hρ₀ : ρ₀ ∈ singularPrimes O.toSubalgebra := by
    rw [mem_singularPrimes_order_iff, conductorContraction_eq_comap_conductor]
    exact Ideal.comap_mono (hcond_le_v v₀ hv₀)
  refine ⟨ρ₀, hρ₀, fun ρ hρ ↦ ?_⟩
  let Φ : CompletionProd K S →+* (∀ v : S, 𝓞 K ⧸ v.1.asIdeal ^ a v) :=
    RingHom.pi fun v ↦
      (AdicCompletion.evalₐ v.1.asIdeal (a v)).toRingHom.comp (Pi.evalRingHom _ v)
  let π : A →+* (∀ v : S, 𝓞 K ⧸ v.1.asIdeal ^ a v) := Φ.comp A.subtype
  let π' : A →+* π.range := π.rangeRestrict
  have hπ'_surj : Function.Surjective π' := π.rangeRestrict_surjective
  have hψ_mem : ∀ r : O.toSubalgebra,
      Φ (diagToCompletionProd K S (orderToRingOfIntegersHom O r)) ∈ π.range := by
    intro r
    have hr_O : orderToRingOfIntegersHom O r ∈ O.toRingOfIntegers := by
      rw [NumberFieldOrder.mem_toRingOfIntegers, coe_orderToRingOfIntegersHom_apply]
      exact r.2
    have hr_A : diagToCompletionProd K S (orderToRingOfIntegersHom O r) ∈ A := by
      have hmem : orderToRingOfIntegersHom O r ∈ O.toRingOfIntegers.toSubring := hr_O
      rw [hO_comap] at hmem
      exact hmem
    exact ⟨⟨_, hr_A⟩, rfl⟩
  let ψ' : O.toSubalgebra →+* π.range :=
    (Φ.comp ((diagToCompletionProd K S).comp (orderToRingOfIntegersHom O))).codRestrict π.range
      hψ_mem
  have hψ'_surj : Function.Surjective ψ' := by
    rintro ⟨y, ⟨x, rfl⟩⟩
    obtain ⟨r, hr⟩ := exists_diag_sub_mem_ker S a x.1
    have hsub_A : x.1 - diagToCompletionProd K S r ∈ A := ha_open _ hr
    have hr_A : diagToCompletionProd K S r ∈ A := by
      have hsub := A.sub_mem x.2 hsub_A
      simpa using hsub
    have hr_O : r ∈ O.toRingOfIntegers := by
      have hmem : r ∈ O.toRingOfIntegers.toSubring := hO_comap.symm ▸ hr_A
      exact hmem
    refine ⟨O.toRingOfIntegersEquiv ⟨r, hr_O⟩, Subtype.ext ?_⟩
    funext v
    have hr_eq : orderToRingOfIntegersHom O (O.toRingOfIntegersEquiv ⟨r, hr_O⟩) = r :=
      Subtype.ext ((coe_orderToRingOfIntegersHom_apply O _).trans
        (O.coe_toRingOfIntegersEquiv ⟨r, hr_O⟩))
    change AdicCompletion.evalₐ v.1.asIdeal (a v)
        (diagToCompletionProd K S (orderToRingOfIntegersHom O
          (O.toRingOfIntegersEquiv ⟨r, hr_O⟩)) v) =
      AdicCompletion.evalₐ v.1.asIdeal (a v) (x.1 v)
    rw [hr_eq]
    have h0 := (mem_map_pow_iff_evalₐ_eq_zero v.1 (a v) _).mp (hr v)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hker_ψ' : RingHom.ker ψ' = I.comap (orderToRingOfIntegersHom O) := by
    ext r
    simp only [RingHom.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, Ideal.mem_comap]
    rw [hI_inf]
    constructor
    · intro hr
      refine Ideal.mem_iInf.mpr fun v ↦ Ideal.mem_iInf.mpr fun hv ↦ ?_
      have hv0 := congrFun hr ⟨v, hv⟩
      change AdicCompletion.evalₐ v.asIdeal (a ⟨v, hv⟩)
          (diagToCompletionProd K S (orderToRingOfIntegersHom O r) ⟨v, hv⟩) = 0 at hv0
      rw [diagToCompletionProd_apply, AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]
        at hv0
      simpa [aExt, hv] using hv0
    · intro hr
      funext v
      have hrv := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hr v.1) v.2
      change AdicCompletion.evalₐ v.1.asIdeal (a v)
          (diagToCompletionProd K S (orderToRingOfIntegersHom O r) v) = 0
      rw [diagToCompletionProd_apply, AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]
      simpa [aExt, v.2] using hrv
  have hker_le (τ : HeightOneSpectrum O.toSubalgebra) (hτ : τ ∈ singularPrimes O.toSubalgebra) :
      RingHom.ker ψ' ≤ τ.asIdeal := by
    rw [hker_ψ']
    have h1 : I.comap (orderToRingOfIntegersHom O) ≤ O.conductorContraction := by
      rw [conductorContraction_eq_comap_conductor]
      exact Ideal.comap_mono hI_le_cond
    exact h1.trans ((mem_singularPrimes_order_iff O τ).mp hτ)
  have hmax_map (τ : HeightOneSpectrum O.toSubalgebra) (hτ : τ ∈ singularPrimes O.toSubalgebra) :
      (τ.asIdeal.map ψ').IsMaximal := by
    have hmaxτ : τ.asIdeal.IsMaximal := O.isMaximal_of_isPrime_ne_bot τ.ne_bot
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le hψ'_surj (hker_le τ hτ)
  have hlocA : IsLocalRing A := hA'.1
  have hmax1 : (ρ.asIdeal.map ψ').IsMaximal := hmax_map ρ hρ
  have hmax2 : (ρ₀.asIdeal.map ψ').IsMaximal := hmax_map ρ₀ hρ₀
  have hcomap1 : ((ρ.asIdeal.map ψ').comap π').IsMaximal :=
    Ideal.comap_isMaximal_of_surjective π' hπ'_surj
  have hcomap2 : ((ρ₀.asIdeal.map ψ').comap π').IsMaximal :=
    Ideal.comap_isMaximal_of_surjective π' hπ'_surj
  have heq_A : (ρ.asIdeal.map ψ').comap π' = (ρ₀.asIdeal.map ψ').comap π' := by
    rw [IsLocalRing.eq_maximalIdeal hcomap1, IsLocalRing.eq_maximalIdeal hcomap2]
  have heq_map : ρ.asIdeal.map ψ' = ρ₀.asIdeal.map ψ' := by
    have h1 := congrArg (Ideal.map π') heq_A
    rwa [Ideal.map_comap_of_surjective π' hπ'_surj,
      Ideal.map_comap_of_surjective π' hπ'_surj] at h1
  have heq_asIdeal : ρ.asIdeal = ρ₀.asIdeal := by
    have h1 := congrArg (Ideal.comap ψ') heq_map
    rw [Ideal.comap_map_of_surjective' ψ' hψ'_surj,
      Ideal.comap_map_of_surjective' ψ' hψ'_surj,
      sup_eq_left.mpr (hker_le ρ hρ), sup_eq_left.mpr (hker_le ρ₀ hρ₀)] at h1
    exact h1
  exact HeightOneSpectrum.ext heq_asIdeal

end InverseMap

section Bijection

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- **Bijection between irreducible orders and proper open local subrings** (sharp repair):
for any nonempty finite set `S` of height-one primes of `𝓞 K`, irreducible orders with conductor
radical `∏ v ∈ S, v.asIdeal` correspond bijectively to proper open local subrings of
`CompletionProd K S`. -/
noncomputable def irreducibleOrderEquivProperOpenLocalSubring (hS : S.Nonempty) :
    { O : NumberFieldOrder K // IsIrreducibleOrderWithConductorRadical K S O } ≃
      { A : Subring (CompletionProd K S) // IsProperOpenLocalSubring K S A } where
  toFun O := ⟨(orderCompletionEmbedding O.1 O.2).range,
    isProperOpenLocalSubring_range_orderCompletionEmbedding O.1 O.2⟩
  invFun A :=
    let hA' := (isProperOpenLocalSubring_iff K S A.1).mp A.2
    let ha := Classical.choose_spec hA'.2.2
    ⟨orderOfOpenSubring A.1 (Classical.choose hA'.2.2) ha.2,
      isIrreducibleOrderWithConductorRadical_orderOfOpenSubring hS A.1 A.2
        (Classical.choose hA'.2.2) ha.1 ha.2⟩
  left_inv O := by
    refine Subtype.ext (NumberFieldOrder.toRingOfIntegers_injective ?_)
    have hopen := (isProperOpenLocalSubring_iff K S _).mp
      (isProperOpenLocalSubring_range_orderCompletionEmbedding O.1 O.2)
    have h1 := toRingOfIntegers_orderOfOpenSubring (orderCompletionEmbedding O.1 O.2).range
      (Classical.choose hopen.2.2) (Classical.choose_spec hopen.2.2).2
    rw [comap_range_orderCompletionEmbedding O.1 O.2] at h1
    exact Subalgebra.toSubring_injective h1
  right_inv A := by
    refine Subtype.ext ?_
    have hA' := (isProperOpenLocalSubring_iff K S A.1).mp A.2
    let aA := Classical.choose hA'.2.2
    have haA := Classical.choose_spec hA'.2.2
    let O := orderOfOpenSubring A.1 aA haA.2
    have hO := isIrreducibleOrderWithConductorRadical_orderOfOpenSubring hS A.1 A.2 aA haA.1 haA.2
    have hopen := (isProperOpenLocalSubring_iff K S _).mp
      (isProperOpenLocalSubring_range_orderCompletionEmbedding O hO)
    obtain ⟨aF, _, haF⟩ := hopen.2.2
    have hcomap : (orderCompletionEmbedding O hO).range.comap (diagToCompletionProd K S) =
        A.1.comap (diagToCompletionProd K S) := by
      rw [comap_range_orderCompletionEmbedding O hO,
        toRingOfIntegers_orderOfOpenSubring A.1 aA haA.2]
    exact eq_of_open_of_comap_eq haF haA.2 hcomap

/-- The forward map of `irreducibleOrderEquivProperOpenLocalSubring` sends `O` to the range of
`orderCompletionEmbedding O hO`. -/
@[simp] theorem irreducibleOrderEquivProperOpenLocalSubring_apply_coe (hS : S.Nonempty)
    (O : NumberFieldOrder K) (hO : IsIrreducibleOrderWithConductorRadical K S O) :
    (irreducibleOrderEquivProperOpenLocalSubring K S hS ⟨O, hO⟩).1 =
      (orderCompletionEmbedding O hO).range := by rfl

/-- Membership in the inverse order of a proper open local subring `A` is given by diagonal
contraction `diagToCompletionProd K S x ∈ A`. -/
theorem mem_toRingOfIntegers_irreducibleOrderEquivProperOpenLocalSubring_symm_iff
    (hS : S.Nonempty) (A : Subring (CompletionProd K S)) (hA : IsProperOpenLocalSubring K S A)
    (x : 𝓞 K) :
    x ∈ ((irreducibleOrderEquivProperOpenLocalSubring K S hS).symm ⟨A, hA⟩).1.toRingOfIntegers ↔
      diagToCompletionProd K S x ∈ A := by
  have hA' := (isProperOpenLocalSubring_iff K S A).mp hA
  change x ∈ (orderOfOpenSubring A (Classical.choose hA'.2.2)
      (Classical.choose_spec hA'.2.2).2).toRingOfIntegers.toSubring ↔ _
  rw [toRingOfIntegers_orderOfOpenSubring]
  rfl

/-- Canonical ring isomorphism between the `ρ`-adic completion of `O` and its image subring under
`irreducibleOrderEquivProperOpenLocalSubring`. -/
noncomputable def adicCompletionEquivLocalSubring (hS : S.Nonempty) (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrderWithConductorRadical K S O) :
    AdicCompletion (uniqueSingularPrime O hO.isIrreducible).asIdeal O.toSubalgebra ≃+*
      (irreducibleOrderEquivProperOpenLocalSubring K S hS ⟨O, hO⟩).1 :=
  RingEquiv.ofBijective (orderCompletionEmbedding O hO).rangeRestrict
    ⟨fun _ _ h ↦ orderCompletionEmbedding_injective O hO (congrArg Subtype.val h),
      (orderCompletionEmbedding O hO).rangeRestrict_surjective⟩

end Bijection

section WitnessAndErratum

private lemma cyclotomic4_finrank : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have halg : CyclotomicField.algebra 4 ℚ = DivisionRing.toRatAlgebra :=
    Algebra.algebra_ext _ _ fun q ↦ RingHom.congr_fun
      (Subsingleton.elim (CyclotomicField.algebra 4 ℚ).algebraMap
        DivisionRing.toRatAlgebra.algebraMap) q
  have hcyc : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    halg ▸ CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]
  decide

private lemma isIrreducibleOrder_cyclotomic4_order2 :
    IsIrreducibleOrder (intAddMulOrder (CyclotomicField 4 ℚ) 2) :=
  cyclotomic4_order_6_witness.2.2.1

/-- **Non-vacuity witness**: on `K = CyclotomicField 4 ℚ`, the irreducible order
`O = intAddMulOrder K 2` with prime fiber `S = uniqueSingularPrimeFiberFinset O hO` satisfies all
hypotheses of `irreducibleOrderEquivProperOpenLocalSubring`, with image a proper open local subring
contracting back to `O`. -/
theorem cyclotomic4_localCompletion_witness :
    let K := CyclotomicField 4 ℚ
    let O := intAddMulOrder K 2
    ∃ (hO : IsIrreducibleOrder O),
      let S := uniqueSingularPrimeFiberFinset O hO
      let hS : S.Nonempty := uniqueSingularPrimeFiberFinset_nonempty O hO
      ∃ (hO_rad : IsIrreducibleOrderWithConductorRadical K S O),
        let A := (irreducibleOrderEquivProperOpenLocalSubring K S hS ⟨O, hO_rad⟩).1
        S.Nonempty ∧
          IsIrreducibleOrderWithConductorRadical K S O ∧
          IsProperOpenLocalSubring K S A ∧
          A.comap (diagToCompletionProd K S) = O.toRingOfIntegers.toSubring ∧
          O.index = 2 := by
  intro K O
  have hO : IsIrreducibleOrder O := isIrreducibleOrder_cyclotomic4_order2
  let S := uniqueSingularPrimeFiberFinset O hO
  have hS : S.Nonempty := uniqueSingularPrimeFiberFinset_nonempty O hO
  have hO_rad : IsIrreducibleOrderWithConductorRadical K S O :=
    (isIrreducibleOrderWithConductorRadical_iff K S O).mpr ⟨hO, conductor_radical_eq_prod O hO⟩
  refine ⟨hO, hO_rad, hS, hO_rad,
    (irreducibleOrderEquivProperOpenLocalSubring K S hS ⟨O, hO_rad⟩).2,
    comap_range_orderCompletionEmbedding O hO_rad, ?_⟩
  change (intAddMulOrder (CyclotomicField 4 ℚ) 2).index = 2
  rw [index_intAddMulOrder, cyclotomic4_finrank]
  norm_num

private lemma exists_prime_above_two_cyclotomic4 :
    ∃ v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)),
      (2 : 𝓞 (CyclotomicField 4 ℚ)) ∈ v.asIdeal := by
  let K := CyclotomicField 4 ℚ
  let O := intAddMulOrder K 2
  have hO : IsIrreducibleOrder O := isIrreducibleOrder_cyclotomic4_order2
  obtain ⟨v, hv⟩ := uniqueSingularPrimeFiberFinset_nonempty O hO
  refine ⟨v, ?_⟩
  have hcond_le : O.conductor ≤ v.asIdeal :=
    (conductor_le_iff_mem_uniqueSingularPrimeFiberFinset O hO v).mpr hv
  have hcond_eq : O.conductor = Ideal.span {(2 : 𝓞 K)} :=
    conductor_intAddMulOrder cyclotomic4_finrank 2
  have h2_mem : (2 : 𝓞 K) ∈ O.conductor := by
    rw [hcond_eq]
    exact Ideal.subset_span rfl
  exact hcond_le h2_mem

private noncomputable def completionProdSingletonEquiv {K : Type*} [Field K]
    (v : HeightOneSpectrum (𝓞 K)) :
    CompletionProd K {v} ≃+* AdicCompletion v.asIdeal (𝓞 K) where
  toFun f := f ⟨v, Finset.mem_singleton_self v⟩
  invFun x w := by
    rw [Finset.mem_singleton.mp w.2]
    exact x
  left_inv f := by
    funext ⟨w, hw⟩
    have hweq : w = v := Finset.mem_singleton.mp hw
    subst hweq
    rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma diagToCompletionProd_singleton_injective {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Function.Injective (diagToCompletionProd K {v}) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hmem : ∀ n : ℕ, x ∈ v.asIdeal ^ n := by
    intro n
    have hv := congrArg (AdicCompletion.evalₐ v.asIdeal n)
      (congrFun hx ⟨v, Finset.mem_singleton_self v⟩)
    rw [diagToCompletionProd_apply, AdicCompletion.evalₐ_of, Pi.zero_apply, map_zero] at hv
    exact Ideal.Quotient.eq_zero_iff_mem.mp hv
  have hbot : x ∈ (⨅ n : ℕ, v.asIdeal ^ n) := Ideal.mem_iInf.mpr hmem
  have hinf : (⨅ n : ℕ, v.asIdeal ^ n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isDomain v.asIdeal v.isPrime.ne_top
  rw [hinf] at hbot
  exact Ideal.mem_bot.mp hbot

/-- **Erratum counterexample (necessity of properness)**: on `K = CyclotomicField 4 ℚ` with a
prime `v` above `2`, `A = ⊤` in `CompletionProd K {v}` is a local subring whose diagonal contraction
is `⊤` (the maximal order), which is not irreducible. -/
theorem erratum_localCompletion_top_not_irreducible :
    let K := CyclotomicField 4 ℚ
    ∃ v : HeightOneSpectrum (𝓞 K),
      (2 : 𝓞 K) ∈ v.asIdeal ∧
      let A : Subring (CompletionProd K {v}) := ⊤
      IsLocalRing A ∧
      A.comap (diagToCompletionProd K {v}) =
        (maximalNumberFieldOrder K).toRingOfIntegers.toSubring ∧
      A.comap (diagToCompletionProd K {v}) = ⊤ ∧
      ¬ IsIrreducibleOrder (maximalNumberFieldOrder K) := by
  intro K
  obtain ⟨v, hv2⟩ := exists_prime_above_two_cyclotomic4
  refine ⟨v, hv2, ?_, ?_, Subring.comap_top _, ?_⟩
  · have hloc_v : IsLocalRing (AdicCompletion v.asIdeal (𝓞 K)) :=
      isLocalRing_adicCompletion_of_isMaximal v.asIdeal
    have hloc_prod : IsLocalRing (CompletionProd K {v}) :=
      isLocalRing_of_ringEquiv (completionProdSingletonEquiv v).symm
    exact isLocalRing_of_ringEquiv (Subring.topEquiv (R := CompletionProd K {v})).symm
  · rw [Subring.comap_top]
    ext x
    simp only [Subring.mem_top, Subalgebra.mem_toSubring, NumberFieldOrder.mem_toRingOfIntegers,
      maximalNumberFieldOrder_toSubalgebra, true_iff]
    exact x.2
  · intro hirr
    have hcond_top : (maximalNumberFieldOrder K).conductor = ⊤ :=
      ((maximalNumberFieldOrder K).conductor_eq_top_iff).mpr rfl
    obtain ⟨ρ, hρ, _⟩ := isIrreducibleDomain_iff.mp ((isIrreducibleOrder_iff _).mp hirr)
    have hle : (maximalNumberFieldOrder K).conductorContraction ≤ ρ.asIdeal :=
      (mem_singularPrimes_order_iff _ ρ).mp hρ
    rw [conductorContraction_eq_comap_conductor, hcond_top, Ideal.comap_top] at hle
    exact ρ.isPrime.ne_top (top_le_iff.mp hle)

/-- **Erratum counterexample (necessity of openness)**: on `K = CyclotomicField 4 ℚ` with a prime
`v` above `2`, there exists a proper local subring `A < ⊤` of `CompletionProd K {v}` (the image of
`ℤ_(2)`) whose diagonal contraction is `⊥` (`ℤ`), which does not span `K` over `ℚ` and therefore
is not an order in `K`. -/
theorem erratum_localCompletion_nonOpen_not_order :
    let K := CyclotomicField 4 ℚ
    ∃ v : HeightOneSpectrum (𝓞 K),
      (2 : 𝓞 K) ∈ v.asIdeal ∧
      ∃ A : Subring (CompletionProd K {v}),
        IsLocalRing A ∧
        A < ⊤ ∧
        A.comap (diagToCompletionProd K {v}) = ⊥ ∧
        Submodule.span ℚ ((algebraMap (𝓞 K) K) ''
          (A.comap (diagToCompletionProd K {v}) : Set (𝓞 K))) ≠ ⊤ ∧
        ∀ O : NumberFieldOrder K,
          O.toRingOfIntegers.toSubring ≠ A.comap (diagToCompletionProd K {v}) := by
  intro K
  obtain ⟨v, hv2⟩ := exists_prime_above_two_cyclotomic4
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hp2_prime : p2.IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_two
  have hp2_max : p2.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Prime.irreducible Int.prime_two)
  have hloc_v : IsLocalRing (AdicCompletion v.asIdeal (𝓞 K)) :=
    isLocalRing_adicCompletion_of_isMaximal v.asIdeal
  have hloc_prod : IsLocalRing (CompletionProd K {v}) :=
    isLocalRing_of_ringEquiv (completionProdSingletonEquiv v).symm
  have hunit_of_not_p2 : ∀ s : p2.primeCompl,
      IsUnit (Int.castRingHom (CompletionProd K {v}) s.1) := by
    intro s
    have hnot_v : (s.1 : 𝓞 K) ∉ v.asIdeal := by
      intro hs_v
      have hle : p2 ≤ v.asIdeal.comap (Int.castRingHom (𝓞 K)) := by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
        simpa using hv2
      have hne_top : v.asIdeal.comap (Int.castRingHom (𝓞 K)) ≠ ⊤ :=
        (Ideal.comap_isPrime (Int.castRingHom (𝓞 K)) v.asIdeal).ne_top
      have heq : p2 = v.asIdeal.comap (Int.castRingHom (𝓞 K)) :=
        hp2_max.eq_of_le hne_top hle
      have hmem : s.1 ∈ p2 := (SetLike.ext_iff.mp heq s.1).mpr (Ideal.mem_comap.mpr hs_v)
      exact s.2 hmem
    have hnot_max : algebraMap (𝓞 K) (AdicCompletion v.asIdeal (𝓞 K)) (s.1 : 𝓞 K) ∉
        IsLocalRing.maximalIdeal (AdicCompletion v.asIdeal (𝓞 K)) := by
      have hmax_eq : IsLocalRing.maximalIdeal (AdicCompletion v.asIdeal (𝓞 K)) =
          v.asIdeal.map (algebraMap (𝓞 K) (AdicCompletion v.asIdeal (𝓞 K))) := by
        have hfg : v.asIdeal.FG := IsNoetherian.noetherian v.asIdeal
        have hmax := AdicCompletion.isMaximal_map_of_le v.asIdeal v.asIdeal le_rfl hfg
        exact (IsLocalRing.eq_maximalIdeal hmax).symm
      rw [hmax_eq]
      intro hmem
      have hmem1 : algebraMap (𝓞 K) (AdicCompletion v.asIdeal (𝓞 K)) (s.1 : 𝓞 K) ∈
          (v.asIdeal ^ 1).map (algebraMap (𝓞 K) (AdicCompletion v.asIdeal (𝓞 K))) := by
        simpa using hmem
      have hmem_v := (AdicCompletion.algebraMap_mem_map_pow_iff 1).mp hmem1
      exact hnot_v (by simpa using hmem_v)
    have hunit_v : IsUnit (algebraMap (𝓞 K) (AdicCompletion v.asIdeal (𝓞 K)) (s.1 : 𝓞 K)) :=
      (IsLocalRing.notMem_maximalIdeal).mp hnot_max
    have heq_img : completionProdSingletonEquiv v (Int.castRingHom (CompletionProd K {v}) s.1) =
        algebraMap (𝓞 K) (AdicCompletion v.asIdeal (𝓞 K)) (s.1 : 𝓞 K) := by
      simp [completionProdSingletonEquiv, map_intCast]
    have hu_symm := (completionProdSingletonEquiv v).symm.toRingHom.isUnit_map (heq_img ▸ hunit_v)
    simpa using hu_symm
  let φ : Localization.AtPrime p2 →+* CompletionProd K {v} :=
    IsLocalization.lift (M := p2.primeCompl) (g := Int.castRingHom (CompletionProd K {v}))
      hunit_of_not_p2
  let A : Subring (CompletionProd K {v}) := φ.range
  have hnt_v : Nontrivial (AdicCompletion v.asIdeal (𝓞 K)) := nontrivial_adicCompletion_prime v
  have hnt_prod : Nontrivial (CompletionProd K {v}) :=
    (completionProdSingletonEquiv v).symm.injective.nontrivial
  have hnt_A : Nontrivial A := by
    refine ⟨⟨0, A.zero_mem⟩, ⟨1, A.one_mem⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  have hloc_A : IsLocalRing A :=
    IsLocalRing.of_surjective' φ.rangeRestrict φ.rangeRestrict_surjective
  have hcomap_bot : A.comap (diagToCompletionProd K {v}) = ⊥ := by
    ext x
    simp only [Subring.mem_comap, Subring.mem_bot]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨⟨a, s⟩, hs_eq⟩ := IsLocalization.surj p2.primeCompl z
      have hmul : φ z * (s.1 : CompletionProd K {v}) = (a : CompletionProd K {v}) := by
        have hphi := congrArg φ hs_eq
        rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hphi
        simpa using hphi
      rw [hz] at hmul
      have hdiag : diagToCompletionProd K {v} (x * (s.1 : 𝓞 K)) =
          diagToCompletionProd K {v} (a : 𝓞 K) := by
        rw [map_mul, map_intCast, map_intCast]
        exact hmul
      have hOK_eq : x * (s.1 : 𝓞 K) = (a : 𝓞 K) :=
        diagToCompletionProd_singleton_injective v hdiag
      have hs0 : s.1 ≠ 0 := fun h0 ↦ s.2 (h0 ▸ p2.zero_mem)
      have hK_eq : (x : K) = algebraMap ℚ K ((a : ℚ) / (s.1 : ℚ)) := by
        have hK1 : (x : K) * (s.1 : K) = (a : K) := by
          simpa using congrArg (algebraMap (𝓞 K) K) hOK_eq
        have hsK : (s.1 : K) ≠ 0 := Int.cast_ne_zero.mpr hs0
        rw [map_div₀, map_intCast, map_intCast]
        exact (eq_div_iff hsK).mpr hK1
      have hint_rat : IsIntegral ℤ ((a : ℚ) / (s.1 : ℚ)) := by
        have hx_int : IsIntegral ℤ (x : K) := x.2
        rw [hK_eq] at hx_int
        exact isIntegral_algebraMap_iff.mp hx_int
      obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_rat
      refine ⟨c, ?_⟩
      apply Subtype.ext
      change ((c : 𝓞 K) : K) = (x : K)
      rw [hK_eq, ← hc]
      simp
    · rintro ⟨c, rfl⟩
      refine ⟨algebraMap ℤ (Localization.AtPrime p2) c, ?_⟩
      rw [IsLocalization.lift_eq]
      simp [map_intCast]
  have hspan_ne_top :
      Submodule.span ℚ ((algebraMap (𝓞 K) K) ''
        (A.comap (diagToCompletionProd K {v}) : Set (𝓞 K))) ≠ ⊤ := by
    rw [hcomap_bot]
    intro htop
    have hsub : Submodule.span ℚ ((algebraMap (𝓞 K) K) '' ((⊥ : Subring (𝓞 K)) : Set (𝓞 K))) ≤
        (1 : Submodule ℚ K) := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := Subring.mem_bot.mp hx
      refine ⟨(c : ℚ), ?_⟩
      simp
    have h1_top : (1 : Submodule ℚ K) = ⊤ := top_le_iff.mp (htop ▸ hsub)
    have hfr1 : Module.finrank ℚ (1 : Submodule ℚ K) = 1 := by
      rw [Submodule.one_eq_span]
      exact finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)
    have hfrK : Module.finrank ℚ (CyclotomicField 4 ℚ) = 1 := by
      rw [← finrank_top ℚ (CyclotomicField 4 ℚ), ← h1_top, hfr1]
    rw [cyclotomic4_finrank] at hfrK
    norm_num at hfrK
  have hA_lt_top : A < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ hspan_ne_top ?_
    rw [htop, Subring.comap_top]
    have himg : (algebraMap (𝓞 K) K) '' ((⊤ : Subring (𝓞 K)) : Set (𝓞 K)) =
        (integralClosure ℤ K : Set K) := by
      ext y
      simp only [Subring.coe_top, Set.mem_image, Set.mem_univ, true_and, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
    rw [himg]
    have hsp := (maximalNumberFieldOrder K).spans
    rwa [maximalNumberFieldOrder_toSubalgebra] at hsp
  have hno_order : ∀ O : NumberFieldOrder K,
      O.toRingOfIntegers.toSubring ≠ A.comap (diagToCompletionProd K {v}) := by
    intro O hOeq
    apply hspan_ne_top
    rw [← hOeq]
    have himg : (algebraMap (𝓞 K) K) '' (O.toRingOfIntegers.toSubring : Set (𝓞 K)) =
        (O.toSubalgebra : Set K) := by
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, Subalgebra.mem_toSubring,
        NumberFieldOrder.mem_toRingOfIntegers]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hx, fun hy ↦ ⟨⟨y, O.le_ringOfIntegers hy⟩, hy, rfl⟩⟩
    rw [himg]
    exact O.spans
  exact ⟨v, hv2, A, hloc_A, hA_lt_top, hcomap_bot, hspan_ne_top, hno_order⟩

end WitnessAndErratum

end Papers.arxiv_2606_10521
