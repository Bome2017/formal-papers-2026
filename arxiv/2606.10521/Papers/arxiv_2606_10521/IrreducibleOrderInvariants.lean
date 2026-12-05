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

public import Papers.arxiv_2606_10521.IrreducibleOrders
public import Papers.arxiv_2606_10521.OrderInvariants

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Irreducible Order Invariants and Conductor Factorization

Formalization of Section 4, Part 2a (lines 656–688 of
`Part1-FTO.tex`, `arXiv:2606.10521v1`) inside
`namespace Papers.arxiv_2606_10521`:

- **Invariants of irreducible orders** (`uniqueSingularPrime`, `orderPrimeCharNat`, `efOrder`,
  `inertiaDegOrder`, `ramificationIdxOrder`, `efOrder_eq_sum_primeFiberOK`).
- **Conductor factorization of irreducible orders**
  (`conductor_le_iff_mem_uniqueSingularPrimeFiberFinset`, `conductor_radical_eq_prod`,
  `exists_conductor_eq_prod_pow`, `order_eq_of_conductor_eq_of_map_mk_eq`).

All results are proved under standard Lean axioms.

## Source correspondence

- Definition `\label{ef-definition}` (lines 656–661): `uniqueSingularPrime`, `orderPrimeCharNat`,
  `efOrder`, `inertiaDegOrder`, `ramificationIdxOrder`.
- Conductor discussion (lines 676–688): `mem_primesOverNat_of_mem_uniqueSingularPrimeFiberFinset`,
  `conductor_le_iff_mem_uniqueSingularPrimeFiberFinset`, `conductor_radical_eq_prod`,
  `exists_conductor_eq_prod_pow`, `order_eq_of_conductor_eq_of_map_mk_eq`,
  `efOrder_eq_sum_primeFiberOK`.
-/

public section

namespace Papers.arxiv_2606_10521

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped NumberField nonZeroDivisors

section IrreducibleOrderInvariants

variable {K : Type*} [Field K] [NumberField K]

/-- Canonical ring homomorphism `O.toSubalgebra →+* 𝓞 K` obtained from `O.le_ringOfIntegers`. -/
def orderToRingOfIntegersHom (O : NumberFieldOrder K) : O.toSubalgebra →+* 𝓞 K where
  toFun x := ⟨x.1, O.le_ringOfIntegers x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional characterization of `orderToRingOfIntegersHom`. -/
lemma orderToRingOfIntegersHom_def (O : NumberFieldOrder K) :
    orderToRingOfIntegersHom O =
      { toFun := fun x ↦ ⟨x.1, O.le_ringOfIntegers x.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl } := by rfl

@[simp, grind =] lemma coe_orderToRingOfIntegersHom_apply (O : NumberFieldOrder K)
    (x : O.toSubalgebra) : ((orderToRingOfIntegersHom O x : 𝓞 K) : K) = x.1 := by rfl

/-- `orderToRingOfIntegersHom O` is injective. -/
theorem orderToRingOfIntegersHom_injective (O : NumberFieldOrder K) :
    Function.Injective (orderToRingOfIntegersHom O) := fun x y h ↦
  Subtype.ext (by simpa using congrArg (fun z : 𝓞 K ↦ (z : K)) h)

private def orderSubalgebraEquivSubring (O : NumberFieldOrder K) :
    O.toSubalgebra ≃+* O.toSubalgebra.toSubring where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Transfer a height-one prime of `O.toSubalgebra` to `O.toSubalgebra.toSubring`. -/
def orderPrimeToSubring (O : NumberFieldOrder K) (ρ : HeightOneSpectrum O.toSubalgebra) :
    HeightOneSpectrum O.toSubalgebra.toSubring where
  asIdeal := ρ.asIdeal.comap (orderSubalgebraEquivSubring O).symm.toRingHom
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := fun hbot ↦ ρ.ne_bot <| le_bot_iff.mp fun x hx ↦
    (orderSubalgebraEquivSubring O).injective <| by
      simpa using Ideal.mem_bot.mp
        (hbot ▸ (hx : orderSubalgebraEquivSubring O x ∈
          ρ.asIdeal.comap (orderSubalgebraEquivSubring O).symm.toRingHom))

@[simp, grind =] lemma mem_orderPrimeToSubring_asIdeal_iff (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) (x : O.toSubalgebra.toSubring) :
    x ∈ (orderPrimeToSubring O ρ).asIdeal ↔ (⟨x.1, x.2⟩ : O.toSubalgebra) ∈ ρ.asIdeal := by rfl

/-- The unique singular prime ideal of an irreducible order `O`. -/
noncomputable def uniqueSingularPrime (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    HeightOneSpectrum O.toSubalgebra :=
  Classical.choose (isIrreducibleDomain_iff.mp ((isIrreducibleOrder_iff O).mp hO)).exists

/-- Definitional characterization of `uniqueSingularPrime`. -/
lemma uniqueSingularPrime_def (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    uniqueSingularPrime O hO =
      Classical.choose (isIrreducibleDomain_iff.mp ((isIrreducibleOrder_iff O).mp hO)).exists := by
  rfl

/-- `uniqueSingularPrime O hO` lies in `singularPrimes O.toSubalgebra`. -/
theorem uniqueSingularPrime_mem_singularPrimes (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrder O) :
    uniqueSingularPrime O hO ∈ singularPrimes O.toSubalgebra :=
  Classical.choose_spec (isIrreducibleDomain_iff.mp ((isIrreducibleOrder_iff O).mp hO)).exists

/-- Any singular prime of an irreducible order `O` equals `uniqueSingularPrime O hO`. -/
theorem eq_uniqueSingularPrime_of_mem_singularPrimes (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrder O) {ρ : HeightOneSpectrum O.toSubalgebra}
    (hρ : ρ ∈ singularPrimes O.toSubalgebra) :
    ρ = uniqueSingularPrime O hO :=
  (isIrreducibleDomain_iff.mp ((isIrreducibleOrder_iff O).mp hO)).unique hρ
    (uniqueSingularPrime_mem_singularPrimes O hO)

/-- The finite set of height-one primes of `𝓞 K` lying over `uniqueSingularPrime O hO`. -/
noncomputable def uniqueSingularPrimeFiberFinset (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrder O) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (let _ := isFractionRing_toSubring O
   primeFiberOK_finite O.toSubalgebra.toSubring
     (orderPrimeToSubring O (uniqueSingularPrime O hO))).toFinset

/-- Definitional characterization of `uniqueSingularPrimeFiberFinset`. -/
lemma uniqueSingularPrimeFiberFinset_def (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    uniqueSingularPrimeFiberFinset O hO =
      (let _ := isFractionRing_toSubring O
       primeFiberOK_finite O.toSubalgebra.toSubring
         (orderPrimeToSubring O (uniqueSingularPrime O hO))).toFinset := by rfl

@[simp, grind =] lemma mem_uniqueSingularPrimeFiberFinset_iff (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrder O) {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ uniqueSingularPrimeFiberFinset O hO ↔
      v ∈ primeFiberOK O.toSubalgebra.toSubring
        (orderPrimeToSubring O (uniqueSingularPrime O hO)) :=
  Set.Finite.mem_toFinset _

/-- `uniqueSingularPrimeFiberFinset O hO` is nonempty. -/
theorem uniqueSingularPrimeFiberFinset_nonempty (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrder O) :
    (uniqueSingularPrimeFiberFinset O hO).Nonempty := by
  let _ := isFractionRing_toSubring O
  obtain ⟨v, hv⟩ := primeFiberOK_nonempty O.toSubalgebra.toSubring
    (orderPrimeToSubring O (uniqueSingularPrime O hO))
  exact ⟨v, (mem_uniqueSingularPrimeFiberFinset_iff O hO).mpr hv⟩

/-- The rational prime `p` lying under the unique singular prime of an irreducible order `O`. -/
noncomputable def orderPrimeCharNat (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) : ℕ :=
  primeCharNat O.toSubalgebra.toSubring (orderPrimeToSubring O (uniqueSingularPrime O hO))

/-- Definitional characterization of `orderPrimeCharNat`. -/
lemma orderPrimeCharNat_def (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    orderPrimeCharNat O hO =
      primeCharNat O.toSubalgebra.toSubring
        (orderPrimeToSubring O (uniqueSingularPrime O hO)) := by rfl

/-- `orderPrimeCharNat O hO` is prime. -/
theorem prime_orderPrimeCharNat (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    (orderPrimeCharNat O hO).Prime :=
  prime_primeCharNat O.toSubalgebra.toSubring (orderPrimeToSubring O (uniqueSingularPrime O hO))

/-- The invariant `ef(O) := ef(ρ)` for an irreducible order `O` with unique singular prime `ρ`. -/
noncomputable def efOrder (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) : ℕ :=
  let _ := isFractionRing_toSubring O
  efPrime O.toSubalgebra.toSubring (orderPrimeToSubring O (uniqueSingularPrime O hO))

/-- Definitional characterization of `efOrder`. -/
lemma efOrder_def (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    efOrder O hO =
      let _ := isFractionRing_toSubring O
      efPrime O.toSubalgebra.toSubring (orderPrimeToSubring O (uniqueSingularPrime O hO)) := by rfl

/-- The inertia degree `f(O) := f(ρ)` of an irreducible order `O`. -/
noncomputable def inertiaDegOrder (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) : ℕ :=
  inertiaDegPrime O.toSubalgebra.toSubring (orderPrimeToSubring O (uniqueSingularPrime O hO))

/-- Definitional characterization of `inertiaDegOrder`. -/
lemma inertiaDegOrder_def (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    inertiaDegOrder O hO =
      inertiaDegPrime O.toSubalgebra.toSubring
        (orderPrimeToSubring O (uniqueSingularPrime O hO)) := by rfl

/-- The ramification index `e(O) := e(ρ) = ef(ρ) / f(ρ)` of an irreducible order `O`. -/
noncomputable def ramificationIdxOrder (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) : ℕ :=
  let _ := isFractionRing_toSubring O
  ramificationIdxPrime O.toSubalgebra.toSubring (orderPrimeToSubring O (uniqueSingularPrime O hO))

/-- Definitional characterization of `ramificationIdxOrder`. -/
lemma ramificationIdxOrder_def (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    ramificationIdxOrder O hO =
      let _ := isFractionRing_toSubring O
      ramificationIdxPrime O.toSubalgebra.toSubring
        (orderPrimeToSubring O (uniqueSingularPrime O hO)) := by rfl

/-- Exact factorization `e(O) * f(O) = ef(O)`. -/
theorem ramificationIdxOrder_mul_inertiaDegOrder (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrder O) :
    ramificationIdxOrder O hO * inertiaDegOrder O hO = efOrder O hO := by
  let _ := isFractionRing_toSubring O
  exact ramificationIdxPrime_mul_inertiaDegPrime O.toSubalgebra.toSubring
    (orderPrimeToSubring O (uniqueSingularPrime O hO))

/-- `ef(O) > 0` for every irreducible order `O`. -/
theorem efOrder_pos (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    0 < efOrder O hO := by
  let _ := isFractionRing_toSubring O
  exact efPrime_pos O.toSubalgebra.toSubring (orderPrimeToSubring O (uniqueSingularPrime O hO))

/-- `f(O) > 0` for every irreducible order `O`. -/
theorem inertiaDegOrder_pos (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    0 < inertiaDegOrder O hO :=
  inertiaDegPrime_pos O.toSubalgebra.toSubring (orderPrimeToSubring O (uniqueSingularPrime O hO))

/-- `e(O) > 0` for every irreducible order `O`. -/
theorem ramificationIdxOrder_pos (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    0 < ramificationIdxOrder O hO := by
  let _ := isFractionRing_toSubring O
  exact ramificationIdxPrime_pos O.toSubalgebra.toSubring
    (orderPrimeToSubring O (uniqueSingularPrime O hO))

/-- Sum formula `ef(O) = ∑ v ∈ S_O, e_v * f_v` over the prime fiber `S_O` above the unique
singular prime of `O`. -/
theorem efOrder_eq_sum_primeFiberOK (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    efOrder O hO =
      ∑ v ∈ uniqueSingularPrimeFiberFinset O hO,
        ramificationIdxNat K (orderPrimeCharNat O hO) v *
          inertiaDegNat K (orderPrimeCharNat O hO) v := by
  let _ := isFractionRing_toSubring O
  rw [efOrder_def, efPrime_def]
  rfl

end IrreducibleOrderInvariants

section ConductorFactorization

variable {K : Type*} [Field K] [NumberField K]

/-- Every `𝓞 K`-prime in `uniqueSingularPrimeFiberFinset O hO` lies over
`orderPrimeCharNat O hO`. -/
theorem mem_primesOverNat_of_mem_uniqueSingularPrimeFiberFinset (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrder O) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ uniqueSingularPrimeFiberFinset O hO) :
    v ∈ primesOverNat K (orderPrimeCharNat O hO) :=
  mem_primesOverNat_of_mem_primeFiberOK ((mem_uniqueSingularPrimeFiberFinset_iff O hO).mp hv)

/-- `O.conductorContraction` is the contraction of `O.conductor` along
`orderToRingOfIntegersHom O`. -/
theorem conductorContraction_eq_comap_conductor (O : NumberFieldOrder K) :
    O.conductorContraction = O.conductor.comap (orderToRingOfIntegersHom O) := by
  ext x
  simp only [Ideal.mem_comap, NumberFieldOrder.mem_conductorContraction_iff,
    NumberFieldOrder.mem_conductor_iff, coe_orderToRingOfIntegersHom_apply]

/-- The contraction of any height-one prime of `𝓞 K` to an order `O` is nonzero. -/
theorem comap_prime_ne_bot_of_order (O : NumberFieldOrder K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.comap (orderToRingOfIntegersHom O) ≠ ⊥ := by
  intro hbot
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let φ : ℤ →+* 𝓞 K ⧸ v.asIdeal := (Ideal.Quotient.mk v.asIdeal).comp (algebraMap ℤ (𝓞 K))
  have hker : RingHom.ker φ = ⊥ := by
    ext z
    simp only [φ, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
    constructor
    · intro hz
      have hmem : (z : O.toSubalgebra) ∈ v.asIdeal.comap (orderToRingOfIntegersHom O) := by
        rw [Ideal.mem_comap]
        simpa [orderToRingOfIntegersHom_def] using hz
      rw [hbot, Ideal.mem_bot] at hmem
      exact Int.cast_eq_zero.mp (congrArg Subtype.val hmem)
    · intro hz; simp [hz]
  have _ : Finite ℤ := Finite.of_injective φ ((RingHom.injective_iff_ker_eq_bot φ).mpr hker)
  exact not_finite ℤ

/-- If `v ∈ primeFiberOK O ρ`, then `v.asIdeal` contracts to `ρ.asIdeal` in `O`. -/
theorem comap_asIdeal_eq_of_mem_primeFiberOK (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ primeFiberOK O.toSubalgebra.toSubring (orderPrimeToSubring O ρ)) :
    v.asIdeal.comap (orderToRingOfIntegersHom O) = ρ.asIdeal := by
  let _ := isFractionRing_toSubring O
  have hle_loc : localSubringAt O.toSubalgebra.toSubring K (orderPrimeToSubring O ρ) ≤
      localSubringAt (𝓞 K) K v :=
    (mem_primeFiberOK_iff_localSubringAt_le O.toSubalgebra.toSubring
      (orderPrimeToSubring O ρ) v).mp hv
  have hsub : v.asIdeal.comap (orderToRingOfIntegersHom O) ≤ ρ.asIdeal := by
    intro r hr
    by_contra hr_not
    have hr0 : r ≠ 0 := fun h0 ↦ hr_not (h0 ▸ ρ.asIdeal.zero_mem)
    have hinv_R : (r.1 : K)⁻¹ ∈
        localSubringAt O.toSubalgebra.toSubring K (orderPrimeToSubring O ρ) := by
      refine mem_localSubringAt_iff.mpr ⟨1, ⟨r.1, r.2⟩, hr_not, ?_⟩
      simp only [map_one, one_mul]; rfl
    have hinv_v : (r.1 : K)⁻¹ ∈ localSubringAt (𝓞 K) K v := hle_loc hinv_R
    have hnot_v := inv_notMem_localSubringAt_of_mem (R := 𝓞 K) (K := K) (ρ := v)
      (r := orderToRingOfIntegersHom O r)
      (fun h0 ↦ hr0 (orderToRingOfIntegersHom_injective O (by simpa using h0))) hr
    exact hnot_v hinv_v
  have hne : v.asIdeal.comap (orderToRingOfIntegersHom O) ≠ ⊥ := comap_prime_ne_bot_of_order O v
  have _ : (v.asIdeal.comap (orderToRingOfIntegersHom O)).IsPrime := Ideal.comap_isPrime _ _
  have hmax : (v.asIdeal.comap (orderToRingOfIntegersHom O)).IsMaximal :=
    O.isMaximal_of_isPrime_ne_bot hne
  exact hmax.eq_of_le ρ.isPrime.ne_top hsub

/-- For an irreducible order `O`, a height-one prime `v` of `𝓞 K` divides `O.conductor` iff
`v ∈ uniqueSingularPrimeFiberFinset O hO`. -/
theorem conductor_le_iff_mem_uniqueSingularPrimeFiberFinset (O : NumberFieldOrder K)
    (hO : IsIrreducibleOrder O) (v : HeightOneSpectrum (𝓞 K)) :
    O.conductor ≤ v.asIdeal ↔ v ∈ uniqueSingularPrimeFiberFinset O hO := by
  let _ := isFractionRing_toSubring O
  rw [mem_uniqueSingularPrimeFiberFinset_iff]
  constructor
  · intro hle
    let ρ' : HeightOneSpectrum O.toSubalgebra :=
      ⟨v.asIdeal.comap (orderToRingOfIntegersHom O), Ideal.comap_isPrime _ _,
        comap_prime_ne_bot_of_order O v⟩
    have hρ'_sing : ρ' ∈ singularPrimes O.toSubalgebra := by
      rw [mem_singularPrimes_order_iff, conductorContraction_eq_comap_conductor]
      exact Ideal.comap_mono hle
    have hρ'_eq : ρ' = uniqueSingularPrime O hO :=
      eq_uniqueSingularPrime_of_mem_singularPrimes O hO hρ'_sing
    rw [mem_primeFiberOK_iff_localSubringAt_le]
    rintro x ⟨a, s, hs, rfl⟩
    have hs_v : orderToRingOfIntegersHom O ⟨s.1, s.2⟩ ∉ v.asIdeal := by
      intro hsv
      have hs_ρ' : (⟨s.1, s.2⟩ : O.toSubalgebra) ∈ ρ'.asIdeal := hsv
      rw [hρ'_eq] at hs_ρ'
      exact hs hs_ρ'
    exact mem_localSubringAt_iff.mpr
      ⟨orderToRingOfIntegersHom O ⟨a.1, a.2⟩, orderToRingOfIntegersHom O ⟨s.1, s.2⟩, hs_v, rfl⟩
  · intro hv x hx
    have hxO : (x : K) ∈ O.toSubalgebra := O.conductor_le_order hx
    have hx_cc : (⟨(x : K), hxO⟩ : O.toSubalgebra) ∈ O.conductorContraction := by
      rw [conductorContraction_eq_comap_conductor, Ideal.mem_comap]
      exact hx
    have hx_ρ : (⟨(x : K), hxO⟩ : O.toSubalgebra) ∈ (uniqueSingularPrime O hO).asIdeal :=
      (mem_singularPrimes_order_iff O _).mp (uniqueSingularPrime_mem_singularPrimes O hO) hx_cc
    rw [← comap_asIdeal_eq_of_mem_primeFiberOK O (uniqueSingularPrime O hO) hv,
      Ideal.mem_comap] at hx_ρ
    exact hx_ρ

/-- Distinct height-one primes of `𝓞 K` are pairwise coprime ideals. -/
theorem pairwise_isCoprime_asIdeal (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (S : Set (HeightOneSpectrum (𝓞 K))).Pairwise fun v w ↦ IsCoprime v.asIdeal w.asIdeal := by
  intro v _ w _ hne
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra htop
  have hv_eq : v.asIdeal = v.asIdeal ⊔ w.asIdeal := v.isMaximal.eq_of_le htop le_sup_left
  have hw_le : w.asIdeal ≤ v.asIdeal := hv_eq ▸ le_sup_right
  exact hne (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hw_le).symm)

/-- A finite product of prime powers in `𝓞 K` equals their infimum. -/
theorem prod_pow_eq_iInf_pow (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : HeightOneSpectrum (𝓞 K) → ℕ) :
    (∏ v ∈ S, v.asIdeal ^ a v) = ⨅ v ∈ S, v.asIdeal ^ a v := by
  classical
  refine Ideal.prod_eq_iInf_of_pairwise_isCoprime fun v hv w hw hne ↦ ?_
  exact (pairwise_isCoprime_asIdeal S hv hw hne).pow

/-- A prime `w` contains `∏ v ∈ S, v.asIdeal ^ a v` (with `a v ≥ 1`) iff `w ∈ S`. -/
theorem prod_pow_le_prime_iff (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : HeightOneSpectrum (𝓞 K) → ℕ) (ha : ∀ v ∈ S, 1 ≤ a v)
    (w : HeightOneSpectrum (𝓞 K)) :
    (∏ v ∈ S, v.asIdeal ^ a v) ≤ w.asIdeal ↔ w ∈ S := by
  constructor
  · intro hle
    rw [Ideal.IsPrime.prod_le w.isPrime] at hle
    obtain ⟨v, hvS, hvle⟩ := hle
    have hv_le : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le hvle
    have heq : v = w := HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hv_le)
    exact heq ▸ hvS
  · intro hwS
    rw [prod_pow_eq_iInf_pow]
    exact (iInf₂_le w hwS).trans (Ideal.pow_le_self (by have h := ha w hwS; omega))

/-- If `I ≠ ⊥` is contained in exactly the height-one primes in `S`, then
`I.radical = ∏ v ∈ S, v.asIdeal`. -/
theorem radical_eq_prod_of_le_iff {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), I ≤ v.asIdeal ↔ v ∈ S) :
    I.radical = ∏ v ∈ S, v.asIdeal := by
  have hprod_inf : (∏ v ∈ S, v.asIdeal) = ⨅ v ∈ S, v.asIdeal := by
    simpa using prod_pow_eq_iInf_pow S (fun _ ↦ 1)
  rw [hprod_inf, Ideal.radical_eq_sInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun v hv ↦ sInf_le ⟨(hS v).mpr hv, v.isPrime⟩
  · refine le_sInf fun P ⟨hIP, hPp⟩ ↦ ?_
    have hPne : P ≠ ⊥ := fun h0 ↦ hI (le_bot_iff.mp (h0 ▸ hIP))
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, hPp, hPne⟩
    exact iInf₂_le v ((hS v).mp hIP)

/-- The radical of the conductor of an irreducible order `O` equals the product of the primes
in `uniqueSingularPrimeFiberFinset O hO`. -/
theorem conductor_radical_eq_prod (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    O.conductor.radical = ∏ v ∈ uniqueSingularPrimeFiberFinset O hO, v.asIdeal :=
  radical_eq_prod_of_le_iff O.conductor_ne_bot (uniqueSingularPrimeFiberFinset O hO)
    (conductor_le_iff_mem_uniqueSingularPrimeFiberFinset O hO)

/-- Explicit prime-power factorization of `O.conductor` for an irreducible order `O`. -/
theorem exists_conductor_eq_prod_pow (O : NumberFieldOrder K) (hO : IsIrreducibleOrder O) :
    ∃ a : HeightOneSpectrum (𝓞 K) → ℕ,
      (∀ v ∈ uniqueSingularPrimeFiberFinset O hO, 1 ≤ a v) ∧
      O.conductor = ∏ v ∈ uniqueSingularPrimeFiberFinset O hO, v.asIdeal ^ a v := by
  classical
  let a : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v ↦ (UniqueFactorizationMonoid.normalizedFactors O.conductor).count v.asIdeal
  have hne : O.conductor ≠ ⊥ := O.conductor_ne_bot
  have hmem_iff (v : HeightOneSpectrum (𝓞 K)) :
      v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors O.conductor ↔
        v ∈ uniqueSingularPrimeFiberFinset O hO := by
    rw [← conductor_le_iff_mem_uniqueSingularPrimeFiberFinset O hO, ← Ideal.dvd_iff_le]
    exact (Ideal.mem_normalizedFactors_iff hne).trans
      ⟨fun ⟨_, hdvd⟩ ↦ Ideal.dvd_iff_le.mpr hdvd,
        fun hdvd ↦ ⟨v.isPrime, Ideal.dvd_iff_le.mp hdvd⟩⟩
  refine ⟨a, fun v hv ↦ ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr ((hmem_iff v).mpr hv))
  · have hprod := Ideal.prod_normalizedFactors_eq_self hne
    rw [← hprod, Finset.prod_multiset_count (UniqueFactorizationMonoid.normalizedFactors
      O.conductor)]
    symm
    refine Finset.prod_bij (fun v _ ↦ v.asIdeal)
      (fun v hv ↦ Multiset.mem_toFinset.mpr ((hmem_iff v).mpr hv))
      (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)
      (fun P hP ↦ ?_) (fun _ _ ↦ rfl)
    have hPmem := Multiset.mem_toFinset.mp hP
    have hPprime : P.IsPrime := (Ideal.mem_normalizedFactors_iff hne).mp hPmem |>.1
    have hPne : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hPmem
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, hPprime, hPne⟩
    exact ⟨v, (hmem_iff v).mp hPmem, rfl⟩

/-- An order `O` is completely determined by its conductor `O.conductor` and its image in
`𝓞 K ⧸ O.conductor`. -/
theorem order_eq_of_conductor_eq_of_map_mk_eq {O₁ O₂ : NumberFieldOrder K}
    (hcond : O₁.conductor = O₂.conductor)
    (hmap : O₁.toRingOfIntegers.toSubring.map (Ideal.Quotient.mk O₁.conductor) =
      O₂.toRingOfIntegers.toSubring.map (Ideal.Quotient.mk O₁.conductor)) :
    O₁ = O₂ := by
  refine NumberFieldOrder.toRingOfIntegers_injective ?_
  ext x
  have hiff (O : NumberFieldOrder K) (hc : O.conductor = O₁.conductor) :
      x ∈ O.toRingOfIntegers ↔
        Ideal.Quotient.mk O₁.conductor x ∈
          O.toRingOfIntegers.toSubring.map (Ideal.Quotient.mk O₁.conductor) := by
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact O.mem_toRingOfIntegers_of_mk_eq hy (hc ▸ hyx.symm)
  rw [hiff O₁ rfl, hiff O₂ hcond.symm, hmap]

end ConductorFactorization

end Papers.arxiv_2606_10521
