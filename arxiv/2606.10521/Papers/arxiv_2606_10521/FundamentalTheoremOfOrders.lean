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
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder

import PaperLib.NumberTheory.QuadraticOrder.SingularPrime.Structure
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor

/-!
# Separation Lemma 2, Euclid Property, and the Fundamental Theorem of Orders

Formalization of Section 3, Part 2b (lines 581–633 of
`Part1-FTO.tex`, `arXiv:2606.10521v1`) inside
`namespace Papers.arxiv_2606_10521`: Separation Lemma 2 (`orderInf`, `conductor_orderInf`,
`conductor_eq_mul_of_isCoprime`, `singularPrimesEquivSum`), Euclid property
(`le_or_le_of_isIrreducibleOrder_of_inf_le`, `le_of_isIrreducibleOrder_of_iInf_le`), and the
Fundamental Theorem of Orders (`fundamental_theorem_of_orders`, `cyclotomic4_order_6_witness`).

Source correspondence: `\label{SEPARATION LEMMA 2}` lines 581–614 (`orderInf`,
`singularPrimesEquivSum`, `localSubringAt_comapSingularPrimeLeft`,
`localSubringAt_comapSingularPrimeRight`); `\label{irreducibleprime}` 615–622
(`le_or_le_of_isIrreducibleOrder_of_inf_le`); `\label{FTO}` 623–633
(`fundamental_theorem_of_orders`). Source discrepancies: none for lines 581–633.
-/

public section

namespace Papers.arxiv_2606_10521

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped NumberField nonZeroDivisors Pointwise

private lemma false_of_add_eq_one_mem_ideal {K : Type*} [Field K] {A : Subalgebra ℤ K}
    {P : Ideal A} (hP : P.IsPrime) {r₁ r₂ : 𝓞 K} (hr12 : r₁ + r₂ = 1)
    {h₁ : (r₁ : K) ∈ A} {h₂ : (r₂ : K) ∈ A}
    (hm₁ : (⟨(r₁ : K), h₁⟩ : A) ∈ P) (hm₂ : (⟨(r₂ : K), h₂⟩ : A) ∈ P) : False :=
  hP.ne_top ((Ideal.eq_top_iff_one _).mpr <| by
    convert P.add_mem hm₁ hm₂ using 1
    exact Subtype.ext (congrArg (Subtype.val : 𝓞 K → K) hr12.symm))

private def iotaOK {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) : O.toSubalgebra →+* 𝓞 K where
  toFun x := ⟨x.1, O.le_ringOfIntegers x.2⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

section SeparationLemma2

variable {K : Type*} [Field K] [NumberField K]

/-- Intersection `O₁ ∩ O₂` of two orders in a number field `K`. -/
def orderInf (O₁ O₂ : NumberFieldOrder K) : NumberFieldOrder K where
  toSubalgebra := O₁.toSubalgebra ⊓ O₂.toSubalgebra
  finite :=
    have _ := O₁.finite
    have hle : O₁.toSubalgebra ⊓ O₂.toSubalgebra ≤ O₁.toSubalgebra := inf_le_left
    Module.Finite.of_injective
      (Subalgebra.inclusion hle).toLinearMap (Subalgebra.inclusion_injective hle)
  spans := by
    refine eq_top_iff.mpr fun _ _ ↦ Submodule.span_induction
      (p := fun x _ ↦ x ∈ Submodule.span ℚ
        ((O₁.toSubalgebra ⊓ O₂.toSubalgebra : Subalgebra ℤ K) : Set K))
      (fun x hx ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun q _ _ ha ↦ Submodule.smul_mem _ q ha) (O₁.spans ▸ Submodule.mem_top)
    rw [show x = (O₂.index : ℚ)⁻¹ • (((O₂.index : ℕ) : K) * x) by
      rw [Algebra.smul_def, map_inv₀, eq_ratCast, Rat.cast_natCast, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr O₂.index_ne_zero), one_mul]]
    exact Submodule.smul_mem _ _ <| Submodule.subset_span
      ⟨O₁.toSubalgebra.mul_mem (O₁.toSubalgebra.natCast_mem _) hx, O₂.conductor_le_order
        (O₂.conductor.mul_mem_right ⟨x, O₁.le_ringOfIntegers hx⟩ O₂.natCast_index_mem_conductor)⟩

/-- Definitional characterization of `(orderInf O₁ O₂).toSubalgebra`. -/
lemma orderInf_toSubalgebra (O₁ O₂ : NumberFieldOrder K) :
    (orderInf O₁ O₂).toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra := Eq.refl _

@[simp, grind =] lemma mem_orderInf_iff {O₁ O₂ : NumberFieldOrder K} {x : K} :
    x ∈ (orderInf O₁ O₂).toSubalgebra ↔ x ∈ O₁.toSubalgebra ∧ x ∈ O₂.toSubalgebra := Iff.rfl

@[simp] theorem orderInf_toRingOfIntegers (O₁ O₂ : NumberFieldOrder K) :
    (orderInf O₁ O₂).toRingOfIntegers = O₁.toRingOfIntegers ⊓ O₂.toRingOfIntegers := by
  ext x; simp [Algebra.mem_inf, mem_toRingOfIntegers]

/-- Commutativity of `orderInf`. -/
theorem orderInf_comm (O₁ O₂ : NumberFieldOrder K) : orderInf O₁ O₂ = orderInf O₂ O₁ :=
  NumberFieldOrder.ext (inf_comm _ _)

/-- Conductor of `orderInf O₁ O₂` equals `O₁.conductor ⊓ O₂.conductor`. -/
theorem conductor_orderInf (O₁ O₂ : NumberFieldOrder K) :
    (orderInf O₁ O₂).conductor = O₁.conductor ⊓ O₂.conductor := by
  ext x; simp only [NumberFieldOrder.mem_conductor_iff, Ideal.mem_inf, mem_orderInf_iff]
  exact ⟨fun h ↦ ⟨fun y ↦ (h y).1, fun y ↦ (h y).2⟩, fun ⟨h₁, h₂⟩ y ↦ ⟨h₁ y, h₂ y⟩⟩

/-- Conductor of an intersection `O = O₁ ⊓ O₂` equals `O₁.conductor ⊓ O₂.conductor`. -/
theorem conductor_eq_inf {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra) :
    O.conductor = O₁.conductor ⊓ O₂.conductor := by
  rw [show O = orderInf O₁ O₂ from NumberFieldOrder.ext hO, conductor_orderInf]

/-- **Separation Lemma 2 (conductor product)**: if `O = O₁ ⊓ O₂` and `O₁.conductor`,
`O₂.conductor` are coprime, then `O.conductor = O₁.conductor * O₂.conductor`. -/
theorem conductor_eq_mul_of_isCoprime {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (hcop : IsCoprime O₁.conductor O₂.conductor) :
    O.conductor = O₁.conductor * O₂.conductor := by
  rw [conductor_eq_inf hO, Ideal.mul_eq_inf_of_isCoprime hcop]

private lemma mem_singularPrime_of_mem_conductor {O : NumberFieldOrder K}
    {ρ : HeightOneSpectrum O.toSubalgebra} (hρ : ρ ∈ singularPrimes O.toSubalgebra)
    {r : 𝓞 K} (hr : r ∈ O.conductor) :
    (⟨(r : K), O.conductor_le_order hr⟩ : O.toSubalgebra) ∈ ρ.asIdeal :=
  (mem_singularPrimes_order_iff O ρ).mp hρ
    (O.mem_conductorContraction_iff.mpr ((O.mem_conductor_iff _).mp hr))

private def comapSingularPrime {O O₁ : NumberFieldOrder K}
    (hle : O.toSubalgebra ≤ O₁.toSubalgebra) (ρ : singularPrimes O₁.toSubalgebra) :
    singularPrimes O.toSubalgebra :=
  let ι := Subalgebra.inclusion hle
  have hcond : O.conductorContraction ≤ ρ.1.asIdeal.comap ι.toRingHom := fun x hx ↦
    mem_singularPrime_of_mem_conductor ρ.2 (conductor_mono hle
      ((O.mem_conductor_iff (⟨(x : K), O.le_ringOfIntegers x.2⟩ : 𝓞 K)).mpr
        fun y ↦ (O.mem_conductorContraction_iff).mp hx y))
  ⟨⟨ρ.1.asIdeal.comap ι.toRingHom, Ideal.comap_isPrime ι.toRingHom _, fun h0 ↦
      O.conductorContraction_ne_bot (le_bot_iff.mp (h0 ▸ hcond))⟩,
    (mem_singularPrimes_order_iff O _).mpr hcond⟩

/-- Contraction map `S(O₁) → S(O)` (`ρ ↦ ρ ∩ O`) for `O = O₁ ⊓ O₂`. -/
def comapSingularPrimeLeft {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra) :
    singularPrimes O₁.toSubalgebra → singularPrimes O.toSubalgebra :=
  comapSingularPrime (hO ▸ inf_le_left)

/-- Contraction map `S(O₂) → S(O)` (`ρ ↦ ρ ∩ O`) for `O = O₁ ⊓ O₂`. -/
def comapSingularPrimeRight {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra) :
    singularPrimes O₂.toSubalgebra → singularPrimes O.toSubalgebra :=
  comapSingularPrime (hO ▸ inf_le_right)

@[simp, grind =] lemma mem_comapSingularPrimeLeft_iff {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (ρ : singularPrimes O₁.toSubalgebra) (x : O.toSubalgebra) :
    x ∈ (comapSingularPrimeLeft hO ρ).1.asIdeal ↔
      (⟨(x : K), (hO ▸ inf_le_left) x.2⟩ : O₁.toSubalgebra) ∈ ρ.1.asIdeal := Iff.rfl

@[simp, grind =] lemma mem_comapSingularPrimeRight_iff {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (ρ : singularPrimes O₂.toSubalgebra) (x : O.toSubalgebra) :
    x ∈ (comapSingularPrimeRight hO ρ).1.asIdeal ↔
      (⟨(x : K), (hO ▸ inf_le_right) x.2⟩ : O₂.toSubalgebra) ∈ ρ.1.asIdeal := Iff.rfl

private lemma exists_coprime_conductor_split {O₁ O₂ : NumberFieldOrder K}
    (hcop : IsCoprime O₁.conductor O₂.conductor) :
    ∃ r₁ r₂ : 𝓞 K, r₁ ∈ O₁.conductor ∧ r₂ ∈ O₂.conductor ∧ r₁ + r₂ = 1 ∧
      (r₁ : K) ∈ O₁.toSubalgebra ⊓ O₂.toSubalgebra ∧
      (r₂ : K) ∈ O₁.toSubalgebra ⊓ O₂.toSubalgebra := by
  obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Submodule.mem_sup.mp
    ((Ideal.isCoprime_iff_sup_eq.mp hcop).symm ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
  have hsub {B : NumberFieldOrder K} {a b : 𝓞 K} (hb : b ∈ B.conductor) (hab : a + b = 1) :
      (a : K) ∈ B.toSubalgebra := by
    rw [eq_sub_of_add_eq hab]; push_cast
    exact B.toSubalgebra.sub_mem B.toSubalgebra.one_mem (B.conductor_le_order hb)
  exact ⟨r₁, r₂, hr₁, hr₂, hr12, ⟨O₁.conductor_le_order hr₁, hsub hr₂ hr12⟩,
    ⟨hsub hr₁ (add_comm r₁ r₂ ▸ hr12), O₂.conductor_le_order hr₂⟩⟩

private lemma mem_order_mul_of_mem_conductor {O₁ O₂ : NumberFieldOrder K}
    {r : 𝓞 K} (hr : r ∈ O₂.conductor) {x : K} (hx : x ∈ O₁.toSubalgebra) :
    x * (r : K) ∈ O₂.toSubalgebra :=
  O₂.conductor_le_order (O₂.conductor.mul_mem_left ⟨x, O₁.le_ringOfIntegers hx⟩ hr)

/-- **Separation Lemma 2 (left localization equality)**: `O_{ρ ∩ O} = (O₁)_ρ` for `ρ ∈ S(O₁)`. -/
theorem localSubringAt_comapSingularPrimeLeft {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (hcop : IsCoprime O₁.conductor O₂.conductor) (ρ : singularPrimes O₁.toSubalgebra) :
    localSubringAt O.toSubalgebra K (comapSingularPrimeLeft hO ρ).1 =
      localSubringAt O₁.toSubalgebra K ρ.1 := by
  refine le_antisymm (fun _ ⟨a, s, hs, hx⟩ ↦ hx ▸ mem_localSubringAt_iff.mpr
      ⟨⟨a.1, (hO ▸ inf_le_left) a.2⟩, ⟨s.1, (hO ▸ inf_le_left) s.2⟩, hs, rfl⟩) ?_
  obtain ⟨r₁, r₂, hr₁, hr₂, hr12, _, hr₂_inf⟩ := exists_coprime_conductor_split hcop
  have hr₂_not : (⟨(r₂ : K), hr₂_inf.1⟩ : O₁.toSubalgebra) ∉ ρ.1.asIdeal := fun hmem ↦
    false_of_add_eq_one_mem_ideal ρ.1.isPrime hr12
      (mem_singularPrime_of_mem_conductor ρ.2 hr₁) hmem
  have hr₂K0 : (r₂ : K) ≠ 0 := fun h0 ↦ hr₂_not
    ((Subtype.ext h0 : (⟨(r₂ : K), hr₂_inf.1⟩ : O₁.toSubalgebra) = 0) ▸ ρ.1.asIdeal.zero_mem)
  rintro _ ⟨q, t, ht, rfl⟩
  have hm (z : O₁.toSubalgebra) : (z : K) * (r₂ : K) ∈ O.toSubalgebra :=
    hO ▸ ⟨O₁.toSubalgebra.mul_mem z.2 hr₂_inf.1, mem_order_mul_of_mem_conductor hr₂ z.2⟩
  exact mem_localSubringAt_iff.mpr ⟨⟨_, hm q⟩, ⟨_, hm t⟩, fun hmem ↦
    (ρ.1.isPrime.mem_or_mem (hmem : t * ⟨(r₂ : K), hr₂_inf.1⟩ ∈ ρ.1.asIdeal)).elim ht hr₂_not,
    by dsimp; field_simp [hr₂K0]⟩

/-- **Separation Lemma 2 (right localization equality)**: `O_{ρ ∩ O} = (O₂)_ρ` for `ρ ∈ S(O₂)`. -/
theorem localSubringAt_comapSingularPrimeRight {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (hcop : IsCoprime O₁.conductor O₂.conductor) (ρ : singularPrimes O₂.toSubalgebra) :
    localSubringAt O.toSubalgebra K (comapSingularPrimeRight hO ρ).1 =
      localSubringAt O₂.toSubalgebra K ρ.1 :=
  localSubringAt_comapSingularPrimeLeft
    (hO.trans (inf_comm O₁.toSubalgebra O₂.toSubalgebra)) hcop.symm ρ

/-- Injectivity of `comapSingularPrimeLeft` under coprime conductors. -/
theorem comapSingularPrimeLeft_injective {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (hcop : IsCoprime O₁.conductor O₂.conductor) :
    Function.Injective (comapSingularPrimeLeft hO) := fun _ _ h ↦ Subtype.ext <|
  localSubringAt_injective <| by
    rw [← localSubringAt_comapSingularPrimeLeft hO hcop,
      ← localSubringAt_comapSingularPrimeLeft hO hcop, h]

/-- Injectivity of `comapSingularPrimeRight` under coprime conductors. -/
theorem comapSingularPrimeRight_injective {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (hcop : IsCoprime O₁.conductor O₂.conductor) :
    Function.Injective (comapSingularPrimeRight hO) :=
  comapSingularPrimeLeft_injective
    (hO.trans (inf_comm O₁.toSubalgebra O₂.toSubalgebra)) hcop.symm

private lemma exists_comapSingularPrimeLeft_of_notMem {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    {r₁ r₂ : 𝓞 K} (hr₁ : r₁ ∈ O₁.conductor) (hr₂ : r₂ ∈ O₂.conductor) (hr12 : r₁ + r₂ = 1)
    (hr₂O : (r₂ : K) ∈ O.toSubalgebra) (τ : singularPrimes O.toSubalgebra)
    (hr₂_not : (⟨(r₂ : K), hr₂O⟩ : O.toSubalgebra) ∉ τ.1.asIdeal) :
    ∃ ρ : singularPrimes O₁.toSubalgebra, comapSingularPrimeLeft hO ρ = τ := by
  let φ : O₁.toSubalgebra → O.toSubalgebra := fun z ↦ ⟨(z : K) * (r₂ : K),
    hO ▸ ⟨O₁.toSubalgebra.mul_mem z.2 ((hO ▸ inf_le_left) hr₂O),
      mem_order_mul_of_mem_conductor hr₂ z.2⟩⟩
  have hcond_inf := conductor_eq_inf hO
  let P₁ : Ideal O₁.toSubalgebra :=
    { carrier := {x | φ x ∈ τ.1.asIdeal}
      zero_mem' := show φ 0 ∈ τ.1.asIdeal from
        (Subtype.ext (zero_mul _) : φ 0 = 0) ▸ τ.1.asIdeal.zero_mem
      add_mem' := fun {x y} hx hy ↦ show φ (x + y) ∈ τ.1.asIdeal from
        (Subtype.ext (by
          change ((x : K) + (y : K)) * (r₂ : K) = (x : K) * (r₂ : K) + (y : K) * (r₂ : K)
          ring) : φ (x + y) = φ x + φ y) ▸ τ.1.asIdeal.add_mem hx hy
      smul_mem' := fun a x hx ↦ show φ (a * x) ∈ τ.1.asIdeal from by
        have h12 : iotaOK O₁ (a * x) * (r₁ * r₂) ∈ O.conductor := hcond_inf ▸ Ideal.mem_inf.mpr
          ⟨by rw [← mul_assoc]
              exact O₁.conductor.mul_mem_right r₂ (O₁.conductor.mul_mem_left _ hr₁),
           by rw [← mul_assoc]; exact O₂.conductor.mul_mem_left _ hr₂⟩
        have hsum : φ (a * x) = ⟨_, O.conductor_le_order h12⟩ + φ a * φ x := Subtype.ext <| by
          have h1K : (r₁ : K) + (r₂ : K) = 1 := congrArg (Subtype.val : 𝓞 K → K) hr12
          change (a : K) * (x : K) * (r₂ : K) = (a : K) * (x : K) * ((r₁ : K) * (r₂ : K)) +
            ((a : K) * (r₂ : K)) * ((x : K) * (r₂ : K))
          rw [← mul_one ((a : K) * (x : K) * (r₂ : K)), ← h1K]; ring
        exact hsum ▸ τ.1.asIdeal.add_mem
          (mem_singularPrime_of_mem_conductor τ.2 h12) (τ.1.asIdeal.mul_mem_left (φ a) hx) }
  have hP₁_prime : P₁.IsPrime := Ideal.isPrime_iff.mpr
    ⟨fun h1 ↦ hr₂_not ((Subtype.ext (one_mul _) : φ 1 = ⟨(r₂ : K), hr₂O⟩) ▸
        ((Ideal.eq_top_iff_one _).mp h1 : φ 1 ∈ τ.1.asIdeal)),
     fun {x y} hxy ↦ τ.1.isPrime.mem_or_mem (by
        convert τ.1.asIdeal.mul_mem_right ⟨(r₂ : K), hr₂O⟩ hxy using 1
        exact Subtype.ext (by
          change ((x : K) * (r₂ : K)) * ((y : K) * (r₂ : K)) =
            (x : K) * (y : K) * (r₂ : K) * (r₂ : K); ring))⟩
  have hP₁_cond : O₁.conductorContraction ≤ P₁ := fun c hc ↦
    mem_singularPrime_of_mem_conductor τ.2 (hcond_inf ▸ Ideal.mem_inf.mpr
      ⟨O₁.conductor.mul_mem_right r₂
        ((O₁.mem_conductor_iff (⟨(c : K), O₁.le_ringOfIntegers c.2⟩ : 𝓞 K)).mpr
          fun y ↦ (O₁.mem_conductorContraction_iff).mp hc y), O₂.conductor.mul_mem_left _ hr₂⟩)
  let ρ : HeightOneSpectrum O₁.toSubalgebra := ⟨P₁, hP₁_prime, fun h0 ↦
    O₁.conductorContraction_ne_bot (le_bot_iff.mp (h0 ▸ hP₁_cond))⟩
  refine ⟨⟨ρ, (mem_singularPrimes_order_iff O₁ ρ).mpr hP₁_cond⟩,
    Subtype.ext (HeightOneSpectrum.ext ?_)⟩
  ext x; change φ ⟨(x : K), (hO ▸ inf_le_left) x.2⟩ ∈ τ.1.asIdeal ↔ x ∈ τ.1.asIdeal
  rw [show φ ⟨(x : K), (hO ▸ inf_le_left) x.2⟩ = x * ⟨(r₂ : K), hr₂O⟩ from Subtype.ext rfl,
    τ.1.isPrime.mul_mem_iff_mem_or_mem]
  exact ⟨(·.elim id fun h2 ↦ False.elim (hr₂_not h2)), Or.inl⟩

/-- **Separation Lemma 2 (`S(O) ≃ S(O₁) ⊔ S(O₂)`)**: for `O = O₁ ⊓ O₂` with coprime
conductors, `S(O₁) ⊕ S(O₂) ≃ S(O)` via `comapSingularPrimeLeft` and `comapSingularPrimeRight`. -/
noncomputable def singularPrimesEquivSum {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (hcop : IsCoprime O₁.conductor O₂.conductor) :
    singularPrimes O₁.toSubalgebra ⊕ singularPrimes O₂.toSubalgebra ≃
      singularPrimes O.toSubalgebra := by
  classical
  refine Equiv.ofBijective (Sum.elim (comapSingularPrimeLeft hO) (comapSingularPrimeRight hO))
    ⟨?_, fun τ ↦ ?_⟩
  · have h_mix (ρ₁ : singularPrimes O₁.toSubalgebra) (ρ₂ : singularPrimes O₂.toSubalgebra)
        (h : comapSingularPrimeLeft hO ρ₁ = comapSingularPrimeRight hO ρ₂) : False := by
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hr₁_inf, hr₂_inf⟩ := exists_coprime_conductor_split hcop
      exact false_of_add_eq_one_mem_ideal (comapSingularPrimeRight hO ρ₂).1.isPrime hr12
        (h₁ := hO ▸ hr₁_inf) (h₂ := hO ▸ hr₂_inf)
        (by rw [← h, mem_comapSingularPrimeLeft_iff]
            exact mem_singularPrime_of_mem_conductor ρ₁.2 hr₁)
        (by rw [mem_comapSingularPrimeRight_iff]
            exact mem_singularPrime_of_mem_conductor ρ₂.2 hr₂)
    rintro (ρ₁ | ρ₂) (σ₁ | σ₂) h
    · exact congrArg Sum.inl (comapSingularPrimeLeft_injective hO hcop h)
    · exact False.elim (h_mix ρ₁ σ₂ h)
    · exact False.elim (h_mix σ₁ ρ₂ h.symm)
    · exact congrArg Sum.inr (comapSingularPrimeRight_injective hO hcop h)
  · obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hr₁_inf, hr₂_inf⟩ := exists_coprime_conductor_split hcop
    by_cases hr₂_mem : (⟨(r₂ : K), hO ▸ hr₂_inf⟩ : O.toSubalgebra) ∈ τ.1.asIdeal
    · obtain ⟨ρ₂, hρ₂⟩ := exists_comapSingularPrimeLeft_of_notMem
        (hO.trans (inf_comm O₁.toSubalgebra O₂.toSubalgebra)) hr₂ hr₁ (add_comm r₁ r₂ ▸ hr12)
        (hO ▸ hr₁_inf) τ fun h1 ↦ false_of_add_eq_one_mem_ideal τ.1.isPrime hr12 h1 hr₂_mem
      exact ⟨Sum.inr ρ₂, hρ₂⟩
    · obtain ⟨ρ₁, hρ₁⟩ := exists_comapSingularPrimeLeft_of_notMem hO hr₁ hr₂ hr12
        (hO ▸ hr₂_inf) τ hr₂_mem
      exact ⟨Sum.inl ρ₁, hρ₁⟩

@[simp] lemma singularPrimesEquivSum_inl {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (hcop : IsCoprime O₁.conductor O₂.conductor) (ρ : singularPrimes O₁.toSubalgebra) :
    singularPrimesEquivSum hO hcop (Sum.inl ρ) = comapSingularPrimeLeft hO ρ := Eq.refl _

@[simp] lemma singularPrimesEquivSum_inr {O O₁ O₂ : NumberFieldOrder K}
    (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (hcop : IsCoprime O₁.conductor O₂.conductor) (ρ : singularPrimes O₂.toSubalgebra) :
    singularPrimesEquivSum hO hcop (Sum.inr ρ) = comapSingularPrimeRight hO ρ := Eq.refl _

/-- **Separation Lemma 2 (left range characterization)**: `τ ∈ S(O)` lies in the image of
`S(O₁)` iff `O_τ = (O₁)_ρ` for some `ρ ∈ S(O₁)`. -/
theorem mem_range_comapSingularPrimeLeft_iff_exists_localSubringAt_eq
    {O O₁ O₂ : NumberFieldOrder K} (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (hcop : IsCoprime O₁.conductor O₂.conductor) (τ : singularPrimes O.toSubalgebra) :
    τ ∈ Set.range (comapSingularPrimeLeft hO) ↔
      ∃ ρ : singularPrimes O₁.toSubalgebra,
        localSubringAt O.toSubalgebra K τ.1 = localSubringAt O₁.toSubalgebra K ρ.1 := by
  refine ⟨fun ⟨ρ, hρ⟩ ↦ ⟨ρ, hρ ▸ localSubringAt_comapSingularPrimeLeft hO hcop ρ⟩,
    fun ⟨ρ, hloc⟩ ↦ ?_⟩
  rcases hsym : (singularPrimesEquivSum hO hcop).symm τ with σ | σ
  · exact ⟨σ, by have := congrArg (singularPrimesEquivSum hO hcop) hsym; simpa using this.symm⟩
  · have hτ_eq : comapSingularPrimeRight hO σ = τ := by
      have := congrArg (singularPrimesEquivSum hO hcop) hsym; simpa using this.symm
    obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hr₁_inf, _⟩ := exists_coprime_conductor_split hcop
    let r₁_2 : O₂.toSubalgebra := ⟨(r₁ : K), hr₁_inf.2⟩
    have hr₂_σ := mem_singularPrime_of_mem_conductor σ.2 hr₂
    have hr₁_not_σ : r₁_2 ∉ σ.1.asIdeal :=
      fun h1 ↦ false_of_add_eq_one_mem_ideal σ.1.isPrime hr12 h1 hr₂_σ
    have hr₁0 : (⟨(r₁ : K), O₁.conductor_le_order hr₁⟩ : O₁.toSubalgebra) ≠ 0 := fun h0 ↦
      false_of_add_eq_one_mem_ideal σ.1.isPrime hr12
        ((Subtype.ext (congrArg (Subtype.val : O₁.toSubalgebra → K) h0) : r₁_2 = 0) ▸
          σ.1.asIdeal.zero_mem) hr₂_σ
    exact False.elim (inv_notMem_localSubringAt_of_mem hr₁0
      (mem_singularPrime_of_mem_conductor ρ.2 hr₁) (by
        rw [← hloc, ← hτ_eq, localSubringAt_comapSingularPrimeRight hO hcop σ]
        exact mem_localSubringAt_iff.mpr ⟨1, r₁_2, hr₁_not_σ, by simp [r₁_2]⟩))

/-- **Separation Lemma 2 (right range characterization)**: `τ ∈ S(O)` lies in the image of
`S(O₂)` iff `O_τ = (O₂)_ρ` for some `ρ ∈ S(O₂)`. -/
theorem mem_range_comapSingularPrimeRight_iff_exists_localSubringAt_eq
    {O O₁ O₂ : NumberFieldOrder K} (hO : O.toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra)
    (hcop : IsCoprime O₁.conductor O₂.conductor) (τ : singularPrimes O.toSubalgebra) :
    τ ∈ Set.range (comapSingularPrimeRight hO) ↔
      ∃ ρ : singularPrimes O₂.toSubalgebra,
        localSubringAt O.toSubalgebra K τ.1 = localSubringAt O₂.toSubalgebra K ρ.1 :=
  mem_range_comapSingularPrimeLeft_iff_exists_localSubringAt_eq
    (hO.trans (inf_comm O₁.toSubalgebra O₂.toSubalgebra)) hcop.symm τ

end SeparationLemma2

section EuclidAndFundamentalTheorem

variable {K : Type*} [Field K] [NumberField K]

/-- **Euclid property for irreducible orders**:
if `O` is irreducible, `O_A.conductor` and `O_B.conductor` are coprime, and
`O_A ∩ O_B ≤ O`, then `O_A ≤ O` or `O_B ≤ O`. -/
theorem le_or_le_of_isIrreducibleOrder_of_inf_le {O O_A O_B : NumberFieldOrder K}
    (hO : IsIrreducibleOrder O) (hcop : IsCoprime O_A.conductor O_B.conductor)
    (hle : O_A.toSubalgebra ⊓ O_B.toSubalgebra ≤ O.toSubalgebra) :
    O_A.toSubalgebra ≤ O.toSubalgebra ∨ O_B.toSubalgebra ≤ O.toSubalgebra := by
  obtain ⟨ρ, hρ, huniq⟩ := isIrreducibleDomain_iff.mp ((isIrreducibleOrder_iff O).mp hO)
  have hO_comp : O.toSubalgebra = (orderComponent O ρ).toSubalgebra :=
    (toSubalgebra_eq_iInf_orderComponent O ⟨ρ, hρ⟩).trans
      (le_antisymm (iInf₂_le ρ hρ) (le_iInf₂ fun σ hσ ↦ huniq σ hσ ▸ le_rfl))
  obtain ⟨r_A, r_B, hrA, hrB, hrAB, hrA_inf, hrB_inf⟩ := exists_coprime_conductor_split hcop
  have hrAB_cond : r_A * r_B ∈ O.conductor :=
    conductor_mono (O := orderInf O_A O_B) (orderInf_toSubalgebra O_A O_B ▸ hle) <|
      (conductor_orderInf O_A O_B).symm ▸
        ⟨O_A.conductor.mul_mem_right _ hrA, O_B.conductor.mul_mem_left _ hrB⟩
  have h_side {X Y : NumberFieldOrder K} (hXY : X.toSubalgebra ⊓ Y.toSubalgebra ≤ O.toSubalgebra)
      {r : 𝓞 K} (hr : r ∈ Y.conductor) (hr_inf : (r : K) ∈ X.toSubalgebra ⊓ Y.toSubalgebra)
      (hr_not : (⟨(r : K), hXY hr_inf⟩ : O.toSubalgebra) ∉ ρ.asIdeal) :
      X.toSubalgebra ≤ O.toSubalgebra := fun x hx ↦ by
    rw [hO_comp, mem_orderComponent_iff]
    refine ⟨mem_localSubringAt_iff.mpr ⟨⟨_, hXY ⟨X.toSubalgebra.mul_mem hx hr_inf.1,
        mem_order_mul_of_mem_conductor hr hx⟩⟩, ⟨_, hXY hr_inf⟩, hr_not, by
      have hrK0 : (r : K) ≠ 0 := fun h0 ↦ hr_not
        ((Subtype.ext h0 : (⟨(r : K), hXY hr_inf⟩ : O.toSubalgebra) = 0) ▸ ρ.asIdeal.zero_mem)
      dsimp; field_simp [hrK0]⟩, X.le_ringOfIntegers hx⟩
  have hrAB_ρ : (⟨(r_A : K), hle hrA_inf⟩ : O.toSubalgebra) * ⟨(r_B : K), hle hrB_inf⟩ ∈
      ρ.asIdeal := by
    convert mem_singularPrime_of_mem_conductor hρ hrAB_cond using 1; exact Subtype.ext rfl
  rcases ρ.isPrime.mem_or_mem hrAB_ρ with hA | hB
  · exact Or.inl <| h_side hle hrB hrB_inf
      (fun hB ↦ false_of_add_eq_one_mem_ideal ρ.isPrime hrAB hA hB)
  · exact Or.inr <| h_side (by rw [inf_comm]; exact hle) hrA ⟨hrA_inf.2, hrA_inf.1⟩
      (fun hA ↦ false_of_add_eq_one_mem_ideal ρ.isPrime hrAB hA hB)

private noncomputable def orderFinsetInf (s : Finset (NumberFieldOrder K)) : NumberFieldOrder K :=
  let _ : Std.Associative (orderInf (K := K)) :=
    ⟨fun _ _ _ ↦ NumberFieldOrder.ext (by simp only [orderInf_toSubalgebra, inf_assoc])⟩
  let _ : Std.Commutative (orderInf (K := K)) := ⟨orderInf_comm⟩
  s.fold orderInf (maximalNumberFieldOrder K) id

private lemma orderFinsetInf_insert [DecidableEq (NumberFieldOrder K)]
    {s : Finset (NumberFieldOrder K)} {a : NumberFieldOrder K} (ha : a ∉ s) :
    orderFinsetInf (insert a s) = orderInf a (orderFinsetInf s) := by
  let _ : Std.Associative (orderInf (K := K)) :=
    ⟨fun _ _ _ ↦ NumberFieldOrder.ext (by simp only [orderInf_toSubalgebra, inf_assoc])⟩
  let _ : Std.Commutative (orderInf (K := K)) := ⟨orderInf_comm⟩
  exact Finset.fold_insert ha

private lemma orderFinsetInf_toSubalgebra (s : Finset (NumberFieldOrder K)) :
    (orderFinsetInf s).toSubalgebra =
      (maximalNumberFieldOrder K).toSubalgebra ⊓ ⨅ B ∈ s, B.toSubalgebra := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [orderFinsetInf, Finset.fold_empty]
  | @insert a s ha ih =>
    rw [orderFinsetInf_insert ha, orderInf_toSubalgebra, ih, Finset.iInf_insert]
    ext x; simp only [Algebra.mem_inf, Algebra.mem_iInf]; tauto

private lemma orderFinsetInf_toSubalgebra_of_nonempty {s : Finset (NumberFieldOrder K)}
    (hne : s.Nonempty) : (orderFinsetInf s).toSubalgebra = ⨅ B ∈ s, B.toSubalgebra := by
  obtain ⟨B₀, hB₀⟩ := hne; rw [orderFinsetInf_toSubalgebra, inf_eq_right]
  exact (iInf₂_le B₀ hB₀).trans (maximalNumberFieldOrder_toSubalgebra K ▸ B₀.le_ringOfIntegers)

private lemma orderFinsetInf_conductor (s : Finset (NumberFieldOrder K))
    (hcop : (s : Set (NumberFieldOrder K)).Pairwise
      (fun A B ↦ IsCoprime A.conductor B.conductor)) :
    (orderFinsetInf s).conductor = ∏ B ∈ s, B.conductor := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [orderFinsetInf, Finset.fold_empty,
      ((maximalNumberFieldOrder K).conductor_eq_top_iff).mpr rfl]
  | @insert a s ha ih =>
    have hcop_s := hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hcop_a : IsCoprime a.conductor (orderFinsetInf s).conductor := (ih hcop_s).symm ▸
      IsCoprime.prod_right fun b hb ↦ hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    rw [orderFinsetInf_insert ha, conductor_eq_mul_of_isCoprime (orderInf_toSubalgebra _ _)
      hcop_a, ih hcop_s, Finset.prod_insert ha]

/-- **Finitary Euclid property**: if `O` is irreducible, `s` has pairwise coprime conductors,
and `⨅ B ∈ s, B.toSubalgebra ≤ O.toSubalgebra`, then `B.toSubalgebra ≤ O.toSubalgebra` for some
`B ∈ s`. -/
theorem le_of_isIrreducibleOrder_of_iInf_le {O : NumberFieldOrder K} (hO : IsIrreducibleOrder O)
    (s : Finset (NumberFieldOrder K))
    (hcop : (s : Set (NumberFieldOrder K)).Pairwise
      (fun A B ↦ IsCoprime A.conductor B.conductor))
    (hle : (⨅ B ∈ s, B.toSubalgebra) ≤ O.toSubalgebra) :
    ∃ B ∈ s, B.toSubalgebra ≤ O.toSubalgebra := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top, top_le_iff] at hle
    exact False.elim (O.toSubalgebra_ne_top hle)
  | @insert A s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨A, Finset.mem_insert_self A ∅, by simpa using hle⟩
    · have hcop_s := hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert A s))
      have hcop_A : IsCoprime A.conductor (orderFinsetInf s).conductor :=
        (orderFinsetInf_conductor s hcop_s).symm ▸ IsCoprime.prod_right fun b hb ↦ hcop
          (Finset.mem_coe.mpr (Finset.mem_insert_self A s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
      have hinf_le : A.toSubalgebra ⊓ (orderFinsetInf s).toSubalgebra ≤ O.toSubalgebra := by
        rwa [orderFinsetInf_toSubalgebra_of_nonempty hne, ← Finset.iInf_insert]
      rcases le_or_le_of_isIrreducibleOrder_of_inf_le hO hcop_A hinf_le with hA | hS
      · exact ⟨A, Finset.mem_insert_self A s, hA⟩
      · exact let ⟨B, hB, hBO⟩ := ih hcop_s ((orderFinsetInf_toSubalgebra_of_nonempty hne) ▸ hS)
        ⟨B, Finset.mem_insert_of_mem hB, hBO⟩

/-- Injectivity of `orderComponent O` on `singularPrimes O.toSubalgebra`. -/
theorem injOn_orderComponent (O : NumberFieldOrder K) :
    Set.InjOn (orderComponent O) (singularPrimes O.toSubalgebra) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ heq
  obtain ⟨ρ₁', ⟨hρ₁', hloc₁⟩, _⟩ := existsUnique_singularPrime_orderComponent O hρ₁
  obtain ⟨ρ₂', ⟨hρ₂', hloc₂⟩, _⟩ := existsUnique_singularPrime_orderComponent O hρ₂
  have hτ : ∀ {O₁ O₂ : NumberFieldOrder K}, O₁ = O₂ →
      ∀ (σ₁ : HeightOneSpectrum O₁.toSubalgebra) (σ₂ : HeightOneSpectrum O₂.toSubalgebra),
      σ₁ ∈ singularPrimes O₁.toSubalgebra → σ₂ ∈ singularPrimes O₂.toSubalgebra →
      IsIrreducibleOrder O₁ →
      localSubringAt O₁.toSubalgebra K σ₁ = localSubringAt O₂.toSubalgebra K σ₂ := by
    rintro O₁ _ rfl σ₁ σ₂ hσ₁ hσ₂ hirr
    obtain ⟨_, _, huniq⟩ := isIrreducibleDomain_iff.mp ((isIrreducibleOrder_iff O₁).mp hirr)
    rw [huniq σ₁ hσ₁, huniq σ₂ hσ₂]
  exact localSubringAt_injective <| hloc₁.symm.trans
    ((hτ heq ρ₁' ρ₂' hρ₁' hρ₂' (isIrreducibleOrder_orderComponent O hρ₁)).trans hloc₂)

/-- Canonical `Finset` of irreducible order components `{orderComponent O ρ | ρ ∈ S(O)}`. -/
noncomputable def orderComponentsFinset (O : NumberFieldOrder K) : Finset (NumberFieldOrder K) :=
  by classical exact (singularPrimesOrderFinset O).image (orderComponent O)

/-- Definitional characterization of `orderComponentsFinset`. -/
lemma orderComponentsFinset_def (O : NumberFieldOrder K) :
    orderComponentsFinset O =
      by classical exact (singularPrimesOrderFinset O).image (orderComponent O) := Eq.refl _

@[simp, grind =] lemma mem_orderComponentsFinset_iff (O O' : NumberFieldOrder K) :
    O' ∈ orderComponentsFinset O ↔
      ∃ ρ ∈ singularPrimes O.toSubalgebra, orderComponent O ρ = O' := by
  classical simp [orderComponentsFinset_def]

theorem orderComponentsFinset_eq_image [DecidableEq (NumberFieldOrder K)]
    (O : NumberFieldOrder K) :
    orderComponentsFinset O = (singularPrimesOrderFinset O).image (orderComponent O) := by
  ext O'; simp

private lemma orderComponentsFinset_spec (O : NumberFieldOrder K) :
    (∀ O' ∈ orderComponentsFinset O, IsIrreducibleOrder O') ∧
      (orderComponentsFinset O : Set (NumberFieldOrder K)).Pairwise
        (fun A B ↦ IsCoprime A.conductor B.conductor) ∧
      O.toRingOfIntegers = ⨅ O' ∈ orderComponentsFinset O, O'.toRingOfIntegers := by
  refine ⟨fun O' hO' ↦ ?_, fun A hA B hB hne ↦ ?_, ?_⟩
  · obtain ⟨ρ, hρ, rfl⟩ := (mem_orderComponentsFinset_iff O O').mp hO'
    exact isIrreducibleOrder_orderComponent O hρ
  · obtain ⟨ρ₁, hρ₁, rfl⟩ := (mem_orderComponentsFinset_iff O A).mp (Finset.mem_coe.mp hA)
    obtain ⟨ρ₂, hρ₂, rfl⟩ := (mem_orderComponentsFinset_iff O B).mp (Finset.mem_coe.mp hB)
    exact isCoprime_conductor_orderComponent O hρ₁ hρ₂ (fun h ↦ hne (congrArg _ h))
  · ext x; rw [toRingOfIntegers_eq_iInf_orderComponent O]
    simp only [Algebra.mem_iInf, mem_orderComponentsFinset_iff]
    exact ⟨fun h _ ⟨ρ, hρ, hC⟩ ↦ hC ▸ h ρ hρ, fun h ρ hρ ↦ h _ ⟨ρ, hρ, rfl⟩⟩

/-- **Uniqueness in the Fundamental Theorem of Orders**: any finite set `s'` of irreducible
orders with pairwise coprime conductors intersecting in `O.toRingOfIntegers` must equal
`orderComponentsFinset O`. -/
theorem fundamental_theorem_of_orders_unique (O : NumberFieldOrder K)
    (s' : Finset (NumberFieldOrder K)) (hs'_irr : ∀ O' ∈ s', IsIrreducibleOrder O')
    (hs'_cop : (s' : Set (NumberFieldOrder K)).Pairwise
      (fun A B ↦ IsCoprime A.conductor B.conductor))
    (hs'_eq : O.toRingOfIntegers = ⨅ O' ∈ s', O'.toRingOfIntegers) :
    s' = orderComponentsFinset O := by
  have h_sub {t : Finset (NumberFieldOrder K)} (htne : t.Nonempty)
      (ht : O.toRingOfIntegers = ⨅ C ∈ t, C.toRingOfIntegers) :
      O.toSubalgebra = ⨅ C ∈ t, C.toSubalgebra := by
    obtain ⟨C₀, hC₀⟩ := htne; ext x; simp only [Algebra.mem_iInf]
    refine ⟨fun hx C hC ↦ ?_, fun hx ↦ ?_⟩
    · let xOK : 𝓞 K := ⟨x, O.le_ringOfIntegers hx⟩
      have hx_inf : xOK ∈ ⨅ D ∈ t, D.toRingOfIntegers :=
        (SetLike.ext_iff.mp ht xOK).mp ((O.mem_toRingOfIntegers (x := xOK)).mpr hx)
      simp only [Algebra.mem_iInf] at hx_inf
      exact (C.mem_toRingOfIntegers (x := xOK)).mp (hx_inf C hC)
    · let xOK : 𝓞 K := ⟨x, C₀.le_ringOfIntegers (hx C₀ hC₀)⟩
      refine (O.mem_toRingOfIntegers (x := xOK)).mp ((SetLike.ext_iff.mp ht xOK).mpr ?_)
      simp only [Algebra.mem_iInf]
      exact fun C hC ↦ (C.mem_toRingOfIntegers (x := xOK)).mpr (hx C hC)
  rcases s'.eq_empty_or_nonempty with rfl | ⟨O₀, hO₀⟩
  · have htop : O.toRingOfIntegers = ⊤ := by simpa using hs'_eq
    have hOmax : O = maximalNumberFieldOrder K := NumberFieldOrder.ext <|
      (maximalNumberFieldOrder_toSubalgebra K).symm ▸ le_antisymm O.le_ringOfIntegers fun x hx ↦
        (O.mem_toRingOfIntegers (x := ⟨x, hx⟩)).mp (htop.symm ▸ Algebra.mem_top)
    subst hOmax; ext C; simp [singularPrimes_maximalNumberFieldOrder]
  · have hO_s' := h_sub ⟨O₀, hO₀⟩ hs'_eq
    have hO_lt : O.toSubalgebra < (maximalNumberFieldOrder K).toSubalgebra :=
      lt_of_le_of_lt (hO_s' ▸ iInf₂_le O₀ hO₀) (hs'_irr O₀ hO₀).toSubalgebra_lt_maximal
    obtain ⟨ρ₀, hρ₀⟩ := (singularPrimes_order_nonempty_iff O).mpr fun h ↦ hO_lt.ne (congrArg _ h)
    obtain ⟨hs_irr, hs_cop, hs_OK⟩ := orderComponentsFinset_spec O
    have hO_s := h_sub ⟨orderComponent O ρ₀, (mem_orderComponentsFinset_iff O _).mpr
      ⟨ρ₀, hρ₀, rfl⟩⟩ hs_OK
    have h_each {t₁ t₂ : Finset (NumberFieldOrder K)} (h₁i : ∀ A ∈ t₁, IsIrreducibleOrder A)
        (h₁c : (t₁ : Set (NumberFieldOrder K)).Pairwise
          (fun A B ↦ IsCoprime A.conductor B.conductor))
        (h₁e : O.toSubalgebra = ⨅ A ∈ t₁, A.toSubalgebra) (h₂i : ∀ B ∈ t₂, IsIrreducibleOrder B)
        (h₂c : (t₂ : Set (NumberFieldOrder K)).Pairwise
          (fun A B ↦ IsCoprime A.conductor B.conductor))
        (h₂e : O.toSubalgebra = ⨅ B ∈ t₂, B.toSubalgebra) : t₁ ⊆ t₂ := fun A hA ↦ by
      obtain ⟨B, hB, hBA⟩ := le_of_isIrreducibleOrder_of_iInf_le (h₁i A hA) t₂ h₂c
        (h₂e ▸ h₁e ▸ iInf₂_le A hA)
      obtain ⟨A', hA', hA'B⟩ := le_of_isIrreducibleOrder_of_iInf_le (h₂i B hB) t₁ h₁c
        (h₁e ▸ h₂e ▸ iInf₂_le B hB)
      by_cases hAA' : A' = A
      · subst hAA'; exact (NumberFieldOrder.ext (le_antisymm hA'B hBA)) ▸ hB
      · exact False.elim ((h₁i A hA).ne_maximalNumberFieldOrder (A.conductor_eq_top_iff.mp <|
          eq_top_iff.mpr <| (Ideal.isCoprime_iff_sup_eq.mp (h₁c hA' hA hAA')).symm.trans_le
            (sup_le (conductor_mono (hA'B.trans hBA)) le_rfl)))
    exact Finset.Subset.antisymm (h_each hs'_irr hs'_cop hO_s' hs_irr hs_cop hO_s)
      (h_each hs_irr hs_cop hO_s hs'_irr hs'_cop hO_s')

/-- **Fundamental Theorem of Orders**: every order `O` decomposes uniquely
as an intersection of irreducible orders with pairwise coprime conductors, namely
`orderComponentsFinset O`, with product formulas for index and conductor and matching
localizations. -/
theorem fundamental_theorem_of_orders (O : NumberFieldOrder K) :
    let s := orderComponentsFinset O
    Set.InjOn (orderComponent O) (singularPrimes O.toSubalgebra) ∧
      (∀ O' ∈ s, IsIrreducibleOrder O') ∧
      (s : Set (NumberFieldOrder K)).Pairwise (fun A B ↦ IsCoprime A.conductor B.conductor) ∧
      O.toRingOfIntegers = ⨅ O' ∈ s, O'.toRingOfIntegers ∧
      O.index = ∏ O' ∈ s, O'.index ∧
      O.conductor = ∏ O' ∈ s, O'.conductor ∧
      (∀ ρ ∈ singularPrimes O.toSubalgebra,
        ∃! ρ' : HeightOneSpectrum (orderComponent O ρ).toSubalgebra,
          ρ' ∈ singularPrimes (orderComponent O ρ).toSubalgebra ∧
            localSubringAt (orderComponent O ρ).toSubalgebra K ρ' =
              localSubringAt O.toSubalgebra K ρ) ∧
      (∀ s' : Finset (NumberFieldOrder K),
        (∀ O' ∈ s', IsIrreducibleOrder O') →
        (s' : Set (NumberFieldOrder K)).Pairwise (fun A B ↦ IsCoprime A.conductor B.conductor) →
        O.toRingOfIntegers = ⨅ O' ∈ s', O'.toRingOfIntegers → s' = s) := by
  classical
  intro s; obtain ⟨hs_irr, hs_cop, hs_OK⟩ := orderComponentsFinset_spec O
  have hinj : Set.InjOn (orderComponent O) (singularPrimesOrderFinset O) := fun _ h₁ _ h₂ ↦
    injOn_orderComponent O ((mem_singularPrimesOrderFinset_iff O).mp h₁)
      ((mem_singularPrimesOrderFinset_iff O).mp h₂)
  refine ⟨injOn_orderComponent O, hs_irr, hs_cop, hs_OK, ?_, ?_,
    fun ρ hρ ↦ existsUnique_singularPrime_orderComponent O hρ,
    fun s' h₁ h₂ h₃ ↦ fundamental_theorem_of_orders_unique O s' h₁ h₂ h₃⟩
  · rw [show s = (singularPrimesOrderFinset O).image (orderComponent O) from
      orderComponentsFinset_eq_image O, Finset.prod_image hinj, index_eq_prod_orderComponent O]
  · rw [show s = (singularPrimesOrderFinset O).image (orderComponent O) from
      orderComponentsFinset_eq_image O, Finset.prod_image hinj,
      conductor_eq_prod_orderComponent O]

private lemma isIrreducibleOrder_intAddMulOrder_of_prime (hK2 : Module.finrank ℚ K = 2)
    (p : ℕ) [hp : Fact p.Prime] : IsIrreducibleOrder (intAddMulOrder K p) :=
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  (isIrreducibleOrder_iff _).mpr <| isIrreducibleDomain_iff.mpr
    ⟨⟨TauCeti.GlobalNumberFields.singularPrime K p p,
        (NumberFieldOrder.isMaximal_singularPrime hK2 (f := p) (p := p) dvd_rfl).isPrime,
        singularPrime_ne_bot⟩,
      (mem_singularPrimes_order_iff_isSingularPrime _ _).mpr
        (NumberFieldOrder.isSingularPrime_singularPrime hK2 (f := p) (p := p) dvd_rfl),
      fun τ hτ ↦ HeightOneSpectrum.ext
        ((NumberFieldOrder.isPrime_and_natCast_mem_iff_eq_singularPrime hK2 (f := p) (p := p)
          dvd_rfl).mp ⟨τ.isPrime, (mem_singularPrimes_order_iff _ τ).mp hτ <|
            (NumberFieldOrder.mem_conductorContraction_intAddMulOrder_iff hK2).mpr ⟨1, by simp⟩⟩)⟩

end EuclidAndFundamentalTheorem

/-- **Joint non-vacuity witness**: in `CyclotomicField 4 ℚ`, `intAddMulOrder K 6` has 2 singular
primes and decomposes uniquely into `intAddMulOrder K 2` and `intAddMulOrder K 3` with coprime
conductors and indices `6 = 2 * 3`. -/
theorem cyclotomic4_order_6_witness :
    let K := CyclotomicField 4 ℚ
    let O := intAddMulOrder K 6
    let O₂ := intAddMulOrder K 2
    let O₃ := intAddMulOrder K 3
    (singularPrimesOrderFinset O).card = 2 ∧
      O₂ ≠ O₃ ∧
      IsIrreducibleOrder O₂ ∧
      IsIrreducibleOrder O₃ ∧
      IsCoprime O₂.conductor O₃.conductor ∧
      O.toRingOfIntegers = O₂.toRingOfIntegers ⊓ O₃.toRingOfIntegers ∧
      (orderComponentsFinset O : Set (NumberFieldOrder K)) = {O₂, O₃} ∧
      O.index = 6 ∧ O₂.index = 2 ∧ O₃.index = 3 ∧ O.index = O₂.index * O₃.index := by
  classical
  intro K O O₂ O₃
  have halg : CyclotomicField.algebra 4 ℚ = DivisionRing.toRatAlgebra := Algebra.algebra_ext _ _
    fun q ↦ RingHom.congr_fun (Subsingleton.elim (CyclotomicField.algebra 4 ℚ).algebraMap
      DivisionRing.toRatAlgebra.algebraMap) q
  have _ : IsCyclotomicExtension {4} ℚ K := halg ▸ CyclotomicField.isCyclotomicExtension 4 ℚ
  have hK2 : Module.finrank ℚ K = 2 := by rw [IsCyclotomicExtension.Rat.finrank 4 K]; decide
  have hK1 : 1 < Module.finrank ℚ K := by rw [hK2]; norm_num
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hirr2 := isIrreducibleOrder_intAddMulOrder_of_prime hK2 2
  have hirr3 := isIrreducibleOrder_intAddMulOrder_of_prime hK2 3
  have hidx : O.index = 6 ∧ O₂.index = 2 ∧ O₃.index = 3 := by
    simp only [O, O₂, O₃, index_intAddMulOrder, hK2]; norm_num
  have hne : O₂ ≠ O₃ := fun h ↦ by
    have := congrArg NumberFieldOrder.index h; rw [hidx.2.1, hidx.2.2] at this; norm_num at this
  have hcop : IsCoprime O₂.conductor O₃.conductor := by
    rw [conductor_intAddMulOrder hK2 2, conductor_intAddMulOrder hK2 3,
      Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    exact Submodule.mem_sup.mpr ⟨-(2 : 𝓞 K), Submodule.neg_mem _ (Ideal.subset_span rfl),
      (3 : 𝓞 K), Ideal.subset_span rfl, by norm_num⟩
  have hinf : O.toRingOfIntegers = O₂.toRingOfIntegers ⊓ O₃.toRingOfIntegers := by
    ext x; simp only [Algebra.mem_inf, NumberFieldOrder.mem_toRingOfIntegers]
    refine ⟨fun hx ↦ ⟨(intAddMulOrder_le_intAddMulOrder_iff hK1 (f := 6) (g := 2)).mpr
        (by norm_num) hx,
      (intAddMulOrder_le_intAddMulOrder_iff hK1 (f := 6) (g := 3)).mpr (by norm_num) hx⟩,
      fun ⟨h2, h3⟩ ↦ ?_⟩
    obtain ⟨a, y, hy⟩ := NumberFieldOrder.mem_intAddMulOrder.mp h2
    obtain ⟨b, z, hz⟩ := NumberFieldOrder.mem_intAddMulOrder.mp h3
    refine NumberFieldOrder.mem_intAddMulOrder.mpr ⟨3 * a - 2 * b, y - z, ?_⟩
    have h3x : (3 : K) * (x : K) = 3 * (a : K) + 6 * (y : K) := by rw [hy]; push_cast; ring
    have h2x : (2 : K) * (x : K) = 2 * (b : K) + 6 * (z : K) := by rw [hz]; push_cast; ring
    push_cast; linear_combination h3x - h2x
  have h_fin : orderComponentsFinset O = {O₂, O₃} := by
    symm; refine fundamental_theorem_of_orders_unique O {O₂, O₃} (fun A hA ↦ ?_) ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> assumption
    · rw [Finset.coe_insert, Finset.coe_singleton, Set.pairwise_insert]
      exact ⟨Set.pairwise_singleton _ _, fun _ h _ ↦ by
        simp only [Set.mem_singleton_iff] at h; subst h; exact ⟨hcop, hcop.symm⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
      exact hinf
  have hcard : (singularPrimesOrderFinset O).card = 2 := by
    rw [← Finset.card_image_of_injOn (fun _ h₁ _ h₂ ↦ injOn_orderComponent O
        ((mem_singularPrimesOrderFinset_iff O).mp h₁)
        ((mem_singularPrimesOrderFinset_iff O).mp h₂)),
      ← orderComponentsFinset_eq_image O, h_fin, Finset.card_pair hne]
  exact ⟨hcard, hne, hirr2, hirr3, hcop, hinf, by simp [h_fin], hidx.1, hidx.2.1, hidx.2.2,
    by rw [hidx.1, hidx.2.1, hidx.2.2]⟩

end Papers.arxiv_2606_10521
