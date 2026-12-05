module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.Specialization
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.LocalRing.ResidueField.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.IsGaloisGroup.Dedekind

/-!
# Good Inert Prime Reductions (Section 6) and Dedekind-Domain CRT

This module formalizes Section 6 of `arXiv:2607.02751`:
- Number field structure on the irreducible Kummer extension `L_a = K(θ_a)`,
- Localization `IntegralAtPrime q = (𝓞 K)_q ⊂ K` and reduction homomorphism
  `redAtPrime q : (𝓞 K)_q →+* 𝓞 K / q`,
- **Definition 6.1** (`IsGoodPrime`),
- Galois descent of `σ_a` to `barσ_{a,q} ∈ Gal((𝓞 L_a / p) / (𝓞 K / q))` of exact order `m`
  (`isCyclicFixed_barSigmaA`),
- Coefficientwise reduction `redSkewPoly` of `p`-integral skew polynomials to
  `barR_{a,q} = (𝓞 L_a / p)[x; barσ_{a,q}]`,
- **Proposition 6.2** (`prop_splitmod`) via Wedderburn's theorem (`Br(F_q) = 0`),
- Dedekind-domain Chinese remainder isomorphism `𝓞 L_a / ∏ p_i ≃+* ∏ (𝓞 L_a / p_i)`
  (`dedekindCRT`).
-/

public section

namespace Papers.arxiv_2607_02751

open TauCeti
open scoped Polynomial NumberField Pointwise

section InertPrimeReduction

noncomputable section

/-- Number field structure on an irreducible Kummer extension `L_a = K(θ_a)` of a number field. -/
theorem numberField_kummerField {K : Type*} [Field K] [NumberField K] {m : ℕ}
    {a : K} (ha_irr : Irreducible (kummerPoly K m a)) :
    have : Fact (Irreducible (kummerPoly K m a)) := ⟨ha_irr⟩
    NumberField (KummerField K m a) := by
  have : Fact (Irreducible (kummerPoly K m a)) := ⟨ha_irr⟩
  have hfin : FiniteDimensional K (KummerField K m a) :=
    (AdjoinRoot.powerBasis ha_irr.ne_zero).finite
  have hfinQ : FiniteDimensional ℚ (KummerField K m a) := Module.Finite.trans K _
  have hchar : CharZero (KummerField K m a) :=
    charZero_of_injective_algebraMap (algebraMap K (KummerField K m a)).injective
  exact { to_charZero := hchar, to_finiteDimensional := hfinQ }

/-- The subring of `q`-integral elements `(𝓞 K)_q ⊂ K` for a prime ideal `q ⊂ 𝓞 K`. -/
def IntegralAtPrime {K : Type*} [Field K] (q : Ideal (𝓞 K)) [q.IsPrime] :
    Subring K where
  carrier := { x | ∃ (n d : 𝓞 K), d ∉ q ∧ (d : K) * x = n }
  one_mem' := ⟨1, 1, Ideal.IsPrime.one_notMem inferInstance, by simp⟩
  zero_mem' := ⟨0, 1, Ideal.IsPrime.one_notMem inferInstance, by simp⟩
  add_mem' := by
    rintro x y ⟨n₁, d₁, hd₁, h₁⟩ ⟨n₂, d₂, hd₂, h₂⟩
    refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, fun hmem =>
      (Ideal.IsPrime.mem_or_mem inferInstance hmem).elim hd₁ hd₂, ?_⟩
    push_cast
    calc (d₁ : K) * (d₂ : K) * (x + y)
        = ((d₁ : K) * x) * (d₂ : K) + ((d₂ : K) * y) * (d₁ : K) := by ring
      _ = (n₁ : K) * (d₂ : K) + (n₂ : K) * (d₁ : K) := by rw [h₁, h₂]
  neg_mem' := by
    rintro x ⟨n, d, hd, h⟩
    exact ⟨-n, d, hd, by push_cast; rw [mul_neg, h]⟩
  mul_mem' := by
    rintro x y ⟨n₁, d₁, hd₁, h₁⟩ ⟨n₂, d₂, hd₂, h₂⟩
    refine ⟨n₁ * n₂, d₁ * d₂, fun hmem =>
      (Ideal.IsPrime.mem_or_mem inferInstance hmem).elim hd₁ hd₂, ?_⟩
    push_cast
    calc (d₁ : K) * (d₂ : K) * (x * y)
        = ((d₁ : K) * x) * ((d₂ : K) * y) := by ring
      _ = (n₁ : K) * (n₂ : K) := by rw [h₁, h₂]

theorem mem_integralAtPrime_iff {K : Type*} [Field K] (q : Ideal (𝓞 K))
    [q.IsPrime] (x : K) :
    x ∈ IntegralAtPrime q ↔ ∃ (n d : 𝓞 K), d ∉ q ∧ (d : K) * x = n := by
  rfl

/-- Reduction homomorphism `(𝓞 K)_q →+* (𝓞 K ⧸ q)` for a nonzero prime ideal `q ⊂ 𝓞 K`. -/
def redAtPrime {K : Type*} [Field K] (q : Ideal (𝓞 K)) [q.IsMaximal] :
    IntegralAtPrime q →+* (𝓞 K ⧸ q) := by
  let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
  have hwd : ∀ {x : K} {n₁ d₁ n₂ d₂ : 𝓞 K}, d₁ ∉ q → (d₁ : K) * x = n₁ →
      d₂ ∉ q → (d₂ : K) * x = n₂ →
      Ideal.Quotient.mk q n₁ * (Ideal.Quotient.mk q d₁)⁻¹ =
        Ideal.Quotient.mk q n₂ * (Ideal.Quotient.mk q d₂)⁻¹ := by
    intro x n₁ d₁ n₂ d₂ hd₁ h₁ hd₂ h₂
    have hmk₁ : Ideal.Quotient.mk q d₁ ≠ 0 :=
      fun hz => hd₁ (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hmk₂ : Ideal.Quotient.mk q d₂ ≠ 0 :=
      fun hz => hd₂ (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hcross : n₁ * d₂ = n₂ * d₁ := by
      apply Subtype.ext
      calc (n₁ : K) * (d₂ : K) = ((d₁ : K) * x) * (d₂ : K) := by rw [h₁]
        _ = ((d₂ : K) * x) * (d₁ : K) := by ring
        _ = (n₂ : K) * (d₁ : K) := by rw [h₂]
    have hq_eq : Ideal.Quotient.mk q n₁ * Ideal.Quotient.mk q d₂ =
        Ideal.Quotient.mk q n₂ * Ideal.Quotient.mk q d₁ := by
      rw [← map_mul, ← map_mul, hcross]
    calc Ideal.Quotient.mk q n₁ * (Ideal.Quotient.mk q d₁)⁻¹
        = (Ideal.Quotient.mk q n₁ * Ideal.Quotient.mk q d₂) *
            ((Ideal.Quotient.mk q d₁)⁻¹ * (Ideal.Quotient.mk q d₂)⁻¹) := by
          have : Ideal.Quotient.mk q n₁ * Ideal.Quotient.mk q d₂ *
              ((Ideal.Quotient.mk q d₁)⁻¹ * (Ideal.Quotient.mk q d₂)⁻¹) =
              Ideal.Quotient.mk q n₁ * (Ideal.Quotient.mk q d₁)⁻¹ *
                (Ideal.Quotient.mk q d₂ * (Ideal.Quotient.mk q d₂)⁻¹) := by ring
          rw [this, mul_inv_cancel₀ hmk₂, mul_one]
      _ = (Ideal.Quotient.mk q n₂ * Ideal.Quotient.mk q d₁) *
            ((Ideal.Quotient.mk q d₁)⁻¹ * (Ideal.Quotient.mk q d₂)⁻¹) := by rw [hq_eq]
      _ = Ideal.Quotient.mk q n₂ * (Ideal.Quotient.mk q d₂)⁻¹ := by
          have : Ideal.Quotient.mk q n₂ * Ideal.Quotient.mk q d₁ *
              ((Ideal.Quotient.mk q d₁)⁻¹ * (Ideal.Quotient.mk q d₂)⁻¹) =
              Ideal.Quotient.mk q n₂ * (Ideal.Quotient.mk q d₂)⁻¹ *
                (Ideal.Quotient.mk q d₁ * (Ideal.Quotient.mk q d₁)⁻¹) := by ring
          rw [this, mul_inv_cancel₀ hmk₁, mul_one]
  exact
    { toFun := fun x =>
        Ideal.Quotient.mk q x.2.choose * (Ideal.Quotient.mk q x.2.choose_spec.choose)⁻¹
      map_one' := by
        have h1 : (1 : 𝓞 K) ∉ q := Ideal.IsPrime.one_notMem inferInstance
        have h := hwd (n₂ := 1) (d₂ := 1) (1 : IntegralAtPrime q).2.choose_spec.choose_spec.1
          (1 : IntegralAtPrime q).2.choose_spec.choose_spec.2 h1 (by simp)
        simpa using h
      map_zero' := by
        have h1 : (1 : 𝓞 K) ∉ q := Ideal.IsPrime.one_notMem inferInstance
        have h := hwd (n₂ := 0) (d₂ := 1) (0 : IntegralAtPrime q).2.choose_spec.choose_spec.1
          (0 : IntegralAtPrime q).2.choose_spec.choose_spec.2 h1 (by simp)
        simpa using h
      map_add' := fun x y => by
        let n₁ := x.2.choose; let d₁ := x.2.choose_spec.choose
        let n₂ := y.2.choose; let d₂ := y.2.choose_spec.choose
        have hx := x.2.choose_spec.choose_spec
        have hy := y.2.choose_spec.choose_spec
        have hd12 : d₁ * d₂ ∉ q := fun hmem =>
          (Ideal.IsPrime.mem_or_mem inferInstance hmem).elim hx.1 hy.1
        have hsum : ((d₁ * d₂ : 𝓞 K) : K) * (x.1 + y.1) = ((n₁ * d₂ + n₂ * d₁ : 𝓞 K) : K) := by
          push_cast
          calc (d₁ : K) * (d₂ : K) * (x.1 + y.1)
              = ((d₁ : K) * x.1) * (d₂ : K) + ((d₂ : K) * y.1) * (d₁ : K) := by ring
            _ = (n₁ : K) * (d₂ : K) + (n₂ : K) * (d₁ : K) := by rw [hx.2, hy.2]
        have h := hwd (x + y).2.choose_spec.choose_spec.1
          (x + y).2.choose_spec.choose_spec.2 hd12 hsum
        rw [h]
        have hmk₁ : Ideal.Quotient.mk q d₁ ≠ 0 :=
          fun hz => hx.1 (Ideal.Quotient.eq_zero_iff_mem.mp hz)
        have hmk₂ : Ideal.Quotient.mk q d₂ ≠ 0 :=
          fun hz => hy.1 (Ideal.Quotient.eq_zero_iff_mem.mp hz)
        simp only [map_add, map_mul, mul_inv]
        calc (Ideal.Quotient.mk q n₁ * Ideal.Quotient.mk q d₂ +
              Ideal.Quotient.mk q n₂ * Ideal.Quotient.mk q d₁) *
              ((Ideal.Quotient.mk q d₁)⁻¹ * (Ideal.Quotient.mk q d₂)⁻¹)
            = Ideal.Quotient.mk q n₁ * (Ideal.Quotient.mk q d₁)⁻¹ *
                (Ideal.Quotient.mk q d₂ * (Ideal.Quotient.mk q d₂)⁻¹) +
              Ideal.Quotient.mk q n₂ * (Ideal.Quotient.mk q d₂)⁻¹ *
                (Ideal.Quotient.mk q d₁ * (Ideal.Quotient.mk q d₁)⁻¹) := by ring
          _ = Ideal.Quotient.mk q n₁ * (Ideal.Quotient.mk q d₁)⁻¹ +
              Ideal.Quotient.mk q n₂ * (Ideal.Quotient.mk q d₂)⁻¹ := by
            rw [mul_inv_cancel₀ hmk₂, mul_inv_cancel₀ hmk₁, mul_one, mul_one]
      map_mul' := fun x y => by
        let n₁ := x.2.choose; let d₁ := x.2.choose_spec.choose
        let n₂ := y.2.choose; let d₂ := y.2.choose_spec.choose
        have hx := x.2.choose_spec.choose_spec
        have hy := y.2.choose_spec.choose_spec
        have hd12 : d₁ * d₂ ∉ q := fun hmem =>
          (Ideal.IsPrime.mem_or_mem inferInstance hmem).elim hx.1 hy.1
        have hprod : ((d₁ * d₂ : 𝓞 K) : K) * (x.1 * y.1) = ((n₁ * n₂ : 𝓞 K) : K) := by
          push_cast
          calc (d₁ : K) * (d₂ : K) * (x.1 * y.1)
              = ((d₁ : K) * x.1) * ((d₂ : K) * y.1) := by ring
            _ = (n₁ : K) * (n₂ : K) := by rw [hx.2, hy.2]
        have h := hwd (x * y).2.choose_spec.choose_spec.1
          (x * y).2.choose_spec.choose_spec.2 hd12 hprod
        rw [h]
        simp only [map_mul, mul_inv]
        ring }

theorem redAtPrime_eq {K : Type*} [Field K] (q : Ideal (𝓞 K)) [q.IsMaximal]
    (x : IntegralAtPrime q) {n d : 𝓞 K} (hd : d ∉ q) (heq : (d : K) * x.1 = n) :
    let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
    redAtPrime q x = Ideal.Quotient.mk q n * (Ideal.Quotient.mk q d)⁻¹ := by
  let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
  let n₁ := x.2.choose; let d₁ := x.2.choose_spec.choose
  have hx := x.2.choose_spec.choose_spec
  have hmk₁ : Ideal.Quotient.mk q d₁ ≠ 0 := fun hz => hx.1 (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hmk : Ideal.Quotient.mk q d ≠ 0 := fun hz => hd (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hcross : n₁ * d = n * d₁ := by
    apply Subtype.ext
    calc (n₁ : K) * (d : K) = ((d₁ : K) * x.1) * (d : K) := by rw [hx.2]
      _ = ((d : K) * x.1) * (d₁ : K) := by ring
      _ = (n : K) * (d₁ : K) := by rw [heq]
  have hq_eq : Ideal.Quotient.mk q n₁ * Ideal.Quotient.mk q d =
      Ideal.Quotient.mk q n * Ideal.Quotient.mk q d₁ := by
    rw [← map_mul, ← map_mul, hcross]
  change Ideal.Quotient.mk q n₁ * (Ideal.Quotient.mk q d₁)⁻¹ = _
  calc Ideal.Quotient.mk q n₁ * (Ideal.Quotient.mk q d₁)⁻¹
      = (Ideal.Quotient.mk q n₁ * Ideal.Quotient.mk q d) *
          ((Ideal.Quotient.mk q d₁)⁻¹ * (Ideal.Quotient.mk q d)⁻¹) := by
        have : Ideal.Quotient.mk q n₁ * Ideal.Quotient.mk q d *
            ((Ideal.Quotient.mk q d₁)⁻¹ * (Ideal.Quotient.mk q d)⁻¹) =
            Ideal.Quotient.mk q n₁ * (Ideal.Quotient.mk q d₁)⁻¹ *
              (Ideal.Quotient.mk q d * (Ideal.Quotient.mk q d)⁻¹) := by ring
        rw [this, mul_inv_cancel₀ hmk, mul_one]
    _ = (Ideal.Quotient.mk q n * Ideal.Quotient.mk q d₁) *
          ((Ideal.Quotient.mk q d₁)⁻¹ * (Ideal.Quotient.mk q d)⁻¹) := by rw [hq_eq]
    _ = Ideal.Quotient.mk q n * (Ideal.Quotient.mk q d)⁻¹ := by
        have : Ideal.Quotient.mk q n * Ideal.Quotient.mk q d₁ *
            ((Ideal.Quotient.mk q d₁)⁻¹ * (Ideal.Quotient.mk q d)⁻¹) =
            Ideal.Quotient.mk q n * (Ideal.Quotient.mk q d)⁻¹ *
              (Ideal.Quotient.mk q d₁ * (Ideal.Quotient.mk q d₁)⁻¹) := by ring
        rw [this, mul_inv_cancel₀ hmk₁, mul_one]

/-- Reduction of a polynomial `π_a ∈ K[χ]` modulo `q`. -/
def redCentralPoly {K : Type*} [Field K] (q : Ideal (𝓞 K)) [q.IsMaximal]
    (π_a : K[X]) : (𝓞 K ⧸ q)[X] := by
  classical
  exact ∑ i ∈ π_a.support,
    Polynomial.monomial i (if h : π_a.coeff i ∈ IntegralAtPrime q then
      redAtPrime q ⟨π_a.coeff i, h⟩ else 0)

theorem coeff_redCentralPoly {K : Type*} [Field K] (q : Ideal (𝓞 K)) [q.IsMaximal]
    (π_a : K[X]) (i : ℕ) (hi : π_a.coeff i ∈ IntegralAtPrime q) :
    (redCentralPoly q π_a).coeff i = redAtPrime q ⟨π_a.coeff i, hi⟩ := by
  classical
  rw [redCentralPoly, Polynomial.finsetSum_coeff]
  by_cases hs : i ∈ π_a.support
  · rw [Finset.sum_eq_single i]
    · simp [Polynomial.coeff_monomial, hi]
    · intro b _ hbi; simp [Polynomial.coeff_monomial, hbi]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero fun b hb => by
      have hbi : b ≠ i := fun heq => hs (heq ▸ hb)
      simp [Polynomial.coeff_monomial, hbi]]
    have hc0 : π_a.coeff i = 0 := Polynomial.notMem_support_iff.mp hs
    symm
    have hsub0 : (⟨π_a.coeff i, hi⟩ : IntegralAtPrime q) = 0 := Subtype.ext hc0
    rw [hsub0, map_zero]

/-- **Definition 6.1** (`def:goodprime`, `main.tex:702–715`): for a good specialization `a ∈ 𝓞 K`,
a nonzero prime ideal `q ⊂ 𝓞 K` is *good for `a`* if (P1)–(P3) hold. -/
structure IsGoodPrime {K : Type*} [Field K] [NumberField K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (g u : QuantumPlaneRing K hω hm) (π : QuantumPlaneCenter K m) (a : 𝓞 K)
    (hgood : IsGoodCentralSpec hω hm g u π a)
    (q : Ideal (𝓞 K)) [q.IsPrime] : Prop where
  /-- `q` is a nonzero prime ideal. -/
  q_ne_bot : q ≠ ⊥
  /-- (P1a) The residue characteristic of `q` is prime to `m`. -/
  p1_coprime : Nat.Coprime (ringChar (𝓞 K ⧸ q)) m
  /-- (P1b) `q` is unramified in `L_a / K`. -/
  p1_unramified :
    have : Fact (Irreducible (kummerPoly K m (a : K))) := ⟨hgood.s4_kummer⟩
    have : NumberField (KummerField K m (a : K)) := numberField_kummerField hgood.s4_kummer
    Ideal.ramificationIdxIn q (𝓞 (KummerField K m (a : K))) = 1
  /-- (P1c) `q` is inert in `L_a / K` (unique prime above `q` and inertia degree `m`). -/
  p1_inert_card :
    have : Fact (Irreducible (kummerPoly K m (a : K))) := ⟨hgood.s4_kummer⟩
    have : NumberField (KummerField K m (a : K)) := numberField_kummerField hgood.s4_kummer
    (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1
  p1_inert_deg :
    have : Fact (Irreducible (kummerPoly K m (a : K))) := ⟨hgood.s4_kummer⟩
    have : NumberField (KummerField K m (a : K)) := numberField_kummerField hgood.s4_kummer
    Ideal.inertiaDegIn q (𝓞 (KummerField K m (a : K))) = m
  /-- (P2) `q` avoids denominators, leading coefficients, and discriminants in `g_a, u_a, π_a`. -/
  p2_regular_g :
    have : Fact (Irreducible (kummerPoly K m (a : K))) := ⟨hgood.s4_kummer⟩
    have : NumberField (KummerField K m (a : K)) := numberField_kummerField hgood.s4_kummer
    ∀ (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsPrime] [p.LiesOver q],
      ∀ i : ℕ, (specSkewPoly hω hm (a := (a : K)) g).coeff i ∈ IntegralAtPrime p
  p2_regular_u :
    have : Fact (Irreducible (kummerPoly K m (a : K))) := ⟨hgood.s4_kummer⟩
    have : NumberField (KummerField K m (a : K)) := numberField_kummerField hgood.s4_kummer
    ∀ (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsPrime] [p.LiesOver q],
      ∀ i : ℕ, (specSkewPoly hω hm (a := (a : K)) u).coeff i ∈ IntegralAtPrime p
  p2_regular_pi :
    ∀ i : ℕ, (specCentralPoly K hm (a : K) π).coeff i ∈ IntegralAtPrime q
  p2_discr_ne_zero :
    have : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance q_ne_bot
    (redCentralPoly q (specCentralPoly K hm (a : K) π)).discr ≠ 0
  p2_deg_pi :
    have : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance q_ne_bot
    (redCentralPoly q (specCentralPoly K hm (a : K) π)).natDegree =
      (specCentralPoly K hm (a : K) π).natDegree
  /-- (P3a) `barπ_{a,q}` is irreducible in `(𝓞 K / q)[χ]`. -/
  p3_irred :
    have : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance q_ne_bot
    Irreducible (redCentralPoly q (specCentralPoly K hm (a : K) π))
  /-- (P3b) `barπ_{a,q} ≠ χ`. -/
  p3_ne_X :
    have : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance q_ne_bot
    redCentralPoly q (specCentralPoly K hm (a : K) π) ≠ Polynomial.X

/-- Galois descent of `σ_a` to an automorphism `barσ_{a,q} ∈ Aut((𝓞 L_a / p) / (𝓞 K / q))`
for an inert prime `q ⊂ 𝓞 K` with unique prime `p ⊂ 𝓞 L_a` above `q`. -/
def barSigmaA {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K))
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsPrime] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1) :
    (𝓞 (KummerField K m (a : K)) ⧸ p) ≃ₐ[𝓞 K ⧸ q] (𝓞 (KummerField K m (a : K)) ⧸ p) := by
  let L_a := KummerField K m (a : K)
  let σ_O : 𝓞 L_a ≃ₐ[𝓞 K] 𝓞 L_a :=
    NumberField.RingOfIntegers.mapAlgEquiv (sigmaA hω hm (a : K))
  have hmem_p : p ∈ q.primesOver (𝓞 L_a) := ⟨inferInstance, inferInstance⟩
  have huniq : ∀ Q : Ideal (𝓞 L_a), Q ∈ q.primesOver (𝓞 L_a) → Q = p := by
    intro Q hQ
    obtain ⟨P0, hP0⟩ := Set.ncard_eq_one.mp hcard
    rw [hP0, Set.mem_singleton_iff] at hQ hmem_p
    exact hQ.trans hmem_p.symm
  have hcomap_fwd : p.comap σ_O.toRingHom = p := by
    apply huniq
    refine ⟨Ideal.IsPrime.comap σ_O.toRingHom, ?_⟩
    rw [Ideal.liesOver_iff, Ideal.under_def, Ideal.comap_comap]
    have hcomp : σ_O.toRingHom.comp (algebraMap (𝓞 K) (𝓞 L_a)) = algebraMap (𝓞 K) (𝓞 L_a) :=
      RingHom.ext fun c => σ_O.commutes c
    rw [hcomp]
    exact Ideal.LiesOver.over (P := p) (p := q)
  have hcomap_inv : p.comap σ_O.symm.toRingHom = p := by
    apply huniq
    refine ⟨Ideal.IsPrime.comap σ_O.symm.toRingHom, ?_⟩
    rw [Ideal.liesOver_iff, Ideal.under_def, Ideal.comap_comap]
    have hcomp : σ_O.symm.toRingHom.comp (algebraMap (𝓞 K) (𝓞 L_a)) =
        algebraMap (𝓞 K) (𝓞 L_a) := RingHom.ext fun c => σ_O.symm.commutes c
    rw [hcomp]
    exact Ideal.LiesOver.over (P := p) (p := q)
  let f : 𝓞 L_a ⧸ p →+* 𝓞 L_a ⧸ p :=
    Ideal.Quotient.lift p ((Ideal.Quotient.mk p).comp σ_O.toRingHom) fun x hx => by
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      have hx' : x ∈ p.comap σ_O.toRingHom := by rwa [hcomap_fwd]
      exact hx'
  let g : 𝓞 L_a ⧸ p →+* 𝓞 L_a ⧸ p :=
    Ideal.Quotient.lift p ((Ideal.Quotient.mk p).comp σ_O.symm.toRingHom) fun x hx => by
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      have hx' : x ∈ p.comap σ_O.symm.toRingHom := by rwa [hcomap_inv]
      exact hx'
  exact
    { toFun := f
      invFun := g
      left_inv := fun z => by
        rcases Ideal.Quotient.mk_surjective z with ⟨x, rfl⟩
        change g (f (Ideal.Quotient.mk p x)) = Ideal.Quotient.mk p x
        simp [f, g]
      right_inv := fun z => by
        rcases Ideal.Quotient.mk_surjective z with ⟨x, rfl⟩
        change f (g (Ideal.Quotient.mk p x)) = Ideal.Quotient.mk p x
        simp [f, g]
      map_mul' := f.map_mul
      map_add' := f.map_add
      commutes' := fun c => by
        rcases Ideal.Quotient.mk_surjective c with ⟨r, rfl⟩
        change f (Ideal.Quotient.mk p (algebraMap (𝓞 K) (𝓞 L_a) r)) =
          Ideal.Quotient.mk p (algebraMap (𝓞 K) (𝓞 L_a) r)
        simp [f, σ_O.commutes r] }

theorem barSigmaA_mk {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K))
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsPrime] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    (y : 𝓞 (KummerField K m (a : K))) :
    barSigmaA hω hm q p hcard (Ideal.Quotient.mk p y) =
      Ideal.Quotient.mk p (NumberField.RingOfIntegers.mapAlgEquiv (sigmaA hω hm (a : K)) y) := by
  rfl

theorem barSigmaA_pow_mk {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K))
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsPrime] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    (k : ℕ) (y : 𝓞 (KummerField K m (a : K))) :
    (barSigmaA hω hm q p hcard ^ k) (Ideal.Quotient.mk p y) =
      Ideal.Quotient.mk p
        ((NumberField.RingOfIntegers.mapAlgEquiv (sigmaA hω hm (a : K)) ^ k) y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, barSigmaA_mk]

theorem liesOver_ne_bot {K L : Type*} [Field K] [Field L]
    [Algebra K L] {q : Ideal (𝓞 K)} {p : Ideal (𝓞 L)} [p.LiesOver q] (hq0 : q ≠ ⊥) : p ≠ ⊥ := by
  intro hbot
  apply hq0
  rw [Ideal.LiesOver.over (P := p) (p := q), Ideal.under_def, hbot]
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_bot]
  constructor
  · intro h
    apply Subtype.ext
    have hK : algebraMap K L (x : K) = 0 := congrArg Subtype.val h
    exact (algebraMap K L).injective (hK.trans (map_zero _).symm)
  · intro h; rw [h, map_zero]

/-- Under (P1) (unramified inert prime `q ⊂ 𝓞 K`), the descended automorphism `barσ_{a,q}`
satisfies `IsCyclicFixed (𝓞 K / q) barσ_{a,q} m`. -/
theorem isCyclicFixed_barSigmaA {K : Type*} [Field K] [NumberField K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    (ha_irr : Irreducible (kummerPoly K m (a : K)))
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    [NumberField (KummerField K m (a : K))]
    (q : Ideal (𝓞 K)) [q.IsMaximal] (hq0 : q ≠ ⊥)
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsMaximal] [p.LiesOver q]
    (hunram : Ideal.ramificationIdxIn q (𝓞 (KummerField K m (a : K))) = 1)
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    (hdeg : Ideal.inertiaDegIn q (𝓞 (KummerField K m (a : K))) = m) :
    @IsCyclicFixed (𝓞 K ⧸ q) (𝓞 (KummerField K m (a : K)) ⧸ p)
      (Ideal.Quotient.field q) (Ideal.Quotient.field p) _ (barSigmaA hω hm q p hcard) m := by
  let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
  let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
  let L_a := KummerField K m (a : K)
  have hcycA : IsCyclicFixed K (sigmaA hω hm (a : K)) m := isCyclicFixed_sigmaA hω hm ha_irr
  have hfinKL : FiniteDimensional K L_a := (AdjoinRoot.powerBasis ha_irr.ne_zero).finite
  have hgal : IsGalois K L_a := by
    apply IsGalois.of_fixedField_eq_bot
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hfix : sigmaA hω hm (a : K) x = x := hx (sigmaA hω hm (a : K)) trivial
    rw [IntermediateField.mem_bot]
    exact (hcycA.fixed_eq x).mp hfix
  obtain ⟨_, hfinO, hflatO, hgalO⟩ :=
    TauCeti.IsIntegralClosure.isDomain_and_finite_and_flat_and_isGaloisGroup
      (A := 𝓞 K) (K := K) (M := L_a) (B := 𝓞 L_a)
  have hfin_kq : Finite (𝓞 K ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q hq0
  have hfin_res : Finite q.ResidueField :=
    Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField q).2
  have hperf_res : PerfectField q.ResidueField := inferInstance
  have hsep_res : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 L_a) q := inferInstance
  have hinertia1 : Nat.card (p.inertia (L_a ≃ₐ[K] L_a)) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := L_a ≃ₐ[K] L_a) q p, hunram]
  have hfin_gal : Finite (L_a ≃ₐ[K] L_a) := inferInstance
  have hsub_inertia : Subsingleton (p.inertia (L_a ≃ₐ[K] L_a)) :=
    (Finite.card_le_one_iff_subsingleton).mp (le_of_eq hinertia1)
  have hiter_map : ∀ (k : ℕ) (y : 𝓞 L_a),
      ((NumberField.RingOfIntegers.mapAlgEquiv (sigmaA hω hm (a : K)) ^ k) y : L_a) =
        (sigmaA hω hm (a : K) ^ k) (y : L_a) := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      change sigmaA hω hm (a : K) _ = _
      rw [ih]
  have hpowm : barSigmaA hω hm q p hcard ^ m = 1 := by
    apply AlgEquiv.ext; intro z
    rcases Ideal.Quotient.mk_surjective z with ⟨y, rfl⟩
    rw [barSigmaA_pow_mk, AlgEquiv.one_apply]
    congr 1
    apply Subtype.ext
    change ((NumberField.RingOfIntegers.mapAlgEquiv (sigmaA hω hm (a : K)) ^ m) y : L_a) =
      (y : L_a)
    rw [hiter_map m y, hcycA.pow_eq_one, AlgEquiv.one_apply]
  have horder : orderOf (barSigmaA hω hm q p hcard) = m := by
    rw [orderOf_eq_iff hm]
    refine ⟨hpowm, fun k hkm hk0 heq => ?_⟩
    have hmem_in : sigmaA hω hm (a : K) ^ k ∈ p.inertia (L_a ≃ₐ[K] L_a) := by
      intro y
      have h1 := congrArg (fun e => e (Ideal.Quotient.mk p y)) heq
      rw [barSigmaA_pow_mk, AlgEquiv.one_apply] at h1
      have hsub : (NumberField.RingOfIntegers.mapAlgEquiv (sigmaA hω hm (a : K)) ^ k) y - y ∈ p :=
        Ideal.Quotient.eq.mp h1
      have hsmul_eq : (sigmaA hω hm (a : K) ^ k) • y =
          (NumberField.RingOfIntegers.mapAlgEquiv (sigmaA hω hm (a : K)) ^ k) y := by
        apply Subtype.ext
        change (sigmaA hω hm (a : K) ^ k) (y : L_a) =
          ((NumberField.RingOfIntegers.mapAlgEquiv (sigmaA hω hm (a : K)) ^ k) y : L_a)
        exact (hiter_map k y).symm
      rw [hsmul_eq]
      exact hsub
    have hpow1 : sigmaA hω hm (a : K) ^ k = 1 := by
      have : (⟨sigmaA hω hm (a : K) ^ k, hmem_in⟩ : p.inertia (L_a ≃ₐ[K] L_a)) = 1 :=
        Subsingleton.elim _ _
      exact congrArg Subtype.val this
    have hdvd : m ∣ k := (hcycA.pow_eq_one_iff k).mp hpow1
    have hle := Nat.le_of_dvd hk0 hdvd
    omega
  have hfinrank : Module.finrank (𝓞 K ⧸ q) (𝓞 L_a ⧸ p) = m := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal (p := q) (q := p),
      ← Ideal.inertiaDegIn_eq_inertiaDeg q p (L_a ≃ₐ[K] L_a), hdeg]
  have hfin_ext : FiniteDimensional (𝓞 K ⧸ q) (𝓞 L_a ⧸ p) :=
    Module.finite_of_finrank_pos (by omega)
  refine ⟨hm, hpowm, ?_, hfinrank⟩
  intro z
  constructor
  · intro hz
    let H : Subgroup ((𝓞 L_a ⧸ p) ≃ₐ[𝓞 K ⧸ q] (𝓞 L_a ⧸ p)) :=
      Subgroup.zpowers (barSigmaA hω hm q p hcard)
    have hcardH : Nat.card H = m := by rw [Nat.card_zpowers, horder]
    have hdim_top : Module.finrank (IntermediateField.fixedField H) (𝓞 L_a ⧸ p) = m := by
      rw [IntermediateField.finrank_fixedField_eq_card, hcardH]
    have hmul := Module.finrank_mul_finrank (𝓞 K ⧸ q)
      (IntermediateField.fixedField H) (𝓞 L_a ⧸ p)
    rw [hdim_top, hfinrank] at hmul
    have hdim1 : Module.finrank (𝓞 K ⧸ q) (IntermediateField.fixedField H) = 1 :=
      Nat.eq_of_mul_eq_mul_right hm (by simpa using hmul)
    have hbot : IntermediateField.fixedField H = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp hdim1
    have hz_mem : z ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      rintro g ⟨k, rfl⟩
      dsimp only
      cases k with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast]
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hz]
      | negSucc n =>
        have hinv : (barSigmaA hω hm q p hcard)⁻¹ z = z := by
          apply (barSigmaA hω hm q p hcard).injective
          change (barSigmaA hω hm q p hcard * (barSigmaA hω hm q p hcard)⁻¹) z = _
          rw [mul_inv_cancel, AlgEquiv.one_apply, hz]
        rw [zpow_negSucc, ← inv_pow]
        induction (n + 1) with
        | zero => rfl
        | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hinv]
    rw [hbot, IntermediateField.mem_bot] at hz_mem
    exact hz_mem
  · rintro ⟨c, rfl⟩
    exact (barSigmaA hω hm q p hcard).commutes c

/-- Equivariance `redAtPrime p (σ_a y) = barσ_{a,q} (redAtPrime p y)` on `(𝓞 L_a)_p`. -/
theorem sigmaA_mem_integralAtPrime {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K))
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsPrime] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    {y : KummerField K m (a : K)} (hy : y ∈ IntegralAtPrime p) :
    sigmaA hω hm (a : K) y ∈ IntegralAtPrime p := by
  let L_a := KummerField K m (a : K)
  let σ_O : 𝓞 L_a ≃ₐ[𝓞 K] 𝓞 L_a :=
    NumberField.RingOfIntegers.mapAlgEquiv (sigmaA hω hm (a : K))
  rcases hy with ⟨n, d, hd, hdy⟩
  have hmem_p : p ∈ q.primesOver (𝓞 L_a) := ⟨inferInstance, inferInstance⟩
  have hcomap : p.comap σ_O.toRingHom = p := by
    obtain ⟨P0, hP0⟩ := Set.ncard_eq_one.mp hcard
    have hQ : p.comap σ_O.toRingHom ∈ q.primesOver (𝓞 L_a) := by
      refine ⟨Ideal.IsPrime.comap σ_O.toRingHom, ?_⟩
      rw [Ideal.liesOver_iff, Ideal.under_def, Ideal.comap_comap]
      have hcomp : σ_O.toRingHom.comp (algebraMap (𝓞 K) (𝓞 L_a)) =
          algebraMap (𝓞 K) (𝓞 L_a) := RingHom.ext fun c => σ_O.commutes c
      rw [hcomp]
      exact Ideal.LiesOver.over (P := p) (p := q)
    rw [hP0, Set.mem_singleton_iff] at hQ hmem_p
    exact hQ.trans hmem_p.symm
  refine ⟨σ_O n, σ_O d, fun hmem => hd (by rw [← hcomap]; exact hmem), ?_⟩
  have h1 := congrArg (sigmaA hω hm (a : K)) hdy
  rw [map_mul] at h1
  exact h1

theorem redAtPrime_sigmaA {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K))
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsMaximal] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    (y : IntegralAtPrime p) :
    redAtPrime p ⟨sigmaA hω hm (a : K) y.1, sigmaA_mem_integralAtPrime hω hm q p hcard y.2⟩ =
      barSigmaA hω hm q p hcard (redAtPrime p y) := by
  let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
  let L_a := KummerField K m (a : K)
  let σ_O : 𝓞 L_a ≃ₐ[𝓞 K] 𝓞 L_a :=
    NumberField.RingOfIntegers.mapAlgEquiv (sigmaA hω hm (a : K))
  rcases y with ⟨y, n, d, hd, hdy⟩
  have hmem_p : p ∈ q.primesOver (𝓞 L_a) := ⟨inferInstance, inferInstance⟩
  have hcomap : p.comap σ_O.toRingHom = p := by
    obtain ⟨P0, hP0⟩ := Set.ncard_eq_one.mp hcard
    have hQ : p.comap σ_O.toRingHom ∈ q.primesOver (𝓞 L_a) := by
      refine ⟨Ideal.IsPrime.comap σ_O.toRingHom, ?_⟩
      rw [Ideal.liesOver_iff, Ideal.under_def, Ideal.comap_comap]
      have hcomp : σ_O.toRingHom.comp (algebraMap (𝓞 K) (𝓞 L_a)) =
          algebraMap (𝓞 K) (𝓞 L_a) := RingHom.ext fun c => σ_O.commutes c
      rw [hcomp]
      exact Ideal.LiesOver.over (P := p) (p := q)
    rw [hP0, Set.mem_singleton_iff] at hQ hmem_p
    exact hQ.trans hmem_p.symm
  have hσd : σ_O d ∉ p := fun hmem => hd (by rw [← hcomap]; exact hmem)
  have hσeq : ((σ_O d : 𝓞 L_a) : L_a) * sigmaA hω hm (a : K) y = ((σ_O n : 𝓞 L_a) : L_a) := by
    have h1 := congrArg (sigmaA hω hm (a : K)) hdy
    rw [map_mul] at h1
    exact h1
  rw [redAtPrime_eq p _ hσd hσeq, redAtPrime_eq p ⟨y, ⟨n, d, hd, hdy⟩⟩ hd hdy,
    map_mul, map_inv₀, barSigmaA_mk, barSigmaA_mk]

/-- Compatibility of `redAtPrime p` on `K`-elements with `redAtPrime q`. -/
theorem algebraMap_mem_integralAtPrime {K : Type*} [Field K]
    (q : Ideal (𝓞 K)) [q.IsPrime] {m : ℕ} {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsPrime] [p.LiesOver q]
    {x : K} (hx : x ∈ IntegralAtPrime q) :
    algebraMap K (KummerField K m (a : K)) x ∈ IntegralAtPrime p := by
  rcases hx with ⟨n, d, hd, hdx⟩
  refine ⟨algebraMap (𝓞 K) _ n, algebraMap (𝓞 K) _ d, ?_, ?_⟩
  · intro hmem
    apply hd
    rw [Ideal.LiesOver.over (P := p) (p := q)]
    exact hmem
  · have h1 := congrArg (algebraMap K (KummerField K m (a : K))) hdx
    rw [map_mul] at h1
    exact h1

theorem redAtPrime_algebraMap {K : Type*} [Field K]
    (q : Ideal (𝓞 K)) [q.IsMaximal] {m : ℕ} {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsMaximal] [p.LiesOver q]
    (x : IntegralAtPrime q) :
    redAtPrime p ⟨algebraMap K (KummerField K m (a : K)) x.1,
        algebraMap_mem_integralAtPrime q p x.2⟩ =
      algebraMap (𝓞 K ⧸ q) (𝓞 (KummerField K m (a : K)) ⧸ p) (redAtPrime q x) := by
  let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
  let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
  rcases x with ⟨x, n, d, hd, hdx⟩
  have hd' : algebraMap (𝓞 K) (𝓞 (KummerField K m (a : K))) d ∉ p := fun hmem => by
    apply hd
    rw [Ideal.LiesOver.over (P := p) (p := q)]
    exact hmem
  have hdx' : ((algebraMap (𝓞 K) (𝓞 (KummerField K m (a : K))) d :
        𝓞 (KummerField K m (a : K))) : KummerField K m (a : K)) *
        algebraMap K (KummerField K m (a : K)) x =
      ((algebraMap (𝓞 K) (𝓞 (KummerField K m (a : K))) n :
        𝓞 (KummerField K m (a : K))) : KummerField K m (a : K)) := by
    have h1 := congrArg (algebraMap K (KummerField K m (a : K))) hdx
    rw [map_mul] at h1
    exact h1
  rw [redAtPrime_eq p _ hd' hdx', redAtPrime_eq q ⟨x, ⟨n, d, hd, hdx⟩⟩ hd hdx,
    map_mul, map_inv₀]
  rfl

/-- The reduced finite-field skew polynomial ring `barR_{a,q} = (𝓞 L_a / p)[x; barσ_{a,q}]`. -/
abbrev RedSkewRing {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K)) [q.IsMaximal]
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsMaximal] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1) : Type _ :=
  @SkewRing (𝓞 K ⧸ q) (𝓞 (KummerField K m (a : K)) ⧸ p)
    (Ideal.Quotient.field q) (Ideal.Quotient.field p) _ (barSigmaA hω hm q p hcard)

/-- Coefficientwise reduction of a skew polynomial `f ∈ L_a[x; σ_a]` modulo `p`. -/
def redSkewPoly {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K)) [q.IsMaximal]
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsMaximal] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    (f : SpecSkewRing hω hm (a : K)) : RedSkewRing hω hm q p hcard := by
  classical
  let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
  let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
  exact ∑ i ∈ Finset.range (degX f + 1),
    OreExtension.monomial i (if h : f.coeff i ∈ IntegralAtPrime p then
      redAtPrime p ⟨f.coeff i, h⟩ else 0)

theorem coeff_redSkewPoly {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K)) [q.IsMaximal]
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsMaximal] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    (f : SpecSkewRing hω hm (a : K)) (i : ℕ) (hi : f.coeff i ∈ IntegralAtPrime p) :
    (redSkewPoly hω hm q p hcard f).coeff i = redAtPrime p ⟨f.coeff i, hi⟩ := by
  classical
  let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
  let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
  rw [redSkewPoly, OreExtension.finsetSum_coeff]
  by_cases hs : i < degX f + 1
  · rw [Finset.sum_eq_single i]
    · simp [OreExtension.coeff_monomial, hi]
    · intro b _ hbi; simp [OreExtension.coeff_monomial, hbi]
    · intro h; exact absurd (Finset.mem_range.mpr hs) h
  · rw [Finset.sum_eq_zero fun b hb => by
      have hbi : b ≠ i := by rw [Finset.mem_range] at hb; omega
      simp [OreExtension.coeff_monomial, hbi]]
    have hc0 : f.coeff i = 0 := coeff_eq_zero_of_degX_lt (by omega)
    symm
    have hsub0 : (⟨f.coeff i, hi⟩ : IntegralAtPrime p) = 0 := Subtype.ext hc0
    rw [hsub0, map_zero]

theorem redSkewPoly_mul {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K)) [q.IsMaximal]
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsMaximal] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    {u g : SpecSkewRing hω hm (a : K)}
    (hu : ∀ i, u.coeff i ∈ IntegralAtPrime p) (hg : ∀ i, g.coeff i ∈ IntegralAtPrime p) :
    redSkewPoly hω hm q p hcard (u * g) =
      redSkewPoly hω hm q p hcard u * redSkewPoly hω hm q p hcard g := by
  let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
  let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
  have hpow_mem : ∀ (r : ℕ) {z : KummerField K m (a : K)}, z ∈ IntegralAtPrime p →
      (sigmaA hω hm (a : K) ^ r) z ∈ IntegralAtPrime p := by
    intro r
    induction r with
    | zero => intro z hz; exact hz
    | succ r ih =>
      intro z hz
      rw [pow_succ', AlgEquiv.mul_apply]
      exact sigmaA_mem_integralAtPrime hω hm q p hcard (ih hz)
  have hpow_red : ∀ (r : ℕ) (z : IntegralAtPrime p),
      redAtPrime p ⟨(sigmaA hω hm (a : K) ^ r) z.1, hpow_mem r z.2⟩ =
        (barSigmaA hω hm q p hcard ^ r) (redAtPrime p z) := by
    intro r
    induction r with
    | zero => intro z; rfl
    | succ r ih =>
      intro z
      calc redAtPrime p ⟨(sigmaA hω hm (a : K) ^ (r + 1)) z.1, hpow_mem (r + 1) z.2⟩
          = redAtPrime p ⟨sigmaA hω hm (a : K) ((sigmaA hω hm (a : K) ^ r) z.1),
              sigmaA_mem_integralAtPrime hω hm q p hcard (hpow_mem r z.2)⟩ := by
            congr 1; apply Subtype.ext
            change (sigmaA hω hm (a : K) ^ (r + 1)) z.1 = _
            rw [pow_succ', AlgEquiv.mul_apply]
        _ = barSigmaA hω hm q p hcard
              (redAtPrime p ⟨(sigmaA hω hm (a : K) ^ r) z.1, hpow_mem r z.2⟩) :=
            redAtPrime_sigmaA hω hm q p hcard ⟨(sigmaA hω hm (a : K) ^ r) z.1, hpow_mem r z.2⟩
        _ = (barSigmaA hω hm q p hcard ^ (r + 1)) (redAtPrime p z) := by
            rw [ih z, pow_succ', AlgEquiv.mul_apply]
  have hmem_mul : ∀ n, (u * g).coeff n ∈ IntegralAtPrime p := by
    intro n
    rw [skew_coeff_mul u g n]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hu i) (hpow_mem i (hg (n - i)))
  ext n
  rw [coeff_redSkewPoly hω hm q p hcard (u * g) n (hmem_mul n)]
  rw [skew_coeff_mul (redSkewPoly hω hm q p hcard u) (redSkewPoly hω hm q p hcard g) n]
  have hsum_eq : (⟨(u * g).coeff n, hmem_mul n⟩ : IntegralAtPrime p) =
      ∑ i ∈ Finset.range (n + 1),
        (⟨u.coeff i, hu i⟩ : IntegralAtPrime p) *
          (⟨(sigmaA hω hm (a : K) ^ i) (g.coeff (n - i)), hpow_mem i (hg (n - i))⟩ :
            IntegralAtPrime p) := by
    apply Subtype.ext
    rw [show (∑ i ∈ Finset.range (n + 1),
        (⟨u.coeff i, hu i⟩ : IntegralAtPrime p) *
          (⟨(sigmaA hω hm (a : K) ^ i) (g.coeff (n - i)), hpow_mem i (hg (n - i))⟩ :
            IntegralAtPrime p) : IntegralAtPrime p).val =
      (IntegralAtPrime p).subtype (∑ i ∈ Finset.range (n + 1),
        (⟨u.coeff i, hu i⟩ : IntegralAtPrime p) *
          (⟨(sigmaA hω hm (a : K) ^ i) (g.coeff (n - i)), hpow_mem i (hg (n - i))⟩ :
            IntegralAtPrime p)) from rfl, map_sum]
    exact skew_coeff_mul u g n
  rw [hsum_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, coeff_redSkewPoly hω hm q p hcard u i (hu i),
    coeff_redSkewPoly hω hm q p hcard g (n - i) (hg (n - i)),
    hpow_red i ⟨g.coeff (n - i), hg (n - i)⟩]

theorem redSkewPoly_centralEmbed {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K)) [q.IsMaximal]
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsMaximal] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    {π_a : K[X]} (hπ : ∀ i, π_a.coeff i ∈ IntegralAtPrime q) :
    let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
    let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
    redSkewPoly hω hm q p hcard (centralEmbed (sigmaA hω hm (a : K)) m π_a) =
      centralEmbed (barSigmaA hω hm q p hcard) m (redCentralPoly q π_a) := by
  intro _ _
  ext n
  have hmem : (centralEmbed (sigmaA hω hm (a : K)) m π_a).coeff n ∈ IntegralAtPrime p := by
    rw [coeff_centralEmbed (sigmaA hω hm (a : K)) hm]
    split_ifs
    · exact algebraMap_mem_integralAtPrime q p (hπ (n / m))
    · exact Subring.zero_mem _
  rw [coeff_redSkewPoly hω hm q p hcard _ n hmem, coeff_centralEmbed (barSigmaA hω hm q p hcard) hm]
  split_ifs with hd
  · rw [coeff_redCentralPoly q π_a (n / m) (hπ (n / m)), ← redAtPrime_algebraMap q p]
    congr 1; apply Subtype.ext
    simp [coeff_centralEmbed (sigmaA hω hm (a : K)) hm, hd]
  · have hsub0 : (⟨(centralEmbed (sigmaA hω hm (a : K)) m π_a).coeff n, hmem⟩ :
        IntegralAtPrime p) = 0 :=
      Subtype.ext (by simp [coeff_centralEmbed (sigmaA hω hm (a : K)) hm, hd])
    rw [hsub0, map_zero]

theorem isMonic_and_degX_redSkewPoly {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (q : Ideal (𝓞 K)) [q.IsMaximal]
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsMaximal] [p.LiesOver q]
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    {g_a : SpecSkewRing hω hm (a : K)} (hgM : IsMonic g_a)
    (hg_reg : ∀ i, g_a.coeff i ∈ IntegralAtPrime p) :
    let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
    let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
    IsMonic (redSkewPoly hω hm q p hcard g_a) ∧
      degX (redSkewPoly hω hm q p hcard g_a) = degX g_a := by
  intro _ _
  have hle : degX (redSkewPoly hω hm q p hcard g_a) ≤ degX g_a := by
    rw [degX_le_iff]
    intro i hi
    rw [coeff_redSkewPoly hω hm q p hcard g_a i (hg_reg i)]
    have hsub0 : (⟨g_a.coeff i, hg_reg i⟩ : IntegralAtPrime p) = 0 :=
      Subtype.ext (coeff_eq_zero_of_degX_lt hi)
    rw [hsub0, map_zero]
  have htop : (redSkewPoly hω hm q p hcard g_a).coeff (degX g_a) = 1 := by
    rw [coeff_redSkewPoly hω hm q p hcard g_a (degX g_a) (hg_reg (degX g_a))]
    have hval : g_a.coeff (degX g_a) = 1 := by rw [coeff_degX]; exact hgM.lcX_eq_one
    have hsub1 : (⟨g_a.coeff (degX g_a), hg_reg (degX g_a)⟩ : IntegralAtPrime p) = 1 :=
      Subtype.ext hval
    rw [hsub1, map_one]
  have hge : degX g_a ≤ degX (redSkewPoly hω hm q p hcard g_a) :=
    le_degX_of_coeff_ne_zero (by rw [htop]; exact one_ne_zero)
  have hdeg : degX (redSkewPoly hω hm q p hcard g_a) = degX g_a := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [isMonic_iff, ← coeff_degX, hdeg, htop]

/-- **Proposition 6.2** (`prop:splitmod`, `main.tex:732–741`): for a good central specialization
`a ∈ 𝓞 K` and a good inert prime `q ⊂ 𝓞 K` (with unique prime `p ⊂ 𝓞 L_a` above `q`):
(a) the monic bound of `bar g_{a,q}` in `bar R_{a,q}` is `bar π_{a,q}`;
(b) every irreducible factor of `bar g_{a,q}` in `bar R_{a,q}` has `x`-degree `s = deg_χ(π)`. -/
theorem prop_splitmod {K : Type*} [Field K] [NumberField K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {g u : QuantumPlaneRing K hω hm} {π : QuantumPlaneCenter K m} {a : 𝓞 K}
    (hg : IsMonic g) (hg_pos : 0 < degX g) (hπM : π.Monic)
    (hπ_mul : qpCentralEmbed hω hm π = u * g)
    (hgood : IsGoodCentralSpec hω hm g u π a)
    (q : Ideal (𝓞 K)) [q.IsPrime]
    (hprime : IsGoodPrime hω hm g u π a hgood q) :
    let _ : Fact (Irreducible (kummerPoly K m (a : K))) := ⟨hgood.s4_kummer⟩
    let _ : NumberField (KummerField K m (a : K)) := numberField_kummerField hgood.s4_kummer
    let _ : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hprime.q_ne_bot
    let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
    ∀ (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsPrime] [p.LiesOver q],
      let _ : p.IsMaximal := Ideal.IsPrime.isMaximal inferInstance (liesOver_ne_bot hprime.q_ne_bot)
      let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
      let hbar : IsCyclicFixed (𝓞 K ⧸ q) (barSigmaA hω hm q p hprime.p1_inert_card) m :=
        isCyclicFixed_barSigmaA hω hm hgood.s4_kummer q hprime.q_ne_bot p
          hprime.p1_unramified hprime.p1_inert_card hprime.p1_inert_deg
      let bar_g :=
        redSkewPoly hω hm q p hprime.p1_inert_card (specSkewPoly hω hm (a := (a : K)) g)
      let bar_π := redCentralPoly q (specCentralPoly K hm (a : K) π)
      monicBound hbar bar_g = bar_π ∧
      ∀ p₁ h p₂ : RedSkewRing hω hm q p hprime.p1_inert_card,
        bar_g = p₁ * h * p₂ → Irreducible h → degX h = π.natDegree := by
  intro _ _ _ _ p _ _ _ _ hbar bar_g bar_π
  set g_a := specSkewPoly hω hm (a := (a : K)) g
  set u_a := specSkewPoly hω hm (a := (a : K)) u
  set π_a := specCentralPoly K hm (a : K) π
  set bar_u := redSkewPoly hω hm q p hprime.p1_inert_card u_a
  rcases hgood.s1_regular with ⟨Δ, hΔ, hgΔ, huΔ, _⟩
  have hmul_a : centralEmbed (sigmaA hω hm (a : K)) m π_a = u_a * g_a := by
    rw [← specSkewPoly_centralEmbed hω hm π, hπ_mul, specSkewPoly_mul hω hm hΔ huΔ hgΔ]
  have hmul_bar :
      centralEmbed (barSigmaA hω hm q p hprime.p1_inert_card) m bar_π = bar_u * bar_g := by
    rw [← redSkewPoly_centralEmbed hω hm q p hprime.p1_inert_card hprime.p2_regular_pi,
      hmul_a, redSkewPoly_mul hω hm q p hprime.p1_inert_card (hprime.p2_regular_u p)
        (hprime.p2_regular_g p)]
  have ⟨hg_a_M, hg_a_deg⟩ := isMonic_and_degX_specSkewPoly hω hm (a := (a : K)) hg
  have ⟨hbar_g_M, hbar_g_deg⟩ :=
    isMonic_and_degX_redSkewPoly hω hm q p hprime.p1_inert_card hg_a_M (hprime.p2_regular_g p)
  have hπ_a_M : π_a.Monic := specCentralPoly_monic_of_good hπM hgood
  have hbar_π_M : bar_π.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hprime.p2_deg_pi,
      coeff_redCentralPoly q π_a π_a.natDegree (hprime.p2_regular_pi _)]
    have hsub1 : (⟨π_a.coeff π_a.natDegree, hprime.p2_regular_pi _⟩ : IntegralAtPrime q) = 1 :=
      Subtype.ext hπ_a_M.leadingCoeff
    rw [hsub1, map_one]
  have hbound_eq : monicBound hbar bar_g = bar_π := by
    have hdvd : monicBound hbar bar_g ∣ bar_π :=
      monicBound_dvd_of_central_isRightDvd hbar hbar_g_M.ne_zero
        (isRightDvd_iff.mpr ⟨bar_u, hmul_bar⟩)
    have hnu : ¬ IsUnit (monicBound hbar bar_g) := by
      intro hu
      have h1 := Polynomial.eq_of_monic_of_associated (monicBound_monic hbar hbar_g_M.ne_zero)
        Polynomial.monic_one (associated_one_iff_isUnit.mpr hu)
      have hdg0 := (monicBound_eq_one_iff hbar hbar_g_M.ne_zero).mp h1
      omega
    rcases hdvd with ⟨r, hr⟩
    rcases hprime.p3_irred.isUnit_or_isUnit hr with hbu | hru
    · exact absurd hbu hnu
    · exact Polynomial.eq_of_monic_of_associated (monicBound_monic hbar hbar_g_M.ne_zero) hbar_π_M
        ⟨hru.unit, by rw [hr]; rfl⟩
  have hX_bar : ¬ Polynomial.X ∣ bar_π :=
    (not_X_dvd_iff_ne_X_of_monic_irreducible hbar_π_M hprime.p3_irred).mpr hprime.p3_ne_X
  have : Fact (Irreducible bar_π) := ⟨hprime.p3_irred⟩
  have hfin_kq : Finite (𝓞 K ⧸ q) := Ideal.finiteQuotientOfFreeOfNeBot q hprime.q_ne_bot
  have hfin_Fbar : Finite (AdjoinRoot bar_π) := by
    have hfinDim : FiniteDimensional (𝓞 K ⧸ q) (AdjoinRoot bar_π) :=
      (AdjoinRoot.powerBasis hprime.p3_irred.ne_zero).finite
    exact Module.finite_of_finite (𝓞 K ⧸ q)
  have hidx1 : cyclicIndex hbar hprime.p3_irred hX_bar = 1 := by
    have : IsSimpleRing (CyclicQuot hbar bar_π) :=
      isSimpleRing_cyclicQuot hbar hprime.p3_irred hX_bar
    have : Algebra.IsCentral (AdjoinRoot bar_π) (CyclicQuot hbar bar_π) :=
      isCentral_cyclicQuot hbar hprime.p3_irred hX_bar
    have : FiniteDimensional (AdjoinRoot bar_π) (CyclicQuot hbar bar_π) :=
      finiteDimensional_cyclicQuot hbar hprime.p3_irred
    rw [cyclicIndex_eq]
    exact TauCeti.Algebra.index_eq_one_of_finite (AdjoinRoot bar_π) (CyclicQuot hbar bar_π)
  have hfact := fact_degrees_general hbar hbar_g_M.ne_zero hbound_eq hprime.p3_irred hX_bar
  refine ⟨hbound_eq, fun p₁ h p₂ heq hirr => ?_⟩
  have hdeg_h := hfact.2.2.2.2.1 p₁ h p₂ heq hirr
  rw [hidx1, mul_one, hprime.p2_deg_pi, hgood.s2_deg] at hdeg_h
  exact hdeg_h

/-! ### Dedekind-Domain Chinese Remainder Isomorphism (`main.tex:1196–1203`) -/

/-- Helper: finite product of pairwise coprime ideals in a commutative ring equals their infimum. -/
private theorem finset_prod_eq_inf_of_pairwise_isCoprime {R ι : Type*} [CommRing R]
    (s : Finset ι) (I : ι → Ideal R)
    (hcop : Set.Pairwise (s : Set ι) (Function.onFun IsCoprime I)) :
    ∏ i ∈ s, I i = s.inf I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.inf_insert, ih (hcop.mono (by simp))]
    have hcop_at : IsCoprime (I a) (t.inf I) := by
      rw [← ih (hcop.mono (by simp))]
      exact IsCoprime.prod_right fun b hb =>
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun heq => ha (heq ▸ hb))
    exact Ideal.mul_eq_inf_of_isCoprime hcop_at

/-- Effective Chinese remainder isomorphism `𝓞 L_a / ∏_i p_i ≃+* ∏_i (𝓞 L_a / p_i)` for
pairwise distinct nonzero prime ideals `q_i ⊂ 𝓞 K` with primes `p_i ⊂ 𝓞 L_a` lying over `q_i`
(`main.tex:1196–1203`). -/
def dedekindCRT {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]
    {ι : Type*} [Fintype ι]
    (qs : ι → Ideal (𝓞 K)) (ps : ι → Ideal (𝓞 L))
    (hqp : ∀ i, (qs i).IsPrime ∧ qs i ≠ ⊥)
    (hpp : ∀ i, (ps i).IsPrime ∧ (ps i).LiesOver (qs i))
    (hinj : Function.Injective qs) :
    (𝓞 L ⧸ ∏ i : ι, ps i) ≃+* ∀ i : ι, 𝓞 L ⧸ ps i := by
  have hmax : ∀ i, (ps i).IsMaximal := fun i => by
    have : (ps i).IsPrime := (hpp i).1
    have : (ps i).LiesOver (qs i) := (hpp i).2
    exact Ideal.IsPrime.isMaximal inferInstance (liesOver_ne_bot (hqp i).2)
  have hcop : Pairwise (Function.onFun IsCoprime ps) := by
    intro i j hij
    have hne : ps i ≠ ps j := by
      intro heq
      have : (ps i).LiesOver (qs i) := (hpp i).2
      have : (ps j).LiesOver (qs j) := (hpp j).2
      have hqeq : qs i = qs j := by
        rw [Ideal.LiesOver.over (P := ps i) (p := qs i),
          Ideal.LiesOver.over (P := ps j) (p := qs j), heq]
      exact hij (hinj hqeq)
    exact Ideal.isCoprime_iff_sup_eq.mpr ((hmax i).coprime_of_ne (hmax j) hne)
  have hprod_eq : (∏ i : ι, ps i) = ⨅ i : ι, ps i := by
    rw [finset_prod_eq_inf_of_pairwise_isCoprime Finset.univ ps (fun i _ j _ hij => hcop hij),
      Finset.inf_eq_iInf]
    simp
  exact (Ideal.quotEquivOfEq hprod_eq).trans (Ideal.quotientInfRingEquivPiQuotient ps hcop)

theorem dedekindCRT_mk {K L : Type*} [Field K] [Field L] [NumberField L]
    [Algebra K L] {ι : Type*} [Fintype ι]
    (qs : ι → Ideal (𝓞 K)) (ps : ι → Ideal (𝓞 L))
    (hqp : ∀ i, (qs i).IsPrime ∧ qs i ≠ ⊥)
    (hpp : ∀ i, (ps i).IsPrime ∧ (ps i).LiesOver (qs i))
    (hinj : Function.Injective qs) (x : 𝓞 L) (i : ι) :
    dedekindCRT qs ps hqp hpp hinj (Ideal.Quotient.mk (∏ j : ι, ps j) x) i =
      Ideal.Quotient.mk (ps i) x := by
  rfl

end

end InertPrimeReduction

end Papers.arxiv_2607_02751
