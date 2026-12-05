module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zili Xu, "Arithmetic Nonexistence
   Conditions for Tight Spherical $5$-Designs", arXiv:2609.36725,
   https://arxiv.org/abs/2609.36725. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.36725/README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorization.Basic
public import TauCeti.Algebra.Module.ZLattice.Determinant
public import TauCeti.Algebra.Module.ZLattice.Integral
public import TauCeti.Algebra.Module.ZLattice.RationalModel
public import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum

import Mathlib.NumberTheory.Wilson
import TauCeti.Algebra.Group.Primary.Decomposition
import TauCeti.Algebra.Module.ZLattice.DiscriminantCharacter
import TauCeti.LinearAlgebra.IntegralLattice.Milgram

/-!
# Preliminaries on Dual-Lattice Cosets and Gauss Sums

This module formalizes Section 2 (`\label{sec:preliminaries}`) of Zili Xu,
*Arithmetic Nonexistence Conditions for Tight Spherical $5$-Designs* (`arXiv:2609.36725`),
under standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2609.36725».sylowSubgroup`: the `p`-Sylow subgroup
  `{x ∈ H | ∃ a : ℕ, (p ^ a) • x = 0}` of a subgroup `H` of an additive commutative group.
* `Papers.«arxiv-2609.36725».gaussSumSubgroup`: the normalized Gauss sum
  `G_L(H) = |H|⁻¹/² ∑_{v + L ∈ H} exp(π i ‖v‖²)` of a finite subgroup `H ≤ L^∨ / L` for an
  even lattice `L` (`\label{def:gauss}`, eq. (2.2)).

## Main Results

* `Papers.«arxiv-2609.36725».inner_mem_int_of_mem_sylowSubgroup`: Lemma 2.1
  (`\label{lem:integer-inner-products}`), orthogonality modulo `ℤ` of distinct primary subgroups.
* `Papers.«arxiv-2609.36725».card_eq_four_pow_of_nondegenerate_int_norm`: Lemma 2.2
  (`\label{lem:integral-norm-group}`), finite nondegenerate subgroups with integral representative
  norms have order `4 ^ s`.
* `Papers.«arxiv-2609.36725».gaussSumSubgroup_eq_prod_sylowSubgroup`: primary factorization of
  the normalized Gauss sum (`\label{eq:gauss-primary-product}`, eq. (2.3)).
* `Papers.«arxiv-2609.36725».gaussSumSubgroup_top_eq_exp`: Milgram–Braun formula for the full
  discriminant group (`\label{eq:milgram}`, eq. (2.4)).
* `Papers.«arxiv-2609.36725».gaussSumSubgroup_im_eq_zero_of_prime_pow`: Lemma 2.4
  (`\label{lem:real-gauss}`), reality of `G_L(H)` when `|H|` is a power of a prime `p ≡ 1 (mod 4)`.
-/

public section

open Complex
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2609_36725

/-! ### Sylow `p`-subgroups of additive groups -/

/-- The `p`-Sylow subgroup of an additive subgroup `H`, consisting of elements of `H`
annihilated by some power `p ^ a`. -/
def sylowSubgroup {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (p : ℕ) : AddSubgroup G where
  carrier := {x ∈ H | ∃ a : ℕ, (p ^ a) • x = 0}
  zero_mem' := ⟨H.zero_mem, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hxH, a, ha⟩ ⟨hyH, b, hb⟩
    refine ⟨H.add_mem hxH hyH, a + b, ?_⟩
    calc
      (p ^ (a + b)) • (x + y)
          = (p ^ a * p ^ b) • x + (p ^ a * p ^ b) • y := by rw [pow_add, smul_add]
      _ = (p ^ b) • ((p ^ a) • x) + (p ^ a) • ((p ^ b) • y) := by
          rw [mul_comm (p ^ a) (p ^ b), mul_smul, mul_comm (p ^ b) (p ^ a), mul_smul]
      _ = 0 := by rw [ha, hb, smul_zero, smul_zero, add_zero]
  neg_mem' := by
    rintro x ⟨hxH, a, ha⟩
    exact ⟨H.neg_mem hxH, a, by rw [smul_neg, ha, neg_zero]⟩

@[simp]
theorem mem_sylowSubgroup_iff {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (p : ℕ) (x : G) :
    x ∈ sylowSubgroup H p ↔ x ∈ H ∧ ∃ a : ℕ, (p ^ a) • x = 0 :=
  Iff.rfl

theorem sylowSubgroup_le {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (p : ℕ) :
    sylowSubgroup H p ≤ H :=
  fun _ hx ↦ hx.1

private def sylowSubgroupEquivPrimaryComponent {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (p : ℕ) :
    sylowSubgroup H p ≃+ AddCommGroup.primaryComponent H p where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2.imp fun _ ha ↦ Subtype.ext ha⟩
  invFun x := ⟨x.1.1, x.1.2, x.2.imp fun _ ha ↦ congrArg Subtype.val ha⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem subsingleton_sylowSubgroup_of_not_dvd {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) [Finite H] {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ Nat.card H) :
    Subsingleton (sylowSubgroup H p) := by
  have : Finite (sylowSubgroup H p) :=
    Finite.of_injective (fun x : sylowSubgroup H p ↦ (⟨x.1, x.2.1⟩ : H))
      (by rintro ⟨x, hx⟩ ⟨y, hy⟩ h; exact Subtype.ext (Subtype.mk.inj h))
  have hcard : Nat.card (sylowSubgroup H p) = 1 := by
    rw [Nat.card_congr (sylowSubgroupEquivPrimaryComponent H p).toEquiv,
      TauCeti.AddCommGroup.natCard_primaryComponent H hp,
      Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
  exact Finite.card_le_one_iff_subsingleton.mp hcard.le

/-! ### Normalized Gauss sums on subgroups of discriminant groups -/

/-- For an even lattice `L`, `exp (π i ‖v‖²)` depends only on the discriminant coset `v + L`. -/
theorem cexp_pi_mul_I_norm_sq_eq_of_mk_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (hL : ZLattice.IsEven L)
    {v : ZLattice.dual L} {γ : ZLattice.DiscriminantGroup L}
    (hv : (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) = γ) :
    Complex.exp (Real.pi * Complex.I * ((‖(v : E)‖ ^ 2 : ℝ) : ℂ)) =
      Complex.exp (Real.pi * Complex.I *
        ((‖((Quot.out γ : ZLattice.dual L) : E)‖ ^ 2 : ℝ) : ℂ)) := by
  let v₀ : ZLattice.dual L := Quot.out γ
  have hsub : (v : E) - (v₀ : E) ∈ L :=
    (ZLattice.discriminantGroup_mk_eq_mk_iff _ _).mp (hv.trans (Quot.out_eq γ).symm)
  obtain ⟨m, hm⟩ := hL.exists_norm_add_sq_sub_norm_sq_eq v₀.2 hsub
  have hv_eq : (v : E) = (v₀ : E) + ((v : E) - (v₀ : E)) := by abel
  have hsq : ‖(v : E)‖ ^ 2 = ‖(v₀ : E)‖ ^ 2 + 2 * (m : ℝ) := by rw [hv_eq]; linarith
  have hexp :
      Real.pi * Complex.I * ((‖(v : E)‖ ^ 2 : ℝ) : ℂ) =
        Real.pi * Complex.I * ((‖(v₀ : E)‖ ^ 2 : ℝ) : ℂ) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hsq]; push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The normalized Gauss sum `G_L(H) = |H|⁻¹/² ∑_{γ ∈ H} exp(π i ‖v_γ‖²)` of a finite subgroup
`H ≤ L^∨ / L` for an even lattice `L` (`\label{def:gauss}`, eq. (2.2)). -/
@[expose]
noncomputable def gaussSumSubgroup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (_hL : ZLattice.IsEven L)
    (H : AddSubgroup (ZLattice.DiscriminantGroup L)) [Finite H] : ℂ :=
  let _ := Fintype.ofFinite H
  ((Real.sqrt (Nat.card H) : ℝ) : ℂ)⁻¹ *
    ∑ γ : H, Complex.exp (Real.pi * Complex.I *
      ((‖((Quot.out (γ : ZLattice.DiscriminantGroup L) : ZLattice.dual L) : E)‖ ^ 2 : ℝ) : ℂ))

/-- Definitional unfolding of `gaussSumSubgroup`. -/
theorem gaussSumSubgroup_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (hL : ZLattice.IsEven L)
    (H : AddSubgroup (ZLattice.DiscriminantGroup L)) [inst : Finite H] :
    @gaussSumSubgroup E _ _ L hL H inst =
      let _ := Fintype.ofFinite H
      ((Real.sqrt (Nat.card H) : ℝ) : ℂ)⁻¹ *
        ∑ γ : H, Complex.exp (Real.pi * Complex.I *
          ((‖((Quot.out (γ : ZLattice.DiscriminantGroup L) : ZLattice.dual L) : E)‖ ^ 2 : ℝ) :
            ℂ)) :=
  rfl

theorem gaussSumSubgroup_eq_one_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) (hL : ZLattice.IsEven L)
    (H : AddSubgroup (ZLattice.DiscriminantGroup L)) [Finite H] [Subsingleton H] :
    gaussSumSubgroup L hL H = 1 := by
  let _ := Fintype.ofFinite H
  have hH : H = ⊥ := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ H.zero_mem⟩
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 0)
  subst hH
  simp only [gaussSumSubgroup, Nat.card_unique, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
  have hz : (Submodule.Quotient.mk (0 : ZLattice.dual L) : ZLattice.DiscriminantGroup L) =
      ((default : (⊥ : AddSubgroup (ZLattice.DiscriminantGroup L))) :
        ZLattice.DiscriminantGroup L) := by
    rw [Subsingleton.elim (default : (⊥ : AddSubgroup (ZLattice.DiscriminantGroup L))) 0]
    rfl
  rw [← cexp_pi_mul_I_norm_sq_eq_of_mk_eq hL hz]
  simp

@[simp]
theorem gaussSumSubgroup_bot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (hL : ZLattice.IsEven L) :
    gaussSumSubgroup L hL ⊥ = 1 :=
  gaussSumSubgroup_eq_one_of_subsingleton L hL ⊥

@[simp]
theorem gaussSumSubgroup_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.IsEven L) :
    @gaussSumSubgroup _ _ _ L hL ⊤
        (@Finite.of_equiv _ _ hL.isIntegral.finite_discriminantGroup
          (AddSubgroup.topEquiv (G := ZLattice.DiscriminantGroup L)).toEquiv.symm) =
      ((Real.sqrt (Nat.card (ZLattice.DiscriminantGroup L)) : ℝ) : ℂ)⁻¹ *
        ((ZLattice.ratModel hL.isIntegral).discriminantQuadraticModule
          ((ZLattice.isEven_ratModel_iff hL.isIntegral).mpr hL)).gaussSum := by
  have := hL.isIntegral.finite_discriminantGroup
  let _ := Fintype.ofFinite (ZLattice.DiscriminantGroup L)
  let _ := Fintype.ofFinite (⊤ : AddSubgroup (ZLattice.DiscriminantGroup L))
  let M := (ZLattice.ratModel hL.isIntegral).discriminantQuadraticModule
    ((ZLattice.isEven_ratModel_iff hL.isIntegral).mpr hL)
  let _ := Fintype.ofFinite M
  rw [gaussSumSubgroup, TauCeti.FiniteQuadraticModule.gaussSum_eq_sum]
  congr 1
  · congr 4
    exact Nat.card_congr (AddSubgroup.topEquiv (G := ZLattice.DiscriminantGroup L)).toEquiv
  · let e : (⊤ : AddSubgroup (ZLattice.DiscriminantGroup L)) ≃ M :=
      AddSubgroup.topEquiv.toEquiv.trans
        (ZLattice.ratModelDiscriminantGroupEquiv hL.isIntegral).toEquiv
    refine Fintype.sum_equiv e _ _ fun γ ↦ ?_
    have hq : M.quadratic (e γ) =
        (ZLattice.ratModel hL.isIntegral).discriminantQuadraticMap
          ((ZLattice.isEven_ratModel_iff hL.isIntegral).mpr hL)
          (ZLattice.ratModelDiscriminantGroupEquiv hL.isIntegral
            (γ : ZLattice.DiscriminantGroup L)) := rfl
    have hmk := ZLattice.IsEven.discriminantQuadraticChar_mk hL
      (Quot.out (γ : ZLattice.DiscriminantGroup L))
    rw [hq, ← ZLattice.IsEven.discriminantQuadraticChar_apply hL, ← hmk]
    congr 1
    exact Quot.out_eq (γ : ZLattice.DiscriminantGroup L)

/-! ### Lemma 2.1: Integer inner products between distinct Sylow subgroups -/

/-- **Lemma 2.1** (`\label{lem:integer-inner-products}`). If `L` is an integral lattice,
`H ≤ L^∨ / L` is a subgroup, and `v + L ∈ Syl_p(H)` and `w + L ∈ Syl_r(H)` for distinct
primes `p ≠ r`, then `⟪v, w⟫ ∈ ℤ`. -/
theorem inner_mem_int_of_mem_sylowSubgroup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (_hL : ZLattice.IsIntegral L)
    (H : AddSubgroup (ZLattice.DiscriminantGroup L))
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    {v w : ZLattice.dual L}
    (hv : (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) ∈ sylowSubgroup H p)
    (hw : (Submodule.Quotient.mk w : ZLattice.DiscriminantGroup L) ∈ sylowSubgroup H r) :
    ∃ k : ℤ, ⟪(v : E), (w : E)⟫ = k := by
  obtain ⟨_, a, ha⟩ := hv
  obtain ⟨_, b, hb⟩ := hw
  have hva : (p ^ a) • (v : E) ∈ L := by
    rw [← Submodule.Quotient.mk_smul] at ha
    exact (ZLattice.discriminantGroup_mk_eq_zero_iff _).mp ha
  have hwb : (r ^ b) • (w : E) ∈ L := by
    rw [← Submodule.Quotient.mk_smul] at hb
    exact (ZLattice.discriminantGroup_mk_eq_zero_iff _).mp hb
  obtain ⟨m₁, hm₁⟩ := ZLattice.mem_dual.mp w.2 _ hva
  obtain ⟨m₂, hm₂⟩ := ZLattice.mem_dual.mp v.2 _ hwb
  rw [← Nat.cast_smul_eq_nsmul ℝ (p ^ a) (v : E), real_inner_smul_right,
    Nat.cast_pow, real_inner_comm] at hm₁
  rw [← Nat.cast_smul_eq_nsmul ℝ (r ^ b) (w : E), real_inner_smul_right,
    Nat.cast_pow] at hm₂
  have hcop : Nat.Coprime (p ^ a) (r ^ b) := ((Nat.coprime_primes hp hr).mpr hpr).pow a b
  refine ⟨Nat.gcdA (p ^ a) (r ^ b) * m₁ + Nat.gcdB (p ^ a) (r ^ b) * m₂, ?_⟩
  have hbez : (p ^ a : ℝ) * (Nat.gcdA (p ^ a) (r ^ b) : ℝ) +
      (r ^ b : ℝ) * (Nat.gcdB (p ^ a) (r ^ b) : ℝ) = 1 := by
    exact_mod_cast (Nat.gcd_eq_gcd_ab (p ^ a) (r ^ b)).symm.trans (by exact_mod_cast hcop)
  calc
    ⟪(v : E), (w : E)⟫
        = ((p ^ a : ℝ) * (Nat.gcdA (p ^ a) (r ^ b) : ℝ) +
            (r ^ b : ℝ) * (Nat.gcdB (p ^ a) (r ^ b) : ℝ)) * ⟪(v : E), (w : E)⟫ := by
          rw [hbez, one_mul]
    _ = (Nat.gcdA (p ^ a) (r ^ b) : ℝ) * ((p ^ a : ℝ) * ⟪(v : E), (w : E)⟫) +
          (Nat.gcdB (p ^ a) (r ^ b) : ℝ) * ((r ^ b : ℝ) * ⟪(v : E), (w : E)⟫) := by ring
    _ = ((Nat.gcdA (p ^ a) (r ^ b) * m₁ + Nat.gcdB (p ^ a) (r ^ b) * m₂ : ℤ) : ℝ) := by
          rw [hm₁, hm₂]; push_cast; ring

/-! ### Lemma 2.2: Order `4 ^ s` for nondegenerate subgroups with integral norms -/

private def discInnerInt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (γ δ : ZLattice.DiscriminantGroup L) : Prop :=
  ∃ k : ℤ, ⟪((Quot.out γ : ZLattice.dual L) : E), ((Quot.out δ : ZLattice.dual L) : E)⟫ = k

private theorem inner_mem_int_iff_of_mk_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (hL : ZLattice.IsIntegral L)
    {v₁ v₂ w₁ w₂ : ZLattice.dual L}
    (hv : (Submodule.Quotient.mk v₁ : ZLattice.DiscriminantGroup L) = Submodule.Quotient.mk v₂)
    (hw : (Submodule.Quotient.mk w₁ : ZLattice.DiscriminantGroup L) = Submodule.Quotient.mk w₂) :
    (∃ k : ℤ, ⟪(v₁ : E), (w₁ : E)⟫ = k) ↔ (∃ k : ℤ, ⟪(v₂ : E), (w₂ : E)⟫ = k) := by
  have hv_mem : (v₁ : E) - (v₂ : E) ∈ L := (ZLattice.discriminantGroup_mk_eq_mk_iff _ _).mp hv
  have hw_mem : (w₁ : E) - (w₂ : E) ∈ L := (ZLattice.discriminantGroup_mk_eq_mk_iff _ _).mp hw
  obtain ⟨k₁, hk₁⟩ := ZLattice.mem_dual.mp v₂.2 _ hw_mem
  obtain ⟨k₂, hk₂⟩ := ZLattice.mem_dual.mp w₂.2 _ hv_mem
  have hk₂' : ⟪(v₁ : E) - (v₂ : E), (w₂ : E)⟫ = (k₂ : ℝ) := (real_inner_comm _ _).trans hk₂
  obtain ⟨k₃, hk₃⟩ := ZLattice.isIntegral_iff.mp hL _ hv_mem _ hw_mem
  have hdiff : ⟪(v₁ : E), (w₁ : E)⟫ - ⟪(v₂ : E), (w₂ : E)⟫ = ((k₁ + k₂ + k₃ : ℤ) : ℝ) := by
    have hv1 : (v₁ : E) = (v₂ : E) + ((v₁ : E) - (v₂ : E)) := by abel
    have hw1 : (w₁ : E) = (w₂ : E) + ((w₁ : E) - (w₂ : E)) := by abel
    rw [hv1, hw1, inner_add_left, inner_add_right, inner_add_right, hk₁, hk₂', hk₃]
    push_cast; ring
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - (k₁ + k₂ + k₃), ?_⟩
    push_cast at hdiff ⊢
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k + (k₁ + k₂ + k₃), ?_⟩
    push_cast at hdiff ⊢
    linarith

private theorem discInnerInt_mk_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} (hL : ZLattice.IsIntegral L) (v w : ZLattice.dual L) :
    discInnerInt L (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) ↔
      ∃ k : ℤ, ⟪(v : E), (w : E)⟫ = k :=
  inner_mem_int_iff_of_mk_eq hL (Quot.out_eq _) (Quot.out_eq _)

private theorem discInnerInt_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (γ δ : ZLattice.DiscriminantGroup L) :
    discInnerInt L γ δ ↔ discInnerInt L δ γ :=
  exists_congr fun _ ↦ by rw [real_inner_comm]

private theorem discInnerInt_zero_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} (hL : ZLattice.IsIntegral L) (γ : ZLattice.DiscriminantGroup L) :
    discInnerInt L 0 γ := by
  induction γ using Submodule.Quotient.induction_on with
  | _ w => exact (discInnerInt_mk_iff hL 0 w).mpr ⟨0, by simp⟩

private theorem discInnerInt_add_left_of_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (hL : ZLattice.IsIntegral L)
    {α β γ : ZLattice.DiscriminantGroup L} (hβ : discInnerInt L β γ) :
    discInnerInt L (α + β) γ ↔ discInnerInt L α γ := by
  induction α using Submodule.Quotient.induction_on with | _ a =>
  induction β using Submodule.Quotient.induction_on with | _ b =>
  induction γ using Submodule.Quotient.induction_on with | _ c =>
  rw [← Submodule.Quotient.mk_add, discInnerInt_mk_iff hL, discInnerInt_mk_iff hL]
  obtain ⟨k₀, hk₀⟩ := (discInnerInt_mk_iff hL b c).mp hβ
  rw [Submodule.coe_add, inner_add_left, hk₀]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - k₀, by push_cast; linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨k + k₀, by push_cast; linarith⟩⟩

private theorem discInnerInt_neg_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} (hL : ZLattice.IsIntegral L) (α γ : ZLattice.DiscriminantGroup L) :
    discInnerInt L (-α) γ ↔ discInnerInt L α γ := by
  induction α using Submodule.Quotient.induction_on with | _ a =>
  induction γ using Submodule.Quotient.induction_on with | _ c =>
  rw [← Submodule.Quotient.mk_neg, discInnerInt_mk_iff hL, discInnerInt_mk_iff hL,
    Submodule.coe_neg, inner_neg_left]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩⟩

private theorem two_mul_inner_mem_int_of_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E}
    {H : AddSubgroup (ZLattice.DiscriminantGroup L)}
    (hnorm : ∀ v : ZLattice.dual L,
      (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) ∈ H →
      ∃ k : ℤ, ‖(v : E)‖ ^ 2 = k)
    {a b : ZLattice.dual L}
    (ha : (Submodule.Quotient.mk a : ZLattice.DiscriminantGroup L) ∈ H)
    (hb : (Submodule.Quotient.mk b : ZLattice.DiscriminantGroup L) ∈ H) :
    ∃ m : ℤ, 2 * ⟪(a : E), (b : E)⟫ = m := by
  have hab : (Submodule.Quotient.mk (a + b) : ZLattice.DiscriminantGroup L) ∈ H := by
    rw [Submodule.Quotient.mk_add]; exact H.add_mem ha hb
  obtain ⟨k₁, hk₁⟩ := hnorm (a + b) hab
  obtain ⟨k₂, hk₂⟩ := hnorm a ha
  obtain ⟨k₃, hk₃⟩ := hnorm b hb
  refine ⟨k₁ - k₂ - k₃, ?_⟩
  have hpol := norm_add_sq_real (a : E) (b : E)
  rw [Submodule.coe_add] at hk₁; push_cast; linarith

private theorem discInnerInt_add_left_of_not {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (hL : ZLattice.IsIntegral L)
    {H : AddSubgroup (ZLattice.DiscriminantGroup L)}
    (hnorm : ∀ v : ZLattice.dual L,
      (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) ∈ H →
      ∃ k : ℤ, ‖(v : E)‖ ^ 2 = k)
    {α β γ : ZLattice.DiscriminantGroup L} (hα : α ∈ H) (hβ : β ∈ H) (hγ : γ ∈ H)
    (hβ_not : ¬ discInnerInt L β γ) :
    discInnerInt L (α + β) γ ↔ ¬ discInnerInt L α γ := by
  induction α using Submodule.Quotient.induction_on with | _ a =>
  induction β using Submodule.Quotient.induction_on with | _ b =>
  induction γ using Submodule.Quotient.induction_on with | _ c =>
  rw [← Submodule.Quotient.mk_add, discInnerInt_mk_iff hL, discInnerInt_mk_iff hL]
  rw [discInnerInt_mk_iff hL] at hβ_not
  obtain ⟨m₁, hm₁⟩ := two_mul_inner_mem_int_of_norm hnorm hα hγ
  obtain ⟨m₂, hm₂⟩ := two_mul_inner_mem_int_of_norm hnorm hβ hγ
  have hm₂_odd : Odd m₂ := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨k, hk⟩
    rw [hk] at hm₂
    exact hβ_not ⟨k, by push_cast at hm₂; linarith⟩
  have hsum : 2 * ⟪((a + b : ZLattice.dual L) : E), (c : E)⟫ = ((m₁ + m₂ : ℤ) : ℝ) := by
    rw [Submodule.coe_add, inner_add_left, mul_add, hm₁, hm₂]; push_cast; ring
  have hiff₁ : (∃ k : ℤ, ⟪((a + b : ZLattice.dual L) : E), (c : E)⟫ = k) ↔ Even (m₁ + m₂) := by
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, Int.cast_injective (α := ℝ) ?_⟩, ?_⟩
    · rw [Submodule.coe_add] at hk; push_cast at hsum ⊢; linarith
    · rintro ⟨k, hk⟩
      have hcast : ((m₁ + m₂ : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := congrArg Int.cast hk
      refine ⟨k, ?_⟩
      rw [Submodule.coe_add]
      push_cast at hcast hsum
      linarith
  have hiff₂ : (∃ k : ℤ, ⟪(a : E), (c : E)⟫ = k) ↔ Even m₁ := by
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, Int.cast_injective (α := ℝ) (by push_cast; linarith)⟩, ?_⟩
    rintro ⟨k, hk⟩
    have hcast : (m₁ : ℝ) = ((k + k : ℤ) : ℝ) := congrArg Int.cast hk
    refine ⟨k, ?_⟩
    push_cast at hcast
    linarith
  rw [hiff₁, hiff₂, Int.even_add]
  simp [Int.not_even_iff_odd.mpr hm₂_odd]

/-- **Lemma 2.2** (`\label{lem:integral-norm-group}`). Let `L` be an even lattice and
`H ≤ L^∨ / L` a finite subgroup such that every nonzero coset in `H` pairs non-integrally with
some coset in `H` and every coset in `H` has integral squared norm. Then `|H| = 4 ^ s` for some
`s : ℕ`. -/
theorem card_eq_four_pow_of_nondegenerate_int_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (hL : ZLattice.IsEven L)
    (H : AddSubgroup (ZLattice.DiscriminantGroup L)) [Finite H]
    (hnd : ∀ v : ZLattice.dual L,
      (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) ∈ H →
      (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) ≠ 0 →
      ∃ w : ZLattice.dual L,
        (Submodule.Quotient.mk w : ZLattice.DiscriminantGroup L) ∈ H ∧
        ¬ ∃ k : ℤ, ⟪(v : E), (w : E)⟫ = k)
    (hnorm : ∀ v : ZLattice.dual L,
      (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) ∈ H →
      ∃ k : ℤ, ‖(v : E)‖ ^ 2 = k) :
    ∃ s : ℕ, Nat.card H = 4 ^ s := by
  classical
  have hint := hL.isIntegral
  suffices hmain : ∀ n : ℕ, ∀ (H : AddSubgroup (ZLattice.DiscriminantGroup L)) [Finite H],
      Nat.card H = n →
      (∀ v : ZLattice.dual L,
        (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) ∈ H →
        (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) ≠ 0 →
        ∃ w : ZLattice.dual L,
          (Submodule.Quotient.mk w : ZLattice.DiscriminantGroup L) ∈ H ∧
          ¬ ∃ k : ℤ, ⟪(v : E), (w : E)⟫ = k) →
      (∀ v : ZLattice.dual L,
        (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) ∈ H →
        ∃ k : ℤ, ‖(v : E)‖ ^ 2 = k) →
      ∃ s : ℕ, Nat.card H = 4 ^ s from
    hmain (Nat.card H) H rfl hnd hnorm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ hn hnd hnorm
    have hpos : 0 < n := hn ▸ Nat.card_pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | hgt
    · exact ⟨0, by simp [hn]⟩
    · have hnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (hn.symm ▸ hgt)
      obtain ⟨γ, hγ0⟩ := exists_ne (0 : H)
      let u := Quot.out (γ : ZLattice.DiscriminantGroup L)
      have hu_mk : (Submodule.Quotient.mk u : ZLattice.DiscriminantGroup L) = γ := Quot.out_eq _
      have hu_mem : (Submodule.Quotient.mk u : ZLattice.DiscriminantGroup L) ∈ H := hu_mk ▸ γ.2
      obtain ⟨v, hv_mem, huv_not⟩ := hnd u hu_mem (hu_mk ▸ Subtype.coe_ne_coe.mpr hγ0)
      let δu : H := ⟨Submodule.Quotient.mk u, hu_mem⟩
      let δv : H := ⟨Submodule.Quotient.mk v, hv_mem⟩
      have huv_d : ¬ discInnerInt L δu.1 δv.1 :=
        fun h ↦ huv_not ((discInnerInt_mk_iff hint u v).mp h)
      have hvu_d : ¬ discInnerInt L δv.1 δu.1 := fun h ↦ huv_d ((discInnerInt_comm L _ _).mp h)
      have huu_d : discInnerInt L δu.1 δu.1 := by
        obtain ⟨k, hk⟩ := hnorm u hu_mem
        exact (discInnerInt_mk_iff hint u u).mpr ⟨k, by rw [real_inner_self_eq_norm_sq, hk]⟩
      have hvv_d : discInnerInt L δv.1 δv.1 := by
        obtain ⟨k, hk⟩ := hnorm v hv_mem
        exact (discInnerInt_mk_iff hint v v).mpr ⟨k, by rw [real_inner_self_eq_norm_sq, hk]⟩
      let K₁ : AddSubgroup (ZLattice.DiscriminantGroup L) :=
        { carrier := {x ∈ H | discInnerInt L x δu.1 ∧ discInnerInt L x δv.1}
          zero_mem' := ⟨H.zero_mem, discInnerInt_zero_left hint _, discInnerInt_zero_left hint _⟩
          add_mem' := fun ⟨hxH, hxu, hxv⟩ ⟨hyH, hyu, hyv⟩ ↦
            ⟨H.add_mem hxH hyH,
              (discInnerInt_add_left_of_right hint hyu).mpr hxu,
              (discInnerInt_add_left_of_right hint hyv).mpr hxv⟩
          neg_mem' := fun ⟨hxH, hxu, hxv⟩ ↦
            ⟨H.neg_mem hxH,
              (discInnerInt_neg_left hint _ _).mpr hxu,
              (discInnerInt_neg_left hint _ _).mpr hxv⟩ }
      have hK₁_le : K₁ ≤ H := fun _ hx ↦ hx.1
      let _ : Finite K₁ :=
        Finite.of_injective (fun x : K₁ ↦ (⟨x.1, x.2.1⟩ : H))
          (by rintro ⟨x, hx⟩ ⟨y, hy⟩ h; exact Subtype.ext (Subtype.mk.inj h))
      let _ := Fintype.ofFinite H
      let _ := Fintype.ofFinite K₁
      let φ : H → Bool × Bool := fun x ↦
        (decide (¬ discInnerInt L x.1 δu.1), decide (¬ discInnerInt L x.1 δv.1))
      have hφ_v (x : H) : φ (x + δv) = (!(φ x).1, (φ x).2) := by
        ext
        · dsimp [φ]
          have hiff := discInnerInt_add_left_of_not hint hnorm x.2 δv.2 δu.2 hvu_d
          by_cases h : discInnerInt L x.1 δu.1 <;> simp [h, hiff]
        · dsimp [φ]
          have hiff := discInnerInt_add_left_of_right hint hvv_d (α := x.1)
          by_cases h : discInnerInt L x.1 δv.1 <;> simp [h, hiff]
      have hφ_u (x : H) : φ (x + δu) = ((φ x).1, !(φ x).2) := by
        ext
        · dsimp [φ]
          have hiff := discInnerInt_add_left_of_right hint huu_d (α := x.1)
          by_cases h : discInnerInt L x.1 δu.1 <;> simp [h, hiff]
        · dsimp [φ]
          have hiff := discInnerInt_add_left_of_not hint hnorm x.2 δu.2 δv.2 huv_d
          by_cases h : discInnerInt L x.1 δv.1 <;> simp [h, hiff]
      let shift : Bool × Bool → H := fun b ↦
        (if b.1 then δv else 0) + (if b.2 then δu else 0)
      have hφ_shift (x : H) (b : Bool × Bool) :
          φ (x + shift b) = (Bool.xor (φ x).1 b.1, Bool.xor (φ x).2 b.2) := by
        rcases b with ⟨_ | _, _ | _⟩ <;> simp [shift, ← add_assoc, hφ_v, hφ_u]
      have hfiber (b : Bool × Bool) : K₁ ≃ {x : H // φ x = b} :=
        { toFun := fun y ↦ ⟨⟨y.1, y.2.1⟩ + shift b, by
            have hy0 : φ ⟨y.1, y.2.1⟩ = (false, false) := by
              simp [φ, y.2.2.1, y.2.2.2]
            rw [hφ_shift, hy0]
            rcases b with ⟨_ | _, _ | _⟩ <;> rfl⟩
          invFun := fun x ↦
            have hx0 : φ (x.1 - shift b) = (false, false) := by
              have h1 := hφ_shift (x.1 - shift b) b
              rw [sub_add_cancel, x.2] at h1
              have hfst : Bool.xor (φ (x.1 - shift b)).1 b.1 = b.1 := congrArg Prod.fst h1.symm
              have hsnd : Bool.xor (φ (x.1 - shift b)).2 b.2 = b.2 := congrArg Prod.snd h1.symm
              ext
              · cases ha : (φ (x.1 - shift b)).1 <;> cases hb : b.1 <;> simp [ha, hb] at hfst ⊢
              · cases ha : (φ (x.1 - shift b)).2 <;> cases hb : b.2 <;> simp [ha, hb] at hsnd ⊢
            ⟨(x.1 - shift b : H).1, (x.1 - shift b : H).2,
              by simpa [φ] using congrArg Prod.fst hx0,
              by simpa [φ] using congrArg Prod.snd hx0⟩
          left_inv := fun y ↦
            Subtype.ext (add_sub_cancel_right (y.1 : ZLattice.DiscriminantGroup L) _)
          right_inv := fun x ↦
            Subtype.ext (Subtype.ext (sub_add_cancel (x.1.1 : ZLattice.DiscriminantGroup L) _)) }
      have hcard_H : Nat.card H = 4 * Nat.card K₁ := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_congr (Equiv.sigmaFiberEquiv φ).symm, Fintype.card_sigma]
        have hfib : ∀ b : Bool × Bool, Fintype.card {x : H // φ x = b} = Fintype.card K₁ :=
          fun b ↦ (Fintype.card_congr (hfiber b)).symm
        simp_rw [hfib]
        simp [Fintype.card_prod]
      have hK₁_lt : Nat.card K₁ < n := by
        have hposK : 0 < Nat.card K₁ := Nat.card_pos
        omega
      have hnd_K₁ : ∀ a : ZLattice.dual L,
          (Submodule.Quotient.mk a : ZLattice.DiscriminantGroup L) ∈ K₁ →
          (Submodule.Quotient.mk a : ZLattice.DiscriminantGroup L) ≠ 0 →
          ∃ w : ZLattice.dual L,
            (Submodule.Quotient.mk w : ZLattice.DiscriminantGroup L) ∈ K₁ ∧
            ¬ ∃ k : ℤ, ⟪(a : E), (w : E)⟫ = k := by
        intro a haK ha0
        obtain ⟨w, hwH, haw_not⟩ := hnd a (hK₁_le haK) ha0
        let γa : ZLattice.DiscriminantGroup L := Submodule.Quotient.mk a
        let γw : ZLattice.DiscriminantGroup L := Submodule.Quotient.mk w
        let c₁ : ℤ := if discInnerInt L γw δu.1 then 0 else 1
        let c₂ : ℤ := if discInnerInt L γw δv.1 then 0 else 1
        let w' : ZLattice.dual L := w - c₁ • v - c₂ • u
        have hw'_mk : (Submodule.Quotient.mk w' : ZLattice.DiscriminantGroup L) =
            γw - c₁ • δv.1 - c₂ • δu.1 := by
          dsimp [w', γw, δv, δu]
        have hw'_mem : (Submodule.Quotient.mk w' : ZLattice.DiscriminantGroup L) ∈ H := by
          rw [hw'_mk]
          exact H.sub_mem (H.sub_mem hwH (H.zsmul_mem hv_mem _)) (H.zsmul_mem hu_mem _)
        have hw'u : discInnerInt L (Submodule.Quotient.mk w') δu.1 := by
          have hc₂_d : discInnerInt L (-(c₂ • δu.1)) δu.1 := by
            rw [discInnerInt_neg_left hint]
            by_cases h : discInnerInt L γw δv.1
            · simp only [c₂, h, ↓reduceIte, zero_zsmul]; exact discInnerInt_zero_left hint _
            · simp [c₂, h, huu_d]
          rw [hw'_mk, sub_eq_add_neg, sub_eq_add_neg, discInnerInt_add_left_of_right hint hc₂_d]
          by_cases h : discInnerInt L γw δu.1
          · simp [c₁, h]
          · simp only [c₁, h, ↓reduceIte, one_zsmul]
            rw [discInnerInt_add_left_of_not hint hnorm hwH (H.neg_mem hv_mem) hu_mem]
            · exact h
            · rwa [discInnerInt_neg_left hint]
        have hw'v : discInnerInt L (Submodule.Quotient.mk w') δv.1 := by
          have hc₁_d : discInnerInt L (-(c₁ • δv.1)) δv.1 := by
            rw [discInnerInt_neg_left hint]
            by_cases h : discInnerInt L γw δu.1
            · simp only [c₁, h, ↓reduceIte, zero_zsmul]; exact discInnerInt_zero_left hint _
            · simp [c₁, h, hvv_d]
          rw [hw'_mk, sub_eq_add_neg, sub_eq_add_neg, add_right_comm,
            discInnerInt_add_left_of_right hint hc₁_d]
          by_cases h : discInnerInt L γw δv.1
          · simp [c₂, h]
          · simp only [c₂, h, ↓reduceIte, one_zsmul]
            rw [discInnerInt_add_left_of_not hint hnorm hwH (H.neg_mem hu_mem) hv_mem]
            · exact h
            · rwa [discInnerInt_neg_left hint]
        refine ⟨w', ⟨hw'_mem, hw'u, hw'v⟩, ?_⟩
        intro haw'_int
        apply haw_not
        have haw'_d : discInnerInt L γa (γw - c₁ • δv.1 - c₂ • δu.1) :=
          hw'_mk ▸ (discInnerInt_mk_iff hint a w').mpr haw'_int
        rw [discInnerInt_comm, sub_eq_add_neg, sub_eq_add_neg] at haw'_d
        have h1 : discInnerInt L (-(c₂ • δu.1)) γa := by
          rw [discInnerInt_neg_left hint, discInnerInt_comm]
          rcases eq_or_ne c₂ 0 with hc₂ | hc₂
          · simp only [hc₂, zero_zsmul]; rw [discInnerInt_comm]; exact discInnerInt_zero_left hint _
          · have hc₂1 : c₂ = 1 := by dsimp [c₂] at hc₂ ⊢; split_ifs at hc₂ ⊢ <;> omega
            simpa [hc₂1] using haK.2.1
        have h2 : discInnerInt L (-(c₁ • δv.1)) γa := by
          rw [discInnerInt_neg_left hint, discInnerInt_comm]
          rcases eq_or_ne c₁ 0 with hc₁ | hc₁
          · simp only [hc₁, zero_zsmul]; rw [discInnerInt_comm]; exact discInnerInt_zero_left hint _
          · have hc₁1 : c₁ = 1 := by dsimp [c₁] at hc₁ ⊢; split_ifs at hc₁ ⊢ <;> omega
            simpa [hc₁1] using haK.2.2
        rw [discInnerInt_add_left_of_right hint h1] at haw'_d
        rw [discInnerInt_add_left_of_right hint h2] at haw'_d
        rw [discInnerInt_comm] at haw'_d
        exact (discInnerInt_mk_iff hint a w).mp haw'_d
      obtain ⟨s', hs'⟩ := ih (Nat.card K₁) hK₁_lt K₁ rfl hnd_K₁ fun w hw ↦ hnorm w (hK₁_le hw)
      exact ⟨s' + 1, by rw [hcard_H, hs', pow_succ']⟩

/-! ### Primary product decomposition of normalized Gauss sums (eq. (2.3)) -/

theorem sylowSubgroup_finite {G : Type*} [AddCommGroup G] (H : AddSubgroup G) [Finite H]
    (p : ℕ) : Finite (sylowSubgroup H p) :=
  Finite.of_injective (fun x : sylowSubgroup H p ↦ (⟨x.1, x.2.1⟩ : H))
    (by rintro ⟨x, hx⟩ ⟨y, hy⟩ h; exact Subtype.ext (Subtype.mk.inj h))

/-- For a prime `p` not dividing `|H|`, the `p`-Sylow subgroup `Syl_p(H)` is trivial and its
normalized Gauss sum is `1`. -/
theorem gaussSumSubgroup_sylowSubgroup_eq_one_of_not_dvd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) (hL : ZLattice.IsEven L)
    (H : AddSubgroup (ZLattice.DiscriminantGroup L)) [Finite H]
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ Nat.card H) :
    @gaussSumSubgroup _ _ _ L hL (sylowSubgroup H p) (sylowSubgroup_finite H p) = 1 := by
  have := subsingleton_sylowSubgroup_of_not_dvd H hp hndvd
  exact @gaussSumSubgroup_eq_one_of_subsingleton _ _ _ L hL
    (sylowSubgroup H p) (sylowSubgroup_finite H p) _

private noncomputable abbrev discOut {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} (γ : ZLattice.DiscriminantGroup L) : ZLattice.dual L :=
  Quot.out γ

private theorem inner_out_sum_mem_int_of_mem_sylowSubgroup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (hL : ZLattice.IsIntegral L)
    (H : AddSubgroup (ZLattice.DiscriminantGroup L))
    {r : ℕ} (hr : r.Prime) {δ : ZLattice.DiscriminantGroup L} (hδ : δ ∈ sylowSubgroup H r)
    {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hpr : ∀ i ∈ s, r ≠ p i)
    (γ : ι → ZLattice.DiscriminantGroup L)
    (hγ : ∀ i ∈ s, γ i ∈ sylowSubgroup H (p i)) :
    ∃ k : ℤ, ⟪(discOut δ : E), (discOut (∑ i ∈ s, γ i) : E)⟫ = k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (inner_mem_int_iff_of_mk_eq hL rfl (Quot.out_eq (0 : ZLattice.DiscriminantGroup L))).mpr
      ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨k₁, hk₁⟩ := inner_mem_int_of_mem_sylowSubgroup hL H hr
      (hp a (Finset.mem_insert_self a s)) (hpr a (Finset.mem_insert_self a s))
      ((Quot.out_eq δ).symm ▸ hδ)
      ((Quot.out_eq (γ a)).symm ▸ hγ a (Finset.mem_insert_self a s))
    obtain ⟨k₂, hk₂⟩ := ih
      (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hpr i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hγ i (Finset.mem_insert_of_mem hi))
    have hq_sum : (Submodule.Quotient.mk (discOut (∑ i ∈ s, γ i)) :
        ZLattice.DiscriminantGroup L) = ∑ i ∈ s, γ i :=
      Quot.out_eq _
    have hmk : (Submodule.Quotient.mk (discOut (γ a) + discOut (∑ i ∈ s, γ i)) :
        ZLattice.DiscriminantGroup L) = γ a + ∑ i ∈ s, γ i := by
      rw [Submodule.Quotient.mk_add]
      exact congrArg₂ (· + ·) (Quot.out_eq (γ a)) hq_sum
    have hq_all : (Submodule.Quotient.mk (discOut (γ a + ∑ i ∈ s, γ i)) :
        ZLattice.DiscriminantGroup L) = γ a + ∑ i ∈ s, γ i :=
      Quot.out_eq _
    refine (inner_mem_int_iff_of_mk_eq hL rfl (hq_all.trans hmk.symm)).mpr ⟨k₁ + k₂, ?_⟩
    rw [Submodule.coe_add, inner_add_right, hk₁, hk₂]; push_cast; ring

private theorem cexp_pi_mul_I_norm_sq_sum_of_mem_sylowSubgroup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (hL : ZLattice.IsEven L)
    (H : AddSubgroup (ZLattice.DiscriminantGroup L))
    {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime)
    (hinj : Set.InjOn p s)
    (γ : ι → ZLattice.DiscriminantGroup L)
    (hγ : ∀ i ∈ s, γ i ∈ sylowSubgroup H (p i)) :
    Complex.exp (Real.pi * Complex.I *
        ((‖(discOut (∑ i ∈ s, γ i) : E)‖ ^ 2 : ℝ) : ℂ)) =
      ∏ i ∈ s, Complex.exp (Real.pi * Complex.I *
        ((‖(discOut (γ i) : E)‖ ^ 2 : ℝ) : ℂ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hz : (Submodule.Quotient.mk (0 : ZLattice.dual L) : ZLattice.DiscriminantGroup L) = 0 :=
      rfl
    rw [Finset.sum_empty, ← cexp_pi_mul_I_norm_sq_eq_of_mk_eq hL hz]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha_prime : (p a).Prime := hp a (Finset.mem_insert_self a s)
    have ha_mem : γ a ∈ sylowSubgroup H (p a) := hγ a (Finset.mem_insert_self a s)
    have hpr : ∀ i ∈ s, p a ≠ p i := fun i hi hpi ↦
      ha (hinj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) hpi.symm ▸ hi)
    obtain ⟨k, hk⟩ := inner_out_sum_mem_int_of_mem_sylowSubgroup hL.isIntegral H ha_prime ha_mem
      s p (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)) hpr γ
      (fun i hi ↦ hγ i (Finset.mem_insert_of_mem hi))
    have hq_sum : (Submodule.Quotient.mk (discOut (∑ i ∈ s, γ i)) :
        ZLattice.DiscriminantGroup L) = ∑ i ∈ s, γ i :=
      Quot.out_eq _
    have hvw : (Submodule.Quotient.mk (discOut (γ a) + discOut (∑ i ∈ s, γ i)) :
        ZLattice.DiscriminantGroup L) = γ a + ∑ i ∈ s, γ i := by
      rw [Submodule.Quotient.mk_add]
      exact congrArg₂ (· + ·) (Quot.out_eq (γ a)) hq_sum
    rw [← cexp_pi_mul_I_norm_sq_eq_of_mk_eq hL hvw, Submodule.coe_add, norm_add_sq_real, hk]
    have hexp :
        Real.pi * Complex.I *
            (((‖(discOut (γ a) : E)‖ ^ 2 + 2 * (k : ℝ) +
              ‖(discOut (∑ i ∈ s, γ i) : E)‖ ^ 2 : ℝ)) : ℂ) =
          Real.pi * Complex.I * ((‖(discOut (γ a) : E)‖ ^ 2 : ℝ) : ℂ) +
            Real.pi * Complex.I * ((‖(discOut (∑ i ∈ s, γ i) : E)‖ ^ 2 : ℝ) : ℂ) +
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
        (hinj.mono (Finset.subset_insert a s))
        (fun i hi ↦ hγ i (Finset.mem_insert_of_mem hi))]

/-- **Primary product formula** (`\label{eq:gauss-primary-product}`, eq. (2.3)). For an even
lattice `L` and a finite subgroup `H ≤ L^∨ / L`, the normalized Gauss sum factors as the product
over primes `p ∣ |H|` of the normalized Gauss sums of its Sylow `p`-subgroups. -/
theorem gaussSumSubgroup_eq_prod_sylowSubgroup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) (hL : ZLattice.IsEven L)
    (H : AddSubgroup (ZLattice.DiscriminantGroup L)) [Finite H] :
    gaussSumSubgroup L hL H =
      ∏ p ∈ (Nat.card H).primeFactors,
        @gaussSumSubgroup _ _ _ L hL (sylowSubgroup H p) (sylowSubgroup_finite H p) := by
  classical
  let _ := Fintype.ofFinite H
  let _ : ∀ p : ℕ, Fintype (sylowSubgroup H p) := fun p ↦
    @Fintype.ofFinite _ (sylowSubgroup_finite H p)
  let P := (Nat.card H).primeFactors
  let e : (∀ p : P, sylowSubgroup H p.1) ≃+ H :=
    (AddEquiv.piCongrRight fun p : P ↦ sylowSubgroupEquivPrimaryComponent H p.1).trans
      (TauCeti.AddCommGroup.primaryDecomposition H)
  have he_coe (x : ∀ p : P, sylowSubgroup H p.1) :
      ((e x : H) : ZLattice.DiscriminantGroup L) =
        ∑ p : P, (x p : ZLattice.DiscriminantGroup L) := by
    have h1 : e x = ∑ p : P, (sylowSubgroupEquivPrimaryComponent H p.1 (x p) : H) :=
      TauCeti.AddCommGroup.primaryDecomposition_apply H _
    simpa [sylowSubgroupEquivPrimaryComponent] using congrArg Subtype.val h1
  have hcard_prod :
      Nat.card H = ∏ p : P, Nat.card (sylowSubgroup H p.1) := by
    rw [Nat.card_congr e.symm.toEquiv, Nat.card_pi]
  have hsqrt_prod :
      ((Real.sqrt (Nat.card H) : ℝ) : ℂ)⁻¹ =
        ∏ p ∈ P, ((Real.sqrt (Nat.card (sylowSubgroup H p)) : ℝ) : ℂ)⁻¹ := by
    rw [hcard_prod, Nat.cast_prod, Real.sqrt_prod _ (fun _ _ ↦ Nat.cast_nonneg _),
      Complex.ofReal_prod, Finset.prod_inv_distrib]
    exact congrArg Inv.inv
      (Finset.prod_finset_coe (fun p ↦ ((Real.sqrt (Nat.card (sylowSubgroup H p)) : ℝ) : ℂ)) P)
  let f : ZLattice.DiscriminantGroup L → ℂ := fun γ ↦
    Complex.exp (Real.pi * Complex.I *
      ((‖((Quot.out γ : ZLattice.dual L) : E)‖ ^ 2 : ℝ) : ℂ))
  have hsum_prod :
      (∑ γ : H, f γ) = ∏ p ∈ P, ∑ y : sylowSubgroup H p, f y := by
    rw [← Fintype.sum_equiv e.toEquiv (fun x ↦ f (e x)) (fun γ ↦ f γ) (fun _ ↦ rfl)]
    have hterm (x : ∀ p : P, sylowSubgroup H p.1) :
        f (e x) = ∏ p : P, f (x p) := by
      dsimp [f]
      rw [he_coe]
      exact cexp_pi_mul_I_norm_sq_sum_of_mem_sylowSubgroup hL H Finset.univ Subtype.val
        (fun p _ ↦ Nat.prime_of_mem_primeFactors p.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p ↦ (x p : ZLattice.DiscriminantGroup L))
        (fun p _ ↦ (x p).2)
    simp_rw [hterm]
    rw [← Fintype.prod_sum fun (p : P) (y : sylowSubgroup H p.1) ↦ f y]
    exact Finset.prod_finset_coe (fun p ↦ ∑ y : sylowSubgroup H p, f y) P
  rw [gaussSumSubgroup, hsqrt_prod, hsum_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  dsimp [gaussSumSubgroup]

/-! ### Milgram–Braun formula for the full discriminant group (eq. (2.4)) -/

/-- **Milgram–Braun formula** (`\label{eq:milgram}`, eq. (2.4)). For an even full lattice `L` of
rank `n = Module.finrank ℝ E`, `G_L(L^∨ / L) = exp(2π i n / 8)`. -/
theorem gaussSumSubgroup_top_eq_exp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.IsEven L) :
    @gaussSumSubgroup _ _ _ L hL ⊤
        (@Finite.of_equiv _ _ hL.isIntegral.finite_discriminantGroup
          (AddSubgroup.topEquiv (G := ZLattice.DiscriminantGroup L)).toEquiv.symm) =
      Complex.exp (2 * Real.pi * Complex.I * ((Module.finrank ℝ E : ℝ) / 8)) := by
  have := hL.isIntegral.finite_discriminantGroup
  let R := ZLattice.ratModel hL.isIntegral
  have hR_even : R.IsEven := (ZLattice.isEven_ratModel_iff hL.isIntegral).mpr hL
  have hR_nd : R.IsNondegenerate := ZLattice.instIsNondegenerateRatModel hL.isIntegral
  let M := R.discriminantQuadraticModule hR_even
  have hM_nd : M.IsNondegenerate :=
    TauCeti.IntegralLattice.isNondegenerate_discriminantQuadraticModule R hR_even
  rw [gaussSumSubgroup_top L hL, hM_nd.gaussSum_eq]
  have hcard_eq : Nat.card M = Nat.card (ZLattice.DiscriminantGroup L) :=
    Nat.card_congr (ZLattice.ratModelDiscriminantGroupEquiv hL.isIntegral).toEquiv.symm
  have hsqrt_ne : ((Real.sqrt (Nat.card (ZLattice.DiscriminantGroup L)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
  rw [hcard_eq, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
  have hsign : M.gaussSign = (Module.finrank ℝ E : ZMod 8) := by
    rw [TauCeti.IntegralLattice.gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg
      R hR_even]
    have hsig := (ZLattice.isPosDef_ratModel hL.isIntegral).signature_eq
    have hfinrank : Module.finrank ℤ R = Module.finrank ℝ E :=
      ZLattice.finrank_ratModel hL.isIntegral
    have hsig_pos : R.sigPos = Module.finrank ℝ E := by
      have h1 := congrArg Prod.fst hsig
      simpa [TauCeti.IntegralLattice.signature, hfinrank] using h1
    have hsig_neg : R.sigNeg = 0 := by
      have h2 := congrArg (fun s : ℕ × ℕ × ℕ ↦ s.2.2) hsig
      simpa [TauCeti.IntegralLattice.signature] using h2
    rw [hsig_pos, hsig_neg, Nat.cast_zero, sub_zero]
  rw [hsign, ZMod.toRatAddCircle_natCast, TauCeti.expCircle_coe]
  congr 1
  push_cast
  ring

/-! ### Lemma 2.4: Reality of `G_L(H)` for `|H| = p ^ k` with `p ≡ 1 (mod 4)` -/

private theorem zmod_factorial_two_mul_eq {p m : ℕ} (hp : p = 2 * m + 1) :
    (((2 * m).factorial : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ m * ((m.factorial : ℕ) : ZMod p) ^ 2 := by
  have hprod : ∀ k : ℕ, k ≤ m →
      (((2 * m).factorial : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ k * (((2 * m - k).factorial : ℕ) : ZMod p) *
          ((k.factorial : ℕ) : ZMod p) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk), Nat.factorial_succ k]
      have hsub : 2 * m - k = (2 * m - (k + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ (2 * m - (k + 1))]
      have hneg : (((2 * m - (k + 1) + 1 : ℕ)) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
        have hsum : (2 * m - (k + 1) + 1) + (k + 1) = p := by omega
        have hcast : (((2 * m - (k + 1) + 1) + (k + 1) : ℕ) : ZMod p) = (p : ZMod p) :=
          congrArg Nat.cast hsum
        rw [Nat.cast_add, ZMod.natCast_self] at hcast
        exact eq_neg_of_add_eq_zero_left hcast
      rw [Nat.cast_mul, hneg]
      push_cast
      rw [pow_succ]
      ring
  have h := hprod m le_rfl
  have hmm : 2 * m - m = m := by omega
  rw [hmm] at h
  rw [h]
  ring

private theorem exists_sq_modEq_neg_one_prime_pow {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∀ n : ℕ, 1 ≤ n → ∃ u : ℤ, u ^ 2 ≡ -1 [ZMOD (p : ℤ) ^ n] ∧ ¬ ((p : ℤ) ∣ u) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp5 : 5 ≤ p := by omega
  obtain ⟨q, hq⟩ : ∃ q : ℕ, p = 4 * q + 1 := ⟨p / 4, by omega⟩
  let m := 2 * q
  have hpm : p = 2 * m + 1 := by omega
  have hm_even : Even m := ⟨q, by omega⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨(m.factorial : ℤ), ?_, ?_⟩
    · rw [pow_one, ← ZMod.intCast_eq_intCast_iff]
      have hwilson := ZMod.wilsons_lemma (p := p)
      have hp1 : p - 1 = 2 * m := by omega
      rw [hp1, zmod_factorial_two_mul_eq hpm, hm_even.neg_one_pow, one_mul] at hwilson
      push_cast
      exact hwilson
    · intro hdvd
      have hz : (((m.factorial : ℤ)) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      have hwilson := ZMod.wilsons_lemma (p := p)
      have hp1 : p - 1 = 2 * m := by omega
      rw [hp1, zmod_factorial_two_mul_eq hpm, hm_even.neg_one_pow, one_mul] at hwilson
      have hz' : ((m.factorial : ℕ) : ZMod p) = 0 := by simpa using hz
      rw [hz', sq, mul_zero] at hwilson
      have h10 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hwilson
      exact one_ne_zero h10
  | succ k hk ih =>
    obtain ⟨u, hu_mod, hu_ndvd⟩ := ih
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hu_mod.symm
    have hu_sq : u ^ 2 + 1 = c * (p : ℤ) ^ k := by linarith
    have hu_ne_zmod : (u : ZMod p) ≠ 0 :=
      fun h0 ↦ hu_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    have h2_ne_zmod : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h0' : ((2 : ℤ) : ZMod p) = 0 := by simpa using h0
      have hd2 : p ∣ 2 := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0')
      have hle := Nat.le_of_dvd (by norm_num) hd2
      omega
    have h2u_ne : (2 * (u : ZMod p)) ≠ 0 := mul_ne_zero h2_ne_zmod hu_ne_zmod
    let r : ℤ := ZMod.val (-(c : ZMod p) * (2 * (u : ZMod p))⁻¹)
    have hr_zmod : ((c + 2 * u * r : ℤ) : ZMod p) = 0 := by
      push_cast
      have hval : ((r : ℤ) : ZMod p) = -(c : ZMod p) * (2 * (u : ZMod p))⁻¹ := by
        simp [r]
      rw [hval]
      calc
        (c : ZMod p) + 2 * (u : ZMod p) * (-(c : ZMod p) * (2 * (u : ZMod p))⁻¹)
            = (c : ZMod p) - (c : ZMod p) * ((2 * (u : ZMod p)) * (2 * (u : ZMod p))⁻¹) := by ring
        _ = (c : ZMod p) - (c : ZMod p) * 1 := by rw [mul_inv_cancel₀ h2u_ne]
        _ = 0 := by rw [mul_one, sub_self]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr_zmod
    let u' : ℤ := u + r * (p : ℤ) ^ k
    refine ⟨u', ?_, ?_⟩
    · rw [Int.modEq_iff_dvd]
      refine ⟨-(t + r ^ 2 * (p : ℤ) ^ (k - 1)), ?_⟩
      have h2k : 2 * k = (k + 1) + (k - 1) := by
        calc
          2 * k = k + k := two_mul k
          _ = (k - 1 + 1) + k := by rw [Nat.sub_add_cancel hk]
          _ = (k + 1) + (k - 1) := by ring
      have hpow : (p : ℤ) ^ (2 * k) = (p : ℤ) ^ (k + 1) * (p : ℤ) ^ (k - 1) := by
        rw [h2k, pow_add]
      calc
        -1 - u' ^ 2 = -((u ^ 2 + 1) + 2 * u * r * (p : ℤ) ^ k + r ^ 2 * (p : ℤ) ^ (2 * k)) := by
          dsimp [u']; ring
        _ = -((c + 2 * u * r) * (p : ℤ) ^ k + r ^ 2 * (p : ℤ) ^ (2 * k)) := by rw [hu_sq]; ring
        _ = -(((p : ℤ) * t) * (p : ℤ) ^ k + r ^ 2 * ((p : ℤ) ^ (k + 1) * (p : ℤ) ^ (k - 1))) := by
          rw [ht, hpow]
        _ = (p : ℤ) ^ (k + 1) * -(t + r ^ 2 * (p : ℤ) ^ (k - 1)) := by rw [pow_succ']; ring
    · intro hdvd'
      apply hu_ndvd
      have hdvd_term : (p : ℤ) ∣ r * (p : ℤ) ^ k :=
        dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (Nat.ne_of_gt hk)) r
      have hsub : u = u' - r * (p : ℤ) ^ k := by dsimp [u']; ring
      rw [hsub]
      exact dvd_sub hdvd' hdvd_term

/-- **Lemma 2.4** (`\label{lem:real-gauss}`). If `L` is an even lattice, `p` is a prime with
`p ≡ 1 (mod 4)`, and `H ≤ L^∨ / L` is a finite subgroup of order `p ^ k`, then `G_L(H)` is real. -/
theorem gaussSumSubgroup_im_eq_zero_of_prime_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) (hL : ZLattice.IsEven L)
    {p k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (H : AddSubgroup (ZLattice.DiscriminantGroup L)) [Finite H]
    (hcard : Nat.card H = p ^ k) :
    (gaussSumSubgroup L hL H).im = 0 := by
  let _ := Fintype.ofFinite H
  let a := k + 1
  obtain ⟨u, hu_mod, hu_ndvd⟩ := exists_sq_modEq_neg_one_prime_pow hp hp4 (2 * a) (by omega)
  have hpa_kill : ∀ γ : H, (p ^ a) • (γ : ZLattice.DiscriminantGroup L) = 0 := by
    intro γ
    have hkill : (p ^ k) • (γ : ZLattice.DiscriminantGroup L) = 0 := by
      rw [← hcard]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := γ))
    have hpa_eq : p ^ a = p * p ^ k := by dsimp [a]; rw [pow_succ']
    rw [hpa_eq, mul_smul, hkill, smul_zero]
  have hcop_nat : Nat.Coprime p u.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ hu_ndvd (Int.natCast_dvd.mpr h)
  have hcop : IsCoprime u ((p : ℤ) ^ a) :=
    (Int.isCoprime_iff_nat_coprime.mpr hcop_nat.symm).pow_right
  obtain ⟨b, r, hbr⟩ := hcop
  let f : H ≃ H :=
    { toFun := fun γ ↦ u • γ
      invFun := fun γ ↦ b • γ
      left_inv := fun γ ↦ by
        apply Subtype.ext
        change b • (u • (γ : ZLattice.DiscriminantGroup L)) = _
        rw [← mul_smul]
        have hbu : b * u = 1 - r * (p : ℤ) ^ a := by linarith
        rw [hbu, sub_smul, one_smul, mul_smul, ← Nat.cast_pow, natCast_zsmul, hpa_kill,
          smul_zero, sub_zero]
      right_inv := fun γ ↦ by
        apply Subtype.ext
        change u • (b • (γ : ZLattice.DiscriminantGroup L)) = _
        rw [← mul_smul]
        have hub : u * b = 1 - r * (p : ℤ) ^ a := by linarith
        rw [hub, sub_smul, one_smul, mul_smul, ← Nat.cast_pow, natCast_zsmul, hpa_kill,
          smul_zero, sub_zero] }
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hu_mod.symm
  have hu_sq : u ^ 2 + 1 = (p : ℤ) ^ (2 * a) * m := by linarith
  have hterm_conj (γ : H) :
      Complex.exp (Real.pi * Complex.I *
        ((‖((Quot.out ((f γ : H) : ZLattice.DiscriminantGroup L) : ZLattice.dual L) : E)‖ ^ 2 :
          ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.exp (Real.pi * Complex.I *
        ((‖((Quot.out (γ : ZLattice.DiscriminantGroup L) : ZLattice.dual L) : E)‖ ^ 2 :
          ℝ) : ℂ))) := by
    let v : ZLattice.dual L := Quot.out (γ : ZLattice.DiscriminantGroup L)
    have hv_eq : (Submodule.Quotient.mk v : ZLattice.DiscriminantGroup L) =
        (γ : ZLattice.DiscriminantGroup L) :=
      Quot.out_eq (γ : ZLattice.DiscriminantGroup L)
    have hmk_uv : (Submodule.Quotient.mk (u • v) : ZLattice.DiscriminantGroup L) =
        ((f γ : H) : ZLattice.DiscriminantGroup L) := by
      rw [Submodule.Quotient.mk_smul, hv_eq]; rfl
    rw [← cexp_pi_mul_I_norm_sq_eq_of_mk_eq hL hmk_uv]
    have hpa_v : (p ^ a) • (v : E) ∈ L := by
      have h0 : (Submodule.Quotient.mk ((p ^ a) • v) : ZLattice.DiscriminantGroup L) = 0 := by
        rw [Submodule.Quotient.mk_smul, hv_eq]
        exact hpa_kill γ
      exact (ZLattice.discriminantGroup_mk_eq_zero_iff ((p ^ a) • v)).mp h0
    obtain ⟨n, hn⟩ := ZLattice.isEven_iff.mp hL _ hpa_v
    rw [← Nat.cast_smul_eq_nsmul ℝ (p ^ a) (v : E), norm_smul, Real.norm_natCast,
      mul_pow, ← Nat.cast_pow, ← pow_mul, mul_comm a 2] at hn
    have hnorm_uv : ‖((u • v : ZLattice.dual L) : E)‖ ^ 2 =
        ((m * n : ℤ) : ℝ) * 2 - ‖(v : E)‖ ^ 2 := by
      have huv_coe : ((u • v : ZLattice.dual L) : E) = (u : ℝ) • (v : E) :=
        (Int.cast_smul_eq_zsmul ℝ u (v : E)).symm
      rw [huv_coe, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hu_real : ((u : ℝ) ^ 2) = (p : ℝ) ^ (2 * a) * (m : ℝ) - 1 := by
        have : ((u ^ 2 + 1 : ℤ) : ℝ) = (((p : ℤ) ^ (2 * a) * m : ℤ) : ℝ) :=
          congrArg Int.cast hu_sq
        push_cast at this; linarith
      rw [hu_real]; push_cast at hn ⊢
      calc
        ((p : ℝ) ^ (2 * a) * (m : ℝ) - 1) * ‖(v : E)‖ ^ 2
            = (m : ℝ) * ((p : ℝ) ^ (2 * a) * ‖(v : E)‖ ^ 2) - ‖(v : E)‖ ^ 2 := by ring
        _ = (m : ℝ) * (2 * (n : ℝ)) - ‖(v : E)‖ ^ 2 := by rw [hn]
        _ = (m : ℝ) * (n : ℝ) * 2 - ‖(v : E)‖ ^ 2 := by ring
    rw [hnorm_uv, ← Complex.exp_conj]
    have hexp :
        Real.pi * Complex.I * ((((m * n : ℤ) : ℝ) * 2 - ‖(v : E)‖ ^ 2 : ℝ) : ℂ) =
          ((m * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            starRingEnd ℂ (Real.pi * Complex.I * ((‖(v : E)‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hconj : starRingEnd ℂ (gaussSumSubgroup L hL H) = gaussSumSubgroup L hL H := by
    rw [gaussSumSubgroup, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
    congr 1
    simp_rw [← hterm_conj]
    exact Fintype.sum_equiv f _ _ (fun _ ↦ rfl)
  exact Complex.conj_eq_iff_im.mp hconj

end Papers.arxiv_2609_36725
