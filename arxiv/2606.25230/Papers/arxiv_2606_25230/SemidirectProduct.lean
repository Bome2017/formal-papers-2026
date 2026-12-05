module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Classifying Groups of
   Certain Orders", arXiv:2606.25230 (v1), https://arxiv.org/abs/2606.25230. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.GroupEnumeration
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Data.ZMod.Aut
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Semidirect Products and Groups of Order `p * q`

This module formalizes the semidirect product constructions, automorphism computations, complement
characterization, classification of groups of order `p * q`, and non-uniqueness criterion for
squarefree orders from *Classifying Groups of Certain Orders* by Shihan Kanungo
(`arXiv:2606.25230v1`). All proofs hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `card_semidirectProduct`, `semidirectProduct_one_left`, `semidirectProduct_one_right`,
  `semidirectProduct_mul_left`, `semidirectProduct_mul_right`, `semidirectProduct_inv_left`,
  `semidirectProduct_inv_right`, `semidirectProductOneMulEquivProd`: cardinality, coordinate
  operations, and trivial-action direct product equivalence for `H ⋊[ψ] K`.
- `mulAutZModMulEquivUnits`, `isMulCommutative_mulAut_zmod`, `card_mulAut_zmod`: isomorphism
  `MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ`, commutativity, and totient cardinality.
- `nonempty_semidirectProduct_of_normal_inf_eq_bot`: internal semidirect product recognition for a
  normal subgroup `H` and a complement `K` with `H ⊓ K = ⊥` and
  `Nat.card G = Nat.card H * Nat.card K`.
- `exists_nontrivial_semidirectProduct_zmod_of_dvd_sub_one`,
  `forall_semidirectProduct_zmod_eq_one_of_lt`,
  `exists_semidirectProduct_zmod_of_card_eq_prime_mul_prime`,
  `nonempty_mulEquiv_semidirectProduct_of_ne_one`, `numGroups_six`, `numGroups_twenty_one`,
  `numGroups_prime_mul_prime_of_dvd_sub_one`, `numGroups_prime_mul_prime_of_not_dvd`:
  classification and enumeration of groups of order `p * q` for distinct primes `p, q`.
- `one_lt_numGroups_of_squarefree_dvd_sub_one`,
  `erratum_reversed_semidirectProduct_isMulCommutative`: non-uniqueness `1 < Group.numGroups n`
  whenever a positive squarefree integer `n` has prime divisors `p, q` with `p ∣ q - 1`, and
  commutativity of the reversed semidirect product `Multiplicative (ZMod p) ⋊[ψ]
  Multiplicative (ZMod q)`.

## Source correspondence

- `groups.tex` Section 1 (`groups.tex`, line 308: `f(6) = 2`) and
  Section 2 (`\section{The Semidirect Product}`, lines 323–385): semidirect product operations,
  trivial-action direct product remark, Propositions 3–5, Example 3, and Lemma 1 (`f(21) = 2`).

## Formalization notes

- Section 2, proof of Proposition 5 (`groups.tex`, line 382) writes
  `\mathbb{Z}/p\mathbb{Z} \rtimes_\psi \mathbb{Z}/q\mathbb{Z}` when `p \mid (q - 1)`, reversing
  the normal and acting factors; every homomorphism
  `ψ : Multiplicative (ZMod q) →* MulAut (Multiplicative (ZMod p))` is trivial so the reversed
  product is abelian (`erratum_reversed_semidirectProduct_isMulCommutative`), while the nontrivial
  semidirect product is `Multiplicative (ZMod q) ⋊[ψ] Multiplicative (ZMod p)`.
-/

public section

universe u v

namespace Papers.arxiv_2606_25230

open scoped SemidirectProduct

/-- Transfer `IsMulCommutative` backwards along a multiplicative equivalence. -/
private lemma isMulCommutative_of_mulEquiv {G H : Type*} [Mul G] [Mul H]
    (e : G ≃* H) [hH : IsMulCommutative H] :
    IsMulCommutative G :=
  ⟨⟨fun a b ↦ e.injective (by simp [hH.is_comm.comm])⟩⟩

/-! ### Basic Identities for Semidirect Products -/

/-- The cardinality of a semidirect product `H ⋊[ψ] K` is `Nat.card K * Nat.card H`. -/
theorem card_semidirectProduct {H : Type u} {K : Type v} [Group H] [Group K]
    (ψ : K →* MulAut H) :
    Nat.card (H ⋊[ψ] K) = Nat.card K * Nat.card H := by
  rw [SemidirectProduct.card, mul_comm]

/-- The first coordinate of the identity in `H ⋊[ψ] K` is `1`. -/
theorem semidirectProduct_one_left {H : Type u} {K : Type v} [Group H] [Group K]
    {ψ : K →* MulAut H} :
    (1 : H ⋊[ψ] K).left = 1 :=
  SemidirectProduct.one_left

/-- The second coordinate of the identity in `H ⋊[ψ] K` is `1`. -/
theorem semidirectProduct_one_right {H : Type u} {K : Type v} [Group H] [Group K]
    {ψ : K →* MulAut H} :
    (1 : H ⋊[ψ] K).right = 1 :=
  SemidirectProduct.one_right

/-- The first coordinate of a product `x * y` in `H ⋊[ψ] K` is `x.left * ψ x.right y.left`. -/
theorem semidirectProduct_mul_left {H : Type u} {K : Type v} [Group H] [Group K]
    {ψ : K →* MulAut H} (x y : H ⋊[ψ] K) :
    (x * y).left = x.left * ψ x.right y.left :=
  SemidirectProduct.mul_left x y

/-- The second coordinate of a product `x * y` in `H ⋊[ψ] K` is `x.right * y.right`. -/
theorem semidirectProduct_mul_right {H : Type u} {K : Type v} [Group H] [Group K]
    {ψ : K →* MulAut H} (x y : H ⋊[ψ] K) :
    (x * y).right = x.right * y.right :=
  SemidirectProduct.mul_right x y

/-- The first coordinate of an inverse `x⁻¹` in `H ⋊[ψ] K` is `ψ x.right⁻¹ x.left⁻¹`. -/
theorem semidirectProduct_inv_left {H : Type u} {K : Type v} [Group H] [Group K]
    {ψ : K →* MulAut H} (x : H ⋊[ψ] K) :
    x⁻¹.left = ψ x.right⁻¹ x.left⁻¹ :=
  SemidirectProduct.inv_left x

/-- The second coordinate of an inverse `x⁻¹` in `H ⋊[ψ] K` is `x.right⁻¹`. -/
theorem semidirectProduct_inv_right {H : Type u} {K : Type v} [Group H] [Group K]
    {ψ : K →* MulAut H} (x : H ⋊[ψ] K) :
    x⁻¹.right = x.right⁻¹ :=
  SemidirectProduct.inv_right x

/-- A semidirect product with trivial action `ψ = 1` is isomorphic to the direct product
`H × K`. -/
@[expose] def semidirectProductOneMulEquivProd (H : Type u) (K : Type v) [Group H] [Group K] :
    (H ⋊[(1 : K →* MulAut H)] K) ≃* H × K :=
  SemidirectProduct.mulEquivProd

/-- The isomorphism `semidirectProductOneMulEquivProd` acts as `(x.left, x.right)`. -/
@[simp]
theorem semidirectProductOneMulEquivProd_apply {H : Type u} {K : Type v} [Group H] [Group K]
    (x : H ⋊[(1 : K →* MulAut H)] K) :
    semidirectProductOneMulEquivProd H K x = (x.left, x.right) :=
  rfl

/-- Any semidirect product `H ⋊[ψ] K` whose action homomorphism `ψ` is trivial is isomorphic to
the direct product `H × K`. -/
theorem nonempty_mulEquiv_prod_of_eq_one {H : Type u} {K : Type v} [Group H] [Group K]
    {ψ : K →* MulAut H} (hψ : ψ = 1) :
    Nonempty ((H ⋊[ψ] K) ≃* H × K) := by
  subst hψ
  exact ⟨semidirectProductOneMulEquivProd H K⟩

/-! ### Automorphisms of Cyclic Groups `ℤ / nℤ` -/

/-- Every automorphism of `Multiplicative (ZMod n)` scales additive elements by the image of `1`. -/
private lemma mulAut_zmod_apply_ofAdd (n : ℕ) (f : MulAut (Multiplicative (ZMod n))) (a : ZMod n) :
    (f (Multiplicative.ofAdd a)).toAdd = (f (Multiplicative.ofAdd 1)).toAdd * a := by
  have ha : Multiplicative.ofAdd a = (Multiplicative.ofAdd (1 : ZMod n)) ^ (a.cast : ℤ) := by
    rw [← ofAdd_zsmul, zsmul_one, a.intCast_zmod_cast]
  rw [ha, map_zpow, toAdd_zpow, zsmul_eq_mul, a.intCast_zmod_cast, mul_comm]

/-- The automorphism group `MulAut (Multiplicative (ZMod n))` is isomorphic to the unit group
`(ZMod n)ˣ` via `f ↦ (f (Multiplicative.ofAdd 1)).toAdd`. -/
@[expose] def mulAutZModMulEquivUnits (n : ℕ) :
    MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ where
  toFun f :=
    Units.mkOfMulEqOne (f (Multiplicative.ofAdd 1)).toAdd
      (f.symm (Multiplicative.ofAdd 1)).toAdd
      (by
        rw [← mulAut_zmod_apply_ofAdd n f]
        simp)
  invFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((u : ZMod n) * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd ((u⁻¹ : (ZMod n)ˣ) * x.toAdd)
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        simp [← mul_assoc]
      right_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        simp [← mul_assoc]
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        simp [mul_add] }
  left_inv f := by
    refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
    change ((f (Multiplicative.ofAdd 1)).toAdd * x.toAdd) = (f x).toAdd
    have hx : Multiplicative.ofAdd x.toAdd = x := rfl
    rw [← mulAut_zmod_apply_ofAdd n f x.toAdd, hx]
  right_inv u := by
    refine Units.ext ?_
    change (u : ZMod n) * 1 = (u : ZMod n)
    exact mul_one _
  map_mul' f g := by
    refine Units.ext ?_
    change (f (g (Multiplicative.ofAdd 1))).toAdd =
      (f (Multiplicative.ofAdd 1)).toAdd * (g (Multiplicative.ofAdd 1)).toAdd
    have hg : Multiplicative.ofAdd (g (Multiplicative.ofAdd 1)).toAdd =
        g (Multiplicative.ofAdd 1) := rfl
    rw [← mulAut_zmod_apply_ofAdd n f (g (Multiplicative.ofAdd 1)).toAdd, hg]

/-- Evaluation of `mulAutZModMulEquivUnits n` on `f` is `(f (Multiplicative.ofAdd 1)).toAdd`. -/
@[simp]
theorem coe_mulAutZModMulEquivUnits_apply (n : ℕ)
    (f : MulAut (Multiplicative (ZMod n))) :
    (mulAutZModMulEquivUnits n f : ZMod n) = (f (Multiplicative.ofAdd 1)).toAdd :=
  rfl

/-- The inverse of `mulAutZModMulEquivUnits n` sends a unit `u` to multiplication by `u`. -/
@[simp]
theorem mulAutZModMulEquivUnits_symm_apply (n : ℕ) (u : (ZMod n)ˣ) (a : ZMod n) :
    (mulAutZModMulEquivUnits n).symm u (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd ((u : ZMod n) * a) :=
  rfl

/-- The automorphism group `MulAut (Multiplicative (ZMod n))` is abelian. -/
theorem isMulCommutative_mulAut_zmod (n : ℕ) :
    IsMulCommutative (MulAut (Multiplicative (ZMod n))) :=
  isMulCommutative_of_mulEquiv (mulAutZModMulEquivUnits n)

/-- The order of `MulAut (Multiplicative (ZMod n))` is Euler's totient `Nat.totient n`. -/
theorem card_mulAut_zmod (n : ℕ) [NeZero n] :
    Nat.card (MulAut (Multiplicative (ZMod n))) = Nat.totient n := by
  rw [Nat.card_congr (mulAutZModMulEquivUnits n).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-! ### Internal Semidirect Product Recognition -/

/-- If `H` is a normal subgroup of a finite group `G` and `K` is a subgroup with `H ⊓ K = ⊥` and
`Nat.card G = Nat.card H * Nat.card K`, then `G` is isomorphic to an internal semidirect product
`H ⋊[ψ] K`. -/
theorem nonempty_semidirectProduct_of_normal_inf_eq_bot {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) [H.Normal] (hinf : H ⊓ K = ⊥)
    (hcard : Nat.card G = Nat.card H * Nat.card K) :
    ∃ ψ : K →* MulAut H, Nonempty (G ≃* H ⋊[ψ] K) := by
  have hdisj : Disjoint H K := disjoint_iff.mpr hinf
  have hcomp : H.IsComplement' K :=
    Subgroup.isComplement'_of_card_mul_and_disjoint hcard.symm hdisj
  let ψ : K →* MulAut H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  exact ⟨ψ, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩

/-! ### Groups of Order `p * q` -/

/-- Construct a homomorphism `Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q))`
sending `Multiplicative.ofAdd 1` to multiplication by a unit `u : (ZMod q)ˣ` with `u ^ p = 1`. -/
private def zmodSemidirectActionOfPowEqOne {p q : ℕ} [NeZero p]
    (u : (ZMod q)ˣ) (hu : u ^ p = 1) :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)) :=
  (mulAutZModMulEquivUnits q).symm.toMonoidHom.comp
    { toFun := fun x ↦ u ^ x.toAdd.val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hval : (x * y).toAdd.val = (x.toAdd.val + y.toAdd.val) % p := by
          change (x.toAdd + y.toAdd).val = _
          exact ZMod.val_add x.toAdd y.toAdd
        rw [hval, ← pow_add]
        have hdiv := Nat.div_add_mod (x.toAdd.val + y.toAdd.val) p
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hu, one_pow, one_mul] }

/-- When `p` and `q` are primes with `p ∣ q - 1`, there exists an action
`ψ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q))` whose semidirect product is
non-abelian. -/
theorem exists_nontrivial_semidirectProduct_zmod_of_dvd_sub_one {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdvd : p ∣ q - 1) :
    ∃ ψ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)),
      ¬ IsMulCommutative (Multiplicative (ZMod q) ⋊[ψ] Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime hq
  have hcard_units : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units q]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord_g : orderOf g = q - 1 :=
    hcard_units ▸ orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by
    have hq1 : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero] at hk
    omega
  let u : (ZMod q)ˣ := g ^ k
  have hu_ord : orderOf u = p := by
    rw [orderOf_pow, hord_g, hk, Nat.gcd_eq_right (dvd_mul_left k p),
      Nat.mul_div_cancel _ hk_pos]
  have hu_pow : u ^ p = 1 := hu_ord ▸ pow_orderOf_eq_one u
  have hu_ne_one : u ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hu_ord
    exact hp.ne_one hu_ord.symm
  let ψ := zmodSemidirectActionOfPowEqOne u hu_pow
  refine ⟨ψ, fun hcomm ↦ ?_⟩
  let x : Multiplicative (ZMod q) ⋊[ψ] Multiplicative (ZMod p) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1⟩
  let y : Multiplicative (ZMod q) ⋊[ψ] Multiplicative (ZMod p) :=
    ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 0⟩
  have hxy : x * y = y * x := hcomm.is_comm.comm x y
  have hleft := congrArg SemidirectProduct.left hxy
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hψ1 : ψ (Multiplicative.ofAdd 1) = (mulAutZModMulEquivUnits q).symm u := by
    simp [ψ, zmodSemidirectActionOfPowEqOne, h1val]
  simp only [x, y, SemidirectProduct.mul_left, ofAdd_zero, one_mul, hψ1,
    mulAutZModMulEquivUnits_symm_apply, mul_one, map_one] at hleft
  have hu1 : (u : ZMod q) = 1 := Multiplicative.ofAdd.injective hleft
  exact hu_ne_one (Units.ext hu1)

/-- For primes `p < q`, every homomorphism
`ψ : Multiplicative (ZMod q) →* MulAut (Multiplicative (ZMod p))` is trivial. -/
theorem forall_semidirectProduct_zmod_eq_one_of_lt {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (ψ : Multiplicative (ZMod q) →* MulAut (Multiplicative (ZMod p))) :
    ψ = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  refine MonoidHom.ext fun x ↦ ?_
  have hdvd_q : orderOf (ψ x) ∣ q := by
    have h1 : orderOf (ψ x) ∣ orderOf x := orderOf_map_dvd ψ x
    have h2 : orderOf x ∣ q := by
      simpa using orderOf_dvd_natCard x
    exact dvd_trans h1 h2
  have hdvd_p1 : orderOf (ψ x) ∣ p - 1 := by
    have h1 : orderOf (ψ x) ∣ Nat.card (MulAut (Multiplicative (ZMod p))) :=
      orderOf_dvd_natCard (ψ x)
    rwa [card_mulAut_zmod p, Nat.totient_prime hp] at h1
  rcases (Nat.dvd_prime hq).mp hdvd_q with h1 | hq_eq
  · exact orderOf_eq_one_iff.mp h1
  · exfalso
    rw [hq_eq] at hdvd_p1
    have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hle : q ≤ p - 1 := Nat.le_of_dvd hp1_pos hdvd_p1
    omega

/-- Every group `G` of order `p * q` with primes `p < q` decomposes as a semidirect product
`Multiplicative (ZMod q) ⋊[ψ] Multiplicative (ZMod p)`. -/
theorem exists_semidirectProduct_zmod_of_card_eq_prime_mul_prime {G : Type*} [Group G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hcard : Nat.card G = p * q) :
    ∃ ψ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)),
      Nonempty (G ≃* Multiplicative (ZMod q) ⋊[ψ] Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hne : p ≠ q := hlt.ne
  have hfact_q : (p * q).factorization q = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hp.factorization, hq.factorization, Finsupp.single_eq_of_ne hne.symm,
      Finsupp.single_eq_same, zero_add]
  have hfact_p : (p * q).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hp.factorization, hq.factorization, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, add_zero]
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hcardQ : Nat.card Q = q := by
    rw [Sylow.card_eq_multiplicity, hcard, hfact_q, pow_one]
  have hcardP : Nat.card P = p := by
    rw [Sylow.card_eq_multiplicity, hcard, hfact_p, pow_one]
  have hindexQ : Q.index = p := by
    have hmul := Subgroup.card_mul_index (Q : Subgroup G)
    rw [hcardQ, hcard] at hmul
    exact mul_left_cancel₀ hq.ne_zero (by linarith)
  have hcard_sylQ : Nat.card (Sylow q G) = 1 := by
    have hdvd : Nat.card (Sylow q G) ∣ p := hindexQ ▸ Sylow.card_dvd_index Q
    have hmod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact h1
    · exfalso
      rw [hp_eq] at hmod
      have hrem : p % q = 1 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] at hmod
        exact hmod
      have hdiv := Nat.div_add_mod p q
      have hdvd_q : q ∣ p - 1 := ⟨p / q, by omega⟩
      have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      have hle : q ≤ p - 1 := Nat.le_of_dvd hp1_pos hdvd_q
      omega
  have : Subsingleton (Sylow q G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have : (Q : Subgroup G).Normal := Sylow.normal_of_subsingleton Q
  have hcop : Nat.Coprime (Nat.card Q) (Nat.card P) := by
    rw [hcardQ, hcardP]
    exact (Nat.coprime_primes hq hp).mpr hne.symm
  have hinf : (Q : Subgroup G) ⊓ (P : Subgroup G) = ⊥ :=
    disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard hcop)
  have hcardQP : Nat.card G = Nat.card Q * Nat.card P := by
    rw [hcard, hcardQ, hcardP, mul_comm]
  obtain ⟨ψ₀, ⟨e₀⟩⟩ :=
    nonempty_semidirectProduct_of_normal_inf_eq_bot (Q : Subgroup G) (P : Subgroup G) hinf hcardQP
  let eQ : (Q : Subgroup G) ≃* Multiplicative (ZMod q) :=
    mulEquivOfPrimeCardEq hcardQ (by simp)
  let eP : (P : Subgroup G) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hcardP (by simp)
  let ψ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)) :=
    MonoidHom.comp (MulAut.congr eQ) (ψ₀.comp eP.symm.toMonoidHom)
  exact ⟨ψ, ⟨e₀.trans (SemidirectProduct.congr' eQ eP)⟩⟩

/-- In a cyclic group `C`, any two elements of the same order generate the same cyclic
subgroup. -/
private lemma zpowers_eq_of_orderOf_eq {C : Type*} [Group C] [IsCyclic C] [Finite C]
    {a b : C} (hord : orderOf a = orderOf b) :
    Subgroup.zpowers a = Subgroup.zpowers b := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg b)
  dsimp only at hi hj
  rw [← hi, ← hj, ← zpow_natCast, ← zpow_natCast, Subgroup.zpowers_eq_zpowers_iff',
    Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, Nat.gcd_comm i, Nat.gcd_comm j]
  rw [← hi, ← hj, orderOf_pow, orderOf_pow] at hord
  have hpos : 0 < orderOf g := orderOf_pos g
  have hdiv1 : (orderOf g).gcd i ∣ orderOf g := Nat.gcd_dvd_left _ _
  have hdiv2 : (orderOf g).gcd j ∣ orderOf g := Nat.gcd_dvd_left _ _
  have h1 := Nat.div_mul_cancel hdiv1
  have h2 := Nat.div_mul_cancel hdiv2
  rw [hord] at h1
  exact mul_left_cancel₀ (Nat.div_pos (Nat.le_of_dvd hpos hdiv2)
    (Nat.gcd_pos_of_pos_left j hpos)).ne' (h1.trans h2.symm)

/-- Any two nontrivial semidirect products `Multiplicative (ZMod q) ⋊[ψ₁] Multiplicative (ZMod p)`
and `Multiplicative (ZMod q) ⋊[ψ₂] Multiplicative (ZMod p)` for primes `p, q` are isomorphic. -/
theorem nonempty_mulEquiv_semidirectProduct_of_ne_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {ψ₁ ψ₂ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q))}
    (h₁ : ψ₁ ≠ 1) (h₂ : ψ₂ ≠ 1) :
    Nonempty ((Multiplicative (ZMod q) ⋊[ψ₁] Multiplicative (ZMod p)) ≃*
      (Multiplicative (ZMod q) ⋊[ψ₂] Multiplicative (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime hq
  let gen : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  have hgen_mem : ∀ x : Multiplicative (ZMod p), x ∈ Subgroup.zpowers gen := by
    intro x
    refine ⟨(x.toAdd.cast : ℤ), ?_⟩
    apply Multiplicative.toAdd.injective
    simp [gen]
  have hx1_ne : ψ₁ gen ≠ 1 := by
    intro h
    apply h₁
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen_mem x)
    simp [h]
  have hx2_ne : ψ₂ gen ≠ 1 := by
    intro h
    apply h₂
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen_mem x)
    simp [h]
  have hord_gen : orderOf gen = p := by
    rw [orderOf_eq_prime_iff]
    refine ⟨?_, ?_⟩
    · apply Multiplicative.toAdd.injective
      simp [gen]
    · intro h
      have h10 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective h
      exact one_ne_zero h10
  have hord_x1 : orderOf (ψ₁ gen) = p := by
    have hdvd : orderOf (ψ₁ gen) ∣ p :=
      dvd_trans (orderOf_map_dvd ψ₁ gen) (dvd_of_eq hord_gen)
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hx1_ne
    · exact hp_eq
  have hord_x2 : orderOf (ψ₂ gen) = p := by
    have hdvd : orderOf (ψ₂ gen) ∣ p :=
      dvd_trans (orderOf_map_dvd ψ₂ gen) (dvd_of_eq hord_gen)
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hx2_ne
    · exact hp_eq
  let eUnits := mulAutZModMulEquivUnits q
  have hord_u1 : orderOf (eUnits (ψ₁ gen)) = p := by
    rw [MulEquiv.orderOf_eq, hord_x1]
  have hord_u2 : orderOf (eUnits (ψ₂ gen)) = p := by
    rw [MulEquiv.orderOf_eq, hord_x2]
  have hzp := zpowers_eq_of_orderOf_eq (hord_u1.trans hord_u2.symm)
  have hmem : eUnits (ψ₁ gen) ∈ Subgroup.zpowers (eUnits (ψ₂ gen)) := by
    rw [← hzp]
    exact Subgroup.mem_zpowers _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hk_act : ψ₂ (gen ^ k) = ψ₁ gen := by
    apply eUnits.injective
    rw [map_zpow, map_zpow, hk]
  have hgenp : gen ^ p = 1 :=
    (congrArg (gen ^ ·) hord_gen.symm).trans (pow_orderOf_eq_one gen)
  have hord_gen_k : orderOf (gen ^ k) = p := by
    have hdvd : orderOf (gen ^ k) ∣ p := by
      rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, hgenp, one_zpow]
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exfalso
      have hgk1 : gen ^ k = 1 := orderOf_eq_one_iff.mp h1
      have hx1_1 : ψ₁ gen = 1 := by
        rw [← hk_act, hgk1, map_one]
      exact hx1_ne hx1_1
    · exact hp_eq
  have hgen_k_mem : ∀ x : Multiplicative (ZMod p), x ∈ Subgroup.zpowers (gen ^ k) := by
    have htop : Subgroup.zpowers (gen ^ k) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_gen_k]; simp)
    intro x
    rw [htop]
    exact Subgroup.mem_top x
  let fg : Multiplicative (ZMod p) ≃* Multiplicative (ZMod p) :=
    mulEquivOfOrderOfEq hgen_mem hgen_k_mem (hord_gen.trans hord_gen_k.symm)
  have hfg_gen : fg gen = gen ^ k :=
    mulEquivOfOrderOfEq_apply_gen hgen_mem hgen_k_mem (hord_gen.trans hord_gen_k.symm)
  have hcompat : ∀ g : Multiplicative (ZMod p),
      (ψ₁ g).trans (MulEquiv.refl _) = (MulEquiv.refl _).trans (ψ₂ (fg g)) := by
    have heq_hom : ψ₁ = ψ₂.comp fg.toMonoidHom := by
      rw [MonoidHom.eq_iff_eq_on_generator hgen_mem]
      simp [hfg_gen, hk_act]
    intro g
    ext y
    exact DFunLike.congr_fun (DFunLike.congr_fun heq_hom g) y
  exact ⟨SemidirectProduct.congr (MulEquiv.refl _) fg hcompat⟩

/-- The direct product `Multiplicative (ZMod q) × Multiplicative (ZMod p)` for distinct primes
`p, q` is cyclic. -/
private lemma isCyclic_zmod_prod_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    IsCyclic (Multiplicative (ZMod q) × Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hne.symm
  let c : Multiplicative (ZMod q) × Multiplicative (ZMod p) :=
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  have hord1 : orderOf (Multiplicative.ofAdd 1 : Multiplicative (ZMod q)) = q := by
    rw [orderOf_eq_prime_iff]
    refine ⟨?_, ?_⟩
    · apply Multiplicative.toAdd.injective
      simp
    · intro h
      exact one_ne_zero (Multiplicative.ofAdd.injective h)
  have hord2 : orderOf (Multiplicative.ofAdd 1 : Multiplicative (ZMod p)) = p := by
    rw [orderOf_eq_prime_iff]
    refine ⟨?_, ?_⟩
    · apply Multiplicative.toAdd.injective
      simp
    · intro h
      exact one_ne_zero (Multiplicative.ofAdd.injective h)
  have hord_c : orderOf c = Nat.card (Multiplicative (ZMod q) × Multiplicative (ZMod p)) := by
    rw [Prod.orderOf, hord1, hord2, hcop.lcm_eq_mul]
    simp
  exact isCyclic_of_orderOf_eq_card c hord_c

/-- When `p` and `q` are primes with `p ∣ q - 1`, there are exactly `2` isomorphism classes of
groups of order `p * q`. -/
theorem numGroups_prime_mul_prime_of_dvd_sub_one {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdvd : p ∣ q - 1) :
    Group.numGroups (p * q) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hp_le : p ≤ q - 1 := Nat.le_of_dvd hq1_pos hdvd
  have hlt : p < q := by omega
  have hne : p ≠ q := hlt.ne
  obtain ⟨ψ₀, hnoncomm⟩ := exists_nontrivial_semidirectProduct_zmod_of_dvd_sub_one hp hq hdvd
  let F : Fin 2 → Type := fun i ↦
    match i with
    | ⟨0, _⟩ => Multiplicative (ZMod (p * q))
    | ⟨1, _⟩ => Multiplicative (ZMod q) ⋊[ψ₀] Multiplicative (ZMod p)
  let _ : ∀ i : Fin 2, Group (F i) := fun i ↦
    match i with
    | ⟨0, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod (p * q))))
    | ⟨1, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod q) ⋊[ψ₀] Multiplicative (ZMod p)))
  have hcard : ∀ i : Fin 2, Nat.card (F i) = p * q := by
    intro i
    fin_cases i
    · simp [F]
    · simp [F, mul_comm]
  have hnot_iso : ¬ Nonempty (Multiplicative (ZMod (p * q)) ≃*
      (Multiplicative (ZMod q) ⋊[ψ₀] Multiplicative (ZMod p))) := by
    rintro ⟨e⟩
    exact hnoncomm (isMulCommutative_of_mulEquiv e.symm)
  have hinj : ∀ i j : Fin 2, Nonempty (F i ≃* F j) → i = j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hnot_iso
    · exact absurd ⟨hij.some.symm⟩ hnot_iso
    · rfl
  have hsurj : ∀ (G : Type) [Group G], Nat.card G = p * q → ∃ i : Fin 2, Nonempty (G ≃* F i) := by
    intro G _ hG
    obtain ⟨ψ, ⟨e⟩⟩ := exists_semidirectProduct_zmod_of_card_eq_prime_mul_prime hp hq hlt hG
    by_cases hψ : ψ = 1
    · obtain ⟨eprod⟩ := nonempty_mulEquiv_prod_of_eq_one hψ
      have : IsCyclic (Multiplicative (ZMod q) × Multiplicative (ZMod p)) :=
        isCyclic_zmod_prod_of_ne hp hq hne
      have ecyc : (Multiplicative (ZMod q) × Multiplicative (ZMod p)) ≃*
          Multiplicative (ZMod (p * q)) :=
        mulEquivOfCyclicCardEq (by simp [mul_comm])
      exact ⟨0, ⟨(e.trans eprod).trans ecyc⟩⟩
    · have hψ0_ne : ψ₀ ≠ 1 := by
        intro h0
        apply hnoncomm
        rw [h0]
        exact isMulCommutative_of_mulEquiv (semidirectProductOneMulEquivProd _ _)
      obtain ⟨eψ⟩ := nonempty_mulEquiv_semidirectProduct_of_ne_one hp hq hψ hψ0_ne
      exact ⟨1, ⟨e.trans eψ⟩⟩
  have h := Group.numGroups_eq_card_of_family.{0, 0, 0}
    (by positivity : p * q ≠ 0) F hcard hinj hsurj
  simpa using h

/-- There are exactly `2` groups of order `21` up to isomorphism. -/
theorem numGroups_twenty_one : Group.numGroups 21 = 2 := by
  have h := numGroups_prime_mul_prime_of_dvd_sub_one (p := 3) (q := 7)
    (by decide) (by decide) (by decide)
  norm_num at h
  exact h

/-- Helper for distinct primes `p < q` with `¬ p ∣ q - 1`: every group of order `p * q` is
cyclic, so `Group.numGroups (p * q) = 1`. -/
private lemma numGroups_prime_mul_prime_of_lt_of_not_dvd {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hndvd : ¬ p ∣ q - 1) :
    Group.numGroups (p * q) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  rw [Group.numGroups_eq_one_iff_forall_mulEquiv_zmod.{0} (by positivity)]
  intro G _ hG
  obtain ⟨ψ, ⟨e⟩⟩ := exists_semidirectProduct_zmod_of_card_eq_prime_mul_prime hp hq hlt hG
  have hψ : ψ = 1 := by
    refine MonoidHom.ext fun x ↦ ?_
    have hdvd_p : orderOf (ψ x) ∣ p := by
      have h1 : orderOf (ψ x) ∣ orderOf x := orderOf_map_dvd ψ x
      have h2 : orderOf x ∣ p := by
        simpa using orderOf_dvd_natCard x
      exact dvd_trans h1 h2
    have hdvd_q1 : orderOf (ψ x) ∣ q - 1 := by
      have h1 : orderOf (ψ x) ∣ Nat.card (MulAut (Multiplicative (ZMod q))) :=
        orderOf_dvd_natCard (ψ x)
      rwa [card_mulAut_zmod q, Nat.totient_prime hq] at h1
    rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hp_eq
    · exact orderOf_eq_one_iff.mp h1
    · exfalso
      rw [hp_eq] at hdvd_q1
      exact hndvd hdvd_q1
  obtain ⟨eprod⟩ := nonempty_mulEquiv_prod_of_eq_one hψ
  have : IsCyclic (Multiplicative (ZMod q) × Multiplicative (ZMod p)) :=
    isCyclic_zmod_prod_of_ne hp hq hlt.ne
  have ecyc : (Multiplicative (ZMod q) × Multiplicative (ZMod p)) ≃*
      Multiplicative (ZMod (p * q)) :=
    mulEquivOfCyclicCardEq (by simp [mul_comm])
  exact ⟨(e.trans eprod).trans ecyc⟩

/-- When `p` and `q` are distinct primes with `¬ p ∣ q - 1` and `¬ q ∣ p - 1`, there is a
unique group of order `p * q` up to isomorphism. -/
theorem numGroups_prime_mul_prime_of_not_dvd {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hndvd1 : ¬ p ∣ q - 1) (hndvd2 : ¬ q ∣ p - 1) :
    Group.numGroups (p * q) = 1 := by
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact numGroups_prime_mul_prime_of_lt_of_not_dvd hp hq hlt hndvd1
  · exact absurd rfl hne
  · rw [mul_comm]
    exact numGroups_prime_mul_prime_of_lt_of_not_dvd hq hp hgt hndvd2

/-! ### Squarefree Orders with `p ∣ q - 1` -/

/-- If `n` is a positive squarefree integer divisible by primes `p` and `q` with `p ∣ q - 1`,
then `1 < Group.numGroups n`. -/
theorem one_lt_numGroups_of_squarefree_dvd_sub_one {n p q : ℕ}
    (hsq : Squarefree n) (hp : p.Prime) (hq : q.Prime)
    (hp_dvd : p ∣ n) (hq_dvd : q ∣ n) (hdvd : p ∣ q - 1) :
    1 < Group.numGroups n := by
  have hn : n ≠ 0 := hsq.ne_zero
  have hne : p ≠ q := by
    rintro rfl
    have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hle : p ≤ p - 1 := Nat.le_of_dvd hp1_pos hdvd
    omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hpq_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  let m := n / (p * q)
  have hmul : (q * p) * m = n := by
    rw [mul_comm q p]
    exact Nat.mul_div_cancel' hpq_dvd
  have hm : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hmul
    exact hn hmul.symm
  have : NeZero n := ⟨hn⟩
  have : NeZero m := ⟨hm⟩
  obtain ⟨ψ, hnoncomm⟩ := exists_nontrivial_semidirectProduct_zmod_of_dvd_sub_one hp hq hdvd
  let G₁ := Multiplicative (ZMod n)
  let G₂ := (Multiplicative (ZMod q) ⋊[ψ] Multiplicative (ZMod p)) × Multiplicative (ZMod m)
  have hcard1 : Nat.card G₁ = n := by simp [G₁]
  have hcard2 : Nat.card G₂ = n := by
    simp only [G₂, Nat.card_prod, SemidirectProduct.card]
    change Nat.card (ZMod q) * Nat.card (ZMod p) * Nat.card (ZMod m) = n
    simp [hmul]
  have hnot_iso : ¬ Nonempty (G₁ ≃* G₂) := by
    rintro ⟨e⟩
    have hcomm2 : IsMulCommutative G₂ := isMulCommutative_of_mulEquiv e.symm
    apply hnoncomm
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    exact congrArg Prod.fst (hcomm2.is_comm.comm (a, (1 : Multiplicative (ZMod m)))
      (b, (1 : Multiplicative (ZMod m))))
  exact Group.one_lt_numGroups_of_not_mulEquiv hcard1 hcard2 hn hnot_iso

/-- There are exactly `2` groups of order `6` up to isomorphism (`groups.tex`, line 308). -/
theorem numGroups_six : Group.numGroups 6 = 2 := by
  have h := numGroups_prime_mul_prime_of_dvd_sub_one (p := 2) (q := 3)
    (by decide) (by decide) (by decide)
  norm_num at h
  exact h

/-- **Erratum 2** (`groups.tex`, line 382): when `p` and `q` are primes with `p ∣ q - 1`, every
action `ψ : Multiplicative (ZMod q) →* MulAut (Multiplicative (ZMod p))` is trivial, so the
reversed semidirect product `Multiplicative (ZMod p) ⋊[ψ] Multiplicative (ZMod q)` is always
commutative (in contrast to the nontrivial semidirect product
`Multiplicative (ZMod q) ⋊[ψ'] Multiplicative (ZMod p)`). -/
theorem erratum_reversed_semidirectProduct_isMulCommutative {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hdvd : p ∣ q - 1)
    (ψ : Multiplicative (ZMod q) →* MulAut (Multiplicative (ZMod p))) :
    IsMulCommutative (Multiplicative (ZMod p) ⋊[ψ] Multiplicative (ZMod q)) := by
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hlt : p < q := by
    have hle : p ≤ q - 1 := Nat.le_of_dvd hq1_pos hdvd
    omega
  have hψ : ψ = 1 := forall_semidirectProduct_zmod_eq_one_of_lt hp hq hlt ψ
  subst hψ
  exact isMulCommutative_of_mulEquiv (semidirectProductOneMulEquivProd _ _)

end Papers.arxiv_2606_25230

end
