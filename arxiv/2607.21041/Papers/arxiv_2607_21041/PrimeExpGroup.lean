module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Vaughan-Lee, "The exponents of
   $p$-groups of maximal class and their Schur multipliers", arXiv:2607.21041,
   https://arxiv.org/abs/2607.21041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21041.Prelims
public import Mathlib.GroupTheory.SemidirectProduct

import PaperLib.GroupTheory.Commutator.HallPetrescu
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-!
# Maximal-Class Exponent-$p$ Semidirect Products (`arXiv:2607.21041`, Section 3)

This module constructs generic semidirect products by nilpotent unipotent actions `unipotentHom`
and the concrete maximal-class $p$-group `MaximalClassExpPrime p n` of order $p^n$ and (for
$3 \le n \le p$) exponent $p$ from Section 3 of Michael Vaughan-Lee, *"The exponents of $p$-groups
of maximal class and their Schur multipliers"* (`arXiv:2607.21041`, `maxclassexp.tex`,
lines 152–157), together with the $n = p + 1$ calibration lemma used in the Hall--Petrescu
analysis of groups of order $p^{p+1}$.

## Main declarations

* `Papers.arxiv_2607_21041.unipotentHom`: cyclic $\mathbb{Z}/p\mathbb{Z}$-action on a
  $p$-torsion-shifted abelian group induced by $1 - \delta$ for a nilpotent endomorphism $\delta$.
* `Papers.arxiv_2607_21041.unipotentShiftHom`,
  `Papers.arxiv_2607_21041.MaximalClassExpPrime`: concrete unipotent shift semidirect product
  $(\mathbb{Z}/p\mathbb{Z})^{n-1} \rtimes (\mathbb{Z}/p\mathbb{Z})$ of order $p^n$.
* `Papers.arxiv_2607_21041.natCard_maximalClassExpPrime`,
  `Papers.arxiv_2607_21041.isMaximalClassPGroup_maximalClassExpPrime`,
  `Papers.arxiv_2607_21041.exponent_maximalClassExpPrime`,
  `Papers.arxiv_2607_21041.maximalClassExpPrime_generators_relations`: order, maximal-class
  property, exponent $p$, and presentation relations for $3 \le n \le p$.
* `Papers.arxiv_2607_21041.maximalClassExpPrime_pow_prime_succ_calibration`: power and
  commutator relations in `MaximalClassExpPrime p (p + 1)` calibrating $(ab)^p$.

## Source correspondence

* `maxclassexp.tex`, Section 3 (lines 125–148, 152–157).

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2607_21041

open Subgroup
open scoped commutatorElement

/-! ### 1. Generic Semidirect Products by Nilpotent Endomorphisms -/

private lemma end_pow_succ_apply {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M) (d : ℕ)
    (x : M) : (δ ^ (d + 1)) x = δ ((δ ^ d) x) := by
  rw [pow_succ' δ, mul_apply_eq_comp]

private lemma end_pow_succ'_apply {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M) (d : ℕ)
    (x : M) : (δ ^ (d + 1)) x = (δ ^ d) (δ x) := by
  rw [pow_succ δ, mul_apply_eq_comp]

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (x : R) :
    ∀ m : ℕ, (1 - x) * (∑ d ∈ Finset.range m, x ^ d) = 1 - x ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum x m, sub_mul, one_mul, ← pow_succ' x]
    abel

private lemma geom_sum_mul_one_sub {R : Type*} [Ring R] (x : R) :
    ∀ m : ℕ, (∑ d ∈ Finset.range m, x ^ d) * (1 - x) = 1 - x ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_one_sub x m, mul_sub, mul_one, ← pow_succ x]
    abel

private lemma one_add_pow_eq_sum_range {R : Type*} [Ring R] (d : R) (n : ℕ) :
    (1 + d) ^ n = ∑ m ∈ Finset.range (n + 1), n.choose m • d ^ m := by
  rw [add_comm 1 d, (Commute.one_right d).add_pow n]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one, ← nsmul_eq_mul']

private lemma sum_range_one_add_pow {R : Type*} [Ring R] (d : R) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 + d) ^ i = ∑ m ∈ Finset.range n, n.choose (m + 1) • d ^ m
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_one_add_pow d n, one_add_pow_eq_sum_range d n,
      Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ by
      rw [← add_nsmul, add_comm (n.choose (m + 1)), ← Nat.choose_succ_succ n m]) (by simp)

private lemma neg_pow_end_apply {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M) :
    ∀ (n : ℕ) (x : M), ((-δ) ^ n) x = (-1 : ℤ) ^ n • (δ ^ n) x
  | 0, x => by simp
  | n + 1, x => by
    rw [end_pow_succ_apply (-δ), neg_pow_end_apply δ n x, LinearMap.neg_apply, map_zsmul,
      ← neg_zsmul, pow_succ' (-1 : ℤ), neg_one_mul, ← end_pow_succ_apply δ]

private lemma sum_range_one_sub_pow_apply {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M)
    {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p) (x : M) : (∑ i ∈ Finset.range p, ((1 - δ) ^ i) x) =
      p • x + (∑ t ∈ Finset.range (p - 2),
        p.choose (t + 2) • ((-1 : ℤ) ^ (t + 1) • (δ ^ (t + 1)) x)) + (δ ^ (p - 1)) x := by
  have h1 := congrArg (fun f : Module.End ℤ M ↦ f x) (sum_range_one_add_pow (-δ) p)
  rw [← sub_eq_add_neg 1 δ, LinearMap.sum_apply, LinearMap.sum_apply] at h1; rw [h1]
  conv_lhs => rw [show p = p - 2 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [LinearMap.smul_apply, show p - 2 + 1 + 1 = p by omega]
  have hp1_even : Even (p - 1) := by obtain ⟨q, hq⟩ := hp_odd; exact ⟨q, by omega⟩
  have hlast : p.choose p • ((-δ) ^ (p - 2 + 1)) x = (δ ^ (p - 1)) x := by
    rw [show p - 2 + 1 = p - 1 by omega, Nat.choose_self, one_smul, neg_pow_end_apply,
      hp1_even.neg_one_pow, one_zsmul]
  have hmid : (∑ t ∈ Finset.range (p - 2), p.choose (t + 1 + 1) • ((-δ) ^ (t + 1)) x) =
      ∑ t ∈ Finset.range (p - 2), p.choose (t + 2) • ((-1 : ℤ) ^ (t + 1) • (δ ^ (t + 1)) x) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [neg_pow_end_apply]
  rw [show p.choose (0 + 1) • ((-δ) ^ 0) x = p • x by simp, hlast, hmid,
    add_comm (∑ t ∈ Finset.range (p - 2), _) (p • x)]

private lemma one_sub_pow_prime_eq_one {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M)
    {p : ℕ} (hp : p.Prime) (hp_im : ∀ x : M, p • δ x = 0) (hnilp : δ ^ p = 0) :
    (1 - δ) ^ p = 1 := by
  have hp1 : 1 ≤ p := hp.pos; refine LinearMap.ext fun x ↦ ?_
  have hexp := congrArg (fun f : Module.End ℤ M ↦ f x) (one_add_pow_eq_sum_range (-δ) p)
  rw [← sub_eq_add_neg 1 δ, LinearMap.sum_apply] at hexp
  rw [hexp, show p + 1 = p - 1 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : (p.choose (p - 1 + 1) • (-δ) ^ (p - 1 + 1)) x = 0 := by
    rw [show p - 1 + 1 = p by omega, LinearMap.smul_apply, neg_pow_end_apply, hnilp,
      LinearMap.zero_apply, smul_zero, smul_zero]
  have hmid : (∑ k ∈ Finset.range (p - 1), (p.choose (k + 1) • (-δ) ^ (k + 1)) x) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨q, hq⟩ := hp.dvd_choose_self (k := k + 1) (by omega)
        (by rw [Finset.mem_range] at hk; omega)
      rw [LinearMap.smul_apply, neg_pow_end_apply, end_pow_succ_apply δ, hq,
        mul_comm p q, mul_smul, ← smul_comm ((-1 : ℤ) ^ (k + 1)) p, hp_im, smul_zero, smul_zero]
  rw [hmid, hlast, zero_add, add_zero]; simp

private def zmodLiftMulHom {G : Type*} [Group G] (p : ℕ) (g : G) (hg : g ^ p = 1) :
    Multiplicative (ZMod p) →* G :=
  let fℤ : ℤ →+ Additive G :=
    { toFun := fun k ↦ Additive.ofMul (g ^ k), map_zero' := by simp,
      map_add' := fun a b ↦ by rw [zpow_add, ofMul_mul] }
  have hker : fℤ (p : ℤ) = 0 := by
    change Additive.toMul.symm (g ^ (p : ℤ)) = 0; rw [zpow_natCast, hg]; rfl
  let fZMod : ZMod p →+ Additive G := ZMod.lift p ⟨fℤ, hker⟩
  { toFun := fun t ↦ Additive.toMul (fZMod (Multiplicative.toAdd t)), map_one' := by simp,
    map_mul' := fun x y ↦ by rw [toAdd_mul, map_add, toMul_add] }

private lemma zmodLiftMulHom_ofAdd_natCast {G : Type*} [Group G] (p : ℕ) (g : G) (hg : g ^ p = 1)
    (k : ℕ) : zmodLiftMulHom p g hg (Multiplicative.ofAdd (k : ZMod p)) = g ^ k := by
  simp only [zmodLiftMulHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← Int.cast_natCast k, ZMod.lift_coe]; exact zpow_natCast g k

private def unipotentAut {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M) (m : ℕ)
    (hm : δ ^ m = 0) : MulAut (Multiplicative M) :=
  (LinearEquiv.ofLinearMap (1 - δ) (∑ d ∈ Finset.range m, δ ^ d)
    ((one_sub_mul_geom_sum δ m).trans (by rw [hm, sub_zero]; rfl))
    ((geom_sum_mul_one_sub δ m).trans (by rw [hm, sub_zero]; rfl))).toAddEquiv.toMultiplicative

private lemma toAdd_unipotentAut_pow {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M) (m : ℕ)
    (hm : δ ^ m = 0) : ∀ (d : ℕ) (v : M),
      Multiplicative.toAdd (((unipotentAut δ m hm) ^ d) (Multiplicative.ofAdd v)) =
        (((1 - δ) ^ d) v)
  | 0, v => by simp
  | d + 1, v => by
    rw [pow_succ' (unipotentAut δ m hm), MulAut.mul_apply, end_pow_succ_apply (1 - δ)]
    exact congrArg (fun w : M ↦ (1 - δ) w) (toAdd_unipotentAut_pow δ m hm d v)

private def unipotentBase {M : Type*} [AddCommGroup M] (p m : ℕ) (δ : Module.End ℤ M)
    (hm : δ ^ m = 0) : MulAut (Multiplicative M) :=
  if p.Prime ∧ 2 < p ∧ m ≤ p then unipotentAut δ m hm else 1

private lemma unipotentBase_pow_eq_one {M : Type*} [AddCommGroup M] (p m : ℕ)
    (δ : Module.End ℤ M) (hm : δ ^ m = 0) (hp_im : ∀ x : M, p • δ x = 0) :
    unipotentBase p m δ hm ^ p = 1 := by
  rw [unipotentBase]; split_ifs with h
  · obtain ⟨hp, -, hmp⟩ := h
    have hnilp : δ ^ p = 0 := by rw [show p = (p - m) + m by omega, pow_add δ, hm, mul_zero]
    have hend := one_sub_pow_prime_eq_one δ hp hp_im hnilp
    refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
    simpa [hend] using toAdd_unipotentAut_pow δ m hm p (Multiplicative.toAdd x)
  · exact one_pow p

/-- Cyclic group action $\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z}) \to
\mathrm{Aut}(\mathrm{Multiplicative}(M))$ sending $1 \mapsto 1 - \delta$ whenever $p > 2$ is
prime, $p \cdot \mathrm{im}(\delta) = 0$, and $\delta^m = 0$ with $m \le p$. -/
def unipotentHom {M : Type*} [AddCommGroup M] (p m : ℕ) (δ : Module.End ℤ M)
    (hm : δ ^ m = 0) (hp_im : ∀ x : M, p • δ x = 0) :
    Multiplicative (ZMod p) →* MulAut (Multiplicative M) :=
  zmodLiftMulHom p (unipotentBase p m δ hm) (unipotentBase_pow_eq_one p m δ hm hp_im)

/-- Evaluation of `unipotentHom` at `d : ZMod p`. -/
theorem unipotentHom_apply {M : Type*} [AddCommGroup M] {p m : ℕ} (δ : Module.End ℤ M)
    (hm : δ ^ m = 0) (hp_im : ∀ x : M, p • δ x = 0) (hp : p.Prime) (hp2 : 2 < p) (hmp : m ≤ p)
    (d : ℕ) (v : M) :
    unipotentHom p m δ hm hp_im (Multiplicative.ofAdd (d : ZMod p)) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (((1 - δ) ^ d) v) := by
  have hcond : p.Prime ∧ 2 < p ∧ m ≤ p := ⟨hp, hp2, hmp⟩
  rw [unipotentHom, zmodLiftMulHom_ofAdd_natCast, unipotentBase]
  simp only [hcond, and_self, ↓reduceIte]
  exact Multiplicative.toAdd.injective (toAdd_unipotentAut_pow δ m hm d v)

/-- Semidirect commutation law `inr g * inl n = inl (φ g n) * inr g`. -/
theorem sdp_inr_mul_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (g : G) (n : N) : (SemidirectProduct.inr g * SemidirectProduct.inl n : N ⋊[φ] G) =
      SemidirectProduct.inl (φ g n) * SemidirectProduct.inr g := by
  ext <;> simp

/-- Commutator `[inl v, inl u * inr 1] = inl (δ v)` in the unipotent semidirect product. -/
theorem sdp_commutator_inl_mul_inr {M : Type*} [AddCommGroup M] {p m : ℕ}
    (δ : Module.End ℤ M) (hm : δ ^ m = 0) (hp_im : ∀ x : M, p • δ x = 0)
    (hp : p.Prime) (hp2 : 2 < p) (hmp : m ≤ p) (u v : M) :
    let φ := unipotentHom p m δ hm hp_im
    ⁅(SemidirectProduct.inl (Multiplicative.ofAdd v) :
        Multiplicative M ⋊[φ] Multiplicative (ZMod p)),
      (SemidirectProduct.inl (Multiplicative.ofAdd u) *
        SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) :
          Multiplicative M ⋊[φ] Multiplicative (ZMod p))⁆ =
      SemidirectProduct.inl (Multiplicative.ofAdd (δ v)) := by
  intro φ; let x : Multiplicative M ⋊[φ] Multiplicative (ZMod p) :=
    SemidirectProduct.inl (Multiplicative.ofAdd v)
  let a : Multiplicative M ⋊[φ] Multiplicative (ZMod p) :=
    SemidirectProduct.inl (Multiplicative.ofAdd u) *
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p))
  suffices h : x * a = SemidirectProduct.inl (Multiplicative.ofAdd (δ v)) * (a * x) by
    calc ⁅x, a⁆ = (x * a) * (a * x)⁻¹ := by simp [commutatorElement_def, mul_assoc]
      _ = SemidirectProduct.inl (Multiplicative.ofAdd (δ v)) := by rw [h, mul_inv_cancel_right]
  have h1 := unipotentHom_apply δ hm hp_im hp hp2 hmp 1 v
  rw [Nat.cast_one, pow_one] at h1; dsimp only [x, a]
  rw [← mul_assoc (SemidirectProduct.inl (Multiplicative.ofAdd v)),
    ← SemidirectProduct.inl.map_mul, ← ofAdd_add,
    mul_assoc (SemidirectProduct.inl (Multiplicative.ofAdd u)), sdp_inr_mul_inl, h1,
    ← mul_assoc (SemidirectProduct.inl (Multiplicative.ofAdd u)), ← SemidirectProduct.inl.map_mul,
    ← ofAdd_add, ← mul_assoc, ← SemidirectProduct.inl.map_mul, ← ofAdd_add]
  congr 3; rw [LinearMap.sub_apply, one_apply_eq_self]; abel

/-- Evaluation of `Group.blackburnSeq` in a unipotent semidirect product. -/
theorem sdp_blackburnSeq {M : Type*} [AddCommGroup M] {p m : ℕ}
    (δ : Module.End ℤ M) (hm : δ ^ m = 0) (hp_im : ∀ x : M, p • δ x = 0)
    (hp : p.Prime) (hp2 : 2 < p) (hmp : m ≤ p) (u b₀ : M) (d : ℕ) :
    let φ := unipotentHom p m δ hm hp_im
    Group.blackburnSeq ((SemidirectProduct.inl (Multiplicative.ofAdd u) :
        Multiplicative M ⋊[φ] Multiplicative (ZMod p)) *
          SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)))
        (SemidirectProduct.inl (Multiplicative.ofAdd b₀)) d =
      SemidirectProduct.inl (Multiplicative.ofAdd ((δ ^ d) b₀)) := by
  intro φ; induction d with
  | zero => rw [Group.blackburnSeq_zero, pow_zero δ, one_apply_eq_self]
  | succ d ih =>
    rw [Group.blackburnSeq_succ, ih, sdp_commutator_inl_mul_inr δ hm hp_im hp hp2 hmp u,
      ← end_pow_succ_apply δ]

private lemma sdp_inl_mul_inr_pow {M : Type*} [AddCommGroup M] {p m : ℕ}
    (δ : Module.End ℤ M) (hm : δ ^ m = 0) (hp_im : ∀ x : M, p • δ x = 0)
    (hp : p.Prime) (hp2 : 2 < p) (hmp : m ≤ p) (w : M) :
    let φ := unipotentHom p m δ hm hp_im
    ∀ d : ℕ, ((SemidirectProduct.inl (Multiplicative.ofAdd w) :
        Multiplicative M ⋊[φ] Multiplicative (ZMod p)) *
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p))) ^ d =
      SemidirectProduct.inl (Multiplicative.ofAdd (∑ j ∈ Finset.range d, ((1 - δ) ^ j) w)) *
        SemidirectProduct.inr (Multiplicative.ofAdd (d : ZMod p)) := by
  intro φ d; induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ih, mul_assoc,
      ← mul_assoc (SemidirectProduct.inr (Multiplicative.ofAdd (d : ZMod p))),
      sdp_inr_mul_inl, unipotentHom_apply δ hm hp_im hp hp2 hmp d w,
      mul_assoc (SemidirectProduct.inl (Multiplicative.ofAdd (((1 - δ) ^ d) w))),
      ← SemidirectProduct.inr.map_mul, ← mul_assoc, ← SemidirectProduct.inl.map_mul,
      ← ofAdd_add, ← ofAdd_add, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]

/-- Prime-power formula `(inl w * inr 1)^p = inl (p • w + δ^{p-1} w)` in the unipotent
semidirect product. -/
theorem sdp_inl_mul_inr_pow_prime {M : Type*} [AddCommGroup M] {p m : ℕ}
    (δ : Module.End ℤ M) (hm : δ ^ m = 0) (hp_im : ∀ x : M, p • δ x = 0)
    (hp : p.Prime) (hp2 : 2 < p) (hmp : m ≤ p) (w : M) :
    let φ := unipotentHom p m δ hm hp_im
    ((SemidirectProduct.inl (Multiplicative.ofAdd w) :
        Multiplicative M ⋊[φ] Multiplicative (ZMod p)) *
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p))) ^ p =
    SemidirectProduct.inl (Multiplicative.ofAdd (p • w + (δ ^ (p - 1)) w)) := by
  intro φ; have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rw [sdp_inl_mul_inr_pow δ hm hp_im hp hp2 hmp w p, CharP.cast_eq_zero (ZMod p) p, ofAdd_zero,
    SemidirectProduct.inr.map_one, mul_one]; congr 2
  rw [sum_range_one_sub_pow_apply δ (by omega) hp_odd w]
  have hmid : (∑ t ∈ Finset.range (p - 2),
      p.choose (t + 2) • ((-1 : ℤ) ^ (t + 1) • (δ ^ (t + 1)) w)) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      obtain ⟨q, hq⟩ := hp.dvd_choose_self (k := t + 2) (by omega)
        (by rw [Finset.mem_range] at ht; omega)
      rw [end_pow_succ_apply δ, hq, mul_comm p q, mul_smul,
        ← smul_comm ((-1 : ℤ) ^ (t + 1)) p, hp_im, smul_zero, smul_zero]
  rw [hmid, add_zero]

/-- Any conjugate of `SemidirectProduct.inl u₁` commutes with `SemidirectProduct.inl u₂`. -/
theorem sdp_conj_inl_comm_inl {M : Type*} [AddCommGroup M] {p : ℕ}
    {φ : Multiplicative (ZMod p) →* MulAut (Multiplicative M)}
    (g : Multiplicative M ⋊[φ] Multiplicative (ZMod p)) (u₁ u₂ : Multiplicative M) :
    ⁅g⁻¹ * (SemidirectProduct.inl u₁ : Multiplicative M ⋊[φ] Multiplicative (ZMod p)) * g,
      (SemidirectProduct.inl u₂ : Multiplicative M ⋊[φ] Multiplicative (ZMod p))⁆ = 1 := by
  let c := g⁻¹ * (SemidirectProduct.inl u₁ : Multiplicative M ⋊[φ] Multiplicative (ZMod p)) * g
  have hc_right : c.right = 1 := by change SemidirectProduct.rightHom c = 1; simp [c]
  have hc_inl : c = SemidirectProduct.inl c.left := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right c, hc_right]
    simp
  change ⁅c, SemidirectProduct.inl u₂⁆ = 1
  rw [hc_inl, commutatorElement_eq_one_iff_mul_comm, ← SemidirectProduct.inl.map_mul,
    ← SemidirectProduct.inl.map_mul, mul_comm]

/-- Every term `Group.blackburnSeq a b d` lies in `Subgroup.closure {a, b}`. -/
theorem blackburnSeq_mem_closure_pair {G : Type*} [Group G] (a b : G) :
    ∀ d : ℕ, Group.blackburnSeq a b d ∈ Subgroup.closure ({a, b} : Set G)
  | 0 => by rw [Group.blackburnSeq_zero]; exact Subgroup.subset_closure (by simp)
  | d + 1 => by
    have ha : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
    have ih := blackburnSeq_mem_closure_pair a b d
    rw [Group.blackburnSeq_succ, commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ih ha) (inv_mem ih)) (inv_mem ha)

/-- Lower central vanishing criterion for an abelian-by-cyclic group `G` acted upon by a
nilpotent endomorphism `δ ^ m = 0`. -/
theorem lowerCentralSeries_eq_bot_of_abelian_by_cyclic {G M : Type*} [Group G]
    [AddCommGroup M] (ι : Multiplicative M →* G) (δ : Module.End ℤ M) {a b : G} {b₀ : M}
    (hb : b = ι (Multiplicative.ofAdd b₀)) (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hcomm : ∀ v : M, ⁅ι (Multiplicative.ofAdd v), a⁆ = ι (Multiplicative.ofAdd (δ v)))
    {m : ℕ} (hm1 : 1 ≤ m) (hnilp : δ ^ m = 0) : (⊤ : Subgroup G).lowerCentralSeries m = ⊥ := by
  have hiter : ∀ {l : List G}, 2 ≤ l.length → (∀ x ∈ l, x ∈ ({a, b} : Set G)) →
      ∃ v : M, Group.iteratedCommutator l = ι (Multiplicative.ofAdd ((δ ^ (l.length - 1)) v)) := by
    intro l hl hmem; rcases l with _ | ⟨x, _ | ⟨y, xs⟩⟩
    · simp at hl
    · simp at hl
    · induction xs generalizing x y with
      | nil =>
        simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
        rw [pow_one δ, Group.iteratedCommutator_pair]
        rcases hmem x (List.mem_cons_self ..) with rfl | hx_eq <;>
          rcases hmem y (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with rfl | hy_eq
        · exact ⟨0, by simp⟩
        · rw [Set.mem_singleton_iff.mp hy_eq, hb, ← commutatorElement_inv, hcomm, ← map_inv,
            ← ofAdd_neg, ← map_neg]; exact ⟨-b₀, rfl⟩
        · rw [Set.mem_singleton_iff.mp hx_eq, hb, hcomm]; exact ⟨b₀, rfl⟩
        · rw [Set.mem_singleton_iff.mp hx_eq, Set.mem_singleton_iff.mp hy_eq, hb]
          exact ⟨0, by simp [commutatorElement_self]⟩
      | cons z zs ih =>
        obtain ⟨v, hv⟩ := ih y z (by simp) fun w hw ↦ hmem w (List.mem_cons_of_mem _ hw)
        rw [Group.iteratedCommutator_cons_cons, hv,
          show (x :: y :: z :: zs).length - 1 = ((y :: z :: zs).length - 1) + 1 by simp]
        rcases hmem x (List.mem_cons_self ..) with rfl | hx_eq
        · refine ⟨-v, ?_⟩; rw [← commutatorElement_inv, hcomm, end_pow_succ_apply δ, map_neg,
            map_neg, ofAdd_neg, map_inv]
        · rw [Set.mem_singleton_iff.mp hx_eq, hb]; refine ⟨0, ?_⟩
          rw [map_zero, ofAdd_zero, ι.map_one, commutatorElement_eq_one_iff_mul_comm,
            ← ι.map_mul, ← ι.map_mul, mul_comm]
  rw [Subgroup.lowerCentralSeries_eq_normalClosure_iteratedCommutator hgen m, eq_bot_iff]
  refine Subgroup.normalClosure_le_normal fun g ⟨l, hl, hlX, hg⟩ ↦ ?_
  subst hg; obtain ⟨v, hv⟩ := hiter (by omega) hlX
  rw [hv, show l.length - 1 = m by omega, hnilp, LinearMap.zero_apply, ofAdd_zero, ι.map_one]
  exact one_mem _

/-! ### 2. Concrete Unipotent-Shift Group `MaximalClassExpPrime` (`maxclassexp.tex:152-157`) -/

/-- Standard basis vector $e_k$ in `Fin m → ZMod p`. -/
def stdVec (p m k : ℕ) : Fin m → ZMod p := fun i ↦ if (i : ℕ) = k then 1 else 0

@[simp]
theorem stdVec_apply (p m k : ℕ) (i : Fin m) :
    stdVec p m k i = if (i : ℕ) = k then 1 else 0 := by rw [stdVec]

/-- Definitional unfolding of `stdVec`. -/
theorem stdVec_def (p m k : ℕ) :
    stdVec p m k = fun i : Fin m ↦ if (i : ℕ) = k then 1 else 0 := by
  funext i; exact stdVec_apply p m k i

private def upperShift (p m : ℕ) : Module.End ℤ (Fin m → ZMod p) where
  toFun v i := if h : (i : ℕ) + 1 < m then v ⟨(i : ℕ) + 1, h⟩ else 0
  map_add' v w := funext fun i ↦ by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := funext fun i ↦ by simp only [RingHom.id_apply, Pi.smul_apply]; split_ifs <;> simp

private lemma upperShift_pow_apply (p m : ℕ) : ∀ (d : ℕ) (v : Fin m → ZMod p) (i : Fin m),
    ((upperShift p m ^ d) v) i = if h : (i : ℕ) + d < m then v ⟨(i : ℕ) + d, h⟩ else 0
  | 0, v, i => by simp [i.isLt]
  | d + 1, v, i => by
    rw [end_pow_succ_apply (upperShift p m)]
    change (if h : (i : ℕ) + 1 < m then ((upperShift p m ^ d) v) ⟨(i : ℕ) + 1, h⟩ else 0) = _
    by_cases h1 : (i : ℕ) + (d + 1) < m
    · have h0 : (i : ℕ) + 1 < m := by omega
      have h0d : (⟨(i : ℕ) + 1, h0⟩ : Fin m).1 + d < m := by simp; omega
      simp only [h0, h1, ↓reduceDIte, upperShift_pow_apply p m d v ⟨(i : ℕ) + 1, h0⟩, h0d]
      exact congrArg v (Fin.ext (by simp; omega))
    · simp only [h1, ↓reduceDIte]; split_ifs with h0
      · rw [upperShift_pow_apply p m d v ⟨(i : ℕ) + 1, h0⟩]
        simp [show ¬ (⟨(i : ℕ) + 1, h0⟩ : Fin m).1 + d < m by simp; omega]
      · rfl

private lemma upperShift_pow_eq_zero {p m d : ℕ} (hmd : m ≤ d) : upperShift p m ^ d = 0 :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    rw [upperShift_pow_apply, LinearMap.zero_apply, Pi.zero_apply]
    simp [show ¬ (i : ℕ) + d < m by omega]

private lemma upperShift_pow_stdVec {p m k d : ℕ} (hkm : k < m) (hdk : d ≤ k) :
    (upperShift p m ^ d) (stdVec p m k) = stdVec p m (k - d) := by
  funext i; rw [upperShift_pow_apply]; dsimp only [stdVec]
  by_cases hi : (i : ℕ) + d < m
  · simp only [hi, ↓reduceDIte]
    by_cases hik : (i : ℕ) + d = k
    · simp only [hik, ↓reduceIte]; simp [show (i : ℕ) = k - d by omega]
    · simp [hik, show (i : ℕ) ≠ k - d by omega]
  · simp [hi, show (i : ℕ) ≠ k - d by omega]

/-- Unipotent shift action of $\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ on
$\mathrm{Multiplicative}((\mathbb{Z}/p\mathbb{Z})^{n-1})$ (`maxclassexp.tex:152-157`). -/
def unipotentShiftHom (p n : ℕ) :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (Fin (n - 1) → ZMod p)) :=
  unipotentHom p (n - 1) (upperShift p (n - 1)) (upperShift_pow_eq_zero le_rfl)
    (fun v ↦ funext fun _ ↦ by simp)

/-- Concrete maximal-class $p$-group $(\mathbb{Z}/p\mathbb{Z})^{n-1} \rtimes
(\mathbb{Z}/p\mathbb{Z})$ of order $p^n$ and (for $3 \le n \le p$) exponent $p$
(`maxclassexp.tex:152-157`). -/
@[expose] def MaximalClassExpPrime (p n : ℕ) : Type :=
  Multiplicative (Fin (n - 1) → ZMod p) ⋊[unipotentShiftHom p n] Multiplicative (ZMod p)

/-- Group structure on `MaximalClassExpPrime p n`. -/
instance instGroupMaximalClassExpPrime (p n : ℕ) : Group (MaximalClassExpPrime p n) :=
  inferInstanceAs (Group (Multiplicative (Fin (n - 1) → ZMod p) ⋊[unipotentShiftHom p n]
    Multiplicative (ZMod p)))

private def expPrimeInl (p n : ℕ) :
    Multiplicative (Fin (n - 1) → ZMod p) →* MaximalClassExpPrime p n := SemidirectProduct.inl

private def expPrimeInr (p n : ℕ) :
    Multiplicative (ZMod p) →* MaximalClassExpPrime p n := SemidirectProduct.inr

/-- First generator $a$ of `MaximalClassExpPrime p n` (`maxclassexp.tex:154`). -/
def maximalClassExpPrimeGenA (p n : ℕ) : MaximalClassExpPrime p n :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p))

/-- Second generator $b$ of `MaximalClassExpPrime p n` (`maxclassexp.tex:154`). -/
def maximalClassExpPrimeGenB (p n : ℕ) : MaximalClassExpPrime p n :=
  SemidirectProduct.inl (Multiplicative.ofAdd (stdVec p (n - 1) (n - 2)))

/-- `MaximalClassExpPrime p n` has cardinality $p^n$ whenever $p \ne 0$ and $3 \le n$. -/
theorem natCard_maximalClassExpPrime (p n : ℕ) [NeZero p] (hn : 3 ≤ n) :
    Nat.card (MaximalClassExpPrime p n) = p ^ n := by
  have hz : Nat.card (ZMod p) = p := (Nat.card_eq_fintype_card).trans (ZMod.card p)
  rw [MaximalClassExpPrime, SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_fun, hz, Nat.card_fin, ← pow_succ,
    Nat.sub_add_cancel (by omega)]

private lemma commutator_inl_genA {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : n ≤ p + 1)
    (v : Fin (n - 1) → ZMod p) :
    ⁅expPrimeInl p n (Multiplicative.ofAdd v), maximalClassExpPrimeGenA p n⁆ =
      expPrimeInl p n (Multiplicative.ofAdd (upperShift p (n - 1) v)) := by
  have ha : maximalClassExpPrimeGenA p n = expPrimeInl p n (Multiplicative.ofAdd 0) *
      expPrimeInr p n (Multiplicative.ofAdd (1 : ZMod p)) := by
    rw [maximalClassExpPrimeGenA, ofAdd_zero, (expPrimeInl p n).map_one, one_mul]; rfl
  rw [ha]; exact sdp_commutator_inl_mul_inr (upperShift p (n - 1)) (upperShift_pow_eq_zero le_rfl)
    (fun w ↦ funext fun _ ↦ by simp) hp hp2 (by omega) 0 v

private lemma blackburnSeq_maximalClassExpPrime {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : n ≤ p + 1) (d : ℕ) :
    Group.blackburnSeq (maximalClassExpPrimeGenA p n) (maximalClassExpPrimeGenB p n) d =
      expPrimeInl p n
        (Multiplicative.ofAdd ((upperShift p (n - 1) ^ d) (stdVec p (n - 1) (n - 2)))) := by
  induction d with
  | zero =>
    rw [Group.blackburnSeq_zero, pow_zero (upperShift p (n - 1)), one_apply_eq_self,
      maximalClassExpPrimeGenB]; rfl
  | succ d ih =>
    rw [Group.blackburnSeq_succ, ih, commutator_inl_genA hp hp2 hn,
      ← end_pow_succ_apply (upperShift p (n - 1))]

private lemma genA_mul_genB_pow_prime {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : n ≤ p + 1) :
    (maximalClassExpPrimeGenA p n * maximalClassExpPrimeGenB p n) ^ p =
      expPrimeInl p n
        (Multiplicative.ofAdd ((upperShift p (n - 1) ^ (p - 1)) (stdVec p (n - 1) (n - 2)))) := by
  let b₀ := stdVec p (n - 1) (n - 2); let D := upperShift p (n - 1)
  have hp_zero : ∀ w : Fin (n - 1) → ZMod p, p • w = 0 := fun w ↦ funext fun _ ↦ by simp
  have hab : maximalClassExpPrimeGenA p n * maximalClassExpPrimeGenB p n =
      expPrimeInl p n (Multiplicative.ofAdd ((1 - D) b₀)) *
        expPrimeInr p n (Multiplicative.ofAdd (1 : ZMod p)) := by
    have h1 := unipotentHom_apply D (upperShift_pow_eq_zero le_rfl)
      (fun v ↦ funext fun _ ↦ by simp) hp hp2 (by omega : n - 1 ≤ p) 1 b₀
    rw [Nat.cast_one, pow_one] at h1; rw [maximalClassExpPrimeGenA, maximalClassExpPrimeGenB]
    exact (sdp_inr_mul_inl _ _).trans (congrArg (· * _) (congrArg _ h1))
  rw [hab]; refine (sdp_inl_mul_inr_pow_prime D (upperShift_pow_eq_zero le_rfl)
    (fun v ↦ funext fun _ ↦ by simp) hp hp2 (by omega : n - 1 ≤ p) ((1 - D) b₀)).trans ?_
  congr 2; rw [hp_zero, zero_add, LinearMap.sub_apply, one_apply_eq_self, map_sub,
    ← end_pow_succ'_apply D, show p - 1 + 1 = p by omega,
    upperShift_pow_eq_zero (by omega : n - 1 ≤ p), LinearMap.zero_apply, sub_zero]

private lemma closure_gens_maximalClassExpPrime {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hn : n ≤ p + 1) :
    Subgroup.closure ({maximalClassExpPrimeGenA p n, maximalClassExpPrimeGenB p n} :
      Set (MaximalClassExpPrime p n)) = ⊤ := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  let H := Subgroup.closure
    ({maximalClassExpPrimeGenA p n, maximalClassExpPrimeGenB p n} : Set (MaximalClassExpPrime p n))
  have ha : maximalClassExpPrimeGenA p n ∈ H := Subgroup.subset_closure (by simp)
  have hbasis : ∀ j : Fin (n - 1),
      expPrimeInl p n (Multiplicative.ofAdd (stdVec p (n - 1) j.1)) ∈ H := fun j ↦ by
    have h1 := blackburnSeq_mem_closure_pair (maximalClassExpPrimeGenA p n)
      (maximalClassExpPrimeGenB p n) (n - 2 - j.1)
    rwa [blackburnSeq_maximalClassExpPrime hp hp2 hn,
      upperShift_pow_stdVec (by omega) (by have := j.2; omega),
      show n - 2 - (n - 2 - j.1) = j.1 by have := j.2; omega] at h1
  have hinl : ∀ v : Fin (n - 1) → ZMod p, expPrimeInl p n (Multiplicative.ofAdd v) ∈ H := fun v ↦ by
    have hv : v = ∑ j : Fin (n - 1), (v j).val • stdVec p (n - 1) j.1 := funext fun i ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [stdVec]
      · intro j _ hji; simp [stdVec, Fin.val_ne_of_ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hv]; refine Finset.sum_induction _ (fun w ↦ expPrimeInl p n (Multiplicative.ofAdd w) ∈ H)
      (fun x y hx hy ↦ by rw [ofAdd_add, (expPrimeInl p n).map_mul]; exact mul_mem hx hy)
      (by rw [ofAdd_zero, (expPrimeInl p n).map_one]; exact one_mem H) fun j _ ↦ ?_
    rw [ofAdd_nsmul, (expPrimeInl p n).map_pow]; exact pow_mem (hbasis j) (v j).val
  refine eq_top_iff.mpr fun g _ ↦ ?_; rw [(SemidirectProduct.inl_left_mul_inr_right g).symm]
  have hinr_g : expPrimeInr p n g.right ∈ H := by
    set t := Multiplicative.toAdd g.right
    have ht : expPrimeInr p n g.right = (maximalClassExpPrimeGenA p n) ^ t.val := by
      rw [maximalClassExpPrimeGenA]
      change expPrimeInr p n g.right = (expPrimeInr p n (Multiplicative.ofAdd 1)) ^ t.val
      rw [← (expPrimeInr p n).map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val, ofAdd_toAdd]
    rw [ht]; exact pow_mem ha t.val
  have hinl_g : expPrimeInl p n g.left ∈ H := by
    rw [← ofAdd_toAdd g.left]; exact hinl (Multiplicative.toAdd g.left)
  exact mul_mem hinl_g hinr_g

private lemma isMaximalClassPGroup_maximalClassExpPrime_of_le_succ {p n : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (hn3 : 3 ≤ n) (hn : n ≤ p + 1) :
    IsMaximalClassPGroup p (MaximalClassExpPrime p n) := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have hcard := natCard_maximalClassExpPrime p n hn3
  have hbot : (⊤ : Subgroup (MaximalClassExpPrime p n)).lowerCentralSeries (n - 1) = ⊥ :=
    lowerCentralSeries_eq_bot_of_abelian_by_cyclic (expPrimeInl p n) (upperShift p (n - 1))
      (by rw [maximalClassExpPrimeGenB]; rfl) (closure_gens_maximalClassExpPrime hp2 hn3 hn)
      (commutator_inl_genA hp hp2 hn) (by omega) (upperShift_pow_eq_zero le_rfl)
  have : Group.IsNilpotent (MaximalClassExpPrime p n) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n - 1, hbot⟩
  have hle := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
  have hnle : ¬ Group.nilpotencyClass (MaximalClassExpPrime p n) ≤ n - 2 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]; intro hbot2
    have hmem := Group.blackburnSeq_mem_lowerCentralSeries (maximalClassExpPrimeGenA p n)
      (maximalClassExpPrimeGenB p n) (n - 2)
    rw [hbot2, Subgroup.mem_bot, blackburnSeq_maximalClassExpPrime hp hp2 hn,
      upperShift_pow_stdVec (by omega) le_rfl, Nat.sub_self] at hmem
    have hcoord : stdVec p (n - 1) 0 ⟨0, by omega⟩ = 0 :=
      congrArg (fun x : MaximalClassExpPrime p n ↦ Multiplicative.toAdd x.left ⟨0, by omega⟩) hmem
    simp only [stdVec, ↓reduceIte] at hcoord; exact one_ne_zero hcoord
  exact isMaximalClassPGroup_iff.mpr ⟨n, hn3, hcard, by omega⟩

/-- For any odd prime $p > 2$ and $3 \le n \le p$, `MaximalClassExpPrime p n` is a maximal-class
$p$-group (`maxclassexp.tex:155-156`). -/
theorem isMaximalClassPGroup_maximalClassExpPrime {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnp : n ≤ p) : IsMaximalClassPGroup p (MaximalClassExpPrime p n) :=
  isMaximalClassPGroup_maximalClassExpPrime_of_le_succ hp2 hn3 (by omega)

private lemma genA_pow_prime_eq_one {p n : ℕ} :
    maximalClassExpPrimeGenA p n ^ p = 1 := by
  change (expPrimeInr p n (Multiplicative.ofAdd (1 : ZMod p))) ^ p = 1
  rw [← (expPrimeInr p n).map_pow, ← ofAdd_nsmul, show p • (1 : ZMod p) = 0 by simp, ofAdd_zero,
    (expPrimeInr p n).map_one]

/-- For any odd prime $p > 2$ and $3 \le n \le p$, `MaximalClassExpPrime p n` has exponent $p$
(`maxclassexp.tex:156-157`). -/
theorem exponent_maximalClassExpPrime {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnp : n ≤ p) : Monoid.exponent (MaximalClassExpPrime p n) = p := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have hMax := isMaximalClassPGroup_maximalClassExpPrime hp2 hn3 hnp
  have : Group.IsNilpotent (MaximalClassExpPrime p n) := hMax.isNilpotent
  have : Nontrivial (MaximalClassExpPrime p n) := hMax.nontrivial
  have hcl := hMax.nilpotencyClass_eq_of_natCard_eq_pow (natCard_maximalClassExpPrime p n hn3)
  have hall : ∀ g : MaximalClassExpPrime p n, g ^ p = 1 := by
    refine forall_pow_prime_eq_one_of_nilpotencyClass_lt hp (by omega)
      (closure_gens_maximalClassExpPrime hp2 hn3 (by omega)) ?_
    rintro g (rfl | hgb)
    · exact genA_pow_prime_eq_one
    · rw [Set.mem_singleton_iff.mp hgb]
      change (expPrimeInl p n (Multiplicative.ofAdd (stdVec p (n - 1) (n - 2)))) ^ p = 1
      rw [← (expPrimeInl p n).map_pow, ← ofAdd_nsmul,
        show p • stdVec p (n - 1) (n - 2) = 0 from funext fun _ ↦ by simp, ofAdd_zero,
        (expPrimeInl p n).map_one]
  refine (hp.eq_one_or_self_of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one hall)).resolve_left
    fun h1 ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (1 : MaximalClassExpPrime p n)
  exact hx (by rw [← pow_one x, ← h1, Monoid.pow_exponent_eq_one])

/-- Verification of the generating set and presentation relations of `maxclassexp.tex:154` on
`MaximalClassExpPrime p n` for $p > 2$ prime and $3 \le n \le p$. -/
theorem maximalClassExpPrime_generators_relations {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnp : n ≤ p) :
    Subgroup.closure ({maximalClassExpPrimeGenA p n, maximalClassExpPrimeGenB p n} :
        Set (MaximalClassExpPrime p n)) = ⊤ ∧
      maximalClassExpPrimeGenA p n ^ p = 1 ∧
      (maximalClassExpPrimeGenA p n * maximalClassExpPrimeGenB p n) ^ p = 1 ∧
      (∀ i : ℕ, ⁅(maximalClassExpPrimeGenA p n)⁻¹ ^ i * maximalClassExpPrimeGenB p n *
        maximalClassExpPrimeGenA p n ^ i, maximalClassExpPrimeGenB p n⁆ = 1) ∧
      Group.blackburnSeq (maximalClassExpPrimeGenA p n) (maximalClassExpPrimeGenB p n)
        (n - 1) = 1 := by
  have hp : p.Prime := Fact.out
  refine ⟨closure_gens_maximalClassExpPrime hp2 hn3 (by omega), genA_pow_prime_eq_one, ?_, ?_, ?_⟩
  · rw [genA_mul_genB_pow_prime hp hp2 (by omega), upperShift_pow_eq_zero (by omega),
      LinearMap.zero_apply, ofAdd_zero, (expPrimeInl p n).map_one]
  · intro i; rw [inv_pow, maximalClassExpPrimeGenB]
    exact sdp_conj_inl_comm_inl (maximalClassExpPrimeGenA p n ^ i) _ _
  · rw [blackburnSeq_maximalClassExpPrime hp hp2 (by omega), upperShift_pow_eq_zero le_rfl,
      LinearMap.zero_apply, ofAdd_zero, (expPrimeInl p n).map_one]

/-- Calibration properties of `MaximalClassExpPrime p (p + 1)` for `maxclassexp.tex:125-148`:
`γ_p(W) = ⊥`, `[W, W]` has exponent dividing `p`, `a ^ p = b ^ p = 1`,
`(a * b) ^ p = [b,_{p-1} a]`, every `[b, _j a]` commutes with `b`, and `[b,_{p-1} a] ^ k = 1`
forces `p ∣ k`. -/
theorem maximalClassExpPrime_pow_prime_succ_calibration {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    let W := MaximalClassExpPrime p (p + 1)
    let a : W := maximalClassExpPrimeGenA p (p + 1)
    let b : W := maximalClassExpPrimeGenB p (p + 1)
    (⊤ : Subgroup W).lowerCentralSeries p = ⊥ ∧
    (∀ z ∈ (⊤ : Subgroup W).lowerCentralSeries 1, z ^ p = 1) ∧
    a ^ p = 1 ∧ b ^ p = 1 ∧ (a * b) ^ p = Group.blackburnSeq a b (p - 1) ∧
    (∀ j : ℕ, ⁅Group.blackburnSeq a b j, b⁆ = 1) ∧
    (∀ k : ℤ, Group.blackburnSeq a b (p - 1) ^ k = 1 → (p : ℤ) ∣ k) := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  let W := MaximalClassExpPrime p (p + 1)
  let a : W := maximalClassExpPrimeGenA p (p + 1)
  let b : W := maximalClassExpPrimeGenB p (p + 1)
  have hMax := isMaximalClassPGroup_maximalClassExpPrime_of_le_succ (p := p) (n := p + 1)
    hp2 (by omega) le_rfl
  have : Group.IsNilpotent W := hMax.isNilpotent
  have hcl : Group.nilpotencyClass W = p := by
    simpa using hMax.nilpotencyClass_eq_of_natCard_eq_pow
      (natCard_maximalClassExpPrime p (p + 1) (by omega))
  have hbot : (⊤ : Subgroup W).lowerCentralSeries p = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl.le
  have hcomm_pow : ∀ z ∈ (⊤ : Subgroup W).lowerCentralSeries 1, z ^ p = 1 := fun z hz ↦ by
    have hz_comm : z ∈ commutator W := by rwa [← Subgroup.top_lowerCentralSeries_one]
    let rHomW : W →* Multiplicative (ZMod p) := SemidirectProduct.rightHom
    have hright1 : z.right = 1 := by
      refine (?_ : commutator W ≤ rHomW.ker) hz_comm
      rw [_root_.commutator_def, Subgroup.commutator_le]; intro x _ y _
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    have hzinl : z = expPrimeInl p (p + 1) z.left := by
      have hdec : expPrimeInl p (p + 1) z.left * expPrimeInr p (p + 1) z.right = z :=
        SemidirectProduct.inl_left_mul_inr_right z
      rw [hright1, (expPrimeInr p (p + 1)).map_one, mul_one] at hdec; exact hdec.symm
    rw [hzinl, ← (expPrimeInl p (p + 1)).map_pow, ← ofAdd_toAdd z.left, ← ofAdd_nsmul,
      show p • Multiplicative.toAdd z.left = 0 from funext fun _ ↦ by simp,
      ofAdd_zero, (expPrimeInl p (p + 1)).map_one]
  have hbp : b ^ p = 1 := by
    change (expPrimeInl p (p + 1) (Multiplicative.ofAdd (stdVec p p (p - 1)))) ^ p = 1
    rw [← (expPrimeInl p (p + 1)).map_pow, ← ofAdd_nsmul,
      show p • stdVec p p (p - 1) = 0 from funext fun _ ↦ by simp,
      ofAdd_zero, (expPrimeInl p (p + 1)).map_one]
  have habp : (a * b) ^ p = Group.blackburnSeq a b (p - 1) := by
    change (maximalClassExpPrimeGenA p (p + 1) * maximalClassExpPrimeGenB p (p + 1)) ^ p = _
    rw [genA_mul_genB_pow_prime hp hp2 le_rfl, blackburnSeq_maximalClassExpPrime hp hp2 le_rfl]
  have hcomm_b : ∀ j : ℕ, ⁅Group.blackburnSeq a b j, b⁆ = 1 := fun j ↦ by
    change ⁅Group.blackburnSeq (maximalClassExpPrimeGenA p (p + 1))
      (maximalClassExpPrimeGenB p (p + 1)) j, maximalClassExpPrimeGenB p (p + 1)⁆ = 1
    rw [blackburnSeq_maximalClassExpPrime hp hp2 le_rfl,
      show maximalClassExpPrimeGenB p (p + 1) =
        expPrimeInl p (p + 1) (Multiplicative.ofAdd (stdVec p p (p - 1))) by
          rw [maximalClassExpPrimeGenB]; rfl,
      commutatorElement_eq_one_iff_mul_comm, ← (expPrimeInl p (p + 1)).map_mul,
      ← (expPrimeInl p (p + 1)).map_mul, mul_comm]
  have hdvd_k : ∀ k : ℤ, Group.blackburnSeq a b (p - 1) ^ k = 1 → (p : ℤ) ∣ k := fun k hk ↦ by
    have hu_eq : Group.blackburnSeq a b (p - 1) =
        expPrimeInl p (p + 1) (Multiplicative.ofAdd (stdVec p (p + 1 - 1) 0)) := by
      change Group.blackburnSeq (maximalClassExpPrimeGenA p (p + 1))
        (maximalClassExpPrimeGenB p (p + 1)) (p - 1) = _
      rw [blackburnSeq_maximalClassExpPrime hp hp2 le_rfl,
        upperShift_pow_stdVec (by omega) (by omega), show p + 1 - 2 - (p - 1) = 0 by omega]
    rw [hu_eq, ← (expPrimeInl p (p + 1)).map_zpow, ← ofAdd_zsmul] at hk
    have hcoord : (k • stdVec p (p + 1 - 1) 0) ⟨0, by omega⟩ = 0 :=
      congrArg (fun g : W ↦ Multiplicative.toAdd g.left ⟨0, by omega⟩) hk
    simp only [Pi.smul_apply, stdVec, ↓reduceIte, zsmul_eq_mul, mul_one] at hcoord
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hcoord
  exact ⟨hbot, hcomm_pow, genA_pow_prime_eq_one, hbp, habp, hcomm_b, hdvd_k⟩

end Papers.arxiv_2607_21041

end
