module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushka Tonapi and Dana Paquin,
   "On Coprime-Preserving Transformations and Dynamic Coprime Labeling" ("Dynamic Coprime
   Labeling: A Novel Framework for Time-Sensitive Networks"), arXiv:2603.22552 (v1),
   https://arxiv.org/abs/2603.22552v1. Original paper copyright (c) 2026 Anushka Tonapi and Dana
   Paquin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.ZMod.Units
public import Papers.arxiv_2603_22552.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Affine Dynamic Coprime Labeling Map $g(x) = p x + 1$

This module formalizes the alternate affine dynamic coprime labeling transformation
$g(x) = p x + 1$ from Anushka Tonapi and Dana Paquin, *Dynamic Coprime Labeling: A Novel
Framework for Time-Sensitive Networks* (`arXiv:2603.22552v1`, `Tonapi.tex`, Theorem 5.1):

1. **The affine transformation $g(x) = p x + 1$ and its iterates**:
   - `affineDCLMap p` and geometric shift `affineDCLShift p t`
     ($c_t = \sum_{j < t} p^j = (p^t - 1)/(p - 1)$), closed-form iterates
     `coe_iterate_affineDCLMap`, the multiplicative conjugates identity
     `sub_one_mul_iterate_affineDCLMap_add_one`, and failure of global coprime preservation
     `not_isCoprimePreserving_affineDCLMap`.
2. **Subgroup-avoidance criterion for affine dynamic coprime labelings**:
   - Subgroup-avoidance predicate `AvoidsPrimePowerSubgroup`, sufficiency
     `isDynamicCoprimeLabeling_evolveLabeling_affineDCLMap`, and the bidirectional
     if-and-only-if characterization
     `isDynamicCoprimeLabeling_evolveLabeling_affineDCLMap_iff`.
3. **Intended-domain non-vacuity and sharpness witnesses**:
   - Concrete valid dynamic coprime labeling `c3AffineTwoLabeling` (`![9, 16, 23]`) on
     `cycleGraph 3` under `affineDCLMap 2` (`isDynamicCoprimeLabeling_c3AffineTwoLabeling`), and
     the sharpness counterexample `p2AffineFailLabeling` (`![1, 8]`) on `pathGraph 2`
     (`not_isDynamicCoprimeLabeling_p2AffineFailLabeling`).
-/

public section

namespace Papers.arxiv_2603_22552

open SimpleGraph

/-! ### 1. The Affine Transformation $g(x) = p x + 1$ and Its Iterates -/

/-- The affine transformation `x ↦ p * x + 1` on `ℕ+`. -/
@[expose] def affineDCLMap (p : ℕ) (x : ℕ+) : ℕ+ := ⟨p * (x : ℕ) + 1, Nat.succ_pos _⟩

theorem affineDCLMap_def (p : ℕ) (x : ℕ+) :
    affineDCLMap p x = ⟨p * (x : ℕ) + 1, Nat.succ_pos _⟩ := rfl

@[simp, grind =] theorem coe_affineDCLMap (p : ℕ) (x : ℕ+) :
    (affineDCLMap p x : ℕ) = p * (x : ℕ) + 1 := rfl

/-- For every `p ≥ 1`, `affineDCLMap p` (`x ↦ p * x + 1`) is injective on `ℕ+`. -/
theorem affineDCLMap_injective {p : ℕ} (hp : 1 ≤ p) : Function.Injective (affineDCLMap p) := by
  intro a b hab
  have hval : p * (a : ℕ) + 1 = p * (b : ℕ) + 1 := congrArg PNat.val hab
  exact PNat.eq (Nat.eq_of_mul_eq_mul_left hp (Nat.succ_inj.mp hval))

/-- Geometric shift $c_t = \sum_{j = 0}^{t - 1} p^j$ appearing in the `t`-th iterate
$(g^t)(x) = p^t x + c_t$ of `affineDCLMap p`. -/
@[expose] def affineDCLShift (p t : ℕ) : ℕ := ∑ j ∈ Finset.range t, p ^ j

theorem affineDCLShift_def (p t : ℕ) : affineDCLShift p t = ∑ j ∈ Finset.range t, p ^ j := rfl

@[simp, grind =] theorem affineDCLShift_zero (p : ℕ) : affineDCLShift p 0 = 0 := by
  simp [affineDCLShift_def]

/-- Additive step identity $c_{t + 1} = c_t + p^t$ for `affineDCLShift`. -/
theorem affineDCLShift_succ (p t : ℕ) :
    affineDCLShift p (t + 1) = affineDCLShift p t + p ^ t :=
  Finset.sum_range_succ (fun j ↦ p ^ j) t

/-- Affine recurrence $c_{t + 1} = p c_t + 1$ for `affineDCLShift`. -/
theorem affineDCLShift_succ_eq_mul_add_one (p t : ℕ) :
    affineDCLShift p (t + 1) = p * affineDCLShift p t + 1 := by
  rw [affineDCLShift_def, Finset.sum_range_succ', pow_zero]
  simp only [pow_succ', ← Finset.mul_sum, affineDCLShift_def]

/-- Telescoping identity $(p - 1) c_t = p^t - 1$ for `1 ≤ p` and all `t : ℕ`. -/
theorem mul_affineDCLShift_eq {p : ℕ} (hp : 1 ≤ p) (t : ℕ) :
    (p - 1) * affineDCLShift p t = p ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpt : 1 ≤ p ^ t := Nat.one_le_pow t p hp
    have hpmul : p ^ t ≤ p * p ^ t := Nat.le_mul_of_pos_left (p ^ t) hp
    rw [affineDCLShift_succ, mul_add, ih, Nat.sub_mul, one_mul, pow_succ']
    omega

/-- Closed-form quotient $c_t = (p^t - 1) / (p - 1)$ for `2 ≤ p` and all `t : ℕ`. -/
theorem affineDCLShift_eq_div {p : ℕ} (hp : 2 ≤ p) (t : ℕ) :
    affineDCLShift p t = (p ^ t - 1) / (p - 1) := by
  rw [← mul_affineDCLShift_eq (by omega : 1 ≤ p) t, Nat.mul_div_right _ (by omega : 0 < p - 1)]

/-- Closed form $((g^t)(x) : \mathbb{N}) = p^t x + c_t$ for the `t`-th iterate of
`affineDCLMap p`. -/
theorem coe_iterate_affineDCLMap (p t : ℕ) (x : ℕ+) :
    ((affineDCLMap p)^[t] x : ℕ) = p ^ t * (x : ℕ) + affineDCLShift p t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ', Function.comp_apply, coe_affineDCLMap, ih,
      affineDCLShift_succ_eq_mul_add_one, pow_succ']
    ring

/-- Multiplicative conjugates identity $(p - 1) g^t(x) + 1 = p^t ((p - 1) x + 1)$ for `1 ≤ p`. -/
theorem sub_one_mul_iterate_affineDCLMap_add_one {p : ℕ} (hp : 1 ≤ p) (t : ℕ) (x : ℕ+) :
    (p - 1) * ((affineDCLMap p)^[t] x : ℕ) + 1 = p ^ t * ((p - 1) * (x : ℕ) + 1) := by
  have hpt : 1 ≤ p ^ t := Nat.one_le_pow t p hp
  have hcomm : (p - 1) * (p ^ t * (x : ℕ)) = p ^ t * ((p - 1) * (x : ℕ)) := by ring
  rw [coe_iterate_affineDCLMap, mul_add, mul_affineDCLShift_eq hp t, hcomm, mul_add, mul_one]
  omega

/-- For every `p ≥ 1`, there exist distinct coprime positive integers `a ≠ b` (witnessed by `a = 1`
and `b = p + 2`, where `g(1) = p + 1` and `g(p + 2) = (p + 1)^2`) whose images under
`affineDCLMap p` are not coprime. -/
theorem exists_ne_coprime_not_coprime_affineDCLMap {p : ℕ} (hp : 1 ≤ p) :
    ∃ a b : ℕ+, a ≠ b ∧ a.Coprime b ∧ ¬ (affineDCLMap p a).Coprime (affineDCLMap p b) := by
  let b : ℕ+ := ⟨p + 2, by omega⟩
  refine ⟨1, b, fun h ↦ ?_, PNat.coprime_coe.mp (Nat.coprime_one_left _), ?_⟩
  · have hval : 1 = p + 2 := congrArg PNat.val h
    omega
  · rw [← PNat.coprime_coe, coe_affineDCLMap, coe_affineDCLMap]
    intro hcop
    have hsq : p * (b : ℕ) + 1 = (p + 1) * (p + 1) := by dsimp [b]; ring
    have h1 : p * ((1 : ℕ+) : ℕ) + 1 = p + 1 := by simp
    rw [h1, hsq] at hcop
    have hdvd : p + 1 ∣ Nat.gcd (p + 1) ((p + 1) * (p + 1)) :=
      Nat.dvd_gcd dvd_rfl (dvd_mul_left _ _)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
    omega

/-- For every prime `p`, `affineDCLMap p` is not globally coprime-preserving on `ℕ+`. -/
theorem not_isCoprimePreserving_affineDCLMap {p : ℕ} (hp : p.Prime) :
    ¬ IsCoprimePreserving (affineDCLMap p) := by
  intro hg
  obtain ⟨a, b, _, hab, hnot⟩ := exists_ne_coprime_not_coprime_affineDCLMap hp.one_le
  exact hnot (hg.coprime hab)

/-! ### 2. Subgroup-Avoidance Criterion for Affine Dynamic Coprime Labelings -/

section AffineDCL

/-- Subgroup-avoidance condition modulo `q`: the residue class of `(p - 1) * a + 1` does not belong
to the cyclic subgroup `⟨p⟩ ⊆ (ZMod q)ˣ` generated by `p` modulo `q` (holding vacuously whenever `p`
is not a unit modulo `q`, such as when `q = p`). -/
def AvoidsPrimePowerSubgroup (p a q : ℕ) : Prop :=
  ¬ ∃ up : (ZMod q)ˣ, (up : ZMod q) = p ∧
    ∃ k : ℤ, ((up ^ k : (ZMod q)ˣ) : ZMod q) = ((p - 1) * a + 1 : ℕ)

theorem avoidsPrimePowerSubgroup_def (p a q : ℕ) :
    AvoidsPrimePowerSubgroup p a q =
      (¬ ∃ up : (ZMod q)ˣ, (up : ZMod q) = p ∧
        ∃ k : ℤ, ((up ^ k : (ZMod q)ˣ) : ZMod q) = ((p - 1) * a + 1 : ℕ)) := by rfl

@[simp, grind =] theorem avoidsPrimePowerSubgroup_iff {p a q : ℕ} :
    AvoidsPrimePowerSubgroup p a q ↔
      ¬ ∃ up : (ZMod q)ˣ, (up : ZMod q) = p ∧
        ∃ k : ℤ, ((up ^ k : (ZMod q)ˣ) : ZMod q) = ((p - 1) * a + 1 : ℕ) := Iff.rfl

/-- When `q = p` is prime, `p` vanishes in `ZMod p` and cannot be a unit, so
`AvoidsPrimePowerSubgroup p a p` holds vacuously for every `a : ℕ`. -/
theorem avoidsPrimePowerSubgroup_of_prime_eq {p : ℕ} (hp : p.Prime) (a : ℕ) :
    AvoidsPrimePowerSubgroup p a p := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨up, hup, -⟩
  rw [ZMod.natCast_self] at hup
  exact Units.ne_zero up hup

private lemma zmod_natCast_eq_of_dvd_dist {a b q : ℕ} (hd : q ∣ Nat.dist a b) :
    (a : ZMod q) = (b : ZMod q) := by
  have hdist : ((Nat.dist a b : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  rcases le_total a b with hab | hba
  · have hb : b = a + Nat.dist a b := by rw [Nat.dist_eq_sub_of_le hab]; omega
    calc (a : ZMod q) = (a : ZMod q) + 0 := (add_zero _).symm
      _ = (a : ZMod q) + (Nat.dist a b : ZMod q) := by rw [hdist]
      _ = ((a + Nat.dist a b : ℕ) : ZMod q) := (Nat.cast_add a _).symm
      _ = (b : ZMod q) := by rw [← hb]
  · have ha : a = b + Nat.dist a b := by rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]; omega
    calc (a : ZMod q) = ((b + Nat.dist a b : ℕ) : ZMod q) := by rw [← ha]
      _ = (b : ZMod q) + (Nat.dist a b : ZMod q) := Nat.cast_add b _
      _ = (b : ZMod q) + 0 := by rw [hdist]
      _ = (b : ZMod q) := add_zero _

/-- If `q` divides `Nat.dist a b`, then `AvoidsPrimePowerSubgroup p a q` and
`AvoidsPrimePowerSubgroup p b q` are equivalent. -/
theorem avoidsPrimePowerSubgroup_congr_of_dvd_dist {p a b q : ℕ} (hd : q ∣ Nat.dist a b) :
    AvoidsPrimePowerSubgroup p a q ↔ AvoidsPrimePowerSubgroup p b q := by
  have heq : (((p - 1) * a + 1 : ℕ) : ZMod q) = (((p - 1) * b + 1 : ℕ) : ZMod q) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, zmod_natCast_eq_of_dvd_dist hd]
  simp only [avoidsPrimePowerSubgroup_iff, heq]

/-- For distinct primes `p ≠ q`, `AvoidsPrimePowerSubgroup p a q` holds if and only if
`((p - 1) * a + 1 : ℕ)` is distinct from `(ZMod.unitOfCoprime p _)^k` in `ZMod q` for every integer
exponent `k : ℤ`. -/
theorem avoidsPrimePowerSubgroup_iff_forall_zpow_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (a : ℕ) :
    AvoidsPrimePowerSubgroup p a q ↔
      ∀ k : ℤ,
        (((ZMod.unitOfCoprime p ((Nat.coprime_primes hp hq).mpr hne) ^ k : (ZMod q)ˣ) :
          ZMod q)) ≠ ((p - 1) * a + 1 : ℕ) := by
  let up₀ : (ZMod q)ˣ := ZMod.unitOfCoprime p ((Nat.coprime_primes hp hq).mpr hne)
  rw [avoidsPrimePowerSubgroup_iff]
  refine ⟨fun h k hk ↦ h ⟨up₀, ZMod.coe_unitOfCoprime p _, k, hk⟩, fun hall ⟨up, hup, k, hk⟩ ↦ ?_⟩
  have hup_eq : up = up₀ := Units.ext (hup.trans (ZMod.coe_unitOfCoprime p _).symm)
  rw [hup_eq] at hk
  exact hall k hk

private lemma dvd_natDist_of_dvd {q x y : ℕ} (hx : q ∣ x) (hy : q ∣ y) : q ∣ Nat.dist x y := by
  rcases le_total x y with hxy | hyx
  · rw [Nat.dist_eq_sub_of_le hxy]
    exact Nat.dvd_sub hy hx
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hyx]
    exact Nat.dvd_sub hx hy

private lemma natDist_iterate_affineDCLMap (p t : ℕ) (a b : ℕ+) :
    Nat.dist (((affineDCLMap p)^[t] a : ℕ)) (((affineDCLMap p)^[t] b : ℕ)) =
      p ^ t * Nat.dist (a : ℕ) (b : ℕ) := by
  rw [coe_iterate_affineDCLMap, coe_iterate_affineDCLMap]
  rcases le_total (a : ℕ) (b : ℕ) with hab | hba
  · have hle : p ^ t * (a : ℕ) + affineDCLShift p t ≤ p ^ t * (b : ℕ) + affineDCLShift p t :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (p ^ t) hab) _
    rw [Nat.dist_eq_sub_of_le hle, Nat.dist_eq_sub_of_le hab, Nat.add_sub_add_right,
      ← Nat.mul_sub_left_distrib]
  · have hle : p ^ t * (b : ℕ) + affineDCLShift p t ≤ p ^ t * (a : ℕ) + affineDCLShift p t :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (p ^ t) hba) _
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle, Nat.dist_comm (a : ℕ),
      Nat.dist_eq_sub_of_le hba, Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]

/-- If `f₀` is a static coprime labeling of `G`, `p` is prime, and for every adjacent pair `u, v`
and every prime `q` dividing `|f₀(u) - f₀(v)|` the residue `(p - 1) f₀(u) + 1` avoids the subgroup
generated by `p` in `(ZMod q)ˣ`, then evolving `f₀` under `affineDCLMap p` (`x ↦ p * x + 1`)
produces a dynamic coprime labeling of `G`. -/
theorem isDynamicCoprimeLabeling_evolveLabeling_affineDCLMap {V : Type*} {G : SimpleGraph V}
    {f₀ : V → ℕ+} {p : ℕ} (hf₀ : G.IsCoprimeLabeling f₀) (hp : p.Prime)
    (havoid : ∀ ⦃u v : V⦄, G.Adj u v → ∀ q : ℕ, q.Prime →
      q ∣ Nat.dist (f₀ u : ℕ) (f₀ v : ℕ) → AvoidsPrimePowerSubgroup p (f₀ u : ℕ) q) :
    IsDynamicCoprimeLabeling G (affineDCLMap p) (evolveLabeling (affineDCLMap p) f₀) := by
  have hinj : ∀ t : ℕ, Function.Injective (evolveLabeling (affineDCLMap p) f₀ t) :=
    fun t ↦ ((affineDCLMap_injective hp.one_le).iterate t).comp hf₀.injective
  refine isDynamicCoprimeLabeling_iff.mpr
    ⟨hf₀, hinj, evolveLabeling_succ (affineDCLMap p) f₀, fun t u v hadj ↦ ?_⟩
  rw [← PNat.coprime_coe]
  by_contra hnot
  set d := Nat.gcd (evolveLabeling (affineDCLMap p) f₀ t u : ℕ)
    (evolveLabeling (affineDCLMap p) f₀ t v : ℕ)
  have hd_ne : d ≠ 1 := fun h1 ↦ hnot (Nat.coprime_iff_gcd_eq_one.mpr h1)
  set q := d.minFac
  have hq : q.Prime := Nat.minFac_prime hd_ne
  have hq_d : q ∣ d := Nat.minFac_dvd d
  have hq_u : q ∣ (evolveLabeling (affineDCLMap p) f₀ t u : ℕ) :=
    hq_d.trans (Nat.gcd_dvd_left _ _)
  have hq_v : q ∣ (evolveLabeling (affineDCLMap p) f₀ t v : ℕ) :=
    hq_d.trans (Nat.gcd_dvd_right _ _)
  have hp_ne_q : p ≠ q := by
    intro hpq
    cases t with
    | zero =>
      have hp_d : p ∣ d := hpq ▸ hq_d
      exact hp.not_dvd_one ((hf₀.nat_coprime hadj).gcd_eq_one ▸ hp_d)
    | succ s =>
      have hp_u : p ∣ (evolveLabeling (affineDCLMap p) f₀ (s + 1) u : ℕ) := hpq ▸ hq_u
      rw [evolveLabeling_succ, Function.comp_apply, coe_affineDCLMap] at hp_u
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p _)).mp hp_u)
  have hq_dist_t : q ∣ p ^ t * Nat.dist (f₀ u : ℕ) (f₀ v : ℕ) :=
    (natDist_iterate_affineDCLMap p t (f₀ u) (f₀ v)) ▸ dvd_natDist_of_dvd hq_u hq_v
  have hcop_qp : q.Coprime (p ^ t) := ((Nat.coprime_primes hq hp).mpr hp_ne_q.symm).pow_right t
  have hq_dist : q ∣ Nat.dist (f₀ u : ℕ) (f₀ v : ℕ) := hcop_qp.dvd_of_dvd_mul_left hq_dist_t
  let up : (ZMod q)ˣ := ZMod.unitOfCoprime p ((Nat.coprime_primes hp hq).mpr hp_ne_q)
  have hft_zero : ((evolveLabeling (affineDCLMap p) f₀ t u : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hq_u
  have hid := congrArg (Nat.cast (R := ZMod q))
    (sub_one_mul_iterate_affineDCLMap_add_one hp.one_le t (f₀ u))
  change (((p - 1) * (evolveLabeling (affineDCLMap p) f₀ t u : ℕ) + 1 : ℕ) : ZMod q) =
    ((p ^ t * ((p - 1) * (f₀ u : ℕ) + 1) : ℕ) : ZMod q) at hid
  rw [Nat.cast_add, Nat.cast_mul, hft_zero, mul_zero, zero_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_pow] at hid
  have hup_t : ((up ^ t : (ZMod q)ˣ) : ZMod q) = (p : ZMod q) ^ t := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  have hinv_mul :
      ((up ^ (-(t : ℤ)) : (ZMod q)ˣ) : ZMod q) * ((up ^ t : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, ← zpow_natCast up t, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have htarget : ((up ^ (-(t : ℤ)) : (ZMod q)ˣ) : ZMod q) =
      (((p - 1) * (f₀ u : ℕ) + 1 : ℕ) : ZMod q) := by
    rw [← mul_one ((up ^ (-(t : ℤ)) : (ZMod q)ˣ) : ZMod q), hid, ← hup_t, ← mul_assoc, hinv_mul,
      one_mul]
  exact havoid hadj q hq hq_dist ⟨up, ZMod.coe_unitOfCoprime p _, -(t : ℤ), htarget⟩

/-- Exact bidirectional characterization of affine dynamic coprime labelings: for any static
coprime labeling `f₀` of `G` and prime `p`, `evolveLabeling (affineDCLMap p) f₀` is a dynamic
coprime labeling of `G` if and only if `AvoidsPrimePowerSubgroup p (f₀ u : ℕ) q` holds for every
adjacent pair `u, v` and every prime `q` dividing `Nat.dist (f₀ u : ℕ) (f₀ v : ℕ)`. -/
theorem isDynamicCoprimeLabeling_evolveLabeling_affineDCLMap_iff {V : Type*} {G : SimpleGraph V}
    {f₀ : V → ℕ+} {p : ℕ} (hf₀ : G.IsCoprimeLabeling f₀) (hp : p.Prime) :
    IsDynamicCoprimeLabeling G (affineDCLMap p) (evolveLabeling (affineDCLMap p) f₀) ↔
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ q : ℕ, q.Prime →
        q ∣ Nat.dist (f₀ u : ℕ) (f₀ v : ℕ) → AvoidsPrimePowerSubgroup p (f₀ u : ℕ) q := by
  refine ⟨fun hdcl u v hadj q hq hq_dist ↦ ?_,
    isDynamicCoprimeLabeling_evolveLabeling_affineDCLMap hf₀ hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  rintro ⟨up, hup, k, hk⟩
  suffices hex : ∃ t : ℕ, ((evolveLabeling (affineDCLMap p) f₀ t u : ℕ) : ZMod q) = 0 by
    obtain ⟨t, ht_u⟩ := hex
    have hab : ((f₀ u : ℕ) : ZMod q) = ((f₀ v : ℕ) : ZMod q) :=
      zmod_natCast_eq_of_dvd_dist hq_dist
    have ht_v : ((evolveLabeling (affineDCLMap p) f₀ t v : ℕ) : ZMod q) = 0 := by
      rw [evolveLabeling_apply, coe_iterate_affineDCLMap, Nat.cast_add, Nat.cast_mul, ← hab,
        ← Nat.cast_mul, ← Nat.cast_add, ← coe_iterate_affineDCLMap, ← evolveLabeling_apply, ht_u]
    have hdvd_u : q ∣ (evolveLabeling (affineDCLMap p) f₀ t u : ℕ) :=
      (ZMod.natCast_eq_zero_iff _ q).mp ht_u
    have hdvd_v : q ∣ (evolveLabeling (affineDCLMap p) f₀ t v : ℕ) :=
      (ZMod.natCast_eq_zero_iff _ q).mp ht_v
    have hdvd_gcd : q ∣ Nat.gcd _ _ := Nat.dvd_gcd hdvd_u hdvd_v
    rw [(hdcl.nat_coprime t hadj).gcd_eq_one] at hdvd_gcd
    exact hq.not_dvd_one hdvd_gcd
  by_cases hp1 : ((p - 1 : ℕ) : ZMod q) = 0
  · have hp_one : (p : ZMod q) = 1 := by
      have hp_eq : p = p - 1 + 1 := (Nat.sub_add_cancel hp.one_le).symm
      calc (p : ZMod q) = ((p - 1 + 1 : ℕ) : ZMod q) := by rw [← hp_eq]
        _ = ((p - 1 : ℕ) : ZMod q) + 1 := by push_cast; rfl
        _ = 1 := by rw [hp1, zero_add]
    let t : ℕ := (-((f₀ u : ℕ) : ZMod q)).val
    refine ⟨t, ?_⟩
    rw [evolveLabeling_apply, coe_iterate_affineDCLMap, affineDCLShift_def]
    push_cast
    simp only [hp_one, one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    have ht_val : (t : ZMod q) = -((f₀ u : ℕ) : ZMod q) := ZMod.natCast_zmod_val _
    rw [ht_val, add_neg_cancel]
  · have hex_t : ∃ t : ℕ, up ^ t = up ^ (-k) := by
      let m : ℕ := orderOf up
      have hm_pos : 1 ≤ m := (isOfFinOrder_of_finite up).orderOf_pos
      cases -k with
      | ofNat n => exact ⟨n, (zpow_natCast up n).symm⟩
      | negSucc n =>
        refine ⟨(n + 1) * (m - 1), ?_⟩
        have hmul : up ^ ((n + 1) * (m - 1)) * up ^ (n + 1) = 1 := by
          have hexp : (n + 1) * (m - 1) + (n + 1) = m * (n + 1) := by
            calc (n + 1) * (m - 1) + (n + 1) = (n + 1) * (m - 1 + 1) := by ring
              _ = (n + 1) * m := by rw [Nat.sub_add_cancel hm_pos]
              _ = m * (n + 1) := mul_comm _ _
          rw [← pow_add, hexp, pow_mul, pow_orderOf_eq_one, one_pow]
        calc up ^ ((n + 1) * (m - 1))
            = up ^ ((n + 1) * (m - 1)) * (up ^ (n + 1) * (up ^ (n + 1))⁻¹) := by simp
          _ = (up ^ ((n + 1) * (m - 1)) * up ^ (n + 1)) * (up ^ (n + 1))⁻¹ := (mul_assoc _ _ _).symm
          _ = (up ^ (n + 1))⁻¹ := by rw [hmul, one_mul]
          _ = up ^ Int.negSucc n := (zpow_negSucc up n).symm
    obtain ⟨t, hup_t⟩ := hex_t
    have hprod_one : ((up ^ t : (ZMod q)ˣ) : ZMod q) * ((up ^ k : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [← Units.val_mul, hup_t, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    have hup_pow : ((up ^ t : (ZMod q)ˣ) : ZMod q) = (p : ZMod q) ^ t := by
      rw [Units.val_pow_eq_pow_val, hup]
    rw [hup_pow, hk] at hprod_one
    have hid := congrArg (Nat.cast (R := ZMod q))
      (sub_one_mul_iterate_affineDCLMap_add_one hp.one_le t (f₀ u))
    change (((p - 1) * (evolveLabeling (affineDCLMap p) f₀ t u : ℕ) + 1 : ℕ) : ZMod q) =
      ((p ^ t * ((p - 1) * (f₀ u : ℕ) + 1) : ℕ) : ZMod q) at hid
    rw [Nat.cast_mul, Nat.cast_pow, hprod_one] at hid
    have hmul_zero :
        ((p - 1 : ℕ) : ZMod q) * ((evolveLabeling (affineDCLMap p) f₀ t u : ℕ) : ZMod q) = 0 := by
      have h1 : ((p - 1 : ℕ) : ZMod q) *
          ((evolveLabeling (affineDCLMap p) f₀ t u : ℕ) : ZMod q) + 1 = 1 := by
        simpa [Nat.cast_add, Nat.cast_mul] using hid
      exact add_right_cancel (h1.trans (zero_add (1 : ZMod q)).symm)
    exact ⟨t, (mul_eq_zero.mp hmul_zero).resolve_left hp1⟩

/-! ### 3. Intended-Domain Non-Vacuity and Sharpness Witnesses for Affine DCLs -/

/-- Non-vacuity witness `![9, 16, 23]` on `cycleGraph 3` for `affineDCLMap 2`: adjacent
differences are $7, 7, 14$, and $(2 - 1) f_0(u) + 1 \equiv 3 \notin \{1, 2, 4\} = \langle 2 \rangle
\subseteq (\mathbb{Z}/7\mathbb{Z})^\times$ for every vertex $u$. -/
@[expose] def c3AffineTwoLabeling : Fin 3 → ℕ+ := ![9, 16, 23]

theorem c3AffineTwoLabeling_def : c3AffineTwoLabeling = ![9, 16, 23] := rfl

@[simp] theorem c3AffineTwoLabeling_zero : c3AffineTwoLabeling 0 = 9 := rfl

@[simp] theorem c3AffineTwoLabeling_one : c3AffineTwoLabeling 1 = 16 := rfl

@[simp] theorem c3AffineTwoLabeling_two : c3AffineTwoLabeling 2 = 23 := rfl

/-- `c3AffineTwoLabeling` (`![9, 16, 23]`) is a static coprime labeling of `cycleGraph 3`. -/
theorem isCoprimeLabeling_c3AffineTwoLabeling :
    (cycleGraph 3).IsCoprimeLabeling c3AffineTwoLabeling := by
  rw [isCoprimeLabeling_iff]
  refine ⟨fun i j hij ↦ ?_, fun u v hadj ↦ ?_⟩
  · have hval := congrArg PNat.val hij
    fin_cases i <;> fin_cases j <;> simp_all [c3AffineTwoLabeling]
  · have hne : u ≠ v := (cycleGraph 3).ne_of_adj hadj
    rw [← PNat.coprime_coe]
    fin_cases u <;> fin_cases v
    all_goals first | exact (hne rfl).elim | decide

/-- Every label of `c3AffineTwoLabeling` satisfies `AvoidsPrimePowerSubgroup 2 _ 7`. -/
theorem avoidsPrimePowerSubgroup_c3AffineTwoLabeling (u : Fin 3) :
    AvoidsPrimePowerSubgroup 2 (c3AffineTwoLabeling u : ℕ) 7 := by
  have hcheck : ∀ up : (ZMod 7)ˣ, (up : ZMod 7) = 2 →
      ∀ r : Fin 6, ((up ^ r.val : (ZMod 7)ˣ) : ZMod 7) ≠ 3 := by decide
  rintro ⟨up, hup, k, hk⟩
  have hup6 : up ^ (6 : ℕ) = 1 := by
    have hcard : Fintype.card (ZMod 7)ˣ = 6 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime (by decide : Nat.Prime 7)]
    rw [← hcard]
    exact pow_card_eq_one
  let r : Fin 6 := ⟨(k % 6).toNat, by
    have hlt : k % 6 < 6 := Int.emod_lt_of_pos k (by decide)
    have hnn : 0 ≤ k % 6 := Int.emod_nonneg k (by decide)
    omega⟩
  have hpow : up ^ k = up ^ r.val := by
    have hdiv : k = ((6 : ℕ) : ℤ) * (k / 6) + (r.val : ℤ) := by
      have hnn : 0 ≤ k % 6 := Int.emod_nonneg k (by decide)
      dsimp [r]; omega
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hup6, one_zpow, one_mul, zpow_natCast]
  have hrhs : (((2 - 1) * (c3AffineTwoLabeling u : ℕ) + 1 : ℕ) : ZMod 7) = 3 := by
    fin_cases u <;> decide
  rw [hpow, hrhs] at hk
  exact hcheck up hup r hk

/-- Evolving `c3AffineTwoLabeling` (`![9, 16, 23]`) under `affineDCLMap 2` (`x ↦ 2 * x + 1`)
yields a valid dynamic coprime labeling of `cycleGraph 3`. -/
theorem isDynamicCoprimeLabeling_c3AffineTwoLabeling :
    IsDynamicCoprimeLabeling (cycleGraph 3) (affineDCLMap 2)
      (evolveLabeling (affineDCLMap 2) c3AffineTwoLabeling) := by
  refine isDynamicCoprimeLabeling_evolveLabeling_affineDCLMap
    isCoprimeLabeling_c3AffineTwoLabeling Nat.prime_two fun u v hadj q hq hdvd ↦ ?_
  have hne : u ≠ v := (cycleGraph 3).ne_of_adj hadj
  have hdvd14 : q ∣ 14 := by
    have hdist_dvd : Nat.dist (c3AffineTwoLabeling u : ℕ) (c3AffineTwoLabeling v : ℕ) ∣ 14 := by
      fin_cases u <;> fin_cases v
      all_goals first | exact (hne rfl).elim | decide
    exact hdvd.trans hdist_dvd
  have hq27 : q = 2 ∨ q = 7 := by
    rcases hq.dvd_mul.mp (show q ∣ 2 * 7 from hdvd14) with h2 | h7
    · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hq.ne_one)
    · exact Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h7 |>.resolve_left hq.ne_one)
  rcases hq27 with rfl | rfl
  · exact avoidsPrimePowerSubgroup_of_prime_eq Nat.prime_two _
  · exact avoidsPrimePowerSubgroup_c3AffineTwoLabeling u

/-- Sharpness counterexample `![1, 8]` on `pathGraph 2` for `affineDCLMap 2`: `1` and `8` are
coprime with difference $7$, yet $(2 - 1) \cdot 1 + 1 = 2 \in \langle 2 \rangle \subseteq
(\mathbb{Z}/7\mathbb{Z})^\times$, causing coprimality to fail at time $t = 2$ with labels $7$ and
$35$. -/
@[expose] def p2AffineFailLabeling : Fin 2 → ℕ+ := ![1, 8]

theorem p2AffineFailLabeling_def : p2AffineFailLabeling = ![1, 8] := rfl

@[simp] theorem p2AffineFailLabeling_zero : p2AffineFailLabeling 0 = 1 := rfl

@[simp] theorem p2AffineFailLabeling_one : p2AffineFailLabeling 1 = 8 := rfl

/-- `p2AffineFailLabeling` (`![1, 8]`) is a static coprime labeling of `pathGraph 2`. -/
theorem isCoprimeLabeling_p2AffineFailLabeling :
    (pathGraph 2).IsCoprimeLabeling p2AffineFailLabeling := by
  rw [isCoprimeLabeling_iff]
  refine ⟨fun i j hij ↦ ?_, fun u v hadj ↦ ?_⟩
  · have hval := congrArg PNat.val hij
    fin_cases i <;> fin_cases j <;> simp_all [p2AffineFailLabeling]
  · have hne : u ≠ v := (pathGraph 2).ne_of_adj hadj
    rw [← PNat.coprime_coe]
    fin_cases u <;> fin_cases v
    all_goals first | exact (hne rfl).elim | decide

/-- `AvoidsPrimePowerSubgroup 2 1 7` fails because $(2 - 1) \cdot 1 + 1 = 2^1 \pmod 7$. -/
theorem not_avoidsPrimePowerSubgroup_p2AffineFail : ¬ AvoidsPrimePowerSubgroup 2 1 7 := by
  rw [avoidsPrimePowerSubgroup_iff, not_not]
  refine ⟨ZMod.unitOfCoprime 2 (by decide), ZMod.coe_unitOfCoprime 2 _, 1, ?_⟩
  rw [zpow_one]
  decide

/-- Evolving `p2AffineFailLabeling` (`![1, 8]`) under `affineDCLMap 2` yields non-coprime
labels $7$ and $35$ ($\gcd(7, 35) = 7$) at time step $t = 2$. -/
theorem not_coprime_evolveLabeling_p2AffineFailLabeling_two :
    ¬ (evolveLabeling (affineDCLMap 2) p2AffineFailLabeling 2 0).Coprime
        (evolveLabeling (affineDCLMap 2) p2AffineFailLabeling 2 1) := by
  rw [← PNat.coprime_coe, evolveLabeling_apply, evolveLabeling_apply,
    coe_iterate_affineDCLMap, coe_iterate_affineDCLMap]
  decide

/-- Evolving `p2AffineFailLabeling` (`![1, 8]`) under `affineDCLMap 2` does not define a
dynamic coprime labeling of `pathGraph 2`. -/
theorem not_isDynamicCoprimeLabeling_p2AffineFailLabeling :
    ¬ IsDynamicCoprimeLabeling (pathGraph 2) (affineDCLMap 2)
        (evolveLabeling (affineDCLMap 2) p2AffineFailLabeling) := by
  intro hdcl
  have hadj : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  exact not_coprime_evolveLabeling_p2AffineFailLabeling_two (hdcl.coprime 2 hadj)

end AffineDCL

end Papers.arxiv_2603_22552
