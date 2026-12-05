module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago ${ }^{\text {® }}$, "Optimal
   Lower Bounds for Symmetric Modular Circuits", lipics-icalp-2026-187, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.187. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.lipics_icalp_2026_187.SmallIndexArith
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Cycle and Normalizer Tools for Primitive Small-Index Subgroups

Provides cycle-existence, Jordan primorial index divisibility, `p`-cycle normalizer bounds,
explicit affine automorphisms of `p`-cycles, and double `5`-cycle normalizer bounds used in the
primitive case of Dixon–Mortimer Theorem 5.2B.
-/

namespace Papers.lipics_icalp_2026_187

public section

section Helpers

lemma card_dvd_of_injective_hom {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : Nat.card A ∣ Nat.card B := by
  have hdvd := Subgroup.card_subgroup_dvd_card f.range
  have heq : Nat.card f.range = Nat.card A := by
    refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨f x, x, rfl⟩) ⟨?_, ?_⟩).symm
    · intro a b hab
      exact hf (congrArg Subtype.val hab)
    · rintro ⟨y, hy⟩
      exact ⟨hy.choose, Subtype.ext hy.choose_spec⟩
  rwa [heq] at hdvd

lemma orderOf_conj_eq {G : Type*} [Group G] (g x : G) :
    orderOf (g * x * g⁻¹) = orderOf x :=
  orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x

private lemma inv_conj_pow {G : Type*} [Group G] (h x : G) (n : ℕ) :
    h⁻¹ * x ^ n * h = (h⁻¹ * x * h) ^ n := by
  simpa using (conj_pow (a := h⁻¹) (b := x) (i := n)).symm

private lemma inv_conj_zpow {G : Type*} [Group G] (h x : G) (k : ℤ) :
    h⁻¹ * x ^ k * h = (h⁻¹ * x * h) ^ k := by
  simpa using (conj_zpow (a := h⁻¹) (b := x) (i := k)).symm

/-- Map normalizer of `⟨x⟩` in `A` into normalizer of `⟨f x⟩` in `B` along a group hom `f`. -/
@[expose] def normalizerZpowersHom {A B : Type*} [Group A] [Group B] (f : A →* B) (x : A) :
    Subgroup.normalizer (Subgroup.zpowers x : Set A) →*
      Subgroup.normalizer (Subgroup.zpowers (f x) : Set B) where
  toFun σ := ⟨f σ.1, by
    intro y
    constructor
    · intro hy
      rcases Subgroup.mem_zpowers_iff.1 hy with ⟨k, rfl⟩
      have hmem := (σ.2 (x ^ k)).1 (Subgroup.zpow_mem_zpowers x k)
      rcases Subgroup.mem_zpowers_iff.1 hmem with ⟨m, hm⟩
      refine Subgroup.mem_zpowers_iff.2 ⟨m, ?_⟩
      rw [← map_zpow, hm, map_mul, map_mul, map_inv, map_zpow]
    · intro hy
      rcases Subgroup.mem_zpowers_iff.1 hy with ⟨k, hk⟩
      have hy_eq : y = (f σ.1)⁻¹ * (f x) ^ k * f σ.1 := by rw [hk]; group
      have hinv : σ.1⁻¹ ∈ Subgroup.normalizer (Subgroup.zpowers x : Set A) :=
        (Subgroup.normalizer _).inv_mem σ.2
      have hmem : σ.1⁻¹ * x ^ k * σ.1 ∈ Subgroup.zpowers x := by
        simpa using (hinv (x ^ k)).1 (Subgroup.zpow_mem_zpowers x k)
      rcases Subgroup.mem_zpowers_iff.1 hmem with ⟨m, hm⟩
      refine Subgroup.mem_zpowers_iff.2 ⟨m, ?_⟩
      rw [hy_eq, ← map_zpow, hm, map_mul, map_mul, map_inv, map_zpow]⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a.1 b.1)

@[simp] lemma normalizerZpowersHom_coe {A B : Type*} [Group A] [Group B] (f : A →* B) (x : A)
    (σ : Subgroup.normalizer (Subgroup.zpowers x : Set A)) :
    (normalizerZpowersHom f x σ).1 = f σ.1 := rfl

lemma normalizerZpowersHom_injective {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) (x : A) :
    Function.Injective (normalizerZpowersHom f x) := fun _ _ h =>
  Subtype.ext (hf (congrArg Subtype.val h))

/-- Left multiplication by a unit of `ZMod p` as a permutation of `ZMod p`. -/
def mulUnitPerm {p : ℕ} (u : (ZMod p)ˣ) : Equiv.Perm (ZMod p) where
  toFun x := u.val * x
  invFun x := u⁻¹.val * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

private lemma mulUnitPerm_pow {p : ℕ} (u : (ZMod p)ˣ) (k : ℕ) (x : ZMod p) :
    (mulUnitPerm u ^ k) x = u.val ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change u.val * (u.val ^ k * x) = u.val ^ (k + 1) * x
    rw [pow_succ', mul_assoc]

lemma orderOf_mulUnitPerm_two_eleven (u : (ZMod 11)ˣ) (hu : u.val = 2) :
    orderOf (mulUnitPerm u) = 10 := by
  have h10 : mulUnitPerm u ^ 10 = 1 := by
    ext x; rw [mulUnitPerm_pow, hu]; change ((2 : ZMod 11) ^ 10) * x = x
    rw [show (2 : ZMod 11) ^ 10 = 1 by decide, one_mul]
  have hdvd : orderOf (mulUnitPerm u) ∣ 10 := orderOf_dvd_of_pow_eq_one h10
  have hpos : 0 < orderOf (mulUnitPerm u) :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨10, by omega, h10⟩)
  have hne2 : mulUnitPerm u ^ 2 ≠ 1 := by
    intro h
    have h1 := Equiv.Perm.ext_iff.1 h 1
    rw [mulUnitPerm_pow, hu, Equiv.Perm.one_apply] at h1
    exact (by decide : (2 : ZMod 11) ^ 2 * 1 ≠ 1) h1
  have hne5 : mulUnitPerm u ^ 5 ≠ 1 := by
    intro h
    have h1 := Equiv.Perm.ext_iff.1 h 1
    rw [mulUnitPerm_pow, hu, Equiv.Perm.one_apply] at h1
    exact (by decide : (2 : ZMod 11) ^ 5 * 1 ≠ 1) h1
  have hne1 : mulUnitPerm u ^ 1 ≠ 1 := fun h =>
    hne2 (by rw [pow_two]; rw [pow_one] at h; rw [h, mul_one])
  have hle : orderOf (mulUnitPerm u) ≤ 10 := Nat.le_of_dvd (by norm_num) hdvd
  have hnot : orderOf (mulUnitPerm u) ≠ 1 ∧ orderOf (mulUnitPerm u) ≠ 2 ∧
      orderOf (mulUnitPerm u) ≠ 5 :=
    ⟨fun h => hne1 (h ▸ pow_orderOf_eq_one _), fun h => hne2 (h ▸ pow_orderOf_eq_one _),
     fun h => hne5 (h ▸ pow_orderOf_eq_one _)⟩
  rcases hdvd with ⟨t, ht⟩
  have hcases : orderOf (mulUnitPerm u) = 1 ∨ orderOf (mulUnitPerm u) = 2 ∨
      orderOf (mulUnitPerm u) = 5 ∨ orderOf (mulUnitPerm u) = 10 := by
    rcases le_or_gt t 10 with ht10 | ht10
    · interval_cases t <;> omega
    · exfalso; nlinarith
  omega

lemma sign_mulUnitPerm_three_seven (u : (ZMod 7)ˣ) (hu : u.val = 3) :
    Equiv.Perm.sign (mulUnitPerm u) = -1 := by
  have hcyc : (mulUnitPerm u).IsCycle := by
    refine ⟨1, ?_, fun y hy => ?_⟩
    · intro h1; change u.val * 1 = (1 : ZMod 7) at h1; rw [hu] at h1
      exact (by decide : (3 : ZMod 7) * 1 ≠ 1) h1
    · have hy0 : y ≠ 0 := by
        rintro rfl; apply hy; change u.val * 0 = (0 : ZMod 7); simp
      have hex : ∀ y : ZMod 7, y ≠ 0 → ∃ k : Fin 6, (3 : ZMod 7) ^ k.val = y := by decide
      obtain ⟨k, hk⟩ := hex y hy0
      refine ⟨(k.val : ℤ), ?_⟩
      rw [zpow_natCast, mulUnitPerm_pow, hu, mul_one, hk]
  have hsupp : (mulUnitPerm u).support = (Finset.univ : Finset (ZMod 7)).erase 0 := by
    ext y
    simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
    change u.val * y ≠ y ↔ y ≠ 0
    rw [hu]
    revert y; decide
  have hcard : (mulUnitPerm u).support.card = 6 := by
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  rw [hcyc.sign, hcard]
  decide

end Helpers

section CycleTools

private lemma exists_isCycle_of_le_card {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (hp2 : 2 ≤ p) (hple : p ≤ Fintype.card α) :
    ∃ σ : Equiv.Perm α, σ.IsCycle ∧ σ.support.card = p := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let f : Fin (Fintype.card α) → Fin (Fintype.card α) := fun i =>
    if h : i.val < p then ⟨(i.val + 1) % p, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hple⟩ else i
  let g : Fin (Fintype.card α) → Fin (Fintype.card α) := fun i =>
    if h : i.val < p then ⟨(i.val + p - 1) % p, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hple⟩
    else i
  have hfg : Function.LeftInverse g f := by
    intro i
    dsimp only [f, g]
    by_cases h1 : i.val < p
    · have h2 : (i.val + 1) % p < p := Nat.mod_lt _ (by omega)
      simp only [h1, h2, ↓reduceDIte]
      ext; dsimp
      by_cases hlast : i.val + 1 = p
      · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p)]; omega
      · have hlt : i.val + 1 < p := by omega
        rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + p - 1 = i.val + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · simp only [h1, ↓reduceDIte]
  have hgf : Function.RightInverse g f := by
    intro i
    dsimp only [f, g]
    by_cases h1 : i.val < p
    · have h2 : (i.val + p - 1) % p < p := Nat.mod_lt _ (by omega)
      simp only [h1, h2, ↓reduceDIte]
      ext; dsimp
      by_cases h0 : i.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p),
          show p - 1 + 1 = p by omega, Nat.mod_self]
      · have hsub : (i.val + p - 1) % p = i.val - 1 := by
          rw [show i.val + p - 1 = (i.val - 1) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hsub, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt h1]
    · simp only [h1, ↓reduceDIte]
  let τ : Equiv.Perm (Fin (Fintype.card α)) := ⟨f, g, hfg, hgf⟩
  have hpow : ∀ k (i : Fin (Fintype.card α)), i.val < p →
      ((τ ^ k) i).val = (i.val + k) % p := by
    intro k
    induction k with
    | zero => intro i hi; simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro i hi
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hk : ((τ ^ k) i).val < p := by rw [ih i hi]; exact Nat.mod_lt _ (by omega)
      have hstep : (τ ((τ ^ k) i)).val = (((τ ^ k) i).val + 1) % p := by
        change (f ((τ ^ k) i)).val = _
        dsimp only [f]; simp only [hk, ↓reduceDIte]
      rw [hstep, ih i hi, Nat.mod_add_mod, add_assoc]
  have hsupp : τ.support = Finset.univ.filter (fun i : Fin (Fintype.card α) => i.val < p) := by
    ext i
    simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and]
    change f i ≠ i ↔ i.val < p
    dsimp only [f]
    split_ifs with hi
    · refine ⟨fun _ => hi, fun _ heq => ?_⟩
      have hval := congrArg Fin.val heq
      dsimp at hval
      by_cases hlast : i.val + 1 = p
      · rw [hlast, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · simp [hi]
  have hcard : τ.support.card = p := by
    rw [hsupp]
    have hbij : (Finset.univ.filter (fun i : Fin (Fintype.card α) => i.val < p)).card =
        (Finset.univ : Finset (Fin p)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hple⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  let σ : Equiv.Perm α := e.symm.permCongr τ
  have hsupp_σ : σ.support = τ.support.map e.symm.toEmbedding := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hx
      refine ⟨e x, ?_, by simp⟩
      intro hfix
      apply hx
      change e.symm (τ (e x)) = x
      rw [hfix]; simp
    · rintro ⟨y, hy, rfl⟩ hfix
      apply hy
      change e.symm (τ (e (e.symm y))) = e.symm y at hfix
      simpa using e.symm.injective hfix
  let z0 : Fin (Fintype.card α) := ⟨0, by omega⟩
  have hz0_lt : z0.val < p := by change 0 < p; omega
  refine ⟨σ, ?_, ?_⟩
  · refine ⟨e.symm z0, ?_, fun y hy => ?_⟩
    · rw [← Equiv.Perm.mem_support, hsupp_σ, Finset.mem_map]
      exact ⟨z0, by rw [hsupp, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hz0_lt⟩, rfl⟩
    · rw [← Equiv.Perm.mem_support, hsupp_σ, Finset.mem_map] at hy
      rcases hy with ⟨j, hj, rfl⟩
      rw [hsupp, Finset.mem_filter] at hj
      refine ⟨(j.val : ℤ), ?_⟩
      rw [zpow_natCast]
      have hσpow : ∀ k (x : α), (σ ^ k) x = e.symm ((τ ^ k) (e x)) := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ih]
          change e.symm (τ (e (e.symm ((τ ^ k) (e x))))) = _
          simp
      rw [hσpow]
      exact congrArg e.symm (Fin.ext (by
        have hp0 := hpow j.val z0 hz0_lt
        simpa [z0, Nat.mod_eq_of_lt hj.2] using hp0))
  · rw [hsupp_σ, Finset.card_map, hcard]

lemma primorial_dvd_index_of_isPreprimitive {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)} (hprim : MulAction.IsPreprimitive H α)
    (hnoalt : ¬ alternatingGroup α ≤ H) :
    primorial (Fintype.card α - 3) ∣ H.index := by
  rw [primorial_eq_prod_primesLE]
  have hdvd_each : ∀ p ∈ Nat.primesLE (Fintype.card α - 3), p ∣ H.index := by
    intro p hp
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_prime : p.Prime := hp.2
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp3 : p + 3 ≤ Fintype.card α := by omega
    by_contra hndvd
    obtain ⟨σ, hσ_cyc, hσ_card⟩ :=
      exists_isCycle_of_le_card (α := α) hp_prime.two_le (by omega)
    have hσ_ord : orderOf σ = p := by rw [hσ_cyc.orderOf, hσ_card]
    have hP_pg : IsPGroup p (Subgroup.zpowers σ) := by
      rw [IsPGroup.iff_card]
      exact ⟨1, by rw [Nat.card_zpowers, hσ_ord, pow_one]⟩
    obtain ⟨P, hP⟩ := hP_pg.exists_le_sylow
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow p H))
    have hfac_eq : (Nat.card H).factorization p = (Nat.card (Equiv.Perm α)).factorization p := by
      have hlag : H.index * Nat.card H = Nat.card (Equiv.Perm α) := H.index_mul_card
      have hposH : Nat.card H ≠ 0 := Nat.pos_iff_ne_zero.1 Nat.card_pos
      have hposI : H.index ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hlag
        exact (Nat.pos_iff_ne_zero.1 (Nat.card_pos (α := Equiv.Perm α))) hlag.symm
      rw [← hlag, Nat.factorization_mul hposI hposH, Finsupp.add_apply]
      have hzero : H.index.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      rw [hzero, zero_add]
    have hcard_Q : Nat.card (Q.toSubgroup.map H.subtype) =
        p ^ (Nat.card (Equiv.Perm α)).factorization p := by
      have heq := Nat.card_congr (Subgroup.equivMapOfInjective Q.toSubgroup H.subtype
        Subtype.val_injective).toEquiv
      rw [← heq, Q.card_eq_multiplicity, hfac_eq]
    let Q' : Sylow p (Equiv.Perm α) := Sylow.ofCard (Q.toSubgroup.map H.subtype) hcard_Q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm α) P Q'
    have hσ_mem_P : σ ∈ (P : Subgroup (Equiv.Perm α)) := hP (Subgroup.mem_zpowers σ)
    have hconj_mem : g * σ * g⁻¹ ∈ (Q' : Subgroup (Equiv.Perm α)) := by
      rw [← hg]
      exact ⟨σ, hσ_mem_P, rfl⟩
    have hconj_H : g * σ * g⁻¹ ∈ H := by
      have hcoe : (Q' : Subgroup (Equiv.Perm α)) = Q.toSubgroup.map H.subtype :=
        Sylow.coe_ofCard _ _
      rw [hcoe] at hconj_mem
      rcases hconj_mem with ⟨x, _, hxeq⟩
      rw [← hxeq]; exact x.2
    have hconj_cyc : (g * σ * g⁻¹).IsCycle := hσ_cyc.conj
    have hconj_card : (g * σ * g⁻¹).support.card = p := by
      rw [← hconj_cyc.orderOf, orderOf_conj_eq, hσ_ord]
    have halt : alternatingGroup α ≤ H :=
      TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim hp_prime
        (by rw [Nat.card_eq_fintype_card]; exact hp3) hconj_cyc hconj_card hconj_H
    exact hnoalt halt
  have hprimes : ∀ p ∈ Nat.primesLE (Fintype.card α - 3), p.Prime := fun p hp =>
    (Finset.mem_filter.1 (by rwa [Nat.primesLE_eq_filter_Icc_two] at hp)).2
  generalize hs : Nat.primesLE (Fintype.card α - 3) = s at hdvd_each hprimes ⊢
  clear hs hprim hnoalt
  induction s using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hprimes p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hprimes q (Finset.mem_insert_of_mem hq))).2
          (fun heq => hp (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd_each p (Finset.mem_insert_self p s))
      (ih (fun q hq => hdvd_each q (Finset.mem_insert_of_mem hq))
          (fun q hq => hprimes q (Finset.mem_insert_of_mem hq)))

/-- If `orderOf g = p` is prime and `x ∈ g.support`, `i ↦ (g ^ i) x` is injective on `Fin p`. -/
lemma pow_apply_injective_of_orderOf_prime {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (hp : p.Prime) {g : Equiv.Perm α} (hord : orderOf g = p) {x : α} (hx : x ∈ g.support) :
    Function.Injective (fun i : Fin p => (g ^ i.val) x) := by
  have haux : ∀ i j : Fin p, i.val < j.val → (g ^ i.val) x ≠ (g ^ j.val) x := by
    intro i j hlt hij
    set d := j.val - i.val
    have hd_pos : 0 < d := by omega
    have hd_lt : d < p := by omega
    have hfix : (g ^ d) x = x := by
      have h1 : (g ^ i.val) ((g ^ d) x) = (g ^ i.val) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + d = j.val by omega]; exact hij.symm
      exact (g ^ i.val).injective h1
    have hcop : Nat.Coprime d p :=
      ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (d : ℤ) * u + (p : ℤ) * v = 1 := by
      refine ⟨Nat.gcdA d p, Nat.gcdB d p, ?_⟩
      have hbez := Nat.gcd_eq_gcd_ab d p
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      exact hbez.symm
    have hfixz : (g ^ (d : ℤ)) x = x := by simpa using hfix
    have hfix_pow : ∀ k : ℤ, (g ^ ((d : ℤ) * k)) x = x := by
      intro k; rw [zpow_mul]
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfixz]; exact ih
      | pred n ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        have hk' : (g ^ (d : ℤ))⁻¹ x = x := (Equiv.symm_apply_eq _).2 hfixz.symm
        rw [hk']; exact ih
    have hfix_pow_p : ∀ k : ℤ, (g ^ ((p : ℤ) * k)) x = x := by
      intro k; rw [zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]; rfl
    have hg1 : g x = x := by
      calc g x = (g ^ (1 : ℤ)) x := by simp
      _ = (g ^ ((d : ℤ) * u + (p : ℤ) * v)) x := by rw [huv]
      _ = (g ^ ((d : ℤ) * u)) ((g ^ ((p : ℤ) * v)) x) := by rw [zpow_add, Equiv.Perm.mul_apply]
      _ = x := by rw [hfix_pow_p v, hfix_pow u]
    exact (Equiv.Perm.mem_support.1 hx) hg1
  intro i j hij
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact absurd hij (haux i j hlt)
  · exact Fin.ext heq
  · exact absurd hij.symm (haux j i hgt)

/-- An element of prime order `p` in `Equiv.Perm α` with `|α| < 2 * p` is a single `p`-cycle. -/
lemma pCycle_of_orderOf_eq_prime {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (hp : p.Prime) (hlt : Fintype.card α < 2 * p) {g : Equiv.Perm α} (hord : orderOf g = p) :
    g.IsCycle ∧ g.support.card = p := by
  have hg_ne1 : g ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hord; exact hp.ne_one hord.symm
  have hne : g.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, Equiv.Perm.support_eq_empty_iff]
  obtain ⟨x₀, hx₀⟩ := hne
  let orb : Finset α := Finset.univ.image (fun i : Fin p => (g ^ i.val) x₀)
  have horb_card : orb.card = p := by
    rw [Finset.card_image_of_injective _ (pow_apply_injective_of_orderOf_prime hp hord hx₀),
      Finset.card_univ, Fintype.card_fin]
  have horb_sub : orb ⊆ g.support := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩
    rw [Equiv.Perm.mem_support]
    intro hfix
    have : g x₀ = x₀ := (g ^ i.val).injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]; exact hfix)
    exact (Equiv.Perm.mem_support.1 hx₀) this
  have hsupp_eq : g.support = orb := by
    symm
    apply Finset.eq_of_subset_of_card_le horb_sub
    by_contra hnot
    have hne_diff : (g.support \ orb).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hnot (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp))
    obtain ⟨y₀, hy₀⟩ := hne_diff
    rw [Finset.mem_sdiff] at hy₀
    let orb₂ : Finset α := Finset.univ.image (fun i : Fin p => (g ^ i.val) y₀)
    have horb₂_card : orb₂.card = p := by
      rw [Finset.card_image_of_injective _ (pow_apply_injective_of_orderOf_prime hp hord hy₀.1),
        Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint orb orb₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.1 hz1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 hz2 with ⟨j, _, heq⟩
      apply hy₀.2
      rw [Finset.mem_image]
      refine ⟨⟨(i.val + p - j.val) % p, Nat.mod_lt _ hp.pos⟩, Finset.mem_univ _, ?_⟩
      change (g ^ ((i.val + p - j.val) % p)) x₀ = y₀
      have hmod := pow_mod_orderOf g (i.val + p - j.val)
      rw [hord] at hmod
      rw [hmod]
      apply (g ^ j.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, show j.val + (i.val + p - j.val) = i.val + p by omega,
        pow_add, show g ^ p = 1 by rw [← hord]; exact pow_orderOf_eq_one g, mul_one]
      exact heq.symm
    have hcard_union : (orb ∪ orb₂).card = 2 * p := by
      rw [Finset.card_union_of_disjoint hdisj, horb_card, horb₂_card]; ring
    have hle_univ : (orb ∪ orb₂).card ≤ Fintype.card α := Finset.card_le_univ _
    omega
  refine ⟨⟨x₀, Equiv.Perm.mem_support.1 hx₀, fun y hy => ?_⟩, by rw [hsupp_eq, horb_card]⟩
  have hy_orb : y ∈ orb := by rw [← hsupp_eq]; exact Equiv.Perm.mem_support.2 hy
  rcases Finset.mem_image.1 hy_orb with ⟨i, _, rfl⟩
  exact ⟨(i.val : ℤ), by simp⟩

/-- Canonical bijection `ZMod p ≃ g.support` for a `p`-cycle `g` with basepoint `x₀ ∈ g.support`. -/
@[expose] noncomputable def cycleEquiv {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    [Fact p.Prime] {g : Equiv.Perm α} (hcyc : g.IsCycle) (hcard : g.support.card = p)
    (x₀ : α) (hx₀ : x₀ ∈ g.support) :
    ZMod p ≃ { x : α // x ∈ g.support } := by
  have hp : p.Prime := Fact.out
  have hord : orderOf g = p := by rw [hcyc.orderOf, hcard]
  have hmem : ∀ i : ZMod p, (g ^ i.val) x₀ ∈ g.support := by
    intro i
    rw [Equiv.Perm.mem_support]; intro hfix
    exact (Equiv.Perm.mem_support.1 hx₀) ((g ^ i.val).injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]; exact hfix))
  let toFun : ZMod p → { x : α // x ∈ g.support } := fun i => ⟨(g ^ i.val) x₀, hmem i⟩
  have hinj : Function.Injective toFun := by
    intro i j hij
    have hval : (g ^ i.val) x₀ = (g ^ j.val) x₀ := congrArg Subtype.val hij
    have hinjFin := pow_apply_injective_of_orderOf_prime hp hord hx₀
    have hfin : (⟨i.val, i.val_lt⟩ : Fin p) = ⟨j.val, j.val_lt⟩ := hinjFin hval
    exact ZMod.val_injective p (congrArg Fin.val hfin)
  exact Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).2
    ⟨hinj, by rw [ZMod.card, Fintype.card_coe, hcard]⟩)

lemma cycleEquiv_apply_val {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    [Fact p.Prime] {g : Equiv.Perm α} (hcyc : g.IsCycle) (hcard : g.support.card = p)
    (x₀ : α) (hx₀ : x₀ ∈ g.support) (i : ZMod p) :
    (cycleEquiv hcyc hcard x₀ hx₀ i).1 = (g ^ i.val) x₀ := rfl

/-- For a `p`-cycle `g`, `|N_{Sym}(⟨g⟩)|` divides `p * (p - 1) * (|α| - p)!`. -/
lemma card_normalizer_pCycle_dvd {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (hp : p.Prime) {g : Equiv.Perm α} (hcyc : g.IsCycle) (hcard : g.support.card = p) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers g : Set (Equiv.Perm α))) ∣
      p * (p - 1) * Nat.factorial (Fintype.card α - p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hord : orderOf g = p := by rw [hcyc.orderOf, hcard]
  have hne : g.support.Nonempty := by rw [← Finset.card_pos, hcard]; exact hp.pos
  obtain ⟨x₀, hx₀⟩ := hne
  let N := Subgroup.normalizer (Subgroup.zpowers g : Set (Equiv.Perm α))
  have hconj_pow : ∀ σ : N, ∃! u : (ZMod p)ˣ, σ.1 * g * σ.1⁻¹ = g ^ (u.val.val) := by
    intro σ
    have hmem : σ.1 * g * σ.1⁻¹ ∈ Subgroup.zpowers g :=
      (σ.2 g).1 (Subgroup.mem_zpowers g)
    rcases Subgroup.mem_zpowers_iff.1 hmem with ⟨k, hk⟩
    have hord_eq : orderOf (g ^ k) = p := by rw [hk, orderOf_conj_eq, hord]
    let r : ZMod p := (k : ZMod p)
    have hr_pos : 0 < r.val := by
      by_contra h0
      have hr0 : r = 0 := (ZMod.val_eq_zero r).1 (by omega)
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 hr0 with ⟨q, rfl⟩
      have : g ^ ((p : ℤ) * q) = 1 := by
        rw [zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
      rw [this, orderOf_one] at hord_eq
      exact hp.ne_one hord_eq.symm
    have hcop : Nat.Coprime r.val p :=
      ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hr_pos r.val_lt)).symm
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime r.val hcop
    have hu_val : u.val.val = r.val := by
      have : (u.val : ZMod p) = r := by
        change (r.val : ZMod p) = r
        exact ZMod.natCast_zmod_val r
      rw [this]
    have hu_eq : σ.1 * g * σ.1⁻¹ = g ^ (u.val.val) := by
      rw [← hk, hu_val]
      have hmod : (r.val : ℤ) ≡ k [ZMOD (p : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp [r]
      rcases Int.modEq_iff_dvd.1 hmod with ⟨q, hq⟩
      have hk_eq : k = (r.val : ℤ) + (p : ℤ) * q := by linarith
      have hgp : g ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
      rw [hk_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hgp, one_zpow, mul_one]
    refine ⟨u, hu_eq, fun v hv => ?_⟩
    apply Units.ext; apply ZMod.val_injective p
    have hmod : v.val.val ≡ u.val.val [MOD orderOf g] :=
      pow_eq_pow_iff_modEq.1 (hv.symm.trans hu_eq)
    rw [hord] at hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt v.val.val_lt, Nat.mod_eq_of_lt u.val.val_lt] at hmod
    exact hmod
  have hpres : ∀ (σ : N) (x : α), σ.1 x ∈ g.support ↔ x ∈ g.support := by
    intro σ x
    obtain ⟨u, hu, _⟩ := hconj_pow σ
    have hu_pos : 0 < u.val.val := by
      by_contra h0
      have hu0 : u.val = 0 := (ZMod.val_eq_zero _).1 (by omega)
      have h10 : (1 : ZMod p) = 0 := by
        calc (1 : ZMod p) = u.val * u⁻¹.val := by simp
        _ = 0 := by rw [hu0, zero_mul]
      exact one_ne_zero h10
    have hsupp_pow : (g ^ u.val.val).support = g.support :=
      hcyc.support_pow_of_pos_of_lt_orderOf hu_pos (by rw [hord]; exact u.val.val_lt)
    conv_lhs => rw [← hsupp_pow, ← hu]
    simp only [Equiv.Perm.mem_support, Equiv.Perm.mul_apply]
    have hinv : σ.1⁻¹ (σ.1 x) = x := σ.1.symm_apply_apply x
    rw [hinv]
    exact ⟨fun h hfix => h (by rw [hfix]), fun h hfix => h (σ.1.injective hfix)⟩
  let F := { x : α // x ∉ g.support }
  let φ₁ : N →* (ZMod p)ˣ :=
    { toFun := fun σ => (hconj_pow σ).choose
      map_one' := ((hconj_pow 1).choose_spec.2 1 (by simp [ZMod.val_one])).symm
      map_mul' := fun σ τ => by
        symm
        apply (hconj_pow (σ * τ)).choose_spec.2
        have hσ := (hconj_pow σ).choose_spec.1
        have hτ := (hconj_pow τ).choose_spec.1
        set u := (hconj_pow σ).choose
        set v := (hconj_pow τ).choose
        have hmul : (σ * τ).1 * g * (σ * τ).1⁻¹ = g ^ (u.val.val * v.val.val) := by
          calc
            (σ.1 * τ.1) * g * (σ.1 * τ.1)⁻¹
                = σ.1 * (τ.1 * g * τ.1⁻¹) * σ.1⁻¹ := by group
            _ = σ.1 * (g ^ v.val.val) * σ.1⁻¹ := by rw [hτ]
            _ = (σ.1 * g * σ.1⁻¹) ^ v.val.val := by rw [conj_pow]
            _ = (g ^ u.val.val) ^ v.val.val := by rw [hσ]
            _ = g ^ (u.val.val * v.val.val) := by rw [← pow_mul]
        rw [hmul, ← pow_mod_orderOf, hord]
        have hval : ((u * v).val).val = (u.val.val * v.val.val) % p := by simp [ZMod.val_mul]
        rw [hval] }
  let φ₂ : N →* Equiv.Perm F :=
    { toFun := fun σ =>
        { toFun := fun x => ⟨σ.1 x.1, fun hm => x.2 ((hpres σ x.1).1 hm)⟩
          invFun := fun x => ⟨σ.1⁻¹ x.1, fun hm => x.2 (by
            have h := (hpres σ (σ.1⁻¹ x.1)).2 hm
            simpa using h)⟩
          left_inv := fun _ => Subtype.ext (by simp)
          right_inv := fun _ => Subtype.ext (by simp) }
      map_one' := by ext x; rfl
      map_mul' := fun _ _ => by ext x; rfl }
  let Φ : N →* (ZMod p)ˣ × Equiv.Perm F := φ₁.prod φ₂
  have hker_le : Nat.card Φ.ker ∣ p := by
    let ψ : Φ.ker →* Subgroup.zpowers g :=
      { toFun := fun σ => ⟨σ.1.1, by
          have h1 : φ₁ σ.1 = 1 := (Prod.ext_iff.1 σ.2).1
          have h2 : φ₂ σ.1 = 1 := (Prod.ext_iff.1 σ.2).2
          have hcomm : σ.1.1 * g * σ.1.1⁻¹ = g := by
            have := (hconj_pow σ.1).choose_spec.1
            change σ.1.1 * g * σ.1.1⁻¹ = g ^ ((φ₁ σ.1).val.val) at this
            rw [h1, Units.val_one, ZMod.val_one, pow_one] at this
            exact this
          have hcomm' : ∀ k : ℕ, σ.1.1 * g ^ k = g ^ k * σ.1.1 := by
            have hstep : σ.1.1 * g = g * σ.1.1 := by
              calc σ.1.1 * g = (σ.1.1 * g * σ.1.1⁻¹) * σ.1.1 := by group
              _ = g * σ.1.1 := by rw [hcomm]
            intro k; induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', ← mul_assoc, hstep, mul_assoc, ih, ← mul_assoc]
          have hx₀' : σ.1.1 x₀ ∈ g.support := (hpres σ.1 x₀).2 hx₀
          let e := cycleEquiv hcyc hcard x₀ hx₀
          set i := e.symm ⟨σ.1.1 x₀, hx₀'⟩
          have hi : (g ^ i.val) x₀ = σ.1.1 x₀ := congrArg Subtype.val (e.apply_symm_apply _)
          have hσ_eq : σ.1.1 = g ^ i.val := by
            ext y
            by_cases hy : y ∈ g.support
            · set j := e.symm ⟨y, hy⟩
              have hj : (g ^ j.val) x₀ = y := congrArg Subtype.val (e.apply_symm_apply _)
              rw [← hj]
              have h1' := congrFun (congrArg DFunLike.coe (hcomm' j.val)) x₀
              simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h1'
              rw [h1', ← hi, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add,
                ← pow_add, add_comm]
            · have hfix_σ : σ.1.1 y = y :=
                congrArg (fun π : Equiv.Perm F => (π ⟨y, hy⟩).1) h2
              have hfix_g : (g ^ i.val) y = y := by
                rw [Equiv.Perm.mem_support, not_not] at hy
                clear hfix_σ hi
                induction i.val with
                | zero => rfl
                | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hy]
              rw [hfix_σ, hfix_g]
          rw [hσ_eq]
          exact Subgroup.npow_mem_zpowers g i.val⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    have hψ_inj : Function.Injective ψ := fun a b hab => by
      have hval : a.1.1 = b.1.1 := congrArg (fun z : Subgroup.zpowers g => z.1) hab
      exact Subtype.ext (Subtype.ext hval)
    have hdvd := card_dvd_of_injective_hom ψ hψ_inj
    rwa [Nat.card_zpowers, hord] at hdvd
  have hrange_dvd : Nat.card Φ.range ∣ (p - 1) * Nat.factorial (Fintype.card α - p) := by
    have hdvd := Subgroup.card_subgroup_dvd_card Φ.range
    have hcard_cod : Nat.card ((ZMod p)ˣ × Equiv.Perm F) =
        (p - 1) * Nat.factorial (Fintype.card α - p) := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp, Fintype.card_perm]
      congr 2
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
    rwa [hcard_cod] at hdvd
  have hcard_N : Nat.card N = Nat.card Φ.ker * Nat.card Φ.range := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Φ.ker
    have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv
    rw [h2, mul_comm] at h1; exact h1
  rw [hcard_N, mul_assoc]
  exact mul_dvd_mul hker_le hrange_dvd

/-- Explicit affine automorphism of a `p`-cycle `g` sending `g^i x₀ ↦ g^(u * i) x₀` and fixing
all points outside `g.support`. -/
noncomputable def cycleAffine {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    [Fact p.Prime] {g : Equiv.Perm α} (hcyc : g.IsCycle) (hcard : g.support.card = p)
    (x₀ : α) (hx₀ : x₀ ∈ g.support) (u : (ZMod p)ˣ) : Equiv.Perm α :=
  let e := cycleEquiv hcyc hcard x₀ hx₀
  Equiv.Perm.ofSubtype (e.symm.trans ((mulUnitPerm u).trans e))

lemma cycleAffine_apply_mem {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    [Fact p.Prime] {g : Equiv.Perm α} (hcyc : g.IsCycle) (hcard : g.support.card = p)
    (x₀ : α) (hx₀ : x₀ ∈ g.support) (u : (ZMod p)ˣ) (i : ZMod p) :
    cycleAffine hcyc hcard x₀ hx₀ u ((g ^ i.val) x₀) = (g ^ (u.val * i).val) x₀ := by
  let e := cycleEquiv hcyc hcard x₀ hx₀
  change Equiv.Perm.ofSubtype (e.symm.trans ((mulUnitPerm u).trans e)) (e i).1 = (e (u.val * i)).1
  rw [Equiv.Perm.ofSubtype_apply_coe]
  simp [Equiv.trans_apply, mulUnitPerm]

lemma cycleAffine_apply_not_mem {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    [Fact p.Prime] {g : Equiv.Perm α} (hcyc : g.IsCycle) (hcard : g.support.card = p)
    (x₀ : α) (hx₀ : x₀ ∈ g.support) (u : (ZMod p)ˣ) {y : α} (hy : y ∉ g.support) :
    cycleAffine hcyc hcard x₀ hx₀ u y = y := by
  unfold cycleAffine
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hy

lemma cycleAffine_mem_normalizer {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    [Fact p.Prime] {g : Equiv.Perm α} (hcyc : g.IsCycle) (hcard : g.support.card = p)
    (x₀ : α) (hx₀ : x₀ ∈ g.support) (u : (ZMod p)ˣ) :
    cycleAffine hcyc hcard x₀ hx₀ u ∈
      Subgroup.normalizer (Subgroup.zpowers g : Set (Equiv.Perm α)) := by
  have hp : p.Prime := Fact.out
  have hord : orderOf g = p := by rw [hcyc.orderOf, hcard]
  let h := cycleAffine hcyc hcard x₀ hx₀ u
  have hconj : h * g * h⁻¹ = g ^ u.val.val := by
    rw [mul_inv_eq_iff_eq_mul]
    ext y
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hy : y ∈ g.support
    · let e := cycleEquiv hcyc hcard x₀ hx₀
      set i := e.symm ⟨y, hy⟩
      have hi : (g ^ i.val) x₀ = y := congrArg Subtype.val (e.apply_symm_apply _)
      rw [← hi]
      have hg_step : g ((g ^ i.val) x₀) = (g ^ (i + 1).val) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← pow_mod_orderOf, hord]
        have hval : (i + 1).val = (i.val + 1) % p := by simp [ZMod.val_add, ZMod.val_one]
        rw [hval]
      rw [hg_step, cycleAffine_apply_mem, cycleAffine_apply_mem,
        ← Equiv.Perm.mul_apply, ← pow_add]
      have hval2 : (u.val * (i + 1)).val = (u.val.val + (u.val * i).val) % p := by
        rw [mul_add, mul_one, add_comm, ZMod.val_add]
      have hmod := pow_mod_orderOf g (u.val.val + (u.val * i).val)
      rw [hord] at hmod
      rw [hval2, hmod]
    · have hgy : g y = y := by rwa [Equiv.Perm.mem_support, not_not] at hy
      have hgpy : (g ^ u.val.val) y = y := by
        clear h
        induction u.val.val with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hgy]
      rw [hgy, cycleAffine_apply_not_mem hcyc hcard x₀ hx₀ u hy, hgpy]
  intro x
  constructor
  · intro hx
    rcases Subgroup.mem_zpowers_iff.1 hx with ⟨k, rfl⟩
    rw [← conj_zpow, hconj, ← zpow_natCast, ← zpow_mul]
    exact Subgroup.zpow_mem_zpowers g _
  · intro hx
    have hinv_conj : h⁻¹ * g * h = g ^ (u⁻¹.val.val) := by
      have hmul : (g ^ u.val.val) ^ u⁻¹.val.val = g := by
        rw [← pow_mul, ← pow_mod_orderOf, hord]
        have : (u.val.val * u⁻¹.val.val) % p = 1 := by
          have h1 : (u.val * u⁻¹.val).val = 1 := by simp [ZMod.val_one]
          rwa [ZMod.val_mul] at h1
        rw [this, pow_one]
      calc
        h⁻¹ * g * h = h⁻¹ * ((g ^ u.val.val) ^ u⁻¹.val.val) * h := by rw [hmul]
        _ = (h⁻¹ * (g ^ u.val.val) * h) ^ u⁻¹.val.val := inv_conj_pow h _ _
        _ = g ^ u⁻¹.val.val := by rw [← hconj]; group
    rcases Subgroup.mem_zpowers_iff.1 hx with ⟨k, hk⟩
    have hx_eq : x = (h⁻¹ * g * h) ^ k := by
      calc x = h⁻¹ * (h * x * h⁻¹) * h := by group
      _ = h⁻¹ * (g ^ k) * h := by rw [hk]
      _ = (h⁻¹ * g * h) ^ k := inv_conj_zpow h g k
    rw [hx_eq, hinv_conj, ← zpow_natCast, ← zpow_mul]
    exact Subgroup.zpow_mem_zpowers g _

lemma cycleAffine_sign {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    [Fact p.Prime] {g : Equiv.Perm α} (hcyc : g.IsCycle) (hcard : g.support.card = p)
    (x₀ : α) (hx₀ : x₀ ∈ g.support) (u : (ZMod p)ˣ) :
    Equiv.Perm.sign (cycleAffine hcyc hcard x₀ hx₀ u) = Equiv.Perm.sign (mulUnitPerm u) := by
  unfold cycleAffine
  rw [Equiv.Perm.sign_ofSubtype]
  let e := cycleEquiv hcyc hcard x₀ hx₀
  change Equiv.Perm.sign (e.permCongr (mulUnitPerm u)) = _
  exact Equiv.Perm.sign_permCongr e _

lemma cycleAffine_orderOf {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    [Fact p.Prime] {g : Equiv.Perm α} (hcyc : g.IsCycle) (hcard : g.support.card = p)
    (x₀ : α) (hx₀ : x₀ ∈ g.support) (u : (ZMod p)ˣ) :
    orderOf (cycleAffine hcyc hcard x₀ hx₀ u) = orderOf u := by
  have hpow : ∀ k : ℕ, (cycleAffine hcyc hcard x₀ hx₀ u) ^ k =
      cycleAffine hcyc hcard x₀ hx₀ (u ^ k) := by
    intro k
    induction k with
    | zero =>
      ext y
      by_cases hy : y ∈ g.support
      · let e := cycleEquiv hcyc hcard x₀ hx₀
        set i := e.symm ⟨y, hy⟩
        have hi : (g ^ i.val) x₀ = y := congrArg Subtype.val (e.apply_symm_apply _)
        rw [← hi, pow_zero, pow_zero, cycleAffine_apply_mem]; simp
      · rw [pow_zero, pow_zero, cycleAffine_apply_not_mem hcyc hcard x₀ hx₀ _ hy]; rfl
    | succ k ih =>
      rw [pow_succ', ih, pow_succ']
      ext y
      by_cases hy : y ∈ g.support
      · let e := cycleEquiv hcyc hcard x₀ hx₀
        set i := e.symm ⟨y, hy⟩
        have hi : (g ^ i.val) x₀ = y := congrArg Subtype.val (e.apply_symm_apply _)
        rw [← hi, Equiv.Perm.mul_apply, cycleAffine_apply_mem, cycleAffine_apply_mem,
          cycleAffine_apply_mem, Units.val_mul, mul_assoc]
      · rw [Equiv.Perm.mul_apply, cycleAffine_apply_not_mem hcyc hcard x₀ hx₀ _ hy,
          cycleAffine_apply_not_mem hcyc hcard x₀ hx₀ _ hy,
          cycleAffine_apply_not_mem hcyc hcard x₀ hx₀ _ hy]
  refine orderOf_eq_orderOf_iff.2 fun k => ?_
  rw [hpow]
  constructor
  · intro h1
    apply Units.ext
    have hmem := congrFun (congrArg DFunLike.coe h1) ((g ^ (1 : ZMod p).val) x₀)
    rw [cycleAffine_apply_mem, Equiv.Perm.one_apply, mul_one] at hmem
    let e := cycleEquiv hcyc hcard x₀ hx₀
    exact e.injective (Subtype.ext hmem)
  · intro hk
    rw [hk]
    ext y
    by_cases hy : y ∈ g.support
    · let e := cycleEquiv hcyc hcard x₀ hx₀
      set i := e.symm ⟨y, hy⟩
      have hi : (g ^ i.val) x₀ = y := congrArg Subtype.val (e.apply_symm_apply _)
      rw [← hi, cycleAffine_apply_mem]; simp
    · rw [cycleAffine_apply_not_mem hcyc hcard x₀ hx₀ _ hy]; rfl

end CycleTools

section SmallPrimitiveCases

/-- Normalizer bound for a double 5-cycle `q` on 11 points: `|N_{Sym(β)}(⟨q⟩)| ∣ 200`. -/
lemma card_normalizer_doubleFiveCycle_dvd {β : Type*} [Fintype β] [DecidableEq β]
    (hβ : Fintype.card β = 11) {q : Equiv.Perm β} (hq_ord : orderOf q = 5)
    (x₁ x₂ : β) (hx₁ : x₁ ∈ q.support) (hx₂ : x₂ ∈ q.support)
    (hdisj_orb : ∀ i : ZMod 5, (q ^ i.val) x₁ ≠ x₂) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers q : Set (Equiv.Perm β))) ∣ 200 := by
  have hp5 : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  let C₁ : Finset β := Finset.univ.image (fun i : ZMod 5 => (q ^ i.val) x₁)
  let C₂ : Finset β := Finset.univ.image (fun i : ZMod 5 => (q ^ i.val) x₂)
  have hpow_inj : ∀ x ∈ q.support, Function.Injective (fun i : ZMod 5 => (q ^ i.val) x) := by
    intro x hx i j hij
    have hinjFin := pow_apply_injective_of_orderOf_prime hp5 hq_ord hx
    exact ZMod.val_injective 5 (congrArg Fin.val (hinjFin (a₁ := ⟨i.val, i.val_lt⟩)
      (a₂ := ⟨j.val, j.val_lt⟩) hij))
  have hC₁_card : C₁.card = 5 := by
    rw [Finset.card_image_of_injective _ (hpow_inj x₁ hx₁), Finset.card_univ, ZMod.card]
  have hC₂_card : C₂.card = 5 := by
    rw [Finset.card_image_of_injective _ (hpow_inj x₂ hx₂), Finset.card_univ, ZMod.card]
  have hC_disj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.1 hy1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hy2 with ⟨j, _, heq⟩
    apply hdisj_orb (i - j)
    apply (q ^ j.val).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_orderOf, hq_ord]
    have hval : (j.val + (i - j).val) % 5 = i.val := by
      have : (j + (i - j)).val = i.val := by simp
      rwa [ZMod.val_add] at this
    rw [hval]; exact heq.symm
  have hC_sub_supp : C₁ ∪ C₂ ⊆ q.support := by
    intro y hy
    rcases Finset.mem_union.1 hy with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      rw [Equiv.Perm.mem_support]; intro hfix
      exact (Equiv.Perm.mem_support.1 hx₁) ((q ^ i.val).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]; exact hfix))
    · rcases Finset.mem_image.1 h2 with ⟨i, _, rfl⟩
      rw [Equiv.Perm.mem_support]; intro hfix
      exact (Equiv.Perm.mem_support.1 hx₂) ((q ^ i.val).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]; exact hfix))
  have hsupp_eq : q.support = C₁ ∪ C₂ := by
    symm
    apply Finset.eq_of_subset_of_card_le hC_sub_supp
    have hcard_u : (C₁ ∪ C₂).card = 10 := by
      rw [Finset.card_union_of_disjoint hC_disj, hC₁_card, hC₂_card]
    by_contra hnot
    have hne_diff : (q.support \ (C₁ ∪ C₂)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hnot (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp))
    obtain ⟨z, hz⟩ := hne_diff
    rw [Finset.mem_sdiff] at hz
    let C₃ : Finset β := Finset.univ.image (fun i : ZMod 5 => (q ^ i.val) z)
    have hC₃_card : C₃.card = 5 := by
      rw [Finset.card_image_of_injective _ (hpow_inj z hz.1), Finset.card_univ, ZMod.card]
    have hdisj3 : Disjoint (C₁ ∪ C₂) C₃ := by
      rw [Finset.disjoint_left]
      intro w hw1 hw3
      rcases Finset.mem_image.1 hw3 with ⟨j, _, rfl⟩
      apply hz.2
      rcases Finset.mem_union.1 hw1 with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨i, _, heq⟩
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨i - j, Finset.mem_univ _, ?_⟩)
        apply (q ^ j.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_orderOf, hq_ord]
        have hval : (j.val + (i - j).val) % 5 = i.val := by
          have : (j + (i - j)).val = i.val := by simp
          rwa [ZMod.val_add] at this
        rw [hval]; exact heq
      · rcases Finset.mem_image.1 h2 with ⟨i, _, heq⟩
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i - j, Finset.mem_univ _, ?_⟩)
        apply (q ^ j.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_orderOf, hq_ord]
        have hval : (j.val + (i - j).val) % 5 = i.val := by
          have : (j + (i - j)).val = i.val := by simp
          rwa [ZMod.val_add] at this
        rw [hval]; exact heq
    have h15 : ((C₁ ∪ C₂) ∪ C₃).card = 15 := by
      rw [Finset.card_union_of_disjoint hdisj3, hcard_u, hC₃_card]
    have hle11 : ((C₁ ∪ C₂) ∪ C₃).card ≤ 11 := by rw [← hβ]; exact Finset.card_le_univ _
    omega
  let N := Subgroup.normalizer (Subgroup.zpowers q : Set (Equiv.Perm β))
  have hconj_pow : ∀ σ : N, ∃! u : (ZMod 5)ˣ, σ.1 * q * σ.1⁻¹ = q ^ (u.val.val) := by
    intro σ
    rcases Subgroup.mem_zpowers_iff.1 ((σ.2 q).1 (Subgroup.mem_zpowers q)) with ⟨k, hk⟩
    have hord_eq : orderOf (q ^ k) = 5 := by rw [hk, orderOf_conj_eq, hq_ord]
    let r : ZMod 5 := (k : ZMod 5)
    have hr_pos : 0 < r.val := by
      by_contra h0
      have hr0 : r = 0 := (ZMod.val_eq_zero r).1 (by omega)
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd k 5).1 hr0 with ⟨m, rfl⟩
      have : q ^ (((5 : ℕ) : ℤ) * m) = 1 := by
        rw [zpow_mul, zpow_natCast, ← hq_ord, pow_orderOf_eq_one, one_zpow]
      rw [this, orderOf_one] at hord_eq; omega
    have hcop : Nat.Coprime r.val 5 :=
      ((hp5.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hr_pos r.val_lt)).symm
    let u : (ZMod 5)ˣ := ZMod.unitOfCoprime r.val hcop
    have hu_val : u.val.val = r.val := by
      have : (u.val : ZMod 5) = r := ZMod.natCast_zmod_val r
      rw [this]
    have hu_eq : σ.1 * q * σ.1⁻¹ = q ^ u.val.val := by
      rw [← hk, hu_val]
      have hmod : (r.val : ℤ) ≡ k [ZMOD (5 : ℕ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp [r]
      rcases Int.modEq_iff_dvd.1 hmod with ⟨m, hm⟩
      have hk_eq : k = (r.val : ℤ) + ((5 : ℕ) : ℤ) * m := by linarith
      have hq5 : q ^ 5 = 1 := by rw [← hq_ord]; exact pow_orderOf_eq_one q
      rw [hk_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hq5, one_zpow, mul_one]
    refine ⟨u, hu_eq, fun v hv => ?_⟩
    apply Units.ext; apply ZMod.val_injective 5
    have hmod : v.val.val ≡ u.val.val [MOD orderOf q] :=
      pow_eq_pow_iff_modEq.1 (hv.symm.trans hu_eq)
    rw [hq_ord] at hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt v.val.val_lt, Nat.mod_eq_of_lt u.val.val_lt] at hmod
    exact hmod
  have hσ_orb : ∀ (σ : N), (∀ y ∈ C₁, σ.1 y ∈ C₁) ∧ (∀ y ∈ C₂, σ.1 y ∈ C₂) ∨
      (∀ y ∈ C₁, σ.1 y ∈ C₂) ∧ (∀ y ∈ C₂, σ.1 y ∈ C₁) := by
    intro σ
    obtain ⟨u, hu, _⟩ := hconj_pow σ
    have hcomm : ∀ k : ℕ, σ.1 * q ^ k = q ^ (u.val.val * k) * σ.1 := by
      intro k
      calc σ.1 * q ^ k = (σ.1 * q * σ.1⁻¹) ^ k * σ.1 := by rw [conj_pow]; group
      _ = (q ^ u.val.val) ^ k * σ.1 := by rw [hu]
      _ = q ^ (u.val.val * k) * σ.1 := by rw [← pow_mul]
    have hpres_supp : ∀ y, σ.1 y ∈ q.support ↔ y ∈ q.support := by
      intro y
      have hne1 : ∀ z, z ∈ q.support ↔ (q ^ u.val.val) z ≠ z := by
        intro z
        rw [Equiv.Perm.mem_support]
        constructor
        · intro hz hfix
          have hz' : z ∈ q.support := Equiv.Perm.mem_support.2 hz
          have h1 : (q ^ u.val.val) z = (q ^ (0 : ZMod 5).val) z := by simpa using hfix
          have hu0 : u.val = 0 := hpow_inj z hz' h1
          have h10 : (1 : ZMod 5) = 0 := by
            calc (1 : ZMod 5) = u.val * u⁻¹.val := by simp
            _ = 0 := by rw [hu0, zero_mul]
          exact one_ne_zero h10
        · intro hne hfix; apply hne
          clear hne
          induction u.val.val with
          | zero => rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
      rw [hne1 (σ.1 y), Equiv.Perm.mem_support, ← hu]
      simp only [Equiv.Perm.mul_apply]
      have hinv : σ.1⁻¹ (σ.1 y) = y := σ.1.symm_apply_apply y
      rw [hinv]
      exact ⟨fun h hfix => h (by rw [hfix]), fun h hfix => h (σ.1.injective hfix)⟩
    have hmaps_to : ∀ (x : β) (C D : Finset β),
        (C = C₁ ∨ C = C₂) → (D = C₁ ∨ D = C₂) → x ∈ C → σ.1 x ∈ D → ∀ y ∈ C, σ.1 y ∈ D := by
      intro x C D hC hD hx hσx y hy
      have hy_eq : ∃ k : ℕ, (q ^ k) x = y := by
        rcases hC with rfl | rfl <;>
        · rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
          rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩
          refine ⟨(j - i).val, ?_⟩
          rw [← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_orderOf, hq_ord]
          have : ((j - i).val + i.val) % 5 = j.val := by
            have := congrArg ZMod.val (sub_add_cancel j i)
            rwa [ZMod.val_add] at this
          rw [this]
      rcases hy_eq with ⟨k, rfl⟩
      have h1 := congrFun (congrArg DFunLike.coe (hcomm k)) x
      simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h1
      rcases hD with rfl | rfl <;>
      · rcases Finset.mem_image.1 hσx with ⟨a, _, ha⟩
        rw [h1, ← ha, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_orderOf, hq_ord]
        refine Finset.mem_image.2 ⟨((u.val.val * k + a.val : ℕ) : ZMod 5), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast]
    have hx₁_mem : x₁ ∈ C₁ := Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp⟩
    have hx₂_mem : x₂ ∈ C₂ := Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp⟩
    have hσx₁_supp : σ.1 x₁ ∈ C₁ ∪ C₂ := by rw [← hsupp_eq]; exact (hpres_supp x₁).2 hx₁
    have hσx₂_supp : σ.1 x₂ ∈ C₁ ∪ C₂ := by rw [← hsupp_eq]; exact (hpres_supp x₂).2 hx₂
    rcases Finset.mem_union.1 hσx₁_supp with h11 | h12
    · have hC1_to_C1 := hmaps_to x₁ C₁ C₁ (Or.inl rfl) (Or.inl rfl) hx₁_mem h11
      rcases Finset.mem_union.1 hσx₂_supp with h21 | h22
      · exfalso
        have hC2_to_C1 := hmaps_to x₂ C₂ C₁ (Or.inr rfl) (Or.inl rfl) hx₂_mem h21
        have hsub : (C₁ ∪ C₂).image σ.1 ⊆ C₁ := by
          intro y hy; rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
          rcases Finset.mem_union.1 hz with hz1 | hz2
          · exact hC1_to_C1 z hz1
          · exact hC2_to_C1 z hz2
        have hcard10 : ((C₁ ∪ C₂).image σ.1).card = 10 := by
          rw [Finset.card_image_of_injective _ σ.1.injective,
            Finset.card_union_of_disjoint hC_disj, hC₁_card, hC₂_card]
        have := Finset.card_le_card hsub; omega
      · exact Or.inl ⟨hC1_to_C1, hmaps_to x₂ C₂ C₂ (Or.inr rfl) (Or.inr rfl) hx₂_mem h22⟩
    · have hC1_to_C2 := hmaps_to x₁ C₁ C₂ (Or.inl rfl) (Or.inr rfl) hx₁_mem h12
      rcases Finset.mem_union.1 hσx₂_supp with h21 | h22
      · exact Or.inr ⟨hC1_to_C2, hmaps_to x₂ C₂ C₁ (Or.inr rfl) (Or.inl rfl) hx₂_mem h21⟩
      · exfalso
        have hC2_to_C2 := hmaps_to x₂ C₂ C₂ (Or.inr rfl) (Or.inr rfl) hx₂_mem h22
        have hsub : (C₁ ∪ C₂).image σ.1 ⊆ C₂ := by
          intro y hy; rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
          rcases Finset.mem_union.1 hz with hz1 | hz2
          · exact hC1_to_C2 z hz1
          · exact hC2_to_C2 z hz2
        have hcard10 : ((C₁ ∪ C₂).image σ.1).card = 10 := by
          rw [Finset.card_image_of_injective _ σ.1.injective,
            Finset.card_union_of_disjoint hC_disj, hC₁_card, hC₂_card]
        have := Finset.card_le_card hsub; omega
  let φ_swap : N →* Equiv.Perm Bool :=
    { toFun := fun σ => if σ.1 x₁ ∈ C₁ then 1 else Equiv.swap false true
      map_one' := by
        have hx₁_mem : x₁ ∈ C₁ := Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp⟩
        simp [hx₁_mem]
      map_mul' := fun σ τ => by
        have hx₁_mem : x₁ ∈ C₁ := Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp⟩
        rcases hσ_orb σ with ⟨hσ1, hσ2⟩ | ⟨hσ1, hσ2⟩ <;>
        rcases hσ_orb τ with ⟨hτ1, hτ2⟩ | ⟨hτ1, hτ2⟩
        · have h1 : σ.1 x₁ ∈ C₁ := hσ1 x₁ hx₁_mem
          have h2 : τ.1 x₁ ∈ C₁ := hτ1 x₁ hx₁_mem
          have h3 : (σ * τ).1 x₁ ∈ C₁ := hσ1 (τ.1 x₁) h2
          simp only [h1, h2, h3, ↓reduceIte, mul_one]
        · have h1 : σ.1 x₁ ∈ C₁ := hσ1 x₁ hx₁_mem
          have h2 : τ.1 x₁ ∉ C₁ := fun hm => Finset.disjoint_left.1 hC_disj hm (hτ1 x₁ hx₁_mem)
          have h3 : (σ * τ).1 x₁ ∉ C₁ := fun hm =>
            Finset.disjoint_left.1 hC_disj hm (hσ2 (τ.1 x₁) (hτ1 x₁ hx₁_mem))
          simp only [h1, h2, h3, ↓reduceIte, one_mul]
        · have h1 : σ.1 x₁ ∉ C₁ := fun hm => Finset.disjoint_left.1 hC_disj hm (hσ1 x₁ hx₁_mem)
          have h2 : τ.1 x₁ ∈ C₁ := hτ1 x₁ hx₁_mem
          have h3 : (σ * τ).1 x₁ ∉ C₁ := fun hm =>
            Finset.disjoint_left.1 hC_disj hm (hσ1 (τ.1 x₁) h2)
          simp only [h1, h2, h3, ↓reduceIte, mul_one]
        · have h1 : σ.1 x₁ ∉ C₁ := fun hm => Finset.disjoint_left.1 hC_disj hm (hσ1 x₁ hx₁_mem)
          have h2 : τ.1 x₁ ∉ C₁ := fun hm => Finset.disjoint_left.1 hC_disj hm (hτ1 x₁ hx₁_mem)
          have h3 : (σ * τ).1 x₁ ∈ C₁ := hσ2 (τ.1 x₁) (hτ1 x₁ hx₁_mem)
          simp only [h1, h2, h3, ↓reduceIte, Equiv.swap_mul_self] }
  let φ_aut : N →* (ZMod 5)ˣ :=
    { toFun := fun σ => (hconj_pow σ).choose
      map_one' := ((hconj_pow 1).choose_spec.2 1 (by simp [ZMod.val_one])).symm
      map_mul' := fun σ τ => by
        symm
        apply (hconj_pow (σ * τ)).choose_spec.2
        have hσ := (hconj_pow σ).choose_spec.1
        have hτ := (hconj_pow τ).choose_spec.1
        set u := (hconj_pow σ).choose
        set v := (hconj_pow τ).choose
        have hmul : (σ * τ).1 * q * (σ * τ).1⁻¹ = q ^ (u.val.val * v.val.val) := by
          calc (σ.1 * τ.1) * q * (σ.1 * τ.1)⁻¹ = σ.1 * (τ.1 * q * τ.1⁻¹) * σ.1⁻¹ := by group
          _ = σ.1 * (q ^ v.val.val) * σ.1⁻¹ := by rw [hτ]
          _ = (σ.1 * q * σ.1⁻¹) ^ v.val.val := by rw [conj_pow]
          _ = (q ^ u.val.val) ^ v.val.val := by rw [hσ]
          _ = q ^ (u.val.val * v.val.val) := by rw [← pow_mul]
        rw [hmul, ← pow_mod_orderOf, hq_ord]
        have hval : ((u * v).val).val = (u.val.val * v.val.val) % 5 := by simp [ZMod.val_mul]
        rw [hval] }
  let Φ : N →* Equiv.Perm Bool × (ZMod 5)ˣ := φ_swap.prod φ_aut
  have hker_dvd : Nat.card Φ.ker ∣ 25 := by
    have hidx : ∀ (σ : Φ.ker), (∃! i : ZMod 5, (q ^ i.val) x₁ = σ.1.1 x₁) ∧
        (∃! j : ZMod 5, (q ^ j.val) x₂ = σ.1.1 x₂) := by
      intro σ
      have hsw : φ_swap σ.1 = 1 := (Prod.ext_iff.1 σ.2).1
      have hx₁C₁ : σ.1.1 x₁ ∈ C₁ := by
        by_contra hnot
        have : φ_swap σ.1 = Equiv.swap false true := by simp [φ_swap, hnot]
        rw [hsw] at this
        have := congrFun (congrArg DFunLike.coe this) false; simp at this
      have hx₂C₂ : σ.1.1 x₂ ∈ C₂ := by
        rcases hσ_orb σ.1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 x₂ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp⟩)
        · exfalso
          exact Finset.disjoint_left.1 hC_disj hx₁C₁
            (h1 x₁ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp⟩))
      rcases Finset.mem_image.1 hx₁C₁ with ⟨i, _, hi⟩
      rcases Finset.mem_image.1 hx₂C₂ with ⟨j, _, hj⟩
      exact ⟨⟨i, hi, fun i' hi' => hpow_inj x₁ hx₁ (hi'.trans hi.symm)⟩,
        ⟨j, hj, fun j' hj' => hpow_inj x₂ hx₂ (hj'.trans hj.symm)⟩⟩
    let ψ : Φ.ker →* Multiplicative (ZMod 5 × ZMod 5) :=
      { toFun := fun σ => Multiplicative.ofAdd ((hidx σ).1.choose, (hidx σ).2.choose)
        map_one' := by
          change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0, 0)
          congr 1; ext
          · exact ((hidx 1).1.choose_spec.2 0 (by simp)).symm
          · exact ((hidx 1).2.choose_spec.2 0 (by simp)).symm
        map_mul' := fun σ τ => by
          have hcomm_σ : ∀ k : ℕ, σ.1.1 * q ^ k = q ^ k * σ.1.1 := by
            have haut : φ_aut σ.1 = 1 := (Prod.ext_iff.1 σ.2).2
            have h1 := (hconj_pow σ.1).choose_spec.1
            change σ.1.1 * q * σ.1.1⁻¹ = q ^ (φ_aut σ.1).val.val at h1
            rw [haut, Units.val_one, ZMod.val_one, pow_one] at h1
            have hstep : σ.1.1 * q = q * σ.1.1 := by
              calc σ.1.1 * q = (σ.1.1 * q * σ.1.1⁻¹) * σ.1.1 := by group
              _ = q * σ.1.1 := by rw [h1]
            intro k; induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', ← mul_assoc, hstep, mul_assoc, ih, ← mul_assoc]
          change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_, _)
          congr 1; ext
          · symm; apply (hidx (σ * τ)).1.choose_spec.2
            set iσ := (hidx σ).1.choose
            set iτ := (hidx τ).1.choose
            have hiσ : (q ^ iσ.val) x₁ = σ.1.1 x₁ := (hidx σ).1.choose_spec.1
            have hiτ : (q ^ iτ.val) x₁ = τ.1.1 x₁ := (hidx τ).1.choose_spec.1
            have hc := congrFun (congrArg DFunLike.coe (hcomm_σ iτ.val)) x₁
            simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hc
            change (q ^ (iσ + iτ).val) x₁ = σ.1.1 (τ.1.1 x₁)
            have hmod := pow_mod_orderOf q (iσ.val + iτ.val)
            rw [hq_ord] at hmod
            rw [← hiτ, hc, ← hiσ, ← Equiv.Perm.mul_apply, ← pow_add, ZMod.val_add, hmod, add_comm]
          · symm; apply (hidx (σ * τ)).2.choose_spec.2
            set jσ := (hidx σ).2.choose
            set jτ := (hidx τ).2.choose
            have hjσ : (q ^ jσ.val) x₂ = σ.1.1 x₂ := (hidx σ).2.choose_spec.1
            have hjτ : (q ^ jτ.val) x₂ = τ.1.1 x₂ := (hidx τ).2.choose_spec.1
            have hc := congrFun (congrArg DFunLike.coe (hcomm_σ jτ.val)) x₂
            simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hc
            change (q ^ (jσ + jτ).val) x₂ = σ.1.1 (τ.1.1 x₂)
            have hmod := pow_mod_orderOf q (jσ.val + jτ.val)
            rw [hq_ord] at hmod
            rw [← hjτ, hc, ← hjσ, ← Equiv.Perm.mul_apply, ← pow_add, ZMod.val_add, hmod, add_comm] }
    have hψ_inj : Function.Injective ψ := by
      intro σ τ hst
      have heq := Multiplicative.ofAdd.injective hst
      have hfst : (hidx σ).1.choose = (hidx τ).1.choose := congrArg Prod.fst heq
      have hsnd : (hidx σ).2.choose = (hidx τ).2.choose := congrArg Prod.snd heq
      have h1 : σ.1.1 x₁ = τ.1.1 x₁ := by
        calc σ.1.1 x₁ = (q ^ (hidx σ).1.choose.val) x₁ := (hidx σ).1.choose_spec.1.symm
        _ = (q ^ (hidx τ).1.choose.val) x₁ := by rw [hfst]
        _ = τ.1.1 x₁ := (hidx τ).1.choose_spec.1
      have h2 : σ.1.1 x₂ = τ.1.1 x₂ := by
        calc σ.1.1 x₂ = (q ^ (hidx σ).2.choose.val) x₂ := (hidx σ).2.choose_spec.1.symm
        _ = (q ^ (hidx τ).2.choose.val) x₂ := by rw [hsnd]
        _ = τ.1.1 x₂ := (hidx τ).2.choose_spec.1
      have hcomm : ∀ (ρ : Φ.ker) (k : ℕ), ρ.1.1 * q ^ k = q ^ k * ρ.1.1 := by
        intro ρ
        have haut : φ_aut ρ.1 = 1 := (Prod.ext_iff.1 ρ.2).2
        have hstep : ρ.1.1 * q = q * ρ.1.1 := by
          have hc := (hconj_pow ρ.1).choose_spec.1
          change ρ.1.1 * q * ρ.1.1⁻¹ = q ^ (φ_aut ρ.1).val.val at hc
          rw [haut, Units.val_one, ZMod.val_one, pow_one] at hc
          calc ρ.1.1 * q = (ρ.1.1 * q * ρ.1.1⁻¹) * ρ.1.1 := by group
          _ = q * ρ.1.1 := by rw [hc]
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', ← mul_assoc, hstep, mul_assoc, ih, ← mul_assoc]
      apply Subtype.ext; apply Subtype.ext; ext y
      by_cases hy : y ∈ C₁ ∪ C₂
      · rcases Finset.mem_union.1 hy with hy1 | hy2
        · rcases Finset.mem_image.1 hy1 with ⟨i, _, rfl⟩
          have hcσ := congrFun (congrArg DFunLike.coe (hcomm σ i.val)) x₁
          have hcτ := congrFun (congrArg DFunLike.coe (hcomm τ i.val)) x₁
          simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hcσ hcτ
          rw [hcσ, hcτ, h1]
        · rcases Finset.mem_image.1 hy2 with ⟨i, _, rfl⟩
          have hcσ := congrFun (congrArg DFunLike.coe (hcomm σ i.val)) x₂
          have hcτ := congrFun (congrArg DFunLike.coe (hcomm τ i.val)) x₂
          simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hcσ hcτ
          rw [hcσ, hcτ, h2]
      · have hfix_unique : ∀ (ρ : Φ.ker), ρ.1.1 y = y := by
          intro ρ
          have hnot_u : ρ.1.1 y ∉ C₁ ∪ C₂ := by
            intro hm
            have hsw : φ_swap ρ.1 = 1 := (Prod.ext_iff.1 ρ.2).1
            have hx₁C₁ : ρ.1.1 x₁ ∈ C₁ := by
              by_contra hnot
              have : φ_swap ρ.1 = Equiv.swap false true := by simp [φ_swap, hnot]
              rw [hsw] at this
              have := congrFun (congrArg DFunLike.coe this) false; simp at this
            rcases hσ_orb ρ.1 with ⟨h1', h2'⟩ | ⟨h1', _⟩
            · have himg : (C₁ ∪ C₂).image ρ.1.1 = C₁ ∪ C₂ := by
                apply Finset.eq_of_subset_of_card_le
                · intro z hz; rcases Finset.mem_image.1 hz with ⟨w, hw, rfl⟩
                  rcases Finset.mem_union.1 hw with hw1 | hw2
                  · exact Finset.mem_union_left _ (h1' w hw1)
                  · exact Finset.mem_union_right _ (h2' w hw2)
                · rw [Finset.card_image_of_injective _ ρ.1.1.injective]
              rw [← himg] at hm
              rcases Finset.mem_image.1 hm with ⟨w, hw, hwy⟩
              exact hy (ρ.1.1.injective hwy ▸ hw)
            · exact Finset.disjoint_left.1 hC_disj hx₁C₁
                (h1' x₁ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp⟩))
          have hcompl_card : (C₁ ∪ C₂)ᶜ.card = 1 := by
            rw [Finset.card_compl, hβ, Finset.card_union_of_disjoint hC_disj, hC₁_card, hC₂_card]
          rcases Finset.card_eq_one.1 hcompl_card with ⟨a₀, ha₀⟩
          have hy_eq : y = a₀ := Finset.mem_singleton.1 (ha₀ ▸ Finset.mem_compl.2 hy)
          have hρy_eq : ρ.1.1 y = a₀ := Finset.mem_singleton.1 (ha₀ ▸ Finset.mem_compl.2 hnot_u)
          rw [hρy_eq, hy_eq]
        rw [hfix_unique σ, hfix_unique τ]
    have hdvd := card_dvd_of_injective_hom ψ hψ_inj
    have h25 : Nat.card (Multiplicative (ZMod 5 × ZMod 5)) = 25 := by
      rw [Nat.card_eq_fintype_card]; decide
    rwa [h25] at hdvd
  have hrange_dvd : Nat.card Φ.range ∣ 8 := by
    have hdvd := Subgroup.card_subgroup_dvd_card Φ.range
    have h8 : Nat.card (Equiv.Perm Bool × (ZMod 5)ˣ) = 8 := by
      rw [Nat.card_eq_fintype_card]; decide
    rwa [h8] at hdvd
  have hcard_N : Nat.card N = Nat.card Φ.ker * Nat.card Φ.range := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Φ.ker
    have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv
    rw [h2, mul_comm] at h1; exact h1
  rw [hcard_N, show (200 : ℕ) = 25 * 8 by norm_num]
  exact mul_dvd_mul hker_dvd hrange_dvd


end SmallPrimitiveCases

end

end Papers.lipics_icalp_2026_187
