module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Leonetti, "A characterization of
   Sophie Germain primes - II", arXiv:2609.20208, https://arxiv.org/abs/2609.20208. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20208/README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Papers.arxiv_2609_20208.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Papers.arxiv_2609_20208.OddSufficiency
import Papers.arxiv_2609_20208.ResidueObstructions

/-!
# Characterization of Odd Nice Integers as Safe Primes

This module proves the necessity direction of Theorem 1.1 (, citing
Theorem 1.1 of `MR3786640`) in `arXiv:2609.20208` via Wilson's theorem on divisor fibers of
`(ZMod (p - 1))`, and combines it with `OddSufficiency` and `ResidueObstructions` to establish the
full odd characterization: an odd integer `n ≥ 5` is nice if and only if `n` is a safe prime
(equivalently, `(n - 1) / 2` is a Sophie Germain prime), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_20208.prime_sub_one_div_two_of_odd_prime_isNice_of_squarefree`:
  if `p ≥ 5` is a nice prime with `7 ≤ p → ¬ 4 ∣ p - 1` and `Squarefree ((p - 1) / 2)`, then
  `(p - 1) / 2` is prime.
* `Papers.arxiv_2609_20208.prime_sub_one_div_two_of_odd_prime_isNice`:
  if `p ≥ 5` is a nice prime, then `(p - 1) / 2` is prime.
* `Papers.arxiv_2609_20208.isSafePrime_of_odd_isNice`:
  every odd nice integer `n ≥ 5` is a safe prime.
* `Papers.arxiv_2609_20208.isNice_iff_isSafePrime_of_odd`:
  for odd `n ≥ 5`, `IsNice n ↔ Nat.IsSafePrime n`.
* `Papers.arxiv_2609_20208.isNice_iff_isSophieGermainPrime_of_odd`:
  for odd `n ≥ 5`, `IsNice n ↔ Nat.IsSophieGermainPrime ((n - 1) / 2)`.

## Source correspondence

* Theorem 1.1: `main.tex`
  (Section 1, lines 126--129, , citing Theorem 1.1 of `MR3786640`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20208

open PaperLib

/-! ### Arithmetic helpers for squarefree moduli and gcd compatibility -/

private lemma squarefree_two_mul {s : ℕ} (hs : Squarefree s) (h2 : ¬ 2 ∣ s) :
    Squarefree (2 * s) := by
  intro x hx
  have h2x : ¬ 2 ∣ x := by
    intro hdx
    have h4 : 2 * 2 ∣ 2 * s := (mul_dvd_mul hdx hdx).trans hx
    exact h2 ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h4)
  have hcop : Nat.Coprime (x * x) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h2x).mul_right
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2x)).symm
  exact hs x (hcop.dvd_of_dvd_mul_left hx)

private lemma exists_two_odd_prime_divisors {s : ℕ} (hs3 : 3 ≤ s) (hns : ¬ s.Prime)
    (hsq : Squarefree s) (h2 : ¬ 2 ∣ s) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ 2 < q₁ ∧ 2 < q₂ ∧ q₁ ∣ s ∧ q₂ ∣ s := by
  let q₁ := s.minFac
  have hq₁ : q₁.Prime := Nat.minFac_prime (by omega)
  have hq₁s : q₁ ∣ s := Nat.minFac_dvd s
  have hq₁_lt : q₁ < s := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun h ↦ hns (h ▸ hq₁)
  have hq₁_mul : q₁ * (s / q₁) = s := Nat.mul_div_cancel' hq₁s
  have ht_gt : 1 < s / q₁ := by
    by_contra ht
    have hle : s / q₁ ≤ 1 := by omega
    have hmul : q₁ * (s / q₁) ≤ q₁ * 1 := Nat.mul_le_mul_left q₁ hle
    omega
  let q₂ := (s / q₁).minFac
  have hq₂ : q₂.Prime := Nat.minFac_prime (by omega)
  have hq₂t : q₂ ∣ s / q₁ := Nat.minFac_dvd (s / q₁)
  have hq₂s : q₂ ∣ s := hq₂t.trans (Nat.div_dvd_of_dvd hq₁s)
  have hne : q₁ ≠ q₂ := by
    intro heq
    rw [← heq] at hq₂t
    have hsq_dvd : q₁ * q₁ ∣ s := by
      rw [← hq₁_mul]
      exact Nat.mul_dvd_mul_left q₁ hq₂t
    exact hq₁.not_isUnit (hsq q₁ hsq_dvd)
  have hq₁_gt2 : 2 < q₁ := by
    have hle := hq₁.two_le
    by_contra h
    have heq : q₁ = 2 := by omega
    exact h2 (heq ▸ hq₁s)
  have hq₂_gt2 : 2 < q₂ := by
    have hle := hq₂.two_le
    by_contra h
    have heq : q₂ = 2 := by omega
    exact h2 (heq ▸ hq₂s)
  exact ⟨q₁, q₂, hq₁, hq₂, hne, hq₁_gt2, hq₂_gt2, hq₁s, hq₂s⟩

private lemma zmod_gcd_dvd_iff {m d : ℕ} (hd : d ∣ m) (z : ZMod m) :
    d ∣ Nat.gcd z.val m ↔ d ∣ z.val :=
  Nat.dvd_gcd_iff.trans (and_iff_left hd)

private lemma zmod_castHom_eq_zero_iff {m d : ℕ} [NeZero m] (hd : d ∣ m) (z : ZMod m) :
    ZMod.castHom hd (ZMod d) z = 0 ↔ d ∣ z.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private lemma zmod_gcd_dvd_mul {m : ℕ} [NeZero m] (a b : ZMod m) :
    Nat.gcd a.val m ∣ Nat.gcd (a * b).val m := by
  set d := Nat.gcd a.val m
  have hdm : d ∣ m := Nat.gcd_dvd_right a.val m
  rw [zmod_gcd_dvd_iff hdm, ← zmod_castHom_eq_zero_iff hdm, map_mul,
    (zmod_castHom_eq_zero_iff hdm a).mpr (Nat.gcd_dvd_left a.val m), zero_mul]

private lemma zmod_gcd_comp_eq_of_bijective {m : ℕ} [NeZero m] {y : ZMod m → ZMod m}
    (hy_bij : Function.Bijective y)
    (hdiv : ∀ x, Nat.gcd x.val m ∣ Nat.gcd (y x).val m) (x : ZMod m) :
    Nat.gcd (y x).val m = Nat.gcd x.val m := by
  set d := Nat.gcd (y x).val m
  let A : Finset (ZMod m) := Finset.univ.filter (fun z ↦ d ∣ Nat.gcd z.val m)
  have hsub : A.image y ⊆ A := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, hz.2.trans (hdiv z)⟩
  have heq : A.image y = A :=
    Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective A hy_bij.injective).ge
  have hyx_mem : y x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_rfl⟩
  rw [← heq] at hyx_mem
  rcases Finset.mem_image.mp hyx_mem with ⟨x', hx', hxx'⟩
  have hx_eq : x' = x := hy_bij.injective hxx'
  rw [hx_eq, Finset.mem_filter] at hx'
  exact Nat.dvd_antisymm hx'.2 (hdiv x)

/-! ### Extraction of the exponent map `τ` from `IsNice p` -/

private abbrev IccSetP (p : ℕ) := {k : ℕ // k ∈ Finset.Icc 1 p}

private lemma univ_option_map {α β : Type*} [Fintype α] (h : Option α → β) :
    (Finset.univ : Finset (Option α)).val.map h =
      (Finset.univ : Finset α).val.map (h ∘ some) + {h none} := by
  classical
  have hopt : (Finset.univ : Finset (Option α)) =
      insert none ((Finset.univ : Finset α).map ⟨some, Option.some_injective _⟩) := by
    ext o
    cases o <;> simp
  rw [hopt, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Finset.map_val,
    Multiset.map_map, ← Multiset.singleton_add, add_comm]
  rfl

private lemma exists_tau_of_odd_prime_isNice {p m : ℕ} [NeZero m] (hp : p.Prime)
    (hp7 : 7 ≤ p) (hm_eq : m = p - 1) (hnice : IsNice p) :
    ∃ (τ : ZMod m → ZMod m) (c₀ : ZMod m),
      Function.Bijective (fun x ↦ τ x * x) ∧
      (Finset.univ : Finset (ZMod m)).val.map τ + {c₀} =
        (Finset.univ : Finset (ZMod m)).val + {1} := by
  have : NeZero p := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ξ, hξ⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
  rw [Nat.card_eq_fintype_card, ZMod.card_units, ← hm_eq] at hξ
  let ePowFun : ZMod m → (ZMod p)ˣ := fun x ↦ ξ ^ x.val
  have hePow_inj : Function.Injective ePowFun := by
    intro x₁ x₂ h
    dsimp [ePowFun] at h
    rw [pow_inj_mod, hξ, Nat.mod_eq_of_lt (ZMod.val_lt x₁),
      Nat.mod_eq_of_lt (ZMod.val_lt x₂)] at h
    exact ZMod.val_injective m h
  have hePow_bij : Function.Bijective ePowFun :=
    (Fintype.bijective_iff_injective_and_card ePowFun).mpr
      ⟨hePow_inj, by rw [ZMod.card, ZMod.card_units, ← hm_eq]⟩
  let ePow : ZMod m ≃ (ZMod p)ˣ := Equiv.ofBijective ePowFun hePow_bij
  have hePow_pow : ∀ (x : ZMod m) (e : ℕ),
      ((ePow x : (ZMod p)ˣ) : ZMod p) ^ e =
        ((ePow ((e : ZMod m) * x) : (ZMod p)ˣ) : ZMod p) := by
    intro x e
    rw [← Units.val_pow_eq_pow_val]
    congr 1
    dsimp [ePow, ePowFun]
    rw [← pow_mul, pow_inj_mod, hξ, Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.val_natCast,
      Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
  rcases isNice_iff_Icc_perm.mp hnice with ⟨_, σ, hσ_bij⟩
  have hcard_IccP : Fintype.card (IccSetP p) = p := by
    rw [Fintype.card_coe, Nat.card_Icc]
    omega
  let kp : IccSetP p := ⟨p, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  let kOf : ZMod m → IccSetP p := fun x ↦
    ⟨((ePow x : (ZMod p)ˣ) : ZMod p).val, Finset.mem_Icc.mpr ⟨by
      have hne : ((ePow x : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
      have hv : ((ePow x : (ZMod p)ˣ) : ZMod p).val ≠ 0 :=
        fun h ↦ hne (by rw [← ZMod.natCast_zmod_val ((ePow x : (ZMod p)ˣ) : ZMod p), h,
          Nat.cast_zero])
      omega, (ZMod.val_lt _).le⟩⟩
  have hkOf_lt : ∀ x : ZMod m, (kOf x).1 < p := fun x ↦ ZMod.val_lt _
  have hkOf_inj : Function.Injective kOf := by
    intro x₁ x₂ h
    have hv := congrArg Subtype.val h
    exact ePow.injective (Units.ext (ZMod.val_injective p hv))
  let domFun : Option (ZMod m) → IccSetP p := fun o ↦
    match o with
    | none => kp
    | some x => kOf x
  have hdom_inj : Function.Injective domFun := by
    intro o₁ o₂ h
    rcases o₁ with _ | x₁ <;> rcases o₂ with _ | x₂
    · rfl
    · have hv := congrArg Subtype.val h
      have hlt := hkOf_lt x₂
      dsimp [domFun, kp] at hv
      omega
    · have hv := congrArg Subtype.val h
      have hlt := hkOf_lt x₁
      dsimp [domFun, kp] at hv
      omega
    · exact congrArg some (hkOf_inj h)
  let eDom : Option (ZMod m) ≃ IccSetP p := Equiv.ofBijective domFun
    ((Fintype.bijective_iff_injective_and_card domFun).mpr
      ⟨hdom_inj, by rw [Fintype.card_option, ZMod.card, hcard_IccP]; omega⟩)
  let τ : ZMod m → ZMod m := fun x ↦ ((σ (kOf x)).1 : ZMod m)
  let c₀ : ZMod m := ((σ kp).1 : ZMod m)
  refine ⟨τ, c₀, ?_, ?_⟩
  · refine (Fintype.bijective_iff_injective_and_card (fun x ↦ τ x * x)).mpr ⟨?_, rfl⟩
    intro x₁ x₂ hmul
    change τ x₁ * x₁ = τ x₂ * x₂ at hmul
    have hpow (x : ZMod m) :
        (((kOf x).1 ^ (σ (kOf x)).1 : ℕ) : ZMod p) =
          ((ePow (τ x * x) : (ZMod p)ˣ) : ZMod p) := by
      rw [Nat.cast_pow]
      have hcast : ((kOf x).1 : ZMod p) = ((ePow x : (ZMod p)ˣ) : ZMod p) :=
        ZMod.natCast_zmod_val _
      rw [hcast, hePow_pow]
    have heq_f : (((kOf x₁).1 ^ (σ (kOf x₁)).1 : ℕ) : ZMod p) =
        (((kOf x₂).1 ^ (σ (kOf x₂)).1 : ℕ) : ZMod p) := by
      rw [hpow x₁, hpow x₂, hmul]
    exact hkOf_inj (hσ_bij.injective heq_f)
  · let proj : IccSetP p → ZMod m := fun k ↦ (k.1 : ZMod m)
    let stdFun : Option (ZMod m) → IccSetP p := fun o ↦
      match o with
      | none => kp
      | some z => ⟨if z = 0 then m else z.val, Finset.mem_Icc.mpr (by
          split_ifs with hz
          · omega
          · have h0 : z.val ≠ 0 :=
              fun h ↦ hz (by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero])
            have hlt := ZMod.val_lt z
            omega)⟩
    have hstd_cast (z : ZMod m) : ((stdFun (some z)).1 : ZMod m) = z := by
      dsimp [stdFun]
      split_ifs with hz
      · rw [hz, ZMod.natCast_self]
      · exact ZMod.natCast_zmod_val z
    have hstd_lt (z : ZMod m) : (stdFun (some z)).1 < p := by
      dsimp [stdFun]
      split_ifs with hz
      · omega
      · have hlt := ZMod.val_lt z
        omega
    have hstd_inj : Function.Injective stdFun := by
      intro o₁ o₂ h
      rcases o₁ with _ | z₁ <;> rcases o₂ with _ | z₂
      · rfl
      · have hv := congrArg Subtype.val h
        have hlt := hstd_lt z₂
        change p = (stdFun (some z₂)).1 at hv
        omega
      · have hv := congrArg Subtype.val h
        have hlt := hstd_lt z₁
        change (stdFun (some z₁)).1 = p at hv
        omega
      · have hc := congrArg (fun k : IccSetP p ↦ (k.1 : ZMod m)) h
        rw [hstd_cast z₁, hstd_cast z₂] at hc
        exact congrArg some hc
    let eStd : Option (ZMod m) ≃ IccSetP p := Equiv.ofBijective stdFun
      ((Fintype.bijective_iff_injective_and_card stdFun).mpr
        ⟨hstd_inj, by rw [Fintype.card_option, ZMod.card, hcard_IccP]; omega⟩)
    have hperm : (Finset.univ : Finset (IccSetP p)).val.map (proj ∘ σ) =
        (Finset.univ : Finset (IccSetP p)).val.map proj := by
      have hmap : (Finset.univ : Finset (IccSetP p)).map σ.toEmbedding = Finset.univ :=
        Finset.map_univ_equiv σ
      conv_rhs => rw [← hmap, Finset.map_val, Multiset.map_map]
      rfl
    have hlhs : (Finset.univ : Finset (IccSetP p)).val.map (proj ∘ σ) =
        (Finset.univ : Finset (ZMod m)).val.map τ + {c₀} := by
      have hmap : (Finset.univ : Finset (Option (ZMod m))).map eDom.toEmbedding = Finset.univ :=
        Finset.map_univ_equiv eDom
      rw [← hmap, Finset.map_val, Multiset.map_map, univ_option_map]
      rfl
    have hrhs : (Finset.univ : Finset (IccSetP p)).val.map proj =
        (Finset.univ : Finset (ZMod m)).val + {1} := by
      have hmap : (Finset.univ : Finset (Option (ZMod m))).map eStd.toEmbedding = Finset.univ :=
        Finset.map_univ_equiv eStd
      rw [← hmap, Finset.map_val, Multiset.map_map, univ_option_map]
      have hfun : (proj ∘ ⇑eStd.toEmbedding) ∘ some = id := by
        ext z
        exact hstd_cast z
      have hnone : (proj ∘ ⇑eStd.toEmbedding) none = 1 := by
        dsimp [proj, eStd, stdFun, kp]
        rw [show p = m + 1 by omega, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
      rw [hfun, Multiset.map_id, hnone]
    rw [← hlhs, ← hrhs, hperm]

/-! ### Wilson-theorem contradiction on divisor fibers and pigeonhole wrap-up -/

private lemma wilson_drop_of_prime_dvd {m : ℕ} [NeZero m] (hsqm : Squarefree m)
    {τ : ZMod m → ZMod m} {c₀ : ZMod m}
    (hy_bij : Function.Bijective (fun x ↦ τ x * x))
    (hmult : (Finset.univ : Finset (ZMod m)).val.map τ + {c₀} =
      (Finset.univ : Finset (ZMod m)).val + {1})
    (hdiv : ∀ x : ZMod m, Nat.gcd (τ x).val m ∣ Nat.gcd x.val m)
    {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hqm : q ∣ m) (hd2 : 2 ≤ m / q) :
    ∃ x : ZMod m, Nat.gcd x.val m = m / q ∧ Nat.gcd (τ x).val m < m / q := by
  let d := m / q
  have hdq : d * q = m := Nat.div_mul_cancel hqm
  have hdm : d ∣ m := ⟨q, hdq.symm⟩
  have hcop : Nat.Coprime d q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set c := Nat.gcd d q
    have hc_dvd : c * c ∣ m := by
      rw [← hdq]
      exact mul_dvd_mul (Nat.gcd_dvd_left d q) (Nat.gcd_dvd_right d q)
    exact Nat.isUnit_iff.mp (hsqm c hc_dvd)
  have : NeZero q := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  have : Fact q.Prime := ⟨hq⟩
  let g : ZMod m → ℕ := fun z ↦ Nat.gcd z.val m
  let X : Finset (ZMod m) := Finset.univ.filter (fun z ↦ g z = d)
  have hg1 : g 1 = 1 := by
    have hm1 : 1 < m := by
      have hmul : 2 * 2 < d * q := Nat.mul_lt_mul_of_le_of_lt hd2 hq2 (by omega)
      omega
    have hval1 : (1 : ZMod m).val = 1 := by
      simpa using ZMod.val_natCast_of_lt hm1
    simp [g, hval1]
  have h1_not_X : (1 : ZMod m) ∉ X := by
    rw [Finset.mem_filter]
    intro h
    have : (1 : ℕ) = d := hg1 ▸ h.2
    omega
  by_contra hno
  push Not at hno
  have hτ_mem : ∀ x ∈ X, τ x ∈ X := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdvd : g (τ x) ∣ d := hx.2 ▸ hdiv x
    have hle : g (τ x) ≤ d := Nat.le_of_dvd (by omega) hdvd
    have hge : d ≤ g (τ x) := hno x hx.2
    omega
  have hτ_inj : Set.InjOn τ X := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    obtain ⟨t₁, ht₁⟩ := Multiset.exists_cons_of_mem (Finset.mem_univ x₁)
    have hx₂_t₁ : x₂ ∈ t₁ := by
      have hx₂_u : x₂ ∈ (Finset.univ : Finset (ZMod m)).val := Finset.mem_univ x₂
      rw [ht₁, Multiset.mem_cons] at hx₂_u
      exact hx₂_u.resolve_left (fun h ↦ hne h.symm)
    obtain ⟨t₂, ht₂⟩ := Multiset.exists_cons_of_mem hx₂_t₁
    have hval_eq : (Finset.univ : Finset (ZMod m)).val = x₁ ::ₘ x₂ ::ₘ t₂ := by
      rw [ht₁, ht₂]
    have hcount_lhs : 2 ≤ ((Finset.univ : Finset (ZMod m)).val.map τ).count (τ x₁) := by
      rw [hval_eq, Multiset.map_cons, Multiset.map_cons, ← heq]
      simp [Multiset.count_cons_self]
    have hcount_le : ((Finset.univ : Finset (ZMod m)).val.map τ).count (τ x₁) ≤
        ((Finset.univ : Finset (ZMod m)).val.map τ + {c₀}).count (τ x₁) := by
      rw [Multiset.count_add]
      omega
    have hτx₁_ne : τ x₁ ≠ 1 := fun h ↦ h1_not_X (h ▸ hτ_mem x₁ hx₁)
    have hcount_rhs : ((Finset.univ : Finset (ZMod m)).val + {1}).count (τ x₁) = 1 := by
      rw [Multiset.count_add, Multiset.count_singleton,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hτx₁_ne), add_zero]
      exact Multiset.count_eq_one_of_mem (Finset.univ : Finset (ZMod m)).nodup (Finset.mem_univ _)
    rw [hmult, hcount_rhs] at hcount_le
    omega
  have hX_τ : X.image τ = X := by
    refine Finset.eq_of_subset_of_card_le ?_
      (Finset.card_image_of_injOn hτ_inj).ge
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact hτ_mem x hx
  let y : ZMod m → ZMod m := fun x ↦ τ x * x
  have hy_mem : ∀ x ∈ X, y x ∈ X := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hgy : g (y x) = g x := zmod_gcd_comp_eq_of_bijective hy_bij
      (fun z ↦ by
        show Nat.gcd z.val m ∣ Nat.gcd (τ z * z).val m
        rw [mul_comm]
        exact zmod_gcd_dvd_mul z (τ z)) x
    exact hgy.trans hx.2
  have hX_y : X.image y = X := by
    refine Finset.eq_of_subset_of_card_le ?_
      (Finset.card_image_of_injective X hy_bij.injective).ge
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact hy_mem x hx
  let π : ZMod m →+* ZMod q := ZMod.castHom hqm (ZMod q)
  let S : Finset (ZMod q) := Finset.univ.filter (fun u ↦ u ≠ 0)
  have hπ_mem : ∀ x ∈ X, π x ∈ S := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, fun h0 ↦ ?_⟩
    have hqx : q ∣ x.val := (zmod_castHom_eq_zero_iff hqm x).mp h0
    have hqg : q ∣ d := hx.2 ▸ Nat.dvd_gcd hqx hqm
    have hq1 : q ∣ 1 := by
      have hdvd := Nat.dvd_gcd hqg dvd_rfl
      rwa [Nat.coprime_iff_gcd_eq_one.mp hcop] at hdvd
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 1 < q) hq1
  let crt := ZMod.chineseRemainder hcop
  have hπ_inj : Set.InjOn π X := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, X] at hx₁ hx₂
    have hd₁ : d ∣ x₁.val := hx₁ ▸ Nat.gcd_dvd_left x₁.val m
    have hd₂ : d ∣ x₂.val := hx₂ ▸ Nat.gcd_dvd_left x₂.val m
    have hcrt_eq : crt (x₁.val : ZMod (d * q)) = crt (x₂.val : ZMod (d * q)) := by
      rw [map_natCast, map_natCast]
      ext
      · change (x₁.val : ZMod d) = (x₂.val : ZMod d)
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd₁, (ZMod.natCast_eq_zero_iff _ _).mpr hd₂]
      · change (x₁.val : ZMod q) = (x₂.val : ZMod q)
        have hπ₁ : π x₁ = (x₁.val : ZMod q) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x₁, map_natCast]
        have hπ₂ : π x₂ = (x₂.val : ZMod q) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x₂, map_natCast]
        rw [← hπ₁, ← hπ₂, heq]
    have hz_eq := crt.injective hcrt_eq
    have hv_eq := congrArg ZMod.val hz_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, hdq,
      Nat.mod_eq_of_lt (ZMod.val_lt x₁), Nat.mod_eq_of_lt (ZMod.val_lt x₂)] at hv_eq
    exact ZMod.val_injective m hv_eq
  have hπ_surj : ∀ u ∈ S, ∃ x ∈ X, π x = u := by
    intro u hu
    rw [Finset.mem_filter] at hu
    set n := (crt.symm (0, u)).val
    let x : ZMod m := (n : ZMod m)
    have hpair : ((n : ZMod d), (n : ZMod q)) = (0, u) := by
      have hcast : ((n : ZMod d), (n : ZMod q)) = (n : ZMod d × ZMod q) := rfl
      rw [hcast, ← map_natCast crt n, ZMod.natCast_zmod_val, crt.apply_symm_apply]
    have hnd : (n : ZMod d) = 0 := congrArg Prod.fst hpair
    have hnq : (n : ZMod q) = u := congrArg Prod.snd hpair
    have hπx : π x = u := by
      change ZMod.castHom hqm (ZMod q) (n : ZMod m) = u
      rw [map_natCast]
      exact hnq
    have hdx_mod : ZMod.castHom hdm (ZMod d) x = 0 := by
      change ZMod.castHom hdm (ZMod d) (n : ZMod m) = 0
      rw [map_natCast]
      exact hnd
    have hdx : d ∣ x.val := (zmod_castHom_eq_zero_iff hdm x).mp hdx_mod
    have hdg : d ∣ g x := (zmod_gcd_dvd_iff hdm x).mpr hdx
    have hgm : g x ∣ m := Nat.gcd_dvd_right x.val m
    rcases hdg with ⟨k, hk⟩
    have hkq : k ∣ q := by
      have : d * k ∣ d * q := by rw [← hk, hdq]; exact hgm
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < d)).mp this
    rcases (Nat.dvd_prime hq).mp hkq with rfl | hkq_eq
    · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩, hπx⟩
    · exfalso
      have hmg : m ∣ g x := by rw [hk, hkq_eq, hdq]
      have hqm_g : q ∣ g x := hqm.trans hmg
      have hqx : q ∣ x.val := hqm_g.trans (Nat.gcd_dvd_left x.val m)
      have hπ0 : π x = 0 := (zmod_castHom_eq_zero_iff hqm x).mpr hqx
      exact hu.2 (hπx.symm.trans hπ0)
  have hS_prod : ∏ u ∈ S, u = (-1 : ZMod q) := by
    rw [← ZMod.prod_Ico_one_prime q]
    symm
    refine Finset.prod_bij (fun k _ ↦ (k : ZMod q)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h0 ↦ ?_⟩
      have hk_val := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hk.2, ZMod.val_zero] at hk_val
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Ico] at hk₁ hk₂
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hk₁.2, ZMod.val_natCast_of_lt hk₂.2] at hv
      exact hv
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨u.val, Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt u⟩, ZMod.natCast_zmod_val u⟩
      have hu_val : u.val ≠ 0 :=
        fun h ↦ hu.2 (by rw [← ZMod.natCast_zmod_val u, h, Nat.cast_zero])
      omega
    · intro _ _; rfl
  have hX_prod : ∏ x ∈ X, π x = (-1 : ZMod q) := by
    rw [← hS_prod]
    refine Finset.prod_bij (fun x _ ↦ π x) hπ_mem (fun _ ha₁ _ ha₂ h ↦ hπ_inj ha₁ ha₂ h)
      (fun b hb ↦ by rcases hπ_surj b hb with ⟨a, ha, hab⟩; exact ⟨a, ha, hab⟩) ?_
    intro _ _; rfl
  have hτ_prod : ∏ x ∈ X, π (τ x) = (-1 : ZMod q) := by
    calc ∏ x ∈ X, π (τ x)
        = ∏ z ∈ X.image τ, π z := (Finset.prod_image hτ_inj).symm
      _ = ∏ z ∈ X, π z := by rw [hX_τ]
      _ = -1 := hX_prod
  have hy_prod : ∏ x ∈ X, π (y x) = (-1 : ZMod q) := by
    calc ∏ x ∈ X, π (y x)
        = ∏ z ∈ X.image y, π z := (Finset.prod_image (fun _ _ _ _ h ↦ hy_bij.injective h)).symm
      _ = ∏ z ∈ X, π z := by rw [hX_y]
      _ = -1 := hX_prod
  have hmul_prod : ∏ x ∈ X, π (y x) = (1 : ZMod q) := by
    calc ∏ x ∈ X, π (y x)
        = ∏ x ∈ X, (π (τ x) * π x) := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          dsimp [y]
          rw [map_mul]
      _ = (∏ x ∈ X, π (τ x)) * (∏ x ∈ X, π x) := Finset.prod_mul_distrib
      _ = (-1) * (-1) := by rw [hτ_prod, hX_prod]
      _ = 1 := by ring
  have hneg1_eq_1 : (-1 : ZMod q) = 1 := hy_prod.symm.trans hmul_prod
  have h2_eq_0 : ((2 : ℕ) : ZMod q) = 0 := by
    calc ((2 : ℕ) : ZMod q) = (1 : ZMod q) + 1 := by norm_num
      _ = (1 : ZMod q) + (-1) := congrArg ((1 : ZMod q) + ·) hneg1_eq_1.symm
      _ = 0 := add_neg_cancel 1
  have hq_dvd_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2_eq_0
  have hle2 : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd_2
  omega

private lemma prime_sub_one_div_two_aux {p m : ℕ} [NeZero m] (hp : p.Prime) (hp7 : 7 ≤ p)
    (hm_eq : m = p - 1) (hnice : IsNice p) (hnot4 : ¬ 4 ∣ p - 1)
    (hsq : Squarefree ((p - 1) / 2)) :
    ((p - 1) / 2).Prime := by
  let s := m / 2
  have hm_pos : 0 < m := by omega
  have hm_2s : m = 2 * s := by
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    omega
  have hs3 : 3 ≤ s := by omega
  have h2s : ¬ 2 ∣ s := by
    intro h
    rcases h with ⟨k, hk⟩
    exact hnot4 ⟨k, by omega⟩
  have hsq_s : Squarefree s := by
    simpa [s, hm_eq] using hsq
  have hsqm : Squarefree m := by
    rw [hm_2s]
    exact squarefree_two_mul hsq_s h2s
  by_contra hns_orig
  have hns : ¬ s.Prime := by simpa [s, hm_eq] using hns_orig
  obtain ⟨q₁, q₂, hq₁, hq₂, hne, hq₁_gt2, hq₂_gt2, hq₁s, hq₂s⟩ :=
    exists_two_odd_prime_divisors hs3 hns hsq_s h2s
  have hq₁m : q₁ ∣ m := hq₁s.trans ⟨2, by omega⟩
  have hq₂m : q₂ ∣ m := hq₂s.trans ⟨2, by omega⟩
  have hd₁_pos : 0 < m / q₁ := Nat.div_pos (Nat.le_of_dvd hm_pos hq₁m) (by omega)
  have hd₂_pos : 0 < m / q₂ := Nat.div_pos (Nat.le_of_dvd hm_pos hq₂m) (by omega)
  have hd₁_2 : 2 ≤ m / q₁ := by
    rw [hm_2s, Nat.mul_div_assoc 2 hq₁s]
    have : 0 < s / q₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁s) (by omega)
    omega
  have hd₂_2 : 2 ≤ m / q₂ := by
    rw [hm_2s, Nat.mul_div_assoc 2 hq₂s]
    have : 0 < s / q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₂s) (by omega)
    omega
  obtain ⟨τ, c₀, hy_bij, hmult⟩ := exists_tau_of_odd_prime_isNice hp hp7 hm_eq hnice
  have hdiv : ∀ x : ZMod m, Nat.gcd (τ x).val m ∣ Nat.gcd x.val m := by
    intro x
    have hgy : Nat.gcd (τ x * x).val m = Nat.gcd x.val m :=
      zmod_gcd_comp_eq_of_bijective hy_bij
        (fun z ↦ by rw [mul_comm]; exact zmod_gcd_dvd_mul z (τ z)) x
    rw [← hgy]
    exact zmod_gcd_dvd_mul (τ x) x
  obtain ⟨x₁, hx₁_eq, hx₁_lt⟩ :=
    wilson_drop_of_prime_dvd hsqm hy_bij hmult hdiv hq₁ hq₁_gt2 hq₁m hd₁_2
  obtain ⟨x₂, hx₂_eq, hx₂_lt⟩ :=
    wilson_drop_of_prime_dvd hsqm hy_bij hmult hdiv hq₂ hq₂_gt2 hq₂m hd₂_2
  let g : ZMod m → ℕ := fun z ↦ Nat.gcd z.val m
  set d₁' := g (τ x₁)
  set d₂' := g (τ x₂)
  have hgx₁ : g x₁ = m / q₁ := hx₁_eq
  have hgx₂ : g x₂ = m / q₂ := hx₂_eq
  have hd₁'_lt : d₁' < m / q₁ := hx₁_lt
  have hd₂'_lt : d₂' < m / q₂ := hx₂_lt
  have hd₁'_pos : 0 < d₁' := Nat.gcd_pos_of_pos_right _ hm_pos
  have hd₂'_pos : 0 < d₂' := Nat.gcd_pos_of_pos_right _ hm_pos
  have hd₁'_dvd : d₁' ∣ m / q₁ := hgx₁ ▸ hdiv x₁
  have hd₂'_dvd : d₂' ∣ m / q₂ := hgx₂ ▸ hdiv x₂
  let W : Finset (ZMod m) := Finset.univ.filter (fun z ↦ g z ∣ d₁' ∨ g z ∣ d₂')
  have h1_W : (1 : ZMod m) ∈ W := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Or.inl ?_⟩
    have hm1 : 1 < m := by omega
    have hval1 : (1 : ZMod m).val = 1 := by
      simpa using ZMod.val_natCast_of_lt hm1
    simp [g, hval1]
  have hW_closed : ∀ x ∈ W, τ x ∈ W := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hx.2 with h1 | h2
    · exact Or.inl ((hdiv x).trans h1)
    · exact Or.inr ((hdiv x).trans h2)
  have hx₁_not_W : x₁ ∉ W := by
    rw [Finset.mem_filter]
    intro hx
    rcases hx.2 with h1 | h2
    · rw [hgx₁] at h1
      have : m / q₁ ≤ d₁' := Nat.le_of_dvd hd₁'_pos h1
      omega
    · rw [hgx₁] at h2
      have hdd : m / q₁ ∣ m / q₂ := h2.trans hd₂'_dvd
      have hqm_eq1 : (m / q₁) * q₁ = m := Nat.div_mul_cancel hq₁m
      have hqm_eq2 : (m / q₂) * q₂ = m := Nat.div_mul_cancel hq₂m
      have hmul_dvd : q₂ * (m / q₁) ∣ q₁ * (m / q₁) := by
        calc q₂ * (m / q₁) ∣ q₂ * (m / q₂) := Nat.mul_dvd_mul_left q₂ hdd
          _ = m := by rw [mul_comm, hqm_eq2]
          _ = q₁ * (m / q₁) := by rw [mul_comm, hqm_eq1]
      have hq21 : q₂ ∣ q₁ := (Nat.mul_dvd_mul_iff_right hd₁_pos).mp hmul_dvd
      rcases (Nat.dvd_prime hq₁).mp hq21 with h2_1 | h2_q1
      · omega
      · exact hne h2_q1.symm
  have hx₂_not_W : x₂ ∉ W := by
    rw [Finset.mem_filter]
    intro hx
    rcases hx.2 with h1 | h2
    · rw [hgx₂] at h1
      have hdd : m / q₂ ∣ m / q₁ := h1.trans hd₁'_dvd
      have hqm_eq1 : (m / q₁) * q₁ = m := Nat.div_mul_cancel hq₁m
      have hqm_eq2 : (m / q₂) * q₂ = m := Nat.div_mul_cancel hq₂m
      have hmul_dvd : q₁ * (m / q₂) ∣ q₂ * (m / q₂) := by
        calc q₁ * (m / q₂) ∣ q₁ * (m / q₁) := Nat.mul_dvd_mul_left q₁ hdd
          _ = m := by rw [mul_comm, hqm_eq1]
          _ = q₂ * (m / q₂) := by rw [mul_comm, hqm_eq2]
      have hq12 : q₁ ∣ q₂ := (Nat.mul_dvd_mul_iff_right hd₂_pos).mp hmul_dvd
      rcases (Nat.dvd_prime hq₂).mp hq12 with h1_1 | h1_q2
      · omega
      · exact hne h1_q2
    · rw [hgx₂] at h2
      have : m / q₂ ≤ d₂' := Nat.le_of_dvd hd₂'_pos h2
      omega
  have hx₁₂_ne : x₁ ≠ x₂ := by
    intro heq
    have hmul : q₁ * (m / q₁) = q₂ * (m / q₁) := by
      have hqm_eq1 : (m / q₁) * q₁ = m := Nat.div_mul_cancel hq₁m
      have hqm_eq2 : (m / q₂) * q₂ = m := Nat.div_mul_cancel hq₂m
      have hdiv_eq : m / q₁ = m / q₂ := by
        calc m / q₁ = g x₁ := hgx₁.symm
          _ = g x₂ := by rw [heq]
          _ = m / q₂ := hgx₂
      rw [mul_comm, hqm_eq1, hdiv_eq, mul_comm, hqm_eq2]
    exact hne (Nat.eq_of_mul_eq_mul_right hd₁_pos hmul)
  have hτx₁_W : τ x₁ ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl dvd_rfl⟩
  have hτx₂_W : τ x₂ ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr dvd_rfl⟩
  let S : Finset (ZMod m) := insert x₁ (insert x₂ W)
  have hx₁_not_ins : x₁ ∉ insert x₂ W := by
    rw [Finset.mem_insert]
    exact not_or.mpr ⟨hx₁₂_ne, hx₁_not_W⟩
  have hS_card : S.card = W.card + 2 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hx₁_not_ins, Finset.card_insert_of_notMem hx₂_not_W]
  have hS_le : S.val.map τ ≤ (Finset.univ : Finset (ZMod m)).val.map τ :=
    Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
  have hS_in_W : ∀ z ∈ S, τ z ∈ W := by
    intro z hz
    dsimp [S] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hτx₁_W
    · rcases Finset.mem_insert.mp hz' with rfl | hzW
      · exact hτx₂_W
      · exact hW_closed z hzW
  have hS_filt : (S.val.map τ).filter (· ∈ W) = S.val.map τ := by
    rw [Multiset.filter_eq_self]
    intro w hw
    rcases Multiset.mem_map.mp hw with ⟨z, hz, rfl⟩
    exact hS_in_W z hz
  have hcard_le : S.card ≤ W.card + 1 := by
    calc S.card
        = (S.val.map τ).card := by rw [Multiset.card_map]; rfl
      _ = ((S.val.map τ).filter (· ∈ W)).card := by rw [hS_filt]
      _ ≤ (((Finset.univ : Finset (ZMod m)).val.map τ).filter (· ∈ W)).card :=
        Multiset.card_le_card (Multiset.filter_le_filter _ hS_le)
      _ ≤ (((Finset.univ : Finset (ZMod m)).val.map τ + {c₀}).filter (· ∈ W)).card :=
        Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.le_add_right _ _))
      _ = (((Finset.univ : Finset (ZMod m)).val + {1}).filter (· ∈ W)).card := by
        rw [hmult]
      _ = ((Finset.univ : Finset (ZMod m)).val.filter (· ∈ W)).card +
          (({1} : Multiset (ZMod m)).filter (· ∈ W)).card := by
        rw [Multiset.filter_add, Multiset.card_add]
      _ = W.card + 1 := by
        have h1_filt : (({1} : Multiset (ZMod m)).filter (· ∈ W)) = {1} := by
          rw [Multiset.filter_eq_self]
          intro a ha
          rw [Multiset.mem_singleton] at ha
          exact ha ▸ h1_W
        have hW_filt : (Finset.univ : Finset (ZMod m)).val.filter (· ∈ W) = W.val := by
          change ((Finset.univ : Finset (ZMod m)).filter (· ∈ W)).val = W.val
          congr 1
          ext z
          simp
        rw [hW_filt, h1_filt, Multiset.card_singleton]
        rfl
  omega

/-- If `p ≥ 5` is a nice prime such that `4 ∤ p - 1` (for `p ≥ 7`) and `(p - 1) / 2` is
squarefree, then `(p - 1) / 2` is prime. -/
theorem prime_sub_one_div_two_of_odd_prime_isNice_of_squarefree {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hnice : IsNice p)
    (hn4 : 7 ≤ p → ¬ 4 ∣ p - 1) (hsq : Squarefree ((p - 1) / 2)) :
    ((p - 1) / 2).Prime := by
  rcases eq_or_lt_of_le hp5 with rfl | hp_gt5
  · exact Nat.prime_two
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hp7 : 7 ≤ p := by omega
  have : NeZero (p - 1) := ⟨by omega⟩
  exact prime_sub_one_div_two_aux hp hp7 rfl hnice (hn4 hp7) hsq

/-- If `p ≥ 5` is a nice prime, then `(p - 1) / 2` is prime. -/
theorem prime_sub_one_div_two_of_odd_prime_isNice {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hnice : IsNice p) : ((p - 1) / 2).Prime :=
  prime_sub_one_div_two_of_odd_prime_isNice_of_squarefree hp hp5 hnice
    (fun hp7 ↦ not_four_dvd_sub_one_of_odd_prime_isNice hp hp7 hnice)
    (squarefree_sub_one_div_two_of_prime_isNice hp hp5 hnice)

/-- Every odd nice integer `n ≥ 5` is a safe prime. -/
theorem isSafePrime_of_odd_isNice {n : ℕ} (hn5 : 5 ≤ n) (hodd : Odd n) (hnice : IsNice n) :
    Nat.IsSafePrime n := by
  have hp : n.Prime := prime_of_odd_isNice hn5 hodd hnice
  have hq : ((n - 1) / 2).Prime := prime_sub_one_div_two_of_odd_prime_isNice hp hn5 hnice
  exact Nat.isSafePrime_iff_odd_and_div_two_prime.mpr ⟨hp, hodd, hq⟩

/-- An odd integer `n ≥ 5` is nice if and only if `n` is a safe prime. -/
theorem isNice_iff_isSafePrime_of_odd {n : ℕ} (hn5 : 5 ≤ n) (hodd : Odd n) :
    IsNice n ↔ Nat.IsSafePrime n :=
  ⟨fun hnice ↦ isSafePrime_of_odd_isNice hn5 hodd hnice,
   fun hsafe ↦ isNice_of_isSafePrime hsafe⟩

/-- An odd integer `n ≥ 5` is nice if and only if `(n - 1) / 2` is a Sophie Germain prime. -/
theorem isNice_iff_isSophieGermainPrime_of_odd {n : ℕ} (hn5 : 5 ≤ n) (hodd : Odd n) :
    IsNice n ↔ Nat.IsSophieGermainPrime ((n - 1) / 2) := by
  rw [isNice_iff_isSafePrime_of_odd hn5 hodd, isSafePrime_iff_odd_isSophieGermainPrime,
    and_iff_right hodd]

end Papers.arxiv_2609_20208
