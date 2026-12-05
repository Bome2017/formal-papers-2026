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

public import PaperLib.NumberTheory.Prime.SophieGermain
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2609_20208.Defs
public import Papers.arxiv_2609_20208.ResidueObstructions
public import Papers.arxiv_2609_20208.SquarefreeResidues

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum.Prime

/-!
# Characterization of Even Nice Integers

This module completes the characterization of even nice integers from Paolo Leonetti's
*A characterization of Sophie Germain primes - II* (`arXiv:2609.20208`) under standard Lean
axioms:

1. Sufficiency of `p` prime with `p - 1` squarefree for `IsNice (2 * p)`, proved for `p ≥ 5` by
   lifting the residue multipliers `ρ₁, ρ₂ : ZMod (p - 1) → ZMod (p - 1)` from
   `SquarefreeResidues` into `{3, ..., 2 * p}` and combining them with the Chinese remainder
   decomposition modulo `2 * p` and a primitive root modulo `p`.
2. Both the main-text characterization for even `n ≥ 6` and the abstract characterization for
   even `n ≥ 4`: `IsNice n ↔ (n / 2).Prime ∧ Squarefree (n / 2 - 1)`.
3. Both directions of the partial characterization of `MR3786640` (Theorem 1.2), and the
   `n = 62` counterexample (`MR4932410`, Theorem 5.5) refuting Conjecture 1.3 of `MR3786640`.

## Main declarations

* `Papers.arxiv_2609_20208.isNice_two_mul_of_prime_squarefree`
* `Papers.arxiv_2609_20208.exists_prime_squarefree_of_even_isNice`
* `Papers.arxiv_2609_20208.isNice_two_mul_of_isSafePrime_seven_le`
* `Papers.arxiv_2609_20208.even_isNice_partial_theorem`
* `Papers.arxiv_2609_20208.isNice_iff_prime_and_squarefree_of_even_four_le`
* `Papers.arxiv_2609_20208.isNice_iff_prime_and_squarefree_of_even_six_le`
* `Papers.arxiv_2609_20208.isNice_sixtyTwo`
* `Papers.arxiv_2609_20208.not_isSafePrime_sixtyTwo`
* `Papers.arxiv_2609_20208.not_isSafePrime_thirtyOne`
* `Papers.arxiv_2609_20208.counterexample_sixtyTwo`
* `Papers.arxiv_2609_20208.not_conjecture_safePrime_characterization`
* `Papers.arxiv_2609_20208.not_conjecture_safePrime_characterization_natDiv`

## Source correspondence

* Abstract characterization for even `n ≥ 4`: `main.tex`
  (Abstract, lines 112--113, `arXiv:2609.20208`).
* Partial theorem (, citing Theorem 1.2 of `MR3786640`) and `n = 62`
  counterexample to Conjecture 1.3 of `MR3786640` (citing Theorem 5.5 of `MR4932410`):
  `main.tex` (Section 1, lines 132--137, `arXiv:2609.20208`).
* Main even characterization:
  `main.tex` (Section 1, lines 140--142; Section 2,
  lines 320--380, `arXiv:2609.20208`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20208

open PaperLib

/-! ### Auxiliary bijections and fiber matching -/

private def zmodToIcc (n : ℕ) [NeZero n] : ZMod n ≃ {k : ℕ // k ∈ Finset.Icc 1 n} where
  toFun y := ⟨if y.val = 0 then n else y.val, by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hy : y.val < n := y.val_lt
    split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun k := (k.1 : ZMod n)
  left_inv y := by
    dsimp only
    split_ifs with hy
    · calc
        (n : ZMod n) = 0 := ZMod.natCast_self n
        _ = (y.val : ZMod n) := by rw [hy, Nat.cast_zero]
        _ = y := ZMod.natCast_zmod_val y
    · exact ZMod.natCast_zmod_val y
  right_inv k := by
    ext
    have hk := Finset.mem_Icc.mp k.2
    have hval : (k.1 : ZMod n).val = k.1 % n := ZMod.val_natCast n k.1
    dsimp only
    rw [hval]
    by_cases hkn : k.1 = n
    · rw [hkn, Nat.mod_self]
      simp
    · have hlt : k.1 < n := lt_of_le_of_ne hk.2 hkn
      rw [Nat.mod_eq_of_lt hlt]
      simp [show k.1 ≠ 0 by omega]

private lemma zmodToIcc_cast {n : ℕ} [NeZero n] (y : ZMod n) :
    ((zmodToIcc n y).1 : ZMod n) = y :=
  (zmodToIcc n).left_inv y

private def valOfPair (s : ℕ) (q : Fin 2 × ZMod s) : ℕ :=
  (if 3 ≤ q.2.val then q.2.val else q.2.val + s) + q.1.1 * s

private lemma valOfPair_bounds {s : ℕ} (hs4 : 4 ≤ s) (q : Fin 2 × ZMod s) :
    3 ≤ valOfPair s q ∧ valOfPair s q ≤ 2 * s + 2 := by
  have : NeZero s := ⟨by omega⟩
  rcases q with ⟨i, y⟩
  have hy : y.val < s := ZMod.val_lt y
  dsimp only [valOfPair]
  fin_cases i <;> dsimp only <;> split_ifs <;> omega

private lemma valOfPair_cast_zmod {s : ℕ} [NeZero s] (q : Fin 2 × ZMod s) :
    (valOfPair s q : ZMod s) = q.2 := by
  rcases q with ⟨i, y⟩
  dsimp only [valOfPair]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  split_ifs
  · exact ZMod.natCast_zmod_val y
  · rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

private lemma valOfPair_injective {s : ℕ} (hs4 : 4 ≤ s) : Function.Injective (valOfPair s) := by
  have : NeZero s := ⟨by omega⟩
  rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ h
  have hy : y₁ = y₂ := by
    calc
      y₁ = (valOfPair s (i₁, y₁) : ZMod s) := (valOfPair_cast_zmod (i₁, y₁)).symm
      _ = (valOfPair s (i₂, y₂) : ZMod s) := by rw [h]
      _ = y₂ := valOfPair_cast_zmod (i₂, y₂)
  subst hy
  dsimp only [valOfPair] at h
  have hi : i₁.1 * s = i₂.1 * s := by omega
  have hi1 : i₁.1 = i₂.1 := Nat.mul_right_cancel (by omega : 0 < s) hi
  exact Prod.ext (Fin.ext hi1) rfl

private noncomputable def iccOfPairEquiv {p s : ℕ} (hp5 : 5 ≤ p) (hs : s = p - 1) :
    Fin 2 ⊕ (Fin 2 × ZMod s) ≃ {k : ℕ // k ∈ Finset.Icc 1 (2 * p)} :=
  have hs4 : 4 ≤ s := by omega
  have : NeZero s := ⟨by omega⟩
  let f : Fin 2 ⊕ (Fin 2 × ZMod s) → {k : ℕ // k ∈ Finset.Icc 1 (2 * p)} := fun u ↦
    match u with
    | Sum.inl i =>
      ⟨if i = 0 then 1 else 2, by
        split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    | Sum.inr q =>
      ⟨valOfPair s q, by
        have hbq := valOfPair_bounds hs4 q
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hu
    have hv := congrArg Subtype.val hu
    rcases u₁ with i₁ | q₁ <;> rcases u₂ with i₂ | q₂
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [f] at hv ⊢
    · have hbq := (valOfPair_bounds hs4 q₂).1
      fin_cases i₁ <;> simp [f] at hv <;> omega
    · have hbq := (valOfPair_bounds hs4 q₁).1
      fin_cases i₂ <;> simp [f] at hv <;> omega
    · exact congrArg Sum.inr (valOfPair_injective hs4 hv)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_coe,
        Nat.card_Icc]
      omega⟩
  Equiv.ofBijective f hf_bij

private lemma card_fiber_eq_multiset_count {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (y : β) :
    Fintype.card {x : α // g x = y} = (Finset.univ.val.map g).count y := by
  rw [Fintype.card_subtype, Finset.card_def, Finset.filter_val,
    Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  congr 1
  exact Multiset.filter_congr fun x _ ↦ eq_comm

private lemma exists_fiber_perm_of_two_copies {s : ℕ} [NeZero s] (ρ₁ ρ₂ : ZMod s → ZMod s)
    (hcount : ∀ y : ZMod s,
      (Finset.univ.val.map ρ₁ + Finset.univ.val.map ρ₂).count y = 2) :
    ∃ π : Equiv.Perm (Fin 2 × ZMod s),
      (∀ x : ZMod s, (π (0, x)).2 = ρ₁ x) ∧
      (∀ x : ZMod s, (π (1, x)).2 = ρ₂ x) := by
  let F : Fin 2 × ZMod s → ZMod s := fun p ↦ if p.1 = 0 then ρ₁ p.2 else ρ₂ p.2
  let G : Fin 2 × ZMod s → ZMod s := fun p ↦ p.2
  let eF (y : ZMod s) :
      {x : ZMod s // ρ₁ x = y} ⊕ {x : ZMod s // ρ₂ x = y} ≃
        {a : Fin 2 × ZMod s // F a = y} :=
    { toFun := fun u ↦
        match u with
        | Sum.inl ⟨x, hx⟩ => ⟨(0, x), by simpa [F] using hx⟩
        | Sum.inr ⟨x, hx⟩ => ⟨(1, x), by simpa [F] using hx⟩
      invFun := fun a ↦
        if h : a.1.1 = 0 then Sum.inl ⟨a.1.2, by have ha := a.2; simpa [F, h] using ha⟩
        else Sum.inr ⟨a.1.2, by have ha := a.2; simpa [F, h] using ha⟩
      left_inv := fun u ↦ by
        rcases u with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp
      right_inv := fun a ↦ by
        by_cases h : a.1.1 = 0
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext (Prod.ext h.symm rfl)
        · simp only [h, ↓reduceDIte]
          have h1 : a.1.1 = 1 := Fin.ext (by
            have hlt := a.1.1.2
            have hne : a.1.1.1 ≠ 0 := fun hz ↦ h (Fin.ext hz)
            omega)
          exact Subtype.ext (Prod.ext h1.symm rfl) }
  let eG (y : ZMod s) : Fin 2 ≃ {b : Fin 2 × ZMod s // G b = y} :=
    { toFun := fun i ↦ ⟨(i, y), rfl⟩
      invFun := fun b ↦ b.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun b ↦ Subtype.ext (Prod.ext rfl b.2.symm) }
  have hcard_eq : ∀ y : ZMod s,
      Fintype.card {a : Fin 2 × ZMod s // F a = y} =
        Fintype.card {b : Fin 2 × ZMod s // G b = y} := by
    intro y
    rw [← Fintype.card_congr (eF y), Fintype.card_sum,
      card_fiber_eq_multiset_count ρ₁ y, card_fiber_eq_multiset_count ρ₂ y,
      ← Multiset.count_add, hcount y, ← Fintype.card_congr (eG y), Fintype.card_fin]
  let eFiber (y : ZMod s) :
      {a : Fin 2 × ZMod s // F a = y} ≃ {b : Fin 2 × ZMod s // G b = y} :=
    Fintype.equivOfCardEq (hcard_eq y)
  let π : Equiv.Perm (Fin 2 × ZMod s) :=
    (Equiv.sigmaFiberEquiv F).symm.trans
      ((Equiv.sigmaCongrRight eFiber).trans (Equiv.sigmaFiberEquiv G))
  have hGπ : ∀ a : Fin 2 × ZMod s, G (π a) = F a := by
    intro a
    change G ((Equiv.sigmaFiberEquiv G)
      (⟨F a, eFiber (F a) ⟨a, rfl⟩⟩ : Σ y, {b : Fin 2 × ZMod s // G b = y})) = F a
    exact (eFiber (F a) ⟨a, rfl⟩).2
  refine ⟨π, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa [F, G] using hGπ (0, x)
  · simpa [F, G] using hGπ (1, x)

/-! ### Sufficiency of prime `p` with `p - 1` squarefree -/

private lemma isNice_two_mul_of_prime_squarefree_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hsq : Squarefree (p - 1)) : IsNice (2 * p) := by
  let s : ℕ := p - 1
  have hs4 : 4 ≤ s := by omega
  have : NeZero s := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (2 * p) := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ξ, hξ⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
  have hord : orderOf ξ = s := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units] at hξ
  let ePowFun : ZMod s → (ZMod p)ˣ := fun x ↦ ξ ^ x.val
  have hePow_inj : Function.Injective ePowFun := by
    intro x₁ x₂ h
    dsimp [ePowFun] at h
    rw [pow_inj_mod, hord, Nat.mod_eq_of_lt (ZMod.val_lt x₁),
      Nat.mod_eq_of_lt (ZMod.val_lt x₂)] at h
    exact ZMod.val_injective s h
  have hePow_bij : Function.Bijective ePowFun :=
    (Fintype.bijective_iff_injective_and_card ePowFun).mpr
      ⟨hePow_inj, by rw [ZMod.card, ZMod.card_units]⟩
  let ePow : ZMod s ≃ (ZMod p)ˣ := Equiv.ofBijective ePowFun hePow_bij
  have hePow_pow : ∀ (x r : ZMod s) (e : ℕ), (e : ZMod s) = r →
      ((ePow x : (ZMod p)ˣ) : ZMod p) ^ e = ((ePow (x * r) : (ZMod p)ˣ) : ZMod p) := by
    intro x r e her
    rw [← Units.val_pow_eq_pow_val]
    congr 1
    change ePowFun x ^ e = ePowFun (x * r)
    dsimp only [ePowFun]
    rw [← pow_mul, pow_eq_pow_iff_modEq, hord, ← ZMod.natCast_eq_natCast_iff,
      Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, her]
  obtain ⟨ρ₁, ρ₂, hcount, hbij₁, hbij₂⟩ := exists_maps_squarefree_zmod_count (s := s) hsq
  obtain ⟨π, hπ₀, hπ₁⟩ := exists_fiber_perm_of_two_copies ρ₁ ρ₂ hcount
  let finToZMod2 : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  have hfinToZMod2_inj : Function.Injective finToZMod2 := by
    intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [finToZMod2]
  let domToPair : Fin 2 ⊕ (Fin 2 × ZMod s) → ZMod 2 × ZMod p
    | Sum.inl i => (finToZMod2 i, 0)
    | Sum.inr (i, x) => (finToZMod2 i, ((ePow x : (ZMod p)ˣ) : ZMod p))
  have hdomToPair_inj : Function.Injective domToPair := by
    intro u₁ u₂ h
    rcases u₁ with i₁ | ⟨i₁, x₁⟩ <;> rcases u₂ with i₂ | ⟨i₂, x₂⟩
    · simp only [domToPair, Prod.mk.injEq] at h
      exact congrArg Sum.inl (hfinToZMod2_inj h.1)
    · simp only [domToPair, Prod.mk.injEq] at h
      exact absurd h.2.symm (Units.ne_zero _)
    · simp only [domToPair, Prod.mk.injEq] at h
      exact absurd h.2 (Units.ne_zero _)
    · simp only [domToPair, Prod.mk.injEq] at h
      exact congrArg Sum.inr
        (Prod.ext (hfinToZMod2_inj h.1) (ePow.injective (Units.ext h.2)))
  have hdomToPair_bij : Function.Bijective domToPair :=
    (Fintype.bijective_iff_injective_and_card domToPair).mpr ⟨hdomToPair_inj, by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        ZMod.card, ZMod.card, ZMod.card]
      omega⟩
  let domToPairEquiv : Fin 2 ⊕ (Fin 2 × ZMod s) ≃ ZMod 2 × ZMod p :=
    Equiv.ofBijective domToPair hdomToPair_bij
  have h2p_cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  let crt : ZMod (2 * p) ≃+* ZMod 2 × ZMod p := ZMod.chineseRemainder h2p_cop
  let domEquiv : Fin 2 ⊕ (Fin 2 × ZMod s) ≃ {k : ℕ // k ∈ Finset.Icc 1 (2 * p)} :=
    (domToPairEquiv.trans crt.symm.toEquiv).trans (zmodToIcc (2 * p))
  let codEquiv : Fin 2 ⊕ (Fin 2 × ZMod s) ≃ {k : ℕ // k ∈ Finset.Icc 1 (2 * p)} :=
    iccOfPairEquiv hp5 rfl
  let τ₀ : Equiv.Perm (Fin 2 ⊕ (Fin 2 × ZMod s)) := Equiv.sumCongr (Equiv.refl (Fin 2)) π
  let σ : Equiv.Perm {k : ℕ // k ∈ Finset.Icc 1 (2 * p)} :=
    domEquiv.symm.trans (τ₀.trans codEquiv)
  let mulPerm : Fin 2 ⊕ (Fin 2 × ZMod s) → Fin 2 ⊕ (Fin 2 × ZMod s)
    | Sum.inl i => Sum.inl i
    | Sum.inr (i, x) => Sum.inr (i, if i = 0 then x * ρ₁ x else x * ρ₂ x)
  have hmulPerm_inj : Function.Injective mulPerm := by
    intro u₁ u₂ h
    rcases u₁ with i₁ | ⟨i₁, x₁⟩ <;> rcases u₂ with i₂ | ⟨i₂, x₂⟩
    · simpa [mulPerm] using h
    · simp [mulPerm] at h
    · simp [mulPerm] at h
    · simp only [mulPerm, Sum.inr.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hx⟩
      fin_cases i₁
      · exact congrArg (fun z ↦ Sum.inr ((0 : Fin 2), z)) (hbij₁.injective (by simpa using hx))
      · exact congrArg (fun z ↦ Sum.inr ((1 : Fin 2), z)) (hbij₂.injective (by simpa using hx))
  have hmulPerm_bij : Function.Bijective mulPerm :=
    (Fintype.bijective_iff_injective_and_card mulPerm).mpr ⟨hmulPerm_inj, rfl⟩
  have hpow_eq : ∀ u : Fin 2 ⊕ (Fin 2 × ZMod s),
      (((domEquiv u).1 ^ (codEquiv (τ₀ u)).1 : ℕ) : ZMod (2 * p)) =
        crt.symm (domToPairEquiv (mulPerm u)) := by
    intro u
    apply crt.injective
    rw [crt.apply_symm_apply, Nat.cast_pow]
    have hbase : ((domEquiv u).1 : ZMod (2 * p)) = crt.symm (domToPairEquiv u) :=
      zmodToIcc_cast (crt.symm (domToPairEquiv u))
    rw [hbase, map_pow, crt.apply_symm_apply]
    rcases u with i | ⟨i, x⟩
    · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · have h1 : (codEquiv (τ₀ (Sum.inl 0))).1 = 1 := by
          simp [codEquiv, τ₀, iccOfPairEquiv]
        rw [h1, pow_one]
      · have h2 : (codEquiv (τ₀ (Sum.inl 1))).1 = 2 := by
          simp [codEquiv, τ₀, iccOfPairEquiv]
        rw [h2]
        change (domToPairEquiv (Sum.inl 1)) ^ 2 = domToPairEquiv (Sum.inl 1)
        ext <;> simp [domToPairEquiv, domToPair, finToZMod2]
    · have hk_val : (codEquiv (τ₀ (Sum.inr (i, x)))).1 = valOfPair s (π (i, x)) := by
        simp [codEquiv, τ₀, iccOfPairEquiv]
      have hk_ge3 : 3 ≤ (codEquiv (τ₀ (Sum.inr (i, x)))).1 := by
        rw [hk_val]
        exact (valOfPair_bounds hs4 (π (i, x))).1
      have hk_ne0 : (codEquiv (τ₀ (Sum.inr (i, x)))).1 ≠ 0 := by omega
      have hk_mod : ((codEquiv (τ₀ (Sum.inr (i, x)))).1 : ZMod s) = (π (i, x)).2 := by
        rw [hk_val]
        exact valOfPair_cast_zmod (π (i, x))
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · have hπ₀' : ((codEquiv (τ₀ (Sum.inr (0, x)))).1 : ZMod s) = ρ₁ x := by
          rw [hk_mod]
          exact hπ₀ x
        ext
        · change (1 : ZMod 2) ^ (codEquiv (τ₀ (Sum.inr (0, x)))).1 = 1
          exact one_pow _
        · change ((ePow x : (ZMod p)ˣ) : ZMod p) ^ (codEquiv (τ₀ (Sum.inr (0, x)))).1 =
            ((ePow (x * ρ₁ x) : (ZMod p)ˣ) : ZMod p)
          exact hePow_pow x (ρ₁ x) _ hπ₀'
      · have hπ₁' : ((codEquiv (τ₀ (Sum.inr (1, x)))).1 : ZMod s) = ρ₂ x := by
          rw [hk_mod]
          exact hπ₁ x
        ext
        · change (0 : ZMod 2) ^ (codEquiv (τ₀ (Sum.inr (1, x)))).1 = 0
          exact zero_pow hk_ne0
        · change ((ePow x : (ZMod p)ˣ) : ZMod p) ^ (codEquiv (τ₀ (Sum.inr (1, x)))).1 =
            ((ePow (x * ρ₂ x) : (ZMod p)ˣ) : ZMod p)
          exact hePow_pow x (ρ₂ x) _ hπ₁'
  refine isNice_iff_Icc_perm.mpr ⟨by omega, σ, ?_⟩
  have hcomp :
      (fun k : {k : ℕ // k ∈ Finset.Icc 1 (2 * p)} ↦ ((k.1 ^ (σ k).1 : ℕ) : ZMod (2 * p))) =
        crt.symm.toEquiv ∘ domToPairEquiv ∘ mulPerm ∘ domEquiv.symm := by
    ext k
    simp only [Function.comp_apply]
    have hk_eq : k = domEquiv (domEquiv.symm k) := (domEquiv.apply_symm_apply k).symm
    conv_lhs =>
      arg 1; arg 1; rw [hk_eq]
    simpa [σ, Equiv.trans_apply] using hpow_eq (domEquiv.symm k)
  rw [hcomp]
  exact crt.symm.toEquiv.bijective.comp
    (domToPairEquiv.bijective.comp (hmulPerm_bij.comp domEquiv.symm.bijective))

/-- If `p` is prime and `p - 1` is squarefree, then `2 * p` is nice. -/
theorem isNice_two_mul_of_prime_squarefree {p : ℕ} (hp : p.Prime) (hsq : Squarefree (p - 1)) :
    IsNice (2 * p) := by
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · exact isNice_four
  · by_cases hp3 : p = 3
    · subst hp3
      exact isNice_six
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        omega
      exact isNice_two_mul_of_prime_squarefree_five_le hp hp5 hsq

/-! ### Even characterization theorems (`thm:evenold`, `thm:mainneweven`, and abstract) -/

/-- Necessity direction of the partial even characterization: if an even integer `n ≥ 4` is nice,
then `n = 2 * p` for some prime `p` such that `p - 1` is squarefree. -/
theorem exists_prime_squarefree_of_even_isNice {n : ℕ} (hn4 : 4 ≤ n) (heven : Even n)
    (hnice : IsNice n) : ∃ p : ℕ, p.Prime ∧ n = 2 * p ∧ Squarefree (p - 1) := by
  by_cases hn4_eq : n = 4
  · subst hn4_eq
    exact ⟨2, Nat.prime_two, rfl, squarefree_one⟩
  · have hn6 : 6 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      omega
    obtain ⟨p, hp, hnp⟩ := exists_prime_eq_two_mul_of_even_isNice hn6 heven hnice
    refine ⟨p, hp, hnp, ?_⟩
    by_cases hp5 : 5 ≤ p
    · exact squarefree_sub_one_of_two_mul_prime_isNice hp hp5 (hnp ▸ hnice)
    · have hp3 : p = 3 := by
        rcases hp.eq_two_or_odd with rfl | hodd <;> omega
      rw [hp3]
      exact Nat.prime_two.squarefree

/-- Sufficiency direction of the partial even characterization: if `n = 2 * p` for a safe prime
`p ≥ 7`, then `n` is nice. -/
theorem isNice_two_mul_of_isSafePrime_seven_le {n p : ℕ} (hp7 : 7 ≤ p)
    (hp : Nat.IsSafePrime p) (hn : n = 2 * p) : IsNice n := by
  rw [Nat.isSafePrime_def] at hp
  rcases hp with ⟨hp_prime, q, hq_prime, rfl⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_prime).mpr (by omega)
  have hsq : Squarefree (2 * q + 1 - 1) := by
    rw [show 2 * q + 1 - 1 = 2 * q by omega]
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, Nat.prime_two.squarefree, hq_prime.squarefree⟩
  subst hn
  exact isNice_two_mul_of_prime_squarefree hp_prime hsq

/-- Partial characterization of even nice integers: an even nice integer `n ≥ 4` has the form
`2 * p` with `p` prime and `p - 1` squarefree, and conversely `2 * p` is nice for every safe prime
`p ≥ 7`. -/
theorem even_isNice_partial_theorem :
    (∀ n : ℕ, 4 ≤ n → Even n → IsNice n →
      ∃ p : ℕ, p.Prime ∧ n = 2 * p ∧ Squarefree (p - 1)) ∧
    (∀ n p : ℕ, 7 ≤ p → Nat.IsSafePrime p → n = 2 * p → IsNice n) :=
  ⟨fun _ hn4 heven hnice ↦ exists_prime_squarefree_of_even_isNice hn4 heven hnice,
   fun _ _ hp7 hp hn ↦ isNice_two_mul_of_isSafePrime_seven_le hp7 hp hn⟩

/-- Characterization of even nice integers `n ≥ 4`: `n` is nice if and only if `n / 2` is prime
and `n / 2 - 1` is squarefree. -/
theorem isNice_iff_prime_and_squarefree_of_even_four_le {n : ℕ} (hn4 : 4 ≤ n) (heven : Even n) :
    IsNice n ↔ (n / 2).Prime ∧ Squarefree (n / 2 - 1) := by
  constructor
  · intro hnice
    obtain ⟨p, hp, rfl, hsq⟩ := exists_prime_squarefree_of_even_isNice hn4 heven hnice
    have hdiv : 2 * p / 2 = p := by omega
    rw [hdiv]
    exact ⟨hp, hsq⟩
  · rintro ⟨hp, hsq⟩
    rcases heven with ⟨k, rfl⟩
    have hk : (k + k) / 2 = k := by omega
    rw [hk] at hp hsq
    simpa [two_mul] using isNice_two_mul_of_prime_squarefree hp hsq

/-- Characterization of even nice integers `n ≥ 6`: `n` is nice if and only if `n / 2` is prime
and `n / 2 - 1` is squarefree. -/
theorem isNice_iff_prime_and_squarefree_of_even_six_le {n : ℕ} (hn6 : 6 ≤ n) (heven : Even n) :
    IsNice n ↔ (n / 2).Prime ∧ Squarefree (n / 2 - 1) :=
  isNice_iff_prime_and_squarefree_of_even_four_le (by omega) heven

/-! ### Counterexample `n = 62` to the safe-prime characterization conjecture -/

/-- `62 = 2 * 31` is nice, since `31` is prime and `30 = 2 * 3 * 5` is squarefree. -/
theorem isNice_sixtyTwo : IsNice 62 := by
  have hp31 : Nat.Prime 31 := by norm_num
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := by norm_num
  have hsq15 : Squarefree (3 * 5) :=
    Nat.squarefree_mul_iff.mpr ⟨by decide, hp3.squarefree, hp5.squarefree⟩
  have hsq30 : Squarefree (31 - 1) := by
    rw [show (31 - 1 : ℕ) = 2 * (3 * 5) by norm_num]
    exact Nat.squarefree_mul_iff.mpr ⟨by decide, hp2.squarefree, hsq15⟩
  exact isNice_two_mul_of_prime_squarefree hp31 hsq30

/-- `62` is not a safe prime. -/
theorem not_isSafePrime_sixtyTwo : ¬ Nat.IsSafePrime 62 := by
  intro h
  exact absurd (isSafePrime_odd h) (by decide)

/-- `31` is not a safe prime (as `(31 - 1) / 2 = 15` is composite). -/
theorem not_isSafePrime_thirtyOne : ¬ Nat.IsSafePrime 31 := by
  rw [Nat.isSafePrime_iff_odd_and_div_two_prime]
  norm_num

/-- `n = 62` is nice while neither `62` nor `62 / 2 = 31` is a safe prime. -/
theorem counterexample_sixtyTwo :
    IsNice 62 ∧ ¬ Nat.IsSafePrime 62 ∧ ¬ Nat.IsSafePrime (62 / 2) :=
  ⟨isNice_sixtyTwo, not_isSafePrime_sixtyTwo, not_isSafePrime_thirtyOne⟩

/-- Refutation of the conjectured safe-prime characterization (`n ≥ 11` is nice iff `n` or
`n / 2` is a safe prime, with `2 ∣ n`), witnessed by `n = 62`. -/
theorem not_conjecture_safePrime_characterization :
    ¬ (∀ n : ℕ, 11 ≤ n →
      (IsNice n ↔ Nat.IsSafePrime n ∨ (2 ∣ n ∧ Nat.IsSafePrime (n / 2)))) := by
  intro h
  have h62 := (h 62 (by decide)).mp isNice_sixtyTwo
  rcases h62 with hs | ⟨_, hs2⟩
  · exact not_isSafePrime_sixtyTwo hs
  · exact not_isSafePrime_thirtyOne hs2

/-- Refutation of the conjectured safe-prime characterization in `ℕ`-division form, witnessed by
`n = 62`. -/
theorem not_conjecture_safePrime_characterization_natDiv :
    ¬ (∀ n : ℕ, 11 ≤ n →
      (IsNice n ↔ Nat.IsSafePrime n ∨ Nat.IsSafePrime (n / 2))) := by
  intro h
  have h62 := (h 62 (by decide)).mp isNice_sixtyTwo
  rcases h62 with hs | hs2
  · exact not_isSafePrime_sixtyTwo hs
  · exact not_isSafePrime_thirtyOne hs2

end Papers.arxiv_2609_20208
