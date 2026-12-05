module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Zi Li Lim, Akshat Mudgal,
   "Generalised Fermat equations in dense variables over finite fields and rings",
   arXiv:2601.00135, https://arxiv.org/abs/2601.00135. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00135.Defs
public import Papers.arxiv_2601_00135.SemchankauWrapping
public import Papers.arxiv_2601_00135.CyclicRingEquidist

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense Generalised Fermat and Waring Equations over Finite Cyclic Rings

This module formalizes Section 5.2 of Chow–Lim–Mudgal (`arXiv:2601.00135`), proving optimal
density thresholds for generalised Fermat equations and Waring-type equations over finite cyclic
rings `ZMod N` where `N = ∏ u, p u ^ m u` is rough with bounded prime-factor count and exponents.

## Main declarations

- `Papers.arxiv_2601_00135.thm1_4_dense_fermat_cyclic_ring`: dense generalised Fermat theorem
  over finite cyclic rings `ZMod N` with rough composite moduli `N = ∏ u, p u ^ m u`.
- `Papers.arxiv_2601_00135.cor1_5_dense_waring_cyclic_ring`: dense Waring corollary over
  `ZMod N` at the sharp density threshold `1 / s + κ`.

## Source correspondence

Corresponds to `DenseFermat.tex` (`arXiv:2601.00135`):
- Theorem 1.4 (`\label{thm2}`, Section 1 and Section 5.2): `thm1_4_dense_fermat_cyclic_ring`.
- Corollary 1.5 (`\label{warcor}`, Section 1): `cor1_5_dense_waring_cyclic_ring`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2601_00135

/-! ### 1. Counting Non-Units, Power Fibers, and Proper Subgroups in `ZMod N` -/

private lemma card_filter_dvd_val_zmod_le {N d : ℕ} [NeZero N] (hd : d ∣ N) :
    #(Finset.univ.filter fun x : ZMod N ↦ d ∣ x.val) ≤ N / d := by
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd
  have hle : #(Finset.univ.filter fun x : ZMod N ↦ d ∣ x.val) ≤
      #(Finset.univ : Finset (Fin (N / d))) := by
    refine Finset.card_le_card_of_injOn
      (fun x : ZMod N ↦ ⟨x.val / d, by
        have hlt : x.val < d * (N / d) := by rw [hmul]; exact x.val_lt
        exact Nat.div_lt_of_lt_mul hlt⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro x hx y hy heq
    have hdx : d ∣ x.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hdy : d ∣ y.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hdiv : x.val / d = y.val / d := congrArg Fin.val heq
    have hval : x.val = y.val := by
      rw [← Nat.mul_div_cancel' hdx, ← Nat.mul_div_cancel' hdy, hdiv]
    exact ZMod.val_injective N hval
  simpa using hle

private lemma prime_eq_of_dvd_prod_pow {t : ℕ} (p m : Fin t → ℕ) (hp : ∀ u, (p u).Prime)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ ∏ u : Fin t, p u ^ m u) :
    ∃ u : Fin t, q = p u := by
  have haux : ∀ S : Finset (Fin t), q ∣ ∏ u ∈ S, p u ^ m u → ∃ u ∈ S, q ∣ p u ^ m u := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro h
      rw [Finset.prod_empty] at h
      exact absurd (Nat.dvd_one.mp h) hq.ne_one
    | @insert a S ha ih =>
      intro h
      rw [Finset.prod_insert ha] at h
      rcases hq.dvd_mul.mp h with hqa | hqS
      · exact ⟨a, Finset.mem_insert_self a S, hqa⟩
      · obtain ⟨u, huS, hqu⟩ := ih hqS
        exact ⟨u, Finset.mem_insert_of_mem huS, hqu⟩
  obtain ⟨u, _, hu⟩ := haux Finset.univ hdvd
  have hqp : q ∣ p u := hq.dvd_of_dvd_pow hu
  exact ⟨u, (((hp u).dvd_iff_eq hq.ne_one).mp hqp).symm⟩

private lemma card_filter_not_isUnit_zmod_le {t : ℕ} (p m : Fin t → ℕ)
    (hp : ∀ u, (p u).Prime) (hm : ∀ u, 1 ≤ m u)
    {N : ℕ} [NeZero N] (hN : N = ∏ u : Fin t, p u ^ m u) :
    #(Finset.univ.filter fun x : ZMod N ↦ ¬ IsUnit x) ≤ ∑ u : Fin t, N / p u := by
  have hsub : (Finset.univ.filter fun x : ZMod N ↦ ¬ IsUnit x) ⊆
      Finset.univ.biUnion fun u : Fin t ↦ Finset.univ.filter fun x : ZMod N ↦ p u ∣ x.val := by
    intro x hx
    have hnu : ¬ IsUnit x := (Finset.mem_filter.mp hx).2
    have hncop : ¬ Nat.Coprime x.val N := by
      intro hcop
      have hu : IsUnit (x.val : ZMod N) := (ZMod.isUnit_iff_coprime x.val N).mpr hcop
      rw [ZMod.natCast_zmod_val] at hu
      exact hnu hu
    have hgcd_ne : Nat.gcd x.val N ≠ 1 := hncop
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hgcd_ne
    have hqx : q ∣ x.val := hqdvd.trans (Nat.gcd_dvd_left _ _)
    have hqN : q ∣ ∏ u : Fin t, p u ^ m u := hN ▸ (hqdvd.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨u, rfl⟩ := prime_eq_of_dvd_prod_pow p m hp hq hqN
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hqx⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hpu_dvd : p u ∣ N := by
    rw [hN]
    exact (dvd_pow_self (p u) (by have := hm u; omega)).trans
      (Finset.dvd_prod_of_mem (fun v : Fin t ↦ p v ^ m v) (Finset.mem_univ u))
  exact card_filter_dvd_val_zmod_le hpu_dvd

private lemma card_filter_pow_eq_le_of_isCyclic {H : Type*} [CommGroup H] [Fintype H]
    [DecidableEq H] [IsCyclic H] {k : ℕ} (hk : 1 ≤ k) (y : H) :
    #(Finset.univ.filter fun x : H ↦ x ^ k = y) ≤ k := by
  classical
  set S : Finset H := Finset.univ.filter fun x : H ↦ x ^ k = y
  rcases S.eq_empty_or_nonempty with hSe | ⟨x₀, hx₀⟩
  · simp [hSe]
  · have hx₀k : x₀ ^ k = y := (Finset.mem_filter.mp hx₀).2
    let S₁ : Finset H := Finset.univ.filter fun z : H ↦ z ^ k = 1
    have hS_le : #S ≤ #S₁ := by
      refine Finset.card_le_card_of_injOn (fun x ↦ x * x₀⁻¹) ?_ ?_
      · intro x hx
        have hxk : x ^ k = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [mul_pow, inv_pow, hxk, hx₀k, mul_inv_cancel]
      · intro x₁ _ x₂ _ heq
        exact mul_right_cancel heq
    let n : ℕ := Nat.card H
    have hn_pos : 0 < n := Nat.card_pos
    have : NeZero n := ⟨hn_pos.ne'⟩
    let e : Multiplicative (ZMod n) ≃* H := zmodCyclicMulEquiv ‹IsCyclic H›
    let g : ℕ := Nat.gcd k n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hk
    have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k n
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right k n
    let n' : ℕ := n / g
    let k' : ℕ := k / g
    have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn_pos hg_dvd_n) hg_pos
    have hn'_dvd : n' ∣ n := Nat.div_dvd_of_dvd hg_dvd_n
    have hcop : Nat.Coprime k' n' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hS₁_le : #S₁ ≤ #(Finset.univ.filter fun a : ZMod n ↦ n' ∣ a.val) := by
      refine Finset.card_le_card_of_injOn (fun z : H ↦ Multiplicative.toAdd (e.symm z)) ?_ ?_
      · intro z hz
        have hzk : z ^ k = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
        let a : ZMod n := Multiplicative.toAdd (e.symm z)
        have hak : (k : ℕ) • a = 0 := by
          have h1 : (e.symm z) ^ k = 1 := by rw [← map_pow, hzk, map_one]
          have h2 : Multiplicative.ofAdd ((k : ℕ) • a) = Multiplicative.ofAdd (0 : ZMod n) := by
            rw [ofAdd_nsmul, ofAdd_toAdd, h1, ofAdd_zero]
          exact Multiplicative.ofAdd.injective h2
        have hkn_dvd : n ∣ k * a.val := by
          have hcast : ((k * a.val : ℕ) : ZMod n) = 0 := by
            simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hak
          exact (ZMod.natCast_eq_zero_iff (k * a.val) n).mp hcast
        have hn'_dvd_ka : n' ∣ k' * a.val := by
          have h1 : g * n' ∣ g * (k' * a.val) := by
            rw [Nat.mul_div_cancel' hg_dvd_n, ← mul_assoc, Nat.mul_div_cancel' hg_dvd_k]
            exact hkn_dvd
          exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
        have hn'_dvd_a : n' ∣ a.val := hcop.symm.dvd_of_dvd_mul_left hn'_dvd_ka
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hn'_dvd_a⟩)
      · intro z₁ _ z₂ _ heq
        exact e.symm.injective (Multiplicative.toAdd.injective heq)
    have hdiv_eq : n / n' = g := by
      have hmul : n' * g = n := Nat.div_mul_cancel hg_dvd_n
      calc n / n' = (n' * g) / n' := by rw [hmul]
        _ = g := Nat.mul_div_cancel_left g hn'_pos
    calc #S ≤ #S₁ := hS_le
      _ ≤ #(Finset.univ.filter fun a : ZMod n ↦ n' ∣ a.val) := hS₁_le
      _ ≤ n / n' := card_filter_dvd_val_zmod_le hn'_dvd
      _ = g := hdiv_eq
      _ ≤ k := Nat.le_of_dvd hk hg_dvd_k

private lemma card_filter_units_pow_eq_le : ∀ {t : ℕ} (p m : Fin t → ℕ),
    (∀ u, (p u).Prime) → Function.Injective p → (∀ u, p u ≠ 2) →
    ∀ {N : ℕ} [NeZero N], N = (∏ u : Fin t, p u ^ m u) →
    ∀ {k : ℕ}, 1 ≤ k → ∀ (y : (ZMod N)ˣ),
      #(Finset.univ.filter fun x : (ZMod N)ˣ ↦ x ^ k = y) ≤ k ^ t
  | 0, _, _, _, _, _, N, _, hN, k, _, y => by
    have hN1 : N = 1 := hN.trans Finset.prod_empty
    subst hN1
    have hle : #(Finset.univ.filter fun x : (ZMod 1)ˣ ↦ x ^ k = y) ≤
        #(Finset.univ : Finset (ZMod 1)ˣ) := Finset.card_filter_le _ _
    have hcard1 : #(Finset.univ : Finset (ZMod 1)ˣ) = 1 := by
      rw [Finset.card_univ, Fintype.card_eq_one_iff]
      exact ⟨1, fun x ↦ Subsingleton.elim x 1⟩
    simpa [hcard1] using hle
  | t + 1, p, m, hp, hp_inj, hp2, N, _, hN, k, hk, y => by
    classical
    let A : ℕ := p 0 ^ m 0
    let p' : Fin t → ℕ := fun u ↦ p u.succ
    let m' : Fin t → ℕ := fun u ↦ m u.succ
    let N' : ℕ := ∏ u : Fin t, p' u ^ m' u
    have hN_split : N = A * N' := hN.trans (Fin.prod_univ_succ _)
    subst hN_split
    have hA_ne : A ≠ 0 := pow_ne_zero _ (hp 0).ne_zero
    have hN'_ne : N' ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ pow_ne_zero _ (hp u.succ).ne_zero
    have : NeZero A := ⟨hA_ne⟩
    have : NeZero N' := ⟨hN'_ne⟩
    have hcop : Nat.Coprime A N' := Nat.coprime_prod_right_iff.mpr fun u _ ↦ by
      refine Nat.Coprime.pow (m 0) (m' u) ((hp 0).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_)
      have h_eq := ((hp u.succ).dvd_iff_eq (hp 0).ne_one).mp hdvd
      exact (Fin.succ_ne_zero u).symm (hp_inj h_eq.symm)
    let eR : ZMod (A * N') ≃+* ZMod A × ZMod N' := ZMod.chineseRemainder hcop
    let eU : (ZMod (A * N'))ˣ ≃* (ZMod A)ˣ × (ZMod N')ˣ :=
      (Units.mapEquiv eR.toMulEquiv).trans MulEquiv.prodUnits
    let S₁ : Finset (ZMod A)ˣ := Finset.univ.filter fun x₁ : (ZMod A)ˣ ↦ x₁ ^ k = (eU y).1
    let S₂ : Finset (ZMod N')ˣ := Finset.univ.filter fun x₂ : (ZMod N')ˣ ↦ x₂ ^ k = (eU y).2
    have hcard_le : #(Finset.univ.filter fun x : (ZMod (A * N'))ˣ ↦ x ^ k = y) ≤ #(S₁ ×ˢ S₂) := by
      refine Finset.card_le_card_of_injOn (fun x ↦ eU x) ?_ ?_
      · intro x hx
        have hxk : x ^ k = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have heq : (eU x) ^ k = eU y := by rw [← map_pow, hxk]
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst heq⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd heq⟩
      · intro x₁ _ x₂ _ heq
        exact eU.injective heq
    have : IsCyclic (ZMod A)ˣ := ZMod.isCyclic_units_of_prime_pow (p 0) (hp 0) (hp2 0) (m 0)
    have h1 : #S₁ ≤ k := card_filter_pow_eq_le_of_isCyclic hk (eU y).1
    have h2 : #S₂ ≤ k ^ t :=
      card_filter_units_pow_eq_le p' m' (fun u ↦ hp u.succ)
        (fun _ _ h ↦ Fin.succ_inj.mp (hp_inj h)) (fun u ↦ hp2 u.succ) rfl hk (eU y).2
    calc #(Finset.univ.filter fun x : (ZMod (A * N'))ˣ ↦ x ^ k = y)
        ≤ #(S₁ ×ˢ S₂) := hcard_le
      _ = #S₁ * #S₂ := Finset.card_product S₁ S₂
      _ ≤ k * k ^ t := Nat.mul_le_mul h1 h2
      _ = k ^ (t + 1) := (pow_succ' k t).symm

private lemma card_filter_unit_mul_pow_eq_le {t : ℕ} (p m : Fin t → ℕ)
    (hp : ∀ u, (p u).Prime) (hp_inj : Function.Injective p) (hp2 : ∀ u, p u ≠ 2)
    {N : ℕ} [NeZero N] (hN : N = ∏ u : Fin t, p u ^ m u)
    (A' : Finset (ZMod N)) (hA' : ∀ a ∈ A', IsUnit a)
    {k : ℕ} (hk : 1 ≤ k) (c : (ZMod N)ˣ) (z : ZMod N) :
    #(A'.filter fun a ↦ (c : ZMod N) * a ^ k = z) ≤ k ^ t := by
  classical
  set S : Finset (ZMod N) := A'.filter fun a ↦ (c : ZMod N) * a ^ k = z
  rcases S.eq_empty_or_nonempty with hSe | ⟨a₀, ha₀⟩
  · simp [hSe]
  · have ha₀_mem : a₀ ∈ A' := (Finset.mem_filter.mp ha₀).1
    have ha₀_eq : (c : ZMod N) * a₀ ^ k = z := (Finset.mem_filter.mp ha₀).2
    let u₀ : (ZMod N)ˣ := (hA' a₀ ha₀_mem).unit
    have hu₀_val : (u₀ : ZMod N) = a₀ := (hA' a₀ ha₀_mem).unit_spec
    have hle : #S ≤ #(Finset.univ.filter fun u : (ZMod N)ˣ ↦ u ^ k = u₀ ^ k) := by
      refine Finset.card_le_card_of_injOn
        (fun a ↦ if ha : a ∈ A' then (hA' a ha).unit else 1) ?_ ?_
      · intro a ha
        have haS := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        simp only [haS.1, ↓reduceDIte]
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hval : ((c * (hA' a haS.1).unit ^ k : (ZMod N)ˣ) : ZMod N) =
            ((c * u₀ ^ k : (ZMod N)ˣ) : ZMod N) := by
          simp only [Units.val_mul, Units.val_pow_eq_pow_val, (hA' a haS.1).unit_spec, hu₀_val,
            haS.2, ha₀_eq]
        exact mul_left_cancel (Units.ext hval)
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : a₁ ∈ A' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).1
        have h2 : a₂ ∈ A' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).1
        simp only [h1, h2, ↓reduceDIte] at heq
        have hval := congrArg (fun u : (ZMod N)ˣ ↦ (u : ZMod N)) heq
        simpa only [(hA' a₁ h1).unit_spec, (hA' a₂ h2).unit_spec] using hval
    exact hle.trans (card_filter_units_pow_eq_le p m hp hp_inj hp2 hN hk (u₀ ^ k))

private lemma card_le_mul_card_image_unit_pow {t : ℕ} (p m : Fin t → ℕ)
    (hp : ∀ u, (p u).Prime) (hp_inj : Function.Injective p) (hp2 : ∀ u, p u ≠ 2)
    {N : ℕ} [NeZero N] (hN : N = ∏ u : Fin t, p u ^ m u)
    (A' : Finset (ZMod N)) (hA' : ∀ a ∈ A', IsUnit a)
    {k : ℕ} (hk : 1 ≤ k) (c : (ZMod N)ˣ) :
    #A' ≤ k ^ t * #(A'.image fun a ↦ (c : ZMod N) * a ^ k) := by
  let f : ZMod N → ZMod N := fun a ↦ (c : ZMod N) * a ^ k
  have hfib : #A' = ∑ z ∈ A'.image f, #(A'.filter fun a ↦ f a = z) :=
    Finset.card_eq_sum_card_fiberwise fun a ha ↦ Finset.mem_image_of_mem f ha
  calc #A' = ∑ z ∈ A'.image f, #(A'.filter fun a ↦ f a = z) := hfib
    _ ≤ ∑ _z ∈ A'.image f, k ^ t :=
        Finset.sum_le_sum fun z _ ↦
          card_filter_unit_mul_pow_eq_le p m hp hp_inj hp2 hN A' hA' hk c z
    _ = #(A'.image f) * k ^ t := by simp
    _ = k ^ t * #(A'.image f) := mul_comm _ _

private lemma card_filter_unit_mul_pow_mem_le {t : ℕ} (p m : Fin t → ℕ)
    (hp : ∀ u, (p u).Prime) (hp_inj : Function.Injective p) (hp2 : ∀ u, p u ≠ 2)
    {N : ℕ} [NeZero N] (hN : N = ∏ u : Fin t, p u ^ m u)
    (A' : Finset (ZMod N)) (hA' : ∀ a ∈ A', IsUnit a)
    {k : ℕ} (hk : 1 ≤ k) (c : (ZMod N)ˣ) (Y : Finset (ZMod N)) :
    #(A'.filter fun a ↦ (c : ZMod N) * a ^ k ∈ Y) ≤ k ^ t * #Y := by
  let f : ZMod N → ZMod N := fun a ↦ (c : ZMod N) * a ^ k
  have hfib : #(A'.filter fun a ↦ f a ∈ Y) =
      ∑ z ∈ Y, #((A'.filter fun a ↦ f a ∈ Y).filter fun a ↦ f a = z) :=
    Finset.card_eq_sum_card_fiberwise fun a ha ↦ (Finset.mem_filter.mp ha).2
  calc #(A'.filter fun a ↦ f a ∈ Y)
      = ∑ z ∈ Y, #((A'.filter fun a ↦ f a ∈ Y).filter fun a ↦ f a = z) := hfib
    _ ≤ ∑ z ∈ Y, #(A'.filter fun a ↦ f a = z) :=
        Finset.sum_le_sum fun z _ ↦ Finset.card_le_card fun a ha ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,
            (Finset.mem_filter.mp ha).2⟩
    _ ≤ ∑ _z ∈ Y, k ^ t :=
        Finset.sum_le_sum fun z _ ↦
          card_filter_unit_mul_pow_eq_le p m hp hp_inj hp2 hN A' hA' hk c z
    _ = #Y * k ^ t := by simp
    _ = k ^ t * #Y := mul_comm _ _

private lemma natCard_proper_addSubgroup_zmod_le {t : ℕ} (p m : Fin t → ℕ)
    (hp : ∀ u, (p u).Prime) {R : ℕ} (hR : 1 ≤ R) (hpR : ∀ u, R ≤ p u)
    {N : ℕ} [NeZero N] (hN : N = ∏ u : Fin t, p u ^ m u)
    (H : AddSubgroup (ZMod N)) (hH : H ≠ ⊤) :
    (Nat.card H : ℝ) ≤ (Fintype.card (ZMod N) : ℝ) / (R : ℝ) := by
  classical
  have hdvd : Nat.card H ∣ N := by
    have h1 := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_zmod] at h1
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hH_lt : Nat.card H < N := by
    have hne_univ : (Finset.univ.filter fun x : ZMod N ↦ x ∈ H) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ hH ?_⟩
      ext x
      simp only [AddSubgroup.mem_top, iff_true]
      have hx : x ∈ Finset.univ.filter fun y : ZMod N ↦ y ∈ H := heq.symm ▸ Finset.mem_univ x
      exact (Finset.mem_filter.mp hx).2
    have hlt := Finset.card_lt_card hne_univ
    rw [Finset.card_univ, ZMod.card] at hlt
    have hcardH : Nat.card H = #(Finset.univ.filter fun x : ZMod N ↦ x ∈ H) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter fun x ↦ x ∈ H)]
      intro x; simp
    rwa [hcardH]
  let q : ℕ := N / Nat.card H
  have hN_eq : Nat.card H * q = N := Nat.mul_div_cancel' hdvd
  have hq_gt1 : 1 < q := by
    by_contra hle
    have hq1 : q ≤ 1 := by omega
    have hleN : N ≤ Nat.card H := by
      calc N = Nat.card H * q := hN_eq.symm
        _ ≤ Nat.card H * 1 := Nat.mul_le_mul_left _ hq1
        _ = Nat.card H := mul_one _
    omega
  obtain ⟨r, hr, hrq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hrN : r ∣ ∏ u : Fin t, p u ^ m u :=
    hN ▸ (hrq.trans ⟨Nat.card H, by rw [mul_comm]; exact hN_eq.symm⟩)
  obtain ⟨u, rfl⟩ := prime_eq_of_dvd_prod_pow p m hp hr hrN
  have hR_le_q : R ≤ q := (hpR u).trans (Nat.le_of_dvd (by omega) hrq)
  have hmul_le : Nat.card H * R ≤ N := (Nat.mul_le_mul_left _ hR_le_q).trans_eq hN_eq
  rw [ZMod.card, le_div_iff₀ (Nat.cast_pos.mpr hR)]
  exact_mod_cast hmul_le

/-! ### 2. Analytic, Binomial, and AM–GM Helpers -/

private lemma exists_nat_log_pow_div_rpow_lt {K : ℕ} {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    ∃ R₀ : ℕ, ∀ n : ℕ, R₀ ≤ n → (Real.log (n : ℝ)) ^ K / (n : ℝ) ^ α < η := by
  have hlo := isLittleO_log_rpow_rpow_atTop (K : ℝ) hα
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hlo.bound (half_pos hη))
  refine ⟨max 2 (Nat.ceil X), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hXn : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrpow_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  have hbd := hX (n : ℝ) hXn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _),
    Real.norm_of_nonneg hrpow_pos.le, Real.rpow_natCast] at hbd
  have hdiv : (Real.log (n : ℝ)) ^ K / (n : ℝ) ^ α ≤ η / 2 := (div_le_iff₀ hrpow_pos).mpr hbd
  linarith

private lemma one_add_pow_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 2 * (n : ℝ) * x ≤ 1 → (1 + x) ^ n ≤ 1 + 2 * (n : ℝ) * x
  | 0, _ => by simp
  | n + 1, h => by
    have hn : 2 * (n : ℝ) * x ≤ 1 := by
      have : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    have ih := one_add_pow_le_one_add_two_mul hx n hn
    have hmul : (1 + x) ^ (n + 1) ≤ (1 + 2 * (n : ℝ) * x) * (1 + x) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

private lemma prod_sum_piFinset {r s : ℕ} (S : Fin r → Finset (Fin s)) (f : Fin s → ℝ) :
    ∑ nv ∈ Fintype.piFinset S, ∏ j : Fin r, f (nv j) = ∏ j : Fin r, ∑ n ∈ S j, f n := by
  classical
  have h1 : ∀ j : Fin r, ∑ n ∈ S j, f n = ∑ n : Fin s, if n ∈ S j then f n else 0 := fun j ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [h1, Fintype.prod_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun nv : Fin r → Fin s ↦ nv ∈ Fintype.piFinset S)]
  have hfilt : Finset.univ.filter (fun nv : Fin r → Fin s ↦ nv ∈ Fintype.piFinset S) =
      Fintype.piFinset S := by ext nv; simp
  have hzero : ∑ nv ∈ Finset.univ.filter (fun nv : Fin r → Fin s ↦ nv ∉ Fintype.piFinset S),
      ∏ j : Fin r, (if nv j ∈ S j then f (nv j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun nv hnv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset] at hnv
    push Not at hnv
    obtain ⟨j₀, hj₀⟩ := hnv
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  rw [hfilt, hzero, add_zero]
  exact Finset.sum_congr rfl fun nv hnv ↦ Finset.prod_congr rfl fun j _ ↦ by
    simp [(Fintype.mem_piFinset.mp hnv) j]

private lemma prod_le_arith_mean_pow {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∏ j : Fin r, a j ≤ ((r : ℝ)⁻¹ * ∑ j : Fin r, a j) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsum_w : ∑ _j : Fin r, (r : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hr_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin r ↦ (r : ℝ)⁻¹) a (fun _ _ ↦ inv_nonneg.mpr hr_pos.le) hsum_w
    (fun j _ ↦ ha j)
  rw [← Finset.mul_sum] at hamgm
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (ha j) _) hamgm r
  have hlhs : (∏ j : Fin r, a j ^ ((r : ℝ)⁻¹)) ^ r = ∏ j : Fin r, a j := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha j), inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
  rwa [hlhs] at hpow

private lemma fermatSolCount_mono {R : Type*} [CommRing R] [DecidableEq R] {r s : ℕ}
    (P : IntervalPartition r s) (exps : Fin r → ℕ) (c : Fin s → R) (u : R)
    {A' A : Finset R} (hsub : A' ⊆ A) :
    fermatSolCount P exps c u A' ≤ fermatSolCount P exps c u A := by
  rw [fermatSolCount_def, fermatSolCount_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
  exact ⟨fun n ↦ hsub (hx.1 n), hx.2⟩

private lemma avg_prod_wrapper_card_le {r s N : ℕ} (hr : 1 ≤ r) (hN : (0 : ℝ) < (N : ℝ))
    (P : IntervalPartition r s) {κ' : ℝ} (hκ'0 : 0 < κ') (hκ'r : κ' ≤ 1 / (2 * (r : ℝ)))
    (w : Fin s → ℝ) (hw : ∀ n, 0 ≤ w n) (hw_sum : ∑ n : Fin s, w n ≤ (1 + κ' / 10) * (N : ℝ)) :
    (∏ j : Fin r, (P.sizes j : ℝ))⁻¹ *
        (∑ nv ∈ Fintype.piFinset P.sets, (∏ j : Fin r, w (nv j)) / (N : ℝ) ^ r) ≤
      (∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ' / 5 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let P_prod : ℝ := ∏ j : Fin r, (P.sizes j : ℝ)
  have hP_ge1 : (1 : ℝ) ≤ P_prod := by
    have hnat : 1 ≤ ∏ j : Fin r, P.sizes j := Finset.one_le_prod fun j _ ↦ P.one_le_sizes j
    have hcast : ((∏ j : Fin r, P.sizes j : ℕ) : ℝ) = P_prod := Nat.cast_prod _ _
    rw [← hcast]
    exact_mod_cast hnat
  have hP_pos : 0 < P_prod := lt_of_lt_of_le zero_lt_one hP_ge1
  rw [← Finset.sum_div, prod_sum_piFinset P.sets w]
  let S : Fin r → ℝ := fun j ↦ ∑ n ∈ P.sets j, w n
  have hS_nn : ∀ j : Fin r, 0 ≤ S j := fun j ↦ Finset.sum_nonneg fun n _ ↦ hw n
  have hS_sum : ∑ j : Fin r, S j = ∑ n : Fin s, w n := by
    dsimp [S]
    rw [← Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ P.pairwiseDisjoint hne, P.biUnion_eq]
  have hprod_le : ∏ j : Fin r, S j ≤ ((1 + κ' / 10) * (N : ℝ) / (r : ℝ)) ^ r := by
    refine (prod_le_arith_mean_pow hr S hS_nn).trans ?_
    rw [hS_sum]
    have hnn : 0 ≤ (r : ℝ)⁻¹ * ∑ n : Fin s, w n :=
      mul_nonneg (inv_nonneg.mpr hr_pos.le) (Finset.sum_nonneg fun n _ ↦ hw n)
    refine pow_le_pow_left₀ hnn ?_ r
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hw_sum hr_pos.le
  have hbin : (1 + κ' / 10) ^ r ≤ 1 + (r : ℝ) * κ' / 5 := by
    have hrκ : (r : ℝ) * κ' ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_left hκ'r hr_pos.le
      have heq : (r : ℝ) * (1 / (2 * (r : ℝ))) = 1 / 2 := by field_simp [hr_pos.ne']
      linarith only [h, heq]
    have h2rx : 2 * (r : ℝ) * (κ' / 10) ≤ 1 := by linarith only [hrκ]
    have h1 := one_add_pow_le_one_add_two_mul (by positivity : 0 ≤ κ' / 10) r h2rx
    linarith only [h1]
  have hmain_id : (∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) =
      P_prod⁻¹ * (1 / (r : ℝ) ^ r) := by
    simp_rw [one_div, mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.prod_inv_distrib, ← inv_pow]
    ring
  have hr_pow_ge : (r : ℝ) ≤ (r : ℝ) ^ r := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ r := pow_le_pow_right₀ hr1 hr
  have htail : P_prod⁻¹ * ((r : ℝ) * κ' / 5 / (r : ℝ) ^ r) ≤ κ' / 5 := by
    have h1 : P_prod⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP_ge1
    have h2 : (r : ℝ) * κ' / 5 / (r : ℝ) ^ r ≤ κ' / 5 := by
      rw [div_le_iff₀ (pow_pos hr_pos r)]
      have h3 : (κ' / 5) * (r : ℝ) ≤ (κ' / 5) * (r : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left hr_pow_ge (by positivity)
      linarith only [h3]
    calc P_prod⁻¹ * ((r : ℝ) * κ' / 5 / (r : ℝ) ^ r)
        ≤ 1 * (κ' / 5) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = κ' / 5 := one_mul _
  calc P_prod⁻¹ * ((∏ j : Fin r, S j) / (N : ℝ) ^ r)
      ≤ P_prod⁻¹ * ((((1 + κ' / 10) * (N : ℝ) / (r : ℝ)) ^ r) / (N : ℝ) ^ r) := by
        gcongr
    _ = P_prod⁻¹ * ((1 + κ' / 10) ^ r / (r : ℝ) ^ r) := by
        rw [div_pow, mul_pow, div_div, mul_div_mul_right _ _ (pow_pos hN r).ne']
    _ ≤ P_prod⁻¹ * ((1 + (r : ℝ) * κ' / 5) / (r : ℝ) ^ r) := by gcongr
    _ = P_prod⁻¹ * (1 / (r : ℝ) ^ r) + P_prod⁻¹ * ((r : ℝ) * κ' / 5 / (r : ℝ) ^ r) := by
        rw [add_div, mul_add]
    _ ≤ (∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ' / 5 := by
        rw [← hmain_id]; linarith only [htail]

/-! ### 3. Theorem 1.4 and Corollary 1.5 -/

/-- **Theorem 1.4**: dense generalised Fermat equations over finite cyclic rings
`ZMod N` with rough composite moduli `N = ∏ u, p u ^ m u` (`t, m u ≤ Ω`, `p u ≥ R`). Any subset
`A ⊆ ZMod N` of density at least `(∏ j, 1 / (r * k_j)) + κ` contains at least `ε * N ^ (s - 1)`
solutions to `∑ j, ∑ n ∈ I_j, c n * x n ^ i_j = u`. -/
theorem thm1_4_dense_fermat_cyclic_ring
    {r s : ℕ} (hr : 1 ≤ r) (hs : 3 ≤ s)
    (P : IntervalPartition r s)
    (exps : Fin r → ℕ) (hexps_pos : 1 ≤ exps ⟨0, hr⟩) (hexps_mono : StrictMono exps)
    {κ Ω : ℝ} (hκ : 0 < κ) (hΩ : 1 ≤ Ω) :
    ∃ (ε₀ : ℝ) (R : ℕ), 0 < ε₀ ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ {t : ℕ} (p m : Fin t → ℕ),
          (∀ u : Fin t, (p u).Prime) →
          Function.Injective p →
          (∀ u : Fin t, 1 ≤ m u) →
          (t : ℝ) ≤ Ω →
          (∀ u : Fin t, (m u : ℝ) ≤ Ω) →
          (∀ u : Fin t, R ≤ p u) →
          ∀ {N : ℕ} [NeZero N], N = ∏ u : Fin t, p u ^ m u →
            ∀ (u : ZMod N) (c : Fin s → (ZMod N)ˣ) (A : Finset (ZMod N)),
              ((∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ) *
                (N : ℝ) ≤ (#A : ℝ) →
              ε * (N : ℝ) ^ (s - 1) ≤
                (fermatSolCount P exps (fun n ↦ (c n : ZMod N)) u A : ℝ) := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  let Ω₀ : ℕ := Nat.floor Ω
  have hΩ₀_ge1 : 1 ≤ Ω₀ := Nat.le_floor (by exact_mod_cast hΩ)
  have hΩ₀_pos : (0 : ℝ) < (Ω₀ : ℝ) := Nat.cast_pos.mpr hΩ₀_ge1
  let κ' : ℝ := min κ (1 / (2 * (r : ℝ)))
  have hκ'_pos : 0 < κ' := lt_min hκ (by positivity)
  have hκ'_le_κ : κ' ≤ κ := min_le_left _ _
  have hκ'_le_r : κ' ≤ 1 / (2 * (r : ℝ)) := min_le_right _ _
  let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  let ir : ℕ := exps lastIdx
  have hexps_ge1 : ∀ j : Fin r, 1 ≤ exps j := fun j ↦
    hexps_pos.trans (hexps_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
  have hexps_le_ir : ∀ j : Fin r, exps j ≤ ir := fun j ↦
    hexps_mono.monotone (Nat.le_sub_one_of_lt j.2)
  have hir_ge1 : 1 ≤ ir := hexps_ge1 lastIdx
  have hir_pos : (0 : ℝ) < (ir : ℝ) := Nat.cast_pos.mpr hir_ge1
  have hirΩ_ge1 : 1 ≤ ir ^ Ω₀ := Nat.one_le_pow Ω₀ ir hir_ge1
  have hirΩ_pos : (0 : ℝ) < ((ir ^ Ω₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hirΩ_ge1
  let δ : ℝ := min 1 ((9 / 10 * κ') / ((ir ^ Ω₀ : ℕ) : ℝ))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_ratio : δ ≤ (9 / 10 * κ') / ((ir ^ Ω₀ : ℕ) : ℝ) := min_le_right _ _
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hSem_all⟩ := thm3_1_semchankau_wrapping
  obtain ⟨C₄, hC₄, hSem⟩ := hSem_all s hs
  obtain ⟨c_pcd, M_pcd, hc_pcd, hM_pcd, hPCD⟩ :=
    Finset.exists_dense_tupleAddConvolution_of_subgroup_le s (by omega)
      (by positivity : 0 < δ / 4) (by positivity : 0 < κ' / 10)
  let a₁ : ℝ := (δ / (2 * C₃)) ^ (2 * s)
  let a₂ : ℝ := (c_pcd / (2 * C₄ * δ⁻¹ ^ s)) ^ 2
  let a₃ : ℝ := (κ' / (10 * (r : ℝ) * ((ir ^ Ω₀ : ℕ) : ℝ) * C₃)) ^ (2 * s)
  let ε₀ : ℝ := min 1 (min a₁ (min a₂ a₃))
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_a1 : C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) ≤ δ / 2 := by
    have hle : ε₀ ≤ a₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hrpow := Real.rpow_le_rpow hε₀_pos.le hle (by positivity : (0 : ℝ) ≤ (2 * (s : ℝ))⁻¹)
    have ha1_eq : a₁ ^ ((2 * (s : ℝ))⁻¹) = δ / (2 * C₃) := by
      dsimp [a₁]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : ((2 * s : ℕ) : ℝ) * (2 * (s : ℝ))⁻¹ = 1 := by
        push_cast; field_simp [hs_pos.ne']
      rw [hexp, Real.rpow_one]
    rw [ha1_eq] at hrpow
    calc C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) ≤ C₃ * (δ / (2 * C₃)) :=
          mul_le_mul_of_nonneg_left hrpow hC₃.le
      _ = δ / 2 := by field_simp [hC₃.ne']
  have hε₀_a2 : C₄ * δ⁻¹ ^ s * ε₀ ^ (1 / 2 : ℝ) < c_pcd := by
    have hle : ε₀ ≤ a₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrpow := Real.rpow_le_rpow hε₀_pos.le hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have ha2_eq : a₂ ^ (1 / 2 : ℝ) = c_pcd / (2 * C₄ * δ⁻¹ ^ s) := by
      dsimp [a₂]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [ha2_eq] at hrpow
    have hmul : C₄ * δ⁻¹ ^ s * ε₀ ^ (1 / 2 : ℝ) ≤
        C₄ * δ⁻¹ ^ s * (c_pcd / (2 * C₄ * δ⁻¹ ^ s)) :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    have heq : C₄ * δ⁻¹ ^ s * (c_pcd / (2 * C₄ * δ⁻¹ ^ s)) = c_pcd / 2 := by
      have hne : (δ⁻¹) ^ s ≠ 0 := pow_ne_zero s (inv_ne_zero hδ_pos.ne')
      field_simp [hC₄.ne', hne]
    linarith
  have hε₀_a3 : (r : ℝ) * ((ir ^ Ω₀ : ℕ) : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) < κ' / 5 := by
    have hle : ε₀ ≤ a₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrpow := Real.rpow_le_rpow hε₀_pos.le hle (by positivity : (0 : ℝ) ≤ (2 * (s : ℝ))⁻¹)
    have ha3_eq : a₃ ^ ((2 * (s : ℝ))⁻¹) = κ' / (10 * (r : ℝ) * ((ir ^ Ω₀ : ℕ) : ℝ) * C₃) := by
      dsimp [a₃]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : ((2 * s : ℕ) : ℝ) * (2 * (s : ℝ))⁻¹ = 1 := by
        push_cast; field_simp [hs_pos.ne']
      rw [hexp, Real.rpow_one]
    rw [ha3_eq] at hrpow
    have hmul : (r : ℝ) * ((ir ^ Ω₀ : ℕ) : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) ≤
        (r : ℝ) * ((ir ^ Ω₀ : ℕ) : ℝ) * C₃ *
          (κ' / (10 * (r : ℝ) * ((ir ^ Ω₀ : ℕ) : ℝ) * C₃)) :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    have heq : (r : ℝ) * ((ir ^ Ω₀ : ℕ) : ℝ) * C₃ *
        (κ' / (10 * (r : ℝ) * ((ir ^ Ω₀ : ℕ) : ℝ) * C₃)) = κ' / 10 := by
      field_simp [hr_pos.ne', hirΩ_pos.ne', hC₃.ne']
    linarith
  let τ_min : ℝ := C₁ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * δ ^ (1 / 2 : ℝ) *
    ε₀ ^ (Nat.ceil (ε₀⁻¹ ^ 2) : ℝ)
  have hτ_min_pos : 0 < τ_min := by positivity
  have hlog10_nn : 0 ≤ Real.log (10 / ε₀) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hε₀_pos]
    linarith
  let d_max : ℕ := Nat.ceil (C₂ * τ_min⁻¹ ^ 2 * Real.log (10 / ε₀))
  let D : ℕ := max 1 (max (Nat.ceil τ_min⁻¹) d_max)
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_ge1
  have hD_inv : (D : ℝ)⁻¹ ≤ τ_min := by
    have h1 : τ_min⁻¹ ≤ (D : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
    exact inv_le_of_inv_le₀ hτ_min_pos h1
  let K_err : ℝ := (D : ℝ) ^ (D * r) * (ir.factorial : ℝ) * 4 ^ (D * r) *
    (Ω₀ : ℝ) * (Ω₀ : ℝ) ^ (D * r)
  have hK_err_pos : 0 < K_err := by
    have hfac : (0 : ℝ) < (ir.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ir)
    positivity
  obtain ⟨R_asymp, hR_asymp⟩ :=
    exists_nat_log_pow_div_rpow_lt (K := D * r) (α := (ir : ℝ)⁻¹) (η := (κ' / 5) / K_err)
      (by positivity) (by positivity)
  let R : ℕ := max 3 (max (ir + 1) (max (Nat.ceil (10 * (Ω₀ : ℝ) / κ'))
    (max (Nat.ceil M_pcd) R_asymp)))
  have hR_ge3 : 3 ≤ R := le_max_left _ _
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_gt_ir : ir < R := lt_of_lt_of_le (Nat.lt_succ_self ir)
    ((le_max_left _ _).trans (le_max_right _ _))
  have hR_unit : 10 * (Ω₀ : ℝ) / κ' ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hR_pcd : M_pcd ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hR_as : R_asymp ≤ R := by omega
  refine ⟨ε₀, R, hε₀_pos, fun ε hε0 hε_le t p m hp_prime hp_inj hm htΩ hmΩ hpR N _ hN u c A hA ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  -- Reduce to proving the bound for `ε₀`, since `ε ≤ ε₀`.
  suffices hmain : ε₀ * (N : ℝ) ^ (s - 1) ≤
      (fermatSolCount P exps (fun n ↦ (c n : ZMod N)) u A : ℝ) by
    exact (mul_le_mul_of_nonneg_right hε_le (by positivity)).trans hmain
  -- Handle `t = 0` (`N = 1`) directly.
  by_cases ht0 : t = 0
  · subst ht0
    have hN1 : N = 1 := hN.trans Finset.prod_empty
    subst hN1
    have hprod_nn : 0 ≤ ∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦ by positivity
    have hA_pos : (0 : ℝ) < (#A : ℝ) := by
      have h1 : κ * (1 : ℝ) ≤ (#A : ℝ) := by
        have h2 : ((∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ) * 1 ≤ (#A : ℝ) := by
          simpa using hA
        nlinarith
      linarith
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hA_pos)
    have hA_univ : A = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y a₀ ▸ ha₀
    have hcnt1 : fermatSolCount P exps (fun n ↦ (c n : ZMod 1)) u A = 1 := by
      rw [fermatSolCount_def]
      have hset : (Fintype.piFinset fun _ : Fin s ↦ A).filter
          (fun x : Fin s → ZMod 1 ↦
            (∑ j : Fin r, ∑ n ∈ P.sets j, (c n : ZMod 1) * x n ^ exps j) = u) =
          {fun _ ↦ 0} := by
        ext x
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _,
          fun hx ↦ hx ▸ ⟨fun _ ↦ hA_univ.symm ▸ Finset.mem_univ _, Subsingleton.elim _ _⟩⟩
      rw [hset, Finset.card_singleton]
    rw [hcnt1, Nat.cast_one, one_pow, mul_one]
    exact hε₀_le1
  -- Main case: `1 ≤ t`.
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have ht_le_Ω₀ : t ≤ Ω₀ := Nat.le_floor htΩ
  have hm_le_Ω₀ : ∀ v : Fin t, m v ≤ Ω₀ := fun v ↦ Nat.le_floor (hmΩ v)
  have hp_ne2 : ∀ v : Fin t, p v ≠ 2 := fun v ↦ by have := hpR v; omega
  have hir_lt_p : ∀ v : Fin t, ir < p v := fun v ↦ lt_of_lt_of_le hR_gt_ir (hpR v)
  -- Step 1: Restrict to units `A' := A.filter IsUnit`.
  let A' : Finset (ZMod N) := A.filter IsUnit
  have hA'_sub : A' ⊆ A := Finset.filter_subset _ _
  have hA'_unit : ∀ a ∈ A', IsUnit a := fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hnonunit_card : (#(A.filter fun x : ZMod N ↦ ¬ IsUnit x) : ℝ) ≤ (κ' / 10) * (N : ℝ) := by
    have hsub : (A.filter fun x : ZMod N ↦ ¬ IsUnit x) ⊆
        Finset.univ.filter fun x : ZMod N ↦ ¬ IsUnit x :=
      Finset.filter_subset_filter _ (Finset.subset_univ A)
    have h1 : (#(A.filter fun x : ZMod N ↦ ¬ IsUnit x) : ℝ) ≤ ∑ v : Fin t, ((N / p v : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans
        (card_filter_not_isUnit_zmod_le p m hp_prime hm hN)
    have h2 : ∑ v : Fin t, ((N / p v : ℕ) : ℝ) ≤ (t : ℝ) * ((N : ℝ) / (R : ℝ)) := by
      calc ∑ v : Fin t, ((N / p v : ℕ) : ℝ)
          ≤ ∑ v : Fin t, (N : ℝ) / (p v : ℝ) := Finset.sum_le_sum fun v _ ↦
            Nat.cast_div_le
        _ ≤ ∑ _v : Fin t, (N : ℝ) / (R : ℝ) := Finset.sum_le_sum fun v _ ↦
            div_le_div_of_nonneg_left hN_pos.le hR_pos (by exact_mod_cast hpR v)
        _ = (t : ℝ) * ((N : ℝ) / (R : ℝ)) := by simp
    have h3 : (t : ℝ) * ((N : ℝ) / (R : ℝ)) ≤ (Ω₀ : ℝ) * ((N : ℝ) / (R : ℝ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_le_Ω₀) (by positivity)
    have h4 : (Ω₀ : ℝ) * ((N : ℝ) / (R : ℝ)) ≤ (κ' / 10) * (N : ℝ) := by
      have hdiv : (Ω₀ : ℝ) / (R : ℝ) ≤ κ' / 10 := by
        rw [div_le_iff₀ hR_pos]
        have h10 : 10 * (Ω₀ : ℝ) ≤ (R : ℝ) * κ' := (div_le_iff₀ hκ'_pos).mp hR_unit
        linarith only [h10]
      calc (Ω₀ : ℝ) * ((N : ℝ) / (R : ℝ)) = ((Ω₀ : ℝ) / (R : ℝ)) * (N : ℝ) := by ring
        _ ≤ (κ' / 10) * (N : ℝ) := mul_le_mul_of_nonneg_right hdiv hN_pos.le
    exact h1.trans (h2.trans (h3.trans h4))
  have hA'_dense :
      ((∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + 9 / 10 * κ') * (N : ℝ) ≤
        (#A' : ℝ) := by
    have hpart : #A' + #(A.filter fun x : ZMod N ↦ ¬ IsUnit x) = #A := by
      have hdisj : Disjoint A' (A.filter fun x : ZMod N ↦ ¬ IsUnit x) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq]
    have hpartR : (#A' : ℝ) + (#(A.filter fun x : ZMod N ↦ ¬ IsUnit x) : ℝ) = (#A : ℝ) := by
      exact_mod_cast hpart
    have hA_κ' :
        ((∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ') * (N : ℝ) ≤ (#A : ℝ) :=
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hκ'_le_κ) hN_pos.le).trans hA
    linarith only [hpartR, hnonunit_card, hA_κ']
  -- Assume for contradiction fewer than `ε₀ * N ^ (s - 1)` solutions.
  by_contra hlt
  push Not at hlt
  let An : Fin s → Finset (ZMod N) := fun n ↦
    A'.image fun a : ZMod N ↦ (c n : ZMod N) * a ^ exps (P.blockOf n)
  have hAn_dense : ∀ n : Fin s, δ * (Fintype.card (ZMod N) : ℝ) ≤ (#(An n) : ℝ) := fun n ↦ by
    rw [ZMod.card]
    have hpow_le : exps (P.blockOf n) ^ t ≤ ir ^ Ω₀ :=
      (Nat.pow_le_pow_left (hexps_le_ir (P.blockOf n)) t).trans
        (Nat.pow_le_pow_right hir_ge1 ht_le_Ω₀)
    have hfib := (card_le_mul_card_image_unit_pow p m hp_prime hp_inj hp_ne2 hN A' hA'_unit
      (hexps_ge1 (P.blockOf n)) (c n)).trans (Nat.mul_le_mul_right _ hpow_le)
    have hfibR : (#A' : ℝ) ≤ ((ir ^ Ω₀ : ℕ) : ℝ) * (#(An n) : ℝ) := by exact_mod_cast hfib
    have hprod_nn : 0 ≤ ∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦ by positivity
    have hA'_lb : (9 / 10 * κ') * (N : ℝ) ≤ (#A' : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hprod_nn) hN_pos.le).trans hA'_dense
    have hδN : δ * (N : ℝ) ≤ (9 / 10 * κ') / ((ir ^ Ω₀ : ℕ) : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_le_ratio hN_pos.le
    have hdiv : (9 / 10 * κ') / ((ir ^ Ω₀ : ℕ) : ℝ) * (N : ℝ) ≤ (#(An n) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hirΩ_pos]
      exact hA'_lb.trans (hfibR.trans_eq (mul_comm _ _))
    exact hδN.trans hdiv
  have hAn_conv : ∃ a : ZMod N,
      (Finset.tupleAddConvolution An a : ℝ) < ε₀ * (Fintype.card (ZMod N) : ℝ) ^ (s - 1) := by
    refine ⟨u, ?_⟩
    rw [ZMod.card]
    have hle1 : Finset.tupleAddConvolution An u ≤
        fermatSolCount P exps (fun n ↦ (c n : ZMod N)) u A' :=
      tupleAddConvolution_image_le_fermatSolCount P exps (fun n ↦ (c n : ZMod N)) u A'
    have hle2 : fermatSolCount P exps (fun n ↦ (c n : ZMod N)) u A' ≤
        fermatSolCount P exps (fun n ↦ (c n : ZMod N)) u A :=
      fermatSolCount_mono P exps (fun n ↦ (c n : ZMod N)) u hA'_sub
    exact (Nat.cast_le.mpr (hle1.trans hle2)).trans_lt hlt
  -- Step 2: Apply Semchankau's wrapping lemma (`thm3_1_semchankau_wrapping`).
  obtain ⟨τ, d, W, Y, b, hτd, hW_wrap, hτ_lb, hd_le, hY_le, hAY, hW_conv⟩ :=
    hSem hε₀_pos hε₀_le1 hδ_pos hδ_le1 An hAn_dense hAn_conv
  -- Step 3: Prove `∑ n, #(W n) < (1 + κ' / 10) * N` using Lemma 2.3 (`hPCD`).
  have hW_sum : ∑ n : Fin s, (#(W n) : ℝ) < (1 + κ' / 10) * (N : ℝ) := by
    by_contra hge
    push Not at hge
    let θ : Fin s → ℝ := fun n ↦ (#(W n) : ℝ) / (N : ℝ)
    have hθ_gt : ∀ n : Fin s, δ / 4 < θ n := fun n ↦ by
      have hcard_sdiff : #(An n) ≤ #(W n) + #(Y n) := by
        calc #(An n) ≤ #(An n \ Y n) + #(Y n) := by
              have hsub : An n ⊆ (An n \ Y n) ∪ Y n := fun x hx ↦ by
                by_cases hxY : x ∈ Y n
                · exact Finset.mem_union_right _ hxY
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxY⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ #(W n) + #(Y n) := Nat.add_le_add_right (Finset.card_le_card (hAY n)) _
      have hcard_sdiffR : (#(An n) : ℝ) ≤ (#(W n) : ℝ) + (#(Y n) : ℝ) := by
        exact_mod_cast hcard_sdiff
      have hAn_n := hAn_dense n
      have hY_n := hY_le n
      rw [ZMod.card] at hAn_n hY_n
      have hW_lb : (δ / 2) * (N : ℝ) ≤ (#(W n) : ℝ) := by
        have hY_bd : (#(Y n) : ℝ) ≤ (δ / 2) * (N : ℝ) :=
          hY_n.trans (mul_le_mul_of_nonneg_right hε₀_a1 hN_pos.le)
        linarith only [hcard_sdiffR, hAn_n, hY_bd]
      have hθ_lb : δ / 2 ≤ θ n := (le_div_iff₀ hN_pos).mpr hW_lb
      linarith only [hθ_lb, hδ_pos]
    have hθ_sum : 1 + κ' / 10 ≤ ∑ n : Fin s, θ n := by
      dsimp [θ]
      rw [← Finset.sum_div, le_div_iff₀ hN_pos]
      exact hge
    have hθ_card : ∀ n : Fin s, θ n * (Fintype.card (ZMod N) : ℝ) ≤ (#(W n) : ℝ) := fun n ↦ by
      dsimp [θ]; rw [ZMod.card, div_mul_cancel₀ _ hN_pos.ne']
    have hsubgrp : ∀ H : AddSubgroup (ZMod N), H ≠ ⊤ →
        (Nat.card H : ℝ) ≤ (Fintype.card (ZMod N) : ℝ) / M_pcd := fun H hH ↦ by
      have h1 := natCard_proper_addSubgroup_zmod_le p m hp_prime (by omega : 1 ≤ R) hpR hN H hH
      exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM_pcd hR_pcd)
    have hconv_lb := hPCD hsubgrp θ W hθ_gt hθ_sum hθ_card b
    rw [ZMod.card] at hconv_lb hW_conv
    have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (s - 1) := pow_pos hN_pos (s - 1)
    have hlt_b : (Finset.tupleAddConvolution W b : ℝ) < c_pcd * (N : ℝ) ^ (s - 1) :=
      hW_conv.trans_lt (mul_lt_mul_of_pos_right hε₀_a2 hpow_pos)
    linarith only [hconv_lb, hlt_b]
  -- Step 4: Bound wrapper parameters uniformly by `D` and apply `cor5_4_equidistribution_wrappers`.
  have hτ_ge_D : ∀ n : Fin s, (D : ℝ)⁻¹ ≤ τ n := fun n ↦ hD_inv.trans (hτ_lb n)
  have hd_le_D : ∀ n : Fin s, d n ≤ D := fun n ↦ by
    have hτn_nn : 0 ≤ (τ n)⁻¹ := inv_nonneg.mpr (hτd n).1.le
    have hinv_le : (τ n)⁻¹ ≤ τ_min⁻¹ := inv_anti₀ hτ_min_pos (hτ_lb n)
    have hd_real : (d n : ℝ) ≤ C₂ * τ_min⁻¹ ^ 2 * Real.log (10 / ε₀) := by
      calc (d n : ℝ) ≤ C₂ * (τ n)⁻¹ ^ 2 * Real.log (10 / ε₀) := hd_le n
        _ ≤ C₂ * τ_min⁻¹ ^ 2 * Real.log (10 / ε₀) := by gcongr
    have hd_le_max : d n ≤ d_max := Nat.cast_le.mp (hd_real.trans (Nat.le_ceil _))
    exact hd_le_max.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcor5_4_err :
      ((D : ℝ) ^ (D * r) * (ir.factorial : ℝ) * 4 ^ (D * r)) * (N : ℝ) *
        ∑ v : Fin t, (Real.log ((p v ^ m v : ℕ) : ℝ)) ^ (D * r) /
          (p v : ℝ) ^ ((ir : ℝ)⁻¹) < (κ' / 5) * (N : ℝ) := by
    have hterm : ∀ v : Fin t,
        (Real.log ((p v ^ m v : ℕ) : ℝ)) ^ (D * r) / (p v : ℝ) ^ ((ir : ℝ)⁻¹) <
          (Ω₀ : ℝ) ^ (D * r) * ((κ' / 5) / K_err) := fun v ↦ by
      have hlog_eq : Real.log ((p v ^ m v : ℕ) : ℝ) = (m v : ℝ) * Real.log (p v : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have hlog_nn : 0 ≤ Real.log (p v : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (hp_prime v).one_le)
      have hlog_le : Real.log ((p v ^ m v : ℕ) : ℝ) ≤ (Ω₀ : ℝ) * Real.log (p v : ℝ) := by
        rw [hlog_eq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_Ω₀ v) hlog_nn
      have hlog_pm_nn : 0 ≤ Real.log ((p v ^ m v : ℕ) : ℝ) := by
        rw [hlog_eq]; positivity
      have hpow_le : (Real.log ((p v ^ m v : ℕ) : ℝ)) ^ (D * r) ≤
          (Ω₀ : ℝ) ^ (D * r) * (Real.log (p v : ℝ)) ^ (D * r) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hlog_pm_nn hlog_le (D * r)
      have hp_pos : (0 : ℝ) < (p v : ℝ) := Nat.cast_pos.mpr (hp_prime v).pos
      have hrpow_pos : 0 < (p v : ℝ) ^ ((ir : ℝ)⁻¹) := Real.rpow_pos_of_pos hp_pos _
      have has := hR_asymp (p v) (hR_as.trans (hpR v))
      calc (Real.log ((p v ^ m v : ℕ) : ℝ)) ^ (D * r) / (p v : ℝ) ^ ((ir : ℝ)⁻¹)
          ≤ ((Ω₀ : ℝ) ^ (D * r) * (Real.log (p v : ℝ)) ^ (D * r)) /
              (p v : ℝ) ^ ((ir : ℝ)⁻¹) := div_le_div_of_nonneg_right hpow_le hrpow_pos.le
        _ = (Ω₀ : ℝ) ^ (D * r) * ((Real.log (p v : ℝ)) ^ (D * r) /
              (p v : ℝ) ^ ((ir : ℝ)⁻¹)) := by ring
        _ < (Ω₀ : ℝ) ^ (D * r) * ((κ' / 5) / K_err) :=
            mul_lt_mul_of_pos_left has (by positivity)
    have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht_pos⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ v : Fin t,
        (Real.log ((p v ^ m v : ℕ) : ℝ)) ^ (D * r) / (p v : ℝ) ^ ((ir : ℝ)⁻¹) <
        (Ω₀ : ℝ) * ((Ω₀ : ℝ) ^ (D * r) * ((κ' / 5) / K_err)) := by
      calc ∑ v : Fin t,
            (Real.log ((p v ^ m v : ℕ) : ℝ)) ^ (D * r) / (p v : ℝ) ^ ((ir : ℝ)⁻¹)
          < ∑ _v : Fin t, (Ω₀ : ℝ) ^ (D * r) * ((κ' / 5) / K_err) :=
            Finset.sum_lt_sum_of_nonempty hne fun v _ ↦ hterm v
        _ = (t : ℝ) * ((Ω₀ : ℝ) ^ (D * r) * ((κ' / 5) / K_err)) := by simp
        _ ≤ (Ω₀ : ℝ) * ((Ω₀ : ℝ) ^ (D * r) * ((κ' / 5) / K_err)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_le_Ω₀) (by positivity)
    have hpref_pos : 0 < ((D : ℝ) ^ (D * r) * (ir.factorial : ℝ) * 4 ^ (D * r)) * (N : ℝ) := by
      have hfac : (0 : ℝ) < (ir.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ir)
      positivity
    calc ((D : ℝ) ^ (D * r) * (ir.factorial : ℝ) * 4 ^ (D * r)) * (N : ℝ) *
          ∑ v : Fin t, (Real.log ((p v ^ m v : ℕ) : ℝ)) ^ (D * r) /
            (p v : ℝ) ^ ((ir : ℝ)⁻¹)
        < ((D : ℝ) ^ (D * r) * (ir.factorial : ℝ) * 4 ^ (D * r)) * (N : ℝ) *
            ((Ω₀ : ℝ) * ((Ω₀ : ℝ) ^ (D * r) * ((κ' / 5) / K_err))) :=
          mul_lt_mul_of_pos_left hsum_lt hpref_pos
      _ = (κ' / 5) * (N : ℝ) := by
          dsimp [K_err] at *
          have hK_ne : ((D : ℝ) ^ (D * r) * (ir.factorial : ℝ) * 4 ^ (D * r) *
              (Ω₀ : ℝ) * (Ω₀ : ℝ) ^ (D * r)) ≠ 0 := hK_err_pos.ne'
          field_simp [hK_ne]
  -- Step 5: Fiber bound on `A' \ X_nv`, averaging over `Fintype.piFinset P.sets`, and AM–GM.
  have hpt_nv : ∀ nv ∈ Fintype.piFinset P.sets,
      (#A' : ℝ) / (N : ℝ) <
        (∏ j : Fin r, (#(W (nv j)) : ℝ)) / (N : ℝ) ^ r + 2 * κ' / 5 := fun nv hnv ↦ by
    let X : Finset (ZMod N) := Finset.univ.filter fun x ↦
      ∀ j : Fin r, (c (nv j) : ZMod N) * x ^ exps j ∈ W (nv j)
    have hX_sum : (#X : ℝ) = ∑ x : ZMod N,
        ∏ j : Fin r, if (c (nv j) : ZMod N) * x ^ exps j ∈ W (nv j) then (1 : ℝ) else 0 := by
      have hpt : ∀ x : ZMod N,
          (∏ j : Fin r, if (c (nv j) : ZMod N) * x ^ exps j ∈ W (nv j) then (1 : ℝ) else 0) =
            if x ∈ X then (1 : ℝ) else 0 := fun x ↦ by
        by_cases hx : x ∈ X
        · have hx' : ∀ j : Fin r, (c (nv j) : ZMod N) * x ^ exps j ∈ W (nv j) :=
            (Finset.mem_filter.mp hx).2
          simp [hx, hx']
        · have hx' : ¬ ∀ j : Fin r, (c (nv j) : ZMod N) * x ^ exps j ∈ W (nv j) :=
            fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
          push Not at hx'
          obtain ⟨j₀, hj₀⟩ := hx'
          simp only [hx, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcor := cor5_4_equidistribution_wrappers p m hp_prime hp_inj hm hN hr hexps_pos
      hexps_mono hir_lt_p D hD_ge1 (fun j ↦ W (nv j)) (fun j ↦ hW_wrap (nv j))
      (fun j ↦ hτ_ge_D (nv j)) (fun j ↦ hd_le_D (nv j)) (fun j ↦ c (nv j))
    rw [← hX_sum] at hcor
    have hX_ub : (#X : ℝ) <
        (∏ j : Fin r, (#(W (nv j)) : ℝ)) / (N : ℝ) ^ (r - 1) + (κ' / 5) * (N : ℝ) := by
      have h1 : (#X : ℝ) - (∏ j : Fin r, (#(W (nv j)) : ℝ)) / (N : ℝ) ^ (r - 1) ≤
          ((D : ℝ) ^ (D * r) * (ir.factorial : ℝ) * 4 ^ (D * r)) * (N : ℝ) *
            ∑ v : Fin t, (Real.log ((p v ^ m v : ℕ) : ℝ)) ^ (D * r) /
              (p v : ℝ) ^ ((ir : ℝ)⁻¹) := (le_abs_self _).trans hcor
      linarith only [h1, hcor5_4_err]
    have hA'_sdiff : A' \ X ⊆ Finset.univ.biUnion fun j : Fin r ↦
        A'.filter fun a ↦ (c (nv j) : ZMod N) * a ^ exps j ∈ Y (nv j) := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      have hnotX : ¬ ∀ j : Fin r, (c (nv j) : ZMod N) * a ^ exps j ∈ W (nv j) :=
        fun h ↦ ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
      push Not at hnotX
      obtain ⟨j, hj⟩ := hnotX
      have hblk : P.blockOf (nv j) = j := P.blockOf_eq_iff.mpr ((Fintype.mem_piFinset.mp hnv) j)
      have hmem_An : (c (nv j) : ZMod N) * a ^ exps j ∈ An (nv j) := by
        dsimp [An]
        rw [hblk]
        exact Finset.mem_image.mpr ⟨a, ha.1, rfl⟩
      have hmem_Y : (c (nv j) : ZMod N) * a ^ exps j ∈ Y (nv j) := by
        by_contra hnotY
        exact hj (hAY (nv j) (Finset.mem_sdiff.mpr ⟨hmem_An, hnotY⟩))
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨ha.1, hmem_Y⟩⟩
    have hsdiff_card : (#(A' \ X) : ℝ) < (κ' / 5) * (N : ℝ) := by
      have hnat : #(A' \ X) ≤ ∑ j : Fin r, ir ^ Ω₀ * #(Y (nv j)) := by
        refine (Finset.card_le_card hA'_sdiff).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpow_le : (exps j) ^ t ≤ ir ^ Ω₀ :=
          (Nat.pow_le_pow_left (hexps_le_ir j) t).trans (Nat.pow_le_pow_right hir_ge1 ht_le_Ω₀)
        exact (card_filter_unit_mul_pow_mem_le p m hp_prime hp_inj hp_ne2 hN A' hA'_unit
          (hexps_ge1 j) (c (nv j)) (Y (nv j))).trans (Nat.mul_le_mul_right _ hpow_le)
      have hR1 : (#(A' \ X) : ℝ) ≤
          ∑ j : Fin r, ((ir ^ Ω₀ : ℕ) : ℝ) * (C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * (N : ℝ)) := by
        calc (#(A' \ X) : ℝ) ≤ ∑ j : Fin r, ((ir ^ Ω₀ : ℕ) : ℝ) * (#(Y (nv j)) : ℝ) := by
              exact_mod_cast hnat
          _ ≤ ∑ j : Fin r, ((ir ^ Ω₀ : ℕ) : ℝ) * (C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * (N : ℝ)) := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ hirΩ_pos.le
              have hy := hY_le (nv j)
              rwa [ZMod.card] at hy
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hR1
      have hR2 : (r : ℝ) * (((ir ^ Ω₀ : ℕ) : ℝ) * (C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * (N : ℝ))) =
          ((r : ℝ) * ((ir ^ Ω₀ : ℕ) : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹)) * (N : ℝ) := by ring
      rw [hR2] at hR1
      exact hR1.trans_lt (mul_lt_mul_of_pos_right hε₀_a3 hN_pos)
    have hA'_le_X : (#A' : ℝ) ≤ (#X : ℝ) + (#(A' \ X) : ℝ) := by
      have hsub : A' ⊆ X ∪ (A' \ X) := fun a ha ↦ by
        by_cases hx : a ∈ X
        · exact Finset.mem_union_left _ hx
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hx⟩)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hA'_lt : (#A' : ℝ) <
        (∏ j : Fin r, (#(W (nv j)) : ℝ)) / (N : ℝ) ^ (r - 1) + (2 * κ' / 5) * (N : ℝ) := by
      linarith only [hA'_le_X, hX_ub, hsdiff_card]
    have hdiv := div_lt_div_of_pos_right hA'_lt hN_pos
    rw [add_div, mul_div_cancel_right₀ _ hN_pos.ne', div_div] at hdiv
    have hNpow : (N : ℝ) ^ (r - 1) * (N : ℝ) = (N : ℝ) ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    rwa [hNpow] at hdiv
  let P_prod : ℝ := ∏ j : Fin r, (P.sizes j : ℝ)
  have hP_prod_pos : 0 < P_prod :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (P.one_le_sizes j)
  have hpi_card : #(Fintype.piFinset P.sets) = ∏ j : Fin r, P.sizes j := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun j _ ↦ P.card_eq j
  have hpi_ne : (Fintype.piFinset P.sets).Nonempty := by
    rw [← Finset.card_pos, hpi_card]
    exact Finset.prod_pos fun j _ ↦ P.one_le_sizes j
  have havg_lt : (#A' : ℝ) / (N : ℝ) <
      (P_prod)⁻¹ * (∑ nv ∈ Fintype.piFinset P.sets,
        (∏ j : Fin r, (#(W (nv j)) : ℝ)) / (N : ℝ) ^ r) + 2 * κ' / 5 := by
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hpi_ne hpt_nv
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      at hsum_lt
    have hcardR : (#(Fintype.piFinset P.sets) : ℝ) = P_prod := by
      rw [hpi_card]; exact Nat.cast_prod _ _
    rw [hcardR] at hsum_lt
    have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hP_prod_pos)
    rw [← mul_assoc, inv_mul_cancel₀ hP_prod_pos.ne', one_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hP_prod_pos.ne', one_mul] at hmul
    exact hmul
  have hsum_prod := avg_prod_wrapper_card_le hr hN_pos P hκ'_pos hκ'_le_r
    (fun n ↦ (#(W n) : ℝ)) (fun _ ↦ Nat.cast_nonneg _) hW_sum.le
  have hA'_ratio :
      (∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + 9 / 10 * κ' ≤ (#A' : ℝ) / (N : ℝ) :=
    (le_div_iff₀ hN_pos).mpr hA'_dense
  linarith only [havg_lt, hsum_prod, hA'_ratio, hκ'_pos]

/-- **Corollary 1.5**: dense Waring-type equations over finite cyclic rings
`ZMod N` with rough composite moduli `N = ∏ u, p u ^ m u` (`t, m u ≤ Ω`, `p u ≥ R`). Any subset
`A ⊆ ZMod N` of density at least `1 / s + κ` contains at least `ε * N ^ (s - 1)` solutions to
`c_1 x_1^k + ... + c_s x_s^k = u`. -/
theorem cor1_5_dense_waring_cyclic_ring
    {s k : ℕ} (hs : 3 ≤ s) (hk : 1 ≤ k) {κ Ω : ℝ} (hκ : 0 < κ) (hΩ : 1 ≤ Ω) :
    ∃ (ε₀ : ℝ) (R : ℕ), 0 < ε₀ ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ {t : ℕ} (p m : Fin t → ℕ),
          (∀ u : Fin t, (p u).Prime) →
          Function.Injective p →
          (∀ u : Fin t, 1 ≤ m u) →
          (t : ℝ) ≤ Ω →
          (∀ u : Fin t, (m u : ℝ) ≤ Ω) →
          (∀ u : Fin t, R ≤ p u) →
          ∀ {N : ℕ} [NeZero N], N = ∏ u : Fin t, p u ^ m u →
            ∀ (u : ZMod N) (c : Fin s → (ZMod N)ˣ) (A : Finset (ZMod N)),
              ((1 / (s : ℝ)) + κ) * (N : ℝ) ≤ (#A : ℝ) →
              ε * (N : ℝ) ^ (s - 1) ≤
                (#((Fintype.piFinset fun _ : Fin s ↦ A).filter
                  fun x : Fin s → ZMod N ↦
                    (∑ n : Fin s, (c n : ZMod N) * x n ^ k) = u) : ℝ) := by
  have hs1 : 1 ≤ s := by omega
  let P : IntervalPartition 1 s := IntervalPartition.single hs1
  have hexps_mono : StrictMono (fun _ : Fin 1 ↦ k) :=
    fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne
  obtain ⟨ε₀, R, hε₀_pos, hthm⟩ :=
    thm1_4_dense_fermat_cyclic_ring (r := 1) (s := s) le_rfl hs P (fun _ ↦ k) hk hexps_mono hκ hΩ
  refine ⟨ε₀, R, hε₀_pos, fun ε hε0 hε_le t p m hp_prime hp_inj hm htΩ hmΩ hpR N _ hN u c A hA ↦ ?_⟩
  have hA' : ((∏ j : Fin 1, (1 : ℝ) / (((1 : ℕ) : ℝ) * (P.sizes j : ℝ))) + κ) * (N : ℝ) ≤
      (#A : ℝ) := by
    simpa [P] using hA
  have hsol := hthm ε hε0 hε_le p m hp_prime hp_inj hm htΩ hmΩ hpR hN u c A hA'
  rwa [fermatSolCount_single_eq hs1 k (fun n ↦ (c n : ZMod N)) u A] at hsol

end Papers.arxiv_2601_00135
