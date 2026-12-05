module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vencislav Popov, "$m$-Bell and $m$-Stirling
   numbers: Iterated binomial transforms, hyper-Bessel functions, and moments of the
   Conway--Maxwell--Poisson distribution", arXiv:2608.12011, https://arxiv.org/abs/2608.12011.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2608_12011.DualsAndFactorials
public import Papers.arxiv_2608_12011.RestrictedPermutations

import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Odd-Order Permutations and Row Sums of the Bessel--Stirling Triangle of the First Kind

This module formalizes the odd-order permutation enumeration theorem (`A000246`) and its
comparison with parity-admissible permutations from Vencislav Popov's preprint
(`arXiv:2608.12011`), under standard Lean axioms.

## Main definitions

* `skipTwoEmb`, `embedSkipTwo`, `threeCycleSkipTwo`, and `oddOrderPermSuccEquiv`: the structural
  decomposition splitting odd-order permutations on `Fin (m + 2)` according to whether
  `Fin.last (m + 1)` is fixed (`Fin (m + 1)`) or lies in a nontrivial odd cycle of length `≥ 3`
  (contracted to `Fin m` together with the choice of successor and predecessor).
* `oddLogSeries` and `oddOrderEgfSeries`: the formal power series
  $\sum_{d\text{ odd}} X^d / d$ and $\sum_{n \ge 0} a_n X^n / n!$ in `PowerSeries ℚ`, where
  `a_n` counts odd-order permutations of `Fin n`.

## Main results

* `odd_orderOf_iff_forall_mem_cycleType` and `odd_orderOf_iff_forall_odd_orbit`: equivalence
  between `Odd (orderOf π)`, all cycle lengths in `π.cycleType` being odd, and all `π.SameCycle`
  orbits having odd cardinality.
* `card_oddOrderPerm_zero`, `card_oddOrderPerm_one`, `card_oddOrderPerm_recurrence`, and
  `card_oddOrderPerm_eq_prod`: base cases, the recurrence
  `a (n + 1) = a n + n * (n - 1) * a (n - 1)` for `1 ≤ n`, and the closed product formula
  `∏ j < n, (2 * (j / 2) + 1)`.
* `sum_mStirlingFirst_two_eq_card_oddOrderPerm` and
  `sum_mStirlingFirst_two_eq_card_oddOrderPermIcc`: identity between the row sums of
  `mStirlingFirst 2` and the number of odd-order permutations on `Fin n` and `Finset.Icc 1 n`.
* `one_sub_X_sq_mul_derivative_oddLogSeries`, `one_sub_X_sq_mul_derivative_oddOrderEgfSeries`,
  `oddOrderEgfSeries_eq_exp_subst_oddLogSeries`, and `one_sub_X_mul_oddOrderEgfSeries_sq`:
  formal e.g.f. proof `A(X) = exp (∑_{d odd} X^d / d)` and `(1 - X) * A(X)^2 = 1 + X`.
* `card_oddOrderPerm_eval_table`, `oddOrder_ne_isParityAdmissiblePerm_four`, and
  `oddOrderPerm_five_cycle_breakdown`: verification of `A000246` for `n ≤ 9`, separation between
  odd-order and parity-admissible permutations at `n = 4`, and the `n = 5` cycle-count mismatch
  `(24, 20, 1)` vs `(16, 20, 8, 1)`.

## Source correspondence

* Section 6.4 (`prop-a000246` and the `n = 5` non-refinement remark).
* Section 9.2 (non-coincidence of the `9`-element sets for `n = 4`).
-/

public section

namespace Papers.arxiv_2608_12011

open Equiv Finset Nat PowerSeries

/-! ### Cycle and orbit characterizations of odd order -/

section CycleAndOrbit

private lemma odd_of_dvd_of_odd {a b : ℕ} (hdvd : a ∣ b) (hb : Odd b) : Odd a := by
  by_contra hnot
  have hev : Even a := Nat.not_odd_iff_even.mp hnot
  have h2b : 2 ∣ b := (even_iff_two_dvd.mp hev).trans hdvd
  exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr h2b)

private lemma multiset_lcm_odd_of_forall_odd (s : Multiset ℕ) (hs : ∀ c ∈ s, Odd c) :
    Odd s.lcm := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.lcm_cons]
    have ha : Odd a := hs a (Multiset.mem_cons_self a s)
    have hs' : Odd s.lcm := ih fun c hc ↦ hs c (Multiset.mem_cons_of_mem hc)
    exact odd_of_dvd_of_odd
      (_root_.lcm_dvd (dvd_mul_right a s.lcm) (dvd_mul_left s.lcm a)) (ha.mul hs')

/-- A permutation of a finite type has odd order if and only if every cycle length in `π.cycleType`
is odd. -/
theorem odd_orderOf_iff_forall_mem_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    Odd (orderOf π) ↔ ∀ c ∈ π.cycleType, Odd c := by
  constructor
  · intro h c hc
    exact odd_of_dvd_of_odd (Equiv.Perm.dvd_of_mem_cycleType hc) h
  · intro h
    rw [← Equiv.Perm.lcm_cycleType]
    exact multiset_lcm_odd_of_forall_odd π.cycleType h

private def fixedOrbitEquivUnit {α : Type*} (π : Equiv.Perm α) {x : α} (hx : π x = x) :
    { y : α // π.SameCycle x y } ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨x, Equiv.Perm.SameCycle.refl π x⟩
  left_inv y := Subtype.ext (y.2.eq_of_left hx)
  right_inv _ := rfl

private lemma card_orbit_of_fixed {α : Type*} (π : Equiv.Perm α) {x : α} (hx : π x = x) :
    Nat.card { y : α // π.SameCycle x y } = 1 := by
  rw [Nat.card_congr (fixedOrbitEquivUnit π hx), Nat.card_eq_fintype_card, Fintype.card_unit]

private noncomputable def nonfixedOrbitEquivSupport {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {x : α} (hx : π x ≠ x) :
    { y : α // π.SameCycle x y } ≃ (π.cycleOf x).support where
  toFun y := ⟨y.1, (Equiv.Perm.mem_support_cycleOf_iff' hx).mpr y.2⟩
  invFun y := ⟨y.1, (Equiv.Perm.mem_support_cycleOf_iff' hx).mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_orbit_of_nonfixed {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    {x : α} (hx : π x ≠ x) :
    Nat.card { y : α // π.SameCycle x y } = (π.cycleOf x).support.card := by
  rw [Nat.card_congr (nonfixedOrbitEquivSupport π hx), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A permutation of a finite type has odd order if and only if every `π.SameCycle` orbit has odd
cardinality. -/
theorem odd_orderOf_iff_forall_odd_orbit {α : Type*} [Finite α] (π : Equiv.Perm α) :
    Odd (orderOf π) ↔ ∀ x : α, Odd (Nat.card { y : α // π.SameCycle x y }) := by
  let _ : Fintype α := Fintype.ofFinite α
  classical
  rw [odd_orderOf_iff_forall_mem_cycleType]
  constructor
  · intro h x
    by_cases hx : π x = x
    · rw [card_orbit_of_fixed π hx]
      exact odd_one
    · rw [card_orbit_of_nonfixed π hx]
      refine h _ ?_
      rw [Equiv.Perm.cycleType_def, Multiset.mem_map]
      refine ⟨π.cycleOf x, ?_, rfl⟩
      rw [← Finset.mem_def, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff, Equiv.Perm.mem_support]
      exact hx
  · intro h c hc
    rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hc
    obtain ⟨f, hf, rfl⟩ := hc
    have hfin : f ∈ π.cycleFactorsFinset := Finset.mem_def.mpr hf
    have hcyc : f.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hfin).1
    obtain ⟨x, hx⟩ := hcyc.nonempty_support
    have hxsup : x ∈ π.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hfin hx
    have hxne : π x ≠ x := Equiv.Perm.mem_support.mp hxsup
    have hf_eq : f = π.cycleOf x := Equiv.Perm.cycle_is_cycleOf hx hfin
    have hx_odd := h x
    rw [card_orbit_of_nonfixed π hxne] at hx_odd
    simpa [hf_eq] using hx_odd

end CycleAndOrbit

/-! ### Recursive decomposition and cardinality of odd-order permutations -/

section OddOrderRecursion

/-- Embedding `Fin n` into `Fin (n + 1)` via `embedLast` preserves `Odd (orderOf _)`. -/
theorem odd_orderOf_embedLast_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Odd (orderOf (embedLast τ)) ↔ Odd (orderOf τ) := by
  rw [orderOf_injective embedLast embedLast_injective τ]

/-- Embedding `Fin m ↪ Fin (m + 2)` skipping both `Fin.last (m + 1)` and `b.castSucc`. -/
@[expose] def skipTwoEmb {m : ℕ} (b : Fin (m + 1)) : Fin m ↪ Fin (m + 2) where
  toFun y := (b.succAbove y).castSucc
  inj' _ _ h := Fin.succAbove_right_injective (Fin.castSucc_inj.mp h)

@[simp]
theorem skipTwoEmb_apply {m : ℕ} (b : Fin (m + 1)) (y : Fin m) :
    skipTwoEmb b y = (b.succAbove y).castSucc := rfl

theorem skipTwoEmb_ne_last {m : ℕ} (b : Fin (m + 1)) (y : Fin m) :
    skipTwoEmb b y ≠ Fin.last (m + 1) :=
  Fin.castSucc_ne_last _

theorem skipTwoEmb_ne_castSucc_self {m : ℕ} (b : Fin (m + 1)) (y : Fin m) :
    skipTwoEmb b y ≠ b.castSucc := by
  intro h
  exact Fin.succAbove_ne b y (Fin.castSucc_inj.mp h)

/-- Monoid embedding `Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 2))` acting on the image of
`skipTwoEmb b` and fixing `Fin.last (m + 1)` and `b.castSucc`. -/
@[expose] noncomputable def embedSkipTwo {m : ℕ} (b : Fin (m + 1)) :
    Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 2)) :=
  Equiv.Perm.viaEmbeddingHom (skipTwoEmb b)

theorem embedSkipTwo_apply_emb {m : ℕ} (b : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (y : Fin m) :
    embedSkipTwo b τ (skipTwoEmb b y) = skipTwoEmb b (τ y) :=
  Equiv.Perm.viaEmbedding_apply τ (skipTwoEmb b) y

@[simp]
theorem embedSkipTwo_apply_last {m : ℕ} (b : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    embedSkipTwo b τ (Fin.last (m + 1)) = Fin.last (m + 1) := by
  refine Equiv.Perm.viaEmbedding_apply_of_notMem τ (skipTwoEmb b) _ ?_
  rintro ⟨y, hy⟩
  exact skipTwoEmb_ne_last b y hy

@[simp]
theorem embedSkipTwo_apply_castSucc {m : ℕ} (b : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    embedSkipTwo b τ b.castSucc = b.castSucc := by
  refine Equiv.Perm.viaEmbedding_apply_of_notMem τ (skipTwoEmb b) _ ?_
  rintro ⟨y, hy⟩
  exact skipTwoEmb_ne_castSucc_self b y hy

/-- The 3-cycle `(skipTwoEmb b a₀, Fin.last (m + 1), b.castSucc)` in `Equiv.Perm (Fin (m + 2))`. -/
@[expose] def threeCycleSkipTwo {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m) :
    Equiv.Perm (Fin (m + 2)) :=
  Equiv.swap (Fin.last (m + 1)) (skipTwoEmb b a₀) * Equiv.swap (Fin.last (m + 1)) b.castSucc

theorem threeCycleSkipTwo_apply_emb_self {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m) :
    threeCycleSkipTwo b a₀ (skipTwoEmb b a₀) = Fin.last (m + 1) := by
  have h1 : skipTwoEmb b a₀ ≠ Fin.last (m + 1) := skipTwoEmb_ne_last b a₀
  have h2 : skipTwoEmb b a₀ ≠ b.castSucc := skipTwoEmb_ne_castSucc_self b a₀
  rw [threeCycleSkipTwo, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_right]

@[simp]
theorem threeCycleSkipTwo_apply_last {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m) :
    threeCycleSkipTwo b a₀ (Fin.last (m + 1)) = b.castSucc := by
  have h1 : b.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last b
  have h2 : b.castSucc ≠ skipTwoEmb b a₀ := (skipTwoEmb_ne_castSucc_self b a₀).symm
  rw [threeCycleSkipTwo, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne h1 h2]

@[simp]
theorem threeCycleSkipTwo_apply_castSucc {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m) :
    threeCycleSkipTwo b a₀ b.castSucc = skipTwoEmb b a₀ := by
  rw [threeCycleSkipTwo, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]

theorem threeCycleSkipTwo_apply_emb_of_ne {m : ℕ} (b : Fin (m + 1)) {a₀ y : Fin m}
    (hya : y ≠ a₀) :
    threeCycleSkipTwo b a₀ (skipTwoEmb b y) = skipTwoEmb b y := by
  have h1 : skipTwoEmb b y ≠ Fin.last (m + 1) := skipTwoEmb_ne_last b y
  have h2 : skipTwoEmb b y ≠ b.castSucc := skipTwoEmb_ne_castSucc_self b y
  have h3 : skipTwoEmb b y ≠ skipTwoEmb b a₀ := (skipTwoEmb b).injective.ne hya
  rw [threeCycleSkipTwo, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne h1 h3]

@[simp]
theorem threeCycleSkipTwo_inv_last {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m) :
    (threeCycleSkipTwo b a₀)⁻¹ (Fin.last (m + 1)) = skipTwoEmb b a₀ :=
  (threeCycleSkipTwo b a₀).symm_apply_eq.mpr (threeCycleSkipTwo_apply_emb_self b a₀).symm

@[simp]
theorem threeCycleSkipTwo_inv_castSucc {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m) :
    (threeCycleSkipTwo b a₀)⁻¹ b.castSucc = Fin.last (m + 1) :=
  (threeCycleSkipTwo b a₀).symm_apply_eq.mpr (threeCycleSkipTwo_apply_last b a₀).symm

theorem threeCycleSkipTwo_inv_emb_self {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m) :
    (threeCycleSkipTwo b a₀)⁻¹ (skipTwoEmb b a₀) = b.castSucc :=
  (threeCycleSkipTwo b a₀).symm_apply_eq.mpr (threeCycleSkipTwo_apply_castSucc b a₀).symm

private lemma skipTwo_apply_emb_self {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    (τ : Equiv.Perm (Fin m)) :
    (embedSkipTwo b τ * threeCycleSkipTwo b a₀) (skipTwoEmb b a₀) = Fin.last (m + 1) := by
  rw [Equiv.Perm.mul_apply, threeCycleSkipTwo_apply_emb_self, embedSkipTwo_apply_last]

private lemma skipTwo_apply_last {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    (τ : Equiv.Perm (Fin m)) :
    (embedSkipTwo b τ * threeCycleSkipTwo b a₀) (Fin.last (m + 1)) = b.castSucc := by
  rw [Equiv.Perm.mul_apply, threeCycleSkipTwo_apply_last, embedSkipTwo_apply_castSucc]

private lemma skipTwo_apply_castSucc {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    (τ : Equiv.Perm (Fin m)) :
    (embedSkipTwo b τ * threeCycleSkipTwo b a₀) b.castSucc = skipTwoEmb b (τ a₀) := by
  rw [Equiv.Perm.mul_apply, threeCycleSkipTwo_apply_castSucc, embedSkipTwo_apply_emb]

private lemma skipTwo_apply_emb_of_ne {m : ℕ} (b : Fin (m + 1)) {a₀ y : Fin m}
    (τ : Equiv.Perm (Fin m)) (hya : y ≠ a₀) :
    (embedSkipTwo b τ * threeCycleSkipTwo b a₀) (skipTwoEmb b y) = skipTwoEmb b (τ y) := by
  rw [Equiv.Perm.mul_apply, threeCycleSkipTwo_apply_emb_of_ne b hya, embedSkipTwo_apply_emb]

private noncomputable def skipTwoProj {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m) :
    Fin (m + 2) → Fin m :=
  Fin.lastCases a₀ fun c ↦
    if h : c = b then a₀ else Classical.choose (Fin.exists_succAbove_eq h)

@[simp]
private lemma skipTwoProj_last {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m) :
    skipTwoProj b a₀ (Fin.last (m + 1)) = a₀ := by
  simp [skipTwoProj]

@[simp]
private lemma skipTwoProj_castSucc_self {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m) :
    skipTwoProj b a₀ b.castSucc = a₀ := by
  simp [skipTwoProj]

private lemma skipTwoProj_emb {m : ℕ} (b : Fin (m + 1)) (a₀ y : Fin m) :
    skipTwoProj b a₀ (skipTwoEmb b y) = y := by
  simp only [skipTwoEmb_apply, skipTwoProj, Fin.lastCases_castSucc]
  have hne : b.succAbove y ≠ b := Fin.succAbove_ne b y
  rw [dite_eq_right hne]
  exact Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))

private lemma skipTwoEmb_skipTwoProj_of_ne {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    {w : Fin (m + 2)} (hlast : w ≠ Fin.last (m + 1)) (hb : w ≠ b.castSucc) :
    skipTwoEmb b (skipTwoProj b a₀ w) = w := by
  obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
  have hcb : c ≠ b := fun h ↦ hb (by rw [h])
  obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hcb
  exact congrArg (skipTwoEmb b) (skipTwoProj_emb b a₀ u)

private lemma mem_skipTwoCases {m : ℕ} (b : Fin (m + 1)) (w : Fin (m + 2)) :
    w = Fin.last (m + 1) ∨ w = b.castSucc ∨ ∃ u : Fin m, w = skipTwoEmb b u := by
  induction w using Fin.lastCases with
  | last => exact Or.inl rfl
  | cast c =>
    by_cases hcb : c = b
    · subst hcb; exact Or.inr (Or.inl rfl)
    · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hcb
      exact Or.inr (Or.inr ⟨u, by simp [hu]⟩)

private lemma sameCycle_skipTwo_step {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    (τ : Equiv.Perm (Fin m)) (x : Fin m) :
    (embedSkipTwo b τ * threeCycleSkipTwo b a₀).SameCycle (skipTwoEmb b x)
      (skipTwoEmb b (τ x)) := by
  let σ := embedSkipTwo b τ * threeCycleSkipTwo b a₀
  by_cases hxa : x = a₀
  · subst hxa
    have h1 : σ (skipTwoEmb b x) = Fin.last (m + 1) := skipTwo_apply_emb_self b x τ
    have h2 : σ (Fin.last (m + 1)) = b.castSucc := skipTwo_apply_last b x τ
    have h3 : σ b.castSucc = skipTwoEmb b (τ x) := skipTwo_apply_castSucc b x τ
    refine ⟨3, ?_⟩
    change (σ * (σ * σ)) (skipTwoEmb b x) = skipTwoEmb b (τ x)
    rw [Equiv.Perm.mul_apply σ (σ * σ), Equiv.Perm.mul_apply σ σ, h1, h2, h3]
  · refine ⟨1, ?_⟩
    simpa [σ] using skipTwo_apply_emb_of_ne b τ hxa

private lemma sameCycle_skipTwo_last {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    (τ : Equiv.Perm (Fin m)) :
    (embedSkipTwo b τ * threeCycleSkipTwo b a₀).SameCycle (skipTwoEmb b a₀)
      (Fin.last (m + 1)) :=
  ⟨1, by rw [zpow_one]; exact skipTwo_apply_emb_self b a₀ τ⟩

private lemma sameCycle_skipTwo_castSucc {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    (τ : Equiv.Perm (Fin m)) :
    (embedSkipTwo b τ * threeCycleSkipTwo b a₀).SameCycle (skipTwoEmb b a₀) b.castSucc :=
  (sameCycle_skipTwo_last b a₀ τ).trans
    ⟨1, by rw [zpow_one]; exact skipTwo_apply_last b a₀ τ⟩

private lemma sameCycle_skipTwo_iff {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    (τ : Equiv.Perm (Fin m)) (x y : Fin m) :
    (embedSkipTwo b τ * threeCycleSkipTwo b a₀).SameCycle (skipTwoEmb b x) (skipTwoEmb b y) ↔
      τ.SameCycle x y := by
  let σ := embedSkipTwo b τ * threeCycleSkipTwo b a₀
  constructor
  · intro h
    have hstep : ∀ z : Fin (m + 2),
        τ.SameCycle (skipTwoProj b a₀ z) (skipTwoProj b a₀ (σ z)) := by
      intro z
      rcases mem_skipTwoCases b z with rfl | rfl | ⟨u, rfl⟩
      · simp only [σ, skipTwo_apply_last, skipTwoProj_last, skipTwoProj_castSucc_self]; rfl
      · simp only [σ, skipTwo_apply_castSucc, skipTwoProj_castSucc_self, skipTwoProj_emb]
        exact ⟨1, by simp⟩
      · by_cases hua : u = a₀
        · subst hua
          simp only [σ, skipTwo_apply_emb_self, skipTwoProj_emb, skipTwoProj_last]; rfl
        · simp only [σ, skipTwo_apply_emb_of_ne b τ hua, skipTwoProj_emb]
          exact ⟨1, by simp⟩
    have hpow : ∀ k : ℕ, ∀ z : Fin (m + 2),
        τ.SameCycle (skipTwoProj b a₀ z) (skipTwoProj b a₀ ((σ ^ k) z)) := by
      intro k
      induction k with
      | zero => intro z; simp; rfl
      | succ k ih =>
        intro z
        rw [_root_.pow_succ', Equiv.Perm.mul_apply]
        exact (ih z).trans (hstep ((σ ^ k) z))
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hres := hpow k (skipTwoEmb b x)
    rw [hk, skipTwoProj_emb, skipTwoProj_emb] at hres
    exact hres
  · intro h
    have hpow : ∀ k : ℕ, ∀ z : Fin m,
        σ.SameCycle (skipTwoEmb b z) (skipTwoEmb b ((τ ^ k) z)) := by
      intro k
      induction k with
      | zero => intro z; simp; rfl
      | succ k ih =>
        intro z
        rw [_root_.pow_succ', Equiv.Perm.mul_apply]
        exact (ih z).trans (sameCycle_skipTwo_step b a₀ τ ((τ ^ k) z))
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← hk]
    exact hpow k x

private noncomputable def skipTwoNonAnchorOrbitEquiv {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    (τ : Equiv.Perm (Fin m)) {x : Fin m} (hxa : ¬ τ.SameCycle a₀ x) :
    { w : Fin (m + 2) //
        (embedSkipTwo b τ * threeCycleSkipTwo b a₀).SameCycle (skipTwoEmb b x) w } ≃
      { y : Fin m // τ.SameCycle x y } := by
  let σ := embedSkipTwo b τ * threeCycleSkipTwo b a₀
  have hnot_last : ¬ σ.SameCycle (skipTwoEmb b x) (Fin.last (m + 1)) := by
    intro h
    have h0 := h.trans (sameCycle_skipTwo_last b a₀ τ).symm
    exact hxa ((sameCycle_skipTwo_iff b a₀ τ x a₀).mp h0).symm
  have hnot_cast : ¬ σ.SameCycle (skipTwoEmb b x) b.castSucc := by
    intro h
    have h0 := h.trans (sameCycle_skipTwo_castSucc b a₀ τ).symm
    exact hxa ((sameCycle_skipTwo_iff b a₀ τ x a₀).mp h0).symm
  refine
    { toFun := fun ⟨w, hw⟩ ↦ ⟨skipTwoProj b a₀ w, ?_⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨skipTwoEmb b y, (sameCycle_skipTwo_iff b a₀ τ x y).mpr hy⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (skipTwoEmb_skipTwoProj_of_ne b a₀
        (fun h ↦ hnot_last (h ▸ hw)) (fun h ↦ hnot_cast (h ▸ hw)))
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (skipTwoProj_emb b a₀ y) }
  rcases mem_skipTwoCases b w with rfl | rfl | ⟨u, rfl⟩
  · exact absurd hw hnot_last
  · exact absurd hw hnot_cast
  · rw [skipTwoProj_emb]
    exact (sameCycle_skipTwo_iff b a₀ τ x u).mp hw

private noncomputable def skipTwoAnchorOrbitEquiv {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    (τ : Equiv.Perm (Fin m)) :
    { w : Fin (m + 2) //
        (embedSkipTwo b τ * threeCycleSkipTwo b a₀).SameCycle (skipTwoEmb b a₀) w } ≃
      { y : Fin m // τ.SameCycle a₀ y } ⊕ Bool := by
  let σ := embedSkipTwo b τ * threeCycleSkipTwo b a₀
  refine
    { toFun := fun ⟨w, hw⟩ ↦
        if hlast : w = Fin.last (m + 1) then Sum.inr false
        else if hb : w = b.castSucc then Sum.inr true
        else Sum.inl ⟨skipTwoProj b a₀ w, ?_⟩
      invFun := fun
        | Sum.inl ⟨y, hy⟩ => ⟨skipTwoEmb b y, (sameCycle_skipTwo_iff b a₀ τ a₀ y).mpr hy⟩
        | Sum.inr false => ⟨Fin.last (m + 1), sameCycle_skipTwo_last b a₀ τ⟩
        | Sum.inr true => ⟨b.castSucc, sameCycle_skipTwo_castSucc b a₀ τ⟩
      left_inv := fun ⟨w, _⟩ ↦ ?_
      right_inv := ?_ }
  · obtain ⟨u, rfl⟩ : ∃ u, w = skipTwoEmb b u := by
      rcases mem_skipTwoCases b w with h | h | h
      · exact absurd h hlast
      · exact absurd h hb
      · exact h
    rw [skipTwoProj_emb]
    exact (sameCycle_skipTwo_iff b a₀ τ a₀ u).mp hw
  · by_cases hlast : w = Fin.last (m + 1)
    · subst hlast; simp
    · by_cases hb : w = b.castSucc
      · subst hb; simp [hlast]
      · simp only [dite_eq_right hlast, dite_eq_right hb]
        exact Subtype.ext (skipTwoEmb_skipTwoProj_of_ne b a₀ hlast hb)
  · rintro (⟨y, _⟩ | (_ | _))
    · simp only [dite_eq_right (skipTwoEmb_ne_last b y),
        dite_eq_right (skipTwoEmb_ne_castSucc_self b y), skipTwoProj_emb]
    · simp
    · simp [Fin.castSucc_ne_last]

/-- Contraction along `(skipTwoEmb b a₀, Fin.last (m + 1), b.castSucc)` preserves odd order. -/
theorem odd_orderOf_skipTwo_iff {m : ℕ} (b : Fin (m + 1)) (a₀ : Fin m)
    (τ : Equiv.Perm (Fin m)) :
    Odd (orderOf (embedSkipTwo b τ * threeCycleSkipTwo b a₀)) ↔ Odd (orderOf τ) := by
  let σ := embedSkipTwo b τ * threeCycleSkipTwo b a₀
  rw [odd_orderOf_iff_forall_odd_orbit σ, odd_orderOf_iff_forall_odd_orbit τ]
  have horb_anchor :
      Nat.card { w : Fin (m + 2) // σ.SameCycle (skipTwoEmb b a₀) w } =
        Nat.card { y : Fin m // τ.SameCycle a₀ y } + 2 := by
    rw [Nat.card_congr (skipTwoAnchorOrbitEquiv b a₀ τ), Nat.card_sum,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  constructor
  · intro hσ x
    by_cases hxa : τ.SameCycle a₀ x
    · have hx : Odd (Nat.card { w : Fin (m + 2) // σ.SameCycle (skipTwoEmb b a₀) w }) :=
        hσ (skipTwoEmb b a₀)
      rw [horb_anchor] at hx
      have heq : { y : Fin m // τ.SameCycle x y } ≃ { y : Fin m // τ.SameCycle a₀ y } :=
        Equiv.subtypeEquivRight fun y ↦
          ⟨fun h ↦ hxa.trans h, fun h ↦ hxa.symm.trans h⟩
      rw [Nat.card_congr heq]
      exact (Nat.odd_add.mp hx).mpr (by decide : Even 2)
    · rw [← Nat.card_congr (skipTwoNonAnchorOrbitEquiv b a₀ τ hxa)]
      exact hσ (skipTwoEmb b x)
  · intro hτ w
    have hanchor_odd : Odd (Nat.card { w : Fin (m + 2) // σ.SameCycle (skipTwoEmb b a₀) w }) := by
      rw [horb_anchor]
      exact Nat.odd_add.mpr ⟨fun _ ↦ by decide, fun _ ↦ hτ a₀⟩
    rcases mem_skipTwoCases b w with rfl | rfl | ⟨x, rfl⟩
    · have heq : { u : Fin (m + 2) // σ.SameCycle (Fin.last (m + 1)) u } ≃
          { u : Fin (m + 2) // σ.SameCycle (skipTwoEmb b a₀) u } :=
        Equiv.subtypeEquivRight fun u ↦
          ⟨fun h ↦ (sameCycle_skipTwo_last b a₀ τ).trans h,
           fun h ↦ (sameCycle_skipTwo_last b a₀ τ).symm.trans h⟩
      rwa [Nat.card_congr heq]
    · have heq : { u : Fin (m + 2) // σ.SameCycle b.castSucc u } ≃
          { u : Fin (m + 2) // σ.SameCycle (skipTwoEmb b a₀) u } :=
        Equiv.subtypeEquivRight fun u ↦
          ⟨fun h ↦ (sameCycle_skipTwo_castSucc b a₀ τ).trans h,
           fun h ↦ (sameCycle_skipTwo_castSucc b a₀ τ).symm.trans h⟩
      rwa [Nat.card_congr heq]
    · by_cases hxa : τ.SameCycle a₀ x
      · have hsame : σ.SameCycle (skipTwoEmb b a₀) (skipTwoEmb b x) :=
          (sameCycle_skipTwo_iff b a₀ τ a₀ x).mpr hxa
        have heq : { u : Fin (m + 2) // σ.SameCycle (skipTwoEmb b x) u } ≃
            { u : Fin (m + 2) // σ.SameCycle (skipTwoEmb b a₀) u } :=
          Equiv.subtypeEquivRight fun u ↦ ⟨fun h ↦ hsame.trans h, fun h ↦ hsame.symm.trans h⟩
        rwa [Nat.card_congr heq]
      · rw [Nat.card_congr (skipTwoNonAnchorOrbitEquiv b a₀ τ hxa)]
        exact hτ x

private lemma perm_inv_apply_ne_apply_of_odd_orderOf {α : Type*}
    {σ : Equiv.Perm α} (hσ : Odd (orderOf σ)) {z : α} (hz : σ z ≠ z) :
    σ⁻¹ z ≠ σ z := by
  intro heq
  have h2 : σ (σ z) = z := by
    calc σ (σ z) = σ (σ⁻¹ z) := by rw [← heq]
      _ = z := σ.apply_symm_apply z
  have hpow : ∀ r : ℕ, (σ ^ (2 * r)) z = z := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [mul_add, mul_one, pow_add, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h2, ih]
  rcases hσ with ⟨r, hr⟩
  have hone : (σ ^ orderOf σ) z = z := by simp [pow_orderOf_eq_one]
  rw [hr, _root_.pow_succ', Equiv.Perm.mul_apply, hpow r] at hone
  exact hz hone

private noncomputable def skipTwoExtractB {m : ℕ} {σ : Equiv.Perm (Fin (m + 2))}
    (hne : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) : Fin (m + 1) :=
  (σ (Fin.last (m + 1))).castPred hne

private lemma skipTwoExtractB_castSucc {m : ℕ} {σ : Equiv.Perm (Fin (m + 2))}
    (hne : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    (skipTwoExtractB hne).castSucc = σ (Fin.last (m + 1)) :=
  Fin.castSucc_castPred _ _

private lemma skipTwoExtractA_ne {m : ℕ} {σ : Equiv.Perm (Fin (m + 2))}
    (hne : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    σ⁻¹ (Fin.last (m + 1)) ≠ Fin.last (m + 1) := by
  intro heq
  exact hne (σ.symm_apply_eq.mp heq).symm

private noncomputable def skipTwoExtractA0 {m : ℕ} {σ : Equiv.Perm (Fin (m + 2))}
    (hσ : Odd (orderOf σ)) (hne : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) : Fin m :=
  let b := skipTwoExtractB hne
  let a := (σ⁻¹ (Fin.last (m + 1))).castPred (skipTwoExtractA_ne hne)
  have hab : a ≠ b := by
    intro heq
    have hcast : a.castSucc = b.castSucc := congrArg Fin.castSucc heq
    rw [Fin.castSucc_castPred, skipTwoExtractB_castSucc] at hcast
    exact perm_inv_apply_ne_apply_of_odd_orderOf hσ hne hcast
  Classical.choose (Fin.exists_succAbove_eq hab)

private lemma skipTwoEmb_extract {m : ℕ} {σ : Equiv.Perm (Fin (m + 2))}
    (hσ : Odd (orderOf σ)) (hne : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    skipTwoEmb (skipTwoExtractB hne) (skipTwoExtractA0 hσ hne) = σ⁻¹ (Fin.last (m + 1)) := by
  let b := skipTwoExtractB hne
  let a := (σ⁻¹ (Fin.last (m + 1))).castPred (skipTwoExtractA_ne hne)
  have hab : a ≠ b := by
    intro heq
    have hcast : a.castSucc = b.castSucc := congrArg Fin.castSucc heq
    rw [Fin.castSucc_castPred, skipTwoExtractB_castSucc] at hcast
    exact perm_inv_apply_ne_apply_of_odd_orderOf hσ hne hcast
  have hspec : b.succAbove (skipTwoExtractA0 hσ hne) = a :=
    Classical.choose_spec (Fin.exists_succAbove_eq hab)
  rw [skipTwoEmb_apply, hspec, Fin.castSucc_castPred]

private noncomputable def extractSkipTwoPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : Odd (orderOf σ)) (hne : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    Equiv.Perm (Fin m) :=
  let b := skipTwoExtractB hne
  let a₀ := skipTwoExtractA0 hσ hne
  let σ₀ := σ * (threeCycleSkipTwo b a₀)⁻¹
  have hfix1 : σ₀ (Fin.last (m + 1)) = Fin.last (m + 1) := by
    dsimp only [σ₀, b, a₀]
    rw [Equiv.Perm.mul_apply, threeCycleSkipTwo_inv_last, skipTwoEmb_extract]
    simp
  have hfix2 : σ₀ b.castSucc = b.castSucc := by
    dsimp only [σ₀, b, a₀]
    rw [Equiv.Perm.mul_apply, threeCycleSkipTwo_inv_castSucc, skipTwoExtractB_castSucc]
  { toFun := fun y ↦ skipTwoProj b a₀ (σ₀ (skipTwoEmb b y))
    invFun := fun y ↦ skipTwoProj b a₀ (σ₀⁻¹ (skipTwoEmb b y))
    left_inv := fun y ↦ by
      dsimp only
      have h1 : σ₀ (skipTwoEmb b y) ≠ Fin.last (m + 1) := fun h ↦
        skipTwoEmb_ne_last b y (σ₀.injective (h.trans hfix1.symm))
      have h2 : σ₀ (skipTwoEmb b y) ≠ b.castSucc := fun h ↦
        skipTwoEmb_ne_castSucc_self b y (σ₀.injective (h.trans hfix2.symm))
      rw [skipTwoEmb_skipTwoProj_of_ne b a₀ h1 h2, ← Equiv.Perm.mul_apply, inv_mul_cancel,
        Equiv.Perm.coe_one, id_eq, skipTwoProj_emb]
    right_inv := fun y ↦ by
      dsimp only
      have hfix1' : σ₀⁻¹ (Fin.last (m + 1)) = Fin.last (m + 1) :=
        σ₀.symm_apply_eq.mpr hfix1.symm
      have hfix2' : σ₀⁻¹ b.castSucc = b.castSucc := σ₀.symm_apply_eq.mpr hfix2.symm
      have h1 : σ₀⁻¹ (skipTwoEmb b y) ≠ Fin.last (m + 1) := fun h ↦
        skipTwoEmb_ne_last b y (σ₀⁻¹.injective (h.trans hfix1'.symm))
      have h2 : σ₀⁻¹ (skipTwoEmb b y) ≠ b.castSucc := fun h ↦
        skipTwoEmb_ne_castSucc_self b y (σ₀⁻¹.injective (h.trans hfix2'.symm))
      rw [skipTwoEmb_skipTwoProj_of_ne b a₀ h1 h2, ← Equiv.Perm.mul_apply, mul_inv_cancel,
        Equiv.Perm.coe_one, id_eq, skipTwoProj_emb] }

private lemma extractSkipTwoPerm_apply {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : Odd (orderOf σ)) (hne : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) (y : Fin m) :
    extractSkipTwoPerm σ hσ hne y =
      skipTwoProj (skipTwoExtractB hne) (skipTwoExtractA0 hσ hne)
        ((σ * (threeCycleSkipTwo (skipTwoExtractB hne) (skipTwoExtractA0 hσ hne))⁻¹)
          (skipTwoEmb (skipTwoExtractB hne) y)) := rfl

private lemma embedSkipTwo_extractSkipTwoPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : Odd (orderOf σ)) (hne : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    embedSkipTwo (skipTwoExtractB hne) (extractSkipTwoPerm σ hσ hne) *
        threeCycleSkipTwo (skipTwoExtractB hne) (skipTwoExtractA0 hσ hne) = σ := by
  let b := skipTwoExtractB hne
  let a₀ := skipTwoExtractA0 hσ hne
  let σ₀ := σ * (threeCycleSkipTwo b a₀)⁻¹
  have hfix1 : σ₀ (Fin.last (m + 1)) = Fin.last (m + 1) := by
    dsimp only [σ₀, b, a₀]
    rw [Equiv.Perm.mul_apply, threeCycleSkipTwo_inv_last, skipTwoEmb_extract]
    simp
  have hfix2 : σ₀ b.castSucc = b.castSucc := by
    dsimp only [σ₀, b, a₀]
    rw [Equiv.Perm.mul_apply, threeCycleSkipTwo_inv_castSucc, skipTwoExtractB_castSucc]
  have hemb : embedSkipTwo b (extractSkipTwoPerm σ hσ hne) = σ₀ := by
    ext w
    rcases mem_skipTwoCases b w with rfl | rfl | ⟨y, rfl⟩
    · rw [embedSkipTwo_apply_last, hfix1]
    · rw [embedSkipTwo_apply_castSucc, hfix2]
    · rw [embedSkipTwo_apply_emb]
      dsimp only [extractSkipTwoPerm]
      have h1 : σ₀ (skipTwoEmb b y) ≠ Fin.last (m + 1) := fun h ↦
        skipTwoEmb_ne_last b y (σ₀.injective (h.trans hfix1.symm))
      have h2 : σ₀ (skipTwoEmb b y) ≠ b.castSucc := fun h ↦
        skipTwoEmb_ne_castSucc_self b y (σ₀.injective (h.trans hfix2.symm))
      exact congrArg Fin.val (skipTwoEmb_skipTwoProj_of_ne b a₀ h1 h2)
  rw [hemb]
  dsimp only [σ₀, b, a₀]
  exact mul_inv_cancel_right σ _

/-- Bijection splitting odd-order permutations of `Fin (m + 2)` into those fixing `Fin.last (m + 1)`
(odd-order permutations of `Fin (m + 1)`) and those with `Fin.last (m + 1)` in a cycle of length
`≥ 3` (`(b, a₀, τ)` with `b : Fin (m + 1)`, `a₀ : Fin m`, and `τ` of odd order on `Fin m`). -/
noncomputable def oddOrderPermSuccEquiv (m : ℕ) :
    { σ : Equiv.Perm (Fin (m + 2)) // Odd (orderOf σ) } ≃
      { τ : Equiv.Perm (Fin (m + 1)) // Odd (orderOf τ) } ⊕
        (Fin (m + 1) × Fin m × { τ : Equiv.Perm (Fin m) // Odd (orderOf τ) }) where
  toFun := fun ⟨σ, hσ⟩ ↦
    if hfix : σ (Fin.last (m + 1)) = Fin.last (m + 1) then
      have hemb : embedLast (deleteMax σ) = σ :=
        Equiv.Perm.ext fun x ↦ by simp [embedLast_deleteMax, hfix]
      Sum.inl ⟨deleteMax σ, (odd_orderOf_embedLast_iff (deleteMax σ)).mp (by rwa [hemb])⟩
    else
      let b := skipTwoExtractB hfix
      let a₀ := skipTwoExtractA0 hσ hfix
      let τ := extractSkipTwoPerm σ hσ hfix
      have hrec : embedSkipTwo b τ * threeCycleSkipTwo b a₀ = σ :=
        embedSkipTwo_extractSkipTwoPerm σ hσ hfix
      Sum.inr (b, a₀, ⟨τ, (odd_orderOf_skipTwo_iff b a₀ τ).mp (by rwa [hrec])⟩)
  invFun := fun
    | Sum.inl ⟨τ, hτ⟩ => ⟨embedLast τ, (odd_orderOf_embedLast_iff τ).mpr hτ⟩
    | Sum.inr (b, a₀, ⟨τ, hτ⟩) =>
      ⟨embedSkipTwo b τ * threeCycleSkipTwo b a₀, (odd_orderOf_skipTwo_iff b a₀ τ).mpr hτ⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ by
    dsimp only
    by_cases hfix : σ (Fin.last (m + 1)) = Fin.last (m + 1)
    · rw [dite_eq_left hfix]
      exact Subtype.ext (Equiv.Perm.ext fun x ↦ by simp [embedLast_deleteMax, hfix])
    · rw [dite_eq_right hfix]
      exact Subtype.ext (embedSkipTwo_extractSkipTwoPerm σ hσ hfix)
  right_inv := by
    rintro (⟨τ, hτ⟩ | ⟨b, a₀, ⟨τ, hτ⟩⟩)
    · dsimp only
      have hfix : (embedLast τ) (Fin.last (m + 1)) = Fin.last (m + 1) := embedLast_last τ
      rw [dite_eq_left hfix]
      exact congrArg Sum.inl (Subtype.ext (by simpa using deleteMax_insertMax τ none))
    · dsimp only
      let σ := embedSkipTwo b τ * threeCycleSkipTwo b a₀
      have hne : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1) := by
        rw [skipTwo_apply_last]
        exact Fin.castSucc_ne_last b
      rw [dite_eq_right hne]
      have hb : skipTwoExtractB hne = b := by
        refine Fin.castSucc_inj.mp ?_
        rw [skipTwoExtractB_castSucc]
        exact skipTwo_apply_last b a₀ τ
      have hσinv : σ⁻¹ (Fin.last (m + 1)) = skipTwoEmb b a₀ :=
        σ.symm_apply_eq.mpr (skipTwo_apply_emb_self b a₀ τ).symm
      have ha₀ : skipTwoExtractA0 ((odd_orderOf_skipTwo_iff b a₀ τ).mpr hτ) hne = a₀ := by
        have hex := skipTwoEmb_extract ((odd_orderOf_skipTwo_iff b a₀ τ).mpr hτ) hne
        change skipTwoEmb (skipTwoExtractB hne) _ = σ⁻¹ (Fin.last (m + 1)) at hex
        rw [hb, hσinv] at hex
        exact (skipTwoEmb b).injective hex
      have hτeq : extractSkipTwoPerm σ ((odd_orderOf_skipTwo_iff b a₀ τ).mpr hτ) hne = τ := by
        refine Equiv.Perm.ext fun y ↦ ?_
        rw [extractSkipTwoPerm_apply, hb, ha₀]
        simp only [σ, mul_inv_cancel_right, embedSkipTwo_apply_emb, skipTwoProj_emb]
      exact congrArg Sum.inr (Prod.ext hb (Prod.ext ha₀ (Subtype.ext hτeq)))

/-- There is a unique odd-order permutation on `Fin 0`. -/
theorem card_oddOrderPerm_zero :
    Fintype.card { π : Equiv.Perm (Fin 0) // Odd (orderOf π) } = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨1, by simp⟩, fun ⟨π, _⟩ ↦ Subtype.ext (Subsingleton.elim π 1)⟩

/-- There is a unique odd-order permutation on `Fin 1`. -/
theorem card_oddOrderPerm_one :
    Fintype.card { π : Equiv.Perm (Fin 1) // Odd (orderOf π) } = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨1, by simp⟩, fun ⟨π, _⟩ ↦ Subtype.ext (Subsingleton.elim π 1)⟩

/-- Two-step recurrence for the number of odd-order permutations of `Fin (m + 2)`. -/
theorem card_oddOrderPerm_succ_succ (m : ℕ) :
    Fintype.card { π : Equiv.Perm (Fin (m + 2)) // Odd (orderOf π) } =
      Fintype.card { π : Equiv.Perm (Fin (m + 1)) // Odd (orderOf π) } +
        (m + 1) * m * Fintype.card { π : Equiv.Perm (Fin m) // Odd (orderOf π) } := by
  classical
  rw [Fintype.card_congr (oddOrderPermSuccEquiv m), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]

/-- Odd-order permutation recurrence `a (n + 1) = a n + n * (n - 1) * a (n - 1)` for `1 ≤ n`. -/
theorem card_oddOrderPerm_recurrence {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card { π : Equiv.Perm (Fin (n + 1)) // Odd (orderOf π) } =
      Fintype.card { π : Equiv.Perm (Fin n) // Odd (orderOf π) } +
        n * (n - 1) * Fintype.card { π : Equiv.Perm (Fin (n - 1)) // Odd (orderOf π) } := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [Nat.succ_sub_one] using card_oddOrderPerm_succ_succ m

private lemma two_mul_div_two_step (m : ℕ) :
    (2 * ((m + 1) / 2) + 1) * (2 * (m / 2) + 1) =
      (2 * (m / 2) + 1) + (m + 1) * m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k + 1) / 2 = k := by omega
    rw [h1, h2]; ring
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]; ring

/-- Closed product formula for the number of odd-order permutations of `Fin n`:
`∏ j ∈ range n, (2 * (j / 2) + 1)`. -/
theorem card_oddOrderPerm_eq_prod (n : ℕ) :
    Fintype.card { π : Equiv.Perm (Fin n) // Odd (orderOf π) } =
      ∏ j ∈ Finset.range n, (2 * (j / 2) + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [card_oddOrderPerm_zero]
    · simp [card_oddOrderPerm_one]
    · rw [card_oddOrderPerm_succ_succ, ih (m + 1) (by omega), ih m (by omega),
        Finset.prod_range_succ _ (m + 1), Finset.prod_range_succ _ m,
        mul_assoc (∏ x ∈ Finset.range m, (2 * (x / 2) + 1)),
        mul_comm (2 * (m / 2) + 1), two_mul_div_two_step]
      ring

/-- Row sums of `mStirlingFirst 2` count odd-order permutations of `Fin n` (`prop-a000246`). -/
theorem sum_mStirlingFirst_two_eq_card_oddOrderPerm (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), mStirlingFirst 2 n k =
      Fintype.card { π : Equiv.Perm (Fin n) // Odd (orderOf π) } := by
  rw [sum_mStirlingFirst_two_eq_prod, card_oddOrderPerm_eq_prod]

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) (k : ℕ) :
    e.permCongr π ^ k = e.permCongr (π ^ k) := by
  induction k with
  | zero => exact Equiv.Perm.ext fun x ↦ by simp
  | succ k ih => rw [_root_.pow_succ, ih, _root_.pow_succ, Equiv.permCongr_mul]

/-- Equivalence between odd-order permutations on `Fin n` and on `{1, ..., n}`
(`Finset.Icc 1 n`). -/
theorem card_oddOrderPermIcc_eq_card_oddOrderPerm (n : ℕ) :
    Fintype.card { π : Equiv.Perm (Finset.Icc 1 n) // Odd (orderOf π) } =
      Fintype.card { π : Equiv.Perm (Fin n) // Odd (orderOf π) } := by
  classical
  let e := (finEquivIcc n).symm
  refine Fintype.card_congr (Equiv.subtypeEquiv e.permCongr fun π ↦ ?_)
  have h1 : e.permCongr 1 = 1 := Equiv.Perm.ext fun x ↦ by simp
  have hord : orderOf (e.permCongr π) = orderOf π := by
    refine orderOf_eq_orderOf_iff.mpr fun k ↦ ?_
    rw [permCongr_pow]
    constructor
    · intro hk
      exact e.permCongr.injective (hk.trans h1.symm)
    · intro hk
      rw [hk, h1]
  rw [hord]

/-- 1-based version of `prop-a000246` on `{1, ..., n}` (`Finset.Icc 1 n`). -/
theorem sum_mStirlingFirst_two_eq_card_oddOrderPermIcc (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), mStirlingFirst 2 n k =
      Fintype.card { π : Equiv.Perm (Finset.Icc 1 n) // Odd (orderOf π) } := by
  rw [sum_mStirlingFirst_two_eq_card_oddOrderPerm, card_oddOrderPermIcc_eq_card_oddOrderPerm]

end OddOrderRecursion

/-! ### Formal exponential generating function proof (`prop-a000246`) -/

section OddOrderEgf

/-- The odd-index logarithmic series $\sum_{d\text{ odd}} X^d / d$ in `PowerSeries ℚ`. -/
noncomputable def oddLogSeries : PowerSeries ℚ :=
  PowerSeries.mk fun d ↦ if Odd d then (d : ℚ)⁻¹ else 0

@[simp]
theorem coeff_oddLogSeries (d : ℕ) :
    PowerSeries.coeff d oddLogSeries = if Odd d then (d : ℚ)⁻¹ else 0 :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_oddLogSeries : PowerSeries.constantCoeff oddLogSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oddLogSeries]
  simp

theorem hasSubst_oddLogSeries : PowerSeries.HasSubst oddLogSeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_oddLogSeries

/-- Differential equation `(1 - X ^ 2) * d/dX (∑_{d odd} X^d / d) = 1` in `PowerSeries ℚ`. -/
theorem one_sub_X_sq_mul_derivative_oddLogSeries :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative oddLogSeries = 1 := by
  have hderiv : ∀ n : ℕ,
      PowerSeries.coeff n (PowerSeries.derivative oddLogSeries) =
        if Even n then (1 : ℚ) else 0 := by
    intro n
    rw [PowerSeries.coeff_derivative, coeff_oddLogSeries]
    by_cases hn : Even n
    · have hodd : Odd (n + 1) := hn.add_one
      rw [ite_eq_left hodd, ite_eq_left hn]
      have hne : (n + 1 : ℚ) ≠ 0 := Nat.cast_add_one_ne_zero n
      push_cast; field_simp
    · have hev : ¬ Odd (n + 1) := by
        rcases Nat.even_or_odd n with h | ⟨k, rfl⟩
        · exact absurd h hn
        · exact fun ⟨r, hr⟩ ↦ by omega
      rw [ite_eq_right hev, ite_eq_right hn, zero_mul]
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  rcases n with _ | _ | k
  · simp [hderiv 0]
  · simp [hderiv 1, PowerSeries.coeff_X_pow_mul']
  · have hmul :
        PowerSeries.coeff (k + 2)
          ((PowerSeries.X : PowerSeries ℚ) ^ 2 * PowerSeries.derivative oddLogSeries) =
            PowerSeries.coeff k (PowerSeries.derivative oddLogSeries) := by
      simp
    rw [hmul, hderiv (k + 2), hderiv k]
    have hev : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
    simp [hev]

/-- Formal exponential generating function $\sum_{n \ge 0} a_n X^n / n!$ of the odd-order
permutation counts in `PowerSeries ℚ`. -/
noncomputable def oddOrderEgfSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    (Fintype.card { π : Equiv.Perm (Fin n) // Odd (orderOf π) } : ℚ) / (n ! : ℚ)

@[simp]
theorem coeff_oddOrderEgfSeries (n : ℕ) :
    PowerSeries.coeff n oddOrderEgfSeries =
      (Fintype.card { π : Equiv.Perm (Fin n) // Odd (orderOf π) } : ℚ) / (n ! : ℚ) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_oddOrderEgfSeries : PowerSeries.constantCoeff oddOrderEgfSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oddOrderEgfSeries, card_oddOrderPerm_zero]
  simp

/-- The formal e.g.f. `oddOrderEgfSeries` satisfies `(1 - X ^ 2) * A' = A`. -/
theorem one_sub_X_sq_mul_derivative_oddOrderEgfSeries :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative oddOrderEgfSeries =
      oddOrderEgfSeries := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  rcases n with _ | _ | k
  · simp [PowerSeries.coeff_derivative, card_oddOrderPerm_zero, card_oddOrderPerm_one]
  · simp [PowerSeries.coeff_derivative, card_oddOrderPerm_one, card_oddOrderPerm_succ_succ 0,
      PowerSeries.coeff_X_pow_mul']
    norm_num
  · have hmul :
        PowerSeries.coeff (k + 2)
          ((PowerSeries.X : PowerSeries ℚ) ^ 2 * PowerSeries.derivative oddOrderEgfSeries) =
            PowerSeries.coeff k (PowerSeries.derivative oddOrderEgfSeries) := by
      simp
    rw [hmul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      coeff_oddOrderEgfSeries, coeff_oddOrderEgfSeries, coeff_oddOrderEgfSeries]
    have hrec := card_oddOrderPerm_succ_succ (k + 1)
    have hrecq :
        (Fintype.card { π : Equiv.Perm (Fin (k + 3)) // Odd (orderOf π) } : ℚ) =
          (Fintype.card { π : Equiv.Perm (Fin (k + 2)) // Odd (orderOf π) } : ℚ) +
            ((k : ℚ) + 2) * ((k : ℚ) + 1) *
              (Fintype.card { π : Equiv.Perm (Fin (k + 1)) // Odd (orderOf π) } : ℚ) := by
      exact_mod_cast hrec
    have hfac1 : ((k + 3)! : ℚ) = ((k : ℚ) + 3) * ((k + 2)! : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((k + 2)! : ℚ) = ((k : ℚ) + 2) * ((k + 1)! : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfne1 : ((k + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfne2 : ((k + 2)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfne3 : ((k + 3)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : ((k + 2 : ℕ) + 1 : ℚ) = (k : ℚ) + 3 := by push_cast; ring
    have h2 : ((k : ℕ) + 1 : ℚ) = (k : ℚ) + 1 := rfl
    rw [h1, h2, hrecq, hfac1, hfac2]
    field_simp
    ring

private lemma coeff_eq_of_one_sub_X_sq_ode {F G : PowerSeries ℚ}
    (hF : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative F = F)
    (hG : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative G = G)
    (hc : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G) :
    F = G := by
  have hstep : ∀ (H : PowerSeries ℚ),
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative H = H →
      ∀ n : ℕ, ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) H =
        PowerSeries.coeff n H +
          if 2 ≤ n then PowerSeries.coeff (n - 2) (PowerSeries.derivative H) else 0 := by
    intro H hH n
    have hn := congrArg (PowerSeries.coeff n) hH
    rw [sub_mul, one_mul, map_sub] at hn
    rcases n with _ | _ | k
    · simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow_mul'] at hn
      simpa [mul_comm] using hn
    · simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow_mul'] at hn
      simpa [mul_comm] using hn
    · have hmul :
          PowerSeries.coeff (k + 2) ((PowerSeries.X : PowerSeries ℚ) ^ 2 *
            PowerSeries.derivative H) = PowerSeries.coeff k (PowerSeries.derivative H) := by
        simp
      rw [hmul, PowerSeries.coeff_derivative] at hn
      have hsub : k + 2 - 2 = k := by omega
      have hge : 2 ≤ k + 2 := by omega
      rw [ite_eq_left hge, hsub]
      push_cast at hn ⊢
      linarith
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hc
    · have h1 := hstep F hF n
      have h2 := hstep G hG n
      have hprev : PowerSeries.coeff n F = PowerSeries.coeff n G := ih n (Nat.lt_succ_self n)
      have htail : (if 2 ≤ n then PowerSeries.coeff (n - 2) (PowerSeries.derivative F) else 0) =
          (if 2 ≤ n then PowerSeries.coeff (n - 2) (PowerSeries.derivative G) else 0) := by
        split_ifs with hn2
        · rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
            ih (n - 2 + 1) (by omega)]
        · rfl
      have hmul : ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) F =
          ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) G := by
        rw [h1, h2, hprev, htail]
      exact mul_left_cancel₀ (Nat.cast_add_one_ne_zero n) hmul

/-- Exponential formula: `oddOrderEgfSeries = (PowerSeries.exp ℚ).subst oddLogSeries`. -/
theorem oddOrderEgfSeries_eq_exp_subst_oddLogSeries :
    oddOrderEgfSeries = (PowerSeries.exp ℚ).subst oddLogSeries := by
  let E : PowerSeries ℚ := (PowerSeries.exp ℚ).subst oddLogSeries
  have hE_const : PowerSeries.constantCoeff E = 1 := by
    change MvPowerSeries.constantCoeff (PowerSeries.subst oddLogSeries (PowerSeries.exp ℚ)) = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_oddLogSeries,
      PowerSeries.constantCoeff_exp, map_one]
  have hE_deriv : PowerSeries.derivative E = E * PowerSeries.derivative oddLogSeries := by
    rw [PowerSeries.derivative_subst hasSubst_oddLogSeries, PowerSeries.derivative_exp]
  have hE_ode : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative E = E := by
    calc (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative E
        = (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * (E * PowerSeries.derivative oddLogSeries) :=
          by rw [hE_deriv]
      _ = E * ((1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative oddLogSeries) :=
          by ring
      _ = E := by rw [one_sub_X_sq_mul_derivative_oddLogSeries, mul_one]
  exact coeff_eq_of_one_sub_X_sq_ode one_sub_X_sq_mul_derivative_oddOrderEgfSeries hE_ode
    (by rw [constantCoeff_oddOrderEgfSeries, hE_const])

/-- Algebraic square identity `(1 - X) * oddOrderEgfSeries ^ 2 = 1 + X`, expressing
`oddOrderEgfSeries(X) = √((1 + X) / (1 - X))` in `PowerSeries ℚ`. -/
theorem one_sub_X_mul_oddOrderEgfSeries_sq :
    (1 - (PowerSeries.X : PowerSeries ℚ)) * oddOrderEgfSeries ^ 2 = 1 + PowerSeries.X := by
  let H : PowerSeries ℚ := (1 - PowerSeries.X) * oddOrderEgfSeries ^ 2
  have hH_deriv : (1 + (PowerSeries.X : PowerSeries ℚ)) * PowerSeries.derivative H = H := by
    have hD : PowerSeries.derivative H =
        -oddOrderEgfSeries ^ 2 +
          (1 - PowerSeries.X) *
            (2 * oddOrderEgfSeries * PowerSeries.derivative oddOrderEgfSeries) := by
      simp only [H, Derivation.leibniz, PowerSeries.derivative_pow, map_sub,
        PowerSeries.derivative_one, PowerSeries.derivative_X]
      ring
    calc (1 + (PowerSeries.X : PowerSeries ℚ)) * PowerSeries.derivative H
        = -(1 + PowerSeries.X) * oddOrderEgfSeries ^ 2 +
            2 * oddOrderEgfSeries *
              ((1 - PowerSeries.X ^ 2) * PowerSeries.derivative oddOrderEgfSeries) := by
          rw [hD]; ring
      _ = -(1 + PowerSeries.X) * oddOrderEgfSeries ^ 2 + 2 * oddOrderEgfSeries ^ 2 := by
          rw [one_sub_X_sq_mul_derivative_oddOrderEgfSeries]; ring
      _ = H := by simp only [H]; ring
  have hH_step : ∀ n : ℕ,
      ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) H = (1 - (n : ℚ)) * PowerSeries.coeff n H := by
    intro n
    have hn := congrArg (PowerSeries.coeff n) hH_deriv
    rw [add_mul, one_mul, map_add] at hn
    cases n with
    | zero =>
      have h0x : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℚ) *
          PowerSeries.derivative H) = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
          zero_mul]
      rw [h0x, add_zero, PowerSeries.coeff_derivative] at hn
      simp only [CharP.cast_eq_zero, zero_add, sub_zero, one_mul, mul_one] at hn ⊢
      exact hn
    | succ k =>
      simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul] at hn
      push_cast at hn ⊢
      linarith
  have h0 : PowerSeries.coeff 0 H = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [H, map_sub, map_pow]
  have h1 : PowerSeries.coeff 1 H = 1 := by
    have hs := hH_step 0
    rw [h0] at hs
    simp only [CharP.cast_eq_zero, zero_add, one_mul, sub_zero, mul_one] at hs
    exact hs
  have hge2 : ∀ n : ℕ, 2 ≤ n → PowerSeries.coeff n H = 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases le_or_gt 2 k with hk2 | hk2
      · have hs := hH_step k
        rw [ih hk2, mul_zero] at hs
        exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_add_one_ne_zero k)
      · have hk1 : k = 1 := by omega
        subst hk1
        have hs := hH_step 1
        norm_num at hs
        exact hs
  ext n
  rcases n with _ | _ | k
  · simp [map_sub, map_pow]
  · change PowerSeries.coeff 1 H = PowerSeries.coeff 1 (1 + (PowerSeries.X : PowerSeries ℚ))
    rw [h1]
    simp
  · rw [hge2 (k + 2) (by omega), map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    simp

end OddOrderEgf

/-! ### Concrete checks and comparison with parity-admissible permutations (`n = 4, 5`) -/

section ConcreteAndComparison

/-- Verification of the odd-order permutation counts `A000246` for `0 ≤ n ≤ 9`. -/
theorem card_oddOrderPerm_eval_table :
    List.map (fun n ↦ Fintype.card { π : Equiv.Perm (Fin n) // Odd (orderOf π) })
      (List.range 10) =
      [1, 1, 1, 3, 9, 45, 225, 1575, 11025, 99225] := by
  simp_rw [← sum_mStirlingFirst_two_eq_card_oddOrderPerm]
  exact mStirlingFirst_two_rowSums

/-- For `n = 4`, there are `9` odd-order permutations of `Fin 4`. -/
theorem card_oddOrderPerm_four :
    Fintype.card { π : Equiv.Perm (Fin 4) // Odd (orderOf π) } = 9 := by
  rw [← sum_mStirlingFirst_two_eq_card_oddOrderPerm]
  decide

/-- For `n = 5`, there are `45` odd-order permutations of `Fin 5`. -/
theorem card_oddOrderPerm_five :
    Fintype.card { π : Equiv.Perm (Fin 5) // Odd (orderOf π) } = 45 := by
  rw [← sum_mStirlingFirst_two_eq_card_oddOrderPerm]
  decide

/-- Separation at `n = 4`: the `9`-element sets of odd-order permutations and parity-admissible
permutations do not coincide (each contains an element absent from the other). -/
theorem oddOrder_ne_isParityAdmissiblePerm_four :
    (IsParityAdmissiblePerm 4 (Equiv.swap (0 : Fin 4) 2) ∧
      ¬ Odd (orderOf (Equiv.swap (0 : Fin 4) 2))) ∧
    (Odd (orderOf (embedLast (finRotate 3))) ∧
      ¬ IsParityAdmissiblePerm 4 (embedLast (finRotate 3))) := by
  refine ⟨⟨isParityAdmissiblePerm_four_benchmarks.2.1, ?_⟩, ⟨?_, ?_⟩⟩
  · have hswap : (Equiv.swap (0 : Fin 4) 2).IsSwap := ⟨0, 2, by decide, rfl⟩
    rw [hswap.orderOf]
    decide
  · rw [odd_orderOf_embedLast_iff, odd_orderOf_iff_forall_mem_cycleType,
      show (3 : ℕ) = 1 + 2 from rfl, cycleType_finRotate]
    intro c hc
    rw [Multiset.mem_singleton] at hc
    subst hc
    decide
  · intro h
    apply h 2 even_two le_rfl (by omega)
    decide

private noncomputable def fiveCycleToPermFour :
    { π : Equiv.Perm (Fin 5) // π.cycleType = {5} } ≃ Equiv.Perm (Fin 4) := by
  classical
  have hcyc : ∀ π : Equiv.Perm (Fin 5), π.cycleType = {5} →
      π.IsCycle ∧ π.support = Finset.univ ∧ orderOf π = 5 := by
    intro π hπ
    have hc : π.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by simp [hπ])
    have hcard : π.support.card = 5 := by
      rw [← Equiv.Perm.sum_cycleType, hπ, Multiset.sum_singleton]
    have hsup : π.support = Finset.univ := Finset.eq_univ_of_card _ (by simp [hcard])
    exact ⟨hc, hsup, by rw [hc.orderOf, hcard]⟩
  have hlt_ne : ∀ π : Equiv.Perm (Fin 5), π.cycleType = {5} →
      ∀ {i j : Fin 5}, i.1 < j.1 → (π ^ i.1) 0 ≠ (π ^ j.1) 0 := by
    intro π hπ i j hlt hij
    obtain ⟨hc, hsup, hord⟩ := hcyc π hπ
    have hzero : ∀ k : ℕ, 0 < k → k < 5 → (π ^ k) 0 ≠ 0 := by
      intro k hk0 hk5 hzk
      have hpow_id : π ^ k = 1 := by
        refine Equiv.Perm.ext fun x ↦ ?_
        rw [Equiv.Perm.coe_one, id_eq]
        have hx : x ∈ π.support := hsup ▸ Finset.mem_univ x
        have h0 : (0 : Fin 5) ∈ π.support := hsup ▸ Finset.mem_univ 0
        have h0' : π 0 ≠ 0 := Equiv.Perm.mem_support.mp h0
        have hx' : π x ≠ x := Equiv.Perm.mem_support.mp hx
        obtain ⟨m, hm⟩ := (hc.sameCycle h0' hx').exists_nat_pow_eq
        calc (π ^ k) x = (π ^ k) ((π ^ m) 0) := by rw [← hm]
          _ = (π ^ (k + m)) 0 := by rw [pow_add, Equiv.Perm.mul_apply]
          _ = (π ^ (m + k)) 0 := by rw [add_comm]
          _ = (π ^ m) ((π ^ k) 0) := by rw [pow_add, Equiv.Perm.mul_apply]
          _ = (π ^ m) 0 := by rw [hzk]
          _ = x := hm
      have hle : 5 ≤ k := hord ▸ orderOf_le_of_pow_eq_one hk0 hpow_id
      omega
    have hdiff0 : 0 < j.1 - i.1 := by omega
    have hdiff5 : j.1 - i.1 < 5 := by omega
    apply hzero (j.1 - i.1) hdiff0 hdiff5
    have hpi : (π⁻¹ ^ i.1) ((π ^ i.1) 0) = 0 := by
      rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.coe_one, id_eq]
    have hpj : (π⁻¹ ^ i.1) ((π ^ j.1) 0) = (π ^ (j.1 - i.1)) 0 := by
      have hj : j.1 = i.1 + (j.1 - i.1) := by omega
      conv_lhs => rw [hj]
      rw [pow_add, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (π⁻¹ ^ i.1), inv_pow,
        inv_mul_cancel, Equiv.Perm.coe_one, id_eq]
    have hcomp := congrArg (π⁻¹ ^ i.1) hij
    rw [hpi, hpj] at hcomp
    exact hcomp.symm
  have hinj : ∀ π : Equiv.Perm (Fin 5), π.cycleType = {5} →
      Function.Injective fun i : Fin 5 ↦ (π ^ i.1) 0 := by
    intro π hπ i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd hij (hlt_ne π hπ hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (hlt_ne π hπ hgt)
  let toFunFun : { π : Equiv.Perm (Fin 5) // π.cycleType = {5} } → Fin 4 → Fin 4 :=
    fun ⟨π, hπ⟩ i ↦
      have hne0 : (π ^ (i.1 + 1)) 0 ≠ 0 := by
        have h0 := (hinj π hπ).ne (Fin.succ_ne_zero i)
        simpa using h0
      ((π ^ (i.1 + 1)) 0).pred hne0
  have htoFunBij : ∀ x, Function.Bijective (toFunFun x) := fun ⟨π, hπ⟩ ↦ by
    refine (Fintype.bijective_iff_injective_and_card (toFunFun ⟨π, hπ⟩)).mpr ⟨?_, rfl⟩
    intro i j hij
    have hsucc := congrArg Fin.succ hij
    simp only [toFunFun, Fin.succ_pred] at hsucc
    have heq := @hinj π hπ i.succ j.succ hsucc
    exact Fin.succ_injective _ heq
  let invPerm : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 5) :=
    fun f ↦ (Equiv.Perm.viaEmbeddingHom (Fin.succEmb 4) f).permCongr (finRotate 5)
  refine
    { toFun := fun x ↦ Equiv.ofBijective (toFunFun x) (htoFunBij x)
      invFun := fun f ↦ ⟨invPerm f, by
        have heq : invPerm f = Equiv.Perm.viaEmbeddingHom (Fin.succEmb 4) f * finRotate 5 *
            (Equiv.Perm.viaEmbeddingHom (Fin.succEmb 4) f)⁻¹ := by
          refine Equiv.Perm.ext fun x ↦ ?_
          simp [invPerm, Equiv.Perm.mul_apply]
        have hct : (invPerm f).cycleType = (finRotate 5).cycleType := by
          rw [heq]
          exact Equiv.Perm.cycleType_conj
        rw [hct, show (5 : ℕ) = 3 + 2 from rfl, cycleType_finRotate]⟩
      left_inv := fun ⟨π, hπ⟩ ↦ Subtype.ext ?_
      right_inv := fun f ↦ ?_ }
  · obtain ⟨_, _, hord⟩ := hcyc π hπ
    let σ : Equiv.Perm (Fin 5) :=
      Equiv.Perm.viaEmbeddingHom (Fin.succEmb 4)
        (Equiv.ofBijective (toFunFun ⟨π, hπ⟩) (htoFunBij ⟨π, hπ⟩))
    have hσ_val : ∀ j : Fin 5, σ j = (π ^ j.1) 0 := by
      intro j
      induction j using Fin.cases with
      | zero =>
        change Equiv.Perm.viaEmbedding _ (Fin.succEmb 4) 0 = 0
        refine Equiv.Perm.viaEmbedding_apply_of_notMem _ (Fin.succEmb 4) 0 ?_
        rintro ⟨k, hk⟩
        exact Fin.succ_ne_zero k hk
      | succ k =>
        change Equiv.Perm.viaEmbedding _ (Fin.succEmb 4) (Fin.succEmb 4 k) = (π ^ (k.1 + 1)) 0
        rw [Equiv.Perm.viaEmbedding_apply]
        simp [toFunFun]
    have hconj : ∀ j : Fin 5, σ (finRotate 5 j) = π (σ j) := by
      intro j
      rw [hσ_val (finRotate 5 j), hσ_val j]
      by_cases hj : j = Fin.last 4
      · subst hj
        have hpow5 : π ^ 5 = 1 := by
          have hp := pow_orderOf_eq_one π
          rwa [hord] at hp
        change (π ^ (finRotate 5 (Fin.last 4)).1) 0 = π ((π ^ 4) 0)
        rw [finRotate_last, Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq,
          ← Equiv.Perm.mul_apply, ← _root_.pow_succ', hpow5, Equiv.Perm.coe_one, id_eq]
      · have hjlt : j.1 + 1 < 5 := by
          have hne4 : j.1 ≠ 4 := fun h ↦ hj (Fin.ext h)
          omega
        have hval : (finRotate 5 j).1 = j.1 + 1 := by
          rw [finRotate_apply, Fin.val_add]
          change (j.1 + ((1 : Fin 5) : ℕ)) % 5 = j.1 + 1
          rw [show ((1 : Fin 5) : ℕ) = 1 from rfl, Nat.mod_eq_of_lt hjlt]
        rw [hval, _root_.pow_succ', Equiv.Perm.mul_apply]
    refine Equiv.Perm.ext fun x ↦ ?_
    rw [Equiv.permCongr_apply]
    change σ (finRotate 5 (σ.symm x)) = π x
    rw [hconj (σ.symm x), σ.apply_symm_apply]
  · ext i
    rw [Equiv.coe_ofBijective]
    dsimp only [toFunFun]
    rw [Fin.val_pred]
    let σ : Equiv.Perm (Fin 5) := Equiv.Perm.viaEmbeddingHom (Fin.succEmb 4) f
    have hpow : ∀ k : ℕ, (invPerm f ^ k) = σ.permCongr (finRotate 5 ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [_root_.pow_succ, ih, _root_.pow_succ, Equiv.permCongr_mul]
    have hσ0 : σ 0 = 0 := by
      refine Equiv.Perm.viaEmbedding_apply_of_notMem _ (Fin.succEmb 4) 0 ?_
      rintro ⟨k, hk⟩
      exact Fin.succ_ne_zero k hk
    have hσsym0 : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hσ0.symm
    have hfinrot : ∀ k : ℕ, k < 5 → ((finRotate 5 ^ k) (0 : Fin 5)).1 = k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [_root_.pow_succ', Equiv.Perm.mul_apply, finRotate_apply]
        have hlt : k < 5 := by omega
        rw [Fin.val_add, ih hlt]
        change (k + ((1 : Fin 5) : ℕ)) % 5 = k + 1
        rw [show ((1 : Fin 5) : ℕ) = 1 from rfl, Nat.mod_eq_of_lt hk]
    rw [hpow, Equiv.permCongr_apply, hσsym0]
    have hk5 : i.1 + 1 < 5 := by omega
    have hidx : (finRotate 5 ^ (i.1 + 1)) (0 : Fin 5) = Fin.succ i :=
      Fin.ext (by rw [hfinrot (i.1 + 1) hk5]; rfl)
    rw [hidx]
    change (Equiv.Perm.viaEmbedding f (Fin.succEmb 4) (Fin.succEmb 4 i)).1 - 1 = (f i).1
    rw [Equiv.Perm.viaEmbedding_apply]
    simp

/-- Comparison at `n = 5`: odd-order permutations of `Fin 5` only occur with `k ∈ {1, 3, 5}` cycles
in counts `(24, 20, 1)`, whereas parity-admissible permutations of `Fin 5` have counts
`[0, 0, 16, 20, 8, 1]` for `k = 0..5`. -/
theorem oddOrderPerm_five_cycle_breakdown :
    (∀ π : Equiv.Perm (Fin 5), Odd (orderOf π) →
      numCycles π = 1 ∨ numCycles π = 3 ∨ numCycles π = 5) ∧
    Fintype.card { π : Equiv.Perm (Fin 5) // Odd (orderOf π) ∧ numCycles π = 1 } = 24 ∧
    Fintype.card { π : Equiv.Perm (Fin 5) // Odd (orderOf π) ∧ numCycles π = 3 } = 20 ∧
    Fintype.card { π : Equiv.Perm (Fin 5) // Odd (orderOf π) ∧ numCycles π = 5 } = 1 ∧
    List.map
      (fun k ↦ Fintype.card { π : Equiv.Perm (Fin 5) // IsParityAdmissiblePerm 5 π ∧
        numCycles π = k })
      (List.range 6) = [0, 0, 16, 20, 8, 1] := by
  classical
  have hcyc : ∀ π : Equiv.Perm (Fin 5), Odd (orderOf π) →
      π.cycleType = {5} ∨ π.cycleType = {3} ∨ π.cycleType = 0 := by
    intro π hodd
    have hmem := (odd_orderOf_iff_forall_mem_cycleType π).mp hodd
    have hsum : π.cycleType.sum ≤ 5 := by simpa [Fintype.card_fin] using π.sum_cycleType_le
    by_cases h0 : π.cycleType = 0
    · exact Or.inr (Or.inr h0)
    · obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero h0
      have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
      have hcodd : Odd c := hmem c hc
      have hcle : c ≤ π.cycleType.sum :=
        Multiset.single_le_sum (fun x _ ↦ Nat.zero_le x) c hc
      have hc35 : c = 3 ∨ c = 5 := by
        rcases hcodd with ⟨k, rfl⟩
        omega
      have hrest : ∀ d ∈ π.cycleType.erase c, 2 ≤ d := fun d hd ↦
        Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_of_mem_erase hd)
      have hsum_eq : c + (π.cycleType.erase c).sum = π.cycleType.sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase hc]
      have herase0 : π.cycleType.erase c = 0 := by
        by_contra hne
        obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hne
        have hd2 := hrest d hd
        have hdle : d ≤ (π.cycleType.erase c).sum :=
          Multiset.single_le_sum (fun x _ ↦ Nat.zero_le x) d hd
        have hdodd : Odd d := hmem d (Multiset.mem_of_mem_erase hd)
        rcases hdodd with ⟨r, rfl⟩
        omega
      have hct : π.cycleType = {c} := by
        rw [← Multiset.cons_erase hc, herase0]
        rfl
      rcases hc35 with rfl | rfl
      · exact Or.inr (Or.inl hct)
      · exact Or.inl hct
  have hnum_iff : ∀ π : Equiv.Perm (Fin 5), Odd (orderOf π) →
      (numCycles π = 1 ↔ π.cycleType = {5}) ∧
      (numCycles π = 3 ↔ π.cycleType = {3}) ∧
      (numCycles π = 5 ↔ π.cycleType = 0) := by
    intro π hodd
    have hnum : numCycles π = π.cycleType.card + (5 - π.cycleType.sum) := by
      rw [numCycles_eq_card_cycleType_add_fixedPoints, Equiv.Perm.card_fixedPoints,
        Fintype.card_fin]
    rcases hcyc π hodd with h5 | h3 | h0
    · rw [hnum, h5]
      refine ⟨by simp, by simp, by simp⟩
    · rw [hnum, h3]
      refine ⟨by simp, by simp, by simp⟩
    · rw [hnum, h0]
      refine ⟨by simp, by simp, by simp⟩
  have hdisj : ∀ π : Equiv.Perm (Fin 5), Odd (orderOf π) →
      numCycles π = 1 ∨ numCycles π = 3 ∨ numCycles π = 5 := fun π hodd ↦ by
    rcases hcyc π hodd with h5 | h3 | h0
    · exact Or.inl ((hnum_iff π hodd).1.mpr h5)
    · exact Or.inr (Or.inl ((hnum_iff π hodd).2.1.mpr h3))
    · exact Or.inr (Or.inr ((hnum_iff π hodd).2.2.mpr h0))
  have hcard1 :
      Fintype.card { π : Equiv.Perm (Fin 5) // Odd (orderOf π) ∧ numCycles π = 1 } = 24 := by
    let e1 : { π : Equiv.Perm (Fin 5) // Odd (orderOf π) ∧ numCycles π = 1 } ≃
        { π : Equiv.Perm (Fin 5) // π.cycleType = {5} } :=
      Equiv.subtypeEquivRight fun π ↦
        ⟨fun ⟨hodd, hk⟩ ↦ (hnum_iff π hodd).1.mp hk,
         fun h5 ↦
          have hodd : Odd (orderOf π) :=
            (odd_orderOf_iff_forall_mem_cycleType π).mpr fun c hc ↦ by
              rw [h5, Multiset.mem_singleton] at hc
              subst hc
              decide
          ⟨hodd, (hnum_iff π hodd).1.mpr h5⟩⟩
    rw [Fintype.card_congr e1, Fintype.card_congr fiveCycleToPermFour, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hcard5 :
      Fintype.card { π : Equiv.Perm (Fin 5) // Odd (orderOf π) ∧ numCycles π = 5 } = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨1, by simp⟩, fun ⟨π, hodd, h5⟩ ↦ Subtype.ext ?_⟩
    exact Equiv.Perm.cycleType_eq_zero.mp ((hnum_iff π hodd).2.2.mp h5)
  have hpart :
      { π : Equiv.Perm (Fin 5) // Odd (orderOf π) } ≃
        ({ π : Equiv.Perm (Fin 5) // Odd (orderOf π) ∧ numCycles π = 1 } ⊕
          { π : Equiv.Perm (Fin 5) // Odd (orderOf π) ∧ numCycles π = 3 }) ⊕
          { π : Equiv.Perm (Fin 5) // Odd (orderOf π) ∧ numCycles π = 5 } :=
    { toFun := fun ⟨π, hodd⟩ ↦
        if h1 : numCycles π = 1 then Sum.inl (Sum.inl ⟨π, hodd, h1⟩)
        else if h3 : numCycles π = 3 then Sum.inl (Sum.inr ⟨π, hodd, h3⟩)
        else Sum.inr ⟨π, hodd, by rcases hdisj π hodd with h | h | h <;> simp_all⟩
      invFun := fun
        | Sum.inl (Sum.inl ⟨π, hodd, _⟩) => ⟨π, hodd⟩
        | Sum.inl (Sum.inr ⟨π, hodd, _⟩) => ⟨π, hodd⟩
        | Sum.inr ⟨π, hodd, _⟩ => ⟨π, hodd⟩
      left_inv := fun ⟨π, hodd⟩ ↦ by
        by_cases h1 : numCycles π = 1
        · simp [h1]
        · by_cases h3 : numCycles π = 3 <;> simp [h1, h3]
      right_inv := by
        rintro ((⟨π, hodd, h⟩ | ⟨π, hodd, h⟩) | ⟨π, hodd, h⟩) <;> simp [h] }
  have htot := Fintype.card_congr hpart
  rw [Fintype.card_sum, Fintype.card_sum, card_oddOrderPerm_five, hcard1, hcard5] at htot
  have hcard3 :
      Fintype.card { π : Equiv.Perm (Fin 5) // Odd (orderOf π) ∧ numCycles π = 3 } = 20 := by
    omega
  refine ⟨hdisj, hcard1, hcard3, hcard5, ?_⟩
  simp_rw [card_parityAdmissiblePerm_eq_mStirlingFirst]
  decide

end ConcreteAndComparison

end Papers.arxiv_2608_12011
