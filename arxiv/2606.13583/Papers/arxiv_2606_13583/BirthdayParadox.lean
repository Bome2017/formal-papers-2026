module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Ronitt Rubinfeld, "Testing
   Bipartiteness in Logarithmic Rounds", arXiv:2606.13583, https://arxiv.org/abs/2606.13583.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birthday Paradox Lemma (Appendix A.1)

This module proves Lemma A.1 (`lem:birthday`) of Fei and Rubinfeld,
*"Testing Bipartiteness in Logarithmic Rounds"* (`arXiv:2606.13583`), unconditionally under
standard Lean axioms via weighted Paley–Zygmund second-moment analysis and independent block
amplification.

## Main definitions

- `pairMixturePMF`: the mixture distribution `\nu` on `Fin n × Bool` assigning `p₀ i / 2` to
  `(i, false)` and `p₁ i / 2` to `(i, true)`.
- `HasCrossCollision`: existence of two samples `(i, false)` and `(i, true)` sharing the same
  first coordinate `i : Fin n`.

## Main results

- `crossCollision_prob_mono`: monotonicity of cross-collision probability in the sample size.
- `birthday_cross_collision` (`lem:birthday`): `64 ⌈(4ε)⁻¹ log(2/δ) √n⌉₊` i.i.d. samples from
  `pairMixturePMF` achieve a cross-collision with probability at least `1 - δ`.
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators MeasureTheory
open Cslib.Probability.PMF

section BirthdayParadox

/-! ### I.i.d. product-expectation helpers -/

private theorem sum_pmf_toReal {α : Type*} [Fintype α] (ν : PMF α) :
    ∑ u : α, (ν u).toReal = 1 := by
  have h := ν.tsum_coe
  rw [tsum_fintype] at h
  have h1 := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_sum (fun u _ ↦ PMF.apply_ne_top ν u), ENNReal.toReal_one] at h1

private theorem sum_iid_mul_prod {α : Type*} [Fintype α] (ν : PMF α) (M : ℕ)
    (f : Fin M → α → ℝ) :
    ∑ x : Fin M → α, (iid ν M x).toReal * ∏ a : Fin M, f a (x a) =
    ∏ a : Fin M, ∑ u : α, (ν u).toReal * f a u := by
  have hprod : ∀ x : Fin M → α, (iid ν M x).toReal = ∏ a : Fin M, (ν (x a)).toReal := by
    intro x
    rw [iid_apply, ENNReal.toReal_prod]
  simp_rw [hprod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun a u ↦ (ν u).toReal * f a u).symm

private theorem sum_pmf_ite_eq {α : Type*} [Fintype α] [DecidableEq α]
    (ν : PMF α) (u₀ : α) (val : ℝ) :
    ∑ u : α, (ν u).toReal * (if u = u₀ then val else 0) = (ν u₀).toReal * val := by
  rw [sum_eq_single u₀]
  · simp
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ u₀) h

private theorem sum_iid_prod_finset {α : Type*} [Fintype α] (ν : PMF α) {M : ℕ}
    (S : Finset (Fin M)) (f : Fin M → α → ℝ) :
    ∑ x : Fin M → α, (iid ν M x).toReal * ∏ k ∈ S, f k (x k) =
    ∏ k ∈ S, ∑ u : α, (ν u).toReal * f k u := by
  let g : Fin M → α → ℝ := fun k u ↦ if k ∈ S then f k u else 1
  have hprod : ∀ x : Fin M → α, ∏ k : Fin M, g k (x k) = ∏ k ∈ S, f k (x k) := fun x ↦ by
    rw [← Finset.prod_subset (subset_univ S) fun k _ hk ↦ by simp [g, hk]]
    exact prod_congr rfl fun k hk ↦ by simp [g, hk]
  simp_rw [← hprod, sum_iid_mul_prod]
  rw [← Finset.prod_subset (subset_univ S) fun k _ hk ↦ by
    simpa [g, hk] using sum_pmf_toReal ν]
  exact prod_congr rfl fun k hk ↦ by simp [g, hk]

private theorem sum_iid_pair {α : Type*} [Fintype α] (ν : PMF α) {M : ℕ}
    {a b : Fin M} (hab : a ≠ b) (f₁ f₂ : α → ℝ) :
    ∑ x : Fin M → α, (iid ν M x).toReal * (f₁ (x a) * f₂ (x b)) =
    (∑ u, (ν u).toReal * f₁ u) * (∑ u, (ν u).toReal * f₂ u) := by
  let f : Fin M → α → ℝ := fun k u ↦ if k = a then f₁ u else f₂ u
  have h := sum_iid_prod_finset ν ({a, b} : Finset (Fin M)) f
  simpa [f, Finset.prod_pair hab, hab.symm] using h

private theorem sum_iid_triple {α : Type*} [Fintype α] (ν : PMF α) {M : ℕ}
    {a b d : Fin M} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (f₁ f₂ f₃ : α → ℝ) :
    ∑ x : Fin M → α, (iid ν M x).toReal * (f₁ (x a) * f₂ (x b) * f₃ (x d)) =
    (∑ u, (ν u).toReal * f₁ u) * (∑ u, (ν u).toReal * f₂ u) * (∑ u, (ν u).toReal * f₃ u) := by
  let f : Fin M → α → ℝ := fun k u ↦ if k = a then f₁ u else if k = b then f₂ u else f₃ u
  have h := sum_iid_prod_finset ν ({a, b, d} : Finset (Fin M)) f
  have ha : a ∉ ({b, d} : Finset (Fin M)) := by simp [hab, had]
  simpa [f, Finset.prod_insert ha, Finset.prod_pair hbd, hab.symm, had.symm, hbd.symm,
    mul_assoc] using h

private theorem sum_iid_quad {α : Type*} [Fintype α] (ν : PMF α) {M : ℕ}
    {a b d e : Fin M} (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e) (f₁ f₂ f₃ f₄ : α → ℝ) :
    ∑ x : Fin M → α, (iid ν M x).toReal * (f₁ (x a) * f₂ (x b) * f₃ (x d) * f₄ (x e)) =
    (∑ u, (ν u).toReal * f₁ u) * (∑ u, (ν u).toReal * f₂ u) *
    (∑ u, (ν u).toReal * f₃ u) * (∑ u, (ν u).toReal * f₄ u) := by
  let f : Fin M → α → ℝ := fun k u ↦
    if k = a then f₁ u else if k = b then f₂ u else if k = d then f₃ u else f₄ u
  have h := sum_iid_prod_finset ν ({a, b, d, e} : Finset (Fin M)) f
  have ha : a ∉ ({b, d, e} : Finset (Fin M)) := by simp [hab, had, hae]
  have hb : b ∉ ({d, e} : Finset (Fin M)) := by simp [hbd, hbe]
  simpa [f, Finset.prod_insert ha, Finset.prod_insert hb, Finset.prod_pair hde,
    hab.symm, had.symm, hae.symm, hbd.symm, hbe.symm, hde.symm, mul_assoc] using h

private theorem sum_iid_pair_ite {α : Type*} [Fintype α] [DecidableEq α] (ν : PMF α) {M : ℕ}
    {a b : Fin M} (hab : a ≠ b) (u₁ u₂ : α) (v₁ : ℝ) :
    ∑ x : Fin M → α, (iid ν M x).toReal *
      (if x a = u₁ ∧ x b = u₂ then v₁ else 0) =
    (ν u₁).toReal * v₁ * (ν u₂).toReal := by
  have hfac : ∀ x : Fin M → α,
      (if x a = u₁ ∧ x b = u₂ then v₁ else 0) =
      (if x a = u₁ then v₁ else 0) * (if x b = u₂ then (1 : ℝ) else 0) := by
    intro x
    by_cases h1 : x a = u₁ <;> by_cases h2 : x b = u₂ <;> simp [h1, h2]
  simp_rw [hfac]
  rw [sum_iid_pair ν hab (fun u ↦ if u = u₁ then v₁ else 0) (fun u ↦ if u = u₂ then (1 : ℝ) else 0),
    sum_pmf_ite_eq, sum_pmf_ite_eq, mul_one]

private theorem sum_iid_triple_ite {α : Type*} [Fintype α] [DecidableEq α] (ν : PMF α) {M : ℕ}
    {a b c : Fin M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u₁ u₂ u₃ : α) (v₁ : ℝ) :
    ∑ x : Fin M → α, (iid ν M x).toReal *
      (if x a = u₁ ∧ x b = u₂ ∧ x c = u₃ then v₁ else 0) =
    (ν u₁).toReal * v₁ * (ν u₂).toReal * (ν u₃).toReal := by
  have hfac : ∀ x : Fin M → α,
      (if x a = u₁ ∧ x b = u₂ ∧ x c = u₃ then v₁ else 0) =
      (if x a = u₁ then v₁ else 0) * (if x b = u₂ then (1 : ℝ) else 0) *
      (if x c = u₃ then (1 : ℝ) else 0) := by
    intro x
    by_cases h1 : x a = u₁ <;> by_cases h2 : x b = u₂ <;> by_cases h3 : x c = u₃ <;>
      simp [h1, h2, h3]
  simp_rw [hfac]
  rw [sum_iid_triple ν hab hac hbc (fun u ↦ if u = u₁ then v₁ else 0)
    (fun u ↦ if u = u₂ then (1 : ℝ) else 0) (fun u ↦ if u = u₃ then (1 : ℝ) else 0),
    sum_pmf_ite_eq, sum_pmf_ite_eq, sum_pmf_ite_eq, mul_one, mul_one]

private theorem sum_iid_quad_ite {α : Type*} [Fintype α] [DecidableEq α] (ν : PMF α) {M : ℕ}
    {a b d e : Fin M} (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e) (u₁ u₂ u₃ u₄ : α) (v₁ v₃ : ℝ) :
    ∑ x : Fin M → α, (iid ν M x).toReal *
      (if (x a = u₁ ∧ x b = u₂) ∧ (x d = u₃ ∧ x e = u₄) then v₁ * v₃ else 0) =
    ((ν u₁).toReal * v₁ * (ν u₂).toReal) * ((ν u₃).toReal * v₃ * (ν u₄).toReal) := by
  have hfac : ∀ x : Fin M → α,
      (if (x a = u₁ ∧ x b = u₂) ∧ (x d = u₃ ∧ x e = u₄) then v₁ * v₃ else 0) =
      (if x a = u₁ then v₁ else 0) * (if x b = u₂ then (1 : ℝ) else 0) *
      (if x d = u₃ then v₃ else 0) * (if x e = u₄ then (1 : ℝ) else 0) := by
    intro x
    by_cases h1 : x a = u₁ <;> by_cases h2 : x b = u₂ <;>
      by_cases h3 : x d = u₃ <;> by_cases h4 : x e = u₄ <;> simp [h1, h2, h3, h4]
  simp_rw [hfac]
  rw [sum_iid_quad ν hab had hae hbd hbe hde (fun u ↦ if u = u₁ then v₁ else 0)
    (fun u ↦ if u = u₂ then (1 : ℝ) else 0) (fun u ↦ if u = u₃ then v₃ else 0)
    (fun u ↦ if u = u₄ then (1 : ℝ) else 0),
    sum_pmf_ite_eq, sum_pmf_ite_eq, sum_pmf_ite_eq, sum_pmf_ite_eq]
  ring

private theorem iid_avoid_prob {α : Type*} [Finite α] (ν : PMF α) (M : ℕ) (u₀ : α) :
    ((iid ν M).toOuterMeasure {x : Fin M → α | ∀ a, x a ≠ u₀}).toReal =
    (1 - (ν u₀).toReal) ^ M := by
  classical
  let _ := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hite : ∀ x : Fin M → α,
      (if x ∈ {x : Fin M → α | ∀ a, x a ≠ u₀} then (1 : ℝ) else 0) =
      ∏ a : Fin M, if x a ≠ u₀ then (1 : ℝ) else 0 := by
    intro x
    by_cases h : ∀ a, x a ≠ u₀
    · have hm : x ∈ {x : Fin M → α | ∀ a, x a ≠ u₀} := h
      rw [ite_eq_left hm]
      exact (prod_eq_one fun a _ ↦ ite_eq_left (h a)).symm
    · have hm : x ∉ {x : Fin M → α | ∀ a, x a ≠ u₀} := h
      rw [ite_eq_right hm]
      push Not at h
      obtain ⟨a, ha⟩ := h
      exact (prod_eq_zero (Finset.mem_univ a) (ite_eq_right (not_not.mpr ha))).symm
  simp_rw [hite]
  rw [sum_iid_mul_prod ν M (fun _ u ↦ if u ≠ u₀ then (1 : ℝ) else 0)]
  have h1 : ∑ u : α, (ν u).toReal * (if u ≠ u₀ then (1 : ℝ) else 0) = 1 - (ν u₀).toReal := by
    have hsplit : (∑ u : α, (ν u).toReal * (if u ≠ u₀ then (1 : ℝ) else 0)) + (ν u₀).toReal =
        ∑ u : α, (ν u).toReal := by
      rw [← sum_erase_add _ (fun u ↦ (ν u).toReal * if u ≠ u₀ then (1 : ℝ) else 0)
        (Finset.mem_univ u₀),
        ← sum_erase_add _ (fun u ↦ (ν u).toReal) (Finset.mem_univ u₀)]
      have h0 : (ν u₀).toReal * (if u₀ ≠ u₀ then (1 : ℝ) else 0) = 0 := by simp
      rw [h0, add_zero]
      congr 1
      refine sum_congr rfl fun u hu ↦ ?_
      simp [ne_of_mem_erase hu]
    linarith [sum_pmf_toReal ν]
  rw [h1, prod_const, card_univ, Fintype.card_fin]

/-! ### Mixture distribution and cross-collision event -/

/-- The mixture distribution `\nu` on `Fin n × Bool` assigning mass `p₀ i / 2` to `(i, false)`
and `p₁ i / 2` to `(i, true)` (`lem:birthday`). -/
noncomputable def pairMixturePMF {n : ℕ} (p₀ p₁ : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p₀ i) (hp1 : ∀ i, 0 ≤ p₁ i)
    (hs0 : ∑ i, p₀ i = 1) (hs1 : ∑ i, p₁ i = 1) : PMF (Fin n × Bool) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal ((if z.2 then p₁ z.1 else p₀ z.1) / 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ by
      cases z.2
      · exact div_nonneg (hp0 z.1) (by norm_num)
      · exact div_nonneg (hp1 z.1) (by norm_num))]
    have hsum : ∑ z : Fin n × Bool, (if z.2 then p₁ z.1 else p₀ z.1) / 2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [sum_add_distrib, ← sum_div, ← sum_div, hs0, hs1]
      norm_num
    rw [hsum, ENNReal.ofReal_one])

theorem pairMixturePMF_toReal_false {n : ℕ} (p₀ p₁ : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p₀ i) (hp1 : ∀ i, 0 ≤ p₁ i)
    (hs0 : ∑ i, p₀ i = 1) (hs1 : ∑ i, p₁ i = 1) (i : Fin n) :
    (pairMixturePMF p₀ p₁ hp0 hp1 hs0 hs1 (i, false)).toReal = p₀ i / 2 := by
  change (ENNReal.ofReal ((if false then p₁ i else p₀ i) / 2)).toReal = p₀ i / 2
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ENNReal.toReal_ofReal (div_nonneg (hp0 i) (by norm_num))

theorem pairMixturePMF_toReal_true {n : ℕ} (p₀ p₁ : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p₀ i) (hp1 : ∀ i, 0 ≤ p₁ i)
    (hs0 : ∑ i, p₀ i = 1) (hs1 : ∑ i, p₁ i = 1) (i : Fin n) :
    (pairMixturePMF p₀ p₁ hp0 hp1 hs0 hs1 (i, true)).toReal = p₁ i / 2 := by
  change (ENNReal.ofReal ((if true then p₁ i else p₀ i) / 2)).toReal = p₁ i / 2
  simp only [↓reduceIte]
  exact ENNReal.toReal_ofReal (div_nonneg (hp1 i) (by norm_num))

/-- A sample sequence `x : Fin N → Fin n × Bool` exhibits a cross-collision if it contains both
`(i, false)` and `(i, true)` for some `i : Fin n`. -/
def HasCrossCollision {n N : ℕ} (x : Fin N → Fin n × Bool) : Prop :=
  ∃ a b : Fin N, ∃ i : Fin n, x a = (i, false) ∧ x b = (i, true)

theorem hasCrossCollision_iff {n N : ℕ} (x : Fin N → Fin n × Bool) :
    HasCrossCollision x ↔ ∃ a b : Fin N, ∃ i : Fin n, x a = (i, false) ∧ x b = (i, true) := by
  rfl

/-- Monotonicity of cross-collision probability in the sample count `N`. -/
theorem crossCollision_prob_mono {n N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (ν : PMF (Fin n × Bool)) :
    ((iid ν N₁).toOuterMeasure {x | HasCrossCollision x}).toReal ≤
    ((iid ν N₂).toOuterMeasure {x | HasCrossCollision x}).toReal := by
  let proj : (Fin N₂ → Fin n × Bool) → (Fin N₁ → Fin n × Bool) :=
    fun x a ↦ x ⟨a.val, lt_of_lt_of_le a.isLt hN⟩
  have hmap : (iid ν N₂).map proj = iid ν N₁ := by
    ext y
    rw [PMF.map_apply]
    classical
    let e : (Fin N₂ → Fin n × Bool) ≃
        (Fin N₁ → Fin n × Bool) × (Fin (N₂ - N₁) → Fin n × Bool) :=
      { toFun := fun x ↦ (proj x, fun b ↦ x ⟨N₁ + b.val, by omega⟩)
        invFun := fun p k ↦
          if h : k.val < N₁ then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - N₁, by omega⟩
        left_inv := fun x ↦ by
          funext k
          by_cases hk : k.val < N₁
          · simp [proj, hk]
          · simp only [hk, ↓reduceDIte]
            congr 1; ext; dsimp; omega
        right_inv := fun ⟨y₁, y₂⟩ ↦ by
          apply Prod.ext
          · funext a; simp [proj, a.isLt]
          · funext b
            have hnot : ¬(N₁ + b.val < N₁) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; ext; dsimp; omega }
    rw [tsum_fintype, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit : ∀ (y₁ : Fin N₁ → Fin n × Bool) (y₂ : Fin (N₂ - N₁) → Fin n × Bool),
        iid ν N₂ (e.symm (y₁, y₂)) = iid ν N₁ y₁ * iid ν (N₂ - N₁) y₂ := by
      intro y₁ y₂
      rw [iid_apply, iid_apply, iid_apply]
      let eIdx : Fin N₂ ≃ Fin N₁ ⊕ Fin (N₂ - N₁) :=
        { toFun := fun k ↦ if h : k.val < N₁ then Sum.inl ⟨k.val, h⟩
            else Sum.inr ⟨k.val - N₁, by omega⟩
          invFun := fun s ↦ match s with
            | Sum.inl a => ⟨a.val, lt_of_lt_of_le a.isLt hN⟩
            | Sum.inr b => ⟨N₁ + b.val, by omega⟩
          left_inv := fun k ↦ by
            by_cases hk : k.val < N₁
            · simp [hk]
            · simp only [hk, ↓reduceDIte]; ext; dsimp; omega
          right_inv := fun s ↦ by
            cases s with
            | inl a => simp [a.isLt]
            | inr b =>
              have hnot : ¬(N₁ + b.val < N₁) := by omega
              simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega }
      rw [← Equiv.prod_comp eIdx.symm, Fintype.prod_sum_type]
      congr 1
      · refine prod_congr rfl fun a _ ↦ ?_
        simp [e, eIdx, a.isLt]
      · refine prod_congr rfl fun b _ ↦ ?_
        have hnot : ¬(N₁ + b.val < N₁) := by omega
        simp only [e, eIdx, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
        congr 2; ext; dsimp; omega
    have hproj : ∀ p : (Fin N₁ → Fin n × Bool) × (Fin (N₂ - N₁) → Fin n × Bool),
        proj (e.symm p) = p.1 := by
      rintro ⟨y₁, y₂⟩
      funext a
      simp [proj, e, a.isLt]
    simp_rw [hproj, hsplit]
    rw [sum_eq_single y]
    · simp only [↓reduceIte, ← mul_sum]
      have htot : ∑ y₂ : Fin (N₂ - N₁) → Fin n × Bool, iid ν (N₂ - N₁) y₂ = 1 := by
        simpa [tsum_fintype] using (iid ν (N₂ - N₁)).tsum_coe
      rw [htot, mul_one]
    · intro y₁ _ hy₁
      exact sum_eq_zero fun y₂ _ ↦ by simp [Ne.symm hy₁]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hsub : proj ⁻¹' {x | HasCrossCollision x} ⊆ {x | HasCrossCollision x} := by
    rintro x ⟨a, b, i, ha, hb⟩
    exact ⟨⟨a.val, lt_of_lt_of_le a.isLt hN⟩, ⟨b.val, lt_of_lt_of_le b.isLt hN⟩, i, ha, hb⟩
  have hle : ((iid ν N₂).map proj).toOuterMeasure {x | HasCrossCollision x} ≤
      (iid ν N₂).toOuterMeasure {x | HasCrossCollision x} := by
    rw [PMF.toOuterMeasure_map_apply]
    exact (iid ν N₂).toOuterMeasure.mono hsub
  rw [hmap] at hle
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle

private theorem no_crossCollision_block_pow {n : ℕ} (ν : PMF (Fin n × Bool)) (R M : ℕ) :
    ((iid ν (R * M)).toOuterMeasure {x | ¬HasCrossCollision x}).toReal ≤
    ((iid ν M).toOuterMeasure {x | ¬HasCrossCollision x}).toReal ^ R := by
  let eIdx : Fin (R * M) ≃ Fin R × Fin M :=
    { toFun := fun k ↦
        have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at k; exact k.elim0
        have hlt : k.val < M * R := Nat.mul_comm R M ▸ k.isLt
        (⟨k.val / M, Nat.div_lt_of_lt_mul hlt⟩, ⟨k.val % M, Nat.mod_lt k.val hM⟩)
      invFun := fun p ↦ ⟨p.1.val * M + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
      left_inv := fun k ↦ by
        ext; dsimp; exact Nat.div_add_mod' k.val M
      right_inv := fun ⟨r, m⟩ ↦ by
        have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by have := m.isLt; omega
        apply Prod.ext
        · ext; dsimp; rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt m.isLt, add_zero]
        · ext; dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt] }
  let e : (Fin (R * M) → Fin n × Bool) ≃ (Fin R → Fin M → Fin n × Bool) :=
    { toFun := fun x r m ↦ x (eIdx.symm (r, m))
      invFun := fun y k ↦ y (eIdx k).1 (eIdx k).2
      left_inv := fun x ↦ by funext k; simp
      right_inv := fun y ↦ by funext r m; simp }
  have hsub : {x : Fin (R * M) → Fin n × Bool | ¬HasCrossCollision x} ⊆
      {x | ∀ r : Fin R, ¬HasCrossCollision (e x r)} := by
    intro x hx r ⟨a, b, i, ha, hb⟩
    exact hx ⟨eIdx.symm (r, a), eIdx.symm (r, b), i, ha, hb⟩
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((iid ν (R * M)).toOuterMeasure.mono hsub)
  refine hmono.trans_eq ?_
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hprod_iid : ∀ y : Fin R → Fin M → Fin n × Bool,
      (iid ν (R * M) (e.symm y)).toReal = ∏ r : Fin R, (iid ν M (y r)).toReal := by
    intro y
    rw [iid_apply, ENNReal.toReal_prod, ← Equiv.prod_comp eIdx.symm, Fintype.prod_prod_type]
    refine prod_congr rfl fun r _ ↦ ?_
    rw [iid_apply, ENNReal.toReal_prod]
    refine prod_congr rfl fun m _ ↦ ?_
    change (ν (y (eIdx (eIdx.symm (r, m))).1 (eIdx (eIdx.symm (r, m))).2)).toReal = _
    rw [Equiv.apply_symm_apply]
  rw [← Equiv.sum_comp e.symm]
  simp_rw [hprod_iid]
  have hmem_eq : ∀ y : Fin R → Fin M → Fin n × Bool,
      (e.symm y ∈ {x : Fin (R * M) → Fin n × Bool | ∀ r : Fin R, ¬HasCrossCollision (e x r)}) ↔
      (∀ r : Fin R, ¬HasCrossCollision (y r)) := by
    intro y; simp only [Set.mem_ofPred_eq, Equiv.apply_symm_apply]
  have hite : ∀ y : Fin R → Fin M → Fin n × Bool,
      (if ∀ r : Fin R, ¬HasCrossCollision (y r) then (1 : ℝ) else 0) =
      ∏ r : Fin R, if ¬HasCrossCollision (y r) then (1 : ℝ) else 0 := by
    intro y
    by_cases h : ∀ r : Fin R, ¬HasCrossCollision (y r)
    · rw [ite_eq_left h]
      exact (prod_eq_one fun r _ ↦ ite_eq_left (h r)).symm
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨r, hr⟩ := h
      exact (prod_eq_zero (Finset.mem_univ r) (ite_eq_right (not_not.mpr hr))).symm
  simp_rw [hmem_eq, hite, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin R) (u : Fin M → Fin n × Bool) ↦
    (iid ν M u).toReal * if ¬HasCrossCollision u then (1 : ℝ) else 0),
    prod_const, card_univ, Fintype.card_fin]
  congr 1
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  rfl

/-! ### Weighted second-moment bound for one block -/

private theorem single_block_no_crossCollision_le_half {n M : ℕ} (hM : 2 ≤ M)
    {p₀ p₁ : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p₀ i) (hp1 : ∀ i, 0 ≤ p₁ i)
    (hs0 : ∑ i, p₀ i = 1) (hs1 : ∑ i, p₁ i = 1)
    (hS2 : 4 ≤ (M : ℝ) * (M - 1 : ℝ) *
      ∑ i : Fin n, min (p₀ i / 2) (p₁ i / 2) ^ 2) :
    ((iid (pairMixturePMF p₀ p₁ hp0 hp1 hs0 hs1) M).toOuterMeasure
      {x | ¬HasCrossCollision x}).toReal ≤ 1 / 2 := by
  classical
  let ν := pairMixturePMF p₀ p₁ hp0 hp1 hs0 hs1
  let r : Fin n → ℝ := fun i ↦ p₀ i / 2
  let s : Fin n → ℝ := fun i ↦ p₁ i / 2
  let q : Fin n → ℝ := fun i ↦ min (r i) (s i)
  have hν0 : ∀ i, (ν (i, false)).toReal = r i := pairMixturePMF_toReal_false p₀ p₁ hp0 hp1 hs0 hs1
  have hν1 : ∀ i, (ν (i, true)).toReal = s i := pairMixturePMF_toReal_true p₀ p₁ hp0 hp1 hs0 hs1
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ le_min (div_nonneg (hp0 i) (by norm_num))
    (div_nonneg (hp1 i) (by norm_num))
  have hq_le_r : ∀ i, q i ≤ r i := fun i ↦ min_le_left _ _
  have hq_le_s : ∀ i, q i ≤ s i := fun i ↦ min_le_right _ _
  by_cases hheavy : ∃ i : Fin n, (3 : ℝ) / (2 * M) ≤ q i
  · obtain ⟨i₀, hi₀⟩ := hheavy
    have hsub : {x : Fin M → Fin n × Bool | ¬HasCrossCollision x} ⊆
        {x | ∀ a, x a ≠ (i₀, false)} ∪ {x | ∀ a, x a ≠ (i₀, true)} := by
      intro x hx
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_forall, not_ne_iff] at h
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
      exact hx ⟨a, b, i₀, ha, hb⟩
    have htot := ((iid ν M).toOuterMeasure.mono hsub).trans
      (measure_union_le (μ := (iid ν M).toOuterMeasure)
        {x : Fin M → Fin n × Bool | ∀ a, x a ≠ (i₀, false)}
        {x : Fin M → Fin n × Bool | ∀ a, x a ≠ (i₀, true)})
    have hreal : ((iid ν M).toOuterMeasure {x | ¬HasCrossCollision x}).toReal ≤
        ((iid ν M).toOuterMeasure {x | ∀ a, x a ≠ (i₀, false)}).toReal +
        ((iid ν M).toOuterMeasure {x | ∀ a, x a ≠ (i₀, true)}).toReal := by
      rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) htot
    rw [iid_avoid_prob, iid_avoid_prob, hν0, hν1] at hreal
    have h1 : (1 - r i₀) ^ M ≤ Real.exp (-(3 / 2 : ℝ)) := by
      have hr1 : r i₀ ≤ 1 := by
        have hle : p₀ i₀ ≤ ∑ i, p₀ i := single_le_sum (fun i _ ↦ hp0 i) (Finset.mem_univ i₀)
        change p₀ i₀ / 2 ≤ 1; linarith
      have hbase : 1 - r i₀ ≤ Real.exp (-r i₀) := by linarith [Real.add_one_le_exp (-r i₀)]
      calc (1 - r i₀) ^ M ≤ (Real.exp (-r i₀)) ^ M := pow_le_pow_left₀ (by linarith) hbase M
        _ = Real.exp (-(M * r i₀)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(3 / 2 : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
            have hMq : (3 / 2 : ℝ) ≤ M * q i₀ := by
              have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hi₀
              linarith
            nlinarith [hq_le_r i₀]
    have h2 : (1 - s i₀) ^ M ≤ Real.exp (-(3 / 2 : ℝ)) := by
      have hs_le : s i₀ ≤ 1 := by
        have hle : p₁ i₀ ≤ ∑ i, p₁ i := single_le_sum (fun i _ ↦ hp1 i) (Finset.mem_univ i₀)
        change p₁ i₀ / 2 ≤ 1; linarith
      have hbase : 1 - s i₀ ≤ Real.exp (-s i₀) := by linarith [Real.add_one_le_exp (-s i₀)]
      calc (1 - s i₀) ^ M ≤ (Real.exp (-s i₀)) ^ M := pow_le_pow_left₀ (by linarith) hbase M
        _ = Real.exp (-(M * s i₀)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(3 / 2 : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
            have hMq : (3 / 2 : ℝ) ≤ M * q i₀ := by
              have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hi₀
              linarith
            nlinarith [hq_le_s i₀]
    have hexp4 : 2 * Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (16 : ℝ) ≤ Real.exp (3 : ℝ) := by
        have : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
      have hhalf : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
        have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp (3 : ℝ) := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (3 / 2 : ℝ)]
      rw [Real.exp_neg]
      have hpos := Real.exp_pos (3 / 2 : ℝ)
      rw [show 2 * (Real.exp (3 / 2 : ℝ))⁻¹ = 2 / Real.exp (3 / 2 : ℝ) by ring, div_le_iff₀ hpos]
      linarith
    linarith
  · push Not at hheavy
    let c : Fin n → ℝ := fun i ↦ if q i = 0 then 0 else q i ^ 2 / (r i * s i)
    have hc_le_one : ∀ i, c i ≤ 1 := fun i ↦ by
      simp only [c]; split_ifs with hq0
      · norm_num
      · have hqpos : 0 < q i := lt_of_le_of_ne (hq_nn i) (Ne.symm hq0)
        have hrpos : 0 < r i := lt_of_lt_of_le hqpos (hq_le_r i)
        have hspos : 0 < s i := lt_of_lt_of_le hqpos (hq_le_s i)
        rw [div_le_one (mul_pos hrpos hspos)]
        nlinarith [hq_le_r i, hq_le_s i]
    have hcrs : ∀ i, c i * r i * s i = q i ^ 2 := fun i ↦ by
      simp only [c]; split_ifs with hq0
      · simp [hq0]
      · have hqpos : 0 < q i := lt_of_le_of_ne (hq_nn i) (Ne.symm hq0)
        have hrpos : 0 < r i := lt_of_lt_of_le hqpos (hq_le_r i)
        have hspos : 0 < s i := lt_of_lt_of_le hqpos (hq_le_s i)
        field_simp [hrpos.ne', hspos.ne']
    have hcr : ∀ i, c i * r i ≤ q i := fun i ↦ by
      simp only [c]; split_ifs with hq0
      · simp [hq0]
      · have hqpos : 0 < q i := lt_of_le_of_ne (hq_nn i) (Ne.symm hq0)
        have hrpos : 0 < r i := lt_of_lt_of_le hqpos (hq_le_r i)
        have hspos : 0 < s i := lt_of_lt_of_le hqpos (hq_le_s i)
        rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hrpos hspos)]
        have h1 : q i * r i * q i ≤ q i * r i * s i :=
          mul_le_mul_of_nonneg_left (hq_le_s i) (mul_nonneg hqpos.le hrpos.le)
        linarith
    have hcs_le : ∀ i, c i * s i ≤ q i := fun i ↦ by
      simp only [c]; split_ifs with hq0
      · simp [hq0]
      · have hqpos : 0 < q i := lt_of_le_of_ne (hq_nn i) (Ne.symm hq0)
        have hrpos : 0 < r i := lt_of_lt_of_le hqpos (hq_le_r i)
        have hspos : 0 < s i := lt_of_lt_of_le hqpos (hq_le_s i)
        rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hrpos hspos)]
        have h1 : q i * s i * q i ≤ q i * s i * r i :=
          mul_le_mul_of_nonneg_left (hq_le_r i) (mul_nonneg hqpos.le hspos.le)
        linarith
    let S2 : ℝ := ∑ i : Fin n, q i ^ 2
    let W : (Fin M → Fin n × Bool) → Fin M → Fin M → ℝ := fun x a b ↦
      ∑ i : Fin n, if x a = (i, false) ∧ x b = (i, true) then c i else 0
    let Z : (Fin M → Fin n × Bool) → ℝ := fun x ↦
      ∑ a : Fin M, ∑ b ∈ Finset.univ.erase a, W x a b
    have hZ_zero_of_no : ∀ x, ¬HasCrossCollision x → Z x = 0 := by
      intro x hx
      refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun i _ ↦ ?_
      split_ifs with h
      · exfalso; exact hx ⟨a, b, i, h.1, h.2⟩
      · rfl
    have hEW : ∀ (a b : Fin M), a ≠ b →
        ∑ x : Fin M → Fin n × Bool, (iid ν M x).toReal * W x a b = S2 := by
      intro a b hab
      simp only [W, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_iid_pair_ite ν hab (i, false) (i, true) (c i), hν0, hν1]
      linarith [hcrs i]
    have hEZ : ∑ x : Fin M → Fin n × Bool, (iid ν M x).toReal * Z x =
        (M : ℝ) * (M - 1 : ℝ) * S2 := by
      simp only [Z, mul_sum]
      rw [sum_comm]
      have hinner : ∀ a : Fin M,
          ∑ x : Fin M → Fin n × Bool, ∑ b ∈ Finset.univ.erase a, (iid ν M x).toReal * W x a b =
          (M - 1 : ℝ) * S2 := by
        intro a
        rw [sum_comm]
        have hconst : ∀ b ∈ Finset.univ.erase a,
            ∑ x : Fin M → Fin n × Bool, (iid ν M x).toReal * W x a b = S2 :=
          fun b hb ↦ hEW a b (ne_of_mem_erase hb).symm
        rw [sum_congr rfl hconst, sum_const, card_erase_of_mem (Finset.mem_univ a), card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hEWW : ∀ (a b d e : Fin M), a ≠ b → d ≠ e →
        ∑ x : Fin M → Fin n × Bool, (iid ν M x).toReal * (W x a b * W x d e) ≤
        if a = d ∧ b = e then S2
        else if a = d ∨ b = e then ∑ i : Fin n, q i ^ 3
        else if a = e ∨ b = d then 0
        else S2 ^ 2 := by
      intro a b d e hab hde
      have hexp : ∀ x, W x a b * W x d e =
          ∑ i : Fin n, ∑ j : Fin n,
            if (x a = (i, false) ∧ x b = (i, true)) ∧ (x d = (j, false) ∧ x e = (j, true))
            then c i * c j else 0 := by
        intro x
        simp only [W]
        rw [Finset.sum_mul_sum]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        by_cases h1 : x a = (i, false) ∧ x b = (i, true) <;>
          by_cases h2 : x d = (j, false) ∧ x e = (j, true) <;> simp [h1, h2]
      simp_rw [hexp, mul_sum]
      by_cases had : a = d
      · subst had
        by_cases hbe : b = e
        · subst hbe
          simp only [and_self, ↓reduceIte]
          rw [sum_comm]
          have hdiag : ∀ i : Fin n,
              ∑ x, ∑ j : Fin n, (iid ν M x).toReal *
                (if (x a = (i, false) ∧ x b = (i, true)) ∧ (x a = (j, false) ∧ x b = (j, true))
                 then c i * c j else 0) = c i * c i * r i * s i := by
            intro i
            rw [sum_comm, sum_eq_single i]
            · simp_rw [and_self]
              rw [sum_iid_pair_ite ν hab (i, false) (i, true) (c i * c i), hν0, hν1]
              ring
            · intro j _ hji
              refine sum_eq_zero fun x _ ↦ ?_
              split_ifs with h
              · exfalso; exact hji (Prod.mk.inj (h.1.1.symm.trans h.2.1)).1.symm
              · simp
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hdiag]
          refine sum_le_sum fun i _ ↦ ?_
          have h1 : c i * c i * r i * s i = c i * (c i * r i * s i) := by ring
          rw [h1, hcrs i]
          exact mul_le_of_le_one_left (sq_nonneg _) (hc_le_one i)
        · simp only [hbe, and_false, ↓reduceIte, true_or]
          rw [sum_comm]
          have hdiag : ∀ i : Fin n,
              ∑ x, ∑ j : Fin n, (iid ν M x).toReal *
                (if (x a = (i, false) ∧ x b = (i, true)) ∧ (x a = (j, false) ∧ x e = (j, true))
                 then c i * c j else 0) = c i * c i * r i * s i * s i := by
            intro i
            rw [sum_comm, sum_eq_single i]
            · have hf : ∀ x : Fin M → Fin n × Bool,
                  (if (x a = (i, false) ∧ x b = (i, true)) ∧ (x a = (i, false) ∧ x e = (i, true))
                   then c i * c i else 0) =
                  if x a = (i, false) ∧ x b = (i, true) ∧ x e = (i, true)
                  then c i * c i else 0 := by
                intro x
                exact if_congr (by tauto) rfl rfl
              simp_rw [hf]
              rw [sum_iid_triple_ite ν hab hde hbe (i, false) (i, true) (i, true) (c i * c i),
                hν0, hν1]
              ring
            · intro j _ hji
              refine sum_eq_zero fun x _ ↦ ?_
              split_ifs with h
              · exfalso; exact hji (Prod.mk.inj (h.1.1.symm.trans h.2.1)).1.symm
              · simp
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hdiag]
          refine sum_le_sum fun i _ ↦ ?_
          calc c i * c i * r i * s i * s i
              = (c i * s i) * (c i * r i * s i) := by ring
            _ = (c i * s i) * q i ^ 2 := by rw [hcrs i]
            _ ≤ q i * q i ^ 2 := mul_le_mul_of_nonneg_right (hcs_le i) (sq_nonneg _)
            _ = q i ^ 3 := by ring
      · by_cases hbe : b = e
        · subst hbe
          simp only [had, false_and, ↓reduceIte, or_true]
          rw [sum_comm]
          have hdiag : ∀ i : Fin n,
              ∑ x, ∑ j : Fin n, (iid ν M x).toReal *
                (if (x a = (i, false) ∧ x b = (i, true)) ∧ (x d = (j, false) ∧ x b = (j, true))
                 then c i * c j else 0) = c i * c i * r i * r i * s i := by
            intro i
            rw [sum_comm, sum_eq_single i]
            · have hf : ∀ x : Fin M → Fin n × Bool,
                  (if (x a = (i, false) ∧ x b = (i, true)) ∧ (x d = (i, false) ∧ x b = (i, true))
                   then c i * c i else 0) =
                  if x a = (i, false) ∧ x b = (i, true) ∧ x d = (i, false)
                  then c i * c i else 0 := by
                intro x
                exact if_congr (by tauto) rfl rfl
              simp_rw [hf]
              rw [sum_iid_triple_ite ν hab had (Ne.symm hde)
                (i, false) (i, true) (i, false) (c i * c i), hν0, hν1]
              ring
            · intro j _ hji
              refine sum_eq_zero fun x _ ↦ ?_
              split_ifs with h
              · exfalso; exact hji (Prod.mk.inj (h.1.2.symm.trans h.2.2)).1.symm
              · simp
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hdiag]
          refine sum_le_sum fun i _ ↦ ?_
          calc c i * c i * r i * r i * s i
              = (c i * r i) * (c i * r i * s i) := by ring
            _ = (c i * r i) * q i ^ 2 := by rw [hcrs i]
            _ ≤ q i * q i ^ 2 := mul_le_mul_of_nonneg_right (hcr i) (sq_nonneg _)
            _ = q i ^ 3 := by ring
        · by_cases hcross : a = e ∨ b = d
          · simp only [had, hbe, false_and, or_self, ↓reduceIte, hcross]
            refine le_of_eq (sum_eq_zero fun x _ ↦ sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_)
            split_ifs with h
            · exfalso
              rcases hcross with rfl | rfl
              · have := h.1.1.symm.trans h.2.2; simp at this
              · have := h.1.2.symm.trans h.2.1; simp at this
            · simp
          · push Not at hcross
            simp only [had, hbe, false_and, or_self, hcross.1, hcross.2, ↓reduceIte]
            rw [sum_comm]
            have hterm : ∀ i : Fin n,
                ∑ x, ∑ j : Fin n, (iid ν M x).toReal *
                  (if (x a = (i, false) ∧ x b = (i, true)) ∧ (x d = (j, false) ∧ x e = (j, true))
                   then c i * c j else 0) = q i ^ 2 * S2 := by
              intro i
              rw [sum_comm]
              have hinner : ∀ j : Fin n,
                  ∑ x, (iid ν M x).toReal *
                    (if (x a = (i, false) ∧ x b = (i, true)) ∧ (x d = (j, false) ∧ x e = (j, true))
                     then c i * c j else 0) = q i ^ 2 * q j ^ 2 := by
                intro j
                rw [sum_iid_quad_ite ν hab had hcross.1 hcross.2 hbe hde
                  (i, false) (i, true) (j, false) (j, true) (c i) (c j),
                  hν0 i, hν1 i, hν0 j, hν1 j]
                calc r i * c i * s i * (r j * c j * s j)
                    = (c i * r i * s i) * (c j * r j * s j) := by ring
                  _ = q i ^ 2 * q j ^ 2 := by rw [hcrs i, hcrs j]
              simp_rw [hinner, ← mul_sum]
              rfl
            simp_rw [hterm, ← sum_mul]
            exact le_of_eq (by rw [sq])
    have hS3 : ∑ i : Fin n, q i ^ 3 ≤ ((3 : ℝ) / (2 * M)) * S2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have hi := (hheavy i).le
      nlinarith [sq_nonneg (q i)]
    have hEZ2 : ∑ x : Fin M → Fin n × Bool, (iid ν M x).toReal * Z x ^ 2 ≤
        ((M : ℝ) * (M - 1 : ℝ) * S2) ^ 2 +
        2 * (M : ℝ) * (M - 1 : ℝ) * (M - 2 : ℝ) * (∑ i : Fin n, q i ^ 3) +
        (M : ℝ) * (M - 1 : ℝ) * S2 := by
      have hsq : ∀ x, Z x ^ 2 =
          ∑ a : Fin M, ∑ b ∈ Finset.univ.erase a,
            ∑ d : Fin M, ∑ e ∈ Finset.univ.erase d, W x a b * W x d e := by
        intro x
        simp only [Z, sq]
        rw [sum_mul]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun b _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun d _ ↦ mul_sum _ _ _
      have hstep_lhs : ∑ x : Fin M → Fin n × Bool, (iid ν M x).toReal * Z x ^ 2 =
          ∑ x : Fin M → Fin n × Bool, ∑ a : Fin M, ∑ b ∈ Finset.univ.erase a,
            ∑ d : Fin M, ∑ e ∈ Finset.univ.erase d,
              (iid ν M x).toReal * (W x a b * W x d e) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [hsq x]
        simp_rw [mul_sum]
      rw [hstep_lhs, sum_comm]
      have hpull : ∀ a : Fin M,
          ∑ x, ∑ b ∈ Finset.univ.erase a, ∑ d : Fin M, ∑ e ∈ Finset.univ.erase d,
            (iid ν M x).toReal * (W x a b * W x d e) =
          ∑ b ∈ Finset.univ.erase a, ∑ d : Fin M, ∑ e ∈ Finset.univ.erase d,
            ∑ x, (iid ν M x).toReal * (W x a b * W x d e) := by
        intro a; rw [sum_comm]
        refine sum_congr rfl fun b _ ↦ ?_
        rw [sum_comm]; exact sum_congr rfl fun d _ ↦ sum_comm
      simp_rw [hpull]
      have hle_sum :
          ∑ a : Fin M, ∑ b ∈ Finset.univ.erase a, ∑ d : Fin M, ∑ e ∈ Finset.univ.erase d,
            ∑ x, (iid ν M x).toReal * (W x a b * W x d e) ≤
          ∑ a : Fin M, ∑ b ∈ Finset.univ.erase a, ∑ d : Fin M, ∑ e ∈ Finset.univ.erase d,
            (if a = d ∧ b = e then S2
             else if a = d ∨ b = e then ∑ i : Fin n, q i ^ 3
             else if a = e ∨ b = d then 0
             else S2 ^ 2) :=
        sum_le_sum fun a _ ↦ sum_le_sum fun b hb ↦ sum_le_sum fun d _ ↦ sum_le_sum fun e he ↦
          hEWW a b d e (ne_of_mem_erase hb).symm (ne_of_mem_erase he).symm
      refine hle_sum.trans ?_
      have hinner_cnt : ∀ (a : Fin M) (b : Fin M), a ≠ b →
          ∑ d : Fin M, ∑ e ∈ Finset.univ.erase d,
            (if a = d ∧ b = e then S2
             else if a = d ∨ b = e then ∑ i : Fin n, q i ^ 3
             else if a = e ∨ b = d then 0
             else S2 ^ 2) ≤
          S2 + 2 * (M - 2 : ℝ) * (∑ i : Fin n, q i ^ 3) + (M : ℝ) * (M - 1 : ℝ) * S2 ^ 2 := by
        intro a b hab
        have hpt : ∀ d : Fin M, ∀ e ∈ Finset.univ.erase d,
            (if a = d ∧ b = e then S2
             else if a = d ∨ b = e then ∑ i : Fin n, q i ^ 3
             else if a = e ∨ b = d then 0
             else S2 ^ 2) ≤
            (if d = a ∧ e = b then S2 else 0) +
            (if d = a ∧ e ≠ b then ∑ i : Fin n, q i ^ 3 else 0) +
            (if d ≠ a ∧ e = b then ∑ i : Fin n, q i ^ 3 else 0) +
            S2 ^ 2 := by
          intro d e _
          by_cases had : a = d <;> by_cases hbe : b = e
          · subst had; subst hbe; simp [sq_nonneg S2]
          · subst had; have hbe' : e ≠ b := Ne.symm hbe; simp [hbe, hbe', sq_nonneg S2]
          · subst hbe; have had' : d ≠ a := Ne.symm had; simp [had, had', sq_nonneg S2]
          · have had' : d ≠ a := Ne.symm had
            have hbe' : e ≠ b := Ne.symm hbe
            simp only [had, hbe, had', hbe', and_self, and_false, false_and, or_self, ↓reduceIte,
              add_zero, zero_add]
            split_ifs <;> nlinarith [sq_nonneg S2]
        refine (sum_le_sum fun d _ ↦ sum_le_sum fun e he ↦ hpt d e he).trans ?_
        simp_rw [sum_add_distrib]
        have h1 : ∑ d : Fin M, ∑ e ∈ Finset.univ.erase d,
            (if d = a ∧ e = b then S2 else 0) = S2 := by
          rw [sum_eq_single a]
          · rw [sum_eq_single b]
            · simp
            · intro e _ heb; simp [heb]
            · intro h; exact absurd (mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) h
          · intro d _ hda; exact sum_eq_zero fun e _ ↦ by simp [hda]
          · intro h; exact absurd (Finset.mem_univ a) h
        have h2 : ∑ d : Fin M, ∑ e ∈ Finset.univ.erase d,
            (if d = a ∧ e ≠ b then ∑ i : Fin n, q i ^ 3 else 0) =
            (M - 2 : ℝ) * ∑ i : Fin n, q i ^ 3 := by
          rw [sum_eq_single a]
          · simp only [true_and]
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            congr 1
            have hf : ((Finset.univ : Finset (Fin M)).erase a).filter (fun e ↦ e ≠ b) =
                ((Finset.univ : Finset (Fin M)).erase a).erase b := by
              ext e; simp [mem_erase, and_comm]
            rw [hf, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
              card_erase_of_mem (Finset.mem_univ a), card_univ, Fintype.card_fin]
            have : (M - 1 - 1 : ℕ) = M - 2 := by omega
            rw [this, Nat.cast_sub hM]; norm_num
          · intro d _ hda; exact sum_eq_zero fun e _ ↦ by simp [hda]
          · intro h; exact absurd (Finset.mem_univ a) h
        have h3 : ∑ d : Fin M, ∑ e ∈ Finset.univ.erase d,
            (if d ≠ a ∧ e = b then ∑ i : Fin n, q i ^ 3 else 0) =
            (M - 2 : ℝ) * ∑ i : Fin n, q i ^ 3 := by
          have hinner : ∀ d : Fin M,
              ∑ e ∈ Finset.univ.erase d, (if d ≠ a ∧ e = b then ∑ i : Fin n, q i ^ 3 else 0) =
              if d ≠ a ∧ d ≠ b then ∑ i : Fin n, q i ^ 3 else 0 := by
            intro d
            by_cases hda : d = a
            · simp [hda]
            · by_cases hdb : d = b
              · subst hdb
                simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
                exact sum_eq_zero fun e he ↦ by simp [ne_of_mem_erase he]
              · simp only [hda, hdb, ne_eq, not_false_eq_true, and_self, ↓reduceIte, true_and]
                rw [sum_eq_single b]
                · simp
                · intro e _ heb; simp [heb]
                · intro h; exact absurd (mem_erase.mpr ⟨Ne.symm hdb, Finset.mem_univ b⟩) h
          simp_rw [hinner, ← sum_filter, sum_const, nsmul_eq_mul]
          congr 1
          have hf : (Finset.univ : Finset (Fin M)).filter (fun d ↦ d ≠ a ∧ d ≠ b) =
              ((Finset.univ : Finset (Fin M)).erase a).erase b := by
            ext d; simp [mem_erase, and_comm]
          rw [hf, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            card_erase_of_mem (Finset.mem_univ a), card_univ, Fintype.card_fin]
          have : (M - 1 - 1 : ℕ) = M - 2 := by omega
          rw [this, Nat.cast_sub hM]; norm_num
        have h4 : ∑ d : Fin M, ∑ _e ∈ Finset.univ.erase d, S2 ^ 2 =
            (M : ℝ) * (M - 1 : ℝ) * S2 ^ 2 := by
          simp_rw [sum_const, card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin,
            nsmul_eq_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
          ring
        rw [h1, h2, h3, h4]; ring_nf; exact le_rfl
      refine (sum_le_sum fun a _ ↦ sum_le_sum fun b hb ↦
        hinner_cnt a b (ne_of_mem_erase hb).symm).trans_eq ?_
      simp_rw [sum_const, card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      ring
    have hPZ : ((M : ℝ) * (M - 1 : ℝ) * S2) ^ 2 ≤
        ((iid ν M).toOuterMeasure {x | HasCrossCollision x}).toReal *
        (∑ x : Fin M → Fin n × Bool, (iid ν M x).toReal * Z x ^ 2) := by
      rw [← hEZ, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M → Fin n × Bool))
        (fun x ↦ Real.sqrt (iid ν M x).toReal * if HasCrossCollision x then (1 : ℝ) else 0)
        (fun x ↦ Real.sqrt (iid ν M x).toReal * Z x)
      have hL : (∑ x, (Real.sqrt (iid ν M x).toReal * if HasCrossCollision x then (1 : ℝ) else 0) *
          (Real.sqrt (iid ν M x).toReal * Z x)) = ∑ x, (iid ν M x).toReal * Z x := by
        refine sum_congr rfl fun x _ ↦ ?_
        by_cases hx : HasCrossCollision x
        · simp only [hx, ↓reduceIte, mul_one]
          calc Real.sqrt (iid ν M x).toReal * (Real.sqrt (iid ν M x).toReal * Z x)
              = (Real.sqrt (iid ν M x).toReal * Real.sqrt (iid ν M x).toReal) * Z x := by ring
            _ = (iid ν M x).toReal * Z x := by rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
        · simp [hx, hZ_zero_of_no x hx]
      have hR1 : (∑ x, (Real.sqrt (iid ν M x).toReal *
            if HasCrossCollision x then (1 : ℝ) else 0) ^ 2) =
          ∑ x, (iid ν M x).toReal * if x ∈ {x | HasCrossCollision x} then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> norm_num
      have hR2 : (∑ x, (Real.sqrt (iid ν M x).toReal * Z x) ^ 2) =
          ∑ x, (iid ν M x).toReal * Z x ^ 2 := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      rwa [hL, hR1, hR2] at hcs
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hM1 : (0 : ℝ) < M - 1 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hM2 : (0 : ℝ) ≤ M - 2 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hS2_pos : 0 < (M : ℝ) * (M - 1 : ℝ) * S2 := by linarith
    have hEZ2_le : ∑ x : Fin M → Fin n × Bool, (iid ν M x).toReal * Z x ^ 2 ≤
        2 * ((M : ℝ) * (M - 1 : ℝ) * S2) ^ 2 := by
      have h3 : 2 * (M : ℝ) * (M - 1 : ℝ) * (M - 2 : ℝ) * (∑ i : Fin n, q i ^ 3) ≤
          3 * (M : ℝ) * (M - 1 : ℝ) * S2 := by
        calc 2 * (M : ℝ) * (M - 1 : ℝ) * (M - 2 : ℝ) * (∑ i : Fin n, q i ^ 3)
            ≤ 2 * (M : ℝ) * (M - 1 : ℝ) * (M - 2 : ℝ) * (((3 : ℝ) / (2 * M)) * S2) := by gcongr
          _ = 3 * (M - 2 : ℝ) * (M - 1 : ℝ) * S2 := by field_simp [hMpos.ne']
          _ ≤ 3 * (M : ℝ) * (M - 1 : ℝ) * S2 := by
              have hS2_nn : 0 ≤ S2 := sum_nonneg fun i _ ↦ sq_nonneg _
              nlinarith
      nlinarith
    have hp_ge : (1 / 2 : ℝ) ≤ ((iid ν M).toOuterMeasure {x | HasCrossCollision x}).toReal := by
      have h1 : ((M : ℝ) * (M - 1 : ℝ) * S2) ^ 2 ≤
          ((iid ν M).toOuterMeasure {x | HasCrossCollision x}).toReal *
          (2 * ((M : ℝ) * (M - 1 : ℝ) * S2) ^ 2) :=
        hPZ.trans (mul_le_mul_of_nonneg_left hEZ2_le ENNReal.toReal_nonneg)
      nlinarith [sq_pos_of_pos hS2_pos]
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (iid ν M)
      {x : Fin M → Fin n × Bool | HasCrossCollision x}
    have hceq : ({x : Fin M → Fin n × Bool | HasCrossCollision x})ᶜ =
        {x | ¬HasCrossCollision x} := rfl
    rw [hceq] at hcomp
    linarith

/-- **Lemma A.1 (Birthday paradox)** (`lem:birthday`):
given `ε, δ ∈ (0, 1)` and distributions `p₀, p₁` on `Fin n` with `∑ |p₀ i - p₁ i| ≤ 2 - ε`,
in `N = 64 * ⌈(4ε)⁻¹ log(2 / δ) √n⌉₊` independent samples from the mixture `ν`, with probability
at least `1 - δ` there exist two sampled pairs `(i, false)` and `(i, true)`. -/
theorem birthday_cross_collision {n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {p₀ p₁ : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p₀ i) (hp1 : ∀ i, 0 ≤ p₁ i)
    (hs0 : ∑ i, p₀ i = 1) (hs1 : ∑ i, p₁ i = 1)
    (hl1 : ∑ i, |p₀ i - p₁ i| ≤ 2 - ε) :
    let N := 64 * ⌈(4 * ε)⁻¹ * Real.log (2 / δ) * Real.sqrt n⌉₊
    1 - δ ≤ ((iid (pairMixturePMF p₀ p₁ hp0 hp1 hs0 hs1) N).toOuterMeasure
      {x | HasCrossCollision x}).toReal := by
  intro N
  set ν := pairMixturePMF p₀ p₁ hp0 hp1 hs0 hs1
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn : n = 0 := by omega
    subst hn
    simp at hs0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have hsqn_ge : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn1
  have hsum_q : ε / 4 ≤ ∑ i : Fin n, min (p₀ i / 2) (p₁ i / 2) := by
    have hpt : ∀ i : Fin n, min (p₀ i / 2) (p₁ i / 2) =
        (p₀ i + p₁ i - |p₀ i - p₁ i|) / 4 := by
      intro i
      rcases le_total (p₀ i) (p₁ i) with h | h
      · rw [min_eq_left (by linarith), abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [hpt, ← sum_div, sum_sub_distrib, sum_add_distrib, hs0, hs1]
    linarith
  have hS2_lb : ε ^ 2 / (16 * n) ≤ ∑ i : Fin n, min (p₀ i / 2) (p₁ i / 2) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ min (p₀ i / 2) (p₁ i / 2))
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * n)]
    have hsq : (ε / 4) ^ 2 ≤ (∑ i : Fin n, min (p₀ i / 2) (p₁ i / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_q 2
    nlinarith
  set R : ℕ := ⌈Real.logb 2 (1 / δ)⌉₊
  have hlog_pos : 0 < Real.logb 2 (1 / δ) :=
    Real.logb_pos (by norm_num) (one_lt_one_div hδ0 hδ1)
  have hR_pos : 0 < R := Nat.ceil_pos.mpr hlog_pos
  have hR_lt : (R : ℝ) < Real.log (2 / δ) / Real.log 2 := by
    have h1 : (R : ℝ) < Real.logb 2 (1 / δ) + 1 := Nat.ceil_lt_add_one hlog_pos.le
    have h2 : Real.logb 2 (1 / δ) + 1 = Real.log (2 / δ) / Real.log 2 := by
      rw [Real.logb, show (2 / δ : ℝ) = 2 * (1 / δ) by ring,
        Real.log_mul two_ne_zero (one_div_pos.mpr hδ0).ne']
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2]
      ring
    linarith
  set s := Real.sqrt n / ε
  have hs_gt : 1 < s := by
    rw [one_lt_div hε0]
    linarith
  have hN_ge : 16 * Real.log (2 / δ) * s ≤ N := by
    have hceil : (4 * ε)⁻¹ * Real.log (2 / δ) * Real.sqrt n ≤
        (⌈(4 * ε)⁻¹ * Real.log (2 / δ) * Real.sqrt n⌉₊ : ℝ) := Nat.le_ceil _
    have hN_cast : (N : ℝ) = 64 * (⌈(4 * ε)⁻¹ * Real.log (2 / δ) * Real.sqrt n⌉₊ : ℝ) := by
      simp [N]
    rw [hN_cast]
    calc 16 * Real.log (2 / δ) * s
        = 64 * ((4 * ε)⁻¹ * Real.log (2 / δ) * Real.sqrt n) := by
          simp only [s]; field_simp [hε0.ne']; ring
      _ ≤ 64 * (⌈(4 * ε)⁻¹ * Real.log (2 / δ) * Real.sqrt n⌉₊ : ℝ) := by gcongr
  set M : ℕ := N / R
  have hlog2_gt : (11 / 16 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hNR_gt : 11 * s < (N : ℝ) / (R : ℝ) := by
    have hRpos' : (0 : ℝ) < R := by exact_mod_cast hR_pos
    rw [lt_div_iff₀ hRpos']
    have h1 : 16 * Real.log 2 * (R : ℝ) < 16 * Real.log (2 / δ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have := (lt_div_iff₀ hlog2_pos).mp hR_lt
      linarith
    have h2 : 11 * (R : ℝ) < 16 * Real.log 2 * (R : ℝ) := by nlinarith
    nlinarith
  have hM_gt : 10 * s < (M : ℝ) := by
    have hdiv : (N : ℝ) / (R : ℝ) - 1 < (M : ℝ) := by
      have hRpos' : (0 : ℝ) < R := by exact_mod_cast hR_pos
      have hmod : (N % R : ℕ) < R := Nat.mod_lt N hR_pos
      have hnat : N = R * M + N % R := (Nat.div_add_mod N R).symm
      have hreal : (N : ℝ) = (R : ℝ) * (M : ℝ) + (N % R : ℕ) := by exact_mod_cast hnat
      have hmod' : ((N % R : ℕ) : ℝ) < (R : ℝ) := by exact_mod_cast hmod
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hRpos']
      nlinarith
    linarith
  have hM_ge2 : 2 ≤ M := by
    have : (2 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this.le
  have hMS2 : 4 ≤ (M : ℝ) * (M - 1 : ℝ) *
      ∑ i : Fin n, min (p₀ i / 2) (p₁ i / 2) ^ 2 := by
    have hprod : 90 * s ^ 2 ≤ (M : ℝ) * (M - 1 : ℝ) := by nlinarith
    have hs_sq : s ^ 2 * (ε ^ 2 / (16 * n)) = 1 / 16 := by
      simp only [s, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
      field_simp [hε0.ne', (by positivity : (n : ℝ) ≠ 0)]
    calc (4 : ℝ) ≤ 90 * (1 / 16 : ℝ) := by norm_num
      _ = 90 * s ^ 2 * (ε ^ 2 / (16 * n)) := by rw [← hs_sq]; ring
      _ ≤ (M : ℝ) * (M - 1 : ℝ) * (ε ^ 2 / (16 * n)) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ ≤ (M : ℝ) * (M - 1 : ℝ) * ∑ i : Fin n, min (p₀ i / 2) (p₁ i / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hS2_lb (by nlinarith)
  have hblock := single_block_no_crossCollision_le_half hM_ge2 hp0 hp1 hs0 hs1 hMS2
  have hRM_le : R * M ≤ N := Nat.mul_div_le N R
  have hmono := crossCollision_prob_mono hRM_le ν
  have hpow := no_crossCollision_block_pow ν R M
  have hfail_RM : ((iid ν (R * M)).toOuterMeasure {x | ¬HasCrossCollision x}).toReal ≤ δ := by
    calc ((iid ν (R * M)).toOuterMeasure {x | ¬HasCrossCollision x}).toReal
        ≤ ((iid ν M).toOuterMeasure {x | ¬HasCrossCollision x}).toReal ^ R := hpow
      _ ≤ (1 / 2 : ℝ) ^ R := pow_le_pow_left₀ ENNReal.toReal_nonneg hblock R
      _ ≤ δ := by
          have hRge : Real.logb 2 (1 / δ) ≤ (R : ℝ) := Nat.le_ceil _
          have h1 : (2 : ℝ) ^ Real.logb 2 (1 / δ) ≤ (2 : ℝ) ^ (R : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hRge
          rw [Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hδ0),
            Real.rpow_natCast] at h1
          rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hδ0]
          simpa only [one_div] using h1
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (iid ν (R * M))
    {x : Fin (R * M) → Fin n × Bool | HasCrossCollision x}
  have hceq : ({x : Fin (R * M) → Fin n × Bool | HasCrossCollision x})ᶜ =
      {x | ¬HasCrossCollision x} := rfl
  rw [hceq] at hcomp
  linarith

end BirthdayParadox

end Papers.arxiv_2606_13583
