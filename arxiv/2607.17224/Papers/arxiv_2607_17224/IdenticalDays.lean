module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, Minming Li, "Temporal Fair
   Division of Indivisible Goods with Structured Constraints", arXiv:2607.17224,
   https://arxiv.org/abs/2607.17224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17224.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Identical Days: Impossibility of TEFX and TMMS

Formalization of the impossibility results in Section 4 (`\label{sec:identicaldays}`,
`main.tex:563-592`) and Appendices A.1 and A.3 (`main.tex:645-757`, `839-847`) of Kui-Wang Choi
and Minming Li, *Temporal Fair Division of Indivisible Goods with Structured Constraints*
(`arXiv:2607.17224`).

## Main definitions

* `dayItem`: indexes item `j ∈ {0, 1, 2}` of day `d < T` in a 3-goods-per-day instance.
* `tefxIdenticalDaysInstance`: 2-agent, `T`-round identical-days instance with daily values
  `{0, 1, 3}` (`main.tex:646`).
* `tmmsIdenticalDaysInstance`: 2-agent, `T`-round identical-days instance with daily values
  `{1, 3, 10}` (`main.tex:840`).

## Main results

* `not_isEFX_of_add_zero_good`: **Proposition (`\label{prop:tefxidenticaldays}`,
  `main.tex:713-716`)**, adding a universally zero-valued good never repairs a non-EFX allocation.
* `lemma_tefxidenticaldays_d1`, `lemma_tefxidenticaldays_d2`, `lemma_tefxidenticaldays_d3`,
  `thm_tefxidenticaldays`: **Theorem 2 (`\label{thm:tefxidenticaldays}`, `main.tex:573-576`)**
  and Appendix A.1 lemmas (`main.tex:647-756`).
* `thm_tmmsidenticaldays`: **Theorem 4 (`\label{thm:tmmsidenticaldays}`, `main.tex:589-592`)**
  and Appendix A.3 (`main.tex:839-847`).
-/

public section

namespace Papers.arxiv_2607_17224

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Part 1: Proposition (`\label{prop:tefxidenticaldays}`, `main.tex:713-716`) -/

section ZeroGoodProp

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- **Proposition (`\label{prop:tefxidenticaldays}`, `main.tex:713-716`)**: allocating a fresh
good `g₀` valued `0` by every agent to any agent `k` cannot convert a non-EFX allocation into an
EFX allocation. -/
theorem not_isEFX_of_add_zero_good {W : AdditiveValuation n m R} {A : BundleAllocation n m}
    (hnot : ¬ IsEFX W A) (k : Fin n) {g₀ : Fin m} (hg₀ : g₀ ∉ A.allocatedGoods)
    (hzero : ∀ i : Fin n, W.weight i g₀ = 0) :
    ¬ IsEFX W (A.giveGood k g₀ hg₀) := by
  intro hEFX
  apply hnot
  intro i j g hg
  simp only [AdditiveValuation.toMonotoneValuation_val]
  have hg₀_not (x : Fin n) : g₀ ∉ A.bundle x := fun hm =>
    hg₀ (BundleAllocation.mem_allocatedGoods.2 ⟨x, hm⟩)
  have hgg₀ : g ≠ g₀ := fun h => hg₀_not j (h ▸ hg)
  have hval_i : W.bundleVal i ((A.giveGood k g₀ hg₀).bundle i) = W.bundleVal i (A.bundle i) := by
    rcases eq_or_ne i k with rfl | hik
    · rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert (hg₀_not i), hzero i, add_zero]
    · rw [BundleAllocation.giveGood_bundle_of_ne A g₀ hg₀ hik]
  have hval_j : W.bundleVal i ((A.giveGood k g₀ hg₀).bundle j \ {g}) =
      W.bundleVal i (A.bundle j \ {g}) := by
    rcases eq_or_ne j k with rfl | hjk
    · rw [BundleAllocation.giveGood_bundle_self]
      have hsdiff : insert g₀ (A.bundle j) \ {g} = insert g₀ (A.bundle j \ {g}) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hne⟩ => hx.imp_right (⟨·, hne⟩),
          fun hx => hx.elim (fun e => ⟨Or.inl e, e ▸ hgg₀.symm⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
      have hg₀_not' : g₀ ∉ A.bundle j \ {g} := fun h => hg₀_not j (Finset.mem_sdiff.1 h).1
      rw [hsdiff, W.bundleVal_insert hg₀_not', hzero i, add_zero]
    · rw [BundleAllocation.giveGood_bundle_of_ne A g₀ hg₀ hjk]
  have hg' : g ∈ (A.giveGood k g₀ hg₀).bundle j := by
    rcases eq_or_ne j k with rfl | hjk
    · rw [BundleAllocation.giveGood_bundle_self]
      exact Finset.mem_insert_of_mem hg
    · rw [BundleAllocation.giveGood_bundle_of_ne A g₀ hg₀ hjk]
      exact hg
  have hle := hEFX i j g hg'
  simp only [AdditiveValuation.toMonotoneValuation_val] at hle
  rwa [hval_i, hval_j] at hle

end ZeroGoodProp

/-! ### Part 2: Shared helpers for 3-goods-per-day instances -/

section ThreePerDay

/-- Indexes the `j`-th item (`j ∈ {0, 1, 2}`) of day `d` (`d < T`) in a 3-goods-per-day
instance. -/
@[expose] def dayItem {T : ℕ} (d : ℕ) (j : ℕ) (hd : d < T) (hj : j < 3) : Fin (3 * T) :=
  ⟨3 * d + j, by omega⟩

/-- Constructs a 2-agent, `T`-round identical-days identical-valuation instance with daily weights
`(w₀, w₁, w₂)`. -/
private def mkThreePerDayInstance (T : ℕ) (w₀ w₁ w₂ : ℝ)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) : TemporalInstance 2 (3 * T) T ℝ where
  val :=
    { weight := fun _ g =>
        if g.val % 3 = 0 then w₀ else if g.val % 3 = 1 then w₁ else w₂
      weight_nonneg := fun _ g => by split_ifs <;> assumption }
  arrival g := ⟨g.val / 3, Nat.div_lt_of_lt_mul g.isLt⟩

private theorem mkThreePerDay_isIdenticalDays (T : ℕ) (w₀ w₁ w₂ : ℝ)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    (mkThreePerDayInstance T w₀ w₁ w₂ hw₀ hw₁ hw₂).IsIdenticalDays := by
  let I := mkThreePerDayInstance T w₀ w₁ w₂ hw₀ hw₁ hw₂
  rw [TemporalInstance.isIdenticalDays_iff]
  intro t t'
  let fwd (g : {x : Fin (3 * T) // x ∈ I.roundGoods t}) :
      {x : Fin (3 * T) // x ∈ I.roundGoods t'} :=
    ⟨⟨3 * t'.val + g.1.val % 3, by have := t'.isLt; omega⟩, by
      rw [TemporalInstance.mem_roundGoods]
      apply Fin.ext; dsimp only [I, mkThreePerDayInstance]; omega⟩
  let bwd (g : {x : Fin (3 * T) // x ∈ I.roundGoods t'}) :
      {x : Fin (3 * T) // x ∈ I.roundGoods t} :=
    ⟨⟨3 * t.val + g.1.val % 3, by have := t.isLt; omega⟩, by
      rw [TemporalInstance.mem_roundGoods]
      apply Fin.ext; dsimp only [I, mkThreePerDayInstance]; omega⟩
  refine ⟨⟨fwd, bwd, fun g => ?_, fun g => ?_⟩, fun i g => ?_⟩
  · apply Subtype.ext; apply Fin.ext
    have hdiv : g.1.val / 3 = t.val :=
      congrArg Fin.val ((TemporalInstance.mem_roundGoods I t g.1).1 g.2)
    dsimp only [fwd, bwd]; omega
  · apply Subtype.ext; apply Fin.ext
    have hdiv : g.1.val / 3 = t'.val :=
      congrArg Fin.val ((TemporalInstance.mem_roundGoods I t' g.1).1 g.2)
    dsimp only [fwd, bwd]; omega
  · change (if g.1.val % 3 = 0 then w₀ else if g.1.val % 3 = 1 then w₁ else w₂) =
      (if (3 * t'.val + g.1.val % 3) % 3 = 0 then w₀
       else if (3 * t'.val + g.1.val % 3) % 3 = 1 then w₁ else w₂)
    have hmod : (3 * t'.val + g.1.val % 3) % 3 = g.1.val % 3 := by omega
    rw [hmod]

private theorem mkThreePerDay_roundGoods {T : ℕ} {w₀ w₁ w₂ : ℝ}
    {hw₀ : 0 ≤ w₀} {hw₁ : 0 ≤ w₁} {hw₂ : 0 ≤ w₂} (d : ℕ) (hd : d < T) :
    (mkThreePerDayInstance T w₀ w₁ w₂ hw₀ hw₁ hw₂).roundGoods ⟨d, hd⟩ =
      {dayItem d 0 hd (by omega), dayItem d 1 hd (by omega), dayItem d 2 hd (by omega)} := by
  ext x
  simp only [TemporalInstance.mem_roundGoods, mkThreePerDayInstance, Fin.ext_iff,
    Finset.mem_insert, Finset.mem_singleton, dayItem]
  omega

private theorem sum_roundGoods_three {T : ℕ} {w₀ w₁ w₂ : ℝ}
    {hw₀ : 0 ≤ w₀} {hw₁ : 0 ≤ w₁} {hw₂ : 0 ≤ w₂}
    (d : ℕ) (hd : d < T) (S : Finset (Fin (3 * T))) (i : Fin 2) :
    (mkThreePerDayInstance T w₀ w₁ w₂ hw₀ hw₁ hw₂).val.bundleVal i
        (S ∩ (mkThreePerDayInstance T w₀ w₁ w₂ hw₀ hw₁ hw₂).roundGoods ⟨d, hd⟩) =
      (if dayItem d 0 hd (by omega) ∈ S then w₀ else 0) +
      (if dayItem d 1 hd (by omega) ∈ S then w₁ else 0) +
      (if dayItem d 2 hd (by omega) ∈ S then w₂ else 0) := by
  let I := mkThreePerDayInstance T w₀ w₁ w₂ hw₀ hw₁ hw₂
  let g0 := dayItem d 0 hd (by omega)
  let g1 := dayItem d 1 hd (by omega)
  let g2 := dayItem d 2 hd (by omega)
  have h1 : S ∩ I.roundGoods ⟨d, hd⟩ = ({g0, g1, g2} : Finset (Fin (3 * T))).filter (· ∈ S) := by
    ext x
    rw [mkThreePerDay_roundGoods d hd, Finset.mem_inter, Finset.mem_filter, and_comm]
  rw [AdditiveValuation.bundleVal, h1, Finset.sum_filter]
  have h01 : g0 ≠ g1 := by
    intro h; have := congrArg Fin.val h; dsimp [g0, g1, dayItem] at this; omega
  have h02 : g0 ≠ g2 := by
    intro h; have := congrArg Fin.val h; dsimp [g0, g2, dayItem] at this; omega
  have h12 : g1 ≠ g2 := by
    intro h; have := congrArg Fin.val h; dsimp [g1, g2, dayItem] at this; omega
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                            exact ⟨h01, h02⟩),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; exact h12), Finset.sum_singleton]
  have hw0' : I.val.weight i g0 = w₀ := by
    simp [I, mkThreePerDayInstance, g0, dayItem]
  have hw1' : I.val.weight i g1 = w₁ := by
    have h : (3 * d + 1) % 3 = 1 := by omega
    simp [I, mkThreePerDayInstance, g1, dayItem, h]
  have hw2' : I.val.weight i g2 = w₂ := by
    have h : (3 * d + 2) % 3 = 2 := by omega
    simp [I, mkThreePerDayInstance, g2, dayItem, h]
  rw [hw0', hw1', hw2']
  linarith

private theorem prefixAlloc_bundleVal_zero {n m T : ℕ} (I : TemporalInstance n m T ℝ)
    (hT : 0 < T) (A : BundleAllocation n m) (k i : Fin n) :
    I.val.bundleVal i ((I.prefixAlloc A ⟨0, hT⟩).bundle k) =
      I.val.bundleVal i (A.bundle k ∩ I.roundGoods ⟨0, hT⟩) := by
  congr 1
  ext x
  simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter,
    TemporalInstance.mem_prefixGoods, TemporalInstance.mem_roundGoods,
    Fin.le_iff_val_le_val, Fin.ext_iff]
  exact and_congr_right fun _ => by omega

private theorem prefixAlloc_bundleVal_succ {n m T : ℕ} (I : TemporalInstance n m T ℝ)
    (d : ℕ) (hd : d + 1 < T) (A : BundleAllocation n m) (k i : Fin n) :
    I.val.bundleVal i ((I.prefixAlloc A ⟨d + 1, hd⟩).bundle k) =
      I.val.bundleVal i ((I.prefixAlloc A ⟨d, by omega⟩).bundle k) +
      I.val.bundleVal i (A.bundle k ∩ I.roundGoods ⟨d + 1, hd⟩) := by
  rw [AdditiveValuation.bundleVal, AdditiveValuation.bundleVal, AdditiveValuation.bundleVal,
    ← Finset.sum_union]
  · congr 1
    ext x
    simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_union, Finset.mem_inter,
      TemporalInstance.mem_prefixGoods, TemporalInstance.mem_roundGoods,
      Fin.le_iff_val_le_val, Fin.ext_iff]
    constructor
    · rintro ⟨hxA, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hxA, by omega⟩
      · exact Or.inr ⟨hxA, heq⟩
    · rintro (⟨hxA, hle⟩ | ⟨hxA, heq⟩)
      · exact ⟨hxA, by omega⟩
      · exact ⟨hxA, by omega⟩
  · refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter,
      TemporalInstance.mem_prefixGoods, TemporalInstance.mem_roundGoods,
      Fin.le_iff_val_le_val, Fin.ext_iff] at hx1 hx2
    omega

end ThreePerDay

/-! ### Part 3: Theorem 2 (`\label{thm:tefxidenticaldays}`, `main.tex:573-576` & A.1) -/

section Theorem2

/-- Daily item valuation `{0, 1, 3}` repeated on every day `t ∈ Fin T` (`main.tex:646`). -/
def tefxIdenticalDaysInstance (T : ℕ) : TemporalInstance 2 (3 * T) T ℝ :=
  mkThreePerDayInstance T 0 1 3 (by norm_num) (by norm_num) (by norm_num)

theorem tefxIdenticalDaysInstance_isIdenticalValuation (T : ℕ) :
    (tefxIdenticalDaysInstance T).IsIdenticalValuation := by
  rw [TemporalInstance.isIdenticalValuation_iff]
  intro _ _ _; rfl

theorem tefxIdenticalDaysInstance_isIdenticalDays (T : ℕ) :
    (tefxIdenticalDaysInstance T).IsIdenticalDays :=
  mkThreePerDay_isIdenticalDays T 0 1 3 _ _ _

private theorem tefxID_weight_0 {T : ℕ} (d : ℕ) (hd : d < T) (i : Fin 2) :
    (tefxIdenticalDaysInstance T).val.weight i (dayItem d 0 hd (by omega)) = 0 := by
  simp [tefxIdenticalDaysInstance, mkThreePerDayInstance, dayItem]

private theorem tefxID_weight_1 {T : ℕ} (d : ℕ) (hd : d < T) (i : Fin 2) :
    (tefxIdenticalDaysInstance T).val.weight i (dayItem d 1 hd (by omega)) = 1 := by
  have h : (3 * d + 1) % 3 = 1 := by omega
  simp [tefxIdenticalDaysInstance, mkThreePerDayInstance, dayItem, h]

private theorem tefxID_weight_2 {T : ℕ} (d : ℕ) (hd : d < T) (i : Fin 2) :
    (tefxIdenticalDaysInstance T).val.weight i (dayItem d 2 hd (by omega)) = 3 := by
  have h : (3 * d + 2) % 3 = 2 := by omega
  simp [tefxIdenticalDaysInstance, mkThreePerDayInstance, dayItem, h]

private theorem tefxID_dayItem_mem_prefix {T : ℕ} {A : BundleAllocation 2 (3 * T)}
    {d j t : ℕ} (hd : d < T) (hj : j < 3) (ht : t < T) (hdt : d ≤ t) {k : Fin 2}
    (hk : dayItem d j hd hj ∈ A.bundle k) :
    dayItem d j hd hj ∈ ((tefxIdenticalDaysInstance T).prefixAlloc A ⟨t, ht⟩).bundle k := by
  rw [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter, TemporalInstance.mem_prefixGoods]
  refine ⟨hk, ?_⟩
  change (3 * d + j) / 3 ≤ t
  omega

private theorem tefxID_efx_sub {T : ℕ} {A : BundleAllocation 2 (3 * T)} {t : Fin T}
    (hEFX : IsEFX (tefxIdenticalDaysInstance T).val
      ((tefxIdenticalDaysInstance T).prefixAlloc A t))
    {i j : Fin 2} {g : Fin (3 * T)}
    (hg : g ∈ ((tefxIdenticalDaysInstance T).prefixAlloc A t).bundle j) :
    (tefxIdenticalDaysInstance T).val.bundleVal j
        (((tefxIdenticalDaysInstance T).prefixAlloc A t).bundle j) -
      (tefxIdenticalDaysInstance T).val.weight i g ≤
    (tefxIdenticalDaysInstance T).val.bundleVal i
        (((tefxIdenticalDaysInstance T).prefixAlloc A t).bundle i) := by
  let I := tefxIdenticalDaysInstance T
  have hle := hEFX i j g hg
  simp only [AdditiveValuation.toMonotoneValuation_val] at hle
  have hadd := I.val.bundleVal_sdiff_singleton_add (i := i) hg
  have hsame : I.val.bundleVal i ((I.prefixAlloc A t).bundle j) =
      I.val.bundleVal j ((I.prefixAlloc A t).bundle j) :=
    Finset.sum_congr rfl fun _ _ => rfl
  linarith

/-- **Lemma (`\label{lemma:tefxidenticaldaysd1}`, `main.tex:647-650`)**: on day 1 (`t = 0`), one
agent must obtain the goods valued `0` and `1`, and the other must obtain the good valued `3`. -/
theorem lemma_tefxidenticaldays_d1 {T : ℕ} (hT : 0 < T) {A : BundleAllocation 2 (3 * T)}
    (hcomp : A.IsComplete)
    (hEFX : IsEFX (tefxIdenticalDaysInstance T).val
      ((tefxIdenticalDaysInstance T).prefixAlloc A ⟨0, hT⟩)) :
    let g0 := dayItem 0 0 hT (by omega)
    let g1 := dayItem 0 1 hT (by omega)
    let g3 := dayItem 0 2 hT (by omega)
    (g0 ∈ A.bundle 0 ∧ g1 ∈ A.bundle 0 ∧ g3 ∈ A.bundle 1) ∨
      (g0 ∈ A.bundle 1 ∧ g1 ∈ A.bundle 1 ∧ g3 ∈ A.bundle 0) := by
  let I := tefxIdenticalDaysInstance T
  let g0 := dayItem 0 0 hT (by omega)
  let g1 := dayItem 0 1 hT (by omega)
  let g3 := dayItem 0 2 hT (by omega)
  have hmem (g : Fin (3 * T)) : g ∈ A.bundle 0 ∨ g ∈ A.bundle 1 := by
    obtain ⟨i, hi⟩ := hcomp g
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hdisj {g : Fin (3 * T)} (h0 : g ∈ A.bundle 0) (h1 : g ∈ A.bundle 1) : False :=
    absurd (A.eq_of_mem_bundle h0 h1) (by decide)
  have hval (k : Fin 2) :
      I.val.bundleVal k ((I.prefixAlloc A ⟨0, hT⟩).bundle k) =
        (if g1 ∈ A.bundle k then 1 else 0) + (if g3 ∈ A.bundle k then 3 else 0) := by
    rw [prefixAlloc_bundleVal_zero]
    have hs := sum_roundGoods_three (T := T) (w₀ := 0) (w₁ := 1) (w₂ := 3)
      (hw₀ := by norm_num) (hw₁ := by norm_num) (hw₂ := by norm_num) 0 hT (A.bundle k) k
    change (mkThreePerDayInstance T 0 1 3 _ _ _).val.bundleVal k
        (A.bundle k ∩ (mkThreePerDayInstance T 0 1 3 _ _ _).roundGoods ⟨0, hT⟩) = _
    rw [hs]
    simp only [ite_self, zero_add, g1, g3]
  rcases hmem g0 with h00 | h01 <;> rcases hmem g1 with h10 | h11 <;>
    rcases hmem g3 with h30 | h31
  · exfalso
    have h := tefxID_efx_sub hEFX (i := 1) (j := 0) (tefxID_dayItem_mem_prefix hT _ hT le_rfl h00)
    rw [hval 0, hval 1, tefxID_weight_0] at h
    have h11' : g1 ∉ A.bundle 1 := fun x => hdisj h10 x
    have h31' : g3 ∉ A.bundle 1 := fun x => hdisj h30 x
    simp only [h10, h30, h11', h31', ↓reduceIte] at h
    linarith
  · exact Or.inl ⟨h00, h10, h31⟩
  · exfalso
    have h := tefxID_efx_sub hEFX (i := 1) (j := 0) (tefxID_dayItem_mem_prefix hT _ hT le_rfl h00)
    rw [hval 0, hval 1, tefxID_weight_0] at h
    have h10' : g1 ∉ A.bundle 0 := fun x => hdisj x h11
    have h31' : g3 ∉ A.bundle 1 := fun x => hdisj h30 x
    simp only [h10', h30, h11, h31', ↓reduceIte] at h
    linarith
  · exfalso
    have h := tefxID_efx_sub hEFX (i := 0) (j := 1) (tefxID_dayItem_mem_prefix hT _ hT le_rfl h11)
    rw [hval 0, hval 1, tefxID_weight_1] at h
    have h10' : g1 ∉ A.bundle 0 := fun x => hdisj x h11
    have h30' : g3 ∉ A.bundle 0 := fun x => hdisj x h31
    simp only [h10', h30', h11, h31, ↓reduceIte] at h
    linarith
  · exfalso
    have h := tefxID_efx_sub hEFX (i := 1) (j := 0) (tefxID_dayItem_mem_prefix hT _ hT le_rfl h10)
    rw [hval 0, hval 1, tefxID_weight_1] at h
    have h11' : g1 ∉ A.bundle 1 := fun x => hdisj h10 x
    have h31' : g3 ∉ A.bundle 1 := fun x => hdisj h30 x
    simp only [h10, h30, h11', h31', ↓reduceIte] at h
    linarith
  · exfalso
    have h := tefxID_efx_sub hEFX (i := 0) (j := 1) (tefxID_dayItem_mem_prefix hT _ hT le_rfl h01)
    rw [hval 0, hval 1, tefxID_weight_0] at h
    have h11' : g1 ∉ A.bundle 1 := fun x => hdisj h10 x
    have h30' : g3 ∉ A.bundle 0 := fun x => hdisj x h31
    simp only [h10, h30', h11', h31, ↓reduceIte] at h
    linarith
  · exact Or.inr ⟨h01, h11, h30⟩
  · exfalso
    have h := tefxID_efx_sub hEFX (i := 0) (j := 1) (tefxID_dayItem_mem_prefix hT _ hT le_rfl h01)
    rw [hval 0, hval 1, tefxID_weight_0] at h
    have h10' : g1 ∉ A.bundle 0 := fun x => hdisj x h11
    have h30' : g3 ∉ A.bundle 0 := fun x => hdisj x h31
    simp only [h10', h30', h11, h31, ↓reduceIte] at h
    linarith

/-- **Lemma (`\label{lemma:tefxidenticaldaysd2}`, `main.tex:682-685`)**: assuming agent `0`
received `{0, 1}` and agent `1` received `{3}` on day 1, on day 2 (`t = 1`) the good valued `1`
must go to agent `1` and the good valued `3` must go to agent `0`. -/
theorem lemma_tefxidenticaldays_d2 {T : ℕ} (hT : 1 < T) {A : BundleAllocation 2 (3 * T)}
    (hcomp : A.IsComplete)
    (hd1 : dayItem 0 0 (by omega) (by omega) ∈ A.bundle 0 ∧
           dayItem 0 1 (by omega) (by omega) ∈ A.bundle 0 ∧
           dayItem 0 2 (by omega) (by omega) ∈ A.bundle 1)
    (hEFX : IsEFX (tefxIdenticalDaysInstance T).val
      ((tefxIdenticalDaysInstance T).prefixAlloc A ⟨1, hT⟩)) :
    dayItem 1 1 hT (by omega) ∈ A.bundle 1 ∧ dayItem 1 2 hT (by omega) ∈ A.bundle 0 := by
  let I := tefxIdenticalDaysInstance T
  let g01 : Fin (3 * T) := dayItem 0 1 (by omega) (by omega)
  let g02 : Fin (3 * T) := dayItem 0 2 (by omega) (by omega)
  let g11 : Fin (3 * T) := dayItem 1 1 hT (by omega)
  let g12 : Fin (3 * T) := dayItem 1 2 hT (by omega)
  have heval (d : ℕ) (hd : d < T) (k : Fin 2) :
      I.val.bundleVal k (A.bundle k ∩ I.roundGoods ⟨d, hd⟩) =
        (if dayItem d 1 hd (by omega) ∈ A.bundle k then 1 else 0) +
        (if dayItem d 2 hd (by omega) ∈ A.bundle k then 3 else 0) := by
    have hs := sum_roundGoods_three (T := T) (w₀ := 0) (w₁ := 1) (w₂ := 3)
      (hw₀ := by norm_num) (hw₁ := by norm_num) (hw₂ := by norm_num) d hd (A.bundle k) k
    change (mkThreePerDayInstance T 0 1 3 _ _ _).val.bundleVal k
        (A.bundle k ∩ (mkThreePerDayInstance T 0 1 3 _ _ _).roundGoods ⟨d, hd⟩) = _
    rw [hs]
    simp only [ite_self, zero_add]
  have hmem (g : Fin (3 * T)) : g ∈ A.bundle 0 ∨ g ∈ A.bundle 1 := by
    obtain ⟨i, hi⟩ := hcomp g
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hdisj {g : Fin (3 * T)} (h0 : g ∈ A.bundle 0) (h1 : g ∈ A.bundle 1) : False :=
    absurd (A.eq_of_mem_bundle h0 h1) (by decide)
  have h01_0 : g01 ∈ A.bundle 0 := hd1.2.1
  have h02_1 : g02 ∈ A.bundle 1 := hd1.2.2
  have h01_1 : g01 ∉ A.bundle 1 := fun x => hdisj h01_0 x
  have h02_0 : g02 ∉ A.bundle 0 := fun x => hdisj x h02_1
  have hval0 : I.val.bundleVal 0 ((I.prefixAlloc A ⟨1, hT⟩).bundle 0) =
      1 + (if g11 ∈ A.bundle 0 then 1 else 0) + (if g12 ∈ A.bundle 0 then 3 else 0) := by
    rw [prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_zero, heval 0 (by omega) 0, heval 1 hT 0]
    change (if g01 ∈ A.bundle 0 then 1 else 0) + (if g02 ∈ A.bundle 0 then 3 else 0) +
        ((if g11 ∈ A.bundle 0 then 1 else 0) + (if g12 ∈ A.bundle 0 then 3 else 0)) = _
    simp only [h01_0, h02_0, ↓reduceIte]
    linarith
  have hval1 : I.val.bundleVal 1 ((I.prefixAlloc A ⟨1, hT⟩).bundle 1) =
      3 + (if g11 ∈ A.bundle 1 then 1 else 0) + (if g12 ∈ A.bundle 1 then 3 else 0) := by
    rw [prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_zero, heval 0 (by omega) 1, heval 1 hT 1]
    change (if g01 ∈ A.bundle 1 then 1 else 0) + (if g02 ∈ A.bundle 1 then 3 else 0) +
        ((if g11 ∈ A.bundle 1 then 1 else 0) + (if g12 ∈ A.bundle 1 then 3 else 0)) = _
    simp only [h01_1, h02_1, ↓reduceIte]
    linarith
  rcases hmem g11 with h11_0 | h11_1 <;> rcases hmem g12 with h12_0 | h12_1
  · exfalso
    have h := tefxID_efx_sub hEFX (i := 1) (j := 0)
      (tefxID_dayItem_mem_prefix (by omega) (by omega) hT (by omega) hd1.1)
    rw [hval0, hval1, tefxID_weight_0] at h
    have h11' : g11 ∉ A.bundle 1 := fun x => hdisj h11_0 x
    have h12' : g12 ∉ A.bundle 1 := fun x => hdisj h12_0 x
    simp only [h11_0, h11', h12_0, h12', ↓reduceIte] at h
    linarith
  · exfalso
    have h := tefxID_efx_sub hEFX (i := 0) (j := 1)
      (tefxID_dayItem_mem_prefix hT (by omega) hT le_rfl h12_1)
    rw [hval0, hval1, tefxID_weight_2] at h
    have h11' : g11 ∉ A.bundle 1 := fun x => hdisj h11_0 x
    have h12' : g12 ∉ A.bundle 0 := fun x => hdisj x h12_1
    simp only [h11_0, h11', h12', h12_1, ↓reduceIte] at h
    linarith
  · exact ⟨h11_1, h12_0⟩
  · exfalso
    have h := tefxID_efx_sub hEFX (i := 0) (j := 1)
      (tefxID_dayItem_mem_prefix hT (by omega) hT le_rfl h12_1)
    rw [hval0, hval1, tefxID_weight_2] at h
    have h11' : g11 ∉ A.bundle 0 := fun x => hdisj x h11_1
    have h12' : g12 ∉ A.bundle 0 := fun x => hdisj x h12_1
    simp only [h11', h11_1, h12', h12_1, ↓reduceIte] at h
    linarith

/-- **Lemma (`\label{lemma:tefxidenticaldaysd3}`, `main.tex:725-728`)**: given the forced day-1
and day-2 assignments, EFX cannot be achieved at day 3 (`t = 2`). -/
theorem lemma_tefxidenticaldays_d3 {T : ℕ} (hT : 2 < T) {A : BundleAllocation 2 (3 * T)}
    (hcomp : A.IsComplete)
    (hd1 : dayItem 0 0 (by omega) (by omega) ∈ A.bundle 0 ∧
           dayItem 0 1 (by omega) (by omega) ∈ A.bundle 0 ∧
           dayItem 0 2 (by omega) (by omega) ∈ A.bundle 1)
    (hd2 : dayItem 1 1 (by omega) (by omega) ∈ A.bundle 1 ∧
           dayItem 1 2 (by omega) (by omega) ∈ A.bundle 0) :
    ¬ IsEFX (tefxIdenticalDaysInstance T).val
      ((tefxIdenticalDaysInstance T).prefixAlloc A ⟨2, hT⟩) := by
  intro hEFX
  let I := tefxIdenticalDaysInstance T
  let g01 : Fin (3 * T) := dayItem 0 1 (by omega) (by omega)
  let g02 : Fin (3 * T) := dayItem 0 2 (by omega) (by omega)
  let g11 : Fin (3 * T) := dayItem 1 1 (by omega) (by omega)
  let g12 : Fin (3 * T) := dayItem 1 2 (by omega) (by omega)
  let g21 : Fin (3 * T) := dayItem 2 1 hT (by omega)
  let g22 : Fin (3 * T) := dayItem 2 2 hT (by omega)
  have heval (d : ℕ) (hd : d < T) (k : Fin 2) :
      I.val.bundleVal k (A.bundle k ∩ I.roundGoods ⟨d, hd⟩) =
        (if dayItem d 1 hd (by omega) ∈ A.bundle k then 1 else 0) +
        (if dayItem d 2 hd (by omega) ∈ A.bundle k then 3 else 0) := by
    have hs := sum_roundGoods_three (T := T) (w₀ := 0) (w₁ := 1) (w₂ := 3)
      (hw₀ := by norm_num) (hw₁ := by norm_num) (hw₂ := by norm_num) d hd (A.bundle k) k
    change (mkThreePerDayInstance T 0 1 3 _ _ _).val.bundleVal k
        (A.bundle k ∩ (mkThreePerDayInstance T 0 1 3 _ _ _).roundGoods ⟨d, hd⟩) = _
    rw [hs]
    simp only [ite_self, zero_add]
  have hmem (g : Fin (3 * T)) : g ∈ A.bundle 0 ∨ g ∈ A.bundle 1 := by
    obtain ⟨i, hi⟩ := hcomp g
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hdisj {g : Fin (3 * T)} (h0 : g ∈ A.bundle 0) (h1 : g ∈ A.bundle 1) : False :=
    absurd (A.eq_of_mem_bundle h0 h1) (by decide)
  have h01_0 : g01 ∈ A.bundle 0 := hd1.2.1
  have h02_1 : g02 ∈ A.bundle 1 := hd1.2.2
  have h11_1 : g11 ∈ A.bundle 1 := hd2.1
  have h12_0 : g12 ∈ A.bundle 0 := hd2.2
  have h01_1 : g01 ∉ A.bundle 1 := fun x => hdisj h01_0 x
  have h02_0 : g02 ∉ A.bundle 0 := fun x => hdisj x h02_1
  have h11_0 : g11 ∉ A.bundle 0 := fun x => hdisj x h11_1
  have h12_1 : g12 ∉ A.bundle 1 := fun x => hdisj h12_0 x
  have hval0 : I.val.bundleVal 0 ((I.prefixAlloc A ⟨2, hT⟩).bundle 0) =
      4 + (if g21 ∈ A.bundle 0 then 1 else 0) + (if g22 ∈ A.bundle 0 then 3 else 0) := by
    rw [prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_zero,
      heval 0 (by omega) 0, heval 1 (by omega) 0, heval 2 hT 0]
    change (if g01 ∈ A.bundle 0 then 1 else 0) + (if g02 ∈ A.bundle 0 then 3 else 0) +
        ((if g11 ∈ A.bundle 0 then 1 else 0) + (if g12 ∈ A.bundle 0 then 3 else 0)) +
        ((if g21 ∈ A.bundle 0 then 1 else 0) + (if g22 ∈ A.bundle 0 then 3 else 0)) = _
    simp only [h01_0, h02_0, h11_0, h12_0, ↓reduceIte]
    linarith
  have hval1 : I.val.bundleVal 1 ((I.prefixAlloc A ⟨2, hT⟩).bundle 1) =
      4 + (if g21 ∈ A.bundle 1 then 1 else 0) + (if g22 ∈ A.bundle 1 then 3 else 0) := by
    rw [prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_zero,
      heval 0 (by omega) 1, heval 1 (by omega) 1, heval 2 hT 1]
    change (if g01 ∈ A.bundle 1 then 1 else 0) + (if g02 ∈ A.bundle 1 then 3 else 0) +
        ((if g11 ∈ A.bundle 1 then 1 else 0) + (if g12 ∈ A.bundle 1 then 3 else 0)) +
        ((if g21 ∈ A.bundle 1 then 1 else 0) + (if g22 ∈ A.bundle 1 then 3 else 0)) = _
    simp only [h01_1, h02_1, h11_1, h12_1, ↓reduceIte]
    linarith
  rcases hmem g21 with h21_0 | h21_1 <;> rcases hmem g22 with h22_0 | h22_1
  · have h := tefxID_efx_sub hEFX (i := 1) (j := 0)
      (tefxID_dayItem_mem_prefix (by omega) (by omega) hT (by omega) hd1.1)
    rw [hval0, hval1, tefxID_weight_0] at h
    have h21' : g21 ∉ A.bundle 1 := fun x => hdisj h21_0 x
    have h22' : g22 ∉ A.bundle 1 := fun x => hdisj h22_0 x
    simp only [h21_0, h21', h22_0, h22', ↓reduceIte] at h
    linarith
  · have h := tefxID_efx_sub hEFX (i := 0) (j := 1)
      (tefxID_dayItem_mem_prefix (by omega) (by omega) hT (by omega) hd2.1)
    rw [hval0, hval1, tefxID_weight_1] at h
    have h21' : g21 ∉ A.bundle 1 := fun x => hdisj h21_0 x
    have h22' : g22 ∉ A.bundle 0 := fun x => hdisj x h22_1
    simp only [h21_0, h21', h22', h22_1, ↓reduceIte] at h
    linarith
  · have h := tefxID_efx_sub hEFX (i := 1) (j := 0)
      (tefxID_dayItem_mem_prefix (by omega) (by omega) hT (by omega) hd1.1)
    rw [hval0, hval1, tefxID_weight_0] at h
    have h21' : g21 ∉ A.bundle 0 := fun x => hdisj x h21_1
    have h22' : g22 ∉ A.bundle 1 := fun x => hdisj h22_0 x
    simp only [h21', h21_1, h22_0, h22', ↓reduceIte] at h
    linarith
  · have h := tefxID_efx_sub hEFX (i := 0) (j := 1)
      (tefxID_dayItem_mem_prefix hT (by omega) hT le_rfl h22_1)
    rw [hval0, hval1, tefxID_weight_2] at h
    have h21' : g21 ∉ A.bundle 0 := fun x => hdisj x h21_1
    have h22' : g22 ∉ A.bundle 0 := fun x => hdisj x h22_1
    simp only [h21', h21_1, h22', h22_1, ↓reduceIte] at h
    linarith

/-- **Theorem 2 (`\label{thm:tefxidenticaldays}`, `main.tex:573-576`)**: for every `T > 2`, there
exists a 2-agent identical-days, identical-valuation instance admitting no complete TEFX
allocation. -/
theorem thm_tefxidenticaldays (T : ℕ) (hT : 2 < T) :
    ∃ (m : ℕ) (I : TemporalInstance 2 m T ℝ),
      I.IsIdenticalDays ∧ I.IsIdenticalValuation ∧
        ¬ ∃ A : BundleAllocation 2 m, A.IsComplete ∧ I.IsTEFX A := by
  refine ⟨3 * T, tefxIdenticalDaysInstance T, tefxIdenticalDaysInstance_isIdenticalDays T,
    tefxIdenticalDaysInstance_isIdenticalValuation T, ?_⟩
  rintro ⟨A, hcomp, hTEFX⟩
  rw [TemporalInstance.isTEFX_iff] at hTEFX
  have hd1 := lemma_tefxidenticaldays_d1 (by omega : 0 < T) hcomp (hTEFX ⟨0, by omega⟩)
  rcases hd1 with h0 | h1
  · have hd2 := lemma_tefxidenticaldays_d2 (by omega : 1 < T) hcomp h0 (hTEFX ⟨1, by omega⟩)
    exact lemma_tefxidenticaldays_d3 hT hcomp h0 hd2 (hTEFX ⟨2, hT⟩)
  · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let B : BundleAllocation 2 (3 * T) := A.relabel σ
    have hcompB : B.IsComplete := (BundleAllocation.isComplete_relabel σ).2 hcomp
    have hTEFXB : ∀ t : Fin T, IsEFX (tefxIdenticalDaysInstance T).val
        ((tefxIdenticalDaysInstance T).prefixAlloc B t) := fun t i j g hg => by
      have hre : (tefxIdenticalDaysInstance T).prefixAlloc B t =
          ((tefxIdenticalDaysInstance T).prefixAlloc A t).relabel σ := by
        ext k x; simp [B]
      rw [hre] at hg ⊢
      have hle := hTEFX t (σ i) (σ j) g hg
      simp only [AdditiveValuation.toMonotoneValuation_val, BundleAllocation.relabel_bundle]
        at hle ⊢
      exact hle
    have h0B : dayItem 0 0 (by omega) (by omega) ∈ B.bundle 0 ∧
        dayItem 0 1 (by omega) (by omega) ∈ B.bundle 0 ∧
        dayItem 0 2 (by omega) (by omega) ∈ B.bundle 1 := by
      simpa [B, σ] using h1
    have hd2 := lemma_tefxidenticaldays_d2 (by omega : 1 < T) hcompB h0B (hTEFXB ⟨1, by omega⟩)
    exact lemma_tefxidenticaldays_d3 hT hcompB h0B hd2 (hTEFXB ⟨2, hT⟩)

end Theorem2

/-! ### Part 4: Theorem 4 (`\label{thm:tmmsidenticaldays}`, `main.tex:589-592` & A.3) -/

section Theorem4

/-- 2-agent, `T`-round identical-days identical-valuation instance with daily values `{1, 3, 10}`
(`main.tex:840`). -/
def tmmsIdenticalDaysInstance (T : ℕ) : TemporalInstance 2 (3 * T) T ℝ :=
  mkThreePerDayInstance T 1 3 10 (by norm_num) (by norm_num) (by norm_num)

theorem tmmsIdenticalDaysInstance_isIdenticalValuation (T : ℕ) :
    (tmmsIdenticalDaysInstance T).IsIdenticalValuation := by
  rw [TemporalInstance.isIdenticalValuation_iff]
  intro _ _ _; rfl

theorem tmmsIdenticalDaysInstance_isIdenticalDays (T : ℕ) :
    (tmmsIdenticalDaysInstance T).IsIdenticalDays :=
  mkThreePerDay_isIdenticalDays T 1 3 10 _ _ _

/-- **Theorem 4 (`\label{thm:tmmsidenticaldays}`, `main.tex:589-592`)**: for every `T > 2`, there
exists a 2-agent identical-days, identical-valuation instance admitting no complete TMMS
allocation. -/
theorem thm_tmmsidenticaldays (T : ℕ) (hT : 2 < T) :
    ∃ (m : ℕ) (I : TemporalInstance 2 m T ℝ),
      I.IsIdenticalDays ∧ I.IsIdenticalValuation ∧
        ¬ ∃ A : BundleAllocation 2 m, A.IsComplete ∧ I.IsTMMS (by decide) A := by
  refine ⟨3 * T, tmmsIdenticalDaysInstance T, tmmsIdenticalDaysInstance_isIdenticalDays T,
    tmmsIdenticalDaysInstance_isIdenticalValuation T, ?_⟩
  rintro ⟨A, hcomp, hTMMS⟩
  rw [TemporalInstance.isTMMS_iff] at hTMMS
  let I := tmmsIdenticalDaysInstance T
  have heval_day (B : BundleAllocation 2 (3 * T)) (d : ℕ) (hd : d < T) (k i : Fin 2) :
      I.val.bundleVal i (B.bundle k ∩ I.roundGoods ⟨d, hd⟩) =
        (if dayItem d 0 hd (by omega) ∈ B.bundle k then 1 else 0) +
        (if dayItem d 1 hd (by omega) ∈ B.bundle k then 3 else 0) +
        (if dayItem d 2 hd (by omega) ∈ B.bundle k then 10 else 0) :=
    sum_roundGoods_three d hd (B.bundle k) i
  -- Witness partition at round 2 (`t = 1`): day 0 to agent 0, day 1 to agent 1 (value 14 each).
  have hmms1 (i : Fin 2) :
      (14 : ℝ) ≤ maximinShare I.val (by decide) i (I.prefixGoods ⟨1, by omega⟩) := by
    rw [le_maximinShare_iff]
    let base : BundleAllocation 2 (3 * T) :=
      BundleAllocation.ofAssignment fun x => if x.val < 3 then 0 else 1
    let B : BundleAllocation 2 (3 * T) := I.prefixAlloc base ⟨1, by omega⟩
    have halloc : B.allocatedGoods = I.prefixGoods ⟨1, by omega⟩ :=
      allocatedGoods_restrictAlloc_of_isComplete (BundleAllocation.isComplete_ofAssignment _) _
    refine ⟨B, halloc, fun k => ?_⟩
    change 14 ≤ I.val.bundleVal i (B.bundle k)
    dsimp only [B]
    rw [prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_zero, heval_day, heval_day]
    simp only [base, BundleAllocation.mem_ofAssignment, dayItem]
    fin_cases k <;> norm_num
  -- Witness partition at round 3 (`t = 2`): {1,1,3,3,3,10}=21 and {1,10,10}=21.
  have hmms2 (i : Fin 2) :
      (21 : ℝ) ≤ maximinShare I.val (by decide) i (I.prefixGoods ⟨2, hT⟩) := by
    rw [le_maximinShare_iff]
    let base : BundleAllocation 2 (3 * T) :=
      BundleAllocation.ofAssignment fun x =>
        if x.val = 5 ∨ x.val = 6 ∨ x.val = 8 then 1 else 0
    let B : BundleAllocation 2 (3 * T) := I.prefixAlloc base ⟨2, hT⟩
    have halloc : B.allocatedGoods = I.prefixGoods ⟨2, hT⟩ :=
      allocatedGoods_restrictAlloc_of_isComplete (BundleAllocation.isComplete_ofAssignment _) _
    refine ⟨B, halloc, fun k => ?_⟩
    change 21 ≤ I.val.bundleVal i (B.bundle k)
    dsimp only [B]
    rw [prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_zero,
      heval_day, heval_day, heval_day]
    simp only [base, BundleAllocation.mem_ofAssignment, dayItem]
    fin_cases k <;> norm_num
  -- Total prefix value for any complete allocation equals sum of both bundles
  have hsum_two (t : Fin T) :
      I.val.bundleVal 0 ((I.prefixAlloc A t).bundle 0) +
        I.val.bundleVal 1 ((I.prefixAlloc A t).bundle 1) =
        I.val.bundleVal 0 (I.prefixGoods t) := by
    have hsame1 : I.val.bundleVal 1 ((I.prefixAlloc A t).bundle 1) =
        I.val.bundleVal 0 ((I.prefixAlloc A t).bundle 1) := Finset.sum_congr rfl fun _ _ => rfl
    rw [hsame1, AdditiveValuation.bundleVal, AdditiveValuation.bundleVal,
      ← Finset.sum_union ((I.prefixAlloc A t).pairwiseDisjoint (by decide))]
    congr 1
    ext x
    simp only [Finset.mem_union, TemporalInstance.prefixAlloc_bundle, Finset.mem_inter]
    refine ⟨fun h => h.elim And.right And.right, fun hx => ?_⟩
    obtain ⟨k, hk⟩ := hcomp x
    fin_cases k
    · exact Or.inl ⟨hk, hx⟩
    · exact Or.inr ⟨hk, hx⟩
  have htot_eq (t : Fin T) :
      I.val.bundleVal 0 (I.prefixGoods t) =
        I.val.bundleVal 0
          ((I.prefixAlloc (BundleAllocation.ofAssignment fun _ => 0) t).bundle 0) := by
    congr 1
    ext x
    simp [TemporalInstance.prefixAlloc_bundle, BundleAllocation.mem_ofAssignment]
  have htot1 : I.val.bundleVal 0 (I.prefixGoods ⟨1, by omega⟩) = 28 := by
    rw [htot_eq, prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_zero, heval_day, heval_day]
    simp only [BundleAllocation.mem_ofAssignment, ↓reduceIte]
    norm_num
  have htot2 : I.val.bundleVal 0 (I.prefixGoods ⟨2, hT⟩) = 42 := by
    rw [htot_eq, prefixAlloc_bundleVal_succ, prefixAlloc_bundleVal_succ,
      prefixAlloc_bundleVal_zero, heval_day, heval_day, heval_day]
    simp only [BundleAllocation.mem_ofAssignment, ↓reduceIte]
    norm_num
  have ha0_1 : 14 ≤ I.val.bundleVal 0 ((I.prefixAlloc A ⟨1, by omega⟩).bundle 0) :=
    (hmms1 0).trans ((isMMSOn_iff _ _ _ _).1 (hTMMS ⟨1, by omega⟩) 0)
  have ha1_1 : 14 ≤ I.val.bundleVal 1 ((I.prefixAlloc A ⟨1, by omega⟩).bundle 1) :=
    (hmms1 1).trans ((isMMSOn_iff _ _ _ _).1 (hTMMS ⟨1, by omega⟩) 1)
  have ha0_2 : 21 ≤ I.val.bundleVal 0 ((I.prefixAlloc A ⟨2, hT⟩).bundle 0) :=
    (hmms2 0).trans ((isMMSOn_iff _ _ _ _).1 (hTMMS ⟨2, hT⟩) 0)
  have ha1_2 : 21 ≤ I.val.bundleVal 1 ((I.prefixAlloc A ⟨2, hT⟩).bundle 1) :=
    (hmms2 1).trans ((isMMSOn_iff _ _ _ _).1 (hTMMS ⟨2, hT⟩) 1)
  have heq1 : I.val.bundleVal 0 ((I.prefixAlloc A ⟨1, by omega⟩).bundle 0) = 14 := by
    linarith [hsum_two ⟨1, by omega⟩]
  have heq2 : I.val.bundleVal 0 ((I.prefixAlloc A ⟨2, hT⟩).bundle 0) = 21 := by
    linarith [hsum_two ⟨2, hT⟩]
  have hday2_eq7 : I.val.bundleVal 0 (A.bundle 0 ∩ I.roundGoods ⟨2, hT⟩) = 7 := by
    have hsp := prefixAlloc_bundleVal_succ I 1 hT A 0 0
    linarith
  rw [heval_day A 2 hT 0 0] at hday2_eq7
  split_ifs at hday2_eq7 <;> norm_num at hday2_eq7

end Theorem4

end Papers.arxiv_2607_17224
