module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Beckey, Fernando Granha Jeronimo, Pei
   Wu, "An Optimal Analysis of the Product Test", arXiv:2607.21477,
   https://arxiv.org/abs/2607.21477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capped collision probability and refinement inequality

Formalization of Section 3 (`sec:capped`) of *An Optimal Analysis of the Product Test*
(`arXiv:2607.21477`).

## Main definitions

* `Papers.arxiv_2607_21477.cappedCollisionProb`: the capped collision probability `s(ω)`
  (`def:s`).
* `Papers.arxiv_2607_21477.cappedOptimizerLen`, `Papers.arxiv_2607_21477.cappedOptimizer`:
  the explicit greedy probability vector `(ω, …, ω, r)` attaining `s(ω)`.

## Main results

* `Papers.arxiv_2607_21477.cappedCollisionProb_eq`: closed form `s(ω) = m ω² + r²` with
  `m = ⌊1 / ω⌋` and `r = 1 - m ω` (`lem:capped-simplex`).
* `Papers.arxiv_2607_21477.cappedCollisionProb_mono`: monotonicity of `s` on `(0, 1]`.
* `Papers.arxiv_2607_21477.cappedCollisionProb_le`: linear bound `s(ω) ≤ ω`.
* `Papers.arxiv_2607_21477.capped_refinement_ineq`: capped refinement inequality
  `∑ i, w i ^ 2 * s (α i) ≤ s ω` (`lem:refinement`).
-/

public section

namespace Papers.arxiv_2607_21477

open Finset

/-- The **capped collision probability** `s(ω)` (`def:s`): the supremum of `∑ j, p j ^ 2` over
all finite probability vectors `p` whose coordinates satisfy `0 ≤ p j ≤ ω` and `∑ j, p j = 1`. -/
noncomputable def cappedCollisionProb (ω : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (d : ℕ) (p : Fin d → ℝ),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, p j ≤ ω) ∧ v = ∑ j, p j ^ 2 }

/-- The support length of the greedy capped-simplex optimizer: `m = ⌊1 / ω⌋` when `1 - m ω = 0`,
and `m + 1` otherwise. -/
noncomputable def cappedOptimizerLen (ω : ℝ) : ℕ :=
  let m := Nat.floor (1 / ω)
  if 1 - (m : ℝ) * ω = 0 then m else m + 1

/-- The greedy capped-simplex optimizer `(ω, …, ω, r)` (`lem:capped-simplex`), with
`m = ⌊1 / ω⌋` coordinates equal to `ω` and one residual coordinate `r = 1 - m ω` when `r ≠ 0`. -/
noncomputable def cappedOptimizer (ω : ℝ) (j : Fin (cappedOptimizerLen ω)) : ℝ :=
  let m := Nat.floor (1 / ω)
  if (j : ℕ) < m then ω else 1 - (m : ℝ) * ω

/-- The residual mass `r = 1 - ⌊1 / ω⌋ ω` lies in `[0, ω)` for every `ω > 0`. -/
theorem cappedResidual_mem_Ico {ω : ℝ} (hω : 0 < ω) :
    0 ≤ 1 - (Nat.floor (1 / ω) : ℝ) * ω ∧ 1 - (Nat.floor (1 / ω) : ℝ) * ω < ω := by
  have h1 : (Nat.floor (1 / ω) : ℝ) ≤ 1 / ω := Nat.floor_le (by positivity)
  have h2 : 1 / ω < (Nat.floor (1 / ω) : ℝ) + 1 := Nat.lt_floor_add_one (1 / ω)
  have hm1 : (Nat.floor (1 / ω) : ℝ) * ω ≤ 1 := by
    rwa [le_div_iff₀ hω] at h1
  have hm2 : 1 < ((Nat.floor (1 / ω) : ℝ) + 1) * ω := by
    rwa [div_lt_iff₀ hω] at h2
  constructor <;> linarith

/-- Every coordinate of `cappedOptimizer ω` is strictly positive for `ω ∈ (0, 1]`. -/
theorem cappedOptimizer_pos {ω : ℝ} (hω0 : 0 < ω) (j : Fin (cappedOptimizerLen ω)) :
    0 < cappedOptimizer ω j := by
  set m := Nat.floor (1 / ω)
  set r := 1 - (m : ℝ) * ω
  have hr : 0 ≤ r := (cappedResidual_mem_Ico hω0).1
  unfold cappedOptimizer
  dsimp only
  split_ifs with h
  · exact hω0
  · have hlen := j.2
    unfold cappedOptimizerLen at hlen
    dsimp only at hlen
    split_ifs at hlen with hr0
    · omega
    · exact lt_of_le_of_ne hr (Ne.symm hr0)

/-- Every coordinate of `cappedOptimizer ω` is nonnegative for `ω > 0`. -/
theorem cappedOptimizer_nonneg {ω : ℝ} (hω0 : 0 < ω) (j : Fin (cappedOptimizerLen ω)) :
    0 ≤ cappedOptimizer ω j :=
  (cappedOptimizer_pos hω0 j).le

/-- Every coordinate of `cappedOptimizer ω` is at most `ω` for `ω > 0`. -/
theorem cappedOptimizer_le {ω : ℝ} (hω0 : 0 < ω) (j : Fin (cappedOptimizerLen ω)) :
    cappedOptimizer ω j ≤ ω := by
  unfold cappedOptimizer
  dsimp only
  split_ifs
  · exact le_rfl
  · exact (cappedResidual_mem_Ico hω0).2.le

/-- The coordinates of `cappedOptimizer ω` sum to `1` for `ω ∈ (0, 1]`. -/
theorem sum_cappedOptimizer {ω : ℝ} :
    ∑ j : Fin (cappedOptimizerLen ω), cappedOptimizer ω j = 1 := by
  set m := Nat.floor (1 / ω)
  set r := 1 - (m : ℝ) * ω
  by_cases hr0 : r = 0
  · have hlen : cappedOptimizerLen ω = m := by
      unfold cappedOptimizerLen
      exact ite_eq_left hr0
    rw [Fintype.sum_equiv (finCongr hlen) _ (fun _ : Fin m => ω)]
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    · intro j
      unfold cappedOptimizer
      have hj : (j : ℕ) < m := hlen ▸ j.2
      exact ite_eq_left hj
  · have hlen : cappedOptimizerLen ω = m + 1 := by
      unfold cappedOptimizerLen
      exact ite_eq_right hr0
    rw [Fintype.sum_equiv (finCongr hlen) _ (fun j : Fin (m + 1) => if (j : ℕ) < m then ω else r)]
    · rw [Fin.sum_univ_castSucc]
      have hinit : ∀ j : Fin m,
          (if ((j.castSucc : Fin (m + 1)) : ℕ) < m then ω else r) = ω :=
        fun j => ite_eq_left j.2
      simp_rw [hinit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ite_eq_right (by simp : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < m)]
      ring
    · intro j
      unfold cappedOptimizer
      rfl

/-- The collision probability of `cappedOptimizer ω` is `m ω² + (1 - m ω)²`. -/
theorem sum_sq_cappedOptimizer {ω : ℝ} :
    ∑ j : Fin (cappedOptimizerLen ω), cappedOptimizer ω j ^ 2 =
      (Nat.floor (1 / ω) : ℝ) * ω ^ 2 + (1 - (Nat.floor (1 / ω) : ℝ) * ω) ^ 2 := by
  set m := Nat.floor (1 / ω)
  set r := 1 - (m : ℝ) * ω
  by_cases hr0 : r = 0
  · have hlen : cappedOptimizerLen ω = m := by
      unfold cappedOptimizerLen
      exact ite_eq_left hr0
    rw [Fintype.sum_equiv (finCongr hlen) _ (fun _ : Fin m => ω ^ 2)]
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hr0]
      ring
    · intro j
      unfold cappedOptimizer
      have hj : (j : ℕ) < m := hlen ▸ j.2
      rw [ite_eq_left hj]
  · have hlen : cappedOptimizerLen ω = m + 1 := by
      unfold cappedOptimizerLen
      exact ite_eq_right hr0
    rw [Fintype.sum_equiv (finCongr hlen) _
      (fun j : Fin (m + 1) => (if (j : ℕ) < m then ω else r) ^ 2)]
    · rw [Fin.sum_univ_castSucc]
      have hinit : ∀ j : Fin m,
          (if ((j.castSucc : Fin (m + 1)) : ℕ) < m then ω else r) ^ 2 = ω ^ 2 :=
        fun j => by rw [ite_eq_left (by rw [Fin.val_castSucc]; exact j.2)]
      simp_rw [hinit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ite_eq_right (by simp : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < m)]
    · intro j
      unfold cappedOptimizer
      rfl

/-- The greedy optimizer achieves its maximum coordinate `ω` when `ω ∈ (0, 1]`. -/
theorem exists_cappedOptimizer_eq {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    ∃ j : Fin (cappedOptimizerLen ω), cappedOptimizer ω j = ω := by
  have hm_pos : 0 < Nat.floor (1 / ω) := Nat.floor_pos.mpr (one_le_div hω0 |>.mpr hω1)
  have hlen : 0 < cappedOptimizerLen ω := by
    unfold cappedOptimizerLen
    dsimp only
    split_ifs <;> omega
  refine ⟨⟨0, hlen⟩, ?_⟩
  unfold cappedOptimizer
  dsimp only
  exact ite_eq_left hm_pos

private theorem sum_sq_le_capped_closed_aux {ω : ℝ} (hω0 : 0 < ω) {d : ℕ} :
    ∀ k : ℕ, ∀ p : Fin d → ℝ,
      (∀ j, 0 ≤ p j) → (∑ j, p j = 1) → (∀ j, p j ≤ ω) →
      (univ.filter fun j => 0 < p j ∧ p j < ω).card ≤ k →
      ∑ j, p j ^ 2 ≤
        (Nat.floor (1 / ω) : ℝ) * ω ^ 2 + (1 - (Nat.floor (1 / ω) : ℝ) * ω) ^ 2 := by
  classical
  intro k
  induction k with
  | zero =>
    intro p hp0 hpsum hple hcard
    have hT : (univ.filter fun j => 0 < p j ∧ p j < ω) = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    let S := univ.filter fun j => p j = ω
    have hpart : ∀ j : Fin d, p j = 0 ∨ p j = ω := by
      intro j
      by_cases h0 : p j = 0
      · exact Or.inl h0
      · by_cases hw : p j = ω
        · exact Or.inr hw
        · exfalso
          have hmem : j ∈ univ.filter (fun j => 0 < p j ∧ p j < ω) :=
            mem_filter.mpr ⟨mem_univ j, lt_of_le_of_ne (hp0 j) (Ne.symm h0),
              lt_of_le_of_ne (hple j) hw⟩
          rw [hT] at hmem
          exact notMem_empty j hmem
    have hsum1 : ∑ j, p j = (S.card : ℝ) * ω := by
      rw [← sum_filter_add_sum_filter_not univ (fun j => p j = ω)]
      have hS : ∑ j ∈ S, p j = (S.card : ℝ) * ω := by
        rw [sum_congr rfl (fun j hj => (mem_filter.mp hj).2), sum_const, nsmul_eq_mul]
      have hSc : ∑ j ∈ univ.filter (fun j => ¬ p j = ω), p j = 0 :=
        sum_eq_zero fun j hj => (hpart j).resolve_right (mem_filter.mp hj).2
      rw [hS, hSc, add_zero]
    have hsum2 : ∑ j, p j ^ 2 = (S.card : ℝ) * ω ^ 2 := by
      rw [← sum_filter_add_sum_filter_not univ (fun j => p j = ω)]
      have hS : ∑ j ∈ S, p j ^ 2 = (S.card : ℝ) * ω ^ 2 := by
        rw [sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2]), sum_const, nsmul_eq_mul]
      have hSc : ∑ j ∈ univ.filter (fun j => ¬ p j = ω), p j ^ 2 = 0 :=
        sum_eq_zero fun j hj => by rw [(hpart j).resolve_right (mem_filter.mp hj).2]; ring
      rw [hS, hSc, add_zero]
    have hdiv : (1 : ℝ) / ω = (S.card : ℝ) := by
      rw [div_eq_iff hω0.ne']
      linarith
    have hfloor : Nat.floor (1 / ω) = S.card := by
      rw [hdiv, Nat.floor_natCast]
    rw [hsum2, hfloor]
    have hr0 : 1 - (S.card : ℝ) * ω = 0 := by linarith
    rw [hr0]
    ring_nf
    exact le_rfl
  | succ k ih =>
    intro p hp0 hpsum hple hcard
    let T := univ.filter fun j => 0 < p j ∧ p j < ω
    by_cases hT1 : T.card ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT1 with hT0 | hTeq1
      · exact ih p hp0 hpsum hple (by dsimp only [T] at hT0; omega)
      · obtain ⟨i₀, hi₀⟩ := card_eq_one.mp hTeq1
        have hi₀_mem : i₀ ∈ T := by rw [hi₀]; exact mem_singleton_self i₀
        have hi₀_prop : 0 < p i₀ ∧ p i₀ < ω := (mem_filter.mp hi₀_mem).2
        let S := univ.filter fun j => p j = ω
        have hi₀_notS : i₀ ∉ S := fun h => ne_of_lt hi₀_prop.2 (mem_filter.mp h).2
        have hother : ∀ j : Fin d, j ≠ i₀ → p j = 0 ∨ p j = ω := by
          intro j hj
          by_cases h0 : p j = 0
          · exact Or.inl h0
          · by_cases hw : p j = ω
            · exact Or.inr hw
            · exfalso
              have hmem : j ∈ T := mem_filter.mpr ⟨mem_univ j,
                lt_of_le_of_ne (hp0 j) (Ne.symm h0), lt_of_le_of_ne (hple j) hw⟩
              rw [hi₀] at hmem
              exact hj (mem_singleton.mp hmem)
        have hsum1 : ∑ j, p j = (S.card : ℝ) * ω + p i₀ := by
          rw [← sum_filter_add_sum_filter_not univ (fun j => p j = ω)]
          have hS : ∑ j ∈ S, p j = (S.card : ℝ) * ω := by
            rw [sum_congr rfl (fun j hj => (mem_filter.mp hj).2), sum_const, nsmul_eq_mul]
          have hSc : ∑ j ∈ univ.filter (fun j => ¬ p j = ω), p j = p i₀ := by
            rw [sum_eq_single i₀]
            · intro j hj hji
              exact (hother j hji).resolve_right (mem_filter.mp hj).2
            · intro hni
              exfalso
              exact hni (mem_filter.mpr ⟨mem_univ i₀, ne_of_lt hi₀_prop.2⟩)
          rw [hS, hSc]
        have hsum2 : ∑ j, p j ^ 2 = (S.card : ℝ) * ω ^ 2 + p i₀ ^ 2 := by
          rw [← sum_filter_add_sum_filter_not univ (fun j => p j = ω)]
          have hS : ∑ j ∈ S, p j ^ 2 = (S.card : ℝ) * ω ^ 2 := by
            rw [sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2]), sum_const, nsmul_eq_mul]
          have hSc : ∑ j ∈ univ.filter (fun j => ¬ p j = ω), p j ^ 2 = p i₀ ^ 2 := by
            rw [sum_eq_single i₀]
            · intro j hj hji
              rw [(hother j hji).resolve_right (mem_filter.mp hj).2]
              ring
            · intro hni
              exfalso
              exact hni (mem_filter.mpr ⟨mem_univ i₀, ne_of_lt hi₀_prop.2⟩)
          rw [hS, hSc]
        have hle_div : (S.card : ℝ) ≤ 1 / ω := by
          rw [le_div_iff₀ hω0]
          linarith
        have hdiv_lt : 1 / ω < (S.card : ℝ) + 1 := by
          rw [div_lt_iff₀ hω0]
          linarith
        have hfloor : Nat.floor (1 / ω) = S.card :=
          (Nat.floor_eq_iff (by positivity)).mpr ⟨hle_div, hdiv_lt⟩
        have hpi₀ : p i₀ = 1 - (S.card : ℝ) * ω := by linarith
        rw [hsum2, hfloor, hpi₀]
    · -- At least two coordinates lie strictly in `(0, ω)`: transfer mass between them.
      have hT2 : 1 < T.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hT2
      have ha_prop : 0 < p a ∧ p a < ω := (mem_filter.mp ha).2
      have hb_prop : 0 < p b ∧ p b < ω := (mem_filter.mp hb).2
      -- Order the two indices so that `p i ≤ p j`.
      obtain ⟨i, j, hij, hi_prop, hj_prop, hle_ij⟩ :
          ∃ i j : Fin d, i ≠ j ∧ (0 < p i ∧ p i < ω) ∧ (0 < p j ∧ p j < ω) ∧ p i ≤ p j := by
        rcases le_total (p a) (p b) with h | h
        · exact ⟨a, b, hab, ha_prop, hb_prop, h⟩
        · exact ⟨b, a, hab.symm, hb_prop, ha_prop, h⟩
      let δ := min (p i) (ω - p j)
      have hδ_pos : 0 < δ := lt_min hi_prop.1 (sub_pos.mpr hj_prop.2)
      let p' : Fin d → ℝ := fun l =>
        if l = i then p i - δ else if l = j then p j + δ else p l
      have hp'0 : ∀ l, 0 ≤ p' l := by
        intro l
        dsimp only [p']
        split_ifs with hli hlj
        · linarith [min_le_left (p i) (ω - p j)]
        · linarith [hj_prop.1, hδ_pos]
        · exact hp0 l
      have hp'le : ∀ l, p' l ≤ ω := by
        intro l
        dsimp only [p']
        split_ifs with hli hlj
        · linarith [hi_prop.2, hδ_pos]
        · linarith [min_le_right (p i) (ω - p j)]
        · exact hple l
      have hp'sum : ∑ l, p' l = 1 := by
        rw [← hpsum]
        have hsub : ∑ l, (p' l - p l) = 0 := by
          have hsupp : ∀ l : Fin d, l ≠ i → l ≠ j → p' l - p l = 0 := by
            intro l hli hlj
            simp [p', hli, hlj]
          have hpair : ∑ l, (p' l - p l) = (p' i - p i) + (p' j - p j) := by
            rw [← add_sum_erase _ _ (mem_univ i),
              ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
            have hrest : ∑ l ∈ (univ.erase i).erase j, (p' l - p l) = 0 :=
              sum_eq_zero fun l hl => hsupp l (mem_erase.mp (mem_erase.mp hl).2).1
                (mem_erase.mp hl).1
            rw [hrest, add_zero]
          rw [hpair]
          simp [p', hij.symm]
        linarith [sum_sub_distrib (s := univ) (f := p') (g := p)]
      have hsq_le : ∑ l, p l ^ 2 ≤ ∑ l, p' l ^ 2 := by
        have hsub : ∑ l, (p' l ^ 2 - p l ^ 2) = (p' i ^ 2 - p i ^ 2) + (p' j ^ 2 - p j ^ 2) := by
          rw [← add_sum_erase _ _ (mem_univ i),
            ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
          have hrest : ∑ l ∈ (univ.erase i).erase j, (p' l ^ 2 - p l ^ 2) = 0 :=
            sum_eq_zero fun l hl => by
              have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
              have hlj : l ≠ j := (mem_erase.mp hl).1
              simp [p', hli, hlj]
          rw [hrest, add_zero]
        have hdiff_pos : 0 ≤ (p' i ^ 2 - p i ^ 2) + (p' j ^ 2 - p j ^ 2) := by
          have hpi : p' i = p i - δ := ite_eq_left rfl
          have hpj : p' j = p j + δ := by simp [p', hij.symm]
          rw [hpi, hpj]
          nlinarith
        linarith [sum_sub_distrib (s := univ) (f := fun l => p' l ^ 2) (g := fun l => p l ^ 2)]
      let T' := univ.filter fun l => 0 < p' l ∧ p' l < ω
      have hT'_ssub : T' ⊂ T := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun l hl => ?_, fun heq => ?_⟩
        · have hl' := (mem_filter.mp hl).2
          refine mem_filter.mpr ⟨mem_univ l, ?_⟩
          by_cases hli : l = i
          · subst hli; exact hi_prop
          · by_cases hlj : l = j
            · subst hlj; exact hj_prop
            · simpa [p', hli, hlj] using hl'
        · rcases le_total (p i) (ω - p j) with hmin | hmin
          · have hδ : δ = p i := min_eq_left hmin
            have hni : i ∉ T' := by
              simp [T', p', hδ]
            have hiT : i ∈ T := mem_filter.mpr ⟨mem_univ i, hi_prop⟩
            exact hni (heq ▸ hiT)
          · have hδ : δ = ω - p j := min_eq_right hmin
            have hnj : j ∉ T' := by
              simp [T', p', hij.symm, hδ]
            have hjT : j ∈ T := mem_filter.mpr ⟨mem_univ j, hj_prop⟩
            exact hnj (heq ▸ hjT)
      have hT'_card : T'.card ≤ k := Nat.le_of_lt_succ ((card_lt_card hT'_ssub).trans_le hcard)
      exact hsq_le.trans (ih p' hp'0 hp'sum hp'le hT'_card)

/-- Every finite probability vector capped by `ω` has collision probability at most
`⌊1 / ω⌋ ω² + (1 - ⌊1 / ω⌋ ω)²`. -/
theorem sum_sq_le_cappedClosed {ι : Type*} [Fintype ι] {ω : ℝ} (hω0 : 0 < ω)
    {p : ι → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1) (hple : ∀ j, p j ≤ ω) :
    ∑ j, p j ^ 2 ≤
      (Nat.floor (1 / ω) : ℝ) * ω ^ 2 + (1 - (Nat.floor (1 / ω) : ℝ) * ω) ^ 2 := by
  let e := Fintype.equivFin ι
  let q : Fin (Fintype.card ι) → ℝ := p ∘ e.symm
  have hq0 : ∀ j, 0 ≤ q j := fun j => hp0 (e.symm j)
  have hqsum : ∑ j, q j = 1 := (e.symm.sum_comp p).trans hpsum
  have hqle : ∀ j, q j ≤ ω := fun j => hple (e.symm j)
  have hqsq : ∑ j, q j ^ 2 = ∑ j, p j ^ 2 := e.symm.sum_comp (fun x => p x ^ 2)
  rw [← hqsq]
  exact sum_sq_le_capped_closed_aux hω0 _ q hq0 hqsum hqle le_rfl

/-- **Lemma (`lem:capped-simplex`, Capped-simplex optimizer)**: for `ω ∈ (0, 1]`, with
`m = ⌊1 / ω⌋` and `r = 1 - m ω`, we have `s(ω) = m ω² + r²`, attained by `cappedOptimizer ω`. -/
theorem cappedCollisionProb_eq {ω : ℝ} (hω0 : 0 < ω) :
    cappedCollisionProb ω =
      (Nat.floor (1 / ω) : ℝ) * ω ^ 2 + (1 - (Nat.floor (1 / ω) : ℝ) * ω) ^ 2 := by
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨_, cappedOptimizerLen ω, cappedOptimizer ω,
        cappedOptimizer_nonneg hω0, sum_cappedOptimizer, cappedOptimizer_le hω0, rfl⟩
    · rintro v ⟨d, p, hp0, hpsum, hple, rfl⟩
      exact sum_sq_le_cappedClosed hω0 hp0 hpsum hple
  · rw [← sum_sq_cappedOptimizer (ω := ω)]
    refine le_csSup ?_ ?_
    · refine ⟨(Nat.floor (1 / ω) : ℝ) * ω ^ 2 + (1 - (Nat.floor (1 / ω) : ℝ) * ω) ^ 2, ?_⟩
      rintro v ⟨d, p, hp0, hpsum, hple, rfl⟩
      exact sum_sq_le_cappedClosed hω0 hp0 hpsum hple
    · exact ⟨cappedOptimizerLen ω, cappedOptimizer ω,
        cappedOptimizer_nonneg hω0, sum_cappedOptimizer, cappedOptimizer_le hω0, rfl⟩

/-- Any finite probability vector capped by `ω > 0` has collision probability at most `s(ω)`. -/
theorem sum_sq_le_cappedCollisionProb {ι : Type*} [Fintype ι] {ω : ℝ} (hω0 : 0 < ω)
    {p : ι → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1) (hple : ∀ j, p j ≤ ω) :
    ∑ j, p j ^ 2 ≤ cappedCollisionProb ω := by
  rw [cappedCollisionProb_eq hω0]
  exact sum_sq_le_cappedClosed hω0 hp0 hpsum hple

/-- For `ω = 0`, the capped feasible set is empty so `s(0) = 0`. -/
theorem cappedCollisionProb_zero : cappedCollisionProb 0 = 0 := by
  have hempty : { v : ℝ | ∃ (d : ℕ) (p : Fin d → ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, p j ≤ 0) ∧ v = ∑ j, p j ^ 2 } = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro d p ⟨hp0, hpsum, hple, _⟩
    have h0 : ∑ j, p j = 0 := sum_eq_zero fun j _ => le_antisymm (hple j) (hp0 j)
    linarith
  rw [cappedCollisionProb, hempty, Real.sSup_empty]

/-- At `ω = 1`, `s(1) = 1`. -/
theorem cappedCollisionProb_one : cappedCollisionProb 1 = 1 := by
  rw [cappedCollisionProb_eq one_pos]
  norm_num

/-- For every `ω > 0`, `0 < s(ω)`. -/
theorem cappedCollisionProb_pos {ω : ℝ} (hω0 : 0 < ω) : 0 < cappedCollisionProb ω := by
  rw [cappedCollisionProb_eq hω0]
  have hr := cappedResidual_mem_Ico hω0
  by_cases hm : Nat.floor (1 / ω) = 0
  · rw [hm]
    norm_num
  · have hm1 : (1 : ℝ) ≤ (Nat.floor (1 / ω) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    nlinarith [sq_nonneg (1 - (Nat.floor (1 / ω) : ℝ) * ω)]

/-- For every `ω ≥ 0`, `0 ≤ s(ω)`. -/
theorem cappedCollisionProb_nonneg {ω : ℝ} (hω0 : 0 ≤ ω) : 0 ≤ cappedCollisionProb ω := by
  rcases eq_or_lt_of_le hω0 with rfl | hpos
  · rw [cappedCollisionProb_zero]
  · exact (cappedCollisionProb_pos hpos).le

/-- **Monotonicity of `s`** (`lem:capped-simplex`): `s(ω₁) ≤ s(ω₂)` whenever `0 ≤ ω₁ ≤ ω₂`. -/
@[gcongr]
theorem cappedCollisionProb_mono {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hle : ω₁ ≤ ω₂) :
    cappedCollisionProb ω₁ ≤ cappedCollisionProb ω₂ := by
  rcases eq_or_lt_of_le hω₁ with rfl | hpos
  · rw [cappedCollisionProb_zero]
    exact cappedCollisionProb_nonneg hle
  · rw [cappedCollisionProb_eq hpos, ← sum_sq_cappedOptimizer (ω := ω₁)]
    exact sum_sq_le_cappedCollisionProb (lt_of_lt_of_le hpos hle)
      (cappedOptimizer_nonneg hpos) sum_cappedOptimizer
      (fun j => (cappedOptimizer_le hpos j).trans hle)

/-- **Linear upper bound on `s`** (`lem:capped-simplex`): `s(ω) ≤ ω` for every `ω ≥ 0`. -/
theorem cappedCollisionProb_le {ω : ℝ} (hω0 : 0 ≤ ω) : cappedCollisionProb ω ≤ ω := by
  rcases eq_or_lt_of_le hω0 with rfl | hpos
  · rw [cappedCollisionProb_zero]
  · rw [cappedCollisionProb_eq hpos, ← sum_sq_cappedOptimizer (ω := ω)]
    calc
      ∑ j : Fin (cappedOptimizerLen ω), cappedOptimizer ω j ^ 2
        ≤ ∑ j : Fin (cappedOptimizerLen ω), ω * cappedOptimizer ω j := by
          refine sum_le_sum fun j _ => ?_
          have hnn := cappedOptimizer_nonneg hpos j
          have hle := cappedOptimizer_le hpos j
          nlinarith
      _ = ω * ∑ j : Fin (cappedOptimizerLen ω), cappedOptimizer ω j := (mul_sum ..).symm
      _ = ω := by rw [sum_cappedOptimizer, mul_one]

/-- On each interval `ω ∈ (1 / (m + 1), 1 / m]` (`m ≥ 1`), `⌊1 / ω⌋ = m` and `s(ω)` is the
quadratic `1 - 2 m ω + m (m + 1) ω²`, while `(1 + s(ω)) / 2 = 1 - m ω + m (m + 1) / 2 * ω²`. -/
theorem floor_inv_eq_of_mem_Ioc {m : ℕ} (hm : 1 ≤ m) {ω : ℝ}
    (hlo : 1 / ((m : ℝ) + 1) < ω) (hhi : ω ≤ 1 / (m : ℝ)) :
    Nat.floor (1 / ω) = m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hω0 : 0 < ω := lt_trans (by positivity) hlo
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · exact (le_div_iff₀ hω0).mpr (by rwa [mul_comm, ← le_div_iff₀ hm_pos])
  · rw [div_lt_iff₀ hω0]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hlo
    linarith

/-- Piecewise quadratic formula for `(1 + s(ω)) / 2` on `(1 / (m + 1), 1 / m]`. -/
theorem half_one_add_cappedCollisionProb_piece {m : ℕ} (hm : 1 ≤ m) {ω : ℝ}
    (hlo : 1 / ((m : ℝ) + 1) < ω) (hhi : ω ≤ 1 / (m : ℝ)) :
    (1 + cappedCollisionProb ω) / 2 =
      1 - (m : ℝ) * ω + (m : ℝ) * ((m : ℝ) + 1) / 2 * ω ^ 2 := by
  have hω0 : 0 < ω := lt_trans (by positivity) hlo
  rw [cappedCollisionProb_eq hω0, floor_inv_eq_of_mem_Ioc hm hlo hhi]
  ring

/-- Exact gap formula `ω - s(ω) = (1 - m ω) ((m + 1) ω - 1)` on `(1 / (m + 1), 1 / m]`
(Section 7, `sec:qma-collapse`). -/
theorem sub_cappedCollisionProb_piece {m : ℕ} (hm : 1 ≤ m) {ω : ℝ}
    (hlo : 1 / ((m : ℝ) + 1) < ω) (hhi : ω ≤ 1 / (m : ℝ)) :
    ω - cappedCollisionProb ω = (1 - (m : ℝ) * ω) * (((m : ℝ) + 1) * ω - 1) := by
  have hω0 : 0 < ω := lt_trans (by positivity) hlo
  rw [cappedCollisionProb_eq hω0, floor_inv_eq_of_mem_Ioc hm hlo hhi]
  ring

/-- At reciprocal points `ω = 1 / d` (`d ≥ 1`), `s(1 / d) = 1 / d`. -/
theorem cappedCollisionProb_inv_nat {d : ℕ} (hd : 1 ≤ d) :
    cappedCollisionProb (1 / (d : ℝ)) = 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hω0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  rw [cappedCollisionProb_eq hω0]
  have hinv : 1 / (1 / (d : ℝ)) = (d : ℝ) := one_div_one_div _
  rw [hinv, Nat.floor_natCast]
  field_simp
  ring

/-- **Lemma (`lem:refinement`, Capped refinement inequality)**: if `w` is a finite probability
vector and `α i ∈ (0, 1]` satisfies `w i * α i ≤ ω` for every `i` with `w i > 0`, then
`∑ i, w i ^ 2 * s(α i) ≤ s(ω)`. -/
theorem capped_refinement_ineq {ι : Type*} [Fintype ι] {w α : ι → ℝ} {ω : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1)
    (hcap : ∀ i, 0 < w i → w i * α i ≤ ω) :
    ∑ i, w i ^ 2 * cappedCollisionProb (α i) ≤ cappedCollisionProb ω := by
  -- First show `0 < ω` from `∑ w i = 1` and `α i > 0`.
  have hω_pos : 0 < ω := by
    have hex : ∃ i, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i, w i = 0 := sum_eq_zero fun i _ => le_antisymm (hall i) (hw0 i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos hi₀ (hα i₀).1) (hcap i₀ hi₀)
  -- Define the refined probability vector on `Σ i, Fin (cappedOptimizerLen (α i))`.
  let v : (Σ i : ι, Fin (cappedOptimizerLen (α i))) → ℝ :=
    fun p => w p.1 * cappedOptimizer (α p.1) p.2
  have hv0 : ∀ p, 0 ≤ v p := fun p =>
    mul_nonneg (hw0 p.1) (cappedOptimizer_nonneg (hα p.1).1 p.2)
  have hvsum : ∑ p, v p = 1 := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ i, ∑ j : Fin (cappedOptimizerLen (α i)), w i * cappedOptimizer (α i) j = w i :=
      fun i => by rw [← mul_sum, sum_cappedOptimizer, mul_one]
    simp_rw [v, hinner, hwsum]
  have hvle : ∀ p, v p ≤ ω := by
    intro ⟨i, j⟩
    dsimp only [v]
    rcases eq_or_lt_of_le (hw0 i) with hwi0 | hwi_pos
    · rw [← hwi0, zero_mul]
      exact hω_pos.le
    · exact (mul_le_mul_of_nonneg_left (cappedOptimizer_le (hα i).1 j) hwi_pos.le).trans
        (hcap i hwi_pos)
  have hbound := sum_sq_le_cappedCollisionProb hω_pos hv0 hvsum hvle
  have hsum_sq : ∑ p, v p ^ 2 = ∑ i, w i ^ 2 * cappedCollisionProb (α i) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [v]
    simp_rw [mul_pow, ← mul_sum, sum_sq_cappedOptimizer, ← cappedCollisionProb_eq (hα i).1]
  linarith

end Papers.arxiv_2607_21477

end
