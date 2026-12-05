module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Honorato-Droguett, "Linear-Time
   Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic
   Domains", arXiv:2608.22219, https://arxiv.org/abs/2608.22219. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22219.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic Properties, Order Preservation, Compactness, and Cyclic Gap Lemmas

This module proves the foundational structural results used throughout the formalization of
`arXiv:2608.22219`:

* **Line rearrangement and order preservation** (`line_rearrangement`,
  `optLineConn_eq_ordered`, `optLineSpread_eq_ordered`): sorting any feasible linear configuration
  does not increase either `cost₁` or `cost∞` when `P` is monotone.
* **Existence of optimal solutions** (`exists_min_on_closed_line`, `exists_min_on_closed_cyclic`,
  and instantiations for uniform linear, individual-threshold linear, and cyclic instances):
  via compactness, every nonempty feasible problem admits an optimal solution that simultaneously
  minimizes `cost₁` among all optimal solutions.
* **Cyclic gap and feasibility lemmas** (`sum_cyclicGap`, `cyclicConn_feasible_iff_length_le`,
  `cyclicSpread_feasible_iff_length_ge`, `isCyclicConnFeasible_of_step_le`, rotation and
  permutation invariances).
-/

public section

namespace Papers.arxiv_2608_22219

/-! ### Helper Continuity Lemmas -/

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sup'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun x ↦ (insert a s).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s.sup' hs' (fun i ↦ f i x)) := by
        ext x
        exact Finset.sup'_insert hs' (fun i ↦ f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hse
      have heq : (fun x ↦ Finset.sup' (insert a (∅ : Finset ι)) hs (fun i ↦ f i x)) = f a := by
        ext x
        exact Finset.sup'_singleton (b := a) (f := fun i ↦ f i x)
      rw [heq]
      exact hf a (Finset.mem_insert_self a ∅)

private theorem coe_toIcoMod_addCircle {L : ℝ} (hL : 0 < L) (a x : ℝ) :
    ((toIcoMod hL a x : ℝ) : AddCircle L) = (x : AddCircle L) := by
  have hsub : toIcoMod hL a x = x - (toIcoDiv hL a x : ℝ) * L := by
    linarith [toIcoMod_add_toIcoDiv_mul hL a x]
  rw [hsub, AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, sub_zero]

/-! ### Line Rearrangement Inequality and Order Preservation -/

/-- Pairwise uncrossing inequality on `ℝ`: if `p₁ ≤ p₂` and `q₂ ≤ q₁`, swapping `q₁` and `q₂`
does not increase either the sum of distances or the maximum distance. -/
theorem swap_dist_le {p₁ p₂ q₁ q₂ : ℝ} (hp : p₁ ≤ p₂) (hq : q₂ ≤ q₁) :
    (dist p₁ q₂ + dist p₂ q₁ ≤ dist p₁ q₁ + dist p₂ q₂) ∧
    (max (dist p₁ q₂) (dist p₂ q₁) ≤ max (dist p₁ q₁) (dist p₂ q₂)) := by
  simp only [Real.dist_eq]
  constructor
  · rcases le_total p₁ q₂ with h1 | h1 <;> rcases le_total p₂ q₁ with h2 | h2 <;>
      rcases le_total p₁ q₁ with h3 | h3 <;> rcases le_total p₂ q₂ with h4 | h4 <;>
      simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos,
        h1, h2, h3, h4] <;> linarith
  · rw [max_le_iff]
    constructor
    · rw [abs_le]
      constructor
      · have h : q₂ - p₁ ≤ |p₁ - q₁| := by
          have := le_abs_self (q₁ - p₁)
          rw [abs_sub_comm] at this
          linarith
        linarith [le_max_left |p₁ - q₁| |p₂ - q₂|]
      · have h : p₁ - q₂ ≤ |p₂ - q₂| := by
          have := le_abs_self (p₂ - q₂)
          linarith
        exact le_trans h (le_max_right _ _)
    · rw [abs_le]
      constructor
      · have h : q₁ - p₂ ≤ |p₁ - q₁| := by
          have := le_abs_self (q₁ - p₁)
          rw [abs_sub_comm] at this
          linarith
        linarith [le_max_left |p₁ - q₁| |p₂ - q₂|]
      · have h : p₂ - q₁ ≤ |p₂ - q₂| := by
          have := le_abs_self (p₂ - q₂)
          linarith
        exact le_trans h (le_max_right _ _)

private noncomputable def invFinset {n : ℕ} (Q : Fin n → ℝ) : Finset (Fin n × Fin n) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.1 < p.2 ∧ Q p.2 < Q p.1)

private theorem invFinset_swap_card_lt {n : ℕ} (Q : Fin n → ℝ) {i j : Fin n}
    (hij : i < j) (hQ : Q j < Q i) :
    (invFinset (Q ∘ Equiv.swap i j)).card < (invFinset Q).card := by
  classical
  let Q' := Q ∘ Equiv.swap i j
  let pairInv (R : Fin n → ℝ) (p : Fin n × Fin n) : ℕ :=
    if p.1 < p.2 ∧ R p.2 < R p.1 then 1 else 0
  have hsum : ∀ R : Fin n → ℝ, (invFinset R).card = ∑ p : Fin n × Fin n, pairInv R p := by
    intro R
    simp only [invFinset, pairInv, Finset.card_filter, Finset.univ_product_univ]
  rw [hsum Q', hsum Q, Fintype.sum_prod_type, Fintype.sum_prod_type]
  let invWith (R : Fin n → ℝ) (k : Fin n) : ℕ :=
    pairInv R (i, k) + pairInv R (k, i) + pairInv R (j, k) + pairInv R (k, j)
  have hQ'_i : Q' i = Q j := by simp [Q']
  have hQ'_j : Q' j = Q i := by simp [Q']
  have hQ'_other : ∀ k, k ≠ i → k ≠ j → Q' k = Q k := by
    intro k hki hkj
    simp [Q', Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hinvWith_le : ∀ k, k ≠ i → k ≠ j → invWith Q' k ≤ invWith Q k := by
    intro k hki hkj
    simp only [invWith, pairInv, hQ'_i, hQ'_j, hQ'_other k hki hkj]
    by_cases hki_lt : k < i
    · have hkj_lt : k < j := lt_trans hki_lt hij
      have hik : ¬ i < k := not_lt.mpr hki_lt.le
      have hjk : ¬ j < k := not_lt.mpr hkj_lt.le
      simp only [hki_lt, hkj_lt, hik, hjk, true_and, false_and, ↓reduceIte]
      omega
    · by_cases hjk_lt : j < k
      · have hik_lt : i < k := lt_trans hij hjk_lt
        have hki' : ¬ k < i := not_lt.mpr hik_lt.le
        have hkj' : ¬ k < j := not_lt.mpr hjk_lt.le
        simp only [hik_lt, hjk_lt, hki', hkj', true_and, false_and, ↓reduceIte]
        omega
      · have hik_lt : i < k := lt_of_le_of_ne (not_lt.mp hki_lt) hki.symm
        have hkj_lt : k < j := lt_of_le_of_ne (not_lt.mp hjk_lt) hkj
        have hki' : ¬ k < i := not_lt.mpr hik_lt.le
        have hjk' : ¬ j < k := not_lt.mpr hkj_lt.le
        simp only [hik_lt, hkj_lt, hki', hjk', true_and, false_and, ↓reduceIte]
        split_ifs <;> first | omega | linarith
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hi_not_S : i ∉ S := by simp [S]
  have hj_not_S : j ∉ S := by simp [S]
  have hij_ne : i ≠ j := ne_of_lt hij
  have hsplit : ∀ (R : Fin n → ℝ),
      ∑ a : Fin n, ∑ b : Fin n, pairInv R (a, b) =
        pairInv R (i, j) + pairInv R (j, i) + pairInv R (i, i) + pairInv R (j, j) +
        (∑ k ∈ S, invWith R k) + (∑ a ∈ S, ∑ b ∈ S, pairInv R (a, b)) := by
    intro R
    have hU : (Finset.univ : Finset (Fin n)) = insert i (insert j S) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_erase, and_true, true_iff]
      by_cases hxi : x = i
      · exact Or.inl hxi
      · by_cases hxj : x = j
        · exact Or.inr (Or.inl hxj)
        · exact Or.inr (Or.inr ⟨hxj, hxi⟩)
    have hi_not : i ∉ insert j S := by simp [hij_ne, hi_not_S]
    rw [hU, Finset.sum_insert hi_not, Finset.sum_insert hj_not_S]
    simp only [Finset.sum_insert hi_not, Finset.sum_insert hj_not_S, invWith]
    simp only [Finset.sum_add_distrib]
    ring
  rw [hsplit Q', hsplit Q]
  have hSS : ∑ a ∈ S, ∑ b ∈ S, pairInv Q' (a, b) = ∑ a ∈ S, ∑ b ∈ S, pairInv Q (a, b) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have haj : a ≠ j := (Finset.mem_erase.mp ha).1
    have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
    simp only [pairInv, hQ'_other a hai haj, hQ'_other b hbi hbj]
  have hS_le : ∑ k ∈ S, invWith Q' k ≤ ∑ k ∈ S, invWith Q k := by
    apply Finset.sum_le_sum
    intro k hk
    exact hinvWith_le k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1
  have hdiag : ∀ (R : Fin n → ℝ) (x : Fin n), pairInv R (x, x) = 0 := by
    intro R x
    simp [pairInv]
  have hji : ∀ (R : Fin n → ℝ), pairInv R (j, i) = 0 := by
    intro R
    simp [pairInv, not_lt.mpr hij.le]
  have hij_Q : pairInv Q (i, j) = 1 := by simp [pairInv, hij, hQ]
  have hij_Q' : pairInv Q' (i, j) = 0 := by
    simp [pairInv, hQ'_i, hQ'_j, not_lt.mpr hQ.le]
  rw [hSS, hdiag, hdiag, hdiag, hdiag, hji, hji, hij_Q, hij_Q']
  omega

/-- Line rearrangement inequality: when `P` is monotone, sorting `Q` by any permutation `σ`
making `Q ∘ σ` monotone does not increase either `lineCostOne` or `lineCostInf`. -/
theorem line_rearrangement {n : ℕ} {P Q : Fin n → ℝ} (hP : Monotone P)
    {σ : Equiv.Perm (Fin n)} (hQσ : Monotone (Q ∘ σ)) :
    lineCostOne P (Q ∘ σ) ≤ lineCostOne P Q ∧ lineCostInf P (Q ∘ σ) ≤ lineCostInf P Q := by
  suffices h : ∀ k : ℕ, ∀ R : Fin n → ℝ, (invFinset R).card = k →
      ∃ τ : Equiv.Perm (Fin n), Monotone (R ∘ τ) ∧
        lineCostOne P (R ∘ τ) ≤ lineCostOne P R ∧ lineCostInf P (R ∘ τ) ≤ lineCostInf P R by
    obtain ⟨τ, hRτ, h1, h2⟩ := h (invFinset Q).card Q rfl
    have heq : Q ∘ σ = Q ∘ τ := Tuple.unique_monotone hQσ hRτ
    rw [heq]
    exact ⟨h1, h2⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R hk
    by_cases hmono : Monotone R
    · exact ⟨Equiv.refl _, hmono, le_rfl, le_rfl⟩
    · have hne : R ≠ R ∘ Tuple.sort R := by
        intro heq
        exact hmono (heq ▸ Tuple.monotone_sort R)
      obtain ⟨i, j, hij, hRij⟩ := Tuple.antitone_pair_of_not_sorted hne
      let R' := R ∘ Equiv.swap i j
      have hlt : (invFinset R').card < k := hk ▸ invFinset_swap_card_lt R hij hRij
      obtain ⟨τ', hR'τ, h1', h2'⟩ := ih (invFinset R').card hlt R' rfl
      refine ⟨τ'.trans (Equiv.swap i j), ?_, ?_, ?_⟩
      · simpa only [R', Function.comp_def, Equiv.trans_apply] using hR'τ
      · have hswap1 : lineCostOne P R' ≤ lineCostOne P R := by
          classical
          rw [lineCostOne_eq_sum_dist, lineCostOne_eq_sum_dist]
          have hne_ij : i ≠ j := ne_of_lt hij
          have hS : (Finset.univ : Finset (Fin n)) =
              insert i (insert j ((Finset.univ.erase i).erase j)) := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, and_true, true_iff]
            by_cases hxi : x = i
            · exact Or.inl hxi
            · by_cases hxj : x = j
              · exact Or.inr (Or.inl hxj)
              · exact Or.inr (Or.inr ⟨hxj, hxi⟩)
          have hi_not : i ∉ insert j ((Finset.univ.erase i).erase j) := by simp [hne_ij]
          have hj_not : j ∉ (Finset.univ.erase i).erase j := by simp
          rw [hS, Finset.sum_insert hi_not, Finset.sum_insert hj_not,
            Finset.sum_insert hi_not, Finset.sum_insert hj_not]
          have hrest : ∑ x ∈ (Finset.univ.erase i).erase j, dist (P x) (R' x) =
              ∑ x ∈ (Finset.univ.erase i).erase j, dist (P x) (R x) := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
            simp [R', Equiv.swap_apply_of_ne_of_ne hxi hxj]
          rw [hrest]
          have hpair := (swap_dist_le (hP hij.le) hRij.le).1
          simp only [R', Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          linarith
        have hcomp : R ∘ ⇑(τ'.trans (Equiv.swap i j)) = R' ∘ ⇑τ' := by
          ext x
          rfl
        rw [hcomp]
        exact le_trans h1' hswap1
      · have hswap2 : lineCostInf P R' ≤ lineCostInf P R := by
          by_cases hn : 0 < n
          · rw [lineCostInf_le_iff hn]
            intro x
            by_cases hxi : x = i
            · rw [hxi]
              have hpair := (swap_dist_le (hP hij.le) hRij.le).2
              simp only [R', Function.comp_apply, Equiv.swap_apply_left]
              exact le_trans (le_max_left _ _) (le_trans hpair
                (max_le (dist_le_lineCostInf P R i) (dist_le_lineCostInf P R j)))
            · by_cases hxj : x = j
              · rw [hxj]
                have hpair := (swap_dist_le (hP hij.le) hRij.le).2
                simp only [R', Function.comp_apply, Equiv.swap_apply_right]
                exact le_trans (le_max_right _ _) (le_trans hpair
                  (max_le (dist_le_lineCostInf P R i) (dist_le_lineCostInf P R j)))
              · simp only [R', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxi hxj]
                exact dist_le_lineCostInf P R x
          · omega
        have hcomp : R ∘ ⇑(τ'.trans (Equiv.swap i j)) = R' ∘ ⇑τ' := by
          ext x
          rfl
        rw [hcomp]
        exact le_trans h2' hswap2

/-- For monotone `P`, sorting `Q` does not increase `lineCost` for either objective. -/
theorem lineCost_rearrangement {n : ℕ} (obj : Objective) {P Q : Fin n → ℝ}
    (hP : Monotone P) {σ : Equiv.Perm (Fin n)} (hQσ : Monotone (Q ∘ σ)) :
    lineCost obj P (Q ∘ σ) ≤ lineCost obj P Q := by
  cases obj
  · rw [lineCost_minSum, lineCost_minSum]
    exact (line_rearrangement hP hQσ).1
  · rw [lineCost_minMax, lineCost_minMax]
    exact (line_rearrangement hP hQσ).2

/-- On the line with monotone `P`, `optLineConn` coincides with the infimum over order-preserving
Connectivity-Maintenance solutions. -/
theorem optLineConn_eq_ordered {n : ℕ} (obj : Objective) {P : Fin n → ℝ} (hP : Monotone P)
    (r : ℝ) :
    optLineConn obj P r =
      sInf { c : ℝ | ∃ Q : Fin n → ℝ, IsOrderedLineConnFeasible r Q ∧ c = lineCost obj P Q } := by
  have hbdd' :
      BddBelow { c : ℝ | ∃ Q : Fin n → ℝ, IsOrderedLineConnFeasible r Q ∧ c = lineCost obj P Q } :=
    ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact lineCost_nonneg obj P Q⟩
  by_cases hne : ∃ Q : Fin n → ℝ, IsOrderedLineConnFeasible r Q
  · apply le_antisymm
    · apply le_csInf
      · obtain ⟨Q, hQ⟩ := hne
        exact ⟨lineCost obj P Q, Q, hQ, rfl⟩
      · rintro _ ⟨Q, hQ, rfl⟩
        exact optLineConn_le obj hQ.to_feasible
    · apply le_optLineConn obj
      · obtain ⟨Q, hQ⟩ := hne
        exact ⟨Q, hQ.to_feasible⟩
      · intro Q hQ
        obtain ⟨σ, hQσ⟩ := isLineConnFeasible_iff.mp hQ
        have hle : lineCost obj P (Q ∘ σ) ≤ lineCost obj P Q :=
          lineCost_rearrangement obj hP (isOrderedLineConnFeasible_iff.mp hQσ).1
        exact le_trans (csInf_le hbdd' ⟨Q ∘ σ, hQσ, rfl⟩) hle
  · have hemp1 :
        { c : ℝ | ∃ Q : Fin n → ℝ, IsLineConnFeasible r Q ∧ c = lineCost obj P Q } = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro Q hQ _
      obtain ⟨σ, hQσ⟩ := isLineConnFeasible_iff.mp hQ
      exact hne ⟨Q ∘ σ, hQσ⟩
    have hemp2 :
        { c : ℝ | ∃ Q : Fin n → ℝ, IsOrderedLineConnFeasible r Q ∧ c = lineCost obj P Q } = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro Q hQ _
      exact hne ⟨Q, hQ⟩
    rw [optLineConn_eq_sInf, hemp1, hemp2]

/-- On the line with monotone `P`, `optLineSpread` coincides with the infimum over order-preserving
Points-Spreading solutions. -/
theorem optLineSpread_eq_ordered {n : ℕ} (obj : Objective) {P : Fin n → ℝ} (hP : Monotone P)
    (r : ℝ) :
    optLineSpread obj P r =
      sInf { c : ℝ | ∃ Q : Fin n → ℝ, IsOrderedLineSpreadFeasible r Q ∧ c = lineCost obj P Q } := by
  have hbdd' :
      BddBelow { c : ℝ | ∃ Q : Fin n → ℝ, IsOrderedLineSpreadFeasible r Q ∧
        c = lineCost obj P Q } :=
    ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact lineCost_nonneg obj P Q⟩
  by_cases hne : ∃ Q : Fin n → ℝ, IsOrderedLineSpreadFeasible r Q
  · apply le_antisymm
    · apply le_csInf
      · obtain ⟨Q, hQ⟩ := hne
        exact ⟨lineCost obj P Q, Q, hQ, rfl⟩
      · rintro _ ⟨Q, hQ, rfl⟩
        exact optLineSpread_le obj hQ.to_feasible
    · apply le_optLineSpread obj
      · obtain ⟨Q, hQ⟩ := hne
        exact ⟨Q, hQ.to_feasible⟩
      · intro Q hQ
        obtain ⟨σ, hQσ⟩ := isLineSpreadFeasible_iff.mp hQ
        have hle : lineCost obj P (Q ∘ σ) ≤ lineCost obj P Q :=
          lineCost_rearrangement obj hP (isOrderedLineSpreadFeasible_iff.mp hQσ).1
        exact le_trans (csInf_le hbdd' ⟨Q ∘ σ, hQσ, rfl⟩) hle
  · have hemp1 :
        { c : ℝ | ∃ Q : Fin n → ℝ, IsLineSpreadFeasible r Q ∧ c = lineCost obj P Q } = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro Q hQ _
      obtain ⟨σ, hQσ⟩ := isLineSpreadFeasible_iff.mp hQ
      exact hne ⟨Q ∘ σ, hQσ⟩
    have hemp2 :
        { c : ℝ | ∃ Q : Fin n → ℝ, IsOrderedLineSpreadFeasible r Q ∧
          c = lineCost obj P Q } = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro Q hQ _
      exact hne ⟨Q, hQ⟩
    rw [optLineSpread_eq_sInf, hemp1, hemp2]

/-- On the line with monotone `P`, uniform order-preserving Connectivity-Maintenance has the same
optimal value as individual-threshold Connectivity-Maintenance with constant threshold `r`. -/
theorem optLineConn_eq_optIndLineConn_const {n : ℕ} (obj : Objective) {P : Fin n → ℝ}
    (hP : Monotone P) (r : ℝ) :
    optLineConn obj P r = optIndLineConn obj P (fun _ ↦ r) := by
  rw [optLineConn_eq_ordered obj hP r, optIndLineConn_eq_sInf]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, isOrderedLineConnFeasible_iff, isIndLineConnFeasible_iff,
    consecThreshold_const]

/-- On the line with monotone `P`, uniform order-preserving Points-Spreading has the same
optimal value as individual-threshold Points-Spreading with constant threshold `r`. -/
theorem optLineSpread_eq_optIndLineSpread_const {n : ℕ} (obj : Objective) {P : Fin n → ℝ}
    (hP : Monotone P) (r : ℝ) :
    optLineSpread obj P r = optIndLineSpread obj P (fun _ ↦ r) := by
  rw [optLineSpread_eq_ordered obj hP r, optIndLineSpread_eq_sInf]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, isOrderedLineSpreadFeasible_iff, isIndLineSpreadFeasible_iff,
    consecThreshold_const]

/-! ### Continuity and Existence of Optimal Solutions via Compactness -/

/-- Continuity of `lineCostOne P` in `Q`. -/
theorem continuous_lineCostOne {n : ℕ} (P : Fin n → ℝ) : Continuous (lineCostOne P) := by
  have heq : lineCostOne P = fun Q ↦ ∑ i : Fin n, dist (P i) (Q i) := by
    ext Q
    exact lineCostOne_eq_sum_dist P Q
  rw [heq]
  exact continuous_finset_sum_real (α := Fin n → ℝ) Finset.univ
    (fun i Q ↦ dist (P i) (Q i)) fun i _ ↦ continuous_const.dist (continuous_apply i)

/-- Continuity of `lineCostInf P` in `Q`. -/
theorem continuous_lineCostInf {n : ℕ} (P : Fin n → ℝ) : Continuous (lineCostInf P) := by
  by_cases hn : 0 < n
  · have heq : lineCostInf P = fun Q ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ dist (P i) (Q i)) := by
      ext Q
      exact lineCostInf_eq_sup' hn P Q
    rw [heq]
    exact continuous_finset_sup'_real (α := Fin n → ℝ) Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i Q ↦ dist (P i) (Q i)) fun i _ ↦ continuous_const.dist (continuous_apply i)
  · have heq : lineCostInf P = fun _ ↦ (0 : ℝ) := by
      ext Q
      exact lineCostInf_of_not_pos hn P Q
    rw [heq]
    exact continuous_const

/-- Continuity of `lineCost obj P` in `Q`. -/
theorem continuous_lineCost {n : ℕ} (obj : Objective) (P : Fin n → ℝ) :
    Continuous (lineCost obj P) := by
  cases obj
  · have heq : lineCost .minSum P = lineCostOne P := funext fun Q ↦ lineCost_minSum P Q
    rw [heq]
    exact continuous_lineCostOne P
  · have heq : lineCost .minMax P = lineCostInf P := funext fun Q ↦ lineCost_minMax P Q
    rw [heq]
    exact continuous_lineCostInf P

/-- On any nonempty closed subset `S ⊆ (Fin n → ℝ)`, there exists a minimizer `Q ∈ S` of
`lineCost obj P` that simultaneously minimizes `lineCostOne P` among all `obj`-minimizers in `S`. -/
theorem exists_min_on_closed_line {n : ℕ} (obj : Objective) (P : Fin n → ℝ)
    {S : Set (Fin n → ℝ)} (hS_closed : IsClosed S) (hS_ne : S.Nonempty) :
    ∃ Q ∈ S, (∀ Q' ∈ S, lineCost obj P Q ≤ lineCost obj P Q') ∧
      (∀ Q' ∈ S, lineCost obj P Q' = lineCost obj P Q →
        lineCostOne P Q ≤ lineCostOne P Q') := by
  obtain ⟨Q₀, hQ₀⟩ := hS_ne
  set C := lineCost obj P Q₀
  let K : Set (Fin n → ℝ) := S ∩ { Q | lineCost obj P Q ≤ C }
  have hK_closed : IsClosed K :=
    hS_closed.inter (isClosed_le (continuous_lineCost obj P) continuous_const)
  have hK_sub : K ⊆ Metric.closedBall P C := by
    intro Q hQ
    rw [Metric.mem_closedBall, dist_pi_le_iff (lineCost_nonneg obj P Q₀)]
    intro i
    have hle : dist (Q i) (P i) ≤ lineCost obj P Q := by
      rw [dist_comm]
      cases obj
      · rw [lineCost_minSum, lineCostOne_eq_sum_dist]
        exact Finset.single_le_sum (f := fun j ↦ dist (P j) (Q j))
          (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i)
      · rw [lineCost_minMax]
        exact dist_le_lineCostInf P Q i
    exact le_trans hle hQ.2
  have hK_compact : IsCompact K := (isCompact_closedBall P C).of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨Q₀, hQ₀, show lineCost obj P Q₀ ≤ C from le_rfl⟩
  obtain ⟨Q₁, hQ₁K, hQ₁_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_lineCost obj P).continuousOn
  set m := lineCost obj P Q₁
  let Kopt : Set (Fin n → ℝ) := K ∩ { Q | lineCost obj P Q = m }
  have hKopt_closed : IsClosed Kopt :=
    hK_closed.inter (isClosed_eq (continuous_lineCost obj P) continuous_const)
  have hKopt_compact : IsCompact Kopt :=
    hK_compact.of_isClosed_subset hKopt_closed Set.inter_subset_left
  have hKopt_ne : Kopt.Nonempty := ⟨Q₁, hQ₁K, rfl⟩
  obtain ⟨Q, hQKopt, hQ_min1⟩ :=
    hKopt_compact.exists_isMinOn hKopt_ne (continuous_lineCostOne P).continuousOn
  have hQm : lineCost obj P Q = m := hQKopt.2
  have hQ_opt : ∀ Q' ∈ S, lineCost obj P Q ≤ lineCost obj P Q' := by
    intro Q' hQ'
    by_cases hle : lineCost obj P Q' ≤ C
    · have hmin' : lineCost obj P Q₁ ≤ lineCost obj P Q' := hQ₁_min ⟨hQ', hle⟩
      linarith
    · have hQ₁_le : lineCost obj P Q₁ ≤ C := hQ₁K.2
      linarith
  refine ⟨Q, hQKopt.1.1, hQ_opt, ?_⟩
  intro Q' hQ' heq
  have hQC : lineCost obj P Q ≤ C := hQKopt.1.2
  have hQ'K : Q' ∈ K := ⟨hQ', show lineCost obj P Q' ≤ C by linarith⟩
  have hQ'Kopt : Q' ∈ Kopt := ⟨hQ'K, show lineCost obj P Q' = m by linarith⟩
  exact hQ_min1 hQ'Kopt

/-- The set of individual-threshold order-preserving linear Connectivity-Maintenance feasible
solutions is closed. -/
theorem isClosed_isIndLineConnFeasible {n : ℕ} (r : Fin n → ℝ) :
    IsClosed { Q : Fin n → ℝ | IsIndLineConnFeasible r Q } := by
  have heq : { Q : Fin n → ℝ | IsIndLineConnFeasible r Q } =
      (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), { Q | Q i ≤ Q j }) ∩
      (⋂ i : Fin (n - 1), { Q | Q ⟨i.1 + 1, by omega⟩ - Q ⟨i.1, by omega⟩ ≤
        consecThreshold r i }) := by
    ext Q
    simp only [Set.mem_ofPred_eq, isIndLineConnFeasible_iff, Set.mem_inter_iff, Set.mem_iInter,
      Monotone, lineGap_eq]
  rw [heq]
  apply IsClosed.inter
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (continuous_apply i) (continuous_apply j)
  · refine isClosed_iInter fun i ↦ ?_
    exact isClosed_le (Continuous.sub (continuous_apply _) (continuous_apply _)) continuous_const

/-- The set of individual-threshold order-preserving linear Points-Spreading feasible
solutions is closed. -/
theorem isClosed_isIndLineSpreadFeasible {n : ℕ} (r : Fin n → ℝ) :
    IsClosed { Q : Fin n → ℝ | IsIndLineSpreadFeasible r Q } := by
  have heq : { Q : Fin n → ℝ | IsIndLineSpreadFeasible r Q } =
      (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), { Q | Q i ≤ Q j }) ∩
      (⋂ i : Fin (n - 1), { Q | consecThreshold r i ≤
        Q ⟨i.1 + 1, by omega⟩ - Q ⟨i.1, by omega⟩ }) := by
    ext Q
    simp only [Set.mem_ofPred_eq, isIndLineSpreadFeasible_iff, Set.mem_inter_iff, Set.mem_iInter,
      Monotone, lineGap_eq]
  rw [heq]
  apply IsClosed.inter
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (continuous_apply i) (continuous_apply j)
  · refine isClosed_iInter fun i ↦ ?_
    exact isClosed_le continuous_const (Continuous.sub (continuous_apply _) (continuous_apply _))

/-- Individual-threshold linear Connectivity-Maintenance is feasible whenever `r_i > 0`. -/
theorem exists_indLineConnFeasible {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ Q : Fin n → ℝ, IsIndLineConnFeasible r Q := by
  refine ⟨fun _ ↦ 0, isIndLineConnFeasible_iff.mpr ⟨fun _ _ _ ↦ le_rfl, fun i ↦ ?_⟩⟩
  rw [lineGap_eq, sub_self]
  exact (consecThreshold_pos hr i).le

/-- Individual-threshold linear Points-Spreading is feasible whenever `r_i > 0`. -/
theorem exists_indLineSpreadFeasible {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ Q : Fin n → ℝ, IsIndLineSpreadFeasible r Q := by
  let Q : Fin n → ℝ := fun i ↦ ∑ j : Fin (n - 1), if j.1 < i.1 then consecThreshold r j else 0
  refine ⟨Q, isIndLineSpreadFeasible_iff.mpr ⟨?_, ?_⟩⟩
  · intro a b hab
    apply Finset.sum_le_sum
    intro j _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hab) h2
    · exact (consecThreshold_pos hr j).le
    · exact le_rfl
  · intro i
    rw [lineGap_eq]
    have hdiff : Q ⟨i.1 + 1, by omega⟩ - Q ⟨i.1, by omega⟩ = consecThreshold r i := by
      simp only [Q, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
        by_cases hlt : j.1 < i.1
        · have hlt2 : j.1 < i.1 + 1 := by omega
          simp [hlt, hlt2]
        · have hlt2 : ¬ j.1 < i.1 + 1 := by omega
          simp [hlt, hlt2]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hdiff]

/-- Existence of an optimal solution (with minimum `cost₁` among optimal solutions) for
individual-threshold order-preserving linear Connectivity-Maintenance. -/
theorem exists_optimal_indLineConn {n : ℕ} (obj : Objective) (P : Fin n → ℝ)
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ Q : Fin n → ℝ, IsIndLineConnFeasible r Q ∧
      lineCost obj P Q = optIndLineConn obj P r ∧
      (∀ Q' : Fin n → ℝ, IsIndLineConnFeasible r Q' →
        lineCost obj P Q' = lineCost obj P Q → lineCostOne P Q ≤ lineCostOne P Q') := by
  obtain ⟨Q, hQ, hmin, hmin1⟩ := exists_min_on_closed_line obj P
    (isClosed_isIndLineConnFeasible r) (exists_indLineConnFeasible hr)
  refine ⟨Q, hQ, ?_, hmin1⟩
  exact le_antisymm (le_optIndLineConn obj ⟨Q, hQ⟩ hmin) (optIndLineConn_le obj hQ)

/-- Existence of an optimal solution (with minimum `cost₁` among optimal solutions) for
individual-threshold order-preserving linear Points-Spreading. -/
theorem exists_optimal_indLineSpread {n : ℕ} (obj : Objective) (P : Fin n → ℝ)
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ Q : Fin n → ℝ, IsIndLineSpreadFeasible r Q ∧
      lineCost obj P Q = optIndLineSpread obj P r ∧
      (∀ Q' : Fin n → ℝ, IsIndLineSpreadFeasible r Q' →
        lineCost obj P Q' = lineCost obj P Q → lineCostOne P Q ≤ lineCostOne P Q') := by
  obtain ⟨Q, hQ, hmin, hmin1⟩ := exists_min_on_closed_line obj P
    (isClosed_isIndLineSpreadFeasible r) (exists_indLineSpreadFeasible hr)
  refine ⟨Q, hQ, ?_, hmin1⟩
  exact le_antisymm (le_optIndLineSpread obj ⟨Q, hQ⟩ hmin) (optIndLineSpread_le obj hQ)

/-! ### Cyclic Domain Lemmas on `AddCircle L` -/

/-- The quotient norm on `AddCircle L` is bounded above by the absolute value of any lift. -/
theorem addCircle_norm_coe_le_abs (L x : ℝ) : ‖(x : AddCircle L)‖ ≤ |x| := by
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L) (m := x))

/-- The cyclic distance between wrapped lifts is bounded above by their real difference. -/
theorem addCircle_dist_coe_le_abs (L x y : ℝ) :
    dist (x : AddCircle L) (y : AddCircle L) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact addCircle_norm_coe_le_abs L (x - y)

/-- The cyclic gaps of any `n`-tuple `X : Fin n → ℝ` (`0 < n`) sum to `L`. -/
theorem sum_cyclicGap {n : ℕ} (hn : 0 < n) (L : ℝ) (X : Fin n → ℝ) :
    ∑ i : Fin n, cyclicGap L X i = L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have htel : ∀ k : ℕ, (hk : k ≤ m) →
      ∑ i : Fin k, (X ⟨i.1 + 1, by omega⟩ - X ⟨i.1, by omega⟩) =
        X ⟨k, by omega⟩ - X ⟨0, hn⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin k,
          X ⟨(i.castSucc : Fin (k + 1)).1 + 1, by omega⟩ -
            X ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩ =
          X ⟨i.1 + 1, by omega⟩ - X ⟨i.1, by omega⟩ := fun _ ↦ rfl
      simp_rw [hcast]
      rw [ih (by omega)]
      simp only [Fin.val_last]
      ring
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin m,
      cyclicGap L X i.castSucc = X ⟨i.1 + 1, by omega⟩ - X ⟨i.1, by omega⟩ := by
    intro i
    exact cyclicGap_lt L X i.castSucc (by dsimp only [Fin.val_castSucc]; omega)
  simp_rw [hcast]
  have hlast : cyclicGap L X (Fin.last m) = X ⟨0, hn⟩ + L - X (Fin.last m) :=
    cyclicGap_last L X (Fin.last m) (by simp)
  rw [hlast, htel m le_rfl]
  have hlast_eq : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
  rw [hlast_eq]
  ring

/-- Every cyclic gap of a sorted lift within one revolution is nonnegative. -/
theorem cyclicGap_nonneg_of_lift {n : ℕ} {L : ℝ} {Q : Fin n → AddCircle L} {X : Fin n → ℝ}
    (hX : IsCyclicLift L Q X) (i : Fin n) : 0 ≤ cyclicGap L X i := by
  obtain ⟨hmono, hwrap, _⟩ := isCyclicLift_iff.mp hX
  by_cases hlt : i.1 + 1 < n
  · rw [cyclicGap_lt L X i hlt]
    have hle : i ≤ ⟨i.1 + 1, hlt⟩ := by simp [Fin.le_def]
    linarith [hmono hle]
  · rw [cyclicGap_last L X i hlt]
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
    have hi : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      apply Fin.ext
      dsimp only
      have hi_lt : i.1 < n := i.2
      omega
    rw [hi]
    linarith [hwrap hn]

/-- Shifting a sorted lift by a real constant preserves all cyclic gaps. -/
theorem cyclicGap_add_const {n : ℕ} (L c : ℝ) (X : Fin n → ℝ) (i : Fin n) :
    cyclicGap L (fun j ↦ X j + c) i = cyclicGap L X i := by
  by_cases hlt : i.1 + 1 < n
  · rw [cyclicGap_lt _ _ _ hlt, cyclicGap_lt _ _ _ hlt]
    ring
  · rw [cyclicGap_last _ _ _ hlt, cyclicGap_last _ _ _ hlt]
    ring

/-- Any cyclic lift can be shifted by an integer multiple of `L` so that `X 0 ∈ [0, L)`. -/
theorem exists_normalized_cyclicLift {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    {Q : Fin n → AddCircle L} {X : Fin n → ℝ} (hX : IsCyclicLift L Q X) :
    ∃ Y : Fin n → ℝ, IsCyclicLift L Q Y ∧ Y ⟨0, hn⟩ ∈ Set.Ico 0 L ∧
      (∀ i, cyclicGap L Y i = cyclicGap L X i) := by
  obtain ⟨hmono, hwrap, σ, hσ⟩ := isCyclicLift_iff.mp hX
  set k : ℤ := toIcoDiv hL 0 (X ⟨0, hn⟩)
  let Y : Fin n → ℝ := fun i ↦ X i - (k : ℝ) * L
  refine ⟨Y, isCyclicLift_iff.mpr ⟨?_, ?_, σ, ?_⟩, ?_, ?_⟩
  · intro a b hab
    dsimp only [Y]
    linarith [hmono hab]
  · intro h
    dsimp only [Y]
    linarith [hwrap h]
  · intro i
    dsimp only [Y]
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
    exact hσ i
  · have hmod : toIcoMod hL 0 (X ⟨0, hn⟩) = Y ⟨0, hn⟩ := by
      dsimp only [Y, k]
      linarith [toIcoMod_add_toIcoDiv_mul hL 0 (X ⟨0, hn⟩)]
    rw [← hmod]
    simpa only [zero_add] using toIcoMod_mem_Ico hL 0 (X ⟨0, hn⟩)
  · intro i
    have hYeq : Y = fun j ↦ X j + (-(k : ℝ) * L) := by
      ext j
      dsimp only [Y]
      ring
    rw [hYeq]
    exact cyclicGap_add_const L (-(k : ℝ) * L) X i

/-- Cyclic Connectivity-Maintenance is feasible on `AddCircle L` (`0 < L`, `0 < n`) if and only if
`L ≤ n * r`. -/
theorem cyclicConn_feasible_iff_length_le {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L) :
    (∃ Q : Fin n → AddCircle L, IsCyclicConnFeasible L r Q) ↔ L ≤ n * r := by
  constructor
  · rintro ⟨Q, hQ⟩
    obtain ⟨X, _, hgap⟩ := isCyclicConnFeasible_iff.mp hQ
    calc L = ∑ i : Fin n, cyclicGap L X i := (sum_cyclicGap hn L X).symm
      _ ≤ ∑ _i : Fin n, r := Finset.sum_le_sum fun i _ ↦ hgap i
      _ = n * r := by simp
  · intro hlen
    let X : Fin n → ℝ := fun i ↦ (i.1 : ℝ) * (L / n)
    let Q : Fin n → AddCircle L := fun i ↦ (X i : AddCircle L)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstep : L / n ≤ r := (div_le_iff₀ hn_pos).mpr (by linarith)
    refine ⟨Q, isCyclicConnFeasible_iff.mpr
      ⟨X, isCyclicLift_iff.mpr ⟨?_, ?_, Equiv.refl _, ?_⟩, ?_⟩⟩
    · intro a b hab
      dsimp only [X]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (div_nonneg hL.le hn_pos.le)
    · intro _
      dsimp only [X]
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      calc ((n - 1 : ℕ) : ℝ) * (L / n) ≤ (n : ℝ) * (L / n) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg hL.le hn_pos.le)
        _ = L := mul_div_cancel₀ L hn_pos.ne'
        _ = (0 : ℕ) * (L / n) + L := by simp
    · intro i
      rfl
    · intro i
      by_cases hlt : i.1 + 1 < n
      · rw [cyclicGap_lt L X i hlt]
        dsimp only [X]
        push_cast
        linarith
      · rw [cyclicGap_last L X i hlt]
        dsimp only [X]
        have hi : i.1 = n - 1 := by omega
        rw [hi]
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn]
          simp
        rw [hsub]
        have hmul : (n : ℝ) * (L / n) = L := mul_div_cancel₀ L hn_pos.ne'
        have heq : (0 : ℕ) * (L / n) + L - ((n : ℝ) - 1) * (L / n) = L / n := by
          simp only [Nat.cast_zero, zero_mul, zero_add]
          linarith
        rw [heq]
        exact hstep

/-- Cyclic Points-Spreading is feasible on `AddCircle L` (`0 < L`, `0 < n`) if and only if
`n * r ≤ L`. -/
theorem cyclicSpread_feasible_iff_length_ge {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L) :
    (∃ Q : Fin n → AddCircle L, IsCyclicSpreadFeasible L r Q) ↔ n * r ≤ L := by
  constructor
  · rintro ⟨Q, hQ⟩
    obtain ⟨X, _, hgap⟩ := isCyclicSpreadFeasible_iff.mp hQ
    calc (n : ℝ) * r = ∑ _i : Fin n, r := by simp
      _ ≤ ∑ i : Fin n, cyclicGap L X i := Finset.sum_le_sum fun i _ ↦ hgap i
      _ = L := sum_cyclicGap hn L X
  · intro hlen
    let X : Fin n → ℝ := fun i ↦ (i.1 : ℝ) * (L / n)
    let Q : Fin n → AddCircle L := fun i ↦ (X i : AddCircle L)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstep : r ≤ L / n := (le_div_iff₀ hn_pos).mpr (by linarith)
    refine ⟨Q, isCyclicSpreadFeasible_iff.mpr
      ⟨X, isCyclicLift_iff.mpr ⟨?_, ?_, Equiv.refl _, ?_⟩, ?_⟩⟩
    · intro a b hab
      dsimp only [X]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (div_nonneg hL.le hn_pos.le)
    · intro _
      dsimp only [X]
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      calc ((n - 1 : ℕ) : ℝ) * (L / n) ≤ (n : ℝ) * (L / n) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg hL.le hn_pos.le)
        _ = L := mul_div_cancel₀ L hn_pos.ne'
        _ = (0 : ℕ) * (L / n) + L := by simp
    · intro i
      rfl
    · intro i
      by_cases hlt : i.1 + 1 < n
      · rw [cyclicGap_lt L X i hlt]
        dsimp only [X]
        push_cast
        linarith
      · rw [cyclicGap_last L X i hlt]
        dsimp only [X]
        have hi : i.1 = n - 1 := by omega
        rw [hi]
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn]
          simp
        rw [hsub]
        have hmul : (n : ℝ) * (L / n) = L := mul_div_cancel₀ L hn_pos.ne'
        have heq : (0 : ℕ) * (L / n) + L - ((n : ℝ) - 1) * (L / n) = L / n := by
          simp only [Nat.cast_zero, zero_mul, zero_add]
          linarith
        rw [heq]
        exact hstep

/-- Continuity of `cyclicCostOne L P` in `Q`. -/
theorem continuous_cyclicCostOne {n : ℕ} (L : ℝ) (P : Fin n → AddCircle L) :
    Continuous (cyclicCostOne L P) := by
  have heq : cyclicCostOne L P = fun Q ↦ ∑ i : Fin n, dist (P i) (Q i) := by
    ext Q
    exact cyclicCostOne_eq_sum_dist L P Q
  rw [heq]
  exact continuous_finset_sum_real (α := Fin n → AddCircle L) Finset.univ
    (fun i Q ↦ dist (P i) (Q i)) fun i _ ↦ continuous_const.dist (continuous_apply i)

/-- Continuity of `cyclicCostInf L P` in `Q`. -/
theorem continuous_cyclicCostInf {n : ℕ} (L : ℝ) (P : Fin n → AddCircle L) :
    Continuous (cyclicCostInf L P) := by
  by_cases hn : 0 < n
  · have heq : cyclicCostInf L P = fun Q ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ dist (P i) (Q i)) := by
      ext Q
      exact cyclicCostInf_eq_sup' hn L P Q
    rw [heq]
    exact continuous_finset_sup'_real (α := Fin n → AddCircle L) Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i Q ↦ dist (P i) (Q i)) fun i _ ↦ continuous_const.dist (continuous_apply i)
  · have heq : cyclicCostInf L P = fun _ ↦ (0 : ℝ) := by
      ext Q
      exact cyclicCostInf_of_not_pos hn L P Q
    rw [heq]
    exact continuous_const

/-- Continuity of `cyclicCost L obj P` in `Q`. -/
theorem continuous_cyclicCost {n : ℕ} (L : ℝ) (obj : Objective) (P : Fin n → AddCircle L) :
    Continuous (cyclicCost L obj P) := by
  cases obj
  · have heq : cyclicCost L .minSum P = cyclicCostOne L P :=
      funext fun Q ↦ cyclicCost_minSum L P Q
    rw [heq]
    exact continuous_cyclicCostOne L P
  · have heq : cyclicCost L .minMax P = cyclicCostInf L P :=
      funext fun Q ↦ cyclicCost_minMax L P Q
    rw [heq]
    exact continuous_cyclicCostInf L P

/-- On any nonempty closed subset `S ⊆ (Fin n → AddCircle L)` (`0 < L`), there exists a
minimizer `Q ∈ S` of `cyclicCost L obj P` that simultaneously minimizes `cyclicCostOne L P`
among all `obj`-minimizers in `S`. -/
theorem exists_min_on_closed_cyclic {n : ℕ} {L : ℝ} (hL : 0 < L) (obj : Objective)
    (P : Fin n → AddCircle L) {S : Set (Fin n → AddCircle L)} (hS_closed : IsClosed S)
    (hS_ne : S.Nonempty) :
    ∃ Q ∈ S, (∀ Q' ∈ S, cyclicCost L obj P Q ≤ cyclicCost L obj P Q') ∧
      (∀ Q' ∈ S, cyclicCost L obj P Q' = cyclicCost L obj P Q →
        cyclicCostOne L P Q ≤ cyclicCostOne L P Q') := by
  have : Fact (0 < L) := ⟨hL⟩
  have hS_compact : IsCompact S := hS_closed.isCompact
  obtain ⟨Q₁, hQ₁S, hQ₁_min⟩ :=
    hS_compact.exists_isMinOn hS_ne (continuous_cyclicCost L obj P).continuousOn
  set m := cyclicCost L obj P Q₁
  let Sopt : Set (Fin n → AddCircle L) := S ∩ { Q | cyclicCost L obj P Q = m }
  have hSopt_closed : IsClosed Sopt :=
    hS_closed.inter (isClosed_eq (continuous_cyclicCost L obj P) continuous_const)
  have hSopt_compact : IsCompact Sopt := hSopt_closed.isCompact
  have hSopt_ne : Sopt.Nonempty := ⟨Q₁, hQ₁S, rfl⟩
  obtain ⟨Q, hQSopt, hQ_min1⟩ :=
    hSopt_compact.exists_isMinOn hSopt_ne (continuous_cyclicCostOne L P).continuousOn
  have hQm : cyclicCost L obj P Q = m := hQSopt.2
  refine ⟨Q, hQSopt.1, ?_, ?_⟩
  · intro Q' hQ'
    have hmin' : cyclicCost L obj P Q₁ ≤ cyclicCost L obj P Q' := hQ₁_min hQ'
    linarith
  · intro Q' hQ' heq
    exact hQ_min1 ⟨hQ', show cyclicCost L obj P Q' = m by linarith⟩

private theorem isClosed_cyclicFeasible_of_gapPred {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    (Pgap : (Fin n → ℝ) → Prop) (hPgap_closed : IsClosed { X | Pgap X })
    (hPgap_shift : ∀ X c, Pgap (fun i ↦ X i + c) ↔ Pgap X) :
    IsClosed { Q : Fin n → AddCircle L | ∃ X : Fin n → ℝ, IsCyclicLift L Q X ∧ Pgap X } := by
  have : Fact (0 < L) := ⟨hL⟩
  let K : Set (Fin n → ℝ) :=
    { X | 0 ≤ X ⟨0, hn⟩ ∧ X ⟨0, hn⟩ ≤ L ∧ Monotone X ∧
      X ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ X ⟨0, hn⟩ + L ∧ Pgap X }
  have hK_closed : IsClosed K := by
    have heq : K =
        { X | 0 ≤ X ⟨0, hn⟩ } ∩ { X | X ⟨0, hn⟩ ≤ L } ∩
        (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), { X | X i ≤ X j }) ∩
        { X | X ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ X ⟨0, hn⟩ + L } ∩
        { X | Pgap X } := by
      ext X
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Monotone]
      tauto
    rw [heq]
    refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter hPgap_closed
    · exact isClosed_le continuous_const (continuous_apply _)
    · exact isClosed_le (continuous_apply _) continuous_const
    · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i) (continuous_apply j)
    · exact isClosed_le (continuous_apply _) ((continuous_apply _).add continuous_const)
  have hK_compact : IsCompact K := by
    refine (isCompact_closedBall (0 : Fin n → ℝ) (2 * L)).of_isClosed_subset hK_closed ?_
    intro X hX
    rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)]
    intro i
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    have h0le : X ⟨0, hn⟩ ≤ X i :=
      hX.2.2.1 (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.1)
    have hile : X i ≤ X ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      hX.2.2.1 (show i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from by
        simp only [Fin.le_def]; omega)
    rw [abs_le]
    constructor <;> linarith [hX.1, hX.2.1, hX.2.2.2.1]
  let wrap (σ : Equiv.Perm (Fin n)) (X : Fin n → ℝ) : Fin n → AddCircle L :=
    fun i ↦ (X (σ.symm i) : AddCircle L)
  have hwrap_cont : ∀ σ : Equiv.Perm (Fin n), Continuous (wrap σ) := by
    intro σ
    exact continuous_pi fun i ↦ (AddCircle.continuous_mk' L).comp (continuous_apply (σ.symm i))
  have hunion : { Q : Fin n → AddCircle L | ∃ X : Fin n → ℝ, IsCyclicLift L Q X ∧ Pgap X } =
      ⋃ σ : Equiv.Perm (Fin n), wrap σ '' K := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨X, hX, hP⟩
      obtain ⟨Y, hY, hY0, hYgap⟩ := exists_normalized_cyclicLift hn hL hX
      obtain ⟨hYmono, hYwrap, σ, hYσ⟩ := isCyclicLift_iff.mp hY
      refine ⟨σ, Y, ⟨hY0.1, hY0.2.le, hYmono, hYwrap hn, ?_⟩, ?_⟩
      · have hconst : ∃ c : ℝ, ∀ i, Y i = X i + c := by
          refine ⟨Y ⟨0, hn⟩ - X ⟨0, hn⟩, ?_⟩
          intro i
          suffices ∀ m (hm : m < n), Y ⟨m, hm⟩ - X ⟨m, hm⟩ = Y ⟨0, hn⟩ - X ⟨0, hn⟩ from by
            linarith [this i.1 i.2]
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            have hm' : m < n := by omega
            have hstep := hYgap ⟨m, hm'⟩
            rw [cyclicGap_lt L Y ⟨m, hm'⟩ hm, cyclicGap_lt L X ⟨m, hm'⟩ hm] at hstep
            linarith [ihm hm']
        obtain ⟨c, hc⟩ := hconst
        have hYeq : Y = fun i ↦ X i + c := funext hc
        rw [hYeq, hPgap_shift]
        exact hP
      · ext i
        dsimp only [wrap]
        rw [hYσ (σ.symm i), Equiv.apply_symm_apply]
    · rintro ⟨σ, X, hXK, rfl⟩
      refine ⟨X, isCyclicLift_iff.mpr ⟨hXK.2.2.1, fun _ ↦ hXK.2.2.2.1, σ, ?_⟩, hXK.2.2.2.2⟩
      intro i
      simp only [wrap, Equiv.symm_apply_apply]
  rw [hunion]
  exact isClosed_iUnion_of_finite fun σ ↦ (hK_compact.image (hwrap_cont σ)).isClosed

/-- The set of cyclic Connectivity-Maintenance feasible configurations is closed. -/
theorem isClosed_isCyclicConnFeasible {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L) (r : ℝ) :
    IsClosed { Q : Fin n → AddCircle L | IsCyclicConnFeasible L r Q } := by
  have hclosed : IsClosed { X : Fin n → ℝ | ∀ i : Fin n, cyclicGap L X i ≤ r } := by
    have heq : { X : Fin n → ℝ | ∀ i : Fin n, cyclicGap L X i ≤ r } =
        ⋂ i : Fin n, { X | cyclicGap L X i ≤ r } := by
      ext X; simp
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    by_cases hlt : i.1 + 1 < n
    · simp_rw [cyclicGap_lt L _ i hlt]
      exact isClosed_le (Continuous.sub (continuous_apply _) (continuous_apply _)) continuous_const
    · simp_rw [cyclicGap_last L _ i hlt]
      exact isClosed_le
        (Continuous.sub (Continuous.add (continuous_apply _) continuous_const) (continuous_apply _))
        continuous_const
  simpa only [isCyclicConnFeasible_iff] using
    isClosed_cyclicFeasible_of_gapPred hn hL (fun X ↦ ∀ i, cyclicGap L X i ≤ r) hclosed
      (fun X c ↦ by simp only [cyclicGap_add_const])

/-- The set of cyclic Points-Spreading feasible configurations is closed. -/
theorem isClosed_isCyclicSpreadFeasible {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L) (r : ℝ) :
    IsClosed { Q : Fin n → AddCircle L | IsCyclicSpreadFeasible L r Q } := by
  have hclosed : IsClosed { X : Fin n → ℝ | ∀ i : Fin n, r ≤ cyclicGap L X i } := by
    have heq : { X : Fin n → ℝ | ∀ i : Fin n, r ≤ cyclicGap L X i } =
        ⋂ i : Fin n, { X | r ≤ cyclicGap L X i } := by
      ext X; simp
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    by_cases hlt : i.1 + 1 < n
    · simp_rw [cyclicGap_lt L _ i hlt]
      exact isClosed_le continuous_const (Continuous.sub (continuous_apply _) (continuous_apply _))
    · simp_rw [cyclicGap_last L _ i hlt]
      exact isClosed_le continuous_const
        (Continuous.sub (Continuous.add (continuous_apply _) continuous_const) (continuous_apply _))
  simpa only [isCyclicSpreadFeasible_iff] using
    isClosed_cyclicFeasible_of_gapPred hn hL (fun X ↦ ∀ i, r ≤ cyclicGap L X i) hclosed
      (fun X c ↦ by simp only [cyclicGap_add_const])

/-- Existence of an optimal solution (with minimum `cost₁` among optimal solutions) for cyclic
Connectivity-Maintenance when `L ≤ n * r`. -/
theorem exists_optimal_cyclicConn {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L)
    (hlen : L ≤ n * r) (obj : Objective) (P : Fin n → AddCircle L) :
    ∃ Q : Fin n → AddCircle L, IsCyclicConnFeasible L r Q ∧
      cyclicCost L obj P Q = optCyclicConn L obj P r ∧
      (∀ Q' : Fin n → AddCircle L, IsCyclicConnFeasible L r Q' →
        cyclicCost L obj P Q' = cyclicCost L obj P Q →
        cyclicCostOne L P Q ≤ cyclicCostOne L P Q') := by
  have hne : { Q : Fin n → AddCircle L | IsCyclicConnFeasible L r Q }.Nonempty :=
    (cyclicConn_feasible_iff_length_le hn hL).mpr hlen
  obtain ⟨Q, hQ, hmin, hmin1⟩ := exists_min_on_closed_cyclic hL obj P
    (isClosed_isCyclicConnFeasible hn hL r) hne
  refine ⟨Q, hQ, ?_, hmin1⟩
  exact le_antisymm (le_optCyclicConn L obj ⟨Q, hQ⟩ hmin) (optCyclicConn_le L obj hQ)

/-- Existence of an optimal solution (with minimum `cost₁` among optimal solutions) for cyclic
Points-Spreading when `n * r ≤ L`. -/
theorem exists_optimal_cyclicSpread {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L)
    (hlen : n * r ≤ L) (obj : Objective) (P : Fin n → AddCircle L) :
    ∃ Q : Fin n → AddCircle L, IsCyclicSpreadFeasible L r Q ∧
      cyclicCost L obj P Q = optCyclicSpread L obj P r ∧
      (∀ Q' : Fin n → AddCircle L, IsCyclicSpreadFeasible L r Q' →
        cyclicCost L obj P Q' = cyclicCost L obj P Q →
        cyclicCostOne L P Q ≤ cyclicCostOne L P Q') := by
  have hne : { Q : Fin n → AddCircle L | IsCyclicSpreadFeasible L r Q }.Nonempty :=
    (cyclicSpread_feasible_iff_length_ge hn hL).mpr hlen
  obtain ⟨Q, hQ, hmin, hmin1⟩ := exists_min_on_closed_cyclic hL obj P
    (isClosed_isCyclicSpreadFeasible hn hL r) hne
  refine ⟨Q, hQ, ?_, hmin1⟩
  exact le_antisymm (le_optCyclicSpread L obj ⟨Q, hQ⟩ hmin) (optCyclicSpread_le L obj hQ)

/-- Cyclic Connectivity-Maintenance feasibility is invariant under index permutations. -/
theorem isCyclicConnFeasible_perm {n : ℕ} {L r : ℝ} {Q : Fin n → AddCircle L}
    (σ : Equiv.Perm (Fin n)) (hQ : IsCyclicConnFeasible L r Q) :
    IsCyclicConnFeasible L r (Q ∘ σ) := by
  obtain ⟨X, hX, hgap⟩ := isCyclicConnFeasible_iff.mp hQ
  obtain ⟨hmono, hwrap, τ, hτ⟩ := isCyclicLift_iff.mp hX
  refine isCyclicConnFeasible_iff.mpr
    ⟨X, isCyclicLift_iff.mpr ⟨hmono, hwrap, τ.trans σ.symm, ?_⟩, hgap⟩
  intro i
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact hτ i

/-- Cyclic Points-Spreading feasibility is invariant under index permutations. -/
theorem isCyclicSpreadFeasible_perm {n : ℕ} {L r : ℝ} {Q : Fin n → AddCircle L}
    (σ : Equiv.Perm (Fin n)) (hQ : IsCyclicSpreadFeasible L r Q) :
    IsCyclicSpreadFeasible L r (Q ∘ σ) := by
  obtain ⟨X, hX, hgap⟩ := isCyclicSpreadFeasible_iff.mp hQ
  obtain ⟨hmono, hwrap, τ, hτ⟩ := isCyclicLift_iff.mp hX
  refine isCyclicSpreadFeasible_iff.mpr
    ⟨X, isCyclicLift_iff.mpr ⟨hmono, hwrap, τ.trans σ.symm, ?_⟩, hgap⟩
  intro i
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact hτ i

/-- Discrete intermediate-value lemma on `AddCircle L`: if `Y : Fin n → ℝ` (not necessarily
monotone) satisfies `cyclicGap L Y i ≤ r` for every `i : Fin n` (where `0 < n`, `0 < L`),
then its wrapped projection `i ↦ (Y i : AddCircle L)` is feasible for cyclic
Connectivity-Maintenance with threshold `r`. -/
theorem isCyclicConnFeasible_of_step_le {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L)
    {Y : Fin n → ℝ} (hstep : ∀ i : Fin n, cyclicGap L Y i ≤ r) :
    IsCyclicConnFeasible L r (fun i ↦ (Y i : AddCircle L)) := by
  classical
  let base : ℝ := Y ⟨0, hn⟩
  let U : Fin n → ℝ := fun i ↦ toIcoMod hL base (Y i)
  let σ : Equiv.Perm (Fin n) := Tuple.sort U
  let X : Fin n → ℝ := U ∘ σ
  have hU_mem : ∀ i, U i ∈ Set.Ico base (base + L) := fun i ↦ toIcoMod_mem_Ico hL base (Y i)
  have hU_coe : ∀ i, (U i : AddCircle L) = (Y i : AddCircle L) := fun i ↦
    coe_toIcoMod_addCircle hL base (Y i)
  have hX_lift : IsCyclicLift L (fun i ↦ (Y i : AddCircle L)) X := by
    refine isCyclicLift_iff.mpr ⟨Tuple.monotone_sort U, ?_, σ, ?_⟩
    · intro h
      have h1 := (hU_mem (σ ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩)).2
      have h2 := (hU_mem (σ ⟨0, h⟩)).1
      dsimp only [X, Function.comp_apply]
      linarith
    · intro i
      exact hU_coe (σ i)
  refine isCyclicConnFeasible_iff.mpr ⟨X, hX_lift, ?_⟩
  intro j
  by_contra hgt
  push Not at hgt
  let a : ℝ := X j
  let b : ℝ := a + cyclicGap L X j
  have ha_mem : a ∈ Set.Ico base (base + L) := hU_mem (σ j)
  have hb_sub : b - a = cyclicGap L X j := by dsimp only [b]; ring
  have hno_mem : ∀ (y : ℝ) (k : Fin n), (y : AddCircle L) = (Y k : AddCircle L) →
      ¬ (a < y ∧ y < b) := by
    intro y k hyk ⟨hay, hyb⟩
    have hgap_le_L : cyclicGap L X j ≤ L := by
      have hsum := sum_cyclicGap hn L X
      have hle : cyclicGap L X j ≤ ∑ i : Fin n, cyclicGap L X i :=
        Finset.single_le_sum (fun i _ ↦ cyclicGap_nonneg_of_lift hX_lift i) (Finset.mem_univ j)
      linarith
    have hy_mod : toIcoMod hL base y = U k := by
      have h0 : ((toIcoMod hL base y : ℝ) : AddCircle L) = ((U k : ℝ) : AddCircle L) := by
        rw [coe_toIcoMod_addCircle hL base y, hU_coe k, hyk]
      have : Fact (0 < L) := ⟨hL⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := base)
        (toIcoMod_mem_Ico hL base y) (hU_mem k)).mp h0
    let m : Fin n := σ⁻¹ k
    have hXm : X m = U k := by simp [X, m]
    by_cases hy_lt : y < base + L
    · have hy_mem : y ∈ Set.Ico base (base + L) := ⟨le_trans ha_mem.1 hay.le, hy_lt⟩
      have hy_eq : y = X m := by
        rw [hXm, ← hy_mod, (toIcoMod_eq_self hL).mpr hy_mem]
      rw [hy_eq] at hay hyb
      by_cases hjlt : j.1 + 1 < n
      · rw [cyclicGap_lt L X j hjlt] at hb_sub
        have hbm : b = X ⟨j.1 + 1, hjlt⟩ := by dsimp only [b, a]; linarith
        rw [hbm] at hyb
        have hjm : j < m := by
          by_contra hle
          have := Tuple.monotone_sort U (not_lt.mp hle)
          exact not_lt.mpr this hay
        have hmle : (⟨j.1 + 1, hjlt⟩ : Fin n) ≤ m := by
          simp only [Fin.le_def]
          have : j.1 < m.1 := hjm
          omega
        exact not_lt.mpr (Tuple.monotone_sort U hmle) hyb
      · rw [cyclicGap_last L X j hjlt] at hb_sub
        have hjm : j < m := by
          by_contra hle
          have := Tuple.monotone_sort U (not_lt.mp hle)
          exact not_lt.mpr this hay
        have : j.1 < m.1 := hjm
        omega
    · push Not at hy_lt
      have hy_sub_mem : y - L ∈ Set.Ico base (base + L) := by
        constructor
        · linarith
        · have : b ≤ a + L := by linarith
          linarith [ha_mem.2]
      have hy_eq : y - L = X m := by
        rw [hXm, ← hy_mod]
        have hper : toIcoMod hL base (y - L) = toIcoMod hL base y := by
          simpa only [sub_add_cancel] using (toIcoMod_add_right hL base (y - L)).symm
        rw [← hper, (toIcoMod_eq_self hL).mpr hy_sub_mem]
      by_cases hjlt : j.1 + 1 < n
      · rw [cyclicGap_lt L X j hjlt] at hb_sub
        have hbm : b = X ⟨j.1 + 1, hjlt⟩ := by dsimp only [b, a]; linarith
        have hble : b < base + L := hbm ▸ (hU_mem (σ ⟨j.1 + 1, hjlt⟩)).2
        linarith
      · rw [cyclicGap_last L X j hjlt] at hb_sub
        have hbm : b = X ⟨0, hn⟩ + L := by dsimp only [b, a]; linarith
        have hlt0 : X m < X ⟨0, hn⟩ := by linarith
        have h0le : (⟨0, hn⟩ : Fin n) ≤ m := Nat.zero_le m.1
        exact not_lt.mpr (Tuple.monotone_sort U h0le) hlt0
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ Y k ≤ a)
  have hS_ne : S.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_mem.1⟩⟩
  let m : Fin n := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hYm_le : Y m ≤ a := (Finset.mem_filter.mp hm_mem).2
  by_cases hmlt : m.1 + 1 < n
  · let m' : Fin n := ⟨m.1 + 1, hmlt⟩
    have hm'_not : m' ∉ S := by
      intro hmem
      have hle : m' ≤ m := Finset.le_max' S m' hmem
      have : m.1 + 1 ≤ m.1 := hle
      omega
    have ha_lt : a < Y m' :=
      not_le.mp fun hle ↦ hm'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hstep_m := hstep m
    rw [cyclicGap_lt L Y m hmlt] at hstep_m
    have hYm'_lt : Y m' < b := by dsimp only [b]; linarith
    exact hno_mem (Y m') m' rfl ⟨ha_lt, hYm'_lt⟩
  · have hstep_m := hstep m
    rw [cyclicGap_last L Y m hmlt] at hstep_m
    have hy_coe : ((Y ⟨0, hn⟩ + L : ℝ) : AddCircle L) = (Y ⟨0, hn⟩ : AddCircle L) :=
      AddCircle.coe_add_period L (Y ⟨0, hn⟩)
    have ha_lt : a < Y ⟨0, hn⟩ + L := ha_mem.2
    have hy_lt : Y ⟨0, hn⟩ + L < b := by dsimp only [b]; linarith
    exact hno_mem (Y ⟨0, hn⟩ + L) ⟨0, hn⟩ hy_coe ⟨ha_lt, hy_lt⟩

/-- Permuting `P` leaves `optCyclicConn` unchanged. -/
theorem optCyclicConn_perm {n : ℕ} (L : ℝ) (obj : Objective) (P : Fin n → AddCircle L)
    (σ : Equiv.Perm (Fin n)) (r : ℝ) :
    optCyclicConn L obj (P ∘ σ) r = optCyclicConn L obj P r := by
  rw [optCyclicConn_eq_sInf, optCyclicConn_eq_sInf]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q ∘ σ.symm, isCyclicConnFeasible_perm σ.symm hQ, ?_⟩
    cases obj
    · simp only [cyclicCost_minSum, cyclicCostOne_eq_sum_dist]
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        Equiv.sum_comp σ (fun i ↦ dist (P i) (Q (σ.symm i)))
    · by_cases hn : 0 < n
      · apply le_antisymm
        · rw [cyclicCost_minMax, cyclicCostInf_le_iff hn]
          intro i
          simpa using dist_le_cyclicCostInf L P (Q ∘ σ.symm) (σ i)
        · rw [cyclicCost_minMax, cyclicCostInf_le_iff hn]
          intro i
          simpa using dist_le_cyclicCostInf L (P ∘ σ) Q (σ.symm i)
      · rw [cyclicCost_minMax, cyclicCost_minMax, cyclicCostInf_of_not_pos hn,
          cyclicCostInf_of_not_pos hn]
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q ∘ σ, isCyclicConnFeasible_perm σ hQ, ?_⟩
    cases obj
    · simp only [cyclicCost_minSum, cyclicCostOne_eq_sum_dist]
      exact (Equiv.sum_comp σ fun i ↦ dist (P i) (Q i)).symm
    · by_cases hn : 0 < n
      · apply le_antisymm
        · rw [cyclicCost_minMax, cyclicCostInf_le_iff hn]
          intro i
          simpa using dist_le_cyclicCostInf L (P ∘ σ) (Q ∘ σ) (σ.symm i)
        · rw [cyclicCost_minMax, cyclicCostInf_le_iff hn]
          intro i
          simpa using dist_le_cyclicCostInf L P Q (σ i)
      · rw [cyclicCost_minMax, cyclicCost_minMax, cyclicCostInf_of_not_pos hn,
          cyclicCostInf_of_not_pos hn]

/-- Permuting `P` leaves `optCyclicSpread` unchanged. -/
theorem optCyclicSpread_perm {n : ℕ} (L : ℝ) (obj : Objective) (P : Fin n → AddCircle L)
    (σ : Equiv.Perm (Fin n)) (r : ℝ) :
    optCyclicSpread L obj (P ∘ σ) r = optCyclicSpread L obj P r := by
  rw [optCyclicSpread_eq_sInf, optCyclicSpread_eq_sInf]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q ∘ σ.symm, isCyclicSpreadFeasible_perm σ.symm hQ, ?_⟩
    cases obj
    · simp only [cyclicCost_minSum, cyclicCostOne_eq_sum_dist]
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        Equiv.sum_comp σ (fun i ↦ dist (P i) (Q (σ.symm i)))
    · by_cases hn : 0 < n
      · apply le_antisymm
        · rw [cyclicCost_minMax, cyclicCostInf_le_iff hn]
          intro i
          simpa using dist_le_cyclicCostInf L P (Q ∘ σ.symm) (σ i)
        · rw [cyclicCost_minMax, cyclicCostInf_le_iff hn]
          intro i
          simpa using dist_le_cyclicCostInf L (P ∘ σ) Q (σ.symm i)
      · rw [cyclicCost_minMax, cyclicCost_minMax, cyclicCostInf_of_not_pos hn,
          cyclicCostInf_of_not_pos hn]
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q ∘ σ, isCyclicSpreadFeasible_perm σ hQ, ?_⟩
    cases obj
    · simp only [cyclicCost_minSum, cyclicCostOne_eq_sum_dist]
      exact (Equiv.sum_comp σ fun i ↦ dist (P i) (Q i)).symm
    · by_cases hn : 0 < n
      · apply le_antisymm
        · rw [cyclicCost_minMax, cyclicCostInf_le_iff hn]
          intro i
          simpa using dist_le_cyclicCostInf L (P ∘ σ) (Q ∘ σ) (σ.symm i)
        · rw [cyclicCost_minMax, cyclicCostInf_le_iff hn]
          intro i
          simpa using dist_le_cyclicCostInf L P Q (σ i)
      · rw [cyclicCost_minMax, cyclicCost_minMax, cyclicCostInf_of_not_pos hn,
          cyclicCostInf_of_not_pos hn]

end Papers.arxiv_2608_22219
