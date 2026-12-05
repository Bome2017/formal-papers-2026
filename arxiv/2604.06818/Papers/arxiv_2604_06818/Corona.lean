module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Bounds for
   (strong) Roman k-dominations", arXiv:2604.06818, https://arxiv.org/abs/2604.06818, DOI:
   https://doi.org/10.1016/j.disc.2026.115168. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06818.Basic
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Exact (Strong) Roman $k$-Domination Values on the Corona `C_4 ∘ K_1`

Exact evaluation of `strongRomanDominationNumber` for all `k ≥ 2` and `romanDominationNumber`
for `k = 2, 3` alongside strict upper bounds for `k ≥ 4` on the 8-vertex connected graph
`(cycleGraph 4).corona (⊥ : SimpleGraph Unit)` (`C_4 ∘ K_1`), together with connectivity.

## Main declarations

- `connected_cycleGraph_four_corona_bot`: connectedness of `C_4 ∘ K_1`.
- `strongRomanDominationNumber_cycleGraph_four_corona_bot`:
  `γ_k^s(C_4 ∘ K_1) = romanUpperNum k` for all `k ≥ 2`.
- `romanDominationNumber_cycleGraph_four_corona_bot_two`: `γ_2(C_4 ∘ K_1) = 6`.
- `romanDominationNumber_cycleGraph_four_corona_bot_three`: `γ_3(C_4 ∘ K_1) = 10`.
- `romanDominationNumber_cycleGraph_four_corona_bot_lt`:
  `8 * γ_k(C_4 ∘ K_1) < romanUpperNum k * 8` for all `k ≥ 4`.

## Source correspondence

Anchored to `manuscript.tex`:
- Extremal characterizations `\label{3.7}` (lines 490–498) and `\label{3.9}` (lines 763–765).

## Formalization Notes

Together with `SimpleGraph.not_isP45BranchGraph_cycleGraph_four_corona_bot` and
`SimpleGraph.not_isP4BranchGraph_cycleGraph_four_corona_bot` in
`PaperLib.Combinatorics.SimpleGraph.BranchGraph`, these values show that `C_4 ∘ K_1` attains
the sharp upper bound of Corollary `\label{3.5}` for `γ_k^s` whenever `k ≥ 3` is odd or `k ≥ 8`
is even (refuting the non-tree `→` direction of `\label{3.7}` for those `k`) and for `γ_k` at
`k ∈ {2, 3}` (refuting the non-tree `→` direction of `\label{3.9}` at `k = 2, 3`).
-/

public section

namespace Papers.arxiv_2604_06818

open SimpleGraph

section CycleFourCorona

/-- The corona `(cycleGraph 4).corona (⊥ : SimpleGraph Unit)` is connected. -/
theorem connected_cycleGraph_four_corona_bot :
    ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have hC4 : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have to_base : ∀ z : Fin 4 ⊕ (Fin 4 × Unit), ∃ i : Fin 4,
      ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).Reachable z (.inl i) := by
    rintro (i | ⟨i, u⟩)
    · exact ⟨i, Reachable.refl _⟩
    · exact ⟨i, Adj.reachable (by simp)⟩
  obtain ⟨ix, hix⟩ := to_base x
  obtain ⟨iy, hiy⟩ := to_base y
  have hmid : ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).Reachable (.inl ix) (.inl iy) := by
    obtain ⟨w⟩ := hC4 ix iy
    exact ⟨w.map
      { toFun := Sum.inl
        map_rel' := fun h ↦ by simpa using h }⟩
  exact (hix.trans hmid).trans hiy.symm

private theorem corona_cycleFour_sum_split (f : Fin 4 ⊕ (Fin 4 × Unit) → ℕ) :
    ∑ x : Fin 4 ⊕ (Fin 4 × Unit), f x =
      (f (.inl 0) + f (.inr (0, ()))) + (f (.inl 1) + f (.inr (1, ()))) +
        (f (.inl 2) + f (.inr (2, ()))) + (f (.inl 3) + f (.inr (3, ()))) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_four, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [Fintype.sum_unique]; ring

private theorem corona_cycleFour_neighborFinset_inl (i : Fin 4) :
    let G := (cycleGraph 4).corona (⊥ : SimpleGraph Unit)
    G.neighborFinset (.inl i) =
      {Sum.inr (i, ()), Sum.inl (i + 1), Sum.inl (i - 1)} := by
  classical
  ext (j | ⟨j, u⟩)
  · simp only [mem_neighborFinset, corona_adj_inl_inl, Finset.mem_insert,
      Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, false_or]
    fin_cases i <;> fin_cases j <;> decide
  · simp only [mem_neighborFinset, corona_adj_inl_inr, Finset.mem_insert,
      Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, or_false]
    fin_cases i <;> fin_cases j <;> simp

private theorem corona_cycleFour_neighborFinset_inr (i : Fin 4) :
    let G := (cycleGraph 4).corona (⊥ : SimpleGraph Unit)
    G.neighborFinset (.inr (i, ())) = {Sum.inl i} := by
  classical
  ext (j | ⟨j, u⟩)
  · simp only [mem_neighborFinset, corona_adj_inr_inl, Finset.mem_singleton, Sum.inl.injEq, eq_comm]
  · simp

private def coronaUpperFun (k : ℕ) : Fin 4 ⊕ (Fin 4 × Unit) → ℕ
  | .inl i => if i.val = 0 ∨ i.val = 2 then k else 0
  | .inr (i, ()) => if i.val = 1 ∨ i.val = 3 then (k + 1) / 2 else 0

private theorem corona_cycleFour_upper_assignment {k : ℕ} (hk : 2 ≤ k) :
    ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).IsStrongRomanDomFunc k
      (coronaUpperFun k) :=
  isStrongRomanDomFunc_of_single_dom
    (fun
      | .inl i => by dsimp only [coronaUpperFun]; split_ifs <;> omega
      | .inr (i, ()) => by dsimp only [coronaUpperFun]; split_ifs <;> omega)
    (fun
      | .inl i => by
        fin_cases i
        · left; dsimp only [coronaUpperFun]; split_ifs <;> omega
        · right; refine ⟨.inl 0, by decide, ?_, ?_⟩ <;>
            · dsimp only [coronaUpperFun]; split_ifs <;> omega
        · left; dsimp only [coronaUpperFun]; split_ifs <;> omega
        · right; refine ⟨.inl 0, by decide, ?_, ?_⟩ <;>
            · dsimp only [coronaUpperFun]; split_ifs <;> omega
      | .inr (i, ()) => by
        fin_cases i
        · right; refine ⟨.inl 0, by simp, ?_, ?_⟩ <;>
            · dsimp only [coronaUpperFun]; split_ifs <;> omega
        · left; dsimp only [coronaUpperFun]; split_ifs <;> omega
        · right; refine ⟨.inl 2, by simp, ?_, ?_⟩ <;>
            · dsimp only [coronaUpperFun]; split_ifs <;> omega
        · left; dsimp only [coronaUpperFun]; split_ifs <;> omega)

private theorem corona_cycleFour_pair_trichotomy {k : ℕ}
    {f : Fin 4 ⊕ (Fin 4 × Unit) → ℕ}
    (hf : ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).IsRomanDomFunc k f) (i : Fin 4) :
    k ≤ f (.inl i) + f (.inr (i, ())) ∨
      ((k + 1) / 2 ≤ f (.inr (i, ())) ∧ 2 * f (.inl i) < k ∧
        k ≤ f (.inl i) + f (.inr (i, ())) + f (.inl (i + 1)) + f (.inl (i - 1))) := by
  classical
  rw [isRomanDomFunc_iff] at hf
  by_cases hp : k ≤ f (.inl i) + f (.inr (i, ()))
  · exact Or.inl hp
  · right
    have hli : k ≤ 2 * f (.inr (i, ())) := by
      by_contra hlt
      have hd := hf.2 (.inr (i, ())) (by omega)
      rw [corona_cycleFour_neighborFinset_inr i, Finset.sum_singleton] at hd; omega
    have hci : 2 * f (.inl i) < k := by omega
    have hd := hf.2 (.inl i) hci
    rw [corona_cycleFour_neighborFinset_inl i] at hd
    have hneq₁ : (Sum.inr (i, ()) : Fin 4 ⊕ (Fin 4 × Unit)) ∉
        ({Sum.inl (i + 1), Sum.inl (i - 1)} : Finset _) := by simp
    have hneq₂ : (Sum.inl (i + 1) : Fin 4 ⊕ (Fin 4 × Unit)) ≠ Sum.inl (i - 1) := by
      fin_cases i <;> decide
    rw [Finset.sum_insert hneq₁, Finset.sum_pair hneq₂] at hd
    exact ⟨by omega, hci, by omega⟩

private theorem cycleFour_sum_ge_of_no_three_consec {k a : ℕ} (hak : a ≤ k) (p : Fin 4 → ℕ)
    (hp : ∀ i : Fin 4, p i < k → a ≤ p i)
    (hno3 : ∀ i : Fin 4, p i < k → p (i + 1) < k → p (i + 2) < k → False) :
    2 * k + 2 * a ≤ p 0 + p 1 + p 2 + p 3 := by
  have hge_a : ∀ i : Fin 4, a ≤ p i := fun i ↦ if h : p i < k then hp i h else by omega
  have h0 := hge_a 0; have h1 := hge_a 1; have h2 := hge_a 2; have h3 := hge_a 3
  have step : ∀ i : Fin 4, p i < k → p (i + 2) < k → k ≤ p (i + 1) := fun i hi0 hi2 ↦ by
    by_contra hlt; exact hno3 i hi0 (by omega) hi2
  by_cases h02 : p 0 < k ∧ p 2 < k
  · have h1k : k ≤ p 1 := by simpa using step 0 h02.1 h02.2
    have h3k : k ≤ p 3 := by simpa using step 2 h02.2 (by simpa using h02.1)
    omega
  · by_cases h13 : p 1 < k ∧ p 3 < k
    · have h0k : k ≤ p 0 := by simpa using step 3 h13.2 (by simpa using h13.1)
      have h2k : k ≤ p 2 := by simpa using step 1 h13.1 h13.2
      omega
    · omega

/-- Exact value `γ_k^s(C_4 ∘ K_1) = 2 * k + 2 * ((k + 1) / 2) = romanUpperNum k` for all
`k ≥ 2`. -/
theorem strongRomanDominationNumber_cycleGraph_four_corona_bot {k : ℕ} (hk : 2 ≤ k) :
    ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).strongRomanDominationNumber k =
      romanUpperNum k := by
  classical
  let G := (cycleGraph 4).corona (⊥ : SimpleGraph Unit)
  have hsum_target : 2 * k + 2 * ((k + 1) / 2) = romanUpperNum k := by
    have := two_mul_add_one_div_two_eq_romanUpperNum k; omega
  apply le_antisymm
  · refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc
      (corona_cycleFour_upper_assignment hk)).trans_eq ?_
    rw [corona_cycleFour_sum_split]
    simp [coronaUpperFun]
    omega
  · obtain ⟨f, hf, hsum, hnorm⟩ := G.exists_isStrongRomanDomFunc_zero_or_two_mul_ge k
    rw [← hsum, corona_cycleFour_sum_split, ← hsum_target]
    let p := fun i : Fin 4 ↦ f (.inl i) + f (.inr (i, ()))
    have hci_zero : ∀ i : Fin 4, p i < k →
        f (.inl i) = 0 ∧ (k + 1) / 2 ≤ f (.inr (i, ())) ∧
          (k < 2 * f (.inl (i + 1)) ∨ k < 2 * f (.inl (i - 1))) := fun i hpi ↦ by
      dsimp only [p] at hpi
      rcases corona_cycleFour_pair_trichotomy hf.isRomanDomFunc i with hge | ⟨hli, hci, _⟩
      · omega
      · have hc0 : f (.inl i) = 0 := (hnorm (.inl i)).resolve_right (by omega)
        have hd := (isStrongRomanDomFunc_iff.mp hf).2 (.inl i) hci
        rw [hc0, zero_add, corona_cycleFour_neighborFinset_inl i] at hd
        have hneq₁ : (Sum.inr (i, ()) : Fin 4 ⊕ (Fin 4 × Unit)) ∉
            ({Sum.inl (i + 1), Sum.inl (i - 1)} : Finset _) := by simp
        have hneq₂ : (Sum.inl (i + 1) : Fin 4 ⊕ (Fin 4 × Unit)) ≠ Sum.inl (i - 1) := by
          fin_cases i <;> decide
        rw [Finset.sum_insert hneq₁, Finset.sum_pair hneq₂] at hd
        have hlt_or : k < 2 * f (.inl (i + 1)) ∨ k < 2 * f (.inl (i - 1)) := by
          by_contra hno
          push Not at hno
          have hfl : f (.inr (i, ())) ≤ k := hf.le _
          simp only [not_lt.mpr hno.1, not_lt.mpr hno.2, ↓reduceIte, add_zero] at hd
          split_ifs at hd <;> omega
        exact ⟨hc0, hli, hlt_or⟩
    have hno3 : ∀ i : Fin 4, p i < k → p (i + 1) < k → p (i + 2) < k → False := fun i h0 h1 h2 ↦ by
      have hc0 := (hci_zero i h0).1
      have hc2 := (hci_zero (i + 2) h2).1
      have ⟨_, _, hnb⟩ := hci_zero (i + 1) h1
      have hplus : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      have hminus : i + 1 - 1 = i := by fin_cases i <;> decide
      rw [hplus, hminus] at hnb; omega
    exact cycleFour_sum_ge_of_no_three_consec (by omega) p
      (fun i hi ↦ le_trans (hci_zero i hi).2.1 (Nat.le_add_left _ _)) hno3

private theorem corona_cycleFour_roman_lower {k a : ℕ} (ha : a ≤ k)
    (hf : ∀ (f : Fin 4 ⊕ (Fin 4 × Unit) → ℕ),
      ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).IsRomanDomFunc k f →
      ∀ i : Fin 4, f (.inl i) + f (.inr (i, ())) < k →
        a ≤ f (.inl i) + f (.inr (i, ())) ∧ f (.inl i) = 0 ∧
          1 ≤ f (.inl (i + 1)) + f (.inl (i - 1))) :
    2 * k + 2 * a ≤ ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).romanKDominationNumber k := by
  classical
  refine le_romanKDominationNumber_of_forall fun f hrf ↦ ?_
  rw [corona_cycleFour_sum_split]
  let p := fun i : Fin 4 ↦ f (.inl i) + f (.inr (i, ()))
  have hno3 : ∀ i : Fin 4, p i < k → p (i + 1) < k → p (i + 2) < k → False := fun i h0 h1 h2 ↦ by
    have hc0 := (hf f hrf i h0).2.1
    have hc2 := (hf f hrf (i + 2) h2).2.1
    have hnb := (hf f hrf (i + 1) h1).2.2
    have hplus : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    have hminus : i + 1 - 1 = i := by fin_cases i <;> decide
    rw [hplus, hminus] at hnb; omega
  exact cycleFour_sum_ge_of_no_three_consec ha p (fun i hi ↦ (hf f hrf i hi).1) hno3

/-- Exact value `γ_2(C_4 ∘ K_1) = 6 = (3 * 2 / 8) * 8`. -/
theorem romanDominationNumber_cycleGraph_four_corona_bot_two :
    ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).romanKDominationNumber 2 = 6 := by
  let G := (cycleGraph 4).corona (⊥ : SimpleGraph Unit)
  apply le_antisymm
  · exact (G.romanKDominationNumber_le_strongRomanDominationNumber 2).trans_eq
      ((strongRomanDominationNumber_cycleGraph_four_corona_bot (k := 2) (by omega)).trans
        (by rw [romanUpperNum_of_even (by decide)]))
  · refine corona_cycleFour_roman_lower (k := 2) (a := 1) (by omega) fun f hf i hi ↦ ?_
    rcases corona_cycleFour_pair_trichotomy hf i with hge | ⟨h1, h2, h3⟩ <;> omega

/-- Exact value `γ_3(C_4 ∘ K_1) = 10 = ((3 * 3 + 1) / 8) * 8`. -/
theorem romanDominationNumber_cycleGraph_four_corona_bot_three :
    ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).romanKDominationNumber 3 = 10 := by
  let G := (cycleGraph 4).corona (⊥ : SimpleGraph Unit)
  apply le_antisymm
  · exact (G.romanKDominationNumber_le_strongRomanDominationNumber 3).trans_eq
      ((strongRomanDominationNumber_cycleGraph_four_corona_bot (k := 3) (by omega)).trans
        (by rw [romanUpperNum_of_odd (by decide)]))
  · refine corona_cycleFour_roman_lower (k := 3) (a := 2) (by omega) fun f hf i hi ↦ ?_
    rcases corona_cycleFour_pair_trichotomy hf i with hge | ⟨h1, h2, h3⟩ <;> omega

/-- For all `k ≥ 4`, `γ_k(C_4 ∘ K_1) < romanUpperCoeff k * 8` (strictly below the Roman upper
bound). -/
theorem romanDominationNumber_cycleGraph_four_corona_bot_lt {k : ℕ} (hk : 4 ≤ k) :
    8 * ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).romanKDominationNumber k <
      romanUpperNum k * 8 := by
  classical
  let m := (k + 1) / 2
  let a := (k - m + 1) / 2
  let b := (k - m) / 2
  have hm_ge : k ≤ 2 * m ∧ 2 * m ≤ k + 1 ∧ m ≤ k := by dsimp only [m]; omega
  have hab_eq : a + b = k - m ∧ b ≤ a ∧ a ≤ b + 1 := by dsimp only [a, b]; omega
  have h_mab : k ≤ m + a + b := by omega
  have h_m2a : k ≤ m + 2 * a := by omega
  let f : Fin 4 ⊕ (Fin 4 × Unit) → ℕ
    | .inl i => if i.val = 0 ∨ i.val = 2 then a else if i.val = 1 then b else 0
    | .inr _ => m
  have hf : ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).IsRomanDomFunc k f := by
    rw [isRomanDomFunc_iff]
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rcases x with i | ⟨i, u⟩
      · fin_cases i <;> dsimp only [f] <;> split_ifs <;> omega
      · dsimp only [f]; omega
    · rcases x with i | ⟨i, u⟩
      · rw [corona_cycleFour_neighborFinset_inl i]
        have hneq₁ : (Sum.inr (i, ()) : Fin 4 ⊕ (Fin 4 × Unit)) ∉
            ({Sum.inl (i + 1), Sum.inl (i - 1)} : Finset _) := by simp
        have hneq₂ : (Sum.inl (i + 1) : Fin 4 ⊕ (Fin 4 × Unit)) ≠ Sum.inl (i - 1) := by
          fin_cases i <;> decide
        rw [Finset.sum_insert hneq₁, Finset.sum_pair hneq₂]
        fin_cases i <;> dsimp only [f] at hx ⊢ <;> norm_num at hx ⊢ <;> omega
      · dsimp only [f] at hx; omega
  have hle : ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).romanKDominationNumber k ≤
      4 * m + 2 * a + b := by
    refine (romanKDominationNumber_le_of_isRomanDomFunc hf).trans_eq ?_
    rw [corona_cycleFour_sum_split]
    dsimp only [f]
    norm_num
    omega
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · have hm : m = q := by dsimp [m]; omega
    have hq2 : 2 ≤ q := by omega
    have ha2 : 2 * a ≤ q + 1 := by dsimp [a, m]; omega
    have hab : a + b = q := by dsimp [a, b, m]; omega
    rw [romanUpperNum_of_even (even_two_mul q)]; omega
  · have hm : m = q + 1 := by dsimp [m]; omega
    have hq2 : 2 ≤ q := by omega
    have ha2 : 2 * a ≤ q + 1 := by dsimp [a, m]; omega
    have hab : a + b = q := by dsimp [a, b, m]; omega
    rw [romanUpperNum_of_odd (odd_two_mul_add_one q)]; omega

end CycleFourCorona

end Papers.arxiv_2604_06818
