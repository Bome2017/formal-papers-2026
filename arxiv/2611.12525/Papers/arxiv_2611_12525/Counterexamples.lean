module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.TreeMeasure

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Counterexample to Literal Typo in Proposition `\ref{MP}`, Part 2

This module provides an explicit subcritical Bienaymé--Galton--Watson model `(cexXi, cexEta)` on
genuine `WellLabelledTree` carriers demonstrating that Proposition `\ref{MP}`, Part 2 in
`CombinatoireProfilVertical.tex` (line 595 of `arXiv:2611.12525v1`) is false as literally printed
with $\mathcal{Y}_m^+$ in place of $\mathcal{Y}_m^-$, and verifying intended-domain non-vacuity of
the repaired $\mathcal{Y}_m^-$ hypothesis on the same model.

## Main declarations

- `cexXi`, `cexXi_one_lt_one`, `cexXi_mean_le_one`, `cexEta`: subcritical offspring law
  $\xi = \frac{3}{4}\delta_0 + \frac{1}{4}\delta_3$ with deterministic ternary step vector
  `(1, 1, -1)`.
- `cexTree`, `cexTree_YPlus`, `cexTree_pos_weight`: witness tree at $m = 1$ with
  `YPlus cexTree.1 1 = (2, 0, 1)` and positive $\Pi_0$-probability.
- `cex_parity_obstruction`, `cex_nuMinusPMF_odd_eq_zero`,
  `cex_MP_part2_literal_counterexample`: proof that `nuMinusPMF` is supported solely on even
  integers, making the literal $\mathcal{Y}_m^+$ conclusion fail at `(p, q, r) = (2, 0, 1)`.
- `cexValidYMinusTree`, `cexValidYMinusTree_YMinus`, `cexValidYMinus_pos_convPower`:
  non-vacuity witness on `(cexXi, cexEta)` for the repaired $\mathcal{Y}_m^-$ statement.
-/

public section

namespace Papers.arxiv_2611_12525

open scoped ENNReal

/-! ### 1. Subcritical BGW Counterexample Model `(cexXi, cexEta)` -/

/-- Offspring distribution $\xi = \frac{3}{4}\delta_0 + \frac{1}{4}\delta_3$ on `ℕ`. -/
noncomputable def cexXi : PMF ℕ :=
  ⟨fun n ↦ if n = 0 then (3 : ℝ≥0∞) / 4 else if n = 3 then 1 / 4 else 0, by
    let f : ℕ → ℝ≥0∞ := fun n ↦ if n = 0 then 3 / 4 else if n = 3 then 1 / 4 else 0
    have hsum : (∑' n : ℕ, f n) = 1 := by
      rw [tsum_eq_sum (s := ({0, 3} : Finset ℕ)) fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [f, hn.1, hn.2]]
      rw [Finset.sum_pair (by decide)]
      simp only [f]; norm_num; rw [inv_eq_one_div, ← ENNReal.add_div]
      rw [show (3 : ℝ≥0∞) + 1 = 4 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]
    have hs : HasSum f (∑' n : ℕ, f n) := CompleteLattice.summable.hasSum
    rwa [hsum] at hs⟩

@[simp]
theorem cexXi_apply (n : ℕ) :
    cexXi n = if n = 0 then (3 : ℝ≥0∞) / 4 else if n = 3 then 1 / 4 else 0 := by
  rw [cexXi]; rfl

/-- Subcriticality condition $\xi(1) < 1$ for `cexXi`. -/
theorem cexXi_one_lt_one : cexXi 1 < 1 := by simp

/-- Subcriticality condition $\sum_{k \ge 0} k \xi(k) \le 1$ for `cexXi`. -/
theorem cexXi_mean_le_one : ∑' k : ℕ, (k : ℝ≥0∞) * cexXi k ≤ 1 := by
  rw [tsum_eq_sum (s := ({3} : Finset ℕ)) fun k hk ↦ by
    simp only [Finset.mem_singleton] at hk; by_cases hk0 : k = 0 <;> simp [hk0, hk]]
  rw [Finset.sum_singleton, cexXi_apply]; simp only [Nat.cast_ofNat]; norm_num
  calc (3 : ℝ≥0∞) * 4⁻¹ ≤ 4 * 4⁻¹ := by gcongr; norm_num
    _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Deterministic step-increment laws: `(1, 1, -1)` for `k = 3`, and constant `0` otherwise. -/
noncomputable def cexEta : ∀ k : ℕ, PMF (Fin k → Step)
  | 3 => PMF.pure ![stepPosOne, stepPosOne, stepNegOne]
  | _ => PMF.pure (fun _ ↦ stepZero)

private theorem cexEta_three_eq :
    cexEta 3 = PMF.pure ![stepPosOne, stepPosOne, stepNegOne] := rfl

private theorem cexEta_zero_eq : cexEta 0 = PMF.pure (fun _ ↦ stepZero) := rfl

private theorem cexEta_three_apply (w : Fin 3 → Step) :
    cexEta 3 w = if w = ![stepPosOne, stepPosOne, stepNegOne] then 1 else 0 := by
  rw [cexEta_three_eq, PMF.pure_apply]; split_ifs <;> simp

/-! ### 2. Positive-Probability Witness for `YPlus _ 1 = (2, 0, 1)` -/

private def cexRawTree : OrderedTree ℤ :=
  .node 0 [.node 1 [], .node 1 [.node 2 [], .node 2 [], .node 0 []], .node (-1) []]

/-- Witness tree in `WellLabelledTree 0` realizing `YPlus _ 1 = (2, 0, 1)` under
`(cexXi, cexEta)`. -/
def cexTree : WellLabelledTree 0 :=
  ⟨cexRawTree, by simp [cexRawTree, isWellLabelled_iff, isWellIncrement_node_iff]⟩

/-- The witness tree satisfies $\mathcal{Y}^+_1 = (2, 0, 1)$. -/
theorem cexTree_YPlus : YPlus cexTree.1 1 = (2, 0, 1) := by
  simp [cexTree, cexRawTree, YPlus_def]

private theorem treeWeight_leaf (l : ℤ) :
    treeWeight cexXi cexEta (.node l []) = (3 : ℝ≥0∞) / 4 := by
  have h : ∀ i : Fin ([] : List (OrderedTree ℤ)).length,
      (([] : List (OrderedTree ℤ))[i]).label - l = -1 ∨
        (([] : List (OrderedTree ℤ))[i]).label - l = 0 ∨
        (([] : List (OrderedTree ℤ))[i]).label - l = 1 := fun i ↦ Fin.elim0 i
  rw [treeWeight_node cexXi cexEta l [] h]
  simp only [List.length_nil, cexEta_zero_eq, PMF.pure_apply, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, cexXi_apply]
  split_ifs with h1 h2
  · simp
  · exact absurd (Subsingleton.elim _ _) h2
  · exact absurd trivial h1
  · exact absurd trivial h1

private theorem treeWeight_ternary_pos {l : ℤ} {c₀ c₁ c₂ : OrderedTree ℤ}
    (hl₀ : c₀.label - l = 1) (hl₁ : c₁.label - l = 1) (hl₂ : c₂.label - l = -1)
    (h₀ : 0 < treeWeight cexXi cexEta c₀) (h₁ : 0 < treeWeight cexXi cexEta c₁)
    (h₂ : 0 < treeWeight cexXi cexEta c₂) :
    0 < treeWeight cexXi cexEta (.node l [c₀, c₁, c₂]) := by
  have hinc : ∀ i : Fin ([c₀, c₁, c₂] : List (OrderedTree ℤ)).length,
      ([c₀, c₁, c₂][i]).label - l = -1 ∨ ([c₀, c₁, c₂][i]).label - l = 0 ∨
        ([c₀, c₁, c₂][i]).label - l = 1 := by
    intro i; fin_cases i
    · exact Or.inr (Or.inr hl₀)
    · exact Or.inr (Or.inr hl₁)
    · exact Or.inl hl₂
  rw [treeWeight_node cexXi cexEta l [c₀, c₁, c₂] hinc]
  have hw : (fun i : Fin 3 ↦ (⟨([c₀, c₁, c₂][i]).label - l, hinc i⟩ : Step)) =
      ![stepPosOne, stepPosOne, stepNegOne] := by
    ext i; fin_cases i <;> simp [hl₀, hl₁, hl₂]
  simp only [List.length_cons, List.length_nil]
  rw [hw, cexEta_three_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), Fin.prod_univ_three]
  dsimp
  exact ENNReal.mul_pos (ENNReal.mul_pos (by simp) one_ne_zero).ne'
    (ENNReal.mul_pos (ENNReal.mul_pos h₀.ne' h₁.ne').ne' h₂.ne').ne'

/-- The witness tree `cexTree` has strictly positive weight under `(cexXi, cexEta)`. -/
theorem cexTree_pos_weight : 0 < treeWeight cexXi cexEta cexTree.1 := by
  change 0 < treeWeight cexXi cexEta cexRawTree
  have hleaf : ∀ x : ℤ, 0 < treeWeight cexXi cexEta (.node x []) := fun x ↦ by
    rw [treeWeight_leaf]; exact ENNReal.div_pos (by norm_num) (by norm_num)
  have hsub := treeWeight_ternary_pos (l := 1) (c₀ := .node 2 []) (c₁ := .node 2 [])
    (c₂ := .node 0 []) (by norm_num) (by norm_num) (by norm_num)
    (hleaf 2) (hleaf 2) (hleaf 0)
  exact treeWeight_ternary_pos (by norm_num) (by norm_num) (by norm_num)
    (hleaf 1) hsub (hleaf (-1))

/-! ### 3. Parity Obstruction for `nuMinusPMF` and Counterexample Theorem -/

private theorem treeWeight_cex_pos_structure {l : ℤ} {cs : List (OrderedTree ℤ)}
    (hw : treeWeight cexXi cexEta (.node l cs) ≠ 0) :
    cs = [] ∨ ∃ c₀ c₁ c₂ : OrderedTree ℤ, cs = [c₀, c₁, c₂] ∧
      c₀.label = l + 1 ∧ c₁.label = l + 1 ∧ c₂.label = l - 1 ∧
      treeWeight cexXi cexEta c₀ ≠ 0 ∧ treeWeight cexXi cexEta c₁ ≠ 0 ∧
      treeWeight cexXi cexEta c₂ ≠ 0 := by
  by_cases hinc : ∀ i : Fin cs.length,
      (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1
  · rw [treeWeight_node cexXi cexEta l cs hinc] at hw
    have hmul := mul_ne_zero_iff.mp hw
    have hxi : cexXi cs.length ≠ 0 := (mul_ne_zero_iff.mp hmul.1).1
    have heta : cexEta cs.length (fun i ↦ ⟨(cs[i]).label - l, hinc i⟩) ≠ 0 :=
      (mul_ne_zero_iff.mp hmul.1).2
    have hprod : (∏ i : Fin cs.length, treeWeight cexXi cexEta cs[i]) ≠ 0 := hmul.2
    rw [cexXi_apply] at hxi
    by_cases h0 : cs.length = 0
    · exact Or.inl (List.eq_nil_of_length_eq_zero h0)
    · by_cases h3 : cs.length = 3
      · right
        rcases cs with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, _ | cs'⟩⟩⟩ <;>
          simp only [List.length_nil, List.length_cons] at h3 <;> try omega
        refine ⟨c₀, c₁, c₂, rfl, ?_⟩
        simp only [List.length_cons, List.length_nil] at heta hprod
        rw [cexEta_three_apply] at heta
        have hw_eq : (fun i : Fin 3 ↦ (⟨([c₀, c₁, c₂][i]).label - l, hinc i⟩ : Step)) =
            ![stepPosOne, stepPosOne, stepNegOne] := by
          by_contra hne; exact heta (ite_eq_right_iff.mpr fun hp ↦ absurd hp hne)
        have h0' : c₀.label = l + 1 := by
          have := congrArg (fun f : Fin 3 → Step ↦ (f 0 : ℤ)) hw_eq; simp at this; omega
        have h1' : c₁.label = l + 1 := by
          have := congrArg (fun f : Fin 3 → Step ↦ (f 1 : ℤ)) hw_eq; simp at this; omega
        have h2' : c₂.label = l - 1 := by
          have := congrArg (fun f : Fin 3 → Step ↦ (f 2 : ℤ)) hw_eq; simp at this; omega
        rw [Fin.prod_univ_three] at hprod; dsimp at hprod
        exact ⟨h0', h1', h2', (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).1,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).2, (mul_ne_zero_iff.mp hprod).2⟩
      · exact False.elim (hxi (by simp [h0, h3]))
  · exfalso; apply hw; refine treeWeight_eq_zero_of_not_isWellIncrement cexXi cexEta ?_
    rw [isWellIncrement_node_iff]; intro h; apply hinc; intro i
    exact (h cs[i] (List.getElem_mem _)).1

/-- Any tree `t` with `t.label ≤ -1` and nonzero `(cexXi, cexEta)` weight has an even number of
label-`0` vertices after truncation at `0`. -/
theorem cex_parity_obstruction (t : OrderedTree ℤ) :
    treeWeight cexXi cexEta t ≠ 0 → t.label ≤ -1 →
      Even (vertexLabelCount 0 (truncateTree 0 t)) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    intro hw hl; rw [OrderedTree.label_node] at hl
    rcases treeWeight_cex_pos_structure hw with
      rfl | ⟨c₀, c₁, c₂, rfl, hl₀, hl₁, hl₂, hw₀, hw₁, hw₂⟩
    · rw [truncateTree_node, ite_eq_right_iff.mpr (fun h0 ↦ by omega), List.map_nil,
        vertexLabelCount_node, ite_eq_right_iff.mpr (fun h0 ↦ by omega)]; simp
    · rw [truncateTree_node, ite_eq_right_iff.mpr (fun h0 ↦ by omega), List.map_cons,
        List.map_cons, List.map_cons, List.map_nil, vertexLabelCount_node,
        ite_eq_right_iff.mpr (fun h0 ↦ by omega), zero_add, List.map_cons, List.map_cons,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil,
        add_zero]
      have h2 : Even (vertexLabelCount 0 (truncateTree 0 c₂)) :=
        ih c₂ (by simp) hw₂ (by omega)
      by_cases hlneg1 : l = -1
      · have htc0 : truncateTree 0 c₀ = .node 0 [] := by
          cases c₀ with | node x ts =>
            rw [OrderedTree.label_node] at hl₀
            have hx0 : x = 0 := by omega
            subst hx0; simp [truncateTree_node]
        have htc1 : truncateTree 0 c₁ = .node 0 [] := by
          cases c₁ with | node x ts =>
            rw [OrderedTree.label_node] at hl₁
            have hx0 : x = 0 := by omega
            subst hx0; simp [truncateTree_node]
        rw [htc0, htc1]
        simp only [vertexLabelCount_node, ite_true, List.map_nil, List.sum_nil, add_zero]
        rw [show 1 + (1 + vertexLabelCount 0 (truncateTree 0 c₂)) =
          2 + vertexLabelCount 0 (truncateTree 0 c₂) by omega]
        exact even_two.add h2
      · exact (ih c₀ (by simp) hw₀ (by omega)).add
          ((ih c₁ (by simp) hw₁ (by omega)).add h2)

/-- Under `(cexXi, cexEta)`, `nuMinusPMF` assigns probability `0` to every odd integer. -/
theorem cex_nuMinusPMF_odd_eq_zero :
    ∀ k : ℕ, Odd k → nuMinusPMF cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one k = 0 := by
  intro k hk; rw [nuMinusPMF_apply]
  refine tsum_eq_zero_iff.mpr fun τ ↦ ?_
  by_cases hτk : k = zeroLabelCount τ
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hτk hn), negExcLaw_def, truncLaw_apply]
    refine tsum_eq_zero_iff.mpr fun t ↦ ?_
    by_cases htr : τ = truncateTree 0 t.1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd htr hn)]
      by_cases hw : treeWeight cexXi cexEta t.1 = 0
      · exact hw
      · exfalso
        have hlab : t.1.label ≤ -1 := by
          have := ((isWellLabelled_iff (-1) t.1).mp t.2).1; omega
        have heven : Even (zeroLabelCount τ) := by
          rw [htr, zeroLabelCount_def]; exact cex_parity_obstruction t.1 hw hlab
        rw [← hτk] at heven; exact (Nat.not_odd_iff_even.mpr heven) hk
    · exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp htr)
  · exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp hτk)

/-- Any convolution power of a `PMF ℕ` supported on even integers vanishes on odd integers. -/
theorem pmfConvPower_eq_zero_of_odd (f : PMF ℕ) (hf : ∀ k : ℕ, Odd k → f k = 0) :
    ∀ n r : ℕ, Odd r → pmfConvPower f n r = 0 := by
  intro n; induction n with
  | zero =>
    intro r hr; rw [pmfConvPower_zero, PMF.pure_apply]
    split_ifs with hr0
    · subst hr0; exact absurd hr (by decide)
    · rfl
  | succ n ih =>
    intro r hr; rw [pmfConvPower_succ, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun s ↦ ?_
    rw [PMF.map_apply]
    by_cases hs : Odd s
    · rw [ih s hs, zero_mul]
    · have hse : Even s := Nat.not_odd_iff_even.mp hs
      refine mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun x ↦ ?_))
      split_ifs with hrx
      · exact hf x (by
          by_contra hxne
          exact (Nat.not_odd_iff_even.mpr
            (hrx ▸ hse.add (Nat.not_odd_iff_even.mp hxne))) hr)
      · rfl

/-- Counterexample to the literal $\mathcal{Y}_m^+$ statement in
`CombinatoireProfilVertical.tex:595` (Proposition `\ref{MP}`, Part 2 of `arXiv:2611.12525v1`). -/
theorem cex_MP_part2_literal_counterexample :
    ∃ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
      (h₁ : ξ 1 < 1) (hm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
      (m p q r : ℕ), 1 ≤ m ∧
        0 < (bgwLaw ξ η h₁ hm 0).toOuterMeasure {t | YPlus t.1 m = (p, q, r)} ∧
        pmfConvPower (nuMinusPMF ξ η h₁ hm) p r = 0 := by
  refine ⟨cexXi, cexEta, cexXi_one_lt_one, cexXi_mean_le_one, 1, 2, 0, 1, le_rfl, ?_, ?_⟩
  · rw [PMF.toOuterMeasure_apply]
    have hmem : cexTree ∈ {t : WellLabelledTree 0 | YPlus t.1 1 = (2, 0, 1)} := cexTree_YPlus
    have hle : bgwLaw cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one 0 cexTree ≤
        ∑' t : WellLabelledTree 0,
          {t : WellLabelledTree 0 | YPlus t.1 1 = (2, 0, 1)}.indicator
            (bgwLaw cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one 0) t := by
      have hind := Set.indicator_of_mem hmem
        (bgwLaw cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one 0)
      rw [← hind]; exact le_tsum _ cexTree
    rw [bgwLaw_apply] at hle
    exact lt_of_lt_of_le cexTree_pos_weight hle
  · exact pmfConvPower_eq_zero_of_odd _ cex_nuMinusPMF_odd_eq_zero 2 1 (by decide)

/-! ### 4. Intended-Domain Non-Vacuity for the Repaired `\mathcal{Y}_m^-` Statement -/

private def cexValidYMinusRaw : OrderedTree ℤ :=
  .node 0 [.node 1 [], .node 1 [], .node (-1) [.node 0 [], .node 0 [], .node (-2) []]]

/-- Non-degenerate witness tree in `WellLabelledTree 0` realizing `YMinus _ 1 = (1, 0, 2)` under
`(cexXi, cexEta)`. -/
def cexValidYMinusTree : WellLabelledTree 0 :=
  ⟨cexValidYMinusRaw, by
    simp [cexValidYMinusRaw, isWellLabelled_iff, isWellIncrement_node_iff]⟩

/-- The non-vacuity witness tree satisfies $\mathcal{Y}^-_1 = (1, 0, 2)$. -/
theorem cexValidYMinusTree_YMinus : YMinus cexValidYMinusTree.1 1 = (1, 0, 2) := by
  simp [cexValidYMinusTree, cexValidYMinusRaw, YMinus_def]

private def cexNegExcRaw : OrderedTree ℤ :=
  .node (-1) [.node 0 [], .node 0 [], .node (-2) []]

private def cexNegExcTree : WellLabelledTree (-1) :=
  ⟨cexNegExcRaw, by simp [cexNegExcRaw, isWellLabelled_iff, isWellIncrement_node_iff]⟩

/-- Under `(cexXi, cexEta)`, the repaired $\mathcal{Y}_m^-$ conclusion has strictly positive
`1`-fold convolution probability at `(p, r) = (1, 2)`. -/
theorem cexValidYMinus_pos_convPower :
    0 < pmfConvPower (nuMinusPMF cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one) 1 2 := by
  rw [pmfConvPower_one, nuMinusPMF_apply]
  have hcnt : 2 = zeroLabelCount cexNegExcRaw := by
    simp [cexNegExcRaw, zeroLabelCount_def, vertexLabelCount_node]
  have htr : cexNegExcRaw = truncateTree 0 cexNegExcTree.1 := by
    simp [cexNegExcTree, cexNegExcRaw, truncateTree_node]
  have hw : 0 < treeWeight cexXi cexEta cexNegExcTree.1 := by
    change 0 < treeWeight cexXi cexEta cexNegExcRaw
    have hleaf : ∀ x : ℤ, 0 < treeWeight cexXi cexEta (.node x []) := fun x ↦ by
      rw [treeWeight_leaf]; exact ENNReal.div_pos (by norm_num) (by norm_num)
    exact treeWeight_ternary_pos (by norm_num) (by norm_num) (by norm_num)
      (hleaf 0) (hleaf 0) (hleaf (-2))
  have hle_exc : treeWeight cexXi cexEta cexNegExcTree.1 ≤
      negExcLaw cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one cexNegExcRaw := by
    rw [negExcLaw_def, truncLaw_apply]
    have hterm :
        (if cexNegExcRaw = truncateTree 0 cexNegExcTree.1
          then treeWeight cexXi cexEta cexNegExcTree.1 else 0) =
          treeWeight cexXi cexEta cexNegExcTree.1 := by
      rw [← htr, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [← hterm]
    exact le_tsum (fun t : WellLabelledTree (-1) ↦
      if cexNegExcRaw = truncateTree 0 t.1 then treeWeight cexXi cexEta t.1 else 0)
      cexNegExcTree
  have hle_nu : negExcLaw cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one cexNegExcRaw ≤
      ∑' τ : OrderedTree ℤ,
        if 2 = zeroLabelCount τ
        then negExcLaw cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one τ else 0 := by
    have hterm :
        (if 2 = zeroLabelCount cexNegExcRaw
          then negExcLaw cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one cexNegExcRaw
          else 0) = negExcLaw cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one cexNegExcRaw := by
      rw [← hcnt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [← hterm]
    exact le_tsum (fun τ : OrderedTree ℤ ↦
      if 2 = zeroLabelCount τ
      then negExcLaw cexXi cexEta cexXi_one_lt_one cexXi_mean_le_one τ else 0) cexNegExcRaw
  exact lt_of_lt_of_le (lt_of_lt_of_le hw hle_exc) hle_nu

end Papers.arxiv_2611_12525
