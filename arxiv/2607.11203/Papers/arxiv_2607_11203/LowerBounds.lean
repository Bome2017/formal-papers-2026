module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Jan Hązła, Lena Volk,
   "Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on
   Cycles", arXiv:2607.11203, https://arxiv.org/abs/2607.11203. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2607_11203.YaoLowerBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward-Greedy Randomized Lower Bound (Claim `cl:v-visited-before-u` & Theorem 4, Section 4)

This module formalizes the forward-greedy lower bound in Section 4 of `arXiv:2607.11203` for
arbitrary general vertex-by-vertex randomized online exploration algorithms (`RandCycleAlg`):

* **Claim `cl:v-visited-before-u`** (`prob_v_visited_before_u`): for every forward-greedy
  randomized algorithm with competitive ratio at most `2`, on the cycles `Γ₁(m, ε)` and
  `Γ₂(m, ε)` (`m · ε² = 1`, `0 < ε < 1`), vertex `vᵢ` is visited strictly before `uᵢ` with
  probability at least `1 - 4ε`.
* **Theorem 4 (`thm:lowerbound-specific`)** (`forwardGreedy_lower_bound`,
  `forwardGreedy_lower_bound_isCompetitive`): every forward-greedy randomized algorithm for online
  graph exploration on cycles has competitive ratio at least `(1 + √2) / 2`.

It also re-exports `YaoLowerBound` (**Theorem 3**, `randomized_lower_bound`).

## Main definitions

* `Papers.arxiv_2607_11203.visitsBefore`: predicate stating that a deterministic online algorithm
  visits vertex `v` strictly before vertex `u` on cycle `Γ`.
* `Papers.arxiv_2607_11203.fgLowerCycle1` / `Papers.arxiv_2607_11203.fgLowerCycle2`: the cycles
  `Γ₁` and `Γ₂` from Figure 5 (`fig:lower-bound-forward`, Section 4).

## Main results

* `Papers.arxiv_2607_11203.prob_v_visited_before_u`
* `Papers.arxiv_2607_11203.forwardGreedy_lower_bound`
* `Papers.arxiv_2607_11203.forwardGreedy_lower_bound_isCompetitive`
-/

public section

namespace Papers.arxiv_2607_11203

universe u

open scoped ENNReal

/-- Predicate stating that a deterministic online algorithm `det` visits vertex `v` strictly before
vertex `u` during its execution on weighted cycle `Γ`. -/
def visitsBefore (det : DetCycleAlg) (Γ : WeightedCycle) (v u : Fin Γ.numVertices) : Prop :=
  ∃ k ≤ det.stopTime Γ,
    (ExecState.run det.decide Γ k).cur = v ∧
    ∀ j ≤ k, (ExecState.run det.decide Γ j).cur ≠ u

/-- Characterization of `visitsBefore`. -/
theorem visitsBefore_iff (det : DetCycleAlg) (Γ : WeightedCycle) (v u : Fin Γ.numVertices) :
    visitsBefore det Γ v u ↔
      ∃ k ≤ det.stopTime Γ,
        (ExecState.run det.decide Γ k).cur = v ∧
        ∀ j ≤ k, (ExecState.run det.decide Γ j).cur ≠ u := by rfl

/-- Auxiliary 3-cycle `Γ₀(ε) = (ε², 0, ε)` from the proof of Claim `cl:v-visited-before-u`. -/
private noncomputable abbrev fgCycle0 (ε : ℝ) (hε0 : 0 ≤ ε) : WeightedCycle :=
  WeightedCycle.ofEdgeWeights (n := 3) (by omega)
    (fun i : Fin 3 ↦ match i.val with | 0 => ε ^ 2 | 1 => 0 | _ => ε)
    (fun i ↦ by fin_cases i <;> simp [hε0])

/-- Cycle `Γ₁(m, ε) = (ε², …, ε², 1 + √2, 0, ε)` on `m + 3` vertices from Figure 5
(`fig:lower-bound-forward`, Section 4 of `arXiv:2607.11203`), with `m` edges of weight `ε²`. -/
noncomputable abbrev fgLowerCycle1 (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) : WeightedCycle :=
  WeightedCycle.ofEdgeWeights (n := m + 3) (by omega)
    (fun i : Fin (m + 3) ↦
      if i.val < m then ε ^ 2
      else if i.val = m then 1 + Real.sqrt 2
      else if i.val = m + 1 then 0
      else ε)
    (fun i ↦ by
      split_ifs
      · exact sq_nonneg ε
      · positivity
      · exact le_rfl
      · exact hε0)

/-- Cycle `Γ₂(m, ε) = (ε², …, ε², 1 + √2, 2 + √2, ε)` on `m + 3` vertices from Figure 5
(`fig:lower-bound-forward`, Section 4 of `arXiv:2607.11203`), with `m` edges of weight `ε²`. -/
noncomputable abbrev fgLowerCycle2 (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) : WeightedCycle :=
  WeightedCycle.ofEdgeWeights (n := m + 3) (by omega)
    (fun i : Fin (m + 3) ↦
      if i.val < m then ε ^ 2
      else if i.val = m then 1 + Real.sqrt 2
      else if i.val = m + 1 then 2 + Real.sqrt 2
      else ε)
    (fun i ↦ by
      split_ifs
      · exact sq_nonneg ε
      · positivity
      · positivity
      · exact hε0)

private theorem fgCycle0_numVertices (ε : ℝ) (hε0 : 0 ≤ ε) :
    (fgCycle0 ε hε0).numVertices = 3 := rfl

private theorem fgCycle0_start (ε : ℝ) (hε0 : 0 ≤ ε) :
    (fgCycle0 ε hε0).start = ⟨0, by change 0 < 3; omega⟩ := rfl

private theorem fgLowerCycle1_numVertices (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) :
    (fgLowerCycle1 m ε hε0).numVertices = m + 3 := rfl

private theorem fgLowerCycle1_start (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) :
    (fgLowerCycle1 m ε hε0).start = ⟨0, by change 0 < m + 3; omega⟩ := rfl

private theorem fgLowerCycle2_numVertices (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) :
    (fgLowerCycle2 m ε hε0).numVertices = m + 3 := rfl

private theorem fgLowerCycle2_start (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) :
    (fgLowerCycle2 m ε hε0).start = ⟨0, by change 0 < m + 3; omega⟩ := rfl

private theorem sum_fin_three {Γ : WeightedCycle} (hn : Γ.numVertices = 3)
    (f : Fin Γ.numVertices → ℝ) :
    ∑ i : Fin Γ.numVertices, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  have heq : (Finset.univ : Finset (Fin Γ.numVertices)) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
    have := i.isLt; omega
  rw [heq]
  simp [Finset.sum_insert, Fin.ext_iff]
  ring

private theorem fgCycle0_weights (ε : ℝ) (hε0 : 0 ≤ ε) :
    (fgCycle0 ε hε0).edgeWeight ⟨0, by change 0 < 3; omega⟩ = ε ^ 2 ∧
    (fgCycle0 ε hε0).edgeWeight ⟨1, by change 1 < 3; omega⟩ = 0 ∧
    (fgCycle0 ε hε0).edgeWeight ⟨2, by change 2 < 3; omega⟩ = ε := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact WeightedCycle.edgeWeight_ofEdgeWeights (n := 3) (by omega) _ _ _

private theorem opt_fgCycle0 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (fgCycle0 ε (le_of_lt hε0)).opt = 2 * ε ^ 2 := by
  have hsq : ε ^ 2 < ε := by nlinarith
  have htot : (fgCycle0 ε (le_of_lt hε0)).totalWeight = ε ^ 2 + ε := by
    rw [WeightedCycle.totalWeight_ofEdgeWeights]
    simp [Fin.sum_univ_three]
  have hmax : (fgCycle0 ε (le_of_lt hε0)).maxEdgeWeight = ε := by
    apply le_antisymm
    · rw [WeightedCycle.maxEdgeWeight_le_iff]
      intro i
      have hi : i.val < 3 := i.isLt
      rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h | h | h
      · have : i = ⟨0, by change 0 < 3; omega⟩ := Fin.ext h
        rw [this, (fgCycle0_weights ε (le_of_lt hε0)).1]; linarith
      · have : i = ⟨1, by change 1 < 3; omega⟩ := Fin.ext h
        rw [this, (fgCycle0_weights ε (le_of_lt hε0)).2.1]; linarith
      · have : i = ⟨2, by change 2 < 3; omega⟩ := Fin.ext h
        rw [this, (fgCycle0_weights ε (le_of_lt hε0)).2.2]
    · have := (fgCycle0 ε (le_of_lt hε0)).edgeWeight_le_maxEdgeWeight
        ⟨2, by change 2 < 3; omega⟩
      rw [(fgCycle0_weights ε (le_of_lt hε0)).2.2] at this; exact this
  rw [(fgCycle0 ε (le_of_lt hε0)).opt_eq_min, htot, hmax]
  rw [min_eq_right (by linarith)]; ring

private theorem fgLowerCycle1_edgeWeight (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (i : Fin (fgLowerCycle1 m ε hε0).numVertices) :
    (fgLowerCycle1 m ε hε0).edgeWeight i =
      if i.val < m then ε ^ 2
      else if i.val = m then 1 + Real.sqrt 2
      else if i.val = m + 1 then 0
      else ε :=
  WeightedCycle.edgeWeight_ofEdgeWeights (n := m + 3) (by omega) _ _ i

private theorem fgLowerCycle2_edgeWeight (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (i : Fin (fgLowerCycle2 m ε hε0).numVertices) :
    (fgLowerCycle2 m ε hε0).edgeWeight i =
      if i.val < m then ε ^ 2
      else if i.val = m then 1 + Real.sqrt 2
      else if i.val = m + 1 then 2 + Real.sqrt 2
      else ε :=
  WeightedCycle.edgeWeight_ofEdgeWeights (n := m + 3) (by omega) _ _ i

private theorem sum_fin_m_add_three {Γ : WeightedCycle} (m : ℕ) (hn : Γ.numVertices = m + 3)
    (f : Fin Γ.numVertices → ℝ) :
    ∑ i : Fin Γ.numVertices, f i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin Γ.numVertices ↦ i.val < m), f i) +
      f ⟨m, by omega⟩ + f ⟨m + 1, by omega⟩ + f ⟨m + 2, by omega⟩ := by
  have hsplit : (Finset.univ : Finset (Fin Γ.numVertices)) =
      Finset.univ.filter (fun i : Fin Γ.numVertices ↦ i.val < m) ∪
        {⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, true_iff]
    have := i.isLt; omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin Γ.numVertices ↦ i.val < m))
      {⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩} := by
    rw [Finset.disjoint_left]
    intro i hi hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hdisj]
  have hne1 : (⟨m, by omega⟩ : Fin Γ.numVertices) ∉
      ({⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩} : Finset (Fin Γ.numVertices)) := by
    simp [Fin.ext_iff]
  have hne2 : (⟨m + 1, by omega⟩ : Fin Γ.numVertices) ≠ ⟨m + 2, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [Finset.sum_insert hne1, Finset.sum_pair hne2]
  ring

private theorem card_filter_lt_m {Γ : WeightedCycle} (m : ℕ) (hn : Γ.numVertices = m + 3) :
    (Finset.univ.filter (fun i : Fin Γ.numVertices ↦ i.val < m)).card = m := by
  have heq : Finset.univ.filter (fun i : Fin Γ.numVertices ↦ i.val < m) =
      (Finset.range m).attach.image
        (fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
    constructor
    · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)

private theorem opt_fgLowerCycle1 {m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmε : (m : ℝ) * ε ^ 2 = 1) :
    (fgLowerCycle1 m ε (le_of_lt hε0)).opt = 2 + 2 * ε := by
  set Γ₁ := fgLowerCycle1 m ε (le_of_lt hε0)
  have hn1 : Γ₁.numVertices = m + 3 := rfl
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htot : Γ₁.totalWeight = 2 + Real.sqrt 2 + ε := by
    have htw : Γ₁.totalWeight = ∑ i : Fin Γ₁.numVertices, Γ₁.edgeWeight i := by
      rw [WeightedCycle.totalWeight_ofEdgeWeights]
      exact Finset.sum_congr rfl fun i _ ↦ (fgLowerCycle1_edgeWeight m ε (le_of_lt hε0) i).symm
    rw [htw, sum_fin_m_add_three m hn1]
    have hsum_m : ∑ i ∈ Finset.univ.filter (fun i : Fin Γ₁.numVertices ↦ i.val < m),
        Γ₁.edgeWeight i = (m : ℝ) * ε ^ 2 := by
      rw [Finset.sum_eq_card_nsmul (b := ε ^ 2) fun i hi ↦ by
        rw [fgLowerCycle1_edgeWeight]; simp [(Finset.mem_filter.mp hi).2]]
      simp [card_filter_lt_m m hn1]
    rw [hsum_m, hmε, fgLowerCycle1_edgeWeight, fgLowerCycle1_edgeWeight, fgLowerCycle1_edgeWeight]
    simp; ring
  have hmax : Γ₁.maxEdgeWeight = 1 + Real.sqrt 2 := by
    apply le_antisymm
    · rw [WeightedCycle.maxEdgeWeight_le_iff]
      intro i
      rw [fgLowerCycle1_edgeWeight]
      split_ifs <;> nlinarith
    · have := Γ₁.edgeWeight_le_maxEdgeWeight ⟨m, by omega⟩
      rw [fgLowerCycle1_edgeWeight] at this; simpa using this
  rw [Γ₁.opt_eq_min, htot, hmax]
  rw [min_eq_right (by linarith)]; ring

private theorem opt_fgLowerCycle2 {m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmε : (m : ℝ) * ε ^ 2 = 1) :
    (fgLowerCycle2 m ε (le_of_lt hε0)).opt = 4 + 2 * Real.sqrt 2 + ε := by
  set Γ₂ := fgLowerCycle2 m ε (le_of_lt hε0)
  have hn2 : Γ₂.numVertices = m + 3 := rfl
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htot : Γ₂.totalWeight = 4 + 2 * Real.sqrt 2 + ε := by
    have htw : Γ₂.totalWeight = ∑ i : Fin Γ₂.numVertices, Γ₂.edgeWeight i := by
      rw [WeightedCycle.totalWeight_ofEdgeWeights]
      exact Finset.sum_congr rfl fun i _ ↦ (fgLowerCycle2_edgeWeight m ε (le_of_lt hε0) i).symm
    rw [htw, sum_fin_m_add_three m hn2]
    have hsum_m : ∑ i ∈ Finset.univ.filter (fun i : Fin Γ₂.numVertices ↦ i.val < m),
        Γ₂.edgeWeight i = (m : ℝ) * ε ^ 2 := by
      rw [Finset.sum_eq_card_nsmul (b := ε ^ 2) fun i hi ↦ by
        rw [fgLowerCycle2_edgeWeight]; simp [(Finset.mem_filter.mp hi).2]]
      simp [card_filter_lt_m m hn2]
    rw [hsum_m, hmε, fgLowerCycle2_edgeWeight, fgLowerCycle2_edgeWeight, fgLowerCycle2_edgeWeight]
    simp; ring
  have hmax : Γ₂.maxEdgeWeight = 2 + Real.sqrt 2 := by
    apply le_antisymm
    · rw [WeightedCycle.maxEdgeWeight_le_iff]
      intro i
      rw [fgLowerCycle2_edgeWeight]
      split_ifs <;> nlinarith
    · have := Γ₂.edgeWeight_le_maxEdgeWeight ⟨m + 1, by omega⟩
      rw [fgLowerCycle2_edgeWeight] at this; simpa using this
  rw [Γ₂.opt_eq_min, htot, hmax]
  rw [min_eq_left (by linarith)]

private theorem traceRelMoves_replicate_plus :
    ∀ t : ℕ, 1 ≤ t → traceRelMoves (List.replicate t Dir.plus) = ((t : ℤ), t, 0, true) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _
    cases t with
    | zero =>
      rw [List.replicate_one, traceRelMoves_cons_plus, traceRelMoves_nil]
      simp
    | succ t =>
      rw [List.replicate_succ, traceRelMoves_cons_plus, ih (by omega)]
      simp

private theorem fg_run_prefix_plus (det : DetCycleAlg) (hfg : det.IsForwardGreedy)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε)
    (Γ : WeightedCycle) (hn : Γ.numVertices = m + 3) (hstart : Γ.start = ⟨0, by omega⟩)
    (he_lt : ∀ (j : ℕ) (hj : j < m), Γ.edgeWeight ⟨j, by omega⟩ = ε ^ 2)
    (he_last : Γ.edgeWeight ⟨m + 2, by omega⟩ = ε)
    (hact0 : det.actionAt (fgCycle0 ε hε0) 0 = .stepPlus) :
    ∀ (t : ℕ) (htm : t ≤ m), 1 ≤ t →
      ExecState.run det.decide Γ t =
        ⟨⟨t, by omega⟩, t, 0, List.replicate t Dir.plus, false⟩ := by
  have hact0_dec : det.decide (ExecState.localView (fgCycle0 ε hε0)
      (ExecState.init (fgCycle0 ε hε0))) (ExecState.init (fgCycle0 ε hε0)).pastMoves =
      .stepPlus := by
    rw [DetCycleAlg.actionAt_eq, ExecState.run_zero, ExecState.init_halted] at hact0
    simpa using hact0
  have hn0 : (fgCycle0 ε hε0).numVertices = 3 := rfl
  have hview0 : ExecState.localView Γ (ExecState.init Γ) =
      ExecState.localView (fgCycle0 ε hε0) (ExecState.init (fgCycle0 ε hε0)) := by
    rw [ExecState.localView_of_lt Γ _ (by
        simp only [ExecState.init_plusExp, ExecState.init_minusExp]; omega),
      ExecState.localView_of_lt (fgCycle0 ε hε0) _ (by
        simp only [ExecState.init_plusExp, ExecState.init_minusExp]; omega)]
    have h0 : Γ.edgeWeight (Fin.ofNat Γ.numVertices 0) = ε ^ 2 := by
      have : Fin.ofNat Γ.numVertices 0 = ⟨0, by omega⟩ := Fin.ext (by simp)
      rw [this]; exact he_lt 0 (by omega)
    have hlast : Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - 0)) = ε := by
      have : Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - 0) = ⟨m + 2, by omega⟩ :=
        Fin.ext (by
          change (Γ.numVertices - 1 - 0) % Γ.numVertices = m + 2
          rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [this]; exact he_last
    have h0' : (fgCycle0 ε hε0).edgeWeight (Fin.ofNat (fgCycle0 ε hε0).numVertices 0) = ε ^ 2 :=
      (fgCycle0_weights ε hε0).1
    have h2' : (fgCycle0 ε hε0).edgeWeight
        (Fin.ofNat (fgCycle0 ε hε0).numVertices ((fgCycle0 ε hε0).numVertices - 1 - 0)) = ε :=
      (fgCycle0_weights ε hε0).2.2
    simp only [ExecState.init_plusExp, ExecState.init_minusExp, ExecState.init_cur, sub_self,
      List.range_zero, List.map_nil, h0, hlast, h0', h2']
    congr 1
    simp only [hn, hn0]
    simp
  intro t
  induction t with
  | zero => intro _ h1; omega
  | succ t ih =>
    intro htm _
    cases t with
    | zero =>
      have hactΓ : det.decide (ExecState.localView Γ (ExecState.init Γ))
          (ExecState.init Γ).pastMoves = .stepPlus := by
        rw [hview0, ExecState.init_pastMoves]
        simpa [ExecState.init_pastMoves] using hact0_dec
      rw [ExecState.run_succ, ExecState.run_zero,
        ExecState.step_of_stepPlus _ _ (ExecState.init_halted Γ) hactΓ]
      refine ExecState.ext ?_ ?_ (by simp) (by simp) (by simp)
      · apply Fin.ext
        rw [ExecState.init_cur]
        change (Γ.start.val + 1 % Γ.numVertices) % Γ.numVertices = 1
        rw [hstart]; dsimp only
        rw [Nat.mod_eq_of_lt (a := 1) (by omega), zero_add, Nat.mod_eq_of_lt (by omega)]
      · simp only [ExecState.init_plusExp, ExecState.init_minusExp, ExecState.init_cur]
        have hcond : 0 + 0 + 1 < Γ.numVertices ∧
            Γ.start = Γ.start + Fin.ofNat Γ.numVertices 0 := by
          refine ⟨by omega, ?_⟩
          have : Fin.ofNat Γ.numVertices 0 = 0 := Fin.ext (by simp)
          rw [this, add_zero]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    | succ t =>
      have hprev := ih (by omega) (by omega)
      set st := ExecState.run det.decide Γ (t + 1)
      have hst_eq : st = ⟨⟨t + 1, by omega⟩, t + 1, 0, List.replicate (t + 1) Dir.plus, false⟩ :=
        hprev
      have hlt_n : st.plusExp + st.minusExp + 1 < Γ.numVertices := by
        rw [hst_eq]; dsimp only; omega
      have hview : ExecState.localView Γ st =
          LocalView.exploring
            (List.replicate (t + 1) (ε ^ 2))
            []
            (ε ^ 2)
            ε
            (decide (t + 1 + 0 + 2 = Γ.numVertices))
            ((t + 1 : ℕ) : ℤ) := by
        rw [ExecState.localView_of_lt Γ st hlt_n, hst_eq]
        dsimp only
        have hplusW :
            (List.range (t + 1)).map (fun j ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices j)) =
            List.replicate (t + 1) (ε ^ 2) := by
          apply List.ext_getElem
          · simp
          · intro j hj1 _
            simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
            have hjlt : j < t + 1 := by simpa using hj1
            have hfin : Fin.ofNat Γ.numVertices j = ⟨j, by omega⟩ :=
              Fin.ext (by change j % Γ.numVertices = j; exact Nat.mod_eq_of_lt (by omega))
            rw [hfin]; exact he_lt j (by omega)
        have hplusB : Γ.edgeWeight (Fin.ofNat Γ.numVertices (t + 1)) = ε ^ 2 := by
          have hfin : Fin.ofNat Γ.numVertices (t + 1) = ⟨t + 1, by omega⟩ :=
            Fin.ext (by
              change (t + 1) % Γ.numVertices = t + 1; exact Nat.mod_eq_of_lt (by omega))
          rw [hfin]; exact he_lt (t + 1) (by omega)
        have hminusB : Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - 0)) = ε := by
          have hfin : Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - 0) = ⟨m + 2, by omega⟩ :=
            Fin.ext (by
              change (Γ.numVertices - 1 - 0) % Γ.numVertices = m + 2
              rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hfin]; exact he_last
        have hoff : ((⟨t + 1, by omega⟩ : Fin Γ.numVertices) - Γ.start).val = t + 1 := by
          have : (⟨t + 1, by omega⟩ : Fin Γ.numVertices) - Γ.start = ⟨t + 1, by omega⟩ := by
            rw [hstart]; exact sub_zero _
          rw [this]
        rw [hplusW, hplusB, hminusB, hoff]
        simp
      have hfresh : isFreshDiscovery st.pastMoves = true := by
        rw [hst_eq, isFreshDiscovery_eq, traceRelMoves_replicate_plus (t + 1) (by omega)]
      have hsum_plusW : (List.replicate (t + 1) (ε ^ 2)).sum = ((t + 1 : ℕ) : ℝ) * ε ^ 2 := by
        simp [List.sum_replicate, nsmul_eq_mul]
      have hact : det.decide (ExecState.localView Γ st) st.pastMoves = .stepPlus := by
        rw [hview]
        have hfg' := (DetCycleAlg.isForwardGreedy_iff det).mp hfg
          (List.replicate (t + 1) (ε ^ 2)) [] (ε ^ 2) ε
          (decide (t + 1 + 0 + 2 = Γ.numVertices)) ((t + 1 : ℕ) : ℤ) st.pastMoves
          hfresh (by rw [hsum_plusW]; positivity) (by simp) (sq_nonneg ε) hε0
        refine hfg'.1 (by simp) (by simp) ?_
        rw [hsum_plusW]
        have ht1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 1)
        have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
        simp only [List.sum_nil, zero_add]
        nlinarith
      rw [ExecState.run_succ]
      change ExecState.step det.decide Γ st = _
      have hhf : st.halted = false := by rw [hst_eq]
      rw [ExecState.step_of_stepPlus _ _ hhf hact, hst_eq]
      dsimp only
      refine ExecState.ext ?_ ?_ rfl ?_ rfl
      · apply Fin.ext
        change ((t + 1) + 1 % Γ.numVertices) % Γ.numVertices = t + 2
        rw [Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt (by omega)]
      · have hcond : t + 1 + 0 + 1 < Γ.numVertices ∧
            (⟨t + 1, by omega⟩ : Fin Γ.numVertices) =
              Γ.start + Fin.ofNat Γ.numVertices (t + 1) := by
          refine ⟨by omega, ?_⟩
          apply Fin.ext
          rw [hstart]
          change t + 1 = (0 + (t + 1) % Γ.numVertices) % Γ.numVertices
          rw [zero_add, Nat.mod_eq_of_lt (a := t + 1) (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      · simp [List.replicate_succ]

private theorem fg_stepMinus_cost_ge_eps (det : DetCycleAlg) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hact0 : det.actionAt (fgCycle0 ε hε0) 0 = .stepMinus) :
    ε ≤ det.cost (fgCycle0 ε hε0) := by
  set Γ₀ := fgCycle0 ε hε0
  have hn0 : Γ₀.numVertices = 3 := rfl
  have hdec : det.decide (ExecState.localView Γ₀ (ExecState.init Γ₀))
      (ExecState.init Γ₀).pastMoves = .stepMinus := by
    rw [DetCycleAlg.actionAt_eq, ExecState.run_zero, ExecState.init_halted] at hact0
    simpa using hact0
  have h1le : 1 ≤ det.stopTime Γ₀ := by
    refine le_stopTime_of_lt_numVertices det Γ₀ fun j hj ↦ ?_
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [ExecState.run_zero, ExecState.init_plusExp, ExecState.init_minusExp]; omega
  have hpm1 : (ExecState.run det.decide Γ₀ 1).pastMoves = [.minus] := by
    rw [ExecState.run_succ, ExecState.run_zero,
      ExecState.step_of_stepMinus _ _ (ExecState.init_halted Γ₀) hdec]
    simp
  have hc2_pre : 1 ≤ walkEdgeCount Γ₀
      (ExecState.walkOfMoves Γ₀ (ExecState.run det.decide Γ₀ 1).pastMoves)
      ⟨2, by omega⟩ := by
    rw [hpm1, walkEdgeCount_walkOfMoves_cons_minus]
    have hce : s(ExecState.endVert Γ₀ [], ExecState.endVert Γ₀ [] - 1) =
        Γ₀.cycleEdge ⟨2, by omega⟩ := by
      rw [ExecState.endVert_nil, Γ₀.cycleEdge_eq, Sym2.eq_swap]
      have hs0 : Γ₀.start = ⟨0, by omega⟩ := rfl
      have h0sub : (⟨0, by omega⟩ : Fin Γ₀.numVertices) - 1 = ⟨2, by omega⟩ := by
        apply Fin.ext; rw [fin_val_sub_one_eq (by omega)]; simp [hn0]
      have h2add : (⟨2, by omega⟩ : Fin Γ₀.numVertices) + 1 = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [fin_val_add_one_eq]; simp [hn0]
      have h02 : (⟨0, by omega⟩ : Fin Γ₀.numVertices) + ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
        apply Fin.ext; change (0 + 2) % Γ₀.numVertices = 2; simp [hn0]
      rw [hs0, h0sub, h02, h2add]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hce h]; omega
  obtain ⟨suf, hsuf, _⟩ := det_walk_split det Γ₀ h1le
  have hc2 : 1 ≤ walkEdgeCount Γ₀ (det.walk Γ₀) ⟨2, by omega⟩ := by
    rw [hsuf]; omega
  rw [det_cost_eq_sum_walkEdgeCount, sum_fin_three hn0,
    (fgCycle0_weights ε hε0).1, (fgCycle0_weights ε hε0).2.1, (fgCycle0_weights ε hε0).2.2]
  have hc2r : (1 : ℝ) ≤ (walkEdgeCount Γ₀ (det.walk Γ₀) ⟨2, by omega⟩ : ℝ) := by
    exact_mod_cast hc2
  have hnn0 : 0 ≤ (walkEdgeCount Γ₀ (det.walk Γ₀) ⟨0, by omega⟩ : ℝ) * ε ^ 2 := by
    positivity
  nlinarith

private theorem fg_start_plus_prob_ge (alg : RandCycleAlg.{u})
    (hcomp2 : alg.IsCompetitive 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let S : Set alg.Ω := { ω | (alg.det ω).actionAt (fgCycle0 ε (le_of_lt hε0)) 0 = .stepPlus }
    ENNReal.ofReal (1 - 4 * ε) ≤ alg.measure S := by
  dsimp only
  let _ := alg.instMeasurableSpace
  let _ := alg.instIsProbabilityMeasure
  set Γ₀ := fgCycle0 ε (le_of_lt hε0)
  set S : Set alg.Ω := { ω | (alg.det ω).actionAt Γ₀ 0 = .stepPlus }
  have hS_meas : MeasurableSet S :=
    (alg.measurable_step Γ₀ 0) (measurableSet_singleton Action.stepPlus)
  have hSc_cost : ∀ ω ∈ Sᶜ, ε ≤ (alg.det ω).cost Γ₀ := by
    intro ω hω
    have hne_stop := actionAt_zero_ne_stop (alg.det ω) Γ₀
    have hne_plus : (alg.det ω).actionAt Γ₀ 0 ≠ .stepPlus := hω
    cases h : (alg.det ω).actionAt Γ₀ 0 with
    | stop => exact absurd h hne_stop
    | stepPlus => exact absurd h hne_plus
    | stepMinus => exact fg_stepMinus_cost_ge_eps (alg.det ω) (le_of_lt hε0) h
  have hbound : ENNReal.ofReal ε * alg.measure Sᶜ ≤ ENNReal.ofReal (4 * ε ^ 2) := by
    calc ENNReal.ofReal ε * alg.measure Sᶜ
        = ∫⁻ _ in Sᶜ, ENNReal.ofReal ε ∂alg.measure := by
          rw [MeasureTheory.setLIntegral_const]
      _ ≤ ∫⁻ ω in Sᶜ, ENNReal.ofReal ((alg.det ω).cost Γ₀) ∂alg.measure :=
          MeasureTheory.setLIntegral_mono' hS_meas.compl fun ω hω ↦
            ENNReal.ofReal_le_ofReal (hSc_cost ω hω)
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((alg.det ω).cost Γ₀) ∂alg.measure :=
          MeasureTheory.setLIntegral_le_lintegral _ _
      _ = alg.expectedCost Γ₀ := (alg.expectedCost_eq_lintegral Γ₀).symm
      _ ≤ ENNReal.ofReal (2 * Γ₀.opt) := (RandCycleAlg.isCompetitive_iff alg 2).mp hcomp2 Γ₀
      _ = ENNReal.ofReal (4 * ε ^ 2) := by rw [opt_fgCycle0 hε0 hε1]; ring_nf
  have hSc_le : alg.measure Sᶜ ≤ ENNReal.ofReal (4 * ε) := by
    have hne0 : ENNReal.ofReal ε ≠ 0 := by positivity
    have hnetop : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul : ENNReal.ofReal ε * alg.measure Sᶜ ≤
        ENNReal.ofReal ε * ENNReal.ofReal (4 * ε) := by
      rw [← ENNReal.ofReal_mul (le_of_lt hε0)]
      have : ε * (4 * ε) = 4 * ε ^ 2 := by ring
      rw [this]; exact hbound
    exact (ENNReal.mul_le_mul_iff_right hne0 hnetop).mp hmul
  have hcompl : alg.measure S + alg.measure Sᶜ = 1 := by
    rw [MeasureTheory.measure_add_measure_compl hS_meas, MeasureTheory.measure_univ]
  by_cases h4 : 1 - 4 * ε ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr h4]; exact zero_le
  · push Not at h4
    have hsum : ENNReal.ofReal (1 - 4 * ε) + ENNReal.ofReal (4 * ε) = 1 := by
      rw [← ENNReal.ofReal_add (le_of_lt h4) (by linarith)]
      have : 1 - 4 * ε + 4 * ε = 1 := by ring
      rw [this, ENNReal.ofReal_one]
    have hadd : ENNReal.ofReal (1 - 4 * ε) + alg.measure Sᶜ ≤
        alg.measure S + alg.measure Sᶜ := by
      rw [hcompl, ← hsum]
      exact add_le_add_right hSc_le _
    exact (ENNReal.add_le_add_iff_right (MeasureTheory.measure_ne_top _ _)).mp hadd

/-- **Claim `cl:v-visited-before-u`** (Section 4 of `arXiv:2607.11203`): if `alg` is a
forward-greedy randomized algorithm with competitive ratio at most `2`, then for any `0 < ε < 1`
and `m ≥ 1` with `m · ε² = 1`, on both `Γ₁(m, ε)` and `Γ₂(m, ε)`, vertex `vᵢ` (`⟨m, _⟩`) is
visited strictly before vertex `uᵢ` (`⟨m + 2, _⟩`) with probability at least `1 - 4ε`. -/
theorem prob_v_visited_before_u (alg : RandCycleAlg.{u})
    (hfg : alg.IsForwardGreedy) (hcomp2 : alg.IsCompetitive 2)
    {m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hmε : (m : ℝ) * ε ^ 2 = 1) :
    let Γ₁ := fgLowerCycle1 m ε (le_of_lt hε0)
    let Γ₂ := fgLowerCycle2 m ε (le_of_lt hε0)
    ENNReal.ofReal (1 - 4 * ε) ≤
      alg.measure { ω | visitsBefore (alg.det ω) Γ₁
        ⟨m, by change m < m + 3; omega⟩ ⟨m + 2, by change m + 2 < m + 3; omega⟩ } ∧
    ENNReal.ofReal (1 - 4 * ε) ≤
      alg.measure { ω | visitsBefore (alg.det ω) Γ₂
        ⟨m, by change m < m + 3; omega⟩ ⟨m + 2, by change m + 2 < m + 3; omega⟩ } := by
  dsimp only
  have hm : 1 ≤ m := by
    by_contra h; push Not at h
    have hm0 : m = 0 := by omega
    subst hm0; simp at hmε
  have hS := fg_start_plus_prob_ge alg hcomp2 hε0 hε1
  dsimp only at hS
  have hsub : ∀ (Γ : WeightedCycle) (hn : Γ.numVertices = m + 3)
      (hstart : Γ.start = ⟨0, by omega⟩)
      (he_lt : ∀ (j : ℕ) (hj : j < m), Γ.edgeWeight ⟨j, by omega⟩ = ε ^ 2)
      (he_last : Γ.edgeWeight ⟨m + 2, by omega⟩ = ε),
      { ω | (alg.det ω).actionAt (fgCycle0 ε (le_of_lt hε0)) 0 = .stepPlus } ⊆
        { ω | visitsBefore (alg.det ω) Γ ⟨m, by omega⟩ ⟨m + 2, by omega⟩ } := by
    intro Γ hn hstart he_lt he_last ω hω
    have hrun := fg_run_prefix_plus (alg.det ω) ((RandCycleAlg.isForwardGreedy_iff alg).mp hfg ω)
      hm (le_of_lt hε0) Γ hn hstart he_lt he_last hω
    have hm_le : m ≤ (alg.det ω).stopTime Γ := by
      refine le_stopTime_of_lt_numVertices (alg.det ω) Γ fun j hj ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0
        simp only [ExecState.run_zero, ExecState.init_plusExp, ExecState.init_minusExp]; omega
      · rw [hrun j (by omega) (by omega)]; dsimp only; omega
    refine ⟨m, hm_le, ?_, fun j hj ↦ ?_⟩
    · rw [hrun m le_rfl hm]
    · by_cases hj0 : j = 0
      · subst hj0
        rw [ExecState.run_zero, ExecState.init_cur, hstart]
        intro h; have := congrArg Fin.val h; simp at this
      · rw [hrun j hj (by omega)]; dsimp only
        intro h; have := congrArg Fin.val h; simp at this; omega
  constructor
  · refine le_trans hS (MeasureTheory.measure_mono
      (hsub (fgLowerCycle1 m ε (le_of_lt hε0)) rfl rfl
        (fun j hj ↦ by rw [fgLowerCycle1_edgeWeight]; simp [hj])
        (by rw [fgLowerCycle1_edgeWeight]; simp)))
  · refine le_trans hS (MeasureTheory.measure_mono
      (hsub (fgLowerCycle2 m ε (le_of_lt hε0)) rfl rfl
        (fun j hj ↦ by rw [fgLowerCycle2_edgeWeight]; simp [hj])
        (by rw [fgLowerCycle2_edgeWeight]; simp)))

/-- Deterministic cost split at step `m` on `Γ₁(m, ε)` and `Γ₂(m, ε)` for a forward-greedy
algorithm that starts with `.stepPlus` on `Γ₀(ε)`. -/
private theorem fg_det_split_bounds (det : DetCycleAlg) (hfg : det.IsForwardGreedy)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hmε : (m : ℝ) * ε ^ 2 = 1)
    (hact0 : det.actionAt (fgCycle0 ε (le_of_lt hε0)) 0 = .stepPlus) :
    let Γ₁ := fgLowerCycle1 m ε (le_of_lt hε0)
    let Γ₂ := fgLowerCycle2 m ε (le_of_lt hε0)
    ((∃ k, (∀ j < k, (ExecState.run det.decide Γ₁ j).plusExp +
        (ExecState.run det.decide Γ₁ j).minusExp ≤ m) ∧
      (ExecState.run det.decide Γ₁ k).plusExp = m + 1) →
        2 + Real.sqrt 2 + ε ≤ det.cost Γ₁) ∧
    (¬ (∃ k, (∀ j < k, (ExecState.run det.decide Γ₁ j).plusExp +
        (ExecState.run det.decide Γ₁ j).minusExp ≤ m) ∧
      (ExecState.run det.decide Γ₁ k).plusExp = m + 1) →
        6 + 2 * Real.sqrt 2 + ε ≤ det.cost Γ₂) := by
  dsimp only
  set Γ₁ := fgLowerCycle1 m ε (le_of_lt hε0)
  set Γ₂ := fgLowerCycle2 m ε (le_of_lt hε0)
  have hn1 : Γ₁.numVertices = m + 3 := rfl
  have hn2 : Γ₂.numVertices = m + 3 := rfl
  have hs1 : Γ₁.start = ⟨0, by omega⟩ := rfl
  have hs2 : Γ₂.start = ⟨0, by omega⟩ := rfl
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrun1 := fg_run_prefix_plus det hfg hm (le_of_lt hε0) Γ₁ hn1 hs1
    (fun j hj ↦ by rw [fgLowerCycle1_edgeWeight]; simp [hj])
    (by rw [fgLowerCycle1_edgeWeight]; simp) hact0
  have hrun2 := fg_run_prefix_plus det hfg hm (le_of_lt hε0) Γ₂ hn2 hs2
    (fun j hj ↦ by rw [fgLowerCycle2_edgeWeight]; simp [hj])
    (by rw [fgLowerCycle2_edgeWeight]; simp) hact0
  have hex : ∃ k : ℕ, m + 1 ≤ (ExecState.run det.decide Γ₁ k).plusExp +
      (ExecState.run det.decide Γ₁ k).minusExp := by
    refine ⟨det.stopTime Γ₁, ?_⟩
    have hv := (det.finalState_valid Γ₁).1
    rw [DetCycleAlg.finalState_eq] at hv
    omega
  let kStar := Nat.find hex
  have hkStar_spec : m + 1 ≤ (ExecState.run det.decide Γ₁ kStar).plusExp +
      (ExecState.run det.decide Γ₁ kStar).minusExp := Nat.find_spec hex
  have hkStar_gt_m : m < kStar := by
    by_contra hle; push Not at hle
    by_cases hk0 : kStar = 0
    · rw [hk0] at hkStar_spec; simp at hkStar_spec
    · rw [hrun1 kStar hle (by omega)] at hkStar_spec; dsimp only at hkStar_spec; omega
  let k0 := kStar - 1
  have hk0_eq : kStar = k0 + 1 := by omega
  have hle_k0 : ∀ j ≤ k0, (ExecState.run det.decide Γ₁ j).plusExp +
      (ExecState.run det.decide Γ₁ j).minusExp ≤ m := by
    intro j hj
    have hnot : ¬ m + 1 ≤ (ExecState.run det.decide Γ₁ j).plusExp +
        (ExecState.run det.decide Γ₁ j).minusExp := Nat.find_min hex (by omega)
    omega
  have hbounds : ∀ j ≤ k0, (ExecState.run det.decide Γ₁ j).plusExp ≤ m ∧
      (ExecState.run det.decide Γ₁ j).minusExp = 0 := by
    intro j hj
    have hsum := hle_k0 j hj
    by_cases hjm : j ≤ m
    · by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [hrun1 j hjm (by omega)]; dsimp only; omega
    · have hmono := plusExp_mono_run det.decide Γ₁ (j := m) (k := j) (by omega)
      rw [hrun1 m le_rfl hm] at hmono; dsimp only at hmono; omega
  have hk0_vals : (ExecState.run det.decide Γ₁ k0).plusExp = m ∧
      (ExecState.run det.decide Γ₁ k0).minusExp = 0 := by
    have hsum := hle_k0 k0 le_rfl
    have hmono := plusExp_mono_run det.decide Γ₁ (j := m) (k := k0) (by omega)
    rw [hrun1 m le_rfl hm] at hmono; dsimp only at hmono; omega
  have hsame : ∀ j ≤ kStar,
      SameExec (ExecState.run det.decide Γ₁ j) (ExecState.run det.decide Γ₂ j) := by
    intro j hj
    refine sameExec_run_of_agree det.decide (Γ₁ := Γ₁) (Γ₂ := Γ₂) (r := m) (l := 0)
      rfl (by omega) ?_ ?_ j ?_
    · intro idx hidx
      have hfin1 : Fin.ofNat Γ₁.numVertices idx = ⟨idx, by omega⟩ :=
        Fin.ext (by change idx % Γ₁.numVertices = idx; exact Nat.mod_eq_of_lt (by omega))
      have hfin2 : Fin.ofNat Γ₂.numVertices idx = ⟨idx, by omega⟩ :=
        Fin.ext (by change idx % Γ₂.numVertices = idx; exact Nat.mod_eq_of_lt (by omega))
      rw [hfin1, hfin2, fgLowerCycle1_edgeWeight, fgLowerCycle2_edgeWeight]
      by_cases hlt : idx < m
      · simp [hlt]
      · have heq : idx = m := by omega
        subst heq; simp
    · intro idx hidx
      have hi0 : idx = 0 := by omega
      subst hi0
      have hfin1 : Fin.ofNat Γ₁.numVertices (Γ₁.numVertices - 1 - 0) = ⟨m + 2, by omega⟩ :=
        Fin.ext (by
          change (Γ₁.numVertices - 1 - 0) % Γ₁.numVertices = m + 2
          rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hfin2 : Fin.ofNat Γ₂.numVertices (Γ₂.numVertices - 1 - 0) = ⟨m + 2, by omega⟩ :=
        Fin.ext (by
          change (Γ₂.numVertices - 1 - 0) % Γ₂.numVertices = m + 2
          rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [hfin1, hfin2, fgLowerCycle1_edgeWeight, fgLowerCycle2_edgeWeight]; simp
    · intro j' hj'
      exact ⟨(hbounds j' (by omega)).1, le_of_eq (hbounds j' (by omega)).2⟩
  have hkStar_le1 : kStar ≤ det.stopTime Γ₁ := by
    refine le_stopTime_of_lt_numVertices det Γ₁ fun j hj ↦ ?_
    have := hle_k0 j (by omega); omega
  have hkStar_le2 : kStar ≤ det.stopTime Γ₂ := by
    refine le_stopTime_of_lt_numVertices det Γ₂ fun j hj ↦ ?_
    have hs := (sameExec_iff _ _).mp (hsame j (by omega))
    have := hle_k0 j (by omega); omega
  have hstep_eq : ExecState.run det.decide Γ₁ kStar =
      ExecState.step det.decide Γ₁ (ExecState.run det.decide Γ₁ k0) := by
    rw [hk0_eq, ExecState.run_succ]
  have hhf : (ExecState.run det.decide Γ₁ k0).halted = false :=
    halted_false_of_lt_numVertices det Γ₁ (by omega)
  have hdir_iff : (∃ k, (∀ j < k, (ExecState.run det.decide Γ₁ j).plusExp +
        (ExecState.run det.decide Γ₁ j).minusExp ≤ m) ∧
      (ExecState.run det.decide Γ₁ k).plusExp = m + 1) ↔
      (ExecState.run det.decide Γ₁ kStar).plusExp = m + 1 := by
    constructor
    · rintro ⟨k, hlt_k, hpk⟩
      have hge_k : kStar ≤ k := Nat.find_min' hex (by omega)
      have hle_k : k ≤ kStar := by
        by_contra hgt; push Not at hgt
        have := hlt_k kStar hgt; omega
      have heq : k = kStar := le_antisymm hle_k hge_k
      exact heq ▸ hpk
    · intro hp
      exact ⟨kStar, fun j hj ↦ hle_k0 j (by omega), hp⟩
  rw [hdir_iff]
  constructor
  · intro hp_succ
    have hpre_lt : ∀ (j : ℕ) (hj : j < m), 1 ≤ walkEdgeCount Γ₁
        (ExecState.walkOfMoves Γ₁ (ExecState.run det.decide Γ₁ m).pastMoves) ⟨j, by omega⟩ := by
      have hrep_cnt : ∀ (t : ℕ) (htm : t ≤ m) (j : ℕ) (hjt : j < t), 1 ≤ walkEdgeCount Γ₁
          (ExecState.walkOfMoves Γ₁ (List.replicate t Dir.plus)) ⟨j, by omega⟩ := by
        intro t
        induction t with
        | zero => intro _ j hj; omega
        | succ t ih =>
          intro htm j hj
          rw [List.replicate_succ, walkEdgeCount_walkOfMoves_cons_plus]
          by_cases hjt : j < t
          · have := ih (by omega) j hjt; omega
          · have hjeq : j = t := by omega
            have hend_rep : ExecState.endVert Γ₁ (List.replicate t Dir.plus) = ⟨t, by omega⟩ := by
              by_cases ht0 : t = 0
              · subst ht0; rw [List.replicate_zero, ExecState.endVert_nil]; exact hs1
              · have := ExecState.cur_eq_endVert_run det.decide Γ₁ t
                rw [hrun1 t (by omega) (by omega)] at this
                exact this.symm
            have hce : s(ExecState.endVert Γ₁ (List.replicate t Dir.plus),
                ExecState.endVert Γ₁ (List.replicate t Dir.plus) + 1) =
                Γ₁.cycleEdge ⟨j, by omega⟩ := by
              rw [hend_rep, Γ₁.cycleEdge_eq, hs1]
              have h0add : (⟨0, by omega⟩ : Fin Γ₁.numVertices) + ⟨j, by omega⟩ =
                  ⟨t, by omega⟩ := by
                apply Fin.ext
                change (0 + j) % Γ₁.numVertices = t
                rw [zero_add, Nat.mod_eq_of_lt (by omega), hjeq]
              rw [h0add]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hce h]; omega
      intro j hj
      rw [hrun1 m le_rfl hm]
      exact hrep_cnt m le_rfl j hj
    have hc_lt_m : ∀ (j : ℕ) (hj : j < m), 1 ≤ walkEdgeCount Γ₁ (det.walk Γ₁) ⟨j, by omega⟩ := by
      obtain ⟨suf_m, hsuf_m, _⟩ :=
        det_walk_split det Γ₁ (le_trans (le_of_lt hkStar_gt_m) hkStar_le1)
      intro j hj
      rw [hsuf_m]; have := hpre_lt j hj; omega
    have hcm : 1 ≤ walkEdgeCount Γ₁ (det.walk Γ₁) ⟨m, by omega⟩ := by
      cases hact : det.decide (ExecState.localView Γ₁ (ExecState.run det.decide Γ₁ k0))
          (ExecState.run det.decide Γ₁ k0).pastMoves with
      | stop =>
        rw [hstep_eq, ExecState.step_of_stop _ _ hhf hact] at hp_succ
        dsimp only at hp_succ; omega
      | stepMinus =>
        rw [hstep_eq, ExecState.step_of_stepMinus _ _ hhf hact] at hp_succ
        dsimp only at hp_succ; omega
      | stepPlus =>
        rw [hstep_eq, ExecState.step_of_stepPlus _ _ hhf hact] at hp_succ
        dsimp only at hp_succ
        have hcurm : (ExecState.run det.decide Γ₁ k0).cur = ⟨m, by omega⟩ := by
          split_ifs at hp_succ with hc
          · rw [hc.2, hk0_vals.1, hs1]
            apply Fin.ext
            change (0 + m % Γ₁.numVertices) % Γ₁.numVertices = m
            rw [zero_add, Nat.mod_eq_of_lt (a := m) (by omega), Nat.mod_eq_of_lt (by omega)]
          · omega
        have hpm : (ExecState.run det.decide Γ₁ kStar).pastMoves =
            .plus :: (ExecState.run det.decide Γ₁ k0).pastMoves := by
          rw [hstep_eq, ExecState.step_of_stepPlus _ _ hhf hact]
        have hend : ExecState.endVert Γ₁ (ExecState.run det.decide Γ₁ k0).pastMoves =
            ⟨m, by omega⟩ :=
          (ExecState.cur_eq_endVert_run det.decide Γ₁ k0).symm.trans hcurm
        have hcm_pre : 1 ≤ walkEdgeCount Γ₁
            (ExecState.walkOfMoves Γ₁ (ExecState.run det.decide Γ₁ kStar).pastMoves)
            ⟨m, by omega⟩ := by
          rw [hpm, walkEdgeCount_walkOfMoves_cons_plus]
          have hce : s(ExecState.endVert Γ₁ (ExecState.run det.decide Γ₁ k0).pastMoves,
              ExecState.endVert Γ₁ (ExecState.run det.decide Γ₁ k0).pastMoves + 1) =
              Γ₁.cycleEdge ⟨m, by omega⟩ := by
            rw [hend, Γ₁.cycleEdge_eq, hs1]
            have h0add : (⟨0, by omega⟩ : Fin Γ₁.numVertices) + ⟨m, by omega⟩ =
                ⟨m, by omega⟩ := by
              apply Fin.ext; change (0 + m) % Γ₁.numVertices = m
              rw [zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [h0add]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hce h]; omega
        obtain ⟨suf, hsuf, _⟩ := det_walk_split det Γ₁ hkStar_le1
        rw [hsuf]; omega
    have hcm_last : 2 ≤ walkEdgeCount Γ₁ (det.walk Γ₁) ⟨m, by omega⟩ +
        walkEdgeCount Γ₁ (det.walk Γ₁) ⟨m + 2, by omega⟩ := by
      let P : Fin Γ₁.numVertices → Bool := fun v ↦ decide (m + 1 ≤ v.val)
      have h0 : P Γ₁.start = false := by rw [hs1]; simp [P]
      have hm1 : P ⟨m + 1, by omega⟩ = true := by simp [P]
      have hsupp : ⟨m + 1, by omega⟩ ∈ (det.walk Γ₁).support :=
        (WeightedCycle.isSpanningClosedWalk_iff Γ₁).mp (det.isSpanningClosedWalk_walk Γ₁)
          ⟨m + 1, by omega⟩
      have hge := walkCutCrossings_ge_two_of_mem_support P (det.walk Γ₁) h0 h0 hsupp hm1
      rw [walkCutCrossings_eq_sum] at hge
      have hfilt : Finset.univ.filter
          (fun i : Fin Γ₁.numVertices ↦ (P (Γ₁.start + i) != P (Γ₁.start + i + 1)) = true) =
          ({⟨m, by omega⟩, ⟨m + 2, by omega⟩} : Finset (Fin Γ₁.numVertices)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, P, Fin.ext_iff]
        have hi := i.isLt
        have hsi : (Γ₁.start + i).val = i.val := by
          rw [hs1]; change (0 + i.val) % Γ₁.numVertices = i.val; simp [Nat.mod_eq_of_lt hi]
        have hsi1 : (Γ₁.start + i + 1).val = (i.val + 1) % Γ₁.numVertices := by
          rw [hs1]
          change ((0 + i.val) % Γ₁.numVertices + 1 % Γ₁.numVertices) % Γ₁.numVertices = _
          simp [Nat.add_mod]
        simp only [hsi, hsi1]
        by_cases h1 : i.val < m
        · have : (i.val + 1) % Γ₁.numVertices = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [this]
          simp [show ¬ m + 1 ≤ i.val by omega, show ¬ m + 1 ≤ i.val + 1 by omega]; omega
        · by_cases h2 : i.val = m
          · have : (i.val + 1) % Γ₁.numVertices = m + 1 := by
              rw [h2]; exact Nat.mod_eq_of_lt (by omega)
            rw [this, h2]; simp
          · by_cases h3 : i.val = m + 1
            · have : (i.val + 1) % Γ₁.numVertices = m + 2 := by
                rw [h3]; exact Nat.mod_eq_of_lt (by omega)
              rw [this, h3]; simp
            · have h4 : i.val = m + 2 := by omega
              have : (i.val + 1) % Γ₁.numVertices = 0 := by
                rw [h4, hn1]; exact Nat.mod_self (m + 3)
              rw [this, h4]; simp
      rw [hfilt, Finset.sum_pair (by simp [Fin.ext_iff])] at hge
      exact hge
    rw [det_cost_eq_sum_walkEdgeCount, sum_fin_m_add_three m hn1]
    have hsum_m : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin Γ₁.numVertices ↦ i.val < m),
        (walkEdgeCount Γ₁ (det.walk Γ₁) i : ℝ) * Γ₁.edgeWeight i := by
      have hge_each : ∑ _i ∈ Finset.univ.filter (fun i : Fin Γ₁.numVertices ↦ i.val < m), ε ^ 2 ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin Γ₁.numVertices ↦ i.val < m),
            (walkEdgeCount Γ₁ (det.walk Γ₁) i : ℝ) * Γ₁.edgeWeight i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hlt : i.val < m := (Finset.mem_filter.mp hi).2
        rw [fgLowerCycle1_edgeWeight]; simp only [hlt, ↓reduceIte]
        have hc : (1 : ℝ) ≤ (walkEdgeCount Γ₁ (det.walk Γ₁) i : ℝ) := by
          exact_mod_cast hc_lt_m i.val hlt
        nlinarith [sq_nonneg ε]
      simpa [card_filter_lt_m m hn1, hmε] using hge_each
    have hwm : Γ₁.edgeWeight ⟨m, by omega⟩ = 1 + Real.sqrt 2 := by
      rw [fgLowerCycle1_edgeWeight]; simp
    have hwm1 : Γ₁.edgeWeight ⟨m + 1, by omega⟩ = 0 := by
      rw [fgLowerCycle1_edgeWeight]; simp
    have hwm2 : Γ₁.edgeWeight ⟨m + 2, by omega⟩ = ε := by
      rw [fgLowerCycle1_edgeWeight]; simp
    rw [hwm, hwm1, hwm2]
    have hcmr : (1 : ℝ) ≤ (walkEdgeCount Γ₁ (det.walk Γ₁) ⟨m, by omega⟩ : ℝ) := by
      exact_mod_cast hcm
    have hpair : (2 : ℝ) ≤ (walkEdgeCount Γ₁ (det.walk Γ₁) ⟨m, by omega⟩ : ℝ) +
        (walkEdgeCount Γ₁ (det.walk Γ₁) ⟨m + 2, by omega⟩ : ℝ) := by
      exact_mod_cast hcm_last
    have hnn2 : (0 : ℝ) ≤ (walkEdgeCount Γ₁ (det.walk Γ₁) ⟨m + 2, by omega⟩ : ℝ) := by positivity
    nlinarith
  · intro hp_not_succ
    have hstep_minus : (ExecState.run det.decide Γ₁ kStar).minusExp = 1 ∧
        (ExecState.run det.decide Γ₁ k0).cur = ⟨0, by omega⟩ ∧
        (ExecState.run det.decide Γ₁ kStar).pastMoves =
          .minus :: (ExecState.run det.decide Γ₁ k0).pastMoves := by
      cases hact : det.decide (ExecState.localView Γ₁ (ExecState.run det.decide Γ₁ k0))
          (ExecState.run det.decide Γ₁ k0).pastMoves with
      | stop =>
        rw [hstep_eq, ExecState.step_of_stop _ _ hhf hact] at hkStar_spec
        dsimp only at hkStar_spec; omega
      | stepPlus =>
        rw [hstep_eq, ExecState.step_of_stepPlus _ _ hhf hact] at hkStar_spec hp_not_succ
        dsimp only at hkStar_spec hp_not_succ
        split_ifs at hkStar_spec hp_not_succ <;> omega
      | stepMinus =>
        rw [hstep_eq, ExecState.step_of_stepMinus _ _ hhf hact] at hkStar_spec ⊢
        dsimp only at hkStar_spec ⊢
        split_ifs at hkStar_spec with hc
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          refine ⟨by omega, ?_, rfl⟩
          rw [hc.2, hk0_vals.2, hs1]
          have h0 : Fin.ofNat Γ₁.numVertices 0 = 0 := Fin.ext (by simp)
          rw [h0, sub_zero]
        · omega
    have hstay2 : ∀ j ≤ k0,
        (ExecState.run det.decide Γ₂ j).cur.val ≤ (ExecState.run det.decide Γ₂ j).plusExp ∧
        (∀ v : Fin Γ₂.numVertices, v ∈ (ExecState.walkOfMoves Γ₂
          (ExecState.run det.decide Γ₂ j).pastMoves).support → v.val ≤ m) ∧
        walkEdgeCount Γ₂ (ExecState.walkOfMoves Γ₂
          (ExecState.run det.decide Γ₂ j).pastMoves) ⟨m, by omega⟩ = 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨by simp [ExecState.run_zero, ExecState.init_cur, ExecState.init_plusExp, hs2],
          fun v hv ↦ ?_,
          by rw [walkEdgeCount_eq, ExecState.run_zero, ExecState.init_pastMoves,
            ExecState.edges_walkOfMoves_nil]; simp⟩
        rw [ExecState.run_zero, ExecState.init_pastMoves, ExecState.mem_support_walkOfMoves_nil]
          at hv
        rw [hv, hs2]; simp
      | succ j ih =>
        intro hjk
        obtain ⟨hcur_le, hsupp_le, hcm0⟩ := ih (by omega)
        have hbj := hbounds j (by omega)
        have hbj1 := hbounds (j + 1) hjk
        have hsj := (sameExec_iff _ _).mp (hsame j (by omega))
        have hsj1 := (sameExec_iff _ _).mp (hsame (j + 1) (by omega))
        have hrj : (ExecState.run det.decide Γ₂ j).plusExp ≤ m := hsj.2.1 ▸ hbj.1
        have hlj : (ExecState.run det.decide Γ₂ j).minusExp = 0 := hsj.2.2.1 ▸ hbj.2
        have hrj1 : (ExecState.run det.decide Γ₂ (j + 1)).plusExp ≤ m := hsj1.2.1 ▸ hbj1.1
        have hlj1 : (ExecState.run det.decide Γ₂ (j + 1)).minusExp = 0 := hsj1.2.2.1 ▸ hbj1.2
        have hhf2 : (ExecState.run det.decide Γ₂ j).halted = false :=
          halted_false_of_lt_numVertices det Γ₂ (by omega)
        have hcur_m : (ExecState.run det.decide Γ₂ j).cur.val ≤ m := le_trans hcur_le hrj
        cases ha : det.decide (ExecState.localView Γ₂ (ExecState.run det.decide Γ₂ j))
            (ExecState.run det.decide Γ₂ j).pastMoves with
        | stop =>
          rw [ExecState.run_succ, ExecState.step_of_stop _ _ hhf2 ha]
          exact ⟨hcur_le, hsupp_le, hcm0⟩
        | stepPlus =>
          have hstep2 : ExecState.run det.decide Γ₂ (j + 1) =
              ExecState.step det.decide Γ₂ (ExecState.run det.decide Γ₂ j) :=
            ExecState.run_succ _ _ _
          rw [hstep2, ExecState.step_of_stepPlus _ _ hhf2 ha] at hrj1 ⊢
          dsimp only at hrj1 ⊢
          have hcur_lt_m : (ExecState.run det.decide Γ₂ j).cur.val < m := by
            by_contra hge
            have hcm_eq : (ExecState.run det.decide Γ₂ j).cur.val = m := by omega
            have hrm_eq : (ExecState.run det.decide Γ₂ j).plusExp = m := by omega
            have hcond : (ExecState.run det.decide Γ₂ j).plusExp +
                (ExecState.run det.decide Γ₂ j).minusExp + 1 < Γ₂.numVertices ∧
                (ExecState.run det.decide Γ₂ j).cur =
                  Γ₂.start + Fin.ofNat Γ₂.numVertices (ExecState.run det.decide Γ₂ j).plusExp := by
              refine ⟨by omega, ?_⟩
              apply Fin.ext
              rw [hcm_eq, hrm_eq, hs2]
              change m = (0 + m % Γ₂.numVertices) % Γ₂.numVertices
              rw [zero_add, Nat.mod_eq_of_lt (a := m) (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hrm_eq] at hrj1; omega
          have hnext_val : ((ExecState.run det.decide Γ₂ j).cur + 1).val =
              (ExecState.run det.decide Γ₂ j).cur.val + 1 := by
            rw [fin_val_add_one_eq]; exact Nat.mod_eq_of_lt (by omega)
          refine ⟨?_, ?_, ?_⟩
          · rw [hnext_val]
            by_cases hlt_r : (ExecState.run det.decide Γ₂ j).cur.val <
                (ExecState.run det.decide Γ₂ j).plusExp
            · split_ifs <;> omega
            · have heq_r : (ExecState.run det.decide Γ₂ j).cur.val =
                  (ExecState.run det.decide Γ₂ j).plusExp := by omega
              have hcond : (ExecState.run det.decide Γ₂ j).plusExp +
                  (ExecState.run det.decide Γ₂ j).minusExp + 1 < Γ₂.numVertices ∧
                  (ExecState.run det.decide Γ₂ j).cur =
                    Γ₂.start + Fin.ofNat Γ₂.numVertices
                      (ExecState.run det.decide Γ₂ j).plusExp := by
                refine ⟨by omega, ?_⟩
                apply Fin.ext
                rw [hs2]
                change (ExecState.run det.decide Γ₂ j).cur.val =
                  (0 + (ExecState.run det.decide Γ₂ j).plusExp % Γ₂.numVertices) % Γ₂.numVertices
                rw [zero_add, Nat.mod_eq_of_lt
                    (a := (ExecState.run det.decide Γ₂ j).plusExp) (by omega),
                  Nat.mod_eq_of_lt (by omega), heq_r]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; omega
          · intro v hv
            rw [ExecState.mem_support_walkOfMoves_cons_plus] at hv
            rcases hv with h1 | rfl
            · exact hsupp_le v h1
            · rw [← ExecState.cur_eq_endVert_run det.decide Γ₂ j, hnext_val]; omega
          · rw [walkEdgeCount_walkOfMoves_cons_plus, hcm0]
            have hne : s(ExecState.endVert Γ₂ (ExecState.run det.decide Γ₂ j).pastMoves,
                ExecState.endVert Γ₂ (ExecState.run det.decide Γ₂ j).pastMoves + 1) ≠
                Γ₂.cycleEdge ⟨m, by omega⟩ := by
              rw [← ExecState.cur_eq_endVert_run det.decide Γ₂ j]
              intro heq
              rw [Γ₂.cycleEdge_eq, Sym2.eq_iff, hs2] at heq
              have h0m : (⟨0, by omega⟩ : Fin Γ₂.numVertices) + ⟨m, by omega⟩ =
                  ⟨m, by omega⟩ := by
                apply Fin.ext; change (0 + m) % Γ₂.numVertices = m
                rw [zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [h0m] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val h1; dsimp only at this; omega
              · have := congrArg Fin.val h1
                have hm1 : ((⟨m, by omega⟩ : Fin Γ₂.numVertices) + 1).val = m + 1 := by
                  rw [fin_val_add_one_eq]; exact Nat.mod_eq_of_lt (by omega)
                rw [hm1] at this; omega
            simp [hne]
        | stepMinus =>
          have hstep2 : ExecState.run det.decide Γ₂ (j + 1) =
              ExecState.step det.decide Γ₂ (ExecState.run det.decide Γ₂ j) :=
            ExecState.run_succ _ _ _
          rw [hstep2, ExecState.step_of_stepMinus _ _ hhf2 ha] at hlj1 ⊢
          dsimp only at hlj1 ⊢
          have hcur_pos : 0 < (ExecState.run det.decide Γ₂ j).cur.val := by
            by_contra h0
            have hcur0 : (ExecState.run det.decide Γ₂ j).cur = Γ₂.start := by
              apply Fin.ext; rw [hs2]; dsimp only; omega
            have hcond : (ExecState.run det.decide Γ₂ j).plusExp +
                (ExecState.run det.decide Γ₂ j).minusExp + 1 < Γ₂.numVertices ∧
                (ExecState.run det.decide Γ₂ j).cur =
                  Γ₂.start - Fin.ofNat Γ₂.numVertices (ExecState.run det.decide Γ₂ j).minusExp := by
              refine ⟨by omega, ?_⟩
              rw [hcur0, hlj]
              have : Fin.ofNat Γ₂.numVertices 0 = 0 := Fin.ext (by simp)
              rw [this, sub_zero]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hlj1; omega
          have hnext_val : ((ExecState.run det.decide Γ₂ j).cur - 1).val =
              (ExecState.run det.decide Γ₂ j).cur.val - 1 := by
            rw [fin_val_sub_one_eq (by omega)]
            have : (ExecState.run det.decide Γ₂ j).cur.val + (Γ₂.numVertices - 1) =
                ((ExecState.run det.decide Γ₂ j).cur.val - 1) + Γ₂.numVertices := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          refine ⟨by rw [hnext_val]; omega, ?_, ?_⟩
          · intro v hv
            rw [ExecState.mem_support_walkOfMoves_cons_minus] at hv
            rcases hv with h1 | rfl
            · exact hsupp_le v h1
            · rw [← ExecState.cur_eq_endVert_run det.decide Γ₂ j, hnext_val]; omega
          · rw [walkEdgeCount_walkOfMoves_cons_minus, hcm0]
            have hne : s(ExecState.endVert Γ₂ (ExecState.run det.decide Γ₂ j).pastMoves,
                ExecState.endVert Γ₂ (ExecState.run det.decide Γ₂ j).pastMoves - 1) ≠
                Γ₂.cycleEdge ⟨m, by omega⟩ := by
              rw [← ExecState.cur_eq_endVert_run det.decide Γ₂ j]
              intro heq
              rw [Γ₂.cycleEdge_eq, Sym2.eq_iff, hs2] at heq
              have h0m : (⟨0, by omega⟩ : Fin Γ₂.numVertices) + ⟨m, by omega⟩ =
                  ⟨m, by omega⟩ := by
                apply Fin.ext; change (0 + m) % Γ₂.numVertices = m
                rw [zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [h0m] at heq
              have hm1 : ((⟨m, by omega⟩ : Fin Γ₂.numVertices) + 1).val = m + 1 := by
                rw [fin_val_add_one_eq]; exact Nat.mod_eq_of_lt (by omega)
              rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val h2; rw [hnext_val, hm1] at this; omega
              · have := congrArg Fin.val h1; rw [hm1] at this; omega
            simp [hne]
    have hcur2_k0 : (ExecState.run det.decide Γ₂ k0).cur = ⟨0, by omega⟩ := by
      have hs := ((sameExec_iff _ _).mp (hsame k0 (by omega))).1
      rw [hstep_minus.2.1, hs1, hs2] at hs
      have hsub2 : ((ExecState.run det.decide Γ₂ k0).cur - ⟨0, by omega⟩).val =
          (ExecState.run det.decide Γ₂ k0).cur.val := by
        have : (⟨0, by omega⟩ : Fin Γ₂.numVertices) = 0 := rfl
        rw [this, sub_zero]
      have hsub1 : ((⟨0, by omega⟩ : Fin Γ₁.numVertices) - ⟨0, by omega⟩).val = 0 := by simp
      rw [hsub1, hsub2] at hs
      exact Fin.ext hs.symm
    have hend2_k0 : ExecState.endVert Γ₂ (ExecState.run det.decide Γ₂ k0).pastMoves =
        ⟨0, by omega⟩ :=
      (ExecState.cur_eq_endVert_run det.decide Γ₂ k0).symm.trans hcur2_k0
    have hm_in_pre0 : (⟨m, by omega⟩ : Fin Γ₂.numVertices) ∈
        (ExecState.walkOfMoves Γ₂ (ExecState.run det.decide Γ₂ k0).pastMoves).support := by
      obtain ⟨suf0, hsuf0⟩ :=
        pastMoves_run_exists_append det.decide Γ₂ (k := m) (m := k0) (by omega)
      rw [hsuf0, mem_support_walkOfMoves_append]
      left
      have hcur_m : (ExecState.run det.decide Γ₂ m).cur = ⟨m, by omega⟩ := by
        rw [hrun2 m le_rfl hm]
      rw [← hcur_m, ExecState.cur_eq_endVert_run det.decide Γ₂ m]
      exact SimpleGraph.Walk.end_mem_support _
    have hcut_range : ∀ (a b : ℕ) (hab : a < b) (hb : b ≤ m + 1),
        Finset.univ.filter (fun i : Fin Γ₂.numVertices ↦
          ((decide (a + 1 ≤ (Γ₂.start + i).val ∧ (Γ₂.start + i).val ≤ b)) !=
            (decide (a + 1 ≤ (Γ₂.start + i + 1).val ∧
              (Γ₂.start + i + 1).val ≤ b))) = true) =
        ({⟨a, by omega⟩, ⟨b, by omega⟩} : Finset (Fin Γ₂.numVertices)) := by
      intro a b hab hb
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      have hi := i.isLt
      have hsi : (Γ₂.start + i).val = i.val := by
        rw [hs2]; change (0 + i.val) % Γ₂.numVertices = i.val; simp [Nat.mod_eq_of_lt hi]
      have hsi1 : (Γ₂.start + i + 1).val = (i.val + 1) % Γ₂.numVertices := by
        rw [hs2]
        change ((0 + i.val) % Γ₂.numVertices + 1 % Γ₂.numVertices) % Γ₂.numVertices = _
        simp [Nat.add_mod]
      rw [hsi, hsi1]
      by_cases hlast : i.val = m + 2
      · rw [hlast, show (m + 2 + 1) % Γ₂.numVertices = 0 from by rw [hn2]; exact Nat.mod_self _]
        simp [show ¬ m + 2 ≤ b by omega]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < Γ₂.numVertices)]
        by_cases hia : i.val = a
        · rw [hia]; simp [show a + 1 ≤ b by omega]
        · by_cases hib : i.val = b
          · rw [hib]; simp [show a + 1 ≤ b by omega]
          · have hiff : (a + 1 ≤ i.val ∧ i.val ≤ b) ↔ (a + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ b) := by
              omega
            rw [show decide (a + 1 ≤ i.val ∧ i.val ≤ b) =
                decide (a + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ b) from decide_eq_decide.mpr hiff]
            simp [hia, hib]
    have hc_pre0_ge2 : ∀ (j : ℕ) (hj : j < m), 2 ≤ walkEdgeCount Γ₂
        (ExecState.walkOfMoves Γ₂ (ExecState.run det.decide Γ₂ k0).pastMoves) ⟨j, by omega⟩ := by
      intro j hj
      let Pj : Fin Γ₂.numVertices → Bool := fun v ↦ decide (j + 1 ≤ v.val ∧ v.val ≤ m)
      have h0 : Pj Γ₂.start = false := by rw [hs2]; simp [Pj]
      have hend : Pj (ExecState.endVert Γ₂ (ExecState.run det.decide Γ₂ k0).pastMoves) =
          false := by
        rw [hend2_k0]; simp [Pj]
      have hm_t : Pj ⟨m, by omega⟩ = true := by simp [Pj]; omega
      have hge := walkCutCrossings_ge_two_of_mem_support Pj
        (ExecState.walkOfMoves Γ₂ (ExecState.run det.decide Γ₂ k0).pastMoves)
        h0 hend hm_in_pre0 hm_t
      rw [walkCutCrossings_eq_sum] at hge
      rw [hcut_range j m hj (by omega),
        Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; omega),
        (hstay2 k0 le_rfl).2.2] at hge
      omega
    have hpm2 : (ExecState.run det.decide Γ₂ kStar).pastMoves =
        .minus :: (ExecState.run det.decide Γ₂ k0).pastMoves := by
      rw [← ((sameExec_iff _ _).mp (hsame kStar le_rfl)).2.2.2.1,
        ← ((sameExec_iff _ _).mp (hsame k0 (by omega))).2.2.2.1, hstep_minus.2.2]
    have hcur2_kStar : (ExecState.run det.decide Γ₂ kStar).cur = ⟨m + 2, by omega⟩ := by
      rw [ExecState.cur_eq_endVert_run det.decide Γ₂ kStar, hpm2,
        ExecState.endVert_cons_minus, hend2_k0]
      apply Fin.ext
      rw [fin_val_sub_one_eq (by omega)]
      simp [hn2, Nat.mod_eq_of_lt (by omega : m + 2 < m + 3)]
    have hc_pre_last : 1 ≤ walkEdgeCount Γ₂
        (ExecState.walkOfMoves Γ₂ (ExecState.run det.decide Γ₂ kStar).pastMoves)
        ⟨m + 2, by omega⟩ := by
      rw [hpm2, walkEdgeCount_walkOfMoves_cons_minus]
      have hce : s(ExecState.endVert Γ₂ (ExecState.run det.decide Γ₂ k0).pastMoves,
          ExecState.endVert Γ₂ (ExecState.run det.decide Γ₂ k0).pastMoves - 1) =
          Γ₂.cycleEdge ⟨m + 2, by omega⟩ := by
        rw [hend2_k0, Γ₂.cycleEdge_eq, Sym2.eq_swap, hs2]
        have h0m2 : (⟨0, by omega⟩ : Fin Γ₂.numVertices) + ⟨m + 2, by omega⟩ =
            ⟨m + 2, by omega⟩ := by
          apply Fin.ext; change (0 + (m + 2)) % Γ₂.numVertices = m + 2
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        have hm2_1 : (⟨m + 2, by omega⟩ : Fin Γ₂.numVertices) + 1 = ⟨0, by omega⟩ := by
          apply Fin.ext; rw [fin_val_add_one_eq]; dsimp only; rw [hn2]; exact Nat.mod_self (m + 3)
        have h0_sub : (⟨0, by omega⟩ : Fin Γ₂.numVertices) - 1 = ⟨m + 2, by omega⟩ := by
          apply Fin.ext; rw [fin_val_sub_one_eq (by omega)]
          simp [hn2, Nat.mod_eq_of_lt (by omega : m + 2 < m + 3)]
        rw [h0m2, hm2_1, h0_sub]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hce h]; omega
    have hc_pre_lt : ∀ (j : ℕ) (hj : j < m), 2 ≤ walkEdgeCount Γ₂
        (ExecState.walkOfMoves Γ₂ (ExecState.run det.decide Γ₂ kStar).pastMoves) ⟨j, by omega⟩ := by
      intro j hj
      rw [hpm2, walkEdgeCount_walkOfMoves_cons_minus]
      have := hc_pre0_ge2 j hj; omega
    have hm1_not_pre : (⟨m + 1, by omega⟩ : Fin Γ₂.numVertices) ∉
        (ExecState.walkOfMoves Γ₂ (ExecState.run det.decide Γ₂ kStar).pastMoves).support := by
      intro hmem
      rw [hpm2, ExecState.mem_support_walkOfMoves_cons_minus] at hmem
      rcases hmem with h1 | h2
      · have := (hstay2 k0 le_rfl).2.1 ⟨m + 1, by omega⟩ h1; dsimp only at this; omega
      · rw [hend2_k0] at h2
        have := congrArg Fin.val h2
        rw [fin_val_sub_one_eq (by omega)] at this
        simp [hn2, Nat.mod_eq_of_lt (by omega : m + 2 < m + 3)] at this
    obtain ⟨suf, hsuf_cnt, hsuf_supp⟩ := det_walk_split det Γ₂ hkStar_le2
    have hm1_in_suf : (⟨m + 1, by omega⟩ : Fin Γ₂.numVertices) ∈ suf.support :=
      (hsuf_supp ⟨m + 1, by omega⟩).resolve_left hm1_not_pre
    have hsuf_m_m1 : 2 ≤ walkEdgeCount Γ₂ suf ⟨m, by omega⟩ +
        walkEdgeCount Γ₂ suf ⟨m + 1, by omega⟩ := by
      let Q : Fin Γ₂.numVertices → Bool := fun v ↦ decide (m + 1 ≤ v.val ∧ v.val ≤ m + 1)
      have hstart_q : Q (ExecState.run det.decide Γ₂ kStar).cur = false := by
        rw [hcur2_kStar]; simp [Q]
      have hend_q : Q Γ₂.start = false := by rw [hs2]; simp [Q]
      have hm1_q : Q ⟨m + 1, by omega⟩ = true := by simp [Q]
      have hge := walkCutCrossings_ge_two_of_mem_support Q suf hstart_q hend_q hm1_in_suf hm1_q
      rw [walkCutCrossings_eq_sum] at hge
      rw [hcut_range m (m + 1) (by omega) le_rfl,
        Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hge
      exact hge
    have hcost_from : ∀ (c0 : ℕ),
        (∀ (j : ℕ) (hj : j < m), c0 ≤ walkEdgeCount Γ₂ (det.walk Γ₂) ⟨j, by omega⟩) →
        (c0 : ℝ) + (walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m, by omega⟩ : ℝ) * (1 + Real.sqrt 2) +
          (walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m + 1, by omega⟩ : ℝ) * (2 + Real.sqrt 2) + ε ≤
        det.cost Γ₂ := by
      intro c0 hc0
      rw [det_cost_eq_sum_walkEdgeCount, sum_fin_m_add_three m hn2]
      have hsum_m : (c0 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin Γ₂.numVertices ↦ i.val < m),
          (walkEdgeCount Γ₂ (det.walk Γ₂) i : ℝ) * Γ₂.edgeWeight i := by
        have hge_each : ∑ _i ∈ Finset.univ.filter (fun i : Fin Γ₂.numVertices ↦ i.val < m),
            (c0 : ℝ) * ε ^ 2 ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin Γ₂.numVertices ↦ i.val < m),
              (walkEdgeCount Γ₂ (det.walk Γ₂) i : ℝ) * Γ₂.edgeWeight i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hlt : i.val < m := (Finset.mem_filter.mp hi).2
          rw [fgLowerCycle2_edgeWeight]; simp only [hlt, ↓reduceIte]
          have hci : (c0 : ℝ) ≤ (walkEdgeCount Γ₂ (det.walk Γ₂) i : ℝ) := by
            exact_mod_cast hc0 i.val hlt
          exact mul_le_mul_of_nonneg_right hci (sq_nonneg ε)
        have hconst : ∑ _i ∈ Finset.univ.filter (fun i : Fin Γ₂.numVertices ↦ i.val < m),
            (c0 : ℝ) * ε ^ 2 = (c0 : ℝ) := by
          simp only [Finset.sum_const, card_filter_lt_m m hn2, nsmul_eq_mul]
          calc (m : ℝ) * ((c0 : ℝ) * ε ^ 2) = (c0 : ℝ) * ((m : ℝ) * ε ^ 2) := by ring
            _ = (c0 : ℝ) := by rw [hmε, mul_one]
        linarith
      have hwm : Γ₂.edgeWeight ⟨m, by omega⟩ = 1 + Real.sqrt 2 := by
        rw [fgLowerCycle2_edgeWeight]; simp
      have hwm1 : Γ₂.edgeWeight ⟨m + 1, by omega⟩ = 2 + Real.sqrt 2 := by
        rw [fgLowerCycle2_edgeWeight]; simp
      have hwm2 : Γ₂.edgeWeight ⟨m + 2, by omega⟩ = ε := by
        rw [fgLowerCycle2_edgeWeight]; simp
      have hclast : (1 : ℝ) ≤ (walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m + 2, by omega⟩ : ℝ) := by
        exact_mod_cast (by rw [hsuf_cnt]; omega :
          1 ≤ walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m + 2, by omega⟩)
      rw [hwm, hwm1, hwm2]
      nlinarith
    by_cases hcm0 : walkEdgeCount Γ₂ suf ⟨m, by omega⟩ = 0
    · have hcm1 : (2 : ℝ) ≤ (walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m + 1, by omega⟩ : ℝ) := by
        exact_mod_cast (by rw [hsuf_cnt]; omega :
          2 ≤ walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m + 1, by omega⟩)
      have h2 := hcost_from 2 (fun j hj ↦ by rw [hsuf_cnt]; have := hc_pre_lt j hj; omega)
      push_cast at h2
      have hnn : (0 : ℝ) ≤ (walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m, by omega⟩ : ℝ) := by positivity
      nlinarith
    · by_cases hcm1 : walkEdgeCount Γ₂ suf ⟨m, by omega⟩ = 1
      · have hcm1_tot : (1 : ℝ) ≤ (walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m, by omega⟩ : ℝ) := by
          exact_mod_cast (by rw [hsuf_cnt]; omega :
            1 ≤ walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m, by omega⟩)
        have hcm1_next : (1 : ℝ) ≤ (walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m + 1, by omega⟩ : ℝ) := by
          exact_mod_cast (by rw [hsuf_cnt]; omega :
            1 ≤ walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m + 1, by omega⟩)
        have hc3 : ∀ (j : ℕ) (hj : j < m), 3 ≤ walkEdgeCount Γ₂ (det.walk Γ₂) ⟨j, by omega⟩ := by
          intro j hj
          let Rj : Fin Γ₂.numVertices → Bool := fun v ↦ decide (j + 1 ≤ v.val ∧ v.val ≤ m)
          have hpar := walkCutCrossings_parity Rj suf
          have hst_r : Rj (ExecState.run det.decide Γ₂ kStar).cur = false := by
            rw [hcur2_kStar]; simp [Rj]
          have hend_r : Rj Γ₂.start = false := by rw [hs2]; simp [Rj]
          rw [hst_r, hend_r] at hpar
          have hpar0 : walkCutCrossings Rj suf % 2 = 0 := by simpa using hpar
          rw [walkCutCrossings_eq_sum, hcut_range j m hj (by omega),
            Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; omega),
            hcm1] at hpar0
          have hsuf_j : 1 ≤ walkEdgeCount Γ₂ suf ⟨j, by omega⟩ := by omega
          rw [hsuf_cnt]; have := hc_pre_lt j hj; omega
        have h3 := hcost_from 3 hc3
        push_cast at h3
        nlinarith
      · have hcm2_tot : (2 : ℝ) ≤ (walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m, by omega⟩ : ℝ) := by
          exact_mod_cast (by rw [hsuf_cnt]; omega :
            2 ≤ walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m, by omega⟩)
        by_cases hcm1_zero : walkEdgeCount Γ₂ suf ⟨m + 1, by omega⟩ = 0
        · have hc4 : ∀ (j : ℕ) (hj : j < m),
              4 ≤ walkEdgeCount Γ₂ (det.walk Γ₂) ⟨j, by omega⟩ := by
            intro j hj
            let Tj : Fin Γ₂.numVertices → Bool := fun v ↦ decide (j + 1 ≤ v.val ∧ v.val ≤ m + 1)
            have hst_t : Tj (ExecState.run det.decide Γ₂ kStar).cur = false := by
              rw [hcur2_kStar]; simp [Tj]
            have hend_t : Tj Γ₂.start = false := by rw [hs2]; simp [Tj]
            have hm1_t : Tj ⟨m + 1, by omega⟩ = true := by simp [Tj]; omega
            have hge := walkCutCrossings_ge_two_of_mem_support Tj suf hst_t hend_t hm1_in_suf hm1_t
            rw [walkCutCrossings_eq_sum, hcut_range j (m + 1) (by omega) le_rfl,
              Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; omega),
              hcm1_zero] at hge
            rw [hsuf_cnt]; have := hc_pre_lt j hj; omega
          have h4 := hcost_from 4 hc4
          push_cast at h4
          have hnn : (0 : ℝ) ≤ (walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m + 1, by omega⟩ : ℝ) := by
            positivity
          nlinarith
        · have hcm1_ge1 : (1 : ℝ) ≤ (walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m + 1, by omega⟩ : ℝ) := by
            exact_mod_cast (by rw [hsuf_cnt]; omega :
              1 ≤ walkEdgeCount Γ₂ (det.walk Γ₂) ⟨m + 1, by omega⟩)
          have h2 := hcost_from 2 (fun j hj ↦ by rw [hsuf_cnt]; have := hc_pre_lt j hj; omega)
          push_cast at h2
          nlinarith

/-- Helper: if `alg.cost Γ ≥ opt + δ` on a measurable event `A`, then
`δ * μ.real A ≤ (r - 1) * opt` whenever `alg` is `r`-competitive. -/
private theorem fg_event_excess_le (alg : RandCycleAlg.{u}) (Γ : WeightedCycle)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hcomp : alg.expectedCost Γ ≤ ENNReal.ofReal (r * Γ.opt))
    {A : Set alg.Ω} (hA : @MeasurableSet alg.Ω alg.instMeasurableSpace A)
    (hexcess : ∀ ω ∈ A, Γ.opt + δ ≤ (alg.det ω).cost Γ) :
    δ * alg.measure.real A ≤ (r - 1) * Γ.opt := by
  let _ := alg.instMeasurableSpace
  let _ := alg.instIsProbabilityMeasure
  have hopt0 : 0 ≤ Γ.opt := Γ.opt_nonneg
  have hsplit : ENNReal.ofReal Γ.opt + ENNReal.ofReal δ * alg.measure A ≤
      ENNReal.ofReal (r * Γ.opt) := by
    have h1 : ENNReal.ofReal Γ.opt + ENNReal.ofReal δ * alg.measure A =
        (∫⁻ _ in A, ENNReal.ofReal (Γ.opt + δ) ∂alg.measure) +
        (∫⁻ _ in Aᶜ, ENNReal.ofReal Γ.opt ∂alg.measure) := by
      rw [MeasureTheory.setLIntegral_const, MeasureTheory.setLIntegral_const,
        ENNReal.ofReal_add hopt0 hδ, add_mul, add_assoc,
        add_comm (ENNReal.ofReal δ * alg.measure A),
        ← add_assoc, ← mul_add, MeasureTheory.measure_add_measure_compl hA,
        MeasureTheory.measure_univ, mul_one]
    rw [h1]
    have h2 : (∫⁻ _ in A, ENNReal.ofReal (Γ.opt + δ) ∂alg.measure) +
        (∫⁻ _ in Aᶜ, ENNReal.ofReal Γ.opt ∂alg.measure) ≤
        (∫⁻ ω in A, ENNReal.ofReal ((alg.det ω).cost Γ) ∂alg.measure) +
        (∫⁻ ω in Aᶜ, ENNReal.ofReal ((alg.det ω).cost Γ) ∂alg.measure) := by
      refine add_le_add ?_ ?_
      · exact MeasureTheory.setLIntegral_mono' hA fun ω hω ↦
          ENNReal.ofReal_le_ofReal (hexcess ω hω)
      · exact MeasureTheory.setLIntegral_mono' hA.compl fun ω _ ↦
          ENNReal.ofReal_le_ofReal ((alg.det ω).opt_le_cost Γ)
    have h3 : (∫⁻ ω in A, ENNReal.ofReal ((alg.det ω).cost Γ) ∂alg.measure) +
        (∫⁻ ω in Aᶜ, ENNReal.ofReal ((alg.det ω).cost Γ) ∂alg.measure) =
        alg.expectedCost Γ := by
      rw [← MeasureTheory.lintegral_union hA.compl disjoint_compl_right,
        Set.union_compl_self, MeasureTheory.Measure.restrict_univ,
        RandCycleAlg.expectedCost_eq_lintegral]
    exact le_trans (h3 ▸ h2) hcomp
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsplit
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (MeasureTheory.measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hopt0, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_ofReal (mul_nonneg hr hopt0)] at hreal
  change Γ.opt + δ * alg.measure.real A ≤ r * Γ.opt at hreal
  linarith

/-- **Theorem 4 (`thm:lowerbound-specific`)** (Section 1 & Section 4 of `arXiv:2607.11203`): every
forward-greedy randomized algorithm for online graph exploration on cycles has competitive ratio at
least `(1 + √2) / 2`. -/
theorem forwardGreedy_lower_bound (alg : RandCycleAlg.{u}) (hfg : alg.IsForwardGreedy) :
    ENNReal.ofReal ((1 + Real.sqrt 2) / 2) ≤ alg.competitiveRatio := by
  let _ := alg.instMeasurableSpace
  let _ := alg.instIsProbabilityMeasure
  rw [RandCycleAlg.competitiveRatio_eq_sInf]
  apply le_sInf
  intro ρ hρ
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_lt2 : Real.sqrt 2 < 2 := by
    have h : (2 : ℝ) < 2 ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
      _ = 2 := Real.sqrt_sq (by norm_num)
  by_cases hρ2 : ENNReal.ofReal 2 ≤ ρ
  · exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hρ2
  · push Not at hρ2
    have hρ_top : ρ ≠ ⊤ := ne_top_of_lt hρ2
    set r := ρ.toReal
    have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
    have hρ_eq : ρ = ENNReal.ofReal r := (ENNReal.ofReal_toReal hρ_top).symm
    have hcomp_r : alg.IsCompetitive r := by
      rw [RandCycleAlg.isCompetitive_iff]
      intro Γ
      rw [ENNReal.ofReal_mul hr_nonneg, ← hρ_eq]
      exact hρ Γ
    have hr_ge1 : 1 ≤ r := RandCycleAlg.one_le_of_isCompetitive hcomp_r
    have hr_lt2 : r < 2 := by
      have : ENNReal.ofReal r < ENNReal.ofReal 2 := hρ_eq ▸ hρ2
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp this
    have hcomp2 : alg.IsCompetitive 2 := by
      rw [RandCycleAlg.isCompetitive_iff]
      intro Γ
      exact le_trans ((RandCycleAlg.isCompetitive_iff alg r).mp hcomp_r Γ)
        (ENNReal.ofReal_le_ofReal (by nlinarith [Γ.opt_nonneg]))
    rw [hρ_eq, ENNReal.ofReal_le_ofReal_iff hr_nonneg]
    by_contra hlt
    push Not at hlt
    set δ := (1 + Real.sqrt 2) / 2 - r
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨k0, hk0⟩ := exists_nat_gt (18 / (δ * (8 + 4 * Real.sqrt 2)))
    set k : ℕ := max 5 k0
    have hk5 : 5 ≤ k := le_max_left _ _
    have hk_gt : 18 / (δ * (8 + 4 * Real.sqrt 2)) < (k : ℝ) :=
      lt_of_lt_of_le hk0 (by exact_mod_cast le_max_right 5 k0)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    set ε : ℝ := 1 / (k : ℝ)
    set m : ℕ := k * k
    have hm1 : 1 ≤ m := by dsimp only [m]; nlinarith
    have hε0 : 0 < ε := by dsimp only [ε]; positivity
    have hε1 : ε < 1 := by
      dsimp only [ε]; rw [div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k)
    have h4ε : 4 * ε < 1 := by
      dsimp only [ε]; rw [mul_one_div, div_lt_one hk_pos]; exact_mod_cast (by omega : 4 < k)
    have hmε : (m : ℝ) * ε ^ 2 = 1 := by
      dsimp only [m, ε]; push_cast; field_simp [ne_of_gt hk_pos]
    set Γ₀ := fgCycle0 ε (le_of_lt hε0)
    set Γ₁ := fgLowerCycle1 m ε (le_of_lt hε0)
    set Γ₂ := fgLowerCycle2 m ε (le_of_lt hε0)
    set S : Set alg.Ω := { ω | (alg.det ω).actionAt Γ₀ 0 = .stepPlus }
    set E : Set alg.Ω := { ω | ∃ t, (∀ j < t, (ExecState.run (alg.det ω).decide Γ₁ j).plusExp +
        (ExecState.run (alg.det ω).decide Γ₁ j).minusExp ≤ m) ∧
      (ExecState.run (alg.det ω).decide Γ₁ t).plusExp = m + 1 }
    have hS_meas : MeasurableSet S :=
      (alg.measurable_step Γ₀ 0) (measurableSet_singleton Action.stepPlus)
    have hE_meas : MeasurableSet E := by
      have heq : E = ⋃ t : ℕ,
          ((⋂ j < t, { ω : alg.Ω | (ExecState.run (alg.det ω).decide Γ₁ j).plusExp +
              (ExecState.run (alg.det ω).decide Γ₁ j).minusExp ≤ m }) ∩
            { ω : alg.Ω | (ExecState.run (alg.det ω).decide Γ₁ t).plusExp = m + 1 }) := by
        ext ω; simp [E]
      rw [heq]
      refine MeasurableSet.iUnion fun t ↦ MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ ?_
        exact (measurable_run_state alg Γ₁ j)
          (t := { st : ExecState Γ₁ | st.plusExp + st.minusExp ≤ m }) trivial
      · exact (measurable_run_state alg Γ₁ t)
          (t := { st : ExecState Γ₁ | st.plusExp = m + 1 }) trivial
    set D : Set alg.Ω := S ∩ E
    set D' : Set alg.Ω := S \ E
    have hD_meas : MeasurableSet D := hS_meas.inter hE_meas
    have hD'_meas : MeasurableSet D' := hS_meas.diff hE_meas
    have hS_prob := fg_start_plus_prob_ge alg hcomp2 hε0 hε1
    have hS_real : 1 - 4 * ε ≤ alg.measure.real S := by
      have h := ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hS_prob
      rwa [ENNReal.toReal_ofReal (by linarith)] at h
    have hsum_DD' : alg.measure.real D + alg.measure.real D' = alg.measure.real S := by
      have hunion : D ∪ D' = S := Set.inter_union_sdiff S E
      have hdisj : Disjoint D D' := Set.disjoint_iff.mpr fun ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
      have hmeas : alg.measure D + alg.measure D' = alg.measure S := by
        rw [← MeasureTheory.measure_union hdisj hD'_meas, hunion]
      simp only [MeasureTheory.measureReal_def, ← hmeas]
      exact (ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_ne_top _ _)).symm
    have hbd1 : (Real.sqrt 2 - ε) * alg.measure.real D ≤ (r - 1) * (2 + 2 * ε) := by
      have h := fg_event_excess_le alg Γ₁ (r := r) (δ := Real.sqrt 2 - ε) hr_nonneg (by linarith)
        ((RandCycleAlg.isCompetitive_iff alg r).mp hcomp_r Γ₁) hD_meas
        (fun ω ⟨hωS, hωE⟩ ↦ by
          have hdet := (fg_det_split_bounds (alg.det ω)
            ((RandCycleAlg.isForwardGreedy_iff alg).mp hfg ω) hm1 hε0 hε1 hmε hωS).1 hωE
          rw [opt_fgLowerCycle1 hε0 hε1 hmε]; linarith)
      rwa [opt_fgLowerCycle1 hε0 hε1 hmε] at h
    have hbd2 : 2 * alg.measure.real D' ≤ (r - 1) * (4 + 2 * Real.sqrt 2 + ε) := by
      have h := fg_event_excess_le alg Γ₂ (r := r) (δ := 2) hr_nonneg (by norm_num)
        ((RandCycleAlg.isCompetitive_iff alg r).mp hcomp_r Γ₂) hD'_meas
        (fun ω ⟨hωS, hωnE⟩ ↦ by
          have hdet := (fg_det_split_bounds (alg.det ω)
            ((RandCycleAlg.isForwardGreedy_iff alg).mp hfg ω) hm1 hε0 hε1 hmε hωS).2 hωnE
          rw [opt_fgLowerCycle2 hε0 hε1 hmε]; linarith)
      rwa [opt_fgLowerCycle2 hε0 hε1 hmε] at h
    have hcomb : 2 * (Real.sqrt 2 - ε) * (1 - 4 * ε) ≤
        (r - 1) * (2 * (2 + 2 * ε) + (Real.sqrt 2 - ε) * (4 + 2 * Real.sqrt 2 + ε)) := by
      have hmul1 : 2 * ((Real.sqrt 2 - ε) * alg.measure.real D) ≤
          2 * ((r - 1) * (2 + 2 * ε)) := by linarith
      have hmul2 : (Real.sqrt 2 - ε) * (2 * alg.measure.real D') ≤
          (Real.sqrt 2 - ε) * ((r - 1) * (4 + 2 * Real.sqrt 2 + ε)) :=
        mul_le_mul_of_nonneg_left hbd2 (by linarith)
      have hmul3 : 2 * (Real.sqrt 2 - ε) * (1 - 4 * ε) ≤
          2 * (Real.sqrt 2 - ε) * (alg.measure.real D + alg.measure.real D') := by
        rw [hsum_DD']; exact mul_le_mul_of_nonneg_left hS_real (by linarith)
      nlinarith
    have hsq2_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hδ_id : (r - 1) * (8 + 4 * Real.sqrt 2) =
        2 * Real.sqrt 2 - δ * (8 + 4 * Real.sqrt 2) := by
      dsimp only [δ]; nlinarith [hsq2_eq]
    have hexpand_rhs : 2 * (2 + 2 * ε) + (Real.sqrt 2 - ε) * (4 + 2 * Real.sqrt 2 + ε) =
        (8 + 4 * Real.sqrt 2) - Real.sqrt 2 * ε - ε ^ 2 := by
      nlinarith [hsq2_eq]
    rw [hexpand_rhs] at hcomb
    have h18 : δ * (8 + 4 * Real.sqrt 2) ≤ 18 * ε := by
      nlinarith [hcomb, hδ_id, hsq2_gt1, hsq2_lt2, hr_ge1, hr_lt2, hε0, sq_nonneg ε]
    have h18_lt : 18 * ε < δ * (8 + 4 * Real.sqrt 2) := by
      have hden_pos : 0 < δ * (8 + 4 * Real.sqrt 2) := by positivity
      have hlt_mul : 18 < (k : ℝ) * (δ * (8 + 4 * Real.sqrt 2)) :=
        (div_lt_iff₀ hden_pos).mp hk_gt
      dsimp only [ε]
      rw [mul_one_div, div_lt_iff₀ hk_pos]
      linarith
    linarith

/-- Real-valued corollary of Theorem 4 (`thm:lowerbound-specific`): any finite competitive ratio
`ρ` of a forward-greedy randomized algorithm satisfies `(1 + √2) / 2 ≤ ρ`. -/
theorem forwardGreedy_lower_bound_isCompetitive {alg : RandCycleAlg.{u}} {ρ : ℝ}
    (hfg : alg.IsForwardGreedy) (hcomp : alg.IsCompetitive ρ) :
    (1 + Real.sqrt 2) / 2 ≤ ρ :=
  RandCycleAlg.le_of_competitiveRatio_ge
    (le_trans zero_le_one (RandCycleAlg.one_le_of_isCompetitive hcomp))
    (forwardGreedy_lower_bound alg hfg) hcomp

end Papers.arxiv_2607_11203
