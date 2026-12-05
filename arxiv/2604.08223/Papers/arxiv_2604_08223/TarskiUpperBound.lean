module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, "The Quantum Query
   Complexity of Finding a Tarski Fixed Point on the 2D Grid", arXiv:2604.08223,
   https://arxiv.org/abs/2604.08223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08223.TarskiDecisionTree

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3D Tarski `O((log n)^2)` Deterministic-to-Quantum Upper Bound (`§1.2`)

This module formalizes the `O((log n)^2)` quantum query upper bound for `TARSKI(n, 3)` under
standard Lean axioms (`tarski_3d_quantum_query_upper_bound_nat` and
`fourteen_mul_natLog_add_three_sq_le`), implementing the `O(log n)` 2D-slice 4-witness subroutine
of Fearnley, Pálvölgyi, and Savani (2022) and Chen and Li (2022).
-/

public section

namespace Papers.arxiv_2604_08223

open Finset Function


/-- Test whether a 3D grid point `p` is an up-point (`p ≤ f p`) or down-point (`f p ≤ p`) from its
queried value `fp = f p`. -/
private def is3DUpOrDownVal {n : ℕ} (p fp : GridLattice n 3) : Bool :=
  decide (p ≤ fp ∨ fp ≤ p)

/-- Query the 4 corners of `[a₁, b₁] × [a₂, b₂]` on slice `x_M` and return the first corner that
is a 3D up-point or 3D down-point (defaulting to `![xM, a₁, a₂]`). -/
private def query4Corners3D {n : ℕ} (xM a₁ b₁ a₂ b₂ : Fin n) :
    QueryDecisionTree (GridLattice n 3) (GridLattice n 3) (GridLattice n 3) :=
  let c00 : GridLattice n 3 := ![xM, a₁, a₂]
  let c01 : GridLattice n 3 := ![xM, a₁, b₂]
  let c10 : GridLattice n 3 := ![xM, b₁, a₂]
  let c11 : GridLattice n 3 := ![xM, b₁, b₂]
  .node c00 fun f00 ↦
    if is3DUpOrDownVal c00 f00 then .leaf c00
    else .node c01 fun f01 ↦
      if is3DUpOrDownVal c01 f01 then .leaf c01
      else .node c10 fun f10 ↦
        if is3DUpOrDownVal c10 f10 then .leaf c10
        else .leaf c11

private theorem query4Corners3D_depthLe {n : ℕ} (xM a₁ b₁ a₂ b₂ : Fin n) :
    (query4Corners3D xM a₁ b₁ a₂ b₂).depthLe 4 := by
  dsimp only [query4Corners3D]; rw [QueryDecisionTree.depthLe_node_succ]
  intro f00; split_ifs
  · exact QueryDecisionTree.depthLe_leaf _ _
  · rw [QueryDecisionTree.depthLe_node_succ]; intro f01; split_ifs
    · exact QueryDecisionTree.depthLe_leaf _ _
    · rw [QueryDecisionTree.depthLe_node_succ]; intro f10
      split_ifs <;> exact QueryDecisionTree.depthLe_leaf _ _

private theorem query4Corners3D_spec {n : ℕ} (xM a₁ b₁ a₂ b₂ : Fin n)
    (f : GridLattice n 3 → GridLattice n 3)
    (hex : ∃ p ∈ ({![xM, a₁, a₂], ![xM, a₁, b₂], ![xM, b₁, a₂], ![xM, b₁, b₂]} :
        Set (GridLattice n 3)), p ≤ f p ∨ f p ≤ p) :
    let p := (query4Corners3D xM a₁ b₁ a₂ b₂).eval f
    p ∈ ({![xM, a₁, a₂], ![xM, a₁, b₂], ![xM, b₁, a₂], ![xM, b₁, b₂]} :
      Set (GridLattice n 3)) ∧ (p ≤ f p ∨ f p ≤ p) := by
  dsimp only [query4Corners3D]; rw [QueryDecisionTree.eval_node]
  by_cases h00 : is3DUpOrDownVal ![xM, a₁, a₂] (f ![xM, a₁, a₂])
  · simp only [h00, ↓reduceIte, QueryDecisionTree.eval_leaf]
    exact ⟨by simp, of_decide_eq_true h00⟩
  · simp only [h00, Bool.false_eq_true, ↓reduceIte, QueryDecisionTree.eval_node]
    by_cases h01 : is3DUpOrDownVal ![xM, a₁, b₂] (f ![xM, a₁, b₂])
    · simp only [h01, ↓reduceIte, QueryDecisionTree.eval_leaf]
      exact ⟨by simp, of_decide_eq_true h01⟩
    · simp only [h01, Bool.false_eq_true, ↓reduceIte, QueryDecisionTree.eval_node]
      by_cases h10 : is3DUpOrDownVal ![xM, b₁, a₂] (f ![xM, b₁, a₂])
      · simp only [h10, ↓reduceIte, QueryDecisionTree.eval_leaf]
        exact ⟨by simp, of_decide_eq_true h10⟩
      · simp only [h10, Bool.false_eq_true, ↓reduceIte, QueryDecisionTree.eval_leaf]
        rcases hex with ⟨p, hp_mem, hp_ok⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_mem
        rcases hp_mem with rfl | rfl | rfl | rfl
        · exact absurd (decide_eq_true hp_ok) h00
        · exact absurd (decide_eq_true hp_ok) h01
        · exact absurd (decide_eq_true hp_ok) h10
        · exact ⟨by simp, hp_ok⟩

/-- State of the Chen–Li 4-witness box `[a₁, b₁] × [a₂, b₂]` on slice `x_0 = x_M`. -/
private structure SliceBoxState (n : ℕ) where
  a₁ : Fin n
  b₁ : Fin n
  a₂ : Fin n
  b₂ : Fin n
  /-- Optional witness `z_{u1} ≤ b₂` when `a₁ > u₁` (`g₀ < xM`, `g₁ ≥ a₁`). -/
  u1z : Option (Fin n)
  /-- Optional witness `y_{u2} ≤ b₁` when `a₂ > u₂` (`g₀ < xM`, `g₂ ≥ a₂`). -/
  u2y : Option (Fin n)
  /-- Optional witness `z_{d1} ≥ a₂` when `b₁ < d₁` (`g₀ ≥ xM`, `g₁ ≤ b₁`). -/
  d1z : Option (Fin n)
  /-- Optional witness `y_{d2} ≥ a₁` when `b₂ < d₂` (`g₀ ≥ xM`, `g₂ ≤ b₂`). -/
  d2y : Option (Fin n)

/-- Validity invariant of a `SliceBoxState` on `[u₁, d₁] × [u₂, d₂]` at slice `xM`. -/
private def SliceBoxValid {n : ℕ} (f : GridLattice n 3 → GridLattice n 3)
    (xM u₁ d₁ u₂ d₂ : Fin n) (st : SliceBoxState n) : Prop :=
  u₁ ≤ st.a₁ ∧ st.a₁ ≤ st.b₁ ∧ st.b₁ ≤ d₁ ∧
  u₂ ≤ st.a₂ ∧ st.a₂ ≤ st.b₂ ∧ st.b₂ ≤ d₂ ∧
  (st.a₁ = u₁ ∨ ∃ z, st.u1z = some z ∧ z ≤ st.b₂ ∧
    f ![xM, st.a₁, z] 0 < xM ∧ st.a₁ ≤ f ![xM, st.a₁, z] 1) ∧
  (st.a₂ = u₂ ∨ ∃ y, st.u2y = some y ∧ y ≤ st.b₁ ∧
    f ![xM, y, st.a₂] 0 < xM ∧ st.a₂ ≤ f ![xM, y, st.a₂] 2) ∧
  (st.b₁ = d₁ ∨ ∃ z, st.d1z = some z ∧ st.a₂ ≤ z ∧
    xM ≤ f ![xM, st.b₁, z] 0 ∧ f ![xM, st.b₁, z] 1 ≤ st.b₁) ∧
  (st.b₂ = d₂ ∨ ∃ y, st.d2y = some y ∧ st.a₁ ≤ y ∧
    xM ≤ f ![xM, y, st.b₂] 0 ∧ f ![xM, y, st.b₂] 2 ≤ st.b₂)

/-- Fundamental boundary exclusion rules of a valid `SliceBoxState`. -/
private theorem sliceBoxValid_no_plus_at_a1 {n : ℕ} {f : GridLattice n 3 → GridLattice n 3}
    (hf : Monotone f) {xM u₁ d₁ u₂ d₂ : Fin n} (st : SliceBoxState n)
    (hval : SliceBoxValid f xM u₁ d₁ u₂ d₂ st)
    (hfu : ∀ z ∈ Set.Icc u₂ d₂, u₁ ≤ f ![xM, u₁, z] 1)
    (z : Fin n) (hz1 : st.a₂ ≤ z) (hz2 : z ≤ st.b₂) :
    ¬ (xM ≤ f ![xM, st.a₁, z] 0 ∧ f ![xM, st.a₁, z] 1 < st.a₁) := by
  rintro ⟨hg0, hg1⟩
  rcases hval.2.2.2.2.2.2.1 with ha1_eq | ⟨zu, _, hzu_le, hzu0, hzu1⟩
  · subst ha1_eq
    exact not_le_of_gt hg1 (hfu z ⟨hval.2.2.2.1.trans hz1, hz2.trans hval.2.2.2.2.2.1⟩)
  · by_cases hle : z ≤ zu
    · have hm : ![xM, st.a₁, z] ≤ ![xM, st.a₁, zu] := fun i ↦ by fin_cases i <;> simp [hle]
      exact not_lt_of_ge (hg0.trans (hf hm 0)) hzu0
    · have hm : ![xM, st.a₁, zu] ≤ ![xM, st.a₁, z] := fun i ↦ by
        fin_cases i <;> simp [le_of_not_ge hle]
      exact not_le_of_gt hg1 (hzu1.trans (hf hm 1))

private theorem sliceBoxValid_no_plus_at_a2 {n : ℕ} {f : GridLattice n 3 → GridLattice n 3}
    (hf : Monotone f) {xM u₁ d₁ u₂ d₂ : Fin n} (st : SliceBoxState n)
    (hval : SliceBoxValid f xM u₁ d₁ u₂ d₂ st)
    (hfu : ∀ y ∈ Set.Icc u₁ d₁, u₂ ≤ f ![xM, y, u₂] 2)
    (y : Fin n) (hy1 : st.a₁ ≤ y) (hy2 : y ≤ st.b₁) :
    ¬ (xM ≤ f ![xM, y, st.a₂] 0 ∧ f ![xM, y, st.a₂] 2 < st.a₂) := by
  rintro ⟨hg0, hg2⟩
  rcases hval.2.2.2.2.2.2.2.1 with ha2_eq | ⟨yu, _, hyu_le, hyu0, hyu2⟩
  · subst ha2_eq
    exact not_le_of_gt hg2 (hfu y ⟨hval.1.trans hy1, hy2.trans hval.2.2.1⟩)
  · by_cases hle : y ≤ yu
    · have hm : ![xM, y, st.a₂] ≤ ![xM, yu, st.a₂] := fun i ↦ by fin_cases i <;> simp [hle]
      exact not_lt_of_ge (hg0.trans (hf hm 0)) hyu0
    · have hm : ![xM, yu, st.a₂] ≤ ![xM, y, st.a₂] := fun i ↦ by
        fin_cases i <;> simp [le_of_not_ge hle]
      exact not_le_of_gt hg2 (hyu2.trans (hf hm 2))

private theorem sliceBoxValid_no_minus_at_b1 {n : ℕ} {f : GridLattice n 3 → GridLattice n 3}
    (hf : Monotone f) {xM u₁ d₁ u₂ d₂ : Fin n} (st : SliceBoxState n)
    (hval : SliceBoxValid f xM u₁ d₁ u₂ d₂ st)
    (hfd : ∀ z ∈ Set.Icc u₂ d₂, f ![xM, d₁, z] 1 ≤ d₁)
    (z : Fin n) (hz1 : st.a₂ ≤ z) (hz2 : z ≤ st.b₂) :
    ¬ (f ![xM, st.b₁, z] 0 < xM ∧ st.b₁ < f ![xM, st.b₁, z] 1) := by
  rintro ⟨hg0, hg1⟩
  rcases hval.2.2.2.2.2.2.2.2.1 with hb1_eq | ⟨zd, _, hzd_ge, hzd0, hzd1⟩
  · subst hb1_eq
    exact not_le_of_gt hg1 (hfd z ⟨hval.2.2.2.1.trans hz1, hz2.trans hval.2.2.2.2.2.1⟩)
  · by_cases hle : zd ≤ z
    · have hm : ![xM, st.b₁, zd] ≤ ![xM, st.b₁, z] := fun i ↦ by fin_cases i <;> simp [hle]
      exact not_lt_of_ge (hzd0.trans (hf hm 0)) hg0
    · have hm : ![xM, st.b₁, z] ≤ ![xM, st.b₁, zd] := fun i ↦ by
        fin_cases i <;> simp [le_of_not_ge hle]
      exact not_le_of_gt hg1 ((hf hm 1).trans hzd1)

private theorem sliceBoxValid_no_minus_at_b2 {n : ℕ} {f : GridLattice n 3 → GridLattice n 3}
    (hf : Monotone f) {xM u₁ d₁ u₂ d₂ : Fin n} (st : SliceBoxState n)
    (hval : SliceBoxValid f xM u₁ d₁ u₂ d₂ st)
    (hfd : ∀ y ∈ Set.Icc u₁ d₁, f ![xM, y, d₂] 2 ≤ d₂)
    (y : Fin n) (hy1 : st.a₁ ≤ y) (hy2 : y ≤ st.b₁) :
    ¬ (f ![xM, y, st.b₂] 0 < xM ∧ st.b₂ < f ![xM, y, st.b₂] 2) := by
  rintro ⟨hg0, hg2⟩
  rcases hval.2.2.2.2.2.2.2.2.2 with hb2_eq | ⟨yd, _, hyd_ge, hyd0, hyd2⟩
  · subst hb2_eq
    exact not_le_of_gt hg2 (hfd y ⟨hval.1.trans hy1, hy2.trans hval.2.2.1⟩)
  · by_cases hle : yd ≤ y
    · have hm : ![xM, yd, st.b₂] ≤ ![xM, y, st.b₂] := fun i ↦ by fin_cases i <;> simp [hle]
      exact not_lt_of_ge (hyd0.trans (hf hm 0)) hg0
    · have hm : ![xM, y, st.b₂] ≤ ![xM, yd, st.b₂] := fun i ↦ by
        fin_cases i <;> simp [le_of_not_ge hle]
      exact not_le_of_gt hg2 ((hf hm 2).trans hyd2)

/-- Unit-square termination theorem: when `b₁ - a₁ ≤ 1` and `b₂ - a₂ ≤ 1`, at least one of the 4
corners of `[a₁, b₁] × [a₂, b₂]` on slice `x_M` is a 3D up-point or 3D down-point! -/
private theorem sliceBoxValid_exists_corner_up_or_down {n : ℕ}
    {f : GridLattice n 3 → GridLattice n 3} (hf : Monotone f)
    {xM u₁ d₁ u₂ d₂ : Fin n} (st : SliceBoxState n)
    (hval : SliceBoxValid f xM u₁ d₁ u₂ d₂ st)
    (hfu1 : ∀ z ∈ Set.Icc u₂ d₂, u₁ ≤ f ![xM, u₁, z] 1)
    (hfu2 : ∀ y ∈ Set.Icc u₁ d₁, u₂ ≤ f ![xM, y, u₂] 2)
    (hfd1 : ∀ z ∈ Set.Icc u₂ d₂, f ![xM, d₁, z] 1 ≤ d₁)
    (hfd2 : ∀ y ∈ Set.Icc u₁ d₁, f ![xM, y, d₂] 2 ≤ d₂)
    (hw1 : st.b₁.val - st.a₁.val ≤ 1)
    (hw2 : st.b₂.val - st.a₂.val ≤ 1) :
    ∃ p ∈ ({![xM, st.a₁, st.a₂], ![xM, st.a₁, st.b₂], ![xM, st.b₁, st.a₂],
        ![xM, st.b₁, st.b₂]} : Set (GridLattice n 3)), p ≤ f p ∨ f p ≤ p := by
  have ha1b1 : st.a₁ ≤ st.b₁ := hval.2.1
  have ha2b2 : st.a₂ ≤ st.b₂ := hval.2.2.2.2.1
  have hno_pa1 := sliceBoxValid_no_plus_at_a1 hf st hval hfu1
  have hno_pa2 := sliceBoxValid_no_plus_at_a2 hf st hval hfu2
  have hno_mb1 := sliceBoxValid_no_minus_at_b1 hf st hval hfd1
  have hno_mb2 := sliceBoxValid_no_minus_at_b2 hf st hval hfd2
  by_contra hnone
  push Not at hnone
  have hn00 := hnone ![xM, st.a₁, st.a₂] (by simp)
  have hn01 := hnone ![xM, st.a₁, st.b₂] (by simp)
  have hn10 := hnone ![xM, st.b₁, st.a₂] (by simp)
  have hn11 := hnone ![xM, st.b₁, st.b₂] (by simp)
  have hup_iff (y z : Fin n) :
      ![xM, y, z] ≤ f ![xM, y, z] ↔
        xM ≤ f ![xM, y, z] 0 ∧ y ≤ f ![xM, y, z] 1 ∧ z ≤ f ![xM, y, z] 2 :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  have hdn_iff (y z : Fin n) :
      f ![xM, y, z] ≤ ![xM, y, z] ↔
        f ![xM, y, z] 0 ≤ xM ∧ f ![xM, y, z] 1 ≤ y ∧ f ![xM, y, z] 2 ≤ z :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  -- Step 1: `f ![xM, a₁, a₂] 0 < xM`
  have h00_lt : f ![xM, st.a₁, st.a₂] 0 < xM := by
    by_contra hge
    have hge' := not_lt.mp hge
    have hg1 : st.a₁ ≤ f ![xM, st.a₁, st.a₂] 1 :=
      not_lt.mp fun hlt ↦ hno_pa1 st.a₂ le_rfl ha2b2 ⟨hge', hlt⟩
    have hg2 : st.a₂ ≤ f ![xM, st.a₁, st.a₂] 2 :=
      not_lt.mp fun hlt ↦ hno_pa2 st.a₁ le_rfl ha1b1 ⟨hge', hlt⟩
    exact hn00.1 ((hup_iff _ _).mpr ⟨hge', hg1, hg2⟩)
  -- Step 2: `xM ≤ f ![xM, b₁, b₂] 0`
  have h11_ge : xM ≤ f ![xM, st.b₁, st.b₂] 0 := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    have hg1 : f ![xM, st.b₁, st.b₂] 1 ≤ st.b₁ :=
      not_lt.mp fun hgt ↦ hno_mb1 st.b₂ ha2b2 le_rfl ⟨hlt', hgt⟩
    have hg2 : f ![xM, st.b₁, st.b₂] 2 ≤ st.b₂ :=
      not_lt.mp fun hgt ↦ hno_mb2 st.b₁ ha1b1 le_rfl ⟨hlt', hgt⟩
    exact hn11.2 ((hdn_iff _ _).mpr ⟨hlt'.le, hg1, hg2⟩)
  -- Step 3: At `(a₁, a₂)`, either `a₁ < f₁` or `a₂ < f₂`
  have h00_gt : st.a₁ < f ![xM, st.a₁, st.a₂] 1 ∨ st.a₂ < f ![xM, st.a₁, st.a₂] 2 := by
    by_contra hboth
    push Not at hboth
    exact hn00.2 ((hdn_iff _ _).mpr ⟨h00_lt.le, hboth.1, hboth.2⟩)
  rcases h00_gt with hg1_00 | hg2_00
  · -- Branch A: `a₁ < f ![xM, a₁, a₂] 1`, so `a₁ < b₁` (hence `b₁ = a₁ + 1`)
    have ha1_lt_b1 : st.a₁ < st.b₁ := by
      by_contra hge
      have heq : st.a₁ = st.b₁ := le_antisymm ha1b1 (not_lt.mp hge)
      rw [heq] at h00_lt hg1_00
      exact hno_mb1 st.a₂ le_rfl ha2b2 ⟨h00_lt, hg1_00⟩
    have hm_00_10 : ![xM, st.a₁, st.a₂] ≤ ![xM, st.b₁, st.a₂] :=
      fun i ↦ by fin_cases i <;> simp [ha1b1]
    have h10_g1 : st.b₁ ≤ f ![xM, st.b₁, st.a₂] 1 := Fin.le_iff_val_le_val.mpr (by
      have h1 : st.a₁.val < (f ![xM, st.a₁, st.a₂] 1).val := hg1_00
      have h2 : (f ![xM, st.a₁, st.a₂] 1).val ≤ (f ![xM, st.b₁, st.a₂] 1).val := hf hm_00_10 1
      omega)
    have h10_lt : f ![xM, st.b₁, st.a₂] 0 < xM := by
      by_contra hge
      have hge' := not_lt.mp hge
      have hg2 : st.a₂ ≤ f ![xM, st.b₁, st.a₂] 2 :=
        not_lt.mp fun hlt ↦ hno_pa2 st.b₁ ha1b1 le_rfl ⟨hge', hlt⟩
      exact hn10.1 ((hup_iff _ _).mpr ⟨hge', h10_g1, hg2⟩)
    have h10_g1_le : f ![xM, st.b₁, st.a₂] 1 ≤ st.b₁ :=
      not_lt.mp fun hgt ↦ hno_mb1 st.a₂ le_rfl ha2b2 ⟨h10_lt, hgt⟩
    have h10_g2_gt : st.a₂ < f ![xM, st.b₁, st.a₂] 2 := by
      by_contra hle
      exact hn10.2 ((hdn_iff _ _).mpr ⟨h10_lt.le, h10_g1_le, not_lt.mp hle⟩)
    have ha2_lt_b2 : st.a₂ < st.b₂ := by
      by_contra hge
      have heq : st.a₂ = st.b₂ := le_antisymm ha2b2 (not_lt.mp hge)
      rw [heq] at h10_lt h10_g2_gt
      exact hno_mb2 st.b₁ ha1b1 le_rfl ⟨h10_lt, h10_g2_gt⟩
    have hm_10_11 : ![xM, st.b₁, st.a₂] ≤ ![xM, st.b₁, st.b₂] :=
      fun i ↦ by fin_cases i <;> simp [ha2b2]
    have h11_g1 : st.b₁ ≤ f ![xM, st.b₁, st.b₂] 1 := h10_g1.trans (hf hm_10_11 1)
    have h11_g2 : st.b₂ ≤ f ![xM, st.b₁, st.b₂] 2 := Fin.le_iff_val_le_val.mpr (by
      have h1 : st.a₂.val < (f ![xM, st.b₁, st.a₂] 2).val := h10_g2_gt
      have h2 : (f ![xM, st.b₁, st.a₂] 2).val ≤ (f ![xM, st.b₁, st.b₂] 2).val := hf hm_10_11 2
      omega)
    exact hn11.1 ((hup_iff _ _).mpr ⟨h11_ge, h11_g1, h11_g2⟩)
  · -- Branch B (symmetric): `a₂ < f ![xM, a₁, a₂] 2`, so `a₂ < b₂` (hence `b₂ = a₂ + 1`)
    have ha2_lt_b2 : st.a₂ < st.b₂ := by
      by_contra hge
      have heq : st.a₂ = st.b₂ := le_antisymm ha2b2 (not_lt.mp hge)
      rw [heq] at h00_lt hg2_00
      exact hno_mb2 st.a₁ le_rfl ha1b1 ⟨h00_lt, hg2_00⟩
    have hm_00_01 : ![xM, st.a₁, st.a₂] ≤ ![xM, st.a₁, st.b₂] :=
      fun i ↦ by fin_cases i <;> simp [ha2b2]
    have h01_g2 : st.b₂ ≤ f ![xM, st.a₁, st.b₂] 2 := Fin.le_iff_val_le_val.mpr (by
      have h1 : st.a₂.val < (f ![xM, st.a₁, st.a₂] 2).val := hg2_00
      have h2 : (f ![xM, st.a₁, st.a₂] 2).val ≤ (f ![xM, st.a₁, st.b₂] 2).val := hf hm_00_01 2
      omega)
    have h01_lt : f ![xM, st.a₁, st.b₂] 0 < xM := by
      by_contra hge
      have hge' := not_lt.mp hge
      have hg1 : st.a₁ ≤ f ![xM, st.a₁, st.b₂] 1 :=
        not_lt.mp fun hlt ↦ hno_pa1 st.b₂ ha2b2 le_rfl ⟨hge', hlt⟩
      exact hn01.1 ((hup_iff _ _).mpr ⟨hge', hg1, h01_g2⟩)
    have h01_g2_le : f ![xM, st.a₁, st.b₂] 2 ≤ st.b₂ :=
      not_lt.mp fun hgt ↦ hno_mb2 st.a₁ le_rfl ha1b1 ⟨h01_lt, hgt⟩
    have h01_g1_gt : st.a₁ < f ![xM, st.a₁, st.b₂] 1 := by
      by_contra hle
      exact hn01.2 ((hdn_iff _ _).mpr ⟨h01_lt.le, not_lt.mp hle, h01_g2_le⟩)
    have hm_01_11 : ![xM, st.a₁, st.b₂] ≤ ![xM, st.b₁, st.b₂] :=
      fun i ↦ by fin_cases i <;> simp [ha1b1]
    have h11_g2 : st.b₂ ≤ f ![xM, st.b₁, st.b₂] 2 := h01_g2.trans (hf hm_01_11 2)
    have h11_g1 : st.b₁ ≤ f ![xM, st.b₁, st.b₂] 1 := Fin.le_iff_val_le_val.mpr (by
      have h1 : st.a₁.val < (f ![xM, st.a₁, st.b₂] 1).val := h01_g1_gt
      have h2 : (f ![xM, st.a₁, st.b₂] 1).val ≤ (f ![xM, st.b₁, st.b₂] 1).val := hf hm_01_11 1
      omega)
    exact hn11.1 ((hup_iff _ _).mpr ⟨h11_ge, h11_g1, h11_g2⟩)

/-- Helper update step for `a₁' := ym` (`g₀(m) < xM`, `ym ≤ g₁(m)`), repairing `d2y` via at most
`1` query at `![xM, ym, b₂]` if `d2y = some yd` with `yd < ym`. -/
private def updateA1Step {n : ℕ} (xM : Fin n) (st : SliceBoxState n) (ym zm : Fin n)
    (k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)) :
    QueryDecisionTree (GridLattice n 3) (GridLattice n 3) (GridLattice n 3) :=
  match st.d2y with
  | some yd =>
    if yd < ym then
      let Q : GridLattice n 3 := ![xM, ym, st.b₂]
      .node Q fun fQ ↦
        if is3DUpOrDownVal Q fQ then .leaf Q
        else k { st with a₁ := ym, u1z := some zm, d2y := some ym }
    else
      k { st with a₁ := ym, u1z := some zm }
  | none =>
    k { st with a₁ := ym, u1z := some zm }

/-- Helper update step for `a₂' := zm` (`g₀(m) < xM`, `zm ≤ g₂(m)`), repairing `d1z` via at most
`1` query at `![xM, b₁, zm]` if `d1z = some zd` with `zd < zm`. -/
private def updateA2Step {n : ℕ} (xM : Fin n) (st : SliceBoxState n) (ym zm : Fin n)
    (k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)) :
    QueryDecisionTree (GridLattice n 3) (GridLattice n 3) (GridLattice n 3) :=
  match st.d1z with
  | some zd =>
    if zd < zm then
      let Q : GridLattice n 3 := ![xM, st.b₁, zm]
      .node Q fun fQ ↦
        if is3DUpOrDownVal Q fQ then .leaf Q
        else k { st with a₂ := zm, u2y := some ym, d1z := some zm }
    else
      k { st with a₂ := zm, u2y := some ym }
  | none =>
    k { st with a₂ := zm, u2y := some ym }

/-- Helper update step for `b₁' := ym` (`xM ≤ g₀(m)`, `g₁(m) ≤ ym`), repairing `u2y` via at most
`1` query at `![xM, ym, a₂]` if `u2y = some yu` with `ym < yu`. -/
private def updateB1Step {n : ℕ} (xM : Fin n) (st : SliceBoxState n) (ym zm : Fin n)
    (k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)) :
    QueryDecisionTree (GridLattice n 3) (GridLattice n 3) (GridLattice n 3) :=
  match st.u2y with
  | some yu =>
    if ym < yu then
      let Q : GridLattice n 3 := ![xM, ym, st.a₂]
      .node Q fun fQ ↦
        if is3DUpOrDownVal Q fQ then .leaf Q
        else k { st with b₁ := ym, d1z := some zm, u2y := some ym }
    else
      k { st with b₁ := ym, d1z := some zm }
  | none =>
    k { st with b₁ := ym, d1z := some zm }

/-- Helper update step for `b₂' := zm` (`xM ≤ g₀(m)`, `g₂(m) ≤ zm`), repairing `u1z` via at most
`1` query at `![xM, a₁, zm]` if `u1z = some zu` with `zm < zu`. -/
private def updateB2Step {n : ℕ} (xM : Fin n) (st : SliceBoxState n) (ym zm : Fin n)
    (k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)) :
    QueryDecisionTree (GridLattice n 3) (GridLattice n 3) (GridLattice n 3) :=
  match st.u1z with
  | some zu =>
    if zm < zu then
      let Q : GridLattice n 3 := ![xM, st.a₁, zm]
      .node Q fun fQ ↦
        if is3DUpOrDownVal Q fQ then .leaf Q
        else k { st with b₂ := zm, d2y := some ym, u1z := some zm }
    else
      k { st with b₂ := zm, d2y := some ym }
  | none =>
    k { st with b₂ := zm, d2y := some ym }

/-- 2D-slice `O(log n)` query decision tree (`slice3DTree`): given potential budget `sFuel`,
returns a 3D up-point or 3D down-point in `{xM} × [u₁, d₁] × [u₂, d₂]` in `3 * sFuel + 4`
queries. -/
private def slice3DTree {n : ℕ} (xM : Fin n) :
    ℕ → SliceBoxState n →
      QueryDecisionTree (GridLattice n 3) (GridLattice n 3) (GridLattice n 3)
  | 0, st => query4Corners3D xM st.a₁ st.b₁ st.a₂ st.b₂
  | sFuel + 1, st =>
    if hsmall : st.b₁.val - st.a₁.val ≤ 1 ∧ st.b₂.val - st.a₂.val ≤ 1 then
      query4Corners3D xM st.a₁ st.b₁ st.a₂ st.b₂
    else
      let ym : Fin n :=
        if st.b₁.val - st.a₁.val ≥ 2 then
          ⟨(st.a₁.val + st.b₁.val) / 2, by have := st.a₁.isLt; have := st.b₁.isLt; omega⟩
        else st.a₁
      let zm : Fin n :=
        if st.b₂.val - st.a₂.val ≥ 2 then
          ⟨(st.a₂.val + st.b₂.val) / 2, by have := st.a₂.isLt; have := st.b₂.isLt; omega⟩
        else st.a₂
      let m : GridLattice n 3 := ![xM, ym, zm]
      .node m fun fm ↦
        if is3DUpOrDownVal m fm then .leaf m
        else if fm 0 < xM then
          if ym < fm 1 then
            if ym = st.a₁ then
              let m2 : GridLattice n 3 := ![xM, st.b₁, zm]
              .node m2 fun fm2 ↦
                if is3DUpOrDownVal m2 fm2 then .leaf m2
                else if fm2 0 < xM then
                  updateA1Step xM st st.b₁ zm (slice3DTree xM sFuel)
                else
                  updateB2Step xM st st.b₁ zm (slice3DTree xM sFuel)
            else
              updateA1Step xM st ym zm (slice3DTree xM sFuel)
          else
            if zm = st.a₂ then
              let m2 : GridLattice n 3 := ![xM, ym, st.b₂]
              .node m2 fun fm2 ↦
                if is3DUpOrDownVal m2 fm2 then .leaf m2
                else if fm2 0 < xM then
                  updateA2Step xM st ym st.b₂ (slice3DTree xM sFuel)
                else
                  updateB1Step xM st ym st.b₂ (slice3DTree xM sFuel)
            else
              updateA2Step xM st ym zm (slice3DTree xM sFuel)
        else
          if fm 1 < ym then
            updateB1Step xM st ym zm (slice3DTree xM sFuel)
          else
            updateB2Step xM st ym zm (slice3DTree xM sFuel)

private theorem updateA1Step_depthLe {n : ℕ} (xM : Fin n) (st : SliceBoxState n) (ym zm : Fin n)
    {D : ℕ} {k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)} (hk : ∀ st', (k st').depthLe D) :
    (updateA1Step xM st ym zm k).depthLe (D + 1) := by
  unfold updateA1Step
  cases st.d2y with
  | none => exact QueryDecisionTree.depthLe_mono (hk _) (Nat.le_succ D)
  | some yd =>
    dsimp only; split_ifs
    · intro fQ; dsimp only; split_ifs
      · trivial
      · exact hk _
    · exact QueryDecisionTree.depthLe_mono (hk _) (Nat.le_succ D)

private theorem updateA2Step_depthLe {n : ℕ} (xM : Fin n) (st : SliceBoxState n) (ym zm : Fin n)
    {D : ℕ} {k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)} (hk : ∀ st', (k st').depthLe D) :
    (updateA2Step xM st ym zm k).depthLe (D + 1) := by
  unfold updateA2Step
  cases st.d1z with
  | none => exact QueryDecisionTree.depthLe_mono (hk _) (Nat.le_succ D)
  | some zd =>
    dsimp only; split_ifs
    · intro fQ; dsimp only; split_ifs
      · trivial
      · exact hk _
    · exact QueryDecisionTree.depthLe_mono (hk _) (Nat.le_succ D)

private theorem updateB1Step_depthLe {n : ℕ} (xM : Fin n) (st : SliceBoxState n) (ym zm : Fin n)
    {D : ℕ} {k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)} (hk : ∀ st', (k st').depthLe D) :
    (updateB1Step xM st ym zm k).depthLe (D + 1) := by
  unfold updateB1Step
  cases st.u2y with
  | none => exact QueryDecisionTree.depthLe_mono (hk _) (Nat.le_succ D)
  | some yu =>
    dsimp only; split_ifs
    · intro fQ; dsimp only; split_ifs
      · trivial
      · exact hk _
    · exact QueryDecisionTree.depthLe_mono (hk _) (Nat.le_succ D)

private theorem updateB2Step_depthLe {n : ℕ} (xM : Fin n) (st : SliceBoxState n) (ym zm : Fin n)
    {D : ℕ} {k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)} (hk : ∀ st', (k st').depthLe D) :
    (updateB2Step xM st ym zm k).depthLe (D + 1) := by
  unfold updateB2Step
  cases st.u1z with
  | none => exact QueryDecisionTree.depthLe_mono (hk _) (Nat.le_succ D)
  | some zu =>
    dsimp only; split_ifs
    · intro fQ; dsimp only; split_ifs
      · trivial
      · exact hk _
    · exact QueryDecisionTree.depthLe_mono (hk _) (Nat.le_succ D)

private theorem slice3DTree_depthLe {n : ℕ} (xM : Fin n) (sFuel : ℕ) (st : SliceBoxState n) :
    (slice3DTree xM sFuel st).depthLe (3 * sFuel + 4) := by
  induction sFuel generalizing st with
  | zero => exact query4Corners3D_depthLe xM st.a₁ st.b₁ st.a₂ st.b₂
  | succ sFuel ih =>
    rw [slice3DTree]
    by_cases hsmall : st.b₁.val - st.a₁.val ≤ 1 ∧ st.b₂.val - st.a₂.val ≤ 1
    · rw [dite_eq_left hsmall]
      exact QueryDecisionTree.depthLe_mono
        (query4Corners3D_depthLe xM st.a₁ st.b₁ st.a₂ st.b₂) (by omega)
    · rw [dite_eq_right hsmall]
      rw [show 3 * (sFuel + 1) + 4 = (3 * sFuel + 4 + 2) + 1 by ring]
      rw [QueryDecisionTree.depthLe_node_succ]
      set ym : Fin n :=
        if st.b₁.val - st.a₁.val ≥ 2 then
          ⟨(st.a₁.val + st.b₁.val) / 2, by have := st.a₁.isLt; have := st.b₁.isLt; omega⟩
        else st.a₁
      set zm : Fin n :=
        if st.b₂.val - st.a₂.val ≥ 2 then
          ⟨(st.a₂.val + st.b₂.val) / 2, by have := st.a₂.isLt; have := st.b₂.isLt; omega⟩
        else st.a₂
      intro fm; split_ifs
      · exact QueryDecisionTree.depthLe_leaf _ _
      · rw [QueryDecisionTree.depthLe_node_succ]; intro fm2; split_ifs
        · exact QueryDecisionTree.depthLe_leaf _ _
        · exact updateA1Step_depthLe xM st st.b₁ zm ih
        · exact updateB2Step_depthLe xM st st.b₁ zm ih
      · exact QueryDecisionTree.depthLe_mono (updateA1Step_depthLe xM st ym zm ih) (Nat.le_succ _)
      · rw [QueryDecisionTree.depthLe_node_succ]; intro fm2; split_ifs
        · exact QueryDecisionTree.depthLe_leaf _ _
        · exact updateA2Step_depthLe xM st ym st.b₂ ih
        · exact updateB1Step_depthLe xM st ym st.b₂ ih
      · exact QueryDecisionTree.depthLe_mono (updateA2Step_depthLe xM st ym zm ih) (Nat.le_succ _)
      · exact QueryDecisionTree.depthLe_mono (updateB1Step_depthLe xM st ym zm ih) (Nat.le_succ _)
      · exact QueryDecisionTree.depthLe_mono (updateB2Step_depthLe xM st ym zm ih) (Nat.le_succ _)

private theorem updateA1Step_spec {n : ℕ} {f : GridLattice n 3 → GridLattice n 3}
    (hf : Monotone f) {xM u₁ d₁ u₂ d₂ : Fin n} (st : SliceBoxState n)
    (hval : SliceBoxValid f xM u₁ d₁ u₂ d₂ st)
    (ym zm : Fin n) (hym1 : st.a₁ ≤ ym) (hym2 : ym ≤ st.b₁)
    (_hzm1 : st.a₂ ≤ zm) (hzm2 : zm ≤ st.b₂)
    (hfm0 : f ![xM, ym, zm] 0 < xM) (hfm1 : ym ≤ f ![xM, ym, zm] 1)
    {k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)}
    {P : GridLattice n 3 → Prop}
    (hwin : ∀ q : GridLattice n 3, q 0 = xM → u₁ ≤ q 1 → q 1 ≤ d₁ → u₂ ≤ q 2 → q 2 ≤ d₂ →
      (q ≤ f q ∨ f q ≤ q) → P q)
    (hk : ∀ st', SliceBoxValid f xM u₁ d₁ u₂ d₂ st' →
      st'.a₁ = ym → st'.b₁ = st.b₁ → st'.a₂ = st.a₂ → st'.b₂ = st.b₂ →
      P ((k st').eval f)) :
    P ((updateA1Step xM st ym zm k).eval f) := by
  dsimp only [updateA1Step]
  rcases hd2y : st.d2y with _ | yd
  · dsimp only
    refine hk { st with a₁ := ym, u1z := some zm, d2y := none } ?_ rfl rfl rfl rfl
    refine ⟨hval.1.trans hym1, hym2, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1, hval.2.2.2.2.2.1,
      Or.inr ⟨zm, rfl, hzm2, hfm0, hfm1⟩, hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1, ?_⟩
    rcases hval.2.2.2.2.2.2.2.2.2 with hb2 | ⟨y, hy, _⟩
    · exact Or.inl hb2
    · rw [hd2y] at hy; cases hy
  · dsimp only
    by_cases hlt : yd < ym
    · simp only [hlt, ↓reduceIte, QueryDecisionTree.eval_node]
      set Q : GridLattice n 3 := ![xM, ym, st.b₂]
      by_cases hQ : is3DUpOrDownVal Q (f Q)
      · simp only [hQ, ↓reduceIte, QueryDecisionTree.eval_leaf]
        exact hwin Q rfl (hval.1.trans hym1) (hym2.trans hval.2.2.1)
          (hval.2.2.2.1.trans hval.2.2.2.2.1) hval.2.2.2.2.2.1 (of_decide_eq_true hQ)
      · simp only [hQ, Bool.false_eq_true, ↓reduceIte]
        refine hk { st with a₁ := ym, u1z := some zm, d2y := some ym } ?_ rfl rfl rfl rfl
        refine ⟨hval.1.trans hym1, hym2, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1,
          hval.2.2.2.2.2.1, Or.inr ⟨zm, rfl, hzm2, hfm0, hfm1⟩, hval.2.2.2.2.2.2.2.1,
          hval.2.2.2.2.2.2.2.2.1, ?_⟩
        rcases hval.2.2.2.2.2.2.2.2.2 with hb2 | ⟨y', hy', _, hyd0, hyd2⟩
        · exact Or.inl hb2
        · rw [hd2y] at hy'; injection hy' with hy_eq; subst hy_eq
          have hm1 : ![xM, ym, zm] ≤ Q := fun i ↦ by fin_cases i <;> simp [Q, hzm2]
          have hm2 : ![xM, yd, st.b₂] ≤ Q := fun i ↦ by fin_cases i <;> simp [Q, hlt.le]
          have hQ0 : xM ≤ f Q 0 := hyd0.trans (hf hm2 0)
          have hQ1 : ym ≤ f Q 1 := hfm1.trans (hf hm1 1)
          have hQ2 : f Q 2 ≤ st.b₂ := by
            by_contra hgt
            have hupQ : Q ≤ f Q := fun i ↦ by
              fin_cases i
              · exact hQ0
              · exact hQ1
              · exact (not_le.mp hgt).le
            exact hQ (decide_eq_true (Or.inl hupQ))
          exact Or.inr ⟨ym, rfl, le_rfl, hQ0, hQ2⟩
    · simp only [hlt, ↓reduceIte]
      refine hk { st with a₁ := ym, u1z := some zm, d2y := some yd } ?_ rfl rfl rfl rfl
      refine ⟨hval.1.trans hym1, hym2, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1,
        hval.2.2.2.2.2.1, Or.inr ⟨zm, rfl, hzm2, hfm0, hfm1⟩, hval.2.2.2.2.2.2.2.1,
        hval.2.2.2.2.2.2.2.2.1, ?_⟩
      rcases hval.2.2.2.2.2.2.2.2.2 with hb2 | ⟨y', hy', _, hyd0, hyd2⟩
      · exact Or.inl hb2
      · rw [hd2y] at hy'; injection hy' with hy_eq; subst hy_eq
        exact Or.inr ⟨yd, rfl, not_lt.mp hlt, hyd0, hyd2⟩

private theorem updateA2Step_spec {n : ℕ} {f : GridLattice n 3 → GridLattice n 3}
    (hf : Monotone f) {xM u₁ d₁ u₂ d₂ : Fin n} (st : SliceBoxState n)
    (hval : SliceBoxValid f xM u₁ d₁ u₂ d₂ st)
    (ym zm : Fin n) (_hym1 : st.a₁ ≤ ym) (hym2 : ym ≤ st.b₁)
    (hzm1 : st.a₂ ≤ zm) (hzm2 : zm ≤ st.b₂)
    (hfm0 : f ![xM, ym, zm] 0 < xM) (hfm2 : zm ≤ f ![xM, ym, zm] 2)
    {k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)}
    {P : GridLattice n 3 → Prop}
    (hwin : ∀ q : GridLattice n 3, q 0 = xM → u₁ ≤ q 1 → q 1 ≤ d₁ → u₂ ≤ q 2 → q 2 ≤ d₂ →
      (q ≤ f q ∨ f q ≤ q) → P q)
    (hk : ∀ st', SliceBoxValid f xM u₁ d₁ u₂ d₂ st' →
      st'.a₁ = st.a₁ → st'.b₁ = st.b₁ → st'.a₂ = zm → st'.b₂ = st.b₂ →
      P ((k st').eval f)) :
    P ((updateA2Step xM st ym zm k).eval f) := by
  dsimp only [updateA2Step]
  rcases hd1z : st.d1z with _ | zd
  · dsimp only
    refine hk { st with a₂ := zm, u2y := some ym, d1z := none } ?_ rfl rfl rfl rfl
    refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1.trans hzm1, hzm2, hval.2.2.2.2.2.1,
      hval.2.2.2.2.2.2.1, Or.inr ⟨ym, rfl, hym2, hfm0, hfm2⟩, ?_, hval.2.2.2.2.2.2.2.2.2⟩
    rcases hval.2.2.2.2.2.2.2.2.1 with hb1 | ⟨z, hz, _⟩
    · exact Or.inl hb1
    · rw [hd1z] at hz; cases hz
  · dsimp only
    by_cases hlt : zd < zm
    · simp only [hlt, ↓reduceIte, QueryDecisionTree.eval_node]
      set Q : GridLattice n 3 := ![xM, st.b₁, zm]
      by_cases hQ : is3DUpOrDownVal Q (f Q)
      · simp only [hQ, ↓reduceIte, QueryDecisionTree.eval_leaf]
        exact hwin Q rfl (hval.1.trans hval.2.1) hval.2.2.1
          (hval.2.2.2.1.trans hzm1) (hzm2.trans hval.2.2.2.2.2.1) (of_decide_eq_true hQ)
      · simp only [hQ, Bool.false_eq_true, ↓reduceIte]
        refine hk { st with a₂ := zm, u2y := some ym, d1z := some zm } ?_ rfl rfl rfl rfl
        refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1.trans hzm1, hzm2, hval.2.2.2.2.2.1,
          hval.2.2.2.2.2.2.1, Or.inr ⟨ym, rfl, hym2, hfm0, hfm2⟩, ?_, hval.2.2.2.2.2.2.2.2.2⟩
        rcases hval.2.2.2.2.2.2.2.2.1 with hb1 | ⟨z', hz', _, hzd0, hzd1⟩
        · exact Or.inl hb1
        · rw [hd1z] at hz'; injection hz' with hz_eq; subst hz_eq
          have hm1 : ![xM, ym, zm] ≤ Q := fun i ↦ by fin_cases i <;> simp [Q, hym2]
          have hm2 : ![xM, st.b₁, zd] ≤ Q := fun i ↦ by fin_cases i <;> simp [Q, hlt.le]
          have hQ0 : xM ≤ f Q 0 := hzd0.trans (hf hm2 0)
          have hQ2 : zm ≤ f Q 2 := hfm2.trans (hf hm1 2)
          have hQ1 : f Q 1 ≤ st.b₁ := by
            by_contra hgt
            have hupQ : Q ≤ f Q := fun i ↦ by
              fin_cases i
              · exact hQ0
              · exact (not_le.mp hgt).le
              · exact hQ2
            exact hQ (decide_eq_true (Or.inl hupQ))
          exact Or.inr ⟨zm, rfl, le_rfl, hQ0, hQ1⟩
    · simp only [hlt, ↓reduceIte]
      refine hk { st with a₂ := zm, u2y := some ym, d1z := some zd } ?_ rfl rfl rfl rfl
      refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1.trans hzm1, hzm2, hval.2.2.2.2.2.1,
        hval.2.2.2.2.2.2.1, Or.inr ⟨ym, rfl, hym2, hfm0, hfm2⟩, ?_, hval.2.2.2.2.2.2.2.2.2⟩
      rcases hval.2.2.2.2.2.2.2.2.1 with hb1 | ⟨z', hz', _, hzd0, hzd1⟩
      · exact Or.inl hb1
      · rw [hd1z] at hz'; injection hz' with hz_eq; subst hz_eq
        exact Or.inr ⟨zd, rfl, not_lt.mp hlt, hzd0, hzd1⟩

private theorem updateB1Step_spec {n : ℕ} {f : GridLattice n 3 → GridLattice n 3}
    (hf : Monotone f) {xM u₁ d₁ u₂ d₂ : Fin n} (st : SliceBoxState n)
    (hval : SliceBoxValid f xM u₁ d₁ u₂ d₂ st)
    (ym zm : Fin n) (hym1 : st.a₁ ≤ ym) (hym2 : ym ≤ st.b₁)
    (hzm1 : st.a₂ ≤ zm) (_hzm2 : zm ≤ st.b₂)
    (hfm0 : xM ≤ f ![xM, ym, zm] 0) (hfm1 : f ![xM, ym, zm] 1 ≤ ym)
    {k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)}
    {P : GridLattice n 3 → Prop}
    (hwin : ∀ q : GridLattice n 3, q 0 = xM → u₁ ≤ q 1 → q 1 ≤ d₁ → u₂ ≤ q 2 → q 2 ≤ d₂ →
      (q ≤ f q ∨ f q ≤ q) → P q)
    (hk : ∀ st', SliceBoxValid f xM u₁ d₁ u₂ d₂ st' →
      st'.a₁ = st.a₁ → st'.b₁ = ym → st'.a₂ = st.a₂ → st'.b₂ = st.b₂ →
      P ((k st').eval f)) :
    P ((updateB1Step xM st ym zm k).eval f) := by
  dsimp only [updateB1Step]
  rcases hu2y : st.u2y with _ | yu
  · dsimp only
    refine hk { st with b₁ := ym, d1z := some zm, u2y := none } ?_ rfl rfl rfl rfl
    refine ⟨hval.1, hym1, hym2.trans hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1, hval.2.2.2.2.2.1,
      hval.2.2.2.2.2.2.1, ?_, Or.inr ⟨zm, rfl, hzm1, hfm0, hfm1⟩, hval.2.2.2.2.2.2.2.2.2⟩
    rcases hval.2.2.2.2.2.2.2.1 with ha2 | ⟨y, hy, _⟩
    · exact Or.inl ha2
    · rw [hu2y] at hy; cases hy
  · dsimp only
    by_cases hlt : ym < yu
    · simp only [hlt, ↓reduceIte, QueryDecisionTree.eval_node]
      set Q : GridLattice n 3 := ![xM, ym, st.a₂]
      by_cases hQ : is3DUpOrDownVal Q (f Q)
      · simp only [hQ, ↓reduceIte, QueryDecisionTree.eval_leaf]
        exact hwin Q rfl (hval.1.trans hym1) (hym2.trans hval.2.2.1)
          hval.2.2.2.1 (hval.2.2.2.2.1.trans hval.2.2.2.2.2.1) (of_decide_eq_true hQ)
      · simp only [hQ, Bool.false_eq_true, ↓reduceIte]
        refine hk { st with b₁ := ym, d1z := some zm, u2y := some ym } ?_ rfl rfl rfl rfl
        refine ⟨hval.1, hym1, hym2.trans hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1,
          hval.2.2.2.2.2.1, hval.2.2.2.2.2.2.1, ?_, Or.inr ⟨zm, rfl, hzm1, hfm0, hfm1⟩,
          hval.2.2.2.2.2.2.2.2.2⟩
        rcases hval.2.2.2.2.2.2.2.1 with ha2 | ⟨y', hy', _, hyu0, _⟩
        · exact Or.inl ha2
        · rw [hu2y] at hy'; injection hy' with hy_eq; subst hy_eq
          have hm1 : Q ≤ ![xM, ym, zm] := fun i ↦ by fin_cases i <;> simp [Q, hzm1]
          have hm2 : Q ≤ ![xM, yu, st.a₂] := fun i ↦ by fin_cases i <;> simp [Q, hlt.le]
          have hQ0 : f Q 0 < xM := (hf hm2 0).trans_lt hyu0
          have hQ1 : f Q 1 ≤ ym := (hf hm1 1).trans hfm1
          have hQ2 : st.a₂ ≤ f Q 2 := by
            by_contra hlt2
            have hdnQ : f Q ≤ Q := fun i ↦ by
              fin_cases i
              · exact hQ0.le
              · exact hQ1
              · exact (not_le.mp hlt2).le
            exact hQ (decide_eq_true (Or.inr hdnQ))
          exact Or.inr ⟨ym, rfl, le_rfl, hQ0, hQ2⟩
    · simp only [hlt, ↓reduceIte]
      refine hk { st with b₁ := ym, d1z := some zm, u2y := some yu } ?_ rfl rfl rfl rfl
      refine ⟨hval.1, hym1, hym2.trans hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1,
        hval.2.2.2.2.2.1, hval.2.2.2.2.2.2.1, ?_, Or.inr ⟨zm, rfl, hzm1, hfm0, hfm1⟩,
        hval.2.2.2.2.2.2.2.2.2⟩
      rcases hval.2.2.2.2.2.2.2.1 with ha2 | ⟨y', hy', _, hyu0, hyu2⟩
      · exact Or.inl ha2
      · rw [hu2y] at hy'; injection hy' with hy_eq; subst hy_eq
        exact Or.inr ⟨yu, rfl, not_lt.mp hlt, hyu0, hyu2⟩

private theorem updateB2Step_spec {n : ℕ} {f : GridLattice n 3 → GridLattice n 3}
    (hf : Monotone f) {xM u₁ d₁ u₂ d₂ : Fin n} (st : SliceBoxState n)
    (hval : SliceBoxValid f xM u₁ d₁ u₂ d₂ st)
    (ym zm : Fin n) (hym1 : st.a₁ ≤ ym) (_hym2 : ym ≤ st.b₁)
    (hzm1 : st.a₂ ≤ zm) (hzm2 : zm ≤ st.b₂)
    (hfm0 : xM ≤ f ![xM, ym, zm] 0) (hfm2 : f ![xM, ym, zm] 2 ≤ zm)
    {k : SliceBoxState n → QueryDecisionTree (GridLattice n 3) (GridLattice n 3)
      (GridLattice n 3)}
    {P : GridLattice n 3 → Prop}
    (hwin : ∀ q : GridLattice n 3, q 0 = xM → u₁ ≤ q 1 → q 1 ≤ d₁ → u₂ ≤ q 2 → q 2 ≤ d₂ →
      (q ≤ f q ∨ f q ≤ q) → P q)
    (hk : ∀ st', SliceBoxValid f xM u₁ d₁ u₂ d₂ st' →
      st'.a₁ = st.a₁ → st'.b₁ = st.b₁ → st'.a₂ = st.a₂ → st'.b₂ = zm →
      P ((k st').eval f)) :
    P ((updateB2Step xM st ym zm k).eval f) := by
  dsimp only [updateB2Step]
  rcases hu1z : st.u1z with _ | zu
  · dsimp only
    refine hk { st with b₂ := zm, d2y := some ym, u1z := none } ?_ rfl rfl rfl rfl
    refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hzm1, hzm2.trans hval.2.2.2.2.2.1,
      ?_, hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1, Or.inr ⟨ym, rfl, hym1, hfm0, hfm2⟩⟩
    rcases hval.2.2.2.2.2.2.1 with ha1 | ⟨z, hz, _⟩
    · exact Or.inl ha1
    · rw [hu1z] at hz; cases hz
  · dsimp only
    by_cases hlt : zm < zu
    · simp only [hlt, ↓reduceIte, QueryDecisionTree.eval_node]
      set Q : GridLattice n 3 := ![xM, st.a₁, zm]
      by_cases hQ : is3DUpOrDownVal Q (f Q)
      · simp only [hQ, ↓reduceIte, QueryDecisionTree.eval_leaf]
        exact hwin Q rfl hval.1 (hval.2.1.trans hval.2.2.1)
          (hval.2.2.2.1.trans hzm1) (hzm2.trans hval.2.2.2.2.2.1) (of_decide_eq_true hQ)
      · simp only [hQ, Bool.false_eq_true, ↓reduceIte]
        refine hk { st with b₂ := zm, d2y := some ym, u1z := some zm } ?_ rfl rfl rfl rfl
        refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hzm1, hzm2.trans hval.2.2.2.2.2.1,
          ?_, hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1, Or.inr ⟨ym, rfl, hym1, hfm0, hfm2⟩⟩
        rcases hval.2.2.2.2.2.2.1 with ha1 | ⟨z', hz', _, hzu0, _⟩
        · exact Or.inl ha1
        · rw [hu1z] at hz'; injection hz' with hz_eq; subst hz_eq
          have hm1 : Q ≤ ![xM, ym, zm] := fun i ↦ by fin_cases i <;> simp [Q, hym1]
          have hm2 : Q ≤ ![xM, st.a₁, zu] := fun i ↦ by fin_cases i <;> simp [Q, hlt.le]
          have hQ0 : f Q 0 < xM := (hf hm2 0).trans_lt hzu0
          have hQ2 : f Q 2 ≤ zm := (hf hm1 2).trans hfm2
          have hQ1 : st.a₁ ≤ f Q 1 := by
            by_contra hlt1
            have hdnQ : f Q ≤ Q := fun i ↦ by
              fin_cases i
              · exact hQ0.le
              · exact (not_le.mp hlt1).le
              · exact hQ2
            exact hQ (decide_eq_true (Or.inr hdnQ))
          exact Or.inr ⟨zm, rfl, le_rfl, hQ0, hQ1⟩
    · simp only [hlt, ↓reduceIte]
      refine hk { st with b₂ := zm, d2y := some ym, u1z := some zu } ?_ rfl rfl rfl rfl
      refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hzm1, hzm2.trans hval.2.2.2.2.2.1,
        ?_, hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1, Or.inr ⟨ym, rfl, hym1, hfm0, hfm2⟩⟩
      rcases hval.2.2.2.2.2.2.1 with ha1 | ⟨z', hz', _, hzu0, hzu1⟩
      · exact Or.inl ha1
      · rw [hu1z] at hz'; injection hz' with hz_eq; subst hz_eq
        exact Or.inr ⟨zu, rfl, not_lt.mp hlt, hzu0, hzu1⟩

/-- Minimal exponent `e` with `w ≤ 2 ^ e` (`0` when `w ≤ 1`, `Nat.log 2 (w - 1) + 1` when
`2 ≤ w`). -/
private def widthExp (w : ℕ) : ℕ :=
  if w ≤ 1 then 0 else Nat.log 2 (w - 1) + 1

private theorem le_two_pow_widthExp (w : ℕ) : w ≤ 2 ^ widthExp w := by
  dsimp only [widthExp]
  split_ifs with h
  · simp; omega
  · have hw1 : 1 ≤ w - 1 := by omega
    have hlt := Nat.lt_pow_succ_log_self one_lt_two (w - 1)
    omega

private theorem widthExp_mono {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) : widthExp w₁ ≤ widthExp w₂ := by
  dsimp only [widthExp]
  split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.succ_le_succ (Nat.log_mono_right (by omega))

private theorem widthExp_half_lt {w : ℕ} (hw : 2 ≤ w) :
    widthExp ((w + 1) / 2) < widthExp w := by
  have heq : widthExp w = Nat.log 2 (w - 1) + 1 := ite_eq_right (by omega)
  rw [heq]
  dsimp only [widthExp]
  split_ifs with h1
  · exact Nat.zero_lt_succ _
  · refine Nat.succ_lt_succ ?_
    have hpos : 0 < (w + 1) / 2 - 1 := by omega
    have hdiv : (w + 1) / 2 - 1 = (w - 1) / 2 := by omega
    rw [hdiv]
    have hle := Nat.pow_log_le_self 2 (by omega : w - 1 ≠ 0)
    have hlt2 := Nat.lt_pow_succ_log_self one_lt_two ((w + 1) / 2 - 1)
    rw [hdiv] at hlt2
    by_contra hge
    have hpow_le : 2 ^ (Nat.log 2 (w - 1)) ≤ 2 ^ (Nat.log 2 ((w - 1) / 2)) :=
      Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h2 : 2 * 2 ^ Nat.log 2 ((w - 1) / 2) ≤ 2 * ((w - 1) / 2) := by
      have := Nat.pow_log_le_self 2 (by omega : (w - 1) / 2 ≠ 0)
      omega
    have : 2 * 2 ^ Nat.log 2 ((w - 1) / 2) ≥ 2 * 2 ^ Nat.log 2 (w - 1) := by omega
    have htop := Nat.lt_pow_succ_log_self one_lt_two (w - 1)
    rw [Nat.pow_succ] at htop
    omega

/-- Potential function `Φ(st) = 2 * widthExp (b₁ - a₁) + 2 * widthExp (b₂ - a₂) +
(1 if a₁ < b₁) + (1 if a₂ < b₂)` strictly decreasing at every recursive call of `slice3DTree`. -/
private def slicePotential {n : ℕ} (st : SliceBoxState n) : ℕ :=
  2 * widthExp (st.b₁.val - st.a₁.val) + 2 * widthExp (st.b₂.val - st.a₂.val) +
    (if st.a₁ < st.b₁ then 1 else 0) + (if st.a₂ < st.b₂ then 1 else 0)

private theorem slice3DTree_spec {n : ℕ} {f : GridLattice n 3 → GridLattice n 3}
    (hf : Monotone f) {xM u₁ d₁ u₂ d₂ : Fin n}
    (hfu1 : ∀ z ∈ Set.Icc u₂ d₂, u₁ ≤ f ![xM, u₁, z] 1)
    (hfu2 : ∀ y ∈ Set.Icc u₁ d₁, u₂ ≤ f ![xM, y, u₂] 2)
    (hfd1 : ∀ z ∈ Set.Icc u₂ d₂, f ![xM, d₁, z] 1 ≤ d₁)
    (hfd2 : ∀ y ∈ Set.Icc u₁ d₁, f ![xM, y, d₂] 2 ≤ d₂) :
    ∀ (sFuel : ℕ) (st : SliceBoxState n),
      SliceBoxValid f xM u₁ d₁ u₂ d₂ st →
      slicePotential st ≤ sFuel →
      let p := (slice3DTree xM sFuel st).eval f
      p 0 = xM ∧ u₁ ≤ p 1 ∧ p 1 ≤ d₁ ∧ u₂ ≤ p 2 ∧ p 2 ≤ d₂ ∧ (p ≤ f p ∨ f p ≤ p) := by
  intro sFuel
  induction sFuel with
  | zero =>
    intro st hval hpot
    have hw1 : st.b₁.val - st.a₁.val ≤ 1 := by
      dsimp only [slicePotential] at hpot
      by_contra hgt
      have : st.a₁ < st.b₁ := Fin.lt_def.mpr (by omega)
      have : 0 < widthExp (st.b₁.val - st.a₁.val) := by
        dsimp only [widthExp]; rw [ite_eq_right hgt]; exact Nat.zero_lt_succ _
      omega
    have hw2 : st.b₂.val - st.a₂.val ≤ 1 := by
      dsimp only [slicePotential] at hpot
      by_contra hgt
      have : st.a₂ < st.b₂ := Fin.lt_def.mpr (by omega)
      have : 0 < widthExp (st.b₂.val - st.a₂.val) := by
        dsimp only [widthExp]; rw [ite_eq_right hgt]; exact Nat.zero_lt_succ _
      omega
    have hex := sliceBoxValid_exists_corner_up_or_down hf st hval hfu1 hfu2 hfd1 hfd2 hw1 hw2
    obtain ⟨hmem, hok⟩ := query4Corners3D_spec xM st.a₁ st.b₁ st.a₂ st.b₂ f hex
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    dsimp only [slice3DTree]
    rcases hmem with h | h | h | h <;> rw [h] at hok ⊢
    · exact ⟨rfl, hval.1, hval.2.1.trans hval.2.2.1, hval.2.2.2.1,
        hval.2.2.2.2.1.trans hval.2.2.2.2.2.1, hok⟩
    · exact ⟨rfl, hval.1, hval.2.1.trans hval.2.2.1,
        hval.2.2.2.1.trans hval.2.2.2.2.1, hval.2.2.2.2.2.1, hok⟩
    · exact ⟨rfl, hval.1.trans hval.2.1, hval.2.2.1, hval.2.2.2.1,
        hval.2.2.2.2.1.trans hval.2.2.2.2.2.1, hok⟩
    · exact ⟨rfl, hval.1.trans hval.2.1, hval.2.2.1,
        hval.2.2.2.1.trans hval.2.2.2.2.1, hval.2.2.2.2.2.1, hok⟩
  | succ sFuel ih =>
    intro st hval hpot
    let P (p : GridLattice n 3) : Prop :=
      p 0 = xM ∧ u₁ ≤ p 1 ∧ p 1 ≤ d₁ ∧ u₂ ≤ p 2 ∧ p 2 ≤ d₂ ∧ (p ≤ f p ∨ f p ≤ p)
    have hwin : ∀ q : GridLattice n 3, q 0 = xM → u₁ ≤ q 1 → q 1 ≤ d₁ → u₂ ≤ q 2 → q 2 ≤ d₂ →
        (q ≤ f q ∨ f q ≤ q) → P q :=
      fun _ h0 h1 h2 h3 h4 h5 ↦ ⟨h0, h1, h2, h3, h4, h5⟩
    change P ((slice3DTree xM (sFuel + 1) st).eval f)
    simp only [slice3DTree]
    by_cases hsmall : st.b₁.val - st.a₁.val ≤ 1 ∧ st.b₂.val - st.a₂.val ≤ 1
    · simp only [hsmall, and_self, ↓reduceDIte]
      have hex := sliceBoxValid_exists_corner_up_or_down hf st hval hfu1 hfu2 hfd1 hfd2
        hsmall.1 hsmall.2
      obtain ⟨hmem, hok⟩ := query4Corners3D_spec xM st.a₁ st.b₁ st.a₂ st.b₂ f hex
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h | h <;> rw [h] at hok ⊢
      · exact ⟨rfl, hval.1, hval.2.1.trans hval.2.2.1, hval.2.2.2.1,
          hval.2.2.2.2.1.trans hval.2.2.2.2.2.1, hok⟩
      · exact ⟨rfl, hval.1, hval.2.1.trans hval.2.2.1,
          hval.2.2.2.1.trans hval.2.2.2.2.1, hval.2.2.2.2.2.1, hok⟩
      · exact ⟨rfl, hval.1.trans hval.2.1, hval.2.2.1, hval.2.2.2.1,
          hval.2.2.2.2.1.trans hval.2.2.2.2.2.1, hok⟩
      · exact ⟨rfl, hval.1.trans hval.2.1, hval.2.2.1,
          hval.2.2.2.1.trans hval.2.2.2.2.1, hval.2.2.2.2.2.1, hok⟩
    · simp only [hsmall, ↓reduceDIte, QueryDecisionTree.eval_node]
      set ym : Fin n :=
        if st.b₁.val - st.a₁.val ≥ 2 then
          ⟨(st.a₁.val + st.b₁.val) / 2, by have := st.a₁.isLt; have := st.b₁.isLt; omega⟩
        else st.a₁
      set zm : Fin n :=
        if st.b₂.val - st.a₂.val ≥ 2 then
          ⟨(st.a₂.val + st.b₂.val) / 2, by have := st.a₂.isLt; have := st.b₂.isLt; omega⟩
        else st.a₂
      have ha1b1 : st.a₁ ≤ st.b₁ := hval.2.1
      have ha2b2 : st.a₂ ≤ st.b₂ := hval.2.2.2.2.1
      have hym1 : st.a₁ ≤ ym := by
        dsimp only [ym]; split_ifs with h
        · exact Fin.le_iff_val_le_val.mpr (by
            dsimp only; have : st.a₁.val ≤ st.b₁.val := ha1b1; omega)
        · exact le_rfl
      have hym2 : ym ≤ st.b₁ := by
        dsimp only [ym]; split_ifs with h
        · exact Fin.le_iff_val_le_val.mpr (by
            dsimp only; have : st.a₁.val ≤ st.b₁.val := ha1b1; omega)
        · exact ha1b1
      have hzm1 : st.a₂ ≤ zm := by
        dsimp only [zm]; split_ifs with h
        · exact Fin.le_iff_val_le_val.mpr (by
            dsimp only; have : st.a₂.val ≤ st.b₂.val := ha2b2; omega)
        · exact le_rfl
      have hzm2 : zm ≤ st.b₂ := by
        dsimp only [zm]; split_ifs with h
        · exact Fin.le_iff_val_le_val.mpr (by
            dsimp only; have : st.a₂.val ≤ st.b₂.val := ha2b2; omega)
        · exact ha2b2
      set m : GridLattice n 3 := ![xM, ym, zm]
      by_cases hm_win : is3DUpOrDownVal m (f m)
      · simp only [hm_win, ↓reduceIte, QueryDecisionTree.eval_leaf]
        exact hwin m rfl (hval.1.trans hym1) (hym2.trans hval.2.2.1)
          (hval.2.2.2.1.trans hzm1) (hzm2.trans hval.2.2.2.2.2.1) (of_decide_eq_true hm_win)
      · simp only [hm_win, Bool.false_eq_true, ↓reduceIte]
        have hnot_up : ¬ (m ≤ f m) := fun h ↦ hm_win (decide_eq_true (Or.inl h))
        have hnot_dn : ¬ (f m ≤ m) := fun h ↦ hm_win (decide_eq_true (Or.inr h))
        -- Potential helper when `y` width halves (`st.b₁ - st.a₁ ≥ 2`):
        have hpot_y_half (st' : SliceBoxState n) (ha2 : st'.a₂ = st.a₂) (hb2 : st'.b₂ = st.b₂)
            (hw1_ge2 : st.b₁.val - st.a₁.val ≥ 2)
            (hnew_le : st'.b₁.val - st'.a₁.val ≤ (st.b₁.val - st.a₁.val + 1) / 2) :
            slicePotential st' ≤ sFuel := by
          have hexp_lt : widthExp (st'.b₁.val - st'.a₁.val) <
              widthExp (st.b₁.val - st.a₁.val) :=
            (widthExp_mono hnew_le).trans_lt (widthExp_half_lt hw1_ge2)
          have hlt1 : st.a₁ < st.b₁ := Fin.lt_def.mpr (by omega)
          have hbit : (if st'.a₁ < st'.b₁ then 1 else 0) ≤ 1 := by split_ifs <;> omega
          dsimp only [slicePotential] at hpot ⊢
          rw [ha2, hb2]
          simp only [hlt1, ↓reduceIte] at hpot
          omega
        have hpot_z_half (st' : SliceBoxState n) (ha1 : st'.a₁ = st.a₁) (hb1 : st'.b₁ = st.b₁)
            (hw2_ge2 : st.b₂.val - st.a₂.val ≥ 2)
            (hnew_le : st'.b₂.val - st'.a₂.val ≤ (st.b₂.val - st.a₂.val + 1) / 2) :
            slicePotential st' ≤ sFuel := by
          have hexp_lt : widthExp (st'.b₂.val - st'.a₂.val) <
              widthExp (st.b₂.val - st.a₂.val) :=
            (widthExp_mono hnew_le).trans_lt (widthExp_half_lt hw2_ge2)
          have hlt2 : st.a₂ < st.b₂ := Fin.lt_def.mpr (by omega)
          have hbit : (if st'.a₂ < st'.b₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
          dsimp only [slicePotential] at hpot ⊢
          rw [ha1, hb1]
          simp only [hlt2, ↓reduceIte] at hpot
          omega
        by_cases hfm0 : f m 0 < xM
        · simp only [hfm0, ↓reduceIte]
          by_cases hfm1 : ym < f m 1
          · simp only [hfm1, ↓reduceIte]
            by_cases hym_eq : ym = st.a₁
            · simp only [hym_eq, ↓reduceIte, QueryDecisionTree.eval_node]
              have hw1_le1 : st.b₁.val - st.a₁.val ≤ 1 := by
                by_contra hgt
                have h2 : st.b₁.val - st.a₁.val ≥ 2 := by omega
                have : ym.val = (st.a₁.val + st.b₁.val) / 2 := by simp [ym, h2]
                have : ym.val = st.a₁.val := congrArg Fin.val hym_eq
                omega
              have hw2_ge2 : st.b₂.val - st.a₂.val ≥ 2 := by
                by_contra hnot; exact hsmall ⟨hw1_le1, by omega⟩
              have ha1_lt_b1 : st.a₁ < st.b₁ := by
                by_contra hge
                have heq : st.a₁ = st.b₁ := le_antisymm ha1b1 (not_lt.mp hge)
                have hfm0' : f ![xM, st.b₁, zm] 0 < xM := by simpa [m, hym_eq, heq] using hfm0
                have hfm1' : st.b₁ < f ![xM, st.b₁, zm] 1 := by simpa [m, hym_eq, heq] using hfm1
                exact sliceBoxValid_no_minus_at_b1 hf st hval hfd1 zm hzm1 hzm2 ⟨hfm0', hfm1'⟩
              set m2 : GridLattice n 3 := ![xM, st.b₁, zm]
              have hm_le_m2 : m ≤ m2 := fun i ↦ by fin_cases i <;> simp [m, m2, hym2]
              have hm2_g1 : st.b₁ ≤ f m2 1 := Fin.le_iff_val_le_val.mpr (by
                have h1 : st.a₁.val < (f m 1).val := by rwa [← hym_eq]
                have h2 : (f m 1).val ≤ (f m2 1).val := hf hm_le_m2 1
                omega)
              by_cases hm2_win : is3DUpOrDownVal m2 (f m2)
              · simp only [hm2_win, ↓reduceIte, QueryDecisionTree.eval_leaf]
                exact hwin m2 rfl (hval.1.trans ha1b1) hval.2.2.1
                  (hval.2.2.2.1.trans hzm1) (hzm2.trans hval.2.2.2.2.2.1)
                  (of_decide_eq_true hm2_win)
              · simp only [hm2_win, Bool.false_eq_true, ↓reduceIte]
                by_cases hfm2_0 : f m2 0 < xM
                · simp only [hfm2_0, ↓reduceIte]
                  refine updateA1Step_spec hf st hval st.b₁ zm ha1b1 le_rfl hzm1 hzm2
                    hfm2_0 hm2_g1 hwin fun st' hval' ha1' hb1' ha2' hb2' ↦ ih st' hval' ?_
                  dsimp only [slicePotential] at hpot ⊢
                  rw [ha1', hb1', ha2', hb2']
                  simp only [ha1_lt_b1, lt_irrefl, ↓reduceIte, Nat.sub_self] at hpot ⊢
                  have : widthExp 0 ≤ widthExp (st.b₁.val - st.a₁.val) :=
                    widthExp_mono (Nat.zero_le _)
                  omega
                · simp only [hfm2_0, ↓reduceIte]
                  have hfm2_ge0 : xM ≤ f m2 0 := not_lt.mp hfm2_0
                  have hfm2_lt2 : f m2 2 < zm := by
                    by_contra hge2
                    have hup2 : m2 ≤ f m2 := fun i ↦ by
                      fin_cases i
                      · exact hfm2_ge0
                      · exact hm2_g1
                      · exact not_lt.mp hge2
                    exact hm2_win (decide_eq_true (Or.inl hup2))
                  refine updateB2Step_spec hf st hval st.b₁ zm ha1b1 le_rfl hzm1 hzm2
                    hfm2_ge0 hfm2_lt2.le hwin fun st' hval' ha1' hb1' ha2' hb2' ↦
                      ih st' hval' (hpot_z_half st' ha1' hb1' hw2_ge2 ?_)
                  rw [hb2', ha2']
                  have hzm_val : zm.val = (st.a₂.val + st.b₂.val) / 2 := by simp [zm, hw2_ge2]
                  omega
            · simp only [hym_eq, ↓reduceIte]
              have hw1_ge2 : st.b₁.val - st.a₁.val ≥ 2 := by
                by_contra hnot; exact hym_eq (by simp [ym, hnot])
              refine updateA1Step_spec hf st hval ym zm hym1 hym2 hzm1 hzm2
                hfm0 hfm1.le hwin fun st' hval' ha1' hb1' ha2' hb2' ↦
                  ih st' hval' (hpot_y_half st' ha2' hb2' hw1_ge2 ?_)
              rw [hb1', ha1']
              have hym_val : ym.val = (st.a₁.val + st.b₁.val) / 2 := by simp [ym, hw1_ge2]
              omega
          · simp only [hfm1, ↓reduceIte]
            have hfm2 : zm < f m 2 := by
              by_contra hle2
              refine hnot_dn fun i ↦ ?_
              fin_cases i
              · exact hfm0.le
              · exact not_lt.mp hfm1
              · exact not_lt.mp hle2
            by_cases hzm_eq : zm = st.a₂
            · simp only [hzm_eq, ↓reduceIte, QueryDecisionTree.eval_node]
              have hw2_le1 : st.b₂.val - st.a₂.val ≤ 1 := by
                by_contra hgt
                have h2 : st.b₂.val - st.a₂.val ≥ 2 := by omega
                have : zm.val = (st.a₂.val + st.b₂.val) / 2 := by simp [zm, h2]
                have : zm.val = st.a₂.val := congrArg Fin.val hzm_eq
                omega
              have hw1_ge2 : st.b₁.val - st.a₁.val ≥ 2 := by
                by_contra hnot; exact hsmall ⟨by omega, hw2_le1⟩
              have ha2_lt_b2 : st.a₂ < st.b₂ := by
                by_contra hge
                have heq : st.a₂ = st.b₂ := le_antisymm ha2b2 (not_lt.mp hge)
                have hfm0' : f ![xM, ym, st.b₂] 0 < xM := by simpa [m, hzm_eq, heq] using hfm0
                have hfm2' : st.b₂ < f ![xM, ym, st.b₂] 2 := by simpa [m, hzm_eq, heq] using hfm2
                exact sliceBoxValid_no_minus_at_b2 hf st hval hfd2 ym hym1 hym2 ⟨hfm0', hfm2'⟩
              set m2 : GridLattice n 3 := ![xM, ym, st.b₂]
              have hm_le_m2 : m ≤ m2 := fun i ↦ by fin_cases i <;> simp [m, m2, hzm2]
              have hm2_g2 : st.b₂ ≤ f m2 2 := Fin.le_iff_val_le_val.mpr (by
                have h1 : st.a₂.val < (f m 2).val := by rwa [← hzm_eq]
                have h2 : (f m 2).val ≤ (f m2 2).val := hf hm_le_m2 2
                omega)
              by_cases hm2_win : is3DUpOrDownVal m2 (f m2)
              · simp only [hm2_win, ↓reduceIte, QueryDecisionTree.eval_leaf]
                exact hwin m2 rfl (hval.1.trans hym1) (hym2.trans hval.2.2.1)
                  (hval.2.2.2.1.trans ha2b2) hval.2.2.2.2.2.1 (of_decide_eq_true hm2_win)
              · simp only [hm2_win, Bool.false_eq_true, ↓reduceIte]
                by_cases hfm2_0 : f m2 0 < xM
                · simp only [hfm2_0, ↓reduceIte]
                  refine updateA2Step_spec hf st hval ym st.b₂ hym1 hym2 ha2b2 le_rfl
                    hfm2_0 hm2_g2 hwin fun st' hval' ha1' hb1' ha2' hb2' ↦ ih st' hval' ?_
                  dsimp only [slicePotential] at hpot ⊢
                  rw [ha1', hb1', ha2', hb2']
                  simp only [ha2_lt_b2, lt_irrefl, ↓reduceIte, Nat.sub_self] at hpot ⊢
                  have : widthExp 0 ≤ widthExp (st.b₂.val - st.a₂.val) :=
                    widthExp_mono (Nat.zero_le _)
                  omega
                · simp only [hfm2_0, ↓reduceIte]
                  have hfm2_ge0 : xM ≤ f m2 0 := not_lt.mp hfm2_0
                  have hfm2_lt1 : f m2 1 < ym := by
                    by_contra hge1
                    have hup2 : m2 ≤ f m2 := fun i ↦ by
                      fin_cases i
                      · exact hfm2_ge0
                      · exact not_lt.mp hge1
                      · exact hm2_g2
                    exact hm2_win (decide_eq_true (Or.inl hup2))
                  refine updateB1Step_spec hf st hval ym st.b₂ hym1 hym2 ha2b2 le_rfl
                    hfm2_ge0 hfm2_lt1.le hwin fun st' hval' ha1' hb1' ha2' hb2' ↦
                      ih st' hval' (hpot_y_half st' ha2' hb2' hw1_ge2 ?_)
                  rw [hb1', ha1']
                  have hym_val : ym.val = (st.a₁.val + st.b₁.val) / 2 := by simp [ym, hw1_ge2]
                  omega
            · simp only [hzm_eq, ↓reduceIte]
              have hw2_ge2 : st.b₂.val - st.a₂.val ≥ 2 := by
                by_contra hnot; exact hzm_eq (by simp [zm, hnot])
              refine updateA2Step_spec hf st hval ym zm hym1 hym2 hzm1 hzm2
                hfm0 hfm2.le hwin fun st' hval' ha1' hb1' ha2' hb2' ↦
                  ih st' hval' (hpot_z_half st' ha1' hb1' hw2_ge2 ?_)
              rw [hb2', ha2']
              have hzm_val : zm.val = (st.a₂.val + st.b₂.val) / 2 := by simp [zm, hw2_ge2]
              omega
        · simp only [hfm0, ↓reduceIte]
          have hfm0_ge : xM ≤ f m 0 := not_lt.mp hfm0
          by_cases hfm1 : f m 1 < ym
          · simp only [hfm1, ↓reduceIte]
            have hym_ne_a1 : ym ≠ st.a₁ := fun heq ↦
              sliceBoxValid_no_plus_at_a1 hf st hval hfu1 zm hzm1 hzm2
                ⟨by simpa [m, heq] using hfm0_ge, by simpa [m, heq] using hfm1⟩
            have hw1_ge2 : st.b₁.val - st.a₁.val ≥ 2 := by
              by_contra hnot; exact hym_ne_a1 (by simp [ym, hnot])
            refine updateB1Step_spec hf st hval ym zm hym1 hym2 hzm1 hzm2
              hfm0_ge hfm1.le hwin fun st' hval' ha1' hb1' ha2' hb2' ↦
                ih st' hval' (hpot_y_half st' ha2' hb2' hw1_ge2 ?_)
            rw [hb1', ha1']
            have hym_val : ym.val = (st.a₁.val + st.b₁.val) / 2 := by simp [ym, hw1_ge2]
            omega
          · simp only [hfm1, ↓reduceIte]
            have hfm2 : f m 2 < zm := by
              by_contra hge2
              refine hnot_up fun i ↦ ?_
              fin_cases i
              · exact hfm0_ge
              · exact not_lt.mp hfm1
              · exact not_lt.mp hge2
            have hzm_ne_a2 : zm ≠ st.a₂ := fun heq ↦
              sliceBoxValid_no_plus_at_a2 hf st hval hfu2 ym hym1 hym2
                ⟨by simpa [m, heq] using hfm0_ge, by simpa [m, heq] using hfm2⟩
            have hw2_ge2 : st.b₂.val - st.a₂.val ≥ 2 := by
              by_contra hnot; exact hzm_ne_a2 (by simp [zm, hnot])
            refine updateB2Step_spec hf st hval ym zm hym1 hym2 hzm1 hzm2
              hfm0_ge hfm2.le hwin fun st' hval' ha1' hb1' ha2' hb2' ↦
                ih st' hval' (hpot_z_half st' ha1' hb1' hw2_ge2 ?_)
            rw [hb2', ha2']
            have hzm_val : zm.val = (st.a₂.val + st.b₂.val) / 2 := by simp [zm, hw2_ge2]
            omega

/-- Embed a 2D decision tree on `{x₀} × [u₁, d₁] × [u₂, d₂]` into a 3D query decision tree. -/
private def lift2DTreeTo3DSlice {n : ℕ} (x₀ : Fin n) :
    QueryDecisionTree (GridLattice n 2) (GridLattice n 2) (GridLattice n 2) →
      QueryDecisionTree (GridLattice n 3) (GridLattice n 3) (GridLattice n 3)
  | .leaf p => .leaf ![x₀, p 0, p 1]
  | .node q next => .node ![x₀, q 0, q 1] fun ans ↦ lift2DTreeTo3DSlice x₀ (next ![ans 1, ans 2])

private theorem lift2DTreeTo3DSlice_depthLe {n : ℕ} (x₀ : Fin n)
    {t : QueryDecisionTree (GridLattice n 2) (GridLattice n 2) (GridLattice n 2)}
    {D : ℕ} (h : t.depthLe D) :
    (lift2DTreeTo3DSlice x₀ t).depthLe D := by
  induction t generalizing D with
  | leaf _ => trivial
  | node q next ih =>
    rcases D with _ | D
    · cases h
    · intro ans
      exact ih _ (h ![ans 1, ans 2])

private theorem lift2DTreeTo3DSlice_eval {n : ℕ} (x₀ : Fin n)
    (t : QueryDecisionTree (GridLattice n 2) (GridLattice n 2) (GridLattice n 2))
    (f : GridLattice n 3 → GridLattice n 3) :
    (lift2DTreeTo3DSlice x₀ t).eval f =
      let p := t.eval (fun q ↦ ![f ![x₀, q 0, q 1] 1, f ![x₀, q 0, q 1] 2])
      ![x₀, p 0, p 1] := by
  induction t with
  | leaf _ => rfl
  | node q next ih =>
    simp only [lift2DTreeTo3DSlice, QueryDecisionTree.eval_node]
    exact ih _

/-- Solve 3D Tarski on `[u, d]` when `(d 0).val - (u 0).val ≤ 1` using at most two 2D Tarski calls
(on slice `x = u 0`, and if necessary on slice `x = d 0`). -/
private def finish3DSlabTree {n : ℕ} (fuel2D : ℕ) (u d : GridLattice n 3) :
    QueryDecisionTree (GridLattice n 3) (GridLattice n 3) (GridLattice n 3) :=
  let u2 : GridLattice n 2 := ![u 1, u 2]
  let d2 : GridLattice n 2 := ![d 1, d 2]
  (lift2DTreeTo3DSlice (u 0) (tarski2DBoxTree fuel2D fuel2D u2 d2)).bind fun p ↦
    if u 0 = d 0 then .leaf p
    else
      .node p fun fp ↦
        if fp 0 = u 0 then .leaf p
        else
          let u2' : GridLattice n 2 := ![p 1, p 2]
          lift2DTreeTo3DSlice (d 0) (tarski2DBoxTree fuel2D fuel2D u2' d2)

private theorem finish3DSlabTree_depthLe {n : ℕ} (fuel2D : ℕ) (u d : GridLattice n 3) :
    (finish3DSlabTree fuel2D u d).depthLe (2 * (fuel2D + 1) ^ 2 + 1) := by
  dsimp only [finish3DSlabTree]
  rw [show 2 * (fuel2D + 1) ^ 2 + 1 = (fuel2D + 1) * (fuel2D + 1) +
      ((fuel2D + 1) * (fuel2D + 1) + 1) by ring]
  refine QueryDecisionTree.depthLe_bind
    (lift2DTreeTo3DSlice_depthLe (u 0) (tarski2DBoxTree_depthLe fuel2D fuel2D _ _)) fun p ↦ ?_
  split_ifs
  · trivial
  · intro fp; dsimp only; split_ifs
    · trivial
    · exact lift2DTreeTo3DSlice_depthLe (d 0) (tarski2DBoxTree_depthLe fuel2D fuel2D _ _)

private theorem finish3DSlabTree_spec {n : ℕ} (fuel2D : ℕ)
    {f : GridLattice n 3 → GridLattice n 3} (hf : Monotone f)
    (u d : GridLattice n 3) (hud : u ≤ d) (hfu : u ≤ f u) (hfd : f d ≤ d)
    (hslab : (d 0).val - (u 0).val ≤ 1)
    (hpow1 : (d 1).val - (u 1).val < 2 ^ fuel2D)
    (hpow2 : (d 2).val - (u 2).val < 2 ^ fuel2D) :
    IsTarskiFixedPoint f ((finish3DSlabTree fuel2D u d).eval f) := by
  dsimp only [finish3DSlabTree]
  rw [QueryDecisionTree.eval_bind, lift2DTreeTo3DSlice_eval]
  set fSlice0 : GridLattice n 2 → GridLattice n 2 :=
    fun q ↦ ![f ![u 0, q 0, q 1] 1, f ![u 0, q 0, q 1] 2]
  have hfSlice0 : Monotone fSlice0 := fun q₁ q₂ hq i ↦ by
    have hm : ![u 0, q₁ 0, q₁ 1] ≤ ![u 0, q₂ 0, q₂ 1] := fun j ↦ by
      fin_cases j <;> simp [hq 0, hq 1]
    fin_cases i <;> simp [fSlice0, hf hm 1, hf hm 2]
  have hu0_eq : ![u 0, u 1, u 2] = u := by ext1 j; fin_cases j <;> rfl
  have hd0_le : ![u 0, d 1, d 2] ≤ d := fun j ↦ by fin_cases j <;> simp [hud 0]
  have h2d0 := tarski2DBoxTree_spec fuel2D hfSlice0 fuel2D ![u 1, u 2] ![d 1, d 2]
    (fun i ↦ by fin_cases i <;> simp [hud 1, hud 2])
    (fun i ↦ by fin_cases i <;> simp [fSlice0, hu0_eq, hfu 1, hfu 2])
    (fun i ↦ by
      fin_cases i
      · exact (hf hd0_le 1).trans (hfd 1)
      · exact (hf hd0_le 2).trans (hfd 2))
    hpow1 hpow2
  set p2 := (tarski2DBoxTree fuel2D fuel2D ![u 1, u 2] ![d 1, d 2]).eval fSlice0
  set p : GridLattice n 3 := ![u 0, p2 0, p2 1]
  have hup : u ≤ p := fun j ↦ by
    fin_cases j
    · exact le_rfl
    · exact h2d0.1 0
    · exact h2d0.1 1
  have hpd : p ≤ d := fun j ↦ by
    fin_cases j
    · exact hud 0
    · exact h2d0.2.1 0
    · exact h2d0.2.1 1
  have hfp1 : f p 1 = p 1 := congrFun h2d0.2.2 0
  have hfp2 : f p 2 = p 2 := congrFun h2d0.2.2 1
  have hfp0_ge : u 0 ≤ f p 0 := (hfu 0).trans (hf hup 0)
  have hfp0_le : f p 0 ≤ d 0 := (hf hpd 0).trans (hfd 0)
  by_cases heq0 : u 0 = d 0
  · simp only [heq0, ↓reduceIte, QueryDecisionTree.eval_leaf]
    rw [isTarskiFixedPoint_iff]
    ext1 j
    fin_cases j
    · exact le_antisymm (by simpa [heq0, p] using hfp0_le) (by simpa [heq0, p] using hfp0_ge)
    · simpa [heq0, p] using hfp1
    · simpa [heq0, p] using hfp2
  · simp only [heq0, ↓reduceIte, QueryDecisionTree.eval_node]
    by_cases hfp0_u : f p 0 = u 0
    · simp only [hfp0_u, ↓reduceIte, QueryDecisionTree.eval_leaf]
      rw [isTarskiFixedPoint_iff]
      ext1 j
      fin_cases j
      · exact hfp0_u
      · exact hfp1
      · exact hfp2
    · simp only [hfp0_u, ↓reduceIte]
      rw [lift2DTreeTo3DSlice_eval]
      have hfp0_d : f p 0 = d 0 := Fin.ext (by
        have : (u 0).val ≤ (f p 0).val := hfp0_ge
        have : (f p 0).val ≤ (d 0).val := hfp0_le
        have : (u 0).val ≠ (f p 0).val := fun h ↦ hfp0_u (Fin.ext h).symm
        omega)
      set fSlice1 : GridLattice n 2 → GridLattice n 2 :=
        fun q ↦ ![f ![d 0, q 0, q 1] 1, f ![d 0, q 0, q 1] 2]
      have hfSlice1 : Monotone fSlice1 := fun q₁ q₂ hq i ↦ by
        have hm : ![d 0, q₁ 0, q₁ 1] ≤ ![d 0, q₂ 0, q₂ 1] := fun j ↦ by
          fin_cases j <;> simp [hq 0, hq 1]
        fin_cases i <;> simp [fSlice1, hf hm 1, hf hm 2]
      have hp_le_dslice : p ≤ ![d 0, p 1, p 2] := fun j ↦ by
        fin_cases j <;> simp [hud 0, p]
      have hd1_eq : ![d 0, d 1, d 2] = d := by ext1 j; fin_cases j <;> rfl
      have h2d1 := tarski2DBoxTree_spec fuel2D hfSlice1 fuel2D ![p 1, p 2] ![d 1, d 2]
        (fun i ↦ by fin_cases i <;> simp [hpd 1, hpd 2])
        (fun i ↦ by
          fin_cases i
          · exact hfp1 ▸ hf hp_le_dslice 1
          · exact hfp2 ▸ hf hp_le_dslice 2)
        (fun i ↦ by fin_cases i <;> simp [fSlice1, hd1_eq, hfd 1, hfd 2])
        (by change (d 1).val - (p 1).val < 2 ^ fuel2D; have : (u 1).val ≤ (p 1).val := hup 1; omega)
        (by change (d 2).val - (p 2).val < 2 ^ fuel2D; have : (u 2).val ≤ (p 2).val := hup 2; omega)
      set q2 := (tarski2DBoxTree fuel2D fuel2D ![p 1, p 2] ![d 1, d 2]).eval fSlice1
      set q : GridLattice n 3 := ![d 0, q2 0, q2 1]
      have hp_le_q : p ≤ q := fun j ↦ by
        fin_cases j
        · exact hud 0
        · exact h2d1.1 0
        · exact h2d1.1 1
      have hq_le_d : q ≤ d := fun j ↦ by
        fin_cases j
        · exact le_rfl
        · exact h2d1.2.1 0
        · exact h2d1.2.1 1
      rw [isTarskiFixedPoint_iff]
      ext1 j
      fin_cases j
      · change f q 0 = d 0; exact le_antisymm ((hf hq_le_d 0).trans (hfd 0)) (hfp0_d ▸ hf hp_le_q 0)
      · exact congrFun h2d1.2.2 0
      · exact congrFun h2d1.2.2 1

/-- Full 3D Tarski `O((log n)^2)` query decision tree (`tarski3DBoxTree`), recursing `oFuel` times
on `[u 0, d 0]` using `slice3DTree` (`sFuel`) and finishing with `finish3DSlabTree` (`fuel2D`). -/
private def tarski3DBoxTree {n : ℕ} (sFuel fuel2D : ℕ) :
    ℕ → (u d : GridLattice n 3) →
      QueryDecisionTree (GridLattice n 3) (GridLattice n 3) (GridLattice n 3)
  | 0, u, d => finish3DSlabTree fuel2D u d
  | oFuel + 1, u, d =>
    if (d 0).val - (u 0).val ≤ 1 then
      finish3DSlabTree fuel2D u d
    else
      let xM : Fin n := ⟨((u 0).val + (d 0).val) / 2, by
        have := (u 0).isLt; have := (d 0).isLt; omega⟩
      let initSt : SliceBoxState n :=
        { a₁ := u 1, b₁ := d 1, a₂ := u 2, b₂ := d 2,
          u1z := none, u2y := none, d1z := none, d2y := none }
      (slice3DTree xM sFuel initSt).bind fun w ↦
        .node w fun fw ↦
          if w ≤ fw then
            tarski3DBoxTree sFuel fuel2D oFuel w d
          else
            tarski3DBoxTree sFuel fuel2D oFuel u w

private theorem tarski3DBoxTree_depthLe {n : ℕ} (sFuel fuel2D oFuel : ℕ)
    (u d : GridLattice n 3) :
    (tarski3DBoxTree sFuel fuel2D oFuel u d).depthLe
      (oFuel * (3 * sFuel + 5) + (2 * (fuel2D + 1) ^ 2 + 1)) := by
  induction oFuel generalizing u d with
  | zero =>
    simpa [tarski3DBoxTree] using finish3DSlabTree_depthLe fuel2D u d
  | succ oFuel ih =>
    simp only [tarski3DBoxTree]
    split_ifs
    · exact QueryDecisionTree.depthLe_mono (finish3DSlabTree_depthLe fuel2D u d) (by omega)
    · rw [show (oFuel + 1) * (3 * sFuel + 5) + (2 * (fuel2D + 1) ^ 2 + 1) =
          (3 * sFuel + 4) + ((oFuel * (3 * sFuel + 5) + (2 * (fuel2D + 1) ^ 2 + 1)) + 1) by ring]
      refine QueryDecisionTree.depthLe_bind (slice3DTree_depthLe _ sFuel _) fun w ↦ ?_
      intro fw; dsimp only; split_ifs
      · exact ih w d
      · exact ih u w

private theorem tarski3DBoxTree_spec {n : ℕ} (sFuel fuel2D : ℕ)
    {f : GridLattice n 3 → GridLattice n 3} (hf : Monotone f) :
    ∀ (oFuel : ℕ) (u d : GridLattice n 3),
      u ≤ d →
      u ≤ f u →
      f d ≤ d →
      (d 0).val - (u 0).val ≤ 2 ^ oFuel →
      (d 1).val - (u 1).val < 2 ^ fuel2D →
      (d 2).val - (u 2).val < 2 ^ fuel2D →
      4 * fuel2D + 2 ≤ sFuel →
      IsTarskiFixedPoint f ((tarski3DBoxTree sFuel fuel2D oFuel u d).eval f) := by
  intro oFuel
  induction oFuel with
  | zero =>
    intro u d hud hfu hfd hxpow hpow1 hpow2 _
    exact finish3DSlabTree_spec fuel2D hf u d hud hfu hfd (by simpa using hxpow) hpow1 hpow2
  | succ oFuel ih =>
    intro u d hud hfu hfd hxpow hpow1 hpow2 hsFuel
    simp only [tarski3DBoxTree]
    by_cases hslab : (d 0).val - (u 0).val ≤ 1
    · simp only [hslab, ↓reduceIte]
      exact finish3DSlabTree_spec fuel2D hf u d hud hfu hfd hslab hpow1 hpow2
    · simp only [hslab, ↓reduceIte, QueryDecisionTree.eval_bind, QueryDecisionTree.eval_node]
      set xM : Fin n := ⟨((u 0).val + (d 0).val) / 2, by
        have := (u 0).isLt; have := (d 0).isLt; omega⟩
      have huxM : u 0 ≤ xM := Fin.le_iff_val_le_val.mpr (by
        have : (u 0).val ≤ (d 0).val := hud 0; dsimp only [xM]; omega)
      have hxMd : xM ≤ d 0 := Fin.le_iff_val_le_val.mpr (by
        have : (u 0).val ≤ (d 0).val := hud 0; dsimp only [xM]; omega)
      have hfu1 : ∀ z ∈ Set.Icc (u 2) (d 2), u 1 ≤ f ![xM, u 1, z] 1 := fun z hz ↦ by
        have hm : u ≤ ![xM, u 1, z] := fun j ↦ by fin_cases j <;> simp [huxM, hz.1]
        exact (hfu 1).trans (hf hm 1)
      have hfu2 : ∀ y ∈ Set.Icc (u 1) (d 1), u 2 ≤ f ![xM, y, u 2] 2 := fun y hy ↦ by
        have hm : u ≤ ![xM, y, u 2] := fun j ↦ by fin_cases j <;> simp [huxM, hy.1]
        exact (hfu 2).trans (hf hm 2)
      have hfd1 : ∀ z ∈ Set.Icc (u 2) (d 2), f ![xM, d 1, z] 1 ≤ d 1 := fun z hz ↦ by
        have hm : ![xM, d 1, z] ≤ d := fun j ↦ by fin_cases j <;> simp [hxMd, hz.2]
        exact (hf hm 1).trans (hfd 1)
      have hfd2 : ∀ y ∈ Set.Icc (u 1) (d 1), f ![xM, y, d 2] 2 ≤ d 2 := fun y hy ↦ by
        have hm : ![xM, y, d 2] ≤ d := fun j ↦ by fin_cases j <;> simp [hxMd, hy.2]
        exact (hf hm 2).trans (hfd 2)
      set initSt : SliceBoxState n :=
        { a₁ := u 1, b₁ := d 1, a₂ := u 2, b₂ := d 2,
          u1z := none, u2y := none, d1z := none, d2y := none }
      have hval0 : SliceBoxValid f xM (u 1) (d 1) (u 2) (d 2) initSt :=
        ⟨le_rfl, hud 1, le_rfl, le_rfl, hud 2, le_rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl rfl⟩
      have hexp1_le : widthExp ((d 1).val - (u 1).val) ≤ fuel2D := by
        dsimp only [widthExp]
        split_ifs with h1
        · exact Nat.zero_le _
        · have hlt : (d 1).val - (u 1).val - 1 < 2 ^ fuel2D := by omega
          have hpos : 0 < (d 1).val - (u 1).val - 1 := by omega
          have hlog_lt : Nat.log 2 ((d 1).val - (u 1).val - 1) < fuel2D :=
            (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mpr hlt
          omega
      have hexp2_le : widthExp ((d 2).val - (u 2).val) ≤ fuel2D := by
        dsimp only [widthExp]
        split_ifs with h2
        · exact Nat.zero_le _
        · have hlt : (d 2).val - (u 2).val - 1 < 2 ^ fuel2D := by omega
          have hlog_lt : Nat.log 2 ((d 2).val - (u 2).val - 1) < fuel2D :=
            (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mpr hlt
          omega
      have hpot0 : slicePotential initSt ≤ sFuel := by
        dsimp only [slicePotential, initSt]
        have b1 : (if u 1 < d 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have b2 : (if u 2 < d 2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      obtain ⟨hw0, hw1a, hw1b, hw2a, hw2b, hw_ud⟩ :=
        slice3DTree_spec hf hfu1 hfu2 hfd1 hfd2 sFuel initSt hval0 hpot0
      set w := (slice3DTree xM sFuel initSt).eval f
      have huw : u ≤ w := fun j ↦ by
        fin_cases j
        · exact hw0 ▸ huxM
        · exact hw1a
        · exact hw2a
      have hwd : w ≤ d := fun j ↦ by
        fin_cases j
        · exact hw0 ▸ hxMd
        · exact hw1b
        · exact hw2b
      by_cases hup : w ≤ f w
      · simp only [hup, ↓reduceIte]
        refine ih w d hwd hup hfd ?_
          (by have : (u 1).val ≤ (w 1).val := huw 1; omega)
          (by have : (u 2).val ≤ (w 2).val := huw 2; omega) hsFuel
        rw [hw0]
        rw [Nat.pow_succ] at hxpow
        dsimp only [xM]; omega
      · simp only [hup, ↓reduceIte]
        have hdn : f w ≤ w := hw_ud.resolve_left hup
        refine ih u w huw hfu hdn ?_
          (by have : (w 1).val ≤ (d 1).val := hwd 1; omega)
          (by have : (w 2).val ≤ (d 2).val := hwd 2; omega) hsFuel
        rw [hw0]
        rw [Nat.pow_succ] at hxpow
        dsimp only [xM]; omega

/-- **3D Tarski `O((log n)^2)` quantum query upper bound** (`main.tex:74`, via Fearnley,
Pálvölgyi, and Savani 2022 / Chen and Li 2022): for all `n ≥ 2`,
`tarskiQuantumQueryComplexity n 3 ≤ 14 * (Nat.log 2 n + 3) ^ 2`. -/
theorem tarski_3d_quantum_query_upper_bound_nat {n : ℕ} (hn : 2 ≤ n) :
    tarskiQuantumQueryComplexity n 3 ≤ 14 * (Nat.log 2 n + 3) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (GridLattice n 3) := ⟨fun _ ↦ ⟨0, hn1⟩⟩
  let fuel2D := Nat.log 2 n + 1
  let sFuel := 4 * fuel2D + 2
  let u₀ : GridLattice n 3 := fun _ ↦ ⟨0, hn1⟩
  let d₀ : GridLattice n 3 := fun _ ↦ ⟨n - 1, by omega⟩
  have hpow : n - 1 < 2 ^ fuel2D :=
    (Nat.sub_lt hn1 zero_lt_one).trans (Nat.lt_pow_succ_log_self one_lt_two n)
  let tree := tarski3DBoxTree sFuel fuel2D fuel2D u₀ d₀
  have hdep : tree.depthLe (14 * (Nat.log 2 n + 3) ^ 2) := by
    refine QueryDecisionTree.depthLe_mono (tarski3DBoxTree_depthLe sFuel fuel2D fuel2D u₀ d₀) ?_
    dsimp only [sFuel, fuel2D]; nlinarith
  refine quantumQueryComplexityRel_le_of_decisionTree tree hdep (fun f ↦ ?_)
    (ε := (1 / 3 : ℝ)) (by norm_num)
  exact tarski3DBoxTree_spec sFuel fuel2D f.2 fuel2D u₀ d₀
    (fun _ ↦ Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    (fun _ ↦ Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    (fun i ↦ Fin.le_iff_val_le_val.mpr (by have := (f.1 d₀ i).isLt; dsimp only [d₀]; omega))
    (by simpa [u₀, d₀] using hpow.le) (by simpa [u₀, d₀] using hpow)
    (by simpa [u₀, d₀] using hpow) le_rfl

/-- Real-logarithm `O((log n)^2)` bound converting `Nat.log 2 n` to `Real.log n`: for all `n ≥ 2`,
`(Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2` and hence
`14 * (Nat.log 2 n + 3 : ℝ) ^ 2 ≤ 900 * (Real.log n) ^ 2`. -/
theorem fourteen_mul_natLog_add_three_sq_le {n : ℕ} (hn : 2 ≤ n) :
    ((14 * (Nat.log 2 n + 3) ^ 2 : ℕ) : ℝ) ≤ 900 * (Real.log (n : ℝ)) ^ 2 := by
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2) < 2 := by
      have h1 : (-1 / 2 : ℝ) + 1 < Real.exp (-1 / 2) := Real.add_one_lt_exp (by norm_num)
      have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    rw [← Real.log_exp (1 / 2)]; exact Real.log_lt_log (Real.exp_pos _) hexp
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two (Nat.cast_le.mpr hn)
  have hpow_le : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hnatlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) hpow_le
    rwa [Real.log_pow] at h1
  have hL_le : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith
  have h3_le : (3 : ℝ) ≤ 6 * Real.log (n : ℝ) := by nlinarith
  have hsum_le : (Nat.log 2 n : ℝ) + 3 ≤ 8 * Real.log (n : ℝ) := by linarith
  have hsq : ((Nat.log 2 n : ℝ) + 3) ^ 2 ≤ (8 * Real.log (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_le 2
  push_cast; nlinarith

end Papers.arxiv_2604_08223
