module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2606_18145.PatchingRerouting

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Toric Code Patching Property and Boundary Counterexamples

This file proves the Patching Property (`main.tex:384-393`, `g = 4`, `β = 4`) for Kitaev's 2D
toric code on arbitrary syndromes, along with the shared stabilizer-pushing lemmas used by
`ToricRerouting.lean`, and two verified counterexamples documenting the sharp repairs to
`main.tex:379` and `main.tex:402`.

## Main results

* `toric_patching_property`: toric code patching (`g = 4`, `β = 4`) for arbitrary syndromes.
* `rerouting_literal_weight_bound_counterexample`: verified counterexample to the literal bound
  `|e'| ≤ (g' L / (2^i m)) |e|` (`main.tex:402`).
* `patching_literal_disjoint_subsegment_counterexample`: verified counterexample to the literal
  disjointness `supp e' ∩ T' = ∅` (`main.tex:379`) when `T ⊊ T'`.
-/

public section

namespace Papers.arxiv_2606_18145

/-! ### 4. Kitaev's 2D Toric Code: Patching (`g = 4`, `β = 4`) and Rerouting (`g' = 32`, `β' = 1`)
for Arbitrary Syndromes (`main.tex:384-414`) -/

/-- Pure `X` stabilizer generator of `toricCode2DTTI` at plaquette `p`. -/
def toricXStab {L : ℕ} (p : Plaquette L) : PauliError L 2 :=
  fun i ↦ (toricXVec L p i, 0)

/-- Pure `Z` stabilizer generator of `toricCode2DTTI` at plaquette `p`. -/
def toricZStab {L : ℕ} (p : Plaquette L) : PauliError L 2 :=
  fun i ↦ (0, toricZVec L p i)

private theorem toricXStab_syndrome_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) (p : Plaquette L) :
    (toricCode2DTTI L hL).syndrome (toricXStab p) = 0 := by
  funext ⟨r, ⟨k, hk⟩⟩
  interval_cases k
  · change (toricCode2DTTI L hL).syndrome (toricXStab p) (r, 0) = 0
    rw [toricCode2DTTI_syndrome_zero]
    rcases p with ⟨px, py⟩
    rcases r with ⟨fx, fy⟩
    simp only [toricXStab, toricXVec_apply_zero, toricXVec_apply_one]
    have hcases : ∀ a b c d : ZMod 2, a + a + (b + b) + (c + c) + (d + d) = 0 := by
      intro a b c d; repeat rw [CharTwo.add_self_eq_zero]
    have h1 : (fx = px + 1 ∧ fy = py + 1) ↔ (fx = px + 1 ∧ fy = py + 1) := Iff.rfl
    have h2 : (fx + 1 = px + 1 ∧ fy = py + 1) ↔ (fx = px ∧ fy = py + 1) := by
      constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by linear_combination hx, hy⟩
    have h3 : (fx = px + 1 ∧ fy + 1 = py + 1) ↔ (fx = px + 1 ∧ fy = py) := by
      constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨hx, by linear_combination hy⟩
    have h4 : (fx + 1 = px + 1 ∧ fy + 1 = py + 1) ↔ (fx = px ∧ fy = py) := by
      constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by linear_combination hx, by linear_combination hy⟩
    simp only [h2, h3]
    set a := if fx = px + 1 ∧ fy = py then (1 : ZMod 2) else 0
    set b := if fx = px ∧ fy = py then (1 : ZMod 2) else 0
    set c := if fx = px + 1 ∧ fy = py + 1 then (1 : ZMod 2) else 0
    set d := if fx = px ∧ fy = py + 1 then (1 : ZMod 2) else 0
    have h5 : (if fx = px ∧ fy + 1 = py + 1 then (1 : ZMod 2) else 0) = b := by
      have : (fx = px ∧ fy + 1 = py + 1) ↔ (fx = px ∧ fy = py) := by
        constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨hx, by linear_combination hy⟩
      simp only [this, b]
    have h6 : (if fx + 1 = px + 1 ∧ fy = py then (1 : ZMod 2) else 0) = b := by
      have : (fx + 1 = px + 1 ∧ fy = py) ↔ (fx = px ∧ fy = py) := by
        constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by linear_combination hx, hy⟩
      simp only [this, b]
    rw [h5, h6]
    calc (c + d) + (a + b) + (c + a) + (d + b)
        = (a + a) + (b + b) + (c + c) + (d + d) := by ring
      _ = 0 := hcases a b c d
  · change (toricCode2DTTI L hL).syndrome (toricXStab p) (r, 1) = 0
    rw [toricCode2DTTI_syndrome_one]
    simp [toricXStab]

private theorem toricZStab_syndrome_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) (p : Plaquette L) :
    (toricCode2DTTI L hL).syndrome (toricZStab p) = 0 := by
  funext ⟨r, ⟨k, hk⟩⟩
  interval_cases k
  · change (toricCode2DTTI L hL).syndrome (toricZStab p) (r, 0) = 0
    rw [toricCode2DTTI_syndrome_zero]
    simp [toricZStab]
  · change (toricCode2DTTI L hL).syndrome (toricZStab p) (r, 1) = 0
    rw [toricCode2DTTI_syndrome_one]
    rcases p with ⟨px, py⟩
    rcases r with ⟨fx, fy⟩
    simp only [toricZStab, toricZVec_apply_zero, toricZVec_apply_one]
    have hcases : ∀ a b c d : ZMod 2, a + a + (b + b) + (c + c) + (d + d) = 0 := by
      intro a b c d; repeat rw [CharTwo.add_self_eq_zero]
    set a := if fx + 1 = px ∧ fy + 1 = py then (1 : ZMod 2) else 0
    set b := if fx + 1 = px ∧ fy = py then (1 : ZMod 2) else 0
    set c := if fx = px ∧ fy + 1 = py then (1 : ZMod 2) else 0
    set d := if fx = px ∧ fy = py then (1 : ZMod 2) else 0
    have h1 : (if fx + 1 = px ∧ fy + 1 = py + 1 then (1 : ZMod 2) else 0) = b := by
      have : (fx + 1 = px ∧ fy + 1 = py + 1) ↔ (fx + 1 = px ∧ fy = py) := by
        constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨hx, by linear_combination hy⟩
      simp only [this, b]
    have h2 : (if fx = px ∧ fy + 1 = py + 1 then (1 : ZMod 2) else 0) = d := by
      have : (fx = px ∧ fy + 1 = py + 1) ↔ (fx = px ∧ fy = py) := by
        constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨hx, by linear_combination hy⟩
      simp only [this, d]
    have h3 : (if fx + 1 = px + 1 ∧ fy + 1 = py then (1 : ZMod 2) else 0) = c := by
      have : (fx + 1 = px + 1 ∧ fy + 1 = py) ↔ (fx = px ∧ fy + 1 = py) := by
        constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by linear_combination hx, hy⟩
      simp only [this, c]
    have h4 : (if fx + 1 = px + 1 ∧ fy = py then (1 : ZMod 2) else 0) = d := by
      have : (fx + 1 = px + 1 ∧ fy = py) ↔ (fx = px ∧ fy = py) := by
        constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by linear_combination hx, hy⟩
      simp only [this, d]
    rw [h1, h2, h3, h4]
    calc (a + b) + (c + d) + (a + c) + (b + d)
        = (a + a) + (b + b) + (c + c) + (d + d) := by ring
      _ = 0 := hcases a b c d

private theorem errorSupport_subset_of_notMem {L : ℕ} [NeZero L] {e : PauliError L 2}
    {S : Finset (Qubit L 2)} (h : ∀ v : Site L, ∀ b : Fin 2, (v, b) ∉ S → e (v, b) = 0) :
    errorSupport e ⊆ S := by
  intro ⟨v, b⟩ hmem
  by_contra hnot
  exact (mem_errorSupport.mp hmem) (h v b hnot)

theorem toric_push_X_b1 {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x y : ZMod L) :
    let e' := singleXError (x, y) 1 + toricXStab (x - 1, y)
    (toricCode2DTTI L hL).syndrome e' = (toricCode2DTTI L hL).syndrome (singleXError (x, y) 1) ∧
    (∀ q, (e' q).2 = 0) ∧
    errorSupport e' ⊆ {((x, y + 1), 0), ((x - 1, y + 1), 0), ((x, y + 1), 1)} := by
  intro e'
  refine ⟨?_, ?_, ?_⟩
  · rw [(toricCode2DTTI L hL).syndrome_add, toricXStab_syndrome_zero hL, add_zero]
  · intro q; simp [e', toricXStab]
  · intro ⟨⟨vx, vy⟩, b⟩ hmem
    rw [mem_errorSupport] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    apply hmem
    have h10 : (1 : ZMod L) ≠ 0 := by
      have : Fact (1 < L) := ⟨by omega⟩
      exact one_ne_zero
    rcases (show ∀ c : Fin 2, c = 0 ∨ c = 1 by decide) b with rfl | rfl
    · have h01 : ((vx, vy), (0 : Fin 2)) ≠ ((x, y), 1) := by simp
      have h1 : ¬ (vx = x ∧ vy = y + 1) := fun ⟨hx, hy⟩ ↦ hnot.1 (by simp [hx, hy])
      have h2 : ¬ (vx = x - 1 ∧ vy = y + 1) := fun ⟨hx, hy⟩ ↦ hnot.2.1 (by simp [hx, hy])
      simp [e', toricXStab, sub_add_cancel, h01, h1, h2]
    · have h1 : ¬ (vx = x ∧ vy = y + 1) := fun ⟨hx, hy⟩ ↦ hnot.2.2 (by simp [hx, hy])
      by_cases hxy : vx = x ∧ vy = y
      · rcases hxy with ⟨hvx, hvy⟩
        subst hvx; subst hvy
        ext <;> simp [e', toricXStab, sub_add_cancel, h10, CharTwo.add_self_eq_zero]
      · have hne' : ((vx, vy), (1 : Fin 2)) ≠ ((x, y), 1) := by
          intro h; exact hxy ⟨congrArg (fun p : Qubit L 2 ↦ p.1.1) h,
            congrArg (fun p : Qubit L 2 ↦ p.1.2) h⟩
        simp [e', toricXStab, sub_add_cancel, hne', h1, hxy]

private theorem toric_push_X_b0_step {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x y : ZMod L) :
    let e' := singleXError (x, y) 0 + (toricXStab (x - 1, y - 1) + toricXStab (x - 1, y))
    (toricCode2DTTI L hL).syndrome e' = (toricCode2DTTI L hL).syndrome (singleXError (x, y) 0) ∧
    (∀ q, (e' q).2 = 0) ∧
    errorSupport (e' + singleXError (x - 1, y) 0) ⊆
      {((x, y - 1), 1), ((x, y + 1), 0), ((x - 1, y + 1), 0), ((x, y + 1), 1)} := by
  intro e'
  refine ⟨?_, ?_, ?_⟩
  · rw [(toricCode2DTTI L hL).syndrome_add, (toricCode2DTTI L hL).syndrome_add,
      toricXStab_syndrome_zero hL, toricXStab_syndrome_zero hL, add_zero, add_zero]
  · intro q; simp [e', toricXStab]
  · refine errorSupport_subset_of_notMem fun ⟨vx, vy⟩ b hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases (show ∀ c : Fin 2, c = 0 ∨ c = 1 by decide) b with rfl | rfl
    · have h1 : ¬ (vx = x ∧ vy = y + 1) := fun ⟨hx, hy⟩ ↦ hnot.2.1 (by simp [hx, hy])
      have h2 : ¬ (vx = x - 1 ∧ vy = y + 1) := fun ⟨hx, hy⟩ ↦ hnot.2.2.1 (by simp [hx, hy])
      have h10 : (1 : ZMod L) ≠ 0 := by have : Fact (1 < L) := ⟨by omega⟩; exact one_ne_zero
      by_cases hp : vx = x ∧ vy = y
      · rcases hp with ⟨hvx, hvy⟩; subst vx; subst vy
        have hq : x ≠ x - 1 := fun h ↦ h10 (by linear_combination h)
        have hne2 : ((x, y), (0 : Fin 2)) ≠ ((x - 1, y), 0) := by simp [hq]
        ext <;> simp [e', toricXStab, sub_add_cancel, h10, hq, hne2, CharTwo.add_self_eq_zero]
      · have hne1 : ((vx, vy), (0 : Fin 2)) ≠ ((x, y), 0) := by simp [hp]
        by_cases hq : vx = x - 1 ∧ vy = y
        · rcases hq with ⟨hvx, hvy⟩; subst vx; subst vy
          ext <;> simp [e', toricXStab, sub_add_cancel, h10, hne1, CharTwo.add_self_eq_zero]
        · have hne2 : ((vx, vy), (0 : Fin 2)) ≠ ((x - 1, y), 0) := by simp [hq]
          ext <;> simp [e', toricXStab, sub_add_cancel, h1, h2, hp, hq, hne1, hne2]
    · have h1 : ¬ (vx = x ∧ vy = y - 1) := fun ⟨hx, hy⟩ ↦ hnot.1 (by simp [hx, hy])
      have h2 : ¬ (vx = x ∧ vy = y + 1) := fun ⟨hx, hy⟩ ↦ hnot.2.2.2 (by simp [hx, hy])
      have h01 : ((vx, vy), (1 : Fin 2)) ≠ ((x, y), 0) := by simp
      have h02 : ((vx, vy), (1 : Fin 2)) ≠ ((x - 1, y), 0) := by simp
      simp only [e', Pi.add_apply, toricXStab, toricXVec_apply_one, sub_add_cancel,
        singleXError_apply_ne h01, singleXError_apply_ne h02, h1, h2, ↓reduceIte,
        zero_add, add_zero]
      ext
      · simp only [Prod.fst_add, Prod.fst_zero]
        by_cases ha : vx = x ∧ vy = y <;> simp [ha, CharTwo.add_self_eq_zero]
      · simp

theorem toric_push_Z_b0 {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x y : ZMod L) :
    let e' := singleZError (x, y) 0 + toricZStab (x, y - 1)
    (toricCode2DTTI L hL).syndrome e' = (toricCode2DTTI L hL).syndrome (singleZError (x, y) 0) ∧
    (∀ q, (e' q).1 = 0) ∧
    errorSupport e' ⊆ {((x, y - 1), 0), ((x, y - 1), 1), ((x + 1, y - 1), 1)} := by
  intro e'
  refine ⟨?_, ?_, ?_⟩
  · rw [(toricCode2DTTI L hL).syndrome_add, toricZStab_syndrome_zero hL, add_zero]
  · intro q; simp [e', toricZStab]
  · refine errorSupport_subset_of_notMem fun ⟨vx, vy⟩ b hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases (show ∀ c : Fin 2, c = 0 ∨ c = 1 by decide) b with rfl | rfl
    · have h1 : ¬ (vx = x ∧ vy = y - 1) := fun ⟨hx, hy⟩ ↦ hnot.1 (by simp [hx, hy])
      by_cases ha : vx = x ∧ vy = y
      · rcases ha with ⟨hvx, hvy⟩; subst vx; subst vy
        have hy_ne : y ≠ y - 1 := fun h ↦ h1 ⟨rfl, h⟩
        ext <;> simp [e', toricZStab, sub_add_cancel, hy_ne, CharTwo.add_self_eq_zero]
      · have hne1 : ((vx, vy), (0 : Fin 2)) ≠ ((x, y), 0) := by simp [ha]
        ext <;> simp [e', toricZStab, sub_add_cancel, h1, ha, hne1]
    · have h1 : ¬ (vx = x ∧ vy = y - 1) := fun ⟨hx, hy⟩ ↦ hnot.2.1 (by simp [hx, hy])
      have h2 : ¬ (vx = x + 1 ∧ vy = y - 1) := fun ⟨hx, hy⟩ ↦ hnot.2.2 (by simp [hx, hy])
      have h01 : ((vx, vy), (1 : Fin 2)) ≠ ((x, y), 0) := by simp
      simp [e', toricZStab, h01, h1, h2]

private theorem toric_push_Z_b1_step {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x y : ZMod L) :
    let e' := singleZError (x, y) 1 + (toricZStab (x, y) + toricZStab (x, y - 1))
    (toricCode2DTTI L hL).syndrome e' = (toricCode2DTTI L hL).syndrome (singleZError (x, y) 1) ∧
    (∀ q, (e' q).1 = 0) ∧
    errorSupport (e' + singleZError (x + 1, y) 1) ⊆
      {((x, y + 1), 0), ((x, y - 1), 0), ((x, y - 1), 1), ((x + 1, y - 1), 1)} := by
  intro e'
  refine ⟨?_, ?_, ?_⟩
  · rw [(toricCode2DTTI L hL).syndrome_add, (toricCode2DTTI L hL).syndrome_add,
      toricZStab_syndrome_zero hL, toricZStab_syndrome_zero hL, add_zero, add_zero]
  · intro q; simp [e', toricZStab]
  · refine errorSupport_subset_of_notMem fun ⟨vx, vy⟩ b hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases (show ∀ c : Fin 2, c = 0 ∨ c = 1 by decide) b with rfl | rfl
    · have h1 : ¬ (vx = x ∧ vy = y + 1) := fun ⟨hx, hy⟩ ↦ hnot.1 (by simp [hx, hy])
      have h2 : ¬ (vx = x ∧ vy = y - 1) := fun ⟨hx, hy⟩ ↦ hnot.2.1 (by simp [hx, hy])
      have h01 : ((vx, vy), (0 : Fin 2)) ≠ ((x, y), 1) := by simp
      have h02 : ((vx, vy), (0 : Fin 2)) ≠ ((x + 1, y), 1) := by simp
      simp only [e', Pi.add_apply, toricZStab, toricZVec_apply_zero, sub_add_cancel,
        singleZError_apply_ne h01, singleZError_apply_ne h02, h1, h2, ↓reduceIte,
        add_zero, zero_add]
      ext
      · simp
      · simp only [Prod.snd_add, Prod.snd_zero]
        by_cases ha : vx = x ∧ vy = y <;> simp [ha, CharTwo.add_self_eq_zero]
    · have h1 : ¬ (vx = x ∧ vy = y - 1) := fun ⟨hx, hy⟩ ↦ hnot.2.2.1 (by simp [hx, hy])
      have h2 : ¬ (vx = x + 1 ∧ vy = y - 1) := fun ⟨hx, hy⟩ ↦ hnot.2.2.2 (by simp [hx, hy])
      have h10 : (1 : ZMod L) ≠ 0 := by have : Fact (1 < L) := ⟨by omega⟩; exact one_ne_zero
      by_cases hp : vx = x ∧ vy = y
      · rcases hp with ⟨hvx, hvy⟩; subst vx; subst vy
        have hy_ne : y ≠ y - 1 := fun h ↦ h1 ⟨rfl, h⟩
        have hq : x ≠ x + 1 := fun h ↦ h10 (by linear_combination -h)
        have hne2 : ((x, y), (1 : Fin 2)) ≠ ((x + 1, y), 1) := by simp [hq]
        ext <;> simp [e', toricZStab, h10, hy_ne, hne2, CharTwo.add_self_eq_zero]
      · have hne1 : ((vx, vy), (1 : Fin 2)) ≠ ((x, y), 1) := by simp [hp]
        by_cases hq : vx = x + 1 ∧ vy = y
        · rcases hq with ⟨hvx, hvy⟩; subst vx; subst vy
          have hy_ne : y ≠ y - 1 := fun h ↦ h2 ⟨rfl, h⟩
          ext <;> simp [e', toricZStab, h10, hy_ne, hne1, CharTwo.add_self_eq_zero]
        · have hne2 : ((vx, vy), (1 : Fin 2)) ≠ ((x + 1, y), 1) := by simp [hq]
          ext <;> simp [e', toricZStab, h1, h2, hp, hq, hne1, hne2]

theorem toric_push_X_b0_left {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x₀ y : ZMod L)
    (tL t : ℕ) (hle : tL ≤ t) :
    ∃ e' : PauliError L 2,
      (toricCode2DTTI L hL).syndrome e' =
        (toricCode2DTTI L hL).syndrome (singleXError (x₀ + (t : ZMod L), y) 0) ∧
      errorSupport e' ⊆
        {((x₀ + (tL : ZMod L), y), 0)} ∪
        siteQubits 2 ((Finset.Icc tL t).image fun (u : ℕ) ↦ (x₀ + (u : ZMod L), y + 1)) ∪
        siteQubits 2 ((Finset.Icc (tL + 1) t).image fun (u : ℕ) ↦ (x₀ + (u : ZMod L), y - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = tL + k := ⟨t - tL, by omega⟩
  induction k with
  | zero =>
    refine ⟨singleXError (x₀ + (tL : ZMod L), y) 0, rfl, ?_⟩
    rw [Nat.add_zero, errorSupport_singleXError]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  | succ k ih =>
    obtain ⟨ePrev, hsynP, hsuppP⟩ := ih (by omega)
    let x := x₀ + ((tL + k + 1 : ℕ) : ZMod L)
    have hx_sub : x - 1 = x₀ + ((tL + k : ℕ) : ZMod L) := by
      simp only [x]; push_cast; ring
    have hstep := toric_push_X_b0_step hL x y
    let eStep := singleXError (x, y) 0 + (toricXStab (x - 1, y - 1) + toricXStab (x - 1, y))
    let eCur := eStep + singleXError (x - 1, y) 0 + ePrev
    refine ⟨eCur, ?_, ?_⟩
    · have hself : (toricCode2DTTI L hL).syndrome (singleXError (x - 1, y) 0) +
          (toricCode2DTTI L hL).syndrome ePrev = 0 := by
        rw [hsynP, hx_sub]
        funext g; exact CharTwo.add_self_eq_zero _
      calc (toricCode2DTTI L hL).syndrome eCur
          = (toricCode2DTTI L hL).syndrome eStep +
              ((toricCode2DTTI L hL).syndrome (singleXError (x - 1, y) 0) +
                (toricCode2DTTI L hL).syndrome ePrev) := by
            simp only [eCur, Code2DTTI.syndrome_add, add_assoc]
        _ = (toricCode2DTTI L hL).syndrome (singleXError (x, y) 0) := by
            rw [hself, add_zero, hstep.1]
    · refine (errorSupport_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · refine hstep.2.2.trans ?_
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · refine Finset.mem_union_right _ ?_
          rw [mem_siteQubits]
          exact Finset.mem_image.mpr ⟨tL + k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [mem_siteQubits]
          exact Finset.mem_image.mpr ⟨tL + k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [mem_siteQubits]
          exact Finset.mem_image.mpr
            ⟨tL + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [hx_sub]⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [mem_siteQubits]
          exact Finset.mem_image.mpr ⟨tL + k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
      · refine hsuppP.trans ?_
        refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
        · exact Finset.subset_union_left.trans Finset.subset_union_left
        · refine (Finset.Subset.trans ?_ Finset.subset_union_right).trans Finset.subset_union_left
          intro ⟨v, b⟩ hv
          simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hv ⊢
          obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hv
          exact ⟨u, ⟨hu1, by omega⟩, rfl⟩
        · refine Finset.Subset.trans ?_ Finset.subset_union_right
          intro ⟨v, b⟩ hv
          simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hv ⊢
          obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hv
          exact ⟨u, ⟨hu1, by omega⟩, rfl⟩

theorem toric_push_Z_b1_right {L : ℕ} [NeZero L] (hL : 2 ≤ L) (x₀ y : ZMod L)
    (t tR : ℕ) (hle : t ≤ tR) :
    ∃ e' : PauliError L 2,
      (toricCode2DTTI L hL).syndrome e' =
        (toricCode2DTTI L hL).syndrome (singleZError (x₀ + (t : ZMod L), y) 1) ∧
      errorSupport e' ⊆
        {((x₀ + (tR : ZMod L), y), 1)} ∪
        siteQubits 2 ((Finset.Icc t (tR - 1)).image fun (u : ℕ) ↦ (x₀ + (u : ZMod L), y + 1)) ∪
        siteQubits 2 ((Finset.Icc t tR).image fun (u : ℕ) ↦ (x₀ + (u : ZMod L), y - 1)) := by
  obtain ⟨k, hk⟩ : ∃ k, t + k = tR := ⟨tR - t, by omega⟩
  induction k generalizing t with
  | zero =>
    have ht : t = tR := by omega
    subst ht
    refine ⟨singleZError (x₀ + (t : ZMod L), y) 1, rfl, ?_⟩
    rw [errorSupport_singleZError]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  | succ k ih =>
    obtain ⟨eNext, hsynN, hsuppN⟩ := ih (t + 1) (by omega) (by omega)
    let x := x₀ + (t : ZMod L)
    have hx_add : x + 1 = x₀ + ((t + 1 : ℕ) : ZMod L) := by
      simp only [x]; push_cast; ring
    have hstep := toric_push_Z_b1_step hL x y
    let eStep := singleZError (x, y) 1 + (toricZStab (x, y) + toricZStab (x, y - 1))
    let eCur := eStep + singleZError (x + 1, y) 1 + eNext
    refine ⟨eCur, ?_, ?_⟩
    · have hself : (toricCode2DTTI L hL).syndrome (singleZError (x + 1, y) 1) +
          (toricCode2DTTI L hL).syndrome eNext = 0 := by
        rw [hsynN, hx_add]
        funext g; exact CharTwo.add_self_eq_zero _
      calc (toricCode2DTTI L hL).syndrome eCur
          = (toricCode2DTTI L hL).syndrome eStep +
              ((toricCode2DTTI L hL).syndrome (singleZError (x + 1, y) 1) +
                (toricCode2DTTI L hL).syndrome eNext) := by
            simp only [eCur, Code2DTTI.syndrome_add, add_assoc]
        _ = (toricCode2DTTI L hL).syndrome (singleZError (x, y) 1) := by
            rw [hself, add_zero, hstep.1]
    · refine (errorSupport_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · refine hstep.2.2.trans ?_
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [mem_siteQubits]
          exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
        · refine Finset.mem_union_right _ ?_
          rw [mem_siteQubits]
          exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
        · refine Finset.mem_union_right _ ?_
          rw [mem_siteQubits]
          exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
        · refine Finset.mem_union_right _ ?_
          rw [mem_siteQubits]
          exact Finset.mem_image.mpr
            ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [hx_add]⟩
      · refine hsuppN.trans ?_
        refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
        · exact Finset.subset_union_left.trans Finset.subset_union_left
        · refine (Finset.Subset.trans ?_ Finset.subset_union_right).trans Finset.subset_union_left
          intro ⟨v, b⟩ hv
          simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hv ⊢
          obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hv
          exact ⟨u, ⟨by omega, hu2⟩, rfl⟩
        · refine Finset.Subset.trans ?_ Finset.subset_union_right
          intro ⟨v, b⟩ hv
          simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hv ⊢
          obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hv
          exact ⟨u, ⟨by omega, hu2⟩, rfl⟩

/-- Decomposition of any Pauli error on a finite set `A` into single-qubit `X` and `Z` terms. -/
theorem pauliError_eq_sum_single {L q : ℕ} [NeZero L] {e : PauliError L q}
    {A : Finset (Qubit L q)} (hsupp : errorSupport e ⊆ A) :
    e = ∑ i ∈ A,
      ((if (e i).1 = 1 then singleXError i.1 i.2 else 0) +
       (if (e i).2 = 1 then singleZError i.1 i.2 else 0)) := by
  funext ⟨v, b⟩
  rw [Finset.sum_apply]
  by_cases hj : (v, b) ∈ A
  · rw [Finset.sum_eq_single (v, b)]
    · simp only [Pi.add_apply]
      rcases hval : e (v, b) with ⟨x, z⟩
      have hZ2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hZ2 x with rfl | rfl <;> rcases hZ2 z with rfl | rfl <;> simp
    · intro i _ hne
      simp only [Pi.add_apply]
      have hne' : (v, b) ≠ (i.1, i.2) := hne.symm
      split_ifs <;> simp [hne']
    · intro h; exact (h hj).elim
  · have hej : e (v, b) = 0 := by
      by_contra hne
      exact hj (hsupp ((mem_errorSupport).mpr hne))
    rw [hej, Finset.sum_eq_zero]
    intro i hi
    have hne' : (v, b) ≠ (i.1, i.2) := fun h ↦ hj (h ▸ hi)
    simp only [Pi.add_apply]
    split_ifs <;> simp [hne']

/-- Transposing a shift swaps `(a, b)` and `(c, d)`. -/
@[expose] def transposeShift {G : GridSpec} (sh : Shift G) : Shift G :=
  ⟨sh.b, sh.a, sh.d, sh.c⟩

/-- Transposing a segment swaps `.horiz ↔ .vert`. -/
@[expose] def transposeSeg {G : GridSpec} {i : ℕ} (T : Segment G i) : Segment G i :=
  ⟨match T.orient with | .horiz => .vert | .vert => .horiz, T.linePos, T.segPos⟩

/-- Transposing a vertical segment gives a horizontal segment. -/
theorem transposeSeg_orient_of_vert {G : GridSpec} {i : ℕ} {T : Segment G i}
    (h : T.orient = .vert) : (transposeSeg T).orient = .horiz := by
  rcases T with ⟨o, lp, sp⟩; cases h; rfl

/-- Transposing a horizontal segment gives a vertical segment. -/
theorem transposeSeg_orient_of_horiz {G : GridSpec} {i : ℕ} {T : Segment G i}
    (h : T.orient = .horiz) : (transposeSeg T).orient = .vert := by
  rcases T with ⟨o, lp, sp⟩; cases h; rfl

theorem segOffsetPoint_transpose {G : GridSpec} (sh : Shift G) {i : ℕ}
    (T : Segment G i) (t : ℕ) (d : ℤ) :
    segOffsetPoint (transposeShift sh) (transposeSeg T) t d =
      (segOffsetPoint sh T t d).swap := by
  cases ho : T.orient
  · rw [segOffsetPoint_of_vert (transposeShift sh) (transposeSeg_orient_of_horiz ho),
      segOffsetPoint_of_horiz sh ho]
    simp [transposeShift, transposeSeg, Shift.xOriginNat_eq, Shift.yOriginNat_eq]
  · rw [segOffsetPoint_of_horiz (transposeShift sh) (transposeSeg_orient_of_vert ho),
      segOffsetPoint_of_vert sh ho]
    simp [transposeShift, transposeSeg, Shift.xOriginNat_eq, Shift.yOriginNat_eq]

theorem toricTranspose_siteQubits {L : ℕ} [NeZero L] (e : PauliError L 2)
    (S : Finset (Site L)) :
    (∀ q ∈ errorSupport e, q ∈ siteQubits 2 S) ↔
      (∀ q ∈ errorSupport (toricTranspose e), q ∈ siteQubits 2 (S.image Prod.swap)) := by
  constructor
  · intro h ⟨⟨x, y⟩, b⟩ hq
    have hmem : ((y, x), 1 - b) ∈ errorSupport e := (mem_errorSupport_toricTranspose e x y b).mp hq
    have hv := (mem_siteQubits (q := 2)).mp (h _ hmem)
    exact (mem_siteQubits (q := 2)).mpr (Finset.mem_image.mpr ⟨(y, x), hv, rfl⟩)
  · intro h ⟨⟨x, y⟩, b⟩ hq
    have hsub : (1 : Fin 2) - (1 - b) = b := by fin_cases b <;> rfl
    have hmem : ((y, x), 1 - b) ∈ errorSupport (toricTranspose e) := by
      rw [mem_errorSupport_toricTranspose, hsub]; exact hq
    have hv := (mem_siteQubits (q := 2)).mp (h _ hmem)
    rw [Finset.mem_image] at hv
    obtain ⟨⟨x', y'⟩, hv', heq⟩ := hv
    have hx : x = x' := (Prod.mk.inj heq).2.symm
    have hy : y = y' := (Prod.mk.inj heq).1.symm
    subst hx; subst hy
    exact (mem_siteQubits (q := 2)).mpr hv'

private theorem toric_patching_horiz (P : PortalSpec) (_hq : P.q = 2)
    (sh : Shift P.toGridSpec) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ P.i₀)
    (T : Segment P.toGridSpec i) (hHoriz : T.orient = .horiz)
    (e : PauliError P.L 2) (hsupp : errorSupport e ⊆ siteQubits 2 (segInterior sh T)) :
    ∃ e' : PauliError P.L 2,
      errorSupport e' ⊆ siteQubits 2 (segBuffer1 sh T) ∧
      (toricCode2DTTI P.L (by have := P.six_le_L; omega)).syndrome e' =
        (toricCode2DTTI P.L (by have := P.six_le_L; omega)).syndrome e ∧
      errorWeight e' ≤ 4 * P.sideLen i ∧
      (errorSupport e' ∩ siteQubits 2 (segSites sh T)).card ≤ 4 := by
  have hL2 : 2 ≤ P.L := by have := P.six_le_L; omega
  have hs4 := P.four_le_sideLen i
  have hs_lt := P.sideLen_lt_L hi1 hi2
  let x₀ : ZMod P.L := ((sh.xOriginNat + T.segPos.val * P.sideLen i : ℕ) : ZMod P.L)
  let y₀ : ZMod P.L := ((sh.yOriginNat + T.linePos.val * P.sideLen i : ℕ) : ZMod P.L)
  have hpt : ∀ (t : ℕ) (d : ℤ),
      segOffsetPoint sh T t d = (x₀ + (t : ZMod P.L), y₀ + (d : ZMod P.L)) := by
    intro t d; rw [segOffsetPoint_of_horiz sh hHoriz]; simp only [x₀, y₀]; push_cast; rfl
  let topSites : Finset (Site P.L) :=
    (Finset.Icc 1 (P.sideLen i - 1)).image fun u ↦ segOffsetPoint sh T u 1
  let botSites : Finset (Site P.L) :=
    (Finset.Icc 1 (P.sideLen i - 1)).image fun u ↦ segOffsetPoint sh T u (-1)
  let endSites : Finset (Site P.L) := {segPoint sh T 1, segPoint sh T (P.sideLen i - 1)}
  let allow : Finset (Qubit P.L 2) := siteQubits 2 (topSites ∪ botSites ∪ endSites)
  have hterm : ∀ q ∈ siteQubits 2 (segInterior sh T),
      ∃ r : PauliError P.L 2,
        errorSupport r ⊆ allow ∧
        (toricCode2DTTI P.L hL2).syndrome r =
          (toricCode2DTTI P.L hL2).syndrome
            ((if (e q).1 = 1 then singleXError q.1 q.2 else 0) +
             (if (e q).2 = 1 then singleZError q.1 q.2 else 0)) := by
    intro ⟨v, b⟩ hqMem
    rw [mem_siteQubits] at hqMem
    obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp hqMem
    have hpt0 : segPoint sh T t = (x₀ + (t : ZMod P.L), y₀) := by
      simpa [segPoint_eq_segOffsetPoint] using hpt t 0
    have hX : ∃ rX : PauliError P.L 2, errorSupport rX ⊆ allow ∧
        (toricCode2DTTI P.L hL2).syndrome rX =
          (toricCode2DTTI P.L hL2).syndrome (singleXError (segPoint sh T t) b) := by
      fin_cases b
      · obtain ⟨rX, hsyn, hsuppX⟩ := toric_push_X_b0_left hL2 x₀ y₀ 1 t (by omega)
        refine ⟨rX, ?_, by simpa [hpt0] using hsyn⟩
        refine hsuppX.trans (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
        · rw [Finset.singleton_subset_iff]
          refine (mem_siteQubits (q := 2)).mpr (Finset.mem_union_right _ ?_)
          have h1pt : (x₀ + ((1 : ℕ) : ZMod P.L), y₀) = segPoint sh T 1 := by
            simpa [segPoint_eq_segOffsetPoint] using (hpt 1 0).symm
          change (x₀ + ((1 : ℕ) : ZMod P.L), y₀) ∈ endSites
          rw [h1pt]; simp [endSites]
        · intro ⟨w, j⟩ hw
          simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hw
          obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hw
          refine (mem_siteQubits (q := 2)).mpr
            (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          exact Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu1, by omega⟩, by simpa using hpt u 1⟩
        · intro ⟨w, j⟩ hw
          simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hw
          obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hw
          refine (mem_siteQubits (q := 2)).mpr
            (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          exact Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by simpa [sub_eq_add_neg] using hpt u (-1)⟩
      · by_cases ht_eq1 : t = 1
        · subst ht_eq1
          refine ⟨singleXError (segPoint sh T 1) 1, ?_, rfl⟩
          rw [errorSupport_singleXError, Finset.singleton_subset_iff]
          exact (mem_siteQubits (q := 2)).mpr (Finset.mem_union_right _ (by simp [endSites]))
        · have hpush := toric_push_X_b1 hL2 (x₀ + (t : ZMod P.L)) y₀
          refine ⟨singleXError (x₀ + (t : ZMod P.L), y₀) 1 +
            toricXStab (x₀ + (t : ZMod P.L) - 1, y₀), ?_, by simpa [hpt0] using hpush.1⟩
          refine hpush.2.2.trans ?_
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          have htm1 : x₀ + (t : ZMod P.L) - 1 = x₀ + ((t - 1 : ℕ) : ZMod P.L) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rcases hq with rfl | rfl | rfl
          · refine (mem_siteQubits (q := 2)).mpr
              (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by simpa using hpt t 1⟩
          · refine (mem_siteQubits (q := 2)).mpr
              (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
            exact Finset.mem_image.mpr ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by rw [hpt (t - 1) 1, ← htm1]; simp⟩
          · refine (mem_siteQubits (q := 2)).mpr
              (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by simpa using hpt t 1⟩
    have hZ : ∃ rZ : PauliError P.L 2, errorSupport rZ ⊆ allow ∧
        (toricCode2DTTI P.L hL2).syndrome rZ =
          (toricCode2DTTI P.L hL2).syndrome (singleZError (segPoint sh T t) b) := by
      fin_cases b
      · by_cases ht_last : t = P.sideLen i - 1
        · subst ht_last
          refine ⟨singleZError (segPoint sh T (P.sideLen i - 1)) 0, ?_, rfl⟩
          rw [errorSupport_singleZError, Finset.singleton_subset_iff]
          exact (mem_siteQubits (q := 2)).mpr (Finset.mem_union_right _ (by simp [endSites]))
        · have hpush := toric_push_Z_b0 hL2 (x₀ + (t : ZMod P.L)) y₀
          refine ⟨singleZError (x₀ + (t : ZMod P.L), y₀) 0 +
            toricZStab (x₀ + (t : ZMod P.L), y₀ - 1), ?_, by simpa [hpt0] using hpush.1⟩
          refine hpush.2.2.trans ?_
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          have htp1 : x₀ + (t : ZMod P.L) + 1 = x₀ + ((t + 1 : ℕ) : ZMod P.L) := by
            push_cast; ring
          rcases hq with rfl | rfl | rfl
          · refine (mem_siteQubits (q := 2)).mpr
              (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by simpa [sub_eq_add_neg] using hpt t (-1)⟩
          · refine (mem_siteQubits (q := 2)).mpr
              (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by simpa [sub_eq_add_neg] using hpt t (-1)⟩
          · refine (mem_siteQubits (q := 2)).mpr
              (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by rw [hpt (t + 1) (-1), ← htp1]; simp [sub_eq_add_neg]⟩
      · obtain ⟨rZ, hsyn, hsuppZ⟩ := toric_push_Z_b1_right hL2 x₀ y₀ t (P.sideLen i - 1) (by omega)
        refine ⟨rZ, ?_, by simpa [hpt0] using hsyn⟩
        refine hsuppZ.trans (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
        · rw [Finset.singleton_subset_iff]
          refine (mem_siteQubits (q := 2)).mpr (Finset.mem_union_right _ ?_)
          have hlast : (x₀ + ((P.sideLen i - 1 : ℕ) : ZMod P.L), y₀) =
              segPoint sh T (P.sideLen i - 1) := by
            simpa [segPoint_eq_segOffsetPoint] using (hpt (P.sideLen i - 1) 0).symm
          change (x₀ + ((P.sideLen i - 1 : ℕ) : ZMod P.L), y₀) ∈ endSites
          rw [hlast]; simp [endSites]
        · intro ⟨w, j⟩ hw
          simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hw
          obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hw
          refine (mem_siteQubits (q := 2)).mpr
            (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          exact Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by simpa using hpt u 1⟩
        · intro ⟨w, j⟩ hw
          simp only [mem_siteQubits, Finset.mem_image, Finset.mem_Icc] at hw
          obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hw
          refine (mem_siteQubits (q := 2)).mpr
            (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          exact Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by simpa [sub_eq_add_neg] using hpt u (-1)⟩
    obtain ⟨rX, hXsupp, hXsyn⟩ := hX
    obtain ⟨rZ, hZsupp, hZsyn⟩ := hZ
    refine ⟨(if (e (segPoint sh T t, b)).1 = 1 then rX else 0) +
            (if (e (segPoint sh T t, b)).2 = 1 then rZ else 0), ?_, ?_⟩
    · refine (errorSupport_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · split_ifs
        · exact hXsupp
        · simp
      · split_ifs
        · exact hZsupp
        · simp
    · rw [(toricCode2DTTI P.L hL2).syndrome_add, (toricCode2DTTI P.L hL2).syndrome_add]
      congr 1
      · split_ifs
        · exact hXsyn
        · rfl
      · split_ifs
        · exact hZsyn
        · rfl
  classical
  let termFn : Qubit P.L 2 → PauliError P.L 2 := fun q ↦
    if hqMem : q ∈ siteQubits 2 (segInterior sh T) then (hterm q hqMem).choose else 0
  let e' := ∑ q ∈ siteQubits 2 (segInterior sh T), termFn q
  have he'_allow : errorSupport e' ⊆ allow := by
    refine (errorSupport_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun q hqMem ↦ ?_)
    simp only [termFn, hqMem, ↓reduceDIte]
    exact (hterm q hqMem).choose_spec.1
  have hallow_buf1 : allow ⊆ siteQubits 2 (segBuffer1 sh T) := by
    intro ⟨v, b⟩ hv
    simp only [allow, mem_siteQubits, Finset.mem_union, topSites, botSites, endSites,
      Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hv
    rw [mem_siteQubits, mem_segBuffer1]
    rcases hv with ((⟨u, ⟨hu1, hu2⟩, rfl⟩ | ⟨u, ⟨hu1, hu2⟩, rfl⟩) | rfl | rfl)
    · exact ⟨u, 1, by omega, by omega, by omega, by omega, rfl⟩
    · exact ⟨u, -1, by omega, by omega, by omega, by omega, rfl⟩
    · exact ⟨1, 0, by omega, by omega, by omega, by omega, rfl⟩
    · exact ⟨P.sideLen i - 1, 0, by omega, by omega, by omega, by omega, rfl⟩
  refine ⟨e', he'_allow.trans hallow_buf1, ?_, ?_, ?_⟩
  · rw [(toricCode2DTTI P.L hL2).syndrome_sum]
    have hcongr : (∑ q ∈ siteQubits 2 (segInterior sh T),
        (toricCode2DTTI P.L hL2).syndrome (termFn q)) =
        ∑ q ∈ siteQubits 2 (segInterior sh T),
          (toricCode2DTTI P.L hL2).syndrome
            ((if (e q).1 = 1 then singleXError q.1 q.2 else 0) +
             (if (e q).2 = 1 then singleZError q.1 q.2 else 0)) :=
      Finset.sum_congr rfl fun q hqMem ↦ by
        simp only [termFn, hqMem, ↓reduceDIte]
        exact (hterm q hqMem).choose_spec.2
    rw [hcongr, ← (toricCode2DTTI P.L hL2).syndrome_sum, ← pauliError_eq_sum_single hsupp]
  · have htop : topSites.card ≤ P.sideLen i - 1 := by
      refine Finset.card_image_le.trans ?_; simp
    have hbot : botSites.card ≤ P.sideLen i - 1 := by
      refine Finset.card_image_le.trans ?_; simp
    have hend : endSites.card ≤ 2 := by
      unfold endSites
      calc ({_, _} : Finset (Site P.L)).card
          ≤ ({_} : Finset (Site P.L)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    calc errorWeight e'
        = (errorSupport e').card := (card_errorSupport e').symm
      _ ≤ allow.card := Finset.card_le_card he'_allow
      _ = (topSites ∪ botSites ∪ endSites).card * 2 := card_siteQubits _
      _ ≤ (topSites.card + botSites.card + endSites.card) * 2 := by
          refine Nat.mul_le_mul_right 2 ?_
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ ((P.sideLen i - 1) + (P.sideLen i - 1) + 2) * 2 :=
          Nat.mul_le_mul_right 2 (by omega)
      _ = 4 * P.sideLen i := by omega
  · have hsub : errorSupport e' ∩ siteQubits 2 (segSites sh T) ⊆ siteQubits 2 endSites := by
      intro ⟨v, b⟩ hv
      rw [Finset.mem_inter] at hv
      have hvA := (mem_siteQubits (q := 2)).mp (he'_allow hv.1)
      have hvS := (mem_siteQubits (q := 2)).mp hv.2
      obtain ⟨t', ht', heq⟩ := (mem_segSites sh T).mp hvS
      rw [mem_siteQubits]
      simp only [Finset.mem_union, topSites, botSites, Finset.mem_image, Finset.mem_Icc] at hvA
      rcases hvA with ((⟨u, ⟨hu1, hu2⟩, rfl⟩ | ⟨u, ⟨hu1, hu2⟩, rfl⟩) | hEnd)
      · exfalso
        have := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := 1)
          (by omega) (by omega) (by omega) (by omega) heq).2
        omega
      · exfalso
        have := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := -1)
          (by omega) (by omega) (by omega) (by omega) heq).2
        omega
      · exact hEnd
    calc (errorSupport e' ∩ siteQubits 2 (segSites sh T)).card
        ≤ (siteQubits 2 endSites).card := Finset.card_le_card hsub
      _ = endSites.card * 2 := card_siteQubits _
      _ ≤ 2 * 2 := by
          refine Nat.mul_le_mul_right 2 ?_
          unfold endSites
          calc ({_, _} : Finset (Site P.L)).card
              ≤ ({_} : Finset (Site P.L)).card + 1 := Finset.card_insert_le _ _
            _ = 2 := by simp
      _ = 4 := by norm_num

/-- **Toric Code Patching Property (`main.tex:384-393`)**: holds for EVERY syndrome `σ` of
`toricCode2DTTI` with `g = 4` and `β = 4` (supported on `segBuffer1 ⊆ segBuffer`). -/
theorem toric_patching_property (P : PortalSpec) (hq : P.q = 2)
    (sh : Shift P.toGridSpec) (σ : Syndrome P.L 2) :
    HasPatchingProperty P
      (hq ▸ toricCode2DTTI P.L (by have := P.six_le_L; omega)) sh σ 4 4 := by
  cases P with
  | mk G k₀ hk₀ hs₀ portalExp r =>
    cases G with
    | mk s₀ i₀ q hs₀_3 hi₀ hq1 =>
      dsimp only at hq
      subst hq
      intro i hi1 hi2 T e₀ _
      dsimp only
      let e := restrictError (siteQubits 2 (segInterior sh T)) e₀
      have hL2 : 2 ≤ (GridSpec.mk s₀ i₀ 2 hs₀_3 hi₀ hq1).L := by
        have := (GridSpec.mk s₀ i₀ 2 hs₀_3 hi₀ hq1).six_le_L; omega
      have he_supp : errorSupport e ⊆ siteQubits 2 (segInterior sh T) := by
        rw [errorSupport_restrictError]; exact Finset.inter_subset_right
      cases ho : T.orient with
      | horiz =>
        obtain ⟨e', hbuf1, hsyn, hwt, hT⟩ :=
          toric_patching_horiz ⟨⟨s₀, i₀, 2, hs₀_3, hi₀, hq1⟩, k₀, hk₀, hs₀, portalExp, r⟩
            rfl sh hi1 hi2 T ho e he_supp
        have hbuf : errorSupport e' ⊆ siteQubits 2 (segBuffer sh T) :=
          hbuf1.trans fun ⟨v, b⟩ hv ↦
            (mem_siteQubits (q := 2)).mpr
              (segBuffer1_subset_segBuffer sh T ((mem_siteQubits (q := 2)).mp hv))
        exact ⟨e', hbuf, hsyn, hwt, hT, patching_disjoint_lowerLevel sh hi2 T hbuf⟩
      | vert =>
        let shT := transposeShift sh
        let TT := transposeSeg T
        have hTT_horiz : TT.orient = .horiz := by simp [TT, transposeSeg, ho]
        have heT_supp : errorSupport (toricTranspose e) ⊆ siteQubits 2 (segInterior shT TT) := by
          intro q hq
          have h1 := (toricTranspose_siteQubits e (segInterior sh T)).mp
            (fun _ hx ↦ he_supp hx) q hq
          rw [mem_siteQubits, Finset.mem_image] at h1
          obtain ⟨v, hv, hvq⟩ := h1
          obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp hv
          rw [mem_siteQubits, mem_segInterior, ← hvq]
          exact ⟨t, ht1, ht2,
            by simpa [segPoint_eq_segOffsetPoint] using segOffsetPoint_transpose sh T t 0⟩
        obtain ⟨eT', hbuf1, hsynT, hwtT, hTT⟩ :=
          toric_patching_horiz ⟨⟨s₀, i₀, 2, hs₀_3, hi₀, hq1⟩, k₀, hk₀, hs₀, portalExp, r⟩
            rfl shT hi1 hi2 TT hTT_horiz (toricTranspose e) heT_supp
        let e' := toricTranspose eT'
        have hbuf1' : errorSupport e' ⊆ siteQubits 2 (segBuffer1 sh T) := by
          intro q hq
          have h1 := (toricTranspose_siteQubits eT' (segBuffer1 shT TT)).mp
            (fun _ hx ↦ hbuf1 hx) q hq
          rw [mem_siteQubits, Finset.mem_image] at h1
          obtain ⟨v, hv, hvq⟩ := h1
          obtain ⟨t, d, ht1, ht2, hd1, hd2, rfl⟩ := (mem_segBuffer1 shT TT).mp hv
          rw [mem_siteQubits, mem_segBuffer1, ← hvq]
          refine ⟨t, d, ht1, ht2, hd1, hd2, ?_⟩
          have hsw := segOffsetPoint_transpose sh T t d
          simpa [shT, TT] using (congrArg Prod.swap hsw).symm
        have hbuf : errorSupport e' ⊆ siteQubits 2 (segBuffer sh T) :=
          hbuf1'.trans fun ⟨v, b⟩ hv ↦
            (mem_siteQubits (q := 2)).mpr
              (segBuffer1_subset_segBuffer sh T ((mem_siteQubits (q := 2)).mp hv))
        refine ⟨e', hbuf, ?_, ?_, ?_, patching_disjoint_lowerLevel sh hi2 T hbuf⟩
        · funext ⟨⟨fx, fy⟩, k⟩
          rw [toricCode2DTTI_syndrome_transpose hL2 eT' fx fy k]
          have h := congrFun hsynT ((fy, fx), k)
          rw [h, toricCode2DTTI_syndrome_transpose hL2 e fy fx k]
        · simpa [e', errorWeight_toricTranspose] using hwtT
        · have hbij : (errorSupport e' ∩ siteQubits 2 (segSites sh T)).card =
              (errorSupport eT' ∩ siteQubits 2 (segSites shT TT)).card := by
            refine Finset.card_bij (fun ⟨⟨x, y⟩, b⟩ _ ↦ ((y, x), 1 - b))
              (fun ⟨⟨x, y⟩, b⟩ hq ↦ ?_)
              (fun ⟨⟨x₁, y₁⟩, b₁⟩ _ ⟨⟨x₂, y₂⟩, b₂⟩ _ heq ↦ ?_)
              (fun ⟨⟨x, y⟩, b⟩ hq ↦ ⟨((y, x), 1 - b), ?_, by fin_cases b <;> rfl⟩)
            · rw [Finset.mem_inter] at hq ⊢
              refine ⟨(mem_errorSupport_toricTranspose eT' x y b).mp hq.1, ?_⟩
              obtain ⟨t, ht, hpt⟩ := (mem_segSites sh T).mp ((mem_siteQubits (q := 2)).mp hq.2)
              rw [mem_siteQubits, mem_segSites]
              refine ⟨t, ht, ?_⟩
              have hsw := segOffsetPoint_transpose sh T t 0
              change segOffsetPoint shT TT t 0 = (y, x)
              rw [hsw]
              exact congrArg Prod.swap hpt
            · rcases Prod.mk.inj heq with ⟨hp, hb⟩
              rcases Prod.mk.inj hp with ⟨hy, hx⟩
              have hb' : b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> simp_all
              subst hx; subst hy; subst hb'; rfl
            · rw [Finset.mem_inter] at hq ⊢
              have hsub : (1 : Fin 2) - (1 - b) = b := by fin_cases b <;> rfl
              refine ⟨by rw [mem_errorSupport_toricTranspose, hsub]; exact hq.1, ?_⟩
              obtain ⟨t, ht, hpt⟩ := (mem_segSites shT TT).mp ((mem_siteQubits (q := 2)).mp hq.2)
              rw [mem_siteQubits, mem_segSites]
              refine ⟨t, ht, ?_⟩
              have hsw : segOffsetPoint shT TT t 0 = (segOffsetPoint sh T t 0).swap :=
                segOffsetPoint_transpose sh T t 0
              have hsw' := congrArg Prod.swap (hsw.symm.trans hpt)
              simpa [segPoint_eq_segOffsetPoint] using hsw'
          rw [hbij]; exact hTT


/-! ### 5. Verified Counterexamples to the Literal Forms of `main.tex:379` and `main.tex:402` -/

/-- **Counterexample to the literal inequality `|e'| ≤ (g' L / (2^i m)) |e|` (`main.tex:402`)**:
for EVERY constant `g' : ℕ`, there exists a `PortalSpec` `P` (with `q = 2`, `s₀ = 4`, `i₀ = 1`,
`L = 8`), a level-`i₀` segment `T`, and a single-qubit error `e₀` supported on `T^\circ` such that
EVERY equivalent error `e'` in the 2D toric code violates `|e'| ≤ (g' L / (2^i₀ m)) |e|`. This
occurs whenever `sideLen i₀ < m / g'`, confirming that the sharp weight-increase form
`|e'| ≤ |e| + (g' L / (2^i m)) |supp e \ P_T|` in `HasReroutingProperty` is necessary. -/
theorem rerouting_literal_weight_bound_counterexample (g' : ℕ) :
    ∃ (P : PortalSpec) (_ : P.q = 2) (sh : Shift P.toGridSpec)
      (T : Segment P.toGridSpec P.i₀) (e₀ : PauliError P.L 2),
      let C := toricCode2DTTI P.L (by have := P.six_le_L; omega)
      let e := restrictError (siteQubits 2 (segInterior sh T)) e₀
      errorWeight e = 1 ∧
      ∀ e' : PauliError P.L 2, C.syndrome e' = C.syndrome e →
        ¬ ((errorWeight e' : ℝ) ≤
          ((g' * P.L : ℝ) / ((2 ^ P.i₀ : ℝ) * (P.portalBound : ℝ))) * (errorWeight e : ℝ)) := by
  let pExp : ℕ := g' + 2
  let G : GridSpec := ⟨4, 1, 2, by decide, by decide, by decide⟩
  let P : PortalSpec := ⟨G, 2, le_rfl, by decide, pExp, 1⟩
  let sh : Shift G := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let T : Segment G 1 := ⟨.horiz, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let e₀ : PauliError G.L 2 := singleXError (1, 0) 0
  have he_eq : restrictError (siteQubits 2 (segInterior sh T)) e₀ = e₀ := by
    refine restrictError_eq_self ?_
    rw [errorSupport_singleXError, Finset.singleton_subset_iff, mem_siteQubits, mem_segInterior]
    exact ⟨1, by decide, by decide,
      by simp [T, sh, Shift.xOriginNat_eq, Shift.yOriginNat_eq]⟩
  refine ⟨P, rfl, sh, T, e₀, ?_, ?_⟩
  · rw [he_eq]
    exact errorWeight_singleXError (1, 0) 0
  · intro e' hsyn hle
    have hL2 : 2 ≤ P.L := by have := P.six_le_L; omega
    rw [he_eq] at hsyn hle
    have he'_ne : e' ≠ 0 := by
      intro h0
      subst h0
      have h1 := congrFun hsyn ((1, 0), 0)
      rw [(toricCode2DTTI P.L hL2).syndrome_zero, Pi.zero_apply,
        toricCode2DTTI_syndrome_zero] at h1
      have hne : (toricCode2DTTI P.L hL2).syndrome e₀ ((1, 0), 0) = 1 := by
        rw [toricCode2DTTI_syndrome_zero]
        have h10 : (((1, 1), (0 : Fin 2)) : Qubit P.L 2) ≠ ((1, 0), 0) := by
          intro h
          have h8 : (1 : ZMod P.L) = 0 := congrArg (fun q : Qubit P.L 2 ↦ q.1.2) h
          exact absurd (show (1 : ZMod 8) = 0 from h8) (by decide)
        simp [e₀, h10]
      rw [toricCode2DTTI_syndrome_zero] at hne
      rw [hne] at h1
      exact absurd h1 (by decide)
    have hwt1 : 1 ≤ errorWeight e' := by
      rw [← card_errorSupport, Finset.one_le_card]
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply he'_ne
      funext q
      by_contra hq
      have : q ∈ errorSupport e' := (mem_errorSupport).mpr hq
      rw [h] at this
      exact Finset.notMem_empty q this
    rw [errorWeight_singleXError, Nat.cast_one, mul_one] at hle
    have h1_le : (1 : ℝ) ≤ (g' * (P.L : ℝ)) / ((2 ^ P.i₀ : ℝ) * (P.portalBound : ℝ)) :=
      le_trans (by exact_mod_cast hwt1) hle
    have hdenom_pos : (0 : ℝ) < (2 ^ P.i₀ : ℝ) * (P.portalBound : ℝ) := by
      have := P.four_le_portalBound; positivity
    rw [le_div_iff₀ hdenom_pos, one_mul] at h1_le
    have hnat : 2 ^ P.i₀ * P.portalBound ≤ g' * P.L := by exact_mod_cast h1_le
    have hLval : P.L = 8 := rfl
    have hi0val : P.i₀ = 1 := rfl
    have hpow : g' + 2 < 2 ^ pExp := Nat.lt_two_pow_self
    have hm_ge : 6 * 2 ^ pExp ≤ P.portalBound := by
      change 6 * 2 ^ pExp ≤ (3 * (2 ^ pExp + 1) - 2) * 2
      omega
    rw [hLval, hi0val] at hnat
    omega

/-- **Counterexample to the literal disjointness `supp e' ∩ T' = ∅` (`main.tex:379`)**:
when `T` (level `2`) is a strict subsegment of a lower-level segment `T'` (level `1`) on the same
horizontal line of `toricCode2DTTI 16`, a single-qubit `X`-error on `T^\circ` cannot have ANY
equivalent error `e'` supported on `B_T` with `supp e' ∩ T' = ∅`. Thus item 3 of `lem:patching`
necessarily governs `(supp e' \ T) ∩ T' = ∅` (as in Lemma `lem:bufferproperties`(1)). -/
theorem patching_literal_disjoint_subsegment_counterexample :
    ∃ (G : GridSpec) (sh : Shift G) (T : Segment G 2) (T' : Segment G 1)
      (e₀ : PauliError G.L 2),
      G.q = 2 ∧ G.L = 16 ∧
      let C := toricCode2DTTI G.L (by have := G.six_le_L; omega)
      let e := restrictError (siteQubits 2 (segInterior sh T)) e₀
      errorWeight e = 1 ∧
      ∀ e' : PauliError G.L 2,
        errorSupport e' ⊆ siteQubits 2 (segBuffer sh T) →
        C.syndrome e' = C.syndrome e →
        ¬ Disjoint (errorSupport e') (siteQubits 2 (segSites sh T')) := by
  let G : GridSpec := ⟨4, 2, 2, by decide, by decide, by decide⟩
  let sh : Shift G := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let T : Segment G 2 := ⟨.horiz, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let T' : Segment G 1 := ⟨.horiz, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let e₀ : PauliError G.L 2 := singleXError (1, 0) 0
  have hL16 : G.L = 16 := rfl
  have hL2 : 2 ≤ G.L := by decide
  have he_eq : restrictError (siteQubits 2 (segInterior sh T)) e₀ = e₀ := by
    refine restrictError_eq_self ?_
    rw [errorSupport_singleXError, Finset.singleton_subset_iff, mem_siteQubits, mem_segInterior]
    exact ⟨1, by decide, by decide,
      by simp [T, sh, Shift.xOriginNat_eq, Shift.yOriginNat_eq]⟩
  refine ⟨G, sh, T, T', e₀, rfl, rfl, ?_, ?_⟩
  · rw [he_eq]; exact errorWeight_singleXError (1, 0) 0
  · intro e' hbuf hsyn hdisj
    rw [he_eq] at hsyn
    let xs : Finset (ZMod G.L) := {0, 1, 2, 3, 4}
    let ys : Finset (ZMod G.L) := {0, 1, 2}
    have hsum_eq :
        (∑ fx ∈ xs, ∑ fy ∈ ys, (toricCode2DTTI G.L hL2).syndrome e' ((fx, fy), 0)) =
        (∑ fx ∈ xs, ∑ fy ∈ ys, (toricCode2DTTI G.L hL2).syndrome e₀ ((fx, fy), 0)) := by
      refine Finset.sum_congr rfl fun fx _ ↦ Finset.sum_congr rfl fun fy _ ↦ congrFun hsyn _
    have hrhs : (∑ fx ∈ xs, ∑ fy ∈ ys, (toricCode2DTTI G.L hL2).syndrome e₀ ((fx, fy), 0)) = 1 := by
      simp_rw [toricCode2DTTI_syndrome_zero]
      have hterm : ∀ fx ∈ xs, ∀ fy ∈ ys,
          (e₀ ((fx, fy), 0)).1 + (e₀ ((fx, fy + 1), 0)).1 +
            (e₀ ((fx, fy), 1)).1 + (e₀ ((fx + 1, fy), 1)).1 =
          if fx = 1 ∧ fy = 0 then (1 : ZMod 2) else 0 := by
        intro fx _ fy hfy
        have hfy1 : fy + 1 ≠ (0 : ZMod G.L) := by
          simp only [ys, Finset.mem_insert, Finset.mem_singleton] at hfy
          rcases hfy with rfl | rfl | rfl <;> decide
        have hne1 : ((fx, fy + 1), (0 : Fin 2)) ≠ ((1, 0), 0) := fun h ↦
          hfy1 (Prod.mk.inj (Prod.mk.inj h).1).2
        by_cases h1 : fx = 1 ∧ fy = 0
        · rcases h1 with ⟨rfl, rfl⟩
          have h10 : (((1, 1), (0 : Fin 2)) : Qubit G.L 2) ≠ ((1, 0), 0) := by
            simpa using hne1
          simp [e₀, h10]
        · have hne0 : ((fx, fy), (0 : Fin 2)) ≠ ((1, 0), 0) := fun h ↦
            h1 (Prod.mk.inj (Prod.mk.inj h).1)
          simp [e₀, h1, hne0, hne1]
      rw [Finset.sum_congr rfl fun fx hfx ↦ Finset.sum_congr rfl fun fy hfy ↦ hterm fx hfx fy hfy]
      rw [Finset.sum_eq_single (1 : ZMod G.L)]
      · rw [Finset.sum_eq_single (0 : ZMod G.L)]
        · simp
        · intro fy _ hne; simp [hne]
        · intro hnot; exact absurd (by simp [ys]) hnot
      · intro fx _ hne; exact Finset.sum_eq_zero fun fy _ ↦ by simp [hne]
      · intro hnot; exact absurd (by simp [xs]) hnot
    have hvanish : ∀ (vx vy : ZMod G.L) (b : Fin 2),
        (vx, vy) ∉ ({(1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2)} : Finset (Site G.L)) →
        vy ∈ ({0, 1, 2, 3} : Finset (ZMod G.L)) →
        (e' ((vx, vy), b)).1 = 0 := by
      intro vx vy b hnot hvy
      by_contra hne
      have hmem : ((vx, vy), b) ∈ errorSupport e' := by
        rw [mem_errorSupport]; intro h0; rw [h0] at hne; exact hne rfl
      have hvBuf := (mem_siteQubits (q := 2)).mp (hbuf hmem)
      obtain ⟨t, d, ht1, ht2, hd1, hd2, hpt⟩ := (mem_segBuffer sh T).mp hvBuf
      have hs4 : G.sideLen 2 = 4 := rfl
      have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      have hd_cases : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
      have hcoord : (vx, vy) = ((t : ZMod G.L), (d : ZMod G.L)) := by
        have h := hpt.symm
        simp only [T, sh, segOffsetPoint_horiz, Shift.xOriginNat_eq, Shift.yOriginNat_eq, zero_mul,
          zero_add, Nat.cast_zero] at h
        exact h
      rcases Prod.mk.inj hcoord with ⟨rfl, rfl⟩
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl
      · revert hvy; decide
      · revert hvy; decide
      · apply Finset.disjoint_left.mp hdisj hmem
        rw [mem_siteQubits, mem_segSites]
        refine ⟨t, by have : G.sideLen 1 = 8 := rfl; omega, ?_⟩
        simp [T', sh, Shift.xOriginNat_eq, Shift.yOriginNat_eq]
      · apply hnot
        rcases ht_cases with rfl | rfl | rfl <;> decide
      · apply hnot
        rcases ht_cases with rfl | rfl | rfl <;> decide
    have hlhs : (∑ fx ∈ xs, ∑ fy ∈ ys, (toricCode2DTTI G.L hL2).syndrome e' ((fx, fy), 0)) = 0 := by
      simp_rw [toricCode2DTTI_syndrome_zero]
      have hx0 : ∀ fx ∈ xs, (e' ((fx, 0), 0)).1 = 0 := fun fx _ ↦
        hvanish fx 0 0 (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;>
            revert h <;> decide) (by decide)
      have hx3 : ∀ fx ∈ xs, (e' ((fx, 3), 0)).1 = 0 := fun fx _ ↦
        hvanish fx 3 0 (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;>
            revert h <;> decide) (by decide)
      have hy0 : ∀ fy ∈ ys, (e' ((0, fy), 1)).1 = 0 := fun fy hfy ↦
        hvanish 0 fy 1 (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
            revert h <;> decide)
          (by
            simp only [ys, Finset.mem_insert, Finset.mem_singleton] at hfy ⊢
            rcases hfy with rfl | rfl | rfl <;> simp)
      have hy5 : ∀ fy ∈ ys, (e' ((5, fy), 1)).1 = 0 := fun fy hfy ↦
        hvanish 5 fy 1 (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
            revert h <;> decide)
          (by
            simp only [ys, Finset.mem_insert, Finset.mem_singleton] at hfy ⊢
            rcases hfy with rfl | rfl | rfl <;> simp)
      have htelY : ∀ fx ∈ xs,
          (∑ fy ∈ ys, ((e' ((fx, fy), 0)).1 + (e' ((fx, fy + 1), 0)).1)) = 0 := by
        intro fx hfx
        have hys_exp : ys = {0, 1, 2} := rfl
        rw [hys_exp]
        have h01 : (0 : ZMod G.L) ∉ ({1, 2} : Finset (ZMod G.L)) := by decide
        have h12 : (1 : ZMod G.L) ∉ ({2} : Finset (ZMod G.L)) := by decide
        rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
        rw [hx0 fx hfx]
        have h21 : (2 : ZMod G.L) + 1 = 3 := by decide
        have h01' : (0 : ZMod G.L) + 1 = 1 := by decide
        have h11' : (1 : ZMod G.L) + 1 = 2 := by decide
        rw [h01', h11', h21, hx3 fx hfx]
        have hc1 := CharTwo.add_self_eq_zero (e' ((fx, 1), 0)).1
        have hc2 := CharTwo.add_self_eq_zero (e' ((fx, 2), 0)).1
        calc (0 + (e' ((fx, 1), 0)).1) + (((e' ((fx, 1), 0)).1 + (e' ((fx, 2), 0)).1) +
              ((e' ((fx, 2), 0)).1 + 0))
            = ((e' ((fx, 1), 0)).1 + (e' ((fx, 1), 0)).1) +
              ((e' ((fx, 2), 0)).1 + (e' ((fx, 2), 0)).1) := by ring
          _ = 0 := by rw [hc1, hc2, add_zero]
      have htelX : ∀ fy ∈ ys,
          (∑ fx ∈ xs, ((e' ((fx, fy), 1)).1 + (e' ((fx + 1, fy), 1)).1)) = 0 := by
        intro fy hfy
        have hxs_exp : xs = {0, 1, 2, 3, 4} := rfl
        rw [hxs_exp]
        have h0 : (0 : ZMod G.L) ∉ ({1, 2, 3, 4} : Finset (ZMod G.L)) := by decide
        have h1 : (1 : ZMod G.L) ∉ ({2, 3, 4} : Finset (ZMod G.L)) := by decide
        have h2 : (2 : ZMod G.L) ∉ ({3, 4} : Finset (ZMod G.L)) := by decide
        have h3 : (3 : ZMod G.L) ∉ ({4} : Finset (ZMod G.L)) := by decide
        rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
          Finset.sum_insert h3, Finset.sum_singleton]
        rw [hy0 fy hfy]
        have ha0 : (0 : ZMod G.L) + 1 = 1 := by decide
        have ha1 : (1 : ZMod G.L) + 1 = 2 := by decide
        have ha2 : (2 : ZMod G.L) + 1 = 3 := by decide
        have ha3 : (3 : ZMod G.L) + 1 = 4 := by decide
        have ha4 : (4 : ZMod G.L) + 1 = 5 := by decide
        rw [ha0, ha1, ha2, ha3, ha4, hy5 fy hfy]
        have hc1 := CharTwo.add_self_eq_zero (e' ((1, fy), 1)).1
        have hc2 := CharTwo.add_self_eq_zero (e' ((2, fy), 1)).1
        have hc3 := CharTwo.add_self_eq_zero (e' ((3, fy), 1)).1
        have hc4 := CharTwo.add_self_eq_zero (e' ((4, fy), 1)).1
        calc (0 + (e' ((1, fy), 1)).1) + (((e' ((1, fy), 1)).1 + (e' ((2, fy), 1)).1) +
              (((e' ((2, fy), 1)).1 + (e' ((3, fy), 1)).1) +
                (((e' ((3, fy), 1)).1 + (e' ((4, fy), 1)).1) + ((e' ((4, fy), 1)).1 + 0))))
            = ((e' ((1, fy), 1)).1 + (e' ((1, fy), 1)).1) +
              ((e' ((2, fy), 1)).1 + (e' ((2, fy), 1)).1) +
              ((e' ((3, fy), 1)).1 + (e' ((3, fy), 1)).1) +
              ((e' ((4, fy), 1)).1 + (e' ((4, fy), 1)).1) := by ring
          _ = 0 := by rw [hc1, hc2, hc3, hc4]; simp
      have hrearr :
          (∑ fx ∈ xs, ∑ fy ∈ ys,
            ((e' ((fx, fy), 0)).1 + (e' ((fx, fy + 1), 0)).1 +
              (e' ((fx, fy), 1)).1 + (e' ((fx + 1, fy), 1)).1)) =
          (∑ fx ∈ xs, ∑ fy ∈ ys, ((e' ((fx, fy), 0)).1 + (e' ((fx, fy + 1), 0)).1)) +
          (∑ fy ∈ ys, ∑ fx ∈ xs, ((e' ((fx, fy), 1)).1 + (e' ((fx + 1, fy), 1)).1)) := by
        have h1 : ∀ fx fy,
            (e' ((fx, fy), 0)).1 + (e' ((fx, fy + 1), 0)).1 +
              (e' ((fx, fy), 1)).1 + (e' ((fx + 1, fy), 1)).1 =
            ((e' ((fx, fy), 0)).1 + (e' ((fx, fy + 1), 0)).1) +
            ((e' ((fx, fy), 1)).1 + (e' ((fx + 1, fy), 1)).1) := fun _ _ ↦ by ring
        calc (∑ fx ∈ xs, ∑ fy ∈ ys,
                ((e' ((fx, fy), 0)).1 + (e' ((fx, fy + 1), 0)).1 +
                  (e' ((fx, fy), 1)).1 + (e' ((fx + 1, fy), 1)).1))
            = ∑ fx ∈ xs, ((∑ fy ∈ ys, ((e' ((fx, fy), 0)).1 + (e' ((fx, fy + 1), 0)).1)) +
                (∑ fy ∈ ys, ((e' ((fx, fy), 1)).1 + (e' ((fx + 1, fy), 1)).1))) :=
              Finset.sum_congr rfl fun fx _ ↦ by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun fy _ ↦ h1 fx fy
          _ = (∑ fx ∈ xs, ∑ fy ∈ ys, ((e' ((fx, fy), 0)).1 + (e' ((fx, fy + 1), 0)).1)) +
              (∑ fx ∈ xs, ∑ fy ∈ ys, ((e' ((fx, fy), 1)).1 + (e' ((fx + 1, fy), 1)).1)) :=
              Finset.sum_add_distrib
          _ = _ := congrArg (HAdd.hAdd _) Finset.sum_comm
      rw [hrearr, Finset.sum_eq_zero htelY, Finset.sum_eq_zero htelX, add_zero]
    rw [hlhs, hrhs] at hsum_eq
    revert hsum_eq
    decide

end Papers.arxiv_2606_18145
