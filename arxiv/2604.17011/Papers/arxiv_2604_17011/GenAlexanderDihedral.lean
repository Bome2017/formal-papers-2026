module

/- Source paper attribution (adapted work):
Title: The Cayley graph of a quandle
Authors: David Dolžan, Bogdana Oliynyk
Source: arXiv:2604.17011 (v1), https://arxiv.org/abs/2604.17011
Copyright: Copyright (c) 2026 David Dolžan, Bogdana Oliynyk
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2604_17011.Defs
public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Tactic.Ring

/-!
# Generalized Alexander Quandles on Dihedral Groups: Non-Symmetry and Arbitrary Diameter

Formalization of Section 4, Example 4.4, Figures 3–4, and lines 607–610 of `arXiv:2604.17011v1`:
- Dihedral generalized Alexander quandle `A_φ(D_m)` (`φ(g) = r g r⁻¹`), four right-action cases,
  adjacency and out-neighborhood characterizations, and `outDegree = inDegree = 2` for `3 ≤ m`.
- Looped directed cycle `loopedCycleDigraph k`: strong connectivity, distance `(v - u).val`,
  extended diameter `((k - 1 : ℕ) : ℕ∞)`, and diameter `k - 1`.
- Even `m > 0` (Figure 3): SCC/WCC coincidence, `SCC ≃ WCC ≃ Bool × Fin 2` (`4` components),
  four cycle carriers, isomorphisms to `loopedCycleDigraph (m / 2)`, and diameter `m / 2 - 1`.
- Odd `m` (Figure 4): SCC/WCC coincidence, `SCC ≃ WCC ≃ Bool` (`2` components), two cycle
  carriers, isomorphisms to `loopedCycleDigraph m`, and diameter `m - 1`.
- Symmetry criterion (`m = 1 ∨ m = 2 ∨ m = 4`), `m = 3` witness, and arbitrary diameter `d : ℕ`.

## Main declarations

- `Papers.arxiv_2604_17011.dihedralConjAut`, `DihedralGenAlex`,
  `dihedralGenAlex_r_rightAct_r`, `dihedralGenAlex_r_rightAct_r_mul_sr`,
  `dihedralGenAlex_r_mul_sr_rightAct_r`, `dihedralGenAlex_r_mul_sr_rightAct_r_mul_sr`,
  `cayleyDigraph_dihedralGenAlex_adj_r_iff`, `cayleyDigraph_dihedralGenAlex_adj_r_mul_sr_iff`,
  `outDegree_cayleyDigraph_dihedralGenAlex`, `inDegree_cayleyDigraph_dihedralGenAlex`: right
  action, adjacency, and exact degree `2` (`3 ≤ m`) on `A_φ(D_m)`.
- `loopedCycleDigraph`, `isStronglyConnected_loopedCycleDigraph`, `loopedCycleDigraph_dist`,
  `loopedCycleDigraph_ediam`, `loopedCycleDigraph_diam`: looped directed cycle metric invariants.
- `dihedralEvenLabel`, `dihedralEvenCycleVertex`, `sccEquivEven_cayleyDigraph_dihedralGenAlex`,
  `wccEquivEven_cayleyDigraph_dihedralGenAlex`, `card_scc_cayleyDigraph_dihedralGenAlex_even`,
  `card_wcc_cayleyDigraph_dihedralGenAlex_even`, `carrier_toSCC_even_rotations`,
  `carrier_toSCC_odd_rotations`, `carrier_toSCC_even_reflections`,
  `carrier_toSCC_odd_reflections`, `isoLoopedCycle_induce_scc_even`,
  `isoLoopedCycle_induce_wcc_even`, `diam_induce_scc_cayleyDigraph_dihedralGenAlex_even`,
  `diam_induce_wcc_cayleyDigraph_dihedralGenAlex_even`: even-`m` decomposition into four
  length-`m/2` looped directed cycles.
- `dihedralIsReflection`, `dihedralOddCycleVertex`, `sccEquivOdd_cayleyDigraph_dihedralGenAlex`,
  `wccEquivOdd_cayleyDigraph_dihedralGenAlex`, `card_scc_cayleyDigraph_dihedralGenAlex_odd`,
  `card_wcc_cayleyDigraph_dihedralGenAlex_odd`, `carrier_toSCC_odd_rotations_cycle`,
  `carrier_toSCC_odd_reflections_cycle`, `isoLoopedCycle_induce_scc_odd`,
  `isoLoopedCycle_induce_wcc_odd`, `diam_induce_scc_cayleyDigraph_dihedralGenAlex_odd`,
  `diam_induce_wcc_cayleyDigraph_dihedralGenAlex_odd`: odd-`m` decomposition into two length-`m`
  looped directed cycles.
- `isSymmetric_cayleyDigraph_dihedralGenAlex_iff`, `not_isSymmetric_cayleyDigraph_dihedralGenAlex`,
  `not_isSymmetric_cayleyDigraph_dihedralGenAlex_three`,
  `exists_finite_quandle_not_isSymmetric_cayleyDigraph`,
  `exists_finite_quandle_component_diam_eq`, `exists_finite_quandle_component_diam_ge`:
  non-symmetry and arbitrarily large component diameter.

## Source correspondence

Anchored to `main.tex` (`arXiv:2604.17011v1`, Section 4):
- Lines 607–610 (non-symmetry and arbitrary diameter):
  `isSymmetric_cayleyDigraph_dihedralGenAlex_iff`,
  `exists_finite_quandle_not_isSymmetric_cayleyDigraph`,
  `exists_finite_quandle_component_diam_eq`, `exists_finite_quandle_component_diam_ge`.
- Example 4.4 (Cases 1–4 and degree `2`): `dihedralGenAlex_r_rightAct_r`,
  `dihedralGenAlex_r_rightAct_r_mul_sr`, `dihedralGenAlex_r_mul_sr_rightAct_r`,
  `dihedralGenAlex_r_mul_sr_rightAct_r_mul_sr`, `outDegree_cayleyDigraph_dihedralGenAlex`,
  `inDegree_cayleyDigraph_dihedralGenAlex`.
- Example 4.4 & Figure 3: `card_scc_cayleyDigraph_dihedralGenAlex_even`,
  `carrier_toSCC_even_rotations`, `carrier_toSCC_odd_rotations`, `carrier_toSCC_even_reflections`,
  `carrier_toSCC_odd_reflections`, `isoLoopedCycle_induce_scc_even`,
  `diam_induce_scc_cayleyDigraph_dihedralGenAlex_even`.
- Example 4.4 & Figure 4: `card_scc_cayleyDigraph_dihedralGenAlex_odd`,
  `carrier_toSCC_odd_rotations_cycle`, `carrier_toSCC_odd_reflections_cycle`,
  `isoLoopedCycle_induce_scc_odd`, `diam_induce_scc_cayleyDigraph_dihedralGenAlex_odd`.

## Formalization Notes

None.
-/

public section

open scoped Quandles Papers.arxiv_2604_17011

namespace Papers.arxiv_2604_17011

/-! ### Dihedral Conjugation Automorphism and Right-Action Formulas -/

section DihedralGenAlexOps
variable (m : ℕ)

/-- Conjugation automorphism `φ(g) = r g r⁻¹` on `DihedralGroup m` by `DihedralGroup.r 1`. -/
@[expose] def dihedralConjAut : MulAut (DihedralGroup m) := MulAut.conj (DihedralGroup.r 1)

/-- Definitional unfolding of `dihedralConjAut`. -/
theorem dihedralConjAut_def : dihedralConjAut m = MulAut.conj (DihedralGroup.r 1) := rfl

/-- Evaluation of `dihedralConjAut m` on `g : DihedralGroup m`. -/
@[simp, grind =] theorem dihedralConjAut_apply (g : DihedralGroup m) :
    dihedralConjAut m g = DihedralGroup.r 1 * g * (DihedralGroup.r 1)⁻¹ := rfl

/-- Generalized Alexander quandle `A_φ(D_m)` with `φ = dihedralConjAut m`. -/
abbrev DihedralGenAlex := Quandle.GenAlexander (DihedralGroup m) (dihedralConjAut m)

/-- `dihedralConjAut m` fixes every rotation `DihedralGroup.r i`. -/
theorem dihedralConjAut_r (i : ZMod m) : dihedralConjAut m (.r i) = .r i := by
  simp only [dihedralConjAut_apply, DihedralGroup.inv_r, DihedralGroup.r_mul_r]; congr 1; ring

/-- `dihedralConjAut m` sends `DihedralGroup.sr i` to `DihedralGroup.sr (i - 2)`. -/
theorem dihedralConjAut_sr (i : ZMod m) : dihedralConjAut m (.sr i) = .sr (i - 2) := by
  simp only [dihedralConjAut_apply, DihedralGroup.inv_r, DihedralGroup.r_mul_sr,
    DihedralGroup.sr_mul_r]; congr 1; ring

/-- Right action of rotations on rotations in `A_φ(D_m)`: `r^i ▷ r^j = r^i`. -/
theorem dihedralGenAlex_r_rightAct_r (i j : ZMod m) :
    (Quandle.GenAlexander.ofVal (DihedralGroup.r i) : DihedralGenAlex m) ▷
      .ofVal (DihedralGroup.r j) = .ofVal (DihedralGroup.r i) := Quandle.GenAlexander.ext <| by
  simp only [genAlexander_rightAct, Quandle.GenAlexander.val_ofVal, DihedralGroup.inv_r,
    DihedralGroup.r_mul_r, dihedralConjAut_r]; congr 1; ring

/-- Right action of reflections (`sr` form) on rotations in `A_φ(D_m)`: `r^i ▷ sr j = r^{i+2}`. -/
theorem dihedralGenAlex_r_rightAct_sr (i j : ZMod m) :
    (Quandle.GenAlexander.ofVal (DihedralGroup.r i) : DihedralGenAlex m) ▷
      .ofVal (DihedralGroup.sr j) = .ofVal (DihedralGroup.r (i + 2)) :=
  Quandle.GenAlexander.ext <| by
    simp only [genAlexander_rightAct, Quandle.GenAlexander.val_ofVal, DihedralGroup.inv_sr,
      DihedralGroup.r_mul_sr, dihedralConjAut_sr, DihedralGroup.sr_mul_sr]; congr 1; ring

/-- Right action of reflections (`r^j s` form) on rotations: `r^i ▷ (r^j s) = r^{i+2}`. -/
theorem dihedralGenAlex_r_rightAct_r_mul_sr (i j : ZMod m) :
    (Quandle.GenAlexander.ofVal (DihedralGroup.r i) : DihedralGenAlex m) ▷
      .ofVal (DihedralGroup.r j * DihedralGroup.sr 0) = .ofVal (DihedralGroup.r (i + 2)) := by
  simpa only [DihedralGroup.r_mul_sr] using dihedralGenAlex_r_rightAct_sr m i (0 - j)

/-- Right action of rotations on reflections (`sr` form): `sr i ▷ r^j = sr (i - 2)`. -/
theorem dihedralGenAlex_sr_rightAct_r (i j : ZMod m) :
    (Quandle.GenAlexander.ofVal (DihedralGroup.sr i) : DihedralGenAlex m) ▷
      .ofVal (DihedralGroup.r j) = .ofVal (DihedralGroup.sr (i - 2)) :=
  Quandle.GenAlexander.ext <| by
    simp only [genAlexander_rightAct, Quandle.GenAlexander.val_ofVal, DihedralGroup.inv_r,
      DihedralGroup.sr_mul_r, dihedralConjAut_sr]; congr 1; ring

/-- Right action of rotations on reflections (`r^i s` form): `(r^i s) ▷ r^j = r^{i+2} s`. -/
theorem dihedralGenAlex_r_mul_sr_rightAct_r (i j : ZMod m) :
    (Quandle.GenAlexander.ofVal (DihedralGroup.r i * DihedralGroup.sr 0) : DihedralGenAlex m) ▷
      .ofVal (DihedralGroup.r j) = .ofVal (DihedralGroup.r (i + 2) * DihedralGroup.sr 0) := by
  rw [DihedralGroup.r_mul_sr, DihedralGroup.r_mul_sr, dihedralGenAlex_sr_rightAct_r]; congr 2; ring

/-- Right action of reflections on reflections (`sr` form): `sr i ▷ sr j = sr i`. -/
theorem dihedralGenAlex_sr_rightAct_sr (i j : ZMod m) :
    (Quandle.GenAlexander.ofVal (DihedralGroup.sr i) : DihedralGenAlex m) ▷
      .ofVal (DihedralGroup.sr j) = .ofVal (DihedralGroup.sr i) := Quandle.GenAlexander.ext <| by
  simp only [genAlexander_rightAct, Quandle.GenAlexander.val_ofVal, DihedralGroup.inv_sr,
    DihedralGroup.sr_mul_sr, dihedralConjAut_r, DihedralGroup.r_mul_sr]; congr 1; ring

/-- Right action of reflections on reflections (`r^i s` form): `(r^i s) ▷ (r^j s) = r^i s`. -/
theorem dihedralGenAlex_r_mul_sr_rightAct_r_mul_sr (i j : ZMod m) :
    (Quandle.GenAlexander.ofVal (DihedralGroup.r i * DihedralGroup.sr 0) : DihedralGenAlex m) ▷
      .ofVal (DihedralGroup.r j * DihedralGroup.sr 0) =
      .ofVal (DihedralGroup.r i * DihedralGroup.sr 0) := by
  simpa only [DihedralGroup.r_mul_sr] using dihedralGenAlex_sr_rightAct_sr m (0 - i) (0 - j)
end DihedralGenAlexOps

local notation "ΓD " m:max => cayleyDigraph (DihedralGenAlex m)

/-! ### Adjacency, Out-Neighborhoods, and Exact Degrees -/

section AdjacencyAndDegrees

/-- Outgoing arcs from `.ofVal (r i)` go precisely to `.ofVal (r i)` and `.ofVal (r (i + 2))`. -/
theorem cayleyDigraph_dihedralGenAlex_adj_r_iff (m : ℕ) (i : ZMod m) (v : DihedralGenAlex m) :
    (ΓD m).Adj (.ofVal (DihedralGroup.r i)) v ↔
      v = .ofVal (DihedralGroup.r i) ∨ v = .ofVal (DihedralGroup.r (i + 2)) := by
  rw [cayleyDigraph_adj]
  exact ⟨fun ⟨⟨b⟩, hb⟩ ↦ by cases b with
      | r j => exact .inl (hb ▸ dihedralGenAlex_r_rightAct_r m i j)
      | sr j => exact .inr (hb ▸ dihedralGenAlex_r_rightAct_sr m i j),
    fun h ↦ h.elim (fun h ↦ ⟨.ofVal (.r 0), h ▸ dihedralGenAlex_r_rightAct_r m i 0⟩)
      (fun h ↦ ⟨.ofVal (.sr 0), h ▸ dihedralGenAlex_r_rightAct_sr m i 0⟩)⟩

/-- Outgoing arcs from `.ofVal (sr i)` go precisely to `.ofVal (sr i)` and `.ofVal (sr (i - 2))`.
-/
theorem cayleyDigraph_dihedralGenAlex_adj_sr_iff (m : ℕ) (i : ZMod m) (v : DihedralGenAlex m) :
    (ΓD m).Adj (.ofVal (DihedralGroup.sr i)) v ↔
      v = .ofVal (DihedralGroup.sr i) ∨ v = .ofVal (DihedralGroup.sr (i - 2)) := by
  rw [cayleyDigraph_adj]
  exact ⟨fun ⟨⟨b⟩, hb⟩ ↦ by cases b with
      | r j => exact .inr (hb ▸ dihedralGenAlex_sr_rightAct_r m i j)
      | sr j => exact .inl (hb ▸ dihedralGenAlex_sr_rightAct_sr m i j),
    fun h ↦ h.elim (fun h ↦ ⟨.ofVal (.sr 0), h ▸ dihedralGenAlex_sr_rightAct_sr m i 0⟩)
      (fun h ↦ ⟨.ofVal (.r 0), h ▸ dihedralGenAlex_sr_rightAct_r m i 0⟩)⟩

/-- Outgoing arcs from `.ofVal (r i * sr 0)` go to `.ofVal (r i * sr 0)` and
`.ofVal (r (i + 2) * sr 0)`. -/
theorem cayleyDigraph_dihedralGenAlex_adj_r_mul_sr_iff (m : ℕ) (i : ZMod m)
    (v : DihedralGenAlex m) :
    (ΓD m).Adj (.ofVal (DihedralGroup.r i * DihedralGroup.sr 0)) v ↔
      v = .ofVal (DihedralGroup.r i * DihedralGroup.sr 0) ∨
        v = .ofVal (DihedralGroup.r (i + 2) * DihedralGroup.sr 0) := by
  rw [DihedralGroup.r_mul_sr, DihedralGroup.r_mul_sr, cayleyDigraph_dihedralGenAlex_adj_sr_iff,
    show (0 : ZMod m) - i - 2 = 0 - (i + 2) by ring]

/-- Exact out-neighborhood of `.ofVal (r i)`. -/
theorem outNeighborSet_cayleyDigraph_dihedralGenAlex_r (m : ℕ) (i : ZMod m) :
    (ΓD m).outNeighborSet (.ofVal (DihedralGroup.r i)) =
      {.ofVal (DihedralGroup.r i), .ofVal (DihedralGroup.r (i + 2))} :=
  Set.ext fun _ ↦ by simp only [Digraph.mem_outNeighborSet_iff,
    cayleyDigraph_dihedralGenAlex_adj_r_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Exact out-neighborhood of `.ofVal (r i * sr 0)`. -/
theorem outNeighborSet_cayleyDigraph_dihedralGenAlex_r_mul_sr (m : ℕ) (i : ZMod m) :
    (ΓD m).outNeighborSet (.ofVal (DihedralGroup.r i * DihedralGroup.sr 0)) =
      {.ofVal (DihedralGroup.r i * DihedralGroup.sr 0),
        .ofVal (DihedralGroup.r (i + 2) * DihedralGroup.sr 0)} :=
  Set.ext fun _ ↦ by simp only [Digraph.mem_outNeighborSet_iff,
    cayleyDigraph_dihedralGenAlex_adj_r_mul_sr_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma zmod_ne_add_two {m : ℕ} (hm : 3 ≤ m) (i : ZMod m) : i ≠ i + 2 := fun h ↦ by
  have h2 : (2 : ZMod m) = 0 := (add_left_cancel (by rw [add_zero]; exact h)).symm
  have : m ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 m).mp (by simpa))
  omega

/-- For `3 ≤ m`, every vertex in `Γ_{A_φ(D_m)}` has exact out-degree `2`. -/
theorem outDegree_cayleyDigraph_dihedralGenAlex {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : DihedralGenAlex m) : (ΓD m).outDegree v = 2 := by
  rw [Digraph.outDegree_eq_ncard]; rcases v with ⟨i | i⟩
  · rw [outNeighborSet_cayleyDigraph_dihedralGenAlex_r, Set.ncard_pair]
    exact fun h ↦ zmod_ne_add_two hm i (DihedralGroup.r.inj (Quandle.GenAlexander.ofVal.inj h))
  · have hset : (ΓD m).outNeighborSet (.ofVal (.sr i)) = {.ofVal (.sr i), .ofVal (.sr (i - 2))} :=
      Set.ext fun _ ↦ by simp only [Digraph.mem_outNeighborSet_iff,
        cayleyDigraph_dihedralGenAlex_adj_sr_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [hset, Set.ncard_pair]
    exact fun h ↦ zmod_ne_add_two hm (i - 2)
      ((sub_add_cancel i 2).trans (DihedralGroup.sr.inj (Quandle.GenAlexander.ofVal.inj h))).symm

/-- For `3 ≤ m`, every vertex in `Γ_{A_φ(D_m)}` has exact in-degree `2`. -/
theorem inDegree_cayleyDigraph_dihedralGenAlex {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : DihedralGenAlex m) : (ΓD m).inDegree v = 2 := by
  rw [Digraph.inDegree_eq_ncard]; rcases v with ⟨j | j⟩
  · have hset : (ΓD m).inNeighborSet (.ofVal (.r j)) = {.ofVal (.r j), .ofVal (.r (j - 2))} := by
      ext ⟨i | i⟩
      · simp only [Digraph.mem_inNeighborSet_iff, cayleyDigraph_dihedralGenAlex_adj_r_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff, Quandle.GenAlexander.ofVal.injEq,
          DihedralGroup.r.injEq, eq_sub_iff_add_eq, eq_comm (a := j)]
      · simp only [Digraph.mem_inNeighborSet_iff, cayleyDigraph_dihedralGenAlex_adj_sr_iff]; simp
    rw [hset, Set.ncard_pair]
    exact fun h ↦ zmod_ne_add_two hm (j - 2)
      ((sub_add_cancel j 2).trans (DihedralGroup.r.inj (Quandle.GenAlexander.ofVal.inj h))).symm
  · have hset : (ΓD m).inNeighborSet (.ofVal (.sr j)) = {.ofVal (.sr j), .ofVal (.sr (j + 2))} := by
      ext ⟨i | i⟩
      · simp only [Digraph.mem_inNeighborSet_iff, cayleyDigraph_dihedralGenAlex_adj_r_iff]; simp
      · simp only [Digraph.mem_inNeighborSet_iff, cayleyDigraph_dihedralGenAlex_adj_sr_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff, Quandle.GenAlexander.ofVal.injEq,
          DihedralGroup.sr.injEq, eq_sub_iff_add_eq, eq_comm (a := i)]
    rw [hset, Set.ncard_pair]
    exact fun h ↦ zmod_ne_add_two hm j (DihedralGroup.sr.inj (Quandle.GenAlexander.ofVal.inj h))
end AdjacencyAndDegrees

/-! ### Canonical Looped Directed Cycle `loopedCycleDigraph` -/

section LoopedCycle

/-- Canonical looped directed cycle on `ZMod k`, with arcs `u → u` and `u → u + 1`. -/
@[expose] def loopedCycleDigraph (k : ℕ) : Digraph (ZMod k) where Adj u v := v = u ∨ v = u + 1

/-- Definitional unfolding of `loopedCycleDigraph`. -/
theorem loopedCycleDigraph_def (k : ℕ) :
    loopedCycleDigraph k = ⟨fun u v ↦ v = u ∨ v = u + 1⟩ := rfl

/-- Adjacency characterization for `loopedCycleDigraph k`. -/
@[simp, grind =] theorem loopedCycleDigraph_adj (k : ℕ) (u v : ZMod k) :
    (loopedCycleDigraph k).Adj u v ↔ v = u ∨ v = u + 1 := .rfl

private lemma exists_loopedCycleWalk (k : ℕ) (u : ZMod k) (n : ℕ) :
    ∃ p : TauCeti.ArrowWalk (loopedCycleDigraph k).AdjHom u (u + n), p.length = n := by
  induction n with
  | zero => rw [Nat.cast_zero, add_zero]; exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
  | succ n ih => obtain ⟨p, hp⟩ := ih; exact ⟨p.cons ⟨Or.inr (by simp [add_assoc])⟩, by simp [hp]⟩
private lemma loopedCycleDigraph_val_sub_le_length {k : ℕ} [NeZero k] {u v : ZMod k}
    (p : TauCeti.ArrowWalk (loopedCycleDigraph k).AdjHom u v) : (v - u).val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    change (y - u).val ≤ TauCeti.ArrowWalk.length q + 1
    rcases e.down with rfl | rfl
    · exact ih.trans (Nat.le_succ _)
    · have hstep : ((x - u) + 1).val ≤ (x - u).val + 1 := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (x - u), ← Nat.cast_one, ← Nat.cast_add]
        rw [ZMod.val_natCast]; exact Nat.mod_le _ _
      rw [show x + 1 - u = (x - u) + 1 by ring]; exact hstep.trans (Nat.add_le_add_right ih 1)

variable (k : ℕ) [NeZero k]

/-- For `0 < k` (`[NeZero k]`), `loopedCycleDigraph k` is strongly connected. -/
theorem isStronglyConnected_loopedCycleDigraph : (loopedCycleDigraph k).IsStronglyConnected :=
  fun u v ↦ by
    have hv : u + ((v - u).val : ZMod k) = v := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
    obtain ⟨p, _⟩ := exists_loopedCycleWalk k u (v - u).val
    exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨hv ▸ p⟩

/-- Exact extended directed distance in `loopedCycleDigraph k`: `edist u v = ((v - u).val : ℕ∞)`.
-/
theorem loopedCycleDigraph_edist (u v : ZMod k) :
    (loopedCycleDigraph k).edist u v = ((v - u).val : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hv : u + ((v - u).val : ZMod k) = v := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
    obtain ⟨p, hp⟩ := exists_loopedCycleWalk k u (v - u).val
    rw [← hv]; simpa [hp] using Digraph.edist_le_length p
  · rw [Digraph.edist_def]
    exact le_iInf fun p ↦ Nat.cast_le.mpr (loopedCycleDigraph_val_sub_le_length p)

/-- Exact directed distance in `loopedCycleDigraph k`: `dist u v = (v - u).val`. -/
theorem loopedCycleDigraph_dist (u v : ZMod k) : (loopedCycleDigraph k).dist u v = (v - u).val := by
  rw [Digraph.dist_def, loopedCycleDigraph_edist, ENat.toNat_natCast]

/-- Exact extended diameter of `loopedCycleDigraph k`: `ediam = ((k - 1 : ℕ) : ℕ∞)`. -/
theorem loopedCycleDigraph_ediam : (loopedCycleDigraph k).ediam = ((k - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (Digraph.ediam_le_iff.mpr fun u v ↦ by
    rw [loopedCycleDigraph_edist]; exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt _))) ?_
  have hval : ((((k - 1 : ℕ) : ZMod k) - 0)).val = k - 1 := by
    rw [sub_zero, ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos k) Nat.one_pos)]
  simpa [loopedCycleDigraph_edist, hval] using
    (Digraph.edist_le_ediam (D := loopedCycleDigraph k) (u := (0 : ZMod k)) (v := (k - 1 : ℕ)))

/-- Exact finite diameter of `loopedCycleDigraph k`: `diam = k - 1`. -/
theorem loopedCycleDigraph_diam : (loopedCycleDigraph k).diam = k - 1 := by
  rw [Digraph.diam_def, loopedCycleDigraph_ediam, ENat.toNat_natCast]
end LoopedCycle

/-! ### Component Partition Helpers -/

section ComponentHelpers
variable {V L W : Type*} {D : Digraph V} {E : Digraph W} {label : V → L}

private lemma reach_of_fiberIso (φ : ∀ l, (D.induce {v | label v = l}).Iso E)
    (hE : E.IsStronglyConnected) {u v : V} (h : label u = label v) :
    Relation.ReflTransGen D.Adj u v := by
  let ψ := φ (label u)
  have hind : ∀ {a b : W}, Relation.ReflTransGen E.Adj a b →
      Relation.ReflTransGen D.Adj (ψ.symm a).1 (ψ.symm b).1 := fun hab ↦ by
    induction hab with
    | refl => exact .refl
    | @tail _ _ _ hxy ih => exact ih.tail (Digraph.induce_adj.mp (ψ.symm.map_rel_iff.mpr hxy))
  simpa [ψ] using hind (hE (ψ ⟨u, rfl⟩) (ψ ⟨v, h.symm⟩))
private lemma label_eq_of_rtg (hinv : ∀ {u v : V}, D.Adj u v → label u = label v)
    {u v : V} (h : Relation.ReflTransGen D.Adj u v) : label u = label v := by
  induction h with | refl => rfl | @tail _ _ _ hab ih => exact ih.trans (hinv hab)
private lemma toSCC_eq_iff_of_label (hinv : ∀ {u v : V}, D.Adj u v → label u = label v)
    (hreach : ∀ {u v : V}, label u = label v → Relation.ReflTransGen D.Adj u v) {u v : V} :
    D.toSCC u = D.toSCC v ↔ label u = label v :=
  Digraph.toSCC_eq_iff.trans ⟨fun h ↦ label_eq_of_rtg hinv h.1, fun h ↦ ⟨hreach h, hreach h.symm⟩⟩
private lemma toWCC_eq_iff_of_label (hinv : ∀ {u v : V}, D.Adj u v → label u = label v)
    (hreach : ∀ {u v : V}, label u = label v → Relation.ReflTransGen D.Adj u v) {u v : V} :
    D.toWCC u = D.toWCC v ↔ label u = label v := by
  refine ⟨fun hwcc ↦ ?_, fun h ↦ Digraph.toWCC_eq_of_reflTransGen (hreach h)⟩
  obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp hwcc; clear hwcc
  induction p with | nil => rfl | @cons _ _ _ h _ ih =>
    exact (h.2.elim (fun h ↦ hinv h) (fun h ↦ (hinv h).symm)).trans ih
private def wccEquivSCCOfSameRel (D : Digraph V)
    (hsame : ∀ {u v}, D.toWCC u = D.toWCC v ↔ D.toSCC u = D.toSCC v) : D.WCC ≃ D.SCC where
  toFun W := W.lift D.toSCC fun _ _ p _ ↦
    hsame.mp (SimpleGraph.ConnectedComponent.sound p.reachable)
  invFun C := Quotient.liftOn C D.toWCC fun _ _ h ↦
    Digraph.toWCC_eq_of_reflTransGen (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1)
  left_inv W := W.ind fun _ ↦ rfl
  right_inv C := by obtain ⟨u, rfl⟩ := D.toSCC_surjective C; rfl
private def induceIsoOfEq {S T : Set V} (h : S = T) (φ : (D.induce T).Iso E) :
    (D.induce S).Iso E :=
  (RelIso.mk ⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun y ↦ ⟨y.1, h.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (by intro _ _; rw [Digraph.induce_adj, Digraph.induce_adj]; rfl)).trans φ
private def wccIsoOfSCCIso (hsame : ∀ {u v}, D.toWCC u = D.toWCC v ↔ D.toSCC u = D.toSCC v)
    (φ : ∀ C : D.SCC, (D.induce C.carrier).Iso E) (W : D.WCC) : (D.induce W.carrier).Iso E :=
  induceIsoOfEq (by
    obtain ⟨u, rfl⟩ := D.toWCC_surjective W
    ext v; simp only [Digraph.WCC.mem_carrier, Digraph.SCC.mem_carrier]; exact hsame)
    (φ (wccEquivSCCOfSameRel D hsame W))
private def sccEquivOfLabel (D : Digraph V) (label : V → L) (rep : L → V)
    (hrep : ∀ l, label (rep l) = l) (hinv : ∀ {u v : V}, D.Adj u v → label u = label v)
    (hreach : ∀ {u v : V}, label u = label v → Relation.ReflTransGen D.Adj u v) : D.SCC ≃ L where
  toFun C := Quotient.liftOn C label fun _ _ h ↦
    label_eq_of_rtg hinv (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1)
  invFun l := D.toSCC (rep l)
  left_inv C := by obtain ⟨u, rfl⟩ := D.toSCC_surjective C
                   exact (toSCC_eq_iff_of_label hinv hreach).mpr (hrep (label u))
  right_inv := hrep
private def sccIsoOfFiberIso (label : V → L) (hinv : ∀ {u v : V}, D.Adj u v → label u = label v)
    (hreach : ∀ {u v : V}, label u = label v → Relation.ReflTransGen D.Adj u v)
    (φ : ∀ l, (D.induce {v | label v = l}).Iso E) (C : D.SCC) : (D.induce C.carrier).Iso E :=
  let lbl : D.SCC → L := fun X ↦ Quotient.liftOn X label fun _ _ h ↦
    label_eq_of_rtg hinv (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1)
  induceIsoOfEq (by
    obtain ⟨u, rfl⟩ := D.toSCC_surjective C
    ext v; simp only [Digraph.SCC.mem_carrier, Set.mem_ofPred_eq,
      toSCC_eq_iff_of_label hinv hreach]; rfl) (φ (lbl C))
private lemma carrier_toSCC_eq_range_of_fiberEquiv {α : Type*} {l : L} {u₀ : V} {f : α → V}
    (hu₀ : label u₀ = l) (heq : ∀ {u v}, D.toSCC u = D.toSCC v ↔ label u = label v)
    (e : α ≃ {v : V | label v = l}) (hf : ∀ t, (e t).1 = f t) :
    (D.toSCC u₀).carrier = Set.range f := by
  ext v; simp only [Digraph.SCC.mem_carrier, heq, hu₀, Set.mem_range]
  exact ⟨fun hv ↦ ⟨e.symm ⟨v, hv⟩, (hf _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))⟩,
    fun ⟨t, ht⟩ ↦ ht ▸ hf t ▸ (e t).2⟩
private def dihedralCycleFiberIso {m k : ℕ} {S : Set (DihedralGenAlex m)} (b : Bool)
    (idx : ZMod k → ZMod m) (hstep : ∀ t, idx (t + 1) = idx t + 2) (e : ZMod k ≃ S)
    (hf : ∀ t, (e t).1 = match b with
      | false => .ofVal (.r (idx t)) | true => .ofVal (.r (idx t) * .sr 0)) :
    ((ΓD m).induce S).Iso (loopedCycleDigraph k) :=
  (RelIso.mk e (fun {t₁ t₂} ↦ by
    rw [Digraph.induce_adj, loopedCycleDigraph_adj]
    have hinj : Function.Injective (fun t ↦ (e t).1) := fun _ _ h ↦ e.injective (Subtype.ext h)
    have hiff : ∀ x y z : ZMod k, ((e x).1 = (e y).1 ∨ (e x).1 = (e z).1) ↔ x = y ∨ x = z :=
      fun _ _ _ ↦ ⟨fun h ↦ h.elim (fun h ↦ .inl (hinj h)) (fun h ↦ .inr (hinj h)),
        fun h ↦ h.elim (fun h ↦ .inl (h ▸ rfl)) (fun h ↦ .inr (h ▸ rfl))⟩
    cases b <;> dsimp only at hf
    · rw [hf t₁, cayleyDigraph_dihedralGenAlex_adj_r_iff, ← hstep t₁, ← hf t₁, ← hf (t₁ + 1)]
      exact hiff t₂ t₁ (t₁ + 1)
    · rw [hf t₁, cayleyDigraph_dihedralGenAlex_adj_r_mul_sr_iff, ← hstep t₁, ← hf t₁, ← hf (t₁ + 1)]
      exact hiff t₂ t₁ (t₁ + 1))).symm
end ComponentHelpers

/-! ### Even `m` (`Even m`, `0 < m`): Four Directed Cycles of Length `m / 2` -/

section EvenCase

/-- Rotation-vs-reflection indicator in `A_φ(D_m)`: `false` on `r i`, `true` on `sr i`. -/
@[expose] def dihedralIsReflection {m : ℕ} (x : DihedralGenAlex m) : Bool :=
  match x.val with | .r _ => false | .sr _ => true

/-- Component label in `Bool × Fin 2` for even `m`, recording reflection status and parity. -/
@[expose] def dihedralEvenLabel {m : ℕ} (hm : Even m) (x : DihedralGenAlex m) : Bool × Fin 2 :=
  let π := ZMod.castHom (even_iff_two_dvd.mp hm) (ZMod 2)
  match x.val with | .r i => (false, π i) | .sr i => (true, π (-i))

/-- Vertex parametrization of the four length-`m / 2` cycles for even `m`: `(false, 0) ↦ r^{2t}`,
`(false, 1) ↦ r^{2t+1}`, `(true, 0) ↦ r^{2t} s`, `(true, 1) ↦ r^{2t+1} s`. -/
@[expose] def dihedralEvenCycleVertex (m : ℕ) (b : Bool) (p : Fin 2) (t : ZMod (m / 2)) :
    DihedralGenAlex m :=
  let idx : ZMod m := ((2 * t.val + p.val : ℕ) : ZMod m)
  match b with | false => .ofVal (.r idx) | true => .ofVal (.r idx * .sr 0)

private lemma dihedralEvenLabel_cycleVertex {m : ℕ} (hm : Even m) (b : Bool) (p : Fin 2)
    (t : ZMod (m / 2)) : dihedralEvenLabel hm (dihedralEvenCycleVertex m b p t) = (b, p) := by
  have hp : ((p.val : ℕ) : ZMod 2) = p := by fin_cases p <;> rfl
  have hcast : ZMod.castHom (even_iff_two_dvd.mp hm) (ZMod 2)
      ((2 * t.val + p.val : ℕ) : ZMod m) = p := by
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, (by decide : (2 : ZMod 2) = 0),
      zero_mul, zero_add, hp]
  cases b
  · exact Prod.ext rfl hcast
  · change (true, ZMod.castHom (even_iff_two_dvd.mp hm) (ZMod 2)
      (-(0 - ((2 * t.val + p.val : ℕ) : ZMod m)))) = (true, p)
    rw [zero_sub, neg_neg]; exact Prod.ext rfl hcast
private lemma dihedralEvenLabel_adj_eq {m : ℕ} (hm : Even m) {u v : DihedralGenAlex m}
    (h : (ΓD m).Adj u v) : dihedralEvenLabel hm u = dihedralEvenLabel hm v := by
  have h2z : ZMod.castHom (even_iff_two_dvd.mp hm) (ZMod 2) 2 = 0 := by rw [map_ofNat]; decide
  rcases u with ⟨i | i⟩
  · rw [cayleyDigraph_dihedralGenAlex_adj_r_iff] at h; rcases h with rfl | rfl; · rfl
    simp only [dihedralEvenLabel, map_add, h2z, add_zero]
  · rw [cayleyDigraph_dihedralGenAlex_adj_sr_iff] at h; rcases h with rfl | rfl; · rfl
    simp only [dihedralEvenLabel, sub_eq_add_neg, map_add, map_neg, h2z, neg_zero, add_zero]

section EvenTheorems
variable {m : ℕ} (hm : Even m) (hm_pos : 0 < m)
include hm hm_pos

private lemma neZero_div_two : NeZero (m / 2) := ⟨by obtain ⟨k, rfl⟩ := hm; omega⟩
private lemma dihedralEvenCycleVertex_step (t : ZMod (m / 2)) (p : Fin 2) :
    ((2 * (t + 1).val + p.val : ℕ) : ZMod m) = ((2 * t.val + p.val : ℕ) : ZMod m) + 2 := by
  have := neZero_div_two hm hm_pos
  have h2k : 2 * (m / 2) = m := Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)
  have hval : (t + 1).val = (t.val + 1) % (m / 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add]
    rw [ZMod.val_natCast]
  have hdiv := Nat.div_add_mod (t.val + 1) (m / 2)
  have hmul : m * ((t.val + 1) / (m / 2)) = 2 * ((m / 2) * ((t.val + 1) / (m / 2))) := by
    rw [← mul_assoc, h2k]
  have hnat : m * ((t.val + 1) / (m / 2)) + (2 * (t + 1).val + p.val) = 2 * t.val + p.val + 2 := by
    rw [hval]; omega
  simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast (R := ZMod m)) hnat
private def dihedralEvenFiberEquiv (bp : Bool × Fin 2) :
    ZMod (m / 2) ≃ {v : DihedralGenAlex m | dihedralEvenLabel hm v = bp} :=
  have := neZero_div_two hm hm_pos; have : NeZero m := ⟨hm_pos.ne'⟩
  have h2k : 2 * (m / 2) = m := Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)
  have hmod : ∀ {i : ZMod m} {p : Fin 2},
      ZMod.castHom (even_iff_two_dvd.mp hm) (ZMod 2) i = p → i.val % 2 = p.val := fun {i p} hp ↦ by
    rw [← ZMod.val_natCast (n := 2) i.val,
      ← map_natCast (ZMod.castHom (even_iff_two_dvd.mp hm) (ZMod 2)), ZMod.natCast_zmod_val, hp]
    rfl
  { toFun t := ⟨dihedralEvenCycleVertex m bp.1 bp.2 t, dihedralEvenLabel_cycleVertex hm bp.1 bp.2 t⟩
    invFun x := match x.1.val with
      | .r i => ((i.val / 2 : ℕ) : ZMod (m / 2)) | .sr j => (((-j).val / 2 : ℕ) : ZMod (m / 2))
    left_inv t := by
      rcases bp with ⟨b, p⟩
      have hlt : 2 * t.val + p.val < m := by have := ZMod.val_lt t; have := p.isLt; omega
      have hdiv : (2 * t.val + p.val) / 2 = t.val := by have := p.isLt; omega
      cases b <;> dsimp [dihedralEvenCycleVertex]
      · rw [ZMod.val_natCast_of_lt hlt, hdiv, ZMod.natCast_zmod_val]
      · rw [zero_sub, neg_neg, ZMod.val_natCast_of_lt hlt, hdiv, ZMod.natCast_zmod_val]
    right_inv x := by
      rcases bp with ⟨b, p⟩; rcases x with ⟨⟨i | j⟩, hx⟩ <;> cases b
      · have hlt : i.val / 2 < m / 2 := by have := ZMod.val_lt i; omega
        apply Subtype.ext; apply Quandle.GenAlexander.ext; dsimp [dihedralEvenCycleVertex]
        rw [ZMod.val_natCast_of_lt hlt, ← hmod (congrArg Prod.snd hx), Nat.div_add_mod,
          ZMod.natCast_zmod_val]
      · cases congrArg Prod.fst hx
      · cases congrArg Prod.fst hx
      · have hlt : (-j).val / 2 < m / 2 := by have := ZMod.val_lt (-j); omega
        apply Subtype.ext; apply Quandle.GenAlexander.ext; dsimp [dihedralEvenCycleVertex]
        rw [ZMod.val_natCast_of_lt hlt, ← hmod (congrArg Prod.snd hx), Nat.div_add_mod,
          ZMod.natCast_zmod_val, zero_sub, neg_neg] }
private def dihedralEvenFiberIso (bp : Bool × Fin 2) :
    ((ΓD m).induce {v | dihedralEvenLabel hm v = bp}).Iso (loopedCycleDigraph (m / 2)) :=
  dihedralCycleFiberIso bp.1 (fun t ↦ ((2 * t.val + bp.2.val : ℕ) : ZMod m))
    (fun t ↦ dihedralEvenCycleVertex_step hm hm_pos t bp.2)
    (dihedralEvenFiberEquiv hm hm_pos bp) (fun _ ↦ rfl)
private lemma dihedralEven_reach {u v : DihedralGenAlex m}
    (h : dihedralEvenLabel hm u = dihedralEvenLabel hm v) : Relation.ReflTransGen (ΓD m).Adj u v :=
  have := neZero_div_two hm hm_pos
  reach_of_fiberIso (dihedralEvenFiberIso hm hm_pos) (isStronglyConnected_loopedCycleDigraph _) h

/-- For even `m > 0`, SCC equivalence in `Γ_{A_φ(D_m)}` is equality of `dihedralEvenLabel`. -/
theorem toSCC_cayleyDigraph_dihedralGenAlex_even_eq_iff {u v : DihedralGenAlex m} :
    (ΓD m).toSCC u = (ΓD m).toSCC v ↔ dihedralEvenLabel hm u = dihedralEvenLabel hm v :=
  toSCC_eq_iff_of_label (dihedralEvenLabel_adj_eq hm) (dihedralEven_reach hm hm_pos)

/-- For even `m > 0`, WCC equivalence in `Γ_{A_φ(D_m)}` is equality of `dihedralEvenLabel`. -/
theorem toWCC_cayleyDigraph_dihedralGenAlex_even_eq_iff {u v : DihedralGenAlex m} :
    (ΓD m).toWCC u = (ΓD m).toWCC v ↔ dihedralEvenLabel hm u = dihedralEvenLabel hm v :=
  toWCC_eq_iff_of_label (dihedralEvenLabel_adj_eq hm) (dihedralEven_reach hm hm_pos)

/-- For even `m > 0`, weakly and strongly connected components of `Γ_{A_φ(D_m)}` coincide. -/
theorem toWCC_eq_iff_toSCC_eq_cayleyDigraph_dihedralGenAlex_even {u v : DihedralGenAlex m} :
    (ΓD m).toWCC u = (ΓD m).toWCC v ↔ (ΓD m).toSCC u = (ΓD m).toSCC v :=
  (toWCC_cayleyDigraph_dihedralGenAlex_even_eq_iff hm hm_pos).trans
    (toSCC_cayleyDigraph_dihedralGenAlex_even_eq_iff hm hm_pos).symm

/-- Explicit bijection `D.SCC ≃ Bool × Fin 2` for even `m > 0`. -/
def sccEquivEven_cayleyDigraph_dihedralGenAlex : (ΓD m).SCC ≃ Bool × Fin 2 :=
  sccEquivOfLabel _ (dihedralEvenLabel hm) (fun bp ↦ dihedralEvenCycleVertex m bp.1 bp.2 0)
    (fun bp ↦ dihedralEvenLabel_cycleVertex hm bp.1 bp.2 0) (dihedralEvenLabel_adj_eq hm)
    (dihedralEven_reach hm hm_pos)

/-- Forward evaluation of `sccEquivEven_cayleyDigraph_dihedralGenAlex` on `toSCC u`. -/
@[simp, grind =] theorem sccEquivEven_cayleyDigraph_dihedralGenAlex_toSCC (u : DihedralGenAlex m) :
    sccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos ((ΓD m).toSCC u) =
      dihedralEvenLabel hm u := by
  unfold sccEquivEven_cayleyDigraph_dihedralGenAlex sccEquivOfLabel
  rfl

/-- Inverse evaluation of `sccEquivEven_cayleyDigraph_dihedralGenAlex` on `bp`. -/
@[simp, grind =] theorem sccEquivEven_cayleyDigraph_dihedralGenAlex_symm (bp : Bool × Fin 2) :
    (sccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos).symm bp =
      (ΓD m).toSCC (dihedralEvenCycleVertex m bp.1 bp.2 0) := by
  unfold sccEquivEven_cayleyDigraph_dihedralGenAlex sccEquivOfLabel
  rfl

/-- Explicit bijection `D.WCC ≃ Bool × Fin 2` for even `m > 0`. -/
def wccEquivEven_cayleyDigraph_dihedralGenAlex : (ΓD m).WCC ≃ Bool × Fin 2 :=
  (wccEquivSCCOfSameRel _
      (toWCC_eq_iff_toSCC_eq_cayleyDigraph_dihedralGenAlex_even hm hm_pos)).trans
    (sccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos)

/-- Forward evaluation of `wccEquivEven_cayleyDigraph_dihedralGenAlex` on `toWCC u`. -/
@[simp, grind =] theorem wccEquivEven_cayleyDigraph_dihedralGenAlex_toWCC (u : DihedralGenAlex m) :
    wccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos ((ΓD m).toWCC u) =
      dihedralEvenLabel hm u := by
  unfold wccEquivEven_cayleyDigraph_dihedralGenAlex wccEquivSCCOfSameRel
    sccEquivEven_cayleyDigraph_dihedralGenAlex sccEquivOfLabel
  rfl

/-- Inverse evaluation of `wccEquivEven_cayleyDigraph_dihedralGenAlex` on `bp`. -/
@[simp, grind =] theorem wccEquivEven_cayleyDigraph_dihedralGenAlex_symm (bp : Bool × Fin 2) :
    (wccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos).symm bp =
      (ΓD m).toWCC (dihedralEvenCycleVertex m bp.1 bp.2 0) := by
  unfold wccEquivEven_cayleyDigraph_dihedralGenAlex wccEquivSCCOfSameRel
    sccEquivEven_cayleyDigraph_dihedralGenAlex sccEquivOfLabel
  rfl

/-- For even `m > 0`, `Γ_{A_φ(D_m)}` has `4` strongly connected components. -/
theorem card_scc_cayleyDigraph_dihedralGenAlex_even : Nat.card (ΓD m).SCC = 4 := by
  rw [Nat.card_congr (sccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos), Nat.card_prod]; simp

/-- For even `m > 0`, `Γ_{A_φ(D_m)}` has `4` weakly connected components. -/
theorem card_wcc_cayleyDigraph_dihedralGenAlex_even : Nat.card (ΓD m).WCC = 4 := by
  rw [Nat.card_congr (wccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos), Nat.card_prod]; simp

/-- Explicit cycle carrier formula for each of the four components when `m > 0` is even. -/
theorem carrier_toSCC_even_cycle (b : Bool) (p : Fin 2) :
    ((ΓD m).toSCC (dihedralEvenCycleVertex m b p 0)).carrier =
      Set.range (dihedralEvenCycleVertex m b p) :=
  carrier_toSCC_eq_range_of_fiberEquiv (dihedralEvenLabel_cycleVertex hm b p 0)
    (toSCC_cayleyDigraph_dihedralGenAlex_even_eq_iff hm hm_pos)
    (dihedralEvenFiberEquiv hm hm_pos (b, p)) (fun _ ↦ rfl)

/-- Even-rotation cycle for even `m > 0`: the SCC of `e = r^0` is `{r^{2t}}`. -/
theorem carrier_toSCC_even_rotations :
    ((ΓD m).toSCC (.ofVal (DihedralGroup.r 0))).carrier =
      Set.range (dihedralEvenCycleVertex m false 0) := by
  simpa [dihedralEvenCycleVertex] using carrier_toSCC_even_cycle hm hm_pos false 0

/-- Odd-rotation cycle for even `m > 0`: the SCC of `r = r^1` is `{r^{2t+1}}`. -/
theorem carrier_toSCC_odd_rotations :
    ((ΓD m).toSCC (.ofVal (DihedralGroup.r 1))).carrier =
      Set.range (dihedralEvenCycleVertex m false 1) := by
  simpa [dihedralEvenCycleVertex] using carrier_toSCC_even_cycle hm hm_pos false 1

/-- Even-reflection cycle for even `m > 0`: the SCC of `s = r^0 s` is `{r^{2t} s}`. -/
theorem carrier_toSCC_even_reflections :
    ((ΓD m).toSCC (.ofVal (DihedralGroup.r 0 * DihedralGroup.sr 0))).carrier =
      Set.range (dihedralEvenCycleVertex m true 0) := by
  simpa [dihedralEvenCycleVertex] using carrier_toSCC_even_cycle hm hm_pos true 0

/-- Odd-reflection cycle for even `m > 0`: the SCC of `r s = r^1 s` is `{r^{2t+1} s}`. -/
theorem carrier_toSCC_odd_reflections :
    ((ΓD m).toSCC (.ofVal (DihedralGroup.r 1 * DihedralGroup.sr 0))).carrier =
      Set.range (dihedralEvenCycleVertex m true 1) := by
  simpa [dihedralEvenCycleVertex] using carrier_toSCC_even_cycle hm hm_pos true 1

/-- For even `m > 0`, every SCC induces a digraph isomorphic to `loopedCycleDigraph (m / 2)`. -/
def isoLoopedCycle_induce_scc_even (C : (ΓD m).SCC) :
    ((ΓD m).induce C.carrier).Iso (loopedCycleDigraph (m / 2)) :=
  sccIsoOfFiberIso (dihedralEvenLabel hm) (dihedralEvenLabel_adj_eq hm)
    (dihedralEven_reach hm hm_pos) (dihedralEvenFiberIso hm hm_pos) C

/-- Forward evaluation of `isoLoopedCycle_induce_scc_even`. -/
@[simp] theorem isoLoopedCycle_induce_scc_even_apply (C : (ΓD m).SCC) (x : C.carrier) :
    isoLoopedCycle_induce_scc_even hm hm_pos C x =
      match x.1.val with
      | .r i => ((i.val / 2 : ℕ) : ZMod (m / 2))
      | .sr j => (((-j).val / 2 : ℕ) : ZMod (m / 2)) := by
  unfold isoLoopedCycle_induce_scc_even sccIsoOfFiberIso induceIsoOfEq dihedralEvenFiberIso
    dihedralCycleFiberIso dihedralEvenFiberEquiv
  rfl

/-- Inverse evaluation of `isoLoopedCycle_induce_scc_even`. -/
@[simp] theorem isoLoopedCycle_induce_scc_even_symm_apply (C : (ΓD m).SCC) (t : ZMod (m / 2)) :
    ((isoLoopedCycle_induce_scc_even hm hm_pos C).symm t : DihedralGenAlex m) =
      dihedralEvenCycleVertex m
        (sccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos C).1
        (sccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos C).2 t := by
  unfold isoLoopedCycle_induce_scc_even sccIsoOfFiberIso induceIsoOfEq dihedralEvenFiberIso
    dihedralCycleFiberIso dihedralEvenFiberEquiv sccEquivEven_cayleyDigraph_dihedralGenAlex
    sccEquivOfLabel
  rfl

/-- For even `m > 0`, every WCC induces a digraph isomorphic to `loopedCycleDigraph (m / 2)`. -/
def isoLoopedCycle_induce_wcc_even (W : (ΓD m).WCC) :
    ((ΓD m).induce W.carrier).Iso (loopedCycleDigraph (m / 2)) :=
  wccIsoOfSCCIso (toWCC_eq_iff_toSCC_eq_cayleyDigraph_dihedralGenAlex_even hm hm_pos)
    (isoLoopedCycle_induce_scc_even hm hm_pos) W

/-- Forward evaluation of `isoLoopedCycle_induce_wcc_even`. -/
@[simp] theorem isoLoopedCycle_induce_wcc_even_apply (W : (ΓD m).WCC) (x : W.carrier) :
    isoLoopedCycle_induce_wcc_even hm hm_pos W x =
      match x.1.val with
      | .r i => ((i.val / 2 : ℕ) : ZMod (m / 2))
      | .sr j => (((-j).val / 2 : ℕ) : ZMod (m / 2)) := by
  unfold isoLoopedCycle_induce_wcc_even wccIsoOfSCCIso induceIsoOfEq wccEquivSCCOfSameRel
    isoLoopedCycle_induce_scc_even sccIsoOfFiberIso dihedralEvenFiberIso dihedralCycleFiberIso
    dihedralEvenFiberEquiv
  rfl

/-- Inverse evaluation of `isoLoopedCycle_induce_wcc_even`. -/
@[simp] theorem isoLoopedCycle_induce_wcc_even_symm_apply (W : (ΓD m).WCC) (t : ZMod (m / 2)) :
    ((isoLoopedCycle_induce_wcc_even hm hm_pos W).symm t : DihedralGenAlex m) =
      dihedralEvenCycleVertex m
        (wccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos W).1
        (wccEquivEven_cayleyDigraph_dihedralGenAlex hm hm_pos W).2 t := by
  unfold isoLoopedCycle_induce_wcc_even wccIsoOfSCCIso induceIsoOfEq wccEquivSCCOfSameRel
    isoLoopedCycle_induce_scc_even sccIsoOfFiberIso dihedralEvenFiberIso dihedralCycleFiberIso
    dihedralEvenFiberEquiv wccEquivEven_cayleyDigraph_dihedralGenAlex
    sccEquivEven_cayleyDigraph_dihedralGenAlex sccEquivOfLabel
  rfl

/-- For even `m > 0`, every SCC of `Γ_{A_φ(D_m)}` has diameter `m / 2 - 1`. -/
theorem diam_induce_scc_cayleyDigraph_dihedralGenAlex_even (C : (ΓD m).SCC) :
    ((ΓD m).induce C.carrier).diam = m / 2 - 1 := by
  have := neZero_div_two hm hm_pos
  rw [← (isoLoopedCycle_induce_scc_even hm hm_pos C).diam_eq, loopedCycleDigraph_diam]

/-- For even `m > 0`, every WCC of `Γ_{A_φ(D_m)}` has diameter `m / 2 - 1`. -/
theorem diam_induce_wcc_cayleyDigraph_dihedralGenAlex_even (W : (ΓD m).WCC) :
    ((ΓD m).induce W.carrier).diam = m / 2 - 1 := by
  have := neZero_div_two hm hm_pos
  rw [← (isoLoopedCycle_induce_wcc_even hm hm_pos W).diam_eq, loopedCycleDigraph_diam]
end EvenTheorems
end EvenCase

/-! ### Odd `m` (`Odd m`): Two Directed Cycles of Length `m` -/

section OddCase

/-- Vertex parametrization of the two length-`m` cycles for odd `m`: `false ↦ r^{2t}` (rotations)
and `true ↦ r^{2t} s` (reflections). -/
@[expose] def dihedralOddCycleVertex (m : ℕ) (b : Bool) (t : ZMod m) : DihedralGenAlex m :=
  match b with | false => .ofVal (.r (2 * t)) | true => .ofVal (.r (2 * t) * .sr 0)

private lemma dihedralIsReflection_adj_eq {m : ℕ} {u v : DihedralGenAlex m} (h : (ΓD m).Adj u v) :
    dihedralIsReflection u = dihedralIsReflection v := by
  rcases u with ⟨i | i⟩
  · rw [cayleyDigraph_dihedralGenAlex_adj_r_iff] at h; rcases h with rfl | rfl <;> rfl
  · rw [cayleyDigraph_dihedralGenAlex_adj_sr_iff] at h; rcases h with rfl | rfl <;> rfl
private lemma dihedralIsReflection_oddCycleVertex (m : ℕ) (b : Bool) (t : ZMod m) :
    dihedralIsReflection (dihedralOddCycleVertex m b t) = b := by cases b <;> rfl

section OddTheorems
variable {m : ℕ} (hm : Odd m)
include hm

private lemma neZero_of_odd : NeZero m := ⟨by obtain ⟨k, rfl⟩ := hm; omega⟩
private def dihedralOddFiberEquiv (b : Bool) :
    ZMod m ≃ {v : DihedralGenAlex m | dihedralIsReflection v = b} :=
  let u2 : (ZMod m)ˣ := ZMod.unitOfCoprime 2 hm.coprime_two_left
  have hu2 : (u2 : ZMod m) = 2 := (ZMod.coe_unitOfCoprime 2 hm.coprime_two_left).trans Nat.cast_two
  { toFun t := ⟨dihedralOddCycleVertex m b t, dihedralIsReflection_oddCycleVertex m b t⟩
    invFun x := match x.1.val with | .r i => (↑u2⁻¹ : ZMod m) * i | .sr j => (↑u2⁻¹ : ZMod m) * (-j)
    left_inv t := by
      cases b <;> dsimp [dihedralOddCycleVertex]
      · rw [← hu2, ← mul_assoc, Units.inv_mul, one_mul]
      · rw [zero_sub, neg_neg, ← hu2, ← mul_assoc, Units.inv_mul, one_mul]
    right_inv x := by
      rcases x with ⟨⟨i | j⟩, hx⟩ <;> cases b
      · apply Subtype.ext; apply Quandle.GenAlexander.ext; dsimp [dihedralOddCycleVertex]
        rw [← hu2, ← mul_assoc, Units.mul_inv, one_mul]
      · cases hx
      · cases hx
      · apply Subtype.ext; apply Quandle.GenAlexander.ext; dsimp [dihedralOddCycleVertex]
        rw [← hu2, ← mul_assoc, Units.mul_inv, one_mul, zero_sub, neg_neg] }
private def dihedralOddFiberIso (b : Bool) :
    ((ΓD m).induce {v | dihedralIsReflection v = b}).Iso (loopedCycleDigraph m) :=
  dihedralCycleFiberIso b (fun t ↦ 2 * t) (fun _ ↦ by ring) (dihedralOddFiberEquiv hm b)
    (fun _ ↦ rfl)
private lemma dihedralOdd_reach {u v : DihedralGenAlex m}
    (h : dihedralIsReflection u = dihedralIsReflection v) : Relation.ReflTransGen (ΓD m).Adj u v :=
  have := neZero_of_odd hm
  reach_of_fiberIso (dihedralOddFiberIso hm) (isStronglyConnected_loopedCycleDigraph m) h

/-- For odd `m`, SCC equivalence in `Γ_{A_φ(D_m)}` is equality of `dihedralIsReflection`. -/
theorem toSCC_cayleyDigraph_dihedralGenAlex_odd_eq_iff {u v : DihedralGenAlex m} :
    (ΓD m).toSCC u = (ΓD m).toSCC v ↔ dihedralIsReflection u = dihedralIsReflection v :=
  toSCC_eq_iff_of_label dihedralIsReflection_adj_eq (dihedralOdd_reach hm)

/-- For odd `m`, WCC equivalence in `Γ_{A_φ(D_m)}` is equality of `dihedralIsReflection`. -/
theorem toWCC_cayleyDigraph_dihedralGenAlex_odd_eq_iff {u v : DihedralGenAlex m} :
    (ΓD m).toWCC u = (ΓD m).toWCC v ↔ dihedralIsReflection u = dihedralIsReflection v :=
  toWCC_eq_iff_of_label dihedralIsReflection_adj_eq (dihedralOdd_reach hm)

/-- For odd `m`, weakly and strongly connected components of `Γ_{A_φ(D_m)}` coincide. -/
theorem toWCC_eq_iff_toSCC_eq_cayleyDigraph_dihedralGenAlex_odd {u v : DihedralGenAlex m} :
    (ΓD m).toWCC u = (ΓD m).toWCC v ↔ (ΓD m).toSCC u = (ΓD m).toSCC v :=
  (toWCC_cayleyDigraph_dihedralGenAlex_odd_eq_iff hm).trans
    (toSCC_cayleyDigraph_dihedralGenAlex_odd_eq_iff hm).symm

/-- Explicit bijection `D.SCC ≃ Bool` for odd `m`. -/
def sccEquivOdd_cayleyDigraph_dihedralGenAlex : (ΓD m).SCC ≃ Bool :=
  sccEquivOfLabel _ dihedralIsReflection (fun b ↦ dihedralOddCycleVertex m b 0)
    (fun b ↦ dihedralIsReflection_oddCycleVertex m b 0) dihedralIsReflection_adj_eq
    (dihedralOdd_reach hm)

/-- Forward evaluation of `sccEquivOdd_cayleyDigraph_dihedralGenAlex` on `toSCC u`. -/
@[simp, grind =] theorem sccEquivOdd_cayleyDigraph_dihedralGenAlex_toSCC (u : DihedralGenAlex m) :
    sccEquivOdd_cayleyDigraph_dihedralGenAlex hm ((ΓD m).toSCC u) = dihedralIsReflection u := by
  unfold sccEquivOdd_cayleyDigraph_dihedralGenAlex sccEquivOfLabel
  rfl

/-- Inverse evaluation of `sccEquivOdd_cayleyDigraph_dihedralGenAlex` on `b`. -/
@[simp, grind =] theorem sccEquivOdd_cayleyDigraph_dihedralGenAlex_symm (b : Bool) :
    (sccEquivOdd_cayleyDigraph_dihedralGenAlex hm).symm b =
      (ΓD m).toSCC (dihedralOddCycleVertex m b 0) := by
  unfold sccEquivOdd_cayleyDigraph_dihedralGenAlex sccEquivOfLabel
  rfl

/-- Explicit bijection `D.WCC ≃ Bool` for odd `m`. -/
def wccEquivOdd_cayleyDigraph_dihedralGenAlex : (ΓD m).WCC ≃ Bool :=
  (wccEquivSCCOfSameRel _ (toWCC_eq_iff_toSCC_eq_cayleyDigraph_dihedralGenAlex_odd hm)).trans
    (sccEquivOdd_cayleyDigraph_dihedralGenAlex hm)

/-- Forward evaluation of `wccEquivOdd_cayleyDigraph_dihedralGenAlex` on `toWCC u`. -/
@[simp, grind =] theorem wccEquivOdd_cayleyDigraph_dihedralGenAlex_toWCC (u : DihedralGenAlex m) :
    wccEquivOdd_cayleyDigraph_dihedralGenAlex hm ((ΓD m).toWCC u) = dihedralIsReflection u := by
  unfold wccEquivOdd_cayleyDigraph_dihedralGenAlex wccEquivSCCOfSameRel
    sccEquivOdd_cayleyDigraph_dihedralGenAlex sccEquivOfLabel
  rfl

/-- Inverse evaluation of `wccEquivOdd_cayleyDigraph_dihedralGenAlex` on `b`. -/
@[simp, grind =] theorem wccEquivOdd_cayleyDigraph_dihedralGenAlex_symm (b : Bool) :
    (wccEquivOdd_cayleyDigraph_dihedralGenAlex hm).symm b =
      (ΓD m).toWCC (dihedralOddCycleVertex m b 0) := by
  unfold wccEquivOdd_cayleyDigraph_dihedralGenAlex wccEquivSCCOfSameRel
    sccEquivOdd_cayleyDigraph_dihedralGenAlex sccEquivOfLabel
  rfl

/-- For odd `m`, `Γ_{A_φ(D_m)}` has `2` strongly connected components. -/
theorem card_scc_cayleyDigraph_dihedralGenAlex_odd : Nat.card (ΓD m).SCC = 2 := by
  rw [Nat.card_congr (sccEquivOdd_cayleyDigraph_dihedralGenAlex hm)]; simp

/-- For odd `m`, `Γ_{A_φ(D_m)}` has `2` weakly connected components. -/
theorem card_wcc_cayleyDigraph_dihedralGenAlex_odd : Nat.card (ΓD m).WCC = 2 := by
  rw [Nat.card_congr (wccEquivOdd_cayleyDigraph_dihedralGenAlex hm)]; simp

/-- Explicit cycle carrier formula for each of the two components when `m` is odd. -/
theorem carrier_toSCC_odd_cycle (b : Bool) :
    ((ΓD m).toSCC (dihedralOddCycleVertex m b 0)).carrier =
      Set.range (dihedralOddCycleVertex m b) :=
  carrier_toSCC_eq_range_of_fiberEquiv (dihedralIsReflection_oddCycleVertex m b 0)
    (toSCC_cayleyDigraph_dihedralGenAlex_odd_eq_iff hm) (dihedralOddFiberEquiv hm b) (fun _ ↦ rfl)

/-- Rotation cycle for odd `m`: the SCC of `e = r^0` is `{r^{2t}}`. -/
theorem carrier_toSCC_odd_rotations_cycle :
    ((ΓD m).toSCC (.ofVal (DihedralGroup.r 0))).carrier =
      Set.range (dihedralOddCycleVertex m false) := by
  simpa [dihedralOddCycleVertex] using carrier_toSCC_odd_cycle hm false

/-- Reflection cycle for odd `m`: the SCC of `s = r^0 s` is `{r^{2t} s}`. -/
theorem carrier_toSCC_odd_reflections_cycle :
    ((ΓD m).toSCC (.ofVal (DihedralGroup.r 0 * DihedralGroup.sr 0))).carrier =
      Set.range (dihedralOddCycleVertex m true) := by
  simpa [dihedralOddCycleVertex] using carrier_toSCC_odd_cycle hm true

/-- For odd `m`, every SCC induces a digraph isomorphic to `loopedCycleDigraph m`. -/
def isoLoopedCycle_induce_scc_odd (C : (ΓD m).SCC) :
    ((ΓD m).induce C.carrier).Iso (loopedCycleDigraph m) :=
  sccIsoOfFiberIso dihedralIsReflection dihedralIsReflection_adj_eq (dihedralOdd_reach hm)
    (dihedralOddFiberIso hm) C

/-- Forward evaluation of `isoLoopedCycle_induce_scc_odd`. -/
@[simp] theorem isoLoopedCycle_induce_scc_odd_apply (C : (ΓD m).SCC) (x : C.carrier) :
    isoLoopedCycle_induce_scc_odd hm C x =
      match x.1.val with
      | .r i => (↑(ZMod.unitOfCoprime 2 hm.coprime_two_left)⁻¹ : ZMod m) * i
      | .sr j => (↑(ZMod.unitOfCoprime 2 hm.coprime_two_left)⁻¹ : ZMod m) * (-j) := by
  unfold isoLoopedCycle_induce_scc_odd sccIsoOfFiberIso induceIsoOfEq dihedralOddFiberIso
    dihedralCycleFiberIso dihedralOddFiberEquiv
  rfl

/-- Inverse evaluation of `isoLoopedCycle_induce_scc_odd`. -/
@[simp] theorem isoLoopedCycle_induce_scc_odd_symm_apply (C : (ΓD m).SCC) (t : ZMod m) :
    ((isoLoopedCycle_induce_scc_odd hm C).symm t : DihedralGenAlex m) =
      dihedralOddCycleVertex m (sccEquivOdd_cayleyDigraph_dihedralGenAlex hm C) t := by
  unfold isoLoopedCycle_induce_scc_odd sccIsoOfFiberIso induceIsoOfEq dihedralOddFiberIso
    dihedralCycleFiberIso dihedralOddFiberEquiv sccEquivOdd_cayleyDigraph_dihedralGenAlex
    sccEquivOfLabel
  rfl

/-- For odd `m`, every WCC induces a digraph isomorphic to `loopedCycleDigraph m`. -/
def isoLoopedCycle_induce_wcc_odd (W : (ΓD m).WCC) :
    ((ΓD m).induce W.carrier).Iso (loopedCycleDigraph m) :=
  wccIsoOfSCCIso (toWCC_eq_iff_toSCC_eq_cayleyDigraph_dihedralGenAlex_odd hm)
    (isoLoopedCycle_induce_scc_odd hm) W

/-- Forward evaluation of `isoLoopedCycle_induce_wcc_odd`. -/
@[simp] theorem isoLoopedCycle_induce_wcc_odd_apply (W : (ΓD m).WCC) (x : W.carrier) :
    isoLoopedCycle_induce_wcc_odd hm W x =
      match x.1.val with
      | .r i => (↑(ZMod.unitOfCoprime 2 hm.coprime_two_left)⁻¹ : ZMod m) * i
      | .sr j => (↑(ZMod.unitOfCoprime 2 hm.coprime_two_left)⁻¹ : ZMod m) * (-j) := by
  unfold isoLoopedCycle_induce_wcc_odd wccIsoOfSCCIso induceIsoOfEq wccEquivSCCOfSameRel
    isoLoopedCycle_induce_scc_odd sccIsoOfFiberIso dihedralOddFiberIso dihedralCycleFiberIso
    dihedralOddFiberEquiv
  rfl

/-- Inverse evaluation of `isoLoopedCycle_induce_wcc_odd`. -/
@[simp] theorem isoLoopedCycle_induce_wcc_odd_symm_apply (W : (ΓD m).WCC) (t : ZMod m) :
    ((isoLoopedCycle_induce_wcc_odd hm W).symm t : DihedralGenAlex m) =
      dihedralOddCycleVertex m (wccEquivOdd_cayleyDigraph_dihedralGenAlex hm W) t := by
  unfold isoLoopedCycle_induce_wcc_odd wccIsoOfSCCIso induceIsoOfEq wccEquivSCCOfSameRel
    isoLoopedCycle_induce_scc_odd sccIsoOfFiberIso dihedralOddFiberIso dihedralCycleFiberIso
    dihedralOddFiberEquiv wccEquivOdd_cayleyDigraph_dihedralGenAlex
    sccEquivOdd_cayleyDigraph_dihedralGenAlex sccEquivOfLabel
  rfl

/-- For odd `m`, every SCC of `Γ_{A_φ(D_m)}` has diameter `m - 1`. -/
theorem diam_induce_scc_cayleyDigraph_dihedralGenAlex_odd (C : (ΓD m).SCC) :
    ((ΓD m).induce C.carrier).diam = m - 1 := by
  have := neZero_of_odd hm
  rw [← (isoLoopedCycle_induce_scc_odd hm C).diam_eq, loopedCycleDigraph_diam]

/-- For odd `m`, every WCC of `Γ_{A_φ(D_m)}` has diameter `m - 1`. -/
theorem diam_induce_wcc_cayleyDigraph_dihedralGenAlex_odd (W : (ΓD m).WCC) :
    ((ΓD m).induce W.carrier).diam = m - 1 := by
  have := neZero_of_odd hm
  rw [← (isoLoopedCycle_induce_wcc_odd hm W).diam_eq, loopedCycleDigraph_diam]
end OddTheorems
end OddCase

/-! ### Non-Symmetry and Arbitrarily Large Component Diameter -/

section StructuralCorollaries

/-- Exact symmetry criterion: `Γ_{A_φ(D_m)}` is symmetric iff `m = 1 ∨ m = 2 ∨ m = 4`. -/
theorem isSymmetric_cayleyDigraph_dihedralGenAlex_iff (m : ℕ) :
    (ΓD m).IsSymmetric ↔ m = 1 ∨ m = 2 ∨ m = 4 := by
  rw [Digraph.isSymmetric_iff]; refine ⟨fun hsym ↦ ?_, fun hm u v huv ↦ ?_⟩
  · have h02 : (ΓD m).Adj (.ofVal (.r 0)) (.ofVal (.r 2)) :=
      (cayleyDigraph_dihedralGenAlex_adj_r_iff m 0 _).mpr (.inr (by simp))
    have h4 : (4 : ZMod m) = 0 := by
      rcases (cayleyDigraph_dihedralGenAlex_adj_r_iff m 2 _).mp (hsym h02) with h | h
      · have h2 : (2 : ZMod m) = 0 := (DihedralGroup.r.inj (Quandle.GenAlexander.ofVal.inj h)).symm
        rw [show (4 : ZMod m) = 2 + 2 by ring, h2, add_zero]
      · exact (show (4 : ZMod m) = 2 + 2 by ring).trans
          (DihedralGroup.r.inj (Quandle.GenAlexander.ofVal.inj h)).symm
    have hdvd : m ∣ 4 := (ZMod.natCast_eq_zero_iff 4 m).mp (by simpa using h4)
    have : m ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have : m ≠ 0 := fun h ↦ absurd (h ▸ hdvd) (by decide)
    have : m ≠ 3 := fun h ↦ absurd (h ▸ hdvd) (by decide)
    omega
  · have h4 : (4 : ZMod m) = 0 := by rcases hm with rfl | rfl | rfl <;> decide
    rcases u with ⟨i | i⟩
    · rw [cayleyDigraph_dihedralGenAlex_adj_r_iff] at huv
      rcases huv with rfl | rfl; · exact cayleyDigraph_adj_self _
      exact (cayleyDigraph_dihedralGenAlex_adj_r_iff m _ _).mpr
        (.inr (by congr 2; rw [show i + 2 + 2 = i + 4 by ring, h4, add_zero]))
    · rw [cayleyDigraph_dihedralGenAlex_adj_sr_iff] at huv
      rcases huv with rfl | rfl; · exact cayleyDigraph_adj_self _
      exact (cayleyDigraph_dihedralGenAlex_adj_sr_iff m _ _).mpr
        (.inr (by congr 2; rw [show i - 2 - 2 = i - 4 by ring, h4, sub_zero]))

/-- For every `m ≥ 3` with `m ≠ 4`, `Γ_{A_φ(D_m)}` is not symmetric. -/
theorem not_isSymmetric_cayleyDigraph_dihedralGenAlex {m : ℕ} (hm : 3 ≤ m) (hm4 : m ≠ 4) :
    ¬ (ΓD m).IsSymmetric := by rw [isSymmetric_cayleyDigraph_dihedralGenAlex_iff]; omega

/-- Concrete non-symmetry witness at `m = 3`: `Γ_{A_φ(D_3)}` is not symmetric. -/
theorem not_isSymmetric_cayleyDigraph_dihedralGenAlex_three : ¬ (ΓD 3).IsSymmetric :=
  not_isSymmetric_cayleyDigraph_dihedralGenAlex (by decide) (by decide)

/-- There exists a finite quandle whose right Cayley digraph is not symmetric. -/
theorem exists_finite_quandle_not_isSymmetric_cayleyDigraph :
    ∃ (Q : Type) (_ : Quandle Q) (_ : Fintype Q), ¬ (cayleyDigraph Q).IsSymmetric :=
  ⟨DihedralGenAlex 3, inferInstance, inferInstance,
    not_isSymmetric_cayleyDigraph_dihedralGenAlex_three⟩

/-- For every `d : ℕ`, there exists a nonempty finite quandle whose Cayley digraph has every
SCC and WCC inducing a subdigraph of exact diameter `d`. -/
theorem exists_finite_quandle_component_diam_eq (d : ℕ) :
    ∃ (Q : Type) (_ : Quandle Q) (_ : Fintype Q) (_ : Nonempty Q),
      (∀ C : (cayleyDigraph Q).SCC, ((cayleyDigraph Q).induce C.carrier).diam = d) ∧
      (∀ W : (cayleyDigraph Q).WCC, ((cayleyDigraph Q).induce W.carrier).diam = d) := by
  let m : ℕ := 2 * (d + 1)
  have hm : Even m := ⟨d + 1, by omega⟩; have hpos : 0 < m := by omega
  have : NeZero m := ⟨hpos.ne'⟩; have hdiv : m / 2 - 1 = d := by omega
  exact ⟨DihedralGenAlex m, inferInstance, inferInstance, inferInstance,
    fun C ↦ (diam_induce_scc_cayleyDigraph_dihedralGenAlex_even hm hpos C).trans hdiv,
    fun W ↦ (diam_induce_wcc_cayleyDigraph_dihedralGenAlex_even hm hpos W).trans hdiv⟩

/-- The diameter of a connected component of the Cayley digraph of a finite quandle can be
arbitrarily large. -/
theorem exists_finite_quandle_component_diam_ge (d : ℕ) :
    ∃ (Q : Type) (_ : Quandle Q) (_ : Fintype Q) (C : (cayleyDigraph Q).SCC),
      d ≤ ((cayleyDigraph Q).induce C.carrier).diam := by
  obtain ⟨Q, hQ, hFin, ⟨x⟩, hSCC, _⟩ := exists_finite_quandle_component_diam_eq d
  exact ⟨Q, hQ, hFin, (cayleyDigraph Q).toSCC x, (hSCC ((cayleyDigraph Q).toSCC x)).ge⟩
end StructuralCorollaries

end Papers.arxiv_2604_17011
