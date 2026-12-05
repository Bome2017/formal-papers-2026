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
public import CslibFrontier.Probability.PMF.Uniform

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Shift Syndrome Moving (`lem:randomshiftmovesyndrome`) and Fine-Shift Crossings

This file formalizes Lemma `lem:randomshiftmovesyndrome` (`main.tex:482-511`): moving all syndrome
excitations off plaquettes adjacent to the `(c, d)` dissection grid lines by at most `6q` (or `12q`
at grid corners) Pauli weight per excitation, together with the exact fine-shift expectation
identities for both the move operator weight and the grid-line crossing count `t(ℓ, e₀)`.

## Main definitions

* `PlaquetteAdjVert`, `PlaquetteAdjHoriz`: modular predicates characterizing plaquettes adjacent to
  vertical and horizontal `(c, d)` grid lines.
* `shiftMoveOp`: deterministic operator `e'` moving all boundary-adjacent excitations of `σ` off the
  `(c, d)` grid lines.

## Main results

* `shiftMoveOp_noBoundaryExcitations`: `σ + C.syndrome (shiftMoveOp C c d σ)` has no excitations on
  plaquettes adjacent to any `(c, d)` grid line.
* `sum_cd_shiftMoveOp_weight_le`: `∑_{c, d} |shiftMoveOp C c d σ| ≤ 24 q s₀ w |e₀|`.
* `random_shift_move_syndrome`: Lemma `lem:randomshiftmovesyndrome` (`main.tex:482-486`).
* `sum_cd_lineCrossings_eq`: `∑_{c, d} ∑_ℓ lineCrossings c d ℓ e₀ = 2 s₀ |e₀|`.
-/

public section

namespace Papers.arxiv_2606_18145

open Cslib.Probability.PMF

/-! ### 1. Modular Characterization of Grid-Line Membership and Plaquette Adjacency -/

private theorem val_add_one_mod_s₀ {G : GridSpec} (x : ZMod G.L) :
    (x + 1).val % G.s₀ = (x.val + 1) % G.s₀ := by
  have hL : 1 < G.L := by have := G.six_le_L; omega
  have : Fact (1 < G.L) := ⟨hL⟩
  rw [ZMod.val_add, ZMod.val_one]
  exact Nat.mod_mod_of_dvd (x.val + 1) G.s₀_dvd_L

private theorem mem_lineCoord_iff_mod {G : GridSpec} (c : Fin G.s₀) (x : ZMod G.L) :
    (∃ idx : Fin G.numLines, ((idx.val * G.s₀ + c.val : ℕ) : ZMod G.L) = x) ↔
      x.val % G.s₀ = c.val := by
  have hL : G.L = G.numLines * G.s₀ := by
    rw [G.L_eq, GridSpec.numLines_eq, mul_comm]
  constructor
  · rintro ⟨idx, rfl⟩
    have hlt : idx.val * G.s₀ + c.val < G.L := by
      rw [hL]
      have hi := idx.isLt
      have hc := c.isLt
      have h1 : (idx.val + 1) * G.s₀ ≤ G.numLines * G.s₀ := Nat.mul_le_mul_right _ hi
      have h2 : (idx.val + 1) * G.s₀ = idx.val * G.s₀ + G.s₀ := by ring
      omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  · intro hmod
    have hdiv_lt : x.val / G.s₀ < G.numLines := by
      have hx : x.val < G.numLines * G.s₀ := hL ▸ x.val_lt
      exact (Nat.div_lt_iff_lt_mul G.s₀_pos).mpr hx
    refine ⟨⟨x.val / G.s₀, hdiv_lt⟩, ?_⟩
    have hdm : (x.val / G.s₀) * G.s₀ + c.val = x.val := by
      rw [← hmod, mul_comm]; exact Nat.div_add_mod x.val G.s₀
    rw [hdm, ZMod.natCast_zmod_val]

/-- Plaquette `p` has a vertex on some vertical `(c, d)` grid line. -/
@[expose] def PlaquetteAdjVert {G : GridSpec} (c : Fin G.s₀) (p : Plaquette G.L) : Prop :=
  p.1.val % G.s₀ = c.val ∨ (p.1.val + 1) % G.s₀ = c.val

/-- Plaquette `p` has a vertex on some horizontal `(c, d)` grid line. -/
@[expose] def PlaquetteAdjHoriz {G : GridSpec} (d : Fin G.s₀) (p : Plaquette G.L) : Prop :=
  p.2.val % G.s₀ = d.val ∨ (p.2.val + 1) % G.s₀ = d.val

instance instDecidablePlaquetteAdjVert {G : GridSpec} (c : Fin G.s₀) (p : Plaquette G.L) :
    Decidable (PlaquetteAdjVert c p) := by
  unfold PlaquetteAdjVert; infer_instance

instance instDecidablePlaquetteAdjHoriz {G : GridSpec} (d : Fin G.s₀) (p : Plaquette G.L) :
    Decidable (PlaquetteAdjHoriz d p) := by
  unfold PlaquetteAdjHoriz; infer_instance

/-- Exact characterization of `PlaquetteAdjToGrid` in terms of `mod s₀`. -/
theorem plaquetteAdjToGrid_iff {G : GridSpec} (c d : Fin G.s₀) (p : Plaquette G.L) :
    PlaquetteAdjToGrid c d p ↔ PlaquetteAdjVert c p ∨ PlaquetteAdjHoriz d p := by
  constructor
  · rintro ⟨ℓ, v, hvP, hvL⟩
    rw [mem_plaquetteVertices] at hvP
    rw [mem_lineSites] at hvL
    cases ho : ℓ.orient with
    | vert =>
      left
      simp only [ho, lineCoord_of_vert c d ho] at hvL
      have hmod : v.1.val % G.s₀ = c.val := (mem_lineCoord_iff_mod c v.1).mp ⟨ℓ.idx, hvL.symm⟩
      rcases hvP.1 with hx | hx
      · left; rwa [← hx]
      · right; rwa [← val_add_one_mod_s₀, ← hx]
    | horiz =>
      right
      simp only [ho, lineCoord_of_horiz c d ho] at hvL
      have hmod : v.2.val % G.s₀ = d.val := (mem_lineCoord_iff_mod d v.2).mp ⟨ℓ.idx, hvL.symm⟩
      rcases hvP.2 with hy | hy
      · left; rwa [← hy]
      · right; rwa [← val_add_one_mod_s₀, ← hy]
  · intro h
    rcases h with (hv | hv) | (hh | hh)
    · obtain ⟨idx, hidx⟩ := (mem_lineCoord_iff_mod c p.1).mpr hv
      exact ⟨⟨.vert, idx⟩, (p.1, p.2), (mem_plaquetteVertices).mpr ⟨Or.inl rfl, Or.inl rfl⟩,
        by rw [mem_lineSites]; exact hidx.symm⟩
    · rw [← val_add_one_mod_s₀] at hv
      obtain ⟨idx, hidx⟩ := (mem_lineCoord_iff_mod c (p.1 + 1)).mpr hv
      exact ⟨⟨.vert, idx⟩, (p.1 + 1, p.2), (mem_plaquetteVertices).mpr ⟨Or.inr rfl, Or.inl rfl⟩,
        by rw [mem_lineSites]; exact hidx.symm⟩
    · obtain ⟨idx, hidx⟩ := (mem_lineCoord_iff_mod d p.2).mpr hh
      exact ⟨⟨.horiz, idx⟩, (p.1, p.2), (mem_plaquetteVertices).mpr ⟨Or.inl rfl, Or.inl rfl⟩,
        by rw [mem_lineSites]; exact hidx.symm⟩
    · rw [← val_add_one_mod_s₀] at hh
      obtain ⟨idx, hidx⟩ := (mem_lineCoord_iff_mod d (p.2 + 1)).mpr hh
      exact ⟨⟨.horiz, idx⟩, (p.1, p.2 + 1), (mem_plaquetteVertices).mpr ⟨Or.inl rfl, Or.inr rfl⟩,
        by rw [mem_lineSites]; exact hidx.symm⟩

/-! ### 2. Moving a Single Excitation Off Grid Lines (Weight `≤ 6q` per Axis) -/

private theorem card_plaquetteVertices_union_adj_le_six {L : ℕ}
    {p p' : Plaquette L} (hadj : IsAdjPlaquette p p') :
    (plaquetteVertices p ∪ plaquetteVertices p').card ≤ 6 := by
  have hcard6 : ∀ a b c d e f : Site L, ({a, b, c, d, e, f} : Finset (Site L)).card ≤ 6 := by
    intro a b c d e f
    calc ({a, b, c, d, e, f} : Finset (Site L)).card
        ≤ ({b, c, d, e, f} : Finset (Site L)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, d, e, f} : Finset (Site L)).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({d, e, f} : Finset (Site L)).card + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({e, f} : Finset (Site L)).card + 1 + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({f} : Finset (Site L)).card + 1 + 1 + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 6 := by simp
  rcases hadj with ⟨hx | hx, hy⟩ | ⟨hx, hy | hy⟩
  · refine (Finset.card_le_card (t := {(p.1, p.2), (p.1 + 1, p.2), (p.1 + 2, p.2),
        (p.1, p.2 + 1), (p.1 + 1, p.2 + 1), (p.1 + 2, p.2 + 1)}) ?_).trans (hcard6 ..)
    intro v hv
    simp only [Finset.mem_union, mem_plaquetteVertices, hx, hy, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff] at hv ⊢
    rcases hv with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [h1]; ring, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [h1]; ring, h2⟩))))
  · refine (Finset.card_le_card (t := {(p.1 - 1, p.2), (p.1, p.2), (p.1 + 1, p.2),
        (p.1 - 1, p.2 + 1), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)}) ?_).trans (hcard6 ..)
    intro v hv
    simp only [Finset.mem_union, mem_plaquetteVertices, hx, hy, sub_add_cancel, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff] at hv ⊢
    rcases hv with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
  · refine (Finset.card_le_card (t := {(p.1, p.2), (p.1, p.2 + 1), (p.1, p.2 + 2),
        (p.1 + 1, p.2), (p.1 + 1, p.2 + 1), (p.1 + 1, p.2 + 2)}) ?_).trans (hcard6 ..)
    intro v hv
    simp only [Finset.mem_union, mem_plaquetteVertices, hx, hy, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff] at hv ⊢
    rcases hv with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by rw [h2]; ring⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by rw [h2]; ring⟩))))
  · refine (Finset.card_le_card (t := {(p.1, p.2 - 1), (p.1, p.2), (p.1, p.2 + 1),
        (p.1 + 1, p.2 - 1), (p.1 + 1, p.2), (p.1 + 1, p.2 + 1)}) ?_).trans (hcard6 ..)
    intro v hv
    simp only [Finset.mem_union, mem_plaquetteVertices, hx, hy, sub_add_cancel, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff] at hv ⊢
    rcases hv with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))

private def axisMoveDir {G : GridSpec} (c : Fin G.s₀) (x : ZMod G.L) : ZMod G.L :=
  if x.val % G.s₀ = c.val then 1
  else if (x.val + 1) % G.s₀ = c.val then -1
  else 0

private theorem axisMoveDir_ne_zero_iff {G : GridSpec} (c : Fin G.s₀) (x : ZMod G.L) :
    axisMoveDir c x ≠ 0 ↔ x.val % G.s₀ = c.val ∨ (x.val + 1) % G.s₀ = c.val := by
  have hL : 1 < G.L := by have := G.six_le_L; omega
  have : Fact (1 < G.L) := ⟨hL⟩
  have h10 : (1 : ZMod G.L) ≠ 0 := one_ne_zero
  have hm10 : (-1 : ZMod G.L) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  unfold axisMoveDir
  split_ifs with h1 h2
  · simp [h10, h1]
  · simp [hm10, h2]
  · simp [h1, h2]

private theorem axisMoveDir_target_clear {G : GridSpec} (c : Fin G.s₀) (x : ZMod G.L) :
    (x + axisMoveDir c x).val % G.s₀ ≠ c.val ∧
    ((x + axisMoveDir c x).val + 1) % G.s₀ ≠ c.val := by
  have hs3 := G.hs₀
  have hc := c.isLt
  have hadd1_ne : (c.val + 1) % G.s₀ ≠ c.val := by
    by_cases h : c.val + 1 < G.s₀
    · rw [Nat.mod_eq_of_lt h]; omega
    · have heq : c.val + 1 = G.s₀ := by omega
      rw [heq, Nat.mod_self]; omega
  have hadd2_ne : (c.val + 2) % G.s₀ ≠ c.val := by
    by_cases h : c.val + 2 < G.s₀
    · rw [Nat.mod_eq_of_lt h]; omega
    · have hlt : c.val + 2 - G.s₀ < G.s₀ := by omega
      have hmod : (c.val + 2) % G.s₀ = c.val + 2 - G.s₀ := by
        have h1 : c.val + 2 = (c.val + 2 - G.s₀) + G.s₀ := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hmod]; omega
  unfold axisMoveDir
  split_ifs with h1 h2
  · have hm1 : (x + 1).val % G.s₀ = (c.val + 1) % G.s₀ := by
      rw [val_add_one_mod_s₀, ← Nat.mod_add_mod, h1]
    have hm2 : ((x + 1).val + 1) % G.s₀ = (c.val + 2) % G.s₀ := by
      rw [← Nat.mod_add_mod, hm1, Nat.mod_add_mod, add_assoc]
    exact ⟨by rw [hm1]; exact hadd1_ne, by rw [hm2]; exact hadd2_ne⟩
  · have hsub1 : (x + -1) + 1 = x := by ring
    have hm2 : ((x + -1).val + 1) % G.s₀ = x.val % G.s₀ := by
      rw [← val_add_one_mod_s₀, hsub1]
    refine ⟨?_, by rw [hm2]; exact h1⟩
    intro heq
    have hm3 : (((x + -1).val + 1) + 1) % G.s₀ = (c.val + 2) % G.s₀ := by
      rw [add_assoc, ← Nat.mod_add_mod, heq]
    have hm4 : (((x + -1).val + 1) + 1) % G.s₀ = (x.val + 1) % G.s₀ := by
      rw [← Nat.mod_add_mod, hm2, Nat.mod_add_mod]
    exact hadd2_ne (hm3.symm.trans (hm4.trans h2))
  · rw [add_zero]
    exact ⟨h1, h2⟩

private theorem isAdjPlaquette_horiz_step {G : GridSpec} (c : Fin G.s₀) (p : Plaquette G.L)
    (hx : axisMoveDir c p.1 ≠ 0) :
    IsAdjPlaquette p (p.1 + axisMoveDir c p.1, p.2) := by
  unfold axisMoveDir at hx ⊢
  split_ifs at hx ⊢ with h1 h2
  · left; exact ⟨Or.inl rfl, rfl⟩
  · left; exact ⟨Or.inr (by ring), rfl⟩
  · exact (hx rfl).elim

private theorem isAdjPlaquette_vert_step {G : GridSpec} (d : Fin G.s₀) (p : Plaquette G.L)
    (hy : axisMoveDir d p.2 ≠ 0) :
    IsAdjPlaquette p (p.1, p.2 + axisMoveDir d p.2) := by
  unfold axisMoveDir at hy ⊢
  split_ifs at hy ⊢ with h1 h2
  · right; exact ⟨rfl, Or.inl rfl⟩
  · right; exact ⟨rfl, Or.inr (by ring)⟩
  · exact (hy rfl).elim

private noncomputable def moveOneExcitation {G : GridSpec} {p₀ : ℕ}
    (C : Code2DTTI G.L G.q p₀) (c d : Fin G.s₀) (g : StabIdx G.L p₀) :
    PauliError G.L G.q :=
  let p := g.1
  let dx := axisMoveDir c p.1
  let dy := axisMoveDir d p.2
  let pat : Fin p₀ → ZMod 2 := fun k' ↦ if k' = g.2 then 1 else 0
  if hx : dx ≠ 0 then
    let p₁ : Plaquette G.L := (p.1 + dx, p.2)
    let e₁ := (C.localTransportPattern (isAdjPlaquette_horiz_step c p hx) pat).choose
    if hy : dy ≠ 0 then
      let e₂ := (C.localTransportPattern (isAdjPlaquette_vert_step d p₁ hy)
        (fun k' ↦ C.syndrome e₁ (p₁, k'))).choose
      e₁ + e₂
    else e₁
  else if hy : dy ≠ 0 then
    (C.localTransportPattern (isAdjPlaquette_vert_step d p hy) pat).choose
  else 0

private theorem moveOneExcitation_spec {G : GridSpec} {p₀ : ℕ}
    (C : Code2DTTI G.L G.q p₀) (c d : Fin G.s₀) (g : StabIdx G.L p₀) :
    errorWeight (moveOneExcitation C c d g) ≤
      (if PlaquetteAdjVert c g.1 then 6 * G.q else 0) +
      (if PlaquetteAdjHoriz d g.1 then 6 * G.q else 0) ∧
    (PlaquetteAdjToGrid c d g.1 →
      ∀ k' : Fin p₀,
        C.syndrome (moveOneExcitation C c d g) (g.1, k') = if k' = g.2 then 1 else 0) ∧
    (∀ r : Plaquette G.L, PlaquetteAdjToGrid c d r → r ≠ g.1 →
      ∀ k' : Fin p₀, C.syndrome (moveOneExcitation C c d g) (r, k') = 0) := by
  have hwt_adj : ∀ {p p' : Plaquette G.L} (hadj : IsAdjPlaquette p p') {e : PauliError G.L G.q},
      errorSupport e ⊆ siteQubits G.q (plaquetteVertices p ∪ plaquetteVertices p') →
      errorWeight e ≤ 6 * G.q := fun {_ _} hadj {_} hsub ↦ by
    rw [← card_errorSupport]
    refine (Finset.card_le_card hsub).trans ?_
    rw [card_siteQubits]
    exact Nat.mul_le_mul_right G.q (card_plaquetteVertices_union_adj_le_six hadj)
  rcases g with ⟨p, k⟩
  have hdx_iff : axisMoveDir c p.1 ≠ 0 ↔ PlaquetteAdjVert c p := axisMoveDir_ne_zero_iff c p.1
  have hdy_iff : axisMoveDir d p.2 ≠ 0 ↔ PlaquetteAdjHoriz d p := axisMoveDir_ne_zero_iff d p.2
  have hclear_x := axisMoveDir_target_clear c p.1
  have hclear_y := axisMoveDir_target_clear d p.2
  have hp_final_notAdj :
      ¬ PlaquetteAdjToGrid c d (p.1 + axisMoveDir c p.1, p.2 + axisMoveDir d p.2) := by
    rw [plaquetteAdjToGrid_iff]
    rintro (h | h)
    · rcases h with h | h
      · exact hclear_x.1 h
      · exact hclear_x.2 h
    · rcases h with h | h
      · exact hclear_y.1 h
      · exact hclear_y.2 h
  let pat : Fin p₀ → ZMod 2 := fun k' ↦ if k' = k then 1 else 0
  unfold moveOneExcitation
  dsimp only
  by_cases hx : axisMoveDir c p.1 ≠ 0
  · have hV : PlaquetteAdjVert c p := hdx_iff.mp hx
    simp only [eq_true hx, ↓reduceDIte]
    by_cases hy : axisMoveDir d p.2 ≠ 0
    · have hH : PlaquetteAdjHoriz d p := hdy_iff.mp hy
      simp only [eq_true hy, ↓reduceDIte, hV, hH, ↓reduceIte]
      let p₁ : Plaquette G.L := (p.1 + axisMoveDir c p.1, p.2)
      let p₂ : Plaquette G.L := (p.1 + axisMoveDir c p.1, p.2 + axisMoveDir d p.2)
      have hspec1 := (C.localTransportPattern (isAdjPlaquette_horiz_step c p hx) pat).choose_spec
      let e₁ := (C.localTransportPattern (isAdjPlaquette_horiz_step c p hx) pat).choose
      have hspec2 := (C.localTransportPattern (isAdjPlaquette_vert_step d p₁ hy)
        (fun k' ↦ C.syndrome e₁ (p₁, k'))).choose_spec
      let e₂ := (C.localTransportPattern (isAdjPlaquette_vert_step d p₁ hy)
        (fun k' ↦ C.syndrome e₁ (p₁, k'))).choose
      have hne_pp1 : p ≠ p₁ := fun heq ↦ hx (by
        have h1 := congrArg Prod.fst heq
        exact add_left_cancel (a := p.1) (by simpa [p₁] using h1.symm))
      have hne_pp2 : p ≠ p₂ := fun heq ↦ hx (by
        have h1 := congrArg Prod.fst heq
        exact add_left_cancel (a := p.1) (by simpa [p₂] using h1.symm))
      refine ⟨?_, ?_, ?_⟩
      · exact (errorWeight_add_le e₁ e₂).trans
          (Nat.add_le_add (hwt_adj (isAdjPlaquette_horiz_step c p hx) hspec1.1)
            (hwt_adj (isAdjPlaquette_vert_step d p₁ hy) hspec2.1))
      · intro _ k'
        rw [C.syndrome_add, Pi.add_apply]
        rw [hspec1.2.1 k', hspec2.2.2 p hne_pp1 hne_pp2 k', add_zero]
      · intro r hrAdj hrp k'
        have hrp2 : r ≠ p₂ := fun heq ↦ hp_final_notAdj (by subst heq; exact hrAdj)
        rw [C.syndrome_add, Pi.add_apply]
        by_cases hrp1 : r = p₁
        · subst hrp1
          rw [hspec2.2.1 k']
          exact CharTwo.add_self_eq_zero _
        · rw [hspec1.2.2 r hrp hrp1 k', hspec2.2.2 r hrp1 hrp2 k', add_zero]
    · have hH : ¬ PlaquetteAdjHoriz d p := fun h ↦ hy (hdy_iff.mpr h)
      have hy0 : axisMoveDir d p.2 = 0 := not_not.mp hy
      simp only [eq_false hy, ↓reduceDIte, hV, hH, ↓reduceIte, add_zero]
      let p₁ : Plaquette G.L := (p.1 + axisMoveDir c p.1, p.2)
      have hspec1 := (C.localTransportPattern (isAdjPlaquette_horiz_step c p hx) pat).choose_spec
      have hp1_notAdj : ¬ PlaquetteAdjToGrid c d p₁ := by
        simpa [p₁, hy0] using hp_final_notAdj
      refine ⟨hwt_adj (isAdjPlaquette_horiz_step c p hx) hspec1.1, ?_, ?_⟩
      · intro _ k'; exact hspec1.2.1 k'
      · intro r hrAdj hrp k'
        have hrp1 : r ≠ p₁ := fun heq ↦ hp1_notAdj (heq ▸ hrAdj)
        exact hspec1.2.2 r hrp hrp1 k'
  · have hV : ¬ PlaquetteAdjVert c p := fun h ↦ hx (hdx_iff.mpr h)
    have hx0 : axisMoveDir c p.1 = 0 := not_not.mp hx
    simp only [eq_false hx, ↓reduceDIte]
    by_cases hy : axisMoveDir d p.2 ≠ 0
    · have hH : PlaquetteAdjHoriz d p := hdy_iff.mp hy
      simp only [eq_true hy, ↓reduceDIte, hV, hH, ↓reduceIte, zero_add]
      let p₂ : Plaquette G.L := (p.1, p.2 + axisMoveDir d p.2)
      have hspec2 := (C.localTransportPattern (isAdjPlaquette_vert_step d p hy) pat).choose_spec
      have hp2_notAdj : ¬ PlaquetteAdjToGrid c d p₂ := by
        simpa [p₂, hx0] using hp_final_notAdj
      refine ⟨hwt_adj (isAdjPlaquette_vert_step d p hy) hspec2.1, ?_, ?_⟩
      · intro _ k'; exact hspec2.2.1 k'
      · intro r hrAdj hrp k'
        have hrp2 : r ≠ p₂ := fun heq ↦ hp2_notAdj (heq ▸ hrAdj)
        exact hspec2.2.2 r hrp hrp2 k'
    · have hH : ¬ PlaquetteAdjHoriz d p := fun h ↦ hy (hdy_iff.mpr h)
      simp only [eq_false hy, ↓reduceDIte, hV, hH, ↓reduceIte, add_zero]
      refine ⟨by simp, ?_, ?_⟩
      · intro hpAdj
        rw [plaquetteAdjToGrid_iff] at hpAdj
        exact (hpAdj.elim hV hH).elim
      · intro r _ _ k'; simp

/-- Operator `e'` of Lemma `lem:randomshiftmovesyndrome` (`main.tex:489`): moves every syndrome
excitation on a plaquette adjacent to a `(c, d)` grid line one plaquette away from the grid. -/
noncomputable def shiftMoveOp {G : GridSpec} {p₀ : ℕ} (C : Code2DTTI G.L G.q p₀)
    (c d : Fin G.s₀) (σ : Syndrome G.L p₀) : PauliError G.L G.q :=
  ∑ g ∈ syndromeSupport σ, moveOneExcitation C c d g

/-- After applying `shiftMoveOp C c d σ`, the updated syndrome `σ + C.syndrome e'` has no
excitations on plaquettes adjacent to any `(c, d)` grid line (`main.tex:485`). -/
theorem shiftMoveOp_noBoundaryExcitations {G : GridSpec} {p₀ : ℕ} (C : Code2DTTI G.L G.q p₀)
    (c d : Fin G.s₀) (σ : Syndrome G.L p₀) :
    NoBoundaryExcitations c d (σ + C.syndrome (shiftMoveOp C c d σ)) := by
  intro r hrAdj k'
  simp only [Pi.add_apply, shiftMoveOp, C.syndrome_sum, Finset.sum_apply]
  have hterm : ∀ g ∈ syndromeSupport σ,
      C.syndrome (moveOneExcitation C c d g) (r, k') = if g = (r, k') then 1 else 0 := by
    intro g _
    have hsp := moveOneExcitation_spec C c d g
    by_cases hrg : r = g.1
    · subst hrg
      rw [hsp.2.1 hrAdj k']
      by_cases hk : k' = g.2
      · subst hk; simp
      · have hne : g ≠ (g.1, k') := fun h ↦ hk (congrArg Prod.snd h).symm
        simp [hk, hne]
    · have hne : g ≠ (r, k') := fun h ↦ hrg (congrArg Prod.fst h).symm
      rw [hsp.2.2 r hrAdj hrg k']
      simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : (r, k') ∈ syndromeSupport σ
  · rw [Finset.sum_eq_single (r, k')]
    · have h1 : σ (r, k') = 1 := by
        have hne := (mem_syndromeSupport).mp hmem
        have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact (hcases (σ (r, k'))).resolve_left hne
      simp only [↓reduceIte, h1]
      exact CharTwo.add_self_eq_zero 1
    · intro g _ hne; simp [hne]
    · intro hnot; exact (hnot hmem).elim
  · have h0 : σ (r, k') = 0 := by simpa [mem_syndromeSupport] using hmem
    rw [h0, zero_add]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hne : g ≠ (r, k') := fun h ↦ hmem (h ▸ hg)
    simp [hne]

/-- Exact sum bound on `|shiftMoveOp|` over all `s₀²` fine shifts `(c, d)` (`main.tex:491-494`):
`∑_{c, d} |e'(c, d)| ≤ 24 * q * s₀ * |σ|`. -/
theorem sum_cd_shiftMoveOp_weight_le_syndrome {G : GridSpec} {p₀ : ℕ}
    (C : Code2DTTI G.L G.q p₀) (σ : Syndrome G.L p₀) :
    (∑ cd : Fin G.s₀ × Fin G.s₀, errorWeight (shiftMoveOp C cd.1 cd.2 σ)) ≤
      24 * G.q * G.s₀ * (syndromeSupport σ).card := by
  have h1d : ∀ x : ZMod G.L,
      (∑ c : Fin G.s₀, if x.val % G.s₀ = c.val ∨ (x.val + 1) % G.s₀ = c.val then 6 * G.q else 0) ≤
        12 * G.q := by
    intro x
    let c₁ : Fin G.s₀ := ⟨x.val % G.s₀, Nat.mod_lt _ G.s₀_pos⟩
    let c₂ : Fin G.s₀ := ⟨(x.val + 1) % G.s₀, Nat.mod_lt _ G.s₀_pos⟩
    calc (∑ c : Fin G.s₀,
            if x.val % G.s₀ = c.val ∨ (x.val + 1) % G.s₀ = c.val then 6 * G.q else 0)
        ≤ ∑ c : Fin G.s₀,
            ((if c = c₁ then 6 * G.q else 0) + (if c = c₂ then 6 * G.q else 0)) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          by_cases h1 : x.val % G.s₀ = c.val
          · have hc1 : c = c₁ := Fin.ext h1.symm
            simp only [h1, true_or, ↓reduceIte, hc1]; omega
          · by_cases h2 : (x.val + 1) % G.s₀ = c.val
            · have hc2 : c = c₂ := Fin.ext h2.symm
              simp only [h2, or_true, ↓reduceIte, hc2]; omega
            · simp [h1, h2]
      _ = (∑ c : Fin G.s₀, if c = c₁ then 6 * G.q else 0) +
          (∑ c : Fin G.s₀, if c = c₂ then 6 * G.q else 0) := Finset.sum_add_distrib
      _ = 6 * G.q + 6 * G.q := by simp
      _ = 12 * G.q := by ring
  have hper_g : ∀ g : StabIdx G.L p₀,
      (∑ cd : Fin G.s₀ × Fin G.s₀, errorWeight (moveOneExcitation C cd.1 cd.2 g)) ≤
        24 * G.q * G.s₀ := by
    intro g
    calc (∑ cd : Fin G.s₀ × Fin G.s₀, errorWeight (moveOneExcitation C cd.1 cd.2 g))
        ≤ ∑ cd : Fin G.s₀ × Fin G.s₀,
            ((if PlaquetteAdjVert cd.1 g.1 then 6 * G.q else 0) +
             (if PlaquetteAdjHoriz cd.2 g.1 then 6 * G.q else 0)) :=
          Finset.sum_le_sum fun cd _ ↦ (moveOneExcitation_spec C cd.1 cd.2 g).1
      _ = (∑ c : Fin G.s₀, ∑ _d : Fin G.s₀, if PlaquetteAdjVert c g.1 then 6 * G.q else 0) +
          (∑ _c : Fin G.s₀, ∑ d : Fin G.s₀, if PlaquetteAdjHoriz d g.1 then 6 * G.q else 0) := by
          rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      _ = G.s₀ * (∑ c : Fin G.s₀, if PlaquetteAdjVert c g.1 then 6 * G.q else 0) +
          G.s₀ * (∑ d : Fin G.s₀, if PlaquetteAdjHoriz d g.1 then 6 * G.q else 0) := by
          simp [Finset.sum_const, smul_eq_mul, Finset.mul_sum, mul_comm]
      _ ≤ G.s₀ * (12 * G.q) + G.s₀ * (12 * G.q) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (h1d g.1.1)) (Nat.mul_le_mul_left _ (h1d g.1.2))
      _ = 24 * G.q * G.s₀ := by ring
  calc (∑ cd : Fin G.s₀ × Fin G.s₀, errorWeight (shiftMoveOp C cd.1 cd.2 σ))
      ≤ ∑ cd : Fin G.s₀ × Fin G.s₀, ∑ g ∈ syndromeSupport σ,
          errorWeight (moveOneExcitation C cd.1 cd.2 g) :=
        Finset.sum_le_sum fun cd _ ↦ errorWeight_sum_le (syndromeSupport σ) _
    _ = ∑ g ∈ syndromeSupport σ, ∑ cd : Fin G.s₀ × Fin G.s₀,
          errorWeight (moveOneExcitation C cd.1 cd.2 g) := Finset.sum_comm
    _ ≤ ∑ _g ∈ syndromeSupport σ, 24 * G.q * G.s₀ := Finset.sum_le_sum fun g _ ↦ hper_g g
    _ = 24 * G.q * G.s₀ * (syndromeSupport σ).card := by simp [mul_comm]

/-- Sum bound on `|shiftMoveOp|` in terms of any error `e₀` with syndrome `σ` (`main.tex:493`):
`∑_{c, d} |e'(c, d)| ≤ 24 * q * s₀ * w * |e₀|`. -/
theorem sum_cd_shiftMoveOp_weight_le {G : GridSpec} {p₀ : ℕ}
    (C : Code2DTTI G.L G.q p₀) {σ : Syndrome G.L p₀} {e₀ : PauliError G.L G.q}
    (hsyn : C.syndrome e₀ = σ) :
    (∑ cd : Fin G.s₀ × Fin G.s₀, errorWeight (shiftMoveOp C cd.1 cd.2 σ)) ≤
      24 * G.q * G.s₀ * C.maxStabDeg * errorWeight e₀ := by
  classical
  have hcard_syn : (syndromeSupport (C.syndrome e₀)).card ≤ C.maxStabDeg * errorWeight e₀ := by
    have hsub : syndromeSupport (C.syndrome e₀) ⊆
        (errorSupport e₀).biUnion fun i ↦
          Finset.univ.filter fun g : StabIdx G.L p₀ ↦ i ∈ (C.gen g).support := by
      intro g hg
      obtain ⟨i, hi, hgi⟩ := C.exists_qubit_of_syndrome_ne_zero (mem_syndromeSupport.mp hg)
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgi⟩⟩
    calc (syndromeSupport (C.syndrome e₀)).card
        ≤ ((errorSupport e₀).biUnion fun i ↦
            Finset.univ.filter fun g : StabIdx G.L p₀ ↦ i ∈ (C.gen g).support).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ errorSupport e₀,
            (Finset.univ.filter fun g : StabIdx G.L p₀ ↦ i ∈ (C.gen g).support).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ errorSupport e₀, C.maxStabDeg := Finset.sum_le_sum fun i _ ↦ C.stabDeg_le i
      _ = C.maxStabDeg * errorWeight e₀ := by simp [card_errorSupport, mul_comm]
  calc (∑ cd : Fin G.s₀ × Fin G.s₀, errorWeight (shiftMoveOp C cd.1 cd.2 σ))
      ≤ 24 * G.q * G.s₀ * (syndromeSupport σ).card := sum_cd_shiftMoveOp_weight_le_syndrome C σ
    _ ≤ 24 * G.q * G.s₀ * (C.maxStabDeg * errorWeight e₀) :=
        Nat.mul_le_mul_left _ (hsyn ▸ hcard_syn)
    _ = 24 * G.q * G.s₀ * C.maxStabDeg * errorWeight e₀ := by ring

/-! ### 3. Lemma `lem:randomshiftmovesyndrome` (`main.tex:482-511`) -/

/-- **Lemma `lem:randomshiftmovesyndrome` (`main.tex:482-486`)**:
Let `C` be a 2D TTI code with qubit-check degree bound `w = C.maxStabDeg`, let `0 < ε < 1`, and
suppose `s₀ ≥ 192 * q * w / ε`. Then for any valid syndrome `σ`, with probability at least `1/2`
over a uniformly random fine shift `(c, d) ∈ Fin s₀ × Fin s₀`, there is an operator `e'` such that
`σ̃ := σ + C.syndrome e'` has `NoBoundaryExcitations c d σ̃` and any `(1 + ε/4)`-approx `ẽ_ε`
for `σ̃` lifts to a `(1 + ε)`-approximation `ẽ_ε + e'` for `σ`. -/
theorem random_shift_move_syndrome {G : GridSpec} {p₀ : ℕ} (C : Code2DTTI G.L G.q p₀)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs₀ : ((192 * G.q * C.maxStabDeg : ℕ) : ℝ) / ε ≤ (G.s₀ : ℝ))
    {σ : Syndrome G.L p₀} (hσ : C.IsValidSyndrome σ) :
    let good : Set (Fin G.s₀ × Fin G.s₀) :=
      {cd | ∃ e' : PauliError G.L G.q,
        NoBoundaryExcitations cd.1 cd.2 (σ + C.syndrome e') ∧
        ∀ e_eps : PauliError G.L G.q,
          C.IsApproxSolution (ε / 4) (σ + C.syndrome e') e_eps →
          C.IsApproxSolution ε σ (e_eps + e')}
    (1 / 2 : ℝ) ≤
      ((uniformOfFintype (Fin G.s₀ × Fin G.s₀)).toOuterMeasure good).toReal := by
  classical
  intro good
  have : Nonempty (Fin G.s₀ × Fin G.s₀) := ⟨(⟨0, G.s₀_pos⟩, ⟨0, G.s₀_pos⟩)⟩
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hcardU : (Fintype.card (Fin G.s₀ × Fin G.s₀) : ℝ) = (G.s₀ : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  rw [hcardU]
  have hs₀_pos : (0 : ℝ) < (G.s₀ : ℝ) := by exact_mod_cast G.s₀_pos
  have hN_pos : (0 : ℝ) < (G.s₀ : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hN_pos]
  obtain ⟨e₀, hsyn₀, hmin₀⟩ := C.exists_minWeight hσ
  have hgood_of_wt : ∀ cd : Fin G.s₀ × Fin G.s₀,
      (errorWeight (shiftMoveOp C cd.1 cd.2 σ) : ℝ) ≤ (ε / 4) * (errorWeight e₀ : ℝ) →
      cd ∈ good := by
    intro cd hwt
    let e' := shiftMoveOp C cd.1 cd.2 σ
    refine ⟨e', shiftMoveOp_noBoundaryExcitations C cd.1 cd.2 σ, ?_⟩
    intro e_eps ⟨hsyn_eps, happrox_eps⟩
    refine ⟨?_, ?_⟩
    · rw [C.syndrome_add, hsyn_eps, add_assoc, syndrome_add_self, add_zero]
    · intro e he
      have hsyn_e0e' : C.syndrome (e₀ + e') = σ + C.syndrome e' := by
        rw [C.syndrome_add, hsyn₀]
      have h1 : (errorWeight e_eps : ℝ) ≤ (1 + ε / 4) * (errorWeight (e₀ + e') : ℝ) :=
        happrox_eps (e₀ + e') hsyn_e0e'
      have htri1 :
          (errorWeight (e_eps + e') : ℝ) ≤ (errorWeight e_eps : ℝ) + (errorWeight e' : ℝ) := by
        exact_mod_cast errorWeight_add_le e_eps e'
      have htri2 : (errorWeight (e₀ + e') : ℝ) ≤ (errorWeight e₀ : ℝ) + (errorWeight e' : ℝ) := by
        exact_mod_cast errorWeight_add_le e₀ e'
      have he0_le : (errorWeight e₀ : ℝ) ≤ (errorWeight e : ℝ) := by exact_mod_cast hmin₀ e he
      have he0_nn : (0 : ℝ) ≤ (errorWeight e₀ : ℝ) := Nat.cast_nonneg _
      have hsq : ε * ε ≤ 4 * ε := by nlinarith
      calc (errorWeight (e_eps + e') : ℝ)
          ≤ (errorWeight e_eps : ℝ) + (errorWeight e' : ℝ) := htri1
        _ ≤ (1 + ε / 4) * (errorWeight (e₀ + e') : ℝ) + (ε / 4) * (errorWeight e₀ : ℝ) := by
            linarith
        _ ≤ (1 + ε / 4) * ((errorWeight e₀ : ℝ) + (ε / 4) * (errorWeight e₀ : ℝ)) +
              (ε / 4) * (errorWeight e₀ : ℝ) := by nlinarith
        _ = (1 + 3 * ε / 4 + ε * ε / 16) * (errorWeight e₀ : ℝ) := by ring
        _ ≤ (1 + ε) * (errorWeight e₀ : ℝ) := by nlinarith
        _ ≤ (1 + ε) * (errorWeight e : ℝ) := by nlinarith
  by_cases he0 : errorWeight e₀ = 0
  · have hzero : e₀ = 0 := by
      funext q
      by_contra hq
      have hpos : 0 < (errorSupport e₀).card := Finset.card_pos.mpr ⟨q, (mem_errorSupport).mpr hq⟩
      rw [card_errorSupport] at hpos; omega
    have hσ0 : σ = 0 := by rw [← hsyn₀, hzero, C.syndrome_zero]
    have hall : (Finset.univ.filter (· ∈ good)) = Finset.univ := by
      ext cd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine hgood_of_wt cd ?_
      have hsupp0 : syndromeSupport (0 : Syndrome G.L p₀) = ∅ := by
        ext g; simp [mem_syndromeSupport]
      have hmv : shiftMoveOp C cd.1 cd.2 σ = 0 := by
        simp [shiftMoveOp, hσ0, hsupp0]
      simp [hmv, he0]
    rw [hall, Finset.card_univ, hcardU]
    linarith
  · have he0_pos : (0 : ℝ) < (errorWeight e₀ : ℝ) := by
      have : 0 < errorWeight e₀ := Nat.pos_of_ne_zero he0
      exact_mod_cast this
    have hsum_le : (∑ cd : Fin G.s₀ × Fin G.s₀, (errorWeight (shiftMoveOp C cd.1 cd.2 σ) : ℝ)) ≤
        (G.s₀ : ℝ) ^ 2 * (ε / 8) * (errorWeight e₀ : ℝ) := by
      have hnat : ((∑ cd : Fin G.s₀ × Fin G.s₀, errorWeight (shiftMoveOp C cd.1 cd.2 σ) : ℕ) : ℝ) ≤
          ((24 * G.q * G.s₀ * C.maxStabDeg * errorWeight e₀ : ℕ) : ℝ) := by
        exact_mod_cast sum_cd_shiftMoveOp_weight_le C hsyn₀
      rw [Nat.cast_sum] at hnat
      have hcoeff : ((24 * G.q * C.maxStabDeg : ℕ) : ℝ) ≤ (G.s₀ : ℝ) * (ε / 8) := by
        have h1 : ((192 * G.q * C.maxStabDeg : ℕ) : ℝ) ≤ (G.s₀ : ℝ) * ε :=
          (div_le_iff₀ hε0).mp hs₀
        have h192 : ((192 * G.q * C.maxStabDeg : ℕ) : ℝ) =
            8 * ((24 * G.q * C.maxStabDeg : ℕ) : ℝ) := by push_cast; ring
        linarith
      calc (∑ cd : Fin G.s₀ × Fin G.s₀, (errorWeight (shiftMoveOp C cd.1 cd.2 σ) : ℝ))
          ≤ ((24 * G.q * C.maxStabDeg : ℕ) : ℝ) * (G.s₀ : ℝ) * (errorWeight e₀ : ℝ) := by
            convert hnat using 1; push_cast; ring
        _ ≤ ((G.s₀ : ℝ) * (ε / 8)) * (G.s₀ : ℝ) * (errorWeight e₀ : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hs₀_pos)
            exact mul_le_mul_of_nonneg_right h1 (le_of_lt he0_pos)
        _ = (G.s₀ : ℝ) ^ 2 * (ε / 8) * (errorWeight e₀ : ℝ) := by ring
    let badFin := Finset.univ.filter fun cd : Fin G.s₀ × Fin G.s₀ ↦
      (ε / 4) * (errorWeight e₀ : ℝ) < (errorWeight (shiftMoveOp C cd.1 cd.2 σ) : ℝ)
    have hbad_le : (badFin.card : ℝ) * ((ε / 4) * (errorWeight e₀ : ℝ)) ≤
        (G.s₀ : ℝ) ^ 2 * (ε / 8) * (errorWeight e₀ : ℝ) := by
      calc (badFin.card : ℝ) * ((ε / 4) * (errorWeight e₀ : ℝ))
          = ∑ _cd ∈ badFin, ((ε / 4) * (errorWeight e₀ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ cd ∈ badFin, (errorWeight (shiftMoveOp C cd.1 cd.2 σ) : ℝ) :=
            Finset.sum_le_sum fun cd hcd ↦ le_of_lt (Finset.mem_filter.mp hcd).2
        _ ≤ ∑ cd : Fin G.s₀ × Fin G.s₀, (errorWeight (shiftMoveOp C cd.1 cd.2 σ) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
        _ ≤ (G.s₀ : ℝ) ^ 2 * (ε / 8) * (errorWeight e₀ : ℝ) := hsum_le
    have hbad_half : (badFin.card : ℝ) ≤ (1 / 2 : ℝ) * (G.s₀ : ℝ) ^ 2 := by
      have hpos : 0 < (ε / 4) * (errorWeight e₀ : ℝ) := by positivity
      nlinarith
    have hgood_sub : badFinᶜ ⊆ Finset.univ.filter (· ∈ good) := by
      intro cd hcd
      simp only [Finset.mem_compl, badFin, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hcd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood_of_wt cd hcd⟩
    have hcompl_card : (badFinᶜ.card : ℝ) + (badFin.card : ℝ) = (G.s₀ : ℝ) ^ 2 := by
      have hnat : badFinᶜ.card + badFin.card = Fintype.card (Fin G.s₀ × Fin G.s₀) := by
        rw [add_comm]; exact Finset.card_add_card_compl badFin
      have hR : (badFinᶜ.card : ℝ) + (badFin.card : ℝ) =
          (Fintype.card (Fin G.s₀ × Fin G.s₀) : ℝ) := by exact_mod_cast hnat
      rwa [hcardU] at hR
    have hcard_le : (badFinᶜ.card : ℝ) ≤ ((Finset.univ.filter (· ∈ good)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hgood_sub
    linarith

/-! ### 4. Fine-Shift Crossing Sum Identity for Exact `s₀`-Cancellation -/

/-- Crossing counts are subadditive under Pauli error addition. -/
theorem lineCrossings_add_le {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G)
    (e₁ e₂ : PauliError G.L G.q) :
    lineCrossings c d ℓ (e₁ + e₂) ≤ lineCrossings c d ℓ e₁ + lineCrossings c d ℓ e₂ := by
  simp only [lineCrossings_eq_card]
  have hsub : errorSupport (e₁ + e₂) ∩ siteQubits G.q (lineSites c d ℓ) ⊆
      (errorSupport e₁ ∩ siteQubits G.q (lineSites c d ℓ)) ∪
      (errorSupport e₂ ∩ siteQubits G.q (lineSites c d ℓ)) := by
    intro q hq
    rw [Finset.mem_inter] at hq
    rcases Finset.mem_union.mp (errorSupport_add_subset e₁ e₂ hq.1) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hq.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, hq.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Exact fine-shift crossing sum: averaging over all `s₀²` fine shifts `(c, d)`, each qubit of `e₀`
lies on exactly one vertical line (for `s₀` choices of `d`) and one horizontal line (for `s₀`
choices of `c`), so `∑_{c, d} ∑_ℓ lineCrossings c d ℓ e₀ = 2 * s₀ * |e₀|`. -/
theorem sum_cd_lineCrossings_eq {G : GridSpec} (e₀ : PauliError G.L G.q) :
    (∑ cd : Fin G.s₀ × Fin G.s₀, ∑ ℓ : GridLine G, lineCrossings cd.1 cd.2 ℓ e₀) =
      2 * G.s₀ * errorWeight e₀ := by
  classical
  have hL : G.L = G.numLines * G.s₀ := by rw [G.L_eq, GridSpec.numLines_eq, mul_comm]
  have h1d_uniq : ∀ x : ZMod G.L,
      (∑ c : Fin G.s₀, ∑ idx : Fin G.numLines,
        if ((idx.val * G.s₀ + c.val : ℕ) : ZMod G.L) = x then (1 : ℕ) else 0) = 1 := by
    intro x
    let c₀ : Fin G.s₀ := ⟨x.val % G.s₀, Nat.mod_lt _ G.s₀_pos⟩
    let idx₀ : Fin G.numLines :=
      ⟨x.val / G.s₀, (Nat.div_lt_iff_lt_mul G.s₀_pos).mpr (hL ▸ x.val_lt)⟩
    have huniq : ∀ (c : Fin G.s₀) (idx : Fin G.numLines),
        ((idx.val * G.s₀ + c.val : ℕ) : ZMod G.L) = x ↔ c = c₀ ∧ idx = idx₀ := by
      intro c idx
      constructor
      · intro heq
        have hlt : idx.val * G.s₀ + c.val < G.L := by
          rw [hL]
          have hi := idx.isLt; have hc := c.isLt
          have h1 : (idx.val + 1) * G.s₀ ≤ G.numLines * G.s₀ := Nat.mul_le_mul_right _ hi
          have h2 : (idx.val + 1) * G.s₀ = idx.val * G.s₀ + G.s₀ := by ring
          omega
        have hval : idx.val * G.s₀ + c.val = x.val := by
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at this
        refine ⟨Fin.ext ?_, Fin.ext ?_⟩
        · dsimp only [c₀]
          rw [← hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
        · dsimp only [idx₀]
          rw [← hval, mul_comm idx.val G.s₀, Nat.mul_add_div G.s₀_pos, Nat.div_eq_of_lt c.isLt,
            add_zero]
      · rintro ⟨rfl, rfl⟩
        have hdm : idx₀.val * G.s₀ + c₀.val = x.val := by
          dsimp only [idx₀, c₀]; rw [mul_comm]; exact Nat.div_add_mod x.val G.s₀
        rw [hdm, ZMod.natCast_zmod_val]
    rw [Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single idx₀]
      · simp only [(huniq c₀ idx₀).mpr ⟨rfl, rfl⟩, ↓reduceIte]
      · intro idx _ hne
        have hnotx : ¬ ((idx.val * G.s₀ + c₀.val : ℕ) : ZMod G.L) = x := fun h ↦
          hne ((huniq c₀ idx).mp h).2
        simp only [hnotx, ↓reduceIte]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro c _ hne
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      have hnotx : ¬ ((idx.val * G.s₀ + c.val : ℕ) : ZMod G.L) = x := fun h ↦
        hne ((huniq c idx).mp h).1
      simp only [hnotx, ↓reduceIte]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hcard_as_sum : ∀ (c d : Fin G.s₀) (ℓ : GridLine G),
      lineCrossings c d ℓ e₀ =
        ∑ q ∈ errorSupport e₀, if q.1 ∈ lineSites c d ℓ then 1 else 0 := by
    intro c d ℓ
    rw [lineCrossings_eq_card]
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).symm
    ext q
    simp [Finset.mem_inter, mem_siteQubits]
  have hsplit_ℓ : ∀ (c d : Fin G.s₀) (v : Site G.L),
      (∑ ℓ : GridLine G, if v ∈ lineSites c d ℓ then (1 : ℕ) else 0) =
      (∑ idx : Fin G.numLines,
        if ((idx.val * G.s₀ + c.val : ℕ) : ZMod G.L) = v.1 then 1 else 0) +
      (∑ idx : Fin G.numLines,
        if ((idx.val * G.s₀ + d.val : ℕ) : ZMod G.L) = v.2 then 1 else 0) := by
    intro c d v
    let eGL : GridLine G ≃ Orientation × Fin G.numLines :=
      { toFun := fun ℓ ↦ (ℓ.orient, ℓ.idx)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv eGL (fun ℓ ↦ if v ∈ lineSites c d ℓ then (1 : ℕ) else 0)
      (fun p ↦ if v ∈ lineSites c d ⟨p.1, p.2⟩ then (1 : ℕ) else 0) (fun ⟨_, _⟩ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hOrient : (Finset.univ : Finset Orientation) = {.vert, .horiz} := by
      ext o; cases o <;> simp
    rw [hOrient, Finset.sum_pair (by decide : Orientation.vert ≠ Orientation.horiz)]
    congr 1
    · refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hc : lineCoord c d ⟨.vert, idx⟩ = ((idx.val * G.s₀ + c.val : ℕ) : ZMod G.L) := rfl
      simp only [mem_lineSites, hc, eq_comm]
    · refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hd : lineCoord c d ⟨.horiz, idx⟩ = ((idx.val * G.s₀ + d.val : ℕ) : ZMod G.L) := rfl
      simp only [mem_lineSites, hd, eq_comm]
  have hper_q : ∀ q : Qubit G.L G.q,
      (∑ cd : Fin G.s₀ × Fin G.s₀, ∑ ℓ : GridLine G,
        if q.1 ∈ lineSites cd.1 cd.2 ℓ then (1 : ℕ) else 0) = 2 * G.s₀ := by
    intro q
    simp_rw [hsplit_ℓ]
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hV : (∑ c : Fin G.s₀, ∑ _d : Fin G.s₀,
        ∑ idx : Fin G.numLines,
          if ((idx.val * G.s₀ + c.val : ℕ) : ZMod G.L) = q.1.1 then (1 : ℕ) else 0) = G.s₀ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, h1d_uniq q.1.1, mul_one]
    have hH : (∑ _c : Fin G.s₀, ∑ d : Fin G.s₀,
        ∑ idx : Fin G.numLines,
          if ((idx.val * G.s₀ + d.val : ℕ) : ZMod G.L) = q.1.2 then (1 : ℕ) else 0) = G.s₀ := by
      simp only [h1d_uniq q.1.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    rw [hV, hH]; ring
  calc (∑ cd : Fin G.s₀ × Fin G.s₀, ∑ ℓ : GridLine G, lineCrossings cd.1 cd.2 ℓ e₀)
      = ∑ cd : Fin G.s₀ × Fin G.s₀, ∑ ℓ : GridLine G,
          ∑ q ∈ errorSupport e₀, if q.1 ∈ lineSites cd.1 cd.2 ℓ then 1 else 0 := by
        simp_rw [hcard_as_sum]
    _ = ∑ cd : Fin G.s₀ × Fin G.s₀, ∑ q ∈ errorSupport e₀, ∑ ℓ : GridLine G,
          if q.1 ∈ lineSites cd.1 cd.2 ℓ then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ q ∈ errorSupport e₀, ∑ cd : Fin G.s₀ × Fin G.s₀, ∑ ℓ : GridLine G,
          if q.1 ∈ lineSites cd.1 cd.2 ℓ then 1 else 0 := Finset.sum_comm
    _ = ∑ _q ∈ errorSupport e₀, (2 * G.s₀) := Finset.sum_congr rfl fun q _ ↦ hper_q q
    _ = 2 * G.s₀ * errorWeight e₀ := by simp [card_errorSupport, mul_comm]

end Papers.arxiv_2606_18145
