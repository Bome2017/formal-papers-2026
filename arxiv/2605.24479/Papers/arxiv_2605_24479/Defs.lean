/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance

import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh

/-!
# Weighted Cycle Networks, Single-Chord Updates, Kirchhoff Index, and Resistance Discrepancy

Foundational carriers, matrix-spectral invariants, Kirchhoff-index and network-coherence
functionals, and resistance-arclength discrepancy measures for single-chord augmentation of
weighted cycle networks, formalizing the definitions and structural identities of Jiarong Deng,
Liu Chang, and Quanshun Yang, *Single-Chord Augmentation of Weighted Cycles for Algebraic
Connectivity and Network Coherence*.

## Main declarations (in `Papers.«arxiv-2605.24479»`)

- **Weighted cycle resistor networks**: `weightedCycleNetwork`, `fin_succ_ne_self`,
  `fin_eq_succ_not_symm`, `weightedCycleNetwork_conductance_succ`,
  `weightedCycleNetwork_conductance_pred`, `weightedCycleNetwork_supportGraph`,
  `weightedCycleNetwork_connected`, `weightedCycleNetwork_dotProduct_laplacianMatrix`,
  `weightedCycleNetwork_rank`.
- **Single-chord augmentation & admissible chords**: `chordNetwork`, `chordLaplacian`,
  `chordLaplacian_symm_endpoints`, `dotProduct_chordLaplacian_mulVec`,
  `isHermitian_chordLaplacian`, `posSemidef_chordLaplacian`, `chordLaplacian_mulVec_one`,
  `chordLaplacian_mono`, `laplacianMatrix_add_chordNetwork`, `connected_add_chordNetwork`,
  `admissibleChords`, `mem_admissibleChords_iff`, `mem_admissibleChords_mk_iff`,
  `admissibleChords_nonempty`, `mem_admissibleChords_dist_iff`.
- **Spectral, effective-resistance, Kirchhoff-index & coherence invariants**: `eigInc`, `algConn`,
  `spectralGap`, `deltaGain`, `deltaGainSym2`, `effRes`, `effRes_eq_entry`,
  `effRes_eq_mpEffectiveResistance`, `effRes_eq_effectiveResistance`, `kirchhoffIndex`,
  `kirchhoffIndex_eq_half_sum`, `kirchhoffIndex_eq_card_mul_trace`, `kirchhoffGain`,
  `kirchhoffGainSym2`, `networkCoherence`, `networkCoherence_eq_trace`.
- **Directed arc resistance, prefix arclength & discrepancy parameters**: `edgeRes`, `totalRes`,
  `meanRes`, `maxEdgeRes`, `directedArcRes`, `arcResA`, `arcResB`, `directedArcRes_add_symm`,
  `directedArcRes_pos_of_ne`, `prefixRes`, `normPrefixRes`, `prefixRes_strictMono`,
  `prefixRes_n_eq_totalRes`, `prefixRes_add_n`, `directedArcRes_eq_sub_prefixRes`, `cycleResDist`,
  `cycleResDist_eq_min_directedArcRes`, `abs_cycleResDist_sub_half_eq`, `lStepRes`, `discrepancyD`,
  `relDiscrepancy`, `maxEdgeRatio`, `discParam`, `abs_lStepRes_sub_le_discrepancyD`,
  `abs_normPrefixRes_sub_le_relDiscrepancy`, `nearAntipodalChords`, `IsBoundedConductance`,
  `IsNativeChordScale`, `one_div_le_of_isNativeChordScale`.

## Source correspondence

Corresponds to `Manuscript_0521.tex`:
- Section 2 (`\label{sec:prelim}`, `\eqref{eq:rr_lambda1}`, `\eqref{eq:coherence_trace}`,
  `\label{def:resistance}`, `\eqref{eq:resistance_def}`, `\eqref{eq:Kf_trace}`,
  `\eqref{eq:chord_update}`, `\eqref{eq:feasible_chord_set}`, `\eqref{eq:delta_pq_def}`,
  `\eqref{eq:interlacing_ceiling_problem}`, `\eqref{eq:I_pq_def}`): `weightedCycleNetwork`,
  `chordNetwork`, `chordLaplacian`, `admissibleChords`, `eigInc`, `algConn`, `spectralGap`,
  `deltaGain`, `effRes`, `kirchhoffIndex`, `kirchhoffIndex_eq_card_mul_trace`, `kirchhoffGain`,
  `networkCoherence`, `networkCoherence_eq_trace`.
- Section 3.1 (`\label{sec:resistance}`, `\eqref{eq:directed_arc_resistance}`,
  `\eqref{eq:Apq_Bpq_def}`): `edgeRes`, `totalRes`, `directedArcRes`, `arcResA`, `arcResB`,
  `directedArcRes_add_symm`.
- Section 4.3 (`\label{subsec:deterministic_discrepancy}`, `\label{ass:deterministic}`,
  `\eqref{eq:det_kappa_bounds}`, `\eqref{eq:w_native_scale}`, `\eqref{eq:def_D}`,
  `\eqref{eq:node_discrepancy}`): `meanRes`, `maxEdgeRes`, `prefixRes`, `normPrefixRes`,
  `cycleResDist`, `lStepRes`, `discrepancyD`, `relDiscrepancy`, `maxEdgeRatio`, `discParam`,
  `abs_normPrefixRes_sub_le_relDiscrepancy`, `nearAntipodalChords`, `IsBoundedConductance`,
  `IsNativeChordScale`, `one_div_le_of_isNativeChordScale`.
-/

@[expose] public section

open ElectricalNetwork
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2605_24479

/-! ### 1. Weighted Cycle Resistor Networks -/

section WeightedCycle

variable {n : ℕ}

/-- On `Fin n` with `3 ≤ n`, `u + 1 ≠ u` for every vertex `u`. -/
theorem fin_succ_ne_self [NeZero n] (hn : 3 ≤ n) (u : Fin n) : u + 1 ≠ u := fun h ↦ by
  have hv := congrArg Fin.val (show (1 : Fin n) = 0 by simpa using congrArg (· - u) h)
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- On `Fin n` with `3 ≤ n`, `v = u + 1` and `u = v + 1` cannot hold simultaneously. -/
theorem fin_eq_succ_not_symm [NeZero n] (hn : 3 ≤ n) {u v : Fin n} (huv : v = u + 1) :
    u ≠ v + 1 := fun hvu ↦ by
  have h2 : (1 + 1 : Fin n) = 0 :=
    add_left_cancel (a := u) (by rw [← add_assoc, ← huv, ← hvu, add_zero])
  have hv := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n)] at hv; omega

/-- The weighted cycle resistor network on `Fin n` (`3 ≤ n`) with positive conductances `c i`
along the undirected edges `{i, i + 1}` (taken modulo `n`). -/
def weightedCycleNetwork (hn : 3 ≤ n) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    ResistorNetwork (Fin n) :=
  let _ : NeZero n := ⟨by omega⟩
  { conductance u v := if v = u + 1 then c u else if u = v + 1 then c v else 0
    conductance_nonneg u v := by split_ifs <;> [exact (hc u).le; exact (hc v).le; exact le_rfl]
    conductance_symm u v := by
      split_ifs with h1 h2
      · exact absurd h2 (fin_eq_succ_not_symm hn h1)
      all_goals rfl
    conductance_self u := by simp [(fin_succ_ne_self hn u).symm] }
theorem weightedCycleNetwork_conductance [NeZero n] (hn : 3 ≤ n) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (u v : Fin n) :
    (weightedCycleNetwork hn c hc).conductance u v =
      if v = u + 1 then c u else if u = v + 1 then c v else 0 := rfl

/-- Conductance of `weightedCycleNetwork` on the forward cycle edge `(u, u + 1)`. -/
@[simp, grind =]
theorem weightedCycleNetwork_conductance_succ [NeZero n] (hn : 3 ≤ n) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (u : Fin n) :
    (weightedCycleNetwork hn c hc).conductance u (u + 1) = c u := by
  simp [weightedCycleNetwork_conductance]

/-- Conductance of `weightedCycleNetwork` on the backward cycle edge `(u, u - 1)`. -/
@[simp, grind =]
theorem weightedCycleNetwork_conductance_pred [NeZero n] (hn : 3 ≤ n) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (u : Fin n) :
    (weightedCycleNetwork hn c hc).conductance u (u - 1) = c (u - 1) := by
  have h1 : u = u - 1 + 1 := (sub_add_cancel u 1).symm
  have h2 : u - 1 ≠ u + 1 := fun heq ↦ fin_eq_succ_not_symm hn h1 heq
  rw [weightedCycleNetwork_conductance]; split_ifs with ha <;> [exact absurd ha h2; rfl]

/-- Support simple graph of `weightedCycleNetwork` coincides with `SimpleGraph.cycleGraph n`. -/
@[simp, grind =]
theorem weightedCycleNetwork_supportGraph (hn : 3 ≤ n) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    (weightedCycleNetwork hn c hc).supportGraph = SimpleGraph.cycleGraph n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  ext u v
  rw [ResistorNetwork.supportGraph_adj, weightedCycleNetwork_conductance,
    SimpleGraph.cycleGraph_adj]
  split_ifs with h1 h2
  · exact iff_of_true (hc u) (Or.inr (sub_eq_iff_eq_add'.mpr h1))
  · exact iff_of_true (hc v) (Or.inl (sub_eq_iff_eq_add'.mpr h2))
  · exact iff_of_false (lt_irrefl 0) fun h ↦
      h.elim (fun ha ↦ h2 (sub_eq_iff_eq_add'.mp ha)) (fun hb ↦ h1 (sub_eq_iff_eq_add'.mp hb))

/-- Every `weightedCycleNetwork` (`3 ≤ n`) is connected. -/
theorem weightedCycleNetwork_connected (hn : 3 ≤ n) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    (weightedCycleNetwork hn c hc).Connected := by
  rw [ResistorNetwork.connected_iff]
  have _ : NeZero n := ⟨by omega⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let G := (weightedCycleNetwork hn c hc).supportGraph
  have hstep : ∀ u : Fin n, G.Reachable u (u + 1) := fun u ↦ by
    refine ⟨SimpleGraph.Walk.cons ?_ SimpleGraph.Walk.nil⟩
    dsimp only [G]
    rw [ResistorNetwork.supportGraph_adj, weightedCycleNetwork_conductance_succ]
    exact hc u
  have h0 : ∀ k (hk : k < n), G.Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have heq : (⟨k, by omega⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
        dsimp only
        rw [Nat.mod_eq_of_lt hk]
      exact (ih (by omega)).trans (by rw [← heq]; exact hstep ⟨k, by omega⟩)
  exact SimpleGraph.Connected.mk fun u v ↦
    (h0 u.val u.isLt).symm.trans (h0 v.val v.isLt)

/-- Quadratic form of the weighted-cycle Laplacian:
`xᵀ L x = ∑ i : Fin n, c i * (x i - x (i + 1)) ^ 2`. -/
theorem weightedCycleNetwork_dotProduct_laplacianMatrix [NeZero n] (hn : 3 ≤ n)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (x : Fin n → ℝ) :
    x ⬝ᵥ (weightedCycleNetwork hn c hc).laplacianMatrix.mulVec x =
      ∑ i : Fin n, c i * (x i - x (i + 1)) ^ 2 := by
  rw [ResistorNetwork.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq]
  have hinner : ∀ u : Fin n,
      ∑ v : Fin n, (weightedCycleNetwork hn c hc).conductance u v * (x u - x v) ^ 2 =
        c u * (x u - x (u + 1)) ^ 2 + c (u - 1) * (x u - x (u - 1)) ^ 2 := fun u ↦ by
    have hne : u + 1 ≠ u - 1 := fun heq ↦
      fin_eq_succ_not_symm hn (sub_add_cancel u 1).symm heq.symm
    have hzero : ∀ v : Fin n, v ∉ ({u + 1, u - 1} : Finset (Fin n)) →
        (weightedCycleNetwork hn c hc).conductance u v * (x u - x v) ^ 2 = 0 := fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      have hv2 : u ≠ v + 1 := by rintro rfl; exact hv.2 (add_sub_cancel_right v 1).symm
      simp only [weightedCycleNetwork_conductance, hv.1, hv2, ↓reduceIte, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ {u + 1, u - 1}) (fun v _ hv ↦ hzero v hv),
      Finset.sum_pair hne, weightedCycleNetwork_conductance_succ,
      weightedCycleNetwork_conductance_pred]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hshift : ∑ u : Fin n, c (u - 1) * (x u - x (u - 1)) ^ 2 =
      ∑ i : Fin n, c i * (x i - x (i + 1)) ^ 2 :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _ _ fun u ↦ by
      simp only [Equiv.subRight_apply, sub_add_cancel]; ring
  rw [hshift]; ring

/-- The Laplacian matrix of a connected weighted cycle on `n ≥ 3` vertices has rank `n - 1`. -/
theorem weightedCycleNetwork_rank (hn : 3 ≤ n) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    (weightedCycleNetwork hn c hc).laplacianMatrix.rank = n - 1 := by
  rw [ResistorNetwork.rank_laplacianMatrix_of_connected (weightedCycleNetwork_connected hn c hc),
    Fintype.card_fin]

end WeightedCycle

/-! ### 2. Single-Chord Augmentation and Admissible Chords -/

section ChordAugmentation

variable {n : ℕ}

/-- Resistor network on `Fin n` consisting of a single undirected chord of conductance `w ≥ 0`
between `p` and `q` (vanishing when `p = q`). -/
def chordNetwork (p q : Fin n) (w : ℝ) (hw : 0 ≤ w) : ResistorNetwork (Fin n) where
  conductance u v := if p ≠ q ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) then w else 0
  conductance_nonneg _ _ := by split_ifs <;> [exact hw; exact le_rfl]
  conductance_symm u v := by
    by_cases hpq : p = q <;> [simp [hpq]; skip]
    simp only [ne_eq, hpq, not_false_eq_true, true_and]; exact if_congr (by tauto) rfl rfl
  conductance_self u := by
    have hfalse : ¬ (p ≠ q ∧ ((u = p ∧ u = q) ∨ (u = q ∧ u = p))) := by
      rintro ⟨hpq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact hpq rfl
    simp [hfalse]
theorem chordNetwork_def (p q : Fin n) (w : ℝ) (hw : 0 ≤ w) :
    (chordNetwork p q w hw).conductance =
      fun u v ↦ if p ≠ q ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) then w else 0 := rfl
@[simp, grind =]
theorem chordNetwork_conductance (p q : Fin n) (w : ℝ) (hw : 0 ≤ w) (u v : Fin n) :
    (chordNetwork p q w hw).conductance u v =
      if p ≠ q ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) then w else 0 := rfl

/-- Rank-one Laplacian update `L + w • (e_p - e_q)(e_p - e_q)ᵀ` induced by adding a chord of
conductance `w` between vertices `p` and `q`. -/
def chordLaplacian (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := L + w • rankOnePair p q
theorem chordLaplacian_def (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) :
    chordLaplacian L p q w = L + w • rankOnePair p q := rfl
@[simp, grind =]
theorem chordLaplacian_zero (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    chordLaplacian L p q 0 = L := by simp [chordLaplacian_def]
@[simp, grind =]
theorem chordLaplacian_self (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) (w : ℝ) :
    chordLaplacian L p p w = L := by simp [chordLaplacian_def]

/-- `chordLaplacian` is symmetric in the chord endpoints `p` and `q`. -/
theorem chordLaplacian_symm_endpoints (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) :
    chordLaplacian L p q w = chordLaplacian L q p w := by
  rw [chordLaplacian_def, chordLaplacian_def, rankOnePair_symm]

/-- Quadratic form of `chordLaplacian`: `xᵀ L_{p, q}(w) x = xᵀ L x + w * (x p - x q) ^ 2`. -/
theorem dotProduct_chordLaplacian_mulVec (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n)
    (w : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (chordLaplacian L p q w).mulVec x = x ⬝ᵥ L.mulVec x + w * (x p - x q) ^ 2 := by
  rw [chordLaplacian_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_rankOnePair_mulVec]

/-- Adding a real-weighted chord preserves Hermiticity of `L`. -/
theorem isHermitian_chordLaplacian {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (p q : Fin n) (w : ℝ) : (chordLaplacian L p q w).IsHermitian := by
  rw [chordLaplacian_def]; refine hL.add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (isHermitian_rankOnePair p q).eq]

/-- Adding a nonnegative-conductance chord preserves positive semidefiniteness of `L`. -/
theorem posSemidef_chordLaplacian {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef)
    (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) : (chordLaplacian L p q w).PosSemidef := by
  rw [chordLaplacian_def]; exact hL.add ((posSemidef_rankOnePair p q).smul hw)

/-- If `L` annihilates the all-ones vector, so does `chordLaplacian L p q w`. -/
theorem chordLaplacian_mulVec_one {L : Matrix (Fin n) (Fin n) ℝ} (hone : L *ᵥ 1 = 0)
    (p q : Fin n) (w : ℝ) : chordLaplacian L p q w *ᵥ 1 = 0 := by
  rw [chordLaplacian_def, Matrix.add_mulVec, hone, zero_add, Matrix.smul_mulVec]
  have hr : (rankOnePair p q).mulVec 1 = 0 := by
    rw [rankOnePair_eq_vecMulVec_unitDemand]; ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum, sum_unitDemand]
  rw [hr, smul_zero]

/-- Loewner monotonicity of `chordLaplacian L p q w` in the chord conductance `w`. -/
theorem chordLaplacian_mono (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n)
    {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) : chordLaplacian L p q w₁ ≤ chordLaplacian L p q w₂ := by
  rw [Matrix.le_iff, chordLaplacian_def, chordLaplacian_def, add_sub_add_left_eq_sub, ← sub_smul]
  exact (posSemidef_rankOnePair p q).smul (sub_nonneg.mpr hw)

/-- The Laplacian matrix of `chordNetwork p q w hw` equals `w • rankOnePair p q`. -/
@[simp, grind =]
theorem laplacianMatrix_chordNetwork (p q : Fin n) (w : ℝ) (hw : 0 ≤ w) :
    (chordNetwork p q w hw).laplacianMatrix = w • rankOnePair p q := by
  rw [ResistorNetwork.laplacianMatrix_eq_sum_sym2]
  by_cases hpq : p = q
  · subst hpq; rw [rankOnePair_self, smul_zero]
    exact Finset.sum_eq_zero fun e _ ↦ by induction e using Sym2.ind with | _ u v => simp
  · rw [Finset.sum_eq_single s(p, q)]
    · simp [hpq]
    · intro e _ he; induction e using Sym2.ind with | _ u v =>
      have hnot : ¬ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact he rfl; exact he Sym2.eq_swap]
      simp [hnot]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Adding `chordNetwork p q w hw` in parallel updates the Laplacian via `chordLaplacian`. -/
@[simp, grind =]
theorem laplacianMatrix_add_chordNetwork (N : ResistorNetwork (Fin n)) (p q : Fin n)
    (w : ℝ) (hw : 0 ≤ w) :
    (N.add (chordNetwork p q w hw)).laplacianMatrix = chordLaplacian N.laplacianMatrix p q w := by
  rw [ResistorNetwork.laplacianMatrix_add, laplacianMatrix_chordNetwork, chordLaplacian_def]

/-- Parallel addition of a chord preserves network connectivity. -/
theorem connected_add_chordNetwork {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) (w : ℝ) (hw : 0 ≤ w) : (N.add (chordNetwork p q w hw)).Connected := by
  rw [ResistorNetwork.connected_iff] at hconn ⊢
  have hle : N.supportGraph ≤ (N.add (chordNetwork p q w hw)).supportGraph := fun u v huv ↦ by
    rw [ResistorNetwork.supportGraph_adj, ResistorNetwork.add_conductance]
    exact add_pos_of_pos_of_nonneg huv ((chordNetwork p q w hw).conductance_nonneg u v)
  have _ : Nonempty (Fin n) := hconn.nonempty
  exact SimpleGraph.Connected.mk fun u v ↦ (hconn.preconnected u v).mono hle

/-- Set of admissible chords `ℰ_ch` on an `n`-vertex cycle: unordered pairs of distinct vertices
that are nonadjacent in `SimpleGraph.cycleGraph n`. -/
noncomputable def admissibleChords (n : ℕ) : Finset (Sym2 (Fin n)) :=
  let P : Sym2 (Fin n) → Prop :=
    Sym2.lift ⟨fun p q : Fin n ↦ p ≠ q ∧ ¬ (SimpleGraph.cycleGraph n).Adj p q,
      fun p q ↦ by simp only [ne_eq, eq_comm, SimpleGraph.adj_comm]⟩
  let _ := Classical.decPred P
  Finset.univ.filter P
theorem admissibleChords_def (n : ℕ) :
    admissibleChords n =
      let P : Sym2 (Fin n) → Prop :=
        Sym2.lift ⟨fun p q : Fin n ↦ p ≠ q ∧ ¬ (SimpleGraph.cycleGraph n).Adj p q,
          fun p q ↦ by simp only [ne_eq, eq_comm, SimpleGraph.adj_comm]⟩
      let _ := Classical.decPred P
      Finset.univ.filter P := rfl
@[simp, grind =]
theorem mem_admissibleChords_mk_iff {p q : Fin n} :
    s(p, q) ∈ admissibleChords n ↔ p ≠ q ∧ ¬ (SimpleGraph.cycleGraph n).Adj p q := by
  simp [admissibleChords_def]

/-- Characterization of `admissibleChords n` via strictly ordered nonadjacent endpoint pairs. -/
theorem mem_admissibleChords_iff {e : Sym2 (Fin n)} :
    e ∈ admissibleChords n ↔
      ∃ p q : Fin n, p < q ∧ ¬ (SimpleGraph.cycleGraph n).Adj p q ∧ e = s(p, q) := by
  induction e using Sym2.ind with | _ u v =>
  rw [mem_admissibleChords_mk_iff]; refine ⟨fun ⟨huv, hnadj⟩ ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨u, v, hlt, hnadj, rfl⟩
    · exact ⟨v, u, hgt, fun ha ↦ hnadj (SimpleGraph.adj_symm _ ha), Sym2.eq_swap⟩
  · rintro ⟨p, q, hpq, hnadj, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ne_of_lt hpq, hnadj⟩
    · exact ⟨(ne_of_lt hpq).symm, fun ha ↦ hnadj (SimpleGraph.adj_symm _ ha)⟩

/-- On any cycle with `4 ≤ n` vertices, the admissible chord set is nonempty. -/
theorem admissibleChords_nonempty (hn : 4 ≤ n) : (admissibleChords n).Nonempty := by
  let p : Fin n := ⟨0, by omega⟩; let q : Fin n := ⟨2, by omega⟩
  have hp : p.val = 0 := rfl; have hq : q.val = 2 := rfl
  refine ⟨s(p, q), mem_admissibleChords_mk_iff.mpr ⟨by simp [p, q, Fin.ext_iff], ?_⟩⟩
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : (p - q).val = n - 2 := by
    rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def, hp, hq]), hp, hq]; omega
  have h2 : (q - p).val = 2 := by rw [Fin.sub_val_of_le (by simp [Fin.le_def, hp, hq]), hp, hq]
  rw [h1, h2]; omega

/-- Cyclic graph-distance characterization of `admissibleChords n`: an unordered pair `s(p, q)` is
an admissible chord if and only if `2 ≤ min |p - q| (n - |p - q|)`. -/
theorem mem_admissibleChords_dist_iff (p q : Fin n) :
    s(p, q) ∈ admissibleChords n ↔
      2 ≤ min (Int.natAbs ((p : ℤ) - q)) (n - Int.natAbs ((p : ℤ) - q)) := by
  rw [mem_admissibleChords_mk_iff]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp only [ne_eq, hpq, not_false_eq_true, true_and, SimpleGraph.cycleGraph_adj', not_or]
    have hp := p.isLt; have hq := q.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
    · have habs : Int.natAbs ((p : ℤ) - q) = q.val - p.val := by omega
      have hsub1 : (p - q).val = n - (q.val - p.val) := by
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]; omega
      rw [habs, hsub1, Fin.sub_val_of_le (Fin.le_def.mpr hlt.le), le_min_iff]; omega
    · have habs : Int.natAbs ((p : ℤ) - q) = p.val - q.val := by omega
      have hsub2 : (q - p).val = n - (p.val - q.val) := by
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hgt)]; omega
      rw [habs, Fin.sub_val_of_le (Fin.le_def.mpr hgt.le), hsub2, le_min_iff]; omega

end ChordAugmentation

/-! ### 3. Spectral, Effective-Resistance, Kirchhoff-Index, and Coherence Invariants -/

section SpectralAndKirchhoff

variable {n : ℕ}

/-- Ascending `k`-th eigenvalue (`0`-indexed) of a real `n × n` matrix `L`, equal to
`hL.eigenvaluesInc ⟨k, ...⟩` when `L` is Hermitian and `k < n`, and `0` otherwise. -/
noncomputable def eigInc (L : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  if h : L.IsHermitian ∧ k < n then
    h.1.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact h.2⟩
  else 0
theorem eigInc_def (L : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    eigInc L k =
      if h : L.IsHermitian ∧ k < n then
        h.1.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact h.2⟩
      else 0 := rfl
theorem eigInc_eq_eigenvaluesInc {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    {k : ℕ} (hk : k < n) :
    eigInc L k = hL.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ := by
  simp only [eigInc_def, hL, hk, and_self, ↓reduceDIte]

@[simp, grind =]
theorem eigInc_eq_eigenvaluesInc_of_isSymm {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsSymm)
    {k : ℕ} (hk : k < n) :
    eigInc L k = (Matrix.isHermitian_iff_isSymm.mpr hL).eigenvaluesInc
      ⟨k, by rw [Fintype.card_fin]; exact hk⟩ :=
  eigInc_eq_eigenvaluesInc (Matrix.isHermitian_iff_isSymm.mpr hL) hk

/-- Out-of-range indices `n ≤ k` evaluate `eigInc L k` to `0`. -/
theorem eigInc_of_ge (L : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : n ≤ k) : eigInc L k = 0 := by
  simp [eigInc_def, show ¬ k < n by omega]

/-- Monotonicity of `eigInc L` across valid spectral indices `j ≤ k < n` for Hermitian `L`. -/
theorem eigInc_mono {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    {j k : ℕ} (hjk : j ≤ k) (hk : k < n) : eigInc L j ≤ eigInc L k := by
  rw [eigInc_eq_eigenvaluesInc hL (lt_of_le_of_lt hjk hk), eigInc_eq_eigenvaluesInc hL hk]
  exact hL.eigenvaluesInc_mono (Fin.le_def.mpr hjk)

/-- Every `eigInc L k` is nonnegative when `L` is positive semidefinite. -/
theorem eigInc_nonneg {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) (k : ℕ) :
    0 ≤ eigInc L k := by
  by_cases hk : k < n
  · rw [eigInc_eq_eigenvaluesInc hL.isHermitian hk]; exact hL.eigenvaluesInc_nonneg _
  · rw [eigInc_of_ge L (by omega)]

/-- If `0 < n`, `L` is positive semidefinite, and `L *ᵥ 1 = 0`, then `eigInc L 0 = 0`. -/
theorem eigInc_zero_of_mulVec_one (hn : 0 < n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) (hone : L *ᵥ 1 = 0) : eigInc L 0 = 0 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ (eigInc_nonneg hL 0)
  rw [eigInc_eq_eigenvaluesInc hL.isHermitian hn]
  have hle := hL.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient
    (show (1 : Fin n → ℝ) ≠ 0 from fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hn⟩))
  rwa [Matrix.rayleighQuotient_def, hone, dotProduct_zero, zero_div] at hle

/-- Algebraic connectivity `λ₁(L) = eigInc L 1` of an `n × n` Laplacian matrix `L`. -/
noncomputable def algConn (L : Matrix (Fin n) (Fin n) ℝ) : ℝ := eigInc L 1
theorem algConn_def (L : Matrix (Fin n) (Fin n) ℝ) : algConn L = eigInc L 1 := rfl
/-- Algebraic connectivity of a positive semidefinite matrix is nonnegative. -/
theorem algConn_nonneg {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) : 0 ≤ algConn L :=
  eigInc_nonneg hL 1

/-- Interlacing spectral ceiling `γ(L) = λ₂(L) - λ₁(L)`. -/
noncomputable def spectralGap (L : Matrix (Fin n) (Fin n) ℝ) : ℝ := eigInc L 2 - eigInc L 1
theorem spectralGap_def (L : Matrix (Fin n) (Fin n) ℝ) :
    spectralGap L = eigInc L 2 - eigInc L 1 := rfl
/-- For any Hermitian matrix of order `3 ≤ n`, `0 ≤ spectralGap L`. -/
theorem spectralGap_nonneg (hn : 3 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian) :
    0 ≤ spectralGap L := by
  rw [spectralGap_def, sub_nonneg]; exact eigInc_mono hL (by omega) (by omega)

/-- Algebraic-connectivity gain `Δ_{p, q}(w) = λ₁(L_{p, q}(w)) - λ₁(L)` of adding a chord. -/
noncomputable def deltaGain (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) : ℝ :=
  algConn (chordLaplacian L p q w) - algConn L
theorem deltaGain_def (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) :
    deltaGain L p q w = algConn (chordLaplacian L p q w) - algConn L := rfl
@[simp, grind =]
theorem deltaGain_zero (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) : deltaGain L p q 0 = 0 := by
  simp [deltaGain_def]
@[simp, grind =]
theorem deltaGain_self (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) (w : ℝ) :
    deltaGain L p p w = 0 := by simp [deltaGain_def]
/-- `deltaGain` is symmetric in the chord endpoints `p` and `q`. -/
theorem deltaGain_symm (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) :
    deltaGain L p q w = deltaGain L q p w := by
  rw [deltaGain_def, deltaGain_def, chordLaplacian_symm_endpoints]

/-- Lift of `deltaGain L · · w` to unordered vertex pairs `Sym2 (Fin n)`. -/
noncomputable def deltaGainSym2 (L : Matrix (Fin n) (Fin n) ℝ) (w : ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun p q ↦ deltaGain L p q w, fun p q ↦ deltaGain_symm L p q w⟩
theorem deltaGainSym2_def (L : Matrix (Fin n) (Fin n) ℝ) (w : ℝ) (e : Sym2 (Fin n)) :
    deltaGainSym2 L w e =
      Sym2.lift ⟨fun p q ↦ deltaGain L p q w, fun p q ↦ deltaGain_symm L p q w⟩ e := rfl
@[simp, grind =]
theorem deltaGainSym2_mk (L : Matrix (Fin n) (Fin n) ℝ) (w : ℝ) (p q : Fin n) :
    deltaGainSym2 L w s(p, q) = deltaGain L p q w := rfl

/-- Matrix-level Moore–Penrose effective resistance `R_{i, j}(L) = (e_i - e_j)ᵀ L⁺ (e_i - e_j)`. -/
noncomputable def effRes (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  unitDemand i j ⬝ᵥ L.hermitianPseudoInverse.mulVec (unitDemand i j)
theorem effRes_def (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    effRes L i j = unitDemand i j ⬝ᵥ L.hermitianPseudoInverse.mulVec (unitDemand i j) := rfl
@[simp, grind =]
theorem effRes_self (L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : effRes L i i = 0 := by
  simp [effRes_def, show unitDemand i i = 0 from funext fun x ↦ unitDemand_self i x]
/-- `effRes` is symmetric in `i` and `j`. -/
theorem effRes_symm (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : effRes L i j = effRes L j i := by
  rw [effRes_def, effRes_def, unitDemand_symm i j, Matrix.mulVec_neg, dotProduct_neg,
    neg_dotProduct, neg_neg]

/-- `effRes L i j` is nonnegative whenever `L` is positive semidefinite. -/
theorem effRes_nonneg {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) (i j : Fin n) :
    0 ≤ effRes L i j := by
  rw [effRes_def]; simpa only [star_trivial] using
    (Matrix.posSemidef_hermitianPseudoInverse hL).dotProduct_mulVec_nonneg (unitDemand i j)

/-- Entrywise expansion `effRes L i j = L⁺ i i + L⁺ j j - 2 * L⁺ i j`. -/
theorem effRes_eq_entry (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    effRes L i j =
      L.hermitianPseudoInverse i i + L.hermitianPseudoInverse j j -
        2 * L.hermitianPseudoInverse i j := by
  set P := L.hermitianPseudoInverse
  have hP_symm : P j i = P i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun (Matrix.isHermitian_hermitianPseudoInverse L).eq i) j
  rw [effRes_def, unitDemand_eq_single_sub_single, Matrix.mulVec_sub, dotProduct_sub,
    sub_dotProduct, sub_dotProduct]
  have hmul : ∀ u v : Fin n,
      (Pi.single u (1 : ℝ) : Fin n → ℝ) ⬝ᵥ P.mulVec (Pi.single v (1 : ℝ)) = P u v := fun u v ↦ by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hmul i i, hmul j i, hmul i j, hmul j j, hP_symm]; ring

/-- On `N.laplacianMatrix`, `effRes` agrees definitionally with `N.mpEffectiveResistance`. -/
theorem effRes_eq_mpEffectiveResistance (N : ResistorNetwork (Fin n)) (i j : Fin n) :
    effRes N.laplacianMatrix i j = N.mpEffectiveResistance i j :=
  (N.mpEffectiveResistance_def i j).symm

/-- On a connected resistor network, `effRes N.laplacianMatrix` equals Thomson's
`N.effectiveResistance`. -/
theorem effRes_eq_effectiveResistance {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (i j : Fin n) : effRes N.laplacianMatrix i j = N.effectiveResistance i j := by
  rw [effRes_eq_mpEffectiveResistance]
  exact N.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn i j

/-- Kirchhoff index `K_f(L) = ∑_{0 ≤ i < j < n} R_{i, j}(L)` of an `n × n` matrix `L`. -/
noncomputable def kirchhoffIndex (L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then effRes L i j else 0
theorem kirchhoffIndex_def (L : Matrix (Fin n) (Fin n) ℝ) :
    kirchhoffIndex L = ∑ i : Fin n, ∑ j : Fin n, if i < j then effRes L i j else 0 := rfl
/-- The Kirchhoff index of a positive semidefinite matrix is nonnegative. -/
theorem kirchhoffIndex_nonneg {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) :
    0 ≤ kirchhoffIndex L := by
  rw [kirchhoffIndex_def]; refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> [exact effRes_nonneg hL i j; exact le_rfl]

/-- Double-sum representation `kirchhoffIndex L = (1 / 2) * ∑ i, ∑ j, effRes L i j`. -/
theorem kirchhoffIndex_eq_half_sum (L : Matrix (Fin n) (Fin n) ℝ) :
    kirchhoffIndex L = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, effRes L i j := by
  have hsplit : ∀ i j : Fin n, effRes L i j =
      (if i < j then effRes L i j else 0) + (if j < i then effRes L i j else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji <;>
      [simp [hij, asymm hij]; simp; simp [hji, asymm hji]]
  have hsum_split : ∑ i : Fin n, ∑ j : Fin n, effRes L i j =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then effRes L i j else 0) +
        ∑ i : Fin n, ∑ j : Fin n, if j < i then effRes L i j else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hsplit i j
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then effRes L i j else 0) = kirchhoffIndex L :=
    by rw [Finset.sum_comm, kirchhoffIndex_def]
       exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [effRes_symm L i]
  rw [hsum_split, hswap, ← kirchhoffIndex_def]; ring

/-- Spectral trace identity `K_f(L) = n * tr(L⁺)` for any Hermitian matrix `L` with `L *ᵥ 1 = 0`. -/
theorem kirchhoffIndex_eq_card_mul_trace {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (hone : L *ᵥ 1 = 0) :
    kirchhoffIndex L = (n : ℝ) * L.hermitianPseudoInverse.trace := by
  set G := L.hermitianPseudoInverse
  have hcomm : L * G = G * L := by
    calc L * G = (L * G)ᴴ := (Matrix.isHermitian_mul_hermitianPseudoInverse L).eq.symm
      _ = Gᴴ * Lᴴ := Matrix.conjTranspose_mul L G
      _ = G * L := by rw [(Matrix.isHermitian_hermitianPseudoInverse L).eq, hL.eq]
  have hG_one : G *ᵥ 1 = 0 := by
    calc G *ᵥ 1 = (G * L * G) *ᵥ 1 := by rw [Matrix.hermitianPseudoInverse_mul_self_mul]
      _ = (G * (G * L)) *ᵥ 1 := by rw [Matrix.mul_assoc, hcomm]
      _ = G *ᵥ (G *ᵥ (L *ᵥ 1)) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hone, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hsum_G : ∑ i : Fin n, ∑ j : Fin n, G i j = 0 := by
    have hrow : ∀ i : Fin n, ∑ j : Fin n, G i j = (G *ᵥ 1) i := fun i ↦ by
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hrow, hG_one, Pi.zero_apply, Finset.sum_const_zero]
  rw [kirchhoffIndex_eq_half_sum]; simp_rw [effRes_eq_entry]
  have hd1 : ∑ i : Fin n, ∑ _j : Fin n, G i i = (n : ℝ) * G.trace := by
    simp [Matrix.trace, Finset.mul_sum]
  have hd2 : ∑ _i : Fin n, ∑ j : Fin n, G j j = (n : ℝ) * G.trace := by simp [Matrix.trace]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hd1, hd2, hsum_G]; ring

/-- Kirchhoff-index reduction `ℐ_{p, q}(w) = K_f(L) - K_f(L_{p, q}(w))` of adding a chord. -/
noncomputable def kirchhoffGain (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) : ℝ :=
  kirchhoffIndex L - kirchhoffIndex (chordLaplacian L p q w)
theorem kirchhoffGain_def (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) :
    kirchhoffGain L p q w = kirchhoffIndex L - kirchhoffIndex (chordLaplacian L p q w) := rfl
@[simp, grind =]
theorem kirchhoffGain_zero (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    kirchhoffGain L p q 0 = 0 := by simp [kirchhoffGain_def]
@[simp, grind =]
theorem kirchhoffGain_self (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) (w : ℝ) :
    kirchhoffGain L p p w = 0 := by simp [kirchhoffGain_def]
/-- `kirchhoffGain` is symmetric in the chord endpoints `p` and `q`. -/
theorem kirchhoffGain_symm (L : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (w : ℝ) :
    kirchhoffGain L p q w = kirchhoffGain L q p w := by
  rw [kirchhoffGain_def, kirchhoffGain_def, chordLaplacian_symm_endpoints]

/-- Lift of `kirchhoffGain L · · w` to unordered vertex pairs `Sym2 (Fin n)`. -/
noncomputable def kirchhoffGainSym2 (L : Matrix (Fin n) (Fin n) ℝ) (w : ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun p q ↦ kirchhoffGain L p q w, fun p q ↦ kirchhoffGain_symm L p q w⟩
theorem kirchhoffGainSym2_def (L : Matrix (Fin n) (Fin n) ℝ) (w : ℝ) (e : Sym2 (Fin n)) :
    kirchhoffGainSym2 L w e =
      Sym2.lift ⟨fun p q ↦ kirchhoffGain L p q w, fun p q ↦ kirchhoffGain_symm L p q w⟩ e := rfl
@[simp, grind =]
theorem kirchhoffGainSym2_mk (L : Matrix (Fin n) (Fin n) ℝ) (w : ℝ) (p q : Fin n) :
    kirchhoffGainSym2 L w s(p, q) = kirchhoffGain L p q w := rfl

/-- First-order steady-state network coherence `H = (σ² / (2 n²)) K_f(L)`. -/
noncomputable def networkCoherence (σ : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  σ ^ 2 / (2 * (n : ℝ) ^ 2) * kirchhoffIndex L
theorem networkCoherence_def (σ : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    networkCoherence σ L = σ ^ 2 / (2 * (n : ℝ) ^ 2) * kirchhoffIndex L := rfl
/-- Trace expression `H = (σ² / (2 n)) tr(L⁺)` for Hermitian `L` with `L *ᵥ 1 = 0` on `n > 0`
vertices. -/
theorem networkCoherence_eq_trace (hn : 0 < n) (σ : ℝ) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (hone : L *ᵥ 1 = 0) :
    networkCoherence σ L = σ ^ 2 / (2 * (n : ℝ)) * L.hermitianPseudoInverse.trace := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [networkCoherence_def, kirchhoffIndex_eq_card_mul_trace hL hone]; field_simp [hn_ne]

end SpectralAndKirchhoff

/-! ### 4. Directed Arc Resistance, Arclength Prefix Sums, and Discrepancy Measures -/

section ResistanceAndDiscrepancy

variable {n : ℕ}

/-- Native cycle edge resistance `r_s = (c s)⁻¹`. -/
noncomputable def edgeRes (c : Fin n → ℝ) (s : Fin n) : ℝ := (c s)⁻¹
theorem edgeRes_def (c : Fin n → ℝ) (s : Fin n) : edgeRes c s = (c s)⁻¹ := rfl
/-- Edge resistance is strictly positive when conductances are positive. -/
theorem edgeRes_pos {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (s : Fin n) : 0 < edgeRes c s :=
  inv_pos.mpr (hc s)
/-- Edge resistance is nonnegative when conductances are nonnegative. -/
theorem edgeRes_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (s : Fin n) : 0 ≤ edgeRes c s :=
  inv_nonneg.mpr (hc s)

/-- Total cycle resistance `T = S = ∑ s : Fin n, r_s`. -/
noncomputable def totalRes (c : Fin n → ℝ) : ℝ := ∑ s : Fin n, edgeRes c s
theorem totalRes_def (c : Fin n → ℝ) : totalRes c = ∑ s : Fin n, edgeRes c s := rfl
@[simp, grind =]
theorem totalRes_zero (c : Fin 0 → ℝ) : totalRes c = 0 := by simp [totalRes_def]
/-- Total cycle resistance is nonnegative when conductances are nonnegative. -/
theorem totalRes_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) : 0 ≤ totalRes c := by
  rw [totalRes_def]; exact Finset.sum_nonneg fun s _ ↦ edgeRes_nonneg hc s
/-- On a nonempty cycle with positive conductances, `0 < totalRes c`. -/
theorem totalRes_pos (hn : 0 < n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) : 0 < totalRes c := by
  rw [totalRes_def]; exact Finset.sum_pos (fun s _ ↦ edgeRes_pos hc s) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Mean native cycle edge resistance `r̄ = S / n`. -/
noncomputable def meanRes (c : Fin n → ℝ) : ℝ := totalRes c / (n : ℝ)
theorem meanRes_def (c : Fin n → ℝ) : meanRes c = totalRes c / (n : ℝ) := rfl
/-- Product identity `n * meanRes c = totalRes c` for `0 < n`. -/
theorem mul_meanRes (hn : 0 < n) (c : Fin n → ℝ) : (n : ℝ) * meanRes c = totalRes c := by
  rw [meanRes_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
/-- Mean cycle resistance is strictly positive when `0 < n` and `∀ i, 0 < c i`. -/
theorem meanRes_pos (hn : 0 < n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) : 0 < meanRes c :=
  div_pos (totalRes_pos hn hc) (Nat.cast_pos.mpr hn)

/-- Maximum native edge resistance `r_max = max_i r_i` (guarded to `0` when `n = 0`). -/
noncomputable def maxEdgeRes (c : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then Finset.univ.sup' (@Finset.univ_nonempty (Fin n) _ ⟨⟨0, hn⟩⟩) (edgeRes c)
  else 0
theorem maxEdgeRes_def (c : Fin n → ℝ) :
    maxEdgeRes c =
      if hn : 0 < n then Finset.univ.sup' (@Finset.univ_nonempty (Fin n) _ ⟨⟨0, hn⟩⟩) (edgeRes c)
      else 0 := rfl
@[simp, grind =]
theorem maxEdgeRes_zero (c : Fin 0 → ℝ) : maxEdgeRes c = 0 := by simp [maxEdgeRes_def]
/-- Every edge resistance is bounded above by `maxEdgeRes c`. -/
theorem edgeRes_le_maxEdgeRes (c : Fin n → ℝ) (i : Fin n) : edgeRes c i ≤ maxEdgeRes c := by
  simp only [maxEdgeRes_def, i.pos, ↓reduceDIte]
  exact Finset.le_sup' (edgeRes c) (Finset.mem_univ i)
/-- Universal property of `maxEdgeRes c` when `0 < n`. -/
theorem maxEdgeRes_le_iff (hn : 0 < n) (c : Fin n → ℝ) (b : ℝ) :
    maxEdgeRes c ≤ b ↔ ∀ i : Fin n, edgeRes c i ≤ b := by
  simp only [maxEdgeRes_def, hn, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
/-- When `0 < n`, some cycle edge attains `maxEdgeRes c`. -/
theorem exists_edgeRes_eq_maxEdgeRes (hn : 0 < n) (c : Fin n → ℝ) :
    ∃ i : Fin n, edgeRes c i = maxEdgeRes c := by
  simp only [maxEdgeRes_def, hn, ↓reduceDIte]
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' (@Finset.univ_nonempty (Fin n) _ ⟨⟨0, hn⟩⟩) (edgeRes c)
  exact ⟨i, hi.symm⟩
/-- `maxEdgeRes c` is strictly positive when `0 < n` and `∀ i, 0 < c i`. -/
theorem maxEdgeRes_pos (hn : 0 < n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) : 0 < maxEdgeRes c :=
  lt_of_lt_of_le (edgeRes_pos hc ⟨0, hn⟩) (edgeRes_le_maxEdgeRes c ⟨0, hn⟩)

/-- Directed positive-orientation arc resistance `d(a, b)` from vertex `a` to vertex `b` along
the cycle. -/
noncomputable def directedArcRes (c : Fin n → ℝ) (a b : Fin n) : ℝ :=
  if a < b then ∑ s ∈ Finset.Ico a b, edgeRes c s
  else if a = b then 0
  else (∑ s ∈ Finset.Ici a, edgeRes c s) + ∑ s ∈ Finset.Iio b, edgeRes c s
theorem directedArcRes_def (c : Fin n → ℝ) (a b : Fin n) :
    directedArcRes c a b =
      if a < b then ∑ s ∈ Finset.Ico a b, edgeRes c s
      else if a = b then 0
      else (∑ s ∈ Finset.Ici a, edgeRes c s) + ∑ s ∈ Finset.Iio b, edgeRes c s := rfl
@[simp, grind =]
theorem directedArcRes_self (c : Fin n → ℝ) (a : Fin n) : directedArcRes c a a = 0 := by
  simp [directedArcRes_def]
/-- Evaluation of `directedArcRes c a b` in the non-wrapping case `a < b`. -/
theorem directedArcRes_of_lt (c : Fin n → ℝ) {a b : Fin n} (hab : a < b) :
    directedArcRes c a b = ∑ s ∈ Finset.Ico a b, edgeRes c s := by simp [directedArcRes_def, hab]
/-- Evaluation of `directedArcRes c a b` in the wrapping case `b < a`. -/
theorem directedArcRes_of_gt (c : Fin n → ℝ) {a b : Fin n} (hba : b < a) :
    directedArcRes c a b =
      (∑ s ∈ Finset.Ici a, edgeRes c s) + ∑ s ∈ Finset.Iio b, edgeRes c s := by
  simp [directedArcRes_def, asymm hba, ne_of_gt hba]

private lemma sum_Iio_add_Ico_add_Ici (f : Fin n → ℝ) {a b : Fin n} (hab : a ≤ b) :
    (∑ s ∈ Finset.Iio a, f s) + (∑ s ∈ Finset.Ico a b, f s) + (∑ s ∈ Finset.Ici b, f s) =
      ∑ s : Fin n, f s := by
  have hd1 : Disjoint (Finset.Iio a) (Finset.Ico a b) := Finset.disjoint_left.mpr fun s hs1 hs2 ↦
    not_le_of_gt (Finset.mem_Iio.mp hs1) (Finset.mem_Ico.mp hs2).1
  have hu1 : Finset.Iio a ∪ Finset.Ico a b = Finset.Iio b := by
    ext s; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ico, Fin.lt_def, Fin.le_def] at *
    omega
  have hd2 : Disjoint (Finset.Iio b) (Finset.Ici b) := Finset.disjoint_left.mpr fun s hs1 hs2 ↦
    not_le_of_gt (Finset.mem_Iio.mp hs1) (Finset.mem_Ici.mp hs2)
  have hu2 : Finset.Iio b ∪ Finset.Ici b = Finset.univ := by
    ext s; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_univ, iff_true]
    exact lt_or_ge s b
  rw [← Finset.sum_union hd1, hu1, ← Finset.sum_union hd2, hu2]

/-- Complementary directed arc resistances between distinct vertices sum to `totalRes c`. -/
theorem directedArcRes_add_symm (c : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    directedArcRes c a b + directedArcRes c b a = totalRes c := by
  rw [totalRes_def]; rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [directedArcRes_of_lt c hlt, directedArcRes_of_gt c hlt]
    linarith [sum_Iio_add_Ico_add_Ici (edgeRes c) hlt.le]
  · rw [directedArcRes_of_gt c hgt, directedArcRes_of_lt c hgt]
    linarith [sum_Iio_add_Ico_add_Ici (edgeRes c) hgt.le]

/-- Directed arc resistance is nonnegative when all edge conductances are positive. -/
theorem directedArcRes_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (a b : Fin n) :
    0 ≤ directedArcRes c a b := by
  have hnn : ∀ s : Fin n, 0 ≤ edgeRes c s := fun s ↦ (edgeRes_pos hc s).le
  rw [directedArcRes_def]; split_ifs
  · exact Finset.sum_nonneg fun s _ ↦ hnn s
  · exact le_rfl
  · exact add_nonneg (Finset.sum_nonneg fun s _ ↦ hnn s) (Finset.sum_nonneg fun s _ ↦ hnn s)

/-- Directed arc resistance between distinct vertices is strictly positive when `∀ i, 0 < c i`. -/
theorem directedArcRes_pos_of_ne {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) {a b : Fin n} (hab : a ≠ b) :
    0 < directedArcRes c a b := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [directedArcRes_of_lt c hlt]
    exact Finset.sum_pos (fun s _ ↦ edgeRes_pos hc s) ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
  · rw [directedArcRes_of_gt c hgt]
    exact add_pos_of_pos_of_nonneg
      (Finset.sum_pos (fun s _ ↦ edgeRes_pos hc s) ⟨a, Finset.mem_Ici.mpr le_rfl⟩)
      (Finset.sum_nonneg fun s _ ↦ (edgeRes_pos hc s).le)

/-- Forward complementary arc resistance `A_{p, q} = d(p, q)`. -/
noncomputable def arcResA (c : Fin n → ℝ) (p q : Fin n) : ℝ := directedArcRes c p q
theorem arcResA_def (c : Fin n → ℝ) (p q : Fin n) : arcResA c p q = directedArcRes c p q := rfl
/-- Backward complementary arc resistance `B_{p, q} = d(q, p)`. -/
noncomputable def arcResB (c : Fin n → ℝ) (p q : Fin n) : ℝ := directedArcRes c q p
theorem arcResB_def (c : Fin n → ℝ) (p q : Fin n) : arcResB c p q = directedArcRes c q p := rfl
/-- For distinct endpoints `p ≠ q`, `A_{p, q} + B_{p, q} = T`. -/
theorem arcResA_add_arcResB (c : Fin n → ℝ) {p q : Fin n} (hpq : p ≠ q) :
    arcResA c p q + arcResB c p q = totalRes c := directedArcRes_add_symm c hpq

/-- Lifted resistance arclength prefix sum `s_i` / `s̃_i = ∑_{k=0}^{i-1} r_{k mod n}` on `ℕ`. -/
noncomputable def prefixRes (c : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hn : 0 < n then ∑ k ∈ Finset.range i, edgeRes c ⟨k % n, Nat.mod_lt k hn⟩ else 0
theorem prefixRes_def (c : Fin n → ℝ) (i : ℕ) :
    prefixRes c i =
      if hn : 0 < n then ∑ k ∈ Finset.range i, edgeRes c ⟨k % n, Nat.mod_lt k hn⟩ else 0 := rfl
@[simp, grind =]
theorem prefixRes_zero (c : Fin n → ℝ) : prefixRes c 0 = 0 := by simp [prefixRes_def]
@[simp, grind =]
theorem prefixRes_succ (hn : 0 < n) (c : Fin n → ℝ) (i : ℕ) :
    prefixRes c (i + 1) = prefixRes c i + edgeRes c ⟨i % n, Nat.mod_lt i hn⟩ := by
  simp only [prefixRes_def, hn, ↓reduceDIte, Finset.sum_range_succ]
/-- One-step difference of `prefixRes` at `i : Fin n`: `s_{i + 1} = s_i + r_i`. -/
theorem prefixRes_succ_fin (c : Fin n → ℝ) (i : Fin n) :
    prefixRes c (i.val + 1) = prefixRes c i.val + edgeRes c i := by
  rw [prefixRes_succ i.pos c i.val]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
/-- `prefixRes c` is monotone on `ℕ` when all conductances are nonnegative. -/
theorem prefixRes_mono {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) : Monotone (prefixRes c) := by
  by_cases hn : 0 < n
  · exact monotone_nat_of_le_succ fun k ↦ by
      rw [prefixRes_succ hn]; linarith [edgeRes_nonneg hc ⟨k % n, Nat.mod_lt k hn⟩]
  · intro _ _ _; simp [prefixRes_def, hn]
/-- `prefixRes c` is strictly increasing on `ℕ` when `0 < n` and `∀ i, 0 < c i`. -/
theorem prefixRes_strictMono (hn : 0 < n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    StrictMono (prefixRes c) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [prefixRes_succ hn]; linarith [edgeRes_pos hc ⟨k % n, Nat.mod_lt k hn⟩]

/-- Full-period arclength identity `s_n = S = totalRes c`. -/
@[simp, grind =]
theorem prefixRes_n_eq_totalRes (c : Fin n → ℝ) : prefixRes c n = totalRes c := by
  by_cases hn : 0 < n
  · simp only [prefixRes_def, hn, ↓reduceDIte, totalRes_def]
    refine Finset.sum_bij (fun k _ ↦ (⟨k % n, Nat.mod_lt k hn⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rw [Finset.mem_range] at hj₁ hj₂; have hv := congrArg Fin.val heq; dsimp only at hv
        rwa [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hv)
      (fun s _ ↦ ⟨s.val, Finset.mem_range.mpr s.isLt, Fin.ext (Nat.mod_eq_of_lt s.isLt)⟩)
      (fun _ _ ↦ rfl)
  · obtain rfl : n = 0 := by omega
    simp

/-- Periodicity shift `s̃_{i + n} = s̃_i + S` of lifted resistance prefix sums. -/
theorem prefixRes_add_n (c : Fin n → ℝ) (i : ℕ) :
    prefixRes c (i + n) = prefixRes c i + totalRes c := by
  by_cases hn : 0 < n
  · induction i with
    | zero => simp
    | succ i ih =>
      rw [show i + 1 + n = i + n + 1 by omega, prefixRes_succ hn, prefixRes_succ hn, ih,
        show (⟨(i + n) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i % n, Nat.mod_lt _ hn⟩ from
          Fin.ext (Nat.add_mod_right i n)]
      ring
  · obtain rfl : n = 0 := by omega
    simp

/-- For `p ≤ q` in `Fin n`, `directedArcRes c p q = prefixRes c q - prefixRes c p`. -/
theorem directedArcRes_eq_sub_prefixRes (c : Fin n → ℝ) {p q : Fin n} (hpq : p ≤ q) :
    directedArcRes c p q = prefixRes c q - prefixRes c p := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  · rw [directedArcRes_of_lt c hlt]; simp only [prefixRes_def, p.pos, ↓reduceDIte]
    have hlt_val : (p : ℕ) < (q : ℕ) := hlt
    rw [← Finset.sum_Ico_eq_sub _ hlt_val.le]
    refine Finset.sum_bij (fun (s : Fin n) _ ↦ s.val)
      (fun s hs ↦ by rw [Finset.mem_Ico] at hs ⊢; exact ⟨hs.1, hs.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; exact ⟨⟨k, lt_trans hk.2 q.isLt⟩, Finset.mem_Ico.mpr hk, rfl⟩)
      (fun s _ ↦ by congr 1; exact Fin.ext (Nat.mod_eq_of_lt s.isLt).symm)

/-- Normalized resistance arclength coordinate `y_i = s_i / S`. -/
noncomputable def normPrefixRes (c : Fin n → ℝ) (i : ℕ) : ℝ := prefixRes c i / totalRes c
theorem normPrefixRes_def (c : Fin n → ℝ) (i : ℕ) :
    normPrefixRes c i = prefixRes c i / totalRes c := rfl
@[simp, grind =]
theorem normPrefixRes_zero (c : Fin n → ℝ) : normPrefixRes c 0 = 0 := by simp [normPrefixRes_def]
/-- At the cycle period `n` (`0 < n`), `normPrefixRes c n = 1` when `∀ i, 0 < c i`. -/
theorem normPrefixRes_n (hn : 0 < n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) : normPrefixRes c n = 1 :=
  by rw [normPrefixRes_def, prefixRes_n_eq_totalRes, div_self (totalRes_pos hn hc).ne']

/-- Resistance distance along the cycle `d_R(p, q) = min |s_p - s_q| (S - |s_p - s_q|)`. -/
noncomputable def cycleResDist (c : Fin n → ℝ) (p q : Fin n) : ℝ :=
  min |prefixRes c p - prefixRes c q| (totalRes c - |prefixRes c p - prefixRes c q|)
theorem cycleResDist_def (c : Fin n → ℝ) (p q : Fin n) :
    cycleResDist c p q =
      min |prefixRes c p - prefixRes c q| (totalRes c - |prefixRes c p - prefixRes c q|) := rfl
/-- `cycleResDist` is symmetric in `p` and `q`. -/
theorem cycleResDist_symm (c : Fin n → ℝ) (p q : Fin n) :
    cycleResDist c p q = cycleResDist c q p := by
  rw [cycleResDist_def, cycleResDist_def, abs_sub_comm]
/-- Self cycle-resistance distance vanishes when conductances are nonnegative. -/
theorem cycleResDist_self {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (p : Fin n) :
    cycleResDist c p p = 0 := by
  rw [cycleResDist_def, sub_self, abs_zero, sub_zero, min_eq_left (totalRes_nonneg hc)]

/-- Cycle resistance distance equals `min (d(p, q)) (d(q, p))` when `∀ i, 0 < c i`. -/
theorem cycleResDist_eq_min_directedArcRes {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (p q : Fin n) :
    cycleResDist c p q = min (directedArcRes c p q) (directedArcRes c q p) := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hmono := prefixRes_mono (fun i ↦ (hc i).le) hpq.le
    have habs : |prefixRes c p - prefixRes c q| = directedArcRes c p q := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono),
        directedArcRes_eq_sub_prefixRes c hpq.le]
    rw [cycleResDist_def, habs,
      show totalRes c - directedArcRes c p q = directedArcRes c q p by
        linarith [directedArcRes_add_symm c (ne_of_lt hpq)]]
  · rw [cycleResDist_self (fun i ↦ (hc i).le), directedArcRes_self, min_self]
  · have hmono := prefixRes_mono (fun i ↦ (hc i).le) hqp.le
    have habs : |prefixRes c p - prefixRes c q| = directedArcRes c q p := by
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), directedArcRes_eq_sub_prefixRes c hqp.le]
    rw [cycleResDist_def, habs,
      show totalRes c - directedArcRes c q p = directedArcRes c p q by
        linarith [directedArcRes_add_symm c (ne_of_gt hqp)], min_comm]

/-- Cycle resistance distance is nonnegative when `∀ i, 0 < c i`. -/
theorem cycleResDist_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (p q : Fin n) :
    0 ≤ cycleResDist c p q := by
  rw [cycleResDist_eq_min_directedArcRes hc]
  exact le_min (directedArcRes_nonneg hc p q) (directedArcRes_nonneg hc q p)

/-- Cycle resistance distance is at most `totalRes c / 2`. -/
theorem cycleResDist_le_half_totalRes (c : Fin n → ℝ) (p q : Fin n) :
    cycleResDist c p q ≤ totalRes c / 2 := by
  rw [cycleResDist_def]
  linarith [min_le_left |prefixRes c p - prefixRes c q|
      (totalRes c - |prefixRes c p - prefixRes c q|),
    min_le_right |prefixRes c p - prefixRes c q|
      (totalRes c - |prefixRes c p - prefixRes c q|)]

/-- Antipodal-deviation identity `|d_R(p, q) - S / 2| = ||s_p - s_q| - S / 2|`. -/
theorem abs_cycleResDist_sub_half_eq (c : Fin n → ℝ) (p q : Fin n) :
    |cycleResDist c p q - totalRes c / 2| =
      |(|prefixRes c p - prefixRes c q|) - totalRes c / 2| := by
  rw [cycleResDist_def]
  set x := |prefixRes c p - prefixRes c q|; set S := totalRes c
  by_cases hx : x ≤ S - x
  · rw [min_eq_left hx]
  · rw [min_eq_right (le_of_not_ge hx), show S - x - S / 2 = -(x - S / 2) by ring, abs_neg]

/-- `ℓ`-step cumulative resistance `A_{p, ℓ} = ∑_{j=0}^{ℓ-1} r_{(p + j) mod n}` starting at `p`. -/
noncomputable def lStepRes (c : Fin n → ℝ) (p : Fin n) (ℓ : ℕ) : ℝ :=
  ∑ j ∈ Finset.range ℓ, edgeRes c ⟨(p.val + j) % n, Nat.mod_lt _ p.pos⟩
theorem lStepRes_def (c : Fin n → ℝ) (p : Fin n) (ℓ : ℕ) :
    lStepRes c p ℓ = ∑ j ∈ Finset.range ℓ, edgeRes c ⟨(p.val + j) % n, Nat.mod_lt _ p.pos⟩ := rfl
@[simp, grind =]
theorem lStepRes_zero (c : Fin n → ℝ) (p : Fin n) : lStepRes c p 0 = 0 := by simp [lStepRes_def]
/-- `lStepRes c p ℓ` equals `prefixRes c (p + ℓ) - prefixRes c p`. -/
theorem lStepRes_eq_sub_prefixRes (c : Fin n → ℝ) (p : Fin n) (ℓ : ℕ) :
    lStepRes c p ℓ = prefixRes c (p.val + ℓ) - prefixRes c p.val := by
  simp only [prefixRes_def, p.pos, ↓reduceDIte]
  rw [Finset.sum_range_add, add_sub_cancel_left, lStepRes_def]
/-- Full-cycle `n`-step cumulative resistance starting at `p` equals `totalRes c`. -/
@[simp, grind =]
theorem lStepRes_n_eq_totalRes (c : Fin n → ℝ) (p : Fin n) : lStepRes c p n = totalRes c := by
  rw [lStepRes_eq_sub_prefixRes, prefixRes_add_n, add_sub_cancel_left]

/-- Unnormalized cumulative-resistance discrepancy
`D = max_{p ∈ Fin n} max_{1 ≤ ℓ ≤ n} |A_{p, ℓ} - (ℓ / n) S|` (guarded to `0` when `n = 0`). -/
noncomputable def discrepancyD (c : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then
    (Finset.univ ×ˢ Finset.Icc 1 n).sup'
      ((@Finset.univ_nonempty (Fin n) _ ⟨⟨0, hn⟩⟩).product (Finset.nonempty_Icc.mpr hn))
      (fun pl ↦ |lStepRes c pl.1 pl.2 - (pl.2 : ℝ) / (n : ℝ) * totalRes c|)
  else 0
theorem discrepancyD_def (c : Fin n → ℝ) :
    discrepancyD c =
      if hn : 0 < n then
        (Finset.univ ×ˢ Finset.Icc 1 n).sup'
          ((@Finset.univ_nonempty (Fin n) _ ⟨⟨0, hn⟩⟩).product (Finset.nonempty_Icc.mpr hn))
          (fun pl ↦ |lStepRes c pl.1 pl.2 - (pl.2 : ℝ) / (n : ℝ) * totalRes c|)
      else 0 := rfl
@[simp, grind =]
theorem discrepancyD_zero (c : Fin 0 → ℝ) : discrepancyD c = 0 := by simp [discrepancyD_def]

/-- Pointwise bound `|A_{p, ℓ} - (ℓ / n) S| ≤ D` for every `p : Fin n` and `1 ≤ ℓ ≤ n`. -/
theorem abs_lStepRes_sub_le_discrepancyD (c : Fin n → ℝ) (p : Fin n)
    {ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓ₂ : ℓ ≤ n) :
    |lStepRes c p ℓ - (ℓ : ℝ) / (n : ℝ) * totalRes c| ≤ discrepancyD c := by
  simp only [discrepancyD_def, p.pos, ↓reduceDIte]
  exact Finset.le_sup' (s := (Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc 1 n)
    (fun pl : Fin n × ℕ ↦ |lStepRes c pl.1 pl.2 - (pl.2 : ℝ) / (n : ℝ) * totalRes c|) (b := (p, ℓ))
    (Finset.mem_product.mpr ⟨Finset.mem_univ p, Finset.mem_Icc.mpr ⟨hℓ₁, hℓ₂⟩⟩)

/-- `discrepancyD c` is always nonnegative. -/
theorem discrepancyD_nonneg (c : Fin n → ℝ) : 0 ≤ discrepancyD c := by
  by_cases hn : 0 < n
  · exact le_trans (abs_nonneg _) (abs_lStepRes_sub_le_discrepancyD c ⟨0, hn⟩ le_rfl hn)
  · obtain rfl : n = 0 := by omega
    simp

/-- Least-upper-bound characterization of `discrepancyD c` when `0 < n`. -/
theorem discrepancyD_le_iff (hn : 0 < n) (c : Fin n → ℝ) (b : ℝ) :
    discrepancyD c ≤ b ↔
      ∀ (p : Fin n) (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ n →
        |lStepRes c p ℓ - (ℓ : ℝ) / (n : ℝ) * totalRes c| ≤ b := by
  simp only [discrepancyD_def, hn, ↓reduceDIte, Finset.sup'_le_iff, Prod.forall,
    Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and, and_imp]

/-- Relative resistance discrepancy `Δ = D / S`. -/
noncomputable def relDiscrepancy (c : Fin n → ℝ) : ℝ := discrepancyD c / totalRes c
theorem relDiscrepancy_def (c : Fin n → ℝ) : relDiscrepancy c = discrepancyD c / totalRes c := rfl
/-- `relDiscrepancy c` is nonnegative when conductances are nonnegative. -/
theorem relDiscrepancy_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) : 0 ≤ relDiscrepancy c :=
  div_nonneg (discrepancyD_nonneg c) (totalRes_nonneg hc)

/-- Maximum edge-to-total resistance ratio `η = r_max / S`. -/
noncomputable def maxEdgeRatio (c : Fin n → ℝ) : ℝ := maxEdgeRes c / totalRes c
theorem maxEdgeRatio_def (c : Fin n → ℝ) : maxEdgeRatio c = maxEdgeRes c / totalRes c := rfl
/-- `maxEdgeRatio c` is nonnegative when conductances are nonnegative. -/
theorem maxEdgeRatio_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) : 0 ≤ maxEdgeRatio c := by
  rw [maxEdgeRatio_def]; refine div_nonneg ?_ (totalRes_nonneg hc)
  by_cases hn : 0 < n
  · exact le_trans (edgeRes_nonneg hc ⟨0, hn⟩) (edgeRes_le_maxEdgeRes c ⟨0, hn⟩)
  · obtain rfl : n = 0 := by omega
    simp

/-- Combined cycle resistance discrepancy parameter `δ_n = Δ + η`. -/
noncomputable def discParam (c : Fin n → ℝ) : ℝ := relDiscrepancy c + maxEdgeRatio c
theorem discParam_def (c : Fin n → ℝ) : discParam c = relDiscrepancy c + maxEdgeRatio c := rfl
/-- `discParam c` is nonnegative when conductances are nonnegative. -/
theorem discParam_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) : 0 ≤ discParam c :=
  add_nonneg (relDiscrepancy_nonneg hc) (maxEdgeRatio_nonneg hc)

/-- Node arclength discrepancy bound `|y_i - i / n| ≤ Δ` for all `0 ≤ i ≤ n` when `∀ k, 0 < c k`. -/
theorem abs_normPrefixRes_sub_le_relDiscrepancy {c : Fin n → ℝ} (hc : ∀ k, 0 < c k)
    {i : ℕ} (hi : i ≤ n) :
    |normPrefixRes c i - (i : ℝ) / (n : ℝ)| ≤ relDiscrepancy c := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simpa using relDiscrepancy_nonneg (fun k ↦ (hc k).le)
  · have hn : 0 < n := lt_of_lt_of_le hi_pos hi
    have hS : 0 < totalRes c := totalRes_pos hn hc
    have hbd := abs_lStepRes_sub_le_discrepancyD c ⟨0, hn⟩ hi_pos hi
    rw [show lStepRes c ⟨0, hn⟩ i = prefixRes c i by
      simpa using lStepRes_eq_sub_prefixRes c ⟨0, hn⟩ i] at hbd
    rw [normPrefixRes_def, relDiscrepancy_def,
      show prefixRes c i / totalRes c - (i : ℝ) / (n : ℝ) =
        (prefixRes c i - (i : ℝ) / (n : ℝ) * totalRes c) / totalRes c by field_simp [hS.ne'],
      abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right hbd hS.le

/-- Near-antipodal candidate pair set `𝒜_ζ = {(p, q) ∈ Fin n × Fin n : |d_R(p, q) - S / 2| ≤ ζ}`. -/
noncomputable def nearAntipodalChords (c : Fin n → ℝ) (ζ : ℝ) : Finset (Fin n × Fin n) :=
  let _ := Classical.decPred fun pq : Fin n × Fin n ↦
    |cycleResDist c pq.1 pq.2 - totalRes c / 2| ≤ ζ
  Finset.univ.filter fun pq : Fin n × Fin n ↦ |cycleResDist c pq.1 pq.2 - totalRes c / 2| ≤ ζ
theorem nearAntipodalChords_def (c : Fin n → ℝ) (ζ : ℝ) :
    nearAntipodalChords c ζ =
      let _ := Classical.decPred fun pq : Fin n × Fin n ↦
        |cycleResDist c pq.1 pq.2 - totalRes c / 2| ≤ ζ
      Finset.univ.filter fun pq : Fin n × Fin n ↦
        |cycleResDist c pq.1 pq.2 - totalRes c / 2| ≤ ζ := rfl
@[simp, grind =]
theorem mem_nearAntipodalChords_iff {c : Fin n → ℝ} {ζ : ℝ} {pq : Fin n × Fin n} :
    pq ∈ nearAntipodalChords c ζ ↔ |cycleResDist c pq.1 pq.2 - totalRes c / 2| ≤ ζ := by
  simp [nearAntipodalChords_def]
/-- Monotonicity of `nearAntipodalChords c ζ` in the tolerance `ζ`. -/
theorem nearAntipodalChords_mono (c : Fin n → ℝ) {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ ≤ ζ₂) :
    nearAntipodalChords c ζ₁ ⊆ nearAntipodalChords c ζ₂ := fun _ hpq ↦
  mem_nearAntipodalChords_iff.mpr ((mem_nearAntipodalChords_iff.mp hpq).trans hζ)

/-- Uniform conductance bound `1 ≤ c i ≤ κ` for all edges of the weighted cycle. -/
def IsBoundedConductance (κ : ℝ) (c : Fin n → ℝ) : Prop := ∀ i, 1 ≤ c i ∧ c i ≤ κ
theorem isBoundedConductance_def (κ : ℝ) (c : Fin n → ℝ) :
    IsBoundedConductance κ c ↔ ∀ i, 1 ≤ c i ∧ c i ≤ κ := Iff.rfl
@[simp, grind =]
theorem isBoundedConductance_iff (κ : ℝ) (c : Fin n → ℝ) :
    IsBoundedConductance κ c ↔ ∀ i, 1 ≤ c i ∧ c i ≤ κ := Iff.rfl

/-- Native-scale chord conductance condition `0 < w` and `w⁻¹ ≤ C_w * meanRes c`. -/
def IsNativeChordScale (C_w : ℝ) (c : Fin n → ℝ) (w : ℝ) : Prop := 0 < w ∧ w⁻¹ ≤ C_w * meanRes c
theorem isNativeChordScale_def (C_w : ℝ) (c : Fin n → ℝ) (w : ℝ) :
    IsNativeChordScale C_w c w ↔ 0 < w ∧ w⁻¹ ≤ C_w * meanRes c := Iff.rfl
@[simp, grind =]
theorem isNativeChordScale_iff (C_w : ℝ) (c : Fin n → ℝ) (w : ℝ) :
    IsNativeChordScale C_w c w ↔ 0 < w ∧ w⁻¹ ≤ C_w * meanRes c := Iff.rfl

/-- Every bounded conductance profile (`1 ≤ c i ≤ κ`) is strictly positive. -/
theorem IsBoundedConductance.pos {κ : ℝ} {c : Fin n → ℝ} (hc : IsBoundedConductance κ c)
    (i : Fin n) : 0 < c i := lt_of_lt_of_le zero_lt_one (hc i).1
/-- On a nonempty vertex set, `IsBoundedConductance κ c` forces `1 ≤ κ`. -/
theorem IsBoundedConductance.one_le_kappa (hn : 0 < n) {κ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) : 1 ≤ κ := le_trans (hc ⟨0, hn⟩).1 (hc ⟨0, hn⟩).2

/-- Pointwise edge-resistance bounds `κ⁻¹ ≤ edgeRes c i ≤ 1` under `IsBoundedConductance κ c`. -/
theorem IsBoundedConductance.edgeRes_bounds {κ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) (i : Fin n) : κ⁻¹ ≤ edgeRes c i ∧ edgeRes c i ≤ 1 := by
  rw [edgeRes_def]
  exact ⟨inv_anti₀ (hc.pos i) (hc i).2, by simpa using inv_anti₀ zero_lt_one (hc i).1⟩

/-- Total-resistance sandwich `n / κ ≤ totalRes c ≤ n` under `IsBoundedConductance κ c`. -/
theorem IsBoundedConductance.totalRes_bounds {κ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) : (n : ℝ) / κ ≤ totalRes c ∧ totalRes c ≤ (n : ℝ) := by
  by_cases hn : 0 < n
  · rw [totalRes_def, div_eq_mul_inv]
    refine ⟨?_, ?_⟩
    · calc (n : ℝ) * κ⁻¹ = ∑ _i : Fin n, κ⁻¹ := by simp
        _ ≤ ∑ i : Fin n, edgeRes c i := Finset.sum_le_sum fun i _ ↦ (hc.edgeRes_bounds i).1
    · calc ∑ i : Fin n, edgeRes c i ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hc.edgeRes_bounds i).2
        _ = (n : ℝ) := by simp
  · obtain rfl : n = 0 := by omega
    simp

/-- Mean-resistance sandwich `κ⁻¹ ≤ meanRes c ≤ 1` for `0 < n` under `IsBoundedConductance κ c`. -/
theorem IsBoundedConductance.meanRes_bounds (hn : 0 < n) {κ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) : κ⁻¹ ≤ meanRes c ∧ meanRes c ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ⟨hlo, hhi⟩ := hc.totalRes_bounds; rw [meanRes_def]
  refine ⟨?_, (div_le_one hn_pos).mpr hhi⟩
  calc κ⁻¹ = ((n : ℝ) / κ) / (n : ℝ) := by field_simp [hn_pos.ne']
    _ ≤ totalRes c / (n : ℝ) := div_le_div_of_nonneg_right hlo hn_pos.le

/-- Under `IsBoundedConductance κ c`, `maxEdgeRes c ≤ 1`. -/
theorem IsBoundedConductance.maxEdgeRes_le_one {κ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) : maxEdgeRes c ≤ 1 := by
  by_cases hn : 0 < n
  · exact (maxEdgeRes_le_iff hn c 1).mpr fun i ↦ (hc.edgeRes_bounds i).2
  · obtain rfl : n = 0 := by omega
    simp

/-- Edge-to-total resistance ratio bound `maxEdgeRatio c ≤ κ / n` under
`IsBoundedConductance κ c`. -/
theorem IsBoundedConductance.maxEdgeRatio_le {κ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) : maxEdgeRatio c ≤ κ / (n : ℝ) := by
  by_cases hn : 0 < n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (hc.one_le_kappa hn)
    rw [maxEdgeRatio_def]
    calc maxEdgeRes c / totalRes c
        ≤ 1 / totalRes c :=
          div_le_div_of_nonneg_right hc.maxEdgeRes_le_one (totalRes_pos hn hc.pos).le
      _ ≤ 1 / ((n : ℝ) / κ) := one_div_le_one_div_of_le (div_pos hn_pos hκ_pos) hc.totalRes_bounds.1
      _ = κ / (n : ℝ) := by field_simp [hn_pos.ne', hκ_pos.ne']
  · obtain rfl : n = 0 := by omega
    simp [maxEdgeRatio_def]

/-- Under `IsBoundedConductance κ c` and `IsNativeChordScale C_w c w`, the chord conductance is
bounded below by `1 / C_w`. -/
theorem one_div_le_of_isNativeChordScale {κ C_w w : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) (hw : IsNativeChordScale C_w c w) : 1 / C_w ≤ w := by
  have hw_inv : 0 < w⁻¹ := inv_pos.mpr hw.1
  by_cases hn : 0 < n
  · have hm_pos : 0 < meanRes c := meanRes_pos hn hc.pos
    have hm_le : meanRes c ≤ 1 := (hc.meanRes_bounds hn).2
    have hCw_pos : 0 < C_w := pos_of_mul_pos_left (lt_of_lt_of_le hw_inv hw.2) hm_pos.le
    simpa [one_div] using (inv_le_comm₀ hCw_pos hw.1).mpr (le_trans hw.2 (by nlinarith))
  · obtain rfl : n = 0 := by omega
    have h2 := hw.2; simp only [meanRes_def, totalRes_zero, Nat.cast_zero, div_zero, mul_zero] at h2
    linarith

end ResistanceAndDiscrepancy

end Papers.arxiv_2605_24479

end
