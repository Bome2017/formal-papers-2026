module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10941.SubcubeCleanup
public import Papers.arxiv_2605_10941.CuttingPlanes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 1): Spread Non-Edge Bounds and Repaired Claims 6.4 & 6.5

This module provides the coordinate-block encoding, the general non-edge counting bound on
`γ`-subcube-like rectangles (`nonEdge_count_le_of_unfixed`), the first-entry antichain
`firstEntryNodes`, and the repaired Claims 6.4 (`claim_some_unfixed`) and 6.5 (`claim_all_fixed`)
at `γ = 0.95` under symmetric `s`-almost-completeness (`IsSymAlmostComplete`).

## Main definitions

* `Papers.arxiv_2605_10941.boolEquivFin2`, `Papers.arxiv_2605_10941.blockHalfEquiv`,
  `Papers.arxiv_2605_10941.decodeBlock`, `Papers.arxiv_2605_10941.blockCoords`,
  `Papers.arxiv_2605_10941.blocksOf`: coordinate identification and mentioned-block projection.
* `Papers.arxiv_2605_10941.firstEntryNodes`: first-entry antichain of bounded-cost nodes in a
  `SubcubeTree`.

## Main results

* `Papers.arxiv_2605_10941.nonEdge_count_le_of_unfixed`: general spread non-edge bound.
* `Papers.arxiv_2605_10941.claim_some_unfixed` (`claim:some-unfixed`, repaired at `γ = 0.95`).
* `Papers.arxiv_2605_10941.claim_all_fixed` (`claim:all-fixed`, repaired at `γ = 0.95`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10941

open scoped BigOperators
open Finset Cslib.Communication Cslib.Communication.Lifting

/-! ### Block Coordinate Encoding and General Spread Non-Edge Bound -/

section SpreadNonEdge

/-- Equivalence between `Bool` and `Fin 2` sending `false ↦ 0`, `true ↦ 1`. -/
@[expose] def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun x := x == 1
  left_inv b := by cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Coordinate identification `(Fin k → Fin h → Bool) ≃ (Fin (k * h) → Fin 2)`. -/
@[expose] def blockHalfEquiv (k h : ℕ) : (Fin k → Fin h → Bool) ≃ (Fin (k * h) → Fin 2) where
  toFun x idx := boolEquivFin2 (x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
  invFun v i j := boolEquivFin2.symm (v (finProdFinEquiv (i, j)))
  left_inv x := by
    funext i j
    simp only [Equiv.symm_apply_apply]
  right_inv v := by
    funext idx
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

/-- Extract the `h`-bit vector of block `i` from a flattened vector `v : Fin (k * h) → Fin 2`. -/
@[expose] def decodeBlock {k h : ℕ} (v : Fin (k * h) → Fin 2) (i : Fin k) : Fin h → Bool :=
  (blockHalfEquiv k h).symm v i

/-- Characterization of `decodeBlock` via `blockHalfEquiv`. -/
theorem decodeBlock_eq {k h : ℕ} (v : Fin (k * h) → Fin 2) (i : Fin k) :
    decodeBlock v i = (blockHalfEquiv k h).symm v i := rfl

/-- Coordinatewise value of `decodeBlock v i`. -/
theorem decodeBlock_apply {k h : ℕ} (v : Fin (k * h) → Fin 2) (i : Fin k) (j : Fin h) :
    decodeBlock v i j = boolEquivFin2.symm (v (finProdFinEquiv (i, j))) := rfl

/-- The `h` flattened bit coordinates belonging to block `i : Fin k`. -/
@[expose] def blockCoords (k h : ℕ) (i : Fin k) : Finset (Fin (k * h)) :=
  Finset.univ.image fun j : Fin h ↦ finProdFinEquiv (i, j)

theorem card_blockCoords (k h : ℕ) (i : Fin k) : (blockCoords k h i).card = h := by
  rw [blockCoords, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ heq
    exact (Prod.mk.inj (finProdFinEquiv.injective heq)).2

theorem disjoint_blockCoords {k h : ℕ} {a b : Fin k} (hab : a ≠ b) :
    Disjoint (blockCoords k h a) (blockCoords k h b) := by
  rw [Finset.disjoint_left]
  intro idx ha hb
  rw [blockCoords, Finset.mem_image] at ha hb
  obtain ⟨ja, _, rfl⟩ := ha
  obtain ⟨jb, _, hjb⟩ := hb
  exact hab (Prod.mk.inj (finProdFinEquiv.injective hjb)).1.symm

/-- The set of blocks mentioned in a coordinate set `S ⊆ Fin (k * h)` (`\textsf{blocks}(S)`,
`sec-binCliqueRandComm.tex:57`). -/
@[expose] def blocksOf {k h : ℕ} (S : Finset (Fin (k * h))) : Finset (Fin k) :=
  S.image fun idx ↦ (finProdFinEquiv.symm idx).1

theorem card_blocksOf_le {k h : ℕ} (S : Finset (Fin (k * h))) :
    (blocksOf S).card ≤ S.card :=
  Finset.card_image_le

/-- `blocksOf ∅ = ∅`. -/
theorem blocksOf_empty {k h : ℕ} : blocksOf (k := k) (h := h) ∅ = ∅ := by
  simp [blocksOf]

theorem blocksOf_mono {k h : ℕ} {S₁ S₂ : Finset (Fin (k * h))} (hsub : S₁ ⊆ S₂) :
    blocksOf S₁ ⊆ blocksOf S₂ :=
  Finset.image_subset_image hsub

theorem blockCoords_subset_sdiff_of_not_mem_blocksOf {k h : ℕ} {S : Finset (Fin (k * h))}
    {a : Fin k} (ha : a ∉ blocksOf S) :
    blockCoords k h a ⊆ Finset.univ \ S := by
  intro idx hidx
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, fun hS ↦ ha ?_⟩
  rw [blockCoords, Finset.mem_image] at hidx
  obtain ⟨j, _, rfl⟩ := hidx
  rw [blocksOf, Finset.mem_image]
  exact ⟨finProdFinEquiv (a, j), hS, by simp⟩

/-- Auxiliary bound on the number of distinct block-`b` values realized in a set `W` fixed on `J`:
`|{decodeBlock w b | w ∈ W}| ≤ 2 ^ |(blockCoords k h b) \ J|`. -/
private theorem card_image_decodeBlock_le {k h : ℕ} {W : Finset (Fin (k * h) → Fin 2)}
    {J : Finset (Fin (k * h))} (hfix : ∃ β : Fin (k * h) → Fin 2, ∀ w ∈ W, ∀ j ∈ J, w j = β j)
    (b : Fin k) :
    (W.image fun w ↦ decodeBlock w b).card ≤ 2 ^ (blockCoords k h b \ J).card := by
  classical
  obtain ⟨β, hβ⟩ := hfix
  let S_b := blockCoords k h b \ J
  let restrict : (Fin (k * h) → Fin 2) → (S_b → Fin 2) := fun w idx ↦ w idx.1
  have hcard_le : (W.image fun w ↦ decodeBlock w b).card ≤ (W.image restrict).card := by
    have hex : ∀ u ∈ W.image (fun w ↦ decodeBlock w b),
        ∃ w ∈ W, decodeBlock w b = u := fun u hu ↦ Finset.mem_image.1 hu
    refine Finset.card_le_card_of_injOn (fun u ↦ if hu : u ∈ W.image (fun w ↦ decodeBlock w b)
        then restrict (hex u hu).choose else fun _ ↦ 0) ?_ ?_
    · intro u hu
      have hu' : u ∈ W.image (fun w ↦ decodeBlock w b) := Finset.mem_coe.1 hu
      rw [Finset.mem_coe]
      dsimp only
      rw [dite_eq_left hu']
      exact Finset.mem_image.2 ⟨(hex u hu').choose, (hex u hu').choose_spec.1, rfl⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ W.image (fun w ↦ decodeBlock w b) := Finset.mem_coe.1 hu₁
      have hu₂' : u₂ ∈ W.image (fun w ↦ decodeBlock w b) := Finset.mem_coe.1 hu₂
      dsimp only at heq
      rw [dite_eq_left hu₁', dite_eq_left hu₂'] at heq
      set w₁ := (hex u₁ hu₁').choose
      set w₂ := (hex u₂ hu₂').choose
      have hw₁ : w₁ ∈ W := (hex u₁ hu₁').choose_spec.1
      have hw₂ : w₂ ∈ W := (hex u₂ hu₂').choose_spec.1
      rw [← (hex u₁ hu₁').choose_spec.2, ← (hex u₂ hu₂').choose_spec.2]
      funext j
      simp only [decodeBlock, blockHalfEquiv, Equiv.coe_fn_symm_mk]
      congr 1
      by_cases hJ : finProdFinEquiv (b, j) ∈ J
      · exact (hβ w₁ hw₁ _ hJ).trans (hβ w₂ hw₂ _ hJ).symm
      · have hmem : finProdFinEquiv (b, j) ∈ S_b :=
          Finset.mem_sdiff.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, hJ⟩
        exact congrFun heq ⟨finProdFinEquiv (b, j), hmem⟩
  have hpi : (W.image restrict).card ≤ 2 ^ S_b.card := by
    calc (W.image restrict).card
        ≤ Fintype.card (S_b → Fin 2) := Finset.card_le_univ _
      _ = 2 ^ S_b.card := by
          rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Fintype.card_coe]
  exact hcard_le.trans hpi

/-- Core half-side non-edge bound: if `W ⊆ Fin (k * h) → Fin 2` is fixed on `J` and `γ`-spread on
`univ \ J` (`1/2 ≤ γ ≤ 1`), `a ≠ b`, `a ∉ blocksOf J`, and for every `u_b : Fin h → Bool` at most
`s` vectors `u_a` fail a predicate `P u_a u_b`, then at most `|W| * s / (2^(2h))^(γ - 1/2)`
elements `w ∈ W` fail `P (decodeBlock w a) (decodeBlock w b)`. -/
private theorem card_filter_bad_pair_le_of_spread {k h : ℕ} {γ s : ℝ}
    (hγ_hi : γ ≤ 1) (hs0 : 0 ≤ s)
    {W : Finset (Fin (k * h) → Fin 2)} {J : Finset (Fin (k * h))}
    (hfix : ∃ β : Fin (k * h) → Fin 2, ∀ w ∈ W, ∀ j ∈ J, w j = β j)
    (hsp : IsSpread γ (Finset.univ \ J) W)
    {a b : Fin k} (hab : a ≠ b) (ha : a ∉ blocksOf J)
    (P : (Fin h → Bool) → (Fin h → Bool) → Prop) [DecidablePred fun w : Fin (k * h) → Fin 2 ↦
      P (decodeBlock w a) (decodeBlock w b)]
    (hslice : ∀ u_b : Fin h → Bool,
      ∀ [DecidablePred fun u_a : Fin h → Bool ↦ P u_a u_b],
      ((Finset.univ.filter fun u_a ↦ P u_a u_b).card : ℝ) ≤ s) :
    ((W.filter fun w ↦ P (decodeBlock w a) (decodeBlock w b)).card : ℝ) ≤
      (W.card : ℝ) * (s / (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2)) := by
  classical
  by_cases hh0 : h = 0
  · subst hh0
    have hpow1 : ((2 ^ (2 * 0) : ℝ) ^ (γ - 1 / 2)) = 1 := by simp
    rw [hpow1, div_one]
    by_cases hs1 : s < 1
    · have hemp : W.filter (fun w ↦ P (decodeBlock w a) (decodeBlock w b)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ hP
        have h1 : (1 : ℝ) ≤ ((Finset.univ.filter fun u_a ↦ P u_a (decodeBlock w b)).card : ℝ) := by
          have : 0 < (Finset.univ.filter fun u_a ↦ P u_a (decodeBlock w b)).card :=
            Finset.card_pos.2 ⟨decodeBlock w a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩⟩
          exact_mod_cast this
        linarith [hslice (decodeBlock w b)]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · push Not at hs1
      calc ((W.filter fun w ↦ P (decodeBlock w a) (decodeBlock w b)).card : ℝ)
          ≤ (W.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ ≤ (W.card : ℝ) * s := le_mul_of_one_le_right (Nat.cast_nonneg _) hs1
  have hh_pos : 0 < h := Nat.pos_of_ne_zero hh0
  let S_a : Finset (Fin (k * h)) := blockCoords k h a
  let S_b : Finset (Fin (k * h)) := blockCoords k h b \ J
  let S : Finset (Fin (k * h)) := S_a ∪ S_b
  have hSa_sub : S_a ⊆ Finset.univ \ J := blockCoords_subset_sdiff_of_not_mem_blocksOf ha
  have hSb_sub : S_b ⊆ Finset.univ \ J := fun idx hidx ↦
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hidx).2⟩
  have hS_sub : S ⊆ Finset.univ \ J := Finset.union_subset hSa_sub hSb_sub
  have hdisj : Disjoint S_a S_b :=
    (disjoint_blockCoords hab).mono_right Finset.sdiff_subset
  have hS_card : S.card = h + S_b.card := by
    rw [Finset.card_union_of_disjoint hdisj, card_blockCoords]
  have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
  have ht_le : S_b.card ≤ h :=
    (Finset.card_le_card Finset.sdiff_subset).trans (card_blockCoords k h b).le
  let B_vals : Finset (Fin h → Bool) := W.image fun w ↦ decodeBlock w b
  have hB_card : B_vals.card ≤ 2 ^ S_b.card := card_image_decodeBlock_le hfix b
  let badPairs : Finset ((Fin h → Bool) × (Fin h → Bool)) :=
    B_vals.biUnion fun u_b ↦
      (Finset.univ.filter fun u_a ↦ P u_a u_b).image fun u_a ↦ (u_a, u_b)
  have hbad_card : (badPairs.card : ℝ) ≤ (2 ^ S_b.card : ℝ) * s := by
    have h1 : badPairs.card ≤ ∑ u_b ∈ B_vals,
        ((Finset.univ.filter fun u_a ↦ P u_a u_b).image fun u_a ↦ (u_a, u_b)).card :=
      Finset.card_biUnion_le
    have h2 : (badPairs.card : ℝ) ≤ ∑ u_b ∈ B_vals, s := by
      have h1r : (badPairs.card : ℝ) ≤ ∑ u_b ∈ B_vals,
          (((Finset.univ.filter fun u_a ↦ P u_a u_b).image fun u_a ↦ (u_a, u_b)).card : ℝ) := by
        exact_mod_cast h1
      refine h1r.trans (Finset.sum_le_sum fun u_b _ ↦ ?_)
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
      exact hslice u_b
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hBr : (B_vals.card : ℝ) ≤ (2 ^ S_b.card : ℝ) := by exact_mod_cast hB_card
    exact h2.trans (mul_le_mul_of_nonneg_right hBr hs0)
  -- Bound the fiber of each pair `(u_a, u_b)` using `γ`-spreadness on `S = S_a ∪ S_b`.
  have hfiber : ∀ p : (Fin h → Bool) × (Fin h → Bool),
      ((W.filter fun w ↦ decodeBlock w a = p.1 ∧ decodeBlock w b = p.2).card : ℝ) *
        ((2 : ℝ) ^ γ) ^ S.card ≤ (W.card : ℝ) := by
    intro ⟨u_a, u_b⟩
    let α : Fin (k * h) → Fin 2 := fun idx ↦
      let q := finProdFinEquiv.symm idx
      if q.1 = a then boolEquivFin2 (u_a q.2) else boolEquivFin2 (u_b q.2)
    have hsub : W.filter (fun w ↦ decodeBlock w a = u_a ∧ decodeBlock w b = u_b) ⊆
        W.filter (fun w ↦ ∀ idx ∈ S, w idx = α idx) := by
      intro w hw
      rcases Finset.mem_filter.1 hw with ⟨hwW, hwa, hwb⟩
      refine Finset.mem_filter.2 ⟨hwW, fun idx hidx ↦ ?_⟩
      rcases Finset.mem_union.1 hidx with h1 | h2
      · rw [show S_a = blockCoords k h a from rfl, blockCoords, Finset.mem_image] at h1
        obtain ⟨j, _, rfl⟩ := h1
        have hj := congrFun hwa j
        simp only [decodeBlock, blockHalfEquiv, Equiv.coe_fn_symm_mk] at hj
        have hEq : w (finProdFinEquiv (a, j)) = boolEquivFin2 (u_a j) := by
          rw [← hj, Equiv.apply_symm_apply]
        have hsym := finProdFinEquiv.symm_apply_apply (a, j)
        simp only [α, hsym, ↓reduceIte]
        exact hEq
      · have h2' : idx ∈ blockCoords k h b := (Finset.mem_sdiff.1 h2).1
        rw [blockCoords, Finset.mem_image] at h2'
        obtain ⟨j, _, rfl⟩ := h2'
        have hj := congrFun hwb j
        simp only [decodeBlock, blockHalfEquiv, Equiv.coe_fn_symm_mk] at hj
        have hEq : w (finProdFinEquiv (b, j)) = boolEquivFin2 (u_b j) := by
          rw [← hj, Equiv.apply_symm_apply]
        have hsym := finProdFinEquiv.symm_apply_apply (b, j)
        simp only [α, hsym, Ne.symm hab, ↓reduceIte]
        exact hEq
    have hle : ((W.filter fun w ↦ decodeBlock w a = u_a ∧ decodeBlock w b = u_b).card : ℝ) ≤
        ((W.filter fun w ↦ ∀ idx ∈ S, w idx = α idx).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans (hsp S hS_sub hS_ne α)
  -- Cover the filtered set by fibers over `badPairs`.
  have hcov : W.filter (fun w ↦ P (decodeBlock w a) (decodeBlock w b)) ⊆
      badPairs.biUnion fun p ↦ W.filter fun w ↦ decodeBlock w a = p.1 ∧ decodeBlock w b = p.2 := by
    intro w hw
    rcases Finset.mem_filter.1 hw with ⟨hwW, hP⟩
    refine Finset.mem_biUnion.2 ⟨(decodeBlock w a, decodeBlock w b), ?_,
      Finset.mem_filter.2 ⟨hwW, rfl, rfl⟩⟩
    refine Finset.mem_biUnion.2 ⟨decodeBlock w b, Finset.mem_image.2 ⟨w, hwW, rfl⟩,
      Finset.mem_image.2 ⟨decodeBlock w a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩, rfl⟩⟩
  have hsum_le : ((W.filter fun w ↦ P (decodeBlock w a) (decodeBlock w b)).card : ℝ) *
      ((2 : ℝ) ^ γ) ^ S.card ≤ (badPairs.card : ℝ) * (W.card : ℝ) := by
    have h1 : (W.filter fun w ↦ P (decodeBlock w a) (decodeBlock w b)).card ≤
        ∑ p ∈ badPairs, (W.filter fun w ↦ decodeBlock w a = p.1 ∧ decodeBlock w b = p.2).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have h1r : ((W.filter fun w ↦ P (decodeBlock w a) (decodeBlock w b)).card : ℝ) ≤
        ∑ p ∈ badPairs,
          ((W.filter fun w ↦ decodeBlock w a = p.1 ∧ decodeBlock w b = p.2).card : ℝ) := by
      exact_mod_cast h1
    calc ((W.filter fun w ↦ P (decodeBlock w a) (decodeBlock w b)).card : ℝ) *
          ((2 : ℝ) ^ γ) ^ S.card
        ≤ (∑ p ∈ badPairs,
            ((W.filter fun w ↦ decodeBlock w a = p.1 ∧ decodeBlock w b = p.2).card : ℝ)) *
            ((2 : ℝ) ^ γ) ^ S.card :=
          mul_le_mul_of_nonneg_right h1r (by positivity)
      _ = ∑ p ∈ badPairs,
            ((W.filter fun w ↦ decodeBlock w a = p.1 ∧ decodeBlock w b = p.2).card : ℝ) *
              ((2 : ℝ) ^ γ) ^ S.card := Finset.sum_mul ..
      _ ≤ ∑ _p ∈ badPairs, (W.card : ℝ) := Finset.sum_le_sum fun p _ ↦ hfiber p
      _ = (badPairs.card : ℝ) * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Algebra: `2^t / (2^γ)^(h + t) ≤ 1 / (2^(2h))^(γ - 1/2)`.
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ γ) ^ S.card := by positivity
  have hpow_den : (0 : ℝ) < (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2) := by positivity
  have hpow_cmp : (2 ^ S_b.card : ℝ) * (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2) ≤
      ((2 : ℝ) ^ γ) ^ S.card := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h1 : (2 ^ S_b.card : ℝ) = (2 : ℝ) ^ (S_b.card : ℝ) := (Real.rpow_natCast 2 _).symm
    have h2 : (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2) = (2 : ℝ) ^ ((2 * (h : ℝ)) * (γ - 1 / 2)) := by
      rw [show (2 ^ (2 * h) : ℝ) = (2 : ℝ) ^ ((2 * h : ℕ) : ℝ) from (Real.rpow_natCast 2 _).symm,
        ← Real.rpow_mul h2pos.le]
      push_cast; rfl
    have h3 : ((2 : ℝ) ^ γ) ^ S.card = (2 : ℝ) ^ (γ * ((h : ℝ) + (S_b.card : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le, hS_card]
      push_cast; rfl
    rw [h1, h2, h3, ← Real.rpow_add h2pos]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have htr : (S_b.card : ℝ) ≤ (h : ℝ) := by exact_mod_cast ht_le
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ hpow_den]
  have hstep1 : ((W.filter fun w ↦ P (decodeBlock w a) (decodeBlock w b)).card : ℝ) *
      ((2 : ℝ) ^ γ) ^ S.card ≤ (2 ^ S_b.card : ℝ) * s * (W.card : ℝ) :=
    hsum_le.trans (mul_le_mul_of_nonneg_right hbad_card (Nat.cast_nonneg _))
  have hstep2 : ((W.filter fun w ↦ P (decodeBlock w a) (decodeBlock w b)).card : ℝ) *
      ((2 ^ S_b.card : ℝ) * (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2)) ≤
      (2 ^ S_b.card : ℝ) * s * (W.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hpow_cmp (Nat.cast_nonneg _)).trans hstep1
  have h2t_pos : (0 : ℝ) < (2 ^ S_b.card : ℝ) := by positivity
  have hstep3 : (2 ^ S_b.card : ℝ) *
      (((W.filter fun w ↦ P (decodeBlock w a) (decodeBlock w b)).card : ℝ) *
        (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2)) ≤
      (2 ^ S_b.card : ℝ) * ((W.card : ℝ) * s) := by linarith
  exact le_of_mul_le_mul_left hstep3 h2t_pos

/-- General non-edge counting bound on any `γ`-subcube-like rectangle (`1/2 ≤ γ ≤ 1`):
if `G` is symmetrically `s`-almost-complete (`0 ≤ s`), `a ≠ b`, and at least one of `a, b` is
unfixed on at least one side (`a ∉ blocksOf J ∨ b ∉ blocksOf J ∨ a ∉ blocksOf I ∨ b ∉ blocksOf I`),
then the fraction of non-edges `(a, x_a, y_a) ≁ (b, x_b, y_b)` in `X × Y` is at most
`s / (2 ^ (2 * h)) ^ (γ - 1 / 2)`. At `γ = 0.95` (`19/20`), this equals `s / n^0.45`. -/
theorem nonEdge_count_le_of_unfixed {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s γ : ℝ}
    (hG : IsSymAlmostComplete G s) (hs0 : 0 ≤ s) (hγ_hi : γ ≤ 1)
    {X Y : Finset (Fin (k * h) → Fin 2)} {I J : Finset (Fin (k * h))}
    (hrect : IsSubcubeLikeRect γ X Y I J) {a b : Fin k} (hab : a ≠ b)
    (hunfix : a ∉ blocksOf J ∨ b ∉ blocksOf J ∨ a ∉ blocksOf I ∨ b ∉ blocksOf I)
    [DecidablePred fun p : (Fin (k * h) → Fin 2) × (Fin (k * h) → Fin 2) ↦
      ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
        (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))] :
    (((X ×ˢ Y).filter fun p ↦
      ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
        (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))).card : ℝ) ≤
      (X.card : ℝ) * (Y.card : ℝ) * (s / (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2)) := by
  classical
  obtain ⟨_, _, hXfix, hYfix, hXsp, hYsp⟩ := hrect
  have hY_side : ∀ (c d : Fin k), c ≠ d → c ∉ blocksOf J →
      (((X ×ˢ Y).filter fun p ↦
        ¬ G.Adj (mkHalfVertex c (decodeBlock p.1 c) (decodeBlock p.2 c))
          (mkHalfVertex d (decodeBlock p.1 d) (decodeBlock p.2 d))).card : ℝ) ≤
      (X.card : ℝ) * (Y.card : ℝ) * (s / (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2)) := by
    intro c d hcd hcJ
    have hsplit : ((X ×ˢ Y).filter fun p ↦
        ¬ G.Adj (mkHalfVertex c (decodeBlock p.1 c) (decodeBlock p.2 c))
          (mkHalfVertex d (decodeBlock p.1 d) (decodeBlock p.2 d))).card =
        ∑ x ∈ X, (Y.filter fun y ↦
          ¬ G.Adj (mkHalfVertex c (decodeBlock x c) (decodeBlock y c))
            (mkHalfVertex d (decodeBlock x d) (decodeBlock y d))).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsplit, Nat.cast_sum]
    calc ∑ x ∈ X, ((Y.filter fun y ↦
            ¬ G.Adj (mkHalfVertex c (decodeBlock x c) (decodeBlock y c))
              (mkHalfVertex d (decodeBlock x d) (decodeBlock y d))).card : ℝ)
        ≤ ∑ _x ∈ X, (Y.card : ℝ) * (s / (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          refine card_filter_bad_pair_le_of_spread hγ_hi hs0 hYfix hYsp hcd hcJ
            (fun u_c u_d ↦ ¬ G.Adj (mkHalfVertex c (decodeBlock x c) u_c)
              (mkHalfVertex d (decodeBlock x d) u_d)) ?_
          intro u_d _
          have hfilt : (Finset.univ.filter fun u_c : Fin h → Bool ↦
              ¬ G.Adj (mkHalfVertex c (decodeBlock x c) u_c)
                (mkHalfVertex d (decodeBlock x d) u_d)) =
              (Finset.univ.filter fun u_c : Fin h → Bool ↦
                ¬ G.Adj (mkHalfVertex d (decodeBlock x d) u_d)
                  (mkHalfVertex c (decodeBlock x c) u_c)) := by
            ext u_c; simp [G.adj_comm]
          rw [hfilt]
          exact hG.toIsAlmostComplete.card_nonAdj_right_le hcd.symm
            (decodeBlock x d) u_d (decodeBlock x c)
      _ = (X.card : ℝ) * (Y.card : ℝ) * (s / (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hX_side : ∀ (c d : Fin k), c ≠ d → c ∉ blocksOf I →
      (((X ×ˢ Y).filter fun p ↦
        ¬ G.Adj (mkHalfVertex c (decodeBlock p.1 c) (decodeBlock p.2 c))
          (mkHalfVertex d (decodeBlock p.1 d) (decodeBlock p.2 d))).card : ℝ) ≤
      (X.card : ℝ) * (Y.card : ℝ) * (s / (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2)) := by
    intro c d hcd hcI
    have hsplit : ((X ×ˢ Y).filter fun p ↦
        ¬ G.Adj (mkHalfVertex c (decodeBlock p.1 c) (decodeBlock p.2 c))
          (mkHalfVertex d (decodeBlock p.1 d) (decodeBlock p.2 d))).card =
        ∑ y ∈ Y, (X.filter fun x ↦
          ¬ G.Adj (mkHalfVertex c (decodeBlock x c) (decodeBlock y c))
            (mkHalfVertex d (decodeBlock x d) (decodeBlock y d))).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsplit, Nat.cast_sum]
    calc ∑ y ∈ Y, ((X.filter fun x ↦
            ¬ G.Adj (mkHalfVertex c (decodeBlock x c) (decodeBlock y c))
              (mkHalfVertex d (decodeBlock x d) (decodeBlock y d))).card : ℝ)
        ≤ ∑ _y ∈ Y, (X.card : ℝ) * (s / (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2)) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          refine card_filter_bad_pair_le_of_spread hγ_hi hs0 hXfix hXsp hcd hcI
            (fun u_c u_d ↦ ¬ G.Adj (mkHalfVertex c u_c (decodeBlock y c))
              (mkHalfVertex d u_d (decodeBlock y d))) ?_
          intro u_d _
          have hfilt : (Finset.univ.filter fun u_c : Fin h → Bool ↦
              ¬ G.Adj (mkHalfVertex c u_c (decodeBlock y c))
                (mkHalfVertex d u_d (decodeBlock y d))) =
              (Finset.univ.filter fun u_c : Fin h → Bool ↦
                ¬ G.Adj (mkHalfVertex d u_d (decodeBlock y d))
                  (mkHalfVertex c u_c (decodeBlock y c))) := by
            ext u_c; simp [G.adj_comm]
          rw [hfilt]
          exact hG.card_nonAdj_left_le hcd.symm u_d (decodeBlock y d) (decodeBlock y c)
      _ = (X.card : ℝ) * (Y.card : ℝ) * (s / (2 ^ (2 * h) : ℝ) ^ (γ - 1 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hswap_filt : ((X ×ˢ Y).filter fun p ↦
      ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
        (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))) =
      ((X ×ˢ Y).filter fun p ↦
        ¬ G.Adj (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))
          (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))) := by
    ext p; simp [G.adj_comm]
  rcases hunfix with haJ | hbJ | haI | hbI
  · convert hY_side a b hab haJ
  · rw [hswap_filt]; convert hY_side b a hab.symm hbJ
  · convert hX_side a b hab haI
  · rw [hswap_filt]; convert hX_side b a hab.symm hbI

end SpreadNonEdge


section RepairedTheorem62

/-- **Repaired Claim 6.4 (`claim:some-unfixed`, `sec-binCliqueRandComm.tex:70-81`, at `γ = 0.95`)**:
On any `0.95`-subcube-like leaf `ℓ` of a partition tree where `{a, b} ⊈ blocksOf ℓ.I ∪ blocksOf ℓ.J`
(`a ≠ b`), if `G` is symmetrically `s`-almost-complete (`0 ≤ s`), then the number of inputs
`(x, y) ∈ ℓ.X × ℓ.Y` for which `(a, x_a, y_a) ≁ (b, x_b, y_b)` is at most
`|ℓ.X| * |ℓ.Y| * s / n^0.45`. -/
theorem claim_some_unfixed {k h : ℕ} {O : Type*}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s : ℝ}
    (hG : IsSymAlmostComplete G s) (hs0 : 0 ≤ s)
    (ℓ : SubcubeLeaf (k * h) O)
    (hrect : IsSubcubeLikeRect (19 / 20 : ℝ) ℓ.X ℓ.Y ℓ.I ℓ.J)
    {a b : Fin k} (hab : a ≠ b)
    (hsafe : ¬ (a ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J ∧ b ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J))
    [DecidablePred fun p : (Fin (k * h) → Fin 2) × (Fin (k * h) → Fin 2) ↦
      ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
        (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))] :
    (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦
      ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
        (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))).card : ℝ) ≤
      (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) * (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) := by
  have hunfix : a ∉ blocksOf ℓ.J ∨ b ∉ blocksOf ℓ.J ∨ a ∉ blocksOf ℓ.I ∨ b ∉ blocksOf ℓ.I := by
    by_contra hall
    push Not at hall
    exact hsafe ⟨Finset.mem_union_right _ hall.1, Finset.mem_union_right _ hall.2.1⟩
  have h := nonEdge_count_le_of_unfixed hG hs0 (γ := 19 / 20) (by norm_num)
    hrect hab hunfix
  norm_num at h
  exact h

/-- First-entry antichain `T(a, b, d)`: nodes `v` in `T` with `|v.I| + |v.J| ≤ d` where
`{a, b} ⊆ blocksOf v.I ∪ blocksOf v.J` first holds along root-to-leaf paths. -/
@[expose] def firstEntryNodes {k h : ℕ} {O : Type*} (a b : Fin k) (d : ℕ) :
    SubcubeTree (k * h) O → List (SubcubeTree (k * h) O)
  | .leaf X Y I J out =>
    if I.card + J.card ≤ d ∧ a ∈ blocksOf I ∪ blocksOf J ∧ b ∈ blocksOf I ∪ blocksOf J then
      [.leaf X Y I J out]
    else []
  | .alice X Y I J cs =>
    if I.card + J.card ≤ d then
      if a ∈ blocksOf I ∪ blocksOf J ∧ b ∈ blocksOf I ∪ blocksOf J then
        [.alice X Y I J cs]
      else cs.flatMap (firstEntryNodes a b d)
    else []
  | .bob X Y I J cs =>
    if I.card + J.card ≤ d then
      if a ∈ blocksOf I ∪ blocksOf J ∧ b ∈ blocksOf I ∪ blocksOf J then
        [.bob X Y I J cs]
      else cs.flatMap (firstEntryNodes a b d)
    else []

theorem firstEntryNodes_mem_props {k h : ℕ} {O : Type*} {γ : ℝ}
    {f : (Fin (k * h) → Fin 2) → (Fin (k * h) → Fin 2) → O} {a b : Fin k} {d : ℕ} :
    ∀ {T : SubcubeTree (k * h) O}, T.Valid γ f →
      ∀ v ∈ firstEntryNodes a b d T,
        v.Valid γ f ∧ v.X ⊆ T.X ∧ v.Y ⊆ T.Y ∧ v.I.card + v.J.card ≤ d ∧
        a ∈ blocksOf v.I ∪ blocksOf v.J ∧ b ∈ blocksOf v.I ∪ blocksOf v.J
  | .leaf X Y I J out, hT, v, hv => by
    simp only [firstEntryNodes] at hv
    split_ifs at hv with h
    · rw [List.mem_singleton] at hv; subst hv
      exact ⟨hT, Finset.Subset.rfl, Finset.Subset.rfl, h.1, h.2.1, h.2.2⟩
    · cases hv
  | .alice X Y I J cs, .alice hrect hcV hcs hpw hcov, v, hv => by
    simp only [firstEntryNodes] at hv
    split_ifs at hv with hd hab
    · rw [List.mem_singleton] at hv; subst hv
      exact ⟨.alice hrect hcV hcs hpw hcov, Finset.Subset.rfl, Finset.Subset.rfl, hd, hab.1, hab.2⟩
    · rw [List.mem_flatMap] at hv
      obtain ⟨c, hc, hvc⟩ := hv
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := firstEntryNodes_mem_props (hcV c hc) v hvc
      obtain ⟨hcX, hcY, _, _⟩ := hcs c hc
      exact ⟨h1, h2.trans hcX, hcY ▸ h3, h4, h5, h6⟩
    · cases hv
  | .bob X Y I J cs, .bob hrect hcV hcs hpw hcov, v, hv => by
    simp only [firstEntryNodes] at hv
    split_ifs at hv with hd hab
    · rw [List.mem_singleton] at hv; subst hv
      exact ⟨.bob hrect hcV hcs hpw hcov, Finset.Subset.rfl, Finset.Subset.rfl, hd, hab.1, hab.2⟩
    · rw [List.mem_flatMap] at hv
      obtain ⟨c, hc, hvc⟩ := hv
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := firstEntryNodes_mem_props (hcV c hc) v hvc
      obtain ⟨hcX, hcY, _, _⟩ := hcs c hc
      exact ⟨h1, hcX ▸ h2, h3.trans hcY, h4, h5, h6⟩
    · cases hv

/-- Key first-entry property: if `{a, b} ⊈ blocksOf T.I ∪ blocksOf T.J`, then every node
`v ∈ firstEntryNodes a b d T` has at least one of `a, b` unfixed on at least one player's side! -/
theorem firstEntryNodes_has_unfixed {k h : ℕ} {O : Type*} {γ : ℝ}
    {f : (Fin (k * h) → Fin 2) → (Fin (k * h) → Fin 2) → O} {a b : Fin k} {d : ℕ} :
    ∀ {T : SubcubeTree (k * h) O}, T.Valid γ f →
      ¬ (a ∈ blocksOf T.I ∪ blocksOf T.J ∧ b ∈ blocksOf T.I ∪ blocksOf T.J) →
      ∀ v ∈ firstEntryNodes a b d T,
        a ∉ blocksOf v.J ∨ b ∉ blocksOf v.J ∨ a ∉ blocksOf v.I ∨ b ∉ blocksOf v.I
  | .leaf X Y I J out, _, hnot, v, hv => by
    simp only [firstEntryNodes] at hv
    split_ifs at hv with h
    · exact absurd h.2 hnot
    · cases hv
  | .alice X Y I J cs, .alice _ hcV hcs _ _, hnot, v, hv => by
    simp only [firstEntryNodes, SubcubeTree.I, SubcubeTree.J] at hv hnot
    by_cases hd : I.card + J.card ≤ d
    · simp only [hd, ↓reduceIte, hnot] at hv
      rw [List.mem_flatMap] at hv
      obtain ⟨c, hc, hvc⟩ := hv
      by_cases hcab : a ∈ blocksOf c.I ∪ blocksOf c.J ∧ b ∈ blocksOf c.I ∪ blocksOf c.J
      · have hvc_eq : v = c := by
          cases c with
          | leaf X' Y' I' J' out' =>
            simp only [firstEntryNodes] at hvc
            split_ifs at hvc with h
            · exact List.mem_singleton.1 hvc
            · cases hvc
          | alice X' Y' I' J' cs' =>
            simp only [firstEntryNodes] at hvc
            split_ifs at hvc with hd' hab'
            · exact List.mem_singleton.1 hvc
            · exact absurd hcab hab'
            · cases hvc
          | bob X' Y' I' J' cs' =>
            simp only [firstEntryNodes] at hvc
            split_ifs at hvc with hd' hab'
            · exact List.mem_singleton.1 hvc
            · exact absurd hcab hab'
            · cases hvc
        subst hvc_eq
        have hcJ : v.J = J := (hcs v hc).2.2.2
        by_contra hall
        push Not at hall
        exact hnot ⟨Finset.mem_union_right _ (hcJ ▸ hall.1),
          Finset.mem_union_right _ (hcJ ▸ hall.2.1)⟩
      · exact firstEntryNodes_has_unfixed (hcV c hc) hcab v hvc
    · simp only [hd, ↓reduceIte] at hv; cases hv
  | .bob X Y I J cs, .bob _ hcV hcs _ _, hnot, v, hv => by
    simp only [firstEntryNodes, SubcubeTree.I_bob, SubcubeTree.J_bob] at hv hnot
    by_cases hd : I.card + J.card ≤ d
    · simp only [hd, ↓reduceIte, hnot] at hv
      rw [List.mem_flatMap] at hv
      obtain ⟨c, hc, hvc⟩ := hv
      by_cases hcab : a ∈ blocksOf c.I ∪ blocksOf c.J ∧ b ∈ blocksOf c.I ∪ blocksOf c.J
      · have hvc_eq : v = c := by
          cases c with
          | leaf X' Y' I' J' out' =>
            simp only [firstEntryNodes] at hvc
            split_ifs at hvc with h
            · exact List.mem_singleton.1 hvc
            · cases hvc
          | alice X' Y' I' J' cs' =>
            simp only [firstEntryNodes] at hvc
            split_ifs at hvc with hd' hab'
            · exact List.mem_singleton.1 hvc
            · exact absurd hcab hab'
            · cases hvc
          | bob X' Y' I' J' cs' =>
            simp only [firstEntryNodes] at hvc
            split_ifs at hvc with hd' hab'
            · exact List.mem_singleton.1 hvc
            · exact absurd hcab hab'
            · cases hvc
        subst hvc_eq
        have hcI : v.I = I := (hcs v hc).2.2.1
        by_contra hall
        push Not at hall
        exact hnot ⟨Finset.mem_union_left _ (hcI ▸ hall.2.2.1),
          Finset.mem_union_left _ (hcI ▸ hall.2.2.2)⟩
      · exact firstEntryNodes_has_unfixed (hcV c hc) hcab v hvc
    · simp only [hd, ↓reduceIte] at hv; cases hv

private theorem pairwise_mem_and {α : Type*} {r : α → α → Prop} {l : List α}
    (hpw : l.Pairwise r) : l.Pairwise fun a b ↦ a ∈ l ∧ b ∈ l ∧ r a b := by
  induction l with
  | nil => simp
  | cons a l' ih =>
    rw [List.pairwise_cons] at hpw ⊢
    refine ⟨fun b hb ↦ ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hb, hpw.1 b hb⟩,
      (ih hpw.2).imp fun h ↦
        ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2.1, h.2.2⟩⟩

private theorem pairwise_flatMap_rel {α β : Type*} {r : β → β → Prop}
    {f : α → List β} {l : List α}
    (hl : ∀ a ∈ l, (f a).Pairwise r)
    (hcross : l.Pairwise fun a₁ a₂ ↦ ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, r b₁ b₂) :
    (l.flatMap f).Pairwise r := by
  induction l with
  | nil => simp
  | cons a l' ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hcross
    refine ⟨hl a (List.mem_cons_self ..),
      ih (fun a' ha' ↦ hl a' (List.mem_cons_of_mem _ ha')) hcross.2, ?_⟩
    intro b₁ hb₁ b₂ hb₂
    rw [List.mem_flatMap] at hb₂
    obtain ⟨a₂, ha₂, hb₂'⟩ := hb₂
    exact hcross.1 a₂ ha₂ b₁ hb₁ b₂ hb₂'

theorem firstEntryNodes_pairwise_disjoint {k h : ℕ} {O : Type*} {γ : ℝ}
    {f : (Fin (k * h) → Fin 2) → (Fin (k * h) → Fin 2) → O} {a b : Fin k} {d : ℕ} :
    ∀ {T : SubcubeTree (k * h) O}, T.Valid γ f →
      (firstEntryNodes a b d T).Pairwise fun v₁ v₂ ↦ Disjoint (v₁.X ×ˢ v₁.Y) (v₂.X ×ˢ v₂.Y)
  | .leaf X Y I J out, _ => by
    simp only [firstEntryNodes]; split_ifs <;> simp
  | .alice X Y I J cs, .alice _ hcV _ hpw _ => by
    simp only [firstEntryNodes]
    split_ifs
    · simp
    · refine pairwise_flatMap_rel (fun c hc ↦ firstEntryNodes_pairwise_disjoint (hcV c hc)) ?_
      exact (pairwise_mem_and hpw).imp fun {c₁ c₂} ⟨hc₁, hc₂, hdisj⟩ v₁ hv₁ v₂ hv₂ ↦
        Finset.disjoint_left.2 fun p hp1 hp2 ↦
          Finset.disjoint_left.1 hdisj
            ((firstEntryNodes_mem_props (hcV c₁ hc₁) v₁ hv₁).2.1 (Finset.mem_product.1 hp1).1)
            ((firstEntryNodes_mem_props (hcV c₂ hc₂) v₂ hv₂).2.1 (Finset.mem_product.1 hp2).1)
    · simp
  | .bob X Y I J cs, .bob _ hcV _ hpw _ => by
    simp only [firstEntryNodes]
    split_ifs
    · simp
    · refine pairwise_flatMap_rel (fun c hc ↦ firstEntryNodes_pairwise_disjoint (hcV c hc)) ?_
      exact (pairwise_mem_and hpw).imp fun {c₁ c₂} ⟨hc₁, hc₂, hdisj⟩ v₁ hv₁ v₂ hv₂ ↦
        Finset.disjoint_left.2 fun p hp1 hp2 ↦
          Finset.disjoint_left.1 hdisj
            ((firstEntryNodes_mem_props (hcV c₁ hc₁) v₁ hv₁).2.2.1 (Finset.mem_product.1 hp1).2)
            ((firstEntryNodes_mem_props (hcV c₂ hc₂) v₂ hv₂).2.2.1 (Finset.mem_product.1 hp2).2)
    · simp

theorem exists_firstEntry_covering_leaf {k h : ℕ} {O : Type*} {γ : ℝ}
    {f : (Fin (k * h) → Fin 2) → (Fin (k * h) → Fin 2) → O} {a b : Fin k} {d : ℕ} :
    ∀ {T : SubcubeTree (k * h) O}, T.Valid γ f →
      ∀ ℓ ∈ T.leaves, ℓ.I.card + ℓ.J.card ≤ d →
        a ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J → b ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J →
        ∃ v ∈ firstEntryNodes a b d T, ℓ.X ⊆ v.X ∧ ℓ.Y ⊆ v.Y
  | .leaf X Y I J out, _, ℓ, hℓ, hd, ha, hb => by
    rw [SubcubeTree.leaves_leaf, List.mem_singleton] at hℓ
    subst hℓ
    refine ⟨.leaf X Y I J out, ?_, Finset.Subset.rfl, Finset.Subset.rfl⟩
    simp [firstEntryNodes, hd, ha, hb]
  | .alice X Y I J cs, hT@(.alice _ hcV _ _ _), ℓ, hℓ, hd, ha, hb => by
    have hprops := SubcubeTree.valid_leaf_props hT ℓ hℓ
    have hTd : I.card + J.card ≤ d :=
      (Nat.add_le_add (Finset.card_le_card hprops.2.2.2.1)
        (Finset.card_le_card hprops.2.2.2.2.1)).trans hd
    simp only [firstEntryNodes, hTd, ↓reduceIte]
    split_ifs with hab
    · exact ⟨.alice X Y I J cs, List.mem_singleton.2 rfl, hprops.2.1, hprops.2.2.1⟩
    · rw [SubcubeTree.leaves_alice, List.mem_flatMap] at hℓ
      obtain ⟨c, hc, hℓc⟩ := hℓ
      obtain ⟨v, hv, hvX, hvY⟩ := exists_firstEntry_covering_leaf (hcV c hc) ℓ hℓc hd ha hb
      exact ⟨v, List.mem_flatMap.2 ⟨c, hc, hv⟩, hvX, hvY⟩
  | .bob X Y I J cs, hT@(.bob _ hcV _ _ _), ℓ, hℓ, hd, ha, hb => by
    have hprops := SubcubeTree.valid_leaf_props hT ℓ hℓ
    have hTd : I.card + J.card ≤ d :=
      (Nat.add_le_add (Finset.card_le_card hprops.2.2.2.1)
        (Finset.card_le_card hprops.2.2.2.2.1)).trans hd
    simp only [firstEntryNodes, hTd, ↓reduceIte]
    split_ifs with hab
    · exact ⟨.bob X Y I J cs, List.mem_singleton.2 rfl, hprops.2.1, hprops.2.2.1⟩
    · rw [SubcubeTree.leaves_bob, List.mem_flatMap] at hℓ
      obtain ⟨c, hc, hℓc⟩ := hℓ
      obtain ⟨v, hv, hvX, hvY⟩ := exists_firstEntry_covering_leaf (hcV c hc) ℓ hℓc hd ha hb
      exact ⟨v, List.mem_flatMap.2 ⟨c, hc, hv⟩, hvX, hvY⟩

private theorem pairwise_disjoint_of_ne {α β : Type*} {f : α → Finset β} {l : List α}
    (hpw : l.Pairwise fun a b ↦ Disjoint (f a) (f b)) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Disjoint (f a) (f b) := by
  induction l with
  | nil => cases ha
  | cons c l' ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hne
    · exact hpw.1 b hb'
    · exact (hpw.1 a ha').symm
    · exact ih hpw.2 ha' hb'

/-- Every `(x, y) ∈ T.X × T.Y` has a single set `D* ⊆ Fin k` of size at most `d` containing every
pair `(a, b)` for which `(x, y)` lies in some node of `firstEntryNodes a b d T`. -/
theorem exists_active_blocks_le {k h : ℕ} {O : Type*} {γ : ℝ}
    {f : (Fin (k * h) → Fin 2) → (Fin (k * h) → Fin 2) → O} {d : ℕ} :
    ∀ {T : SubcubeTree (k * h) O}, T.Valid γ f → T.I.card + T.J.card ≤ d →
      ∀ x ∈ T.X, ∀ y ∈ T.Y,
        ∃ Dstar : Finset (Fin k),
          blocksOf T.I ∪ blocksOf T.J ⊆ Dstar ∧ Dstar.card ≤ d ∧
          ∀ a b : Fin k, (∃ v ∈ firstEntryNodes a b d T, x ∈ v.X ∧ y ∈ v.Y) →
            a ∈ Dstar ∧ b ∈ Dstar
  | .leaf X Y I J out, _, hd, _, _, _, _ => by
    refine ⟨blocksOf I ∪ blocksOf J, Finset.Subset.rfl, ?_, ?_⟩
    · exact (Finset.card_union_le _ _).trans
        ((Nat.add_le_add (card_blocksOf_le I) (card_blocksOf_le J)).trans hd)
    · rintro a b ⟨v, hv, _, _⟩
      simp only [firstEntryNodes] at hv
      split_ifs at hv with h
      · exact ⟨h.2.1, h.2.2⟩
      · cases hv
  | .alice X Y I J cs, .alice _ hcV hcs hpw hcov, hd, x, hx, y, hy => by
    simp only [SubcubeTree.I, SubcubeTree.J] at hd
    obtain ⟨c, hc, hxc⟩ := hcov x hx
    obtain ⟨_, hcY, hcI, hcJ⟩ := hcs c hc
    have huniq : ∀ c' ∈ cs, x ∈ c'.X → c' = c := by
      intro c' hc' hxc'
      by_contra hne
      have hdisj : Disjoint c'.X c.X :=
        pairwise_disjoint_of_ne hpw hc' hc hne
      exact Finset.disjoint_left.1 hdisj hxc' hxc
    by_cases hcd : c.I.card + c.J.card ≤ d
    · obtain ⟨Dstar, hDsub, hDcard, hDhit⟩ :=
        exists_active_blocks_le (hcV c hc) hcd x hxc y (hcY.symm ▸ hy)
      have hDT_sub : blocksOf I ∪ blocksOf J ⊆ Dstar :=
        (Finset.union_subset_union (blocksOf_mono hcI) (hcJ ▸ Finset.Subset.rfl)).trans hDsub
      refine ⟨Dstar, hDT_sub, hDcard, ?_⟩
      rintro a b ⟨v, hv, hxv, hyv⟩
      simp only [firstEntryNodes, hd, ↓reduceIte] at hv
      split_ifs at hv with hab
      · exact ⟨hDT_sub hab.1, hDT_sub hab.2⟩
      · rw [List.mem_flatMap] at hv
        obtain ⟨c', hc', hvc'⟩ := hv
        have hxc' : x ∈ c'.X := (firstEntryNodes_mem_props (hcV c' hc') v hvc').2.1 hxv
        have hcc' : c' = c := huniq c' hc' hxc'
        subst hcc'
        exact hDhit a b ⟨v, hvc', hxv, hyv⟩
    · refine ⟨blocksOf I ∪ blocksOf J, Finset.Subset.rfl, ?_, ?_⟩
      · exact (Finset.card_union_le _ _).trans
          ((Nat.add_le_add (card_blocksOf_le I) (card_blocksOf_le J)).trans hd)
      · rintro a b ⟨v, hv, hxv, _⟩
        simp only [firstEntryNodes, hd, ↓reduceIte] at hv
        split_ifs at hv with hab
        · exact hab
        · rw [List.mem_flatMap] at hv
          obtain ⟨c', hc', hvc'⟩ := hv
          have hxc' : x ∈ c'.X := (firstEntryNodes_mem_props (hcV c' hc') v hvc').2.1 hxv
          have hcc' : c' = c := huniq c' hc' hxc'
          subst hcc'
          exfalso
          cases c' with
          | leaf _ _ _ _ _ =>
            simp only [SubcubeTree.I_leaf, SubcubeTree.J_leaf] at hcd
            simp only [firstEntryNodes, hcd, false_and, ↓reduceIte] at hvc'
            cases hvc'
          | alice _ _ _ _ _ =>
            simp only [SubcubeTree.I_alice, SubcubeTree.J_alice] at hcd
            simp only [firstEntryNodes, hcd, ↓reduceIte] at hvc'
            cases hvc'
          | bob _ _ _ _ _ =>
            simp only [SubcubeTree.I_bob, SubcubeTree.J_bob] at hcd
            simp only [firstEntryNodes, hcd, ↓reduceIte] at hvc'
            cases hvc'
  | .bob X Y I J cs, .bob _ hcV hcs hpw hcov, hd, x, hx, y, hy => by
    simp only [SubcubeTree.I_bob, SubcubeTree.J_bob] at hd
    obtain ⟨c, hc, hyc⟩ := hcov y hy
    obtain ⟨hcX, _, hcI, hcJ⟩ := hcs c hc
    have huniq : ∀ c' ∈ cs, y ∈ c'.Y → c' = c := by
      intro c' hc' hyc'
      by_contra hne
      have hdisj : Disjoint c'.Y c.Y :=
        pairwise_disjoint_of_ne hpw hc' hc hne
      exact Finset.disjoint_left.1 hdisj hyc' hyc
    by_cases hcd : c.I.card + c.J.card ≤ d
    · obtain ⟨Dstar, hDsub, hDcard, hDhit⟩ :=
        exists_active_blocks_le (hcV c hc) hcd x (hcX.symm ▸ hx) y hyc
      have hDT_sub : blocksOf I ∪ blocksOf J ⊆ Dstar :=
        (Finset.union_subset_union (hcI ▸ Finset.Subset.rfl) (blocksOf_mono hcJ)).trans hDsub
      refine ⟨Dstar, hDT_sub, hDcard, ?_⟩
      rintro a b ⟨v, hv, hxv, hyv⟩
      simp only [firstEntryNodes, hd, ↓reduceIte] at hv
      split_ifs at hv with hab
      · exact ⟨hDT_sub hab.1, hDT_sub hab.2⟩
      · rw [List.mem_flatMap] at hv
        obtain ⟨c', hc', hvc'⟩ := hv
        have hyc' : y ∈ c'.Y := (firstEntryNodes_mem_props (hcV c' hc') v hvc').2.2.1 hyv
        have hcc' : c' = c := huniq c' hc' hyc'
        subst hcc'
        exact hDhit a b ⟨v, hvc', hxv, hyv⟩
    · refine ⟨blocksOf I ∪ blocksOf J, Finset.Subset.rfl, ?_, ?_⟩
      · exact (Finset.card_union_le _ _).trans
          ((Nat.add_le_add (card_blocksOf_le I) (card_blocksOf_le J)).trans hd)
      · rintro a b ⟨v, hv, _, hyv⟩
        simp only [firstEntryNodes, hd, ↓reduceIte] at hv
        split_ifs at hv with hab
        · exact hab
        · rw [List.mem_flatMap] at hv
          obtain ⟨c', hc', hvc'⟩ := hv
          have hyc' : y ∈ c'.Y := (firstEntryNodes_mem_props (hcV c' hc') v hvc').2.2.1 hyv
          have hcc' : c' = c := huniq c' hc' hyc'
          subst hcc'
          exfalso
          cases c' with
          | leaf _ _ _ _ _ =>
            simp only [SubcubeTree.I_leaf, SubcubeTree.J_leaf] at hcd
            simp only [firstEntryNodes, hcd, false_and, ↓reduceIte] at hvc'
            cases hvc'
          | alice _ _ _ _ _ =>
            simp only [SubcubeTree.I_alice, SubcubeTree.J_alice] at hcd
            simp only [firstEntryNodes, hcd, ↓reduceIte] at hvc'
            cases hvc'
          | bob _ _ _ _ _ =>
            simp only [SubcubeTree.I_bob, SubcubeTree.J_bob] at hcd
            simp only [firstEntryNodes, hcd, ↓reduceIte] at hvc'
            cases hvc'

/-- **Repaired Claim 6.5 (`claim:all-fixed`, `sec-binCliqueRandComm.tex:89-109`, at `γ = 0.95`)**:
For any valid `0.95`-subcube-like tree `T` with `T.I = T.J = ∅`, any symmetrically
`s`-almost-complete graph `G` (`0 ≤ s`), any `d : ℕ`, and any distinct blocks `a ≠ b : Fin k`,
the total number of non-edges `(a, x_a, y_a) ≁ (b, x_b, y_b)` across all bounded-cost first-entry
rectangles `v ∈ firstEntryNodes a b d T` is at most `(s / n^0.45) * ∑_{v ∈ firstEntryNodes a b d T}
|v.X| * |v.Y|`. -/
theorem claim_all_fixed {k h : ℕ} {O : Type*}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s : ℝ}
    (hG : IsSymAlmostComplete G s) (hs0 : 0 ≤ s)
    {f : (Fin (k * h) → Fin 2) → (Fin (k * h) → Fin 2) → O}
    {T : SubcubeTree (k * h) O} (hT : T.Valid (19 / 20 : ℝ) f)
    (hTI : T.I = ∅) (hTJ : T.J = ∅)
    (d : ℕ) {a b : Fin k} (hab : a ≠ b)
    [DecidablePred fun p : (Fin (k * h) → Fin 2) × (Fin (k * h) → Fin 2) ↦
      ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
        (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))] :
    ((firstEntryNodes a b d T).map fun v ↦
      (((v.X ×ˢ v.Y).filter fun p ↦
        ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
          (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))).card : ℝ)).sum ≤
      (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) *
        ((firstEntryNodes a b d T).map fun v ↦ (v.X.card : ℝ) * (v.Y.card : ℝ)).sum := by
  have hnot : ¬ (a ∈ blocksOf T.I ∪ blocksOf T.J ∧ b ∈ blocksOf T.I ∪ blocksOf T.J) := by
    simp [hTI, hTJ, blocksOf]
  have hbound : ∀ v ∈ firstEntryNodes a b d T,
      (((v.X ×ˢ v.Y).filter fun p ↦
        ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
          (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))).card : ℝ) ≤
        (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) * ((v.X.card : ℝ) * (v.Y.card : ℝ)) := by
    intro v hv
    have hvV := (firstEntryNodes_mem_props hT v hv).1
    have hunfix := firstEntryNodes_has_unfixed hT hnot v hv
    have h1 := nonEdge_count_le_of_unfixed hG hs0 (γ := 19 / 20) (by norm_num)
      (SubcubeTree.valid_isSubcubeLikeRect hvV) hab hunfix
    norm_num at h1
    linarith
  have hlist : ∀ (L : List (SubcubeTree (k * h) O)),
      (∀ v ∈ L,
        (((v.X ×ˢ v.Y).filter fun p ↦
          ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
            (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))).card : ℝ) ≤
        (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) * ((v.X.card : ℝ) * (v.Y.card : ℝ))) →
      (L.map fun v ↦
        (((v.X ×ˢ v.Y).filter fun p ↦
          ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
            (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))).card : ℝ)).sum ≤
      (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) *
        (L.map fun v ↦ (v.X.card : ℝ) * (v.Y.card : ℝ)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons v L' ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact add_le_add (hL v (List.mem_cons_self ..))
        (ih fun v' hv' ↦ hL v' (List.mem_cons_of_mem _ hv'))
  exact hlist _ hbound

/-- Helper: sum of sizes of pairwise-disjoint subsets of `U` equals the sum over `p ∈ U` of the
indicator that `p` belongs to some element of the list. -/
theorem list_sum_card_eq_sum_indicator {α : Type*} [DecidableEq α]
    (U : Finset α) (L : List (Finset α))
    (hsub : ∀ A ∈ L, A ⊆ U)
    (hpw : L.Pairwise Disjoint) :
    (L.map fun A ↦ (A.card : ℝ)).sum =
      ∑ p ∈ U, if ∃ A ∈ L, p ∈ A then (1 : ℝ) else 0 := by
  classical
  induction L with
  | nil => simp
  | cons A L' ih =>
    rw [List.pairwise_cons] at hpw
    have ih' := ih (fun B hB ↦ hsub B (List.mem_cons_of_mem _ hB)) hpw.2
    simp only [List.map_cons, List.sum_cons, ih']
    have hA_sum : (A.card : ℝ) = ∑ p ∈ U, if p ∈ A then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (hsub A (List.mem_cons_self ..))]
    rw [hA_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hpA : p ∈ A
    · have hnot : ¬ ∃ B ∈ L', p ∈ B := by
        rintro ⟨B, hB, hpB⟩
        exact Finset.disjoint_left.1 (hpw.1 B hB) hpA hpB
      simp [hpA, hnot]
    · simp [hpA]

end RepairedTheorem62

end Papers.arxiv_2605_10941
