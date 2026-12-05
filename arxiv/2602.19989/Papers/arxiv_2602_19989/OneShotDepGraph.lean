module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Papers.arxiv_2602_19989.OneShotBlockSeq
public import Papers.arxiv_2602_19989.OneShotIntervalSlicing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Coordinate Support, Measurability, and LLL Dependency Graph (`2 ≤ s`)

Provides coordinate-support localization, `blockSigma`-measurability of zero-sum interval events,
and the Lovász Local Lemma dependency digraph and out-degree bound for the one-shot model
(`arXiv:2602.19989v1`, Section 2.3, `2 ≤ s`):

1. **Coordinate support (`coordSupportOfInterval`, `card_coordSupportOfInterval_le`,
   `revConcatBlocksIntervalSum_oneShot_eq_of_eqOn`)**: shows every length-`≤ t` interval depends
   on at most `3 * t` coordinates of `OneShotCoord s`.
2. **Measurable bad events and LLL dependency digraph (`intervalZeroEvent`,
   `measurableSet_intervalZeroEvent_blockSigma`, `intervalDepDigraph`,
   `isEventDependencyDigraph_oneShot`)**: proves each zero-sum interval event is
   `blockSigma`-measurable on `coordSupportOfInterval` and forms an event dependency digraph under
   `oneShotMeasure`.
3. **Out-degree bound (`card_outNeighborFinsetIn_intervalDepDigraph_le`)**: bounds the out-degree
   inside `shortProperIntervals t N` by `24 * t^2 * q + 24 * t^3`.

## Main declarations

* `Papers.arxiv_2602_19989.coordSupportOfInterval`,
  `Papers.arxiv_2602_19989.card_coordSupportOfInterval_le`,
  `Papers.arxiv_2602_19989.revConcatBlocksIntervalSum_oneShot_eq_of_eqOn`:
  coordinate-support localization for interval sums.
* `Papers.arxiv_2602_19989.intervalZeroEvent`,
  `Papers.arxiv_2602_19989.measurableSet_intervalZeroEvent_blockSigma`,
  `Papers.arxiv_2602_19989.intervalDepDigraph`,
  `Papers.arxiv_2602_19989.isEventDependencyDigraph_oneShot`:
  `blockSigma`-measurability and event dependency digraph.
* `Papers.arxiv_2602_19989.card_outNeighborFinsetIn_intervalDepDigraph_le`:
  dependency digraph out-degree upper bound.

## Source correspondence

* Section 2.3 of `new.tex`
  (`arXiv:2602.19989v1`).

## Formalization Notes

* Uses the `IsEventDependencyDigraph` out-degree bound `d ≤ 24 * t^2 * q + 24 * t^3` for the
  `e P (d + 1) ≤ 1` Lovász Local Lemma criterion (erratum 5 of `Papers.arxiv_2602_19989.Errata`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

/-! ### 1. Coordinate Support and Interval-Sum Localization -/

/-- Coordinates controlling `revConcatBlocksIntervalSum p (oneShotBlockSeq ... ω) n l r`. -/
@[expose] def coordSupportOfInterval {s : ℕ} (hs : 2 ≤ s) (m_p q l r : ℕ) :
    Finset (OneShotCoord s) :=
  (touchedBlockSet m_p (4 * s) q l r).biUnion (coordSupportOfBlock hs)

theorem coordSupportOfInterval_def {s : ℕ} (hs : 2 ≤ s) (m_p q l r : ℕ) :
    coordSupportOfInterval hs m_p q l r =
      (touchedBlockSet m_p (4 * s) q l r).biUnion (coordSupportOfBlock hs) :=
  rfl

@[simp, grind =]
theorem mem_coordSupportOfInterval_iff {s : ℕ} (hs : 2 ≤ s) (m_p q l r : ℕ)
    (v : OneShotCoord s) :
    v ∈ coordSupportOfInterval hs m_p q l r ↔
      ∃ idx ∈ touchedBlockSet m_p (4 * s) q l r, v ∈ coordSupportOfBlock hs idx :=
  Finset.mem_biUnion

theorem card_coordSupportOfInterval_le {s : ℕ} (hs : 2 ≤ s) (m_p q l r t : ℕ)
    (hlr : l ≤ r) (hlen : r - l + 1 ≤ t) :
    #(coordSupportOfInterval hs m_p q l r) ≤ 3 * t := by
  calc
    #(coordSupportOfInterval hs m_p q l r)
      ≤ ∑ _idx ∈ touchedBlockSet m_p (4 * s) q l r, 3 :=
        Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun idx _ ↦ card_coordSupportOfBlock_le hs idx)
    _ = #(touchedBlockSet m_p (4 * s) q l r) * 3 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ t * 3 := Nat.mul_le_mul_right 3 (card_touchedBlockSet_le m_p q l r t hlr hlen)
    _ = 3 * t := by ring

theorem revConcatBlocksIntervalSum_oneShot_eq_of_eqOn
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (p : Fin m_p → G) (n : Fin m_n → G) (l r : ℕ)
    {ω₁ ω₂ : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v}
    (heq : ∀ v ∈ coordSupportOfInterval hs m_p q l r, ω₁ v = ω₂ v) :
    revConcatBlocksIntervalSum p
        (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₁) n l r =
      revConcatBlocksIntervalSum p
        (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₂) n l r := by
  rw [revConcatBlocksIntervalSum_decomp, revConcatBlocksIntervalSum_decomp]
  congr 2
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hpos : 0 < intervalSliceCount m_p q l r idx
  · have hmem_T : idx ∈ touchedBlockSet m_p (4 * s) q l r := mem_touchedBlockSet_iff.mpr hpos
    have hseq := oneShotBlockSeq_eq_of_eqOn hq hs hD_card hD_diss e₀ e_last hKq idx
      fun v hv ↦ heq v (Finset.mem_biUnion.mpr ⟨idx, hmem_T, hv⟩)
    rw [hseq]
  · have hzero : intervalSliceCount m_p q l r idx = 0 := by omega
    have hempty : intervalSliceFinset m_p q l r idx = ∅ := by
      rw [← Finset.card_eq_zero, card_intervalSliceFinset_eq, hzero]
    rw [hempty, Finset.sum_empty, Finset.sum_empty]

/-! ### 2. Zero-Sum Bad Events, `blockSigma` Measurability, and Dependency Digraph -/

/-- Bad event that interval `(l, r)` sums to `0` under `oneShotSeq`. -/
@[expose] def intervalZeroEvent {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K m_p m_n : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (p : Fin m_p → G) (n : Fin m_n → G) (lr : ℕ × ℕ) :
    Set (∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) :=
  {ω | revConcatBlocksIntervalSum p
    (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω) n lr.1 lr.2 = 0}

theorem intervalZeroEvent_def {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K m_p m_n : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (p : Fin m_p → G) (n : Fin m_n → G) (lr : ℕ × ℕ) :
    intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n lr =
      {ω | revConcatBlocksIntervalSum p
        (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω) n lr.1 lr.2 = 0} :=
  rfl

@[simp, grind =]
theorem mem_intervalZeroEvent_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (p : Fin m_p → G) (n : Fin m_n → G) (lr : ℕ × ℕ)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) :
    ω ∈ intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n lr ↔
      revConcatBlocksIntervalSum p
        (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω) n lr.1 lr.2 = 0 :=
  .rfl

theorem measurableSet_intervalZeroEvent_blockSigma {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (p : Fin m_p → G) (n : Fin m_n → G) (lr : ℕ × ℕ) :
    @MeasurableSet _ (TauCeti.Probability.blockSigma
        (fun v (ω : ∀ w : OneShotCoord s, CoordVal D m (oneShotPairMod q) w) ↦ ω v)
        (coordSupportOfInterval hs m_p q lr.1 lr.2 : Set (OneShotCoord s)))
      (intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n lr) := by
  classical
  let S := coordSupportOfInterval hs m_p q lr.1 lr.2
  rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
  let E_S : Set (∀ v : S, CoordVal D m (oneShotPairMod q) v.1) :=
    {x | ∃ ω ∈ intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n lr,
      S.restrict (fun v ↦ ω v) = x}
  have hpre : intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n lr =
      (fun ω ↦ S.restrict (fun v ↦ ω v)) ⁻¹' E_S := by
    ext ω
    constructor
    · intro hω
      exact ⟨ω, hω, rfl⟩
    · rintro ⟨ω', hω', hEq⟩
      have heqOn : ∀ v ∈ S, ω' v = ω v := fun v hv ↦ congrFun hEq ⟨v, hv⟩
      have hsum := revConcatBlocksIntervalSum_oneShot_eq_of_eqOn hq hs hD_card hD_diss e₀ e_last
        hKq p n lr.1 lr.2 heqOn
      rw [mem_intervalZeroEvent_iff] at hω' ⊢
      rw [← hsum]
      exact hω'
  rw [hpre]
  exact ⟨E_S, Set.toFinite E_S |>.measurableSet, rfl⟩

/-- Dependency digraph on interval pairs `(l, r)` induced by intersecting coordinate supports. -/
def intervalDepDigraph {s : ℕ} (hs : 2 ≤ s) (m_p q : ℕ) : Digraph (ℕ × ℕ) where
  Adj p₁ p₂ :=
    ¬ Disjoint (coordSupportOfInterval hs m_p q p₁.1 p₁.2)
      (coordSupportOfInterval hs m_p q p₂.1 p₂.2)

@[simp, grind =]
theorem intervalDepDigraph_adj {s : ℕ} (hs : 2 ≤ s) (m_p q : ℕ) (p₁ p₂ : ℕ × ℕ) :
    (intervalDepDigraph hs m_p q).Adj p₁ p₂ ↔
      ¬ Disjoint (coordSupportOfInterval hs m_p q p₁.1 p₁.2)
        (coordSupportOfInterval hs m_p q p₂.1 p₂.2) :=
  .rfl

theorem isEventDependencyDigraph_oneShot {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hne : ∀ v : OneShotCoord s, (oneShotSupport hq hs e₀ e_last p n δ K v).Nonempty) :
    ProbabilityTheory.IsEventDependencyDigraph (intervalDepDigraph hs m_p q)
      (intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n)
      (oneShotMeasure hq hs e₀ e_last p n δ K) := by
  refine ProbabilityTheory.isEventDependencyDigraph_of_blockSigma
    (fun v ↦ measurable_pi_apply v) (iIndepFun_oneShotMeasure hq hs e₀ e_last p n δ hne)
    (fun lr ↦ (coordSupportOfInterval hs m_p q lr.1 lr.2 : Set (OneShotCoord s)))
    (fun lr ↦ measurableSet_intervalZeroEvent_blockSigma hq hs hD_card hD_diss
      e₀ e_last hKq p n lr)
    fun lr₁ lr₂ _ hnd ↦ ?_
  rw [intervalDepDigraph_adj, ← Finset.disjoint_coe]
  exact hnd

/-! ### 3. Dependency Digraph Out-Degree Bound -/

private def blocksOfCoord {s : ℕ} (hs : 2 ≤ s) (v : OneShotCoord s) : Finset (Fin (4 * s)) :=
  Finset.univ.filter fun idx ↦ v ∈ coordSupportOfBlock hs idx

private lemma card_blocksOfCoord_coordOfBlock_le {s : ℕ} (hs : 2 ≤ s) (ℓ : Fin s) :
    #(blocksOfCoord hs (coordOfBlock hs ℓ)) ≤ 8 := by
  let f : Fin (4 * s) → Fin (4 * s) × Bool := fun idx ↦
    if h0top : idx.1 = 0 ∨ idx.1 = 4 * s - 1 then (idx, true)
    else
      let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
      let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
      let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
      if blockOfIdx idxA = ℓ then (idxA, idx.1 = 2 * r.1 + 1)
      else (idxB, idx.1 = 2 * r.1 + 1)
  have hmem : ∀ idx ∈ blocksOfCoord hs (coordOfBlock hs ℓ),
      f idx ∈ partsOfBlock ℓ ×ˢ Finset.univ := fun idx hidx ↦ by
    have hm := (Finset.mem_filter.mp hidx).2
    dsimp only [f]
    by_cases h0top : idx.1 = 0 ∨ idx.1 = 4 * s - 1
    · rw [dite_eq_left h0top]
      refine Finset.mem_product.mpr ⟨(mem_partsOfBlock_iff ℓ idx).mpr ?_, Finset.mem_univ _⟩
      rw [coordSupportOfBlock_def] at hm
      rcases h0top with h0 | htop
      · rw [dite_eq_left h0, Finset.mem_singleton] at hm
        have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext h0
        rw [hidx0, blockOfIdx_zero (by omega)]
        exact coordOfBlock_injective hs ((coordOfBlock_head hs).trans hm.symm)
      · rw [dite_eq_right (by omega), dite_eq_left htop, Finset.mem_singleton] at hm
        have hidxL : idx = ⟨4 * s - 1, by omega⟩ := Fin.ext htop
        rw [hidxL, blockOfIdx_last (by omega)]
        exact coordOfBlock_injective hs ((coordOfBlock_tail hs).trans hm.symm)
    · rw [dite_eq_right h0top]
      have h0 : idx.1 ≠ 0 := fun h ↦ h0top (Or.inl h)
      have htop : idx.1 ≠ 4 * s - 1 := fun h ↦ h0top (Or.inr h)
      rw [coordSupportOfBlock_def, dite_eq_right h0, dite_eq_right htop] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      let r : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
      let idxA : Fin (4 * s) := ⟨2 * r.1 + 1, by have := r.2; omega⟩
      let idxB : Fin (4 * s) := ⟨2 * r.1 + 2, by have := r.2; omega⟩
      rcases hm with hA | hB | hP
      · have hbA : blockOfIdx idxA = ℓ := coordOfBlock_injective hs hA.symm
        rw [ite_eq_left hbA]
        exact Finset.mem_product.mpr ⟨(mem_partsOfBlock_iff ℓ _).mpr hbA, Finset.mem_univ _⟩
      · have hbB : blockOfIdx idxB = ℓ := coordOfBlock_injective hs hB.symm
        by_cases hb : blockOfIdx idxA = ℓ
        · rw [ite_eq_left hb]
          exact Finset.mem_product.mpr ⟨(mem_partsOfBlock_iff ℓ _).mpr hb, Finset.mem_univ _⟩
        · rw [ite_eq_right hb]
          exact Finset.mem_product.mpr ⟨(mem_partsOfBlock_iff ℓ _).mpr hbB, Finset.mem_univ _⟩
      · exact absurd hP (coordOfBlock_ne_permPair hs ℓ r)
  have hinj : Set.InjOn f (blocksOfCoord hs (coordOfBlock hs ℓ)) := by
    intro idx₁ _ idx₂ _ hEq
    dsimp only [f] at hEq
    by_cases h1 : idx₁.1 = 0 ∨ idx₁.1 = 4 * s - 1 <;>
      by_cases h2 : idx₂.1 = 0 ∨ idx₂.1 = 4 * s - 1
    · rw [dite_eq_left h1, dite_eq_left h2] at hEq
      exact (Prod.mk.inj hEq).1
    · rw [dite_eq_left h1, dite_eq_right h2] at hEq
      split_ifs at hEq with hb <;>
        · have hfst := (Prod.mk.inj hEq).1
          have hv := Fin.ext_iff.mp hfst
          rcases h1 with h0 | htop <;> [dsimp at hv; dsimp at hv] <;> omega
    · rw [dite_eq_right h1, dite_eq_left h2] at hEq
      split_ifs at hEq with hb <;>
        · have hfst := (Prod.mk.inj hEq).1
          have hv := Fin.ext_iff.mp hfst
          rcases h2 with h0 | htop <;> [dsimp at hv; dsimp at hv] <;> omega
    · rw [dite_eq_right h1, dite_eq_right h2] at hEq
      have h1_mid : idx₁.1 ≠ 0 ∧ idx₁.1 ≠ 4 * s - 1 := by omega
      have h2_mid : idx₂.1 ≠ 0 ∧ idx₂.1 ≠ 4 * s - 1 := by omega
      split_ifs at hEq with hb1 hb2 <;>
        (have hfst := (Prod.mk.inj hEq).1
         have hsnd := (Prod.mk.inj hEq).2
         have hv := Fin.ext_iff.mp hfst
         dsimp only at hv
         exact Fin.ext (by
           have hbool : (idx₁.1 = 2 * ((idx₁.1 - 1) / 2) + 1) ↔
               (idx₂.1 = 2 * ((idx₂.1 - 1) / 2) + 1) := by
             simpa only [decide_eq_decide] using hsnd
           have := idx₁.2; have := idx₂.2; omega))
  have hcard := Finset.card_le_card_of_injOn f hmem hinj
  rw [Finset.card_product, card_partsOfBlock, Finset.card_univ, Fintype.card_bool] at hcard
  exact hcard

private lemma card_blocksOfCoord_le {s : ℕ} (hs : 2 ≤ s) (v : OneShotCoord s) :
    #(blocksOfCoord hs v) ≤ 8 := by
  cases v with
  | head =>
    rw [← coordOfBlock_head hs]
    exact card_blocksOfCoord_coordOfBlock_le hs ⟨0, by omega⟩
  | tail =>
    rw [← coordOfBlock_tail hs]
    exact card_blocksOfCoord_coordOfBlock_le hs ⟨s - 1, by omega⟩
  | split ℓ₀ =>
    have hsplit : coordOfBlock hs (splitBlockFin ℓ₀) = .split ℓ₀ := by
      have h1 : (splitBlockFin ℓ₀).1 ≠ 0 := by rw [splitBlockFin_val]; omega
      have h2 : (splitBlockFin ℓ₀).1 ≠ s - 1 := by
        have := ℓ₀.2; rw [splitBlockFin_val]; omega
      rw [coordOfBlock_split hs h1 h2]
      congr 1
    rw [← hsplit]
    exact card_blocksOfCoord_coordOfBlock_le hs (splitBlockFin ℓ₀)
  | permPair r =>
    have hsub : blocksOfCoord hs (.permPair r) ⊆
        ({⟨2 * r.1 + 1, by have := r.2; omega⟩,
          ⟨2 * r.1 + 2, by have := r.2; omega⟩} : Finset (Fin (4 * s))) := by
      intro idx hidx
      have hm := (Finset.mem_filter.mp hidx).2
      rw [coordSupportOfBlock_def] at hm
      split_ifs at hm with h0 htop
      · simp at hm
      · simp at hm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (coordOfBlock_ne_permPair hs _ _).symm
        · exact absurd h (coordOfBlock_ne_permPair hs _ _).symm
        · injection h with hr_eq
          have hv : (idx.1 - 1) / 2 = r.1 := congrArg Fin.val hr_eq.symm
          have h2 : idx.1 = 2 * r.1 + 1 ∨ idx.1 = 2 * r.1 + 2 := by omega
          rcases h2 with h1 | h2
          · rw [show idx = ⟨2 * r.1 + 1, by have := r.2; omega⟩ from Fin.ext h1]
            exact Finset.mem_insert_self _ _
          · rw [show idx = ⟨2 * r.1 + 2, by have := r.2; omega⟩ from Fin.ext h2]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by norm_num))

private lemma card_shortIntervals_touching_block_le {M N : ℕ} (m_p q t : ℕ)
    (idx : Fin M) :
    #((shortProperIntervals t N).filter fun p₂ ↦
        0 < intervalSliceCount m_p q p₂.1 p₂.2 idx) ≤
      t * q + t ^ 2 := by
  let a := m_p + idx.1 * q
  let S := (shortProperIntervals t N).filter fun p₂ ↦
    0 < intervalSliceCount m_p q p₂.1 p₂.2 idx
  let φ : ℕ × ℕ → ℕ × ℕ := fun p₂ ↦ (p₂.1, p₂.2 - p₂.1)
  have hmem : ∀ p₂ ∈ S, φ p₂ ∈ Finset.Ico (a + 1 - t) (a + q) ×ˢ Finset.range t := by
    intro p₂ hp₂
    have hm := Finset.mem_filter.mp hp₂
    have hs := mem_shortProperIntervals_iff.mp hm.1
    have hpos := (intervalSliceCount_pos_iff m_p q p₂.1 p₂.2 idx).mp hm.2
    have hmul : (idx.1 + 1) * q = idx.1 * q + q := by ring
    refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, Finset.mem_range.mpr ?_⟩
    · dsimp [φ, a]; omega
    · dsimp [φ, a]; omega
    · dsimp [φ]; omega
  have hinj : Set.InjOn φ S := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have hs₁ := mem_shortProperIntervals_iff.mp (Finset.mem_filter.mp hp₁).1
    have hs₂ := mem_shortProperIntervals_iff.mp (Finset.mem_filter.mp hp₂).1
    dsimp only [φ] at hEq
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hEq).1
    have h2 : p₁.2 - p₁.1 = p₂.2 - p₂.1 := (Prod.mk.inj hEq).2
    ext <;> [exact h1; omega]
  have hcard := Finset.card_le_card_of_injOn φ hmem hinj
  rw [Finset.card_product, Nat.card_Ico, Finset.card_range] at hcard
  have hico : a + q - (a + 1 - t) ≤ q + t := by omega
  calc
    #S ≤ (a + q - (a + 1 - t)) * t := hcard
    _ ≤ (q + t) * t := Nat.mul_le_mul_right t hico
    _ = t * q + t ^ 2 := by ring

theorem card_outNeighborFinsetIn_intervalDepDigraph_le {s : ℕ} (hs : 2 ≤ s)
    (m_p q m_n t : ℕ) (p₁ : ℕ × ℕ)
    (hp₁ : p₁ ∈ shortProperIntervals t (m_p + (4 * s) * q + m_n)) :
    ((intervalDepDigraph hs m_p q).outNeighborFinsetIn
      (shortProperIntervals t (m_p + (4 * s) * q + m_n)) p₁).card ≤
      24 * t ^ 2 * q + 24 * t ^ 3 := by
  let N := m_p + (4 * s) * q + m_n
  let J := shortProperIntervals t N
  have hp₁s := mem_shortProperIntervals_iff.mp hp₁
  let touchFn : Fin (4 * s) → Finset (ℕ × ℕ) := fun idx ↦
    J.filter fun p₂ ↦ 0 < intervalSliceCount m_p q p₂.1 p₂.2 idx
  let cover : Finset (ℕ × ℕ) :=
    (coordSupportOfInterval hs m_p q p₁.1 p₁.2).biUnion fun v ↦
      (blocksOfCoord hs v).biUnion touchFn
  have hsub : (intervalDepDigraph hs m_p q).outNeighborFinsetIn J p₁ ⊆ cover := by
    intro p₂ hp₂
    rw [Digraph.mem_outNeighborFinsetIn, intervalDepDigraph_adj] at hp₂
    have hnd : ¬ Disjoint (coordSupportOfInterval hs m_p q p₁.1 p₁.2)
        (coordSupportOfInterval hs m_p q p₂.1 p₂.2) := hp₂.2.2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨v, hv₁, hv₂⟩
    rcases Finset.mem_biUnion.mp hv₂ with ⟨idx, hidx_T, hv_blk⟩
    refine Finset.mem_biUnion.mpr ⟨v, hv₁, Finset.mem_biUnion.mpr ⟨idx, ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_blk⟩
    · exact Finset.mem_filter.mpr ⟨hp₂.1, mem_touchedBlockSet_iff.mp hidx_T⟩
  have hcover_le : #cover ≤ 24 * t ^ 2 * q + 24 * t ^ 3 := by
    have h1 : #cover ≤ ∑ v ∈ coordSupportOfInterval hs m_p q p₁.1 p₁.2,
        #((blocksOfCoord hs v).biUnion touchFn) := Finset.card_biUnion_le
    have h2 : ∀ v ∈ coordSupportOfInterval hs m_p q p₁.1 p₁.2,
        #((blocksOfCoord hs v).biUnion touchFn) ≤ 8 * (t * q + t ^ 2) := fun v _ ↦ by
      calc
        #((blocksOfCoord hs v).biUnion touchFn)
          ≤ ∑ idx ∈ blocksOfCoord hs v, #(touchFn idx) := Finset.card_biUnion_le
        _ ≤ ∑ _idx ∈ blocksOfCoord hs v, (t * q + t ^ 2) :=
            Finset.sum_le_sum fun idx _ ↦ card_shortIntervals_touching_block_le m_p q t idx
        _ = #(blocksOfCoord hs v) * (t * q + t ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 8 * (t * q + t ^ 2) := Nat.mul_le_mul_right _ (card_blocksOfCoord_le hs v)
    calc
      #cover ≤ ∑ _v ∈ coordSupportOfInterval hs m_p q p₁.1 p₁.2, 8 * (t * q + t ^ 2) :=
          h1.trans (Finset.sum_le_sum h2)
      _ = #(coordSupportOfInterval hs m_p q p₁.1 p₁.2) * (8 * (t * q + t ^ 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (3 * t) * (8 * (t * q + t ^ 2)) :=
          Nat.mul_le_mul_right _
            (card_coordSupportOfInterval_le hs m_p q p₁.1 p₁.2 t hp₁s.1 hp₁s.2.2.2)
      _ = 24 * t ^ 2 * q + 24 * t ^ 3 := by ring
  exact (Finset.card_le_card hsub).trans hcover_le

end Papers.arxiv_2602_19989
