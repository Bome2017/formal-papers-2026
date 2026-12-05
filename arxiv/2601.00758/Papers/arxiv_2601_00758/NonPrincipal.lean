module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Oleg Pikhurko, Mingyuan Rong,
   Shumin Sun, "Rational codegree Turán density of hypergraphs", arXiv:2601.00758,
   https://arxiv.org/abs/2601.00758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00758.ColorableSequence
public import Papers.arxiv_2601_00758.MubayiZhaoSplit

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Strong Non-Principality for Codegree Turán Density (`thm:non-principal`)

Formalization of Theorem `thm:non-principal` (`main.tex:215-219`, Section 4 `main.tex:583-602`)
of Jun Gao, Oleg Pikhurko, Mingyuan Rong, and Shumin Sun, *Rational codegree Turán density of
hypergraphs* (`arXiv:2601.00758`), under standard Lean axioms:

1. **Positive pair density (`0 < γ({F₁, F₂})`, `main.tex:586`)**: for `F₁ = K^k(k + 1, k + 1)` and
   `F₂ = F_2^k`, the intersection `twoColorOrderedHypergraph` of `orderedColorHypergraph` with the
   bipartite parity condition `u.val % 2 ≠ v.val % 2` is `{F₁, F₂}`-free and probabilistically
   achieves `δ_{k-1} ≥ (1 / 4 - ε) n`, proving `1 / 4 ≤ γ({F₁, F₂})`.
2. **Upper bound (`γ({F₁, F₂}) < 1 / 2`, `main.tex:589-602`)**: with `ρ = mubayiZhaoRho k (k + 1)`
   and `ε = (1 / 2 - ρ) / 6`, every sufficiently large `{F₁, F₂}`-free `k`-graph with
   `δ_{k-1}(H) ≥ (1 / 2 - ε) n` yields disjoint independent sets `A, B` of size at least
   `(1 / 2 - 2ε) n`, on whose union `mubayiZhao_prop2` produces a copy of `F₁`.
3. **Main non-principality theorem (`exists_nonPrincipal_pair`)**: for every `k ≥ 3`, there exist
   `k`-uniform hypergraphs `F₁` and `F₂` with `0 < γ({F₁, F₂}) < min {γ(F₁), γ(F₂)}`.

## Main declarations

- `Papers.arxiv_2601_00758.twoColorOrderedHypergraph`
- `Papers.arxiv_2601_00758.quarter_le_minCodegreeTuranDensity_nonPrincipalPair`
- `Papers.arxiv_2601_00758.minCodegreeTuranDensity_nonPrincipalPair_lt_half`
- `Papers.arxiv_2601_00758.exists_nonPrincipal_pair`

## Source correspondence

All references are to `main.tex` (`arXiv:2601.00758`):

- `0 < γ({F₁, F₂})` (`main.tex:586`): `twoColorOrderedHypergraph`,
  `quarter_le_minCodegreeTuranDensity_nonPrincipalPair`.
- `γ({F₁, F₂}) < 1 / 2` (`main.tex:589-602`): `minCodegreeTuranDensity_nonPrincipalPair_lt_half`.
- Theorem (`thm:non-principal`, `main.tex:215-219`, `583-602`): `exists_nonPrincipal_pair`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti.UniformHypergraph
open scoped Topology

namespace Papers.arxiv_2601_00758

/-! ### 1. Positive Lower Bound via `twoColorOrderedHypergraph` -/

section PairLowerBound

/-- The `k`-uniform hypergraph (`2 ≤ k`) on `Fin n` intersecting `orderedColorHypergraph hk χ`
with the parity-bichromatic condition `∃ u ∈ e, ∃ v ∈ e, u.val % 2 ≠ v.val % 2`. -/
def twoColorOrderedHypergraph {k n : ℕ} (_hk : 2 ≤ k) (χ : Finset (Fin n) → Bool) :
    TauCeti.UniformHypergraph k (Fin n) where
  edges := (univ : Finset (Fin n)).powersetCard k |>.filter fun e ↦
    χ (twoTopRemoved e).1 ≠ χ (twoTopRemoved e).2 ∧
      ∃ u ∈ e, ∃ v ∈ e, u.val % 2 ≠ v.val % 2
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `twoColorOrderedHypergraph`. -/
lemma twoColorOrderedHypergraph_def {k n : ℕ} (hk : 2 ≤ k) (χ : Finset (Fin n) → Bool) :
    (twoColorOrderedHypergraph hk χ).edges =
      ((univ : Finset (Fin n)).powersetCard k |>.filter fun e ↦
        χ (twoTopRemoved e).1 ≠ χ (twoTopRemoved e).2 ∧
          ∃ u ∈ e, ∃ v ∈ e, u.val % 2 ≠ v.val % 2) := by
  rfl

/-- Membership characterization for edges of `twoColorOrderedHypergraph`. -/
@[simp, grind =] lemma mem_edges_twoColorOrderedHypergraph_iff {k n : ℕ} {hk : 2 ≤ k}
    {χ : Finset (Fin n) → Bool} {e : Finset (Fin n)} :
    e ∈ (twoColorOrderedHypergraph hk χ).edges ↔
      e ∈ (orderedColorHypergraph hk χ).edges ∧
        ∃ u ∈ e, ∃ v ∈ e, u.val % 2 ≠ v.val % 2 := by
  rw [twoColorOrderedHypergraph_def, mem_filter, mem_powersetCard,
    mem_edges_orderedColorHypergraph_iff]
  exact ⟨fun ⟨⟨_, hc⟩, h1, h2⟩ ↦ ⟨⟨hc, h1⟩, h2⟩,
    fun ⟨⟨hc, h1⟩, h2⟩ ↦ ⟨⟨subset_univ e, hc⟩, h1, h2⟩⟩

private lemma isColorable_two_twoColorOrderedHypergraph {k n : ℕ} (hk : 2 ≤ k)
    (χ : Finset (Fin n) → Bool) :
    (twoColorOrderedHypergraph hk χ).IsColorable 2 := by
  rw [isColorable_iff]
  refine ⟨fun v ↦ ⟨v.val % 2, Nat.mod_lt v.val (by omega)⟩, fun e he ↦ ?_⟩
  rcases (mem_edges_twoColorOrderedHypergraph_iff.mp he).2 with ⟨u, hu, v, hv, hne⟩
  exact ⟨u, hu, v, hv, fun hEq ↦ hne (congrArg Fin.val hEq)⟩

private lemma not_embeds_pair_twoColorOrderedHypergraph {k n : ℕ} (hk : 3 ≤ k)
    (χ : Finset (Fin n) → Bool) :
    (twoColorOrderedHypergraph (by omega : 2 ≤ k) χ).IsFree
      {⟨_, completeSplitFinHypergraph k (k + 1)⟩,
        ⟨_, iteratedColorFinHypergraph k (by omega) 2⟩} := by
  rw [isFree_pair_iff]
  constructor
  · intro hemb
    have hemb' : (completeSplitHypergraph k (k + 1)).Embeds
        (twoColorOrderedHypergraph (by omega : 2 ≤ k) χ) :=
      isIso_comp_embeds (isIso_completeSplitHypergraph_fin k (k + 1)) hemb
    rcases embeds_iff.mp hemb' with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    have hembOrd : (completeSplitHypergraph k (k + 1)).Embeds
        (orderedColorHypergraph (by omega : 2 ≤ k) χ) :=
      embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦
        (mem_edges_twoColorOrderedHypergraph_iff.mp ((isHom_iff.mp hfhom) e he)).1⟩⟩
    exact not_embeds_completeSplit_orderedColorHypergraph hk χ hembOrd
  · intro hemb
    have hemb' : (iteratedColorHypergraph k (by omega) 2).Embeds
        (twoColorOrderedHypergraph (by omega : 2 ≤ k) χ) :=
      isIso_comp_embeds (isIso_iteratedColorHypergraph_fin k (by omega) 2) hemb
    have hcol : (iteratedColorHypergraph k (by omega) 2).IsColorable 2 :=
      (isColorable_two_twoColorOrderedHypergraph (by omega : 2 ≤ k) χ).of_embeds hemb'
    exact not_isColorable_iteratedColorHypergraph (by omega) (by omega) hcol

private lemma twoTopRemoved_eq_of_max {n : ℕ} {e : Finset (Fin n)} (h : 2 ≤ #e) {m₁ m₂ : Fin n}
    (hm₁ : ∀ h₁ : e.Nonempty, e.max' h₁ = m₁)
    (hm₂ : ∀ h₂ : (e.erase m₁).Nonempty, (e.erase m₁).max' h₂ = m₂) :
    twoTopRemoved e = (e.erase m₁, e.erase m₂) := by
  rw [twoTopRemoved_def]
  split_ifs
  dsimp only
  have h1 : e.max' (Finset.card_pos.mp (by omega)) = m₁ := hm₁ _
  simp_rw [h1]
  rw [hm₂ _]

private lemma twoTopRemoved_insert_swap_ne' {n : ℕ} {S : Finset (Fin n)} (hS : 2 ≤ #S)
    {v : Fin n} (hvS : v ∉ S) (χ : Finset (Fin n) → Bool) :
    let hS₁ : S.Nonempty := Finset.card_pos.mp (by omega)
    let sMax₁ := S.max' hS₁
    let hS₂ : (S.erase sMax₁).Nonempty := Finset.card_pos.mp (by
      rw [card_erase_of_mem (max'_mem S hS₁)]; omega)
    let sMax₂ := (S.erase sMax₁).max' hS₂
    let T₁ := insert v (S.erase sMax₁)
    let ref := if sMax₂ < v then S else insert v (S.erase sMax₂)
    (χ (twoTopRemoved (insert v S)).1 ≠ χ (twoTopRemoved (insert v S)).2) ↔
      (χ T₁ ≠ χ ref) := by
  intro hS₁ sMax₁ hS₂ sMax₂ T₁ ref
  have hm₁S : sMax₁ ∈ S := max'_mem S hS₁
  have hm₂S' : sMax₂ ∈ S.erase sMax₁ := max'_mem (S.erase sMax₁) hS₂
  have hm₂S : sMax₂ ∈ S := (mem_erase.mp hm₂S').2
  have hm₂_lt_m₁ : sMax₂ < sMax₁ := lt_of_le_of_ne (le_max' S sMax₂ hm₂S) (mem_erase.mp hm₂S').1
  have hv_ne_m₁ : v ≠ sMax₁ := fun h ↦ hvS (h ▸ hm₁S)
  have hv_ne_m₂ : v ≠ sMax₂ := fun h ↦ hvS (h ▸ hm₂S)
  have hcard : 2 ≤ #(insert v S) := by rw [card_insert_of_notMem hvS]; omega
  have her_swap : ∀ m ∈ S, (insert v S).erase m = insert v (S.erase m) := fun m hm ↦ by
    have hvm : v ≠ m := fun h ↦ hvS (h ▸ hm)
    ext z; by_cases hzv : z = v <;> simp [hzv, hvm]
  rcases lt_or_gt_of_ne hv_ne_m₁ with hvm₁ | hm₁v
  · have hm₁ : ∀ h₁ : (insert v S).Nonempty, (insert v S).max' h₁ = sMax₁ := fun _ ↦
      le_antisymm (max'_le _ _ _ fun z hz ↦ (mem_insert.mp hz).elim (fun h ↦ h ▸ hvm₁.le)
        fun hz ↦ le_max' S z hz) (le_max' _ sMax₁ (mem_insert_of_mem hm₁S))
    have her₁ : (insert v S).erase sMax₁ = T₁ := her_swap sMax₁ hm₁S
    rcases lt_or_gt_of_ne hv_ne_m₂ with hvm₂ | hm₂v
    · have hm₂ : ∀ h₂ : ((insert v S).erase sMax₁).Nonempty,
          ((insert v S).erase sMax₁).max' h₂ = sMax₂ := fun _ ↦ by
        simp_rw [her₁]
        exact le_antisymm (max'_le _ _ _ fun z hz ↦ (mem_insert.mp hz).elim
          (fun h ↦ h ▸ hvm₂.le) fun hz ↦ le_max' (S.erase sMax₁) z hz)
          (le_max' _ sMax₂ (mem_insert_of_mem hm₂S'))
      rw [twoTopRemoved_eq_of_max hcard hm₁ hm₂, her₁, her_swap sMax₂ hm₂S]
      simp [ref, not_lt.mpr hvm₂.le]
    · have hm₂ : ∀ h₂ : ((insert v S).erase sMax₁).Nonempty,
          ((insert v S).erase sMax₁).max' h₂ = v := fun _ ↦ by
        simp_rw [her₁]
        exact le_antisymm (max'_le _ _ _ fun z hz ↦ (mem_insert.mp hz).elim
          (fun h ↦ h ▸ le_rfl) fun hz ↦ (le_max' (S.erase sMax₁) z hz).trans hm₂v.le)
          (le_max' _ v (mem_insert_self v _))
      rw [twoTopRemoved_eq_of_max hcard hm₁ hm₂, her₁, erase_insert hvS]
      simp [ref, hm₂v]
  · have hm₁ : ∀ h₁ : (insert v S).Nonempty, (insert v S).max' h₁ = v := fun _ ↦
      le_antisymm (max'_le _ _ _ fun z hz ↦ (mem_insert.mp hz).elim (fun h ↦ h ▸ le_rfl)
        fun hz ↦ (le_max' S z hz).trans hm₁v.le) (le_max' _ v (mem_insert_self v S))
    have hm₂ : ∀ h₂ : ((insert v S).erase v).Nonempty,
        ((insert v S).erase v).max' h₂ = sMax₁ := fun _ ↦ by
      simp_rw [erase_insert hvS]; rfl
    rw [twoTopRemoved_eq_of_max hcard hm₁ hm₂, erase_insert hvS, her_swap sMax₁ hm₁S]
    simp [ref, T₁, hm₂_lt_m₁.trans hm₁v, ne_comm]

private lemma card_filter_mod_two_eq_le (n q : ℕ) :
    #((univ : Finset (Fin n)).filter fun v ↦ v.val % 2 = q) ≤ n / 2 + 1 := by
  rw [← card_range (n / 2 + 1)]
  refine card_le_card_of_injOn (fun v ↦ v.val / 2) (fun v _ ↦ ?_) (fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_)
  · rw [mem_coe, mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt v.isLt))
  · have hq₁ : v₁.val % 2 = q := (mem_filter.mp (mem_coe.mp hv₁)).2
    have hq₂ : v₂.val % 2 = q := (mem_filter.mp (mem_coe.mp hv₂)).2
    exact Fin.ext (by
      calc v₁.val = 2 * (v₁.val / 2) + v₁.val % 2 := (Nat.div_add_mod v₁.val 2).symm
        _ = 2 * (v₂.val / 2) + v₂.val % 2 := by dsimp only at hEq; rw [hEq, hq₁, hq₂]
        _ = v₂.val := Nat.div_add_mod v₂.val 2)

private def bichromCandidates {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) :=
  if ∃ u ∈ S, ∃ w ∈ S, u.val % 2 ≠ w.val % 2 then (univ : Finset (Fin n)) \ S
  else ((univ : Finset (Fin n)) \ S).filter fun v ↦ ∀ u ∈ S, v.val % 2 ≠ u.val % 2

private lemma bichromCandidates_subset_sdiff {n : ℕ} (S : Finset (Fin n)) :
    bichromCandidates S ⊆ (univ : Finset (Fin n)) \ S := by
  dsimp only [bichromCandidates]
  split_ifs
  · exact subset_rfl
  · exact filter_subset _ _

private lemma bichrom_of_mem_bichromCandidates {n : ℕ} {S : Finset (Fin n)} (hSne : S.Nonempty)
    {v : Fin n} (hv : v ∈ bichromCandidates S) :
    ∃ x ∈ insert v S, ∃ y ∈ insert v S, x.val % 2 ≠ y.val % 2 := by
  dsimp only [bichromCandidates] at hv
  split_ifs at hv with hS
  · rcases hS with ⟨u, hu, w, hw, hne⟩
    exact ⟨u, mem_insert_of_mem hu, w, mem_insert_of_mem hw, hne⟩
  · rcases hSne with ⟨s₀, hs₀⟩
    exact ⟨v, mem_insert_self v S, s₀, mem_insert_of_mem hs₀, (mem_filter.mp hv).2 s₀ hs₀⟩

private lemma card_bichromCandidates_ge {k n : ℕ} (hk : 3 ≤ k) (hkn : 2 * k ≤ n)
    {S : Finset (Fin n)} (hS : #S = k - 1) :
    n - (n / 2 + 1) ≤ #(bichromCandidates S) := by
  dsimp only [bichromCandidates]
  split_ifs with hdiff
  · rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS]
    omega
  · push Not at hdiff
    rcases Finset.card_pos.mp (by omega : 0 < #S) with ⟨s₀, hs₀⟩
    let q := s₀.val % 2
    have hsub : (univ : Finset (Fin n)).filter (fun v ↦ v.val % 2 ≠ q) ⊆
        ((univ : Finset (Fin n)) \ S).filter fun v ↦ ∀ u ∈ S, v.val % 2 ≠ u.val % 2 := by
      intro v hv
      have hvq : v.val % 2 ≠ q := (mem_filter.mp hv).2
      have hvS : v ∉ S := fun hvS ↦ hvq (hdiff v hvS s₀ hs₀)
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvS⟩, fun u hu ↦ ?_⟩
      rwa [hdiff u hu s₀ hs₀]
    have hdisj : Disjoint ((univ : Finset (Fin n)).filter fun v ↦ v.val % 2 ≠ q)
        ((univ : Finset (Fin n)).filter fun v ↦ v.val % 2 = q) :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    have hunion : ((univ : Finset (Fin n)).filter fun v ↦ v.val % 2 ≠ q) ∪
        ((univ : Finset (Fin n)).filter fun v ↦ v.val % 2 = q) = univ := by
      ext v; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    have hpart : #((univ : Finset (Fin n)).filter fun v ↦ v.val % 2 ≠ q) +
        #((univ : Finset (Fin n)).filter fun v ↦ v.val % 2 = q) = n := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    have hmod := card_filter_mod_two_eq_le n q
    exact (by omega : n - (n / 2 + 1) ≤
      #((univ : Finset (Fin n)).filter fun v ↦ v.val % 2 ≠ q)).trans (card_le_card hsub)

private def pairMismatchSet {n : ℕ} (S : Finset (Fin n)) (χ : Finset (Fin n) → Bool) :
    Finset (Fin n) :=
  if hS : 2 ≤ #S then
    let hS₁ : S.Nonempty := Finset.card_pos.mp (by omega)
    let sMax₁ := S.max' hS₁
    let hS₂ : (S.erase sMax₁).Nonempty := Finset.card_pos.mp (by
      rw [card_erase_of_mem (max'_mem S hS₁)]; omega)
    let sMax₂ := (S.erase sMax₁).max' hS₂
    let T₁ := fun v : Fin n ↦ insert v (S.erase sMax₁)
    let ref := fun v : Fin n ↦ if sMax₂ < v then S else insert v (S.erase sMax₂)
    (bichromCandidates S).filter fun v ↦ χ (T₁ v) ≠ χ (ref v)
  else ∅

private lemma card_badPairColorings_le {k n : ℕ} (hk : 3 ≤ k)
    {ε : ℝ} (hε : 0 < ε) {S : Finset (Fin n)} (hS : #S = k - 1) :
    (#((univ : Finset (Finset (Fin n) → Bool)).filter fun χ ↦
        (#(pairMismatchSet S χ) : ℝ) < (1 / 2 - ε) * (#(bichromCandidates S) : ℝ)) : ℝ) ≤
      (2 ^ Fintype.card (Finset (Fin n)) : ℝ) *
        Real.exp (-2 * ε ^ 2 * (#(bichromCandidates S) : ℝ)) := by
  have hS2 : 2 ≤ #S := by omega
  have hS₁ : S.Nonempty := Finset.card_pos.mp (by omega)
  let sMax₁ := S.max' hS₁
  have hS₂ : (S.erase sMax₁).Nonempty := Finset.card_pos.mp (by
    rw [card_erase_of_mem (max'_mem S hS₁)]; omega)
  let sMax₂ := (S.erase sMax₁).max' hS₂
  let A : Finset (Fin n) := bichromCandidates S
  let T₁ : Fin n → Finset (Fin n) := fun v ↦ insert v (S.erase sMax₁)
  let ref : Fin n → Finset (Fin n) := fun v ↦ if sMax₂ < v then S else insert v (S.erase sMax₂)
  have hm_eq : ∀ χ, pairMismatchSet S χ = A.filter fun v ↦ χ (T₁ v) ≠ χ (ref v) := fun χ ↦ by
    simp only [pairMismatchSet, hS2, ↓reduceDIte]; rfl
  have hA_sub := bichromCandidates_subset_sdiff S
  have hinj : Set.InjOn T₁ (A : Set (Fin n)) := fun v hv w _ hEq ↦ by
    have hvS : v ∉ S := (mem_sdiff.mp (hA_sub (mem_coe.mp hv))).2
    have hvin : v ∈ T₁ w := by rw [← hEq]; exact mem_insert_self v _
    exact (mem_insert.mp hvin).elim id fun hv_er ↦ absurd (erase_subset sMax₁ S hv_er) hvS
  have hdisj : ∀ v ∈ A, ∀ w ∈ A, T₁ w ≠ ref v := fun v _ w hw hEq ↦ by
    have hwS : w ∉ S := (mem_sdiff.mp (hA_sub hw)).2
    have hm₁S : sMax₁ ∈ S := max'_mem S hS₁
    have hm₁_not : sMax₁ ∉ T₁ w := by
      simp only [T₁, mem_insert, mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
      exact fun h ↦ hwS (h ▸ hm₁S)
    have hm₁_mem : sMax₁ ∈ ref v := by
      dsimp only [ref]; split_ifs
      · exact hm₁S
      · exact mem_insert_of_mem
          (mem_erase.mpr ⟨(mem_erase.mp (max'_mem (S.erase sMax₁) hS₂)).1.symm, hm₁S⟩)
    exact hm₁_not (hEq ▸ hm₁_mem)
  simpa only [hm_eq] using card_boolFun_mismatch_lt_le T₁ ref hinj hdisj hε

private lemma pairMismatchSet_subset_neighborhood {k n : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin n)} (hS : #S = k - 1) (χ : Finset (Fin n) → Bool) :
    pairMismatchSet S χ ⊆
      (twoColorOrderedHypergraph (by omega : 2 ≤ k) χ).neighborhood S := by
  have hS2 : 2 ≤ #S := by omega
  simp only [pairMismatchSet, hS2, ↓reduceDIte]
  intro v hv
  rcases mem_filter.mp hv with ⟨hvA, hne⟩
  have hvS : v ∉ S := (mem_sdiff.mp (bichromCandidates_subset_sdiff S hvA)).2
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ((twoColorOrderedHypergraph (by omega : 2 ≤ k) χ).mem_neighborhood_iff_insert
    (by omega) hS).mpr ⟨hvS, mem_edges_twoColorOrderedHypergraph_iff.mpr
      ⟨mem_edges_orderedColorHypergraph_iff.mpr
        ⟨by rw [card_insert_of_notMem hvS, hS]; omega,
          (twoTopRemoved_insert_swap_ne' hS2 hvS χ).mpr hne⟩,
        bichrom_of_mem_bichromCandidates hSne hvA⟩⟩

private lemma exists_twoColorOrderedHypergraph_minCodegree_ge {k : ℕ} (hk : 3 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ χ : Finset (Fin n) → Bool,
        (1 / 4 - ε) * (n : ℝ) ≤
          ((twoColorOrderedHypergraph (by omega : 2 ≤ k) χ).minCodegree : ℝ) := by
  let ε₁ : ℝ := min ε (1 / 8)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hε₁_eig : ε₁ ≤ 1 / 8 := min_le_right _ _
  let q : ℝ := Real.exp (ε₁ ^ 2 / 2)
  have hq : 1 < q := Real.one_lt_exp_iff.mpr (by positivity)
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (k - 1)) / q ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (k - 1) hq
  rcases eventually_atTop.mp (hlim.eventually (Iio_mem_nhds one_pos)) with ⟨N₁, hN₁⟩
  let N : ℕ := max (max N₁ (max (2 * k) 12)) (Nat.ceil (4 / ε₁))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h2kn : 2 * k ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have h12n : 12 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hkm1_le_n : k - 1 ≤ n := by omega
  have hceil : Nat.ceil (4 / ε₁) ≤ n := le_trans (le_max_right _ _) hn
  have h4_le : 4 ≤ ε₁ * (n : ℝ) :=
    ((div_le_iff₀ hε₁_pos).mp ((Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr hceil))).trans_eq
      (mul_comm _ _)
  let 𝒮 : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard (k - 1)
  let bad : Finset (Fin n) → Finset (Finset (Fin n) → Bool) := fun S ↦
    (univ : Finset (Finset (Fin n) → Bool)).filter fun χ ↦
      (#(pairMismatchSet S χ) : ℝ) < (1 / 2 - ε₁) * (#(bichromCandidates S) : ℝ)
  have hB_ge : ∀ S ∈ 𝒮, (n : ℝ) / 4 ≤ (#(bichromCandidates S) : ℝ) ∧
      (n : ℝ) / 2 - 2 ≤ (#(bichromCandidates S) : ℝ) := fun S hS ↦ by
    have hnat := card_bichromCandidates_ge hk h2kn (mem_powersetCard.mp hS).2
    have hdiv_r : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le n 2)
    have hsub_le : n / 2 + 1 ≤ n := by omega
    have hcast : ((n - (n / 2 + 1) : ℕ) : ℝ) = (n : ℝ) - ((n / 2 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hsub_le]; push_cast; ring
    have hB_real : ((n - (n / 2 + 1) : ℕ) : ℝ) ≤ (#(bichromCandidates S) : ℝ) := by
      exact_mod_cast hnat
    have hn12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h12n
    refine ⟨?_, ?_⟩ <;> linarith
  have hbad_bound : ∀ S ∈ 𝒮,
      (#(bad S) : ℝ) ≤ (2 ^ Fintype.card (Finset (Fin n)) : ℝ) / q ^ n := fun S hS ↦ by
    have hexp_le : Real.exp (-2 * ε₁ ^ 2 * (#(bichromCandidates S) : ℝ)) ≤ 1 / q ^ n := by
      dsimp only [q]
      rw [one_div, ← Real.exp_nat_mul, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by nlinarith [(hB_ge S hS).1, sq_nonneg ε₁])
    have hle := card_badPairColorings_le hk hε₁_pos (mem_powersetCard.mp hS).2
    exact (hle.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans_eq (mul_one_div _ _)
  let badAll := 𝒮.biUnion bad
  have hbadAll_lt : (#badAll : ℝ) < (2 ^ Fintype.card (Finset (Fin n)) : ℝ) := by
    have hreal : (#badAll : ℝ) ≤ ∑ S ∈ 𝒮, (#(bad S) : ℝ) := by exact_mod_cast card_biUnion_le
    have hchoose : (n.choose (k - 1) : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
      exact_mod_cast (Nat.descFactorial_le_pow n (k - 1)).trans' (by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos (k - 1)))
    calc (#badAll : ℝ)
        ≤ ∑ S ∈ 𝒮, (#(bad S) : ℝ) := hreal
      _ ≤ ∑ _S ∈ 𝒮, (2 ^ Fintype.card (Finset (Fin n)) : ℝ) / q ^ n := sum_le_sum hbad_bound
      _ = (2 ^ Fintype.card (Finset (Fin n)) : ℝ) * ((n.choose (k - 1) : ℝ) / q ^ n) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (2 ^ Fintype.card (Finset (Fin n)) : ℝ) * (((n : ℝ) ^ (k - 1)) / q ^ n) := by gcongr
      _ < (2 ^ Fintype.card (Finset (Fin n)) : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (hN₁ n hnN₁) (by positivity)
      _ = (2 ^ Fintype.card (Finset (Fin n)) : ℝ) := mul_one _
  have hbadAll_lt_nat : #badAll < #(univ : Finset (Finset (Fin n) → Bool)) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]; exact_mod_cast hbadAll_lt
  have hex_good : ((univ : Finset (Finset (Fin n) → Bool)) \ badAll).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _)]; omega
  rcases hex_good with ⟨χ, hχ⟩
  rcases mem_sdiff.mp hχ with ⟨_, hχ_not_bad⟩
  refine ⟨χ, ?_⟩
  let H := twoColorOrderedHypergraph (by omega : 2 ≤ k) χ
  obtain ⟨S₀, hS₀_card, hS₀_eq⟩ := exists_codegree_eq_minCodegree H (by simpa using hkm1_le_n)
  rw [← hS₀_eq]
  have hS₀_mem : S₀ ∈ 𝒮 := mem_powersetCard.mpr ⟨subset_univ S₀, hS₀_card⟩
  have hχ_S₀ : χ ∉ bad S₀ := fun hmem ↦ hχ_not_bad (mem_biUnion.mpr ⟨S₀, hS₀_mem, hmem⟩)
  rw [mem_filter] at hχ_S₀
  have hcnt_ge : (1 / 2 - ε₁) * (#(bichromCandidates S₀) : ℝ) ≤ (#(pairMismatchSet S₀ χ) : ℝ) := by
    by_contra hlt; exact hχ_S₀ ⟨mem_univ χ, not_le.mp hlt⟩
  have hcard_le_codeg : (#(pairMismatchSet S₀ χ) : ℝ) ≤ (H.codegree S₀ : ℝ) := by
    rw [← H.card_neighborhood_eq_codegree (by omega) hS₀_card]
    exact_mod_cast card_le_card (pairMismatchSet_subset_neighborhood hk hS₀_card χ)
  have hquarter : (1 / 4 - ε) * (n : ℝ) ≤ (1 / 2 - ε₁) * (#(bichromCandidates S₀) : ℝ) := by
    have h1 : (1 / 2 - ε₁) * ((n : ℝ) / 2 - 2) ≤ (1 / 2 - ε₁) * (#(bichromCandidates S₀) : ℝ) :=
      mul_le_mul_of_nonneg_left (hB_ge S₀ hS₀_mem).2 (by linarith)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : (1 / 4 - ε) * (n : ℝ) ≤ (1 / 4 - ε₁) * (n : ℝ) := by nlinarith
    have h3 : (1 / 4 - ε₁) * (n : ℝ) ≤ (1 / 2 - ε₁) * ((n : ℝ) / 2 - 2) := by
      have hexp : (1 / 2 - ε₁) * ((n : ℝ) / 2 - 2) - (1 / 4 - ε₁) * (n : ℝ) =
          ε₁ * (n : ℝ) / 2 - (1 - 2 * ε₁) := by ring
      linarith
    exact h2.trans (h3.trans h1)
  exact hquarter.trans (hcnt_ge.trans hcard_le_codeg)

/-- For every `k ≥ 3`, the pair `{K^k(k + 1, k + 1), F_2^k}` has codegree Turán density at least
`1 / 4` (hence strictly positive). -/
theorem quarter_le_minCodegreeTuranDensity_nonPrincipalPair {k : ℕ} (hk : 3 ≤ k) :
    (1 / 4 : ℝ) ≤ minCodegreeTuranDensity k
      {⟨_, completeSplitFinHypergraph k (k + 1)⟩,
        ⟨_, iteratedColorFinHypergraph k (by omega) 2⟩} := by
  refine le_minCodegreeTuranDensity_of_seq fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_twoColorOrderedHypergraph_minCodegree_ge hk hε
  refine (eventually_ge_atTop N).frequently.mp (Eventually.of_forall fun n hn ↦ ?_)
  obtain ⟨χ, hχ⟩ := hN n hn
  exact ⟨twoColorOrderedHypergraph (by omega : 2 ≤ k) χ,
    not_embeds_pair_twoColorOrderedHypergraph hk χ, hχ⟩

end PairLowerBound

/-! ### 2. Upper Bound and Strong Non-Principality (`thm:non-principal`) -/

section NonPrincipalUpper

private lemma embeds_complete_of_edge_subset {k n : ℕ}
    (H : TauCeti.UniformHypergraph k (Fin n)) (A : Finset (Fin n))
    (hsub : ∃ e ∈ H.edges, e ⊆ A) :
    (complete k (Fin k)).Embeds (H.restrict A) := by
  rcases hsub with ⟨e, he, heA⟩
  let e_sub : Finset ↥A := e.subtype (· ∈ A)
  have he_map : e_sub.map (Function.Embedding.subtype _) = e := by
    ext x
    simp only [e_sub, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨_, hx, hxa⟩ ↦ hxa ▸ hx, fun hx ↦ ⟨⟨x, heA hx⟩, hx, rfl⟩⟩
  have he_restrict : e_sub ∈ (H.restrict A).edges :=
    mem_edges_restrict_iff.mpr (he_map.symm ▸ he)
  have he_card : Fintype.card ↥e_sub = k := by
    rw [Fintype.card_coe, (H.restrict A).edge_card e_sub he_restrict]
  let φ : Fin k ≃ ↥e_sub := (Fintype.equivFinOfCardEq he_card).symm
  refine embeds_iff.mpr ⟨fun i ↦ (φ i).1, isEmbed_iff.mpr
    ⟨Subtype.val_injective.comp φ.injective, isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩⟩
  have he₀_univ : e₀ = univ :=
    eq_univ_of_card e₀ (by rw [mem_edges_complete.mp he₀, Fintype.card_fin])
  have himg : e₀.image (fun i ↦ (φ i).1) = e_sub := by
    rw [he₀_univ]
    ext v
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).2, fun hv ↦ ⟨φ.symm ⟨v, hv⟩, by simp⟩⟩
  rwa [himg]

private lemma greedy_embeds_complete {k n m : ℕ} (hn : 0 < n)
    (H : TauCeti.UniformHypergraph k (Fin n)) (S₀ : Finset (Fin n)) (X : ℕ → Finset (Fin n))
    (hstep : ∀ i < m, ∀ used : Finset (Fin n), #used ≤ #S₀ + i * k →
      (complete k (Fin k)).Embeds (H.restrict (H.neighborhood (X i) \ used))) :
    ∀ l ≤ m, ∃ g : ℕ → Fin k → Fin n,
      (∀ i < l, (complete k (Fin k)).IsEmbed H (g i)) ∧
      (∀ i < l, ∀ w : Fin k, g i w ∈ H.neighborhood (X i) \ S₀) ∧
      (∀ i < l, ∀ j < l, i ≠ j → ∀ w₁ w₂ : Fin k, g i w₁ ≠ g j w₂)
  | 0, _ => ⟨fun _ _ ↦ ⟨0, hn⟩, by simp, by simp, by simp⟩
  | l + 1, hlm => by
      obtain ⟨g, hg_emb, hg_mem, hg_disj⟩ :=
        greedy_embeds_complete hn H S₀ X hstep l (Nat.le_of_succ_le hlm)
      let used : Finset (Fin n) :=
        S₀ ∪ (Finset.range l).biUnion fun i ↦ (univ : Finset (Fin k)).image (g i)
      have hused : #used ≤ #S₀ + l * k := by
        calc #used ≤ #S₀ + #((Finset.range l).biUnion fun i ↦
              (univ : Finset (Fin k)).image (g i)) := card_union_le _ _
          _ ≤ #S₀ + ∑ i ∈ Finset.range l, #((univ : Finset (Fin k)).image (g i)) :=
              Nat.add_le_add_left card_biUnion_le _
          _ ≤ #S₀ + ∑ _i ∈ Finset.range l, k :=
              Nat.add_le_add_left (sum_le_sum fun _ _ ↦ card_image_le.trans_eq (by simp)) _
          _ = #S₀ + l * k := by simp
      have hemb := hstep l hlm used hused
      rcases embeds_iff.mp hemb with ⟨f_l, hf_l⟩
      let g' : ℕ → Fin k → Fin n := fun i ↦ if i = l then Subtype.val ∘ f_l else g i
      refine ⟨g', fun i hi ↦ ?_, fun i hi w ↦ ?_, fun i hi j hj hij w₁ w₂ ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl
        · simp only [g', hil.ne, ↓reduceIte]; exact hg_emb i hil
        · simp only [g', ↓reduceIte]
          exact (H.isInducedEmbed_restrict (H.neighborhood (X i) \ used)).isEmbed.comp hf_l
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl
        · simp only [g', hil.ne, ↓reduceIte]; exact hg_mem i hil w
        · simp only [g', ↓reduceIte, Function.comp_apply]
          have hfmem := (f_l w).2
          rw [Finset.mem_sdiff] at hfmem ⊢
          exact ⟨hfmem.1, fun hS₀ ↦ hfmem.2 (mem_union_left _ hS₀)⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl <;>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjl | rfl
        · simp only [g', hil.ne, hjl.ne, ↓reduceIte]; exact hg_disj i hil j hjl hij w₁ w₂
        · simp only [g', hil.ne, ↓reduceIte, Function.comp_apply]
          intro hEq
          have hmem_l : (f_l w₂).1 ∈ H.neighborhood (X j) \ used := (f_l w₂).2
          have hmem_i : g i w₁ ∈ used := mem_union_right _ (mem_biUnion.mpr ⟨i, mem_range.mpr hil,
            mem_image_of_mem _ (mem_univ w₁)⟩)
          exact (Finset.mem_sdiff.mp hmem_l).2 (hEq ▸ hmem_i)
        · simp only [g', hjl.ne, ↓reduceIte, Function.comp_apply]
          intro hEq
          have hmem_l : (f_l w₁).1 ∈ H.neighborhood (X i) \ used := (f_l w₁).2
          have hmem_j : g j w₂ ∈ used := mem_union_right _ (mem_biUnion.mpr ⟨j, mem_range.mpr hjl,
            mem_image_of_mem _ (mem_univ w₂)⟩)
          exact (Finset.mem_sdiff.mp hmem_l).2 (hEq.symm ▸ hmem_j)
        · exact absurd rfl hij

private lemma embeds_F2_of_greedy {k n : ℕ} (hk : 3 ≤ k) (H : TauCeti.UniformHypergraph k (Fin n))
    (fS : Fin (2 * (k - 2) + 1) ↪ Fin n)
    (g : {X : Finset (Fin (2 * (k - 2) + 1)) // #X = k - 1} → Fin k → Fin n)
    (hg_emb : ∀ X, (complete k (Fin k)).IsEmbed H (g X))
    (hg_nbd : ∀ X v, g X v ∈ H.neighborhood (X.1.map fS))
    (hg_disjS : ∀ X v, g X v ∉ (univ : Finset (Fin (2 * (k - 2) + 1))).map fS)
    (hg_disj : ∀ X₁ X₂, X₁ ≠ X₂ → ∀ v₁ v₂, g X₁ v₁ ≠ g X₂ v₂) :
    (iteratedColorHypergraph k (by omega) 2).Embeds H := by
  let f : IteratedColorVertex k 2 → Fin n := Sum.elim fS fun p ↦ g p.1 p.2
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨fun a b hEq ↦ ?_, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  · rcases a with x₁ | ⟨X₁, v₁⟩ <;> rcases b with x₂ | ⟨X₂, v₂⟩
    · exact congrArg Sum.inl (fS.injective hEq)
    · exact absurd (Finset.mem_map.mpr ⟨x₁, mem_univ x₁, hEq⟩) (hg_disjS X₂ v₂)
    · exact absurd (Finset.mem_map.mpr ⟨x₂, mem_univ x₂, hEq.symm⟩) (hg_disjS X₁ v₁)
    · have hX : X₁ = X₂ := by
        by_contra hne; exact hg_disj X₁ X₂ hne v₁ v₂ hEq
      subst hX
      have hv : v₁ = v₂ := (isEmbed_iff.mp (hg_emb X₁)).1 hEq
      subst hv; rfl
  · rcases (mem_edges_iteratedColorHypergraph_add_two k (by omega) 0).mp he with
        ⟨X, v, rfl⟩ | ⟨X, e₀, he₀, rfl⟩
    · let v₀ : IteratedColorVertex k 2 := Sum.inr (X, v)
      let inlEmb : Fin (2 * (k - 2) + 1) ↪ IteratedColorVertex k 2 := Function.Embedding.inl
      have himg : (insert v₀ (X.1.map inlEmb)).image f = insert (g X v) (X.1.map fS) := by
        rw [Finset.image_insert, Finset.map_eq_image, Finset.image_image, Finset.map_eq_image]
        rfl
      change (insert v₀ (X.1.map inlEmb)).image f ∈ H.edges
      rw [himg]
      have hcard : #(X.1.map fS) = k - 1 := by rw [card_map, X.2]
      exact ((H.mem_neighborhood_iff_insert (by omega) hcard).mp (hg_nbd X v)).2
    · have himg : (e₀.map (iteratedColorInr k 0 X)).image f = e₀.image (g X) := by
        rw [Finset.map_eq_image, Finset.image_image]; rfl
      rw [himg]
      let e₀' : Finset (Fin k) := e₀
      have he₀' : e₀' ∈ (complete k (Fin k)).edges := by
        change e₀ ∈ (iteratedColorHypergraph k (by omega) 1).edges at he₀
        rwa [iteratedColorHypergraph_one] at he₀
      exact (isHom_iff.mp (isEmbed_iff.mp (hg_emb X)).2) e₀' he₀'

private lemma exists_independent_nbd_of_not_embeds_F2 {k n : ℕ} (hk : 3 ≤ k)
    {ε : ℝ} (hn_pos : 0 < n) (H : TauCeti.UniformHypergraph k (Fin n))
    (hfree : ¬ (iteratedColorHypergraph k (by omega) 2).Embeds H)
    (hmin : let s := 2 * (k - 2) + 1
      let m := Fintype.card {X : Finset (Fin s) // #X = k - 1}
      (1 / 2 - 2 * ε) * (n : ℝ) + ((s + m * k : ℕ) : ℝ) ≤ (H.minCodegree : ℝ))
    (S₀ : Finset (Fin n)) (hS₀ : #S₀ = 2 * (k - 2) + 1) :
    ∃ X ⊆ S₀, #X = k - 1 ∧ ∃ A ⊆ H.neighborhood X,
      (1 / 2 - 2 * ε) * (n : ℝ) ≤ (#A : ℝ) ∧ ∀ e ∈ H.edges, ¬ e ⊆ A := by
  by_contra hnone
  push Not at hnone
  let s : ℕ := 2 * (k - 2) + 1
  let XType := {X : Finset (Fin s) // #X = k - 1}
  let m : ℕ := Fintype.card XType
  let φS : Fin s ≃ ↥S₀ := (Fintype.equivFinOfCardEq (by simp [s, hS₀])).symm
  let fS : Fin s ↪ Fin n := ⟨fun i ↦ (φS i).1, Subtype.val_injective.comp φS.injective⟩
  have hfS_range : (univ : Finset (Fin s)).map fS = S₀ := by
    ext v
    simp only [Finset.mem_map, fS]
    exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ (φS i).2, fun hv ↦ ⟨φS.symm ⟨v, hv⟩, mem_univ _, by simp⟩⟩
  let eX : XType ≃ Fin m := Fintype.equivFin XType
  let Xfn : ℕ → Finset (Fin n) := fun i ↦
    if hi : i < m then (eX.symm ⟨i, hi⟩).1.map fS else ∅
  have hstep : ∀ i < m, ∀ used : Finset (Fin n), #used ≤ #S₀ + i * k →
      (complete k (Fin k)).Embeds (H.restrict (H.neighborhood (Xfn i) \ used)) := by
    intro i hi used hused
    let Xi := Xfn i
    let A := H.neighborhood Xi \ used
    have hXi_sub : Xi ⊆ S₀ := by
      intro v hv
      simp only [Xi, Xfn, hi, ↓reduceDIte, Finset.mem_map] at hv
      rcases hv with ⟨x, _, rfl⟩
      rw [← hfS_range]
      exact Finset.mem_map.mpr ⟨x, mem_univ x, rfl⟩
    have hXi_card : #Xi = k - 1 := by simp [Xi, Xfn, hi, (eX.symm ⟨i, hi⟩).2]
    have hnbd_card : H.minCodegree ≤ #(H.neighborhood Xi) := by
      rw [H.card_neighborhood_eq_codegree (by omega) hXi_card]
      exact H.minCodegree_le_codegree hXi_card
    have hused_le : #used ≤ s + m * k := by
      rw [hS₀] at hused
      exact hused.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k hi.le) s)
    have hA_nat : H.minCodegree - (s + m * k) ≤ #A := by
      dsimp only [A]
      have h1 := card_sdiff_add_card_inter (H.neighborhood Xi) used
      have h2 : #(H.neighborhood Xi ∩ used) ≤ #used := card_le_card inter_subset_right
      omega
    have hA_sub_real : (H.minCodegree : ℝ) - ((s + m * k : ℕ) : ℝ) ≤ (#A : ℝ) := by
      rcases le_or_gt (s + m * k) H.minCodegree with hle | hlt
      · rw [← Nat.cast_sub hle]; exact_mod_cast hA_nat
      · have hlt' : (H.minCodegree : ℝ) < ((s + m * k : ℕ) : ℝ) := by exact_mod_cast hlt
        have h0 : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
        linarith
    have hA_ge : (1 / 2 - 2 * ε) * (n : ℝ) ≤ (#A : ℝ) := by dsimp only [s, m] at hmin; linarith
    exact embeds_complete_of_edge_subset H A (hnone Xi hXi_sub hXi_card A sdiff_subset hA_ge)
  obtain ⟨g, hg_emb, hg_mem, hg_disj⟩ := greedy_embeds_complete hn_pos H S₀ Xfn hstep m le_rfl
  exact hfree (embeds_F2_of_greedy hk H fS (fun X ↦ g (eX X).1)
    (fun X ↦ hg_emb _ (eX X).2)
    (fun X v ↦ by
      have hXfn : Xfn (eX X).1 = X.1.map fS := by simp [Xfn, (eX X).2]
      exact hXfn ▸ (Finset.mem_sdiff.mp (hg_mem _ (eX X).2 v)).1)
    (fun X v ↦ by rw [hfS_range]; exact (Finset.mem_sdiff.mp (hg_mem _ (eX X).2 v)).2)
    (fun X₁ X₂ hne v₁ v₂ ↦ hg_disj _ (eX X₁).2 _ (eX X₂).2
      (fun h ↦ hne (eX.injective (Fin.ext h))) v₁ v₂))

private lemma isColorable_two_restrict_of_indep {k n : ℕ}
    (H : TauCeti.UniformHypergraph k (Fin n)) (A B : Finset (Fin n))
    (hA : ∀ e ∈ H.edges, ¬ e ⊆ A) (hB : ∀ e ∈ H.edges, ¬ e ⊆ B) :
    (H.restrict (A ∪ B)).IsColorable 2 := by
  classical
  rw [isColorable_iff]
  refine ⟨fun v ↦ if v.1 ∈ A then 0 else 1, fun e₀ he₀ ↦ ?_⟩
  let e := e₀.map (Function.Embedding.subtype _)
  have he : e ∈ H.edges := mem_edges_restrict_iff.mp he₀
  have he_sub : e ⊆ A ∪ B := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hex_notA : ∃ x ∈ e, x ∉ A := by
    by_contra hall; push Not at hall; exact hA e he hall
  have hex_notB : ∃ y ∈ e, y ∉ B := by
    by_contra hall; push Not at hall; exact hB e he hall
  rcases hex_notA with ⟨x, hx, hxA⟩
  rcases hex_notB with ⟨y, hy, hyB⟩
  rcases Finset.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
  change x₀.1 ∉ A at hxA
  change y₀.1 ∉ B at hyB
  have hyA : y₀.1 ∈ A := (mem_union.mp (he_sub hy)).elim id fun h ↦ absurd h hyB
  refine ⟨y₀, hy₀, x₀, hx₀, ?_⟩
  simp [hyA, hxA]

private lemma minCodegree_restrict_ge {k n : ℕ} (hk : 1 ≤ k)
    (H : TauCeti.UniformHypergraph k (Fin n)) (U : Finset (Fin n)) (hU : k - 1 ≤ #U) :
    H.minCodegree - (n - #U) ≤ (H.restrict U).minCodegree := by
  refine (le_minCodegree_iff (by simpa using hU)).mpr fun T_sub hT ↦ ?_
  let T := T_sub.map (Function.Embedding.subtype _)
  have hT_card : #T = k - 1 := by rw [card_map, hT]
  rw [← (H.restrict U).card_neighborhood_eq_codegree hk hT]
  have hcard_eq : #((H.restrict U).neighborhood T_sub) = #(H.neighborhood T ∩ U) := by
    refine card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
      (fun x hx ↦ ?_)
    · have hv_mem := ((H.restrict U).mem_neighborhood_iff_insert hk hT).mp hv
      have hvT : v.1 ∉ T := fun h ↦ by
        rcases Finset.mem_map.mp h with ⟨w, hw, hwv⟩
        exact hv_mem.1 (Subtype.ext hwv ▸ hw)
      have hins : insert v.1 T ∈ H.edges := by
        have himg : (insert v T_sub).map (Function.Embedding.subtype _) = insert v.1 T := by
          simp [T]
        exact himg ▸ mem_edges_restrict_iff.mp hv_mem.2
      exact mem_inter.mpr ⟨(H.mem_neighborhood_iff_insert hk hT_card).mpr ⟨hvT, hins⟩, v.2⟩
    · rcases mem_inter.mp hx with ⟨hxN, hxU⟩
      have hx_mem := (H.mem_neighborhood_iff_insert hk hT_card).mp hxN
      refine ⟨⟨x, hxU⟩, ((H.restrict U).mem_neighborhood_iff_insert hk hT).mpr ⟨?_, ?_⟩, rfl⟩
      · exact fun h ↦ hx_mem.1 (Finset.mem_map.mpr ⟨⟨x, hxU⟩, h, rfl⟩)
      · rw [mem_edges_restrict_iff]
        have himg : (insert ⟨x, hxU⟩ T_sub).map (Function.Embedding.subtype _) = insert x T := by
          simp [T]
        exact himg ▸ hx_mem.2
  rw [hcard_eq]
  have hunion : #(H.neighborhood T ∪ U) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hinter : #(H.neighborhood T) + #U ≤ n + #(H.neighborhood T ∩ U) := by
    rw [← card_union_add_card_inter]; exact Nat.add_le_add_right hunion _
  have hT_nbd : H.minCodegree ≤ #(H.neighborhood T) := by
    rw [H.card_neighborhood_eq_codegree hk hT_card]
    exact H.minCodegree_le_codegree hT_card
  have hU_le : #U ≤ n := (card_le_univ U).trans_eq (Fintype.card_fin n)
  omega

/-- For every `k ≥ 3`, setting `F₁ = K^k(k + 1, k + 1)` and `F₂ = F_2^k`, we have
`γ({F₁, F₂}) < 1 / 2`. -/
theorem minCodegreeTuranDensity_nonPrincipalPair_lt_half {k : ℕ} (hk : 3 ≤ k) :
    minCodegreeTuranDensity k
      {⟨_, completeSplitFinHypergraph k (k + 1)⟩,
        ⟨_, iteratedColorFinHypergraph k (by omega) 2⟩} < 1 / 2 := by
  let F₁ := completeSplitFinHypergraph k (k + 1)
  let F₂ := iteratedColorFinHypergraph k (by omega) 2
  let ρ : ℝ := mubayiZhaoRho k (k + 1)
  have hρ_lt : ρ < 1 / 2 := mubayiZhaoRho_lt_half hk (by omega)
  have hρ_nn : 0 ≤ ρ := mubayiZhaoRho_nonneg k (k + 1)
  let ε : ℝ := (1 / 2 - ρ) / 6
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_le : ε ≤ 1 / 12 := by dsimp only [ε]; linarith
  have hhalf_eps_nn : 0 ≤ 1 / 2 - ε := by linarith
  refine lt_of_le_of_lt ?_ (show 1 / 2 - ε < 1 / 2 by linarith)
  refine minCodegreeTuranDensity_le_of_threshold hhalf_eps_nn fun ε' hε' ↦ ?_
  obtain ⟨N₁, hN₁⟩ := mubayiZhao_prop2 hk (by omega : k - 1 ≤ k + 1) hε_pos
  let s : ℕ := 2 * (k - 2) + 1
  let m : ℕ := Fintype.card {X : Finset (Fin s) // #X = k - 1}
  let C : ℕ := s + m * k
  let N₀ : ℕ := max (max s (Nat.ceil ((C : ℝ) / ε)))
    (max (Nat.ceil ((s : ℝ) / (1 / 2 - 2 * ε))) (Nat.ceil (((N₁ + 1 : ℕ) : ℝ) / (1 - 4 * ε))))
  refine (eventually_ge_atTop N₀).mono fun n hn H hHfree ↦ ?_
  by_contra hlt
  have hdeg : (1 / 2 - ε) * (n : ℝ) ≤ (H.minCodegree : ℝ) := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [not_lt.mp hlt]
  have hsn : s ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity : 0 < s) hsn
  have hC_le : (C : ℝ) ≤ ε * (n : ℝ) := by
    have h1 : Nat.ceil ((C : ℝ) / ε) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    exact ((div_le_iff₀ hε_pos).mp ((Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr h1))).trans_eq
      (mul_comm _ _)
  have hs_le_half : (s : ℝ) ≤ (1 / 2 - 2 * ε) * (n : ℝ) := by
    have h1 : Nat.ceil ((s : ℝ) / (1 / 2 - 2 * ε)) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    exact ((div_le_iff₀ (by linarith : 0 < 1 / 2 - 2 * ε)).mp
      ((Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr h1))).trans_eq (mul_comm _ _)
  have hN1_lt : ((N₁ : ℝ) + 1) ≤ (1 - 4 * ε) * (n : ℝ) := by
    have h1 : Nat.ceil (((N₁ + 1 : ℕ) : ℝ) / (1 - 4 * ε)) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h2 : (((N₁ + 1 : ℕ) : ℝ) / (1 - 4 * ε)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr h1)
    have h3 : (((N₁ + 1 : ℕ) : ℝ)) ≤ (n : ℝ) * (1 - 4 * ε) :=
      (div_le_iff₀ (by linarith : 0 < 1 - 4 * ε)).mp h2
    push_cast at h3; linarith
  have hnotF₁ : ¬ F₁.Embeds H := (isFree_pair_iff.mp hHfree).1
  have hnotF₂ : ¬ F₂.Embeds H := (isFree_pair_iff.mp hHfree).2
  have hnotF₂' : ¬ (iteratedColorHypergraph k (by omega) 2).Embeds H := fun hemb ↦
    hnotF₂ (isIso_comp_embeds (isIso_iteratedColorHypergraph_fin k (by omega) 2).symm hemb)
  have hmin_indep : (1 / 2 - 2 * ε) * (n : ℝ) + (C : ℝ) ≤ (H.minCodegree : ℝ) := by linarith
  obtain ⟨S₀, _, hS₀⟩ := exists_subset_card_eq (show s ≤ #(univ : Finset (Fin n)) by simpa)
  obtain ⟨X, _, _, A, _, hA_card, hA_indep⟩ :=
    exists_independent_nbd_of_not_embeds_F2 hk hn_pos H hnotF₂' hmin_indep S₀ hS₀
  have hs_le_A : s ≤ #A := by exact_mod_cast hs_le_half.trans hA_card
  obtain ⟨S', hS'A, hS'⟩ := exists_subset_card_eq hs_le_A
  obtain ⟨X', hX'S', hX'card, B, hBN, hB_card, hB_indep⟩ :=
    exists_independent_nbd_of_not_embeds_F2 hk hn_pos H hnotF₂' hmin_indep S' hS'
  have hdisj : Disjoint A B := disjoint_left.mpr fun v hvA hvB ↦ by
    have hv_ins := ((H.mem_neighborhood_iff_insert (by omega) hX'card).mp (hBN hvB)).2
    exact hA_indep (insert v X') hv_ins (insert_subset hvA (hX'S'.trans hS'A))
  let U := A ∪ B
  have hU_card : #U = #A + #B := card_union_of_disjoint hdisj
  have hU_real : (1 - 4 * ε) * (n : ℝ) ≤ (#U : ℝ) := by
    have hU_eq : (#U : ℝ) = (#A : ℝ) + (#B : ℝ) := by exact_mod_cast hU_card
    linarith
  have hU_N1 : N₁ < Fintype.card ↥U := by
    rw [Fintype.card_coe]
    exact_mod_cast (by linarith : (N₁ : ℝ) < (#U : ℝ))
  have hU_k : k - 1 ≤ #U := by
    have h1 : (k - 1 : ℕ) ≤ s := by dsimp only [s]; omega
    have h2 : s ≤ #A := hs_le_A
    omega
  have hmin_U_real : (H.minCodegree : ℝ) - ((n : ℝ) - (#U : ℝ)) ≤
      ((H.restrict U).minCodegree : ℝ) := by
    have hU_le_n : #U ≤ n := (card_le_univ U).trans_eq (Fintype.card_fin n)
    have h1 : ((H.minCodegree - (n - #U) : ℕ) : ℝ) ≤ ((H.restrict U).minCodegree : ℝ) := by
      exact_mod_cast minCodegree_restrict_ge (by omega) H U hU_k
    rcases le_or_gt (n - #U) H.minCodegree with hle | hgt
    · rw [Nat.cast_sub hle, Nat.cast_sub hU_le_n] at h1; exact h1
    · have hgt' : (H.minCodegree : ℝ) < ((n - #U : ℕ) : ℝ) := by exact_mod_cast hgt
      rw [Nat.cast_sub hU_le_n] at hgt'
      have h0 : (0 : ℝ) ≤ ((H.restrict U).minCodegree : ℝ) := Nat.cast_nonneg _
      linarith
  have hdeg_U : (ρ + ε) * (Fintype.card ↥U : ℝ) ≤ ((H.restrict U).minCodegree : ℝ) := by
    rw [Fintype.card_coe]
    have hU_le_n : (#U : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (card_le_univ U).trans_eq (Fintype.card_fin n)
    have hρ_plus_pos : 0 ≤ ρ + ε := by linarith
    have h1 : (ρ + ε) * (#U : ℝ) ≤ (ρ + ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hU_le_n hρ_plus_pos
    have h2 : (ρ + ε) * (n : ℝ) = (1 / 2 - 5 * ε) * (n : ℝ) := by dsimp only [ε]; ring
    linarith
  have hemb_U : (completeSplitHypergraph k (k + 1)).Embeds (H.restrict U) :=
    hN₁ (H.restrict U) hU_N1 (isColorable_two_restrict_of_indep H A B hA_indep hB_indep) hdeg_U
  have hemb_H : (completeSplitHypergraph k (k + 1)).Embeds H :=
    hemb_U.trans (H.restrict_embeds U)
  exact hnotF₁ (isIso_comp_embeds (isIso_completeSplitHypergraph_fin k (k + 1)).symm hemb_H)

/-- **Strong non-principality for codegree Turán density (`thm:non-principal`, `main.tex:215-219`,
`583-602`)**: for every `k ≥ 3`, there exist `k`-uniform hypergraphs `F₁` and `F₂` such that
`0 < γ({F₁, F₂}) < min {γ(F₁), γ(F₂)}`. -/
theorem exists_nonPrincipal_pair {k : ℕ} (hk : 3 ≤ k) :
    ∃ (m₁ m₂ : ℕ) (F₁ : TauCeti.UniformHypergraph k (Fin m₁))
      (F₂ : TauCeti.UniformHypergraph k (Fin m₂)),
      0 < minCodegreeTuranDensity k {⟨m₁, F₁⟩, ⟨m₂, F₂⟩} ∧
        minCodegreeTuranDensity k {⟨m₁, F₁⟩, ⟨m₂, F₂⟩} <
          min (singleMinCodegreeTuranDensity F₁) (singleMinCodegreeTuranDensity F₂) := by
  let F₁ := completeSplitFinHypergraph k (k + 1)
  let F₂ := iteratedColorFinHypergraph k (by omega) 2
  refine ⟨_, _, F₁, F₂, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (quarter_le_minCodegreeTuranDensity_nonPrincipalPair hk)
  · have hF₁ : (1 / 2 : ℝ) ≤ singleMinCodegreeTuranDensity F₁ := by
      rw [← singleMinCodegreeTuranDensity_congr (isIso_completeSplitHypergraph_fin k (k + 1)),
        singleMinCodegreeTuranDensity_congr (isIso_completeSplitHypergraph_fin k (k + 1)),
        ← minCodegreeTuranDensity_singleton_eq F₁]
      refine le_minCodegreeTuranDensity_of_seq fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_orderedColorHypergraph_minCodegree_ge hk hε
      refine (eventually_ge_atTop N).frequently.mp (Eventually.of_forall fun n hn ↦ ?_)
      obtain ⟨χ, hχ⟩ := hN n hn
      refine ⟨orderedColorHypergraph (by omega : 2 ≤ k) χ,
        isFree_singleton_iff.mpr fun hemb ↦ ?_, hχ⟩
      exact not_embeds_completeSplit_orderedColorHypergraph hk χ
        (isIso_comp_embeds (isIso_completeSplitHypergraph_fin k (k + 1)) hemb)
    have hF₂ : singleMinCodegreeTuranDensity F₂ = 1 / 2 := by
      rw [← singleMinCodegreeTuranDensity_congr
        (isIso_iteratedColorHypergraph_fin k (by omega) 2)]
      exact (gamma_F2 (by omega)).2
    have hlt := minCodegreeTuranDensity_nonPrincipalPair_lt_half hk
    exact lt_min (lt_of_lt_of_le hlt hF₁) (hF₂ ▸ hlt)

end NonPrincipalUpper

end Papers.arxiv_2601_00758
