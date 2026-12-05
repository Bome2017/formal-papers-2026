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

public import Papers.arxiv_2601_00758.MubayiZhaoSubsampling

import PaperLib.Probability.Concentration.UniformSubset
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort

/-!
# Mubayi–Zhao Complete Split Hypergraph Bounds (`prop:MZ1`, `prop:MZ2`)

Formalization of the two propositions by Mubayi and Zhao cited in Section 4 of
Jun Gao, Oleg Pikhurko, Mingyuan Rong, and Shumin Sun, *Rational codegree Turán density of
hypergraphs* (`arXiv:2601.00758`), under standard Lean axioms:

1. **Proposition `prop:MZ1` (`main.tex:567-570`)**: `mubayiZhao_prop1` shows that for every
   `k ≥ 3`, there exists `ℓ > 0` (explicitly `ℓ = k + 1`) such that
   `γ(K^k(ℓ, ℓ)) ≥ 1 / 2`, proved via the ordered `Bool`-coloring hypergraph
   `orderedColorHypergraph` and the probabilistic mismatch bound `card_boolFun_mismatch_lt_le`.
   We also record `sub_one_le_of_half_le_singleMinCodegreeTuranDensity_completeSplit`, deducing
   `k - 1 ≤ ℓ` from positivity of `γ(K^k(ℓ, ℓ))`.
2. **Proposition `prop:MZ2` (`main.tex:572-579`)**: defines `mubayiZhaoRho k ℓ`, proves
   `mubayiZhaoRho_lt_half` (`ρ < 1 / 2` for `k ≥ 3`, `ℓ ≥ k - 1`) and `mubayiZhaoRho_nonneg`,
   and proves `mubayiZhao_prop2`: every sufficiently large `2`-colorable `k`-graph with minimum
   codegree at least `(ρ + ε) n` contains a copy of `K^k(ℓ, ℓ)`.

## Main declarations

- `Papers.arxiv_2601_00758.twoTopRemoved`
- `Papers.arxiv_2601_00758.orderedColorHypergraph`
- `Papers.arxiv_2601_00758.not_embeds_completeSplit_orderedColorHypergraph`
- `Papers.arxiv_2601_00758.exists_orderedColorHypergraph_minCodegree_ge`
- `Papers.arxiv_2601_00758.mubayiZhao_prop1`
- `Papers.arxiv_2601_00758.sub_one_le_of_half_le_singleMinCodegreeTuranDensity_completeSplit`
- `Papers.arxiv_2601_00758.mubayiZhaoRho`
- `Papers.arxiv_2601_00758.mubayiZhaoRho_lt_half`
- `Papers.arxiv_2601_00758.mubayiZhaoRho_nonneg`
- `Papers.arxiv_2601_00758.mubayiZhao_prop2`

## Source correspondence

All references are to `main.tex` (`arXiv:2601.00758`):

- Proposition `prop:MZ1` (`main.tex:567-570`): `orderedColorHypergraph`, `mubayiZhao_prop1`.
- Proposition `prop:MZ2` (`main.tex:572-579`): `mubayiZhaoRho`, `mubayiZhaoRho_lt_half`,
  `mubayiZhao_prop2`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti.UniformHypergraph
open scoped Topology

namespace Papers.arxiv_2601_00758

/-! ### 1. Ordered Color Hypergraph and Proposition `prop:MZ1` -/

section PropMZ1

/-- Given a finite subset `e ⊆ Fin n` of size at least `2`, returns `(e \ {m₁}, e \ {m₂})` where
`m₁ > m₂` are the largest and second-largest elements of `e`. Defaults to `(∅, ∅)` when
`#e < 2`. -/
def twoTopRemoved {n : ℕ} (e : Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  if h : 2 ≤ #e then
    let m₁ := e.max' (Finset.card_pos.mp (by omega))
    let m₂ := (e.erase m₁).max' (Finset.card_pos.mp (by
      rw [card_erase_of_mem (max'_mem e _)]; omega))
    (e.erase m₁, e.erase m₂)
  else (∅, ∅)

/-- Definitional unfolding of `twoTopRemoved`. -/
lemma twoTopRemoved_def {n : ℕ} (e : Finset (Fin n)) :
    twoTopRemoved e =
      if h : 2 ≤ #e then
        let m₁ := e.max' (Finset.card_pos.mp (by omega))
        let m₂ := (e.erase m₁).max' (Finset.card_pos.mp (by
          rw [card_erase_of_mem (max'_mem e _)]; omega))
        (e.erase m₁, e.erase m₂)
      else (∅, ∅) := by
  rfl

private lemma twoTopRemoved_eq {n : ℕ} {e : Finset (Fin n)} (h : 2 ≤ #e) {m₁ m₂ : Fin n}
    (hm₁ : ∀ h₁ : e.Nonempty, e.max' h₁ = m₁)
    (hm₂ : ∀ h₂ : (e.erase m₁).Nonempty, (e.erase m₁).max' h₂ = m₂) :
    twoTopRemoved e = (e.erase m₁, e.erase m₂) := by
  rw [twoTopRemoved_def]
  split_ifs
  dsimp only
  have h1 : e.max' (Finset.card_pos.mp (by omega)) = m₁ := hm₁ _
  simp_rw [h1]
  rw [hm₂ _]

private lemma twoTopRemoved_insert_pair_lt {n : ℕ} {S : Finset (Fin n)} {x y : Fin n}
    (hxS : ∀ z ∈ S, z < x) (hxy : x < y) :
    twoTopRemoved (insert x (insert y S)) = (insert x S, insert y S) := by
  have hx_not_S : x ∉ S := fun hx ↦ (hxS x hx).false
  have hy_not_S : y ∉ S := fun hy ↦ (hxy.trans (hxS y hy)).false
  have hx_not_yS : x ∉ insert y S := by simp [hxy.ne, hx_not_S]
  have hcard : 2 ≤ #(insert x (insert y S)) := by
    rw [card_insert_of_notMem hx_not_yS, card_insert_of_notMem hy_not_S]; omega
  have hm₁ : ∀ h₁ : (insert x (insert y S)).Nonempty,
      (insert x (insert y S)).max' h₁ = y := fun _ ↦
    le_antisymm (max'_le _ _ _ fun z hz ↦ (mem_insert.mp hz).elim (fun h ↦ h ▸ hxy.le)
      fun hz ↦ (mem_insert.mp hz).elim (fun h ↦ h ▸ le_rfl) fun hz ↦ (hxS z hz).le.trans hxy.le)
      (le_max' _ y (by simp))
  have her₁ : (insert x (insert y S)).erase y = insert x S := by
    ext z; by_cases hzy : z = y <;> simp [hzy, hxy.ne.symm, hy_not_S]
  have hm₂ : ∀ h₂ : ((insert x (insert y S)).erase y).Nonempty,
      ((insert x (insert y S)).erase y).max' h₂ = x := fun _ ↦ by
    simp_rw [her₁]
    exact le_antisymm (max'_le _ _ _ fun z hz ↦ (mem_insert.mp hz).elim
      (fun h ↦ h ▸ le_rfl) fun hz ↦ (hxS z hz).le) (le_max' _ x (by simp))
  rw [twoTopRemoved_eq hcard hm₁ hm₂, her₁, erase_insert hx_not_yS]

private lemma twoTopRemoved_insert_swap_ne {n : ℕ} {S : Finset (Fin n)} (hS : 2 ≤ #S)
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
      rw [twoTopRemoved_eq hcard hm₁ hm₂, her₁, her_swap sMax₂ hm₂S]
      simp [ref, not_lt.mpr hvm₂.le]
    · have hm₂ : ∀ h₂ : ((insert v S).erase sMax₁).Nonempty,
          ((insert v S).erase sMax₁).max' h₂ = v := fun _ ↦ by
        simp_rw [her₁]
        exact le_antisymm (max'_le _ _ _ fun z hz ↦ (mem_insert.mp hz).elim
          (fun h ↦ h ▸ le_rfl) fun hz ↦ (le_max' (S.erase sMax₁) z hz).trans hm₂v.le)
          (le_max' _ v (mem_insert_self v _))
      rw [twoTopRemoved_eq hcard hm₁ hm₂, her₁, erase_insert hvS]
      simp [ref, hm₂v]
  · have hm₁ : ∀ h₁ : (insert v S).Nonempty, (insert v S).max' h₁ = v := fun _ ↦
      le_antisymm (max'_le _ _ _ fun z hz ↦ (mem_insert.mp hz).elim (fun h ↦ h ▸ le_rfl)
        fun hz ↦ (le_max' S z hz).trans hm₁v.le) (le_max' _ v (mem_insert_self v S))
    have hm₂ : ∀ h₂ : ((insert v S).erase v).Nonempty,
        ((insert v S).erase v).max' h₂ = sMax₁ := fun _ ↦ by
      simp_rw [erase_insert hvS]; rfl
    rw [twoTopRemoved_eq hcard hm₁ hm₂, erase_insert hvS, her_swap sMax₁ hm₁S]
    simp [ref, T₁, hm₂_lt_m₁.trans hm₁v, ne_comm]

/-- The ordered `Bool`-coloring `k`-uniform hypergraph on `Fin n` (`2 ≤ k`): a `k`-subset `e` is an
edge iff `χ` assigns distinct colors to the two subsets obtained by removing the two largest
elements of `e`. -/
def orderedColorHypergraph {k n : ℕ} (_hk : 2 ≤ k) (χ : Finset (Fin n) → Bool) :
    TauCeti.UniformHypergraph k (Fin n) where
  edges := (univ : Finset (Fin n)).powersetCard k |>.filter fun e ↦
    χ (twoTopRemoved e).1 ≠ χ (twoTopRemoved e).2
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Edge finset of `orderedColorHypergraph`. -/
lemma orderedColorHypergraph_def {k n : ℕ} (hk : 2 ≤ k) (χ : Finset (Fin n) → Bool) :
    (orderedColorHypergraph hk χ).edges =
      ((univ : Finset (Fin n)).powersetCard k |>.filter fun e ↦
        χ (twoTopRemoved e).1 ≠ χ (twoTopRemoved e).2) := by
  rfl

/-- Membership characterization for edges of `orderedColorHypergraph`. -/
@[simp, grind =] lemma mem_edges_orderedColorHypergraph_iff {k n : ℕ} {hk : 2 ≤ k}
    {χ : Finset (Fin n) → Bool} {e : Finset (Fin n)} :
    e ∈ (orderedColorHypergraph hk χ).edges ↔
      #e = k ∧ χ (twoTopRemoved e).1 ≠ χ (twoTopRemoved e).2 := by
  rw [orderedColorHypergraph_def, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hc⟩, h⟩ ↦ ⟨hc, h⟩, fun ⟨hc, h⟩ ↦ ⟨⟨subset_univ e, hc⟩, h⟩⟩

private lemma isEmbed_swap_completeSplit {k t n : ℕ} {H : TauCeti.UniformHypergraph k (Fin n)}
    {f : Fin t ⊕ Fin t → Fin n} (hf : (completeSplitHypergraph k t).IsEmbed H f) :
    (completeSplitHypergraph k t).IsEmbed H (f ∘ Sum.swap) := by
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hswap_inj : Function.Injective (Sum.swap : Fin t ⊕ Fin t → Fin t ⊕ Fin t) :=
    fun x y h ↦ by cases x <;> cases y <;> simp_all
  refine isEmbed_iff.mpr ⟨hfinj.comp hswap_inj, isHom_iff.mpr fun e he ↦ ?_⟩
  rcases mem_edges_completeSplitHypergraph_iff.mp he with ⟨hec, h1 | h1⟩
  · have hflt : (e.image Sum.swap).filter (fun x ↦ x.isRight = true) =
        (e.filter (fun x ↦ x.isLeft = true)).image Sum.swap := by ext x; cases x <;> simp
    rw [← image_image]
    exact (isHom_iff.mp hfhom) (e.image Sum.swap) (mem_edges_completeSplitHypergraph_iff.mpr
      ⟨(card_image_of_injective e hswap_inj).trans hec,
        Or.inr (by rw [hflt, card_image_of_injective _ hswap_inj]; exact h1)⟩)
  · have hflt : (e.image Sum.swap).filter (fun x ↦ x.isLeft = true) =
        (e.filter (fun x ↦ x.isRight = true)).image Sum.swap := by ext x; cases x <;> simp
    rw [← image_image]
    exact (isHom_iff.mp hfhom) (e.image Sum.swap) (mem_edges_completeSplitHypergraph_iff.mpr
      ⟨(card_image_of_injective e hswap_inj).trans hec,
        Or.inl (by rw [hflt, card_image_of_injective _ hswap_inj]; exact h1)⟩)

private lemma not_isEmbed_orderedColor_of_lt {k n : ℕ} (hk : 3 ≤ k) (χ : Finset (Fin n) → Bool)
    {f : Fin (k + 1) ⊕ Fin (k + 1) → Fin n}
    (hf : (completeSplitHypergraph k (k + 1)).IsEmbed
      (orderedColorHypergraph (by omega : 2 ≤ k) χ) f) :
    let A := (univ : Finset (Fin (k + 1))).image (f ∘ Sum.inl)
    let B := (univ : Finset (Fin (k + 1))).image (f ∘ Sum.inr)
    ∀ (hA : #A = k + 1) (hB : #B = k + 1),
      A.orderEmbOfFin hA 0 < B.orderEmbOfFin hB ⟨k - 2, by omega⟩ → False := by
  intro A B hA hB hlt
  rcases isEmbed_iff.mp hf with ⟨_, hfhom⟩
  let a := A.orderEmbOfFin hA
  let b := B.orderEmbOfFin hB
  choose u hu using fun i : Fin (k + 1) ↦ show ∃ u, f (Sum.inl u) = a i from by
    rcases mem_image.mp (orderEmbOfFin_mem A hA i) with ⟨u, _, hu⟩; exact ⟨u, hu⟩
  choose v hv using fun i : Fin (k + 1) ↦ show ∃ v, f (Sum.inr v) = b i from by
    rcases mem_image.mp (orderEmbOfFin_mem B hB i) with ⟨v, _, hv⟩; exact ⟨v, hv⟩
  have hv_inj : Function.Injective v := fun i j hij ↦ b.injective (by rw [← hv i, ← hv j, hij])
  let S₀ : Finset (Fin n) := insert (a 0)
    ((univ : Finset (Fin (k - 3))).image fun i ↦ b ⟨i.1, by omega⟩)
  let S₀_pre : Finset (Fin (k + 1) ⊕ Fin (k + 1)) := insert (Sum.inl (u 0))
    ((univ : Finset (Fin (k - 3))).image fun i ↦ Sum.inr (v ⟨i.1, by omega⟩))
  have hS₀_img : S₀_pre.image f = S₀ := by
    ext z; simp [S₀_pre, S₀, image_insert, image_image, hu 0, hv]
  have hS₀_card : #S₀_pre = k - 2 := by
    have hinj_pre : Function.Injective
        (fun i : Fin (k - 3) ↦ Sum.inr (v ⟨i.1, by omega⟩) :
          Fin (k - 3) → Fin (k + 1) ⊕ Fin (k + 1)) := fun i₁ i₂ hEq ↦
      Fin.ext (by simpa using congrArg Fin.val (hv_inj (Sum.inr.inj hEq)))
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ hinj_pre, card_univ,
      Fintype.card_fin]
    omega
  have hS₀_lt : ∀ z ∈ S₀, z < b ⟨k - 2, by omega⟩ := fun z hz ↦
    (mem_insert.mp hz).elim (fun h ↦ h ▸ hlt) fun hz ↦ by
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      exact b.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hpair_ne : ∀ p q : Fin (k + 1), k - 2 ≤ p.1 → p < q →
      χ (insert (b p) S₀) ≠ χ (insert (b q) S₀) := by
    intro p q hp hpq
    have hnot_pre : ∀ r : Fin (k + 1), k - 2 ≤ r.1 → Sum.inr (v r) ∉ S₀_pre := fun r hr h ↦
      (mem_insert.mp h).elim Sum.inr_ne_inl fun h ↦ by
        rcases mem_image.mp h with ⟨i, _, hi⟩
        have hval : i.1 = r.1 := by simpa using congrArg Fin.val (hv_inj (Sum.inr.inj hi))
        omega
    have hp_not := hnot_pre p hp
    have hq_not := hnot_pre q (by have : p.1 < q.1 := hpq; omega)
    have hpq_ne : (Sum.inr (v p) : Fin (k + 1) ⊕ Fin (k + 1)) ≠ Sum.inr (v q) := fun h ↦
      hpq.ne (hv_inj (Sum.inr.inj h))
    let e₀ : Finset (Fin (k + 1) ⊕ Fin (k + 1)) :=
      insert (Sum.inr (v p)) (insert (Sum.inr (v q)) S₀_pre)
    have he₀_card : #e₀ = k := by
      have hp_not' : Sum.inr (v p) ∉ insert (Sum.inr (v q)) S₀_pre := by simp [hpq_ne, hp_not]
      rw [card_insert_of_notMem hp_not', card_insert_of_notMem hq_not, hS₀_card]; omega
    have he₀_left : e₀.filter (fun x ↦ x.isLeft = true) = {Sum.inl (u 0)} := by
      ext x
      simp only [e₀, S₀_pre, mem_filter, mem_insert, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | ⟨_, rfl⟩, hxl⟩ <;> simp at hxl ⊢
      · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    have himg_mem : e₀.image f ∈ (orderedColorHypergraph (by omega : 2 ≤ k) χ).edges :=
      (isHom_iff.mp hfhom) e₀ (mem_edges_completeSplitHypergraph_iff.mpr
        ⟨he₀_card, Or.inl (by rw [he₀_left, card_singleton])⟩)
    have htwo : twoTopRemoved (e₀.image f) = (insert (b p) S₀, insert (b q) S₀) := by
      rw [show e₀.image f = insert (b p) (insert (b q) S₀) by rw [← hS₀_img]; simp [e₀, hv p, hv q]]
      exact twoTopRemoved_insert_pair_lt (fun z hz ↦
        (hS₀_lt z hz).trans_le (b.monotone (Fin.mk_le_mk.mpr hp))) (b.strictMono hpq)
    have hne := (mem_edges_orderedColorHypergraph_iff.mp himg_mem).2
    rwa [htwo] at hne
  have h01 := hpair_ne ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (by simp) (Fin.mk_lt_mk.mpr (by omega))
  have h02 := hpair_ne ⟨k - 2, by omega⟩ ⟨k, by omega⟩ (by simp) (Fin.mk_lt_mk.mpr (by omega))
  have h12 := hpair_ne ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by simp; omega)
    (Fin.mk_lt_mk.mpr (by omega))
  cases h0 : χ (insert (b ⟨k - 2, by omega⟩) S₀) <;>
    cases h1 : χ (insert (b ⟨k - 1, by omega⟩) S₀) <;>
    cases h2 : χ (insert (b ⟨k, by omega⟩) S₀) <;> simp_all

/-- For every `k ≥ 3` and every Boolean coloring `χ` of subsets of `Fin n`, `K^k(k + 1, k + 1)`
does not embed into `orderedColorHypergraph _ χ`. -/
theorem not_embeds_completeSplit_orderedColorHypergraph {k n : ℕ} (hk : 3 ≤ k)
    (χ : Finset (Fin n) → Bool) :
    ¬ (completeSplitHypergraph k (k + 1)).Embeds
      (orderedColorHypergraph (by omega : 2 ≤ k) χ) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hfinj : Function.Injective f := (isEmbed_iff.mp hf).1
  let A := (univ : Finset (Fin (k + 1))).image (f ∘ Sum.inl)
  let B := (univ : Finset (Fin (k + 1))).image (f ∘ Sum.inr)
  have hA : #A = k + 1 := by
    rw [card_image_of_injective _ (hfinj.comp Sum.inl_injective), card_univ, Fintype.card_fin]
  have hB : #B = k + 1 := by
    rw [card_image_of_injective _ (hfinj.comp Sum.inr_injective), card_univ, Fintype.card_fin]
  have hdisj : Disjoint A B := disjoint_left.mpr fun z hzA hzB ↦ by
    rcases mem_image.mp hzA with ⟨u, _, rfl⟩; rcases mem_image.mp hzB with ⟨v, _, hv⟩
    exact Sum.inr_ne_inl (hfinj hv)
  let km2 : Fin (k + 1) := ⟨k - 2, by omega⟩
  have hne : A.orderEmbOfFin hA 0 ≠ B.orderEmbOfFin hB km2 := fun hEq ↦
    disjoint_left.mp hdisj (orderEmbOfFin_mem A hA 0) (hEq ▸ orderEmbOfFin_mem B hB km2)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_isEmbed_orderedColor_of_lt hk χ hf hA hB hlt
  · have hA' : (univ : Finset (Fin (k + 1))).image ((f ∘ Sum.swap) ∘ Sum.inl) = B := by
      ext z; simp [B]
    have hB' : (univ : Finset (Fin (k + 1))).image ((f ∘ Sum.swap) ∘ Sum.inr) = A := by
      ext z; simp [A]
    have hlt' : B.orderEmbOfFin hB 0 < A.orderEmbOfFin hA km2 :=
      ((B.orderEmbOfFin hB).monotone (Fin.zero_le km2)).trans_lt hgt |>.trans_le
        ((A.orderEmbOfFin hA).monotone (Fin.zero_le km2))
    refine not_isEmbed_orderedColor_of_lt hk χ (isEmbed_swap_completeSplit hf)
      (by rw [hA']; exact hB) (by rw [hB']; exact hA) ?_
    simpa only [hA', hB'] using hlt'

private def mismatchSet {n : ℕ} (S : Finset (Fin n)) (χ : Finset (Fin n) → Bool) :
    Finset (Fin n) :=
  if hS : 2 ≤ #S then
    let hS₁ : S.Nonempty := Finset.card_pos.mp (by omega)
    let sMax₁ := S.max' hS₁
    let hS₂ : (S.erase sMax₁).Nonempty := Finset.card_pos.mp (by
      rw [card_erase_of_mem (max'_mem S hS₁)]; omega)
    let sMax₂ := (S.erase sMax₁).max' hS₂
    let T₁ := fun v : Fin n ↦ insert v (S.erase sMax₁)
    let ref := fun v : Fin n ↦ if sMax₂ < v then S else insert v (S.erase sMax₂)
    ((univ : Finset (Fin n)) \ S).filter fun v ↦ χ (T₁ v) ≠ χ (ref v)
  else ∅

private lemma card_badColorings_le {k n : ℕ} (hk : 3 ≤ k) (hkn : k - 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) {S : Finset (Fin n)} (hS : #S = k - 1) :
    (#((univ : Finset (Finset (Fin n) → Bool)).filter fun χ ↦
        (#(mismatchSet S χ) : ℝ) < (1 / 2 - ε / 2) * ((n - (k - 1) : ℕ) : ℝ)) : ℝ) ≤
      (2 ^ Fintype.card (Finset (Fin n)) : ℝ) *
        Real.exp (-2 * (ε / 2) ^ 2 * ((n : ℝ) - ((k : ℝ) - 1))) := by
  have hS2 : 2 ≤ #S := by omega
  have hS₁ : S.Nonempty := Finset.card_pos.mp (by omega)
  let sMax₁ := S.max' hS₁
  have hS₂ : (S.erase sMax₁).Nonempty := Finset.card_pos.mp (by
    rw [card_erase_of_mem (max'_mem S hS₁)]; omega)
  let sMax₂ := (S.erase sMax₁).max' hS₂
  let A : Finset (Fin n) := (univ : Finset (Fin n)) \ S
  let T₁ : Fin n → Finset (Fin n) := fun v ↦ insert v (S.erase sMax₁)
  let ref : Fin n → Finset (Fin n) := fun v ↦ if sMax₂ < v then S else insert v (S.erase sMax₂)
  have hm_eq : ∀ χ, mismatchSet S χ = A.filter fun v ↦ χ (T₁ v) ≠ χ (ref v) := fun χ ↦ by
    simp only [mismatchSet, hS2, ↓reduceDIte]; rfl
  have hinj : Set.InjOn T₁ (A : Set (Fin n)) := fun v hv w _ hEq ↦ by
    have hvS : v ∉ S := (mem_sdiff.mp (mem_coe.mp hv)).2
    have hvin : v ∈ T₁ w := by rw [← hEq]; exact mem_insert_self v _
    exact (mem_insert.mp hvin).elim id fun hv_er ↦ absurd (erase_subset sMax₁ S hv_er) hvS
  have hdisj : ∀ v ∈ A, ∀ w ∈ A, T₁ w ≠ ref v := fun v _ w hw hEq ↦ by
    have hwS : w ∉ S := (mem_sdiff.mp hw).2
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
  have hA_card : #A = n - (k - 1) := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS]
  have hA_real : (#A : ℝ) = (n : ℝ) - ((k : ℝ) - 1) := by
    rw [hA_card, Nat.cast_sub hkn, Nat.cast_sub (by omega), Nat.cast_one]
  simpa only [hm_eq, hA_card, ← hA_real] using
    card_boolFun_mismatch_lt_le T₁ ref hinj hdisj (ε := ε / 2) (by positivity)

private lemma mismatchSet_subset_neighborhood {k n : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin n)} (hS : #S = k - 1) (χ : Finset (Fin n) → Bool) :
    mismatchSet S χ ⊆ (orderedColorHypergraph (by omega : 2 ≤ k) χ).neighborhood S := by
  have hS2 : 2 ≤ #S := by omega
  simp only [mismatchSet, hS2, ↓reduceDIte]
  intro v hv
  rcases mem_filter.mp hv with ⟨hvA, hne⟩
  have hvS : v ∉ S := (mem_sdiff.mp hvA).2
  refine ((orderedColorHypergraph (by omega : 2 ≤ k) χ).mem_neighborhood_iff_insert
    (by omega) hS).mpr ⟨hvS, mem_edges_orderedColorHypergraph_iff.mpr
      ⟨by rw [card_insert_of_notMem hvS, hS]; omega,
        (twoTopRemoved_insert_swap_ne hS2 hvS χ).mpr hne⟩⟩

/-- Probabilistic existence of a `Bool`-coloring `χ` on subsets of `Fin n` whose ordered color
hypergraph has minimum codegree at least `(1 / 2 - ε) * n` for all sufficiently large `n`. -/
theorem exists_orderedColorHypergraph_minCodegree_ge {k : ℕ} (hk : 3 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ χ : Finset (Fin n) → Bool,
        (1 / 2 - ε) * (n : ℝ) ≤
          ((orderedColorHypergraph (by omega : 2 ≤ k) χ).minCodegree : ℝ) := by
  let q : ℝ := Real.exp (ε ^ 2 / 2)
  have hq : 1 < q := Real.one_lt_exp_iff.mpr (by positivity)
  let C : ℝ := Real.exp (ε ^ 2 / 2 * ((k : ℝ) - 1))
  have hlim : Tendsto (fun n : ℕ ↦ C * (((n : ℝ) ^ (k - 1)) / q ^ n)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt (k - 1) hq).const_mul C
  rcases eventually_atTop.mp (hlim.eventually (Iio_mem_nhds one_pos)) with ⟨N₁, hN₁⟩
  let N : ℕ := max (max N₁ (k - 1)) (Nat.ceil (((k : ℝ) - 1) / ε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hkm1_le_n : k - 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hk_ceil : Nat.ceil (((k : ℝ) - 1) / ε) ≤ n := le_trans (le_max_right _ _) hn
  have hk_mul_eps : (k : ℝ) - 1 ≤ ε * (n : ℝ) :=
    ((div_le_iff₀ hε).mp ((Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr hk_ceil))).trans_eq
      (mul_comm _ _)
  let 𝒮 : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard (k - 1)
  let bad : Finset (Fin n) → Finset (Finset (Fin n) → Bool) := fun S ↦
    (univ : Finset (Finset (Fin n) → Bool)).filter fun χ ↦
      (#(mismatchSet S χ) : ℝ) < (1 / 2 - ε / 2) * ((n - (k - 1) : ℕ) : ℝ)
  have hbad_bound : ∀ S ∈ 𝒮,
      (#(bad S) : ℝ) ≤ (2 ^ Fintype.card (Finset (Fin n)) : ℝ) * (C / q ^ n) := fun S hS ↦ by
    have hexp : Real.exp (-2 * (ε / 2) ^ 2 * ((n : ℝ) - ((k : ℝ) - 1))) = C / q ^ n := by
      dsimp only [C, q]; rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; ring
    rw [← hexp]; exact card_badColorings_le hk hkm1_le_n hε (mem_powersetCard.mp hS).2
  let badAll := 𝒮.biUnion bad
  have hbadAll_lt : (#badAll : ℝ) < (2 ^ Fintype.card (Finset (Fin n)) : ℝ) := by
    have hreal : (#badAll : ℝ) ≤ ∑ S ∈ 𝒮, (#(bad S) : ℝ) := by exact_mod_cast card_biUnion_le
    have hchoose : (n.choose (k - 1) : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
      exact_mod_cast (Nat.descFactorial_le_pow n (k - 1)).trans' (by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos (k - 1)))
    calc (#badAll : ℝ)
        ≤ ∑ S ∈ 𝒮, (#(bad S) : ℝ) := hreal
      _ ≤ ∑ _S ∈ 𝒮, (2 ^ Fintype.card (Finset (Fin n)) : ℝ) * (C / q ^ n) :=
          sum_le_sum hbad_bound
      _ = (2 ^ Fintype.card (Finset (Fin n)) : ℝ) * (C * ((n.choose (k - 1) : ℝ) / q ^ n)) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (2 ^ Fintype.card (Finset (Fin n)) : ℝ) * (C * (((n : ℝ) ^ (k - 1)) / q ^ n)) := by
          gcongr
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
  let H := orderedColorHypergraph (by omega : 2 ≤ k) χ
  obtain ⟨S₀, hS₀_card, hS₀_eq⟩ := exists_codegree_eq_minCodegree H (by simpa using hkm1_le_n)
  rw [← hS₀_eq]
  have hχ_S₀ : χ ∉ bad S₀ := fun hmem ↦
    hχ_not_bad (mem_biUnion.mpr ⟨S₀, mem_powersetCard.mpr ⟨subset_univ S₀, hS₀_card⟩, hmem⟩)
  rw [mem_filter] at hχ_S₀
  have hcnt_ge : (1 / 2 - ε / 2) * ((n - (k - 1) : ℕ) : ℝ) ≤ (#(mismatchSet S₀ χ) : ℝ) := by
    by_contra hlt; exact hχ_S₀ ⟨mem_univ χ, not_le.mp hlt⟩
  have hcard_le_codeg : (#(mismatchSet S₀ χ) : ℝ) ≤ (H.codegree S₀ : ℝ) := by
    rw [← H.card_neighborhood_eq_codegree (by omega) hS₀_card]
    exact_mod_cast card_le_card (mismatchSet_subset_neighborhood hk hS₀_card χ)
  have hsub_real : ((n - (k - 1) : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) - 1) := by
    rw [Nat.cast_sub hkm1_le_n, Nat.cast_sub (by omega), Nat.cast_one]
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hhalf_diff : (1 / 2 - ε) * (n : ℝ) ≤ (1 / 2 - ε / 2) * ((n - (k - 1) : ℕ) : ℝ) := by
    rw [hsub_real]
    have h1 : (ε / 2) * ((k : ℝ) - 1) ≥ 0 := mul_nonneg (by positivity) hk1_nn
    nlinarith [hk_mul_eps, h1]
  exact hhalf_diff.trans (hcnt_ge.trans hcard_le_codeg)

/-- **Mubayi–Zhao (`MZ07`, Proposition 4.2; `prop:MZ1`, `main.tex:567-570`)**: for every `k ≥ 3`,
there exists `ℓ > 0` such that `γ(K^k(ℓ, ℓ)) ≥ 1 / 2` (witnessed by `ℓ = k + 1`). -/
theorem mubayiZhao_prop1 {k : ℕ} (hk : 3 ≤ k) :
    ∃ ℓ : ℕ, 0 < ℓ ∧
      (1 / 2 : ℝ) ≤ singleMinCodegreeTuranDensity (completeSplitHypergraph k ℓ) := by
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  rw [singleMinCodegreeTuranDensity_congr (isIso_completeSplitHypergraph_fin k (k + 1)),
    ← minCodegreeTuranDensity_singleton_eq]
  refine le_minCodegreeTuranDensity_of_seq fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_orderedColorHypergraph_minCodegree_ge hk hε
  refine (eventually_ge_atTop N).frequently.mp (Eventually.of_forall fun n hn ↦ ?_)
  obtain ⟨χ, hχ⟩ := hN n hn
  refine ⟨orderedColorHypergraph (by omega : 2 ≤ k) χ, isFree_singleton_iff.mpr fun hemb ↦ ?_, hχ⟩
  exact not_embeds_completeSplit_orderedColorHypergraph hk χ
    (isIso_comp_embeds (isIso_completeSplitHypergraph_fin k (k + 1)) hemb)

/-- Any complete split hypergraph `K^k(ℓ, ℓ)` (`2 ≤ k`) with positive codegree Turán density
satisfies `k - 1 ≤ ℓ`. -/
theorem sub_one_le_of_half_le_singleMinCodegreeTuranDensity_completeSplit {k ℓ : ℕ}
    (hk : 2 ≤ k) (hpos : 0 < singleMinCodegreeTuranDensity (completeSplitHypergraph k ℓ)) :
    k - 1 ≤ ℓ := by
  by_contra hlt
  have hemp : (completeSplitHypergraph k ℓ).edges = ∅ := by
    by_contra hne
    exact hlt (sub_one_le_of_edges_nonempty_completeSplit hk
      (Finset.nonempty_iff_ne_empty.mpr hne))
  have hseq : ∀ n : ℕ, 2 * ℓ ≤ n →
      singleMinCodegreeTuranNumber (completeSplitHypergraph k ℓ) n = 0 := fun n hn ↦ by
    have hcard : Fintype.card (Fin ℓ ⊕ Fin ℓ) ≤ n := by
      simpa [Fintype.card_sum, two_mul] using hn
    let eEmb : Fin ℓ ⊕ Fin ℓ → Fin n := fun x ↦
      ⟨(Fintype.equivFin (Fin ℓ ⊕ Fin ℓ) x).1,
        lt_of_lt_of_le (Fintype.equivFin (Fin ℓ ⊕ Fin ℓ) x).isLt hcard⟩
    have hinj : Function.Injective eEmb := fun x y hxy ↦
      (Fintype.equivFin (Fin ℓ ⊕ Fin ℓ)).injective
        (Fin.ext (by simpa [eEmb] using congrArg Fin.val hxy))
    have hfree_emp : ¬ (empty k (Fin n)).IsFree (singletonFamily (completeSplitHypergraph k ℓ)) :=
      fun hf ↦ isFree_singletonFamily_iff.mp hf (embeds_iff.mpr ⟨eEmb, isEmbed_iff.mpr
        ⟨hinj, isHom_iff.mpr fun e he ↦ by simp [hemp] at he⟩⟩)
    rw [singleMinCodegreeTuranNumber_def, minCodegreeTuranNumber_def]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦
      absurd ((mem_freeHypergraphs_iff.mp hH).mono_edges (by simp)) hfree_emp)
  have hzero_tend : Tendsto
      (fun n : ℕ ↦ (singleMinCodegreeTuranNumber (completeSplitHypergraph k ℓ) n : ℝ) / (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (2 * ℓ)] with n hn; simp [hseq n hn])
  linarith [tendsto_nhds_unique
    (tendsto_singleMinCodegreeTuranNumber_div (completeSplitHypergraph k ℓ)) hzero_tend]

end PropMZ1

/-! ### 2. Constant `mubayiZhaoRho` and Proposition `prop:MZ2` -/

section PropMZ2

/-- The Mubayi–Zhao codegree threshold constant
`ρ(k, ℓ) = (1 / 2) * (1 - 1 / choose ℓ (k - 1) + 1 / (choose ℓ (k - 1) * 2 ^ (1 / ℓ)))`
from Proposition `prop:MZ2` (`main.tex:574-577`). -/
noncomputable def mubayiZhaoRho (k ℓ : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 - 1 / (ℓ.choose (k - 1) : ℝ) +
    1 / ((ℓ.choose (k - 1) : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ)⁻¹)))

/-- Definitional unfolding of `mubayiZhaoRho`. -/
lemma mubayiZhaoRho_def (k ℓ : ℕ) :
    mubayiZhaoRho k ℓ = (1 / 2 : ℝ) * (1 - 1 / (ℓ.choose (k - 1) : ℝ) +
      1 / ((ℓ.choose (k - 1) : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ)⁻¹))) := by
  rfl

/-- For `k ≥ 3` and `ℓ ≥ k - 1`, `mubayiZhaoRho k ℓ < 1 / 2`. -/
theorem mubayiZhaoRho_lt_half {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : k - 1 ≤ ℓ) :
    mubayiZhaoRho k ℓ < 1 / 2 := by
  rw [mubayiZhaoRho_def]
  have hℓ_pos : 0 < ℓ := by omega
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ ((ℓ : ℝ)⁻¹) :=
    Real.one_lt_rpow (by norm_num) (inv_pos.mpr (Nat.cast_pos.mpr hℓ_pos))
  have hch_pos : (0 : ℝ) < (ℓ.choose (k - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓ)
  have hdiv_lt : 1 / ((ℓ.choose (k - 1) : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ)⁻¹)) <
      1 / (ℓ.choose (k - 1) : ℝ) :=
    one_div_lt_one_div_of_lt hch_pos (lt_mul_of_one_lt_right hch_pos hpow_gt)
  linarith

/-- `0 ≤ mubayiZhaoRho k ℓ` for all `k, ℓ : ℕ`. -/
theorem mubayiZhaoRho_nonneg (k ℓ : ℕ) : 0 ≤ mubayiZhaoRho k ℓ := by
  rw [mubayiZhaoRho_def]
  rcases Nat.eq_zero_or_pos (ℓ.choose (k - 1)) with h0 | hpos
  · simp [h0]
  · have hch_ge : (1 : ℝ) ≤ (ℓ.choose (k - 1) : ℝ) := by exact_mod_cast hpos
    have hdiv_le : 1 / (ℓ.choose (k - 1) : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hch_ge
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ)⁻¹) := Real.rpow_nonneg (by norm_num) _
    have hterm_nn : 0 ≤ 1 / ((ℓ.choose (k - 1) : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ)⁻¹)) := by positivity
    linarith

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  have hx := x.isLt
  rcases Nat.eq_zero_or_pos x.1 with h0 | hpos
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext (by omega))

private lemma two_color_parts_bounds {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 3 ≤ k) {H : TauCeti.UniformHypergraph k V} {c : V → Fin 2}
    (hc : ∀ e ∈ H.edges, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v)
    (hn : 2 * (k - 1) ≤ Fintype.card V) (hmin : k - 1 ≤ H.minCodegree) :
    let X := (univ : Finset V).filter fun v ↦ c v = 0
    let Y := (univ : Finset V).filter fun v ↦ c v = 1
    Disjoint X Y ∧ X ∪ Y = univ ∧ #X + #Y = Fintype.card V ∧
      (∀ S ∈ X.powersetCard (k - 1), H.neighborhood S ⊆ Y) ∧
      (∀ S ∈ Y.powersetCard (k - 1), H.neighborhood S ⊆ X) ∧
      H.minCodegree ≤ #X ∧ H.minCodegree ≤ #Y := by
  intro X Y
  have hdisj : Disjoint X Y := disjoint_left.mpr fun v hvX hvY ↦ by
    have h0 := (mem_filter.mp hvX).2
    have h1 := (mem_filter.mp hvY).2
    omega
  have hunion : X ∪ Y = univ := by
    ext v; simp only [X, Y, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact fin_two_cases (c v)
  have hsum : #X + #Y = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have hnbd_class : ∀ b₀ b₁ : Fin 2, b₀ ≠ b₁ →
      ∀ S ∈ ((univ : Finset V).filter fun v ↦ c v = b₀).powersetCard (k - 1),
        H.neighborhood S ⊆ (univ : Finset V).filter fun v ↦ c v = b₁ := by
    intro b₀ b₁ hne_b S hS v hv
    rcases mem_powersetCard.mp hS with ⟨hSX, hScard⟩
    rcases hc (insert v S) ((H.mem_neighborhood_iff_insert (by omega) hScard).mp hv).2 with
      ⟨u₁, hu₁, u₂, hu₂, hne⟩
    have hcv_ne : c v ≠ b₀ := fun hvb ↦ by
      have hall : ∀ w ∈ insert v S, c w = b₀ := fun w hw ↦
        (mem_insert.mp hw).elim (fun h ↦ by rw [h, hvb]) fun hwS ↦ (mem_filter.mp (hSX hwS)).2
      exact hne ((hall u₁ hu₁).trans (hall u₂ hu₂).symm)
    refine mem_filter.mpr ⟨mem_univ v, ?_⟩
    rcases fin_two_cases (c v) with h0 | h1 <;> rcases fin_two_cases b₀ with hb0 | hb0 <;>
      rcases fin_two_cases b₁ with hb1 | hb1 <;> simp_all
  have hnbd_X := hnbd_class 0 1 (by decide)
  have hnbd_Y := hnbd_class 1 0 (by decide)
  have hmin_side : ∀ {U W : Finset V},
      (∀ S ∈ U.powersetCard (k - 1), H.neighborhood S ⊆ W) → k - 1 ≤ #U → H.minCodegree ≤ #W :=
    fun hUW hkU ↦ by
      obtain ⟨S, hSU, hScard⟩ := exists_subset_card_eq hkU
      have h1 : H.minCodegree ≤ #(H.neighborhood S) := by
        rw [H.card_neighborhood_eq_codegree (by omega) hScard]
        exact H.minCodegree_le_codegree hScard
      exact h1.trans (card_le_card (hUW S (mem_powersetCard.mpr ⟨hSU, hScard⟩)))
  have hsum' : #X + #Y = Fintype.card V := hsum
  have hXY_ge : H.minCodegree ≤ #X ∧ H.minCodegree ≤ #Y := by
    by_cases hX : k - 1 ≤ #X
    · have hY_ge := hmin_side hnbd_X hX
      exact ⟨hmin_side hnbd_Y (hmin.trans hY_ge), hY_ge⟩
    · have hY : k - 1 ≤ #Y := by dsimp only [X, Y] at hsum' hX ⊢; omega
      have hX_ge := hmin_side hnbd_Y hY
      exact ⟨hX_ge, hmin_side hnbd_X (hmin.trans hX_ge)⟩
  exact ⟨hdisj, hunion, hsum, hnbd_X, hnbd_Y, hXY_ge.1, hXY_ge.2⟩

private lemma common_nbd_card_ge {k ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 3 ≤ k) {H : TauCeti.UniformHypergraph k V} {X Y : Finset V}
    (hdisj : Disjoint X Y) (hnbd : ∀ S ∈ X.powersetCard (k - 1), H.neighborhood S ⊆ Y)
    (hminY : H.minCodegree ≤ #Y) (hY_pos : 0 < #Y) {A : Finset V} (hA : A ∈ X.powersetCard ℓ) :
    let Y_A := Y.filter fun v ↦ ∀ S ∈ A.powersetCard (k - 1), insert v S ∈ H.edges
    (#Y : ℝ) * (1 - (ℓ.choose (k - 1) : ℝ) * (1 - (H.minCodegree : ℝ) / (#Y : ℝ))) ≤
      (#Y_A : ℝ) := by
  intro Y_A
  rcases mem_powersetCard.mp hA with ⟨hAX, hAcard⟩
  have hdiff_sub : Y \ Y_A ⊆
      (A.powersetCard (k - 1)).biUnion fun S ↦ Y \ H.neighborhood S := fun v hv ↦ by
    rcases mem_sdiff.mp hv with ⟨hvY, hv_not⟩
    simp only [Y_A, mem_filter, hvY, true_and, not_forall] at hv_not
    rcases hv_not with ⟨S, hSA, hnot_edge⟩
    have hvS : v ∉ S := fun hvS ↦
      disjoint_left.mp hdisj ((mem_powersetCard.mp hSA).1.trans hAX hvS) hvY
    have hv_not_nbd : v ∉ H.neighborhood S := fun hmem ↦
      hnot_edge ((H.mem_neighborhood_iff_insert (by omega) (mem_powersetCard.mp hSA).2).mp hmem).2
    exact mem_biUnion.mpr ⟨S, hSA, mem_sdiff.mpr ⟨hvY, hv_not_nbd⟩⟩
  have hterm_le : ∀ S ∈ A.powersetCard (k - 1), #(Y \ H.neighborhood S) ≤ #Y - H.minCodegree :=
    fun S hS ↦ by
      rcases mem_powersetCard.mp hS with ⟨hSA, hScard⟩
      have hsub : H.neighborhood S ⊆ Y := hnbd S (mem_powersetCard.mpr ⟨hSA.trans hAX, hScard⟩)
      have hcard_ge : H.minCodegree ≤ #(H.neighborhood S) := by
        rw [H.card_neighborhood_eq_codegree (by omega) hScard]
        exact H.minCodegree_le_codegree hScard
      rw [card_sdiff_of_subset hsub]; omega
  have hdiff_le : #(Y \ Y_A) ≤ ℓ.choose (k - 1) * (#Y - H.minCodegree) := by
    calc #(Y \ Y_A) ≤ #((A.powersetCard (k - 1)).biUnion fun S ↦ Y \ H.neighborhood S) :=
          card_le_card hdiff_sub
      _ ≤ ∑ S ∈ A.powersetCard (k - 1), #(Y \ H.neighborhood S) := card_biUnion_le
      _ ≤ ∑ _S ∈ A.powersetCard (k - 1), (#Y - H.minCodegree) := sum_le_sum hterm_le
      _ = ℓ.choose (k - 1) * (#Y - H.minCodegree) := by
          rw [sum_const, card_powersetCard, hAcard, smul_eq_mul]
  have hpart : #Y_A + #(Y \ Y_A) = #Y := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right,
      union_sdiff_of_subset (filter_subset _ Y)]
  have hdiff_r : (#(Y \ Y_A) : ℝ) ≤
      (ℓ.choose (k - 1) : ℝ) * ((#Y : ℝ) - (H.minCodegree : ℝ)) := by
    have h1 : (#(Y \ Y_A) : ℝ) ≤ ((ℓ.choose (k - 1) * (#Y - H.minCodegree) : ℕ) : ℝ) := by
      exact_mod_cast hdiff_le
    rwa [Nat.cast_mul, Nat.cast_sub hminY] at h1
  have hpart_r : (#Y_A : ℝ) + (#(Y \ Y_A) : ℝ) = (#Y : ℝ) := by exact_mod_cast hpart
  have hY_ne : (#Y : ℝ) ≠ 0 := (Nat.cast_pos.mpr hY_pos).ne'
  calc (#Y : ℝ) * (1 - (ℓ.choose (k - 1) : ℝ) * (1 - (H.minCodegree : ℝ) / (#Y : ℝ)))
      = (#Y : ℝ) - (ℓ.choose (k - 1) : ℝ) * ((#Y : ℝ) - (H.minCodegree : ℝ)) := by
        field_simp [hY_ne]
    _ ≤ (#Y_A : ℝ) := by linarith

private lemma am_hm_sum_div_ge_four {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 ≤ (x + y) / x + (x + y) / y := by
  have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  rw [div_add_div _ _ hx.ne' hy.ne', le_div_iff₀ (mul_pos hx hy)]
  nlinarith

private lemma lower_bound_choose_ratio_avg {ℓ : ℕ} {V : Type*}
    (hℓ2 : 2 ≤ ℓ) {X Y : Finset V} (hℓX : ℓ ≤ #X) (hℓY : ℓ ≤ #Y)
    {η' L : ℝ} (hη'0 : 0 < η') (hη'1 : η' ≤ 1) (hY_ge : (ℓ : ℝ) ^ 2 / η' ^ 2 ≤ (#Y : ℝ))
    (hL1 : L ≤ 1) (f : Finset V → Finset V)
    (hf : ∀ A ∈ X.powersetCard ℓ, f A ⊆ Y ∧ max L 0 ≤ (#(f A) : ℝ) / (#Y : ℝ)) :
    (max L 0) ^ ℓ - η' ≤
      (∑ A ∈ X.powersetCard ℓ, ((#(f A)).choose ℓ : ℝ)) /
        (((#X).choose ℓ : ℝ) * ((#Y).choose ℓ : ℝ)) := by
  have hY_pos : (0 : ℝ) < (#Y : ℝ) :=
    (show (0 : ℝ) < (ℓ : ℝ) ^ 2 / η' ^ 2 by positivity).trans_le hY_ge
  have hchX_pos : (0 : ℝ) < ((#X).choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓX)
  have hchY_pos : (0 : ℝ) < ((#Y).choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓY)
  have hterm : ∀ A ∈ X.powersetCard ℓ,
      ((max L 0) ^ ℓ - η') * ((#Y).choose ℓ : ℝ) ≤ ((#(f A)).choose ℓ : ℝ) := by
    intro A hA
    rw [← le_div_iff₀ hchY_pos]
    rcases hf A hA with ⟨hfY, hL_le⟩
    let q := #(f A)
    have hL_nn : 0 ≤ max L 0 := le_max_right L 0
    have hL_le1 : max L 0 ≤ 1 := max_le hL1 zero_le_one
    by_cases hlt : (q : ℝ) < (ℓ : ℝ) ^ 2 / η'
    · have hpow_le : (max L 0) ^ ℓ ≤ max L 0 :=
        (pow_le_pow_of_le_one hL_nn hL_le1 (by omega)).trans_eq (pow_one _)
      have hdiv_le : (q : ℝ) / (#Y : ℝ) ≤ η' := by
        have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by positivity
        calc (q : ℝ) / (#Y : ℝ)
            ≤ ((ℓ : ℝ) ^ 2 / η') / (#Y : ℝ) := div_le_div_of_nonneg_right hlt.le hY_pos.le
          _ ≤ ((ℓ : ℝ) ^ 2 / η') / ((ℓ : ℝ) ^ 2 / η' ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hY_ge
          _ = η' := by field_simp [hη'0.ne', hℓ2_pos.ne']
      exact (by linarith [hpow_le.trans (hL_le.trans hdiv_le)] : (max L 0) ^ ℓ - η' ≤ 0).trans
        (by positivity)
    · have hq_ge : (ℓ : ℝ) ^ 2 / η' ≤ (q : ℝ) := not_lt.mp hlt
      have hℓ_r_le_sq : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
        nlinarith
      have hℓq : ℓ ≤ q := by
        exact_mod_cast hℓ_r_le_sq.trans (((le_div_iff₀ hη'0).mpr
          (mul_le_of_le_one_right (by positivity) hη'1)).trans hq_ge)
      have hq_pos : 0 < q := by omega
      have hbounds := (pow_div_sub_choose_div_choose_bounds hq_pos hℓq (card_le_card hfY)).2
      have herr : (ℓ : ℝ) ^ 2 / (q : ℝ) ≤ η' := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hq_pos)]
        linarith [(div_le_iff₀ hη'0).mp hq_ge]
      have hpow_mono : (max L 0) ^ ℓ ≤ (q : ℝ) ^ ℓ / (#Y : ℝ) ^ ℓ := by
        rw [← div_pow]; exact pow_le_pow_left₀ hL_nn hL_le ℓ
      linarith
  have hsum : ((#X).choose ℓ : ℝ) * (((max L 0) ^ ℓ - η') * ((#Y).choose ℓ : ℝ)) ≤
      ∑ A ∈ X.powersetCard ℓ, ((#(f A)).choose ℓ : ℝ) := by
    calc ((#X).choose ℓ : ℝ) * (((max L 0) ^ ℓ - η') * ((#Y).choose ℓ : ℝ))
        = ∑ _A ∈ X.powersetCard ℓ, (((max L 0) ^ ℓ - η') * ((#Y).choose ℓ : ℝ)) := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]
      _ ≤ ∑ A ∈ X.powersetCard ℓ, ((#(f A)).choose ℓ : ℝ) := sum_le_sum hterm
  rw [le_div_iff₀ (mul_pos hchX_pos hchY_pos)]
  linarith

private lemma embeds_completeSplit_of_common_nbd {k ℓ : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} {X Y A B : Finset V} (hdisj : Disjoint X Y)
    (hAX : A ⊆ X) (hAcard : #A = ℓ) (hBY : B ⊆ Y) (hBcard : #B = ℓ)
    (hYA : ∀ y ∈ B, ∀ S ∈ A.powersetCard (k - 1), insert y S ∈ H.edges)
    (hXB : ∀ x ∈ A, ∀ S ∈ B.powersetCard (k - 1), insert x S ∈ H.edges) :
    (completeSplitHypergraph k ℓ).Embeds H := by
  let φA : Fin ℓ ≃ ↥A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
  let φB : Fin ℓ ≃ ↥B := (Fintype.equivFinOfCardEq (by simp [hBcard])).symm
  let f : Fin ℓ ⊕ Fin ℓ → V := Sum.elim (fun i ↦ (φA i).1) (fun j ↦ (φB j).1)
  have hfinj : Function.Injective f := fun x₁ x₂ hEq ↦ by
    rcases x₁ with i₁ | j₁ <;> rcases x₂ with i₂ | j₂
    · exact congrArg Sum.inl (φA.injective (Subtype.ext hEq))
    · exact absurd (hBY (φB j₂).2) (disjoint_left.mp hdisj
        (by rw [show (φB j₂).1 = (φA i₁).1 from hEq.symm]; exact hAX (φA i₁).2))
    · exact absurd (hAX (φA i₂).2) (disjoint_left.mp hdisj.symm
        (by rw [show (φA i₂).1 = (φB j₁).1 from hEq.symm]; exact hBY (φB j₁).2))
    · exact congrArg Sum.inr (φB.injective (Subtype.ext hEq))
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rcases mem_edges_completeSplitHypergraph_iff.mp he with ⟨hec, h1 | h1⟩
  · rcases card_eq_one.mp h1 with ⟨u, hu⟩
    have huL := hu ▸ mem_singleton_self u
    rcases u with i | j
    · let S := (e.erase (Sum.inl i)).image f
      have hSB : S ⊆ B := fun v hv ↦ by
        rcases mem_image.mp hv with ⟨z, hz, rfl⟩; rcases mem_erase.mp hz with ⟨hzi, hze⟩
        rcases z with i' | j'
        · exact absurd (mem_singleton.mp (hu ▸ mem_filter.mpr ⟨hze, rfl⟩)) hzi
        · exact (φB j').2
      rw [show e.image f = insert (f (Sum.inl i)) S by
        rw [← image_insert, insert_erase (mem_filter.mp huL).1]]
      exact hXB (f (Sum.inl i)) (φA i).2 S (mem_powersetCard.mpr ⟨hSB, by
        rw [card_image_of_injective _ hfinj, card_erase_of_mem (mem_filter.mp huL).1, hec]⟩)
    · simp at huL
  · rcases card_eq_one.mp h1 with ⟨u, hu⟩
    have huR := hu ▸ mem_singleton_self u
    rcases u with i | j
    · simp at huR
    · let S := (e.erase (Sum.inr j)).image f
      have hSA : S ⊆ A := fun v hv ↦ by
        rcases mem_image.mp hv with ⟨z, hz, rfl⟩; rcases mem_erase.mp hz with ⟨hzj, hze⟩
        rcases z with i' | j'
        · exact (φA i').2
        · exact absurd (mem_singleton.mp (hu ▸ mem_filter.mpr ⟨hze, rfl⟩)) hzj
      rw [show e.image f = insert (f (Sum.inr j)) S by
        rw [← image_insert, insert_erase (mem_filter.mp huR).1]]
      exact hYA (f (Sum.inr j)) (φB j).2 S (mem_powersetCard.mpr ⟨hSA, by
        rw [card_image_of_injective _ hfinj, card_erase_of_mem (mem_filter.mp huR).1, hec]⟩)

private lemma card_prod_filter_right {V : Type*} [DecidableEq V] (U : Finset (Finset V))
    (Y : Finset V) (ℓ : ℕ) (g : Finset V → Finset V) (hg : ∀ A ∈ U, g A ⊆ Y) :
    #((U ×ˢ Y.powersetCard ℓ).filter fun p ↦ p.2 ⊆ g p.1) =
      ∑ A ∈ U, (#(g A)).choose ℓ := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [← sum_filter, ← card_eq_sum_ones, ← card_powersetCard]
  congr 1; ext B; simp only [mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hBc⟩, hBg⟩ ↦ ⟨hBg, hBc⟩, fun ⟨hBg, hBc⟩ ↦ ⟨⟨hBg.trans (hg A hA), hBc⟩, hBg⟩⟩

private lemma card_prod_filter_left {V : Type*} [DecidableEq V] (X : Finset V)
    (W : Finset (Finset V)) (ℓ : ℕ) (g : Finset V → Finset V) (hg : ∀ B ∈ W, g B ⊆ X) :
    #((X.powersetCard ℓ ×ˢ W).filter fun p ↦ p.1 ⊆ g p.2) =
      ∑ B ∈ W, (#(g B)).choose ℓ := by
  rw [card_eq_sum_ones, sum_filter, sum_product_right]
  refine sum_congr rfl fun B hB ↦ ?_
  rw [← sum_filter, ← card_eq_sum_ones, ← card_powersetCard]
  congr 1; ext A; simp only [mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hAc⟩, hAg⟩ ↦ ⟨hAg, hAc⟩, fun ⟨hAg, hAc⟩ ↦ ⟨⟨hAg.trans (hg B hB), hAc⟩, hAg⟩⟩

/-- **Mubayi–Zhao (`MZ07`, Proposition 4.3; `prop:MZ2`, `main.tex:572-579`)**: for `k ≥ 3`,
`ℓ ≥ k - 1`, and `ε > 0`, there exists `N` such that every `2`-colorable `k`-graph `H` on
`n > N` vertices with `δ_{k-1}(H) ≥ (ρ(k, ℓ) + ε) n` contains a copy of `K^k(ℓ, ℓ)`. -/
theorem mubayiZhao_prop2 {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : k - 1 ≤ ℓ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (H : TauCeti.UniformHypergraph k V),
      N < Fintype.card V → H.IsColorable 2 →
      (mubayiZhaoRho k ℓ + ε) * (Fintype.card V : ℝ) ≤ (H.minCodegree : ℝ) →
      (completeSplitHypergraph k ℓ).Embeds H := by
  have hℓ2 : 2 ≤ ℓ := by omega
  let c : ℝ := (ℓ.choose (k - 1) : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos hℓ)
  let p : ℝ := 1 / (2 : ℝ) ^ ((ℓ : ℝ)⁻¹)
  have hp_pos : 0 < p := by positivity
  have hp_pow : p ^ ℓ = 1 / 2 := by
    dsimp only [p]
    rw [div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  let η : ℝ := (p + 2 * c * ε) ^ ℓ - 1 / 2
  have hη_pos : 0 < η := by
    have hlt : p ^ ℓ < (p + 2 * c * ε) ^ ℓ :=
      pow_lt_pow_left₀ (by linarith [mul_pos (mul_pos two_pos hc_pos) hε]) hp_pos.le (by omega)
    dsimp only [η]; linarith
  let η' : ℝ := min (η / 2) 1
  have hη'_pos : 0 < η' := lt_min (by positivity) one_pos
  have hη'_le1 : η' ≤ 1 := min_le_right _ _
  have hη'_half : 2 * η' ≤ η := by linarith [min_le_left (η / 2) 1]
  let N : ℕ := max (2 * (k - 1)) (Nat.ceil (((ℓ : ℝ) ^ 2 / η' ^ 2) / ε))
  refine ⟨N, fun {V} _ _ H hn_gt hcol hdeg ↦ ?_⟩
  let n := Fintype.card V
  have hn_ge : N ≤ n := hn_gt.le
  have hn_2k : 2 * (k - 1) ≤ n := (le_max_left _ _).trans hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ceil : (ℓ : ℝ) ^ 2 / η' ^ 2 ≤ ε * (n : ℝ) := by
    have h1 : Nat.ceil (((ℓ : ℝ) ^ 2 / η' ^ 2) / ε) ≤ n := (le_max_right _ _).trans hn_ge
    exact ((div_le_iff₀ hε).mp ((Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr h1))).trans_eq
      (mul_comm _ _)
  have hℓ_le_sq : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 / η' ^ 2 := by
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    have hsq1 : η' ^ 2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ (sq_pos_of_pos hη'_pos)]; nlinarith [hℓ1, hsq1]
  have hkm1_le_eps : ((k - 1 : ℕ) : ℝ) ≤ ε * (n : ℝ) :=
    (by exact_mod_cast hℓ : ((k - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ)).trans (hℓ_le_sq.trans hn_ceil)
  have hmin_ge_eps : ε * (n : ℝ) ≤ (H.minCodegree : ℝ) := by
    have hrho := mubayiZhaoRho_nonneg k ℓ
    linarith [mul_le_mul_of_nonneg_right (by linarith : ε ≤ mubayiZhaoRho k ℓ + ε) hn_pos.le]
  have hkm1_le_min : k - 1 ≤ H.minCodegree := by exact_mod_cast hkm1_le_eps.trans hmin_ge_eps
  rcases isColorable_iff.mp hcol with ⟨col, hcol_prop⟩
  obtain ⟨hdisj, _, hsum_XY, hnbd_X, hnbd_Y, hmin_X, hmin_Y⟩ :=
    two_color_parts_bounds hk hcol_prop hn_2k hkm1_le_min
  let X := (univ : Finset V).filter fun v ↦ col v = 0
  let Y := (univ : Finset V).filter fun v ↦ col v = 1
  have hX_ceil : (ℓ : ℝ) ^ 2 / η' ^ 2 ≤ (#X : ℝ) :=
    hn_ceil.trans (hmin_ge_eps.trans (by exact_mod_cast hmin_X))
  have hY_ceil : (ℓ : ℝ) ^ 2 / η' ^ 2 ≤ (#Y : ℝ) :=
    hn_ceil.trans (hmin_ge_eps.trans (by exact_mod_cast hmin_Y))
  have hℓX : ℓ ≤ #X := by exact_mod_cast hℓ_le_sq.trans hX_ceil
  have hℓY : ℓ ≤ #Y := by exact_mod_cast hℓ_le_sq.trans hY_ceil
  have hX_pos_r : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY_pos_r : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr (by omega)
  let Y_A : Finset V → Finset V := fun A ↦
    Y.filter fun v ↦ ∀ S ∈ A.powersetCard (k - 1), insert v S ∈ H.edges
  let X_B : Finset V → Finset V := fun B ↦
    X.filter fun v ↦ ∀ S ∈ B.powersetCard (k - 1), insert v S ∈ H.edges
  let L_Y : ℝ := 1 - c * (1 - (H.minCodegree : ℝ) / (#Y : ℝ))
  let L_X : ℝ := 1 - c * (1 - (H.minCodegree : ℝ) / (#X : ℝ))
  have hL_Y_le1 : L_Y ≤ 1 := by
    have h : (H.minCodegree : ℝ) ≤ (#Y : ℝ) := by exact_mod_cast hmin_Y
    linarith [mul_nonneg hc_pos.le (sub_nonneg.mpr ((div_le_one hY_pos_r).mpr h))]
  have hL_X_le1 : L_X ≤ 1 := by
    have h : (H.minCodegree : ℝ) ≤ (#X : ℝ) := by exact_mod_cast hmin_X
    linarith [mul_nonneg hc_pos.le (sub_nonneg.mpr ((div_le_one hX_pos_r).mpr h))]
  have hYA_bound : ∀ A ∈ X.powersetCard ℓ,
      Y_A A ⊆ Y ∧ max L_Y 0 ≤ (#(Y_A A) : ℝ) / (#Y : ℝ) := fun A hA ↦ by
    refine ⟨filter_subset _ Y, max_le ?_ (by positivity)⟩
    rw [le_div_iff₀ hY_pos_r, mul_comm]
    exact common_nbd_card_ge hk hdisj hnbd_X hmin_Y (by omega) hA
  have hXB_bound : ∀ B ∈ Y.powersetCard ℓ,
      X_B B ⊆ X ∧ max L_X 0 ≤ (#(X_B B) : ℝ) / (#X : ℝ) := fun B hB ↦ by
    refine ⟨filter_subset _ X, max_le ?_ (by positivity)⟩
    rw [le_div_iff₀ hX_pos_r, mul_comm]
    exact common_nbd_card_ge hk hdisj.symm hnbd_Y hmin_X (by omega) hB
  have hamhm : (4 : ℝ) ≤ (n : ℝ) / (#X : ℝ) + (n : ℝ) / (#Y : ℝ) := by
    have hsum_r : (#X : ℝ) + (#Y : ℝ) = (n : ℝ) := by exact_mod_cast hsum_XY
    rw [← hsum_r]; exact am_hm_sum_div_ge_four hX_pos_r hY_pos_r
  have h4c_rho : 4 * c * mubayiZhaoRho k ℓ = 2 * c - 2 + 2 * p := by
    rw [mubayiZhaoRho_def]
    have h2l_ne : (2 : ℝ) ^ ((ℓ : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hch_ne : (ℓ.choose (k - 1) : ℝ) ≠ 0 := hc_pos.ne'
    dsimp only [c, p]; field_simp [hch_ne, h2l_ne]; ring
  have hdeg_div : mubayiZhaoRho k ℓ + ε ≤ (H.minCodegree : ℝ) / (n : ℝ) :=
    (le_div_iff₀ hn_pos).mpr hdeg
  have hsum_L : 2 * p + 4 * c * ε ≤ L_Y + L_X := by
    have hL_eq : L_Y + L_X = 2 - 2 * c +
        c * ((H.minCodegree : ℝ) / (n : ℝ)) * ((n : ℝ) / (#X : ℝ) + (n : ℝ) / (#Y : ℝ)) := by
      dsimp only [L_Y, L_X]; field_simp [hn_pos.ne', hX_pos_r.ne', hY_pos_r.ne']; ring
    have hprod_ge : 4 * c * (mubayiZhaoRho k ℓ + ε) ≤
        c * ((H.minCodegree : ℝ) / (n : ℝ)) * ((n : ℝ) / (#X : ℝ) + (n : ℝ) / (#Y : ℝ)) :=
      calc 4 * c * (mubayiZhaoRho k ℓ + ε)
          ≤ 4 * c * ((H.minCodegree : ℝ) / (n : ℝ)) := by gcongr
        _ = c * ((H.minCodegree : ℝ) / (n : ℝ)) * 4 := by ring
        _ ≤ _ := by gcongr
    linarith
  have hm_ge : p + 2 * c * ε ≤ (max L_Y 0 + max L_X 0) / 2 := by
    linarith [add_le_add (le_max_left L_Y 0) (le_max_left L_X 0)]
  have hconv : ((max L_Y 0 + max L_X 0) / 2) ^ ℓ ≤
      ((max L_Y 0) ^ ℓ + (max L_X 0) ^ ℓ) / 2 := by
    have h := (convexOn_pow (𝕜 := ℝ) ℓ).2 (le_max_right L_Y 0) (le_max_right L_X 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h; convert h using 1 <;> ring
  have hpow_sum : 1 + 2 * η ≤ (max L_Y 0) ^ ℓ + (max L_X 0) ^ ℓ := by
    have h1 : (p + 2 * c * ε) ^ ℓ ≤ ((max L_Y 0 + max L_X 0) / 2) ^ ℓ :=
      pow_le_pow_left₀ (by positivity) hm_ge ℓ
    dsimp only [η] at *; linarith
  have hP₁_avg := lower_bound_choose_ratio_avg hℓ2 hℓX hℓY hη'_pos hη'_le1 hY_ceil hL_Y_le1
    Y_A hYA_bound
  have hP₂_avg := lower_bound_choose_ratio_avg hℓ2 hℓY hℓX hη'_pos hη'_le1 hX_ceil hL_X_le1
    X_B hXB_bound
  let P₁ := (X.powersetCard ℓ ×ˢ Y.powersetCard ℓ).filter fun p ↦ p.2 ⊆ Y_A p.1
  let P₂ := (X.powersetCard ℓ ×ˢ Y.powersetCard ℓ).filter fun p ↦ p.1 ⊆ X_B p.2
  have hP₁_card : #P₁ = ∑ A ∈ X.powersetCard ℓ, (#(Y_A A)).choose ℓ :=
    card_prod_filter_right (X.powersetCard ℓ) Y ℓ Y_A fun A _ ↦ filter_subset _ Y
  have hP₂_card : #P₂ = ∑ B ∈ Y.powersetCard ℓ, (#(X_B B)).choose ℓ :=
    card_prod_filter_left X (Y.powersetCard ℓ) ℓ X_B fun B _ ↦ filter_subset _ X
  have hch_prod_pos : (0 : ℝ) < ((#X).choose ℓ : ℝ) * ((#Y).choose ℓ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hℓX)) (Nat.cast_pos.mpr (Nat.choose_pos hℓY))
  have hsum_P_real : 1 < ((#P₁ : ℝ) + (#P₂ : ℝ)) /
      (((#X).choose ℓ : ℝ) * ((#Y).choose ℓ : ℝ)) := by
    have h1 : (max L_Y 0) ^ ℓ - η' ≤
        (#P₁ : ℝ) / (((#X).choose ℓ : ℝ) * ((#Y).choose ℓ : ℝ)) := by
      simpa [hP₁_card] using hP₁_avg
    have h2 : (max L_X 0) ^ ℓ - η' ≤
        (#P₂ : ℝ) / (((#X).choose ℓ : ℝ) * ((#Y).choose ℓ : ℝ)) := by
      rw [mul_comm ((#X).choose ℓ : ℝ)]; simpa [hP₂_card] using hP₂_avg
    rw [add_div]; linarith
  have hP_gt : (#X).choose ℓ * (#Y).choose ℓ < #P₁ + #P₂ := by
    exact_mod_cast (by simpa using (lt_div_iff₀ hch_prod_pos).mp hsum_P_real :
      ((#X).choose ℓ : ℝ) * ((#Y).choose ℓ : ℝ) < (#P₁ : ℝ) + (#P₂ : ℝ))
  have hunion_le : #(P₁ ∪ P₂) ≤ (#X).choose ℓ * (#Y).choose ℓ :=
    (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
      (by rw [card_product, card_powersetCard, card_powersetCard])
  have hinter_pos : 0 < #(P₁ ∩ P₂) := by
    have hcard_ui := card_union_add_card_inter P₁ P₂; omega
  rcases Finset.card_pos.mp hinter_pos with ⟨⟨A, B⟩, hAB⟩
  rcases mem_inter.mp hAB with ⟨hAB₁, hAB₂⟩
  rcases mem_filter.mp hAB₁ with ⟨hAB_prod, hB_sub⟩
  rcases mem_product.mp hAB_prod with ⟨hA_mem, hB_mem⟩
  rcases mem_powersetCard.mp hA_mem with ⟨hAX, hAcard⟩
  rcases mem_powersetCard.mp hB_mem with ⟨hBY, hBcard⟩
  exact embeds_completeSplit_of_common_nbd hdisj hAX hAcard hBY hBcard
    (fun y hy S hS ↦ (mem_filter.mp (hB_sub hy)).2 S hS)
    (fun x hx S hS ↦ (mem_filter.mp ((mem_filter.mp hAB₂).2 hx)).2 S hS)

end PropMZ2

end Papers.arxiv_2601_00758
