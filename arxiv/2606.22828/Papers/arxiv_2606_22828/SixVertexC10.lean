module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.AppendixGraphLemmas
public import Papers.arxiv_2606_22828.BlowupAndRemoval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Six-Vertex SOS Certificate and Slack Dichotomy for $C_{10}^4$

This module formalizes the exact rational six-vertex sum-of-squares certificate and local slack
dichotomy for $C_{10}^4$ from Section 3.2 of Chen–Hou–Liu–Zhang–Zhao (`arXiv:2606.22828`), proved
in Lean with standard axioms:

1. **Six-vertex SOS slack `slack1440`**: link-replacement subsets `c10LinkSub`, local quadratic
   terms `c10LocalTerm`, the complement-pair quadratic form `c10ExtraQuad6`, the integer-scaled
   local slack functional `slack1440`, isomorphism invariance (`slack1440_congr`), and the
   universal lower bound `-40000 ≤ slack1440 H` on `6`-vertex $4$-graphs (`neg_40000_le_slack1440`).
2. **Exact `Fin 6` verification**: vanishing of `slack1440` on the six admissible templates
   `sixGraphQ 0 .. sixGraphQ 5` (`slack1440_sixGraphQ`), and the full six-vertex dichotomy
   (`six_vertex_slack1440_dichotomy`, `slack1440_nonneg_of_configJ_free`,
   `sixteen_le_slack1440_of_not_isIso_sixGraphQ`) showing every $\mathcal{J}$-admissible
   $6$-vertex $4$-graph outside `{sixGraphQ 0, ..., sixGraphQ 5}` has `16 ≤ slack1440 H`.

## Main declarations

- `Papers.arxiv_2606_22828.c10LinkSub`, `c10LocalTerm`, `c10ExtraQuad6`, `slack1440`
- `Papers.arxiv_2606_22828.c10LocalTerm_le_300`, `neg_40000_le_slack1440`, `slack1440_congr`
- `Papers.arxiv_2606_22828.slack1440_sixGraphQ`, `six_vertex_slack1440_dichotomy`,
  `slack1440_nonneg_of_configJ_free`, `sixteen_le_slack1440_of_not_isIso_sixGraphQ`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{SEC:C10}` (L840–873): `c10LinkSub`, `c10LocalTerm`, `c10ExtraQuad6`, `slack1440`,
  `slack1440_sixGraphQ`, `six_vertex_slack1440_dichotomy`, `slack1440_nonneg_of_configJ_free`,
  `sixteen_le_slack1440_of_not_isIso_sixGraphQ`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Local $6$-vertex SOS slack functional and isomorphism invariance -/

/-- Link-replacement subset inside a $4$-subset `R ⊆ W` for a vertex `v`, consisting of those
`x ∈ R` such that `insert v (R.erase x) ∈ H.edges`. -/
def c10LinkSub {W : Type*} [DecidableEq W] (H : UniformHypergraph 4 W)
    (R : Finset W) (v : W) : Finset W :=
  R.filter fun x ↦ insert v (R.erase x) ∈ H.edges

/-- Definitional unfolding of `c10LinkSub H R v`. -/
lemma c10LinkSub_def {W : Type*} [DecidableEq W] (H : UniformHypergraph 4 W)
    (R : Finset W) (v : W) :
    c10LinkSub H R v = R.filter fun x ↦ insert v (R.erase x) ∈ H.edges := by rfl

/-- Membership characterization for `c10LinkSub H R v`. -/
@[simp, grind =]
lemma mem_c10LinkSub_iff {W : Type*} [DecidableEq W] {H : UniformHypergraph 4 W}
    {R : Finset W} {v x : W} :
    x ∈ c10LinkSub H R v ↔ x ∈ R ∧ insert v (R.erase x) ∈ H.edges := by
  rw [c10LinkSub_def, mem_filter]

/-- Local quadratic SOS term associated to a $4$-subset `R` and ordered complement vertices
`u, w`. -/
def c10LocalTerm {W : Type*} [DecidableEq W] (H : UniformHypergraph 4 W)
    (R : Finset W) (u w : W) : ℤ :=
  let L (v : W) := c10LinkSub H R v
  let d (v : W) := #(L v)
  if R ∉ H.edges then
    (if d u = 1 ∧ d w = 1 then 16 else 0) +
      ∑ x ∈ R,
        let u1 (v : W) : ℤ := if d v = 1 then (if x ∈ L v then 3 else -1) else 0
        let u3 (v : W) : ℤ := if d v = 3 then (if x ∉ L v then 3 else -1) else 0
        let g (v : W) : ℤ := -u1 v + 2 * u3 v
        2 * g u * g w + u1 u * u1 w
  else
    ∑ P ∈ R.powersetCard 2,
      let k (v : W) : ℤ :=
        if d v = 2 then (if L v = P ∨ L v = R \ P then 2 else -1) else 0
      3 * k u * k w

/-- Definitional unfolding of `c10LocalTerm H R u w`. -/
lemma c10LocalTerm_def {W : Type*} [DecidableEq W] (H : UniformHypergraph 4 W)
    (R : Finset W) (u w : W) :
    c10LocalTerm H R u w =
      let L (v : W) := c10LinkSub H R v
      let d (v : W) := #(L v)
      if R ∉ H.edges then
        (if d u = 1 ∧ d w = 1 then 16 else 0) +
          ∑ x ∈ R,
            let u1 (v : W) : ℤ := if d v = 1 then (if x ∈ L v then 3 else -1) else 0
            let u3 (v : W) : ℤ := if d v = 3 then (if x ∉ L v then 3 else -1) else 0
            let g (v : W) : ℤ := -u1 v + 2 * u3 v
            2 * g u * g w + u1 u * u1 w
      else
        ∑ P ∈ R.powersetCard 2,
          let k (v : W) : ℤ :=
            if d v = 2 then (if L v = P ∨ L v = R \ P then 2 else -1) else 0
          3 * k u * k w := by rfl

/-- Symmetric local quadratic SOS contribution summed over $4$-subsets `R` and ordered
complement pairs `(u, w)` in `univ \ R`. -/
def c10ExtraQuad6 {W : Type*} [Fintype W] [DecidableEq W] (H : UniformHypergraph 4 W) : ℤ :=
  ∑ R ∈ (univ : Finset W).powersetCard 4, ∑ u ∈ univ \ R, ∑ w ∈ (univ \ R).erase u,
    c10LocalTerm H R u w

/-- Definitional unfolding of `c10ExtraQuad6 H` as a sum of `c10LocalTerm`. -/
lemma c10ExtraQuad6_def {W : Type*} [Fintype W] [DecidableEq W] (H : UniformHypergraph 4 W) :
    c10ExtraQuad6 H =
      ∑ R ∈ (univ : Finset W).powersetCard 4, ∑ u ∈ univ \ R, ∑ w ∈ (univ \ R).erase u,
        c10LocalTerm H R u w := by rfl

/-- Integer-scaled ($2880$-scaled, i.e., $1440$-scaled with ordered complement pairs) six-vertex
sum-of-squares slack functional on a finite $4$-uniform hypergraph `H`. -/
def slack1440 {W : Type*} [Fintype W] [DecidableEq W] (H : UniformHypergraph 4 W) : ℤ :=
  64 * (3 * (#(complementPairGraph H).edgeFinset : ℤ) -
      2 * (disjointEdgePairs (complementPairGraph H) : ℤ)) -
    c10ExtraQuad6 H

/-- Definitional unfolding of `slack1440 H`. -/
lemma slack1440_def {W : Type*} [Fintype W] [DecidableEq W] (H : UniformHypergraph 4 W) :
    slack1440 H =
      64 * (3 * (#(complementPairGraph H).edgeFinset : ℤ) -
          2 * (disjointEdgePairs (complementPairGraph H) : ℤ)) -
        c10ExtraQuad6 H := by rfl

/-! ### 2. Closed count formula for `c10LocalTerm`, isomorphism invariance, and `Fin 6` check -/

private def localTermByCounts (inH : Bool) (du dw c : ℕ) : ℤ :=
  match inH with
  | false =>
      cond (du == 1 && dw == 1) (4 + 48 * (c : ℤ))
        (cond ((du == 1 && dw == 3) || (du == 3 && dw == 1)) (-48 + 64 * (c : ℤ))
          (cond (du == 3 && dw == 3) (cond (c == 3) 96 (-32)) 0))
  | true =>
      cond (du == 2 && dw == 2) (cond (c == 1) (-18) 36) 0

private lemma pack4_lt_16 (b0 b1 b2 b3 : Bool) :
    cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 < 16 := by
  cases b0 <;> revert b1 b2 b3 <;> decide

private lemma testBit_pack4 (b0 b1 b2 b3 : Bool) :
    (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0).testBit 0 = b0 ∧
    (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0).testBit 1 = b1 ∧
    (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0).testBit 2 = b2 ∧
    (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0).testBit 3 = b3 := by
  cases b0 <;> revert b1 b2 b3 <;> decide

private def maskToSet4 (m : Fin 16) : Finset (Fin 4) :=
  univ.filter fun i ↦ m.1.testBit i.1

private def set4ToMask (S : Finset (Fin 4)) : Fin 16 :=
  ⟨cond (decide ((0 : Fin 4) ∈ S)) 1 0 + cond (decide ((1 : Fin 4) ∈ S)) 2 0 +
      cond (decide ((2 : Fin 4) ∈ S)) 4 0 + cond (decide ((3 : Fin 4) ∈ S)) 8 0,
    pack4_lt_16 _ _ _ _⟩

private lemma maskToSet4_set4ToMask (S : Finset (Fin 4)) : maskToSet4 (set4ToMask S) = S := by
  have hb := testBit_pack4 (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
    (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S))
  ext ⟨k, hk⟩
  rw [maskToSet4, set4ToMask, mem_filter, and_iff_right (mem_univ _)]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · change _ = true ↔ (0 : Fin 4) ∈ S; rw [hb.1, decide_eq_true_eq]
  · change _ = true ↔ (1 : Fin 4) ∈ S; rw [hb.2.1, decide_eq_true_eq]
  · change _ = true ↔ (2 : Fin 4) ∈ S; rw [hb.2.2.1, decide_eq_true_eq]
  · change _ = true ↔ (3 : Fin 4) ∈ S; rw [hb.2.2.2, decide_eq_true_eq]

private def fin4LocalS0 (Lu Lw : Finset (Fin 4)) : ℤ :=
  (if #Lu = 1 ∧ #Lw = 1 then 16 else 0) +
    ∑ x : Fin 4,
      let u1u : ℤ := if #Lu = 1 then (if x ∈ Lu then 3 else -1) else 0
      let u1w : ℤ := if #Lw = 1 then (if x ∈ Lw then 3 else -1) else 0
      let u3u : ℤ := if #Lu = 3 then (if x ∉ Lu then 3 else -1) else 0
      let u3w : ℤ := if #Lw = 3 then (if x ∉ Lw then 3 else -1) else 0
      2 * (-u1u + 2 * u3u) * (-u1w + 2 * u3w) + u1u * u1w

private def fin4LocalS1 (Lu Lw : Finset (Fin 4)) : ℤ :=
  ∑ P ∈ (univ : Finset (Fin 4)).powersetCard 2,
    let ku : ℤ := if #Lu = 2 then (if Lu = P ∨ Lu = univ \ P then 2 else -1) else 0
    let kw : ℤ := if #Lw = 2 then (if Lw = P ∨ Lw = univ \ P then 2 else -1) else 0
    3 * ku * kw

private lemma fin4LocalS0_eq (mu mw : Fin 16) :
    fin4LocalS0 (maskToSet4 mu) (maskToSet4 mw) =
      localTermByCounts false #(maskToSet4 mu) #(maskToSet4 mw)
        #(maskToSet4 mu ∩ maskToSet4 mw) := by
  fin_cases mu <;> revert mw <;> decide

private lemma fin4LocalS1_eq (mu mw : Fin 16) :
    fin4LocalS1 (maskToSet4 mu) (maskToSet4 mw) =
      localTermByCounts true #(maskToSet4 mu) #(maskToSet4 mw)
        #(maskToSet4 mu ∩ maskToSet4 mw) := by
  fin_cases mu <;> revert mw <;> decide

private lemma c10LocalTerm_eq_by_counts {W : Type*} [DecidableEq W] (H : UniformHypergraph 4 W)
    {R : Finset W} (hR4 : #R = 4) (u w : W) :
    c10LocalTerm H R u w =
      localTermByCounts (decide (R ∈ H.edges)) #(c10LinkSub H R u) #(c10LinkSub H R w)
        #(c10LinkSub H R u ∩ c10LinkSub H R w) := by
  let eR : Fin 4 ≃ R := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hR4)).symm
  let emb : Fin 4 ↪ W := eR.toEmbedding.trans (Function.Embedding.subtype _)
  have hR_map : (univ : Finset (Fin 4)).map emb = R := by
    ext z
    simp only [emb, mem_map, mem_univ, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.coe_subtype, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eR i).2, fun hz ↦ ⟨eR.symm ⟨z, hz⟩, by simp⟩⟩
  let pull (S : Finset W) : Finset (Fin 4) := univ.filter fun i ↦ emb i ∈ S
  have hmap_pull : ∀ S : Finset W, S ⊆ R → (pull S).map emb = S := fun S hSR ↦ by
    ext z
    simp only [pull, mem_map, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hz ↦ ?_⟩
    rcases mem_map.mp (hR_map.symm ▸ hSR hz) with ⟨i, _, rfl⟩
    exact ⟨i, hz, rfl⟩
  have hLu_sub : c10LinkSub H R u ⊆ R := by rw [c10LinkSub_def]; exact filter_subset _ R
  have hLw_sub : c10LinkSub H R w ⊆ R := by rw [c10LinkSub_def]; exact filter_subset _ R
  let Lu4 := pull (c10LinkSub H R u)
  let Lw4 := pull (c10LinkSub H R w)
  have hLu_eq : c10LinkSub H R u = Lu4.map emb := (hmap_pull _ hLu_sub).symm
  have hLw_eq : c10LinkSub H R w = Lw4.map emb := (hmap_pull _ hLw_sub).symm
  have hLu_card : #Lu4 = #(c10LinkSub H R u) := by rw [hLu_eq, card_map]
  have hLw_card : #Lw4 = #(c10LinkSub H R w) := by rw [hLw_eq, card_map]
  have hinter_pull : Lu4 ∩ Lw4 = pull (c10LinkSub H R u ∩ c10LinkSub H R w) := by
    ext i; simp [Lu4, Lw4, pull]
  have hc_card : #(Lu4 ∩ Lw4) = #(c10LinkSub H R u ∩ c10LinkSub H R w) := by
    rw [hinter_pull]
    conv_rhs => rw [← hmap_pull _ (inter_subset_left.trans hLu_sub), card_map]
  unfold c10LocalTerm
  by_cases hRe : R ∈ H.edges
  · simp only [hRe, not_true_eq_false, ↓reduceIte, decide_true]
    have hEq : (∑ P ∈ R.powersetCard 2,
        let k (v : W) : ℤ :=
          if #(c10LinkSub H R v) = 2 then
            (if c10LinkSub H R v = P ∨ c10LinkSub H R v = R \ P then 2 else -1)
          else 0
        3 * k u * k w) = fin4LocalS1 Lu4 Lw4 := by
      conv_lhs => arg 1; rw [← hR_map, powersetCard_map]
      rw [sum_map]
      unfold fin4LocalS1
      refine sum_congr rfl fun P _ ↦ ?_
      have hme : (mapEmbedding emb).toEmbedding P = P.map emb := rfl
      have hsdiff : (univ : Finset (Fin 4)).map emb \ P.map emb = (univ \ P).map emb := by
        ext z
        rw [mem_sdiff, mem_map, mem_map, mem_map]
        refine ⟨fun ⟨⟨a, _, ha⟩, hP⟩ ↦ ⟨a, mem_sdiff.mpr ⟨mem_univ a, fun hp ↦ hP ⟨a, hp, ha⟩⟩,
          ha⟩, fun ⟨a, ha, haEq⟩ ↦ ⟨⟨a, mem_univ a, haEq⟩, fun ⟨b, hb, hbEq⟩ ↦
            (mem_sdiff.mp ha).2 (emb.injective (hbEq.trans haEq.symm) ▸ hb)⟩⟩
      have hRsdiff : R \ P.map emb = (univ \ P).map emb := by rw [← hR_map, hsdiff]
      have hmap_eq : ∀ A B : Finset (Fin 4), A.map emb = B.map emb ↔ A = B := fun A B ↦
        (Finset.map_injective emb).eq_iff
      have hPu : (c10LinkSub H R u = P.map emb ∨ c10LinkSub H R u = R \ P.map emb) ↔
          (Lu4 = P ∨ Lu4 = univ \ P) := by
        rw [hLu_eq, hRsdiff, hmap_eq, hmap_eq]
      have hPw : (c10LinkSub H R w = P.map emb ∨ c10LinkSub H R w = R \ P.map emb) ↔
          (Lw4 = P ∨ Lw4 = univ \ P) := by
        rw [hLw_eq, hRsdiff, hmap_eq, hmap_eq]
      dsimp only
      rw [hme]
      simp only [hPu, hPw, hLu_card, hLw_card]
    rw [hEq, ← maskToSet4_set4ToMask Lu4, ← maskToSet4_set4ToMask Lw4, fin4LocalS1_eq]
    rw [maskToSet4_set4ToMask, maskToSet4_set4ToMask, hLu_card, hLw_card, hc_card]
  · simp only [hRe, not_false_eq_true, ↓reduceIte, decide_false]
    have hEq : ((if #(c10LinkSub H R u) = 1 ∧ #(c10LinkSub H R w) = 1 then (16 : ℤ) else 0) +
        ∑ x ∈ R,
          let u1 (v : W) : ℤ :=
            if #(c10LinkSub H R v) = 1 then (if x ∈ c10LinkSub H R v then 3 else -1) else 0
          let u3 (v : W) : ℤ :=
            if #(c10LinkSub H R v) = 3 then (if x ∉ c10LinkSub H R v then 3 else -1) else 0
          let g (v : W) : ℤ := -u1 v + 2 * u3 v
          2 * g u * g w + u1 u * u1 w) = fin4LocalS0 Lu4 Lw4 := by
      unfold fin4LocalS0
      congr 1
      · rw [hLu_card, hLw_card]
      · conv_lhs => arg 1; rw [← hR_map]
        rw [sum_map]
        refine sum_congr rfl fun i _ ↦ ?_
        have hiu : emb i ∈ c10LinkSub H R u ↔ i ∈ Lu4 := by simp [Lu4, pull]
        have hiw : emb i ∈ c10LinkSub H R w ↔ i ∈ Lw4 := by simp [Lw4, pull]
        dsimp only
        simp only [hLu_card, hLw_card, hiu, hiw]
    rw [hEq, ← maskToSet4_set4ToMask Lu4, ← maskToSet4_set4ToMask Lw4, fin4LocalS0_eq]
    rw [maskToSet4_set4ToMask, maskToSet4_set4ToMask, hLu_card, hLw_card, hc_card]

/-- Transport of `c10LinkSub` along an edge-preserving vertex embedding `f : W₁ ↪ W₂` for
vertices `v ∉ R`. -/
lemma c10LinkSub_map_emb {W₁ W₂ : Type*} [DecidableEq W₁] [DecidableEq W₂]
    {H₁ : UniformHypergraph 4 W₁} {H₂ : UniformHypergraph 4 W₂} {f : W₁ ↪ W₂}
    (hf : ∀ e : Finset W₁, #e = 4 → (e.map f ∈ H₂.edges ↔ e ∈ H₁.edges))
    {R : Finset W₁} (hR4 : #R = 4) {v : W₁} (hv : v ∉ R) :
    c10LinkSub H₂ (R.map f) (f v) = (c10LinkSub H₁ R v).map f := by
  ext y
  rw [mem_c10LinkSub_iff, mem_map, mem_map]
  have hcard : ∀ x ∈ R, #(insert v (R.erase x)) = 4 := fun x hxR ↦ by
    rw [card_insert_of_notMem (fun hm ↦ hv (mem_of_mem_erase hm)), card_erase_of_mem hxR, hR4]
  constructor
  · rintro ⟨⟨x, hxR, rfl⟩, hmem⟩
    have hmap : (insert v (R.erase x)).map f = insert (f v) ((R.map f).erase (f x)) := by
      ext z; simp
    exact ⟨x, mem_c10LinkSub_iff.mpr ⟨hxR, (hf _ (hcard x hxR)).mp (hmap.symm ▸ hmem)⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases mem_c10LinkSub_iff.mp hx with ⟨hxR, hmem⟩
    have hmap : (insert v (R.erase x)).map f = insert (f v) ((R.map f).erase (f x)) := by
      ext z; simp
    exact ⟨⟨x, hxR, rfl⟩, hmap ▸ (hf _ (hcard x hxR)).mpr hmem⟩

/-- Transport of `c10LocalTerm` along an edge-preserving vertex embedding `f : W₁ ↪ W₂` for
complement vertices `u, w ∉ R`. -/
lemma c10LocalTerm_map_emb {W₁ W₂ : Type*} [DecidableEq W₁] [DecidableEq W₂]
    {H₁ : UniformHypergraph 4 W₁} {H₂ : UniformHypergraph 4 W₂} {f : W₁ ↪ W₂}
    (hf : ∀ e : Finset W₁, #e = 4 → (e.map f ∈ H₂.edges ↔ e ∈ H₁.edges))
    {R : Finset W₁} (hR4 : #R = 4) {u w : W₁} (hu : u ∉ R) (hw : w ∉ R) :
    c10LocalTerm H₂ (R.map f) (f u) (f w) = c10LocalTerm H₁ R u w := by
  have hinter : (c10LinkSub H₁ R u).map f ∩ (c10LinkSub H₁ R w).map f =
      (c10LinkSub H₁ R u ∩ c10LinkSub H₁ R w).map f := by
    ext y
    simp only [mem_inter, mem_map]
    exact ⟨fun ⟨⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩ ↦ ⟨a, ⟨ha, f.injective (hay.trans hby.symm) ▸ hb⟩, hay⟩,
      fun ⟨a, ⟨ha, hb⟩, hay⟩ ↦ ⟨⟨a, ha, hay⟩, ⟨a, hb, hay⟩⟩⟩
  rw [c10LocalTerm_eq_by_counts H₂ (by rw [card_map, hR4]) (f u) (f w),
    c10LocalTerm_eq_by_counts H₁ hR4 u w, c10LinkSub_map_emb hf hR4 hu,
    c10LinkSub_map_emb hf hR4 hw, hinter, card_map, card_map, card_map,
    decide_eq_decide.mpr (hf R hR4)]

/-- Isomorphic finite $4$-uniform hypergraphs have equal `slack1440`. -/
theorem slack1440_congr {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {H₁ : UniformHypergraph 4 W₁} {H₂ : UniformHypergraph 4 W₂}
    (h : H₁.IsIso H₂) :
    slack1440 H₁ = slack1440 H₂ := by
  rcases isIso_iff.mp h with ⟨φ⟩
  let eφ := φ.toEquiv.toEmbedding
  have huniv : (univ : Finset W₁).map eφ = univ := by ext y; simp [eφ]
  have hadj : ∀ x y : W₁,
      (complementPairGraph H₂).Adj (φ x) (φ y) ↔ (complementPairGraph H₁).Adj x y := fun x y ↦ by
    rw [complementPairGraph_adj, complementPairGraph_adj, (EquivLike.injective φ).ne_iff]
    have hcomp : (univ : Finset W₂) \ {φ x, φ y} = (univ \ {x, y}).map eφ := by
      ext z
      simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, mem_map, true_and, eφ]
      refine ⟨fun hz ↦ ⟨φ.toEquiv.symm z, fun hm ↦ hz ?_, φ.toEquiv.apply_symm_apply z⟩,
        fun ⟨a, ha, hza⟩ ↦ ?_⟩
      · rcases hm with hzx | hzy
        · exact Or.inl (by simpa [hzx] using (φ.toEquiv.apply_symm_apply z).symm)
        · exact Or.inr (by simpa [hzy] using (φ.toEquiv.apply_symm_apply z).symm)
      · subst hza; simpa [(EquivLike.injective φ).eq_iff] using ha
    rw [hcomp, φ.map_mem_edges_iff]
  have hdeg : ∀ v : W₁,
      (complementPairGraph H₂).degree (φ v) = (complementPairGraph H₁).degree v := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hN : (complementPairGraph H₂).neighborFinset (φ v) =
        ((complementPairGraph H₁).neighborFinset v).map eφ := by
      ext y; rw [SimpleGraph.mem_neighborFinset, mem_map]
      refine ⟨fun hy ↦ ⟨φ.toEquiv.symm y, ?_, φ.toEquiv.apply_symm_apply y⟩,
        fun ⟨w, hw, hwy⟩ ↦ hwy ▸ (hadj v w).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)⟩
      rw [SimpleGraph.mem_neighborFinset, ← hadj]
      change (complementPairGraph H₂).Adj (φ v) (φ.toEquiv (φ.toEquiv.symm y))
      rwa [φ.toEquiv.apply_symm_apply]
    rw [hN, card_map]
  have hsum_deg : ∑ w : W₂, (complementPairGraph H₂).degree w =
      ∑ v : W₁, (complementPairGraph H₁).degree v := by
    rw [← Equiv.sum_comp φ.toEquiv]; exact sum_congr rfl fun v _ ↦ hdeg v
  have hm_eq : #(complementPairGraph H₁).edgeFinset = #(complementPairGraph H₂).edgeFinset := by
    have h1 := (complementPairGraph H₁).sum_degrees_eq_twice_card_edges
    have h2 := (complementPairGraph H₂).sum_degrees_eq_twice_card_edges
    omega
  have hM_eq : disjointEdgePairs (complementPairGraph H₁) =
      disjointEdgePairs (complementPairGraph H₂) := by
    have h1 := two_mul_disjointEdgePairs_eq (complementPairGraph H₁)
    have h2 := two_mul_disjointEdgePairs_eq (complementPairGraph H₂)
    have hsq : ∑ w : W₂, ((complementPairGraph H₂).degree w : ℤ) ^ 2 =
        ∑ v : W₁, ((complementPairGraph H₁).degree v : ℤ) ^ 2 := by
      rw [← Equiv.sum_comp φ.toEquiv]
      exact sum_congr rfl fun v _ ↦ by
        have hv : φ.toEquiv v = φ v := rfl; rw [hv, hdeg v]
    rw [hm_eq, ← hsq] at h1; omega
  have hextra : c10ExtraQuad6 H₁ = c10ExtraQuad6 H₂ := by
    rw [c10ExtraQuad6_def, c10ExtraQuad6_def, ← huniv, powersetCard_map, sum_map]
    refine sum_congr rfl fun R hR ↦ ?_
    have hR4 : #R = 4 := (mem_powersetCard.mp hR).2
    change _ = ∑ u ∈ (univ : Finset W₁).map eφ \ R.map eφ,
      ∑ w ∈ ((univ : Finset W₁).map eφ \ R.map eφ).erase u, c10LocalTerm H₂ (R.map eφ) u w
    have hsdiff : (univ : Finset W₁).map eφ \ R.map eφ = (univ \ R).map eφ := by ext z; simp [eφ]
    rw [hsdiff, sum_map]
    refine sum_congr rfl fun u hu ↦ ?_
    have herase : ((univ \ R).map eφ).erase (eφ u) = ((univ \ R).erase u).map eφ := by
      ext z; simp [eφ]
    rw [herase, sum_map]
    refine sum_congr rfl fun w hw ↦ ?_
    exact (c10LocalTerm_map_emb (fun _ _ ↦ φ.map_mem_edges_iff) hR4
      (mem_sdiff.mp hu).2 (mem_sdiff.mp (mem_of_mem_erase hw)).2).symm
  rw [slack1440_def, slack1440_def, hm_eq, hM_eq, hextra]

/-- Uniform pointwise upper bound `c10LocalTerm H R u w ≤ 300` for any `4`-subset `R`. -/
lemma c10LocalTerm_le_300 {W : Type*} [DecidableEq W] (H : UniformHypergraph 4 W)
    {R : Finset W} (hR4 : #R = 4) (u w : W) :
    c10LocalTerm H R u w ≤ 300 := by
  have hc_le : #(c10LinkSub H R u ∩ c10LinkSub H R w) ≤ 4 := by
    have hsub : c10LinkSub H R u ∩ c10LinkSub H R w ⊆ R :=
      inter_subset_left.trans (by rw [c10LinkSub_def]; exact filter_subset _ R)
    exact (card_le_card hsub).trans_eq hR4
  rw [c10LocalTerm_eq_by_counts H hR4 u w]
  generalize decide (R ∈ H.edges) = b
  generalize #(c10LinkSub H R u) = du
  generalize #(c10LinkSub H R w) = dw
  generalize #(c10LinkSub H R u ∩ c10LinkSub H R w) = c at hc_le ⊢
  cases b
  · dsimp only [localTermByCounts]
    cases du == 1 && dw == 1 <;> cases (du == 1 && dw == 3) || (du == 3 && dw == 1) <;>
      cases du == 3 && dw == 3 <;> cases c == 3 <;> dsimp only [cond] <;> omega
  · dsimp only [localTermByCounts]
    cases du == 2 && dw == 2 <;> cases c == 1 <;> dsimp only [cond] <;> omega

/-- Universal lower bound `-40000 ≤ slack1440 H` for every $4$-uniform hypergraph `H` on `6`
vertices. -/
theorem neg_40000_le_slack1440 {W : Type*} [Fintype W] [DecidableEq W]
    (H : UniformHypergraph 4 W) (hW : Fintype.card W = 6) :
    -40000 ≤ slack1440 H := by
  let G := complementPairGraph H
  have hm_le : #G.edgeFinset ≤ 15 := by
    rw [card_edgeFinset_complementPairGraph H hW]
    exact (card_le_card (edges_subset_powersetCard H)).trans_eq
      (by rw [card_powersetCard, card_univ, hW]; decide)
  have h2M_le : 2 * (disjointEdgePairs G : ℤ) ≤ 240 := by
    have hid := two_mul_disjointEdgePairs_eq G
    have hsq : (0 : ℤ) ≤ ∑ v : W, (G.degree v : ℤ) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hm15 : (#G.edgeFinset : ℤ) ≤ 15 := by exact_mod_cast hm_le
    have hm0 : (0 : ℤ) ≤ (#G.edgeFinset : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hextra_le : c10ExtraQuad6 H ≤ 9000 := by
    rw [c10ExtraQuad6_def]
    have hcard4 : #((univ : Finset W).powersetCard 4) = 15 := by
      rw [card_powersetCard, card_univ, hW]; decide
    have hR : ∀ R ∈ (univ : Finset W).powersetCard 4,
        (∑ u ∈ univ \ R, ∑ w ∈ (univ \ R).erase u, c10LocalTerm H R u w) ≤ 600 := by
      intro R hR
      have hR4 : #R = 4 := (mem_powersetCard.mp hR).2
      have hcomp : #(univ \ R) = 2 := by
        rw [card_sdiff_of_subset (subset_univ R), card_univ, hW, hR4]
      have hu : ∀ u ∈ univ \ R,
          (∑ w ∈ (univ \ R).erase u, c10LocalTerm H R u w) ≤ 300 := fun u hu ↦ by
        have herase : #((univ \ R).erase u) = 1 := by rw [card_erase_of_mem hu, hcomp]
        calc ∑ w ∈ (univ \ R).erase u, c10LocalTerm H R u w
            ≤ ∑ _w ∈ (univ \ R).erase u, (300 : ℤ) :=
              sum_le_sum fun w _ ↦ c10LocalTerm_le_300 H hR4 u w
          _ = 300 := by rw [sum_const, herase]; norm_num
      calc ∑ u ∈ univ \ R, ∑ w ∈ (univ \ R).erase u, c10LocalTerm H R u w
          ≤ ∑ _u ∈ univ \ R, (300 : ℤ) := sum_le_sum hu
        _ = 600 := by rw [sum_const, hcomp]; norm_num
    calc _ ≤ ∑ _R ∈ (univ : Finset W).powersetCard 4, (600 : ℤ) := sum_le_sum hR
      _ = 9000 := by rw [sum_const, hcard4]; norm_num
  have hm0 : (0 : ℤ) ≤ (#G.edgeFinset : ℤ) := Nat.cast_nonneg _
  rw [slack1440_def]
  change -40000 ≤ 64 * (3 * (#G.edgeFinset : ℤ) - 2 * (disjointEdgePairs G : ℤ)) - c10ExtraQuad6 H
  linarith

private def sum6Nat (f : Fin 6 → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

private def any6 (f : Fin 6 → Bool) : Bool := f 0 || f 1 || f 2 || f 3 || f 4 || f 5

private def all6 (f : Fin 6 → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

private lemma sum6Nat_eq (f : Fin 6 → ℕ) : sum6Nat f = ∑ i : Fin 6, f i :=
  (Fin.sum_univ_six f).symm

private def fastDeg (adj : Fin 6 → Fin 6 → Bool) (v : Fin 6) : ℕ :=
  sum6Nat fun w ↦ cond (adj v w) 1 0

private def fastPairTerm (adj : Fin 6 → Fin 6 → Bool) (u w r0 r1 r2 r3 : Fin 6) : ℤ :=
  let du := cond (adj w r0) 1 0 + cond (adj w r1) 1 0 + cond (adj w r2) 1 0 + cond (adj w r3) 1 0
  let dw := cond (adj u r0) 1 0 + cond (adj u r1) 1 0 + cond (adj u r2) 1 0 + cond (adj u r3) 1 0
  let c := cond (adj w r0 && adj u r0) 1 0 + cond (adj w r1 && adj u r1) 1 0 +
    cond (adj w r2 && adj u r2) 1 0 + cond (adj w r3 && adj u r3) 1 0
  localTermByCounts (adj u w) du dw c

private def fastSlack1440 (adj : Fin 6 → Fin 6 → Bool) : ℤ :=
  let d (v : Fin 6) : ℤ := (fastDeg adj v : ℤ)
  let m : ℤ := (((fastDeg adj 0 + fastDeg adj 1 + fastDeg adj 2 +
    fastDeg adj 3 + fastDeg adj 4 + fastDeg adj 5) / 2 : ℕ) : ℤ)
  let twoM : ℤ := m * (m + 1) - (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2)
  let pairSum : ℤ :=
    fastPairTerm adj 0 1 2 3 4 5 + fastPairTerm adj 0 2 1 3 4 5 +
      fastPairTerm adj 0 3 1 2 4 5 + fastPairTerm adj 0 4 1 2 3 5 +
      fastPairTerm adj 0 5 1 2 3 4 + fastPairTerm adj 1 2 0 3 4 5 +
      fastPairTerm adj 1 3 0 2 4 5 + fastPairTerm adj 1 4 0 2 3 5 +
      fastPairTerm adj 1 5 0 2 3 4 + fastPairTerm adj 2 3 0 1 4 5 +
      fastPairTerm adj 2 4 0 1 3 5 + fastPairTerm adj 2 5 0 1 3 4 +
      fastPairTerm adj 3 4 0 1 2 5 + fastPairTerm adj 3 5 0 1 2 4 +
      fastPairTerm adj 4 5 0 1 2 3
  64 * (3 * m - twoM) - 2 * pairSum

private lemma linkSub_univ_sdiff_pair (H : UniformHypergraph 4 (Fin 6)) {u w : Fin 6}
    (huw : u ≠ w) :
    c10LinkSub H (univ \ {u, w}) u =
      (univ : Finset (Fin 6)).filter
        fun x ↦ x ≠ u ∧ x ≠ w ∧ (complementPairGraph H).Adj w x := by
  ext x
  rw [mem_c10LinkSub_iff, mem_filter]
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or,
    complementPairGraph_adj]
  have heq_sub : ∀ hxu : x ≠ u, insert u ((univ \ {u, w}).erase x) = univ \ {w, x} := fun hxu ↦ by
    ext z
    simp only [mem_insert, mem_erase, mem_sdiff, mem_univ, mem_singleton, true_and, not_or]
    constructor
    · rintro (rfl | ⟨hzx, _, hzw⟩)
      · exact ⟨huw, Ne.symm hxu⟩
      · exact ⟨hzw, hzx⟩
    · rintro ⟨hzw, hzx⟩
      by_cases hzu : z = u
      · exact Or.inl hzu
      · exact Or.inr ⟨hzx, hzu, hzw⟩
  constructor
  · rintro ⟨⟨hxu, hxw⟩, hmem⟩
    exact ⟨hxu, hxw, Ne.symm hxw, (heq_sub hxu) ▸ hmem⟩
  · rintro ⟨hxu, hxw, _, hmem⟩
    exact ⟨⟨hxu, hxw⟩, (heq_sub hxu).symm ▸ hmem⟩

private lemma localTermByCounts_symm (b : Bool) (du dw c : ℕ) :
    localTermByCounts b du dw c = localTermByCounts b dw du c := by
  cases b <;> dsimp only [localTermByCounts]
  · have h1 : (du == 1 && dw == 1) = (dw == 1 && du == 1) := Bool.and_comm _ _
    have h2 : ((du == 1 && dw == 3) || (du == 3 && dw == 1)) =
        ((dw == 1 && du == 3) || (dw == 3 && du == 1)) := by
      rw [Bool.and_comm (du == 1), Bool.and_comm (du == 3), Bool.or_comm]
    have h3 : (du == 3 && dw == 3) = (dw == 3 && du == 3) := Bool.and_comm _ _
    rw [h1, h2, h3]
  · rw [Bool.and_comm (du == 2)]

private lemma c10LocalTerm_eq_fastPairTerm (H : UniformHypergraph 4 (Fin 6))
    {u w r0 r1 r2 r3 : Fin 6} (huw : u ≠ w)
    (hcomp : (univ : Finset (Fin 6)) \ {u, w} = {r0, r1, r2, r3})
    (hnodup : r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3) :
    c10LocalTerm H (univ \ {u, w}) u w =
      fastPairTerm (fun x y ↦ decide ((complementPairGraph H).Adj x y)) u w r0 r1 r2 r3 := by
  let G := complementPairGraph H
  let adj : Fin 6 → Fin 6 → Bool := fun x y ↦ decide (G.Adj x y)
  have hR4 : #(univ \ {u, w} : Finset (Fin 6)) = 4 := by
    rw [hcomp, card_insert_of_notMem (by simp [hnodup.1, hnodup.2.1, hnodup.2.2.1]),
      card_insert_of_notMem (by simp [hnodup.2.2.2.1, hnodup.2.2.2.2.1]),
      card_insert_of_notMem (by simp [hnodup.2.2.2.2.2]), card_singleton]
  rw [c10LocalTerm_eq_by_counts H hR4 u w]
  unfold fastPairTerm
  have hR_mem : decide ((univ \ {u, w} : Finset (Fin 6)) ∈ H.edges) = adj u w := by
    dsimp only [adj, G]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, decide_eq_true_iff, complementPairGraph_adj]
    exact ⟨fun h ↦ ⟨huw, h⟩, fun h ↦ h.2⟩
  have hcard_filt : ∀ p : Fin 6 → Bool,
      #(({r0, r1, r2, r3} : Finset (Fin 6)).filter fun x ↦ p x = true) =
        cond (p r0) 1 0 + cond (p r1) 1 0 + cond (p r2) 1 0 + cond (p r3) 1 0 := fun p ↦ by
    rw [card_eq_sum_ones, sum_filter,
      sum_insert (by simp [hnodup.1, hnodup.2.1, hnodup.2.2.1]),
      sum_insert (by simp [hnodup.2.2.2.1, hnodup.2.2.2.2.1]),
      sum_insert (by simp [hnodup.2.2.2.2.2]), sum_singleton]
    cases p r0 <;> cases p r1 <;> cases p r2 <;> cases p r3 <;> simp
  have hLu : c10LinkSub H (univ \ {u, w}) u =
      ({r0, r1, r2, r3} : Finset (Fin 6)).filter fun x ↦ adj w x = true := by
    rw [linkSub_univ_sdiff_pair H huw]
    ext x
    simp only [mem_filter, mem_univ, true_and, adj, G, decide_eq_true_iff, ← and_assoc]
    rw [show (x ≠ u ∧ x ≠ w) ↔ x ∈ ({r0, r1, r2, r3} : Finset (Fin 6)) by
      rw [← hcomp]; simp [not_or]]
  have hLw : c10LinkSub H (univ \ {u, w}) w =
      ({r0, r1, r2, r3} : Finset (Fin 6)).filter fun x ↦ adj u x = true := by
    rw [pair_comm u w, linkSub_univ_sdiff_pair H huw.symm]
    ext x
    simp only [mem_filter, mem_univ, true_and, adj, G, decide_eq_true_iff, ← and_assoc]
    rw [show (x ≠ w ∧ x ≠ u) ↔ x ∈ ({r0, r1, r2, r3} : Finset (Fin 6)) by
      rw [← hcomp]; simp [not_or, and_comm]]
  have hinter : c10LinkSub H (univ \ {u, w}) u ∩ c10LinkSub H (univ \ {u, w}) w =
      ({r0, r1, r2, r3} : Finset (Fin 6)).filter fun x ↦ (adj w x && adj u x) = true := by
    rw [hLu, hLw]
    ext x; simp; tauto
  rw [hR_mem, hinter, hLu, hLw, hcard_filt, hcard_filt, hcard_filt]

private lemma pow4_fin6_list :
    (univ : Finset (Fin 6)).powersetCard 4 =
      { {2, 3, 4, 5}, {1, 3, 4, 5}, {1, 2, 4, 5}, {1, 2, 3, 5}, {1, 2, 3, 4},
        {0, 3, 4, 5}, {0, 2, 4, 5}, {0, 2, 3, 5}, {0, 2, 3, 4}, {0, 1, 4, 5},
        {0, 1, 3, 5}, {0, 1, 3, 4}, {0, 1, 2, 5}, {0, 1, 2, 4}, {0, 1, 2, 3} } := by decide

private lemma sum_complement_two (H : UniformHypergraph 4 (Fin 6)) {R : Finset (Fin 6)}
    {u w : Fin 6} (huw : u ≠ w) (hcomp : univ \ R = {u, w}) (hR4 : #R = 4) :
    (∑ a ∈ univ \ R, ∑ b ∈ (univ \ R).erase a, c10LocalTerm H R a b) =
      2 * c10LocalTerm H (univ \ {u, w}) u w := by
  have hR_eq : R = univ \ {u, w} := by rw [← hcomp]; ext z; simp
  have he1 : ({u, w} : Finset (Fin 6)).erase u = {w} := erase_insert (notMem_singleton.mpr huw)
  have he2 : ({u, w} : Finset (Fin 6)).erase w = {u} := by
    rw [pair_comm u w]; exact erase_insert (notMem_singleton.mpr huw.symm)
  rw [hcomp, sum_pair huw, he1, he2, sum_singleton, sum_singleton, hR_eq]
  have hsymm : c10LocalTerm H (univ \ {u, w}) w u = c10LocalTerm H (univ \ {u, w}) u w := by
    rw [c10LocalTerm_eq_by_counts H (hR_eq ▸ hR4) w u,
      c10LocalTerm_eq_by_counts H (hR_eq ▸ hR4) u w, inter_comm, localTermByCounts_symm]
  rw [hsymm]; ring

private lemma slack1440_eq_fastSlack1440 (H : UniformHypergraph 4 (Fin 6)) :
    slack1440 H = fastSlack1440 (fun x y ↦ decide ((complementPairGraph H).Adj x y)) := by
  let G := complementPairGraph H
  let adj : Fin 6 → Fin 6 → Bool := fun x y ↦ decide (G.Adj x y)
  have hdeg : ∀ v : Fin 6, fastDeg adj v = G.degree v := fun v ↦ by
    dsimp only [fastDeg, adj]
    rw [sum6Nat_eq, ← G.card_neighborFinset_eq_degree, card_eq_sum_ones]
    have hN : G.neighborFinset v = univ.filter (fun w ↦ G.Adj v w) := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hN, sum_filter]
    exact sum_congr rfl fun w _ ↦ by by_cases h : G.Adj v w <;> simp [h]
  have hm_eq : (fastDeg adj 0 + fastDeg adj 1 + fastDeg adj 2 +
      fastDeg adj 3 + fastDeg adj 4 + fastDeg adj 5) / 2 = #G.edgeFinset := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [Fin.sum_univ_six] at hsum; simp only [hdeg]; omega
  have hextra : c10ExtraQuad6 H =
      2 * (fastPairTerm adj 0 1 2 3 4 5 + fastPairTerm adj 0 2 1 3 4 5 +
        fastPairTerm adj 0 3 1 2 4 5 + fastPairTerm adj 0 4 1 2 3 5 +
        fastPairTerm adj 0 5 1 2 3 4 + fastPairTerm adj 1 2 0 3 4 5 +
        fastPairTerm adj 1 3 0 2 4 5 + fastPairTerm adj 1 4 0 2 3 5 +
        fastPairTerm adj 1 5 0 2 3 4 + fastPairTerm adj 2 3 0 1 4 5 +
        fastPairTerm adj 2 4 0 1 3 5 + fastPairTerm adj 2 5 0 1 3 4 +
        fastPairTerm adj 3 4 0 1 2 5 + fastPairTerm adj 3 5 0 1 2 4 +
        fastPairTerm adj 4 5 0 1 2 3) := by
    rw [c10ExtraQuad6_def, pow4_fin6_list]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]
    have step : ∀ {u w r0 r1 r2 r3 : Fin 6},
        (u ≠ w ∧ (univ : Finset (Fin 6)) \ {r0, r1, r2, r3} = {u, w} ∧
          #{r0, r1, r2, r3} = 4 ∧ (univ : Finset (Fin 6)) \ {u, w} = {r0, r1, r2, r3} ∧
          r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3) →
        (∑ a ∈ univ \ {r0, r1, r2, r3}, ∑ b ∈ (univ \ {r0, r1, r2, r3}).erase a,
          c10LocalTerm H {r0, r1, r2, r3} a b) = 2 * fastPairTerm adj u w r0 r1 r2 r3 := by
      rintro u w r0 r1 r2 r3 ⟨huw, h1, h2, h3, h4⟩
      rw [sum_complement_two H huw h1 h2, c10LocalTerm_eq_fastPairTerm H huw h3 h4]
    rw [step (u := 0) (w := 1) (r0 := 2) (r1 := 3) (r2 := 4) (r3 := 5) (by decide),
      step (u := 0) (w := 2) (r0 := 1) (r1 := 3) (r2 := 4) (r3 := 5) (by decide),
      step (u := 0) (w := 3) (r0 := 1) (r1 := 2) (r2 := 4) (r3 := 5) (by decide),
      step (u := 0) (w := 4) (r0 := 1) (r1 := 2) (r2 := 3) (r3 := 5) (by decide),
      step (u := 0) (w := 5) (r0 := 1) (r1 := 2) (r2 := 3) (r3 := 4) (by decide),
      step (u := 1) (w := 2) (r0 := 0) (r1 := 3) (r2 := 4) (r3 := 5) (by decide),
      step (u := 1) (w := 3) (r0 := 0) (r1 := 2) (r2 := 4) (r3 := 5) (by decide),
      step (u := 1) (w := 4) (r0 := 0) (r1 := 2) (r2 := 3) (r3 := 5) (by decide),
      step (u := 1) (w := 5) (r0 := 0) (r1 := 2) (r2 := 3) (r3 := 4) (by decide),
      step (u := 2) (w := 3) (r0 := 0) (r1 := 1) (r2 := 4) (r3 := 5) (by decide),
      step (u := 2) (w := 4) (r0 := 0) (r1 := 1) (r2 := 3) (r3 := 5) (by decide),
      step (u := 2) (w := 5) (r0 := 0) (r1 := 1) (r2 := 3) (r3 := 4) (by decide),
      step (u := 3) (w := 4) (r0 := 0) (r1 := 1) (r2 := 2) (r3 := 5) (by decide),
      step (u := 3) (w := 5) (r0 := 0) (r1 := 1) (r2 := 2) (r3 := 4) (by decide),
      step (u := 4) (w := 5) (r0 := 0) (r1 := 1) (r2 := 2) (r3 := 3) (by decide)]
    ring
  rw [slack1440_def]
  change 64 * (3 * (#G.edgeFinset : ℤ) - 2 * (disjointEdgePairs G : ℤ)) - c10ExtraQuad6 H =
    fastSlack1440 adj
  dsimp only [fastSlack1440]
  rw [hm_eq, two_mul_disjointEdgePairs_eq G, Fin.sum_univ_six, hextra]
  simp only [hdeg]

/-- All six admissible templates $Q_0, \dots, Q_5$ have zero SOS slack (`slack1440 = 0`). -/
theorem slack1440_sixGraphQ (i : Fin 6) : slack1440 (sixGraphQ i) = 0 := by
  rw [slack1440_eq_fastSlack1440]
  revert i
  decide

private def canonParams (c : Fin 31) : ℕ × ℕ × ℕ :=
  match c.1 with
  | 0 => (0, 0, 0) | 1 => (0, 0, 1) | 2 => (0, 0, 2) | 3 => (0, 0, 3) | 4 => (0, 0, 4)
  | 5 => (1, 0, 0) | 6 => (1, 0, 1) | 7 => (1, 0, 2) | 8 => (1, 0, 3)
  | 9 => (2, 0, 0) | 10 => (2, 0, 1) | 11 => (2, 0, 2) | 12 => (2, 0, 3)
  | 13 => (2, 1, 0) | 14 => (2, 1, 1) | 15 => (2, 1, 2)
  | 16 => (3, 0, 0) | 17 => (3, 0, 1) | 18 => (3, 0, 2)
  | 19 => (3, 1, 0) | 20 => (3, 1, 1) | 21 => (3, 1, 2)
  | 22 => (3, 2, 0) | 23 => (3, 2, 1)
  | 24 => (4, 0, 0) | 25 => (4, 0, 1) | 26 => (4, 1, 0) | 27 => (4, 1, 1)
  | 28 => (4, 2, 0) | 29 => (4, 2, 1) | _ => (4, 3, 0)

private def pairBitIdx (p q : ℕ) : ℕ :=
  match p, q with
  | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 2 | 3, 4 => 3 | 3, 5 => 4 | _, _ => 5

private def canonAdj (c : Fin 31) (z : Fin 64) (x y : Fin 6) : Bool :=
  cond (x == y) false
    (let (d0, a, b) := canonParams c
     let lo := min x.1 y.1
     let hi := max x.1 y.1
     cond (lo == 0) (Nat.ble 1 hi && Nat.blt hi (1 + d0))
       (cond (lo == 1)
         ((Nat.ble 2 hi && Nat.blt hi (2 + a)) ||
           (Nat.ble (max 2 (1 + d0)) hi && Nat.blt hi (max 2 (1 + d0) + b)))
         (z.1.testBit (pairBitIdx lo hi))))

private def hasDeg5Bool (adj : Fin 6 → Fin 6 → Bool) : Bool :=
  any6 fun v ↦ fastDeg adj v == 5

private def pairHasDoubleStar (adj : Fin 6 → Fin 6 → Bool) (u v r0 r1 r2 r3 : Fin 6) : Bool :=
  adj u v &&
    ((adj u r0 && adj u r1 && adj v r2 && adj v r3) ||
     (adj u r0 && adj u r2 && adj v r1 && adj v r3) ||
     (adj u r0 && adj u r3 && adj v r1 && adj v r2) ||
     (adj u r1 && adj u r2 && adj v r0 && adj v r3) ||
     (adj u r1 && adj u r3 && adj v r0 && adj v r2) ||
     (adj u r2 && adj u r3 && adj v r0 && adj v r1))

private def hasDoubleStarBool (adj : Fin 6 → Fin 6 → Bool) : Bool :=
  pairHasDoubleStar adj 0 1 2 3 4 5 || pairHasDoubleStar adj 0 2 1 3 4 5 ||
    pairHasDoubleStar adj 0 3 1 2 4 5 || pairHasDoubleStar adj 0 4 1 2 3 5 ||
    pairHasDoubleStar adj 0 5 1 2 3 4 || pairHasDoubleStar adj 1 2 0 3 4 5 ||
    pairHasDoubleStar adj 1 3 0 2 4 5 || pairHasDoubleStar adj 1 4 0 2 3 5 ||
    pairHasDoubleStar adj 1 5 0 2 3 4 || pairHasDoubleStar adj 2 3 0 1 4 5 ||
    pairHasDoubleStar adj 2 4 0 1 3 5 || pairHasDoubleStar adj 2 5 0 1 3 4 ||
    pairHasDoubleStar adj 3 4 0 1 2 5 || pairHasDoubleStar adj 3 5 0 1 2 4 ||
    pairHasDoubleStar adj 4 5 0 1 2 3

private def isBijBool (p : Fin 6 → Fin 6) : Bool :=
  all6 fun y ↦ any6 fun x ↦ p x == y

private def perm6 (a b c d e f : Fin 6) (i : Fin 6) : Fin 6 :=
  match i.1 with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

private def witnessLookup (c z : ℕ) : Option (Bool × Fin 6 × (Fin 6 → Fin 6)) :=
  match c, z with
  | 0, 0 => some (true, 0, perm6 0 1 2 3 4 5)
  | 3, 63 => some (true, 5, perm6 0 1 2 3 5 4)
  | 4, 31 => some (true, 5, perm6 0 4 1 2 5 3)
  | 4, 47 => some (true, 5, perm6 0 3 1 2 5 4)
  | 4, 55 => some (true, 5, perm6 0 3 1 2 4 5)
  | 4, 59 => some (true, 5, perm6 0 2 1 3 5 4)
  | 4, 61 => some (true, 5, perm6 0 2 1 3 4 5)
  | 4, 62 => some (true, 5, perm6 0 2 1 4 3 5)
  | 4, 63 => some (true, 1, perm6 0 1 2 3 4 5)
  | 10, 30 => some (true, 4, perm6 0 4 2 1 5 3)
  | 10, 44 => some (false, 3, perm6 0 1 3 4 5 2)
  | 10, 46 => some (false, 3, perm6 0 1 3 4 5 2)
  | 10, 50 => some (false, 3, perm6 0 1 3 5 4 2)
  | 10, 54 => some (false, 3, perm6 0 1 3 5 4 2)
  | 10, 58 => some (false, 3, perm6 0 1 3 5 4 2)
  | 10, 60 => some (false, 3, perm6 0 1 3 4 5 2)
  | 10, 62 => some (false, 3, perm6 0 1 3 4 5 2)
  | 11, 22 => some (true, 4, perm6 3 0 1 5 4 2)
  | 11, 28 => some (false, 3, perm6 0 1 4 3 5 2)
  | 11, 37 => some (true, 4, perm6 4 0 1 5 3 2)
  | 11, 44 => some (false, 3, perm6 0 1 3 4 5 2)
  | 11, 52 => some (true, 4, perm6 0 3 1 2 4 5)
  | 11, 60 => some (false, 3, perm6 0 1 3 4 5 2)
  | 12, 7 => some (true, 2, perm6 1 2 0 3 4 5)
  | 13, 56 => some (true, 3, perm6 0 1 2 3 4 5)
  | 14, 44 => some (false, 3, perm6 0 1 3 4 5 2)
  | 14, 50 => some (false, 3, perm6 0 1 3 5 4 2)
  | 17, 37 => some (false, 3, perm6 0 1 4 5 2 3)
  | 17, 44 => some (true, 4, perm6 2 1 0 5 3 4)
  | 17, 49 => some (false, 3, perm6 0 1 4 5 3 2)
  | 17, 50 => some (true, 4, perm6 3 1 0 5 2 4)
  | 17, 52 => some (true, 4, perm6 1 2 0 4 3 5)
  | 17, 53 => some (false, 3, perm6 0 1 4 5 2 3)
  | 19, 44 => some (false, 3, perm6 0 1 2 5 4 3)
  | 19, 50 => some (false, 3, perm6 0 1 2 4 5 3)
  | 20, 48 => some (false, 3, perm6 0 2 1 4 5 3)
  | 20, 49 => some (false, 3, perm6 0 1 4 5 3 2)
  | 20, 50 => some (false, 3, perm6 0 1 2 4 5 3)
  | 22, 44 => some (false, 3, perm6 0 1 2 5 4 3)
  | 22, 50 => some (false, 3, perm6 0 1 2 4 5 3)
  | 23, 11 => some (true, 5, perm6 5 0 1 2 4 3)
  | 25, 52 => some (true, 2, perm6 0 5 1 2 3 4)
  | 28, 11 => some (true, 5, perm6 5 1 0 2 4 3)
  | 30, 3 => some (true, 5, perm6 5 3 0 1 4 2)
  | 30, 9 => some (true, 5, perm6 5 2 0 1 4 3)
  | 30, 10 => some (true, 5, perm6 5 2 0 1 3 4)
  | 30, 11 => some (true, 1, perm6 5 0 1 2 3 4)
  | _, _ => none

private def adjQFast (qi a b : Fin 6) : Bool :=
  cond (a == b) false
    (match qi.1 with
     | 0 => false
     | 1 => (a.1 != 0) && (b.1 != 0)
     | 2 => Nat.blt a.1 2 != Nat.blt b.1 2
     | 3 => Nat.blt a.1 3 == Nat.blt b.1 3
     | 4 =>
         let lo := min a.1 b.1
         let hi := max a.1 b.1
         ((lo == 0) && ((hi == 2) || (hi == 3))) ||
           ((lo == 1) && ((hi == 2) || (hi == 5))) ||
           ((lo == 2) && (hi == 4)) ||
           ((lo == 3) && (hi == 5)) ||
           ((lo == 4) && (hi == 5))
     | _ =>
         (a.1 != 0) && (b.1 != 0) && !((min a.1 b.1 == 1) && (max a.1 b.1 == 4)))

private lemma adjQFast_eq (qi a b : Fin 6) :
    adjQFast qi a b = decide ((complementPairGraph (sixGraphQ qi)).Adj a b) := by
  fin_cases qi <;> revert a b <;> decide

private def verifyCase (c : Fin 31) (z : Fin 64) : Bool :=
  let adj := canonAdj c z
  match hasDeg5Bool adj with
  | true => true
  | false =>
      match hasDoubleStarBool adj with
      | true => true
      | false =>
          match witnessLookup c.1 z.1 with
          | some (false, _, p) =>
              isBijBool p && adj (p 0) (p 1) && adj (p 1) (p 2) && adj (p 2) (p 3) &&
                adj (p 3) (p 4) && adj (p 4) (p 5) && adj (p 5) (p 0)
          | some (true, qi, p) =>
              isBijBool p && all6 fun a ↦ all6 fun b ↦ adjQFast qi a b == adj (p a) (p b)
          | none => decide (16 ≤ fastSlack1440 adj)

private lemma verifyCase_chunk0 (i : Fin 4) (z : Fin 64) :
    verifyCase ⟨i.1, by omega⟩ z = true := by fin_cases i <;> revert z <;> decide
private lemma verifyCase_chunk1 (i : Fin 4) (z : Fin 64) :
    verifyCase ⟨i.1 + 4, by omega⟩ z = true := by fin_cases i <;> revert z <;> decide
private lemma verifyCase_chunk2 (i : Fin 4) (z : Fin 64) :
    verifyCase ⟨i.1 + 8, by omega⟩ z = true := by fin_cases i <;> revert z <;> decide
private lemma verifyCase_chunk3 (i : Fin 4) (z : Fin 64) :
    verifyCase ⟨i.1 + 12, by omega⟩ z = true := by fin_cases i <;> revert z <;> decide
private lemma verifyCase_chunk4 (i : Fin 4) (z : Fin 64) :
    verifyCase ⟨i.1 + 16, by omega⟩ z = true := by fin_cases i <;> revert z <;> decide
private lemma verifyCase_chunk5 (i : Fin 4) (z : Fin 64) :
    verifyCase ⟨i.1 + 20, by omega⟩ z = true := by fin_cases i <;> revert z <;> decide
private lemma verifyCase_chunk6 (i : Fin 4) (z : Fin 64) :
    verifyCase ⟨i.1 + 24, by omega⟩ z = true := by fin_cases i <;> revert z <;> decide
private lemma verifyCase_chunk7 (i : Fin 3) (z : Fin 64) :
    verifyCase ⟨i.1 + 28, by omega⟩ z = true := by fin_cases i <;> revert z <;> decide

private theorem verifyCase_eq_true (c : Fin 31) (z : Fin 64) : verifyCase c z = true := by
  rcases c with ⟨c, hc⟩
  have eq_of : ∀ {m : ℕ} (hm : m < 31), verifyCase ⟨m, hm⟩ z = true → c = m →
      verifyCase ⟨c, hc⟩ z = true := by rintro m hm hv rfl; exact hv
  by_cases h4 : c < 4
  · exact eq_of _ (verifyCase_chunk0 ⟨c, h4⟩ z) rfl
  by_cases h8 : c < 8
  · exact eq_of _ (verifyCase_chunk1 ⟨c - 4, by omega⟩ z) (by dsimp; omega)
  by_cases h12 : c < 12
  · exact eq_of _ (verifyCase_chunk2 ⟨c - 8, by omega⟩ z) (by dsimp; omega)
  by_cases h16 : c < 16
  · exact eq_of _ (verifyCase_chunk3 ⟨c - 12, by omega⟩ z) (by dsimp; omega)
  by_cases h20 : c < 20
  · exact eq_of _ (verifyCase_chunk4 ⟨c - 16, by omega⟩ z) (by dsimp; omega)
  by_cases h24 : c < 24
  · exact eq_of _ (verifyCase_chunk5 ⟨c - 20, by omega⟩ z) (by dsimp; omega)
  by_cases h28 : c < 28
  · exact eq_of _ (verifyCase_chunk6 ⟨c - 24, by omega⟩ z) (by dsimp; omega)
  exact eq_of _ (verifyCase_chunk7 ⟨c - 28, by omega⟩ z) (by dsimp; omega)

private lemma any6_eq_true {f : Fin 6 → Bool} : any6 f = true ↔ ∃ i : Fin 6, f i = true := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨k, hk⟩, hi⟩ ↦ ?_⟩
  · unfold any6 at h; simp only [Bool.or_eq_true] at h
    rcases h with ((((h | h) | h) | h) | h) | h <;> exact ⟨_, h⟩
  · unfold any6; simp only [Bool.or_eq_true]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

private lemma all6_eq_true {f : Fin 6 → Bool} : all6 f = true ↔ ∀ i : Fin 6, f i = true := by
  refine ⟨fun h i ↦ ?_, fun h ↦ by unfold all6; simp [h]⟩
  unfold all6 at h; simp only [Bool.and_eq_true] at h
  fin_cases i <;> tauto

private noncomputable def equivOfIsBijBool {p : Fin 6 → Fin 6} (h : isBijBool p = true) :
    {e : Fin 6 ≃ Fin 6 // ⇑e = p} := by
  have hsurj : Function.Surjective p := fun y ↦ by
    rcases any6_eq_true.mp (all6_eq_true.mp h y) with ⟨x, hx⟩
    exact ⟨x, beq_iff_eq.mp hx⟩
  exact ⟨Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, rfl⟩

private lemma sdiff_pair_image_equiv (e : Fin 6 ≃ Fin 6) (i j : Fin 6) :
    ((univ \ {i, j} : Finset (Fin 6))).image e = univ \ {e i, e j} := by
  ext y
  simp only [mem_image, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [e.injective.eq_iff] using hx, fun hy ↦
    ⟨e.symm y, fun h ↦ hy (by rcases h with rfl | rfl <;> simp), e.apply_symm_apply y⟩⟩

private lemma embeds_configJ50_of_degree_five {H : UniformHypergraph 4 (Fin 6)} {v : Fin 6}
    (hd : (complementPairGraph H).degree v = 5) :
    configJ50.Embeds H := by
  let G := complementPairGraph H
  have hN_eq : G.neighborFinset v = univ.erase v :=
    eq_of_subset_of_card_le
      (fun w hw ↦ mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, mem_univ w⟩)
      (by rw [G.card_neighborFinset_eq_degree, hd, card_erase_of_mem (mem_univ v), card_univ,
        Fintype.card_fin])
  have hadj : ∀ w : Fin 6, w ≠ v → G.Adj v w := fun w hw ↦
    (G.mem_neighborFinset v w).mp (hN_eq ▸ mem_erase.mpr ⟨hw, mem_univ w⟩)
  refine embeds_iff.mpr ⟨v.succAbove, isEmbed_iff.mpr ⟨Fin.succAbove_right_injective,
    isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have himg4 : #(e.image v.succAbove) = 4 := by
    rw [card_image_of_injective _ Fin.succAbove_right_injective, configJ50.edge_card e he]
  have hc2 : #(univ \ e.image v.succAbove) = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, himg4]
  have hv_mem : v ∈ univ \ e.image v.succAbove := mem_sdiff.mpr ⟨mem_univ v, fun hm ↦ by
    rcases mem_image.mp hm with ⟨i, _, hi⟩; exact v.succAbove_ne i hi⟩
  rcases card_eq_one.mp (by rw [card_erase_of_mem hv_mem, hc2]) with ⟨w, hw⟩
  have hvw : w ≠ v := fun hEq ↦ by
    have hv_in : v ∈ (univ \ e.image v.succAbove).erase v := by
      rw [hw, hEq]; exact mem_singleton_self v
    exact notMem_erase v _ hv_in
  have hpair : univ \ e.image v.succAbove = {v, w} := by rw [← insert_erase hv_mem, hw]
  have heq : e.image v.succAbove = univ \ {v, w} := by rw [← hpair]; ext x; simp
  rw [heq]; exact (complementPairGraph_adj.mp (hadj w hvw)).2

private lemma embeds_configJ50_of_hasDeg5Bool {H : UniformHypergraph 4 (Fin 6)}
    (h : hasDeg5Bool (fun x y ↦ decide ((complementPairGraph H).Adj x y)) = true) :
    configJ50.Embeds H := by
  let G := complementPairGraph H
  rcases any6_eq_true.mp h with ⟨v, hv⟩
  have hdeg : fastDeg (fun x y ↦ decide (G.Adj x y)) v = G.degree v := by
    dsimp only [fastDeg]
    rw [sum6Nat_eq, ← G.card_neighborFinset_eq_degree, card_eq_sum_ones]
    have hN : G.neighborFinset v = univ.filter (fun w ↦ G.Adj v w) := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hN, sum_filter]
    refine sum_congr rfl fun w _ ↦ ?_
    by_cases hw : G.Adj v w <;> simp [hw]
  exact embeds_configJ50_of_degree_five (hdeg ▸ beq_iff_eq.mp hv)

private lemma configJ6_five_edges :
    (configJ6 5).edges =
      {univ \ {1, 2}, univ \ {4, 5}, univ \ {1, 5}, univ \ {3, 5}, univ \ {0, 1}} := by decide

private lemma configJ6_three_edges :
    (configJ6 3).edges =
      {univ \ {1, 2}, univ \ {4, 5}, univ \ {5, 0}, univ \ {3, 4},
        univ \ {0, 1}, univ \ {2, 3}} := by decide

private lemma image_univ_perm6 (a b c d e g : Fin 6) :
    (univ : Finset (Fin 6)).image (perm6 a b c d e g) = {a, b, c, d, e, g} := by
  have hu : (univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [hu]; ext x; simp [perm6]

private lemma embeds_configJ6_five_of_edges {H : UniformHypergraph 4 (Fin 6)}
    {a₁ u a₂ b₁ b₂ v : Fin 6}
    (huniv : ({a₁, u, a₂, b₁, b₂, v} : Finset (Fin 6)) = univ)
    (huv : (complementPairGraph H).Adj u v)
    (ha₁ : (complementPairGraph H).Adj u a₁) (ha₂ : (complementPairGraph H).Adj u a₂)
    (hb₁ : (complementPairGraph H).Adj v b₁) (hb₂ : (complementPairGraph H).Adj v b₂) :
    (configJ6 5).Embeds H := by
  let f := perm6 a₁ u a₂ b₁ b₂ v
  have hfinj : Function.Injective f := fun x y hxy ↦
    Finset.injOn_of_card_image_eq (by rw [image_univ_perm6, huniv]) (mem_univ x) (mem_univ y) hxy
  let eqv : Fin 6 ≃ Fin 6 := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
  have hcoe : ⇑eqv = f := rfl
  refine embeds_iff.mpr ⟨eqv, isEmbed_iff.mpr ⟨eqv.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [configJ6_five_edges] at he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    rw [sdiff_pair_image_equiv eqv, hcoe] <;> dsimp only [f, perm6]
  · exact (complementPairGraph_adj.mp ha₂).2
  · exact (complementPairGraph_adj.mp hb₂.symm).2
  · exact (complementPairGraph_adj.mp huv).2
  · exact (complementPairGraph_adj.mp hb₁.symm).2
  · exact (complementPairGraph_adj.mp ha₁.symm).2

private lemma embeds_configJ6_five_of_pairHasDoubleStar {H : UniformHypergraph 4 (Fin 6)}
    {u v r0 r1 r2 r3 : Fin 6}
    (huniv : ({u, v, r0, r1, r2, r3} : Finset (Fin 6)) = univ)
    (h : pairHasDoubleStar (fun x y ↦ decide ((complementPairGraph H).Adj x y))
      u v r0 r1 r2 r3 = true) :
    (configJ6 5).Embeds H := by
  unfold pairHasDoubleStar at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨huv, (((((⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h2⟩, h1⟩, h3⟩) |
    ⟨⟨⟨h0, h3⟩, h1⟩, h2⟩) | ⟨⟨⟨h1, h2⟩, h0⟩, h3⟩) |
      ⟨⟨⟨h1, h3⟩, h0⟩, h2⟩) | ⟨⟨⟨h2, h3⟩, h0⟩, h1⟩)⟩
  · exact embeds_configJ6_five_of_edges (by rw [← huniv]; ext x; simp; tauto) huv h0 h1 h2 h3
  · exact embeds_configJ6_five_of_edges (by rw [← huniv]; ext x; simp; tauto) huv h0 h2 h1 h3
  · exact embeds_configJ6_five_of_edges (by rw [← huniv]; ext x; simp; tauto) huv h0 h3 h1 h2
  · exact embeds_configJ6_five_of_edges (by rw [← huniv]; ext x; simp; tauto) huv h1 h2 h0 h3
  · exact embeds_configJ6_five_of_edges (by rw [← huniv]; ext x; simp; tauto) huv h1 h3 h0 h2
  · exact embeds_configJ6_five_of_edges (by rw [← huniv]; ext x; simp; tauto) huv h2 h3 h0 h1

private lemma embeds_configJ6_five_of_hasDoubleStarBool {H : UniformHypergraph 4 (Fin 6)}
    (h : hasDoubleStarBool (fun x y ↦ decide ((complementPairGraph H).Adj x y)) = true) :
    (configJ6 5).Embeds H := by
  unfold hasDoubleStarBool at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  all_goals exact embeds_configJ6_five_of_pairHasDoubleStar (by decide) h

private lemma embeds_configJ6_three_of_cycle {H : UniformHypergraph 4 (Fin 6)} {p : Fin 6 → Fin 6}
    (hbij : isBijBool p = true)
    (h01 : (complementPairGraph H).Adj (p 0) (p 1))
    (h12 : (complementPairGraph H).Adj (p 1) (p 2))
    (h23 : (complementPairGraph H).Adj (p 2) (p 3))
    (h34 : (complementPairGraph H).Adj (p 3) (p 4))
    (h45 : (complementPairGraph H).Adj (p 4) (p 5))
    (h50 : (complementPairGraph H).Adj (p 5) (p 0)) :
    (configJ6 3).Embeds H := by
  rcases equivOfIsBijBool hbij with ⟨eqv, heqv⟩
  refine embeds_iff.mpr ⟨eqv, isEmbed_iff.mpr ⟨eqv.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [configJ6_three_edges] at he; simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [sdiff_pair_image_equiv eqv, heqv]
  · exact (complementPairGraph_adj.mp h12).2
  · exact (complementPairGraph_adj.mp h45).2
  · exact (complementPairGraph_adj.mp h50).2
  · exact (complementPairGraph_adj.mp h34).2
  · exact (complementPairGraph_adj.mp h01).2
  · exact (complementPairGraph_adj.mp h23).2

private lemma isIso_sixGraphQ_of_adj_eq {H : UniformHypergraph 4 (Fin 6)} {qi : Fin 6}
    {p : Fin 6 → Fin 6} (hbij : isBijBool p = true)
    (hadj : (all6 fun a ↦ all6 fun b ↦
      adjQFast qi a b == decide ((complementPairGraph H).Adj (p a) (p b))) = true) :
    H.IsIso (sixGraphQ qi) := by
  rcases equivOfIsBijBool hbij with ⟨eqv, heqv⟩
  have hiff : ∀ a b : Fin 6,
      (complementPairGraph (sixGraphQ qi)).Adj a b ↔
        (complementPairGraph H).Adj (eqv a) (eqv b) := fun a b ↦ by
    have hab := beq_iff_eq.mp (all6_eq_true.mp (all6_eq_true.mp hadj a) b)
    rw [adjQFast_eq, ← heqv] at hab
    exact decide_eq_decide.mp hab
  refine (isIso_iff.mpr ⟨⟨eqv, fun e he4 ↦ ?_⟩⟩).symm
  have hc2 : #(univ \ e) = 2 := by
    rw [card_sdiff_of_subset (subset_univ e), card_univ, Fintype.card_fin, he4]
  rcases card_eq_two.mp hc2 with ⟨a, b, hab, hab_eq⟩
  have he_eq : e = univ \ {a, b} := by rw [← hab_eq]; ext x; simp
  have hmap : e.map eqv.toEmbedding = univ \ {eqv a, eqv b} := by
    rw [he_eq, Finset.map_eq_image, Equiv.coe_toEmbedding, sdiff_pair_image_equiv]
  have hne' : eqv a ≠ eqv b := eqv.injective.ne hab
  rw [hmap, he_eq]
  exact ⟨fun hm ↦ (complementPairGraph_adj.mp ((hiff a b).mp
      (complementPairGraph_adj.mpr ⟨hab, hm⟩))).2,
    fun hm ↦ (complementPairGraph_adj.mp ((hiff a b).mpr
      (complementPairGraph_adj.mpr ⟨hne', hm⟩))).2⟩

private lemma soundness_of_canonAdj {H : UniformHypergraph 4 (Fin 6)} {c : Fin 31} {z : Fin 64}
    (hadj : (fun x y ↦ decide ((complementPairGraph H).Adj x y)) = canonAdj c z) :
    configJ50.Embeds H ∨ (∃ k : Fin 7, (configJ6 k).Embeds H) ∨
      (∃ i : Fin 6, H.IsIso (sixGraphQ i)) ∨ 16 ≤ slack1440 H := by
  have hv := verifyCase_eq_true c z
  unfold verifyCase at hv; dsimp only at hv; rw [← hadj] at hv
  set adj : Fin 6 → Fin 6 → Bool := fun x y ↦ decide ((complementPairGraph H).Adj x y)
  rcases hd5 : hasDeg5Bool adj with _ | _
  · rw [hd5] at hv
    rcases hds : hasDoubleStarBool adj with _ | _
    · rw [hds] at hv
      rcases hw : witnessLookup c.1 z.1 with _ | ⟨⟨_ | _, qi, p⟩⟩
      · rw [hw] at hv
        exact Or.inr (Or.inr (Or.inr (by
          rw [slack1440_eq_fastSlack1440]; exact of_decide_eq_true hv)))
      · rw [hw] at hv
        simp only [Bool.and_eq_true] at hv
        exact Or.inr (Or.inl ⟨3, embeds_configJ6_three_of_cycle hv.1.1.1.1.1.1
          (of_decide_eq_true hv.1.1.1.1.1.2) (of_decide_eq_true hv.1.1.1.1.2)
          (of_decide_eq_true hv.1.1.1.2) (of_decide_eq_true hv.1.1.2)
          (of_decide_eq_true hv.1.2) (of_decide_eq_true hv.2)⟩)
      · rw [hw] at hv
        simp only [Bool.and_eq_true] at hv
        exact Or.inr (Or.inr (Or.inl ⟨qi, isIso_sixGraphQ_of_adj_eq hv.1 hv.2⟩))
    · exact Or.inr (Or.inl ⟨5, embeds_configJ6_five_of_hasDoubleStarBool hds⟩)
  · exact Or.inl (embeds_configJ50_of_hasDeg5Bool hd5)

private def findCanonIdx (d0 a b : ℕ) : Fin 31 :=
  match d0, a, b with
  | 0, 0, 0 => 0 | 0, 0, 1 => 1 | 0, 0, 2 => 2 | 0, 0, 3 => 3 | 0, 0, 4 => 4
  | 1, 0, 0 => 5 | 1, 0, 1 => 6 | 1, 0, 2 => 7 | 1, 0, 3 => 8
  | 2, 0, 0 => 9 | 2, 0, 1 => 10 | 2, 0, 2 => 11 | 2, 0, 3 => 12
  | 2, 1, 0 => 13 | 2, 1, 1 => 14 | 2, 1, 2 => 15
  | 3, 0, 0 => 16 | 3, 0, 1 => 17 | 3, 0, 2 => 18
  | 3, 1, 0 => 19 | 3, 1, 1 => 20 | 3, 1, 2 => 21
  | 3, 2, 0 => 22 | 3, 2, 1 => 23
  | 4, 0, 0 => 24 | 4, 0, 1 => 25 | 4, 1, 0 => 26 | 4, 1, 1 => 27
  | 4, 2, 0 => 28 | 4, 2, 1 => 29 | _, _, _ => 30

private lemma canonParams_findCanonIdx (d0 : Fin 5) (a : Fin 4) (b : Fin 5) :
    (a.1 ≤ (1 + d0.1) - 2 ∧ b.1 ≤ 6 - max 2 (1 + d0.1) ∧
      (if 1 ≤ d0.1 then 1 else 0) + a.1 + b.1 ≤ 4) →
    canonParams (findCanonIdx d0.1 a.1 b.1) = (d0.1, a.1, b.1) := by
  fin_cases d0 <;> revert a b <;> decide

private def pack6Bits (b0 b1 b2 b3 b4 b5 : Bool) : Fin 64 :=
  ⟨cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0 + cond b5 32 0,
   by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide⟩

private lemma testBit_pack6Bits (b0 b1 b2 b3 b4 b5 : Bool) :
    (pack6Bits b0 b1 b2 b3 b4 b5).1.testBit 0 = b0 ∧
    (pack6Bits b0 b1 b2 b3 b4 b5).1.testBit 1 = b1 ∧
    (pack6Bits b0 b1 b2 b3 b4 b5).1.testBit 2 = b2 ∧
    (pack6Bits b0 b1 b2 b3 b4 b5).1.testBit 3 = b3 ∧
    (pack6Bits b0 b1 b2 b3 b4 b5).1.testBit 4 = b4 ∧
    (pack6Bits b0 b1 b2 b3 b4 b5).1.testBit 5 = b5 := by
  cases b0 <;> revert b1 b2 b3 b4 b5 <;> decide

private lemma canonAdj_symm (c : Fin 31) (z : Fin 64) (x y : Fin 6) :
    canonAdj c z x y = canonAdj c z y x := by
  unfold canonAdj
  have hbeq : (x == y) = (y == x) := by by_cases h : x = y <;> simp [h, eq_comm]
  rw [hbeq, Nat.min_comm, Nat.max_comm]

private lemma card_filter_lt_eq_of_monotone (f : Fin 6 → ℕ) (hmono : Monotone f) (k : ℕ)
    (i : Fin 6) :
    f i < k ↔ i.1 < #(univ.filter fun j : Fin 6 ↦ f j < k) := by
  set c := #(univ.filter fun j : Fin 6 ↦ f j < k)
  have hS : univ.filter (fun j : Fin 6 ↦ f j < k) = univ.filter (fun j : Fin 6 ↦ j.1 < c) := by
    by_contra hne
    have hnot_sub : ¬ (univ.filter (fun j : Fin 6 ↦ f j < k) ⊆
        univ.filter (fun j : Fin 6 ↦ j.1 < c)) := fun hsub ↦ hne <|
      eq_of_subset_of_card_le hsub (by
        have hc6 : c ≤ 6 := (card_le_univ _).trans_eq (by simp)
        have hc_eq : #(univ.filter fun j : Fin 6 ↦ j.1 < c) = c := by
          have : ∀ m : Fin 7, #(univ.filter fun j : Fin 6 ↦ j.1 < m.1) = m.1 := by decide
          exact this ⟨c, by omega⟩
        omega)
    rw [subset_iff] at hnot_sub; push Not at hnot_sub
    rcases hnot_sub with ⟨j₀, hj₀, hnot⟩
    have hge : c ≤ j₀.1 := by simp only [mem_filter, mem_univ, true_and, not_lt] at hnot; exact hnot
    have hlt_j₀ : f j₀ < k := (mem_filter.mp hj₀).2
    have hsub_le : univ.filter (fun j : Fin 6 ↦ j.1 ≤ j₀.1) ⊆
        univ.filter (fun j : Fin 6 ↦ f j < k) := fun j hj ↦
      mem_filter.mpr ⟨mem_univ j, lt_of_le_of_lt (hmono (mem_filter.mp hj).2) hlt_j₀⟩
    have hcard_le : j₀.1 + 1 ≤ c := by
      have : ∀ m : Fin 6, #(univ.filter fun j : Fin 6 ↦ j.1 ≤ m.1) = m.1 + 1 := by decide
      exact (this j₀).symm.trans_le (card_le_card hsub_le)
    omega
  have := congrArg (i ∈ ·) hS
  exact Iff.of_eq (by simpa only [mem_filter, mem_univ, true_and] using this)

private lemma mapEquiv_complementPairGraph_adj (H : UniformHypergraph 4 (Fin 6))
    (τ : Equiv.Perm (Fin 6)) (x y : Fin 6) :
    (complementPairGraph (H.mapEquiv τ)).Adj x y ↔
      (complementPairGraph H).Adj (τ.symm x) (τ.symm y) := by
  rw [complementPairGraph_adj, complementPairGraph_adj, mem_mapEquiv_edges_iff,
    τ.symm.injective.ne_iff]
  have hsdiff : (univ \ {x, y} : Finset (Fin 6)).map τ.symm.toEmbedding =
      univ \ {τ.symm x, τ.symm y} := by
    rw [Finset.map_eq_image, Equiv.coe_toEmbedding, sdiff_pair_image_equiv]
  rw [hsdiff]

private lemma exists_canonAdj_of_deg_le_four (H₀ : UniformHypergraph 4 (Fin 6))
    (hdeg4 : ∀ v : Fin 6, (complementPairGraph H₀).degree v ≤ 4) :
    ∃ (H₂ : UniformHypergraph 4 (Fin 6)) (c : Fin 31) (z : Fin 64),
      H₀.IsIso H₂ ∧
      (fun x y ↦ decide ((complementPairGraph H₂).Adj x y)) = canonAdj c z := by
  let G₀ := complementPairGraph H₀
  let key₁ : Fin 6 → ℕ := fun v ↦ if v = 0 then 0 else if G₀.Adj 0 v then 1 else 2
  let σ₁ : Equiv.Perm (Fin 6) := Tuple.sort key₁
  let H₁ := H₀.mapEquiv σ₁.symm
  let G₁ := complementPairGraph H₁
  have hmono₁ : Monotone (key₁ ∘ σ₁) := Tuple.monotone_sort key₁
  have hadj₁ : ∀ x y : Fin 6, G₁.Adj x y ↔ G₀.Adj (σ₁ x) (σ₁ y) := fun x y ↦ by
    have h := mapEquiv_complementPairGraph_adj H₀ σ₁.symm x y
    rwa [Equiv.symm_symm] at h
  have hσ₁0 : σ₁ 0 = 0 := by
    have hlt := (card_filter_lt_eq_of_monotone _ hmono₁ 1 0).mpr (by
      have hne : (univ.filter fun j : Fin 6 ↦ (key₁ ∘ σ₁) j < 1).Nonempty :=
        ⟨σ₁.symm 0, mem_filter.mpr ⟨mem_univ _, by simp [key₁]⟩⟩
      exact card_pos.mpr hne)
    dsimp only [Function.comp_apply, key₁] at hlt
    split_ifs at hlt with h0 <;> [exact h0; omega; omega]
  have hd₀_cnt : #(univ.filter fun j : Fin 6 ↦ (key₁ ∘ σ₁) j < 2) = 1 + G₀.degree 0 := by
    rw [← G₀.card_neighborFinset_eq_degree]
    have hbij : #(univ.filter fun j : Fin 6 ↦ (key₁ ∘ σ₁) j < 2) =
        #(insert (0 : Fin 6) (G₀.neighborFinset 0)) :=
      card_bij (fun j _ ↦ σ₁ j)
        (fun j hj ↦ by
          have h := (mem_filter.mp hj).2
          dsimp only [Function.comp_apply, key₁] at h
          split_ifs at h with h0 hadj
          · exact mem_insert.mpr (Or.inl h0)
          · exact mem_insert.mpr (Or.inr ((G₀.mem_neighborFinset 0 _).mpr hadj))
          · omega)
        (fun _ _ _ _ h ↦ σ₁.injective h)
        (fun v hv ↦ ⟨σ₁.symm v, mem_filter.mpr ⟨mem_univ _, by
          dsimp only [Function.comp_apply, key₁]; rw [σ₁.apply_symm_apply]
          rcases mem_insert.mp hv with rfl | hvN
          · simp
          · have hadj := (G₀.mem_neighborFinset 0 v).mp hvN
            simp [hadj.ne.symm, hadj]⟩, σ₁.apply_symm_apply v⟩)
    rw [hbij, card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), Nat.add_comm]
  let d₀ := G₀.degree 0
  have hd₀_le : d₀ ≤ 4 := hdeg4 0
  have hG₁0 : ∀ y : Fin 6, G₁.Adj 0 y ↔ 1 ≤ y.1 ∧ y.1 < 1 + d₀ := fun y ↦ by
    have hlt := card_filter_lt_eq_of_monotone _ hmono₁ 2 y
    rw [hd₀_cnt] at hlt
    rw [hadj₁, hσ₁0]
    by_cases hy0 : y = 0
    · subst hy0; rw [hσ₁0]; simp
    · have hne : σ₁ y ≠ 0 := fun h ↦ hy0 (σ₁.injective (h.trans hσ₁0.symm))
      have hy1 : 1 ≤ y.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hy0)
      have hiff : G₀.Adj 0 (σ₁ y) ↔ (key₁ ∘ σ₁) y < 2 := by
        dsimp only [Function.comp_apply, key₁]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        by_cases ha : G₀.Adj 0 (σ₁ y) <;> simp [ha]
      rw [hiff, hlt]; exact ⟨fun h ↦ ⟨hy1, h⟩, fun h ↦ h.2⟩
  let key₂ : Fin 6 → ℕ := fun v ↦
    if v.1 = 0 then 0
    else if v.1 = 1 then 1
    else if v.1 < 1 + d₀ then (if G₁.Adj 1 v then 2 else 3)
    else (if G₁.Adj 1 v then 4 else 5)
  let σ₂ : Equiv.Perm (Fin 6) := Tuple.sort key₂
  let H₂ := H₁.mapEquiv σ₂.symm
  let G₂ := complementPairGraph H₂
  have hmono₂ : Monotone (key₂ ∘ σ₂) := Tuple.monotone_sort key₂
  have hadj₂ : ∀ x y : Fin 6, G₂.Adj x y ↔ G₁.Adj (σ₂ x) (σ₂ y) := fun x y ↦ by
    have h := mapEquiv_complementPairGraph_adj H₁ σ₂.symm x y
    rwa [Equiv.symm_symm] at h
  have hcard_k2 : ∀ t : ℕ, #(univ.filter fun j : Fin 6 ↦ (key₂ ∘ σ₂) j < t) =
      #(univ.filter fun v : Fin 6 ↦ key₂ v < t) := fun t ↦
    card_bij (fun j _ ↦ σ₂ j) (fun _ hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ σ₂.injective h)
      (fun v hv ↦ ⟨σ₂.symm v, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hv).2⟩,
        σ₂.apply_symm_apply v⟩)
  have hkey2_iff : ∀ t : ℕ, ∀ j : Fin 6,
      key₂ (σ₂ j) < t ↔ j.1 < #(univ.filter fun v : Fin 6 ↦ key₂ v < t) := fun t j ↦ by
    rw [← hcard_k2 t]; exact card_filter_lt_eq_of_monotone _ hmono₂ t j
  have hcnt1 : #(univ.filter fun v : Fin 6 ↦ key₂ v < 1) = 1 := by
    have : univ.filter (fun v : Fin 6 ↦ key₂ v < 1) = {0} := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton, key₂]
      split_ifs with h0 h1 hd ha ha
      · exact ⟨fun _ ↦ Fin.ext h0, fun _ ↦ by omega⟩
      all_goals exact ⟨fun h ↦ by omega, fun h ↦ by subst h; simp at h0⟩
    rw [this, card_singleton]
  have hcnt2 : #(univ.filter fun v : Fin 6 ↦ key₂ v < 2) = 2 := by
    have : univ.filter (fun v : Fin 6 ↦ key₂ v < 2) = {0, 1} := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, key₂]
      split_ifs with h0 h1 hd ha ha
      · exact ⟨fun _ ↦ Or.inl (Fin.ext h0), fun _ ↦ by omega⟩
      · exact ⟨fun _ ↦ Or.inr (Fin.ext h1), fun _ ↦ by omega⟩
      all_goals exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with rfl | rfl <;> simp at h0 h1⟩
    rw [this, card_pair (by decide)]
  let m₀ := max 2 (1 + d₀)
  have hcnt4 : #(univ.filter fun v : Fin 6 ↦ key₂ v < 4) = m₀ := by
    have heq :
        univ.filter (fun v : Fin 6 ↦ key₂ v < 4) = univ.filter (fun v : Fin 6 ↦ v.1 < m₀) := by
      ext v; simp only [mem_filter, mem_univ, true_and, key₂, m₀]
      split_ifs with h0 h1 hd ha ha <;> omega
    rw [heq]
    have : ∀ m : Fin 7, #(univ.filter fun j : Fin 6 ↦ j.1 < m.1) = m.1 := by decide
    exact this ⟨m₀, by dsimp only [m₀]; omega⟩
  have hσ₂0 : σ₂ 0 = 0 := by
    have h := (hkey2_iff 1 0).mpr (by rw [hcnt1]; omega)
    dsimp only [key₂] at h
    split_ifs at h with h0
    · exact Fin.ext h0
    all_goals omega
  have hσ₂1 : σ₂ 1 = 1 := by
    have hlt2 := (hkey2_iff 2 1).mpr (by rw [hcnt2]; omega)
    have hge1 : ¬ key₂ (σ₂ 1) < 1 := mt (hkey2_iff 1 1).mp (by rw [hcnt1]; omega)
    dsimp only [key₂] at hlt2 hge1
    split_ifs at hlt2 hge1 with h0 h1
    · omega
    · exact Fin.ext h1
    all_goals omega
  let A := univ.filter fun v : Fin 6 ↦ 2 ≤ v.1 ∧ v.1 < 1 + d₀ ∧ G₁.Adj 1 v
  let B := univ.filter fun v : Fin 6 ↦ m₀ ≤ v.1 ∧ G₁.Adj 1 v
  let a := #A
  let b := #B
  have hcnt3 : #(univ.filter fun v : Fin 6 ↦ key₂ v < 3) = 2 + a := by
    have hu : univ.filter (fun v : Fin 6 ↦ key₂ v < 3) = {0, 1} ∪ A := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton, A, key₂]
      split_ifs with h0 h1 hd ha ha
      · exact ⟨fun _ ↦ Or.inl (Or.inl (Fin.ext h0)), fun _ ↦ by omega⟩
      · exact ⟨fun _ ↦ Or.inl (Or.inr (Fin.ext h1)), fun _ ↦ by omega⟩
      · exact ⟨fun _ ↦ Or.inr ⟨by omega, hd, ha⟩, fun _ ↦ by omega⟩
      · exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with (rfl | rfl) | ⟨_, _, h⟩ <;> simp_all⟩
      · exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with (rfl | rfl) | ⟨_, h, _⟩ <;> omega⟩
      · exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with (rfl | rfl) | ⟨_, h, _⟩ <;> omega⟩
    have hdisj : Disjoint ({0, 1} : Finset (Fin 6)) A := disjoint_left.mpr fun v hv hA ↦ by
      have := (mem_filter.mp hA).2.1
      rcases mem_insert.mp hv with rfl | hv1
      · omega
      · rw [mem_singleton.mp hv1] at this; omega
    rw [hu, card_union_of_disjoint hdisj, card_pair (by decide)]
  have hcnt5 : #(univ.filter fun v : Fin 6 ↦ key₂ v < 5) = m₀ + b := by
    have hu : univ.filter (fun v : Fin 6 ↦ key₂ v < 5) =
        (univ.filter fun v : Fin 6 ↦ key₂ v < 4) ∪ B := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_union, B, key₂, m₀]
      split_ifs with h0 h1 hd ha ha <;> simp_all; omega
    have hdisj : Disjoint (univ.filter fun v : Fin 6 ↦ key₂ v < 4) B :=
      disjoint_left.mpr fun v hv hB ↦ by
        have hlt := (mem_filter.mp hv).2; have hge := (mem_filter.mp hB).2.1
        dsimp only [key₂, m₀] at hlt hge; split_ifs at hlt <;> omega
    rw [hu, card_union_of_disjoint hdisj, hcnt4]
  have ha_le : a ≤ (1 + d₀) - 2 := by
    have hsub : A ⊆ univ.filter fun v : Fin 6 ↦ 2 ≤ v.1 ∧ v.1 < 1 + d₀ := fun v hv ↦
      mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2.1, (mem_filter.mp hv).2.2.1⟩
    have : ∀ m : Fin 7, #(univ.filter fun v : Fin 6 ↦ 2 ≤ v.1 ∧ v.1 < m.1) = m.1 - 2 := by decide
    exact (card_le_card hsub).trans_eq (this ⟨1 + d₀, by omega⟩)
  have hb_le : b ≤ 6 - m₀ := by
    have hsub : B ⊆ univ.filter fun v : Fin 6 ↦ m₀ ≤ v.1 := fun v hv ↦
      mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2.1⟩
    have : ∀ m : Fin 7, #(univ.filter fun v : Fin 6 ↦ m.1 ≤ v.1) = 6 - m.1 := by decide
    exact (card_le_card hsub).trans_eq (this ⟨m₀, by dsimp only [m₀]; omega⟩)
  have hdeg1_le : (if 1 ≤ d₀ then 1 else 0) + a + b ≤ 4 := by
    have hG₁_deg1 : G₁.degree 1 ≤ 4 := by
      rw [← G₁.card_neighborFinset_eq_degree]
      have hbij : #(G₁.neighborFinset 1) = #(G₀.neighborFinset (σ₁ 1)) :=
        card_bij (fun x _ ↦ σ₁ x)
          (fun x hx ↦
            (G₀.mem_neighborFinset _ _).mpr ((hadj₁ 1 x).mp ((G₁.mem_neighborFinset _ _).mp hx)))
          (fun _ _ _ _ h ↦ σ₁.injective h)
          (fun w hw ↦ ⟨σ₁.symm w, (G₁.mem_neighborFinset _ _).mpr ((hadj₁ 1 _).mpr
            (by rw [σ₁.apply_symm_apply]; exact (G₀.mem_neighborFinset _ _).mp hw)),
            σ₁.apply_symm_apply w⟩)
      rw [hbij, G₀.card_neighborFinset_eq_degree]; exact hdeg4 (σ₁ 1)
    have hdisjAB : Disjoint A B := disjoint_left.mpr fun v hvA hvB ↦ by
      have := (mem_filter.mp hvA).2.2.1
      have := (mem_filter.mp hvB).2.1
      dsimp only [m₀] at *; omega
    have hsub_AB : A ∪ B ⊆ G₁.neighborFinset 1 := fun v hv ↦ by
      rw [G₁.mem_neighborFinset]
      rcases mem_union.mp hv with hvA | hvB
      · exact (mem_filter.mp hvA).2.2.2
      · exact (mem_filter.mp hvB).2.2
    by_cases hd1 : 1 ≤ d₀
    · have h0in : (0 : Fin 6) ∈ G₁.neighborFinset 1 :=
        (G₁.mem_neighborFinset 1 0).mpr ((G₁.adj_comm 1 0).mpr ((hG₁0 1).mpr ⟨by omega, by omega⟩))
      have h0not : (0 : Fin 6) ∉ A ∪ B := fun hm ↦ by
        rcases mem_union.mp hm with hA | hB
        · have := (mem_filter.mp hA).2.1; omega
        · have := (mem_filter.mp hB).2.1; dsimp only [m₀] at *; omega
      have hsub : insert (0 : Fin 6) (A ∪ B) ⊆ G₁.neighborFinset 1 := insert_subset h0in hsub_AB
      have hc := card_le_card hsub
      rw [card_insert_of_notMem h0not, card_union_of_disjoint hdisjAB,
        G₁.card_neighborFinset_eq_degree] at hc
      simp only [hd1, ↓reduceIte]; omega
    · have hc := card_le_card hsub_AB
      rw [card_union_of_disjoint hdisjAB, G₁.card_neighborFinset_eq_degree] at hc
      simp only [hd1, ↓reduceIte]; omega
  let c : Fin 31 := findCanonIdx d₀ a b
  have hc_params : canonParams c = (d₀, a, b) :=
    canonParams_findCanonIdx ⟨d₀, by omega⟩ ⟨a, by omega⟩ ⟨b, by dsimp only [m₀] at *; omega⟩
      ⟨ha_le, hb_le, hdeg1_le⟩
  let z : Fin 64 := pack6Bits (decide (G₂.Adj 2 3)) (decide (G₂.Adj 2 4)) (decide (G₂.Adj 2 5))
    (decide (G₂.Adj 3 4)) (decide (G₂.Adj 3 5)) (decide (G₂.Adj 4 5))
  have hz_bits := testBit_pack6Bits (decide (G₂.Adj 2 3)) (decide (G₂.Adj 2 4))
    (decide (G₂.Adj 2 5)) (decide (G₂.Adj 3 4)) (decide (G₂.Adj 3 5)) (decide (G₂.Adj 4 5))
  have hiso : H₀.IsIso H₂ :=
    (isIso_iff.mpr ⟨H₀.isoMapEquiv σ₁.symm⟩).trans (isIso_iff.mpr ⟨H₁.isoMapEquiv σ₂.symm⟩)
  refine ⟨H₂, c, z, hiso, ?_⟩
  have hlt : ∀ x y : Fin 6, x.1 < y.1 → decide (G₂.Adj x y) = canonAdj c z x y := by
    intro x y hxy
    have hneq : (x == y) = false := beq_eq_false_iff_ne.mpr (Fin.ne_of_val_ne hxy.ne)
    unfold canonAdj
    rw [hneq, hc_params, Nat.min_eq_left hxy.le, Nat.max_eq_right hxy.le]
    dsimp only [cond]
    by_cases hx0 : x.1 = 0
    · have hx_eq : x = 0 := Fin.ext hx0; subst hx_eq
      change decide (G₂.Adj 0 y) = (Nat.ble 1 y.1 && Nat.blt y.1 (1 + d₀))
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, hadj₂, hσ₂0, hG₁0]
      have h4 := hkey2_iff 4 y; rw [hcnt4] at h4
      have h1 := hkey2_iff 1 y; rw [hcnt1] at h1
      have hy_ge1 : 1 ≤ y.1 := hxy
      have hσy_ne0 : (σ₂ y).1 ≠ 0 := fun h0 ↦ by
        have : key₂ (σ₂ y) < 1 := by dsimp only [key₂]; simp [h0]
        have := h1.mp this; omega
      have hiff : (σ₂ y).1 < 1 + d₀ ↔ y.1 < 1 + d₀ := by
        by_cases hd0 : d₀ = 0
        · exact iff_of_false (by omega) (by omega)
        · have hm_eq : m₀ = 1 + d₀ := by dsimp only [m₀]; omega
          rw [← hm_eq, ← h4]
          dsimp only [key₂]; split_ifs with h0 h1' hd ha ha <;> omega
      rw [hiff]
      simp [Nat.ble_eq, Bool.and_eq_true]; omega
    · have hb0 : (x.1 == 0) = false := beq_eq_false_iff_ne.mpr hx0
      rw [hb0]
      by_cases hx1 : x.1 = 1
      · have hx_eq : x = 1 := Fin.ext hx1; subst hx_eq
        change decide (G₂.Adj 1 y) = ((Nat.ble 2 y.1 && Nat.blt y.1 (2 + a)) ||
          (Nat.ble m₀ y.1 && Nat.blt y.1 (m₀ + b)))
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_iff, hadj₂, hσ₂1]
        have h2 := hkey2_iff 2 y; rw [hcnt2] at h2
        have h3 := hkey2_iff 3 y; rw [hcnt3] at h3
        have h4 := hkey2_iff 4 y; rw [hcnt4] at h4
        have h5 := hkey2_iff 5 y; rw [hcnt5] at h5
        have hy2 : 2 ≤ y.1 := hxy
        have hge2 : ¬ key₂ (σ₂ y) < 2 := mt h2.mp (by omega)
        have hiff : G₁.Adj 1 (σ₂ y) ↔ (2 ≤ y.1 ∧ y.1 < 2 + a) ∨ (m₀ ≤ y.1 ∧ y.1 < m₀ + b) := by
          rw [← h3, ← h5, ← not_lt (a := y.1) (b := m₀), ← h4]
          dsimp only [key₂] at hge2 ⊢
          split_ifs at hge2 ⊢ with h0 h1' hd ha ha <;> simp_all
        rw [hiff]
        simp [m₀, Nat.ble_eq, Bool.or_eq_true, Bool.and_eq_true]
      · have hb1 : (x.1 == 1) = false := beq_eq_false_iff_ne.mpr hx1
        rw [hb1]
        change decide (G₂.Adj x y) = z.1.testBit (pairBitIdx x.1 y.1)
        rcases (by omega : (x.1 = 2 ∧ y.1 = 3) ∨ (x.1 = 2 ∧ y.1 = 4) ∨
            (x.1 = 2 ∧ y.1 = 5) ∨ (x.1 = 3 ∧ y.1 = 4) ∨ (x.1 = 3 ∧ y.1 = 5) ∨
            (x.1 = 4 ∧ y.1 = 5)) with
          ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩
        · obtain rfl : x = 2 := Fin.ext hx'; obtain rfl : y = 3 := Fin.ext hy'
          exact hz_bits.1.symm
        · obtain rfl : x = 2 := Fin.ext hx'; obtain rfl : y = 4 := Fin.ext hy'
          exact hz_bits.2.1.symm
        · obtain rfl : x = 2 := Fin.ext hx'; obtain rfl : y = 5 := Fin.ext hy'
          exact hz_bits.2.2.1.symm
        · obtain rfl : x = 3 := Fin.ext hx'; obtain rfl : y = 4 := Fin.ext hy'
          exact hz_bits.2.2.2.1.symm
        · obtain rfl : x = 3 := Fin.ext hx'; obtain rfl : y = 5 := Fin.ext hy'
          exact hz_bits.2.2.2.2.1.symm
        · obtain rfl : x = 4 := Fin.ext hx'; obtain rfl : y = 5 := Fin.ext hy'
          exact hz_bits.2.2.2.2.2.symm
  funext x y
  rcases lt_trichotomy x.1 y.1 with hxy | hxy | hxy
  · exact hlt x y hxy
  · have heq : x = y := Fin.ext hxy; subst heq; unfold canonAdj; simp
  · rw [decide_eq_decide.mpr (G₂.adj_comm x y), canonAdj_symm, hlt y x hxy]

/-- **Six-vertex SOS slack dichotomy**: every $4$-uniform hypergraph `H` on a $6$-element vertex
type `W` either embeds `configJ50`, embeds one of `configJ6 0 .. configJ6 6`, is isomorphic to one
of `sixGraphQ 0 .. sixGraphQ 5`, or satisfies `16 ≤ slack1440 H`. -/
theorem six_vertex_slack1440_dichotomy {W : Type*} [Fintype W] [DecidableEq W]
    (H : UniformHypergraph 4 W) (hW : Fintype.card W = 6) :
    configJ50.Embeds H ∨ (∃ k : Fin 7, (configJ6 k).Embeds H) ∨
      (∃ i : Fin 6, H.IsIso (sixGraphQ i)) ∨ 16 ≤ slack1440 H := by
  let eW : W ≃ Fin 6 := Fintype.equivFinOfCardEq hW
  let H₀ : UniformHypergraph 4 (Fin 6) := H.mapEquiv eW
  have hiso₀ : H.IsIso H₀ := isIso_iff.mpr ⟨H.isoMapEquiv eW⟩
  have lift_res : ∀ {H' : UniformHypergraph 4 (Fin 6)}, H.IsIso H' →
      (configJ50.Embeds H' ∨ (∃ k : Fin 7, (configJ6 k).Embeds H') ∨
        (∃ i : Fin 6, H'.IsIso (sixGraphQ i)) ∨ 16 ≤ slack1440 H') →
      configJ50.Embeds H ∨ (∃ k : Fin 7, (configJ6 k).Embeds H) ∨
        (∃ i : Fin 6, H.IsIso (sixGraphQ i)) ∨ 16 ≤ slack1440 H := by
    intro H' hiso hres
    rcases isIso_iff.mp hiso.symm with ⟨ψ⟩
    rcases hres with h50 | ⟨k, h6⟩ | ⟨i, hQ⟩ | hslack
    · rcases embeds_iff.mp h50 with ⟨_, hf⟩
      exact Or.inl (ψ.isInducedEmbed.isEmbed.comp hf).embeds
    · rcases embeds_iff.mp h6 with ⟨_, hf⟩
      exact Or.inr (Or.inl ⟨k, (ψ.isInducedEmbed.isEmbed.comp hf).embeds⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hiso.trans hQ⟩))
    · exact Or.inr (Or.inr (Or.inr ((slack1440_congr hiso).symm ▸ hslack)))
  by_cases hdeg4 : ∀ v : Fin 6, (complementPairGraph H₀).degree v ≤ 4
  · obtain ⟨H₂, c, z, hiso₂, hadj⟩ := exists_canonAdj_of_deg_le_four H₀ hdeg4
    exact lift_res (hiso₀.trans hiso₂) (soundness_of_canonAdj hadj)
  · push Not at hdeg4
    rcases hdeg4 with ⟨v, hv⟩
    have hv_le : (complementPairGraph H₀).degree v ≤ 5 := by
      have := (complementPairGraph H₀).degree_lt_card_verts v
      rw [Fintype.card_fin] at this; omega
    have hv5 : (complementPairGraph H₀).degree v = 5 := by omega
    exact lift_res hiso₀ (Or.inl (embeds_configJ50_of_degree_five hv5))

/-- Every $\mathcal{J}$-admissible $6$-vertex $4$-graph has nonnegative `slack1440`. -/
theorem slack1440_nonneg_of_configJ_free {W : Type*} [Fintype W] [DecidableEq W]
    {H : UniformHypergraph 4 W} (hW : Fintype.card W = 6)
    (h50 : ¬ configJ50.Embeds H) (h6 : ∀ k : Fin 7, ¬ (configJ6 k).Embeds H) :
    0 ≤ slack1440 H := by
  rcases six_vertex_slack1440_dichotomy H hW with he | ⟨k, he⟩ | ⟨i, hiso⟩ | hslack
  · exact absurd he h50
  · exact absurd he (h6 k)
  · rw [slack1440_congr hiso, slack1440_sixGraphQ]
  · omega

/-- Every $\mathcal{J}$-admissible $6$-vertex $4$-graph not isomorphic to any of
$Q_0, \dots, Q_5$ has strictly positive slack `16 ≤ slack1440 H`. -/
theorem sixteen_le_slack1440_of_not_isIso_sixGraphQ {W : Type*} [Fintype W] [DecidableEq W]
    {H : UniformHypergraph 4 W} (hW : Fintype.card W = 6)
    (h50 : ¬ configJ50.Embeds H) (h6 : ∀ k : Fin 7, ¬ (configJ6 k).Embeds H)
    (hQ : ∀ i : Fin 6, ¬ H.IsIso (sixGraphQ i)) :
    16 ≤ slack1440 H := by
  rcases six_vertex_slack1440_dichotomy H hW with he | ⟨k, he⟩ | ⟨i, hiso⟩ | hslack
  · exact absurd he h50
  · exact absurd he (h6 k)
  · exact absurd hiso (hQ i)
  · exact hslack

end Papers.arxiv_2606_22828
