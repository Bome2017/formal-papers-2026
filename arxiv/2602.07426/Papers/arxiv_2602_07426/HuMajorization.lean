module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Maximally probable tree topologies with $r$-furcation", arXiv:2602.07426,
   https://arxiv.org/abs/2602.07426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07426.WeightedTrees
public import Papers.arxiv_2602_07426.HuMajorizationForward
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Glassey–Karp Majorization Equivalence and Figures 1–2 Witnesses

This module completes Section 6 (Glassey–Karp Lemma 1, `\label{lemma:hu_majorization}`) and
formalizes Figures 1 and 2 of Emily H. Dickey and Noah A. Rosenberg, *"Maximally probable tree
topologies with $r$-furcation"* (`arXiv:2602.07426`), in Lean with standard axioms.

## Main declarations

- `weighted_hu_majorization_backward`, `weighted_hu_majorization`, `hu_majorization`,
  `hu_majorization_uniform`, `hu_majorization_uniform_of_eq`, `hu_majorization_uniform_counts`
  (Lemma 18 / Glassey–Karp Lemma 1).
- `fig1_huffman_witness`, `fig2_distinct_htrees_witness`: formalizations of Figures 1 and 2.

## Source correspondence

- `appendix_paper.tex`:
  - Section 5.1 (`\label{fig:Huff_construct}`, `\label{fig:distinct_trees_same_weight}`):
    `fig1_huffman_witness`, `fig2_distinct_htrees_witness`.
  - Section 6 (`\label{lemma:hu_majorization}`): `weighted_hu_majorization`, `hu_majorization`,
    `hu_majorization_uniform`.

-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2602_07426
private theorem eq_of_listWeakSupermajorizedBy_both {l₁ l₂ : List ℝ}
    (hs₁ : l₁.Pairwise (· ≤ ·)) (hs₂ : l₂.Pairwise (· ≤ ·))
    (h12 : ListWeakSupermajorizedBy l₁ l₂) (h21 : ListWeakSupermajorizedBy l₂ l₁) :
    l₁ = l₂ := by
  have hlen : l₁.length = l₂.length := h12.1
  have hm₁ : l₁.mergeSort (· ≤ ·) = l₁ := by rw [← sortReal_def]; exact sortReal_eq_self hs₁
  have hm₂ : l₂.mergeSort (· ≤ ·) = l₂ := by rw [← sortReal_def]; exact sortReal_eq_self hs₂
  have htake : ∀ k : ℕ, (l₁.take k).sum = (l₂.take k).sum := fun k ↦ by
    have a := h12.2 k; have b := h21.2 k; rw [hm₁, hm₂] at a b; exact le_antisymm b a
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hs0 := htake i; have hs1 := htake (i + 1)
  have ht1 : l₁.take (i + 1) = l₁.take i ++ [l₁[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi₁, Option.toList_some]
  have ht2 : l₂.take (i + 1) = l₂.take i ++ [l₂[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi₂, Option.toList_some]
  rw [ht1, ht2, List.sum_append, List.sum_append, List.sum_singleton, List.sum_singleton] at hs1
  linarith

private inductive SubstOne {r : ℕ} (w₀ : ℝ) (B : WeightedTopology r) :
    WeightedTopology r → WeightedTopology r → Prop where
  | leaf : SubstOne w₀ B (WeightedTopology.leaf w₀) B
  | node (cs₁ cs₂ : Fin r → WeightedTopology r) (i₀ : Fin r)
      (hi : SubstOne w₀ B (cs₁ i₀) (cs₂ i₀))
      (hrest : ∀ j, j ≠ i₀ → cs₁ j = cs₂ j) :
      SubstOne w₀ B (WeightedTopology.node cs₁) (WeightedTopology.node cs₂)

private theorem substOne_ofChildList {r : ℕ} {w₀ : ℝ} {B W₂ : WeightedTopology r}
    {cs₁ : List (WeightedTopology r)} (h₁ : cs₁.length = r)
    (h : SubstOne w₀ B (WeightedTopology.ofChildList cs₁ h₁) W₂) :
    ∃ (cs₂ : List (WeightedTopology r)) (h₂ : cs₂.length = r) (i₀ : ℕ) (hi₀ : i₀ < r),
      W₂ = WeightedTopology.ofChildList cs₂ h₂ ∧
      SubstOne w₀ B (cs₁[i₀]'(h₁.symm ▸ hi₀)) (cs₂[i₀]'(h₂.symm ▸ hi₀)) ∧
      ∀ (j : ℕ) (hj : j < r), j ≠ i₀ →
        cs₁[j]'(h₁.symm ▸ hj) = cs₂[j]'(h₂.symm ▸ hj) := by
  rw [WeightedTopology.ofChildList_def] at h
  generalize hx : WeightedTopology.node (fun i : Fin r ↦ cs₁[i.1]'(by omega)) = lhs at h
  cases h with
  | leaf => exact absurd hx (WeightedTopology.node_ne_leaf _ _)
  | node fn₁ fn₂ k hk hrest =>
    obtain ⟨σ, hσ⟩ := WeightedTopology.node_eq_node_iff.mp hx.symm
    let i₀ : Fin r := σ k; let cs₂ := List.ofFn fun j : Fin r ↦ fn₂ (σ.symm j)
    refine ⟨cs₂, List.length_ofFn, i₀.1, i₀.isLt, ?_, ?_, ?_⟩
    · rw [WeightedTopology.ofChildList_def]
      have hfn : (fun j : Fin r ↦ cs₂[j.1]'(by simp [cs₂])) = fn₂ ∘ σ.symm := by
        ext j; simp [cs₂]
      rw [hfn, WeightedTopology.node_perm]
    · have hk1 : cs₁[i₀.1]'(h₁.symm ▸ i₀.isLt) = fn₁ k := (hσ k).symm
      have hk2 : cs₂[i₀.1]'(List.length_ofFn.symm ▸ i₀.isLt) = fn₂ k := by simp [cs₂, i₀]
      rwa [hk1, hk2]
    · intro j hj hne; let jf : Fin r := ⟨j, hj⟩
      have hne' : σ.symm jf ≠ k := fun heq' ↦ hne (congrArg Fin.val (by
        have := congrArg σ heq'; simpa [i₀] using this))
      have h1 : cs₁[j]'(h₁.symm ▸ hj) = fn₁ (σ.symm jf) := by simpa [jf] using (hσ (σ.symm jf)).symm
      have h2 : cs₂[j]'(List.length_ofFn.symm ▸ hj) = fn₂ (σ.symm jf) := by simp [cs₂, jf]
      rw [h1, h2]; exact hrest (σ.symm jf) hne'

private inductive SubstOneList {r : ℕ} (w₀ : ℝ) (B : WeightedTopology r) :
    List (ℝ × WeightedTopology r) → List (ℝ × WeightedTopology r) → Prop where
  | head {w : ℝ} {W₁ W₂ : WeightedTopology r} {L : List (ℝ × WeightedTopology r)}
      (h : SubstOne w₀ B W₁ W₂) : SubstOneList w₀ B ((w, W₁) :: L) ((w, W₂) :: L)
  | tail (p : ℝ × WeightedTopology r) {L₁ L₂ : List (ℝ × WeightedTopology r)}
      (h : SubstOneList w₀ B L₁ L₂) : SubstOneList w₀ B (p :: L₁) (p :: L₂)

private theorem substOneList_perm_left {r : ℕ} {w₀ : ℝ} {B : WeightedTopology r}
    {G₁ G₂ H₂ : List (ℝ × WeightedTopology r)} (hp : G₁.Perm G₂)
    (h : SubstOneList w₀ B G₂ H₂) :
    ∃ H₁ : List (ℝ × WeightedTopology r), H₁.Perm H₂ ∧ SubstOneList w₀ B G₁ H₁ := by
  induction hp generalizing H₂ with
  | nil => cases h
  | @cons x l₁ l₂ hp' ih =>
    cases h with
    | head hx => exact ⟨_, hp'.cons _, .head hx⟩
    | tail _ hl => obtain ⟨H₁, hHp, hHs⟩ := ih hl; exact ⟨_, hHp.cons x, .tail x hHs⟩
  | swap x y l =>
    cases h with
    | head hx => exact ⟨_, .swap _ _ _, .tail y (.head hx)⟩
    | tail _ hl => cases hl with
      | head hy => exact ⟨_, .swap _ _ _, .head hy⟩
      | tail _ hl' => exact ⟨_, .swap _ _ _, .tail y (.tail x hl')⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨M, hMp, hMs⟩ := ih₂ h; obtain ⟨H₁, hHp, hHs⟩ := ih₁ hMs
    exact ⟨H₁, hHp.trans hMp, hHs⟩

private theorem substOneList_append_left {r : ℕ} {w₀ : ℝ} {B : WeightedTopology r}
    {A₁ A₂ R : List (ℝ × WeightedTopology r)} (h : SubstOneList w₀ B A₁ A₂) :
    SubstOneList w₀ B (A₁ ++ R) (A₂ ++ R) := by
  induction h with | head hx => exact .head hx | tail p _ ih => exact .tail p ih

private theorem substOneList_append_right {r : ℕ} {w₀ : ℝ} {B : WeightedTopology r}
    (cs : List (ℝ × WeightedTopology r)) {R₁ R₂ : List (ℝ × WeightedTopology r)}
    (h : SubstOneList w₀ B R₁ R₂) : SubstOneList w₀ B (cs ++ R₁) (cs ++ R₂) := by
  induction cs with | nil => exact h | cons p _ ih => exact .tail p ih

private theorem substOneList_subst_at_index {r : ℕ} {w₀ : ℝ} {B : WeightedTopology r}
    {L : List (ℝ × WeightedTopology r)} {i : ℕ} (hi : i < L.length) {W₂ : WeightedTopology r}
    (hsub : SubstOne w₀ B (L[i]'hi).2 W₂) :
    SubstOneList w₀ B L (L.set i ((L[i]'hi).1, W₂)) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih => cases i with | zero => exact .head hsub | succ i => exact .tail a (ih _ hsub)

private theorem substOneList_map_fst {r : ℕ} {w₀ : ℝ} {B : WeightedTopology r}
    {L₁ L₂ : List (ℝ × WeightedTopology r)} (h : SubstOneList w₀ B L₁ L₂) :
    L₂.map Prod.fst = L₁.map Prod.fst := by
  induction h with | head _ => rfl | tail _ _ ih => simp [ih]

private theorem substOne_leaf_elim {r : ℕ} {w₀ x : ℝ} {B W₂ : WeightedTopology r}
    (h : SubstOne w₀ B (WeightedTopology.leaf x) W₂) : x = w₀ ∧ W₂ = B := by
  generalize hl : WeightedTopology.leaf x = L at h
  cases h with
  | leaf => exact ⟨WeightedTopology.leaf_inj.mp hl, rfl⟩
  | node => exact absurd hl (WeightedTopology.leaf_ne_node _ _)

private theorem substOneList_leafForest_elim {r : ℕ} {w₀ : ℝ} {B : WeightedTopology r}
    {x : ℝ} {c : List ℝ} {H : List (ℝ × WeightedTopology r)}
    (h : SubstOneList w₀ B (weightedLeafForest r (x :: c)) H) :
    (x = w₀ ∧ H.Perm ((w₀, B) :: weightedLeafForest r c)) ∨
    ∃ c' : List ℝ, c.Perm (w₀ :: c') ∧
      H.Perm ((w₀, B) :: (x, WeightedTopology.leaf x) :: weightedLeafForest r c') := by
  have hwlf_cons : ∀ z zs,
      weightedLeafForest r (z :: zs) = (z, WeightedTopology.leaf z) :: weightedLeafForest r zs :=
    fun z zs ↦ by simp [weightedLeafForest_def]
  have haux : ∀ (l : List ℝ) {H' : List (ℝ × WeightedTopology r)},
      SubstOneList w₀ B (weightedLeafForest r l) H' →
      ∃ l' : List ℝ, l.Perm (w₀ :: l') ∧ H'.Perm ((w₀, B) :: weightedLeafForest r l') := by
    intro l; induction l with
    | nil =>
      intro H' h'; rw [weightedLeafForest_def, List.map_nil] at h'; cases h'
    | cons y l' ih =>
      intro H' h'; rw [hwlf_cons] at h'
      cases h' with
      | head hy =>
        obtain ⟨rfl, rfl⟩ := substOne_leaf_elim hy
        exact ⟨l', .refl _, .refl _⟩
      | tail _ htl' =>
        obtain ⟨l'', hp, hH⟩ := ih htl'
        exact ⟨y :: l'', (hp.cons y).trans (.swap _ _ _),
          (hH.cons _).trans ((List.Perm.swap _ _ _).trans (by rw [hwlf_cons]))⟩
  rw [hwlf_cons] at h
  cases h with
  | head hx =>
    obtain ⟨rfl, rfl⟩ := substOne_leaf_elim hx
    exact Or.inl ⟨rfl, .refl _⟩
  | tail _ htl =>
    obtain ⟨c', hc', hH'⟩ := haux c htl
    exact Or.inr ⟨c', hc', (hH'.cons _).trans (.swap _ _ _)⟩

private theorem weightedHuffmanSteps_substOne {r k : ℕ} {w₀ : ℝ} {B : WeightedTopology r} :
    ∀ {F₀ F H : List (ℝ × WeightedTopology r)},
      WeightedHuffmanSteps r k F₀ F → SubstOneList w₀ B F H →
      ∃ H₀ : List (ℝ × WeightedTopology r),
        SubstOneList w₀ B F₀ H₀ ∧ WeightedHuffmanSteps r k H₀ H := by
  intro F₀ F H hsteps hsub; induction hsteps generalizing H with
  | refl _ => exact ⟨H, hsub, .refl H⟩
  | @step m G₁ G₂ G₃ h12 h23 ih =>
    rw [weightedHuffmanStep_def] at h23
    rcases h23 with ⟨cs, R, hcs, hG₂, hmin, hG₃⟩
    obtain ⟨H_mid, hH_mid_perm, hH_mid_sub⟩ := substOneList_perm_left hG₃.symm hsub
    cases hH_mid_sub with
    | head hnode =>
      obtain ⟨cs₂_w, hcs₂_w, i₀, hi₀, hW₂, hsub_i, hrest⟩ :=
        substOne_ofChildList (by simpa using hcs) hnode
      let cs₂ := cs.set i₀ ((cs[i₀]'(by omega)).1, cs₂_w[i₀]'(hcs₂_w.symm ▸ hi₀))
      have hcs₂_len : cs₂.length = r := by simp [cs₂, hcs]
      have hcs₂_fst : cs₂.map Prod.fst = cs.map Prod.fst := by
        refine List.ext_getElem (by simp [cs₂]) fun j hj₁ hj₂ ↦ ?_
        simp only [List.getElem_map, cs₂]; by_cases hji : j = i₀
        · subst hji; simp
        · simp [List.getElem_set_of_ne (Ne.symm hji)]
      have hcs₂_snd : cs₂.map Prod.snd = cs₂_w := by
        refine List.ext_getElem (by simp [cs₂, hcs, hcs₂_w]) fun j hj₁ hj₂ ↦ ?_
        simp only [List.getElem_map, cs₂]; by_cases hji : j = i₀
        · subst hji; simp
        · rw [List.getElem_set_of_ne (Ne.symm hji)]
          have hjr : j < r := by simpa [cs₂, hcs] using hj₁
          simpa using hrest j hjr hji
      have hmin₂ : ∀ x ∈ cs₂, ∀ y ∈ R, x.1 ≤ y.1 := fun x hx y hy ↦ by
        have hx1 : x.1 ∈ cs.map Prod.fst := hcs₂_fst ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hx1 with ⟨a, ha, ha1⟩; rw [← ha1]; exact hmin a ha y hy
      have hstep' : WeightedHuffmanStep r (cs₂ ++ R) H := by
        rw [weightedHuffmanStep_def]
        refine ⟨cs₂, R, hcs₂_len, .refl _, hmin₂, ?_⟩
        rw [hcs₂_fst]; refine hH_mid_perm.symm.trans ?_; rw [hW₂]
        have hperm_oc : WeightedTopology.ofChildList cs₂_w hcs₂_w =
            WeightedTopology.ofChildList (cs₂.map Prod.snd) (by simpa using hcs₂_len) := by
          congr 1; exact hcs₂_snd.symm
        rw [hperm_oc]
      have hsub_cs : SubstOneList w₀ B (cs ++ R) (cs₂ ++ R) :=
        substOneList_append_left (substOneList_subst_at_index (by omega) (by simpa using hsub_i))
      obtain ⟨H_prev, hH_prev_perm, hH_prev_sub⟩ := substOneList_perm_left hG₂ hsub_cs
      obtain ⟨H₀, hH₀_sub, hH₀_steps⟩ := ih hH_prev_sub
      exact ⟨H₀, hH₀_sub, .step hH₀_steps (weightedHuffmanStep_perm_left hH_prev_perm hstep')⟩
    | @tail _ _ R' hR_sub =>
      obtain ⟨H_prev, hH_prev_perm, hH_prev_sub⟩ :=
        substOneList_perm_left hG₂ (substOneList_append_right cs hR_sub)
      obtain ⟨H₀, hH₀_sub, hH₀_steps⟩ := ih hH_prev_sub
      have hmin₂ : ∀ x ∈ cs, ∀ y ∈ R', x.1 ≤ y.1 := fun x hx y hy ↦ by
        have hy1 : y.1 ∈ R.map Prod.fst :=
          substOneList_map_fst hR_sub ▸ List.mem_map.mpr ⟨y, hy, rfl⟩
        rcases List.mem_map.mp hy1 with ⟨b, hb, hb1⟩; rw [← hb1]; exact hmin x hx b hb
      exact ⟨H₀, hH₀_sub, .step hH₀_steps (weightedHuffmanStep_perm_left hH_prev_perm
        ((weightedHuffmanStep_def _ _ _).mpr ⟨cs, R', hcs, .refl _, hmin₂, hH_mid_perm.symm⟩))⟩

private theorem weightedHuffmanSteps_trans {r k₁ k₂ : ℕ}
    {F₁ F₂ F₃ : List (ℝ × WeightedTopology r)}
    (h12 : WeightedHuffmanSteps r k₁ F₁ F₂) (h23 : WeightedHuffmanSteps r k₂ F₂ F₃) :
    WeightedHuffmanSteps r (k₁ + k₂) F₁ F₃ := by
  induction h23 with
  | refl _ => simpa using h12
  | step _ hst ih => rw [← Nat.add_assoc]; exact .step (ih h12) hst

private theorem substOne_of_collapse_broomstick {r : ℕ} (_hr : 2 ≤ r)
    (t : PlanarLabeledTree r ℝ) (ht_nn : ∀ x ∈ t.leafList, 0 ≤ x)
    {ω₁ : ℝ} (hω₁_mem : ω₁ ∈ t.internalWeights) (hω₁_min : ∀ w ∈ t.internalWeights, ω₁ ≤ w) :
    ∃ (t' : PlanarLabeledTree r ℝ) (b : List ℝ) (B : WeightedTopology r) (hb : b.length = r),
      B = WeightedTopology.ofChildList (b.map WeightedTopology.leaf) (by simpa using hb) ∧
      b.sum = ω₁ ∧ B.totalWeight = ω₁ ∧ B.internalWeights = {ω₁} ∧
      t.leafList.Perm (b ++ (t'.leafList.erase ω₁)) ∧
      ω₁ ∈ t'.leafList ∧ t'.internalCount + 1 = t.internalCount ∧
      t.internalWeights = ω₁ ::ₘ t'.internalWeights ∧
      SubstOne ω₁ B (WeightedTopology.mk t') (WeightedTopology.mk t) := by
  induction t with
  | leaf _ => simp at hω₁_mem
  | node cs ih =>
    have hcs_nn : ∀ i : Fin r, ∀ x ∈ (cs i).leafList, 0 ≤ x := fun i x hx ↦ ht_nn x (by
      rw [PlanarLabeledTree.leafList_node, List.mem_flatten]
      exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩)
    by_cases hsub : ∃ i : Fin r, ω₁ ∈ (cs i).internalWeights
    · rcases hsub with ⟨i₀, hi₀⟩
      have hmin_i₀ : ∀ w ∈ (cs i₀).internalWeights, ω₁ ≤ w := fun w hw ↦ hω₁_min w (by
        rw [PlanarLabeledTree.internalWeights_node, Multiset.mem_cons]
        exact Or.inr (Multiset.mem_sum.mpr ⟨i₀, Finset.mem_univ i₀, hw⟩))
      obtain ⟨c', b, B, hb_len, hB_oc, hb_sum, hB_tw, hB_iw, hleaf_p, hω_mem, hic, hiw, hsubst⟩ :=
        ih i₀ (hcs_nn i₀) hi₀ hmin_i₀
      refine ⟨.node (Function.update cs i₀ c'), b, B, hb_len, hB_oc, hb_sum, hB_tw, hB_iw,
        ?_, ?_, ?_, ?_, ?_⟩
      · have h1 := list_ofFn_flatten_perm_split i₀ fun i ↦ (cs i).leafList
        have h2 := list_ofFn_flatten_perm_split i₀ fun i ↦ (Function.update cs i₀ c' i).leafList
        set rest_l := (List.ofFn fun j : Fin r ↦ if j = i₀ then [] else (cs j).leafList).flatten
        have hrest_eq : (List.ofFn fun j : Fin r ↦
            if j = i₀ then [] else (Function.update cs i₀ c' j).leafList).flatten = rest_l := by
          congr 2; ext j; split_ifs with h <;> [rfl; simp [Function.update_of_ne h]]
        simp only [PlanarLabeledTree.leafList_node, Function.update_self] at h1 h2 ⊢
        rw [hrest_eq] at h2
        have herase : (c'.leafList ++ rest_l).erase ω₁ = c'.leafList.erase ω₁ ++ rest_l := by
          classical exact List.erase_append_left (l₁ := c'.leafList) rest_l hω_mem
        have herase_p : ((PlanarLabeledTree.node (Function.update cs i₀ c')).leafList.erase ω₁).Perm
            (c'.leafList.erase ω₁ ++ rest_l) := by
          classical
          simpa [PlanarLabeledTree.leafList_node, Function.update_self, hrest_eq, herase] using
            h2.erase ω₁
        refine h1.trans ((hleaf_p.append_right rest_l).trans ?_)
        rw [List.append_assoc]; exact herase_p.symm.append_left b
      · rw [PlanarLabeledTree.leafList_node]
        exact List.mem_flatten.mpr ⟨c'.leafList, List.mem_ofFn.mpr ⟨i₀, by simp⟩, hω_mem⟩
      · simp only [PlanarLabeledTree.internalCount_node]
        have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (cs i).internalCount) (mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun i ↦ (Function.update cs i₀ c' i).internalCount) (mem_univ i₀)
        have h3 : ∑ i ∈ Finset.univ.erase i₀, (Function.update cs i₀ c' i).internalCount =
            ∑ i ∈ Finset.univ.erase i₀, (cs i).internalCount :=
          Finset.sum_congr rfl fun i hi ↦ by simp [Function.update_of_ne (mem_erase.mp hi).1]
        simp only [Function.update_self] at h2; omega
      · have htw_eq : (PlanarLabeledTree.node (Function.update cs i₀ c')).totalWeight =
            (PlanarLabeledTree.node cs).totalWeight := by
          have hc'_tw : c'.totalWeight = (cs i₀).totalWeight := by
            rw [PlanarLabeledTree.totalWeight_eq_leafList_sum,
              PlanarLabeledTree.totalWeight_eq_leafList_sum]
            have h1 := hleaf_p.sum_eq; have h2 := (List.perm_cons_erase hω_mem).sum_eq
            rw [List.sum_append] at h1; rw [List.sum_cons] at h2; linarith [hb_sum]
          simp only [PlanarLabeledTree.totalWeight_node]
          have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (cs i).totalWeight) (mem_univ i₀)
          have h2 := Finset.add_sum_erase Finset.univ
            (fun i ↦ (Function.update cs i₀ c' i).totalWeight) (mem_univ i₀)
          have h3 : ∑ i ∈ Finset.univ.erase i₀, (Function.update cs i₀ c' i).totalWeight =
              ∑ i ∈ Finset.univ.erase i₀, (cs i).totalWeight :=
            Finset.sum_congr rfl fun i hi ↦ by simp [Function.update_of_ne (mem_erase.mp hi).1]
          simp only [Function.update_self] at h2; linarith
        simp only [PlanarLabeledTree.internalWeights_node, htw_eq]
        have hs1 := Finset.add_sum_erase Finset.univ (fun i ↦ (cs i).internalWeights) (mem_univ i₀)
        have hs2 := Finset.add_sum_erase Finset.univ
          (fun i ↦ (Function.update cs i₀ c' i).internalWeights) (mem_univ i₀)
        have hs3 : ∑ i ∈ Finset.univ.erase i₀, (Function.update cs i₀ c' i).internalWeights =
            ∑ i ∈ Finset.univ.erase i₀, (cs i).internalWeights :=
          Finset.sum_congr rfl fun i hi ↦ by simp [Function.update_of_ne (mem_erase.mp hi).1]
        simp only [Function.update_self] at hs2
        rw [← hs1, ← hs2, hs3, hiw, Multiset.cons_add, Multiset.cons_swap]
      · rw [← WeightedTopology.node_mk, ← WeightedTopology.node_mk]
        exact SubstOne.node _ _ i₀ (by simpa using hsubst) fun j hj ↦
          by simp [Function.update_of_ne hj]
    · push Not at hsub
      have htw_eq : (PlanarLabeledTree.node cs).totalWeight = ω₁ := by
        rw [PlanarLabeledTree.internalWeights_node, Multiset.mem_cons] at hω₁_mem
        rcases hω₁_mem with rfl | hmem
        · rfl
        · rw [Multiset.mem_sum] at hmem; rcases hmem with ⟨i, _, hi⟩; exact absurd hi (hsub i)
      have hleaf_cs : ∀ i : Fin r, ∃ a, cs i = .leaf a := fun i ↦ by
        cases hci : cs i with
        | leaf a => exact ⟨a, rfl⟩
        | node ds =>
          exfalso
          have hmem : (cs i).totalWeight ∈ (cs i).internalWeights := by
            rw [hci, PlanarLabeledTree.internalWeights_node]; exact Multiset.mem_cons_self _ _
          have hge : ω₁ ≤ (cs i).totalWeight := hω₁_min _ (by
            rw [PlanarLabeledTree.internalWeights_node, Multiset.mem_cons]
            exact Or.inr (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hmem⟩))
          have hle : (cs i).totalWeight ≤ (PlanarLabeledTree.node cs).totalWeight := by
            rw [PlanarLabeledTree.totalWeight_node]
            exact Finset.single_le_sum (fun j _ ↦ PlanarLabeledTree.totalWeight_nonneg (hcs_nn j))
              (Finset.mem_univ i)
          exact hsub i ((le_antisymm (hle.trans_eq htw_eq) hge) ▸ hmem)
      choose f hf using hleaf_cs
      have hll : (PlanarLabeledTree.node cs).leafList = List.ofFn f := by
        rw [PlanarLabeledTree.leafList_node]; simp only [hf, PlanarLabeledTree.leafList_leaf]
        exact list_ofFn_flatten_singleton f
      have hsum_f : (List.ofFn f).sum = ω₁ := by
        rw [← hll, ← PlanarLabeledTree.totalWeight_eq_leafList_sum, htw_eq]
      have hic : (PlanarLabeledTree.node cs).internalCount = 1 := by
        rw [PlanarLabeledTree.internalCount_node]
        have : ∑ i : Fin r, (cs i).internalCount = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hf i]; rfl
        omega
      have hiw : (PlanarLabeledTree.node cs).internalWeights = {ω₁} := by
        rw [PlanarLabeledTree.internalWeights_node, htw_eq]
        have : ∑ i : Fin r, (cs i).internalWeights = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hf i]; simp
        rw [this]; rfl
      have hB_oc : WeightedTopology.mk (.node cs) =
          WeightedTopology.ofChildList ((List.ofFn f).map WeightedTopology.leaf) (by simp) := by
        rw [WeightedTopology.ofChildList_def, ← WeightedTopology.node_mk]
        congr 1; ext i; simp [hf i, WeightedTopology.leaf_def]
      refine ⟨.leaf ω₁, List.ofFn f, WeightedTopology.mk (.node cs), by simp, hB_oc, hsum_f,
        by simpa using htw_eq, by simpa using hiw, ?_, by simp, by simp [hic], ?_,
        WeightedTopology.leaf_def ω₁ ▸ SubstOne.leaf⟩
      · simp [hll]
      · simp [hiw]

private theorem perm_of_sublist_sum_eq_take_sortReal {b c_rest cs₀ R₀ : List ℝ}
    (hlen : b.length = cs₀.length) {c : List ℝ} (hpb : c.Perm (b ++ c_rest))
    (hpc : c.Perm (cs₀ ++ R₀)) (hmin : ∀ x ∈ cs₀, ∀ y ∈ R₀, x ≤ y)
    (hsum : b.sum = cs₀.sum) : b.Perm cs₀ ∧ c_rest.Perm R₀ := by
  have htake := (take_eq_take_of_min_split_real hmin).1
  rw [← sortReal_eq_of_perm hpc] at htake
  have hsr_len : cs₀.length ≤ (sortReal c).length := by
    rw [sortReal_length, hpc.length_eq, List.length_append]; omega
  let s := (sortReal c).take cs₀.length
  have hsplit : sortReal c = s ++ (sortReal c).drop cs₀.length := (List.take_append_drop _ _).symm
  have hs_perm_cs : s.Perm cs₀ := by
    change ((sortReal c).take cs₀.length).Perm cs₀; rw [htake]; exact sortReal_perm cs₀
  have hdrop_perm_R : ((sortReal c).drop cs₀.length).Perm R₀ := by
    have h1 : (s ++ (sortReal c).drop cs₀.length).Perm (cs₀ ++ R₀) :=
      hsplit ▸ ((sortReal_perm c).trans hpc)
    exact (List.perm_append_left_iff cs₀).mp ((hs_perm_cs.symm.append_right _).trans h1)
  have hb_perm_split : (sortReal c).Perm (b ++ c_rest) := (sortReal_perm c).trans hpb
  obtain ⟨b₁, b₂, r₁, r₂, hsb, hdb, hpb_out, hpc_out⟩ :=
    list_perm_split_two (hsplit ▸ hb_perm_split)
  have hlen_sum : b₁.length + b₂.length = cs₀.length := by
    have := hsb.length_eq; rw [List.length_append, List.length_take_of_le hsr_len] at this
    exact this.symm
  have hlen_b_out : b₁.length + r₁.length = cs₀.length := by
    have h1 := hpb_out.length_eq; rw [List.length_append] at h1; exact h1.trans hlen
  have hlen_eq : b₂.length = r₁.length := by omega
  have hbound : ∀ x ∈ b₂, ∀ y ∈ r₁, x ≤ y := fun x hx y hy ↦ by
    have hx_s : x ∈ sortReal cs₀ := htake ▸ (hsb.symm.subset (List.mem_append_right _ hx))
    have hy_d : y ∈ (sortReal c).drop cs₀.length := hdb.symm.subset (List.mem_append_left _ hy)
    exact hmin x ((mem_sortReal.mp hx_s)) y (hdrop_perm_R.subset hy_d)
  have hsum_le : b₂.sum ≤ r₁.sum := by
    rcases eq_or_ne b₂ [] with hb₂_nil | hb₂_ne
    · have hr₁_nil : r₁ = [] := List.length_eq_zero_iff.mp (by rw [← hlen_eq, hb₂_nil]; rfl)
      simp [hb₂_nil, hr₁_nil]
    · exact list_sum_le_sum_of_forall_le hb₂_ne hlen_eq hbound
  have hsum_eq' : b₁.sum + r₁.sum = b₁.sum + b₂.sum := by
    have h1 := hpb_out.sum_eq; have h2 := hsb.sum_eq; have h3 := hs_perm_cs.sum_eq
    rw [List.sum_append] at h1 h2; linarith
  have hb₂_eq_r₁ : ∀ z : ℝ, r₁.count z = b₂.count z := by
    classical
    by_cases hne : b₂ = []
    · have hr₁_nil : r₁ = [] := List.length_eq_zero_iff.mp (by rw [← hlen_eq, hne]; rfl)
      simp [hne, hr₁_nil]
    · have hsum_b₂_r₁ : b₂.sum = r₁.sum := by linarith
      have hmax_b₂ : ∃ m ∈ b₂, ∀ x ∈ b₂, x ≤ m := by
        have hlex : ∀ L : List ℝ, L ≠ [] → ∃ m ∈ L, ∀ x ∈ L, x ≤ m := fun L hL ↦ by
          induction L with
          | nil => exact absurd rfl hL
          | cons a l ih =>
            rcases eq_or_ne l [] with rfl | hl
            · exact ⟨a, List.mem_cons_self, fun x hx ↦ by
                simp only [List.mem_singleton] at hx; rw [hx]⟩
            · obtain ⟨m, hm, hmle⟩ := ih hl; rcases le_total a m with ham | hma
              · exact ⟨m, List.mem_cons_of_mem _ hm, fun x hx ↦ by
                  rcases List.mem_cons.mp hx with rfl | hx; exacts [ham, hmle x hx]⟩
              · exact ⟨a, List.mem_cons_self, fun x hx ↦ by
                  rcases List.mem_cons.mp hx with rfl | hx; exacts [le_rfl, (hmle x hx).trans hma]⟩
        exact hlex b₂ hne
      obtain ⟨m, hm_b₂, hm_ge⟩ := hmax_b₂
      have hm_le_r₁ : ∀ y ∈ r₁, m ≤ y := fun y hy ↦ hbound m hm_b₂ y hy
      have h1 : b₂.sum ≤ (b₂.length : ℝ) * m := by
        simpa using List.sum_le_sum (l := b₂) fun x hx ↦ hm_ge x hx
      have h2 : (r₁.length : ℝ) * m ≤ r₁.sum := by
        simpa using List.sum_le_sum (l := r₁) fun y hy ↦ hm_le_r₁ y hy
      have h2' : (b₂.length : ℝ) * m ≤ r₁.sum := by rw [hlen_eq]; exact h2
      have hsum_m1 : b₂.sum = (b₂.length : ℝ) * m := by linarith
      have hsum_m2 : r₁.sum = (r₁.length : ℝ) * m := by rw [← hlen_eq]; linarith
      have hall_b₂ : ∀ x ∈ b₂, x = m := fun x hx ↦ by
        by_contra hne_x; have hlt : x < m := lt_of_le_of_ne (hm_ge x hx) hne_x
        have : b₂.sum < (b₂.length : ℝ) * m := by
          obtain ⟨l', hl'⟩ := exists_perm_cons_of_mem hx
          have hl'_sum := hl'.sum_eq; have hl'_len := hl'.length_eq
          have hle_l' : l'.sum ≤ (l'.length : ℝ) * m := by
            simpa using List.sum_le_sum (l := l') fun z hz ↦
              hm_ge z (hl'.symm.subset (List.mem_cons_of_mem _ hz))
          rw [hl'_sum, hl'_len]; simp only [List.sum_cons, List.length_cons, Nat.cast_add,
            Nat.cast_one]; linarith
        linarith
      have hall_r₁ : ∀ y ∈ r₁, y = m := fun y hy ↦ by
        by_contra hne_y; have hlt : m < y := lt_of_le_of_ne (hm_le_r₁ y hy) (Ne.symm hne_y)
        have : (r₁.length : ℝ) * m < r₁.sum := by
          obtain ⟨l', hl'⟩ := exists_perm_cons_of_mem hy
          have hl'_sum := hl'.sum_eq; have hl'_len := hl'.length_eq
          have hle_l' : (l'.length : ℝ) * m ≤ l'.sum := by
            simpa using List.sum_le_sum (l := l') fun z hz ↦
              hm_le_r₁ z (hl'.symm.subset (List.mem_cons_of_mem _ hz))
          rw [hl'_sum, hl'_len]; simp only [List.sum_cons, List.length_cons, Nat.cast_add,
            Nat.cast_one]; linarith
        linarith
      have hb_rep : b₂ = List.replicate b₂.length m := List.eq_replicate_iff.mpr ⟨rfl, hall_b₂⟩
      have hr_rep : r₁ = List.replicate r₁.length m := List.eq_replicate_iff.mpr ⟨rfl, hall_r₁⟩
      intro z; rw [hb_rep, hr_rep, hlen_eq]
  have hb₂_perm_r₁ : b₂.Perm r₁ := by
    classical exact List.perm_iff_count.mpr (fun z ↦ (hb₂_eq_r₁ z).symm)
  exact ⟨hpb_out.symm.trans ((hb₂_perm_r₁.symm.append_left b₁).trans (hsb.symm.trans hs_perm_cs)),
    hpc_out.symm.trans ((hb₂_perm_r₁.append_right r₂).trans (hdb.symm.trans hdrop_perm_R))⟩

private theorem isWeightedHTree_of_weightSeq_eq {r w : ℕ} (hr : 2 ≤ r) :
    ∀ (c : List ℝ) (W_S W_H : WeightedTopology r),
      c.length = w * (r - 1) + 1 → (∀ x ∈ c, 0 ≤ x) →
      W_S.leafWeights = (c : Multiset ℝ) →
      IsWeightedHTree r c W_H →
      W_S.weightSeq = W_H.weightSeq →
      IsWeightedHTree r c W_S := by
  induction w with
  | zero =>
    intro c W_S _ hlen _ hWS_lw _ _
    simp only [Nat.zero_mul, Nat.zero_add] at hlen
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    obtain rfl : W_S = WeightedTopology.leaf x :=
      WeightedTopology.eq_leaf_of_leafWeights_singleton hr (by simpa using hWS_lw)
    exact (isWeightedHTree_def _ _ _).mpr ⟨by simp, 0, by
      simpa [weightedLeafForest_def] using WeightedHuffmanSteps.refl _⟩
  | succ w ih =>
    intro c W_S W_H hlen hc hWS_lw hWH hseq
    rw [isWeightedHTree_def] at hWH; rcases hWH with ⟨_, w', hsteps⟩
    have hw_eq : w' = w + 1 := by
      have hl := weightedHuffmanSteps_length (by omega : 1 ≤ r) hsteps
      rw [List.length_singleton, weightedLeafForest_length, hlen] at hl
      have : w' * (r - 1) = (w + 1) * (r - 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) this
    subst hw_eq
    obtain ⟨F₁, hstep1, hrest⟩ := weightedHuffmanSteps_cases_head hsteps
    have hstep1_orig := hstep1; rw [weightedHuffmanStep_def] at hstep1
    rcases hstep1 with ⟨cs₀, R₀, hcs₀, hF₀_perm, hmin₀, hF₁_perm⟩
    have hF₀_nn : ∀ x ∈ weightedLeafForest r c, 0 ≤ x.1 := fun x hx ↦ by
      rw [weightedLeafForest_def, List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩; exact hc a ha
    have hF₀_tw : ∀ x ∈ weightedLeafForest r c, x.1 = x.2.totalWeight := fun x hx ↦ by
      rw [weightedLeafForest_def, List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; simp
    have hF₀_iw : ((weightedLeafForest r c).map fun p ↦ p.2.internalWeights).sum = 0 := by
      have : ((weightedLeafForest r c).map fun p ↦ p.2.internalWeights) =
          List.replicate c.length 0 := by
        rw [weightedLeafForest_def, List.map_map]; simp [Function.comp_def]
      rw [this]; simp
    obtain ⟨ms, hms_len, hms_pair, hms_sum, _, _⟩ :=
      weightedHuffmanSteps_sorted_invariant (by omega) hF₀_nn hF₀_tw hsteps
    rw [hF₀_iw, add_zero, List.map_singleton, List.sum_singleton] at hms_sum
    have hWH_seq : W_H.weightSeq = ms :=
      (W_H.weightSeq_eq_sortReal_of_coe hms_sum).trans (sortReal_eq_self hms_pair)
    have hstep_ms : ∃ ω₁ : ℝ, ω₁ = (cs₀.map Prod.fst).sum ∧
        ω₁ ∈ W_S.internalWeights ∧ ∀ u ∈ W_S.internalWeights, ω₁ ≤ u := by
      have hmin_fst : ∀ x ∈ cs₀.map Prod.fst, ∀ y ∈ R₀.map Prod.fst, x ≤ y := by
        intro x hx y hy; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩; exact hmin₀ a ha b hb
      have hc_perm_split : c.Perm (cs₀.map Prod.fst ++ R₀.map Prod.fst) := by
        simpa [weightedLeafForest_map_fst] using hF₀_perm.map Prod.fst
      obtain ⟨F_1, hF1_steps, hF1_sum⟩ :=
        weightedHuffmanSteps_split_weightSeq (by omega) hc (k := 1) (by omega) hsteps
      have hF1_len : 0 < W_H.weightSeq.length := by rw [hWH_seq, hms_len]; omega
      set ω₁ := W_H.weightSeq[0]'hF1_len
      have hω₁_mem : ω₁ ∈ W_S.internalWeights := by
        rw [← W_S.weightSeq_coe, Multiset.mem_coe, hseq]; exact List.getElem_mem hF1_len
      have hω₁_min : ∀ u ∈ W_S.internalWeights, ω₁ ≤ u := fun u hu ↦ by
        rw [← W_S.weightSeq_coe, Multiset.mem_coe, hseq] at hu
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp W_H.weightSeq_sorted 0 j hF1_len hj hj0
      have htake1 : (W_H.weightSeq.take 1).sum = ω₁ := by
        cases hws : W_H.weightSeq with
        | nil => simp [hws] at hF1_len
        | cons a l => simp [ω₁, hws]
      have hcs₀_w_eq : ω₁ = (cs₀.map Prod.fst).sum := by
        rw [← htake1, hF1_sum]
        obtain ⟨G₁, hG1_step, hG1_zero⟩ := weightedHuffmanSteps_cases_head hF1_steps
        cases hG1_zero; rw [weightedHuffmanStep_def] at hG1_step
        rcases hG1_step with ⟨cs₁, R₁, hcs₁, hF₀_1, hmin₁, hG₁_perm⟩
        have hmin1_fst : ∀ x ∈ cs₁.map Prod.fst, ∀ y ∈ R₁.map Prod.fst, x ≤ y := by
          intro x hx y hy; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
          rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩; exact hmin₁ a ha b hb
        have hc_perm1 : c.Perm (cs₁.map Prod.fst ++ R₁.map Prod.fst) := by
          simpa [weightedLeafForest_map_fst] using hF₀_1.map Prod.fst
        have hsum_take : (cs₁.map Prod.fst).sum = (cs₀.map Prod.fst).sum := by
          have h1 := (take_eq_take_of_min_split_real hmin1_fst).1
          have h2 := (take_eq_take_of_min_split_real hmin_fst).1
          rw [← sortReal_eq_of_perm hc_perm1, List.length_map, hcs₁] at h1
          rw [← sortReal_eq_of_perm hc_perm_split, List.length_map, hcs₀] at h2
          simpa using congrArg List.sum (h1.symm.trans h2)
        have hw1 : (WeightedTopology.ofChildList (cs₁.map Prod.snd)
            (by simpa using hcs₁)).totalWeight = (cs₁.map Prod.fst).sum := by
          rw [WeightedTopology.totalWeight_ofChildList, List.map_map]
          exact congrArg List.sum (List.map_congr_left fun c' hc' ↦
            (hF₀_tw c' (hF₀_1.symm.subset (List.mem_append_left R₁ hc'))).symm)
        have hsum_R1 : (R₁.map fun p ↦ p.2.internalWeights.sum).sum = 0 :=
          List.sum_eq_zero fun y hy ↦ by
            rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
            have hq0 : q ∈ weightedLeafForest r c :=
              hF₀_1.symm.subset (List.mem_append_right cs₁ hq)
            rw [weightedLeafForest_def, List.mem_map] at hq0; rcases hq0 with ⟨a, _, rfl⟩; simp
        have hcs1_iw : (cs₁.map fun p ↦ p.2.internalWeights).sum = 0 := by
          have hz : ∀ q ∈ cs₁, q.2.internalWeights = 0 := fun q hq ↦ by
            have hq0 : q ∈ weightedLeafForest r c := hF₀_1.symm.subset (List.mem_append_left R₁ hq)
            rw [weightedLeafForest_def, List.mem_map] at hq0; rcases hq0 with ⟨a, _, rfl⟩; simp
          clear hsum_R1 hw1 hsum_take hF1_sum hG₁_perm hF₀_1 hmin₁ hc_perm1 hmin1_fst hcs₁
          induction cs₁ with | nil => simp | cons a l ihl =>
            simp only [List.map_cons, List.sum_cons, hz a List.mem_cons_self, zero_add]
            exact ihl fun q hq ↦ hz q (List.mem_cons_of_mem _ hq)
        rw [(hG₁_perm.map fun p : ℝ × WeightedTopology r ↦ p.2.internalWeights.sum).sum_eq,
          List.map_cons, List.sum_cons, hsum_R1, add_zero,
          WeightedTopology.internalWeights_ofChildList, hw1, List.map_map, Function.comp_def,
          hcs1_iw, Multiset.sum_cons, Multiset.sum_zero, add_zero, hsum_take]
      exact ⟨ω₁, hcs₀_w_eq, hω₁_mem, hω₁_min⟩
    rcases hstep_ms with ⟨ω₁, hω₁_cs, hω₁_mem, hω₁_min⟩
    induction W_S using WeightedTopology.ind_mk with | h t =>
      have ht_nn : ∀ x ∈ t.leafList, 0 ≤ x := fun x hx ↦
        hc x (Multiset.mem_coe.mp (by
          rw [WeightedTopology.leafWeights_mk] at hWS_lw
          exact hWS_lw ▸ (Multiset.mem_coe.mpr hx)))
      obtain ⟨t', b, B, hb_len, hB_oc, hb_sum, _, _, ht_leaf, hω_mem, _, ht_iw, hsubst⟩ :=
        substOne_of_collapse_broomstick hr t ht_nn (by simpa using hω₁_mem)
          (fun w hw ↦ hω₁_min w (by simpa using hw))
      let c_rest := t'.leafList.erase ω₁
      have hc_perm_b : c.Perm (b ++ c_rest) := by
        rw [WeightedTopology.leafWeights_mk] at hWS_lw
        exact (Multiset.coe_eq_coe.mp hWS_lw.symm).trans ht_leaf
      have hmin_fst : ∀ x ∈ cs₀.map Prod.fst, ∀ y ∈ R₀.map Prod.fst, x ≤ y := by
        intro x hx y hy; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hy with ⟨b', hb', rfl⟩; exact hmin₀ a ha b' hb'
      have hc_perm_cs : c.Perm (cs₀.map Prod.fst ++ R₀.map Prod.fst) := by
        simpa [weightedLeafForest_map_fst] using hF₀_perm.map Prod.fst
      obtain ⟨hb_perm, hR_perm⟩ :=
        perm_of_sublist_sum_eq_take_sortReal (by simpa [hcs₀] using hb_len)
          hc_perm_b hc_perm_cs hmin_fst (hb_sum.trans hω₁_cs)
      have hmin_b : ∀ x ∈ b, ∀ y ∈ c_rest, x ≤ y := fun x hx y hy ↦
        hmin_fst x (hb_perm.subset hx) y (hR_perm.subset hy)
      let c' := ω₁ :: c_rest
      have hc'_len : c'.length = w * (r - 1) + 1 := by
        have h1 := hc_perm_b.length_eq; rw [hlen, List.length_append, hb_len] at h1
        simp only [c', List.length_cons]
        have : w * (r - 1) + 1 + (r - 1) = (w + 1) * (r - 1) + 1 := by rw [Nat.succ_mul]; omega
        omega
      have hc'_nn : ∀ x ∈ c', 0 ≤ x := fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hxr
        · rw [← hb_sum]
          exact List.sum_nonneg fun y hy ↦ hc y (hc_perm_b.symm.subset (List.mem_append_left _ hy))
        · exact hc x (hc_perm_b.symm.subset (List.mem_append_right _ hxr))
      have hF₁_tw : ∀ p ∈ F₁, p.1 = p.2.totalWeight :=
        weightedHuffmanSteps_totalWeight hF₀_tw (.step (.refl _) hstep1_orig)
      have hc'_tw : ∀ p ∈ weightedLeafForest r c', p.1 = p.2.totalWeight := fun p hp ↦ by
        rw [weightedLeafForest_def, List.mem_map] at hp; rcases hp with ⟨a, _, rfl⟩; simp
      have hF₁_perm_c' : (F₁.map Prod.fst).Perm ((weightedLeafForest r c').map Prod.fst) := by
        rw [weightedLeafForest_map_fst]; refine (hF₁_perm.map Prod.fst).trans ?_
        simp only [List.map_cons, ← hω₁_cs]; exact hR_perm.symm.cons ω₁
      obtain ⟨F_end, ms', hrest', hF_end_perm, hms_1, hms_2⟩ :=
        weightedHuffmanSteps_of_map_fst_perm hrest hF₁_tw hc'_tw hF₁_perm_c'
      obtain ⟨⟨wt', W_H''⟩, rfl⟩ :=
        List.length_eq_one_iff.mp (by simpa using hF_end_perm.length_eq.symm)
      have hwt' : wt' = c'.sum := by
        have hs := weightedHuffmanSteps_sum hrest'; simpa [weightedLeafForest_map_fst] using hs
      subst hwt'
      have hWH''_tree : IsWeightedHTree r c' W_H'' :=
        (isWeightedHTree_def _ _ _).mpr ⟨by simp [c'], w, hrest'⟩
      let W' := WeightedTopology.mk t'
      have hW'_lw : W'.leafWeights = (c' : Multiset ℝ) := by
        rw [WeightedTopology.leafWeights_mk]
        exact Multiset.coe_eq_coe.mpr (List.perm_cons_erase hω_mem)
      have hF₁_iw : (F₁.map fun p ↦ p.2.internalWeights).sum = {ω₁} := by
        have hz_R₀ : ∀ q ∈ R₀, q.2.internalWeights = 0 := fun q hq ↦ by
          have hq0 : q ∈ weightedLeafForest r c :=
            hF₀_perm.symm.subset (List.mem_append_right cs₀ hq)
          rw [weightedLeafForest_def, List.mem_map] at hq0; rcases hq0 with ⟨a, _, rfl⟩; simp
        have hz_cs₀ : ∀ q ∈ cs₀, q.2.internalWeights = 0 := fun q hq ↦ by
          have hq0 : q ∈ weightedLeafForest r c := hF₀_perm.symm.subset (List.mem_append_left R₀ hq)
          rw [weightedLeafForest_def, List.mem_map] at hq0; rcases hq0 with ⟨a, _, rfl⟩; simp
        have hsum_R0 : (R₀.map fun p ↦ p.2.internalWeights).sum = 0 :=
          List.sum_eq_zero fun y hy ↦ by
            rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩; exact hz_R₀ q hq
        have hsum_cs0 : (cs₀.map fun p ↦ p.2.internalWeights).sum = 0 :=
          List.sum_eq_zero fun y hy ↦ by
            rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩; exact hz_cs₀ q hq
        have hw₀ : (WeightedTopology.ofChildList (cs₀.map Prod.snd)
            (by simpa using hcs₀)).totalWeight = ω₁ := by
          rw [WeightedTopology.totalWeight_ofChildList, List.map_map, hω₁_cs]
          exact congrArg List.sum (List.map_congr_left fun c' hc' ↦
            (hF₀_tw c' (hF₀_perm.symm.subset (List.mem_append_left R₀ hc'))).symm)
        rw [(hF₁_perm.map fun p : ℝ × WeightedTopology r ↦ p.2.internalWeights).sum_eq,
          List.map_cons, List.sum_cons, hsum_R0, add_zero,
          WeightedTopology.internalWeights_ofChildList, hw₀, List.map_map, Function.comp_def,
          hsum_cs0]
        rfl
      have hc'_iw0 : ((weightedLeafForest r c').map fun p ↦ p.2.internalWeights).sum = 0 := by
        have : ((weightedLeafForest r c').map fun p ↦ p.2.internalWeights) =
            List.replicate c'.length 0 := by
          rw [weightedLeafForest_def, List.map_map]; simp [Function.comp_def]
        rw [this]; simp
      have hWH_iw_eq : W_H.internalWeights = ω₁ ::ₘ W_H''.internalWeights := by
        simp only [List.map_singleton, List.sum_singleton] at hms_1 hms_2
        rw [hF₁_iw] at hms_1; rw [hc'_iw0, add_zero] at hms_2
        rw [← hms_1, hms_2, Multiset.add_comm, ← Multiset.singleton_add]
      have hW'_iw : W'.internalWeights = W_H''.internalWeights := by
        have hiw_eq : (WeightedTopology.mk t).internalWeights = W_H.internalWeights := by
          have ht_eq : (WeightedTopology.mk t).weightSeq = W_H.weightSeq := hseq
          rw [← WeightedTopology.weightSeq_coe (WeightedTopology.mk t), ht_eq,
            WeightedTopology.weightSeq_coe]
        have hiw_t : (WeightedTopology.mk t).internalWeights = ω₁ ::ₘ W'.internalWeights := by
          simpa [W'] using ht_iw
        rw [hiw_t, hWH_iw_eq] at hiw_eq; exact (Multiset.cons_inj_right ω₁).mp hiw_eq
      have hW'_seq : W'.weightSeq = W_H''.weightSeq := by
        have hp : W'.weightSeq.Perm W_H''.weightSeq := by
          rw [← Multiset.coe_eq_coe, W'.weightSeq_coe, W_H''.weightSeq_coe, hW'_iw]
        exact hp.eq_of_pairwise' W'.weightSeq_sorted W_H''.weightSeq_sorted
      obtain ⟨_, w'', hW'_steps⟩ := (isWeightedHTree_def _ _ _).mp
        (ih c' W' W_H'' hc'_len hc'_nn hW'_lw hWH''_tree hW'_seq)
      have hw''_eq : w'' = w := by
        have hl := weightedHuffmanSteps_length (by omega : 1 ≤ r) hW'_steps
        rw [List.length_singleton, weightedLeafForest_length, hc'_len] at hl
        have : w'' * (r - 1) = w * (r - 1) := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) this
      subst hw''_eq
      have hsum_eq : c'.sum = c.sum := by
        have h1 := hc_perm_b.sum_eq; rw [List.sum_append, hb_sum] at h1; exact h1.symm
      rw [hsum_eq] at hW'_steps
      obtain ⟨H₀, hH₀_sub, hH₀_steps⟩ := weightedHuffmanSteps_substOne hW'_steps (.head hsubst)
      have hH₀_perm : H₀.Perm ((ω₁, B) :: weightedLeafForest r c_rest) := by
        rcases substOneList_leafForest_elim hH₀_sub with ⟨_, hp⟩ | ⟨c'', hc'', hp⟩
        · exact hp
        · refine hp.trans (List.Perm.cons (ω₁, B) ?_)
          simpa [weightedLeafForest_def] using (hc''.symm.map fun x ↦ (x, WeightedTopology.leaf x))
      obtain ⟨C', hC'_steps, hC'_perm⟩ :=
        weightedHuffmanSteps_perm_left hH₀_perm.symm hH₀_steps
      obtain rfl : C' = [(c.sum, WeightedTopology.mk t)] := List.perm_singleton.mp hC'_perm
      have hstep0 : WeightedHuffmanStep r (weightedLeafForest r c)
          ((ω₁, B) :: weightedLeafForest r c_rest) := (weightedHuffmanStep_def _ _ _).mpr (by
        refine ⟨b.map fun x ↦ (x, WeightedTopology.leaf x),
          c_rest.map fun x ↦ (x, WeightedTopology.leaf x), by simpa using hb_len, ?_, ?_, ?_⟩
        · simpa [weightedLeafForest_def, List.map_append] using
            hc_perm_b.map fun x ↦ (x, WeightedTopology.leaf x)
        · intro x hx y hy
          rw [List.mem_map] at hx hy; rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨d, hd, rfl⟩
          exact hmin_b a ha d hd
        · simp only [List.map_map, Function.comp_def, List.map_id', weightedLeafForest_def]
          rw [hb_sum, ← hB_oc])
      exact (isWeightedHTree_def _ _ _).mpr ⟨by rw [← List.length_pos_iff_ne_nil, hlen]; omega,
        1 + w'', weightedHuffmanSteps_trans (.step (.refl _) hstep0) hC'_steps⟩

/-- Backward direction of Glassey–Karp Lemma 1 (`\label{lemma:hu_majorization}`): if `W_S` has
leaf weight multiset `c` (`c.length = w * (r - 1) + 1`, nonnegative weights) and `ω(W_T) ≺^w ω(W_S)`
for every weighted $r$-furcating topology `W_T` on `c`, then `IsWeightedHTree r c W_S`. -/
theorem weighted_hu_majorization_backward {r w : ℕ} {c : List ℝ} {W_S : WeightedTopology r}
    (hr : 2 ≤ r) (hlen : c.length = w * (r - 1) + 1) (hc : ∀ x ∈ c, 0 ≤ x)
    (hS_lw : W_S.leafWeights = (c : Multiset ℝ))
    (hmaj : ∀ W_T : WeightedTopology r,
      W_T.leafWeights = (c : Multiset ℝ) → ListWeakSupermajorizedBy W_T.weightSeq W_S.weightSeq) :
    IsWeightedHTree r c W_S := by
  obtain ⟨W_H, hW_H⟩ := exists_weightedHTree hr hlen
  have h1 := hmaj W_H hW_H.leafWeights_eq
  have h2 := weighted_hu_majorization_forward hr hc hW_H hS_lw
  have hseq : W_S.weightSeq = W_H.weightSeq :=
    eq_of_listWeakSupermajorizedBy_both W_S.weightSeq_sorted W_H.weightSeq_sorted h2 h1
  exact isWeightedHTree_of_weightSeq_eq hr c W_S W_H hlen hc hS_lw hW_H hseq

/-- Glassey–Karp Lemma 1 (`\label{lemma:hu_majorization}`, real-weighted topology version):
for `r ≥ 2`, `c : List ℝ` of length `w * (r - 1) + 1` with nonnegative entries, and `W_S` having
leaf weight multiset `(c : Multiset ℝ)`, `IsWeightedHTree r c W_S` holds if and only if
`ListWeakSupermajorizedBy W_T.weightSeq W_S.weightSeq` for every `W_T` with
`W_T.leafWeights = (c : Multiset ℝ)`. -/
theorem weighted_hu_majorization {r w : ℕ} {c : List ℝ} {W_S : WeightedTopology r}
    (hr : 2 ≤ r) (hlen : c.length = w * (r - 1) + 1) (hc : ∀ x ∈ c, 0 ≤ x)
    (hS_lw : W_S.leafWeights = (c : Multiset ℝ)) :
    IsWeightedHTree r c W_S ↔
      ∀ W_T : WeightedTopology r,
        W_T.leafWeights = (c : Multiset ℝ) → ListWeakSupermajorizedBy W_T.weightSeq W_S.weightSeq :=
  ⟨fun hS _ hT ↦ weighted_hu_majorization_forward hr hc hS hT,
    weighted_hu_majorization_backward hr hlen hc hS_lw⟩

/-- Glassey–Karp Lemma 1 (`\label{lemma:hu_majorization}`, unlabeled-topology version on general
real weights `c`): an unlabeled topology `S` with `S.leafCount = c.length` is a real-weight
$H$-tree associated with `c` if and only if there is a weight assignment `W_S` on `S` with leaf
weights `(c : Multiset ℝ)` whose weight sequence weakly supermajorizes `ω(W_T)` for every `W_T`
with leaf weights `(c : Multiset ℝ)`. -/
theorem hu_majorization {r w : ℕ} {c : List ℝ} {S : UnlabeledTopology r}
    (hr : 2 ≤ r) (hlen : c.length = w * (r - 1) + 1) (hc : ∀ x ∈ c, 0 ≤ x) :
    IsHTreeReal r c S ↔
      ∃ W_S : WeightedTopology r, W_S.shape = S ∧ W_S.leafWeights = (c : Multiset ℝ) ∧
        ∀ W_T : WeightedTopology r,
          W_T.leafWeights = (c : Multiset ℝ) →
            ListWeakSupermajorizedBy W_T.weightSeq W_S.weightSeq := by
  rw [isHTreeReal_def]
  constructor
  · rintro ⟨W_S, hshape, hWS⟩
    exact ⟨W_S, hshape, hWS.leafWeights_eq,
      fun _ hT ↦ weighted_hu_majorization_forward hr hc hWS hT⟩
  · rintro ⟨W_S, hshape, hlw, hmaj⟩
    exact ⟨W_S, hshape, weighted_hu_majorization_backward hr hlen hc hlw hmaj⟩

/-- Glassey–Karp Lemma 1 (`\label{lemma:hu_majorization}`, uniform-weight specialization on
`UnlabeledTopology.weightSeq`): for `r ≥ 2`, `n = w * (r - 1) + 1`, and an unlabeled topology `S`
with `S.leafCount = n`, `S` is a uniform-weight $H$-tree (`IsHTree r (List.replicate n 1) S`) if
and only if `ListWeakSupermajorizedBy T.weightSeq S.weightSeq` for every `T : UnlabeledTopology r`
with `T.leafCount = n`. -/
theorem hu_majorization_uniform {r w : ℕ} {S : UnlabeledTopology r}
    (hr : 2 ≤ r) (hS : S.leafCount = w * (r - 1) + 1) :
    IsHTree r (List.replicate (w * (r - 1) + 1) 1) S ↔
      ∀ T : UnlabeledTopology r, T.leafCount = w * (r - 1) + 1 →
        ListWeakSupermajorizedBy T.weightSeq S.weightSeq := by
  set n := w * (r - 1) + 1
  have hrep_cast : ((List.replicate n 1 : List ℕ).map (Nat.cast : ℕ → ℝ)) = List.replicate n 1 := by
    simp
  have hc_nn : ∀ x ∈ (List.replicate n (1 : ℝ)), 0 ≤ x := fun x hx ↦ by
    obtain rfl := List.eq_of_mem_replicate hx; norm_num
  have hcoe_rep : ((List.replicate n (1 : ℝ) : List ℝ) : Multiset ℝ) =
      Multiset.replicate n (1 : ℝ) := Multiset.coe_replicate n 1
  rw [isHTree_iff_isHTreeReal, isHTreeReal_def, hrep_cast]
  constructor
  · rintro ⟨W_S, rfl, hWS⟩ T hT
    have hWS_eq : W_S.weightSeq = W_S.shape.weightSeq :=
      WeightedTopology.weightSeq_eq_of_leafWeights
        (by rw [hS, ← hcoe_rep]; exact hWS.leafWeights_eq) rfl
    have hT_lw : T.toUnitWeighted.leafWeights = ((List.replicate n (1 : ℝ)) : Multiset ℝ) := by
      rw [T.toUnitWeighted_leafWeights, hT, hcoe_rep]
    simpa [hWS_eq, T.toUnitWeighted_weightSeq] using
      weighted_hu_majorization_forward hr hc_nn hWS hT_lw
  · intro hmaj
    refine ⟨S.toUnitWeighted, S.toUnitWeighted_shape, ?_⟩
    refine weighted_hu_majorization_backward hr (List.length_replicate) hc_nn
      (by rw [S.toUnitWeighted_leafWeights, hS, hcoe_rep]) ?_
    intro W_T hWT_lw
    have hWT_len : W_T.shape.leafCount = n := by
      rw [← W_T.card_leafWeights, hWT_lw, Multiset.coe_card, List.length_replicate]
    have hWT_eq : W_T.weightSeq = W_T.shape.weightSeq :=
      WeightedTopology.weightSeq_eq_of_leafWeights (by rw [hWT_len, ← hcoe_rep]; exact hWT_lw) rfl
    rw [hWT_eq, S.toUnitWeighted_weightSeq]
    exact hmaj W_T.shape hWT_len

/-- Variant of `hu_majorization_uniform` allowing arbitrary `n` satisfying `n = w * (r - 1) + 1`. -/
theorem hu_majorization_uniform_of_eq {r w n : ℕ} {S : UnlabeledTopology r}
    (hr : 2 ≤ r) (hn : n = w * (r - 1) + 1) (hS : S.leafCount = n) :
    IsHTree r (List.replicate n 1) S ↔
      ∀ T : UnlabeledTopology r, T.leafCount = n →
        ListWeakSupermajorizedBy T.weightSeq S.weightSeq := by
  subst hn; exact hu_majorization_uniform hr hS

/-- Internal-leaf-count form of `hu_majorization_uniform`, matching `sum_log_sub_one_lt_of_\
listWeakSupermajorizedBy` directly via `(U.internalLeafCounts.sort (· ≤ ·)).map Nat.cast`. -/
theorem hu_majorization_uniform_counts {r w : ℕ} {S : UnlabeledTopology r}
    (hr : 2 ≤ r) (hS : S.leafCount = w * (r - 1) + 1) :
    IsHTree r (List.replicate (w * (r - 1) + 1) 1) S ↔
      ∀ T : UnlabeledTopology r, T.leafCount = w * (r - 1) + 1 →
        ListWeakSupermajorizedBy ((T.internalLeafCounts.sort (· ≤ ·)).map Nat.cast)
          ((S.internalLeafCounts.sort (· ≤ ·)).map Nat.cast) := by
  simpa only [UnlabeledTopology.weightSeq_def] using hu_majorization_uniform hr hS

/-! ### 4. Witnesses for Figures 1 and 2 (`\label{fig:Huff_construct}`,
`\label{fig:distinct_trees_same_weight}`) -/

/-- Figure 1 (`\label{fig:Huff_construct}`, `appendix_paper.tex:215–221`): for `r = 2` and weight
vector `σ = [5, 6, 7, 8]`, `mergeIter 2 1 σ = [7, 8, 11]`, `mergeIter 2 2 σ = [11, 15]`,
`mergeIter 2 3 σ = [26]`, the tree `((5, 6)₁₁, (7, 8)₁₅)₂₆` satisfies `IsHTree 2 σ` (and
`IsWeightedHTree 2`), and its weight sequence is `[11, 15, 26]`. -/
theorem fig1_huffman_witness :
    let σ : List ℕ := [5, 6, 7, 8]
    let ulPair : UnlabeledTopology 2 → UnlabeledTopology 2 → UnlabeledTopology 2 :=
      fun a b ↦ UnlabeledTopology.ofChildList [a, b] rfl
    let wtPair : WeightedTopology 2 → WeightedTopology 2 → WeightedTopology 2 :=
      fun a b ↦ WeightedTopology.ofChildList [a, b] rfl
    let S : UnlabeledTopology 2 :=
      ulPair (ulPair UnlabeledTopology.leaf UnlabeledTopology.leaf)
        (ulPair UnlabeledTopology.leaf UnlabeledTopology.leaf)
    let W : WeightedTopology 2 :=
      wtPair (wtPair (WeightedTopology.leaf 5) (WeightedTopology.leaf 6))
        (wtPair (WeightedTopology.leaf 7) (WeightedTopology.leaf 8))
    mergeIter 2 1 σ = [7, 8, 11] ∧
    mergeIter 2 2 σ = [11, 15] ∧
    mergeIter 2 3 σ = [26] ∧
    IsHTree 2 σ S ∧
    IsWeightedHTree 2 (σ.map Nat.cast) W ∧
    W.shape = S ∧
    W.weightSeq = [11, 15, 26] := by
  intro σ ulPair wtPair S W
  have hm1 : mergeIter 2 1 σ = [7, 8, 11] := by decide
  have hm2 : mergeIter 2 2 σ = [11, 15] := by decide
  have hm3 : mergeIter 2 3 σ = [26] := by decide
  let l5 : ℕ × UnlabeledTopology 2 := (5, UnlabeledTopology.leaf)
  let l6 : ℕ × UnlabeledTopology 2 := (6, UnlabeledTopology.leaf)
  let l7 : ℕ × UnlabeledTopology 2 := (7, UnlabeledTopology.leaf)
  let l8 : ℕ × UnlabeledTopology 2 := (8, UnlabeledTopology.leaf)
  let u11 := ulPair UnlabeledTopology.leaf UnlabeledTopology.leaf
  let u15 := ulPair UnlabeledTopology.leaf UnlabeledTopology.leaf
  have hs1 : HuffmanStep 2 (leafForest 2 σ) [(11, u11), l7, l8] :=
    ⟨[l5, l6], [l7, l8], rfl, .refl _, by
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num, .refl _⟩
  have hs2 : HuffmanStep 2 [(11, u11), l7, l8] [(15, u15), (11, u11)] :=
    ⟨[l7, l8], [(11, u11)], rfl,
      show [(11, u11), l7, l8].Perm [l7, l8, (11, u11)] from
        (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)), by
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num, .refl _⟩
  have hs3 : HuffmanStep 2 [(15, u15), (11, u11)] [(26, S)] :=
    ⟨[(11, u11), (15, u15)], [], rfl, List.Perm.swap _ _ _,
      fun _ _ _ hy ↦ absurd hy List.not_mem_nil, by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rfl⟩
  have hS : IsHTree 2 σ S := ⟨by decide, 3, .step (.step (.step (.refl _) hs1) hs2) hs3⟩
  have hW_shape : W.shape = S := by simp [W, wtPair, S, ulPair]
  have hW_iw : W.internalWeights = ([(11 : ℝ), 15, 26] : Multiset ℝ) := by
    simp only [W, wtPair, WeightedTopology.internalWeights_ofChildList,
      WeightedTopology.totalWeight_ofChildList, WeightedTopology.totalWeight_leaf,
      WeightedTopology.internalWeights_leaf, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    norm_num
    change (26 ::ₘ (11 ::ₘ (15 ::ₘ (0 : Multiset ℝ)))) = 11 ::ₘ 15 ::ₘ {26}
    rw [Multiset.cons_swap 26 11, Multiset.cons_swap 26 15]; rfl
  have hW_seq : W.weightSeq = [11, 15, 26] :=
    (W.weightSeq_eq_sortReal_of_coe hW_iw.symm).trans
      (sortReal_eq_self (by simp; norm_num))
  let w5 : ℝ × WeightedTopology 2 := ((5 : ℝ), WeightedTopology.leaf (5 : ℝ))
  let w6 : ℝ × WeightedTopology 2 := ((6 : ℝ), WeightedTopology.leaf (6 : ℝ))
  let w7 : ℝ × WeightedTopology 2 := ((7 : ℝ), WeightedTopology.leaf (7 : ℝ))
  let w8 : ℝ × WeightedTopology 2 := ((8 : ℝ), WeightedTopology.leaf (8 : ℝ))
  let wt11 := wtPair (WeightedTopology.leaf 5) (WeightedTopology.leaf 6)
  let wt15 := wtPair (WeightedTopology.leaf 7) (WeightedTopology.leaf 8)
  have hws1 : WeightedHuffmanStep 2 (weightedLeafForest 2 (σ.map Nat.cast))
      [(11, wt11), w7, w8] := (weightedHuffmanStep_def _ _ _).mpr
    ⟨[w5, w6], [w7, w8], rfl, by simp [σ, weightedLeafForest_def, w5, w6, w7, w8], by
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num, by
      simp [wt11, wtPair, w5, w6]; norm_num⟩
  have hws2 : WeightedHuffmanStep 2 [(11, wt11), w7, w8] [(15, wt15), (11, wt11)] :=
    (weightedHuffmanStep_def _ _ _).mpr ⟨[w7, w8], [(11, wt11)], rfl,
      show [(11, wt11), w7, w8].Perm [w7, w8, (11, wt11)] from
        (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)), by
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num, by
      simp [wt15, wtPair, w7, w8]; norm_num⟩
  have hws3 : WeightedHuffmanStep 2 [(15, wt15), (11, wt11)] [((σ.map Nat.cast).sum, W)] :=
    (weightedHuffmanStep_def _ _ _).mpr ⟨[(11, wt11), (15, wt15)], [], rfl, List.Perm.swap _ _ _,
      fun _ _ _ hy ↦ absurd hy List.not_mem_nil, by
      simp [σ, W, wtPair, wt11, wt15]; norm_num⟩
  exact ⟨hm1, hm2, hm3, hS,
    (isWeightedHTree_def _ _ _).mpr
      ⟨by simp [σ], 3, .step (.step (.step (.refl _) hws1) hws2) hws3⟩,
    hW_shape, hW_seq⟩

/-- Figure 2 (`\label{fig:distinct_trees_same_weight}`, `appendix_paper.tex:229–235`): for `r = 3`
and weight vector `σ = [1, 1, 1, 1, 1, 3, 4]`, `mergeIter 3 1 σ = [1, 1, 3, 3, 4]`,
`mergeIter 3 2 σ = [3, 4, 5]`, `mergeIter 3 3 σ = [12]`, and there exist two distinct unlabeled
topologies `T4a ≠ T4b` that are both `IsHTree 3 σ` and whose corresponding weighted trees `W4a, W4b`
share the identical weight sequence `[3, 5, 12]`. -/
theorem fig2_distinct_htrees_witness :
    let σ : List ℕ := [1, 1, 1, 1, 1, 3, 4]
    let ulTriple : UnlabeledTopology 3 → UnlabeledTopology 3 → UnlabeledTopology 3 →
        UnlabeledTopology 3 := fun a b c ↦ UnlabeledTopology.ofChildList [a, b, c] rfl
    let wtTriple : WeightedTopology 3 → WeightedTopology 3 → WeightedTopology 3 →
        WeightedTopology 3 := fun a b c ↦ WeightedTopology.ofChildList [a, b, c] rfl
    let u3 : UnlabeledTopology 3 := ulTriple UnlabeledTopology.leaf UnlabeledTopology.leaf
      UnlabeledTopology.leaf
    let u5a : UnlabeledTopology 3 := ulTriple UnlabeledTopology.leaf UnlabeledTopology.leaf
      UnlabeledTopology.leaf
    let u5b : UnlabeledTopology 3 := ulTriple u3 UnlabeledTopology.leaf UnlabeledTopology.leaf
    let T4a : UnlabeledTopology 3 := ulTriple u3 u5a UnlabeledTopology.leaf
    let T4b : UnlabeledTopology 3 := ulTriple u5b UnlabeledTopology.leaf UnlabeledTopology.leaf
    let w3 : WeightedTopology 3 := wtTriple (WeightedTopology.leaf 1) (WeightedTopology.leaf 1)
      (WeightedTopology.leaf 1)
    let W4a : WeightedTopology 3 := wtTriple w3
      (wtTriple (WeightedTopology.leaf 1) (WeightedTopology.leaf 1) (WeightedTopology.leaf 3))
      (WeightedTopology.leaf 4)
    let W4b : WeightedTopology 3 := wtTriple
      (wtTriple w3 (WeightedTopology.leaf 1) (WeightedTopology.leaf 1))
      (WeightedTopology.leaf 3) (WeightedTopology.leaf 4)
    mergeIter 3 1 σ = [1, 1, 3, 3, 4] ∧
    mergeIter 3 2 σ = [3, 4, 5] ∧
    mergeIter 3 3 σ = [12] ∧
    T4a ≠ T4b ∧
    IsHTree 3 σ T4a ∧
    IsHTree 3 σ T4b ∧
    W4a.shape = T4a ∧
    W4b.shape = T4b ∧
    IsWeightedHTree 3 (σ.map Nat.cast) W4a ∧
    IsWeightedHTree 3 (σ.map Nat.cast) W4b ∧
    W4a.weightSeq = [3, 5, 12] ∧
    W4b.weightSeq = [3, 5, 12] := by
  intro σ ulTriple wtTriple u3 u5a u5b T4a T4b w3 W4a W4b
  have hm1 : mergeIter 3 1 σ = [1, 1, 3, 3, 4] := by decide
  have hm2 : mergeIter 3 2 σ = [3, 4, 5] := by decide
  have hm3 : mergeIter 3 3 σ = [12] := by decide
  have hne : T4a ≠ T4b := by
    intro heq
    change UnlabeledTopology.node _ = UnlabeledTopology.node _ at heq
    obtain ⟨p, hp⟩ := UnlabeledTopology.node_eq_node_iff.mp heq
    have hc := congrArg UnlabeledTopology.internalCount (hp (p.symm 0))
    have h2 : u5b.internalCount = 2 := by simp [u5b, u3, ulTriple]
    have hlt : (p.symm 0).1 < 3 := (p.symm 0).isLt
    rcases (by omega : (p.symm 0).1 = 0 ∨ (p.symm 0).1 = 1 ∨ (p.symm 0).1 = 2) with h | h | h <;>
      simp [h, u3, u5a, u5b, ulTriple] at hc
  let l1 : ℕ × UnlabeledTopology 3 := (1, UnlabeledTopology.leaf)
  let l3 : ℕ × UnlabeledTopology 3 := (3, UnlabeledTopology.leaf)
  let l4 : ℕ × UnlabeledTopology 3 := (4, UnlabeledTopology.leaf)
  have hs1 : HuffmanStep 3 (leafForest 3 σ) [(3, u3), l1, l1, l3, l4] :=
    ⟨[l1, l1, l1], [l1, l1, l3, l4], rfl, .refl _, by
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> norm_num,
      .refl _⟩
  have hs2a : HuffmanStep 3 [(3, u3), l1, l1, l3, l4] [(5, u5a), (3, u3), l4] :=
    ⟨[l1, l1, l3], [(3, u3), l4], rfl, by
      change [(3, u3), l1, l1, l3, l4].Perm [l1, l1, l3, (3, u3), l4]
      exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ ((List.Perm.swap _ _ _).trans
        (List.Perm.cons _ (List.Perm.swap _ _ _)))), by
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num, .refl _⟩
  have hs3a : HuffmanStep 3 [(5, u5a), (3, u3), l4] [(12, T4a)] :=
    ⟨[(3, u3), (5, u5a), l4], [], rfl, List.Perm.swap _ _ _,
      fun _ _ _ hy ↦ absurd hy List.not_mem_nil, by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rfl⟩
  have hs2b : HuffmanStep 3 [(3, u3), l1, l1, l3, l4] [(5, u5b), l3, l4] :=
    ⟨[(3, u3), l1, l1], [l3, l4], rfl, .refl _, by
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num, .refl _⟩
  have hs3b : HuffmanStep 3 [(5, u5b), l3, l4] [(12, T4b)] :=
    ⟨[(5, u5b), l3, l4], [], rfl, .refl _, fun _ _ _ hy ↦ absurd hy List.not_mem_nil, by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rfl⟩
  have hTa : IsHTree 3 σ T4a := ⟨by decide, 3, .step (.step (.step (.refl _) hs1) hs2a) hs3a⟩
  have hTb : IsHTree 3 σ T4b := ⟨by decide, 3, .step (.step (.step (.refl _) hs1) hs2b) hs3b⟩
  have hWa_shape : W4a.shape = T4a := by simp [W4a, w3, wtTriple, T4a, u3, u5a, ulTriple]
  have hWb_shape : W4b.shape = T4b := by simp [W4b, w3, wtTriple, T4b, u5b, u3, ulTriple]
  let w1 : ℝ × WeightedTopology 3 := ((1 : ℝ), WeightedTopology.leaf (1 : ℝ))
  let w3p : ℝ × WeightedTopology 3 := ((3 : ℝ), WeightedTopology.leaf (3 : ℝ))
  let w4 : ℝ × WeightedTopology 3 := ((4 : ℝ), WeightedTopology.leaf (4 : ℝ))
  let wt5a := wtTriple (WeightedTopology.leaf 1) (WeightedTopology.leaf 1)
    (WeightedTopology.leaf 3)
  let wt5b := wtTriple w3 (WeightedTopology.leaf 1) (WeightedTopology.leaf 1)
  have hws1 : WeightedHuffmanStep 3 (weightedLeafForest 3 (σ.map Nat.cast))
      [(3, w3), w1, w1, w3p, w4] := (weightedHuffmanStep_def _ _ _).mpr
    ⟨[w1, w1, w1], [w1, w1, w3p, w4], rfl, by
      simp [σ, weightedLeafForest_def, w1, w3p, w4], by
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> norm_num, by
      simp [w3, wtTriple, w1]; norm_num⟩
  have hws2a : WeightedHuffmanStep 3 [(3, w3), w1, w1, w3p, w4]
      [(5, wt5a), (3, w3), w4] := (weightedHuffmanStep_def _ _ _).mpr
    ⟨[w1, w1, w3p], [(3, w3), w4], rfl, by
      refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_)
      refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_)
      exact List.Perm.swap _ _ _, by
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num, by
      simp [wt5a, wtTriple, w1, w3p]; norm_num⟩
  have hws3a : WeightedHuffmanStep 3 [(5, wt5a), (3, w3), w4] [((σ.map Nat.cast).sum, W4a)] :=
    (weightedHuffmanStep_def _ _ _).mpr ⟨[(3, w3), (5, wt5a), w4], [], rfl, List.Perm.swap _ _ _,
      fun _ _ _ hy ↦ absurd hy List.not_mem_nil, by
      simp [σ, W4a, wtTriple, wt5a, w3, w4]; norm_num⟩
  have hws2b : WeightedHuffmanStep 3 [(3, w3), w1, w1, w3p, w4] [(5, wt5b), w3p, w4] :=
    (weightedHuffmanStep_def _ _ _).mpr ⟨[(3, w3), w1, w1], [w3p, w4], rfl, .refl _, by
      intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num, by
      simp [wt5b, wtTriple, w3, w1]; norm_num⟩
  have hws3b : WeightedHuffmanStep 3 [(5, wt5b), w3p, w4] [((σ.map Nat.cast).sum, W4b)] :=
    (weightedHuffmanStep_def _ _ _).mpr
      ⟨[(5, wt5b), w3p, w4], [], rfl, .refl _, fun _ _ _ hy ↦ absurd hy List.not_mem_nil, by
      simp [σ, W4b, wtTriple, wt5b, w3p, w4]; norm_num⟩
  have hWa_iw : W4a.internalWeights = ([(3 : ℝ), 5, 12] : Multiset ℝ) := by
    simp only [W4a, w3, wtTriple, WeightedTopology.internalWeights_ofChildList,
      WeightedTopology.totalWeight_ofChildList, WeightedTopology.totalWeight_leaf,
      WeightedTopology.internalWeights_leaf, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    norm_num
    rw [Multiset.cons_swap (12 : ℝ) 3 {5}]
    exact congrArg ((3 : ℝ) ::ₘ ·) (Multiset.cons_swap (12 : ℝ) 5 0)
  have hWb_iw : W4b.internalWeights = ([(3 : ℝ), 5, 12] : Multiset ℝ) := by
    simp only [W4b, w3, wtTriple, WeightedTopology.internalWeights_ofChildList,
      WeightedTopology.totalWeight_ofChildList, WeightedTopology.totalWeight_leaf,
      WeightedTopology.internalWeights_leaf, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    norm_num
    refine (congrArg ((12 : ℝ) ::ₘ ·) (Multiset.cons_swap (5 : ℝ) 3 0)).trans ?_
    rw [Multiset.cons_swap (12 : ℝ) 3 (5 ::ₘ 0)]
    exact congrArg ((3 : ℝ) ::ₘ ·) (Multiset.cons_swap (12 : ℝ) 5 0)
  have hWa_seq : W4a.weightSeq = [3, 5, 12] :=
    (W4a.weightSeq_eq_sortReal_of_coe hWa_iw.symm).trans
      (sortReal_eq_self (by simp; norm_num))
  have hWb_seq : W4b.weightSeq = [3, 5, 12] :=
    (W4b.weightSeq_eq_sortReal_of_coe hWb_iw.symm).trans
      (sortReal_eq_self (by simp; norm_num))
  exact ⟨hm1, hm2, hm3, hne, hTa, hTb, hWa_shape, hWb_shape,
    (isWeightedHTree_def _ _ _).mpr
      ⟨by simp [σ], 3, .step (.step (.step (.refl _) hws1) hws2a) hws3a⟩,
    (isWeightedHTree_def _ _ _).mpr
      ⟨by simp [σ], 3, .step (.step (.step (.refl _) hws1) hws2b) hws3b⟩,
    hWa_seq, hWb_seq⟩

end Papers.arxiv_2602_07426
