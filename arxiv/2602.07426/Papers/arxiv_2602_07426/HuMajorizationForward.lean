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
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward Direction of Glassey–Karp Majorization

This module formalizes the forward direction (`ω(T) ≺^w ω(S)`) of Lemma 18 (Glassey–Karp
Lemma 1, `\label{lemma:hu_majorization}`) of Emily H. Dickey and Noah A. Rosenberg,
*"Maximally probable tree topologies with $r$-furcation"* (`arXiv:2602.07426`), in Lean with
standard axioms.

## Main declarations

- `PlanarLabeledTree.leafDepths`, `PlanarLabeledTree.weightedPathLength`,
  `PlanarLabeledTree.weightedPathLength_eq_internalWeights_sum`.
- `weighted_hu_majorization_forward`: every weighted $r$-furcating topology `W_T` with leaf
  weights `c` has `ListWeakSupermajorizedBy W_T.weightSeq W_S.weightSeq` for any weighted
  $H$-tree `W_S`.

## Source correspondence

- `appendix_paper.tex`:
  - Section 6 (`\label{lemma:hu_majorization}`, forward direction):
    `weighted_hu_majorization_forward`.

-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2602_07426
/-! ### 3. Glassey–Karp Majorization Lemma (Lemma 18 / `\label{lemma:hu_majorization}`) -/

namespace PlanarLabeledTree
variable {r : ℕ}

/-- Depth-weighted list of `(depth, weight)` pairs for the leaves of a planar real-weighted tree. -/
def leafDepths (d : ℕ := 0) : PlanarLabeledTree r ℝ → List (ℕ × ℝ)
  | .leaf a => [(d, a)]
  | .node cs => (List.ofFn fun i ↦ (cs i).leafDepths (d + 1)).flatten

@[simp] theorem leafDepths_leaf (d : ℕ) (a : ℝ) :
    (.leaf a : PlanarLabeledTree r ℝ).leafDepths d = [(d, a)] := by rfl

@[simp] theorem leafDepths_node (d : ℕ) (cs : Fin r → PlanarLabeledTree r ℝ) :
    (.node cs : PlanarLabeledTree r ℝ).leafDepths d =
      (List.ofFn fun i ↦ (cs i).leafDepths (d + 1)).flatten := by rfl

theorem leafDepths_succ (d : ℕ) (t : PlanarLabeledTree r ℝ) :
    t.leafDepths (d + 1) = (t.leafDepths d).map fun p ↦ (p.1 + 1, p.2) := by
  induction t generalizing d with | leaf _ => simp | node cs ih =>
    simp only [leafDepths_node, List.map_flatten, List.map_ofFn]
    exact congrArg (List.flatten ∘ List.ofFn) (funext fun i ↦ ih i (d + 1))

theorem leafDepths_map_snd (d : ℕ) (t : PlanarLabeledTree r ℝ) :
    (t.leafDepths d).map Prod.snd = t.leafList := by
  induction t generalizing d with | leaf _ => simp | node cs ih =>
    simp only [leafDepths_node, leafList_node, List.map_flatten, List.map_ofFn]
    exact congrArg (List.flatten ∘ List.ofFn) (funext fun i ↦ ih i (d + 1))

/-- Weighted external path length `∑ ℓ (depth ℓ * weight ℓ)` of a planar real-weighted tree. -/
def weightedPathLength (t : PlanarLabeledTree r ℝ) : ℝ :=
  ((t.leafDepths 0).map fun p ↦ (p.1 : ℝ) * p.2).sum

theorem weightedPathLength_eq_internalWeights_sum (t : PlanarLabeledTree r ℝ) :
    t.weightedPathLength = t.internalWeights.sum := by
  have hgen : ∀ d (u : PlanarLabeledTree r ℝ),
      ((u.leafDepths d).map fun p ↦ (p.1 : ℝ) * p.2).sum =
        (d : ℝ) * u.totalWeight + u.internalWeights.sum := by
    intro d u; induction u generalizing d with
    | leaf a => simp [totalWeight_leaf, internalWeights_leaf]
    | node cs ih =>
      rw [leafDepths_node, List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn,
        UnlabeledTopology.list_sum_ofFn]
      have hih : (∑ i : Fin r, (List.sum ∘ (List.map fun p : ℕ × ℝ ↦ (p.1 : ℝ) * p.2) ∘
          fun i ↦ (cs i).leafDepths (d + 1)) i) =
          ∑ i : Fin r, (((d + 1 : ℕ) : ℝ) * (cs i).totalWeight + (cs i).internalWeights.sum) :=
        Finset.sum_congr rfl fun i _ ↦ ih i (d + 1)
      rw [hih]; simp only [totalWeight_node, internalWeights_node, Multiset.sum_cons,
        UnlabeledTopology.multiset_sum_finset_sum, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  simpa [weightedPathLength] using hgen 0 t

/-- Internal height of a planar labeled tree used for cut-forest construction. -/
private def pHeight {α : Type*} : PlanarLabeledTree r α → ℕ
  | .leaf _ => 0
  | .node cs => (Finset.univ.sup fun i ↦ (cs i).pHeight) + 1

private theorem pHeight_leaf {α : Type*} (a : α) :
    (.leaf a : PlanarLabeledTree r α).pHeight = 0 := by rfl

private theorem pHeight_node {α : Type*} (cs : Fin r → PlanarLabeledTree r α) :
    (.node cs : PlanarLabeledTree r α).pHeight = (Finset.univ.sup fun i ↦ (cs i).pHeight) + 1 :=
  by rfl

private theorem pHeight_eq_zero_iff {α : Type*} (t : PlanarLabeledTree r α) :
    t.pHeight = 0 ↔ ∃ a, t = .leaf a := by
  cases t with | leaf a => exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ rfl⟩ | node _ => simp [pHeight_node]

private theorem fst_le_pHeight_of_mem_leafDepths {t : PlanarLabeledTree r ℝ} {d : ℕ} {p : ℕ × ℝ}
    (hp : p ∈ t.leafDepths d) : p.1 ≤ d + t.pHeight := by
  induction t generalizing d with
  | leaf _ => simp only [leafDepths_leaf, List.mem_singleton] at hp; rw [hp]; simp [pHeight_leaf]
  | node cs ih =>
    simp only [leafDepths_node, List.mem_flatten, List.mem_ofFn] at hp
    rcases hp with ⟨_, ⟨i, rfl⟩, hpi⟩
    have hi := ih i hpi
    have hsup : (cs i).pHeight ≤ Finset.univ.sup fun j ↦ (cs j).pHeight :=
      Finset.le_sup (f := fun j ↦ (cs j).pHeight) (mem_univ i)
    rw [pHeight_node]; omega

end PlanarLabeledTree

/-- Split a list permutation `(A ++ B).Perm (C ++ D)` into four compatible sublists. -/
theorem list_perm_split_two {α : Type*} {A B C D : List α}
    (hp : (A ++ B).Perm (C ++ D)) :
    ∃ A₁ A₂ B₁ B₂ : List α, A.Perm (A₁ ++ A₂) ∧ B.Perm (B₁ ++ B₂) ∧
      (A₁ ++ B₁).Perm C ∧ (A₂ ++ B₂).Perm D := by
  classical
  induction A generalizing B C D with
  | nil => exact ⟨[], [], C, D, .refl _, hp, .refl _, .refl _⟩
  | cons a A ih =>
    have hmem : a ∈ C ++ D := hp.subset List.mem_cons_self
    rcases List.mem_append.mp hmem with haC | haD
    · obtain ⟨C', hC'⟩ := exists_perm_cons_of_mem haC
      have hp' : (A ++ B).Perm (C' ++ D) := by
        have h1 : (a :: (A ++ B)).Perm (a :: (C' ++ D)) := hp.trans (hC'.append_right D)
        refine List.perm_iff_count.mpr fun z ↦ ?_; have hz := h1.count_eq z
        simp only [List.count_cons] at hz; omega
      obtain ⟨A₁, A₂, B₁, B₂, hA, hB, hC, hD⟩ := ih hp'
      exact ⟨a :: A₁, A₂, B₁, B₂, hA.cons a, hB, (hC.cons a).trans hC'.symm, hD⟩
    · obtain ⟨D', hD'⟩ := exists_perm_cons_of_mem haD
      have hp' : (A ++ B).Perm (C ++ D') := by
        have h1 : (a :: (A ++ B)).Perm (a :: (C ++ D')) :=
          hp.trans ((hD'.append_left C).trans List.perm_middle)
        refine List.perm_iff_count.mpr fun z ↦ ?_; have hz := h1.count_eq z
        simp only [List.count_cons] at hz; omega
      obtain ⟨A₁, A₂, B₁, B₂, hA, hB, hC, hD⟩ := ih hp'
      exact ⟨A₁, a :: A₂, B₁, B₂, (hA.cons a).trans List.perm_middle.symm, hB, hC,
        (hD.cons a).trans hD'.symm⟩

private theorem list_sum_weighted_exchange {D : ℕ} {ds_r : List (ℕ × ℝ)}
    {c_b cs₀ R : List ℝ} (hmax : ∀ p ∈ ds_r, p.1 ≤ D) (hlen : c_b.length = cs₀.length)
    (hperm : (ds_r.map Prod.snd ++ c_b).Perm (cs₀ ++ R)) (hmin : ∀ x ∈ cs₀, ∀ y ∈ R, x ≤ y) :
    ∃ r_new : List (ℕ × ℝ),
      (∀ p ∈ r_new, p.1 ≤ D) ∧
      (r_new.map Prod.snd).Perm R ∧
      (r_new.map Prod.fst).Perm (ds_r.map Prod.fst) ∧
      (r_new.map fun p ↦ (p.1 : ℝ) * p.2).sum + (D : ℝ) * cs₀.sum ≤
        (ds_r.map fun p ↦ (p.1 : ℝ) * p.2).sum + (D : ℝ) * c_b.sum := by
  have hsplit_pairs : ∀ (L : List (ℕ × ℝ)) (A B : List ℝ), (L.map Prod.snd).Perm (A ++ B) →
      ∃ L₁ L₂ : List (ℕ × ℝ), L.Perm (L₁ ++ L₂) ∧ (L₁.map Prod.snd).Perm A ∧
        (L₂.map Prod.snd).Perm B := by
    intro L A B hp; induction L generalizing A B with
    | nil =>
      have hlen0 := hp.length_eq
      simp only [List.length_nil, List.length_map, List.length_append] at hlen0
      obtain rfl : A = [] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : B = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨[], [], .refl _, .refl _, .refl _⟩
    | cons p L ih =>
      rcases List.mem_append.mp (hp.subset List.mem_cons_self) with ha | hb
      · obtain ⟨A', hA'⟩ := exists_perm_cons_of_mem ha
        have hp' : (L.map Prod.snd).Perm (A' ++ B) := by
          have h1 : (p.2 :: L.map Prod.snd).Perm (p.2 :: (A' ++ B)) := hp.trans (hA'.append_right B)
          classical refine List.perm_iff_count.mpr fun z ↦ ?_; have hz := h1.count_eq z
          simp only [List.count_cons] at hz; omega
        obtain ⟨L₁, L₂, hL, h1, h2⟩ := ih A' B hp'
        exact ⟨p :: L₁, L₂, hL.cons p, (h1.cons p.2).trans hA'.symm, h2⟩
      · obtain ⟨B', hB'⟩ := exists_perm_cons_of_mem hb
        have hp' : (L.map Prod.snd).Perm (A ++ B') := by
          have h1 : (p.2 :: L.map Prod.snd).Perm (p.2 :: (A ++ B')) :=
            hp.trans ((hB'.append_left A).trans List.perm_middle)
          classical refine List.perm_iff_count.mpr fun z ↦ ?_; have hz := h1.count_eq z
          simp only [List.count_cons] at hz; omega
        obtain ⟨L₁, L₂, hL, h1, h2⟩ := ih A B' hp'
        exact ⟨L₁, p :: L₂, (hL.cons p).trans List.perm_middle.symm, h1,
          (h2.cons p.2).trans hB'.symm⟩
  obtain ⟨u₁, r_rest, u₂, b_rest, h_dr, h_cb, h_u, h_R⟩ := list_perm_split_two hperm
  obtain ⟨L₁, L₂, hL_perm, hL₁_snd, hL₂_snd⟩ := hsplit_pairs ds_r u₁ r_rest h_dr
  have hlen_u1_b : L₁.length = b_rest.length := by
    have h1 := h_cb.length_eq; have h2 := h_u.length_eq; have h3 := hL₁_snd.length_eq
    simp only [List.length_append, List.length_map] at h1 h2 h3; omega
  have hzip : ∀ (M : List (ℕ × ℝ)) (bs : List ℝ), M.length = bs.length →
      (∀ p ∈ M, p.1 ≤ D) → (∀ p ∈ M, p.2 ∈ cs₀) → (∀ y ∈ bs, y ∈ R) →
      ∃ M' : List (ℕ × ℝ), (∀ p ∈ M', p.1 ≤ D) ∧ M'.map Prod.fst = M.map Prod.fst ∧
        M'.map Prod.snd = bs ∧
        (M'.map fun p ↦ (p.1 : ℝ) * p.2).sum + (D : ℝ) * (M.map Prod.snd).sum ≤
          (M.map fun p ↦ (p.1 : ℝ) * p.2).sum + (D : ℝ) * bs.sum := by
    intro M bs hMlen hMmax hMcs hRbs
    induction M generalizing bs with
    | nil =>
      obtain rfl : bs = [] := List.length_eq_zero_iff.mp hMlen.symm
      exact ⟨[], fun _ h ↦ absurd h List.not_mem_nil, rfl, rfl, by simp⟩
    | cons p M ih =>
      cases bs with
      | nil => simp at hMlen
      | cons y bs =>
        obtain ⟨M', h1, h2, h3, h4⟩ := ih bs (by simpa using hMlen)
          (fun q hq ↦ hMmax q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hMcs q (List.mem_cons_of_mem _ hq))
          (fun z hz ↦ hRbs z (List.mem_cons_of_mem _ hz))
        refine ⟨(p.1, y) :: M', ?_, by simp [h2], by simp [h3], ?_⟩
        · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
          · exact hMmax p List.mem_cons_self
          · exact h1 q hq
        · simp only [List.map_cons, List.sum_cons]
          have hpD : (p.1 : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (hMmax p List.mem_cons_self)
          have hpy : p.2 ≤ y :=
            hmin p.2 (hMcs p List.mem_cons_self) y (hRbs y List.mem_cons_self)
          have hdiff : (p.1 : ℝ) * y + (D : ℝ) * p.2 ≤ (p.1 : ℝ) * p.2 + (D : ℝ) * y := by
            nlinarith
          linarith
  obtain ⟨L₁', hL₁'_max, hL₁'_fst, hL₁'_snd, hL₁'_sum⟩ := hzip L₁ b_rest hlen_u1_b
    (fun p hp ↦ hmax p (hL_perm.symm.subset (List.mem_append_left L₂ hp)))
    (fun p hp ↦ h_u.subset (List.mem_append_left u₂
      (hL₁_snd.subset (List.mem_map.mpr ⟨p, hp, rfl⟩))))
    (fun y hy ↦ h_R.subset (List.mem_append_right r_rest hy))
  refine ⟨L₁' ++ L₂, fun p hp ↦ ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hp with hp1 | hp2
    · exact hL₁'_max p hp1
    · exact hmax p (hL_perm.symm.subset (List.mem_append_right L₁ hp2))
  · rw [List.map_append, hL₁'_snd]
    exact ((hL₂_snd.append_left b_rest).trans List.perm_append_comm).trans h_R
  · rw [List.map_append, hL₁'_fst, ← List.map_append]
    exact (hL_perm.map Prod.fst).symm
  · have hsum_cb : c_b.sum = u₂.sum + b_rest.sum := by simpa using h_cb.sum_eq
    have hsum_cs0 : cs₀.sum = u₁.sum + u₂.sum := by simpa using h_u.symm.sum_eq
    have hsum_u1 : (L₁.map Prod.snd).sum = u₁.sum := hL₁_snd.sum_eq
    have hsum_dr : (ds_r.map fun p ↦ (p.1 : ℝ) * p.2).sum =
        (L₁.map fun p ↦ (p.1 : ℝ) * p.2).sum + (L₂.map fun p ↦ (p.1 : ℝ) * p.2).sum := by
      simpa using (hL_perm.map fun p : ℕ × ℝ ↦ (p.1 : ℝ) * p.2).sum_eq
    rw [List.map_append, List.sum_append, hsum_dr, hsum_cb, hsum_cs0]
    rw [hsum_u1] at hL₁'_sum
    linarith

/-- Flattening singleton lists `[g i]` recovers `List.ofFn g`. -/
theorem list_ofFn_flatten_singleton {γ : Type*} {n : ℕ} (g : Fin n → γ) :
    (List.ofFn fun i ↦ [g i]).flatten = List.ofFn g := by
  induction n with | zero => simp | succ _ ihn => simp [List.ofFn_succ, ihn]

/-- Extract the `i₀`-th block from `(List.ofFn g).flatten` up to permutation. -/
theorem list_ofFn_flatten_perm_split {γ : Type*} {n : ℕ} (i₀ : Fin n) (g : Fin n → List γ) :
    (List.ofFn g).flatten.Perm
      (g i₀ ++ (List.ofFn fun j : Fin n ↦ if j = i₀ then [] else g j).flatten) := by
  induction n with
  | zero => exact absurd i₀.isLt (by simp)
  | succ n ihn =>
    cases i₀ using Fin.cases with
    | zero => simp [List.ofFn_succ]
    | succ m =>
      simp only [List.ofFn_succ, List.flatten_cons, (Fin.succ_ne_zero m).symm, ↓reduceIte,
        Fin.succ_inj]
      exact ((ihn m fun k ↦ g k.succ).append_left (g 0)).trans
        (List.perm_append_comm_assoc (g 0) (g m.succ) _)

private theorem leafDepths_collapse_step {r : ℕ} (hr : 1 ≤ r) (t : PlanarLabeledTree r ℝ)
    (ht : 1 ≤ t.pHeight) :
    ∃ (t' : PlanarLabeledTree r ℝ) (cs_b : List ℝ) (D : ℕ),
      D + 1 = t.pHeight ∧
      t'.internalCount + 1 = t.internalCount ∧ cs_b.length = r ∧
      (t'.leafList ++ cs_b).Perm (t.leafList ++ [cs_b.sum]) ∧
      t.weightedPathLength = t'.weightedPathLength + cs_b.sum ∧
      (∀ p ∈ t.leafDepths 0, p.1 ≤ D + 1) ∧
      ∃ ds_r : List (ℕ × ℝ),
        (t.leafDepths 0).Perm (ds_r ++ cs_b.map fun w ↦ (D + 1, w)) ∧
        (t'.leafDepths 0).Perm (ds_r ++ [(D, cs_b.sum)]) := by
  induction t with
  | leaf _ => simp [PlanarLabeledTree.pHeight_leaf] at ht
  | node cs ih =>
    by_cases h0 : ∀ i, (cs i).pHeight = 0
    · choose f hf using fun i ↦ (PlanarLabeledTree.pHeight_eq_zero_iff (cs i)).mp (h0 i)
      have hic : ∀ i, (cs i).internalCount = 0 := fun i ↦ by rw [hf i]; rfl
      have hl_cs : (PlanarLabeledTree.node cs).leafList = List.ofFn f := by
        rw [PlanarLabeledTree.leafList_node]; simp only [hf, PlanarLabeledTree.leafList_leaf]
        exact list_ofFn_flatten_singleton f
      have hdp_cs : (PlanarLabeledTree.node cs).leafDepths 0 =
          (List.ofFn f).map fun w ↦ (1, w) := by
        rw [PlanarLabeledTree.leafDepths_node]
        simp only [hf, PlanarLabeledTree.leafDepths_leaf, zero_add, List.map_ofFn]
        exact list_ofFn_flatten_singleton fun i ↦ (1, f i)
      have hsup0 : (Finset.univ.sup fun i ↦ (cs i).pHeight) = 0 := by simp [h0]
      refine ⟨.leaf (List.ofFn f).sum, List.ofFn f, 0,
        by simp [PlanarLabeledTree.pHeight_node, hsup0],
        by simp [PlanarLabeledTree.internalCount_node, hic], by simp,
        by rw [PlanarLabeledTree.leafList_leaf, hl_cs, List.singleton_append]
           exact (List.perm_append_singleton _ _).symm,
        ?_, ?_, [], ?_, by simp⟩
      · have hzero : (∑ i : Fin r, (cs i).internalWeights).sum = 0 := by
          rw [UnlabeledTopology.multiset_sum_finset_sum]
          exact Finset.sum_eq_zero fun i _ ↦ by rw [hf i]; simp
        rw [PlanarLabeledTree.weightedPathLength_eq_internalWeights_sum,
          PlanarLabeledTree.internalWeights_node, Multiset.sum_cons,
          PlanarLabeledTree.totalWeight_eq_leafList_sum, hl_cs, hzero, add_zero]
        simp [PlanarLabeledTree.weightedPathLength_eq_internalWeights_sum]
      · intro p hp
        have hp1 := PlanarLabeledTree.fst_le_pHeight_of_mem_leafDepths hp
        rw [PlanarLabeledTree.pHeight_node, hsup0] at hp1; omega
      · rw [hdp_cs, List.nil_append]
    · push Not at h0
      have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
      set i₀ : Fin r := Classical.choose
        (Finset.exists_mem_eq_sup Finset.univ hne fun i ↦ (cs i).pHeight)
      have hi₀_spec := Classical.choose_spec
        (Finset.exists_mem_eq_sup Finset.univ hne fun i ↦ (cs i).pHeight)
      have hcs₀ : 1 ≤ (cs i₀).pHeight := by
        rcases h0 with ⟨j, hj⟩
        have hle := (Finset.le_sup (f := fun i ↦ (cs i).pHeight) (mem_univ j)).trans_eq hi₀_spec.2
        have hj1 : 1 ≤ (cs j).pHeight := Nat.pos_of_ne_zero hj
        exact hj1.trans hle
      obtain ⟨c', cs_b, D, hDht, hic, hlen, hleaf_p, hwpl, hmax, ds_r, hdp_t, hdp_c⟩ :=
        ih i₀ hcs₀
      set t' : PlanarLabeledTree r ℝ := .node (Function.update cs i₀ c')
      have hsum_ic : t'.internalCount + 1 = (PlanarLabeledTree.node cs).internalCount := by
        simp only [t', PlanarLabeledTree.internalCount_node]
        have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (cs i).internalCount) (mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun i ↦ (Function.update cs i₀ c' i).internalCount) (mem_univ i₀)
        have h3 : ∑ i ∈ Finset.univ.erase i₀, (Function.update cs i₀ c' i).internalCount =
            ∑ i ∈ Finset.univ.erase i₀, (cs i).internalCount :=
          Finset.sum_congr rfl fun i hi ↦ by simp [Function.update_of_ne (mem_erase.mp hi).1]
        simp only [Function.update_self] at h2; omega
      have hrest_ll : (List.ofFn fun j : Fin r ↦
          if j = i₀ then [] else (Function.update cs i₀ c' j).leafList) =
          (List.ofFn fun j : Fin r ↦ if j = i₀ then [] else (cs j).leafList) := by
        congr 1; ext j; split_ifs with hji
        · rfl
        · simp [Function.update_of_ne hji]
      have hleaf_perm : (t'.leafList ++ cs_b).Perm
          ((PlanarLabeledTree.node cs).leafList ++ [cs_b.sum]) := by
        have h1 := list_ofFn_flatten_perm_split i₀ fun i ↦ (Function.update cs i₀ c' i).leafList
        have h2 := list_ofFn_flatten_perm_split i₀ fun i ↦ (cs i).leafList
        simp only [t', PlanarLabeledTree.leafList_node, Function.update_self] at h1 ⊢
        refine (h1.append_right _).trans ?_
        rw [hrest_ll]
        have hcomm : (c'.leafList ++ (List.ofFn fun j : Fin r ↦
            if j = i₀ then [] else (cs j).leafList).flatten ++ cs_b).Perm
            ((c'.leafList ++ cs_b) ++ (List.ofFn fun j : Fin r ↦
              if j = i₀ then [] else (cs j).leafList).flatten) := by
          rw [List.append_assoc, List.append_assoc]
          exact List.perm_append_comm.append_left _
        refine hcomm.trans ((hleaf_p.append_right _).trans ?_)
        rw [List.append_assoc]
        refine (List.perm_append_comm.append_left _).trans ?_
        rw [← List.append_assoc]
        exact h2.symm.append_right _
      set rest_dp := (List.ofFn fun j : Fin r ↦ if j = i₀ then [] else (cs j).leafDepths 1).flatten
      have hrest_dp : (List.ofFn fun j : Fin r ↦
          if j = i₀ then [] else (Function.update cs i₀ c' j).leafDepths 1) =
          (List.ofFn fun j : Fin r ↦ if j = i₀ then [] else (cs j).leafDepths 1) := by
        congr 1; ext j; split_ifs with hji
        · rfl
        · simp [Function.update_of_ne hji]
      have hdp1 : ((PlanarLabeledTree.node cs).leafDepths 0).Perm
          ((rest_dp ++ ds_r.map fun p ↦ (p.1 + 1, p.2)) ++
            cs_b.map fun w ↦ (D + 1 + 1, w)) := by
        rw [PlanarLabeledTree.leafDepths_node]
        have h1 := list_ofFn_flatten_perm_split i₀ fun i ↦ (cs i).leafDepths 1
        rw [(cs i₀).leafDepths_succ 0] at h1
        have hp1 : (((cs i₀).leafDepths 0).map fun p ↦ (p.1 + 1, p.2)).Perm
            (ds_r.map (fun p ↦ (p.1 + 1, p.2)) ++ (cs_b.map fun w ↦ (D + 1 + 1, w))) := by
          simpa [List.map_append, List.map_map, Function.comp_def] using
            hdp_t.map fun p : ℕ × ℝ ↦ (p.1 + 1, p.2)
        refine (h1.trans (hp1.append_right rest_dp)).trans ?_
        simpa [List.append_assoc] using (List.perm_append_comm :
          ((ds_r.map (fun p : ℕ × ℝ ↦ (p.1 + 1, p.2)) ++
            cs_b.map fun w ↦ (D + 1 + 1, w)) ++ rest_dp).Perm _)
      have hdp2 : (t'.leafDepths 0).Perm
          ((rest_dp ++ ds_r.map fun p ↦ (p.1 + 1, p.2)) ++ [(D + 1, cs_b.sum)]) := by
        simp only [t', PlanarLabeledTree.leafDepths_node]
        have h1 := list_ofFn_flatten_perm_split i₀ fun i ↦ (Function.update cs i₀ c' i).leafDepths 1
        simp only [Function.update_self, c'.leafDepths_succ 0] at h1
        rw [hrest_dp] at h1
        have hp2 : ((c'.leafDepths 0).map fun p ↦ (p.1 + 1, p.2)).Perm
            (ds_r.map (fun p ↦ (p.1 + 1, p.2)) ++ [(D + 1, cs_b.sum)]) := by
          simpa [List.map_append] using hdp_c.map fun p : ℕ × ℝ ↦ (p.1 + 1, p.2)
        refine (h1.trans (hp2.append_right rest_dp)).trans ?_
        simpa [List.append_assoc] using (List.perm_append_comm :
          ((ds_r.map (fun p : ℕ × ℝ ↦ (p.1 + 1, p.2)) ++
            [(D + 1, cs_b.sum)]) ++ rest_dp).Perm _)
      have hwpl' : (PlanarLabeledTree.node cs).weightedPathLength =
          t'.weightedPathLength + cs_b.sum := by
        have s1 := (hdp1.map fun p : ℕ × ℝ ↦ (p.1 : ℝ) * p.2).sum_eq
        have s2 := (hdp2.map fun p : ℕ × ℝ ↦ (p.1 : ℝ) * p.2).sum_eq
        simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
          List.map_singleton, List.sum_singleton] at s1 s2
        have hsr : (cs_b.map fun w ↦ ((D + 1 + 1 : ℕ) : ℝ) * w).sum =
            ((D : ℝ) + 1 + 1) * cs_b.sum := by
          have hl : ∀ l : List ℝ, (l.map fun w ↦ ((D + 1 + 1 : ℕ) : ℝ) * w).sum =
              ((D + 1 + 1 : ℕ) : ℝ) * l.sum := fun l ↦ by
            induction l with | nil => simp | cons _ _ ihl =>
              simp only [List.map_cons, List.sum_cons, ihl]; ring
          rw [hl cs_b]; simp [Nat.cast_add]
        rw [PlanarLabeledTree.weightedPathLength, PlanarLabeledTree.weightedPathLength, s1, s2, hsr]
        simp only [Nat.cast_add, Nat.cast_one]; ring
      have hDnode : (D + 1) + 1 = (PlanarLabeledTree.node cs).pHeight := by
        rw [PlanarLabeledTree.pHeight_node, hi₀_spec.2, ← hDht]
      exact ⟨t', cs_b, D + 1, hDnode, hsum_ic, hlen, hleaf_perm, hwpl', fun p hp ↦
        (PlanarLabeledTree.fst_le_pHeight_of_mem_leafDepths hp).trans (by rw [← hDnode]; omega),
        rest_dp ++ ds_r.map fun p ↦ (p.1 + 1, p.2), hdp1, hdp2⟩

private def relabelFin {r : ℕ} :
    ∀ {n : ℕ}, (Fin n → List ℝ → PlanarLabeledTree r ℝ × List ℝ) → List ℝ →
      (Fin n → PlanarLabeledTree r ℝ) × List ℝ
  | 0, _, l => (fun i ↦ absurd i.isLt (by simp), l)
  | n + 1, f, l =>
    let (t₀, l₁) := f 0 l
    let (rest, l₂) := relabelFin (fun j ↦ f j.succ) l₁
    (Fin.cons t₀ rest, l₂)

private noncomputable def relabelTreeAux {r : ℕ} (t : PlanarLabeledTree r ℝ) :
    List ℝ → PlanarLabeledTree r ℝ × List ℝ :=
  PlanarLabeledTree.rec
    (fun a l ↦ match l with | x :: l' => (.leaf x, l') | [] => (.leaf a, []))
    (fun _ ih l ↦ let res := relabelFin ih l; (.node res.1, res.2))
    t

private theorem relabelTreeAux_leaf_cons {r : ℕ} (a x : ℝ) (l : List ℝ) :
    relabelTreeAux (.leaf a : PlanarLabeledTree r ℝ) (x :: l) = (.leaf x, l) := rfl

private theorem relabelTreeAux_node {r : ℕ} (cs : Fin r → PlanarLabeledTree r ℝ) (l : List ℝ) :
    relabelTreeAux (.node cs) l =
      let res := relabelFin (fun i ↦ relabelTreeAux (cs i)) l
      (.node res.1, res.2) := rfl

private theorem relabelTreeAux_props {r : ℕ} (t : PlanarLabeledTree r ℝ) (l ws : List ℝ)
    (hl : l.length = t.leafList.length) :
    let res := relabelTreeAux t (l ++ ws)
    res.2 = ws ∧ res.1.leafList = l ∧ res.1.internalCount = t.internalCount ∧
      (res.1.leafDepths 0).map Prod.fst = (t.leafDepths 0).map Prod.fst ∧
      ∀ ds : List (ℕ × ℝ), ds.map Prod.fst = (t.leafDepths 0).map Prod.fst →
        ds.map Prod.snd = l → res.1.leafDepths 0 = ds := by
  have hgen : ∀ (u : PlanarLabeledTree r ℝ) (d : ℕ) (l ws : List ℝ),
      l.length = u.leafList.length →
      let res := relabelTreeAux u (l ++ ws)
      res.2 = ws ∧ res.1.leafList = l ∧ res.1.internalCount = u.internalCount ∧
        (res.1.leafDepths d).map Prod.fst = (u.leafDepths d).map Prod.fst ∧
        ∀ ds : List (ℕ × ℝ), ds.map Prod.fst = (u.leafDepths d).map Prod.fst →
          ds.map Prod.snd = l → res.1.leafDepths d = ds := by
    intro u; induction u with
    | leaf a =>
      intro d l ws hl; cases l with | nil => simp at hl | cons x l =>
        cases l with | cons _ _ => simp at hl | nil =>
          refine ⟨rfl, rfl, rfl, rfl, fun ds hf hs ↦ ?_⟩
          cases ds with | nil => simp at hf | cons p ds =>
            cases ds with | cons _ _ => simp at hf | nil =>
              simp only [PlanarLabeledTree.leafDepths_leaf, List.map_cons, List.map_nil,
                List.cons.injEq, and_true] at hf hs
              change [(d, x)] = [p]
              exact congrArg (fun z ↦ [z]) (Prod.ext hf.symm hs.symm)
    | node cs ih =>
      intro d l ws hl
      have hfin : ∀ (n : ℕ) (f : Fin n → PlanarLabeledTree r ℝ) (l ws : List ℝ),
          l.length = (List.ofFn fun i ↦ (f i).leafList).flatten.length →
          (∀ i, ∀ d' l' ws', l'.length = (f i).leafList.length →
            let r' := relabelTreeAux (f i) (l' ++ ws')
            r'.2 = ws' ∧ r'.1.leafList = l' ∧ r'.1.internalCount = (f i).internalCount ∧
              (r'.1.leafDepths d').map Prod.fst = ((f i).leafDepths d').map Prod.fst ∧
              ∀ ds', ds'.map Prod.fst = ((f i).leafDepths d').map Prod.fst →
                ds'.map Prod.snd = l' → r'.1.leafDepths d' = ds') →
          let res := relabelFin (fun i ↦ relabelTreeAux (f i)) (l ++ ws)
          res.2 = ws ∧ (List.ofFn fun i ↦ (res.1 i).leafList).flatten = l ∧
            (∑ i, (res.1 i).internalCount) = (∑ i, (f i).internalCount) ∧
            ((List.ofFn fun i ↦ (res.1 i).leafDepths (d + 1)).flatten).map Prod.fst =
              ((List.ofFn fun i ↦ (f i).leafDepths (d + 1)).flatten).map Prod.fst ∧
            ∀ ds : List (ℕ × ℝ),
              ds.map Prod.fst =
                ((List.ofFn fun i ↦ (f i).leafDepths (d + 1)).flatten).map Prod.fst →
              ds.map Prod.snd = l →
              (List.ofFn fun i ↦ (res.1 i).leafDepths (d + 1)).flatten = ds := by
        intro n; induction n with
        | zero =>
          intro f l ws hl _
          obtain rfl : l = [] := List.length_eq_zero_iff.mp hl
          refine ⟨rfl, rfl, by simp, rfl, fun ds hf _ ↦ ?_⟩
          exact (@List.map_eq_nil_iff (ℕ × ℝ) ℕ Prod.fst ds).mp (by simpa using hf) |>.symm
        | succ n ihn =>
          intro f l ws hl hih
          simp only [List.ofFn_succ, List.flatten_cons, List.length_append] at hl
          set k₀ := (f 0).leafList.length
          set l₁ := l.take k₀; set l₂ := l.drop k₀
          have hl_eq : l = l₁ ++ l₂ := (List.take_append_drop k₀ l).symm
          have hl₁ : l₁.length = k₀ := List.length_take_of_le (by omega)
          have hl₂ : l₂.length =
              (List.ofFn fun i : Fin n ↦ (f i.succ).leafList).flatten.length := by
            have := congrArg List.length hl_eq; simp only [List.length_append] at this; omega
          have h1 := hih 0 (d + 1) l₁ (l₂ ++ ws) hl₁
          have h2 := ihn (fun j ↦ f j.succ) l₂ ws hl₂ (fun j ↦ hih j.succ)
          have hassoc : l ++ ws = l₁ ++ (l₂ ++ ws) := by rw [← List.append_assoc, ← hl_eq]
          dsimp only [relabelFin]; rw [hassoc]
          rcases h1 with ⟨hp₀_2, hp₀_ll, hp₀_ic, hp₀_fst, hp₀_ds⟩
          rw [hp₀_2]
          rcases h2 with ⟨hp₁_2, hp₁_ll, hp₁_ic, hp₁_fst, hp₁_ds⟩
          refine ⟨hp₁_2, ?_, ?_, ?_, fun ds hds_f hds_s ↦ ?_⟩
          · simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
              hp₀_ll, hp₁_ll, ← hl_eq]
          · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hp₀_ic, hp₁_ic]
          · simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
              List.map_append, hp₀_fst, hp₁_fst]
          · have hdp_len : ((f 0).leafDepths (d + 1)).length = k₀ := by
              simpa [k₀] using (congrArg List.length ((f 0).leafDepths_map_snd (d + 1)))
            set ds₁ := ds.take k₀; set ds₂ := ds.drop k₀
            have hds_eq : ds = ds₁ ++ ds₂ := (List.take_append_drop k₀ ds).symm
            have hds₁_f : ds₁.map Prod.fst = ((f 0).leafDepths (d + 1)).map Prod.fst := by
              have ht := congrArg (List.take k₀) hds_f
              simp only [List.ofFn_succ, List.flatten_cons, List.map_append,
                ← List.map_take] at ht
              rwa [List.take_left' (by simp [hdp_len])] at ht
            have hds₂_f : ds₂.map Prod.fst =
                ((List.ofFn fun i : Fin n ↦
                  (f i.succ).leafDepths (d + 1)).flatten).map Prod.fst := by
              have hd := congrArg (List.drop k₀) hds_f
              simp only [List.ofFn_succ, List.flatten_cons, List.map_append,
                ← List.map_drop] at hd
              rwa [List.drop_left' (by simp [hdp_len])] at hd
            have hds₁_s : ds₁.map Prod.snd = l₁ := by
              have ht := congrArg (List.take k₀) hds_s; rwa [← List.map_take] at ht
            have hds₂_s : ds₂.map Prod.snd = l₂ := by
              have hd := congrArg (List.drop k₀) hds_s; rwa [← List.map_drop] at hd
            simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons]
            rw [hp₀_ds ds₁ hds₁_f hds₁_s, hp₁_ds ds₂ hds₂_f hds₂_s, ← hds_eq]
      obtain ⟨h2, hll, hic, hfst, hds⟩ := hfin r cs l ws hl ih
      refine ⟨h2, ?_, ?_, ?_, fun ds hf hs ↦ ?_⟩
      · simpa [relabelTreeAux_node, PlanarLabeledTree.leafList_node] using hll
      · simpa [relabelTreeAux_node, PlanarLabeledTree.internalCount_node] using hic
      · simpa [relabelTreeAux_node, PlanarLabeledTree.leafDepths_node] using hfst
      · simpa [relabelTreeAux_node, PlanarLabeledTree.leafDepths_node] using hds ds hf hs
  exact hgen t 0 l ws hl

private noncomputable def relabelForest {r : ℕ} :
    List (PlanarLabeledTree r ℝ) → List ℝ → List (PlanarLabeledTree r ℝ)
  | [], _ => []
  | t :: ts, l =>
    let (t', l') := relabelTreeAux t l
    t' :: relabelForest ts l'

private theorem relabelForest_props {r : ℕ} (T : List (PlanarLabeledTree r ℝ))
    (l : List ℝ) (hl : l.length = (T.map PlanarLabeledTree.leafList).flatten.length) :
    let T' := relabelForest T l
    T'.length = T.length ∧ (T'.map PlanarLabeledTree.leafList).flatten = l ∧
      (T'.map PlanarLabeledTree.internalCount).sum = (T.map PlanarLabeledTree.internalCount).sum ∧
      ((T'.map (PlanarLabeledTree.leafDepths 0)).flatten).map Prod.fst =
        ((T.map (PlanarLabeledTree.leafDepths 0)).flatten).map Prod.fst ∧
      ∀ ds : List (ℕ × ℝ),
        ds.map Prod.fst = ((T.map (PlanarLabeledTree.leafDepths 0)).flatten).map Prod.fst →
        ds.map Prod.snd = l → (T'.map (PlanarLabeledTree.leafDepths 0)).flatten = ds := by
  induction T generalizing l with
  | nil =>
    obtain rfl : l = [] := List.length_eq_zero_iff.mp hl
    refine ⟨rfl, rfl, rfl, rfl, fun ds hf _ ↦ ?_⟩
    exact (@List.map_eq_nil_iff (ℕ × ℝ) ℕ Prod.fst ds).mp (by simpa using hf) |>.symm
  | cons t ts ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append] at hl
    set k₀ := t.leafList.length
    set l₁ := l.take k₀; set l₂ := l.drop k₀
    have hl_eq : l = l₁ ++ l₂ := (List.take_append_drop k₀ l).symm
    have hl₁ : l₁.length = k₀ := List.length_take_of_le (by omega)
    have hl₂ : l₂.length = (ts.map PlanarLabeledTree.leafList).flatten.length := by
      have := congrArg List.length hl_eq; simp only [List.length_append] at this; omega
    have h1 := relabelTreeAux_props t l₁ l₂ hl₁
    have h2 := ih l₂ hl₂
    have hrf : relabelForest (t :: ts) l =
        (relabelTreeAux t (l₁ ++ l₂)).1 :: relabelForest ts l₂ := by
      conv_lhs => rw [hl_eq]
      dsimp only [relabelForest]; rw [h1.1]
    dsimp only
    rw [hrf]
    refine ⟨by simp [h2.1], ?_, ?_, ?_, fun ds hds_f hds_s ↦ ?_⟩
    · simp only [List.map_cons, List.flatten_cons]; rw [h1.2.1, h2.2.1, ← hl_eq]
    · simp only [List.map_cons, List.sum_cons, h1.2.2.1, h2.2.2.1]
    · simp only [List.map_cons, List.flatten_cons, List.map_append, h1.2.2.2.1, h2.2.2.2.1]
    · have hdp_len : (t.leafDepths 0).length = k₀ := by
        simpa [k₀] using (congrArg List.length (t.leafDepths_map_snd 0))
      set ds₁ := ds.take k₀; set ds₂ := ds.drop k₀
      have hds_eq : ds = ds₁ ++ ds₂ := (List.take_append_drop k₀ ds).symm
      have hds₁_f : ds₁.map Prod.fst = (t.leafDepths 0).map Prod.fst := by
        have ht := congrArg (List.take k₀) hds_f
        simp only [List.map_cons, List.flatten_cons, List.map_append, ← List.map_take] at ht
        rwa [List.take_left' (by simp [hdp_len])] at ht
      have hds₂_f : ds₂.map Prod.fst =
          ((ts.map (PlanarLabeledTree.leafDepths 0)).flatten).map Prod.fst := by
        have hd := congrArg (List.drop k₀) hds_f
        simp only [List.map_cons, List.flatten_cons, List.map_append, ← List.map_drop] at hd
        rwa [List.drop_left' (by simp [hdp_len])] at hd
      have hds₁_s : ds₁.map Prod.snd = l₁ := by
        have ht := congrArg (List.take k₀) hds_s; rwa [← List.map_take] at ht
      have hds₂_s : ds₂.map Prod.snd = l₂ := by
        have hd := congrArg (List.drop k₀) hds_s; rwa [← List.map_drop] at hd
      simp only [List.map_cons, List.flatten_cons]
      rw [h1.2.2.2.2 ds₁ hds₁_f hds₁_s, h2.2.2.2.2 ds₂ hds₂_f hds₂_s, ← hds_eq]

private theorem list_leafDepths_map_snd_flat {r : ℕ} (T : List (PlanarLabeledTree r ℝ)) :
    ((T.map (PlanarLabeledTree.leafDepths 0)).flatten).map Prod.snd =
      (T.map PlanarLabeledTree.leafList).flatten := by
  induction T with | nil => rfl | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append,
      PlanarLabeledTree.leafDepths_map_snd, ih]

private theorem list_sum_weightedPathLength {r : ℕ} (T : List (PlanarLabeledTree r ℝ)) :
    (T.map fun t ↦ t.internalWeights.sum).sum =
      ((T.map (PlanarLabeledTree.leafDepths 0)).flatten.map fun p ↦ (p.1 : ℝ) * p.2).sum := by
  induction T with | nil => simp | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append]
    rw [← a.weightedPathLength_eq_internalWeights_sum, ih]; rfl

private theorem list_mul_const_sum (c : ℝ) (l : List ℝ) :
    (l.map fun x ↦ c * x).sum = c * l.sum := by
  induction l with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Any `k`-step greedy Huffman forest minimizes total internal node weight (equivalently, weighted
external path length) among all `r`-furcating forests on `c` with `k` internal nodes. -/
private theorem huffmanForest_min_internalWeights {r k : ℕ} (hr : 2 ≤ r) :
    ∀ (F₀ F_H : List (ℝ × WeightedTopology r)) (T : List (PlanarLabeledTree r ℝ)),
      WeightedHuffmanSteps r k F₀ F_H →
      (∀ p ∈ F₀, p.1 = p.2.totalWeight ∧ 0 ≤ p.1 ∧ p.2.internalWeights = 0) →
      (∀ t ∈ T, ∀ x ∈ t.leafList, 0 ≤ x) →
      (T.map PlanarLabeledTree.leafList).flatten.Perm (F₀.map Prod.fst) →
      (T.map PlanarLabeledTree.internalCount).sum = k →
      (F_H.map fun p ↦ p.2.internalWeights.sum).sum ≤
        (T.map fun t ↦ t.internalWeights.sum).sum := by
  induction k with
  | zero =>
    intro F₀ F_H T hsteps hF₀ _ _ hTic
    cases hsteps
    have hF : (F₀.map fun p ↦ p.2.internalWeights.sum).sum = 0 :=
      List.sum_eq_zero fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
        rw [(hF₀ p hp).2.2, Multiset.sum_zero]
    have hT : 0 ≤ (T.map fun t ↦ t.internalWeights.sum).sum := by
      have h0 : ∀ t ∈ T, t.internalCount = 0 := by
        intro t ht; by_contra hne
        have hpos : 1 ≤ (T.map PlanarLabeledTree.internalCount).sum :=
          List.single_le_sum (fun _ _ ↦ Nat.zero_le _) t.internalCount
            (List.mem_map.mpr ⟨t, ht, rfl⟩) |>.trans' (Nat.pos_of_ne_zero hne)
        omega
      refine List.sum_nonneg fun y hy ↦ ?_
      rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
      have hcard : t.internalWeights.card = 0 := by rw [t.card_internalWeights, h0 t ht]
      rw [Multiset.card_eq_zero.mp hcard, Multiset.sum_zero]
    linarith
  | succ k ih =>
    intro F₀ F_H T hsteps hF₀ hTnn hTperm hTic
    obtain ⟨F₁, hstep1, hrest⟩ := weightedHuffmanSteps_cases_head hsteps
    have hstep1_orig := hstep1
    rw [weightedHuffmanStep_def] at hstep1
    rcases hstep1 with ⟨cs₀, R₀, hcs₀, hF₀_perm, hmin₀, hF₁_perm⟩
    have hT_pos_ex : ∃ t₀ ∈ T, 1 ≤ t₀.internalCount := by
      by_contra! hall
      have hsum0 : (T.map PlanarLabeledTree.internalCount).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩; have := hall t ht; omega
      omega
    have hmax_ht_ex : ∃ t₀ ∈ T, 1 ≤ t₀.pHeight ∧ ∀ t ∈ T, t.pHeight ≤ t₀.pHeight := by
      have hne : T ≠ [] := by rintro rfl; simp at hTic
      have hex_max : ∀ L : List (PlanarLabeledTree r ℝ), L ≠ [] →
          ∃ m ∈ L, ∀ t ∈ L, t.pHeight ≤ m.pHeight := fun L hL ↦ by
        induction L with | nil => exact absurd rfl hL | cons a l ihL =>
          rcases eq_or_ne l [] with rfl | hl
          · exact ⟨a, List.mem_cons_self, fun t ht ↦ by
              simp only [List.mem_singleton] at ht; rw [ht]⟩
          · obtain ⟨m, hm, hle⟩ := ihL hl
            rcases le_total a.pHeight m.pHeight with ham | hma
            · exact ⟨m, List.mem_cons_of_mem _ hm, fun t ht ↦ by
                rcases List.mem_cons.mp ht with rfl | ht; exacts [ham, hle t ht]⟩
            · exact ⟨a, List.mem_cons_self, fun t ht ↦ by
                rcases List.mem_cons.mp ht with rfl | ht; exacts [le_rfl, (hle t ht).trans hma]⟩
      obtain ⟨t₀, ht₀, hle⟩ := hex_max T hne
      obtain ⟨t₁, ht₁, ht₁_ic⟩ := hT_pos_ex
      have ht₁_ht : 1 ≤ t₁.pHeight := by
        by_contra h0; have : t₁.pHeight = 0 := by omega
        obtain ⟨a, rfl⟩ := (PlanarLabeledTree.pHeight_eq_zero_iff t₁).mp this; simp at ht₁_ic
      exact ⟨t₀, ht₀, ht₁_ht.trans (hle t₁ ht₁), hle⟩
    obtain ⟨t₀, ht₀, ht₀_ht, ht₀_max⟩ := hmax_ht_ex
    obtain ⟨T_rest, hT_perm⟩ := exists_perm_cons_of_mem ht₀
    obtain ⟨t₀', cs_b, D, hDht, ht₀'_ic, hcsb_len, hleaf_t₀, hwpl_t₀, hdp_t₀_max,
      ds_t₀, hdp_t₀, hdp_t₀'⟩ := leafDepths_collapse_step (by omega) t₀ ht₀_ht
    set T' : List (PlanarLabeledTree r ℝ) := t₀' :: T_rest
    set ds_rest_T := (T_rest.map (PlanarLabeledTree.leafDepths 0)).flatten
    set ds_r := ds_t₀ ++ ds_rest_T
    have hds_r_max : ∀ p ∈ ds_r, p.1 ≤ D + 1 := fun p hp ↦ by
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hdp_t₀_max p (hdp_t₀.symm.subset (List.mem_append_left _ hp1))
      · rw [List.mem_flatten] at hp2; rcases hp2 with ⟨dp, hdp, hpm⟩
        rw [List.mem_map] at hdp; rcases hdp with ⟨t, ht, rfl⟩
        have htT : t ∈ T := hT_perm.symm.subset (List.mem_cons_of_mem _ ht)
        have hp_le := PlanarLabeledTree.fst_le_pHeight_of_mem_leafDepths hpm
        have := ht₀_max t htT; omega
    have hdp_T : ((T.map (PlanarLabeledTree.leafDepths 0)).flatten).Perm
        (ds_r ++ cs_b.map fun w ↦ (D + 1, w)) := by
      have h1 : (T.map (PlanarLabeledTree.leafDepths 0)).flatten.Perm
          (t₀.leafDepths 0 ++ ds_rest_T) := by
        simpa [ds_rest_T] using List.Perm.flatten (hT_perm.map _)
      refine h1.trans ((hdp_t₀.append_right ds_rest_T).trans ?_)
      rw [List.append_assoc, List.append_assoc]
      exact (List.perm_append_comm.append_left ds_t₀).trans (by rw [← List.append_assoc])
    have hdp_T' : ((T'.map (PlanarLabeledTree.leafDepths 0)).flatten).Perm
        (ds_r ++ [(D, cs_b.sum)]) := by
      simp only [T', List.map_cons, List.flatten_cons]
      refine (hdp_t₀'.append_right ds_rest_T).trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact (List.perm_append_comm.append_left ds_t₀).trans (by rw [← List.append_assoc])
    have hleaf_r_cb : (ds_r.map Prod.snd ++ cs_b).Perm (F₀.map Prod.fst) := by
      have h1 : (ds_r.map Prod.snd ++ cs_b).Perm
          (((T.map (PlanarLabeledTree.leafDepths 0)).flatten).map Prod.snd) := by
        simpa [List.map_map, Function.comp_def] using (hdp_T.symm.map Prod.snd)
      exact (h1.trans (list_leafDepths_map_snd_flat T ▸ .refl _)).trans hTperm
    have hperm_F₀_split : (F₀.map Prod.fst).Perm (cs₀.map Prod.fst ++ R₀.map Prod.fst) := by
      simpa using hF₀_perm.map Prod.fst
    have hmin_lists : ∀ x ∈ cs₀.map Prod.fst, ∀ y ∈ R₀.map Prod.fst, x ≤ y := by
      intro x hx y hy; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩; exact hmin₀ a ha b hb
    obtain ⟨r_new, hr_new_max, hr_new_snd, hr_new_fst, hsum_exch⟩ :=
      list_sum_weighted_exchange hds_r_max (by simpa [hcs₀] using hcsb_len)
        (hleaf_r_cb.trans hperm_F₀_split) hmin_lists
    have hT'_fst : (ds_r.map Prod.fst ++ [D]).Perm
        (((T'.map (PlanarLabeledTree.leafDepths 0)).flatten).map Prod.fst) := by
      simpa [List.map_append] using (hdp_T'.symm.map Prod.fst)
    have hpair_T'_fst : (r_new ++ [(D, (cs₀.map Prod.fst).sum)]).map Prod.fst |>.Perm
        (((T'.map (PlanarLabeledTree.leafDepths 0)).flatten).map Prod.fst) := by
      rw [List.map_append, List.map_singleton]
      exact (hr_new_fst.append_right [D]).trans hT'_fst
    have hforall_fst : List.Forall₂ (fun x y ↦ x = y.1)
        ((r_new ++ [(D, (cs₀.map Prod.fst).sum)]).map Prod.fst)
        (r_new ++ [(D, (cs₀.map Prod.fst).sum)]) :=
      List.forall₂_iff_get.mpr
        ⟨by simp, fun i _ _ ↦ by simp only [List.get_eq_getElem, List.getElem_map]⟩
    obtain ⟨ds_new, hds_new_perm, hds_new_rel⟩ :=
      list_forall₂_exists_perm_of_perm_left hpair_T'_fst.symm hforall_fst
    have hds_new_fst : ds_new.map Prod.fst =
        ((T'.map (PlanarLabeledTree.leafDepths 0)).flatten).map Prod.fst :=
      List.ext_getElem (by simpa using hds_new_rel.length_eq.symm) fun i hi₁ hi₂ ↦ by
        have hg := ((List.forall₂_iff_get.mp hds_new_rel).2 i hi₂ (by simpa using hi₁)).symm
        simpa [List.get_eq_getElem] using hg
    have hlen_snd : (ds_new.map Prod.snd).length =
        (T'.map PlanarLabeledTree.leafList).flatten.length := by
      rw [← list_leafDepths_map_snd_flat T', List.length_map, List.length_map]
      have hl1 := congrArg List.length hds_new_fst.symm
      rw [List.length_map, List.length_map] at hl1; exact hl1.symm
    set T'' := relabelForest T' (ds_new.map Prod.snd)
    have hT''_prop := relabelForest_props T' (ds_new.map Prod.snd) hlen_snd
    have hT''_dp : (T''.map (PlanarLabeledTree.leafDepths 0)).flatten = ds_new :=
      hT''_prop.2.2.2.2 ds_new hds_new_fst rfl
    have hF₁_tw : ∀ p ∈ F₁, p.1 = p.2.totalWeight :=
      weightedHuffmanSteps_totalWeight (fun p hp ↦ (hF₀ p hp).1) (.step (.refl _) hstep1_orig)
    set cs₀_w := (cs₀.map Prod.fst).sum
    set W₀ : WeightedTopology r :=
      WeightedTopology.ofChildList (cs₀.map Prod.snd) (by simpa using hcs₀)
    set F₁_leaf : List (ℝ × WeightedTopology r) :=
      (cs₀_w, WeightedTopology.leaf cs₀_w) ::
        R₀.map (fun p ↦ (p.1, WeightedTopology.leaf p.1))
    have hF₁_leaf_props : ∀ p ∈ F₁_leaf,
        p.1 = p.2.totalWeight ∧ 0 ≤ p.1 ∧ p.2.internalWeights = 0 := by
      intro p hp; rcases List.mem_cons.mp hp with rfl | hpR
      · exact ⟨by simp, List.sum_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
          exact (hF₀ a (hF₀_perm.symm.subset (List.mem_append_left R₀ ha))).2.1, by simp⟩
      · rcases List.mem_map.mp hpR with ⟨q, hq, rfl⟩
        exact ⟨by simp, (hF₀ q (hF₀_perm.symm.subset (List.mem_append_right cs₀ hq))).2.1, by simp⟩
    have hF₁_perm_fst : (F₁.map Prod.fst).Perm (F₁_leaf.map Prod.fst) := by
      refine (hF₁_perm.map Prod.fst).trans ?_
      simp [F₁_leaf, cs₀_w, Function.comp_def]
    obtain ⟨F_H', ms, hrest', _, hms_1, hms_2⟩ :=
      weightedHuffmanSteps_of_map_fst_perm hrest hF₁_tw
        (fun p hp ↦ (hF₁_leaf_props p hp).1) hF₁_perm_fst
    have hT''_leaves_perm : (T''.map PlanarLabeledTree.leafList).flatten.Perm
        (F₁_leaf.map Prod.fst) := by
      rw [hT''_prop.2.1]
      have hds_snd : (ds_new.map Prod.snd).Perm (cs₀_w :: R₀.map Prod.fst) := by
        refine (hds_new_perm.map Prod.snd).trans ?_
        simp only [List.map_append, List.map_singleton, cs₀_w]
        exact (hr_new_snd.append_right _).trans List.perm_append_comm
      simpa [F₁_leaf, Function.comp_def] using hds_snd
    have hT''_nn : ∀ t ∈ T'', ∀ x ∈ t.leafList, 0 ≤ x := by
      intro t ht x hx
      have hx_flat : x ∈ (T''.map PlanarLabeledTree.leafList).flatten :=
        List.mem_flatten.mpr ⟨t.leafList, List.mem_map.mpr ⟨t, ht, rfl⟩, hx⟩
      rcases List.mem_map.mp (hT''_leaves_perm.subset hx_flat) with ⟨p, hp, rfl⟩
      exact (hF₁_leaf_props p hp).2.1
    have hT''_ic : (T''.map PlanarLabeledTree.internalCount).sum = k := by
      rw [hT''_prop.2.2.1]; simp only [T', List.map_cons, List.sum_cons]
      have hsum_T := (hT_perm.map PlanarLabeledTree.internalCount).sum_eq
      simp only [List.map_cons, List.sum_cons] at hsum_T
      omega
    have hIH := ih F₁_leaf F_H' T'' hrest' hF₁_leaf_props hT''_nn hT''_leaves_perm hT''_ic
    have hF₁_leaf_iw : (F₁_leaf.map fun p ↦ p.2.internalWeights.sum).sum = 0 :=
      List.sum_eq_zero fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
        rw [(hF₁_leaf_props p hp).2.2, Multiset.sum_zero]
    have hFH_iw : (F_H.map fun p ↦ p.2.internalWeights.sum).sum =
        cs₀_w + (F_H'.map fun p ↦ p.2.internalWeights.sum).sum := by
      have hm1 := congrArg Multiset.sum hms_1
      have hm2 := congrArg Multiset.sum hms_2
      simp only [Multiset.sum_add, Multiset.sum_coe] at hm1 hm2
      have hf1_sum : (F₁.map fun p ↦ p.2.internalWeights.sum).sum = cs₀_w := by
        have hwW₀ : W₀.totalWeight = cs₀_w := by
          rw [WeightedTopology.totalWeight_ofChildList, List.map_map]
          exact congrArg List.sum (List.map_congr_left fun c hc ↦
            (hF₀ c (hF₀_perm.symm.subset (List.mem_append_left R₀ hc))).1.symm)
        have hsum0 : (R₀.map fun p ↦ p.2.internalWeights.sum).sum = 0 :=
          List.sum_eq_zero fun y hy ↦ by
            rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
            rw [(hF₀ q (hF₀_perm.symm.subset (List.mem_append_right cs₀ hq))).2.2,
              Multiset.sum_zero]
        have hcs0_iw : (cs₀.map fun p ↦ p.2.internalWeights).sum = 0 := by
          have hzero_cs : ∀ q ∈ cs₀, q.2.internalWeights = 0 := fun q hq ↦
            (hF₀ q (hF₀_perm.symm.subset (List.mem_append_left R₀ hq))).2.2
          have hsub : ∀ l : List (ℝ × WeightedTopology r),
              (∀ q ∈ l, q.2.internalWeights = 0) → (l.map fun p ↦ p.2.internalWeights).sum = 0 :=
            fun l hl ↦ by
              induction l with | nil => simp | cons a tl ihl =>
                simp only [List.map_cons, List.sum_cons, hl a List.mem_cons_self, zero_add]
                exact ihl fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
          exact hsub cs₀ hzero_cs
        rw [(hF₁_perm.map fun p : ℝ × WeightedTopology r ↦ p.2.internalWeights.sum).sum_eq,
          List.map_cons, List.sum_cons]
        change W₀.internalWeights.sum + (R₀.map fun p ↦ p.2.internalWeights.sum).sum = cs₀_w
        rw [hsum0, add_zero]; simp only [W₀, WeightedTopology.internalWeights_ofChildList, hwW₀,
          List.map_map, Function.comp_def, hcs0_iw, Multiset.sum_cons, Multiset.sum_zero, add_zero]
      have hconv : ∀ L : List (ℝ × WeightedTopology r),
          (L.map fun p : ℝ × WeightedTopology r ↦ p.2.internalWeights).sum.sum =
            (L.map fun p : ℝ × WeightedTopology r ↦ p.2.internalWeights.sum).sum := fun L ↦ by
        induction L with | nil => simp | cons _ _ ihl =>
          simp only [List.map_cons, List.sum_cons, Multiset.sum_add, ihl]
      simp only [hconv] at hm1 hm2
      rw [← hm1, hf1_sum, ← hm2, hF₁_leaf_iw, add_zero, add_comm]
    have hT_wpl : (T.map fun t ↦ t.internalWeights.sum).sum =
        ((ds_r.map fun p ↦ (p.1 : ℝ) * p.2).sum + ((D : ℝ) + 1) * cs_b.sum) := by
      rw [list_sum_weightedPathLength T,
        (hdp_T.map fun p : ℕ × ℝ ↦ (p.1 : ℝ) * p.2).sum_eq, List.map_append,
        List.sum_append, List.map_map, Function.comp_def]
      congr 1; simpa [Nat.cast_add, Nat.cast_one] using list_mul_const_sum (((D + 1 : ℕ) : ℝ)) cs_b
    have hT''_wpl : (T''.map fun t ↦ t.internalWeights.sum).sum =
        (r_new.map fun p ↦ (p.1 : ℝ) * p.2).sum + (D : ℝ) * cs₀_w := by
      rw [list_sum_weightedPathLength T'', hT''_dp,
        (hds_new_perm.map fun p : ℕ × ℝ ↦ (p.1 : ℝ) * p.2).sum_eq,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [hFH_iw, hT_wpl]
    have hle_final : cs₀_w + (T''.map fun t ↦ t.internalWeights.sum).sum ≤
        (ds_r.map fun p ↦ (p.1 : ℝ) * p.2).sum + ((D : ℝ) + 1) * cs_b.sum := by
      rw [hT''_wpl]
      have hsum_exch' : (r_new.map fun p ↦ (p.1 : ℝ) * p.2).sum + ((D : ℝ) + 1) * cs₀_w ≤
          (ds_r.map fun p ↦ (p.1 : ℝ) * p.2).sum + ((D : ℝ) + 1) * cs_b.sum := by
        simpa [Nat.cast_add, Nat.cast_one, cs₀_w] using hsum_exch
      linarith
    linarith

/-! #### Prefix Cut Forest Construction for `W_T` -/

private noncomputable def cutForestAux {r : ℕ} (t : PlanarLabeledTree r ℝ) (v : List (Fin r))
    (S : Finset (List (Fin r))) : List (PlanarLabeledTree r ℝ) :=
  PlanarLabeledTree.rec
    (fun a _ _ ↦ [.leaf a])
    (fun cs ih v S ↦ if v ∈ S then [.node cs] else (List.ofFn fun i ↦ ih i (v ++ [i]) S).flatten)
    t v S

private theorem cutForestAux_leaf {r : ℕ} (a : ℝ) (v : List (Fin r))
    (S : Finset (List (Fin r))) : cutForestAux (.leaf a) v S = [.leaf a] := rfl

private theorem cutForestAux_node_mem {r : ℕ} (cs : Fin r → PlanarLabeledTree r ℝ)
    (v : List (Fin r)) (S : Finset (List (Fin r))) (hv : v ∈ S) :
    cutForestAux (.node cs) v S = [PlanarLabeledTree.node cs] := by
  change (if v ∈ S then [PlanarLabeledTree.node cs] else _) = _; simp [hv]

private theorem cutForestAux_node_notMem {r : ℕ} (cs : Fin r → PlanarLabeledTree r ℝ)
    (v : List (Fin r)) (S : Finset (List (Fin r))) (hv : v ∉ S) :
    cutForestAux (.node cs) v S =
      (List.ofFn fun i : Fin r ↦ cutForestAux (cs i) (v ++ [i]) S).flatten := by
  dsimp only [cutForestAux]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]

private theorem subtreeAt_append {r : ℕ} {α : Type*} (t : PlanarLabeledTree r α)
    (u p : List (Fin r)) : t.subtreeAt (u ++ p) = (t.subtreeAt u).subtreeAt p := by
  induction u generalizing t with
  | nil => simp [PlanarLabeledTree.subtreeAt_nil]
  | cons i u ih =>
    cases t with
    | leaf a => cases p <;> rfl
    | node cs => exact ih (cs i)

private theorem internalAddrs_append_mem {r : ℕ} {α : Type*} (t : PlanarLabeledTree r α)
    (u p : List (Fin r)) (hup : u ++ p ∈ t.internalAddrs) : u ∈ t.internalAddrs := by
  induction u generalizing t with
  | nil => cases t with | leaf _ => simp at hup | node cs => exact Finset.mem_insert_self _ _
  | cons i u ih =>
    cases t with
    | leaf _ => simp at hup
    | node cs =>
      rw [List.cons_append] at hup
      rw [PlanarLabeledTree.cons_mem_internalAddrs_node] at hup ⊢
      exact ih (cs i) hup

private theorem finset_biUnion_val_eq_sum {r : ℕ} {γ : Type*} [DecidableEq γ]
    (s : Finset (Fin r)) (f : Fin r → Finset γ)
    (hs : (s : Set (Fin r)).PairwiseDisjoint f) : (s.biUnion f).val = ∑ i ∈ s, (f i).val := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.union_val, Finset.sum_insert ha]
    have hdj : Disjoint (f a).val (s.biUnion f).val := Finset.disjoint_val.mpr
      ((Finset.disjoint_biUnion_right (f a) s f).2 fun b hb ↦
        hs (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb)))
    have hun : (f a).val ∪ (s.biUnion f).val = (f a).val + (s.biUnion f).val := by
      ext x; rw [Multiset.count_union, Multiset.count_add]
      by_cases hx : x ∈ (f a).val
      · have h0 : Multiset.count x (s.biUnion f).val = 0 :=
          Multiset.count_eq_zero.mpr fun h' ↦ Multiset.disjoint_left.mp hdj hx h'
        rw [h0, add_zero, Nat.max_eq_left (Nat.zero_le _)]
      · simp [Multiset.count_eq_zero.mpr hx]
    rw [hun, ih (hs.subset (Finset.subset_insert a s))]

private theorem internalWeights_eq_map_internalAddrs {r : ℕ} (t : PlanarLabeledTree r ℝ) :
    t.internalWeights = t.internalAddrs.val.map fun u ↦ (t.subtreeAt u).totalWeight := by
  induction t with
  | leaf a => simp
  | node cs ih =>
    rw [PlanarLabeledTree.internalWeights_node, PlanarLabeledTree.internalAddrs_node,
      Finset.insert_val_of_notMem (by simp), Multiset.map_cons, PlanarLabeledTree.subtreeAt_nil]
    congr 1; classical
    have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        fun i : Fin r ↦ (cs i).internalAddrs.image (i :: ·) := by
      intro i _ j _ hij; refine Finset.disjoint_left.mpr fun w hi hj ↦ ?_
      rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨_, _, h⟩; injection h with h'; exact hij h'.symm
    rw [finset_biUnion_val_eq_sum Finset.univ _ hdisj, PlanarLabeledTree.multiset_map_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.image_val_of_injOn (fun _ _ _ _ h ↦ List.cons_injective h), Multiset.map_map, ih i]
    rfl

private theorem totalWeight_le_height_lt_of_strictPrefix {r : ℕ} (t : PlanarLabeledTree r ℝ)
    (ht : ∀ x ∈ t.leafList, 0 ≤ x) {p u : List (Fin r)}
    (hu : u ∈ t.internalAddrs) (hp : p <+: u) (hne : p ≠ u) :
    (t.subtreeAt u).totalWeight ≤ (t.subtreeAt p).totalWeight ∧
    (t.subtreeAt u).pHeight < (t.subtreeAt p).pHeight := by
  have hstep : ∀ (q : List (Fin r)) (i : Fin r), q ++ [i] ∈ t.internalAddrs →
      (t.subtreeAt (q ++ [i])).totalWeight ≤ (t.subtreeAt q).totalWeight ∧
      (t.subtreeAt (q ++ [i])).pHeight < (t.subtreeAt q).pHeight := by
    intro q i hmem
    have hq_mem : q ∈ t.internalAddrs := internalAddrs_append_mem t q [i] hmem
    have hsub_nn : ∀ (q' : List (Fin r)) (t' : PlanarLabeledTree r ℝ),
        (∀ x ∈ t'.leafList, 0 ≤ x) → q' ∈ t'.internalAddrs →
        ∀ x ∈ (t'.subtreeAt q').leafList, 0 ≤ x := by
      intro q'; induction q' with
      | nil => intro t' ht' _ x hx; rw [PlanarLabeledTree.subtreeAt_nil] at hx; exact ht' x hx
      | cons j q' ihq =>
        intro t' ht' hq' x hx
        cases t' with
        | leaf _ => simp at hq'
        | node cs =>
          rw [PlanarLabeledTree.cons_mem_internalAddrs_node] at hq'
          rw [PlanarLabeledTree.subtreeAt_node_cons] at hx
          exact ihq (cs j) (fun y hy ↦ ht' y (by
            rw [PlanarLabeledTree.leafList_node, List.mem_flatten]
            exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, hy⟩)) hq' x hx
    have hsub_int : ∀ (q' : List (Fin r)) (t' : PlanarLabeledTree r ℝ),
        q' ++ [i] ∈ t'.internalAddrs → [i] ∈ (t'.subtreeAt q').internalAddrs := by
      intro q'; induction q' with
      | nil => intro t' ht'; simpa using ht'
      | cons j q' ihq =>
        intro t' ht'
        cases t' with
        | leaf _ => simp at ht'
        | node cs =>
          rw [List.cons_append, PlanarLabeledTree.cons_mem_internalAddrs_node] at ht'
          rw [PlanarLabeledTree.subtreeAt_node_cons]
          exact ihq (cs j) ht'
    rw [subtreeAt_append]
    cases htu : t.subtreeAt q with
    | leaf _ => have hi := hsub_int q t hmem; simp [htu] at hi
    | node cs =>
      have hnn_q := hsub_nn q t ht hq_mem
      simp only [PlanarLabeledTree.subtreeAt_node_cons, PlanarLabeledTree.subtreeAt_nil,
        PlanarLabeledTree.totalWeight_node, PlanarLabeledTree.pHeight_node]
      have hnn : ∀ j : Fin r, 0 ≤ (cs j).totalWeight := fun j ↦
        PlanarLabeledTree.totalWeight_nonneg fun x hx ↦ hnn_q x (by
          rw [htu, PlanarLabeledTree.leafList_node, List.mem_flatten]
          exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, hx⟩)
      exact ⟨Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i),
        Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ (cs j).pHeight) (Finset.mem_univ i))⟩
  obtain ⟨s, rfl⟩ := hp; have hs_ne : s ≠ [] := fun h ↦ hne (by simp [h])
  induction s using List.reverseRecOn with
  | nil => exact absurd rfl hs_ne
  | append_singleton s' i ih =>
    rcases eq_or_ne s' [] with rfl | hs'
    · simpa using hstep p i hu
    · have hu' : (p ++ s') ++ [i] ∈ t.internalAddrs := by simpa [List.append_assoc] using hu
      have hp_s' : p ++ s' ∈ t.internalAddrs := internalAddrs_append_mem t (p ++ s') [i] hu'
      have h1 := hstep (p ++ s') i hu'
      have h2 := ih hp_s' (fun h ↦ by
        have hlen := congrArg List.length h.symm
        simp only [List.length_append] at hlen
        exact hs' (List.length_eq_zero_iff.mp (by omega))) hs'
      simpa [List.append_assoc] using And.intro (h1.1.trans h2.1) (h1.2.trans h2.2)

private theorem cutForestAux_props {r : ℕ} (t : PlanarLabeledTree r ℝ) (v : List (Fin r))
    (S : Finset (List (Fin r)))
    (hdown : ∀ u₁ u₂, u₁ ∈ t.internalAddrs → (v ++ u₁) ∈ S → u₁ <+: u₂ →
      u₂ ∈ t.internalAddrs → (v ++ u₂) ∈ S) :
    ((cutForestAux t v S).map PlanarLabeledTree.leafList).flatten = t.leafList ∧
    ((cutForestAux t v S).map PlanarLabeledTree.internalCount).sum =
      (t.internalAddrs.filter fun u ↦ (v ++ u) ∈ S).card ∧
    ((cutForestAux t v S).map fun u ↦ u.internalWeights.sum).sum =
      ((t.internalAddrs.filter fun u ↦ (v ++ u) ∈ S).val.map
        fun u ↦ (t.subtreeAt u).totalWeight).sum := by
  classical
  induction t generalizing v with
  | leaf a => simp [cutForestAux_leaf]
  | node cs ih =>
    by_cases hv : v ∈ S
    · have hfilt : ((PlanarLabeledTree.node cs).internalAddrs.filter fun u ↦ (v ++ u) ∈ S) =
          (PlanarLabeledTree.node cs).internalAddrs := by
        ext u; refine ⟨fun h ↦ (Finset.mem_filter.mp h).1, fun hu ↦ Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
        exact hdown [] u (PlanarLabeledTree.nil_mem_internalAddrs_node cs)
          (by simpa using hv) List.nil_prefix hu
      rw [cutForestAux_node_mem cs v S hv, hfilt]
      refine ⟨by simp, ?_, ?_⟩
      · simp only [List.map_singleton, List.sum_singleton, PlanarLabeledTree.card_internalAddrs]
      · simpa using congrArg Multiset.sum (internalWeights_eq_map_internalAddrs (.node cs))
    · have hih : ∀ i : Fin r,
          ((cutForestAux (cs i) (v ++ [i]) S).map PlanarLabeledTree.leafList).flatten =
            (cs i).leafList ∧
          ((cutForestAux (cs i) (v ++ [i]) S).map PlanarLabeledTree.internalCount).sum =
            ((cs i).internalAddrs.filter fun u ↦ ((v ++ [i]) ++ u) ∈ S).card ∧
          ((cutForestAux (cs i) (v ++ [i]) S).map fun u ↦ u.internalWeights.sum).sum =
            (((cs i).internalAddrs.filter fun u ↦ ((v ++ [i]) ++ u) ∈ S).val.map
              fun u ↦ ((cs i).subtreeAt u).totalWeight).sum := fun i ↦
        ih i (v ++ [i]) fun u₁ u₂ hu₁ hS hu₁₂ hu₂ ↦ by
          simpa [List.append_assoc] using hdown (i :: u₁) (i :: u₂)
            ((PlanarLabeledTree.cons_mem_internalAddrs_node cs i u₁).mpr hu₁)
            (by simpa [List.append_assoc] using hS) (List.cons_prefix_cons.mpr ⟨rfl, hu₁₂⟩)
            ((PlanarLabeledTree.cons_mem_internalAddrs_node cs i u₂).mpr hu₂)
      rw [cutForestAux_node_notMem cs v S hv]
      have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint fun i : Fin r ↦
          ((cs i).internalAddrs.filter fun u ↦ ((v ++ [i]) ++ u) ∈ S).image (i :: ·) := by
        intro i _ j _ hij; refine Finset.disjoint_left.mpr fun w hi hj ↦ ?_
        rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hj with ⟨_, _, h⟩; injection h with h'; exact hij h'.symm
      have hfilt_eq : ((PlanarLabeledTree.node cs).internalAddrs.filter fun u ↦ (v ++ u) ∈ S) =
          Finset.univ.biUnion fun i : Fin r ↦
            ((cs i).internalAddrs.filter fun u ↦ ((v ++ [i]) ++ u) ∈ S).image (i :: ·) := by
        ext u; simp only [Finset.mem_filter, PlanarLabeledTree.internalAddrs_node,
          Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨rfl | ⟨i, w, hw, rfl⟩, huv⟩
          · exact absurd (by simpa using huv) hv
          · exact ⟨i, w, ⟨hw, by simpa [List.append_assoc] using huv⟩, rfl⟩
        · rintro ⟨i, w, ⟨hw, hvw⟩, rfl⟩
          exact ⟨Or.inr ⟨i, w, hw, rfl⟩, by simpa [List.append_assoc] using hvw⟩
      refine ⟨?_, ?_, ?_⟩
      · have hmap : ∀ {m : ℕ} (g : Fin m → List (PlanarLabeledTree r ℝ)),
            ((List.ofFn g).flatten.map PlanarLabeledTree.leafList).flatten =
            (List.ofFn fun i ↦ ((g i).map PlanarLabeledTree.leafList).flatten).flatten := by
          intro m g; induction m with | zero => simp | succ m ihm =>
            simp only [List.ofFn_succ, List.flatten_cons, List.map_append, List.flatten_append,
              ihm fun j ↦ g j.succ]
        rw [hmap, PlanarLabeledTree.leafList_node]
        exact congrArg List.flatten (congrArg List.ofFn (funext fun i ↦ (hih i).1))
      · rw [hfilt_eq, Finset.card_biUnion hdisj, List.map_flatten, List.sum_flatten, List.map_ofFn]
        have hsum_of : ((List.ofFn (List.map PlanarLabeledTree.internalCount ∘
            fun i ↦ cutForestAux (cs i) (v ++ [i]) S)).map List.sum).sum =
            ∑ i : Fin r, ((cutForestAux (cs i) (v ++ [i]) S).map
              PlanarLabeledTree.internalCount).sum := by
          rw [List.map_ofFn]; exact UnlabeledTopology.list_sum_ofFn _
        rw [hsum_of]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(hih i).2.1, Finset.card_image_of_injective _ (fun _ _ h ↦ List.cons_injective h)]
      · rw [hfilt_eq, List.map_flatten, List.sum_flatten, List.map_ofFn]
        have hsum_of : ((List.ofFn ((List.map fun u : PlanarLabeledTree r ℝ ↦
            u.internalWeights.sum) ∘ fun i ↦ cutForestAux (cs i) (v ++ [i]) S)).map List.sum).sum =
            ∑ i : Fin r, ((cutForestAux (cs i) (v ++ [i]) S).map
              fun u ↦ u.internalWeights.sum).sum := by
          rw [List.map_ofFn]; exact UnlabeledTopology.list_sum_ofFn _
        rw [hsum_of]
        have hsum_biu : ((Finset.univ.biUnion fun i : Fin r ↦
            ((cs i).internalAddrs.filter fun u ↦ ((v ++ [i]) ++ u) ∈ S).image (i :: ·)).val.map
            fun u ↦ ((PlanarLabeledTree.node cs).subtreeAt u).totalWeight).sum =
            ∑ i : Fin r, (((cs i).internalAddrs.filter fun u ↦ ((v ++ [i]) ++ u) ∈ S).val.map
              fun u ↦ ((cs i).subtreeAt u).totalWeight).sum := by
          simp only [Finset.sum_map_val, Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h)]; rfl
        rw [hsum_biu]; exact Finset.sum_congr rfl fun i _ ↦ (hih i).2.2

private theorem exists_cutForest_prefix {r : ℕ} (t : PlanarLabeledTree r ℝ)
    (ht : ∀ x ∈ t.leafList, 0 ≤ x) {k : ℕ} (hk : k ≤ t.internalCount) :
    ∃ T_k : List (PlanarLabeledTree r ℝ),
      (T_k.map PlanarLabeledTree.leafList).flatten = t.leafList ∧
      (T_k.map PlanarLabeledTree.internalCount).sum = k ∧
      (T_k.map fun u ↦ u.internalWeights.sum).sum =
        ((WeightedTopology.mk t).weightSeq.take k).sum := by
  classical
  let leKey : List (Fin r) → List (Fin r) → Prop := fun u v ↦
    (t.subtreeAt u).totalWeight < (t.subtreeAt v).totalWeight ∨
    ((t.subtreeAt u).totalWeight = (t.subtreeAt v).totalWeight ∧
      (t.subtreeAt u).pHeight ≤ (t.subtreeAt v).pHeight)
  have hle_trans : ∀ u v w, leKey u v → leKey v w → leKey u w := by
    rintro u v w (h1 | ⟨e1, h1⟩) (h2 | ⟨e2, h2⟩)
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩
  have hle_tot : ∀ u v, leKey u v ∨ leKey v u := by
    intro u v; rcases lt_trichotomy (t.subtreeAt u).totalWeight (t.subtreeAt v).totalWeight with
      h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (t.subtreeAt u).pHeight (t.subtreeAt v).pHeight with hh | hh
      · exact Or.inl (Or.inr ⟨h, hh⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hh⟩)
    · exact Or.inr (Or.inl h)
  let L : List (List (Fin r)) :=
    t.internalAddrs.toList.mergeSort (fun u v ↦ decide (leKey u v))
  have hL_perm : L.Perm t.internalAddrs.toList := List.mergeSort_perm _ _
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr t.internalAddrs.nodup_toList
  have hL_len : L.length = t.internalCount := by
    rw [hL_perm.length_eq, Finset.length_toList, t.card_internalAddrs]
  have hL_pair : L.Pairwise leKey := by
    have hp := List.pairwise_mergeSort (le := fun u v ↦ decide (leKey u v))
      (fun a b d h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact hle_trans a b d h1 h2)
      (fun a b ↦ by simp [hle_tot a b]) t.internalAddrs.toList
    exact hp.imp fun h ↦ decide_eq_true_eq.mp h
  let L_k := L.take k; let S_k : Finset (List (Fin r)) := L_k.toFinset
  have hL_k_nodup : L_k.Nodup := List.Pairwise.take hL_nodup
  have hL_k_len : L_k.length = k := List.length_take_of_le (hL_len.symm ▸ hk)
  have hdown : ∀ u₁ u₂, u₁ ∈ t.internalAddrs → u₁ ∈ S_k → u₁ <+: u₂ →
      u₂ ∈ t.internalAddrs → u₂ ∈ S_k := by
    intro u₁ u₂ _ hu₁ hpre hu₂; rcases eq_or_ne u₁ u₂ with rfl | hne
    · exact hu₁
    · have hwh := totalWeight_le_height_lt_of_strictPrefix t ht hu₂ hpre hne
      have hnot_le : ¬ leKey u₁ u₂ := by
        rintro (hlt | ⟨heq, hht⟩) <;> [exact hlt.not_ge hwh.1; exact hht.not_gt hwh.2]
      have hu₂_memL : u₂ ∈ L := hL_perm.symm.subset (Finset.mem_toList.mpr hu₂)
      obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu₁)
      obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu₂_memL
      have hik : i < k := by rw [← hL_k_len]; exact hi
      have hiu' : L[i]'(by omega) = u₁ := by
        simpa [L_k, List.getElem_take] using hiu
      have hji : j < i := by
        by_contra! hij; rcases eq_or_lt_of_le hij with rfl | hlt
        · exact hne (hiu'.symm.trans hju)
        · exact hnot_le (by
            have := (List.pairwise_iff_getElem.mp hL_pair) _ _ (by omega) hj hlt
            simpa [hiu', hju] using this)
      exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr
        ⟨j, by rw [hL_k_len]; omega, by simp [L_k, List.getElem_take, hju]⟩)
  have hcut := cutForestAux_props t [] S_k (by simpa using hdown)
  have hfilt_eq : (t.internalAddrs.filter fun u ↦ [] ++ u ∈ S_k) = S_k := by
    ext u; simp only [List.nil_append, Finset.mem_filter, and_iff_right_iff_imp]
    intro hu; exact Finset.mem_toList.mp (hL_perm.subset (List.mem_of_mem_take
      (List.mem_toFinset.mp hu)))
  have hcard : S_k.card = k := by rw [List.toFinset_card_of_nodup hL_k_nodup, hL_k_len]
  have hsum_val : (S_k.val.map fun u ↦ (t.subtreeAt u).totalWeight).sum =
      (L_k.map fun u ↦ (t.subtreeAt u).totalWeight).sum := by
    have hp : (S_k.val : Multiset (List (Fin r))) = (L_k : Multiset (List (Fin r))) := by
      simp [S_k, List.toFinset_val, List.Nodup.dedup hL_k_nodup]
    rw [hp, Multiset.map_coe, Multiset.sum_coe]
  have hw_perm : (L.map fun u ↦ (t.subtreeAt u).totalWeight).Perm
      (WeightedTopology.mk t).weightSeq := by
    rw [← Multiset.coe_eq_coe, WeightedTopology.weightSeq_coe, WeightedTopology.internalWeights_mk,
      internalWeights_eq_map_internalAddrs, ← Finset.coe_toList t.internalAddrs,
      ← Multiset.map_coe]
    exact congrArg (Multiset.map _) (Multiset.coe_eq_coe.mpr hL_perm)
  have hw_pair : (L.map fun u ↦ (t.subtreeAt u).totalWeight).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr
      (hL_pair.imp fun h ↦ by rcases h with hlt | ⟨heq, _⟩; exacts [hlt.le, heq.le])
  have hw_eq : L.map (fun u ↦ (t.subtreeAt u).totalWeight) = (WeightedTopology.mk t).weightSeq :=
    hw_perm.eq_of_pairwise' hw_pair (WeightedTopology.weightSeq_sorted _)
  have hcut1 : (cutForestAux t [] S_k |>.map PlanarLabeledTree.internalCount).sum = k := by
    have h1 := hcut.2.1; simp only [List.nil_append] at h1; simp only [List.nil_append] at hfilt_eq
    rw [hfilt_eq, hcard] at h1; exact h1
  have hcut2 : (cutForestAux t [] S_k |>.map fun u ↦ u.internalWeights.sum).sum =
      ((WeightedTopology.mk t).weightSeq.take k).sum := by
    have h2 := hcut.2.2; simp only [List.nil_append] at h2; simp only [List.nil_append] at hfilt_eq
    rw [hfilt_eq, hsum_val] at h2; dsimp only [L_k] at h2
    rw [List.map_take, hw_eq] at h2; exact h2
  exact ⟨cutForestAux t [] S_k, hcut.1, hcut1, hcut2⟩

/-! #### Glassey–Karp Majorization Lemma (Forward & Backward) -/

/-- Forward direction of Glassey–Karp Lemma 1 (`\label{lemma:hu_majorization}`): if `W_S` is a
weighted $r$-furcating $H$-tree (`r ≥ 2`) on nonnegative leaf weights `c`, and `W_T` is any
weighted $r$-furcating topology with the same leaf weight multiset `(c : Multiset ℝ)`, then
`ListWeakSupermajorizedBy W_T.weightSeq W_S.weightSeq` (`ω(W_T) ≺^w ω(W_S)`). -/
theorem weighted_hu_majorization_forward {r : ℕ} {c : List ℝ} {W_S W_T : WeightedTopology r}
    (hr : 2 ≤ r) (hc : ∀ x ∈ c, 0 ≤ x) (hS : IsWeightedHTree r c W_S)
    (hT : W_T.leafWeights = (c : Multiset ℝ)) :
    ListWeakSupermajorizedBy W_T.weightSeq W_S.weightSeq := by
  have hS_lw := hS.leafWeights_eq; rw [isWeightedHTree_def] at hS; rcases hS with ⟨_, w, hsteps⟩
  have hlen_S : c.length = w * (r - 1) + 1 := by
    have hl := weightedHuffmanSteps_length (by omega : 1 ≤ r) hsteps
    rw [List.length_singleton, weightedLeafForest_length] at hl; omega
  have hlen_T_w : W_T.shape.internalCount = w := by
    have hlc := W_T.shape.leafCount_eq_internalCount_mul_add_one (by omega : 1 ≤ r)
    have hcard : W_T.shape.leafCount = c.length := by
      rw [← W_T.card_leafWeights, hT, Multiset.coe_card]
    have : W_T.shape.internalCount * (r - 1) = w * (r - 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) this
  have hlen_WS : W_S.shape.internalCount = w := by
    have hlc := W_S.shape.leafCount_eq_internalCount_mul_add_one (by omega : 1 ≤ r)
    have hcard : W_S.shape.leafCount = c.length := by
      rw [← W_S.card_leafWeights, hS_lw, Multiset.coe_card]
    have : W_S.shape.internalCount * (r - 1) = w * (r - 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) this
  rw [listWeakSupermajorizedBy_def]
  refine ⟨by rw [W_T.weightSeq_length, W_S.weightSeq_length, hlen_T_w, hlen_WS], fun k ↦ ?_⟩
  rw [W_S.weightSeq_mergeSort_eq, W_T.weightSeq_mergeSort_eq]
  have hle_prefix : ∀ k' ≤ w, (W_S.weightSeq.take k').sum ≤ (W_T.weightSeq.take k').sum := by
    intro k' hk'
    obtain ⟨F_k, hFk_steps, hFk_sum⟩ :=
      weightedHuffmanSteps_split_weightSeq (by omega) hc hk' hsteps
    induction W_T using WeightedTopology.ind_mk with | h t =>
      rw [WeightedTopology.leafWeights_mk] at hT
      have ht_nn : ∀ x ∈ t.leafList, 0 ≤ x := fun x hx ↦
        hc x (Multiset.mem_coe.mp (hT ▸ (Multiset.mem_coe.mpr hx)))
      have hk_ic : k' ≤ t.internalCount := by
        have htw : (WeightedTopology.mk t).shape.internalCount = w := hlen_T_w
        rw [← htw] at hk'
        simpa [WeightedTopology.shape_mk, UnlabeledTopology.internalCount_mk] using hk'
      obtain ⟨T_k, hTk_ll, hTk_ic, hTk_iw⟩ := exists_cutForest_prefix t ht_nn hk_ic
      have hF₀ : ∀ p ∈ weightedLeafForest r c,
          p.1 = p.2.totalWeight ∧ 0 ≤ p.1 ∧ p.2.internalWeights = 0 := fun p hp ↦ by
        rw [weightedLeafForest_def, List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
        exact ⟨by simp, hc a ha, by simp⟩
      have hT_nn' : ∀ u ∈ T_k, ∀ x ∈ u.leafList, 0 ≤ x := fun u hu x hx ↦
        ht_nn x (hTk_ll ▸ List.mem_flatten.mpr ⟨u.leafList, List.mem_map.mpr ⟨u, hu, rfl⟩, hx⟩)
      have hT_perm : (T_k.map PlanarLabeledTree.leafList).flatten.Perm
          ((weightedLeafForest r c).map Prod.fst) := by
        rw [hTk_ll, weightedLeafForest_map_fst]
        exact Multiset.coe_eq_coe.mp (hT : (t.leafList : Multiset ℝ) = (c : Multiset ℝ))
      have hmin := huffmanForest_min_internalWeights hr _ _ T_k hFk_steps hF₀ hT_nn' hT_perm hTk_ic
      change (W_S.weightSeq.take k').sum ≤ ((WeightedTopology.mk t).weightSeq.take k').sum
      linarith [hFk_sum, hTk_iw]
  rcases le_or_gt k w with hkw | hkw
  · exact hle_prefix k hkw
  · rw [List.take_of_length_le (by rw [W_S.weightSeq_length, hlen_WS]; omega),
      List.take_of_length_le (by rw [W_T.weightSeq_length, hlen_T_w]; omega)]
    simpa [List.take_of_length_le (by rw [W_S.weightSeq_length, hlen_WS]),
      List.take_of_length_le (by rw [W_T.weightSeq_length, hlen_T_w])] using hle_prefix w le_rfl


end Papers.arxiv_2602_07426
