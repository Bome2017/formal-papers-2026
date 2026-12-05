module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18317.LogicAndBlobs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Induced Minors and Packings in the Blob Graph (`arXiv:2602.18317`, Section 4)

Formalizes the structural results on the blob graph $G^\circ$ from Section 4 of
`arXiv:2602.18317`:

* **Theorem 3 (`thm:blobimfree`, `main.tex:773-803`)**: for any graph $H$ whose every connected
  component is a hole (induced cycle of length $\ge 4$), $G$ contains $H$ as an induced minor if
  and only if $G^\circ$ contains $H$ as an induced minor. The $s = 1$ base case (Gartland et al.,
  STOC 2021) is proved unconditionally from first principles via a minimum-cardinality shrinking
  argument.

## Main definitions

* `Papers.arxiv_2602_18317.SetsTouch`: two vertex sets intersect or have a crossing edge.
* `Papers.arxiv_2602_18317.EveryComponentIsHole`: every connected component of $H$ is a hole.
* `Papers.arxiv_2602_18317.singletonBlobEmbedding`: induced-subgraph embedding
  $G \hookrightarrow G^\circ$.

## Main results

* `Papers.arxiv_2602_18317.theorem_blob_induced_minor_iff`: Theorem 3 (`thm:blobimfree`).
* `Papers.arxiv_2602_18317.exists_sFoldCycle_model_of_finBlobGraph_induce`: extraction of an
  $s C_t$ induced-minor model in $G$ from one in an induced subgraph of `finBlobGraph G`.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph

/-! ### 1. Touching Sets, Blob Adjacency, and Basic Embeddings -/

section BlobBasics

variable {V W : Type*}

/-- Two vertex sets touch in `G` if they intersect or have a crossing edge in `G`. -/
def SetsTouch (G : SimpleGraph V) (A B : Set V) : Prop :=
  (A ∩ B).Nonempty ∨ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

/-- Characterization of `SetsTouch`. -/
theorem setsTouch_iff {G : SimpleGraph V} {A B : Set V} :
    SetsTouch G A B ↔ (A ∩ B).Nonempty ∨ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y :=
  Iff.rfl

/-- `SetsTouch` is symmetric. -/
theorem SetsTouch.symm {G : SimpleGraph V} {A B : Set V} (h : SetsTouch G A B) :
    SetsTouch G B A := by
  rcases h with ⟨v, hvA, hvB⟩ | ⟨x, hxA, y, hyB, hxy⟩
  · exact Or.inl ⟨v, hvB, hvA⟩
  · exact Or.inr ⟨y, hyB, x, hxA, hxy.symm⟩

/-- `SetsTouch` is monotone in both set arguments. -/
theorem SetsTouch.mono {G : SimpleGraph V} {A A' B B' : Set V}
    (h : SetsTouch G A B) (hA : A ⊆ A') (hB : B ⊆ B') : SetsTouch G A' B' := by
  rcases h with ⟨v, hvA, hvB⟩ | ⟨x, hxA, y, hyB, hxy⟩
  · exact Or.inl ⟨v, hA hvA, hB hvB⟩
  · exact Or.inr ⟨x, hA hxA, y, hB hyB, hxy⟩

/-- Adjacency in `blobGraph G` expressed via `SetsTouch`. -/
theorem blobGraph_adj_iff_setsTouch {G : SimpleGraph V} {X Y : BlobVertex G} :
    (blobGraph G).Adj X Y ↔ X ≠ Y ∧ SetsTouch G X.1 Y.1 :=
  blobGraph_adj_iff

/-- Adjacency in `finBlobGraph G` expressed via `SetsTouch`. -/
theorem finBlobGraph_adj_iff_setsTouch {G : SimpleGraph V} {X Y : FinBlobVertex G} :
    (finBlobGraph G).Adj X Y ↔ X ≠ Y ∧ SetsTouch G (X.1 : Set V) (Y.1 : Set V) :=
  finBlobGraph_adj_iff

/-- Every graph `G` embeds as an induced subgraph into `blobGraph G` via singleton blobs. -/
def singletonBlobEmbedding (G : SimpleGraph V) : G ↪g blobGraph G where
  toFun v := ⟨{v}, by
    rw [connected_iff]
    exact ⟨Preconnected.of_subsingleton, ⟨⟨v, Set.mem_singleton v⟩⟩⟩⟩
  inj' u v h := by
    have hs : ({u} : Set V) = {v} := congrArg Subtype.val h
    exact Set.singleton_eq_singleton_iff.mp hs
  map_rel_iff' := by
    intro u v
    rw [blobGraph_adj_iff]
    constructor
    · rintro ⟨hne, ⟨z, hz1, hz2⟩ | ⟨x, hx, y, hy, hxy⟩⟩
      · have huv : u = v := (Set.mem_singleton_iff.mp hz1).symm.trans (Set.mem_singleton_iff.mp hz2)
        exact absurd (by subst huv; rfl) hne
      · have hx' : x = u := Set.mem_singleton_iff.mp hx
        have hy' : y = v := Set.mem_singleton_iff.mp hy
        rwa [hx', hy'] at hxy
    · intro huv
      refine ⟨fun h ↦ huv.ne (Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val h)),
        Or.inr ⟨u, Set.mem_singleton u, v, Set.mem_singleton v, huv⟩⟩

/-- Canonical induced-subgraph embedding of `finBlobGraph G` into `blobGraph G`. -/
def finBlobGraphEmbedding (G : SimpleGraph V) : finBlobGraph G ↪g blobGraph G where
  toFun X := ⟨(X.1 : Set V), X.2⟩
  inj' X Y h := Subtype.ext (Finset.coe_inj.mp (congrArg Subtype.val h))
  map_rel_iff' := by
    intro X Y
    rw [blobGraph_adj_iff_setsTouch, finBlobGraph_adj_iff_setsTouch]
    refine and_congr_left' ?_
    constructor <;> intro h heq
    · exact h (by subst heq; rfl)
    · exact h (Subtype.ext (Finset.coe_inj.mp (congrArg Subtype.val heq)))

/-- The union of a connected family of blobs induces a connected subgraph of `G`. -/
theorem connected_biUnion_of_blobGraph_connected {G : SimpleGraph V} {ℬ : Set (BlobVertex G)}
    (hℬ : ((blobGraph G).induce ℬ).Connected) :
    (G.induce (⋃ X ∈ ℬ, X.1)).Connected := by
  let U : Set V := ⋃ X ∈ ℬ, X.1
  have hmem_sub : ∀ {X : BlobVertex G}, X ∈ ℬ → X.1 ⊆ U :=
    fun {X} hX v hv ↦ Set.mem_iUnion₂.mpr ⟨X, hX, hv⟩
  obtain ⟨⟨X₀, hX₀⟩⟩ := hℬ.nonempty
  obtain ⟨⟨v₀, hv₀⟩⟩ := X₀.2.nonempty
  rw [connected_iff]
  refine ⟨?_, ⟨⟨v₀, hmem_sub hX₀ hv₀⟩⟩⟩
  have hwalk_reach : ∀ {A B : ↥ℬ} (w : ((blobGraph G).induce ℬ).Walk A B)
      (a b : ↥U), a.1 ∈ A.1.1 → b.1 ∈ B.1.1 → (G.induce U).Reachable a b := by
    intro A B w
    induction w with
    | @nil A =>
      intro a b ha hb
      obtain ⟨p⟩ := A.1.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩
      let ι : G.induce A.1.1 →g G.induce U :=
        { toFun := fun z ↦ ⟨z.1, hmem_sub A.2 z.2⟩, map_rel' := fun h ↦ h }
      exact ⟨p.map ι⟩
    | @cons A B C hAB w' ih =>
      intro a c ha hc
      obtain ⟨⟨b₀, hb₀⟩⟩ := B.1.2.nonempty
      have hAB_conn : (G.induce (A.1.1 ∪ B.1.1)).Connected := blobGraph_adj_connected hAB
      obtain ⟨p⟩ := hAB_conn ⟨a.1, Or.inl ha⟩ ⟨b₀, Or.inr hb₀⟩
      let ι : G.induce (A.1.1 ∪ B.1.1) →g G.induce U :=
        { toFun := fun z ↦ ⟨z.1, z.2.elim (fun h ↦ hmem_sub A.2 h) (fun h ↦ hmem_sub B.2 h)⟩
          map_rel' := fun h ↦ h }
      have h1 : (G.induce U).Reachable a ⟨b₀, hmem_sub B.2 hb₀⟩ := ⟨p.map ι⟩
      exact h1.trans (ih ⟨b₀, hmem_sub B.2 hb₀⟩ c hb₀ hc)
  intro a b
  rcases Set.mem_iUnion₂.mp a.2 with ⟨A, hA, haA⟩
  rcases Set.mem_iUnion₂.mp b.2 with ⟨B, hB, hbB⟩
  obtain ⟨w⟩ := hℬ ⟨A, hA⟩ ⟨B, hB⟩
  exact hwalk_reach w a b haA hbB

end BlobBasics

/-! ### 2. Single-Cycle Case (`s = 1`, Gartland et al., STOC 2021) -/

section SingleCycleBlob

variable {V : Type*}

private lemma cycleGraph_adj_iff_succ_mod {m : ℕ} (hm : 3 ≤ m) (p q : Fin m) :
    (cycleGraph m).Adj p q ↔ (p.val + 1) % m = q.val ∨ (q.val + 1) % m = p.val := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
  have h1 : ∀ a b : Fin m, (m - a.val + b.val) % m = 1 ↔ (a.val + 1) % m = b.val := by
    intro a b
    by_cases ha : a.val + 1 < m
    · rw [Nat.mod_eq_of_lt ha]
      constructor
      · intro h
        by_cases hle : a.val ≤ b.val
        · have hsub : m - a.val + b.val = m + (b.val - a.val) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
          omega
        · have hsub : m - a.val + b.val < m := by omega
          rw [Nat.mod_eq_of_lt hsub] at h
          omega
      · intro hb
        have hsub : m - a.val + b.val = m + 1 := by omega
        rw [hsub, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
    · have ha_eq : a.val = m - 1 := by omega
      have hmod0 : (a.val + 1) % m = 0 := by
        have : a.val + 1 = m := by omega
        rw [this, Nat.mod_self]
      rw [hmod0]
      have hsub : m - a.val + b.val = b.val + 1 := by omega
      rw [hsub]
      constructor
      · intro h
        by_cases hb : b.val + 1 < m
        · rw [Nat.mod_eq_of_lt hb] at h; omega
        · have : b.val + 1 = m := by omega
          rw [this, Nat.mod_self] at h; omega
      · intro hb
        rw [hb.symm]
        exact Nat.mod_eq_of_lt (by omega)
  rw [h1 q p, h1 p q, or_comm]

private lemma fin_one_val {k : ℕ} [NeZero k] (hk : 4 ≤ k) : (1 : Fin k).val = 1 := by
  simp [Nat.mod_eq_of_lt (by omega : 1 < k)]

private lemma cycleGraph_adj_iff_add_one {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i j : Fin k) :
    (cycleGraph k).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  rw [cycleGraph_adj_iff_succ_mod (by omega)]
  have hadd : ∀ a : Fin k, (a + 1).val = (a.val + 1) % k := by
    intro a
    rw [Fin.val_add, fin_one_val hk]
  constructor
  · rintro (h | h)
    · left; exact Fin.ext (by rw [hadd]; exact h.symm)
    · right; exact Fin.ext (by rw [hadd]; exact h.symm)
  · rintro (rfl | rfl)
    · left; exact (hadd i).symm
    · right; exact (hadd j).symm

private lemma fin_add_one_ne_self {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) : i + 1 ≠ i := by
  intro h
  have hval : (i + 1).val = i.val := congrArg Fin.val h
  rw [Fin.val_add, fin_one_val hk] at hval
  by_cases hi : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · have : i.val + 1 = k := by omega
    rw [this, Nat.mod_self] at hval; omega

private lemma fin_add_two_ne_self {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) :
    (i + 1) + 1 ≠ i := by
  intro h
  have hval : ((i + 1) + 1).val = i.val := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_add, fin_one_val hk, Nat.mod_add_mod] at hval
  by_cases hi : i.val + 2 < k
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · have : i.val + 1 + 1 = k + (i.val + 2 - k) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval; omega

private lemma not_cycleGraph_adj_pred_succ {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) :
    i - 1 ≠ i + 1 ∧ ¬ (cycleGraph k).Adj (i - 1) (i + 1) := by
  have h1 : (i - 1) + 1 = i := sub_add_cancel i 1
  have hne : i - 1 ≠ i + 1 := by
    intro h
    apply fin_add_two_ne_self hk (i - 1)
    rw [h1, ← h]
  refine ⟨hne, ?_⟩
  rw [cycleGraph_adj_iff_add_one hk]
  rintro (h | h)
  · rw [h1] at h; exact fin_add_one_ne_self hk i h
  · have h3 : ((i + 1) + 1) + 1 = i := by rw [← h, h1]
    have hval : (((i + 1) + 1) + 1).val = i.val := congrArg Fin.val h3
    rw [Fin.val_add, Fin.val_add, Fin.val_add, fin_one_val hk, Nat.mod_add_mod,
      Nat.add_assoc, Nat.mod_add_mod] at hval
    by_cases hi : i.val + 3 < k
    · rw [Nat.mod_eq_of_lt hi] at hval; omega
    · have : i.val + (1 + 1 + 1) = k + (i.val + 3 - k) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval; omega

private lemma connected_induce_walk_support [DecidableEq V] {G : SimpleGraph V} {U : Set V}
    {a b : ↥U} (p : (G.induce U).Walk a b) :
    (G.induce ((p.support.map Subtype.val).toFinset : Set V)).Connected := by
  let S : Finset V := (p.support.map Subtype.val).toFinset
  have hmem : ∀ z ∈ p.support, z.1 ∈ (S : Set V) := by
    intro z hz
    simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨z, hz, rfl⟩
  have haS : a.1 ∈ (S : Set V) := hmem a p.start_mem_support
  rw [connected_iff]
  refine ⟨?_, ⟨⟨a.1, haS⟩⟩⟩
  have hreach_start : ∀ {x y : ↥U} (q : (G.induce U).Walk x y)
      (hsub : ∀ z ∈ q.support, z.1 ∈ (S : Set V)) (z : ↥U) (hz : z ∈ q.support),
      (G.induce (S : Set V)).Reachable ⟨x.1, hsub x q.start_mem_support⟩ ⟨z.1, hsub z hz⟩ := by
    intro x y q
    induction q with
    | nil =>
      intro hsub z hz
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact Reachable.refl _
    | @cons u v w huv q' ih =>
      intro hsub z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact Reachable.refl _
      · have hsub' : ∀ t ∈ q'.support, t.1 ∈ (S : Set V) :=
          fun t ht ↦ hsub t (List.mem_cons_of_mem u ht)
        have hstep : (G.induce (S : Set V)).Adj ⟨u.1, hsub u (by simp)⟩
            ⟨v.1, hsub' v q'.start_mem_support⟩ := huv
        exact hstep.reachable.trans (ih hsub' z hz')
  intro x y
  have hx : ∃ x' ∈ p.support, x'.1 = x.1 := by
    have := x.2
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at this
    exact this
  have hy : ∃ y' ∈ p.support, y'.1 = y.1 := by
    have := y.2
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at this
    exact this
  rcases hx with ⟨x', hx', hxeq⟩
  rcases hy with ⟨y', hy', hyeq⟩
  have h1 : (G.induce (S : Set V)).Reachable ⟨a.1, haS⟩ x := by
    have hr := hreach_start p hmem x' hx'
    convert hr using 1
    exact Subtype.ext hxeq.symm
  have h2 : (G.induce (S : Set V)).Reachable ⟨a.1, haS⟩ y := by
    have hr := hreach_start p hmem y' hy'
    convert hr using 1
    exact Subtype.ext hyeq.symm
  exact h1.symm.trans h2

private def blockOff {k : ℕ} (len : Fin k → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => blockOff len i + if h : i < k then len ⟨i, h⟩ else 0

private lemma blockOff_mono {k : ℕ} (len : Fin k → ℕ) {a b : ℕ} (hab : a ≤ b) :
    blockOff len a ≤ blockOff len b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma length_flatMap_finRange_take {α : Type*} {k : ℕ} (Ls : Fin k → List α) (m : ℕ)
    (hm : m ≤ k) :
    (((List.finRange k).take m).flatMap Ls).length = blockOff (fun i ↦ (Ls i).length) m := by
  induction m with
  | zero => simp [blockOff]
  | succ m ih =>
    have hlt : m < k := by omega
    have htake : (List.finRange k).take (m + 1) = (List.finRange k).take m ++ [⟨m, hlt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.flatMap_append, List.length_append, ih (by omega)]
    simp [blockOff, hlt]

private lemma length_flatMap_finRange {α : Type*} {k : ℕ} (Ls : Fin k → List α) :
    ((List.finRange k).flatMap Ls).length = blockOff (fun i ↦ (Ls i).length) k := by
  have h := length_flatMap_finRange_take Ls k le_rfl
  have htake : (List.finRange k).take k = List.finRange k := List.take_of_length_le (by simp)
  rwa [htake] at h

private lemma blockOff_add_lt {k : ℕ} (len : Fin k → ℕ) (i : Fin k) (r : Fin (len i)) :
    blockOff len i.val + r.val < blockOff len k := by
  have h1 : blockOff len i.val + r.val < blockOff len (i.val + 1) := by
    simp only [blockOff, i.isLt, dite_true, Fin.eta]
    exact Nat.add_lt_add_left r.isLt _
  exact lt_of_lt_of_le h1 (blockOff_mono len i.isLt)

private lemma flatMap_finRange_getElem {α : Type*} {k : ℕ} (Ls : Fin k → List α)
    (i : Fin k) (r : Fin (Ls i).length) :
    ((List.finRange k).flatMap Ls)[blockOff (fun j ↦ (Ls j).length) i.val + r.val]'(by
      rw [length_flatMap_finRange]; exact blockOff_add_lt (fun j ↦ (Ls j).length) i r) =
      (Ls i)[r] := by
  have hsplit : List.finRange k =
      (List.finRange k).take i.val ++ [i] ++ (List.finRange k).drop (i.val + 1) := by
    have h1 := (List.take_append_drop i.val (List.finRange k)).symm
    have h2 : (List.finRange k).drop i.val = i :: (List.finRange k).drop (i.val + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp)]
      simp
    rw [h2] at h1
    simpa [List.append_assoc] using h1
  let P := ((List.finRange k).take i.val).flatMap Ls
  let Q := ((List.finRange k).drop (i.val + 1)).flatMap Ls
  have hflat : (List.finRange k).flatMap Ls = P ++ (Ls i ++ Q) := by
    conv_lhs => rw [hsplit]
    simp [P, Q, List.flatMap_append, List.append_assoc]
  have hPlen : P.length = blockOff (fun j ↦ (Ls j).length) i.val :=
    length_flatMap_finRange_take Ls i.val (le_of_lt i.isLt)
  have hget : (P ++ (Ls i ++ Q))[P.length + r.val]'(by
      rw [List.length_append, List.length_append]; omega) = (Ls i)[r] := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left r.isLt]
    rfl
  rw [← hget]
  simp only [hflat, hPlen]

private lemma blockOff_idx_inj {k : ℕ} {len : Fin k → ℕ}
    {i j : Fin k} {r : Fin (len i)} {s : Fin (len j)}
    (h : blockOff len i.val + r.val = blockOff len j.val + s.val) :
    i = j ∧ r.val = s.val := by
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : blockOff len i.val + r.val < blockOff len (i.val + 1) := by
        simp only [blockOff, i.isLt, dite_true, Fin.eta]
        exact Nat.add_lt_add_left r.isLt _
      have h2 : blockOff len (i.val + 1) ≤ blockOff len j.val := blockOff_mono len hlt
      omega
    · have h1 : blockOff len j.val + s.val < blockOff len (j.val + 1) := by
        simp only [blockOff, j.isLt, dite_true, Fin.eta]
        exact Nat.add_lt_add_left s.isLt _
      have h2 : blockOff len (j.val + 1) ≤ blockOff len i.val := blockOff_mono len hgt
      omega
  subst hij
  exact ⟨rfl, by omega⟩

private lemma exists_blockOff_idx {k : ℕ} (len : Fin k → ℕ) (pos : ℕ)
    (hpos : pos < blockOff len k) :
    ∃ (i : Fin k) (r : Fin (len i)), blockOff len i.val + r.val = pos := by
  have haux : ∀ m ≤ k, pos < blockOff len m →
      ∃ (i : Fin k) (r : Fin (len i)), blockOff len i.val + r.val = pos := by
    intro m
    induction m with
    | zero => intro _ h; simp [blockOff] at h
    | succ m ih =>
      intro hm hlt
      have hm_lt : m < k := by omega
      simp only [blockOff, hm_lt, dite_true] at hlt
      by_cases h1 : pos < blockOff len m
      · exact ih (by omega) h1
      · have hlt' : pos < blockOff len m + len ⟨m, hm_lt⟩ := hlt
        refine ⟨⟨m, hm_lt⟩, ⟨pos - blockOff len m, by omega⟩, by dsimp only; omega⟩
  exact haux k le_rfl hpos

private lemma list_getElem_eq_of_eq {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma blockOff_succ_mod {k : ℕ} [NeZero k] (hk : 4 ≤ k) {len : Fin k → ℕ}
    (hlen : ∀ i, 0 < len i) (i : Fin k) (r : Fin (len i)) :
    (if _ : r.val + 1 < len i then
      (blockOff len i.val + r.val + 1) % blockOff len k =
        blockOff len i.val + (r.val + 1)
    else
      (blockOff len i.val + r.val + 1) % blockOff len k =
        blockOff len (i + 1).val + 0) := by
  split_ifs with hr
  · exact Nat.mod_eq_of_lt (blockOff_add_lt len i ⟨r.val + 1, hr⟩)
  · have hr_eq : r.val + 1 = len i := by have := r.isLt; omega
    have hstep : blockOff len i.val + r.val + 1 = blockOff len (i.val + 1) := by
      simp only [blockOff, i.isLt, dite_true, Fin.eta]; omega
    rw [hstep]
    by_cases hi : i.val + 1 < k
    · have hadd : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, fin_one_val hk]
        exact Nat.mod_eq_of_lt hi
      rw [hadd, Nat.add_zero]
      have hlt : blockOff len (i.val + 1) < blockOff len k := by
        have hlt1 : blockOff len (i.val + 1) < blockOff len (i.val + 2) := by
          simp only [blockOff, hi, dite_true]
          have := hlen ⟨i.val + 1, hi⟩; omega
        exact lt_of_lt_of_le hlt1 (blockOff_mono len hi)
      exact Nat.mod_eq_of_lt hlt
    · have hi_eq : i.val + 1 = k := by omega
      have hadd : (i + 1).val = 0 := by
        rw [Fin.val_add, fin_one_val hk, hi_eq, Nat.mod_self]
      rw [hi_eq, hadd, Nat.mod_self, blockOff, Nat.add_zero]

private lemma exists_hole_of_induced_path_blocks {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (hk : 4 ≤ k)
    (Ls : Fin k → List V) (hnodup : ∀ i, (Ls i).Nodup) (hne : ∀ i, 0 < (Ls i).length)
    (hpath : ∀ i (r s : Fin (Ls i).length),
      G.Adj (Ls i)[r] (Ls i)[s] ↔ r.val + 1 = s.val ∨ s.val + 1 = r.val)
    (hdisj : Pairwise fun i j ↦ Disjoint {v | v ∈ Ls i} {v | v ∈ Ls j})
    (hadj_next : ∀ i (r : Fin (Ls i).length) (s : Fin (Ls (i + 1)).length),
      G.Adj (Ls i)[r] (Ls (i + 1))[s] ↔ r.val + 1 = (Ls i).length ∧ s.val = 0)
    (hanti : ∀ i j : Fin k, i ≠ j → ¬ (cycleGraph k).Adj i j →
      ∀ u ∈ Ls i, ∀ v ∈ Ls j, ¬ G.Adj u v) :
    let L := (List.finRange k).flatMap Ls
    IsInducedCycleList G L ∧ k ≤ L.length := by
  classical
  let len : Fin k → ℕ := fun i ↦ (Ls i).length
  let L : List V := (List.finRange k).flatMap Ls
  have hLlen : L.length = blockOff len k := length_flatMap_finRange Ls
  have hge_k : k ≤ L.length := by
    rw [hLlen]
    have haux : ∀ m ≤ k, m ≤ blockOff len m := by
      intro m
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ih =>
        intro hm
        have hm_lt : m < k := by omega
        simp only [blockOff, hm_lt, dite_true]
        have h1 := ih (by omega)
        have h2 : 0 < len ⟨m, hm_lt⟩ := hne ⟨m, hm_lt⟩
        omega
    exact haux k le_rfl
  have h3_le : 3 ≤ L.length := le_trans (by omega) hge_k
  refine ⟨isInducedCycleList_iff.mpr ⟨?_, h3_le, ?_⟩, hge_k⟩
  · rw [List.nodup_iff_injective_getElem]
    intro p q hpq
    obtain ⟨i, r, hp⟩ := exists_blockOff_idx len p.val (hLlen ▸ p.isLt)
    obtain ⟨j, s, hq⟩ := exists_blockOff_idx len q.val (hLlen ▸ q.isLt)
    have hLp : L[p] = (Ls i)[r] :=
      (list_getElem_eq_of_eq L p.isLt (by rw [hLlen]; exact blockOff_add_lt len i r) hp.symm).trans
        (flatMap_finRange_getElem Ls i r)
    have hLq : L[q] = (Ls j)[s] :=
      (list_getElem_eq_of_eq L q.isLt (by rw [hLlen]; exact blockOff_add_lt len j s) hq.symm).trans
        (flatMap_finRange_getElem Ls j s)
    change L[p] = L[q] at hpq
    rw [hLp, hLq] at hpq
    have hij : i = j := by
      by_contra hne_ij
      have h1 : (Ls i)[r] ∈ {v | v ∈ Ls i} := List.getElem_mem _
      have h2 : (Ls j)[s] ∈ {v | v ∈ Ls j} := List.getElem_mem _
      exact Set.disjoint_left.mp (hdisj hne_ij) h1 (hpq ▸ h2)
    subst hij
    have hrs : r.val = s.val := (List.Nodup.getElem_inj_iff (hnodup i)).mp hpq
    exact Fin.ext (by omega)
  · intro p q
    rw [cycleGraph_adj_iff_succ_mod h3_le]
    obtain ⟨i, r, hp⟩ := exists_blockOff_idx len p.val (hLlen ▸ p.isLt)
    obtain ⟨j, s, hq⟩ := exists_blockOff_idx len q.val (hLlen ▸ q.isLt)
    have hLp : L[p] = (Ls i)[r] :=
      (list_getElem_eq_of_eq L p.isLt (by rw [hLlen]; exact blockOff_add_lt len i r) hp.symm).trans
        (flatMap_finRange_getElem Ls i r)
    have hLq : L[q] = (Ls j)[s] :=
      (list_getElem_eq_of_eq L q.isLt (by rw [hLlen]; exact blockOff_add_lt len j s) hq.symm).trans
        (flatMap_finRange_getElem Ls j s)
    rw [hLp, hLq]
    have hmod_pq : (p.val + 1) % L.length = (blockOff len i.val + r.val + 1) % blockOff len k := by
      rw [← hp, hLlen]
    have hmod_qp : (q.val + 1) % L.length = (blockOff len j.val + s.val + 1) % blockOff len k := by
      rw [← hq, hLlen]
    have hstep_pq : (p.val + 1) % L.length = q.val ↔
        (i = j ∧ r.val + 1 = s.val) ∨ (j = i + 1 ∧ r.val + 1 = len i ∧ s.val = 0) := by
      rw [hmod_pq, ← hq]
      have hs := blockOff_succ_mod (len := len) hk hne i r
      by_cases hr : r.val + 1 < len i
      · simp only [hr, dite_true] at hs
        rw [hs]
        constructor
        · intro heq
          obtain ⟨hij, hrs⟩ := blockOff_idx_inj (len := len) (r := ⟨r.val + 1, hr⟩) (s := s) heq
          exact Or.inl ⟨hij, hrs⟩
        · rintro (⟨rfl, hrs⟩ | ⟨_, hlen_eq, _⟩)
          · omega
          · omega
      · simp only [hr, dite_false] at hs
        rw [hs]
        have hr_eq : r.val + 1 = len i := by have := r.isLt; omega
        constructor
        · intro heq
          obtain ⟨hij, hs0⟩ :=
            blockOff_idx_inj (len := len) (i := i + 1) (r := ⟨0, hne (i + 1)⟩) (s := s) heq
          exact Or.inr ⟨hij.symm, hr_eq, hs0.symm⟩
        · rintro (⟨rfl, hrs⟩ | ⟨rfl, _, hs0⟩)
          · have := s.isLt; omega
          · simp [hs0]
    have hstep_qp : (q.val + 1) % L.length = p.val ↔
        (j = i ∧ s.val + 1 = r.val) ∨ (i = j + 1 ∧ s.val + 1 = len j ∧ r.val = 0) := by
      rw [hmod_qp, ← hp]
      have hs := blockOff_succ_mod (len := len) hk hne j s
      by_cases hs_lt : s.val + 1 < len j
      · simp only [hs_lt, dite_true] at hs
        rw [hs]
        constructor
        · intro heq
          obtain ⟨hji, hsr⟩ := blockOff_idx_inj (len := len) (r := ⟨s.val + 1, hs_lt⟩) (s := r) heq
          exact Or.inl ⟨hji, hsr⟩
        · rintro (⟨rfl, hsr⟩ | ⟨_, hlen_eq, _⟩)
          · omega
          · omega
      · simp only [hs_lt, dite_false] at hs
        rw [hs]
        have hs_eq : s.val + 1 = len j := by have := s.isLt; omega
        constructor
        · intro heq
          obtain ⟨hji, hr0⟩ :=
            blockOff_idx_inj (len := len) (i := j + 1) (r := ⟨0, hne (j + 1)⟩) (s := r) heq
          exact Or.inr ⟨hji.symm, hs_eq, hr0.symm⟩
        · rintro (⟨rfl, hsr⟩ | ⟨rfl, _, hr0⟩)
          · have := r.isLt; omega
          · simp [hr0]
    rw [hstep_pq, hstep_qp]
    by_cases hij : i = j
    · subst hij
      rw [hpath i r s]
      have hne1 : i ≠ i + 1 := (fin_add_one_ne_self hk i).symm
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inl ⟨rfl, h⟩)
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · rintro ((⟨_, h⟩ | ⟨heq, _, _⟩) | (⟨_, h⟩ | ⟨heq, _, _⟩))
        · exact Or.inl h
        · exact absurd heq hne1
        · exact Or.inr h
        · exact absurd heq hne1
    · by_cases hj1 : j = i + 1
      · subst hj1
        rw [hadj_next i r s]
        have hne2 : i ≠ (i + 1) + 1 := (fin_add_two_ne_self hk i).symm
        constructor
        · rintro ⟨hr, hs0⟩; exact Or.inl (Or.inr ⟨rfl, hr, hs0⟩)
        · rintro ((⟨heq, _⟩ | ⟨_, hr, hs0⟩) | (⟨heq, _⟩ | ⟨heq, _, _⟩))
          · exact absurd heq hij
          · exact ⟨hr, hs0⟩
          · exact absurd heq.symm hij
          · exact absurd heq hne2
      · by_cases hi1 : i = j + 1
        · subst hi1
          rw [adj_comm, hadj_next j s r]
          have hne2 : j ≠ (j + 1) + 1 := (fin_add_two_ne_self hk j).symm
          constructor
          · rintro ⟨hs, hr0⟩; exact Or.inr (Or.inr ⟨rfl, hs, hr0⟩)
          · rintro ((⟨heq, _⟩ | ⟨heq, _, _⟩) | (⟨heq, _⟩ | ⟨_, hs, hr0⟩))
            · exact absurd heq hij
            · exact absurd heq hne2
            · exact absurd heq.symm hij
            · exact ⟨hs, hr0⟩
        · have hnotadj : ¬ (cycleGraph k).Adj i j := by
            rw [cycleGraph_adj_iff_add_one hk]; push Not; exact ⟨hj1, hi1⟩
          constructor
          · intro hadj
            exact absurd hadj (hanti i j hij hnotadj _ (List.getElem_mem _) _ (List.getElem_mem _))
          · rintro ((⟨heq, _⟩ | ⟨heq, _, _⟩) | (⟨heq, _⟩ | ⟨heq, _, _⟩))
            · exact absurd heq hij
            · exact absurd heq hj1
            · exact absurd heq.symm hij
            · exact absurd heq hi1

private lemma length_takeUntil_getVert_of_isPath [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    ∀ {x : ℕ}, x ≤ p.length →
      (p.takeUntil (p.getVert x) (Walk.getVert_mem_support p x)).length = x := by
  induction p with
  | nil =>
    intro x hx
    have hx0 : x = 0 := Nat.eq_zero_of_le_zero (by simpa [Walk.length_nil] using hx)
    subst hx0; simp
  | @cons u v w huv q ih =>
    intro x hx
    cases x with
    | zero =>
      simp [Walk.getVert_zero]
    | succ x =>
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      have hq_path : q.IsPath := by rw [Walk.isPath_def]; exact hnd.2
      have hmem : q.getVert x ∈ q.support := Walk.getVert_mem_support q x
      have hne : u ≠ q.getVert x := fun h ↦ hnd.1 (h ▸ hmem)
      have hgv : (Walk.cons huv q).getVert (x + 1) = q.getVert x := rfl
      have hlen : x ≤ q.length := by simp at hx; omega
      have h1 : ((Walk.cons huv q).takeUntil (q.getVert x) (List.mem_of_mem_tail hmem)).length =
          (q.takeUntil (q.getVert x) hmem).length + 1 := by
        rw [Walk.takeUntil_cons hmem hne huv, Walk.length_cons]
      have h2 := ih hq_path hlen
      simpa [hgv] using h1.trans (congrArg (· + 1) h2)

private lemma minimal_touching_cycle_disjoint {G : SimpleGraph V} {k : ℕ}
    [NeZero k] (hk : 4 ≤ k) (B : Fin k → Finset V)
    (hB_conn : ∀ i, (G.induce (B i : Set V)).Connected)
    (hB_next : ∀ i : Fin k, SetsTouch G (B i : Set V) (B (i + 1) : Set V))
    (hB_notouch : ∀ i j : Fin k, i ≠ j → ¬ (cycleGraph k).Adj i j →
      ¬ SetsTouch G (B i : Set V) (B j : Set V))
    (hshrink : ∀ (i : Fin k) (S : Finset V), S ⊆ B i → (G.induce (S : Set V)).Connected →
      SetsTouch G (S : Set V) (B (i - 1) : Set V) →
      SetsTouch G (S : Set V) (B (i + 1) : Set V) → S = B i) :
    Pairwise fun i j : Fin k ↦ Disjoint (B i) (B j) := by
  classical
  have hB_prev : ∀ i : Fin k, SetsTouch G (B i : Set V) (B (i - 1) : Set V) := by
    intro i
    have h := (hB_next (i - 1)).symm
    rwa [sub_add_cancel] at h
  have hB_disj_next : ∀ i : Fin k, Disjoint (B i) (B (i + 1)) := by
    intro i
    rw [Finset.disjoint_left]
    intro v hv_i hv_next
    have hw_ex : ∃ w ∈ B i, SetsTouch G {w} (B (i - 1) : Set V) := by
      rcases hB_prev i with ⟨w, hw1, hw2⟩ | ⟨w, hw1, u, hu, hwu⟩
      · exact ⟨w, Finset.mem_coe.mp hw1, Or.inl ⟨w, Set.mem_singleton w, hw2⟩⟩
      · exact ⟨w, Finset.mem_coe.mp hw1, Or.inr ⟨w, Set.mem_singleton w, u, hu, hwu⟩⟩
    obtain ⟨w, hw_i, hw_touch⟩ := hw_ex
    have hwv : w ≠ v := by
      rintro rfl
      have ht : SetsTouch G (B (i - 1) : Set V) (B (i + 1) : Set V) :=
        (hw_touch.mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hv_next))
          Set.Subset.rfl).symm
      obtain ⟨hne, hna⟩ := not_cycleGraph_adj_pred_succ hk i
      exact hB_notouch (i - 1) (i + 1) hne hna ht
    obtain ⟨q⟩ := hB_conn i ⟨w, Finset.mem_coe.mpr hw_i⟩ ⟨v, Finset.mem_coe.mpr hv_i⟩
    let p := q.toPath
    have hp_rev : p.1.reverse.IsPath := p.2.reverse
    cases hrev : p.1.reverse with
    | nil =>
      have hlen0 : p.1.length = 0 := by
        have := congrArg Walk.length hrev
        simpa [Walk.length_reverse] using this
      exact hwv (congrArg Subtype.val (Walk.eq_of_length_eq_zero hlen0))
    | @cons _ v'_sub _ hvv' p_rest =>
      have hv_not_mem : (⟨v, Finset.mem_coe.mpr hv_i⟩ : ↥(B i : Set V)) ∉ p_rest.support := by
        have hnd := hp_rev.support_nodup
        rw [hrev, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      let S : Finset V := (p_rest.support.map Subtype.val).toFinset
      have hS_sub : S ⊆ B i := by
        intro z hz
        simp only [S, List.mem_toFinset, List.mem_map] at hz
        rcases hz with ⟨t, -, rfl⟩
        exact Finset.mem_coe.mp t.2
      have hS_conn : (G.induce (S : Set V)).Connected := connected_induce_walk_support p_rest
      have hw_mem_S : w ∈ S := by
        simp only [S, List.mem_toFinset, List.mem_map]
        exact ⟨⟨w, Finset.mem_coe.mpr hw_i⟩, p_rest.end_mem_support, rfl⟩
      have hv'_mem_S : v'_sub.1 ∈ S := by
        simp only [S, List.mem_toFinset, List.mem_map]
        exact ⟨v'_sub, p_rest.start_mem_support, rfl⟩
      have hS_prev : SetsTouch G (S : Set V) (B (i - 1) : Set V) :=
        hw_touch.mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hw_mem_S)) Set.Subset.rfl
      have hS_next : SetsTouch G (S : Set V) (B (i + 1) : Set V) :=
        Or.inr ⟨v'_sub.1, Finset.mem_coe.mpr hv'_mem_S, v, Finset.mem_coe.mpr hv_next, hvv'.symm⟩
      have hSeq : S = B i := hshrink i S hS_sub hS_conn hS_prev hS_next
      have hv_in_S : v ∈ S := hSeq.symm ▸ hv_i
      simp only [S, List.mem_toFinset, List.mem_map] at hv_in_S
      rcases hv_in_S with ⟨t, ht, htv⟩
      have hteq : t = ⟨v, Finset.mem_coe.mpr hv_i⟩ := Subtype.ext htv
      exact hv_not_mem (hteq ▸ ht)
  intro i j hij
  by_cases hadj : (cycleGraph k).Adj i j
  · rcases (cycleGraph_adj_iff_add_one hk i j).mp hadj with rfl | rfl
    · exact hB_disj_next i
    · exact (hB_disj_next j).symm
  · rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hB_notouch i j hij hadj (Or.inl ⟨v, Finset.mem_coe.mpr hvi, Finset.mem_coe.mpr hvj⟩)

private lemma exists_hole_of_minimal_touching_cycle {G : SimpleGraph V} {k : ℕ}
    [NeZero k] (hk : 4 ≤ k) (B : Fin k → Finset V)
    (hB_conn : ∀ i, (G.induce (B i : Set V)).Connected)
    (hB_next : ∀ i : Fin k, SetsTouch G (B i : Set V) (B (i + 1) : Set V))
    (hB_notouch : ∀ i j : Fin k, i ≠ j → ¬ (cycleGraph k).Adj i j →
      ¬ SetsTouch G (B i : Set V) (B j : Set V))
    (hshrink : ∀ (i : Fin k) (S : Finset V), S ⊆ B i → (G.induce (S : Set V)).Connected →
      SetsTouch G (S : Set V) (B (i - 1) : Set V) →
      SetsTouch G (S : Set V) (B (i + 1) : Set V) → S = B i) :
    ∃ L : List V, IsInducedCycleList G L ∧ k ≤ L.length ∧ ∀ v ∈ L, ∃ i : Fin k, v ∈ B i := by
  classical
  have hB_prev : ∀ i : Fin k, SetsTouch G (B i : Set V) (B (i - 1) : Set V) := by
    intro i
    have h := (hB_next (i - 1)).symm
    rwa [sub_add_cancel] at h
  have hB_disj : Pairwise fun i j : Fin k ↦ Disjoint (B i) (B j) :=
    minimal_touching_cycle_disjoint hk B hB_conn hB_next hB_notouch hshrink
  have hB_disj_next : ∀ i : Fin k, Disjoint (B i) (B (i + 1)) :=
    fun i ↦ hB_disj (fin_add_one_ne_self hk i).symm
  let isL (i : Fin k) (a : ↥(B i : Set V)) : Prop := ∃ u ∈ B (i - 1), G.Adj a.1 u
  let isR (i : Fin k) (b : ↥(B i : Set V)) : Prop := ∃ u ∈ B (i + 1), G.Adj b.1 u
  have hLR_ex : ∀ i : Fin k, ∃ n : ℕ, ∃ (a b : ↥(B i : Set V))
      (p : (G.induce (B i : Set V)).Walk a b), isL i a ∧ isR i b ∧ p.length = n := by
    intro i
    have hL : ∃ a : ↥(B i : Set V), isL i a := by
      rcases hB_prev i with ⟨v, hv1, hv2⟩ | ⟨x, hx, y, hy, hxy⟩
      · exfalso
        have hd := hB_disj_next (i - 1)
        rw [sub_add_cancel] at hd
        exact Finset.disjoint_left.mp hd (Finset.mem_coe.mp hv2) (Finset.mem_coe.mp hv1)
      · exact ⟨⟨x, hx⟩, y, Finset.mem_coe.mp hy, hxy⟩
    have hR : ∃ b : ↥(B i : Set V), isR i b := by
      rcases hB_next i with ⟨v, hv1, hv2⟩ | ⟨x, hx, y, hy, hxy⟩
      · exact absurd (Finset.mem_coe.mp hv2)
          (Finset.disjoint_left.mp (hB_disj_next i) (Finset.mem_coe.mp hv1))
      · exact ⟨⟨x, hx⟩, y, Finset.mem_coe.mp hy, hxy⟩
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hR
    obtain ⟨p⟩ := hB_conn i a b
    exact ⟨p.length, a, b, p, ha, hb, rfl⟩
  let bestLen (i : Fin k) : ℕ := Nat.find (hLR_ex i)
  let aVert (i : Fin k) : ↥(B i : Set V) := (Nat.find_spec (hLR_ex i)).choose
  let bVert (i : Fin k) : ↥(B i : Set V) := (Nat.find_spec (hLR_ex i)).choose_spec.choose
  let pWalk (i : Fin k) : (G.induce (B i : Set V)).Walk (aVert i) (bVert i) :=
    (Nat.find_spec (hLR_ex i)).choose_spec.choose_spec.choose
  have hpSpec : ∀ i : Fin k, isL i (aVert i) ∧ isR i (bVert i) ∧ (pWalk i).length = bestLen i :=
    fun i ↦ (Nat.find_spec (hLR_ex i)).choose_spec.choose_spec.choose_spec
  have hpMin : ∀ (i : Fin k) {a b : ↥(B i : Set V)} (q : (G.induce (B i : Set V)).Walk a b),
      isL i a → isR i b → (pWalk i).length ≤ q.length := by
    intro i a b q ha hb
    rw [(hpSpec i).2.2]
    exact Nat.find_min' (hLR_ex i) ⟨a, b, q, ha, hb, rfl⟩
  let Ls : Fin k → List V := fun i ↦ (pWalk i).support.map Subtype.val
  have hLs_mem_B : ∀ i v, v ∈ Ls i → v ∈ B i := by
    intro i v hv
    simp only [Ls, List.mem_map] at hv
    rcases hv with ⟨z, -, rfl⟩
    exact Finset.mem_coe.mp z.2
  have hLs_eq_B : ∀ i : Fin k, (Ls i).toFinset = B i := by
    intro i
    refine hshrink i (Ls i).toFinset (fun v hv ↦ hLs_mem_B i v (List.mem_toFinset.mp hv))
      (connected_induce_walk_support (pWalk i)) ?_ ?_
    · obtain ⟨u, hu, hau⟩ := (hpSpec i).1
      exact Or.inr ⟨(aVert i).1, Finset.mem_coe.mpr (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨aVert i, (pWalk i).start_mem_support, rfl⟩)),
        u, Finset.mem_coe.mpr hu, hau⟩
    · obtain ⟨u, hu, hbu⟩ := (hpSpec i).2.1
      exact Or.inr ⟨(bVert i).1, Finset.mem_coe.mpr (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨bVert i, (pWalk i).end_mem_support, rfl⟩)),
        u, Finset.mem_coe.mpr hu, hbu⟩
  have hLs_len : ∀ i : Fin k, (Ls i).length = (pWalk i).length + 1 := by
    intro i; simp [Ls, Walk.length_support]
  have hLs_get : ∀ (i : Fin k) (r : Fin (Ls i).length),
      (Ls i)[r] = ((pWalk i).getVert r.val).1 := by
    intro i r
    have hr : r.val ≤ (pWalk i).length := by
      have hlt : r.val < (pWalk i).length + 1 := (hLs_len i) ▸ r.isLt
      omega
    have hget : (Ls i)[r] = ((pWalk i).support[r.val]'(by rw [Walk.length_support]; omega)).1 :=
      List.getElem_map _
    rw [hget]
    exact congrArg Subtype.val (Walk.getVert_eq_support_getElem (pWalk i) hr).symm
  have hp_isPath : ∀ i : Fin k, (pWalk i).IsPath := by
    intro i
    by_contra hnp
    let q := (pWalk i).toPath
    have hdedup_sub : (pWalk i).support.dedup.Sublist (pWalk i).support := List.dedup_sublist _
    have hlt_dedup : (pWalk i).support.dedup.length < (pWalk i).support.length := by
      have hle := hdedup_sub.length_le
      by_contra hge
      have heq := hdedup_sub.eq_of_length (by omega)
      exact hnp (by rw [Walk.isPath_def]; exact heq ▸ List.nodup_dedup _)
    have hsub_fin : q.1.support.toFinset ⊆ (pWalk i).support.toFinset := fun x hx ↦
      List.mem_toFinset.mpr
        (Walk.support_toPath_subset_support (pWalk i) (List.mem_toFinset.mp hx))
    have hlt : q.1.length < (pWalk i).length := by
      have h1 : q.1.support.length = q.1.support.toFinset.card :=
        (List.toFinset_card_of_nodup q.2.support_nodup).symm
      have h2 : q.1.support.toFinset.card ≤ (pWalk i).support.toFinset.card :=
        Finset.card_le_card hsub_fin
      have h3 : (pWalk i).support.toFinset.card = (pWalk i).support.dedup.length := by
        rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
      have hqlen : q.1.support.length = q.1.length + 1 := Walk.length_support _
      have hplen : (pWalk i).support.length = (pWalk i).length + 1 := Walk.length_support _
      omega
    have hge := hpMin i q.1 (hpSpec i).1 (hpSpec i).2.1
    omega
  have hLs_nodup : ∀ i : Fin k, (Ls i).Nodup := by
    intro i
    exact (hp_isPath i).support_nodup.map Subtype.val_injective
  have htake_len : ∀ (i : Fin k) {x : ℕ} (hx : x ≤ (pWalk i).length),
      ((pWalk i).takeUntil ((pWalk i).getVert x) (Walk.getVert_mem_support _ _)).length = x :=
    fun i _ hx ↦ length_takeUntil_getVert_of_isPath (pWalk i) (hp_isPath i) hx
  have hdrop_len : ∀ (i : Fin k) {x : ℕ} (hx : x ≤ (pWalk i).length),
      ((pWalk i).dropUntil ((pWalk i).getVert x) (Walk.getVert_mem_support _ _)).length =
        (pWalk i).length - x := by
    intro i x hx
    have happ := Walk.take_spec (pWalk i) (Walk.getVert_mem_support (pWalk i) x)
    have hlen := congrArg Walk.length happ
    rw [Walk.length_append, htake_len i hx] at hlen
    omega
  have hLs_path : ∀ (i : Fin k) (r s : Fin (Ls i).length),
      G.Adj (Ls i)[r] (Ls i)[s] ↔ r.val + 1 = s.val ∨ s.val + 1 = r.val := by
    intro i r s
    rw [hLs_get i r, hLs_get i s]
    have hr : r.val ≤ (pWalk i).length := by
      have hlt : r.val < (pWalk i).length + 1 := (hLs_len i) ▸ r.isLt; omega
    have hs : s.val ≤ (pWalk i).length := by
      have hlt : s.val < (pWalk i).length + 1 := (hLs_len i) ▸ s.isLt; omega
    constructor
    · intro hadj
      by_contra hnot
      push Not at hnot
      have hne : r.val ≠ s.val := fun heq ↦ by
        rw [heq] at hadj; exact G.loopless.irrefl _ hadj
      have hshortcut : ∀ {x y : ℕ}, x < y → y ≤ (pWalk i).length → x + 1 ≠ y →
          G.Adj ((pWalk i).getVert x).1 ((pWalk i).getVert y).1 → False := by
        intro x y hxy hy hxy1 hxy_adj
        let q1 := (pWalk i).takeUntil ((pWalk i).getVert x) (Walk.getVert_mem_support _ _)
        let q2 := (pWalk i).dropUntil ((pWalk i).getVert y) (Walk.getVert_mem_support _ _)
        have hxy_ind : (G.induce (B i : Set V)).Adj ((pWalk i).getVert x) ((pWalk i).getVert y) :=
          hxy_adj
        let q : (G.induce (B i : Set V)).Walk (aVert i) (bVert i) :=
          q1.append (Walk.cons hxy_ind q2)
        have hq1 : q1.length = x := htake_len i (by omega)
        have hq2 : q2.length = (pWalk i).length - y := hdrop_len i hy
        have hqlen : q.length = x + 1 + ((pWalk i).length - y) := by
          have h1 : q.length = q1.length + (q2.length + 1) := by
            dsimp only [q]; rw [Walk.length_append, Walk.length_cons]
          omega
        have hge := hpMin i q (hpSpec i).1 (hpSpec i).2.1
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hshortcut hlt hs hnot.1 hadj
      · exact hshortcut hgt hr hnot.2 hadj.symm
    · rintro (h | h)
      · have hlt : r.val < (pWalk i).length := by omega
        have h1 := Walk.adj_getVert_succ (pWalk i) hlt
        rwa [h] at h1
      · have hlt : s.val < (pWalk i).length := by omega
        have h1 := Walk.adj_getVert_succ (pWalk i) hlt
        rw [h] at h1
        exact h1.symm
  have hL_only_zero : ∀ (i : Fin k) (r : Fin (Ls i).length),
      isL i ((pWalk i).getVert r.val) → r.val = 0 := by
    intro i r hrL
    have hr : r.val ≤ (pWalk i).length := by
      have hlt : r.val < (pWalk i).length + 1 := (hLs_len i) ▸ r.isLt; omega
    let q := (pWalk i).dropUntil ((pWalk i).getVert r.val) (Walk.getVert_mem_support _ _)
    have hge := hpMin i q hrL (hpSpec i).2.1
    have hqlen : q.length = (pWalk i).length - r.val := hdrop_len i hr
    omega
  have hR_only_last : ∀ (i : Fin k) (r : Fin (Ls i).length),
      isR i ((pWalk i).getVert r.val) → r.val + 1 = (Ls i).length := by
    intro i r hrR
    have hr : r.val ≤ (pWalk i).length := by
      have hlt : r.val < (pWalk i).length + 1 := (hLs_len i) ▸ r.isLt; omega
    let q := (pWalk i).takeUntil ((pWalk i).getVert r.val) (Walk.getVert_mem_support _ _)
    have hge := hpMin i q (hpSpec i).1 hrR
    have hqlen : q.length = r.val := htake_len i hr
    have hlen_i : (Ls i).length = (pWalk i).length + 1 := hLs_len i
    omega
  have hadj_next : ∀ (i : Fin k) (r : Fin (Ls i).length) (s : Fin (Ls (i + 1)).length),
      G.Adj (Ls i)[r] (Ls (i + 1))[s] ↔ r.val + 1 = (Ls i).length ∧ s.val = 0 := by
    intro i r s
    rw [hLs_get i r, hLs_get (i + 1) s]
    constructor
    · intro hadj
      have h1 : isR i ((pWalk i).getVert r.val) :=
        ⟨((pWalk (i + 1)).getVert s.val).1, Finset.mem_coe.mp ((pWalk (i + 1)).getVert s.val).2,
          hadj⟩
      have h2 : isL (i + 1) ((pWalk (i + 1)).getVert s.val) := by
        refine ⟨((pWalk i).getVert r.val).1, ?_, hadj.symm⟩
        rw [add_sub_cancel_right]
        exact Finset.mem_coe.mp ((pWalk i).getVert r.val).2
      exact ⟨hR_only_last i r h1, hL_only_zero (i + 1) s h2⟩
    · rintro ⟨hr, hs0⟩
      obtain ⟨u, hu, hbu⟩ := (hpSpec i).2.1
      have hu_mem : u ∈ Ls (i + 1) := by
        rw [← List.mem_toFinset, hLs_eq_B (i + 1)]; exact hu
      obtain ⟨s', hs'_lt, hs'⟩ := List.getElem_of_mem hu_mem
      have hLs_s' : isL (i + 1) ((pWalk (i + 1)).getVert s') := by
        refine ⟨(bVert i).1, ?_, ?_⟩
        · rw [add_sub_cancel_right]; exact Finset.mem_coe.mp (bVert i).2
        · have heq : ((pWalk (i + 1)).getVert s').1 = u := by
            rw [← hLs_get (i + 1) ⟨s', hs'_lt⟩]; exact hs'
          rw [heq]; exact hbu.symm
      have hs'0 : s' = 0 := hL_only_zero (i + 1) ⟨s', hs'_lt⟩ hLs_s'
      have hu_eq : u = (aVert (i + 1)).1 := by
        have h1 : (Ls (i + 1))[s']'hs'_lt = ((pWalk (i + 1)).getVert s').1 :=
          hLs_get (i + 1) ⟨s', hs'_lt⟩
        have h2 : u = ((pWalk (i + 1)).getVert s').1 := hs'.symm.trans h1
        rw [h2, hs'0, Walk.getVert_zero]
      have hr_eq : r.val = (pWalk i).length := by
        have hlen_i := hLs_len i; omega
      rw [hr_eq, Walk.getVert_length, hs0, Walk.getVert_zero, ← hu_eq]
      exact hbu
  obtain ⟨hcyc, hlen⟩ := exists_hole_of_induced_path_blocks hk Ls hLs_nodup
    (fun i ↦ by rw [hLs_len]; omega) hLs_path
    (fun i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦
      Finset.disjoint_left.mp (hB_disj hij) (hLs_mem_B i v hvi) (hLs_mem_B j v hvj))
    hadj_next
    (fun i j hij hna u hu v hv hadj ↦
      hB_notouch i j hij hna
        (Or.inr ⟨u, Finset.mem_coe.mpr (hLs_mem_B i u hu),
          v, Finset.mem_coe.mpr (hLs_mem_B j v hv), hadj⟩))
  refine ⟨(List.finRange k).flatMap Ls, hcyc, hlen, fun v hv ↦ ?_⟩
  rw [List.mem_flatMap] at hv
  rcases hv with ⟨i, -, hvi⟩
  exact ⟨i, hLs_mem_B i v hvi⟩

/-- Minimum-sum-of-sizes shrinking lemma: any cyclic family of `k ≥ 4` finite connected vertex
subsets whose touching graph is `cycleGraph k` contains an induced cycle of length at least `k`. -/
theorem exists_hole_of_touching_cycle_finsets {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (F : Fin k → Finset V) (hconn : ∀ i, (G.induce (F i : Set V)).Connected)
    (htouch : ∀ i j : Fin k, i ≠ j →
      ((cycleGraph k).Adj i j ↔ SetsTouch G (F i : Set V) (F j : Set V))) :
    ∃ L : List V, IsInducedCycleList G L ∧ k ≤ L.length ∧ ∀ v ∈ L, ∃ i : Fin k, v ∈ F i := by
  classical
  have : NeZero k := ⟨by omega⟩
  let Valid (B : Fin k → Finset V) : Prop :=
    (∀ i, B i ⊆ F i) ∧
    (∀ i, (G.induce (B i : Set V)).Connected) ∧
    (∀ i : Fin k, SetsTouch G (B i : Set V) (B (i + 1) : Set V))
  have hF_valid : Valid F :=
    ⟨fun _ ↦ Finset.Subset.refl _, hconn,
      fun i ↦ (htouch i (i + 1) (fin_add_one_ne_self hk i).symm).mp
        ((cycleGraph_adj_iff_add_one hk i (i + 1)).mpr (Or.inl rfl))⟩
  let P (n : ℕ) : Prop := ∃ B : Fin k → Finset V, Valid B ∧ ∑ i : Fin k, (B i).card = n
  have hP_ex : ∃ n, P n := ⟨∑ i : Fin k, (F i).card, F, hF_valid, rfl⟩
  obtain ⟨B, hB_valid, hB_sum⟩ := Nat.find_spec hP_ex
  have hB_min : ∀ B' : Fin k → Finset V, Valid B' → ∑ i : Fin k, (B i).card ≤ ∑ i, (B' i).card :=
    fun B' hB' ↦ hB_sum ▸ Nat.find_min' hP_ex ⟨B', hB', rfl⟩
  have hB_sub : ∀ i, B i ⊆ F i := hB_valid.1
  have hB_conn : ∀ i, (G.induce (B i : Set V)).Connected := hB_valid.2.1
  have hB_next : ∀ i : Fin k, SetsTouch G (B i : Set V) (B (i + 1) : Set V) := hB_valid.2.2
  have hB_notouch : ∀ i j : Fin k, i ≠ j → ¬ (cycleGraph k).Adj i j →
      ¬ SetsTouch G (B i : Set V) (B j : Set V) := by
    intro i j hij hna hst
    exact hna ((htouch i j hij).mpr
      (hst.mono (Finset.coe_subset.mpr (hB_sub i)) (Finset.coe_subset.mpr (hB_sub j))))
  have hshrink : ∀ (i : Fin k) (S : Finset V), S ⊆ B i → (G.induce (S : Set V)).Connected →
      SetsTouch G (S : Set V) (B (i - 1) : Set V) →
      SetsTouch G (S : Set V) (B (i + 1) : Set V) → S = B i := by
    intro i S hS_sub hS_conn hS_prev hS_next
    let B' : Fin k → Finset V := Function.update B i S
    have hB'_valid : Valid B' := by
      refine ⟨?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst hj; simpa [B'] using hS_sub.trans (hB_sub j)
        · simpa [B', hj] using hB_sub j
      · intro j
        by_cases hj : j = i
        · subst hj; rw [show B' j = S by simp [B']]; exact hS_conn
        · rw [show B' j = B j by simp [B', hj]]; exact hB_conn j
      · intro j
        by_cases hj1 : j = i
        · subst hj1
          have hne : j + 1 ≠ j := fin_add_one_ne_self hk j
          simpa [B', hne] using hS_next
        · by_cases hj2 : j + 1 = i
          · have hjeq : j = i - 1 := by rw [← hj2, add_sub_cancel_right]
            subst hjeq
            have h1 : (i - 1) + 1 = i := sub_add_cancel i 1
            have hne : i - 1 ≠ i := by
              intro h; apply fin_add_one_ne_self hk (i - 1); rw [h1, h]
            simpa [B', h1, hne] using hS_prev.symm
          · simpa [B', hj1, hj2] using hB_next j
    have hle := hB_min B' hB'_valid
    have hsum_upd : ∑ j : Fin k, (B' j).card + (B i).card =
        ∑ j : Fin k, (B j).card + S.card := by
      have h1 : S.card + ∑ j ∈ Finset.univ.erase i, (B' j).card = ∑ j : Fin k, (B' j).card := by
        simpa [B', Function.update_self] using
          Finset.add_sum_erase Finset.univ (fun j ↦ (B' j).card) (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ (B j).card) (Finset.mem_univ i)
      have herase : ∑ j ∈ Finset.univ.erase i, (B' j).card =
          ∑ j ∈ Finset.univ.erase i, (B j).card := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [B', Finset.ne_of_mem_erase hj]
      omega
    have hcard_ge : (B i).card ≤ S.card := by omega
    exact Finset.eq_of_subset_of_card_le hS_sub hcard_ge
  obtain ⟨L, hcyc, hlen, hmem⟩ :=
    exists_hole_of_minimal_touching_cycle hk B hB_conn hB_next hB_notouch hshrink
  exact ⟨L, hcyc, hlen, fun v hv ↦ let ⟨i, hi⟩ := hmem v hv; ⟨i, hB_sub i hi⟩⟩

/-- `s = 1` blob-graph cycle extraction (Gartland et al., STOC 2021): if `cycleGraph k` (`k ≥ 4`)
is an induced minor of `blobGraph G` with model `B`, then `G` contains an induced cycle of length
at least `k` inside `⋃ i, ⋃ X ∈ B i, X.1`. -/
theorem exists_hole_of_blobGraph_cycle_model {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    {B : Fin k → Set (BlobVertex G)} (hB : IsInducedMinorModel (cycleGraph k) (blobGraph G) B) :
    ∃ L : List V, IsInducedCycleList G L ∧ k ≤ L.length ∧
      ∀ v ∈ L, ∃ i : Fin k, ∃ X ∈ B i, v ∈ X.1 := by
  classical
  have : NeZero k := ⟨by omega⟩
  let U : Fin k → Set V := fun i ↦ ⋃ X ∈ B i, X.1
  have hU_conn : ∀ i : Fin k, (G.induce (U i)).Connected :=
    fun i ↦ connected_biUnion_of_blobGraph_connected (hB.connected i)
  have hU_touch : ∀ i j : Fin k, i ≠ j →
      ((cycleGraph k).Adj i j ↔ SetsTouch G (U i) (U j)) := by
    intro i j hij
    rw [hB.adj_iff hij]
    constructor
    · rintro ⟨X, hX, Y, hY, hXY⟩
      exact ((blobGraph_adj_iff_setsTouch.mp hXY).2).mono
        (fun v hv ↦ Set.mem_iUnion₂.mpr ⟨X, hX, hv⟩)
        (fun v hv ↦ Set.mem_iUnion₂.mpr ⟨Y, hY, hv⟩)
    · rintro (⟨v, hv1, hv2⟩ | ⟨x, hx, y, hy, hxy⟩)
      · rcases Set.mem_iUnion₂.mp hv1 with ⟨X, hX, hvX⟩
        rcases Set.mem_iUnion₂.mp hv2 with ⟨Y, hY, hvY⟩
        have hXY_ne : X ≠ Y := fun heq ↦ Set.disjoint_left.mp (hB.disjoint hij) hX (heq ▸ hY)
        exact ⟨X, hX, Y, hY, blobGraph_adj_iff_setsTouch.mpr ⟨hXY_ne, Or.inl ⟨v, hvX, hvY⟩⟩⟩
      · rcases Set.mem_iUnion₂.mp hx with ⟨X, hX, hxX⟩
        rcases Set.mem_iUnion₂.mp hy with ⟨Y, hY, hyY⟩
        have hXY_ne : X ≠ Y := fun heq ↦ Set.disjoint_left.mp (hB.disjoint hij) hX (heq ▸ hY)
        exact ⟨X, hX, Y, hY,
          blobGraph_adj_iff_setsTouch.mpr ⟨hXY_ne, Or.inr ⟨x, hxX, y, hyY, hxy⟩⟩⟩
  -- For each edge `(i, i + 1)`, pick touching vertices `r_i ∈ U i` and `l_{i+1} ∈ U (i + 1)`.
  have hedge : ∀ i : Fin k, ∃ r ∈ U i, ∃ l ∈ U (i + 1), r = l ∨ G.Adj r l := by
    intro i
    have ht := (hU_touch i (i + 1) (fin_add_one_ne_self hk i).symm).mp
      ((cycleGraph_adj_iff_add_one hk i (i + 1)).mpr (Or.inl rfl))
    rcases ht with ⟨v, hv1, hv2⟩ | ⟨x, hx, y, hy, hxy⟩
    · exact ⟨v, hv1, v, hv2, Or.inl rfl⟩
    · exact ⟨x, hx, y, hy, Or.inr hxy⟩
  choose rVal hrVal lVal hlVal hrl using hedge
  let rPt (i : Fin k) : ↥(U i) := ⟨rVal i, hrVal i⟩
  let lPt (i : Fin k) : ↥(U i) :=
    ⟨lVal (i - 1), by have h := hlVal (i - 1); rwa [sub_add_cancel] at h⟩
  have hrl_touch : ∀ i : Fin k, (rPt i).1 = (lPt (i + 1)).1 ∨ G.Adj (rPt i).1 (lPt (i + 1)).1 := by
    intro i
    have hl : (lPt (i + 1)).1 = lVal i := by simp only [lPt, add_sub_cancel_right]
    rw [hl]
    exact hrl i
  let walkIn (i : Fin k) : (G.induce (U i)).Walk (lPt i) (rPt i) :=
    (hU_conn i (lPt i) (rPt i)).some
  let F (i : Fin k) : Finset V := ((walkIn i).support.map Subtype.val).toFinset
  have hF_sub : ∀ i : Fin k, (F i : Set V) ⊆ U i := by
    intro i v hv
    simp only [F, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hv
    rcases hv with ⟨z, -, rfl⟩
    exact z.2
  have hF_conn : ∀ i : Fin k, (G.induce (F i : Set V)).Connected :=
    fun i ↦ connected_induce_walk_support (walkIn i)
  have hF_touch : ∀ i j : Fin k, i ≠ j →
      ((cycleGraph k).Adj i j ↔ SetsTouch G (F i : Set V) (F j : Set V)) := by
    intro i j hij
    constructor
    · intro hadj
      have hstep : ∀ a : Fin k, SetsTouch G (F a : Set V) (F (a + 1) : Set V) := by
        intro a
        have hr : (rPt a).1 ∈ (F a : Set V) := by
          simp only [F, Finset.mem_coe, List.mem_toFinset, List.mem_map]
          exact ⟨rPt a, (walkIn a).end_mem_support, rfl⟩
        have hl : (lPt (a + 1)).1 ∈ (F (a + 1) : Set V) := by
          simp only [F, Finset.mem_coe, List.mem_toFinset, List.mem_map]
          exact ⟨lPt (a + 1), (walkIn (a + 1)).start_mem_support, rfl⟩
        rcases hrl_touch a with heq | hxy
        · exact Or.inl ⟨(rPt a).1, hr, heq ▸ hl⟩
        · exact Or.inr ⟨(rPt a).1, hr, (lPt (a + 1)).1, hl, hxy⟩
      rcases (cycleGraph_adj_iff_add_one hk i j).mp hadj with rfl | rfl
      · exact hstep i
      · exact (hstep j).symm
    · intro hst
      exact (hU_touch i j hij).mpr (hst.mono (hF_sub i) (hF_sub j))
  obtain ⟨L, hcyc, hlen, hmem⟩ := exists_hole_of_touching_cycle_finsets hk F hF_conn hF_touch
  refine ⟨L, hcyc, hlen, fun v hv ↦ ?_⟩
  obtain ⟨i, hvi⟩ := hmem v hv
  rcases Set.mem_iUnion₂.mp (hF_sub i (Finset.mem_coe.mpr hvi)) with ⟨X, hX, hvX⟩
  exact ⟨i, X, hX, hvX⟩

end SingleCycleBlob

/-! ### 3. Theorem 3 (`thm:blobimfree`) and Constructive $s C_t$ Extraction -/

section Theorem3

variable {V W : Type*}

/-- Every connected component of `H` is isomorphic to a hole `cycleGraph k` (`k ≥ 4`). -/
def EveryComponentIsHole (H : SimpleGraph W) : Prop :=
  ∀ C : H.ConnectedComponent, ∃ k ≥ 4, Nonempty (H.induce C.supp ≃g cycleGraph k)

/-- **Theorem 3 (`thm:blobimfree`, `main.tex:773-803`)**:
If every connected component of `H` is a hole, then `G` contains `H` as an induced minor if and
only if its blob graph `G°` contains `H` as an induced minor. -/
theorem theorem_blob_induced_minor_iff {H : SimpleGraph W} {G : SimpleGraph V}
    (hH : EveryComponentIsHole H) :
    IsInducedMinor H G ↔ IsInducedMinor H (blobGraph G) := by
  classical
  constructor
  · intro hHG
    exact hHG.trans (isInducedMinor_of_embedding (singletonBlobEmbedding G))
  · intro hHBlob
    obtain ⟨B, hB⟩ := isInducedMinor_iff.mp hHBlob
    -- For each connected component `C` of `H`, extract a model of `H[C]` inside `Y C`.
    let Y (C : H.ConnectedComponent) : Set V := ⋃ w ∈ C.supp, ⋃ X ∈ B w, X.1
    have hY_notouch : ∀ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ → ¬ SetsTouch G (Y C₁) (Y C₂) := by
      intro C₁ C₂ hne hst
      rcases hst with ⟨v, hv1, hv2⟩ | ⟨x, hx, y, hy, hxy⟩
      · rcases Set.mem_iUnion₂.mp hv1 with ⟨w₁, hw₁, hv1'⟩
        rcases Set.mem_iUnion₂.mp hv1' with ⟨X₁, hX₁, hvX₁⟩
        rcases Set.mem_iUnion₂.mp hv2 with ⟨w₂, hw₂, hv2'⟩
        rcases Set.mem_iUnion₂.mp hv2' with ⟨X₂, hX₂, hvX₂⟩
        have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (hw₁.symm.trans (h ▸ hw₂))
        have hX_ne : X₁ ≠ X₂ := fun h ↦ Set.disjoint_left.mp (hB.disjoint hw_ne) hX₁ (h ▸ hX₂)
        have hadj_blob : (blobGraph G).Adj X₁ X₂ :=
          blobGraph_adj_iff_setsTouch.mpr ⟨hX_ne, Or.inl ⟨v, hvX₁, hvX₂⟩⟩
        have hadj_H : H.Adj w₁ w₂ := (hB.adj_iff hw_ne).mpr ⟨X₁, hX₁, X₂, hX₂, hadj_blob⟩
        have heq_C : C₁ = C₂ :=
          hw₁.symm.trans ((ConnectedComponent.eq.mpr hadj_H.reachable).trans hw₂)
        exact hne heq_C
      · rcases Set.mem_iUnion₂.mp hx with ⟨w₁, hw₁, hx'⟩
        rcases Set.mem_iUnion₂.mp hx' with ⟨X₁, hX₁, hxX₁⟩
        rcases Set.mem_iUnion₂.mp hy with ⟨w₂, hw₂, hy'⟩
        rcases Set.mem_iUnion₂.mp hy' with ⟨X₂, hX₂, hyX₂⟩
        have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (hw₁.symm.trans (h ▸ hw₂))
        have hX_ne : X₁ ≠ X₂ := fun h ↦ Set.disjoint_left.mp (hB.disjoint hw_ne) hX₁ (h ▸ hX₂)
        have hadj_blob : (blobGraph G).Adj X₁ X₂ :=
          blobGraph_adj_iff_setsTouch.mpr ⟨hX_ne, Or.inr ⟨x, hxX₁, y, hyX₂, hxy⟩⟩
        have hadj_H : H.Adj w₁ w₂ := (hB.adj_iff hw_ne).mpr ⟨X₁, hX₁, X₂, hX₂, hadj_blob⟩
        have heq_C : C₁ = C₂ :=
          hw₁.symm.trans ((ConnectedComponent.eq.mpr hadj_H.reachable).trans hw₂)
        exact hne heq_C
    have hcomp_model : ∀ C : H.ConnectedComponent,
        ∃ M : ↥C.supp → Set V,
          IsInducedMinorModel (H.induce C.supp) G M ∧ ∀ u, M u ⊆ Y C := by
      intro C
      obtain ⟨k, hk, ⟨e⟩⟩ := hH C
      let B_C : Fin k → Set (BlobVertex G) := fun i ↦ B (e.symm i).1
      have hB_C : IsInducedMinorModel (cycleGraph k) (blobGraph G) B_C := by
        refine isInducedMinorModel_iff.mpr ⟨fun i ↦ hB.nonempty _, fun i ↦ hB.connected _, ?_, ?_⟩
        · intro i j hij
          exact hB.disjoint fun h ↦ hij (e.symm.injective (Subtype.ext h))
        · intro i j hij
          have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h ↦ hij (e.symm.injective (Subtype.ext h))
          rw [← hB.adj_iff hne]
          exact e.symm.map_adj_iff.symm
      obtain ⟨L, hcyc, hlen, hmem⟩ := exists_hole_of_blobGraph_cycle_model hk hB_C
      have hM_cyc : IsInducedMinorModel (cycleGraph k) G
          (fun i ↦ (fun j : Fin L.length ↦ L[j]) ''
            cycleMinorBranch k L.length (by omega) hlen i) := by
        have h1 := isInducedMinorModel_cycleMinorBranch (by omega) hlen
        have h2 := isInducedMinorModel_of_embedding hcyc.toEmbedding
        have hcomp := h1.comp h2
        convert hcomp using 1
        funext i; ext v
        simp [IsInducedCycleList.toEmbedding_apply, eq_comm]
      let M : ↥C.supp → Set V :=
        fun u ↦ (fun j : Fin L.length ↦ L[j]) '' cycleMinorBranch k L.length (by omega) hlen (e u)
      refine ⟨M, isInducedMinorModel_iff.mpr ⟨fun u ↦ hM_cyc.nonempty (e u),
        fun u ↦ hM_cyc.connected (e u), ?_, ?_⟩, ?_⟩
      · intro u v huv
        exact hM_cyc.disjoint (e.injective.ne huv)
      · intro u v huv
        rw [← e.map_adj_iff]
        exact hM_cyc.adj_iff (e.injective.ne huv)
      · intro u v hv
        rcases hv with ⟨j, -, rfl⟩
        obtain ⟨i, X, hX, hvX⟩ := hmem L[j] (List.getElem_mem _)
        exact Set.mem_iUnion₂.mpr ⟨(e.symm i).1, (e.symm i).2, Set.mem_iUnion₂.mpr ⟨X, hX, hvX⟩⟩
    let M : W → Set V :=
      fun w ↦ (hcomp_model (H.connectedComponentMk w)).choose ⟨w, rfl⟩
    have hM_spec : ∀ C : H.ConnectedComponent,
        IsInducedMinorModel (H.induce C.supp) G (hcomp_model C).choose ∧
          ∀ u, (hcomp_model C).choose u ⊆ Y C :=
      fun C ↦ (hcomp_model C).choose_spec
    have hM_eq : ∀ {C₁ C₂ : H.ConnectedComponent} (_ : C₁ = C₂) (x : W)
        (hx₁ : x ∈ C₁.supp) (hx₂ : x ∈ C₂.supp),
        (hcomp_model C₁).choose ⟨x, hx₁⟩ = (hcomp_model C₂).choose ⟨x, hx₂⟩ := by
      rintro C _ rfl x hx₁ hx₂; rfl
    refine isInducedMinor_iff.mpr ⟨M, isInducedMinorModel_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro w; exact (hM_spec (H.connectedComponentMk w)).1.nonempty ⟨w, rfl⟩
    · intro w; exact (hM_spec (H.connectedComponentMk w)).1.connected ⟨w, rfl⟩
    · intro u v huv
      by_cases hC : H.connectedComponentMk u = H.connectedComponentMk v
      · have hdisj := (hM_spec (H.connectedComponentMk u)).1.disjoint
          (u := ⟨u, rfl⟩) (v := ⟨v, hC.symm⟩) (fun h ↦ huv (congrArg Subtype.val h))
        have hv_eq : M v = (hcomp_model (H.connectedComponentMk u)).choose ⟨v, hC.symm⟩ :=
          hM_eq hC.symm v rfl hC.symm
        rwa [hv_eq]
      · refine Set.disjoint_left.mpr fun x hxu hxv ↦ hY_notouch _ _ hC (Or.inl ⟨x, ?_, ?_⟩)
        · exact (hM_spec (H.connectedComponentMk u)).2 ⟨u, rfl⟩ hxu
        · exact (hM_spec (H.connectedComponentMk v)).2 ⟨v, rfl⟩ hxv
    · intro u v huv
      by_cases hC : H.connectedComponentMk u = H.connectedComponentMk v
      · have hv_eq : M v = (hcomp_model (H.connectedComponentMk u)).choose ⟨v, hC.symm⟩ :=
          hM_eq hC.symm v rfl hC.symm
        rw [hv_eq]
        exact (hM_spec (H.connectedComponentMk u)).1.adj_iff
          (u := ⟨u, rfl⟩) (v := ⟨v, hC.symm⟩) (fun h ↦ huv (congrArg Subtype.val h))
      · constructor
        · intro hadj
          exact absurd (ConnectedComponent.eq.mpr hadj.reachable) hC
        · rintro ⟨x, hxu, y, hyv, hxy⟩
          exact absurd (Or.inr ⟨x, (hM_spec _).2 ⟨u, rfl⟩ hxu, y, (hM_spec _).2 ⟨v, rfl⟩ hyv, hxy⟩)
            (hY_notouch _ _ hC)

/-- Every connected component of `sFoldCycle s t` (`4 ≤ t`) is a hole. -/
theorem everyComponentIsHole_sFoldCycle (s : ℕ) {t : ℕ} (ht : 4 ≤ t) :
    EveryComponentIsHole (sFoldCycle s t) := by
  have hcyc_conn : (cycleGraph t).Connected := by
    rw [connected_iff]
    refine ⟨?_, ⟨⟨0, by omega⟩⟩⟩
    have hreach0 : ∀ (n : ℕ) (hn : n < t), (cycleGraph t).Reachable ⟨0, by omega⟩ ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => intro _; exact Reachable.refl _
      | succ n ih =>
        intro hn
        have hstep : (cycleGraph t).Adj ⟨n, by omega⟩ ⟨n + 1, hn⟩ :=
          (cycleGraph_adj_iff_succ_mod (by omega) _ _).mpr (Or.inl (Nat.mod_eq_of_lt hn))
        exact (ih (by omega)).trans hstep.reachable
    intro a b
    exact (hreach0 a.val a.isLt).symm.trans (hreach0 b.val b.isLt)
  intro C
  obtain ⟨x₀, hrj⟩ := C.nonempty_supp
  rcases x₀ with ⟨r, j₀⟩
  have hsupp : C.supp = {x : Σ _ : Fin s, Fin t | x.1 = r} := by
    ext ⟨r', j'⟩
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_ofPred_eq]
    constructor
    · intro hEq
      have hreach : (sFoldCycle s t).Reachable ⟨r, j₀⟩ ⟨r', j'⟩ :=
        ConnectedComponent.exact (hrj.trans hEq.symm)
      obtain ⟨w⟩ := hreach
      have hstay : ∀ {a b : Σ _ : Fin s, Fin t}, (sFoldCycle s t).Walk a b → a.1 = b.1 := by
        intro a b p
        induction p with
        | nil => rfl
        | @cons u v w huv p' ih =>
          have h1 : u.1 = v.1 := by
            by_contra hne
            exact not_indexedDisjointUnion_adj_of_ne (fun _ : Fin s ↦ cycleGraph t) hne huv
          exact h1.trans ih
      exact (hstay w).symm
    · intro hr_eq
      cases hr_eq
      obtain ⟨p⟩ := hcyc_conn j₀ j'
      let ι : cycleGraph t →g sFoldCycle s t :=
        { toFun := fun j ↦ ⟨r, j⟩
          map_rel' := fun h ↦
            (indexedDisjointUnion_adj_mk_mk (fun _ : Fin s ↦ cycleGraph t) r _ _).mpr h }
      exact (ConnectedComponent.eq.mpr ⟨p.map ι⟩).symm.trans hrj
  refine ⟨t, ht, ⟨{
    toFun := fun x ↦ x.1.2
    invFun := fun j ↦ ⟨⟨r, j⟩, hsupp.symm ▸ rfl⟩
    left_inv := by
      rintro ⟨⟨r', j'⟩, hx⟩
      have hr' : r' = r := by rw [hsupp] at hx; exact hx
      cases hr'; rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := by
      rintro ⟨⟨r₁, j₁⟩, hx₁⟩ ⟨⟨r₂, j₂⟩, hx₂⟩
      have hr₁ : r₁ = r := by rw [hsupp] at hx₁; exact hx₁
      have hr₂ : r₂ = r := by rw [hsupp] at hx₂; exact hx₂
      cases hr₁; cases hr₂
      exact (indexedDisjointUnion_adj_mk_mk (fun _ : Fin s ↦ cycleGraph t) r j₁ j₂).symm
  }⟩⟩

/-- If `sFoldCycle s t'` (`4 ≤ t'`, `1 ≤ t ≤ t'`) is an induced minor of an induced subgraph
`(finBlobGraph G).induce 𝒳`, then `G` contains `sFoldCycle s t` as an induced minor. -/
theorem exists_sFoldCycle_model_of_finBlobGraph_induce {G : SimpleGraph V}
    {𝒳 : Set (FinBlobVertex G)} {s t t' : ℕ} (ht : 1 ≤ t) (htt' : t ≤ t') (ht'4 : 4 ≤ t')
    {B : (Σ _ : Fin s, Fin t') → Set ↥𝒳}
    (hB : IsInducedMinorModel (sFoldCycle s t') ((finBlobGraph G).induce 𝒳) B) :
    IsInducedMinor (sFoldCycle s t) G := by
  have h1 : IsInducedMinor (sFoldCycle s t') (blobGraph G) :=
    (isInducedMinor_iff.mpr ⟨B, hB⟩).trans
      ((isInducedMinor_of_embedding (Embedding.induce 𝒳)).trans
        (isInducedMinor_of_embedding (finBlobGraphEmbedding G)))
  have h2 : IsInducedMinor (sFoldCycle s t') G :=
    (theorem_blob_induced_minor_iff (everyComponentIsHole_sFoldCycle s ht'4)).mpr h1
  obtain ⟨M, hM⟩ := isInducedMinor_iff.mp h2
  exact isInducedMinor_iff.mpr
    ⟨contractSFoldCycleModel ht htt' M, isInducedMinorModel_contractSFoldCycleModel ht htt' hM⟩

end Theorem3

end Papers.arxiv_2602_18317

end
