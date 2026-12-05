module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455,
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18455.Deciders

/-!
# Computable Isomorphism Invariants and Automorphism Builders for Small $3$-Graphs

This module provides kernel-computable vertex-profile fingerprints, transposition automorphism
tests, and permutation-to-automorphism constructors for `UniformHypergraph 3 (Fin n)`
(`arXiv:2601.18455v1`), proved invariant under hypergraph isomorphisms under standard Lean axioms.

## Main declarations

- **Kernel-computable sorting**: `Papers.arxiv_2601_18455.orderedInsertBy`,
  `Papers.arxiv_2601_18455.sortBy`, `Papers.arxiv_2601_18455.listNatLe`.
- **Vertex-profile fingerprint**: `Papers.arxiv_2601_18455.encodeProfile`,
  `Papers.arxiv_2601_18455.profileLe`, `Papers.arxiv_2601_18455.vertexProfile`,
  `Papers.arxiv_2601_18455.isoFingerprint`,
  `Papers.arxiv_2601_18455.isoFingerprint_eq_of_iso`,
  `Papers.arxiv_2601_18455.not_isIso_of_isoFingerprint_ne`.
- **Automorphisms & transposition invariant**: `Papers.arxiv_2601_18455.mkAutOfPerm`,
  `Papers.arxiv_2601_18455.hasTranspositionAut`,
  `Papers.arxiv_2601_18455.hasTranspositionAut_eq_of_iso`,
  `Papers.arxiv_2601_18455.not_isIso_of_hasTranspositionAut_ne`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Theorem 1.1 (`mainthm`) and Appendix A
  (`Table: Extremal hypergraphs`, pairwise non-isomorphism and automorphism orbits).
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Kernel-computable sorting helper -/

section SortHelper

/-- Insert `a` into a list `l` while preserving order with respect to `le`. -/
@[expose] def orderedInsertBy {α : Type*} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: orderedInsertBy le a l

/-- Kernel-exposed insertion sort using a Boolean comparator `le`. -/
@[expose] def sortBy {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: l => orderedInsertBy le a (sortBy le l)

private lemma orderedInsertBy_perm {α : Type*} (le : α → α → Bool) (a : α) :
    ∀ l : List α, List.Perm (orderedInsertBy le a l) (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    dsimp only [orderedInsertBy]; split_ifs
    · exact List.Perm.refl _
    · exact ((orderedInsertBy_perm le a l).cons b).trans (List.Perm.swap a b l)

private lemma sortBy_perm {α : Type*} (le : α → α → Bool) :
    ∀ l : List α, List.Perm (sortBy le l) l
  | [] => List.Perm.refl _
  | a :: l => (orderedInsertBy_perm le a _).trans ((sortBy_perm le l).cons a)

private lemma orderedInsertBy_pairwise {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (a : α) : ∀ {l : List α}, l.Pairwise (fun x y ↦ le x y = true) →
      (orderedInsertBy le a l).Pairwise (fun x y ↦ le x y = true)
  | [], _ => List.pairwise_singleton _ _
  | b :: l, hl => by
    dsimp only [orderedInsertBy]; split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, hl⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h
      · exact htrans a b c h ((List.pairwise_cons.mp hl).1 c hc')
    · have hba : le b a = true := (htotal a b).resolve_left h
      refine List.pairwise_cons.mpr ⟨fun c hc ↦ ?_,
        orderedInsertBy_pairwise htrans htotal a (List.pairwise_cons.mp hl).2⟩
      rcases List.mem_cons.mp ((orderedInsertBy_perm le a l).mem_iff.mp hc) with rfl | hc'
      · exact hba
      · exact (List.pairwise_cons.mp hl).1 c hc'

private lemma sortBy_pairwise {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true) :
    ∀ l : List α, (sortBy le l).Pairwise (fun x y ↦ le x y = true)
  | [] => List.Pairwise.nil
  | a :: l => orderedInsertBy_pairwise htrans htotal a (sortBy_pairwise htrans htotal l)

private lemma sortBy_nat_sortedLE (l : List ℕ) :
    (sortBy (fun a b ↦ decide (a ≤ b)) l).SortedLE :=
  List.sortedLE_iff_pairwise.mpr <| (sortBy_pairwise (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun _ _ _ h₁ h₂ ↦ decide_eq_true (Nat.le_trans (of_decide_eq_true h₁)
      (of_decide_eq_true h₂)))
    (fun a b ↦ (Nat.le_total a b).imp decide_eq_true decide_eq_true) l).imp
    fun h ↦ of_decide_eq_true h

private lemma sortBy_nat_eq_of_perm {l₁ l₂ : List ℕ} (hp : List.Perm l₁ l₂) :
    sortBy (fun a b ↦ decide (a ≤ b)) l₁ = sortBy (fun a b ↦ decide (a ≤ b)) l₂ :=
  List.Perm.eq_of_sortedLE (sortBy_nat_sortedLE l₁) (sortBy_nat_sortedLE l₂)
    (((sortBy_perm _ l₁).trans hp).trans (sortBy_perm _ l₂).symm)

end SortHelper

/-! ### Isomorphism fingerprint and transposition automorphism helpers -/

section IsomorphismInvariants

/-- Computable lexicographic comparison `l₁ ≤ l₂` on `List ℕ`. -/
@[expose] def listNatLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then listNatLe as bs else decide (a < b)

private lemma listNatLe_total : ∀ a b : List ℕ, listNatLe a b = true ∨ listNatLe b a = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | x :: xs, y :: ys => by
    by_cases h : x = y
    · subst h; simp only [listNatLe, ↓reduceIte]; exact listNatLe_total xs ys
    · simp only [listNatLe, h, Ne.symm h, ↓reduceIte, decide_eq_true_eq]
      exact lt_or_gt_of_ne h

private lemma listNatLe_trans :
    ∀ {a b c : List ℕ}, listNatLe a b = true → listNatLe b c = true → listNatLe a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, hab, _ => by simp [listNatLe] at hab
  | _ :: _, _ :: _, [], _, hbc => by simp [listNatLe] at hbc
  | x :: xs, y :: ys, z :: zs, hab, hbc => by
    dsimp only [listNatLe] at hab hbc ⊢
    by_cases hxy : x = y <;> by_cases hyz : y = z
    · subst hxy hyz; simp only [↓reduceIte] at hab hbc ⊢; exact listNatLe_trans hab hbc
    · subst hxy; simp only [↓reduceIte] at hab; simp only [hyz, ↓reduceIte] at hbc ⊢; exact hbc
    · subst hyz; simp only [↓reduceIte] at hbc; simp only [hxy, ↓reduceIte] at hab ⊢; exact hab
    · simp only [hxy, hyz, ↓reduceIte, decide_eq_true_eq] at hab hbc
      have hlt : x < z := hab.trans hbc; simp [hlt.ne, hlt]

private lemma listNatLe_antisymm :
    ∀ {a b : List ℕ}, listNatLe a b = true → listNatLe b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, hba => by simp [listNatLe] at hba
  | _ :: _, [], hab, _ => by simp [listNatLe] at hab
  | x :: xs, y :: ys, hab, hba => by
    dsimp only [listNatLe] at hab hba; by_cases h : x = y
    · subst h; simp only [↓reduceIte] at hab hba
      exact congrArg (x :: ·) (listNatLe_antisymm hab hba)
    · have h' : y ≠ x := Ne.symm h
      simp only [h, h', ↓reduceIte, decide_eq_true_eq] at hab hba
      exact absurd (hab.trans hba) (lt_irrefl x)

/-- Length-prefixed `List ℕ` encoding of a vertex profile `ℕ × ℕ × List ℕ × List ℕ × List ℕ`
for computable total lexicographic sorting. -/
@[expose] def encodeProfile (p : ℕ × ℕ × List ℕ × List ℕ × List ℕ) : List ℕ :=
  p.1 :: p.2.1 :: p.2.2.1.length :: (p.2.2.1 ++ p.2.2.2.1.length :: (p.2.2.2.1 ++ p.2.2.2.2))

private lemma list_prefix_eq_of_append {α : Type*} :
    ∀ {l₁ l₂ t₁ t₂ : List α}, l₁.length = l₂.length → l₁ ++ t₁ = l₂ ++ t₂ → l₁ = l₂ ∧ t₁ = t₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, _ :: _, _, _, hlen, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have hrec := list_prefix_eq_of_append (Nat.succ.inj hlen) h.2
    rw [h.1, hrec.1]; exact ⟨rfl, hrec.2⟩

private lemma encodeProfile_injective : Function.Injective encodeProfile := by
  rintro ⟨d₁, n₁, l₁₁, l₁₂, l₁₃⟩ ⟨d₂, n₂, l₂₁, l₂₂, l₂₃⟩ hEq
  simp only [encodeProfile, List.cons.injEq] at hEq
  rcases hEq with ⟨rfl, rfl, hlen1, hrest⟩
  obtain ⟨rfl, htail1⟩ := list_prefix_eq_of_append hlen1 hrest
  simp only [List.cons.injEq] at htail1
  obtain ⟨rfl, rfl⟩ := list_prefix_eq_of_append htail1.1 htail1.2; rfl

/-- Computable total preorder on vertex profiles `ℕ × ℕ × List ℕ × List ℕ × List ℕ`. -/
@[expose] def profileLe (a b : ℕ × ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  listNatLe (encodeProfile a) (encodeProfile b)

/-- Computable degree-neighborhood-codegree-edge-sum profile of a single vertex `v` in `H`,
expressed purely on `edgeList H` for fast kernel `decide`. -/
@[expose] def vertexProfile {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (v : Fin n) :
    ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  let es := edgeList H
  let deg (w : Fin n) : ℕ := (es.filter (w ∈ ·)).length
  let incN := (List.finRange n).filter fun w ↦
    decide (w ≠ v) && es.any (fun e ↦ decide (v ∈ e ∧ w ∈ e))
  let natLe (a b : ℕ) : Bool := decide (a ≤ b)
  let pairCodegs := sortBy natLe ((List.finRange n).map fun w ↦
    if v = w then 0 else (es.filter (fun e ↦ decide (v ∈ e ∧ w ∈ e))).length)
  let incDegs := sortBy natLe (incN.map deg)
  let incEdgeDegSums := sortBy natLe ((es.filter (v ∈ ·)).map fun e ↦
    ((List.finRange n).filter (· ∈ e) |>.map deg).sum)
  (deg v, incN.length, pairCodegs, incDegs, incEdgeDegSums)

/-- Sorted list of vertex profiles `(deg, |N|, sorted codegrees, sorted neighbor degrees,
sorted incident-edge degree sums)` over all `v : Fin n` — a canonical isomorphism invariant. -/
@[expose] def isoFingerprint {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    List (ℕ × ℕ × List ℕ × List ℕ × List ℕ) :=
  sortBy profileLe ((List.finRange n).map (vertexProfile H))

private lemma deg_edgeList_eq {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (v : Fin n) :
    ((edgeList H).filter (v ∈ ·)).length = H.degree v := by
  rw [degree_def, incEdges_def]
  have hset : ((edgeList H).filter (v ∈ ·)).toFinset = H.edges.filter (v ∈ ·) := by ext e; simp
  rw [← hset, List.toFinset_card_of_nodup ((edgeList_nodup H).filter _)]

private lemma incN_length_eq {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (v : Fin n) :
    ((List.finRange n).filter fun w ↦
      decide (w ≠ v) && (edgeList H).any (fun e ↦ decide (v ∈ e ∧ w ∈ e))).length =
      #(incNeighbors H v) := by
  have hset : ((List.finRange n).filter fun w ↦
      decide (w ≠ v) && (edgeList H).any (fun e ↦ decide (v ∈ e ∧ w ∈ e))).toFinset =
      incNeighbors H v := by
    ext w
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, mem_edgeList_iff,
      mem_incNeighbors_iff]
  rw [← hset, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

private lemma pairCodeg_edgeList_eq {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (v w : Fin n) :
    (if v = w then 0 else ((edgeList H).filter (fun e ↦ decide (v ∈ e ∧ w ∈ e))).length) =
      #(pairNeighbors H v w) := by
  by_cases hvw : v = w
  · subst hvw; simp only [↓reduceIte]; symm; rw [Finset.card_eq_zero]; ext z; simp
  · simp only [hvw, ↓reduceIte]; rw [card_pairNeighbors_eq_codegree hvw, codegree_def]
    have hset : ((edgeList H).filter (fun e ↦ decide (v ∈ e ∧ w ∈ e))).toFinset =
        H.edges.filter ({v, w} ⊆ ·) := by
      ext e; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_edgeList_iff,
        Finset.mem_filter, insert_subset_iff, singleton_subset_iff]
    rw [← hset, List.toFinset_card_of_nodup ((edgeList_nodup H).filter _)]

private lemma sum_filter_finRange_eq_finset_sum {n : ℕ} (e : Finset (Fin n)) (f : Fin n → ℕ) :
    (((List.finRange n).filter (· ∈ e)).map f).sum = e.sum f := by
  have hnd : ((List.finRange n).filter (· ∈ e)).Nodup := (List.nodup_finRange n).filter _
  have hset : ((List.finRange n).filter (· ∈ e)).toFinset = e := by ext x; simp
  exact (List.sum_toFinset f hnd).symm.trans (congrArg (Finset.sum · f) hset)

private lemma iso_mem_pairNeighbors_iff {n : ℕ} {H₁ H₂ : UniformHypergraph 3 (Fin n)}
    (eH : H₁.Iso H₂) {u v w : Fin n} :
    eH w ∈ pairNeighbors H₂ (eH u) (eH v) ↔ w ∈ pairNeighbors H₁ u v := by
  simp only [mem_pairNeighbors_iff, (EquivLike.injective eH).ne_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  have himg : ({eH u, eH v, eH w} : Finset (Fin n)) =
      ({u, v, w} : Finset (Fin n)).map eH.toEquiv.toEmbedding := by ext z; simp [Iso.coe_toEquiv]
  rw [himg, eH.map_mem_edges_iff]

private lemma iso_card_pairNeighbors_eq {n : ℕ} {H₁ H₂ : UniformHypergraph 3 (Fin n)}
    (eH : H₁.Iso H₂) (u v : Fin n) :
    #(pairNeighbors H₂ (eH u) (eH v)) = #(pairNeighbors H₁ u v) := by
  refine card_bij (fun z _ ↦ eH.symm z) ?_ (fun _ _ _ _ h ↦ eH.symm.injective h) ?_
  · intro z hz
    have hinv : eH (eH.symm z) = z := by
      rw [← Iso.coe_toEquiv eH, ← Iso.coe_toEquiv eH.symm, Iso.symm_toEquiv,
        Equiv.apply_symm_apply]
    exact (iso_mem_pairNeighbors_iff eH).mp (hinv.symm ▸ hz)
  · intro z hz; refine ⟨eH z, (iso_mem_pairNeighbors_iff eH).mpr hz, ?_⟩
    rw [← Iso.coe_toEquiv eH.symm, Iso.symm_toEquiv, ← Iso.coe_toEquiv eH,
      Equiv.symm_apply_apply]

private lemma vertexProfile_eq_of_iso {n : ℕ} {H₁ H₂ : UniformHypergraph 3 (Fin n)}
    (eH : H₁.Iso H₂) (v : Fin n) : vertexProfile H₂ (eH v) = vertexProfile H₁ v := by
  dsimp only [vertexProfile]
  simp only [deg_edgeList_eq, incN_length_eq, pairCodeg_edgeList_eq,
    sum_filter_finRange_eq_finset_sum]
  refine Prod.ext (eH.degree_eq v) (Prod.ext (card_incNeighbors_iso_eq eH v)
      (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · refine sortBy_nat_eq_of_perm
      ((((Equiv.Perm.map_finRange_perm eH.toEquiv).symm).map _).trans ?_)
    rw [List.map_map]
    exact List.Perm.of_eq (List.map_congr_left fun w _ ↦ by
      dsimp only [Function.comp_apply]; rw [Iso.coe_toEquiv, iso_card_pairNeighbors_eq eH])
  · refine sortBy_nat_eq_of_perm
      (((((Equiv.Perm.map_finRange_perm eH.toEquiv).symm).filter _).map _).trans ?_)
    rw [List.filter_map, List.map_map]
    have hfilt : (List.finRange n).filter ((fun w ↦
        decide (w ≠ eH v) && (edgeList H₂).any (fun e ↦ decide (eH v ∈ e ∧ w ∈ e))) ∘
          eH.toEquiv) = (List.finRange n).filter (fun w ↦
          decide (w ≠ v) && (edgeList H₁).any (fun e ↦ decide (v ∈ e ∧ w ∈ e))) := by
      refine List.filter_congr fun w _ ↦ Bool.eq_iff_iff.mpr ?_
      simp only [Function.comp_apply, Iso.coe_toEquiv, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true, mem_edgeList_iff]
      rw [← mem_incNeighbors_iff, ← mem_incNeighbors_iff]
      exact mem_incNeighbors_iso_iff eH
    rw [hfilt]; exact List.Perm.of_eq (List.map_congr_left fun w _ ↦ by
      dsimp only [Function.comp_apply]; rw [Iso.coe_toEquiv, eH.degree_eq])
  · refine sortBy_nat_eq_of_perm (((map_edgeList_perm_of_iso eH).symm.filter _).map _ |>.trans ?_)
    rw [List.filter_map, List.map_map]
    have hfilt : (edgeList H₁).filter ((fun e ↦ decide (eH v ∈ e)) ∘
        Finset.map eH.toEquiv.toEmbedding) = (edgeList H₁).filter (v ∈ ·) := by
      refine List.filter_congr fun e _ ↦ Bool.eq_iff_iff.mpr ?_
      simp only [Function.comp_apply, decide_eq_true_eq, Finset.mem_map, Equiv.coe_toEmbedding,
        Iso.coe_toEquiv]
      exact ⟨fun ⟨x, hx, hEq⟩ ↦ (EquivLike.injective eH) hEq ▸ hx, fun hv ↦ ⟨v, hv, rfl⟩⟩
    rw [hfilt]; exact List.Perm.of_eq (List.map_congr_left fun e _ ↦ by
      dsimp only [Function.comp_apply]; rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun w _ ↦ by
        simp only [Equiv.coe_toEmbedding, Iso.coe_toEquiv, eH.degree_eq])

/-- Isomorphic `3`-uniform hypergraphs on `Fin n` have identical `isoFingerprint`. -/
theorem isoFingerprint_eq_of_iso {n : ℕ} {H₁ H₂ : UniformHypergraph 3 (Fin n)}
    (e : H₁.Iso H₂) : isoFingerprint H₁ = isoFingerprint H₂ := by
  dsimp only [isoFingerprint]
  have htrans : ∀ a b c, profileLe a b = true → profileLe b c = true → profileLe a c = true :=
    fun _ _ _ ↦ listNatLe_trans
  have htot : ∀ a b, profileLe a b = true ∨ profileLe b a = true :=
    fun a b ↦ listNatLe_total (encodeProfile a) (encodeProfile b)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦
      encodeProfile_injective (listNatLe_antisymm h₁ h₂))
    (sortBy_pairwise htrans htot _) (sortBy_pairwise htrans htot _) ?_
  refine ((sortBy_perm _ _).trans ?_).trans (sortBy_perm _ _).symm
  refine (((Equiv.Perm.map_finRange_perm e.toEquiv).symm).map _ |>.trans ?_).symm
  rw [List.map_map]; exact List.Perm.of_eq (List.map_congr_left fun v _ ↦ by
    dsimp only [Function.comp_apply]; rw [Iso.coe_toEquiv, vertexProfile_eq_of_iso e])

/-- Different `isoFingerprint`s certify non-isomorphism. -/
theorem not_isIso_of_isoFingerprint_ne {n : ℕ} {H₁ H₂ : UniformHypergraph 3 (Fin n)}
    (h : isoFingerprint H₁ ≠ isoFingerprint H₂) : ¬ H₁.IsIso H₂ := by
  intro hIso; rcases isIso_iff.mp hIso with ⟨e⟩; exact h (isoFingerprint_eq_of_iso e)

/-- Build an automorphism `H.Iso H` from a permutation `σ : Equiv.Perm (Fin n)` that maps
every hyperedge of `H` to a hyperedge of `H`. -/
@[expose] def mkAutOfPerm {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (σ : Equiv.Perm (Fin n))
    (h : (edgeList H).all (fun e ↦ decide (e.image σ ∈ H.edges)) = true) : H.Iso H where
  toEquiv := σ
  mem_edges_iff e _ := by
    have hmap : ∀ f ∈ H.edges, f.map σ.toEmbedding ∈ H.edges := fun f hf ↦ by
      have hf' := of_decide_eq_true (List.all_eq_true.mp h f (mem_edgeList_iff.mpr hf))
      rwa [Finset.map_eq_image]
    have himg_eq : H.edges.image (fun f ↦ f.map σ.toEmbedding) = H.edges :=
      Finset.eq_of_subset_of_card_le (fun g hg ↦ by
        rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩; exact hmap f hf)
        (by rw [Finset.card_image_of_injective _ (Finset.map_injective σ.toEmbedding)])
    refine ⟨fun he ↦ hmap e he, fun he ↦ ?_⟩
    rw [← himg_eq, Finset.mem_image] at he
    rcases he with ⟨f, hf, hEq⟩; rwa [← Finset.map_injective σ.toEmbedding hEq]

/-- Check whether `H : UniformHypergraph 3 (Fin n)` admits a transposition automorphism
`Equiv.swap u v` (`u ≠ v`). -/
@[expose] def hasTranspositionAut {n : ℕ} (H : UniformHypergraph 3 (Fin n)) : Bool :=
  (List.finRange n).any fun u ↦ ((List.finRange n).filter (u < ·)).any fun v ↦
    (edgeList H).all fun e ↦ decide (e.image (Equiv.swap u v) ∈ H.edges)

private lemma hasTranspositionAut_eq_true_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} :
    hasTranspositionAut H = true ↔
      ∃ u v : Fin n, u ≠ v ∧ ∀ e ∈ H.edges, e.image (Equiv.swap u v) ∈ H.edges := by
  dsimp only [hasTranspositionAut]
  simp only [List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.all_eq_true, mem_edgeList_iff]
  refine ⟨fun ⟨u, v, huv, hp⟩ ↦ ⟨u, v, huv.ne, hp⟩, fun ⟨u, v, huv, hp⟩ ↦ ?_⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact ⟨u, v, hlt, hp⟩
  · exact ⟨v, u, hgt, fun e he ↦ by rw [Equiv.swap_comm]; exact hp e he⟩

private lemma swap_conj_apply {n : ℕ} (ψ : Equiv.Perm (Fin n)) (u v y : Fin n) :
    ψ (Equiv.swap u v (ψ.symm y)) = Equiv.swap (ψ u) (ψ v) y := by
  by_cases hyu : y = ψ u
  · subst hyu; simp [Equiv.swap_apply_left]
  · by_cases hyv : y = ψ v
    · subst hyv; simp [Equiv.swap_apply_right]
    · have h1 : ψ.symm y ≠ u := fun h ↦ hyu (by rw [← h, ψ.apply_symm_apply])
      have h2 : ψ.symm y ≠ v := fun h ↦ hyv (by rw [← h, ψ.apply_symm_apply])
      simp [Equiv.swap_apply_of_ne_of_ne hyu hyv, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Isomorphic `3`-uniform hypergraphs on `Fin n` have equal `hasTranspositionAut`. -/
theorem hasTranspositionAut_eq_of_iso {n : ℕ} {H₁ H₂ : UniformHypergraph 3 (Fin n)}
    (e : H₁.Iso H₂) : hasTranspositionAut H₁ = hasTranspositionAut H₂ := by
  suffices hmp : ∀ {G₁ G₂ : UniformHypergraph 3 (Fin n)}, G₁.Iso G₂ →
      hasTranspositionAut G₁ = true → hasTranspositionAut G₂ = true from
    Bool.eq_iff_iff.mpr ⟨hmp e, hmp e.symm⟩
  intro G₁ G₂ φ h1; rcases hasTranspositionAut_eq_true_iff.mp h1 with ⟨u, v, huv, hpres⟩
  refine hasTranspositionAut_eq_true_iff.mpr
    ⟨φ u, φ v, (EquivLike.injective φ).ne huv, fun f hf ↦ ?_⟩
  let f₀ := f.map φ.symm.toEquiv.toEmbedding
  have hswap : (f₀.image (Equiv.swap u v)).map φ.toEquiv.toEmbedding ∈ G₂.edges :=
    φ.map_mem_edges_iff.mpr (hpres f₀ (φ.symm.map_mem_edges_iff.mpr hf))
  have hEq : f.image (Equiv.swap (φ u) (φ v)) =
      (f₀.image (Equiv.swap u v)).map φ.toEquiv.toEmbedding := by
    ext x; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding,
      f₀, Iso.symm_toEquiv, ← Iso.coe_toEquiv φ]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨Equiv.swap u v (φ.toEquiv.symm y),
        ⟨φ.toEquiv.symm y, ⟨y, hy, rfl⟩, rfl⟩, hxy ▸ swap_conj_apply φ.toEquiv u v y⟩,
      fun ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hxz⟩ ↦
        ⟨y, hy, hxz ▸ (swap_conj_apply φ.toEquiv u v y).symm⟩⟩
  rwa [hEq]

/-- Different `hasTranspositionAut` values certify non-isomorphism. -/
theorem not_isIso_of_hasTranspositionAut_ne {n : ℕ} {H₁ H₂ : UniformHypergraph 3 (Fin n)}
    (h : hasTranspositionAut H₁ ≠ hasTranspositionAut H₂) : ¬ H₁.IsIso H₂ := by
  intro hIso; rcases isIso_iff.mp hIso with ⟨e⟩; exact h (hasTranspositionAut_eq_of_iso e)

end IsomorphismInvariants

end Papers.arxiv_2601_18455
