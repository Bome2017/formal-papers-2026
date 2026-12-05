module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Hong-Jun Ge, "Wang-Qiu-Hu
   switching and isomorphism", arXiv:2606.13510, https://arxiv.org/abs/2606.13510. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13510.Preliminaries

/-!
# Clique Extensions of WQH-Type Graphs

Formalization of Section 3 of Abiad–Ge (`arXiv:2606.13510`),
proving that under hypotheses `(C1)–(C3)`, the $t$-clique extension of a WQH-type graph is
WQH-type and yields a cospectral, non-isomorphic pair under WQH-switching in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2606_13510.firstLayer`, `otherLayers`, `d3Type`, `d3TypeCount`,
  `cliqueExtWQHPartition`: layer subsets, $D_3$-types, counts $f_{i,m}(A)$, and lifted partition.
* `Papers.arxiv_2606_13510.isWQHType_cliqueExt`: `cliqueExt G t` is WQH-type.
* `Papers.arxiv_2606_13510.commonNeighborsCount_cliqueExt_lt_of_mem_Y`,
  `commonNeighborsCount_cliqueExt_wqhSwitch_lt_of_mem_Y`, `commonNeighborsCount_cliqueExt_eq_iff`,
  `commonNeighborsCount_cliqueExt_wqhSwitch_eq_iff`: common-neighbour bounds and characterizations.
* `Papers.arxiv_2606_13510.cliqueTemplateVal`,
  `commonNeighborsCount_cliqueExt_eq_cliqueTemplateVal`,
  `commonNeighborsCount_cliqueExt_wqhSwitch_eq_cliqueTemplateVal`: closed-form template identities.
* `Papers.arxiv_2606_13510.isEmpty_iso_cliqueExt_wqhSwitch`,
  `cliqueExt_wqhSwitch_cospectral_noniso`: cospectrality and non-isomorphism under `(C1)–(C3)`.

## Source correspondence

Section 3 of `arXiv:2606.13510`:
* $D_3$-type $\tau(x)$, counts $f_{i,m}(A)$, and lifted partition (lines 412–436).
* `\label{lem:clique-D}`, and `\label{thm:clique-wqh}` (lines 424–784).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13510

/-! ### 1. Layer Subsets, $D_3$-Types, and the Lifted WQH Partition -/

section Definitions

/-- The distinguished first layer `{j : Fin t | j.val = 0}` inside `Fin t`. -/
def firstLayer (t : ℕ) : Finset (Fin t) := Finset.univ.filter (fun j ↦ j.val = 0)
/-- The non-first layers `{j : Fin t | j.val ≠ 0}` inside `Fin t`. -/
def otherLayers (t : ℕ) : Finset (Fin t) := Finset.univ.filter (fun j ↦ j.val ≠ 0)
lemma firstLayer_def (t : ℕ) : firstLayer t = Finset.univ.filter (fun j ↦ j.val = 0) := by rfl
lemma otherLayers_def (t : ℕ) : otherLayers t = Finset.univ.filter (fun j ↦ j.val ≠ 0) := by rfl
@[simp, grind =] lemma mem_firstLayer {t : ℕ} {j : Fin t} : j ∈ firstLayer t ↔ j.val = 0 := by
  simp [firstLayer]
@[simp, grind =] lemma mem_otherLayers {t : ℕ} {j : Fin t} : j ∈ otherLayers t ↔ j.val ≠ 0 := by
  simp [otherLayers]
lemma disjoint_firstLayer_otherLayers (t : ℕ) : Disjoint (firstLayer t) (otherLayers t) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_otherLayers.mp h₂) (mem_firstLayer.mp h₁)
@[simp] lemma firstLayer_union_otherLayers (t : ℕ) :
    firstLayer t ∪ otherLayers t = Finset.univ := by ext j; simp [em (j.val = 0)]
lemma firstLayer_eq_singleton {t : ℕ} (ht : 0 < t) : firstLayer t = {⟨0, ht⟩} := by
  ext j; simp [Fin.ext_iff]
@[simp] lemma card_firstLayer_of_pos {t : ℕ} (ht : 0 < t) : (firstLayer t).card = 1 := by
  rw [firstLayer_eq_singleton ht, Finset.card_singleton]
@[simp] lemma card_otherLayers (t : ℕ) : (otherLayers t).card = t - 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j ↦ Fin.elim0 j)
  · have h := Finset.card_union_of_disjoint (disjoint_firstLayer_otherLayers t)
    rw [firstLayer_union_otherLayers, Finset.card_univ, Fintype.card_fin,
      card_firstLayer_of_pos ht] at h; omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The $D_3$-type $\tau(x) = N_G(x) \cap D_3$ of a vertex `x` with respect to partition `P`. -/
def d3Type (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V) (x : V) : Finset V :=
  G.neighborFinset x ∩ P.D₃
lemma d3Type_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V) (x : V) :
    d3Type G P x = G.neighborFinset x ∩ P.D₃ := by rfl
@[simp, grind =] lemma mem_d3Type {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} {x z : V} : z ∈ d3Type G P x ↔ G.Adj x z ∧ z ∈ P.D₃ := by simp [d3Type]
lemma d3Type_subset_D₃ (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V) (x : V) :
    d3Type G P x ⊆ P.D₃ := Finset.inter_subset_right
lemma card_d3Type_eq_setDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : WQHPartition V) (x : V) : (d3Type G P x).card = setDegree G P.D₃ x := by
  rw [d3Type_def, setDegree_def]

/-- The degree-refined $D_3$-type count
$f_{i, m}(A) = |\{x \in C_{i+1} : d_G(x) = m \land \tau(x) = A\}|$ for `i : Fin 2`. -/
def d3TypeCount (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V)
    (i : Fin 2) (m : ℤ) (A : Finset V) : ℕ :=
  ((P.side i).filter fun x ↦ (G.degree x : ℤ) = m ∧ d3Type G P x = A).card
lemma d3TypeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V)
    (i : Fin 2) (m : ℤ) (A : Finset V) : d3TypeCount G P i m A =
      ((P.side i).filter fun x ↦ (G.degree x : ℤ) = m ∧ d3Type G P x = A).card := by rfl
lemma d3TypeCount_of_not_subset_D₃ (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : WQHPartition V) (i : Fin 2) (m : ℤ) {A : Finset V} (hA : ¬ A ⊆ P.D₃) :
    d3TypeCount G P i m A = 0 := by
  rw [d3TypeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x _ ⟨_, rfl⟩; exact hA (d3Type_subset_D₃ G P x)
private lemma disj_prod_fst {α β : Type*} {A B : Finset α} {C D : Finset β} (h : Disjoint A B) :
    Disjoint (A ×ˢ C) (B ×ˢ D) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
  Finset.disjoint_left.mp h (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1
private lemma disj_prod_snd {α β : Type*} {A B : Finset α} {C D : Finset β} (h : Disjoint C D) :
    Disjoint (A ×ˢ C) (B ×ˢ D) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
  Finset.disjoint_left.mp h (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2

/-- The lifted 5-part WQH partition of `V × Fin t` associated with `P`. -/
def cliqueExtWQHPartition (P : WQHPartition V) (t : ℕ) : WQHPartition (V × Fin t) where
  C₁ := P.C₁ ×ˢ firstLayer t; C₂ := P.C₂ ×ˢ firstLayer t
  D₁ := P.D₁ ×ˢ Finset.univ; D₂ := P.D₂ ×ˢ Finset.univ
  D₃ := (P.S ×ˢ otherLayers t) ∪ (P.D₃ ×ˢ Finset.univ)
  disj_C₁_C₂ := disj_prod_fst P.disj_C₁_C₂; disj_C₁_D₁ := disj_prod_fst P.disj_C₁_D₁
  disj_C₁_D₂ := disj_prod_fst P.disj_C₁_D₂; disj_C₂_D₁ := disj_prod_fst P.disj_C₂_D₁
  disj_C₂_D₂ := disj_prod_fst P.disj_C₂_D₂; disj_D₁_D₂ := disj_prod_fst P.disj_D₁_D₂
  disj_C₁_D₃ := Finset.disjoint_union_right.mpr
    ⟨disj_prod_snd (disjoint_firstLayer_otherLayers t), disj_prod_fst P.disj_C₁_D₃⟩
  disj_C₂_D₃ := Finset.disjoint_union_right.mpr
    ⟨disj_prod_snd (disjoint_firstLayer_otherLayers t), disj_prod_fst P.disj_C₂_D₃⟩
  disj_D₁_D₃ := Finset.disjoint_union_right.mpr ⟨disj_prod_fst
    (P.disj_S_D₁_union_D₂.symm.mono_left Finset.subset_union_left), disj_prod_fst P.disj_D₁_D₃⟩
  disj_D₂_D₃ := Finset.disjoint_union_right.mpr ⟨disj_prod_fst
    (P.disj_S_D₁_union_D₂.symm.mono_left Finset.subset_union_right), disj_prod_fst P.disj_D₂_D₃⟩
  union_eq_univ := by
    ext ⟨x, a⟩; simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true,
      P.mem_S, mem_firstLayer, mem_otherLayers, iff_true]
    by_cases ha : a.val = 0 <;> rcases P.mem_parts x with hx | hx | hx | hx | hx <;> tauto

@[simp] lemma cliqueExtWQHPartition_C₁ (P : WQHPartition V) (t : ℕ) :
    (cliqueExtWQHPartition P t).C₁ = P.C₁ ×ˢ firstLayer t := by rfl
@[simp] lemma cliqueExtWQHPartition_C₂ (P : WQHPartition V) (t : ℕ) :
    (cliqueExtWQHPartition P t).C₂ = P.C₂ ×ˢ firstLayer t := by rfl
@[simp] lemma cliqueExtWQHPartition_D₁ (P : WQHPartition V) (t : ℕ) :
    (cliqueExtWQHPartition P t).D₁ = P.D₁ ×ˢ Finset.univ := by rfl
@[simp] lemma cliqueExtWQHPartition_D₂ (P : WQHPartition V) (t : ℕ) :
    (cliqueExtWQHPartition P t).D₂ = P.D₂ ×ˢ Finset.univ := by rfl
@[simp] lemma cliqueExtWQHPartition_D₃ (P : WQHPartition V) (t : ℕ) :
    (cliqueExtWQHPartition P t).D₃ = (P.S ×ˢ otherLayers t) ∪ (P.D₃ ×ˢ Finset.univ) := by rfl
@[simp] lemma cliqueExtWQHPartition_S (P : WQHPartition V) (t : ℕ) :
    (cliqueExtWQHPartition P t).S = P.S ×ˢ firstLayer t := by
  ext ⟨x, a⟩; simp [WQHPartition.mem_S, mem_firstLayer]; tauto
@[simp] lemma cliqueExtWQHPartition_Y (P : WQHPartition V) (t : ℕ) :
    (cliqueExtWQHPartition P t).Y = (P.S ×ˢ otherLayers t) ∪ (P.Y ×ˢ Finset.univ) := by
  ext ⟨x, a⟩; simp [WQHPartition.mem_Y, P.mem_S]; tauto
@[simp] lemma cliqueExtWQHPartition_side (P : WQHPartition V) (t : ℕ) (i : Fin 2) :
    (cliqueExtWQHPartition P t).side i = P.side i ×ˢ firstLayer t := by
  rw [WQHPartition.side_def, WQHPartition.side_def]; split_ifs <;> simp
@[simp] lemma cliqueExtWQHPartition_extPart (P : WQHPartition V) (t : ℕ) (i : Fin 2) :
    (cliqueExtWQHPartition P t).extPart i = P.extPart i ×ˢ Finset.univ := by
  rw [WQHPartition.extPart_def, WQHPartition.extPart_def]; split_ifs <;> simp
end Definitions

/-! ### 2. WQH-Type Verification for `cliqueExt G t` -/
section WQHTypeCliqueExt
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma setDegree_cliqueExt_firstLayer {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Finset V) (t : ℕ) (x : V) {a : Fin t} (ha : a ∈ firstLayer t) :
    setDegree (cliqueExt G t) (U ×ˢ firstLayer t) (x, a) = setDegree G U x := by
  rw [setDegree_eq_card_filter, setDegree_eq_card_filter]; refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, cliqueExt_adj] at hp ⊢
      exact ⟨hp.1.1, hp.2.elim (fun ⟨_, hne⟩ ↦ (hne (Fin.ext
        ((mem_firstLayer.mp ha).trans (mem_firstLayer.mp hp.1.2).symm))).elim) id⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact Prod.ext heq (Fin.ext ((mem_firstLayer.mp hp₁.1.2).trans
        (mem_firstLayer.mp hp₂.1.2).symm)))
    (fun z hz ↦ ⟨(z, a), by
      simp only [Finset.mem_filter, Finset.mem_product, cliqueExt_adj] at hz ⊢
      exact ⟨⟨hz.1, ha⟩, Or.inr hz.2⟩, rfl⟩)

/-- If `G` is WQH-type with respect to `P` and `P.S` is a clique in `G`, then `cliqueExt G t` is
WQH-type with respect to `cliqueExtWQHPartition P t`. -/
theorem isWQHType_cliqueExt {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hClique : G.IsClique (P.S : Set V)) (t : ℕ) :
    IsWQHType (cliqueExt G t) (cliqueExtWQHPartition P t) := by
  rw [isWQHType_def]; refine ⟨by simp [hG.card_C₁_eq_card_C₂], ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, a⟩ hu ⟨v, b⟩ hv
    simp only [cliqueExtWQHPartition_C₁, cliqueExtWQHPartition_C₂, Finset.mem_product] at hu hv ⊢
    rw [setDegree_cliqueExt_firstLayer P.C₁ t u hu.2, setDegree_cliqueExt_firstLayer P.C₂ t u hu.2,
      setDegree_cliqueExt_firstLayer P.C₂ t v hv.2, setDegree_cliqueExt_firstLayer P.C₁ t v hv.2]
    exact hG.deg_diff_eq hu.1 hv.1
  · rintro ⟨x, a⟩ hx; simp only [cliqueExtWQHPartition_C₁, Finset.mem_product] at hx; ext ⟨z, c⟩
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, cliqueExt_adj, Finset.mem_union,
      cliqueExtWQHPartition_D₁, cliqueExtWQHPartition_D₂, Finset.mem_product, Finset.mem_univ,
      and_true]
    exact ⟨fun ⟨hadj, hz⟩ ↦ hz.elim id (fun hz₂ ↦ (hadj.elim (fun ⟨h1, _⟩ ↦
      (Finset.disjoint_left.mp P.disj_C₁_D₂ hx.1 (h1 ▸ hz₂)).elim)
      (fun hGadj ↦ (hG.not_adj_of_mem_C₁_mem_D₂ hx.1 hz₂ hGadj).elim))),
      fun hz₁ ↦ ⟨Or.inr (hG.adj_of_mem_C₁_mem_D₁ hx.1 hz₁), Or.inl hz₁⟩⟩
  · rintro ⟨y, b⟩ hy; simp only [cliqueExtWQHPartition_C₂, Finset.mem_product] at hy; ext ⟨z, c⟩
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, cliqueExt_adj, Finset.mem_union,
      cliqueExtWQHPartition_D₁, cliqueExtWQHPartition_D₂, Finset.mem_product, Finset.mem_univ,
      and_true]
    exact ⟨fun ⟨hadj, hz⟩ ↦ hz.elim (fun hz₁ ↦ (hadj.elim (fun ⟨h1, _⟩ ↦
      (Finset.disjoint_left.mp P.disj_C₂_D₁ hy.1 (h1 ▸ hz₁)).elim)
      (fun hGadj ↦ (hG.not_adj_of_mem_C₂_mem_D₁ hy.1 hz₁ hGadj).elim))) id,
      fun hz₂ ↦ ⟨Or.inr (hG.adj_of_mem_C₂_mem_D₂ hy.1 hz₂), Or.inr hz₂⟩⟩
  · rintro ⟨w, c⟩ hw; simp only [cliqueExtWQHPartition_D₃, Finset.mem_union, Finset.mem_product,
      Finset.mem_univ, and_true] at hw
    rcases hw with ⟨hwS, hc⟩ | hwD₃
    · have hcw : ∀ U ⊆ P.S, setDegree (cliqueExt G t) (U ×ˢ firstLayer t) (w, c) =
          (firstLayer t).card * U.card := fun U hU ↦ by
        rw [(setDegree_eq_card_iff _ _ _).mpr (fun ⟨u, a⟩ hu ↦ by
          rw [Finset.mem_product] at hu; rw [cliqueExt_adj]
          exact if hwu : w = u then Or.inl ⟨hwu, fun hca ↦ (mem_otherLayers.mp hc)
              ((congrArg Fin.val hca).trans (mem_firstLayer.mp hu.2))⟩
            else Or.inr (hClique hwS (hU hu.1) hwu)), Finset.card_product, mul_comm]
      rw [cliqueExtWQHPartition_C₁, cliqueExtWQHPartition_C₂, hcw P.C₁ (fun _ h ↦ P.mem_S.mpr
        (Or.inl h)), hcw P.C₂ (fun _ h ↦ P.mem_S.mpr (Or.inr h)), hG.card_C₁_eq_card_C₂]
    · have hcd : ∀ U : Finset V, Disjoint U P.D₃ → setDegree (cliqueExt G t)
          (U ×ˢ firstLayer t) (w, c) = (firstLayer t).card * setDegree G U w := fun U hdisj ↦ by
        rw [setDegree_eq_card_filter, setDegree_eq_card_filter, show (U ×ˢ firstLayer t).filter
            ((cliqueExt G t).Adj (w, c)) = (U.filter (G.Adj w)) ×ˢ firstLayer t by
          ext ⟨u, a⟩; simp only [Finset.mem_filter, Finset.mem_product, cliqueExt_adj]
          exact ⟨fun ⟨⟨hu, ha⟩, h⟩ ↦ ⟨⟨hu, h.elim (fun ⟨hwu, _⟩ ↦
            (Finset.disjoint_left.mp hdisj hu (hwu ▸ hwD₃)).elim) id⟩, ha⟩,
            fun ⟨⟨hu, hG⟩, ha⟩ ↦ ⟨⟨hu, ha⟩, Or.inr hG⟩⟩, Finset.card_product, mul_comm]
      rw [cliqueExtWQHPartition_C₁, cliqueExtWQHPartition_C₂,
        hcd P.C₁ P.disj_C₁_D₃, hcd P.C₂ P.disj_C₂_D₃, hG.setDegree_D₃_eq hwD₃]

end WQHTypeCliqueExt

/-! ### 3. Common-Neighbour Bounds for External Vertices -/

section CommonNeighborBounds
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h <;> [left; right] <;> exact Fin.ext h
private lemma fin2_one_sub_one_sub (i : Fin 2) : 1 - (1 - i) = i := by
  rcases fin2_cases i with rfl | rfl <;> decide
private lemma mem_S_of_mem_side {P : WQHPartition V} {i : Fin 2} {x : V} (hx : x ∈ P.side i) :
    x ∈ P.S := by rw [P.mem_S]; rcases fin2_cases i with rfl | rfl <;> simp at hx <;> tauto
private lemma mem_side_or_other {P : WQHPartition V} {x : V} (hx : x ∈ P.S) (i : Fin 2) :
    x ∈ P.side i ∨ x ∈ P.side (1 - i) := by
  rw [P.mem_S] at hx; rcases fin2_cases i with rfl | rfl <;> simp [or_comm, hx]
private lemma disj_side {P : WQHPartition V} (i : Fin 2) : Disjoint (P.side i) (P.side (1 - i)) :=
  by rcases fin2_cases i with rfl | rfl <;> simp [P.disj_C₁_C₂, P.disj_C₁_C₂.symm]
private lemma card_side_eq_C₁ {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (i : Fin 2) : (P.side i).card = P.C₁.card := by
  rcases fin2_cases i with rfl | rfl <;> simp [hG.card_C₁_eq_card_C₂]
private lemma card_extPart_eq_D₁ {P : WQHPartition V} (hD : P.D₁.card = P.D₂.card) (i : Fin 2) :
    (P.extPart i).card = P.D₁.card := by rcases fin2_cases i with rfl | rfl <;> simp [hD]
private lemma adj_of_mem_side_mem_extPart {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {i : Fin 2} {x z : V}
    (hx : x ∈ P.side i) (hz : z ∈ P.extPart i) : G.Adj x z := by
  rcases fin2_cases i with rfl | rfl
  · exact hG.adj_of_mem_C₁_mem_D₁ (by simpa using hx) (by simpa using hz)
  · exact hG.adj_of_mem_C₂_mem_D₂ (by simpa using hx) (by simpa using hz)
private lemma not_adj_of_mem_side_mem_extPart_other {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {i : Fin 2} {x z : V}
    (hx : x ∈ P.side i) (hz : z ∈ P.extPart (1 - i)) : ¬ G.Adj x z := by
  rcases fin2_cases i with rfl | rfl
  · exact hG.not_adj_of_mem_C₁_mem_D₂ (by simpa using hx) (by simpa using hz)
  · exact hG.not_adj_of_mem_C₂_mem_D₁ (by simpa using hx) (by simpa using hz)
private lemma extPart_subset_D₁_union_D₂ {P : WQHPartition V} (i : Fin 2) :
    P.extPart i ⊆ P.D₁ ∪ P.D₂ := by
  rcases fin2_cases i with rfl | rfl
  · simp only [WQHPartition.extPart_zero]; exact Finset.subset_union_left
  · simp only [WQHPartition.extPart_one]; exact Finset.subset_union_right
private lemma mem_extPart_or_other {P : WQHPartition V} {z : V}
    (hz : z ∈ P.D₁ ∪ P.D₂) (i : Fin 2) : z ∈ P.extPart i ∨ z ∈ P.extPart (1 - i) := by
  rw [Finset.mem_union] at hz; rcases fin2_cases i with rfl | rfl <;> simp [or_comm, hz]
private lemma wqhSwitch_cliqueExt_adj_of_mem_S_D₃ {G : SimpleGraph V} (P : WQHPartition V)
    (t : ℕ) {x y : V} (hx : x ∈ P.S ∪ P.D₃) (hy : y ∈ P.S ∪ P.D₃) (a b : Fin t) :
    (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t)).Adj (x, a) (y, b) ↔
      (cliqueExt G t).Adj (x, a) (y, b) := by
  have hnot : ∀ u ∈ P.S ∪ P.D₃, ∀ c : Fin t,
      (u, c) ∉ (cliqueExtWQHPartition P t).D₁ ∪ (cliqueExtWQHPartition P t).D₂ := fun u hu c hc ↦ by
    simp only [Finset.mem_union, cliqueExtWQHPartition_D₁, cliqueExtWQHPartition_D₂,
      Finset.mem_product, Finset.mem_univ, and_true, P.mem_S] at hu hc
    rcases hu with (h | h) | h <;> rcases hc with h' | h' <;> first
      | exact Finset.disjoint_left.mp P.disj_C₁_D₁ h h'
      | exact Finset.disjoint_left.mp P.disj_C₁_D₂ h h'
      | exact Finset.disjoint_left.mp P.disj_C₂_D₁ h h'
      | exact Finset.disjoint_left.mp P.disj_C₂_D₂ h h'
      | exact Finset.disjoint_right.mp P.disj_D₁_D₃ h h'
      | exact Finset.disjoint_right.mp P.disj_D₂_D₃ h h'
  rw [wqhSwitch_def]; split_ifs with hcut
  · exact (hcut.elim (fun h ↦ hnot y hy b h.2) (fun h ↦ hnot x hx a h.2)).elim
  · rfl
private lemma wqhSwitch_cliqueExt_adj_of_mem_side_extPart {G : SimpleGraph V}
    {P : WQHPartition V} (t : ℕ) {i : Fin 2} {x z : V} (hx : x ∈ P.side i)
    {a : Fin t} (ha : a.val = 0) (hz : z ∈ P.extPart (1 - i)) (c : Fin t) :
    (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t)).Adj (x, a) (z, c) := by
  rcases fin2_cases i with rfl | rfl
  · exact wqhSwitch_adj_of_mem_C₁_mem_D₂ (P := cliqueExtWQHPartition P t)
      (Finset.mem_product.mpr ⟨by simpa using hx, mem_firstLayer.mpr ha⟩)
      (Finset.mem_product.mpr ⟨by simpa using hz, Finset.mem_univ c⟩)
  · exact wqhSwitch_adj_of_mem_C₂_mem_D₁ (P := cliqueExtWQHPartition P t)
      (Finset.mem_product.mpr ⟨by simpa using hx, mem_firstLayer.mpr ha⟩)
      (Finset.mem_product.mpr ⟨by simpa using hz, Finset.mem_univ c⟩)
private lemma not_wqhSwitch_cliqueExt_adj_of_mem_side_extPart {G : SimpleGraph V}
    {P : WQHPartition V} (t : ℕ) {i : Fin 2} {x z : V} (hx : x ∈ P.side i)
    {a : Fin t} (ha : a.val = 0) (hz : z ∈ P.extPart i) (c : Fin t) :
    ¬ (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t)).Adj (x, a) (z, c) := by
  rcases fin2_cases i with rfl | rfl
  · exact wqhSwitch_adj_of_mem_C₁_mem_D₁ (P := cliqueExtWQHPartition P t)
      (Finset.mem_product.mpr ⟨by simpa using hx, mem_firstLayer.mpr ha⟩)
      (Finset.mem_product.mpr ⟨by simpa using hz, Finset.mem_univ c⟩)
  · exact wqhSwitch_adj_of_mem_C₂_mem_D₂ (P := cliqueExtWQHPartition P t)
      (Finset.mem_product.mpr ⟨by simpa using hx, mem_firstLayer.mpr ha⟩)
      (Finset.mem_product.mpr ⟨by simpa using hz, Finset.mem_univ c⟩)
private lemma commonNeighborsCount_add_card_le_degree {V' : Type*} [Fintype V'] [DecidableEq V']
    {X : SimpleGraph V'} [DecidableRel X.Adj] {u v : V'} {U : Finset V'}
    (hu : ∀ w ∈ U, X.Adj u w) (hv : ∀ w ∈ U, ¬ X.Adj v w) :
    commonNeighborsCount X u v + U.card ≤ X.degree u := by
  have hsub : U ⊆ X.neighborFinset u := fun w hw ↦ (X.mem_neighborFinset u w).mpr (hu w hw)
  have hle : (X.neighborFinset u ∩ X.neighborFinset v).card ≤ (X.neighborFinset u \ U).card :=
    Finset.card_le_card fun w hw ↦ by
      rw [Finset.mem_inter, X.mem_neighborFinset, X.mem_neighborFinset] at hw
      exact Finset.mem_sdiff.mpr ⟨(X.mem_neighborFinset u w).mpr hw.1, fun hwU ↦ hv w hwU hw.2⟩
  have hcard := Finset.card_union_of_disjoint
    (disjoint_sdiff_self_left : Disjoint (X.neighborFinset u \ U) U)
  rw [Finset.sdiff_union_of_subset hsub, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  rw [commonNeighborsCount_def]; omega
private lemma exists_nonAdj_S_ne {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s)
    {i : Fin 2} {x y : V} (hx : x ∈ P.side i) (hy : y ∈ P.D₃) :
    ∃ z ∈ P.S, z ≠ x ∧ ¬ G.Adj y z := by
  obtain ⟨s, hsS, hs⟩ := hC3 y hy; by_cases hsx : s = x
  · subst hsx
    have hlt : setDegree G (P.side i) y < (P.side i).card := by
      by_contra hge; exact hs ((setDegree_eq_card_iff G (P.side i) y).mp
        (le_antisymm (setDegree_le_card G (P.side i) y) (Nat.le_of_not_lt hge)) s hx)
    have hset : setDegree G (P.side (1 - i)) y = setDegree G (P.side i) y := by
      rcases fin2_cases i with rfl | rfl <;> simp [hG.setDegree_D₃_eq hy]
    have hne : ¬ ∀ z ∈ P.side (1 - i), G.Adj y z := fun h ↦ by
      rw [(setDegree_eq_card_iff G (P.side (1 - i)) y).mpr h, card_side_eq_C₁ hG,
        ← card_side_eq_C₁ hG i] at hset; omega
    push Not at hne; obtain ⟨z, hz, hnyz⟩ := hne
    exact ⟨z, mem_S_of_mem_side hz, fun hzx ↦ Finset.disjoint_left.mp (disj_side i) hx (hzx ▸ hz),
      hnyz⟩
  · exact ⟨s, hsS, hsx, hs⟩
private lemma commonNeighborsCount_lt_of_mem_D₃_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hClique : G.IsClique (P.S : Set V)) (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s)
    {X : SimpleGraph (V × Fin t)} [DecidableRel X.Adj] (hAdj : ∀ u ∈ P.S ∪ P.D₃,
      ∀ v ∈ P.S ∪ P.D₃, ∀ c d : Fin t, X.Adj (u, c) (v, d) ↔ (cliqueExt G t).Adj (u, c) (v, d))
    {i : Fin 2} {x y : V} (hx : x ∈ P.side i) (hy₃ : y ∈ P.D₃) (a b : Fin t)
    {ℓ : ℤ} (hdegX : (X.degree (x, a) : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 1) :
    (commonNeighborsCount X (x, a) (y, b) : ℤ) < (t : ℤ) * ℓ + (t : ℤ) - 2 := by
  have hxS : x ∈ P.S := mem_S_of_mem_side hx
  obtain ⟨z, hzS, hzx, hnyz⟩ := exists_nonAdj_S_ne hG hC3 hx hy₃
  let U : Finset (V × Fin t) := ({z} : Finset V) ×ˢ Finset.univ
  have hU := commonNeighborsCount_add_card_le_degree (X := X) (u := (x, a)) (v := (y, b)) (U := U)
    (fun ⟨w, c⟩ hwc ↦ by
      rw [Finset.mem_product, Finset.mem_singleton] at hwc; dsimp only at hwc
      rw [hAdj x (Finset.mem_union_left _ hxS) w (Finset.mem_union_left _ (hwc.1 ▸ hzS)) a c,
        cliqueExt_adj]; exact Or.inr (hwc.1 ▸ hClique hxS hzS hzx.symm))
    (fun ⟨w, c⟩ hwc hadj ↦ by
      rw [Finset.mem_product, Finset.mem_singleton] at hwc; dsimp only at hwc
      have hwS : w ∈ P.S := hwc.1 ▸ hzS
      rw [hAdj y (Finset.mem_union_right _ hy₃) w (Finset.mem_union_left _ hwS) b c,
        cliqueExt_adj] at hadj
      have hyw : y ≠ w := fun h ↦
        Finset.disjoint_left.mp P.disj_S_Y hwS (h ▸ P.mem_Y.mpr (Or.inr (Or.inr hy₃)))
      exact hadj.elim (fun ⟨h1, _⟩ ↦ hyw h1) (fun hGadj ↦ hnyz (hwc.1 ▸ hGadj)))
  have hUcard : U.card = t := by simp [U]
  omega
private lemma deg_cliqueExt_int {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    {x : V} {ℓ : ℤ} (hdeg : (G.degree x : ℤ) = ℓ) (a : Fin t) :
    ((cliqueExt G t).degree (x, a) : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 1 := by
  rw [degree_cliqueExt G t (x, a)]; dsimp only; zify [ht]; rw [hdeg]; ring
private lemma deg_wqhSwitch_cliqueExt_int {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (hClique : G.IsClique (P.S : Set V))
    (hD : P.D₁.card = P.D₂.card) {t : ℕ} (ht : 1 ≤ t) {x : V} {ℓ : ℤ}
    (hdeg : (G.degree x : ℤ) = ℓ) (a : Fin t) :
    ((wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t)).degree (x, a) : ℤ) =
      (t : ℤ) * ℓ + (t : ℤ) - 1 := by
  have hnat : (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t)).degree (x, a) =
      t * G.degree x + (t - 1) := by
    rw [(isWQHType_cliqueExt hG hClique t).degree_wqhSwitch_eq (by simp [hD]) (x, a)]
    exact degree_cliqueExt G t (x, a)
  rw [hnat]; zify [ht]; rw [hdeg]; ring

/-- Common-neighbour bound for `(x, a)` in `S` and `(y, b)` in `Y` in `cliqueExt G t`. -/
theorem commonNeighborsCount_cliqueExt_lt_of_mem_Y {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hC : 3 ≤ P.C₁.card) (hClique : G.IsClique (P.S : Set V))
    (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s)
    {i : Fin 2} {x y : V} (hx : x ∈ P.side i) (hy : y ∈ P.Y)
    {ℓ : ℤ} (hdeg : (G.degree x : ℤ) = ℓ) (a b : Fin t) :
    (commonNeighborsCount (cliqueExt G t) (x, a) (y, b) : ℤ) < (t : ℤ) * ℓ + (t : ℤ) - 2 := by
  have hxS : x ∈ P.S := mem_S_of_mem_side hx
  have hdegH := deg_cliqueExt_int (G := G) (by omega : 1 ≤ t) hdeg a
  have hext : ∀ j : Fin 2, y ∈ P.extPart j →
      (commonNeighborsCount (cliqueExt G t) (x, a) (y, b) : ℤ) < (t : ℤ) * ℓ + (t : ℤ) - 2 := by
    intro j hyj; let U : Finset (V × Fin t) := (P.side (1 - j) ×ˢ Finset.univ).erase (x, a)
    have hU := commonNeighborsCount_add_card_le_degree (X := cliqueExt G t) (u := (x, a))
      (v := (y, b)) (U := U) (fun ⟨z, c⟩ hzc ↦ by
        rw [Finset.mem_erase, Finset.mem_product] at hzc; rw [cliqueExt_adj]
        exact if hxz : x = z then Or.inl ⟨hxz, fun hac ↦ hzc.1 (Prod.ext hxz.symm hac.symm)⟩
          else Or.inr (hClique hxS (mem_S_of_mem_side hzc.2.1) hxz))
      (fun ⟨z, c⟩ hzc hadj ↦ by
        rw [Finset.mem_erase, Finset.mem_product] at hzc; rw [cliqueExt_adj] at hadj
        exact hadj.elim (fun ⟨h1, _⟩ ↦ Finset.disjoint_left.mp P.disj_S_D₁_union_D₂
            (mem_S_of_mem_side hzc.2.1) (h1 ▸ extPart_subset_D₁_union_D₂ j hyj))
          (fun hGadj ↦ not_adj_of_mem_side_mem_extPart_other hG hzc.2.1
            (by simpa [fin2_one_sub_one_sub] using hyj) hGadj.symm))
    have hUcard : 2 ≤ U.card := by
      have h1 : (P.side (1 - j) ×ˢ (Finset.univ : Finset (Fin t))).card - 1 ≤ U.card :=
        Finset.pred_card_le_card_erase
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_side_eq_C₁ hG] at h1
      have := Nat.mul_le_mul hC ht; omega
    omega
  rcases P.mem_Y.mp hy with hy₁ | hy₂ | hy₃
  · exact hext 0 (by simpa using hy₁)
  · exact hext 1 (by simpa using hy₂)
  · exact commonNeighborsCount_lt_of_mem_D₃_aux hG ht hClique hC3 (fun _ _ _ _ _ _ ↦ Iff.rfl)
      hx hy₃ a b hdegH

/-- Common-neighbour bound for `(x, a)` in `S` and `(y, b)` in `Y` in the WQH-switched
clique extension. -/
theorem commonNeighborsCount_cliqueExt_wqhSwitch_lt_of_mem_Y {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hD : P.D₁.card = P.D₂.card) (hC : 3 ≤ P.C₁.card) (hClique : G.IsClique (P.S : Set V))
    (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s)
    {i : Fin 2} {x y : V} (hx : x ∈ P.side i) (hy : y ∈ P.Y)
    {ℓ : ℤ} (hdeg : (G.degree x : ℤ) = ℓ) (a b : Fin t) :
    (commonNeighborsCount (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t))
      (x, a) (y, b) : ℤ) < (t : ℤ) * ℓ + (t : ℤ) - 2 := by
  let H := cliqueExt G t; let PH := cliqueExtWQHPartition P t; let H' := wqhSwitch H PH
  have hdegH' : (H'.degree (x, a) : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 1 :=
    deg_wqhSwitch_cliqueExt_int hG hClique hD (by omega : 1 ≤ t) hdeg a
  have hxS : x ∈ P.S := mem_S_of_mem_side hx
  change (commonNeighborsCount H' (x, a) (y, b) : ℤ) < (t : ℤ) * ℓ + (t : ℤ) - 2
  have hext : ∀ j : Fin 2, y ∈ P.extPart j →
      (commonNeighborsCount H' (x, a) (y, b) : ℤ) < (t : ℤ) * ℓ + (t : ℤ) - 2 := by
    intro j hyj; let U : Finset (V × Fin t) :=
      ((P.side j ×ˢ firstLayer t) ∪ (P.side (1 - j) ×ˢ otherLayers t)).erase (x, a)
    have hU := commonNeighborsCount_add_card_le_degree (X := H') (u := (x, a)) (v := (y, b))
      (U := U) (fun ⟨z, c⟩ hzc ↦ by
        rw [Finset.mem_erase, Finset.mem_union, Finset.mem_product, Finset.mem_product] at hzc
        have hzS : z ∈ P.S := hzc.2.elim (fun h ↦ mem_S_of_mem_side h.1)
          (fun h ↦ mem_S_of_mem_side h.1)
        rw [wqhSwitch_cliqueExt_adj_of_mem_S_D₃ P t (Finset.mem_union_left _ hxS)
          (Finset.mem_union_left _ hzS) a c, cliqueExt_adj]
        exact if hxz : x = z then Or.inl ⟨hxz, fun hac ↦ hzc.1 (Prod.ext hxz.symm hac.symm)⟩
          else Or.inr (hClique hxS hzS hxz))
      (fun ⟨z, c⟩ hzc hadj ↦ by
        rw [Finset.mem_erase, Finset.mem_union, Finset.mem_product, Finset.mem_product] at hzc
        rcases hzc.2 with ⟨hzj, hc⟩ | ⟨hzo, hc⟩
        · exact not_wqhSwitch_cliqueExt_adj_of_mem_side_extPart t hzj (mem_firstLayer.mp hc)
            hyj b hadj.symm
        · have hzD₃ : (z, c) ∈ PH.D₃ :=
            Finset.mem_union_left _ (Finset.mem_product.mpr ⟨mem_S_of_mem_side hzo, hc⟩)
          rw [wqhSwitch_adj_of_mem_D₃_right (G := H) (P := PH) hzD₃, cliqueExt_adj] at hadj
          exact hadj.elim (fun ⟨h1, _⟩ ↦ Finset.disjoint_left.mp P.disj_S_D₁_union_D₂
              (mem_S_of_mem_side hzo) (h1 ▸ extPart_subset_D₁_union_D₂ j hyj))
            (fun hGadj ↦ not_adj_of_mem_side_mem_extPart_other hG hzo
              (by simpa [fin2_one_sub_one_sub] using hyj) hGadj.symm))
    have hUcard : 2 ≤ U.card := by
      have h1 : ((P.side j ×ˢ firstLayer t) ∪ (P.side (1 - j) ×ˢ otherLayers t)).card - 1 ≤
          U.card := Finset.pred_card_le_card_erase
      rw [Finset.card_union_of_disjoint (disj_prod_fst (disj_side j)), Finset.card_product,
        Finset.card_product, card_firstLayer_of_pos (by omega), card_otherLayers,
        card_side_eq_C₁ hG, card_side_eq_C₁ hG, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)] at h1
      have := Nat.mul_le_mul hC ht; omega
    omega
  rcases P.mem_Y.mp hy with hy₁ | hy₂ | hy₃
  · exact hext 0 (by simpa using hy₁)
  · exact hext 1 (by simpa using hy₂)
  · exact commonNeighborsCount_lt_of_mem_D₃_aux hG ht hClique hC3
      (fun u hu v hv c d ↦ wqhSwitch_cliqueExt_adj_of_mem_S_D₃ P t hu hv c d) hx hy₃ a b hdegH'

end CommonNeighborBounds

/-! ### 4. Common-Neighbour Equalities in $H$ and $H'$ -/
section CommonNeighborCharacterizations
variable {V : Type*} [Fintype V] [DecidableEq V]

private def cnIn {V' : Type*} (X : SimpleGraph V') [DecidableRel X.Adj]
    (U : Finset V') (u v : V') : ℕ := (U.filter fun w ↦ X.Adj u w ∧ X.Adj v w).card
private lemma cnIn_union {V' : Type*} [DecidableEq V'] (X : SimpleGraph V') [DecidableRel X.Adj]
    {U W : Finset V'} (h : Disjoint U W) (u v : V') :
    cnIn X (U ∪ W) u v = cnIn X U u v + cnIn X W u v := by
  rw [cnIn, Finset.filter_union, Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]; rfl
private lemma commonNeighborsCount_eq_cnIn_parts {t : ℕ} (X : SimpleGraph (V × Fin t))
    [DecidableRel X.Adj] (P : WQHPartition V) (u v : V × Fin t) :
    commonNeighborsCount X u v = cnIn X (P.S ×ˢ Finset.univ) u v +
      cnIn X ((P.D₁ ∪ P.D₂) ×ˢ Finset.univ) u v + cnIn X (P.D₃ ×ˢ Finset.univ) u v := by
  have huniv : (Finset.univ : Finset (V × Fin t)) =
      (P.S ×ˢ Finset.univ) ∪ ((P.D₁ ∪ P.D₂) ×ˢ Finset.univ) ∪ (P.D₃ ×ˢ Finset.univ) := by
    ext ⟨w, _⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_product, and_true,
      P.mem_S, true_iff]; rcases P.mem_parts w with h | h | h | h | h <;> tauto
  rw [commonNeighborsCount_eq_card_filter, ← cnIn, huniv,
    cnIn_union X (Finset.disjoint_union_left.mpr
      ⟨disj_prod_fst (P.disj_S_Y.mono_right (fun _ h ↦ P.mem_Y.mpr (Or.inr (Or.inr h)))),
       disj_prod_fst (Finset.disjoint_union_left.mpr ⟨P.disj_D₁_D₃, P.disj_D₂_D₃⟩)⟩),
    cnIn_union X (disj_prod_fst P.disj_S_D₁_union_D₂)]
private lemma commonNeighborsCount_cliqueExt_same {G : SimpleGraph V} [DecidableRel G.Adj]
    (t : ℕ) (x : V) {a b : Fin t} (hab : a ≠ b) :
    commonNeighborsCount (cliqueExt G t) (x, a) (x, b) = (t - 2) + t * G.degree x := by
  rw [commonNeighborsCount_def, neighborFinset_cliqueExt, neighborFinset_cliqueExt,
    show (({x} : Finset V) ×ˢ Finset.univ.erase a ∪ G.neighborFinset x ×ˢ Finset.univ) ∩
        (({x} : Finset V) ×ˢ Finset.univ.erase b ∪ G.neighborFinset x ×ˢ Finset.univ) =
        ({x} : Finset V) ×ˢ ((Finset.univ.erase a).erase b) ∪ G.neighborFinset x ×ˢ Finset.univ by
      ext ⟨z, c⟩; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]; tauto,
    Finset.card_union_of_disjoint (disj_prod_fst (Finset.disjoint_singleton_left.mpr
      (by simp [G.mem_neighborFinset]))), Finset.card_product, Finset.card_product,
    Finset.card_singleton, one_mul, Finset.card_erase_of_mem (Finset.mem_erase.mpr
      ⟨hab.symm, Finset.mem_univ b⟩), Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]; omega
private lemma commonNeighborsCount_cliqueExt_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (t : ℕ) {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) (a b : Fin t) :
    commonNeighborsCount (cliqueExt G t) (x, a) (y, b) =
      t * commonNeighborsCount G x y + 2 * (t - 1) := by
  rw [commonNeighborsCount_def, neighborFinset_cliqueExt, neighborFinset_cliqueExt,
    show (({x} : Finset V) ×ˢ Finset.univ.erase a ∪ G.neighborFinset x ×ˢ Finset.univ) ∩
        (({y} : Finset V) ×ˢ Finset.univ.erase b ∪ G.neighborFinset y ×ˢ Finset.univ) =
        (({x} : Finset V) ×ˢ Finset.univ.erase a ∪ ({y} : Finset V) ×ˢ Finset.univ.erase b) ∪
          ((G.neighborFinset x ∩ G.neighborFinset y) ×ˢ Finset.univ) by
      ext ⟨z, c⟩; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true, G.mem_neighborFinset]
      exact ⟨fun ⟨hx, hy⟩ ↦ hx.elim (fun h1 ↦ hy.elim (fun h2 ↦ (hxy (h1.1.symm.trans h2.1)).elim)
          (fun _ ↦ Or.inl (Or.inl h1))) (fun h1 ↦ hy.elim (fun h2 ↦ Or.inl (Or.inr h2))
          (fun h2 ↦ Or.inr ⟨h1, h2⟩)),
        fun h ↦ h.elim (fun h' ↦ h'.elim (fun ⟨hzx, hca⟩ ↦ ⟨Or.inl ⟨hzx, hca⟩,
          Or.inr (hzx ▸ hadj.symm)⟩) (fun ⟨hzy, hcb⟩ ↦ ⟨Or.inr (hzy ▸ hadj), Or.inl ⟨hzy, hcb⟩⟩))
          (fun ⟨hxz, hyz⟩ ↦ ⟨Or.inr hxz, Or.inr hyz⟩)⟩,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨disj_prod_fst
      (Finset.disjoint_singleton_left.mpr fun h ↦ G.loopless.irrefl x
        ((G.mem_neighborFinset x x).mp (Finset.mem_inter.mp h).1)), disj_prod_fst
      (Finset.disjoint_singleton_left.mpr fun h ↦ G.loopless.irrefl y
        ((G.mem_neighborFinset y y).mp (Finset.mem_inter.mp h).2))⟩),
    Finset.card_union_of_disjoint (disj_prod_fst (Finset.disjoint_singleton.mpr hxy)),
    Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_singleton,
    Finset.card_singleton, one_mul, one_mul, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
    ← commonNeighborsCount_def, mul_comm (commonNeighborsCount G x y) t]; omega
private lemma erase_neighborFinset_subset_iff_d3Type {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (hClique : G.IsClique (P.S : Set V))
    {i : Fin 2} {x y : V} (hx : x ∈ P.side i) (hy : y ∈ P.side i) :
    (G.neighborFinset x).erase y ⊆ G.neighborFinset y ↔ d3Type G P x ⊆ d3Type G P y := by
  refine ⟨fun hsub z hz ↦ ?_, fun hd3 z hz ↦ ?_⟩
  · rw [mem_d3Type] at hz ⊢
    have hzy : z ≠ y := fun h ↦ Finset.disjoint_left.mp P.disj_S_Y (mem_S_of_mem_side hy)
      (h ▸ P.mem_Y.mpr (Or.inr (Or.inr hz.2)))
    exact ⟨(G.mem_neighborFinset y z).mp (hsub (Finset.mem_erase.mpr
      ⟨hzy, (G.mem_neighborFinset x z).mpr hz.1⟩)), hz.2⟩
  · rw [Finset.mem_erase, G.mem_neighborFinset] at hz; rw [G.mem_neighborFinset]
    rcases P.mem_S_or_mem_Y z with hzS | hzY
    · exact hClique (mem_S_of_mem_side hy) hzS hz.1.symm
    · rcases P.mem_Y.mp hzY with hz₁ | hz₂ | hz₃
      · exact (mem_extPart_or_other (Finset.mem_union_left _ hz₁) i).elim
          (adj_of_mem_side_mem_extPart hG hy)
          (fun h ↦ (not_adj_of_mem_side_mem_extPart_other hG hx h hz.2).elim)
      · exact (mem_extPart_or_other (Finset.mem_union_right _ hz₂) i).elim
          (adj_of_mem_side_mem_extPart hG hy)
          (fun h ↦ (not_adj_of_mem_side_mem_extPart_other hG hx h hz.2).elim)
      · exact (mem_d3Type.mp (hd3 (mem_d3Type.mpr ⟨hz.2, hz₃⟩))).1
private lemma lt_of_extPart_witness {P : WQHPartition V} {t : ℕ} (ht : 2 ≤ t)
    (hD_pos : 0 < P.D₁.card) (hD_eq : P.D₁.card = P.D₂.card)
    {X : SimpleGraph (V × Fin t)} [DecidableRel X.Adj] (u v : V × Fin t) {ℓ : ℤ}
    (hdegX : (X.degree u : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 1) (j : Fin 2)
    (hu : ∀ z ∈ P.extPart j, ∀ c : Fin t, X.Adj u (z, c))
    (hv : ∀ z ∈ P.extPart j, ∀ c : Fin t, ¬ X.Adj v (z, c)) :
    (commonNeighborsCount X u v : ℤ) < (t : ℤ) * ℓ + (t : ℤ) - 2 := by
  have hU := commonNeighborsCount_add_card_le_degree (X := X) (u := u) (v := v)
    (U := P.extPart j ×ˢ Finset.univ) (fun ⟨z, c⟩ hzc ↦ hu z (Finset.mem_product.mp hzc).1 c)
    (fun ⟨z, c⟩ hzc ↦ hv z (Finset.mem_product.mp hzc).1 c)
  have hUcard : t ≤ (P.extPart j ×ˢ (Finset.univ : Finset (Fin t))).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_extPart_eq_D₁ hD_eq j]
    exact Nat.le_mul_of_pos_left t hD_pos
  omega

/-- Exact characterization of common-neighbour counts equal to $M = t\ell + t - 2$ from a vertex
`(x, a)` in `S` inside `cliqueExt G t`. -/
theorem commonNeighborsCount_cliqueExt_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hD_pos : 0 < P.D₁.card) (hD_eq : P.D₁.card = P.D₂.card)
    (hC : 3 ≤ P.C₁.card) (hClique : G.IsClique (P.S : Set V))
    (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s)
    {i : Fin 2} {x y : V} (hx : x ∈ P.side i) {ℓ : ℤ} (hdeg : (G.degree x : ℤ) = ℓ)
    {a b : Fin t} (hne : (x, a) ≠ (y, b)) :
    (commonNeighborsCount (cliqueExt G t) (x, a) (y, b) : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 2 ↔
      y ∈ P.side i ∧ d3Type G P x ⊆ d3Type G P y := by
  rcases P.mem_S_or_mem_Y y with hyS | hyY
  · rcases mem_side_or_other hyS i with hyi | hyo
    · by_cases hyx : y = x
      · subst hyx; rw [commonNeighborsCount_cliqueExt_same t y (fun h ↦ hne (Prod.ext rfl h))]
        exact ⟨fun _ ↦ ⟨hyi, Finset.Subset.rfl⟩, fun _ ↦ by zify [ht]; rw [hdeg]; ring⟩
      · have hGadj : G.Adj x y := hClique (mem_S_of_mem_side hx) hyS (Ne.symm hyx)
        rw [commonNeighborsCount_cliqueExt_adj t (Ne.symm hyx) hGadj a b]
        have h1 : 1 ≤ t := by omega
        have hcomm_iff : commonNeighborsCount G x y = G.degree x - 1 ↔
            (G.neighborFinset x).erase y ⊆ G.neighborFinset y := by
          have hsub : G.neighborFinset x ∩ G.neighborFinset y ⊆ (G.neighborFinset x).erase y :=
            fun z hz ↦ by
              rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hz
              exact Finset.mem_erase.mpr ⟨fun hzy ↦ G.loopless.irrefl y (hzy ▸ hz.2),
                (G.mem_neighborFinset x z).mpr hz.1⟩
          have herase : ((G.neighborFinset x).erase y).card = G.degree x - 1 := by
            rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hGadj),
              SimpleGraph.card_neighborFinset_eq_degree]
          rw [commonNeighborsCount_def]
          exact ⟨fun hcard ↦ (Finset.eq_of_subset_of_card_le hsub (by omega)) ▸
              Finset.inter_subset_right,
            fun hsub' ↦ by have := Finset.card_le_card hsub; have := Finset.card_le_card (fun z hz ↦
              Finset.mem_inter.mpr ⟨Finset.erase_subset y _ hz, hsub' hz⟩); omega⟩
        have heq_iff : (t : ℤ) * (commonNeighborsCount G x y : ℤ) + 2 * ((t : ℤ) - 1) =
            (t : ℤ) * ℓ + (t : ℤ) - 2 ↔ commonNeighborsCount G x y = G.degree x - 1 :=
          ⟨fun heq ↦ by
            have := mul_left_cancel₀ (by omega : (t : ℤ) ≠ 0) (by rw [hdeg] at *; linarith :
              (t : ℤ) * (commonNeighborsCount G x y : ℤ) = (t : ℤ) * ((G.degree x : ℤ) - 1))
            have hdeg_pos : 1 ≤ G.degree x := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hGadj⟩
            omega,
           fun hnat ↦ by
            have hdeg_pos : 1 ≤ G.degree x := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hGadj⟩
            rw [show (commonNeighborsCount G x y : ℤ) = (G.degree x : ℤ) - 1 by omega, hdeg]
            ring⟩
        rw [show ((t * commonNeighborsCount G x y + 2 * (t - 1) : ℕ) : ℤ) =
            (t : ℤ) * (commonNeighborsCount G x y : ℤ) + 2 * ((t : ℤ) - 1) by zify [h1],
          heq_iff, hcomm_iff, erase_neighborFinset_subset_iff_d3Type hG hClique hx hyi]
        exact ⟨fun h ↦ ⟨hyi, h⟩, fun h ↦ h.2⟩
    · have hlt := lt_of_extPart_witness ht hD_pos hD_eq (x, a) (y, b)
        (deg_cliqueExt_int (G := G) (by omega : 1 ≤ t) hdeg a) i
        (fun z hz _ ↦ cliqueExt_adj.mpr (Or.inr (adj_of_mem_side_mem_extPart hG hx hz)))
        (fun z hz _ hadj ↦ by
          rw [cliqueExt_adj] at hadj
          exact hadj.elim (fun ⟨h1, _⟩ ↦ by
              have hyz : y = z := h1; exact Finset.disjoint_left.mp P.disj_S_D₁_union_D₂ hyS
                (hyz ▸ extPart_subset_D₁_union_D₂ i hz))
            (fun hGadj ↦ not_adj_of_mem_side_mem_extPart_other hG hyo
              (by rw [fin2_one_sub_one_sub]; exact hz) hGadj))
      exact ⟨fun _ ↦ by omega, fun ⟨hyi, _⟩ ↦ (Finset.disjoint_left.mp (disj_side i) hyi hyo).elim⟩
  · have hlt := commonNeighborsCount_cliqueExt_lt_of_mem_Y hG ht hC hClique hC3 hx hyY hdeg a b
    exact ⟨fun _ ↦ by omega, fun ⟨hyi, _⟩ ↦
      (Finset.disjoint_left.mp P.disj_S_Y (mem_S_of_mem_side hyi) hyY).elim⟩
private lemma setDegree_S_clique_eq {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hClique : G.IsClique (P.S : Set V)) {x : V} (hx : x ∈ P.S) :
    setDegree G P.S x = P.S.card - 1 := by
  rw [setDegree_eq_card_filter, show P.S.filter (G.Adj x) = P.S.erase x by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨fun hzx ↦ G.loopless.irrefl x (hzx ▸ h), hz⟩,
      fun ⟨hzx, hz⟩ ↦ ⟨hz, hClique hx hz hzx.symm⟩⟩, Finset.card_erase_of_mem hx]
private lemma degree_of_mem_side_clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (hD_eq : P.D₁.card = P.D₂.card)
    (hClique : G.IsClique (P.S : Set V)) {i : Fin 2} {x : V} (hx : x ∈ P.side i) :
    G.degree x = (P.S.card - 1) + P.D₁.card + (d3Type G P x).card := by
  rw [← setDegree_univ, ← P.S_union_Y, setDegree_union_of_disjoint P.disj_S_Y, WQHPartition.Y_def,
    setDegree_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨P.disj_D₁_D₃, P.disj_D₂_D₃⟩)]
  have hD₁₂ : setDegree G (P.D₁ ∪ P.D₂) x = P.D₁.card := by
    have heq : G.neighborFinset x ∩ (P.D₁ ∪ P.D₂) = P.extPart i := by
      rcases fin2_cases i with rfl | rfl
      · simpa using hG.neighborFinset_inter_of_mem_C₁ (by simpa using hx)
      · simpa using hG.neighborFinset_inter_of_mem_C₂ (by simpa using hx)
    rw [setDegree_def, heq, card_extPart_eq_D₁ hD_eq i]
  rw [setDegree_S_clique_eq hClique (mem_S_of_mem_side hx), hD₁₂, card_d3Type_eq_setDegree]; omega
private lemma cnIn_comm {V' : Type*} (X : SimpleGraph V') [DecidableRel X.Adj]
    (U : Finset V') (u v : V') : cnIn X U u v = cnIn X U v u := by
  rw [cnIn, cnIn]; congr 1; ext w; simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ and_comm
private lemma cnIn_wqhSwitch_D₁₂_first_other {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (t : ℕ) (hD_eq : P.D₁.card = P.D₂.card)
    {k : Fin 2} {u v : V} (hu : u ∈ P.side k) (hv : v ∈ P.side (1 - k))
    {c d : Fin t} (hc : c.val = 0) (hd : d.val ≠ 0) :
    cnIn (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t))
      ((P.D₁ ∪ P.D₂) ×ˢ Finset.univ) (u, c) (v, d) = t * P.D₁.card := by
  let H := cliqueExt G t; let PH := cliqueExtWQHPartition P t; let H' := wqhSwitch H PH
  have hvD₃ : (v, d) ∈ PH.D₃ := Finset.mem_union_left _
    (Finset.mem_product.mpr ⟨mem_S_of_mem_side hv, mem_otherLayers.mpr hd⟩)
  rw [cnIn, show ((P.D₁ ∪ P.D₂) ×ˢ (Finset.univ : Finset (Fin t))).filter
      (fun p ↦ H'.Adj (u, c) p ∧ H'.Adj (v, d) p) = P.extPart (1 - k) ×ˢ Finset.univ by
    ext ⟨z, e⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    rw [wqhSwitch_adj_of_mem_D₃_left (G := H) (P := PH) hvD₃, cliqueExt_adj]
    exact ⟨fun ⟨hzD, hax, _⟩ ↦ (mem_extPart_or_other hzD k).elim
        (fun hzk ↦ (not_wqhSwitch_cliqueExt_adj_of_mem_side_extPart t hu hc hzk e hax).elim) id,
      fun hzo ↦ ⟨extPart_subset_D₁_union_D₂ (1 - k) hzo,
        wqhSwitch_cliqueExt_adj_of_mem_side_extPart t hu hc hzo e,
        Or.inr (adj_of_mem_side_mem_extPart hG hv hzo)⟩⟩,
    Finset.card_product, Finset.card_univ, Fintype.card_fin, card_extPart_eq_D₁ hD_eq (1 - k),
    mul_comm]
private lemma commonNeighborsCount_cliqueExt_wqhSwitch_otherSide {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : WQHPartition V} (hG : IsWQHType G P) (t : ℕ)
    (hD_eq : P.D₁.card = P.D₂.card) (hClique : G.IsClique (P.S : Set V))
    {i : Fin 2} {x y : V} (hx : x ∈ P.side i) (hy : y ∈ P.side (1 - i))
    {a b : Fin t} (hab : a.val = 0 ↔ b.val ≠ 0) :
    commonNeighborsCount (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t)) (x, a) (y, b) =
      (t * P.S.card - 2) + t * P.D₁.card + t * (d3Type G P x ∩ d3Type G P y).card := by
  let H := cliqueExt G t; let PH := cliqueExtWQHPartition P t; let H' := wqhSwitch H PH
  have hxS : x ∈ P.S := mem_S_of_mem_side hx; have hyS : y ∈ P.S := mem_S_of_mem_side hy
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp (disj_side i) hx (h ▸ hy)
  have hS_part : cnIn H' (P.S ×ˢ Finset.univ) (x, a) (y, b) = t * P.S.card - 2 := by
    rw [cnIn, show (P.S ×ˢ (Finset.univ : Finset (Fin t))).filter
        (fun p ↦ H'.Adj (x, a) p ∧ H'.Adj (y, b) p) =
        ((P.S ×ˢ Finset.univ).erase (x, a)).erase (y, b) by
      ext ⟨z, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_erase]
      refine ⟨fun ⟨hzS, hax, hay⟩ ↦ ⟨fun h ↦ H'.loopless.irrefl (y, b) (h ▸ hay),
            fun h ↦ H'.loopless.irrefl (x, a) (h ▸ hax), hzS⟩,
          fun ⟨hny, hnx, hzS⟩ ↦ ⟨hzS, ?_, ?_⟩⟩ <;>
        · rw [wqhSwitch_cliqueExt_adj_of_mem_S_D₃ P t (Finset.mem_union_left _ (by assumption))
            (Finset.mem_union_left _ hzS) _ c, cliqueExt_adj]
          first
          | exact if hxz : x = z then Or.inl ⟨hxz, fun h ↦ hnx (Prod.ext hxz.symm h.symm)⟩
            else Or.inr (hClique hxS hzS hxz)
          | exact if hyz : y = z then Or.inl ⟨hyz, fun h ↦ hny (Prod.ext hyz.symm h.symm)⟩
            else Or.inr (hClique hyS hzS hyz),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨fun h ↦ hxy (congrArg Prod.fst h).symm, Finset.mem_product.mpr ⟨hyS, Finset.mem_univ b⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_product.mpr ⟨hxS, Finset.mem_univ a⟩),
      Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]; omega
  have hD_part : cnIn H' ((P.D₁ ∪ P.D₂) ×ˢ Finset.univ) (x, a) (y, b) = t * P.D₁.card := by
    by_cases ha0 : a.val = 0
    · exact cnIn_wqhSwitch_D₁₂_first_other hG t hD_eq hx hy ha0 (hab.mp ha0)
    · rw [cnIn_comm]; exact cnIn_wqhSwitch_D₁₂_first_other hG t hD_eq hy
        (by simpa [fin2_one_sub_one_sub] using hx) (not_not.mp fun h ↦ ha0 (hab.mpr h)) ha0
  have hD₃_part : cnIn H' (P.D₃ ×ˢ Finset.univ) (x, a) (y, b) =
      t * (d3Type G P x ∩ d3Type G P y).card := by
    rw [cnIn, show (P.D₃ ×ˢ (Finset.univ : Finset (Fin t))).filter
        (fun p ↦ H'.Adj (x, a) p ∧ H'.Adj (y, b) p) =
        (d3Type G P x ∩ d3Type G P y) ×ˢ Finset.univ by
      ext ⟨z, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_inter, mem_d3Type]
      refine ⟨fun ⟨hz₃, hax, hay⟩ ↦ ?_, fun ⟨⟨hxG, hz₃⟩, hyG, _⟩ ↦ ⟨hz₃, ?_⟩⟩
      · rw [wqhSwitch_cliqueExt_adj_of_mem_S_D₃ P t (Finset.mem_union_left _ hxS)
          (Finset.mem_union_right _ hz₃) a c, cliqueExt_adj] at hax
        rw [wqhSwitch_cliqueExt_adj_of_mem_S_D₃ P t (Finset.mem_union_left _ hyS)
          (Finset.mem_union_right _ hz₃) b c, cliqueExt_adj] at hay
        exact ⟨⟨hax.elim (fun ⟨(h1 : x = z), _⟩ ↦ (Finset.disjoint_left.mp P.disj_S_Y hxS
          (h1 ▸ P.mem_Y.mpr (Or.inr (Or.inr hz₃)))).elim) id, hz₃⟩, hay.elim
          (fun ⟨(h2 : y = z), _⟩ ↦ (Finset.disjoint_left.mp P.disj_S_Y hyS
            (h2 ▸ P.mem_Y.mpr (Or.inr (Or.inr hz₃)))).elim) id, hz₃⟩
      · rw [wqhSwitch_cliqueExt_adj_of_mem_S_D₃ P t (Finset.mem_union_left _ hxS)
          (Finset.mem_union_right _ hz₃) a c, wqhSwitch_cliqueExt_adj_of_mem_S_D₃ P t
          (Finset.mem_union_left _ hyS) (Finset.mem_union_right _ hz₃) b c, cliqueExt_adj,
          cliqueExt_adj]; exact ⟨Or.inr hxG, Or.inr hyG⟩,
      Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [commonNeighborsCount_eq_cnIn_parts H' P, hS_part, hD_part, hD₃_part]

/-- Exact characterization of common-neighbour counts equal to $M = t\ell + t - 2$ between
`(x, a)` and `(y, b)` in `S` across distinct first/other layer parity in `wqhSwitch`. -/
theorem commonNeighborsCount_cliqueExt_wqhSwitch_eq_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hD_pos : 0 < P.D₁.card) (hD_eq : P.D₁.card = P.D₂.card)
    (hClique : G.IsClique (P.S : Set V))
    {i : Fin 2} {x y : V} (hx : x ∈ P.side i) (hy : y ∈ P.S)
    {ℓ : ℤ} (hdeg : (G.degree x : ℤ) = ℓ)
    {a b : Fin t} (hab : a.val = 0 ↔ b.val ≠ 0) :
    (commonNeighborsCount (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t))
      (x, a) (y, b) : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 2 ↔
      y ∈ P.side (1 - i) ∧ d3Type G P x ⊆ d3Type G P y := by
  let H := cliqueExt G t; let PH := cliqueExtWQHPartition P t; let H' := wqhSwitch H PH
  have hdegH' : (H'.degree (x, a) : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 1 :=
    deg_wqhSwitch_cliqueExt_int hG hClique hD_eq (by omega : 1 ≤ t) hdeg a
  rcases mem_side_or_other hy i with hyi | hyo
  · have hlt : (commonNeighborsCount H' (x, a) (y, b) : ℤ) < (t : ℤ) * ℓ + (t : ℤ) - 2 := by
      by_cases ha0 : a.val = 0
      · exact lt_of_extPart_witness ht hD_pos hD_eq (x, a) (y, b) hdegH' (1 - i)
          (fun z hz c ↦ wqhSwitch_cliqueExt_adj_of_mem_side_extPart t hx ha0 hz c)
          (fun z hz c hadj ↦ by
            have hyD₃ : (y, b) ∈ PH.D₃ := Finset.mem_union_left _
              (Finset.mem_product.mpr ⟨hy, mem_otherLayers.mpr (hab.mp ha0)⟩)
            rw [wqhSwitch_adj_of_mem_D₃_left (G := H) (P := PH) hyD₃, cliqueExt_adj] at hadj
            exact hadj.elim (fun ⟨h1, _⟩ ↦ by
                have hyz : y = z := h1; exact Finset.disjoint_left.mp P.disj_S_D₁_union_D₂ hy
                  (hyz ▸ extPart_subset_D₁_union_D₂ (1 - i) hz))
              (not_adj_of_mem_side_mem_extPart_other hG hyi hz))
      · have hb0 : b.val = 0 := not_not.mp fun h ↦ ha0 (hab.mpr h)
        exact lt_of_extPart_witness ht hD_pos hD_eq (x, a) (y, b) hdegH' i
          (fun z hz c ↦ by
            have hxD₃ : (x, a) ∈ PH.D₃ := Finset.mem_union_left _
              (Finset.mem_product.mpr ⟨mem_S_of_mem_side hx, mem_otherLayers.mpr ha0⟩)
            rw [wqhSwitch_adj_of_mem_D₃_left (G := H) (P := PH) hxD₃, cliqueExt_adj]
            exact Or.inr (adj_of_mem_side_mem_extPart hG hx hz))
          (fun z hz c hadj ↦ not_wqhSwitch_cliqueExt_adj_of_mem_side_extPart t hyi hb0 hz c hadj)
    change (commonNeighborsCount H' (x, a) (y, b) : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 2 ↔ _
    exact ⟨fun _ ↦ by omega, fun ⟨hyo, _⟩ ↦ (Finset.disjoint_left.mp (disj_side i) hyi hyo).elim⟩
  · rw [commonNeighborsCount_cliqueExt_wqhSwitch_otherSide hG t hD_eq hClique hx hyo hab]
    have hdegx := degree_of_mem_side_clique hG hD_eq hClique hx
    have h2S : 2 ≤ P.S.card := Finset.one_lt_card.mpr ⟨x, mem_S_of_mem_side hx, y, hy,
      fun h ↦ Finset.disjoint_left.mp (disj_side i) hx (h ▸ hyo)⟩
    have h2tS : 2 ≤ t * P.S.card := by nlinarith
    have h1S : 1 ≤ P.S.card := by omega
    rw [show (((t * P.S.card - 2) + t * P.D₁.card +
        t * (d3Type G P x ∩ d3Type G P y).card : ℕ) : ℤ) = (t : ℤ) * (P.S.card : ℤ) - 2 +
        (t : ℤ) * (P.D₁.card : ℤ) + (t : ℤ) * ((d3Type G P x ∩ d3Type G P y).card : ℤ) by
          zify [h2tS],
      show (t : ℤ) * ℓ + (t : ℤ) - 2 = (t : ℤ) * (P.S.card : ℤ) - 2 + (t : ℤ) * (P.D₁.card : ℤ) +
        (t : ℤ) * ((d3Type G P x).card : ℤ) by rw [← hdeg, hdegx]; zify [h1S]; ring]
    have hsub_iff : (d3Type G P x ∩ d3Type G P y).card = (d3Type G P x).card ↔
        d3Type G P x ⊆ d3Type G P y := ⟨fun hcard ↦ (Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_left : d3Type G P x ∩ d3Type G P y ⊆ d3Type G P x) (by omega)) ▸
      Finset.inter_subset_right, fun hsub ↦ by rw [Finset.inter_eq_left.mpr hsub]⟩
    exact ⟨fun heq ↦ ⟨hyo, hsub_iff.mp (by
        have := mul_left_cancel₀ (by omega : (t : ℤ) ≠ 0) (by linarith :
          (t : ℤ) * ((d3Type G P x ∩ d3Type G P y).card : ℤ) =
            (t : ℤ) * ((d3Type G P x).card : ℤ)); omega)⟩,
      fun ⟨_, hsub⟩ ↦ by rw [hsub_iff.mpr hsub]⟩

end CommonNeighborCharacterizations

/-! ### 5. External-Pair Template Identities -/

section TemplateIdentities
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed-form common-neighbour count $\alpha_i(B)$ between an external vertex `(z, b)` with
`z ∈ P.Y` and any first-layer vertex `(y, a₀)` with `y ∈ P.side i` and `d3Type G P y = B`. -/
def cliqueTemplateVal (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V)
    (t : ℕ) (z : V) (i : Fin 2) (B : Finset V) : ℕ :=
  (t * setDegree G P.S z - if (i = 0 ∧ z ∈ P.D₁) ∨ (i = 1 ∧ z ∈ P.D₂) ∨ z ∈ B then 1 else 0) +
  (t * setDegree G (P.extPart i) z + if z ∈ P.extPart i then t - 1 else 0) +
  (t * setDegree G B z + if z ∈ B then t - 1 else 0)
lemma cliqueTemplateVal_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V)
    (t : ℕ) (z : V) (i : Fin 2) (B : Finset V) : cliqueTemplateVal G P t z i B =
  (t * setDegree G P.S z - if (i = 0 ∧ z ∈ P.D₁) ∨ (i = 1 ∧ z ∈ P.D₂) ∨ z ∈ B then 1 else 0) +
  (t * setDegree G (P.extPart i) z + if z ∈ P.extPart i then t - 1 else 0) +
  (t * setDegree G B z + if z ∈ B then t - 1 else 0) := by rfl
private lemma card_filter_cliqueExt_adj_prod_univ {G : SimpleGraph V} [DecidableRel G.Adj]
    (t : ℕ) (z : V) (b : Fin t) (U : Finset V) :
    ((U ×ˢ Finset.univ).filter ((cliqueExt G t).Adj (z, b))).card =
      t * setDegree G U z + if z ∈ U then t - 1 else 0 := by
  by_cases hzU : z ∈ U
  · rw [show (U ×ˢ (Finset.univ : Finset (Fin t))).filter ((cliqueExt G t).Adj (z, b)) =
        ({z} ×ˢ Finset.univ.erase b) ∪ ((U.erase z).filter (G.Adj z) ×ˢ Finset.univ) by
      ext ⟨w, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, cliqueExt_adj]
      exact ⟨fun ⟨hwU, h⟩ ↦ h.elim (fun ⟨rfl, hbc⟩ ↦ Or.inl ⟨rfl, hbc.symm⟩) (fun hG ↦
          Or.inr ⟨⟨fun h ↦ G.loopless.irrefl z (h ▸ hG), hwU⟩, hG⟩), fun h ↦ h.elim
          (fun ⟨rfl, hcb⟩ ↦ ⟨hzU, Or.inl ⟨rfl, hcb.symm⟩⟩) (fun ⟨⟨_, hwU⟩, hG⟩ ↦ ⟨hwU, Or.inr hG⟩)⟩,
      Finset.card_union_of_disjoint
        (disj_prod_fst (Finset.disjoint_singleton_left.mpr (by simp [Finset.mem_filter]))),
      Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
      show (U.erase z).filter (G.Adj z) = U.filter (G.Adj z) by
        ext w; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hw⟩, h⟩ ↦ ⟨hw, h⟩, fun ⟨hw, h⟩ ↦ ⟨⟨fun h' ↦ G.loopless.irrefl z (h' ▸ h),
          hw⟩, h⟩⟩, ← setDegree_eq_card_filter, mul_comm]; simp [hzU, add_comm]
  · rw [show (U ×ˢ (Finset.univ : Finset (Fin t))).filter ((cliqueExt G t).Adj (z, b)) =
        (U.filter (G.Adj z)) ×ˢ Finset.univ by
      ext ⟨w, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        cliqueExt_adj]
      exact ⟨fun ⟨hwU, h⟩ ↦ ⟨hwU, h.elim (fun ⟨rfl, _⟩ ↦ (hzU hwU).elim) id⟩,
        fun ⟨hwU, h⟩ ↦ ⟨hwU, Or.inr h⟩⟩, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      ← setDegree_eq_card_filter, mul_comm]; simp [hzU]
private lemma adj_of_mem_Y_mem_side_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {z : V} (hz : z ∈ P.Y) {i : Fin 2}
    {y : V} (hy : y ∈ P.side i) {B : Finset V} (hyB : d3Type G P y = B) :
    G.Adj z y ↔ (i = 0 ∧ z ∈ P.D₁) ∨ (i = 1 ∧ z ∈ P.D₂) ∨ z ∈ B := by
  rcases P.mem_Y.mp hz with hz₁ | hz₂ | hz₃
  · have hznotB : z ∉ B := fun h ↦ Finset.disjoint_left.mp P.disj_D₁_D₃ hz₁
      (d3Type_subset_D₃ G P y (hyB.symm ▸ h))
    rcases fin2_cases i with rfl | rfl
    · simp [(hG.adj_of_mem_C₁_mem_D₁ (by simpa using hy) hz₁).symm, hz₁]
    · simp [show ¬ G.Adj z y from fun ha ↦ hG.not_adj_of_mem_C₂_mem_D₁
        (by simpa using hy) hz₁ ha.symm, hz₁, Finset.disjoint_left.mp P.disj_D₁_D₂ hz₁, hznotB]
  · have hznotB : z ∉ B := fun h ↦ Finset.disjoint_left.mp P.disj_D₂_D₃ hz₂
      (d3Type_subset_D₃ G P y (hyB.symm ▸ h))
    rcases fin2_cases i with rfl | rfl
    · simp [show ¬ G.Adj z y from fun ha ↦ hG.not_adj_of_mem_C₁_mem_D₂
        (by simpa using hy) hz₂ ha.symm, Finset.disjoint_right.mp P.disj_D₁_D₂ hz₂, hz₂, hznotB]
    · simp [(hG.adj_of_mem_C₂_mem_D₂ (by simpa using hy) hz₂).symm, hz₂]
  · rw [← hyB, mem_d3Type, G.adj_comm]; simp [hz₃, Finset.disjoint_right.mp P.disj_D₁_D₃ hz₃,
      Finset.disjoint_right.mp P.disj_D₂_D₃ hz₃]
private lemma setDegree_S_of_mem_extPart {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {j : Fin 2} {z : V} (hz : z ∈ P.extPart j) :
    setDegree G P.S z = P.C₁.card := by
  rw [WQHPartition.S_def, setDegree_union_of_disjoint P.disj_C₁_C₂]
  rcases fin2_cases j with rfl | rfl
  · simp only [WQHPartition.extPart_zero] at hz
    rw [(setDegree_eq_card_iff G P.C₁ z).mpr (fun _ hx ↦ (hG.adj_of_mem_C₁_mem_D₁ hx hz).symm),
      (setDegree_eq_zero_iff G P.C₂ z).mpr (fun _ hy h ↦
        hG.not_adj_of_mem_C₂_mem_D₁ hy hz h.symm)]; omega
  · simp only [WQHPartition.extPart_one] at hz
    rw [(setDegree_eq_zero_iff G P.C₁ z).mpr (fun _ hx h ↦
        hG.not_adj_of_mem_C₁_mem_D₂ hx hz h.symm),
      (setDegree_eq_card_iff G P.C₂ z).mpr (fun _ hy ↦
        (hG.adj_of_mem_C₂_mem_D₂ hy hz).symm), hG.card_C₁_eq_card_C₂]; omega
private lemma cnIn_S_of_adj_eq {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hClique : G.IsClique (P.S : Set V)) {t : ℕ}
    {X : SimpleGraph (V × Fin t)} [DecidableRel X.Adj] {z : V} (hz : z ∈ P.Y) (b a₀ : Fin t)
    {B : Finset V} {i : Fin 2} {y : V} (hy : y ∈ P.side i) (hyB : d3Type G P y = B)
    (hAdj : ∀ w ∈ P.S, ∀ c : Fin t, (X.Adj (z, b) (w, c) ↔ (cliqueExt G t).Adj (z, b) (w, c)) ∧
      (X.Adj (y, a₀) (w, c) ↔ (cliqueExt G t).Adj (y, a₀) (w, c))) :
    cnIn X (P.S ×ˢ Finset.univ) (z, b) (y, a₀) = t * setDegree G P.S z -
      if (i = 0 ∧ z ∈ P.D₁) ∨ (i = 1 ∧ z ∈ P.D₂) ∨ z ∈ B then 1 else 0 := by
  have hyS : y ∈ P.S := mem_S_of_mem_side hy
  rw [cnIn, show (P.S ×ˢ (Finset.univ : Finset (Fin t))).filter
      (fun p ↦ X.Adj (z, b) p ∧ X.Adj (y, a₀) p) =
      ((P.S.filter (G.Adj z)) ×ˢ Finset.univ).erase (y, a₀) by
    ext ⟨w, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_erase]
    refine ⟨fun ⟨hwS, hzp, hyp⟩ ↦ ?_, fun ⟨hne, hwS, hG⟩ ↦ ⟨hwS,
      (hAdj w hwS c).1.mpr (cliqueExt_adj.mpr (Or.inr hG)),
      (hAdj w hwS c).2.mpr (cliqueExt_adj.mpr (if hyw : y = w then
        Or.inl ⟨hyw, fun hac ↦ hne (Prod.ext hyw.symm hac.symm)⟩
        else Or.inr (hClique hyS hwS hyw)))⟩⟩
    have hzw : z ≠ w := fun h ↦ Finset.disjoint_left.mp P.disj_S_Y (h ▸ hwS) hz
    rw [(hAdj w hwS c).1, cliqueExt_adj] at hzp
    exact ⟨fun h ↦ X.loopless.irrefl (y, a₀) (h ▸ hyp), hwS,
      hzp.elim (fun ⟨h1, _⟩ ↦ (hzw h1).elim) id⟩]
  have hcard : ((P.S.filter (G.Adj z)) ×ˢ (Finset.univ : Finset (Fin t))).card =
      t * setDegree G P.S z := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ← setDegree_eq_card_filter,
      mul_comm]
  have hadj_iff := adj_of_mem_Y_mem_side_iff hG hz hy hyB
  by_cases hadj : G.Adj z y
  · rw [Finset.card_erase_of_mem (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hyS, hadj⟩, Finset.mem_univ a₀⟩), hcard]; simp [hadj_iff.mp hadj]
  · rw [Finset.erase_eq_of_notMem fun h ↦ hadj (Finset.mem_filter.mp
      (Finset.mem_product.mp h).1).2, hcard]; simp [mt hadj_iff.mpr hadj]
private lemma cnIn_D₃_of_adj_eq {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    {t : ℕ} {X : SimpleGraph (V × Fin t)} [DecidableRel X.Adj] (z : V) (b a₀ : Fin t)
    {B : Finset V} (hB : B ⊆ P.D₃) {y : V} (hyS : y ∈ P.S) (hyB : d3Type G P y = B)
    (hAdj : ∀ w ∈ P.D₃, ∀ c : Fin t, (X.Adj (z, b) (w, c) ↔ (cliqueExt G t).Adj (z, b) (w, c)) ∧
      (X.Adj (y, a₀) (w, c) ↔ (cliqueExt G t).Adj (y, a₀) (w, c))) :
    cnIn X (P.D₃ ×ˢ Finset.univ) (z, b) (y, a₀) =
      t * setDegree G B z + if z ∈ B then t - 1 else 0 := by
  rw [cnIn, show (P.D₃ ×ˢ (Finset.univ : Finset (Fin t))).filter
      (fun p ↦ X.Adj (z, b) p ∧ X.Adj (y, a₀) p) =
      (B ×ˢ Finset.univ).filter ((cliqueExt G t).Adj (z, b)) by
    ext ⟨w, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    refine ⟨fun ⟨hw₃, hzp, hyp⟩ ↦ ?_, fun ⟨hwB, hzp⟩ ↦ ⟨hB hwB, (hAdj w (hB hwB) c).1.mpr hzp,
      (hAdj w (hB hwB) c).2.mpr (cliqueExt_adj.mpr (Or.inr (mem_d3Type.mp (hyB.symm ▸ hwB)).1))⟩⟩
    have hyw : y ≠ w := fun h ↦
      Finset.disjoint_left.mp P.disj_S_Y (h ▸ hyS) (P.mem_Y.mpr (Or.inr (Or.inr hw₃)))
    rw [(hAdj w hw₃ c).2, cliqueExt_adj] at hyp
    exact ⟨hyB ▸ mem_d3Type.mpr ⟨hyp.elim (fun ⟨h1, _⟩ ↦ (hyw h1).elim) id, hw₃⟩,
      (hAdj w hw₃ c).1.mp hzp⟩, card_filter_cliqueExt_adj_prod_univ]
private lemma cnIn_wqhSwitch_S_of_mem_extPart {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (hClique : G.IsClique (P.S : Set V)) (t : ℕ)
    {j i : Fin 2} {z : V} (hz : z ∈ P.extPart j) (b : Fin t) {a₀ : Fin t} (ha₀ : a₀.val = 0)
    {y : V} (hy : y ∈ P.side i) :
    cnIn (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t))
      (P.S ×ˢ Finset.univ) (z, b) (y, a₀) = t * setDegree G P.S z - if 1 - i = j then 1 else 0 := by
  let H := cliqueExt G t; let PH := cliqueExtWQHPartition P t; let H' := wqhSwitch H PH
  have hyS : y ∈ P.S := mem_S_of_mem_side hy
  have hz' : z ∈ P.extPart (1 - (1 - j)) := by simpa [fin2_one_sub_one_sub] using hz
  rw [cnIn, show (P.S ×ˢ (Finset.univ : Finset (Fin t))).filter
      (fun p ↦ H'.Adj (z, b) p ∧ H'.Adj (y, a₀) p) =
      (((P.side j ×ˢ otherLayers t) ∪ (P.side (1 - j) ×ˢ firstLayer t)).erase (y, a₀)) by
    ext ⟨w, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_erase, Finset.mem_union, mem_otherLayers, mem_firstLayer]
    refine ⟨fun ⟨hwS, hzp, hyp⟩ ↦ ⟨fun h ↦ H'.loopless.irrefl (y, a₀) (h ▸ hyp), ?_⟩,
      fun ⟨hne, hpair⟩ ↦ ?_⟩
    · by_cases hc0 : c.val = 0
      · exact Or.inr ((mem_side_or_other hwS j).elim (fun hwj ↦
          (not_wqhSwitch_cliqueExt_adj_of_mem_side_extPart t hwj hc0 hz b hzp.symm).elim)
          fun hwo ↦ ⟨hwo, hc0⟩)
      · have hwD₃ : (w, c) ∈ PH.D₃ :=
          Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hwS, mem_otherLayers.mpr hc0⟩)
        rw [wqhSwitch_adj_of_mem_D₃_right (G := H) (P := PH) hwD₃, cliqueExt_adj] at hzp
        have hzw : z ≠ w := fun h ↦ Finset.disjoint_left.mp P.disj_S_D₁_union_D₂ hwS
          (h ▸ extPart_subset_D₁_union_D₂ j hz)
        exact Or.inl ((mem_side_or_other hwS j).elim (fun hwj ↦ ⟨hwj, hc0⟩) fun hwo ↦
          (not_adj_of_mem_side_mem_extPart_other hG hwo hz'
            (hzp.elim (fun ⟨h1, _⟩ ↦ (hzw h1).elim) id).symm).elim)
    · have h_yadj : ∀ hwS : w ∈ P.S, H'.Adj (y, a₀) (w, c) := fun hwS ↦ by
        rw [wqhSwitch_cliqueExt_adj_of_mem_S_D₃ P t (Finset.mem_union_left _ hyS)
          (Finset.mem_union_left _ hwS) a₀ c, cliqueExt_adj]
        exact if hyw : y = w then Or.inl ⟨hyw, fun hac ↦ hne (Prod.ext hyw.symm hac.symm)⟩
          else Or.inr (hClique hyS hwS hyw)
      rcases hpair with ⟨hwj, hc0⟩ | ⟨hwo, hc0⟩
      · have hwS := mem_S_of_mem_side hwj
        exact ⟨hwS, (wqhSwitch_adj_of_mem_D₃_right (G := H) (P := PH)
          (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hwS, mem_otherLayers.mpr hc0⟩))).mpr
          (cliqueExt_adj.mpr (Or.inr (adj_of_mem_side_mem_extPart hG hwj hz).symm)), h_yadj hwS⟩
      · exact ⟨mem_S_of_mem_side hwo, (wqhSwitch_cliqueExt_adj_of_mem_side_extPart t hwo hc0 hz'
          b).symm, h_yadj (mem_S_of_mem_side hwo)⟩]
  have hcard : ((P.side j ×ˢ otherLayers t) ∪ (P.side (1 - j) ×ˢ firstLayer t)).card =
      t * setDegree G P.S z := by
    rw [Finset.card_union_of_disjoint (disj_prod_fst (disj_side j)), Finset.card_product,
      Finset.card_product, card_otherLayers, card_firstLayer_of_pos (Fin.pos a₀),
      card_side_eq_C₁ hG, card_side_eq_C₁ hG, setDegree_S_of_mem_extPart hG hz, ← Nat.mul_add,
      mul_comm]; congr 1; omega
  have hmem_iff : (y, a₀) ∈ (P.side j ×ˢ otherLayers t) ∪ (P.side (1 - j) ×ˢ firstLayer t) ↔
      1 - i = j := by
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, mem_otherLayers, mem_firstLayer]
    dsimp only; refine ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ (h ha₀).elim) fun ⟨hyo, _⟩ ↦ ?_,
      fun h1i ↦ Or.inr ⟨by rw [← h1i, fin2_one_sub_one_sub]; exact hy, ha₀⟩⟩
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      first | exact (Finset.disjoint_left.mp (disj_side _) hy hyo).elim | decide
  by_cases h1i : 1 - i = j
  · rw [Finset.card_erase_of_mem (hmem_iff.mpr h1i), hcard]; simp [h1i]
  · rw [Finset.erase_eq_of_notMem (fun h ↦ h1i (hmem_iff.mp h)), hcard]; simp [h1i]

/-- Closed-form value of `commonNeighborsCount (cliqueExt G t) (z, b) (y, a₀)` for `z ∈ P.Y`
and `y ∈ P.side i` with `d3Type G P y = B`. -/
theorem commonNeighborsCount_cliqueExt_eq_cliqueTemplateVal {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : WQHPartition V} (hG : IsWQHType G P)
    (hClique : G.IsClique (P.S : Set V)) (t : ℕ) {z : V} (hz : z ∈ P.Y) (b a₀ : Fin t)
    {B : Finset V} (hB : B ⊆ P.D₃) {i : Fin 2} {y : V} (hy : y ∈ P.side i)
    (hyB : d3Type G P y = B) :
    commonNeighborsCount (cliqueExt G t) (z, b) (y, a₀) = cliqueTemplateVal G P t z i B := by
  have hyS : y ∈ P.S := mem_S_of_mem_side hy
  rw [commonNeighborsCount_eq_cnIn_parts (cliqueExt G t) P,
    cnIn_S_of_adj_eq hG hClique hz b a₀ hy hyB (fun _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩),
    show cnIn (cliqueExt G t) ((P.D₁ ∪ P.D₂) ×ˢ Finset.univ) (z, b) (y, a₀) =
      t * setDegree G (P.extPart i) z + if z ∈ P.extPart i then t - 1 else 0 by
      rw [cnIn, show ((P.D₁ ∪ P.D₂) ×ˢ (Finset.univ : Finset (Fin t))).filter
          (fun p ↦ (cliqueExt G t).Adj (z, b) p ∧ (cliqueExt G t).Adj (y, a₀) p) =
          (P.extPart i ×ˢ Finset.univ).filter ((cliqueExt G t).Adj (z, b)) by
        ext ⟨w, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨fun ⟨hwD, hzp, hyp⟩ ↦ (mem_extPart_or_other hwD i).elim (fun hwi ↦ ⟨hwi, hzp⟩)
          (fun hwo ↦ (not_adj_of_mem_side_mem_extPart_other hG hy hwo ((cliqueExt_adj.mp hyp).elim
            (fun ⟨h1, _⟩ ↦ by
              have hyw : y = w := h1
              exact (Finset.disjoint_left.mp P.disj_S_D₁_union_D₂ (hyw ▸ hyS) hwD).elim)
            id)).elim), fun ⟨hwi, hzp⟩ ↦ ⟨extPart_subset_D₁_union_D₂ i hwi, hzp,
            cliqueExt_adj.mpr (Or.inr (adj_of_mem_side_mem_extPart hG hy hwi))⟩⟩,
        card_filter_cliqueExt_adj_prod_univ],
    cnIn_D₃_of_adj_eq z b a₀ hB hyS hyB (fun _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩), cliqueTemplateVal_def]

/-- Independence of `commonNeighborsCount (cliqueExt G t) (z, b) (y, a₀)` from the choice of
representative `y ∈ P.side i` with given `d3Type G P y`. -/
theorem commonNeighborsCount_cliqueExt_indep_of_d3Type_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : WQHPartition V} (hG : IsWQHType G P)
    (hClique : G.IsClique (P.S : Set V)) (t : ℕ) {z : V} (hz : z ∈ P.Y) (b a₀ : Fin t)
    {i : Fin 2} {y₁ y₂ : V} (hy₁ : y₁ ∈ P.side i) (hy₂ : y₂ ∈ P.side i)
    (heq : d3Type G P y₁ = d3Type G P y₂) :
    commonNeighborsCount (cliqueExt G t) (z, b) (y₁, a₀) =
      commonNeighborsCount (cliqueExt G t) (z, b) (y₂, a₀) := by
  rw [commonNeighborsCount_cliqueExt_eq_cliqueTemplateVal hG hClique t hz b a₀
      (d3Type_subset_D₃ G P y₁) hy₁ rfl,
    commonNeighborsCount_cliqueExt_eq_cliqueTemplateVal hG hClique t hz b a₀
      (d3Type_subset_D₃ G P y₁) hy₂ heq.symm]

/-- Exchange identity for external-to-first-layer pairs under WQH-switching:
$\lambda_{H'}(z^{(b)}, y^{(1)}) = \alpha_{3-i}(B)$. -/
theorem commonNeighborsCount_cliqueExt_wqhSwitch_eq_cliqueTemplateVal {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : WQHPartition V} (hG : IsWQHType G P)
    (hClique : G.IsClique (P.S : Set V)) (t : ℕ) {z : V} (hz : z ∈ P.Y) (b : Fin t)
    {a₀ : Fin t} (ha₀ : a₀.val = 0) {B : Finset V} (hB : B ⊆ P.D₃) {i : Fin 2}
    {y : V} (hy : y ∈ P.side i) (hyB : d3Type G P y = B) :
    commonNeighborsCount (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t))
      (z, b) (y, a₀) = cliqueTemplateVal G P t z (1 - i) B := by
  let H := cliqueExt G t; let PH := cliqueExtWQHPartition P t; let H' := wqhSwitch H PH
  have hyS : y ∈ P.S := mem_S_of_mem_side hy
  have hzPH : (z, b) ∈ PH.Y := by
    rw [cliqueExtWQHPartition_Y]
    exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hz, Finset.mem_univ b⟩)
  change commonNeighborsCount H' (z, b) (y, a₀) = _
  rw [commonNeighborsCount_eq_cnIn_parts H' P,
    show cnIn H' (P.S ×ˢ Finset.univ) (z, b) (y, a₀) = t * setDegree G P.S z -
        if (1 - i = 0 ∧ z ∈ P.D₁) ∨ (1 - i = 1 ∧ z ∈ P.D₂) ∨ z ∈ B then 1 else 0 by
      rcases P.mem_Y.mp hz with hz₁ | hz₂ | hz₃
      · rw [cnIn_wqhSwitch_S_of_mem_extPart hG hClique t (j := 0) (by simpa using hz₁) b ha₀ hy]
        simp [hz₁, Finset.disjoint_left.mp P.disj_D₁_D₂ hz₁,
          show z ∉ B from fun h ↦ Finset.disjoint_left.mp P.disj_D₁_D₃ hz₁ (hB h)]
      · rw [cnIn_wqhSwitch_S_of_mem_extPart hG hClique t (j := 1) (by simpa using hz₂) b ha₀ hy]
        simp [hz₂, Finset.disjoint_right.mp P.disj_D₁_D₂ hz₂,
          show z ∉ B from fun h ↦ Finset.disjoint_left.mp P.disj_D₂_D₃ hz₂ (hB h)]
      · have hzD₃ : (z, b) ∈ PH.D₃ :=
          Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hz₃, Finset.mem_univ b⟩)
        rw [cnIn_S_of_adj_eq hG hClique hz b a₀ hy hyB fun w hwS c ↦
          ⟨wqhSwitch_adj_of_mem_D₃_left (G := H) (P := PH) hzD₃,
           wqhSwitch_cliqueExt_adj_of_mem_S_D₃ P t (Finset.mem_union_left _ hyS)
             (Finset.mem_union_left _ hwS) a₀ c⟩]
        simp [Finset.disjoint_right.mp P.disj_D₁_D₃ hz₃,
          Finset.disjoint_right.mp P.disj_D₂_D₃ hz₃],
    show cnIn H' ((P.D₁ ∪ P.D₂) ×ˢ Finset.univ) (z, b) (y, a₀) =
        t * setDegree G (P.extPart (1 - i)) z + if z ∈ P.extPart (1 - i) then t - 1 else 0 by
      rw [cnIn, show ((P.D₁ ∪ P.D₂) ×ˢ (Finset.univ : Finset (Fin t))).filter
          (fun p ↦ H'.Adj (z, b) p ∧ H'.Adj (y, a₀) p) =
          (P.extPart (1 - i) ×ˢ Finset.univ).filter (H.Adj (z, b)) by
        ext ⟨w, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        have hY_iff : ∀ hw : w ∈ P.D₁ ∪ P.D₂, H'.Adj (z, b) (w, c) ↔ H.Adj (z, b) (w, c) :=
          fun hw ↦ wqhSwitch_adj_of_mem_Y_mem_Y (G := H) (P := PH) hzPH (by
            rw [cliqueExtWQHPartition_Y]; exact Finset.mem_union_right _ (Finset.mem_product.mpr
              ⟨P.mem_Y.mpr ((Finset.mem_union.mp hw).imp id Or.inl), Finset.mem_univ c⟩))
        exact ⟨fun ⟨hwD, hzp, hyp⟩ ↦ (mem_extPart_or_other hwD i).elim
            (fun hwi ↦ (not_wqhSwitch_cliqueExt_adj_of_mem_side_extPart t hy ha₀ hwi c hyp).elim)
            (fun hwo ↦ ⟨hwo, (hY_iff hwD).mp hzp⟩),
          fun ⟨hwo, hzp⟩ ↦ ⟨extPart_subset_D₁_union_D₂ (1 - i) hwo,
            (hY_iff (extPart_subset_D₁_union_D₂ (1 - i) hwo)).mpr hzp,
            wqhSwitch_cliqueExt_adj_of_mem_side_extPart t hy ha₀ hwo c⟩⟩,
        card_filter_cliqueExt_adj_prod_univ],
    cnIn_D₃_of_adj_eq z b a₀ hB hyS hyB (fun w hw c ↦
      have hwD₃ : (w, c) ∈ PH.D₃ :=
        Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hw, Finset.mem_univ c⟩)
      ⟨wqhSwitch_adj_of_mem_D₃_right (G := H) (P := PH) hwD₃,
       wqhSwitch_adj_of_mem_D₃_right (G := H) (P := PH) hwD₃⟩), cliqueTemplateVal_def]

end TemplateIdentities

/-! ### 6. Main Cospectrality and Non-Isomorphism Theorem -/

section MainTheorem
variable {V : Type*} [Fintype V] [DecidableEq V]

private def sideTypeCount (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V)
    (i : Fin 2) (A : Finset V) : ℕ := ((P.side i).filter fun x ↦ d3Type G P x = A).card
private def sideSupersetCount (G : SimpleGraph V) [DecidableRel G.Adj] (P : WQHPartition V)
    (i : Fin 2) (A : Finset V) : ℕ := ((P.side i).filter fun x ↦ A ⊆ d3Type G P x).card
private lemma sideTypeCount_eq_d3TypeCount {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) (hD_eq : P.D₁.card = P.D₂.card)
    (hClique : G.IsClique (P.S : Set V)) (i : Fin 2) (A : Finset V) : sideTypeCount G P i A =
    d3TypeCount G P i (((P.S.card - 1 + P.D₁.card : ℕ) : ℤ) + A.card) A := by
  rw [sideTypeCount, d3TypeCount_def]; congr 1; ext x; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hx, hA⟩ ↦ ⟨hx, by
    have := degree_of_mem_side_clique hG hD_eq hClique hx; rw [hA] at this; omega, hA⟩,
    fun ⟨hx, _, hA⟩ ↦ ⟨hx, hA⟩⟩
private lemma exists_max_deg_diff {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hD_pos : 0 < P.D₁.card) (hD_eq : P.D₁.card = P.D₂.card)
    (hC : 3 ≤ P.C₁.card) (hClique : G.IsClique (P.S : Set V))
    (hC2 : ∃ s : ℤ, (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 0 s A.1) ≠
      (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 1 s A.1)) :
    ∃ ℓ : ℤ, 6 ≤ ℓ ∧ (∃ A ∈ P.D₃.powerset, d3TypeCount G P 0 ℓ A ≠ d3TypeCount G P 1 ℓ A) ∧
      (∀ B ∈ P.D₃.powerset, ℓ < ((P.S.card - 1 + P.D₁.card : ℕ) : ℤ) + B.card →
        sideTypeCount G P 0 B = sideTypeCount G P 1 B) ∧
      (∀ A ∈ P.D₃.powerset, d3TypeCount G P 0 ℓ A ≠ d3TypeCount G P 1 ℓ A →
        (sideSupersetCount G P 0 A : ℤ) - sideSupersetCount G P 1 A =
          (d3TypeCount G P 0 ℓ A : ℤ) - d3TypeCount G P 1 ℓ A) := by
  have hmemS : ∀ {m : ℤ} {A : Finset V}, d3TypeCount G P 0 m A ≠ d3TypeCount G P 1 m A →
      ∃ x ∈ P.S, (G.degree x : ℤ) = m := fun {m A} hne ↦ by
    rcases (by omega : 0 < d3TypeCount G P 0 m A ∨ 0 < d3TypeCount G P 1 m A) with h | h <;>
    · rw [d3TypeCount_def, Finset.card_pos] at h; obtain ⟨x, hx⟩ := h
      rw [Finset.mem_filter] at hx; exact ⟨x, mem_S_of_mem_side hx.1, hx.2.1⟩
  obtain ⟨s, hs⟩ := hC2; obtain ⟨⟨A₀, hA₀⟩, hne₀⟩ := Function.ne_iff.mp hs; dsimp only at hne₀
  obtain ⟨x₀, hx₀, rfl⟩ := hmemS hne₀
  let degSet : Finset ℤ := (P.S.image fun x ↦ (G.degree x : ℤ)).filter
    fun m ↦ ∃ A ∈ P.D₃.powerset, d3TypeCount G P 0 m A ≠ d3TypeCount G P 1 m A
  have hne_deg : degSet.Nonempty := ⟨(G.degree x₀ : ℤ), Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩, A₀, Finset.mem_powerset.mpr hA₀, hne₀⟩⟩
  have hm_eq : ∀ m, degSet.max' hne_deg < m → ∀ C ∈ P.D₃.powerset,
      d3TypeCount G P 0 m C = d3TypeCount G P 1 m C := fun m hm C hC' ↦ by
    by_contra hneC; obtain ⟨y, hyS, hdy⟩ := hmemS hneC
    have := Finset.le_max' degSet m (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨y, hyS, hdy⟩, C, hC', hneC⟩); omega
  refine ⟨degSet.max' hne_deg, ?_, (Finset.mem_filter.mp (Finset.max'_mem degSet hne_deg)).2,
    fun B hB hlt ↦ ?_, fun A _ hne ↦ ?_⟩
  · obtain ⟨x₁, hx₁, _⟩ :=
      Finset.mem_image.mp (Finset.mem_filter.mp (Finset.max'_mem degSet hne_deg)).1
    have hS6 : 6 ≤ P.S.card := by rw [WQHPartition.S_def,
      Finset.card_union_of_disjoint P.disj_C₁_C₂, ← hG.card_C₁_eq_card_C₂]; omega
    rcases mem_side_or_other hx₁ 0 with hx₁' | hx₁' <;>
    · have := degree_of_mem_side_clique hG hD_eq hClique hx₁'; omega
  · rw [sideTypeCount_eq_d3TypeCount hG hD_eq hClique 0 B,
      sideTypeCount_eq_d3TypeCount hG hD_eq hClique 1 B]; exact hm_eq _ hlt B hB
  · have hℓ_eq : degSet.max' hne_deg = ((P.S.card - 1 + P.D₁.card : ℕ) : ℤ) + A.card := by
      rcases (by omega : 0 < d3TypeCount G P 0 (degSet.max' hne_deg) A ∨
          0 < d3TypeCount G P 1 (degSet.max' hne_deg) A) with h | h <;>
      · rw [d3TypeCount_def, Finset.card_pos] at h; obtain ⟨x, hx⟩ := h
        rw [Finset.mem_filter] at hx
        have := degree_of_mem_side_clique hG hD_eq hClique hx.1; rw [hx.2.2] at this; omega
    have hSideEq : ∀ i : Fin 2, sideSupersetCount G P i A = d3TypeCount G P i (degSet.max' hne_deg)
        A + ∑ B ∈ P.D₃.powerset.filter (fun B ↦ A ⊂ B), sideTypeCount G P i B := fun i ↦ by
      rw [sideSupersetCount, show (P.side i).filter (fun x ↦ A ⊆ d3Type G P x) =
          ((P.side i).filter fun x ↦ (G.degree x : ℤ) = degSet.max' hne_deg ∧ d3Type G P x = A) ∪
          ((P.D₃.powerset.filter (fun B ↦ A ⊂ B)).biUnion fun B ↦
            (P.side i).filter fun x ↦ d3Type G P x = B) by
        ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_powerset]
        exact ⟨fun ⟨hx, hsub⟩ ↦ (eq_or_ssubset_of_subset hsub).elim (fun heq ↦ Or.inl ⟨hx, by
            have := degree_of_mem_side_clique hG hD_eq hClique hx; rw [← heq] at this; omega,
            heq.symm⟩) (fun hss ↦ Or.inr ⟨d3Type G P x, ⟨d3Type_subset_D₃ G P x, hss⟩, hx, rfl⟩),
          fun h ↦ h.elim (fun ⟨hx, _, rfl⟩ ↦ ⟨hx, Finset.Subset.rfl⟩)
            (fun ⟨_, ⟨_, hss⟩, hx, rfl⟩ ↦ ⟨hx, hss.subset⟩)⟩,
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rw [Finset.mem_filter] at h₁; rw [Finset.mem_biUnion] at h₂
          obtain ⟨_, hB', hxB⟩ := h₂; rw [Finset.mem_filter] at hB' hxB
          exact hB'.2.ne (hxB.2.symm.trans h₁.2.2).symm),
        Finset.card_biUnion (fun _ _ _ _ hneB ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rw [Finset.mem_filter] at h₁ h₂; exact hneB (h₁.2.symm.trans h₂.2))]; rfl
    have hsum : ∑ B ∈ P.D₃.powerset.filter (fun B ↦ A ⊂ B), sideTypeCount G P 0 B =
        ∑ B ∈ P.D₃.powerset.filter (fun B ↦ A ⊂ B), sideTypeCount G P 1 B :=
      Finset.sum_congr rfl fun B hB ↦ by
        rw [Finset.mem_filter] at hB; have := Finset.card_lt_card hB.2
        rw [sideTypeCount_eq_d3TypeCount hG hD_eq hClique 0 B,
          sideTypeCount_eq_d3TypeCount hG hD_eq hClique 1 B]; exact hm_eq _ (by omega) B hB.1
    rw [hSideEq 0, hSideEq 1, hsum]; omega
private lemma card_pair_filter_eq {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (σ : Fin 2 → Fin 2) (ℓ : ℤ) :
    (((P.S.filter fun x ↦ (G.degree x : ℤ) = ℓ) ×ˢ P.S).filter fun p ↦
        ∃ i : Fin 2, p.1 ∈ P.side i ∧ p.2 ∈ P.side (σ i) ∧ d3Type G P p.1 ⊆ d3Type G P p.2).card =
      ∑ A ∈ P.D₃.powerset, (d3TypeCount G P 0 ℓ A * sideSupersetCount G P (σ 0) A +
        d3TypeCount G P 1 ℓ A * sideSupersetCount G P (σ 1) A) := by
  rw [show ((P.S.filter fun x ↦ (G.degree x : ℤ) = ℓ) ×ˢ P.S).filter (fun p ↦ ∃ i : Fin 2,
          p.1 ∈ P.side i ∧ p.2 ∈ P.side (σ i) ∧ d3Type G P p.1 ⊆ d3Type G P p.2) =
      (Finset.univ : Finset (Fin 2)).biUnion fun i ↦ P.D₃.powerset.biUnion fun A ↦
        ((P.side i).filter fun x ↦ (G.degree x : ℤ) = ℓ ∧ d3Type G P x = A) ×ˢ
          ((P.side (σ i)).filter fun y ↦ A ⊆ d3Type G P y) by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_univ, Finset.mem_powerset, true_and]
      exact ⟨fun ⟨⟨⟨_, hdx⟩, _⟩, i, hxi, hyσ, hsub⟩ ↦ ⟨i, d3Type G P x, d3Type_subset_D₃ G P x,
          ⟨hxi, hdx, rfl⟩, hyσ, hsub⟩, fun ⟨i, _, _, ⟨hxi, hdx, hAx⟩, hyσ, hsub⟩ ↦
          ⟨⟨⟨mem_S_of_mem_side hxi, hdx⟩, mem_S_of_mem_side hyσ⟩, i, hxi, hyσ, hAx ▸ hsub⟩⟩,
    Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ by
      rw [Finset.mem_biUnion] at h₁ h₂; obtain ⟨_, _, h₁'⟩ := h₁; obtain ⟨_, _, h₂'⟩ := h₂
      have hx₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁').1).1
      have hx₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂').1).1
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        first | exact (hij rfl).elim | exact Finset.disjoint_left.mp (disj_side _) hx₁ hx₂)]
  have hdisj_A : ∀ i : Fin 2, (P.D₃.powerset : Set (Finset V)).PairwiseDisjoint fun A ↦
      ((P.side i).filter fun x ↦ (G.degree x : ℤ) = ℓ ∧ d3Type G P x = A) ×ˢ
        ((P.side (σ i)).filter fun y ↦ A ⊆ d3Type G P y) := fun i _ _ _ _ hAB ↦
    Finset.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦
      hAB ((Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2.2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2.2)
  simp_rw [Finset.card_biUnion (hdisj_A _), Finset.card_product, ← d3TypeCount_def]
  rw [Fin.sum_univ_two, Finset.sum_add_distrib]; rfl
private lemma count_deg_S_pieces {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} {t : ℕ} (ht : 2 ≤ t) {X : SimpleGraph (V × Fin t)} [DecidableRel X.Adj]
    {ℓ : ℤ} (hℓ : 6 ≤ ℓ) (σ : Fin 2 → Fin 2)
    (hDeg : ∀ x ∈ P.S, ∀ a : Fin t,
      (X.degree (x, a) : ℤ) = (t : ℤ) * (G.degree x : ℤ) + (t : ℤ) - 1)
    (hLtY : ∀ {i : Fin 2} {x y : V} (a b : Fin t), x ∈ P.side i → y ∈ P.Y →
      (G.degree x : ℤ) = ℓ → (commonNeighborsCount X (x, a) (y, b) : ℤ) < (t : ℤ) * ℓ + (t : ℤ) - 2)
    (hEq : ∀ {i : Fin 2} {x y : V} {a b : Fin t}, x ∈ P.side i → y ∈ P.S →
      (G.degree x : ℤ) = ℓ → (a.val = 0 ↔ b.val ≠ 0) →
      ((commonNeighborsCount X (x, a) (y, b) : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 2 ↔
        y ∈ P.side (σ i) ∧ d3Type G P x ⊆ d3Type G P y)) :
    let r : ℤ := (t : ℤ) * ℓ + (t : ℤ) - 1; let M : ℕ := t * ℓ.toNat + t - 2
    let S_sum := ∑ A ∈ P.D₃.powerset, (d3TypeCount G P 0 ℓ A * sideSupersetCount G P (σ 0) A +
      d3TypeCount G P 1 ℓ A * sideSupersetCount G P (σ 1) A)
    Multiset.count M (degCommonNeighborMultiset X r (cliqueExtWQHPartition P t).S
        (cliqueExtWQHPartition P t).Y) = (t - 1) * S_sum ∧
      Multiset.count M (degCommonNeighborMultiset X r (P.S ×ˢ otherLayers t)
        (cliqueExtWQHPartition P t).S) = (t - 1) * S_sum := by
  intro r M S_sum
  have hM : (M : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 2 := by
    have h2 : 2 ≤ t * ℓ.toNat + t := by nlinarith [show (0 : ℤ) ≤ ℓ by omega]
    dsimp [M]; zify [h2]; rw [Int.toNat_of_nonneg (by omega : 0 ≤ ℓ)]
  let a₀ : Fin t := ⟨0, by omega⟩; have ha₀ : a₀.val = 0 := rfl
  let F := ((P.S.filter fun x ↦ (G.degree x : ℤ) = ℓ) ×ˢ P.S).filter fun p ↦
    ∃ i : Fin 2, p.1 ∈ P.side i ∧ p.2 ∈ P.side (σ i) ∧ d3Type G P p.1 ⊆ d3Type G P p.2
  have hdeg_iff : ∀ x ∈ P.S, ∀ a : Fin t, (X.degree (x, a) : ℤ) = r ↔ (G.degree x : ℤ) = ℓ :=
    fun x hx a ↦ by rw [hDeg x hx a]; dsimp [r]; exact ⟨fun h ↦
      mul_left_cancel₀ (by omega : (t : ℤ) ≠ 0) (by linarith), fun h ↦ by rw [h]⟩
  have haux : ∀ (swap : Bool) (U W : Finset (V × Fin t)),
      (∀ p : V × Fin t, p ∈ U ↔ p.1 ∈ P.S ∧ (if swap then p.2.val ≠ 0 else p.2.val = 0)) →
      (∀ p : V × Fin t, p ∈ W ↔ if swap then (p.1 ∈ P.S ∧ p.2.val = 0)
        else ((p.1 ∈ P.S ∧ p.2.val ≠ 0) ∨ p.1 ∈ P.Y)) →
      Multiset.count M (degCommonNeighborMultiset X r U W) = (t - 1) * S_sum :=
    fun swap U W hU hW ↦ by
    have hbij : (((U.filter fun u ↦ (X.degree u : ℤ) = r) ×ˢ W).filter
        fun p ↦ commonNeighborsCount X p.1 p.2 = M).card = (F ×ˢ otherLayers t).card :=
      Finset.card_bij (fun p _ ↦ ((p.1.1, p.2.1), if swap then p.1.2 else p.2.2))
        (fun ⟨⟨x, a⟩, ⟨y, b⟩⟩ hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, hU, hW] at hp
          rcases hp with ⟨⟨⟨⟨hxS, ha⟩, hdeg⟩, hy⟩, hcn⟩; have hdx := (hdeg_iff x hxS a).mp hdeg
          have hmem : ∀ {i : Fin 2}, x ∈ P.side i → y ∈ P.S → (a.val = 0 ↔ b.val ≠ 0) →
              ∀ c : Fin t, c.val ≠ 0 → ((x, y), c) ∈ F ×ˢ otherLayers t :=
            fun hxi hyS hab c hc ↦ by
              have heq := (hEq (a := a) (b := b) hxi hyS hdx hab).mp (by omega)
              exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hxS, hdx⟩, hyS⟩, _, hxi, heq.1, heq.2⟩,
                mem_otherLayers.mpr hc⟩
          cases swap
          · simp only [Bool.false_eq_true, ite_false] at ha hy
            rcases mem_side_or_other hxS 0 with hxi | hxi <;> rcases hy with ⟨hyS, hb⟩ | hyY
            · exact hmem hxi hyS (by simp [ha, hb]) b hb
            · have := hLtY a b hxi hyY hdx; omega
            · exact hmem hxi hyS (by simp [ha, hb]) b hb
            · have := hLtY a b hxi hyY hdx; omega
          · simp only [ite_true] at ha hy; rcases hy with ⟨hyS, hb⟩
            rcases mem_side_or_other hxS 0 with hxi | hxi <;>
              exact hmem hxi hyS (by simp [ha, hb]) a ha)
        (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ h₁ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h₂ heq ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, hU, hW] at h₁ h₂
          rcases Prod.ext_iff.mp heq with ⟨hxy, hc⟩; rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
          cases swap
          · simp only [Bool.false_eq_true, ite_false] at h₁ h₂ hc
            exact Prod.ext (Prod.ext rfl (Fin.ext (h₁.1.1.1.2.trans h₂.1.1.1.2.symm)))
              (Prod.ext rfl hc)
          · simp only [ite_true] at h₁ h₂ hc
            exact Prod.ext (Prod.ext rfl hc)
              (Prod.ext rfl (Fin.ext (h₁.1.2.2.trans h₂.1.2.2.symm))))
        (fun ⟨⟨x, y⟩, c⟩ hm ↦ by
          simp only [Finset.mem_product, Finset.mem_filter, mem_otherLayers, F] at hm
          rcases hm with ⟨⟨⟨⟨hxS, hdx⟩, hyS⟩, i, hxi, hyσ, hsub⟩, hc⟩; cases swap
          · have := (hEq (a := a₀) (b := c) hxi hyS hdx (by simp [ha₀, hc])).mpr ⟨hyσ, hsub⟩
            exact ⟨((x, a₀), (y, c)), by
              simp only [Finset.mem_filter, Finset.mem_product, hU, hW, Bool.false_eq_true,
                ite_false]
              exact ⟨⟨⟨⟨hxS, ha₀⟩, (hdeg_iff x hxS a₀).mpr hdx⟩, Or.inl ⟨hyS, hc⟩⟩, by omega⟩, rfl⟩
          · have := (hEq (a := c) (b := a₀) hxi hyS hdx (by simp [hc, ha₀])).mpr ⟨hyσ, hsub⟩
            exact ⟨((x, c), (y, a₀)), by
              simp only [Finset.mem_filter, Finset.mem_product, hU, hW, ite_true]
              exact ⟨⟨⟨⟨hxS, hc⟩, (hdeg_iff x hxS c).mpr hdx⟩, hyS, ha₀⟩, by omega⟩, rfl⟩)
    rw [count_degCommonNeighborMultiset, hbij, Finset.card_product, card_pair_filter_eq,
      card_otherLayers, mul_comm]
  exact ⟨haux false _ _ (fun p ↦ by simp [cliqueExtWQHPartition_S, mem_firstLayer])
      (fun p ↦ by simp [cliqueExtWQHPartition_Y, mem_otherLayers]),
    haux true _ _ (fun p ↦ by simp [mem_otherLayers])
      (fun p ↦ by simp [cliqueExtWQHPartition_S, mem_firstLayer])⟩
private lemma card_PH_S_filter_eq_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hD_eq : P.D₁.card = P.D₂.card) (hClique : G.IsClique (P.S : Set V))
    {ℓ : ℤ} (hℓ : 6 ≤ ℓ) {z : V} {b a₀ : Fin t} (ha₀ : a₀.val = 0)
    {X : SimpleGraph (V × Fin t)} [DecidableRel X.Adj] (val : Fin 2 → Finset V → ℕ)
    (hlt_eq : ∀ y ∈ P.S, (G.degree y : ℤ) = ℓ →
      (commonNeighborsCount X (y, a₀) (z, b) : ℤ) < (t : ℤ) * ℓ + (t : ℤ) - 2)
    (hdegX : ∀ y ∈ P.S, (X.degree (y, a₀) : ℤ) = (t : ℤ) * (G.degree y : ℤ) + (t : ℤ) - 1)
    (hval : ∀ (i : Fin 2) {B : Finset V}, B ⊆ P.D₃ → ∀ y ∈ P.side i, d3Type G P y = B →
      commonNeighborsCount X (z, b) (y, a₀) = val i B) :
    ((cliqueExtWQHPartition P t).S.filter
        fun v ↦ commonNeighborsCount X (z, b) v = t * ℓ.toNat + t - 2).card =
      ∑ B ∈ P.D₃.powerset.filter fun B ↦ ℓ < ((P.S.card - 1 + P.D₁.card : ℕ) : ℤ) + B.card,
        (sideTypeCount G P 0 B * (if val 0 B = t * ℓ.toNat + t - 2 then 1 else 0) +
         sideTypeCount G P 1 B * (if val 1 B = t * ℓ.toNat + t - 2 then 1 else 0)) := by
  let M : ℕ := t * ℓ.toNat + t - 2
  let PB := P.D₃.powerset.filter fun B ↦ ℓ < ((P.S.card - 1 + P.D₁.card : ℕ) : ℤ) + B.card
  have hM : (M : ℤ) = (t : ℤ) * ℓ + (t : ℤ) - 2 := by
    have h2 : 2 ≤ t * ℓ.toNat + t := by nlinarith [show (0 : ℤ) ≤ ℓ by omega]
    dsimp [M]; zify [h2]; rw [Int.toNat_of_nonneg (by omega : 0 ≤ ℓ)]
  have hk : ∀ y ∈ P.S, (G.degree y : ℤ) ≤ ℓ → commonNeighborsCount X (z, b) (y, a₀) ≠ M :=
    fun y hyS hle heq ↦ by
    rcases lt_or_eq_of_le hle with hlt | heql
    · have := commonNeighborsCount_le_degree_right X (z, b) (y, a₀); have := hdegX y hyS
      have := mul_le_mul_of_nonneg_left (by omega : (G.degree y : ℤ) ≤ ℓ - 1)
        (by omega : (0 : ℤ) ≤ t)
      linarith [hM, (by exact_mod_cast heq : (commonNeighborsCount X (z, b) (y, a₀) : ℤ) = M)]
    · have h1 := hlt_eq y hyS heql; rw [commonNeighborsCount_comm] at h1; have := hM; omega
  have hbij : ((cliqueExtWQHPartition P t).S.filter
      fun v ↦ commonNeighborsCount X (z, b) v = M).card =
      (P.S.filter fun y ↦ commonNeighborsCount X (z, b) (y, a₀) = M).card :=
    Finset.card_bij (fun v _ ↦ v.1)
      (fun ⟨_, _⟩ ha ↦ by
        simp only [Finset.mem_filter, cliqueExtWQHPartition_S, Finset.mem_product, mem_firstLayer]
          at ha ⊢
        exact ⟨ha.1.1, (Fin.ext (ha.1.2.trans ha₀.symm)) ▸ ha.2⟩)
      (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦ by
        simp only [Finset.mem_filter, cliqueExtWQHPartition_S, Finset.mem_product, mem_firstLayer]
          at h₁ h₂
        exact Prod.ext heq (Fin.ext (h₁.1.2.trans h₂.1.2.symm)))
      (fun y hy ↦ ⟨(y, a₀), Finset.mem_filter.mpr ⟨by simp [cliqueExtWQHPartition_S,
        (Finset.mem_filter.mp hy).1, ha₀], (Finset.mem_filter.mp hy).2⟩, rfl⟩)
  rw [hbij, show (P.S.filter fun y ↦ commonNeighborsCount X (z, b) (y, a₀) = M) =
      (Finset.univ : Finset (Fin 2)).biUnion fun i ↦ (PB.filter fun B ↦ val i B = M).biUnion
        fun B ↦ (P.side i).filter fun y ↦ d3Type G P y = B by
      ext y; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hyS, heq⟩ ↦ ?_, fun ⟨i, B, ⟨hB, hM'⟩, hyi, hyB⟩ ↦ ⟨mem_S_of_mem_side hyi,
        (hval i (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1) y hyi hyB).trans hM'⟩⟩
      have hgt : ℓ < (G.degree y : ℤ) := by by_contra hle; exact hk y hyS (not_lt.mp hle) heq
      rcases mem_side_or_other hyS 0 with hyi | hyi <;> refine ⟨_, d3Type G P y,
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (d3Type_subset_D₃ G P y), by
            have := degree_of_mem_side_clique hG hD_eq hClique hyi; omega⟩,
          (hval _ (d3Type_subset_D₃ G P y) y hyi rfl).symm.trans heq⟩, hyi, rfl⟩,
    Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rw [Finset.mem_biUnion] at h₁ h₂; obtain ⟨_, _, h₁'⟩ := h₁; obtain ⟨_, _, h₂'⟩ := h₂
      rw [Finset.mem_filter] at h₁' h₂'; rcases fin2_cases i with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;>
        first | exact (hij rfl).elim | exact Finset.disjoint_left.mp (disj_side _) h₁'.1 h₂'.1)]
  have hpart : ∀ i : Fin 2, ((PB.filter fun B ↦ val i B = M).biUnion fun B ↦
        (P.side i).filter fun y ↦ d3Type G P y = B).card =
      ∑ B ∈ PB, sideTypeCount G P i B * (if val i B = M then 1 else 0) := fun i ↦ by
    rw [Finset.card_biUnion (fun _ _ _ _ hB ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        rw [Finset.mem_filter] at h₁ h₂; exact hB (h₁.2.symm.trans h₂.2)), Finset.sum_filter]
    exact Finset.sum_congr rfl fun B _ ↦ by by_cases hM' : val i B = M <;> simp [sideTypeCount, hM']
  rw [Fin.sum_univ_two, hpart 0, hpart 1, ← Finset.sum_add_distrib]
private lemma count_degCommonNeighborMultiset_Y_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hD_eq : P.D₁.card = P.D₂.card) (hC : 3 ≤ P.C₁.card) (hClique : G.IsClique (P.S : Set V))
    (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s) {ℓ : ℤ} (hℓ : 6 ≤ ℓ)
    (hSideEq : ∀ B ∈ P.D₃.powerset, ℓ < ((P.S.card - 1 + P.D₁.card : ℕ) : ℤ) + B.card →
      sideTypeCount G P 0 B = sideTypeCount G P 1 B) :
    let H := cliqueExt G t; let PH := cliqueExtWQHPartition P t; let H' := wqhSwitch H PH
    let r : ℤ := (t : ℤ) * ℓ + (t : ℤ) - 1; let M : ℕ := t * ℓ.toNat + t - 2
    Multiset.count M (degCommonNeighborMultiset H r (P.Y ×ˢ Finset.univ) PH.S) =
      Multiset.count M (degCommonNeighborMultiset H' r (P.Y ×ˢ Finset.univ) PH.S) := by
  intro H PH H' r M
  have hH : IsWQHType H PH := isWQHType_cliqueExt hG hClique t
  have hD' : PH.D₁.card = PH.D₂.card := by simp [PH, hD_eq]
  let a₀ : Fin t := ⟨0, by omega⟩; have ha₀ : a₀.val = 0 := rfl
  let L := (P.Y ×ˢ (Finset.univ : Finset (Fin t))).filter fun u ↦ (H.degree u : ℤ) = r
  have hsum_card : ∀ (X : SimpleGraph (V × Fin t)) [DecidableRel X.Adj],
      ((L ×ˢ PH.S).filter fun p ↦ commonNeighborsCount X p.1 p.2 = M).card =
        ∑ u ∈ L, (PH.S.filter fun v ↦ commonNeighborsCount X u v = M).card := fun X _ ↦ by
    rw [show (L ×ˢ PH.S).filter (fun p ↦ commonNeighborsCount X p.1 p.2 = M) =
        L.biUnion fun u ↦ {u} ×ˢ (PH.S.filter fun v ↦ commonNeighborsCount X u v = M) by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨hu, hv⟩, h⟩ ↦ ⟨u, hu, rfl, hv, h⟩, fun ⟨_, ha, rfl, hv, h⟩ ↦ ⟨⟨ha, hv⟩, h⟩⟩,
      Finset.card_biUnion fun _ _ _ _ hne ↦ disj_prod_fst (Finset.disjoint_singleton.mpr hne)]
    exact Finset.sum_congr rfl fun u _ ↦ by simp
  rw [count_degCommonNeighborMultiset, count_degCommonNeighborMultiset, Finset.filter_congr
      (fun u _ ↦ by rw [hH.degree_wqhSwitch_eq hD' u] : ∀ u ∈ P.Y ×ˢ (Finset.univ : Finset (Fin t)),
        ((H'.degree u : ℤ) = r) ↔ (H.degree u : ℤ) = r), hsum_card H, hsum_card H']
  refine Finset.sum_congr rfl fun ⟨z, b⟩ hzb ↦ ?_
  have hz : z ∈ P.Y := (Finset.mem_product.mp (Finset.mem_filter.mp hzb).1).1
  rw [card_PH_S_filter_eq_sum hG ht hD_eq hClique hℓ ha₀ (fun i B ↦ cliqueTemplateVal G P t z i B)
      (fun y hyS hdy ↦ by
        rcases mem_side_or_other hyS 0 with hyi | hyi <;>
          exact commonNeighborsCount_cliqueExt_lt_of_mem_Y hG ht hC hClique hC3 hyi hz hdy a₀ b)
      (fun y _ ↦ deg_cliqueExt_int (G := G) (by omega) rfl a₀) (fun _ _ hB _ hy hyB ↦
        commonNeighborsCount_cliqueExt_eq_cliqueTemplateVal hG hClique t hz b a₀ hB hy hyB),
    card_PH_S_filter_eq_sum hG ht hD_eq hClique hℓ ha₀
      (fun i B ↦ cliqueTemplateVal G P t z (1 - i) B)
      (fun y hyS hdy ↦ by
        rcases mem_side_or_other hyS 0 with hyi | hyi <;>
          exact commonNeighborsCount_cliqueExt_wqhSwitch_lt_of_mem_Y hG ht hD_eq hC hClique hC3
            hyi hz hdy a₀ b)
      (fun y _ ↦ deg_wqhSwitch_cliqueExt_int hG hClique hD_eq (by omega) rfl a₀)
      (fun _ _ hB _ hy hyB ↦
        commonNeighborsCount_cliqueExt_wqhSwitch_eq_cliqueTemplateVal hG hClique t hz b ha₀ hB
          hy hyB)]
  refine Finset.sum_congr rfl fun B hB ↦ ?_; have hB' := Finset.mem_filter.mp hB
  rw [hSideEq B hB'.1 hB'.2, show (1 - (0 : Fin 2) = 1) by decide,
    show (1 - (1 : Fin 2) = 0) by decide]; ring

/-- Main non-isomorphism theorem for clique extensions: under hypotheses `(C1)–(C3)`, the
$t$-clique extension `cliqueExt G t` ($t \ge 2$) and its WQH-switched graph are non-isomorphic. -/
theorem isEmpty_iso_cliqueExt_wqhSwitch {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hD_pos : 0 < P.D₁.card) (hD_eq : P.D₁.card = P.D₂.card)
    (hC : 3 ≤ P.C₁.card) (hClique : G.IsClique (P.S : Set V))
    (hC2 : ∃ s : ℤ, (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 0 s A.1) ≠
      (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 1 s A.1))
    (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s) :
    IsEmpty (cliqueExt G t ≃g wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t)) := by
  let H := cliqueExt G t; let PH := cliqueExtWQHPartition P t; let H' := wqhSwitch H PH
  have hH : IsWQHType H PH := isWQHType_cliqueExt hG hClique t
  have hD' : PH.D₁.card = PH.D₂.card := by simp [PH, hD_eq]
  obtain ⟨ℓ, hℓ, ⟨A₀, hA₀, hne₀⟩, hSideEq, hSupEq⟩ :=
    exists_max_deg_diff hG hD_pos hD_eq hC hClique hC2
  let r : ℤ := (t : ℤ) * ℓ + (t : ℤ) - 1; let M : ℕ := t * ℓ.toNat + t - 2
  have hS := count_deg_S_pieces ht hℓ id (fun x _ a ↦ deg_cliqueExt_int (G := G) (by omega) rfl a)
    (fun {i x y} a b hx hy hdx ↦
      commonNeighborsCount_cliqueExt_lt_of_mem_Y hG ht hC hClique hC3 hx hy hdx a b)
    (fun {i x y a b} hx _ hdx hab ↦ commonNeighborsCount_cliqueExt_eq_iff hG ht hD_pos hD_eq hC
      hClique hC3 hx hdx fun h ↦ by
        have := congrArg Fin.val (congrArg Prod.snd h); by_cases ha0 : a.val = 0
        · exact (hab.mp ha0) (this.symm.trans ha0)
        · exact ha0 (this.trans (not_not.mp fun hb ↦ ha0 (hab.mpr hb))))
  have hS' := count_deg_S_pieces ht hℓ (fun i ↦ 1 - i)
    (fun x _ a ↦ deg_wqhSwitch_cliqueExt_int hG hClique hD_eq (by omega) rfl a)
    (fun {i x y} a b hx hy hdx ↦
      commonNeighborsCount_cliqueExt_wqhSwitch_lt_of_mem_Y hG ht hD_eq hC hClique hC3 hx hy hdx a b)
    (fun {i x y a b} hx hy hdx hab ↦
      commonNeighborsCount_cliqueExt_wqhSwitch_eq_iff hG ht hD_pos hD_eq hClique hx hy hdx hab)
  have hY := count_degCommonNeighborMultiset_Y_eq hG ht hD_eq hC hClique hC3 hℓ hSideEq
  have hsplit : ∀ (X : SimpleGraph (V × Fin t)) [DecidableRel X.Adj], Multiset.count M
      (degCommonNeighborMultiset X r PH.S PH.Y + degCommonNeighborMultiset X r PH.Y PH.S) =
      Multiset.count M (degCommonNeighborMultiset X r PH.S PH.Y) +
        Multiset.count M (degCommonNeighborMultiset X r (P.S ×ˢ otherLayers t) PH.S) +
        Multiset.count M (degCommonNeighborMultiset X r (P.Y ×ˢ Finset.univ) PH.S) := fun X _ ↦ by
    rw [show PH.Y = (P.S ×ˢ otherLayers t) ∪ (P.Y ×ˢ Finset.univ) from cliqueExtWQHPartition_Y P t,
      degCommonNeighborMultiset_disjUnion_left (disj_prod_fst P.disj_S_Y),
      Multiset.count_add, Multiset.count_add]; ring
  refine hH.isEmpty_iso_wqhSwitch_of_degCommonNeighborMultiset_ne hD' ⟨r, fun heq ↦ ?_⟩
  have hcz := congrArg (Nat.cast (R := ℤ)) (congrArg (Multiset.count M) heq)
  rw [hsplit H, hsplit H', hS.1, hS.2, hS'.1, hS'.2, hY] at hcz
  simp only [id_eq, show (1 - (0 : Fin 2) = 1) by decide,
    show (1 - (1 : Fin 2) = 0) by decide] at hcz
  push_cast [show 1 ≤ t by omega] at hcz
  have hc' : (2 : ℤ) * ((t : ℤ) - 1) * ∑ A ∈ P.D₃.powerset,
      ((d3TypeCount G P 0 ℓ A : ℤ) - d3TypeCount G P 1 ℓ A) ^ 2 = 0 := by
    rw [Finset.mul_sum, show ∑ A ∈ P.D₃.powerset, (2 : ℤ) * ((t : ℤ) - 1) *
        ((d3TypeCount G P 0 ℓ A : ℤ) - d3TypeCount G P 1 ℓ A) ^ 2 = ∑ A ∈ P.D₃.powerset,
        ((2 : ℤ) * ((t : ℤ) - 1) * ((d3TypeCount G P 0 ℓ A : ℤ) * sideSupersetCount G P 0 A +
          d3TypeCount G P 1 ℓ A * sideSupersetCount G P 1 A) - (2 : ℤ) * ((t : ℤ) - 1) *
          ((d3TypeCount G P 0 ℓ A : ℤ) * sideSupersetCount G P 1 A +
            d3TypeCount G P 1 ℓ A * sideSupersetCount G P 0 A)) from
        Finset.sum_congr rfl fun A hA ↦ by
          by_cases hne : d3TypeCount G P 0 ℓ A = d3TypeCount G P 1 ℓ A
          · simp [hne]; ring
          · have := hSupEq A hA hne; linear_combination -(2 * ((t : ℤ) - 1) *
              ((d3TypeCount G P 0 ℓ A : ℤ) - d3TypeCount G P 1 ℓ A)) * this,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  linarith [mul_pos (show (0 : ℤ) < 2 * (t - 1) by nlinarith) (lt_of_lt_of_le
    (sq_pos_of_ne_zero (by omega)) (Finset.single_le_sum (f := fun A ↦
      ((d3TypeCount G P 0 ℓ A : ℤ) - d3TypeCount G P 1 ℓ A) ^ 2) (fun _ _ ↦ sq_nonneg _) hA₀))]

/-- Cospectrality and non-isomorphism of `cliqueExt G t` and its WQH-switching under `(C1)–(C3)`. -/
theorem cliqueExt_wqhSwitch_cospectral_noniso {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hD_pos : 0 < P.D₁.card) (hD_eq : P.D₁.card = P.D₂.card)
    (hC : 3 ≤ P.C₁.card) (hClique : G.IsClique (P.S : Set V))
    (hC2 : ∃ s : ℤ, (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 0 s A.1) ≠
      (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 1 s A.1))
    (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s) :
    IsWQHType (cliqueExt G t) (cliqueExtWQHPartition P t) ∧
      (cliqueExt G t).AreCospectral (wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t)) ∧
      IsEmpty (cliqueExt G t ≃g wqhSwitch (cliqueExt G t) (cliqueExtWQHPartition P t)) :=
  ⟨isWQHType_cliqueExt hG hClique t, (isWQHType_cliqueExt hG hClique t).areCospectral_wqhSwitch,
   isEmpty_iso_cliqueExt_wqhSwitch hG ht hD_pos hD_eq hC hClique hC2 hC3⟩
end MainTheorem
end Papers.arxiv_2606_13510
