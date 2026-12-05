module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Fernandes, Claudio Qureshi, Lucas
   Reis, Sávio Ribas, "On a class of combinatorial group invariants", arXiv:2609.20516,
   https://arxiv.org/abs/2609.20516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20516.Defs
public import Papers.arxiv_2609_20516.PrimeComponents

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Direct Products and Coprime Cancellation (Theorems `thm:direct` and `thm:direct2`)

Proves the componentwise direct-product compatibility and coprime cancellation theorems for the
equivalence relations $\sim_1, \dots, \sim_6$ (`paper-FQRR-final.tex:341-411`):

* Forward compatibility (`thm:direct`): `rel₁_prod`, `rel₂_prod`, `rel₅_prod`, `rel₆_prod`
  (with `orderCount_prod` proving $n(G \times H, a) = \sum_{\mathrm{lcm}(b,c)=a} n(G,b) n(H,c)$).
* Coprime weak converse (`thm:direct2`): `rel₁_of_prod_coprime`, `rel₃_of_prod_coprime`,
  `rel₅_of_prod_coprime` (via finite weakly-connected-component multiplicity cancellation
  `digraph_iso_of_tensorProd_diag` and Chinese Remainder Theorem), and `rel₆_of_prod_coprime`.
-/

public section

namespace Papers.arxiv_2609_20516

open Subgroup

/-! ### 1. Forward Direct-Product Compatibility (`thm:direct`, cases $j = 1, 2, 5, 6$) -/

/-- Case $j = 1$ of Theorem `thm:direct` (`paper-FQRR-final.tex:346`). -/
theorem rel₁_prod {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Group G₂] [Group H₁] [Group H₂]
    (h₁ : Rel₁ G₁ H₁) (h₂ : Rel₁ G₂ H₂) : Rel₁ (G₁ × G₂) (H₁ × H₂) := by
  rw [rel₁_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact ⟨e₁.prodCongr e₂⟩

/-- Case $j = 2$ of Theorem `thm:direct` (`paper-FQRR-final.tex:347`). -/
theorem rel₂_prod {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Group G₂] [Group H₁] [Group H₂]
    (h₁ : Rel₂ G₁ H₁) (h₂ : Rel₂ G₂ H₂) : Rel₂ (G₁ × G₂) (H₁ × H₂) := by
  rw [rel₂_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨φ₁, hφ₁⟩
  rcases h₂ with ⟨φ₂, hφ₂⟩
  refine ⟨φ₁.prodCongr φ₂, fun g t ↦ ?_⟩
  ext <;> simp [hφ₁, hφ₂]

private def digraphIsoTensorProd {V₁ V₂ W₁ W₂ : Type*}
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁} {E₂ : Digraph W₂}
    (f₁ : D₁.Iso E₁) (f₂ : D₂.Iso E₂) :
    (D₁.tensorProd D₂).Iso (E₁.tensorProd E₂) where
  toEquiv := f₁.toEquiv.prodCongr f₂.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [Digraph.tensorProd_adj, Equiv.prodCongr_apply]
    exact and_congr f₁.map_rel_iff f₂.map_rel_iff

/-- Case $j = 5$ of Theorem `thm:direct` (`paper-FQRR-final.tex:349-351`), using Remark
`rem:tensor`. -/
theorem rel₅_prod {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Group G₂] [Group H₁] [Group H₂]
    (h₁ : Rel₅ G₁ H₁) (h₂ : Rel₅ G₂ H₂) : Rel₅ (G₁ × G₂) (H₁ × H₂) := by
  rw [rel₅_iff] at h₁ h₂ ⊢
  intro t
  obtain ⟨f₁⟩ := h₁ t
  obtain ⟨f₂⟩ := h₂ t
  exact ⟨(powerMapDigraph_prod_iso G₁ G₂ t).trans
    ((digraphIsoTensorProd f₁ f₂).trans (powerMapDigraph_prod_iso H₁ H₂ t).symm)⟩

/-- Order-multiplicity convolution formula for direct products (`paper-FQRR-final.tex:356`):
$n(G \times H, a) = \sum_{\mathrm{lcm}(b, c) = a} n(G, b) \cdot n(H, c)$ for $a > 0$. -/
theorem orderCount_prod {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    {a : ℕ} (ha : 0 < a) :
    orderCount (G × H) a =
      ∑ p ∈ (a.divisors ×ˢ a.divisors).filter (fun p : ℕ × ℕ ↦ Nat.lcm p.1 p.2 = a),
        orderCount G p.1 * orderCount H p.2 := by
  classical
  rw [orderCount_eq_card_filter]
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : G × H ↦ orderOf x = a),
      (orderOf x.1, orderOf x.2) ∈
        (a.divisors ×ˢ a.divisors).filter (fun p : ℕ × ℕ ↦ Nat.lcm p.1 p.2 = a) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.orderOf] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨⟨hx ▸ Nat.dvd_lcm_left _ _, ha.ne'⟩, ⟨hx ▸ Nat.dvd_lcm_right _ _, ha.ne'⟩⟩, hx⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases p with ⟨b, c⟩
  have hp_lcm : Nat.lcm b c = a := (Finset.mem_filter.mp hp).2
  rw [orderCount_eq_card_filter, orderCount_eq_card_filter, ← Finset.card_product]
  congr 1
  ext ⟨g, h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.orderOf,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2, hp_lcm], h1, h2⟩

/-- Case $j = 6$ of Theorem `thm:direct` (`paper-FQRR-final.tex:356-357`). -/
theorem rel₆_prod {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    (h₁ : Rel₆ G₁ H₁) (h₂ : Rel₆ G₂ H₂) : Rel₆ (G₁ × G₂) (H₁ × H₂) := by
  rw [rel₆_iff, orderMultiset_eq_iff_orderCount_eq] at h₁ h₂ ⊢
  intro a
  rcases eq_or_ne a 0 with rfl | ha
  · classical
    rw [orderCount_eq_card_filter, orderCount_eq_card_filter]
    have hG : (Finset.univ.filter (fun g : G₁ × G₂ ↦ orderOf g = 0)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ ↦ (orderOf_pos g).ne')
    have hH : (Finset.univ.filter (fun h : H₁ × H₂ ↦ orderOf h = 0)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun h _ ↦ (orderOf_pos h).ne')
    rw [hG, hH]
  · rw [orderCount_prod (Nat.pos_of_ne_zero ha), orderCount_prod (Nat.pos_of_ne_zero ha)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [h₁ p.1, h₂ p.2]

/-! ### 2. Weakly-Connected-Component Multiplicity Cancellation for Finite Digraphs -/

private def wccRel {V : Type*} (D : Digraph V) : V → V → Prop :=
  Relation.EqvGen (fun u v ↦ D.Adj u v ∨ D.Adj v u)

private def wccSetoid {V : Type*} (D : Digraph V) : Setoid V where
  r := wccRel D
  iseqv := Relation.EqvGen.is_equivalence _

private def wccDigraph {V : Type*} (D : Digraph V) (q : Quotient (wccSetoid D)) :
    Digraph {v : V | Quotient.mk (wccSetoid D) v = q} :=
  D.induce {v : V | Quotient.mk (wccSetoid D) v = q}

private noncomputable def wccIsoCount {V U : Type*} [Finite V] (D : Digraph V) (X : Digraph U) :
    ℕ := by
  classical
  let _ : Fintype (Quotient (wccSetoid D)) := Fintype.ofFinite _
  exact (Finset.univ.filter (fun q : Quotient (wccSetoid D) ↦
    Nonempty ((wccDigraph D q).Iso X))).card

private lemma wccRel_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {u v : V} : wccRel E (φ u) (φ v) ↔ wccRel D u v := by
  constructor
  · intro h
    have hgen : ∀ a b : W, wccRel E a b → wccRel D (φ.symm a) (φ.symm b) := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        refine Relation.EqvGen.rel _ _ ?_
        rcases hxy with h | h
        · exact Or.inl (φ.symm.map_rel_iff.mpr h)
        · exact Or.inr (φ.symm.map_rel_iff.mpr h)
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    simpa using hgen (φ u) (φ v) h
  · intro h
    induction h with
    | rel x y hxy =>
      refine Relation.EqvGen.rel _ _ ?_
      rcases hxy with h | h
      · exact Or.inl (φ.map_rel_iff.mpr h)
      · exact Or.inr (φ.map_rel_iff.mpr h)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private def wccQuotEquiv {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    Quotient (wccSetoid D) ≃ Quotient (wccSetoid E) where
  toFun := Quotient.lift (fun v ↦ Quotient.mk (wccSetoid E) (φ v))
    (fun _ _ h ↦ Quotient.sound ((wccRel_of_iso φ).mpr h))
  invFun := Quotient.lift (fun w ↦ Quotient.mk (wccSetoid D) (φ.symm w))
    (fun _ _ h ↦ Quotient.sound ((wccRel_of_iso φ.symm).mpr h))
  left_inv := Quotient.ind fun v ↦ by simp
  right_inv := Quotient.ind fun w ↦ by simp

private def wccDigraphCast {V : Type*} (D : Digraph V) {q₁ q₂ : Quotient (wccSetoid D)}
    (h : q₁ = q₂) : (wccDigraph D q₁).Iso (wccDigraph D q₂) :=
  h ▸ RelIso.refl _

private def wccDigraphIsoOfIso {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (q : Quotient (wccSetoid D)) :
    (wccDigraph D q).Iso (wccDigraph E (wccQuotEquiv φ q)) where
  toFun x := ⟨φ x.1, by
    have hx : Quotient.mk (wccSetoid D) x.1 = q := x.2
    exact congrArg (wccQuotEquiv φ) hx⟩
  invFun y := ⟨φ.symm y.1, by
    have hy : Quotient.mk (wccSetoid E) y.1 = wccQuotEquiv φ q := y.2
    have hq := congrArg (wccQuotEquiv φ).symm hy
    rw [(wccQuotEquiv φ).symm_apply_apply] at hq
    exact hq⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y
    simp only [wccDigraph, Digraph.induce_adj]
    exact φ.map_rel_iff

private lemma wccIsoCount_congr {V W U : Type*} [Finite V] [Finite W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (X : Digraph U) :
    wccIsoCount D X = wccIsoCount E X := by
  classical
  unfold wccIsoCount
  refine Finset.card_bij (fun q _ ↦ wccQuotEquiv φ q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    obtain ⟨ψ⟩ := hq
    exact ⟨(wccDigraphIsoOfIso φ q).symm.trans ψ⟩
  · intro q₁ _ q₂ _ heq; exact (wccQuotEquiv φ).injective heq
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨(wccQuotEquiv φ).symm r, ?_, (wccQuotEquiv φ).apply_symm_apply r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨ψ⟩ := hr
    have hq : wccQuotEquiv φ ((wccQuotEquiv φ).symm r) = r := (wccQuotEquiv φ).apply_symm_apply r
    exact ⟨(wccDigraphIsoOfIso φ ((wccQuotEquiv φ).symm r)).trans ((wccDigraphCast E hq).trans ψ)⟩

private lemma wccRel_tensorProd_diag {V I : Type*} (D : Digraph V) (a b : V × I) :
    wccRel (D.tensorProd (Digraph.diagDigraph I)) a b ↔ wccRel D a.1 b.1 ∧ a.2 = b.2 := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      simp only [Digraph.tensorProd_adj, Digraph.diagDigraph_adj] at hxy
      rcases hxy with ⟨hadj, hi⟩ | ⟨hadj, hi⟩
      · exact ⟨Relation.EqvGen.rel _ _ (Or.inl hadj), hi⟩
      · exact ⟨Relation.EqvGen.rel _ _ (Or.inr hadj), hi.symm⟩
    | refl x => exact ⟨Relation.EqvGen.refl _, rfl⟩
    | symm x y _ ih => exact ⟨Relation.EqvGen.symm _ _ ih.1, ih.2.symm⟩
    | trans x y z _ _ ih1 ih2 => exact ⟨Relation.EqvGen.trans _ _ _ ih1.1 ih2.1, ih1.2.trans ih2.2⟩
  · rcases a with ⟨u, i⟩
    rcases b with ⟨v, j⟩
    rintro ⟨hrel, rfl⟩
    dsimp only at hrel
    induction hrel with
    | rel x y hxy =>
      refine Relation.EqvGen.rel (x, i) (y, i) ?_
      simp only [Digraph.tensorProd_adj, Digraph.diagDigraph_adj]
      rcases hxy with h | h
      · exact Or.inl ⟨h, trivial⟩
      · exact Or.inr ⟨h, trivial⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private def wccQuotTensorDiag {V I : Type*} (D : Digraph V) :
    Quotient (wccSetoid (D.tensorProd (Digraph.diagDigraph I))) ≃
      Quotient (wccSetoid D) × I where
  toFun := Quotient.lift (fun x ↦ (Quotient.mk (wccSetoid D) x.1, x.2))
    (fun a b h ↦ by
      rcases (wccRel_tensorProd_diag D a b).mp h with ⟨h1, h2⟩
      exact Prod.ext (Quotient.sound h1) h2)
  invFun p := Quotient.liftOn p.1
    (fun v ↦ Quotient.mk (wccSetoid (D.tensorProd (Digraph.diagDigraph I))) (v, p.2))
    (fun u v huv ↦ Quotient.sound ((wccRel_tensorProd_diag D (u, p.2) (v, p.2)).mpr ⟨huv, rfl⟩))
  left_inv := Quotient.ind fun ⟨v, i⟩ ↦ rfl
  right_inv p := by
    rcases p with ⟨q, i⟩
    induction q using Quotient.ind with
    | _ v => rfl

private def wccDigraphTensorDiagIso {V I : Type*} (D : Digraph V)
    (q : Quotient (wccSetoid D)) (i : I) :
    (wccDigraph (D.tensorProd (Digraph.diagDigraph I)) ((wccQuotTensorDiag D).symm (q, i))).Iso
      (wccDigraph D q) where
  toFun x := ⟨x.1.1, by
    have hx : Quotient.mk (wccSetoid (D.tensorProd (Digraph.diagDigraph I))) x.1 =
        (wccQuotTensorDiag D).symm (q, i) := x.2
    have hq := congrArg (wccQuotTensorDiag D) hx
    rw [(wccQuotTensorDiag D).apply_symm_apply] at hq
    exact congrArg Prod.fst hq⟩
  invFun v := ⟨(v.1, i), by
    have hv : Quotient.mk (wccSetoid D) v.1 = q := v.2
    exact congrArg (fun z ↦ (wccQuotTensorDiag D).symm (z, i)) hv⟩
  left_inv x := by
    apply Subtype.ext
    have hx : Quotient.mk (wccSetoid (D.tensorProd (Digraph.diagDigraph I))) x.1 =
        (wccQuotTensorDiag D).symm (q, i) := x.2
    have hq := congrArg (wccQuotTensorDiag D) hx
    rw [(wccQuotTensorDiag D).apply_symm_apply] at hq
    exact Prod.ext rfl (congrArg Prod.snd hq).symm
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    simp only [wccDigraph, Digraph.induce_adj, Digraph.tensorProd_adj, Digraph.diagDigraph_adj]
    have hx := congrArg (fun z ↦ (wccQuotTensorDiag D z).2) x.2
    have hy := congrArg (fun z ↦ (wccQuotTensorDiag D z).2) y.2
    rw [(wccQuotTensorDiag D).apply_symm_apply] at hx hy
    have hxy : x.1.2 = y.1.2 := hx.trans hy.symm
    simp [hxy]

private lemma wccIsoCount_tensorProd_diag {V I U : Type*} [Finite V] [Fintype I]
    (D : Digraph V) (X : Digraph U) :
    wccIsoCount (D.tensorProd (Digraph.diagDigraph I)) X =
      wccIsoCount D X * Fintype.card I := by
  classical
  unfold wccIsoCount
  rw [← Finset.card_univ (α := I), ← Finset.card_product]
  refine Finset.card_bij (fun r _ ↦ wccQuotTensorDiag D r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    obtain ⟨ψ⟩ := hr
    have hsymm : (wccQuotTensorDiag D).symm (wccQuotTensorDiag D r) = r :=
      (wccQuotTensorDiag D).symm_apply_apply r
    let iso₁ := wccDigraphTensorDiagIso D (wccQuotTensorDiag D r).1 (wccQuotTensorDiag D r).2
    exact ⟨iso₁.symm.trans ((wccDigraphCast (D.tensorProd (Digraph.diagDigraph I)) hsymm).trans ψ)⟩
  · intro r₁ _ r₂ _ heq; exact (wccQuotTensorDiag D).injective heq
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
    refine ⟨(wccQuotTensorDiag D).symm p, ?_, (wccQuotTensorDiag D).apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨ψ⟩ := hp
    exact ⟨(wccDigraphTensorDiagIso D p.1 p.2).trans ψ⟩

private lemma exists_wcc_bij_of_wccIsoCount_eq {V W : Type*} [Finite V] [Finite W]
    {D : Digraph V} {E : Digraph W}
    (hD : ∀ q : Quotient (wccSetoid D),
      wccIsoCount D (wccDigraph D q) = wccIsoCount E (wccDigraph D q)) :
    ∃ ψ : Quotient (wccSetoid D) → Quotient (wccSetoid E),
      Function.Injective ψ ∧
      ∀ q : Quotient (wccSetoid D), Nonempty ((wccDigraph D q).Iso (wccDigraph E (ψ q))) := by
  classical
  let _ : Fintype (Quotient (wccSetoid D)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (wccSetoid E)) := Fintype.ofFinite _
  let isoSetoid : Setoid (Quotient (wccSetoid D)) :=
    { r := fun q₁ q₂ ↦ Nonempty ((wccDigraph D q₁).Iso (wccDigraph D q₂))
      iseqv :=
        { refl := fun q ↦ ⟨RelIso.refl _⟩
          symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
          trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ } }
  have hcls : ∀ c : Quotient isoSetoid,
      Nonempty ({q : Quotient (wccSetoid D) // Quotient.mk isoSetoid q = c} ≃
        {r : Quotient (wccSetoid E) //
          Nonempty ((wccDigraph E r).Iso (wccDigraph D (Quotient.out c)))}) := by
    intro c
    have hcardD : Fintype.card {q : Quotient (wccSetoid D) // Quotient.mk isoSetoid q = c} =
        wccIsoCount D (wccDigraph D (Quotient.out c)) := by
      unfold wccIsoCount
      rw [Fintype.card_subtype]
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcout : Quotient.mk isoSetoid (Quotient.out c) = c := Quotient.out_eq c
      conv_lhs => rw [← hcout]
      rw [Quotient.eq]
      rfl
    have hcardE : Fintype.card {r : Quotient (wccSetoid E) //
          Nonempty ((wccDigraph E r).Iso (wccDigraph D (Quotient.out c)))} =
        wccIsoCount E (wccDigraph D (Quotient.out c)) := by
      unfold wccIsoCount
      rw [Fintype.card_subtype]
    exact ⟨Fintype.equivOfCardEq (hcardD.trans ((hD (Quotient.out c)).trans hcardE.symm))⟩
  let bij : ∀ c : Quotient isoSetoid,
      {q : Quotient (wccSetoid D) // Quotient.mk isoSetoid q = c} ≃
        {r : Quotient (wccSetoid E) //
          Nonempty ((wccDigraph E r).Iso (wccDigraph D (Quotient.out c)))} :=
    fun c ↦ Classical.choice (hcls c)
  let ψ : Quotient (wccSetoid D) → Quotient (wccSetoid E) :=
    fun q ↦ (bij (Quotient.mk isoSetoid q) ⟨q, rfl⟩).1
  have hψ_iso : ∀ q : Quotient (wccSetoid D),
      Nonempty ((wccDigraph D q).Iso (wccDigraph E (ψ q))) := by
    intro q
    obtain ⟨e₁⟩ :
        Nonempty ((wccDigraph D q).Iso (wccDigraph D (Quotient.out (Quotient.mk isoSetoid q)))) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk isoSetoid q)).symm
    obtain ⟨e₂⟩ := (bij (Quotient.mk isoSetoid q) ⟨q, rfl⟩).2
    exact ⟨e₁.trans e₂.symm⟩
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ heq
    obtain ⟨e₁⟩ := hψ_iso q₁
    obtain ⟨e₂⟩ := hψ_iso q₂
    have hsame : Quotient.mk isoSetoid q₁ = Quotient.mk isoSetoid q₂ :=
      Quotient.sound ⟨e₁.trans ((heq ▸ e₂).symm)⟩
    have h1 : (bij (Quotient.mk isoSetoid q₂) ⟨q₁, hsame⟩).1 =
        (bij (Quotient.mk isoSetoid q₂) ⟨q₂, rfl⟩).1 := by
      have hcast : ∀ (c₁ c₂ : Quotient isoSetoid) (hc : c₁ = c₂)
          (x : {q // Quotient.mk isoSetoid q = c₁}),
          (bij c₁ x).1 = (bij c₂ ⟨x.1, x.2.trans hc⟩).1 := by
        rintro c _ rfl x; rfl
      rw [← hcast (Quotient.mk isoSetoid q₁) (Quotient.mk isoSetoid q₂) hsame ⟨q₁, rfl⟩]
      exact heq
    exact congrArg Subtype.val ((bij (Quotient.mk isoSetoid q₂)).injective (Subtype.ext h1))
  exact ⟨ψ, hψ_inj, hψ_iso⟩

/-- Cancellation of non-empty finite loop-copies under tensor product of finite digraphs
(used in Case $j = 5$ of Theorem `thm:direct2`, `paper-FQRR-final.tex:378-381`). -/
theorem digraph_iso_of_tensorProd_diag {V W I : Type*} [Finite V] [Finite W] [Finite I]
    [Nonempty I] {D : Digraph V} {E : Digraph W}
    (h : Nonempty ((D.tensorProd (Digraph.diagDigraph I)).Iso
      (E.tensorProd (Digraph.diagDigraph I)))) :
    Nonempty (D.Iso E) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype (Quotient (wccSetoid D)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (wccSetoid E)) := Fintype.ofFinite _
  obtain ⟨φ⟩ := h
  have hcountD : ∀ q : Quotient (wccSetoid D),
      wccIsoCount D (wccDigraph D q) = wccIsoCount E (wccDigraph D q) := by
    intro q
    have hmul : wccIsoCount D (wccDigraph D q) * Fintype.card I =
        wccIsoCount E (wccDigraph D q) * Fintype.card I := by
      rw [← wccIsoCount_tensorProd_diag D _, ← wccIsoCount_tensorProd_diag E _]
      exact wccIsoCount_congr φ _
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul
  have hcountE : ∀ r : Quotient (wccSetoid E),
      wccIsoCount E (wccDigraph E r) = wccIsoCount D (wccDigraph E r) := by
    intro r
    have hmul : wccIsoCount E (wccDigraph E r) * Fintype.card I =
        wccIsoCount D (wccDigraph E r) * Fintype.card I := by
      rw [← wccIsoCount_tensorProd_diag E _, ← wccIsoCount_tensorProd_diag D _]
      exact wccIsoCount_congr φ.symm _
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul
  obtain ⟨ψ, hψ_inj, hψ_iso⟩ := exists_wcc_bij_of_wccIsoCount_eq (D := D) (E := E) hcountD
  obtain ⟨χ, hχ_inj, _⟩ := exists_wcc_bij_of_wccIsoCount_eq (D := E) (E := D) hcountE
  have hcard : Fintype.card (Quotient (wccSetoid D)) = Fintype.card (Quotient (wccSetoid E)) :=
    le_antisymm (Fintype.card_le_of_injective ψ hψ_inj) (Fintype.card_le_of_injective χ hχ_inj)
  let ψEquiv : Quotient (wccSetoid D) ≃ Quotient (wccSetoid E) :=
    Equiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard⟩)
  let α : ∀ q : Quotient (wccSetoid D), (wccDigraph D q).Iso (wccDigraph E (ψEquiv q)) :=
    fun q ↦ Classical.choice (hψ_iso q)
  have hto_q : ∀ v : V,
      Quotient.mk (wccSetoid E) (α (Quotient.mk (wccSetoid D) v) ⟨v, rfl⟩).1 =
        ψEquiv (Quotient.mk (wccSetoid D) v) :=
    fun v ↦ (α (Quotient.mk (wccSetoid D) v) ⟨v, rfl⟩).2
  have hinv_q : ∀ w : W,
      Quotient.mk (wccSetoid D)
          ((α (ψEquiv.symm (Quotient.mk (wccSetoid E) w))).symm
            ⟨w, by simp⟩).1 =
        ψEquiv.symm (Quotient.mk (wccSetoid E) w) :=
    fun w ↦ ((α (ψEquiv.symm (Quotient.mk (wccSetoid E) w))).symm ⟨w, by simp⟩).2
  let toF : V → W := fun v ↦ (α (Quotient.mk (wccSetoid D) v) ⟨v, rfl⟩).1
  let invF : W → V := fun w ↦
    ((α (ψEquiv.symm (Quotient.mk (wccSetoid E) w))).symm ⟨w, by simp⟩).1
  let e : V ≃ W :=
    { toFun := toF
      invFun := invF
      left_inv := fun v ↦ by
        dsimp only [toF, invF]
        have hq : ψEquiv.symm (Quotient.mk (wccSetoid E)
            (α (Quotient.mk (wccSetoid D) v) ⟨v, rfl⟩).1) = Quotient.mk (wccSetoid D) v := by
          rw [hto_q v, ψEquiv.symm_apply_apply]
        have hstep : ∀ (q : Quotient (wccSetoid D))
            (hq' : q = Quotient.mk (wccSetoid D) v)
            (hw : Quotient.mk (wccSetoid E) (α (Quotient.mk (wccSetoid D) v) ⟨v, rfl⟩).1 =
              ψEquiv q),
            ((α q).symm ⟨(α (Quotient.mk (wccSetoid D) v) ⟨v, rfl⟩).1, hw⟩).1 = v := by
          rintro _ rfl hw
          have hsub : (⟨(α (Quotient.mk (wccSetoid D) v) ⟨v, rfl⟩).1, hw⟩ :
              {w : W | Quotient.mk (wccSetoid E) w = ψEquiv (Quotient.mk (wccSetoid D) v)}) =
              α (Quotient.mk (wccSetoid D) v) ⟨v, rfl⟩ := Subtype.ext rfl
          rw [hsub, RelIso.symm_apply_apply]
        exact hstep _ hq _
      right_inv := fun w ↦ by
        dsimp only [toF, invF]
        have hq : Quotient.mk (wccSetoid D)
            ((α (ψEquiv.symm (Quotient.mk (wccSetoid E) w))).symm ⟨w, by simp⟩).1 =
            ψEquiv.symm (Quotient.mk (wccSetoid E) w) := hinv_q w
        have hstep : ∀ (q : Quotient (wccSetoid D))
            (hq' : q = ψEquiv.symm (Quotient.mk (wccSetoid E) w))
            (hv : Quotient.mk (wccSetoid D)
              ((α (ψEquiv.symm (Quotient.mk (wccSetoid E) w))).symm ⟨w, by simp⟩).1 = q),
            (α q ⟨((α (ψEquiv.symm (Quotient.mk (wccSetoid E) w))).symm ⟨w, by simp⟩).1,
              hv⟩).1 = w := by
          rintro _ rfl hv
          let r := ψEquiv.symm (Quotient.mk (wccSetoid E) w)
          have hsub : (⟨((α r).symm ⟨w, by simp [r]⟩).1, hv⟩ :
              {v : V | Quotient.mk (wccSetoid D) v = r}) =
              (α r).symm ⟨w, by simp [r]⟩ := Subtype.ext rfl
          rw [hsub, RelIso.apply_symm_apply]
        exact hstep _ hq _ }
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  have hv_eq_of : ∀ (q : Quotient (wccSetoid D)) (hq : Quotient.mk (wccSetoid D) v = q),
      (α q ⟨v, hq⟩).1 = e v := by
    rintro _ rfl; rfl
  constructor
  · intro hadj
    have hqE : Quotient.mk (wccSetoid E) (e u) = Quotient.mk (wccSetoid E) (e v) :=
      Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl hadj))
    have hqD : Quotient.mk (wccSetoid D) u = Quotient.mk (wccSetoid D) v := by
      apply ψEquiv.injective
      rw [← hto_q u, ← hto_q v]
      exact hqE
    have hE_adj : E.Adj (α (Quotient.mk (wccSetoid D) u) ⟨u, rfl⟩).1
        (α (Quotient.mk (wccSetoid D) u) ⟨v, hqD.symm⟩).1 := by
      rw [hv_eq_of _ hqD.symm]
      exact hadj
    have hrel : (wccDigraph E (ψEquiv (Quotient.mk (wccSetoid D) u))).Adj
        (α (Quotient.mk (wccSetoid D) u) ⟨u, rfl⟩)
        (α (Quotient.mk (wccSetoid D) u) ⟨v, hqD.symm⟩) :=
      Digraph.induce_adj.mpr hE_adj
    exact Digraph.induce_adj.mp
      ((α (Quotient.mk (wccSetoid D) u)).map_rel_iff.mp hrel)
  · intro hadj
    have hqD : Quotient.mk (wccSetoid D) u = Quotient.mk (wccSetoid D) v :=
      Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl hadj))
    have hrel : (wccDigraph D (Quotient.mk (wccSetoid D) u)).Adj ⟨u, rfl⟩ ⟨v, hqD.symm⟩ :=
      Digraph.induce_adj.mpr hadj
    have himg : E.Adj (α (Quotient.mk (wccSetoid D) u) ⟨u, rfl⟩).1
        (α (Quotient.mk (wccSetoid D) u) ⟨v, hqD.symm⟩).1 :=
      Digraph.induce_adj.mp
        ((α (Quotient.mk (wccSetoid D) u)).map_rel_iff.mpr hrel)
    rw [hv_eq_of _ hqD.symm] at himg
    exact himg

/-! ### 3. Coprime Weak Converse (`thm:direct2`, cases $j = 1, 3, 5, 6$) -/

private lemma snd_eq_one_of_pow_card_eq_one {A B : Type*} [Group A] [Fintype A]
    [Group B] [Fintype B] (hcop : Nat.Coprime (Fintype.card A) (Fintype.card B))
    {x : A × B} (hx : x ^ Fintype.card A = 1) : x.2 = 1 := by
  have hb : x.2 ^ Fintype.card A = 1 := congrArg Prod.snd hx
  have hdvdA : orderOf x.2 ∣ Fintype.card A := orderOf_dvd_iff_pow_eq_one.mpr hb
  have hdvdB : orderOf x.2 ∣ Fintype.card B := orderOf_dvd_card
  have h1 : orderOf x.2 = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvdA hdvdB
  exact orderOf_eq_one_iff.mp h1

/-- Case $j = 1$ of Theorem `thm:direct2` (`paper-FQRR-final.tex:374`). -/
theorem rel₁_of_prod_coprime {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    (h : Rel₁ (G₁ × G₂) (H₁ × H₂))
    (hc₁ : Fintype.card G₁ = Fintype.card H₁) (hc₂ : Fintype.card G₂ = Fintype.card H₂)
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    Rel₁ G₁ H₁ ∧ Rel₁ G₂ H₂ := by
  have hcopH : Nat.Coprime (Fintype.card H₁) (Fintype.card H₂) := hc₁ ▸ hc₂ ▸ hcop
  rw [rel₁_iff] at h
  rcases h with ⟨φ⟩
  have hφ_snd : ∀ g₁ : G₁, (φ (g₁, 1)).2 = 1 := fun g₁ ↦ by
    apply snd_eq_one_of_pow_card_eq_one hcopH
    rw [← hc₁, ← map_pow]
    have hpow : ((g₁, (1 : G₂)) : G₁ × G₂) ^ Fintype.card G₁ = 1 := by
      ext
      · exact pow_card_eq_one
      · exact one_pow _
    rw [hpow, map_one]
  have hφs_snd : ∀ h₁ : H₁, (φ.symm (h₁, 1)).2 = 1 := fun h₁ ↦ by
    apply snd_eq_one_of_pow_card_eq_one hcop
    rw [hc₁, ← map_pow]
    have hpow : ((h₁, (1 : H₂)) : H₁ × H₂) ^ Fintype.card H₁ = 1 := by
      ext
      · exact pow_card_eq_one
      · exact one_pow _
    rw [hpow, map_one]
  have h1 : Rel₁ G₁ H₁ := rel₁_iff.mpr ⟨{
    toFun := fun g₁ ↦ (φ (g₁, 1)).1
    invFun := fun h₁ ↦ (φ.symm (h₁, 1)).1
    left_inv := fun g₁ ↦ by
      dsimp only
      have heq : ((φ (g₁, 1)).1, (1 : H₂)) = φ (g₁, 1) := Prod.ext rfl (hφ_snd g₁).symm
      rw [heq, φ.symm_apply_apply]
    right_inv := fun h₁ ↦ by
      dsimp only
      have heq : ((φ.symm (h₁, 1)).1, (1 : G₂)) = φ.symm (h₁, 1) := Prod.ext rfl (hφs_snd h₁).symm
      rw [heq, φ.apply_symm_apply]
    map_mul' := fun a b ↦ by
      have hmul : (a * b, (1 : G₂)) = (a, 1) * (b, 1) := by ext <;> simp
      rw [hmul, map_mul, Prod.fst_mul] }⟩
  have hφ_fst : ∀ g₂ : G₂, (φ (1, g₂)).1 = 1 := fun g₂ ↦ by
    have h2 := snd_eq_one_of_pow_card_eq_one hcopH.symm
      (x := ((φ (1, g₂)).2, (φ (1, g₂)).1)) (by
        have hpow : (φ (1, g₂)) ^ Fintype.card H₂ = 1 := by
          rw [← hc₂, ← map_pow]
          have : ((1 : G₁), g₂) ^ Fintype.card G₂ = 1 := by
            ext
            · exact one_pow _
            · exact pow_card_eq_one
          rw [this, map_one]
        exact Prod.ext (congrArg Prod.snd hpow) (congrArg Prod.fst hpow))
    exact h2
  have hφs_fst : ∀ h₂ : H₂, (φ.symm (1, h₂)).1 = 1 := fun h₂ ↦ by
    have h2 := snd_eq_one_of_pow_card_eq_one hcop.symm
      (x := ((φ.symm (1, h₂)).2, (φ.symm (1, h₂)).1)) (by
        have hpow : (φ.symm (1, h₂)) ^ Fintype.card G₂ = 1 := by
          rw [hc₂, ← map_pow]
          have : ((1 : H₁), h₂) ^ Fintype.card H₂ = 1 := by
            ext
            · exact one_pow _
            · exact pow_card_eq_one
          rw [this, map_one]
        exact Prod.ext (congrArg Prod.snd hpow) (congrArg Prod.fst hpow))
    exact h2
  have h2 : Rel₁ G₂ H₂ := rel₁_iff.mpr ⟨{
    toFun := fun g₂ ↦ (φ (1, g₂)).2
    invFun := fun h₂ ↦ (φ.symm (1, h₂)).2
    left_inv := fun g₂ ↦ by
      dsimp only
      have heq : ((1 : H₁), (φ (1, g₂)).2) = φ (1, g₂) := Prod.ext (hφ_fst g₂).symm rfl
      rw [heq, φ.symm_apply_apply]
    right_inv := fun h₂ ↦ by
      dsimp only
      have heq : ((1 : G₁), (φ.symm (1, h₂)).2) = φ.symm (1, h₂) := Prod.ext (hφs_fst h₂).symm rfl
      rw [heq, φ.apply_symm_apply]
    map_mul' := fun a b ↦ by
      have hmul : ((1 : G₁), a * b) = (1, a) * (1, b) := by ext <;> simp
      rw [hmul, map_mul, Prod.snd_mul] }⟩
  exact ⟨h1, h2⟩

private lemma coprime_card_iff_snd_eq_one {A B : Type*} [Group A] [Fintype A]
    [Group B] [Fintype B] (hcop : Nat.Coprime (Fintype.card A) (Fintype.card B))
    (C : Subgroup (A × B)) :
    Nat.Coprime (Nat.card C) (Fintype.card B) ↔ ∀ x ∈ C, x.2 = 1 := by
  constructor
  · intro hC x hx
    have hordC : orderOf x ∣ Nat.card C := by
      have h1 : orderOf (⟨x, hx⟩ : C) ∣ Nat.card C := orderOf_dvd_natCard (⟨x, hx⟩ : C)
      rwa [Subgroup.orderOf_mk] at h1
    have hord2 : orderOf x.2 ∣ orderOf x := by
      rw [Prod.orderOf]; exact Nat.dvd_lcm_right _ _
    have h1 : orderOf x.2 = 1 :=
      Nat.eq_one_of_dvd_coprimes hC (hord2.trans hordC) orderOf_dvd_card
    exact orderOf_eq_one_iff.mp h1
  · intro h2
    have hcard : Nat.card C = Nat.card (C.map (MonoidHom.fst A B)) := by
      refine Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.1, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨(y.1, 1), by
            rcases Subgroup.mem_map.mp y.2 with ⟨x, hx, hxy⟩
            have hx2 : x.2 = 1 := h2 x hx
            have hxeq : (y.1, (1 : B)) = x := Prod.ext hxy.symm hx2.symm
            exact hxeq ▸ hx⟩
          left_inv := fun x ↦ Subtype.ext (Prod.ext rfl (h2 x.1 x.2).symm)
          right_inv := fun _ ↦ rfl }
    rw [hcard]
    have hdvd : Nat.card (C.map (MonoidHom.fst A B)) ∣ Fintype.card A := by
      rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card _
    exact hcop.coprime_dvd_left hdvd

private lemma rel₃_left_of_prod_coprime {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁]
    [Group G₂] [Fintype G₂] [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    (h : Rel₃ (G₁ × G₂) (H₁ × H₂))
    (hc₂ : Fintype.card G₂ = Fintype.card H₂)
    (hcopG : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂))
    (hcopH : Nat.Coprime (Fintype.card H₁) (Fintype.card H₂)) :
    Rel₃ G₁ H₁ := by
  rw [rel₃_iff] at h
  rcases h with ⟨φ⟩
  let embG : Group.cyclicSubgroups G₁ → Group.cyclicSubgroups (G₁ × G₂) :=
    fun C ↦ ⟨C.1.map (MonoidHom.inl G₁ G₂), by
      have : IsCyclic C.1 := C.2
      exact isCyclic_of_surjective ((MonoidHom.inl G₁ G₂).subgroupMap C.1)
        ((MonoidHom.inl G₁ G₂).subgroupMap_surjective C.1)⟩
  let embH : Group.cyclicSubgroups H₁ → Group.cyclicSubgroups (H₁ × H₂) :=
    fun D ↦ ⟨D.1.map (MonoidHom.inl H₁ H₂), by
      have : IsCyclic D.1 := D.2
      exact isCyclic_of_surjective ((MonoidHom.inl H₁ H₂).subgroupMap D.1)
        ((MonoidHom.inl H₁ H₂).subgroupMap_surjective D.1)⟩
  have hembG_card : ∀ C : Group.cyclicSubgroups G₁, Nat.card (embG C).1 = Nat.card C.1 := fun C ↦ by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, by
          rcases Subgroup.mem_map.mp x.2 with ⟨a, ha, hax⟩
          have : a = x.1.1 := congrArg Prod.fst hax
          exact this ▸ ha⟩
        invFun := fun a ↦ ⟨(a.1, 1), Subgroup.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext (by
          dsimp only
          rcases Subgroup.mem_map.mp x.2 with ⟨a, _, hax⟩
          exact Prod.ext rfl (by simpa [MonoidHom.inl_apply] using congrArg Prod.snd hax))
        right_inv := fun _ ↦ rfl }
  have hembH_card : ∀ D : Group.cyclicSubgroups H₁, Nat.card (embH D).1 = Nat.card D.1 := fun D ↦ by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, by
          rcases Subgroup.mem_map.mp x.2 with ⟨a, ha, hax⟩
          have : a = x.1.1 := congrArg Prod.fst hax
          exact this ▸ ha⟩
        invFun := fun a ↦ ⟨(a.1, 1), Subgroup.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext (by
          dsimp only
          rcases Subgroup.mem_map.mp x.2 with ⟨a, _, hax⟩
          exact Prod.ext rfl (by simpa [MonoidHom.inl_apply] using congrArg Prod.snd hax))
        right_inv := fun _ ↦ rfl }
  have hprojH_cyc : ∀ C : Group.cyclicSubgroups G₁,
      IsCyclic ((φ (embG C)).1.map (MonoidHom.fst H₁ H₂)) := fun C ↦ by
    have : IsCyclic (φ (embG C)).1 := (φ (embG C)).2
    exact isCyclic_of_surjective ((MonoidHom.fst H₁ H₂).subgroupMap (φ (embG C)).1)
      ((MonoidHom.fst H₁ H₂).subgroupMap_surjective _)
  have hprojG_cyc : ∀ D : Group.cyclicSubgroups H₁,
      IsCyclic ((φ.symm (embH D)).1.map (MonoidHom.fst G₁ G₂)) := fun D ↦ by
    have : IsCyclic (φ.symm (embH D)).1 := (φ.symm (embH D)).2
    exact isCyclic_of_surjective ((MonoidHom.fst G₁ G₂).subgroupMap (φ.symm (embH D)).1)
      ((MonoidHom.fst G₁ G₂).subgroupMap_surjective _)
  have hφ_snd : ∀ C : Group.cyclicSubgroups G₁, ∀ y ∈ (φ (embG C)).1, y.2 = 1 := by
    intro C
    rw [← coprime_card_iff_snd_eq_one hcopH]
    have hw : Nat.card (φ (embG C)).1 = Nat.card (embG C).1 := by
      simpa only [cyclicSubgroupDigraph_weight] using φ.map_weight (embG C)
    rw [hw, ← hc₂, coprime_card_iff_snd_eq_one hcopG]
    intro x hx
    rcases Subgroup.mem_map.mp hx with ⟨a, _, rfl⟩
    rfl
  have hφs_snd : ∀ D : Group.cyclicSubgroups H₁, ∀ x ∈ (φ.symm (embH D)).1, x.2 = 1 := by
    intro D
    rw [← coprime_card_iff_snd_eq_one hcopG]
    have hw : Nat.card (φ.symm (embH D)).1 = Nat.card (embH D).1 := by
      simpa only [cyclicSubgroupDigraph_weight] using φ.symm.map_weight (embH D)
    rw [hw, hc₂, coprime_card_iff_snd_eq_one hcopH]
    intro y hy
    rcases Subgroup.mem_map.mp hy with ⟨b, _, rfl⟩
    rfl
  let f : Group.cyclicSubgroups G₁ → Group.cyclicSubgroups H₁ :=
    fun C ↦ ⟨(φ (embG C)).1.map (MonoidHom.fst H₁ H₂), hprojH_cyc C⟩
  let g : Group.cyclicSubgroups H₁ → Group.cyclicSubgroups G₁ :=
    fun D ↦ ⟨(φ.symm (embH D)).1.map (MonoidHom.fst G₁ G₂), hprojG_cyc D⟩
  have hemb_f : ∀ C : Group.cyclicSubgroups G₁, embH (f C) = φ (embG C) := fun C ↦ by
    apply Subtype.ext
    ext ⟨h₁, h₂⟩
    simp only [embH, f, Subgroup.mem_map, MonoidHom.inl_apply, MonoidHom.coe_fst]
    constructor
    · rintro ⟨a, ⟨⟨x₁, x₂⟩, hx, rfl⟩, hax⟩
      have h1 : x₁ = h₁ := congrArg Prod.fst hax
      have h2 : 1 = h₂ := congrArg Prod.snd hax
      have hx2 : x₂ = 1 := hφ_snd C (x₁, x₂) hx
      subst h1; subst h2; rwa [← hx2]
    · intro hmem
      have hh2 : h₂ = 1 := hφ_snd C (h₁, h₂) hmem
      exact ⟨h₁, ⟨(h₁, h₂), hmem, rfl⟩, Prod.ext rfl hh2.symm⟩
  have hemb_g : ∀ D : Group.cyclicSubgroups H₁, embG (g D) = φ.symm (embH D) := fun D ↦ by
    apply Subtype.ext
    ext ⟨g₁, g₂⟩
    simp only [embG, g, Subgroup.mem_map, MonoidHom.inl_apply, MonoidHom.coe_fst]
    constructor
    · rintro ⟨a, ⟨⟨x₁, x₂⟩, hx, rfl⟩, hax⟩
      have h1 : x₁ = g₁ := congrArg Prod.fst hax
      have h2 : 1 = g₂ := congrArg Prod.snd hax
      have hx2 : x₂ = 1 := hφs_snd D (x₁, x₂) hx
      subst h1; subst h2; rwa [← hx2]
    · intro hmem
      have hg2 : g₂ = 1 := hφs_snd D (g₁, g₂) hmem
      exact ⟨g₁, ⟨(g₁, g₂), hmem, rfl⟩, Prod.ext rfl hg2.symm⟩
  have hembG_inj : Function.Injective embG := by
    intro C₁ C₂ heq
    apply Subtype.ext; ext a
    have hmem : (a, (1 : G₂)) ∈ (embG C₁).1 ↔ (a, (1 : G₂)) ∈ (embG C₂).1 := by rw [heq]
    simpa [embG, Subgroup.mem_map, MonoidHom.inl_apply] using hmem
  have hembH_inj : Function.Injective embH := by
    intro D₁ D₂ heq
    apply Subtype.ext; ext b
    have hmem : (b, (1 : H₂)) ∈ (embH D₁).1 ↔ (b, (1 : H₂)) ∈ (embH D₂).1 := by rw [heq]
    simpa [embH, Subgroup.mem_map, MonoidHom.inl_apply] using hmem
  have hembG_lt : ∀ C₁ C₂ : Group.cyclicSubgroups G₁,
      (embG C₂).1 < (embG C₁).1 ↔ C₂.1 < C₁.1 := by
    intro C₁ C₂
    have hle : (embG C₂).1 ≤ (embG C₁).1 ↔ C₂.1 ≤ C₁.1 := by
      constructor
      · intro h a ha
        have hmem := h (Subgroup.mem_map.mpr ⟨a, ha, rfl⟩)
        rcases Subgroup.mem_map.mp hmem with ⟨a', ha', hae⟩
        have hEq : a' = a := congrArg Prod.fst hae
        exact hEq ▸ ha'
      · exact Subgroup.map_mono
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hle]
    exact and_congr_right fun _ ↦ not_congr
      ⟨fun h ↦ congrArg Subtype.val (hembG_inj (Subtype.ext h)), fun h ↦ by rw [Subtype.ext h]⟩
  have hembH_lt : ∀ D₁ D₂ : Group.cyclicSubgroups H₁,
      (embH D₂).1 < (embH D₁).1 ↔ D₂.1 < D₁.1 := by
    intro D₁ D₂
    have hle : (embH D₂).1 ≤ (embH D₁).1 ↔ D₂.1 ≤ D₁.1 := by
      constructor
      · intro h b hb
        have hmem := h (Subgroup.mem_map.mpr ⟨b, hb, rfl⟩)
        rcases Subgroup.mem_map.mp hmem with ⟨b', hb', hbe⟩
        have hEq : b' = b := congrArg Prod.fst hbe
        exact hEq ▸ hb'
      · exact Subgroup.map_mono
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hle]
    exact and_congr_right fun _ ↦ not_congr
      ⟨fun h ↦ congrArg Subtype.val (hembH_inj (Subtype.ext h)), fun h ↦ by rw [Subtype.ext h]⟩
  let e : Group.cyclicSubgroups G₁ ≃ Group.cyclicSubgroups H₁ :=
    { toFun := f
      invFun := g
      left_inv := fun C ↦ hembG_inj (by rw [hemb_g, hemb_f, φ.symm_apply_apply])
      right_inv := fun D ↦ hembH_inj (by rw [hemb_f, hemb_g, φ.apply_symm_apply]) }
  rw [rel₃_iff]
  refine ⟨⟨⟨e, fun {C₁ C₂} ↦ ?_⟩, fun C ↦ ?_⟩⟩
  · simp only [cyclicSubgroupDigraph_adj, e, Equiv.coe_fn_mk]
    rw [← hembH_lt, ← hembG_lt, hemb_f C₁, hemb_f C₂]
    simpa only [cyclicSubgroupDigraph_adj] using φ.map_rel_iff (u := embG C₁) (v := embG C₂)
  · simp only [cyclicSubgroupDigraph_weight, e, Equiv.coe_fn_mk]
    rw [← hembH_card, ← hembG_card, hemb_f C]
    simpa only [cyclicSubgroupDigraph_weight] using φ.map_weight (embG C)

/-- Case $j = 3$ of Theorem `thm:direct2` (`paper-FQRR-final.tex:376`). -/
theorem rel₃_of_prod_coprime {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    (h : Rel₃ (G₁ × G₂) (H₁ × H₂))
    (hc₁ : Fintype.card G₁ = Fintype.card H₁) (hc₂ : Fintype.card G₂ = Fintype.card H₂)
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    Rel₃ G₁ H₁ ∧ Rel₃ G₂ H₂ := by
  have hcopH : Nat.Coprime (Fintype.card H₁) (Fintype.card H₂) := hc₁ ▸ hc₂ ▸ hcop
  have h1 : Rel₃ G₁ H₁ := rel₃_left_of_prod_coprime h hc₂ hcop hcopH
  have hswap : Rel₃ (G₂ × G₁) (H₂ × H₁) :=
    rel₃_trans (rel₁_imp_rel₃ (rel₁_iff.mpr ⟨MulEquiv.prodComm⟩))
      (rel₃_trans h (rel₁_imp_rel₃ (rel₁_iff.mpr ⟨MulEquiv.prodComm⟩)))
  have h2 : Rel₃ G₂ H₂ := rel₃_left_of_prod_coprime hswap hc₁ hcop.symm hcopH.symm
  exact ⟨h1, h2⟩

private lemma zpow_eq_of_card_dvd_sub {K : Type*} [Group K] [Fintype K] {s t : ℤ}
    (hdvd : (Fintype.card K : ℤ) ∣ s - t) (g : K) : g ^ s = g ^ t := by
  rcases hdvd with ⟨q, hq⟩
  have hs : s = t + (Fintype.card K : ℤ) * q := by linarith
  rw [hs, zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow, mul_one]

private lemma rel₅_left_of_prod_coprime {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁]
    [Group G₂] [Fintype G₂] [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    (h : Rel₅ (G₁ × G₂) (H₁ × H₂))
    (hc₁ : Fintype.card G₁ = Fintype.card H₁) (hc₂ : Fintype.card G₂ = Fintype.card H₂)
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    Rel₅ G₁ H₁ := by
  rw [rel₅_iff] at h ⊢
  intro t
  set m₁ := Fintype.card G₁
  set m₂ := Fintype.card G₂
  have hbez : (1 : ℤ) = (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ := by
    have := Nat.gcd_eq_gcd_ab m₁ m₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this
  let s : ℤ := t + (1 - t) * (m₁ : ℤ) * Nat.gcdA m₁ m₂
  have hs₁ : (m₁ : ℤ) ∣ s - t := ⟨(1 - t) * Nat.gcdA m₁ m₂, by simp only [s]; ring⟩
  have hs₂ : (m₂ : ℤ) ∣ s - 1 := by
    refine ⟨(t - 1) * Nat.gcdB m₁ m₂, ?_⟩
    have h1 : (m₁ : ℤ) * Nat.gcdA m₁ m₂ = 1 - (m₂ : ℤ) * Nat.gcdB m₁ m₂ := by linarith
    calc
      s - 1 = (t - 1) * (1 - (m₁ : ℤ) * Nat.gcdA m₁ m₂) := by simp only [s]; ring
      _ = (t - 1) * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) := by rw [h1]; ring
      _ = (m₂ : ℤ) * ((t - 1) * Nat.gcdB m₁ m₂) := by ring
  have hG₁ : powerMapDigraph G₁ s = powerMapDigraph G₁ t := by
    ext x y; simp only [powerMapDigraph_adj, zpow_eq_of_card_dvd_sub hs₁ x]
  have hH₁ : powerMapDigraph H₁ s = powerMapDigraph H₁ t := by
    ext x y; simp only [powerMapDigraph_adj, zpow_eq_of_card_dvd_sub (hc₁ ▸ hs₁) x]
  have hG₂ : powerMapDigraph G₂ s = Digraph.diagDigraph G₂ := by
    ext x y
    simp only [powerMapDigraph_adj, Digraph.diagDigraph_adj,
      zpow_eq_of_card_dvd_sub hs₂ x, zpow_one, eq_comm]
  have hH₂ : powerMapDigraph H₂ s = Digraph.diagDigraph H₂ := by
    ext x y
    simp only [powerMapDigraph_adj, Digraph.diagDigraph_adj,
      zpow_eq_of_card_dvd_sub (hc₂ ▸ hs₂) x, zpow_one, eq_comm]
  obtain ⟨φ⟩ := h s
  have hiso_prod : ((powerMapDigraph G₁ s).tensorProd (powerMapDigraph G₂ s)).Iso
      ((powerMapDigraph H₁ s).tensorProd (powerMapDigraph H₂ s)) :=
    (powerMapDigraph_prod_iso G₁ G₂ s).symm.trans (φ.trans (powerMapDigraph_prod_iso H₁ H₂ s))
  rw [hG₁, hH₁, hG₂, hH₂] at hiso_prod
  let e₂ : G₂ ≃ H₂ := Fintype.equivOfCardEq hc₂
  let diagIso : (Digraph.diagDigraph H₂).Iso (Digraph.diagDigraph G₂) :=
    { toEquiv := e₂.symm
      map_rel_iff' := by
        intro a b; simp [Digraph.diagDigraph_adj] }
  have hiso_same : ((powerMapDigraph G₁ t).tensorProd (Digraph.diagDigraph G₂)).Iso
      ((powerMapDigraph H₁ t).tensorProd (Digraph.diagDigraph G₂)) :=
    hiso_prod.trans (digraphIsoTensorProd (RelIso.refl _) diagIso)
  exact digraph_iso_of_tensorProd_diag ⟨hiso_same⟩

/-- Case $j = 5$ of Theorem `thm:direct2` (`paper-FQRR-final.tex:378-381`). -/
theorem rel₅_of_prod_coprime {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    (h : Rel₅ (G₁ × G₂) (H₁ × H₂))
    (hc₁ : Fintype.card G₁ = Fintype.card H₁) (hc₂ : Fintype.card G₂ = Fintype.card H₂)
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    Rel₅ G₁ H₁ ∧ Rel₅ G₂ H₂ := by
  have h1 : Rel₅ G₁ H₁ := rel₅_left_of_prod_coprime h hc₁ hc₂ hcop
  have hswap : Rel₅ (G₂ × G₁) (H₂ × H₁) :=
    rel₅_trans (rel₁_imp_rel₅ (rel₁_iff.mpr ⟨MulEquiv.prodComm⟩))
      (rel₅_trans h (rel₁_imp_rel₅ (rel₁_iff.mpr ⟨MulEquiv.prodComm⟩)))
  have h2 : Rel₅ G₂ H₂ := rel₅_left_of_prod_coprime hswap hc₂ hc₁ hcop.symm
  exact ⟨h1, h2⟩

private lemma orderCount_prod_eq_left_of_dvd {A B : Type*} [Group A] [Fintype A]
    [Group B] [Fintype B] (hcop : Nat.Coprime (Fintype.card A) (Fintype.card B))
    {d : ℕ} (hd : d ∣ Fintype.card A) :
    orderCount (A × B) d = orderCount A d := by
  classical
  rw [orderCount_eq_card_filter, orderCount_eq_card_filter]
  have hcopd : Nat.Coprime d (Fintype.card B) := hcop.coprime_dvd_left hd
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.orderOf] at hx ⊢
    have h2 : orderOf x.2 = 1 :=
      Nat.eq_one_of_dvd_coprimes hcopd (hx ▸ Nat.dvd_lcm_right _ _) orderOf_dvd_card
    rwa [h2, Nat.lcm_one_right] at hx
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.orderOf] at hx₁ hx₂
    have h1 : orderOf x₁.2 = 1 :=
      Nat.eq_one_of_dvd_coprimes hcopd (hx₁ ▸ Nat.dvd_lcm_right _ _) orderOf_dvd_card
    have h2 : orderOf x₂.2 = 1 :=
      Nat.eq_one_of_dvd_coprimes hcopd (hx₂ ▸ Nat.dvd_lcm_right _ _) orderOf_dvd_card
    exact Prod.ext heq ((orderOf_eq_one_iff.mp h1).trans (orderOf_eq_one_iff.mp h2).symm)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine ⟨(a, 1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.orderOf, orderOf_one,
      Nat.lcm_one_right, ha]

private lemma rel₆_left_of_prod_coprime {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁]
    [Group G₂] [Fintype G₂] [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    (h : Rel₆ (G₁ × G₂) (H₁ × H₂))
    (hc₁ : Fintype.card G₁ = Fintype.card H₁) (hc₂ : Fintype.card G₂ = Fintype.card H₂)
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    Rel₆ G₁ H₁ := by
  have hcopH : Nat.Coprime (Fintype.card H₁) (Fintype.card H₂) := hc₁ ▸ hc₂ ▸ hcop
  rw [rel₆_iff, orderMultiset_eq_iff_orderCount_eq] at h ⊢
  intro d
  by_cases hd : d ∣ Fintype.card G₁
  · rw [← orderCount_prod_eq_left_of_dvd hcop hd,
      ← orderCount_prod_eq_left_of_dvd hcopH (hc₁ ▸ hd), h d]
  · classical
    rw [orderCount_eq_card_filter, orderCount_eq_card_filter]
    have hG : (Finset.univ.filter (fun g : G₁ ↦ orderOf g = d)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ ho ↦
        hd (ho ▸ orderOf_dvd_card))
    have hH : (Finset.univ.filter (fun x : H₁ ↦ orderOf x = d)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ ho ↦
        (hc₁ ▸ hd) (ho ▸ orderOf_dvd_card))
    rw [hG, hH]

/-- Case $j = 6$ of Theorem `thm:direct2` (`paper-FQRR-final.tex:408-409`). -/
theorem rel₆_of_prod_coprime {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    (h : Rel₆ (G₁ × G₂) (H₁ × H₂))
    (hc₁ : Fintype.card G₁ = Fintype.card H₁) (hc₂ : Fintype.card G₂ = Fintype.card H₂)
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    Rel₆ G₁ H₁ ∧ Rel₆ G₂ H₂ := by
  have h1 : Rel₆ G₁ H₁ := rel₆_left_of_prod_coprime h hc₁ hc₂ hcop
  have hswap : Rel₆ (G₂ × G₁) (H₂ × H₁) :=
    rel₆_trans (rel₁_imp_rel₆ (rel₁_iff.mpr ⟨MulEquiv.prodComm⟩))
      (rel₆_trans h (rel₁_imp_rel₆ (rel₁_iff.mpr ⟨MulEquiv.prodComm⟩)))
  have h2 : Rel₆ G₂ H₂ := rel₆_left_of_prod_coprime hswap hc₂ hc₁ hcop.symm
  exact ⟨h1, h2⟩

end Papers.arxiv_2609_20516
