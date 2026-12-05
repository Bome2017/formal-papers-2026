module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyue Liu, Taihei Oki, Chao Xu, "Proximity
   Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases", arXiv:2610.32798,
   https://arxiv.org/abs/2610.32798v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32798.ExchangeDigraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Light Exchangeable Pairs, Light Exchangeability Graph, and Cost Perturbation

This module formalizes the light-exchangeable-pair digraph and component lemmas and the cost
perturbation theory
(Section 4.3.2) of Siyue Liu, Taihei Oki, and Chao Xu, *Proximity Theorem and FPT Algorithm for
Minimum Group-labeled Matroid Bases* (`arXiv:2610.32798v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_32798.IsExchangeablePair`,
  `Papers.arxiv_2610_32798.IsLightExchangeablePair`,
  `Papers.arxiv_2610_32798.isLightExchangeablePair_of_auxArc_in_scc`: light exchangeable pairs
  along arcs inside a strongly connected component of `D^π(A)`.
- `Papers.arxiv_2610_32798.lightExchangeAdj`,
  `Papers.arxiv_2610_32798.lightExchangeGraph`,
  `Papers.arxiv_2610_32798.IsLightComponent`,
  `Papers.arxiv_2610_32798.isExchangeable_of_isLightComponent_closed`,
  `Papers.arxiv_2610_32798.isExchangeable_biUnion_lightComponents`,
  `Papers.arxiv_2610_32798.IsLightComponent.isExchangeable_left`,
  `Papers.arxiv_2610_32798.IsLightComponent.isExchangeable_right`: the light exchangeability
  graph `G^∘` on `symmDiff A B` and exchangeability of unions of its connected components.
- `Papers.arxiv_2610_32798.HasDistinctBaseCosts`,
  `Papers.arxiv_2610_32798.existsUnique_isMinCostBase`,
  `Papers.arxiv_2610_32798.existsUnique_isMinCostAvoidingBase`,
  `Papers.arxiv_2610_32798.perturbedCost`,
  `Papers.arxiv_2610_32798.perturbedCost_strictMono_of_lt`,
  `Papers.arxiv_2610_32798.setSum_le_of_perturbedCost_le`,
  `Papers.arxiv_2610_32798.perturbedCost_injective_on_subsets`,
  `Papers.arxiv_2610_32798.hasDistinctBaseCosts_perturbedCost`,
  `Papers.arxiv_2610_32798.IsMinCostBase.of_perturbedCost`,
  `Papers.arxiv_2610_32798.IsMinCostAvoidingBase.of_perturbedCost`: tie-breaking real cost
  perturbation ensuring unique minimum-cost bases and unique minimum-cost `F`-avoiding bases.

## Source correspondence

In `main.tex` (Section 4.3, lines 1158–1168 and 1238–1296):

- Light exchangeable pairs and Lemma 20 (`\label{lem:fpt-low-arcs}`, lines 1238–1273):
  `IsExchangeablePair`, `IsLightExchangeablePair`, `isLightExchangeablePair_of_auxArc_in_scc`.
- Light exchangeability graph `G^∘` and Lemma 21 (`\label{lem:fpt-components}`, lines 1246,
  1282–1295): `lightExchangeAdj`, `lightExchangeGraph`, `IsLightComponent`,
  `isExchangeable_of_isLightComponent_closed`, `isExchangeable_biUnion_lightComponents`,
  `IsLightComponent.isExchangeable_left`, `IsLightComponent.isExchangeable_right`.
- Cost perturbation (Section 4.3.2, lines 1158–1167): `HasDistinctBaseCosts`,
  `existsUnique_isMinCostBase`, `existsUnique_isMinCostAvoidingBase`, `perturbedCost`,
  `perturbedCost_strictMono_of_lt`, `setSum_le_of_perturbedCost_le`,
  `perturbedCost_injective_on_subsets`, `hasDistinctBaseCosts_perturbedCost`,
  `IsMinCostBase.of_perturbedCost`, `IsMinCostAvoidingBase.of_perturbedCost`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function Matroid

namespace Papers.arxiv_2610_32798

/-! ### 1. Light Exchangeable Pairs -/

/-- A pair `(x, y)` is an *exchangeable pair* for a base `A` of `M` if `x ∈ A`, `y ∈ M.E \ A`,
and `insert y (A \ {x})` is a base of `M`. -/
def IsExchangeablePair {α : Type*} (M : Matroid α) (A : Set α) (x y : α) : Prop :=
  x ∈ A ∧ y ∈ M.E \ A ∧ M.IsBase (insert y (A \ {x}))

/-- Unfolded definition of `IsExchangeablePair`. -/
theorem isExchangeablePair_def {α : Type*} (M : Matroid α) (A : Set α) (x y : α) :
    IsExchangeablePair M A x y ↔ x ∈ A ∧ y ∈ M.E \ A ∧ M.IsBase (insert y (A \ {x})) := Iff.rfl

/-- Simp/grind characterization of `IsExchangeablePair`. -/
@[simp, grind =] theorem isExchangeablePair_iff {α : Type*} {M : Matroid α} {A : Set α}
    {x y : α} :
    IsExchangeablePair M A x y ↔ x ∈ A ∧ y ∈ M.E \ A ∧ M.IsBase (insert y (A \ {x})) := Iff.rfl

/-- A pair `(x, y)` is a *light exchangeable pair* for `A` with respect to cost `c : α → ℝ` and
slack threshold `Δ : ℝ` if `(x, y)` is an exchangeable pair for `A` and `c y - c x ≤ Δ`. -/
def IsLightExchangeablePair {α : Type*} (M : Matroid α) (c : α → ℝ) (Δ : ℝ) (A : Set α)
    (x y : α) : Prop :=
  IsExchangeablePair M A x y ∧ c y - c x ≤ Δ

/-- Unfolded definition of `IsLightExchangeablePair`. -/
theorem isLightExchangeablePair_def {α : Type*} (M : Matroid α) (c : α → ℝ) (Δ : ℝ)
    (A : Set α) (x y : α) :
    IsLightExchangeablePair M c Δ A x y ↔
      IsExchangeablePair M A x y ∧ c y - c x ≤ Δ := Iff.rfl

/-- Simp/grind characterization of `IsLightExchangeablePair`. -/
@[simp, grind =] theorem isLightExchangeablePair_iff {α : Type*} {M : Matroid α} {c : α → ℝ}
    {Δ : ℝ} {A : Set α} {x y : α} :
    IsLightExchangeablePair M c Δ A x y ↔
      IsExchangeablePair M A x y ∧ c y - c x ≤ Δ := Iff.rfl

private lemma exists_nodup_isChain_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ l : List α, l.Nodup ∧
      (∃ hl : l ≠ [], List.IsChain r l ∧ l.head hl = a ∧ l.getLast hl = b) := by
  classical
  obtain ⟨l₀, hl₀ne, hl₀c, hl₀h, hl₀l⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
  suffices hrec : ∀ n : ℕ, ∀ l : List α, l.length ≤ n → (hl : l ≠ []) → List.IsChain r l →
      l.head hl = a → l.getLast hl = b →
      ∃ l' : List α, l'.Nodup ∧
        (∃ hl' : l' ≠ [], List.IsChain r l' ∧ l'.head hl' = a ∧ l'.getLast hl' = b) from
    hrec l₀.length l₀ le_rfl hl₀ne hl₀c hl₀h hl₀l
  intro n
  induction n with
  | zero =>
    intro l hl hne _ _ _
    cases l with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l hlen hne hc hh hl
    by_cases hnd : l.Nodup
    · exact ⟨l, hnd, hne, hc, hh, hl⟩
    · have hex_dup : ∃ (x : α) (p₁ p₂ p₃ : List α), l = p₁ ++ x :: p₂ ++ x :: p₃ := by
        clear hlen hne hc hh hl ih
        induction l with
        | nil => simp at hnd
        | cons x t ih_l =>
          rw [List.nodup_cons] at hnd
          by_cases hx : x ∈ t
          · obtain ⟨p₂, p₃, rfl⟩ := List.append_of_mem hx
            exact ⟨x, [], p₂, p₃, by simp⟩
          · have htnd : ¬ t.Nodup := fun h ↦ hnd ⟨hx, h⟩
            obtain ⟨y, p₁, p₂, p₃, rfl⟩ := ih_l htnd
            exact ⟨y, x :: p₁, p₂, p₃, by simp [List.append_assoc]⟩
      obtain ⟨x, p₁, p₂, p₃, rfl⟩ := hex_dup
      let l' : List α := p₁ ++ x :: p₃
      have hlen' : l'.length ≤ n := by
        simp only [l', List.length_append, List.length_cons] at hlen ⊢; omega
      have hne' : l' ≠ [] := by simp [l']
      have hc_assoc : List.IsChain r (p₁ ++ (x :: p₂ ++ x :: p₃)) := by
        simpa [List.append_assoc] using hc
      have hc₁ : List.IsChain r p₁ := hc_assoc.left_of_append
      have hc₂ : List.IsChain r (x :: p₃) := by
        have hmid : List.IsChain r ((x :: p₂) ++ x :: p₃) := by
          simpa [List.cons_append] using hc_assoc.right_of_append
        exact hmid.right_of_append
      have hc' : List.IsChain r l' := by
        refine hc₁.append hc₂ fun z hz y hy ↦ ?_
        have hp₁ne : p₁ ≠ [] := fun h ↦ by simp [h] at hz
        have hrel := hc_assoc.rel_getLast_head_of_append hp₁ne (List.cons_ne_nil _ _)
        have hz_eq : z = p₁.getLast hp₁ne := by
          rw [List.getLast?_eq_some_getLast hp₁ne] at hz
          exact (Option.some.inj hz).symm
        have hy_eq : y = x := by
          simp only [List.head?_cons] at hy
          exact (Option.some.inj hy).symm
        rw [hz_eq, hy_eq]
        simpa [List.head_cons] using hrel
      have hh' : l'.head hne' = a := by
        cases p₁ with
        | nil => simpa [l'] using hh
        | cons u t => simpa [l'] using hh
      have hl' : l'.getLast hne' = b := by
        have hright : ((x :: p₂) ++ x :: p₃).getLast
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) =
            (x :: p₃).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        have houter : (p₁ ++ (x :: p₂ ++ x :: p₃)).getLast
            (List.append_ne_nil_of_right_ne_nil p₁ (List.cons_ne_nil _ _)) =
            ((x :: p₂) ++ x :: p₃).getLast
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) :=
          List.getLast_append_of_ne_nil _
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        have h2 : l'.getLast hne' = (x :: p₃).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [h2, ← hright, ← houter, ← hl]
        congr 1; simp [List.append_assoc]
      exact ih l' hlen' hne' hc' hh' hl'

private lemma single_exchange_cost_nonneg {α : Type*} {M : Matroid α} [M.Finite]
    {c : α → ℝ} {A : Set α} (hA : IsMinCostBase M c A) {x y : α}
    (hx : x ∈ A) (hy : y ∉ A) (hbase : M.IsBase (insert y (A \ {x}))) :
    0 ≤ c y - c x := by
  have hle : setSum c A ≤ setSum c (insert y (A \ {x})) := hA.2 _ hbase
  rw [setSum_insert_sdiff_singleton c hA.1.finite hx hy] at hle
  linarith

private lemma chain_cycle_sum_eq {α : Type*} (c : α → ℝ) (π : α → α) :
    ∀ (l : List (α × α)) (hl : l ≠ []), (∀ e ∈ l, e.2 = π e.1) →
      (List.zipWith (fun a b ↦ c a.2 - c b.1) l (l.tail ++ [l.head hl])).sum =
        (l.map (fun e ↦ c (π e.1) - c e.1)).sum := by
  have hshift : ∀ (l : List (α × α)), l ≠ [] → ∀ (x₀ : α × α),
      (List.zipWith (fun a b ↦ c a.2 - c b.1) l (l.tail ++ [x₀])).sum + c x₀.1 =
        (l.map (fun e ↦ c e.2)).sum - (l.tail.map (fun e ↦ c e.1)).sum := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _ x₀
      cases t with
      | nil => simp
      | cons b s =>
        have ihb := ih (List.cons_ne_nil b s) x₀
        simp only [List.tail_cons, List.cons_append, List.zipWith_cons_cons, List.sum_cons,
          List.map_cons] at ihb ⊢
        linarith
  intro l hl hπ
  have h1 := hshift l hl (l.head hl)
  have hhead : l = l.head hl :: l.tail := (List.cons_head_tail hl).symm
  have hsum1 : (l.map (fun e ↦ c e.1)).sum =
      c (l.head hl).1 + (l.tail.map (fun e ↦ c e.1)).sum := by
    conv_lhs => rw [hhead, List.map_cons, List.sum_cons]
  have hsum2 : ∀ (m : List (α × α)), (m.map (fun e ↦ c e.2 - c e.1)).sum =
      (m.map (fun e ↦ c e.2)).sum - (m.map (fun e ↦ c e.1)).sum := by
    intro m
    induction m with
    | nil => simp
    | cons a t ih_m => simp only [List.map_cons, List.sum_cons]; rw [ih_m]; ring
  have hmap_eq : l.map (fun e ↦ c (π e.1) - c e.1) = l.map (fun e ↦ c e.2 - c e.1) :=
    List.map_congr_left fun e he ↦ by rw [hπ e he]
  rw [hmap_eq, hsum2 l, hsum1]
  linarith

private lemma list_single_le_sum {l : List ℝ} (hnn : ∀ r ∈ l, 0 ≤ r) {x : ℝ} (hx : x ∈ l) :
    x ≤ l.sum := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    have ht_nn : ∀ r ∈ t, 0 ≤ r := fun r hr ↦ hnn r (List.mem_cons_of_mem _ hr)
    have ht_sum : 0 ≤ t.sum := by
      clear ih hx hnn
      induction t with
      | nil => simp
      | cons b s ih_t =>
        have hb := ht_nn b List.mem_cons_self
        have hs := ih_t (fun r hr ↦ ht_nn r (List.mem_cons_of_mem _ hr))
        simp only [List.sum_cons]; linarith
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp only [List.sum_cons]; linarith
    · have ha : 0 ≤ a := hnn a List.mem_cons_self
      have hle := ih ht_nn hxt
      simp only [List.sum_cons]; linarith

/-- **Light exchangeable pairs inside SCCs of `D^π(A)`**: if `A` is a minimum-cost base of a finite
matroid `M`, `Z ⊆ M.E`, `π` is a bijection from `Z ∩ A` onto `Z \ A` with `c x ≤ c (π x)` for all
`x ∈ Z ∩ A` and `setSum c (Z \ A) - setSum c (Z ∩ A) ≤ Δ`, then every arc `auxArc M A Z π e e'`
inside a strongly connected component `Q` yields a light exchangeable pair
`IsLightExchangeablePair M c Δ A e'.1 e.2`. -/
theorem isLightExchangeablePair_of_auxArc_in_scc {α : Type*} {M : Matroid α} [M.Finite]
    {c : α → ℝ} {Δ : ℝ} {A Z : Set α} {π : α → α} {Q : Set (α × α)} {e e' : α × α}
    (hA : IsMinCostBase M c A) (hZ_ground : Z ⊆ M.E)
    (hπ : Set.BijOn π (Z ∩ A) (Z \ A))
    (hnonneg : ∀ x ∈ Z ∩ A, c x ≤ c (π x))
    (hsum : setSum c (Z \ A) - setSum c (Z ∩ A) ≤ Δ)
    (hQ : IsAuxSCC M A Z π Q) (heQ : e ∈ Q) (he'Q : e' ∈ Q)
    (harc : auxArc M A Z π e e') :
    IsLightExchangeablePair M c Δ A e'.1 e.2 := by
  classical
  have hmut := hQ.mutuallyReachable he'Q heQ
  obtain ⟨l, hl_nodup, hl_ne, hl_chain, hl_head, hl_last⟩ :=
    exists_nodup_isChain_of_reflTransGen hmut.1.2.2
  have hl_mem_P : ∀ v ∈ l, v ∈ pairSet A Z π := by
    have hchain_mem : ∀ (m : List (α × α)) (hm : m ≠ []), List.IsChain (auxArc M A Z π) m →
        m.head hm ∈ pairSet A Z π → ∀ z ∈ m, z ∈ pairSet A Z π := by
      intro m
      induction m with
      | nil => intro hm; exact absurd rfl hm
      | cons u t ih =>
        intro _ hcm hu z hz
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact hu
        · cases t with
          | nil => contradiction
          | cons v s =>
            rw [List.isChain_cons_cons] at hcm
            exact ih (List.cons_ne_nil v s) hcm.2 hcm.1.2.1 z hzt
    exact hchain_mem l hl_ne hl_chain (hl_head ▸ harc.2.1)
  have hl_π : ∀ v ∈ l, v.2 = π v.1 := fun v hv ↦ by
    obtain ⟨x, _, rfl⟩ := hl_mem_P v hv; rfl
  have hl_sub : ∀ v ∈ l, v.1 ∈ Z ∩ A := fun v hv ↦ by
    obtain ⟨x, hx, rfl⟩ := hl_mem_P v hv; exact hx
  have hpair_nonneg : ∀ a b : α × α, auxArc M A Z π a b → 0 ≤ c a.2 - c b.1 := by
    intro a b hab
    obtain ⟨xa, hxa, rfl⟩ := hab.1
    obtain ⟨xb, hxb, rfl⟩ := hab.2.1
    exact single_exchange_cost_nonneg hA hxb.2 (hπ.mapsTo hxa).2 hab.2.2.2
  have hzip_step : ∀ (m : List (α × α)) (hm : m ≠ []) (f₀ : α × α),
      List.IsChain (auxArc M A Z π) m → auxArc M A Z π (m.getLast hm) f₀ →
      (∀ r ∈ List.zipWith (fun a b ↦ c a.2 - c b.1) m (m.tail ++ [f₀]), 0 ≤ r) ∧
        c (m.getLast hm).2 - c f₀.1 ∈
          List.zipWith (fun a b ↦ c a.2 - c b.1) m (m.tail ++ [f₀]) := by
    intro m
    induction m with
    | nil => intro hm; exact absurd rfl hm
    | cons u t ih =>
      intro hm f₀ hcm hlast
      cases t with
      | nil =>
        simp only [List.getLast_singleton] at hlast ⊢
        refine ⟨fun r hr ↦ ?_, by simp⟩
        rw [show r = c u.2 - c f₀.1 from by simpa using hr]
        exact hpair_nonneg u f₀ hlast
      | cons v s =>
        rw [List.isChain_cons_cons] at hcm
        have hlt_last : auxArc M A Z π ((v :: s).getLast (List.cons_ne_nil v s)) f₀ := by
          simpa using hlast
        obtain ⟨ih_nn, ih_mem⟩ := ih (List.cons_ne_nil v s) f₀ hcm.2 hlt_last
        simp only [List.tail_cons, List.cons_append, List.zipWith_cons_cons, List.mem_cons]
        refine ⟨fun r hr ↦ hr.elim (fun h ↦ h ▸ hpair_nonneg u v hcm.1) (ih_nn r), Or.inr ?_⟩
        simpa using ih_mem
  have hlast_arc : auxArc M A Z π (l.getLast hl_ne) (l.head hl_ne) := by
    rw [hl_last, hl_head]; exact harc
  obtain ⟨hzip_nonneg, hclose_mem⟩ := hzip_step l hl_ne (l.head hl_ne) hl_chain hlast_arc
  have hclose_mem' : c e.2 - c e'.1 ∈
      List.zipWith (fun a b ↦ c a.2 - c b.1) l (l.tail ++ [l.head hl_ne]) := by
    simpa [hl_last, hl_head] using hclose_mem
  have hclose_le_sum : c e.2 - c e'.1 ≤
      (List.zipWith (fun a b ↦ c a.2 - c b.1) l (l.tail ++ [l.head hl_ne])).sum :=
    list_single_le_sum hzip_nonneg hclose_mem'
  have hfst_nodup : (l.map Prod.fst).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb heq ↦ ?_) hl_nodup
    obtain ⟨xa, _, rfl⟩ := hl_mem_P a ha
    obtain ⟨xb, _, rfl⟩ := hl_mem_P b hb
    have hx : xa = xb := heq
    subst hx; rfl
  have hmap_le : (l.map (fun v ↦ c (π v.1) - c v.1)).sum ≤
      setSum (fun x ↦ c (π x) - c x) (Z ∩ A) := by
    have hZA_fin : (Z ∩ A).Finite := hA.1.finite.inter_of_right Z
    rw [setSum_eq_sum_toFinset _ hZA_fin]
    have hmap_eq : (l.map (fun v ↦ c (π v.1) - c v.1)).sum =
        ∑ x ∈ (l.map Prod.fst).toFinset, (c (π x) - c x) := by
      have hcomp : l.map (fun v ↦ c (π v.1) - c v.1) =
          (l.map Prod.fst).map (fun x ↦ c (π x) - c x) := by simp [List.map_map, Function.comp_def]
      rw [hcomp, ← List.sum_toFinset _ hfst_nodup]
    rw [hmap_eq]
    have hsub_fin : (l.map Prod.fst).toFinset ⊆ hZA_fin.toFinset := fun x hx ↦ by
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact hZA_fin.mem_toFinset.mpr (hl_sub v hv)
    let s₀ : Finset α := hZA_fin.toFinset \ (l.map Prod.fst).toFinset
    have hdisj_s : Disjoint (l.map Prod.fst).toFinset s₀ := disjoint_sdiff_self_right
    have hunion_s : (l.map Prod.fst).toFinset ∪ s₀ = hZA_fin.toFinset :=
      Finset.union_sdiff_of_subset hsub_fin
    have hsplit : ∑ x ∈ hZA_fin.toFinset, (c (π x) - c x) =
        ∑ x ∈ (l.map Prod.fst).toFinset, (c (π x) - c x) + ∑ x ∈ s₀, (c (π x) - c x) := by
      rw [← hunion_s, Finset.sum_union hdisj_s]
    have hs₀_nn : 0 ≤ ∑ x ∈ s₀, (c (π x) - c x) :=
      Finset.sum_nonneg fun x hx ↦ sub_nonneg.mpr
        (hnonneg x (hZA_fin.mem_toFinset.mp (Finset.sdiff_subset hx)))
    linarith
  have hsum_eq : setSum (fun x ↦ c (π x) - c x) (Z ∩ A) =
      setSum c (Z \ A) - setSum c (Z ∩ A) := by
    have hZA_fin : (Z ∩ A).Finite := hA.1.finite.inter_of_right Z
    have hdiff_eq : setSum c (Z \ A) = setSum (fun x ↦ c (π x)) (Z ∩ A) := by
      rw [← hπ.image_eq, setSum_image c hπ.injOn]
    rw [hdiff_eq]
    have hadd := setSum_add_distrib (fun x ↦ c (π x) - c x) c hZA_fin
    have hcongr : setSum (fun x ↦ (c (π x) - c x) + c x) (Z ∩ A) =
        setSum (fun x ↦ c (π x)) (Z ∩ A) :=
      setSum_congr rfl fun x _ ↦ sub_add_cancel (c (π x)) (c x)
    linarith
  have he_ex : IsExchangeablePair M A e'.1 e.2 := by
    obtain ⟨xa, hxa, rfl⟩ := harc.1
    obtain ⟨xb, hxb, rfl⟩ := harc.2.1
    exact ⟨hxb.2, ⟨hZ_ground (hπ.mapsTo hxa).1, (hπ.mapsTo hxa).2⟩, harc.2.2.2⟩
  refine ⟨he_ex, ?_⟩
  rw [chain_cycle_sum_eq c π l hl_ne hl_π] at hclose_le_sum
  linarith

/-! ### 2. Light Exchangeability Graph and Component Exchangeability -/

/-- Symmetric adjacency relation of the light exchangeability graph `G^∘ = G^∘(A)[symmDiff A B]`
with slack threshold `Δ : ℝ`. -/
def lightExchangeAdj {α : Type*} (M : Matroid α) (c : α → ℝ) (Δ : ℝ) (A B : Set α)
    (u v : α) : Prop :=
  u ∈ symmDiff A B ∧ v ∈ symmDiff A B ∧
    (IsLightExchangeablePair M c Δ A u v ∨ IsLightExchangeablePair M c Δ A v u)

/-- Unfolded definition of `lightExchangeAdj`. -/
theorem lightExchangeAdj_def {α : Type*} (M : Matroid α) (c : α → ℝ) (Δ : ℝ) (A B : Set α)
    (u v : α) :
    lightExchangeAdj M c Δ A B u v ↔
      u ∈ symmDiff A B ∧ v ∈ symmDiff A B ∧
        (IsLightExchangeablePair M c Δ A u v ∨ IsLightExchangeablePair M c Δ A v u) := Iff.rfl

/-- Simp/grind characterization of `lightExchangeAdj`. -/
@[simp, grind =] theorem lightExchangeAdj_iff {α : Type*} {M : Matroid α} {c : α → ℝ} {Δ : ℝ}
    {A B : Set α} {u v : α} :
    lightExchangeAdj M c Δ A B u v ↔
      u ∈ symmDiff A B ∧ v ∈ symmDiff A B ∧
        (IsLightExchangeablePair M c Δ A u v ∨ IsLightExchangeablePair M c Δ A v u) := Iff.rfl

/-- The light exchangeability graph `G^∘ = G^∘(A)[symmDiff A B]` as a `SimpleGraph` on the
subtype `↑(symmDiff A B)` with slack threshold `Δ : ℝ`. -/
def lightExchangeGraph {α : Type*} (M : Matroid α) (c : α → ℝ) (Δ : ℝ) (A B : Set α) :
    SimpleGraph ↑(symmDiff A B) where
  Adj u v := IsLightExchangeablePair M c Δ A u.1 v.1 ∨ IsLightExchangeablePair M c Δ A v.1 u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h₁ ↦ h₁.1.2.1.2 h₁.1.1) (fun h₂ ↦ h₂.1.2.1.2 h₂.1.1)⟩

/-- Unfolded adjacency relation of `lightExchangeGraph`. -/
theorem lightExchangeGraph_adj_def {α : Type*} (M : Matroid α) (c : α → ℝ) (Δ : ℝ)
    (A B : Set α) (u v : ↑(symmDiff A B)) :
    (lightExchangeGraph M c Δ A B).Adj u v ↔
      IsLightExchangeablePair M c Δ A u.1 v.1 ∨ IsLightExchangeablePair M c Δ A v.1 u.1 := Iff.rfl

/-- Simp/grind characterization of adjacency in `lightExchangeGraph`. -/
@[simp, grind =] theorem lightExchangeGraph_adj_iff {α : Type*} {M : Matroid α} {c : α → ℝ}
    {Δ : ℝ} {A B : Set α} {u v : ↑(symmDiff A B)} :
    (lightExchangeGraph M c Δ A B).Adj u v ↔
      IsLightExchangeablePair M c Δ A u.1 v.1 ∨ IsLightExchangeablePair M c Δ A v.1 u.1 := Iff.rfl

/-- Connected component `Z_k` of the light exchangeability graph `G^∘` with threshold
`Δ = setSum c B - setSum c A`, viewed as a subset of `α`. -/
def IsLightComponent {α : Type*} (M : Matroid α) (c : α → ℝ) (A B Z_k : Set α) : Prop :=
  ∃ u : ↑(symmDiff A B),
    Z_k = Subtype.val ''
      {v : ↑(symmDiff A B) | (lightExchangeGraph M c (setSum c B - setSum c A) A B).Reachable u v}

/-- Unfolded definition of `IsLightComponent`. -/
theorem isLightComponent_def {α : Type*} (M : Matroid α) (c : α → ℝ) (A B Z_k : Set α) :
    IsLightComponent M c A B Z_k ↔
      ∃ u : ↑(symmDiff A B),
        Z_k = Subtype.val ''
          {v : ↑(symmDiff A B) |
            (lightExchangeGraph M c (setSum c B - setSum c A) A B).Reachable u v} :=
  Iff.rfl

/-- Every light component `Z_k` of `G^∘` is nonempty. -/
theorem IsLightComponent.nonempty {α : Type*} {M : Matroid α} {c : α → ℝ} {A B Z_k : Set α}
    (hZ : IsLightComponent M c A B Z_k) : Z_k.Nonempty := by
  obtain ⟨u, rfl⟩ := hZ
  exact ⟨u.1, u, SimpleGraph.Reachable.refl u, rfl⟩

/-- Every light component `Z_k` of `G^∘` is a subset of `symmDiff A B`. -/
theorem IsLightComponent.subset_symmDiff {α : Type*} {M : Matroid α} {c : α → ℝ}
    {A B Z_k : Set α} (hZ : IsLightComponent M c A B Z_k) : Z_k ⊆ symmDiff A B := by
  obtain ⟨u, rfl⟩ := hZ
  rintro _ ⟨v, _, rfl⟩
  exact v.2

/-- Two light components of `G^∘` are either equal or disjoint. -/
theorem isLightComponent_eq_or_disjoint {α : Type*} {M : Matroid α} {c : α → ℝ}
    {A B Z₁ Z₂ : Set α} (h₁ : IsLightComponent M c A B Z₁)
    (h₂ : IsLightComponent M c A B Z₂) : Z₁ = Z₂ ∨ Disjoint Z₁ Z₂ := by
  obtain ⟨u₁, rfl⟩ := h₁
  obtain ⟨u₂, rfl⟩ := h₂
  by_cases hdj : Disjoint
      (Subtype.val '' {v | (lightExchangeGraph M c (setSum c B - setSum c A) A B).Reachable u₁ v})
      (Subtype.val '' {v | (lightExchangeGraph M c (setSum c B - setSum c A) A B).Reachable u₂ v})
  · exact Or.inr hdj
  · obtain ⟨z, ⟨v₁, hv₁, hz₁⟩, ⟨v₂, hv₂, hz₂⟩⟩ := not_disjoint_iff.mp hdj
    have hv : v₁ = v₂ := Subtype.ext (hz₁.trans hz₂.symm)
    subst hv
    have hu : (lightExchangeGraph M c (setSum c B - setSum c A) A B).Reachable u₁ u₂ :=
      hv₁.trans hv₂.symm
    left
    ext w
    simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨v, hu.symm.trans hv, hvw⟩,
      fun ⟨v, hv, hvw⟩ ↦ ⟨v, hu.trans hv, hvw⟩⟩

/-- Every element of `symmDiff A B` belongs to a light component of `G^∘`. -/
theorem exists_isLightComponent_mem {α : Type*} {M : Matroid α} {c : α → ℝ} {A B : Set α}
    {u : α} (hu : u ∈ symmDiff A B) :
    ∃ Z_k, IsLightComponent M c A B Z_k ∧ u ∈ Z_k :=
  ⟨Subtype.val ''
      {v : ↑(symmDiff A B) |
        (lightExchangeGraph M c (setSum c B - setSum c A) A B).Reachable ⟨u, hu⟩ v},
    ⟨⟨u, hu⟩, rfl⟩, ⟨u, hu⟩, SimpleGraph.Reachable.refl _, rfl⟩

/-- The union of all light components of `G^∘` covers `symmDiff A B`. -/
theorem sUnion_isLightComponent_eq {α : Type*} {M : Matroid α} {c : α → ℝ} {A B : Set α} :
    ⋃₀ {Z_k | IsLightComponent M c A B Z_k} = symmDiff A B := by
  ext u
  refine ⟨fun ⟨Z_k, hZ_k, hu⟩ ↦ hZ_k.subset_symmDiff hu, fun hu ↦ ?_⟩
  obtain ⟨Z_k, hZ_k, huZ⟩ := exists_isLightComponent_mem (M := M) (c := c) hu
  exact ⟨Z_k, hZ_k, huZ⟩

/-- **Component exchangeability (closed-subset form)**: if `A` is a minimum-cost base of a finite
matroid `M`, `B` is any base of `M`, and `W ⊆ symmDiff A B` is a union of connected components of
`G^∘`, then `W` is exchangeable for `A`. -/
theorem isExchangeable_of_isLightComponent_closed {α : Type*} {M : Matroid α} [M.Finite]
    {c : α → ℝ} {A B W : Set α} (hA : IsMinCostBase M c A) (hB : M.IsBase B)
    (hW_sub : W ⊆ symmDiff A B)
    (hW_closed : ∀ u ∈ W, ∀ hu : u ∈ symmDiff A B, ∀ v : ↑(symmDiff A B),
      (lightExchangeGraph M c (setSum c B - setSum c A) A B).Reachable ⟨u, hu⟩ v → v.1 ∈ W) :
    IsExchangeable M A W := by
  classical
  let Z : Set α := symmDiff A B
  let Δ : ℝ := setSum c B - setSum c A
  have hZ_A : Z ∩ A = A \ B := by
    ext x; simp only [Z, symmDiff_def, mem_inter_iff, mem_union, mem_sdiff]; tauto
  have hZ_sdiff : Z \ A = B \ A := by
    ext x; simp only [Z, symmDiff_def, mem_sdiff, mem_union]; tauto
  obtain ⟨π₀, hπ₀⟩ := exists_perfect_matching_exchange hA.1 hB
  let π : α → α := fun x ↦ if hx : x ∈ A \ B then (π₀ ⟨x, hx⟩).1 else x
  have hπ : Set.BijOn π (Z ∩ A) (Z \ A) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ A \ B := hZ_A.subset hx
      dsimp [π]
      rw [dite_eq_left hx']
      exact hZ_sdiff.symm.subset (π₀ ⟨x, hx'⟩).2
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ A \ B := hZ_A.subset hx₁
      have hx₂' : x₂ ∈ A \ B := hZ_A.subset hx₂
      dsimp [π] at heq
      rw [dite_eq_left hx₁', dite_eq_left hx₂'] at heq
      exact Subtype.mk.inj (π₀.injective (Subtype.ext heq))
    · intro y hy
      let x := π₀.symm ⟨y, hZ_sdiff ▸ hy⟩
      have hx_mem : x.1 ∈ Z ∩ A := hZ_A.symm ▸ x.2
      refine ⟨x.1, hx_mem, ?_⟩
      dsimp [π]
      rw [dite_eq_left x.2]
      simp [x]
  have hπ_base : ∀ x ∈ Z ∩ A, M.IsBase (insert (π x) (A \ {x})) := fun x hx ↦ by
    have hx' : x ∈ A \ B := hZ_A ▸ hx
    dsimp [π]
    rw [dite_eq_left hx']
    exact hπ₀ ⟨x, hx'⟩
  have hnonneg : ∀ x ∈ Z ∩ A, c x ≤ c (π x) := fun x hx ↦ by
    have hge := single_exchange_cost_nonneg hA hx.2 (hπ.mapsTo hx).2 (hπ_base x hx)
    linarith
  have hZ_ground : Z ⊆ M.E := (isExchangeable_symmDiff_self (A := A) hB).subset_ground hA.1
  have hsum_eq : setSum c (Z \ A) - setSum c (Z ∩ A) = Δ := by
    rw [hZ_sdiff, hZ_A]
    have hA_fin : A.Finite := hA.1.finite
    have hB_fin : B.Finite := hB.finite
    have hsA := setSum_sdiff c hA_fin (inter_subset_left : A ∩ B ⊆ A)
    have hsB := setSum_sdiff c hB_fin (inter_subset_right : A ∩ B ⊆ B)
    have heqA : A \ (A ∩ B) = A \ B := by ext z; simp only [mem_sdiff, mem_inter_iff]; tauto
    have heqB : B \ (A ∩ B) = B \ A := by ext z; simp only [mem_sdiff, mem_inter_iff]; tauto
    rw [heqA] at hsA
    rw [heqB] at hsB
    dsimp [Δ]
    linarith
  have hlight_pair : ∀ x ∈ Z ∩ A, IsLightExchangeablePair M c Δ A x (π x) := fun x hx ↦ by
    have hle_sum : c (π x) - c x ≤ setSum (fun u ↦ c (π u) - c u) (Z ∩ A) := by
      have hZA_fin : (Z ∩ A).Finite := hA.1.finite.inter_of_right Z
      rw [setSum_eq_sum_toFinset _ hZA_fin]
      exact Finset.single_le_sum
        (fun u hu ↦ sub_nonneg.mpr (hnonneg u (hZA_fin.mem_toFinset.mp hu)))
        (hZA_fin.mem_toFinset.mpr hx)
    have hsum_diff : setSum (fun u ↦ c (π u) - c u) (Z ∩ A) = Δ := by
      have hZA_fin : (Z ∩ A).Finite := hA.1.finite.inter_of_right Z
      have hdiff_eq : setSum c (Z \ A) = setSum (fun u ↦ c (π u)) (Z ∩ A) := by
        rw [← hπ.image_eq, setSum_image c hπ.injOn]
      have hadd := setSum_add_distrib (fun u ↦ c (π u) - c u) c hZA_fin
      have hcongr : setSum (fun u ↦ (c (π u) - c u) + c u) (Z ∩ A) =
          setSum (fun u ↦ c (π u)) (Z ∩ A) :=
        setSum_congr rfl fun u _ ↦ sub_add_cancel (c (π u)) (c u)
      linarith
    exact ⟨⟨hx.2, ⟨hZ_ground (hπ.mapsTo hx).1, (hπ.mapsTo hx).2⟩, hπ_base x hx⟩,
      hle_sum.trans_eq hsum_diff⟩
  have hSCC_reach : ∀ Q, IsAuxSCC M A Z π Q → ∀ e₁ ∈ Q, ∀ e₂ ∈ Q,
      ∀ h₁ : e₁.1 ∈ Z, ∀ h₂ : e₂.1 ∈ Z,
        (lightExchangeGraph M c Δ A B).Reachable ⟨e₁.1, h₁⟩ ⟨e₂.1, h₂⟩ := by
    intro Q hQ e₁ he₁ e₂ he₂ h₁ h₂
    have hmut := hQ.mutuallyReachable he₁ he₂
    have hstep : ∀ {a b : α × α}, Relation.ReflTransGen (auxArc M A Z π) a b →
        a ∈ Q → b ∈ Q →
        ∀ ha : a.1 ∈ Z, ∀ hb : b.1 ∈ Z,
          (lightExchangeGraph M c Δ A B).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro _ _ ha hb; exact SimpleGraph.Reachable.refl _
      | @tail b c_e hab hbc ih =>
        intro haQ hcQ haZ hcZ
        have hbQ : b ∈ Q := hQ.mem_of_mutuallyReachable haQ
          ⟨⟨hQ.subset_pairSet haQ, hbc.1, hab⟩,
            (AuxReachable.single hbc).trans (hQ.mutuallyReachable hcQ haQ).1⟩
        obtain ⟨xb, hxb, hbeq⟩ := hbc.1
        have hbZ : b.1 ∈ Z := hbeq ▸ hxb.1
        have hih := ih haQ hbQ haZ hbZ
        have hlight := isLightExchangeablePair_of_auxArc_in_scc hA hZ_ground hπ hnonneg
          (le_of_eq hsum_eq) hQ hbQ hcQ hbc
        have hb_snd_Z : b.2 ∈ Z := hbeq ▸ (hπ.mapsTo hxb).1
        have hadj₁ : (lightExchangeGraph M c Δ A B).Adj ⟨b.1, hbZ⟩ ⟨b.2, hb_snd_Z⟩ := by
          left
          change IsLightExchangeablePair M c Δ A b.1 b.2
          rw [hbeq]
          exact hlight_pair xb hxb
        have hadj₂ : (lightExchangeGraph M c Δ A B).Adj ⟨b.2, hb_snd_Z⟩ ⟨c_e.1, hcZ⟩ := by
          right
          exact hlight
        exact hih.trans (hadj₁.reachable.trans hadj₂.reachable)
    exact hstep hmut.1.2.2 he₁ he₂ h₁ h₂
  have hQ_sub_or_disj : ∀ Q, IsAuxSCC M A Z π Q →
      pairSupport Q ⊆ W ∨ Disjoint (pairSupport Q) W := by
    intro Q hQ
    by_cases hne : (pairSupport Q ∩ W).Nonempty
    · left
      obtain ⟨w₀, hw₀Q, hw₀W⟩ := hne
      have hw₀Z : w₀ ∈ Z := hW_sub hw₀W
      obtain ⟨e₀, he₀Q, he₀_w⟩ : ∃ e₀ ∈ Q, e₀.1 = w₀ ∨ e₀.2 = w₀ := by
        rcases hw₀Q with ⟨e₀, he₀Q, rfl⟩ | ⟨e₀, he₀Q, rfl⟩
        · exact ⟨e₀, he₀Q, Or.inl rfl⟩
        · exact ⟨e₀, he₀Q, Or.inr rfl⟩
      have he₀_sub : ∀ h0 : e₀.1 ∈ Z, e₀.1 ∈ W := fun h0 ↦ by
        rcases he₀_w with rfl | rfl
        · exact hw₀W
        · obtain ⟨x₀, hx₀, hx₀eq⟩ := hQ.subset_pairSet he₀Q
          have hadj : (lightExchangeGraph M c Δ A B).Adj ⟨e₀.2, hw₀Z⟩ ⟨e₀.1, h0⟩ := by
            right
            change IsLightExchangeablePair M c Δ A e₀.1 e₀.2
            rw [hx₀eq]
            exact hlight_pair x₀ hx₀
          exact hW_closed e₀.2 hw₀W hw₀Z ⟨e₀.1, h0⟩ hadj.reachable
      have he₀_fst_Z : e₀.1 ∈ Z := by
        obtain ⟨x₀, hx₀, hx₀eq⟩ := hQ.subset_pairSet he₀Q
        rw [hx₀eq]; exact hx₀.1
      have he₀W : e₀.1 ∈ W := he₀_sub he₀_fst_Z
      intro z hzQ
      rcases hzQ with ⟨e, heQ, rfl⟩ | ⟨e, heQ, rfl⟩
      · obtain ⟨x, hx, hxeq⟩ := hQ.subset_pairSet heQ
        have heZ : e.1 ∈ Z := hxeq ▸ hx.1
        exact hW_closed e₀.1 he₀W he₀_fst_Z ⟨e.1, heZ⟩ (hSCC_reach Q hQ e₀ he₀Q e heQ he₀_fst_Z heZ)
      · obtain ⟨x, hx, hxeq⟩ := hQ.subset_pairSet heQ
        have heZ : e.1 ∈ Z := hxeq ▸ hx.1
        have he2Z : e.2 ∈ Z := hxeq ▸ (hπ.mapsTo hx).1
        have hreach1 := hSCC_reach Q hQ e₀ he₀Q e heQ he₀_fst_Z heZ
        have hadj : (lightExchangeGraph M c Δ A B).Adj ⟨e.1, heZ⟩ ⟨e.2, he2Z⟩ := by
          left
          change IsLightExchangeablePair M c Δ A e.1 e.2
          rw [hxeq]
          exact hlight_pair x hx
        exact hW_closed e₀.1 he₀W he₀_fst_Z ⟨e.2, he2Z⟩ (hreach1.trans hadj.reachable)
    · right
      exact disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  let U : Set (α × α) := {e ∈ pairSet A Z π | e.1 ∈ W}
  have hU_sub : U ⊆ pairSet A Z π := fun _ h ↦ h.1
  have hU_closed : ∀ e ∈ U, ∀ e' ∈ pairSet A Z π,
      AuxMutuallyReachable M A Z π e e' → e' ∈ U := by
    intro e he e' he'P hmut
    refine ⟨he'P, ?_⟩
    obtain ⟨Q, hQ, heQ⟩ := exists_isAuxSCC_mem (M := M) he.1
    have he'Q : e' ∈ Q := hQ.mem_of_mutuallyReachable heQ hmut
    have he_supp : e.1 ∈ pairSupport Q := Or.inl ⟨e, heQ, rfl⟩
    have he'_supp : e'.1 ∈ pairSupport Q := Or.inl ⟨e', he'Q, rfl⟩
    rcases hQ_sub_or_disj Q hQ with hsub | hdj
    · exact hsub he'_supp
    · exact False.elim (hdj.le_bot ⟨he_supp, he.2⟩)
  have hW_eq_supp : pairSupport U = W := by
    ext w
    simp only [mem_pairSupport_iff, mem_pairLeft_iff, mem_pairRight_iff, U, mem_ofPred_eq]
    constructor
    · rintro (⟨e, ⟨heP, heW⟩, rfl⟩ | ⟨e, ⟨heP, heW⟩, rfl⟩)
      · exact heW
      · obtain ⟨x, hx, rfl⟩ := heP
        have hadj : (lightExchangeGraph M c Δ A B).Adj ⟨x, hx.1⟩ ⟨π x, (hπ.mapsTo hx).1⟩ := by
          left; exact hlight_pair x hx
        exact hW_closed x heW hx.1 ⟨π x, (hπ.mapsTo hx).1⟩ hadj.reachable
    · intro hwW
      by_cases hwA : w ∈ A
      · exact Or.inl ⟨(w, π w), ⟨⟨w, ⟨hW_sub hwW, hwA⟩, rfl⟩, hwW⟩, rfl⟩
      · obtain ⟨x, hx, hxw⟩ := hπ.surjOn ⟨hW_sub hwW, hwA⟩
        have hadj : (lightExchangeGraph M c Δ A B).Adj ⟨w, hW_sub hwW⟩ ⟨x, hx.1⟩ := by
          right
          change IsLightExchangeablePair M c Δ A x w
          rw [← hxw]
          exact hlight_pair x hx
        exact Or.inr ⟨(x, π x), ⟨⟨x, hx, rfl⟩, hW_closed w hwW (hW_sub hwW) ⟨x, hx.1⟩
          hadj.reachable⟩, hxw⟩
  obtain ⟨hπU, _, hSCCU⟩ := auxSCC_restrict_union hπ hU_sub hU_closed
  have hSCC_all : ∀ Q, IsAuxSCC M A Z π Q → IsExchangeable M A (pairSupport Q) :=
    (isExchangeable_iff_forall_isAuxSCC hA.1 hπ).mp (isExchangeable_symmDiff_self hB)
  rw [← hW_eq_supp, isExchangeable_iff_forall_isAuxSCC hA.1 hπU]
  exact fun Q hQ ↦ hSCC_all Q ((hSCCU Q).mp hQ).1

/-- **Component exchangeability (indexed union form)**: for any minimum-cost base `A`, base `B`, and
family `𝒮` of connected components of `G^∘`, their union `⋃ Z_k ∈ 𝒮, Z_k` is exchangeable for
`A`. -/
theorem isExchangeable_biUnion_lightComponents {α : Type*} {M : Matroid α} [M.Finite]
    {c : α → ℝ} {A B : Set α} (hA : IsMinCostBase M c A) (hB : M.IsBase B)
    (𝒮 : Set (Set α)) (h𝒮 : ∀ Z_k ∈ 𝒮, IsLightComponent M c A B Z_k) :
    IsExchangeable M A (⋃ Z_k ∈ 𝒮, Z_k) := by
  refine isExchangeable_of_isLightComponent_closed hA hB ?_ ?_
  · exact iUnion₂_subset fun Z_k hZ ↦ (h𝒮 Z_k hZ).subset_symmDiff
  · intro u hu huZ v huv
    rw [mem_iUnion₂] at hu ⊢
    obtain ⟨Z_k, hZ, huZ_k⟩ := hu
    obtain ⟨w, rfl⟩ := h𝒮 Z_k hZ
    obtain ⟨v', hv', rfl⟩ := huZ_k
    exact ⟨_, hZ, v, hv'.trans huv, rfl⟩

/-- Every single light component `Z_k` of `G^∘` is exchangeable for `A`. -/
theorem IsLightComponent.isExchangeable_left {α : Type*} {M : Matroid α} [M.Finite]
    {c : α → ℝ} {A B Z_k : Set α} (hA : IsMinCostBase M c A) (hB : M.IsBase B)
    (hZ : IsLightComponent M c A B Z_k) : IsExchangeable M A Z_k := by
  have hbi := isExchangeable_biUnion_lightComponents hA hB {Z_k} (fun _ h ↦ h ▸ hZ)
  simpa using hbi

/-- Every single light component `Z_k` of `G^∘` is exchangeable for `B`. -/
theorem IsLightComponent.isExchangeable_right {α : Type*} {M : Matroid α} [M.Finite]
    {c : α → ℝ} {A B Z_k : Set α} (hA : IsMinCostBase M c A) (hB : M.IsBase B)
    (hZ : IsLightComponent M c A B Z_k) : IsExchangeable M B Z_k := by
  let W : Set α := symmDiff A B \ Z_k
  have hW_ex : IsExchangeable M A W := by
    refine isExchangeable_of_isLightComponent_closed hA hB sdiff_subset ?_
    intro u ⟨huZ, huZk⟩ hu' v huv
    refine ⟨v.2, fun hvZk ↦ huZk ?_⟩
    obtain ⟨w, rfl⟩ := hZ
    obtain ⟨v', hv', hv'eq⟩ := hvZk
    have hvv' : v' = v := Subtype.ext hv'eq
    subst hvv'
    have hvu : (lightExchangeGraph M c (setSum c B - setSum c A) A B).Reachable v' ⟨u, huZ⟩ := by
      have : (⟨u, hu'⟩ : ↑(symmDiff A B)) = ⟨u, huZ⟩ := Subtype.ext rfl
      simpa [this] using huv.symm
    exact ⟨⟨u, huZ⟩, hv'.trans hvu, rfl⟩
  have hsymm_eq : symmDiff A W = symmDiff B Z_k := by
    have hZk_sub := hZ.subset_symmDiff
    ext x
    have hx : x ∈ Z_k → x ∈ symmDiff A B := fun h ↦ hZk_sub h
    simp only [W, symmDiff_def, mem_union, mem_sdiff] at hx ⊢
    tauto
  rw [isExchangeable_iff] at hW_ex ⊢
  rwa [← hsymm_eq]

/-! ### 3. Cost Perturbation Theory -/

/-- A cost function `c : α → ℝ` gives *distinct base costs* on `M` if distinct bases of `M` have
distinct total costs `setSum c B`. -/
def HasDistinctBaseCosts {α : Type*} (M : Matroid α) (c : α → ℝ) : Prop :=
  ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → setSum c B₁ = setSum c B₂ → B₁ = B₂

/-- Unfolded definition of `HasDistinctBaseCosts`. -/
theorem hasDistinctBaseCosts_def {α : Type*} (M : Matroid α) (c : α → ℝ) :
    HasDistinctBaseCosts M c ↔
      ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → setSum c B₁ = setSum c B₂ → B₁ = B₂ :=
  Iff.rfl

/-- Simp/grind characterization of `HasDistinctBaseCosts`. -/
@[simp, grind =] theorem hasDistinctBaseCosts_iff {α : Type*} {M : Matroid α} {c : α → ℝ} :
    HasDistinctBaseCosts M c ↔
      ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → setSum c B₁ = setSum c B₂ → B₁ = B₂ :=
  Iff.rfl

/-- Under `HasDistinctBaseCosts M c` on a finite matroid `M`, there is a unique minimum-cost
base of `M`. -/
theorem existsUnique_isMinCostBase {α : Type*} {M : Matroid α} [M.Finite] {c : α → ℝ}
    (hdist : HasDistinctBaseCosts M c) : ∃! A, IsMinCostBase M c A := by
  obtain ⟨A, hA⟩ := exists_isMinCostBase M c
  refine ⟨A, hA, fun A' hA' ↦ ?_⟩
  exact hdist hA'.1 hA.1 (le_antisymm (hA'.2 A hA.1) (hA.2 A' hA'.1))

/-- Under `HasDistinctBaseCosts M c` on a finite matroid `M`, whenever an `F`-avoiding base
exists, there is a unique minimum-cost `F`-avoiding base of `M`. -/
theorem existsUnique_isMinCostAvoidingBase {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    [M.Finite] {ℓ : α → G} {c : α → ℝ} (hdist : HasDistinctBaseCosts M c) {F : Set G}
    (hex : ∃ B₀, IsAvoidingBase M ℓ F B₀) :
    ∃ B, IsUniqueMinCostAvoidingBase M ℓ c F B := by
  obtain ⟨B, hB⟩ := exists_isMinCostAvoidingBase M ℓ c F hex
  refine ⟨B, hB, fun B' hB' ↦ ?_⟩
  exact hdist hB'.1.1 hB.1.1 (le_antisymm (hB'.2 B hB.1) (hB.2 B' hB'.1))

/-- Indexing bijection from the finite ground set `M.E` onto `Fin n`. -/
noncomputable def groundIndex {α : Type*} (M : Matroid α) [M.Finite] :
    M.ground_finite.toFinset ≃ Fin M.ground_finite.toFinset.card := by
  classical
  simpa using Fintype.equivFin (M.ground_finite.toFinset : Type _)

/-- Positive minimum cost gap `minPosGap M c` between subsets of `M.E` (or `1` if all subsets
of `M.E` have equal cost). -/
noncomputable def minPosGap {α : Type*} (M : Matroid α) [M.Finite] (c : α → ℝ) : ℝ :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  let gaps : Finset ℝ :=
    ((M.ground_finite.toFinset.powerset ×ˢ M.ground_finite.toFinset.powerset).image
      (fun p ↦ setSum c (p.2 : Set α) - setSum c (p.1 : Set α))).filter (0 < ·)
  if h : gaps.Nonempty then gaps.min' h else 1

private lemma minPosGap_pos {α : Type*} (M : Matroid α) [M.Finite] (c : α → ℝ) :
    0 < minPosGap M c := by
  dsimp [minPosGap]
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact one_pos

private lemma minPosGap_le {α : Type*} (M : Matroid α) [M.Finite] (c : α → ℝ)
    {X Y : Set α} (hXE : X ⊆ M.E) (hYE : Y ⊆ M.E) (hlt : setSum c X < setSum c Y) :
    minPosGap M c ≤ setSum c Y - setSum c X := by
  classical
  let sX : Finset α := (M.ground_finite.subset hXE).toFinset
  let sY : Finset α := (M.ground_finite.subset hYE).toFinset
  have hsX : (sX : Set α) = X := (M.ground_finite.subset hXE).coe_toFinset
  have hsY : (sY : Set α) = Y := (M.ground_finite.subset hYE).coe_toFinset
  have hsX_pow : sX ∈ M.ground_finite.toFinset.powerset := Finset.mem_powerset.mpr fun x hx ↦
    M.ground_finite.mem_toFinset.mpr (hXE ((M.ground_finite.subset hXE).mem_toFinset.mp hx))
  have hsY_pow : sY ∈ M.ground_finite.toFinset.powerset := Finset.mem_powerset.mpr fun y hy ↦
    M.ground_finite.mem_toFinset.mpr (hYE ((M.ground_finite.subset hYE).mem_toFinset.mp hy))
  let gaps : Finset ℝ :=
    ((M.ground_finite.toFinset.powerset ×ˢ M.ground_finite.toFinset.powerset).image
      (fun p ↦ setSum c (p.2 : Set α) - setSum c (p.1 : Set α))).filter (0 < ·)
  have hmem_gap : setSum c Y - setSum c X ∈ gaps := by
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨(sX, sY), Finset.mem_product.mpr ⟨hsX_pow, hsY_pow⟩, by rw [hsX, hsY]⟩, ?_⟩
    exact sub_pos.mpr hlt
  change (if h : gaps.Nonempty then gaps.min' h else 1) ≤ setSum c Y - setSum c X
  rw [dite_eq_left ⟨_, hmem_gap⟩]
  exact Finset.min'_le _ _ hmem_gap

/-- Perturbed cost function `c(e) + α_0 * 2^{p(e)}` on `M` breaking all subset-cost ties while
preserving all strict subset-cost inequalities on `M.E`. -/
noncomputable def perturbedCost {α : Type*} (M : Matroid α) [M.Finite] (c : α → ℝ) (e : α) : ℝ :=
  let _ : DecidablePred (· ∈ M.ground_finite.toFinset) := Classical.decPred _
  let n : ℕ := M.ground_finite.toFinset.card
  let α₀ : ℝ := minPosGap M c / (2 ^ (n + 1))
  if he : e ∈ M.ground_finite.toFinset then
    c e + α₀ * (2 : ℝ) ^ ((groundIndex M ⟨e, he⟩).val)
  else
    c e

private noncomputable def groundPowWeight {α : Type*} (M : Matroid α) [M.Finite]
    (X : Set α) (hXE : X ⊆ M.E) : ℝ :=
  ∑ e ∈ (M.ground_finite.subset hXE).toFinset,
    let _ : DecidablePred (· ∈ M.ground_finite.toFinset) := Classical.decPred _
    if he : e ∈ M.ground_finite.toFinset then
      (2 : ℝ) ^ ((groundIndex M ⟨e, he⟩).val)
    else 0

private lemma groundPowWeight_eq_sum_attach {α : Type*} (M : Matroid α) [M.Finite]
    {X : Set α} (hXE : X ⊆ M.E) :
    groundPowWeight M X hXE =
      ∑ e ∈ (M.ground_finite.subset hXE).toFinset.attach,
        (2 : ℝ) ^ ((groundIndex M ⟨e.1, M.ground_finite.mem_toFinset.mpr
          (hXE ((M.ground_finite.subset hXE).mem_toFinset.mp e.2))⟩).val) := by
  rw [groundPowWeight, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have heE : e.1 ∈ M.ground_finite.toFinset :=
    M.ground_finite.mem_toFinset.mpr (hXE ((M.ground_finite.subset hXE).mem_toFinset.mp e.2))
  rw [dite_eq_left heE]

private lemma perturbedCost_diff_eq {α : Type*} (M : Matroid α) [M.Finite] (c : α → ℝ)
    {X : Set α} (hXE : X ⊆ M.E) :
    let n : ℕ := M.ground_finite.toFinset.card
    let α₀ : ℝ := minPosGap M c / (2 ^ (n + 1))
    setSum (perturbedCost M c) X = setSum c X + α₀ * groundPowWeight M X hXE := by
  classical
  let hXfin := M.ground_finite.subset hXE
  let n : ℕ := M.ground_finite.toFinset.card
  let α₀ : ℝ := minPosGap M c / (2 ^ (n + 1))
  have heq : ∀ e ∈ X, perturbedCost M c e = c e +
      α₀ * (if he : e ∈ M.ground_finite.toFinset then
        (2 : ℝ) ^ ((groundIndex M ⟨e, he⟩).val) else 0) := fun e he ↦ by
    have heE : e ∈ M.ground_finite.toFinset := M.ground_finite.mem_toFinset.mpr (hXE he)
    dsimp [perturbedCost, α₀]
    rw [dite_eq_left heE, dite_eq_left heE]
  rw [setSum_congr rfl heq, setSum_add_distrib _ _ hXfin]
  congr 1
  rw [setSum_eq_sum_toFinset _ hXfin, groundPowWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heE : e ∈ M.ground_finite.toFinset :=
    M.ground_finite.mem_toFinset.mpr (hXE (hXfin.mem_toFinset.mp he))
  rw [dite_eq_left heE, dite_eq_left heE]

private lemma groundPowWeight_lt {α : Type*} (M : Matroid α) [M.Finite]
    {X : Set α} (hXE : X ⊆ M.E) :
    groundPowWeight M X hXE < (2 : ℝ) ^ M.ground_finite.toFinset.card := by
  classical
  rw [groundPowWeight_eq_sum_attach]
  let idx : (M.ground_finite.subset hXE).toFinset → Fin M.ground_finite.toFinset.card :=
    fun e ↦ groundIndex M ⟨e.1, M.ground_finite.mem_toFinset.mpr
      (hXE ((M.ground_finite.subset hXE).mem_toFinset.mp e.2))⟩
  let s : Finset ℕ := (M.ground_finite.subset hXE).toFinset.attach.image (fun e ↦ (idx e).val)
  have hinj : InjOn (fun e ↦ (idx e).val)
      ((M.ground_finite.subset hXE).toFinset.attach : Set _) := by
    intro e₁ _ e₂ _ heq
    exact Subtype.ext (Subtype.mk.inj ((groundIndex M).injective (Fin.ext heq)))
  have hsum_eq : ∑ e ∈ (M.ground_finite.subset hXE).toFinset.attach, (2 : ℝ) ^ (idx e).val =
      ((∑ k ∈ s, 2 ^ k : ℕ) : ℝ) := by
    rw [natCast_sum_real]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact (Finset.sum_image (fun e₁ h₁ e₂ h₂ ↦ hinj h₁ h₂)).symm
  rw [hsum_eq]
  have hnat := sum_two_pow_lt_of_subset_range M.ground_finite.toFinset.card s fun k hk ↦ by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hk
    exact (idx e).isLt
  exact_mod_cast hnat

private lemma groundPowWeight_nonneg {α : Type*} (M : Matroid α) [M.Finite]
    {X : Set α} (hXE : X ⊆ M.E) : 0 ≤ groundPowWeight M X hXE := by
  rw [groundPowWeight_eq_sum_attach]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For any subsets `X, Y ⊆ M.E`, `setSum c X < setSum c Y` implies
`setSum (perturbedCost M c) X < setSum (perturbedCost M c) Y`. -/
theorem perturbedCost_strictMono_of_lt {α : Type*} {M : Matroid α} [M.Finite] {c : α → ℝ}
    {X Y : Set α} (hXE : X ⊆ M.E) (hYE : Y ⊆ M.E) (hlt : setSum c X < setSum c Y) :
    setSum (perturbedCost M c) X < setSum (perturbedCost M c) Y := by
  rw [perturbedCost_diff_eq M c hXE, perturbedCost_diff_eq M c hYE]
  set n : ℕ := M.ground_finite.toFinset.card
  set α₀ : ℝ := minPosGap M c / (2 ^ (n + 1))
  have hα₀_pos : 0 < α₀ := div_pos (minPosGap_pos M c) (by positivity)
  have hgap := minPosGap_le M c hXE hYE hlt
  have hX_lt := groundPowWeight_lt M hXE
  have hY_nn := groundPowWeight_nonneg M hYE
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hmul_lt : α₀ * groundPowWeight M X hXE < minPosGap M c := by
    calc α₀ * groundPowWeight M X hXE
        < α₀ * (2 : ℝ) ^ n := mul_lt_mul_of_pos_left hX_lt hα₀_pos
      _ = minPosGap M c / 2 := by
          dsimp [α₀]
          rw [pow_succ, mul_comm ((2 : ℝ) ^ n) 2, ← div_div, div_mul_cancel₀ _ h2n_ne]
      _ < minPosGap M c := half_lt_self (minPosGap_pos M c)
  have hY_nn' : 0 ≤ α₀ * groundPowWeight M Y hYE := mul_nonneg hα₀_pos.le hY_nn
  linarith

/-- Weak monotonicity: for any subsets `X, Y ⊆ M.E`,
`setSum (perturbedCost M c) X ≤ setSum (perturbedCost M c) Y` implies `setSum c X ≤ setSum c Y`. -/
theorem setSum_le_of_perturbedCost_le {α : Type*} {M : Matroid α} [M.Finite] {c : α → ℝ}
    {X Y : Set α} (hXE : X ⊆ M.E) (hYE : Y ⊆ M.E)
    (hle : setSum (perturbedCost M c) X ≤ setSum (perturbedCost M c) Y) :
    setSum c X ≤ setSum c Y := by
  by_contra! hlt
  exact absurd (perturbedCost_strictMono_of_lt hYE hXE hlt) (not_lt.mpr hle)

/-- Injectivity of `setSum (perturbedCost M c)` on subsets of the ground set `M.E`. -/
theorem perturbedCost_injective_on_subsets {α : Type*} {M : Matroid α} [M.Finite] {c : α → ℝ}
    {X Y : Set α} (hXE : X ⊆ M.E) (hYE : Y ⊆ M.E)
    (heq : setSum (perturbedCost M c) X = setSum (perturbedCost M c) Y) :
    X = Y := by
  classical
  have hc_eq : setSum c X = setSum c Y :=
    le_antisymm (setSum_le_of_perturbedCost_le hXE hYE heq.le)
      (setSum_le_of_perturbedCost_le hYE hXE heq.symm.le)
  rw [perturbedCost_diff_eq M c hXE, perturbedCost_diff_eq M c hYE, hc_eq] at heq
  set n : ℕ := M.ground_finite.toFinset.card
  set α₀ : ℝ := minPosGap M c / (2 ^ (n + 1))
  have hα₀_ne : α₀ ≠ 0 := (div_pos (minPosGap_pos M c) (by positivity)).ne'
  have hsum_pow : groundPowWeight M X hXE = groundPowWeight M Y hYE :=
    mul_left_cancel₀ hα₀_ne (by linarith)
  let tX : Finset (Fin n) := (M.ground_finite.subset hXE).toFinset.attach.image
    fun e ↦ groundIndex M ⟨e.1, M.ground_finite.mem_toFinset.mpr
      (hXE ((M.ground_finite.subset hXE).mem_toFinset.mp e.2))⟩
  let tY : Finset (Fin n) := (M.ground_finite.subset hYE).toFinset.attach.image
    fun e ↦ groundIndex M ⟨e.1, M.ground_finite.mem_toFinset.mpr
      (hYE ((M.ground_finite.subset hYE).mem_toFinset.mp e.2))⟩
  have htX : ∑ k ∈ tX, (2 : ℝ) ^ k.val = groundPowWeight M X hXE := by
    rw [groundPowWeight_eq_sum_attach, Finset.sum_image]
    intro e₁ _ e₂ _ h
    exact Subtype.ext (Subtype.mk.inj ((groundIndex M).injective h))
  have htY : ∑ k ∈ tY, (2 : ℝ) ^ k.val = groundPowWeight M Y hYE := by
    rw [groundPowWeight_eq_sum_attach, Finset.sum_image]
    intro e₁ _ e₂ _ h
    exact Subtype.ext (Subtype.mk.inj ((groundIndex M).injective h))
  have ht_eq := sum_two_pow_fin_inj (htX.trans (hsum_pow.trans htY.symm))
  ext x
  constructor <;> intro hx
  · have hxE : x ∈ M.ground_finite.toFinset := M.ground_finite.mem_toFinset.mpr (hXE hx)
    have hidx : groundIndex M ⟨x, hxE⟩ ∈ tX := Finset.mem_image.mpr
      ⟨⟨x, (M.ground_finite.subset hXE).mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩
    rw [ht_eq] at hidx
    obtain ⟨⟨y, hy⟩, _, hyidx⟩ := Finset.mem_image.mp hidx
    have hxy : x = y := Subtype.mk.inj ((groundIndex M).injective hyidx.symm)
    exact hxy ▸ (M.ground_finite.subset hYE).mem_toFinset.mp hy
  · have hxE : x ∈ M.ground_finite.toFinset := M.ground_finite.mem_toFinset.mpr (hYE hx)
    have hidx : groundIndex M ⟨x, hxE⟩ ∈ tY := Finset.mem_image.mpr
      ⟨⟨x, (M.ground_finite.subset hYE).mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩
    rw [← ht_eq] at hidx
    obtain ⟨⟨y, hy⟩, _, hyidx⟩ := Finset.mem_image.mp hidx
    have hxy : x = y := Subtype.mk.inj ((groundIndex M).injective hyidx.symm)
    exact hxy ▸ (M.ground_finite.subset hXE).mem_toFinset.mp hy

/-- On any finite matroid `M` and cost function `c : α → ℝ`, `perturbedCost M c` assigns distinct
costs to distinct bases of `M`. -/
theorem hasDistinctBaseCosts_perturbedCost {α : Type*} (M : Matroid α) [M.Finite] (c : α → ℝ) :
    HasDistinctBaseCosts M (perturbedCost M c) :=
  fun _ _ hB₁ hB₂ heq ↦ perturbedCost_injective_on_subsets hB₁.subset_ground hB₂.subset_ground heq

/-- Any minimum-cost base of `M` under `perturbedCost M c` is also a minimum-cost base under `c`. -/
theorem IsMinCostBase.of_perturbedCost {α : Type*} {M : Matroid α} [M.Finite] {c : α → ℝ}
    {A : Set α} (hA : IsMinCostBase M (perturbedCost M c) A) : IsMinCostBase M c A :=
  ⟨hA.1, fun A' hA' ↦ setSum_le_of_perturbedCost_le hA.1.subset_ground hA'.subset_ground
    (hA.2 A' hA')⟩

/-- Any minimum-cost `F`-avoiding base of `M` under `perturbedCost M c` is also a minimum-cost
`F`-avoiding base under `c`. -/
theorem IsMinCostAvoidingBase.of_perturbedCost {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    [M.Finite] {ℓ : α → G} {c : α → ℝ} {F : Set G} {B : Set α}
    (hB : IsMinCostAvoidingBase M ℓ (perturbedCost M c) F B) :
    IsMinCostAvoidingBase M ℓ c F B :=
  ⟨hB.1, fun B' hB' ↦ setSum_le_of_perturbedCost_le hB.1.1.subset_ground hB'.1.subset_ground
    (hB.2 B' hB')⟩

end Papers.arxiv_2610_32798
