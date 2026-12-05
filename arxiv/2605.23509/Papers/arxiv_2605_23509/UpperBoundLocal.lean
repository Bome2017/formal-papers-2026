module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23509.LocalDiffusion
public import Papers.arxiv_2605_23509.UpperBoundGlobal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local `QueryTree` Subroutines: `findIBTree`, `clusterTree`, and `isFreeBeforeKeyTree`

This module constructs the core local `OnlyDiscovered` `QueryTree` building blocks in the
`General-Label-Model` (`Defs.lean`):

- `foldListTree`: bounded-length list-fold combinator for `QueryTree` with polymorphic step/result
  types.
- `findIBTree`: local inverse-ball superset discovery (`inverseBall_subset_smaller_threshold_supp`).
- `clusterTree`: exact local label-space simulation of `cluster`.
- `isFreeBeforeKeyTree`: non-recursive depth-1 freeness test for both `globpartFree` and
  `globpartFreeBeforeKey`.
-/

namespace Papers.arxiv_2605_23509

open Finset SimpleGraph

public section

/-! ### 1. Bounded List-Traversal Combinator for `QueryTree` -/

/-- Traverse up to `cap` elements of `xs : List α`, running `step a` (depth `q`, returning `β`) on
each element and folding results into an accumulator of type `γ` via `combine`. Total query depth
is `cap * q`. -/
def foldListTree {n d N : ℕ} {α β γ : Type*} (q : ℕ) (step : α → QueryTree n d N β q)
    (combine : α → β → γ → γ) (init : γ) :
    (cap : ℕ) → List α → QueryTree n d N γ (cap * q)
  | 0, _ => .ret init
  | _ + 1, [] => .ret init
  | cap + 1, a :: as =>
      QueryTree.castDepth (by ring : q + cap * q = (cap + 1) * q) <|
        (step a).bind fun b =>
          (foldListTree q step combine init cap as).map fun rest =>
            combine a b rest

theorem foldListTree_eval {n d N : ℕ} {α β γ : Type*} (inst : GeneralLabelInstance n d N)
    (q : ℕ) (step : α → QueryTree n d N β q) (combine : α → β → γ → γ) (init : γ) :
    ∀ (cap : ℕ) (xs : List α), xs.length ≤ cap →
      (foldListTree q step combine init cap xs).eval inst =
        xs.foldr (fun a acc => combine a ((step a).eval inst) acc) init
  | 0, [], _ => by simp [foldListTree, QueryTree.eval_ret]
  | 0, _ :: _, hlen => by simp at hlen
  | _ + 1, [], _ => by simp [foldListTree, QueryTree.eval_ret]
  | cap + 1, a :: as, hlen => by
      simp only [foldListTree, QueryTree.eval_castDepth, QueryTree.eval_bind, QueryTree.eval_map,
        List.foldr_cons]
      rw [foldListTree_eval inst q step combine init cap as (by simp at hlen; omega)]

theorem foldListTree_onlyDiscoveredWith {n d N : ℕ} {α β γ : Type*}
    (q : ℕ) (step : α → QueryTree n d N β q) (combine : α → β → γ → γ) (init : γ)
    (Pstep : Finset (Fin N) → α → β → Prop) (Pacc : Finset (Fin N) → γ → Prop)
    (hinit : ∀ s, Pacc s init)
    (hcomb : ∀ {s₁ s₂ : Finset (Fin N)} {a b rest},
      s₁ ⊆ s₂ → Pstep s₁ a b → Pacc s₂ rest → Pacc s₂ (combine a b rest)) :
    ∀ (cap : ℕ) (xs : List α) (known : Finset (Fin N)),
      (∀ a ∈ xs, ∀ s, known ⊆ s →
        OnlyDiscoveredWith (fun disc b => s ⊆ disc ∧ Pstep disc a b) s (step a)) →
      OnlyDiscoveredWith (fun disc acc => known ⊆ disc ∧ Pacc disc acc) known
        (foldListTree q step combine init cap xs)
  | 0, _, known, _ => ⟨Subset.rfl, hinit known⟩
  | _ + 1, [], known, _ => ⟨Subset.rfl, hinit known⟩
  | cap + 1, a :: as, known, hsteps => by
      refine onlyDiscoveredWith_castDepth (by ring) ?_
      refine onlyDiscoveredWith_bind (hsteps a (List.mem_cons_self ..) known Subset.rfl) ?_
      intro s b _ ⟨hks, hpb⟩
      refine onlyDiscoveredWith_map
        (fun disc rest ⟨hsd, hrest⟩ => ⟨hks.trans hsd, hcomb hsd hpb hrest⟩)
        (foldListTree_onlyDiscoveredWith q step combine init Pstep Pacc hinit hcomb cap as s
          fun a' ha' s' hss' => hsteps a' (List.mem_cons_of_mem a ha') s' (hks.trans hss'))

theorem mem_foldr_union {α γ : Type*} [DecidableEq γ] (f : α → Finset γ) :
    ∀ (xs : List α) (y : γ),
      y ∈ xs.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ xs, y ∈ f a
  | [], y => by simp
  | a :: as, y => by
      simp only [List.foldr_cons, mem_union, mem_foldr_union f as y, List.mem_cons]
      constructor
      · rintro (h | ⟨a', ha', hy⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨a', Or.inr ha', hy⟩
      · rintro ⟨a', rfl | ha', hy⟩
        · exact Or.inl hy
        · exact Or.inr ⟨a', ha', hy⟩

theorem foldr_or_eq_true {α : Type*} (f : α → Bool) :
    ∀ (xs : List α),
      xs.foldr (fun a acc => f a || acc) false = true ↔ ∃ a ∈ xs, f a = true
  | [] => by simp
  | a :: as => by
      simp only [List.foldr_cons, Bool.or_eq_true, foldr_or_eq_true f as, List.mem_cons]
      constructor
      · rintro (h | ⟨a', ha', h'⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨a', Or.inr ha', h'⟩
      · rintro ⟨a', rfl | ha', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨a', ha', h'⟩

theorem foldr_count_eq {α : Type*} (f : α → Bool) :
    ∀ (xs : List α),
      xs.foldr (fun a acc => (if f a then 1 else 0) + acc) 0 = (xs.filter f).length
  | [] => rfl
  | a :: as => by
      simp only [List.foldr_cons, List.filter_cons, foldr_count_eq f as]
      cases f a <;> simp [Nat.add_comm]

theorem mem_foldr_filter_insert {α : Type*} [DecidableEq α] (P : α → Bool) :
    ∀ (xs : List α) (x : α),
      x ∈ xs.foldr (fun a acc => if P a then insert a acc else acc) (∅ : Finset α) ↔
        x ∈ xs ∧ P x = true
  | [], x => by simp
  | a :: as, x => by
      simp only [List.foldr_cons, List.mem_cons]
      cases hPa : P a
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_foldr_filter_insert P as x]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · rw [hPa] at h2; exact absurd h2 (by simp)
          · exact ⟨h1, h2⟩
      · simp only [↓reduceIte, mem_insert, mem_foldr_filter_insert P as x]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, hPa⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩

/-! ### 2. Local Inverse-Ball Superset Discovery (`findIBTree`) -/

/-- Query depth of `findIBTree` for horizon `ℓ` and support cap `M'`. -/
abbrev findIBDepth (d M' ℓ : ℕ) : ℕ :=
  (ℓ + 1) * (ℓ * (M' * d))

/-- Real-cast expansion of `findIBDepth`. -/
theorem findIBDepth_cast (d M' ℓ : ℕ) :
    (findIBDepth d M' ℓ : ℝ) = ((ℓ : ℝ) + 1) * ((ℓ : ℝ) * ((M' : ℝ) * (d : ℝ))) := by
  change (((ℓ + 1) * (ℓ * (M' * d)) : ℕ) : ℝ) = _
  push_cast; ring

/-- Explicit `OnlyDiscovered` `QueryTree` computing the union of truncated-diffusion supports
`⋃_{t=0}^ℓ supp(M̂_{ρ'}^t e_x)` from label `x`, yielding a superset of `inverseBall G d ρ ℓ u`. -/
noncomputable def findIBTree {n d N : ℕ} (ρ' : ℝ) (M' ℓ : ℕ) (x : Fin N) :
    QueryTree n d N (Finset (Fin N)) (findIBDepth d M' ℓ) :=
  foldListTree (ℓ * (M' * d))
    (fun t : Fin (ℓ + 1) =>
      ((truncWalkTree ρ' M' x t.1).weaken (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ t.2))).map
        Prod.fst)
    (fun _ s acc => s ∪ acc) ∅ (ℓ + 1) (List.finRange (ℓ + 1))

theorem findIBTree_onlyDiscoveredWith {n d N : ℕ} (ρ' : ℝ) (M' ℓ : ℕ) (x : Fin N)
    (known : Finset (Fin N)) (hx : x ∈ known) :
    OnlyDiscoveredWith (fun disc ib => known ⊆ disc ∧ ib ⊆ disc) known
      (findIBTree (n := n) (d := d) ρ' M' ℓ x) := by
  unfold findIBTree
  refine foldListTree_onlyDiscoveredWith _ _ _ _
    (fun disc _ s => s ⊆ disc) (fun disc acc => acc ⊆ disc)
    (fun _ => empty_subset _)
    (fun hsd hs hacc => union_subset (hs.trans hsd) hacc)
    (ℓ + 1) (List.finRange (ℓ + 1)) known ?_
  intro t _ s hks
  exact onlyDiscoveredWith_map (fun disc st ⟨hsd, hst⟩ => ⟨hsd, hst⟩)
    (onlyDiscoveredWith_weaken _
      (truncWalkTree_onlyDiscoveredWith ρ' M' x t.1 s (hks hx)))

theorem findIBTree_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    [DecidableRel inst.graph.Adj] (hd : 1 ≤ d) {ρ' : ℝ} (hρ' : 0 < ρ')
    (M' : ℕ) (hM' : 1 ≤ M') (hM'_rho : (1 : ℝ) / ρ' ≤ (M' : ℝ)) (ℓ : ℕ) (u : Fin n) :
    (findIBTree (n := n) (d := d) ρ' M' ℓ (inst.label u)).eval inst =
      (univ : Finset (Fin (ℓ + 1))).biUnion fun t =>
        (truncSupp inst.graph d ρ' t.1 u).image inst.label := by
  unfold findIBTree
  rw [foldListTree_eval inst _ _ _ _ (ℓ + 1) (List.finRange (ℓ + 1)) (by simp)]
  ext y
  rw [mem_foldr_union, mem_biUnion]
  constructor
  · rintro ⟨t, _, hy⟩
    refine ⟨t, mem_univ t, ?_⟩
    simp only [QueryTree.eval_map, QueryTree.eval_weaken] at hy
    rw [(truncWalkTree_eval inst (hd := hd) hρ' M' hM' hM'_rho u t.1).1] at hy
    exact hy
  · rintro ⟨t, _, hy⟩
    refine ⟨t, List.mem_finRange t, ?_⟩
    simp only [QueryTree.eval_map, QueryTree.eval_weaken]
    rw [(truncWalkTree_eval inst (hd := hd) hρ' M' hM' hM'_rho u t.1).1]
    exact hy

theorem findIBTree_eval_subset_labels {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    (hd : 1 ≤ d) {ρ' : ℝ} (hρ' : 0 < ρ')
    (M' : ℕ) (hM' : 1 ≤ M') (hM'_rho : (1 : ℝ) / ρ' ≤ (M' : ℝ)) (ℓ : ℕ) (u : Fin n) :
    (findIBTree (n := n) (d := d) ρ' M' ℓ (inst.label u)).eval inst ⊆ univ.image inst.label := by
  classical
  rw [findIBTree_eval inst hd hρ' M' hM' hM'_rho ℓ u]
  intro y hy
  rcases mem_biUnion.mp hy with ⟨_, _, hy'⟩
  rcases mem_image.mp hy' with ⟨w, _, rfl⟩
  exact mem_image.mpr ⟨w, mem_univ w, rfl⟩

theorem findIBTree_eval_card_le {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    (hd : 1 ≤ d) {ρ' : ℝ} (hρ' : 0 < ρ')
    (M' : ℕ) (hM' : 1 ≤ M') (hM'_rho : (1 : ℝ) / ρ' ≤ (M' : ℝ)) (ℓ : ℕ) (u : Fin n) :
    #((findIBTree (n := n) (d := d) ρ' M' ℓ (inst.label u)).eval inst) ≤ (ℓ + 1) * M' := by
  classical
  rw [findIBTree_eval inst hd hρ' M' hM' hM'_rho ℓ u]
  have hdeg : ∀ v : Fin n, inst.graph.degree v ≤ d := fun v => inst.degree_le v
  have hper : ∀ t : Fin (ℓ + 1), #((truncSupp inst.graph d ρ' t.1 u).image inst.label) ≤ M' := by
    intro t
    rw [Finset.card_image_of_injective _ inst.label.injective]
    cases ht : t.1 with
    | zero =>
        have h0 : truncSupp inst.graph d ρ' 0 u = {u} := by
          ext w; simp only [mem_truncSupp, truncWalk_zero, indicatorVec_apply, mem_singleton]
          split_ifs with h <;> simp [h]
        rw [h0, Finset.card_singleton]; exact hM'
    | succ t' =>
        have hle := card_truncSupp_mul_le inst.graph hd hdeg hρ' (Nat.succ_pos t') u
        have hdiv : (#(truncSupp inst.graph d ρ' (t' + 1) u) : ℝ) ≤ (M' : ℝ) :=
          ((le_div_iff₀ hρ').mpr hle).trans hM'_rho
        exact_mod_cast hdiv
  calc
    #((univ : Finset (Fin (ℓ + 1))).biUnion fun t =>
        (truncSupp inst.graph d ρ' t.1 u).image inst.label)
        ≤ ∑ t : Fin (ℓ + 1), #((truncSupp inst.graph d ρ' t.1 u).image inst.label) :=
          Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin (ℓ + 1), M' := Finset.sum_le_sum fun t _ => hper t
    _ = (ℓ + 1) * M' := by simp

theorem inverseBall_image_subset_findIBTree_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    [DecidableRel inst.graph.Adj] (hd : 1 ≤ d) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < 1 / 2)
    (hρ' : 0 < ρ') (M' : ℕ) (hM' : 1 ≤ M') (hM'_rho : (1 : ℝ) / ρ' ≤ (M' : ℝ))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hρ'_le : ρ' ≤ ρ ^ 2 / (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1))) (u : Fin n) :
    (inverseBall inst.graph d ρ ℓ u).image inst.label ⊆
      (findIBTree (n := n) (d := d) ρ' M' ℓ (inst.label u)).eval inst := by
  rw [findIBTree_eval inst hd hρ' M' hM' hM'_rho ℓ u]
  intro y hy
  rcases mem_image.mp hy with ⟨v, hv, rfl⟩
  have hdeg : ∀ w : Fin n, inst.graph.degree w ≤ d := fun w => inst.degree_le w
  obtain ⟨t, ht⟩ := inverseBall_subset_smaller_threshold_supp inst.graph hd hdeg hρ hρ_lt hρ' hℓ
    hρ'_le u v hv
  refine mem_biUnion.mpr ⟨t, mem_univ t, mem_image.mpr ⟨v, ?_, rfl⟩⟩
  rw [mem_truncSupp]
  linarith

/-! ### 3. Local `clusterTree` Simulation -/

/-- Descending-mass, ascending-label total order on `Fin N`. -/
@[expose] def labelOrd {N : ℕ} (p : Fin N → ℝ) (a b : Fin N) : Prop :=
  p b < p a ∨ (p a = p b ∧ a.1 ≤ b.1)

private theorem labelOrd_trans {N : ℕ} (p : Fin N → ℝ) :
    ∀ a b c : Fin N, labelOrd p a b → labelOrd p b c → labelOrd p a c := by
  intro a b c hab hbc
  rcases hab with h1 | ⟨he1, hl1⟩ <;> rcases hbc with h2 | ⟨he2, hl2⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, le_trans hl1 hl2⟩

private theorem labelOrd_antisymm {N : ℕ} (p : Fin N → ℝ) :
    ∀ a b : Fin N, labelOrd p a b → labelOrd p b a → a = b := by
  intro a b hab hba
  rcases hab with h1 | ⟨he1, hl1⟩
  · rcases hba with h2 | ⟨he2, _⟩
    · exact False.elim (lt_asymm h1 h2)
    · exact False.elim (ne_of_lt h1 he2)
  · rcases hba with h2 | ⟨_, hl2⟩
    · exact False.elim (ne_of_lt h2 he1)
    · exact Fin.ext (le_antisymm hl1 hl2)

private theorem labelOrd_total {N : ℕ} (p : Fin N → ℝ) :
    ∀ a b : Fin N, labelOrd p a b ∨ labelOrd p b a := by
  intro a b
  rcases lt_trichotomy (p a) (p b) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases le_total a.1 b.1 with h1 | h2
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
  · exact Or.inl (Or.inl hgt)

private theorem list_eq_of_pairwise_nodup_mem {α : Type*} {r : α → α → Prop}
    (hanti : ∀ a b, r a b → r b a → a = b) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise r → l₂.Pairwise r → l₁.Nodup → l₂.Nodup →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _, _, _ => rfl
  | [], b :: _, _, _, _, _, hmem => by
      have : b ∈ ([] : List α) := (hmem b).mpr (List.mem_cons_self ..)
      cases this
  | a :: _, [], _, _, _, _, hmem => by
      have : a ∈ ([] : List α) := (hmem a).mp (List.mem_cons_self ..)
      cases this
  | a :: as, b :: bs, hp₁, hp₂, hn₁, hn₂, hmem => by
      have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
      have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
      have hab : a = b := by
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · exact hanti a b ((List.pairwise_cons.mp hp₁).1 b hb_as)
              ((List.pairwise_cons.mp hp₂).1 a ha_bs)
      subst hab
      congr 1
      have ha_as : a ∉ as := (List.nodup_cons.mp hn₁).1
      have ha_bs : a ∉ bs := (List.nodup_cons.mp hn₂).1
      refine list_eq_of_pairwise_nodup_mem hanti
        (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
        (List.nodup_cons.mp hn₁).2 (List.nodup_cons.mp hn₂).2 ?_
      intro x
      by_cases hxa : x = a
      · subst hxa; exact iff_of_false ha_as ha_bs
      · have hx := hmem x
        simp only [List.mem_cons, hxa, false_or] at hx
        exact hx

/-- Label-space `k'`-element level set computed strictly from `(supp, p)`. -/
noncomputable def localLevelSet {N : ℕ} (supp : Finset (Fin N)) (p : Fin N → ℝ) (k' : ℕ) :
    Finset (Fin N) := by
  classical
  have : IsTrans (Fin N) (labelOrd p) := ⟨labelOrd_trans p⟩
  have : Std.Antisymm (labelOrd p) := ⟨labelOrd_antisymm p⟩
  have : Std.Total (labelOrd p) := ⟨labelOrd_total p⟩
  exact ((supp.sort (labelOrd p)).take k').toFinset

private theorem localLevelSet_subset_supp {N : ℕ} (supp : Finset (Fin N)) (p : Fin N → ℝ)
    (k' : ℕ) : localLevelSet supp p k' ⊆ supp := by
  classical
  have : IsTrans (Fin N) (labelOrd p) := ⟨labelOrd_trans p⟩
  have : Std.Antisymm (labelOrd p) := ⟨labelOrd_antisymm p⟩
  have : Std.Total (labelOrd p) := ⟨labelOrd_total p⟩
  intro y hy
  unfold localLevelSet at hy
  rw [List.mem_toFinset] at hy
  exact (Finset.mem_sort (labelOrd p)).mp (List.mem_of_mem_take hy)

private theorem localLevelSet_eq_image_levelSet {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : Fin n ↪ Fin N)
    (v : Fin n) (t k' : ℕ) (hk' : k' ≤ #(truncSupp G d ρ t v))
    (pL : Fin N → ℝ) (hpL : ∀ u : Fin n, pL (L u) = truncWalk G d ρ t (indicatorVec v) u) :
    localLevelSet ((truncSupp G d ρ t v).image L) pL k' =
      (levelSet G d ρ L v t k').image L := by
  classical
  set pV := truncWalk G d ρ t (indicatorVec v)
  set S := truncSupp G d ρ t v
  set SL := S.image L
  have : IsTrans (Fin n) (levelOrd pV L) := ⟨levelOrd_trans pV L⟩
  have : Std.Antisymm (levelOrd pV L) := ⟨levelOrd_antisymm pV L⟩
  have : Std.Total (levelOrd pV L) := ⟨levelOrd_total pV L⟩
  have : IsTrans (Fin N) (labelOrd pL) := ⟨labelOrd_trans pL⟩
  have : Std.Antisymm (labelOrd pL) := ⟨labelOrd_antisymm pL⟩
  have : Std.Total (labelOrd pL) := ⟨labelOrd_total pL⟩
  have hsort_map : SL.sort (labelOrd pL) = (S.sort (levelOrd pV L)).map L := by
    refine list_eq_of_pairwise_nodup_mem (labelOrd_antisymm pL)
      (Finset.pairwise_sort SL (labelOrd pL)) ?_
      (Finset.sort_nodup SL (labelOrd pL))
      ((Finset.sort_nodup S (levelOrd pV L)).map L.injective) ?_
    · rw [List.pairwise_map]
      refine (Finset.pairwise_sort S (levelOrd pV L)).imp ?_
      intro a b hab
      unfold labelOrd
      rw [levelOrd_iff_lt_or_eq] at hab
      rwa [hpL a, hpL b]
    · intro y
      rw [Finset.mem_sort, List.mem_map]
      simp only [SL, mem_image, Finset.mem_sort]
  have htake_S : (levelOrderList pV L).take #S = S.sort (levelOrd pV L) := by
    have hsub_fin : ((levelOrderList pV L).take #S).toFinset ⊆ S := by
      rw [← levelSet_eq_take_toFinset G d ρ L v t #S]
      exact levelSet_subset_truncSupp G d hρ L v t #S le_rfl
    have hcard_eq : #(((levelOrderList pV L).take #S).toFinset) = #S := by
      rw [List.toFinset_card_of_nodup (levelOrderList_nodup pV L).take,
        List.length_take, levelOrderList_length]
      have hSn : #S ≤ n := by
        have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
      exact Nat.min_eq_left hSn
    have hset_eq : ((levelOrderList pV L).take #S).toFinset = S :=
      Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)
    refine list_eq_of_pairwise_nodup_mem (levelOrd_antisymm pV L)
      ((levelOrderList_pairwise pV L).sublist (List.take_sublist #S _))
      (Finset.pairwise_sort S (levelOrd pV L))
      (levelOrderList_nodup pV L).take
      (Finset.sort_nodup S (levelOrd pV L)) ?_
    intro u
    rw [← List.mem_toFinset, hset_eq, Finset.mem_sort]
  change ((SL.sort (labelOrd pL)).take k').toFinset = _
  rw [levelSet_eq_take_toFinset, hsort_map, ← List.map_take, ← htake_S, List.take_take,
    Nat.min_eq_left hk']
  ext y
  simp only [List.mem_toFinset, Finset.mem_image, List.mem_map, pV]

/-- Label-space cut edge count of `SL` given `nbrMap`. -/
noncomputable def localCutEdgeCount {N : ℕ} (nbrMap : Fin N → Finset (Fin N))
    (SL : Finset (Fin N)) : ℕ :=
  ∑ x ∈ SL, #(nbrMap x \ SL)

/-- Label-space cut conductance of `SL` given `nbrMap`. -/
noncomputable def localCutConductance {N : ℕ} (d : ℕ) (nbrMap : Fin N → Finset (Fin N))
    (SL : Finset (Fin N)) : ℝ :=
  if SL = ∅ ∨ d = 0 then 0
  else (localCutEdgeCount nbrMap SL : ℝ) / ((d : ℝ) * (#SL : ℝ))

private theorem localCutConductance_eq_cutConductance {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : ℕ) (L : Fin n ↪ Fin N)
    (nbrMap : Fin N → Finset (Fin N)) (S : Finset (Fin n))
    (hnbr : ∀ u ∈ S, nbrMap (L u) = (G.neighborFinset u).image L) :
    localCutConductance d nbrMap (S.image L) = cutConductance G d S := by
  classical
  have hcut_eq : localCutEdgeCount nbrMap (S.image L) = cutEdgeCount G S := by
    unfold localCutEdgeCount
    rw [Finset.sum_image (fun a _ b _ h => L.injective h)]
    have hterm : ∀ u ∈ S, #(nbrMap (L u) \ S.image L) = #(G.neighborFinset u \ S) := by
      intro u hu
      have hsdiff :
          (G.neighborFinset u).image L \ S.image L = (G.neighborFinset u \ S).image L := by
        ext y
        simp only [mem_sdiff, mem_image]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hnot⟩
          exact ⟨w, ⟨hw, fun hwS => hnot ⟨w, hwS, rfl⟩⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
          refine ⟨⟨w, hw, rfl⟩, ?_⟩
          rintro ⟨w', hw'S, heq⟩
          exact hwS ((L.injective heq) ▸ hw'S)
      rw [hnbr u hu, hsdiff, Finset.card_image_of_injective _ L.injective]
    rw [Finset.sum_congr rfl hterm, cutEdgeCount_eq_card_filter]
    have hbij :
        ((univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S) =
        S.biUnion fun u => (G.neighborFinset u \ S).image fun w => (u, w) := by
      ext ⟨u, w⟩
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image, mem_sdiff,
        SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨hadj, hu, hw⟩; exact ⟨u, hu, w, ⟨hadj, hw⟩, rfl, rfl⟩
      · rintro ⟨_, hu, _, ⟨hadj, hw⟩, rfl, rfl⟩; exact ⟨hadj, hu, hw⟩
    rw [hbij, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro u _
      exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h₁ h₂
      rcases mem_image.mp h₁ with ⟨_, _, h1eq⟩
      rcases mem_image.mp h₂ with ⟨_, _, h2eq⟩
      exact hne ((Prod.mk.inj h1eq).1.trans (Prod.mk.inj h2eq).1.symm)
  unfold localCutConductance
  rw [cutConductance_eq]
  have hemp : (S.image L = ∅) ↔ (S = ∅) := Finset.image_eq_empty
  have hcard : #(S.image L) = #S := Finset.card_image_of_injective _ L.injective
  simp only [hemp, hcard, hcut_eq]

/-- Pure label-space clustering subroutine matching `cluster` when `(supp, p, nbrMap)` are exact. -/
noncomputable def localCluster {N : ℕ} (d : ℕ) (φ : ℝ)
    (supp : Finset (Fin N)) (p : Fin N → ℝ) (nbrMap : Fin N → Finset (Fin N))
    (k : ℕ) : Finset (Fin N) := by
  classical
  exact if k = 0 then ∅
  else
    let cands : Finset ℕ := (Finset.Icc k (2 * k)).filter fun k' =>
      k' ≤ #supp ∧ localCutConductance d nbrMap (localLevelSet supp p k') ≤ φ
    if hne : cands.Nonempty then
      localLevelSet supp p (cands.max' hne)
    else
      ∅

private theorem localCluster_subset_supp {N : ℕ} (d : ℕ) (φ : ℝ)
    (supp : Finset (Fin N)) (p : Fin N → ℝ) (nbrMap : Fin N → Finset (Fin N)) (k : ℕ) :
    localCluster d φ supp p nbrMap k ⊆ supp := by
  classical
  unfold localCluster
  dsimp only
  split_ifs
  · exact empty_subset _
  · exact localLevelSet_subset_supp supp p _
  · exact empty_subset _

/-- Query depth of `clusterTree` for horizon `ℓ` and support cap `M`. -/
abbrev clusterDepth (d M ℓ : ℕ) : ℕ :=
  ℓ * (M * d) + M * d

/-- Real-cast expansion of `clusterDepth`. -/
theorem clusterDepth_cast (d M ℓ : ℕ) :
    (clusterDepth d M ℓ : ℝ) = (ℓ : ℝ) * ((M : ℝ) * (d : ℝ)) + (M : ℝ) * (d : ℝ) := by
  change ((ℓ * (M * d) + M * d : ℕ) : ℝ) = _
  push_cast; ring

/-- Explicit `OnlyDiscovered` `QueryTree` computing `(cluster G d ρ φ L v t k).image L` for any
`t ≤ ℓ` and discovered label `x = L v`. -/
noncomputable def clusterTree {n d N : ℕ} (ρ φ : ℝ) (M ℓ : ℕ) (x : Fin N)
    (t : ℕ) (ht : t ≤ ℓ) (k : ℕ) :
    QueryTree n d N (Finset (Fin N)) (clusterDepth d M ℓ) :=
  ((truncWalkTree ρ M x t).weaken (Nat.mul_le_mul_right _ ht)).bind fun st =>
    (queryNeighborhoodList M st.1.toList).map fun nbrMap =>
      localCluster d φ st.1 st.2 nbrMap k

theorem clusterTree_onlyDiscoveredWith {n d N : ℕ} (ρ φ : ℝ) (M ℓ : ℕ) (x : Fin N)
    (t : ℕ) (ht : t ≤ ℓ) (k : ℕ) (known : Finset (Fin N)) (hx : x ∈ known) :
    OnlyDiscoveredWith (fun disc C => known ⊆ disc ∧ C ⊆ disc) known
      (clusterTree (n := n) (d := d) ρ φ M ℓ x t ht k) := by
  unfold clusterTree
  refine onlyDiscoveredWith_bind
    (onlyDiscoveredWith_weaken _ (truncWalkTree_onlyDiscoveredWith ρ M x t known hx)) ?_
  intro s st _ ⟨hks, hst⟩
  have hlist : ∀ y ∈ st.1.toList, y ∈ s := fun y hy => hst (Finset.mem_toList.mp hy)
  refine onlyDiscoveredWith_map
    (fun disc nbrMap ⟨hsd, _⟩ =>
      ⟨hks.trans hsd, (localCluster_subset_supp d φ st.1 st.2 nbrMap k).trans (hst.trans hsd)⟩)
    (queryNeighborhoodList_onlyDiscoveredWith M st.1.toList s hlist)

theorem clusterTree_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    [DecidableRel inst.graph.Adj] (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ)
    (M : ℕ) (hM : 1 ≤ M) (hM_rho : (1 : ℝ) / ρ ≤ (M : ℝ)) (ℓ : ℕ) (v : Fin n)
    (t : ℕ) (ht : t ≤ ℓ) (k : ℕ) :
    (clusterTree (n := n) (d := d) ρ φ M ℓ (inst.label v) t ht k).eval inst =
      (cluster inst.graph d ρ φ inst.label v t k).image inst.label := by
  classical
  unfold clusterTree
  simp only [QueryTree.eval_bind, QueryTree.eval_map, QueryTree.eval_weaken]
  have htw := truncWalkTree_eval inst (hd := hd) hρ M hM hM_rho v t
  set st := (truncWalkTree (n := n) (d := d) ρ M (inst.label v) t).eval inst
  set nbrMap := (queryNeighborhoodList M st.1.toList).eval inst
  have hdeg : ∀ w : Fin n, inst.graph.degree w ≤ d := fun w => inst.degree_le w
  have hsupp_eq : st.1 = (truncSupp inst.graph d ρ t v).image inst.label := htw.1
  have hlen : st.1.toList.length ≤ M := by
    rw [Finset.length_toList, hsupp_eq, Finset.card_image_of_injective _ inst.label.injective]
    cases ht0 : t with
    | zero =>
        have h0 : truncSupp inst.graph d ρ 0 v = {v} := by
          ext w; simp only [mem_truncSupp, truncWalk_zero, indicatorVec_apply, mem_singleton]
          split_ifs with h <;> simp [h]
        rw [h0, Finset.card_singleton]; exact hM
    | succ t' =>
        have hle := card_truncSupp_mul_le inst.graph hd hdeg hρ (Nat.succ_pos t') v
        have hdiv : (#(truncSupp inst.graph d ρ (t' + 1) v) : ℝ) ≤ (M : ℝ) :=
          ((le_div_iff₀ hρ).mpr hle).trans hM_rho
        exact_mod_cast hdiv
  have hnbr_supp : ∀ u ∈ truncSupp inst.graph d ρ t v,
      nbrMap (inst.label u) = (inst.graph.neighborFinset u).image inst.label := by
    intro u hu
    have hmem : inst.label u ∈ st.1.toList := by
      rw [Finset.mem_toList, hsupp_eq]; exact mem_image.mpr ⟨u, hu, rfl⟩
    exact queryNeighborhoodList_eval inst M st.1.toList hlen u hmem
  by_cases hk : k = 0
  · subst hk
    unfold localCluster
    simp [cluster_zero]
  · unfold localCluster
    simp only [hk, ↓reduceIte]
    set cands : Finset ℕ := (Finset.Icc k (2 * k)).filter fun k' =>
      k' ≤ #st.1 ∧ localCutConductance d nbrMap (localLevelSet st.1 st.2 k') ≤ φ
    have hcard_supp : #st.1 = #(truncSupp inst.graph d ρ t v) := by
      rw [hsupp_eq, Finset.card_image_of_injective _ inst.label.injective]
    have hcands : ∀ k' : ℕ, k' ∈ cands ↔
        k' ∈ Finset.Icc k (2 * k) ∧
        k' ≤ #(truncSupp inst.graph d ρ t v) ∧
        cutConductance inst.graph d (levelSet inst.graph d ρ inst.label v t k') ≤ φ := by
      intro k'
      simp only [cands, mem_filter, hcard_supp]
      constructor
      · rintro ⟨hk'icc, hk'le, hcond⟩
        refine ⟨hk'icc, hk'le, ?_⟩
        have hloc := localLevelSet_eq_image_levelSet inst.graph d (le_of_lt hρ) inst.label v t k'
          hk'le st.2 htw.2.1
        rw [← hsupp_eq] at hloc
        rw [hloc, localCutConductance_eq_cutConductance inst.graph d inst.label nbrMap _
          (fun u hu => hnbr_supp u
            (levelSet_subset_truncSupp inst.graph d (le_of_lt hρ) inst.label v t k' hk'le hu))]
          at hcond
        exact hcond
      · rintro ⟨hk'icc, hk'le, hcond⟩
        refine ⟨hk'icc, hk'le, ?_⟩
        have hloc := localLevelSet_eq_image_levelSet inst.graph d (le_of_lt hρ) inst.label v t k'
          hk'le st.2 htw.2.1
        rw [← hsupp_eq] at hloc
        rw [hloc, localCutConductance_eq_cutConductance inst.graph d inst.label nbrMap _
          (fun u hu => hnbr_supp u
            (levelSet_subset_truncSupp inst.graph d (le_of_lt hρ) inst.label v t k' hk'le hu))]
        exact hcond
    rw [cluster_eq_of_cands inst.graph d ρ φ inst.label v t k hk cands hcands]
    split_ifs with hne
    · have hkstar_le : cands.max' hne ≤ #(truncSupp inst.graph d ρ t v) :=
        ((hcands (cands.max' hne)).mp (Finset.max'_mem cands hne)).2.1
      rw [hsupp_eq]
      exact localLevelSet_eq_image_levelSet inst.graph d (le_of_lt hρ) inst.label v t _
        hkstar_le st.2 htw.2.1
    · simp

/-! ### 4. Non-Recursive Depth-1 Freeness Test (`isFreeBeforeKeyTree`) -/

/-- Query depth of `isFreeBeforeKeyTree`. -/
abbrev freeBeforeKeyDepth (d M M' ℓ hBar : ℕ) : ℕ :=
  findIBDepth d M' ℓ + ((ℓ + 1) * M') * (hBar * clusterDepth d M ℓ)

/-- Real-cast expansion of `freeBeforeKeyDepth`. -/
theorem freeBeforeKeyDepth_cast (d M M' ℓ hBar : ℕ) :
    (freeBeforeKeyDepth d M M' ℓ hBar : ℝ) =
      (findIBDepth d M' ℓ : ℝ) +
        ((ℓ : ℝ) + 1) * (M' : ℝ) * ((hBar : ℝ) * (clusterDepth d M ℓ : ℝ)) := by
  change ((findIBDepth d M' ℓ + ((ℓ + 1) * M') * (hBar * clusterDepth d M ℓ) : ℕ) : ℝ) = _
  rw [Nat.cast_add]
  congr 1
  rw [Nat.cast_mul]
  congr 1
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  · exact Nat.cast_mul _ _

/-- Explicit `OnlyDiscovered` `QueryTree` deciding `w ∈ globpartFreeBeforeKey ... cutoffKey`
purely from `y = L w` and a precomputed threshold sequence `kSeq : Fin hBar → ℕ`. -/
noncomputable def isFreeBeforeKeyTree {n d N : ℕ} (ρ ρ' φ : ℝ) (M M' ℓ hBar : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (kSeq : Fin hBar → ℕ) (cutoffKey : ℕ) (y : Fin N) :
    QueryTree n d N Bool (freeBeforeKeyDepth d M M' ℓ hBar) :=
  (findIBTree ρ' M' ℓ y).bind fun ib =>
    (foldListTree (hBar * clusterDepth d M ℓ)
      (fun x' : Fin N =>
        foldListTree (clusterDepth d M ℓ)
          (fun h : Fin hBar =>
            if h.1 * N + x'.1 < cutoffKey ∧ H h x' = true then
              (clusterTree ρ φ M ℓ x' ((T h x').1 + 1) (Nat.succ_le_of_lt (T h x').2) (kSeq h)).map
                fun C => decide (y ∈ C)
            else .ret false)
          (fun _ b acc => b || acc) false hBar (List.finRange hBar))
      (fun _ b acc => b || acc) false ((ℓ + 1) * M') ib.toList).map fun hit => !hit

theorem isFreeBeforeKeyTree_onlyDiscoveredWith {n d N : ℕ} (ρ ρ' φ : ℝ) (M M' ℓ hBar : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (kSeq : Fin hBar → ℕ) (cutoffKey : ℕ) (y : Fin N)
    (known : Finset (Fin N)) (hy : y ∈ known) :
    OnlyDiscoveredWith (fun disc _ => known ⊆ disc) known
      (isFreeBeforeKeyTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar H T kSeq cutoffKey y) := by
  unfold isFreeBeforeKeyTree
  refine onlyDiscoveredWith_bind (findIBTree_onlyDiscoveredWith ρ' M' ℓ y known hy) ?_
  intro s ib _ ⟨hks, hib⟩
  refine onlyDiscoveredWith_map (P := fun disc _ => s ⊆ disc ∧ True)
    (Q := fun disc _ => known ⊆ disc) (fun disc _ h => hks.trans h.1) ?_
  refine foldListTree_onlyDiscoveredWith _ _ _ _ (fun _ _ _ => True) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ => trivial) _ ib.toList s ?_
  intro x' hx' s₁ hs₁
  refine foldListTree_onlyDiscoveredWith _ _ _ _ (fun _ _ _ => True) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ => trivial) _ (List.finRange hBar) s₁ ?_
  intro h _ s₂ hs₂
  split_ifs
  · exact onlyDiscoveredWith_map (P := fun disc C => s₂ ⊆ disc ∧ C ⊆ disc)
      (fun disc _ hsub => ⟨hsub.1, trivial⟩)
      (clusterTree_onlyDiscoveredWith ρ φ M ℓ x' _ _ (kSeq h) s₂
        (hs₂ (hs₁ (hib (Finset.mem_toList.mp hx')))))
  · exact ⟨Subset.rfl, trivial⟩

theorem isFreeBeforeKeyTree_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    [DecidableRel inst.graph.Adj] (hd : 1 ≤ d) {ρ ρ' φ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < 1 / 2)
    (hρ' : 0 < ρ') (hφ : 0 ≤ φ) (M M' : ℕ) (hM : 1 ≤ M) (hM_rho : (1 : ℝ) / ρ ≤ (M : ℝ))
    (hM' : 1 ≤ M') (hM'_rho : (1 : ℝ) / ρ' ≤ (M' : ℝ)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hρ'_le : ρ' ≤ ρ ^ 2 / (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)))
    (c_t c_f c_v : ℝ) (Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n)
    (kSeq : Fin hBar → ℕ) (cutoffKey : ℕ)
    (hkSeq : ∀ h : Fin hBar, h.1 * N < cutoffKey →
      kSeq h = globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h)
    (w : Fin n) :
    ((isFreeBeforeKeyTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar H T kSeq cutoffKey
        (inst.label w)).eval inst = true) ↔
      w ∈ globpartFreeBeforeKey inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp
        H T S2 cutoffKey := by
  classical
  unfold isFreeBeforeKeyTree
  simp only [QueryTree.eval_bind, QueryTree.eval_map]
  set ib := (findIBTree (n := n) (d := d) ρ' M' ℓ (inst.label w)).eval inst
  have hib_len : ib.toList.length ≤ (ℓ + 1) * M' := by
    rw [Finset.length_toList]
    exact findIBTree_eval_card_le inst hd hρ' M' hM' hM'_rho ℓ w
  have hib_sub : ib ⊆ univ.image inst.label :=
    findIBTree_eval_subset_labels inst hd hρ' M' hM' hM'_rho ℓ w
  have hib_sup : (inverseBall inst.graph d ρ ℓ w).image inst.label ⊆ ib :=
    inverseBall_image_subset_findIBTree_eval inst hd hρ hρ_lt hρ' M' hM' hM'_rho hℓ hρ'_le w
  rw [foldListTree_eval inst _ _ _ _ ((ℓ + 1) * M') ib.toList hib_len]
  have hinner : ∀ x' : Fin N,
      (foldListTree (clusterDepth d M ℓ)
        (fun h : Fin hBar =>
          if h.1 * N + x'.1 < cutoffKey ∧ H h x' = true then
            (clusterTree (n := n) (d := d) ρ φ M ℓ x' ((T h x').1 + 1)
              (Nat.succ_le_of_lt (T h x').2) (kSeq h)).map fun C => decide (inst.label w ∈ C)
          else .ret false)
        (fun _ b acc => b || acc) false hBar (List.finRange hBar)).eval inst =
      (List.finRange hBar).foldr
        (fun h acc =>
          (if h.1 * N + x'.1 < cutoffKey ∧ H h x' = true then
            decide (inst.label w ∈
              (clusterTree (n := n) (d := d) ρ φ M ℓ x' ((T h x').1 + 1)
                (Nat.succ_le_of_lt (T h x').2) (kSeq h)).eval inst)
          else false) || acc) false := by
    intro x'
    rw [foldListTree_eval inst _ _ _ _ hBar (List.finRange hBar) (by simp)]
    congr 1; funext h acc
    split_ifs <;> simp
  simp_rw [hinner]
  have hhit_iff :
      (ib.toList.foldr
        (fun x' acc =>
          ((List.finRange hBar).foldr
            (fun h acc' =>
              (if h.1 * N + x'.1 < cutoffKey ∧ H h x' = true then
                decide (inst.label w ∈
                  (clusterTree (n := n) (d := d) ρ φ M ℓ x' ((T h x').1 + 1)
                    (Nat.succ_le_of_lt (T h x').2) (kSeq h)).eval inst)
              else false) || acc') false) || acc) false = true) ↔
      ∃ p : Fin hBar × Fin n, phasePairKey inst.label p < cutoffKey ∧
        w ∈ globpartCluster inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp
          H T S2 p.1 p.2 := by
    rw [foldr_or_eq_true]
    constructor
    · rintro ⟨x', hx', hinner_true⟩
      rw [foldr_or_eq_true] at hinner_true
      rcases hinner_true with ⟨h, _, hcond⟩
      have hx_ib : x' ∈ ib := Finset.mem_toList.mp hx'
      rcases mem_image.mp (hib_sub hx_ib) with ⟨v, _, rfl⟩
      split_ifs at hcond with hltH
      have hmem : inst.label w ∈
          (clusterTree (n := n) (d := d) ρ φ M ℓ (inst.label v) ((T h (inst.label v)).1 + 1)
            (Nat.succ_le_of_lt (T h (inst.label v)).2) (kSeq h)).eval inst :=
        of_decide_eq_true hcond
      rw [clusterTree_eval inst hd hρ φ M hM hM_rho ℓ v] at hmem
      have hk_eq : kSeq h =
          globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h :=
        hkSeq h (by omega)
      rw [hk_eq, mem_image] at hmem
      rcases hmem with ⟨w', hw', hweq⟩
      have hww' : w' = w := inst.label.injective hweq
      subst hww'
      refine ⟨(h, v), hltH.1, ?_⟩
      rw [globpartCluster_eq]
      simp only [hltH.2, ↓reduceIte]
      exact hw'
    · rintro ⟨⟨h, v⟩, hlt, hwC⟩
      rw [globpartCluster_eq] at hwC
      split_ifs at hwC with hvH
      · have hsupp := (cluster_spec inst.graph hd (le_of_lt hρ) hφ inst.label v
          ((T h (inst.label v)).1 + 1) _).2.2 hwC
        rw [mem_truncSupp] at hsupp
        have hv_ib : inst.label v ∈ ib := hib_sup (mem_image.mpr
          ⟨v, (mem_inverseBall inst.graph d ρ ℓ w v).mpr
            ⟨⟨(T h (inst.label v)).1 + 1, Nat.succ_lt_succ (T h (inst.label v)).2⟩, hsupp⟩, rfl⟩)
        refine ⟨inst.label v, Finset.mem_toList.mpr hv_ib, ?_⟩
        rw [foldr_or_eq_true]
        refine ⟨h, List.mem_finRange h, ?_⟩
        have hlt' : h.1 * N + (inst.label v).1 < cutoffKey := hlt
        simp only [hlt', hvH, and_self, ↓reduceIte, decide_eq_true_eq]
        rw [clusterTree_eval inst hd hρ φ M hM hM_rho ℓ v]
        have hk_eq : kSeq h =
            globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h :=
          hkSeq h (by omega)
        rw [hk_eq]
        exact mem_image.mpr ⟨w, hwC, rfl⟩
      · exact (Finset.notMem_empty _ hwC).elim
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hhit_iff, mem_globpartFreeBeforeKey_iff]
  simp only [not_exists, not_and]

end

end Papers.arxiv_2605_23509
