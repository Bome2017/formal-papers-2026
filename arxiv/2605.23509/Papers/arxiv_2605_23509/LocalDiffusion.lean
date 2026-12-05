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

public import Papers.arxiv_2605_23509.TruncatedDiffusion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local `QueryTree` Simulation of Truncated Diffusions

This module builds explicit `OnlyDiscovered` `QueryTree` algorithms simulating truncated diffusions
in the `General-Label-Model` using only neighbor queries on discovered vertices:

- `Papers.«arxiv-2605.23509».OnlyDiscoveredWith`: postcondition-tracking refinement of
  `QueryTree.OnlyDiscovered`.
- `Papers.«arxiv-2605.23509».queryAllNeighbors`, `queryNeighborhoodList`: bounded-depth neighbor
  exploration trees.
- `Papers.«arxiv-2605.23509».truncWalkTree`, `truncWalkTree_onlyDiscovered`,
  `truncWalkTree_eval`: exact local `QueryTree` simulation of `truncWalk` in `t * (M * d)` queries.
-/

namespace Papers.arxiv_2605_23509

open Finset

public section

/-- Query all `d` neighbor slots of a single discovered label `x : Fin N`, returning the finset of
discovered neighbor labels. -/
def queryAllNeighbors {n d N : ℕ} (x : Fin N) :
    (s : ℕ) → s ≤ d → QueryTree n d N (Finset (Fin N)) s
  | 0, _ => .ret ∅
  | s + 1, hs =>
      .nbrQuery x ⟨s, hs⟩ fun o =>
        (queryAllNeighbors x s (Nat.le_of_succ_le hs)).map fun acc =>
          match o with
          | none => acc
          | some y => insert y acc

theorem queryAllNeighbors_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N) (v : Fin n) :
    ∀ (s : ℕ) (hs : s ≤ d),
      (queryAllNeighbors (inst.label v) s hs).eval inst =
        (univ.filter fun r : Fin d => r.1 < s).biUnion fun r =>
          ((inst.nbr v r).map inst.label).toFinset
  | 0, _ => by
      simp [queryAllNeighbors, QueryTree.eval_ret]
  | s + 1, hs => by
      simp only [queryAllNeighbors, QueryTree.eval_nbrQuery, QueryTree.eval_map,
        inst.nbrQuery_label v ⟨s, hs⟩]
      rw [queryAllNeighbors_eval inst v s (Nat.le_of_succ_le hs)]
      ext z
      have hsplit : (univ.filter fun r : Fin d => r.1 < s + 1) =
          insert ⟨s, hs⟩ (univ.filter fun r : Fin d => r.1 < s) := by
        ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hsplit, Finset.biUnion_insert]
      cases h : inst.nbr v ⟨s, hs⟩ <;> simp

/-- Query the full neighbor finsets of a list of at most `m` discovered labels, consuming `m * d`
queries. -/
def queryNeighborhoodList {n d N : ℕ} :
    (m : ℕ) → List (Fin N) → QueryTree n d N (Fin N → Finset (Fin N)) (m * d)
  | 0, _ => .ret (fun _ => ∅)
  | m + 1, [] => .ret (fun _ => ∅)
  | m + 1, x :: xs =>
      QueryTree.castDepth (by ring : d + m * d = (m + 1) * d) <|
        (queryAllNeighbors x d le_rfl).bind fun nbrs =>
          (queryNeighborhoodList m xs).map fun rest y =>
            if y = x then nbrs else rest y

theorem queryNeighborhoodList_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    [DecidableRel inst.graph.Adj] :
    ∀ (m : ℕ) (xs : List (Fin N)), xs.length ≤ m →
      ∀ (v : Fin n), inst.label v ∈ xs →
        (queryNeighborhoodList m xs).eval inst (inst.label v) =
          (inst.graph.neighborFinset v).image inst.label
  | 0, xs, hlen, _, hv => by
      cases xs with
      | nil => cases hv
      | cons _ _ => simp at hlen
  | m + 1, [], _, _, hv => by cases hv
  | m + 1, x :: xs, hlen, v, hv => by
      classical
      simp only [queryNeighborhoodList, QueryTree.eval_castDepth, QueryTree.eval_bind,
        QueryTree.eval_map]
      by_cases hxv : inst.label v = x
      · subst hxv
        simp only [↓reduceIte, queryAllNeighbors_eval inst v d le_rfl]
        ext z
        simp only [mem_biUnion, mem_filter, mem_univ, Fin.is_lt, and_self, true_and,
          Option.mem_toFinset, Option.mem_def, Option.map_eq_some_iff]
        rw [mem_image]
        constructor
        · rintro ⟨r, w, hr, rfl⟩
          exact ⟨w, (SimpleGraph.mem_neighborFinset inst.graph v w).mpr
            ((inst.mem_nbr_iff v w).mp ⟨r, hr⟩), rfl⟩
        · rintro ⟨w, hw, rfl⟩
          have hadj := (SimpleGraph.mem_neighborFinset inst.graph v w).mp hw
          obtain ⟨r, hr⟩ := (inst.mem_nbr_iff v w).mpr hadj
          exact ⟨r, w, hr, rfl⟩
      · simp only [hxv, ↓reduceIte]
        have hmem : inst.label v ∈ xs := (List.mem_cons.mp hv).resolve_left hxv
        exact queryNeighborhoodList_eval inst m xs (by simp at hlen; omega) v hmem

/-- Local one-step truncated diffusion update computed solely from `nbrMap : Fin N → Finset (Fin N)`
giving the neighbor labels of every label in the current support `supp`. -/
noncomputable def localTruncStep {N : ℕ} (d : ℕ) (ρ : ℝ)
    (supp : Finset (Fin N)) (p : Fin N → ℝ) (nbrMap : Fin N → Finset (Fin N)) :
    Finset (Fin N) × (Fin N → ℝ) := by
  classical
  let cand : Finset (Fin N) := supp ∪ supp.biUnion nbrMap
  let nextP : Fin N → ℝ := fun y =>
    let raw :=
      (if y ∈ supp then (1 - (#(nbrMap y) : ℝ) / (2 * (d : ℝ))) * p y else 0) +
      ∑ x ∈ supp, if y ∈ nbrMap x then ((1 : ℝ) / (2 * (d : ℝ))) * p x else 0
    if ρ < raw then raw else 0
  exact (cand.filter fun y => 0 < nextP y, nextP)

/-- Explicit `OnlyDiscovered` `QueryTree` computing the `t`-step truncated diffusion
`truncWalk G d ρ t (indicatorVec v)` (pushed forward along `inst.label`) using at most
`t * (M * d)` neighbor queries, where `M` upper-bounds support size (`1 / ρ ≤ M`). -/
noncomputable def truncWalkTree {n d N : ℕ} (ρ : ℝ) (M : ℕ) (x₀ : Fin N) :
    (t : ℕ) → QueryTree n d N (Finset (Fin N) × (Fin N → ℝ)) (t * (M * d))
  | 0 => .ret ({x₀}, fun y => if y = x₀ then 1 else 0)
  | t + 1 =>
      QueryTree.castDepth (by ring : t * (M * d) + M * d = (t + 1) * (M * d)) <|
        (truncWalkTree ρ M x₀ t).bind fun st =>
          (queryNeighborhoodList M st.1.toList).map fun nbrMap =>
            localTruncStep d ρ st.1 st.2 nbrMap

/-- Postcondition-tracking refinement of `QueryTree.OnlyDiscovered`: every branch respects
`OnlyDiscovered` AND satisfies `P s a` at each leaf with discovered set `s` and return value `a`. -/
@[expose] def OnlyDiscoveredWith {n d N : ℕ} {α : Type*} (P : Finset (Fin N) → α → Prop) :
    {q : ℕ} → Finset (Fin N) → QueryTree n d N α q → Prop
  | _, known, .ret a => P known a
  | _, known, .labelQuery _ k => ∀ y : Fin N, OnlyDiscoveredWith P (insert y known) (k y)
  | _, known, .nbrQuery v _ k =>
      v ∈ known ∧ ∀ o : Option (Fin N),
        OnlyDiscoveredWith P (match o with | none => known | some y => insert y known) (k o)

theorem onlyDiscoveredWith_to_onlyDiscovered {n d N : ℕ} {α : Type*}
    {P : Finset (Fin N) → α → Prop} :
    ∀ {q : ℕ} {known : Finset (Fin N)} {t : QueryTree n d N α q},
      OnlyDiscoveredWith P known t → t.OnlyDiscovered known
  | _, _, .ret _, _ => QueryTree.onlyDiscovered_ret _ _
  | _, _, .labelQuery _ _, h =>
      QueryTree.onlyDiscovered_labelQuery fun y => onlyDiscoveredWith_to_onlyDiscovered (h y)
  | _, _, .nbrQuery _ _ _, h =>
      QueryTree.onlyDiscovered_nbrQuery h.1 fun o => onlyDiscoveredWith_to_onlyDiscovered (h.2 o)

theorem onlyDiscoveredWith_weaken {n d N : ℕ} {α : Type*} {P : Finset (Fin N) → α → Prop} :
    ∀ {q q' : ℕ} (hqq : q ≤ q') {known : Finset (Fin N)} {t : QueryTree n d N α q},
      OnlyDiscoveredWith P known t → OnlyDiscoveredWith P known (t.weaken hqq)
  | _, _, _, _, .ret _, h => by simpa [QueryTree.weaken, OnlyDiscoveredWith] using h
  | _ + 1, _ + 1, hqq, _, .labelQuery _ _, h =>
      fun y => onlyDiscoveredWith_weaken (Nat.le_of_succ_le_succ hqq) (h y)
  | _ + 1, _ + 1, hqq, _, .nbrQuery _ _ _, h =>
      ⟨h.1, fun o => onlyDiscoveredWith_weaken (Nat.le_of_succ_le_succ hqq) (h.2 o)⟩
  | _ + 1, 0, hqq, _, _, _ => (Nat.not_succ_le_zero _ hqq).elim

theorem onlyDiscoveredWith_castDepth {n d N : ℕ} {α : Type*} {P : Finset (Fin N) → α → Prop}
    {q₁ q₂ : ℕ} (h : q₁ = q₂) {known : Finset (Fin N)} {t : QueryTree n d N α q₁}
    (ht : OnlyDiscoveredWith P known t) :
    OnlyDiscoveredWith P known (t.castDepth h) := by
  subst h; exact ht

theorem onlyDiscoveredWith_map {n d N : ℕ} {α β : Type*}
    {P : Finset (Fin N) → α → Prop} {Q : Finset (Fin N) → β → Prop} {f : α → β}
    (hf : ∀ s a, P s a → Q s (f a)) :
    ∀ {q : ℕ} {known : Finset (Fin N)} {t : QueryTree n d N α q},
      OnlyDiscoveredWith P known t → OnlyDiscoveredWith Q known (t.map f)
  | _, _, .ret _, h => hf _ _ h
  | _, _, .labelQuery _ _, h => fun y => onlyDiscoveredWith_map hf (h y)
  | _, _, .nbrQuery _ _ _, h => ⟨h.1, fun o => onlyDiscoveredWith_map hf (h.2 o)⟩

theorem onlyDiscoveredWith_bind {n d N : ℕ} {α β : Type*}
    {P : Finset (Fin N) → α → Prop} {Q : Finset (Fin N) → β → Prop} :
    ∀ {q₁ q₂ : ℕ} {known : Finset (Fin N)} {t : QueryTree n d N α q₁}
      {f : α → QueryTree n d N β q₂},
      OnlyDiscoveredWith P known t →
      (∀ s a, known ⊆ s → P s a → OnlyDiscoveredWith Q s (f a)) →
      OnlyDiscoveredWith Q known (t.bind f)
  | _, _, known, .ret a, f, h, hf => by
      simpa [QueryTree.bind] using
        onlyDiscoveredWith_weaken (Nat.le_add_left _ _) (hf known a Subset.rfl h)
  | q₁ + 1, q₂, known, .labelQuery _ _, f, h, hf =>
      onlyDiscoveredWith_castDepth (Nat.succ_add q₁ q₂).symm fun y =>
        onlyDiscoveredWith_bind (h y) fun s a hs hp =>
          hf s a ((subset_insert y known).trans hs) hp
  | q₁ + 1, q₂, known, .nbrQuery _ _ _, f, h, hf =>
      onlyDiscoveredWith_castDepth (Nat.succ_add q₁ q₂).symm ⟨h.1, fun o => by
        cases o with
        | none => exact onlyDiscoveredWith_bind (h.2 none) hf
        | some y =>
            exact onlyDiscoveredWith_bind (h.2 (some y)) fun s a hs hp =>
              hf s a ((subset_insert y known).trans hs) hp⟩

theorem queryAllNeighbors_onlyDiscoveredWith {n d N : ℕ} {x : Fin N} :
    ∀ (s : ℕ) (hs : s ≤ d) (known : Finset (Fin N)),
      x ∈ known →
      OnlyDiscoveredWith (fun disc nbrs => known ⊆ disc ∧ nbrs ⊆ disc) known
        (queryAllNeighbors (n := n) (d := d) x s hs)
  | 0, _, known, _ => ⟨Subset.rfl, empty_subset _⟩
  | s + 1, hs, known, hx => by
      refine ⟨hx, fun o => ?_⟩
      cases o with
      | none =>
          exact onlyDiscoveredWith_map (fun disc acc ⟨hsub, hacc⟩ => ⟨hsub, hacc⟩)
            (queryAllNeighbors_onlyDiscoveredWith s (Nat.le_of_succ_le hs) known hx)
      | some y =>
          refine onlyDiscoveredWith_map
            (fun disc acc ⟨hsub, hacc⟩ =>
              ⟨(subset_insert y known).trans hsub,
                insert_subset (hsub (mem_insert_self y known)) hacc⟩)
            (queryAllNeighbors_onlyDiscoveredWith s (Nat.le_of_succ_le hs)
              (insert y known) (mem_insert_of_mem hx))

theorem queryNeighborhoodList_onlyDiscoveredWith {n d N : ℕ} :
    ∀ (m : ℕ) (xs : List (Fin N)) (known : Finset (Fin N)),
      (∀ x ∈ xs, x ∈ known) →
      OnlyDiscoveredWith (fun disc nbrMap => known ⊆ disc ∧ ∀ y, nbrMap y ⊆ disc) known
        (queryNeighborhoodList (n := n) (d := d) m xs)
  | 0, _, _, _ => ⟨Subset.rfl, fun _ => empty_subset _⟩
  | _ + 1, [], _, _ => ⟨Subset.rfl, fun _ => empty_subset _⟩
  | m + 1, x :: xs, known, hxs => by
      refine onlyDiscoveredWith_castDepth (by ring) ?_
      refine onlyDiscoveredWith_bind
        (queryAllNeighbors_onlyDiscoveredWith d le_rfl known (hxs x (List.mem_cons_self ..))) ?_
      intro s nbrs _ ⟨hks, hnbrs⟩
      refine onlyDiscoveredWith_map
        (fun disc rest ⟨hsd, hrest⟩ =>
          ⟨hks.trans hsd, fun y => by
            dsimp only
            split_ifs
            · exact hnbrs.trans hsd
            · exact hrest y⟩)
        (queryNeighborhoodList_onlyDiscoveredWith m xs s fun y hy =>
          hks (hxs y (List.mem_cons_of_mem x hy)))

/-- Every branch of `truncWalkTree` respects `OnlyDiscovered` and returns a support finset
contained in the discovered labels. -/
theorem truncWalkTree_onlyDiscoveredWith {n d N : ℕ} (ρ : ℝ) (M : ℕ) (x₀ : Fin N) :
    ∀ (t : ℕ) (known : Finset (Fin N)), x₀ ∈ known →
      OnlyDiscoveredWith (fun disc st => known ⊆ disc ∧ st.1 ⊆ disc) known
        (truncWalkTree (n := n) (d := d) ρ M x₀ t)
  | 0, known, hx₀ => ⟨Subset.rfl, singleton_subset_iff.mpr hx₀⟩
  | t + 1, known, hx₀ => by
      refine onlyDiscoveredWith_castDepth (by ring) ?_
      refine onlyDiscoveredWith_bind (truncWalkTree_onlyDiscoveredWith ρ M x₀ t known hx₀) ?_
      intro s st _ ⟨hks, hst⟩
      have hlist : ∀ x ∈ st.1.toList, x ∈ s := fun x hx => hst (Finset.mem_toList.mp hx)
      refine onlyDiscoveredWith_map
        (fun disc nbrMap ⟨hsd, hnbrs⟩ =>
          ⟨hks.trans hsd, by
            intro y hy
            classical
            have hcand : y ∈ st.1 ∪ st.1.biUnion nbrMap := by
              simpa [localTruncStep] using (mem_filter.mp hy).1
            rcases mem_union.mp hcand with h1 | h2
            · exact hsd (hst h1)
            · rcases mem_biUnion.mp h2 with ⟨x, _, hyx⟩
              exact hnbrs x hyx⟩)
        (queryNeighborhoodList_onlyDiscoveredWith M st.1.toList s hlist)

theorem truncWalkTree_onlyDiscovered {n d N : ℕ} (ρ : ℝ) (M : ℕ) (x₀ : Fin N) (t : ℕ) :
    (truncWalkTree (n := n) (d := d) ρ M x₀ t).OnlyDiscovered {x₀} :=
  onlyDiscoveredWith_to_onlyDiscovered
    (truncWalkTree_onlyDiscoveredWith ρ M x₀ t {x₀} (mem_singleton_self x₀))

/-- Exact evaluation correctness of `truncWalkTree`: on any `GeneralLabelInstance n d N` (with
`1 ≤ d`, `0 < ρ`, `1 ≤ M`, `1 / ρ ≤ M`), `truncWalkTree ρ M (inst.label v) t` computes the exact
pushforward of `truncWalk inst.graph d ρ t (indicatorVec v)` and its support finset. -/
theorem truncWalkTree_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    [DecidableRel inst.graph.Adj] {hd : 1 ≤ d} {ρ : ℝ} (hρ : 0 < ρ)
    (M : ℕ) (hM : 1 ≤ M) (hM_rho : (1 : ℝ) / ρ ≤ (M : ℝ)) (v : Fin n) :
    ∀ t : ℕ,
      let res := (truncWalkTree (n := n) (d := d) ρ M (inst.label v) t).eval inst
      res.1 = (truncSupp inst.graph d ρ t v).image inst.label ∧
      (∀ u : Fin n, res.2 (inst.label u) = truncWalk inst.graph d ρ t (indicatorVec v) u) ∧
      (∀ y : Fin N, (∀ u : Fin n, inst.label u ≠ y) → res.2 y = 0) := by
  classical
  have hdeg : ∀ u : Fin n, inst.graph.degree u ≤ d := fun u => inst.degree_le u
  intro t
  induction t with
  | zero =>
      simp only [truncWalkTree, QueryTree.eval_ret]
      refine ⟨?_, ?_, ?_⟩
      · ext y
        simp only [mem_singleton, mem_image, mem_truncSupp, truncWalk_zero, indicatorVec_apply]
        constructor
        · rintro rfl; exact ⟨v, by simp, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          split_ifs at hu with huv
          · rw [huv]
          · linarith
      · intro u
        simp only [truncWalk_zero, indicatorVec_apply, inst.label.injective.eq_iff]
      · intro y hy
        have hne : y ≠ inst.label v := fun h => hy v h.symm
        simp [hne]
  | succ t ih =>
      obtain ⟨hsupp_ih, hval_ih, _⟩ := ih
      set st := (truncWalkTree (n := n) (d := d) ρ M (inst.label v) t).eval inst
      set nbrMap := (queryNeighborhoodList M st.1.toList).eval inst
      have hlen : st.1.toList.length ≤ M := by
        rw [Finset.length_toList, hsupp_ih, Finset.card_image_of_injective _ inst.label.injective]
        rcases t with _ | t'
        · have h0 : truncSupp inst.graph d ρ 0 v = {v} := by
            ext w; simp only [mem_truncSupp, truncWalk_zero, indicatorVec_apply, mem_singleton]
            split_ifs with h <;> simp [h]
          rw [h0]; simpa using hM
        · have hle := card_truncSupp_mul_le inst.graph hd hdeg hρ (Nat.succ_pos t') v
          have hdiv : (#(truncSupp inst.graph d ρ (t' + 1) v) : ℝ) ≤ (M : ℝ) :=
            ((le_div_iff₀ hρ).mpr hle).trans hM_rho
          exact_mod_cast hdiv
      have hnbr : ∀ u ∈ truncSupp inst.graph d ρ t v,
          nbrMap (inst.label u) = (inst.graph.neighborFinset u).image inst.label := by
        intro u hu
        have hmem : inst.label u ∈ st.1.toList := by
          rw [Finset.mem_toList, hsupp_ih]
          exact mem_image.mpr ⟨u, hu, rfl⟩
        exact queryNeighborhoodList_eval inst M st.1.toList hlen u hmem
      have hstep_eq : (truncWalkTree (n := n) (d := d) ρ M (inst.label v) (t + 1)).eval inst =
          localTruncStep d ρ st.1 st.2 nbrMap := by
        simp [truncWalkTree, st, nbrMap]
      rw [hstep_eq]
      have hval_next : ∀ u : Fin n,
          (localTruncStep d ρ st.1 st.2 nbrMap).2 (inst.label u) =
            truncWalk inst.graph d ρ (t + 1) (indicatorVec v) u := by
        intro u
        have hraw : (if inst.label u ∈ st.1 then
              (1 - (#(nbrMap (inst.label u)) : ℝ) / (2 * (d : ℝ))) * st.2 (inst.label u) else 0) +
            ∑ x ∈ st.1, (if inst.label u ∈ nbrMap x then
              ((1 : ℝ) / (2 * (d : ℝ))) * st.2 x else 0) =
            lazyStep inst.graph d (truncWalk inst.graph d ρ t (indicatorVec v)) u := by
          have hsum_nbr : ∑ x ∈ st.1, (if inst.label u ∈ nbrMap x then
                ((1 : ℝ) / (2 * (d : ℝ))) * st.2 x else 0) =
              ∑ w ∈ truncSupp inst.graph d ρ t v,
                if inst.graph.Adj u w then
                  ((1 : ℝ) / (2 * (d : ℝ))) * truncWalk inst.graph d ρ t (indicatorVec v) w
                else 0 := by
            rw [hsupp_ih, Finset.sum_image (fun a _ b _ h => inst.label.injective h)]
            apply Finset.sum_congr rfl
            intro w hw
            rw [hnbr w hw, hval_ih w]
            have hadj_iff : inst.label u ∈ (inst.graph.neighborFinset w).image inst.label ↔
                inst.graph.Adj u w := by
              simp only [mem_image, SimpleGraph.mem_neighborFinset, inst.label.injective.eq_iff,
                exists_eq_right, inst.graph.adj_comm]
            simp [hadj_iff]
          have hdiag_term : (if inst.label u ∈ st.1 then
                (1 - (#(nbrMap (inst.label u)) : ℝ) / (2 * (d : ℝ))) * st.2 (inst.label u) else 0) =
              lazyWalkMatrix inst.graph d u u * truncWalk inst.graph d ρ t (indicatorVec v) u := by
            by_cases hu : u ∈ truncSupp inst.graph d ρ t v
            · have hmem : inst.label u ∈ st.1 := by
                rw [hsupp_ih]; exact mem_image.mpr ⟨u, hu, rfl⟩
              simp only [hmem, ↓reduceIte, hnbr u hu, hval_ih u, lazyWalkMatrix_diag,
                Finset.card_image_of_injective _ inst.label.injective,
                SimpleGraph.card_neighborFinset_eq_degree]
            · have hmem : inst.label u ∉ st.1 := by
                rw [hsupp_ih, mem_image]
                rintro ⟨w, hw, heq⟩
                exact hu ((inst.label.injective heq) ▸ hw)
              have hp0 : truncWalk inst.graph d ρ t (indicatorVec v) u = 0 := by
                have hnn := truncWalk_nonneg inst.graph d (le_of_lt hρ) t (indicatorVec_nonneg v) u
                have hnot : ¬ 0 < truncWalk inst.graph d ρ t (indicatorVec v) u := by
                  simpa [mem_truncSupp] using hu
                linarith
              simp [hmem, hp0]
          rw [hsum_nbr, hdiag_term, lazyStep_apply]
          have hsum_all : ∑ w : Fin n, lazyWalkMatrix inst.graph d u w *
                truncWalk inst.graph d ρ t (indicatorVec v) w =
              lazyWalkMatrix inst.graph d u u * truncWalk inst.graph d ρ t (indicatorVec v) u +
              ∑ w : Fin n, if inst.graph.Adj u w then
                ((1 : ℝ) / (2 * (d : ℝ))) * truncWalk inst.graph d ρ t (indicatorVec v) w
              else 0 := by
            have hsplit : ∀ w : Fin n, lazyWalkMatrix inst.graph d u w *
                  truncWalk inst.graph d ρ t (indicatorVec v) w =
                (if w = u then lazyWalkMatrix inst.graph d u u *
                    truncWalk inst.graph d ρ t (indicatorVec v) u else 0) +
                (if inst.graph.Adj u w then
                  ((1 : ℝ) / (2 * (d : ℝ))) * truncWalk inst.graph d ρ t (indicatorVec v) w
                else 0) := by
              intro w
              by_cases hadj : inst.graph.Adj u w
              · have hne : w ≠ u := hadj.ne.symm
                simp [lazyWalkMatrix_of_adj inst.graph d hadj, hadj, hne]
              · by_cases heq : u = w
                · subst heq; simp
                · have hne : w ≠ u := Ne.symm heq
                  simp [lazyWalkMatrix_of_not_adj_ne inst.graph d hadj heq, hadj, hne]
            have hsum_s : ∑ w : Fin n, lazyWalkMatrix inst.graph d u w *
                truncWalk inst.graph d ρ t (indicatorVec v) w =
                ∑ w : Fin n, ((if w = u then lazyWalkMatrix inst.graph d u u *
                    truncWalk inst.graph d ρ t (indicatorVec v) u else 0) +
                  (if inst.graph.Adj u w then
                    ((1 : ℝ) / (2 * (d : ℝ))) * truncWalk inst.graph d ρ t (indicatorVec v) w
                  else 0)) := Finset.sum_congr rfl fun w _ => hsplit w
            rw [hsum_s, Finset.sum_add_distrib, Finset.sum_ite_eq' univ u]
            simp
          rw [hsum_all]
          congr 1
          apply Finset.sum_subset (Finset.subset_univ _)
          intro w _ hw
          have hp0 : truncWalk inst.graph d ρ t (indicatorVec v) w = 0 := by
            have hnn := truncWalk_nonneg inst.graph d (le_of_lt hρ) t (indicatorVec_nonneg v) w
            have hnot : ¬ 0 < truncWalk inst.graph d ρ t (indicatorVec v) w := by
              simpa [mem_truncSupp] using hw
            linarith
          simp [hp0]
        simp only [localTruncStep, truncWalk_succ, truncStep_apply, hraw]
      have hzero_next : ∀ y : Fin N, (∀ u : Fin n, inst.label u ≠ y) →
          (localTruncStep d ρ st.1 st.2 nbrMap).2 y = 0 := by
        intro y hy
        have hy_not_st : y ∉ st.1 := by
          rw [hsupp_ih, mem_image]
          rintro ⟨u, _, rfl⟩
          exact hy u rfl
        have hy_not_nbr : ∀ x ∈ st.1, y ∉ nbrMap x := by
          intro x hx
          rw [hsupp_ih, mem_image] at hx
          rcases hx with ⟨u, hu, rfl⟩
          rw [hnbr u hu, mem_image]
          rintro ⟨w, _, rfl⟩
          exact hy w rfl
        have hsum0 : ∑ x ∈ st.1, (if y ∈ nbrMap x then
              ((1 : ℝ) / (2 * (d : ℝ))) * st.2 x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [hy_not_nbr x hx]
        simp only [localTruncStep, hy_not_st, ↓reduceIte, hsum0, add_zero]
        split_ifs with hlt
        · linarith
        · rfl
      refine ⟨?_, hval_next, hzero_next⟩
      ext y
      simp only [localTruncStep, mem_filter, mem_union, mem_biUnion]
      rw [mem_image]
      constructor
      · rintro ⟨hcand, hpos⟩
        have hmem_img : ∃ u : Fin n, inst.label u = y := by
          rcases hcand with h1 | ⟨x, hx, hyx⟩
          · rw [hsupp_ih, mem_image] at h1
            rcases h1 with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
          · rw [hsupp_ih, mem_image] at hx
            rcases hx with ⟨u, hu, rfl⟩
            rw [hnbr u hu, mem_image] at hyx
            rcases hyx with ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
        rcases hmem_img with ⟨u, rfl⟩
        refine ⟨u, ?_, rfl⟩
        rw [mem_truncSupp]
        have hv := hval_next u
        simp only [localTruncStep] at hv
        linarith
      · rintro ⟨u, hu, rfl⟩
        rw [mem_truncSupp] at hu
        have hpos : 0 < (localTruncStep d ρ st.1 st.2 nbrMap).2 (inst.label u) := by
          rw [hval_next u]; exact hu
        refine ⟨?_, by simpa [localTruncStep] using hpos⟩
        by_cases hu_prev : u ∈ truncSupp inst.graph d ρ t v
        · exact Or.inl (hsupp_ih ▸ mem_image.mpr ⟨u, hu_prev, rfl⟩)
        · right
          have hstep_pos :
              0 < lazyStep inst.graph d (truncWalk inst.graph d ρ t (indicatorVec v)) u := by
            have h1 := truncWalk_gt_rho_of_pos inst.graph d (Nat.succ_pos t) (indicatorVec v) hu
            rw [truncWalk_succ, truncStep_apply] at h1
            split_ifs at h1 with hlt <;> linarith
          have hex : ∃ w : Fin n, 0 < lazyWalkMatrix inst.graph d u w *
              truncWalk inst.graph d ρ t (indicatorVec v) w := by
            by_contra hall
            push Not at hall
            have hle0 :
                lazyStep inst.graph d (truncWalk inst.graph d ρ t (indicatorVec v)) u ≤ 0 := by
              rw [lazyStep_apply]; exact Finset.sum_nonpos fun w _ => hall w
            linarith
          rcases hex with ⟨w, hw⟩
          have hw_pos : 0 < truncWalk inst.graph d ρ t (indicatorVec v) w := by
            by_contra hle
            have h0 : truncWalk inst.graph d ρ t (indicatorVec v) w = 0 :=
              le_antisymm (not_lt.mp hle)
                (truncWalk_nonneg inst.graph d (le_of_lt hρ) t (indicatorVec_nonneg v) w)
            rw [h0, mul_zero] at hw; linarith
          have hw_supp : w ∈ truncSupp inst.graph d ρ t v := by rw [mem_truncSupp]; exact hw_pos
          have hne : w ≠ u := fun h => hu_prev (h ▸ hw_supp)
          have hadj : inst.graph.Adj w u := by
            by_contra hna
            have hna' : ¬ inst.graph.Adj u w := fun h => hna h.symm
            have hm0 : lazyWalkMatrix inst.graph d u w = 0 :=
              lazyWalkMatrix_of_not_adj_ne inst.graph d hna' (Ne.symm hne)
            rw [hm0, zero_mul] at hw; linarith
          refine ⟨inst.label w, hsupp_ih ▸ mem_image.mpr ⟨w, hw_supp, rfl⟩, ?_⟩
          rw [hnbr w hw_supp]
          exact mem_image.mpr ⟨u, (SimpleGraph.mem_neighborFinset inst.graph w u).mpr hadj, rfl⟩

end

end Papers.arxiv_2605_23509
