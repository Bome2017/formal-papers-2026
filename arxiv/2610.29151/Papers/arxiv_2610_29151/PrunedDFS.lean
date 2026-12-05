module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Nagae, "A Link-Based Algorithm for
   Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold", arXiv:2610.29151,
   https://arxiv.org/abs/2610.29151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29151.Defs

/-!
# Link-Based Loading with Implicit Path Enumeration and Exactness of Pruned DFS

This module formalizes Section 2 (`\label{sec:loading}`, lines 88–155) and Appendix A
(`\label{app:proof}`, lines 238–245) of Takeshi Nagae, *A Link-Based Algorithm for Stochastic User
Equilibrium with Bounded Choice and Local Detour Threshold*
(`bcmldt.tex`, `arXiv:2610.29151`), establishing the pruning
criteria `(C1)`–`(C3)`, the recursive link-based depth-first search (`Algorithm 1.1`), the
BCM-LDT link loading algorithm (`Algorithm 1`), exact-once path enumeration under positive link
costs, and invariance under positive per-OD weight scaling.

## Main declarations

* Pruning criteria `(C1)`–`(C3)` and monotonicity: `Papers.arxiv_2610_29151.pruneVertexRepeat`,
  `Papers.arxiv_2610_29151.pruneCostBound`, `Papers.arxiv_2610_29151.pruneDetourThreshold`,
  `Papers.arxiv_2610_29151.isPrunedStep`,
  `Papers.arxiv_2610_29151.not_pruneVertexRepeat_iff_isPath_cons`,
  `Papers.arxiv_2610_29151.pruneCostBound_iff`,
  `Papers.arxiv_2610_29151.not_pruneCostBound_of_comp_le`,
  `Papers.arxiv_2610_29151.walkDetouredness_cons_eq_foldl`,
  `Papers.arxiv_2610_29151.not_pruneDetourThreshold_of_comp_le`.
* Recursive DFS and found-path multiset (`Algorithm 1.1`): `Papers.arxiv_2610_29151.prunedDFS`,
  `Papers.arxiv_2610_29151.prunedDFSPaths`, `Papers.arxiv_2610_29151.prunedDFSPaths_nodup`,
  `Papers.arxiv_2610_29151.prunedDFS_exact_enumeration`,
  `Papers.arxiv_2610_29151.prunedDFS_nil_fst_eq_totalWeight`,
  `Papers.arxiv_2610_29151.prunedDFS_nil_snd_eq_linkWeight`.
* Link-based BCM-LDT loading (`Algorithm 1`) and scaling invariance:
  `Papers.arxiv_2610_29151.odLoadingAlg`, `Papers.arxiv_2610_29151.bcmLdtLoadingAlg`,
  `Papers.arxiv_2610_29151.odLoadingAlg_eq_odLoading`,
  `Papers.arxiv_2610_29151.bcmLdtLoadingAlg_eq_linkLoading`,
  `Papers.arxiv_2610_29151.choiceProb_eq_div_scale`,
  `Papers.arxiv_2610_29151.odLoading_eq_div_scale`,
  `Papers.arxiv_2610_29151.linkLoading_eq_sum_div_scale`,
  `Papers.arxiv_2610_29151.bcmLdtLoadingAlg_eq_div_scale`.

## Source correspondence

Compiled statements in `bcmldt.tex` (`arXiv:2610.29151`):
* Section 2 (`\label{sec:loading}`, criteria `(C1)`–`(C3)`):
  `Papers.arxiv_2610_29151.pruneVertexRepeat`, `Papers.arxiv_2610_29151.pruneCostBound`,
  `Papers.arxiv_2610_29151.pruneDetourThreshold`, `Papers.arxiv_2610_29151.isPrunedStep`.
* Algorithm 1.1: `Papers.arxiv_2610_29151.prunedDFS`,
  `Papers.arxiv_2610_29151.walkDetouredness_cons_eq_foldl`,
  `Papers.arxiv_2610_29151.prunedDFS_nil_fst_eq_totalWeight`,
  `Papers.arxiv_2610_29151.prunedDFS_nil_snd_eq_linkWeight`.
* Algorithm 1: `Papers.arxiv_2610_29151.odLoadingAlg`,
  `Papers.arxiv_2610_29151.bcmLdtLoadingAlg`,
  `Papers.arxiv_2610_29151.bcmLdtLoadingAlg_eq_linkLoading`.
* Section 2 overflow-avoidance scaling footnote (line 113):
  `Papers.arxiv_2610_29151.choiceProb_eq_div_scale`,
  `Papers.arxiv_2610_29151.odLoading_eq_div_scale`,
  `Papers.arxiv_2610_29151.linkLoading_eq_sum_div_scale`,
  `Papers.arxiv_2610_29151.bcmLdtLoadingAlg_eq_div_scale`.
* Appendix A (`\label{app:proof}` Lemma): `Papers.arxiv_2610_29151.prunedDFSPaths`,
  `Papers.arxiv_2610_29151.prunedDFSPaths_nodup`,
  `Papers.arxiv_2610_29151.prunedDFS_exact_enumeration`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29151

universe u v

/-! ### Pruning criteria `(C1)`–`(C3)` and prefix monotonicity -/

section PruningCriteria

variable {V : Type u} {Q : V → V → Type v}

/-- Criterion `(C1)`: candidate next node `j` already appears in prefix `p`. -/
def pruneVertexRepeat {r w : V} (p : TauCeti.ArrowWalk Q r w) (j : V) : Prop :=
  j ∈ p.vertices

theorem pruneVertexRepeat_def {r w : V} (p : TauCeti.ArrowWalk Q r w) (j : V) :
    pruneVertexRepeat p j ↔ j ∈ p.vertices := Iff.rfl

@[simp, grind =]
theorem pruneVertexRepeat_iff {r w : V} (p : TauCeti.ArrowWalk Q r w) (j : V) :
    pruneVertexRepeat p j ↔ j ∈ p.vertices := Iff.rfl

/-- Criterion `(C1)` fails on extending a simple prefix `p` by arrow `e : Q w j` if and only if
the extended walk `p.cons e` remains a simple directed path. -/
theorem not_pruneVertexRepeat_iff_isPath_cons {r w j : V} {p : TauCeti.ArrowWalk Q r w}
    (hp : p.IsPath) (e : Q w j) :
    ¬ pruneVertexRepeat p j ↔ (p.cons e).IsPath := by
  rw [pruneVertexRepeat_iff, TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
    List.concat_eq_append, List.nodup_append]
  have hpnd : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  simp only [hpnd, List.nodup_singleton, List.mem_singleton, true_and]
  constructor
  · intro hnot a ha b hb hab
    subst hb
    subst hab
    exact hnot ha
  · intro h hj
    exact h j hj j rfl rfl

/-- Criterion `(C2)` in `WithTop ℝ`: `↑(τ * d_w) < ↑(walkCost t p) + d(v, s)`, automatically
pruning whenever destination `s` is unreachable from `v` (`shortestPathCompletion t v s = ⊤`). -/
noncomputable def pruneCostBound (τ : ℝ) (t : TauCeti.Assignment Q ℝ) {r v : V} (s : V)
    (p : TauCeti.ArrowWalk Q r v) : Prop :=
  ((τ * TauCeti.shortestPathCost t r s : ℝ) : WithTop ℝ) <
    ((TauCeti.walkCost t p : ℝ) : WithTop ℝ) + TauCeti.shortestPathCompletion t v s

theorem pruneCostBound_def (τ : ℝ) (t : TauCeti.Assignment Q ℝ) {r v : V} (s : V)
    (p : TauCeti.ArrowWalk Q r v) :
    pruneCostBound τ t s p ↔
      ((τ * TauCeti.shortestPathCost t r s : ℝ) : WithTop ℝ) <
        ((TauCeti.walkCost t p : ℝ) : WithTop ℝ) + TauCeti.shortestPathCompletion t v s :=
  Iff.rfl

@[simp, grind =]
theorem pruneCostBound_cons (τ : ℝ) (t : TauCeti.Assignment Q ℝ) {r w j : V} (s : V)
    (p : TauCeti.ArrowWalk Q r w) (e : Q w j) :
    pruneCostBound τ t s (p.cons e) ↔
      ((τ * TauCeti.shortestPathCost t r s : ℝ) : WithTop ℝ) <
        ((TauCeti.walkCost t p + t e : ℝ) : WithTop ℝ) +
          TauCeti.shortestPathCompletion t j s := by
  rw [pruneCostBound_def, TauCeti.walkCost_cons]

/-- Criterion `(C3)`: local detouredness of prefix `p` strictly exceeds threshold `γ`. -/
noncomputable def pruneDetourThreshold (γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r v : V}
    (p : TauCeti.ArrowWalk Q r v) : Prop :=
  γ < walkDetouredness t p

theorem pruneDetourThreshold_def (γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r v : V}
    (p : TauCeti.ArrowWalk Q r v) :
    pruneDetourThreshold γ t p ↔ γ < walkDetouredness t p := Iff.rfl

@[simp, grind =]
theorem pruneDetourThreshold_iff (γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r v : V}
    (p : TauCeti.ArrowWalk Q r v) :
    pruneDetourThreshold γ t p ↔ γ < walkDetouredness t p := Iff.rfl

private lemma foldl_max_eq_max_init {α : Type*} (f : α → ℝ) (l : List α) (a b : ℝ) :
    l.foldl (fun acc x ↦ max acc (f x)) (max a b) =
      max a (l.foldl (fun acc x ↦ max acc (f x)) b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, max_assoc, ih]

private lemma foldl_max_init_nonneg {α : Type*} (f : α → ℝ) (l : List α) {a : ℝ} (ha : 0 ≤ a) :
    l.foldl (fun acc x ↦ max acc (f x)) a =
      max a (l.foldl (fun acc x ↦ max acc (f x)) 0) := by
  have hmax : max a 0 = a := max_eq_left ha
  conv_lhs => rw [← hmax]
  exact foldl_max_eq_max_init f l a 0

/-- Exact incremental Step 3.3 update formula for `walkDetouredness` along `p.cons e`:
folding `max` starting from `walkDetouredness t p` equals `walkDetouredness t (p.cons e)`. -/
theorem walkDetouredness_cons_eq_foldl (t : TauCeti.Assignment Q ℝ) {r w j : V}
    (p : TauCeti.ArrowWalk Q r w) (e : Q w j) :
    walkDetouredness t (p.cons e) =
      (walkSuffixes p).foldl (fun acc seg ↦ max acc (detourRatio t (seg.2.cons e)))
        (walkDetouredness t p) := by
  rw [walkDetouredness_cons]
  exact (foldl_max_init_nonneg _ _ (walkDetouredness_nonneg t p)).symm

/-- Criterion `(C3)` on `p.cons e` expressed via the Step 3.3 suffix fold. -/
theorem pruneDetourThreshold_cons_iff (γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r w j : V}
    (p : TauCeti.ArrowWalk Q r w) (e : Q w j) :
    pruneDetourThreshold γ t (p.cons e) ↔
      γ < max (walkDetouredness t p)
        ((walkSuffixes p).foldl (fun acc seg ↦ max acc (detourRatio t (seg.2.cons e))) 0) := by
  rw [pruneDetourThreshold_iff, walkDetouredness_cons]

/-- Criterion `(C3)` is monotone under extending a walk by one arrow. -/
theorem pruneDetourThreshold_mono_cons {γ : ℝ} {t : TauCeti.Assignment Q ℝ} {r w j : V}
    {p : TauCeti.ArrowWalk Q r w} (e : Q w j) (h : pruneDetourThreshold γ t p) :
    pruneDetourThreshold γ t (p.cons e) :=
  lt_of_lt_of_le h (walkDetouredness_mono_cons t p e)

/-- Criterion `(C3)` is monotone under walk concatenation on the right. -/
theorem pruneDetourThreshold_mono_comp_left {γ : ℝ} {t : TauCeti.Assignment Q ℝ} {r v s : V}
    {p : TauCeti.ArrowWalk Q r v} (q : TauCeti.ArrowWalk Q v s) (h : pruneDetourThreshold γ t p) :
    pruneDetourThreshold γ t (p.comp q) :=
  lt_of_lt_of_le h (walkDetouredness_mono_comp_left t p q)

/-- If a completed walk `p.comp q` satisfies `walkDetouredness t (p.comp q) ≤ γ`, then `(C3)`
fails at prefix `p`. -/
theorem not_pruneDetourThreshold_of_comp_le {γ : ℝ} {t : TauCeti.Assignment Q ℝ} {r v s : V}
    (p : TauCeti.ArrowWalk Q r v) (q : TauCeti.ArrowWalk Q v s)
    (hle : walkDetouredness t (p.comp q) ≤ γ) : ¬ pruneDetourThreshold γ t p :=
  not_lt.mpr ((walkDetouredness_mono_comp_left t p q).trans hle)

/-- Strict-bound form of `(C3)` prefix monotonicity: `walkDetouredness t (p.comp q) < γ` implies
`¬ pruneDetourThreshold γ t p`. -/
theorem not_pruneDetourThreshold_of_comp_lt {γ : ℝ} {t : TauCeti.Assignment Q ℝ} {r v s : V}
    (p : TauCeti.ArrowWalk Q r v) (q : TauCeti.ArrowWalk Q v s)
    (hlt : walkDetouredness t (p.comp q) < γ) : ¬ pruneDetourThreshold γ t p :=
  not_pruneDetourThreshold_of_comp_le p q hlt.le

/-- Combined pruning condition `(C1) ∨ (C2) ∨ (C3)` when testing arrow `e : Q w j` from prefix
`p : ArrowWalk Q r w` toward destination `s`. -/
noncomputable def isPrunedStep (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r w j : V} (s : V)
    (p : TauCeti.ArrowWalk Q r w) (e : Q w j) : Prop :=
  pruneVertexRepeat p j ∨ pruneCostBound τ t s (p.cons e) ∨ pruneDetourThreshold γ t (p.cons e)

theorem isPrunedStep_def (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r w j : V} (s : V)
    (p : TauCeti.ArrowWalk Q r w) (e : Q w j) :
    isPrunedStep τ γ t s p e ↔
      pruneVertexRepeat p j ∨ pruneCostBound τ t s (p.cons e) ∨
        pruneDetourThreshold γ t (p.cons e) := Iff.rfl

theorem not_isPrunedStep_iff (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r w j : V} (s : V)
    (p : TauCeti.ArrowWalk Q r w) (e : Q w j) :
    ¬ isPrunedStep τ γ t s p e ↔
      ¬ pruneVertexRepeat p j ∧ ¬ pruneCostBound τ t s (p.cons e) ∧
        ¬ pruneDetourThreshold γ t (p.cons e) := by
  rw [isPrunedStep_def, not_or, not_or]

section FiniteCostPruning

variable [Finite V] [∀ u v, Finite (Q u v)]

/-- When `s` is unreachable from `v`, `(C2)` holds automatically in `WithTop ℝ` under `0 ≤ t`. -/
theorem pruneCostBound_of_not_nonempty (τ : ℝ) {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r v : V} (s : V) (hunreach : ¬ Nonempty (TauCeti.ArrowWalk Q v s))
    (p : TauCeti.ArrowWalk Q r v) : pruneCostBound τ t s p := by
  rw [pruneCostBound_def]
  have htop : TauCeti.shortestPathCompletion t v s = ⊤ := by
    by_contra hne
    exact hunreach ((TauCeti.shortestPathCompletion_ne_top_iff ht).mp hne)
  rw [htop, WithTop.add_top]
  exact WithTop.coe_lt_top _

/-- When `s` is reachable from `v`, `(C2)` in `WithTop ℝ` is equivalent to the real inequality
`τ * shortestPathCost t r s < walkCost t p + shortestPathCost t v s`. -/
theorem pruneCostBound_iff_of_nonempty (τ : ℝ) {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r v : V} (s : V) (hreach : Nonempty (TauCeti.ArrowWalk Q v s))
    (p : TauCeti.ArrowWalk Q r v) :
    pruneCostBound τ t s p ↔
      τ * TauCeti.shortestPathCost t r s <
        TauCeti.walkCost t p + TauCeti.shortestPathCost t v s := by
  rw [pruneCostBound_def, ← TauCeti.coe_shortestPathCost_of_nonempty ht hreach,
    ← WithTop.coe_add, WithTop.coe_lt_coe]

/-- Full characterization of `(C2)` without reachability assumptions: either `s` is unreachable from
`v`, or `τ * shortestPathCost t r s < walkCost t p + shortestPathCost t v s`. -/
theorem pruneCostBound_iff (τ : ℝ) {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r v : V} (s : V) (p : TauCeti.ArrowWalk Q r v) :
    pruneCostBound τ t s p ↔
      ¬ Nonempty (TauCeti.ArrowWalk Q v s) ∨
        τ * TauCeti.shortestPathCost t r s <
          TauCeti.walkCost t p + TauCeti.shortestPathCost t v s := by
  by_cases hreach : Nonempty (TauCeti.ArrowWalk Q v s)
  · simp [pruneCostBound_iff_of_nonempty τ ht s hreach p, hreach]
  · simp [pruneCostBound_of_not_nonempty τ ht s hreach p, hreach]

/-- At the destination `v = s`, `(C2)` simplifies to `τ * shortestPathCost t r s < walkCost t p`. -/
theorem pruneCostBound_dest_iff (τ : ℝ) {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r s : V} (p : TauCeti.ArrowWalk Q r s) :
    pruneCostBound τ t s p ↔ τ * TauCeti.shortestPathCost t r s < TauCeti.walkCost t p := by
  rw [pruneCostBound_iff_of_nonempty τ ht s ⟨TauCeti.ArrowWalk.nil s⟩ p,
    TauCeti.shortestPathCost_self ht s, add_zero]

/-- Under `0 ≤ t`, prefix cost plus completion to `s` never exceeds the cost of any completed walk
`p.comp q`. -/
theorem add_shortestPathCompletion_le_walkCost_comp {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r v s : V} (p : TauCeti.ArrowWalk Q r v) (q : TauCeti.ArrowWalk Q v s) :
    ((TauCeti.walkCost t p : ℝ) : WithTop ℝ) + TauCeti.shortestPathCompletion t v s ≤
      ((TauCeti.walkCost t (p.comp q) : ℝ) : WithTop ℝ) := by
  rw [TauCeti.walkCost_comp, WithTop.coe_add]
  exact add_le_add le_rfl (TauCeti.shortestPathCompletion_le_walkCost ht q)

/-- Under `0 ≤ t`, `(C2)` is monotone along extending a walk by one arrow `e`. -/
theorem pruneCostBound_mono_cons {τ : ℝ} {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r w j : V} (s : V) {p : TauCeti.ArrowWalk Q r w} (e : Q w j)
    (h : pruneCostBound τ t s p) : pruneCostBound τ t s (p.cons e) := by
  rw [pruneCostBound_def] at h ⊢
  refine lt_of_lt_of_le h ?_
  have htri : TauCeti.shortestPathCompletion t w s ≤
      (t e : WithTop ℝ) + TauCeti.shortestPathCompletion t j s :=
    (TauCeti.shortestPathCompletion_triangle ht w j s).trans
      (add_le_add (TauCeti.shortestPathCompletion_le_arrow ht e) le_rfl)
  calc
    ((TauCeti.walkCost t p : ℝ) : WithTop ℝ) + TauCeti.shortestPathCompletion t w s
        ≤ ((TauCeti.walkCost t p : ℝ) : WithTop ℝ) +
          ((t e : WithTop ℝ) + TauCeti.shortestPathCompletion t j s) := add_le_add le_rfl htri
    _ = ((TauCeti.walkCost t (p.cons e) : ℝ) : WithTop ℝ) +
          TauCeti.shortestPathCompletion t j s := by
      rw [TauCeti.walkCost_cons, WithTop.coe_add, add_assoc]

/-- Under `0 ≤ t`, `(C2)` is monotone under walk concatenation on the right. -/
theorem pruneCostBound_mono_comp_left {τ : ℝ} {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r v s : V} {p : TauCeti.ArrowWalk Q r v} (q : TauCeti.ArrowWalk Q v s)
    (h : pruneCostBound τ t s p) : pruneCostBound τ t s (p.comp q) := by
  rw [pruneCostBound_def] at h ⊢
  refine lt_of_lt_of_le (lt_of_lt_of_le h (add_shortestPathCompletion_le_walkCost_comp ht p q)) ?_
  exact le_add_of_nonneg_right (TauCeti.shortestPathCompletion_nonneg ht s s)

/-- Under `0 ≤ t`, if `walkCost t (p.comp q) ≤ τ * shortestPathCost t r s`, then `(C2)` fails at
prefix `p`. -/
theorem not_pruneCostBound_of_comp_le {τ : ℝ} {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r v s : V} (p : TauCeti.ArrowWalk Q r v) (q : TauCeti.ArrowWalk Q v s)
    (hle : TauCeti.walkCost t (p.comp q) ≤ τ * TauCeti.shortestPathCost t r s) :
    ¬ pruneCostBound τ t s p := by
  rw [pruneCostBound_def, not_lt]
  exact (add_shortestPathCompletion_le_walkCost_comp ht p q).trans (WithTop.coe_le_coe.mpr hle)

/-- Strict-bound form of `(C2)` prefix monotonicity: under `0 ≤ t`,
`walkCost t (p.comp q) < τ * shortestPathCost t r s` implies `¬ pruneCostBound τ t s p`. -/
theorem not_pruneCostBound_of_comp_lt {τ : ℝ} {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r v s : V} (p : TauCeti.ArrowWalk Q r v) (q : TauCeti.ArrowWalk Q v s)
    (hlt : TauCeti.walkCost t (p.comp q) < τ * TauCeti.shortestPathCost t r s) :
    ¬ pruneCostBound τ t s p :=
  not_pruneCostBound_of_comp_le ht p q hlt.le

/-- Under `0 < θ₁`, `0 < θ₂`, and `0 ≤ t`, any simple path `k` extending a pruned step `(p, e)`
receives zero weight `pathWeight θ₁ θ₂ τ γ t k = 0`. -/
theorem pathWeight_eq_zero_of_isPrunedStep_comp {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {r w j s : V}
    {p : TauCeti.ArrowWalk Q r w} {e : Q w j} (q : TauCeti.ArrowWalk Q j s)
    (k : TauCeti.SimplePath Q r s) (hk : k.1 = (p.cons e).comp q)
    (hpr : isPrunedStep τ γ t s p e) :
    pathWeight θ₁ θ₂ τ γ t k = 0 := by
  rw [pathWeight_eq_zero_iff hθ₁ hθ₂]
  rcases hpr with hc1 | hc2 | hc3
  · exfalso
    have hp_path : p.IsPath := ((hk ▸ k.2).of_comp_left).of_cons
    exact (not_pruneVertexRepeat_iff_isPath_cons hp_path e).mpr (hk ▸ k.2).of_comp_left hc1
  · left
    have hc2' : pruneCostBound τ t s k.1 := hk ▸ pruneCostBound_mono_comp_left ht q hc2
    exact ((pruneCostBound_dest_iff τ ht k.1).mp hc2').le
  · right
    have hc3' : pruneDetourThreshold γ t k.1 := hk ▸ pruneDetourThreshold_mono_comp_left q hc3
    rw [localDetouredness_eq]
    rw [pruneDetourThreshold_iff] at hc3'
    exact hc3'.le

/-- Under `0 < θ₁`, `0 < θ₂`, and `0 ≤ t`, no step `(p, e)` along a positive-weight simple path
`k` is pruned by `(C1)`–`(C3)`. -/
theorem not_isPrunedStep_of_pathWeight_pos {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {r w j s : V}
    {p : TauCeti.ArrowWalk Q r w} {e : Q w j} (q : TauCeti.ArrowWalk Q j s)
    {k : TauCeti.SimplePath Q r s} (hk : k.1 = (p.cons e).comp q)
    (hpos : 0 < pathWeight θ₁ θ₂ τ γ t k) :
    ¬ isPrunedStep τ γ t s p e :=
  fun hpr ↦ hpos.ne' (pathWeight_eq_zero_of_isPrunedStep_comp hθ₁ hθ₂ ht q k hk hpr)

end FiniteCostPruning

end PruningCriteria

/-! ### Recursive Algorithm 1.1 (`prunedDFS`) and exact path enumeration -/

section Algorithm11

variable {V : Type u} {Q : V → V → Type v}

private lemma exists_first_arrow_of_length_pos {w s : V} (q : TauCeti.ArrowWalk Q w s)
    (hq : 0 < q.length) :
    ∃ (j : V) (e : Q w j) (q' : TauCeti.ArrowWalk Q j s),
      q = ((TauCeti.ArrowWalk.nil w).cons e).comp q' := by
  induction q with
  | nil => simp at hq
  | @cons u v q₀ e ih =>
    change TauCeti.ArrowWalk Q w u at q₀
    change Q u v at e
    rcases Nat.eq_zero_or_pos q₀.length with h0 | hpos
    · have hwu : w = u := @Quiver.Path.eq_of_length_zero V ⟨Q⟩ w u q₀ h0
      subst hwu
      have hnil : q₀ = TauCeti.ArrowWalk.nil w :=
        @Quiver.Path.eq_nil_of_length_zero V ⟨Q⟩ w q₀ h0
      subst hnil
      exact ⟨v, e, TauCeti.ArrowWalk.nil v, rfl⟩
    · obtain ⟨j, e', q', hq₀⟩ := ih hpos
      refine ⟨j, e', q'.cons e, ?_⟩
      change TauCeti.ArrowWalk.cons q₀ e = (((TauCeti.ArrowWalk.nil w).cons e').comp q').cons e
      rw [hq₀]

private lemma exists_first_arrow_of_ne {w s : V} (hws : w ≠ s) (q : TauCeti.ArrowWalk Q w s) :
    ∃ (j : V) (e : Q w j) (q' : TauCeti.ArrowWalk Q j s),
      q = ((TauCeti.ArrowWalk.nil w).cons e).comp q' := by
  refine exists_first_arrow_of_length_pos q ?_
  by_contra h0
  exact hws (@Quiver.Path.eq_of_length_zero V ⟨Q⟩ w s q (Nat.eq_zero_of_not_pos h0))

private lemma comp_nil_cons_comp {r w j s : V} (p : TauCeti.ArrowWalk Q r w) (e : Q w j)
    (q : TauCeti.ArrowWalk Q j s) :
    p.comp (((TauCeti.ArrowWalk.nil w).cons e).comp q) = (p.cons e).comp q := by
  induction q with
  | nil => rfl
  | cons q' a ih =>
    change (p.comp (((TauCeti.ArrowWalk.nil w).cons e).comp q')).cons a =
      ((p.cons e).comp q').cons a
    rw [ih]

private lemma arrow_eq_of_cons_comp_eq {r w j₁ j₂ s : V} {p : TauCeti.ArrowWalk Q r w}
    {e₁ : Q w j₁} {q₁ : TauCeti.ArrowWalk Q j₁ s}
    {e₂ : Q w j₂} {q₂ : TauCeti.ArrowWalk Q j₂ s}
    (heq : (p.cons e₁).comp q₁ = (p.cons e₂).comp q₂) :
    (⟨w, j₁, e₁⟩ : Σ x y, Q x y) = ⟨w, j₂, e₂⟩ := by
  have harrows := congrArg TauCeti.ArrowWalk.arrows heq
  simp only [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons, List.append_assoc,
    List.singleton_append] at harrows
  exact (List.cons.inj (List.append_cancel_left harrows)).1

private lemma notMem_dropLast_cons {r w j s : V} {p : TauCeti.ArrowWalk Q r w}
    (hs : s ∉ p.vertices.dropLast) (hws : w ≠ s) (e : Q w j) :
    s ∉ (p.cons e).vertices.dropLast := by
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
  intro hmem
  have hend : p.vertices.dropLast ++ [w] = p.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ r w p
  rw [← hend, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hdl | rfl
  · exact hs hdl
  · exact hws rfl

private lemma multiset_sum_map_add {α : Type*} (m : Multiset α) (f g : α → ℝ) :
    (m.map f).sum + (m.map g).sum = (m.map fun x ↦ f x + g x).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ← ih]
    abel

private lemma arrow_contrib_add_of_cons_comp {r w j s u v : V} {p : TauCeti.ArrowWalk Q r w}
    {e : Q w j} {q : TauCeti.ArrowWalk Q j s} (k : TauCeti.SimplePath Q r s)
    (hk : k.1 = (p.cons e).comp q) (a : Q u v) (wt : ℝ) :
    by classical
    exact (if (⟨u, v, a⟩ : Σ x y, Q x y) ∈ k.1.arrows ∧
          (⟨u, v, a⟩ : Σ x y, Q x y) ∉ (p.cons e).arrows then wt else 0) +
        (if (⟨u, v, a⟩ : Σ x y, Q x y) = ⟨w, j, e⟩ then wt else 0) =
      if (⟨u, v, a⟩ : Σ x y, Q x y) ∈ k.1.arrows ∧
        (⟨u, v, a⟩ : Σ x y, Q x y) ∉ p.arrows then wt else 0 := by
  classical
  have hk_nd : k.1.arrows.Nodup := k.2.nodup_arrows
  have harrows : k.1.arrows = p.arrows ++ (⟨w, j, e⟩ :: q.arrows) := by
    rw [hk, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons, List.append_assoc,
      List.singleton_append]
  have he_mem_k : (⟨w, j, e⟩ : Σ x y, Q x y) ∈ k.1.arrows := by
    rw [harrows]; exact List.mem_append_right _ List.mem_cons_self
  have he_not_p : (⟨w, j, e⟩ : Σ x y, Q x y) ∉ p.arrows := by
    rw [harrows, List.nodup_append] at hk_nd
    intro hmem
    exact hk_nd.2.2 _ hmem _ List.mem_cons_self rfl
  by_cases heq : (⟨u, v, a⟩ : Σ x y, Q x y) = ⟨w, j, e⟩
  · have hmem_cons : (⟨w, j, e⟩ : Σ x y, Q x y) ∈ (p.cons e).arrows := by
      rw [TauCeti.ArrowWalk.arrows_cons]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    simp only [heq, hmem_cons, not_true_eq_false, and_false, ↓reduceIte, he_mem_k, he_not_p,
      not_false_eq_true, and_self, zero_add]
  · have hmem_iff : (⟨u, v, a⟩ : Σ x y, Q x y) ∈ (p.cons e).arrows ↔
        (⟨u, v, a⟩ : Σ x y, Q x y) ∈ p.arrows := by
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
      exact ⟨fun h ↦ h.elim id fun h' ↦ False.elim (heq h'), Or.inl⟩
    simp only [heq, ↓reduceIte, add_zero, hmem_iff]

section FiniteAlgo

variable [Finite V] [∀ u v, Finite (Q u v)]

omit [∀ u v, Finite (Q u v)] in
private lemma length_lt_card_of_isPath {r w : V} {p : TauCeti.ArrowWalk Q r w} (hp : p.IsPath) :
    let _ := Fintype.ofFinite V
    p.length < Fintype.card V := by
  let _ := Fintype.ofFinite V
  have hcard : p.vertices.length ≤ Fintype.card V :=
    ((TauCeti.ArrowWalk.isPath_def p).mp hp).length_le_card
  have hlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨Q⟩ r w p
  omega

omit [∀ u v, Finite (Q u v)] in
private lemma card_sub_length_eq_succ {r w : V} {p : TauCeti.ArrowWalk Q r w} (hp : p.IsPath) :
    let _ := Fintype.ofFinite V
    Fintype.card V - p.length = (Fintype.card V - (p.length + 1)) + 1 := by
  let _ := Fintype.ofFinite V
  have hlt := length_lt_card_of_isPath hp
  omega

/-- Fuel-indexed recursion kernel for `prunedDFS`. -/
noncomputable def prunedDFSFuel (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    ℕ → ∀ {w : V}, TauCeti.ArrowWalk Q r w → ℝ → ℝ → ℝ × TauCeti.Assignment Q ℝ
  | 0, _, _, _, _ => (0, 0)
  | fuel + 1, w, p, C, φ => by
    classical
    let instV : Fintype V := Fintype.ofFinite V
    let instQ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
    exact
      if w = s then
        (max (Real.exp (-θ₁ * (C - τ * TauCeti.shortestPathCost t r s)) - 1) 0 *
          max (Real.exp (-θ₂ * (φ - γ)) - 1) 0, 0)
      else
        ∑ j : V, ∑ e : Q w j,
          let C' := C + t e
          let φ' := (walkSuffixes p).foldl
            (fun acc seg ↦ max acc (detourRatio t (seg.2.cons e))) φ
          if ¬ pruneVertexRepeat p j ∧
              ¬ ((↑(τ * TauCeti.shortestPathCost t r s) : WithTop ℝ) <
                ((C' : ℝ) : WithTop ℝ) + TauCeti.shortestPathCompletion t j s) ∧
              ¬ γ < φ' then
            let res := prunedDFSFuel θ₁ θ₂ τ γ t r s fuel (p.cons e) C' φ'
            (res.1, res.2 + TauCeti.Assignment.single e res.1)
          else
            (0, 0)

/-- Recursive link-based pruned depth-first search (`Algorithm 1.1`): given a
prefix `p : ArrowWalk Q r w`, its accumulated cost `C`, and its local detouredness `φ`, explores
all extensions not pruned by `(C1)`–`(C3)` and returns the pair `(σ, ΔΠ)` of total continuation
weight `σ` and link-weight increments `ΔΠ`. -/
noncomputable def prunedDFS (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {w : V} (p : TauCeti.ArrowWalk Q r w) (C φ : ℝ) : ℝ × TauCeti.Assignment Q ℝ :=
  let _ : Fintype V := Fintype.ofFinite V
  prunedDFSFuel θ₁ θ₂ τ γ t r s (Fintype.card V - p.length) p C φ

theorem prunedDFS_def (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {w : V} (p : TauCeti.ArrowWalk Q r w) (C φ : ℝ) :
    prunedDFS θ₁ θ₂ τ γ t r s p C φ =
      let _ : Fintype V := Fintype.ofFinite V
      prunedDFSFuel θ₁ θ₂ τ γ t r s (Fintype.card V - p.length) p C φ := rfl

/-- Fuel-indexed recursion kernel for `prunedDFSPaths`. -/
noncomputable def prunedDFSPathsFuel (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    ℕ → ∀ {w : V}, TauCeti.ArrowWalk Q r w → ℝ → ℝ → Multiset (TauCeti.SimplePath Q r s)
  | 0, _, _, _, _ => 0
  | fuel + 1, w, p, C, φ => by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
    exact
      if hws : w = s then
        match hws with
        | rfl =>
          if hp : p.IsPath then {⟨p, hp⟩} else 0
      else
        Finset.univ.val.bind fun j : V ↦
          Finset.univ.val.bind fun e : Q w j ↦
            let C' := C + t e
            let φ' := (walkSuffixes p).foldl
              (fun acc seg ↦ max acc (detourRatio t (seg.2.cons e))) φ
            if ¬ pruneVertexRepeat p j ∧
                ¬ ((↑(τ * TauCeti.shortestPathCost t r s) : WithTop ℝ) <
                  ((C' : ℝ) : WithTop ℝ) + TauCeti.shortestPathCompletion t j s) ∧
                ¬ γ < φ' then
              prunedDFSPathsFuel τ γ t r s fuel (p.cons e) C' φ'
            else
              0

/-- Multiset of simple `r`–`s` paths found by the pruned DFS with criteria `(C1)`–`(C3)` starting
from prefix `(p, C, φ)`. -/
noncomputable def prunedDFSPaths (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {w : V} (p : TauCeti.ArrowWalk Q r w) (C φ : ℝ) : Multiset (TauCeti.SimplePath Q r s) :=
  let _ : Fintype V := Fintype.ofFinite V
  prunedDFSPathsFuel τ γ t r s (Fintype.card V - p.length) p C φ

theorem prunedDFSPaths_def (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {w : V} (p : TauCeti.ArrowWalk Q r w) (C φ : ℝ) :
    prunedDFSPaths τ γ t r s p C φ =
      let _ : Fintype V := Fintype.ofFinite V
      prunedDFSPathsFuel τ γ t r s (Fintype.card V - p.length) p C φ := rfl

/-- Step 1 base case of `prunedDFS` at destination `s`: returns the path weight `(π(C, φ), 0)`. -/
theorem prunedDFS_at_dest (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {p : TauCeti.ArrowWalk Q r s} (hp : p.IsPath) (C φ : ℝ) :
    prunedDFS θ₁ θ₂ τ γ t r s p C φ =
      (max (Real.exp (-θ₁ * (C - τ * TauCeti.shortestPathCost t r s)) - 1) 0 *
        max (Real.exp (-θ₂ * (φ - γ)) - 1) 0, 0) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [prunedDFS_def]
  dsimp only
  rw [card_sub_length_eq_succ hp]
  simp [prunedDFSFuel]

/-- Step 2–3 recursive equation of `prunedDFS` for a simple prefix `p` ending at `w ≠ s`. -/
theorem prunedDFS_eq_sum_of_ne (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {w : V} {p : TauCeti.ArrowWalk Q r w} (hp : p.IsPath) (hws : w ≠ s) (C φ : ℝ) :
    prunedDFS θ₁ θ₂ τ γ t r s p C φ = by
      classical
      let _ : Fintype V := Fintype.ofFinite V
      let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
      exact ∑ j : V, ∑ e : Q w j,
        let C' := C + t e
        let φ' := (walkSuffixes p).foldl
          (fun acc seg ↦ max acc (detourRatio t (seg.2.cons e))) φ
        if ¬ pruneVertexRepeat p j ∧
            ¬ ((↑(τ * TauCeti.shortestPathCost t r s) : WithTop ℝ) <
              ((C' : ℝ) : WithTop ℝ) + TauCeti.shortestPathCompletion t j s) ∧
            ¬ γ < φ' then
          let res := prunedDFS θ₁ θ₂ τ γ t r s (p.cons e) C' φ'
          (res.1, res.2 + TauCeti.Assignment.single e res.1)
        else
          (0, 0) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [prunedDFS_def]
  dsimp only
  rw [card_sub_length_eq_succ hp]
  simp only [prunedDFSFuel, hws, ↓reduceIte]
  rfl

/-- Base case of `prunedDFSPaths` when the simple prefix `p` reaches destination `s`. -/
theorem prunedDFSPaths_at_dest (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {p : TauCeti.ArrowWalk Q r s} (hp : p.IsPath) (C φ : ℝ) :
    prunedDFSPaths τ γ t r s p C φ = {⟨p, hp⟩} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [prunedDFSPaths_def]
  dsimp only
  rw [card_sub_length_eq_succ hp]
  simp [prunedDFSPathsFuel, hp]

/-- Recursive bind equation of `prunedDFSPaths` for a simple prefix `p` ending at `w ≠ s`. -/
theorem prunedDFSPaths_eq_bind_of_ne (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {w : V} {p : TauCeti.ArrowWalk Q r w} (hp : p.IsPath) (hws : w ≠ s) (C φ : ℝ) :
    prunedDFSPaths τ γ t r s p C φ = by
      classical
      let _ : Fintype V := Fintype.ofFinite V
      let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
      exact Finset.univ.val.bind fun j : V ↦
        Finset.univ.val.bind fun e : Q w j ↦
          let C' := C + t e
          let φ' := (walkSuffixes p).foldl
            (fun acc seg ↦ max acc (detourRatio t (seg.2.cons e))) φ
          if ¬ pruneVertexRepeat p j ∧
              ¬ ((↑(τ * TauCeti.shortestPathCost t r s) : WithTop ℝ) <
                ((C' : ℝ) : WithTop ℝ) + TauCeti.shortestPathCompletion t j s) ∧
              ¬ γ < φ' then
            prunedDFSPaths τ γ t r s (p.cons e) C' φ'
          else 0 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [prunedDFSPaths_def]
  dsimp only
  rw [card_sub_length_eq_succ hp]
  simp only [prunedDFSPathsFuel, hws, ↓reduceDIte]
  rfl

private lemma prunedDFSPathsFuel_mem_extends (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    ∀ (fuel : ℕ) {w : V} (p : TauCeti.ArrowWalk Q r w) (C φ : ℝ)
      {k : TauCeti.SimplePath Q r s},
      k ∈ prunedDFSPathsFuel τ γ t r s fuel p C φ →
        ∃ q : TauCeti.ArrowWalk Q w s, k.1 = p.comp q
  | 0, _, _, _, _, _, hk => by simp [prunedDFSPathsFuel] at hk
  | fuel + 1, w, p, C, φ, k, hk => by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
    dsimp only [prunedDFSPathsFuel] at hk
    by_cases hws : w = s
    · subst hws
      simp only [↓reduceDIte] at hk
      split_ifs at hk with hp
      · simp only [Multiset.mem_singleton] at hk; subst hk; exact ⟨TauCeti.ArrowWalk.nil w, rfl⟩
      · simp at hk
    · simp only [hws, ↓reduceDIte, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ,
        true_and] at hk
      rcases hk with ⟨j, e, hk_branch⟩
      split_ifs at hk_branch with hcond
      · obtain ⟨q, hq⟩ := prunedDFSPathsFuel_mem_extends τ γ t r s fuel (p.cons e) _ _ hk_branch
        exact ⟨((TauCeti.ArrowWalk.nil w).cons e).comp q, by rw [hq, comp_nil_cons_comp]⟩
      · simp at hk_branch

/-- Every simple path returned by `prunedDFSPaths ... p C φ` is a continuation `p.comp q` of `p`.
-/
theorem mem_prunedDFSPaths_extends {τ γ : ℝ} {t : TauCeti.Assignment Q ℝ} {r s w : V}
    {p : TauCeti.ArrowWalk Q r w} {C φ : ℝ} {k : TauCeti.SimplePath Q r s}
    (hk : k ∈ prunedDFSPaths τ γ t r s p C φ) :
    ∃ q : TauCeti.ArrowWalk Q w s, k.1 = p.comp q :=
  prunedDFSPathsFuel_mem_extends τ γ t r s _ p C φ hk

private lemma prunedDFSPathsFuel_disjoint (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    (fuel : ℕ) {w j₁ j₂ : V} (p : TauCeti.ArrowWalk Q r w) (e₁ : Q w j₁) (e₂ : Q w j₂)
    (C₁ φ₁ C₂ φ₂ : ℝ) (hne : (⟨w, j₁, e₁⟩ : Σ x y, Q x y) ≠ ⟨w, j₂, e₂⟩) :
    Disjoint (prunedDFSPathsFuel τ γ t r s fuel (p.cons e₁) C₁ φ₁)
      (prunedDFSPathsFuel τ γ t r s fuel (p.cons e₂) C₂ φ₂) := by
  rw [Multiset.disjoint_left]
  intro k hk₁ hk₂
  obtain ⟨_, hq₁⟩ := prunedDFSPathsFuel_mem_extends τ γ t r s fuel (p.cons e₁) C₁ φ₁ hk₁
  obtain ⟨_, hq₂⟩ := prunedDFSPathsFuel_mem_extends τ γ t r s fuel (p.cons e₂) C₂ φ₂ hk₂
  exact hne (arrow_eq_of_cons_comp_eq (hq₁.symm.trans hq₂))

private lemma prunedDFSPathsFuel_nodup (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    ∀ (fuel : ℕ) {w : V} (p : TauCeti.ArrowWalk Q r w) (C φ : ℝ),
      (prunedDFSPathsFuel τ γ t r s fuel p C φ).Nodup
  | 0, _, _, _, _ => by simp [prunedDFSPathsFuel]
  | fuel + 1, w, p, C, φ => by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
    dsimp only [prunedDFSPathsFuel]
    by_cases hws : w = s
    · subst hws; simp only [↓reduceDIte]; split_ifs <;> simp
    · simp only [hws, ↓reduceDIte]
      refine Multiset.nodup_bind.mpr ⟨fun j _ ↦ Multiset.nodup_bind.mpr ⟨fun e _ ↦ ?_, ?_⟩, ?_⟩
      · split_ifs
        · exact prunedDFSPathsFuel_nodup τ γ t r s fuel (p.cons e) _ _
        · exact Multiset.nodup_zero
      · refine Multiset.Nodup.pairwise (fun e₁ _ e₂ _ hne ↦ ?_) (Finset.univ (α := Q w j)).nodup
        dsimp only [Function.onFun]
        rw [Multiset.disjoint_left]
        intro k hk₁ hk₂
        split_ifs at hk₁ hk₂
        · exact Multiset.disjoint_left.mp (prunedDFSPathsFuel_disjoint τ γ t r s fuel p e₁ e₂
            _ _ _ _ fun h ↦ hne (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq
              (Sigma.mk.inj_iff.mp h).2)).2)) hk₁ hk₂
        all_goals simp at hk₁ hk₂
      · refine Multiset.Nodup.pairwise (fun j₁ _ j₂ _ hne ↦ ?_) (Finset.univ (α := V)).nodup
        dsimp only [Function.onFun]
        rw [Multiset.disjoint_left]
        intro k hk₁ hk₂
        simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and] at hk₁ hk₂
        rcases hk₁ with ⟨e₁, hk₁⟩; rcases hk₂ with ⟨e₂, hk₂⟩
        split_ifs at hk₁ with h1 <;> split_ifs at hk₂ with h2
        · exact Multiset.disjoint_left.mp (prunedDFSPathsFuel_disjoint τ γ t r s fuel p e₁ e₂
            _ _ _ _ fun h ↦ hne (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).1)
            hk₁ hk₂
        all_goals simp at hk₁ hk₂

/-- Every simple path visited by `prunedDFSPaths` appears at most once (`Nodup`). -/
theorem prunedDFSPaths_nodup (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {w : V} (p : TauCeti.ArrowWalk Q r w) (C φ : ℝ) :
    (prunedDFSPaths τ γ t r s p C φ).Nodup :=
  prunedDFSPathsFuel_nodup τ γ t r s _ p C φ

private lemma prunedDFSPathsFuel_mem_bounds (τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    ∀ (fuel : ℕ) {w : V} (p : TauCeti.ArrowWalk Q r w)
      (_ : w = s → ¬ pruneCostBound τ t s p ∧ ¬ pruneDetourThreshold γ t p)
      {k : TauCeti.SimplePath Q r s},
      k ∈ prunedDFSPathsFuel τ γ t r s fuel p (TauCeti.walkCost t p) (walkDetouredness t p) →
        ¬ pruneCostBound τ t s k.1 ∧ ¬ pruneDetourThreshold γ t k.1
  | 0, _, _, _, _, hk => by simp [prunedDFSPathsFuel] at hk
  | fuel + 1, w, p, hws_pr, k, hk => by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
    dsimp only [prunedDFSPathsFuel] at hk
    by_cases hws : w = s
    · subst hws
      simp only [↓reduceDIte] at hk
      split_ifs at hk with hp
      · simp only [Multiset.mem_singleton] at hk
        subst hk
        exact hws_pr rfl
      · simp at hk
    · simp only [hws, ↓reduceDIte] at hk
      simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and] at hk
      rcases hk with ⟨j, e, hk_branch⟩
      split_ifs at hk_branch with hcond
      · simp only [← TauCeti.walkCost_cons, ← walkDetouredness_cons_eq_foldl] at hcond hk_branch
        have hc2 : ¬ pruneCostBound τ t s (p.cons e) := by
          rw [pruneCostBound_def]; exact hcond.2.1
        have hc3 : ¬ pruneDetourThreshold γ t (p.cons e) := hcond.2.2
        exact prunedDFSPathsFuel_mem_bounds τ γ t r s fuel (p.cons e)
          (fun _ ↦ ⟨hc2, hc3⟩) hk_branch
      · simp at hk_branch

private lemma mem_prunedDFSPathsFuel_of_not_pruned (τ γ : ℝ) {t : TauCeti.Assignment Q ℝ}
    (ht : 0 ≤ t) (r s : V) :
    ∀ (fuel : ℕ) {w : V} (p : TauCeti.ArrowWalk Q r w),
      p.IsPath → s ∉ p.vertices.dropLast →
      (let _ := Fintype.ofFinite V; Fintype.card V - p.length ≤ fuel) →
      ∀ (k : TauCeti.SimplePath Q r s),
        (∃ q : TauCeti.ArrowWalk Q w s, k.1 = p.comp q) →
        ¬ pruneCostBound τ t s k.1 → ¬ pruneDetourThreshold γ t k.1 →
        k ∈ prunedDFSPathsFuel τ γ t r s fuel p (TauCeti.walkCost t p) (walkDetouredness t p)
  | 0, _, p, hp, _, hfuel, _, _, _, _ => by
    let _ := Fintype.ofFinite V
    have hlt := length_lt_card_of_isPath hp
    dsimp only at hfuel
    omega
  | fuel + 1, w, p, hp, hs, hfuel, k, ⟨q, hkq⟩, hc2, hc3 => by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
    dsimp only [prunedDFSPathsFuel]
    by_cases hws : w = s
    · subst hws
      simp only [↓reduceDIte, hp, Multiset.mem_singleton]
      have hq_path : q.IsPath := (hkq ▸ k.2).of_comp_right
      have hq_nil : q = TauCeti.ArrowWalk.nil w :=
        congrArg Subtype.val (TauCeti.SimplePath.eq_nil ⟨q, hq_path⟩)
      apply Subtype.ext
      rw [hkq, hq_nil]
      rfl
    · simp only [hws, ↓reduceDIte]
      simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and]
      obtain ⟨j, e, q', hq⟩ := exists_first_arrow_of_ne hws q
      have hkq' : k.1 = (p.cons e).comp q' := by
        rw [hkq, hq, comp_nil_cons_comp]
      have hp' : (p.cons e).IsPath := (hkq' ▸ k.2).of_comp_left
      have hc1' : ¬ pruneVertexRepeat p j :=
        (not_pruneVertexRepeat_iff_isPath_cons hp e).mpr hp'
      have hc2' : ¬ pruneCostBound τ t s (p.cons e) :=
        fun hpr ↦ hc2 (hkq' ▸ pruneCostBound_mono_comp_left ht q' hpr)
      have hc3' : ¬ pruneDetourThreshold γ t (p.cons e) :=
        fun hpr ↦ hc3 (hkq' ▸ pruneDetourThreshold_mono_comp_left q' hpr)
      refine ⟨j, e, ?_⟩
      simp only [← TauCeti.walkCost_cons, ← walkDetouredness_cons_eq_foldl]
      have hc2'' : ¬ ((↑(τ * TauCeti.shortestPathCost t r s) : WithTop ℝ) <
          ((TauCeti.walkCost t (p.cons e) : ℝ) : WithTop ℝ) +
            TauCeti.shortestPathCompletion t j s) := by
        simpa [pruneCostBound_def] using hc2'
      have hc3'' : ¬ γ < walkDetouredness t (p.cons e) := by
        simpa [pruneDetourThreshold_iff] using hc3'
      simp only [hc1', hc2'', hc3'', not_false_eq_true, and_self, ↓reduceIte]
      have hlt : p.length < Fintype.card V := length_lt_card_of_isPath hp
      have hfuel' : Fintype.card V - (p.cons e).length ≤ fuel := by
        change Fintype.card V - (p.length + 1) ≤ fuel
        dsimp only at hfuel
        omega
      exact mem_prunedDFSPathsFuel_of_not_pruned τ γ ht r s fuel (p.cons e) hp'
        (notMem_dropLast_cons hs hws e) hfuel' k ⟨q', hkq'⟩ hc2 hc3

/-- Completeness of `prunedDFSPaths` from an unpruned simple prefix `p` avoiding premature
visits to `s`: every simple continuation `k` of `p` satisfying `¬ pruneCostBound` and
`¬ pruneDetourThreshold` is found. -/
theorem mem_prunedDFSPaths_of_not_pruned {τ γ : ℝ} {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r s w : V} {p : TauCeti.ArrowWalk Q r w} (hp : p.IsPath) (hs : s ∉ p.vertices.dropLast)
    {k : TauCeti.SimplePath Q r s} (hk : ∃ q : TauCeti.ArrowWalk Q w s, k.1 = p.comp q)
    (hc2 : ¬ pruneCostBound τ t s k.1) (hc3 : ¬ pruneDetourThreshold γ t k.1) :
    k ∈ prunedDFSPaths τ γ t r s p (TauCeti.walkCost t p) (walkDetouredness t p) := by
  rw [prunedDFSPaths_def]
  exact mem_prunedDFSPathsFuel_of_not_pruned τ γ ht r s _ p hp hs le_rfl k hk hc2 hc3

/-- Exact characterization of the root found-path multiset `prunedDFSPaths ... (nil r) 0 0` when
`0 ≤ t` and `r ≠ s ∨ 0 ≤ γ`. -/
theorem mem_prunedDFSPaths_nil_iff {τ γ : ℝ} {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {r s : V} (hγ : r ≠ s ∨ 0 ≤ γ) (k : TauCeti.SimplePath Q r s) :
    k ∈ prunedDFSPaths τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0 ↔
      ¬ pruneCostBound τ t s k.1 ∧ ¬ pruneDetourThreshold γ t k.1 := by
  have hwc : TauCeti.walkCost t (TauCeti.ArrowWalk.nil r) = 0 := TauCeti.walkCost_nil t r
  have hwd : walkDetouredness t (TauCeti.ArrowWalk.nil r) = 0 := walkDetouredness_nil t r
  constructor
  · intro hk
    rw [prunedDFSPaths_def] at hk
    dsimp only at hk
    nth_rw 1 [← hwc] at hk
    rw [← hwd] at hk
    refine prunedDFSPathsFuel_mem_bounds τ γ t r s _ (TauCeti.ArrowWalk.nil r) (fun hrs ↦ ?_) hk
    subst hrs
    rcases hγ with hne | hγ0
    · exact False.elim (hne rfl)
    · refine ⟨?_, ?_⟩
      · rw [pruneCostBound_dest_iff τ ht, TauCeti.walkCost_nil, TauCeti.shortestPathCost_self ht r,
          mul_zero]
        exact lt_irrefl 0
      · rw [pruneDetourThreshold_iff, walkDetouredness_nil, not_lt]
        exact hγ0
  · rintro ⟨hc2, hc3⟩
    nth_rw 1 [← hwc]
    rw [← hwd]
    exact mem_prunedDFSPaths_of_not_pruned ht (TauCeti.ArrowWalk.isPath_nil r) (by simp)
      ⟨k.1, by simp [TauCeti.ArrowWalk.comp]⟩ hc2 hc3

/-- **Appendix A Lemma:** under positive link costs and `0 < θ₁`, `0 < θ₂`,
the paths found by the pruned DFS with `(C1)`–`(C3)` contain no duplicates and include every simple
path `k` with `0 < pathWeight θ₁ θ₂ τ γ t k` (hence every such path occurs once). -/
theorem prunedDFS_exact_enumeration {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {t : TauCeti.Assignment Q ℝ} (ht : ∀ u v (e : Q u v), 0 < t e) (r s : V) :
    (prunedDFSPaths τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0).Nodup ∧
      ∀ k : TauCeti.SimplePath Q r s, 0 < pathWeight θ₁ θ₂ τ γ t k →
        k ∈ prunedDFSPaths τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0 := by
  have ht0 : 0 ≤ t := fun u v e ↦ (ht u v e).le
  refine ⟨prunedDFSPaths_nodup τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0, fun k hk ↦ ?_⟩
  obtain ⟨hcost, hdet⟩ := (pathWeight_pos_iff hθ₁ hθ₂ τ γ t k).mp hk
  rw [pathCost_eq] at hcost
  rw [localDetouredness_eq] at hdet
  have hwc : TauCeti.walkCost t (TauCeti.ArrowWalk.nil r) = 0 := TauCeti.walkCost_nil t r
  have hwd : walkDetouredness t (TauCeti.ArrowWalk.nil r) = 0 := walkDetouredness_nil t r
  nth_rw 1 [← hwc]
  rw [← hwd]
  refine mem_prunedDFSPaths_of_not_pruned ht0 (TauCeti.ArrowWalk.isPath_nil r) (by simp)
    ⟨k.1, by simp [TauCeti.ArrowWalk.comp]⟩ ?_ ?_
  · rw [pruneCostBound_dest_iff τ ht0 k.1, not_lt]; exact hcost.le
  · rw [pruneDetourThreshold_iff, not_lt]; exact hdet.le

/-- Multiplicity `1` form of the Appendix A Lemma: every positive-weight simple path `k` occurs
with count `1` in `prunedDFSPaths ... (nil r) 0 0`. -/
theorem count_prunedDFSPaths_eq_one_of_pos_weight {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {t : TauCeti.Assignment Q ℝ} (ht : ∀ u v (e : Q u v), 0 < t e) {r s : V}
    [DecidableEq (TauCeti.SimplePath Q r s)] {k : TauCeti.SimplePath Q r s}
    (hk : 0 < pathWeight θ₁ θ₂ τ γ t k) :
    (prunedDFSPaths τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0).count k = 1 := by
  obtain ⟨hnd, hmem⟩ := prunedDFS_exact_enumeration hθ₁ hθ₂ ht r s
  exact Multiset.count_eq_one_of_mem hnd (hmem k hk)

/-- Under strictly positive link costs, every nonempty subwalk `(i, j, q)` of a simple path found
by `prunedDFSPaths` has strictly positive shortest-path cost `0 < shortestPathCost t i j`, so
`detourRatio` never divides by zero along any evaluated subwalk. -/
theorem prunedDFSPaths_subwalk_shortestPathCost_pos {τ γ : ℝ} {t : TauCeti.Assignment Q ℝ}
    (ht : ∀ u v (e : Q u v), 0 < t e) {r s : V}
    {k : TauCeti.SimplePath Q r s}
    (_hk : k ∈ prunedDFSPaths τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0)
    {i j : V} {q : TauCeti.ArrowWalk Q i j}
    (hq : (⟨i, j, q⟩ : (i : V) × (j : V) × TauCeti.ArrowWalk Q i j) ∈ nonemptySubwalks k.1) :
    0 < TauCeti.shortestPathCost t i j := by
  obtain ⟨_, _, hij, hreach⟩ := mem_nonemptySubwalks_spec k.2 hq
  exact shortestPathCost_pos_of_ne ht hij hreach

private lemma prunedDFSFuel_eq_sum_paths (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    ∀ (fuel : ℕ) {w : V} (p : TauCeti.ArrowWalk Q r w), p.IsPath →
      (prunedDFSFuel θ₁ θ₂ τ γ t r s fuel p (TauCeti.walkCost t p) (walkDetouredness t p)).1 =
        ((prunedDFSPathsFuel τ γ t r s fuel p (TauCeti.walkCost t p) (walkDetouredness t p)).map
          (pathWeight θ₁ θ₂ τ γ t)).sum ∧
      ∀ {u v : V} (a : Q u v),
        (prunedDFSFuel θ₁ θ₂ τ γ t r s fuel p (TauCeti.walkCost t p) (walkDetouredness t p)).2 a =
          by classical
          exact ((prunedDFSPathsFuel τ γ t r s fuel p (TauCeti.walkCost t p)
              (walkDetouredness t p)).map fun k ↦
            if ⟨u, v, a⟩ ∈ k.1.arrows ∧ ⟨u, v, a⟩ ∉ p.arrows then
              pathWeight θ₁ θ₂ τ γ t k
            else 0).sum
  | 0, _, _, _ => by simp [prunedDFSFuel, prunedDFSPathsFuel]
  | fuel + 1, w, p, hp => by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
    dsimp only [prunedDFSFuel, prunedDFSPathsFuel]
    by_cases hws : w = s
    · subst hws
      simp only [↓reduceIte, ↓reduceDIte, hp]
      exact ⟨by simp [pathWeight_def, pathCost_eq, localDetouredness_eq],
        fun {u v} a ↦ by simp [and_not_self]⟩
    · simp only [hws, ↓reduceIte, ↓reduceDIte]
      constructor
      · rw [Prod.fst_sum]
        simp only [Prod.fst_sum, Multiset.map_bind, Multiset.sum_bind]
        change (Finset.univ.val.map fun j ↦ (Finset.univ.val.map fun e : Q w j ↦ _).sum).sum =
          (Finset.univ.val.map fun j ↦ (Finset.univ.val.map fun e : Q w j ↦ _).sum).sum
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ ↦
          congrArg Multiset.sum (Multiset.map_congr rfl fun e _ ↦ ?_))
        split_ifs with hcond
        · simp only [← TauCeti.walkCost_cons, ← walkDetouredness_cons_eq_foldl]
          exact (prunedDFSFuel_eq_sum_paths θ₁ θ₂ τ γ t r s fuel (p.cons e)
            ((not_pruneVertexRepeat_iff_isPath_cons hp e).mp hcond.1)).1
        · simp
      · intro u v a
        rw [Prod.snd_sum]
        simp only [Finset.sum_apply, Prod.snd_sum, Multiset.map_bind, Multiset.sum_bind]
        change (Finset.univ.val.map fun j ↦ (Finset.univ.val.map fun e : Q w j ↦ _).sum).sum =
          (Finset.univ.val.map fun j ↦ (Finset.univ.val.map fun e : Q w j ↦ _).sum).sum
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ ↦
          congrArg Multiset.sum (Multiset.map_congr rfl fun e _ ↦ ?_))
        split_ifs with hcond
        · dsimp only
          simp only [← TauCeti.walkCost_cons, ← walkDetouredness_cons_eq_foldl]
          have ih := prunedDFSFuel_eq_sum_paths θ₁ θ₂ τ γ t r s fuel (p.cons e)
            ((not_pruneVertexRepeat_iff_isPath_cons hp e).mp hcond.1)
          set res := prunedDFSFuel θ₁ θ₂ τ γ t r s fuel (p.cons e)
            (TauCeti.walkCost t (p.cons e)) (walkDetouredness t (p.cons e))
          set paths := prunedDFSPathsFuel τ γ t r s fuel (p.cons e)
            (TauCeti.walkCost t (p.cons e)) (walkDetouredness t (p.cons e))
          have hadd : (res.2 + TauCeti.Assignment.single e res.1) a =
              res.2 a + TauCeti.Assignment.single e res.1 a := rfl
          rw [hadd, ih.2 a, ih.1]
          have hsingle : TauCeti.Assignment.single e
              (paths.map (pathWeight θ₁ θ₂ τ γ t)).sum a =
              (paths.map fun k ↦ if (⟨u, v, a⟩ : Σ x y, Q x y) = ⟨w, j, e⟩ then
                pathWeight θ₁ θ₂ τ γ t k else 0).sum := by
            rw [TauCeti.Assignment.single_apply]
            split_ifs
            · rfl
            · simp
          rw [hsingle, multiset_sum_map_add]
          refine congrArg Multiset.sum (Multiset.map_congr rfl fun k hk ↦ ?_)
          obtain ⟨q, hkq⟩ := prunedDFSPathsFuel_mem_extends τ γ t r s fuel (p.cons e) _ _ hk
          exact arrow_contrib_add_of_cons_comp k hkq a (pathWeight θ₁ θ₂ τ γ t k)
        · simp

/-- Continuation-weight partition identity for `prunedDFS`: starting from any simple prefix `p`
with accumulated `(walkCost t p, walkDetouredness t p)`, `(prunedDFS ...).1` equals the sum of
`pathWeight` over all simple paths in `prunedDFSPaths ... p`. -/
theorem prunedDFS_fst_eq_sum_paths (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {w : V} {p : TauCeti.ArrowWalk Q r w} (hp : p.IsPath) :
    (prunedDFS θ₁ θ₂ τ γ t r s p (TauCeti.walkCost t p) (walkDetouredness t p)).1 =
      ((prunedDFSPaths τ γ t r s p (TauCeti.walkCost t p) (walkDetouredness t p)).map
        (pathWeight θ₁ θ₂ τ γ t)).sum := by
  rw [prunedDFS_def, prunedDFSPaths_def]
  exact (prunedDFSFuel_eq_sum_paths θ₁ θ₂ τ γ t r s _ p hp).1

/-- Continuation link-weight partition identity for `prunedDFS`: starting from any simple prefix
`p` with accumulated `(walkCost t p, walkDetouredness t p)`, `(prunedDFS ...).2 a` equals the sum
of `pathWeight` over all paths in `prunedDFSPaths ... p` that traverse link `a` strictly after
prefix `p`. -/
theorem prunedDFS_snd_eq_sum_paths (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {w : V} {p : TauCeti.ArrowWalk Q r w} (hp : p.IsPath) {u v : V} (a : Q u v) :
    (prunedDFS θ₁ θ₂ τ γ t r s p (TauCeti.walkCost t p) (walkDetouredness t p)).2 a =
      by classical
      exact ((prunedDFSPaths τ γ t r s p (TauCeti.walkCost t p) (walkDetouredness t p)).map
        fun k ↦
          if ⟨u, v, a⟩ ∈ k.1.arrows ∧ ⟨u, v, a⟩ ∉ p.arrows then
            pathWeight θ₁ θ₂ τ γ t k
          else 0).sum := by
  rw [prunedDFS_def, prunedDFSPaths_def]
  exact (prunedDFSFuel_eq_sum_paths θ₁ θ₂ τ γ t r s _ p hp).2 a

private lemma sum_foundFinset_eq_simplePathFinset {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) (r s : V)
    (f : TauCeti.SimplePath Q r s → ℝ)
    (hf : ∀ k, pathWeight θ₁ θ₂ τ γ t k = 0 → f k = 0) :
    ((prunedDFSPaths τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0).map f).sum =
      ∑ k ∈ TauCeti.simplePathFinset Q r s, f k := by
  let found := prunedDFSPaths τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0
  have hnd : found.Nodup := prunedDFSPaths_nodup τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0
  let foundFinset : Finset (TauCeti.SimplePath Q r s) := ⟨found, hnd⟩
  have hsum_eq : (found.map f).sum = ∑ k ∈ foundFinset, f k := rfl
  rw [hsum_eq]
  refine Finset.sum_subset (fun k _ ↦ TauCeti.mem_simplePathFinset k) fun k _ hnot ↦ ?_
  refine hf k ?_
  by_contra hne
  have hpos : 0 < pathWeight θ₁ θ₂ τ γ t k :=
    lt_of_le_of_ne (pathWeight_nonneg θ₁ θ₂ τ γ t k) (Ne.symm hne)
  obtain ⟨hcost, hdet⟩ := (pathWeight_pos_iff hθ₁ hθ₂ τ γ t k).mp hpos
  rw [pathCost_eq] at hcost
  rw [localDetouredness_eq] at hdet
  have hwc : TauCeti.walkCost t (TauCeti.ArrowWalk.nil r) = 0 := TauCeti.walkCost_nil t r
  have hwd : walkDetouredness t (TauCeti.ArrowWalk.nil r) = 0 := walkDetouredness_nil t r
  apply hnot
  change k ∈ prunedDFSPaths τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0
  nth_rw 1 [← hwc]
  rw [← hwd]
  refine mem_prunedDFSPaths_of_not_pruned ht (TauCeti.ArrowWalk.isPath_nil r) (by simp)
    ⟨k.1, by simp [TauCeti.ArrowWalk.comp]⟩ ?_ ?_
  · rw [pruneCostBound_dest_iff τ ht k.1, not_lt]; exact hcost.le
  · rw [pruneDetourThreshold_iff, not_lt]; exact hdet.le

/-- Exactness of `prunedDFS` for total OD path weight (`Algorithm 1.1` / `\label{eq:loading}`):
under `0 < θ₁`, `0 < θ₂`, and `0 ≤ t`, `(prunedDFS ... (nil r) 0 0).1` equals
`totalWeight θ₁ θ₂ τ γ t r s`. -/
theorem prunedDFS_nil_fst_eq_totalWeight {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) (r s : V) :
    (prunedDFS θ₁ θ₂ τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0).1 =
      totalWeight θ₁ θ₂ τ γ t r s := by
  have hwc : TauCeti.walkCost t (TauCeti.ArrowWalk.nil r) = 0 := TauCeti.walkCost_nil t r
  have hwd : walkDetouredness t (TauCeti.ArrowWalk.nil r) = 0 := walkDetouredness_nil t r
  nth_rw 1 [← hwc]
  rw [← hwd, prunedDFS_fst_eq_sum_paths θ₁ θ₂ τ γ t r s (TauCeti.ArrowWalk.isPath_nil r),
    hwc, hwd, sum_foundFinset_eq_simplePathFinset hθ₁ hθ₂ ht r s _ (fun _ hk ↦ hk),
    totalWeight_def]

/-- Exactness of `prunedDFS` for accumulated link weights (`Algorithm 1.1` Step 3.5 /
`\label{eq:loading}`): under `0 < θ₁`, `0 < θ₂`, and `0 ≤ t`, `(prunedDFS ... (nil r) 0 0).2 a`
equals `linkWeight θ₁ θ₂ τ γ t r s a`. -/
theorem prunedDFS_nil_snd_eq_linkWeight {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) (r s : V) {u v : V} (a : Q u v) :
    (prunedDFS θ₁ θ₂ τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0).2 a =
      linkWeight θ₁ θ₂ τ γ t r s a := by
  classical
  have hwc : TauCeti.walkCost t (TauCeti.ArrowWalk.nil r) = 0 := TauCeti.walkCost_nil t r
  have hwd : walkDetouredness t (TauCeti.ArrowWalk.nil r) = 0 := walkDetouredness_nil t r
  nth_rw 1 [← hwc]
  rw [← hwd, prunedDFS_snd_eq_sum_paths θ₁ θ₂ τ γ t r s (TauCeti.ArrowWalk.isPath_nil r) a,
    hwc, hwd]
  have hnil : (TauCeti.ArrowWalk.nil r : TauCeti.ArrowWalk Q r r).arrows = [] :=
    TauCeti.ArrowWalk.arrows_nil r
  simp only [hnil, List.not_mem_nil, not_false_eq_true, and_true]
  rw [sum_foundFinset_eq_simplePathFinset hθ₁ hθ₂ ht r s _ (fun k hk ↦ by simp [hk]),
    linkWeight_def]

/-- Under `0 < θ₁`, `0 < θ₂`, and `0 ≤ t`, both components returned by `prunedDFS` from
`(nil r, 0, 0)` are nonnegative. -/
theorem prunedDFS_nil_nonneg {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) (r s : V) :
    0 ≤ (prunedDFS θ₁ θ₂ τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0).1 ∧
      0 ≤ (prunedDFS θ₁ θ₂ τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0).2 := by
  refine ⟨?_, fun u v a ↦ ?_⟩
  · rw [prunedDFS_nil_fst_eq_totalWeight hθ₁ hθ₂ ht r s]
    exact totalWeight_nonneg θ₁ θ₂ τ γ t r s
  · rw [prunedDFS_nil_snd_eq_linkWeight hθ₁ hθ₂ ht r s a]
    exact linkWeight_nonneg θ₁ θ₂ τ γ t r s a

/-- Under positive link costs, `0 < θ₁`, `0 < θ₂`, `1 < τ`, and `0 < γ`, any reachable pair of
distinct vertices `r ≠ s` yields strictly positive total weight `(prunedDFS ... (nil r) 0 0).1 > 0`.
-/
theorem prunedDFS_nil_fst_pos_of_ne {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hτ : 1 < τ) (hγ : 0 < γ) {t : TauCeti.Assignment Q ℝ} (ht : ∀ u v (e : Q u v), 0 < t e)
    {r s : V} (hrs : r ≠ s) (hreach : Nonempty (TauCeti.ArrowWalk Q r s)) :
    0 < (prunedDFS θ₁ θ₂ τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0).1 := by
  have ht0 : 0 ≤ t := fun u v e ↦ (ht u v e).le
  rw [prunedDFS_nil_fst_eq_totalWeight hθ₁ hθ₂ ht0 r s]
  exact totalWeight_pos_of_ne hθ₁ hθ₂ hτ hγ ht hrs hreach

/-- Under positive link costs, `0 < θ₁`, `0 < θ₂`, `1 < τ`, and `0 < γ`, any reachable pair of
distinct vertices `r ≠ s` yields at least one found simple path in `prunedDFSPaths`. -/
theorem prunedDFSPaths_card_pos_of_ne {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hτ : 1 < τ) (hγ : 0 < γ) {t : TauCeti.Assignment Q ℝ} (ht : ∀ u v (e : Q u v), 0 < t e)
    {r s : V} (hrs : r ≠ s) (hreach : Nonempty (TauCeti.ArrowWalk Q r s)) :
    0 < (prunedDFSPaths τ γ t r s (TauCeti.ArrowWalk.nil r) 0 0).card := by
  obtain ⟨k, hk⟩ := (totalWeight_pos_iff θ₁ θ₂ τ γ t r s).mp
    (totalWeight_pos_of_ne hθ₁ hθ₂ hτ hγ ht hrs hreach)
  exact Multiset.card_pos_iff_exists_mem.mpr
    ⟨k, (prunedDFS_exact_enumeration hθ₁ hθ₂ ht r s).2 k hk⟩

end FiniteAlgo

end Algorithm11

/-! ### Algorithm 1 (`bcmLdtLoadingAlg`) and positive-constant scaling invariance -/

section Algorithm1

variable {V : Type u} {Q : V → V → Type v} [Finite V] [∀ u v, Finite (Q u v)]

/-- Single-OD link loading computed via `prunedDFS` (`Algorithm 1` Step 2): runs
`prunedDFS ... (nil r₀) 0 0` to obtain `(Π^w, Π^w_a)` and returns `q₀ * (Π^w_a / Π^w)`. -/
noncomputable def odLoadingAlg (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ)
    (r₀ s₀ : V) (q₀ : ℝ) : TauCeti.Assignment Q ℝ :=
  let res := prunedDFS θ₁ θ₂ τ γ t r₀ s₀ (TauCeti.ArrowWalk.nil r₀) 0 0
  fun _ _ a ↦ q₀ * (res.2 a / res.1)

theorem odLoadingAlg_def (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r₀ s₀ : V) (q₀ : ℝ) :
    odLoadingAlg θ₁ θ₂ τ γ t r₀ s₀ q₀ =
      let res := prunedDFS θ₁ θ₂ τ γ t r₀ s₀ (TauCeti.ArrowWalk.nil r₀) 0 0
      fun _ _ a ↦ q₀ * (res.2 a / res.1) := rfl

@[simp, grind =]
theorem odLoadingAlg_apply (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r₀ s₀ : V) (q₀ : ℝ)
    {u v : V} (a : Q u v) :
    odLoadingAlg θ₁ θ₂ τ γ t r₀ s₀ q₀ a =
      q₀ * ((prunedDFS θ₁ θ₂ τ γ t r₀ s₀ (TauCeti.ArrowWalk.nil r₀) 0 0).2 a /
        (prunedDFS θ₁ θ₂ τ γ t r₀ s₀ (TauCeti.ArrowWalk.nil r₀) 0 0).1) := rfl

/-- Exact equivalence between `odLoadingAlg` (`Algorithm 1` Step 2) and `odLoading` under `0 < θ₁`,
`0 < θ₂`, and `0 ≤ t`. -/
theorem odLoadingAlg_eq_odLoading {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) (r₀ s₀ : V) (q₀ : ℝ) :
    odLoadingAlg θ₁ θ₂ τ γ t r₀ s₀ q₀ = odLoading θ₁ θ₂ τ γ t r₀ s₀ q₀ := by
  funext u v a
  rw [odLoadingAlg_apply, odLoading_apply, prunedDFS_nil_fst_eq_totalWeight hθ₁ hθ₂ ht,
    prunedDFS_nil_snd_eq_linkWeight hθ₁ hθ₂ ht]

/-- Multi-commodity BCM-LDT loading computed by `Algorithm 1`: accumulates
`q_w * (Π^w_a / Π^w)` over all OD pairs `w` using `prunedDFS`. -/
noncomputable def bcmLdtLoadingAlg {ι : Type*} [Fintype ι] (θ₁ θ₂ τ γ : ℝ)
    (r s : ι → V) (q : ι → ℝ) (t : TauCeti.Assignment Q ℝ) : TauCeti.Assignment Q ℝ :=
  ∑ w : ι, odLoadingAlg θ₁ θ₂ τ γ t (r w) (s w) (q w)

theorem bcmLdtLoadingAlg_def {ι : Type*} [Fintype ι] (θ₁ θ₂ τ γ : ℝ)
    (r s : ι → V) (q : ι → ℝ) (t : TauCeti.Assignment Q ℝ) :
    bcmLdtLoadingAlg θ₁ θ₂ τ γ r s q t =
      ∑ w : ι, odLoadingAlg θ₁ θ₂ τ γ t (r w) (s w) (q w) := rfl

@[simp, grind =]
theorem bcmLdtLoadingAlg_apply {ι : Type*} [Fintype ι] (θ₁ θ₂ τ γ : ℝ)
    (r s : ι → V) (q : ι → ℝ) (t : TauCeti.Assignment Q ℝ) {u v : V} (a : Q u v) :
    bcmLdtLoadingAlg θ₁ θ₂ τ γ r s q t a =
      ∑ w : ι, odLoadingAlg θ₁ θ₂ τ γ t (r w) (s w) (q w) a := by
  rw [bcmLdtLoadingAlg_def]
  simp only [Finset.sum_apply]

/-- Exact equivalence between `Algorithm 1` (`bcmLdtLoadingAlg`) and the path-sum loading
`linkLoading` under `0 < θ₁`, `0 < θ₂`, and `0 ≤ t` (in particular for
positive link costs). -/
theorem bcmLdtLoadingAlg_eq_linkLoading {ι : Type*} [Fintype ι] {θ₁ θ₂ τ γ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (r s : ι → V) (q : ι → ℝ)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) :
    bcmLdtLoadingAlg θ₁ θ₂ τ γ r s q t = linkLoading θ₁ θ₂ τ γ r s q t := by
  funext u v a
  rw [bcmLdtLoadingAlg_apply, linkLoading_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw := odLoadingAlg_eq_odLoading (τ := τ) (γ := γ) hθ₁ hθ₂ ht (r w) (s w) (q w)
  exact congrFun (congrFun (congrFun hw u) v) a

/-- Under `0 < θ₁`, `0 < θ₂`, `0 ≤ t`, and nonnegative demands `∀ w, 0 ≤ q w`,
`bcmLdtLoadingAlg` produces a nonnegative link-flow assignment. -/
theorem bcmLdtLoadingAlg_nonneg {ι : Type*} [Fintype ι] {θ₁ θ₂ τ γ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (r s : ι → V) {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) :
    0 ≤ bcmLdtLoadingAlg θ₁ θ₂ τ γ r s q t := by
  rw [bcmLdtLoadingAlg_eq_linkLoading hθ₁ hθ₂ r s q ht]
  exact linkLoading_nonneg θ₁ θ₂ τ γ r s hq t

/-! ### Positive-constant scaling invariance (`bcmldt.tex` line 113 footnote) -/

/-- Choice probabilities `P_k` are strictly invariant under dividing all path weights of OD pair
`(r, s)` by any positive constant `c > 0`. -/
theorem choiceProb_eq_div_scale (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) {c : ℝ} (hc : 0 < c) :
    (pathWeight θ₁ θ₂ τ γ t k / c) /
        (∑ k' ∈ TauCeti.simplePathFinset Q r s, pathWeight θ₁ θ₂ τ γ t k' / c) =
      choiceProb θ₁ θ₂ τ γ t k := by
  rw [← Finset.sum_div, ← totalWeight_def, div_div_div_cancel_right₀ hc.ne', choiceProb_def]

/-- Single-OD link loading `odLoading` is invariant under dividing `linkWeight` and `totalWeight`
by any positive constant `c > 0`. -/
theorem odLoading_eq_div_scale (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ)
    (r₀ s₀ : V) (q₀ : ℝ) {u v : V} (a : Q u v) {c : ℝ} (hc : 0 < c) :
    q₀ * ((linkWeight θ₁ θ₂ τ γ t r₀ s₀ a / c) / (totalWeight θ₁ θ₂ τ γ t r₀ s₀ / c)) =
      odLoading θ₁ θ₂ τ γ t r₀ s₀ q₀ a := by
  rw [div_div_div_cancel_right₀ hc.ne', odLoading_apply]

/-- Single-OD link loading `odLoading` is invariant under dividing every path weight `π_k` by a
positive constant `c > 0`. -/
theorem odLoading_eq_sum_div_scale (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ)
    (r₀ s₀ : V) (q₀ : ℝ) {u v : V} (a : Q u v) {c : ℝ} (hc : 0 < c) :
    (by classical
      exact q₀ * ((∑ k ∈ TauCeti.simplePathFinset Q r₀ s₀,
          if ⟨u, v, a⟩ ∈ k.1.arrows then pathWeight θ₁ θ₂ τ γ t k / c else 0) /
        (∑ k ∈ TauCeti.simplePathFinset Q r₀ s₀, pathWeight θ₁ θ₂ τ γ t k / c))) =
      odLoading θ₁ θ₂ τ γ t r₀ s₀ q₀ a := by
  classical
  have hnum : (∑ k ∈ TauCeti.simplePathFinset Q r₀ s₀,
      if ⟨u, v, a⟩ ∈ k.1.arrows then pathWeight θ₁ θ₂ τ γ t k / c else 0) =
      linkWeight θ₁ θ₂ τ γ t r₀ s₀ a / c := by
    rw [linkWeight_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [zero_div]
  have hden : (∑ k ∈ TauCeti.simplePathFinset Q r₀ s₀, pathWeight θ₁ θ₂ τ γ t k / c) =
      totalWeight θ₁ θ₂ τ γ t r₀ s₀ / c := by
    rw [← Finset.sum_div, ← totalWeight_def]
  rw [hnum, hden, odLoading_eq_div_scale θ₁ θ₂ τ γ t r₀ s₀ q₀ a hc]

/-- Multi-commodity `linkLoading` is strictly invariant under per-OD scaling of `linkWeight` and
`totalWeight` by any positive constants `c : ι → ℝ` (`∀ w, 0 < c w`). -/
theorem linkLoading_eq_sum_div_scale {ι : Type*} [Fintype ι] (θ₁ θ₂ τ γ : ℝ)
    (r s : ι → V) (q : ι → ℝ) (t : TauCeti.Assignment Q ℝ) {u v : V} (a : Q u v)
    {c : ι → ℝ} (hc : ∀ w, 0 < c w) :
    ∑ w, q w *
        ((linkWeight θ₁ θ₂ τ γ t (r w) (s w) a / c w) /
          (totalWeight θ₁ θ₂ τ γ t (r w) (s w) / c w)) =
      linkLoading θ₁ θ₂ τ γ r s q t a := by
  rw [linkLoading_eq_sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [div_div_div_cancel_right₀ (hc w).ne']

/-- Multi-commodity `linkLoading` is strictly invariant under dividing every OD pair `w`'s path
weights by a positive constant `c w > 0`. -/
theorem linkLoading_eq_pathSum_div_scale {ι : Type*} [Fintype ι] (θ₁ θ₂ τ γ : ℝ)
    (r s : ι → V) (q : ι → ℝ) (t : TauCeti.Assignment Q ℝ) {u v : V} (a : Q u v)
    {c : ι → ℝ} (hc : ∀ w, 0 < c w) :
    (by classical
      exact ∑ w, q w *
        ((∑ k ∈ TauCeti.simplePathFinset Q (r w) (s w),
            if ⟨u, v, a⟩ ∈ k.1.arrows then pathWeight θ₁ θ₂ τ γ t k / c w else 0) /
          (∑ k ∈ TauCeti.simplePathFinset Q (r w) (s w), pathWeight θ₁ θ₂ τ γ t k / c w))) =
      linkLoading θ₁ θ₂ τ γ r s q t a := by
  classical
  rw [linkLoading_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact odLoading_eq_sum_div_scale θ₁ θ₂ τ γ t (r w) (s w) (q w) a (hc w)

/-- Algorithm 1 (`bcmLdtLoadingAlg`) is invariant under per-OD scaling of the returned
`(Π^w, Π^w_a)` accumulators by any positive constants `c : ι → ℝ` (`∀ w, 0 < c w`). -/
theorem bcmLdtLoadingAlg_eq_div_scale {ι : Type*} [Fintype ι] {θ₁ θ₂ τ γ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (r s : ι → V) (q : ι → ℝ)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {u v : V} (a : Q u v)
    {c : ι → ℝ} (hc : ∀ w, 0 < c w) :
    ∑ w : ι, q w *
        (((prunedDFS θ₁ θ₂ τ γ t (r w) (s w) (TauCeti.ArrowWalk.nil (r w)) 0 0).2 a / c w) /
          ((prunedDFS θ₁ θ₂ τ γ t (r w) (s w) (TauCeti.ArrowWalk.nil (r w)) 0 0).1 / c w)) =
      bcmLdtLoadingAlg θ₁ θ₂ τ γ r s q t a := by
  rw [bcmLdtLoadingAlg_eq_linkLoading hθ₁ hθ₂ r s q ht, linkLoading_eq_sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [prunedDFS_nil_fst_eq_totalWeight hθ₁ hθ₂ ht, prunedDFS_nil_snd_eq_linkWeight hθ₁ hθ₂ ht,
    div_div_div_cancel_right₀ (hc w).ne']

end Algorithm1

end Papers.arxiv_2610_29151
