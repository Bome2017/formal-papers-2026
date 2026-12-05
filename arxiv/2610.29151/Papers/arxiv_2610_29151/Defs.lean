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

public import PaperLib.Combinatorics.Network.MultiCommodity

/-!
# Definitions and Core Operators for BCM-LDT Stochastic User Equilibrium

This module formalizes the network primitives, local detouredness, path choice weights,
stochastic user equilibrium (SUE) fixed-point operators, BPR link cost functions, OD-node
subquivers, and relative-cost tail shares for the bounded choice model with local detour
threshold (BCM-LDT) from Takeshi Nagae, *A Link-Based Algorithm for Stochastic User Equilibrium
with Bounded Choice and Local Detour Threshold* (`arXiv:2610.29151`).

## Main declarations

* Path costs, suffixes, and nonempty subwalks: `Papers.arxiv_2610_29151.pathCost`,
  `Papers.arxiv_2610_29151.walkSuffixes`, `Papers.arxiv_2610_29151.nonemptySubwalks`.
* Detour ratio and local detouredness: `Papers.arxiv_2610_29151.detourRatio`,
  `Papers.arxiv_2610_29151.walkDetouredness`, `Papers.arxiv_2610_29151.localDetouredness`.
* BCM-LDT weights, probabilities, loading, and fixed-point operators:
  `Papers.arxiv_2610_29151.pathWeight`, `Papers.arxiv_2610_29151.totalWeight`,
  `Papers.arxiv_2610_29151.linkWeight`, `Papers.arxiv_2610_29151.choiceProb`,
  `Papers.arxiv_2610_29151.odLoading`, `Papers.arxiv_2610_29151.linkLoading`,
  `Papers.arxiv_2610_29151.pathUpdate`, `Papers.arxiv_2610_29151.linkUpdate`.
* Experimental formulations and tail share: `Papers.arxiv_2610_29151.bprLinkCost`,
  `Papers.arxiv_2610_29151.odSubquiver`, `Papers.arxiv_2610_29151.odSubquiver.costRestrict`,
  `Papers.arxiv_2610_29151.odSubquiver.walkLift`, `Papers.arxiv_2610_29151.relativeCost`,
  `Papers.arxiv_2610_29151.tailShare`.

## Source correspondence

Compiled definitions in `bcmldt.tex` (`arXiv:2610.29151`):
* `\label{eq:ldt}`: `Papers.arxiv_2610_29151.pathCost`, `Papers.arxiv_2610_29151.detourRatio`,
  `Papers.arxiv_2610_29151.walkDetouredness`, `Papers.arxiv_2610_29151.localDetouredness`.
* `\label{eq:prob}`, `\label{eq:prob-weight}`:
  `Papers.arxiv_2610_29151.pathWeight`, `Papers.arxiv_2610_29151.totalWeight`,
  `Papers.arxiv_2610_29151.choiceProb`.
* `\label{eq:fp-path}`: `Papers.arxiv_2610_29151.pathUpdate`.
* `\label{eq:fp-link}`, `\label{eq:loading}`: `Papers.arxiv_2610_29151.linkWeight`,
  `Papers.arxiv_2610_29151.odLoading`, `Papers.arxiv_2610_29151.linkLoading`,
  `Papers.arxiv_2610_29151.linkUpdate`.
* Section 2 (Algorithm 1.1 Step 3.3): `Papers.arxiv_2610_29151.walkDetouredness_cons`.
* Section 4 (Anaheim settings): `Papers.arxiv_2610_29151.bprLinkCost`,
  `Papers.arxiv_2610_29151.odSubquiver`.
* Appendix B.1 (`S(r)` and `R_k`): `Papers.arxiv_2610_29151.relativeCost`,
  `Papers.arxiv_2610_29151.tailShare`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29151

universe u v

/-! ### Path costs and positivity -/

section PathCost

variable {V : Type u} {Q : V → V → Type v}

/-- Total additive cost `C_k` of a simple directed path `k` under link cost assignment `t`. -/
def pathCost (t : TauCeti.Assignment Q ℝ) {r s : V} (k : TauCeti.SimplePath Q r s) : ℝ :=
  TauCeti.walkCost t k.1

theorem pathCost_def (t : TauCeti.Assignment Q ℝ) {r s : V} :
    pathCost t (r := r) (s := s) = fun k ↦ TauCeti.walkCost t k.1 := rfl

@[simp, grind =]
theorem pathCost_eq (t : TauCeti.Assignment Q ℝ) {r s : V} (k : TauCeti.SimplePath Q r s) :
    pathCost t k = TauCeti.walkCost t k.1 := rfl

private lemma walkCost_nonneg {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {r s : V}
    (p : TauCeti.ArrowWalk Q r s) : 0 ≤ TauCeti.walkCost t p := by
  induction p with
  | nil => rw [TauCeti.walkCost_nil]
  | cons p e ih => rw [TauCeti.walkCost_cons]; exact add_nonneg ih (ht _ _ e)

private lemma walkCost_pos_of_pos_of_length_pos {t : TauCeti.Assignment Q ℝ}
    (ht : ∀ u v (e : Q u v), 0 < t e) {r s : V} {p : TauCeti.ArrowWalk Q r s}
    (hlen : 0 < p.length) : 0 < TauCeti.walkCost t p := by
  cases p with
  | nil => simp at hlen
  | cons p e =>
    rw [TauCeti.walkCost_cons]
    exact add_pos_of_nonneg_of_pos (walkCost_nonneg (fun u v e' ↦ (ht u v e').le) p) (ht _ _ e)

private lemma walkCost_pos_of_pos_of_ne {t : TauCeti.Assignment Q ℝ}
    (ht : ∀ u v (e : Q u v), 0 < t e) {r s : V} (hrs : r ≠ s)
    (p : TauCeti.ArrowWalk Q r s) : 0 < TauCeti.walkCost t p := by
  have hlen : 0 < p.length := by
    by_contra h0
    have h0' : p.length = 0 := Nat.eq_zero_of_not_pos h0
    exact hrs (@Quiver.Path.eq_of_length_zero V ⟨Q⟩ r s p h0')
  exact walkCost_pos_of_pos_of_length_pos ht hlen

/-- Under nonnegative link costs `0 ≤ t`, every simple path has nonnegative cost. -/
theorem pathCost_nonneg {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {r s : V}
    (k : TauCeti.SimplePath Q r s) : 0 ≤ pathCost t k :=
  walkCost_nonneg ht k.1

/-- Under strictly positive link costs, every simple path between distinct vertices has
strictly positive cost. -/
theorem pathCost_pos_of_ne {t : TauCeti.Assignment Q ℝ} (ht : ∀ u v (e : Q u v), 0 < t e)
    {r s : V} (hrs : r ≠ s) (k : TauCeti.SimplePath Q r s) : 0 < pathCost t k :=
  walkCost_pos_of_pos_of_ne ht hrs k.1

end PathCost

/-! ### Walk suffixes and nonempty subwalks -/

section Subwalks

variable {V : Type u} {Q : V → V → Type v}

/-- All suffixes `(i, q)` of a directed walk `p : ArrowWalk Q r v`, ordered from the empty suffix
at `v` up to `p` itself. -/
def walkSuffixes {r : V} :
    ∀ {v : V}, TauCeti.ArrowWalk Q r v → List ((i : V) × TauCeti.ArrowWalk Q i v)
  | _, @Quiver.Path.nil _ .(_) _ => [⟨r, TauCeti.ArrowWalk.nil r⟩]
  | _, @Quiver.Path.cons _ .(_) _ _ v p e =>
    ⟨v, TauCeti.ArrowWalk.nil v⟩ :: (walkSuffixes p).map fun s ↦ ⟨s.1, s.2.cons e⟩

@[simp, grind =]
theorem walkSuffixes_nil (r : V) :
    walkSuffixes (TauCeti.ArrowWalk.nil r : TauCeti.ArrowWalk Q r r) =
      [⟨r, TauCeti.ArrowWalk.nil r⟩] := rfl

@[simp, grind =]
theorem walkSuffixes_cons {r w v : V} (p : TauCeti.ArrowWalk Q r w) (e : Q w v) :
    walkSuffixes (p.cons e) =
      ⟨v, TauCeti.ArrowWalk.nil v⟩ :: (walkSuffixes p).map fun s ↦ ⟨s.1, s.2.cons e⟩ := rfl

/-- All contiguous subwalks of positive length `(i, j, q)` inside a directed walk `p`. -/
def nonemptySubwalks {r : V} :
    ∀ {v : V}, TauCeti.ArrowWalk Q r v →
      List ((i : V) × (j : V) × TauCeti.ArrowWalk Q i j)
  | _, @Quiver.Path.nil _ .(_) _ => []
  | _, @Quiver.Path.cons _ .(_) _ _ v p e =>
    nonemptySubwalks p ++ (walkSuffixes p).map fun s ↦ ⟨s.1, v, s.2.cons e⟩

@[simp, grind =]
theorem nonemptySubwalks_nil (r : V) :
    nonemptySubwalks (TauCeti.ArrowWalk.nil r : TauCeti.ArrowWalk Q r r) = [] := rfl

@[simp, grind =]
theorem nonemptySubwalks_cons {r w v : V} (p : TauCeti.ArrowWalk Q r w) (e : Q w v) :
    nonemptySubwalks (p.cons e) =
      nonemptySubwalks p ++ (walkSuffixes p).map fun s ↦ ⟨s.1, v, s.2.cons e⟩ := rfl

/-- A pair `⟨i, q⟩` appears in `walkSuffixes p` if and only if `p` factors as `p₁.comp q` for
some prefix `p₁`. -/
theorem mem_walkSuffixes_iff {r v : V} (p : TauCeti.ArrowWalk Q r v) {i : V}
    (q : TauCeti.ArrowWalk Q i v) :
    (⟨i, q⟩ : (i : V) × TauCeti.ArrowWalk Q i v) ∈ walkSuffixes p ↔
      ∃ p₁ : TauCeti.ArrowWalk Q r i, p = p₁.comp q := by
  induction p generalizing i with
  | nil =>
    constructor
    · intro h
      have h' : (⟨i, q⟩ : (i : V) × TauCeti.ArrowWalk Q i r) = ⟨r, TauCeti.ArrowWalk.nil r⟩ := by
        simpa [walkSuffixes_nil] using h
      cases h'
      exact ⟨TauCeti.ArrowWalk.nil r, rfl⟩
    · rintro ⟨p₁, hp⟩
      have hlen : p₁.length + q.length = 0 := by
        have h0 := congrArg TauCeti.ArrowWalk.length hp
        simpa using h0.symm
      have hp1_len : p₁.length = 0 := Nat.eq_zero_of_add_eq_zero_right hlen
      have hq_len : q.length = 0 := Nat.eq_zero_of_add_eq_zero_left hlen
      obtain rfl : r = i := @Quiver.Path.eq_of_length_zero V ⟨Q⟩ r i p₁ hp1_len
      obtain rfl : q = TauCeti.ArrowWalk.nil r :=
        @Quiver.Path.eq_nil_of_length_zero V ⟨Q⟩ r q hq_len
      simp [walkSuffixes_nil]
  | @cons w v' p e ih =>
    change TauCeti.ArrowWalk Q r w at p
    change Q w v' at e
    constructor
    · intro h
      rw [walkSuffixes_cons, List.mem_cons, List.mem_map] at h
      rcases h with hnil | ⟨⟨i₀, q₀⟩, hs, hmk⟩
      · cases hnil
        exact ⟨p.cons e, by simp⟩
      · cases hmk
        obtain ⟨p₁, hp₁⟩ := (ih q₀).mp hs
        exact ⟨p₁, by rw [hp₁]; rfl⟩
    · rintro ⟨p₁, hp⟩
      rw [walkSuffixes_cons, List.mem_cons, List.mem_map]
      cases q with
      | nil => exact Or.inl rfl
      | @cons u _ q₀ e' =>
        change TauCeti.ArrowWalk Q i u at q₀
        change Q u v' at e'
        change TauCeti.ArrowWalk.cons p e = p₁.comp (q₀.cons e') at hp
        have hp' : TauCeti.ArrowWalk.cons p e = (p₁.comp q₀).cons e' := by
          simpa [TauCeti.ArrowWalk.comp] using hp
        have hwu : w = u :=
          @Quiver.Path.obj_eq_of_cons_eq_cons V ⟨Q⟩ r w u v' p (p₁.comp q₀) e e' hp'
        subst hwu
        have hpeq : p = p₁.comp q₀ :=
          eq_of_heq (@Quiver.Path.heq_of_cons_eq_cons V ⟨Q⟩ r w w v' p (p₁.comp q₀) e e' hp')
        have heeq : e = e' :=
          eq_of_heq (@Quiver.Path.hom_heq_of_cons_eq_cons V ⟨Q⟩ r w w v' p (p₁.comp q₀) e e' hp')
        subst heeq
        exact Or.inr ⟨⟨i, q₀⟩, (ih q₀).mpr ⟨p₁, hpeq⟩, rfl⟩

/-- A triple `⟨i, j, q⟩` appears in `nonemptySubwalks p` if and only if `q` has positive length
and `p = (p₁.comp q).comp p₂` for some prefix `p₁` and suffix `p₂`. -/
theorem mem_nonemptySubwalks_iff {r v : V} (p : TauCeti.ArrowWalk Q r v) {i j : V}
    (q : TauCeti.ArrowWalk Q i j) :
    (⟨i, j, q⟩ : (i : V) × (j : V) × TauCeti.ArrowWalk Q i j) ∈ nonemptySubwalks p ↔
      0 < q.length ∧
        ∃ (p₁ : TauCeti.ArrowWalk Q r i) (p₂ : TauCeti.ArrowWalk Q j v),
          p = (p₁.comp q).comp p₂ := by
  induction p generalizing i j with
  | nil =>
    constructor
    · intro h; simp [nonemptySubwalks_nil] at h
    · rintro ⟨hqlen, p₁, p₂, hp⟩
      have h0 : ((p₁.comp q).comp p₂).length = 0 := by rw [← hp]; rfl
      simp only [@Quiver.Path.length_comp V ⟨Q⟩] at h0
      dsimp only [TauCeti.ArrowWalk.length] at hqlen
      omega
  | @cons w v' p e ih =>
    change TauCeti.ArrowWalk Q r w at p
    change Q w v' at e
    constructor
    · intro h
      rw [nonemptySubwalks_cons, List.mem_append, List.mem_map] at h
      rcases h with hprev | ⟨⟨i₀, q₀⟩, hs, hmk⟩
      · obtain ⟨hqlen, p₁, p₂, hp⟩ := (ih q).mp hprev
        exact ⟨hqlen, p₁, p₂.cons e, by rw [hp]; rfl⟩
      · cases hmk
        obtain ⟨p₁, hp₁⟩ := (mem_walkSuffixes_iff p q₀).mp hs
        refine ⟨by simp, p₁, TauCeti.ArrowWalk.nil v', ?_⟩
        rw [hp₁]
        rfl
    · rintro ⟨hqlen, p₁, p₂, hp⟩
      rw [nonemptySubwalks_cons, List.mem_append, List.mem_map]
      cases p₂ with
      | nil =>
        change TauCeti.ArrowWalk.cons p e = p₁.comp q at hp
        cases q with
        | nil => simp at hqlen
        | @cons u _ q₀ e' =>
          change TauCeti.ArrowWalk Q i u at q₀
          change Q u v' at e'
          have hp' : TauCeti.ArrowWalk.cons p e = (p₁.comp q₀).cons e' := by
            simpa [TauCeti.ArrowWalk.comp] using hp
          have hwu : w = u :=
            @Quiver.Path.obj_eq_of_cons_eq_cons V ⟨Q⟩ r w u v' p (p₁.comp q₀) e e' hp'
          subst hwu
          have hpeq : p = p₁.comp q₀ :=
            eq_of_heq (@Quiver.Path.heq_of_cons_eq_cons V ⟨Q⟩ r w w v' p (p₁.comp q₀) e e' hp')
          have heeq : e = e' :=
            eq_of_heq
              (@Quiver.Path.hom_heq_of_cons_eq_cons V ⟨Q⟩ r w w v' p (p₁.comp q₀) e e' hp')
          subst heeq
          exact Or.inr ⟨⟨i, q₀⟩, (mem_walkSuffixes_iff p q₀).mpr ⟨p₁, hpeq⟩, rfl⟩
      | @cons u _ p₂' e' =>
        change TauCeti.ArrowWalk Q j u at p₂'
        change Q u v' at e'
        change TauCeti.ArrowWalk.cons p e = ((p₁.comp q).comp p₂').cons e' at hp
        have hwu : w = u :=
          @Quiver.Path.obj_eq_of_cons_eq_cons V ⟨Q⟩ r w u v' p ((p₁.comp q).comp p₂') e e' hp
        subst hwu
        have hpeq : p = (p₁.comp q).comp p₂' :=
          eq_of_heq
            (@Quiver.Path.heq_of_cons_eq_cons V ⟨Q⟩ r w w v' p ((p₁.comp q).comp p₂') e e' hp)
        exact Or.inl ((ih q).mpr ⟨hqlen, p₁, p₂', hpeq⟩)

/-- Every suffix of a simple path is a simple path. -/
theorem isPath_of_mem_walkSuffixes {r v : V} {p : TauCeti.ArrowWalk Q r v} (hp : p.IsPath)
    {i : V} {q : TauCeti.ArrowWalk Q i v}
    (hq : (⟨i, q⟩ : (i : V) × TauCeti.ArrowWalk Q i v) ∈ walkSuffixes p) : q.IsPath := by
  obtain ⟨p₁, rfl⟩ := (mem_walkSuffixes_iff p q).mp hq
  exact hp.of_comp_right

/-- Every member `⟨i, j, q⟩ ∈ nonemptySubwalks p` has strictly positive length `0 < q.length`. -/
theorem length_pos_of_mem_nonemptySubwalks {r v : V} {p : TauCeti.ArrowWalk Q r v}
    {i j : V} {q : TauCeti.ArrowWalk Q i j}
    (hq : (⟨i, j, q⟩ : (i : V) × (j : V) × TauCeti.ArrowWalk Q i j) ∈ nonemptySubwalks p) :
    0 < q.length :=
  ((mem_nonemptySubwalks_iff p q).mp hq).1

/-- Every member of `nonemptySubwalks p` of a simple path `p` is a simple path. -/
theorem isPath_of_mem_nonemptySubwalks {r v : V} {p : TauCeti.ArrowWalk Q r v} (hp : p.IsPath)
    {i j : V} {q : TauCeti.ArrowWalk Q i j}
    (hq : (⟨i, j, q⟩ : (i : V) × (j : V) × TauCeti.ArrowWalk Q i j) ∈ nonemptySubwalks p) :
    q.IsPath := by
  obtain ⟨_, p₁, p₂, rfl⟩ := (mem_nonemptySubwalks_iff p q).mp hq
  exact hp.of_comp_left.of_comp_right

/-- Every member `⟨i, j, q⟩ ∈ nonemptySubwalks p` of a simple path `p` joins distinct vertices
`i ≠ j`. -/
theorem ne_of_mem_nonemptySubwalks {r v : V} {p : TauCeti.ArrowWalk Q r v} (hp : p.IsPath)
    {i j : V} {q : TauCeti.ArrowWalk Q i j}
    (hq : (⟨i, j, q⟩ : (i : V) × (j : V) × TauCeti.ArrowWalk Q i j) ∈ nonemptySubwalks p) :
    i ≠ j := by
  intro hij
  subst hij
  have hpath := isPath_of_mem_nonemptySubwalks hp hq
  have hlen := length_pos_of_mem_nonemptySubwalks hq
  have hnil : (⟨q, hpath⟩ : TauCeti.SimplePath Q i i) = TauCeti.SimplePath.nil i :=
    TauCeti.SimplePath.eq_nil ⟨q, hpath⟩
  have hqnil : q = TauCeti.ArrowWalk.nil i := congrArg Subtype.val hnil
  subst hqnil
  simp at hlen

/-- Every member `⟨i, j, q⟩ ∈ nonemptySubwalks p` witnesses `Nonempty (ArrowWalk Q i j)`, and
when `p.IsPath` it satisfies `q.IsPath`, `0 < q.length`, and `i ≠ j`. -/
theorem mem_nonemptySubwalks_spec {r v : V} {p : TauCeti.ArrowWalk Q r v} (hp : p.IsPath)
    {i j : V} {q : TauCeti.ArrowWalk Q i j}
    (hq : (⟨i, j, q⟩ : (i : V) × (j : V) × TauCeti.ArrowWalk Q i j) ∈ nonemptySubwalks p) :
    q.IsPath ∧ 0 < q.length ∧ i ≠ j ∧ Nonempty (TauCeti.ArrowWalk Q i j) :=
  ⟨isPath_of_mem_nonemptySubwalks hp hq, length_pos_of_mem_nonemptySubwalks hq,
    ne_of_mem_nonemptySubwalks hp hq, ⟨q⟩⟩

end Subwalks

/-! ### Shortest-path positivity, detour ratio, and local detouredness -/

section LocalDetouredness

variable {V : Type u} {Q : V → V → Type v}

/-- Under strictly positive link costs on a finite network, the shortest-path cost between any
two distinct reachable vertices `u ≠ v` is strictly positive. -/
theorem shortestPathCost_pos_of_ne [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : ∀ u v (e : Q u v), 0 < t e)
    {u v : V} (huv : u ≠ v) (hreach : Nonempty (TauCeti.ArrowWalk Q u v)) :
    0 < TauCeti.shortestPathCost t u v := by
  have ht0 : 0 ≤ t := fun x y e ↦ (ht x y e).le
  obtain ⟨p, hp⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion ht0 hreach
  have hcoe : ((TauCeti.shortestPathCost t u v : ℝ) : WithTop ℝ) =
      TauCeti.shortestPathCompletion t u v :=
    TauCeti.coe_shortestPathCost_of_nonempty ht0 hreach
  have heq : TauCeti.walkCost t p.1 = TauCeti.shortestPathCost t u v :=
    WithTop.coe_injective (hp.trans hcoe.symm)
  rw [← heq]
  exact walkCost_pos_of_pos_of_ne ht huv p.1

/-- Relative detour ratio `(C(q) - d(i, j)) / d(i, j)` of a directed walk `q` from `i` to `j`.
Guard positivity `0 < TauCeti.shortestPathCost t i j` (or positive link costs with `i ≠ j`)
when interpreting division. -/
noncomputable def detourRatio (t : TauCeti.Assignment Q ℝ) {i j : V}
    (q : TauCeti.ArrowWalk Q i j) : ℝ :=
  (TauCeti.walkCost t q - TauCeti.shortestPathCost t i j) / TauCeti.shortestPathCost t i j

theorem detourRatio_def (t : TauCeti.Assignment Q ℝ) {i j : V} :
    detourRatio t (i := i) (j := j) = fun q ↦
      (TauCeti.walkCost t q - TauCeti.shortestPathCost t i j) / TauCeti.shortestPathCost t i j :=
  rfl

/-- Under nonnegative link costs `0 ≤ t`, every directed walk has nonnegative `detourRatio`. -/
theorem detourRatio_nonneg [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {i j : V} (q : TauCeti.ArrowWalk Q i j) :
    0 ≤ detourRatio t q := by
  rw [detourRatio_def]
  have hle : TauCeti.shortestPathCost t i j ≤ TauCeti.walkCost t q :=
    TauCeti.shortestPathCost_le_walkCost ht (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
      (fun u v e ↦ TauCeti.shortestPathCost_le_arrow ht e) q
  exact div_nonneg (sub_nonneg.mpr hle) (TauCeti.shortestPathCost_nonneg ht i j)

/-- When `0 < TauCeti.shortestPathCost t i j`, `detourRatio t q ≤ γ` iff
`TauCeti.walkCost t q ≤ (1 + γ) * TauCeti.shortestPathCost t i j`. -/
theorem detourRatio_le_iff (t : TauCeti.Assignment Q ℝ) {i j : V} (q : TauCeti.ArrowWalk Q i j)
    (hd : 0 < TauCeti.shortestPathCost t i j) (γ : ℝ) :
    detourRatio t q ≤ γ ↔ TauCeti.walkCost t q ≤ (1 + γ) * TauCeti.shortestPathCost t i j := by
  rw [detourRatio_def]
  dsimp only
  rw [div_le_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- When `0 < TauCeti.shortestPathCost t i j`, `detourRatio t q < γ` iff
`TauCeti.walkCost t q < (1 + γ) * TauCeti.shortestPathCost t i j`. -/
theorem detourRatio_lt_iff (t : TauCeti.Assignment Q ℝ) {i j : V} (q : TauCeti.ArrowWalk Q i j)
    (hd : 0 < TauCeti.shortestPathCost t i j) (γ : ℝ) :
    detourRatio t q < γ ↔ TauCeti.walkCost t q < (1 + γ) * TauCeti.shortestPathCost t i j := by
  rw [detourRatio_def]
  dsimp only
  rw [div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith

private lemma foldl_max_eq_max {α : Type*} (f : α → ℝ) (l : List α) (a b : ℝ) :
    l.foldl (fun acc x ↦ max acc (f x)) (max a b) =
      max a (l.foldl (fun acc x ↦ max acc (f x)) b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, max_assoc, ih]

private lemma foldl_max_ge_init {α : Type*} (f : α → ℝ) (l : List α) (a : ℝ) :
    a ≤ l.foldl (fun acc x ↦ max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a (f x)).trans (ih _)

private lemma foldl_max_le_iff {α : Type*} (f : α → ℝ) (l : List α) (a c : ℝ) :
    l.foldl (fun acc x ↦ max acc (f x)) a ≤ c ↔ a ≤ c ∧ ∀ x ∈ l, f x ≤ c := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma foldl_max_lt_iff {α : Type*} (f : α → ℝ) (l : List α) (a c : ℝ) :
    l.foldl (fun acc x ↦ max acc (f x)) a < c ↔ a < c ∧ ∀ x ∈ l, f x < c := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_lt_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma foldl_max_append_zero {α : Type*} (f : α → ℝ) (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldl (fun acc x ↦ max acc (f x)) 0 =
      max (l₁.foldl (fun acc x ↦ max acc (f x)) 0)
        (l₂.foldl (fun acc x ↦ max acc (f x)) 0) := by
  rw [List.foldl_append]
  have h0 : 0 ≤ l₁.foldl (fun acc x ↦ max acc (f x)) 0 := foldl_max_ge_init f l₁ 0
  have hmax : l₁.foldl (fun acc x ↦ max acc (f x)) 0 =
      max (l₁.foldl (fun acc x ↦ max acc (f x)) 0) 0 := (max_eq_left h0).symm
  conv_lhs => rw [hmax]
  exact foldl_max_eq_max f l₂ _ 0

/-- Local detouredness of an arbitrary directed walk `p`: the maximum over all nonempty
contiguous subwalks `(i, j, q)` of `detourRatio t q`, floored at `0`. -/
noncomputable def walkDetouredness (t : TauCeti.Assignment Q ℝ) {r v : V}
    (p : TauCeti.ArrowWalk Q r v) : ℝ :=
  (nonemptySubwalks p).foldl (fun acc s ↦ max acc (detourRatio t s.2.2)) 0

theorem walkDetouredness_def (t : TauCeti.Assignment Q ℝ) {r v : V} :
    walkDetouredness t (r := r) (v := v) =
      fun p ↦ (nonemptySubwalks p).foldl (fun acc s ↦ max acc (detourRatio t s.2.2)) 0 := rfl

/-- Local detouredness `φ_k` of a simple path `k`: the maximum detour ratio
over all nonempty ordered subpaths of `k`. -/
noncomputable def localDetouredness (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) : ℝ :=
  walkDetouredness t k.1

theorem localDetouredness_def (t : TauCeti.Assignment Q ℝ) {r s : V} :
    localDetouredness t (r := r) (s := s) = fun k ↦ walkDetouredness t k.1 := rfl

@[simp, grind =]
theorem localDetouredness_eq (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) : localDetouredness t k = walkDetouredness t k.1 := rfl

@[simp, grind =]
theorem walkDetouredness_nil (t : TauCeti.Assignment Q ℝ) (r : V) :
    walkDetouredness t (TauCeti.ArrowWalk.nil r : TauCeti.ArrowWalk Q r r) = 0 := by
  simp [walkDetouredness_def]

/-- Exact prefix recurrence for `walkDetouredness` (Algorithm 1.1 Step 3.3): extending `p` by
arrow `e` takes the maximum of `walkDetouredness t p` and the detour ratios of all new suffixes
`s.2.cons e`. -/
theorem walkDetouredness_cons (t : TauCeti.Assignment Q ℝ) {r w v : V}
    (p : TauCeti.ArrowWalk Q r w) (e : Q w v) :
    walkDetouredness t (p.cons e) =
      max (walkDetouredness t p)
        ((walkSuffixes p).foldl (fun acc s ↦ max acc (detourRatio t (s.2.cons e))) 0) := by
  rw [walkDetouredness_def, walkDetouredness_def]
  dsimp only
  rw [nonemptySubwalks_cons,
    foldl_max_append_zero (fun (s : (i : V) × (j : V) × TauCeti.ArrowWalk Q i j) ↦
      detourRatio t s.2.2),
    List.foldl_map]

/-- `walkDetouredness t p` is always nonnegative. -/
theorem walkDetouredness_nonneg (t : TauCeti.Assignment Q ℝ) {r v : V}
    (p : TauCeti.ArrowWalk Q r v) : 0 ≤ walkDetouredness t p := by
  rw [walkDetouredness_def]
  exact foldl_max_ge_init _ _ 0

/-- `localDetouredness t k` is always nonnegative. -/
theorem localDetouredness_nonneg (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) : 0 ≤ localDetouredness t k :=
  walkDetouredness_nonneg t k.1

/-- The detour ratio of any member of `nonemptySubwalks p` is bounded above by
`walkDetouredness t p`. -/
theorem detourRatio_le_walkDetouredness_of_mem (t : TauCeti.Assignment Q ℝ) {r v : V}
    {p : TauCeti.ArrowWalk Q r v} {i j : V} {q : TauCeti.ArrowWalk Q i j}
    (hq : (⟨i, j, q⟩ : (i : V) × (j : V) × TauCeti.ArrowWalk Q i j) ∈ nonemptySubwalks p) :
    detourRatio t q ≤ walkDetouredness t p := by
  rw [walkDetouredness_def]
  exact ((foldl_max_le_iff (fun s ↦ detourRatio t s.2.2) (nonemptySubwalks p) 0 _).mp le_rfl).2
    ⟨i, j, q⟩ hq

/-- The detour ratio of any positive-length contiguous subwalk `q` of `p` is at most
`walkDetouredness t p`. -/
theorem detourRatio_le_walkDetouredness (t : TauCeti.Assignment Q ℝ) {r v i j : V}
    {p : TauCeti.ArrowWalk Q r v} (p₁ : TauCeti.ArrowWalk Q r i) (q : TauCeti.ArrowWalk Q i j)
    (p₂ : TauCeti.ArrowWalk Q j v) (hp : p = (p₁.comp q).comp p₂) (hlen : 0 < q.length) :
    detourRatio t q ≤ walkDetouredness t p :=
  detourRatio_le_walkDetouredness_of_mem t ((mem_nonemptySubwalks_iff p q).mpr ⟨hlen, p₁, p₂, hp⟩)

/-- Characterization of `walkDetouredness t p ≤ γ`: `0 ≤ γ` and every nonempty contiguous
subwalk has detour ratio at most `γ`. -/
theorem walkDetouredness_le_iff (t : TauCeti.Assignment Q ℝ) {r v : V}
    (p : TauCeti.ArrowWalk Q r v) (γ : ℝ) :
    walkDetouredness t p ≤ γ ↔
      0 ≤ γ ∧ ∀ (i j : V) (q : TauCeti.ArrowWalk Q i j),
        (⟨i, j, q⟩ : (i : V) × (j : V) × TauCeti.ArrowWalk Q i j) ∈ nonemptySubwalks p →
          detourRatio t q ≤ γ := by
  rw [walkDetouredness_def, foldl_max_le_iff]
  constructor
  · rintro ⟨hγ, h⟩
    exact ⟨hγ, fun i j q hq ↦ h ⟨i, j, q⟩ hq⟩
  · rintro ⟨hγ, h⟩
    exact ⟨hγ, fun ⟨i, j, q⟩ hq ↦ h i j q hq⟩

/-- Characterization of `walkDetouredness t p < γ`: `0 < γ` and every nonempty contiguous
subwalk has detour ratio strictly less than `γ`. -/
theorem walkDetouredness_lt_iff (t : TauCeti.Assignment Q ℝ) {r v : V}
    (p : TauCeti.ArrowWalk Q r v) (γ : ℝ) :
    walkDetouredness t p < γ ↔
      0 < γ ∧ ∀ (i j : V) (q : TauCeti.ArrowWalk Q i j),
        (⟨i, j, q⟩ : (i : V) × (j : V) × TauCeti.ArrowWalk Q i j) ∈ nonemptySubwalks p →
          detourRatio t q < γ := by
  rw [walkDetouredness_def, foldl_max_lt_iff]
  constructor
  · rintro ⟨hγ, h⟩
    exact ⟨hγ, fun i j q hq ↦ h ⟨i, j, q⟩ hq⟩
  · rintro ⟨hγ, h⟩
    exact ⟨hγ, fun ⟨i, j, q⟩ hq ↦ h i j q hq⟩

/-- `walkDetouredness` is monotone under appending a single arrow. -/
theorem walkDetouredness_mono_cons (t : TauCeti.Assignment Q ℝ) {r w v : V}
    (p : TauCeti.ArrowWalk Q r w) (e : Q w v) :
    walkDetouredness t p ≤ walkDetouredness t (p.cons e) := by
  rw [walkDetouredness_cons]
  exact le_max_left _ _

/-- `walkDetouredness` is monotone along walk prefixes (`p₁` vs `p₁.comp p₂`). -/
theorem walkDetouredness_mono_comp_left (t : TauCeti.Assignment Q ℝ) {r w v : V}
    (p₁ : TauCeti.ArrowWalk Q r w) (p₂ : TauCeti.ArrowWalk Q w v) :
    walkDetouredness t p₁ ≤ walkDetouredness t (p₁.comp p₂) := by
  induction p₂ with
  | nil => rfl
  | cons p₂ e ih =>
    exact ih.trans (walkDetouredness_mono_cons t (p₁.comp p₂) e)

/-- `walkDetouredness` is monotone along walk suffixes (`p₂` vs `p₁.comp p₂`). -/
theorem walkDetouredness_mono_comp_right (t : TauCeti.Assignment Q ℝ) {r w v : V}
    (p₁ : TauCeti.ArrowWalk Q r w) (p₂ : TauCeti.ArrowWalk Q w v) :
    walkDetouredness t p₂ ≤ walkDetouredness t (p₁.comp p₂) := by
  refine (walkDetouredness_le_iff t p₂ _).mpr ⟨walkDetouredness_nonneg t (p₁.comp p₂), ?_⟩
  intro i j q hq
  obtain ⟨hlen, q₁, q₂, hq₂⟩ := (mem_nonemptySubwalks_iff p₂ q).mp hq
  refine detourRatio_le_walkDetouredness t (p₁.comp q₁) q q₂ ?_ hlen
  rw [hq₂]
  simp only [TauCeti.ArrowWalk.comp]
  rw [← @Quiver.Path.comp_assoc V ⟨Q⟩ r w j v p₁ (q₁.comp q) q₂,
    ← @Quiver.Path.comp_assoc V ⟨Q⟩ r w i j p₁ q₁ q]

/-- Under nonnegative link costs `0 ≤ t`, every shortest walk (achieving `shortestPathCost t r s`)
has zero local detouredness (`walkDetouredness t p = 0`). -/
theorem walkDetouredness_eq_zero_of_eq_shortestPathCost [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {r s : V} (p : TauCeti.ArrowWalk Q r s)
    (hp : TauCeti.walkCost t p = TauCeti.shortestPathCost t r s) :
    walkDetouredness t p = 0 := by
  refine le_antisymm ?_ (walkDetouredness_nonneg t p)
  refine (walkDetouredness_le_iff t p 0).mpr ⟨le_rfl, fun i j q hq ↦ ?_⟩
  obtain ⟨_, p₁, p₂, hp_eq⟩ := (mem_nonemptySubwalks_iff p q).mp hq
  have hle1 : TauCeti.shortestPathCost t r i ≤ TauCeti.walkCost t p₁ :=
    TauCeti.shortestPathCost_le_walkCost ht (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
      (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow ht e) p₁
  have hleq : TauCeti.shortestPathCost t i j ≤ TauCeti.walkCost t q :=
    TauCeti.shortestPathCost_le_walkCost ht (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
      (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow ht e) q
  have hle2 : TauCeti.shortestPathCost t j s ≤ TauCeti.walkCost t p₂ :=
    TauCeti.shortestPathCost_le_walkCost ht (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
      (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow ht e) p₂
  have htri1 : TauCeti.shortestPathCost t r s ≤
      TauCeti.shortestPathCost t r j + TauCeti.shortestPathCost t j s :=
    TauCeti.shortestPathCost_triangle ht ⟨p₁.comp q⟩ ⟨p₂⟩
  have htri2 : TauCeti.shortestPathCost t r j ≤
      TauCeti.shortestPathCost t r i + TauCeti.shortestPathCost t i j :=
    TauCeti.shortestPathCost_triangle ht ⟨p₁⟩ ⟨q⟩
  have hsum : TauCeti.walkCost t p₁ + TauCeti.walkCost t q + TauCeti.walkCost t p₂ =
      TauCeti.shortestPathCost t r s := by
    rw [← hp, hp_eq, TauCeti.walkCost_comp, TauCeti.walkCost_comp]
  have hq_eq : TauCeti.walkCost t q = TauCeti.shortestPathCost t i j := by linarith
  rw [detourRatio_def]
  dsimp only
  rw [hq_eq, sub_self, zero_div]

/-- Under nonnegative link costs `0 ≤ t`, every shortest simple path has `localDetouredness = 0`. -/
theorem localDetouredness_eq_zero_of_eq_shortestPathCost [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {r s : V} (k : TauCeti.SimplePath Q r s)
    (hk : pathCost t k = TauCeti.shortestPathCost t r s) : localDetouredness t k = 0 :=
  walkDetouredness_eq_zero_of_eq_shortestPathCost ht k.1 (by simpa using hk)

end LocalDetouredness

/-! ### BCM-LDT weights, choice probabilities, loading, and fixed-point maps -/

section BCMLDTOperators

variable {V : Type u} {Q : V → V → Type v}

/-- Unnormalized BCM-LDT path weight `π_k`:
`(exp(-θ₁ (C_k - τ d_w)) - 1)_+ * (exp(-θ₂ (φ_k - γ)) - 1)_+`. -/
noncomputable def pathWeight (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) : ℝ :=
  max (Real.exp (-θ₁ * (pathCost t k - τ * TauCeti.shortestPathCost t r s)) - 1) 0 *
    max (Real.exp (-θ₂ * (localDetouredness t k - γ)) - 1) 0

theorem pathWeight_def (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) :
    pathWeight θ₁ θ₂ τ γ t k =
      max (Real.exp (-θ₁ * (pathCost t k - τ * TauCeti.shortestPathCost t r s)) - 1) 0 *
        max (Real.exp (-θ₂ * (localDetouredness t k - γ)) - 1) 0 := rfl

/-- `pathWeight` is always nonnegative. -/
theorem pathWeight_nonneg (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) : 0 ≤ pathWeight θ₁ θ₂ τ γ t k := by
  rw [pathWeight_def]
  exact mul_nonneg (le_max_right _ _) (le_max_right _ _)

/-- For `0 < θ₁` and `0 < θ₂`, `pathWeight` is strictly positive if and only if both
`pathCost t k < τ * shortestPathCost t r s` and `localDetouredness t k < γ`. -/
theorem pathWeight_pos_iff {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (τ γ : ℝ)
    (t : TauCeti.Assignment Q ℝ) {r s : V} (k : TauCeti.SimplePath Q r s) :
    0 < pathWeight θ₁ θ₂ τ γ t k ↔
      pathCost t k < τ * TauCeti.shortestPathCost t r s ∧ localDetouredness t k < γ := by
  rw [pathWeight_def]
  have hmul :
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (0 < a * b ↔ 0 < a ∧ 0 < b) := by
    intro a b ha hb
    refine ⟨fun hab ↦ ⟨?_, ?_⟩, fun ⟨ha', hb'⟩ ↦ mul_pos ha' hb'⟩
    · by_contra ha0
      have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) ha
      rw [ha_eq, zero_mul] at hab
      exact lt_irrefl 0 hab
    · by_contra hb0
      have hb_eq : b = 0 := le_antisymm (not_lt.mp hb0) hb
      rw [hb_eq, mul_zero] at hab
      exact lt_irrefl 0 hab
  rw [hmul (le_max_right _ _) (le_max_right _ _)]
  have h1 : 0 < max (Real.exp (-θ₁ * (pathCost t k - τ * TauCeti.shortestPathCost t r s)) - 1) 0 ↔
      pathCost t k < τ * TauCeti.shortestPathCost t r s := by
    rw [lt_max_iff]
    simp only [lt_irrefl, or_false, sub_pos, Real.one_lt_exp_iff]
    constructor
    · intro h
      have hneg : pathCost t k - τ * TauCeti.shortestPathCost t r s < 0 := by nlinarith
      exact sub_lt_zero.mp hneg
    · intro h
      have hneg : pathCost t k - τ * TauCeti.shortestPathCost t r s < 0 := sub_lt_zero.mpr h
      nlinarith
  have h2 : 0 < max (Real.exp (-θ₂ * (localDetouredness t k - γ)) - 1) 0 ↔
      localDetouredness t k < γ := by
    rw [lt_max_iff]
    simp only [lt_irrefl, or_false, sub_pos, Real.one_lt_exp_iff]
    constructor
    · intro h
      have hneg : localDetouredness t k - γ < 0 := by nlinarith
      exact sub_lt_zero.mp hneg
    · intro h
      have hneg : localDetouredness t k - γ < 0 := sub_lt_zero.mpr h
      nlinarith
  exact and_congr h1 h2

/-- For `0 < θ₁` and `0 < θ₂`, `pathWeight` vanishes if and only if either
`τ * shortestPathCost t r s ≤ pathCost t k` or `γ ≤ localDetouredness t k`. -/
theorem pathWeight_eq_zero_iff {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (τ γ : ℝ)
    (t : TauCeti.Assignment Q ℝ) {r s : V} (k : TauCeti.SimplePath Q r s) :
    pathWeight θ₁ θ₂ τ γ t k = 0 ↔
      τ * TauCeti.shortestPathCost t r s ≤ pathCost t k ∨ γ ≤ localDetouredness t k := by
  have hnn : 0 ≤ pathWeight θ₁ θ₂ τ γ t k := pathWeight_nonneg θ₁ θ₂ τ γ t k
  have h0 : pathWeight θ₁ θ₂ τ γ t k = 0 ↔ ¬ 0 < pathWeight θ₁ θ₂ τ γ t k :=
    ⟨fun h hlt ↦ hlt.ne' h, fun h ↦ le_antisymm (not_lt.mp h) hnn⟩
  rw [h0, pathWeight_pos_iff hθ₁ hθ₂, not_and_or, not_lt, not_lt]

/-- `pathWeight` is monotone nondecreasing in the global cost bound `τ` whenever `0 ≤ θ₁` and
`0 ≤ TauCeti.shortestPathCost t r s`. -/
theorem pathWeight_mono_tau {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (θ₂ : ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (γ : ℝ) {t : TauCeti.Assignment Q ℝ} {r s : V}
    (hd : 0 ≤ TauCeti.shortestPathCost t r s) (k : TauCeti.SimplePath Q r s) :
    pathWeight θ₁ θ₂ τ₁ γ t k ≤ pathWeight θ₁ θ₂ τ₂ γ t k := by
  rw [pathWeight_def, pathWeight_def]
  refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
  refine max_le_max_right 0 (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  have hmul : θ₁ * (τ₁ * TauCeti.shortestPathCost t r s) ≤
      θ₁ * (τ₂ * TauCeti.shortestPathCost t r s) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ hd) hθ₁
  linarith

/-- `pathWeight` is monotone nondecreasing in the local detour threshold `γ` whenever `0 ≤ θ₂`. -/
theorem pathWeight_mono_gamma (θ₁ : ℝ) {θ₂ : ℝ} (hθ₂ : 0 ≤ θ₂) (τ : ℝ) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) (t : TauCeti.Assignment Q ℝ) {r s : V} (k : TauCeti.SimplePath Q r s) :
    pathWeight θ₁ θ₂ τ γ₁ t k ≤ pathWeight θ₁ θ₂ τ γ₂ t k := by
  rw [pathWeight_def, pathWeight_def]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
  refine max_le_max_right 0 (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  nlinarith

/-- Any shortest path between reachable vertices with positive shortest-path cost receives
strictly positive weight when `1 < τ`, `0 < γ`, `0 < θ₁`, `0 < θ₂`, and `0 ≤ t`. -/
theorem pathWeight_pos_of_shortestPath [Finite V] [∀ u v, Finite (Q u v)]
    {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hτ : 1 < τ) (hγ : 0 < γ)
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {r s : V}
    (hd : 0 < TauCeti.shortestPathCost t r s) (k : TauCeti.SimplePath Q r s)
    (hk : pathCost t k = TauCeti.shortestPathCost t r s) :
    0 < pathWeight θ₁ θ₂ τ γ t k := by
  rw [pathWeight_pos_iff hθ₁ hθ₂]
  refine ⟨?_, ?_⟩
  · rw [hk]; nlinarith
  · rw [localDetouredness_eq_zero_of_eq_shortestPathCost ht k hk]; exact hγ

section FiniteNetwork

variable [Finite V] [∀ u v, Finite (Q u v)]

/-- Total BCM-LDT path weight `Π^w = ∑_{k ∈ K_w} π_k` for OD pair `(r, s)`. -/
noncomputable def totalWeight (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) : ℝ :=
  ∑ k ∈ TauCeti.simplePathFinset Q r s, pathWeight θ₁ θ₂ τ γ t k

theorem totalWeight_def (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    totalWeight θ₁ θ₂ τ γ t r s =
      ∑ k ∈ TauCeti.simplePathFinset Q r s, pathWeight θ₁ θ₂ τ γ t k := rfl

/-- `totalWeight` is always nonnegative. -/
theorem totalWeight_nonneg (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    0 ≤ totalWeight θ₁ θ₂ τ γ t r s := by
  rw [totalWeight_def]
  exact Finset.sum_nonneg fun k _ ↦ pathWeight_nonneg θ₁ θ₂ τ γ t k

/-- Every simple path weight is bounded above by `totalWeight`. -/
theorem pathWeight_le_totalWeight (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) :
    pathWeight θ₁ θ₂ τ γ t k ≤ totalWeight θ₁ θ₂ τ γ t r s := by
  rw [totalWeight_def]
  exact Finset.single_le_sum (fun k' _ ↦ pathWeight_nonneg θ₁ θ₂ τ γ t k')
    (TauCeti.mem_simplePathFinset k)

/-- `totalWeight` is strictly positive if and only if some simple path from `r` to `s` has
strictly positive `pathWeight`. -/
theorem totalWeight_pos_iff (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    0 < totalWeight θ₁ θ₂ τ γ t r s ↔
      ∃ k : TauCeti.SimplePath Q r s, 0 < pathWeight θ₁ θ₂ τ γ t k := by
  rw [totalWeight_def, Finset.sum_pos_iff_of_nonneg (fun k _ ↦ pathWeight_nonneg θ₁ θ₂ τ γ t k)]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, TauCeti.mem_simplePathFinset k, hk⟩⟩

/-- Under strictly positive link costs, `1 < τ`, `0 < γ`, `0 < θ₁`, `0 < θ₂`, any reachable pair
of distinct vertices `r ≠ s` has strictly positive `totalWeight`. -/
theorem totalWeight_pos_of_ne {θ₁ θ₂ τ γ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hτ : 1 < τ)
    (hγ : 0 < γ) {t : TauCeti.Assignment Q ℝ} (ht : ∀ u v (e : Q u v), 0 < t e)
    {r s : V} (hrs : r ≠ s) (hreach : Nonempty (TauCeti.ArrowWalk Q r s)) :
    0 < totalWeight θ₁ θ₂ τ γ t r s := by
  have ht0 : 0 ≤ t := fun u v e ↦ (ht u v e).le
  obtain ⟨k, hk⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion ht0 hreach
  have hcoe : ((TauCeti.shortestPathCost t r s : ℝ) : WithTop ℝ) =
      TauCeti.shortestPathCompletion t r s :=
    TauCeti.coe_shortestPathCost_of_nonempty ht0 hreach
  have hck : pathCost t k = TauCeti.shortestPathCost t r s :=
    WithTop.coe_injective (hk.trans hcoe.symm)
  have hd : 0 < TauCeti.shortestPathCost t r s := shortestPathCost_pos_of_ne ht hrs hreach
  exact (totalWeight_pos_iff θ₁ θ₂ τ γ t r s).mpr
    ⟨k, pathWeight_pos_of_shortestPath hθ₁ hθ₂ hτ hγ ht0 hd k hck⟩

/-- `totalWeight` is monotone nondecreasing in `τ` when `0 ≤ θ₁` and
`0 ≤ TauCeti.shortestPathCost t r s`. -/
theorem totalWeight_mono_tau {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (θ₂ : ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (γ : ℝ) {t : TauCeti.Assignment Q ℝ} {r s : V}
    (hd : 0 ≤ TauCeti.shortestPathCost t r s) :
    totalWeight θ₁ θ₂ τ₁ γ t r s ≤ totalWeight θ₁ θ₂ τ₂ γ t r s := by
  rw [totalWeight_def, totalWeight_def]
  exact Finset.sum_le_sum fun k _ ↦ pathWeight_mono_tau hθ₁ θ₂ hτ γ hd k

/-- `totalWeight` is monotone nondecreasing in `γ` when `0 ≤ θ₂`. -/
theorem totalWeight_mono_gamma (θ₁ : ℝ) {θ₂ : ℝ} (hθ₂ : 0 ≤ θ₂) (τ : ℝ) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) (t : TauCeti.Assignment Q ℝ) (r s : V) :
    totalWeight θ₁ θ₂ τ γ₁ t r s ≤ totalWeight θ₁ θ₂ τ γ₂ t r s := by
  rw [totalWeight_def, totalWeight_def]
  exact Finset.sum_le_sum fun k _ ↦ pathWeight_mono_gamma θ₁ hθ₂ τ hγ t k

/-- Accumulated link weight `Π^w_a = ∑_{k ∈ K_w} δ_{ak} π_k` for OD pair `(r, s)` on link `a`. -/
noncomputable def linkWeight (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {u v : V} (a : Q u v) : ℝ := by
  classical
  exact ∑ k ∈ TauCeti.simplePathFinset Q r s,
    if ⟨u, v, a⟩ ∈ k.1.arrows then pathWeight θ₁ θ₂ τ γ t k else 0

theorem linkWeight_def (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {u v : V} (a : Q u v) :
    linkWeight θ₁ θ₂ τ γ t r s a =
      (by classical
        exact ∑ k ∈ TauCeti.simplePathFinset Q r s,
          if ⟨u, v, a⟩ ∈ k.1.arrows then pathWeight θ₁ θ₂ τ γ t k else 0) := rfl

/-- Filtered-sum representation of `linkWeight`. -/
theorem linkWeight_eq_sum_filter [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V) {u v : V} (a : Q u v) :
    linkWeight θ₁ θ₂ τ γ t r s a =
      ∑ k ∈ (TauCeti.simplePathFinset Q r s).filter (fun k ↦ ⟨u, v, a⟩ ∈ k.1.arrows),
        pathWeight θ₁ θ₂ τ γ t k := by
  classical
  rw [linkWeight_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> rfl

/-- `linkWeight` is always nonnegative. -/
theorem linkWeight_nonneg (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {u v : V} (a : Q u v) : 0 ≤ linkWeight θ₁ θ₂ τ γ t r s a := by
  classical
  rw [linkWeight_def]
  exact Finset.sum_nonneg fun k _ ↦ by
    split_ifs <;> [exact pathWeight_nonneg θ₁ θ₂ τ γ t k; exact le_rfl]

/-- `linkWeight` never exceeds `totalWeight`. -/
theorem linkWeight_le_totalWeight (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r s : V)
    {u v : V} (a : Q u v) : linkWeight θ₁ θ₂ τ γ t r s a ≤ totalWeight θ₁ θ₂ τ γ t r s := by
  classical
  rw [linkWeight_def, totalWeight_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact pathWeight_nonneg θ₁ θ₂ τ γ t k

/-- `linkWeight` is monotone nondecreasing in `τ` when `0 ≤ θ₁` and
`0 ≤ TauCeti.shortestPathCost t r s`. -/
theorem linkWeight_mono_tau {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (θ₂ : ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (γ : ℝ) {t : TauCeti.Assignment Q ℝ} {r s : V}
    (hd : 0 ≤ TauCeti.shortestPathCost t r s) {u v : V} (a : Q u v) :
    linkWeight θ₁ θ₂ τ₁ γ t r s a ≤ linkWeight θ₁ θ₂ τ₂ γ t r s a := by
  classical
  rw [linkWeight_def, linkWeight_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs
  · exact pathWeight_mono_tau hθ₁ θ₂ hτ γ hd k
  · exact le_rfl

/-- `linkWeight` is monotone nondecreasing in `γ` when `0 ≤ θ₂`. -/
theorem linkWeight_mono_gamma (θ₁ : ℝ) {θ₂ : ℝ} (hθ₂ : 0 ≤ θ₂) (τ : ℝ) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) (t : TauCeti.Assignment Q ℝ) (r s : V) {u v : V} (a : Q u v) :
    linkWeight θ₁ θ₂ τ γ₁ t r s a ≤ linkWeight θ₁ θ₂ τ γ₂ t r s a := by
  classical
  rw [linkWeight_def, linkWeight_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs
  · exact pathWeight_mono_gamma θ₁ hθ₂ τ hγ t k
  · exact le_rfl

/-- BCM-LDT path choice probability `P_k = π_k / Π^w`.
Guard positivity `0 < totalWeight θ₁ θ₂ τ γ t r s` when using ratio properties. -/
noncomputable def choiceProb (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) : ℝ :=
  pathWeight θ₁ θ₂ τ γ t k / totalWeight θ₁ θ₂ τ γ t r s

theorem choiceProb_def (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) :
    choiceProb θ₁ θ₂ τ γ t k = pathWeight θ₁ θ₂ τ γ t k / totalWeight θ₁ θ₂ τ γ t r s := rfl

/-- `choiceProb` is always nonnegative. -/
theorem choiceProb_nonneg (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) : 0 ≤ choiceProb θ₁ θ₂ τ γ t k :=
  div_nonneg (pathWeight_nonneg θ₁ θ₂ τ γ t k) (totalWeight_nonneg θ₁ θ₂ τ γ t r s)

/-- `choiceProb` is at most `1`. -/
theorem choiceProb_le_one (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) : choiceProb θ₁ θ₂ τ γ t k ≤ 1 := by
  rw [choiceProb_def]
  rcases eq_or_lt_of_le (totalWeight_nonneg θ₁ θ₂ τ γ t r s) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (pathWeight_le_totalWeight θ₁ θ₂ τ γ t k)

/-- When `0 < totalWeight θ₁ θ₂ τ γ t r s`, `choiceProb ... k > 0` iff `pathWeight ... k > 0`. -/
theorem choiceProb_pos_iff {θ₁ θ₂ τ γ : ℝ} {t : TauCeti.Assignment Q ℝ} {r s : V}
    (htot : 0 < totalWeight θ₁ θ₂ τ γ t r s) (k : TauCeti.SimplePath Q r s) :
    0 < choiceProb θ₁ θ₂ τ γ t k ↔ 0 < pathWeight θ₁ θ₂ τ γ t k := by
  rw [choiceProb_def, div_pos_iff_of_pos_right htot]

/-- When `0 < totalWeight θ₁ θ₂ τ γ t r s`, the choice probabilities over `simplePathFinset Q r s`
sum to `1`. -/
theorem sum_choiceProb_eq_one {θ₁ θ₂ τ γ : ℝ} {t : TauCeti.Assignment Q ℝ} {r s : V}
    (htot : 0 < totalWeight θ₁ θ₂ τ γ t r s) :
    ∑ k ∈ TauCeti.simplePathFinset Q r s, choiceProb θ₁ θ₂ τ γ t k = 1 := by
  simp only [choiceProb_def, ← Finset.sum_div, ← totalWeight_def]
  exact div_self htot.ne'

/-- Single-OD link loading assigning `q₀ * P_k(t)` along every simple path `k` from `r₀` to
`s₀`. -/
noncomputable def odLoading (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ)
    (r₀ s₀ : V) (q₀ : ℝ) : TauCeti.Assignment Q ℝ :=
  TauCeti.pathFlowToArc (ι := Unit) (s := fun _ ↦ r₀) (t := fun _ ↦ s₀)
    (fun _ k ↦ q₀ * choiceProb θ₁ θ₂ τ γ t k) ()

theorem odLoading_def (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r₀ s₀ : V) (q₀ : ℝ) :
    odLoading θ₁ θ₂ τ γ t r₀ s₀ q₀ =
      TauCeti.pathFlowToArc (ι := Unit) (s := fun _ ↦ r₀) (t := fun _ ↦ s₀)
        (fun _ k ↦ q₀ * choiceProb θ₁ θ₂ τ γ t k) () := rfl

/-- Filtered path-sum formula for `odLoading` on an arrow `a : Q u v`. -/
theorem odLoading_eq_sum_filter [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r₀ s₀ : V) (q₀ : ℝ)
    {u v : V} (a : Q u v) :
    odLoading θ₁ θ₂ τ γ t r₀ s₀ q₀ a =
      ∑ k ∈ (TauCeti.simplePathFinset Q r₀ s₀).filter (fun k ↦ ⟨u, v, a⟩ ∈ k.1.arrows),
        q₀ * choiceProb θ₁ θ₂ τ γ t k := by
  classical
  rw [odLoading_def, TauCeti.pathFlowToArc_apply_eq_sum_filter]
  exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl

/-- Link-weight ratio formula `q₀ * (Π^w_a / Π^w)` for `odLoading` on an arrow `a : Q u v`. -/
@[simp, grind =]
theorem odLoading_apply (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r₀ s₀ : V) (q₀ : ℝ)
    {u v : V} (a : Q u v) :
    odLoading θ₁ θ₂ τ γ t r₀ s₀ q₀ a =
      q₀ * (linkWeight θ₁ θ₂ τ γ t r₀ s₀ a / totalWeight θ₁ θ₂ τ γ t r₀ s₀) := by
  classical
  rw [odLoading_eq_sum_filter, linkWeight_eq_sum_filter]
  simp only [choiceProb_def, ← Finset.mul_sum, ← Finset.sum_div]

/-- For nonnegative OD demand `0 ≤ q₀`, `odLoading` is nonnegative on every link. -/
theorem odLoading_nonneg (θ₁ θ₂ τ γ : ℝ) (t : TauCeti.Assignment Q ℝ) (r₀ s₀ : V)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) : 0 ≤ odLoading θ₁ θ₂ τ γ t r₀ s₀ q₀ := by
  rw [odLoading_def]
  exact TauCeti.pathFlowToArc_nonneg (fun _ k ↦ mul_nonneg hq₀ (choiceProb_nonneg θ₁ θ₂ τ γ t k)) ()

section MultiOD

variable {ι : Type*} [Fintype ι]

/-- Multi-commodity BCM-LDT link loading `L(t)`,
defined as the aggregate arc flow of `q_w * P_k(t)`. -/
noncomputable def linkLoading (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (t : TauCeti.Assignment Q ℝ) : TauCeti.Assignment Q ℝ :=
  TauCeti.totalArcFlow
    (TauCeti.pathFlowToArc (s := r) (t := s) fun w k ↦ q w * choiceProb θ₁ θ₂ τ γ t k)

theorem linkLoading_def (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (t : TauCeti.Assignment Q ℝ) :
    linkLoading θ₁ θ₂ τ γ r s q t =
      TauCeti.totalArcFlow
        (TauCeti.pathFlowToArc (s := r) (t := s) fun w k ↦ q w * choiceProb θ₁ θ₂ τ γ t k) := rfl

/-- Exact equality matching `linkLoading` to `TauCeti.totalArcFlow` of `TauCeti.pathFlowToArc`. -/
theorem linkLoading_eq_totalArcFlow (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (t : TauCeti.Assignment Q ℝ) :
    linkLoading θ₁ θ₂ τ γ r s q t =
      TauCeti.totalArcFlow
        (TauCeti.pathFlowToArc (s := r) (t := s) fun w k ↦ q w * choiceProb θ₁ θ₂ τ γ t k) := rfl

/-- `linkLoading` on arrow `a` equals the sum of single-OD loadings `odLoading`. -/
@[simp, grind =]
theorem linkLoading_apply (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (t : TauCeti.Assignment Q ℝ) {u v : V} (a : Q u v) :
    linkLoading θ₁ θ₂ τ γ r s q t a = ∑ w, odLoading θ₁ θ₂ τ γ t (r w) (s w) (q w) a := by
  classical
  rw [linkLoading_def, TauCeti.totalArcFlow_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [TauCeti.pathFlowToArc_apply_eq_sum_filter, odLoading_eq_sum_filter]

/-- Path-probability sum formula for `linkLoading`. -/
theorem linkLoading_apply_eq_sum [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ) (t : TauCeti.Assignment Q ℝ)
    {u v : V} (a : Q u v) :
    linkLoading θ₁ θ₂ τ γ r s q t a =
      ∑ w, ∑ k ∈ (TauCeti.simplePathFinset Q (r w) (s w)).filter
        (fun k ↦ ⟨u, v, a⟩ ∈ k.1.arrows), q w * choiceProb θ₁ θ₂ τ γ t k := by
  simp only [linkLoading_apply, odLoading_eq_sum_filter]

/-- Ratio-of-weights formula `∑_w q_w Π^w_a / Π^w` for `linkLoading`. -/
theorem linkLoading_eq_sum_div (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (t : TauCeti.Assignment Q ℝ) {u v : V} (a : Q u v) :
    linkLoading θ₁ θ₂ τ γ r s q t a =
      ∑ w, q w *
        (linkWeight θ₁ θ₂ τ γ t (r w) (s w) a / totalWeight θ₁ θ₂ τ γ t (r w) (s w)) := by
  simp only [linkLoading_apply, odLoading_apply]

/-- For nonnegative OD demands `0 ≤ q`, `linkLoading` is nonnegative on every link. -/
theorem linkLoading_nonneg (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    (t : TauCeti.Assignment Q ℝ) : 0 ≤ linkLoading θ₁ θ₂ τ γ r s q t := by
  rw [linkLoading_def]
  exact TauCeti.totalArcFlow_nonneg fun w ↦
    TauCeti.pathFlowToArc_nonneg (fun w' k ↦ mul_nonneg (hq w') (choiceProb_nonneg θ₁ θ₂ τ γ t k)) w

/-- Path-flow fixed-point operator `H_k(h) = q_w P_k(t(Δ h))`. -/
noncomputable def pathUpdate (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ)
    (w : ι) (k : TauCeti.SimplePath Q (r w) (s w)) : ℝ :=
  q w * choiceProb θ₁ θ₂ τ γ (costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h))) k

theorem pathUpdate_def (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ) :
    pathUpdate θ₁ θ₂ τ γ r s q costFn h =
      fun w k ↦
        q w * choiceProb θ₁ θ₂ τ γ (costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h))) k :=
  rfl

@[simp, grind =]
theorem pathUpdate_apply (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ)
    (w : ι) (k : TauCeti.SimplePath Q (r w) (s w)) :
    pathUpdate θ₁ θ₂ τ γ r s q costFn h w k =
      q w * choiceProb θ₁ θ₂ τ γ (costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h))) k :=
  rfl

/-- Under nonnegative demands `0 ≤ q`, `pathUpdate` produces nonnegative path flows. -/
theorem pathUpdate_nonneg (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ)
    (w : ι) (k : TauCeti.SimplePath Q (r w) (s w)) :
    0 ≤ pathUpdate θ₁ θ₂ τ γ r s q costFn h w k :=
  mul_nonneg (hq w) (choiceProb_nonneg θ₁ θ₂ τ γ _ k)

/-- Whenever the total weight for OD pair `w` under `costFn (Δ h)` is strictly positive,
the updated path flows `pathUpdate ... h w` sum to demand `q w`. -/
theorem sum_pathUpdate_eq (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ) (w : ι)
    (htot : 0 < totalWeight θ₁ θ₂ τ γ
      (costFn (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h))) (r w) (s w)) :
    ∑ k ∈ TauCeti.simplePathFinset Q (r w) (s w), pathUpdate θ₁ θ₂ τ γ r s q costFn h w k =
      q w := by
  simp only [pathUpdate_apply, ← Finset.mul_sum, sum_choiceProb_eq_one htot, mul_one]

/-- Link-flow fixed-point operator `F(x) = L(t(x))`. -/
noncomputable def linkUpdate (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) : TauCeti.Assignment Q ℝ :=
  linkLoading θ₁ θ₂ τ γ r s q (costFn x)

theorem linkUpdate_def (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ) :
    linkUpdate θ₁ θ₂ τ γ r s q costFn = fun x ↦ linkLoading θ₁ θ₂ τ γ r s q (costFn x) := rfl

@[simp, grind =]
theorem linkUpdate_apply (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    linkUpdate θ₁ θ₂ τ γ r s q costFn x = linkLoading θ₁ θ₂ τ γ r s q (costFn x) := rfl

/-- Exact equivalence between path-flow and link-flow fixed-point operators under projection
`x = Δ h`: `Δ(H(h)) = F(Δ h)`. -/
theorem linkUpdate_totalArcFlow (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) (q : ι → ℝ)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ) :
    TauCeti.totalArcFlow (TauCeti.pathFlowToArc (pathUpdate θ₁ θ₂ τ γ r s q costFn h)) =
      linkUpdate θ₁ θ₂ τ γ r s q costFn
        (TauCeti.totalArcFlow (TauCeti.pathFlowToArc h)) := rfl

/-- Under nonnegative demands `0 ≤ q`, `linkUpdate` produces nonnegative link flows. -/
theorem linkUpdate_nonneg (θ₁ θ₂ τ γ : ℝ) (r s : ι → V) {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w)
    (costFn : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    0 ≤ linkUpdate θ₁ θ₂ τ γ r s q costFn x :=
  linkLoading_nonneg θ₁ θ₂ τ γ r s hq (costFn x)

end MultiOD

end FiniteNetwork

end BCMLDTOperators

/-! ### Experimental link costs, OD-restricted subquivers, and tail share -/

section ExperimentalAndTail

/-- Anaheim BPR travel-time plus distance-scaled link cost function:
`t₀ * (1 + α * (x / cap) ^ β) + 0.5 * (0.3 / 1000 * lenFt)`. -/
noncomputable def bprLinkCost (t₀ cap α β lenFt x : ℝ) : ℝ :=
  t₀ * (1 + α * (x / cap) ^ β) + 0.5 * (0.3 / 1000 * lenFt)

theorem bprLinkCost_def (t₀ cap α β lenFt x : ℝ) :
    bprLinkCost t₀ cap α β lenFt x =
      t₀ * (1 + α * (x / cap) ^ β) + 0.5 * (0.3 / 1000 * lenFt) := rfl

/-- Nonnegativity of `bprLinkCost` under nonnegative parameters and flow `0 ≤ x`. -/
theorem bprLinkCost_nonneg {t₀ cap α β lenFt x : ℝ} (ht₀ : 0 ≤ t₀) (hcap : 0 ≤ cap)
    (hα : 0 ≤ α) (hlen : 0 ≤ lenFt) (hx : 0 ≤ x) :
    0 ≤ bprLinkCost t₀ cap α β lenFt x := by
  rw [bprLinkCost_def]
  have hrpow : 0 ≤ (x / cap) ^ β := Real.rpow_nonneg (div_nonneg hx hcap) β
  have h1 : 0 ≤ t₀ * (1 + α * (x / cap) ^ β) :=
    mul_nonneg ht₀ (add_nonneg zero_le_one (mul_nonneg hα hrpow))
  have h2 : 0 ≤ 0.5 * (0.3 / 1000 * lenFt) := by positivity
  exact add_nonneg h1 h2

/-- Strict positivity of `bprLinkCost` when `0 < t₀`, `0 ≤ cap`, `0 ≤ α`, `0 ≤ lenFt`,
and `0 ≤ x`. -/
theorem bprLinkCost_pos {t₀ cap α β lenFt x : ℝ} (ht₀ : 0 < t₀) (hcap : 0 ≤ cap)
    (hα : 0 ≤ α) (hlen : 0 ≤ lenFt) (hx : 0 ≤ x) :
    0 < bprLinkCost t₀ cap α β lenFt x := by
  rw [bprLinkCost_def]
  have hrpow : 0 ≤ (x / cap) ^ β := Real.rpow_nonneg (div_nonneg hx hcap) β
  have h1 : 0 < t₀ * (1 + α * (x / cap) ^ β) :=
    mul_pos ht₀ (by linarith [mul_nonneg hα hrpow])
  have h2 : 0 ≤ 0.5 * (0.3 / 1000 * lenFt) := by positivity
  linarith

/-- Monotonicity of `bprLinkCost` in flow `x ≥ 0` when `0 ≤ t₀`, `0 < cap`, `0 ≤ α`, `0 ≤ β`. -/
theorem bprLinkCost_mono {t₀ cap α β lenFt x₁ x₂ : ℝ} (ht₀ : 0 ≤ t₀) (hcap : 0 < cap)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) :
    bprLinkCost t₀ cap α β lenFt x₁ ≤ bprLinkCost t₀ cap α β lenFt x₂ := by
  rw [bprLinkCost_def, bprLinkCost_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (1 : ℝ))
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg hx₁ hcap.le)
            (div_le_div_of_nonneg_right hle hcap.le) hβ) hα)) ht₀)
    le_rfl

section ODSubquiver

variable {V : Type u}

/-- Arrow family restricted for OD pair `(r, s)`: links incident to OD nodes in `odNodes` can
only leave `r` or enter `s`, preventing paths from passing through intermediate OD nodes. -/
def odSubquiver (Q : V → V → Type v) (odNodes : Set V) (r s u v : V) : Type v :=
  Subtype fun _ : Q u v ↦ (u ∈ odNodes → u = r) ∧ (v ∈ odNodes → v = s)

theorem odSubquiver_def (Q : V → V → Type v) (odNodes : Set V) (r s u v : V) :
    odSubquiver Q odNodes r s u v =
      Subtype fun _ : Q u v ↦ (u ∈ odNodes → u = r) ∧ (v ∈ odNodes → v = s) := rfl

namespace odSubquiver

variable {Q : V → V → Type v} {odNodes : Set V} {r s : V}

/-- Finiteness of `odSubquiver Q odNodes r s u v` inherited from `Finite (Q u v)`. -/
instance instFinite {u v : V} [Finite (Q u v)] : Finite (odSubquiver Q odNodes r s u v) :=
  Subtype.finite

/-- Construct an arrow in `odSubquiver Q odNodes r s u v`. -/
def mkHom {u v : V} (e : Q u v) (hu : u ∈ odNodes → u = r) (hv : v ∈ odNodes → v = s) :
    odSubquiver Q odNodes r s u v :=
  ⟨e, hu, hv⟩

/-- Underlying arrow in `Q u v` of an arrow in `odSubquiver Q odNodes r s u v`. -/
def hom {u v : V} (e : odSubquiver Q odNodes r s u v) : Q u v := e.1

theorem hom_def {u v : V} (e : odSubquiver Q odNodes r s u v) : e.hom = e.1 := rfl

@[simp, grind =]
theorem hom_mkHom {u v : V} (e : Q u v) (hu : u ∈ odNodes → u = r)
    (hv : v ∈ odNodes → v = s) : (mkHom (odNodes := odNodes) e hu hv).hom = e := rfl

@[ext]
theorem ext {u v : V} {e₁ e₂ : odSubquiver Q odNodes r s u v} (h : e₁.hom = e₂.hom) :
    e₁ = e₂ :=
  Subtype.ext h

/-- Source-endpoint OD restriction for an arrow in `odSubquiver Q odNodes r s`. -/
theorem source_eq {u v : V} (e : odSubquiver Q odNodes r s u v) (hu : u ∈ odNodes) : u = r :=
  e.2.1 hu

/-- Target-endpoint OD restriction for an arrow in `odSubquiver Q odNodes r s`. -/
theorem target_eq {u v : V} (e : odSubquiver Q odNodes r s u v) (hv : v ∈ odNodes) : v = s :=
  e.2.2 hv

/-- Restriction of a link cost assignment `t` on `Q` to `odSubquiver Q odNodes r s`. -/
def costRestrict (odNodes : Set V) (r s : V) (t : TauCeti.Assignment Q ℝ) :
    TauCeti.Assignment (odSubquiver Q odNodes r s) ℝ :=
  fun _ _ e ↦ t e.hom

theorem costRestrict_def (odNodes : Set V) (r s : V) (t : TauCeti.Assignment Q ℝ) :
    costRestrict odNodes r s t = fun _ _ e ↦ t e.hom := rfl

@[simp, grind =]
theorem costRestrict_apply (odNodes : Set V) (r s : V) (t : TauCeti.Assignment Q ℝ)
    {u v : V} (e : odSubquiver Q odNodes r s u v) :
    costRestrict odNodes r s t e = t e.hom := rfl

/-- Lift a walk in `odSubquiver Q odNodes r s` to a walk in the ambient arrow family `Q`. -/
def walkLift {a : V} :
    ∀ {b : V}, TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a b → TauCeti.ArrowWalk Q a b
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil a
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (walkLift p).cons e.hom

@[simp, grind =]
theorem walkLift_nil (a : V) :
    walkLift (TauCeti.ArrowWalk.nil a : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a a) =
      TauCeti.ArrowWalk.nil a := rfl

@[simp, grind =]
theorem walkLift_cons {a b c : V} (p : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a b)
    (e : odSubquiver Q odNodes r s b c) :
    walkLift (p.cons e) = (walkLift p).cons e.hom := rfl

/-- Lifting a walk from `odSubquiver Q odNodes r s` to `Q` preserves its vertex sequence. -/
@[simp, grind =]
theorem vertices_walkLift {a b : V}
    (p : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a b) :
    (walkLift p).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [walkLift_cons, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, ih]

/-- A walk in `odSubquiver Q odNodes r s` is a simple path iff its lift in `Q` is. -/
theorem isPath_walkLift_iff {a b : V}
    (p : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a b) :
    (walkLift p).IsPath ↔ p.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.isPath_def, vertices_walkLift]

/-- Cost of a walk under `costRestrict` equals the cost of its lifted walk in `Q`. -/
@[simp, grind =]
theorem walkCost_costRestrict (t : TauCeti.Assignment Q ℝ) {a b : V}
    (p : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a b) :
    TauCeti.walkCost (costRestrict odNodes r s t) p = TauCeti.walkCost t (walkLift p) := by
  induction p with
  | nil => simp
  | cons p e ih => simp [TauCeti.walkCost_cons, ih]

private lemma source_eq_of_length_pos_left {a v : V}
    (p : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) v a) (hp : 0 < p.length)
    (hv : v ∈ odNodes) : v = r := by
  induction p with
  | nil => simp at hp
  | @cons u _ p' e ih =>
    change TauCeti.ArrowWalk (odSubquiver Q odNodes r s) v u at p'
    change odSubquiver Q odNodes r s u _ at e
    cases Nat.eq_zero_or_pos p'.length with
    | inl h0 =>
      obtain rfl : v = u := @Quiver.Path.eq_of_length_zero _ ⟨_⟩ v u p' h0
      exact e.source_eq hv
    | inr hpos => exact ih hpos

private lemma target_eq_of_length_pos_right {a v : V}
    (p : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a v) (hp : 0 < p.length)
    (hv : v ∈ odNodes) : v = s := by
  cases p with
  | nil => simp at hp
  | cons _ e => exact e.target_eq hv

/-- Any vertex splitting a walk in `odSubquiver Q odNodes r s` into two positive-length subwalks
can belong to `odNodes` only if it equals both `r` and `s`. -/
theorem interior_eq_of_comp {a v b : V}
    (p₁ : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a v)
    (p₂ : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) v b)
    (hp₁ : 0 < p₁.length) (hp₂ : 0 < p₂.length) (hv : v ∈ odNodes) :
    v = r ∧ v = s :=
  ⟨source_eq_of_length_pos_left p₂ hp₂ hv, target_eq_of_length_pos_right p₁ hp₁ hv⟩

/-- Any vertex visited by a walk `p` in `odSubquiver Q odNodes r s` other than its endpoints
`a` and `b` cannot lie in `odNodes` unless `v = r ∧ v = s`. -/
theorem notMem_odNodes_of_mem_vertices_ne {a b v : V}
    (p : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a b) (hv_mem : v ∈ p.vertices)
    (hva : v ≠ a) (hvb : v ≠ b) (hvr_or : v ≠ r ∨ v ≠ s) : v ∉ odNodes := by
  intro hv_od
  obtain ⟨p₁, p₂, -⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨odSubquiver Q odNodes r s⟩ a b p v hv_mem
  change TauCeti.ArrowWalk (odSubquiver Q odNodes r s) a v at p₁
  change TauCeti.ArrowWalk (odSubquiver Q odNodes r s) v b at p₂
  have hp₁ : 0 < p₁.length := by
    by_contra h0
    exact hva
      (@Quiver.Path.eq_of_length_zero V ⟨odSubquiver Q odNodes r s⟩ a v p₁
        (Nat.eq_zero_of_not_pos h0)).symm
  have hp₂ : 0 < p₂.length := by
    by_contra h0
    exact hvb
      (@Quiver.Path.eq_of_length_zero V ⟨odSubquiver Q odNodes r s⟩ v b p₂
        (Nat.eq_zero_of_not_pos h0))
  have ⟨hr, hs⟩ := interior_eq_of_comp p₁ p₂ hp₁ hp₂ hv_od
  rcases hvr_or with hnr | hns <;> [exact hnr hr; exact hns hs]

/-- A walk from `r` to `s` in `odSubquiver Q odNodes r s` visits no vertex of `odNodes` other
than `r` and `s`. -/
theorem mem_vertices_notMem_odNodes {v : V}
    (p : TauCeti.ArrowWalk (odSubquiver Q odNodes r s) r s) (hv_mem : v ∈ p.vertices)
    (hvr : v ≠ r) (hvs : v ≠ s) : v ∉ odNodes :=
  notMem_odNodes_of_mem_vertices_ne p hv_mem hvr hvs (Or.inl hvr)

/-- Under nonnegative link costs `0 ≤ t`, the ambient shortest-path completion `d(i, j)` in `Q`
never exceeds the shortest-path completion in `odSubquiver Q odNodes r s` under
`costRestrict odNodes r s t`. -/
theorem shortestPathCompletion_le_costRestrict [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) (i j : V) :
    TauCeti.shortestPathCompletion t i j ≤
      TauCeti.shortestPathCompletion (costRestrict odNodes r s t) i j := by
  by_cases hreach : Nonempty (TauCeti.ArrowWalk (odSubquiver Q odNodes r s) i j)
  · have htres : 0 ≤ costRestrict odNodes r s t := fun u v e ↦ ht u v e.hom
    obtain ⟨p, hp⟩ :=
      TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion htres hreach
    rw [← hp, walkCost_costRestrict]
    exact TauCeti.shortestPathCompletion_le_walkCost ht (walkLift p.1)
  · have htop : TauCeti.shortestPathCompletion (costRestrict odNodes r s t) i j = ⊤ := by
      by_contra hne
      have htres : 0 ≤ costRestrict odNodes r s t := fun u v e ↦ ht u v e.hom
      exact hreach ((TauCeti.shortestPathCompletion_ne_top_iff htres).mp hne)
    rw [htop]
    exact le_top

/-- Under nonnegative link costs `0 ≤ t`, whenever `j` is reachable from `i` in
`odSubquiver Q odNodes r s`, the ambient `shortestPathCost t i j` is at most
`shortestPathCost (costRestrict odNodes r s t) i j`. -/
theorem shortestPathCost_le_costRestrict [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {i j : V}
    (hreach : Nonempty (TauCeti.ArrowWalk (odSubquiver Q odNodes r s) i j)) :
    TauCeti.shortestPathCost t i j ≤
      TauCeti.shortestPathCost (costRestrict odNodes r s t) i j := by
  have htres : 0 ≤ costRestrict odNodes r s t := fun u v e ↦ ht u v e.hom
  have hreachQ : Nonempty (TauCeti.ArrowWalk Q i j) := ⟨walkLift hreach.some⟩
  refine WithTop.coe_le_coe.mp ?_
  rw [TauCeti.coe_shortestPathCost_of_nonempty ht hreachQ,
    TauCeti.coe_shortestPathCost_of_nonempty htres hreach]
  exact shortestPathCompletion_le_costRestrict ht i j

end odSubquiver

end ODSubquiver

section TailShare

variable {V : Type u} {Q : V → V → Type v}

/-- Relative cost `R_k = C_k / d_w` of a simple path `k` (Appendix B.1). -/
noncomputable def relativeCost (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) : ℝ :=
  pathCost t k / TauCeti.shortestPathCost t r s

theorem relativeCost_def (t : TauCeti.Assignment Q ℝ) {r s : V}
    (k : TauCeti.SimplePath Q r s) :
    relativeCost t k = pathCost t k / TauCeti.shortestPathCost t r s := rfl

/-- Under nonnegative link costs `0 ≤ t`, `relativeCost t k` is nonnegative. -/
theorem relativeCost_nonneg [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {r s : V} (k : TauCeti.SimplePath Q r s) :
    0 ≤ relativeCost t k := by
  rw [relativeCost_def]
  exact div_nonneg (pathCost_nonneg ht k) (TauCeti.shortestPathCost_nonneg ht r s)

/-- When `0 ≤ t` and `0 < TauCeti.shortestPathCost t r s`, every simple path `k` satisfies
`1 ≤ relativeCost t k`. -/
theorem one_le_relativeCost [Finite V] [∀ u v, Finite (Q u v)]
    {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t) {r s : V}
    (hd : 0 < TauCeti.shortestPathCost t r s) (k : TauCeti.SimplePath Q r s) :
    1 ≤ relativeCost t k := by
  rw [relativeCost_def, one_le_div hd, pathCost_eq]
  exact TauCeti.shortestPathCost_le_walkCost ht (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
    (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow ht e) k.1

/-- Share of travelers using paths with relative cost `R_k > rho` (Appendix B.1, `S(r)`):
`(∑ w, ∑_{k ∈ K_w : R_k > rho} h w k) / ∑ w, q w`. -/
noncomputable def tailShare {ι : Type*} [Finite V] [∀ u v, Finite (Q u v)] [Fintype ι]
    (r s : ι → V) (q : ι → ℝ) (t : TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ) (rho : ℝ) : ℝ := by
  classical
  exact (∑ w, ∑ k ∈ TauCeti.simplePathFinset Q (r w) (s w),
    if rho < relativeCost t k then h w k else 0) / ∑ w, q w

theorem tailShare_def {ι : Type*} [Finite V] [∀ u v, Finite (Q u v)] [Fintype ι]
    (r s : ι → V) (q : ι → ℝ) (t : TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ) (rho : ℝ) :
    tailShare r s q t h rho =
      (by classical
        exact (∑ w, ∑ k ∈ TauCeti.simplePathFinset Q (r w) (s w),
          if rho < relativeCost t k then h w k else 0) / ∑ w, q w) := rfl

/-- Filtered-sum characterization of `tailShare`. -/
theorem tailShare_eq_sum_filter {ι : Type*} [Finite V] [∀ u v, Finite (Q u v)] [Fintype ι]
    (r s : ι → V) (q : ι → ℝ) (t : TauCeti.Assignment Q ℝ)
    (h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ) (rho : ℝ) :
    tailShare r s q t h rho =
      (by classical
        exact (∑ w, ∑ k ∈ (TauCeti.simplePathFinset Q (r w) (s w)).filter
          (fun k ↦ rho < relativeCost t k), h w k) / ∑ w, q w) := by
  classical
  rw [tailShare_def]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.sum_filter]

/-- Under nonnegative demands `0 ≤ q` and nonnegative path flows `0 ≤ h`, `tailShare` is
nonnegative. -/
theorem tailShare_nonneg {ι : Type*} [Finite V] [∀ u v, Finite (Q u v)] [Fintype ι]
    {r s : ι → V} {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w) (t : TauCeti.Assignment Q ℝ)
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ} (hh : ∀ w k, 0 ≤ h w k) (rho : ℝ) :
    0 ≤ tailShare r s q t h rho := by
  classical
  rw [tailShare_def]
  refine div_nonneg (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
    (Finset.sum_nonneg fun w _ ↦ hq w)
  split_ifs
  · exact hh w k
  · exact le_rfl

/-- `tailShare` is antitone in `rho` whenever `0 ≤ q` and `0 ≤ h`. -/
theorem tailShare_antitone {ι : Type*} [Finite V] [∀ u v, Finite (Q u v)] [Fintype ι]
    {r s : ι → V} {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w) (t : TauCeti.Assignment Q ℝ)
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ} (hh : ∀ w k, 0 ≤ h w k) :
    Antitone (tailShare r s q t h) := by
  intro rho₁ rho₂ hrho
  classical
  rw [tailShare_def, tailShare_def]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ ↦ hq w)
  refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd (hrho.trans_lt h2) h1
  · exact hh w k
  · exact le_rfl

/-- Under nonnegative shortest-path costs `0 ≤ t`, if every path with `pathCost t k ≥ τ * d_w`
receives zero flow (in particular for BCM and BCM-LDT flows), then `tailShare ... rho = 0` for
all `rho ≥ τ`. -/
theorem tailShare_eq_zero_of_ge_tau {ι : Type*} [Finite V] [∀ u v, Finite (Q u v)] [Fintype ι]
    {r s : ι → V} (q : ι → ℝ) {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ} {τ rho : ℝ}
    (hrho : τ ≤ rho)
    (hsupp : ∀ w (k : TauCeti.SimplePath Q (r w) (s w)),
      τ * TauCeti.shortestPathCost t (r w) (s w) ≤ pathCost t k → h w k = 0) :
    tailShare r s q t h rho = 0 := by
  classical
  rw [tailShare_def]
  suffices hnum : ∑ w, ∑ k ∈ TauCeti.simplePathFinset Q (r w) (s w),
      (if rho < relativeCost t k then h w k else 0) = 0 by
    rw [hnum, zero_div]
  refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hlt
  · have hd : 0 ≤ TauCeti.shortestPathCost t (r w) (s w) :=
      TauCeti.shortestPathCost_nonneg ht (r w) (s w)
    rcases eq_or_lt_of_le hd with hd0 | hdpos
    · have htau_le : τ * TauCeti.shortestPathCost t (r w) (s w) ≤ pathCost t k := by
        rw [← hd0, mul_zero]; exact pathCost_nonneg ht k
      exact hsupp w k htau_le
    · have hlt' : τ < relativeCost t k := hrho.trans_lt hlt
      have hcost : τ * TauCeti.shortestPathCost t (r w) (s w) < pathCost t k := by
        rw [relativeCost_def, lt_div_iff₀ hdpos] at hlt'
        exact hlt'
      exact hsupp w k hcost.le
  · rfl

/-- When `0 ≤ q`, `0 ≤ h`, and total OD path flow does not exceed demand `q w` for each `w`,
`tailShare ... rho ≤ 1`. -/
theorem tailShare_le_one {ι : Type*} [Finite V] [∀ u v, Finite (Q u v)] [Fintype ι]
    {r s : ι → V} {q : ι → ℝ} (hq : ∀ w, 0 ≤ q w) (t : TauCeti.Assignment Q ℝ)
    {h : ∀ w, TauCeti.SimplePath Q (r w) (s w) → ℝ} (hh : ∀ w k, 0 ≤ h w k)
    (hsum : ∀ w, ∑ k ∈ TauCeti.simplePathFinset Q (r w) (s w), h w k ≤ q w) (rho : ℝ) :
    tailShare r s q t h rho ≤ 1 := by
  classical
  rw [tailShare_def]
  have hqsum : 0 ≤ ∑ w, q w := Finset.sum_nonneg fun w _ ↦ hq w
  rcases eq_or_lt_of_le hqsum with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    refine Finset.sum_le_sum fun w _ ↦ (Finset.sum_le_sum fun k _ ↦ ?_).trans (hsum w)
    split_ifs
    · exact le_rfl
    · exact hh w k

end TailShare

end ExperimentalAndTail

end Papers.arxiv_2610_29151
