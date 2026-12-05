module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu,
"Stabilization index of V-number of powers of edge ideals of graphs",
arXiv:2609.09632 (v1), https://arxiv.org/abs/2609.09632v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_09632.Defs
public import PaperLib.Combinatorics.SimpleGraph.OddGirth

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Gallai–Edmonds Structure, Factor-Critical Parallelizations, and Tutte Obstructions

This module bridges the finite-set Gallai–Edmonds decomposition, factor-critical parallelizations,
and Tutte odd-component obstructions for Hien–Vu (`arXiv:2609.09632`):

1. **Gallai–Edmonds Full Theorem (`thm_GE_structure`) & Factor-Criticality**:
   Defines `gallaiEdmondsC`, characterizes `SimpleGraph.IsFactorCritical` via `IsMatchOn`, proves
   every component `K ∈ H.gallaiEdmondsComps S` is factor-critical, constructs the perfect
   matching on `gallaiEdmondsC H S`, and proves the 4-part Gallai–Edmonds Structure Theorem.
2. **Factor-Critical Parallelizations & `muStar` Realization**:
   Proves that odd cycles are factor-critical, extending a factor-critical parallelization across
   an incident edge preserves factor-criticality, every finite connected non-bipartite graph
   admits a positive factor-critical parallelization realizing `muStarConnected`, and vertices in
   strongly non-bipartite induced subgraphs satisfy `closedNbhd G U = openNbhd G U`.
3. **Tutte Odd-Component Obstruction (`tutte_obstruction_no_matching`)**:
   Upper-bounds `maxMatchedOn` in terms of an odd-component decomposition with barrier `inA` and
   independent exterior `inExt`.

## Source correspondence

- `stablizationVNumber.tex` (Section 3, lines 487–595;
  Theorem `thm_GE`, lines 557–565).
-/

public section

namespace Papers.arxiv_2609_09632

open SimpleGraph

/-! ### 1. Gallai–Edmonds Full Theorem and Factor-Criticality Bridge -/

section GallaiEdmondsBridge

variable {W : Type*}

/-- The Gallai–Edmonds component `C(H, S) = S \ (D(H, S) ∪ A(H, S))` consisting of vertices in `S`
covered by every maximum matching on `S` and having no neighbor in `D(H, S)`. -/
noncomputable def gallaiEdmondsC (H : SimpleGraph W) (S : Finset W) : Finset W := by
  classical exact S \ (H.gallaiEdmondsD S ∪ H.gallaiEdmondsA S)

/-- Definitional unfolding of `gallaiEdmondsC`. -/
lemma gallaiEdmondsC_def [DecidableEq W] (H : SimpleGraph W) (S : Finset W) :
    gallaiEdmondsC H S = S \ (H.gallaiEdmondsD S ∪ H.gallaiEdmondsA S) := by
  classical
  ext v
  simp [gallaiEdmondsC]

/-- Membership characterization for `gallaiEdmondsC`. -/
@[simp]
lemma mem_gallaiEdmondsC {H : SimpleGraph W} {S : Finset W} {v : W} :
    v ∈ gallaiEdmondsC H S ↔
      v ∈ S ∧ v ∉ H.gallaiEdmondsD S ∧ v ∉ H.gallaiEdmondsA S := by
  classical
  simp [gallaiEdmondsC, not_or, and_assoc]

/-- `gallaiEdmondsC H S` is a subset of `S`. -/
lemma gallaiEdmondsC_subset (H : SimpleGraph W) (S : Finset W) : gallaiEdmondsC H S ⊆ S :=
  fun _ hv ↦ (mem_gallaiEdmondsC.mp hv).1

/-- There are no edges in `H` between `D(H, S)` and `C(H, S)`. -/
lemma no_adj_gallaiEdmondsD_gallaiEdmondsC {H : SimpleGraph W} {S : Finset W} {u v : W}
    (hu : u ∈ H.gallaiEdmondsD S) (hv : v ∈ gallaiEdmondsC H S) : ¬ H.Adj u v := by
  obtain ⟨hvS, hvNotD, hvNotA⟩ := mem_gallaiEdmondsC.mp hv
  exact fun hadj ↦ hvNotA (mem_gallaiEdmondsA.mpr ⟨hvS, hvNotD, u, hu, hadj⟩)

/-- Characterization of `SimpleGraph.IsFactorCritical` on a finite vertex type via `IsMatchOn`
leaving any chosen vertex unmatched and matching all remaining `Fintype.card W - 1` vertices. -/
theorem isFactorCritical_iff_forall_exists_isMatchOn [Fintype W] {H : SimpleGraph W} :
    H.IsFactorCritical ↔
      ∀ v : W, ∃ m, H.IsMatchOn Finset.univ m ∧
        matchedOn Finset.univ m = Fintype.card W - 1 ∧ m v = none := by
  classical
  constructor
  · intro hfc v
    obtain ⟨τ, hinv, _, hadj⟩ := hfc.exists_involution_adj v
    let m : W → Option W := fun x ↦ if hx : x = v then none else some (τ ⟨x, hx⟩).1
    refine ⟨m, ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩, ?_, by simp [m]⟩
    · by_cases hx : x = v
      · simp [m, hx] at hxy
      · simp only [m, hx, ↓reduceDIte, Option.some.injEq] at hxy
        subst hxy
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hadj ⟨x, hx⟩⟩
    · by_cases hx : x = v
      · simp [m, hx] at hxy
      · simp only [m, hx, ↓reduceDIte, Option.some.injEq] at hxy
        subst hxy
        have hy : (τ ⟨x, hx⟩).1 ≠ v := (τ ⟨x, hx⟩).2
        simp [m, hy, hinv ⟨x, hx⟩]
    · have hunm : unmatchedOn Finset.univ m = 1 := by
        rw [unmatchedOn_def]
        have hfilt : (Finset.univ.filter fun x ↦ m x = none) = {v} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, m]
          split_ifs with hx
          · simp [hx]
          · simp [hx]
        rw [hfilt, Finset.card_singleton]
      have hsum := matchedOn_add_unmatchedOn Finset.univ m
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
      rw [Finset.card_univ, hunm] at hsum
      omega
  · intro hm v
    obtain ⟨m, hm_match, hm_card, hmv⟩ := hm v
    have hunm : unmatchedOn Finset.univ m = 1 := by
      have hsum := matchedOn_add_unmatchedOn Finset.univ m
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
      rw [Finset.card_univ, hm_card] at hsum
      omega
    have hv_filt : Finset.univ.filter (fun x ↦ m x = none) = {v} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv⟩
      · rw [Finset.card_singleton, ← unmatchedOn_def, hunm]
    have hsome : ∀ x : W, x ≠ v → ∃ y : W, m x = some y := by
      intro x hx
      by_contra hnone
      have hmx : m x = none := Option.not_isSome_iff_eq_none.mp fun hs ↦
        let ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs; hnone ⟨y, hy⟩
      have hmem : x ∈ Finset.univ.filter (fun z ↦ m z = none) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmx⟩
      rw [hv_filt, Finset.mem_singleton] at hmem
      exact hx hmem
    refine ⟨{
      verts := Set.univ
      Adj := fun x y ↦ m x.1 = some y.1
      adj_sub := fun {x y} hxy ↦ (hm_match.1 x.1 y.1 hxy).2.2
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun {x y} hxy ↦ hm_match.2 x.1 y.1 hxy⟩ }, ?_⟩
    rw [Subgraph.isPerfectMatching_iff]
    intro x
    obtain ⟨y, hy⟩ := hsome x.1 x.2
    have hyv : y ≠ v := fun h ↦ by
      have := hm_match.2 x.1 y hy
      rw [h, hmv] at this
      cases this
    exact ⟨⟨y, hyv⟩, hy, fun z hz ↦ by
      have hz' : m x.1 = some z.1 := hz
      exact Subtype.ext (Option.some.inj (hz'.symm.trans hy))⟩

/-- Every nonempty finite factor-critical graph has odd cardinality. -/
theorem IsFactorCritical.odd_card [Fintype W] [Nonempty W] {H : SimpleGraph W}
    (hfc : H.IsFactorCritical) : Odd (Fintype.card W) := by
  obtain ⟨v⟩ := ‹Nonempty W›
  obtain ⟨m, hm, hcard, _⟩ := isFactorCritical_iff_forall_exists_isMatchOn.mp hfc v
  obtain ⟨k, hk⟩ := hcard ▸ even_matchedOn hm
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
  exact ⟨k, by omega⟩

/-- Every finite factor-critical graph has maximum matched vertex count `Fintype.card W - 1`. -/
theorem IsFactorCritical.maxMatchedOn_eq [Fintype W] {H : SimpleGraph W}
    (hfc : H.IsFactorCritical) : H.maxMatchedOn Finset.univ = Fintype.card W - 1 := by
  by_cases hne : Nonempty W
  · obtain ⟨v⟩ := hne
    obtain ⟨m, hm, hcard, _⟩ := isFactorCritical_iff_forall_exists_isMatchOn.mp hfc v
    have hge : Fintype.card W - 1 ≤ H.maxMatchedOn Finset.univ :=
      hcard ▸ matchedOn_le_maxMatchedOn hm
    have hle : H.maxMatchedOn Finset.univ ≤ Fintype.card W := by
      simpa using H.maxMatchedOn_le_card Finset.univ
    have hne_card : H.maxMatchedOn Finset.univ ≠ Fintype.card W := by
      intro heq
      obtain ⟨k, hk⟩ := heq ▸ H.even_maxMatchedOn Finset.univ
      have : Nonempty W := ⟨v⟩
      obtain ⟨r, hr⟩ := IsFactorCritical.odd_card hfc
      omega
    omega
  · have hzero : Fintype.card W = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    have hle := H.maxMatchedOn_le_card Finset.univ
    rw [Finset.card_univ, hzero] at hle
    rw [hzero]
    omega

/-- Every component `K ∈ H.gallaiEdmondsComps S` induces a factor-critical subgraph `H[K]`. -/
theorem isFactorCritical_of_mem_gallaiEdmondsComps {H : SimpleGraph W} {S K : Finset W}
    (hK : K ∈ H.gallaiEdmondsComps S) :
    (H.induce (K : Set W)).IsFactorCritical := by
  classical
  have hKD : K ⊆ H.gallaiEdmondsD S := (H.gallaiEdmondsComps_props S).1 K hK |>.2.1
  intro v
  obtain ⟨_, m, hm, hmax, hmv⟩ := mem_gallaiEdmondsD.mp (hKD v.2)
  have huniq := (gallai_edmonds_tightness hm hmax).2 K hK
  have hstay : ∀ x ∈ K, x ≠ v.1 → ∃ y ∈ K, y ≠ v.1 ∧ m x = some y := by
    intro x hxK hxv
    have hx_not : ¬ (m x = none ∨ ∃ y, m x = some y ∧ y ∉ K) := fun hbad ↦
      hxv (huniq.unique ⟨hxK, hbad⟩ ⟨v.2, Or.inl hmv⟩)
    push Not at hx_not
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hx_not.1)
    have hyK : y ∈ K := hx_not.2 y hy
    have hyv : y ≠ v.1 := fun h ↦ by
      have := hm.2 x y hy
      rw [h, hmv] at this
      cases this
    exact ⟨y, hyK, hyv, hy⟩
  refine ⟨{
    verts := Set.univ
    Adj := fun x y ↦ m x.1.1 = some y.1.1
    adj_sub := fun {x y} hxy ↦ (hm.1 x.1.1 y.1.1 hxy).2.2
    edge_vert := fun _ ↦ Set.mem_univ _
    symm := ⟨fun {x y} hxy ↦ hm.2 x.1.1 y.1.1 hxy⟩ }, ?_⟩
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  have hxv : x.1.1 ≠ v.1 := fun h ↦ x.2 (Subtype.ext h)
  obtain ⟨y, hyK, hyv, hy⟩ := hstay x.1.1 x.1.2 hxv
  refine ⟨⟨⟨y, hyK⟩, fun h ↦ hyv (congrArg Subtype.val h)⟩, hy, ?_⟩
  intro z hz
  have hz' : m x.1.1 = some z.1.1 := hz
  exact Subtype.ext (Subtype.ext (Option.some.inj (hz'.symm.trans hy)))

/-- Every maximum matching on `S` matches every vertex of `C(H, S)` to a vertex of `C(H, S)`. -/
theorem isMatchOn_max_mem_gallaiEdmondsC {H : SimpleGraph W} {S : Finset W} {m : W → Option W}
    (hm : H.IsMatchOn S m) (hmax : matchedOn S m = H.maxMatchedOn S)
    {x : W} (hx : x ∈ gallaiEdmondsC H S) :
    ∃ y ∈ gallaiEdmondsC H S, m x = some y := by
  obtain ⟨hxS, hxNotD, hxNotA⟩ := mem_gallaiEdmondsC.mp hx
  have hne : m x ≠ none := fun hnone ↦ hxNotD (mem_gallaiEdmondsD.mpr ⟨hxS, m, hm, hmax, hnone⟩)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne)
  have hyS := (hm.1 x y hy).2.1
  have hadj := (hm.1 x y hy).2.2
  have hyNotD : y ∉ H.gallaiEdmondsD S := fun hyD ↦
    hxNotA (mem_gallaiEdmondsA.mpr ⟨hxS, hxNotD, y, hyD, hadj.symm⟩)
  have hyNotA : y ∉ H.gallaiEdmondsA S := fun hyA ↦ by
    obtain ⟨z, hzD, hyz⟩ := (gallai_edmonds_tightness hm hmax).1 y hyA
    have hzx : x = z := Option.some.inj ((hm.2 x y hy).symm.trans hyz)
    exact hxNotD (hzx ▸ hzD)
  exact ⟨y, mem_gallaiEdmondsC.mpr ⟨hyS, hyNotD, hyNotA⟩, hy⟩

/-- Every maximum matching `m` on `S` restricts to a perfect matching on `H[C(H, S)]`. -/
theorem perfectMatching_gallaiEdmondsC_of_isMatchOn {H : SimpleGraph W} {S : Finset W}
    {m : W → Option W} (hm : H.IsMatchOn S m) (hmax : matchedOn S m = H.maxMatchedOn S) :
    ∃ M : (H.induce (gallaiEdmondsC H S : Set W)).Subgraph,
      M.IsPerfectMatching ∧ ∀ x y, M.Adj x y ↔ m x.1 = some y.1 := by
  refine ⟨{
    verts := Set.univ
    Adj := fun x y ↦ m x.1 = some y.1
    adj_sub := fun {x y} hxy ↦ (hm.1 x.1 y.1 hxy).2.2
    edge_vert := fun _ ↦ Set.mem_univ _
    symm := ⟨fun {x y} hxy ↦ hm.2 x.1 y.1 hxy⟩ }, ?_, fun _ _ ↦ Iff.rfl⟩
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  obtain ⟨y, hyC, hy⟩ := isMatchOn_max_mem_gallaiEdmondsC hm hmax x.2
  exact ⟨⟨y, hyC⟩, hy, fun z hz ↦ by
    have hz' : m x.1 = some z.1 := hz
    exact Subtype.ext (Option.some.inj (hz'.symm.trans hy))⟩

/-- The induced subgraph `H[C(H, S)]` admits a perfect matching. -/
theorem perfectMatching_gallaiEdmondsC (H : SimpleGraph W) (S : Finset W) :
    ∃ M : (H.induce (gallaiEdmondsC H S : Set W)).Subgraph, M.IsPerfectMatching := by
  obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn S
  obtain ⟨M, hM, _⟩ := perfectMatching_gallaiEdmondsC_of_isMatchOn hm hmax
  exact ⟨M, hM⟩

/-- Every maximum matching on `S` matches distinct vertices of `A(H, S)` into distinct components
of `D(H, S)`. -/
theorem maxMatch_gallaiEdmondsA_inj_comps {H : SimpleGraph W} {S : Finset W}
    {m : W → Option W} (hm : H.IsMatchOn S m) (hmax : matchedOn S m = H.maxMatchedOn S)
    {a₁ a₂ : W} (ha₁ : a₁ ∈ H.gallaiEdmondsA S) (ha₂ : a₂ ∈ H.gallaiEdmondsA S)
    {v₁ v₂ : W} (hv₁ : m a₁ = some v₁) (hv₂ : m a₂ = some v₂)
    {K : Finset W} (hK : K ∈ H.gallaiEdmondsComps S) (hv₁K : v₁ ∈ K) (hv₂K : v₂ ∈ K) :
    a₁ = a₂ := by
  have huniq := (gallai_edmonds_tightness hm hmax).2 K hK
  have ha₁notK : a₁ ∉ K := fun h ↦ by
    classical
    exact Finset.disjoint_left.mp (H.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
      ((H.gallaiEdmondsComps_props S).1 K hK |>.2.1 h) ha₁
  have ha₂notK : a₂ ∉ K := fun h ↦ by
    classical
    exact Finset.disjoint_left.mp (H.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
      ((H.gallaiEdmondsComps_props S).1 K hK |>.2.1 h) ha₂
  have hv_eq : v₁ = v₂ := huniq.unique
    ⟨hv₁K, Or.inr ⟨a₁, hm.2 a₁ v₁ hv₁, ha₁notK⟩⟩
    ⟨hv₂K, Or.inr ⟨a₂, hm.2 a₂ v₂ hv₂, ha₂notK⟩⟩
  exact Option.some.inj ((hm.2 a₁ v₁ hv₁).symm.trans (hv_eq ▸ hm.2 a₂ v₂ hv₂))

/-- **Gallai–Edmonds Structure Theorem** (`thm_GE`, bundling all four parts on `Finset.univ`):
1. Every component `K ∈ H.gallaiEdmondsComps Finset.univ` induces a factor-critical subgraph;
2. `H[C(H)]` admits a perfect matching;
3. Every maximum matching `m` matches `A(H)` into `D(H)`, leaves a unique vertex in each
   component `K` of `D(H)` unmatched or matched outside `K`, and matches `C(H)` onto `C(H)`;
4. `H.maxMatchedOn Finset.univ + (H.gallaiEdmondsComps Finset.univ).card =
   Fintype.card W + (H.gallaiEdmondsA Finset.univ).card`. -/
theorem thm_GE_structure [Fintype W] (H : SimpleGraph W) :
    (∀ K ∈ H.gallaiEdmondsComps Finset.univ,
      (H.induce (K : Set W)).IsFactorCritical) ∧
    (∃ M : (H.induce (gallaiEdmondsC H Finset.univ : Set W)).Subgraph, M.IsPerfectMatching) ∧
    (∀ m, H.IsMatchOn Finset.univ m → matchedOn Finset.univ m = H.maxMatchedOn Finset.univ →
      (∀ a ∈ H.gallaiEdmondsA Finset.univ,
        ∃ v ∈ H.gallaiEdmondsD Finset.univ, m a = some v) ∧
      (∀ K ∈ H.gallaiEdmondsComps Finset.univ,
        ∃! x, x ∈ K ∧ (m x = none ∨ ∃ y, m x = some y ∧ y ∉ K)) ∧
      (∀ x ∈ gallaiEdmondsC H Finset.univ,
        ∃ y ∈ gallaiEdmondsC H Finset.univ, m x = some y)) ∧
    (H.maxMatchedOn Finset.univ + (H.gallaiEdmondsComps Finset.univ).card =
      Fintype.card W + (H.gallaiEdmondsA Finset.univ).card) := by
  refine ⟨fun K hK ↦ isFactorCritical_of_mem_gallaiEdmondsComps hK,
    perfectMatching_gallaiEdmondsC H Finset.univ, ?_, ?_⟩
  · intro m hm hmax
    obtain ⟨hA, hK⟩ := gallai_edmonds_tightness hm hmax
    exact ⟨hA, hK, fun x hx ↦ isMatchOn_max_mem_gallaiEdmondsC hm hmax hx⟩
  · have hstruct := (H.gallai_edmonds_structure Finset.univ).2
    rw [Finset.card_univ] at hstruct
    exact hstruct.symm

end GallaiEdmondsBridge

/-! ### 2. Factor-Critical Parallelization Existence and `muStar` Realization -/

section FactorCriticalParallelization

variable {V : Type*}

private lemma exists_isMatching_of_isPath_odd {α : Type*} {H : SimpleGraph α} :
    ∀ {a b : α} (q : H.Walk a b), q.IsPath → Odd q.length →
      ∃ M : H.Subgraph, M.IsMatching ∧ M.verts = {x | x ∈ q.support}
  | _, _, .nil, _, hodd => by simp at hodd
  | _, _, .cons hadj .nil, _, _ => by
    refine ⟨H.subgraphOfAdj hadj, Subgraph.IsMatching.subgraphOfAdj hadj, ?_⟩
    ext x
    simp [SimpleGraph.subgraphOfAdj_verts]
  | a, _, .cons h₁ (.cons h₂ q'), hpath, hodd => by
    have hpath1 : (Walk.cons h₂ q').IsPath := hpath.of_cons
    have hpath' : q'.IsPath := hpath1.of_cons
    have hodd' : Odd q'.length := by
      simp only [Walk.length_cons] at hodd
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k - 1, by omega⟩
    obtain ⟨M', hM', hverts'⟩ := exists_isMatching_of_isPath_odd q' hpath' hodd'
    have hdisj : Disjoint (H.subgraphOfAdj h₁).support M'.support := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hx1' := (H.subgraphOfAdj h₁).support_subset_verts hx1
      have hx2' := M'.support_subset_verts hx2
      rw [SimpleGraph.subgraphOfAdj_verts] at hx1'
      rw [hverts'] at hx2'
      have hnodup := hpath.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnodup
      rcases hx1' with rfl | rfl
      · exact hnodup.1 (List.mem_cons_of_mem _ hx2')
      · exact hnodup.2.1 hx2'
    refine ⟨H.subgraphOfAdj h₁ ⊔ M', (Subgraph.IsMatching.subgraphOfAdj h₁).sup hM' hdisj, ?_⟩
    ext x
    simp only [Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts, hverts',
      Walk.support_cons, List.mem_cons, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    tauto

private def liftWalkInduceCompl {G : SimpleGraph V} {S : Set V} {v : S} :
    ∀ {a b : V} (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ S ∧ z ≠ v.1),
      ((G.induce S).induce ({v}ᶜ : Set S)).Walk
        ⟨⟨a, (hq a q.start_mem_support).1⟩,
          fun h ↦ (hq a q.start_mem_support).2 (congrArg Subtype.val h)⟩
        ⟨⟨b, (hq b q.end_mem_support).1⟩,
          fun h ↦ (hq b q.end_mem_support).2 (congrArg Subtype.val h)⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons (v := c) hadj q', hq =>
    let hqc : ∀ z ∈ q'.support, z ∈ S ∧ z ≠ v.1 :=
      fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)
    let mid : ({v}ᶜ : Set S) :=
      ⟨⟨c, (hqc c q'.start_mem_support).1⟩,
        fun h ↦ (hqc c q'.start_mem_support).2 (congrArg Subtype.val h)⟩
    .cons (v := mid) hadj (liftWalkInduceCompl q' hqc)

private lemma length_liftWalkInduceCompl {G : SimpleGraph V} {S : Set V} {v : S}
    {a b : V} (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ S ∧ z ≠ v.1) :
    (liftWalkInduceCompl q hq).length = q.length := by
  induction q with
  | nil => rfl
  | cons hadj q' ih => exact congrArg (· + 1) (ih _)

private lemma support_map_liftWalkInduceCompl {G : SimpleGraph V} {S : Set V} {v : S}
    {a b : V} (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ S ∧ z ≠ v.1) :
    (liftWalkInduceCompl q hq).support.map (fun x ↦ x.1.1) = q.support := by
  induction q with
  | nil => rfl
  | cons hadj q' ih => exact congrArg (_ :: ·) (ih _)

/-- Every odd simple cycle induces a factor-critical subgraph of odd size `≥ 3` with no isolated
vertices. -/
theorem isFactorCritical_odd_cycle [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {w : G.Walk v₀ v₀} (hw : w.IsCycle) (hodd : Odd w.length) :
    let S : Finset V := w.support.toFinset
    (G.induce (S : Set V)).IsFactorCritical ∧
      Odd S.card ∧
      3 ≤ S.card ∧
      ∀ x : S, ∃ z : S, (G.induce (S : Set V)).Adj x z := by
  intro S
  have hS_card : S.card = w.length := by
    have hv₀_tail : v₀ ∈ w.support.tail := w.end_mem_tail_support hw.not_nil
    have hcons : w.support = v₀ :: w.support.tail :=
      (w.cons_support_tail hw.not_nil).symm.trans
        (congrArg (v₀ :: ·) (w.support_tail_of_not_nil hw.not_nil))
    have htoFinset : S = w.support.tail.toFinset := by
      dsimp only [S]
      conv_lhs => rw [hcons]
      rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hv₀_tail)]
    rw [htoFinset, List.toFinset_card_of_nodup hw.support_nodup, List.length_tail,
      Walk.length_support, Nat.add_sub_cancel]
  have hfc : (G.induce (S : Set V)).IsFactorCritical := by
    intro v
    have hv_supp : v.1 ∈ w.support := List.mem_toFinset.mp v.2
    let c := w.rotate v.1 hv_supp
    have hc : c.IsCycle := hw.rotate hv_supp
    have hclen : c.length = w.length := Walk.length_rotate w v.1 hv_supp
    have hc3 : 3 ≤ c.length := hc.three_le_length
    have hctail_not_nil : ¬ c.tail.Nil := by
      rw [Walk.not_nil_iff_lt_length, Walk.length_tail]
      omega
    let p := c.tail.dropLast
    have hp_path : p.IsPath := hc.isPath_tail.dropLast
    have hp_odd : Odd p.length := by
      have hplen : p.length = c.length - 2 := by
        simp only [p, Walk.length_dropLast, Walk.length_tail]
        omega
      rw [hplen, hclen]
      obtain ⟨k, hk⟩ := hodd
      have h3w : 3 ≤ w.length := hclen ▸ hc3
      exact ⟨k - 1, by omega⟩
    have hsupp_eq : ∀ z, z ∈ p.support ↔ z ∈ (S : Set V) ∧ z ≠ v.1 := by
      have hconcat := Walk.support_dropLast_concat hctail_not_nil
      have hctail_supp : c.tail.support = c.support.tail :=
        Walk.support_tail_of_not_nil c hc.not_nil
      have hnodup_tail : c.support.tail.Nodup := hc.support_nodup
      rw [← hctail_supp, ← hconcat] at hnodup_tail
      have hnot_v : v.1 ∉ p.support := by
        intro hv_in
        rw [List.nodup_append] at hnodup_tail
        exact hnodup_tail.2.2 v.1 hv_in v.1 (List.mem_singleton_self _) rfl
      have hcsupp : c.support = v.1 :: (p.support ++ [v.1]) := by
        rw [← Walk.cons_support_tail hc.not_nil, hconcat]
      intro z
      rw [Finset.mem_coe, show z ∈ S ↔ z ∈ w.support from List.mem_toFinset,
        ← Walk.mem_support_rotate_iff w v.1 hv_supp, hcsupp]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      constructor
      · intro hz
        exact ⟨Or.inr (Or.inl hz), fun h ↦ hnot_v (h ▸ hz)⟩
      · rintro ⟨rfl | hz | rfl, hne⟩
        · exact (hne rfl).elim
        · exact hz
        · exact (hne rfl).elim
    have hq_sub : ∀ z ∈ p.support, z ∈ (S : Set V) ∧ z ≠ v.1 := fun z hz ↦ (hsupp_eq z).mp hz
    let q := liftWalkInduceCompl (v := v) p hq_sub
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def]
      have hmap := support_map_liftWalkInduceCompl (v := v) p hq_sub
      exact (hmap ▸ hp_path.support_nodup).of_map _
    have hq_odd : Odd q.length := by
      rwa [length_liftWalkInduceCompl]
    obtain ⟨M, hM, hverts⟩ := exists_isMatching_of_isPath_odd q hq_path hq_odd
    refine ⟨M, hM, fun x ↦ ?_⟩
    rw [hverts]
    have hx_in : x.1.1 ∈ p.support :=
      (hsupp_eq x.1.1).mpr ⟨x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩
    have hmap := support_map_liftWalkInduceCompl (v := v) p hq_sub
    rw [← hmap, List.mem_map] at hx_in
    obtain ⟨y, hy, hyx⟩ := hx_in
    have hy_eq : y = x := Subtype.ext (Subtype.ext hyx)
    exact hy_eq ▸ hy
  refine ⟨hfc, hS_card ▸ hodd, hS_card ▸ hw.three_le_length, fun x ↦ ?_⟩
  have hx_supp : x.1 ∈ w.support := List.mem_toFinset.mp x.2
  let c := w.rotate x.1 hx_supp
  have hc : c.IsCycle := hw.rotate hx_supp
  have hadj : G.Adj x.1 c.snd := c.adj_snd hc.not_nil
  have hsnd_edge : s(x.1, c.snd) ∈ c.edges := Walk.mk_start_snd_mem_edges hc.not_nil
  have hsnd : c.snd ∈ S := List.mem_toFinset.mpr
    ((Walk.mem_support_rotate_iff w x.1 hx_supp).mp (c.snd_mem_support_of_mem_edges hsnd_edge))
  exact ⟨⟨c.snd, hsnd⟩, hadj⟩

private lemma exists_isPerfectMatching_of_involution_adj {α : Type*} {H : SimpleGraph α}
    (τ : α → α) (hinv : ∀ x, τ (τ x) = x) (hadj : ∀ x, H.Adj x (τ x)) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  refine ⟨{
    verts := Set.univ
    Adj := fun x y ↦ τ x = y
    adj_sub := fun {x y} h ↦ h ▸ hadj x
    edge_vert := fun _ ↦ Set.mem_univ _
    symm := ⟨fun {x y} h ↦ h ▸ hinv x⟩ }, ?_⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x ↦ ⟨τ x, rfl, fun z hz ↦ by have hz' : τ x = z := hz; exact hz'.symm⟩

private lemma isFactorCritical_mono {α : Type*} {G₁ G₂ : SimpleGraph α}
    (hle : G₁ ≤ G₂) (hfc : G₁.IsFactorCritical) : G₂.IsFactorCritical := by
  intro v
  obtain ⟨M, hM⟩ := hfc v
  rw [Subgraph.isPerfectMatching_iff] at hM
  refine ⟨{
    verts := Set.univ
    Adj := M.Adj
    adj_sub := fun {x y} hxy ↦ hle (M.adj_sub hxy)
    edge_vert := fun _ ↦ Set.mem_univ _
    symm := ⟨fun {x y} hxy ↦ M.adj_symm hxy⟩ }, ?_⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact hM

private lemma isFactorCritical_of_le_comap {α β : Type*} {H₁ : SimpleGraph α}
    {H₂ : SimpleGraph β} (e : β ≃ α) (hle : H₁.comap e ≤ H₂) (hfc : H₁.IsFactorCritical) :
    H₂.IsFactorCritical := by
  apply isFactorCritical_mono hle
  have hiso : H₁ ≃g H₁.comap e :=
    { toEquiv := e.symm
      map_rel_iff' := by simp }
  exact (Iso.isFactorCritical_iff hiso).mp hfc

private def addTwoAttachGraph {α : Type*} (P : SimpleGraph α) (u₀ w₀ : α) :
    SimpleGraph (α ⊕ Fin 2) where
  Adj x y := match x, y with
    | .inl a, .inl b => P.Adj a b
    | .inl a, .inr j => if j = 0 then a = u₀ else a = w₀
    | .inr i, .inl b => if i = 0 then b = u₀ else b = w₀
    | .inr i, .inr j => i ≠ j
  symm := ⟨fun {x y} h ↦ by
    rcases x with a | i <;> rcases y with b | j
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with a | i
    · exact P.loopless.irrefl a h
    · exact h rfl⟩

private lemma isFactorCritical_addTwoAttachGraph {α : Type*}
    {P : SimpleGraph α} (hfc : P.IsFactorCritical) (u₀ w₀ : α) :
    (addTwoAttachGraph P u₀ w₀).IsFactorCritical := by
  classical
  intro v₀
  rcases v₀ with p₀ | i
  · obtain ⟨τ, hinv, _, hadj⟩ := hfc.exists_involution_adj p₀
    let τ' : ({Sum.inl p₀}ᶜ : Set (α ⊕ Fin 2)) → ({Sum.inl p₀}ᶜ : Set (α ⊕ Fin 2)) :=
      fun ⟨x, hx⟩ ↦ match x, hx with
        | .inl a, hx =>
          have hap : a ≠ p₀ := fun h ↦ hx (h ▸ rfl)
          ⟨.inl (τ ⟨a, hap⟩).1, fun h ↦ (τ ⟨a, hap⟩).2 (Sum.inl.inj h)⟩
        | .inr j, _ => ⟨.inr (1 - j), by simp⟩
    refine exists_isPerfectMatching_of_involution_adj τ' ?_ ?_
    · rintro ⟨a | j, hx⟩
      · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (hinv _)))
      · fin_cases j <;> rfl
    · rintro ⟨a | j, hx⟩
      · exact hadj ⟨a, fun h ↦ hx (h ▸ rfl)⟩
      · fin_cases j <;> simp [τ', addTwoAttachGraph]
  · let t : α := if i = 0 then w₀ else u₀
    let k : Fin 2 := 1 - i
    obtain ⟨τ, hinv, _, hadj⟩ := hfc.exists_involution_adj t
    let g : α ⊕ Fin 2 → α ⊕ Fin 2
      | .inl a => if hat : a = t then .inr k else .inl (τ ⟨a, hat⟩).1
      | .inr _ => .inl t
    have hg_ne : ∀ x : α ⊕ Fin 2, x ≠ .inr i → g x ≠ .inr i := by
      rintro (a | j) hx
      · dsimp only [g]
        split_ifs with hat
        · fin_cases i <;> simp [k]
        · simp
      · simp [g]
    have hg_inv : ∀ x : α ⊕ Fin 2, x ≠ .inr i → g (g x) = x := by
      rintro (a | j) hx
      · dsimp only [g]
        by_cases hat : a = t
        · simp [hat]
        · have hne : (τ ⟨a, hat⟩).1 ≠ t := (τ ⟨a, hat⟩).2
          simp only [hat, ↓reduceDIte, hne]
          exact congrArg (Sum.inl ∘ Subtype.val) (hinv ⟨a, hat⟩)
      · have hj : j = k := by fin_cases i <;> fin_cases j <;> simp_all [k]
        simp [g, hj]
    have hg_adj : ∀ x : α ⊕ Fin 2, x ≠ .inr i → (addTwoAttachGraph P u₀ w₀).Adj x (g x) := by
      rintro (a | j) hx
      · dsimp only [g]
        by_cases hat : a = t
        · fin_cases i <;> simp [hat, t, k, addTwoAttachGraph]
        · simp [hat, addTwoAttachGraph, hadj ⟨a, hat⟩]
      · fin_cases i <;> fin_cases j <;> simp_all [g, t, addTwoAttachGraph]
    exact exists_isPerfectMatching_of_involution_adj
      (fun x : ({Sum.inr i}ᶜ : Set (α ⊕ Fin 2)) ↦ ⟨g x.1, hg_ne x.1 x.2⟩)
      (fun x ↦ Subtype.ext (hg_inv x.1 x.2))
      (fun x ↦ hg_adj x.1 x.2)

/-- Extending a factor-critical parallelization on `S` across an edge `(u, y)` with `u ∈ S`,
`y ∉ S`, incrementing `a(u)` by `1` and setting `a'(y) = 1`, yields a positive factor-critical
parallelization on `insert y S` with no isolated vertices. -/
theorem isFactorCritical_parallelization_add_edge [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {a : {x // x ∈ S} → ℕ} (ha : ∀ x, 0 < a x)
    (hfc : (parallelization (G.induce (S : Set V)) a).IsFactorCritical)
    (hnb : ∀ x : S, ∃ z : S, (G.induce (S : Set V)).Adj x z)
    {u y : V} (hu : u ∈ S) (hy : y ∉ S) (huy : G.Adj u y) :
    let S' : Finset V := insert y S
    let a' : {z // z ∈ S'} → ℕ := fun z ↦
      if hzy : z.1 = y then 1
      else if z.1 = u then a ⟨u, hu⟩ + 1
      else a ⟨z.1, Finset.mem_of_mem_insert_of_ne z.2 hzy⟩
    (∀ z, 0 < a' z) ∧
      (parallelization (G.induce (S' : Set V)) a').IsFactorCritical ∧
      ∀ z : S', ∃ w : S', (G.induce (S' : Set V)).Adj z w := by
  intro S' a'
  have ha' : ∀ z, 0 < a' z := fun z ↦ by
    dsimp only [a']
    split_ifs <;> simp [ha]
  have hnb' : ∀ z : S', ∃ w : S', (G.induce (S' : Set V)).Adj z w := by
    intro z
    by_cases hzy : z.1 = y
    · refine ⟨⟨u, Finset.mem_insert_of_mem hu⟩, ?_⟩
      change G.Adj z.1 u
      rw [hzy]
      exact huy.symm
    · obtain ⟨w, hw⟩ := hnb ⟨z.1, Finset.mem_of_mem_insert_of_ne z.2 hzy⟩
      exact ⟨⟨w.1, Finset.mem_insert_of_mem w.2⟩, hw⟩
  refine ⟨ha', ?_, hnb'⟩
  obtain ⟨w, huw⟩ := hnb ⟨u, hu⟩
  let P := parallelization (G.induce (S : Set V)) a
  let P' := parallelization (G.induce (S' : Set V)) a'
  let VP := Σ x : S, Fin (a x)
  let VP' := Σ z : S', Fin (a' z)
  let u₀ : VP := ⟨⟨u, hu⟩, ⟨0, ha ⟨u, hu⟩⟩⟩
  let w₀ : VP := ⟨w, ⟨0, ha w⟩⟩
  have huy_ne : u ≠ y := fun h ↦ hy (h ▸ hu)
  have ha'y : a' ⟨y, Finset.mem_insert_self y S⟩ = 1 := by simp [a']
  have ha'u : a' ⟨u, Finset.mem_insert_of_mem hu⟩ = a ⟨u, hu⟩ + 1 := by
    simp [a', huy_ne]
  have hvp_eq : ∀ {z₁ z₂ : S'} {i₁ : Fin (a' z₁)} {i₂ : Fin (a' z₂)},
      z₁.1 = z₂.1 → i₁.1 = i₂.1 → (⟨z₁, i₁⟩ : VP') = ⟨z₂, i₂⟩ := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ rfl rfl
    rfl
  let e : VP' ≃ VP ⊕ Fin 2 :=
    { toFun := fun ⟨z, ⟨i, hi⟩⟩ ↦
        if hzy : z.1 = y then Sum.inr 0
        else if hzu : z.1 = u then
          if hiu : i < a ⟨u, hu⟩ then Sum.inl ⟨⟨u, hu⟩, ⟨i, hiu⟩⟩
          else Sum.inr 1
        else
          have hzS : z.1 ∈ S := Finset.mem_of_mem_insert_of_ne z.2 hzy
          have hlt : i < a ⟨z.1, hzS⟩ := by simpa [a', hzy, hzu] using hi
          Sum.inl ⟨⟨z.1, hzS⟩, ⟨i, hlt⟩⟩
      invFun := fun
        | .inr 0 => ⟨⟨y, Finset.mem_insert_self y S⟩, ⟨0, ha'y ▸ Nat.zero_lt_one⟩⟩
        | .inr 1 => ⟨⟨u, Finset.mem_insert_of_mem hu⟩, ⟨a ⟨u, hu⟩, ha'u ▸ Nat.lt_succ_self _⟩⟩
        | .inl ⟨⟨x, hxS⟩, ⟨i, hi⟩⟩ =>
          have hxy : x ≠ y := fun h ↦ hy (h ▸ hxS)
          have hlt : i < a' ⟨x, Finset.mem_insert_of_mem hxS⟩ := by
            simp only [a', hxy, ↓reduceDIte]
            split_ifs with hxu
            · subst hxu; omega
            · exact hi
          ⟨⟨x, Finset.mem_insert_of_mem hxS⟩, ⟨i, hlt⟩⟩
      left_inv := fun ⟨z, ⟨i, hi⟩⟩ ↦ by
        dsimp only
        by_cases hzy : z.1 = y
        · simp only [hzy, ↓reduceDIte]
          have hi0 : i = 0 := by
            have : a' z = 1 := by simp [a', hzy]
            omega
          exact hvp_eq hzy.symm hi0.symm
        · simp only [hzy, ↓reduceDIte]
          by_cases hzu : z.1 = u
          · simp only [hzu, ↓reduceDIte]
            by_cases hiu : i < a ⟨u, hu⟩
            · simp only [hiu, ↓reduceDIte]
              exact hvp_eq hzu.symm rfl
            · have hiu_eq : i = a ⟨u, hu⟩ := by
                have : a' z = a ⟨u, hu⟩ + 1 := by simp [a', hzu, huy_ne]
                omega
              simp only [hiu, ↓reduceDIte]
              exact hvp_eq hzu.symm hiu_eq.symm
          · simp only [hzu, ↓reduceDIte]
      right_inv := fun x ↦ by
        rcases x with ⟨⟨x, hxS⟩, ⟨i, hi⟩⟩ | j
        · have hxy : x ≠ y := fun h ↦ hy (h ▸ hxS)
          dsimp only
          simp only [hxy, ↓reduceDIte]
          by_cases hxu : x = u
          · have hiu : i < a ⟨u, hu⟩ := hxu ▸ hi
            simp only [hxu, ↓reduceDIte, hiu]
            subst hxu; rfl
          · simp only [hxu, ↓reduceDIte]
        · fin_cases j
          · simp
          · simp [huy_ne] }
  have hle : (addTwoAttachGraph P u₀ w₀).comap e ≤ P' := by
    intro x₁ x₂ h
    suffices ∀ a₁ a₂ : VP ⊕ Fin 2,
        (addTwoAttachGraph P u₀ w₀).Adj a₁ a₂ → P'.Adj (e.symm a₁) (e.symm a₂) by
      simpa using this (e x₁) (e x₂) h
    intro a₁ a₂ ha₁₂
    rcases a₁ with ⟨⟨x₁, hx₁⟩, i₁⟩ | i <;> rcases a₂ with ⟨⟨x₂, hx₂⟩, i₂⟩ | j
    · rw [parallelization_adj]
      have hP : P.Adj ⟨⟨x₁, hx₁⟩, i₁⟩ ⟨⟨x₂, hx₂⟩, i₂⟩ := ha₁₂
      have hadj : G.Adj x₁ x₂ := parallelization_adj.mp hP
      simpa [e] using hadj
    · fin_cases j
      · change (⟨⟨x₁, hx₁⟩, i₁⟩ : VP) = u₀ at ha₁₂
        have hx : x₁ = u := congrArg (fun p ↦ p.1.1) ha₁₂
        subst hx
        exact parallelization_adj.mpr huy
      · change (⟨⟨x₁, hx₁⟩, i₁⟩ : VP) = w₀ at ha₁₂
        have hx : x₁ = w.1 := congrArg (fun p ↦ p.1.1) ha₁₂
        subst hx
        exact parallelization_adj.mpr huw.symm
    · fin_cases i
      · change (⟨⟨x₂, hx₂⟩, i₂⟩ : VP) = u₀ at ha₁₂
        have hx : x₂ = u := congrArg (fun p ↦ p.1.1) ha₁₂
        subst hx
        exact parallelization_adj.mpr huy.symm
      · change (⟨⟨x₂, hx₂⟩, i₂⟩ : VP) = w₀ at ha₁₂
        have hx : x₂ = w.1 := congrArg (fun p ↦ p.1.1) ha₁₂
        subst hx
        exact parallelization_adj.mpr huw
    · fin_cases i <;> fin_cases j
      · exact absurd rfl ha₁₂
      · exact parallelization_adj.mpr huy.symm
      · exact parallelization_adj.mpr huy
      · exact absurd rfl ha₁₂
  exact isFactorCritical_of_le_comap e hle (isFactorCritical_addTwoAttachGraph hfc u₀ w₀)

private def parallelization_one_iso {α : Type*} (H : SimpleGraph α) :
    parallelization H (fun _ ↦ 1) ≃g H where
  toEquiv :=
    { toFun := fun x ↦ x.1
      invFun := fun v ↦ ⟨v, 0⟩
      left_inv := fun ⟨_, i⟩ ↦ by rw [Fin.fin_one_eq_zero i]
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := parallelization_adj.symm

private lemma exists_adj_mem_notMem_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} {x₀ y₀ : V} (hx₀ : x₀ ∈ S) (hy₀ : y₀ ∉ S) :
    ∃ u ∈ S, ∃ y ∉ S, G.Adj u y := by
  obtain ⟨p⟩ := hconn x₀ y₀
  induction p with
  | nil => exact (hy₀ hx₀).elim
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ S
    · exact ih hb hy₀
    · exact ⟨a, hx₀, b, hb, hab⟩

/-- Every finite connected non-bipartite simple graph admits a positive weight vector `a : V → ℕ`
whose parallelization `parallelization G a` is factor-critical. -/
theorem exists_parallelization_isFactorCritical [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ∃ a : V → ℕ, (∀ v, 0 < a v) ∧ (parallelization G a).IsFactorCritical := by
  classical
  have := Fintype.ofFinite V
  have hcyc := isBipartite_iff_not_exists_odd_isCycle.not.mp hnb
  push Not at hcyc
  obtain ⟨v₀, w, hw, hodd⟩ := hcyc
  let S₀ : Finset V := w.support.toFinset
  obtain ⟨hfc₀, _, h3₀, hnb₀⟩ := isFactorCritical_odd_cycle hw hodd
  have hS₀_ne : S₀.Nonempty := ⟨v₀, List.mem_toFinset.mpr w.start_mem_support⟩
  have hP₀ : (parallelization (G.induce (S₀ : Set V)) (fun _ ↦ 1)).IsFactorCritical :=
    (Iso.isFactorCritical_iff (parallelization_one_iso (G.induce (S₀ : Set V)))).mpr hfc₀
  suffices hstep : ∀ k (S : Finset V), (Finset.univ \ S).card = k → S.Nonempty →
      (∃ a : {x // x ∈ S} → ℕ, (∀ x, 0 < a x) ∧
        (parallelization (G.induce (S : Set V)) a).IsFactorCritical) →
      (∀ x : S, ∃ z : S, (G.induce (S : Set V)).Adj x z) →
      ∃ a : V → ℕ, (∀ v, 0 < a v) ∧ (parallelization G a).IsFactorCritical by
    exact hstep (Finset.univ \ S₀).card S₀ rfl hS₀_ne ⟨fun _ ↦ 1, fun _ ↦ Nat.zero_lt_one, hP₀⟩
      hnb₀
  intro k
  induction k with
  | zero =>
    intro S hk _ ⟨a, ha, hfc⟩ _
    have hSuniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
      by_contra hv
      have hmem : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      rw [Finset.card_eq_zero.mp hk] at hmem
      exact Finset.notMem_empty v hmem
    let a_full : V → ℕ := fun v ↦ a ⟨v, hSuniv ▸ Finset.mem_univ v⟩
    refine ⟨a_full, fun v ↦ ha _, ?_⟩
    let e : (Σ x : S, Fin (a x)) ≃ (Σ v : V, Fin (a_full v)) :=
      { toFun := fun ⟨x, i⟩ ↦ ⟨x.1, i⟩
        invFun := fun ⟨v, i⟩ ↦ ⟨⟨v, hSuniv ▸ Finset.mem_univ v⟩, i⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hiso : parallelization (G.induce (S : Set V)) a ≃g parallelization G a_full :=
      { toEquiv := e
        map_rel_iff' := by
          intro ⟨x, i⟩ ⟨y, j⟩
          simp [e, parallelization_adj] }
    exact (Iso.isFactorCritical_iff hiso).mp hfc
  | succ k ih =>
    intro S hk hSne ⟨a, ha, hfc⟩ hnbS
    obtain ⟨x₀, hx₀⟩ := hSne
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
    have hy₀S : y₀ ∉ S := (Finset.mem_sdiff.mp hy₀).2
    obtain ⟨u, huS, y, hyS, huy⟩ := exists_adj_mem_notMem_of_connected hconn hx₀ hy₀S
    obtain ⟨ha', hfc', hnb'⟩ := isFactorCritical_parallelization_add_edge ha hfc hnbS huS hyS huy
    let S' := insert y S
    have hdiff : (Finset.univ \ S').card = k := by
      have hmem : y ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyS⟩
      have heq : Finset.univ \ S' = (Finset.univ \ S).erase y := by
        ext z
        simp only [S', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and,
          Finset.mem_erase, not_or]
      rw [heq, Finset.card_erase_of_mem hmem, hk, Nat.add_sub_cancel]
    exact ih S' hdiff ⟨y, Finset.mem_insert_self y S⟩ ⟨_, ha', hfc'⟩ hnb'

/-- In a finite connected non-bipartite graph `G`, `muStarConnected G` is realized by a positive
weight vector `a : V → ℕ` with `parallelization G a` factor-critical and
`2 * muStarConnected G + 1 = ∑ v, a v`. -/
theorem muStarConnected_spec [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ∃ a : V → ℕ, (∀ v, 0 < a v) ∧ (parallelization G a).IsFactorCritical ∧
      2 * muStarConnected G + 1 = ∑ v : V, a v := by
  obtain ⟨a₀, ha₀, hfc₀⟩ := exists_parallelization_isFactorCritical hconn hnb
  have hne : Nonempty (Σ v : V, Fin (a₀ v)) := by
    obtain ⟨v₀⟩ := hconn.nonempty
    exact ⟨⟨v₀, ⟨0, ha₀ v₀⟩⟩⟩
  have hodd : Odd (∑ v : V, a₀ v) := by
    have hc := IsFactorCritical.odd_card hfc₀
    simpa [Fintype.card_sigma] using hc
  obtain ⟨k₀, hk₀⟩ := hodd
  rw [muStarConnected_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ a : V → ℕ, (∀ v, 0 < a v) ∧
    (parallelization G a).IsFactorCritical ∧ 2 * k + 1 = ∑ v : V, a v})
    ⟨k₀, a₀, ha₀, hfc₀, hk₀.symm⟩

/-- Every vertex in a strongly non-bipartite induced subgraph `G[U]` has a neighbor in `U`. -/
theorem exists_adj_of_isStronglyNonBipartite {G : SimpleGraph V} {U : Set V}
    (h : IsStronglyNonBipartite (G.induce U)) : ∀ u ∈ U, ∃ w ∈ U, G.Adj u w := by
  intro u hu
  by_contra hno
  push Not at hno
  let C := (G.induce U).connectedComponentMk ⟨u, hu⟩
  have hnb : ¬ C.toSimpleGraph.IsBipartite := isStronglyNonBipartite_iff.mp h C
  apply hnb
  refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {x y} hadj ↦ ?_⟩
  have hadj' : (G.induce U).Adj x.1 y.1 := hadj
  have hx_eq : x.1 = ⟨u, hu⟩ := by
    have hreach : (G.induce U).Reachable ⟨u, hu⟩ x.1 :=
      ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff C x.1).mp x.2).symm
    suffices ∀ v, (G.induce U).Reachable ⟨u, hu⟩ v → v = ⟨u, hu⟩ from this x.1 hreach
    rintro v ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ b _ hab _ => exact (hno b.1 b.2 hab).elim
  rw [hx_eq] at hadj'
  exact (hno y.1.1 y.1.2 hadj').elim

/-- If `G[U]` is strongly non-bipartite, then `U ⊆ openNbhd G U`. -/
theorem subset_openNbhd_of_isStronglyNonBipartite {G : SimpleGraph V} {U : Set V}
    (h : IsStronglyNonBipartite (G.induce U)) : U ⊆ openNbhd G U := by
  intro u hu
  obtain ⟨w, hw, huw⟩ := exists_adj_of_isStronglyNonBipartite h u hu
  exact mem_openNbhd_iff.mpr ⟨w, hw, huw.symm⟩

/-- If `G[U]` is strongly non-bipartite, then `openNbhd (G.induce U) Set.univ = Set.univ`. -/
theorem openNbhd_induce_univ_eq_univ_of_isStronglyNonBipartite {G : SimpleGraph V} {U : Set V}
    (h : IsStronglyNonBipartite (G.induce U)) : openNbhd (G.induce U) Set.univ = Set.univ := by
  ext ⟨u, hu⟩
  simp only [mem_openNbhd_iff, Set.mem_univ, true_and, iff_true]
  obtain ⟨w, hw, huw⟩ := exists_adj_of_isStronglyNonBipartite h u hu
  exact ⟨⟨w, hw⟩, huw.symm⟩

/-- If `G[U]` is strongly non-bipartite, then every vertex of `U` has a neighbor in `U`, so
`U ⊆ openNbhd G U` and hence `closedNbhd G U = openNbhd G U`. -/
theorem openNbhd_induce_eq_self_of_isStronglyNonBipartite {G : SimpleGraph V} {U : Set V}
    (h : IsStronglyNonBipartite (G.induce U)) : closedNbhd G U = openNbhd G U := by
  refine le_antisymm ?_ (openNbhd_subset_closedNbhd G U)
  rw [closedNbhd_def]
  exact Set.union_subset (subset_openNbhd_of_isStronglyNonBipartite h) Set.Subset.rfl

end FactorCriticalParallelization

/-! ### 3. Tutte Odd-Component Obstruction Lemma -/

section TutteObstruction

variable {W : Type*}

/-- **Tutte Odd-Component Obstruction Lemma** (`tutte_obstruction_no_matching`):
If `Comps` is a pairwise disjoint family of nonempty odd vertex subsets
(`inS := Comps.biUnion id`), `inS`, `inA`, `inExt` partition `Finset.univ`,
`inA.card + 1 ≤ Comps.card`, every edge out of `K ∈ Comps` lands in `inA`, and `inExt` is
independent, then `H.maxMatchedOn Finset.univ` is strictly less than `inS.card + inA.card + 1`. -/
theorem tutte_obstruction_no_matching [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    {Comps : Finset (Finset W)} {inA inExt : Finset W} {m_target : ℕ}
    (hdisjComps : (Comps : Set (Finset W)).PairwiseDisjoint id)
    (hodd : ∀ K ∈ Comps, K.Nonempty ∧ Odd K.card)
    (hdisjSA : Disjoint (Comps.biUnion id) inA)
    (hdisjSE : Disjoint (Comps.biUnion id) inExt)
    (hdisjAE : Disjoint inA inExt)
    (huniv : Comps.biUnion id ∪ inA ∪ inExt = Finset.univ)
    (htarget : (Comps.biUnion id).card + inA.card + 1 = m_target)
    (hhall : inA.card + 1 ≤ Comps.card)
    (hnb : ∀ K ∈ Comps, ∀ u ∈ K, ∀ v, H.Adj u v → v ∈ K ∨ v ∈ inA)
    (hind : ∀ u ∈ inExt, ∀ v ∈ inExt, ¬ H.Adj u v) :
    H.maxMatchedOn Finset.univ < m_target := by
  classical
  set inS := Comps.biUnion id
  obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn Finset.univ
  have hm_split :
      matchedOn Finset.univ m = matchedOn inS m + matchedOn inA m + matchedOn inExt m := by
    simp only [matchedOn_def]
    rw [← huniv, Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_filter_filter hdisjSE, Finset.disjoint_filter_filter hdisjAE⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjSA)]
  let A_ext := inA.filter fun a ↦ ∃ e ∈ inExt, m a = some e
  let A_S := inA.filter fun a ↦ ∃ s ∈ inS, m a = some s
  let S_to_A := inS.filter fun s ↦ ∃ a ∈ inA, m s = some a
  let S_unm := inS.filter fun s ↦ m s = none
  have hA_disj : Disjoint A_ext A_S := by
    rw [Finset.disjoint_left]
    intro a haE haS
    obtain ⟨_, e, he, hae⟩ := Finset.mem_filter.mp haE
    obtain ⟨_, s, hs, has⟩ := Finset.mem_filter.mp haS
    have hes : e = s := Option.some.inj (hae.symm.trans has)
    exact Finset.disjoint_left.mp hdisjSE (hes ▸ hs) he
  have hA_sum : A_ext.card + A_S.card ≤ inA.card := by
    rw [← Finset.card_union_of_disjoint hA_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have hmA_le : matchedOn inA m ≤ inA.card := matchedOn_le_card inA m
  have hmE_eq : matchedOn inExt m = A_ext.card := by
    rw [matchedOn_def]
    refine Finset.card_bij (fun e _ ↦ (m e).getD e) ?_ ?_ ?_
    · intro e he
      obtain ⟨heE, hme⟩ := Finset.mem_filter.mp he
      obtain ⟨x, hmx⟩ := Option.isSome_iff_exists.mp hme
      have hadj : H.Adj e x := (hm.1 e x hmx).2.2
      have hx_notE : x ∉ inExt := fun hxE ↦ hind e heE x hxE hadj
      have hx_notS : x ∉ inS := fun hxS ↦ by
        obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hxS
        rcases hnb K hK x hxK e hadj.symm with heK | heA
        · exact Finset.disjoint_left.mp hdisjSE
            (Finset.mem_biUnion.mpr ⟨K, hK, heK⟩) heE
        · exact Finset.disjoint_left.mp hdisjAE heA heE
      have hx_univ : x ∈ inS ∪ inA ∪ inExt := huniv.symm ▸ Finset.mem_univ x
      have hxA : x ∈ inA := by
        simp only [Finset.mem_union] at hx_univ
        tauto
      simp only [hmx, Option.getD_some, Finset.mem_filter, A_ext]
      exact ⟨hxA, e, heE, hm.2 e x hmx⟩
    · intro e₁ he₁ e₂ he₂ heq
      obtain ⟨_, hme₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨_, hme₂⟩ := Finset.mem_filter.mp he₂
      obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp hme₁
      obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp hme₂
      simp only [hx₁, hx₂, Option.getD_some] at heq
      subst heq
      exact Option.some.inj ((hm.2 e₁ x₁ hx₁).symm.trans (hm.2 e₂ x₁ hx₂))
    · intro a ha
      obtain ⟨haA, e, heE, hae⟩ := Finset.mem_filter.mp ha
      have hea : m e = some a := hm.2 a e hae
      exact ⟨e, Finset.mem_filter.mpr ⟨heE, by simp [hea]⟩, by simp [hea]⟩
  have hS_to_A_eq : S_to_A.card = A_S.card := by
    refine Finset.card_bij (fun s _ ↦ (m s).getD s) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsS, a, haA, hsa⟩ := Finset.mem_filter.mp hs
      simp only [hsa, Option.getD_some, Finset.mem_filter, A_S]
      exact ⟨haA, s, hsS, hm.2 s a hsa⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      obtain ⟨_, a₁, _, hs₁a⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨_, a₂, _, hs₂a⟩ := Finset.mem_filter.mp hs₂
      simp only [hs₁a, hs₂a, Option.getD_some] at heq
      subst heq
      exact Option.some.inj ((hm.2 s₁ a₁ hs₁a).symm.trans (hm.2 s₂ a₁ hs₂a))
    · intro a ha
      obtain ⟨haA, s, hsS, has⟩ := Finset.mem_filter.mp ha
      have hsa : m s = some a := hm.2 a s has
      exact ⟨s, Finset.mem_filter.mpr ⟨hsS, a, haA, hsa⟩, by simp [hsa]⟩
  have hcomp_out : ∀ K ∈ Comps,
      1 ≤ (K.filter fun x ↦ m x = none).card +
        (K.filter fun x ↦ ∃ a ∈ inA, m x = some a).card := by
    intro K hK
    let outK := K.filter fun x ↦ m x = none ∨ ∃ a ∈ inA, m x = some a
    have hout_ge1 : 1 ≤ outK.card := by
      let inK := K \ outK
      have hin_iff : ∀ x, x ∈ inK ↔ x ∈ K ∧ ∃ y ∈ K, m x = some y := fun x ↦ by
        simp only [inK, outK, Finset.mem_sdiff, Finset.mem_filter]
        cases hx : m x with
        | none => simp
        | some y =>
          simp only [Option.some.injEq, reduceCtorEq, false_or]
          constructor
          · intro ⟨hxK, hnot⟩
            refine ⟨hxK, y, ?_, rfl⟩
            rcases hnb K hK x hxK y (hm.1 x y hx).2.2 with hyK | hyA
            · exact hyK
            · exact (hnot ⟨hxK, y, hyA, rfl⟩).elim
          · intro ⟨hxK, y', hy'K, hy'⟩
            subst hy'
            refine ⟨hxK, fun ⟨_, a, haA, ha⟩ ↦ ?_⟩
            subst ha
            exact Finset.disjoint_left.mp hdisjSA
              (Finset.mem_biUnion.mpr ⟨K, hK, hy'K⟩) haA
      have hin_to : ∀ x y, x ∈ inK → m x = some y → y ∈ inK := fun x y hx hxy ↦ by
        obtain ⟨hxK, z, hzK, hxz⟩ := (hin_iff x).mp hx
        exact (hin_iff y).mpr
          ⟨Option.some.inj (hxy.symm.trans hxz) ▸ hzK, x, hxK, hm.2 x y hxy⟩
      let mIn : W → Option W := fun x ↦ if x ∈ inK then m x else none
      have hmIn : H.IsMatchOn inK mIn := by
        refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
        · by_cases hx : x ∈ inK
          · simp only [mIn, hx, ↓reduceIte] at hxy
            exact ⟨hx, hin_to x y hx hxy, (hm.1 x y hxy).2.2⟩
          · simp only [mIn, hx, ↓reduceIte] at hxy; cases hxy
        · by_cases hx : x ∈ inK
          · simp only [mIn, hx, ↓reduceIte] at hxy
            simp [mIn, hin_to x y hx hxy, hm.2 x y hxy]
          · simp only [mIn, hx, ↓reduceIte] at hxy; cases hxy
      have hmeq : matchedOn inK mIn = inK.card := by
        rw [matchedOn_def]
        congr 1
        ext x
        simp only [Finset.mem_filter, mIn]
        exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ by
          obtain ⟨_, y, _, hxy⟩ := (hin_iff x).mp hx
          exact ⟨hx, by simp [hx, hxy]⟩⟩
      have hcard : inK.card + outK.card = K.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ K)
      obtain ⟨r, hr⟩ := (hodd K hK).2
      obtain ⟨q, hq⟩ := hmeq ▸ even_matchedOn hmIn
      omega
    have hout_sub : outK ⊆
        (K.filter fun x ↦ m x = none) ∪ (K.filter fun x ↦ ∃ a ∈ inA, m x = some a) := by
      intro x hx
      obtain ⟨hxK, hcond⟩ := Finset.mem_filter.mp hx
      rcases hcond with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxK, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxK, h2⟩)
    exact hout_ge1.trans ((Finset.card_le_card hout_sub).trans (Finset.card_union_le _ _))
  have hComps_le : Comps.card ≤ S_unm.card + S_to_A.card := by
    have hdisj_unm : (Comps : Set (Finset W)).PairwiseDisjoint
        (fun K ↦ K.filter fun x ↦ m x = none) :=
      fun K₁ hK₁ K₂ hK₂ hne ↦ Finset.disjoint_filter_filter (hdisjComps hK₁ hK₂ hne)
    have hdisj_toA : (Comps : Set (Finset W)).PairwiseDisjoint
        (fun K ↦ K.filter fun x ↦ ∃ a ∈ inA, m x = some a) :=
      fun K₁ hK₁ K₂ hK₂ hne ↦ Finset.disjoint_filter_filter (hdisjComps hK₁ hK₂ hne)
    have hS_unm_eq : S_unm = Comps.biUnion (fun K ↦ K.filter fun x ↦ m x = none) := by
      simp [S_unm, inS, Finset.filter_biUnion]
    have hS_to_A_eq :
        S_to_A = Comps.biUnion (fun K ↦ K.filter fun x ↦ ∃ a ∈ inA, m x = some a) := by
      simp [S_to_A, inS, Finset.filter_biUnion]
    rw [hS_unm_eq, hS_to_A_eq, Finset.card_biUnion hdisj_unm, Finset.card_biUnion hdisj_toA,
      ← Finset.sum_add_distrib]
    simpa using Finset.sum_le_sum hcomp_out
  have hmS_unm : matchedOn inS m + S_unm.card = inS.card := by
    simpa [unmatchedOn_def, S_unm] using matchedOn_add_unmatchedOn inS m
  rw [← hmax, hm_split]
  omega

end TutteObstruction

end Papers.arxiv_2609_09632
