module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aifa Wang and Lili Wang, "Finite identity bases
   for flat semirings of linear words", arXiv:2609.14349, https://arxiv.org/abs/2609.14349.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14349.DagPaths

/-!
# Source Ranks, Critical Vertices, and Forced Equalities on Finite DAGs

This module develops critical-rank theory and forced vertex identifications under bounded strictly
increasing maps on finite acyclic directed multigraphs modeled by Mathlib's `Quiver`, under
standard Lean axioms:

1. **Source ranks, sink distances, and critical vertices**: longest simple-path lengths from a
   distinguished source `s` (`dagSourceRank`) and to a distinguished sink `t` (`dagSinkDist`),
   attainability on finite quivers, strict monotonicity along edges, sum bounds, the bounded
   admissibility existence criterion (`exists_isAdmissibleMap_iff`), and characterizations of
   critical vertices (`IsCriticalVertex`) via length-`m` `s`--`t` paths.
2. **Forced equalities and quotient setoid**: characterization of vertex pairs that agree under
   every `m`-admissible map (`forall_isAdmissibleMap_eq_iff`), together with the induced
   forced-equality relation (`forcedEqRel`) and equivalence setoid (`forcedEqSetoid`).

## Main declarations

* `dagSourceRank`, `dagSinkDist`, `IsCriticalVertex`,
  `forall_exists_isSimplePath_mem_iff_reachable`.
* `le_dagSourceRank_of_isSimplePath`, `le_dagSourceRank_of_path`,
  `le_dagSinkDist_of_isSimplePath`, `le_dagSinkDist_of_path`,
  `exists_path_length_eq_dagSourceRank`, `exists_path_length_eq_dagSinkDist`.
* `dagSourceRank_self`, `dagSinkDist_self`, `dagSourceRank_eq_zero_iff`,
  `dagSinkDist_eq_zero_iff`, `dagSourceRank_lt_of_hom`,
  `dagSourceRank_add_dagSinkDist_le_of_reachable`, `dagSourceRank_add_dagSinkDist_le`.
* `isAdmissibleMap_dagSourceRank`, `exists_isAdmissibleMap_iff`.
* `isCriticalVertex_of_comp_length_eq`, `isCriticalVertex_of_hom_comp`,
  `isCriticalVertex_getElem_of_length_eq`, `isCriticalVertex_iff_exists_path_length_eq`,
  `isCriticalVertex_iff_exists_simplePath_mem`, `eq_s_of_isCriticalVertex_rank_zero`,
  `eq_t_of_isCriticalVertex_rank_eq`, `eq_dagSourceRank_of_isAdmissibleMap`.
* `forall_isAdmissibleMap_eq_iff`, `forcedEqRel`, `forcedEqRel_iff_forall_isAdmissibleMap_eq`,
  `forcedEqSetoid`, `forcedEqSetoid_r`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.14349`):
* `\label{cor:zero-criterion}`: `isAdmissibleMap_dagSourceRank`, `exists_isAdmissibleMap_iff`.
* `\label{sec:finite}` (`\label{lem:forced}`, `\label{lem:mixing}`): `dagSourceRank`,
  `dagSinkDist`, `IsCriticalVertex`, `isCriticalVertex_of_hom_comp`,
  `isCriticalVertex_iff_exists_path_length_eq`, `isCriticalVertex_iff_exists_simplePath_mem`,
  `eq_s_of_isCriticalVertex_rank_zero`, `eq_t_of_isCriticalVertex_rank_eq`,
  `eq_dagSourceRank_of_isAdmissibleMap`, `forall_isAdmissibleMap_eq_iff`, `forcedEqRel`,
  `forcedEqSetoid`.
-/

public section

namespace Papers.arxiv_2609_14349

open _root_.Quiver

/-! ### 1. Source ranks, sink distances, and critical vertices -/

section RankAndCritical

variable {V : Type*} [Quiver V]

/-- Maximum length of a simple path from `s` to `v`. -/
noncomputable def dagSourceRank (s v : V) : ℕ :=
  sSup {k : ℕ | ∃ p : Path s v, IsSimplePath p ∧ p.length = k}

/-- Defining equation for `dagSourceRank`. -/
theorem dagSourceRank_def (s v : V) :
    dagSourceRank s v = sSup {k : ℕ | ∃ p : Path s v, IsSimplePath p ∧ p.length = k} := (rfl)

/-- Maximum length of a simple path from `v` to `t`. -/
noncomputable def dagSinkDist (t v : V) : ℕ :=
  sSup {k : ℕ | ∃ p : Path v t, IsSimplePath p ∧ p.length = k}

/-- Defining equation for `dagSinkDist`. -/
theorem dagSinkDist_def (t v : V) :
    dagSinkDist t v = sSup {k : ℕ | ∃ p : Path v t, IsSimplePath p ∧ p.length = k} := (rfl)

/-- A vertex `v` is *critical* with respect to `(s, t, m)` if `r(v) + d(v) = m`. -/
def IsCriticalVertex (s t : V) (m : ℕ) (v : V) : Prop :=
  dagSourceRank s v + dagSinkDist t v = m

/-- Defining equation for `IsCriticalVertex`. -/
theorem isCriticalVertex_def (s t : V) (m : ℕ) (v : V) :
    IsCriticalVertex s t m v = (dagSourceRank s v + dagSinkDist t v = m) := (rfl)

/-- Characterization of `IsCriticalVertex` by `dagSourceRank s v + dagSinkDist t v = m`. -/
@[simp, grind =]
theorem isCriticalVertex_iff (s t : V) (m : ℕ) (v : V) :
    IsCriticalVertex s t m v ↔ dagSourceRank s v + dagSinkDist t v = m := Iff.rfl

/-- In an acyclic quiver, every vertex lies on a simple `s`--`t` path iff every vertex is
reachable from `s` and can reach `t`. -/
theorem forall_exists_isSimplePath_mem_iff_reachable (hacyc : ¬ HasDirectedCycle V) (s t : V) :
    (∀ v : V, ∃ p : Path s t, IsSimplePath p ∧ v ∈ p.vertices) ↔
      (∀ v : V, Nonempty (Path s v) ∧ Nonempty (Path v t)) :=
  forall_congr' fun _ ↦ exists_isSimplePath_mem_iff_nonempty hacyc

private lemma bddAbove_simplePath_lengths_source [Finite V] (s v : V) :
    BddAbove {k : ℕ | ∃ p : Path s v, IsSimplePath p ∧ p.length = k} := by
  let _ := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨_, hp, hlen⟩ ↦ hlen ▸ (length_lt_card_of_isSimplePath hp).le⟩

private lemma bddAbove_simplePath_lengths_sink [Finite V] (t v : V) :
    BddAbove {k : ℕ | ∃ p : Path v t, IsSimplePath p ∧ p.length = k} := by
  let _ := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨_, hp, hlen⟩ ↦ hlen ▸ (length_lt_card_of_isSimplePath hp).le⟩

/-- Any simple path `s`--`v` has length at most `dagSourceRank s v`. -/
theorem le_dagSourceRank_of_isSimplePath [Finite V] {s v : V} {p : Path s v}
    (hp : IsSimplePath p) : p.length ≤ dagSourceRank s v :=
  le_csSup (bddAbove_simplePath_lengths_source s v) ⟨p, hp, rfl⟩

/-- In an acyclic finite quiver, any path `s`--`v` has length at most `dagSourceRank s v`. -/
theorem le_dagSourceRank_of_path [Finite V] (hacyc : ¬ HasDirectedCycle V) {s v : V}
    (p : Path s v) : p.length ≤ dagSourceRank s v :=
  le_dagSourceRank_of_isSimplePath (isSimplePath_of_not_hasDirectedCycle p hacyc)

/-- Any simple path `v`--`t` has length at most `dagSinkDist t v`. -/
theorem le_dagSinkDist_of_isSimplePath [Finite V] {t v : V} {p : Path v t}
    (hp : IsSimplePath p) : p.length ≤ dagSinkDist t v :=
  le_csSup (bddAbove_simplePath_lengths_sink t v) ⟨p, hp, rfl⟩

/-- In an acyclic finite quiver, any path `v`--`t` has length at most `dagSinkDist t v`. -/
theorem le_dagSinkDist_of_path [Finite V] (hacyc : ¬ HasDirectedCycle V) {t v : V}
    (p : Path v t) : p.length ≤ dagSinkDist t v :=
  le_dagSinkDist_of_isSimplePath (isSimplePath_of_not_hasDirectedCycle p hacyc)

/-- When `v` is reachable from `s`, `dagSourceRank s v` is attained by a simple path `s`--`v`. -/
theorem exists_path_length_eq_dagSourceRank [Finite V] {s v : V} (hs : Nonempty (Path s v)) :
    ∃ p : Path s v, IsSimplePath p ∧ p.length = dagSourceRank s v := by
  obtain ⟨q⟩ := hs
  obtain ⟨q', hq'⟩ := exists_isSimplePath_of_path q
  let S : Set ℕ := {k : ℕ | ∃ p : Path s v, IsSimplePath p ∧ p.length = k}
  have hne : S.Nonempty := ⟨q'.length, q', hq', rfl⟩
  exact Nat.sSup_mem hne (bddAbove_simplePath_lengths_source s v)

/-- When `t` is reachable from `v`, `dagSinkDist t v` is attained by a simple path `v`--`t`. -/
theorem exists_path_length_eq_dagSinkDist [Finite V] {t v : V} (ht : Nonempty (Path v t)) :
    ∃ p : Path v t, IsSimplePath p ∧ p.length = dagSinkDist t v := by
  obtain ⟨q⟩ := ht
  obtain ⟨q', hq'⟩ := exists_isSimplePath_of_path q
  let S : Set ℕ := {k : ℕ | ∃ p : Path v t, IsSimplePath p ∧ p.length = k}
  have hne : S.Nonempty := ⟨q'.length, q', hq', rfl⟩
  exact Nat.sSup_mem hne (bddAbove_simplePath_lengths_sink t v)

/-- In an acyclic quiver, `dagSourceRank s s = 0`. -/
theorem dagSourceRank_self (hacyc : ¬ HasDirectedCycle V) (s : V) :
    dagSourceRank s s = 0 := by
  have hnil : ∀ p : Path s s, p = Path.nil := (not_hasDirectedCycle_iff_isAcyclic.mp hacyc).eq_nil
  rw [dagSourceRank_def]
  have hset : {k : ℕ | ∃ p : Path s s, IsSimplePath p ∧ p.length = k} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, -, rfl⟩
      rw [hnil p, Path.length_nil]
    · rintro rfl
      exact ⟨Path.nil, isSimplePath_nil s, rfl⟩
  rw [hset, csSup_singleton]

/-- In an acyclic quiver, `dagSinkDist t t = 0`. -/
theorem dagSinkDist_self (hacyc : ¬ HasDirectedCycle V) (t : V) :
    dagSinkDist t t = 0 := by
  rw [dagSinkDist_def, ← dagSourceRank_def]
  exact dagSourceRank_self hacyc t

/-- For a reachable vertex in a finite acyclic quiver, `dagSourceRank s v = 0 ↔ v = s`. -/
theorem dagSourceRank_eq_zero_iff [Finite V] (hacyc : ¬ HasDirectedCycle V) {s v : V}
    (hs : Nonempty (Path s v)) : dagSourceRank s v = 0 ↔ v = s := by
  constructor
  · intro h0
    obtain ⟨p, -, hp⟩ := exists_path_length_eq_dagSourceRank hs
    exact (Path.eq_of_length_zero p (hp.trans h0)).symm
  · rintro rfl
    exact dagSourceRank_self hacyc v

/-- For a vertex able to reach `t` in a finite acyclic quiver, `dagSinkDist t v = 0 ↔ v = t`. -/
theorem dagSinkDist_eq_zero_iff [Finite V] (hacyc : ¬ HasDirectedCycle V) {t v : V}
    (ht : Nonempty (Path v t)) : dagSinkDist t v = 0 ↔ v = t := by
  constructor
  · intro h0
    obtain ⟨p, -, hp⟩ := exists_path_length_eq_dagSinkDist ht
    exact Path.eq_of_length_zero p (hp.trans h0)
  · rintro rfl
    exact dagSinkDist_self hacyc v

/-- In a finite acyclic quiver, `dagSourceRank s` strictly increases along every arrow out of a
vertex reachable from `s`. -/
theorem dagSourceRank_lt_of_hom [Finite V] (hacyc : ¬ HasDirectedCycle V) {s u v : V}
    (hs : Nonempty (Path s u)) (e : u ⟶ v) : dagSourceRank s u < dagSourceRank s v := by
  obtain ⟨p, -, hp⟩ := exists_path_length_eq_dagSourceRank hs
  have hle := le_dagSourceRank_of_path hacyc (p.cons e)
  rw [Path.length_cons, hp] at hle
  omega

/-- If `v` lies between `s` and `t`, then `dagSourceRank s v + dagSinkDist t v ≤ m`. -/
theorem dagSourceRank_add_dagSinkDist_le_of_reachable [Finite V]
    (hacyc : ¬ HasDirectedCycle V) {s t v : V} {m : ℕ}
    (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m)
    (hsu : Nonempty (Path s v)) (hvt : Nonempty (Path v t)) :
    dagSourceRank s v + dagSinkDist t v ≤ m := by
  obtain ⟨p₁, -, hp₁⟩ := exists_path_length_eq_dagSourceRank hsu
  obtain ⟨p₂, -, hp₂⟩ := exists_path_length_eq_dagSinkDist hvt
  have hle := hlen (p₁.comp p₂) (isSimplePath_of_not_hasDirectedCycle (p₁.comp p₂) hacyc)
  rw [Path.length_comp, hp₁, hp₂] at hle
  exact hle

/-- Under the standing DAG hypotheses, `dagSourceRank s v + dagSinkDist t v ≤ m`. -/
theorem dagSourceRank_add_dagSinkDist_le [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t : V} {m : ℕ} (hconn : ∀ z : V, ∃ p : Path s t, IsSimplePath p ∧ z ∈ p.vertices)
    (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m) (v : V) :
    dagSourceRank s v + dagSinkDist t v ≤ m := by
  have hreach := (forall_exists_isSimplePath_mem_iff_reachable hacyc s t).mp hconn v
  exact dagSourceRank_add_dagSinkDist_le_of_reachable hacyc hlen hreach.1 hreach.2

/-- Under the standing DAG hypotheses, `dagSourceRank s` is an `m`-admissible map. -/
theorem isAdmissibleMap_dagSourceRank [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t : V} {m : ℕ} (hconn : ∀ z : V, ∃ p : Path s t, IsSimplePath p ∧ z ∈ p.vertices)
    (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m) :
    IsAdmissibleMap V m (dagSourceRank s) := by
  have hreach := (forall_exists_isSimplePath_mem_iff_reachable hacyc s t).mp hconn
  refine (isAdmissibleMap_iff V m (dagSourceRank s)).mpr
    ⟨fun v ↦ ?_, (isStrictlyIncreasing_iff V _).mpr fun u v ⟨e⟩ ↦ ?_⟩
  · have hle := dagSourceRank_add_dagSinkDist_le hacyc hconn hlen v
    omega
  · exact dagSourceRank_lt_of_hom hacyc (hreach u).1 e

/-- When every vertex is reachable from `s` and can reach `t`, an `m`-admissible map exists if and
only if the quiver is acyclic and every simple `s`--`t` path has length at most `m`. -/
theorem exists_isAdmissibleMap_iff [Finite V] {s t : V} {m : ℕ}
    (hreach : ∀ v : V, Nonempty (Path s v) ∧ Nonempty (Path v t)) :
    (∃ f : V → ℕ, IsAdmissibleMap V m f) ↔
      ¬ HasDirectedCycle V ∧ ∀ p : Path s t, IsSimplePath p → p.length ≤ m := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨exists_strictlyIncreasing_iff.mp ⟨f, hf.isStrictlyIncreasing⟩, fun p _ ↦ ?_⟩
    have hle := hf.isStrictlyIncreasing.le_add_length_of_path p
    have hm := hf.le t
    omega
  · rintro ⟨hacyc, hlen⟩
    have hconn := (forall_exists_isSimplePath_mem_iff_reachable hacyc s t).mpr hreach
    exact ⟨dagSourceRank s, isAdmissibleMap_dagSourceRank hacyc hconn hlen⟩

/-- Any splitting of a length-`m` `s`--`t` walk at `v` certifies criticality and maximizes both
`dagSourceRank` and `dagSinkDist`. -/
theorem isCriticalVertex_of_comp_length_eq [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t v : V} {m : ℕ} (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m)
    {p₁ : Path s v} {p₂ : Path v t} (hp : (p₁.comp p₂).length = m) :
    IsCriticalVertex s t m v ∧ p₁.length = dagSourceRank s v ∧ p₂.length = dagSinkDist t v := by
  have h1 : p₁.length ≤ dagSourceRank s v := le_dagSourceRank_of_path hacyc p₁
  have h2 : p₂.length ≤ dagSinkDist t v := le_dagSinkDist_of_path hacyc p₂
  have hsum : dagSourceRank s v + dagSinkDist t v ≤ m :=
    dagSourceRank_add_dagSinkDist_le_of_reachable hacyc hlen ⟨p₁⟩ ⟨p₂⟩
  rw [Path.length_comp] at hp
  rw [isCriticalVertex_iff]
  omega

/-- Every edge along a length-`m` `s`--`t` walk joins critical vertices of consecutive ranks. -/
theorem isCriticalVertex_of_hom_comp [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t u v : V} {m : ℕ} (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m)
    {p₁ : Path s u} (e : u ⟶ v) {p₂ : Path v t} (hp : ((p₁.cons e).comp p₂).length = m) :
    IsCriticalVertex s t m u ∧ IsCriticalVertex s t m v ∧
      dagSourceRank s v = dagSourceRank s u + 1 := by
  have hp' : (p₁.comp (e.toPath.comp p₂)).length = m := by
    rw [← Path.comp_assoc, Path.comp_toPath_eq_cons]
    exact hp
  obtain ⟨hu_crit, hp₁, -⟩ := isCriticalVertex_of_comp_length_eq hacyc hlen hp'
  obtain ⟨hv_crit, hp₁e, -⟩ := isCriticalVertex_of_comp_length_eq hacyc hlen hp
  refine ⟨hu_crit, hv_crit, ?_⟩
  rw [← hp₁e, ← hp₁, Path.length_cons]

/-- Every vertex along a length-`m` `s`--`t` path is critical and its rank equals its index. -/
theorem isCriticalVertex_getElem_of_length_eq [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t : V} {m : ℕ} (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m)
    {p : Path s t} (hp : p.length = m) {i : ℕ} (hi : i < p.vertices.length) :
    IsCriticalVertex s t m p.vertices[i] ∧ dagSourceRank s p.vertices[i] = i := by
  obtain ⟨v, p₁, p₂, hcomp, hp₁, hv⟩ := p.exists_eq_comp_and_length_eq_of_lt_length i hi
  rw [← hv]
  have hcomp_len : (p₁.comp p₂).length = m := by rw [← hcomp, hp]
  obtain ⟨hcrit, hp₁_eq, -⟩ := isCriticalVertex_of_comp_length_eq hacyc hlen hcomp_len
  exact ⟨hcrit, hp₁_eq.symm.trans hp₁⟩

/-- A vertex is critical iff it admits optimal prefix and suffix paths composing to length `m`. -/
theorem isCriticalVertex_iff_exists_path_length_eq [Finite V]
    (hacyc : ¬ HasDirectedCycle V) {s t : V} {m : ℕ}
    (hconn : ∀ z : V, ∃ p : Path s t, IsSimplePath p ∧ z ∈ p.vertices)
    (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m) (v : V) :
    IsCriticalVertex s t m v ↔
      ∃ (p₁ : Path s v) (p₂ : Path v t),
        IsSimplePath (p₁.comp p₂) ∧ (p₁.comp p₂).length = m ∧
          p₁.length = dagSourceRank s v ∧ p₂.length = dagSinkDist t v := by
  constructor
  · intro hv
    have hreach := (forall_exists_isSimplePath_mem_iff_reachable hacyc s t).mp hconn v
    obtain ⟨p₁, -, hp₁⟩ := exists_path_length_eq_dagSourceRank hreach.1
    obtain ⟨p₂, -, hp₂⟩ := exists_path_length_eq_dagSinkDist hreach.2
    refine ⟨p₁, p₂, isSimplePath_of_not_hasDirectedCycle (p₁.comp p₂) hacyc, ?_, hp₁, hp₂⟩
    rw [Path.length_comp, hp₁, hp₂]
    exact (isCriticalVertex_iff s t m v).mp hv
  · rintro ⟨p₁, p₂, -, hp_len, -, -⟩
    exact (isCriticalVertex_of_comp_length_eq hacyc hlen hp_len).1

/-- A vertex is critical iff it lies on a simple `s`--`t` path of length `m`. -/
theorem isCriticalVertex_iff_exists_simplePath_mem [Finite V]
    (hacyc : ¬ HasDirectedCycle V) {s t : V} {m : ℕ}
    (hconn : ∀ z : V, ∃ p : Path s t, IsSimplePath p ∧ z ∈ p.vertices)
    (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m) (v : V) :
    IsCriticalVertex s t m v ↔
      ∃ p : Path s t, IsSimplePath p ∧ p.length = m ∧ v ∈ p.vertices := by
  constructor
  · intro hv
    obtain ⟨p₁, p₂, hsimp, hp_len, -, -⟩ :=
      (isCriticalVertex_iff_exists_path_length_eq hacyc hconn hlen v).mp hv
    refine ⟨p₁.comp p₂, hsimp, hp_len, ?_⟩
    rw [Path.vertices_comp, List.mem_append]
    exact Or.inr (Path.start_mem_vertices p₂)
  · rintro ⟨p, -, hp_len, hmem⟩
    obtain ⟨p₁, p₂, rfl⟩ := p.exists_eq_comp_of_mem_vertices hmem
    exact (isCriticalVertex_of_comp_length_eq hacyc hlen hp_len).1

/-- The unique critical vertex of rank `0` is `s`. -/
theorem eq_s_of_isCriticalVertex_rank_zero [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t v : V} (hconn : ∀ z : V, ∃ p : Path s t, IsSimplePath p ∧ z ∈ p.vertices)
    (hr : dagSourceRank s v = 0) : v = s := by
  have hs := ((forall_exists_isSimplePath_mem_iff_reachable hacyc s t).mp hconn v).1
  exact (dagSourceRank_eq_zero_iff hacyc hs).mp hr

/-- The unique critical vertex of rank `m` is `t`. -/
theorem eq_t_of_isCriticalVertex_rank_eq [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t v : V} {m : ℕ} (hconn : ∀ z : V, ∃ p : Path s t, IsSimplePath p ∧ z ∈ p.vertices)
    (hcrit : IsCriticalVertex s t m v) (hr : dagSourceRank s v = m) : v = t := by
  have ht := ((forall_exists_isSimplePath_mem_iff_reachable hacyc s t).mp hconn v).2
  have hd : dagSinkDist t v = 0 := by
    rw [isCriticalVertex_iff, hr] at hcrit
    omega
  exact (dagSinkDist_eq_zero_iff hacyc ht).mp hd

/-- Every `m`-admissible map assigns to each critical vertex `v` its rank `dagSourceRank s v`. -/
theorem eq_dagSourceRank_of_isAdmissibleMap [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t v : V} {m : ℕ} (hconn : ∀ z : V, ∃ p : Path s t, IsSimplePath p ∧ z ∈ p.vertices)
    (hcrit : IsCriticalVertex s t m v) {f : V → ℕ} (hf : IsAdmissibleMap V m f) :
    f v = dagSourceRank s v := by
  have hreach := (forall_exists_isSimplePath_mem_iff_reachable hacyc s t).mp hconn v
  obtain ⟨p₁, -, hp₁⟩ := exists_path_length_eq_dagSourceRank hreach.1
  obtain ⟨p₂, -, hp₂⟩ := exists_path_length_eq_dagSinkDist hreach.2
  have h1 := hf.isStrictlyIncreasing.le_add_length_of_path p₁
  have h2 := hf.isStrictlyIncreasing.le_add_length_of_path p₂
  have hm := hf.le t
  rw [isCriticalVertex_iff] at hcrit
  omega

end RankAndCritical

/-! ### 2. Forced equalities on finite chains -/

section ForcedEqualities

variable {V : Type*} [Quiver V]

private lemma exists_separating_isAdmissibleMap [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t : V} {m : ℕ} (hconn : ∀ z : V, ∃ p : Path s t, IsSimplePath p ∧ z ∈ p.vertices)
    (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m) {u v : V}
    (huv : u ≠ v) (hr : dagSourceRank s u = dagSourceRank s v)
    (hncrit : ¬ IsCriticalVertex s t m u) :
    ∃ f : V → ℕ, IsAdmissibleMap V m f ∧ f u ≠ f v := by
  classical
  have hreach := (forall_exists_isSimplePath_mem_iff_reachable hacyc s t).mp hconn
  have hadm := isAdmissibleMap_dagSourceRank hacyc hconn hlen
  let k := dagSourceRank s u
  have hkd_le : k + dagSinkDist t u ≤ m := dagSourceRank_add_dagSinkDist_le hacyc hconn hlen u
  have hkd_ne : k + dagSinkDist t u ≠ m := mt (isCriticalVertex_iff s t m u).mpr hncrit
  let f : V → ℕ := fun z ↦
    if Nonempty (Path u z) then max (dagSourceRank s z) (k + 1 + dagSourceRank u z)
    else dagSourceRank s z
  refine ⟨f, (isAdmissibleMap_iff V m f).mpr
    ⟨fun z ↦ ?_, (isStrictlyIncreasing_iff V _).mpr fun a b ⟨e⟩ ↦ ?_⟩, ?_⟩
  · dsimp [f]
    split_ifs with huz
    · refine max_le (hadm.le z) ?_
      obtain ⟨p₁, -, hp₁⟩ := exists_path_length_eq_dagSourceRank huz
      obtain ⟨p₂⟩ := (hreach z).2
      have hle := le_dagSinkDist_of_path hacyc (p₁.comp p₂)
      rw [Path.length_comp, hp₁] at hle
      omega
    · exact hadm.le z
  · by_cases hua : Nonempty (Path u a)
    · have hub : Nonempty (Path u b) :=
        let ⟨p⟩ := hua
        ⟨p.cons e⟩
      have h1 : dagSourceRank s a < dagSourceRank s b :=
        dagSourceRank_lt_of_hom hacyc (hreach a).1 e
      have h2 : dagSourceRank u a < dagSourceRank u b :=
        dagSourceRank_lt_of_hom hacyc hua e
      dsimp [f]
      simp only [hua, hub, ↓reduceIte]
      exact max_lt_max h1 (by omega)
    · have h1 : dagSourceRank s a < dagSourceRank s b :=
        dagSourceRank_lt_of_hom hacyc (hreach a).1 e
      dsimp [f]
      split_ifs
      · exact lt_of_lt_of_le h1 (le_max_left _ _)
      · exact h1
  · have huu : Nonempty (Path u u) := ⟨Path.nil⟩
    have huv_not : ¬ Nonempty (Path u v) := by
      rintro ⟨p⟩
      have hpos : 1 ≤ p.length := by
        by_contra hp0
        exact huv (Path.eq_of_length_zero p (by omega))
      obtain ⟨q, -, hq⟩ := exists_path_length_eq_dagSourceRank (hreach u).1
      have hle := le_dagSourceRank_of_path hacyc (q.comp p)
      rw [Path.length_comp, hq] at hle
      omega
    dsimp [f]
    simp only [huu, huv_not, ↓reduceIte, dagSourceRank_self hacyc u]
    change max k (k + 1 + 0) ≠ dagSourceRank s v
    omega

/-- **Forced equalities lemma**: on a finite acyclic `s`--`t` DAG of path length at most `m`, two
vertices receive the same value under every `m`-admissible map iff they are equal or both are
critical of equal rank. -/
theorem forall_isAdmissibleMap_eq_iff [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t : V} {m : ℕ} (hconn : ∀ z : V, ∃ p : Path s t, IsSimplePath p ∧ z ∈ p.vertices)
    (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m) (u v : V) :
    (∀ f : V → ℕ, IsAdmissibleMap V m f → f u = f v) ↔
      u = v ∨ (IsCriticalVertex s t m u ∧ IsCriticalVertex s t m v ∧
        dagSourceRank s u = dagSourceRank s v) := by
  constructor
  · intro hall
    by_cases huv : u = v
    · exact Or.inl huv
    · refine Or.inr ?_
      have hr : dagSourceRank s u = dagSourceRank s v :=
        hall (dagSourceRank s) (isAdmissibleMap_dagSourceRank hacyc hconn hlen)
      refine ⟨?_, ?_, hr⟩
      · by_contra hncrit
        obtain ⟨f, hf, hne⟩ :=
          exists_separating_isAdmissibleMap hacyc hconn hlen huv hr hncrit
        exact hne (hall f hf)
      · by_contra hncrit
        obtain ⟨f, hf, hne⟩ :=
          exists_separating_isAdmissibleMap hacyc hconn hlen (Ne.symm huv) hr.symm hncrit
        exact hne (hall f hf).symm
  · rintro (rfl | ⟨hu, hv, hr⟩) f hf
    · rfl
    · rw [eq_dagSourceRank_of_isAdmissibleMap hacyc hconn hu hf,
        eq_dagSourceRank_of_isAdmissibleMap hacyc hconn hv hf, hr]

/-- The forced-equality relation `u ∼_m v` relating equal vertices and critical vertices of equal
source rank. -/
def forcedEqRel (s t : V) (m : ℕ) (u v : V) : Prop :=
  u = v ∨ (IsCriticalVertex s t m u ∧ IsCriticalVertex s t m v ∧
    dagSourceRank s u = dagSourceRank s v)

/-- Defining equation for `forcedEqRel`. -/
theorem forcedEqRel_def (s t : V) (m : ℕ) (u v : V) :
    forcedEqRel s t m u v =
      (u = v ∨ (IsCriticalVertex s t m u ∧ IsCriticalVertex s t m v ∧
        dagSourceRank s u = dagSourceRank s v)) := (rfl)

/-- Characterization of `forcedEqRel` as equality or criticality of both vertices at equal
source rank. -/
@[simp, grind =]
theorem forcedEqRel_iff (s t : V) (m : ℕ) (u v : V) :
    forcedEqRel s t m u v ↔
      u = v ∨ (IsCriticalVertex s t m u ∧ IsCriticalVertex s t m v ∧
        dagSourceRank s u = dagSourceRank s v) := Iff.rfl

/-- Under the standing DAG hypotheses, `forcedEqRel s t m u v` holds iff every `m`-admissible map
identifies `u` and `v`. -/
theorem forcedEqRel_iff_forall_isAdmissibleMap_eq [Finite V] (hacyc : ¬ HasDirectedCycle V)
    {s t : V} {m : ℕ} (hconn : ∀ z : V, ∃ p : Path s t, IsSimplePath p ∧ z ∈ p.vertices)
    (hlen : ∀ p : Path s t, IsSimplePath p → p.length ≤ m) (u v : V) :
    forcedEqRel s t m u v ↔ ∀ f : V → ℕ, IsAdmissibleMap V m f → f u = f v :=
  (forcedEqRel_iff s t m u v).trans (forall_isAdmissibleMap_eq_iff hacyc hconn hlen u v).symm

/-- Equivalence relation (setoid) generated by `forcedEqRel`. -/
def forcedEqSetoid (s t : V) (m : ℕ) : Setoid V where
  r := forcedEqRel s t m
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro a b (rfl | ⟨ha, hb, hr⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, ha, hr.symm⟩
      trans := by
        rintro a b c (rfl | ⟨ha, hb, hr₁⟩) hbc
        · exact hbc
        · rcases hbc with rfl | ⟨-, hc, hr₂⟩
          · exact Or.inr ⟨ha, hb, hr₁⟩
          · exact Or.inr ⟨ha, hc, hr₁.trans hr₂⟩ }

/-- The underlying relation of `forcedEqSetoid` coincides with `forcedEqRel`. -/
@[simp]
theorem forcedEqSetoid_r (s t : V) (m : ℕ) (u v : V) :
    (forcedEqSetoid s t m).r u v ↔ forcedEqRel s t m u v := Iff.rfl

end ForcedEqualities

/-! ### 3. Concrete non-degenerate DAG sanity witness -/

section SanityWitness

private inductive SampleDagVertex : Type
  | v0 | v1 | v2 | v3 | v4
  deriving DecidableEq

private local instance instQuiverSampleDagVertex : Quiver SampleDagVertex where
  Hom
    | .v0, .v1 | .v1, .v2 | .v2, .v4 | .v0, .v3 | .v3, .v4 => Unit
    | _, _ => PEmpty

private local instance instFintypeSampleDagVertex : Fintype SampleDagVertex :=
  ⟨{.v0, .v1, .v2, .v3, .v4}, fun x ↦ by cases x <;> simp⟩

private def sampleDagRk : SampleDagVertex → ℕ
  | .v0 => 0
  | .v1 => 1
  | .v2 => 2
  | .v3 => 1
  | .v4 => 3

private theorem sampleDag_forcedEqRel_witness :
    (¬ HasDirectedCycle SampleDagVertex) ∧
    (∀ z : SampleDagVertex, ∃ p : Path SampleDagVertex.v0 .v4, IsSimplePath p ∧ z ∈ p.vertices) ∧
    (∀ p : Path SampleDagVertex.v0 .v4, IsSimplePath p → p.length ≤ 3) ∧
    IsCriticalVertex SampleDagVertex.v0 .v4 3 .v1 ∧
    ¬ IsCriticalVertex SampleDagVertex.v0 .v4 3 .v3 ∧
    dagSourceRank SampleDagVertex.v0 .v1 = 1 ∧
    dagSourceRank SampleDagVertex.v0 .v3 = 1 ∧
    ¬ forcedEqRel SampleDagVertex.v0 .v4 3 .v1 .v3 := by
  have hrk : IsStrictlyIncreasing SampleDagVertex sampleDagRk := by
    rw [isStrictlyIncreasing_iff]
    rintro u v ⟨e⟩
    cases u <;> cases v <;> first | exact PEmpty.elim e | simp [sampleDagRk]
  have hacyc : ¬ HasDirectedCycle SampleDagVertex :=
    exists_strictlyIncreasing_iff.mp ⟨sampleDagRk, hrk⟩
  let e01 : SampleDagVertex.v0 ⟶ .v1 := ()
  let e12 : SampleDagVertex.v1 ⟶ .v2 := ()
  let e24 : SampleDagVertex.v2 ⟶ .v4 := ()
  let e03 : SampleDagVertex.v0 ⟶ .v3 := ()
  let e34 : SampleDagVertex.v3 ⟶ .v4 := ()
  let pA : Path SampleDagVertex.v0 .v4 := ((Path.nil.cons e01).cons e12).cons e24
  let pB : Path SampleDagVertex.v0 .v4 := (Path.nil.cons e03).cons e34
  have hconn : ∀ z : SampleDagVertex,
      ∃ p : Path SampleDagVertex.v0 .v4, IsSimplePath p ∧ z ∈ p.vertices := by
    intro z
    cases z with
    | v0 | v1 | v2 | v4 =>
      exact ⟨pA, isSimplePath_of_not_hasDirectedCycle pA hacyc, by simp [pA]⟩
    | v3 =>
      exact ⟨pB, isSimplePath_of_not_hasDirectedCycle pB hacyc, by simp [pB]⟩
  have hlen : ∀ p : Path SampleDagVertex.v0 .v4, IsSimplePath p → p.length ≤ 3 := fun p _ ↦ by
    simpa [sampleDagRk] using hrk.le_add_length_of_path p
  let p1 : Path SampleDagVertex.v0 .v1 := Path.nil.cons e01
  let p2 : Path SampleDagVertex.v1 .v4 := (Path.nil.cons e12).cons e24
  have hc1 : IsCriticalVertex SampleDagVertex.v0 .v4 3 .v1 :=
    (isCriticalVertex_of_comp_length_eq hacyc hlen (p₁ := p1) (p₂ := p2) rfl).1
  have hr1 : dagSourceRank SampleDagVertex.v0 .v1 = 1 :=
    (isCriticalVertex_of_comp_length_eq hacyc hlen (p₁ := p1) (p₂ := p2) rfl).2.1.symm
  have hr3 : dagSourceRank SampleDagVertex.v0 .v3 = 1 := by
    have hge : 1 ≤ dagSourceRank SampleDagVertex.v0 .v3 :=
      le_dagSourceRank_of_path hacyc (Path.nil.cons e03)
    have hle : dagSourceRank SampleDagVertex.v0 .v3 ≤ 1 := by
      obtain ⟨p, -, hp⟩ := exists_path_length_eq_dagSourceRank
        ((forall_exists_isSimplePath_mem_iff_reachable hacyc .v0 .v4).mp hconn .v3).1
      simpa [sampleDagRk, hp] using hrk.le_add_length_of_path p
    omega
  have hnc3 : ¬ IsCriticalVertex SampleDagVertex.v0 .v4 3 .v3 := by
    intro hc3
    let rkShift : SampleDagVertex → ℕ
      | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 2 | .v4 => 3
    have hf : IsAdmissibleMap SampleDagVertex 3 rkShift := by
      rw [isAdmissibleMap_iff, isStrictlyIncreasing_iff]
      refine ⟨fun v ↦ by cases v <;> simp [rkShift], ?_⟩
      rintro u v ⟨e⟩
      cases u <;> cases v <;> first | exact PEmpty.elim e | simp [rkShift]
    have heq := eq_dagSourceRank_of_isAdmissibleMap hacyc hconn hc3 hf
    simp [rkShift, hr3] at heq
  have hnot_eq : ¬ forcedEqRel SampleDagVertex.v0 .v4 3 .v1 .v3 := by
    rw [forcedEqRel_iff]
    rintro (h | ⟨_, hc3, _⟩)
    · cases h
    · exact hnc3 hc3
  exact ⟨hacyc, hconn, hlen, hc1, hnc3, hr1, hr3, hnot_eq⟩

end SanityWitness

end Papers.arxiv_2609_14349
