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

public import Mathlib.Order.Lattice.Nat
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic

import TauCeti.Combinatorics.Quiver.LoopPower

/-!
# Directed Cycles, Simple Paths, and Strictly Increasing Maps on Quivers

This module develops directed-walk, cycle, simple-path, and topological-numbering foundations on
arbitrary directed multigraphs modeled by Mathlib's `Quiver`, under standard Lean axioms:

1. **Directed cycles and simple paths**: directed cycles (`HasDirectedCycle`), equivalence with
   `TauCeti.Quiver.IsAcyclic`, vertex-simple paths (`IsSimplePath`), automatic simplicity in
   acyclic quivers, finite length bounds, walk shortening to simple paths, and reachability along
   simple `s`--`t` paths.
2. **Cycle walks**: unbounded-length `s`--`t` walks and repeated-edge `s`--`t` walks in the
   presence of a directed cycle when every vertex lies between `s` and `t`.
3. **Strictly increasing and admissible maps**: edge-monotone vertex maps
   (`IsStrictlyIncreasing`), bounded admissible maps (`IsAdmissibleMap`), injective topological
   numberings into `ℕ` on finite acyclic quivers, and the acyclicity criterion for strictly
   increasing maps.

## Main declarations

* `HasDirectedCycle`, `not_hasDirectedCycle_iff_isAcyclic`.
* `IsSimplePath`, `isSimplePath_nil`, `isSimplePath_of_not_hasDirectedCycle`,
  `length_lt_card_of_isSimplePath`, `exists_isSimplePath_length_le_of_path`,
  `exists_isSimplePath_of_path`, `exists_isSimplePath_mem_iff_nonempty`.
* `exists_walk_length_ge_of_hasDirectedCycle`, `exists_walk_repeating_hom_of_hasDirectedCycle`.
* `IsStrictlyIncreasing`, `IsAdmissibleMap`,
  `exists_injective_strictlyIncreasing_of_not_hasDirectedCycle`, `exists_strictlyIncreasing_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.14349`):
* `\label{sec:splicing}` (`\label{def:graph}`, `\label{lem:evaluation}`,
  `\label{cor:zero-criterion}`, `\label{cor:zero-derived}`): `HasDirectedCycle`,
  `IsSimplePath`, `IsStrictlyIncreasing`, `IsAdmissibleMap`,
  `exists_walk_length_ge_of_hasDirectedCycle`, `exists_strictlyIncreasing_iff`.
* `\label{sec:infinite}`: `exists_walk_repeating_hom_of_hasDirectedCycle`,
  `exists_injective_strictlyIncreasing_of_not_hasDirectedCycle`.
-/

public section

namespace Papers.arxiv_2609_14349

open _root_.Quiver

/-! ### 1. Directed cycles, simple paths, and cycle walks -/

section DirectedCycles

/-- A quiver has a directed cycle if some vertex admits a closed walk of length at least `1`. -/
def HasDirectedCycle (V : Type*) [Quiver V] : Prop :=
  ∃ (v : V) (c : Path v v), 1 ≤ c.length

/-- Defining equation for `HasDirectedCycle`. -/
theorem hasDirectedCycle_def (V : Type*) [Quiver V] :
    HasDirectedCycle V = ∃ (v : V) (c : Path v v), 1 ≤ c.length := (rfl)

/-- Characterization of `HasDirectedCycle` as existence of a nontrivial closed walk. -/
@[grind =]
theorem hasDirectedCycle_iff (V : Type*) [Quiver V] :
    HasDirectedCycle V ↔ ∃ (v : V) (c : Path v v), 1 ≤ c.length := Iff.rfl

/-- Absence of directed cycles coincides with `TauCeti.Quiver.IsAcyclic`. -/
theorem not_hasDirectedCycle_iff_isAcyclic {V : Type*} [Quiver V] :
    ¬ HasDirectedCycle V ↔ TauCeti.Quiver.IsAcyclic V := by
  rw [hasDirectedCycle_iff, TauCeti.Quiver.isAcyclic_iff_forall_not_length_pos]
  push Not
  constructor
  · intro h a p
    have := h a p
    omega
  · intro h v c
    have := h c
    omega

end DirectedCycles

section SimplePaths

variable {V : Type*} [Quiver V]

/-- A walk `p : Path u v` is a *simple path* if its vertex list has no duplicates. -/
def IsSimplePath {u v : V} (p : Path u v) : Prop :=
  p.vertices.Nodup

/-- Defining equation for `IsSimplePath`. -/
theorem isSimplePath_def {u v : V} (p : Path u v) :
    IsSimplePath p = p.vertices.Nodup := (rfl)

/-- Characterization of `IsSimplePath` by duplicate-freeness of its vertex list. -/
@[simp, grind =]
theorem isSimplePath_iff {u v : V} {p : Path u v} :
    IsSimplePath p ↔ p.vertices.Nodup := Iff.rfl

/-- The empty walk `Path.nil` is a simple path. -/
theorem isSimplePath_nil (u : V) : IsSimplePath (Path.nil : Path u u) := by
  simp

/-- In an acyclic quiver, every walk is a simple path. -/
theorem isSimplePath_of_not_hasDirectedCycle {u v : V} (p : Path u v)
    (hacyc : ¬ HasDirectedCycle V) : IsSimplePath p :=
  isSimplePath_iff.mpr ((not_hasDirectedCycle_iff_isAcyclic.mp hacyc).vertices_nodup p)

/-- A simple path in a finite quiver has length strictly less than the number of vertices. -/
theorem length_lt_card_of_isSimplePath [Fintype V] {u v : V} {p : Path u v}
    (hp : IsSimplePath p) : p.length < Fintype.card V := by
  classical
  have hle := List.Nodup.length_le_card (isSimplePath_iff.mp hp)
  rw [Path.vertices_length] at hle
  omega

private lemma exists_shorter_of_not_nodup {u v : V} (p : Path u v) (h : ¬ p.vertices.Nodup) :
    ∃ q : Path u v, q.length < p.length := by
  induction p with
  | nil => simp at h
  | @cons w z p' e ih =>
    rw [Path.vertices_cons, List.nodup_concat, not_and] at h
    by_cases hz : z ∈ p'.vertices
    · obtain ⟨p₁, p₂, hp'⟩ := p'.exists_eq_comp_of_mem_vertices hz
      have hlen := congrArg Path.length hp'
      rw [Path.length_comp] at hlen
      exact ⟨p₁, by rw [Path.length_cons]; omega⟩
    · obtain ⟨q', hq'⟩ := ih (h hz)
      exact ⟨q'.cons e, by rw [Path.length_cons, Path.length_cons]; omega⟩

/-- Every walk can be shortened to a simple path between the same endpoints. -/
theorem exists_isSimplePath_length_le_of_path {u v : V} (p : Path u v) :
    ∃ q : Path u v, IsSimplePath q ∧ q.length ≤ p.length := by
  suffices h : ∀ (n : ℕ) (p : Path u v), p.length = n →
      ∃ q : Path u v, IsSimplePath q ∧ q.length ≤ p.length from h p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro p hp
  by_cases hnd : p.vertices.Nodup
  · exact ⟨p, isSimplePath_iff.mpr hnd, le_rfl⟩
  · obtain ⟨q, hq⟩ := exists_shorter_of_not_nodup p hnd
    obtain ⟨r, hr_simp, hr_le⟩ := ih q.length (hp ▸ hq) q rfl
    exact ⟨r, hr_simp, hr_le.trans hq.le⟩

/-- Every walk has a simple path between the same endpoints. -/
theorem exists_isSimplePath_of_path {u v : V} (p : Path u v) :
    ∃ q : Path u v, IsSimplePath q :=
  let ⟨q, hq, _⟩ := exists_isSimplePath_length_le_of_path p
  ⟨q, hq⟩

/-- In an acyclic quiver, lying on a simple `s`--`t` path is equivalent to being reachable from
`s` and able to reach `t`. -/
theorem exists_isSimplePath_mem_iff_nonempty (hacyc : ¬ HasDirectedCycle V) {s t v : V} :
    (∃ p : Path s t, IsSimplePath p ∧ v ∈ p.vertices) ↔
      Nonempty (Path s v) ∧ Nonempty (Path v t) := by
  constructor
  · rintro ⟨p, -, hv⟩
    obtain ⟨p₁, p₂, -⟩ := p.exists_eq_comp_of_mem_vertices hv
    exact ⟨⟨p₁⟩, ⟨p₂⟩⟩
  · rintro ⟨⟨p₁⟩, ⟨p₂⟩⟩
    refine ⟨p₁.comp p₂, isSimplePath_of_not_hasDirectedCycle _ hacyc, ?_⟩
    rw [Path.vertices_comp, List.mem_append]
    exact Or.inr (Path.start_mem_vertices p₂)

end SimplePaths

section CycleWalks

variable {V : Type*} [Quiver V]

/-- If a quiver has a directed cycle and every vertex lies on an `s`--`t` walk, then there exist
`s`--`t` walks of arbitrarily large length. -/
theorem exists_walk_length_ge_of_hasDirectedCycle {s t : V} (hcyc : HasDirectedCycle V)
    (hreach : ∀ v : V, Nonempty (Path s v) ∧ Nonempty (Path v t)) (B : ℕ) :
    ∃ w : Path s t, B ≤ w.length := by
  obtain ⟨v, c, hc⟩ := hcyc
  obtain ⟨⟨p₁⟩, ⟨p₂⟩⟩ := hreach v
  refine ⟨(p₁.comp (c.loopPow B)).comp p₂, ?_⟩
  simp only [Path.length_comp, Path.length_loopPow]
  have hB : B ≤ B * c.length := Nat.le_mul_of_pos_right B hc
  omega

/-- If a quiver has a directed cycle and every vertex lies on an `s`--`t` walk, then some `s`--`t`
walk traverses the same edge twice. -/
theorem exists_walk_repeating_hom_of_hasDirectedCycle {s t : V} (hcyc : HasDirectedCycle V)
    (hreach : ∀ v : V, Nonempty (Path s v) ∧ Nonempty (Path v t)) :
    ∃ (w : Path s t) (a b : V) (e : a ⟶ b) (p₁ : Path s a) (p₂ : Path b a) (p₃ : Path b t),
      w = ((p₁.cons e).comp (p₂.cons e)).comp p₃ := by
  obtain ⟨v, c, hc⟩ := hcyc
  match c with
  | .nil => simp at hc
  | .cons (b := a) c' e =>
    obtain ⟨⟨p₁⟩, -⟩ := hreach a
    obtain ⟨-, ⟨p₃⟩⟩ := hreach v
    exact ⟨((p₁.cons e).comp (c'.cons e)).comp p₃, a, v, e, p₁, c', p₃, rfl⟩

end CycleWalks

/-! ### 2. Strictly increasing maps, admissible maps, and topological numbering -/

section StrictlyIncreasingAndAdmissible

/-- A vertex map `f : V → ℕ` is *strictly increasing* along edges if every arrow `u ⟶ v`
satisfies `f u < f v`. -/
def IsStrictlyIncreasing (V : Type*) [Quiver V] (f : V → ℕ) : Prop :=
  ∀ ⦃u v : V⦄, Nonempty (u ⟶ v) → f u < f v

/-- Defining equation for `IsStrictlyIncreasing`. -/
theorem isStrictlyIncreasing_def (V : Type*) [Quiver V] (f : V → ℕ) :
    IsStrictlyIncreasing V f = ∀ ⦃u v : V⦄, Nonempty (u ⟶ v) → f u < f v := (rfl)

/-- Characterization of `IsStrictlyIncreasing` by strict monotonicity along arrows. -/
@[grind =]
theorem isStrictlyIncreasing_iff (V : Type*) [Quiver V] (f : V → ℕ) :
    IsStrictlyIncreasing V f ↔ ∀ ⦃u v : V⦄, Nonempty (u ⟶ v) → f u < f v := Iff.rfl

/-- Applying strict monotonicity to an explicit arrow `e : u ⟶ v`. -/
theorem IsStrictlyIncreasing.apply_of_hom {V : Type*} [Quiver V] {f : V → ℕ}
    (hf : IsStrictlyIncreasing V f) {u v : V} (e : u ⟶ v) : f u < f v :=
  hf ⟨e⟩

/-- Along any walk `p : Path u v`, a strictly increasing map increases by at least `p.length`. -/
theorem IsStrictlyIncreasing.le_add_length_of_path {V : Type*} [Quiver V] {f : V → ℕ}
    (hf : IsStrictlyIncreasing V f) : ∀ {u v : V} (p : Path u v), f u + p.length ≤ f v
  | _, _, .nil => by simp
  | _, _, .cons p' e => by
    have ih := hf.le_add_length_of_path p'
    have he := hf.apply_of_hom e
    rw [Path.length_cons]
    omega

/-- A vertex map `f : V → ℕ` is *`m`-admissible* if every value is at most `m` and `f` strictly
increases along every arrow. -/
def IsAdmissibleMap (V : Type*) [Quiver V] (m : ℕ) (f : V → ℕ) : Prop :=
  (∀ v : V, f v ≤ m) ∧ IsStrictlyIncreasing V f

/-- Defining equation for `IsAdmissibleMap`. -/
theorem isAdmissibleMap_def (V : Type*) [Quiver V] (m : ℕ) (f : V → ℕ) :
    IsAdmissibleMap V m f = ((∀ v : V, f v ≤ m) ∧ IsStrictlyIncreasing V f) := (rfl)

/-- Characterization of `IsAdmissibleMap` as boundedness by `m` and strict monotonicity. -/
@[simp, grind =]
theorem isAdmissibleMap_iff (V : Type*) [Quiver V] (m : ℕ) (f : V → ℕ) :
    IsAdmissibleMap V m f ↔ (∀ v : V, f v ≤ m) ∧ IsStrictlyIncreasing V f := Iff.rfl

/-- An `m`-admissible map takes values at most `m`. -/
theorem IsAdmissibleMap.le {V : Type*} [Quiver V] {m : ℕ} {f : V → ℕ}
    (hf : IsAdmissibleMap V m f) (v : V) : f v ≤ m := hf.1 v

/-- An `m`-admissible map is strictly increasing along arrows. -/
theorem IsAdmissibleMap.isStrictlyIncreasing {V : Type*} [Quiver V] {m : ℕ} {f : V → ℕ}
    (hf : IsAdmissibleMap V m f) : IsStrictlyIncreasing V f := hf.2

private lemma exists_maxInLen_mem_of_not_hasDirectedCycle {V : Type*} [Finite V] [Quiver V]
    (hacyc : ¬ HasDirectedCycle V) (v : V) :
    let S : V → Set ℕ := fun w ↦ {k : ℕ | ∃ (u : V) (p : Path u w), p.length = k}
    (sSup (S v) ∈ S v) ∧ ∀ k ∈ S v, k ≤ sSup (S v) := by
  intro S
  let _ := Fintype.ofFinite V
  have hne : (S v).Nonempty := ⟨0, v, Path.nil, rfl⟩
  have hbdd : BddAbove (S v) := ⟨Fintype.card V, fun k ⟨_, p, hp⟩ ↦ by
    have hlt := length_lt_card_of_isSimplePath (isSimplePath_of_not_hasDirectedCycle p hacyc)
    omega⟩
  exact ⟨Nat.sSup_mem hne hbdd, fun k hk ↦ le_csSup hbdd hk⟩

/-- Every finite acyclic quiver admits an injective topological numbering into `ℕ` that strictly
increases along every arrow. -/
theorem exists_injective_strictlyIncreasing_of_not_hasDirectedCycle {V : Type*} [Finite V]
    [Quiver V] (hacyc : ¬ HasDirectedCycle V) :
    ∃ f : V → ℕ, Function.Injective f ∧ IsStrictlyIncreasing V f := by
  classical
  let _ := Fintype.ofFinite V
  let S : V → Set ℕ := fun w ↦ {k : ℕ | ∃ (u : V) (p : Path u w), p.length = k}
  let maxInLen : V → ℕ := fun w ↦ sSup (S w)
  let N : ℕ := Fintype.card V + 1
  let enc : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → ℕ := fun v ↦ maxInLen v * N + (enc v).1
  refine ⟨f, fun u v huv ↦ ?_, (isStrictlyIncreasing_iff V f).mpr fun u v ⟨e⟩ ↦ ?_⟩
  · have hu_lt : (enc u).1 < N := Nat.lt_succ_of_lt (enc u).isLt
    have hv_lt : (enc v).1 < N := Nat.lt_succ_of_lt (enc v).isLt
    have hmod := congrArg (· % N) huv
    dsimp [f] at hmod
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt] at hmod
    exact enc.injective (Fin.ext hmod)
  · obtain ⟨w, p, hp⟩ := (exists_maxInLen_mem_of_not_hasDirectedCycle hacyc u).1
    have hmem : maxInLen u + 1 ∈ S v := ⟨w, p.cons e, by rw [Path.length_cons, hp]⟩
    have hlt : maxInLen u + 1 ≤ maxInLen v :=
      (exists_maxInLen_mem_of_not_hasDirectedCycle hacyc v).2 _ hmem
    have hu_lt : (enc u).1 < N := Nat.lt_succ_of_lt (enc u).isLt
    have hmul : (maxInLen u + 1) * N ≤ maxInLen v * N := Nat.mul_le_mul_right N hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp [f]
    omega

/-- A finite quiver admits a strictly increasing numbering into `ℕ` if and only if it has no
directed cycle. -/
theorem exists_strictlyIncreasing_iff {V : Type*} [Finite V] [Quiver V] :
    (∃ f : V → ℕ, IsStrictlyIncreasing V f) ↔ ¬ HasDirectedCycle V := by
  constructor
  · rintro ⟨f, hf⟩ ⟨v, c, hc⟩
    have hle := hf.le_add_length_of_path c
    omega
  · intro hacyc
    obtain ⟨f, -, hf⟩ := exists_injective_strictlyIncreasing_of_not_hasDirectedCycle hacyc
    exact ⟨f, hf⟩

end StrictlyIncreasingAndAdmissible

end Papers.arxiv_2609_14349
