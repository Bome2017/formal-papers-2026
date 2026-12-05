module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Grundy
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Core Definitions for Directed 3-Torus Hamilton Decompositions

This module introduces the foundational objects for formalizing SangHyun Park's paper
*"Hamilton decompositions of the directed 3-torus: a return-map and odometer view"*
(`arXiv:2603.24708`), under standard Lean axioms:

1. **Vertices, coordinate bumps, and the directed 3-torus $D_3(m)$**:
   `Vertex m`, coordinate bump maps (`bumpI`, `bumpJ`, `bumpK`, `bumpDir`), the digraph
   `d3Torus m`, its Cayley representation `d3TorusCayley m` with isomorphism `d3TorusCayleyIso m`,
   and its Cartesian-sum isomorphisms `d3TorusCartesianIso` and `d3TorusCartesianSumIso` for
   `1 ≤ m`.
2. **Single-cycle maps and directed Hamilton decompositions**:
   `IsSingleCycle` with its cycle, orbit-count, cyclic-parametrization, conjugation, and
   reachability API; `IsDirectedHamiltonCycleSubdigraph` bridged to
   `Digraph.HasDirectedHamiltonCycle`, `Digraph.IsDirectedCycle`, and digraph isomorphisms; and
   `HasDirectedHamiltonDecomp` with isomorphism invariance.
3. **Direction assignments and arc-colorings**:
   `IsDirectionAssignment`, `DirectionAssignment` (modeled as a `Subtype`), `IsColoringMaps`,
   `Coloring` (modeled as a `Subtype`), `Coloring.IsHamilton`, `Coloring.IsHamiltonDecomp`,
   and bridges from single-cycle colorings and direction assignments to
   `HasDirectedHamiltonDecomp (d3Torus m)`.
4. **Canonical coloring, Kempe maps and swaps, layer return maps, and the standard odometer**:
   `canonicalDir`, `canonicalColoring`, `kempeMap`, `IsUnionOfCycles`, `kempeSwapFun`,
   the layer function `layerS`, layer planes `plane`, the layer-zero parametrization `p0Param`,
   the `m`-step return map `returnMap`, and the two-dimensional odometer `odometer`.

## Main declarations

- `Papers.arxiv_2603_24708.Vertex`, `bumpI`, `bumpJ`, `bumpK`, `bumpDir`,
  `d3Torus`, `d3TorusCayley`, `d3TorusCayleyIso`, `d3TorusCartesianIso`,
  `d3TorusCartesianSumIso`
- `Papers.arxiv_2603_24708.IsSingleCycle`, `IsDirectedHamiltonCycleSubdigraph`,
  `HasDirectedHamiltonDecomp`, `isDirectedHamiltonCycleSubdigraph_of_isSingleCycle_perm`
- `Papers.arxiv_2603_24708.IsDirectionAssignment`, `DirectionAssignment`,
  `IsColoringMaps`, `Coloring`, `DirectionAssignment.toColoring`,
  `Coloring.hasDirectedHamiltonDecomp`,
  `DirectionAssignment.hasDirectedHamiltonDecomp_of_singleCycle`
- `Papers.arxiv_2603_24708.canonicalDir`, `canonicalColoring`, `kempeMap`,
  `IsUnionOfCycles`, `kempeSwapFun`, `layerS`, `plane`, `p0Param`, `returnMap`, `odometer`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Introduction (`\label{sec:prelim}` setup): `Vertex`, `bumpI`, `bumpJ`, `bumpK`, `bumpDir`,
    `d3Torus`, `d3TorusCayley`, `d3TorusCayleyIso`, `d3TorusCartesianIso`,
    `d3TorusCartesianSumIso`, `HasDirectedHamiltonDecomp`.
  - Arc-colorings and direction assignments: `IsSingleCycle`, `IsColoringMaps`, `Coloring`,
    `Coloring.IsHamilton`, `Coloring.IsHamiltonDecomp`, `IsDirectionAssignment`,
    `DirectionAssignment`, `canonicalDir`, `canonicalColoring`.
  - Kempe maps and swaps: `kempeMap`, `IsUnionOfCycles`, `kempeSwapFun`.
  - Layer function, return maps, and odometer: `layerS`, `plane`, `p0Param`, `returnMap`,
    `odometer`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Vertices, Coordinate Bumps, and `D₃(m)` -/

section Torus

/-- The vertex set $(\mathbb{Z}_m)^3$ of the directed 3-torus $D_3(m)$. -/
abbrev Vertex (m : ℕ) := ZMod m × ZMod m × ZMod m

/-- Increment the first coordinate of a torus vertex by `1` modulo `m`. -/
def bumpI {m : ℕ} (v : Vertex m) : Vertex m :=
  (v.1 + 1, v.2.1, v.2.2)

/-- Definitional unfolding of `bumpI`. -/
lemma bumpI_def {m : ℕ} (v : Vertex m) : bumpI v = (v.1 + 1, v.2.1, v.2.2) := rfl

/-- Increment the second coordinate of a torus vertex by `1` modulo `m`. -/
def bumpJ {m : ℕ} (v : Vertex m) : Vertex m :=
  (v.1, v.2.1 + 1, v.2.2)

/-- Definitional unfolding of `bumpJ`. -/
lemma bumpJ_def {m : ℕ} (v : Vertex m) : bumpJ v = (v.1, v.2.1 + 1, v.2.2) := rfl

/-- Increment the third coordinate of a torus vertex by `1` modulo `m`. -/
def bumpK {m : ℕ} (v : Vertex m) : Vertex m :=
  (v.1, v.2.1, v.2.2 + 1)

/-- Definitional unfolding of `bumpK`. -/
lemma bumpK_def {m : ℕ} (v : Vertex m) : bumpK v = (v.1, v.2.1, v.2.2 + 1) := rfl

/-- Increment coordinate `c : Fin 3` of a torus vertex `v` by `1` modulo `m`. -/
def bumpDir {m : ℕ} (c : Fin 3) (v : Vertex m) : Vertex m :=
  match c.val with
  | 0 => bumpI v
  | 1 => bumpJ v
  | _ => bumpK v

/-- Definitional unfolding of `bumpDir`. -/
lemma bumpDir_def {m : ℕ} (c : Fin 3) (v : Vertex m) :
    bumpDir c v = match c.val with | 0 => bumpI v | 1 => bumpJ v | _ => bumpK v := rfl

/-- Direction `0` bumps the first coordinate. -/
@[simp, grind =] theorem bumpDir_zero {m : ℕ} (v : Vertex m) : bumpDir 0 v = bumpI v := rfl

/-- Direction `1` bumps the second coordinate. -/
@[simp, grind =] theorem bumpDir_one {m : ℕ} (v : Vertex m) : bumpDir 1 v = bumpJ v := rfl

/-- Direction `2` bumps the third coordinate. -/
@[simp, grind =] theorem bumpDir_two {m : ℕ} (v : Vertex m) : bumpDir 2 v = bumpK v := rfl

private lemma zmod_one_ne_zero {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma add_one_ne_self {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) : x + 1 ≠ x := fun h ↦
  zmod_one_ne_zero hm (add_left_cancel (h.trans (add_zero x).symm))

/-- For `2 ≤ m`, distinct bump directions from any vertex produce distinct neighbors. -/
theorem bumpDir_ne_of_ne {m : ℕ} (hm : 2 ≤ m) {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) (v : Vertex m) :
    bumpDir c₁ v ≠ bumpDir c₂ v := by
  fin_cases c₁ <;> fin_cases c₂
  · exact (hc rfl).elim
  · exact fun h ↦ add_one_ne_self hm v.1 (congrArg Prod.fst h)
  · exact fun h ↦ add_one_ne_self hm v.1 (congrArg Prod.fst h)
  · exact fun h ↦ add_one_ne_self hm v.1 (congrArg Prod.fst h).symm
  · exact (hc rfl).elim
  · exact fun h ↦ add_one_ne_self hm v.2.1 (congrArg (fun p : Vertex m ↦ p.2.1) h)
  · exact fun h ↦ add_one_ne_self hm v.1 (congrArg Prod.fst h).symm
  · exact fun h ↦ add_one_ne_self hm v.2.1 (congrArg (fun p : Vertex m ↦ p.2.1) h).symm
  · exact (hc rfl).elim

/-- For `2 ≤ m`, the direction-to-neighbor map `c ↦ bumpDir c v` is injective at every vertex. -/
theorem bumpDir_injective_dir {m : ℕ} (hm : 2 ≤ m) (v : Vertex m) :
    Function.Injective (fun c : Fin 3 ↦ bumpDir c v) := fun _ _ hEq ↦
  by_contra fun hne ↦ bumpDir_ne_of_ne hm hne v hEq

/-- For every direction `c : Fin 3`, the vertex map `v ↦ bumpDir c v` is injective. -/
theorem bumpDir_injective_vertex {m : ℕ} (c : Fin 3) :
    Function.Injective (bumpDir (m := m) c) := by
  intro u v h
  fin_cases c
  · change (u.1 + 1, u.2.1, u.2.2) = (v.1 + 1, v.2.1, v.2.2) at h
    rw [Prod.mk.injEq, Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) (Prod.ext h.2.1 h.2.2)
  · change (u.1, u.2.1 + 1, u.2.2) = (v.1, v.2.1 + 1, v.2.2) at h
    rw [Prod.mk.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (add_right_cancel h.2.1) h.2.2)
  · change (u.1, u.2.1, u.2.2 + 1) = (v.1, v.2.1, v.2.2 + 1) at h
    rw [Prod.mk.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (add_right_cancel h.2.2))

/-- For every direction `c : Fin 3`, the vertex map `v ↦ bumpDir c v` is bijective. -/
theorem bumpDir_bijective_vertex {m : ℕ} (c : Fin 3) :
    Function.Bijective (bumpDir (m := m) c) := by
  refine ⟨bumpDir_injective_vertex c, fun v ↦ ?_⟩
  fin_cases c
  · exact ⟨(v.1 - 1, v.2.1, v.2.2), by simp [bumpI]⟩
  · exact ⟨(v.1, v.2.1 - 1, v.2.2), by simp [bumpJ]⟩
  · exact ⟨(v.1, v.2.1, v.2.2 - 1), by simp [bumpK]⟩

/-- The directed 3-torus $D_3(m)$ on $(\mathbb{Z}_m)^3$, with arcs `u → bumpI u`, `u → bumpJ u`,
and `u → bumpK u`. -/
def d3Torus (m : ℕ) : Digraph (Vertex m) where
  Adj u v := v = bumpI u ∨ v = bumpJ u ∨ v = bumpK u

/-- Definitional unfolding of `d3Torus`. -/
lemma d3Torus_def (m : ℕ) :
    d3Torus m = ⟨fun u v ↦ v = bumpI u ∨ v = bumpJ u ∨ v = bumpK u⟩ := rfl

/-- Adjacency characterization for `d3Torus`. -/
@[simp, grind =] theorem d3Torus_adj {m : ℕ} (u v : Vertex m) :
    (d3Torus m).Adj u v ↔ v = bumpI u ∨ v = bumpJ u ∨ v = bumpK u := .rfl

/-- A pair `(u, v)` is an arc of `d3Torus m` iff `v = bumpDir c u` for some `c : Fin 3`. -/
theorem d3Torus_adj_iff_exists_dir {m : ℕ} (u v : Vertex m) :
    (d3Torus m).Adj u v ↔ ∃ c : Fin 3, v = bumpDir c u := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · fin_cases c
    · exact .inl hc
    · exact .inr (.inl hc)
    · exact .inr (.inr hc)

/-- For `2 ≤ m`, the directed 3-torus `d3Torus m` is loopless. -/
theorem isLoopless_d3Torus {m : ℕ} (hm : 2 ≤ m) : (d3Torus m).IsLoopless := by
  intro u hu
  rcases hu with h | h | h
  · exact add_one_ne_self hm u.1 (congrArg Prod.fst h).symm
  · exact add_one_ne_self hm u.2.1 (congrArg (fun p : Vertex m ↦ p.2.1) h).symm
  · exact add_one_ne_self hm u.2.2 (congrArg (fun p : Vertex m ↦ p.2.2) h).symm

/-- The Cayley digraph realization of $D_3(m)$ on `Multiplicative (Vertex m)` with the three
standard coordinate generators. -/
def d3TorusCayley (m : ℕ) : Digraph (Multiplicative (Vertex m)) :=
  Digraph.cayley (Multiplicative (Vertex m))
    {Multiplicative.ofAdd (1, 0, 0), Multiplicative.ofAdd (0, 1, 0),
      Multiplicative.ofAdd (0, 0, 1)}

/-- Definitional unfolding of `d3TorusCayley`. -/
lemma d3TorusCayley_def (m : ℕ) :
    d3TorusCayley m = Digraph.cayley (Multiplicative (Vertex m))
      {Multiplicative.ofAdd (1, 0, 0), Multiplicative.ofAdd (0, 1, 0),
        Multiplicative.ofAdd (0, 0, 1)} := rfl

/-- Adjacency characterization for `d3TorusCayley`. -/
@[simp, grind =] theorem d3TorusCayley_adj {m : ℕ} (x y : Multiplicative (Vertex m)) :
    (d3TorusCayley m).Adj x y ↔
      x⁻¹ * y = Multiplicative.ofAdd (1, 0, 0) ∨
        x⁻¹ * y = Multiplicative.ofAdd (0, 1, 0) ∨
        x⁻¹ * y = Multiplicative.ofAdd (0, 0, 1) := by
  simp only [d3TorusCayley, Digraph.cayley_adj, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Canonical digraph isomorphism between `d3Torus m` and its Cayley form `d3TorusCayley m`. -/
def d3TorusCayleyIso (m : ℕ) : (d3Torus m).Iso (d3TorusCayley m) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := by
    intro u v
    simp only [d3TorusCayley_adj, ← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv,
      toAdd_ofAdd, neg_add_eq_iff_eq_add, d3Torus_adj]
    have hI : u + (1, 0, 0) = bumpI u := by
      ext <;> simp [bumpI]
    have hJ : u + (0, 1, 0) = bumpJ u := by
      ext <;> simp [bumpJ]
    have hK : u + (0, 0, 1) = bumpK u := by
      ext <;> simp [bumpK]
    rw [hI, hJ, hK]

/-- Evaluation of `d3TorusCayleyIso` sends `u` to `Multiplicative.ofAdd u`. -/
@[simp] theorem d3TorusCayleyIso_apply (m : ℕ) (u : Vertex m) :
    d3TorusCayleyIso m u = Multiplicative.ofAdd u := rfl

/-- Evaluation of `(d3TorusCayleyIso m).symm` sends `x` to `Multiplicative.toAdd x`. -/
@[simp] theorem d3TorusCayleyIso_symm_apply (m : ℕ) (x : Multiplicative (Vertex m)) :
    (d3TorusCayleyIso m).symm x = Multiplicative.toAdd x := rfl

private lemma directedCycle_adj_finEquiv_symm {m : ℕ} [NeZero m] (x y : ZMod m) :
    (Digraph.directedCycle m).Adj ((ZMod.finEquiv m).symm x) ((ZMod.finEquiv m).symm y) ↔
      y = x + 1 := by
  rw [Digraph.directedCycle_adj]
  have hval : ∀ z : ZMod m, ((ZMod.finEquiv m).symm z).val = z.val := by
    intro z
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ _ => rfl
  rw [hval, hval]
  have hx1 : (x + 1).val = (x.val + 1) % m := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rw [← hx1, (ZMod.val_injective m).eq_iff, eq_comm]

/-- Canonical digraph isomorphism between `d3Torus m` and the 3-fold indexed Cartesian sum
`Digraph.piCartesianSum (fun _ : Fin 3 ↦ Digraph.directedCycle m)` when `1 ≤ m`. -/
def d3TorusCartesianIso (m : ℕ) (hm : 1 ≤ m) :
    (d3Torus m).Iso (Digraph.piCartesianSum (fun _ : Fin 3 ↦ Digraph.directedCycle m)) :=
  have : NeZero m := ⟨by omega⟩
  { toFun := fun v i ↦ match i with
      | 0 => (ZMod.finEquiv m).symm v.1
      | 1 => (ZMod.finEquiv m).symm v.2.1
      | 2 => (ZMod.finEquiv m).symm v.2.2
    invFun := fun f ↦ (ZMod.finEquiv m (f 0), ZMod.finEquiv m (f 1), ZMod.finEquiv m (f 2))
    left_inv := fun v ↦ Prod.ext ((ZMod.finEquiv m).apply_symm_apply v.1)
      (Prod.ext ((ZMod.finEquiv m).apply_symm_apply v.2.1)
        ((ZMod.finEquiv m).apply_symm_apply v.2.2))
    right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> simp
    map_rel_iff' := by
      intro u v
      simp only [Equiv.coe_fn_mk, Digraph.piCartesianSum_adj, d3Torus_adj]
      constructor
      · rintro ⟨i, hi, hrest⟩
        fin_cases i
        · have h1 : v.1 = u.1 + 1 := (directedCycle_adj_finEquiv_symm u.1 v.1).mp hi
          have h2 : v.2.1 = u.2.1 := (ZMod.finEquiv m).symm.injective (hrest 1 (by decide))
          have h3 : v.2.2 = u.2.2 := (ZMod.finEquiv m).symm.injective (hrest 2 (by decide))
          exact .inl (Prod.ext h1 (Prod.ext h2 h3))
        · have h2 : v.2.1 = u.2.1 + 1 := (directedCycle_adj_finEquiv_symm u.2.1 v.2.1).mp hi
          have h1 : v.1 = u.1 := (ZMod.finEquiv m).symm.injective (hrest 0 (by decide))
          have h3 : v.2.2 = u.2.2 := (ZMod.finEquiv m).symm.injective (hrest 2 (by decide))
          exact .inr (.inl (Prod.ext h1 (Prod.ext h2 h3)))
        · have h3 : v.2.2 = u.2.2 + 1 := (directedCycle_adj_finEquiv_symm u.2.2 v.2.2).mp hi
          have h1 : v.1 = u.1 := (ZMod.finEquiv m).symm.injective (hrest 0 (by decide))
          have h2 : v.2.1 = u.2.1 := (ZMod.finEquiv m).symm.injective (hrest 1 (by decide))
          exact .inr (.inr (Prod.ext h1 (Prod.ext h2 h3)))
      · rintro (rfl | rfl | rfl)
        · refine ⟨0, (directedCycle_adj_finEquiv_symm u.1 (u.1 + 1)).mpr rfl, fun j hj ↦ ?_⟩
          fin_cases j <;> simp_all [bumpI]
        · refine ⟨1, (directedCycle_adj_finEquiv_symm u.2.1 (u.2.1 + 1)).mpr rfl, fun j hj ↦ ?_⟩
          fin_cases j <;> simp_all [bumpJ]
        · refine ⟨2, (directedCycle_adj_finEquiv_symm u.2.2 (u.2.2 + 1)).mpr rfl, fun j hj ↦ ?_⟩
          fin_cases j <;> simp_all [bumpK] }

/-- Evaluation of `d3TorusCartesianIso` on a vertex `v` and coordinate `i`. -/
@[simp] theorem d3TorusCartesianIso_apply (m : ℕ) (hm : 1 ≤ m) (v : Vertex m) (i : Fin 3) :
    d3TorusCartesianIso m hm v i =
      have : NeZero m := ⟨by omega⟩
      match i with
      | 0 => (ZMod.finEquiv m).symm v.1
      | 1 => (ZMod.finEquiv m).symm v.2.1
      | 2 => (ZMod.finEquiv m).symm v.2.2 := rfl

/-- Canonical digraph isomorphism between `d3Torus m` and the iterated binary Cartesian sum
`C_m □ (C_m □ C_m)` when `1 ≤ m`. -/
def d3TorusCartesianSumIso (m : ℕ) (hm : 1 ≤ m) :
    (d3Torus m).Iso
      ((Digraph.directedCycle m).cartesianSum
        ((Digraph.directedCycle m).cartesianSum (Digraph.directedCycle m))) :=
  have : NeZero m := ⟨by omega⟩
  { toFun := fun v ↦
      ((ZMod.finEquiv m).symm v.1, (ZMod.finEquiv m).symm v.2.1, (ZMod.finEquiv m).symm v.2.2)
    invFun := fun p ↦ (ZMod.finEquiv m p.1, ZMod.finEquiv m p.2.1, ZMod.finEquiv m p.2.2)
    left_inv := fun v ↦ Prod.ext ((ZMod.finEquiv m).apply_symm_apply v.1)
      (Prod.ext ((ZMod.finEquiv m).apply_symm_apply v.2.1)
        ((ZMod.finEquiv m).apply_symm_apply v.2.2))
    right_inv := fun p ↦ Prod.ext ((ZMod.finEquiv m).symm_apply_apply p.1)
      (Prod.ext ((ZMod.finEquiv m).symm_apply_apply p.2.1)
        ((ZMod.finEquiv m).symm_apply_apply p.2.2))
    map_rel_iff' := by
      intro u v
      simp only [Equiv.coe_fn_mk, Digraph.cartesianSum_adj, directedCycle_adj_finEquiv_symm,
        (ZMod.finEquiv m).symm.injective.eq_iff, Prod.mk.injEq, d3Torus_adj, bumpI, bumpJ, bumpK]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩)
        · exact .inl (Prod.ext h1 (Prod.ext h2.symm h3.symm))
        · exact .inr (.inl (Prod.ext h1.symm (Prod.ext h2 h3.symm)))
        · exact .inr (.inr (Prod.ext h1.symm (Prod.ext h2.symm h3)))
      · rintro (rfl | rfl | rfl)
        · exact .inl ⟨rfl, rfl, rfl⟩
        · exact .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩
        · exact .inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩ }

/-- Evaluation of `d3TorusCartesianSumIso` on a vertex `v`. -/
@[simp] theorem d3TorusCartesianSumIso_apply (m : ℕ) (hm : 1 ≤ m) (v : Vertex m) :
    d3TorusCartesianSumIso m hm v =
      have : NeZero m := ⟨by omega⟩
      ((ZMod.finEquiv m).symm v.1, (ZMod.finEquiv m).symm v.2.1,
        (ZMod.finEquiv m).symm v.2.2) := rfl

end Torus

/-! ### 2. Single-Cycle Maps and Directed Hamilton Decompositions -/

section SingleCycleAndDecomp

/-- A map `f : α → α` is a single cycle on `α` if it is bijective and every two elements of `α`
lie in the same cycle of `Equiv.ofBijective f hf`. -/
def IsSingleCycle {α : Type*} (f : α → α) : Prop :=
  ∃ hf : Function.Bijective f, ∀ x y : α, Equiv.Perm.SameCycle (Equiv.ofBijective f hf) x y

/-- Definitional unfolding of `IsSingleCycle`. -/
lemma isSingleCycle_def {α : Type*} (f : α → α) :
    IsSingleCycle f =
      ∃ hf : Function.Bijective f,
        ∀ x y : α, Equiv.Perm.SameCycle (Equiv.ofBijective f hf) x y := rfl

/-- Characterization of `IsSingleCycle`. -/
@[simp, grind =] theorem isSingleCycle_iff {α : Type*} {f : α → α} :
    IsSingleCycle f ↔
      ∃ hf : Function.Bijective f,
        ∀ x y : α, Equiv.Perm.SameCycle (Equiv.ofBijective f hf) x y := .rfl

/-- Characterization of `IsSingleCycle` for a permutation `σ : Equiv.Perm α`. -/
theorem isSingleCycle_perm_iff {α : Type*} (σ : Equiv.Perm α) :
    IsSingleCycle (σ : α → α) ↔ ∀ x y : α, σ.SameCycle x y := by
  have hEq : ∀ hf : Function.Bijective (σ : α → α),
      (Equiv.ofBijective (σ : α → α) hf : Equiv.Perm α) = σ :=
    fun _ ↦ Equiv.ext fun _ ↦ rfl
  exact ⟨fun ⟨hf, hsc⟩ x y ↦ hEq hf ▸ hsc x y,
    fun hsc ↦ ⟨σ.bijective, fun x y ↦ (hEq σ.bijective).symm ▸ hsc x y⟩⟩

/-- Every single-cycle map is bijective. -/
theorem IsSingleCycle.bijective {α : Type*} {f : α → α} (h : IsSingleCycle f) :
    Function.Bijective f := h.1

/-- Any two elements lie in the same cycle of a single-cycle map. -/
theorem IsSingleCycle.sameCycle {α : Type*} {f : α → α} (h : IsSingleCycle f) (x y : α) :
    Equiv.Perm.SameCycle (Equiv.ofBijective f h.bijective) x y := h.2 x y

/-- A single-cycle map acts as a cycle on `Set.univ`. -/
theorem IsSingleCycle.isCycleOn {α : Type*} {f : α → α} (h : IsSingleCycle f) :
    Equiv.Perm.IsCycleOn (Equiv.ofBijective f h.bijective) Set.univ :=
  ⟨h.bijective.bijOn_univ, fun x _ y _ ↦ h.sameCycle x y⟩

/-- On a finite type of cardinality at least `2`, a single-cycle map yields an `Equiv.Perm.IsCycle`
permutation. -/
theorem IsSingleCycle.isCycle {α : Type*} [Fintype α] (hcard : 2 ≤ Fintype.card α) {f : α → α}
    (h : IsSingleCycle f) : Equiv.Perm.IsCycle (Equiv.ofBijective f h.bijective) := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  refine ⟨x, fun hfx ↦ hxy (Equiv.Perm.SameCycle.eq_of_left (h.sameCycle x y) hfx),
    fun z _ ↦ h.sameCycle x z⟩

/-- A single-cycle map on a nonempty type has orbit count equal to `1`. -/
theorem IsSingleCycle.orbitCount_eq_one {α : Type*} [Nonempty α] {f : α → α}
    (h : IsSingleCycle f) :
    TauCeti.orbitCount (Equiv.ofBijective f h.bijective) = 1 :=
  TauCeti.orbitCount_eq_one_of_forall_sameCycle h.sameCycle

/-- Every single-cycle map on a finite nonempty type `α` admits a cyclic parametrization
`ψ : ZMod (Fintype.card α) ≃ α` satisfying `f (ψ t) = ψ (t + 1)`. -/
theorem IsSingleCycle.exists_zmod_equiv {α : Type*} [Fintype α] [Nonempty α] {f : α → α}
    (h : IsSingleCycle f) :
    ∃ ψ : ZMod (Fintype.card α) ≃ α, ∀ t : ZMod (Fintype.card α), f (ψ t) = ψ (t + 1) := by
  classical
  let σ : Equiv.Perm α := Equiv.ofBijective f h.bijective
  have hcyc : σ.IsCycleOn (Finset.univ : Finset α) := by
    simpa [Finset.coe_univ] using h.isCycleOn
  let x₀ : α := Classical.arbitrary α
  have hx₀ : x₀ ∈ (Finset.univ : Finset α) := Finset.mem_univ x₀
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  let g : ZMod (Fintype.card α) → α := fun t ↦ (σ ^ t.val) x₀
  have hginj : Function.Injective g := fun t₁ t₂ hEq ↦ by
    have h1 : t₁.val ∈ Set.Iio (Finset.univ : Finset α).card := by
      simpa using ZMod.val_lt t₁
    have h2 : t₂.val ∈ Set.Iio (Finset.univ : Finset α).card := by
      simpa using ZMod.val_lt t₂
    exact ZMod.val_injective _ (hcyc.injOn_pow_apply hx₀ h1 h2 hEq)
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, ZMod.card _⟩
  refine ⟨Equiv.ofBijective g hgbij, fun t ↦ ?_⟩
  change σ ((σ ^ t.val) x₀) = (σ ^ (t + 1).val) x₀
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  refine (hcyc.pow_apply_eq_pow_apply hx₀).mpr ?_
  rw [Finset.card_univ, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  exact (Nat.mod_modEq (t.val + 1) (Fintype.card α)).symm

/-- Conjugation by an equivalence `e : α ≃ β` preserves and reflects `IsSingleCycle`. -/
theorem isSingleCycle_conj_iff {α β : Type*} (e : α ≃ β) (f : α → α) :
    IsSingleCycle (e ∘ f ∘ e.symm) ↔ IsSingleCycle f := by
  have hbij_iff : Function.Bijective (e ∘ f ∘ e.symm) ↔ Function.Bijective f :=
    ⟨fun h ↦ by
      have h1 : f = e.symm ∘ (e ∘ f ∘ e.symm) ∘ e := by ext x; simp
      rw [h1]
      exact e.symm.bijective.comp (h.comp e.bijective),
     fun h ↦ e.bijective.comp (h.comp e.symm.bijective)⟩
  refine ⟨fun ⟨hb, hsc⟩ ↦ ⟨hbij_iff.mp hb, fun x y ↦ ?_⟩,
    fun ⟨hb, hsc⟩ ↦ ⟨hbij_iff.mpr hb, fun x y ↦ ?_⟩⟩
  · let σ₁ : Equiv.Perm β := Equiv.ofBijective (e ∘ f ∘ e.symm) hb
    let σ₂ : Equiv.Perm α := Equiv.ofBijective f (hbij_iff.mp hb)
    have hEq : σ₁ = e.permCongr σ₂ := by ext z; simp [σ₁, σ₂]
    have hxy : σ₁.SameCycle (e x) (e y) := hsc (e x) (e y)
    rw [hEq, Equiv.Perm.sameCycle_permCongr] at hxy
    exact hxy
  · let σ₁ : Equiv.Perm β := Equiv.ofBijective (e ∘ f ∘ e.symm) (hbij_iff.mpr hb)
    let σ₂ : Equiv.Perm α := Equiv.ofBijective f hb
    have hEq : σ₁ = e.permCongr σ₂ := by ext z; simp [σ₁, σ₂]
    change σ₁.SameCycle x y
    rw [hEq, Equiv.Perm.sameCycle_permCongr_iff]
    exact hsc (e.symm x) (e.symm y)

/-- Conjugating a single-cycle map by an equivalence produces a single-cycle map. -/
theorem IsSingleCycle.conj {α β : Type*} (e : α ≃ β) {f : α → α} (hf : IsSingleCycle f) :
    IsSingleCycle (e ∘ f ∘ e.symm) :=
  (isSingleCycle_conj_iff e f).mpr hf

/-- On a finite type `α`, if every element `y` is reachable from every element `x` by some
iterate `(f^[k]) x = y`, then `f` is a single cycle. -/
theorem isSingleCycle_of_forall_exists_iterate {α : Type*} [Finite α] {f : α → α}
    (h : ∀ x y : α, ∃ k : ℕ, (f^[k]) x = y) : IsSingleCycle f := by
  have hbij : Function.Bijective f := by
    by_cases hsub : Subsingleton α
    · refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩
    · rw [not_subsingleton_iff_nontrivial] at hsub
      have hsurj : Function.Surjective f := fun y ↦ by
        obtain ⟨x, hxy⟩ := exists_ne y
        obtain ⟨k, hk⟩ := h x y
        cases k with
        | zero => exact (hxy hk).elim
        | succ k => exact ⟨(f^[k]) x, by simpa [Function.iterate_succ_apply'] using hk⟩
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨hbij, fun x y ↦ ?_⟩
  obtain ⟨k, hk⟩ := h x y
  exact ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hk⟩

/-- On a finite type, any two elements under a single-cycle map are connected by a natural
iterate. -/
theorem IsSingleCycle.exists_iterate_eq {α : Type*} [Finite α] {f : α → α}
    (h : IsSingleCycle f) (x y : α) : ∃ k : ℕ, (f^[k]) x = y := by
  obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (h.sameCycle x y)
  exact ⟨k, by simpa [Equiv.Perm.coe_pow] using hk⟩

/-- A finite digraph `H` is a directed Hamilton cycle subdigraph if its arcs are precisely those
of a single directed cycle visiting all vertices of `V`. -/
def IsDirectedHamiltonCycleSubdigraph {V : Type*} [Fintype V] (H : Digraph V) : Prop :=
  ∃ ψ : ZMod (Fintype.card V) ≃ V,
    ∀ u v : V, H.Adj u v ↔ ∃ t : ZMod (Fintype.card V), u = ψ t ∧ v = ψ (t + 1)

/-- Definitional unfolding of `IsDirectedHamiltonCycleSubdigraph`. -/
lemma isDirectedHamiltonCycleSubdigraph_def {V : Type*} [Fintype V] (H : Digraph V) :
    IsDirectedHamiltonCycleSubdigraph H =
      ∃ ψ : ZMod (Fintype.card V) ≃ V,
        ∀ u v : V, H.Adj u v ↔ ∃ t : ZMod (Fintype.card V), u = ψ t ∧ v = ψ (t + 1) := rfl

/-- Characterization of `IsDirectedHamiltonCycleSubdigraph`. -/
@[simp, grind =] theorem isDirectedHamiltonCycleSubdigraph_iff {V : Type*} [Fintype V]
    {H : Digraph V} :
    IsDirectedHamiltonCycleSubdigraph H ↔
      ∃ ψ : ZMod (Fintype.card V) ≃ V,
        ∀ u v : V, H.Adj u v ↔ ∃ t : ZMod (Fintype.card V), u = ψ t ∧ v = ψ (t + 1) := .rfl

/-- Every directed Hamilton cycle subdigraph has a directed Hamilton cycle. -/
theorem IsDirectedHamiltonCycleSubdigraph.hasDirectedHamiltonCycle {V : Type*} [Fintype V]
    {H : Digraph V} (hH : IsDirectedHamiltonCycleSubdigraph H) :
    H.HasDirectedHamiltonCycle := by
  obtain ⟨ψ, hψ⟩ := hH
  exact Digraph.hasDirectedHamiltonCycle_iff.mpr
    ⟨ψ, fun t ↦ (hψ (ψ t) (ψ (t + 1))).mpr ⟨t, rfl, rfl⟩⟩

/-- Every directed Hamilton cycle subdigraph contains a `Digraph.IsDirectedCycle` of length
`Fintype.card V`. -/
theorem IsDirectedHamiltonCycleSubdigraph.exists_isDirectedCycle {V : Type*} [Fintype V]
    {H : Digraph V} (hH : IsDirectedHamiltonCycleSubdigraph H) :
    ∃ C : List V, H.IsDirectedCycle C ∧ C.length = Fintype.card V :=
  Digraph.exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr
    hH.hasDirectedHamiltonCycle

private lemma isDirectedHamiltonCycleSubdigraph_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {H₁ : Digraph V} {H₂ : Digraph W} (φ : H₁.Iso H₂)
    (h₁ : IsDirectedHamiltonCycleSubdigraph H₁) : IsDirectedHamiltonCycleSubdigraph H₂ := by
  obtain ⟨ψ, hψ⟩ := h₁
  have aux : ∀ (n m : ℕ), n = m → ∀ (g : ZMod n ≃ V),
      (∀ u v : V, H₁.Adj u v ↔ ∃ t : ZMod n, u = g t ∧ v = g (t + 1)) →
      ∃ g' : ZMod m ≃ W,
        ∀ u' v' : W, H₂.Adj u' v' ↔ ∃ t : ZMod m, u' = g' t ∧ v' = g' (t + 1) := by
    rintro n _ rfl g hg
    refine ⟨g.trans φ.toEquiv, fun u' v' ↦ ?_⟩
    calc
      H₂.Adj u' v' ↔ H₁.Adj (φ.symm u') (φ.symm v') := by
        rw [← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]
      _ ↔ ∃ t : ZMod n, φ.symm u' = g t ∧ φ.symm v' = g (t + 1) := hg (φ.symm u') (φ.symm v')
      _ ↔ ∃ t : ZMod n, u' = φ (g t) ∧ v' = φ (g (t + 1)) := by
        refine exists_congr fun t ↦ ?_
        rw [φ.symm_apply_eq, φ.symm_apply_eq]
  exact aux (Fintype.card V) (Fintype.card W) (Fintype.card_congr φ.toEquiv) ψ hψ

/-- Digraph isomorphisms preserve and reflect `IsDirectedHamiltonCycleSubdigraph`. -/
theorem IsDirectedHamiltonCycleSubdigraph.iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {H₁ : Digraph V} {H₂ : Digraph W} (φ : H₁.Iso H₂) :
    IsDirectedHamiltonCycleSubdigraph H₁ ↔ IsDirectedHamiltonCycleSubdigraph H₂ :=
  ⟨isDirectedHamiltonCycleSubdigraph_of_iso φ, isDirectedHamiltonCycleSubdigraph_of_iso φ.symm⟩

/-- A finite digraph `D` admits a directed Hamilton decomposition into 3 cycles if its arcs
partition into three pairwise arc-disjoint directed Hamilton cycle subdigraphs. -/
def HasDirectedHamiltonDecomp {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  ∃ H : Fin 3 → Digraph V,
    (∀ c : Fin 3, IsDirectedHamiltonCycleSubdigraph (H c)) ∧
      Pairwise (fun c₁ c₂ ↦ Disjoint (H c₁) (H c₂)) ∧
      H 0 ⊔ H 1 ⊔ H 2 = D

/-- Definitional unfolding of `HasDirectedHamiltonDecomp`. -/
lemma hasDirectedHamiltonDecomp_def {V : Type*} [Fintype V] (D : Digraph V) :
    HasDirectedHamiltonDecomp D =
      ∃ H : Fin 3 → Digraph V,
        (∀ c : Fin 3, IsDirectedHamiltonCycleSubdigraph (H c)) ∧
          Pairwise (fun c₁ c₂ ↦ Disjoint (H c₁) (H c₂)) ∧
          H 0 ⊔ H 1 ⊔ H 2 = D := rfl

/-- Characterization of `HasDirectedHamiltonDecomp`. -/
@[simp, grind =] theorem hasDirectedHamiltonDecomp_iff {V : Type*} [Fintype V] {D : Digraph V} :
    HasDirectedHamiltonDecomp D ↔
      ∃ H : Fin 3 → Digraph V,
        (∀ c : Fin 3, IsDirectedHamiltonCycleSubdigraph (H c)) ∧
          Pairwise (fun c₁ c₂ ↦ Disjoint (H c₁) (H c₂)) ∧
          H 0 ⊔ H 1 ⊔ H 2 = D := .rfl

private lemma hasDirectedHamiltonDecomp_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) (h₁ : HasDirectedHamiltonDecomp D₁) :
    HasDirectedHamiltonDecomp D₂ := by
  obtain ⟨H, hH, hdisj, hsup⟩ := h₁
  let H' : Fin 3 → Digraph W := fun c ↦ ⟨fun u v ↦ (H c).Adj (φ.symm u) (φ.symm v)⟩
  refine ⟨H', fun c ↦ ?_, fun {c₁ c₂} hne ↦ ?_, ?_⟩
  · have ψc : (H c).Iso (H' c) :=
      { toEquiv := φ.toEquiv
        map_rel_iff' := fun {u v} ↦ by simp [H'] }
    exact (IsDirectedHamiltonCycleSubdigraph.iso_iff ψc).mp (hH c)
  · have hbot : H c₁ ⊓ H c₂ = ⊥ := disjoint_iff.mp (hdisj hne)
    refine disjoint_iff.mpr ?_
    ext u v
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and, H']
    intro h1 h2
    have hinf : (H c₁ ⊓ H c₂).Adj (φ.symm u) (φ.symm v) := ⟨h1, h2⟩
    rw [hbot] at hinf
    exact hinf
  · ext u v
    have hsup' : (H 0 ⊔ H 1 ⊔ H 2).Adj (φ.symm u) (φ.symm v) ↔ D₁.Adj (φ.symm u) (φ.symm v) := by
      rw [hsup]
    change ((H' 0).Adj u v ∨ (H' 1).Adj u v) ∨ (H' 2).Adj u v ↔ D₂.Adj u v
    simp only [H']
    calc
      ((H 0).Adj (φ.symm u) (φ.symm v) ∨ (H 1).Adj (φ.symm u) (φ.symm v)) ∨
          (H 2).Adj (φ.symm u) (φ.symm v)
          ↔ (H 0 ⊔ H 1 ⊔ H 2).Adj (φ.symm u) (φ.symm v) := .rfl
      _ ↔ D₁.Adj (φ.symm u) (φ.symm v) := hsup'
      _ ↔ D₂.Adj u v := by rw [← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]

/-- Digraph isomorphisms preserve and reflect `HasDirectedHamiltonDecomp`. -/
theorem HasDirectedHamiltonDecomp.iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    HasDirectedHamiltonDecomp D₁ ↔ HasDirectedHamiltonDecomp D₂ :=
  ⟨hasDirectedHamiltonDecomp_of_iso φ, hasDirectedHamiltonDecomp_of_iso φ.symm⟩

/-- The functional digraph of a single-cycle permutation on a finite nonempty type is a directed
Hamilton cycle subdigraph. -/
theorem isDirectedHamiltonCycleSubdigraph_of_isSingleCycle_perm {V : Type*} [Fintype V]
    [Nonempty V] (σ : Equiv.Perm V) (hσ : IsSingleCycle σ) :
    IsDirectedHamiltonCycleSubdigraph ⟨fun u v ↦ v = σ u⟩ := by
  obtain ⟨ψ, hψ⟩ := hσ.exists_zmod_equiv
  refine ⟨ψ, fun u v ↦ ⟨fun hv ↦ ⟨ψ.symm u, (ψ.apply_symm_apply u).symm, ?_⟩, ?_⟩⟩
  · rw [hv, ← hψ (ψ.symm u), ψ.apply_symm_apply]
  · rintro ⟨t, rfl, rfl⟩
    exact (hψ t).symm

end SingleCycleAndDecomp

/-! ### 3. Direction Assignments and Colorings -/

section DirectionAndColoring

/-- A direction assignment predicate on `d : Fin 3 → Vertex m → Fin 3`, asserting that at each
vertex `v`, the color-to-direction map `c ↦ d c v` is a bijection on `Fin 3`. -/
def IsDirectionAssignment {m : ℕ} (d : Fin 3 → Vertex m → Fin 3) : Prop :=
  ∀ v : Vertex m, Function.Bijective (fun c ↦ d c v)

/-- Definitional unfolding of `IsDirectionAssignment`. -/
lemma isDirectionAssignment_def {m : ℕ} (d : Fin 3 → Vertex m → Fin 3) :
    IsDirectionAssignment d = ∀ v : Vertex m, Function.Bijective (fun c ↦ d c v) := rfl

/-- Characterization of `IsDirectionAssignment`. -/
@[simp, grind =] theorem isDirectionAssignment_iff {m : ℕ} {d : Fin 3 → Vertex m → Fin 3} :
    IsDirectionAssignment d ↔ ∀ v : Vertex m, Function.Bijective (fun c ↦ d c v) := .rfl

/-- A direction assignment on `D₃(m)`, assigning at every vertex a bijection from colors
`Fin 3` to coordinate directions `Fin 3`. -/
def DirectionAssignment (m : ℕ) : Type :=
  { d : Fin 3 → Vertex m → Fin 3 // IsDirectionAssignment d }

/-- Definitional unfolding of `DirectionAssignment`. -/
lemma directionAssignment_def (m : ℕ) :
    DirectionAssignment m = { d : Fin 3 → Vertex m → Fin 3 // IsDirectionAssignment d } := rfl

/-- The coordinate direction assigned to color `c` at vertex `v`. -/
def DirectionAssignment.dir {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) (v : Vertex m) :
    Fin 3 := δ.1 c v

/-- Definitional unfolding of `DirectionAssignment.dir`. -/
lemma DirectionAssignment.dir_def {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) (v : Vertex m) :
    δ.dir c v = δ.1 c v := rfl

/-- At every vertex `v`, `c ↦ δ.dir c v` is a bijection on `Fin 3`. -/
theorem DirectionAssignment.bijective_at {m : ℕ} (δ : DirectionAssignment m) (v : Vertex m) :
    Function.Bijective (fun c ↦ δ.dir c v) := δ.2 v

/-- Construct a `DirectionAssignment m` from `d : Fin 3 → Vertex m → Fin 3` and a proof of
`IsDirectionAssignment d`. -/
def DirectionAssignment.mk {m : ℕ} (d : Fin 3 → Vertex m → Fin 3)
    (hd : IsDirectionAssignment d) : DirectionAssignment m := ⟨d, hd⟩

/-- Evaluating `.dir` on `DirectionAssignment.mk d hd` returns `d`. -/
@[simp, grind =] theorem DirectionAssignment.dir_mk {m : ℕ} (d : Fin 3 → Vertex m → Fin 3)
    (hd : IsDirectionAssignment d) (c : Fin 3) (v : Vertex m) :
    (DirectionAssignment.mk d hd).dir c v = d c v := rfl

/-- Two direction assignments are equal iff they assign the same direction at every color and
vertex. -/
@[ext] theorem DirectionAssignment.ext {m : ℕ} {δ₁ δ₂ : DirectionAssignment m}
    (h : ∀ c v, δ₁.dir c v = δ₂.dir c v) : δ₁ = δ₂ :=
  Subtype.ext (funext₂ h)

/-- The color-`c` successor map `v ↦ v + e_{δ.dir c v}` induced by a direction assignment `δ`. -/
def DirectionAssignment.colorMap {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3)
    (v : Vertex m) : Vertex m :=
  bumpDir (δ.dir c v) v

/-- Definitional unfolding of `DirectionAssignment.colorMap`. -/
lemma DirectionAssignment.colorMap_def {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3)
    (v : Vertex m) : δ.colorMap c v = bumpDir (δ.dir c v) v := rfl

/-- A direction assignment `δ` is a valid coloring when each induced map `δ.colorMap c` is a
bijection on `Vertex m`. -/
def DirectionAssignment.IsColoring {m : ℕ} (δ : DirectionAssignment m) : Prop :=
  ∀ c : Fin 3, Function.Bijective (δ.colorMap c)

/-- Definitional unfolding of `DirectionAssignment.IsColoring`. -/
lemma DirectionAssignment.isColoring_def {m : ℕ} (δ : DirectionAssignment m) :
    δ.IsColoring = ∀ c : Fin 3, Function.Bijective (δ.colorMap c) := rfl

/-- Characterization of `DirectionAssignment.IsColoring`. -/
@[simp, grind =] theorem DirectionAssignment.isColoring_iff {m : ℕ}
    {δ : DirectionAssignment m} :
    δ.IsColoring ↔ ∀ c : Fin 3, Function.Bijective (δ.colorMap c) := .rfl

/-- Every step along `δ.colorMap c` follows a legal arc of `d3Torus m`. -/
theorem DirectionAssignment.colorMap_adj_d3Torus {m : ℕ} (δ : DirectionAssignment m)
    (c : Fin 3) (v : Vertex m) : (d3Torus m).Adj v (δ.colorMap c v) :=
  (d3Torus_adj_iff_exists_dir v (δ.colorMap c v)).mpr ⟨δ.dir c v, rfl⟩

/-- For `2 ≤ m`, distinct colors of a direction assignment move a vertex to distinct neighbors. -/
theorem DirectionAssignment.colorMap_ne_of_ne {m : ℕ} (hm : 2 ≤ m) (δ : DirectionAssignment m)
    {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) (v : Vertex m) :
    δ.colorMap c₁ v ≠ δ.colorMap c₂ v :=
  bumpDir_ne_of_ne hm ((δ.bijective_at v).injective.ne hc) v

/-- At every vertex `v`, the three color images of `δ.colorMap` span `{bumpI v, bumpJ v, bumpK v}`.
-/
theorem DirectionAssignment.colorMap_range_eq {m : ℕ} (δ : DirectionAssignment m) (v : Vertex m) :
    Set.range (fun c ↦ δ.colorMap c v) = {bumpI v, bumpJ v, bumpK v} := by
  ext w
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    generalize hd : δ.dir c v = d
    change bumpDir (δ.dir c v) v = bumpI v ∨ bumpDir (δ.dir c v) v = bumpJ v ∨
      bumpDir (δ.dir c v) v = bumpK v
    rw [hd]
    fin_cases d
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · obtain ⟨c, hc⟩ := (δ.bijective_at v).surjective 0
      exact ⟨c, by simp [DirectionAssignment.colorMap, hc]⟩
    · obtain ⟨c, hc⟩ := (δ.bijective_at v).surjective 1
      exact ⟨c, by simp [DirectionAssignment.colorMap, hc]⟩
    · obtain ⟨c, hc⟩ := (δ.bijective_at v).surjective 2
      exact ⟨c, by simp [DirectionAssignment.colorMap, hc]⟩

/-- Predicate asserting that a triple of vertex permutations `f : Fin 3 → Equiv.Perm (Vertex m)`
realizes the three out-arcs `{bumpI v, bumpJ v, bumpK v}` at every vertex `v`. -/
def IsColoringMaps {m : ℕ} (f : Fin 3 → Equiv.Perm (Vertex m)) : Prop :=
  ∀ v : Vertex m, Set.range (fun c ↦ f c v) = {bumpI v, bumpJ v, bumpK v}

/-- Definitional unfolding of `IsColoringMaps`. -/
lemma isColoringMaps_def {m : ℕ} (f : Fin 3 → Equiv.Perm (Vertex m)) :
    IsColoringMaps f =
      ∀ v : Vertex m, Set.range (fun c ↦ f c v) = {bumpI v, bumpJ v, bumpK v} := rfl

/-- Characterization of `IsColoringMaps`. -/
@[simp, grind =] theorem isColoringMaps_iff {m : ℕ} {f : Fin 3 → Equiv.Perm (Vertex m)} :
    IsColoringMaps f ↔
      ∀ v : Vertex m, Set.range (fun c ↦ f c v) = {bumpI v, bumpJ v, bumpK v} := .rfl

/-- An arc-coloring of `D₃(m)`, consisting of three permutations `(f₀, f₁, f₂)` on `Vertex m`
whose images at each vertex `v` equal `{bumpI v, bumpJ v, bumpK v}`. -/
def Coloring (m : ℕ) : Type :=
  { f : Fin 3 → Equiv.Perm (Vertex m) // IsColoringMaps f }

/-- Definitional unfolding of `Coloring`. -/
lemma coloring_def (m : ℕ) :
    Coloring m = { f : Fin 3 → Equiv.Perm (Vertex m) // IsColoringMaps f } := rfl

/-- The color-`c` permutation of a coloring `C : Coloring m`. -/
def Coloring.perm {m : ℕ} (C : Coloring m) (c : Fin 3) : Equiv.Perm (Vertex m) := C.1 c

/-- Definitional unfolding of `Coloring.perm`. -/
lemma Coloring.perm_def {m : ℕ} (C : Coloring m) (c : Fin 3) : C.perm c = C.1 c := rfl

/-- At every vertex `v`, the images of `C.perm` across colors `Fin 3` are
`{bumpI v, bumpJ v, bumpK v}`. -/
theorem Coloring.range_eq {m : ℕ} (C : Coloring m) (v : Vertex m) :
    Set.range (fun c ↦ C.perm c v) = {bumpI v, bumpJ v, bumpK v} := C.2 v

/-- Construct a `Coloring m` from `f : Fin 3 → Equiv.Perm (Vertex m)` and `IsColoringMaps f`. -/
def Coloring.mk {m : ℕ} (f : Fin 3 → Equiv.Perm (Vertex m)) (hf : IsColoringMaps f) :
    Coloring m := ⟨f, hf⟩

/-- Evaluating `.perm` on `Coloring.mk f hf` returns `f`. -/
@[simp, grind =] theorem Coloring.perm_mk {m : ℕ} (f : Fin 3 → Equiv.Perm (Vertex m))
    (hf : IsColoringMaps f) (c : Fin 3) : (Coloring.mk f hf).perm c = f c := rfl

/-- Two colorings are equal iff their three color permutations coincide. -/
@[ext] theorem Coloring.ext {m : ℕ} {C₁ C₂ : Coloring m}
    (h : ∀ c, C₁.perm c = C₂.perm c) : C₁ = C₂ :=
  Subtype.ext (funext h)

/-- Every color permutation step `v → C.perm c v` is a legal arc of `d3Torus m`. -/
theorem Coloring.adj_d3Torus {m : ℕ} (C : Coloring m) (c : Fin 3) (v : Vertex m) :
    (d3Torus m).Adj v (C.perm c v) := by
  have hmem : C.perm c v ∈ ({bumpI v, bumpJ v, bumpK v} : Set (Vertex m)) := by
    rw [← C.range_eq v]
    exact ⟨c, rfl⟩
  simpa [d3Torus_adj] using hmem

/-- For `2 ≤ m`, distinct colors of a coloring `C` map every vertex `v` to distinct neighbors. -/
theorem Coloring.perm_ne_of_ne {m : ℕ} (hm : 2 ≤ m) (C : Coloring m) {c₁ c₂ : Fin 3}
    (hc : c₁ ≠ c₂) (v : Vertex m) : C.perm c₁ v ≠ C.perm c₂ v := by
  let s : Finset (Vertex m) := Finset.univ.image (fun c : Fin 3 ↦ C.perm c v)
  have hs_coe : (s : Set (Vertex m)) = ({bumpI v, bumpJ v, bumpK v} : Set (Vertex m)) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact C.range_eq v
  have hs_eq : s = ({bumpI v, bumpJ v, bumpK v} : Finset (Vertex m)) := by
    apply Finset.coe_injective
    simpa using hs_coe
  have h01 : bumpI v ≠ bumpJ v := bumpDir_ne_of_ne hm (by decide : (0 : Fin 3) ≠ 1) v
  have h02 : bumpI v ≠ bumpK v := bumpDir_ne_of_ne hm (by decide : (0 : Fin 3) ≠ 2) v
  have h12 : bumpJ v ≠ bumpK v := bumpDir_ne_of_ne hm (by decide : (1 : Fin 3) ≠ 2) v
  have hcard : s.card = (Finset.univ : Finset (Fin 3)).card := by
    rw [hs_eq, Finset.card_insert_of_notMem, Finset.card_pair h12, Finset.card_fin]
    simp [h01, h02]
  have hinj : Set.InjOn (fun c : Fin 3 ↦ C.perm c v) (Finset.univ : Finset (Fin 3)) :=
    Finset.card_image_iff.mp hcard
  exact fun hEq ↦ hc (hinj (Finset.mem_univ c₁) (Finset.mem_univ c₂) hEq)

/-- Color `c` of a coloring `C` is Hamilton if `C.perm c` is a single cycle on `Vertex m`. -/
def Coloring.IsHamilton {m : ℕ} (C : Coloring m) (c : Fin 3) : Prop :=
  IsSingleCycle (C.perm c)

/-- Definitional unfolding of `Coloring.IsHamilton`. -/
lemma Coloring.isHamilton_def {m : ℕ} (C : Coloring m) (c : Fin 3) :
    C.IsHamilton c = IsSingleCycle (C.perm c) := rfl

/-- Characterization of `Coloring.IsHamilton`. -/
@[simp, grind =] theorem Coloring.isHamilton_iff {m : ℕ} {C : Coloring m} {c : Fin 3} :
    C.IsHamilton c ↔ IsSingleCycle (C.perm c) := .rfl

/-- A coloring `C` yields a Hamilton decomposition if all three colors are Hamilton. -/
def Coloring.IsHamiltonDecomp {m : ℕ} (C : Coloring m) : Prop :=
  ∀ c : Fin 3, C.IsHamilton c

/-- Definitional unfolding of `Coloring.IsHamiltonDecomp`. -/
lemma Coloring.isHamiltonDecomp_def {m : ℕ} (C : Coloring m) :
    C.IsHamiltonDecomp = ∀ c : Fin 3, C.IsHamilton c := rfl

/-- Characterization of `Coloring.IsHamiltonDecomp`. -/
@[simp, grind =] theorem Coloring.isHamiltonDecomp_iff {m : ℕ} {C : Coloring m} :
    C.IsHamiltonDecomp ↔ ∀ c : Fin 3, C.IsHamilton c := .rfl

/-- Upgrade a valid direction assignment `δ` (satisfying `δ.IsColoring`) to a `Coloring m`. -/
noncomputable def DirectionAssignment.toColoring {m : ℕ} (δ : DirectionAssignment m)
    (hδ : δ.IsColoring) : Coloring m :=
  Coloring.mk (fun c ↦ Equiv.ofBijective (δ.colorMap c) (hδ c))
    (fun v ↦ by simpa [Equiv.coe_ofBijective] using δ.colorMap_range_eq v)

/-- Evaluating `(δ.toColoring hδ).perm c v` yields `δ.colorMap c v`. -/
@[simp, grind =] theorem DirectionAssignment.toColoring_perm {m : ℕ} (δ : DirectionAssignment m)
    (hδ : δ.IsColoring) (c : Fin 3) (v : Vertex m) :
    (δ.toColoring hδ).perm c v = δ.colorMap c v := rfl

/-- For `2 ≤ m`, any coloring whose three color permutations are all single cycles induces a
directed Hamilton decomposition of `d3Torus m`. -/
theorem Coloring.hasDirectedHamiltonDecomp {m : ℕ} [NeZero m] (hm : 2 ≤ m) {C : Coloring m}
    (hC : C.IsHamiltonDecomp) : HasDirectedHamiltonDecomp (d3Torus m) := by
  let H : Fin 3 → Digraph (Vertex m) := fun c ↦ ⟨fun u v ↦ v = C.perm c u⟩
  refine ⟨H, fun c ↦ isDirectedHamiltonCycleSubdigraph_of_isSingleCycle_perm (C.perm c) (hC c),
    fun {c₁ c₂} hne ↦ ?_, ?_⟩
  · refine disjoint_iff.mpr ?_
    ext u v
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and, H]
    intro h1 h2
    exact C.perm_ne_of_ne hm hne u (h1.symm.trans h2)
  · ext u v
    change ((H 0).Adj u v ∨ (H 1).Adj u v) ∨ (H 2).Adj u v ↔ (d3Torus m).Adj u v
    simp only [H]
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro ((rfl | rfl) | rfl)
      · exact C.adj_d3Torus 0 u
      · exact C.adj_d3Torus 1 u
      · exact C.adj_d3Torus 2 u
    · have hmem : v ∈ ({bumpI u, bumpJ u, bumpK u} : Set (Vertex m)) := by
        simpa [d3Torus_adj] using hadj
      rw [← C.range_eq u] at hmem
      obtain ⟨c, hc⟩ := hmem
      fin_cases c
      · exact .inl (.inl hc.symm)
      · exact .inl (.inr hc.symm)
      · exact .inr hc.symm

/-- A direction assignment whose three induced maps `δ.colorMap c` are all single cycles is a
valid coloring (`δ.IsColoring`). -/
theorem DirectionAssignment.isColoring_of_singleCycle {m : ℕ} {δ : DirectionAssignment m}
    (h : ∀ c : Fin 3, IsSingleCycle (δ.colorMap c)) : δ.IsColoring :=
  fun c ↦ (h c).bijective

/-- For `2 ≤ m`, a direction assignment whose three induced maps `δ.colorMap c` are all single
cycles yields a directed Hamilton decomposition of `d3Torus m`. -/
theorem DirectionAssignment.hasDirectedHamiltonDecomp_of_singleCycle {m : ℕ} [NeZero m]
    (hm : 2 ≤ m) {δ : DirectionAssignment m} (h : ∀ c : Fin 3, IsSingleCycle (δ.colorMap c)) :
    HasDirectedHamiltonDecomp (d3Torus m) :=
  (δ.toColoring (δ.isColoring_of_singleCycle h)).hasDirectedHamiltonDecomp hm h

end DirectionAndColoring

/-! ### 4. Canonical Coloring, Kempe Maps and Swaps, Return Maps, and Odometer -/

section KempeAndReturn

/-- The canonical direction assignment sending every color `c` at every vertex `v` to `c`. -/
def canonicalDir (m : ℕ) : DirectionAssignment m :=
  DirectionAssignment.mk (fun c _ ↦ c) (fun _ ↦ Function.bijective_id)

/-- Definitional unfolding of `canonicalDir`. -/
lemma canonicalDir_def (m : ℕ) :
    canonicalDir m = DirectionAssignment.mk (fun c _ ↦ c) (fun _ ↦ Function.bijective_id) := rfl

/-- Evaluating `(canonicalDir m).dir c v` yields `c`. -/
@[simp, grind =] theorem canonicalDir_dir (m : ℕ) (c : Fin 3) (v : Vertex m) :
    (canonicalDir m).dir c v = c := rfl

/-- Evaluating `(canonicalDir m).colorMap c v` yields `bumpDir c v`. -/
@[simp, grind =] theorem canonicalDir_colorMap (m : ℕ) (c : Fin 3) (v : Vertex m) :
    (canonicalDir m).colorMap c v = bumpDir c v := rfl

/-- The canonical coloring of `D₃(m)`, whose three color permutations are `bumpI`, `bumpJ`, and
`bumpK`. -/
def canonicalColoring (m : ℕ) : Coloring m :=
  Coloring.mk
    (fun c : Fin 3 ↦
      match c.val with
      | 0 =>
        { toFun := bumpI
          invFun := fun v ↦ (v.1 - 1, v.2.1, v.2.2)
          left_inv := fun v ↦ by simp [bumpI]
          right_inv := fun v ↦ by simp [bumpI] }
      | 1 =>
        { toFun := bumpJ
          invFun := fun v ↦ (v.1, v.2.1 - 1, v.2.2)
          left_inv := fun v ↦ by simp [bumpJ]
          right_inv := fun v ↦ by simp [bumpJ] }
      | _ =>
        { toFun := bumpK
          invFun := fun v ↦ (v.1, v.2.1, v.2.2 - 1)
          left_inv := fun v ↦ by simp [bumpK]
          right_inv := fun v ↦ by simp [bumpK] })
    fun v ↦ by
      ext w
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨c, rfl⟩
        fin_cases c
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩

/-- Definitional unfolding of `canonicalColoring`. -/
lemma canonicalColoring_def (m : ℕ) :
    (canonicalColoring m).perm = fun c : Fin 3 ↦
      match c.val with
      | 0 =>
        { toFun := bumpI
          invFun := fun v ↦ (v.1 - 1, v.2.1, v.2.2)
          left_inv := fun v ↦ by simp [bumpI]
          right_inv := fun v ↦ by simp [bumpI] }
      | 1 =>
        { toFun := bumpJ
          invFun := fun v ↦ (v.1, v.2.1 - 1, v.2.2)
          left_inv := fun v ↦ by simp [bumpJ]
          right_inv := fun v ↦ by simp [bumpJ] }
      | _ =>
        { toFun := bumpK
          invFun := fun v ↦ (v.1, v.2.1, v.2.2 - 1)
          left_inv := fun v ↦ by simp [bumpK]
          right_inv := fun v ↦ by simp [bumpK] } := rfl

/-- Color `0` of `canonicalColoring m` is `bumpI`. -/
@[simp, grind =] theorem canonicalColoring_perm_zero (m : ℕ) (v : Vertex m) :
    (canonicalColoring m).perm 0 v = bumpI v := rfl

/-- Color `1` of `canonicalColoring m` is `bumpJ`. -/
@[simp, grind =] theorem canonicalColoring_perm_one (m : ℕ) (v : Vertex m) :
    (canonicalColoring m).perm 1 v = bumpJ v := rfl

/-- Color `2` of `canonicalColoring m` is `bumpK`. -/
@[simp, grind =] theorem canonicalColoring_perm_two (m : ℕ) (v : Vertex m) :
    (canonicalColoring m).perm 2 v = bumpK v := rfl

/-- Color `c` of `canonicalColoring m` acts as `bumpDir c`. -/
theorem canonicalColoring_perm (m : ℕ) (c : Fin 3) (v : Vertex m) :
    (canonicalColoring m).perm c v = bumpDir c v := by
  fin_cases c <;> rfl

/-- The `(r, s)`-Kempe map `τ_{r,s} = f_s⁻¹ ∘ f_r` associated to a coloring `C`. -/
def kempeMap {m : ℕ} (C : Coloring m) (r s : Fin 3) : Equiv.Perm (Vertex m) :=
  (C.perm s)⁻¹ * C.perm r

/-- Definitional unfolding of `kempeMap`. -/
lemma kempeMap_def {m : ℕ} (C : Coloring m) (r s : Fin 3) :
    kempeMap C r s = (C.perm s)⁻¹ * C.perm r := rfl

/-- Evaluation of `kempeMap C r s` at a vertex `v`. -/
@[simp, grind =] theorem kempeMap_apply {m : ℕ} (C : Coloring m) (r s : Fin 3) (v : Vertex m) :
    kempeMap C r s v = (C.perm s)⁻¹ (C.perm r v) := rfl

/-- A subset `X : Set α` is a union of cycles of a permutation `τ : Equiv.Perm α` if it is closed
under `τ.SameCycle`. -/
def IsUnionOfCycles {α : Type*} (τ : Equiv.Perm α) (X : Set α) : Prop :=
  ∀ a ∈ X, ∀ b, τ.SameCycle a b → b ∈ X

/-- Definitional unfolding of `IsUnionOfCycles`. -/
lemma isUnionOfCycles_def {α : Type*} (τ : Equiv.Perm α) (X : Set α) :
    IsUnionOfCycles τ X = ∀ a ∈ X, ∀ b, τ.SameCycle a b → b ∈ X := rfl

/-- Characterization of `IsUnionOfCycles`. -/
@[simp, grind =] theorem isUnionOfCycles_iff {α : Type*} {τ : Equiv.Perm α} {X : Set α} :
    IsUnionOfCycles τ X ↔ ∀ a ∈ X, ∀ b, τ.SameCycle a b → b ∈ X := .rfl

/-- On a finite type, `X` is a union of cycles of `τ` iff `τ` maps `X` into `X`. -/
theorem isUnionOfCycles_iff_mapsTo {α : Type*} [Finite α] {τ : Equiv.Perm α} {X : Set α} :
    IsUnionOfCycles τ X ↔ ∀ v, v ∈ X → τ v ∈ X := by
  refine ⟨fun h v hv ↦ h v hv (τ v) ⟨1, by simp⟩, fun h a ha b hab ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact h ((τ ^ k) a) ih

/-- On a finite type, `X` is a union of cycles of `τ` iff `v ∈ X ↔ τ v ∈ X` for all `v`. -/
theorem isUnionOfCycles_iff_mem_iff {α : Type*} [Finite α] {τ : Equiv.Perm α} {X : Set α} :
    IsUnionOfCycles τ X ↔ ∀ v, v ∈ X ↔ τ v ∈ X := by
  refine ⟨fun h v ↦ ⟨fun hv ↦ h v hv (τ v) ⟨1, by simp⟩, fun hv ↦ ?_⟩,
    fun h ↦ isUnionOfCycles_iff_mapsTo.mpr fun v hv ↦ (h v).mp hv⟩
  exact h (τ v) hv v ⟨-1, by simp⟩

/-- Pointwise Kempe swap of color maps `f` between colors `r` and `s` supported on `X`. -/
def kempeSwapFun {m : ℕ} (f : Fin 3 → Vertex m → Vertex m) (r s : Fin 3)
    (X : Set (Vertex m)) [DecidablePred (· ∈ X)] (c : Fin 3) (v : Vertex m) : Vertex m :=
  if c = r then if v ∈ X then f s v else f r v
  else if c = s then if v ∈ X then f r v else f s v
  else f c v

/-- Definitional unfolding of `kempeSwapFun`. -/
lemma kempeSwapFun_def {m : ℕ} (f : Fin 3 → Vertex m → Vertex m) (r s : Fin 3)
    (X : Set (Vertex m)) [DecidablePred (· ∈ X)] (c : Fin 3) (v : Vertex m) :
    kempeSwapFun f r s X c v =
      if c = r then if v ∈ X then f s v else f r v
      else if c = s then if v ∈ X then f r v else f s v
      else f c v := rfl

/-- Evaluating `kempeSwapFun` on the first swapped color `r`. -/
@[simp] theorem kempeSwapFun_left {m : ℕ} (f : Fin 3 → Vertex m → Vertex m) (r s : Fin 3)
    (X : Set (Vertex m)) [DecidablePred (· ∈ X)] (v : Vertex m) :
    kempeSwapFun f r s X r v = if v ∈ X then f s v else f r v := by
  simp [kempeSwapFun]

/-- Evaluating `kempeSwapFun` on the second swapped color `s` when `r ≠ s`. -/
theorem kempeSwapFun_right {m : ℕ} (f : Fin 3 → Vertex m → Vertex m) {r s : Fin 3}
    (hrs : r ≠ s) (X : Set (Vertex m)) [DecidablePred (· ∈ X)] (v : Vertex m) :
    kempeSwapFun f r s X s v = if v ∈ X then f r v else f s v := by
  simp [kempeSwapFun, hrs.symm]

/-- Evaluating `kempeSwapFun` on a third color `c` distinct from `r` and `s`. -/
theorem kempeSwapFun_of_ne {m : ℕ} (f : Fin 3 → Vertex m → Vertex m) {r s c : Fin 3}
    (hcr : c ≠ r) (hcs : c ≠ s) (X : Set (Vertex m)) [DecidablePred (· ∈ X)] (v : Vertex m) :
    kempeSwapFun f r s X c v = f c v := by
  simp [kempeSwapFun, hcr, hcs]

/-- Evaluating `kempeSwapFun` at color `r` on a vertex `v ∈ X`. -/
theorem kempeSwapFun_left_of_mem {m : ℕ} (f : Fin 3 → Vertex m → Vertex m) (r s : Fin 3)
    {X : Set (Vertex m)} [DecidablePred (· ∈ X)] {v : Vertex m} (hv : v ∈ X) :
    kempeSwapFun f r s X r v = f s v := by
  simp [hv]

/-- Evaluating `kempeSwapFun` at color `r` on a vertex `v ∉ X`. -/
theorem kempeSwapFun_left_of_notMem {m : ℕ} (f : Fin 3 → Vertex m → Vertex m) (r s : Fin 3)
    {X : Set (Vertex m)} [DecidablePred (· ∈ X)] {v : Vertex m} (hv : v ∉ X) :
    kempeSwapFun f r s X r v = f r v := by
  simp [hv]

/-- Evaluating `kempeSwapFun` at color `s` (`r ≠ s`) on a vertex `v ∈ X`. -/
theorem kempeSwapFun_right_of_mem {m : ℕ} (f : Fin 3 → Vertex m → Vertex m) {r s : Fin 3}
    (hrs : r ≠ s) {X : Set (Vertex m)} [DecidablePred (· ∈ X)] {v : Vertex m} (hv : v ∈ X) :
    kempeSwapFun f r s X s v = f r v := by
  simp [kempeSwapFun_right f hrs X v, hv]

/-- Evaluating `kempeSwapFun` at color `s` (`r ≠ s`) on a vertex `v ∉ X`. -/
theorem kempeSwapFun_right_of_notMem {m : ℕ} (f : Fin 3 → Vertex m → Vertex m) {r s : Fin 3}
    (hrs : r ≠ s) {X : Set (Vertex m)} [DecidablePred (· ∈ X)] {v : Vertex m} (hv : v ∉ X) :
    kempeSwapFun f r s X s v = f s v := by
  simp [kempeSwapFun_right f hrs X v, hv]

/-- The layer function $S(i, j, k) = i + j + k \pmod m$ on `Vertex m`. -/
def layerS {m : ℕ} (v : Vertex m) : ZMod m :=
  v.1 + v.2.1 + v.2.2

/-- Definitional unfolding of `layerS`. -/
lemma layerS_def {m : ℕ} (v : Vertex m) : layerS v = v.1 + v.2.1 + v.2.2 := rfl

/-- `bumpI` increases `layerS` by `1`. -/
@[simp, grind =] theorem layerS_bumpI {m : ℕ} (v : Vertex m) :
    layerS (bumpI v) = layerS v + 1 := by
  simp only [layerS, bumpI]
  ring

/-- `bumpJ` increases `layerS` by `1`. -/
@[simp, grind =] theorem layerS_bumpJ {m : ℕ} (v : Vertex m) :
    layerS (bumpJ v) = layerS v + 1 := by
  simp only [layerS, bumpJ]
  ring

/-- `bumpK` increases `layerS` by `1`. -/
@[simp, grind =] theorem layerS_bumpK {m : ℕ} (v : Vertex m) :
    layerS (bumpK v) = layerS v + 1 := by
  simp only [layerS, bumpK]
  ring

/-- `bumpDir c` increases `layerS` by `1` for every direction `c : Fin 3`. -/
@[simp, grind =] theorem layerS_bumpDir {m : ℕ} (c : Fin 3) (v : Vertex m) :
    layerS (bumpDir c v) = layerS v + 1 := by
  fin_cases c <;> simp

/-- Every color map induced by a direction assignment increases `layerS` by `1`. -/
@[simp, grind =] theorem layerS_colorMap {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3)
    (v : Vertex m) : layerS (δ.colorMap c v) = layerS v + 1 :=
  layerS_bumpDir (δ.dir c v) v

/-- Every color permutation of a coloring increases `layerS` by `1`. -/
@[simp, grind =] theorem layerS_coloring_perm {m : ℕ} (C : Coloring m) (c : Fin 3)
    (v : Vertex m) : layerS (C.perm c v) = layerS v + 1 := by
  have hmem : C.perm c v ∈ ({bumpI v, bumpJ v, bumpK v} : Set (Vertex m)) := by
    rw [← C.range_eq v]
    exact ⟨c, rfl⟩
  rcases hmem with h | h | h <;> rw [h] <;> simp

/-- The layer plane $P_t = \{v \in (\mathbb{Z}_m)^3 \mid S(v) = t\}$. -/
def plane (m : ℕ) (t : ZMod m) : Set (Vertex m) :=
  {v | layerS v = t}

/-- Definitional unfolding of `plane`. -/
lemma plane_def (m : ℕ) (t : ZMod m) : plane m t = {v | layerS v = t} := rfl

/-- Membership characterization for `plane`. -/
@[simp, grind =] theorem mem_plane_iff {m : ℕ} {t : ZMod m} {v : Vertex m} :
    v ∈ plane m t ↔ layerS v = t := .rfl

/-- Explicit parametrization of the layer-zero plane $P_0 = \{S = 0\}$ by `(i, k) : ZMod m × ZMod m`
via `(i, k) ↦ (i, -i - k, k)`. -/
def p0Param (m : ℕ) : (ZMod m × ZMod m) ≃ {v : Vertex m // layerS v = 0} where
  toFun z := ⟨(z.1, -z.1 - z.2, z.2), by simp only [layerS]; ring⟩
  invFun v := (v.1.1, v.1.2.2)
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    rcases v with ⟨⟨i, j, k⟩, hv⟩
    have hj : -i - k = j := by
      have hlayer : i + j + k = 0 := hv
      calc
        -i - k = (i + j + k) - i - k := by rw [hlayer]; ring
        _ = j := by ring
    exact Prod.ext rfl (Prod.ext hj rfl)

/-- Forward evaluation of `p0Param m`. -/
theorem p0Param_apply (m : ℕ) (z : ZMod m × ZMod m) :
    p0Param m z = ⟨(z.1, -z.1 - z.2, z.2), by simp only [layerS]; ring⟩ := rfl

/-- Underlying vertex of `p0Param m z`. -/
@[simp] theorem p0Param_coe_apply (m : ℕ) (z : ZMod m × ZMod m) :
    ((p0Param m z : {v : Vertex m // layerS v = 0}) : Vertex m) = (z.1, -z.1 - z.2, z.2) := rfl

/-- Inverse evaluation of `p0Param m`. -/
@[simp] theorem p0Param_symm_apply (m : ℕ) (v : {v : Vertex m // layerS v = 0}) :
    (p0Param m).symm v = (v.1.1, v.1.2.2) := rfl

/-- Iterating a map `f` that increments `layerS` by `1` for `k` steps increases `layerS` by
`(k : ZMod m)`. -/
lemma layerS_iterate {m : ℕ} (f : Vertex m → Vertex m) (hf : ∀ v, layerS (f v) = layerS v + 1)
    (k : ℕ) (v : Vertex m) : layerS ((f^[k]) v) = layerS v + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hf, ih, Nat.cast_succ, add_assoc]

/-- The `m`-step return map on `P₀` (parametrized by `p0Param m`) induced by a map `f` that
increments `layerS` by `1`. -/
def returnMap {m : ℕ} (f : Vertex m → Vertex m) (hf : ∀ v, layerS (f v) = layerS v + 1)
    (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (p0Param m).symm ⟨(f^[m]) (p0Param m z).1, by
    rw [layerS_iterate f hf m (p0Param m z).1, (p0Param m z).2, ZMod.natCast_self, zero_add]⟩

/-- Definitional unfolding of `returnMap`. -/
lemma returnMap_def {m : ℕ} (f : Vertex m → Vertex m) (hf : ∀ v, layerS (f v) = layerS v + 1)
    (z : ZMod m × ZMod m) :
    returnMap f hf z =
      (p0Param m).symm ⟨(f^[m]) (p0Param m z).1, by
        rw [layerS_iterate f hf m (p0Param m z).1, (p0Param m z).2, ZMod.natCast_self,
          zero_add]⟩ := rfl

/-- Coordinate formula for `returnMap`. -/
theorem returnMap_eq {m : ℕ} (f : Vertex m → Vertex m) (hf : ∀ v, layerS (f v) = layerS v + 1)
    (z : ZMod m × ZMod m) :
    returnMap f hf z = (((f^[m]) (p0Param m z).1).1, ((f^[m]) (p0Param m z).1).2.2) := rfl

/-- Re-embedding `returnMap f hf z` into `P₀` equals `(f^[m]) (p0Param m z).1`. -/
theorem p0Param_returnMap {m : ℕ} (f : Vertex m → Vertex m)
    (hf : ∀ v, layerS (f v) = layerS v + 1) (z : ZMod m × ZMod m) :
    (p0Param m (returnMap f hf z)).1 = (f^[m]) (p0Param m z).1 :=
  congrArg Subtype.val ((p0Param m).apply_symm_apply _)

/-- First coordinate of `returnMap`. -/
@[simp, grind =] theorem returnMap_fst {m : ℕ} (f : Vertex m → Vertex m)
    (hf : ∀ v, layerS (f v) = layerS v + 1) (z : ZMod m × ZMod m) :
    (returnMap f hf z).1 = ((f^[m]) (p0Param m z).1).1 := rfl

/-- Second coordinate of `returnMap`. -/
@[simp, grind =] theorem returnMap_snd {m : ℕ} (f : Vertex m → Vertex m)
    (hf : ∀ v, layerS (f v) = layerS v + 1) (z : ZMod m × ZMod m) :
    (returnMap f hf z).2 = ((f^[m]) (p0Param m z).1).2.2 := rfl

/-- The standard two-dimensional odometer $O(u, v) = (u + 1, v + \mathbf{1}_{u=0})$ on
$(\mathbb{Z}_m)^2$. -/
def odometer (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (z.1 + 1, z.2 + if z.1 = 0 then 1 else 0)

/-- Definitional unfolding of `odometer`. -/
lemma odometer_def (m : ℕ) (z : ZMod m × ZMod m) :
    odometer m z = (z.1 + 1, z.2 + if z.1 = 0 then 1 else 0) := rfl

/-- First coordinate of `odometer m z`. -/
@[simp, grind =] theorem odometer_fst (m : ℕ) (z : ZMod m × ZMod m) :
    (odometer m z).1 = z.1 + 1 := rfl

/-- Second coordinate of `odometer m z`. -/
@[simp, grind =] theorem odometer_snd (m : ℕ) (z : ZMod m × ZMod m) :
    (odometer m z).2 = z.2 + if z.1 = 0 then 1 else 0 := rfl

end KempeAndReturn

end Papers.arxiv_2603_24708
