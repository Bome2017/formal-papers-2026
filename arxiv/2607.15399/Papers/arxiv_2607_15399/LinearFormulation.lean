/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Geelen, "OpenAI's proof of the Cycle
   Double Cover Theorem", arXiv:2607.15399 (v1), https://arxiv.org/abs/2607.15399v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.NowhereZeroFlow.Basic
public import PaperLib.Combinatorics.NowhereZeroFlow.Jaeger
public import Mathlib.Algebra.Module.Pi
public import Papers.arxiv_2607_15399.EdgeBicolouring

import Mathlib.Algebra.BigOperators.Fin

/-!
# Linear Algebra Formulation of Edge-Bicolourings on Cubic Multigraphs

This module formalizes Section 2 (lines 84–117) of Jim Geelen's notes
*OpenAI's proof of the Cycle Double Cover Theorem* (`arXiv:2607.15399`, `v1`), reducing existence
of an edge-bicolouring (and hence a cycle double cover) on a cubic multigraph admitting a
nowhere-zero `𝔽₂³`-flow (`Fin 3 → ZMod 2`) to solvability of a system of linear equations over
`𝔽₂` (`ZMod 2`), building directly on the characteristic-`2` flow characterizations in
`PaperLib.Combinatorics.NowhereZeroFlow.Jaeger`.

1. **Cubic looplessness and incident-edge enumerations**:
   - `loopless_of_cubic_of_isNowhereZeroFlow`: any finite-edge cubic multigraph admitting a
     nowhere-zero `𝔽₂³`-flow is automatically loopless.
   - `cubicIncEquiv` and `exists_cubicIncEquiv`: incident-edge enumerations
     `∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}` on a finite-edge loopless cubic multigraph.
2. **Cyclic incident assignments (`cubicAlpha`, `cubicBeta`)**:
   - Cyclic shifts along `finRotate 3` satisfy
     `{α_{v,a}, α_{v,b}, α_{v,c}} = {f_a, f_b, f_c}` (`cubicAlpha_finset_eq`), even
     multiplicity of every vector in the 6-tuple `(α_{v,·}, β_{v,·})`
     (`even_count_cubicAlpha_cubicBeta`), and `α_{v,e} + β_{v,e} = f_e` when `f` is a flow
     (`cubicAlpha_add_cubicBeta_eq`).
3. **Feasible vertex potentials (`IsFeasiblePotential`) and `𝔽₂`-linear formulation**:
   - `potentialBicolouring` and `isEdgeBicolouring_potentialBicolouring`: any feasible potential
     `p : V(G) → (Fin 3 → ZMod 2)` for a nowhere-zero `𝔽₂³`-flow induces a valid
     edge-bicolouring of `G` (and hence `HasEdgeBicolouring G` and `HasCycleDoubleCover G`).
   - `exists_isFeasiblePotential_iff` and `exists_isFeasiblePotential_iff_oriented`:
     existence of a feasible vertex potential is equivalent to existence of
     `p : V(G) → (Fin 3 → ZMod 2)` and `z : E(G) → ZMod 2` satisfying
     `p_u + p_v + z_e • f_e = α_{u,e} + α_{v,e}` for every edge `e = uv`.

## Main declarations

* `Papers.arxiv_2607_15399.loopless_of_cubic_of_isNowhereZeroFlow`,
  `Papers.arxiv_2607_15399.cubicIncEquiv`,
  `Papers.arxiv_2607_15399.exists_cubicIncEquiv`.
* `Papers.arxiv_2607_15399.cubicAlpha`, `Papers.arxiv_2607_15399.cubicBeta`,
  `Papers.arxiv_2607_15399.cubicAlpha_finset_eq`,
  `Papers.arxiv_2607_15399.cubicBeta_finset_eq`,
  `Papers.arxiv_2607_15399.even_count_cubicAlpha_cubicBeta`,
  `Papers.arxiv_2607_15399.sum_enum_eq_zero`,
  `Papers.arxiv_2607_15399.cubicAlpha_add_cubicBeta_eq`,
  `Papers.arxiv_2607_15399.cubicAlpha_add_cubicBeta_eq_of_isLink`.
* `Papers.arxiv_2607_15399.IsFeasiblePotential`,
  `Papers.arxiv_2607_15399.potentialBicolouring`,
  `Papers.arxiv_2607_15399.isEdgeBicolouring_potentialBicolouring`,
  `Papers.arxiv_2607_15399.hasEdgeBicolouring_of_isFeasiblePotential`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_of_isFeasiblePotential`,
  `Papers.arxiv_2607_15399.exists_isFeasiblePotential_iff`,
  `Papers.arxiv_2607_15399.exists_isFeasiblePotential_iff_oriented`.

## Source correspondence

Source file: `cycle_double_cover.tex`:

* Section 1, lines 77–78 and Section 2, line 84 (looplessness of cubic graphs supporting a
  nowhere-zero `𝔽₂³`-flow and incident-edge enumeration):
  `loopless_of_cubic_of_isNowhereZeroFlow`, `cubicIncEquiv`, `exists_cubicIncEquiv`.
* Section 2, lines 86–92 (`α_{v,e}`, `β_{v,e}`, set equality, and even occurrence in the 6-tuple):
  `cubicAlpha`, `cubicBeta`, `cubicAlpha_finset_eq`, `cubicBeta_finset_eq`,
  `even_count_cubicAlpha_cubicBeta`.
* Section 2, lines 93–97 (`\label{equal}` and induced edge-bicolouring / cycle double cover):
  `IsFeasiblePotential`, `potentialBicolouring`, `isEdgeBicolouring_potentialBicolouring`,
  `hasCycleDoubleCover_of_isFeasiblePotential`.
* Section 2, lines 99–117 (`α_{v,e} + β_{v,e} = f_e` and equivalence `\label{equal}` ↔
  `\label{formulation}`): `cubicAlpha_add_cubicBeta_eq`,
  `cubicAlpha_add_cubicBeta_eq_of_isLink`, `exists_isFeasiblePotential_iff`,
  `exists_isFeasiblePotential_iff_oriented`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15399

open Set Function
open scoped BigOperators Graph

universe u v w

/-! ### Characteristic-2 Algebraic Helpers and Cubic Looplessness -/

section CharTwoFlows

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem zmod2_add_self {M : Type w} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private theorem zmod2_add_eq_zero_iff {M : Type w} [AddCommGroup M] [Module (ZMod 2) M]
    {x y : M} : x + y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zmod2_add_self x⟩
  calc
    x = x + (y + y) := by rw [zmod2_add_self, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

/-- Every finite-edge cubic multigraph supporting a nowhere-zero `(Fin 3 → ZMod 2)`-flow is
loopless: a loop at `v` would leave a single non-loop edge `e'` incident with `v`, forcing
`0 = o.boundary f v = f e'`, contradicting nowhere-zeroness. -/
theorem loopless_of_cubic_of_isNowhereZeroFlow [Finite E(G)] (hcub : ∀ v ∈ V(G), G.degree v = 3)
    {o : G.Orientation} {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f) :
    G.Loopless where
  not_isLoopAt e₀ v₀ hloop := by
    let _ := Fintype.ofFinite E(G)
    classical
    have hv₀ : v₀ ∈ V(G) := hloop.vertex_mem
    have hdeg : G.degree v₀ = 3 := hcub v₀ hv₀
    rw [G.degree_eq_nonloopIncidenceCount_add_two_mul (G.finite_incidenceSet v₀)] at hdeg
    have hpos : 0 < (G.loopSet v₀).ncard := (Set.ncard_pos (G.finite_loopSet v₀)).mpr ⟨e₀, hloop⟩
    have hnl1 : G.nonloopIncidenceCount v₀ = 1 := by omega
    rw [G.nonloopIncidenceCount_def] at hnl1
    obtain ⟨e₁, he₁_eq⟩ := Set.ncard_eq_one.mp hnl1
    have he₁_mem_sdiff : e₁ ∈ G.incidenceSet v₀ \ G.loopSet v₀ := he₁_eq ▸ mem_singleton e₁
    have he₁_nl : G.IsNonloopAt e₁ v₀ := Graph.isNonloopAt_iff_inc_not_isLoopAt.mpr he₁_mem_sdiff
    let e' : E(G) := ⟨e₁, he₁_nl.edge_mem⟩
    have hfilt : (Finset.univ.filter fun e : E(G) ↦ G.IsNonloopAt e.1 v₀) = {e'} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ he₁_nl⟩
      have hm : e.1 ∈ G.incidenceSet v₀ \ G.loopSet v₀ :=
        Graph.isNonloopAt_iff_inc_not_isLoopAt.mp h
      exact mem_singleton_iff.mp (he₁_eq ▸ hm)
    obtain ⟨hflow, hnz⟩ := (o.isNowhereZeroFlow_def f).mp hf
    have hzero : o.boundary f ⟨v₀, hv₀⟩ = 0 := (o.isFlow_def f).mp hflow ⟨v₀, hv₀⟩
    rw [o.boundary_eq_sum_isNonloopAt_of_add_self_eq_zero zmod2_add_self f ⟨v₀, hv₀⟩, hfilt,
      Finset.sum_singleton] at hzero
    exact hnz e' hzero

/-- Canonical incident-edge enumeration `Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}` at each vertex `v`
of a finite-edge loopless 3-regular multigraph `G`. -/
noncomputable def cubicIncEquiv [Finite E(G)] (hloop : G.Loopless)
    (hcub : ∀ v ∈ V(G), G.degree v = 3) (v : V(G)) :
    Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1} := by
  have _ : G.Loopless := hloop
  let _ : Fintype (G.incidenceSet v.1) := (G.finite_incidenceSet v.1).fintype
  have hcard : Fintype.card (G.incidenceSet v.1) = 3 := by
    rw [Set.fintypeCard_eq_ncard, ← G.incidenceCount_def, ← G.degree_eq_incidenceCount]
    exact hcub v.1 v.2
  let eSub : G.incidenceSet v.1 ≃ {e : E(G) // G.Inc e.1 v.1} :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.edge_mem⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (finCongr hcard.symm).trans ((Fintype.equivFin (G.incidenceSet v.1)).symm.trans eSub)

/-- Every finite-edge loopless 3-regular multigraph admits a family of incident-edge enumerations
`∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}`. -/
theorem exists_cubicIncEquiv [Finite E(G)] (hloop : G.Loopless)
    (hcub : ∀ v ∈ V(G), G.degree v = 3) :
    Nonempty (∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) :=
  ⟨cubicIncEquiv hloop hcub⟩

end CharTwoFlows

/-! ### Cyclic Incident Assignments `cubicAlpha` and `cubicBeta` -/

section CubicAlphaBeta

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Cyclic first-neighbour edge value `α_{v,e} ∈ 𝔽₂³` at `(v, e)`: when `e` is incident with `v`,
`cubicAlpha enum f v e` returns `f` evaluated at the next incident edge under `finRotate 3` along
`enum v`, and `0` otherwise. -/
noncomputable def cubicAlpha (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) (e : E(G)) : Fin 3 → ZMod 2 := by
  classical
  exact if h : G.Inc e.1 v.1 then f (enum v (finRotate 3 ((enum v).symm ⟨e, h⟩))).1 else 0

/-- Cyclic second-neighbour edge value `β_{v,e} ∈ 𝔽₂³` at `(v, e)`: when `e` is incident with `v`,
`cubicBeta enum f v e` returns `f` evaluated at the second-next incident edge under `finRotate 3`
along `enum v`, and `0` otherwise. -/
noncomputable def cubicBeta (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) (e : E(G)) : Fin 3 → ZMod 2 := by
  classical
  exact if h : G.Inc e.1 v.1 then
    f (enum v (finRotate 3 (finRotate 3 ((enum v).symm ⟨e, h⟩)))).1
  else 0

theorem cubicAlpha_def [DecidableRel G.Inc]
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) (e : E(G)) :
    cubicAlpha enum f v e =
      if h : G.Inc e.1 v.1 then f (enum v (finRotate 3 ((enum v).symm ⟨e, h⟩))).1 else 0 := by
  unfold cubicAlpha
  congr

theorem cubicBeta_def [DecidableRel G.Inc]
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) (e : E(G)) :
    cubicBeta enum f v e =
      if h : G.Inc e.1 v.1 then
        f (enum v (finRotate 3 (finRotate 3 ((enum v).symm ⟨e, h⟩)))).1
      else 0 := by
  unfold cubicBeta
  congr

/-- Evaluation of `cubicAlpha` on the `i`-th enumerated incident edge `(enum v i).1`. -/
theorem cubicAlpha_enum_apply (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) (i : Fin 3) :
    cubicAlpha enum f v (enum v i).1 = f (enum v (finRotate 3 i)).1 := by
  classical
  have hinc : G.Inc (enum v i).1.1 v.1 := (enum v i).2
  simp [cubicAlpha_def, hinc]

/-- Evaluation of `cubicBeta` on the `i`-th enumerated incident edge `(enum v i).1`. -/
theorem cubicBeta_enum_apply (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) (i : Fin 3) :
    cubicBeta enum f v (enum v i).1 = f (enum v (finRotate 3 (finRotate 3 i))).1 := by
  classical
  have hinc : G.Inc (enum v i).1.1 v.1 := (enum v i).2
  simp [cubicBeta_def, hinc]

@[simp]
theorem cubicAlpha_enum_zero (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) :
    cubicAlpha enum f v (enum v 0).1 = f (enum v 1).1 :=
  cubicAlpha_enum_apply enum f v 0

@[simp]
theorem cubicAlpha_enum_one (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) :
    cubicAlpha enum f v (enum v 1).1 = f (enum v 2).1 :=
  cubicAlpha_enum_apply enum f v 1

@[simp]
theorem cubicAlpha_enum_two (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) :
    cubicAlpha enum f v (enum v 2).1 = f (enum v 0).1 :=
  cubicAlpha_enum_apply enum f v 2

@[simp]
theorem cubicBeta_enum_zero (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) :
    cubicBeta enum f v (enum v 0).1 = f (enum v 2).1 :=
  cubicBeta_enum_apply enum f v 0

@[simp]
theorem cubicBeta_enum_one (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) :
    cubicBeta enum f v (enum v 1).1 = f (enum v 0).1 :=
  cubicBeta_enum_apply enum f v 1

@[simp]
theorem cubicBeta_enum_two (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) :
    cubicBeta enum f v (enum v 2).1 = f (enum v 1).1 :=
  cubicBeta_enum_apply enum f v 2

/-- For `a = (enum v 0).1, b = (enum v 1).1, c = (enum v 2).1`, the set of `α`-values at `v`
coincides with `{f a, f b, f c}`. -/
theorem cubicAlpha_finset_eq (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) :
    ({cubicAlpha enum f v (enum v 0).1, cubicAlpha enum f v (enum v 1).1,
        cubicAlpha enum f v (enum v 2).1} : Finset (Fin 3 → ZMod 2)) =
      {f (enum v 0).1, f (enum v 1).1, f (enum v 2).1} := by
  simp only [cubicAlpha_enum_zero, cubicAlpha_enum_one, cubicAlpha_enum_two]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- For `a = (enum v 0).1, b = (enum v 1).1, c = (enum v 2).1`, the set of `β`-values at `v`
coincides with `{f a, f b, f c}`. -/
theorem cubicBeta_finset_eq (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) :
    ({cubicBeta enum f v (enum v 0).1, cubicBeta enum f v (enum v 1).1,
        cubicBeta enum f v (enum v 2).1} : Finset (Fin 3 → ZMod 2)) =
      {f (enum v 0).1, f (enum v 1).1, f (enum v 2).1} := by
  simp only [cubicBeta_enum_zero, cubicBeta_enum_one, cubicBeta_enum_two]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Every vector `x : Fin 3 → ZMod 2` occurs an even number of times in the 6-tuple
`[α_{v,a}, α_{v,b}, α_{v,c}, β_{v,a}, β_{v,b}, β_{v,c}]`. -/
theorem even_count_cubicAlpha_cubicBeta (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (v : V(G)) (x : Fin 3 → ZMod 2) :
    Even ([cubicAlpha enum f v (enum v 0).1, cubicAlpha enum f v (enum v 1).1,
      cubicAlpha enum f v (enum v 2).1, cubicBeta enum f v (enum v 0).1,
      cubicBeta enum f v (enum v 1).1, cubicBeta enum f v (enum v 2).1].count x) := by
  simp only [cubicAlpha_enum_zero, cubicAlpha_enum_one, cubicAlpha_enum_two,
    cubicBeta_enum_zero, cubicBeta_enum_one, cubicBeta_enum_two, List.count_cons, List.count_nil]
  refine ⟨(if f (enum v 0).1 == x then 1 else 0) + (if f (enum v 1).1 == x then 1 else 0) +
    (if f (enum v 2).1 == x then 1 else 0), ?_⟩
  omega

/-- On a loopless finite-edge multigraph with incident-edge enumeration `enum`, any flow
`g : E(G) → M` into a `ZMod 2`-module satisfies `g a + g b + g c = 0` at every vertex `v`. -/
theorem sum_enum_eq_zero {M : Type w} [AddCommGroup M] [Module (ZMod 2) M] [Finite E(G)]
    (hloop : G.Loopless) (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    {o : G.Orientation} {g : E(G) → M} (hg : o.IsFlow g) (v : V(G)) :
    g (enum v 0).1 + g (enum v 1).1 + g (enum v 2).1 = 0 := by
  let _ := Fintype.ofFinite E(G)
  classical
  have _ : G.Loopless := hloop
  have hsum : (∑ e : E(G) with G.Inc e.1 v.1, g e) = 0 :=
    (o.isFlow_iff_forall_sum_inc_eq_zero_of_loopless g).mp hg v
  have hbij : (∑ i : Fin 3, g (enum v i).1) = ∑ e : E(G) with G.Inc e.1 v.1, g e := by
    refine Finset.sum_bij (fun i _ ↦ (enum v i).1)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (enum v i).2⟩)
      (fun i₁ _ i₂ _ h ↦ (enum v).injective (Subtype.ext h))
      (fun e he ↦ ⟨(enum v).symm ⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  rw [Fin.sum_univ_three] at hbij
  exact hbij.trans hsum

/-- When `G` is loopless and `f` is an `𝔽₂³`-flow, `α_{v,e} + β_{v,e} = f_e` for every incident
pair `(v, e)`. -/
theorem cubicAlpha_add_cubicBeta_eq [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsFlow f) {v : V(G)} {e : E(G)} (he : G.Inc e.1 v.1) :
    cubicAlpha enum f v e + cubicBeta enum f v e = f e := by
  have hsum := sum_enum_eq_zero hloop enum hf v
  have hi : (enum v ((enum v).symm ⟨e, he⟩)).1 = e :=
    congrArg Subtype.val ((enum v).apply_symm_apply ⟨e, he⟩)
  generalize (enum v).symm ⟨e, he⟩ = i at hi
  rw [← hi]
  fin_cases i
  · simp only [Fin.zero_eta, cubicAlpha_enum_zero, cubicBeta_enum_zero]
    exact zmod2_add_eq_zero_iff.mp (by
      calc f (enum v 1).1 + f (enum v 2).1 + f (enum v 0).1
        _ = f (enum v 0).1 + f (enum v 1).1 + f (enum v 2).1 := by abel
        _ = 0 := hsum)
  · simp only [Fin.mk_one, cubicAlpha_enum_one, cubicBeta_enum_one]
    exact zmod2_add_eq_zero_iff.mp (by
      calc f (enum v 2).1 + f (enum v 0).1 + f (enum v 1).1
        _ = f (enum v 0).1 + f (enum v 1).1 + f (enum v 2).1 := by abel
        _ = 0 := hsum)
  · simp only [Fin.reduceFinMk, cubicAlpha_enum_two, cubicBeta_enum_two]
    exact zmod2_add_eq_zero_iff.mp hsum

/-- For any edge `e` linking `u` and `v` in a loopless graph supporting an `𝔽₂³`-flow `f`,
`α_{v,e} + β_{v,e} = α_{u,e} + β_{u,e}`. -/
theorem cubicAlpha_add_cubicBeta_eq_of_isLink [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsFlow f) {e : E(G)} {u v : V(G)}
    (hlink : G.IsLink e.1 u.1 v.1) :
    cubicAlpha enum f v e + cubicBeta enum f v e =
      cubicAlpha enum f u e + cubicBeta enum f u e := by
  rw [cubicAlpha_add_cubicBeta_eq hloop enum hf hlink.inc_right,
    cubicAlpha_add_cubicBeta_eq hloop enum hf hlink.inc_left]

end CubicAlphaBeta

/-! ### Feasible Vertex Potentials and Reduction to Linear System over `ZMod 2` -/

section FeasiblePotential

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- A vertex assignment `p : V(G) → (Fin 3 → ZMod 2)` is a *feasible potential* with respect to
`enum` and `f` if for every edge `e` linking `u` and `v`, the unordered pair
`{p_v + α_{v,e}, p_v + β_{v,e}}` coincides with `{p_u + α_{u,e}, p_u + β_{u,e}}`. -/
def IsFeasiblePotential (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (p : V(G) → (Fin 3 → ZMod 2)) : Prop :=
  ∀ (e : E(G)) (u v : V(G)), G.IsLink e.1 u.1 v.1 →
    ({p v + cubicAlpha enum f v e, p v + cubicBeta enum f v e} : Finset (Fin 3 → ZMod 2)) =
      {p u + cubicAlpha enum f u e, p u + cubicBeta enum f u e}

theorem isFeasiblePotential_def (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (p : V(G) → (Fin 3 → ZMod 2)) :
    IsFeasiblePotential G enum f p =
      ∀ (e : E(G)) (u v : V(G)), G.IsLink e.1 u.1 v.1 →
        ({p v + cubicAlpha enum f v e, p v + cubicBeta enum f v e} : Finset (Fin 3 → ZMod 2)) =
          {p u + cubicAlpha enum f u e, p u + cubicBeta enum f u e} := (rfl)

@[simp, grind =]
theorem isFeasiblePotential_iff (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (p : V(G) → (Fin 3 → ZMod 2)) :
    IsFeasiblePotential G enum f p ↔
      ∀ (e : E(G)) (u v : V(G)), G.IsLink e.1 u.1 v.1 →
        ({p v + cubicAlpha enum f v e, p v + cubicBeta enum f v e} : Finset (Fin 3 → ZMod 2)) =
          {p u + cubicAlpha enum f u e, p u + cubicBeta enum f u e} := Iff.rfl

variable {G}

/-- Edge-colour pair assignment induced by a vertex potential `p` and orientation `o`: assigns to
each edge `e : E(G)` the pair `{p_{tail(e)} + α_{tail(e),e}, p_{tail(e)} + β_{tail(e),e}}`. -/
noncomputable def potentialBicolouring (o : G.Orientation)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (p : V(G) → (Fin 3 → ZMod 2)) (e : E(G)) :
    Finset (Fin 3 → ZMod 2) :=
  {p (o.tail e) + cubicAlpha enum f (o.tail e) e,
    p (o.tail e) + cubicBeta enum f (o.tail e) e}

theorem potentialBicolouring_def (o : G.Orientation)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (p : V(G) → (Fin 3 → ZMod 2)) (e : E(G)) :
    potentialBicolouring o enum f p e =
      {p (o.tail e) + cubicAlpha enum f (o.tail e) e,
        p (o.tail e) + cubicBeta enum f (o.tail e) e} := (rfl)

/-- When `p` is a feasible potential, `potentialBicolouring o enum f p e` agrees with
`{p v + α_{v,e}, p v + β_{v,e}}` at either endpoint `v` of `e`. -/
theorem potentialBicolouring_eq_of_inc {o : G.Orientation}
    {enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}}
    {f : E(G) → (Fin 3 → ZMod 2)} {p : V(G) → (Fin 3 → ZMod 2)}
    (hp : IsFeasiblePotential G enum f p) {e : E(G)} {v : V(G)} (hv : G.Inc e.1 v.1) :
    potentialBicolouring o enum f p e =
      {p v + cubicAlpha enum f v e, p v + cubicBeta enum f v e} := by
  rcases hv.eq_or_eq_of_isLink (o.isLink e) with h | h
  · have hvt : v = o.tail e := Subtype.ext h
    subst hvt
    rfl
  · have hvh : v = o.head e := Subtype.ext h
    subst hvh
    exact ((isFeasiblePotential_iff G enum f p).mp hp e (o.tail e) (o.head e) (o.isLink e)).symm

/-- For a nowhere-zero `𝔽₂³`-flow `f` on a loopless finite-edge multigraph, any feasible potential
`p` induces a valid edge-bicolouring `potentialBicolouring o enum f p`. -/
theorem isEdgeBicolouring_potentialBicolouring [Finite E(G)] (hloop : G.Loopless)
    {o : G.Orientation} {enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f)
    {p : V(G) → (Fin 3 → ZMod 2)} (hp : IsFeasiblePotential G enum f p) :
    IsEdgeBicolouring G (potentialBicolouring o enum f p) := by
  classical
  obtain ⟨hflow, hnz⟩ := (o.isNowhereZeroFlow_def f).mp hf
  have hne_pair {v : V(G)} {e : E(G)} (hve : G.Inc e.1 v.1) :
      p v + cubicAlpha enum f v e ≠ p v + cubicBeta enum f v e := by
    intro heq
    have hab : cubicAlpha enum f v e = cubicBeta enum f v e := add_left_cancel heq
    have hsum := cubicAlpha_add_cubicBeta_eq hloop enum hflow hve
    rw [hab, zmod2_add_self] at hsum
    exact hnz e hsum.symm
  rw [isEdgeBicolouring_iff_of_loopless hloop]
  refine ⟨fun e ↦ Finset.card_pair (hne_pair (o.tail_inc e)), fun x v₀ hv₀ ↦ ?_⟩
  let v : V(G) := ⟨v₀, hv₀⟩
  let C := potentialBicolouring o enum f p
  have hcard_eq :
      {e : E(G) | G.Inc e.1 v₀ ∧ x ∈ C e}.ncard =
        (Finset.univ.filter fun i : Fin 3 ↦ x ∈ C (enum v i).1).card := by
    let Sfin : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ x ∈ C (enum v i).1
    have himg : {e : E(G) | G.Inc e.1 v₀ ∧ x ∈ C e} =
        (fun i : Fin 3 ↦ (enum v i).1) '' (Sfin : Set (Fin 3)) := by
      ext e
      simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, Sfin, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨hinc, hx⟩ ↦ ⟨(enum v).symm ⟨e, hinc⟩, ?_, ?_⟩, ?_⟩
      · simpa using hx
      · simp
      · rintro ⟨i, hx, rfl⟩
        exact ⟨(enum v i).2, hx⟩
    have hinj : Injective (fun i : Fin 3 ↦ (enum v i).1) :=
      fun i₁ i₂ h ↦ (enum v).injective (Subtype.ext h)
    rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rw [hcard_eq]
  have hterm (i : Fin 3) :
      (if x ∈ C (enum v i).1 then 1 else 0) =
        [cubicAlpha enum f v (enum v i).1, cubicBeta enum f v (enum v i).1].count (x + p v) := by
    have hC_eq : C (enum v i).1 =
        {p v + cubicAlpha enum f v (enum v i).1, p v + cubicBeta enum f v (enum v i).1} :=
      potentialBicolouring_eq_of_inc hp (enum v i).2
    have hne_i : p v + cubicAlpha enum f v (enum v i).1 ≠
        p v + cubicBeta enum f v (enum v i).1 := hne_pair (enum v i).2
    have hiff (y : Fin 3 → ZMod 2) : x = p v + y ↔ y = x + p v := by
      constructor <;> intro h
      · calc y = p v + (p v + y) := by rw [← add_assoc, zmod2_add_self, zero_add]
          _ = x + p v := by rw [← h, add_comm]
      · rw [h, ← add_assoc, add_comm (p v) x, add_assoc, zmod2_add_self, add_zero]
    rw [hC_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, hiff, List.count_cons, List.count_nil,
      beq_iff_eq]
    by_cases h1 : cubicAlpha enum f v (enum v i).1 = x + p v <;>
      by_cases h2 : cubicBeta enum f v (enum v i).1 = x + p v
    · exact absurd (by rw [h1, h2]) hne_i
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hfilter_card :
      (Finset.univ.filter fun i : Fin 3 ↦ x ∈ C (enum v i).1).card =
        ∑ i : Fin 3, if x ∈ C (enum v i).1 then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hfilter_card, Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
  have hperm :
      [cubicAlpha enum f v (enum v 0).1, cubicBeta enum f v (enum v 0).1].count (x + p v) +
        [cubicAlpha enum f v (enum v 1).1, cubicBeta enum f v (enum v 1).1].count (x + p v) +
        [cubicAlpha enum f v (enum v 2).1, cubicBeta enum f v (enum v 2).1].count (x + p v) =
      [cubicAlpha enum f v (enum v 0).1, cubicAlpha enum f v (enum v 1).1,
        cubicAlpha enum f v (enum v 2).1, cubicBeta enum f v (enum v 0).1,
        cubicBeta enum f v (enum v 1).1, cubicBeta enum f v (enum v 2).1].count (x + p v) := by
    simp only [List.count_cons, List.count_nil]
    omega
  rw [hperm]
  exact even_count_cubicAlpha_cubicBeta enum f v (x + p v)

/-- Existence of a feasible vertex potential for a nowhere-zero `𝔽₂³`-flow on a finite-edge
loopless multigraph yields `HasEdgeBicolouring G`. -/
theorem hasEdgeBicolouring_of_isFeasiblePotential [Finite E(G)] (hloop : G.Loopless)
    {o : G.Orientation} {enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f)
    {p : V(G) → (Fin 3 → ZMod 2)} (hp : IsFeasiblePotential G enum f p) :
    HasEdgeBicolouring G :=
  (isEdgeBicolouring_potentialBicolouring hloop hf hp).hasEdgeBicolouring

/-- Existence of a feasible vertex potential for a nowhere-zero `𝔽₂³`-flow on a finite loopless
multigraph yields `HasCycleDoubleCover G`. -/
theorem hasCycleDoubleCover_of_isFeasiblePotential [Finite V(G)] [Finite E(G)] (hloop : G.Loopless)
    {o : G.Orientation} {enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f)
    {p : V(G) → (Fin 3 → ZMod 2)} (hp : IsFeasiblePotential G enum f p) :
    HasCycleDoubleCover G :=
  (hasEdgeBicolouring_iff_hasCycleDoubleCover (G := G)).mp
    (hasEdgeBicolouring_of_isFeasiblePotential hloop hf hp)

private theorem pair_eq_pair_iff_exists_zmod2 [DecidableEq (Fin 3 → ZMod 2)]
    {a b y : Fin 3 → ZMod 2} :
    ({a, a + y} : Finset (Fin 3 → ZMod 2)) = {b, b + y} ↔
      ∃ z : ZMod 2, a = b + z • y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ha : a ∈ ({b, b + y} : Finset (Fin 3 → ZMod 2)) := h ▸ Finset.mem_insert_self a _
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ⟨0, by simp⟩
    · rw [Finset.mem_singleton] at ha'
      exact ⟨1, by simpa using ha'⟩
  · rintro ⟨z, rfl⟩
    have hz : z = 0 ∨ z = 1 := by revert z; decide
    rcases hz with rfl | rfl
    · simp
    · rw [one_smul]
      have hbw : b + y + y = b := by rw [add_assoc, zmod2_add_self, add_zero]
      rw [hbw, Finset.pair_comm]

/-- **Linear System Characterization of Feasible Potentials (Oriented Form)**: on a loopless
finite-edge multigraph with `o.IsFlow f`, a feasible vertex potential exists if and only if there
exist `p : V(G) → (Fin 3 → ZMod 2)` and `z : E(G) → ZMod 2` satisfying
`p (o.tail e) + p (o.head e) + z e • f e = α_{tail(e),e} + α_{head(e),e}` for all `e : E(G)`. -/
theorem exists_isFeasiblePotential_iff_oriented [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsFlow f) :
    (∃ p, IsFeasiblePotential G enum f p) ↔
      ∃ (p : V(G) → (Fin 3 → ZMod 2)) (z : E(G) → ZMod 2),
        ∀ e : E(G),
          p (o.tail e) + p (o.head e) + z e • f e =
            cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e := by
  classical
  have hbeta_eq {v : V(G)} {e : E(G)} (hve : G.Inc e.1 v.1) :
      cubicBeta enum f v e = cubicAlpha enum f v e + f e := by
    have h := cubicAlpha_add_cubicBeta_eq hloop enum hf hve
    calc cubicBeta enum f v e
      _ = cubicAlpha enum f v e + (cubicAlpha enum f v e + cubicBeta enum f v e) := by
          rw [← add_assoc, zmod2_add_self, zero_add]
      _ = cubicAlpha enum f v e + f e := by rw [h]
  have hlin_iff (p : V(G) → (Fin 3 → ZMod 2)) (z : E(G)) (zz : ZMod 2) (u v : V(G)) :
      p v + cubicAlpha enum f v z = p u + cubicAlpha enum f u z + zz • f z ↔
        p u + p v + zz • f z = cubicAlpha enum f u z + cubicAlpha enum f v z := by
    rw [← zmod2_add_eq_zero_iff (x := p v + cubicAlpha enum f v z),
      ← zmod2_add_eq_zero_iff (x := p u + p v + zz • f z)]
    have hcomm :
        p v + cubicAlpha enum f v z + (p u + cubicAlpha enum f u z + zz • f z) =
          p u + p v + zz • f z + (cubicAlpha enum f u z + cubicAlpha enum f v z) := by abel
    rw [hcomm]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, z, hpz⟩ ↦
      ⟨p, (isFeasiblePotential_iff G enum f p).mpr fun e u v hlink ↦ ?_⟩⟩
  · have hex (e : E(G)) : ∃ ze : ZMod 2,
        p (o.tail e) + p (o.head e) + ze • f e =
          cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e := by
      have heq := (isFeasiblePotential_iff G enum f p).mp hp e (o.tail e) (o.head e) (o.isLink e)
      rw [hbeta_eq (o.head_inc e), hbeta_eq (o.tail_inc e), ← add_assoc, ← add_assoc] at heq
      obtain ⟨ze, hze⟩ := pair_eq_pair_iff_exists_zmod2.mp heq
      exact ⟨ze, (hlin_iff p e ze (o.tail e) (o.head e)).mp hze⟩
    exact ⟨p, fun e ↦ (hex e).choose, fun e ↦ (hex e).choose_spec⟩
  · have hlink_eq : p u + p v + z e • f e = cubicAlpha enum f u e + cubicAlpha enum f v e := by
      rcases (o.isLink e).eq_and_eq_or_eq_and_eq hlink with ⟨htu, hhv⟩ | ⟨htv, hhu⟩
      · have hu : o.tail e = u := Subtype.ext htu
        have hv : o.head e = v := Subtype.ext hhv
        rw [← hu, ← hv]
        exact hpz e
      · have hv : o.tail e = v := Subtype.ext htv
        have hu : o.head e = u := Subtype.ext hhu
        rw [add_comm (p u) (p v), add_comm (cubicAlpha enum f u e), ← hv, ← hu]
        exact hpz e
    rw [hbeta_eq hlink.inc_right, hbeta_eq hlink.inc_left, ← add_assoc, ← add_assoc]
    exact pair_eq_pair_iff_exists_zmod2.mpr ⟨z e, (hlin_iff p e (z e) u v).mpr hlink_eq⟩

/-- **Linear System Characterization of Feasible Potentials (Symmetric Link Form)**: on a loopless
finite-edge multigraph with `o.IsFlow f`, a feasible vertex potential exists if and only if there
exist `p : V(G) → (Fin 3 → ZMod 2)` and `z : E(G) → ZMod 2` satisfying
`p u + p v + z e • f e = α_{u,e} + α_{v,e}` whenever `G.IsLink e.1 u.1 v.1`. -/
theorem exists_isFeasiblePotential_iff [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsFlow f) :
    (∃ p, IsFeasiblePotential G enum f p) ↔
      ∃ (p : V(G) → (Fin 3 → ZMod 2)) (z : E(G) → ZMod 2),
        ∀ (e : E(G)) (u v : V(G)), G.IsLink e.1 u.1 v.1 →
          p u + p v + z e • f e = cubicAlpha enum f u e + cubicAlpha enum f v e := by
  rw [exists_isFeasiblePotential_iff_oriented hloop enum hf]
  refine ⟨fun ⟨p, z, hpz⟩ ↦ ⟨p, z, fun e u v hlink ↦ ?_⟩,
    fun ⟨p, z, hpz⟩ ↦ ⟨p, z, fun e ↦ hpz e (o.tail e) (o.head e) (o.isLink e)⟩⟩
  rcases (o.isLink e).eq_and_eq_or_eq_and_eq hlink with ⟨htu, hhv⟩ | ⟨htv, hhu⟩
  · have hu : o.tail e = u := Subtype.ext htu
    have hv : o.head e = v := Subtype.ext hhv
    rw [← hu, ← hv]
    exact hpz e
  · have hv : o.tail e = v := Subtype.ext htv
    have hu : o.head e = u := Subtype.ext hhu
    rw [add_comm (p u) (p v), add_comm (cubicAlpha enum f u e), ← hv, ← hu]
    exact hpz e

end FeasiblePotential

end Papers.arxiv_2607_15399
