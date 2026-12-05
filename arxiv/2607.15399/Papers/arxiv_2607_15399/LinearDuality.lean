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

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2607_15399.LinearFormulation

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear Duality over `𝔽₂` and Completion of the Cubic Proof

This module formalizes Section 3 (lines 119–170) of Jim Geelen's notes
*OpenAI's proof of the Cycle Double Cover Theorem* (`arXiv:2607.15399`, `v1`), proving via linear
duality over `𝔽₂` (`ZMod 2`), three-dimensional `𝔽₂³` orthogonality, and degree–cut parity that
the potential linear system from Section 2 is always solvable on any finite cubic multigraph
admitting a nowhere-zero `𝔽₂³`-flow.

1. **Linear map model and `𝔽₂` Farkas/Fredholm duality (lines 121–140)**:
   - `potentialLinearMap` and `potentialRHS`: linear operator
     `L (p, z) e = p_{tail(e)} + p_{head(e)} + z_e • f_e` and right-hand side
     `α_{tail(e),e} + α_{head(e),e}`.
   - `exists_dual_witness_of_notMem_range_potentialLinearMap`: unsolvability yields a dual edge
     witness `y : E(G) → (Fin 3 → ZMod 2)` satisfying `\label{constantterm}` and vanishing on
     `LinearMap.range L`.
   - `sum_potentialLinearMap_dotProduct_eq` and
     `sum_inc_eq_zero_and_dotProduct_eq_zero_of_forall_eq_zero`: rearranging by vertices and edges
     forces `\label{flow}` (`∑_{e ∼ v} y_e = 0`, i.e. `o.IsFlow y`) and `\label{orthogonal}`
     (`f_e ⬝ᵥ y_e = 0`).
2. **Vertex invariants and `𝔽₂³` orthogonality (Claims 1 and 2, lines 142–159)**:
   - `cubicAlpha_dotProduct_eq_of_inc` and `exists_vertex_delta` (Claim 1): at every vertex `v`,
     `α_{v,e} ⬝ᵥ y_e` takes a common value `δ_v ∈ ZMod 2` across all `e ∼ v`.
   - `existsUnique_ne_zero_orthogonal_f2_cube` and
     `even_ncard_inc_ne_zero_of_delta_eq_zero` (Claim 2): three nonzero vectors in `𝔽₂³` summing
     to `0` admit a unique common nonzero orthogonal vector, forcing `0` or `2` (hence an even
     number of) nonzero `y`-edges at every vertex `v` with `δ_v = 0`.
3. **Cut-parity contradiction and unconditional solvability (lines 161–170)**:
   - `mem_range_potentialLinearMap`, `exists_potential_solution`,
     `exists_isFeasiblePotential`: parity of `(G⁺.edgeCut X).ncard` contradicts
     `\label{constantterm}`, proving unconditional solvability of the potential system.
   - `hasEdgeBicolouring_of_cubic_of_isNowhereZeroFlow` and
     `hasCycleDoubleCover_of_cubic_of_isNowhereZeroFlow`: every finite cubic multigraph supporting
     a nowhere-zero `𝔽₂³`-flow admits an edge-bicolouring and a cycle double cover.

## Main declarations

* `Papers.arxiv_2607_15399.potentialLinearMap`,
  `Papers.arxiv_2607_15399.potentialRHS`,
  `Papers.arxiv_2607_15399.exists_dual_witness_of_notMem_range_potentialLinearMap`,
  `Papers.arxiv_2607_15399.sum_potentialLinearMap_dotProduct_eq`,
  `Papers.arxiv_2607_15399.sum_inc_eq_zero_and_dotProduct_eq_zero_of_forall_eq_zero`.
* `Papers.arxiv_2607_15399.cubicAlpha_dotProduct_eq_of_inc`,
  `Papers.arxiv_2607_15399.exists_vertex_delta`,
  `Papers.arxiv_2607_15399.existsUnique_ne_zero_orthogonal_f2_cube`,
  `Papers.arxiv_2607_15399.zero_or_two_ne_zero_of_delta_eq_zero`,
  `Papers.arxiv_2607_15399.even_ncard_inc_ne_zero_of_delta_eq_zero`.
* `Papers.arxiv_2607_15399.mem_range_potentialLinearMap`,
  `Papers.arxiv_2607_15399.exists_potential_solution_oriented`,
  `Papers.arxiv_2607_15399.exists_potential_solution`,
  `Papers.arxiv_2607_15399.exists_isFeasiblePotential`,
  `Papers.arxiv_2607_15399.hasEdgeBicolouring_of_cubic_of_isNowhereZeroFlow`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_of_cubic_of_isNowhereZeroFlow`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_theta_bool_fin3`.

## Source correspondence

Source file: `cycle_double_cover.tex`:

* Section 3, lines 121–140 (`\label{constantterm}`, and
  `\label{orthogonal}`): `exists_dual_witness_of_notMem_range_potentialLinearMap`,
  `sum_potentialLinearMap_dotProduct_eq`,
  `sum_inc_eq_zero_and_dotProduct_eq_zero_of_forall_eq_zero`.
* Section 3, lines 142–151 (Claim 1, existence of `δ_v` with `α_{v,e} · y_e = δ_v`):
  `cubicAlpha_dotProduct_eq_of_inc`, `exists_vertex_delta`.
* Section 3, lines 153–159 (Claim 2, unique nonzero orthogonal vector in `𝔽₂³` and even nonzero
  degree when `δ_v = 0`): `existsUnique_ne_zero_orthogonal_f2_cube`,
  `zero_or_two_ne_zero_of_delta_eq_zero`, `even_ncard_inc_ne_zero_of_delta_eq_zero`.
* Section 3, lines 161–170 (even cut parity in `G⁺` on `X = {v | δ_v = 0}`, contradiction with
  `\label{constantterm}`, and completion of the cubic theorem):
  `mem_range_potentialLinearMap`, `exists_potential_solution`, `exists_isFeasiblePotential`,
  `hasEdgeBicolouring_of_cubic_of_isNowhereZeroFlow`,
  `hasCycleDoubleCover_of_cubic_of_isNowhereZeroFlow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15399

open Set Function
open scoped BigOperators Graph

universe u v w

/-! ### Linear Operator Model and Duality over `ZMod 2` -/

section LinearDuality

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem zmod2_add_self' {M : Type w} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private theorem zmod2_add_eq_zero_iff' {M : Type w} [AddCommGroup M] [Module (ZMod 2) M]
    {x y : M} : x + y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zmod2_add_self' x⟩
  calc
    x = x + (y + y) := by rw [zmod2_add_self', add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 :=
  (zmod2_eq_zero_or_one x).resolve_left hx

/-- The `ZMod 2`-linear operator `(p, z) ↦ (e ↦ p (o.tail e) + p (o.head e) + z e • f e)`
representing the left-hand side of the potential linear system. -/
def potentialLinearMap (o : G.Orientation) (f : E(G) → (Fin 3 → ZMod 2)) :
    ((V(G) → (Fin 3 → ZMod 2)) × (E(G) → ZMod 2)) →ₗ[ZMod 2] (E(G) → (Fin 3 → ZMod 2)) where
  toFun pz e := pz.1 (o.tail e) + pz.1 (o.head e) + pz.2 e • f e
  map_add' x y := by
    ext e i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, add_smul]
    abel
  map_smul' r x := by
    ext e i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_add, mul_assoc]

@[simp, grind =]
theorem potentialLinearMap_apply (o : G.Orientation) (f : E(G) → (Fin 3 → ZMod 2))
    (pz : (V(G) → (Fin 3 → ZMod 2)) × (E(G) → ZMod 2)) (e : E(G)) :
    potentialLinearMap o f pz e = pz.1 (o.tail e) + pz.1 (o.head e) + pz.2 e • f e := (rfl)

/-- Right-hand side `e ↦ α_{tail(e),e} + α_{head(e),e}` of the potential linear system. -/
noncomputable def potentialRHS (o : G.Orientation)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (e : E(G)) : Fin 3 → ZMod 2 :=
  cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e

theorem potentialRHS_def (o : G.Orientation)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (e : E(G)) :
    potentialRHS o enum f e =
      cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e := (rfl)

@[simp, grind =]
theorem potentialRHS_apply (o : G.Orientation)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) (e : E(G)) :
    potentialRHS o enum f e =
      cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e := (rfl)

/-- Membership of `potentialRHS o enum f` in `LinearMap.range (potentialLinearMap o f)` is
equivalent to solvability of the oriented potential equation. -/
theorem mem_range_potentialLinearMap_iff (o : G.Orientation)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1})
    (f : E(G) → (Fin 3 → ZMod 2)) :
    potentialRHS o enum f ∈ LinearMap.range (potentialLinearMap o f) ↔
      ∃ (p : V(G) → (Fin 3 → ZMod 2)) (z : E(G) → ZMod 2),
        ∀ e : E(G),
          p (o.tail e) + p (o.head e) + z e • f e =
            cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e := by
  simp only [LinearMap.mem_range, Prod.exists, funext_iff, potentialLinearMap_apply,
    potentialRHS_apply]

/-- **Duality Certificate over `ZMod 2`**: if `potentialRHS o enum f` is not in the range of
`potentialLinearMap o f`, there exists `y : E(G) → (Fin 3 → ZMod 2)` having dot-product `1` with
`potentialRHS o enum f` and `0` with every vector in the range. -/
theorem exists_dual_witness_of_notMem_range_potentialLinearMap [Fintype E(G)]
    {o : G.Orientation} {enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}}
    {f : E(G) → (Fin 3 → ZMod 2)}
    (hrhs : potentialRHS o enum f ∉ LinearMap.range (potentialLinearMap o f)) :
    ∃ y : E(G) → (Fin 3 → ZMod 2),
      (∑ e : E(G),
        (cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e) ⬝ᵥ y e) = 1 ∧
      ∀ (p : V(G) → (Fin 3 → ZMod 2)) (z : E(G) → ZMod 2),
        (∑ e : E(G), (p (o.tail e) + p (o.head e) + z e • f e) ⬝ᵥ y e) = 0 := by
  classical
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hrhs inferInstance
  let y : E(G) → (Fin 3 → ZMod 2) := fun e i ↦ φ (Pi.single e (Pi.single i 1))
  have hg_basis (g : E(G) → (Fin 3 → ZMod 2)) :
      g = ∑ e : E(G), ∑ i : Fin 3, (g e i) • Pi.single e (Pi.single i 1) := by
    ext e₀ i₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hinner (e : E(G)) :
        (∑ i : Fin 3,
            g e i * (Pi.single e (Pi.single i (1 : ZMod 2)) : E(G) → Fin 3 → ZMod 2) e₀ i₀) =
          if e = e₀ then g e₀ i₀ else 0 := by
      by_cases he : e = e₀
      · subst he
        simp [Pi.single_apply]
      · simp [he]
    simp [hinner]
  have hφ_eq (g : E(G) → (Fin 3 → ZMod 2)) : φ g = ∑ e : E(G), g e ⬝ᵥ y e := by
    conv_lhs => rw [hg_basis g]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, y]
  refine ⟨y, ?_, fun p z ↦ ?_⟩
  · exact (hφ_eq (potentialRHS o enum f)).symm.trans (zmod2_eq_one_of_ne_zero hφ_ne)
  · have hmem : φ (potentialLinearMap o f (p, z)) ∈
        (LinearMap.range (potentialLinearMap o f)).map φ :=
      ⟨potentialLinearMap o f (p, z), ⟨(p, z), rfl⟩, rfl⟩
    rw [hφ_ker, Submodule.mem_bot] at hmem
    exact (hφ_eq (potentialLinearMap o f (p, z))).symm.trans hmem

/-- **Variable Rearrangement Identity**: on a loopless finite multigraph, grouping
`∑_e (p_{tail(e)} + p_{head(e)} + z_e • f_e) ⬝ᵥ y_e` by vertex and edge variables yields
`∑_v p_v ⬝ᵥ (∑_{e ∼ v} y_e) + ∑_e (f_e ⬝ᵥ y_e) * z_e`. -/
theorem sum_potentialLinearMap_dotProduct_eq [Fintype V(G)] [Fintype E(G)] [DecidableRel G.Inc]
    (hloop : G.Loopless) (o : G.Orientation) (f y : E(G) → (Fin 3 → ZMod 2))
    (p : V(G) → (Fin 3 → ZMod 2)) (z : E(G) → ZMod 2) :
    (∑ e : E(G), (p (o.tail e) + p (o.head e) + z e • f e) ⬝ᵥ y e) =
      (∑ v : V(G), p v ⬝ᵥ (∑ e : E(G) with G.Inc e.1 v.1, y e)) +
        ∑ e : E(G), (f e ⬝ᵥ y e) * z e := by
  let _ : DecidableEq V(G) := Classical.decEq V(G)
  have _ : G.Loopless := hloop
  have hexpand (e : E(G)) :
      (p (o.tail e) + p (o.head e) + z e • f e) ⬝ᵥ y e =
        (p (o.tail e) ⬝ᵥ y e + p (o.head e) ⬝ᵥ y e) + (f e ⬝ᵥ y e) * z e := by
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, mul_comm (z e)]
  simp_rw [hexpand, Finset.sum_add_distrib]
  congr 1
  have hedge_sum (e : E(G)) :
      p (o.tail e) ⬝ᵥ y e + p (o.head e) ⬝ᵥ y e =
        ∑ v : V(G) with G.Inc e.1 v.1, p v ⬝ᵥ y e := by
    have hne : o.tail e ≠ o.head e := fun h ↦
      G.not_isLoopAt e.1 (o.tail e).1 ((o.tail_eq_head_iff_isLoopAt e).mp h)
    have hfilt : (Finset.univ.filter fun v : V(G) ↦ G.Inc e.1 v.1) = {o.tail e, o.head e} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hv ↦ ?_, ?_⟩
      · rcases hv.eq_or_eq_of_isLink (o.isLink e) with h | h
        · exact .inl (Subtype.ext h)
        · exact .inr (Subtype.ext h)
      · rintro (rfl | rfl)
        · exact o.tail_inc e
        · exact o.head_inc e
    rw [hfilt, Finset.sum_pair hne]
  rw [← Finset.sum_add_distrib]
  simp_rw [hedge_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- **Flow and Orthogonality Conditions**: if
`∑_e (p_{tail(e)} + p_{head(e)} + z_e • f_e) ⬝ᵥ y_e = 0` holds for all `p` and `z` on a loopless
finite multigraph, then `∑_{e ∼ v} y_e = 0` for all `v : V(G)` (so `o.IsFlow y`) and
`f e ⬝ᵥ y e = 0` for all `e : E(G)`. -/
theorem sum_inc_eq_zero_and_dotProduct_eq_zero_of_forall_eq_zero [Finite V(G)] [Fintype E(G)]
    [DecidableRel G.Inc] (hloop : G.Loopless) {o : G.Orientation}
    {f y : E(G) → (Fin 3 → ZMod 2)}
    (hzero : ∀ (p : V(G) → (Fin 3 → ZMod 2)) (z : E(G) → ZMod 2),
      (∑ e : E(G), (p (o.tail e) + p (o.head e) + z e • f e) ⬝ᵥ y e) = 0) :
    (∀ v : V(G), (∑ e : E(G) with G.Inc e.1 v.1, y e) = 0) ∧
      o.IsFlow y ∧ ∀ e : E(G), f e ⬝ᵥ y e = 0 := by
  let _ := Fintype.ofFinite V(G)
  let _ : DecidableEq V(G) := Classical.decEq V(G)
  let _ : DecidableEq E(G) := Classical.decEq E(G)
  have _ : G.Loopless := hloop
  have hvar (p : V(G) → (Fin 3 → ZMod 2)) (z : E(G) → ZMod 2) :
      (∑ v : V(G), p v ⬝ᵥ (∑ e : E(G) with G.Inc e.1 v.1, y e)) +
        ∑ e : E(G), (f e ⬝ᵥ y e) * z e = 0 := by
    rw [← sum_potentialLinearMap_dotProduct_eq hloop o f y p z]
    exact hzero p z
  have hinc_zero (v₀ : V(G)) : (∑ e : E(G) with G.Inc e.1 v₀.1, y e) = 0 := by
    ext i
    have h := hvar (Pi.single v₀ (Pi.single i 1)) 0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
    rw [Finset.sum_eq_single v₀ (fun v _ hv ↦ by simp [Pi.single_eq_of_ne hv])
      (fun hv ↦ absurd (Finset.mem_univ v₀) hv)] at h
    simpa [dotProduct, Pi.single_apply] using h
  have horth (e₀ : E(G)) : f e₀ ⬝ᵥ y e₀ = 0 := by
    have h := hvar 0 (Pi.single e₀ 1)
    simp only [Pi.zero_apply, zero_dotProduct, Finset.sum_const_zero, zero_add] at h
    rw [Finset.sum_eq_single e₀ (fun e _ he ↦ by simp [Pi.single_eq_of_ne he])
      (fun he ↦ absurd (Finset.mem_univ e₀) he)] at h
    simpa using h
  exact ⟨hinc_zero, (o.isFlow_iff_forall_sum_inc_eq_zero_of_loopless y).mpr hinc_zero, horth⟩

end LinearDuality

/-! ### Claims 1 and 2: Vertex Scalar `δ_v` and `𝔽₂³` Orthogonality -/

section ClaimsOneAndTwo

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Vertex Invariant Scalar (Pairwise Form)**: if `f` and `y` are `𝔽₂³`-flows on a loopless
finite-edge multigraph with `f e ⬝ᵥ y e = 0` for every edge `e`, then at each vertex `v : V(G)` the
scalar `α_{v,e} ⬝ᵥ y_e` is independent of the incident edge `e ∼ v`. -/
theorem cubicAlpha_dotProduct_eq_of_inc [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f y : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsFlow f) (hy_flow : o.IsFlow y)
    (hy_orth : ∀ e : E(G), f e ⬝ᵥ y e = 0) {v : V(G)} {e₁ e₂ : E(G)}
    (he₁ : G.Inc e₁.1 v.1) (he₂ : G.Inc e₂.1 v.1) :
    cubicAlpha enum f v e₁ ⬝ᵥ y e₁ = cubicAlpha enum f v e₂ ⬝ᵥ y e₂ := by
  let a := (enum v 0).1
  let b := (enum v 1).1
  let c := (enum v 2).1
  have hsum_f : f a + f b + f c = 0 := sum_enum_eq_zero hloop enum hf v
  have hsum_y : y a + y b + y c = 0 := sum_enum_eq_zero hloop enum hy_flow v
  have hfb : f b = f a + f c :=
    zmod2_add_eq_zero_iff'.mp (by calc f b + (f a + f c) = f a + f b + f c := by abel
      _ = 0 := hsum_f)
  have hyb : y b = y a + y c :=
    zmod2_add_eq_zero_iff'.mp (by calc y b + (y a + y c) = y a + y b + y c := by abel
      _ = 0 := hsum_y)
  have hfc : f c = f b + f a :=
    zmod2_add_eq_zero_iff'.mp (by calc f c + (f b + f a) = f a + f b + f c := by abel
      _ = 0 := hsum_f)
  have hyc : y c = y b + y a :=
    zmod2_add_eq_zero_iff'.mp (by calc y c + (y b + y a) = y a + y b + y c := by abel
      _ = 0 := hsum_y)
  have hab : cubicAlpha enum f v a ⬝ᵥ y a = cubicAlpha enum f v b ⬝ᵥ y b := by
    apply zmod2_add_eq_zero_iff'.mp
    simp only [a, b, cubicAlpha_enum_zero, cubicAlpha_enum_one]
    change f b ⬝ᵥ y a + f c ⬝ᵥ y b = 0
    rw [hfb, hyb, add_dotProduct, dotProduct_add, hy_orth a, hy_orth c, zero_add, add_zero,
      zmod2_add_self']
  have hbc : cubicAlpha enum f v b ⬝ᵥ y b = cubicAlpha enum f v c ⬝ᵥ y c := by
    apply zmod2_add_eq_zero_iff'.mp
    simp only [b, c, cubicAlpha_enum_one, cubicAlpha_enum_two]
    change f c ⬝ᵥ y b + f a ⬝ᵥ y c = 0
    rw [hfc, hyc, add_dotProduct, dotProduct_add, hy_orth b, hy_orth a, zero_add, add_zero,
      zmod2_add_self']
  have h_all (e : E(G)) (he : G.Inc e.1 v.1) :
      cubicAlpha enum f v e ⬝ᵥ y e = cubicAlpha enum f v a ⬝ᵥ y a := by
    have hi : (enum v ((enum v).symm ⟨e, he⟩)).1 = e :=
      congrArg Subtype.val ((enum v).apply_symm_apply ⟨e, he⟩)
    generalize (enum v).symm ⟨e, he⟩ = i at hi
    rw [← hi]
    fin_cases i
    · rfl
    · exact hab.symm
    · exact (hab.trans hbc).symm
  exact (h_all e₁ he₁).trans (h_all e₂ he₂).symm

/-- **Vertex Invariant Scalar (Existential Form)**: there exists `δ : V(G) → ZMod 2` such that
`α_{v,e} ⬝ᵥ y_e = δ v` for every vertex `v` and every incident edge `e ∼ v`. -/
theorem exists_vertex_delta [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f y : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsFlow f) (hy_flow : o.IsFlow y)
    (hy_orth : ∀ e : E(G), f e ⬝ᵥ y e = 0) :
    ∃ δ : V(G) → ZMod 2, ∀ (v : V(G)) (e : E(G)), G.Inc e.1 v.1 →
      cubicAlpha enum f v e ⬝ᵥ y e = δ v :=
  ⟨fun v ↦ cubicAlpha enum f v (enum v 0).1 ⬝ᵥ y (enum v 0).1, fun v _ he ↦
    cubicAlpha_dotProduct_eq_of_inc hloop enum hf hy_flow hy_orth he (enum v 0).2⟩

/-- **Three-Vector Orthogonality in `𝔽₂³`**: if `fa, fb, fc : Fin 3 → ZMod 2` are nonzero and
satisfy `fa + fb + fc = 0`, there is a unique nonzero vector `w : Fin 3 → ZMod 2` orthogonal to each
of `fa`, `fb`, and `fc`. -/
theorem existsUnique_ne_zero_orthogonal_f2_cube {fa fb fc : Fin 3 → ZMod 2}
    (hfa : fa ≠ 0) (hfb : fb ≠ 0) (hfc : fc ≠ 0) (hsum : fa + fb + fc = 0) :
    ∃! w : Fin 3 → ZMod 2, w ≠ 0 ∧ fa ⬝ᵥ w = 0 ∧ fb ⬝ᵥ w = 0 ∧ fc ⬝ᵥ w = 0 := by
  have hfc_eq : fc = fa + fb :=
    zmod2_add_eq_zero_iff'.mp (by rw [add_comm fc, hsum])
  subst hfc_eq
  have hcard_all : ∀ a b : Fin 3 → ZMod 2, a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
      (Finset.univ.filter fun w : Fin 3 → ZMod 2 ↦
        w ≠ 0 ∧ a ⬝ᵥ w = 0 ∧ b ⬝ᵥ w = 0 ∧ (a + b) ⬝ᵥ w = 0).card = 1 := by
    decide
  obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp (hcard_all fa fb hfa hfb hfc)
  have hw₀_mem : w₀ ∈ Finset.univ.filter fun w : Fin 3 → ZMod 2 ↦
      w ≠ 0 ∧ fa ⬝ᵥ w = 0 ∧ fb ⬝ᵥ w = 0 ∧ (fa + fb) ⬝ᵥ w = 0 :=
    hw₀ ▸ Finset.mem_singleton_self w₀
  refine ⟨w₀, (Finset.mem_filter.mp hw₀_mem).2, fun w hw ↦ ?_⟩
  have hm : w ∈ ({w₀} : Finset (Fin 3 → ZMod 2)) :=
    hw₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
  exact Finset.mem_singleton.mp hm

/-- **Zero-Pattern Criterion**: when `α_{v,e} ⬝ᵥ y_e = 0` for all `e ∼ v`, among
`a = (enum v 0).1, b = (enum v 1).1, c = (enum v 2).1` either all three of `y a, y b, y c` equal
`0`, or exactly one equals `0` and the other two are nonzero. -/
theorem zero_or_two_ne_zero_of_delta_eq_zero [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f y : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f) (hy_flow : o.IsFlow y)
    (hy_orth : ∀ e : E(G), f e ⬝ᵥ y e = 0) {v : V(G)}
    (hδ : ∀ e : E(G), G.Inc e.1 v.1 → cubicAlpha enum f v e ⬝ᵥ y e = 0) :
    let a := (enum v 0).1
    let b := (enum v 1).1
    let c := (enum v 2).1
    (y a = 0 ∧ y b = 0 ∧ y c = 0) ∨
      (y a = 0 ∧ y b ≠ 0 ∧ y c ≠ 0) ∨
      (y a ≠ 0 ∧ y b = 0 ∧ y c ≠ 0) ∨
      (y a ≠ 0 ∧ y b ≠ 0 ∧ y c = 0) := by
  obtain ⟨hflow, hnz⟩ := (o.isNowhereZeroFlow_def f).mp hf
  let a := (enum v 0).1
  let b := (enum v 1).1
  let c := (enum v 2).1
  have hsum_f : f a + f b + f c = 0 := sum_enum_eq_zero hloop enum hflow v
  have hsum_y : y a + y b + y c = 0 := sum_enum_eq_zero hloop enum hy_flow v
  have hfc : f c = f a + f b := zmod2_add_eq_zero_iff'.mp (by rw [add_comm (f c), hsum_f])
  have hfa : f a = f b + f c :=
    zmod2_add_eq_zero_iff'.mp (by calc f a + (f b + f c) = f a + f b + f c := by abel
      _ = 0 := hsum_f)
  have hfb : f b = f c + f a :=
    zmod2_add_eq_zero_iff'.mp (by calc f b + (f c + f a) = f a + f b + f c := by abel
      _ = 0 := hsum_f)
  obtain ⟨w₀, ⟨hw₀_ne, _⟩, hw₀_uniq⟩ :=
    existsUnique_ne_zero_orthogonal_f2_cube (hnz a) (hnz b) (hnz c) hsum_f
  have hya : y a = 0 ∨ y a = w₀ := by
    by_cases h0 : y a = 0
    · exact .inl h0
    · have hba : f b ⬝ᵥ y a = 0 := by
        simpa [a, b, cubicAlpha_enum_zero] using hδ a (enum v 0).2
      have hca : f c ⬝ᵥ y a = 0 := by rw [hfc, add_dotProduct, hy_orth a, hba, add_zero]
      exact .inr (hw₀_uniq (y a) ⟨h0, hy_orth a, hba, hca⟩)
  have hyb : y b = 0 ∨ y b = w₀ := by
    by_cases h0 : y b = 0
    · exact .inl h0
    · have hcb : f c ⬝ᵥ y b = 0 := by
        simpa [b, c, cubicAlpha_enum_one] using hδ b (enum v 1).2
      have hab : f a ⬝ᵥ y b = 0 := by rw [hfa, add_dotProduct, hy_orth b, hcb, add_zero]
      exact .inr (hw₀_uniq (y b) ⟨h0, hab, hy_orth b, hcb⟩)
  have hyc : y c = 0 ∨ y c = w₀ := by
    by_cases h0 : y c = 0
    · exact .inl h0
    · have hac : f a ⬝ᵥ y c = 0 := by
        simpa [c, a, cubicAlpha_enum_two] using hδ c (enum v 2).2
      have hbc : f b ⬝ᵥ y c = 0 := by rw [hfb, add_dotProduct, hy_orth c, hac, add_zero]
      exact .inr (hw₀_uniq (y c) ⟨h0, hac, hbc, hy_orth c⟩)
  dsimp only
  rcases hya with hya0 | hyaw <;> rcases hyb with hyb0 | hybw <;> rcases hyc with hyc0 | hycw
  · exact .inl ⟨hya0, hyb0, hyc0⟩
  · rw [hya0, hyb0, hycw, add_zero, zero_add] at hsum_y
    exact absurd hsum_y hw₀_ne
  · rw [hya0, hybw, hyc0, zero_add, add_zero] at hsum_y
    exact absurd hsum_y hw₀_ne
  · exact .inr (.inl ⟨hya0, hybw ▸ hw₀_ne, hycw ▸ hw₀_ne⟩)
  · rw [hyaw, hyb0, hyc0, add_zero, add_zero] at hsum_y
    exact absurd hsum_y hw₀_ne
  · exact .inr (.inr (.inl ⟨hyaw ▸ hw₀_ne, hyb0, hycw ▸ hw₀_ne⟩))
  · exact .inr (.inr (.inr ⟨hyaw ▸ hw₀_ne, hybw ▸ hw₀_ne, hyc0⟩))
  · rw [hyaw, hybw, hycw, zmod2_add_self', zero_add] at hsum_y
    exact absurd hsum_y hw₀_ne

/-- **Even Nonzero Degree Criterion**: when `α_{v,e} ⬝ᵥ y_e = 0` for all incident edges `e ∼ v`,
the number of incident edges `e ∼ v` with `y e ≠ 0` is even (`0` or `2`). -/
theorem even_ncard_inc_ne_zero_of_delta_eq_zero [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f y : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f) (hy_flow : o.IsFlow y)
    (hy_orth : ∀ e : E(G), f e ⬝ᵥ y e = 0) {v : V(G)}
    (hδ : ∀ e : E(G), G.Inc e.1 v.1 → cubicAlpha enum f v e ⬝ᵥ y e = 0) :
    Even {e : E(G) | G.Inc e.1 v.1 ∧ y e ≠ 0}.ncard := by
  classical
  let Sfin : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ y (enum v i).1 ≠ 0
  have himg : {e : E(G) | G.Inc e.1 v.1 ∧ y e ≠ 0} =
      (fun i : Fin 3 ↦ (enum v i).1) '' (Sfin : Set (Fin 3)) := by
    ext e
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, Sfin, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨hinc, hne⟩ ↦ ⟨(enum v).symm ⟨e, hinc⟩, by simpa using hne, by simp⟩, ?_⟩
    rintro ⟨i, hne, rfl⟩
    exact ⟨(enum v i).2, hne⟩
  have hinj : Injective (fun i : Fin 3 ↦ (enum v i).1) :=
    fun i₁ i₂ h ↦ (enum v).injective (Subtype.ext h)
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have hcard : Sfin.card =
      (if y (enum v 0).1 ≠ 0 then 1 else 0) +
      (if y (enum v 1).1 ≠ 0 then 1 else 0) +
      (if y (enum v 2).1 ≠ 0 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_three]
  rw [hcard]
  have hcases := zero_or_two_ne_zero_of_delta_eq_zero hloop enum hf hy_flow hy_orth hδ
  rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    simp [h0, h1, h2]

end ClaimsOneAndTwo

/-! ### Cut-Parity Contradiction and Unconditional Solvability -/

section CompletionOfProof

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem sum_zmod2_eq_card_filter_eq_one {ι : Type*} [Fintype ι] [DecidableEq (ZMod 2)]
    (g : ι → ZMod 2) :
    (∑ i : ι, g i) = ((Finset.univ.filter fun i : ι ↦ g i = 1).card : ZMod 2) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (g i) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Unconditional Solvability of the Potential Operator (`LinearMap.range` Form)**: for any
nowhere-zero `𝔽₂³`-flow `f` on a finite loopless multigraph with 3-edge vertex enumeration `enum`,
`potentialRHS o enum f` lies in `LinearMap.range (potentialLinearMap o f)`. -/
theorem mem_range_potentialLinearMap [Finite V(G)] [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f) :
    potentialRHS o enum f ∈ LinearMap.range (potentialLinearMap o f) := by
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  classical
  obtain ⟨hflow, _⟩ := (o.isNowhereZeroFlow_def f).mp hf
  by_contra hrhs
  obtain ⟨y, hconst, hzero⟩ := exists_dual_witness_of_notMem_range_potentialLinearMap hrhs
  obtain ⟨_, hy_flow, hy_orth⟩ :=
    sum_inc_eq_zero_and_dotProduct_eq_zero_of_forall_eq_zero hloop hzero
  obtain ⟨δ, hδ⟩ := exists_vertex_delta hloop enum hflow hy_flow hy_orth
  let Fpos : Set β := {e | ∃ he : e ∈ E(G), y ⟨e, he⟩ ≠ 0}
  let Gpos : Graph α β := G.restrict Fpos
  have _ : Finite E(Gpos) := (Set.toFinite E(G)).subset Graph.restrict_le.edgeSet_mono
  have hloop_pos : Gpos.Loopless := @Graph.Loopless.anti _ _ G Gpos hloop Graph.restrict_le
  have _ : Gpos.Loopless := hloop_pos
  let X : Set α := {v | ∃ hv : v ∈ V(G), δ ⟨v, hv⟩ = 0}
  have hXV : X ⊆ V(Gpos) := fun _ ⟨hv, _⟩ ↦ hv
  have hX_fin : X.Finite := (Set.toFinite V(G)).subset fun _ ⟨hv, _⟩ ↦ hv
  have hdeg_even : ∀ x ∈ hX_fin.toFinset, Even (Gpos.degree x) := by
    intro x hx
    obtain ⟨hv, hδx⟩ := (Set.Finite.mem_toFinset hX_fin).mp hx
    have hdeg_eq : Gpos.degree x = {e : E(G) | G.Inc e.1 x ∧ y e ≠ 0}.ncard := by
      have hsub : Gpos.incidenceSet x ⊆ E(G) :=
        (Gpos.incidenceSet_subset_edgeSet x).trans Graph.restrict_le.edgeSet_mono
      calc
        Gpos.degree x = (Gpos.incidenceSet x).ncard := by
          rw [Gpos.degree_eq_incidenceCount, Gpos.incidenceCount_def]
        _ = (Gpos.incidenceSet x ∩ E(G)).ncard :=
          congrArg Set.ncard (inter_eq_left.mpr hsub).symm
        _ = {e : E(G) | e.1 ∈ Gpos.incidenceSet x}.ncard :=
          (Set.ncard_subtype (· ∈ E(G)) (Gpos.incidenceSet x)).symm
        _ = {e : E(G) | G.Inc e.1 x ∧ y e ≠ 0}.ncard := by
          refine congrArg Set.ncard (Set.ext fun e ↦ ?_)
          simp only [Gpos, mem_ofPred_eq, Graph.mem_incidenceSet, Graph.restrict_inc, Fpos]
          exact ⟨fun ⟨hinc, _, hne⟩ ↦ ⟨hinc, hne⟩, fun ⟨hinc, hne⟩ ↦ ⟨hinc, e.2, hne⟩⟩
    rw [hdeg_eq]
    exact even_ncard_inc_ne_zero_of_delta_eq_zero hloop enum hf hy_flow hy_orth fun e he ↦
      (hδ ⟨x, hv⟩ e he).trans hδx
  have hsum_even : Even (∑ x ∈ hX_fin.toFinset, Gpos.degree x) := by
    revert hdeg_even
    induction hX_fin.toFinset using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hd
      rw [Finset.sum_insert ha]
      exact (hd a (Finset.mem_insert_self a s)).add
        (ih fun z hz ↦ hd z (Finset.mem_insert_of_mem hz))
  rw [Gpos.sum_degree_toFinset_eq_two_mul_ncard_induce_add_ncard_edgeCut hXV hX_fin] at hsum_even
  have hcut_even : Even (Gpos.edgeCut X).ncard := by
    obtain ⟨r, hr⟩ := hsum_even
    exact ⟨r - E(Gpos.induce X).ncard, by omega⟩
  let Sone : Finset E(G) := Finset.univ.filter fun e : E(G) ↦
    (cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e) ⬝ᵥ y e = 1
  have hpair_dot (e : E(G)) :
      (cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e) ⬝ᵥ y e =
        δ (o.tail e) + δ (o.head e) := by
    rw [add_dotProduct, hδ (o.tail e) e (o.tail_inc e), hδ (o.head e) e (o.head_inc e)]
  have hmem_X_iff (v : V(G)) : v.1 ∈ X ↔ δ v = 0 :=
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨v.2, h⟩⟩
  have hcut_eq_img : Gpos.edgeCut X = Subtype.val '' (Sone : Set E(G)) := by
    ext e₀
    simp only [Graph.mem_edgeCut_iff, Gpos, Graph.restrict_isLink, Fpos, mem_ofPred_eq, mem_image,
      Finset.mem_coe, Sone, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨u₀, v₀, ⟨⟨he₀, hy_ne⟩, hlink⟩, huX, hvX⟩
      let e : E(G) := ⟨e₀, he₀⟩
      refine ⟨e₀, he₀, ?_, rfl⟩
      change (cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e) ⬝ᵥ y e = 1
      rw [hpair_dot e]
      rcases (o.isLink e).eq_and_eq_or_eq_and_eq hlink with ⟨htu, hhv⟩ | ⟨htv, hhu⟩
      · have hδt : δ (o.tail e) = 0 := (hmem_X_iff (o.tail e)).mp (htu.symm ▸ huX)
        have hδh : δ (o.head e) = 1 :=
          zmod2_eq_one_of_ne_zero (mt (hmem_X_iff (o.head e)).mpr (hhv.symm ▸ hvX))
        rw [hδt, hδh, zero_add]
      · have hδt : δ (o.tail e) = 1 :=
          zmod2_eq_one_of_ne_zero (mt (hmem_X_iff (o.tail e)).mpr (htv.symm ▸ hvX))
        have hδh : δ (o.head e) = 0 := (hmem_X_iff (o.head e)).mp (hhu.symm ▸ huX)
        rw [hδt, hδh, add_zero]
    · rintro ⟨e', he₀, h1, heq⟩
      subst e'
      let e : E(G) := ⟨e₀, he₀⟩
      have hy_ne : y e ≠ 0 := by
        intro hy0
        have : (cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e) ⬝ᵥ y e = 0 := by
          rw [hy0, dotProduct_zero]
        exact zero_ne_one (this.symm.trans h1)
      have hsum1 : δ (o.tail e) + δ (o.head e) = 1 := (hpair_dot e).symm.trans h1
      rcases zmod2_eq_zero_or_one (δ (o.tail e)) with ht0 | ht1 <;>
        rcases zmod2_eq_zero_or_one (δ (o.head e)) with hh0 | hh1
      · rw [ht0, hh0, add_zero] at hsum1
        exact absurd hsum1 zero_ne_one
      · exact ⟨(o.tail e).1, (o.head e).1, ⟨⟨he₀, hy_ne⟩, o.isLink e⟩,
          (hmem_X_iff (o.tail e)).mpr ht0,
          fun hhX ↦ zero_ne_one (((hmem_X_iff (o.head e)).mp hhX).symm.trans hh1)⟩
      · exact ⟨(o.head e).1, (o.tail e).1, ⟨⟨he₀, hy_ne⟩, (o.isLink e).symm⟩,
          (hmem_X_iff (o.head e)).mpr hh0,
          fun htX ↦ zero_ne_one (((hmem_X_iff (o.tail e)).mp htX).symm.trans ht1)⟩
      · rw [ht1, hh1, zmod2_add_self'] at hsum1
        exact absurd hsum1 zero_ne_one
  have hncard_eq : (Gpos.edgeCut X).ncard = Sone.card := by
    rw [hcut_eq_img, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  rw [sum_zmod2_eq_card_filter_eq_one] at hconst
  change (Sone.card : ZMod 2) = 1 at hconst
  rw [← hncard_eq] at hconst
  obtain ⟨m, hm⟩ := hcut_even
  rw [hm, Nat.cast_add, zmod2_add_self'] at hconst
  exact zero_ne_one hconst

/-- **Solvability of the Potential Linear System (Oriented Form)**: for any nowhere-zero `𝔽₂³`-flow
`f` on a finite loopless multigraph with 3-edge vertex enumeration `enum`, there exist `p` and `z`
satisfying `p (o.tail e) + p (o.head e) + z e • f e = α_{tail(e),e} + α_{head(e),e}` for all
`e : E(G)`. -/
theorem exists_potential_solution_oriented [Finite V(G)] [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f) :
    ∃ (p : V(G) → (Fin 3 → ZMod 2)) (z : E(G) → ZMod 2),
      ∀ e : E(G),
        p (o.tail e) + p (o.head e) + z e • f e =
          cubicAlpha enum f (o.tail e) e + cubicAlpha enum f (o.head e) e :=
  (mem_range_potentialLinearMap_iff o enum f).mp (mem_range_potentialLinearMap hloop enum hf)

/-- **Solvability of the Potential Linear System (Symmetric Link Form)**: for any nowhere-zero
`𝔽₂³`-flow `f` on a finite loopless multigraph with 3-edge vertex enumeration `enum`, there exist
`p : V(G) → (Fin 3 → ZMod 2)` and `z : E(G) → ZMod 2` satisfying
`p u + p v + z e • f e = α_{u,e} + α_{v,e}` whenever `G.IsLink e.1 u.1 v.1`. -/
theorem exists_potential_solution [Finite V(G)] [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f) :
    ∃ (p : V(G) → (Fin 3 → ZMod 2)) (z : E(G) → ZMod 2),
      ∀ (e : E(G)) (u v : V(G)), G.IsLink e.1 u.1 v.1 →
        p u + p v + z e • f e = cubicAlpha enum f u e + cubicAlpha enum f v e := by
  obtain ⟨hflow, _⟩ := (o.isNowhereZeroFlow_def f).mp hf
  exact (exists_isFeasiblePotential_iff hloop enum hflow).mp <|
    (exists_isFeasiblePotential_iff_oriented hloop enum hflow).mpr <|
      exists_potential_solution_oriented hloop enum hf

/-- **Existence of Feasible Vertex Potentials**: every nowhere-zero `𝔽₂³`-flow `f` on a finite
loopless multigraph with 3-edge vertex enumeration `enum` admits a feasible potential `p`. -/
theorem exists_isFeasiblePotential [Finite V(G)] [Finite E(G)] (hloop : G.Loopless)
    (enum : ∀ v : V(G), Fin 3 ≃ {e : E(G) // G.Inc e.1 v.1}) {o : G.Orientation}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f) :
    ∃ p : V(G) → (Fin 3 → ZMod 2), IsFeasiblePotential G enum f p := by
  obtain ⟨hflow, _⟩ := (o.isNowhereZeroFlow_def f).mp hf
  exact (exists_isFeasiblePotential_iff_oriented hloop enum hflow).mpr
    (exists_potential_solution_oriented hloop enum hf)

/-- **Cubic Nowhere-Zero `𝔽₂³`-Flow Implies Edge-Bicolouring**: every finite 3-regular multigraph
supporting a nowhere-zero `𝔽₂³`-flow admits an edge-bicolouring. -/
theorem hasEdgeBicolouring_of_cubic_of_isNowhereZeroFlow [Finite V(G)] [Finite E(G)]
    (hcub : ∀ v ∈ V(G), G.degree v = 3) {o : G.Orientation}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f) :
    HasEdgeBicolouring G := by
  have hloop : G.Loopless := loopless_of_cubic_of_isNowhereZeroFlow hcub hf
  let enum := cubicIncEquiv hloop hcub
  obtain ⟨p, hp⟩ := exists_isFeasiblePotential hloop enum hf
  exact hasEdgeBicolouring_of_isFeasiblePotential hloop hf hp

/-- **Cubic Nowhere-Zero `𝔽₂³`-Flow Implies Cycle Double Cover**: every finite 3-regular
multigraph supporting a nowhere-zero `𝔽₂³`-flow admits a cycle double cover. -/
theorem hasCycleDoubleCover_of_cubic_of_isNowhereZeroFlow [Finite V(G)] [Finite E(G)]
    (hcub : ∀ v ∈ V(G), G.degree v = 3) {o : G.Orientation}
    {f : E(G) → (Fin 3 → ZMod 2)} (hf : o.IsNowhereZeroFlow f) :
    HasCycleDoubleCover G :=
  (hasEdgeBicolouring_iff_hasCycleDoubleCover (G := G)).mp
    (hasEdgeBicolouring_of_cubic_of_isNowhereZeroFlow hcub hf)

end CompletionOfProof

/-! ### Concrete Non-Vacuity Witness on the 3-Edge Theta Multigraph -/

section Witness

/-- Explicit intended-domain witness on the 3-edge theta multigraph
`Graph.banana false true (Set.univ : Set (Fin 3))`: exhibits a concrete orientation `o` and
nowhere-zero `𝔽₂³`-flow `f` on a nonempty 3-regular multigraph, deriving both
`HasEdgeBicolouring` and `HasCycleDoubleCover` via
`hasEdgeBicolouring_of_cubic_of_isNowhereZeroFlow` and
`hasCycleDoubleCover_of_cubic_of_isNowhereZeroFlow`. -/
theorem hasCycleDoubleCover_theta_bool_fin3 :
    let G := Graph.banana false true (Set.univ : Set (Fin 3))
    V(G).Nonempty ∧ (∀ v ∈ V(G), G.degree v = 3) ∧
      (∃ (o : G.Orientation) (f : E(G) → (Fin 3 → ZMod 2)), o.IsNowhereZeroFlow f) ∧
      HasEdgeBicolouring G ∧ HasCycleDoubleCover G := by
  dsimp only
  let G := Graph.banana false true (Set.univ : Set (Fin 3))
  have hloop : G.Loopless := ⟨fun e x hx ↦ by simp [G] at hx⟩
  have _ : G.Loopless := hloop
  have hcub : ∀ v ∈ V(G), G.degree v = 3 := by
    intro v hv
    rw [G.degree_eq_incidenceCount, G.incidenceCount_def]
    have hinc_univ : G.incidenceSet v = (Set.univ : Set (Fin 3)) := by
      ext e
      simp only [Graph.mem_incidenceSet, mem_univ, iff_true, Graph.Inc]
      rcases v with _ | _
      · exact ⟨true, by simp [G]⟩
      · exact ⟨false, (by simp [G] : G.IsLink e false true).symm⟩
    rw [hinc_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  let o : G.Orientation :=
    { tail := fun _ ↦ ⟨false, by simp [G]⟩
      head := fun _ ↦ ⟨true, by simp [G]⟩
      isLink := fun e ↦ by simp [G] }
  let f : E(G) → (Fin 3 → ZMod 2) := fun e i ↦
    if (e.1 = 0 ∧ i = 0) ∨ (e.1 = 1 ∧ i = 1) ∨ (e.1 = 2 ∧ (i = 0 ∨ i = 1)) then 1 else 0
  have hf : o.IsNowhereZeroFlow f := by
    classical
    rw [o.isNowhereZeroFlow_def, o.isFlow_iff_forall_sum_inc_eq_zero_of_loopless]
    refine ⟨fun v ↦ ?_, fun e he0 ↦ ?_⟩
    · ext i
      have hfilt : (Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v.1) = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun e ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases v with ⟨_ | _, _⟩
        · exact ⟨true, by simp [G]⟩
        · exact ⟨false, (by simp [G] : G.IsLink e.1 false true).symm⟩
      rw [hfilt, Finset.sum_apply]
      have hev : E(G) = Set.univ := by simp [G]
      have hbij : (∑ e : E(G), f e i) = ∑ j : Fin 3,
          (if (j = 0 ∧ i = 0) ∨ (j = 1 ∧ i = 1) ∨ (j = 2 ∧ (i = 0 ∨ i = 1))
            then (1 : ZMod 2) else 0) :=
        Finset.sum_bij (fun e _ ↦ e.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j _ ↦ ⟨⟨j, hev ▸ trivial⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, Fin.sum_univ_three]
      fin_cases i <;> decide
    · obtain ⟨j, hj⟩ := e
      fin_cases j
      · exact zero_ne_one (congrFun he0 0).symm
      · exact zero_ne_one (congrFun he0 1).symm
      · exact zero_ne_one (congrFun he0 0).symm
  exact ⟨⟨false, by simp⟩, hcub, ⟨o, f, hf⟩,
    hasEdgeBicolouring_of_cubic_of_isNowhereZeroFlow hcub hf,
    hasCycleDoubleCover_of_cubic_of_isNowhereZeroFlow hcub hf⟩

end Witness

end Papers.arxiv_2607_15399
