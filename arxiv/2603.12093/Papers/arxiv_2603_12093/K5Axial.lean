module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 2: Homology of loops", arXiv:2603.12093,
   https://arxiv.org/abs/2603.12093v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12093.K5Frame

import Mathlib.Tactic.FinCases

/-!
# General-Position 3D $K_5$ Truss, 5-Cell Legendre Reciprocal, and Coned Planar $K_4$

This module formalizes the 3D geometric realizations and axial self-stress analyses of the $K_5$
frame under standard Lean axioms, following Allan McRobie, *A Complete Graphic Statics for
Rigid-Jointed 3D Frames. Part 2: Homology of loops* (`arXiv:2603.12093`):

1. **General-position 3D $K_5$ truss, 1D axial uniqueness, and 5-cell Legendre reciprocal**:
   alternating-cube embedding `k5Pos`, `IsFourValentNoThreeCoplanar k5Pos k5Orientation`, explicit
   axial self-stress `k5AxialWitness` giving `Module.finrank ℝ (AxialSelfStress k5Pos
   k5Orientation) = 1`, and the explicit 4D 5-cell Legendre reciprocal `k5DualPos4D` whose six
   shared-hub triangular dual loops `(P, Q, R, X, Y, Z)` superpose homologically in $C_1(K_5^*)$ to
   cancel central spokes (`-Q + R + X = p + z - y`, `P + Y - R = x - z + q`) and generate a
   nonzero purely axial, zero-internal-moment self-stress via `integralCycleBivectorArea` and
   `legendreLift4D_reciprocity`.
2. **3D coning of a planar $K_4$ substructure**: cross-braced planar square coned to an
   out-of-plane apex `k5PlanarConedPos` carrying a nonzero axial self-stress
   `k5PlanarConedAxialWitness` with zero force in the four out-of-plane spokes.

## Main declarations

* `Papers.arxiv_2603_12093.k5Pos`, `Papers.arxiv_2603_12093.k5_isFourValent`,
  `Papers.arxiv_2603_12093.k5AxialWitness`,
  `Papers.arxiv_2603_12093.k5_finrank_axialSelfStress`,
  `Papers.arxiv_2603_12093.k5DualGraph`, `Papers.arxiv_2603_12093.k5DualPos4D`,
  `Papers.arxiv_2603_12093.k5DualLoopP`, `Papers.arxiv_2603_12093.k5_dualLoop_superposition_a`,
  `Papers.arxiv_2603_12093.k5_dualLoop_superposition_b`,
  `Papers.arxiv_2603_12093.k5LegendreSelfStress`,
  `Papers.arxiv_2603_12093.k5LegendreSelfStress_exists_axial_ne_zero`,
  `Papers.arxiv_2603_12093.k5LegendreSelfStress_eq_half_k5AxialWitness`
* `Papers.arxiv_2603_12093.k5PlanarConedPos`,
  `Papers.arxiv_2603_12093.k5PlanarConedAxialWitness`,
  `Papers.arxiv_2603_12093.k5PlanarConed_not_isFourValentNoThreeCoplanar`

## Source correspondence

Source file: `main.tex` (§3.1, lines 212–244, Figs. 5–6):

* General-position 3D $K_5$ truss, valence-4 no-three-coplanar axial uniqueness, and 4D 5-cell
  Legendre reciprocal (`P, Q, R, X, Y, Z` and outer triangles `A, B, C, W`): `k5Pos`,
  `k5_isFourValent`, `k5AxialWitness`, `k5_finrank_axialSelfStress`, `k5StressF`, `k5DualGrad`,
  `k5DualPhi`, `k5DualGraph`, `k5DualPos4D`, `k5DualLoopP` through `k5DualLoopW`,
  `k5_dualLoop_superposition_a` through `k5_dualLoop_superposition_w`, `k5LegendreSelfStress`,
  `k5LegendreSelfStress_exists_axial_ne_zero`, `k5LegendreSelfStress_eq_half_k5AxialWitness`.
* 3D coning of a planar $K_4$ substructure (line 213, Fig. 5 top right): `k5PlanarConedPos`,
  `k5PlanarConedAxialWitness`, `k5PlanarConedAxialWitness_ne_zero_and_spokes_zero`,
  `k5PlanarConed_not_isFourValentNoThreeCoplanar`.

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Affine Graph

namespace Papers.arxiv_2603_12093

/-! ### 1. General-Position 3D $K_5$ Truss, 1D Axial Uniqueness, and 5-Cell Legendre Reciprocal -/

section K5TrussAndLegendreReciprocal

private theorem k5Tail_apply (bar : K5Bar) :
    k5Tail bar = match bar with
      | .a | .b | .c | .w => .o
      | .p | .y => .v2
      | .q | .z => .v3
      | .r | .x => .v1 := by
  cases bar <;> rfl

private theorem k5Head_apply (bar : K5Bar) :
    k5Head bar = match bar with
      | .a => .v1
      | .b => .v2
      | .c => .v3
      | .w => .v4
      | .p => .v3
      | .q => .v1
      | .r => .v2
      | .x | .y | .z => .v4 := by
  cases bar <;> rfl

/-- Canonical general-position 3D embedding of $K_5$: outer regular tetrahedron at the four
alternating cube corners `v1=(1,1,1)`, `v2=(1,-1,-1)`, `v3=(-1,1,-1)`, `v4=(-1,-1,1)` coned to
central hub `o=(0,0,0)`. -/
@[expose] def k5Pos : k5Graph.vertexSet → (Fin 3 → ℝ)
  | ⟨.o, _⟩ => ![0, 0, 0]
  | ⟨.v1, _⟩ => ![1, 1, 1]
  | ⟨.v2, _⟩ => ![1, -1, -1]
  | ⟨.v3, _⟩ => ![-1, 1, -1]
  | ⟨.v4, _⟩ => ![-1, -1, 1]

private def k5IncBars : K5Node → Fin 4 → K5Bar
  | .o => ![.a, .b, .c, .w]
  | .v1 => ![.a, .q, .r, .x]
  | .v2 => ![.b, .p, .r, .y]
  | .v3 => ![.c, .p, .q, .z]
  | .v4 => ![.w, .x, .y, .z]

private def k5IncIdx (v : K5Node) (e : K5Bar) : Fin 4 :=
  if k5IncBars v 0 = e then 0
  else if k5IncBars v 1 = e then 1
  else if k5IncBars v 2 = e then 2
  else 3

private theorem k5_det3_ne_zero (u₀ u₁ u₂ : Fin 3 → ℝ)
    (hdet : Matrix.det !![u₀ 0, u₀ 1, u₀ 2; u₁ 0, u₁ 1, u₁ 2; u₂ 0, u₂ 1, u₂ 2] ≠ 0) :
    LinearIndependent ℝ ![u₀, u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : ∀ k : Fin 3, u₀ k * c 0 + u₁ k * c 1 + u₂ k * c 2 = 0 := by
    intro k
    have hk := congrFun hc k
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hk
    change c 0 * u₀ k + c 1 * u₁ k + c 2 * u₂ k = 0 at hk
    linarith
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![u₀ 0, u₁ 0, u₂ 0; u₀ 1, u₁ 1, u₂ 1; u₀ 2, u₁ 2, u₂ 2]
  have hmul : A *ᵥ c = 0 := by
    ext k; fin_cases k
    · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hvec 0
    · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hvec 1
    · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hvec 2
  have hAdet : A.det ≠ 0 := by
    have hT : A = Matrix.transpose !![u₀ 0, u₀ 1, u₀ 2; u₁ 0, u₁ 1, u₁ 2; u₂ 0, u₂ 1, u₂ 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hT, Matrix.det_transpose]
    exact hdet
  have hinv : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hAdet hmul
  intro i; rw [hinv]; rfl

private theorem k5Orientation_loopless : ∀ e : k5Graph.edgeSet,
    k5Orientation.tail e ≠ k5Orientation.head e := by
  rintro ⟨e, _⟩ h
  exact k5_tail_ne_head e (congrArg Subtype.val h)

private theorem k5Pos_head_ne_tail (e : k5Graph.edgeSet) :
    k5Pos (k5Orientation.head e) ≠ k5Pos (k5Orientation.tail e) := by
  rcases e with ⟨e, _⟩
  intro h
  cases e
  · have h0 := congrFun h 0; norm_num [k5Pos, k5Head_apply, k5Tail_apply] at h0
  · have h0 := congrFun h 0; norm_num [k5Pos, k5Head_apply, k5Tail_apply] at h0
  · have h0 := congrFun h 0; norm_num [k5Pos, k5Head_apply, k5Tail_apply] at h0
  · have h0 := congrFun h 0; norm_num [k5Pos, k5Head_apply, k5Tail_apply] at h0
  · have h0 := congrFun h 0; norm_num [k5Pos, k5Head_apply, k5Tail_apply] at h0
  · have h0 := congrFun h 0; norm_num [k5Pos, k5Head_apply, k5Tail_apply] at h0
  · have h1 := congrFun h 1; norm_num [k5Pos, k5Head_apply, k5Tail_apply] at h1
  · have h0 := congrFun h 0; norm_num [k5Pos, k5Head_apply, k5Tail_apply] at h0
  · have h0 := congrFun h 0; norm_num [k5Pos, k5Head_apply, k5Tail_apply] at h0
  · have h1 := congrFun h 1; norm_num [k5Pos, k5Head_apply, k5Tail_apply] at h1

private theorem k5IncIdx_k5IncBars (v : K5Node) (i : Fin 4) :
    k5IncIdx v (k5IncBars v i) = i := by
  cases v <;> fin_cases i <;> rfl

private theorem k5IncBars_k5IncIdx {v : K5Node} {e : K5Bar}
    (he : k5Tail e = v ∨ k5Head e = v) : k5IncBars v (k5IncIdx v e) = e := by
  cases v <;> cases e <;> simp_all [k5IncBars, k5IncIdx, k5Tail_apply, k5Head_apply]

private def k5IncEquiv (v : k5Graph.vertexSet) :
    Fin 4 ≃ {e : k5Graph.edgeSet // k5Orientation.tail e = v ∨ k5Orientation.head e = v} where
  toFun := fun i ↦ ⟨⟨k5IncBars v.1 i, by simp [k5Graph_def]⟩, by
    rcases v with ⟨v, _⟩
    cases v <;> fin_cases i <;> simp [k5IncBars, k5Tail_apply, k5Head_apply]⟩
  invFun := fun ⟨⟨e, _⟩, _⟩ ↦ k5IncIdx v.1 e
  left_inv := fun i ↦ k5IncIdx_k5IncBars v.1 i
  right_inv := fun ⟨⟨e, _⟩, he⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext
    rcases he with ht | hh
    · exact k5IncBars_k5IncIdx (Or.inl (congrArg Subtype.val ht))
    · exact k5IncBars_k5IncIdx (Or.inr (congrArg Subtype.val hh))

private theorem k5_det_of_node (v : K5Node) (k : Fin 4) :
    Matrix.det !![
      (k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 0), by simp [k5Graph_def]⟩) -
        k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 0), by simp [k5Graph_def]⟩)) 0,
      (k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 0), by simp [k5Graph_def]⟩) -
        k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 0), by simp [k5Graph_def]⟩)) 1,
      (k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 0), by simp [k5Graph_def]⟩) -
        k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 0), by simp [k5Graph_def]⟩)) 2;
      (k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 1), by simp [k5Graph_def]⟩) -
        k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 1), by simp [k5Graph_def]⟩)) 0,
      (k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 1), by simp [k5Graph_def]⟩) -
        k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 1), by simp [k5Graph_def]⟩)) 1,
      (k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 1), by simp [k5Graph_def]⟩) -
        k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 1), by simp [k5Graph_def]⟩)) 2;
      (k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 2), by simp [k5Graph_def]⟩) -
        k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 2), by simp [k5Graph_def]⟩)) 0,
      (k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 2), by simp [k5Graph_def]⟩) -
        k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 2), by simp [k5Graph_def]⟩)) 1,
      (k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 2), by simp [k5Graph_def]⟩) -
        k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 2), by simp [k5Graph_def]⟩)) 2] ≠
        0 := by
  cases v <;> fin_cases k <;>
    · simp only [k5IncBars, k5Pos, k5Orientation_head, k5Orientation_tail, k5Head_apply,
        k5Tail_apply, Fin.succAbove, Fin.isValue, Matrix.det_fin_three, Pi.sub_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val']
      norm_num

/-- Every joint of the 3D $K_5$ truss `k5Pos` has valence 4 with no three incident bars coplanar. -/
theorem k5_isFourValent : IsFourValentNoThreeCoplanar k5Pos k5Orientation := by
  refine isFourValentNoThreeCoplanar_of_equiv k5Orientation_loopless k5IncEquiv ?_
  rintro ⟨v, hv⟩ k
  have hfun : (fun j : Fin 3 ↦
      let e := (k5IncEquiv ⟨v, hv⟩ (k.succAbove j)).1
      k5Pos (k5Orientation.head e) - k5Pos (k5Orientation.tail e)) =
      ![k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 0), by simp [k5Graph_def]⟩) -
          k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 0), by simp [k5Graph_def]⟩),
        k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 1), by simp [k5Graph_def]⟩) -
          k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 1), by simp [k5Graph_def]⟩),
        k5Pos (k5Orientation.head ⟨k5IncBars v (k.succAbove 2), by simp [k5Graph_def]⟩) -
          k5Pos (k5Orientation.tail ⟨k5IncBars v (k.succAbove 2), by simp [k5Graph_def]⟩)] := by
    ext j i; fin_cases j <;> rfl
  rw [hfun]
  exact k5_det3_ne_zero _ _ _ (k5_det_of_node v k)

private def k5AxialWeight (e : k5Graph.edgeSet) : ℝ :=
  match e.1 with
  | .a | .b | .c | .w => 4
  | .p | .q | .r | .x | .y | .z => -1

private theorem finset_sum_finsupp_single_fun {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) (a : α) :
    (∑ x ∈ s, Finsupp.single x (f x)) a = if a ∈ s then f a else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hax : a = x
    · subst hax; simp [hx]
    · simp [hax, Ne.symm hax]

private theorem axialForceOfDensity_sum_eval {V E : Type*} [DecidableEq V] {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation)
    (s : Finset G.edgeSet) (w : G.edgeSet → ℝ) (v : G.vertexSet) (i : Fin 3) :
    vecBoundary o (Fin 3 → ℝ)
      (axialForceOfDensity pos o (∑ e ∈ s, Finsupp.single e (w e))) v i =
      ∑ e ∈ s, w e * (pos (o.head e) i - pos (o.tail e) i) *
        ((if o.head e = v then 1 else 0) - (if o.tail e = v then 1 else 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert e s hes ih =>
    rw [Finset.sum_insert hes, Finset.sum_insert hes, map_add, map_add, Finsupp.add_apply,
      Pi.add_apply, ih]
    congr 1
    have hs : axialForceOfDensity pos o (Finsupp.single e (w e)) =
        Finsupp.single e (w e • (pos (o.head e) - pos (o.tail e))) := by
      ext f j
      by_cases hfe : f = e
      · subst hfe; simp [axialForceOfDensity_apply]
      · simp [axialForceOfDensity_apply, Finsupp.single_eq_of_ne hfe]
    rw [hs, vecBoundary_single]
    simp only [Finsupp.sub_apply, Finsupp.single_apply, Pi.sub_apply]
    by_cases hh : o.head e = v <;> by_cases ht : o.tail e = v <;> simp [hh, ht]

private def k5AllBars : List K5Bar := [.a, .b, .c, .w, .p, .q, .r, .x, .y, .z]

private def k5PosZ : K5Node → Fin 3 → ℤ
  | .o => ![0, 0, 0]
  | .v1 => ![1, 1, 1]
  | .v2 => ![1, -1, -1]
  | .v3 => ![-1, 1, -1]
  | .v4 => ![-1, -1, 1]

private def k5AxialWeightZ : K5Bar → ℤ
  | .a | .b | .c | .w => 4
  | .p | .q | .r | .x | .y | .z => -1

private def k5NodalForceZ (v : K5Node) (i : Fin 3) : ℤ :=
  (k5AllBars.map fun bar ↦
    let sign : ℤ := (if k5Head bar = v then 1 else 0) - (if k5Tail bar = v then 1 else 0)
    sign * k5AxialWeightZ bar * (k5PosZ (k5Head bar) i - k5PosZ (k5Tail bar) i)).sum

private theorem k5NodalForceZ_eq_zero (v : K5Node) (i : Fin 3) : k5NodalForceZ v i = 0 := by
  cases v <;> fin_cases i <;> decide

private theorem k5Pos_eq_int (v : K5Node) (i : Fin 3) :
    k5Pos ⟨v, by simp [k5Graph_def]⟩ i = (k5PosZ v i : ℝ) := by
  cases v <;> fin_cases i <;> simp [k5Pos, k5PosZ]

/-- Nonzero purely axial self-stress on the general-position 3D $K_5$ truss (`ω = 4` on radial
spokes `{a, b, c, w}` and `ω = -1` on outer chords `{p, q, r, x, y, z}`). -/
noncomputable def k5AxialWitness : AxialSelfStress k5Pos k5Orientation :=
  ⟨∑ e : k5Graph.edgeSet, Finsupp.single e (k5AxialWeight e), by
    rw [mem_axialSelfStress_iff]
    ext ⟨v, hv⟩ i
    rw [Finsupp.zero_apply, Pi.zero_apply, axialForceOfDensity_sum_eval]
    have hsum : (∑ e : k5Graph.edgeSet,
        k5AxialWeight e * (k5Pos (k5Orientation.head e) i - k5Pos (k5Orientation.tail e) i) *
          ((if k5Orientation.head e = ⟨v, hv⟩ then (1 : ℝ) else 0) -
           (if k5Orientation.tail e = ⟨v, hv⟩ then 1 else 0))) =
        (k5NodalForceZ v i : ℝ) := by
      have huniv : (Finset.univ : Finset k5Graph.edgeSet) =
          (k5AllBars.map
            (fun bar ↦ (⟨bar, by simp [k5Graph_def]⟩ : k5Graph.edgeSet))).toFinset := by
        decide
      have hnodup : (k5AllBars.map
          (fun bar ↦ (⟨bar, by simp [k5Graph_def]⟩ : k5Graph.edgeSet))).Nodup := by decide
      rw [huniv, List.sum_toFinset _ hnodup, List.map_map, k5NodalForceZ, Int.cast_list_sum,
        List.map_map]
      congr 1
      refine List.map_congr_left fun bar _ ↦ ?_
      change k5AxialWeight ⟨bar, by simp [k5Graph_def]⟩ *
          (k5Pos (k5Orientation.head ⟨bar, by simp [k5Graph_def]⟩) i -
            k5Pos (k5Orientation.tail ⟨bar, by simp [k5Graph_def]⟩) i) *
          ((if k5Orientation.head ⟨bar, by simp [k5Graph_def]⟩ = ⟨v, hv⟩ then (1 : ℝ) else 0) -
           (if k5Orientation.tail ⟨bar, by simp [k5Graph_def]⟩ = ⟨v, hv⟩ then 1 else 0)) =
        (((if k5Head bar = v then (1 : ℤ) else 0) - (if k5Tail bar = v then 1 else 0)) *
          k5AxialWeightZ bar * (k5PosZ (k5Head bar) i - k5PosZ (k5Tail bar) i) : ℤ)
      have hw : k5AxialWeight ⟨bar, by simp [k5Graph_def]⟩ = (k5AxialWeightZ bar : ℝ) := by
        cases bar <;> simp [k5AxialWeight, k5AxialWeightZ]
      have hp : k5Pos (k5Orientation.head ⟨bar, by simp [k5Graph_def]⟩) i -
            k5Pos (k5Orientation.tail ⟨bar, by simp [k5Graph_def]⟩) i =
          ((k5PosZ (k5Head bar) i - k5PosZ (k5Tail bar) i : ℤ) : ℝ) := by
        simp only [k5Orientation_head, k5Orientation_tail, k5Pos_eq_int, Int.cast_sub]
      have hs : ((if k5Orientation.head ⟨bar, by simp [k5Graph_def]⟩ = ⟨v, hv⟩ then (1 : ℝ)
            else 0) -
            (if k5Orientation.tail ⟨bar, by simp [k5Graph_def]⟩ = ⟨v, hv⟩ then 1 else 0)) =
          (((if k5Head bar = v then (1 : ℤ) else 0) -
            (if k5Tail bar = v then 1 else 0) : ℤ) : ℝ) := by
        simp [k5Orientation_head, k5Orientation_tail, Subtype.ext_iff]
      rw [hw, hp, hs]
      push_cast
      ring
    exact hsum.trans (by rw [k5NodalForceZ_eq_zero v i]; simp)⟩

/-- Bar-wise evaluation of `k5AxialWitness`: `+4` on radial spokes `{a, b, c, w}` and `-1` on
outer chords `{p, q, r, x, y, z}`. -/
@[simp]
theorem k5AxialWitness_apply (e : k5Graph.edgeSet) :
    k5AxialWitness.1 e =
      match e.1 with
      | .a | .b | .c | .w => 4
      | .p | .q | .r | .x | .y | .z => -1 := by
  change (∑ f : k5Graph.edgeSet, Finsupp.single f (k5AxialWeight f)) e = _
  rw [finset_sum_finsupp_single_fun]
  simp [k5AxialWeight]
  rfl

/-- `k5AxialWitness` is nonzero. -/
theorem k5AxialWitness_ne_zero : k5AxialWitness ≠ 0 := by
  intro h
  have ha := congrArg (fun ω : AxialSelfStress k5Pos k5Orientation ↦
    ω.1 ⟨.a, by simp [k5Graph_def]⟩) h
  simp at ha

/-- The purely axial self-stress space of the general-position 3D $K_5$ truss is 1-dimensional
(`Module.finrank ℝ (AxialSelfStress k5Pos k5Orientation) = 1`). -/
theorem k5_finrank_axialSelfStress :
    Module.finrank ℝ (AxialSelfStress k5Pos k5Orientation) = 1 :=
  (finrank_axialSelfStress_eq_one_of_ne_zero k5Graph_connected k5_isFourValent
    k5AxialWitness_ne_zero).1

/-- Primal 4-simplex stress lifting `k5StressF : K5Node → ℝ` (`o ↦ 1`, outer vertices `↦ 0`). -/
@[expose] def k5StressF : K5Node → ℝ
  | .o => 1
  | .v1 | .v2 | .v3 | .v4 => 0

/-- 3D gradient `g` of the 4-simplex facet omitting primal node `u : K5Node`: `o*` is at the
origin `![0, 0, 0]`, while `v1*, v2*, v3*, v4*` lie at the four alternating cube corners. -/
@[expose] def k5DualGrad : K5Node → (Fin 3 → ℝ)
  | .o => ![0, 0, 0]
  | .v1 => ![1, 1, 1]
  | .v2 => ![1, -1, -1]
  | .v3 => ![-1, 1, -1]
  | .v4 => ![-1, -1, 1]

/-- Dual Legendre stress value `φ` of the 4-simplex facet omitting primal node `u : K5Node`:
`0` at the central dual hub `o*` and `-1` on the four outer dual corners. -/
@[expose] def k5DualPhi : K5Node → ℝ
  | .o => 0
  | .v1 | .v2 | .v3 | .v4 => -1

/-- **5-cell Legendre facet incidence**: dual node `(k5DualGrad u, k5DualPhi u)` satisfies the
Legendre incidence equation `g ⬝ᵥ x - φ = f` on every primal node `v ≠ u`. -/
theorem k5_legendre_facet_incidence {u v : K5Node} (huv : u ≠ v) :
    k5DualGrad u ⬝ᵥ k5Pos ⟨v, by simp [k5Graph_def]⟩ - k5DualPhi u = k5StressF v := by
  cases u <;> cases v <;> first | contradiction |
    norm_num [k5DualGrad, k5DualPhi, k5Pos, k5StressF, Matrix.vec3_dotProduct]

/-- Non-degeneracy of the lifted 4-simplex: each facet hyperplane strictly misses its omitted
primal vertex `u`. -/
theorem k5_legendre_facet_nonincidence (u : K5Node) :
    k5DualGrad u ⬝ᵥ k5Pos ⟨u, by simp [k5Graph_def]⟩ - k5DualPhi u ≠ k5StressF u := by
  cases u <;> norm_num [k5DualGrad, k5DualPhi, k5Pos, k5StressF, Matrix.vec3_dotProduct]

/-- The dual $K_5^*$ multigraph `k5DualGraph` (having the same $K_5$ topology as `k5Graph`). -/
@[expose] def k5DualGraph : Graph K5Node K5Bar := k5Graph

/-- Unfolding identity for `k5DualGraph`. -/
theorem k5DualGraph_def : k5DualGraph = k5Graph := rfl

/-- 4D Legendre-lifted dual vertex positions `(g, φ) ∈ ℝ⁴` of the 5-cell reciprocal $K_5^*$. -/
@[expose] def k5DualPos4D : k5Graph.vertexSet → (Fin 4 → ℝ) :=
  fun u ↦ legendreLift4D (k5DualGrad u.1) (k5DualPhi u.1)

@[simp, grind =]
theorem k5DualPos4D_apply (u : k5Graph.vertexSet) :
    k5DualPos4D u = legendreLift4D (k5DualGrad u.1) (k5DualPhi u.1) := rfl

private def k5DualV0 : K5Bar → K5Node
  | .p | .q | .r | .x | .y | .z => .o
  | .a => .v2
  | .b | .c | .w => .v1

private def k5DualV1 : K5Bar → K5Node
  | .p | .z => .v1
  | .q | .x | .c => .v2
  | .r | .y | .a | .w => .v3
  | .b => .v4

private def k5DualV2 : K5Bar → K5Node
  | .p | .q | .r | .a | .c => .v4
  | .x | .b => .v3
  | .y => .v1
  | .z | .w => .v2

private def k5DualE0 : K5Bar → K5Bar
  | .p | .z => .a
  | .q | .x => .b
  | .r | .y => .c
  | .a => .p
  | .b => .x
  | .c => .r
  | .w => .q

private def k5DualE1 : K5Bar → K5Bar
  | .p => .x
  | .q => .y
  | .r | .a | .b => .z
  | .x | .w => .p
  | .y => .q
  | .z => .r
  | .c => .y

private def k5DualE2 : K5Bar → K5Bar
  | .p | .q | .r => .w
  | .x => .c
  | .y => .a
  | .z => .b
  | .a => .y
  | .b => .q
  | .c => .x
  | .w => .r

private theorem k5Dual_link0 (bar : K5Bar) :
    k5Graph.IsLink (k5DualE0 bar) (k5DualV0 bar) (k5DualV1 bar) := by
  cases bar <;>
    simp [k5Graph_def, ofEndpoints_isLink, k5DualE0, k5DualV0, k5DualV1,
      k5Tail_apply, k5Head_apply]

private theorem k5Dual_link1 (bar : K5Bar) :
    k5Graph.IsLink (k5DualE1 bar) (k5DualV1 bar) (k5DualV2 bar) := by
  cases bar <;>
    simp [k5Graph_def, ofEndpoints_isLink, k5DualE1, k5DualV1, k5DualV2,
      k5Tail_apply, k5Head_apply]

private theorem k5Dual_link2 (bar : K5Bar) :
    k5Graph.IsLink (k5DualE2 bar) (k5DualV2 bar) (k5DualV0 bar) := by
  cases bar <;>
    simp [k5Graph_def, ofEndpoints_isLink, k5DualE2, k5DualV2, k5DualV0,
      k5Tail_apply, k5Head_apply]

private def k5BarDualWalk (bar : K5Bar) : k5Graph.Walk (k5DualV0 bar) (k5DualV0 bar) :=
  .cons (k5DualE0 bar) (k5Dual_link0 bar)
    (.cons (k5DualE1 bar) (k5Dual_link1 bar)
      (.cons (k5DualE2 bar) (k5Dual_link2 bar) .nil))

private noncomputable def k5BarDualCycle (bar : K5Bar) : integralLoopCycles k5Orientation :=
  ⟨walkChain k5Orientation ℤ (k5BarDualWalk bar),
    walkChain_mem_loopCycleSubmodule k5Orientation ℤ (k5BarDualWalk bar)⟩

private theorem k5BarDualCycle_coe_of_step {bar : K5Bar}
    {c₀ c₁ c₂ : edgeChainGroup k5Graph ℤ}
    (h₀ : stepChain k5Orientation ℤ (k5Dual_link0 bar) = c₀)
    (h₁ : stepChain k5Orientation ℤ (k5Dual_link1 bar) = c₁)
    (h₂ : stepChain k5Orientation ℤ (k5Dual_link2 bar) = c₂) :
    (k5BarDualCycle bar).1 = c₀ + (c₁ + c₂) := by
  simp only [k5BarDualCycle, k5BarDualWalk, walkChain_cons, walkChain_nil, add_zero, h₀, h₁, h₂]

/-- Dual triangular 1-cycle $P \in C_1(K_5^*)$ (`o → v1 → v4 → o`, chain `x - w + a`) reciprocal
to primal chord `p` (`v2 → v3`). -/
noncomputable def k5DualLoopP : integralLoopCycles k5Orientation := k5BarDualCycle .p

/-- Dual triangular 1-cycle $Q \in C_1(K_5^*)$ (`o → v2 → v4 → o`, chain `y - w + b`) reciprocal
to primal chord `q` (`v3 → v1`). -/
noncomputable def k5DualLoopQ : integralLoopCycles k5Orientation := k5BarDualCycle .q

/-- Dual triangular 1-cycle $R \in C_1(K_5^*)$ (`o → v3 → v4 → o`, chain `z - w + c`) reciprocal
to primal chord `r` (`v1 → v2`). -/
noncomputable def k5DualLoopR : integralLoopCycles k5Orientation := k5BarDualCycle .r

/-- Dual triangular 1-cycle $X \in C_1(K_5^*)$ (`o → v2 → v3 → o`, chain `p - c + b`) reciprocal
to primal chord `x` (`v1 → v4`). -/
noncomputable def k5DualLoopX : integralLoopCycles k5Orientation := k5BarDualCycle .x

/-- Dual triangular 1-cycle $Y \in C_1(K_5^*)$ (`o → v3 → v1 → o`, chain `q - a + c`) reciprocal
to primal chord `y` (`v2 → v4`). -/
noncomputable def k5DualLoopY : integralLoopCycles k5Orientation := k5BarDualCycle .y

/-- Dual triangular 1-cycle $Z \in C_1(K_5^*)$ (`o → v1 → v2 → o`, chain `r - b + a`) reciprocal
to primal chord `z` (`v3 → v4`). -/
noncomputable def k5DualLoopZ : integralLoopCycles k5Orientation := k5BarDualCycle .z

/-- Outer 3-bar dual triangle 1-cycle $A \in C_1(K_5^*)$ (`v2 → v3 → v4 → v2`, chain `p + z - y`)
reciprocal to primal tree spoke `a` (`o → v1`). -/
noncomputable def k5DualLoopA : integralLoopCycles k5Orientation := k5BarDualCycle .a

/-- Outer 3-bar dual triangle 1-cycle $B \in C_1(K_5^*)$ (`v1 → v4 → v3 → v1`, chain `x - z + q`)
reciprocal to primal tree spoke `b` (`o → v2`). -/
noncomputable def k5DualLoopB : integralLoopCycles k5Orientation := k5BarDualCycle .b

/-- Outer 3-bar dual triangle 1-cycle $C \in C_1(K_5^*)$ (`v1 → v2 → v4 → v1`, chain `r + y - x`)
reciprocal to primal tree spoke `c` (`o → v3`). -/
noncomputable def k5DualLoopC : integralLoopCycles k5Orientation := k5BarDualCycle .c

/-- Outer 3-bar dual triangle 1-cycle $W \in C_1(K_5^*)$ (`v1 → v3 → v2 → v1`, chain `-q - p - r`)
reciprocal to primal tree spoke `w` (`o → v4`). -/
noncomputable def k5DualLoopW : integralLoopCycles k5Orientation := k5BarDualCycle .w

/-- Indexed family assigning the 6 shared-hub dual triangular loops `(P, Q, R, X, Y, Z)` to the
6 non-tree chords `{p, q, r, x, y, z}`. -/
noncomputable def k5DualChordLoop
    (c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) :
    integralLoopCycles k5Orientation :=
  k5BarDualCycle c.1.1

theorem k5DualLoopP_coe : k5DualLoopP.1 = k5BarChain ℤ .x - k5BarChain ℤ .w + k5BarChain ℤ .a := by
  rw [k5DualLoopP, k5BarDualCycle_coe_of_step
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))]
  simp only [k5DualE0, k5DualE1, k5DualE2, k5BarChain_def]; abel

theorem k5DualLoopQ_coe : k5DualLoopQ.1 = k5BarChain ℤ .y - k5BarChain ℤ .w + k5BarChain ℤ .b := by
  rw [k5DualLoopQ, k5BarDualCycle_coe_of_step
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))]
  simp only [k5DualE0, k5DualE1, k5DualE2, k5BarChain_def]; abel

theorem k5DualLoopR_coe : k5DualLoopR.1 = k5BarChain ℤ .z - k5BarChain ℤ .w + k5BarChain ℤ .c := by
  rw [k5DualLoopR, k5BarDualCycle_coe_of_step
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))]
  simp only [k5DualE0, k5DualE1, k5DualE2, k5BarChain_def]; abel

theorem k5DualLoopX_coe : k5DualLoopX.1 = k5BarChain ℤ .p - k5BarChain ℤ .c + k5BarChain ℤ .b := by
  rw [k5DualLoopX, k5BarDualCycle_coe_of_step
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))]
  simp only [k5DualE0, k5DualE1, k5DualE2, k5BarChain_def]; abel

theorem k5DualLoopY_coe : k5DualLoopY.1 = k5BarChain ℤ .q - k5BarChain ℤ .a + k5BarChain ℤ .c := by
  rw [k5DualLoopY, k5BarDualCycle_coe_of_step
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))]
  simp only [k5DualE0, k5DualE1, k5DualE2, k5BarChain_def]; abel

theorem k5DualLoopZ_coe : k5DualLoopZ.1 = k5BarChain ℤ .r - k5BarChain ℤ .b + k5BarChain ℤ .a := by
  rw [k5DualLoopZ, k5BarDualCycle_coe_of_step
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))]
  simp only [k5DualE0, k5DualE1, k5DualE2, k5BarChain_def]; abel

theorem k5DualLoopA_coe : k5DualLoopA.1 = k5BarChain ℤ .p + k5BarChain ℤ .z - k5BarChain ℤ .y := by
  rw [k5DualLoopA, k5BarDualCycle_coe_of_step
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))]
  simp only [k5DualE0, k5DualE1, k5DualE2, k5BarChain_def]; abel

theorem k5DualLoopB_coe : k5DualLoopB.1 = k5BarChain ℤ .x - k5BarChain ℤ .z + k5BarChain ℤ .q := by
  rw [k5DualLoopB, k5BarDualCycle_coe_of_step
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)]
  simp only [k5DualE0, k5DualE1, k5DualE2, k5BarChain_def]; abel

theorem k5DualLoopC_coe : k5DualLoopC.1 = k5BarChain ℤ .r + k5BarChain ℤ .y - k5BarChain ℤ .x := by
  rw [k5DualLoopC, k5BarDualCycle_coe_of_step
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_tail_eq_and_head_eq _ _ _ rfl rfl)
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))]
  simp only [k5DualE0, k5DualE1, k5DualE2, k5BarChain_def]; abel

theorem k5DualLoopW_coe :
    k5DualLoopW.1 = -k5BarChain ℤ .q - k5BarChain ℤ .p - k5BarChain ℤ .r := by
  rw [k5DualLoopW, k5BarDualCycle_coe_of_step
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))
    (stepChain_of_not_tail_eq_and_head_eq _ _ _ (by decide))]
  simp only [k5DualE0, k5DualE1, k5DualE2, k5BarChain_def]; abel

/-- **Shared central dual hub**: every one of the 6 dual triangular loops `P, Q, R, X, Y, Z`
passes through the central dual corner `.o` (having basepoint `.o` and containing bars incident to
`.o` in its chain support). -/
theorem k5DualChordLoop_passes_through_hub
    (c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) :
    ∃ e : k5Graph.edgeSet, e ∈ (k5DualChordLoop c).1.support ∧ k5Graph.Inc e.1 .o := by
  have hc : c ∈ (Finset.univ : Finset {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) :=
    Finset.mem_univ c
  have huniv : (Finset.univ : Finset {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) =
      {k5ChordP, k5ChordQ, k5ChordR, k5ChordX, k5ChordY, k5ChordZ} := by decide
  rw [huniv] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨.a, by simp [k5Graph_def]⟩, ?_, .v1,
      by simp [k5Graph_def, ofEndpoints_isLink, k5Tail_apply, k5Head_apply]⟩
    have hloop : k5DualChordLoop k5ChordP = k5DualLoopP := by
      rw [k5DualChordLoop, k5DualLoopP]; rfl
    rw [Finsupp.mem_support_iff, hloop, k5DualLoopP_coe]
    simp [k5BarChain_apply]
  · refine ⟨⟨.b, by simp [k5Graph_def]⟩, ?_, .v2,
      by simp [k5Graph_def, ofEndpoints_isLink, k5Tail_apply, k5Head_apply]⟩
    have hloop : k5DualChordLoop k5ChordQ = k5DualLoopQ := by
      rw [k5DualChordLoop, k5DualLoopQ]; rfl
    rw [Finsupp.mem_support_iff, hloop, k5DualLoopQ_coe]
    simp [k5BarChain_apply]
  · refine ⟨⟨.c, by simp [k5Graph_def]⟩, ?_, .v3,
      by simp [k5Graph_def, ofEndpoints_isLink, k5Tail_apply, k5Head_apply]⟩
    have hloop : k5DualChordLoop k5ChordR = k5DualLoopR := by
      rw [k5DualChordLoop, k5DualLoopR]; rfl
    rw [Finsupp.mem_support_iff, hloop, k5DualLoopR_coe]
    simp [k5BarChain_apply]
  · refine ⟨⟨.b, by simp [k5Graph_def]⟩, ?_, .v2,
      by simp [k5Graph_def, ofEndpoints_isLink, k5Tail_apply, k5Head_apply]⟩
    have hloop : k5DualChordLoop k5ChordX = k5DualLoopX := by
      rw [k5DualChordLoop, k5DualLoopX]; rfl
    rw [Finsupp.mem_support_iff, hloop, k5DualLoopX_coe]
    simp [k5BarChain_apply]
  · refine ⟨⟨.c, by simp [k5Graph_def]⟩, ?_, .v3,
      by simp [k5Graph_def, ofEndpoints_isLink, k5Tail_apply, k5Head_apply]⟩
    have hloop : k5DualChordLoop k5ChordY = k5DualLoopY := by
      rw [k5DualChordLoop, k5DualLoopY]; rfl
    rw [Finsupp.mem_support_iff, hloop, k5DualLoopY_coe]
    simp [k5BarChain_apply]
  · refine ⟨⟨.a, by simp [k5Graph_def]⟩, ?_, .v1,
      by simp [k5Graph_def, ofEndpoints_isLink, k5Tail_apply, k5Head_apply]⟩
    have hloop : k5DualChordLoop k5ChordZ = k5DualLoopZ := by
      rw [k5DualChordLoop, k5DualLoopZ]; rfl
    rw [Finsupp.mem_support_iff, hloop, k5DualLoopZ_coe]
    simp [k5BarChain_apply]

/-- **Exact homological superposition for tree bar `a` in $C_1(K_5^*)$**: `-Q + R + X` cancels all
spokes at `.o` and equals the outer 3-bar dual triangle loop `A = p + z - y` on `{v2, v3, v4}`. -/
theorem k5_dualLoop_superposition_a :
    -k5DualLoopQ + k5DualLoopR + k5DualLoopX = k5DualLoopA ∧
      (∀ t ∈ k5TreeBarSet, k5DualLoopA.1 ⟨t, by simp [k5Graph_def]⟩ = 0) := by
  refine ⟨Subtype.ext ?_, fun t ht ↦ ?_⟩
  · simp only [Submodule.coe_add, Submodule.coe_neg, k5DualLoopQ_coe, k5DualLoopR_coe,
      k5DualLoopX_coe, k5DualLoopA_coe]
    abel
  · rw [k5DualLoopA_coe]
    rw [k5TreeBarSet_def] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [k5BarChain_apply]

/-- **Exact homological superposition for tree bar `b` in $C_1(K_5^*)$**: `P + Y - R` cancels all
spokes at `.o` and equals the outer 3-bar dual triangle loop `B = x - z + q` on `{v1, v3, v4}`. -/
theorem k5_dualLoop_superposition_b :
    k5DualLoopP + k5DualLoopY - k5DualLoopR = k5DualLoopB ∧
      (∀ t ∈ k5TreeBarSet, k5DualLoopB.1 ⟨t, by simp [k5Graph_def]⟩ = 0) := by
  refine ⟨Subtype.ext ?_, fun t ht ↦ ?_⟩
  · simp only [Submodule.coe_sub, Submodule.coe_add, k5DualLoopP_coe, k5DualLoopY_coe,
      k5DualLoopR_coe, k5DualLoopB_coe]
    abel
  · rw [k5DualLoopB_coe]
    rw [k5TreeBarSet_def] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [k5BarChain_apply]

/-- **Exact homological superposition for tree bar `c` in $C_1(K_5^*)$**: `-P + Q + Z` cancels all
spokes at `.o` and equals the outer 3-bar dual triangle loop `C = r + y - x` on `{v1, v2, v4}`. -/
theorem k5_dualLoop_superposition_c :
    -k5DualLoopP + k5DualLoopQ + k5DualLoopZ = k5DualLoopC := by
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_neg, k5DualLoopP_coe, k5DualLoopQ_coe,
    k5DualLoopZ_coe, k5DualLoopC_coe]
  abel

/-- **Exact homological superposition for tree bar `w` in $C_1(K_5^*)$**: `-X - Y - Z` cancels all
spokes at `.o` and equals the outer 3-bar dual triangle loop `W = -q - p - r` on `{v1, v2, v3}`. -/
theorem k5_dualLoop_superposition_w :
    -k5DualLoopX - k5DualLoopY - k5DualLoopZ = k5DualLoopW := by
  apply Subtype.ext
  simp only [Submodule.coe_sub, Submodule.coe_neg, k5DualLoopX_coe, k5DualLoopY_coe,
    k5DualLoopZ_coe, k5DualLoopW_coe]
  abel

/-- Cut-bivector assignment sending each non-tree chord `{p, q, r, x, y, z}` to the 4D bivector
area of its shared-hub Legendre-lifted dual triangle `(P, Q, R, X, Y, Z)`. -/
noncomputable def k5LegendreCutBivectors :
    {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)} →₀ ⋀[ℝ]^2 (Fin 4 → ℝ) :=
  ∑ c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)},
    Finsupp.single c (integralCycleBivectorArea k5Orientation k5DualPos4D (k5DualChordLoop c))

@[simp]
theorem k5LegendreCutBivectors_apply (c : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)}) :
    k5LegendreCutBivectors c =
      integralCycleBivectorArea k5Orientation k5DualPos4D (k5DualChordLoop c) := by
  change (∑ d : {e : k5Graph.edgeSet // e.1 ∉ E(k5SpanningTree)},
    Finsupp.single d
      (integralCycleBivectorArea k5Orientation k5DualPos4D (k5DualChordLoop d))) c = _
  rw [finset_sum_finsupp_single_fun]
  simp

/-- The rigid-frame self-stress on `(k5Graph, k5Pos)` induced by the 6 shared-hub 4D Legendre dual
triangles `(P, Q, R, X, Y, Z)`. -/
noncomputable def k5LegendreSelfStress : RigidFrameSelfStress k5Pos k5Orientation :=
  (rigidFrameSelfStressCutEquiv k5Pos k5Orientation
    k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)).symm k5LegendreCutBivectors

private def k5BarDualVert (bar : K5Bar) : Fin 3 → K5Node
  | 0 => k5DualV0 bar
  | 1 => k5DualV1 bar
  | 2 => k5DualV2 bar

private theorem k5BarDualVert_ne_ends (bar : K5Bar) (k : Fin 3) :
    k5BarDualVert bar k ≠ k5Tail bar ∧ k5BarDualVert bar k ≠ k5Head bar := by
  cases bar <;> fin_cases k <;> decide

private noncomputable def k5BarDualPolygon (bar : K5Bar) : Polygon (Fin 4 → ℝ) 3 :=
  ⟨fun k ↦ legendreLift4D (k5DualGrad (k5BarDualVert bar k)) (k5DualPhi (k5BarDualVert bar k))⟩

private theorem k5BarDualCycle_bivector_eq_polygon (bar : K5Bar) :
    integralCycleBivectorArea k5Orientation k5DualPos4D (k5BarDualCycle bar) =
      polygonBivectorArea (k5BarDualPolygon bar) := by
  have hwalk := integralCycleBivectorArea_walkChain_three k5Orientation k5DualPos4D
    (k5Dual_link0 bar) (k5Dual_link1 bar) (k5Dual_link2 bar)
  refine hwalk.trans ?_
  congr 1; congr 1
  ext k i
  fin_cases k <;> rfl

private theorem k5LegendreSelfStress_wrench_eq_barDualPolygon (bar : K5Bar) :
    let e : k5Graph.edgeSet := ⟨bar, by simp [k5Graph_def]⟩
    (k5LegendreSelfStress.1.force e, totalMomentTail k5Pos k5Orientation k5LegendreSelfStress.1 e) =
      (polygonForce (k5BarDualPolygon bar), polygonTotalMoment (k5BarDualPolygon bar)) := by
  intro e
  have hcut : rigidFrameSelfStressCutEquiv k5Pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) k5LegendreSelfStress =
      k5LegendreCutBivectors :=
    (rigidFrameSelfStressCutEquiv k5Pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1)).apply_symm_apply
        k5LegendreCutBivectors
  suffices hbiv :
      (k5LegendreSelfStress.1.force e,
        totalMomentTail k5Pos k5Orientation k5LegendreSelfStress.1 e) =
      wrenchBivectorEquiv
        (integralCycleBivectorArea k5Orientation k5DualPos4D (k5BarDualCycle bar)) by
    rw [hbiv, k5BarDualCycle_bivector_eq_polygon bar, wrenchBivectorEquiv_polygonBivectorArea]
  cases bar with
  | a =>
    rw [k5_wrench_treeBar_a k5Pos k5LegendreSelfStress, hcut]
    congr 1
    simp only [k5LegendreCutBivectors_apply, k5DualChordLoop]
    rw [← map_neg, ← map_add, ← map_add]
    exact congrArg (integralCycleBivectorArea k5Orientation k5DualPos4D)
      k5_dualLoop_superposition_a.1
  | b =>
    rw [k5_wrench_treeBar_b k5Pos k5LegendreSelfStress, hcut]
    congr 1
    simp only [k5LegendreCutBivectors_apply, k5DualChordLoop]
    rw [← map_add, ← map_sub]
    exact congrArg (integralCycleBivectorArea k5Orientation k5DualPos4D)
      k5_dualLoop_superposition_b.1
  | c =>
    rw [k5_wrench_treeBar_c k5Pos k5LegendreSelfStress, hcut]
    congr 1
    simp only [k5LegendreCutBivectors_apply, k5DualChordLoop]
    rw [← map_neg, ← map_add, ← map_add]
    exact congrArg (integralCycleBivectorArea k5Orientation k5DualPos4D)
      k5_dualLoop_superposition_c
  | w =>
    rw [k5_wrench_treeBar_w k5Pos k5LegendreSelfStress, hcut]
    congr 1
    simp only [k5LegendreCutBivectors_apply, k5DualChordLoop]
    rw [← map_neg, ← map_sub, ← map_sub]
    exact congrArg (integralCycleBivectorArea k5Orientation k5DualPos4D)
      k5_dualLoop_superposition_w
  | p =>
    have hch := rigidFrameSelfStress_wrench_chord k5Pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) k5LegendreSelfStress k5ChordP
    have he : k5ChordP.1 = e := rfl
    simpa [← he, hcut, k5DualChordLoop] using hch
  | q =>
    have hch := rigidFrameSelfStress_wrench_chord k5Pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) k5LegendreSelfStress k5ChordQ
    have he : k5ChordQ.1 = e := rfl
    simpa [← he, hcut, k5DualChordLoop] using hch
  | r =>
    have hch := rigidFrameSelfStress_wrench_chord k5Pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) k5LegendreSelfStress k5ChordR
    have he : k5ChordR.1 = e := rfl
    simpa [← he, hcut, k5DualChordLoop] using hch
  | x =>
    have hch := rigidFrameSelfStress_wrench_chord k5Pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) k5LegendreSelfStress k5ChordX
    have he : k5ChordX.1 = e := rfl
    simpa [← he, hcut, k5DualChordLoop] using hch
  | y =>
    have hch := rigidFrameSelfStress_wrench_chord k5Pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) k5LegendreSelfStress k5ChordY
    have he : k5ChordY.1 = e := rfl
    simpa [← he, hcut, k5DualChordLoop] using hch
  | z =>
    have hch := rigidFrameSelfStress_wrench_chord k5Pos k5Orientation
      k5SpanningTree_isSpanningTree.isSpanningForest (fun _ ↦ 1) k5LegendreSelfStress k5ChordZ
    have he : k5ChordZ.1 = e := rfl
    simpa [← he, hcut, k5DualChordLoop] using hch

private theorem k5LegendreSelfStress_force_p :
    k5LegendreSelfStress.1.force ⟨.p, by simp [k5Graph_def]⟩ =
      (-1 / 2 : ℝ) •
        (k5Pos (k5Orientation.head ⟨.p, by simp [k5Graph_def]⟩) -
          k5Pos (k5Orientation.tail ⟨.p, by simp [k5Graph_def]⟩)) := by
  have hw := congrArg Prod.fst (k5LegendreSelfStress_wrench_eq_barDualPolygon .p)
  dsimp only at hw
  rw [hw, k5BarDualPolygon, polygonForce_three]
  simp only [proj3D_sub, proj3D_legendreLift4D, k5BarDualVert, k5DualV0, k5DualV1, k5DualV2,
    k5DualGrad, k5Orientation_head, k5Orientation_tail, k5Head_apply, k5Tail_apply, k5Pos]
  ext i
  fin_cases i <;> norm_num [cross_apply]

private theorem k5LegendreSelfStress_reciprocity_pointwise (e : k5Graph.edgeSet) :
    (totalMomentTail k5Pos k5Orientation k5LegendreSelfStress.1 e =
      k5Pos (k5Orientation.tail e) ⨯₃ k5LegendreSelfStress.1.force e ∧
     totalMomentTail k5Pos k5Orientation k5LegendreSelfStress.1 e =
      k5Pos (k5Orientation.head e) ⨯₃ k5LegendreSelfStress.1.force e) ∧
    ∃ ω_e : ℝ, k5LegendreSelfStress.1.force e =
      ω_e • (k5Pos (k5Orientation.head e) - k5Pos (k5Orientation.tail e)) := by
  rcases e with ⟨bar, hb⟩
  have hinc : ∀ k : Fin 3,
      k5DualGrad (k5BarDualVert bar k) ⬝ᵥ
          k5Pos (k5Orientation.tail ⟨bar, hb⟩) -
        k5DualPhi (k5BarDualVert bar k) = k5StressF (k5Tail bar) ∧
      k5DualGrad (k5BarDualVert bar k) ⬝ᵥ
          k5Pos (k5Orientation.head ⟨bar, hb⟩) -
        k5DualPhi (k5BarDualVert bar k) = k5StressF (k5Head bar) := fun k ↦
    ⟨k5_legendre_facet_incidence (k5BarDualVert_ne_ends bar k).1,
      k5_legendre_facet_incidence (k5BarDualVert_ne_ends bar k).2⟩
  have hw := k5LegendreSelfStress_wrench_eq_barDualPolygon bar
  have hf : k5LegendreSelfStress.1.force ⟨bar, hb⟩ = polygonForce (k5BarDualPolygon bar) :=
    congrArg Prod.fst hw
  have hm : totalMomentTail k5Pos k5Orientation k5LegendreSelfStress.1 ⟨bar, hb⟩ =
      polygonTotalMoment (k5BarDualPolygon bar) :=
    congrArg Prod.snd hw
  have hleg := legendreLift4D_reciprocity hinc
  have hax := legendreLift4D_exists_polygonForce_eq_smul hinc (k5Pos_head_ne_tail ⟨bar, hb⟩).symm
  rw [hf, hm]
  exact ⟨⟨hleg.2.2.2.1, hleg.2.2.2.2⟩, hax⟩

/-- **5-cell Legendre reciprocal axial self-stress theorem**: via `integralCycleBivectorArea` and
`legendreLift4D_reciprocity`, the six shared-hub 4D dual triangles `(P, Q, R, X, Y, Z)` produce a
nonzero purely axial, zero-internal-moment self-stress `k5LegendreSelfStress` on
`(k5Graph, k5Pos)`. -/
theorem k5LegendreSelfStress_exists_axial_ne_zero :
    k5LegendreSelfStress.1.momentTail = 0 ∧
      k5LegendreSelfStress.1.momentHead = 0 ∧
      ∃ ω : AxialSelfStress k5Pos k5Orientation,
        ω ≠ 0 ∧ axialToRigidSelfStress k5Pos k5Orientation ω = k5LegendreSelfStress := by
  have hrec := k5LegendreSelfStress_reciprocity_pointwise
  obtain ⟨ω, hω⟩ := exists_axialToRigidSelfStress_eq_of_totalMoment k5Pos k5Orientation
    k5LegendreSelfStress (fun e ↦ (hrec e).1) (fun e ↦ (hrec e).2)
  have hmT : k5LegendreSelfStress.1.momentTail = 0 := by
    ext e i
    have h1 := congrFun (hrec e).1.1 i
    rw [totalMomentTail_apply, Pi.add_apply] at h1
    rw [Finsupp.zero_apply, Pi.zero_apply]
    linarith
  have hmH : k5LegendreSelfStress.1.momentHead = 0 := by
    ext e i
    have hbar := ((mem_rigidFrameSelfStress_iff k5Pos k5Orientation k5LegendreSelfStress.1).mp
      k5LegendreSelfStress.2).1
    have h2 := congrFun (hrec e).1.2 i
    rw [totalMomentTail_eq_head hbar e, Pi.add_apply] at h2
    rw [Finsupp.zero_apply, Pi.zero_apply]
    linarith
  have hne : ω ≠ 0 := by
    intro h0
    subst h0
    have hp := k5LegendreSelfStress_force_p
    rw [← hω, map_zero, Submodule.coe_zero, RigidFrameStressState.zero_force,
      Finsupp.zero_apply] at hp
    have hp0 := congrFun hp 0
    norm_num [k5Pos, k5Head_apply, k5Tail_apply] at hp0
  exact ⟨hmT, hmH, ω, hne, hω⟩

/-- Exact identification of `k5LegendreSelfStress`: by 1D axial uniqueness on `k5Pos`, the
self-stress generated by the six 4D Legendre dual triangles `(P, Q, R, X, Y, Z)` has axial force
density `(1 / 2 : ℝ) • k5AxialWitness` (`+2` on spokes, `-1/2` on chords), zero internal end
moments, and equals `axialToRigidSelfStress k5Pos k5Orientation (c • k5AxialWitness)` for a nonzero
scalar `c`. -/
theorem k5LegendreSelfStress_eq_half_k5AxialWitness :
    k5LegendreSelfStress.1.force =
        axialForceOfDensity k5Pos k5Orientation ((1 / 2 : ℝ) • k5AxialWitness).1 ∧
      k5LegendreSelfStress.1.momentTail = 0 ∧
      k5LegendreSelfStress.1.momentHead = 0 ∧
      ∃ c : ℝ, c ≠ 0 ∧
        axialToRigidSelfStress k5Pos k5Orientation (c • k5AxialWitness) = k5LegendreSelfStress := by
  have hax : ∀ e : k5Graph.edgeSet, ∃ ω_e : ℝ,
      k5LegendreSelfStress.1.force e =
        ω_e • (k5Pos (k5Orientation.head e) - k5Pos (k5Orientation.tail e)) :=
    fun e ↦ (k5LegendreSelfStress_reciprocity_pointwise e).2
  let ωfun : k5Graph.edgeSet → ℝ := fun e ↦ (hax e).choose
  let ω0 : k5Graph.edgeSet →₀ ℝ := ∑ e : k5Graph.edgeSet, Finsupp.single e (ωfun e)
  have hforce : axialForceOfDensity k5Pos k5Orientation ω0 = k5LegendreSelfStress.1.force := by
    ext e i
    rw [axialForceOfDensity_apply]
    have hω0e : ω0 e = ωfun e := by
      rw [finset_sum_finsupp_single_fun]
      simp
    rw [hω0e]
    exact congrFun (hax e).choose_spec.symm i
  have hker : ω0 ∈ AxialSelfStress k5Pos k5Orientation := by
    rw [mem_axialSelfStress_iff, hforce]
    exact ((mem_rigidFrameSelfStress_iff k5Pos k5Orientation k5LegendreSelfStress.1).mp
      k5LegendreSelfStress.2).2.1
  let ω' : AxialSelfStress k5Pos k5Orientation := ⟨ω0, hker⟩
  have hω'_eq : ω' = (1 / 2 : ℝ) • k5AxialWitness := by
    rw [← sub_eq_zero]
    refine axialSelfStress_eq_zero_of_apply_eq_zero k5Graph_connected k5_isFourValent
      (e₀ := ⟨.p, by simp [k5Graph_def]⟩) ?_
    have hfp := congrArg (fun g : k5Graph.edgeSet →₀ (Fin 3 → ℝ) ↦
      g ⟨.p, by simp [k5Graph_def]⟩) hforce
    rw [axialForceOfDensity_apply, k5LegendreSelfStress_force_p] at hfp
    have hωp : ω'.1 ⟨.p, by simp [k5Graph_def]⟩ = -1 / 2 := by
      have hf0 := congrFun hfp 0
      norm_num [k5Pos, k5Head_apply, k5Tail_apply] at hf0
      linarith
    simp [ω', hωp]
    norm_num
  have hforce_half : k5LegendreSelfStress.1.force =
      axialForceOfDensity k5Pos k5Orientation ((1 / 2 : ℝ) • k5AxialWitness).1 := by
    rw [← hω'_eq]
    exact hforce.symm
  obtain ⟨hmT, hmH, ω, hω_ne, hω⟩ := k5LegendreSelfStress_exists_axial_ne_zero
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' k5AxialWitness k5AxialWitness_ne_zero).mp
    k5_finrank_axialSelfStress ω
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hω_ne
    rw [← hc, hc0, zero_smul]
  refine ⟨hforce_half, hmT, hmH, c, hc_ne, ?_⟩
  rw [hc, hω]

end K5TrussAndLegendreReciprocal

/-! ### 2. 3D Coning of a Planar $K_4$ Substructure -/

section K5PlanarConing

/-- 3D embedding of $K_5$ as a planar cross-braced square `v1=(1,0,0)`, `v2=(0,1,0)`,
`v3=(-1,0,0)`, `v4=(0,-1,0)` in the plane $z = 0$ coned to the out-of-plane apex `o=(0,0,1)`. -/
@[expose] def k5PlanarConedPos : k5Graph.vertexSet → (Fin 3 → ℝ)
  | ⟨.o, _⟩ => ![0, 0, 1]
  | ⟨.v1, _⟩ => ![1, 0, 0]
  | ⟨.v2, _⟩ => ![0, 1, 0]
  | ⟨.v3, _⟩ => ![-1, 0, 0]
  | ⟨.v4, _⟩ => ![0, -1, 0]

private def k5PlanarConedPosZ : K5Node → Fin 3 → ℤ
  | .o => ![0, 0, 1]
  | .v1 => ![1, 0, 0]
  | .v2 => ![0, 1, 0]
  | .v3 => ![-1, 0, 0]
  | .v4 => ![0, -1, 0]

private def k5PlanarConedWeight (e : k5Graph.edgeSet) : ℝ :=
  match e.1 with
  | .a | .b | .c | .w => 0
  | .p | .r | .x | .z => 1
  | .q | .y => -1

private def k5PlanarConedWeightZ : K5Bar → ℤ
  | .a | .b | .c | .w => 0
  | .p | .r | .x | .z => 1
  | .q | .y => -1

private def k5PlanarConedNodalForceZ (v : K5Node) (i : Fin 3) : ℤ :=
  (k5AllBars.map fun bar ↦
    let sign : ℤ := (if k5Head bar = v then 1 else 0) - (if k5Tail bar = v then 1 else 0)
    sign * k5PlanarConedWeightZ bar *
      (k5PlanarConedPosZ (k5Head bar) i - k5PlanarConedPosZ (k5Tail bar) i)).sum

private theorem k5PlanarConedNodalForceZ_eq_zero (v : K5Node) (i : Fin 3) :
    k5PlanarConedNodalForceZ v i = 0 := by
  cases v <;> fin_cases i <;> decide

private theorem k5PlanarConedPos_eq_int (v : K5Node) (i : Fin 3) :
    k5PlanarConedPos ⟨v, by simp [k5Graph_def]⟩ i = (k5PlanarConedPosZ v i : ℝ) := by
  cases v <;> fin_cases i <;> simp [k5PlanarConedPos, k5PlanarConedPosZ]

/-- Explicit nonzero axial self-stress on the 3D-coned planar $K_4$ configuration
`k5PlanarConedPos`: `0` on the four out-of-plane spokes `{a, b, c, w}`, `+1` on the four square
rim bars `{p, r, x, z}`, and `-1` on the two square diagonals `{q, y}`. -/
noncomputable def k5PlanarConedAxialWitness : AxialSelfStress k5PlanarConedPos k5Orientation :=
  ⟨∑ e : k5Graph.edgeSet, Finsupp.single e (k5PlanarConedWeight e), by
    rw [mem_axialSelfStress_iff]
    ext ⟨v, hv⟩ i
    rw [Finsupp.zero_apply, Pi.zero_apply, axialForceOfDensity_sum_eval]
    have hsum : (∑ e : k5Graph.edgeSet,
        k5PlanarConedWeight e *
          (k5PlanarConedPos (k5Orientation.head e) i -
            k5PlanarConedPos (k5Orientation.tail e) i) *
          ((if k5Orientation.head e = ⟨v, hv⟩ then (1 : ℝ) else 0) -
           (if k5Orientation.tail e = ⟨v, hv⟩ then 1 else 0))) =
        (k5PlanarConedNodalForceZ v i : ℝ) := by
      have huniv : (Finset.univ : Finset k5Graph.edgeSet) =
          (k5AllBars.map
            (fun bar ↦ (⟨bar, by simp [k5Graph_def]⟩ : k5Graph.edgeSet))).toFinset := by
        decide
      have hnodup : (k5AllBars.map
          (fun bar ↦ (⟨bar, by simp [k5Graph_def]⟩ : k5Graph.edgeSet))).Nodup := by decide
      rw [huniv, List.sum_toFinset _ hnodup, List.map_map, k5PlanarConedNodalForceZ,
        Int.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun bar _ ↦ ?_
      change k5PlanarConedWeight ⟨bar, by simp [k5Graph_def]⟩ *
          (k5PlanarConedPos (k5Orientation.head ⟨bar, by simp [k5Graph_def]⟩) i -
            k5PlanarConedPos (k5Orientation.tail ⟨bar, by simp [k5Graph_def]⟩) i) *
          ((if k5Orientation.head ⟨bar, by simp [k5Graph_def]⟩ = ⟨v, hv⟩ then (1 : ℝ) else 0) -
           (if k5Orientation.tail ⟨bar, by simp [k5Graph_def]⟩ = ⟨v, hv⟩ then 1 else 0)) =
        (((if k5Head bar = v then (1 : ℤ) else 0) - (if k5Tail bar = v then 1 else 0)) *
          k5PlanarConedWeightZ bar *
          (k5PlanarConedPosZ (k5Head bar) i - k5PlanarConedPosZ (k5Tail bar) i) : ℤ)
      have hw : k5PlanarConedWeight ⟨bar, by simp [k5Graph_def]⟩ =
          (k5PlanarConedWeightZ bar : ℝ) := by
        cases bar <;> simp [k5PlanarConedWeight, k5PlanarConedWeightZ]
      have hp : k5PlanarConedPos (k5Orientation.head ⟨bar, by simp [k5Graph_def]⟩) i -
            k5PlanarConedPos (k5Orientation.tail ⟨bar, by simp [k5Graph_def]⟩) i =
          ((k5PlanarConedPosZ (k5Head bar) i - k5PlanarConedPosZ (k5Tail bar) i : ℤ) : ℝ) := by
        simp only [k5Orientation_head, k5Orientation_tail, k5PlanarConedPos_eq_int, Int.cast_sub]
      have hs : ((if k5Orientation.head ⟨bar, by simp [k5Graph_def]⟩ = ⟨v, hv⟩ then (1 : ℝ)
            else 0) -
            (if k5Orientation.tail ⟨bar, by simp [k5Graph_def]⟩ = ⟨v, hv⟩ then 1 else 0)) =
          (((if k5Head bar = v then (1 : ℤ) else 0) -
            (if k5Tail bar = v then 1 else 0) : ℤ) : ℝ) := by
        simp [k5Orientation_head, k5Orientation_tail, Subtype.ext_iff]
      rw [hw, hp, hs]
      push_cast
      ring
    exact hsum.trans (by rw [k5PlanarConedNodalForceZ_eq_zero v i]; simp)⟩

/-- Bar-wise evaluation of `k5PlanarConedAxialWitness`. -/
@[simp]
theorem k5PlanarConedAxialWitness_apply (e : k5Graph.edgeSet) :
    k5PlanarConedAxialWitness.1 e =
      match e.1 with
      | .a | .b | .c | .w => 0
      | .p | .r | .x | .z => 1
      | .q | .y => -1 := by
  change (∑ f : k5Graph.edgeSet, Finsupp.single f (k5PlanarConedWeight f)) e = _
  rw [finset_sum_finsupp_single_fun]
  simp [k5PlanarConedWeight]
  rfl

/-- `k5PlanarConedAxialWitness` is nonzero and vanishes on every out-of-plane spoke
`{a, b, c, w}`. -/
theorem k5PlanarConedAxialWitness_ne_zero_and_spokes_zero :
    k5PlanarConedAxialWitness ≠ 0 ∧
      (∀ t ∈ k5TreeBarSet, k5PlanarConedAxialWitness.1 ⟨t, by simp [k5Graph_def]⟩ = 0) := by
  refine ⟨fun h ↦ ?_, fun t ht ↦ ?_⟩
  · have hp := congrArg (fun ω : AxialSelfStress k5PlanarConedPos k5Orientation ↦
      ω.1 ⟨.p, by simp [k5Graph_def]⟩) h
    simp at hp
  · rw [k5TreeBarSet_def] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp

/-- Because the three planar bars `{q, r, x}` meeting at `v1` lie in the horizontal plane $z = 0$,
`k5PlanarConedPos` violates `IsFourValentNoThreeCoplanar` (demonstrating the sharpness of the
no-three-coplanar hypothesis in zero-propagation). -/
theorem k5PlanarConed_not_isFourValentNoThreeCoplanar :
    ¬ IsFourValentNoThreeCoplanar k5PlanarConedPos k5Orientation := by
  intro h4
  have hne : ∀ e : k5Graph.edgeSet, k5PlanarConedAxialWitness.1 e ≠ 0 :=
    (finrank_axialSelfStress_eq_one_of_ne_zero k5Graph_connected h4
      k5PlanarConedAxialWitness_ne_zero_and_spokes_zero.1).2
  exact hne ⟨.a, by simp [k5Graph_def]⟩ (by simp)

end K5PlanarConing

end Papers.arxiv_2603_12093
