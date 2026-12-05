module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.StraightLineForward
public import Papers.arxiv_2604_04097.GaleBackwardPolytope
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.FinCases

/-!
# Linear Realizability via Block-Colored Straight-Line Arrangements (Theorem 1 Part 2)

This module proves the backward construction and full **Theorem 1 (Part 2)** equivalence
(`\label{thm:felsnerGaertnerTschirschnitz}`, Section 2, line 144) of Sandro M. Roch,
*Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`): a two-dimensional
grid orientation `(O, S₀)` is polytope-realizable (`IsRealizableGridOrientation`) if and only if
`S₀.gridDim = 2` and `(O, S₀)` is isomorphic to the orientation induced by a simple non-parallel
`BlockStraightLineArrangement r b`.

## Main declarations

* `Papers.arxiv_2604_04097.isRealizableGridOrientation_of_straightLine`: converse construction
  via Gale duality building a compact simple $H$-polytope `P` in `ℝ^(r + b - 2)` combinatorially
  equivalent to $\Delta_{b-1} \times \Delta_{r-1}$ and a generic linear objective `c` realizing
  `L.toBlockColoredArrangement.toBlockSignotope.plaInducedOrientation`.
* `Papers.arxiv_2604_04097.isRealizableGridOrientation_iff_exists_straightLine_of_gridDim_eq_two`
  and its unconditional 2D counterpart
  `isRealizableGridOrientation_iff_gridDim_eq_two_and_exists_straightLine`: full equivalence for
  **Theorem 1 (Part 2)**.

## Source correspondence

* Section 2, line 144:
  `isRealizableGridOrientation_of_straightLine`,
  `isRealizableGridOrientation_iff_exists_straightLine_of_gridDim_eq_two`,
  `isRealizableGridOrientation_iff_gridDim_eq_two_and_exists_straightLine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_04097

open Finset
open scoped Matrix

private lemma plaSubgrid_blocks_zero {r b : ℕ} (L : BlockStraightLineArrangement r b) :
    L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.blocks 0 =
      Finset.Icc (r + 1) (r + b) := rfl

private lemma plaSubgrid_blocks_one {r b : ℕ} (L : BlockStraightLineArrangement r b) :
    L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.blocks 1 =
      Finset.Icc 1 r := rfl

private def plaToSimplexEquiv {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (n : Fin 2 → ℕ) (hn0 : n 0 = b - 1) (hn1 : n 1 = r - 1) :
    L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.verts ≃ (simplexGrid n).verts where
  toFun y :=
    ⟨![y.1 0 - (r + 1), y.1 1 - 1], Subgrid.mem_verts.mpr fun i ↦ by
      have hr := L.hr
      have hb := L.hb
      fin_cases i
      · have hy := Subgrid.mem_verts.mp y.2 0
        rw [plaSubgrid_blocks_zero, Finset.mem_Icc] at hy
        simp only [simplexGrid_blocks, Finset.mem_range]; dsimp; omega
      · have hy := Subgrid.mem_verts.mp y.2 1
        rw [plaSubgrid_blocks_one, Finset.mem_Icc] at hy
        simp only [simplexGrid_blocks, Finset.mem_range]; dsimp; omega⟩
  invFun x :=
    ⟨![r + 1 + x.1 0, 1 + x.1 1], Subgrid.mem_verts.mpr fun i ↦ by
      have hr := L.hr
      have hb := L.hb
      fin_cases i
      · have hx := Finset.mem_range.mp (simplexGrid_blocks n 0 ▸ Subgrid.mem_verts.mp x.2 0)
        change r + 1 + x.1 0 ∈ L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.blocks 0
        rw [plaSubgrid_blocks_zero, Finset.mem_Icc]; omega
      · have hx := Finset.mem_range.mp (simplexGrid_blocks n 1 ▸ Subgrid.mem_verts.mp x.2 1)
        change 1 + x.1 1 ∈ L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.blocks 1
        rw [plaSubgrid_blocks_one, Finset.mem_Icc]; omega⟩
  left_inv y := Subtype.ext <| by
    have hy0 := Subgrid.mem_verts.mp y.2 0
    have hy1 := Subgrid.mem_verts.mp y.2 1
    rw [plaSubgrid_blocks_zero, Finset.mem_Icc] at hy0
    rw [plaSubgrid_blocks_one, Finset.mem_Icc] at hy1
    ext i; fin_cases i <;> dsimp <;> omega
  right_inv x := Subtype.ext <| by
    ext i; fin_cases i <;> dsimp <;> omega

private lemma plaToSimplexEquiv_zero {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (n : Fin 2 → ℕ) (hn0 : n 0 = b - 1) (hn1 : n 1 = r - 1)
    (y : L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.verts) :
    (plaToSimplexEquiv L n hn0 hn1 y).1 0 = y.1 0 - (r + 1) := rfl

private lemma plaToSimplexEquiv_one {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (n : Fin 2 → ℕ) (hn0 : n 0 = b - 1) (hn1 : n 1 = r - 1)
    (y : L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.verts) :
    (plaToSimplexEquiv L n hn0 hn1 y).1 1 = y.1 1 - 1 := rfl

private def simpVert {n : Fin 2 → ℕ} (q : Fin (n 0 + 1)) (p : Fin (n 1 + 1)) :
    (simplexGrid n).verts :=
  ⟨![q.1, p.1], Subgrid.mem_verts.mpr fun i ↦ by
    fin_cases i <;> simp only [simplexGrid_blocks, Finset.mem_range] <;> [exact q.2; exact p.2]⟩

private lemma exists_perturbed_generic_objective {d : ℕ}
    {F : Type} [Fintype F] {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope) (c₀ : Fin d → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ w : Fin d → ℝ,
      (∀ u v : P.vertices, u ≠ v → (c₀ + ε • w) ⬝ᵥ u.1 ≠ (c₀ + ε • w) ⬝ᵥ v.1) ∧
      (∀ u v : P.vertices, c₀ ⬝ᵥ u.1 < c₀ ⬝ᵥ v.1 →
        (c₀ + ε • w) ⬝ᵥ u.1 < (c₀ + ε • w) ⬝ᵥ v.1) := by
  classical
  have hf : Fintype P.vertices := hP.finite_vertices.fintype
  obtain ⟨v₀, hv₀, _⟩ := hP.exists_vertex_superset (σ := ∅) (by simpa using hP.nonempty)
  let Pdiff : Finset (Fin d → ℝ) :=
    ((hP.finite_vertices.toFinset ×ˢ hP.finite_vertices.toFinset).filter
      fun uv ↦ uv.1 ≠ uv.2).image (fun uv ↦ uv.1 - uv.2)
  have hdiff_nz : ∀ v ∈ Pdiff, v ≠ 0 := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨⟨u₁, u₂⟩, huv, rfl⟩
    exact sub_ne_zero.mpr (Finset.mem_filter.mp huv).2
  obtain ⟨wDual, hwDual⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun v : Pdiff ↦ v.1) (fun v ↦ hdiff_nz v.1 v.2)
  let w : Fin d → ℝ := fun i ↦ wDual (Pi.single i 1)
  have hw_ne : ∀ u v : P.vertices, u ≠ v → w ⬝ᵥ (u.1 - v.1) ≠ 0 := fun u v huv ↦ by
    have hmem : u.1 - v.1 ∈ Pdiff := Finset.mem_image.mpr ⟨⟨u.1, v.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hP.finite_vertices.mem_toFinset.mpr u.2, hP.finite_vertices.mem_toFinset.mpr v.2⟩,
        fun hEq ↦ huv (Subtype.ext hEq)⟩, rfl⟩
    have hwd : wDual (u.1 - v.1) ≠ 0 := hwDual ⟨u.1 - v.1, hmem⟩
    have hdot : w ⬝ᵥ (u.1 - v.1) = wDual (u.1 - v.1) := by
      have hdecomp : u.1 - v.1 = ∑ i : Fin d, (u.1 - v.1) i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rwa [hdot]
  let δEdge (uv : P.vertices × P.vertices) : ℝ :=
    if h : c₀ ⬝ᵥ uv.1.1 < c₀ ⬝ᵥ uv.2.1 then
      (c₀ ⬝ᵥ uv.2.1 - c₀ ⬝ᵥ uv.1.1) / (|w ⬝ᵥ (uv.2.1 - uv.1.1)| + 1)
    else 1
  have hδEdge_pos : ∀ uv, 0 < δEdge uv := fun uv ↦ by
    dsimp [δEdge]; split_ifs with h
    · exact div_pos (sub_pos.mpr h) (by positivity)
    · exact one_pos
  have hneV : (@Finset.univ (P.vertices × P.vertices) _).Nonempty :=
    ⟨(⟨v₀, hv₀⟩, ⟨v₀, hv₀⟩), @Finset.mem_univ _ _ _⟩
  let ε : ℝ := (@Finset.univ (P.vertices × P.vertices) _).inf' hneV δEdge
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hneV).mpr fun uv _ ↦ hδEdge_pos uv
  have hε_preserve : ∀ u v : P.vertices, c₀ ⬝ᵥ u.1 < c₀ ⬝ᵥ v.1 →
      (c₀ + ε • w) ⬝ᵥ u.1 < (c₀ + ε • w) ⬝ᵥ v.1 := fun u v huv ↦ by
    have hle : ε ≤ δEdge (u, v) := Finset.inf'_le δEdge (@Finset.mem_univ _ _ (u, v))
    have hd : δEdge (u, v) = (c₀ ⬝ᵥ v.1 - c₀ ⬝ᵥ u.1) / (|w ⬝ᵥ (v.1 - u.1)| + 1) := by
      dsimp [δEdge]; simp [huv]
    rw [hd] at hle
    have hden : 0 < |w ⬝ᵥ (v.1 - u.1)| + 1 := by positivity
    have hmul : ε * (|w ⬝ᵥ (v.1 - u.1)| + 1) ≤ c₀ ⬝ᵥ v.1 - c₀ ⬝ᵥ u.1 := (le_div_iff₀ hden).mp hle
    have hstrict : ε * (w ⬝ᵥ (u.1 - v.1)) < c₀ ⬝ᵥ v.1 - c₀ ⬝ᵥ u.1 := by
      have h1 : w ⬝ᵥ (u.1 - v.1) ≤ |w ⬝ᵥ (v.1 - u.1)| := by
        rw [show u.1 - v.1 = -(v.1 - u.1) by ring, dotProduct_neg, ← abs_neg]
        exact le_abs_self _
      nlinarith
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hdot_sub : w ⬝ᵥ u.1 - w ⬝ᵥ v.1 = w ⬝ᵥ (u.1 - v.1) := (dotProduct_sub w u.1 v.1).symm
    nlinarith
  refine ⟨ε, hε_pos, w, fun u v huv heq ↦ ?_, hε_preserve⟩
  have hc0_eq : c₀ ⬝ᵥ u.1 = c₀ ⬝ᵥ v.1 := by
    rcases lt_trichotomy (c₀ ⬝ᵥ u.1) (c₀ ⬝ᵥ v.1) with hlt | he | hgt
    · exact False.elim ((hε_preserve u v hlt).ne heq)
    · exact he
    · exact False.elim ((hε_preserve v u hgt).ne heq.symm)
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, hc0_eq] at heq
  have hweq : ε * (w ⬝ᵥ u.1 - w ⬝ᵥ v.1) = 0 := by linarith
  have hwd : w ⬝ᵥ (u.1 - v.1) = 0 := by
    rw [dotProduct_sub]; exact (mul_eq_zero.mp hweq).resolve_left hε_pos.ne'
  exact hw_ne u v huv hwd

/-- **Theorem 1 (Part 2, backward)**: every 2D grid orientation `(O, S₀)` isomorphic to the
orientation induced by a simple non-parallel `BlockStraightLineArrangement r b` is
polytope-realizable (`IsRealizableGridOrientation`). -/
theorem isRealizableGridOrientation_of_straightLine {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hgdim : S₀.gridDim = 2) {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (hiso : IsGridIso O S₀ L.toBlockColoredArrangement.toBlockSignotope.plaInducedOrientation
      L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid) :
    IsRealizableGridOrientation O S₀ := by
  classical
  have hb2 : 2 ≤ b := by
    have hpla_dim : L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.gridDim = 2 :=
      hiso.some.gridDim_eq.symm.trans hgdim
    have hlt0 : 1 < #(L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.blocks 0) := by
      by_contra hle
      have hsub : ({i : Fin 2 | 1 <
          #(L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.blocks i)} :
          Finset (Fin 2)) ⊆ {1} := fun i hi ↦ by
        fin_cases i
        · exact False.elim (hle (Finset.mem_filter.mp hi).2)
        · exact Finset.mem_singleton_self 1
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_singleton 1).le
      rw [Subgrid.gridDim_def] at hpla_dim
      omega
    rw [plaSubgrid_blocks_zero, Nat.card_Icc] at hlt0
    omega
  have hr2 : 2 ≤ r := by
    have hpla_dim : L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.gridDim = 2 :=
      hiso.some.gridDim_eq.symm.trans hgdim
    have hlt1 : 1 < #(L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.blocks 1) := by
      by_contra hle
      have hsub : ({i : Fin 2 | 1 <
          #(L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.blocks i)} :
          Finset (Fin 2)) ⊆ {0} := fun i hi ↦ by
        fin_cases i
        · exact Finset.mem_singleton_self 0
        · exact False.elim (hle (Finset.mem_filter.mp hi).2)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_singleton 0).le
      rw [Subgrid.gridDim_def] at hpla_dim
      omega
    rw [plaSubgrid_blocks_one, Nat.card_Icc] at hlt1
    omega
  let n : Fin 2 → ℕ := ![b - 1, r - 1]
  have hn : ∀ i : Fin 2, 0 < n i := fun i ↦ by fin_cases i <;> dsimp [n] <;> omega
  have hn0 : n 0 = b - 1 := rfl
  have hn1 : n 1 = r - 1 := rfl
  let D := makeGaleBackwardData L n hn0 hn1
  have hbounded := galeBackward_bounded D
  obtain ⟨hirred, hsimple, hnerve⟩ := galeBackward_irredundant_and_simple hr2 hb2 D
  have hP : D.P.IsCompactSimpleHPolytope :=
    { isBounded := hbounded
      interior_nonempty := ⟨0, GeomHPolytope.mem_strictInterior_iff.mpr fun f ↦ by
        simp only [D.hP_bound, dotProduct_zero]
        exact D.hβ_pos f⟩
      irredundant := hirred
      geomSimple := hsimple }
  let φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom D.P) :=
    { facetEquiv := Equiv.refl _
      dim_eq := by rw [dim_prodSimplexCombPolytope, dim_combPolytopeOfGeom, Fin.sum_univ_two, D.hd]
      map_nerve := by
        ext σ
        · rw [CombPolytope.dim_mapEquiv, dim_prodSimplexCombPolytope, dim_combPolytopeOfGeom,
            Fin.sum_univ_two, D.hd]
        · rw [CombPolytope.mem_nerve_mapEquiv_iff]
          have hσ : σ.map (Equiv.refl ((i : Fin 2) × Fin (n i + 1))).symm.toEmbedding = σ := by
            ext x; simp
          rw [hσ, mem_prodSimplexCombPolytope_nerve_iff, mem_combPolytopeOfGeom_nerve_iff,
            ← GeomHPolytope.mem_geomNerve_iff, hnerve,
            GeomHPolytope.mem_geomNerve_prodSimplex_iff] }
  let y₀ : (Σ i : Fin 2, Fin (n i + 1)) → ℝ := fun f ↦
    match f with
    | ⟨0, q⟩ => -L.intercept ⟨r + q.1, by have := q.2; omega⟩
    | ⟨1, p⟩ => L.intercept ⟨p.1, by have := p.2; omega⟩
  let c₀ : Fin D.d → ℝ := ∑ f : Σ i : Fin 2, Fin (n i + 1), y₀ f • D.P.normal f
  let mR : Fin (n 1 + 1) → ℝ := fun p ↦ L.slope ⟨p.1, by have := p.2; omega⟩
  let mB : Fin (n 0 + 1) → ℝ := fun q ↦ L.slope ⟨r + q.1, by have := q.2; omega⟩
  let vp (q : Fin (n 0 + 1)) (p : Fin (n 1 + 1)) : D.P.vertices :=
    vertexEquivOfCombEquiv n hn hP φ (simpVert q p)
  have hvp_slack : ∀ q p f, D.P.bound f - D.P.normal f ⬝ᵥ (vp q p).1 =
      if f = ⟨0, q⟩ then 1 / (mB q - mR p)
      else if f = ⟨1, p⟩ then 1 / (mB q - mR p)
      else 0 := by
    intro q p
    obtain ⟨hs0, hsG⟩ := galeBackward_pair_slack D q p
    obtain ⟨x₀, ⟨hx₀P, hx₀_eq⟩, _⟩ := galeBackward_carrier_iff D hs0 hsG
    have hact_vp : D.P.activeFacets (vp q p).1 =
        (prodSimplexVertexFacets n (simpVert q p)).map φ.facetEquiv.toEmbedding :=
      activeFacets_vertexEquivOfCombEquiv n hn hP φ _
    have hx₀_active : ∀ f, f ∈ D.P.activeFacets (vp q p).1 →
        D.P.bound f - D.P.normal f ⬝ᵥ x₀ = 0 := fun f hf ↦ by
      rw [hact_vp, Finset.mem_map] at hf
      rcases hf with ⟨s, hs, hEq⟩
      have hrs : s = f := by simpa [φ] using hEq
      subst hrs
      have hne := (mem_prodSimplexVertexFacets_iff n _ _).mp hs
      dsimp [simpVert] at hne
      have hne0 : s ≠ ⟨0, q⟩ := fun h ↦ by subst h; exact hne rfl
      have hne1 : s ≠ ⟨1, p⟩ := fun h ↦ by subst h; exact hne rfl
      have h1 := hx₀_eq s
      dsimp only at h1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne1)] at h1
      exact h1
    have hvp_eq_x₀ : (vp q p).1 = x₀ := by
      have hvp_v := GeomHPolytope.mem_vertices_iff.mp (vp q p).2
      have hact_eq : ∀ f ∈ D.P.activeFacets (vp q p).1,
          D.P.normal f ⬝ᵥ (vp q p).1 = D.P.normal f ⬝ᵥ x₀ := fun f hf ↦ by
        have h1 := GeomHPolytope.mem_activeFacets_iff.mp hf
        have h2 := hx₀_active f hf
        linarith
      have hτne : (D.P.faceSet (D.P.activeFacets (vp q p).1)).Nonempty :=
        ⟨(vp q p).1, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hvp_v.1).mp
          Finset.Subset.rfl⟩
      have hspan : Submodule.span ℝ (Set.range fun f : D.P.activeFacets (vp q p).1 ↦
          D.P.normal f.1) = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card (hP.geomSimple _ hτne), Fintype.card_coe, hvp_v.2,
          Module.finrank_fin_fun])
      have hperp : ∀ z : Fin D.d → ℝ, z ⬝ᵥ ((vp q p).1 - x₀) = 0 := fun z ↦ by
        have hz : z ∈ Submodule.span ℝ (Set.range fun f : D.P.activeFacets (vp q p).1 ↦
            D.P.normal f.1) := hspan ▸ Submodule.mem_top
        induction hz using Submodule.span_induction with
        | mem _ hu =>
          obtain ⟨f, rfl⟩ := hu
          rw [dotProduct_sub, hact_eq f.1 f.2, sub_self]
        | zero => simp
        | add _ _ _ _ hu hv => rw [add_dotProduct, hu, hv, add_zero]
        | smul _ _ _ hu => rw [smul_dotProduct, hu, smul_eq_mul, mul_zero]
      have h0 := hperp ((vp q p).1 - x₀)
      have hsub0 : (vp q p).1 - x₀ = 0 := funext fun i ↦ mul_self_eq_zero.mp <| le_antisymm
        (h0 ▸ Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (((vp q p).1 - x₀) j))
          (Finset.mem_univ i)) (mul_self_nonneg _)
      exact sub_eq_zero.mp hsub0
    intro f
    rw [hvp_eq_x₀]
    exact hx₀_eq f
  have hc₀_eval : ∀ q p,
      c₀ ⬝ᵥ (vp q p).1 = (∑ f, y₀ f * D.β f) -
        L.crossX ⟨p.1, by have := p.2; omega⟩ ⟨r + q.1, by have := q.2; omega⟩ := fun q p ↦ by
    have hc_sum : c₀ ⬝ᵥ (vp q p).1 =
        (∑ f, y₀ f * D.β f) - ∑ f, y₀ f * (D.P.bound f - D.P.normal f ⬝ᵥ (vp q p).1) := by
      have hid : ∀ f, y₀ f * (D.P.bound f - D.P.normal f ⬝ᵥ (vp q p).1) =
          y₀ f * D.β f - y₀ f * (D.P.normal f ⬝ᵥ (vp q p).1) := fun f ↦ by
        rw [D.hP_bound]; ring
      simp_rw [hid, Finset.sum_sub_distrib, sub_sub_cancel]
      dsimp [c₀]; rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
    rw [hc_sum]
    have hpair : ∑ f : Σ i : Fin 2, Fin (n i + 1),
          y₀ f * (D.P.bound f - D.P.normal f ⬝ᵥ (vp q p).1) =
        L.crossX ⟨p.1, by have := p.2; omega⟩ ⟨r + q.1, by have := q.2; omega⟩ := by
      have hzero : ∀ f : Σ i : Fin 2, Fin (n i + 1),
          f ∉ ({⟨0, q⟩, ⟨1, p⟩} : Finset (Σ i : Fin 2, Fin (n i + 1))) →
          y₀ f * (D.P.bound f - D.P.normal f ⬝ᵥ (vp q p).1) = 0 := fun f hf ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
        rw [hvp_slack q p f, ite_eq_right_iff.mpr (fun h ↦ absurd h hf.1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hf.2), mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun f _ hf ↦ hzero f hf),
        Finset.sum_pair (by simp), hvp_slack q p ⟨0, q⟩, hvp_slack q p ⟨1, p⟩]
      simp only [↓reduceIte, show (⟨1, p⟩ : Σ i : Fin 2, Fin (n i + 1)) ≠ ⟨0, q⟩ by simp]
      rw [BlockStraightLineArrangement.crossX_def]
      dsimp [y₀, mB, mR]
      ring
    rw [hpair]
  obtain ⟨ε, _, w, hc_gen, hε_preserve⟩ := exists_perturbed_generic_objective hP c₀
  let c : Fin D.d → ℝ := c₀ + ε • w
  let toSimplex := plaToSimplexEquiv L n hn0 hn1
  have h0_eq : ∀ u v : L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.verts,
      u.1 0 = v.1 0 ↔ (toSimplex u).1 0 = (toSimplex v).1 0 := fun u v ↦ by
    have hu := Subgrid.mem_verts.mp u.2 0
    have hv := Subgrid.mem_verts.mp v.2 0
    rw [plaSubgrid_blocks_zero, Finset.mem_Icc] at hu hv
    rw [plaToSimplexEquiv_zero, plaToSimplexEquiv_zero]; omega
  have h1_eq : ∀ u v : L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.verts,
      u.1 1 = v.1 1 ↔ (toSimplex u).1 1 = (toSimplex v).1 1 := fun u v ↦ by
    have hu := Subgrid.mem_verts.mp u.2 1
    have hv := Subgrid.mem_verts.mp v.2 1
    rw [plaSubgrid_blocks_one, Finset.mem_Icc] at hu hv
    rw [plaToSimplexEquiv_one, plaToSimplexEquiv_one]; omega
  have hadj0 : ∀ u v : L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.verts,
      AdjInDim 0 u.1 v.1 ↔ AdjInDim 0 (toSimplex u).1 (toSimplex v).1 := fun u v ↦
    ⟨fun ⟨h0, he⟩ ↦ ⟨mt (h0_eq u v).mpr h0, fun j hj ↦ by
        fin_cases j <;> [exact absurd rfl hj; exact (h1_eq u v).mp (he 1 (by decide))]⟩,
     fun ⟨h0, he⟩ ↦ ⟨mt (h0_eq u v).mp h0, fun j hj ↦ by
        fin_cases j <;> [exact absurd rfl hj; exact (h1_eq u v).mpr (he 1 (by decide))]⟩⟩
  have hadj1 : ∀ u v : L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.verts,
      AdjInDim 1 u.1 v.1 ↔ AdjInDim 1 (toSimplex u).1 (toSimplex v).1 := fun u v ↦
    ⟨fun ⟨h1, he⟩ ↦ ⟨mt (h1_eq u v).mpr h1, fun j hj ↦ by
        fin_cases j <;> [exact (h0_eq u v).mp (he 0 (by decide)); exact absurd rfl hj]⟩,
     fun ⟨h1, he⟩ ↦ ⟨mt (h1_eq u v).mp h1, fun j hj ↦ by
        fin_cases j <;> [exact (h0_eq u v).mpr (he 0 (by decide)); exact absurd rfl hj]⟩⟩
  let e_pla_real : GridIso L.toBlockColoredArrangement.toBlockSignotope.plaInducedOrientation
      L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid
      (realizedGridOrientation n hn hP φ c hc_gen) (simplexGrid n) :=
    { toEquiv := toSimplex
      arc_iff := fun y₁ y₂ ↦ by
        have hy10 := Subgrid.mem_verts.mp y₁.2 0
        have hy11 := Subgrid.mem_verts.mp y₁.2 1
        have hy20 := Subgrid.mem_verts.mp y₂.2 0
        have hy21 := Subgrid.mem_verts.mp y₂.2 1
        rw [plaSubgrid_blocks_zero, Finset.mem_Icc] at hy10 hy20
        rw [plaSubgrid_blocks_one, Finset.mem_Icc] at hy11 hy21
        let q₁ : Fin (n 0 + 1) := ⟨y₁.1 0 - (r + 1), by dsimp [n]; omega⟩
        let p₁ : Fin (n 1 + 1) := ⟨y₁.1 1 - 1, by dsimp [n]; omega⟩
        let q₂ : Fin (n 0 + 1) := ⟨y₂.1 0 - (r + 1), by dsimp [n]; omega⟩
        let p₂ : Fin (n 1 + 1) := ⟨y₂.1 1 - 1, by dsimp [n]; omega⟩
        have hadj_iff : GridAdj y₁.1 y₂.1 ↔ GridAdj (toSimplex y₁).1 (toSimplex y₂).1 := by
          rw [gridAdj_def, gridAdj_def, Fin.exists_fin_two, Fin.exists_fin_two,
            hadj0 y₁ y₂, hadj1 y₁ y₂]
        have hO_arc : (realizedGridOrientation n hn hP φ c hc_gen).arc
              (toSimplex y₁).1 (toSimplex y₂).1 ↔
            GridAdj (toSimplex y₁).1 (toSimplex y₂).1 ∧
              c ⬝ᵥ (vp q₁ p₁).1 < c ⬝ᵥ (vp q₂ p₂).1 := by
          change (if hmem : (toSimplex y₁).1 ∈ (simplexGrid n).verts ∧
              (toSimplex y₂).1 ∈ (simplexGrid n).verts then _ else _) ↔ _
          rw [dite_eq_left ⟨(toSimplex y₁).2, (toSimplex y₂).2⟩]
          have hv1 : vertexEquivOfCombEquiv n hn hP φ (toSimplex y₁) = vp q₁ p₁ := by
            dsimp [vp]; exact congrArg (vertexEquivOfCombEquiv n hn hP φ)
              (Subtype.ext (by ext i; fin_cases i <;> rfl))
          have hv2 : vertexEquivOfCombEquiv n hn hP φ (toSimplex y₂) = vp q₂ p₂ := by
            dsimp [vp]; exact congrArg (vertexEquivOfCombEquiv n hn hP φ)
              (Subtype.ext (by ext i; fin_cases i <;> rfl))
          rw [hv1, hv2]
        rw [L.plaInducedOrientation_arc_iff_crossX y₁.2 y₂.2, hO_arc, ← hadj_iff]
        refine and_congr_right fun hadj ↦ ?_
        have hidx1 : (⟨y₁.1 1 - 1, by omega⟩ : Fin (r + b)) =
            ⟨p₁.1, by have := p₁.2; omega⟩ := Fin.ext rfl
        have hidx01 : (⟨y₁.1 0 - 1, by omega⟩ : Fin (r + b)) =
            ⟨r + q₁.1, by have := q₁.2; omega⟩ := Fin.ext (by dsimp [q₁]; omega)
        have hidx2 : (⟨y₂.1 1 - 1, by omega⟩ : Fin (r + b)) =
            ⟨p₂.1, by have := p₂.2; omega⟩ := Fin.ext rfl
        have hidx02 : (⟨y₂.1 0 - 1, by omega⟩ : Fin (r + b)) =
            ⟨r + q₂.1, by have := q₂.2; omega⟩ := Fin.ext (by dsimp [q₂]; omega)
        rw [hidx1, hidx01, hidx2, hidx02]
        have hlt_c0 : L.crossX ⟨p₂.1, by have := p₂.2; omega⟩ ⟨r + q₂.1, by have := q₂.2; omega⟩ <
            L.crossX ⟨p₁.1, by have := p₁.2; omega⟩ ⟨r + q₁.1, by have := q₁.2; omega⟩ ↔
            c₀ ⬝ᵥ (vp q₁ p₁).1 < c₀ ⬝ᵥ (vp q₂ p₂).1 := by
          rw [hc₀_eval q₁ p₁, hc₀_eval q₂ p₂]; constructor <;> intro h <;> linarith
        refine ⟨fun hlt ↦ hε_preserve (vp q₁ p₁) (vp q₂ p₂) (hlt_c0.mp hlt), fun hc_lt ↦ ?_⟩
        by_cases hne_c0 : c₀ ⬝ᵥ (vp q₁ p₁).1 = c₀ ⬝ᵥ (vp q₂ p₂).1
        · have heq_x :
              L.crossX ⟨p₂.1, by have := p₂.2; omega⟩ ⟨r + q₂.1, by have := q₂.2; omega⟩ =
              L.crossX ⟨p₁.1, by have := p₁.2; omega⟩ ⟨r + q₁.1, by have := q₁.2; omega⟩ := by
            rw [hc₀_eval q₁ p₁, hc₀_eval q₂ p₂] at hne_c0; linarith
          exfalso
          have hadj_simp := hadj_iff.mp hadj
          rcases Fin.exists_fin_two.mp hadj_simp with h0 | h1
          · have h1eq : (toSimplex y₁).1 1 = (toSimplex y₂).1 1 := h0.2 1 (by decide)
            have hq_ne : q₁ ≠ q₂ := fun hq ↦ h0.1 (congrArg Fin.val hq)
            have hp_val : p₁.1 = p₂.1 := h1eq
            have hp_fin : (⟨p₂.1, by have := p₂.2; omega⟩ : Fin (r + b)) =
                ⟨p₁.1, by have := p₁.2; omega⟩ := Fin.ext hp_val.symm
            rw [hp_fin] at heq_x
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hq_ne) with hlt | hgt
            · have hne0 := L.tripleDet_ne_zero
                (Fin.mk_lt_mk.mpr (by dsimp [p₁]; omega) :
                  (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                    ⟨r + q₁.1, by have := q₁.2; omega⟩)
                (Fin.mk_lt_mk.mpr (by omega) :
                  (⟨r + q₁.1, by have := q₁.2; omega⟩ : Fin (r + b)) <
                    ⟨r + q₂.1, by have := q₂.2; omega⟩)
              rcases hne0.lt_or_gt with hdet | hdet
              · have hcx := (L.tripleDet_lt_zero_iff_crossX
                  (Fin.mk_lt_mk.mpr (by dsimp [p₁]; omega) :
                    (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₁.1, by have := q₁.2; omega⟩)
                  (Fin.mk_lt_mk.mpr (by omega) :
                    (⟨r + q₁.1, by have := q₁.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₂.1, by have := q₂.2; omega⟩)).mp hdet
                linarith
              · have hcx := (L.tripleDet_gt_zero_iff_crossX
                  (Fin.mk_lt_mk.mpr (by dsimp [p₁]; omega) :
                    (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₁.1, by have := q₁.2; omega⟩)
                  (Fin.mk_lt_mk.mpr (by omega) :
                    (⟨r + q₁.1, by have := q₁.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₂.1, by have := q₂.2; omega⟩)).mp hdet
                linarith
            · have hne0 := L.tripleDet_ne_zero
                (Fin.mk_lt_mk.mpr (by dsimp [p₁]; omega) :
                  (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                    ⟨r + q₂.1, by have := q₂.2; omega⟩)
                (Fin.mk_lt_mk.mpr (by omega) :
                  (⟨r + q₂.1, by have := q₂.2; omega⟩ : Fin (r + b)) <
                    ⟨r + q₁.1, by have := q₁.2; omega⟩)
              rcases hne0.lt_or_gt with hdet | hdet
              · have hcx := (L.tripleDet_lt_zero_iff_crossX
                  (Fin.mk_lt_mk.mpr (by dsimp [p₁]; omega) :
                    (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₂.1, by have := q₂.2; omega⟩)
                  (Fin.mk_lt_mk.mpr (by omega) :
                    (⟨r + q₂.1, by have := q₂.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₁.1, by have := q₁.2; omega⟩)).mp hdet
                linarith
              · have hcx := (L.tripleDet_gt_zero_iff_crossX
                  (Fin.mk_lt_mk.mpr (by dsimp [p₁]; omega) :
                    (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₂.1, by have := q₂.2; omega⟩)
                  (Fin.mk_lt_mk.mpr (by omega) :
                    (⟨r + q₂.1, by have := q₂.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₁.1, by have := q₁.2; omega⟩)).mp hdet
                linarith
          · have h0eq : (toSimplex y₁).1 0 = (toSimplex y₂).1 0 := h1.2 0 (by decide)
            have hp_ne : p₁ ≠ p₂ := fun hp ↦ h1.1 (congrArg Fin.val hp)
            have hq_val : q₁.1 = q₂.1 := h0eq
            have hq_fin : (⟨r + q₂.1, by have := q₂.2; omega⟩ : Fin (r + b)) =
                ⟨r + q₁.1, by have := q₁.2; omega⟩ := Fin.ext (by simp [hq_val])
            rw [hq_fin] at heq_x
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hp_ne) with hlt | hgt
            · have hne0 := L.tripleDet_ne_zero
                (Fin.mk_lt_mk.mpr hlt :
                  (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                    ⟨p₂.1, by have := p₂.2; omega⟩)
                (Fin.mk_lt_mk.mpr (by dsimp [p₂]; omega) :
                  (⟨p₂.1, by have := p₂.2; omega⟩ : Fin (r + b)) <
                    ⟨r + q₁.1, by have := q₁.2; omega⟩)
              rcases hne0.lt_or_gt with hdet | hdet
              · have hcx := (L.tripleDet_lt_zero_iff_crossX_right
                  (Fin.mk_lt_mk.mpr hlt :
                    (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                      ⟨p₂.1, by have := p₂.2; omega⟩)
                  (Fin.mk_lt_mk.mpr (by dsimp [p₂]; omega) :
                    (⟨p₂.1, by have := p₂.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₁.1, by have := q₁.2; omega⟩)).mp hdet
                linarith
              · have hcx := (L.tripleDet_gt_zero_iff_crossX_right
                  (Fin.mk_lt_mk.mpr hlt :
                    (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                      ⟨p₂.1, by have := p₂.2; omega⟩)
                  (Fin.mk_lt_mk.mpr (by dsimp [p₂]; omega) :
                    (⟨p₂.1, by have := p₂.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₁.1, by have := q₁.2; omega⟩)).mp hdet
                linarith
            · have hne0 := L.tripleDet_ne_zero
                (Fin.mk_lt_mk.mpr hgt :
                  (⟨p₂.1, by have := p₂.2; omega⟩ : Fin (r + b)) <
                    ⟨p₁.1, by have := p₁.2; omega⟩)
                (Fin.mk_lt_mk.mpr (by dsimp [p₁]; omega) :
                  (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                    ⟨r + q₁.1, by have := q₁.2; omega⟩)
              rcases hne0.lt_or_gt with hdet | hdet
              · have hcx := (L.tripleDet_lt_zero_iff_crossX_right
                  (Fin.mk_lt_mk.mpr hgt :
                    (⟨p₂.1, by have := p₂.2; omega⟩ : Fin (r + b)) <
                      ⟨p₁.1, by have := p₁.2; omega⟩)
                  (Fin.mk_lt_mk.mpr (by dsimp [p₁]; omega) :
                    (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₁.1, by have := q₁.2; omega⟩)).mp hdet
                linarith
              · have hcx := (L.tripleDet_gt_zero_iff_crossX_right
                  (Fin.mk_lt_mk.mpr hgt :
                    (⟨p₂.1, by have := p₂.2; omega⟩ : Fin (r + b)) <
                      ⟨p₁.1, by have := p₁.2; omega⟩)
                  (Fin.mk_lt_mk.mpr (by dsimp [p₁]; omega) :
                    (⟨p₁.1, by have := p₁.2; omega⟩ : Fin (r + b)) <
                      ⟨r + q₁.1, by have := q₁.2; omega⟩)).mp hdet
                linarith
        · rcases lt_or_gt_of_ne hne_c0 with hlt_0 | hgt_0
          · exact hlt_c0.mpr hlt_0
          · exact absurd (hε_preserve (vp q₂ p₂) (vp q₁ p₁) hgt_0) (not_lt_of_gt hc_lt)
      sameDim_iff := fun x₁ x₂ x₃ x₄ ↦ by
        rw [sameDim_def, sameDim_def, Fin.exists_fin_two, Fin.exists_fin_two,
          hadj0 x₁ x₂, hadj0 x₃ x₄, hadj1 x₁ x₂, hadj1 x₃ x₄] }
  exact ⟨n, hn, _, inferInstance, inferInstance, D.d, D.P, hP, φ, c, hc_gen,
    ⟨hiso.some.trans e_pla_real⟩⟩

/-- **Theorem 1 (Part 2, equivalence for 2D grids)** (`\label{thm:felsnerGaertnerTschirschnitz}`,
Section 2, line 144): given `S₀.gridDim = 2`, `(O, S₀)` is polytope-realizable if and only if
it is isomorphic to the orientation induced by a `BlockStraightLineArrangement r b`. -/
theorem isRealizableGridOrientation_iff_exists_straightLine_of_gridDim_eq_two
    {O : GridOrientation 2} {S₀ : Subgrid 2} (hgdim : S₀.gridDim = 2) :
    IsRealizableGridOrientation O S₀ ↔
      ∃ r b : ℕ, ∃ L : BlockStraightLineArrangement r b,
        IsGridIso O S₀ L.toBlockColoredArrangement.toBlockSignotope.plaInducedOrientation
          L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid :=
  ⟨fun hR ↦ (exists_straightLine_of_isRealizableGridOrientation hR).2,
   fun ⟨_, _, L, hiso⟩ ↦ isRealizableGridOrientation_of_straightLine hgdim L hiso⟩

/-- **Theorem 1 (Part 2, unconditional 2D equivalence)**
(`\label{thm:felsnerGaertnerTschirschnitz}`, Section 2, line 144): a grid orientation `(O, S₀)`
on `Fin 2 → ℕ` is polytope-realizable if and only if `S₀.gridDim = 2` and `(O, S₀)` is
isomorphic to the orientation induced by a `BlockStraightLineArrangement r b`. -/
theorem isRealizableGridOrientation_iff_gridDim_eq_two_and_exists_straightLine
    {O : GridOrientation 2} {S₀ : Subgrid 2} :
    IsRealizableGridOrientation O S₀ ↔
      S₀.gridDim = 2 ∧
        ∃ r b : ℕ, ∃ L : BlockStraightLineArrangement r b,
          IsGridIso O S₀ L.toBlockColoredArrangement.toBlockSignotope.plaInducedOrientation
            L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid :=
  ⟨exists_straightLine_of_isRealizableGridOrientation,
   fun ⟨hgdim, _, _, L, hiso⟩ ↦ isRealizableGridOrientation_of_straightLine hgdim L hiso⟩

end Papers.arxiv_2604_04097
