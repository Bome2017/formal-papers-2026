module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gabriel Gutierrez Alva, Jorge Luis
   Neira Riveros, "Distance-k Domination Number in Triangular Matchstick Graphs",
   arXiv:2605.30655, https://arxiv.org/abs/2605.30655. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30655.Defs

/-!
# Radius and Single-Vertex Distance-k Domination Threshold of $T_d$

Exact closed-form shortest-path distance in three-coordinate form, corner characterization of
vertex eccentricity, inductive eccentricity shift from $T_d$ to $T_{d+3}$, the exact radius
$\mathrm{rad}(T_d) = \lceil 2d/3 \rceil = \lfloor (2d + 2)/3 \rfloor$, and the sharp
characterization $\gamma_k(T_d) = 1 \iff \lceil 2d/3 \rceil \le k$.

## Main declarations

- `Papers.arxiv_2605_30655.cornerOrigin`, `Papers.arxiv_2605_30655.cornerX`,
  `Papers.arxiv_2605_30655.cornerZ`: the three corner vertices $(0, 0, 0)$, $(d, d, 0)$, and
  $(0, d, d)$ of $T_d$.
- `Papers.arxiv_2605_30655.triangularGridGraph_two_mul_dist`,
  `Papers.arxiv_2605_30655.triangularGridGraph_dist_eq_half_sum`: three-coordinate distance
  formula in $T_d$.
- `Papers.arxiv_2605_30655.triangularGridGraph_eccent_eq_max_corners`,
  `Papers.arxiv_2605_30655.exists_corner_edist_eq_eccent`,
  `Papers.arxiv_2605_30655.triangularGridGraph_eccent_inner_shift`,
  `Papers.arxiv_2605_30655.triangularGridGraph_eccent_boundary_ge`: corner eccentricity
  formula and inductive shift from $T_d$ to $T_{d+3}$.
- `Papers.arxiv_2605_30655.centerVertex`,
  `Papers.arxiv_2605_30655.radius_triangularGridGraph`,
  `Papers.arxiv_2605_30655.radius_triangularGridGraph_eq_ceil`,
  `Papers.arxiv_2605_30655.radius_toNat_triangularGridGraph`: exact radius of $T_d$.
- `Papers.arxiv_2605_30655.distDomNum_triangularGridGraph_eq_one_of_le`,
  `Papers.arxiv_2605_30655.distDomNum_triangularGridGraph_eq_one_of_ceil_le`,
  `Papers.arxiv_2605_30655.distDomNum_triangularGridGraph_eq_one_of_le_floor`,
  `Papers.arxiv_2605_30655.distDomNum_triangularGridGraph_eq_one_iff`: sharp characterization
  of $\gamma_k(T_d) = 1$.

## Source correspondence

- `sections/intro.tex`: radius formula.
- `sections/4_radius/radius.tex` (`\label{claim:mindist}`, proof of `\label{teo:radio}`):
  three-coordinate distance, corner
  eccentricity, and inductive strip shift.
- `sections/4_radius/radius_coro.tex`:
  characterization of $\gamma_k(T_d) = 1$ and equivalence with $d \le \lfloor 3k/2 \rfloor$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30655

open Combinatorics.Grid

/-! ### 1. Three-Coordinate Corners and Shortest-Path Distance -/

/-- The origin corner $(0, 0, 0)$ of $T_d$. -/
@[expose] def cornerOrigin (d : ℕ) : TriangularVertex d := ⟨0, 0, Nat.zero_le d⟩

/-- The horizontal right corner $(d, d, 0)$ of $T_d$. -/
@[expose] def cornerX (d : ℕ) : TriangularVertex d := ⟨d, 0, by omega⟩

/-- The top corner $(0, d, d)$ of $T_d$. -/
@[expose] def cornerZ (d : ℕ) : TriangularVertex d := ⟨0, d, by omega⟩

/-- Definitional unfolding of `cornerOrigin`. -/
lemma cornerOrigin_def (d : ℕ) :
    cornerOrigin d = ⟨0, 0, Nat.zero_le d⟩ := rfl

/-- Definitional unfolding of `cornerX`. -/
lemma cornerX_def (d : ℕ) :
    cornerX d = ⟨d, 0, by omega⟩ := rfl

/-- Definitional unfolding of `cornerZ`. -/
lemma cornerZ_def (d : ℕ) :
    cornerZ d = ⟨0, d, by omega⟩ := rfl

@[simp, grind =]
lemma cornerOrigin_fst (d : ℕ) : (cornerOrigin d).fst = 0 := rfl

@[simp, grind =]
lemma cornerOrigin_snd (d : ℕ) : (cornerOrigin d).snd = 0 := rfl

@[simp, grind =]
lemma cornerOrigin_coordSum (d : ℕ) : (cornerOrigin d).coordSum = 0 := rfl

@[simp, grind =]
lemma cornerX_fst (d : ℕ) : (cornerX d).fst = d := rfl

@[simp, grind =]
lemma cornerX_snd (d : ℕ) : (cornerX d).snd = 0 := rfl

@[simp, grind =]
lemma cornerX_coordSum (d : ℕ) : (cornerX d).coordSum = d := rfl

@[simp, grind =]
lemma cornerZ_fst (d : ℕ) : (cornerZ d).fst = 0 := rfl

@[simp, grind =]
lemma cornerZ_snd (d : ℕ) : (cornerZ d).snd = d := rfl

@[simp, grind =]
lemma cornerZ_coordSum (d : ℕ) : (cornerZ d).coordSum = d := by
  simp [TriangularVertex.coordSum_def]

/-- Twice the graph distance in $T_d$ equals the $\ell_1$-difference in the three barycentric
coordinates $(x, y, z) = (v.\mathrm{fst}, v.\mathrm{coordSum}, v.\mathrm{snd})$. -/
theorem triangularGridGraph_two_mul_dist (d : ℕ) (u v : TriangularVertex d) :
    2 * (triangularGridGraph d).dist u v =
      ((u.fst : ℤ) - v.fst).natAbs + ((u.coordSum : ℤ) - v.coordSum).natAbs +
        ((u.snd : ℤ) - v.snd).natAbs := by
  rw [triangularGridGraph_dist_eq_triangularDist, triangularDist_toLat,
    TriangularVertex.coordSum_def, TriangularVertex.coordSum_def]
  push_cast
  omega

/-- Closed-form three-coordinate shortest-path distance in $T_d$ over $\mathbb{R}$. -/
theorem triangularGridGraph_dist_eq_half_sum (d : ℕ) (u v : TriangularVertex d) :
    ((triangularGridGraph d).dist u v : ℝ) =
      (|(u.fst : ℝ) - v.fst| + |(u.coordSum : ℝ) - v.coordSum| +
        |(u.snd : ℝ) - v.snd|) / 2 := by
  have h2 := congrArg (Nat.cast (R := ℝ)) (triangularGridGraph_two_mul_dist d u v)
  have hcast : ∀ a b : ℕ, ((((a : ℤ) - (b : ℤ)).natAbs : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
    intro a b
    by_cases h : b ≤ a
    · have h1 : ((a : ℤ) - (b : ℤ)).natAbs = a - b := by omega
      have h2' : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr h
      rw [h1, abs_of_nonneg (sub_nonneg.mpr h2'), Nat.cast_sub h]
    · have hlt : a < b := Nat.lt_of_not_ge h
      have h1 : ((a : ℤ) - (b : ℤ)).natAbs = b - a := by omega
      have h2' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hlt.le
      rw [h1, abs_of_nonpos (sub_nonpos.mpr h2'), Nat.cast_sub hlt.le]
      ring
  push_cast at h2
  rw [hcast u.fst v.fst, hcast u.coordSum v.coordSum, hcast u.snd v.snd] at h2
  linarith

/-! ### 2. Corner Distances and Vertex Eccentricity -/

/-- The distance from `u` to the origin corner $(0, 0, 0)$ in $T_d$ equals $u.\mathrm{coordSum}$.
-/
theorem triangularGridGraph_dist_cornerOrigin (d : ℕ) (u : TriangularVertex d) :
    (triangularGridGraph d).dist u (cornerOrigin d) = u.coordSum := by
  have h := triangularGridGraph_two_mul_dist d u (cornerOrigin d)
  rw [cornerOrigin_fst, cornerOrigin_snd, cornerOrigin_coordSum] at h
  have hsum := u.coordSum_def
  omega

/-- The distance from `u` to the right corner $(d, d, 0)$ in $T_d$ equals $d - u.\mathrm{fst}$. -/
theorem triangularGridGraph_dist_cornerX (d : ℕ) (u : TriangularVertex d) :
    (triangularGridGraph d).dist u (cornerX d) = d - u.fst := by
  have hu := u.sum_le
  have hsum := u.coordSum_def
  have h := triangularGridGraph_two_mul_dist d u (cornerX d)
  rw [cornerX_fst, cornerX_snd, cornerX_coordSum] at h
  omega

/-- The distance from `u` to the top corner $(0, d, d)$ in $T_d$ equals $d - u.\mathrm{snd}$. -/
theorem triangularGridGraph_dist_cornerZ (d : ℕ) (u : TriangularVertex d) :
    (triangularGridGraph d).dist u (cornerZ d) = d - u.snd := by
  have hu := u.sum_le
  have hsum := u.coordSum_def
  have h := triangularGridGraph_two_mul_dist d u (cornerZ d)
  rw [cornerZ_fst, cornerZ_snd, cornerZ_coordSum] at h
  omega

private lemma triangularGridGraph_edist_eq_coe_dist {d : ℕ} (u v : TriangularVertex d) :
    (triangularGridGraph d).edist u v = (((triangularGridGraph d).dist u v : ℕ) : ℕ∞) := by
  rw [triangularGridGraph_edist_eq_triangularDist, triangularGridGraph_dist_eq_triangularDist]

/-- The eccentricity of a vertex `u` in $T_d$ equals the maximum of its distances to the three
corners $(0, 0, 0)$, $(d, d, 0)$, and $(0, d, d)$. -/
theorem triangularGridGraph_eccent_eq_max_corners (d : ℕ) (u : TriangularVertex d) :
    (triangularGridGraph d).eccent u =
      ((max (max u.coordSum (d - u.fst)) (d - u.snd) : ℕ) : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [triangularGridGraph_edist_eq_coe_dist]
    refine Nat.cast_le.mpr ?_
    rw [triangularGridGraph_dist_eq_triangularDist, triangularDist_toLat,
      TriangularVertex.coordSum_def]
    have hu := u.sum_le
    have hv := v.sum_le
    omega
  · have h0 : (u.coordSum : ℕ∞) ≤ (triangularGridGraph d).eccent u := by
      rw [← triangularGridGraph_dist_cornerOrigin d u, ← triangularGridGraph_edist_eq_coe_dist]
      exact SimpleGraph.edist_le_eccent
    have hx : ((d - u.fst : ℕ) : ℕ∞) ≤ (triangularGridGraph d).eccent u := by
      rw [← triangularGridGraph_dist_cornerX d u, ← triangularGridGraph_edist_eq_coe_dist]
      exact SimpleGraph.edist_le_eccent
    have hz : ((d - u.snd : ℕ) : ℕ∞) ≤ (triangularGridGraph d).eccent u := by
      rw [← triangularGridGraph_dist_cornerZ d u, ← triangularGridGraph_edist_eq_coe_dist]
      exact SimpleGraph.edist_le_eccent
    exact max_le (max_le h0 hx) hz

/-- Every vertex of $T_d$ attains its eccentricity at one of the three corner vertices. -/
theorem exists_corner_edist_eq_eccent (d : ℕ) (u : TriangularVertex d) :
    ∃ v ∈ ({cornerOrigin d, cornerX d, cornerZ d} : Finset (TriangularVertex d)),
      (triangularGridGraph d).edist u v = (triangularGridGraph d).eccent u := by
  rw [triangularGridGraph_eccent_eq_max_corners]
  rcases le_total (max u.coordSum (d - u.fst)) (d - u.snd) with hmax | hmax
  · refine ⟨cornerZ d, by simp, ?_⟩
    rw [triangularGridGraph_edist_eq_coe_dist, triangularGridGraph_dist_cornerZ,
      max_eq_right hmax]
  · rw [max_eq_left hmax]
    rcases le_total u.coordSum (d - u.fst) with h0x | h0x
    · refine ⟨cornerX d, by simp, ?_⟩
      rw [triangularGridGraph_edist_eq_coe_dist, triangularGridGraph_dist_cornerX,
        max_eq_right h0x]
    · refine ⟨cornerOrigin d, by simp, ?_⟩
      rw [triangularGridGraph_edist_eq_coe_dist, triangularGridGraph_dist_cornerOrigin,
        max_eq_left h0x]

/-- Embedding $T_d$ into the interior of $T_{d+3}$ via $(x, z) \mapsto (x + 1, z + 1)$ increases
every vertex eccentricity by $2$. -/
theorem triangularGridGraph_eccent_inner_shift (d : ℕ) (v : TriangularVertex d) :
    (triangularGridGraph (d + 3)).eccent
        ⟨v.fst + 1, v.snd + 1, by have := v.sum_le; omega⟩ =
      (triangularGridGraph d).eccent v + 2 := by
  rw [triangularGridGraph_eccent_eq_max_corners, triangularGridGraph_eccent_eq_max_corners]
  have hv := v.sum_le
  have hmax :
      max (max (⟨v.fst + 1, v.snd + 1, by omega⟩ : TriangularVertex (d + 3)).coordSum
          (d + 3 - (v.fst + 1)))
        (d + 3 - (v.snd + 1)) =
        max (max v.coordSum (d - v.fst)) (d - v.snd) + 2 := by
    rw [TriangularVertex.coordSum_mk, TriangularVertex.coordSum_def]
    omega
  rw [hmax]
  push_cast
  rfl

/-- Every vertex on the outer boundary of $T_{d+3}$ has eccentricity equal to $d + 3$, and in
particular at least $\lfloor (2(d + 3) + 2)/3 \rfloor$. -/
theorem triangularGridGraph_eccent_boundary_ge (d : ℕ) (u : TriangularVertex (d + 3))
    (hu : u.fst = 0 ∨ u.snd = 0 ∨ u.coordSum = d + 3) :
    (((2 * (d + 3) + 2) / 3 : ℕ) : ℕ∞) ≤ (triangularGridGraph (d + 3)).eccent u := by
  rw [triangularGridGraph_eccent_eq_max_corners]
  have hsum := u.sum_le
  have hcoord := u.coordSum_def
  have heq : max (max u.coordSum (d + 3 - u.fst)) (d + 3 - u.snd) = d + 3 := by
    rcases hu with hfst | hsnd | hcs
    · omega
    · omega
    · omega
  rw [heq]
  exact Nat.cast_le.mpr (by omega)

/-! ### 3. Central Vertex and Exact Radius of $T_d$ -/

/-- Canonical central vertex $(\lfloor d/3 \rfloor, \lfloor (d + 1)/3 \rfloor)$ of $T_d$. -/
@[expose] def centerVertex (d : ℕ) : TriangularVertex d :=
  ⟨d / 3, (d + 1) / 3, by omega⟩

/-- Definitional unfolding of `centerVertex`. -/
lemma centerVertex_def (d : ℕ) :
    centerVertex d = ⟨d / 3, (d + 1) / 3, by omega⟩ := rfl

@[simp, grind =]
lemma centerVertex_fst (d : ℕ) : (centerVertex d).fst = d / 3 := rfl

@[simp, grind =]
lemma centerVertex_snd (d : ℕ) : (centerVertex d).snd = (d + 1) / 3 := rfl

@[simp, grind =]
lemma centerVertex_coordSum (d : ℕ) : (centerVertex d).coordSum = d / 3 + (d + 1) / 3 := rfl

/-- The canonical vertex `centerVertex d` has eccentricity $\lfloor (2d + 2)/3 \rfloor$. -/
theorem triangularGridGraph_eccent_centerVertex (d : ℕ) :
    (triangularGridGraph d).eccent (centerVertex d) = (((2 * d + 2) / 3 : ℕ) : ℕ∞) := by
  rw [triangularGridGraph_eccent_eq_max_corners]
  simp only [centerVertex_fst, centerVertex_snd, centerVertex_coordSum]
  congr 1
  omega

private lemma radius_lower_bound (d : ℕ) :
    ∀ u : TriangularVertex d,
      (((2 * d + 2) / 3 : ℕ) : ℕ∞) ≤ (triangularGridGraph d).eccent u := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | d
    · intro u
      rw [triangularGridGraph_eccent_eq_max_corners, TriangularVertex.coordSum_def]
      exact Nat.cast_le.mpr (by have := u.sum_le; omega)
    · intro u
      rw [triangularGridGraph_eccent_eq_max_corners, TriangularVertex.coordSum_def]
      exact Nat.cast_le.mpr (by have := u.sum_le; omega)
    · intro u
      rw [triangularGridGraph_eccent_eq_max_corners, TriangularVertex.coordSum_def]
      exact Nat.cast_le.mpr (by have := u.sum_le; omega)
    · intro u
      by_cases hb : u.fst = 0 ∨ u.snd = 0 ∨ u.coordSum = d + 3
      · exact triangularGridGraph_eccent_boundary_ge d u hb
      · push Not at hb
        have hu := u.sum_le
        rw [TriangularVertex.coordSum_def] at hb
        let v : TriangularVertex d := ⟨u.fst - 1, u.snd - 1, by omega⟩
        have huv : u = ⟨v.fst + 1, v.snd + 1, by have := v.sum_le; omega⟩ := by
          ext <;> simp [v] <;> omega
        rw [huv, triangularGridGraph_eccent_inner_shift d v]
        have hrec := ih d (by omega) v
        have hstep : (((2 * (d + 3) + 2) / 3 : ℕ) : ℕ∞) = (((2 * d + 2) / 3 : ℕ) : ℕ∞) + 2 := by
          norm_cast
          omega
        rw [hstep]
        exact add_le_add hrec le_rfl

/-- The graph radius of $T_d$ equals $\lfloor (2d + 2)/3 \rfloor$. -/
theorem radius_triangularGridGraph (d : ℕ) :
    (triangularGridGraph d).radius = (((2 * d + 2) / 3 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · rw [← triangularGridGraph_eccent_centerVertex d]
    exact SimpleGraph.radius_le_eccent
  · exact le_iInf (radius_lower_bound d)

private lemma nat_ceil_two_mul_div_three (d : ℕ) :
    Nat.ceil ((2 * (d : ℝ)) / 3) = (2 * d + 2) / 3 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have h : 2 * d ≤ 3 * ((2 * d + 2) / 3) := by omega
    have hr : (2 * (d : ℝ)) ≤ 3 * (((2 * d + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · have hceil : (2 * (d : ℝ)) / 3 ≤ (Nat.ceil ((2 * (d : ℝ)) / 3) : ℝ) := Nat.le_ceil _
    have hr : 2 * (d : ℝ) ≤ 3 * (Nat.ceil ((2 * (d : ℝ)) / 3) : ℝ) := by linarith
    have h : 2 * d ≤ 3 * Nat.ceil ((2 * (d : ℝ)) / 3) := by exact_mod_cast hr
    omega

/-- The graph radius of $T_d$ equals $\lceil 2d/3 \rceil$. -/
theorem radius_triangularGridGraph_eq_ceil (d : ℕ) :
    (triangularGridGraph d).radius = ((Nat.ceil ((2 * (d : ℝ)) / 3) : ℕ) : ℕ∞) := by
  rw [radius_triangularGridGraph, nat_ceil_two_mul_div_three]

/-- The natural-valued graph radius of $T_d$ equals $\lfloor (2d + 2)/3 \rfloor$. -/
theorem radius_toNat_triangularGridGraph (d : ℕ) :
    (triangularGridGraph d).radius.toNat = (2 * d + 2) / 3 := by
  rw [radius_triangularGridGraph, ENat.toNat_natCast]

/-! ### 4. Sharp Threshold for Single-Vertex Distance-$k$ Domination -/

/-- When $k \ge \lfloor (2d + 2)/3 \rfloor$, the central vertex distance-$k$ dominates all of
$T_d$, so $\gamma_k(T_d) = 1$. -/
theorem distDomNum_triangularGridGraph_eq_one_of_le (d k : ℕ) (hk : (2 * d + 2) / 3 ≤ k) :
    (triangularGridGraph d).distDomNum k = 1 := by
  apply le_antisymm _ ((triangularGridGraph d).one_le_distDomNum_of_nonempty k)
  have hdom : (triangularGridGraph d).IsDistDominatingSet k
      (({centerVertex d} : Finset (TriangularVertex d)) : Set (TriangularVertex d)) := by
    intro v
    refine ⟨centerVertex d, by simp, ?_⟩
    rw [SimpleGraph.edist_comm]
    have hle := (SimpleGraph.edist_le_eccent (G := triangularGridGraph d) (u := centerVertex d)
      (v := v)).trans_eq (triangularGridGraph_eccent_centerVertex d)
    exact hle.trans (Nat.cast_le.mpr hk)
  exact ((triangularGridGraph d).distDomNum_le_of_isDistDominatingSet hdom).trans_eq
    (Finset.card_singleton _)

/-- Ceiling formulation of the single-vertex distance-$k$ domination threshold:
$\gamma_k(T_d) = 1$ whenever $k \ge \lceil 2d/3 \rceil$. -/
theorem distDomNum_triangularGridGraph_eq_one_of_ceil_le (d k : ℕ)
    (hk : Nat.ceil ((2 * (d : ℝ)) / 3) ≤ k) :
    (triangularGridGraph d).distDomNum k = 1 := by
  rw [nat_ceil_two_mul_div_three] at hk
  exact distDomNum_triangularGridGraph_eq_one_of_le d k hk

/-- Equivalent floor threshold $\gamma_k(T_d) = 1$ whenever $d \le \lfloor 3k/2 \rfloor$. -/
theorem distDomNum_triangularGridGraph_eq_one_of_le_floor (d k : ℕ) (hk : d ≤ 3 * k / 2) :
    (triangularGridGraph d).distDomNum k = 1 :=
  distDomNum_triangularGridGraph_eq_one_of_le d k (by omega)

/-- Sharp characterization of when a single vertex distance-$k$ dominates $T_d$:
$\gamma_k(T_d) = 1 \iff \lfloor (2d + 2)/3 \rfloor \le k$. -/
theorem distDomNum_triangularGridGraph_eq_one_iff (d k : ℕ) :
    (triangularGridGraph d).distDomNum k = 1 ↔ (2 * d + 2) / 3 ≤ k := by
  constructor
  · intro h1
    obtain ⟨S, hS, hcard⟩ :=
      (triangularGridGraph d).exists_isDistDominatingSet_card_eq_distDomNum k
    rw [h1] at hcard
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
    have hecc : (triangularGridGraph d).eccent u ≤ k := by
      rw [SimpleGraph.eccent_le_iff]
      intro v
      obtain ⟨w, hw, hvw⟩ := hS v
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      subst hw
      rwa [SimpleGraph.edist_comm]
    have hrad : (((2 * d + 2) / 3 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
      rw [← radius_triangularGridGraph d]
      exact SimpleGraph.radius_le_eccent.trans hecc
    exact Nat.cast_le.mp hrad
  · exact distDomNum_triangularGridGraph_eq_one_of_le d k

end Papers.arxiv_2605_30655
