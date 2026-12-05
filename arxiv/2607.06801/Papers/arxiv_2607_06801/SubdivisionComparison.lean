module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Boissonnat, Hana Dal Poz
   Kourimska, Arijit Ghosh, Mathijs Wintraecken, "Simplicial subdivision of simplices of
   arbitrary dimension in spaces of constant curvature with bounded quality", arXiv:2607.06801
   (v1), https://arxiv.org/abs/2607.06801v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06801.ConstantCurvatureSubdivision
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison with Brunck's Iterative Subdivision, Prescribed Mesh Size, and Klein–Beltrami Model

This module formalizes Section 4 (`sec:Comp`, lines 536–579) and Section 5 (`sec:final_remarks`,
lines 581–595) of Boissonnat, Dal Poz Kourimska, Ghosh, and Wintraecken (arXiv:2607.06801v1):

* Simplex count $(2^m)^d$ and exponential projection count $\sum_{j=0}^{m-1} (2^d)^j$ of $m$
  iterations of Brunck's scheme extended to dimension $d$.
* Non-equidistance of radial projections of equal-step chord subdivisions on $\mathbb{S}_1^1$ and
  consequent strict divergence between $m = 2$ iterations of Brunck's scheme and a single-shot
  factor-$k = 4$ Freudenthal subdivision (`mainArXiv.tex:569–570`).
* Direct selection of the subdivision factor $k$ to achieve any prescribed mesh size
  $\varepsilon > 0$ from the explicit edge-length upper bounds (`mainArXiv.tex:576`).
* The Klein–Beltrami ball model $B_{\mathrm{KB}}(d, \kappa) \subset \mathbb{R}^d$ and its global
  bijection with $\mathbb{H}_\kappa^d$ without circumradius restrictions (`mainArXiv.tex:586–595`).

## Main declarations

* `brunckSubdivisionSimplexCount`, `brunckProjectionCount`, `one_lt_brunckProjectionCount`:
  combinatorial simplex and projection counts for $m$ iterations of Brunck's scheme.
* `chord_equal_subdivision_unequal_spherical_arcs`, `brunck_iter2_ne_freudenthal_k4`: proof that
  equal chord subdivision on $\mathbb{S}_1^1$ produces unequal spherical arc lengths and that
  $m = 2$ Brunck iteration differs from $k = 4$ single-shot radial Freudenthal projection.
* `prescribedSubdivisionFactor`,
  `prescribedSubdivisionFactor_longestEdgeUpper_le_pos_curv`,
  `prescribedSubdivisionFactor_longestEdgeUpper_le_neg_curv`: prescribed-mesh-size subdivision
  factor guarantee.
* `kleinBeltramiBall`, `kleinBeltramiProj`, `kleinBeltramiInv`, `bijOn_kleinBeltramiProj`: global
  Klein–Beltrami bijection on $\mathbb{H}_\kappa^d$ ($\kappa < 0$).

## Source correspondence

* `mainArXiv.tex`, Section 4 ("Comparison of Subdivision Methods", lines 536–579) and Section 5
  ("Final Remarks", lines 581–595).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators
open Set

namespace Papers.arxiv_2607_06801

/-! ### 1. Simplex and Projection Counts of Brunck's Iterative Scheme (Section 4) -/

/-- Number of subsimplices produced after $m$ iterations of Brunck's scheme in dimension $d$,
where each iteration subdivides every current simplex into $2^d$ subsimplices (`mainArXiv.tex:569`).
-/
def brunckSubdivisionSimplexCount (d m : ℕ) : ℕ :=
  (2 ^ m) ^ d

theorem brunckSubdivisionSimplexCount_def (d m : ℕ) :
    brunckSubdivisionSimplexCount d m = (2 ^ m) ^ d := by rfl

@[simp]
theorem brunckSubdivisionSimplexCount_zero (d : ℕ) :
    brunckSubdivisionSimplexCount d 0 = 1 := by
  simp [brunckSubdivisionSimplexCount]

theorem brunckSubdivisionSimplexCount_succ (d m : ℕ) :
    brunckSubdivisionSimplexCount d (m + 1) = 2 ^ d * brunckSubdivisionSimplexCount d m := by
  simp only [brunckSubdivisionSimplexCount, pow_succ', mul_pow]

theorem brunckSubdivisionSimplexCount_eq_iterated (d m : ℕ) :
    brunckSubdivisionSimplexCount d m = (2 ^ d) ^ m := by
  simp only [brunckSubdivisionSimplexCount, ← pow_mul, mul_comm]

/-- Number of Euclidean-convex-hull and radial-projection stages executed across $m$ iterations
of Brunck's scheme in dimension $d$: $\sum_{j=0}^{m-1} (2^d)^j$ (`mainArXiv.tex:574`). -/
def brunckProjectionCount (d m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (2 ^ d) ^ j

theorem brunckProjectionCount_def (d m : ℕ) :
    brunckProjectionCount d m = ∑ j ∈ Finset.range m, (2 ^ d) ^ j := by rfl

@[simp]
theorem brunckProjectionCount_zero (d : ℕ) :
    brunckProjectionCount d 0 = 0 := by
  simp [brunckProjectionCount]

@[simp]
theorem brunckProjectionCount_one (d : ℕ) :
    brunckProjectionCount d 1 = 1 := by
  simp [brunckProjectionCount]

theorem brunckProjectionCount_succ (d m : ℕ) :
    brunckProjectionCount d (m + 1) = brunckProjectionCount d m + (2 ^ d) ^ m := by
  simp [brunckProjectionCount, Finset.sum_range_succ]

/-- For $d \ge 1$ and $m \ge 2$, Brunck's iterative scheme performs strictly more than $1$ radial
projection (growing exponentially with $m$), whereas single-shot Freudenthal projection applies
radial projection only once (`mainArXiv.tex:571–574`). -/
theorem one_lt_brunckProjectionCount {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    1 < brunckProjectionCount d m := by
  have h1 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have h2 : 1 + 2 ^ d ≤ brunckProjectionCount d 2 := by
    simp [brunckProjectionCount, Finset.sum_range_succ]
  have hmono : brunckProjectionCount d 2 ≤ brunckProjectionCount d m := by
    rw [brunckProjectionCount_def, brunckProjectionCount_def]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hm)
  omega

/-! ### 2. Non-Equidistance of Chord Subdivision & Brunck vs. Freudenthal Divergence -/

/-- Equal-step subdivision point $p_j = -R + \frac{2R}{k} j \in \mathbb{R}^1$ along a symmetric
chord $[-R, R]$ of length $2R$. -/
noncomputable def chordSubdivisionPoint1D (R : ℝ) (k j : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-R + (2 * R / (k : ℝ)) * (j : ℝ)]

/-- **Section 4 observation (`mainArXiv.tex:569–570`)**: subdividing a chord of $\mathbb{S}_1^1$
(at $R = \frac{1}{2}$, $h = \frac{\sqrt{3}}{2}$) into $k = 4$ equal Euclidean pieces and
projecting radially onto $\mathbb{S}_1^1$ yields circular arcs of strictly unequal length: the
outer arc $\rho([p_0, p_1])$ is strictly shorter than the inner arc $\rho([p_1, p_2])$. -/
theorem chord_equal_subdivision_unequal_spherical_arcs :
    let h := capHeight 1 (Real.pi / 6)
    let p0 := chordSubdivisionPoint1D (1 / 2) 4 0
    let p1 := chordSubdivisionPoint1D (1 / 2) 4 1
    let p2 := chordSubdivisionPoint1D (1 / 2) 4 2
    ‖p1 - p0‖ = ‖p2 - p1‖ ∧
    sphereGeodesicDist 1 (radialProj 1 h p0) (radialProj 1 h p1) <
      sphereGeodesicDist 1 (radialProj 1 h p1) (radialProj 1 h p2) := by
  dsimp only
  set h := capHeight 1 (Real.pi / 6)
  set p0 := chordSubdivisionPoint1D (1 / 2) 4 0
  set p1 := chordSubdivisionPoint1D (1 / 2) 4 1
  set p2 := chordSubdivisionPoint1D (1 / 2) 4 2
  have hh_eq : h = Real.sqrt 3 / 2 := by
    rw [show h = capHeight 1 (Real.pi / 6) from rfl, capHeight_of_pos zero_lt_one]
    simp [Real.cos_pi_div_six]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0_val : p0 0 = -1 / 2 := by
    simp only [p0, chordSubdivisionPoint1D, Nat.cast_zero, mul_zero, add_zero,
      Matrix.cons_val_zero]; norm_num
  have h1_val : p1 0 = -1 / 4 := by
    simp only [p1, chordSubdivisionPoint1D, Nat.cast_one, mul_one, Matrix.cons_val_zero]; norm_num
  have h2_val : p2 0 = 0 := by
    simp only [p2, chordSubdivisionPoint1D, Nat.cast_ofNat, Matrix.cons_val_zero]; norm_num
  have heq_chord : ‖p1 - p0‖ = ‖p2 - p1‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, h0_val, h1_val, h2_val, Real.norm_eq_abs, sq_abs]
    norm_num
  have hp0_norm : ‖p0‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sq_sqrt (by positivity)]
    simp only [h0_val, Real.norm_eq_abs, sq_abs]; norm_num
  have hp1_norm : ‖p1‖ ^ 2 = 1 / 16 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sq_sqrt (by positivity)]
    simp only [h1_val, Real.norm_eq_abs, sq_abs]; norm_num
  have hp2_norm : ‖p2‖ ^ 2 = 0 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sq_sqrt (by positivity)]
    simp only [h2_val, Real.norm_eq_abs, sq_abs]; norm_num
  have hs0 : radialScaleSq 1 h p0 = 1 := by
    rw [radialScaleSq_of_pos zero_lt_one, hp0_norm, hh_eq]; nlinarith
  have hs1 : radialScaleSq 1 h p1 = 13 / 16 := by
    rw [radialScaleSq_of_pos zero_lt_one, hp1_norm, hh_eq]; nlinarith
  have hs2 : radialScaleSq 1 h p2 = 3 / 4 := by
    rw [radialScaleSq_of_pos zero_lt_one, hp2_norm, hh_eq]; nlinarith
  have hip01 : ⟪p0, p1⟫_ℝ = 1 / 8 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_one, star_trivial, h0_val, h1_val]; norm_num
  have hip12 : ⟪p1, p2⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_one, star_trivial, h1_val, h2_val]; norm_num
  have hinner01 : ambientEuclideanInner (radialProj 1 h p0) (radialProj 1 h p1) =
      7 / (2 * Real.sqrt 13) := by
    rw [radialProj_def, radialProj_def, ambientEuclideanInner_def, hs0, hs1, hh_eq]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hip01, one_mul, Real.sqrt_one, div_one]
    have hsqrt13 : Real.sqrt (13 / 16) = Real.sqrt 13 / 4 := by
      rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt13]
    have h13_ne : Real.sqrt 13 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    calc (1 / (Real.sqrt 13 / 4)) * (1 / 8) +
            (Real.sqrt 3 / 2) * ((1 / (Real.sqrt 13 / 4)) * (Real.sqrt 3 / 2))
        = (4 / Real.sqrt 13) * (1 / 8 + Real.sqrt 3 ^ 2 / 4) := by field_simp [h13_ne]; ring
      _ = (4 / Real.sqrt 13) * (7 / 8) := by rw [h3]; ring
      _ = 7 / (2 * Real.sqrt 13) := by field_simp [h13_ne]; ring
  have hinner12 : ambientEuclideanInner (radialProj 1 h p1) (radialProj 1 h p2) =
      (2 * Real.sqrt 3) / Real.sqrt 13 := by
    rw [radialProj_def, radialProj_def, ambientEuclideanInner_def, hs1, hs2, hh_eq]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hip12, one_mul]
    have hsqrt13 : Real.sqrt (13 / 16) = Real.sqrt 13 / 4 := by
      rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hsqrt3 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt13, hsqrt3]
    have h13_ne : Real.sqrt 13 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    calc (1 / (Real.sqrt 3 / 2)) * ((1 / (Real.sqrt 13 / 4)) * 0) +
            (1 / (Real.sqrt 13 / 4)) * (Real.sqrt 3 / 2) *
              ((1 / (Real.sqrt 3 / 2)) * (Real.sqrt 3 / 2))
        = (4 / Real.sqrt 13) * (Real.sqrt 3 / 2) := by field_simp [h13_ne, h3_ne]; ring
      _ = (2 * Real.sqrt 3) / Real.sqrt 13 := by field_simp [h13_ne]; ring
  have h13_pos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hinner_lt : ambientEuclideanInner (radialProj 1 h p1) (radialProj 1 h p2) <
      ambientEuclideanInner (radialProj 1 h p0) (radialProj 1 h p1) := by
    rw [hinner01, hinner12]
    have h4sqrt3_lt_7 : 4 * Real.sqrt 3 < 7 := by
      have hsq : (4 * Real.sqrt 3) ^ 2 < (7 : ℝ) ^ 2 := by
        calc (4 * Real.sqrt 3) ^ 2 = 16 * Real.sqrt 3 ^ 2 := by ring
          _ = 48 := by rw [h3]; norm_num
          _ < 49 := by norm_num
          _ = (7 : ℝ) ^ 2 := by norm_num
      have h1 := Real.sqrt_lt_sqrt (by positivity) hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    rw [div_lt_div_iff₀ h13_pos (by positivity)]
    nlinarith
  have h_le1 : ambientEuclideanInner (radialProj 1 h p0) (radialProj 1 h p1) ≤ 1 := by
    rw [hinner01, div_le_one (by positivity)]
    have h7_le : 7 ≤ 2 * Real.sqrt 13 := by
      have hsq : (7 : ℝ) ^ 2 ≤ (2 * Real.sqrt 13) ^ 2 := by
        calc (7 : ℝ) ^ 2 = 49 := by norm_num
          _ ≤ 52 := by norm_num
          _ = 4 * Real.sqrt 13 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
          _ = (2 * Real.sqrt 13) ^ 2 := by ring
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact h7_le
  have h_ge_neg1 : -1 ≤ ambientEuclideanInner (radialProj 1 h p1) (radialProj 1 h p2) := by
    rw [hinner12]
    have : 0 ≤ (2 * Real.sqrt 3) / Real.sqrt 13 := by positivity
    linarith
  refine ⟨heq_chord, ?_⟩
  rw [sphereGeodesicDist_def, sphereGeodesicDist_def]
  simp only [Real.sqrt_one, div_one, one_mul]
  exact Real.arccos_lt_arccos h_ge_neg1 hinner_lt h_le1

/-- **Section 4 divergence (`mainArXiv.tex:569–570`)**: after $m = 2$ iterations of Brunck's
bisection-and-projection scheme on the spherical arc $[\rho(p_0), \rho(p_4)] \subset
\mathbb{S}_1^1$, the first interior subdivision vertex
$$w_{\mathrm{Brunck}} = \frac{\frac{1}{2}(\rho(p_0) + \rho(p_2))}
  {\left\|\frac{1}{2}(\rho(p_0) + \rho(p_2))\right\|}$$
differs strictly from the corresponding vertex $\rho(p_1)$ of the single-shot $k = 4$ Freudenthal
subdivision. -/
theorem brunck_iter2_ne_freudenthal_k4 :
    let h := capHeight 1 (Real.pi / 6)
    let p0 := chordSubdivisionPoint1D (1 / 2) 4 0
    let p1 := chordSubdivisionPoint1D (1 / 2) 4 1
    let p2 := chordSubdivisionPoint1D (1 / 2) 4 2
    let mid02 := (1 / 2 : ℝ) • (radialProj 1 h p0 + radialProj 1 h p2)
    let wBrunck := (1 / ‖mid02‖) • mid02
    wBrunck ≠ radialProj 1 h p1 := by
  dsimp only
  set h := capHeight 1 (Real.pi / 6)
  set p0 := chordSubdivisionPoint1D (1 / 2) 4 0
  set p1 := chordSubdivisionPoint1D (1 / 2) 4 1
  set p2 := chordSubdivisionPoint1D (1 / 2) 4 2
  let mid02 := (1 / 2 : ℝ) • (radialProj 1 h p0 + radialProj 1 h p2)
  let wBrunck := (1 / ‖mid02‖) • mid02
  have hh_eq : h = Real.sqrt 3 / 2 := by
    rw [show h = capHeight 1 (Real.pi / 6) from rfl, capHeight_of_pos zero_lt_one]
    simp [Real.cos_pi_div_six]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0_val : p0 0 = -1 / 2 := by
    simp only [p0, chordSubdivisionPoint1D, Nat.cast_zero, mul_zero, add_zero,
      Matrix.cons_val_zero]; norm_num
  have h1_val : p1 0 = -1 / 4 := by
    simp only [p1, chordSubdivisionPoint1D, Nat.cast_one, mul_one, Matrix.cons_val_zero]; norm_num
  have h2_val : p2 0 = 0 := by
    simp only [p2, chordSubdivisionPoint1D, Nat.cast_ofNat, Matrix.cons_val_zero]; norm_num
  have hs0 : radialScaleSq 1 h p0 = 1 := by
    rw [radialScaleSq_of_pos zero_lt_one, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.sq_sqrt (by positivity), hh_eq]
    simp only [h0_val, Real.norm_eq_abs, sq_abs]; nlinarith
  have hs1 : radialScaleSq 1 h p1 = 13 / 16 := by
    rw [radialScaleSq_of_pos zero_lt_one, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.sq_sqrt (by positivity), hh_eq]
    simp only [h1_val, Real.norm_eq_abs, sq_abs]; nlinarith
  have hs2 : radialScaleSq 1 h p2 = 3 / 4 := by
    rw [radialScaleSq_of_pos zero_lt_one, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.sq_sqrt (by positivity), hh_eq]
    simp only [h2_val, Real.norm_eq_abs, sq_abs]; nlinarith
  have hsqrt13 : Real.sqrt (13 / 16) = Real.sqrt 13 / 4 := by
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt3 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h13_ne : Real.sqrt 13 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hrp1_1 : (radialProj 1 h p1).1 0 = -1 / Real.sqrt 13 := by
    rw [radialProj_def, hs1]
    simp only [Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, one_mul, hsqrt13, h1_val]
    field_simp [h13_ne]
  have hrp1_2 : (radialProj 1 h p1).2 = (2 * Real.sqrt 3) / Real.sqrt 13 := by
    rw [radialProj_def, hs1, hh_eq]
    simp only [Prod.smul_snd, smul_eq_mul, one_mul, hsqrt13]
    field_simp [h13_ne]; ring
  have hrp0_1 : (radialProj 1 h p0).1 0 = -1 / 2 := by
    rw [radialProj_def, hs0]
    simp only [Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, one_mul, Real.sqrt_one, div_one,
      h0_val]
  have hrp0_2 : (radialProj 1 h p0).2 = Real.sqrt 3 / 2 := by
    rw [radialProj_def, hs0, hh_eq]
    simp only [Prod.smul_snd, smul_eq_mul, one_mul, Real.sqrt_one, div_one]
  have hrp2_1 : (radialProj 1 h p2).1 0 = 0 := by
    rw [radialProj_def]
    simp only [Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, h2_val, mul_zero]
  have hrp2_2 : (radialProj 1 h p2).2 = 1 := by
    rw [radialProj_def, hs2, hh_eq]
    simp only [Prod.smul_snd, smul_eq_mul, one_mul, hsqrt3]
    field_simp [h3_ne]
  have hmid_1 : mid02.1 0 = -1 / 4 := by
    dsimp [mid02]; simp only [hrp0_1, hrp2_1]; norm_num
  have hmid_2 : mid02.2 = (Real.sqrt 3 + 2) / 4 := by
    dsimp [mid02]; simp only [hrp0_2, hrp2_2]; ring
  intro heq
  have heq1 : (1 / ‖mid02‖) * mid02.1 0 = (radialProj 1 h p1).1 0 :=
    congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 1) × ℝ ↦ v.1.ofLp) heq) 0
  have heq2 : (1 / ‖mid02‖) * mid02.2 = (radialProj 1 h p1).2 := congrArg Prod.snd heq
  rw [hmid_1, hrp1_1] at heq1
  rw [hmid_2, hrp1_2] at heq2
  have hc : 1 / ‖mid02‖ = 4 / Real.sqrt 13 := by
    calc 1 / ‖mid02‖ = -4 * (1 / ‖mid02‖ * (-1 / 4)) := by ring
      _ = -4 * (-1 / Real.sqrt 13) := by rw [heq1]
      _ = 4 / Real.sqrt 13 := by ring
  rw [hc] at heq2
  have hcross : (4 / Real.sqrt 13) * ((Real.sqrt 3 + 2) / 4) * Real.sqrt 13 =
      ((2 * Real.sqrt 3) / Real.sqrt 13) * Real.sqrt 13 := congrArg (· * Real.sqrt 13) heq2
  field_simp [h13_ne] at hcross
  have hsqrt3_eq_2 : Real.sqrt 3 = 2 := by linarith
  have h3_eq_4 : Real.sqrt 3 ^ 2 = 2 ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt3_eq_2
  nlinarith

/-! ### 3. Direct Subdivision Factor Selection for Prescribed Mesh Size (Section 4) -/

/-- Explicit integer subdivision factor $k = \lfloor C / \varepsilon \rfloor + 1 \ge 1$ guaranteeing
subsimplex edge lengths at most $\varepsilon > 0$ (`mainArXiv.tex:576`). -/
noncomputable def prescribedSubdivisionFactor (C ε : ℝ) : ℕ :=
  Nat.floor (C / ε) + 1

theorem prescribedSubdivisionFactor_pos (C ε : ℝ) :
    0 < prescribedSubdivisionFactor C ε :=
  Nat.succ_pos _

theorem div_prescribedSubdivisionFactor_le {C ε : ℝ} (hε : 0 < ε) :
    (prescribedSubdivisionFactor C ε : ℝ)⁻¹ * C ≤ ε := by
  have hk_gt : C / ε < (prescribedSubdivisionFactor C ε : ℝ) := by
    simp only [prescribedSubdivisionFactor, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (C / ε)
  have hk_pos : (0 : ℝ) < prescribedSubdivisionFactor C ε :=
    Nat.cast_pos.mpr (prescribedSubdivisionFactor_pos C ε)
  rw [div_lt_iff₀ hε] at hk_gt
  calc (prescribedSubdivisionFactor C ε : ℝ)⁻¹ * C
      ≤ (prescribedSubdivisionFactor C ε : ℝ)⁻¹ * ((prescribedSubdivisionFactor C ε : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left (le_of_lt hk_gt) (by positivity)
    _ = ε := by field_simp [ne_of_gt hk_pos]

/-- **Prescribed mesh size in positive curvature (`mainArXiv.tex:576`)**: for any target edge bound
$\varepsilon > 0$, choosing $k = \mathrm{prescribedSubdivisionFactor}(C, \varepsilon)$ yields
$\mathrm{length}(e_T) \le \varepsilon$ for every subsimplex $T$ in the subdivision. -/
theorem prescribedSubdivisionFactor_longestEdgeUpper_le_pos_curv {d : ℕ} {κ r ε : ℝ}
    (hκ : 0 < κ) (hr0 : 0 ≤ r) (hr : r < Real.pi / (2 * Real.sqrt κ)) (hε : 0 < ε)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hbd : ∀ i : Fin (d + 1), ‖Δ.points i‖ ^ 2 + (capHeight κ r) ^ 2 = 1 / κ)
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hDiag : ‖M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points (Fin.last d))‖ =
      longestEdgeLength Δ) :
    let C := ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
      ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
      (Real.sqrt 2 / (Real.sqrt κ * capHeight κ r)) *
      curvedVertexLongestEdge κ (capHeight κ r) Δ
    let k := prescribedSubdivisionFactor C ε
    ∀ (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)),
      (euclideanSubdivisionSimplex (Δ.points 0) M k
        (prescribedSubdivisionFactor_pos C ε) z τ).closedInterior ⊆ Δ.closedInterior →
      curvedSubSimplexLongestEdgeUpper κ (capHeight κ r)
        (euclideanSubdivisionSimplex (Δ.points 0) M k
          (prescribedSubdivisionFactor_pos C ε) z τ) ≤ ε := by
  dsimp only
  set C := ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
    ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
    (Real.sqrt 2 / (Real.sqrt κ * capHeight κ r)) *
    curvedVertexLongestEdge κ (capHeight κ r) Δ
  set k := prescribedSubdivisionFactor C ε
  have hh : 0 < capHeight κ r := (capHeight_pos_of_pos_curv hκ hr0 hr).1
  have hedge_nonneg : 0 ≤ curvedVertexLongestEdge κ (capHeight κ r) Δ := by
    rw [curvedVertexLongestEdge_def]
    exact le_trans (by rw [curvedGeodesicDist_of_pos hκ]; exact sphereGeodesicDist_nonneg hκ _ _)
      (Finset.le_sup' (f := fun ij : Fin (d + 1) × Fin (d + 1) ↦
        curvedGeodesicDist κ (radialProj κ (capHeight κ r) (Δ.points ij.1))
          (radialProj κ (capHeight κ r) (Δ.points ij.2))) (Finset.mem_univ (0, 0)))
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  intro z τ hsub
  have h1 := curvedSubSimplexLongestEdgeUpper_le_pos_curv hκ hr0 hr Δ hbd M hDiag
    k (prescribedSubdivisionFactor_pos C ε) z τ hsub
  have h2 : (k : ℝ)⁻¹ *
      ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
      ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
      (Real.sqrt 2 / (Real.sqrt κ * capHeight κ r)) *
      curvedVertexLongestEdge κ (capHeight κ r) Δ = (k : ℝ)⁻¹ * C := by
    dsimp [C]; ring
  rw [h2] at h1
  exact h1.trans (div_prescribedSubdivisionFactor_le hε)

/-- **Prescribed mesh size in negative curvature (`mainArXiv.tex:576`)**: for any target edge bound
$\varepsilon > 0$, choosing $k = \mathrm{prescribedSubdivisionFactor}(C, \varepsilon)$ yields
$\mathrm{length}(e_T) \le \varepsilon$ for every subsimplex $T$ in the subdivision. -/
theorem prescribedSubdivisionFactor_longestEdgeUpper_le_neg_curv {d : ℕ} {κ r ε : ℝ}
    (hκ : κ < 0) (hr0 : 0 ≤ r) (hε : 0 < ε)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hbd : ∀ i : Fin (d + 1), ‖Δ.points i‖ ^ 2 - (capHeight κ r) ^ 2 = 1 / κ)
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hDiag : ‖M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points (Fin.last d))‖ =
      longestEdgeLength Δ) :
    let C := ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
      ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
      (Real.sqrt |κ| * capHeight κ r) ^ 2 *
      curvedVertexLongestEdge κ (capHeight κ r) Δ
    let k := prescribedSubdivisionFactor C ε
    ∀ (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)),
      (euclideanSubdivisionSimplex (Δ.points 0) M k
        (prescribedSubdivisionFactor_pos C ε) z τ).closedInterior ⊆ Δ.closedInterior →
      curvedSubSimplexLongestEdgeUpper κ (capHeight κ r)
        (euclideanSubdivisionSimplex (Δ.points 0) M k
          (prescribedSubdivisionFactor_pos C ε) z τ) ≤ ε := by
  dsimp only
  set C := ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
    ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
    (Real.sqrt |κ| * capHeight κ r) ^ 2 *
    curvedVertexLongestEdge κ (capHeight κ r) Δ
  set k := prescribedSubdivisionFactor C ε
  have hedge_nonneg : 0 ≤ curvedVertexLongestEdge κ (capHeight κ r) Δ := by
    rw [curvedVertexLongestEdge_def]
    refine le_trans ?_
      (Finset.le_sup' (f := fun ij : Fin (d + 1) × Fin (d + 1) ↦
        curvedGeodesicDist κ (radialProj κ (capHeight κ r) (Δ.points ij.1))
          (radialProj κ (capHeight κ r) (Δ.points ij.2))) (Finset.mem_univ (0, 0)))
    rw [curvedGeodesicDist_of_neg hκ]
    refine hyperboloidGeodesicDist_nonneg κ ?_
    have h0_bd : κ * radialScaleSq κ (capHeight κ r) (Δ.points 0) = 1 := by
      rw [radialScaleSq_of_neg hκ, hbd 0]
      exact mul_one_div_cancel (ne_of_lt hκ)
    rw [radialProj_eq_self_of_mem_boundary h0_bd, minkowskiInner_self, hbd 0, abs_of_neg hκ]
    have h1 : (-κ) * -(1 / κ) = 1 := by field_simp [ne_of_lt hκ]
    linarith
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  intro z τ hsub
  have h1 := curvedSubSimplexLongestEdgeUpper_le_neg_curv hκ hr0 Δ hbd M hDiag
    k (prescribedSubdivisionFactor_pos C ε) z τ hsub
  have h2 : (k : ℝ)⁻¹ *
      ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
      ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
      (Real.sqrt |κ| * capHeight κ r) ^ 2 *
      curvedVertexLongestEdge κ (capHeight κ r) Δ = (k : ℝ)⁻¹ * C := by
    dsimp [C]; ring
  rw [h2] at h1
  exact h1.trans (div_prescribedSubdivisionFactor_le hε)

/-! ### 4. Klein–Beltrami Ball Model for Arbitrary Negative-Curvature Simplices (Section 5) -/

/-- The open Klein–Beltrami ball model $B_{\mathrm{KB}}(d, \kappa) = \{u \in \mathbb{R}^d \mid
\|u\|^2 < 1 / |\kappa|\}$ for curvature $\kappa < 0$ (`mainArXiv.tex:586–595`). -/
def kleinBeltramiBall (d : ℕ) (κ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ‖u‖ ^ 2 < 1 / |κ|}

theorem mem_kleinBeltramiBall_iff {d : ℕ} {κ : ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ kleinBeltramiBall d κ ↔ ‖u‖ ^ 2 < 1 / |κ| := Iff.rfl

/-- Central projection from the upper-sheet hyperboloid $\mathbb{H}_\kappa^d$ ($\kappa < 0$) onto
the horizontal Klein–Beltrami disc at height $1 / \sqrt{|\kappa|}$, mapping $(p, x_{d+1})$ to
$\frac{1}{\sqrt{|\kappa|} x_{d+1}} p$ (`mainArXiv.tex:590`). -/
noncomputable def kleinBeltramiProj {d : ℕ} (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (Real.sqrt |κ| * x.2)) • x.1

/-- Inverse Klein–Beltrami parameterization mapping $u \in B_{\mathrm{KB}}(d, \kappa)$ onto the
entire upper-sheet hyperboloid $\mathbb{H}_\kappa^d$ without any circumradius restriction. -/
noncomputable def kleinBeltramiInv {d : ℕ} (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) × ℝ :=
  (1 / Real.sqrt (1 - |κ| * ‖u‖ ^ 2)) • (u, 1 / Real.sqrt |κ|)

/-- **Section 5 global bijection (`mainArXiv.tex:588–593`)**: for every $\kappa < 0$ and dimension
$d$, `kleinBeltramiProj κ` is a bijection from the entire hyperboloid $\mathbb{H}_\kappa^d$ onto
$B_{\mathrm{KB}}(d, \kappa)$ with inverse `kleinBeltramiInv κ`, requiring no finite circumradius
bound (unlike horizontal radial projection onto $\Pi_h$). -/
theorem bijOn_kleinBeltramiProj {d : ℕ} {κ : ℝ} (hκ : κ < 0) :
    Set.BijOn (kleinBeltramiProj κ) (hyperboloidModel d κ) (kleinBeltramiBall d κ) := by
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hsqrtκ : 0 < Real.sqrt |κ| := Real.sqrt_pos.mpr hκpos
  have hsqrtκ_ne : Real.sqrt |κ| ≠ 0 := ne_of_gt hsqrtκ
  have hκ_eq : 1 / κ = -(1 / |κ|) := by
    rw [abs_of_neg hκ]; field_simp [ne_of_lt hκ]
  have hκ_cancel : (1 / |κ|) * |κ| = 1 := one_div_mul_cancel (ne_of_gt hκpos)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [mem_hyperboloidModel_iff] at hx
    have hx2_pos : 0 < x.2 := hx.2
    rw [mem_kleinBeltramiBall_iff, kleinBeltramiProj, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow, mul_pow,
      Real.sq_sqrt (le_of_lt hκpos)]
    have hx_eq : ‖x.1‖ ^ 2 = x.2 ^ 2 - 1 / |κ| := by linarith [hx.1, hκ_eq]
    rw [hx_eq, one_div_mul_eq_div]
    have hden_pos : 0 < |κ| * x.2 ^ 2 := by positivity
    rw [div_lt_div_iff₀ hden_pos hκpos]
    have hexp : (x.2 ^ 2 - 1 / |κ|) * |κ| = 1 * (|κ| * x.2 ^ 2) - 1 := by
      calc (x.2 ^ 2 - 1 / |κ|) * |κ| = |κ| * x.2 ^ 2 - (1 / |κ|) * |κ| := by ring
        _ = 1 * (|κ| * x.2 ^ 2) - 1 := by rw [hκ_cancel]; ring
    linarith
  · intro x hx y hy hxy
    rw [mem_hyperboloidModel_iff] at hx hy
    have hx2_pos : 0 < x.2 := hx.2
    have hy2_pos : 0 < y.2 := hy.2
    have hx_eq : ‖x.1‖ ^ 2 = x.2 ^ 2 - 1 / |κ| := by linarith [hx.1, hκ_eq]
    have hy_eq : ‖y.1‖ ^ 2 = y.2 ^ 2 - 1 / |κ| := by linarith [hy.1, hκ_eq]
    have hnorm_sq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) hxy
    dsimp [kleinBeltramiProj] at hnorm_sq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, div_pow, div_pow, one_pow,
      mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hκpos), hx_eq, hy_eq,
      one_div_mul_eq_div, one_div_mul_eq_div] at hnorm_sq
    have h1 : (x.2 ^ 2 - 1 / |κ|) * (|κ| * y.2 ^ 2) = (y.2 ^ 2 - 1 / |κ|) * (|κ| * x.2 ^ 2) := by
      have hd1 : |κ| * x.2 ^ 2 ≠ 0 := by positivity
      have hd2 : |κ| * y.2 ^ 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hd2] at hnorm_sq
      linarith
    have h1' : |κ| * x.2 ^ 2 * y.2 ^ 2 - y.2 ^ 2 = |κ| * x.2 ^ 2 * y.2 ^ 2 - x.2 ^ 2 := by
      calc |κ| * x.2 ^ 2 * y.2 ^ 2 - y.2 ^ 2
          = |κ| * x.2 ^ 2 * y.2 ^ 2 - ((1 / |κ|) * |κ|) * y.2 ^ 2 := by rw [hκ_cancel]; ring
        _ = (x.2 ^ 2 - 1 / |κ|) * (|κ| * y.2 ^ 2) := by ring
        _ = (y.2 ^ 2 - 1 / |κ|) * (|κ| * x.2 ^ 2) := h1
        _ = |κ| * x.2 ^ 2 * y.2 ^ 2 - ((1 / |κ|) * |κ|) * x.2 ^ 2 := by ring
        _ = |κ| * x.2 ^ 2 * y.2 ^ 2 - x.2 ^ 2 := by rw [hκ_cancel]; ring
    have hx2_sq_eq : x.2 ^ 2 = y.2 ^ 2 := by linarith
    have hx2_eq_y2 : x.2 = y.2 := by nlinarith
    have hx1_eq_y1 : x.1 = y.1 := by
      have hscale_ne : (1 / (Real.sqrt |κ| * x.2)) ≠ 0 := by positivity
      have hxy' : (1 / (Real.sqrt |κ| * x.2)) • x.1 = (1 / (Real.sqrt |κ| * x.2)) • y.1 := by
        simpa [kleinBeltramiProj, hx2_eq_y2] using hxy
      exact smul_right_injective _ hscale_ne hxy'
    exact Prod.ext hx1_eq_y1 hx2_eq_y2
  · intro u hu
    rw [mem_kleinBeltramiBall_iff] at hu
    have h1u_pos : 0 < 1 - |κ| * ‖u‖ ^ 2 := by
      have h1 : |κ| * ‖u‖ ^ 2 < 1 := by
        calc |κ| * ‖u‖ ^ 2 < |κ| * (1 / |κ|) := mul_lt_mul_of_pos_left hu hκpos
          _ = 1 := mul_one_div_cancel (ne_of_gt hκpos)
      linarith
    have hsqrt_u_pos : 0 < Real.sqrt (1 - |κ| * ‖u‖ ^ 2) := Real.sqrt_pos.mpr h1u_pos
    have hsqrt_u_ne : Real.sqrt (1 - |κ| * ‖u‖ ^ 2) ≠ 0 := ne_of_gt hsqrt_u_pos
    refine ⟨kleinBeltramiInv κ u, ?_, ?_⟩
    · rw [mem_hyperboloidModel_iff]
      dsimp [kleinBeltramiInv]
      simp only [norm_smul, Real.norm_eq_abs, sq_abs,
        mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt h1u_pos),
        Real.sq_sqrt (le_of_lt hκpos)]
      refine ⟨?_, by positivity⟩
      rw [hκ_eq]
      field_simp [ne_of_gt h1u_pos, ne_of_gt hκpos]
      ring
    · dsimp [kleinBeltramiProj, kleinBeltramiInv]
      simp only [smul_smul]
      have hcoeff :
          (1 / (Real.sqrt |κ| * ((1 / Real.sqrt (1 - |κ| * ‖u‖ ^ 2)) * (1 / Real.sqrt |κ|)))) *
            (1 / Real.sqrt (1 - |κ| * ‖u‖ ^ 2)) = 1 := by
        field_simp [hsqrtκ_ne, hsqrt_u_ne]
      rw [hcoeff, one_smul]

end Papers.arxiv_2607_06801
