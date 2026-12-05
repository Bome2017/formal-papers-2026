module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, Auguste H. Gezalyan, David
   M. Mount, "Classifiers in High Dimensional Hilbert Metrics", arXiv:2601.13410,
   https://arxiv.org/abs/2601.13410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13410.Defs
public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import TauCeti.Data.Matrix.BirkhoffContraction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Birkhoff's Formulation, Metric Properties, and Polytopal Metric Balls

Formalizes Section 2.2 (`prop:birkhoff`, `lem:fball`, `lem:hball`) and Section 3.3
(`sec:constr_ball`, `rem:funk-ball`) of Acharya, Gezalyan, and Mount,
*Classifiers in High Dimensional Hilbert Metrics* (`arXiv:2601.13410`).

## Main results

* `Papers.arxiv_2601_13410.PolytopeDomain.funkDist_eq_birkhoff_eval`,
  `Papers.arxiv_2601_13410.PolytopeDomain.funkDist_eq_birkhoff_euclidDist`,
  `Papers.arxiv_2601_13410.PolytopeDomain.revFunkDist_eq_birkhoff_eval`,
  `Papers.arxiv_2601_13410.PolytopeDomain.hilbertDist_eq_birkhoff_eval`,
  `Papers.arxiv_2601_13410.PolytopeDomain.hilbertDist_eq_birkhoff_euclidDist`:
  **Proposition 2.1 (`prop:birkhoff`)**, Birkhoff's formulation of the Funk, reverse-Funk, and
  Hilbert distances.
* `Papers.arxiv_2601_13410.PolytopeDomain.hilbertDist_eq_half_hilbertProjectiveDist`:
  exact identification with `1 / 2 * TauCeti.hilbertProjectiveDist`.
* `Papers.arxiv_2601_13410.PolytopeDomain.funkBall_eq_iInter`,
  `Papers.arxiv_2601_13410.PolytopeDomain.isPolytope_funkBall`:
  **Lemma 2.2 (`lem:fball`)**, Funk balls as polytopes bounded by `m` parallel hyperplanes.
* `Papers.arxiv_2601_13410.PolytopeDomain.mem_hilbertBall_iff`,
  `Papers.arxiv_2601_13410.PolytopeDomain.isPolytope_hilbertBall`:
  **Lemma 2.3 (`lem:hball`)**, Hilbert balls as polytopes bounded by at most `m(m - 1)`
  hyperplanes `S_{j,k}^H` passing through `L_j ∩ L_k`.
* `Papers.arxiv_2601_13410.PolytopeDomain.hilbertBallConstructAlpha_spec`,
  `Papers.arxiv_2601_13410.PolytopeDomain.funkBallOffset_iff_exp_eq`,
  `Papers.arxiv_2601_13410.rem_funk_ball_literal_eq_false`:
  Section 3.3 Hilbert ball construction (Eqs. (11)–(12)) and Remark 3.4 (`rem:funk-ball`,
  including a counterexample to the literal denominator in Eq. (13) and its sharp repair).
-/

public section

namespace Papers.arxiv_2601_13410

open Set Real Finset Cslib.Polyhedra
open scoped RealInnerProductSpace

namespace PolytopeDomain

variable {d m : ℕ}

/-! ### Proposition 2.1 (`prop:birkhoff`): Birkhoff's Formulation -/

/-- **Proposition 2.1 (`prop:birkhoff`, Funk, affine form)**: for `p, q ∈ int(Ω)`,
`d_Ω^F(p, q) = max_{i ∈ [m]} log ((⟪w_i, p⟫ + c_i) / (⟪w_i, q⟫ + c_i))`. -/
theorem funkDist_eq_birkhoff_eval (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) :
    Ω.funkDist p q =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i : Fin m => Real.log ((Ω.planes i).eval p / (Ω.planes i).eval q)) := by
  classical
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hq' := Ω.mem_interior_carrier_iff.mp hq
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  by_cases hpq : p = q
  · subst hpq
    rw [funkDist_self]
    refine le_antisymm ?_ ?_
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hm⟩) ?_
      rw [div_self (hp' ⟨0, hm⟩).ne', Real.log_one]
    · refine Finset.sup'_le hne _ fun i _ => ?_
      rw [div_self (hp' i).ne', Real.log_one]
  · obtain ⟨ht1, _, htle, i₀, hi₀lt, hteq⟩ := Ω.rayExitParam_spec hp hq hpq
    set t := Ω.rayExitParam p q
    have hnorm_pq : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))
    have hnorm_p : ‖p - Ω.rayExitPoint p q‖ = t * ‖q - p‖ := by
      have hsub : p - Ω.rayExitPoint p q = (-t) • (q - p) := by
        rw [rayExitPoint_eq]; simp only [t]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    have hnorm_q : ‖q - Ω.rayExitPoint p q‖ = (t - 1) * ‖q - p‖ := by
      have hsub : q - Ω.rayExitPoint p q = (1 - t) • (q - p) := by
        rw [rayExitPoint_eq]; simp only [t]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    have hratio : ‖p - Ω.rayExitPoint p q‖ / ‖q - Ω.rayExitPoint p q‖ = t / (t - 1) := by
      rw [hnorm_p, hnorm_q, mul_div_mul_right _ _ hnorm_pq.ne']
    have hfunk : Ω.funkDist p q = Real.log (t / (t - 1)) := by
      rw [Ω.funkDist_of_ne hpq, hratio]
    have ht_ratio_i₀ : t / (t - 1) = (Ω.planes i₀).eval p / (Ω.planes i₀).eval q := by
      have hsub : (Ω.planes i₀).eval p - (Ω.planes i₀).eval q ≠ 0 := (sub_pos.mpr hi₀lt).ne'
      have hqi₀ : (Ω.planes i₀).eval q ≠ 0 := (hq' i₀).ne'
      rw [show t = (Ω.planes i₀).eval p / ((Ω.planes i₀).eval p - (Ω.planes i₀).eval q) from hteq]
      field_simp [hsub, hqi₀]
      ring
    rw [hfunk]
    refine le_antisymm ?_ ?_
    · rw [ht_ratio_i₀]
      exact Finset.le_sup' (fun i : Fin m => Real.log ((Ω.planes i).eval p / (Ω.planes i).eval q))
        (Finset.mem_univ i₀)
    · refine Finset.sup'_le hne _ fun i _ => ?_
      refine Real.log_le_log (div_pos (hp' i) (hq' i)) ?_
      by_cases hlt : (Ω.planes i).eval q < (Ω.planes i).eval p
      · have hti : t ≤ (Ω.planes i).eval p / ((Ω.planes i).eval p - (Ω.planes i).eval q) :=
          htle i hlt
        have hsub : 0 < (Ω.planes i).eval p - (Ω.planes i).eval q := sub_pos.mpr hlt
        rw [le_div_iff₀ hsub] at hti
        rw [div_le_div_iff₀ (hq' i) (sub_pos.mpr ht1)]
        nlinarith
      · push Not at hlt
        have hle1 : (Ω.planes i).eval p / (Ω.planes i).eval q ≤ 1 :=
          (div_le_one (hq' i)).mpr hlt
        have hgt1 : 1 ≤ t / (t - 1) := (one_le_div (sub_pos.mpr ht1)).mpr (by linarith)
        exact hle1.trans hgt1

/-- **Proposition 2.1 (`prop:birkhoff`, Funk, Euclidean distance form)**:
`d_Ω^F(p, q) = max_{i ∈ [m]} log (d(p, L_i) / d(q, L_i))`. -/
theorem funkDist_eq_birkhoff_euclidDist (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) :
    Ω.funkDist p q =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i : Fin m => Real.log ((Ω.planes i).euclidDist p / (Ω.planes i).euclidDist q)) := by
  rw [Ω.funkDist_eq_birkhoff_eval hm hp hq]
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hq' := Ω.mem_interior_carrier_iff.mp hq
  congr 1
  funext i
  rw [(Ω.planes i).euclidDist_eq_div_of_nonneg (hp' i).le,
    (Ω.planes i).euclidDist_eq_div_of_nonneg (hq' i).le,
    div_div_div_cancel_right₀ (Ω.planes i).norm_normal_pos.ne']

/-- **Proposition 2.1 (`prop:birkhoff`, Reverse Funk, affine form)**:
`d_Ω^{rF}(p, q) = max_{i ∈ [m]} log ((⟪w_i, q⟫ + c_i) / (⟪w_i, p⟫ + c_i))`. -/
theorem revFunkDist_eq_birkhoff_eval (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) :
    Ω.revFunkDist p q =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i : Fin m => Real.log ((Ω.planes i).eval q / (Ω.planes i).eval p)) := by
  rw [revFunkDist_eq]
  exact Ω.funkDist_eq_birkhoff_eval hm hq hp

/-- **Proposition 2.1 (`prop:birkhoff`, Reverse Funk, Euclidean distance form)**. -/
theorem revFunkDist_eq_birkhoff_euclidDist (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) :
    Ω.revFunkDist p q =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i : Fin m => Real.log ((Ω.planes i).euclidDist q / (Ω.planes i).euclidDist p)) := by
  rw [revFunkDist_eq]
  exact Ω.funkDist_eq_birkhoff_euclidDist hm hq hp

/-- **Proposition 2.1 (`prop:birkhoff`, Hilbert, affine form)**:
`d_Ω^H(p, q) = (1 / 2) * max_{j, k ∈ [m]} log ((f_j(p)/f_j(q)) * (f_k(q)/f_k(p)))`. -/
theorem hilbertDist_eq_birkhoff_eval (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) :
    Ω.hilbertDist p q =
      (1 / 2) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩)
        (fun jk : Fin m × Fin m =>
          Real.log (((Ω.planes jk.1).eval p / (Ω.planes jk.1).eval q) *
            ((Ω.planes jk.2).eval q / (Ω.planes jk.2).eval p))) := by
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hq' := Ω.mem_interior_carrier_iff.mp hq
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  have hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩
  rw [hilbertDist_eq, Ω.funkDist_eq_birkhoff_eval hm hp hq,
    Ω.revFunkDist_eq_birkhoff_eval hm hp hq, div_eq_inv_mul, one_div]
  congr 1
  refine le_antisymm ?_ ?_
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne
      (fun j : Fin m => Real.log ((Ω.planes j).eval p / (Ω.planes j).eval q))
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne
      (fun k : Fin m => Real.log ((Ω.planes k).eval q / (Ω.planes k).eval p))
    rw [hj₀, hk₀, ← Real.log_mul (div_pos (hp' j₀) (hq' j₀)).ne'
      (div_pos (hq' k₀) (hp' k₀)).ne']
    exact Finset.le_sup' (fun jk : Fin m × Fin m =>
      Real.log (((Ω.planes jk.1).eval p / (Ω.planes jk.1).eval q) *
        ((Ω.planes jk.2).eval q / (Ω.planes jk.2).eval p))) (Finset.mem_univ (j₀, k₀))
  · refine Finset.sup'_le hne2 _ fun jk _ => ?_
    rw [Real.log_mul (div_pos (hp' jk.1) (hq' jk.1)).ne' (div_pos (hq' jk.2) (hp' jk.2)).ne']
    exact add_le_add
      (Finset.le_sup' (fun j : Fin m => Real.log ((Ω.planes j).eval p / (Ω.planes j).eval q))
        (Finset.mem_univ jk.1))
      (Finset.le_sup' (fun k : Fin m => Real.log ((Ω.planes k).eval q / (Ω.planes k).eval p))
        (Finset.mem_univ jk.2))

/-- **Proposition 2.1 (`prop:birkhoff`, Hilbert, Euclidean distance form)**. -/
theorem hilbertDist_eq_birkhoff_euclidDist (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) :
    Ω.hilbertDist p q =
      (1 / 2) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩)
        (fun jk : Fin m × Fin m =>
          Real.log (((Ω.planes jk.1).euclidDist p / (Ω.planes jk.1).euclidDist q) *
            ((Ω.planes jk.2).euclidDist q / (Ω.planes jk.2).euclidDist p))) := by
  rw [Ω.hilbertDist_eq_birkhoff_eval hm hp hq]
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hq' := Ω.mem_interior_carrier_iff.mp hq
  congr 2
  funext jk
  rw [(Ω.planes jk.1).euclidDist_eq_div_of_nonneg (hp' jk.1).le,
    (Ω.planes jk.1).euclidDist_eq_div_of_nonneg (hq' jk.1).le,
    (Ω.planes jk.2).euclidDist_eq_div_of_nonneg (hq' jk.2).le,
    (Ω.planes jk.2).euclidDist_eq_div_of_nonneg (hp' jk.2).le,
    div_div_div_cancel_right₀ (Ω.planes jk.1).norm_normal_pos.ne',
    div_div_div_cancel_right₀ (Ω.planes jk.2).norm_normal_pos.ne']

/-- Exact bridge to upstream `TauCeti.hilbertProjectiveDist`: the Hilbert distance on a polytope
`Ω(ℒ)` is half the projective Hilbert distance of the affine slack vectors `i ↦ f_{L_i}(p)`. -/
theorem hilbertDist_eq_half_hilbertProjectiveDist (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) :
    Ω.hilbertDist p q =
      (1 / 2) * TauCeti.hilbertProjectiveDist
        (fun i : Fin m => (Ω.planes i).eval p) (fun i : Fin m => (Ω.planes i).eval q) := by
  rw [Ω.hilbertDist_eq_birkhoff_eval hm hp hq]
  congr 1
  have hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩
  have hcross (j k : Fin m) :
      ((Ω.planes j).eval p / (Ω.planes j).eval q) *
          ((Ω.planes k).eval q / (Ω.planes k).eval p) =
        (Ω.planes j).eval p * (Ω.planes k).eval q /
          ((Ω.planes j).eval q * (Ω.planes k).eval p) := by
    rw [div_mul_div_comm]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne2 _ fun jk _ => ?_
    rw [hcross]
    exact TauCeti.log_le_hilbertProjectiveDist
      (fun i : Fin m => (Ω.planes i).eval p) (fun i : Fin m => (Ω.planes i).eval q) jk.1 jk.2
  · have hnonneg : 0 ≤ Finset.univ.sup' hne2 (fun jk : Fin m × Fin m =>
        Real.log (((Ω.planes jk.1).eval p / (Ω.planes jk.1).eval q) *
          ((Ω.planes jk.2).eval q / (Ω.planes jk.2).eval p))) := by
      refine Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, hm⟩, ⟨0, hm⟩)) ?_
      have hp' := Ω.mem_interior_carrier_iff.mp hp
      have hq' := Ω.mem_interior_carrier_iff.mp hq
      have h1 : ((Ω.planes ⟨0, hm⟩).eval p / (Ω.planes ⟨0, hm⟩).eval q) *
          ((Ω.planes ⟨0, hm⟩).eval q / (Ω.planes ⟨0, hm⟩).eval p) = 1 := by
        field_simp [(hp' ⟨0, hm⟩).ne', (hq' ⟨0, hm⟩).ne']
      rw [h1, Real.log_one]
    refine TauCeti.hilbertProjectiveDist_le (fun j k => ?_) hnonneg
    rw [← hcross]
    exact Finset.le_sup' (f := fun jk : Fin m × Fin m =>
      Real.log (((Ω.planes jk.1).eval p / (Ω.planes jk.1).eval q) *
        ((Ω.planes jk.2).eval q / (Ω.planes jk.2).eval p))) (Finset.mem_univ (j, k))

/-! ### Metric and weak-metric laws on `int(Ω)` -/

theorem funkDist_nonneg (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) : 0 ≤ Ω.funkDist p q := by
  by_cases hpq : p = q
  · simp [hpq]
  · rw [Ω.funkDist_eq_birkhoff_eval hm hp hq]
    obtain ⟨i, hi⟩ := Ω.exists_eval_lt hpq
    have hq' := Ω.mem_interior_carrier_iff.mp hq
    refine Finset.le_sup'_of_le _ (Finset.mem_univ i) ?_
    exact Real.log_nonneg ((one_le_div (hq' i)).mpr hi.le)

theorem revFunkDist_nonneg (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) : 0 ≤ Ω.revFunkDist p q := by
  rw [revFunkDist_eq]
  exact Ω.funkDist_nonneg hm hq hp

theorem hilbertDist_nonneg (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) : 0 ≤ Ω.hilbertDist p q := by
  rw [Ω.hilbertDist_eq_half_hilbertProjectiveDist hm hp hq]
  exact mul_nonneg (by norm_num) (TauCeti.hilbertProjectiveDist_nonneg _ _)

theorem funkDist_triangle (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q r : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) (hr : r ∈ interior Ω.carrier) :
    Ω.funkDist p r ≤ Ω.funkDist p q + Ω.funkDist q r := by
  rw [Ω.funkDist_eq_birkhoff_eval hm hp hr, Ω.funkDist_eq_birkhoff_eval hm hp hq,
    Ω.funkDist_eq_birkhoff_eval hm hq hr]
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hq' := Ω.mem_interior_carrier_iff.mp hq
  have hr' := Ω.mem_interior_carrier_iff.mp hr
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  refine Finset.sup'_le hne _ fun i _ => ?_
  have hsplit : (Ω.planes i).eval p / (Ω.planes i).eval r =
      ((Ω.planes i).eval p / (Ω.planes i).eval q) *
        ((Ω.planes i).eval q / (Ω.planes i).eval r) := by
    field_simp [(hq' i).ne', (hr' i).ne']
  rw [hsplit, Real.log_mul (div_pos (hp' i) (hq' i)).ne' (div_pos (hq' i) (hr' i)).ne']
  exact add_le_add
    (Finset.le_sup' (fun j : Fin m => Real.log ((Ω.planes j).eval p / (Ω.planes j).eval q))
      (Finset.mem_univ i))
    (Finset.le_sup' (fun j : Fin m => Real.log ((Ω.planes j).eval q / (Ω.planes j).eval r))
      (Finset.mem_univ i))

theorem hilbertDist_triangle (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q r : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) (hr : r ∈ interior Ω.carrier) :
    Ω.hilbertDist p r ≤ Ω.hilbertDist p q + Ω.hilbertDist q r := by
  rw [Ω.hilbertDist_eq_half_hilbertProjectiveDist hm hp hr,
    Ω.hilbertDist_eq_half_hilbertProjectiveDist hm hp hq,
    Ω.hilbertDist_eq_half_hilbertProjectiveDist hm hq hr, ← mul_add]
  have hq' := Ω.mem_interior_carrier_iff.mp hq
  exact mul_le_mul_of_nonneg_left
    (TauCeti.hilbertProjectiveDist_triangle _ _ fun i => (hq' i).ne') (by norm_num)

theorem hilbertDist_eq_zero_iff (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) :
    Ω.hilbertDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    by_contra hpq
    rw [Ω.hilbertDist_eq_half_hilbertProjectiveDist hm hp hq] at h
    have h0 : TauCeti.hilbertProjectiveDist
        (fun i : Fin m => (Ω.planes i).eval p) (fun i : Fin m => (Ω.planes i).eval q) = 0 := by
      linarith
    obtain ⟨c, hc, hprop⟩ := (TauCeti.hilbertProjectiveDist_eq_zero_iff
      (Ω.mem_interior_carrier_iff.mp hp) (Ω.mem_interior_carrier_iff.mp hq)).mp h0
    obtain ⟨i, hi⟩ := Ω.exists_eval_lt hpq
    obtain ⟨j, hj⟩ := Ω.exists_eval_lt (Ne.symm hpq)
    have hpi : (Ω.planes i).eval p = c * (Ω.planes i).eval q := congrFun hprop i
    have hpj : (Ω.planes j).eval p = c * (Ω.planes j).eval q := congrFun hprop j
    have hq' := Ω.mem_interior_carrier_iff.mp hq
    have hc_gt : 1 < c := by nlinarith [hq' i]
    have hc_lt : c < 1 := by nlinarith [hq' j]
    linarith
  · rintro rfl
    exact Ω.hilbertDist_self p

theorem hilbertDist_pos (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) (hpq : p ≠ q) :
    0 < Ω.hilbertDist p q :=
  (Ω.hilbertDist_nonneg hm hp hq).lt_of_ne' (mt (Ω.hilbertDist_eq_zero_iff hm hp hq).mp hpq)

/-- Along any straight line segment from `p` to `q` in `int(Ω)`, every strictly intermediate point
`z = (1 - t) • p + t • q` (`0 < t < 1`) has strictly smaller Hilbert distance to `p` than `q`. -/
theorem hilbertDist_lt_of_mem_openSegment (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier)
    (hq : q ∈ interior Ω.carrier) (hpq : p ≠ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Ω.hilbertDist p ((1 - t) • p + t • q) < Ω.hilbertDist p q := by
  set z := (1 - t) • p + t • q
  have hz : z ∈ interior Ω.carrier :=
    Ω.convex_interior_carrier hp hq (by linarith) ht0.le (by ring)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hq' := Ω.mem_interior_carrier_iff.mp hq
  have hz' := Ω.mem_interior_carrier_iff.mp hz
  have hfunk_lt : Ω.funkDist p z < Ω.funkDist p q := by
    rw [Ω.funkDist_eq_birkhoff_eval hm hp hz, Ω.funkDist_eq_birkhoff_eval hm hp hq]
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hne
      (fun i : Fin m => Real.log ((Ω.planes i).eval p / (Ω.planes i).eval z))
    rw [hmax]
    have heval_z : (Ω.planes i).eval z =
        (1 - t) * (Ω.planes i).eval p + t * (Ω.planes i).eval q :=
      (Ω.planes i).eval_convexCombo p q (1 - t) t (by ring)
    by_cases hlt : (Ω.planes i).eval q < (Ω.planes i).eval p
    · have hz_gt : (Ω.planes i).eval q < (Ω.planes i).eval z := by nlinarith
      have hdiv : (Ω.planes i).eval p / (Ω.planes i).eval z <
          (Ω.planes i).eval p / (Ω.planes i).eval q :=
        div_lt_div_of_pos_left (hp' i) (hq' i) hz_gt
      exact (Real.log_lt_log (div_pos (hp' i) (hz' i)) hdiv).trans_le
        (Finset.le_sup' (fun j : Fin m => Real.log ((Ω.planes j).eval p / (Ω.planes j).eval q))
          (Finset.mem_univ i))
    · push Not at hlt
      have hz_ge : (Ω.planes i).eval p ≤ (Ω.planes i).eval z := by nlinarith
      have hlog_le : Real.log ((Ω.planes i).eval p / (Ω.planes i).eval z) ≤ 0 :=
        Real.log_nonpos (div_nonneg (hp' i).le (hz' i).le) ((div_le_one (hz' i)).mpr hz_ge)
      obtain ⟨j, hj⟩ := Ω.exists_eval_lt hpq
      have hlog_pos : 0 < Real.log ((Ω.planes j).eval p / (Ω.planes j).eval q) :=
        Real.log_pos ((one_lt_div (hq' j)).mpr hj)
      exact hlog_le.trans_lt (hlog_pos.trans_le
        (Finset.le_sup' (fun k : Fin m => Real.log ((Ω.planes k).eval p / (Ω.planes k).eval q))
          (Finset.mem_univ j)))
  have hrfunk_le : Ω.revFunkDist p z ≤ Ω.revFunkDist p q := by
    rw [Ω.revFunkDist_eq_birkhoff_eval hm hp hz, Ω.revFunkDist_eq_birkhoff_eval hm hp hq]
    refine Finset.sup'_le hne _ fun i _ => ?_
    have heval_z : (Ω.planes i).eval z =
        (1 - t) * (Ω.planes i).eval p + t * (Ω.planes i).eval q :=
      (Ω.planes i).eval_convexCombo p q (1 - t) t (by ring)
    by_cases hlt : (Ω.planes i).eval p < (Ω.planes i).eval q
    · have hz_le : (Ω.planes i).eval z ≤ (Ω.planes i).eval q := by nlinarith
      exact (Real.log_le_log (div_pos (hz' i) (hp' i))
        (div_le_div_of_nonneg_right hz_le (hp' i).le)).trans
        (Finset.le_sup' (fun j : Fin m => Real.log ((Ω.planes j).eval q / (Ω.planes j).eval p))
          (Finset.mem_univ i))
    · push Not at hlt
      have hz_le : (Ω.planes i).eval z ≤ (Ω.planes i).eval p := by nlinarith
      have hlog_le : Real.log ((Ω.planes i).eval z / (Ω.planes i).eval p) ≤ 0 :=
        Real.log_nonpos (div_nonneg (hz' i).le (hp' i).le) ((div_le_one (hp' i)).mpr hz_le)
      exact hlog_le.trans (by
        rw [← Ω.revFunkDist_eq_birkhoff_eval hm hp hq]
        exact Ω.revFunkDist_nonneg hm hp hq)
  rw [hilbertDist_eq, hilbertDist_eq]
  linarith

/-- Continuity of `q ↦ d_Ω^H(p, q)` on `int(Ω)`. -/
theorem continuousOn_hilbertDist (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) :
    ContinuousOn (fun q => Ω.hilbertDist p q) (interior Ω.carrier) := by
  have hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩
  have hcont : ContinuousOn
      (fun q => (1 / 2 : ℝ) * Finset.univ.sup' hne2 (fun jk : Fin m × Fin m =>
        Real.log (((Ω.planes jk.1).eval p / (Ω.planes jk.1).eval q) *
          ((Ω.planes jk.2).eval q / (Ω.planes jk.2).eval p)))) (interior Ω.carrier) := by
    refine continuousOn_const.mul (ContinuousOn.finset_sup'_apply hne2 fun jk _ => ?_)
    have hp' := Ω.mem_interior_carrier_iff.mp hp
    refine ContinuousOn.log ?_ fun q hq => ?_
    · refine (continuousOn_const.div (Ω.planes jk.1).continuous_eval.continuousOn
        fun q hq => (Ω.mem_interior_carrier_iff.mp hq jk.1).ne').mul
        ((Ω.planes jk.2).continuous_eval.continuousOn.div continuousOn_const
          fun _ _ => (hp' jk.2).ne')
    · have hq' := Ω.mem_interior_carrier_iff.mp hq
      exact mul_ne_zero (div_ne_zero (hp' jk.1).ne' (hq' jk.1).ne')
        (div_ne_zero (hq' jk.2).ne' (hp' jk.2).ne')
  exact hcont.congr fun q hq => Ω.hilbertDist_eq_birkhoff_eval hm hp hq

/-- Continuity of `q ↦ d_Ω^F(p, q)` on `int(Ω)`. -/
theorem continuousOn_funkDist (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) :
    ContinuousOn (fun q => Ω.funkDist p q) (interior Ω.carrier) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  have hcont : ContinuousOn
      (fun q => Finset.univ.sup' hne (fun i : Fin m =>
        Real.log ((Ω.planes i).eval p / (Ω.planes i).eval q))) (interior Ω.carrier) := by
    refine ContinuousOn.finset_sup'_apply hne fun i _ => ?_
    have hp' := Ω.mem_interior_carrier_iff.mp hp
    refine ContinuousOn.log (continuousOn_const.div (Ω.planes i).continuous_eval.continuousOn
        fun q hq => (Ω.mem_interior_carrier_iff.mp hq i).ne') fun q hq => ?_
    exact div_ne_zero (hp' i).ne' (Ω.mem_interior_carrier_iff.mp hq i).ne'
  exact hcont.congr fun q hq => Ω.funkDist_eq_birkhoff_eval hm hp hq

/-! ### Lemma 2.2 (`lem:fball`): Funk Balls -/

/-- Offset `c_i^* := c_i - e^{-r} (⟪w_i, p⟫ + c_i)` of the `i`-th bounding hyperplane `S_i^F` of
the Funk ball `B_Ω^F(p, r)` (Section 2.2, line 246). -/
noncomputable def funkBallOffset (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin m) : ℝ :=
  (Ω.planes i).offset - Real.exp (-r) * (Ω.planes i).eval p

/-- The `i`-th bounding hyperplane `S_i^F : (w_i, c_i^*)` of the Funk ball `B_Ω^F(p, r)`,
parallel to `L_i` (Lemma 2.2 `lem:fball`). -/
noncomputable def funkBallPlane (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin m) : Hyperplane d where
  normal := (Ω.planes i).normal
  offset := Ω.funkBallOffset p r i
  normal_ne_zero := (Ω.planes i).normal_ne_zero

theorem funkBallOffset_eq (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin m) :
    Ω.funkBallOffset p r i = (Ω.planes i).offset - Real.exp (-r) * (Ω.planes i).eval p := by rfl

theorem funkBallPlane_normal (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin m) :
    (Ω.funkBallPlane p r i).normal = (Ω.planes i).normal := by rfl

theorem funkBallPlane_offset (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin m) :
    (Ω.funkBallPlane p r i).offset = Ω.funkBallOffset p r i := by rfl

theorem funkBallPlane_eval (Ω : PolytopeDomain d m)
    (p q : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin m) :
    (Ω.funkBallPlane p r i).eval q =
      (Ω.planes i).eval q - Real.exp (-r) * (Ω.planes i).eval p := by
  simp only [funkBallPlane, funkBallOffset, Hyperplane.eval_eq]
  ring

/-- **Lemma 2.2 (`lem:fball`, half-space characterization)**: for `p ∈ int(Ω)` and `r ≥ 0`,
`q ∈ B_Ω^F(p, r)` iff `f_{S_i^F}(q) ≥ 0` for all `i ∈ [m]`. Notice that `f_{S_i^F}(q) ≥ 0`
automatically forces `q ∈ int(Ω)`. -/
theorem mem_funkBall_iff (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) {r : ℝ} :
    q ∈ Ω.funkBall p r ↔ ∀ i : Fin m, 0 ≤ (Ω.funkBallPlane p r i).eval q := by
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  rw [mem_funkBall_iff_dist]
  constructor
  · rintro ⟨hq, hdist⟩ i
    have hq' := Ω.mem_interior_carrier_iff.mp hq
    rw [Ω.funkDist_eq_birkhoff_eval hm hp hq, Finset.sup'_le_iff] at hdist
    have hi := hdist i (Finset.mem_univ i)
    rw [Real.log_le_iff_le_exp (div_pos (hp' i) (hq' i)), div_le_iff₀ (hq' i)] at hi
    rw [funkBallPlane_eval, sub_nonneg, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos r)]
    linarith
  · intro hge
    have hq : q ∈ interior Ω.carrier := by
      rw [mem_interior_carrier_iff]
      intro i
      have hi := hge i
      rw [funkBallPlane_eval] at hi
      have hpos : 0 < Real.exp (-r) * (Ω.planes i).eval p := mul_pos (Real.exp_pos _) (hp' i)
      linarith
    refine ⟨hq, ?_⟩
    rw [Ω.funkDist_eq_birkhoff_eval hm hp hq, Finset.sup'_le_iff]
    intro i _
    have hq' := Ω.mem_interior_carrier_iff.mp hq
    have hi := hge i
    rw [funkBallPlane_eval, sub_nonneg, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos r)] at hi
    rw [Real.log_le_iff_le_exp (div_pos (hp' i) (hq' i)), div_le_iff₀ (hq' i)]
    linarith

/-- **Lemma 2.2 (`lem:fball`, set intersection form)**: `B_Ω^F(p, r) = ⋂ i, (S_i^F)⁺_cl`. -/
theorem funkBall_eq_iInter (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) (r : ℝ) :
    Ω.funkBall p r = ⋂ i : Fin m, (Ω.funkBallPlane p r i).closedPosHalfSpace := by
  ext q
  simp only [mem_iInter, Hyperplane.mem_closedPosHalfSpace_iff]
  exact Ω.mem_funkBall_iff hm hp

/-- **Lemma 2.2 (`lem:fball`, H-polytope)**: the Funk ball `B_Ω^F(p, r)` is a bounded H-polytope
cut out by the `m` hyperplanes `S_i^F`. -/
theorem isHPolytope_funkBall (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) (r : ℝ) :
    IsHPolytope (Ω.funkBall p r) := by
  refine ⟨Ω.isBounded_carrier.subset
      (fun q hq => interior_subset ((Ω.mem_funkBall_iff_dist).mp hq).1),
    Set.range (fun i : Fin m => -(Ω.funkBallPlane p r i).toAffineMap),
    Set.finite_range _, ?_⟩
  ext q
  rw [Ω.mem_funkBall_iff hm hp]
  simp only [mem_ofPred_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    FunLike.coe_neg, Pi.neg_apply, Hyperplane.toAffineMap_apply, neg_nonpos]

/-- **Lemma 2.2 (`lem:fball`, polytope)**: the Funk ball `B_Ω^F(p, r)` is a compact convex
polytope (`Cslib.Polyhedra.IsPolytope`). -/
theorem isPolytope_funkBall (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) (r : ℝ) :
    IsPolytope (Ω.funkBall p r) :=
  (Ω.isHPolytope_funkBall hm hp r).isVPolytope

/-- Bounding hyperplane for the reverse Funk ball `B_Ω^{rF}(p, r)` (Section 2.2, line 262):
`f_{L_i}(q) ≤ e^r f_{L_i}(p)`, i.e., `⟪-w_i, q⟫ + (e^r f_{L_i}(p) - c_i) ≥ 0`. -/
noncomputable def revFunkBallPlane (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin m) : Hyperplane d where
  normal := -(Ω.planes i).normal
  offset := Real.exp r * (Ω.planes i).eval p - (Ω.planes i).offset
  normal_ne_zero := neg_ne_zero.mpr (Ω.planes i).normal_ne_zero

theorem revFunkBallPlane_eval (Ω : PolytopeDomain d m)
    (p q : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin m) :
    (Ω.revFunkBallPlane p r i).eval q =
      Real.exp r * (Ω.planes i).eval p - (Ω.planes i).eval q := by
  simp only [revFunkBallPlane, Hyperplane.eval_eq, inner_neg_left]
  ring

/-- Reverse-Funk ball characterization (Section 2.2, line 262). -/
theorem mem_revFunkBall_iff (Ω : PolytopeDomain d m) (hm : 0 < m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) (r : ℝ) :
    q ∈ Ω.revFunkBall p r ↔
      q ∈ interior Ω.carrier ∧ ∀ i : Fin m, 0 ≤ (Ω.revFunkBallPlane p r i).eval q := by
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  rw [mem_revFunkBall_iff_dist]
  refine and_congr_right fun hq => ?_
  have hq' := Ω.mem_interior_carrier_iff.mp hq
  rw [Ω.revFunkDist_eq_birkhoff_eval hm hp hq, Finset.sup'_le_iff]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rw [Real.log_le_iff_le_exp (div_pos (hq' i) (hp' i)), div_le_iff₀ (hp' i)] at hi
    rw [revFunkBallPlane_eval, sub_nonneg]
    exact hi
  · have hi := h i
    rw [revFunkBallPlane_eval, sub_nonneg] at hi
    rw [Real.log_le_iff_le_exp (div_pos (hq' i) (hp' i)), div_le_iff₀ (hp' i)]
    exact hi

/-! ### Lemma 2.3 (`lem:hball`): Hilbert Balls -/

/-- Coefficient `α_{j,k} := e^{2r} (⟪w_k, p⟫ + c_k)` in Eq. (5) of `arXiv:2601.13410`. -/
noncomputable def hilbertBallAlpha (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (k : Fin m) : ℝ :=
  Real.exp (2 * r) * (Ω.planes k).eval p

/-- Coefficient `α'_{j,k} := ⟪w_j, p⟫ + c_j` in Eq. (5) of `arXiv:2601.13410`. -/
noncomputable def hilbertBallAlpha' (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (j : Fin m) : ℝ :=
  (Ω.planes j).eval p

/-- Normal vector `w^*_{j,k} = α_{j,k} w_j - α'_{j,k} w_k` of `S_{j,k}^H`
(Section 2.2, line 278). -/
noncomputable def hilbertBallNormal (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m) : EuclideanSpace ℝ (Fin d) :=
  Ω.hilbertBallAlpha p r k • (Ω.planes j).normal -
    Ω.hilbertBallAlpha' p j • (Ω.planes k).normal

/-- Offset `c^*_{j,k} = α_{j,k} c_j - α'_{j,k} c_k` of `S_{j,k}^H` (Section 2.2, line 278). -/
noncomputable def hilbertBallOffset (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m) : ℝ :=
  Ω.hilbertBallAlpha p r k * (Ω.planes j).offset -
    Ω.hilbertBallAlpha' p j * (Ω.planes k).offset

/-- Affine functional `f_{S_{j,k}^H}(q) = ⟪w^*_{j,k}, q⟫ + c^*_{j,k}` (Eq. (5)). -/
noncomputable def hilbertBallEval (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m)
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪Ω.hilbertBallNormal p r j k, q⟫ + Ω.hilbertBallOffset p r j k

/-- The affine map `q ↦ f_{S_{j,k}^H}(q)` as a Mathlib `AffineMap`. -/
noncomputable def hilbertBallAffineMap (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ where
  toFun := Ω.hilbertBallEval p r j k
  linear := (innerSL ℝ (Ω.hilbertBallNormal p r j k)).toLinearMap
  map_vadd' x v := by
    simp only [hilbertBallEval, vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_add_right]
    ring

@[simp]
theorem hilbertBallAffineMap_apply (Ω : PolytopeDomain d m)
    (p q : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m) :
    Ω.hilbertBallAffineMap p r j k q = Ω.hilbertBallEval p r j k q := by rfl

theorem hilbertBallNormal_eq (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m) :
    Ω.hilbertBallNormal p r j k =
      (Real.exp (2 * r) * (Ω.planes k).eval p) • (Ω.planes j).normal -
        ((Ω.planes j).eval p) • (Ω.planes k).normal := by rfl

theorem hilbertBallOffset_eq (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m) :
    Ω.hilbertBallOffset p r j k =
      Real.exp (2 * r) * (Ω.planes k).eval p * (Ω.planes j).offset -
        (Ω.planes j).eval p * (Ω.planes k).offset := by rfl

theorem hilbertBallEval_eq_inner (Ω : PolytopeDomain d m)
    (p q : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m) :
    Ω.hilbertBallEval p r j k q =
      ⟪Ω.hilbertBallNormal p r j k, q⟫ + Ω.hilbertBallOffset p r j k := by rfl

theorem hilbertBallEval_eq (Ω : PolytopeDomain d m)
    (p q : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m) :
    Ω.hilbertBallEval p r j k q =
      Real.exp (2 * r) * (Ω.planes k).eval p * (Ω.planes j).eval q -
        (Ω.planes j).eval p * (Ω.planes k).eval q := by
  simp only [hilbertBallEval, hilbertBallNormal, hilbertBallOffset,
    hilbertBallAlpha, hilbertBallAlpha', Hyperplane.eval_eq,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- `S_{j,k}^H` is a linear combination of `L_j` and `L_k`, hence passes through `L_j ∩ L_k`
(Section 2.2, line 278). -/
theorem hilbertBallEval_eq_zero_of_mem_inter (Ω : PolytopeDomain d m)
    (p q : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m)
    (hj : q ∈ (Ω.planes j).zeroSet) (hk : q ∈ (Ω.planes k).zeroSet) :
    Ω.hilbertBallEval p r j k q = 0 := by
  rw [hilbertBallEval_eq, (Ω.planes j).mem_zeroSet_iff.mp hj, (Ω.planes k).mem_zeroSet_iff.mp hk]
  ring

/-- Crucial positivity property: for `m ≥ 2` and `p ∈ int(Ω)`, any point `q ∈ ℝ^d` satisfying all
`m(m - 1)` inequalities `f_{S_{j,k}^H}(q) ≥ 0` (`j ≠ k`) automatically lies in `int(Ω)`. -/
theorem mem_interior_of_hilbertBallEval_nonneg (Ω : PolytopeDomain d m) (hm : 2 ≤ m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) {r : ℝ}
    (hge : ∀ j k : Fin m, j ≠ k → 0 ≤ Ω.hilbertBallEval p r j k q) :
    q ∈ interior Ω.carrier := by
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  rw [mem_interior_carrier_iff]
  intro j
  by_contra hjle
  push Not at hjle
  have hall : ∀ k : Fin m, (Ω.planes k).eval q ≤ 0 := by
    intro k
    by_cases hjk : j = k
    · exact hjk ▸ hjle
    · have h1 := hge j k hjk
      rw [hilbertBallEval_eq] at h1
      have hpos_coef : 0 < Real.exp (2 * r) * (Ω.planes k).eval p :=
        mul_pos (Real.exp_pos _) (hp' k)
      have hnonpos : Real.exp (2 * r) * (Ω.planes k).eval p * (Ω.planes j).eval q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpos_coef.le hjle
      nlinarith [hp' j]
  obtain ⟨k, hk⟩ := Ω.exists_eval_pos (by omega) q
  linarith [hall k]

/-- **Lemma 2.3 (`lem:hball`, half-space characterization)**: for `p ∈ int(Ω)`, `r ≥ 0`, and
`m ≥ 2`, `q ∈ B_Ω^H(p, r)` iff `f_{S_{j,k}^H}(q) ≥ 0` for all distinct `j, k ∈ [m]`. -/
theorem mem_hilbertBall_iff (Ω : PolytopeDomain d m) (hm : 2 ≤ m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) {r : ℝ} (hr : 0 ≤ r) :
    q ∈ Ω.hilbertBall p r ↔
      ∀ j k : Fin m, j ≠ k → 0 ≤ Ω.hilbertBallEval p r j k q := by
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  have hm0 : 0 < m := by omega
  rw [mem_hilbertBall_iff_dist]
  constructor
  · rintro ⟨hq, hdist⟩ j k _
    have hq' := Ω.mem_interior_carrier_iff.mp hq
    rw [Ω.hilbertDist_eq_birkhoff_eval hm0 hp hq] at hdist
    have hle2r : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm0⟩, ⟨0, hm0⟩)⟩)
        (fun jk : Fin m × Fin m =>
          Real.log (((Ω.planes jk.1).eval p / (Ω.planes jk.1).eval q) *
            ((Ω.planes jk.2).eval q / (Ω.planes jk.2).eval p))) ≤ 2 * r := by
      linarith
    have hjk := Finset.le_sup' (f := fun jk : Fin m × Fin m =>
      Real.log (((Ω.planes jk.1).eval p / (Ω.planes jk.1).eval q) *
        ((Ω.planes jk.2).eval q / (Ω.planes jk.2).eval p))) (Finset.mem_univ (j, k)) |>.trans hle2r
    have hprod_pos : 0 < ((Ω.planes j).eval p / (Ω.planes j).eval q) *
        ((Ω.planes k).eval q / (Ω.planes k).eval p) :=
      mul_pos (div_pos (hp' j) (hq' j)) (div_pos (hq' k) (hp' k))
    rw [Real.log_le_iff_le_exp hprod_pos, div_mul_div_comm,
      div_le_iff₀ (mul_pos (hq' j) (hp' k))] at hjk
    rw [hilbertBallEval_eq]
    linarith
  · intro hge
    have hq : q ∈ interior Ω.carrier := Ω.mem_interior_of_hilbertBallEval_nonneg hm hp hge
    refine ⟨hq, ?_⟩
    have hq' := Ω.mem_interior_carrier_iff.mp hq
    rw [Ω.hilbertDist_eq_birkhoff_eval hm0 hp hq]
    have hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm0⟩, ⟨0, hm0⟩)⟩
    have hsup : Finset.univ.sup' hne2 (fun jk : Fin m × Fin m =>
        Real.log (((Ω.planes jk.1).eval p / (Ω.planes jk.1).eval q) *
          ((Ω.planes jk.2).eval q / (Ω.planes jk.2).eval p))) ≤ 2 * r := by
      refine Finset.sup'_le hne2 _ fun jk _ => ?_
      by_cases hjk : jk.1 = jk.2
      · rw [hjk]
        have h1 : ((Ω.planes jk.2).eval p / (Ω.planes jk.2).eval q) *
            ((Ω.planes jk.2).eval q / (Ω.planes jk.2).eval p) = 1 := by
          field_simp [(hp' jk.2).ne', (hq' jk.2).ne']
        rw [h1, Real.log_one]
        linarith
      · have h1 := hge jk.1 jk.2 hjk
        rw [hilbertBallEval_eq] at h1
        have hprod_pos : 0 < ((Ω.planes jk.1).eval p / (Ω.planes jk.1).eval q) *
            ((Ω.planes jk.2).eval q / (Ω.planes jk.2).eval p) :=
          mul_pos (div_pos (hp' jk.1) (hq' jk.1)) (div_pos (hq' jk.2) (hp' jk.2))
        rw [Real.log_le_iff_le_exp hprod_pos, div_mul_div_comm,
          div_le_iff₀ (mul_pos (hq' jk.1) (hp' jk.2))]
        linarith
    linarith

/-- **Lemma 2.3 (`lem:hball`, H-polytope)**: the Hilbert ball `B_Ω^H(p, r)` is a bounded
H-polytope cut out by at most `m(m - 1)` hyperplanes `S_{j,k}^H` (`j ≠ k`). -/
theorem isHPolytope_hilbertBall (Ω : PolytopeDomain d m) (hm : 2 ≤ m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) {r : ℝ} (hr : 0 ≤ r) :
    IsHPolytope (Ω.hilbertBall p r) := by
  classical
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun jk => jk.1 ≠ jk.2
  refine ⟨Ω.isBounded_carrier.subset fun q hq =>
      interior_subset ((Ω.mem_hilbertBall_iff_dist).mp hq).1,
    (fun jk : Fin m × Fin m => -(Ω.hilbertBallAffineMap p r jk.1 jk.2)) '' (pairs : Set _),
    pairs.finite_toSet.image _, ?_⟩
  ext q
  rw [Ω.mem_hilbertBall_iff hm hp hr]
  simp only [mem_ofPred_eq, Set.mem_image, Finset.mem_coe, pairs, Finset.mem_filter,
    Finset.mem_univ, true_and, forall_exists_index, and_imp, Prod.forall]
  constructor
  · intro h ℓ j k hjk hℓ
    rw [← hℓ, FunLike.coe_neg, Pi.neg_apply, hilbertBallAffineMap_apply, neg_nonpos]
    exact h j k hjk
  · intro h j k hjk
    have h1 := h _ j k hjk rfl
    rwa [FunLike.coe_neg, Pi.neg_apply, hilbertBallAffineMap_apply, neg_nonpos] at h1

/-- The number of non-degenerate bounding hyperplanes among `{S_{j,k}^H | j ≠ k}` is at most
`m * (m - 1)`, and every degenerate pair (`w^*_{j,k} = 0`) is redundant (`c^*_{j,k} ≥ 0`). -/
theorem card_hilbertBall_pairs (m : ℕ) :
    (Finset.univ.filter (fun jk : Fin m × Fin m => jk.1 ≠ jk.2)).card = m * (m - 1) := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter (fun jk : Fin m × Fin m => jk.1 ≠ jk.2))
      (Finset.univ.filter (fun jk : Fin m × Fin m => jk.1 = jk.2)) := by
    rw [Finset.disjoint_filter]
    intro _ _ hne heq
    exact hne heq
  have hunion : (Finset.univ.filter (fun jk : Fin m × Fin m => jk.1 ≠ jk.2)) ∪
      (Finset.univ.filter (fun jk : Fin m × Fin m => jk.1 = jk.2)) = Finset.univ := by
    ext jk
    simp [em']
  have hdiag : (Finset.univ.filter (fun jk : Fin m × Fin m => jk.1 = jk.2)).card = m := by
    have heq : Finset.univ.filter (fun jk : Fin m × Fin m => jk.1 = jk.2) =
        Finset.univ.image (fun j : Fin m => (j, j)) := by
      ext ⟨j, k⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    omega

/-- **Lemma 2.3 (`lem:hball`, polytope)**: the Hilbert ball `B_Ω^H(p, r)` is a compact convex
polytope (`Cslib.Polyhedra.IsPolytope`). -/
theorem isPolytope_hilbertBall (Ω : PolytopeDomain d m) (hm : 2 ≤ m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) {r : ℝ} (hr : 0 ≤ r) :
    IsPolytope (Ω.hilbertBall p r) :=
  (Ω.isHPolytope_hilbertBall hm hp hr).isVPolytope

/-! ### Section 3.3 (`sec:constr_ball`) and Remark 3.4 (`rem:funk-ball`) -/

/-- Normalized combination parameter `α = e^{2r} f_{L_k}(p) / (e^{2r} f_{L_k}(p) + f_{L_j}(p))`
solving Eqs. (11)–(12) of Section 3.3 (`sec:constr_ball`). -/
noncomputable def hilbertBallConstructAlpha (Ω : PolytopeDomain d m)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j k : Fin m) : ℝ :=
  Ω.hilbertBallAlpha p r k / (Ω.hilbertBallAlpha p r k + Ω.hilbertBallAlpha' p j)

/-- **Section 3.3 (`sec:constr_ball`, Eqs. (11)–(12))**: `α ∈ (0, 1)` satisfies
`(f_{L_j}(p) / f_{L_k}(p)) * (α / (1 - α)) = e^{2r}` and `α f_{L_j}(q) - (1 - α) f_{L_k}(q)` is
a positive scalar multiple of `f_{S_{j,k}^H}(q)`. -/
theorem hilbertBallConstructAlpha_spec (Ω : PolytopeDomain d m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) (r : ℝ) (j k : Fin m) :
    let α := Ω.hilbertBallConstructAlpha p r j k
    0 < α ∧ α < 1 ∧
      ((Ω.planes j).eval p / (Ω.planes k).eval p) * (α / (1 - α)) = Real.exp (2 * r) ∧
      ∀ q : EuclideanSpace ℝ (Fin d),
        α * (Ω.planes j).eval q - (1 - α) * (Ω.planes k).eval q =
          Ω.hilbertBallEval p r j k q /
            (Ω.hilbertBallAlpha p r k + Ω.hilbertBallAlpha' p j) := by
  have hp' := Ω.mem_interior_carrier_iff.mp hp
  set a := Ω.hilbertBallAlpha p r k
  set b := Ω.hilbertBallAlpha' p j
  have ha : 0 < a := mul_pos (Real.exp_pos _) (hp' k)
  have hb : 0 < b := hp' j
  have hab : 0 < a + b := add_pos ha hb
  dsimp only
  have hα : Ω.hilbertBallConstructAlpha p r j k = a / (a + b) := rfl
  have h1m : 1 - a / (a + b) = b / (a + b) := by field_simp [hab.ne']; ring
  refine ⟨div_pos ha hab, (div_lt_one hab).mpr (by linarith), ?_, fun q => ?_⟩
  · rw [hα, h1m, div_div_div_cancel_right₀ hab.ne']
    simp only [a, b, hilbertBallAlpha, hilbertBallAlpha']
    field_simp [(hp' j).ne', (hp' k).ne']
  · rw [hα, h1m, hilbertBallEval_eq]
    simp only [a, b, hilbertBallAlpha, hilbertBallAlpha']
    field_simp [hab.ne']

/-- **Remark 3.4 (`rem:funk-ball`, repaired Eq. (13))**: for `q ∈ S_j^F` (so
`⟪w_j, q⟫ + c^* = 0`, hence `f_{L_j}(q) = c_j - c^*`), the ratio condition
`(⟪w_j, p⟫ + c_j) / (c_j - c^*) = e^r` uniquely determines `c^* = c_j - e^{-r} (⟪w_j, p⟫ + c_j)`. -/
theorem funkBallOffset_iff_exp_eq (Ω : PolytopeDomain d m)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) (r : ℝ) (j : Fin m)
    (cStar : ℝ) :
    (Ω.planes j).eval p / ((Ω.planes j).offset - cStar) = Real.exp r ↔
      cStar = Ω.funkBallOffset p r j := by
  have hp' := (Ω.mem_interior_carrier_iff.mp hp) j
  have hexp : 0 < Real.exp r := Real.exp_pos r
  constructor
  · intro h
    have hden : (Ω.planes j).offset - cStar ≠ 0 := by
      intro hz
      rw [hz, div_zero] at h
      exact hexp.ne h
    rw [div_eq_iff hden] at h
    rw [funkBallOffset, Real.exp_neg]
    have : (Ω.planes j).offset - cStar = (Real.exp r)⁻¹ * (Ω.planes j).eval p := by
      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hexp.ne']
      exact h
    linarith
  · rintro rfl
    rw [funkBallOffset, sub_sub_cancel, Real.exp_neg,
      div_eq_iff (mul_pos (inv_pos.mpr hexp) hp').ne']
    field_simp [hexp.ne']

end PolytopeDomain

/-- **Source note counterexample for Remark 3.4 (`rem:funk-ball`, `main.tex:472–474`)**:
Eq. (13) of `arXiv:2601.13410` writes the denominator as `w_jᵀ p_i + c_j^*(i, r)` instead of
`c_j - c_j^*(i, r)`. Substituting the correct Funk-ball offset `c_j^* = c_j - e^{-r} f_{L_j}(p_i)`
from Lemma 2.2 (`lem:fball`) gives `(1 - e^{-r})⁻¹ ≠ e^r` for every `r > 0` (witnessed here at
`r = 1` on `[0, 1]`). -/
theorem rem_funk_ball_literal_eq_false :
    ∃ (Ω : PolytopeDomain 1 2) (p : EuclideanSpace ℝ (Fin 1)) (r : ℝ) (j : Fin 2),
      p ∈ interior Ω.carrier ∧ 0 < r ∧
        (Ω.planes j).eval p / (⟪(Ω.planes j).normal, p⟫ + Ω.funkBallOffset p r j) ≠
          Real.exp r := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h
    simp [e₀] at h0
  let L₀ : Hyperplane 1 := ⟨e₀, 0, he₀⟩
  let L₁ : Hyperplane 1 := ⟨-e₀, 1, neg_ne_zero.mpr he₀⟩
  let planes : Fin 2 → Hyperplane 1 := ![L₀, L₁]
  have he₀_inner (x : EuclideanSpace ℝ (Fin 1)) : ⟪e₀, x⟫ = x 0 := by
    simp [e₀, EuclideanSpace.inner_single_left]
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have hp_mem : ((1 / 2 : ℝ) • e₀) ∈ ⋂ i : Fin 2, (planes i).posHalfSpace := by
    simp only [mem_iInter, Hyperplane.mem_posHalfSpace_iff, Fin.forall_fin_two,
      planes, Matrix.cons_val_zero, Matrix.cons_val_one, L₀, L₁, Hyperplane.eval_eq,
      inner_neg_left, he₀_inner, PiLp.smul_apply, smul_eq_mul, he₀0]
    norm_num
  have hbdd : Bornology.IsBounded (closure (⋂ i : Fin 2, (planes i).posHalfSpace)) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset ?_
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    simp only [mem_iInter, Hyperplane.mem_posHalfSpace_iff, Fin.forall_fin_two,
      planes, Matrix.cons_val_zero, Matrix.cons_val_one, L₀, L₁, Hyperplane.eval_eq,
      inner_neg_left, he₀_inner] at hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, abs_le]
    constructor <;> linarith
  let Ω : PolytopeDomain 1 2 := ⟨planes, ⟨(1 / 2 : ℝ) • e₀, hp_mem⟩, hbdd⟩
  refine ⟨Ω, (1 / 2 : ℝ) • e₀, 1, 0, ?_, one_pos, ?_⟩
  · rw [Ω.interior_carrier_eq_openInter, Ω.openInter_eq]
    exact hp_mem
  · have hinner : ⟪(Ω.planes 0).normal, (1 / 2 : ℝ) • e₀⟫ = 1 / 2 := by
      simp only [Ω, planes, Matrix.cons_val_zero, L₀, he₀_inner, PiLp.smul_apply, smul_eq_mul,
        he₀0, mul_one]
    have heval : (Ω.planes 0).eval ((1 / 2 : ℝ) • e₀) = 1 / 2 := by
      rw [Hyperplane.eval_eq, hinner]
      simp [Ω, planes, L₀]
    have hoff : Ω.funkBallOffset ((1 / 2 : ℝ) • e₀) 1 0 = -(Real.exp (-1) * (1 / 2)) := by
      rw [PolytopeDomain.funkBallOffset, heval]
      simp [Ω, planes, L₀]
    rw [heval, hinner, hoff]
    intro heq
    have he1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hden_pos : 0 < (1 / 2 : ℝ) + -(Real.exp (-1) * (1 / 2)) := by
      rw [Real.exp_neg]
      have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
        rw [inv_lt_comm₀ hexp_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num
        linarith
      linarith
    rw [div_eq_iff hden_pos.ne'] at heq
    rw [Real.exp_neg] at heq
    have hmul : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ hexp_pos.ne'
    have hsimp : Real.exp 1 * ((1 / 2 : ℝ) + -((Real.exp 1)⁻¹ * (1 / 2))) =
        (Real.exp 1 - 1) / 2 := by
      linear_combination -(1 / 2 : ℝ) * hmul
    rw [hsimp] at heq
    linarith

end Papers.arxiv_2601_13410
