module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Gavin Ball, Matthew D.
   Kvalheim, "The Maxwell Conjecture is False", arXiv:2607.27197 (v1),
   https://arxiv.org/abs/2607.27197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27197.CoulombCalculus

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Analytic.Order

/-!
# Triangle Potential Analytic Taylor Expansion

This module proves the real-analytic order-4 Taylor factorization and `O(‖x‖⁵)` expansion of the
equilateral triangle Coulomb potential `V_△` around the origin.

## Main declarations

* `Papers.arxiv_2607_27197.triangleTaylorOpen`: open neighborhood of `{0} × ℝ³` where
  `(t, X) ↦ V_△(t • X)` is real-analytic.
* `Papers.arxiv_2607_27197.exists_analyticOnNhd_trianglePotential_expansion`:
  `V_△(t • X) - 3 = (3/4) t² H₂(X) + (15/8) t³ H₃(X) + (9/64) t⁴ H₄(X) + t⁵ R_△(t, X)`.
* `Papers.arxiv_2607_27197.trianglePotential_order4_isBigO`:
  `V_△(x) - (3 + (3/4) H₂(x) + (15/8) H₃(x) + (9/64) H₄(x)) = O(‖x‖⁵)` as `x → 0`.

## Source correspondence

* `counterexample.tex` (Section 2, L147–156, Lemma 1 proof L199–203).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27197

open Filter Function InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace

/-! #### 4.1 Triangle potential Taylor factorization and `O(‖x‖⁵)` expansion -/

/-- Open neighborhood of `{0} ×ˢ univ` where the rescaled triangle potential is analytic. -/
def triangleTaylorOpen : Set (ℝ × R3) :=
  {p : ℝ × R3 | p.1 ^ 2 * ‖p.2‖ ^ 2 < (1 / 9 : ℝ)}

lemma triangleTaylorOpen_def :
    triangleTaylorOpen = {p : ℝ × R3 | p.1 ^ 2 * ‖p.2‖ ^ 2 < (1 / 9 : ℝ)} := by
  unfold triangleTaylorOpen; rfl

@[simp]
lemma mem_triangleTaylorOpen_iff {p : ℝ × R3} :
    p ∈ triangleTaylorOpen ↔ p.1 ^ 2 * ‖p.2‖ ^ 2 < (1 / 9 : ℝ) := by
  rw [triangleTaylorOpen_def]; rfl

/-- `triangleTaylorOpen` is open in `ℝ × R3`. -/
theorem isOpen_triangleTaylorOpen : IsOpen triangleTaylorOpen :=
  isOpen_lt ((continuous_fst.pow 2).mul (continuous_snd.norm.pow 2)) continuous_const

/-- `(0, 0)` belongs to `triangleTaylorOpen`. -/
theorem zero_mem_triangleTaylorOpen : (0 : ℝ × R3) ∈ triangleTaylorOpen := by
  simp [triangleTaylorOpen_def]

/-- Every point `(0, X)` belongs to `triangleTaylorOpen`. -/
theorem zero_fst_mem_triangleTaylorOpen (X : R3) : (0, X) ∈ triangleTaylorOpen := by
  simp [triangleTaylorOpen_def]

private lemma norm_smul_lt_one_third_of_mem_triangleTaylorOpen {t : ℝ} {X : R3}
    (hp : (t, X) ∈ triangleTaylorOpen) : ‖t • X‖ < (1 / 3 : ℝ) := by
  rw [mem_triangleTaylorOpen_iff] at hp
  have hsq : ‖t • X‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith
  nlinarith [norm_nonneg (t • X)]

/-- Any `(t, X) ∈ triangleTaylorOpen` yields `t • X` disjoint from all triangle vertices
(hence in `triangleDomain`). -/
theorem triangleTaylorOpen_mem_triangleDomain {t : ℝ} {X : R3}
    (hp : (t, X) ∈ triangleTaylorOpen) : ∀ j : Fin 3, t • X ≠ triVertex j := by
  intro j hj
  have hlt := norm_smul_lt_one_third_of_mem_triangleTaylorOpen hp
  have hnorm1 : ‖triVertex j‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    exact triVertex_norm_sq j
  rw [hj, hnorm1] at hlt
  norm_num at hlt

private lemma norm_sq_smul_sub_triVertex (j : Fin 3) (t : ℝ) (X : R3) :
    ‖t • X - triVertex j‖ ^ 2 = 1 + (-2 * t * ⟪triVertex j, X⟫ + t ^ 2 * ‖X‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, triVertex_norm_sq j,
    real_inner_smul_left, real_inner_comm]
  ring

private lemma abs_inner_triVertex_le (j : Fin 3) (X : R3) :
    |⟪triVertex j, X⟫| ≤ ‖X‖ := by
  have h := abs_real_inner_le_norm (triVertex j) X
  have hnorm1 : ‖triVertex j‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    exact triVertex_norm_sq j
  simpa only [hnorm1, one_mul] using h

private lemma triU_gt_neg_one {t : ℝ} {X : R3} (hp : (t, X) ∈ triangleTaylorOpen) (j : Fin 3) :
    -1 < -2 * t * ⟪triVertex j, X⟫ + t ^ 2 * ‖X‖ ^ 2 := by
  have hlt : ‖t • X‖ < (1 / 3 : ℝ) := norm_smul_lt_one_third_of_mem_triangleTaylorOpen hp
  have habs : |t * ⟪triVertex j, X⟫| ≤ |t| * ‖X‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_inner_triVertex_le j X) (abs_nonneg t)
  have hprod : |t| * ‖X‖ < (1 / 3 : ℝ) := by
    simpa only [norm_smul, Real.norm_eq_abs] using hlt
  have h1 : t * ⟪triVertex j, X⟫ < (1 / 3 : ℝ) := (abs_lt.1 (habs.trans_lt hprod)).2
  nlinarith [sq_nonneg t, sq_nonneg ‖X‖]

private noncomputable def triPolyRem (t s n : ℝ) : ℝ :=
  (15 / 8 : ℝ) * s * n ^ 2 - (5 / 16 : ℝ) * t * n ^ 3 - (35 / 4 : ℝ) * s ^ 3 * n +
    (105 / 16 : ℝ) * t * s ^ 2 * n ^ 2 - (35 / 16 : ℝ) * t ^ 2 * s * n ^ 3 +
    (35 / 128 : ℝ) * t ^ 3 * n ^ 4

private lemma invSqrtTaylorPoly4_tri_scalar (t s n : ℝ) :
    invSqrtTaylorPoly4 (-2 * t * s + t ^ 2 * n) =
      1 + t * s + t ^ 2 * ((3 / 2 : ℝ) * s ^ 2 - (1 / 2 : ℝ) * n) +
        t ^ 3 * ((5 / 2 : ℝ) * s ^ 3 - (3 / 2 : ℝ) * s * n) +
        t ^ 4 * ((35 / 8 : ℝ) * s ^ 4 - (15 / 4 : ℝ) * s ^ 2 * n + (3 / 8 : ℝ) * n ^ 2) +
        t ^ 5 * triPolyRem t s n := by
  rw [invSqrtTaylorPoly4_def, triPolyRem]
  ring

private lemma triVertex_inner_power_sums (X : R3) :
    (∑ j : Fin 3, ⟪triVertex j, X⟫ = 0) ∧
      (∑ j : Fin 3, ⟪triVertex j, X⟫ ^ 2 = (3 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)) ∧
      (∑ j : Fin 3, ⟪triVertex j, X⟫ ^ 3 = (3 / 4 : ℝ) * harmonicH3 X) ∧
      (∑ j : Fin 3, ⟪triVertex j, X⟫ ^ 4 = (9 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) ^ 2) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hquart : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; norm_num
  have hinner : ∀ a b c : ℝ, ⟪vec3 a b c, X⟫ = a * X 0 + b * X 1 + c * X 2 := fun a b c ↦ by
    conv_lhs => rw [← vec3_eta X]
    exact inner_vec3 a b c (X 0) (X 1) (X 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three, triVertex_zero, triVertex_one, triVertex_two]
    simp only [hinner]
    ring
  · rw [Fin.sum_univ_three, triVertex_zero, triVertex_one, triVertex_two]
    simp only [hinner]
    ring_nf
    rw [hsq]
    ring
  · rw [Fin.sum_univ_three, harmonicH3_def, triVertex_zero, triVertex_one, triVertex_two]
    simp only [hinner]
    ring_nf
    rw [hsq]
    ring
  · rw [Fin.sum_univ_three, triVertex_zero, triVertex_one, triVertex_two]
    simp only [hinner]
    ring_nf
    rw [hsq, hquart]
    ring

private lemma sum_invSqrtTaylorPoly4_tri (t : ℝ) (X : R3) :
    ∑ j : Fin 3, invSqrtTaylorPoly4 (-2 * t * ⟪triVertex j, X⟫ + t ^ 2 * ‖X‖ ^ 2) =
      3 + (3 / 4 : ℝ) * t ^ 2 * harmonicH2 X + (15 / 8 : ℝ) * t ^ 3 * harmonicH3 X +
        (9 / 64 : ℝ) * t ^ 4 * harmonicH4 X +
        t ^ 5 * ∑ j : Fin 3, triPolyRem t ⟪triVertex j, X⟫ (‖X‖ ^ 2) := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := triVertex_inner_power_sums X
  have heach : ∀ j : Fin 3,
      invSqrtTaylorPoly4 (-2 * t * ⟪triVertex j, X⟫ + t ^ 2 * ‖X‖ ^ 2) =
        1 + t * ⟪triVertex j, X⟫ +
          t ^ 2 * ((3 / 2 : ℝ) * ⟪triVertex j, X⟫ ^ 2 - (1 / 2 : ℝ) * ‖X‖ ^ 2) +
          t ^ 3 * ((5 / 2 : ℝ) * ⟪triVertex j, X⟫ ^ 3 -
            (3 / 2 : ℝ) * ⟪triVertex j, X⟫ * ‖X‖ ^ 2) +
          t ^ 4 * ((35 / 8 : ℝ) * ⟪triVertex j, X⟫ ^ 4 -
            (15 / 4 : ℝ) * ⟪triVertex j, X⟫ ^ 2 * ‖X‖ ^ 2 + (3 / 8 : ℝ) * (‖X‖ ^ 2) ^ 2) +
          t ^ 5 * triPolyRem t ⟪triVertex j, X⟫ (‖X‖ ^ 2) := fun j ↦
    invSqrtTaylorPoly4_tri_scalar t ⟪triVertex j, X⟫ (‖X‖ ^ 2)
  simp only [heach, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [hs1, hs2, hs3, hs4, r3_norm_sq X, harmonicH2_def, harmonicH4_def]
  ring

/-- Real-analytic order-4 Taylor factorization of `p ↦ trianglePotential (p.1 • p.2) - 3` on
`triangleTaylorOpen`. -/
theorem exists_analyticOnNhd_trianglePotential_expansion :
    ∃ R : ℝ × R3 → ℝ, AnalyticOnNhd ℝ R triangleTaylorOpen ∧
      ∀ p ∈ triangleTaylorOpen,
        trianglePotential (p.1 • p.2) - 3 =
          (3 / 4 : ℝ) * p.1 ^ 2 * harmonicH2 p.2 + (15 / 8 : ℝ) * p.1 ^ 3 * harmonicH3 p.2 +
            (9 / 64 : ℝ) * p.1 ^ 4 * harmonicH4 p.2 + p.1 ^ 5 * R p := by
  obtain ⟨R4, hR4_an, hR4_eq⟩ := exists_analyticOnNhd_inv_sqrt_one_add_order4
  let s : Fin 3 → ℝ × R3 → ℝ := fun j p ↦ ⟪triVertex j, p.2⟫
  let u : Fin 3 → ℝ × R3 → ℝ := fun j p ↦ -2 * p.1 * s j p + p.1 ^ 2 * ‖p.2‖ ^ 2
  let R : ℝ × R3 → ℝ := fun p ↦
    ∑ j : Fin 3,
      (triPolyRem p.1 (s j p) (‖p.2‖ ^ 2) + (-2 * s j p + p.1 * ‖p.2‖ ^ 2) ^ 5 * R4 (u j p))
  have hs_an (j : Fin 3) : AnalyticOnNhd ℝ (s j) Set.univ := fun p _ ↦
    ((innerSL ℝ (triVertex j)).analyticAt p.2).comp_of_eq analyticAt_snd rfl
  have hu_an (j : Fin 3) : AnalyticOnNhd ℝ (u j) Set.univ :=
    ((analyticOnNhd_const.mul analyticOnNhd_prod_fst_real).mul (hs_an j)).add
      ((analyticOnNhd_prod_fst_real.pow 2).mul analyticOnNhd_prod_norm_sq)
  have hR_an : AnalyticOnNhd ℝ R triangleTaylorOpen := by
    intro p hp
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
    have hrem_an : AnalyticAt ℝ (fun q : ℝ × R3 ↦ triPolyRem q.1 (s j q) (‖q.2‖ ^ 2)) p := by
      have hf := analyticOnNhd_prod_fst_real p trivial
      have hsj := hs_an j p trivial
      have hn := analyticOnNhd_prod_norm_sq p trivial
      simp only [triPolyRem]
      exact ((((((analyticAt_const.mul hsj).mul (hn.pow 2)).sub
        ((analyticAt_const.mul hf).mul (hn.pow 3))).sub
        ((analyticAt_const.mul (hsj.pow 3)).mul hn)).add
        (((analyticAt_const.mul hf).mul (hsj.pow 2)).mul (hn.pow 2))).sub
        (((analyticAt_const.mul (hf.pow 2)).mul hsj).mul (hn.pow 3))).add
        ((analyticAt_const.mul (hf.pow 3)).mul (hn.pow 4))
    have hR4_comp : AnalyticAt ℝ (fun q : ℝ × R3 ↦ R4 (u j q)) p :=
      (hR4_an (u j p) (triU_gt_neg_one hp j)).comp (hu_an j p trivial)
    have hfac_an : AnalyticAt ℝ (fun q : ℝ × R3 ↦ (-2 * s j q + q.1 * ‖q.2‖ ^ 2) ^ 5) p :=
      ((analyticAt_const.mul (hs_an j p trivial)).add
        ((analyticOnNhd_prod_fst_real p trivial).mul
          (analyticOnNhd_prod_norm_sq p trivial))).pow 5
    exact hrem_an.add (hfac_an.mul hR4_comp)
  refine ⟨R, hR_an, fun ⟨t, X⟩ hp ↦ ?_⟩
  have hpot : trianglePotential (t • X) =
      ∑ j : Fin 3, (Real.sqrt (1 + u j (t, X)))⁻¹ := by
    rw [trianglePotential_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div, ← Real.sqrt_sq (norm_nonneg _), norm_sq_smul_sub_triVertex]
  rw [hpot]
  simp_rw [hR4_eq, Finset.sum_add_distrib]
  rw [sum_invSqrtTaylorPoly4_tri]
  have htail : ∑ j : Fin 3, u j (t, X) ^ 5 * R4 (u j (t, X)) =
      t ^ 5 * ∑ j : Fin 3, (-2 * s j (t, X) + t * ‖X‖ ^ 2) ^ 5 * R4 (u j (t, X)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [u]
    ring
  rw [htail]
  simp only [R, s, Finset.sum_add_distrib]
  ring

/-- Order-4 Taylor expansion of `trianglePotential` around the origin (`O(‖x‖⁵)`). -/
theorem trianglePotential_order4_isBigO :
    (fun x : R3 ↦ trianglePotential x -
      (3 + (3 / 4 : ℝ) * harmonicH2 x + (15 / 8 : ℝ) * harmonicH3 x +
        (9 / 64 : ℝ) * harmonicH4 x)) =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 5 := by
  obtain ⟨R4, hR4_an, hR4_eq⟩ := exists_analyticOnNhd_inv_sqrt_one_add_order4
  have hcont : ContinuousOn R4 (Metric.closedBall (0 : ℝ) (1 / 2)) :=
    hR4_an.continuousOn.mono fun u hu ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hu
      rw [Set.mem_Ioi]
      linarith [(abs_le.1 hu).1]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (1 / 2)).exists_bound_of_continuousOn hcont
  let C : ℝ := 3 * ((2555 / 128 : ℝ) + 243 * M)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : R3) (by norm_num : (0 : ℝ) < 1 / 6)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx1 : ‖x‖ ≤ 1 := by linarith [norm_nonneg x]
  have hpot : trianglePotential x =
      ∑ j : Fin 3, (Real.sqrt (1 + (-2 * (1 : ℝ) * ⟪triVertex j, x⟫ +
        (1 : ℝ) ^ 2 * ‖x‖ ^ 2)))⁻¹ := by
    rw [trianglePotential_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := norm_sq_smul_sub_triVertex j 1 x
    rw [one_smul] at h1
    rw [one_div, ← Real.sqrt_sq (norm_nonneg _), h1]
  rw [hpot]
  simp_rw [hR4_eq]
  rw [Finset.sum_add_distrib, sum_invSqrtTaylorPoly4_tri]
  have hdiff : (3 + (3 / 4 : ℝ) * 1 ^ 2 * harmonicH2 x +
      (15 / 8 : ℝ) * 1 ^ 3 * harmonicH3 x + (9 / 64 : ℝ) * 1 ^ 4 * harmonicH4 x +
      1 ^ 5 * ∑ j : Fin 3, triPolyRem 1 ⟪triVertex j, x⟫ (‖x‖ ^ 2) +
      ∑ j : Fin 3, (-2 * 1 * ⟪triVertex j, x⟫ + 1 ^ 2 * ‖x‖ ^ 2) ^ 5 *
        R4 (-2 * 1 * ⟪triVertex j, x⟫ + 1 ^ 2 * ‖x‖ ^ 2)) -
      (3 + (3 / 4 : ℝ) * harmonicH2 x + (15 / 8 : ℝ) * harmonicH3 x +
        (9 / 64 : ℝ) * harmonicH4 x) =
      ∑ j : Fin 3, (triPolyRem 1 ⟪triVertex j, x⟫ (‖x‖ ^ 2) +
        (-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2) ^ 5 *
          R4 (-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2)) := by
    simp only [one_pow, one_mul, mul_one]
    rw [Finset.sum_add_distrib]
    ring
  rw [hdiff]
  have hterm (j : Fin 3) :
      ‖triPolyRem 1 ⟪triVertex j, x⟫ (‖x‖ ^ 2) +
        (-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2) ^ 5 * R4 (-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2)‖ ≤
        ((2555 / 128 : ℝ) + 243 * M) * ‖x‖ ^ 5 := by
    have hs := abs_inner_triVertex_le j x
    have hn : 0 ≤ ‖x‖ := norm_nonneg x
    have hu_abs : |-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2| ≤ 3 * ‖x‖ := by
      calc |-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2|
          ≤ |-2 * ⟪triVertex j, x⟫| + |‖x‖ ^ 2| := abs_add_le _ _
        _ = 2 * |⟪triVertex j, x⟫| + ‖x‖ ^ 2 := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (sq_nonneg ‖x‖)]
        _ ≤ 2 * ‖x‖ + ‖x‖ * 1 := by nlinarith [sq_nonneg ‖x‖]
        _ = 3 * ‖x‖ := by ring
    have hu_mem : -2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2 ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      linarith
    have hR4_bd : |R4 (-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2)| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM _ hu_mem
    have hpow6 : ‖x‖ ^ 6 ≤ ‖x‖ ^ 5 := by
      calc ‖x‖ ^ 6 = ‖x‖ ^ 5 * ‖x‖ := by ring
        _ ≤ ‖x‖ ^ 5 * 1 := mul_le_mul_of_nonneg_left hx1 (pow_nonneg hn 5)
        _ = ‖x‖ ^ 5 := mul_one _
    have hpow7 : ‖x‖ ^ 7 ≤ ‖x‖ ^ 5 := by
      have hsq1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith
      calc ‖x‖ ^ 7 = ‖x‖ ^ 5 * ‖x‖ ^ 2 := by ring
        _ ≤ ‖x‖ ^ 5 * 1 := mul_le_mul_of_nonneg_left hsq1 (pow_nonneg hn 5)
        _ = ‖x‖ ^ 5 := mul_one _
    have hpow8 : ‖x‖ ^ 8 ≤ ‖x‖ ^ 5 := by
      have hcb1 : ‖x‖ ^ 3 ≤ 1 := by nlinarith
      calc ‖x‖ ^ 8 = ‖x‖ ^ 5 * ‖x‖ ^ 3 := by ring
        _ ≤ ‖x‖ ^ 5 * 1 := mul_le_mul_of_nonneg_left hcb1 (pow_nonneg hn 5)
        _ = ‖x‖ ^ 5 := mul_one _
    have hrem : |triPolyRem 1 ⟪triVertex j, x⟫ (‖x‖ ^ 2)| ≤ (2555 / 128 : ℝ) * ‖x‖ ^ 5 := by
      have h1 : |⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 2| ≤ ‖x‖ ^ 5 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (‖x‖ ^ 2))]
        nlinarith [pow_nonneg hn 4]
      have h2 : |⟪triVertex j, x⟫ ^ 3 * ‖x‖ ^ 2| ≤ ‖x‖ ^ 5 := by
        rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg ‖x‖)]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs 3)
          (sq_nonneg _)) (by ring_nf; rfl)
      have h3 : |⟪triVertex j, x⟫ ^ 2 * (‖x‖ ^ 2) ^ 2| ≤ ‖x‖ ^ 6 := by
        rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (‖x‖ ^ 2))]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs 2)
          (sq_nonneg _)) (by ring_nf; rfl)
      have h4 : |⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 3| ≤ ‖x‖ ^ 7 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg ‖x‖) 3)]
        nlinarith [pow_nonneg hn 6]
      have ht1 : |(15 / 8 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 2)| ≤ (15 / 8 : ℝ) * ‖x‖ ^ 5 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)]
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      have ht2 : |-(5 / 16 : ℝ) * ‖x‖ ^ 6| ≤ (5 / 16 : ℝ) * ‖x‖ ^ 5 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 16),
          abs_of_nonneg (pow_nonneg hn 6)]
        exact mul_le_mul_of_nonneg_left hpow6 (by norm_num)
      have ht3 : |-(35 / 4 : ℝ) * (⟪triVertex j, x⟫ ^ 3 * ‖x‖ ^ 2)| ≤ (35 / 4 : ℝ) * ‖x‖ ^ 5 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 4)]
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      have ht4 : |(105 / 16 : ℝ) * (⟪triVertex j, x⟫ ^ 2 * (‖x‖ ^ 2) ^ 2)| ≤
          (105 / 16 : ℝ) * ‖x‖ ^ 5 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 16)]
        exact mul_le_mul_of_nonneg_left (h3.trans hpow6) (by norm_num)
      have ht5 : |-(35 / 16 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 3)| ≤
          (35 / 16 : ℝ) * ‖x‖ ^ 5 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 16)]
        exact mul_le_mul_of_nonneg_left (h4.trans hpow7) (by norm_num)
      have ht6 : |(35 / 128 : ℝ) * ‖x‖ ^ 8| ≤ (35 / 128 : ℝ) * ‖x‖ ^ 5 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 128),
          abs_of_nonneg (pow_nonneg hn 8)]
        exact mul_le_mul_of_nonneg_left hpow8 (by norm_num)
      rw [triPolyRem]
      have hexp : (15 / 8 : ℝ) * ⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 2 -
          (5 / 16 : ℝ) * 1 * (‖x‖ ^ 2) ^ 3 - (35 / 4 : ℝ) * ⟪triVertex j, x⟫ ^ 3 * ‖x‖ ^ 2 +
          (105 / 16 : ℝ) * 1 * ⟪triVertex j, x⟫ ^ 2 * (‖x‖ ^ 2) ^ 2 -
          (35 / 16 : ℝ) * 1 ^ 2 * ⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 3 +
          (35 / 128 : ℝ) * 1 ^ 3 * (‖x‖ ^ 2) ^ 4 =
          (15 / 8 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 2) +
            (-(5 / 16 : ℝ) * ‖x‖ ^ 6) +
            (-(35 / 4 : ℝ) * (⟪triVertex j, x⟫ ^ 3 * ‖x‖ ^ 2)) +
            (105 / 16 : ℝ) * (⟪triVertex j, x⟫ ^ 2 * (‖x‖ ^ 2) ^ 2) +
            (-(35 / 16 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 3)) +
            (35 / 128 : ℝ) * ‖x‖ ^ 8 := by ring
      rw [hexp]
      linarith [abs_add_le ((15 / 8 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 2) +
        (-(5 / 16 : ℝ) * ‖x‖ ^ 6) + (-(35 / 4 : ℝ) * (⟪triVertex j, x⟫ ^ 3 * ‖x‖ ^ 2)) +
        (105 / 16 : ℝ) * (⟪triVertex j, x⟫ ^ 2 * (‖x‖ ^ 2) ^ 2) +
        (-(35 / 16 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 3))) ((35 / 128 : ℝ) * ‖x‖ ^ 8),
        abs_add_le ((15 / 8 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 2) +
        (-(5 / 16 : ℝ) * ‖x‖ ^ 6) + (-(35 / 4 : ℝ) * (⟪triVertex j, x⟫ ^ 3 * ‖x‖ ^ 2)) +
        (105 / 16 : ℝ) * (⟪triVertex j, x⟫ ^ 2 * (‖x‖ ^ 2) ^ 2))
        (-(35 / 16 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 3)),
        abs_add_le ((15 / 8 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 2) +
        (-(5 / 16 : ℝ) * ‖x‖ ^ 6) + (-(35 / 4 : ℝ) * (⟪triVertex j, x⟫ ^ 3 * ‖x‖ ^ 2)))
        ((105 / 16 : ℝ) * (⟪triVertex j, x⟫ ^ 2 * (‖x‖ ^ 2) ^ 2)),
        abs_add_le ((15 / 8 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 2) +
        (-(5 / 16 : ℝ) * ‖x‖ ^ 6)) (-(35 / 4 : ℝ) * (⟪triVertex j, x⟫ ^ 3 * ‖x‖ ^ 2)),
        abs_add_le ((15 / 8 : ℝ) * (⟪triVertex j, x⟫ * (‖x‖ ^ 2) ^ 2))
        (-(5 / 16 : ℝ) * ‖x‖ ^ 6)]
    have htail : |(-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2) ^ 5 * R4 (-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2)| ≤
        243 * M * ‖x‖ ^ 5 := by
      rw [abs_mul, abs_pow]
      have hpow5 : |-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2| ^ 5 ≤ (3 * ‖x‖) ^ 5 :=
        pow_le_pow_left₀ (abs_nonneg _) hu_abs 5
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hR4_bd
      calc |-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2| ^ 5 * |R4 (-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2)|
          ≤ (3 * ‖x‖) ^ 5 * M := mul_le_mul hpow5 hR4_bd (abs_nonneg _) (by positivity)
        _ = 243 * M * ‖x‖ ^ 5 := by ring
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 5)]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc ∑ j : Fin 3, ‖triPolyRem 1 ⟪triVertex j, x⟫ (‖x‖ ^ 2) +
        (-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2) ^ 5 * R4 (-2 * ⟪triVertex j, x⟫ + ‖x‖ ^ 2)‖
      ≤ ∑ _j : Fin 3, ((2555 / 128 : ℝ) + 243 * M) * ‖x‖ ^ 5 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = C * ‖x‖ ^ 5 := by simp [C]; ring

end Papers.arxiv_2607_27197
