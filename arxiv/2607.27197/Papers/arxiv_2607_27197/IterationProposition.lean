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

public import Papers.arxiv_2607_27197.AnalyticTaylor
public import Papers.arxiv_2607_27197.DeformedExpansion
public import Papers.arxiv_2607_27197.Phi0CriticalPoints
public import Papers.arxiv_2607_27197.Transversality
public import Papers.arxiv_2607_27197.TriangleEquilibria

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.Morse.CriticalPointContinuation

/-!
# Iterative Construction (Remark 3) and Proposition 1

This module formalizes the iterative axial-pair insertion of Remark 3,
proves Proposition 1 constructing `3 + 2m` positive point charges with finitely many critical
points, all nondegenerate, and at least `4 + 20m` in number for every `m : ℕ`, and establishes
the asymptotic critical-point-to-charge ratio of `10`.

## Main declarations

* `Papers.arxiv_2607_27197.remark_three_iteration_step`: single inductive step adding two
  symmetric axial charges `(0, 0, ±η)` of strength `α η³ - γ η⁵` to a `D₃ × ℤ₂`-symmetric
  configuration, preserving the order-4 Taylor expansion and producing `21` near-origin
  nondegenerate critical points together with `3 + 20m` persisted outer critical points.
* `Papers.arxiv_2607_27197.exists_iterated_configuration`: inductive construction for all
  `m : ℕ` yielding `3 + 2m` positive point charges with `4 + 20m` distinct nondegenerate critical
  points (of which `3 + 20m` are nonzero).
* `Papers.arxiv_2607_27197.proposition_one`: Proposition 1 — for every `m : ℕ`, there exists a
  configuration of `3 + 2m` distinct positive charges whose Coulomb potential is Morse on the
  complement of the charges with finitely many critical points and at least `4 + 20m` in number.
* `Papers.arxiv_2607_27197.proposition_one_asymptotic_ratio`: asymptotic critical-point-to-charge
  ratio `(4 + 20m) / (3 + 2m) → 10` as `m → ∞`.

## Source correspondence

* `counterexample.tex` (`arXiv:2607.27197v1`, Remark 3
  `\label{eq:Upotential}` at L327–341, Proposition 1 at L343–345, asymptotic ratio at L347).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27197

open Filter Function Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Auxiliary asymptotics, `Fin` indexing, and scaling helpers -/

private lemma harmonicH4_isBigO :
    harmonicH4 =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 4 := by
  refine Asymptotics.IsBigO.of_bound 35 (Filter.Eventually.of_forall fun x ↦ ?_)
  have hr2_nn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  have hr2_le : x 0 ^ 2 + x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [r3_norm_sq x]; linarith [sq_nonneg (x 2)]
  have hz2_le : x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [r3_norm_sq x]; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : (x 0 ^ 2 + x 1 ^ 2) ^ 2 ≤ ‖x‖ ^ 4 := by
    calc (x 0 ^ 2 + x 1 ^ 2) ^ 2 ≤ (‖x‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ hr2_nn hr2_le 2
      _ = ‖x‖ ^ 4 := by ring
  have h2 : (x 0 ^ 2 + x 1 ^ 2) * x 2 ^ 2 ≤ ‖x‖ ^ 4 := by
    calc (x 0 ^ 2 + x 1 ^ 2) * x 2 ^ 2 ≤ ‖x‖ ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul hr2_le hz2_le (sq_nonneg _) (sq_nonneg _)
      _ = ‖x‖ ^ 4 := by ring
  have h3 : x 2 ^ 4 ≤ ‖x‖ ^ 4 := by
    calc x 2 ^ 4 = (x 2 ^ 2) ^ 2 := by ring
      _ ≤ (‖x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hz2_le 2
      _ = ‖x‖ ^ 4 := by ring
  have habs : |harmonicH4 x| ≤ 35 * ‖x‖ ^ 4 := by
    rw [harmonicH4_def]
    refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith [h1, h2, h3, sq_nonneg (x 0 ^ 2 + x 1 ^ 2), sq_nonneg (x 2 ^ 2)]
    · nlinarith [h1, h2, h3, mul_nonneg hr2_nn (sq_nonneg (x 2))]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 4)]
  exact habs

private lemma norm_pow_isBigO_of_le {k : ℕ} (hk : 4 ≤ k) :
    (fun x : R3 ↦ ‖x‖ ^ k) =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 4 := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : R3) zero_lt_one] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 4), one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg x) hx.le hk

private lemma exists_fin20_ne_zero {f : Fin 21 → R3} (hf : Function.Injective f) :
    ∃ g : Fin 20 → Fin 21, Function.Injective g ∧ ∀ r : Fin 20, f (g r) ≠ 0 := by
  by_cases h : ∃ k₀ : Fin 21, f k₀ = 0
  · rcases h with ⟨k₀, hk₀⟩
    refine ⟨k₀.succAbove, k₀.succAbove_right_injective, fun r hr ↦ ?_⟩
    exact Fin.succAbove_ne k₀ r (hf (hr.trans hk₀.symm))
  · push Not at h
    exact ⟨Fin.castSucc, Fin.castSucc_injective 20, fun r ↦ h r.castSucc⟩

private noncomputable def extendAxialPos {n : ℕ} (a : Fin n → R3) (η : ℝ) : Fin (n + 2) → R3 :=
  fun i ↦
    if h : i.val < n then a ⟨i.val, h⟩
    else if i.val = n then axialPoint η 0
    else axialPoint η 1

private noncomputable def extendAxialCharge {n : ℕ} (q : Fin n → ℝ) (qη : ℝ) : Fin (n + 2) → ℝ :=
  fun i ↦ if h : i.val < n then q ⟨i.val, h⟩ else qη

private lemma norm_axialPoint {η : ℝ} (hη : 0 < η) (j : Fin 2) :
    ‖axialPoint η j‖ = η := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hη.le]
  fin_cases j
  · simp [axialPoint_zero]
  · simp [axialPoint_one]

private lemma axialPoint_zero_ne_one {η : ℝ} (hη : 0 < η) :
    axialPoint η 0 ≠ axialPoint η 1 := by
  intro h
  have h2 := congrArg (fun v : R3 ↦ v 2) h
  simp only [axialPoint_zero, axialPoint_one, vec3_apply_two] at h2
  linarith

private lemma coulombPotential_extendAxial {n : ℕ} (a : Fin n → R3) (q : Fin n → ℝ)
    (η qη : ℝ) (x : R3) :
    coulombPotential (extendAxialPos a η) (extendAxialCharge q qη) x =
      coulombPotential a q x + axialPotentialWith η qη x := by
  rw [coulombPotential_def, coulombPotential_def, axialPotentialWith_def,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
  have hsum :
      ∑ i : Fin n,
          extendAxialCharge q qη i.castSucc.castSucc /
            ‖x - extendAxialPos a η i.castSucc.castSucc‖ =
        ∑ i : Fin n, q i / ‖x - a i‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [extendAxialPos, extendAxialCharge, i.isLt]
  have hn : extendAxialPos a η (Fin.last n).castSucc = axialPoint η 0 ∧
      extendAxialCharge q qη (Fin.last n).castSucc = qη := by
    simp [extendAxialPos, extendAxialCharge]
  have hn1 : extendAxialPos a η (Fin.last (n + 1)) = axialPoint η 1 ∧
      extendAxialCharge q qη (Fin.last (n + 1)) = qη := by
    simp [extendAxialPos, extendAxialCharge]
  rw [hsum, hn.1, hn.2, hn1.1, hn1.2]

private lemma extendAxialPos_injective {n : ℕ} {a : Fin n → R3}
    (ha : Function.Injective a) {η : ℝ} (hη : 0 < η) (hnorm : ∀ i, η < ‖a i‖) :
    Function.Injective (extendAxialPos a η) := by
  intro i j hij
  simp only [extendAxialPos] at hij
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [hi, hj, ↓reduceDIte] at hij
    have hval := congrArg Fin.val (ha hij)
    exact Fin.ext hval
  · simp only [hi, hj, ↓reduceDIte] at hij
    split_ifs at hij
    · have h1 := hnorm ⟨i.val, hi⟩
      rw [hij, norm_axialPoint hη 0] at h1
      linarith
    · have h1 := hnorm ⟨i.val, hi⟩
      rw [hij, norm_axialPoint hη 1] at h1
      linarith
  · simp only [hi, hj, ↓reduceDIte] at hij
    split_ifs at hij
    · have h1 := hnorm ⟨j.val, hj⟩
      rw [← hij, norm_axialPoint hη 0] at h1
      linarith
    · have h1 := hnorm ⟨j.val, hj⟩
      rw [← hij, norm_axialPoint hη 1] at h1
      linarith
  · simp only [hi, hj, ↓reduceDIte] at hij
    by_cases hin : i.val = n <;> by_cases hjn : j.val = n
    · exact Fin.ext (hin.trans hjn.symm)
    · simp only [hin, hjn, ↓reduceIte] at hij
      exact absurd hij (axialPoint_zero_ne_one hη)
    · simp only [hin, hjn, ↓reduceIte] at hij
      exact absurd hij.symm (axialPoint_zero_ne_one hη)
    · exact Fin.ext (by omega)

private lemma extendAxialPos_ne_zero {n : ℕ} {a : Fin n → R3}
    (ha0 : ∀ i, a i ≠ 0) {η : ℝ} (hη : 0 < η) (i : Fin (n + 2)) :
    extendAxialPos a η i ≠ 0 := by
  simp only [extendAxialPos]
  split_ifs with h1 h2
  · exact ha0 ⟨i.val, h1⟩
  · intro h0
    have hn := norm_axialPoint hη 0
    rw [h0, norm_zero] at hn
    linarith
  · intro h0
    have hn := norm_axialPoint hη 1
    rw [h0, norm_zero] at hn
    linarith

private lemma extendAxialCharge_pos {n : ℕ} {q : Fin n → ℝ} (hq : ∀ i, 0 < q i)
    {qη : ℝ} (hqη : 0 < qη) (i : Fin (n + 2)) :
    0 < extendAxialCharge q qη i := by
  simp only [extendAxialCharge]
  split_ifs with h1
  · exact hq ⟨i.val, h1⟩
  · exact hqη

private lemma isNondegenerateCriticalPoint_of_rescaled {f g : R3 → ℝ} {c s k₀ : ℝ}
    (hc : c ≠ 0) (hs : s ≠ 0) {X : R3}
    (hg : TauCeti.IsNondegenerateCriticalPoint g X)
    (hf : ContDiffAt ℝ 2 f (c • X))
    (hev : g =ᶠ[𝓝 X] fun Y ↦ (f (c • Y) - k₀) / s) :
    TauCeti.IsNondegenerateCriticalPoint f (c • X) := by
  have h1 : TauCeti.IsNondegenerateCriticalPoint (fun Y ↦ s⁻¹ * (f (c • Y) + (-k₀))) X := by
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [hev] with Y hY
    rw [hY]
    ring
  have h2 : TauCeti.IsNondegenerateCriticalPoint (fun Y ↦ f (c • Y) + (-k₀)) X :=
    (isNondegenerateCriticalPoint_smul_iff (inv_ne_zero hs)).1 h1
  have h3 : TauCeti.IsNondegenerateCriticalPoint (fun Y ↦ f (c • Y)) X :=
    (TauCeti.isNondegenerateCriticalPoint_add_const_iff (-k₀)).1 h2
  let L : R3 ≃L[ℝ] R3 :=
    ContinuousLinearEquiv.equivOfInverse (c • ContinuousLinearMap.id ℝ R3)
      (c⁻¹ • ContinuousLinearMap.id ℝ R3)
      (fun v ↦ by simp [smul_smul, hc])
      (fun v ↦ by simp [smul_smul, hc])
  have hL_apply : ∀ Y : R3, L Y = c • Y := fun Y ↦ rfl
  have hinv : (fderiv ℝ (L : R3 → R3) X).IsInvertible := by
    rw [L.fderiv]
    exact ⟨L, rfl⟩
  have hcomp : TauCeti.IsNondegenerateCriticalPoint (f ∘ (L : R3 → R3)) X := h3
  exact (TauCeti.isNondegenerateCriticalPoint_comp_iff hf L.contDiff.contDiffAt hinv).1 hcomp

private lemma analyticAt_axialPotentialWith_param (α gam : ℝ) {x : R3} (hx : x ≠ 0) :
    AnalyticAt ℝ
      (fun p : ℝ × R3 ↦ axialPotentialWith p.1 (α * p.1 ^ 3 - gam * p.1 ^ 5) p.2) (0, x) := by
  have hfst : AnalyticAt ℝ (fun p : ℝ × R3 ↦ p.1) (0, x) := analyticAt_fst
  have hc0 : AnalyticAt ℝ (fun p : ℝ × R3 ↦ p.2 0) (0, x) :=
    analyticOnNhd_prod_coord 0 (0, x) trivial
  have hc1 : AnalyticAt ℝ (fun p : ℝ × R3 ↦ p.2 1) (0, x) :=
    analyticOnNhd_prod_coord 1 (0, x) trivial
  have hc2 : AnalyticAt ℝ (fun p : ℝ × R3 ↦ p.2 2) (0, x) :=
    analyticOnNhd_prod_coord 2 (0, x) trivial
  have hsq0_an : AnalyticAt ℝ (fun p : ℝ × R3 ↦ ‖p.2 - axialPoint p.1 0‖ ^ 2) (0, x) := by
    have heq : (fun p : ℝ × R3 ↦ ‖p.2 - axialPoint p.1 0‖ ^ 2) =
        fun p ↦ p.2 0 ^ 2 + p.2 1 ^ 2 + (p.2 2 - p.1) ^ 2 := by
      ext p
      rw [← vec3_eta p.2, axialPoint_zero, vec3_sub, norm_sq_vec3]
      simp
    rw [heq]
    exact ((hc0.pow 2).add (hc1.pow 2)).add ((hc2.sub hfst).pow 2)
  have hsq1_an : AnalyticAt ℝ (fun p : ℝ × R3 ↦ ‖p.2 - axialPoint p.1 1‖ ^ 2) (0, x) := by
    have heq : (fun p : ℝ × R3 ↦ ‖p.2 - axialPoint p.1 1‖ ^ 2) =
        fun p ↦ p.2 0 ^ 2 + p.2 1 ^ 2 + (p.2 2 + p.1) ^ 2 := by
      ext p
      rw [← vec3_eta p.2, axialPoint_one, vec3_sub, norm_sq_vec3]
      simp [sub_neg_eq_add]
    rw [heq]
    exact ((hc0.pow 2).add (hc1.pow 2)).add ((hc2.add hfst).pow 2)
  have ha0 : axialPoint 0 0 = 0 := by ext i; fin_cases i <;> simp [axialPoint_zero]
  have ha1 : axialPoint 0 1 = 0 := by ext i; fin_cases i <;> simp [axialPoint_one]
  have hp0 : 0 < ‖x - axialPoint 0 0‖ ^ 2 := by
    rw [ha0, sub_zero]; exact sq_pos_of_pos (norm_pos_iff.2 hx)
  have hp1 : 0 < ‖x - axialPoint 0 1‖ ^ 2 := by
    rw [ha1, sub_zero]; exact sq_pos_of_pos (norm_pos_iff.2 hx)
  have hi0 : AnalyticAt ℝ (fun q : ℝ × R3 ↦ (Real.sqrt (‖q.2 - axialPoint q.1 0‖ ^ 2))⁻¹)
      (0, x) :=
    (analyticAt_inv_sqrt hp0).comp_of_eq hsq0_an rfl
  have hi1 : AnalyticAt ℝ (fun q : ℝ × R3 ↦ (Real.sqrt (‖q.2 - axialPoint q.1 1‖ ^ 2))⁻¹)
      (0, x) :=
    (analyticAt_inv_sqrt hp1).comp_of_eq hsq1_an rfl
  have hq_an : AnalyticAt ℝ (fun q : ℝ × R3 ↦ α * q.1 ^ 3 - gam * q.1 ^ 5) (0, x) :=
    (analyticAt_const.mul (hfst.pow 3)).sub (analyticAt_const.mul (hfst.pow 5))
  refine (hq_an.mul (hi0.add hi1)).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.mul_apply, Pi.add_apply, axialPotentialWith_def, Real.sqrt_sq (norm_nonneg _),
    div_eq_mul_inv]
  ring

private lemma axialPotentialWith_order4_preserved {n : ℕ} {a : Fin n → R3} {q : Fin n → ℝ}
    {α β gam η : ℝ} (hη : 0 < η)
    (hU_exp : (fun x : R3 ↦ coulombPotential a q x -
        (coulombPotential a q 0 + α * harmonicH2 x + β * harmonicH3 x))
      =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 4) :
    let qη := α * η ^ 3 - gam * η ^ 5
    let Uη := coulombPotential (extendAxialPos a η) (extendAxialCharge q qη)
    (fun x : R3 ↦ Uη x - (Uη 0 + (gam * η ^ 2) * harmonicH2 x + β * harmonicH3 x))
      =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 4 := by
  intro qη Uη
  have hax_o6 := axialPotentialWith_order4_isBigO hη qη
  have hax_o4 := hax_o6.trans (norm_pow_isBigO_of_le (by norm_num : 4 ≤ 6))
  have hh4_o4 := harmonicH4_isBigO.const_mul_left (qη / (4 * η ^ 5))
  have hsum := (hU_exp.add hax_o4).add hh4_o4
  have hα_sub : α - qη / η ^ 3 = gam * η ^ 2 := by
    have hη3 : η ^ 3 ≠ 0 := pow_ne_zero 3 hη.ne'
    dsimp only [qη]
    field_simp [hη3]
    ring
  refine hsum.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Uη]
  rw [coulombPotential_extendAxial, coulombPotential_extendAxial, axialPotentialWith_zero hη qη,
    ← hα_sub]
  ring

/-! ### Section 1: Remark 3 Iterative Step and Inductive Configuration Family -/

/-- Remark 3 iterative step: given a `D₃ × ℤ₂`-symmetric positive-charge
configuration of `3 + 2m` points containing the equilateral triangle vertices, with positive Taylor
coefficients `α, β > 0` at `0` and `3 + 20m` distinct nonzero nondegenerate critical points, adding
a sufficiently small symmetric axial pair `(0, 0, ±η)` with charge `α η³ - γ η⁵` produces
`3 + 2(m + 1)` non-coplanar positive charges with the same symmetry, preserved order-4 expansion
`(γ η² > 0, β > 0)`, `4 + 20(m + 1)` distinct nondegenerate critical points, and `3 + 20(m + 1)`
distinct nonzero nondegenerate critical points. -/
theorem remark_three_iteration_step (m : ℕ)
    {a : Fin (3 + 2 * m) → R3} {q : Fin (3 + 2 * m) → ℝ} {α β : ℝ}
    {pts_nz : Fin (3 + 20 * m) → R3}
    (ha_inj : Function.Injective a)
    (ha_ne0 : ∀ i, a i ≠ 0)
    (ha_tri : a ⟨0, by omega⟩ = triVertex 0 ∧ a ⟨1, by omega⟩ = triVertex 1 ∧
      a ⟨2, by omega⟩ = triVertex 2)
    (hq_pos : ∀ i, 0 < q i)
    (hα : 0 < α) (hβ : 0 < β)
    (hU_exp : (fun x : R3 ↦ coulombPotential a q x -
        (coulombPotential a q 0 + α * harmonicH2 x + β * harmonicH3 x))
      =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 4)
    (hpts_inj : Function.Injective pts_nz)
    (hpts_ne0 : ∀ k, pts_nz k ≠ 0)
    (hpts_dom : ∀ k, pts_nz k ∉ Set.range a)
    (hpts_nd : ∀ k, TauCeti.IsNondegenerateCriticalPoint (coulombPotential a q) (pts_nz k))
    (hsym_rot : ∀ x, coulombPotential a q (rotTwoPiThird x) = coulombPotential a q x)
    (hsym_y : ∀ x, coulombPotential a q (reflectY x) = coulombPotential a q x)
    (hsym_z : ∀ x, coulombPotential a q (reflectZ x) = coulombPotential a q x) :
    ∃ (a' : Fin (3 + 2 * (m + 1)) → R3) (q' : Fin (3 + 2 * (m + 1)) → ℝ)
      (α' β' : ℝ) (pts_nz' : Fin (3 + 20 * (m + 1)) → R3)
      (pts_all' : Fin (4 + 20 * (m + 1)) → R3),
      Function.Injective a' ∧
      (∀ i, a' i ≠ 0) ∧
      (a' ⟨0, by omega⟩ = triVertex 0 ∧ a' ⟨1, by omega⟩ = triVertex 1 ∧
        a' ⟨2, by omega⟩ = triVertex 2) ∧
      HasFourNonCoplanar a' ∧
      (∀ i, 0 < q' i) ∧
      (0 < α' ∧ 0 < β') ∧
      ((fun x : R3 ↦ coulombPotential a' q' x -
          (coulombPotential a' q' 0 + α' * harmonicH2 x + β' * harmonicH3 x))
        =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 4) ∧
      (Function.Injective pts_nz' ∧ (∀ k, pts_nz' k ≠ 0) ∧
        (∀ k, pts_nz' k ∉ Set.range a') ∧
        (∀ k, TauCeti.IsNondegenerateCriticalPoint (coulombPotential a' q') (pts_nz' k))) ∧
      (Function.Injective pts_all' ∧ (∀ k, pts_all' k ∉ Set.range a') ∧
        (∀ k, TauCeti.IsNondegenerateCriticalPoint (coulombPotential a' q') (pts_all' k))) ∧
      ((∀ x, coulombPotential a' q' (rotTwoPiThird x) = coulombPotential a' q' x) ∧
        (∀ x, coulombPotential a' q' (reflectY x) = coulombPotential a' q' x) ∧
        (∀ x, coulombPotential a' q' (reflectZ x) = coulombPotential a' q' x)) := by
  let lam : ℝ := 2 * β / (5 * α)
  let gam : ℝ := β ^ 2 / (30 * α)
  have hlam : 0 < lam := by positivity
  have hgam : 0 < gam := by positivity
  -- Positive radius `ρ` separating `0` from all existing charges `a i`.
  have hne_a : (Finset.univ : Finset (Fin (3 + 2 * m))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let ρ : ℝ := Finset.univ.inf' hne_a (fun i ↦ ‖a i‖)
  have hρ_le : ∀ i, ρ ≤ ‖a i‖ := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  have hρ_pos : 0 < ρ :=
    (Finset.lt_inf'_iff hne_a).2 fun i _ ↦ norm_pos_iff.2 (ha_ne0 i)
  have hU_an : AnalyticOnNhd ℝ (coulombPotential a q) (Metric.ball 0 ρ) := by
    intro x hx
    refine analyticAt_coulombPotential a q fun i hi ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, hi] at hx
    linarith [hρ_le i]
  -- Rescaled analytic expansion near `0` producing the 21 inner nondegenerate critical points.
  obtain ⟨W, hW_open, hW0, hW_prop, Ψ, hΨ_an, hΨ_eq⟩ :=
    exists_analyticOnNhd_rescaled_pair_expansion (lam := lam) (gam := gam) hρ_pos hU_an hU_exp
  let F_in : ℝ × R3 → ℝ := fun p ↦ rescaledPhi0 α β lam gam p.2 + p.1 * Ψ p
  have hFin_crit : ∀ k : Fin 21,
      TauCeti.IsNondegenerateCriticalPoint (fun X ↦ F_in (0, X)) (phi0CritPt k) := by
    intro k
    have heq : (fun X ↦ F_in (0, X)) = rescaledPhi0 α β lam gam := by
      ext X; simp [F_in]
    rw [heq]
    have hmem : phi0CritPt k ∈
        {X : R3 | fderiv ℝ (rescaledPhi0 α β lam gam) X = 0} := by
      rw [rescaledPhi0_criticalPoints_eq hα hβ]
      exact ⟨k, rfl⟩
    exact (TauCeti.hasNondegenerateCriticalPointsOn_iff.1
      (rescaledPhi0_hasNondegenerateCriticalPoints hα hβ)) (Set.mem_univ _) hmem
  have hFin_cd : ∀ k : Fin 21, ContDiffAt ℝ 3 F_in (0, phi0CritPt k) := by
    intro k
    have hh2 : AnalyticAt ℝ (fun p : ℝ × R3 ↦ harmonicH2 p.2) (0, phi0CritPt k) :=
      (analyticOnNhd_harmonicH2 (phi0CritPt k) trivial).comp_of_eq analyticAt_snd rfl
    have hh3 : AnalyticAt ℝ (fun p : ℝ × R3 ↦ harmonicH3 p.2) (0, phi0CritPt k) :=
      (analyticOnNhd_harmonicH3 (phi0CritPt k) trivial).comp_of_eq analyticAt_snd rfl
    have hh4 : AnalyticAt ℝ (fun p : ℝ × R3 ↦ harmonicH4 p.2) (0, phi0CritPt k) :=
      (analyticOnNhd_harmonicH4 (phi0CritPt k) trivial).comp_of_eq analyticAt_snd rfl
    have hres : AnalyticAt ℝ (fun p : ℝ × R3 ↦ rescaledPhi0 α β lam gam p.2) (0, phi0CritPt k) := by
      have heq : (fun p : ℝ × R3 ↦ rescaledPhi0 α β lam gam p.2) =
          fun p ↦ gam * lam ^ 2 * harmonicH2 p.2 + β * lam ^ 3 * harmonicH3 p.2 +
            (1 / 4 : ℝ) * α * lam ^ 4 * harmonicH4 p.2 :=
        funext fun p ↦ rescaledPhi0_def α β lam gam p.2
      rw [heq]
      exact ((analyticAt_const.mul hh2).add (analyticAt_const.mul hh3)).add
        (analyticAt_const.mul hh4)
    have hF_an : AnalyticAt ℝ F_in (0, phi0CritPt k) :=
      hres.add ((analyticOnNhd_prod_fst_real (0, phi0CritPt k) trivial).mul
        (hΨ_an (0, phi0CritPt k) (hW0 (phi0CritPt k))))
    exact hF_an.contDiffAt.of_le le_top
  obtain ⟨ψ_in, W_in, hW_in, hψ_in0, hψ_in_cont, hψ_in_inj, hψ_in_nd⟩ :=
    exists_fin_criticalPoint_continuation phi0CritPt_injective hFin_crit hFin_cd
  -- Separation radius `r_sep` between the 21 inner critical points and the `3 + 20m` outer ones.
  have hne_pts : (Finset.univ : Finset (Fin (3 + 20 * m))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let r_sep : ℝ := (Finset.univ.inf' hne_pts (fun j ↦ ‖pts_nz j‖)) / 2
  have hr_sep_pos : 0 < r_sep :=
    half_pos ((Finset.lt_inf'_iff hne_pts).2 fun j _ ↦ norm_pos_iff.2 (hpts_ne0 j))
  have hr_sep_lt : ∀ j : Fin (3 + 20 * m), r_sep < ‖pts_nz j‖ := by
    intro j
    have hle : Finset.univ.inf' hne_pts (fun l ↦ ‖pts_nz l‖) ≤ ‖pts_nz j‖ :=
      Finset.inf'_le _ (Finset.mem_univ j)
    dsimp only [r_sep] at hr_sep_pos ⊢
    linarith
  -- Persistence of the `3 + 20m` outer nondegenerate critical points away from `0`.
  let Ω_out : Set R3 := (Set.range a)ᶜ ∩ {x : R3 | r_sep < ‖x‖}
  have hΩ_open : IsOpen Ω_out :=
    (Set.finite_range a).isClosed.isOpen_compl.inter (isOpen_lt continuous_const continuous_norm)
  have hpts_Ω : ∀ j : Fin (3 + 20 * m), pts_nz j ∈ Ω_out :=
    fun j ↦ ⟨hpts_dom j, hr_sep_lt j⟩
  let H_out : ℝ × R3 → ℝ := fun p ↦
    coulombPotential a q p.2 + axialPotentialWith p.1 (α * p.1 ^ 3 - gam * p.1 ^ 5) p.2
  have hH_zero : (fun x : R3 ↦ H_out (0, x)) = coulombPotential a q := by
    ext x
    simp [H_out, axialPotentialWith_def]
  have hH_crit : ∀ j : Fin (3 + 20 * m),
      TauCeti.IsNondegenerateCriticalPoint (fun x ↦ H_out (0, x)) (pts_nz j) := by
    rw [hH_zero]
    exact hpts_nd
  have hH_cd : ∀ j : Fin (3 + 20 * m), ContDiffAt ℝ 3 H_out (0, pts_nz j) := by
    intro j
    have hx' : ∀ i, pts_nz j ≠ a i := fun i h ↦ hpts_dom j ⟨i, h.symm⟩
    have h1 : AnalyticAt ℝ (fun p : ℝ × R3 ↦ coulombPotential a q p.2) (0, pts_nz j) :=
      (analyticAt_coulombPotential a q hx').comp_of_eq analyticAt_snd rfl
    have h2 := analyticAt_axialPotentialWith_param α gam (hpts_ne0 j)
    exact (h1.add h2).contDiffAt.of_le le_top
  obtain ⟨ψ_out, W_out, hW_out, -, -, hψ_out_inj, hψ_out_Ω, hψ_out_nd⟩ :=
    exists_fin_criticalPoint_continuation_mem_open hΩ_open hpts_Ω hpts_inj hH_crit hH_cd
  -- Collect all smallness conditions on `η` into one neighborhood of `0 : ℝ`.
  have hsq_tend : Tendsto (fun η : ℝ ↦ η ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
      (continuous_pow 2 : Continuous fun η : ℝ ↦ η ^ 2).continuousAt (x := (0 : ℝ)).tendsto
  have hev_Win : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), η ^ 2 ∈ W_in := hsq_tend.eventually hW_in
  have hev_W : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), ∀ k : Fin 21, (η ^ 2, ψ_in k (η ^ 2)) ∈ W := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    have hc : ContinuousAt (fun t : ℝ ↦ (t, ψ_in k t)) 0 := continuousAt_id.prodMk (hψ_in_cont k)
    have hmem0 : (0, ψ_in k 0) ∈ W := by rw [hψ_in0 k]; exact hW0 (phi0CritPt k)
    exact hsq_tend.eventually (hc.eventually (hW_open.mem_nhds hmem0))
  have hev_inner_rad :
      ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), ∀ k : Fin 21, ‖(lam * η ^ 2) • ψ_in k (η ^ 2)‖ < r_sep := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    have hc : ContinuousAt (fun t : ℝ ↦ ‖(lam * t) • ψ_in k t‖) 0 :=
      (((continuousAt_const.mul continuousAt_id).smul (hψ_in_cont k)).norm)
    have h0 : ‖(lam * (0 : ℝ)) • ψ_in k 0‖ < r_sep := by simpa using hr_sep_pos
    exact hsq_tend.eventually (hc.eventually (Iio_mem_nhds h0))
  have hev_Wout : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), η ∈ W_out := hW_out
  have hev_ρ : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), η < ρ := Iio_mem_nhds hρ_pos
  have hev_rsep : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), η < r_sep := Iio_mem_nhds hr_sep_pos
  have hev_qpos : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), gam * η ^ 2 < α := by
    have hc : ContinuousAt (fun η : ℝ ↦ gam * η ^ 2) 0 :=
      continuousAt_const.mul ((continuous_pow 2).continuousAt)
    exact hc.eventually (Iio_mem_nhds (by simpa using hα))
  have hall : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ),
      η ^ 2 ∈ W_in ∧ (∀ k : Fin 21, (η ^ 2, ψ_in k (η ^ 2)) ∈ W) ∧
      (∀ k : Fin 21, ‖(lam * η ^ 2) • ψ_in k (η ^ 2)‖ < r_sep) ∧
      η ∈ W_out ∧ η < ρ ∧ η < r_sep ∧ gam * η ^ 2 < α :=
    hev_Win.and (hev_W.and (hev_inner_rad.and
      (hev_Wout.and (hev_ρ.and (hev_rsep.and hev_qpos)))))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hall
  let η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ_pos
  have hη_dist : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη]
    dsimp only [η]
    linarith
  obtain ⟨hη_Win, hη_W, hη_rad, hη_Wout, hη_ρ, hη_rsep, hη_gam⟩ := hδ hη_dist
  -- Build the extended configuration `(a', q')` of `3 + 2(m + 1)` charges.
  let qη : ℝ := α * η ^ 3 - gam * η ^ 5
  have hqη_pos : 0 < qη := by
    have hfac : qη = η ^ 3 * (α - gam * η ^ 2) := by dsimp only [qη]; ring
    rw [hfac]
    exact mul_pos (pow_pos hη 3) (by linarith)
  let a' : Fin (3 + 2 * (m + 1)) → R3 := extendAxialPos a η
  let q' : Fin (3 + 2 * (m + 1)) → ℝ := extendAxialCharge q qη
  have hnorm_a : ∀ i, η < ‖a i‖ := fun i ↦ lt_of_lt_of_le hη_ρ (hρ_le i)
  have ha'_inj : Function.Injective a' := extendAxialPos_injective ha_inj hη hnorm_a
  have ha'_ne0 : ∀ i, a' i ≠ 0 := extendAxialPos_ne_zero ha_ne0 hη
  have ha'_tri : a' ⟨0, by omega⟩ = triVertex 0 ∧ a' ⟨1, by omega⟩ = triVertex 1 ∧
      a' ⟨2, by omega⟩ = triVertex 2 := by
    have h0 : 0 < Nat.add 3 (Nat.mul 2 m) := show 0 < 3 + 2 * m by omega
    have h1 : 1 < Nat.add 3 (Nat.mul 2 m) := show 1 < 3 + 2 * m by omega
    have h2 : 2 < Nat.add 3 (Nat.mul 2 m) := show 2 < 3 + 2 * m by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [a', extendAxialPos, h0, ↓reduceDIte]; exact ha_tri.1
    · simp only [a', extendAxialPos, h1, ↓reduceDIte]; exact ha_tri.2.1
    · simp only [a', extendAxialPos, h2, ↓reduceDIte]; exact ha_tri.2.2
  have ha'_nc : HasFourNonCoplanar a' := by
    refine hasFourNonCoplanar_of_contains_tri_and_axial
      (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (i₂ := ⟨2, by omega⟩)
      (i₃ := ⟨3 + 2 * m, by omega⟩) ha'_tri.1 ha'_tri.2.1 ha'_tri.2.2 hη.ne' ?_
    simp [a', extendAxialPos, axialPoint_zero]
  have hq'_pos : ∀ i, 0 < q' i := extendAxialCharge_pos hq_pos hqη_pos
  have hU'_eq : ∀ x, coulombPotential a' q' x =
      coulombPotential a q x + axialPotentialWith η qη x :=
    coulombPotential_extendAxial a q η qη
  have hU'_exp :
      (fun x : R3 ↦ coulombPotential a' q' x -
          (coulombPotential a' q' 0 + (gam * η ^ 2) * harmonicH2 x + β * harmonicH3 x))
        =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 4 :=
    axialPotentialWith_order4_preserved hη hU_exp
  -- Verify the 21 inner critical points `y k = (lam * η²) • ψ_in k (η²)`.
  let c : ℝ := lam * η ^ 2
  have hc_pos : 0 < c := mul_pos hlam (sq_pos_of_pos hη)
  let y : Fin 21 → R3 := fun k ↦ c • ψ_in k (η ^ 2)
  have hy_inj : Function.Injective y := by
    intro k₁ k₂ hk
    exact hψ_in_inj (η ^ 2) hη_Win (smul_right_injective R3 hc_pos.ne' hk)
  have hy_dom : ∀ k : Fin 21, y k ∉ Set.range a' := by
    intro k ⟨i, hi⟩
    obtain ⟨hball, hne_ax⟩ := hW_prop hη (hη_W k)
    simp only [a', extendAxialPos] at hi
    split_ifs at hi with h1 h2
    · rw [Metric.mem_ball, dist_zero_right] at hball
      have hle := hρ_le ⟨i.val, h1⟩
      change ‖y k‖ < ρ at hball
      rw [← hi] at hball
      linarith
    · exact hne_ax 0 hi.symm
    · exact hne_ax 1 hi.symm
  have hy_nd :
      ∀ k : Fin 21, TauCeti.IsNondegenerateCriticalPoint (coulombPotential a' q') (y k) := by
    intro k
    have hcd : ContDiffAt ℝ 2 (coulombPotential a' q') (y k) :=
      contDiffAt_coulombPotential a' q' fun i hi ↦ hy_dom k ⟨i, hi.symm⟩
    have hev : (fun X ↦ F_in (η ^ 2, X)) =ᶠ[𝓝 (ψ_in k (η ^ 2))]
        fun X ↦ (coulombPotential a' q' (c • X) - coulombPotential a' q' 0) / η ^ 6 := by
      have hslice_open : IsOpen {X : R3 | (η ^ 2, X) ∈ W} :=
        hW_open.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hslice_open.mem_nhds (hη_W k)] with X hXW
      have hEq := hΨ_eq hη hXW
      rw [← hU'_eq (c • X), ← hU'_eq 0] at hEq
      exact hEq.symm
    exact isNondegenerateCriticalPoint_of_rescaled hc_pos.ne' (pow_ne_zero 6 hη.ne')
      (hψ_in_nd (η ^ 2) hη_Win k) hcd hev
  -- Verify the `3 + 20m` outer critical points `z j = ψ_out j η`.
  let z : Fin (3 + 20 * m) → R3 := fun j ↦ ψ_out j η
  have hz_inj : Function.Injective z := hψ_out_inj η hη_Wout
  have hz_rad : ∀ j, r_sep < ‖z j‖ := fun j ↦ (hψ_out_Ω η hη_Wout j).2
  have hz_ne0 : ∀ j, z j ≠ 0 := fun j h0 ↦ by
    have hlt := hz_rad j
    rw [h0, norm_zero] at hlt
    linarith [hr_sep_pos]
  have hz_dom : ∀ j, z j ∉ Set.range a' := by
    intro j ⟨i, hi⟩
    simp only [a', extendAxialPos] at hi
    split_ifs at hi with h1 h2
    · exact (hψ_out_Ω η hη_Wout j).1 ⟨⟨i.val, h1⟩, hi⟩
    · have hlt := hz_rad j
      rw [← hi, norm_axialPoint hη 0] at hlt
      linarith
    · have hlt := hz_rad j
      rw [← hi, norm_axialPoint hη 1] at hlt
      linarith
  have hz_nd : ∀ j, TauCeti.IsNondegenerateCriticalPoint (coulombPotential a' q') (z j) := by
    intro j
    have heq : (fun x ↦ H_out (η, x)) = coulombPotential a' q' :=
      funext fun x ↦ (hU'_eq x).symm
    have h := hψ_out_nd η hη_Wout j
    rwa [heq] at h
  have hy_ne_z : ∀ (k : Fin 21) (j : Fin (3 + 20 * m)), y k ≠ z j := by
    intro k j hEq
    have h1 := hη_rad k
    have h2 := hz_rad j
    change ‖y k‖ < r_sep at h1
    rw [hEq] at h1
    linarith
  -- Combine all `21 + (3 + 20m) = 4 + 20(m + 1)` critical points, and select `3 + 20(m + 1)`
  -- nonzero ones.
  let pts_all' : Fin (4 + 20 * (m + 1)) → R3 := fun idx ↦
    if h : idx.val < 21 then y ⟨idx.val, h⟩
    else z ⟨idx.val - 21, by omega⟩
  have hpts_all'_inj : Function.Injective pts_all' := by
    intro i j hij
    simp only [pts_all'] at hij
    by_cases hi : i.val < 21 <;> by_cases hj : j.val < 21
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hy_inj hij)
      exact Fin.ext hval
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij (hy_ne_z _ _)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm (hy_ne_z _ _)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hz_inj hij)
      dsimp only at hval
      exact Fin.ext (by omega)
  have hpts_all'_dom : ∀ idx, pts_all' idx ∉ Set.range a' := by
    intro idx
    simp only [pts_all']
    split_ifs with h
    · exact hy_dom _
    · exact hz_dom _
  have hpts_all'_nd : ∀ idx,
      TauCeti.IsNondegenerateCriticalPoint (coulombPotential a' q') (pts_all' idx) := by
    intro idx
    simp only [pts_all']
    split_ifs with h
    · exact hy_nd _
    · exact hz_nd _
  obtain ⟨ι, hι_inj, hι_ne0⟩ := exists_fin20_ne_zero hy_inj
  let pts_nz' : Fin (3 + 20 * (m + 1)) → R3 := fun idx ↦
    if h : idx.val < 20 then y (ι ⟨idx.val, h⟩)
    else z ⟨idx.val - 20, by omega⟩
  have hpts_nz'_inj : Function.Injective pts_nz' := by
    intro i j hij
    simp only [pts_nz'] at hij
    by_cases hi : i.val < 20 <;> by_cases hj : j.val < 20
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hι_inj (hy_inj hij))
      exact Fin.ext hval
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij (hy_ne_z _ _)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm (hy_ne_z _ _)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hz_inj hij)
      dsimp only at hval
      exact Fin.ext (by omega)
  have hpts_nz'_ne0 : ∀ idx, pts_nz' idx ≠ 0 := by
    intro idx
    simp only [pts_nz']
    split_ifs with h
    · exact hι_ne0 _
    · exact hz_ne0 _
  have hpts_nz'_dom : ∀ idx, pts_nz' idx ∉ Set.range a' := by
    intro idx
    simp only [pts_nz']
    split_ifs with h
    · exact hy_dom _
    · exact hz_dom _
  have hpts_nz'_nd : ∀ idx,
      TauCeti.IsNondegenerateCriticalPoint (coulombPotential a' q') (pts_nz' idx) := by
    intro idx
    simp only [pts_nz']
    split_ifs with h
    · exact hy_nd _
    · exact hz_nd _
  refine ⟨a', q', gam * η ^ 2, β, pts_nz', pts_all', ha'_inj, ha'_ne0, ha'_tri, ha'_nc, hq'_pos,
    ⟨mul_pos hgam (sq_pos_of_pos hη), hβ⟩, hU'_exp,
    ⟨hpts_nz'_inj, hpts_nz'_ne0, hpts_nz'_dom, hpts_nz'_nd⟩,
    ⟨hpts_all'_inj, hpts_all'_dom, hpts_all'_nd⟩, ⟨?_, ?_, ?_⟩⟩
  · intro x
    rw [hU'_eq, hU'_eq, hsym_rot, axialPotentialWith_comp_rotTwoPiThird]
  · intro x
    rw [hU'_eq, hU'_eq, hsym_y, axialPotentialWith_comp_reflectY]
  · intro x
    rw [hU'_eq, hU'_eq, hsym_z, axialPotentialWith_comp_reflectZ]

private lemma trianglePotential_zero_eq : trianglePotential 0 = 3 := by
  rw [trianglePotential_def, Fin.sum_univ_three]
  have hn : ∀ j : Fin 3, ‖(0 : R3) - triVertex j‖ = 1 := fun j ↦ by
    rw [zero_sub, norm_neg, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    exact triVertex_norm_sq j
  rw [hn 0, hn 1, hn 2]
  norm_num

private lemma triangleDomain_eq_compl_range : triangleDomain = (Set.range triVertex)ᶜ := by
  ext x
  simp [triangleDomain_def, eq_comm]

/-- Inductive construction for all `m : ℕ`: there exists a `D₃ × ℤ₂`-symmetric configuration of
`3 + 2m` distinct nonzero positive charges (containing the unit equilateral triangle, and
non-coplanar for `m > 0`) whose Coulomb potential has positive Taylor coefficients `α, β > 0` at
`0`, `4 + 20m` distinct nondegenerate critical points, and `3 + 20m` distinct nonzero nondegenerate
critical points. -/
theorem exists_iterated_configuration (m : ℕ) :
    ∃ (a : Fin (3 + 2 * m) → R3) (q : Fin (3 + 2 * m) → ℝ)
      (α β : ℝ) (pts_nz : Fin (3 + 20 * m) → R3) (pts_all : Fin (4 + 20 * m) → R3),
      Function.Injective a ∧
      (∀ i, a i ≠ 0) ∧
      (a ⟨0, by omega⟩ = triVertex 0 ∧ a ⟨1, by omega⟩ = triVertex 1 ∧
        a ⟨2, by omega⟩ = triVertex 2) ∧
      (0 < m → HasFourNonCoplanar a) ∧
      (∀ i, 0 < q i) ∧
      (0 < α ∧ 0 < β) ∧
      ((fun x : R3 ↦ coulombPotential a q x -
          (coulombPotential a q 0 + α * harmonicH2 x + β * harmonicH3 x))
        =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 4) ∧
      (Function.Injective pts_nz ∧ (∀ k, pts_nz k ≠ 0) ∧
        (∀ k, pts_nz k ∉ Set.range a) ∧
        (∀ k, TauCeti.IsNondegenerateCriticalPoint (coulombPotential a q) (pts_nz k))) ∧
      (Function.Injective pts_all ∧ (∀ k, pts_all k ∉ Set.range a) ∧
        (∀ k, TauCeti.IsNondegenerateCriticalPoint (coulombPotential a q) (pts_all k))) ∧
      ((∀ x, coulombPotential a q (rotTwoPiThird x) = coulombPotential a q x) ∧
        (∀ x, coulombPotential a q (reflectY x) = coulombPotential a q x) ∧
        (∀ x, coulombPotential a q (reflectZ x) = coulombPotential a q x)) := by
  induction m with
  | zero =>
    have hpot : coulombPotential triVertex (fun _ ↦ 1) = trianglePotential :=
      funext fun x ↦ by rw [coulombPotential_def, trianglePotential_def]
    have hO4 :
        (fun x : R3 ↦ trianglePotential x -
            (trianglePotential 0 + (3 / 4 : ℝ) * harmonicH2 x + (15 / 8 : ℝ) * harmonicH3 x))
          =O[𝓝 (0 : R3)] fun x : R3 ↦ ‖x‖ ^ 4 := by
      have h1 := trianglePotential_order4_isBigO.trans
        (norm_pow_isBigO_of_le (by norm_num : 4 ≤ 5))
      have h2 := harmonicH4_isBigO.const_mul_left (9 / 64 : ℝ)
      refine (h1.add h2).congr' (Filter.Eventually.of_forall fun x ↦ ?_)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [trianglePotential_zero_eq]
      ring
    let pts_all : Fin 4 → R3 := fun idx ↦
      if h : idx.val < 3 then triEdgePt ⟨idx.val, h⟩ else 0
    have hpts_all_inj : Function.Injective pts_all := by
      intro i j hij
      simp only [pts_all] at hij
      by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
      · simp only [hi, hj, ↓reduceDIte] at hij
        have hval := congrArg Fin.val (triEdgePt_injective hij)
        exact Fin.ext hval
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij (triEdgePt_ne_zero _)
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij.symm (triEdgePt_ne_zero _)
      · exact Fin.ext (by omega)
    have hpts_all_dom : ∀ idx : Fin 4, pts_all idx ∉ Set.range triVertex := by
      intro idx
      rw [← Set.mem_compl_iff, ← triangleDomain_eq_compl_range]
      simp only [pts_all]
      split_ifs with h
      · exact triEdgePt_mem_domain _
      · exact zero_mem_triangleDomain
    have hpts_all_nd : ∀ idx : Fin 4,
        TauCeti.IsNondegenerateCriticalPoint trianglePotential (pts_all idx) := by
      intro idx
      simp only [pts_all]
      split_ifs with h
      · exact triEdgePt_isNondegenerate _
      · exact trianglePotential_isNondegenerateCriticalPoint_zero
    refine ⟨triVertex, fun _ ↦ 1, 3 / 4, 15 / 8, triEdgePt, pts_all, triVertex_injective,
      triVertex_ne_zero, ⟨rfl, rfl, rfl⟩, fun h ↦ by omega, fun _ ↦ by norm_num,
      ⟨by norm_num, by norm_num⟩, ?_, ⟨triEdgePt_injective, triEdgePt_ne_zero, ?_, ?_⟩,
      ⟨hpts_all_inj, hpts_all_dom, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simpa only [hpot] using hO4
    · intro k
      rw [← Set.mem_compl_iff, ← triangleDomain_eq_compl_range]
      exact triEdgePt_mem_domain k
    · intro k
      rw [hpot]
      exact triEdgePt_isNondegenerate k
    · intro k
      rw [hpot]
      exact hpts_all_nd k
    · intro x; rw [hpot]; exact trianglePotential_comp_rotTwoPiThird x
    · intro x; rw [hpot]; exact trianglePotential_comp_reflectY x
    · intro x; rw [hpot]; exact trianglePotential_comp_reflectZ x
  | succ m ih =>
    obtain ⟨a, q, α, β, pts_nz, _, ha_inj, ha_ne0, ha_tri, _, hq_pos, ⟨hα, hβ⟩, hU_exp,
      ⟨hpts_inj, hpts_ne0, hpts_dom, hpts_nd⟩, _, ⟨hsym_rot, hsym_y, hsym_z⟩⟩ := ih
    obtain ⟨a', q', α', β', pts_nz', pts_all', ha'_inj, ha'_ne0, ha'_tri, ha'_nc, hq'_pos,
      hαβ', hU'_exp, hnz', hall', hsym'⟩ :=
      remark_three_iteration_step m ha_inj ha_ne0 ha_tri hq_pos hα hβ hU_exp
        hpts_inj hpts_ne0 hpts_dom hpts_nd hsym_rot hsym_y hsym_z
    exact ⟨a', q', α', β', pts_nz', pts_all', ha'_inj, ha'_ne0, ha'_tri, fun _ ↦ ha'_nc,
      hq'_pos, hαβ', hU'_exp, hnz', hall', hsym'⟩

/-! ### Section 2: Proposition 1 and Asymptotic Critical-Point-to-Charge Ratio -/

/-- For every `m : ℕ`, there exists a configuration of `3 + 2m` distinct positive point charges in
`ℝ³` whose Coulomb potential has only finitely many critical points, all of which are
nondegenerate, and at least `4 + 20m` in number. -/
theorem proposition_one (m : ℕ) :
    ∃ (a : Fin (3 + 2 * m) → R3) (q : Fin (3 + 2 * m) → ℝ),
      Function.Injective a ∧
      (∀ i, 0 < q i) ∧
      TauCeti.HasNondegenerateCriticalPointsOn (coulombPotential a q) (Set.range a)ᶜ ∧
      {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.Finite ∧
      4 + 20 * m ≤ {x ∈ (Set.range a)ᶜ | fderiv ℝ (coulombPotential a q) x = 0}.ncard := by
  cases m with
  | zero =>
    have hpot : coulombPotential triVertex (fun _ ↦ 1) = trianglePotential :=
      funext fun x ↦ by rw [coulombPotential_def, trianglePotential_def]
    refine ⟨triVertex, fun _ ↦ 1, triVertex_injective, fun _ ↦ by norm_num, ?_, ?_, ?_⟩
    · rw [hpot, ← triangleDomain_eq_compl_range]
      exact trianglePotential_hasNondegenerateCriticalPointsOn
    · rw [hpot, ← triangleDomain_eq_compl_range]
      exact trianglePotential_criticalPoints_finite
    · rw [hpot, ← triangleDomain_eq_compl_range, trianglePotential_criticalPoints_ncard]
  | succ m =>
    obtain ⟨a, q₀, _, _, _, pts_all, ha_inj, _, _, hnc, hq₀, _, _, _,
      ⟨hpts_inj, hpts_dom, hpts_nd⟩, _⟩ := exists_iterated_configuration (m + 1)
    obtain ⟨q, -, hq_pos, hmorse, hfin, hcard⟩ :=
      exists_morse_charge_perturbation (by omega : 0 < 3 + 2 * (m + 1)) ha_inj
        (hnc (Nat.succ_pos m)) hq₀ hpts_inj hpts_dom hpts_nd (by norm_num : (0 : ℝ) < 1)
    exact ⟨a, q, ha_inj, hq_pos, hmorse, hfin, hcard⟩

/-- The lower bound `4 + 20m` on the number of critical points for `3 + 2m` positive point charges
achieves an asymptotic critical-point-to-charge ratio of `10`. -/
theorem proposition_one_asymptotic_ratio :
    Filter.Tendsto (fun m : ℕ ↦ ((4 + 20 * m : ℝ) / (3 + 2 * m : ℝ))) Filter.atTop (𝓝 10) := by
  have heq : (fun m : ℕ ↦ ((4 + 20 * m : ℝ) / (3 + 2 * m : ℝ))) =
      fun m : ℕ ↦ (10 : ℝ) - 26 / (3 + 2 * (m : ℝ)) := by
    ext m
    have hden : (3 : ℝ) + 2 * (m : ℝ) ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [heq]
  have hden_top : Filter.Tendsto (fun m : ℕ ↦ (3 : ℝ) + 2 * (m : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 3
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hdiv_zero : Filter.Tendsto (fun m : ℕ ↦ (26 : ℝ) / (3 + 2 * (m : ℝ)))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_top
  simpa only [sub_zero] using tendsto_const_nhds.sub hdiv_zero

end Papers.arxiv_2607_27197
