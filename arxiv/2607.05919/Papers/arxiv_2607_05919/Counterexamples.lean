/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.Defs
public import Papers.arxiv_2607_05919.SpaceD

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2607_05919.Cutoff
import Papers.arxiv_2607_05919.EquivalencePart2
import Papers.arxiv_2607_05919.Existence
import Papers.arxiv_2607_05919.RadialSuperSolutions

/-!
# Non-Vacuity Witnesses and Literal Errata Disproofs

This module establishes:

1. Joint non-vacuity witnesses for the standing solution classes (`IsDistSol`, `IsDistSuperSol`,
   `IsIntegralSol` with $L^{3(q-1)/2}(\mathbb{R}^3)$ membership, and `IsAllenCahnSol`).
2. Disproofs of the literal unscaled equivalence statements in `arXiv:2607.05919` (`\ref{th2.*1}`,
   `\ref{theq}`(i)–(ii), `\ref{rem2.2}`, and `\ref{thD}`) caused by the omitted $(4\pi)^{-1}$
   Newtonian-potential normalization factor between `\eqref{A1}` and `\eqref{A2}`.
3. A combined summary of the literal unscaled radial supersolution disproofs for `\ref{tha2}`.

All proofs use only standard Lean axioms.

## Source correspondence

- `\ref{th2.*1}` (`20236.tex:717-720`): `th2_star_1_literal_false`.
- `\ref{rem2.2}` (`20236.tex:866-875`): `rem2_2_literal_false`.
- `\ref{theq}` (`20236.tex:283-291`): `theq_i_literal_false`, `theq_ii_literal_false`.
- `\ref{thD}` (`20236.tex:1821-1824`): `thD_literal_false`.
- `\ref{tha2}` (`20236.tex:1006-1013`): `tha2_literal_false_summary`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

/-! ### Non-Vacuity Witnesses -/

/-- The standing hypotheses of the distributional PDE are jointly inhabited: there exists a
positive $U \in \mathcal{D}$ solving `IsDistSol a q U` with $a > 0$ and $q > 5$. -/
theorem nonvacuity_distSol :
    ∃ (a q : ℝ) (U : SpaceD),
      0 < a ∧ 5 < q ∧ (∀ x, 0 < U.contFun x) ∧ IsDistSol a q U := by
  obtain ⟨w, hw_cont, hw_pos, hw_int, hw_eq, hw_mem⟩ :=
    exists_positive_scaledIntegralSol_one_seven
  obtain ⟨U, hU_cont, hU_dist⟩ :=
    thD_sharp one_pos (by norm_num : (0 : ℝ) < 7) hw_cont.aestronglyMeasurable
      hw_pos hw_int hw_eq hw_mem
  refine ⟨1, 7, U, one_pos, by norm_num, ?_, hU_dist⟩
  intro x
  rw [hU_cont]
  exact hw_pos x

/-- The standing hypotheses for positive distributional supersolutions of the static dispersion
Schrödinger equation are jointly inhabited with $a > 0$ and $q > 3$. -/
theorem nonvacuity_distSuperSol :
    ∃ (a q : ℝ) (U : SpaceD),
      0 < a ∧ 3 < q ∧ (∀ x, 0 < U.contFun x) ∧ IsDistSuperSol a q U := by
  obtain ⟨a, q, U, ha, hq, hpos, hdist⟩ := nonvacuity_distSol
  exact ⟨a, q, U, ha, by linarith, hpos, hdist.toSuperSol⟩

/-- The standing hypotheses for positive $L^{3(q-1)/2}(\mathbb{R}^3)$ solutions of the unscaled
modified Coulomb integral equation are jointly inhabited with $a > 0$ and $q > 5$. -/
theorem nonvacuity_integralSol :
    ∃ (a q : ℝ) (w : EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < a ∧ 5 < q ∧ IsIntegralSol a q w ∧
        MemLp w (ENNReal.ofReal (3 * (q - 1) / 2)) volume := by
  obtain ⟨w, _, hw_sol, hw_mem⟩ := exists_positive_isIntegralSol_one_seven
  exact ⟨1, 7, w, one_pos, by norm_num, hw_sol, hw_mem⟩

/-- The constant functions $0$ (with $l = 0$) and $1$ (with $l = 1$) satisfy the Allen–Cahn type
integral equation for every $a, C_* \in \mathbb{R}$ and $q > 1$. -/
theorem nonvacuity_allenCahnSol_zero_and_one (a cStar q : ℝ) (hq : 1 < q) :
    IsAllenCahnSol a 0 cStar q (fun _ ↦ 0) ∧ IsAllenCahnSol a 1 cStar q (fun _ ↦ 1) := by
  have hq1 : q - 1 ≠ 0 := by linarith
  refine ⟨IsAllenCahnSol.mk' aestronglyMeasurable_const (fun x ↦ ?_) (fun x ↦ ?_),
    IsAllenCahnSol.mk' aestronglyMeasurable_const (fun x ↦ ?_) (fun x ↦ ?_)⟩
  · have hzero : (fun y ↦
        coulombKernel a (x - y) * ((0 : ℝ) ^ (q - 1) * (1 - (0 : ℝ) ^ q))) = fun _ ↦ 0 := by
      funext y
      rw [Real.zero_rpow hq1, zero_mul, mul_zero]
    rw [hzero]
    exact integrable_zero _ _ _
  · simp [Real.zero_rpow hq1]
  · have hzero : (fun y ↦
        coulombKernel a (x - y) * ((1 : ℝ) ^ (q - 1) * (1 - (1 : ℝ) ^ q))) = fun _ ↦ 0 := by
      funext y
      rw [Real.one_rpow q, sub_self, mul_zero, mul_zero]
    rw [hzero]
    exact integrable_zero _ _ _
  · simp [Real.one_rpow]

/-! ### Disproofs of the Literal Unscaled Equivalence Statements (`4π` Erratum) -/

private lemma exists_positive_distSol_scaled_one_seven :
    ∃ U : SpaceD,
      (∀ x, 0 < U.contFun x) ∧ IsDistSol 1 7 U ∧
        ∀ x, U.contFun x =
          (4 * Real.pi)⁻¹ * ∫ y, coulombKernel 1 (x - y) * (U.contFun y) ^ (7 : ℝ) := by
  obtain ⟨w, hw_cont, hw_pos, hw_int, hw_eq, hw_mem⟩ :=
    exists_positive_scaledIntegralSol_one_seven
  obtain ⟨U, hU_cont, hU_dist⟩ :=
    thD_sharp one_pos (by norm_num : (0 : ℝ) < 7) hw_cont.aestronglyMeasurable
      hw_pos hw_int hw_eq hw_mem
  refine ⟨U, fun x ↦ by rw [hU_cont]; exact hw_pos x, hU_dist, fun x ↦ ?_⟩
  simpa only [hU_cont] using hw_eq x

/-- Disproof of the literal unscaled distributional-to-integral supersolution implication: a
positive distributional supersolution need not satisfy the unscaled integral inequality
$\mathcal{K}_a * u^q \le u$ almost everywhere, because the exact integral identity carries the
missing factor $(4\pi)^{-1} < 1$. -/
theorem rem2_2_literal_false :
    ¬ ∀ (a q : ℝ) (u : SpaceD), 0 < a → 0 < q → (∀ x, 0 < u.contFun x) →
      IsDistSuperSol a q u → IsIntegralSuperSolAE a q u.contFun := by
  intro h
  obtain ⟨U, hpos, hdist, hscaled⟩ := exists_positive_distSol_scaled_one_seven
  have hsup : IsIntegralSuperSolAE 1 7 U.contFun :=
    h 1 7 U one_pos (by norm_num) hpos hdist.toSuperSol
  obtain ⟨x, hx⟩ := hsup.ae_le.exists
  have hint_eq :
      ∫ y, coulombKernel 1 (x - y) * (U.contFun y) ^ (7 : ℝ) = 4 * Real.pi * U.contFun x := by
    have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [hscaled x]
    field_simp [h4pi]
  rw [hint_eq] at hx
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith [hpos x]

/-- Disproof of the literal unscaled distributional-to-integral representation claim: a positive
distributional solution need not satisfy the unscaled modified Coulomb integral equation almost
everywhere. -/
theorem th2_star_1_literal_false :
    ¬ ∀ (a q : ℝ) (u : SpaceD), 0 < a → 0 < q → (∀ x, 0 < u.contFun x) →
      IsDistSol a q u → IsIntegralSolAE a q u.contFun := by
  intro h
  obtain ⟨U, hpos, hdist, hscaled⟩ := exists_positive_distSol_scaled_one_seven
  have hsol : IsIntegralSolAE 1 7 U.contFun :=
    h 1 7 U one_pos (by norm_num) hpos hdist
  obtain ⟨x, hx⟩ := hsol.ae_eq.exists
  have hint_eq :
      ∫ y, coulombKernel 1 (x - y) * (U.contFun y) ^ (7 : ℝ) = 4 * Real.pi * U.contFun x := by
    have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [hscaled x]
    field_simp [h4pi]
  rw [hint_eq] at hx
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith [hpos x]

/-- Disproof of the literal unscaled distributional-to-integral equivalence direction (with
$L^{3(q-1)/2}$ membership). -/
theorem theq_i_literal_false :
    ¬ ∀ (a q : ℝ) (u : SpaceD), 0 < a → 0 < q → (∀ x, 0 < u.contFun x) →
      IsDistSol a q u →
      MemLp u.contFun (ENNReal.ofReal (3 * (q - 1) / 2)) volume ∧ IsIntegralSolAE a q u.contFun :=
  fun h ↦ th2_star_1_literal_false fun a q u ha hq hpos hdist ↦ (h a q u ha hq hpos hdist).2

/-- Disproof of the literal unscaled integral-to-distributional equivalence direction (up to a.e.
equality): an $L^{3(q-1)/2}(\mathbb{R}^3)$ positive solution of the unscaled integral equation
cannot coincide almost everywhere with a distributional solution of the PDE, because its canonical
`SpaceD` representative solves $(-\Delta + a^2 \Delta^2) U_0 = 4\pi u^q \neq u^q$. -/
theorem theq_ii_literal_false :
    ¬ ∀ (a q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < a → 0 < q →
      MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume →
      IsIntegralSol a q u →
      ∃ U : SpaceD, U.contFun =ᵐ[volume] u ∧ IsDistSol a q U := by
  intro h
  obtain ⟨w, hw_cont, hw_sol, hw_mem⟩ := exists_positive_isIntegralSol_one_seven
  obtain ⟨U₀, hU₀_cont, hU₀_dist, _⟩ :=
    thD_unscaled one_pos (by norm_num : (0 : ℝ) < 7) hw_sol hw_mem
  obtain ⟨U, hU_ae, hU_dist⟩ := h 1 7 w one_pos (by norm_num) hw_mem hw_sol
  have hU_eq : U.contFun = U₀.contFun := by
    refine (U.continuous_contFun.ae_eq_iff_eq volume U₀.continuous_contFun).mp ?_
    simpa only [hU₀_cont] using hU_ae
  let φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
    ⟨cutoffUnit, contDiff_cutoffUnit, hasCompactSupport_cutoffUnit, fun _ _ ↦ trivial⟩
  have h1 := ((isDistSol_iff 1 7 U).mp hU_dist) φ₀
  rw [hU_eq] at h1
  have h2 := hU₀_dist φ₀
  have heq : (4 * Real.pi) *
      ∫ x, (w x) ^ (7 : ℝ) * cutoffUnit x = ∫ x, (w x) ^ (7 : ℝ) * cutoffUnit x := by
    have h12 : (4 * Real.pi) *
        ∫ x, (U₀.contFun x) ^ (7 : ℝ) * (φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        ∫ x, (U₀.contFun x) ^ (7 : ℝ) * (φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ) x :=
      h2.symm.trans h1
    have hφ₀ : ∀ x, (φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ) x = cutoffUnit x := fun _ ↦ rfl
    simpa only [hU₀_cont, hφ₀] using h12
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ (w x) ^ (7 : ℝ) * cutoffUnit x) :=
    (hw_cont.rpow_const fun x ↦ Or.inl (hw_sol.pos x).ne').mul contDiff_cutoffUnit.continuous
  have hf_supp :
      HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ (w x) ^ (7 : ℝ) * cutoffUnit x) :=
    hasCompactSupport_cutoffUnit.mul_left
  have hf_nn : ∀ x, 0 ≤ (w x) ^ (7 : ℝ) * cutoffUnit x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (hw_sol.pos x).le _) (cutoffUnit_nonneg x)
  have hf_zero_ne : (w 0) ^ (7 : ℝ) * cutoffUnit 0 ≠ 0 := by
    rw [cutoffUnit_eq_one_of_norm_le (by simp), mul_one]
    exact (Real.rpow_pos_of_pos (hw_sol.pos 0) _).ne'
  have hint_pos : 0 < ∫ x, (w x) ^ (7 : ℝ) * cutoffUnit x :=
    hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_supp hf_nn hf_zero_ne
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-- Disproof of the literal unscaled integral-to-distributional equivalence direction (pointwise
equality). -/
theorem thD_literal_false :
    ¬ ∀ (a q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < a → 0 < q →
      MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume →
      IsIntegralSol a q u →
      ∃ U : SpaceD, U.contFun = u ∧ IsDistSol a q U := by
  intro h
  refine theq_ii_literal_false fun a q u ha hq hmem hsol ↦ ?_
  obtain ⟨U, hU_eq, hU_dist⟩ := h a q u ha hq hmem hsol
  exact ⟨U, hU_eq ▸ Filter.EventuallyEq.rfl, hU_dist⟩

/-! ### Summary of Literal Radial Supersolution Disproofs (`\ref{tha2}`) -/

/-- Combined disproof of both literal unscaled radial supersolution formulas at parameters
$a = 1 / 100$ and $q = 4$. -/
theorem tha2_literal_false_summary :
    (¬ IsIntegralSuperSol (1 / 100) 4 (fun x ↦ 1 / (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ))) ∧
      (¬ IsIntegralSuperSol (1 / 100) 4 (fun x ↦ 1 / (1 + ‖x‖ ^ 2) ^ (1 / (4 - 1 : ℝ)))) :=
  ⟨tha2_fast_literal_false, tha2_slow_literal_false⟩

end Papers.arxiv_2607_05919

end
