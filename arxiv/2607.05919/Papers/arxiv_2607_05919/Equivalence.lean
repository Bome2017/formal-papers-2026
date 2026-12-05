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

import Papers.arxiv_2607_05919.CoulombKernel
import Papers.arxiv_2607_05919.DistributionPohozaev
import Papers.arxiv_2607_05919.DistributionSolutions
import Papers.arxiv_2607_05919.EquivalencePart2
import Papers.arxiv_2607_05919.LiouvilleIntegral
import Papers.arxiv_2607_05919.RegularityDiffSymDecay

/-!
# Equivalence, Regularity, Symmetry, Decay, and Non-Attainment Results

This module combines the distributional-to-integral representation (`DistributionSolutions`)
with the integral-to-distributional theorem (`EquivalencePart2`), the regularity, radial
symmetry, and asymptotic decay results (`RegularityDiffSymDecay`), and the critical
non-attainment results (`DistributionSolutions` and `LiouvilleIntegral`) under standard Lean
axioms.

## Source correspondence

- §1, Remark `\ref{rem1.2}` (`20236.tex:332-338`): `rem1_2`.
- §1, Theorem `\ref{theq}` (`20236.tex:283-291`, repaired with the exact `(4π)⁻¹` scaling
  factor): `theq_i_sharp`, `theq_ii_sharp`, `theq_sharp`, `theq_rescaled`.
- §1, Theorem `\ref{th5}` (`20236.tex:348-352`) and §4, Remark `\ref{lem4.1}`
  (`20236.tex:1491-1497`): `th5`.
- §1, Remark (`20236.tex:399-405`, Theorem `\ref{th11}`(i)–(iii) for positive distribution
  solutions of `\eqref{A2}`): `th11_of_distSol`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open MeasureTheory
open scoped ENNReal

/-! ### Differentiability, Integrability, Symmetry, and Decay for Distribution Solutions -/

private lemma rescaled_distSol_data {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    5 < q ∧
      0 < ((4 * Real.pi)⁻¹) ^ (1 / (q - 1)) ∧
      IsIntegralSol a q (((4 * Real.pi)⁻¹) ^ (1 / (q - 1)) • u.contFun) ∧
      MemLp (((4 * Real.pi)⁻¹) ^ (1 / (q - 1)) • u.contFun)
        (ENNReal.ofReal (3 * (q - 1) / 2)) volume := by
  have hq5 : 5 < q := th2_star_3 ha hq hpos hsol
  have hq1 : 1 < q := by linarith
  have hc : 0 < (4 * Real.pi)⁻¹ := by positivity
  set k : ℝ := ((4 * Real.pi)⁻¹) ^ (1 / (q - 1))
  have hk_pos : 0 < k := Real.rpow_pos_of_pos hc _
  have hv_sol : IsIntegralSol a q (k • u.contFun) :=
    isIntegralSol_rescaled hc hq1 u.continuous_contFun.aestronglyMeasurable hpos
      (th2_star_2 ha hq hpos hsol) (th2_star_1_pointwise_sharp ha hq hpos hsol)
  have hv_mem : MemLp (k • u.contFun) (ENNReal.ofReal (3 * (q - 1) / 2)) volume :=
    (th8_2 ha hq hpos hsol).const_smul k
  exact ⟨hq5, hk_pos, hv_sol, hv_mem⟩

/-- Every positive distribution solution $u \in \mathcal{D}$ is everywhere Fréchet
differentiable on $\mathbb{R}^3$ and satisfies $u^{q+1} \in L^1(\mathbb{R}^3)$ and
$u \in L^{q+1}(\mathbb{R}^3)$. -/
theorem th5 {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    Differentiable ℝ u.contFun ∧
      Integrable (fun x ↦ (u.contFun x) ^ (q + 1)) volume ∧
      MemLp u.contFun (ENNReal.ofReal (q + 1)) volume := by
  obtain ⟨_, hk_pos, hv_sol, hv_mem⟩ := rescaled_distSol_data ha hq hpos hsol
  set k : ℝ := ((4 * Real.pi)⁻¹) ^ (1 / (q - 1))
  have hv_diff : Differentiable ℝ (k • u.contFun) := th6_1 ha hq hv_sol hv_mem
  have hu_eq : u.contFun = k⁻¹ • (k • u.contFun) := by
    ext x
    simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hk_pos.ne']
  have hu_diff : Differentiable ℝ u.contFun := by
    rw [hu_eq]
    exact hv_diff.const_smul k⁻¹
  exact ⟨hu_diff, th8_1 ha hq hpos hsol, th8_1_memLp ha hq hpos hsol⟩

/-- Sharp $L^s$-integrability, radial symmetry and monotonicity about some center, and two-sided
asymptotic decay at the rate of the modified Coulomb kernel for every positive distribution
solution $u \in \mathcal{D}$. -/
theorem th11_of_distSol {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    ((∀ s : ℝ, 3 < s → MemLp u.contFun (ENNReal.ofReal s) volume) ∧
      MemLp u.contFun ∞ volume ∧
      (∀ s : ℝ, 0 < s → s ≤ 3 → ¬ MemLp u.contFun (ENNReal.ofReal s) volume)) ∧
    (∃ x₀ : EuclideanSpace ℝ (Fin 3), IsRadialDecreasingAbout x₀ u.contFun) ∧
    (∃ C : ℝ, 1 < C ∧ ∃ R : ℝ, 0 < R ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ →
        C⁻¹ * coulombKernel a x ≤ u.contFun x ∧ u.contFun x ≤ C * coulombKernel a x) := by
  obtain ⟨_, hk_pos, hv_sol, hv_mem⟩ := rescaled_distSol_data ha hq hpos hsol
  set k : ℝ := ((4 * Real.pi)⁻¹) ^ (1 / (q - 1))
  have hu_eq : u.contFun = k⁻¹ • (k • u.contFun) := by
    ext x
    simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hk_pos.ne']
  obtain ⟨⟨hint_gt, htop, hnot_le⟩, ⟨x₀, hrad⟩, ⟨C, hC, R, hR, hdecay⟩⟩ :=
    th11 ha hq hv_sol hv_mem
  refine ⟨⟨?_, ?_, ?_⟩, ⟨x₀, ?_⟩, ?_⟩
  · intro s hs
    rw [hu_eq]
    exact (hint_gt s hs).const_smul k⁻¹
  · rw [hu_eq]
    exact htop.const_smul k⁻¹
  · intro s hs0 hs3 hu_s
    exact hnot_le s hs0 hs3 (hu_s.const_smul k)
  · refine IsRadialDecreasingAbout.mk' (fun x y hxy ↦ ?_) (fun x y hxy ↦ ?_)
    · have h := hrad.radial hxy
      simp only [Pi.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hk_pos.ne' h
    · have h := hrad.antitone hxy
      simp only [Pi.smul_apply, smul_eq_mul] at h
      exact le_of_mul_le_mul_left h hk_pos
  · set C' : ℝ := max C (max (k * C) (k⁻¹ * C)) + 1
    have hC_pos : 0 < C := by linarith
    have hC'_gt_one : 1 < C' := by
      have h1 : C ≤ max C (max (k * C) (k⁻¹ * C)) := le_max_left _ _
      dsimp only [C']
      linarith
    have hkC_le : k * C ≤ C' := by
      have h1 : k * C ≤ max (k * C) (k⁻¹ * C) := le_max_left _ _
      have h2 : max (k * C) (k⁻¹ * C) ≤ max C (max (k * C) (k⁻¹ * C)) := le_max_right _ _
      dsimp only [C']
      linarith
    have hkinvC_le : k⁻¹ * C ≤ C' := by
      have h1 : k⁻¹ * C ≤ max (k * C) (k⁻¹ * C) := le_max_right _ _
      have h2 : max (k * C) (k⁻¹ * C) ≤ max C (max (k * C) (k⁻¹ * C)) := le_max_right _ _
      dsimp only [C']
      linarith
    refine ⟨C', hC'_gt_one, R, hR, fun x hx ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hdecay x hx
    simp only [Pi.smul_apply, smul_eq_mul] at hlo hhi
    have hK_nn : 0 ≤ coulombKernel a x := coulombKernel_nonneg ha.le x
    constructor
    · have hinv : C'⁻¹ ≤ (k * C)⁻¹ := inv_anti₀ (mul_pos hk_pos hC_pos) hkC_le
      calc C'⁻¹ * coulombKernel a x
          ≤ (k * C)⁻¹ * coulombKernel a x := mul_le_mul_of_nonneg_right hinv hK_nn
        _ = k⁻¹ * (C⁻¹ * coulombKernel a x) := by rw [mul_inv_rev]; ring
        _ ≤ k⁻¹ * (k * u.contFun x) := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hk_pos.le)
        _ = u.contFun x := inv_mul_cancel_left₀ hk_pos.ne' (u.contFun x)
    · calc u.contFun x
          = k⁻¹ * (k * u.contFun x) := (inv_mul_cancel_left₀ hk_pos.ne' (u.contFun x)).symm
        _ ≤ k⁻¹ * (C * coulombKernel a x) :=
            mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hk_pos.le)
        _ = (k⁻¹ * C) * coulombKernel a x := by ring
        _ ≤ C' * coulombKernel a x := mul_le_mul_of_nonneg_right hkinvC_le hK_nn

/-! ### Sharp Equivalence Between Distributional and Integral Solutions -/

/-- Forward direction of the sharp equivalence theorem: every positive distribution solution
$u \in \mathcal{D}$ belongs to $L^{3(q-1)/2}(\mathbb{R}^3)$ and satisfies the
$(4\pi)^{-1}$-scaled modified Coulomb integral equation both almost everywhere and pointwise
everywhere on $\mathbb{R}^3$. -/
theorem theq_i_sharp {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {u : SpaceD}
    (hpos : ∀ x, 0 < u.contFun x) (hsol : IsDistSol a q u) :
    MemLp u.contFun (ENNReal.ofReal (3 * (q - 1) / 2)) volume ∧
      IsScaledIntegralSolAE a (4 * Real.pi)⁻¹ q u.contFun ∧
      ∀ x, u.contFun x = (4 * Real.pi)⁻¹ * ∫ y, coulombKernel a (x - y) * (u.contFun y) ^ q :=
  ⟨th8_2 ha hq hpos hsol, th2_star_1_sharp ha hq hpos hsol,
    th2_star_1_pointwise_sharp ha hq hpos hsol⟩

/-- Converse direction of the sharp equivalence theorem: every positive pointwise solution
$u \in L^{3(q-1)/2}(\mathbb{R}^3)$ of the $(4\pi)^{-1}$-scaled modified Coulomb integral
equation belongs to $\mathcal{D}$ with canonical continuous representative `U.contFun = u` and
solves the distributional fourth-order PDE. -/
theorem theq_ii_sharp {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume)
    (hpos : ∀ x, 0 < u x)
    (hint : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (heq : ∀ x, u x = (4 * Real.pi)⁻¹ * ∫ y, coulombKernel a (x - y) * (u y) ^ q)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    ∃ U : SpaceD, U.contFun = u ∧ IsDistSol a q U :=
  thD_sharp ha hq hmeas hpos hint heq hu_mem

/-- Combined sharp equivalence between positive distribution solutions in $\mathcal{D}$ and
positive $L^{3(q-1)/2}(\mathbb{R}^3)$ solutions of the $(4\pi)^{-1}$-scaled modified Coulomb
integral equation. -/
theorem theq_sharp {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (∀ u : SpaceD, (∀ x, 0 < u.contFun x) → IsDistSol a q u →
      MemLp u.contFun (ENNReal.ofReal (3 * (q - 1) / 2)) volume ∧
        IsScaledIntegralSolAE a (4 * Real.pi)⁻¹ q u.contFun) ∧
    (∀ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      AEStronglyMeasurable u volume → (∀ x, 0 < u x) →
      (∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) →
      (∀ x, u x = (4 * Real.pi)⁻¹ * ∫ y, coulombKernel a (x - y) * (u y) ^ q) →
      MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume →
      ∃ U : SpaceD, U.contFun = u ∧ IsDistSol a q U) :=
  ⟨fun _ hpos hsol ↦ rem2_3_sharp ha hq hpos hsol,
    fun _ hmeas hpos hint heq hu_mem ↦ thD_sharp ha hq hmeas hpos hint heq hu_mem⟩

/-- Rescaled equivalence between positive distribution solutions in $\mathcal{D}$ and positive
$L^{3(q-1)/2}(\mathbb{R}^3)$ solutions of the unscaled modified Coulomb integral equation, via
explicit power-law rescalings by $(4\pi)^{\pm 1/(q-1)}$. -/
theorem theq_rescaled {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (∀ u : SpaceD, (∀ x, 0 < u.contFun x) → IsDistSol a q u →
      5 < q ∧
        MemLp u.contFun (ENNReal.ofReal (3 * (q - 1) / 2)) volume ∧
        IsIntegralSol a q (((4 * Real.pi)⁻¹) ^ (1 / (q - 1)) • u.contFun)) ∧
    (∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, IsIntegralSol a q u →
      MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume →
      5 < q ∧ ∃ U : SpaceD, U.contFun = u ∧
        IsDistSol a q ((4 * Real.pi) ^ ((q - 1)⁻¹) • U)) := by
  refine ⟨fun u hpos hsol ↦ ?_, fun u hsol hu_mem ↦ ?_⟩
  · obtain ⟨hq5, _, hv_sol, _⟩ := rescaled_distSol_data ha hq hpos hsol
    exact ⟨hq5, th8_2 ha hq hpos hsol, hv_sol⟩
  · obtain ⟨U, hU_cont, _, hdist⟩ := thD_unscaled ha hq hsol hu_mem
    have hk_pos : 0 < (4 * Real.pi) ^ ((q - 1)⁻¹) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hpos_scaled : ∀ x, 0 < ((4 * Real.pi) ^ ((q - 1)⁻¹) • U).contFun x := fun x ↦ by
      rw [SpaceD.contFun_smul, hU_cont]
      exact mul_pos hk_pos (hsol.pos x)
    exact ⟨th2_star_3 ha hq hpos_scaled hdist, U, hU_cont, hdist⟩

/-! ### Non-Attainment of Critical Best Constants -/

/-- Non-attainment of the optimal constants in both the critical Sobolev-type embedding
`\eqref{zhao}` on $\mathcal{D}$ (at exponent $q + 1 = 6$, with respect to
$\|\nabla u\|_{L^2} + a \|\Delta u\|_{L^2}$) and the critical modified Coulomb
Hardy–Littlewood–Sobolev inequality `\eqref{xin}` on $L^{6/5}(\mathbb{R}^3)$ by any nonzero
function. -/
theorem rem1_2 {a : ℝ} (ha : 0 < a) :
    (∀ u : SpaceD, u ≠ 0 →
      ¬ ∀ v : SpaceD,
        (eLpNorm v.contFun (ENNReal.ofReal 6) volume).toReal * (‖u.d12‖ + a * ‖u.laplacian‖) ≤
          (eLpNorm u.contFun (ENNReal.ofReal 6) volume).toReal *
            (‖v.d12‖ + a * ‖v.laplacian‖)) ∧
    (∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, MemLp f (ENNReal.ofReal (6 / 5)) volume →
      ¬ f =ᵐ[volume] 0 →
      ¬ ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ, MemLp g (ENNReal.ofReal (6 / 5)) volume →
        (∫ x, ∫ y, coulombKernel a (x - y) * (g x * g y)) *
          (eLpNorm f (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2 ≤
        (∫ x, ∫ y, coulombKernel a (x - y) * (f x * f y)) *
          (eLpNorm g (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2) :=
  ⟨fun _ hu hmax ↦ rem1_2_zhao ha hu hmax,
    fun _ hf_mem hf_ne hmax ↦ rem1_2_xin ha hf_mem hf_ne hmax⟩

end Papers.arxiv_2607_05919

end
