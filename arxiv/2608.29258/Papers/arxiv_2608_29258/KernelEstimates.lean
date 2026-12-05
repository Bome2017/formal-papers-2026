module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D semilinear
Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_29258.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Kernel Bounds and Initial Data Regularity (`arXiv:2608.29258`, Section 3)

Regularity and derivative bounds for the auxiliary hypergeometric profile `epdAuxF`
(`Lemma \ref{lem:Phi}`), the Riemann kernels `epdKernel`, `epdK0`, `epdK1`
(`Lemma \ref{lem:kernel-pointwise}`), and compactly supported radial initial data profiles
`psiZero`, `psiOne`.

## Main declarations

* **Auxiliary hypergeometric profile (`Lemma \ref{lem:Phi}`)**:
  `epdAuxF_contDiffOn`, `epdAuxF_deriv_bounds`.
* **Pointwise kernel estimates (`Lemma \ref{lem:kernel-pointwise}`)**:
  `epdKernel_bound`, `epdKernel_deriv_bound`, `epdK_contDiffOn`, `epdK0_eq`,
  `epdK0_epdK1_bounds`.
* **Initial data regularity and support**:
  `radialSlice_contDiff`, `radialSlice_eq_zero_of_one_le_abs`, `psiZero_contDiff`,
  `psiOne_contDiff`, `psiZero_eq_zero_of_one_le_abs`, `psiOne_eq_zero_of_one_le_abs`,
  `deriv_psiZero_eq_zero_of_one_le_abs`, `initial_data_bounds`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex`:
  - Section 3:
    * `\label{lem:Phi}` (`\eqref{QQ-19}`): `epdAuxF_contDiffOn`, `epdAuxF_deriv_bounds`.
    * `\label{lem:kernel-pointwise}` (`\eqref{QQ-20}`, `\eqref{QQ-21}`):
      `epdKernel_bound`, `epdKernel_deriv_bound`, `epdK_contDiffOn`, `epdK0_epdK1_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2608_29258

/-! ### 1. Auxiliary Hypergeometric Profile (`Lemma \ref{lem:Phi}`) -/

section AuxProfile

/-- Smoothness of the single-variable profile `F_λ(Q) = Q^λ ₂F₁(-λ, -λ; 1; 1 - Q⁻¹)` on
`(1/2, ∞)` for every `λ : ℝ`. -/
theorem epdAuxF_contDiffOn (lam : ℝ) :
    ContDiffOn ℝ ∞ (epdAuxF lam) (Set.Ioi (1 / 2 : ℝ)) := by
  have hne : ∀ Q ∈ Set.Ioi (1 / 2 : ℝ), Q ≠ 0 := fun Q hQ ↦ by
    have : (1 / 2 : ℝ) < Q := hQ; linarith
  have hball : MapsTo (fun Q : ℝ ↦ 1 - Q⁻¹) (Set.Ioi (1 / 2 : ℝ)) (Metric.ball 0 1) := by
    intro Q hQ
    have hQpos : (0 : ℝ) < Q := lt_trans (by norm_num) hQ
    have hinv_pos : 0 < Q⁻¹ := inv_pos.mpr hQpos
    have hinv_lt : Q⁻¹ < 2 := (inv_lt_comm₀ hQpos (by norm_num)).mpr (by simpa using hQ)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hhyp : ContDiffOn ℝ ∞
      (ordinaryHypergeometric (-lam) (-lam) (1 : ℝ) : ℝ → ℝ) (Metric.ball 0 1) :=
    Hypergeometric.contDiffOn_ordinaryHypergeometric (-lam) (-lam) (1 : ℝ)
  exact (((contDiffOn_id (𝕜 := ℝ)).rpow_const_of_ne hne).mul
    (hhyp.comp ((contDiffOn_const (c := (1 : ℝ))).sub ((contDiffOn_id (𝕜 := ℝ)).inv hne))
      hball)).congr fun Q _ ↦ epdAuxF_def lam Q

private lemma contDiffOn_rpow_comp_inv (α : ℝ) {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ H (Metric.ball (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (fun q : ℝ ↦ q ^ α * H q⁻¹) (Set.Ioi 1) := by
  have hne : ∀ q ∈ Set.Ioi (1 : ℝ), q ≠ 0 := fun q hq ↦ by linarith [Set.mem_Ioi.mp hq]
  have hball : MapsTo (fun q : ℝ ↦ q⁻¹) (Set.Ioi (1 : ℝ)) (Metric.ball 0 1) := fun q hq ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by linarith [Set.mem_Ioi.mp hq]))]
    exact inv_lt_one_of_one_lt₀ (Set.mem_Ioi.mp hq)
  exact ((contDiffOn_id (𝕜 := ℝ)).rpow_const_of_ne hne).mul
    (hH.comp ((contDiffOn_id (𝕜 := ℝ)).inv hne) hball)

private lemma hasDerivAt_comp_inv_of_contDiffOn {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Metric.ball (0 : ℝ) 1)) {q : ℝ} (hq : 1 < q) :
    HasDerivAt (fun x : ℝ ↦ G x⁻¹) (-(q ^ 2)⁻¹ * deriv G q⁻¹) q := by
  have hball : q⁻¹ ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_lt_one_of_one_lt₀ hq
  have hdG : HasDerivAt G (deriv G q⁻¹) q⁻¹ :=
    ((hG.differentiableOn (by simp) q⁻¹ hball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hball)).hasDerivAt
  simpa [Function.comp_def, mul_comm] using hdG.comp q (hasDerivAt_inv (by linarith : q ≠ 0))

private lemma aux_rpow_hyper_deriv_bounds {α lam : ℝ} (hα : α ≤ lam) {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ H (Metric.ball (0 : ℝ) 1)) :
    ∃ C ≥ 0, ∀ Q : ℝ, 2 ≤ Q →
      |Q ^ α * H Q⁻¹| ≤ C * Q ^ lam ∧
      |deriv (fun q : ℝ ↦ q ^ α * H q⁻¹) Q| ≤ C * Q ^ (lam - 1) ∧
      |deriv (deriv (fun q : ℝ ↦ q ^ α * H q⁻¹)) Q| ≤ C * Q ^ (lam - 2) := by
  have hH1 := hH.deriv_of_isOpen Metric.isOpen_ball (m := ∞) (by simp)
  have hH2 := hH1.deriv_of_isOpen Metric.isOpen_ball (m := ∞) (by simp)
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Metric.ball (0 : ℝ) 1 := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hy.1]; linarith [hy.2]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hH.continuousOn.mono hsub)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hH1.continuousOn.mono hsub)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hH2.continuousOn.mono hsub)
  let M : ℝ := max 0 (max M₀ (max M₁ M₂))
  have hM0 : 0 ≤ M := le_max_left _ _
  let Φ : ℝ → ℝ := fun q ↦ q ^ α * H q⁻¹
  let Φ₁ : ℝ → ℝ := fun q ↦ α * q ^ (α - 1) * H q⁻¹ - q ^ (α - 2) * deriv H q⁻¹
  let Φ₂ : ℝ → ℝ := fun q ↦ α * (α - 1) * q ^ (α - 2) * H q⁻¹ +
    (2 - 2 * α) * q ^ (α - 3) * deriv H q⁻¹ + q ^ (α - 4) * deriv (deriv H) q⁻¹
  have hderiv1 : ∀ q > 1, HasDerivAt Φ (Φ₁ q) q := fun q hq ↦ by
    have hq0 : 0 < q := by linarith
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * q ^ (α - 1)) q := by
      simpa [one_mul, mul_comm] using (hasDerivAt_id' q).rpow_const (Or.inl hq0.ne')
    refine (hp.mul (hasDerivAt_comp_inv_of_contDiffOn hH hq)).congr_deriv ?_
    have hpow2 : q ^ α * (q ^ 2)⁻¹ = q ^ (α - 2) := by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]; congr 1
    dsimp only [Φ₁]; linear_combination -deriv H q⁻¹ * hpow2
  have hderiv2 : ∀ q > 1, HasDerivAt Φ₁ (Φ₂ q) q := fun q hq ↦ by
    have hq0 : 0 < q := by linarith
    have hp1 : HasDerivAt (fun x : ℝ ↦ α * x ^ (α - 1)) (α * (α - 1) * q ^ (α - 2)) q :=
      (((hasDerivAt_id' q).rpow_const (Or.inl hq0.ne') (p := α - 1)).const_mul α).congr_deriv
        (by rw [show α - 1 - 1 = α - 2 by ring]; ring)
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ (α - 2)) ((α - 2) * q ^ (α - 3)) q :=
      ((hasDerivAt_id' q).rpow_const (Or.inl hq0.ne') (p := α - 2)).congr_deriv
        (by rw [show α - 2 - 1 = α - 3 by ring]; ring)
    refine ((hp1.mul (hasDerivAt_comp_inv_of_contDiffOn hH hq)).sub
      (hp2.mul (hasDerivAt_comp_inv_of_contDiffOn hH1 hq))).congr_deriv ?_
    have hpow3 : q ^ (α - 1) * (q ^ 2)⁻¹ = q ^ (α - 3) := by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]; ring_nf
    have hpow4 : q ^ (α - 2) * (q ^ 2)⁻¹ = q ^ (α - 4) := by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]; ring_nf
    dsimp only [Φ₂]
    linear_combination -α * deriv H q⁻¹ * hpow3 + deriv (deriv H) q⁻¹ * hpow4
  let C : ℝ := (|α| * |α - 1| + |2 - 2 * α| + |α| + 2) * M
  refine ⟨C, by positivity, fun Q hQ ↦ ?_⟩
  have hQ1 : 1 < Q := by linarith
  have hQ_mem : Q⁻¹ ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨inv_nonneg.mpr (by linarith), (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)⟩
  have hH0 : |H Q⁻¹| ≤ M := (hM₀ Q⁻¹ hQ_mem).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hHd1 : |deriv H Q⁻¹| ≤ M := (hM₁ Q⁻¹ hQ_mem).trans
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hHd2 : |deriv (deriv H) Q⁻¹| ≤ M := (hM₂ Q⁻¹ hQ_mem).trans
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have hpow_le : ∀ p r : ℝ, p ≤ r → Q ^ p ≤ Q ^ r := fun p r hpr ↦
    Real.rpow_le_rpow_of_exponent_le (by linarith) hpr
  have hΦ_eq : deriv Φ =ᶠ[𝓝 Q] Φ₁ := by
    filter_upwards [isOpen_Ioi.mem_nhds hQ1] with q hq using (hderiv1 q hq).deriv
  have hnn_mul : 0 ≤ |α| * |α - 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 : 1 ≤ |α| * |α - 1| + |2 - 2 * α| + |α| + 2 := by
    linarith [abs_nonneg (2 - 2 * α), abs_nonneg α]
  have hcoef0 : M ≤ C := by dsimp only [C]; nlinarith
  have hcoef1 : (|α| + 1) * M ≤ C := by
    dsimp only [C]; have : 0 ≤ |2 - 2 * α| := abs_nonneg _; nlinarith
  have hcoef2 : (|α| * |α - 1| + |2 - 2 * α| + 1) * M ≤ C := by
    dsimp only [C]; have : 0 ≤ |α| := abs_nonneg α; nlinarith
  have hterm : ∀ c p e v : ℝ, p ≤ e → |v| ≤ M → |c * Q ^ p * v| ≤ |c| * M * Q ^ e :=
    fun c p e v hpe hv ↦ by
      have hpos : 0 < Q ^ p := Real.rpow_pos_of_pos (by linarith) _
      rw [abs_mul, abs_mul, abs_of_pos hpos]
      calc |c| * Q ^ p * |v| ≤ |c| * Q ^ e * M := mul_le_mul
            (mul_le_mul_of_nonneg_left (hpow_le p e hpe) (abs_nonneg _)) hv (abs_nonneg _)
            (by positivity)
        _ = |c| * M * Q ^ e := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h0 : |Q ^ α * H Q⁻¹| ≤ M * Q ^ lam := by
      simpa [one_mul, abs_one] using hterm 1 α lam (H Q⁻¹) hα hH0
    exact h0.trans (mul_le_mul_of_nonneg_right hcoef0 (by positivity))
  · rw [show deriv (fun q : ℝ ↦ q ^ α * H q⁻¹) Q = Φ₁ Q from (hderiv1 Q hQ1).deriv]
    dsimp only [Φ₁]
    have hb1 := hterm α (α - 1) (lam - 1) (H Q⁻¹) (by linarith) hH0
    have hb2 := hterm 1 (α - 2) (lam - 1) (deriv H Q⁻¹) (by linarith) hHd1
    simp only [one_mul, abs_one] at hb2
    have htri := abs_sub (α * Q ^ (α - 1) * H Q⁻¹) (Q ^ (α - 2) * deriv H Q⁻¹)
    calc |α * Q ^ (α - 1) * H Q⁻¹ - Q ^ (α - 2) * deriv H Q⁻¹|
        ≤ (|α| + 1) * M * Q ^ (lam - 1) := by linarith
      _ ≤ C * Q ^ (lam - 1) := mul_le_mul_of_nonneg_right hcoef1 (by positivity)
  · rw [show deriv (deriv (fun q : ℝ ↦ q ^ α * H q⁻¹)) Q = Φ₂ Q by
      rw [hΦ_eq.deriv_eq, (hderiv2 Q hQ1).deriv]]
    dsimp only [Φ₂]
    have hb1 := hterm (α * (α - 1)) (α - 2) (lam - 2) (H Q⁻¹) (by linarith) hH0
    have hb2 := hterm (2 - 2 * α) (α - 3) (lam - 2) (deriv H Q⁻¹) (by linarith) hHd1
    have hb3 := hterm 1 (α - 4) (lam - 2) (deriv (deriv H) Q⁻¹) (by linarith) hHd2
    simp only [one_mul, abs_one] at hb3
    rw [abs_mul α (α - 1)] at hb1
    have htri := (abs_add_le
      (α * (α - 1) * Q ^ (α - 2) * H Q⁻¹ + (2 - 2 * α) * Q ^ (α - 3) * deriv H Q⁻¹)
      (Q ^ (α - 4) * deriv (deriv H) Q⁻¹)).trans
      (add_le_add (abs_add_le (α * (α - 1) * Q ^ (α - 2) * H Q⁻¹)
        ((2 - 2 * α) * Q ^ (α - 3) * deriv H Q⁻¹)) le_rfl)
    calc _ ≤ (|α| * |α - 1| + |2 - 2 * α| + 1) * M * Q ^ (lam - 2) := by linarith
      _ ≤ C * Q ^ (lam - 2) := mul_le_mul_of_nonneg_right hcoef2 (by positivity)

/-- **Lemma `lem:Phi` (`\eqref{QQ-19}`)**: for `0 < λ < 1/2`, the `j`-th derivative (`j = 0, 1, 2`)
of `F_λ(Q)` satisfies `|F_λ^{(j)}(Q)| ≤ C Q^{λ - j}` for all `Q ≥ 1`. -/
theorem epdAuxF_deriv_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    ∃ C > 0, ∀ Q : ℝ, 1 ≤ Q →
      |epdAuxF lam Q| ≤ C * Q ^ lam ∧
      |deriv (epdAuxF lam) Q| ≤ C * Q ^ (lam - 1) ∧
      |deriv (deriv (epdAuxF lam)) Q| ≤ C * Q ^ (lam - 2) := by
  have hF_cd := epdAuxF_contDiffOn lam
  have hF1_cd := hF_cd.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
  have hF2_cd := hF1_cd.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
  have hsub12 : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (1 / 2 : ℝ) := fun Q hQ ↦
    Set.mem_Ioi.mpr (by linarith [hQ.1])
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF_cd.continuousOn.mono hsub12)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF1_cd.continuousOn.mono hsub12)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF2_cd.continuousOn.mono hsub12)
  let A : ℝ → ℝ := ordinaryHypergeometric (-lam) (-lam) (-2 * lam)
  let B : ℝ → ℝ := ordinaryHypergeometric (1 + lam) (1 + lam) (2 + 2 * lam)
  have hA_cd : ContDiffOn ℝ ∞ A (Metric.ball 0 1) :=
    Hypergeometric.contDiffOn_ordinaryHypergeometric (-lam) (-lam) (-2 * lam)
  have hB_cd : ContDiffOn ℝ ∞ B (Metric.ball 0 1) :=
    Hypergeometric.contDiffOn_ordinaryHypergeometric (1 + lam) (1 + lam) (2 + 2 * lam)
  obtain ⟨CA, hCA0, hCA⟩ := aux_rpow_hyper_deriv_bounds (le_refl lam) hA_cd
  obtain ⟨CB, hCB0, hCB⟩ := aux_rpow_hyper_deriv_bounds (by linarith : -1 - lam ≤ lam) hB_cd
  let c₀ : ℝ := Real.Gamma 1 * Real.Gamma (1 + 2 * lam) /
    (Real.Gamma (1 + lam) * Real.Gamma (1 + lam))
  let c₁ : ℝ := Real.Gamma 1 * Real.Gamma (-2 * lam - 1) /
    (Real.Gamma (-lam) * Real.Gamma (-lam))
  have hconn : ∀ Q : ℝ, 1 < Q →
      epdAuxF lam Q = c₀ * (Q ^ lam * A Q⁻¹) + c₁ * (Q ^ (-1 - lam) * B Q⁻¹) := fun Q hQ ↦ by
    have hQ0 : 0 < Q := by linarith
    have hx : 1 - Q⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [inv_lt_one_of_one_lt₀ hQ], by linarith [inv_pos.mpr hQ0]⟩
    have hcab : ∀ k : ℤ, (1 : ℝ) - (-lam) - (-lam) ≠ k := fun k hk ↦ by
      have hk1 : (1 : ℤ) < k := by exact_mod_cast (by linarith : (1 : ℝ) < k)
      have hk2 : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
      omega
    have hcr := Real.ordinaryHypergeometric_connection_one_sub (fun n ↦ by positivity) hcab hx
    rw [show (1 : ℝ) - (1 - Q⁻¹) = Q⁻¹ by ring,
      show (-lam) + (-lam) - (1 : ℝ) + 1 = -2 * lam by ring,
      show (-lam) + (-lam) - (1 : ℝ) = -2 * lam - 1 by ring,
      show (1 : ℝ) - (-lam) - (-lam) = 1 + 2 * lam by ring,
      show (1 : ℝ) - (-lam) = 1 + lam by ring,
      show (1 + 2 * lam) + (1 : ℝ) = 2 + 2 * lam by ring] at hcr
    rw [epdAuxF_def, hcr, mul_add]
    have hpow : Q ^ lam * (Q⁻¹) ^ (1 + 2 * lam) = Q ^ (-1 - lam) := by
      rw [Real.inv_rpow hQ0.le, ← Real.rpow_neg hQ0.le, ← Real.rpow_add hQ0]; congr 1; ring
    dsimp only [A, B, c₀, c₁]; linear_combination (c₁ * B Q⁻¹) * hpow
  let K₁₂ : ℝ := max (max M₀ 0) (max (max M₁ 0 * (2 : ℝ) ^ (1 - lam))
    (max M₂ 0 * (2 : ℝ) ^ (2 - lam)))
  let C : ℝ := max 1 (max K₁₂ (|c₀| * CA + |c₁| * CB))
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun Q hQ ↦ ?_⟩
  rcases le_or_gt Q 2 with hQ2 | hQ2
  · have hQ_mem : Q ∈ Set.Icc (1 : ℝ) 2 := ⟨hQ, hQ2⟩
    have hQpos : 0 < Q := by linarith
    have h1_j : ∀ j : ℝ, 0 ≤ j - lam → 1 ≤ (2 : ℝ) ^ (j - lam) * Q ^ (lam - j) := fun j hj ↦ by
      rw [show lam - j = -(j - lam) by ring, Real.rpow_neg hQpos.le]
      calc (1 : ℝ) = Q ^ (j - lam) * (Q ^ (j - lam))⁻¹ := by
            field_simp [(Real.rpow_pos_of_pos hQpos _).ne']
        _ ≤ (2 : ℝ) ^ (j - lam) * (Q ^ (j - lam))⁻¹ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hQpos.le hQ2 hj) (by positivity)
    have hK12_C : K₁₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hK0 : max M₀ 0 ≤ C := (le_max_left _ _).trans hK12_C
    have hK1 : max M₁ 0 * (2 : ℝ) ^ (1 - lam) ≤ C :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hK12_C
    have hK2 : max M₂ 0 * (2 : ℝ) ^ (2 - lam) ≤ C :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hK12_C
    refine ⟨?_, ?_, ?_⟩
    · calc |epdAuxF lam Q| ≤ M₀ := hM₀ Q hQ_mem
        _ ≤ max M₀ 0 := le_max_left _ _
        _ ≤ C * 1 := by linarith
        _ ≤ C * Q ^ lam := mul_le_mul_of_nonneg_left (Real.one_le_rpow hQ hlam0.le) (by positivity)
    · calc |deriv (epdAuxF lam) Q| ≤ M₁ := hM₁ Q hQ_mem
        _ ≤ max M₁ 0 := le_max_left _ _
        _ ≤ max M₁ 0 * ((2 : ℝ) ^ (1 - lam) * Q ^ (lam - 1)) :=
            le_mul_of_one_le_right (le_max_right _ _) (h1_j 1 (by linarith))
        _ = (max M₁ 0 * (2 : ℝ) ^ (1 - lam)) * Q ^ (lam - 1) := by ring
        _ ≤ C * Q ^ (lam - 1) := mul_le_mul_of_nonneg_right hK1 (by positivity)
    · calc |deriv (deriv (epdAuxF lam)) Q| ≤ M₂ := hM₂ Q hQ_mem
        _ ≤ max M₂ 0 := le_max_left _ _
        _ ≤ max M₂ 0 * ((2 : ℝ) ^ (2 - lam) * Q ^ (lam - 2)) :=
            le_mul_of_one_le_right (le_max_right _ _) (h1_j 2 (by linarith))
        _ = (max M₂ 0 * (2 : ℝ) ^ (2 - lam)) * Q ^ (lam - 2) := by ring
        _ ≤ C * Q ^ (lam - 2) := mul_le_mul_of_nonneg_right hK2 (by positivity)
  · have hcdA := contDiffOn_rpow_comp_inv lam hA_cd
    have hcdB := contDiffOn_rpow_comp_inv (-1 - lam) hB_cd
    have hd_G : deriv (epdAuxF lam) =ᶠ[𝓝 Q]
        fun q ↦ c₀ * deriv (fun x ↦ x ^ lam * A x⁻¹) q +
          c₁ * deriv (fun x ↦ x ^ (-1 - lam) * B x⁻¹) q := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (1 : ℝ) < Q)] with q hq
      have hq1 : q ∈ Set.Ioi (1 : ℝ) := hq
      have hdA := (hcdA.differentiableOn (by simp) q hq1).differentiableAt
        (isOpen_Ioi.mem_nhds hq1)
      have hdB := (hcdB.differentiableOn (by simp) q hq1).differentiableAt
        (isOpen_Ioi.mem_nhds hq1)
      have hFGq : epdAuxF lam =ᶠ[𝓝 q]
          fun x ↦ c₀ * (x ^ lam * A x⁻¹) + c₁ * (x ^ (-1 - lam) * B x⁻¹) := by
        filter_upwards [isOpen_Ioi.mem_nhds hq] with x hx using hconn x (Set.mem_Ioi.mp hx)
      rw [hFGq.deriv_eq]
      exact ((hdA.hasDerivAt.const_mul c₀).add (hdB.hasDerivAt.const_mul c₁)).deriv
    have hQ1 : Q ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr (by linarith)
    have hA_d := ((hcdA.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).differentiableOn
      (by simp) Q hQ1).differentiableAt (isOpen_Ioi.mem_nhds hQ1)
    have hB_d := ((hcdB.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).differentiableOn
      (by simp) Q hQ1).differentiableAt (isOpen_Ioi.mem_nhds hQ1)
    have hdd_G : deriv (deriv (epdAuxF lam)) Q =
        c₀ * deriv (deriv (fun x ↦ x ^ lam * A x⁻¹)) Q +
          c₁ * deriv (deriv (fun x ↦ x ^ (-1 - lam) * B x⁻¹)) Q := by
      rw [hd_G.deriv_eq]
      exact ((hA_d.hasDerivAt.const_mul c₀).add (hB_d.hasDerivAt.const_mul c₁)).deriv
    obtain ⟨hA0, hA1, hA2⟩ := hCA Q hQ2.le
    obtain ⟨hB0, hB1, hB2⟩ := hCB Q hQ2.le
    have hC_ge : |c₀| * CA + |c₁| * CB ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hcomb : ∀ a b e : ℝ, |a| ≤ CA * Q ^ e → |b| ≤ CB * Q ^ e →
        |c₀ * a + c₁ * b| ≤ C * Q ^ e := fun a b e ha hb ↦ by
      have htri := abs_add_le (c₀ * a) (c₁ * b)
      rw [abs_mul, abs_mul] at htri
      calc |c₀ * a + c₁ * b| ≤ |c₀| * |a| + |c₁| * |b| := htri
        _ ≤ |c₀| * (CA * Q ^ e) + |c₁| * (CB * Q ^ e) := by gcongr
        _ = (|c₀| * CA + |c₁| * CB) * Q ^ e := by ring
        _ ≤ C * Q ^ e := mul_le_mul_of_nonneg_right hC_ge (by positivity)
    exact ⟨by rw [hconn Q (by linarith)]; exact hcomb _ _ lam hA0 hB0,
      by rw [hd_G.eq_of_nhds]; exact hcomb _ _ (lam - 1) hA1 hB1,
      by rw [hdd_G]; exact hcomb _ _ (lam - 2) hA2 hB2⟩

end AuxProfile

/-! ### 2. Kernel Regularity and Pointwise Bounds (`Lemma \ref{lem:kernel-pointwise}`) -/

section KernelBounds

private lemma epdD_pos_of_sq_lt {t s y : ℝ} (ht : 0 < t) (hs : 0 < s) (hy : y ^ 2 < t ^ 2 + s ^ 2) :
    0 < epdD t s y :=
  lt_of_lt_of_le (by positivity) (epdD_gt_two_mul hy).le

private lemma epdQ_gt_half_of_sq_lt {t s y : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hy : y ^ 2 < t ^ 2 + s ^ 2) :
    1 / 2 < epdQ t s y := by
  rw [epdQ_def, lt_div_iff₀ (by positivity)]
  linarith [epdD_gt_two_mul hy]

private lemma epdKernel_pointwise_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    ∃ C > 0, ∀ t s y : ℝ, 1 ≤ s → s ≤ t → |y| ≤ t - s →
      |epdKernel lam t s y| ≤ C * epdQ t s y ^ lam ∧
      |deriv (fun z ↦ epdKernel lam t s z) y| ≤ C * epdQ t s y ^ lam * (|y| / epdD t s y) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := epdAuxF_deriv_bounds hlam0 hlam1
  let C : ℝ := (4 : ℝ) ^ lam * C₀ * 2
  have h4pos : 0 < (4 : ℝ) ^ lam := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C, by positivity, fun t s y hs hst hy ↦ ?_⟩
  have ht : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hQ_ge : 1 ≤ epdQ t s y := epdQ_ge_one ht hs0 (by rwa [abs_of_nonneg (sub_nonneg.mpr hst)])
  have hQ_pos : 0 < epdQ t s y := by linarith
  have hy_sq : y ^ 2 < t ^ 2 + s ^ 2 := by
    have h1 : y ^ 2 ≤ (t - s) ^ 2 := by rw [← sq_abs y]; gcongr
    nlinarith
  have hD_pos : 0 < epdD t s y := epdD_pos_of_sq_lt ht hs0 hy_sq
  obtain ⟨hF0, hF1, _⟩ := hC₀ (epdQ t s y) hQ_ge
  refine ⟨?_, ?_⟩
  · rw [epdKernel_eq_four_rpow_mul_epdAuxF lam ht hs0 hD_pos, abs_mul, abs_of_pos h4pos]
    have hnonneg : 0 ≤ (4 : ℝ) ^ lam * C₀ * epdQ t s y ^ lam := by positivity
    calc (4 : ℝ) ^ lam * |epdAuxF lam (epdQ t s y)|
        ≤ (4 : ℝ) ^ lam * (C₀ * epdQ t s y ^ lam) := mul_le_mul_of_nonneg_left hF0 h4pos.le
      _ ≤ C * epdQ t s y ^ lam := by dsimp only [C]; linarith
  · have hopen : IsOpen { z : ℝ | z ^ 2 < t ^ 2 + s ^ 2 } :=
      isOpen_lt (continuous_pow 2) continuous_const
    have hev : (fun z ↦ epdKernel lam t s z) =ᶠ[𝓝 y]
        fun z ↦ (4 : ℝ) ^ lam * epdAuxF lam (epdQ t s z) := by
      filter_upwards [hopen.mem_nhds hy_sq] with z hz
      exact epdKernel_eq_four_rpow_mul_epdAuxF lam ht hs0 (epdD_pos_of_sq_lt ht hs0 hz)
    have hdF : HasDerivAt (epdAuxF lam) (deriv (epdAuxF lam) (epdQ t s y)) (epdQ t s y) :=
      (((epdAuxF_contDiffOn lam).differentiableOn (by simp) (epdQ t s y)
        (epdQ_gt_half_of_sq_lt ht hs0 hy_sq)).differentiableAt
          (isOpen_Ioi.mem_nhds (epdQ_gt_half_of_sq_lt ht hs0 hy_sq))).hasDerivAt
    have hdQ : HasDerivAt (fun z ↦ epdQ t s z) (-y / (2 * t * s)) y := by
      have hfun : (fun z ↦ epdQ t s z) = fun z ↦ ((t + s) ^ 2 - z ^ 2) / (4 * t * s) :=
        funext fun z ↦ by rw [epdQ_def, epdD_def]
      rw [hfun]
      have hnum : HasDerivAt (fun z : ℝ ↦ (t + s) ^ 2 - z ^ 2) (0 - 2 * y) y :=
        (hasDerivAt_const y _).sub (by simpa using hasDerivAt_pow 2 y)
      refine (hnum.div_const (4 * t * s)).congr_deriv ?_
      field_simp [ht.ne', hs0.ne']; ring
    have hcomp := (hdF.comp y hdQ).const_mul ((4 : ℝ) ^ lam)
    dsimp only [Function.comp_def] at hcomp
    rw [hev.deriv_eq, hcomp.deriv]
    have hQ_deriv_eq : -y / (2 * t * s) = -(2 * y / epdD t s y) * epdQ t s y := by
      rw [epdQ_def]; field_simp [ht.ne', hs0.ne', hD_pos.ne']; ring
    have hQ_rpow : epdQ t s y ^ (lam - 1) * epdQ t s y = epdQ t s y ^ lam := by
      conv_rhs => rw [show lam = (lam - 1) + 1 by ring]
      rw [Real.rpow_add hQ_pos, Real.rpow_one]
    rw [hQ_deriv_eq]
    simp only [abs_mul, abs_neg, abs_div, abs_of_pos h4pos, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hD_pos, abs_of_pos hQ_pos]
    calc (4 : ℝ) ^ lam * (|deriv (epdAuxF lam) (epdQ t s y)| *
          (2 * |y| / epdD t s y * epdQ t s y))
        ≤ (4 : ℝ) ^ lam * ((C₀ * epdQ t s y ^ (lam - 1)) *
            (2 * |y| / epdD t s y * epdQ t s y)) := by gcongr
      _ = C * (epdQ t s y ^ (lam - 1) * epdQ t s y) * (|y| / epdD t s y) := by
          dsimp only [C]; ring
      _ = C * epdQ t s y ^ lam * (|y| / epdD t s y) := by rw [hQ_rpow]

/-- Pointwise bound `\eqref{QQ-20}` for `E_λ(t, s, y)`. -/
theorem epdKernel_bound {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    ∃ C > 0, ∀ t s y : ℝ, 1 ≤ s → s ≤ t → |y| ≤ t - s →
      |epdKernel lam t s y| ≤ C * epdQ t s y ^ lam := by
  obtain ⟨C, hC0, hC⟩ := epdKernel_pointwise_bounds hlam0 hlam1
  exact ⟨C, hC0, fun t s y hs hst hy ↦ (hC t s y hs hst hy).1⟩

/-- Pointwise derivative bound `\eqref{QQ-20}` for `∂_y E_λ(t, s, y)`. -/
theorem epdKernel_deriv_bound {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    ∃ C > 0, ∀ t s y : ℝ, 1 ≤ s → s ≤ t → |y| ≤ t - s →
      |deriv (fun z ↦ epdKernel lam t s z) y| ≤ C * epdQ t s y ^ lam * (|y| / epdD t s y) := by
  obtain ⟨C, hC0, hC⟩ := epdKernel_pointwise_bounds hlam0 hlam1
  exact ⟨C, hC0, fun t s y hs hst hy ↦ (hC t s y hs hst hy).2⟩

/-- Explicit representation `\eqref{QQ-26}` for `K_0(t, y) = -∂_s E_λ(t, 1, y)` on
`{(t, y) | 0 < t ∧ y² < t² + 1}`. -/
theorem epdK0_eq (lam : ℝ) {t y : ℝ} (ht : 0 < t) (hy : y ^ 2 < t ^ 2 + 1) :
    epdK0 lam t y =
      -(4 : ℝ) ^ lam * deriv (epdAuxF lam) (epdQ t 1 y) *
        (epdQ t 1 y * (2 * (t + 1) / epdD t 1 y - 1)) := by
  let S : Set ℝ := { s : ℝ | 0 < s ∧ y ^ 2 < t ^ 2 + s ^ 2 }
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_pow 2)))
  have h1S : (1 : ℝ) ∈ S := ⟨one_pos, by simpa using hy⟩
  have hev : (fun s ↦ epdKernel lam t s y) =ᶠ[𝓝 1]
      fun s ↦ (4 : ℝ) ^ lam * epdAuxF lam (epdQ t s y) := by
    filter_upwards [hS.mem_nhds h1S] with s hs
    exact epdKernel_eq_four_rpow_mul_epdAuxF lam ht hs.1 (epdD_pos_of_sq_lt ht hs.1 hs.2)
  have hD1 : 0 < epdD t 1 y := epdD_pos_of_sq_lt ht one_pos (by simpa using hy)
  have hQ1 : 1 / 2 < epdQ t 1 y := epdQ_gt_half_of_sq_lt ht one_pos (by simpa using hy)
  have hdF : HasDerivAt (epdAuxF lam) (deriv (epdAuxF lam) (epdQ t 1 y)) (epdQ t 1 y) :=
    (((epdAuxF_contDiffOn lam).differentiableOn (by simp) (epdQ t 1 y) hQ1).differentiableAt
      (isOpen_Ioi.mem_nhds hQ1)).hasDerivAt
  have hdQ : HasDerivAt (fun s ↦ epdQ t s y)
      (epdQ t 1 y * (2 * (t + 1) / epdD t 1 y - 1)) 1 := by
    have hfun : (fun s ↦ epdQ t s y) = fun s ↦ ((t + s) ^ 2 - y ^ 2) / (4 * t * s) :=
      funext fun s ↦ by rw [epdQ_def, epdD_def]
    rw [hfun]
    have hnum : HasDerivAt (fun s : ℝ ↦ (t + s) ^ 2 - y ^ 2) (2 * (t + 1)) 1 := by
      simpa using (((hasDerivAt_id 1).const_add t).pow 2).sub_const (y ^ 2)
    have hden : HasDerivAt (fun s : ℝ ↦ 4 * t * s) (4 * t) 1 := by
      simpa using (hasDerivAt_id 1).const_mul (4 * t)
    refine (hnum.div hden (by linarith)).congr_deriv ?_
    rw [epdQ_def, epdD_def]
    have hD1' : (t + 1) ^ 2 - y ^ 2 ≠ 0 := by simpa [epdD_def] using hD1.ne'
    field_simp [ht.ne', hD1']
  have hcomp := (hdF.comp 1 hdQ).const_mul ((4 : ℝ) ^ lam)
  dsimp only [Function.comp_def] at hcomp
  rw [epdK0_def, hev.deriv_eq, hcomp.deriv]; ring

/-- Joint `C^∞` smoothness of `K_1(t, y)` and `K_0(t, y)` on `{(t, y) | 0 < t ∧ y² < t² + 1}`. -/
theorem epdK_contDiffOn (lam : ℝ) :
    let Ω : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 }
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ epdK1 lam p.1 p.2) Ω ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ epdK0 lam p.1 p.2) Ω := by
  intro Ω
  have hD_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ epdD p.1 1 p.2) Ω :=
    (((contDiffOn_fst.add (contDiffOn_const (c := (1 : ℝ)))).pow 2).sub
      (contDiffOn_snd.pow 2)).congr fun p _ ↦ epdD_def p.1 1 p.2
  have hQ_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ epdQ p.1 1 p.2) Ω :=
    (hD_cd.div (((contDiffOn_const (c := (4 : ℝ))).mul contDiffOn_fst).mul
      (contDiffOn_const (c := (1 : ℝ))))
      fun p hp ↦ by have : 0 < p.1 := hp.1; positivity).congr
      fun p _ ↦ epdQ_def p.1 1 p.2
  have hQ_maps : MapsTo (fun p : ℝ × ℝ ↦ epdQ p.1 1 p.2) Ω (Set.Ioi (1 / 2 : ℝ)) :=
    fun p hp ↦ epdQ_gt_half_of_sq_lt hp.1 one_pos (by simpa using hp.2)
  have hF_cd := epdAuxF_contDiffOn lam
  have hF1_cd := hF_cd.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
  refine ⟨?_, ?_⟩
  · refine ((contDiffOn_const (c := (4 : ℝ) ^ lam)).mul (hF_cd.comp hQ_cd hQ_maps)).congr
        fun p hp ↦ ?_
    rw [epdK1_def]
    exact epdKernel_eq_four_rpow_mul_epdAuxF lam hp.1 one_pos
      (epdD_pos_of_sq_lt hp.1 one_pos (by simpa using hp.2))
  · have hD_ne : ∀ p ∈ Ω, epdD p.1 1 p.2 ≠ 0 :=
      fun p hp ↦ (epdD_pos_of_sq_lt hp.1 one_pos (by simpa using hp.2)).ne'
    have hfac : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ epdQ p.1 1 p.2 * (2 * (p.1 + 1) / epdD p.1 1 p.2 - 1)) Ω :=
      hQ_cd.mul
        (((contDiffOn_const.mul (contDiffOn_fst.add contDiffOn_const)).div hD_cd hD_ne).sub
          contDiffOn_const)
    exact (((contDiffOn_const (c := -(4 : ℝ) ^ lam)).mul
      (hF1_cd.comp hQ_cd hQ_maps)).mul hfac).congr fun p hp ↦ epdK0_eq lam hp.1 hp.2

/-- Pointwise bounds `\eqref{QQ-21}` for `K_0, K_1` and their `y`-derivatives for `0 < λ < 1/2`. -/
theorem epdK0_epdK1_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    ∃ C > 0, ∀ t y : ℝ, 1 ≤ t → |y| ≤ t - 1 →
      |epdK0 lam t y| ≤ C * epdQ t 1 y ^ lam ∧
      |epdK1 lam t y| ≤ C * epdQ t 1 y ^ lam ∧
      |deriv (fun z ↦ epdK0 lam t z) y| ≤ C * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) ∧
      |deriv (fun z ↦ epdK1 lam t z) y| ≤ C * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := epdAuxF_deriv_bounds hlam0 hlam1
  obtain ⟨CK, hCK_pos, hCK⟩ := epdKernel_pointwise_bounds hlam0 hlam1
  let C : ℝ := max CK ((4 : ℝ) ^ lam * C₀ * 4)
  have h4pos : 0 < (4 : ℝ) ^ lam := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C, lt_of_lt_of_le hCK_pos (le_max_left _ _), fun t y ht hy ↦ ?_⟩
  have hK1 := hCK t 1 y le_rfl ht hy
  have ht0 : 0 < t := by linarith
  have hy_sq : y ^ 2 < t ^ 2 + 1 := by
    have h1 : y ^ 2 ≤ (t - 1) ^ 2 := by rw [← sq_abs y]; gcongr
    nlinarith
  have hD_pos : 0 < epdD t 1 y := epdD_pos_of_sq_lt ht0 one_pos (by simpa using hy_sq)
  have hD_ge : 4 * t ≤ epdD t 1 y := by
    simpa [mul_one] using epdD_ge_four_mul (t := t) (s := 1) (σ := y)
      (by rwa [abs_of_nonneg (by linarith : 0 ≤ t - 1)])
  have hQ_ge : 1 ≤ epdQ t 1 y := epdQ_ge_one ht0 one_pos
    (by rwa [abs_of_nonneg (by linarith : 0 ≤ t - 1)])
  have hQ_pos : 0 < epdQ t 1 y := by linarith
  obtain ⟨_, hF1, hF2⟩ := hC₀ (epdQ t 1 y) hQ_ge
  have hP_bd : |epdQ t 1 y * (2 * (t + 1) / epdD t 1 y - 1)| ≤ epdQ t 1 y := by
    have h01 : 0 < 2 * (t + 1) / epdD t 1 y := div_pos (by linarith) hD_pos
    have hle1 : 2 * (t + 1) / epdD t 1 y ≤ 1 := by rw [div_le_one hD_pos]; linarith
    rw [abs_mul, abs_of_pos hQ_pos]
    exact mul_le_of_le_one_right hQ_pos.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hQ_rpow1 : epdQ t 1 y ^ (lam - 1) * epdQ t 1 y = epdQ t 1 y ^ lam := by
    conv_rhs => rw [show lam = (lam - 1) + 1 by ring]
    rw [Real.rpow_add hQ_pos, Real.rpow_one]
  have hQ_rpow2 : epdQ t 1 y ^ (lam - 2) * epdQ t 1 y * epdQ t 1 y = epdQ t 1 y ^ lam := by
    conv_rhs => rw [show lam = (lam - 2) + 1 + 1 by ring]
    rw [Real.rpow_add hQ_pos, Real.rpow_add hQ_pos, Real.rpow_one]
  have hK0_bd : |epdK0 lam t y| ≤ C * epdQ t 1 y ^ lam := by
    rw [epdK0_eq lam ht0 hy_sq, abs_mul, abs_mul, abs_neg, abs_of_pos h4pos]
    have h4C : (4 : ℝ) ^ lam * C₀ ≤ C := by
      have : 0 ≤ (4 : ℝ) ^ lam * C₀ := by positivity
      exact le_trans (by linarith) (le_max_right CK ((4 : ℝ) ^ lam * C₀ * 4))
    calc (4 : ℝ) ^ lam * |deriv (epdAuxF lam) (epdQ t 1 y)| *
          |epdQ t 1 y * (2 * (t + 1) / epdD t 1 y - 1)|
        ≤ (4 : ℝ) ^ lam * (C₀ * epdQ t 1 y ^ (lam - 1)) * epdQ t 1 y := by gcongr
      _ = ((4 : ℝ) ^ lam * C₀) * (epdQ t 1 y ^ (lam - 1) * epdQ t 1 y) := by ring
      _ = ((4 : ℝ) ^ lam * C₀) * epdQ t 1 y ^ lam := by rw [hQ_rpow1]
      _ ≤ C * epdQ t 1 y ^ lam := by gcongr
  have hK0_deriv_bd :
      |deriv (fun z ↦ epdK0 lam t z) y| ≤ C * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by
    let P : ℝ → ℝ := fun z ↦ (1 - t ^ 2 + z ^ 2) / (4 * t)
    have hP_eq : ∀ z, z ^ 2 < t ^ 2 + 1 →
        epdQ t 1 z * (2 * (t + 1) / epdD t 1 z - 1) = P z := fun z hz ↦ by
      have hDz : (t + 1) ^ 2 - z ^ 2 ≠ 0 := by
        have h := epdD_pos_of_sq_lt ht0 one_pos (by simpa using hz)
        rw [epdD_def] at h; exact h.ne'
      rw [epdQ_def, epdD_def, mul_one]; dsimp only [P]; field_simp [ht0.ne', hDz]; ring
    have hev : (fun z ↦ epdK0 lam t z) =ᶠ[𝓝 y]
        fun z ↦ -(4 : ℝ) ^ lam * deriv (epdAuxF lam) (epdQ t 1 z) * P z := by
      filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hy_sq] with z hz
      rw [epdK0_eq lam ht0 hz, hP_eq z hz]
    have hF1_cd := (epdAuxF_contDiffOn lam).deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
    have hQ_mem := epdQ_gt_half_of_sq_lt ht0 one_pos (by simpa using hy_sq)
    have hdF' := ((hF1_cd.differentiableOn (by simp) (epdQ t 1 y) hQ_mem).differentiableAt
      (isOpen_Ioi.mem_nhds hQ_mem)).hasDerivAt
    have hdQ : HasDerivAt (fun z ↦ epdQ t 1 z) (-2 * epdQ t 1 y * (y / epdD t 1 y)) y := by
      have hfun : (fun z ↦ epdQ t 1 z) = fun z ↦ ((t + 1) ^ 2 - z ^ 2) / (4 * t) :=
        funext fun z ↦ by rw [epdQ_def, epdD_def, mul_one]
      rw [hfun]
      refine (((hasDerivAt_const y _).sub (by simpa using hasDerivAt_pow 2 y)).div_const
        (4 * t)).congr_deriv ?_
      rw [epdQ_def]; field_simp [ht0.ne', hD_pos.ne']; ring
    have hdP : HasDerivAt P (2 * epdQ t 1 y * (y / epdD t 1 y)) y := by
      refine (((hasDerivAt_const y _).add (by simpa using hasDerivAt_pow 2 y)).div_const
        (4 * t)).congr_deriv ?_
      have hD1' : (t + 1) ^ 2 - y ^ 2 ≠ 0 := by
        have h := hD_pos; rw [epdD_def] at h; exact h.ne'
      rw [epdQ_def, epdD_def, mul_one]; field_simp [ht0.ne', hD1']; ring
    have hd_prod : HasDerivAt
        (fun z ↦ -(4 : ℝ) ^ lam * deriv (epdAuxF lam) (epdQ t 1 z) * P z)
        (-(4 : ℝ) ^ lam * (deriv (deriv (epdAuxF lam)) (epdQ t 1 y) *
            (-2 * epdQ t 1 y * (y / epdD t 1 y)) * P y +
          deriv (epdAuxF lam) (epdQ t 1 y) * (2 * epdQ t 1 y * (y / epdD t 1 y)))) y := by
      have h1 := ((hdF'.comp y hdQ).const_mul (-(4 : ℝ) ^ lam)).mul hdP
      dsimp only [Function.comp_def] at h1; exact h1.congr_deriv (by ring)
    rw [hev.deriv_eq, hd_prod.deriv, abs_mul, abs_neg, abs_of_pos h4pos]
    have hPy_le : |P y| ≤ epdQ t 1 y := by rw [← hP_eq y hy_sq]; exact hP_bd
    have ht1 : |deriv (deriv (epdAuxF lam)) (epdQ t 1 y) *
        (-2 * epdQ t 1 y * (y / epdD t 1 y)) * P y| ≤
        (2 * C₀) * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by
      simp only [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hQ_pos, abs_of_pos hD_pos]
      calc |deriv (deriv (epdAuxF lam)) (epdQ t 1 y)| *
            (2 * epdQ t 1 y * (|y| / epdD t 1 y)) * |P y|
          ≤ (C₀ * epdQ t 1 y ^ (lam - 2)) * (2 * epdQ t 1 y * (|y| / epdD t 1 y)) *
              epdQ t 1 y := by gcongr
        _ = 2 * C₀ * (epdQ t 1 y ^ (lam - 2) * epdQ t 1 y * epdQ t 1 y) *
              (|y| / epdD t 1 y) := by ring
        _ = (2 * C₀) * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by rw [hQ_rpow2]
    have ht2 : |deriv (epdAuxF lam) (epdQ t 1 y) * (2 * epdQ t 1 y * (y / epdD t 1 y))| ≤
        (2 * C₀) * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by
      simp only [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hQ_pos, abs_of_pos hD_pos]
      calc |deriv (epdAuxF lam) (epdQ t 1 y)| * (2 * epdQ t 1 y * (|y| / epdD t 1 y))
          ≤ (C₀ * epdQ t 1 y ^ (lam - 1)) * (2 * epdQ t 1 y * (|y| / epdD t 1 y)) := by gcongr
        _ = 2 * C₀ * (epdQ t 1 y ^ (lam - 1) * epdQ t 1 y) * (|y| / epdD t 1 y) := by ring
        _ = (2 * C₀) * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by rw [hQ_rpow1]
    have hsum_bd : |deriv (deriv (epdAuxF lam)) (epdQ t 1 y) *
          (-2 * epdQ t 1 y * (y / epdD t 1 y)) * P y +
        deriv (epdAuxF lam) (epdQ t 1 y) * (2 * epdQ t 1 y * (y / epdD t 1 y))| ≤
        (4 * C₀) * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by
      linarith [abs_add_le
        (deriv (deriv (epdAuxF lam)) (epdQ t 1 y) * (-2 * epdQ t 1 y * (y / epdD t 1 y)) * P y)
        (deriv (epdAuxF lam) (epdQ t 1 y) * (2 * epdQ t 1 y * (y / epdD t 1 y)))]
    calc (4 : ℝ) ^ lam * |deriv (deriv (epdAuxF lam)) (epdQ t 1 y) *
          (-2 * epdQ t 1 y * (y / epdD t 1 y)) * P y +
          deriv (epdAuxF lam) (epdQ t 1 y) * (2 * epdQ t 1 y * (y / epdD t 1 y))|
        ≤ (4 : ℝ) ^ lam * ((4 * C₀) * epdQ t 1 y ^ lam * (|y| / epdD t 1 y)) := by gcongr
      _ = ((4 : ℝ) ^ lam * C₀ * 4) * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by ring
      _ ≤ C * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by gcongr; exact le_max_right _ _
  refine ⟨hK0_bd, ?_, hK0_deriv_bd, ?_⟩
  · calc |epdK1 lam t y| ≤ CK * epdQ t 1 y ^ lam := by simpa [epdK1_def] using hK1.1
      _ ≤ C * epdQ t 1 y ^ lam := by gcongr; exact le_max_left _ _
  · calc |deriv (fun z ↦ epdK1 lam t z) y|
        ≤ CK * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by simpa [epdK1_def] using hK1.2
      _ ≤ C * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := by gcongr; exact le_max_left _ _

end KernelBounds

/-! ### 3. Initial Data and Homogeneous Solution Regularity, Symmetry, and Cone Support -/

section InitialData

private lemma single_zero_eq_smul (r : ℝ) :
    EuclideanSpace.single 0 r = r • (EuclideanSpace.single 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) := by
  ext i; simp [PiLp.smul_apply, PiLp.single_apply]

/-- Smoothness of the radial slice `r ↦ f(r e_1)` for `f ∈ C^∞(ℝ³)`. -/
theorem radialSlice_contDiff {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialSlice f) := by
  have heq : radialSlice f = fun r ↦ f (r • EuclideanSpace.single 0 (1 : ℝ)) :=
    funext fun r ↦ by rw [radialSlice_def, single_zero_eq_smul]
  rw [heq]; exact hf.comp (contDiff_id.smul contDiff_const)

/-- Vanishing of the radial slice outside the open unit ball when `tsupport f ⊆ closedBall 0 1`. -/
theorem radialSlice_eq_zero_of_one_le_abs {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (hsupp : tsupport f ⊆ Metric.closedBall 0 1) {r : ℝ} (hr : 1 ≤ |r|) :
    radialSlice f r = 0 := by
  have hgt : ∀ s : ℝ, 1 < |s| → radialSlice f s = 0 := fun s hs ↦ by
    rw [radialSlice_def]; by_contra hne
    have hle := mem_closedBall_zero_iff.mp (hsupp (subset_closure hne))
    simp [PiLp.norm_single] at hle; linarith
  have hcont : Continuous (radialSlice f) := by
    have heq : radialSlice f = fun s ↦ f (s • EuclideanSpace.single 0 (1 : ℝ)) :=
      funext fun s ↦ by rw [radialSlice_def, single_zero_eq_smul]
    rw [heq]; exact hf.comp (continuous_id.smul continuous_const)
  have harg : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * r) atTop (𝓝 r) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat).mul_const r
  have hzero : ∀ n : ℕ, radialSlice f ((1 + 1 / ((n : ℝ) + 1)) * r) = 0 := fun n ↦ by
    refine hgt _ ?_
    have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    have h1 : (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [abs_mul, abs_of_pos hpos]; nlinarith
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp harg)
    (tendsto_const_nhds.congr fun n ↦ (hzero n).symm)

/-- Smoothness of `ψ_0(r) = r u_0(r)` for `u_0 ∈ C^∞(ℝ³)`. -/
theorem psiZero_contDiff {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) :
    ContDiff ℝ ∞ (psiZero u₀) := by
  have heq : psiZero u₀ = fun r ↦ r * radialSlice u₀ r := funext fun r ↦ psiZero_def u₀ r
  rw [heq]; exact contDiff_id.mul (radialSlice_contDiff hu₀)

/-- Smoothness of `ψ_1(r) = r(u_1(r) + (μ/2) u_0(r))` for `u_0, u_1 ∈ C^∞(ℝ³)`. -/
theorem psiOne_contDiff {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu₀ : ContDiff ℝ ∞ u₀)
    (hu₁ : ContDiff ℝ ∞ u₁) (μ : ℝ) :
    ContDiff ℝ ∞ (psiOne u₀ u₁ μ) := by
  have heq : psiOne u₀ u₁ μ = fun r ↦ r * (radialSlice u₁ r + liouvilleA μ * radialSlice u₀ r) :=
    funext fun r ↦ psiOne_def u₀ u₁ μ r
  rw [heq]
  exact contDiff_id.mul ((radialSlice_contDiff hu₁).add
    (contDiff_const.mul (radialSlice_contDiff hu₀)))

/-- Vanishing of `ψ_0` on `{r | 1 ≤ |r|}` when `u_0` is continuous and supported in
`closedBall 0 1`. -/
theorem psiZero_eq_zero_of_one_le_abs {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu₀ : Continuous u₀)
    (hsupp : tsupport u₀ ⊆ Metric.closedBall 0 1) {r : ℝ} (hr : 1 ≤ |r|) :
    psiZero u₀ r = 0 := by
  rw [psiZero_def, radialSlice_eq_zero_of_one_le_abs hu₀ hsupp hr, mul_zero]

/-- Vanishing of `ψ_1` on `{r | 1 ≤ |r|}` when `u_0, u_1` are continuous and supported in
`closedBall 0 1`. -/
theorem psiOne_eq_zero_of_one_le_abs {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : Continuous u₀) (hu₁ : Continuous u₁)
    (hsupp₀ : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hsupp₁ : tsupport u₁ ⊆ Metric.closedBall 0 1) (μ : ℝ) {r : ℝ} (hr : 1 ≤ |r|) :
    psiOne u₀ u₁ μ r = 0 := by
  rw [psiOne_def, radialSlice_eq_zero_of_one_le_abs hu₀ hsupp₀ hr,
    radialSlice_eq_zero_of_one_le_abs hu₁ hsupp₁ hr]; ring

/-- Vanishing of `ψ_0'` on `{r | 1 ≤ |r|}` when `u_0 ∈ C^∞(ℝ³)` is supported in `closedBall 0 1`. -/
theorem deriv_psiZero_eq_zero_of_one_le_abs {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hsupp : tsupport u₀ ⊆ Metric.closedBall 0 1) {r : ℝ} (hr : 1 ≤ |r|) :
    deriv (psiZero u₀) r = 0 := by
  have hgt : ∀ s : ℝ, 1 < |s| → deriv (psiZero u₀) s = 0 := fun s hs ↦ by
    have hev : psiZero u₀ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with y hy
      exact psiZero_eq_zero_of_one_le_abs hu₀.continuous hsupp hy.le
    rw [hev.deriv_eq, deriv_const]
  have hcont : Continuous (deriv (psiZero u₀)) :=
    (psiZero_contDiff hu₀).continuous_deriv (by simp)
  rcases le_abs.mp hr with hr1 | hr1
  · have harg : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp harg)
      (tendsto_const_nhds.congr fun n ↦ (hgt _ (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact lt_abs.mpr (Or.inl (by linarith)))).symm)
  · have harg : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp harg)
      (tendsto_const_nhds.congr fun n ↦ (hgt _ (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact lt_abs.mpr (Or.inr (by linarith)))).symm)

/-- Uniform bounds on `ψ_0`, `ψ_0'`, and `ψ_1` on `ℝ` for smooth compactly supported initial data.
-/
theorem initial_data_bounds {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hsupp₀ : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hsupp₁ : tsupport u₁ ⊆ Metric.closedBall 0 1) (μ : ℝ) :
    ∃ M > 0, ∀ r : ℝ,
      |psiZero u₀ r| ≤ M ∧ |deriv (psiZero u₀) r| ≤ M ∧ |psiOne u₀ u₁ μ r| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (psiZero_contDiff hu₀).continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((psiZero_contDiff hu₀).continuous_deriv (by simp)).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (psiOne_contDiff hu₀ hu₁ μ).continuous.continuousOn
  let M : ℝ := max 1 (max M₀ (max M₁ M₂))
  refine ⟨M, lt_of_lt_of_le one_pos (le_max_left _ _), fun r ↦ ?_⟩
  have hM_nn : 0 ≤ M := by positivity
  rcases le_or_gt |r| 1 with hr | hr
  · have hmem : r ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hr
    exact ⟨(hM₀ r hmem).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM₁ r hmem).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (hM₂ r hmem).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  · rw [psiZero_eq_zero_of_one_le_abs hu₀.continuous hsupp₀ hr.le,
      deriv_psiZero_eq_zero_of_one_le_abs hu₀ hsupp₀ hr.le,
      psiOne_eq_zero_of_one_le_abs hu₀.continuous hu₁.continuous hsupp₀ hsupp₁ μ hr.le, abs_zero]
    exact ⟨hM_nn, hM_nn, hM_nn⟩

end InitialData

end Papers.arxiv_2608_29258

end
