module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Xia, Min Tao, "Bridging
   Identification and Second-Order Acceleration: A Fast Alternating Minimization Framework for
   Composite Optimization", arXiv:2606.24600 (v1), https://arxiv.org/abs/2606.24600v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24600.Defs
public import Papers.arxiv_2606_24600.HessianLipschitzExamples

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Logistic Regression Hessian Lipschitz Bound, Footnote 1, and Joint Witness

Formalization of Appendix A Theorem 9 (`\ell_1 - \mu \ell_2`-regularized logistic regression) and
Footnote 1 of `arXiv:2606.24600v1`, together with a joint non-vacuity witness for Assumptions 1–3,
the Kurdyka–Łojasiewicz property, and Algorithm 1 (SCN-PG).

## Main declarations

* `Papers.arxiv_2606_24600.l1SubL2LogisticObj`,
  `Papers.arxiv_2606_24600.l1_sub_l2_logistic_strictLipModRel`:
  Appendix A Theorem 9 (with the `1 / (6 \sqrt{3} m)` logistic third-derivative factor).
* `Papers.arxiv_2606_24600.footnote1_assump1_i_not_assump3_i`:
  Footnote 1 example satisfying Assumption 1(i) everywhere while failing Assumption 3(i).
* `Papers.arxiv_2606_24600.exists_joint_assump1_assump2_assump3_scnpg_witness`:
  joint non-vacuity witness for Assumptions 1–3, `IsPaperKLFun`, and `ScnPgRun`.

## Source correspondence

Read against `cubic20260620updater.tex` (`arXiv:2606.24600v1`):

* Footnote 1 (lines 1728–1753): `footnote1_assump1_i_not_assump3_i`.
* Appendix A Theorem 9 (lines 3193–3263): `l1SubL2LogisticObj`,
  `l1_sub_l2_logistic_strictLipModRel`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_24600

/-! ### Appendix A Theorem 9 (`\label{Thm9}`, `ℓ₁ - ℓ₂` Regularized Logistic Regression) -/

section Theorem9

/-- Objective function of `ℓ₁ - ℓ₂` regularized logistic regression in Appendix A Theorem 9:
`F(x) = (1/m) ∑_{i=1}^m log(1 + exp(-b_i (a_iᵀ z + u))) + λ (‖z‖₁ - μ ‖z‖₂)` where
`x = (z, u) ∈ ℝ^{n+1}` with `z ∈ ℝⁿ` and `u ∈ ℝ`. -/
@[expose] def l1SubL2LogisticObj {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : EReal :=
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ x.ofLp i.castSucc)
  let u : ℝ := x.ofLp (Fin.last n)
  (((1 / (m : ℝ)) * ∑ i, Real.log (1 + Real.exp (-b i * (⟪a i, z⟫_ℝ + u))) +
    lam * ((∑ j, |z.ofLp j|) - mu * ‖z‖) : ℝ) : EReal)

/-- Defining formula for `l1SubL2LogisticObj`. -/
theorem l1SubL2LogisticObj_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    l1SubL2LogisticObj a b lam mu x =
      let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ x.ofLp i.castSucc)
      let u : ℝ := x.ofLp (Fin.last n)
      (((1 / (m : ℝ)) * ∑ i, Real.log (1 + Real.exp (-b i * (⟪a i, z⟫_ℝ + u))) +
        lam * ((∑ j, |z.ofLp j|) - mu * ‖z‖) : ℝ) : EReal) := rfl

private noncomputable def logLoss1D (t : ℝ) : ℝ := Real.log (1 + Real.exp (-t))

private noncomputable def sigmoid1D (t : ℝ) : ℝ := 1 / (1 + Real.exp t)

private theorem hasDerivAt_logLoss1D (t : ℝ) : HasDerivAt logLoss1D (-sigmoid1D t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (Real.exp (-t) * -1) t :=
    ((hasDerivAt_id t).neg.exp).const_add 1
  refine (h1.log (by positivity)).congr_deriv ?_
  simp only [sigmoid1D, Real.exp_neg]
  field_simp [Real.exp_ne_zero t]
  ring

private theorem hasDerivAt_sigmoid1D (t : ℝ) :
    HasDerivAt sigmoid1D (-sigmoid1D t * (1 - sigmoid1D t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add 1
  have hsig_eq : sigmoid1D = fun s : ℝ ↦ (1 + Real.exp s)⁻¹ := by
    ext s; simp [sigmoid1D]
  have hinv : HasDerivAt sigmoid1D (-Real.exp t / (1 + Real.exp t) ^ 2) t := by
    rw [hsig_eq]
    exact (h1.inv (by positivity : 1 + Real.exp t ≠ 0)).congr_deriv (by ring)
  refine hinv.congr_deriv ?_
  have hexp : 1 + Real.exp t ≠ 0 := by positivity
  simp only [sigmoid1D]
  field_simp [hexp]
  ring

private theorem hasDerivAt_sigmoid1D_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ sigmoid1D s * (1 - sigmoid1D s))
      (-sigmoid1D t * (1 - sigmoid1D t) * (1 - 2 * sigmoid1D t)) t := by
  have hs := hasDerivAt_sigmoid1D t
  refine (hs.mul (hs.const_sub 1)).congr_deriv ?_
  ring

private theorem abs_sigmoid1D_third_le (t : ℝ) :
    |-sigmoid1D t * (1 - sigmoid1D t) * (1 - 2 * sigmoid1D t)| ≤ 1 / (6 * Real.sqrt 3) := by
  set s := sigmoid1D t
  have hs0 : 0 < s := by simp only [s, sigmoid1D]; positivity
  have hs1 : s < 1 := by
    simp only [s, sigmoid1D]
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos t]
  set u := s * (1 - s)
  have hu0 : 0 ≤ u := mul_nonneg hs0.le (sub_nonneg.2 hs1.le)
  have hid : 1 - 108 * (s * (1 - s) * (1 - 2 * s)) ^ 2 =
      (1 - 6 * u) ^ 2 * (1 + 12 * u) := by
    dsimp [u]; ring
  have hsq_le : 108 * (s * (1 - s) * (1 - 2 * s)) ^ 2 ≤ 1 := by
    have hnonneg : 0 ≤ (1 - 6 * u) ^ 2 * (1 + 12 * u) := by positivity
    linarith [hid]
  have hpos : 0 < 6 * Real.sqrt 3 := by positivity
  have habs : |-s * (1 - s) * (1 - 2 * s)| = |s * (1 - s) * (1 - 2 * s)| := by
    rw [show -s * (1 - s) * (1 - 2 * s) = -(s * (1 - s) * (1 - 2 * s)) by ring, abs_neg]
  rw [habs, le_div_iff₀ hpos]
  have hsq2 : (|s * (1 - s) * (1 - 2 * s)| * (6 * Real.sqrt 3)) ^ 2 ≤ 1 ^ 2 := by
    have h3 : (6 * Real.sqrt 3) ^ 2 = 108 := by
      calc (6 * Real.sqrt 3) ^ 2 = 36 * (Real.sqrt 3) ^ 2 := by ring
        _ = 36 * 3 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 108 := by norm_num
    rw [mul_pow, sq_abs, h3]
    linarith
  nlinarith [abs_nonneg (s * (1 - s) * (1 - 2 * s))]

/-- Higher-order derivatives and third-derivative operator bound for the average logistic loss
`w ↦ (1 / m) ∑ i, log(1 + exp(-(d₀ i + c i w)))`. -/
private theorem logLossSum_derivs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m : ℕ} (hm : 1 ≤ m) (d₀ : Fin m → ℝ) (c : Fin m → V →L[ℝ] ℝ)
    (C : Fin m → ℝ) (hC : ∀ i, ‖c i‖ ^ 3 ≤ C i) :
    ∃ (G : V → V →L[ℝ] ℝ) (H : V → V →L[ℝ] (V →L[ℝ] ℝ))
      (T : V → V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ))),
      (∀ w, HasFDerivAt (fun v ↦ (1 / (m : ℝ)) * ∑ i, logLoss1D (d₀ i + c i v)) (G w) w) ∧
      (∀ w, HasFDerivAt G (H w) w) ∧
      (∀ w, HasFDerivAt H (T w) w) ∧
      (∀ w, ‖T w‖ ≤ (1 / (6 * Real.sqrt 3 * (m : ℝ))) * ∑ i, C i) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  refine ⟨
    fun w ↦ (1 / (m : ℝ)) • ∑ i, (-sigmoid1D (d₀ i + c i w)) • c i,
    fun w ↦ (1 / (m : ℝ)) • ∑ i,
      (sigmoid1D (d₀ i + c i w) * (1 - sigmoid1D (d₀ i + c i w))) • (c i).smulRight (c i),
    fun w ↦ (1 / (m : ℝ)) • ∑ i,
      ((-sigmoid1D (d₀ i + c i w) * (1 - sigmoid1D (d₀ i + c i w)) *
        (1 - 2 * sigmoid1D (d₀ i + c i w))) • c i).smulRight ((c i).smulRight (c i)),
    ?_, ?_, ?_, ?_⟩
  · intro w
    refine ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hasDerivAt_logLoss1D (d₀ i + c i w)).hasFDerivAt.comp w
        ((c i).hasFDerivAt.const_add (d₀ i)))).const_mul (1 / (m : ℝ))).congr_fderiv ?_
    ext h; simp [smul_eq_mul, mul_comm]
  · intro w
    have hterm : ∀ i ∈ Finset.univ, HasFDerivAt (fun v ↦ (-sigmoid1D (d₀ i + c i v)) • c i)
        ((sigmoid1D (d₀ i + c i w) * (1 - sigmoid1D (d₀ i + c i w))) •
          (c i).smulRight (c i)) w := by
      intro i _
      have hsig : HasFDerivAt (fun v ↦ -sigmoid1D (d₀ i + c i v))
          ((sigmoid1D (d₀ i + c i w) * (1 - sigmoid1D (d₀ i + c i w))) • c i) w := by
        refine ((hasDerivAt_sigmoid1D (d₀ i + c i w)).neg.hasFDerivAt.comp w
          ((c i).hasFDerivAt.const_add (d₀ i))).congr_fderiv ?_
        ext h; simp [smul_eq_mul]; ring
      refine (hsig.smul_const (c i)).congr_fderiv ?_
      ext h v; simp [smul_smul]
    refine ((HasFDerivAt.fun_sum hterm).const_smul (1 / (m : ℝ))).congr_fderiv ?_
    ext h v; simp
  · intro w
    have hterm : ∀ i ∈ Finset.univ, HasFDerivAt
        (fun v ↦ (sigmoid1D (d₀ i + c i v) * (1 - sigmoid1D (d₀ i + c i v))) •
          (c i).smulRight (c i))
        (((-sigmoid1D (d₀ i + c i w) * (1 - sigmoid1D (d₀ i + c i w)) *
          (1 - 2 * sigmoid1D (d₀ i + c i w))) • c i).smulRight ((c i).smulRight (c i))) w := by
      intro i _
      have hsig2 : HasFDerivAt
          (fun v ↦ sigmoid1D (d₀ i + c i v) * (1 - sigmoid1D (d₀ i + c i v)))
          ((-sigmoid1D (d₀ i + c i w) * (1 - sigmoid1D (d₀ i + c i w)) *
            (1 - 2 * sigmoid1D (d₀ i + c i w))) • c i) w := by
        refine ((hasDerivAt_sigmoid1D_deriv (d₀ i + c i w)).hasFDerivAt.comp w
          ((c i).hasFDerivAt.const_add (d₀ i))).congr_fderiv ?_
        ext h; simp [smul_eq_mul, mul_comm]
      exact hsig2.smul_const ((c i).smulRight (c i))
    refine ((HasFDerivAt.fun_sum hterm).const_smul (1 / (m : ℝ))).congr_fderiv ?_
    ext h₁ h₂ v; simp
  · intro w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hm_pos)]
    have hsum_le :
        ‖∑ i, ((-sigmoid1D (d₀ i + c i w) * (1 - sigmoid1D (d₀ i + c i w)) *
          (1 - 2 * sigmoid1D (d₀ i + c i w))) • c i).smulRight ((c i).smulRight (c i))‖ ≤
        ∑ i, (1 / (6 * Real.sqrt 3)) * C i := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      set r := -sigmoid1D (d₀ i + c i w) * (1 - sigmoid1D (d₀ i + c i w)) *
        (1 - 2 * sigmoid1D (d₀ i + c i w))
      have hterm : ‖(r • c i).smulRight ((c i).smulRight (c i))‖ ≤ |r| * ‖c i‖ ^ 3 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, norm_smul, Real.norm_eq_abs]
        have hch : ∀ u, |c i u| ≤ ‖c i‖ * ‖u‖ := fun u ↦
          Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
        have h1 := hch h₁; have h2 := hch h₂; have h3 := hch v
        calc |r| * |c i h₁| * (|c i h₂| * |c i v|)
            ≤ |r| * (‖c i‖ * ‖h₁‖) * ((‖c i‖ * ‖h₂‖) * (‖c i‖ * ‖v‖)) := by gcongr
          _ = |r| * ‖c i‖ ^ 3 * ‖h₁‖ * ‖h₂‖ * ‖v‖ := by ring
      exact hterm.trans (mul_le_mul (abs_sigmoid1D_third_le _) (hC i)
        (pow_nonneg (norm_nonneg _) 3) (by positivity))
    calc (1 / (m : ℝ)) * _ ≤ (1 / (m : ℝ)) * ∑ i, (1 / (6 * Real.sqrt 3)) * C i :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_pos.2 hm_pos).le
      _ = (1 / (6 * Real.sqrt 3 * (m : ℝ))) * ∑ i, C i := by
          rw [← Finset.mul_sum]; ring

/-- Unified higher-order derivatives of `w ↦ ‖pz₀ + Pz w‖` for both `pz₀ = 0` (`Pz = 0`) and
`pz₀ ≠ 0`. -/
private theorem norm_compose_derivs {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [FiniteDimensional ℝ W]
    (Pz : V →L[ℝ] W) (hPz : ‖Pz‖ ≤ 1) (pz₀ : W) (hz0 : pz₀ = 0 → Pz = 0) :
    ∃ (δ : ℝ) (G : V → V →L[ℝ] ℝ) (H : V → V →L[ℝ] (V →L[ℝ] ℝ))
      (T : V → V →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ))) (B : V → ℝ),
      0 < δ ∧ B 0 = 6 / ‖pz₀‖ ^ 2 ∧ ContinuousAt B 0 ∧
      (∀ w ∈ Metric.ball 0 δ, HasFDerivAt (fun v ↦ ‖pz₀ + Pz v‖) (G w) w) ∧
      (∀ w ∈ Metric.ball 0 δ, HasFDerivAt G (H w) w) ∧
      (∀ w ∈ Metric.ball 0 δ, HasFDerivAt H (T w) w) ∧
      (∀ w ∈ Metric.ball 0 δ, ‖T w‖ ≤ B w) := by
  by_cases hpz₀ : pz₀ = 0
  · have hPz0 : Pz = 0 := hz0 hpz₀
    refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, zero_lt_one,
      by simp [hpz₀], continuousAt_const, ?_, ?_, ?_, fun _ _ ↦ by simp⟩
    · intro w _
      have heq : (fun v : V ↦ ‖pz₀ + Pz v‖) = fun _ ↦ (0 : ℝ) := by ext v; simp [hpz₀, hPz0]
      rw [heq]; exact hasFDerivAt_const _ _
    · intro w _; exact hasFDerivAt_const _ _
    · intro w _; exact hasFDerivAt_const _ _
  · let L₁ : (W →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ V W ℝ).flip Pz
    let toDualW : W →L[ℝ] (W →L[ℝ] ℝ) :=
      (InnerProductSpace.toDual ℝ W).toContinuousLinearMap
    let toDW : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] (W →L[ℝ] ℝ)) :=
      toDualW.postcomp W
    let L₂ : (W →L[ℝ] W) →L[ℝ] (V →L[ℝ] (V →L[ℝ] ℝ)) :=
      (((ContinuousLinearMap.compL ℝ V W (V →L[ℝ] ℝ)).flip Pz).comp (L₁.postcomp W)).comp toDW
    let δ := ‖pz₀‖ / 2
    have hpz_pos : 0 < ‖pz₀‖ := norm_pos_iff.2 hpz₀
    have hδ : 0 < δ := half_pos hpz_pos
    have hne : ∀ w ∈ Metric.ball (0 : V) δ, pz₀ + Pz w ≠ 0 := by
      intro w hw h0
      rw [Metric.mem_ball, dist_zero_right] at hw
      have h1 : ‖Pz w‖ ≤ ‖w‖ := by
        simpa using (ContinuousLinearMap.le_opNorm Pz w).trans
          (mul_le_mul_of_nonneg_right hPz (norm_nonneg w))
      have h2 : ‖pz₀‖ = ‖Pz w‖ := by
        have : pz₀ = -Pz w := eq_neg_of_add_eq_zero_left h0
        rw [this, norm_neg]
      dsimp [δ] at hw; linarith
    refine ⟨δ,
      fun w ↦ L₁ ((1 / ‖pz₀ + Pz w‖) • InnerProductSpace.toDual ℝ W (pz₀ + Pz w)),
      fun w ↦ L₂ (normHessOp (pz₀ + Pz w)),
      fun w ↦ (L₂.comp (normThirdCLM (pz₀ + Pz w))).comp Pz,
      fun w ↦ 6 / ‖pz₀ + Pz w‖ ^ 2,
      hδ, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · refine continuousAt_const.div
        (((continuous_const.add Pz.continuous).norm.pow 2).continuousAt) ?_
      simpa using pow_ne_zero 2 (norm_ne_zero_iff.2 hpz₀)
    · intro w hw
      have h1 := ((hasFDerivAt_norm_pos (hne w hw)).comp w (Pz.hasFDerivAt.const_add pz₀))
      refine h1.congr_fderiv ?_
      ext h; simp [L₁]
    · intro w hw
      have h2 := ((L₁.comp toDualW).hasFDerivAt.comp (pz₀ + Pz w)
        (hasFDerivAt_norm_grad (hne w hw))).comp w (Pz.hasFDerivAt.const_add pz₀)
      have heq : (fun v ↦ L₁ ((1 / ‖pz₀ + Pz v‖) • InnerProductSpace.toDual ℝ W (pz₀ + Pz v))) =
          fun v ↦ (L₁.comp toDualW) ((1 / ‖pz₀ + Pz v‖) • (pz₀ + Pz v)) :=
        funext fun v ↦ (congrArg L₁ (map_smul toDualW _ _)).symm
      rw [heq]
      refine h2.congr_fderiv ?_
      ext h v; rfl
    · intro w hw
      exact (L₂.hasFDerivAt.comp (pz₀ + Pz w) (hasFDerivAt_normHessOp (hne w hw))).comp
        w (Pz.hasFDerivAt.const_add pz₀)
    · intro w hw
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change |⟪normThirdCLM (pz₀ + Pz w) (Pz h₁) (Pz h₂), Pz v⟫_ℝ| ≤ _
      have hP : ∀ u : V, ‖Pz u‖ ≤ ‖u‖ := fun u ↦ by
        simpa using (ContinuousLinearMap.le_opNorm Pz u).trans
          (mul_le_mul_of_nonneg_right hPz (norm_nonneg u))
      have hP1 := hP h₁; have hP2 := hP h₂; have hPv := hP v
      have h3 := norm_normThirdCLM_le (hne w hw)
      calc |⟪normThirdCLM (pz₀ + Pz w) (Pz h₁) (Pz h₂), Pz v⟫_ℝ|
          ≤ ‖normThirdCLM (pz₀ + Pz w) (Pz h₁) (Pz h₂)‖ * ‖Pz v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖normThirdCLM (pz₀ + Pz w) (Pz h₁)‖ * ‖Pz h₂‖) * ‖Pz v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((‖normThirdCLM (pz₀ + Pz w)‖ * ‖Pz h₁‖) * ‖Pz h₂‖) * ‖Pz v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
              (norm_nonneg _)
        _ ≤ ((6 / ‖pz₀ + Pz w‖ ^ 2) * ‖h₁‖) * ‖h₂‖ * ‖v‖ := by gcongr

/-- **Appendix A Theorem 9 (corrected with `1 / (6 √3 m)` logistic third-derivative factor)**:
for `1 ≤ m`, `b_i ∈ {±1}`, `λ > 0`, `μ > 0`, and `x = (z, u) ≠ 0` with `S = supp(x)` and
`Ŝ = supp(z)`, the restricted Hessian `∇²_{S,S} F` is strictly continuous at `x` relative to
`M_x` with modulus at most
`(1 / (6 √3 m)) ∑_{i=1}^m (‖(a_i)_Ŝ‖₂² + 1)^{3/2} + 6 λ μ / ‖z‖₂²`
(where `6 λ μ / ‖z‖₂² = 0` when `z = 0`). -/
theorem l1_sub_l2_logistic_strictLipModRel {m n : ℕ} (hm : 1 ≤ m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (hb : ∀ i, b i = 1 ∨ b i = -1) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (_hx : x ≠ 0) :
    let S := supportSet x
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ x.ofLp i.castSucc)
    let SHat := supportSet z
    strictLipModRel (fun w ↦ restrictedHess (l1SubL2LogisticObj a b lam mu) S w)
      (supportManifold x) x ≤
      ((1 / (6 * Real.sqrt 3 * (m : ℝ))) *
        ∑ i, (‖supportProj SHat (a i)‖ ^ 2 + 1) ^ ((3 : ℝ) / 2)) +
        6 * lam * mu / ‖z‖ ^ 2 := by
  intro S z₀ SHat
  have hcast_mem : ∀ j : SHat, j.1.castSucc ∈ S := by
    intro j
    rw [mem_supportSet_iff]
    have hj := mem_supportSet_iff.1 j.2
    simpa [z₀] using hj
  let Pz : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ SHat :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 (fun j : SHat ↦ w.ofLp ⟨j.1.castSucc, hcast_mem j⟩)
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
  let Pu : EuclideanSpace ℝ S →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ (supportEmbed S w).ofLp (Fin.last n)
        map_add' := fun _ _ ↦ by simp [map_add]
        map_smul' := fun _ _ ↦ by simp [map_smul] }
  have hPzPu_sq : ∀ w : EuclideanSpace ℝ S, ‖Pz w‖ ^ 2 + (Pu w) ^ 2 ≤ ‖w‖ ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    let f : SHat → S := fun j ↦ ⟨j.1.castSucc, hcast_mem j⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Subtype.ext (Fin.castSucc_inj.1 (congr_arg Subtype.val h))
    have hPz_sum : ∑ j : SHat, (Pz w).ofLp j ^ 2 = ∑ s ∈ Finset.univ.image f, w.ofLp s ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]; rfl
    rw [hPz_sum]
    by_cases hlast : Fin.last n ∈ S
    · have hnot_img : (⟨Fin.last n, hlast⟩ : S) ∉ Finset.univ.image f := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j h; exact Fin.castSucc_ne_last j.1 (congr_arg Subtype.val h)
      have hPu_eq : (Pu w) ^ 2 = w.ofLp ⟨Fin.last n, hlast⟩ ^ 2 := by
        simp [Pu, supportEmbed_apply_mem w hlast]
      have hins := Finset.sum_insert (f := fun s : S ↦ w.ofLp s ^ 2) hnot_img
      have huniv_le :=
        Finset.sum_le_univ_sum_of_nonneg
          (s := insert ⟨Fin.last n, hlast⟩ (Finset.univ.image f))
          (f := fun s : S ↦ w.ofLp s ^ 2) (fun _ ↦ sq_nonneg _)
      linarith
    · have hPu_zero : Pu w = 0 := by simp [Pu, supportEmbed_apply_notMem w hlast]
      rw [hPu_zero]; norm_num
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hPz_opNorm : ‖Pz‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [one_mul]; have hsq : ‖Pz w‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [hPzPu_sq w, sq_nonneg (Pu w)]
    nlinarith [norm_nonneg (Pz w), norm_nonneg w]
  have hz_split : ∀ w : EuclideanSpace ℝ S,
      WithLp.toLp 2 (fun i : Fin n ↦ (x + supportEmbed S w).ofLp i.castSucc) =
        z₀ + supportEmbed SHat (Pz w) := by
    intro w; ext i; simp only [PiLp.add_apply]
    by_cases hi : i ∈ SHat
    · rw [supportEmbed_apply_mem _ hi, supportEmbed_apply_mem _ (hcast_mem ⟨i, hi⟩)]; rfl
    · have hxi : x.ofLp i.castSucc = 0 := by
        have hzi : z₀.ofLp i = 0 := by by_contra hne; exact hi (mem_supportSet_iff.2 hne)
        simpa [z₀] using hzi
      have hnotS : i.castSucc ∉ S := by simp [S, mem_supportSet_iff, hxi]
      rw [supportEmbed_apply_notMem _ hi, supportEmbed_apply_notMem _ hnotS]
  let d₀ : Fin m → ℝ := fun i ↦ b i * (⟪a i, z₀⟫_ℝ + x.ofLp (Fin.last n))
  let c : Fin m → EuclideanSpace ℝ S →L[ℝ] ℝ := fun i ↦
    b i • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ SHat)
      (supportProj SHat (a i))).comp Pz + Pu)
  have hc_norm : ∀ i, ‖c i‖ ^ 3 ≤ (‖supportProj SHat (a i)‖ ^ 2 + 1) ^ ((3 : ℝ) / 2) := by
    intro i
    have hbi_sq : (b i) ^ 2 = 1 := by rcases hb i with h1 | h1 <;> rw [h1] <;> norm_num
    have hci_le : ‖c i‖ ≤ Real.sqrt (‖supportProj SHat (a i)‖ ^ 2 + 1) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
      rw [Real.norm_eq_abs]
      have hsq1 : (c i w) ^ 2 ≤ (‖supportProj SHat (a i)‖ * ‖Pz w‖ + |Pu w|) ^ 2 := by
        have hval : (c i w) ^ 2 = (⟪supportProj SHat (a i), Pz w⟫_ℝ + Pu w) ^ 2 := by
          simp only [c, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
            InnerProductSpace.toDual_apply_apply, smul_eq_mul, mul_pow, hbi_sq, one_mul]
        rw [hval]
        have habs := (abs_add_le (⟪supportProj SHat (a i), Pz w⟫_ℝ) (Pu w)).trans
          (add_le_add_left (abs_real_inner_le_norm _ _) _)
        nlinarith [sq_abs (⟪supportProj SHat (a i), Pz w⟫_ℝ + Pu w),
          abs_nonneg (⟪supportProj SHat (a i), Pz w⟫_ℝ + Pu w),
          mul_nonneg (norm_nonneg (supportProj SHat (a i))) (norm_nonneg (Pz w)), abs_nonneg (Pu w)]
      have hsq2 : (‖supportProj SHat (a i)‖ * ‖Pz w‖ + |Pu w|) ^ 2 ≤
          (‖supportProj SHat (a i)‖ ^ 2 + 1) * ‖w‖ ^ 2 := by
        have hcs : (‖supportProj SHat (a i)‖ * ‖Pz w‖ + |Pu w|) ^ 2 ≤
            (‖supportProj SHat (a i)‖ ^ 2 + 1) * (‖Pz w‖ ^ 2 + (Pu w) ^ 2) := by
          nlinarith [sq_nonneg (‖supportProj SHat (a i)‖ * |Pu w| - ‖Pz w‖), sq_abs (Pu w)]
        exact hcs.trans (mul_le_mul_of_nonneg_left (hPzPu_sq w) (by positivity))
      have hsq3 : |c i w| ^ 2 ≤ (Real.sqrt (‖supportProj SHat (a i)‖ ^ 2 + 1) * ‖w‖) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]; exact hsq1.trans hsq2
      nlinarith [abs_nonneg (c i w),
        mul_nonneg (Real.sqrt_nonneg (‖supportProj SHat (a i)‖ ^ 2 + 1)) (norm_nonneg w)]
    calc ‖c i‖ ^ 3 ≤ (Real.sqrt (‖supportProj SHat (a i)‖ ^ 2 + 1)) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hci_le 3
      _ = ((‖supportProj SHat (a i)‖ ^ 2 + 1) ^ ((1 : ℝ) / 2)) ^ (3 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]; norm_num
      _ = (‖supportProj SHat (a i)‖ ^ 2 + 1) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
  let sgn : EuclideanSpace ℝ SHat :=
    WithLp.toLp 2 fun j : SHat ↦ if 0 < z₀.ofLp j.1 then (1 : ℝ) else -1
  let δ₀ : ℝ := if hSH : SHat.Nonempty then (SHat.inf' hSH fun j ↦ |z₀.ofLp j|) / 2 else 1
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]; split_ifs with hSH
    · exact half_pos ((Finset.lt_inf'_iff hSH).2 fun j hj ↦ abs_pos.2 (mem_supportSet_iff.1 hj))
    · exact zero_lt_one
  let pz₀ : EuclideanSpace ℝ SHat := supportProj SHat z₀
  have hpz₀_norm : ‖pz₀‖ = ‖z₀‖ := by
    rw [← norm_supportEmbed SHat pz₀, supportEmbed_supportProj_eq_self (Finset.Subset.refl SHat)]
  have hl1_eq : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₀,
      (∑ j : Fin n, |(z₀ + supportEmbed SHat (Pz w)).ofLp j|) = ⟪sgn, pz₀ + Pz w⟫_ℝ := by
    intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    have hsum_sub : (∑ j : Fin n, |(z₀ + supportEmbed SHat (Pz w)).ofLp j|) =
        ∑ j : SHat, |z₀.ofLp j.1 + (Pz w).ofLp j| := by
      rw [← Finset.sum_subset (Finset.subset_univ SHat)]
      · rw [← Finset.sum_attach SHat]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [PiLp.add_apply, supportEmbed_apply_mem _ j.2]
      · intro j _ hj
        have hzj : z₀.ofLp j = 0 := by by_contra hne; exact hj (mem_supportSet_iff.2 hne)
        simp [PiLp.add_apply, hzj, supportEmbed_apply_notMem _ hj]
    rw [hsum_sub]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbound : |(Pz w).ofLp j| < |z₀.ofLp j.1| / 2 := by
      have h1 : |(Pz w).ofLp j| ≤ ‖Pz w‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Pz w) j
      have h2 : ‖Pz w‖ ≤ ‖w‖ := by
        simpa using (ContinuousLinearMap.le_opNorm Pz w).trans
          (mul_le_mul_of_nonneg_right hPz_opNorm (norm_nonneg w))
      have h3 : δ₀ ≤ |z₀.ofLp j.1| / 2 := by
        dsimp [δ₀]; split_ifs with hne
        · exact div_le_div_of_nonneg_right (Finset.inf'_le _ j.2) zero_le_two
        · exact absurd ⟨j, j.2⟩ hne
      linarith
    simp only [sgn, pz₀, PiLp.add_apply, supportProj_apply]
    split_ifs with hpos
    · have hsum_pos : 0 < z₀.ofLp j.1 + (Pz w).ofLp j := by
        rw [abs_of_pos hpos] at hbound; linarith [neg_abs_le ((Pz w).ofLp j)]
      rw [abs_of_pos hsum_pos]; ring
    · have hneg : z₀.ofLp j.1 < 0 := lt_of_le_of_ne (not_lt.1 hpos) (mem_supportSet_iff.1 j.2)
      have hsum_neg : z₀.ofLp j.1 + (Pz w).ofLp j < 0 := by
        rw [abs_of_neg hneg] at hbound; linarith [le_abs_self ((Pz w).ofLp j)]
      rw [abs_of_neg hsum_neg]; ring
  obtain ⟨G_log, H_log, T_log, hlog_fd1, hlog_fd2, hlog_fd3, hTlog_le⟩ :=
    logLossSum_derivs hm d₀ c (fun i ↦ (‖supportProj SHat (a i)‖ ^ 2 + 1) ^ ((3 : ℝ) / 2)) hc_norm
  obtain ⟨δn, Gn, Hn, Tn, Bn, hδn, hBn0, hBn_cont, hGn_fd, hHn_fd, hTn_fd, hTn_le⟩ :=
    norm_compose_derivs Pz hPz_opNorm pz₀ (fun hpz ↦ by
      have hz0 : z₀ = 0 := by rw [← norm_eq_zero, ← hpz₀_norm, hpz, norm_zero]
      ext w j; have : z₀.ofLp j.1 ≠ 0 := mem_supportSet_iff.1 j.2; simp [hz0] at this)
  let δ₁ := min δ₀ δn
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ hδn
  let G_all : EuclideanSpace ℝ S → EuclideanSpace ℝ S →L[ℝ] ℝ := fun w ↦
    G_log w + lam • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ SHat) sgn).comp Pz -
      (lam * mu) • Gn w
  let H_all : EuclideanSpace ℝ S → EuclideanSpace ℝ S →L[ℝ] (EuclideanSpace ℝ S →L[ℝ] ℝ) :=
    fun w ↦ H_log w - (lam * mu) • Hn w
  let T_all : EuclideanSpace ℝ S →
      EuclideanSpace ℝ S →L[ℝ] (EuclideanSpace ℝ S →L[ℝ] (EuclideanSpace ℝ S →L[ℝ] ℝ)) :=
    fun w ↦ T_log w - (lam * mu) • Tn w
  have hslice_eq : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₁,
      restrictedSlice (l1SubL2LogisticObj a b lam mu) S x w =
        (1 / (m : ℝ)) * ∑ i, logLoss1D (d₀ i + c i w) +
          lam * ⟪sgn, pz₀ + Pz w⟫_ℝ - (lam * mu) * ‖pz₀ + Pz w‖ := by
    intro w hw
    simp only [restrictedSlice_def, l1SubL2LogisticObj_def, EReal.toReal_coe]
    have hl1_w : ∑ j : Fin n, |(x + supportEmbed S w).ofLp j.castSucc| = ⟪sgn, pz₀ + Pz w⟫_ℝ := by
      have hvec := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, |v.ofLp j|)
        (hz_split w)
      exact hvec.trans (hl1_eq w (Metric.ball_subset_ball (min_le_left _ _) hw))
    rw [hl1_w, hz_split w]
    have hnorm_eq : ‖z₀ + supportEmbed SHat (Pz w)‖ = ‖pz₀ + Pz w‖ := by
      have hzs : supportEmbed SHat pz₀ = z₀ :=
        supportEmbed_supportProj_eq_self (Finset.Subset.refl SHat)
      conv_lhs => rw [← hzs, ← map_add, norm_supportEmbed]
    rw [hnorm_eq]
    have hsum_eq : ∑ i, Real.log (1 + Real.exp (-b i *
        (⟪a i, z₀ + supportEmbed SHat (Pz w)⟫_ℝ +
          (x + supportEmbed S w).ofLp (Fin.last n)))) =
        ∑ i, logLoss1D (d₀ i + c i w) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [logLoss1D, d₀, c, PiLp.add_apply, inner_add_right, inner_supportEmbed_right,
        Pu, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      exact congrArg (fun t ↦ Real.log (1 + Real.exp t)) (by ring)
    rw [hsum_eq]; ring
  have hfd1 : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₁,
      HasFDerivAt (restrictedSlice (l1SubL2LogisticObj a b lam mu) S x) (G_all w) w := by
    intro w hw
    have hlin : HasFDerivAt (fun v : EuclideanSpace ℝ S ↦ lam * ⟪sgn, pz₀ + Pz v⟫_ℝ)
        (lam • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ SHat) sgn).comp Pz) w := by
      refine (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ SHat) sgn).hasFDerivAt.comp
        w (Pz.hasFDerivAt.const_add pz₀)).const_mul lam).congr_fderiv ?_
      ext h; simp [smul_eq_mul]
    refine (((hlog_fd1 w).add hlin).sub
      ((hGn_fd w (Metric.ball_subset_ball (min_le_right _ _) hw)).const_mul
        (lam * mu))).congr_of_eventuallyEq
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv; exact hslice_eq v hv)
  let symmD := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm.toContinuousLinearMap
  let postD2 : (EuclideanSpace ℝ S →L[ℝ] (EuclideanSpace ℝ S →L[ℝ] ℝ)) →L[ℝ]
      (EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun H ↦ symmD.comp H
        map_add' := fun a b ↦ by ext x; simp
        map_smul' := fun c a ↦ by ext x; simp }
  let postD : (EuclideanSpace ℝ S →L[ℝ]
      (EuclideanSpace ℝ S →L[ℝ] (EuclideanSpace ℝ S →L[ℝ] ℝ))) →L[ℝ]
      (EuclideanSpace ℝ S →L[ℝ] (EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun T ↦ postD2.comp T
        map_add' := fun T₁ T₂ ↦ by ext h₁ h₂; simp [postD2]
        map_smul' := fun c T ↦ by ext h₁ h₂; simp [postD2] }
  have hgrad_eq : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₁,
      gradient (restrictedSlice (l1SubL2LogisticObj a b lam mu) S x) w = symmD (G_all w) :=
    fun w hw ↦ by
      rw [gradient, (hfd1 w hw).fderiv]; rfl
  have hfd2 : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₁, HasFDerivAt G_all (H_all w) w :=
    fun w hw ↦ ((hlog_fd2 w).add_const _).sub
      ((hHn_fd w (Metric.ball_subset_ball (min_le_right _ _) hw)).const_smul (lam * mu))
  have hhess_eq : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₁,
      fderiv ℝ (gradient (restrictedSlice (l1SubL2LogisticObj a b lam mu) S x)) w =
        postD2 (H_all w) := by
    intro w hw
    have hev : gradient (restrictedSlice (l1SubL2LogisticObj a b lam mu) S x) =ᶠ[nhds w]
        fun v ↦ symmD (G_all v) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv; exact hgrad_eq v hv
    rw [hev.fderiv_eq, show (fun v ↦ symmD (G_all v)) = ⇑symmD ∘ G_all from rfl,
      (symmD.hasFDerivAt.comp w (hfd2 w hw)).fderiv]
    ext h₁; rfl
  let C_log := (1 / (6 * Real.sqrt 3 * (m : ℝ))) *
    ∑ i, (‖supportProj SHat (a i)‖ ^ 2 + 1) ^ ((3 : ℝ) / 2)
  let B : EuclideanSpace ℝ S → ℝ := fun w ↦ C_log + (lam * mu) * Bn w
  have hB0 : B 0 = C_log + 6 * lam * mu / ‖z₀‖ ^ 2 := by
    dsimp [B]; rw [hBn0, hpz₀_norm]; ring
  have hB0_nonneg : 0 ≤ B 0 := by
    rw [hB0]
    exact add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
      (by positivity)
  rw [← hB0]
  refine strictLipModRel_le_of_subspace_mvt_cont (l1SubL2LogisticObj a b lam mu) x hδ₁ B
    hB0_nonneg (continuousAt_const.add (continuousAt_const.mul hBn_cont))
    (fun w ↦ postD (T_all w))
    (fun w hw ↦ (symmD.hasFDerivAt.comp w (hfd2 w hw)).differentiableAt.congr_of_eventuallyEq (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv; exact hgrad_eq v hv))
    (fun w hw ↦ (postD2.hasFDerivAt.comp w
      ((hlog_fd3 w).sub ((hTn_fd w (Metric.ball_subset_ball (min_le_right _ _) hw)).const_smul
        (lam * mu)))).congr_of_eventuallyEq (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv; exact hhess_eq v hv))
    (fun w hw ↦ ?_)
  have hnorm_post : ‖postD (T_all w)‖ ≤ ‖T_all w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T_all w)) fun h₁ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
    change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm (T_all w h₁ h₂)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg h₂))
  refine hnorm_post.trans ?_
  dsimp [T_all, B]
  refine (norm_sub_le _ _).trans (add_le_add (hTlog_le w) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hlam hmu)]
  exact mul_le_mul_of_nonneg_left
    (hTn_le w (Metric.ball_subset_ball (min_le_right _ _) hw)) (mul_pos hlam hmu).le

end Theorem9

/-! ### Footnote 1 (Assumption 1(i) Does Not Imply Assumption 3(i)) -/

section Footnote1

private def absCube (t : ℝ) : ℝ := |t| ^ 3

private noncomputable def coordCLM {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    EuclideanSpace ℝ S →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (supportEmbed S u).ofLp i
      map_add' := fun u v ↦ by simp [map_add]
      map_smul' := fun r u ↦ by simp [map_smul] }

private theorem hasDerivAt_absCube (t : ℝ) : HasDerivAt absCube (3 * t * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : absCube =ᶠ[nhds t] fun s : ℝ ↦ (-s) ^ 3 := by
      filter_upwards [eventually_lt_nhds ht] with s hs; simp [absCube, abs_of_neg hs]
    refine (((hasDerivAt_id t).neg.pow 3).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]; simp; ring
  · rw [hasDerivAt_iff_tendsto_slope]
    have hfun : slope absCube 0 = fun s : ℝ ↦ s * |s| := by
      ext s; by_cases hs : s = 0
      · simp [hs, slope]
      · simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, absCube, abs_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        calc s⁻¹ * |s| ^ 3 = s⁻¹ * (s ^ 2 * |s|) := by rw [pow_succ', sq_abs]; ring
          _ = (s⁻¹ * s) * (s * |s|) := by ring
          _ = s * |s| := by rw [inv_mul_cancel₀ hs, one_mul]
    rw [hfun, mul_zero, zero_mul]
    simpa using ((continuous_id.tendsto (0 : ℝ)).mul
      (continuous_abs.tendsto (0 : ℝ))).mono_left nhdsWithin_le_nhds
  · have hev : absCube =ᶠ[nhds t] fun s : ℝ ↦ s ^ 3 := by
      filter_upwards [eventually_gt_nhds ht] with s hs; simp [absCube, abs_of_pos hs]
    refine (((hasDerivAt_id t).pow 3).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]; simp; ring

private theorem hasDerivAt_absCube_deriv (t : ℝ) :
    HasDerivAt (fun s ↦ 3 * s * |s|) (6 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s ↦ 3 * s * |s|) =ᶠ[nhds t] fun s : ℝ ↦ -3 * s ^ 2 := by
      filter_upwards [eventually_lt_nhds ht] with s hs; rw [abs_of_neg hs]; ring
    refine ((((hasDerivAt_id t).pow 2).const_mul (-3 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]; simp; ring
  · rw [hasDerivAt_iff_tendsto_slope]
    have hfun : slope (fun s ↦ 3 * s * |s|) 0 = fun s : ℝ ↦ 3 * |s| := by
      ext s; by_cases hs : s = 0
      · simp [hs, slope]
      · simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, mul_zero, zero_mul]
        calc s⁻¹ * (3 * s * |s|) = (s⁻¹ * s) * (3 * |s|) := by ring
          _ = 3 * |s| := by rw [inv_mul_cancel₀ hs, one_mul]
    rw [hfun, abs_zero, mul_zero]
    simpa using (tendsto_const_nhds.mul
      (continuous_abs.tendsto (0 : ℝ))).mono_left nhdsWithin_le_nhds
  · have hev : (fun s ↦ 3 * s * |s|) =ᶠ[nhds t] fun s : ℝ ↦ 3 * s ^ 2 := by
      filter_upwards [eventually_gt_nhds ht] with s hs; rw [abs_of_pos hs]; ring
    refine ((((hasDerivAt_id t).pow 2).const_mul (3 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]; simp; ring

/-- **Footnote 1 (lines 1728–1753)**: `F₁(x) = (1/2)‖x‖₂² + (1/6)|x₁|³ 𝟏_{x₂ > 0}` on `ℝ²`
satisfies Assumption 1(i) everywhere (`IsTwiceDiffAlongSupport` and `IsStrictlyContinuousAtRel` of
`∇²_S F₁` along `M(x)` for every `x` and `S ⊆ supp(x)`), yet at `x̄ = (1, 0)ᵀ` with `S = {0}` the
restricted Hessian `z ↦ ∇²_{S,S} F₁(z)` fails to be continuous on any neighborhood of `x̄`
(violating Assumption 3(i)). -/
theorem footnote1_assump1_i_not_assump3_i :
    let g₁ : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ (((1 / 6) * |x.ofLp 0| ^ 3 * (if 0 < x.ofLp 1 then 1 else 0) : ℝ) : EReal)
    let h₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)
    let F₁ := TauCeti.erealCompositeObj h₁ g₁
    let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (∀ (x : EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin 2)), S ⊆ supportSet x →
      IsTwiceDiffAlongSupport F₁ S x ∧
        IsStrictlyContinuousAtRel (fun z ↦ restrictedHess F₁ S z) (supportManifold x) x) ∧
    ¬ ContinuousAt (fun z ↦ restrictedHess F₁ ({0} : Finset (Fin 2)) z) xBar := by
  intro g₁ h₁ F₁ xBar
  have hF₁_coe : ∀ z : EuclideanSpace ℝ (Fin 2),
      F₁ z = (((1 / 2) * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) +
        (1 / 6) * (if 0 < z.ofLp 1 then 1 else 0) * absCube (z.ofLp 0) : ℝ) : EReal) := by
    intro z; dsimp only [F₁, h₁, g₁]; rw [TauCeti.erealCompositeObj_coe]; congr 1
    simp only [absCube]; ring
  have hhess_formula : ∀ (S : Finset (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) (s₁ : ℝ),
      (∀ᶠ u in nhds (0 : EuclideanSpace ℝ S),
        (if 0 < (z + supportEmbed S u).ofLp 1 then (1 : ℝ) else 0) = s₁) →
      IsTwiceDiffAlongSupport F₁ S z ∧
        restrictedHess F₁ S z =
          ((1 + s₁ * |z.ofLp 0|) • coordCLM S 0).smulRight
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm (coordCLM S 0)) +
            (coordCLM S 1).smulRight
              ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm (coordCLM S 1)) := by
    intro S z s₁ hs_slice
    let c₀ := coordCLM S 0
    let c₁ := coordCLM S 1
    let e₀S := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm c₀
    let e₁S := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm c₁
    let Fs : EuclideanSpace ℝ S → ℝ := fun u ↦
      (1 / 2) * ((z.ofLp 0 + c₀ u) ^ 2 + (z.ofLp 1 + c₁ u) ^ 2) +
        (1 / 6) * s₁ * absCube (z.ofLp 0 + c₀ u)
    let GF : EuclideanSpace ℝ S → EuclideanSpace ℝ S := fun u ↦
      (z.ofLp 0 + c₀ u + (1 / 2) * s₁ * (z.ofLp 0 + c₀ u) * |z.ofLp 0 + c₀ u|) • e₀S +
        (z.ofLp 1 + c₁ u) • e₁S
    let HF : EuclideanSpace ℝ S → EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S := fun u ↦
      ((1 + s₁ * |z.ofLp 0 + c₀ u|) • c₀).smulRight e₀S + c₁.smulRight e₁S
    have hfd1 : ∀ u, HasFDerivAt Fs (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) (GF u)) u := by
      intro u
      have h0 : HasFDerivAt (fun v ↦ z.ofLp 0 + c₀ v) c₀ u := c₀.hasFDerivAt.const_add _
      have h1 : HasFDerivAt (fun v ↦ z.ofLp 1 + c₁ v) c₁ u := c₁.hasFDerivAt.const_add _
      have hc := ((hasDerivAt_absCube (z.ofLp 0 + c₀ u)).hasFDerivAt.comp u h0).const_mul
        ((1 / 6 : ℝ) * s₁)
      refine ((((h0.pow 2).add (h1.pow 2)).const_mul (1 / 2 : ℝ)).add hc).congr_fderiv ?_
      ext h
      simp only [GF, e₀S, e₁S, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    have hfd2 : ∀ u, HasFDerivAt GF (HF u) u := by
      intro u
      have h0 : HasFDerivAt (fun v ↦ z.ofLp 0 + c₀ v) c₀ u := c₀.hasFDerivAt.const_add _
      have h1 : HasFDerivAt (fun v ↦ z.ofLp 1 + c₁ v) c₁ u := c₁.hasFDerivAt.const_add _
      have hc := ((hasDerivAt_absCube_deriv (z.ofLp 0 + c₀ u)).hasFDerivAt.comp u h0).const_mul
        ((1 / 2 : ℝ) * s₁)
      have ha : HasFDerivAt
          (fun v ↦ z.ofLp 0 + c₀ v + (1 / 2) * s₁ * (z.ofLp 0 + c₀ v) * |z.ofLp 0 + c₀ v|)
          ((1 + s₁ * |z.ofLp 0 + c₀ u|) • c₀) u := by
        have heq : (fun v ↦ z.ofLp 0 + c₀ v +
            (1 / 2) * s₁ * (z.ofLp 0 + c₀ v) * |z.ofLp 0 + c₀ v|) =
            fun v ↦ (z.ofLp 0 + c₀ v) +
              ((1 / 2) * s₁) * (3 * (z.ofLp 0 + c₀ v) * |z.ofLp 0 + c₀ v|) * (1 / 3) := by
          ext v; ring
        rw [heq]
        refine (h0.add ((hc.mul_const (1 / 3 : ℝ)))).congr_fderiv ?_
        ext h; simp [smul_eq_mul]; ring
      exact (ha.smul_const e₀S).add (h1.smul_const e₁S)
    have hFs_c2 : ContDiff ℝ 2 Fs := by
      rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_fderiv]
      refine ⟨fun w ↦ (hfd1 w).differentiableAt, fun h ↦ by simp at h, ?_⟩
      rw [contDiff_one_iff_fderiv]
      have hf1 : fderiv ℝ Fs = fun w ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) (GF w) := by
        ext w; rw [(hfd1 w).fderiv]
      let toD := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).toContinuousLinearMap
      have hdiff1 : ∀ w, HasFDerivAt (fun v ↦ toD (GF v)) (toD.comp (HF w)) w :=
        fun w ↦ toD.hasFDerivAt.comp w (hfd2 w)
      have hf2 : fderiv ℝ (fun v ↦ toD (GF v)) = fun w ↦ toD.comp (HF w) :=
        funext fun w ↦ (hdiff1 w).fderiv
      rw [hf1]
      refine ⟨fun w ↦ (hdiff1 w).differentiableAt, ?_⟩
      change Continuous (fderiv ℝ (fun v ↦ toD (GF v)))
      rw [hf2]
      have hHF_cont : Continuous HF := by
        have habs : Continuous fun w : EuclideanSpace ℝ S ↦ 1 + s₁ * |z.ofLp 0 + c₀ w| :=
          continuous_const.add (continuous_const.mul (continuous_const.add c₀.continuous).abs)
        exact (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ S)
          (EuclideanSpace ℝ S)).flip e₀S).continuous.comp
          (habs.smul continuous_const)).add continuous_const
      exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ S) (EuclideanSpace ℝ S)
        (EuclideanSpace ℝ S →L[ℝ] ℝ)) toD).continuous.comp hHF_cont
    have hslice_ev : restrictedSlice F₁ S z =ᶠ[nhds 0] Fs := by
      filter_upwards [hs_slice] with u hu
      simp only [restrictedSlice_def, hF₁_coe, EReal.toReal_coe]
      rw [hu]
      simp [Fs, c₀, c₁, coordCLM, PiLp.add_apply]
    have hgrad_ev : gradient (restrictedSlice F₁ S z) =ᶠ[nhds 0] GF := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),
        hslice_ev.eventuallyEq_nhds] with u _ hu
      rw [gradient, (hfd1 u).congr_of_eventuallyEq hu |>.fderiv,
        LinearIsometryEquiv.symm_apply_apply]
    refine ⟨⟨by rw [hF₁_coe]; exact EReal.coe_ne_bot _, by rw [hF₁_coe]; exact EReal.coe_ne_top _,
      hFs_c2.contDiffAt.congr_of_eventuallyEq hslice_ev⟩, ?_⟩
    rw [restrictedHess_def, hgrad_ev.fderiv_eq, (hfd2 0).fderiv]
    simp [HF, c₀, c₁, e₀S, e₁S]
  refine ⟨fun x S hS ↦ ?_, fun hcont ↦ ?_⟩
  · rcases lt_trichotomy (x.ofLp 1) 0 with hx1 | hx1 | hx1
    · let δ := (-x.ofLp 1) / 4
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hball_s : ∀ z ∈ Metric.closedBall x δ ∩ supportManifold x,
          IsTwiceDiffAlongSupport F₁ S z ∧
            restrictedHess F₁ S z =
              ((1 + (0 : ℝ) * |z.ofLp 0|) • coordCLM S 0).smulRight
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm (coordCLM S 0)) +
                (coordCLM S 1).smulRight
                  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm (coordCLM S 1)) := by
        intro z hz
        have hzd : |z.ofLp 1 - x.ofLp 1| ≤ δ :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z - x) 1).trans
            (by simpa [dist_eq_norm] using hz.1)
        have hz1 : z.ofLp 1 < 0 := by dsimp [δ] at hzd; linarith [le_abs_self (z.ofLp 1 - x.ofLp 1)]
        refine hhess_formula S z 0 ?_
        have hc : Continuous fun u : EuclideanSpace ℝ S ↦ (z + supportEmbed S u).ofLp 1 :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
            (continuous_const.add (LinearMap.continuous_of_finiteDimensional (supportEmbed S)))
        filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (by simpa using hz1)] with u hu
        exact ite_eq_right_iff.2 fun hlt ↦ absurd hu (not_lt.2 hlt.le)
      refine ⟨(hball_s x ⟨Metric.mem_closedBall_self hδ.le, self_mem_supportManifold x⟩).1,
        self_mem_supportManifold x, 0, le_rfl, δ, hδ, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      dsimp only
      rw [(hball_s z₁ hz₁).2, (hball_s z₂ hz₂).2, zero_mul, zero_mul, dist_self, zero_mul]
    · have h1_not : (1 : Fin 2) ∉ S := fun h1 ↦ mem_supportSet_iff.1 (hS h1) hx1
      have hball_s : ∀ z ∈ Metric.closedBall x 1 ∩ supportManifold x,
          IsTwiceDiffAlongSupport F₁ S z ∧
            restrictedHess F₁ S z =
              ((1 + (0 : ℝ) * |z.ofLp 0|) • coordCLM S 0).smulRight
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm (coordCLM S 0)) +
                (coordCLM S 1).smulRight
                  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm (coordCLM S 1)) := by
        intro z hz
        have hz1 : z.ofLp 1 = 0 := by
          by_contra hne
          have hmem : (1 : Fin 2) ∈ supportSet z := mem_supportSet_iff.2 hne
          rw [hz.2] at hmem; exact mem_supportSet_iff.1 hmem hx1
        refine hhess_formula S z 0 (Filter.Eventually.of_forall fun u ↦ ?_)
        simp [PiLp.add_apply, hz1, supportEmbed_apply_notMem u h1_not]
      refine ⟨(hball_s x ⟨Metric.mem_closedBall_self zero_le_one, self_mem_supportManifold x⟩).1,
        self_mem_supportManifold x, 0, le_rfl, 1, zero_lt_one, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      dsimp only
      rw [(hball_s z₁ hz₁).2, (hball_s z₂ hz₂).2, zero_mul, zero_mul, dist_self, zero_mul]
    · let δ := x.ofLp 1 / 4
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let c₀ := coordCLM S 0
      let c₁ := coordCLM S 1
      let e₀S := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm c₀
      let e₁S := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm c₁
      have hball_s : ∀ z ∈ Metric.closedBall x δ ∩ supportManifold x,
          IsTwiceDiffAlongSupport F₁ S z ∧
            restrictedHess F₁ S z =
              ((1 + |z.ofLp 0|) • c₀).smulRight e₀S + c₁.smulRight e₁S := by
        intro z hz
        have hzd : |z.ofLp 1 - x.ofLp 1| ≤ δ :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z - x) 1).trans
            (by simpa [dist_eq_norm] using hz.1)
        have hz1 : 0 < z.ofLp 1 := by dsimp [δ] at hzd; linarith [neg_abs_le (z.ofLp 1 - x.ofLp 1)]
        simpa [one_mul] using hhess_formula S z 1 (by
          have hc : Continuous fun u : EuclideanSpace ℝ S ↦ (z + supportEmbed S u).ofLp 1 :=
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
              (continuous_const.add (LinearMap.continuous_of_finiteDimensional (supportEmbed S)))
          filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (by simpa using hz1)] with u hu
          exact ite_eq_left_iff.2 fun hle ↦ absurd hu hle)
      refine ⟨(hball_s x ⟨Metric.mem_closedBall_self hδ.le, self_mem_supportManifold x⟩).1,
        self_mem_supportManifold x, ‖c₀.smulRight e₀S‖, norm_nonneg _, δ, hδ,
        fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      dsimp only; rw [dist_eq_norm, dist_eq_norm, (hball_s z₁ hz₁).2, (hball_s z₂ hz₂).2]
      have hdiff : (((1 + |z₁.ofLp 0|) • c₀).smulRight e₀S + c₁.smulRight e₁S) -
          (((1 + |z₂.ofLp 0|) • c₀).smulRight e₀S + c₁.smulRight e₁S) =
          (|z₁.ofLp 0| - |z₂.ofLp 0|) • (c₀.smulRight e₀S) := by
        ext u; simp [sub_smul]; ring
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      have habs : |(|z₁.ofLp 0| - |z₂.ofLp 0|)| ≤ ‖z₁ - z₂‖ :=
        (abs_abs_sub_abs_le_abs_sub _ _).trans
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z₁ - z₂) 0)
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg (c₀.smulRight e₀S))).trans_eq
        (mul_comm _ _)
  · let S₀ : Finset (Fin 2) := {0}
    let e₀ : EuclideanSpace ℝ S₀ := WithLp.toLp 2 fun _ : S₀ ↦ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by simp [EuclideanSpace.norm_sq_eq, e₀, S₀]
      rw [← Real.sqrt_sq (norm_nonneg e₀), hsq, Real.sqrt_one]
    let zk : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![1, 1 / ((k : ℝ) + 1)]
    have hzk_tendsto : Filter.Tendsto zk Filter.atTop (nhds xBar) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hdist : ∀ k : ℕ, dist (zk k) xBar = 1 / ((k : ℝ) + 1) := fun k ↦ by
        have hsq : dist (zk k) xBar ^ 2 = (1 / ((k : ℝ) + 1)) ^ 2 := by
          simp only [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
            zk, xBar, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          ring
        have hp : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
        nlinarith [dist_nonneg (x := zk k) (y := xBar)]
      simp only [hdist]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hdual0 :
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S₀)).symm (coordCLM S₀ 0)).ofLp
          ⟨0, by simp [S₀]⟩ = 1 := by
      have hinner :
          ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S₀)).symm (coordCLM S₀ 0), e₀⟫_ℝ = 1 := by
        rw [InnerProductSpace.toDual_symm_apply]; simp [coordCLM, e₀, S₀]
      rw [PiLp.inner_apply] at hinner
      have huniv : (Finset.univ : Finset S₀) = {⟨0, by simp [S₀]⟩} := by
        ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.1 hi
      rw [huniv, Finset.sum_singleton] at hinner
      simpa [e₀, RCLike.inner_apply] using hinner
    have h_xBar : restrictedHess F₁ S₀ xBar e₀ = (1 : ℝ) • e₀ := by
      have hres := (hhess_formula S₀ xBar 0 (Filter.Eventually.of_forall fun u ↦ by
        have hu1 : (xBar + supportEmbed S₀ u).ofLp 1 = 0 := by
          simp [xBar, supportEmbed_apply_notMem (S := S₀) (i := 1) u (by simp [S₀])]
        rw [hu1]
        exact ite_eq_right_iff.2 fun hlt ↦ absurd hlt (lt_irrefl (0 : ℝ)))).2
      rw [hres]; ext ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.1 hi
      simpa [coordCLM, e₀, S₀] using hdual0
    have h_zk : ∀ k : ℕ, restrictedHess F₁ S₀ (zk k) e₀ = (2 : ℝ) • e₀ := by
      intro k
      have hk1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hres := (hhess_formula S₀ (zk k) 1 (Filter.Eventually.of_forall fun u ↦ by
        have hu1 : (zk k + supportEmbed S₀ u).ofLp 1 = 1 / ((k : ℝ) + 1) := by
          simp [zk, supportEmbed_apply_notMem (S := S₀) (i := 1) u (by simp [S₀])]
        rw [hu1]
        exact ite_eq_left_iff.2 fun hle ↦ absurd hk1 hle)).2
      rw [hres]
      have hzk0 : |(zk k).ofLp 0| = 1 := by simp [zk]
      have hc0e : coordCLM S₀ 0 e₀ = 1 := by simp [coordCLM, e₀, S₀]
      have hc1e : coordCLM S₀ 1 e₀ = 0 := by simp [coordCLM, S₀]
      ext ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.1 hi
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hzk0, mul_one,
        hc0e, hc1e, zero_smul, add_zero, PiLp.smul_apply, smul_eq_mul]
      rw [hdual0]; norm_num
    have ht_eval : Filter.Tendsto (fun k ↦ restrictedHess F₁ S₀ (zk k) e₀) Filter.atTop
        (nhds (restrictedHess F₁ S₀ xBar e₀)) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ S₀) e₀).continuous.tendsto _).comp
        (hcont.tendsto.comp hzk_tendsto)
    simp only [h_zk, h_xBar] at ht_eval
    have heq : (1 : ℝ) • e₀ = (2 : ℝ) • e₀ := tendsto_nhds_unique ht_eval tendsto_const_nhds
    have h10 : ‖(2 : ℝ) • e₀ - (1 : ℝ) • e₀‖ = 1 := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm]; norm_num
    rw [← heq, sub_self, norm_zero] at h10
    norm_num at h10

end Footnote1

/-! ### Joint Non-Vacuity Witness (`Assumptions 1–3`, `IsPaperKLFun`, `ScnPgRun`) -/

section Witness

/-- **Joint non-vacuity witness**: the composite problem
`F(x) = (1/2) ((x₀ - 2)² + x₁²) + (|x₀| + |x₁|)` on `ℝ²` (`L = 1`) with stationary sequence
`x_k = y_k = (1, 0)ᵀ`, `d_k = 0`, `β_k = 1`, `α = 1/2` satisfies Assumptions 1, 2, 3, the KL
property (`IsPaperKLFun`), and all `ScnPgRun` conditions simultaneously, converging to the
nonzero stationary point `x̄ = (1, 0)ᵀ`. -/
theorem exists_joint_assump1_assump2_assump3_scnpg_witness :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EReal) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L : ℝ) (run : ScnPgRun g h),
      0 < L ∧
      SatisfiesAssump1 g h L ∧
      SatisfiesAssump2 (TauCeti.erealCompositeObj h g) ∧
      IsPaperKLFun (TauCeti.erealCompositeObj h g) ∧
      SatisfiesAssump3 (TauCeti.erealCompositeObj h g) ∧
      0 < run.α ∧ run.α < 1 / L ∧
      ∃ xBar ≠ 0, Filter.Tendsto run.x Filter.atTop (nhds xBar) := by
  let gReal : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x.ofLp 0| + |x.ofLp 1|
  let g : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (gReal x : EReal)
  let h : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (1 / 2) * ((x.ofLp 0 - 2) ^ 2 + x.ofLp 1 ^ 2)
  let F := TauCeti.erealCompositeObj h g
  let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hxBar_ne : xBar ≠ 0 := by
    intro h0; have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    norm_num [xBar] at this
  have hF_coe : ∀ x : EuclideanSpace ℝ (Fin 2), F x = ((h x + gReal x : ℝ) : EReal) := fun x ↦
    TauCeti.erealCompositeObj_coe h gReal x
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ u.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ u.ofLp 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hc₀ : ∀ u, c₀ u = u.ofLp 0 := fun _ ↦ rfl
  have hc₁ : ∀ u, c₁ u = u.ofLp 1 := fun _ ↦ rfl
  have hh_grad : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt h (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![x.ofLp 0 - 2, x.ofLp 1])) x := by
    intro x
    refine (((((c₀.hasFDerivAt.sub_const (2 : ℝ)).pow 2).add (c₁.hasFDerivAt.pow 2)).const_mul
      (1 / 2 : ℝ))).congr_fderiv ?_
    ext u
    simp only [smul_apply, add_apply, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hc₀, hc₁]
    ring
  have hgrad_eq : ∀ x, gradient h x = WithLp.toLp 2 ![x.ofLp 0 - 2, x.ofLp 1] := fun x ↦ by
    rw [gradient, (hh_grad x).fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hh_c2 : ContDiff ℝ 2 h :=
    (((c₀.contDiff.sub contDiff_const).pow 2).add (c₁.contDiff.pow 2)).const_smul (1 / 2 : ℝ)
  -- Local quadratic-affine representation of `F` along any `S ⊆ supp(x)`
  have hlocal_S : ∀ (x : EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin 2)), S ⊆ supportSet x →
      ∃ δ > 0, ∀ z ∈ Metric.closedBall x δ,
        IsTwiceDiffAlongSupport F S z ∧
        restrictedGrad F S z =
          supportProj S (z - xBar) +
            WithLp.toLp 2 (fun j : S ↦
              if j.1 = 0 then (if 0 < x.ofLp 0 then (0 : ℝ) else -2)
              else (if 0 < x.ofLp 1 then 1 else -1)) ∧
        restrictedHess F S z = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S) := by
    intro x S hS
    let δ := if hSne : S.Nonempty then (S.inf' hSne fun i ↦ |x.ofLp i|) / 4 else 1
    have hδ : 0 < δ := by
      dsimp [δ]; split_ifs with hSne
      · exact div_pos
          ((Finset.lt_inf'_iff hSne).2 fun i hi ↦ abs_pos.2 (mem_supportSet_iff.1 (hS hi)))
          (by norm_num)
      · exact zero_lt_one
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    let sgnS : EuclideanSpace ℝ S :=
      WithLp.toLp 2 fun j : S ↦ if 0 < x.ofLp j.1 then (1 : ℝ) else -1
    let c₀ := (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 ![2, 0]‖ ^ 2 + gReal z
    let q : EuclideanSpace ℝ S :=
      supportProj S (z - WithLp.toLp 2 ![2, 0]) + sgnS
    have hslice_ev : restrictedSlice F S z =ᶠ[nhds (0 : EuclideanSpace ℝ S)]
        fun u ↦ (1 / 2 : ℝ) * ⟪u, u⟫_ℝ + ⟪q, u⟫_ℝ + c₀ := by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ S) hδ] with u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      simp only [restrictedSlice_def, hF_coe, EReal.toReal_coe]
      have hquad : h (z + supportEmbed S u) =
          (1 / 2 : ℝ) * ⟪u, u⟫_ℝ +
            ⟪supportProj S (z - WithLp.toLp 2 ![2, 0]), u⟫_ℝ +
            (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 ![2, 0]‖ ^ 2 := by
        have hdecomp : z + supportEmbed S u - WithLp.toLp 2 ![2, 0] =
            (z - WithLp.toLp 2 ![2, 0]) + supportEmbed S u := by abel
        have hh_norm : h (z + supportEmbed S u) =
            (1 / 2 : ℝ) * ‖z + supportEmbed S u - WithLp.toLp 2 ![2, 0]‖ ^ 2 := by
          simp [h, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        rw [hh_norm, hdecomp, norm_add_sq_real, norm_supportEmbed, inner_supportEmbed_right,
          real_inner_self_eq_norm_sq]
        ring
      have hl1 : gReal (z + supportEmbed S u) = ⟪sgnS, u⟫_ℝ + gReal z := by
        have hsplit : ∀ w : EuclideanSpace ℝ (Fin 2),
            gReal w = (∑ i ∈ S, |w.ofLp i|) + ∑ i ∈ Finset.univ \ S, |w.ofLp i| := by
          intro w; dsimp [gReal]
          rw [← Fin.sum_univ_two (f := fun i : Fin 2 ↦ |w.ofLp i|),
            ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
        have hout : ∑ i ∈ Finset.univ \ S, |(z + supportEmbed S u).ofLp i| =
            ∑ i ∈ Finset.univ \ S, |z.ofLp i| :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [PiLp.add_apply, supportEmbed_apply_notMem u (Finset.mem_sdiff.1 hi).2]
        rw [hsplit (z + supportEmbed S u), hsplit z, ← add_assoc, hout]
        congr 1
        rw [← Finset.sum_attach S, ← Finset.sum_attach S]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.attach_eq_univ, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hxz : |z.ofLp j.1 - x.ofLp j.1| ≤ δ :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z - x) j.1).trans
            (by simpa [dist_eq_norm] using hz)
        have hzu : |u.ofLp j| < δ :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u j).trans_lt hu
        have hδj : δ ≤ |x.ofLp j.1| / 4 := by
          dsimp [δ]; split_ifs with hne
          · exact div_le_div_of_nonneg_right (Finset.inf'_le _ j.2) (by norm_num)
          · exact absurd ⟨j.1, j.2⟩ hne
        simp only [sgnS, PiLp.add_apply, supportEmbed_apply_mem u j.2]
        split_ifs with hpos
        · rw [abs_of_pos hpos] at hδj
          have hp : 0 < z.ofLp j.1 + u.ofLp j := by
            linarith [neg_abs_le (z.ofLp j.1 - x.ofLp j.1), neg_abs_le (u.ofLp j)]
          rw [abs_of_pos hp, abs_of_pos (by linarith [neg_abs_le (z.ofLp j.1 - x.ofLp j.1)] :
            0 < z.ofLp j.1)]
          ring
        · have hneg : x.ofLp j.1 < 0 :=
            lt_of_le_of_ne (not_lt.1 hpos) (mem_supportSet_iff.1 (hS j.2))
          rw [abs_of_neg hneg] at hδj
          have hn : z.ofLp j.1 + u.ofLp j < 0 := by
            linarith [le_abs_self (z.ofLp j.1 - x.ofLp j.1), le_abs_self (u.ofLp j)]
          rw [abs_of_neg hn, abs_of_neg (by linarith [le_abs_self (z.ofLp j.1 - x.ofLp j.1)] :
            z.ofLp j.1 < 0)]
          ring
      rw [hquad, hl1]; simp only [q, c₀, inner_add_left]; ring
    have hq_eq : q = supportProj S (z - xBar) +
        WithLp.toLp 2 (fun j : S ↦
          if j.1 = 0 then (if 0 < x.ofLp 0 then (0 : ℝ) else -2)
          else (if 0 < x.ofLp 1 then 1 else -1)) := by
      ext ⟨j, hj⟩; simp only [q, sgnS, PiLp.add_apply, supportProj_apply, xBar]
      fin_cases j <;> simp; split_ifs <;> ring
    have hfd1 : ∀ u,
        HasFDerivAt (fun v : EuclideanSpace ℝ S ↦ (1 / 2 : ℝ) * ⟪v, v⟫_ℝ + ⟪q, v⟫_ℝ + c₀)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) (u + q)) u := fun u ↦ by
      refine (((((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).const_mul (1 / 2 : ℝ)).add
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) q).hasFDerivAt).add_const
          c₀).congr_fderiv ?_
      ext v; simp [fderivInnerCLM_apply, real_inner_comm]; ring
    have hgrad_ev : gradient (restrictedSlice F S z) =ᶠ[nhds 0] fun u ↦ u + q := by
      filter_upwards [hslice_ev.eventuallyEq_nhds] with u hu
      rw [gradient, (hfd1 u).congr_of_eventuallyEq hu |>.fderiv,
        LinearIsometryEquiv.symm_apply_apply]
    have hquad_c2 : ContDiff ℝ 2
        (fun v : EuclideanSpace ℝ S ↦ (1 / 2 : ℝ) * ⟪v, v⟫_ℝ + ⟪q, v⟫_ℝ + c₀) :=
      (((contDiff_id.inner ℝ contDiff_id).const_smul (1 / 2 : ℝ)).add
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) q).contDiff)).add contDiff_const
    refine ⟨⟨by rw [hF_coe]; exact EReal.coe_ne_bot _, by rw [hF_coe]; exact EReal.coe_ne_top _,
      hquad_c2.contDiffAt.congr_of_eventuallyEq hslice_ev⟩, ?_, ?_⟩
    · rw [restrictedGrad_def, hgrad_ev.eq_of_nhds, zero_add, hq_eq]
    · have hid_q : HasFDerivAt (fun u : EuclideanSpace ℝ S ↦ u + q)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) 0 :=
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)).hasFDerivAt.add_const q
      rw [restrictedHess_def, hgrad_ev.fderiv_eq, hid_q.fderiv]
  -- Construct `run : ScnPgRun g h` stationary at `xBar`
  have hS_xBar : activeSubspace xBar (1 / 2) = {0} := by
    ext i; fin_cases i <;> simp [mem_activeSubspace_iff, xBar]; norm_num
  let S₀ := activeSubspace xBar (1 / 2)
  have hS₀_nonempty : S₀.Nonempty := by simp [S₀, hS_xBar]
  have hS₀_sub : S₀ ⊆ supportSet xBar := activeSubspace_subset_supportSet (by norm_num)
  obtain ⟨δ₀, hδ₀, hloc_xBar⟩ := hlocal_S xBar S₀ hS₀_sub
  have hgrad_xBar : restrictedGrad F S₀ xBar = 0 := by
    rw [(hloc_xBar xBar (Metric.mem_closedBall_self hδ₀.le)).2.1]
    ext ⟨i, hi⟩; rw [show S₀ = {0} from hS_xBar] at hi
    obtain rfl := Finset.mem_singleton.1 hi; simp [xBar]
  have hhess_xBar : restrictedHess F S₀ xBar = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S₀) :=
    (hloc_xBar xBar (Metric.mem_closedBall_self hδ₀.le)).2.2
  have hlip_xBar :
      strictLipModRel (fun z ↦ restrictedHess F S₀ z) (supportManifold xBar) xBar = 0 := by
    refine le_antisymm (strictLipModRel_le_of_ball_lipschitz le_rfl hδ₀ fun z₁ hz₁ z₂ hz₂ ↦ ?_)
      (strictLipModRel_nonneg _ _ _)
    rw [(hloc_xBar z₁ hz₁.1).2.2, (hloc_xBar z₂ hz₂.1).2.2, dist_self, zero_mul]
  let run : ScnPgRun g h :=
    { α := 1 / 2, c := 1, η := 1, q := 1 / 2, ωBar := 2, ω := fun _ ↦ 2,
      ε := fun _ ↦ 1 / 2, Mval := fun _ ↦ 1, σ := fun _ ↦ 2 * (1 + 1) / 3,
      x := fun _ ↦ xBar, y := fun _ ↦ xBar, d := fun _ ↦ 0, β := fun _ ↦ 1,
      hα_pos := by norm_num, hc_pos := zero_lt_one, hη_pos := zero_lt_one,
      hq_mem := ⟨by norm_num, by norm_num⟩, hωBar_gt := by norm_num,
      hω := fun _ ↦ le_rfl, hε := fun _ ↦ by norm_num, hx₀ := rfl,
      hprox := fun k _ ↦ by
        refine ⟨by simp [g], by simp [g], fun z ↦ ?_⟩
        simp only [g, gReal, ← EReal.coe_add, EReal.coe_le_coe_iff, hgrad_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply,
          xBar, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        have hquad_id : ((z.ofLp 0 - (1 - (1 / 2 : ℝ) * (1 - 2))) ^ 2 +
            (z.ofLp 1 - (0 - (1 / 2 : ℝ) * 0)) ^ 2) / (2 * (1 / 2 : ℝ)) -
            ((1 - (1 - (1 / 2 : ℝ) * (1 - 2))) ^ 2 +
              (0 - (0 - (1 / 2 : ℝ) * 0)) ^ 2) / (2 * (1 / 2 : ℝ)) =
            (z.ofLp 0 - 1) ^ 2 + z.ofLp 1 ^ 2 - (z.ofLp 0 - 1) := by
          norm_num; ring
        norm_num
        nlinarith [hquad_id, sq_nonneg (z.ofLp 0 - 1), sq_nonneg (z.ofLp 1),
          le_abs_self (z.ofLp 0), abs_nonneg (z.ofLp 1)],
      hsub := fun k _ ↦ by
        dsimp only; rw [ite_eq_left_iff.2 (fun hne ↦ absurd hS₀_nonempty hne)]
        refine ⟨by rw [hlip_xBar]; norm_num, le_rfl, fun d ↦ ?_,
          ⟨0, by simp, ?_, ?_, fun i hi ↦ False.elim (Nat.not_lt_zero i hi)⟩⟩
        · simp only [cubicSubproblemObj_def]
          have hnn : 0 ≤ ⟪restrictedGrad F S₀ xBar, d⟫_ℝ +
              (1 / 2 : ℝ) * ⟪(restrictedHess F S₀ xBar +
                (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S₀)) d, d⟫_ℝ +
              (2 * (1 + 1) / 3 / 6 : ℝ) * ‖d‖ ^ 3 := by
            rw [hgrad_xBar, hhess_xBar]
            simp only [inner_zero_left, zero_add, add_apply, ContinuousLinearMap.id_apply,
              inner_add_left, one_smul, real_inner_self_eq_norm_sq]
            positivity
          change 0 ≤ _ at hnn
          simp only [inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, mul_zero, add_zero]
          exact hnn
        · rw [subspaceTrialPoint_def, map_smul, map_zero, smul_zero, add_zero]
        · exact show F xBar ≤ F xBar - (((1 / 4 : ℝ) * ‖xBar - xBar‖ ^ 2 +
            (1 / 6 : ℝ) * ‖xBar - xBar‖ ^ 3 : ℝ) : EReal) by simp }
  refine ⟨g, h, 1, run, zero_lt_one, ?_, ?_, ?_, ?_, by norm_num, by norm_num,
    ⟨xBar, hxBar_ne, tendsto_const_nhds⟩⟩
  · -- `SatisfiesAssump1 g h 1`
    refine ⟨TauCeti.isProper_coe gReal,
      EReal.continuous_coe_iff.2 ((continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).add
        (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))) |>.lowerSemicontinuous,
      ⟨zero_le_one, hh_c2, fun x y ↦ ?_⟩,
      fun x _ S hS ↦ ?_, ⟨0, fun x ↦ ?_⟩⟩
    · rw [hgrad_eq, hgrad_eq, one_mul]
      have heq : (WithLp.toLp 2 ![x.ofLp 0 - 2, x.ofLp 1] : EuclideanSpace ℝ (Fin 2)) -
          WithLp.toLp 2 ![y.ofLp 0 - 2, y.ofLp 1] = x - y := by
        ext i; fin_cases i <;> simp
      rw [heq]
    · obtain ⟨δ, hδ, hloc⟩ := hlocal_S x S hS
      refine ⟨(hloc x (Metric.mem_closedBall_self hδ.le)).1,
        self_mem_supportManifold x, 0, le_rfl, δ, hδ, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      dsimp only; rw [(hloc z₁ hz₁.1).2.2, (hloc z₂ hz₂.1).2.2, dist_self, zero_mul]
    · change (0 : EReal) ≤ F x; rw [hF_coe]
      exact EReal.coe_nonneg.2 (by dsimp [h, gReal]; positivity)
  · -- `SatisfiesAssump2 F`
    intro M
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x hx ↦ ?_⟩
    change (M : EReal) ≤ F x; rw [hF_coe, EReal.coe_le_coe_iff]
    have h1 : ‖x‖ ≤ gReal x := by
      have hsq : ‖x‖ ^ 2 ≤ (gReal x) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        dsimp [gReal]; simp only [sq_abs]
        nlinarith [sq_abs (x.ofLp 0), sq_abs (x.ofLp 1),
          abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1),
          mul_nonneg (abs_nonneg (x.ofLp 0)) (abs_nonneg (x.ofLp 1))]
      nlinarith [norm_nonneg x, show 0 ≤ gReal x by dsimp [gReal]; positivity]
    have hh_nn : 0 ≤ h x := by dsimp [h]; positivity
    linarith [le_max_left M 1, hh_nn]
  · -- `IsPaperKLFun F`
    rw [isPaperKLFun_iff_isSubdiffKLFun, VariationalAnalysis.isSubdiffKLFun_iff]
    intro x _
    have hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ (p.2 : EReal)} := by
      intro p hp q hq a b ha hb hab
      simp only [g, EReal.coe_le_coe_iff, gReal] at hp hq ⊢
      have h0 : |a * p.1.ofLp 0 + b * q.1.ofLp 0| ≤ a * |p.1.ofLp 0| + b * |q.1.ofLp 0| :=
        (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg ha])
          (by rw [abs_mul, abs_of_nonneg hb]))
      have h1 : |a * p.1.ofLp 1 + b * q.1.ofLp 1| ≤ a * |p.1.ofLp 1| + b * |q.1.ofLp 1| :=
        (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg ha])
          (by rw [abs_mul, abs_of_nonneg hb]))
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
      linarith [h0, h1, mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
    have hsub_iff : ∀ (y : EuclideanSpace ℝ (Fin 2)) (ξ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
        ξ ∈ VariationalAnalysis.limitingSubdiff F y →
          ∀ z : EuclideanSpace ℝ (Fin 2), gReal y + (ξ - fderiv ℝ h y) (z - y) ≤ gReal z := by
      intro y ξ hξ z
      have hadd_eq : F = fun w ↦ g w + (h w : EReal) := by
        ext w; simp [F, hF_coe, g, add_comm]
      rw [hadd_eq] at hξ
      have hmem := (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
        ((hh_c2.of_le (by norm_num)).contDiffAt)).1 hξ
      rw [VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hg_conv] at hmem
      have hle := TauCeti.add_le_of_mem_subdifferential
        (VariationalAnalysis.evalPairing (EuclideanSpace ℝ (Fin 2))) hmem z
      simp only [g, VariationalAnalysis.evalPairing_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff, sub_apply] at hle ⊢
      linarith
    by_cases hx : x = xBar
    · subst hx
      refine VariationalAnalysis.HasSubdiffLojasiewiczAt.hasLocalSubdiffKLAt (θ := 1 / 2) ?_
      rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
      refine ⟨⟨by norm_num, by norm_num⟩,
        by change F xBar ≠ ⊥; rw [hF_coe]; exact EReal.coe_ne_bot _,
        by change F xBar ≠ ⊤; rw [hF_coe]; exact EReal.coe_ne_top _,
        Set.univ, Filter.univ_mem, 1, zero_lt_one, (1 / Real.sqrt 2), by positivity,
        fun y _ _ _ hval ξ hξ ↦ ?_⟩
      have hFxBar : (F xBar).toReal = 3 / 2 := by
        rw [hF_coe, EReal.toReal_coe]; dsimp [h, gReal, xBar]; norm_num
      have hFy : (F y).toReal = h y + gReal y := by rw [hF_coe, EReal.toReal_coe]
      have hquad_lb : (1 / 2 : ℝ) * ‖y - xBar‖ ^ 2 ≤ (F y).toReal - (F xBar).toReal := by
        rw [hFy, hFxBar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        dsimp [h, gReal, xBar]; simp only [sq_abs]
        nlinarith [le_abs_self (y.ofLp 0), abs_nonneg (y.ofLp 1), sq_nonneg (y.ofLp 0 - 1)]
      have hsub_xBar := hsub_iff y ξ hξ xBar
      rw [(hh_grad y).fderiv] at hsub_xBar
      have hinner_h : ⟪WithLp.toLp 2 ![y.ofLp 0 - 2, y.ofLp 1], xBar - y⟫_ℝ =
          h xBar - h y - (1 / 2 : ℝ) * ‖y - xBar‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
          PiLp.sub_apply, xBar, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs, h]
        ring
      have hpair_ge : (F y).toReal - (F xBar).toReal ≤ ‖ξ‖ * ‖y - xBar‖ := by
        have h1 : (F y).toReal - (F xBar).toReal ≤ ξ (y - xBar) := by
          simp only [sub_apply, InnerProductSpace.toDual_apply_apply] at hsub_xBar
          have hsub_id : ξ (xBar - y) - ⟪WithLp.toLp 2 ![y.ofLp 0 - 2, y.ofLp 1], xBar - y⟫_ℝ =
              -ξ (y - xBar) - (h xBar - h y - (1 / 2 : ℝ) * ‖y - xBar‖ ^ 2) := by
            rw [← hinner_h, ← neg_sub y xBar, map_neg]
          rw [hsub_id] at hsub_xBar
          have hxBar_val : h xBar + gReal xBar = 3 / 2 := by
            dsimp [h, gReal, xBar]; norm_num
          linarith [hsub_xBar, hxBar_val, hFy, hFxBar, sq_nonneg ‖y - xBar‖]
        exact h1.trans ((le_abs_self _).trans (ContinuousLinearMap.le_opNorm ξ (y - xBar)))
      have hd_pos : 0 < (F y).toReal - (F xBar).toReal := by linarith [hval.1]
      have hnorm_le : ‖y - xBar‖ ≤ Real.sqrt (2 * ((F y).toReal - (F xBar).toReal)) := by
        rw [Real.le_sqrt (norm_nonneg _) (by positivity)]; linarith
      have hrpow : ((F y).toReal - (F xBar).toReal) ^ ((1 : ℝ) / 2) =
          Real.sqrt ((F y).toReal - (F xBar).toReal) := (Real.sqrt_eq_rpow _).symm
      change (1 / Real.sqrt 2) * ((F y).toReal - (F xBar).toReal) ^ ((1 : ℝ) / 2) ≤ ‖ξ‖
      rw [hrpow]
      have hmul_le : ((F y).toReal - (F xBar).toReal) ≤
          ‖ξ‖ * Real.sqrt (2 * ((F y).toReal - (F xBar).toReal)) :=
        hpair_ge.trans (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _))
      have hsq_goal : (Real.sqrt ((F y).toReal - (F xBar).toReal)) ^ 2 ≤
          (Real.sqrt 2 * ‖ξ‖) ^ 2 := by
        rw [Real.sq_sqrt hd_pos.le, mul_pow, Real.sq_sqrt (by norm_num)]
        have h2 := mul_self_le_mul_self hd_pos.le hmul_le
        rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by positivity)] at h2
        nlinarith [sq_nonneg ‖ξ‖]
      have hs_le : Real.sqrt ((F y).toReal - (F xBar).toReal) ≤ Real.sqrt 2 * ‖ξ‖ := by
        nlinarith [Real.sqrt_nonneg ((F y).toReal - (F xBar).toReal),
          mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg ξ)]
      rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
      exact hs_le
    · refine VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
        (by change F x ≠ ⊥; rw [hF_coe]; exact EReal.coe_ne_bot _)
        (by change F x ≠ ⊤; rw [hF_coe]; exact EReal.coe_ne_top _) fun h0 ↦ hx ?_
      have htest := hsub_iff x 0 h0
      rw [(hh_grad x).fderiv] at htest
      ext i; fin_cases i
      · simp only [xBar]
        by_contra hne0
        rcases lt_trichotomy (x.ofLp 0) 1 with hlt | heq | hgt
        · let y : EuclideanSpace ℝ (Fin 2) :=
              WithLp.toLp 2 ![x.ofLp 0 + (1 - x.ofLp 0) / 2, x.ofLp 1]
          have hy := htest y
          simp only [gReal, y, zero_sub, neg_apply, InnerProductSpace.toDual_apply_apply,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, sub_self,
            zero_mul, add_zero] at hy
          have habs : |x.ofLp 0 + (1 - x.ofLp 0) / 2| ≤ |x.ofLp 0| + (1 - x.ofLp 0) / 2 :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_of_pos (half_pos (sub_pos.2 hlt))).le)
          have hpos_prod : 0 < ((1 - x.ofLp 0) / 2) * (1 - x.ofLp 0) :=
            mul_pos (by linarith) (by linarith)
          have hlin_eq : -((1 - x.ofLp 0) / 2 * (x.ofLp 0 - 2)) =
              (1 - x.ofLp 0) / 2 + ((1 - x.ofLp 0) / 2) * (1 - x.ofLp 0) := by ring
          rw [hlin_eq] at hy
          linarith [hy, habs, hpos_prod]
        · exact hne0 heq
        · let t := min ((x.ofLp 0 - 1) / 2) (|x.ofLp 0| / 2)
          have ht : 0 < t := lt_min (by linarith) (half_pos (abs_pos.2 (by linarith)))
          let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x.ofLp 0 - t, x.ofLp 1]
          have hy := htest y
          simp only [gReal, y, zero_sub, neg_apply, InnerProductSpace.toDual_apply_apply,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at hy
          rw [abs_of_pos (by linarith : 0 < x.ofLp 0),
            abs_of_pos (by linarith [min_le_left ((x.ofLp 0 - 1) / 2) (|x.ofLp 0| / 2)] :
              0 < x.ofLp 0 - t)] at hy
          nlinarith
      · simp only [xBar]
        by_contra hne1
        rcases lt_trichotomy (x.ofLp 1) 0 with hlt | heq | hgt
        · let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 / 2]
          have hy := htest y
          simp only [gReal, y, zero_sub, neg_apply, InnerProductSpace.toDual_apply_apply,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at hy
          rw [abs_of_neg hlt, abs_of_neg (div_neg_of_neg_of_pos hlt zero_lt_two)] at hy
          nlinarith
        · exact hne1 heq
        · let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 / 2]
          have hy := htest y
          simp only [gReal, y, zero_sub, neg_apply, InnerProductSpace.toDual_apply_apply,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at hy
          rw [abs_of_pos hgt, abs_of_pos (half_pos hgt)] at hy
          nlinarith
  · -- `SatisfiesAssump3 F`
    intro x _
    set S := supportSet x
    obtain ⟨δ, hδ, hloc⟩ := hlocal_S x S Subset.rfl
    refine ⟨⟨δ, hδ, fun z hz ↦ (hloc z hz).1, ?_⟩, ?_⟩
    · intro z hz
      have hcongr : (fun w ↦ restrictedHess F S w) =ᶠ[nhdsWithin z (Metric.closedBall x δ)]
          fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S) :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun w hw ↦ (hloc w hw).2.2
      exact continuousWithinAt_const.congr_of_eventuallyEq hcongr (hloc z hz).2.2
    · intro y hy
      have h0 : strictLipModRel (fun w ↦ restrictedHess F S w) (supportManifold x) x = 0 := by
        refine le_antisymm (strictLipModRel_le_of_ball_lipschitz le_rfl hδ fun z₁ hz₁ z₂ hz₂ ↦ ?_)
          (strictLipModRel_nonneg _ _ _)
        rw [(hloc z₁ hz₁.1).2.2, (hloc z₂ hz₂.1).2.2, dist_self, zero_mul]
      change strictLipModRel (fun w ↦ restrictedHess F S w) (supportManifold x) x > y at hy
      rw [h0] at hy
      filter_upwards [self_mem_nhdsWithin] with z _
      exact hy.trans_le (strictLipModRel_nonneg _ _ _)

end Witness

end Papers.arxiv_2606_24600
