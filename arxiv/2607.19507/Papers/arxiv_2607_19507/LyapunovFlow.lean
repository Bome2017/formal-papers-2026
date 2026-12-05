module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Serkan Gugercin, Till
   Peters, "Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality
   Conditions for Model Reduction, and Algorithmic Solutions", arXiv:2607.19507v1,
   https://arxiv.org/abs/2607.19507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19507.FundamentalFlow

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Lyapunov Matrix Flow, Finite-Horizon Gramian, and Fundamental-Solution Loewner Bound

Formalization of the Lyapunov matrix flow `\bar{Z}(t, Z_0)`, Duhamel positive-semidefiniteness
preservation, finite-horizon reachability Gramian `P_t`, identity `P - P_t = \bar{Z}(t, P)`, and
deterministic fundamental-solution Loewner inequality from Section 5 (`\label{sec:5}`) of
`arXiv:2607.19507` (*Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality
Conditions for Model Reduction, and Algorithmic Solutions* by Heike Faßbender, Serkan Gugercin, and
Till Peters).

## Main declarations

* `lyapFlow`, `duhamel_lyap_formula`, `posSemidef_of_duhamel_lyap`, `posSemidef_lyapFlow`:
  Lyapunov matrix flow solving `\dot{Z} = A Z + Z A^T + \sum_k N_k Z N_k^T` and positive
  semidefiniteness preservation.
* `finiteReachGramian`, `posSemidef_finiteReachGramian`, `sub_finiteReachGramian_eq_lyapFlow`,
  `posSemidef_sub_finiteReachGramian`: finite-horizon reachability Gramian `P_t` and
  `P - P_t = \bar{Z}(t, P)`.
* `posSemidef_fundMat_loewner_bound`: deterministic Loewner inequality
  `exp(∫₀ᵗ ‖u⁰(r)‖₂²) \bar{Z}(t - s, B B^T) - \Phi_u(t, s) B B^T \Phi_u(t, s)^T ≥ 0`.

## Source correspondence

* Section 5 (`\label{sec:5}`, proof of `\label{thm:bqo_out_est}`): `lyapFlow`
  (`\bar{Z}(t, Z_0)`), `finiteReachGramian` (`P_t`), `sub_finiteReachGramian_eq_lyapFlow`, and
  `posSemidef_fundMat_loewner_bound`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_19507

open Filter MeasureTheory Set Topology
open scoped Kronecker Matrix NNReal


section LyapunovFlow
open scoped Matrix.Norms.L2Operator

theorem isCaratheodoryLipschitzOn_lyapFlow {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {a b : ℝ} (hab : a ≤ b) :
    ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn
      (fun _ (Z : Matrix n n ℝ) ↦ biquadSylvOp S.A S.A S.N S.N Z) a b k := by
  let opL : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (biquadSylvOp S.A S.A S.N S.N).toContinuousLinearMap
  have hlin := ODE.isCaratheodoryLipschitzOn_linear (A := fun _ : ℝ ↦ opL)
    (g := fun _ : ℝ ↦ (0 : Matrix n n ℝ)) hab aestronglyMeasurable_const
    continuousOn_const.integrableOn_Icc integrableOn_zero
  refine ⟨fun _ ↦ ‖opL‖, ?_⟩
  have heq : (fun (t : ℝ) (x : Matrix n n ℝ) ↦ opL x + 0) =
      (fun (_ : ℝ) (Z : Matrix n n ℝ) ↦ biquadSylvOp S.A S.A S.N S.N Z) := by
    ext t Z i j; simp [opL]
  rwa [← heq]

/-- Lyapunov matrix flow `Z̄(t, Z₀)` solving
`Ż = A Z + Z Aᵀ + ∑ k, N_k Z N_kᵀ` with `Z(0) = Z₀`. -/
def lyapFlow {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (Z₀ : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  @dite _ (0 ≤ t) (Classical.propDecidable _)
    (fun h ↦ (isCaratheodoryLipschitzOn_lyapFlow S h).choose_spec.forwardSol Z₀ t)
    (fun _ ↦ Z₀)

@[simp, grind =]
theorem lyapFlow_zero {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (Z₀ : Matrix n n ℝ) :
    lyapFlow S Z₀ 0 = Z₀ := by
  classical
  dsimp only [lyapFlow]
  rw [dite_eq_left (le_refl (0 : ℝ))]
  exact (isCaratheodoryLipschitzOn_lyapFlow S le_rfl).choose_spec.forwardSol_initial Z₀

theorem lyapFlow_eq_integral {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (Z₀ : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (lyapFlow S Z₀) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, lyapFlow S Z₀ t =
        Z₀ + ∫ s in (0 : ℝ)..t, biquadSylvOp S.A S.A S.N S.N (lyapFlow S Z₀ s) := by
  classical
  obtain ⟨k, hf⟩ := isCaratheodoryLipschitzOn_lyapFlow S hT
  let Z := hf.forwardSol Z₀
  have heq : ∀ t ∈ Icc 0 T, lyapFlow S Z₀ t = Z t := fun t ht ↦ by
    dsimp only [lyapFlow]; rw [dite_eq_left ht.1]
    have hf_t := (isCaratheodoryLipschitzOn_lyapFlow S ht.1).choose_spec
    exact (hf_t.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hf.continuousOn_forwardSol Z₀).mono (Icc_subset_Icc_right ht.2))
      (fun r hr ↦ hf.forwardSol_eq_add_intervalIntegral Z₀ r ⟨hr.1, hr.2.trans ht.2⟩)
      ⟨ht.1, le_rfl⟩).symm
  refine ⟨(hf.continuousOn_forwardSol Z₀).congr heq, fun t ht ↦ ?_⟩
  rw [heq t ht]
  dsimp only [Z]
  rw [hf.forwardSol_eq_add_intervalIntegral Z₀ t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [heq s ⟨hs.1, hs.2.trans ht.2⟩]

theorem eqOn_lyapFlow_of_eq_integral {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (Z₀ : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T)
    {Z : ℝ → Matrix n n ℝ} (hZ : ContinuousOn Z (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, Z t = Z₀ + ∫ s in (0 : ℝ)..t, biquadSylvOp S.A S.A S.N S.N (Z s)) :
    EqOn Z (lyapFlow S Z₀) (Icc 0 T) := by
  obtain ⟨k, hf⟩ := isCaratheodoryLipschitzOn_lyapFlow S hT
  have ⟨hcont, hlyap⟩ := lyapFlow_eq_integral S Z₀ hT
  intro t ht
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hZ hsol ht).trans
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hcont hlyap ht).symm

private lemma integral_mul_exp_two_mul_integral_local {k : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hk : IntegrableOn k (Icc a b)) (ht : t ∈ Icc a b) :
    (∫ s in a..t, k s * Real.exp (2 * ∫ τ in a..s, k τ)) =
      (Real.exp (2 * ∫ τ in a..t, k τ) - 1) / 2 := by
  have hk_i : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk
  let K : ℝ → ℝ := fun r ↦ ∫ τ in a..r, k τ
  let Ψ : ℝ → ℝ := fun r ↦ Real.exp (2 * K r) / 2
  have hK_pair :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := K) hab hk).mpr (fun r _ ↦ by simp [K])
  have h2K_ac : AbsolutelyContinuousOnInterval (fun r ↦ 2 * K r) a b := hK_pair.1.const_mul 2
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ a t :=
    (AbsolutelyContinuousOnInterval.comp_of_contDiffAt h2K_ac (φ := fun r ↦ Real.exp r / 2)
      fun _ _ ↦ (Real.contDiff_exp.div_const 2).contDiffAt).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hcongr : ∀ᵐ s, s ∈ uIoc a t → k s * Real.exp (2 * K s) = deriv Ψ s := by
    rw [uIoc_of_le ht.1]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hK_pair.2] with s hs hst
    have hdK := hs ⟨hst.1.le, hst.2.trans ht.2⟩
    exact ((((hdK.const_mul 2).exp).div_const 2).congr_deriv (by ring)).deriv.symm
  rw [intervalIntegral.integral_congr_ae hcongr, hΨ_ac.integral_deriv_eq_sub]
  simp only [Ψ, K, intervalIntegral.integral_same, mul_zero, Real.exp_zero]; ring

private lemma integrableOn_smul_continuousOn_lyap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ → ℝ} {Z : ℝ → E} {a b : ℝ}
    (hc : IntegrableOn c (Icc a b)) (hZ : ContinuousOn Z (Icc a b)) :
    IntegrableOn (fun s ↦ c s • Z s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ
  refine (hc.norm.mul_const (max M 0)).mono'
    (hc.aestronglyMeasurable.smul (hZ.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_mul_continuousOn_matrix_lyap {n : Type*} [Fintype n] [DecidableEq n]
    {L G : ℝ → Matrix n n ℝ} {s₁ s₂ : ℝ}
    (hL : ContinuousOn L (Icc s₁ s₂)) (hG : IntegrableOn G (Icc s₁ s₂)) :
    IntegrableOn (fun r ↦ L r * G r) (Icc s₁ s₂) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  refine (hG.norm.const_mul (max M 0)).mono'
    ((hL.aestronglyMeasurable measurableSet_Icc).mul hG.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact (norm_mul_le (L r) (G r)).trans
    (mul_le_mul_of_nonneg_right ((hM r hr).trans (le_max_left M 0)) (norm_nonneg _))

private lemma integrableOn_continuousOn_mul_matrix_lyap {n : Type*} [Fintype n] [DecidableEq n]
    {G R : ℝ → Matrix n n ℝ} {s₁ s₂ : ℝ}
    (hG : IntegrableOn G (Icc s₁ s₂)) (hR : ContinuousOn R (Icc s₁ s₂)) :
    IntegrableOn (fun r ↦ G r * R r) (Icc s₁ s₂) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  refine (hG.norm.const_mul (max M 0)).mono'
    (hG.aestronglyMeasurable.mul (hR.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [mul_comm (max M 0)]
  exact (norm_mul_le (G r) (R r)).trans
    (mul_le_mul_of_nonneg_left ((hM r hr).trans (le_max_left M 0)) (norm_nonneg _))

private lemma intervalIntegrable_expMat_conj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {M : ℝ → Matrix n n ℝ} {a t : ℝ} (hat : a ≤ t)
    (hM : IntegrableOn M (Icc a t)) :
    IntervalIntegrable (fun r ↦ expMat ((t - r) • A) * M r * expMat ((t - r) • Aᵀ)) volume a t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
    (integrableOn_continuousOn_mul_matrix_lyap
      (integrableOn_mul_continuousOn_matrix_lyap
        (((continuous_expMat_smul A).comp (continuous_const.sub continuous_id)).continuousOn) hM)
      (((continuous_expMat_smul Aᵀ).comp (continuous_const.sub continuous_id)).continuousOn))

private def evalMatCLM_lyap {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      rw [one_mul]
      change ‖M i j‖ ≤ ‖M‖
      let ej : n → ℝ := Pi.single (M := fun _ : n ↦ ℝ) j (1 : ℝ)
      have h1 : ‖(M *ᵥ ej) i‖ ≤ ‖WithLp.toLp 2 (M *ᵥ ej)‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ ej)) i
      have h2 : ‖WithLp.toLp 2 (M *ᵥ ej)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 ej‖ := by
        simpa using Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 ej)
      have h3 : ‖WithLp.toLp 2 ej‖ = 1 := by
        rw [PiLp.norm_eq_of_L2]
        simp [ej, Pi.single_apply]
      have hentry : (M *ᵥ ej) i = M i j := by
        simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hentry]
      calc ‖(M *ᵥ ej) i‖
          ≤ ‖M‖ * ‖WithLp.toLp 2 ej‖ := h1.trans h2
        _ = ‖M‖ := by rw [h3, mul_one])

@[simp] private lemma evalMatCLM_lyap_apply {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) (M : Matrix n n ℝ) : evalMatCLM_lyap i j M = M i j := rfl

private lemma scalar_ac_sum_lyap {ι : Type*} {a b : ℝ} (hab : a ≤ b) (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun _ ↦ (0 : ℝ)) hab integrableOn_zero).mpr (fun _ _ ↦ by simp)).1
  | @insert x s hx ih =>
    have hsum := (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    convert hsum using 2 with t; simp [Finset.sum_insert hx]

private lemma matrix_entry_mul_ac {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → Matrix n n ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) (i j : n) :
    AbsolutelyContinuousOnInterval (fun r ↦ (f r * g r) i j) a b := by
  simpa only [Matrix.mul_apply, Pi.mul_apply, Function.comp_apply, evalMatCLM_lyap_apply] using
    scalar_ac_sum_lyap hab Finset.univ fun k _ ↦
      ((evalMatCLM_lyap i k).lipschitzWith.comp_absolutelyContinuousOnInterval hf).mul
        ((evalMatCLM_lyap k j).lipschitzWith.comp_absolutelyContinuousOnInterval hg)

private lemma hasDerivAt_matrix_mul_three {n : Type*} [Fintype n]
    {f g h : ℝ → Matrix n n ℝ} {f' g' h' : Matrix n n ℝ} {r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) (hh : HasDerivAt h h' r) :
    HasDerivAt (fun s ↦ f s * g s * h s)
      (f' * g r * h r + f r * g' * h r + f r * g r * h') r := by
  classical
  refine ((hf.mul hg).mul hh).congr_deriv ?_
  ext i j; simp only [Pi.mul_apply, Matrix.add_mul, Matrix.add_apply]

private lemma expMat_sub_ac {n : Type*} [Fintype n] [DecidableEq n]
    (a b : ℝ) (hab : a ≤ b) (M : Matrix n n ℝ) (t : ℝ) :
    AbsolutelyContinuousOnInterval (fun r ↦ expMat ((t - r) • M)) a b := by
  let hd := fun r ↦
    ((hasDerivAt_expMat_smul M (t - r)).scomp r
      ((hasDerivAt_id r).const_sub t)).congr_deriv
      (show (-1 : ℝ) • (expMat ((t - r) • M) * M) = -(expMat ((t - r) • M) * M) by simp)
  have hc : Continuous fun s ↦ -(expMat ((t - s) • M) * M) :=
    (((continuous_expMat_smul M).comp (continuous_const.sub continuous_id)).mul
      continuous_const).neg
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    hc.continuousOn.integrableOn_Icc).mpr fun r _ ↦
      eq_add_of_sub_eq' (by
        simp only [sub_eq_add_neg]
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hd s) (hc.intervalIntegrable a r)).symm)).1

private lemma duhamel_lyap_integral {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {a b : ℝ} (hab : a ≤ b) (A : Matrix n n ℝ) (N : m → Matrix n n ℝ)
    {c : ℝ → ℝ} (hc_int : IntegrableOn c (Icc a b))
    {F : ℝ → Matrix n n ℝ} (hF_int : IntegrableOn F (Icc a b))
    {Z₀ : Matrix n n ℝ} {Z : ℝ → Matrix n n ℝ} (hZ_cont : ContinuousOn Z (Icc a b))
    (hZ_eq : ∀ t ∈ Icc a b, Z t = Z₀ + ∫ r in a..t,
      (A * Z r + Z r * Aᵀ + ∑ k : m, N k * Z r * (N k)ᵀ + c r • Z r + F r)) :
    ∀ t ∈ Icc a b,
      Z t = expMat ((t - a) • A) * Z₀ * expMat ((t - a) • Aᵀ) +
        ∫ r in a..t, expMat ((t - r) • A) *
          (∑ k : m, N k * Z r * (N k)ᵀ + c r • Z r + F r) * expMat ((t - r) • Aᵀ) := by
  let opPi : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (∑ k : m, (mulLeftLinearMap n ℝ (N k)).comp
      (mulRightLinearMap n ℝ (N k)ᵀ)).toContinuousLinearMap
  let opL : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (mulLeftLinearMap n ℝ A + mulRightLinearMap n ℝ Aᵀ).toContinuousLinearMap
  have hPi_eq : ∀ X : Matrix n n ℝ, opPi X = ∑ k : m, N k * X * (N k)ᵀ := fun X ↦ by
    simp [opPi, Matrix.mul_assoc]
  let G : ℝ → Matrix n n ℝ := fun r ↦ opPi (Z r) + c r • Z r + F r
  have hG_int : IntegrableOn G (Icc a b) :=
    ((opPi.integrableOn_comp hZ_cont.integrableOn_Icc).add
      (integrableOn_smul_continuousOn_lyap hc_int hZ_cont)).add hF_int
  have hZ_all_int : IntegrableOn (fun r ↦ opL (Z r) + G r) (Icc a b) :=
    (opL.integrableOn_comp hZ_cont.integrableOn_Icc).add hG_int
  have hZ_eq' : ∀ t ∈ Icc a b, Z t = Z₀ + ∫ r in a..t, (opL (Z r) + G r) := fun t ht ↦ by
    rw [hZ_eq t ht]; congr 1
    exact intervalIntegral.integral_congr fun r _ ↦ by
      simp only [G, hPi_eq, opL, LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply,
        mulLeftLinearMap_apply, mulRightLinearMap_apply, add_assoc]
  have hZa : Z a = Z₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hZ_eq' a (left_mem_Icc.mpr hab)
  have hZ_ac :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral (x := Z) hab
      hZ_all_int).mpr (fun t ht ↦ by rw [hZa]; exact hZ_eq' t ht)
  intro t ht
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  have hg_deriv : ∀ᵐ r, r ∈ uIoc a t →
      HasDerivAt (fun s ↦ expMat ((t - s) • A) * Z s * expMat ((t - s) • Aᵀ))
        (expMat ((t - r) • A) * G r * expMat ((t - r) • Aᵀ)) r := by
    rw [uIoc_of_le ht.1]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hZ_ac.2] with r hr hrt
    let hdL := ((hasDerivAt_expMat_smul A (t - r)).scomp r
      ((hasDerivAt_id r).const_sub t)).congr_deriv
      (show (-1 : ℝ) • (expMat ((t - r) • A) * A) = -(expMat ((t - r) • A) * A) by simp)
    let hdR := ((hasDerivAt_expMat_smul' Aᵀ (t - r)).scomp r
      ((hasDerivAt_id r).const_sub t)).congr_deriv
      (show (-1 : ℝ) • (Aᵀ * expMat ((t - r) • Aᵀ)) = -(Aᵀ * expMat ((t - r) • Aᵀ)) by simp)
    refine (hasDerivAt_matrix_mul_three hdL (hr ⟨hrt.1.le, hrt.2.trans ht.2⟩) hdR).congr_deriv ?_
    ext i j
    simp only [Function.comp_apply, opL, LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply,
      mulLeftLinearMap_apply, mulRightLinearMap_apply, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.add_apply, Matrix.neg_apply]; ring
  have hi_g : IntervalIntegrable (fun r ↦ expMat ((t - r) • A) * G r * expMat ((t - r) • Aᵀ))
      volume a t :=
    intervalIntegrable_expMat_conj A ht.1 (hG_int.mono_set (Icc_subset_Icc_right ht.2))
  have hftc : (∫ r in a..t, expMat ((t - r) • A) * G r * expMat ((t - r) • Aᵀ)) =
      Z t - expMat ((t - a) • A) * Z₀ * expMat ((t - a) • Aᵀ) := by
    ext i j
    have hac : AbsolutelyContinuousOnInterval
        (fun r ↦ (expMat ((t - r) • A) * Z r * expMat ((t - r) • Aᵀ)) i j) a t := by
      simpa only [Matrix.mul_apply, Pi.mul_apply, Function.comp_apply, evalMatCLM_lyap_apply] using
        scalar_ac_sum_lyap ht.1 Finset.univ fun k _ ↦
          (matrix_entry_mul_ac ht.1 ((expMat_sub_ac a b hab A t).mono hsub)
            (hZ_ac.1.mono hsub) i k).mul
            ((evalMatCLM_lyap k j).lipschitzWith.comp_absolutelyContinuousOnInterval
              ((expMat_sub_ac a b hab Aᵀ t).mono hsub))
    have hd : ∀ᵐ r, r ∈ uIoc a t →
        HasDerivAt (fun s ↦ (expMat ((t - s) • A) * Z s * expMat ((t - s) • Aᵀ)) i j)
          ((expMat ((t - r) • A) * G r * expMat ((t - r) • Aᵀ)) i j) r := by
      filter_upwards [hg_deriv] with r hr hrt
      exact (evalMatCLM_lyap i j).hasFDerivAt.comp_hasDerivAt r (hr hrt)
    have h1 := hac.integral_eq_sub_of_ae_hasDerivAt hd
    change (∫ r in a..t, (evalMatCLM_lyap i j)
      (expMat ((t - r) • A) * G r * expMat ((t - r) • Aᵀ))) = _ at h1
    rw [(evalMatCLM_lyap i j).intervalIntegral_comp_comm hi_g] at h1
    simp only [evalMatCLM_lyap_apply,
      sub_self, zero_smul, expMat_zero, Matrix.one_mul, Matrix.mul_one, hZa] at h1
    exact h1
  have hres : Z t = expMat ((t - a) • A) * Z₀ * expMat ((t - a) • Aᵀ) +
      ∫ r in a..t, expMat ((t - r) • A) * G r * expMat ((t - r) • Aᵀ) := by
    rw [hftc]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  simpa only [G, hPi_eq] using hres

private lemma posSemidef_of_duhamel_lyap {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {a b : ℝ} (hab : a ≤ b) (A : Matrix n n ℝ) (N : m → Matrix n n ℝ)
    {c : ℝ → ℝ} (hc_int : IntegrableOn c (Icc a b)) (hc_nn : ∀ r ∈ Icc a b, 0 ≤ c r)
    {F : ℝ → Matrix n n ℝ} (hF_int : IntegrableOn F (Icc a b))
    (hF_psd : ∀ r ∈ Icc a b, (F r).PosSemidef)
    {Z₀ : Matrix n n ℝ} (hZ₀ : Z₀.PosSemidef)
    {Z : ℝ → Matrix n n ℝ} (hZ_cont : ContinuousOn Z (Icc a b))
    (hZ_eq : ∀ t ∈ Icc a b, Z t = Z₀ + ∫ r in a..t,
      (A * Z r + Z r * Aᵀ + ∑ k : m, N k * Z r * (N k)ᵀ + c r • Z r + F r)) :
    ∀ t ∈ Icc a b, (Z t).PosSemidef := by
  let opPi : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (∑ k : m, (mulLeftLinearMap n ℝ (N k)).comp
      (mulRightLinearMap n ℝ (N k)ᵀ)).toContinuousLinearMap
  have hPi_eq : ∀ X : Matrix n n ℝ, opPi X = ∑ k : m, N k * X * (N k)ᵀ := fun X ↦ by
    simp [opPi, Matrix.mul_assoc]
  let G : (ℝ → Matrix n n ℝ) → ℝ → Matrix n n ℝ := fun W r ↦ opPi (W r) + c r • W r + F r
  have hG_int : ∀ W : ℝ → Matrix n n ℝ, ContinuousOn W (Icc a b) →
      IntegrableOn (G W) (Icc a b) := fun W hW ↦
    ((opPi.integrableOn_comp hW.integrableOn_Icc).add
      (integrableOn_smul_continuousOn_lyap hc_int hW)).add hF_int
  have hZ_duh : ∀ t ∈ Icc a b,
      Z t = expMat ((t - a) • A) * Z₀ * expMat ((t - a) • Aᵀ) +
        ∫ r in a..t, expMat ((t - r) • A) * G Z r * expMat ((t - r) • Aᵀ) := by
    simpa only [G, hPi_eq] using duhamel_lyap_integral hab A N hc_int hF_int hZ_cont hZ_eq
  have hfactor : ∀ (W : ℝ → Matrix n n ℝ) (t r : ℝ),
      expMat ((t - r) • A) * W r * expMat ((t - r) • Aᵀ) =
        expMat (t • A) * expMat ((-r) • A) * W r * expMat ((-r) • Aᵀ) * expMat (t • Aᵀ) :=
    fun W t r ↦ by
      have h1 : expMat ((t - r) • A) = expMat (t • A) * expMat ((-r) • A) := by
        rw [sub_eq_add_neg, add_smul]
        exact expMat_add_of_commute (((Commute.refl A).smul_left t).smul_right (-r))
      have h2 : expMat ((t - r) • Aᵀ) = expMat ((-r) • Aᵀ) * expMat (t • Aᵀ) := by
        rw [sub_eq_add_neg, add_comm t (-r), add_smul]
        exact expMat_add_of_commute (((Commute.refl Aᵀ).smul_left (-r)).smul_right t)
      rw [h1, h2]; simp only [← Matrix.mul_assoc]
  have hT_cont : ∀ W : C(Icc a b, Matrix n n ℝ),
      Continuous (fun t : Icc a b ↦
        expMat (((t : ℝ) - a) • A) * Z₀ * expMat (((t : ℝ) - a) • Aᵀ) +
          ∫ r in a..(t : ℝ), expMat (((t : ℝ) - r) • A) *
            G (IccExtend hab W) r * expMat (((t : ℝ) - r) • Aᵀ)) := fun W ↦ by
    have hW_ext : ContinuousOn (IccExtend hab W) (Icc a b) :=
      (Continuous.Icc_extend' W.continuous).continuousOn
    have hconj_int : IntegrableOn
        (fun r ↦ expMat ((-r) • A) * G (IccExtend hab W) r * expMat ((-r) • Aᵀ)) (Icc a b) :=
      integrableOn_continuousOn_mul_matrix_lyap
        (integrableOn_mul_continuousOn_matrix_lyap
          (((continuous_expMat_smul A).comp continuous_neg).continuousOn)
          (hG_int (IccExtend hab W) hW_ext))
        (((continuous_expMat_smul Aᵀ).comp continuous_neg).continuousOn)
    have heq_fn : (fun t : Icc a b ↦
        expMat (((t : ℝ) - a) • A) * Z₀ * expMat (((t : ℝ) - a) • Aᵀ) +
          ∫ r in a..(t : ℝ), expMat (((t : ℝ) - r) • A) *
            G (IccExtend hab W) r * expMat (((t : ℝ) - r) • Aᵀ)) =
        fun t : Icc a b ↦
          expMat (((t : ℝ) - a) • A) * Z₀ * expMat (((t : ℝ) - a) • Aᵀ) +
            expMat ((t : ℝ) • A) *
              (∫ r in a..(t : ℝ), expMat ((-r) • A) * G (IccExtend hab W) r *
                expMat ((-r) • Aᵀ)) * expMat ((t : ℝ) • Aᵀ) := by
      ext1 t; congr 1
      let conjL : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
        ((mulLeftLinearMap n ℝ (expMat ((t : ℝ) • A))).comp
          (mulRightLinearMap n ℝ (expMat ((t : ℝ) • Aᵀ)))).toContinuousLinearMap
      have hi_t : IntervalIntegrable
          (fun r ↦ expMat ((-r) • A) * G (IccExtend hab W) r * expMat ((-r) • Aᵀ))
          volume a (t : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
          (hconj_int.mono_set (Icc_subset_Icc_right t.2.2))
      have hcomm := conjL.intervalIntegral_comp_comm hi_t
      simp only [conjL, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
        mulLeftLinearMap_apply, mulRightLinearMap_apply, ← Matrix.mul_assoc] at hcomm
      exact (intervalIntegral.integral_congr
        fun r _ ↦ hfactor (G (IccExtend hab W)) (t : ℝ) r).trans hcomm
    rw [heq_fn]
    have hconj_uIcc : IntegrableOn
        (fun r ↦ expMat ((-r) • A) * G (IccExtend hab W) r * expMat ((-r) • Aᵀ)) (uIcc a b) := by
      rwa [uIcc_of_le hab]
    have hprim : ContinuousOn
        (fun x ↦ ∫ r in a..x, expMat ((-r) • A) * G (IccExtend hab W) r * expMat ((-r) • Aᵀ))
        (Icc a b) := by
      have h := intervalIntegral.continuousOn_primitive_interval hconj_uIcc
      rwa [uIcc_of_le hab] at h
    have h1 : Continuous fun t : Icc a b ↦
        expMat (((t : ℝ) - a) • A) * Z₀ * expMat (((t : ℝ) - a) • Aᵀ) :=
      ((((continuous_expMat_smul A).comp (continuous_subtype_val.sub continuous_const)).mul
        continuous_const).mul
        ((continuous_expMat_smul Aᵀ).comp (continuous_subtype_val.sub continuous_const)))
    exact h1.add ((((continuous_expMat_smul A).comp continuous_subtype_val).mul
      (hprim.comp_continuous continuous_subtype_val Subtype.prop)).mul
      ((continuous_expMat_smul Aᵀ).comp continuous_subtype_val))
  let TD : C(Icc a b, Matrix n n ℝ) → C(Icc a b, Matrix n n ℝ) := fun W ↦
    ⟨fun t ↦ expMat (((t : ℝ) - a) • A) * Z₀ * expMat (((t : ℝ) - a) • Aᵀ) +
      ∫ r in a..(t : ℝ), expMat (((t : ℝ) - r) • A) *
        G (IccExtend hab W) r * expMat (((t : ℝ) - r) • Aᵀ), hT_cont W⟩
  obtain ⟨KL, hKL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_expMat_smul A).continuousOn : ContinuousOn _ (Icc 0 (b - a)))
  obtain ⟨KR, hKR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_expMat_smul Aᵀ).continuousOn : ContinuousOn _ (Icc 0 (b - a)))
  let Kexp : ℝ := max KL 0 * max KR 0
  let k_wt : ℝ → ℝ := fun r ↦ Kexp * (‖opPi‖ + |c r|)
  have hk_int : IntegrableOn k_wt (Icc a b) :=
    (continuousOn_const.integrableOn_Icc.add hc_int.norm).const_mul Kexp
  let bScale : ℝ → C(Icc a b, Matrix n n ℝ) → C(Icc a b, Matrix n n ℝ) := fun α W ↦
    ⟨fun t ↦ Real.exp (α * ∫ s in a..(t : ℝ), k_wt s) • W t, by
      have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hk_int)
      rw [uIcc_of_le hab] at hp
      exact (Real.continuous_exp.comp (continuous_const.mul
        (hp.comp_continuous continuous_subtype_val Subtype.prop))).smul W.continuous⟩
  have hbScale_cancel : ∀ α W, bScale α (bScale (-α) W) = W := fun α W ↦ by
    ext t i j; simp only [bScale, ContinuousMap.coe_mk, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Real.exp_add, show α * _ + -α * _ = 0 by ring, Real.exp_zero, one_mul]
  let Ttilde : C(Icc a b, Matrix n n ℝ) → C(Icc a b, Matrix n n ℝ) :=
    fun w ↦ bScale (-2) (TD (bScale 2 w))
  have hK_cont : ContinuousOn (fun r ↦ ∫ s in a..r, k_wt s) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hk_int)
    rwa [uIcc_of_le hab] at h
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Ttilde := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
    intro t
    set u₁ := bScale 2 w₁; set u₂ := bScale 2 w₂
    let K : ℝ → ℝ := fun r ↦ ∫ s in a..r, k_wt s
    have hdiff_eq : TD u₁ t - TD u₂ t = ∫ r in a..(t : ℝ),
        expMat (((t : ℝ) - r) • A) * (opPi (IccExtend hab u₁ r - IccExtend hab u₂ r) +
          c r • (IccExtend hab u₁ r - IccExtend hab u₂ r)) * expMat (((t : ℝ) - r) • Aᵀ) := by
      have hint_u : ∀ W : C(Icc a b, Matrix n n ℝ), IntervalIntegrable
          (fun r ↦ expMat (((t : ℝ) - r) • A) *
            G (IccExtend hab W) r * expMat (((t : ℝ) - r) • Aᵀ)) volume a (t : ℝ) := fun W ↦
        intervalIntegrable_expMat_conj A t.2.1
          ((hG_int (IccExtend hab W) (Continuous.Icc_extend' W.continuous).continuousOn).mono_set
            (Icc_subset_Icc_right t.2.2))
      dsimp only [TD, ContinuousMap.coe_mk]
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint_u u₁) (hint_u u₂)]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [G]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; simp only [map_sub, smul_sub]; abel
    have hdom_int : IntervalIntegrable
        (fun s ↦ k_wt s * Real.exp (2 * K s) * dist w₁ w₂) volume a (t : ℝ) := by
      have h1 : IntegrableOn (fun s ↦ k_wt s • Real.exp (2 * K s)) (Icc a b) :=
        integrableOn_smul_continuousOn_lyap hk_int
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hK_cont))
      have h2 : IntegrableOn (fun s ↦ k_wt s * Real.exp (2 * K s)) (Icc a b) := h1
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
        ((h2.mono_set (Icc_subset_Icc_right t.2.2)).mul_const (dist w₁ w₂))
    have hpt : ∀ᵐ r, r ∈ Ioc a (t : ℝ) →
        ‖expMat (((t : ℝ) - r) • A) * (opPi (IccExtend hab u₁ r - IccExtend hab u₂ r) +
            c r • (IccExtend hab u₁ r - IccExtend hab u₂ r)) *
          expMat (((t : ℝ) - r) • Aᵀ)‖ ≤ k_wt r * Real.exp (2 * K r) * dist w₁ w₂ := by
      filter_upwards with r hr
      have hrb : r ∈ Icc a b := ⟨hr.1.le, hr.2.trans t.2.2⟩
      have htr : (t : ℝ) - r ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hr.2, by linarith [t.2.2, hr.1]⟩
      rw [IccExtend_of_mem hab u₁ hrb, IccExtend_of_mem hab u₂ hrb]
      have hdiff : ‖u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩‖ ≤ Real.exp (2 * K r) * dist w₁ w₂ := by
        change ‖Real.exp (2 * K r) • w₁ ⟨r, hrb⟩ - Real.exp (2 * K r) • w₂ ⟨r, hrb⟩‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left
          (ContinuousMap.dist_apply_le_dist (f := w₁) (g := w₂) ⟨r, hrb⟩) (Real.exp_nonneg _)
      have hmid : ‖opPi (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩) + c r • (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩)‖ ≤
          (‖opPi‖ + |c r|) * (Real.exp (2 * K r) * dist w₁ w₂) := by
        calc ‖opPi (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩) + c r • (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩)‖
            ≤ ‖opPi (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩)‖ + ‖c r • (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩)‖ :=
              norm_add_le _ _
          _ ≤ (‖opPi‖ + |c r|) * ‖u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              linarith [opPi.le_opNorm (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩)]
          _ ≤ (‖opPi‖ + |c r|) * (Real.exp (2 * K r) * dist w₁ w₂) :=
              mul_le_mul_of_nonneg_left hdiff (by positivity)
      calc ‖expMat (((t : ℝ) - r) • A) *
              (opPi (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩) + c r • (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩)) *
              expMat (((t : ℝ) - r) • Aᵀ)‖
          ≤ ‖expMat (((t : ℝ) - r) • A)‖ *
              ‖opPi (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩) + c r • (u₁ ⟨r, hrb⟩ - u₂ ⟨r, hrb⟩)‖ *
              ‖expMat (((t : ℝ) - r) • Aᵀ)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ max KL 0 * ((‖opPi‖ + |c r|) * (Real.exp (2 * K r) * dist w₁ w₂)) * max KR 0 := by
            gcongr
            · exact (hKL _ htr).trans (le_max_left KL 0)
            · exact (hKR _ htr).trans (le_max_left KR 0)
        _ = k_wt r * Real.exp (2 * K r) * dist w₁ w₂ := by dsimp [k_wt, Kexp]; ring
    have hnorm_D : ‖TD u₁ t - TD u₂ t‖ ≤ (Real.exp (2 * K t) / 2) * dist w₁ w₂ := by
      rw [hdiff_eq]
      calc ‖∫ r in a..(t : ℝ), expMat (((t : ℝ) - r) • A) *
              (opPi (IccExtend hab u₁ r - IccExtend hab u₂ r) +
                c r • (IccExtend hab u₁ r - IccExtend hab u₂ r)) *
              expMat (((t : ℝ) - r) • Aᵀ)‖
          ≤ ∫ r in a..(t : ℝ), k_wt r * Real.exp (2 * K r) * dist w₁ w₂ :=
            intervalIntegral.norm_integral_le_of_norm_le t.2.1 hpt hdom_int
        _ = (∫ r in a..(t : ℝ), k_wt r * Real.exp (2 * K r)) * dist w₁ w₂ :=
            intervalIntegral.integral_mul_const _ _
        _ = ((Real.exp (2 * K t) - 1) / 2) * dist w₁ w₂ := by
            rw [integral_mul_exp_two_mul_integral_local hab hk_int t.2]
        _ ≤ (Real.exp (2 * K t) / 2) * dist w₁ w₂ :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    rw [dist_eq_norm]
    change ‖Real.exp (-2 * K t) • TD u₁ t - Real.exp (-2 * K t) • TD u₂ t‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (-2 * K t) * ‖TD u₁ t - TD u₂ t‖
        ≤ Real.exp (-2 * K t) * ((Real.exp (2 * K t) / 2) * dist w₁ w₂) :=
          mul_le_mul_of_nonneg_left hnorm_D (Real.exp_nonneg _)
      _ = (Real.exp (-2 * K t) * Real.exp (2 * K t)) * (1 / 2 * dist w₁ w₂) := by ring
      _ = 1 / 2 * dist w₁ w₂ := by
          rw [← Real.exp_add, show -2 * K t + 2 * K t = 0 by ring, Real.exp_zero, one_mul]
  have hTD_psd : ∀ {W : C(Icc a b, Matrix n n ℝ)},
      (∀ t : Icc a b, (W t).PosSemidef) → ∀ t : Icc a b, (TD W t).PosSemidef := by
    intro W hW t
    have hZ₀_term : (expMat (((t : ℝ) - a) • A) * Z₀ * expMat (((t : ℝ) - a) • Aᵀ)).PosSemidef := by
      rw [show expMat (((t : ℝ) - a) • Aᵀ) = (expMat (((t : ℝ) - a) • A))ᵀ by
        rw [← Matrix.transpose_smul, ← expMat_transpose]]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hZ₀.mul_mul_conjTranspose_same (expMat (((t : ℝ) - a) • A))
    have hint_t := intervalIntegrable_expMat_conj A t.2.1
      ((hG_int (IccExtend hab W) (Continuous.Icc_extend' W.continuous).continuousOn).mono_set
        (Icc_subset_Icc_right t.2.2))
    refine hZ₀_term.add (posSemidef_intervalIntegral t.2.1 hint_t fun r hr ↦ ?_)
    have hrb : r ∈ Icc a b := ⟨hr.1, hr.2.trans t.2.2⟩
    have hW_r : (IccExtend hab W r).PosSemidef := by
      rw [IccExtend_of_mem hab W hrb]; exact hW ⟨r, hrb⟩
    have hG_r : (G (IccExtend hab W) r).PosSemidef := by
      dsimp only [G]; rw [hPi_eq]
      refine ((Matrix.posSemidef_sum _ fun k _ ↦ ?_).add
        (hW_r.smul (hc_nn r hrb))).add (hF_psd r hrb)
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hW_r.mul_mul_conjTranspose_same (N k)
    rw [show expMat (((t : ℝ) - r) • Aᵀ) = (expMat (((t : ℝ) - r) • A))ᵀ by
      rw [← Matrix.transpose_smul, ← expMat_transpose]]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG_r.mul_mul_conjTranspose_same (expMat (((t : ℝ) - r) • A))
  have hiter_psd : ∀ (j : ℕ) (t : Icc a b), ((Ttilde^[j] 0) t).PosSemidef := fun j ↦ by
    induction j with
    | zero => intro t; exact Matrix.PosSemidef.zero
    | succ j ih =>
      intro t
      rw [Function.iterate_succ_apply']
      exact (hTD_psd (fun r ↦ (ih r).smul (Real.exp_nonneg _)) t).smul (Real.exp_nonneg _)
  have _ : Nonempty C(Icc a b, Matrix n n ℝ) := ⟨0⟩
  let Z_C : C(Icc a b, Matrix n n ℝ) :=
    ⟨fun t ↦ Z (t : ℝ), continuousOn_iff_continuous_domRestrict.mp hZ_cont⟩
  let w_Z : C(Icc a b, Matrix n n ℝ) := bScale (-2) Z_C
  have hw_fix : Ttilde w_Z = w_Z := by
    have hTD_fix : TD Z_C = Z_C := by
      ext1 t
      dsimp only [TD, ContinuousMap.coe_mk]
      have hcongr : (∫ r in a..(t : ℝ), expMat (((t : ℝ) - r) • A) *
            G (IccExtend hab Z_C) r * expMat (((t : ℝ) - r) • Aᵀ)) =
          ∫ r in a..(t : ℝ), expMat (((t : ℝ) - r) • A) * G Z r * expMat (((t : ℝ) - r) • Aᵀ) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          have hrb : r ∈ Icc a b := by
            rw [uIcc_of_le t.2.1] at hr; exact ⟨hr.1, hr.2.trans t.2.2⟩
          have hG_eq : G (IccExtend hab Z_C) r = G Z r := by
            dsimp only [G]; rw [show IccExtend hab Z_C r = Z r from IccExtend_of_mem hab Z_C hrb]
          rw [hG_eq]
      rw [hcongr]
      exact (hZ_duh t.1 t.2).symm
    dsimp only [Ttilde, w_Z]; rw [hbScale_cancel, hTD_fix]
  have htend : Tendsto (fun j : ℕ ↦ (Ttilde^[j] 0)) atTop (𝓝 w_Z) := by
    rw [hcontr.fixedPoint_unique hw_fix]; exact hcontr.tendsto_iterate_fixedPoint 0
  intro t ht
  have hw_t_psd : (w_Z ⟨t, ht⟩).PosSemidef := by
    have hlim : Tendsto (fun j : ℕ ↦ (Ttilde^[j] 0) ⟨t, ht⟩) atTop (𝓝 (w_Z ⟨t, ht⟩)) :=
      (continuous_eval_const (⟨t, ht⟩ : Icc a b)).continuousAt.tendsto.comp htend
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j; rw [Matrix.conjTranspose_apply, star_trivial]
      have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j) i
      have hji := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j
      have heq : ∀ k : ℕ, (Ttilde^[k] 0) ⟨t, ht⟩ j i = (Ttilde^[k] 0) ⟨t, ht⟩ i j := fun k ↦ by
        have hs : ((Ttilde^[k] 0) ⟨t, ht⟩)ᵀ = (Ttilde^[k] 0) ⟨t, ht⟩ := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (hiter_psd k ⟨t, ht⟩).isHermitian.eq
        simpa [Matrix.transpose_apply] using congrFun (congrFun hs i) j
      exact tendsto_nhds_unique hij (hji.congr fun k ↦ (heq k).symm)
    · rw [star_trivial]
      have hq : Continuous fun M : Matrix n n ℝ ↦ v ⬝ᵥ (M *ᵥ v) :=
        Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const)
      exact ge_of_tendsto (hq.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun k ↦ by
        simpa using (hiter_psd k ⟨t, ht⟩).dotProduct_mulVec_nonneg v)
  have hZ_eq_scale : Z t = bScale 2 w_Z ⟨t, ht⟩ :=
    congrArg (fun W : C(Icc a b, Matrix n n ℝ) ↦ W ⟨t, ht⟩) (hbScale_cancel 2 Z_C).symm
  rw [hZ_eq_scale]
  exact hw_t_psd.smul (Real.exp_nonneg _)

/-- Positive semidefiniteness preservation along the Lyapunov matrix flow `lyapFlow`. -/
theorem posSemidef_lyapFlow {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {Z₀ : Matrix n n ℝ} (hZ₀ : Z₀.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    (lyapFlow S Z₀ t).PosSemidef := by
  have ⟨hcont, hsol⟩ := lyapFlow_eq_integral S Z₀ ht
  refine posSemidef_of_duhamel_lyap ht S.A S.N
    (c := 0) integrableOn_zero (fun _ _ ↦ le_rfl)
    (F := 0) integrableOn_zero (fun _ _ ↦ Matrix.PosSemidef.zero)
    hZ₀ hcont (fun r hr ↦ by simpa [biquadSylvOp_apply, add_zero] using hsol r hr) t ⟨ht, le_rfl⟩

/-- Finite-horizon reachability Gramian `P_t = ∫ s in 0..t, Z̄(s, B Bᵀ)`. -/
def finiteReachGramian {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (t : ℝ) : Matrix n n ℝ :=
  ∫ s in (0 : ℝ)..t, lyapFlow S (S.B * S.Bᵀ) s

theorem finiteReachGramian_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (t : ℝ) :
    finiteReachGramian S t = ∫ s in (0 : ℝ)..t, lyapFlow S (S.B * S.Bᵀ) s := rfl

theorem posSemidef_finiteReachGramian {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {t : ℝ} (ht : 0 ≤ t) :
    (finiteReachGramian S t).PosSemidef := by
  have ⟨hcont, _⟩ := lyapFlow_eq_integral S (S.B * S.Bᵀ) ht
  have hint :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) ht).mpr hcont.integrableOn_Icc
  have hBB : (S.B * S.Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose S.B
  exact posSemidef_intervalIntegral ht hint fun s hs ↦ posSemidef_lyapFlow S hBB hs.1

/-- Fundamental identity `P - P_t = Z̄(t, P)` whenever `P` solves `\eqref{eq:Pfull}`. -/
theorem sub_finiteReachGramian_eq_lyapFlow {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {P : Matrix n n ℝ}
    (hP : S.A * P + P * S.Aᵀ + ∑ k : m, S.N k * P * (S.N k)ᵀ + S.B * S.Bᵀ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    P - finiteReachGramian S t = lyapFlow S P t := by
  let opL : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (biquadSylvOp S.A S.A S.N S.N).toContinuousLinearMap
  have hLP : opL P = -(S.B * S.Bᵀ) := eq_neg_of_add_eq_zero_left (by simpa [opL] using hP)
  have ⟨hY_cont, hY_eq⟩ := lyapFlow_eq_integral S (S.B * S.Bᵀ) ht
  have hY_int : IntervalIntegrable (lyapFlow S (S.B * S.Bᵀ)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hY_cont.integrableOn_Icc
  let W : ℝ → Matrix n n ℝ := fun s ↦ P - finiteReachGramian S s
  have hW_cont : ContinuousOn W (Icc 0 t) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hY_int left_mem_uIcc
    rw [uIcc_of_le ht] at hp; exact continuousOn_const.sub hp
  have hW_sol : ∀ s ∈ Icc 0 t, W s = P + ∫ r in (0 : ℝ)..s, opL (W r) := fun s hs ↦ by
    have heq_r : ∀ r ∈ Icc 0 s, opL (W r) = -(lyapFlow S (S.B * S.Bᵀ) r) := fun r hr ↦ by
      have hrb : r ∈ Icc 0 t := ⟨hr.1, hr.2.trans hs.2⟩
      have hi_r : IntervalIntegrable (lyapFlow S (S.B * S.Bᵀ)) volume 0 r :=
        hY_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht ▸ hrb))
      change opL (P - finiteReachGramian S r) = _
      rw [map_sub, hLP, finiteReachGramian_def, (opL.intervalIntegral_comp_comm hi_r).symm,
        hY_eq r hrb]; abel
    have hLyap_int :
        ∫ r in (0 : ℝ)..s, opL (W r) = -∫ r in (0 : ℝ)..s, lyapFlow S (S.B * S.Bᵀ) r := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun r hr ↦ heq_r r (uIcc_of_le hs.1 ▸ hr)
    rw [hLyap_int]; dsimp only [W, finiteReachGramian]; abel
  exact eqOn_lyapFlow_of_eq_integral S P ht hW_cont hW_sol ⟨ht, le_rfl⟩

theorem posSemidef_sub_finiteReachGramian {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {P : Matrix n n ℝ}
    (hP : S.A * P + P * S.Aᵀ + ∑ k : m, S.N k * P * (S.N k)ᵀ + S.B * S.Bᵀ = 0)
    (hP_psd : P.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (P - finiteReachGramian S t).PosSemidef := by
  rw [sub_finiteReachGramian_eq_lyapFlow S hP ht]
  exact posSemidef_lyapFlow S hP_psd ht

private lemma fundMat_conj_ac_deriv {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hu_st : IntegrableOn u (Icc s t)) (hu0_int : IntegrableOn (zeroInactiveInput S u) (Icc s t))
    (Z₀ : Matrix n n ℝ) :
    let u0 := zeroInactiveInput S u
    let X : ℝ → Matrix n n ℝ := fun τ ↦ bqoFundMat S u τ s * Z₀ * (bqoFundMat S u τ s)ᵀ
    ContinuousOn X (Icc s t) ∧
      (∀ i j : n, AbsolutelyContinuousOnInterval (fun τ ↦ X τ i j) s t) ∧
      ∀ᵐ τ ∂volume.restrict (Icc s t),
        HasDerivAt X (bqoDriftMat S u0 τ * X τ + X τ * (bqoDriftMat S u0 τ)ᵀ) τ := by
  intro u0 X
  let Φ : ℝ → Matrix n n ℝ := fun τ ↦ bqoFundMat S u τ s
  have ⟨hΦ_cont, hΦ_eq⟩ := bqoFundMat_eq_integral S hst hu_st
  have hΦ_eq' : ∀ τ ∈ Icc s t, Φ τ = 1 + ∫ r in s..τ, bqoDriftMat S u0 r * Φ r := fun τ hτ ↦ by
    dsimp only [Φ]; rw [hΦ_eq τ hτ]; congr 1
    exact intervalIntegral.integral_congr fun r _ ↦ by rw [bqoDriftMat_zeroInactiveInput]
  have hΦ_int : IntegrableOn (fun r ↦ bqoDriftMat S u0 r * Φ r) (Icc s t) :=
    (isCaratheodoryLipschitzOn_bqoFund S hst hu0_int).choose_spec.integrableOn_comp hΦ_cont
  have hΦ_ac :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral (x := Φ) hst
      hΦ_int).mpr (fun τ hτ ↦ by dsimp only [Φ]; rw [bqoFundMat_self]; exact hΦ_eq' τ hτ)
  let tCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hΦT_ac : AbsolutelyContinuousOnInterval (fun τ ↦ (Φ τ)ᵀ) s t :=
    tCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hΦ_ac.1
  have hΦT_deriv : ∀ᵐ τ ∂volume.restrict (Icc s t),
      HasDerivAt (fun r ↦ (Φ r)ᵀ) ((Φ τ)ᵀ * (bqoDriftMat S u0 τ)ᵀ) τ := by
    filter_upwards [hΦ_ac.2] with τ hτ
    exact (tCLM.hasFDerivAt.comp_hasDerivAt τ hτ).congr_deriv (by
      change (bqoDriftMat S u0 τ * Φ τ)ᵀ = _; rw [Matrix.transpose_mul])
  let rZ : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (mulRightLinearMap n ℝ Z₀).toContinuousLinearMap
  refine ⟨(hΦ_cont.mul continuousOn_const).mul (tCLM.continuous.comp_continuousOn hΦ_cont),
    fun i j ↦ matrix_entry_mul_ac hst
      (rZ.lipschitzWith.comp_absolutelyContinuousOnInterval hΦ_ac.1) hΦT_ac i j, ?_⟩
  filter_upwards [hΦ_ac.2, hΦT_deriv] with τ hτ hτT
  refine ((hτ.mul (hasDerivAt_const τ Z₀)).mul hτT).congr_deriv ?_
  simp only [X, Φ, Pi.mul_apply, Matrix.mul_assoc, Matrix.mul_zero, add_zero]

private lemma fundMat_loewner_deriv_alg {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (u0 : ℝ → m → ℝ) (τ e : ℝ) (X Y : Matrix n n ℝ) :
    (vecNormSq (u0 τ) • (e • Y) + e • biquadSylvOp S.A S.A S.N S.N Y) -
      (bqoDriftMat S u0 τ * X + X * (bqoDriftMat S u0 τ)ᵀ) =
    S.A * (e • Y - X) + (e • Y - X) * S.Aᵀ +
      ∑ k : m, S.N k * (e • Y - X) * (S.N k)ᵀ + vecNormSq (u0 τ) • (e • Y - X) +
      ∑ k : m, (S.N k - u0 τ k • 1) * X * (S.N k - u0 τ k • 1)ᵀ := by
  have hX_split : bqoDriftMat S u0 τ * X + X * (bqoDriftMat S u0 τ)ᵀ =
      S.A * X + X * S.Aᵀ + ∑ k : m, u0 τ k • (S.N k * X + X * (S.N k)ᵀ) := by
    ext i j
    simp only [bqoDriftMat_def, Matrix.transpose_add, Matrix.transpose_sum,
      Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.sum_add_distrib, smul_add,
      Matrix.add_apply]; ring
  have hterm : ∀ k : m, (S.N k - u0 τ k • 1) * X * (S.N k - u0 τ k • 1)ᵀ =
      S.N k * X * (S.N k)ᵀ - u0 τ k • (S.N k * X + X * (S.N k)ᵀ) +
        (u0 τ k) ^ 2 • X := fun k ↦ by
    ext i j
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_add, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  have hR_eq : (∑ k : m, (S.N k - u0 τ k • 1) * X * (S.N k - u0 τ k • 1)ᵀ) =
      (∑ k : m, S.N k * X * (S.N k)ᵀ) -
        (∑ k : m, u0 τ k • (S.N k * X + X * (S.N k)ᵀ)) + vecNormSq (u0 τ) • X := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
      vecNormSq_def]
  have hE_biquad : e • biquadSylvOp S.A S.A S.N S.N Y =
      S.A * (e • Y) + (e • Y) * S.Aᵀ + ∑ k : m, S.N k * (e • Y) * (S.N k)ᵀ := by
    simp only [biquadSylvOp_apply, smul_add, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [hE_biquad, hX_split, hR_eq]
  ext i j
  simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, smul_sub,
    Matrix.add_apply, Matrix.sub_apply]; ring

private lemma integrableOn_loewner_rem {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u0 : ℝ → m → ℝ} {X : ℝ → Matrix n n ℝ} {s t : ℝ}
    (hu0_int : IntegrableOn u0 (Icc s t))
    (hu0_sq_int : IntegrableOn (fun r ↦ vecNormSq (u0 r)) (Icc s t))
    (hX_cont : ContinuousOn X (Icc s t)) :
    IntegrableOn (fun r ↦ ∑ k : m, (S.N k - u0 r k • 1) * X r * (S.N k - u0 r k • 1)ᵀ)
      (Icc s t) := by
  refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have hu0k : IntegrableOn (fun r ↦ u0 r k) (Icc s t) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).integrableOn_comp hu0_int
  have hu0k2 : IntegrableOn (fun r ↦ (u0 r k) ^ 2) (Icc s t) := by
    refine hu0_sq_int.mono' (hu0k.aestronglyMeasurable.pow 2) ?_
    filter_upwards with r; rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun j ↦ (u0 r j) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)
  have heq_k : (fun r ↦ (S.N k - u0 r k • 1) * X r * (S.N k - u0 r k • 1)ᵀ) =
      fun r ↦ S.N k * X r * (S.N k)ᵀ - u0 r k • (S.N k * X r + X r * (S.N k)ᵀ) +
        (u0 r k) ^ 2 • X r := by
    ext r i j
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_add, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  rw [heq_k]
  let lN : Matrix n n ℝ →L[ℝ] Matrix n n ℝ := (mulLeftLinearMap n ℝ (S.N k)).toContinuousLinearMap
  let rNT : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (mulRightLinearMap n ℝ (S.N k)ᵀ).toContinuousLinearMap
  have h1_eq : (fun r ↦ S.N k * X r * (S.N k)ᵀ) = (lN.comp rNT) ∘ X := by
    ext r i j
    simp only [Function.comp_apply, lN, rNT, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', mulLeftLinearMap_apply, mulRightLinearMap_apply,
      Matrix.mul_assoc]
  have h1 : IntegrableOn (fun r ↦ S.N k * X r * (S.N k)ᵀ) (Icc s t) := by
    rw [h1_eq]; exact (lN.comp rNT).integrableOn_comp (hX_cont.integrableOn_Icc (μ := volume))
  have h2 : ContinuousOn (fun r ↦ S.N k * X r + X r * (S.N k)ᵀ) (Icc s t) :=
    (lN.continuous.comp_continuousOn hX_cont).add (rNT.continuous.comp_continuousOn hX_cont)
  exact (h1.sub (integrableOn_smul_continuousOn_lyap hu0k h2)).add
    (integrableOn_smul_continuousOn_lyap hu0k2 hX_cont)

/-- Deterministic fundamental-solution Loewner bound:
`exp(∫₀ᵗ ‖u⁰(r)‖₂²) Z̄(t - s, B Bᵀ) - Φ_u(t, s) B Bᵀ Φ_u(t, s)ᵀ ≥ 0` for `0 ≤ s ≤ t`. -/
theorem posSemidef_fundMat_loewner_bound {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} (hu : IsL2Input u)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (Real.exp (∫ r in (0 : ℝ)..t, vecNormSq (zeroInactiveInput S u r)) •
        lyapFlow S (S.B * S.Bᵀ) (t - s) -
      bqoFundMat S u t s * (S.B * S.Bᵀ) * (bqoFundMat S u t s)ᵀ).PosSemidef := by
  have hu0 := isL2Input_zeroInactiveInput S hu
  have hu_st : IntegrableOn u (Icc s t) := hu.integrableOn_Icc hs
  have hu0_sq_int : IntegrableOn (fun r ↦ vecNormSq (zeroInactiveInput S u r)) (Icc s t) :=
    hu0.integrableOn_vecNormSq_Icc hs
  have hu0_int : IntegrableOn (zeroInactiveInput S u) (Icc s t) := hu0.integrableOn_Icc hs
  let u0 := zeroInactiveInput S u
  let u0sq : ℝ → ℝ := fun r ↦ vecNormSq (u0 r)
  let Φ : ℝ → Matrix n n ℝ := fun τ ↦ bqoFundMat S u τ s
  let X : ℝ → Matrix n n ℝ := fun τ ↦ Φ τ * (S.B * S.Bᵀ) * (Φ τ)ᵀ
  let Y : ℝ → Matrix n n ℝ := fun τ ↦ lyapFlow S (S.B * S.Bᵀ) (τ - s)
  let E : ℝ → ℝ := fun τ ↦ Real.exp (∫ r in s..τ, u0sq r)
  let Δ : ℝ → Matrix n n ℝ := fun τ ↦ E τ • Y τ - X τ
  obtain ⟨hX_cont, hX_ac, hX_deriv⟩ :=
    fundMat_conj_ac_deriv S hst hu_st hu0_int (S.B * S.Bᵀ)
  have ⟨hY0_cont, hY0_eq⟩ := lyapFlow_eq_integral S (S.B * S.Bᵀ) (sub_nonneg.mpr hst)
  have hY_cont : ContinuousOn Y (Icc s t) :=
    hY0_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun τ hτ ↦ ⟨sub_nonneg.mpr hτ.1, sub_le_sub_right hτ.2 s⟩
  have hY_eq : ∀ τ ∈ Icc s t, Y τ = S.B * S.Bᵀ +
      ∫ r in s..τ, biquadSylvOp S.A S.A S.N S.N (Y r) := fun τ hτ ↦ by
    have h0 := hY0_eq (τ - s) ⟨sub_nonneg.mpr hτ.1, sub_le_sub_right hτ.2 s⟩
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun v ↦ biquadSylvOp S.A S.A S.N S.N (lyapFlow S (S.B * S.Bᵀ) v)) s (a := s) (b := τ)
    rw [sub_self] at hcomp
    simpa only [Y, hcomp] using h0
  have hY_int : IntegrableOn (fun r ↦ biquadSylvOp S.A S.A S.N S.N (Y r)) (Icc s t) :=
    (biquadSylvOp S.A S.A S.N S.N).toContinuousLinearMap.integrableOn_comp hY_cont.integrableOn_Icc
  have hY_ac :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral (x := Y) hst
      hY_int).mpr (fun τ hτ ↦ by
        change Y τ = Y s + _; simpa only [Y, sub_self, lyapFlow_zero] using hY_eq τ hτ)
  have hI_pair :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun τ ↦ ∫ r in s..τ, u0sq r) hst hu0_sq_int).mpr
      (fun r _ ↦ by simp only [u0sq, u0, intervalIntegral.integral_same, zero_add])
  have hE_ac : AbsolutelyContinuousOnInterval E s t :=
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt hI_pair.1 (φ := Real.exp)
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hE_deriv : ∀ᵐ τ ∂volume.restrict (Icc s t), HasDerivAt E (u0sq τ * E τ) τ := by
    filter_upwards [hI_pair.2] with τ hτ
    exact (hτ.exp).congr_deriv (by simp only [E, u0sq, u0, mul_comm])
  have hEY_deriv : ∀ᵐ τ ∂volume.restrict (Icc s t),
      HasDerivAt (fun r ↦ E r • Y r)
        (u0sq τ • (E τ • Y τ) + E τ • biquadSylvOp S.A S.A S.N S.N (Y τ)) τ := by
    filter_upwards [hE_deriv, hY_ac.2] with τ hτE hτY
    refine (hτE.smul hτY).congr_deriv ?_
    ext i j
    simp only [biquadSylvOp_apply, smul_add, smul_smul, Matrix.add_apply]; ring
  have hE_cont : ContinuousOn E (Icc s t) := by
    have h := hE_ac.continuousOn; rwa [uIcc_of_le hst] at h
  have hΔ_cont : ContinuousOn Δ (Icc s t) := (hE_cont.smul hY_cont).sub hX_cont
  let R : ℝ → Matrix n n ℝ := fun r ↦
    ∑ k : m, (S.N k - u0 r k • 1) * X r * (S.N k - u0 r k • 1)ᵀ
  have hΔ_deriv : ∀ᵐ τ ∂volume.restrict (Icc s t),
      HasDerivAt Δ (S.A * Δ τ + Δ τ * S.Aᵀ + ∑ k : m, S.N k * Δ τ * (S.N k)ᵀ +
        u0sq τ • Δ τ + R τ) τ := by
    filter_upwards [hEY_deriv, hX_deriv] with τ hτEY hτX
    exact (hτEY.sub hτX).congr_deriv (fundMat_loewner_deriv_alg S u0 τ (E τ) (X τ) (Y τ))
  have hR_int : IntegrableOn R (Icc s t) :=
    integrableOn_loewner_rem S hu0_int hu0_sq_int hX_cont
  have hΔ_all_int : IntegrableOn
      (fun r ↦ S.A * Δ r + Δ r * S.Aᵀ + ∑ k : m, S.N k * Δ r * (S.N k)ᵀ +
        u0sq r • Δ r + R r) (Icc s t) := by
    have h_eq : (fun r ↦ S.A * Δ r + Δ r * S.Aᵀ + ∑ k : m, S.N k * Δ r * (S.N k)ᵀ +
          u0sq r • Δ r + R r) =
        ((biquadSylvOp S.A S.A S.N S.N).toContinuousLinearMap ∘ Δ +
          fun s ↦ vecNormSq (zeroInactiveInput S u s) • Δ s) + R := by
      ext r i j
      simp only [Pi.add_apply, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
        biquadSylvOp_apply, u0sq, u0]
    rw [h_eq]
    exact (((biquadSylvOp S.A S.A S.N S.N).toContinuousLinearMap.integrableOn_comp
      hΔ_cont.integrableOn_Icc).add
      (integrableOn_smul_continuousOn_lyap hu0_sq_int hΔ_cont)).add hR_int
  have hΔ_eq : ∀ τ ∈ Icc s t, Δ τ = 0 + ∫ r in s..τ,
      (S.A * Δ r + Δ r * S.Aᵀ + ∑ k : m, S.N k * Δ r * (S.N k)ᵀ + u0sq r • Δ r + R r) := by
    intro τ hτ
    have hΔs : Δ s = 0 := by
      dsimp only [Δ, E, Y, X, Φ]
      simp only [bqoFundMat_self, sub_self, lyapFlow_zero, intervalIntegral.integral_same,
        Real.exp_zero, one_smul, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    rw [zero_add, eq_comm]
    have hsub : uIcc s τ ⊆ uIcc s t := by
      rw [uIcc_of_le hτ.1, uIcc_of_le hst]; exact Icc_subset_Icc_right hτ.2
    have hi_τ : IntervalIntegrable
        (fun r ↦ S.A * Δ r + Δ r * S.Aᵀ + ∑ k : m, S.N k * Δ r * (S.N k)ᵀ +
          u0sq r • Δ r + R r) volume s τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hΔ_all_int.mono_set (Icc_subset_Icc_right hτ.2))
    ext i j
    have hΔij_eq : (fun r ↦ Δ r i j) =
        fun r ↦ E r * ((evalMatCLM_lyap i j) (Y r)) - X r i j := by
      ext r; simp only [Δ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, evalMatCLM_lyap_apply]
    have hac : AbsolutelyContinuousOnInterval (fun r ↦ Δ r i j) s τ := by
      rw [hΔij_eq]
      exact ((hE_ac.mono hsub).mul
        (((evalMatCLM_lyap i j).lipschitzWith.comp_absolutelyContinuousOnInterval
          hY_ac.1).mono hsub)).sub ((hX_ac i j).mono hsub)
    have hd : ∀ᵐ r, r ∈ uIoc s τ → HasDerivAt (fun r' ↦ Δ r' i j)
        ((S.A * Δ r + Δ r * S.Aᵀ + ∑ k : m, S.N k * Δ r * (S.N k)ᵀ +
          u0sq r • Δ r + R r) i j) r := by
      rw [uIoc_of_le hτ.1]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΔ_deriv] with r hr hmem
      exact (evalMatCLM_lyap i j).hasFDerivAt.comp_hasDerivAt r
        (hr ⟨hmem.1.le, hmem.2.trans hτ.2⟩)
    have hftc := hac.integral_eq_sub_of_ae_hasDerivAt hd
    change (∫ r in s..τ, (evalMatCLM_lyap i j)
      (S.A * Δ r + Δ r * S.Aᵀ + ∑ k : m, S.N k * Δ r * (S.N k)ᵀ + u0sq r • Δ r + R r)) = _
      at hftc
    rw [(evalMatCLM_lyap i j).intervalIntegral_comp_comm hi_τ, hΔs] at hftc
    simpa only [evalMatCLM_lyap_apply, Matrix.zero_apply, sub_zero] using hftc
  have hR_psd : ∀ r ∈ Icc s t, (R r).PosSemidef := fun r _ ↦ Matrix.posSemidef_sum _ fun k _ ↦ by
    have hX_psd : (X r).PosSemidef := by
      have hBB : (S.B * S.Bᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose S.B
      have hpsd := hBB.mul_mul_conjTranspose_same (Φ r)
      simpa only [X, Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd
    have hpsd := hX_psd.mul_mul_conjTranspose_same (S.N k - u0 r k • 1)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd
  have hΔt_psd := posSemidef_of_duhamel_lyap hst S.A S.N hu0_sq_int
    (fun r _ ↦ vecNormSq_nonneg _) hR_int hR_psd Matrix.PosSemidef.zero
    hΔ_cont hΔ_eq t ⟨hst, le_rfl⟩
  have h0s : 0 ≤ ∫ r in (0 : ℝ)..s, u0sq r :=
    intervalIntegral.integral_nonneg hs fun r _ ↦ vecNormSq_nonneg _
  have hsplit : ∫ r in (0 : ℝ)..t, u0sq r =
      (∫ r in (0 : ℝ)..s, u0sq r) + ∫ r in s..t, u0sq r := by
    have hi0 : IntervalIntegrable u0sq volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hs.trans hst)).mpr
        (hu0.integrableOn_vecNormSq_Icc le_rfl)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi0.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (hs.trans hst) ▸ ⟨hs, hst⟩)))
      (hi0.mono_set (uIcc_subset_uIcc (uIcc_of_le (hs.trans hst) ▸ ⟨hs, hst⟩)
        right_mem_uIcc))).symm
  have hY_psd : (Y t).PosSemidef := by
    have hBB : (S.B * S.Bᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose S.B
    exact posSemidef_lyapFlow S hBB (sub_nonneg.mpr hst)
  have hextra := hY_psd.smul (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith) :
    E t ≤ Real.exp (∫ r in (0 : ℝ)..t, u0sq r)))
  have hdecomp : Real.exp (∫ r in (0 : ℝ)..t, u0sq r) • Y t - X t =
      (Real.exp (∫ r in (0 : ℝ)..t, u0sq r) - E t) • Y t + Δ t := by
    dsimp only [Δ]; rw [sub_smul]; abel
  simpa only [u0sq, u0, Y, X, Φ, hdecomp] using hextra.add hΔt_psd


end LyapunovFlow

end Papers.arxiv_2607_19507
