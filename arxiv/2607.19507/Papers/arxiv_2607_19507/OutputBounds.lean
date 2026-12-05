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

public import Papers.arxiv_2607_19507.H2Norm
public import Papers.arxiv_2607_19507.LyapunovFlow

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Output and Model-Reduction Error Bounds via the $\mathcal{H}_2$ Norm

Formalization of the linear-output bilinear bound (`\label{thm:redmann}`), BQO quadratic-output
supremum bound (`\label{thm:bqo_out_est}`), $\mathcal{H}_2$-norm output bound (`\label{cor:yest}`),
and model-reduction output error bound (`\label{cor:yerr_est}`) from Section 5 (`\label{sec:5}`)
of `arXiv:2607.19507` (*Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis,
Optimality Conditions for Model Reduction, and Algorithmic Solutions* by Heike Faßbender, Serkan
Gugercin, and Till Peters).

## Main declarations

* `linearOutput_norm_le`, `bilinear_linearOutput_norm_le`: linear-output bilinear bound
  (`\label{thm:redmann}`).
* `bqoOutput_norm_le`: BQO quadratic-output supremum bound (`\label{thm:bqo_out_est}`).
* `bqoOutput_norm_sq_le_h2NormSq`: $\mathcal{H}_2$-norm squared output bound (`\label{cor:yest}`).
* `bqoOutput_err_norm_sq_le_h2NormSq`: model-reduction output error bound (`\label{cor:yerr_est}`).

## Source correspondence

* Section 5 (`\label{sec:5}`): `bilinear_linearOutput_norm_le` (`\label{thm:redmann}`),
  `bqoOutput_norm_le` (`\label{thm:bqo_out_est}`), `bqoOutput_norm_sq_le_h2NormSq`
  (`\label{cor:yest}`), and `bqoOutput_err_norm_sq_le_h2NormSq` (`\label{cor:yerr_est}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_19507

open Filter MeasureTheory Set Topology
open scoped Kronecker Matrix NNReal

/-! ### 5. Output and Model-Reduction Error Bounds via the $\mathcal{H}_2$ Norm -/

section OutputBounds

open scoped Matrix.Norms.L2Operator

private lemma continuousOn_matrix_mul {a b c : Type*} [Fintype b] {X : Type*}
    [TopologicalSpace X] {s : Set X} {f : X → Matrix a b ℝ} {g : X → Matrix b c ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun x ↦ f x * g x) s := by
  change ContinuousOn (fun x (i : a) (j : c) ↦ (f x * g x) i j) s
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_pi]
  intro j
  simp only [Matrix.mul_apply]
  refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
  have hfik : ContinuousOn (fun x ↦ f x i k) s :=
    (continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)
  have hgkj : ContinuousOn (fun x ↦ g x k j) s :=
    (continuous_apply j).comp_continuousOn ((continuous_apply k).comp_continuousOn hg)
  exact hfik.mul hgkj

private lemma continuousOn_matrix_transpose {a b : Type*} {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → Matrix a b ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ (f x)ᵀ) s := by
  change ContinuousOn (fun x (j : b) (i : a) ↦ (f x)ᵀ j i) s
  rw [continuousOn_pi]
  intro j
  rw [continuousOn_pi]
  intro i
  exact (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

private lemma continuousOn_matrix_trace {a : Type*} [Fintype a] {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → Matrix a a ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ (f x).trace) s := by
  simp only [Matrix.trace, Matrix.diag]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  exact (continuous_apply i).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

private lemma continuousOn_matrix_mulVec {a b : Type*} [Fintype b] {X : Type*}
    [TopologicalSpace X] {s : Set X} {f : X → Matrix a b ℝ} {v : X → b → ℝ}
    (hf : ContinuousOn f s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ f x *ᵥ v x) s := by
  rw [continuousOn_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
  have hfik : ContinuousOn (fun x ↦ f x i k) s :=
    (continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)
  have hvk : ContinuousOn (fun x ↦ v x k) s :=
    (continuous_apply k).comp_continuousOn hv
  exact hfik.mul hvk

private lemma vecNormSq_mulVec_le_trace_mul_transpose {p q : Type*} [Fintype p] [Fintype q]
    (K : Matrix p q ℝ) (v : q → ℝ) :
    vecNormSq (K *ᵥ v) ≤ (K * Kᵀ).trace * vecNormSq v := by
  rw [vecNormSq_def, Matrix.trace_mul_comm K Kᵀ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecNormSq_def, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  calc ∑ j : p, (∑ k : q, K j k * v k) ^ 2
      ≤ ∑ j : p, (∑ k : q, (K j k) ^ 2) * (∑ k : q, (v k) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ j : p, ∑ k : q, (K j k) ^ 2) * ∑ k : q, (v k) ^ 2 := by rw [← Finset.sum_mul]
    _ = (∑ k : q, ∑ j : p, K j k * K j k) * ∑ k : q, (v k) ^ 2 := by
        rw [Finset.sum_comm]; simp only [sq]

private lemma sqrt_vecNormSq_mulVec_le {p q : Type*} [Fintype p] [Fintype q]
    (K : Matrix p q ℝ) (v : q → ℝ) :
    Real.sqrt (vecNormSq (K *ᵥ v)) ≤ Real.sqrt (K * Kᵀ).trace * Real.sqrt (vecNormSq v) := by
  have htr : 0 ≤ (K * Kᵀ).trace := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_self_mul_conjTranspose K).trace_nonneg
  rw [← Real.sqrt_mul htr]
  exact Real.sqrt_le_sqrt (vecNormSq_mulVec_le_trace_mul_transpose K v)

private lemma intervalIntegrable_sqrt_vecNormSq {a : Type*} [Fintype a]
    {f : ℝ → a → ℝ} {s₀ s₁ : ℝ} (hf : IntervalIntegrable f volume s₀ s₁) :
    IntervalIntegrable (fun s ↦ Real.sqrt (vecNormSq (f s))) volume s₀ s₁ := by
  let L : (a → ℝ) →L[ℝ] EuclideanSpace ℝ a := (EuclideanSpace.equiv a ℝ).symm.toContinuousLinearMap
  have hn : ∀ u : a → ℝ, ‖L u‖ = Real.sqrt (vecNormSq u) := fun u ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (vecNormSq_nonneg u)]
    simp [L, vecNormSq_def]
  have hL : IntervalIntegrable (fun s ↦ L (f s)) volume s₀ s₁ :=
    ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
  simpa only [← hn] using hL.norm

private lemma integrableOn_continuous_matrix_mulVec_Icc {a b : Type*} [Fintype a] [Fintype b]
    {K : ℝ → Matrix a b ℝ} {u : ℝ → b → ℝ} {s₀ s₁ : ℝ}
    (hK : ContinuousOn K (Icc s₀ s₁)) (hu : IntegrableOn u (Icc s₀ s₁)) :
    IntegrableOn (fun s ↦ K s *ᵥ u s) (Icc s₀ s₁) := by
  rw [IntegrableOn, integrable_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have hKik : ContinuousOn (fun s ↦ K s i k) (Icc s₀ s₁) :=
    (continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hK)
  have huk : IntegrableOn (fun s ↦ u s k) (Icc s₀ s₁) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).integrableOn_comp hu
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hKik
  refine (huk.norm.const_mul (max M 0)).mono'
    ((hKik.aestronglyMeasurable measurableSet_Icc).mul huk.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    ((by simpa [Real.norm_eq_abs] using hM s hs : |K s i k| ≤ M).trans (le_max_left M 0))
    (abs_nonneg _)

private lemma intervalIntegrable_fundMat_mulVec_B {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} (hu : IsL2Input u) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ bqoFundMat S u t s *ᵥ (S.B *ᵥ u s)) volume 0 t := by
  have hcont : ContinuousOn (fun s ↦ bqoFundMat S u t s * S.B) (Icc 0 t) :=
    continuousOn_matrix_mul
      (continuousOn_bqoFundMat_snd S ht (hu.integrableOn_Icc le_rfl)) continuousOn_const
  have hint := integrableOn_continuous_matrix_mulVec_Icc hcont (hu.integrableOn_Icc le_rfl)
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hint.congr_fun (fun s _ ↦ ?_)
    measurableSet_Icc)
  rw [Matrix.mulVec_mulVec]

/-- Linear-output norm bound (`\label{thm:redmann}`, `\cite[Theorem 4.1]{redmann_bilinear_2021}`):
for any `L²` input `u`, any positive-semidefinite solution `P` to `\eqref{eq:Pfull}`, and any
`t ≥ 0`, `‖C x(t)‖₂ ≤ √(tr(C P Cᵀ)) · exp(0.5 ‖u⁰‖_{L²}²) · ‖u‖_{L²}`. -/
theorem linearOutput_norm_le {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} (hu : IsL2Input u)
    {P : Matrix n n ℝ}
    (hP : S.A * P + P * S.Aᵀ + ∑ k : m, S.N k * P * (S.N k)ᵀ + S.B * S.Bᵀ = 0)
    (hP_psd : P.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (vecNormSq (S.C *ᵥ bqoState S u t)) ≤
      Real.sqrt (S.C * P * S.Cᵀ).trace *
        Real.exp (0.5 * l2InputNormSq (zeroInactiveInput S u)) *
        Real.sqrt (l2InputNormSq u) := by
  classical
  have hi_x := intervalIntegrable_fundMat_mulVec_B S hu ht
  let cCLM : (n → ℝ) →L[ℝ] (p → ℝ) := (Matrix.mulVecLin S.C).toContinuousLinearMap
  have hCx_eq : S.C *ᵥ bqoState S u t =
      ∫ s in (0 : ℝ)..t, (S.C * bqoFundMat S u t s * S.B) *ᵥ u s := by
    rw [bqoState_eq_integral_bqoFundMat S ht (hu.integrableOn_Icc le_rfl)]
    change cCLM (∫ s in (0 : ℝ)..t, bqoFundMat S u t s *ᵥ (S.B *ᵥ u s)) = _
    rw [← cCLM.intervalIntegral_comp_comm hi_x]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [cCLM, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hi_Cx : IntervalIntegrable (fun s ↦ (S.C * bqoFundMat S u t s * S.B) *ᵥ u s) volume 0 t := by
    have hcont : ContinuousOn (fun s ↦ S.C * bqoFundMat S u t s * S.B) (Icc 0 t) :=
      continuousOn_matrix_mul
        (continuousOn_matrix_mul continuousOn_const
          (continuousOn_bqoFundMat_snd S ht (hu.integrableOn_Icc le_rfl)))
        continuousOn_const
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (integrableOn_continuous_matrix_mulVec_Icc hcont (hu.integrableOn_Icc le_rfl))
  let E_inf : ℝ := Real.exp (l2InputNormSq (zeroInactiveInput S u))
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (E_inf * (S.C * lyapFlow S (S.B * S.Bᵀ) (t - s) * S.Cᵀ).trace)
  let h : ℝ → ℝ := fun s ↦ Real.sqrt (vecNormSq (u s))
  have hE_le : Real.exp (∫ r in (0 : ℝ)..t, vecNormSq (zeroInactiveInput S u r)) ≤ E_inf :=
    Real.exp_le_exp.mpr (intervalIntegral_vecNormSq_le_l2InputNormSq
      (isL2Input_zeroInactiveInput S hu) ht)
  have hlyap_psd : ∀ s ∈ Icc 0 t, (lyapFlow S (S.B * S.Bᵀ) (t - s)).PosSemidef := fun s hs ↦ by
    have hBB : (S.B * S.Bᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose S.B
    exact posSemidef_lyapFlow S hBB (sub_nonneg.mpr hs.2)
  have htr_nn : ∀ s ∈ Icc 0 t, 0 ≤ (S.C * lyapFlow S (S.B * S.Bᵀ) (t - s) * S.Cᵀ).trace :=
    fun s hs ↦ by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ((hlyap_psd s hs).mul_mul_conjTranspose_same S.C).trace_nonneg
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    obtain ⟨hcont_lyap, _⟩ := lyapFlow_eq_integral S (S.B * S.Bᵀ) ht
    have h1 : ContinuousOn (fun s ↦ lyapFlow S (S.B * S.Bᵀ) (t - s)) (Icc 0 t) :=
      hcont_lyap.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
    exact (continuousOn_const.mul (continuousOn_matrix_trace
      (continuousOn_matrix_mul (continuousOn_matrix_mul continuousOn_const h1)
        continuousOn_const))).sqrt
  have hg2_int : IntegrableOn (fun s ↦ g s ^ 2) (Icc 0 t) :=
    (hg_cont.pow 2).integrableOn_Icc
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 t)) := by
    have hcont_n : Continuous fun v : m → ℝ ↦ Real.sqrt (vecNormSq v) := by
      simp only [vecNormSq_def]; fun_prop
    exact hcont_n.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Icc_subset_Ici_self le_rfl))
  have hh2_int : IntegrableOn (fun s ↦ h s ^ 2) (Icc 0 t) :=
    (hu.integrableOn_vecNormSq_Icc le_rfl).congr_fun
      (fun s _ ↦ (Real.sq_sqrt (vecNormSq_nonneg _)).symm) measurableSet_Icc
  have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt ht (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ Real.sqrt_nonneg _) (hg_cont.aestronglyMeasurable measurableSet_Icc) hh_meas
    hg2_int hh2_int
  have hpt : ∀ s ∈ uIcc 0 t,
      Real.sqrt (vecNormSq ((S.C * bqoFundMat S u t s * S.B) *ᵥ u s)) ≤ g s * h s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    refine (sqrt_vecNormSq_mulVec_le _ (u s)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    have hloew := (posSemidef_fundMat_loewner_bound S hu hs.1 hs.2).mul_mul_conjTranspose_same S.C
    have hloew_tr := hloew.trace_nonneg
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hloew_tr
    have hmat_eq : (S.C * bqoFundMat S u t s * S.B) * (S.C * bqoFundMat S u t s * S.B)ᵀ =
        S.C * (bqoFundMat S u t s * (S.B * S.Bᵀ) * (bqoFundMat S u t s)ᵀ) * S.Cᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hlin_eq : S.C * (Real.exp (∫ r in (0 : ℝ)..t, vecNormSq (zeroInactiveInput S u r)) •
          lyapFlow S (S.B * S.Bᵀ) (t - s) -
          bqoFundMat S u t s * (S.B * S.Bᵀ) * (bqoFundMat S u t s)ᵀ) * S.Cᵀ =
        Real.exp (∫ r in (0 : ℝ)..t, vecNormSq (zeroInactiveInput S u r)) •
          (S.C * lyapFlow S (S.B * S.Bᵀ) (t - s) * S.Cᵀ) -
          S.C * (bqoFundMat S u t s * (S.B * S.Bᵀ) * (bqoFundMat S u t s)ᵀ) * S.Cᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hlin_eq, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg, ← hmat_eq]
      at hloew_tr
    exact hloew_tr.trans (mul_le_mul_of_nonneg_right hE_le (htr_nn s hs))
  have hg2_eq :
      ∫ s in (0 : ℝ)..t, g s ^ 2 = E_inf * (S.C * finiteReachGramian S t * S.Cᵀ).trace := by
    have hcongr : ∫ s in (0 : ℝ)..t, g s ^ 2 =
        ∫ s in (0 : ℝ)..t, E_inf * (S.C * lyapFlow S (S.B * S.Bᵀ) (t - s) * S.Cᵀ).trace := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      exact Real.sq_sqrt (mul_nonneg (Real.exp_nonneg _) (htr_nn s hs))
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left
        (fun r ↦ (S.C * lyapFlow S (S.B * S.Bᵀ) r * S.Cᵀ).trace) t,
      sub_self, sub_zero]
    congr 1
    obtain ⟨hcont_lyap, _⟩ := lyapFlow_eq_integral S (S.B * S.Bᵀ) ht
    have hi_lyap : IntervalIntegrable (lyapFlow S (S.B * S.Bᵀ)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hcont_lyap.integrableOn_Icc
    let conjCLM : Matrix n n ℝ →L[ℝ] ℝ :=
      ({ toFun := fun M ↦ (S.C * M * S.Cᵀ).trace,
         map_add' := fun M₁ M₂ ↦ by
           simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add],
         map_smul' := fun c M ↦ by
           simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
             RingHom.id_apply] } :
        Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
    rw [finiteReachGramian_def]
    simpa [conjCLM] using conjCLM.intervalIntegral_comp_comm hi_lyap
  have htr_le_P : (S.C * finiteReachGramian S t * S.Cᵀ).trace ≤ (S.C * P * S.Cᵀ).trace := by
    have hsub :=
      ((posSemidef_sub_finiteReachGramian S hP hP_psd ht).mul_mul_conjTranspose_same
        S.C).trace_nonneg
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsub
    have heq : S.C * (P - finiteReachGramian S t) * S.Cᵀ =
        S.C * P * S.Cᵀ - S.C * finiteReachGramian S t * S.Cᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [heq, Matrix.trace_sub, sub_nonneg] at hsub
    exact hsub
  have hu_le : ∫ s in (0 : ℝ)..t, h s ^ 2 ≤ l2InputNormSq u := by
    have hcongr : ∫ s in (0 : ℝ)..t, h s ^ 2 = ∫ s in (0 : ℝ)..t, vecNormSq (u s) :=
      intervalIntegral.integral_congr fun s _ ↦ Real.sq_sqrt (vecNormSq_nonneg _)
    rw [hcongr]
    exact intervalIntegral_vecNormSq_le_l2InputNormSq hu ht
  have hsqrt_E : Real.sqrt E_inf = Real.exp (0.5 * l2InputNormSq (zeroInactiveInput S u)) := by
    dsimp only [E_inf]
    rw [← Real.exp_half, show l2InputNormSq (zeroInactiveInput S u) / 2 =
      0.5 * l2InputNormSq (zeroInactiveInput S u) by ring]
  calc Real.sqrt (vecNormSq (S.C *ᵥ bqoState S u t))
      ≤ ∫ s in (0 : ℝ)..t, Real.sqrt (vecNormSq ((S.C * bqoFundMat S u t s * S.B) *ᵥ u s)) := by
        rw [hCx_eq]; exact sqrt_vecNormSq_intervalIntegral_le ht hi_Cx
    _ ≤ ∫ s in (0 : ℝ)..t, g s * h s :=
        intervalIntegral.integral_mono_on ht (intervalIntegrable_sqrt_vecNormSq hi_Cx) hcs.1
          fun s hs ↦ hpt s (uIcc_of_le ht ▸ hs)
    _ ≤ Real.sqrt (∫ s in (0 : ℝ)..t, g s ^ 2) * Real.sqrt (∫ s in (0 : ℝ)..t, h s ^ 2) := hcs.2
    _ = Real.sqrt (E_inf * (S.C * finiteReachGramian S t * S.Cᵀ).trace) *
          Real.sqrt (∫ s in (0 : ℝ)..t, h s ^ 2) := by rw [hg2_eq]
    _ = (Real.sqrt E_inf * Real.sqrt (S.C * finiteReachGramian S t * S.Cᵀ).trace) *
          Real.sqrt (∫ s in (0 : ℝ)..t, h s ^ 2) := by rw [Real.sqrt_mul (Real.exp_nonneg _)]
    _ ≤ (Real.sqrt E_inf * Real.sqrt (S.C * P * S.Cᵀ).trace) * Real.sqrt (l2InputNormSq u) := by
        gcongr
    _ = Real.sqrt (S.C * P * S.Cᵀ).trace *
          Real.exp (0.5 * l2InputNormSq (zeroInactiveInput S u)) *
          Real.sqrt (l2InputNormSq u) := by rw [hsqrt_E]; ring

/-- Theorem `\label{thm:redmann}` (`\cite[Theorem 4.1]{redmann_bilinear_2021}`): for a bilinear
system (`M_j = 0`) with zero initial state `x(0) = 0` and positive-semidefinite reachability
Gramian `P` solving `\eqref{eq:Pfull}`,
`‖y(t)‖₂ ≤ √(tr(C P Cᵀ)) · exp(0.5 ‖u⁰‖_{L²}²) · ‖u‖_{L²}` for all `t ≥ 0`. -/
theorem bilinear_linearOutput_norm_le {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p]
    (S : BqoRealization n m p) (hM0 : ∀ j : p, S.M j = 0) {u : ℝ → m → ℝ} (hu : IsL2Input u)
    {P : Matrix n n ℝ}
    (hP : S.A * P + P * S.Aᵀ + ∑ k : m, S.N k * P * (S.N k)ᵀ + S.B * S.Bᵀ = 0)
    (hP_psd : P.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (vecNormSq (bqoOutput S u t)) ≤
      Real.sqrt (S.C * P * S.Cᵀ).trace *
        Real.exp (0.5 * l2InputNormSq (zeroInactiveInput S u)) *
        Real.sqrt (l2InputNormSq u) := by
  have hy : bqoOutput S u t = S.C *ᵥ bqoState S u t := by
    ext j; simp [bqoOutput_def, hM0 j]
  rw [hy]
  exact linearOutput_norm_le S hu hP hP_psd ht

private def quadOutputVec {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (t : ℝ) : p → ℝ :=
  fun j : p ↦ bqoState S u t ⬝ᵥ S.M j *ᵥ bqoState S u t

private def quadKernelMat {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (t s₁ s₂ : ℝ) : Matrix p (m × m) ℝ :=
  Matrix.of fun j k ↦
    ((bqoFundMat S u t s₁ * S.B)ᵀ * S.M j * (bqoFundMat S u t s₂ * S.B)) k.1 k.2

private lemma quadKernelMat_mulVec_vecKron {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (t s₁ s₂ : ℝ) (j : p) :
    (quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂)) j =
      ((bqoFundMat S u t s₁ * S.B) *ᵥ u s₁) ⬝ᵥ
        (S.M j *ᵥ ((bqoFundMat S u t s₂ * S.B) *ᵥ u s₂)) := by
  let A₁ := bqoFundMat S u t s₁ * S.B
  let A₂ := bqoFundMat S u t s₂ * S.B
  calc (quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂)) j
      = ∑ k₁ : m, ∑ k₂ : m, (A₁ᵀ * (S.M j * A₂)) k₁ k₂ * (u s₁ k₁ * u s₂ k₂) := by
          simp only [Matrix.mulVec, dotProduct, quadKernelMat, Matrix.of_apply, vecKron_apply,
            Fintype.sum_prod_type, Matrix.mul_assoc, A₁, A₂]
    _ = u s₁ ⬝ᵥ ((A₁ᵀ * (S.M j * A₂)) *ᵥ u s₂) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
          ring
    _ = (A₁ *ᵥ u s₁) ⬝ᵥ (S.M j *ᵥ (A₂ *ᵥ u s₂)) := by
          rw [← Matrix.mulVec_mulVec (u s₂) A₁ᵀ (S.M j * A₂),
            ← Matrix.mulVec_mulVec (u s₂) (S.M j) A₂,
            Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

private lemma quadKernelMat_mul_transpose_trace {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (S : BqoRealization n m p) (hM : ∀ j : p, (S.M j).IsSymm)
    (u : ℝ → m → ℝ) (t s₁ s₂ : ℝ) :
    (quadKernelMat S u t s₁ s₂ * (quadKernelMat S u t s₁ s₂)ᵀ).trace =
      ∑ j : p,
        ((bqoFundMat S u t s₂ * (S.B * S.Bᵀ) * (bqoFundMat S u t s₂)ᵀ) * S.M j *
          (bqoFundMat S u t s₁ * (S.B * S.Bᵀ) * (bqoFundMat S u t s₁)ᵀ) * S.M j).trace := by
  change ∑ j : p, (quadKernelMat S u t s₁ s₂ * (quadKernelMat S u t s₁ s₂)ᵀ) j j = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let A₁ := bqoFundMat S u t s₁ * S.B
  let A₂ := bqoFundMat S u t s₂ * S.B
  have htr : ((A₁ᵀ * S.M j * A₂)ᵀ * (A₁ᵀ * S.M j * A₂)).trace =
      ((A₂ * A₂ᵀ) * S.M j * (A₁ * A₁ᵀ) * S.M j).trace := by
    calc ((A₁ᵀ * S.M j * A₂)ᵀ * (A₁ᵀ * S.M j * A₂)).trace
        = (A₂ᵀ * (S.M j * A₁ * A₁ᵀ * S.M j * A₂)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, (hM j).eq,
              Matrix.mul_assoc]
      _ = ((S.M j * A₁ * A₁ᵀ * S.M j * A₂) * A₂ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = ((S.M j * (A₁ * A₁ᵀ) * S.M j) * (A₂ * A₂ᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A₂ * A₂ᵀ) * (S.M j * (A₁ * A₁ᵀ) * S.M j)).trace := Matrix.trace_mul_comm _ _
      _ = ((A₂ * A₂ᵀ) * S.M j * (A₁ * A₁ᵀ) * S.M j).trace := by simp only [Matrix.mul_assoc]
  have hA1 : A₁ * A₁ᵀ = bqoFundMat S u t s₁ * (S.B * S.Bᵀ) * (bqoFundMat S u t s₁)ᵀ := by
    simp only [A₁, Matrix.transpose_mul, Matrix.mul_assoc]
  have hA2 : A₂ * A₂ᵀ = bqoFundMat S u t s₂ * (S.B * S.Bᵀ) * (bqoFundMat S u t s₂)ᵀ := by
    simp only [A₂, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← hA1, ← hA2, ← htr]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, quadKernelMat, Matrix.of_apply,
    Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  have he : ((A₁ᵀ * S.M j) * A₂) k₂ k₁ =
      ∑ x, (∑ x₁, (∑ x₂, bqoFundMat S u t s₁ x₁ x₂ * S.B x₂ k₂) * S.M j x₁ x) *
        ∑ x₁, bqoFundMat S u t s₂ x x₁ * S.B x₁ k₁ := by
    simp only [A₁, A₂, Matrix.mul_apply, Matrix.transpose_apply]
  have hdiag : ((A₁ᵀ * S.M j * A₂)ᵀ * (A₁ᵀ * S.M j * A₂)) k₁ k₁ =
      ∑ k₂ : m, ((A₁ᵀ * S.M j * A₂) k₂ k₁) * ((A₁ᵀ * S.M j * A₂) k₂ k₁) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← he]; rfl

private def quadLeftCLM {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (t s₁ : ℝ) : (n → ℝ) →L[ℝ] (p → ℝ) :=
  ({ toFun := fun v j ↦ ((bqoFundMat S u t s₁ * S.B) *ᵥ u s₁) ⬝ᵥ (S.M j *ᵥ v),
     map_add' := fun v₁ v₂ ↦ by
       ext j; simp only [Pi.add_apply, Matrix.mulVec_add, dotProduct_add],
     map_smul' := fun c v ↦ by
       ext j; simp only [Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
         RingHom.id_apply] } : (n → ℝ) →ₗ[ℝ] (p → ℝ)).toContinuousLinearMap

private lemma quadLeftCLM_mulVec_B {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (S : BqoRealization n m p) (u : ℝ → m → ℝ) (t s₁ s₂ : ℝ) :
    quadLeftCLM S u t s₁ (bqoFundMat S u t s₂ *ᵥ (S.B *ᵥ u s₂)) =
      quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂) := by
  ext j
  simp only [quadLeftCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mulVec_mulVec, quadKernelMat_mulVec_vecKron]

private lemma intervalIntegrable_quadInner {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} (hu : IsL2Input u)
    {t : ℝ} (ht : 0 ≤ t) (s₁ : ℝ) :
    IntervalIntegrable (fun s₂ ↦ quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂))
      volume 0 t := by
  have hx := intervalIntegrable_fundMat_mulVec_B S hu ht
  have h1 : IntervalIntegrable
      (fun s₂ ↦ quadLeftCLM S u t s₁ (bqoFundMat S u t s₂ *ᵥ (S.B *ᵥ u s₂))) volume 0 t :=
    ⟨(quadLeftCLM S u t s₁).integrable_comp hx.1, (quadLeftCLM S u t s₁).integrable_comp hx.2⟩
  exact h1.congr fun s₂ _ ↦ quadLeftCLM_mulVec_B S u t s₁ s₂

private lemma intervalIntegrable_quadOuter {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} (hu : IsL2Input u) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..t, quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂))
      volume 0 t := by
  have hi_x := intervalIntegrable_fundMat_mulVec_B S hu ht
  have hx := bqoState_eq_integral_bqoFundMat S ht (hu.integrableOn_Icc le_rfl)
  let K₁ : ℝ → Matrix p m ℝ := fun s₁ ↦ Matrix.of fun j k ↦
    (((bqoFundMat S u t s₁ * S.B)ᵀ * S.M j) *ᵥ bqoState S u t) k
  have hK₁_cont : ContinuousOn K₁ (Icc 0 t) := by
    change ContinuousOn (fun s₁ (j : p) (k : m) ↦ K₁ s₁ j k) (Icc 0 t)
    rw [continuousOn_pi]
    intro j
    rw [continuousOn_pi]
    intro k
    have hcont_f : ContinuousOn (fun s₁ ↦ (bqoFundMat S u t s₁ * S.B)ᵀ) (Icc 0 t) :=
      continuousOn_matrix_transpose (continuousOn_matrix_mul
        (continuousOn_bqoFundMat_snd S ht (hu.integrableOn_Icc le_rfl)) continuousOn_const)
    have hcont_v : ContinuousOn (fun s₁ ↦ ((bqoFundMat S u t s₁ * S.B)ᵀ * S.M j) *ᵥ bqoState S u t)
        (Icc 0 t) :=
      continuousOn_matrix_mulVec (continuousOn_matrix_mul hcont_f continuousOn_const)
        continuousOn_const
    exact (continuous_apply k).comp_continuousOn hcont_v
  have hint_K₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    (integrableOn_continuous_matrix_mulVec_Icc hK₁_cont (hu.integrableOn_Icc le_rfl))
  refine hint_K₁.congr fun s₁ _ ↦ ?_
  have hcomm := (quadLeftCLM S u t s₁).intervalIntegral_comp_comm hi_x
  have hcongr := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := t) (μ := volume)
    fun s₂ _ ↦ quadLeftCLM_mulVec_B S u t s₁ s₂
  rw [hcongr, ← hx] at hcomm
  rw [hcomm]
  ext j
  simp only [quadLeftCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    K₁, Matrix.mulVec, Matrix.of_apply]
  change (((bqoFundMat S u t s₁ * S.B)ᵀ * S.M j) *ᵥ bqoState S u t) ⬝ᵥ u s₁ =
    ((bqoFundMat S u t s₁ * S.B) *ᵥ u s₁) ⬝ᵥ (S.M j *ᵥ bqoState S u t)
  rw [← Matrix.mulVec_mulVec (bqoState S u t) (bqoFundMat S u t s₁ * S.B)ᵀ (S.M j),
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

private lemma quadOutputVec_eq_iterated_integral {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (S : BqoRealization n m p) {u : ℝ → m → ℝ} (hu : IsL2Input u) {t : ℝ} (ht : 0 ≤ t) :
    quadOutputVec S u t =
      ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..t,
        quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂) := by
  have hi_x := intervalIntegrable_fundMat_mulVec_B S hu ht
  have hx := bqoState_eq_integral_bqoFundMat S ht (hu.integrableOn_Icc le_rfl)
  have hi_out := intervalIntegrable_quadOuter S hu ht
  ext j
  let evalJ : (p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  have h1 : ∀ s₁ : ℝ,
      (∫ s₂ in (0 : ℝ)..t, quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂)) j =
        ((bqoFundMat S u t s₁ * S.B) *ᵥ u s₁) ⬝ᵥ (S.M j *ᵥ bqoState S u t) := fun s₁ ↦ by
    have hcomm := (quadLeftCLM S u t s₁).intervalIntegral_comp_comm hi_x
    have hcongr := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := t) (μ := volume)
      fun s₂ _ ↦ quadLeftCLM_mulVec_B S u t s₁ s₂
    rw [hcongr, ← hx] at hcomm
    exact congrFun hcomm j
  change quadOutputVec S u t j =
    evalJ (∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..t,
      quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂))
  rw [← evalJ.intervalIntegral_comp_comm hi_out]
  have hcongr1 : (∫ s₁ in (0 : ℝ)..t,
      evalJ (∫ s₂ in (0 : ℝ)..t, quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂))) =
      ∫ s₁ in (0 : ℝ)..t,
        ((bqoFundMat S u t s₁ * S.B) *ᵥ u s₁) ⬝ᵥ (S.M j *ᵥ bqoState S u t) :=
    intervalIntegral.integral_congr fun s₁ _ ↦ h1 s₁
  rw [hcongr1]
  let dotR : (n → ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun v ↦ v ⬝ᵥ (S.M j *ᵥ bqoState S u t),
       map_add' := fun v₁ v₂ ↦ add_dotProduct v₁ v₂ _,
       map_smul' := fun c v ↦ by simp [smul_dotProduct] } : (n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hcomm2 := dotR.intervalIntegral_comp_comm hi_x
  have hcongr2 : (∫ s₁ in (0 : ℝ)..t, dotR (bqoFundMat S u t s₁ *ᵥ (S.B *ᵥ u s₁))) =
      ∫ s₁ in (0 : ℝ)..t, ((bqoFundMat S u t s₁ * S.B) *ᵥ u s₁) ⬝ᵥ (S.M j *ᵥ bqoState S u t) :=
    intervalIntegral.integral_congr fun s₁ _ ↦ by
      simp [dotR, Matrix.mulVec_mulVec]
  rw [← hcongr2, hcomm2, ← hx]
  rfl

private lemma continuousOn_intervalIntegral_prod {f : ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t ×ˢ Icc 0 t)) :
    ContinuousOn (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..t, f (s₁, s₂)) (Icc 0 t) := by
  obtain ⟨B_bd, hB_bd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  intro s₀ hs₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ max B_bd 0) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with s₁ hs₁
    have hcomp : ContinuousOn (fun s₂ ↦ f (s₁, s₂)) (Icc 0 t) :=
      hf.comp (continuousOn_const.prodMk continuousOn_id) fun s₂ hs₂ ↦ ⟨hs₁, hs₂⟩
    exact (hcomp.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (uIoc_of_le ht ▸ Ioc_subset_Icc_self) le_rfl)
  · filter_upwards [self_mem_nhdsWithin] with s₁ hs₁
    filter_upwards with s₂ hmem
    rw [uIoc_of_le ht] at hmem
    have hbd := hB_bd (s₁, s₂) ⟨hs₁, Ioc_subset_Icc_self hmem⟩
    rw [Real.norm_eq_abs] at hbd ⊢
    exact hbd.trans (le_max_left B_bd 0)
  · filter_upwards with s₂ hmem
    rw [uIoc_of_le ht] at hmem
    have hs₂ : s₂ ∈ Icc 0 t := Ioc_subset_Icc_self hmem
    have hwa : ContinuousWithinAt f (Icc 0 t ×ˢ Icc 0 t) (s₀, s₂) := hf (s₀, s₂) ⟨hs₀, hs₂⟩
    have hproj : ContinuousWithinAt (fun s₁ : ℝ ↦ (s₁, s₂)) (Icc 0 t) s₀ :=
      continuousWithinAt_id.prodMk continuousWithinAt_const
    exact ContinuousWithinAt.comp hwa hproj (fun _ hs₁ ↦ ⟨hs₁, hs₂⟩)

private lemma quadOutputVec_norm_le {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (S : BqoRealization n m p) (hM : ∀ j : p, (S.M j).IsSymm)
    {u : ℝ → m → ℝ} (hu : IsL2Input u) {P : Matrix n n ℝ}
    (hP : S.A * P + P * S.Aᵀ + ∑ k : m, S.N k * P * (S.N k)ᵀ + S.B * S.Bᵀ = 0)
    (hP_psd : P.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (vecNormSq (quadOutputVec S u t)) ≤
      Real.sqrt (∑ j : p, (P * S.M j * P * S.M j).trace) *
        Real.exp (l2InputNormSq (zeroInactiveInput S u)) *
        Real.sqrt (l2TensorNormSq u) := by
  classical
  let E_inf : ℝ := Real.exp (l2InputNormSq (zeroInactiveInput S u))
  have hE_le : Real.exp (∫ r in (0 : ℝ)..t, vecNormSq (zeroInactiveInput S u r)) ≤ E_inf :=
    Real.exp_le_exp.mpr (intervalIntegral_vecNormSq_le_l2InputNormSq
      (isL2Input_zeroInactiveInput S hu) ht)
  let Zbar : ℝ → Matrix n n ℝ := fun s ↦ lyapFlow S (S.B * S.Bᵀ) (t - s)
  have hZ_psd : ∀ s ∈ Icc 0 t, (Zbar s).PosSemidef := fun s hs ↦ by
    have hBB : (S.B * S.Bᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose S.B
    exact posSemidef_lyapFlow S hBB (sub_nonneg.mpr hs.2)
  let qKernelTrace : ℝ → ℝ → ℝ := fun s₁ s₂ ↦
    ∑ j : p, (Zbar s₂ * S.M j * Zbar s₁ * S.M j).trace
  have hqK_nn : ∀ s₁ ∈ Icc 0 t, ∀ s₂ ∈ Icc 0 t, 0 ≤ qKernelTrace s₁ s₂ := fun s₁ hs₁ s₂ hs₂ ↦
    Finset.sum_nonneg fun j _ ↦ by
      have h1 : (Zbar s₁ - 0).PosSemidef := by simpa using hZ_psd s₁ hs₁
      have h2 : (Zbar s₂ - 0).PosSemidef := by simpa using hZ_psd s₂ hs₂
      simpa using trace_mul_symm_mul_symm_le h1 h2 Matrix.PosSemidef.zero (hZ_psd s₂ hs₂) (hM j)
  have hqK_cont : ContinuousOn (fun q : ℝ × ℝ ↦ qKernelTrace q.1 q.2) (Icc 0 t ×ˢ Icc 0 t) := by
    obtain ⟨hcont_lyap, _⟩ := lyapFlow_eq_integral S (S.B * S.Bᵀ) ht
    have hZ_cont : ContinuousOn Zbar (Icc 0 t) :=
      hcont_lyap.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    have hZ1 : ContinuousOn (fun q : ℝ × ℝ ↦ Zbar q.1) (Icc 0 t ×ˢ Icc 0 t) :=
      hZ_cont.comp continuous_fst.continuousOn fun _ hq ↦ hq.1
    have hZ2 : ContinuousOn (fun q : ℝ × ℝ ↦ Zbar q.2) (Icc 0 t ×ˢ Icc 0 t) :=
      hZ_cont.comp continuous_snd.continuousOn fun _ hq ↦ hq.2
    exact continuousOn_matrix_trace
      (continuousOn_matrix_mul
        (continuousOn_matrix_mul (continuousOn_matrix_mul hZ2 continuousOn_const) hZ1)
        continuousOn_const)
  have hloew_tr : ∀ s₁ ∈ Icc 0 t, ∀ s₂ ∈ Icc 0 t,
      (quadKernelMat S u t s₁ s₂ * (quadKernelMat S u t s₁ s₂)ᵀ).trace ≤
        E_inf ^ 2 * qKernelTrace s₁ s₂ := by
    intro s₁ hs₁ s₂ hs₂
    rw [quadKernelMat_mul_transpose_trace S hM u t s₁ s₂]
    let E_t : ℝ := Real.exp (∫ r in (0 : ℝ)..t, vecNormSq (zeroInactiveInput S u r))
    have h1 := posSemidef_fundMat_loewner_bound S hu hs₁.1 hs₁.2
    have h2 := posSemidef_fundMat_loewner_bound S hu hs₂.1 hs₂.2
    have hX1_psd : (bqoFundMat S u t s₁ * (S.B * S.Bᵀ) * (bqoFundMat S u t s₁)ᵀ).PosSemidef := by
      have hBB : (S.B * S.Bᵀ).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose S.B
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hBB.mul_mul_conjTranspose_same (bqoFundMat S u t s₁)
    have hEZ2_psd : (E_t • Zbar s₂).PosSemidef := (hZ_psd s₂ hs₂).smul (Real.exp_nonneg _)
    have hsum_le : ∑ j : p,
          ((bqoFundMat S u t s₂ * (S.B * S.Bᵀ) * (bqoFundMat S u t s₂)ᵀ) * S.M j *
            (bqoFundMat S u t s₁ * (S.B * S.Bᵀ) * (bqoFundMat S u t s₁)ᵀ) * S.M j).trace ≤
        ∑ j : p, ((E_t • Zbar s₂) * S.M j * (E_t • Zbar s₁) * S.M j).trace :=
      Finset.sum_le_sum fun j _ ↦ trace_mul_symm_mul_symm_le h1 h2 hX1_psd hEZ2_psd (hM j)
    have hfactor : ∑ j : p, ((E_t • Zbar s₂) * S.M j * (E_t • Zbar s₁) * S.M j).trace =
        E_t ^ 2 * qKernelTrace s₁ s₂ := by
      simp only [qKernelTrace, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [hfactor] at hsum_le
    refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (hqK_nn s₁ hs₁ s₂ hs₂))
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hE_le 2
  let h : ℝ → ℝ := fun s ↦ Real.sqrt (vecNormSq (u s))
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 t)) := by
    have hcont_n : Continuous fun v : m → ℝ ↦ Real.sqrt (vecNormSq v) := by
      simp only [vecNormSq_def]; fun_prop
    exact hcont_n.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Icc_subset_Ici_self le_rfl))
  have hh2_int : IntegrableOn (fun s ↦ h s ^ 2) (Icc 0 t) :=
    (hu.integrableOn_vecNormSq_Icc le_rfl).congr_fun
      (fun s _ ↦ (Real.sq_sqrt (vecNormSq_nonneg _)).symm) measurableSet_Icc
  have hu_le : ∫ s in (0 : ℝ)..t, h s ^ 2 ≤ l2InputNormSq u := by
    have hcongr : ∫ s in (0 : ℝ)..t, h s ^ 2 = ∫ s in (0 : ℝ)..t, vecNormSq (u s) :=
      intervalIntegral.integral_congr fun s _ ↦ Real.sq_sqrt (vecNormSq_nonneg _)
    rw [hcongr]
    exact intervalIntegral_vecNormSq_le_l2InputNormSq hu ht
  let g₂ : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ Real.sqrt (E_inf ^ 2 * qKernelTrace s₁ s₂)
  have hg₂_cont_s₂ : ∀ s₁ ∈ Icc 0 t, ContinuousOn (g₂ s₁) (Icc 0 t) := fun s₁ hs₁ ↦
    (continuousOn_const.mul (hqK_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s₂ hs₂ ↦ ⟨hs₁, hs₂⟩)).sqrt
  have hinner_bound : ∀ s₁ ∈ Icc 0 t,
      Real.sqrt (vecNormSq (∫ s₂ in (0 : ℝ)..t,
        quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂))) ≤
        (Real.sqrt (∫ s₂ in (0 : ℝ)..t, E_inf ^ 2 * qKernelTrace s₁ s₂) *
          Real.sqrt (l2InputNormSq u)) * h s₁ := by
    intro s₁ hs₁
    have hi_in := intervalIntegrable_quadInner S hu ht s₁
    have hg2_int : IntegrableOn (fun s₂ ↦ g₂ s₁ s₂ ^ 2) (Icc 0 t) :=
      ((hg₂_cont_s₂ s₁ hs₁).pow 2).integrableOn_Icc
    have hcs2 := intervalIntegral_mul_le_sqrt_mul_sqrt ht (fun _ ↦ Real.sqrt_nonneg _)
      (fun _ ↦ Real.sqrt_nonneg _) ((hg₂_cont_s₂ s₁ hs₁).aestronglyMeasurable measurableSet_Icc)
      hh_meas hg2_int hh2_int
    have hpt2 : ∀ s₂ ∈ Icc 0 t,
        Real.sqrt (vecNormSq (quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂))) ≤
          (g₂ s₁ s₂ * h s₂) * h s₁ := fun s₂ hs₂ ↦ by
      have hk := sqrt_vecNormSq_mulVec_le (quadKernelMat S u t s₁ s₂) (vecKron (u s₁) (u s₂))
      rw [vecNormSq_vecKron, Real.sqrt_mul (vecNormSq_nonneg _)] at hk
      have htr := Real.sqrt_le_sqrt (hloew_tr s₁ hs₁ s₂ hs₂)
      calc Real.sqrt (vecNormSq (quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂)))
          ≤ Real.sqrt (quadKernelMat S u t s₁ s₂ * (quadKernelMat S u t s₁ s₂)ᵀ).trace *
              (h s₁ * h s₂) := hk
        _ ≤ g₂ s₁ s₂ * (h s₁ * h s₂) :=
            mul_le_mul_of_nonneg_right htr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (g₂ s₁ s₂ * h s₂) * h s₁ := by ring
    have hg2_eq : ∫ s₂ in (0 : ℝ)..t, g₂ s₁ s₂ ^ 2 =
        ∫ s₂ in (0 : ℝ)..t, E_inf ^ 2 * qKernelTrace s₁ s₂ :=
      intervalIntegral.integral_congr fun s₂ hs₂ ↦ by
        rw [uIcc_of_le ht] at hs₂
        exact Real.sq_sqrt (mul_nonneg (sq_nonneg _) (hqK_nn s₁ hs₁ s₂ hs₂))
    calc Real.sqrt (vecNormSq (∫ s₂ in (0 : ℝ)..t,
            quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂)))
        ≤ ∫ s₂ in (0 : ℝ)..t,
            Real.sqrt (vecNormSq (quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂))) :=
          sqrt_vecNormSq_intervalIntegral_le ht hi_in
      _ ≤ ∫ s₂ in (0 : ℝ)..t, (g₂ s₁ s₂ * h s₂) * h s₁ :=
          intervalIntegral.integral_mono_on ht (intervalIntegrable_sqrt_vecNormSq hi_in)
            (hcs2.1.mul_const (h s₁)) hpt2
      _ = (∫ s₂ in (0 : ℝ)..t, g₂ s₁ s₂ * h s₂) * h s₁ :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ (Real.sqrt (∫ s₂ in (0 : ℝ)..t, g₂ s₁ s₂ ^ 2) *
            Real.sqrt (∫ s₂ in (0 : ℝ)..t, h s₂ ^ 2)) * h s₁ :=
          mul_le_mul_of_nonneg_right hcs2.2 (Real.sqrt_nonneg _)
      _ ≤ (Real.sqrt (∫ s₂ in (0 : ℝ)..t, E_inf ^ 2 * qKernelTrace s₁ s₂) *
            Real.sqrt (l2InputNormSq u)) * h s₁ := by
          rw [hg2_eq]; gcongr
  let G₁ : ℝ → ℝ := fun s₁ ↦
    Real.sqrt (∫ s₂ in (0 : ℝ)..t, E_inf ^ 2 * qKernelTrace s₁ s₂) * Real.sqrt (l2InputNormSq u)
  have hG₁_cont : ContinuousOn G₁ (Icc 0 t) :=
    (continuousOn_intervalIntegral_prod ht (continuousOn_const.mul hqK_cont)).sqrt.mul
      continuousOn_const
  have hG₁_nn : ∀ s₁, 0 ≤ G₁ s₁ := fun _ ↦
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hG₁2_int : IntegrableOn (fun s₁ ↦ G₁ s₁ ^ 2) (Icc 0 t) :=
    (hG₁_cont.pow 2).integrableOn_Icc
  have hcs1 := intervalIntegral_mul_le_sqrt_mul_sqrt ht hG₁_nn (fun _ ↦ Real.sqrt_nonneg _)
    (hG₁_cont.aestronglyMeasurable measurableSet_Icc) hh_meas hG₁2_int hh2_int
  have hG₁2_eq : ∫ s₁ in (0 : ℝ)..t, G₁ s₁ ^ 2 =
      (E_inf ^ 2 *
        ∑ j : p, (finiteReachGramian S t * S.M j * finiteReachGramian S t * S.M j).trace) *
        l2InputNormSq u := by
    have hinner_nn : ∀ s₁ ∈ Icc 0 t,
        0 ≤ ∫ s₂ in (0 : ℝ)..t, E_inf ^ 2 * qKernelTrace s₁ s₂ := fun s₁ hs₁ ↦
      intervalIntegral.integral_nonneg ht fun s₂ hs₂ ↦
        mul_nonneg (sq_nonneg _) (hqK_nn s₁ hs₁ s₂ hs₂)
    have hcongr : ∫ s₁ in (0 : ℝ)..t, G₁ s₁ ^ 2 =
        ∫ s₁ in (0 : ℝ)..t,
          (∫ s₂ in (0 : ℝ)..t, E_inf ^ 2 * qKernelTrace s₁ s₂) * l2InputNormSq u := by
      refine intervalIntegral.integral_congr fun s₁ hs₁ ↦ ?_
      rw [uIcc_of_le ht] at hs₁
      dsimp only [G₁]
      rw [mul_pow, Real.sq_sqrt (hinner_nn s₁ hs₁), Real.sq_sqrt (l2InputNormSq_nonneg u)]
    rw [hcongr, intervalIntegral.integral_mul_const]
    congr 1
    obtain ⟨hcont_lyap, _⟩ := lyapFlow_eq_integral S (S.B * S.Bᵀ) ht
    have hZ_cont : ContinuousOn Zbar (Icc 0 t) :=
      hcont_lyap.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
    have hi_Z : IntervalIntegrable Zbar volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hZ_cont.integrableOn_Icc
    have hZ_int_eq : ∫ s in (0 : ℝ)..t, Zbar s = finiteReachGramian S t := by
      dsimp only [Zbar]
      rw [finiteReachGramian_def,
        intervalIntegral.integral_comp_sub_left (fun r ↦ lyapFlow S (S.B * S.Bᵀ) r) t,
        sub_self, sub_zero]
    have hinner_eq : ∀ s₁ : ℝ, (∫ s₂ in (0 : ℝ)..t, E_inf ^ 2 * qKernelTrace s₁ s₂) =
        E_inf ^ 2 * ∑ j : p, (finiteReachGramian S t * S.M j * Zbar s₁ * S.M j).trace :=
      fun s₁ ↦ by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        let L₂ : Matrix n n ℝ →L[ℝ] ℝ :=
          ({ toFun := fun M ↦ ∑ j : p, (M * S.M j * Zbar s₁ * S.M j).trace,
             map_add' := fun M₁ M₂ ↦ by
               simp only [Matrix.add_mul, Matrix.trace_add, Finset.sum_add_distrib],
             map_smul' := fun c M ↦ by
               simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum,
                 RingHom.id_apply] } :
            Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
        have hcomm := L₂.intervalIntegral_comp_comm hi_Z
        rw [hZ_int_eq] at hcomm
        simpa [L₂, qKernelTrace] using hcomm
    rw [intervalIntegral.integral_congr fun s₁ _ ↦ hinner_eq s₁,
      intervalIntegral.integral_const_mul]
    congr 1
    let L₁ : Matrix n n ℝ →L[ℝ] ℝ :=
      ({ toFun := fun M ↦ ∑ j : p, (finiteReachGramian S t * S.M j * M * S.M j).trace,
         map_add' := fun M₁ M₂ ↦ by
           simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Finset.sum_add_distrib],
         map_smul' := fun c M ↦ by
           simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
             ← Finset.mul_sum, RingHom.id_apply] } :
        Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hcomm := L₁.intervalIntegral_comp_comm hi_Z
    rw [hZ_int_eq] at hcomm
    simpa [L₁] using hcomm
  have htr_quad_le_P :
      (∑ j : p, (finiteReachGramian S t * S.M j * finiteReachGramian S t * S.M j).trace) ≤
        ∑ j : p, (P * S.M j * P * S.M j).trace :=
    Finset.sum_le_sum fun j _ ↦ trace_mul_symm_mul_symm_le
      (posSemidef_sub_finiteReachGramian S hP hP_psd ht)
      (posSemidef_sub_finiteReachGramian S hP hP_psd ht)
      (posSemidef_finiteReachGramian S ht) hP_psd (hM j)
  have htr_quad_nn :
      0 ≤ ∑ j : p, (finiteReachGramian S t * S.M j * finiteReachGramian S t * S.M j).trace :=
    Finset.sum_nonneg fun j _ ↦
      trace_mul_symm_mul_symm_nonneg (posSemidef_finiteReachGramian S ht) (hM j)
  have hi_out := intervalIntegrable_quadOuter S hu ht
  calc Real.sqrt (vecNormSq (quadOutputVec S u t))
      ≤ ∫ s₁ in (0 : ℝ)..t, Real.sqrt (vecNormSq (∫ s₂ in (0 : ℝ)..t,
          quadKernelMat S u t s₁ s₂ *ᵥ vecKron (u s₁) (u s₂))) := by
        rw [quadOutputVec_eq_iterated_integral S hu ht]
        exact sqrt_vecNormSq_intervalIntegral_le ht hi_out
    _ ≤ ∫ s₁ in (0 : ℝ)..t, G₁ s₁ * h s₁ :=
        intervalIntegral.integral_mono_on ht (intervalIntegrable_sqrt_vecNormSq hi_out)
          hcs1.1 hinner_bound
    _ ≤ Real.sqrt (∫ s₁ in (0 : ℝ)..t, G₁ s₁ ^ 2) *
          Real.sqrt (∫ s₁ in (0 : ℝ)..t, h s₁ ^ 2) := hcs1.2
    _ ≤ Real.sqrt ((E_inf ^ 2 *
          ∑ j : p, (finiteReachGramian S t * S.M j * finiteReachGramian S t * S.M j).trace) *
          l2InputNormSq u) * Real.sqrt (l2InputNormSq u) := by
        rw [hG₁2_eq]; gcongr
    _ = (E_inf *
          Real.sqrt (∑ j : p,
            (finiteReachGramian S t * S.M j * finiteReachGramian S t * S.M j).trace) *
          Real.sqrt (l2InputNormSq u)) * Real.sqrt (l2InputNormSq u) := by
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) htr_quad_nn),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)]
    _ = E_inf *
          Real.sqrt (∑ j : p,
            (finiteReachGramian S t * S.M j * finiteReachGramian S t * S.M j).trace) *
          (Real.sqrt (l2InputNormSq u) * Real.sqrt (l2InputNormSq u)) := by ring
    _ = E_inf *
          Real.sqrt (∑ j : p,
            (finiteReachGramian S t * S.M j * finiteReachGramian S t * S.M j).trace) *
          Real.sqrt (l2TensorNormSq u) := by
        rw [Real.mul_self_sqrt (l2InputNormSq_nonneg u), l2TensorNormSq_def,
          Real.sqrt_sq (l2InputNormSq_nonneg u)]
    _ ≤ Real.sqrt (∑ j : p, (P * S.M j * P * S.M j).trace) *
          Real.exp (l2InputNormSq (zeroInactiveInput S u)) *
          Real.sqrt (l2TensorNormSq u) := by
        rw [mul_comm E_inf]
        gcongr

/-- Theorem `\label{thm:bqo_out_est}`: for a BQO system `S` with zero initial state `x(0) = 0`,
symmetric `M_j`, and positive-semidefinite `P` solving `\eqref{eq:Pfull}`,
`‖y(t)‖₂ ≤ √(tr(C P Cᵀ)) · exp(0.5 ‖u⁰‖_{L²}²) · ‖u‖_{L²} +
√(∑ j, tr(P M_j P M_j)) · exp(‖u⁰‖_{L²}²) · ‖u ⊗ u‖_{L²}`
for all `t ≥ 0`. -/
theorem bqoOutput_norm_le {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (S : BqoRealization n m p) (hM : ∀ j : p, (S.M j).IsSymm)
    {u : ℝ → m → ℝ} (hu : IsL2Input u) {P : Matrix n n ℝ}
    (hP : S.A * P + P * S.Aᵀ + ∑ k : m, S.N k * P * (S.N k)ᵀ + S.B * S.Bᵀ = 0)
    (hP_psd : P.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (vecNormSq (bqoOutput S u t)) ≤
      Real.sqrt (S.C * P * S.Cᵀ).trace *
        Real.exp (0.5 * l2InputNormSq (zeroInactiveInput S u)) *
        Real.sqrt (l2InputNormSq u) +
      Real.sqrt (∑ j : p, (P * S.M j * P * S.M j).trace) *
        Real.exp (l2InputNormSq (zeroInactiveInput S u)) *
        Real.sqrt (l2TensorNormSq u) := by
  classical
  have hy_split : bqoOutput S u t = S.C *ᵥ bqoState S u t + quadOutputVec S u t := rfl
  have hlin := linearOutput_norm_le S hu hP hP_psd ht
  have hquad := quadOutputVec_norm_le S hM hu hP hP_psd ht
  calc Real.sqrt (vecNormSq (bqoOutput S u t))
      ≤ Real.sqrt (vecNormSq (S.C *ᵥ bqoState S u t)) +
          Real.sqrt (vecNormSq (quadOutputVec S u t)) := by
        rw [hy_split]; exact sqrt_vecNormSq_add_le _ _
    _ ≤ _ := add_le_add hlin hquad

private lemma bqoOutput_norm_sq_le_of_gramian {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p]
    {S : BqoRealization n m p} (hM : ∀ j : p, (S.M j).IsSymm)
    {P : Matrix n n ℝ}
    (hP : S.A * P + P * S.Aᵀ + ∑ k : m, S.N k * P * (S.N k)ᵀ + S.B * S.Bᵀ = 0)
    (hP_psd : P.PosSemidef)
    {u : ℝ → m → ℝ} (hu : IsL2Input u) {t : ℝ} (ht : 0 ≤ t) :
    vecNormSq (bqoOutput S u t) ≤
      ((S.C * P * S.Cᵀ).trace + ∑ j : p, (P * S.M j * P * S.M j).trace) *
        (Real.exp (l2InputNormSq (zeroInactiveInput S u)) * l2InputNormSq u +
          Real.exp (2 * l2InputNormSq (zeroInactiveInput S u)) * l2TensorNormSq u) := by
  have h1 := bqoOutput_norm_le S hM hu hP hP_psd ht
  set T₁ := Real.sqrt (S.C * P * S.Cᵀ).trace
  set U₁ := Real.exp (0.5 * l2InputNormSq (zeroInactiveInput S u)) * Real.sqrt (l2InputNormSq u)
  set T₂ := Real.sqrt (∑ j : p, (P * S.M j * P * S.M j).trace)
  set U₂ := Real.exp (l2InputNormSq (zeroInactiveInput S u)) * Real.sqrt (l2TensorNormSq u)
  have htr1_nn : 0 ≤ (S.C * P * S.Cᵀ).trace := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hP_psd.mul_mul_conjTranspose_same S.C).trace_nonneg
  have htr2_nn : 0 ≤ ∑ j : p, (P * S.M j * P * S.M j).trace :=
    Finset.sum_nonneg fun j _ ↦ trace_mul_symm_mul_symm_nonneg hP_psd (hM j)
  have hT1_sq : T₁ ^ 2 = (S.C * P * S.Cᵀ).trace := Real.sq_sqrt htr1_nn
  have hT2_sq : T₂ ^ 2 = ∑ j : p, (P * S.M j * P * S.M j).trace := Real.sq_sqrt htr2_nn
  have hU1_sq : U₁ ^ 2 = Real.exp (l2InputNormSq (zeroInactiveInput S u)) * l2InputNormSq u := by
    dsimp only [U₁]
    rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (l2InputNormSq_nonneg u)]
    have h2 : (2 : ℕ) * (0.5 * l2InputNormSq (zeroInactiveInput S u)) =
        l2InputNormSq (zeroInactiveInput S u) := by ring
    rw [h2]
  have hU2_sq : U₂ ^ 2 =
      Real.exp (2 * l2InputNormSq (zeroInactiveInput S u)) * l2TensorNormSq u := by
    dsimp only [U₂]
    rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (l2TensorNormSq_nonneg u)]
    simp only [Nat.cast_ofNat]
  have hsq : vecNormSq (bqoOutput S u t) ≤ (T₁ * U₁ + T₂ * U₂) ^ 2 := by
    rw [← Real.sq_sqrt (vecNormSq_nonneg _)]
    have h1' : Real.sqrt (vecNormSq (bqoOutput S u t)) ≤ T₁ * U₁ + T₂ * U₂ := by
      simpa only [T₁, U₁, T₂, U₂, mul_assoc] using h1
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1' 2
  have hcs_alg : (T₁ * U₁ + T₂ * U₂) ^ 2 ≤ (T₁ ^ 2 + T₂ ^ 2) * (U₁ ^ 2 + U₂ ^ 2) := by
    nlinarith [sq_nonneg (T₁ * U₂ - T₂ * U₁)]
  rw [← hT1_sq, ← hT2_sq, ← hU1_sq, ← hU2_sq]
  exact hsq.trans hcs_alg

/-- Theorem `\label{cor:yest}`: under stability and bilinear contraction bounds for `S`,
`‖y(t)‖₂² ≤ ‖S‖_{ℋ₂}² · (exp(‖u⁰‖_{L²}²) ‖u‖_{L²}² + exp(2 ‖u⁰‖_{L²}²) ‖u ⊗ u‖_{L²}²)`
for all `t ≥ 0`. -/
theorem bqoOutput_norm_sq_le_h2NormSq {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hM : ∀ j : p, (S.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    {u : ℝ → m → ℝ} (hu : IsL2Input u) {t : ℝ} (ht : 0 ≤ t) :
    vecNormSq (bqoOutput S u t) ≤
      h2NormSq S *
        (Real.exp (l2InputNormSq (zeroInactiveInput S u)) * l2InputNormSq u +
          Real.exp (2 * l2InputNormSq (zeroInactiveInput S u)) * l2TensorNormSq u) := by
  rw [h2NormSq_eq_trace hA hM hN]
  exact bqoOutput_norm_sq_le_of_gramian hM (reachGramian_eq hA hN)
    (posSemidef_reachGramian hA hN) hu ht

private def qformMatCLM {a b : Type*} [Fintype a] [Fintype b]
    (w₁ : a → ℝ) (w₂ : b → ℝ) : Matrix a b ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ w₁ ⬝ᵥ (M *ᵥ w₂),
     map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add],
     map_smul' := fun c M ↦ by
       simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply] } :
    Matrix a b ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma crossReachTerm_transpose {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (i : ℕ) :
    (crossReachTerm S Shat i)ᵀ = crossReachTerm Shat S i := by
  let tCLM : Matrix n r ℝ →L[ℝ] Matrix r n ℝ :=
    (Matrix.transposeLinearEquiv n r ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hint := integrableOn_crossReachIntegrand hA hAhat i
  have hcomm : ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
        tCLM (reachMap S i t * (reachMap Shat i t)ᵀ) =
      tCLM (crossReachTerm S Shat i) := tCLM.integral_comp_comm hint
  change tCLM (crossReachTerm S Shat i) = crossReachTerm Shat S i
  rw [← hcomm, crossReachTerm_def]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) fun t _ ↦ ?_
  change (reachMap S i t * (reachMap Shat i t)ᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma posSemidef_fromBlocks_crossReachPartialSum {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat) (ℓ : ℕ) :
    (Matrix.fromBlocks (crossReachPartialSum S S ℓ) (crossReachPartialSum S Shat ℓ)
      (crossReachPartialSum Shat S ℓ) (crossReachPartialSum Shat Shat ℓ)).PosSemidef := by
  let P_ℓ : Matrix (n ⊕ r) (n ⊕ r) ℝ :=
    Matrix.fromBlocks (crossReachPartialSum S S ℓ) (crossReachPartialSum S Shat ℓ)
      (crossReachPartialSum Shat S ℓ) (crossReachPartialSum Shat Shat ℓ)
  have hsymm : P_ℓᵀ = P_ℓ := by
    have h11 : (crossReachPartialSum S S ℓ)ᵀ = crossReachPartialSum S S ℓ := by
      simp only [crossReachPartialSum_def, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ crossReachTerm_transpose hA hA i
    have h22 : (crossReachPartialSum Shat Shat ℓ)ᵀ = crossReachPartialSum Shat Shat ℓ := by
      simp only [crossReachPartialSum_def, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ crossReachTerm_transpose hAhat hAhat i
    have h12 : (crossReachPartialSum S Shat ℓ)ᵀ = crossReachPartialSum Shat S ℓ := by
      simp only [crossReachPartialSum_def, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ crossReachTerm_transpose hA hAhat i
    have h21 : (crossReachPartialSum Shat S ℓ)ᵀ = crossReachPartialSum S Shat ℓ := by
      simp only [crossReachPartialSum_def, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ crossReachTerm_transpose hAhat hA i
    rw [Matrix.fromBlocks_transpose, h11, h12, h21, h22]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsymm,
    fun v ↦ ?_⟩
  rw [star_trivial]
  let v₁ : n → ℝ := fun a ↦ v (Sum.inl a)
  let v₂ : r → ℝ := fun b ↦ v (Sum.inr b)
  have hv_split : ∀ (M₁₁ : Matrix n n ℝ) (M₁₂ : Matrix n r ℝ)
      (M₂₁ : Matrix r n ℝ) (M₂₂ : Matrix r r ℝ),
      v ⬝ᵥ (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ v) =
        v₁ ⬝ᵥ (M₁₁ *ᵥ v₁) + v₁ ⬝ᵥ (M₁₂ *ᵥ v₂) +
          v₂ ⬝ᵥ (M₂₁ *ᵥ v₁) + v₂ ⬝ᵥ (M₂₂ *ᵥ v₂) := fun M₁₁ M₁₂ M₂₁ M₂₂ ↦ by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      mul_add, Finset.sum_add_distrib, v₁, v₂]
    ring
  have hP_split : v ⬝ᵥ (P_ℓ *ᵥ v) = ∑ i ∈ Finset.range ℓ,
      (v₁ ⬝ᵥ (crossReachTerm S S i *ᵥ v₁) + v₁ ⬝ᵥ (crossReachTerm S Shat i *ᵥ v₂) +
        v₂ ⬝ᵥ (crossReachTerm Shat S i *ᵥ v₁) + v₂ ⬝ᵥ (crossReachTerm Shat Shat i *ᵥ v₂)) := by
    rw [hv_split]
    simp only [crossReachPartialSum_def, Matrix.sum_mulVec, dotProduct_sum,
      ← Finset.sum_add_distrib]
  rw [hP_split]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hq11 := (qformMatCLM v₁ v₁).integral_comp_comm (integrableOn_crossReachIntegrand hA hA i)
  have hq12 := (qformMatCLM v₁ v₂).integral_comp_comm (integrableOn_crossReachIntegrand hA hAhat i)
  have hq21 := (qformMatCLM v₂ v₁).integral_comp_comm (integrableOn_crossReachIntegrand hAhat hA i)
  have hq22 :=
    (qformMatCLM v₂ v₂).integral_comp_comm (integrableOn_crossReachIntegrand hAhat hAhat i)
  have hi11 := (qformMatCLM v₁ v₁).integrable_comp (integrableOn_crossReachIntegrand hA hA i)
  have hi12 := (qformMatCLM v₁ v₂).integrable_comp (integrableOn_crossReachIntegrand hA hAhat i)
  have hi21 := (qformMatCLM v₂ v₁).integrable_comp (integrableOn_crossReachIntegrand hAhat hA i)
  have hi22 := (qformMatCLM v₂ v₂).integrable_comp (integrableOn_crossReachIntegrand hAhat hAhat i)
  change qformMatCLM v₁ v₁ (crossReachTerm S S i) + qformMatCLM v₁ v₂ (crossReachTerm S Shat i) +
      qformMatCLM v₂ v₁ (crossReachTerm Shat S i) +
      qformMatCLM v₂ v₂ (crossReachTerm Shat Shat i) ≥ 0
  have hsum_int :
      qformMatCLM v₁ v₁ (crossReachTerm S S i) + qformMatCLM v₁ v₂ (crossReachTerm S Shat i) +
          qformMatCLM v₂ v₁ (crossReachTerm Shat S i) +
          qformMatCLM v₂ v₂ (crossReachTerm Shat Shat i) =
        ∫ t in Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)),
          (qformMatCLM v₁ v₁ (reachMap S i t * (reachMap S i t)ᵀ) +
            qformMatCLM v₁ v₂ (reachMap S i t * (reachMap Shat i t)ᵀ) +
            qformMatCLM v₂ v₁ (reachMap Shat i t * (reachMap S i t)ᵀ) +
            qformMatCLM v₂ v₂ (reachMap Shat i t * (reachMap Shat i t)ᵀ)) := by
    let μ := volume.restrict (Set.pi Set.univ (fun _ : Fin (i + 1) ↦ Set.Ici (0 : ℝ)))
    let f1 := fun t ↦ qformMatCLM v₁ v₁ (reachMap S i t * (reachMap S i t)ᵀ)
    let f2 := fun t ↦ qformMatCLM v₁ v₂ (reachMap S i t * (reachMap Shat i t)ᵀ)
    let f3 := fun t ↦ qformMatCLM v₂ v₁ (reachMap Shat i t * (reachMap S i t)ᵀ)
    let f4 := fun t ↦ qformMatCLM v₂ v₂ (reachMap Shat i t * (reachMap Shat i t)ᵀ)
    have h12 : (∫ t, f1 t ∂μ) + (∫ t, f2 t ∂μ) = ∫ t, f1 t + f2 t ∂μ :=
      (MeasureTheory.integral_add hi11 hi12).symm
    have h123 : (∫ t, f1 t + f2 t ∂μ) + (∫ t, f3 t ∂μ) = ∫ t, (f1 t + f2 t) + f3 t ∂μ :=
      (MeasureTheory.integral_add (hi11.add hi12) hi21).symm
    have h1234 : (∫ t, (f1 t + f2 t) + f3 t ∂μ) + (∫ t, f4 t ∂μ) =
        ∫ t, ((f1 t + f2 t) + f3 t) + f4 t ∂μ :=
      (MeasureTheory.integral_add ((hi11.add hi12).add hi21) hi22).symm
    rw [crossReachTerm_def, crossReachTerm_def, crossReachTerm_def, crossReachTerm_def,
      ← hq11, ← hq12, ← hq21, ← hq22]
    exact (congrArg (· + _ + _) h12 |>.trans (congrArg (· + _) h123)).trans h1234
  rw [ge_iff_le, hsum_int]
  refine setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) fun t _ ↦ ?_
  let R := stackRows (reachMap S i t) (reachMap Shat i t)
  have hquad : qformMatCLM v₁ v₁ (reachMap S i t * (reachMap S i t)ᵀ) +
        qformMatCLM v₁ v₂ (reachMap S i t * (reachMap Shat i t)ᵀ) +
        qformMatCLM v₂ v₁ (reachMap Shat i t * (reachMap S i t)ᵀ) +
        qformMatCLM v₂ v₂ (reachMap Shat i t * (reachMap Shat i t)ᵀ) =
      (Rᵀ *ᵥ v) ⬝ᵥ (Rᵀ *ᵥ v) := by
    have hRR : R * Rᵀ = Matrix.fromBlocks
        (reachMap S i t * (reachMap S i t)ᵀ) (reachMap S i t * (reachMap Shat i t)ᵀ)
        (reachMap Shat i t * (reachMap S i t)ᵀ) (reachMap Shat i t * (reachMap Shat i t)ᵀ) :=
      stackRows_mul_transpose _ _ _ _
    have hvR : v ⬝ᵥ ((R * Rᵀ) *ᵥ v) = (Rᵀ *ᵥ v) ⬝ᵥ (Rᵀ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [← hvR, hRR, hv_split]; rfl
  rw [hquad]
  exact Finset.sum_nonneg fun c _ ↦ mul_self_nonneg _

private lemma posSemidef_fromBlocks_reachGramian_err {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    (Matrix.fromBlocks (reachGramian S) (crossReachGramian S Shat)
      (crossReachGramian S Shat)ᵀ (reachGramian Shat)).PosSemidef := by
  let P_e := Matrix.fromBlocks (reachGramian S) (crossReachGramian S Shat)
    (crossReachGramian S Shat)ᵀ (reachGramian Shat)
  let P_ℓ : ℕ → Matrix (n ⊕ r) (n ⊕ r) ℝ := fun ℓ ↦
    Matrix.fromBlocks (crossReachPartialSum S S ℓ) (crossReachPartialSum S Shat ℓ)
      (crossReachPartialSum Shat S ℓ) (crossReachPartialSum Shat Shat ℓ)
  have hPℓ_psd : ∀ ℓ : ℕ, (P_ℓ ℓ).PosSemidef := fun ℓ ↦
    posSemidef_fromBlocks_crossReachPartialSum hA hAhat ℓ
  have h11 : Tendsto (crossReachPartialSum S S) atTop (𝓝 (reachGramian S)) := by
    simpa [crossReachGramian_self] using tendsto_crossReachPartialSum hA hA hN hN
  have h12 : Tendsto (crossReachPartialSum S Shat) atTop (𝓝 (crossReachGramian S Shat)) :=
    tendsto_crossReachPartialSum hA hAhat hN hNhat
  have h21 : Tendsto (crossReachPartialSum Shat S) atTop (𝓝 (crossReachGramian S Shat)ᵀ) := by
    have ht := (continuous_id.matrix_transpose.tendsto _).comp
      (tendsto_crossReachPartialSum hA hAhat hN hNhat)
    refine ht.congr fun ℓ ↦ ?_
    simp only [Function.comp_apply, crossReachPartialSum_def]
    change (∑ i ∈ Finset.range ℓ, crossReachTerm S Shat i)ᵀ = _
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ crossReachTerm_transpose hA hAhat i
  have h22 : Tendsto (crossReachPartialSum Shat Shat) atTop (𝓝 (reachGramian Shat)) := by
    simpa [crossReachGramian_self] using tendsto_crossReachPartialSum hAhat hAhat hNhat hNhat
  have hlim : Tendsto P_ℓ atTop (𝓝 P_e) := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    cases a with
    | inl i =>
      cases b with
      | inl j => exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h11 i) j
      | inr j => exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h12 i) j
    | inr i =>
      cases b with
      | inl j => exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h21 i) j
      | inr j => exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h22 i) j
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext a b
    rw [Matrix.conjTranspose_apply, star_trivial]
    have hab := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim b) a
    have hba := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim a) b
    have heq : ∀ ℓ : ℕ, P_ℓ ℓ b a = P_ℓ ℓ a b := fun ℓ ↦ by
      have hs : (P_ℓ ℓ)ᵀ = P_ℓ ℓ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hPℓ_psd ℓ).isHermitian.eq
      simpa [Matrix.transpose_apply] using congrFun (congrFun hs a) b
    exact tendsto_nhds_unique hab (hba.congr fun ℓ ↦ (heq ℓ).symm)
  · rw [star_trivial]
    have hq : Continuous fun M : Matrix (n ⊕ r) (n ⊕ r) ℝ ↦ v ⬝ᵥ (M *ᵥ v) :=
      Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const)
    exact ge_of_tendsto (hq.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun ℓ ↦ by simpa using (hPℓ_psd ℓ).dotProduct_mulVec_nonneg v)

/-- Corollary `\label{cor:yerr_est}`: for full and reduced BQO systems `S` and `Ŝ` with zero
initial states,
`‖y(t) - ŷ(t)‖₂² ≤ ‖S - Ŝ‖_{ℋ₂}² ·
(exp(‖u_e⁰‖_{L²}²) ‖u‖_{L²}² + exp(2 ‖u_e⁰‖_{L²}²) ‖u ⊗ u‖_{L²}²)`
for all `t ≥ 0`. -/
theorem bqoOutput_err_norm_sq_le_h2NormSq {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j : p, (S.M j).IsSymm) (hMhat : ∀ j : p, (Shat.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2)
    {u : ℝ → m → ℝ} (hu : IsL2Input u) {t : ℝ} (ht : 0 ≤ t) :
    vecNormSq (bqoOutput S u t - bqoOutput Shat u t) ≤
      h2NormSq (S.err Shat) *
        (Real.exp (l2InputNormSq (zeroInactiveInput (S.err Shat) u)) * l2InputNormSq u +
          Real.exp (2 * l2InputNormSq (zeroInactiveInput (S.err Shat) u)) *
            l2TensorNormSq u) := by
  classical
  let P_e := Matrix.fromBlocks (reachGramian S) (crossReachGramian S Shat)
    (crossReachGramian S Shat)ᵀ (reachGramian Shat)
  have hPe_eq : (S.err Shat).A * P_e + P_e * (S.err Shat).Aᵀ +
      ∑ k : m, (S.err Shat).N k * P_e * ((S.err Shat).N k)ᵀ +
      (S.err Shat).B * (S.err Shat).Bᵀ = 0 := by
    have hP := reachGramian_eq hA hN
    have hPhat := reachGramian_eq hAhat hNhat
    have hX := crossReachGramian_eq hA hAhat hN hNhat
    have hXT : Shat.A * (crossReachGramian S Shat)ᵀ + (crossReachGramian S Shat)ᵀ * S.Aᵀ +
        ∑ k : m, Shat.N k * (crossReachGramian S Shat)ᵀ * (S.N k)ᵀ + Shat.B * S.Bᵀ = 0 := by
      have ht_tr := congrArg Matrix.transpose hX
      rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht_tr
      have hsum : (∑ k : m, (S.N k * crossReachGramian S Shat * (Shat.N k)ᵀ)ᵀ) =
          ∑ k : m, Shat.N k * (crossReachGramian S Shat)ᵀ * (S.N k)ᵀ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      rw [hsum] at ht_tr
      calc Shat.A * (crossReachGramian S Shat)ᵀ + (crossReachGramian S Shat)ᵀ * S.Aᵀ +
            ∑ k : m, Shat.N k * (crossReachGramian S Shat)ᵀ * (S.N k)ᵀ + Shat.B * S.Bᵀ
          = (crossReachGramian S Shat)ᵀ * S.Aᵀ + Shat.A * (crossReachGramian S Shat)ᵀ +
              ∑ k : m, Shat.N k * (crossReachGramian S Shat)ᵀ * (S.N k)ᵀ + Shat.B * S.Bᵀ := by
              abel
        _ = 0 := ht_tr
    have hA_blk : (S.err Shat).A * P_e + P_e * (S.err Shat).Aᵀ =
        Matrix.fromBlocks (S.A * reachGramian S + reachGramian S * S.Aᵀ)
          (S.A * crossReachGramian S Shat + crossReachGramian S Shat * Shat.Aᵀ)
          (Shat.A * (crossReachGramian S Shat)ᵀ + (crossReachGramian S Shat)ᵀ * S.Aᵀ)
          (Shat.A * reachGramian Shat + reachGramian Shat * Shat.Aᵀ) := by
      simp only [BqoRealization.err_A, P_e, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.fromBlocks_add]
    have hN_blk_k : ∀ k : m, (S.err Shat).N k * P_e * ((S.err Shat).N k)ᵀ =
        Matrix.fromBlocks (S.N k * reachGramian S * (S.N k)ᵀ)
          (S.N k * crossReachGramian S Shat * (Shat.N k)ᵀ)
          (Shat.N k * (crossReachGramian S Shat)ᵀ * (S.N k)ᵀ)
          (Shat.N k * reachGramian Shat * (Shat.N k)ᵀ) := fun k ↦ by
      simp only [BqoRealization.err_N, P_e, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hNsum : (∑ k : m, (S.err Shat).N k * P_e * ((S.err Shat).N k)ᵀ) =
        Matrix.fromBlocks (∑ k : m, S.N k * reachGramian S * (S.N k)ᵀ)
          (∑ k : m, S.N k * crossReachGramian S Shat * (Shat.N k)ᵀ)
          (∑ k : m, Shat.N k * (crossReachGramian S Shat)ᵀ * (S.N k)ᵀ)
          (∑ k : m, Shat.N k * reachGramian Shat * (Shat.N k)ᵀ) := by
      simp_rw [hN_blk_k]
      ext a b
      cases a <;> cases b <;> simp [Matrix.sum_apply]
    have hB_blk : (S.err Shat).B * (S.err Shat).Bᵀ =
        Matrix.fromBlocks (S.B * S.Bᵀ) (S.B * Shat.Bᵀ) (Shat.B * S.Bᵀ) (Shat.B * Shat.Bᵀ) := by
      rw [BqoRealization.err_B, stackRows_mul_transpose]
    rw [hA_blk, hNsum, hB_blk, Matrix.fromBlocks_add, Matrix.fromBlocks_add, hP, hX, hXT, hPhat]
    ext a b
    cases a <;> cases b <;> rfl
  have hPe_psd : P_e.PosSemidef := posSemidef_fromBlocks_reachGramian_err hA hAhat hN hNhat
  have hPe_eq_gram : P_e = reachGramian (S.err Shat) :=
    (reachGramian_err hA hAhat hN hNhat).symm
  rw [← bqoOutput_err S Shat ht (hu.integrableOn_Icc le_rfl),
    h2NormSq_err_eq_reachGramian_err hA hAhat hM hMhat hN hNhat, ← hPe_eq_gram]
  exact bqoOutput_norm_sq_le_of_gramian (BqoRealization.isSymm_err_M hM hMhat) hPe_eq hPe_psd hu ht

end OutputBounds

end Papers.arxiv_2607_19507
