module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.SOFStabilization
public import Papers.arxiv_2605_16631.WitnessFubini

/-!
# Intended-Domain Feasibility Witness for Lemma 8, Theorem 11, and Corollary 12

Explicit analytical non-vacuity witness on an unstable scalar delayed system ($K = m = n_u =
n_y = 1$, $\tau_1 = 1$, $A = [1]$, $A_1 = [1/5]$, $B = [1]$, $C = [1]$, $C_1 = [1/10]$)
certifying that all hypotheses of Lemma 8 (`pie_state_feedback_stabilization_lpi` /
`state_feedback_stabilization_lpi`), Theorem 11 (`sof_pie_stabilization`), and Corollary 12
(`dde_sof_stabilization`) hold jointly with nontrivial distributed kernels ($Q_1 \neq 0$,
primal weight $R_0(s) = 4 + 3s$, dual weight $R_0(s) = 1 - 3s$) and stabilizing gain
$L = F^{-1} Z = [-4]$ at decay rate $\alpha = 1/4$.

## Main declarations

- `Papers.arxiv_2605_16631.witness_sof_pie_stabilization`: joint verification of Theorem 11
  on a genuine infinite-dimensional delayed PIE.
- `Papers.arxiv_2605_16631.witness_dde_sof_stabilization`: joint verification of Corollary 12
  on the underlying delayed DDE with explicit exponential decay bound.
- `Papers.arxiv_2605_16631.witness_lemma8_delayed`: joint verification of Lemma 8
  (`pie_state_feedback_stabilization_lpi`) on the genuine infinite-dimensional delayed PIE
  system $\{\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C}\}$.

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: `\label{stage1}` (Lemma 8), `\label{stage2}` (Theorem 11),
  and Section 5.3 Corollary (Corollary 12).
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial

public section

/-- State matrix $A = [1]$ for the analytical feasibility witness. -/
@[expose] noncomputable def witnessA : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]

/-- Delay matrix $A_1 = [1/5]$ for the analytical feasibility witness. -/
@[expose] noncomputable def witnessAᵢ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
  ![!![(1 : ℝ) / 5]]

/-- Input matrix $B = [1]$ for the analytical feasibility witness. -/
@[expose] noncomputable def witnessB : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]

/-- Output matrix $C = [1]$ for the analytical feasibility witness. -/
@[expose] noncomputable def witnessC : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]

/-- Delayed output matrix $C_1 = [1/10]$ for the analytical feasibility witness. -/
@[expose] noncomputable def witnessCᵢ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
  ![!![(1 : ℝ) / 10]]

/-- Delay $\tau_1 = 1$ for the analytical feasibility witness. -/
@[expose] noncomputable def witnessτ : Fin 1 → ℝ := ![1]

/-- First-stage state-feedback 4-PI parameters for $u(t) = -\frac{7}{2} x(t)
+ \frac{1}{2} \int_{-1}^0 \dot{x}(t + \theta)\,d\theta$. -/
@[expose] noncomputable def witnessKParams : FourPIParams 1 0 1 (1 * 1) where
  P := !![-(7 / 2 : ℝ)]
  Q₁ := fun _ _ => Polynomial.C ((1 : ℝ) / 2)
  Q₂ := 0
  R₀ := 0
  R₁ := 0
  R₂ := 0

/-- State-feedback bounded linear operator $\mathcal{K}$ for the analytical witness. -/
@[expose] noncomputable def witnessK : RL2 1 (1 * 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (rl2ZeroEquiv 1).symm.toLinearIsometry.toContinuousLinearMap.comp witnessKParams.toCLM

/-- Lyapunov 4-PI parameters with $P = [2]$ and weight $R_0(s) = 4 + 3s$. -/
@[expose] noncomputable def witnessPParams : FourPIParams 1 (1 * 1) 1 (1 * 1) where
  P := !![(2 : ℝ)]
  Q₁ := 0
  Q₂ := 0
  R₀ := fun _ _ => Polynomial.C 4 + (3 : ℝ) • Polynomial.X
  R₁ := 0
  R₂ := 0

/-- Self-adjoint coercive 4-PI Lyapunov operator $\mathcal{P}$ for the analytical witness. -/
@[expose] noncomputable def witnessP : RL2 1 (1 * 1) →L[ℝ] RL2 1 (1 * 1) :=
  witnessPParams.toCLM

/-- Matrix $F = [1]$ for the analytical SOF witness. -/
@[expose] noncomputable def witnessF : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]

/-- Matrix $Z = [-4]$ for the analytical SOF witness ($L = F^{-1} Z = [-4]$). -/
@[expose] noncomputable def witnessZ : Matrix (Fin 1) (Fin 1) ℝ := !![(-4 : ℝ)]

/-- Verification that `witnessK` lies in the 4-PI operator class. -/
theorem witnessK_isFourPI :
    IsFourPI ((rl2ZeroEquiv 1).toLinearIsometry.toContinuousLinearMap.comp witnessK) := by
  refine ⟨witnessKParams, ?_⟩
  ext v
  simp only [witnessK, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]

/-- Verification that `witnessP` lies in the 4-PI operator class. -/
theorem witnessP_isFourPI : IsFourPI witnessP := ⟨witnessPParams, rfl⟩

end

private lemma witnessP_fst (v : RL2 1 (1 * 1)) :
    ((witnessP v).ofLp.1).ofLp 0 = 2 * v.ofLp.1.ofLp 0 := by
  rw [witnessP, FourPIParams.toCLM_apply_fst]
  simp [witnessPParams]

private lemma sum_fin11 (f : Fin (1 * 1) → ℝ) : ∑ j : Fin (1 * 1), f j = f 0 :=
  Finset.sum_eq_single 0 (fun j _ hj => by fin_cases j; exact absurd rfl hj)
    (fun h => absurd (Finset.mem_univ 0) h)

private lemma witnessP_snd_ae (v : RL2 1 (1 * 1)) :
    ∀ᵐ s ∂unitMeasure,
      (((witnessP v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 =
        (4 + 3 * s) * ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 := by
  filter_upwards [FourPIParams.toCLM_apply_snd_ae witnessPParams v] with s hs
  change (((witnessPParams.toCLM v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 = _
  rw [hs]
  simp only [witnessPParams, Pi.zero_apply, Polynomial.eval_zero, zero_mul,
    Finset.sum_const_zero, zero_add, evalPoly2_zero, MeasureTheory.integral_zero, add_zero,
    sum_fin11, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_smul, Polynomial.eval_X,
    smul_eq_mul]

private lemma memLp_bot0 (v : RL2 1 (1 * 1)) :
    MemLp (fun s => ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0) 2 unitMeasure := by
  have hv := Lp.memLp v.ofLp.2
  have hcoord : Continuous (fun w : EuclideanSpace ℝ (Fin (1 * 1)) => w.ofLp 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin (1 * 1)) ℝ).continuous
  refine hv.norm.mono' (hcoord.comp_aestronglyMeasurable hv.aestronglyMeasurable) ?_
  filter_upwards with s
  simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s) 0

private lemma witnessP_inner_eq (u v : RL2 1 (1 * 1)) :
    ⟪u, witnessP v⟫_ℝ =
      2 * u.ofLp.1.ofLp 0 * v.ofLp.1.ofLp 0 +
        ∫ s, (4 + 3 * s) *
          (((u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 *
            ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0) ∂unitMeasure := by
  rw [inner_rl2_eq]
  have h1 : ⟪u.ofLp.1, (witnessP v).ofLp.1⟫_ℝ = 2 * u.ofLp.1.ofLp 0 * v.ofLp.1.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, witnessP_fst]
    ring
  have h2 : ⟪u.ofLp.2, (witnessP v).ofLp.2⟫_ℝ =
      ∫ s, (4 + 3 * s) *
        (((u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 *
          ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0) ∂unitMeasure := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [witnessP_snd_ae v] with s hs
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hs]
    ring
  rw [h1, h2]

public section

/-- Self-adjointness $\mathcal{P}^* = \mathcal{P}$ of `witnessP`. -/
theorem witnessP_sa : witnessP.adjoint = witnessP := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [witnessP_inner_eq u v, real_inner_comm, witnessP_inner_eq v u]
  congr 1
  · ring
  · refine integral_congr_ae (ae_of_all _ fun s => by ring)

/-- Coercivity $\mathcal{P} \succcurlyeq I$ ($\delta = 1$) of `witnessP`. -/
theorem witnessP_coerc : OpCoercive witnessP 1 := by
  intro v
  rw [one_mul, ← real_inner_self_eq_norm_sq, witnessP_inner_eq v v]
  let g : ℝ → ℝ := fun s => ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0
  have hg2 : MemLp g 2 unitMeasure := memLp_bot0 v
  have hg_sq : Integrable (fun s => g s ^ 2) unitMeasure := by
    simpa only [sq, Pi.mul_def] using hg2.integrable_mul hg2
  have h43_sq : Integrable (fun s => (4 + 3 * s) * (g s * g s)) unitMeasure := by
    refine (hg_sq.norm.const_mul 4).mono' ?_ ?_
    · exact (continuous_const.add (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        (by simpa only [sq] using hg_sq.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, ← sq]
      have habs : |4 + 3 * s| ≤ 4 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      exact mul_le_mul habs (by simp [Real.norm_eq_abs]) (abs_nonneg _) (by norm_num)
  have hbot_le : ‖v.ofLp.2‖ ^ 2 ≤ ∫ s, (4 + 3 * s) * (g s * g s) ∂unitMeasure := by
    have hnorm : ‖v.ofLp.2‖ ^ 2 = ∫ s, g s ^ 2 ∂unitMeasure := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, ← sq]
    rw [hnorm]
    refine integral_mono_ae hg_sq h43_sq ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h1 : 1 ≤ 4 + 3 * s := by linarith [hs.1]
    rw [← sq]
    exact le_mul_of_one_le_left (sq_nonneg _) h1
  have hfst_le : ‖v.ofLp.1‖ ^ 2 ≤ 2 * v.ofLp.1.ofLp 0 * v.ofLp.1.ofLp 0 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v.ofLp.1.ofLp 0)]
  rw [inner_rl2_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact add_le_add hfst_le hbot_le

end

private lemma witness_pieT_fst (x : RL2 1 (1 * 1)) :
    (pieT 1 1 x).ofLp.1.ofLp 0 = x.ofLp.1.ofLp 0 := by
  rw [pieT_def, FourPIParams.toCLM_apply_fst, pieTParams_def]
  simp

private lemma witness_pieT_snd_ae (x : RL2 1 (1 * 1)) :
    let x₀ : ℝ := x.ofLp.1.ofLp 0
    let g : ℝ → ℝ := fun θ => ((x.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0
    ∀ᵐ s ∂unitMeasure,
      (((pieT 1 1 x).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 =
        x₀ - ∫ θ in Set.Ioc s 0, g θ := by
  intro x₀ g
  filter_upwards [FourPIParams.toCLM_apply_snd_ae (pieTParams 1 1) x] with s hs
  change ((((pieTParams 1 1).toCLM x).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 = _
  rw [hs, pieTParams_def]
  simp only [Fin.sum_univ_one, Fin.fin_one_eq_zero, ↓reduceIte, Polynomial.eval_one, one_mul,
    Pi.zero_apply, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero, add_zero,
    evalPoly2_zero, MeasureTheory.integral_zero, sum_fin11]
  have heval : ∀ θ : ℝ,
      evalPoly2 (-1 : Polynomial (Polynomial ℝ)) s θ = (-1 : ℝ) := fun θ => by
    change ((-1 : Polynomial (Polynomial ℝ)).eval (Polynomial.C s)).eval θ = -1
    simp
  simp_rw [heval, neg_one_mul, integral_neg]
  dsimp only [x₀, g]
  ring

private lemma witness_pieA_fst (x : RL2 1 (1 * 1)) :
    let x₀ : ℝ := x.ofLp.1.ofLp 0
    let g : ℝ → ℝ := fun θ => ((x.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0
    let w : ℝ := x₀ - ∫ θ, g θ ∂unitMeasure
    (pieA witnessA witnessAᵢ witnessτ x).ofLp.1.ofLp 0 = x₀ + (1 / 5 : ℝ) * w := by
  intro x₀ g w
  rw [pieA_def, FourPIParams.toCLM_apply_fst, pieAParams_def]
  simp only [Fin.sum_univ_one, Fin.fin_one_eq_zero, Matrix.add_apply, witnessA, witnessAᵢ,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Polynomial.eval_C,
    integral_const_mul, sum_fin11]
  dsimp only [w, x₀, g]
  ring

private lemma witness_pieA_snd_ae (x : RL2 1 (1 * 1)) :
    let g : ℝ → ℝ := fun θ => ((x.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0
    ∀ᵐ s ∂unitMeasure,
      (((pieA witnessA witnessAᵢ witnessτ x).ofLp.2 :
        ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 = g s := by
  intro g
  filter_upwards [FourPIParams.toCLM_apply_snd_ae
    (pieAParams witnessA witnessAᵢ witnessτ) x] with s hs
  change ((((pieAParams witnessA witnessAᵢ witnessτ).toCLM x).ofLp.2 :
      ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 = g s
  rw [hs, pieAParams_def]
  simp only [Pi.zero_apply, Polynomial.eval_zero, zero_mul, zero_add, Finset.sum_const_zero,
    ↓reduceIte, Polynomial.eval_C, witnessτ, evalPoly2_zero, MeasureTheory.integral_zero,
    add_zero, sum_fin11]
  simp [Fin.fin_one_eq_zero]
  rfl

private lemma witness_pieB_fst (u : EuclideanSpace ℝ (Fin 1)) :
    (pieB 1 witnessB u).ofLp.1.ofLp 0 = u.ofLp 0 := by
  rw [pieB_def, ContinuousLinearMap.comp_apply, FourPIParams.toCLM_apply_fst, pieBParams_def]
  simp [witnessB]
  rfl

private lemma witness_pieB_snd_ae (u : EuclideanSpace ℝ (Fin 1)) :
    ∀ᵐ s ∂unitMeasure,
      (((pieB 1 witnessB u).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 = 0 := by
  filter_upwards [FourPIParams.toCLM_apply_snd_ae
    (pieBParams 1 witnessB) (rl2ZeroEquiv 1 u)] with s hs
  change ((((pieBParams 1 witnessB).toCLM (rl2ZeroEquiv 1 u)).ofLp.2 :
      ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 = 0
  rw [hs, pieBParams_def]
  simp

private lemma witness_pieC_val (x : RL2 1 (1 * 1)) :
    let x₀ : ℝ := x.ofLp.1.ofLp 0
    let g : ℝ → ℝ := fun θ => ((x.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0
    let w : ℝ := x₀ - ∫ θ, g θ ∂unitMeasure
    (pieC witnessC witnessCᵢ x).ofLp 0 = x₀ + (1 / 10 : ℝ) * w := by
  intro x₀ g w
  rw [pieC_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, rl2ZeroEquiv_symm_apply,
    FourPIParams.toCLM_apply_fst, pieCParams_def]
  simp only [Fin.sum_univ_one, Fin.fin_one_eq_zero, Matrix.add_apply,
    witnessC, witnessCᵢ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Polynomial.eval_C, integral_const_mul, sum_fin11]
  dsimp only [w, x₀, g]
  ring

private lemma witnessK_val (x : RL2 1 (1 * 1)) :
    let x₀ : ℝ := x.ofLp.1.ofLp 0
    let g : ℝ → ℝ := fun θ => ((x.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0
    let w : ℝ := x₀ - ∫ θ, g θ ∂unitMeasure
    (witnessK x).ofLp 0 = -3 * x₀ - (1 / 2 : ℝ) * w := by
  intro x₀ g w
  rw [witnessK, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, rl2ZeroEquiv_symm_apply,
    FourPIParams.toCLM_apply_fst]
  simp only [witnessKParams, Fin.sum_univ_one, Fin.fin_one_eq_zero, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Polynomial.eval_C, integral_const_mul,
    sum_fin11]
  dsimp only [w, x₀, g]
  ring

private lemma mat1_apply (M : Matrix (Fin 1) (Fin 1) ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ((Matrix.toEuclideanLin M).toContinuousLinearMap v).ofLp 0 = M 0 0 * v.ofLp 0 := by
  change (∑ j : Fin 1, M 0 j * v.ofLp j) = M 0 0 * v.ofLp 0
  rw [Fin.sum_univ_one]

private lemma witness_quad_algebra (u₀ x₀ w J₁ J₂ J₃ : ℝ)
    (hibp : 2 * J₁ + (1 / 2 : ℝ) * J₂ = 4 * x₀ ^ 2 - w ^ 2 + J₃) :
    2 * (-(1 / 2 : ℝ) * u₀ ^ 2 + u₀ * (x₀ + (1 / 10 : ℝ) * w) +
        (-(7 / 2 : ℝ) * x₀ ^ 2 - (3 / 5 : ℝ) * x₀ * w + J₁ + (1 / 4 : ℝ) * J₂)) =
      -(u₀ - x₀ - (1 / 10 : ℝ) * w) ^ 2 - (x₀ + (1 / 2 : ℝ) * w) ^ 2 - x₀ ^ 2 -
        (74 / 100 : ℝ) * w ^ 2 + J₃ := by
  linear_combination hibp

private lemma witness_quad_nonpos (u₀ x₀ w J₃ : ℝ) (hJ₃ : J₃ ≤ 0) :
    -(u₀ - x₀ - (1 / 10 : ℝ) * w) ^ 2 - (x₀ + (1 / 2 : ℝ) * w) ^ 2 - x₀ ^ 2 -
      (74 / 100 : ℝ) * w ^ 2 + J₃ ≤ 0 := by
  nlinarith [sq_nonneg (u₀ - x₀ - (1 / 10 : ℝ) * w), sq_nonneg (x₀ + (1 / 2 : ℝ) * w),
    sq_nonneg x₀, sq_nonneg w]

public section

/-- Nonpositivity $\Phi + \Phi^* \preccurlyeq 0$ of the SOF block operator for the analytical
witness at decay rate $\alpha = 1/4$, $\delta = 1$, $\epsilon = 1$, $F = [1]$, $Z = [-4]$. -/
theorem witness_phi_nonpos :
    OpNonpos (sofBlockPhi (pieT 1 1) (pieA witnessA witnessAᵢ witnessτ) (pieB 1 witnessB)
        (pieC witnessC witnessCᵢ) witnessK witnessP witnessF witnessZ (1 / 4 : ℝ) 1 +
      (sofBlockPhi (pieT 1 1) (pieA witnessA witnessAᵢ witnessτ) (pieB 1 witnessB)
        (pieC witnessC witnessCᵢ) witnessK witnessP witnessF witnessZ (1 / 4 : ℝ) 1).adjoint) := by
  intro z
  set Phi := sofBlockPhi (pieT 1 1) (pieA witnessA witnessAᵢ witnessτ) (pieB 1 witnessB)
    (pieC witnessC witnessCᵢ) witnessK witnessP witnessF witnessZ (1 / 4 : ℝ) 1
  rw [add_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right Phi, real_inner_comm z (Phi z), ← two_mul]
  suffices hnonpos : 2 * ⟪z, Phi z⟫_ℝ ≤ 0 from hnonpos
  let u₀_vec : EuclideanSpace ℝ (Fin 1) := z.ofLp.1
  let u₀ : ℝ := u₀_vec.ofLp 0
  let x : RL2 1 (1 * 1) := z.ofLp.2
  let x₀ : ℝ := x.ofLp.1.ofLp 0
  let g : ℝ → ℝ := fun θ => ((x.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0
  let I₀ : ℝ := ∫ θ, g θ ∂unitMeasure
  let w : ℝ := x₀ - I₀
  let φ : ℝ → ℝ := fun s => x₀ - ∫ θ in Set.Ioc s 0, g θ
  have hg2 : MemLp g 2 unitMeasure := memLp_bot0 x
  have hg : Integrable g unitMeasure := hg2.integrable one_le_two
  have hφ2 : MemLp φ 2 unitMeasure := (memLp_const x₀).sub (memLp_unit_Ioc_tail hg)
  have hφ_sq : Integrable (fun s => φ s ^ 2) unitMeasure := by
    simpa only [sq, Pi.mul_def] using hφ2.integrable_mul hφ2
  have h43φ_sq : Integrable (fun s => (4 + 3 * s) * φ s ^ 2) unitMeasure := by
    refine (hφ_sq.norm.const_mul 4).mono' ?_ ?_
    · exact (continuous_const.add (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hφ_sq.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      have habs : |4 + 3 * s| ≤ 4 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      exact mul_le_mul habs le_rfl (abs_nonneg _) (by norm_num)
  have hφ43_mem : MemLp (fun s => φ s * (4 + 3 * s)) 2 unitMeasure := by
    refine (hφ2.norm.const_mul 4).mono' ?_ ?_
    · exact hφ2.aestronglyMeasurable.mul
        (continuous_const.add (continuous_const.mul continuous_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      have habs : |4 + 3 * s| ≤ 4 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      rw [mul_comm 4 ‖φ s‖]
      exact mul_le_mul le_rfl (by simpa [Real.norm_eq_abs] using habs) (abs_nonneg _)
        (norm_nonneg _)
  have hφ43g : Integrable (fun s => φ s * (4 + 3 * s) * g s) unitMeasure := by
    simpa only [Pi.mul_def] using hφ43_mem.integrable_mul hg2
  have h_sub_sq : Integrable (fun s => (-1 + (3 / 2 : ℝ) * s) * φ s ^ 2) unitMeasure := by
    refine (hφ_sq.norm.const_mul (5 / 2 : ℝ)).mono' ?_ ?_
    · exact (continuous_const.add (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hφ_sq.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      have habs : |-1 + (3 / 2 : ℝ) * s| ≤ (5 / 2 : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      exact mul_le_mul habs le_rfl (abs_nonneg _) (by norm_num)
  have htop_inner :
      ⟪u₀_vec, (-(Matrix.toEuclideanLin witnessF).toContinuousLinearMap u₀_vec +
        ((1 : ℝ) / 2) • u₀_vec) +
        ((pieB 1 witnessB).adjoint (witnessP (pieT 1 1 x)) +
          (Matrix.toEuclideanLin witnessZ).toContinuousLinearMap (pieC witnessC witnessCᵢ x) -
          (Matrix.toEuclideanLin witnessF).toContinuousLinearMap (witnessK x))⟫_ℝ =
      -(1 / 2 : ℝ) * u₀ ^ 2 + u₀ * (x₀ + (1 / 10 : ℝ) * w) := by
    have hBu : ⟪u₀_vec, (pieB 1 witnessB).adjoint (witnessP (pieT 1 1 x))⟫_ℝ =
        2 * u₀ * x₀ := by
      rw [ContinuousLinearMap.adjoint_inner_right (pieB 1 witnessB), inner_rl2_eq]
      have h1 : ⟪(pieB 1 witnessB u₀_vec).ofLp.1, (witnessP (pieT 1 1 x)).ofLp.1⟫_ℝ =
          2 * u₀ * x₀ := by
        rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
          witness_pieB_fst, witnessP_fst, witness_pieT_fst]
        ring
      have h2 : ⟪(pieB 1 witnessB u₀_vec).ofLp.2, (witnessP (pieT 1 1 x)).ofLp.2⟫_ℝ = 0 := by
        rw [MeasureTheory.L2.inner_def]
        have hae : (fun s => ⟪((pieB 1 witnessB u₀_vec).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s,
            ((witnessP (pieT 1 1 x)).ofLp.2 :
              ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s⟫_ℝ) =ᵐ[unitMeasure] fun _ => (0 : ℝ) := by
          filter_upwards [witness_pieB_snd_ae u₀_vec] with s hs
          rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hs, mul_zero]
        rw [integral_congr_ae hae, integral_zero]
      rw [h1, h2, add_zero]
    have hFu : ⟪u₀_vec, -(Matrix.toEuclideanLin witnessF).toContinuousLinearMap u₀_vec +
        ((1 : ℝ) / 2) • u₀_vec⟫_ℝ = -(1 / 2 : ℝ) * u₀ ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
        PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mat1_apply]
      simp only [witnessF, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, one_mul]
      dsimp only [u₀]
      ring
    have hZC : ⟪u₀_vec,
        (Matrix.toEuclideanLin witnessZ).toContinuousLinearMap (pieC witnessC witnessCᵢ x)⟫_ℝ =
        u₀ * (-4 * (x₀ + (1 / 10 : ℝ) * w)) := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mat1_apply,
        witness_pieC_val]
      simp only [witnessZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      dsimp only [u₀, w, x₀, g]
      ring
    have hFK : ⟪u₀_vec,
        (Matrix.toEuclideanLin witnessF).toContinuousLinearMap (witnessK x)⟫_ℝ =
        u₀ * (-3 * x₀ - (1 / 2 : ℝ) * w) := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mat1_apply,
        witnessK_val]
      simp only [witnessF, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, one_mul]
      dsimp only [u₀, w, x₀, g]
      ring
    rw [inner_add_right, hFu, inner_sub_right, inner_add_right, hBu, hZC, hFK]
    ring
  have hbot_inner :
      ⟪x, (pieT 1 1).adjoint (witnessP ((pieA witnessA witnessAᵢ witnessτ +
        (pieB 1 witnessB).comp witnessK + (1 / 4 : ℝ) • pieT 1 1) x))⟫_ℝ =
      -(7 / 2 : ℝ) * x₀ ^ 2 - (3 / 5 : ℝ) * x₀ * w +
        ∫ s, φ s * (4 + 3 * s) * g s ∂unitMeasure +
        (1 / 4 : ℝ) * ∫ s, (4 + 3 * s) * φ s ^ 2 ∂unitMeasure := by
    rw [ContinuousLinearMap.adjoint_inner_right (pieT 1 1), inner_rl2_eq]
    let y : RL2 1 (1 * 1) :=
      (pieA witnessA witnessAᵢ witnessτ + (pieB 1 witnessB).comp witnessK +
        (1 / 4 : ℝ) • pieT 1 1) x
    have hy1 : y.ofLp.1.ofLp 0 = -(7 / 4 : ℝ) * x₀ - (3 / 10 : ℝ) * w := by
      have hadd : y.ofLp.1.ofLp 0 =
          (pieA witnessA witnessAᵢ witnessτ x).ofLp.1.ofLp 0 +
          (pieB 1 witnessB (witnessK x)).ofLp.1.ofLp 0 +
          (1 / 4 : ℝ) * (pieT 1 1 x).ofLp.1.ofLp 0 := rfl
      rw [hadd, witness_pieA_fst, witness_pieB_fst, witnessK_val, witness_pieT_fst]
      dsimp only [w, x₀, g]
      ring
    have hy2 : ∀ᵐ s ∂unitMeasure,
        ((y.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 =
          g s + (1 / 4 : ℝ) * φ s := by
      let fA : L2Vec (1 * 1) := (pieA witnessA witnessAᵢ witnessτ x).ofLp.2
      let fB : L2Vec (1 * 1) := (pieB 1 witnessB (witnessK x)).ofLp.2
      let fT : L2Vec (1 * 1) := (pieT 1 1 x).ofLp.2
      have hadd1 := Lp.coeFn_add fA fB
      have hadd2 := Lp.coeFn_add (fA + fB) ((1 / 4 : ℝ) • fT)
      have hsm := Lp.coeFn_smul (1 / 4 : ℝ) fT
      filter_upwards [hadd1, hadd2, hsm, witness_pieA_snd_ae x,
        witness_pieB_snd_ae (witnessK x), witness_pieT_snd_ae x] with s h1 h2 h3 ha hb ht
      have hy_eq : (y.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s =
          (fA : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s +
          (fB : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s +
          (1 / 4 : ℝ) • (fT : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s := by
        change ((fA + fB + (1 / 4 : ℝ) • fT : L2Vec (1 * 1)) :
            ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s = _
        rw [h2, Pi.add_apply, h1, Pi.add_apply, h3, Pi.smul_apply]
      rw [hy_eq, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change ((fA : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 +
          ((fB : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 +
          (1 / 4 : ℝ) * ((fT : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 =
        g s + (1 / 4 : ℝ) * φ s
      rw [ha, hb, ht]
      dsimp only [φ, x₀, g]
      ring
    have h1 : ⟪(pieT 1 1 x).ofLp.1, (witnessP y).ofLp.1⟫_ℝ =
        -(7 / 2 : ℝ) * x₀ ^ 2 - (3 / 5 : ℝ) * x₀ * w := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, witnessP_fst,
        witness_pieT_fst, hy1]
      ring
    have h2 : ⟪(pieT 1 1 x).ofLp.2, (witnessP y).ofLp.2⟫_ℝ =
        ∫ s, φ s * (4 + 3 * s) * g s ∂unitMeasure +
          (1 / 4 : ℝ) * ∫ s, (4 + 3 * s) * φ s ^ 2 ∂unitMeasure := by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun s => ⟪((pieT 1 1 x).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s,
          ((witnessP y).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s⟫_ℝ) =ᵐ[unitMeasure]
          fun s => φ s * (4 + 3 * s) * g s + (1 / 4 : ℝ) * ((4 + 3 * s) * φ s ^ 2) := by
        filter_upwards [witness_pieT_snd_ae x, witnessP_snd_ae y, hy2] with s ht hp hy_s
        rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, ht, hp, hy_s]
        dsimp only [φ, x₀, g]
        ring
      rw [integral_congr_ae hae, integral_add hφ43g (h43φ_sq.const_mul _), integral_const_mul]
    rw [h1, h2]
    ring
  have hPhi_z : 2 * ⟪z, Phi z⟫_ℝ =
      -(u₀ - x₀ - (1 / 10 : ℝ) * w) ^ 2 - (x₀ + (1 / 2 : ℝ) * w) ^ 2 - x₀ ^ 2 -
        (74 / 100 : ℝ) * w ^ 2 + ∫ s, (-1 + (3 / 2 : ℝ) * s) * φ s ^ 2 ∂unitMeasure := by
    have hsplit : ⟪z, Phi z⟫_ℝ =
        ⟪u₀_vec, (-(Matrix.toEuclideanLin witnessF).toContinuousLinearMap u₀_vec +
          ((1 : ℝ) / 2) • u₀_vec) +
          ((pieB 1 witnessB).adjoint (witnessP (pieT 1 1 x)) +
            (Matrix.toEuclideanLin witnessZ).toContinuousLinearMap (pieC witnessC witnessCᵢ x) -
            (Matrix.toEuclideanLin witnessF).toContinuousLinearMap (witnessK x))⟫_ℝ +
        ⟪x, (pieT 1 1).adjoint (witnessP ((pieA witnessA witnessAᵢ witnessτ +
          (pieB 1 witnessB).comp witnessK + (1 / 4 : ℝ) • pieT 1 1) x))⟫_ℝ := by
      dsimp only [Phi]
      rw [sofBlockPhi_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp]
    rw [hsplit, htop_inner, hbot_inner]
    exact witness_quad_algebra u₀ x₀ w
      (∫ s, φ s * (4 + 3 * s) * g s ∂unitMeasure)
      (∫ s, (4 + 3 * s) * φ s ^ 2 ∂unitMeasure)
      (∫ s, (-1 + (3 / 2 : ℝ) * s) * φ s ^ 2 ∂unitMeasure)
      (witness_ibp_identity x₀ hg)
  have hint_nonpos : ∫ s, (-1 + (3 / 2 : ℝ) * s) * φ s ^ 2 ∂unitMeasure ≤ 0 := by
    have hle : ∫ s, (-1 + (3 / 2 : ℝ) * s) * φ s ^ 2 ∂unitMeasure ≤
        ∫ _s : ℝ, (0 : ℝ) ∂unitMeasure := by
      refine integral_mono_ae h_sub_sq (integrable_zero _ _ _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs0 : -1 + (3 / 2 : ℝ) * s ≤ 0 := by linarith [hs.1, hs.2]
      exact mul_nonpos_of_nonpos_of_nonneg hs0 (sq_nonneg _)
    simpa using hle
  rw [hPhi_z]
  exact witness_quad_nonpos u₀ x₀ w _ hint_nonpos

/-- Joint verification of Theorem 11 (`sof_pie_stabilization`) on the analytical delayed PIE
witness with gain $L = F^{-1} Z = [-4]$ and decay rate $\alpha = 1/4$. -/
theorem witness_sof_pie_stabilization :
    IsUnit witnessF ∧
      let L : Matrix (Fin 1) (Fin 1) ℝ := witnessF⁻¹ * witnessZ
      let A_cl := pieA witnessA witnessAᵢ witnessτ +
        (pieB 1 witnessB).comp ((Matrix.toEuclideanLin L).toContinuousLinearMap.comp
          (pieC witnessC witnessCᵢ))
      L = !![(-4 : ℝ)] ∧
      IsPIEExpStable (pieT 1 1) A_cl (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] RL2 1 (1 * 1))
        (pieC witnessC witnessCᵢ) (1 / 4 : ℝ) := by
  have hB_pi : IsFourPI ((pieB 1 witnessB).comp
      (rl2ZeroEquiv 1).symm.toLinearIsometry.toContinuousLinearMap) := by
    have hcomp : (pieB 1 witnessB).comp
        (rl2ZeroEquiv 1).symm.toLinearIsometry.toContinuousLinearMap =
        (pieBParams 1 witnessB).toCLM := by
      ext v
      simp only [pieB_def, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hcomp]
    exact isFourPI_pieBParams 1 witnessB
  have hC_pi : IsFourPI ((rl2ZeroEquiv 1).toLinearIsometry.toContinuousLinearMap.comp
      (pieC witnessC witnessCᵢ)) := by
    have hcomp : (rl2ZeroEquiv 1).toLinearIsometry.toContinuousLinearMap.comp
        (pieC witnessC witnessCᵢ) = (pieCParams witnessC witnessCᵢ).toCLM := by
      ext v
      simp only [pieC_def, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hcomp]
    exact isFourPI_pieCParams witnessC witnessCᵢ
  obtain ⟨hF, hstab⟩ := sof_pie_stabilization (pieT 1 1) (pieA witnessA witnessAᵢ witnessτ)
    (isFourPI_pieT 1 1) (isFourPI_pieA witnessA witnessAᵢ witnessτ)
    (pieB 1 witnessB) hB_pi (pieC witnessC witnessCᵢ) hC_pi
    witnessK witnessK_isFourPI (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) witnessP witnessP_isFourPI witnessP_sa witnessP_coerc
    witnessF witnessZ witness_phi_nonpos
  have hL : witnessF⁻¹ * witnessZ = !![(-4 : ℝ)] := by
    have hF1 : witnessF = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [witnessF]
    rw [hF1, inv_one, one_mul]
    rfl
  exact ⟨hF, hL, hstab⟩

/-- Joint verification of Corollary 12 (`dde_sof_stabilization`) on the analytical multi-delay
DDE witness with SOF gain $L = [-4]$ and exponential decay rate $\alpha = 1/4$. -/
theorem witness_dde_sof_stabilization :
    IsUnit witnessF ∧
      let L : Matrix (Fin 1) (Fin 1) ℝ := witnessF⁻¹ * witnessZ
      IsDDEExpStable (n_u := 1) (n_y := 1) (witnessA + witnessB * L * witnessC)
        (fun i => witnessAᵢ i + witnessB * L * witnessCᵢ i) 0 0 (fun _ => 0) witnessτ 1
        (1 / 4 : ℝ) ∧
      ∃ M : ℝ, 0 < M ∧
        ∀ (x₀ dx₀ x dx : ℝ → EuclideanSpace ℝ (Fin 1))
          (y : ℝ → EuclideanSpace ℝ (Fin 1)),
          IsDDESol witnessA witnessAᵢ witnessB witnessC witnessCᵢ witnessτ 1 x₀ dx₀ x dx
            (fun t => (Matrix.toEuclideanLin L) (y t)) y →
          ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ M * historyLInfNorm 1 x₀ * Real.exp (-(1 / 4 : ℝ) * t) :=
  dde_sof_stabilization witnessA witnessAᵢ witnessB witnessC witnessCᵢ witnessτ 1
    (by norm_num) (fun i => by fin_cases i; norm_num [witnessτ])
    (fun i => by fin_cases i; norm_num [witnessτ]) witnessK witnessK_isFourPI
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    witnessP witnessP_isFourPI witnessP_sa witnessP_coerc witnessF witnessZ witness_phi_nonpos

/-- Dual Lyapunov 4-PI parameters with $P = [1]$ and weight $R_0(s) = 1 - 3s$. -/
@[expose] noncomputable def witnessDualPParams : FourPIParams 1 (1 * 1) 1 (1 * 1) where
  P := !![(1 : ℝ)]
  Q₁ := 0
  Q₂ := 0
  R₀ := fun _ _ => Polynomial.C 1 - (3 : ℝ) • Polynomial.X
  R₁ := 0
  R₂ := 0

/-- Self-adjoint coercive dual 4-PI Lyapunov operator $\mathcal{P}_{\mathrm{dual}}$ for the
delayed state-feedback witness. -/
@[expose] noncomputable def witnessDualP : RL2 1 (1 * 1) →L[ℝ] RL2 1 (1 * 1) :=
  witnessDualPParams.toCLM

/-- Dual state-feedback synthesis 4-PI parameters with $P = [-17/10]$ and
$Q_1(s) = \frac{1}{5}(1 - 3s)$. -/
@[expose] noncomputable def witnessDualZParams : FourPIParams 1 0 1 (1 * 1) where
  P := !![-(17 / 10 : ℝ)]
  Q₁ := fun _ _ => (1 / 5 : ℝ) • (Polynomial.C 1 - (3 : ℝ) • Polynomial.X)
  Q₂ := 0
  R₀ := 0
  R₁ := 0
  R₂ := 0

/-- Dual state-feedback synthesis 4-PI operator $\mathcal{Z}_{\mathrm{dual}}$ for the delayed
state-feedback witness. -/
@[expose] noncomputable def witnessDualZ : RL2 1 (1 * 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (rl2ZeroEquiv 1).symm.toLinearIsometry.toContinuousLinearMap.comp witnessDualZParams.toCLM

/-- Verification that `witnessDualP` lies in the 4-PI operator class. -/
theorem witnessDualP_isFourPI : IsFourPI witnessDualP := ⟨witnessDualPParams, rfl⟩

/-- Verification that `witnessDualZ` lies in the 4-PI operator class. -/
theorem witnessDualZ_isFourPI :
    IsFourPI ((rl2ZeroEquiv 1).toLinearIsometry.toContinuousLinearMap.comp witnessDualZ) := by
  refine ⟨witnessDualZParams, ?_⟩
  ext v
  simp only [witnessDualZ, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]

end

private lemma witnessDualP_fst (v : RL2 1 (1 * 1)) :
    ((witnessDualP v).ofLp.1).ofLp 0 = v.ofLp.1.ofLp 0 := by
  rw [witnessDualP, FourPIParams.toCLM_apply_fst]
  simp [witnessDualPParams]

private lemma witnessDualP_snd_ae (v : RL2 1 (1 * 1)) :
    ∀ᵐ s ∂unitMeasure,
      (((witnessDualP v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 =
        (1 - 3 * s) * ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 := by
  filter_upwards [FourPIParams.toCLM_apply_snd_ae witnessDualPParams v] with s hs
  change (((witnessDualPParams.toCLM v).ofLp.2 :
      ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 = _
  rw [hs]
  simp only [witnessDualPParams, Pi.zero_apply, Polynomial.eval_zero, zero_mul,
    Finset.sum_const_zero, zero_add, evalPoly2_zero, MeasureTheory.integral_zero, add_zero,
    sum_fin11, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_smul, Polynomial.eval_X,
    smul_eq_mul]

private lemma witnessDualP_inner_eq (u v : RL2 1 (1 * 1)) :
    ⟪u, witnessDualP v⟫_ℝ =
      u.ofLp.1.ofLp 0 * v.ofLp.1.ofLp 0 +
        ∫ s, (1 - 3 * s) *
          (((u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 *
            ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0) ∂unitMeasure := by
  rw [inner_rl2_eq]
  have h1 : ⟪u.ofLp.1, (witnessDualP v).ofLp.1⟫_ℝ = u.ofLp.1.ofLp 0 * v.ofLp.1.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, witnessDualP_fst]
    ring
  have h2 : ⟪u.ofLp.2, (witnessDualP v).ofLp.2⟫_ℝ =
      ∫ s, (1 - 3 * s) *
        (((u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 *
          ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0) ∂unitMeasure := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [witnessDualP_snd_ae v] with s hs
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hs]
    ring
  rw [h1, h2]

private lemma witnessDualZ_val (v : RL2 1 (1 * 1)) :
    (witnessDualZ v).ofLp 0 =
      -(17 / 10 : ℝ) * v.ofLp.1.ofLp 0 +
        (1 / 5 : ℝ) * ∫ s, (1 - 3 * s) *
          ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 ∂unitMeasure := by
  rw [witnessDualZ, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, rl2ZeroEquiv_symm_apply,
    FourPIParams.toCLM_apply_fst]
  simp only [witnessDualZParams, Fin.sum_univ_one, Fin.fin_one_eq_zero, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, sum_fin11, Polynomial.eval_smul,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul, mul_assoc,
    integral_const_mul]

private lemma witness_pieT_adj_fst (v : RL2 1 (1 * 1)) :
    ((pieT 1 1).adjoint v).ofLp.1.ofLp 0 =
      v.ofLp.1.ofLp 0 +
        ∫ θ, ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0 ∂unitMeasure := by
  rw [pieT_def, ← FourPIParams.adjointParams_toCLM, FourPIParams.toCLM_apply_fst]
  simp only [FourPIParams.adjointParams_P, FourPIParams.adjointParams_Q₁, pieTParams_def,
    Matrix.transpose_one, Fin.sum_univ_one, Fin.fin_one_eq_zero, Matrix.one_apply_eq, one_mul,
    sum_fin11, ↓reduceIte, Polynomial.eval_one]

private lemma witness_pieT_adj_snd_ae (v : RL2 1 (1 * 1)) :
    ∀ᵐ s ∂unitMeasure,
      ((((pieT 1 1).adjoint v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 =
        -(∫ θ in Set.Ioc (-1 : ℝ) s,
          ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0) := by
  have hadj : (pieT 1 1).adjoint = (pieTParams 1 1).adjointParams.toCLM := by
    rw [pieT_def, FourPIParams.adjointParams_toCLM]
  filter_upwards [FourPIParams.toCLM_apply_snd_ae (pieTParams 1 1).adjointParams v] with s hs
  rw [hadj]
  change ((((pieTParams 1 1).adjointParams.toCLM v).ofLp.2 :
      ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 = _
  rw [hs]
  simp only [FourPIParams.adjointParams_Q₂, FourPIParams.adjointParams_R₀,
    FourPIParams.adjointParams_R₁, FourPIParams.adjointParams_R₂, pieTParams_def,
    Fin.fin_one_eq_zero, Pi.zero_apply, Polynomial.eval_zero, zero_mul,
    Finset.sum_const_zero, zero_add, sum_fin11, ↓reduceIte, evalPoly2_swapPoly2, evalPoly2_zero,
    MeasureTheory.integral_zero, add_zero]
  have heval : ∀ θ : ℝ,
      evalPoly2 (-1 : Polynomial (Polynomial ℝ)) θ s = (-1 : ℝ) := fun θ => by
    change ((-1 : Polynomial (Polynomial ℝ)).eval (Polynomial.C θ)).eval s = -1
    simp
  simp_rw [heval, neg_one_mul, integral_neg]

private lemma witness_pieA_adj_fst (v : RL2 1 (1 * 1)) :
    ((pieA witnessA witnessAᵢ witnessτ).adjoint v).ofLp.1.ofLp 0 =
      (6 / 5 : ℝ) * v.ofLp.1.ofLp 0 := by
  rw [pieA_def, ← FourPIParams.adjointParams_toCLM, FourPIParams.toCLM_apply_fst]
  simp only [FourPIParams.adjointParams_P, FourPIParams.adjointParams_Q₁, pieAParams_def,
    Matrix.transpose_apply, Fin.sum_univ_one, Fin.fin_one_eq_zero, Matrix.add_apply,
    witnessA, witnessAᵢ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Pi.zero_apply, Polynomial.eval_zero, zero_mul, MeasureTheory.integral_zero,
    Finset.sum_const_zero, add_zero]
  ring

private lemma witness_pieA_adj_snd_ae (v : RL2 1 (1 * 1)) :
    ∀ᵐ s ∂unitMeasure,
      ((((pieA witnessA witnessAᵢ witnessτ).adjoint v).ofLp.2 :
        ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 =
        -(1 / 5 : ℝ) * v.ofLp.1.ofLp 0 +
          ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 := by
  have hadj : (pieA witnessA witnessAᵢ witnessτ).adjoint =
      (pieAParams witnessA witnessAᵢ witnessτ).adjointParams.toCLM := by
    rw [pieA_def, FourPIParams.adjointParams_toCLM]
  filter_upwards [FourPIParams.toCLM_apply_snd_ae
      (pieAParams witnessA witnessAᵢ witnessτ).adjointParams v] with s hs
  rw [hadj]
  change ((((pieAParams witnessA witnessAᵢ witnessτ).adjointParams.toCLM v).ofLp.2 :
      ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 = _
  rw [hs]
  simp only [FourPIParams.adjointParams_Q₂, FourPIParams.adjointParams_R₀,
    FourPIParams.adjointParams_R₁, FourPIParams.adjointParams_R₂, pieAParams_def,
    Fin.sum_univ_one, Fin.fin_one_eq_zero, sum_fin11, witnessAᵢ, witnessτ, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Polynomial.eval_C, ↓reduceIte,
    Pi.zero_apply, evalPoly2_swapPoly2, evalPoly2_zero, zero_mul, MeasureTheory.integral_zero,
    add_zero, inv_one, one_mul]

private lemma witness_pieB_inner (v : RL2 1 (1 * 1)) (u : EuclideanSpace ℝ (Fin 1)) :
    ⟪v, pieB 1 witnessB u⟫_ℝ = v.ofLp.1.ofLp 0 * u.ofLp 0 := by
  rw [inner_rl2_eq]
  have h1 : ⟪v.ofLp.1, (pieB 1 witnessB u).ofLp.1⟫_ℝ = v.ofLp.1.ofLp 0 * u.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, witness_pieB_fst]
    ring
  have h2 : ⟪v.ofLp.2, (pieB 1 witnessB u).ofLp.2⟫_ℝ = 0 := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun s => ⟪((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s),
        ((pieB 1 witnessB u).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s⟫_ℝ) =ᵐ[unitMeasure]
        fun _ => (0 : ℝ) := by
      filter_upwards [witness_pieB_snd_ae u] with s hs
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hs, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  rw [h1, h2, add_zero]

private lemma witness_dual_quad_algebra (y₀ ψ₀ I₁ J₁ J₂ J₃ : ℝ)
    (hibp : 2 * J₁ + (1 / 2 : ℝ) * J₂ = -(ψ₀ ^ 2) + J₃) :
    2 * ((6 / 5 : ℝ) * y₀ * (y₀ - ψ₀) + (-(1 / 5 : ℝ) * y₀ * I₁ + J₁)) +
        2 * (y₀ * (-(17 / 10 : ℝ) * (y₀ - ψ₀) + (1 / 5 : ℝ) * I₁)) +
        (1 / 2 : ℝ) * ((y₀ - ψ₀) * (y₀ - ψ₀) + J₂) =
      -(1 / 2 : ℝ) * y₀ ^ 2 - (1 / 2 : ℝ) * ψ₀ ^ 2 + J₃ := by
  linear_combination hibp

public section

/-- Self-adjointness $\mathcal{P}_{\mathrm{dual}}^* = \mathcal{P}_{\mathrm{dual}}$ of
`witnessDualP`. -/
theorem witnessDualP_sa : witnessDualP.adjoint = witnessDualP := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [witnessDualP_inner_eq u v, real_inner_comm, witnessDualP_inner_eq v u]
  congr 1
  · ring
  · refine integral_congr_ae (ae_of_all _ fun s => by ring)

/-- Coercivity $\mathcal{P}_{\mathrm{dual}} \succcurlyeq I$ ($\delta = 1$) of
`witnessDualP`. -/
theorem witnessDualP_coerc : OpCoercive witnessDualP 1 := by
  intro v
  rw [one_mul, ← real_inner_self_eq_norm_sq, witnessDualP_inner_eq v v]
  let g : ℝ → ℝ := fun s => ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0
  have hg2 : MemLp g 2 unitMeasure := memLp_bot0 v
  have hg_sq : Integrable (fun s => g s ^ 2) unitMeasure := by
    simpa only [sq, Pi.mul_def] using hg2.integrable_mul hg2
  have h13_sq : Integrable (fun s => (1 - 3 * s) * (g s * g s)) unitMeasure := by
    refine (hg_sq.norm.const_mul 4).mono' ?_ ?_
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        (by simpa only [sq] using hg_sq.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, ← sq]
      have habs : |1 - 3 * s| ≤ 4 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      exact mul_le_mul habs (by simp [Real.norm_eq_abs]) (abs_nonneg _) (by norm_num)
  have hbot_le : ‖v.ofLp.2‖ ^ 2 ≤ ∫ s, (1 - 3 * s) * (g s * g s) ∂unitMeasure := by
    have hnorm : ‖v.ofLp.2‖ ^ 2 = ∫ s, g s ^ 2 ∂unitMeasure := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, ← sq]
    rw [hnorm]
    refine integral_mono_ae hg_sq h13_sq ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h1 : 1 ≤ 1 - 3 * s := by linarith [hs.2]
    rw [← sq]
    exact le_mul_of_one_le_left (sq_nonneg _) h1
  have hfst_le : ‖v.ofLp.1‖ ^ 2 ≤ v.ofLp.1.ofLp 0 * v.ofLp.1.ofLp 0 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, sq]
  rw [inner_rl2_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact add_le_add hfst_le hbot_le

end

private lemma witness_dual_lpi_expand (v : RL2 1 (1 * 1)) :
    ⟪v, ((pieA witnessA witnessAᵢ witnessτ).comp (witnessDualP.comp (pieT 1 1).adjoint) +
        (pieT 1 1).comp (witnessDualP.comp (pieA witnessA witnessAᵢ witnessτ).adjoint) +
        (pieB 1 witnessB).comp (witnessDualZ.comp (pieT 1 1).adjoint) +
        (pieT 1 1).comp (witnessDualZ.adjoint.comp (pieB 1 witnessB).adjoint) +
        (2 * (1 / 4 : ℝ)) •
          ((pieT 1 1).comp (witnessDualP.comp (pieT 1 1).adjoint))) v⟫_ℝ =
      2 * ⟪(pieA witnessA witnessAᵢ witnessτ).adjoint v,
          witnessDualP ((pieT 1 1).adjoint v)⟫_ℝ +
        2 * ⟪v, pieB 1 witnessB (witnessDualZ ((pieT 1 1).adjoint v))⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(pieT 1 1).adjoint v, witnessDualP ((pieT 1 1).adjoint v)⟫_ℝ := by
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_right,
    real_inner_smul_right]
  have h1 : ⟪v, pieA witnessA witnessAᵢ witnessτ (witnessDualP ((pieT 1 1).adjoint v))⟫_ℝ =
      ⟪(pieA witnessA witnessAᵢ witnessτ).adjoint v, witnessDualP ((pieT 1 1).adjoint v)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_left (pieA witnessA witnessAᵢ witnessτ)
      (witnessDualP ((pieT 1 1).adjoint v)) v).symm
  have h2 : ⟪v, pieT 1 1 (witnessDualP ((pieA witnessA witnessAᵢ witnessτ).adjoint v))⟫_ℝ =
      ⟪(pieA witnessA witnessAᵢ witnessτ).adjoint v, witnessDualP ((pieT 1 1).adjoint v)⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left (pieT 1 1)
        (witnessDualP ((pieA witnessA witnessAᵢ witnessτ).adjoint v)) v,
      ← ContinuousLinearMap.adjoint_inner_left witnessDualP
        ((pieA witnessA witnessAᵢ witnessτ).adjoint v) ((pieT 1 1).adjoint v),
      witnessDualP_sa, real_inner_comm]
  have h3 : ⟪v, pieT 1 1 (witnessDualZ.adjoint ((pieB 1 witnessB).adjoint v))⟫_ℝ =
      ⟪v, pieB 1 witnessB (witnessDualZ ((pieT 1 1).adjoint v))⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left (pieT 1 1)
        (witnessDualZ.adjoint ((pieB 1 witnessB).adjoint v)) v,
      ContinuousLinearMap.adjoint_inner_right witnessDualZ ((pieT 1 1).adjoint v)
        ((pieB 1 witnessB).adjoint v),
      ContinuousLinearMap.adjoint_inner_right (pieB 1 witnessB)
        (witnessDualZ ((pieT 1 1).adjoint v)) v,
      real_inner_comm]
  have h4 : ⟪v, pieT 1 1 (witnessDualP ((pieT 1 1).adjoint v))⟫_ℝ =
      ⟪(pieT 1 1).adjoint v, witnessDualP ((pieT 1 1).adjoint v)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_left (pieT 1 1)
      (witnessDualP ((pieT 1 1).adjoint v)) v).symm
  rw [h1, h2, h3, h4]
  ring

private lemma witness_dual_term1 (v : RL2 1 (1 * 1)) :
    let y₀ : ℝ := v.ofLp.1.ofLp 0
    let h : ℝ → ℝ := fun θ => ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0
    let ψ : ℝ → ℝ := fun s => -(∫ θ in Set.Ioc (-1 : ℝ) s, h θ)
    let ψ₀ : ℝ := -(∫ θ, h θ ∂unitMeasure)
    ⟪(pieA witnessA witnessAᵢ witnessτ).adjoint v, witnessDualP ((pieT 1 1).adjoint v)⟫_ℝ =
      (6 / 5 : ℝ) * y₀ * (y₀ - ψ₀) +
        (-(1 / 5 : ℝ) * y₀ * (∫ s, (1 - 3 * s) * ψ s ∂unitMeasure) +
          ∫ s, ψ s * (1 - 3 * s) * h s ∂unitMeasure) := by
  intro y₀ h ψ ψ₀
  have hh2 : MemLp h 2 unitMeasure := memLp_bot0 v
  have hh : Integrable h unitMeasure := hh2.integrable one_le_two
  have hψ2 : MemLp ψ 2 unitMeasure := (memLp_unit_Ioc_head hh).neg
  have h13ψ_mem : MemLp (fun s => (1 - 3 * s) * ψ s) 2 unitMeasure := by
    refine (hψ2.norm.const_mul 4).mono' ?_ ?_
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hψ2.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      have habs : |1 - 3 * s| ≤ 4 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      exact mul_le_mul habs le_rfl (abs_nonneg _) (by norm_num)
  have h13ψ : Integrable (fun s => (1 - 3 * s) * ψ s) unitMeasure :=
    h13ψ_mem.integrable one_le_two
  have hψ13h : Integrable (fun s => ψ s * (1 - 3 * s) * h s) unitMeasure :=
    (h13ψ_mem.integrable_mul hh2).congr (ae_of_all _ fun s => by dsimp only [Pi.mul_apply]; ring)
  rw [witnessDualP_inner_eq, witness_pieA_adj_fst, witness_pieT_adj_fst]
  have hfst : (6 / 5 : ℝ) * y₀ * (y₀ + ∫ θ, h θ ∂unitMeasure) = (6 / 5 : ℝ) * y₀ * (y₀ - ψ₀) := by
    dsimp only [ψ₀]; ring
  rw [show (6 / 5 : ℝ) * v.ofLp.1.ofLp 0 * (v.ofLp.1.ofLp 0 +
      ∫ θ, ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0 ∂unitMeasure) =
      (6 / 5 : ℝ) * y₀ * (y₀ - ψ₀) from hfst]
  congr 1
  have hae : (fun s => (1 - 3 * s) *
      (((((pieA witnessA witnessAᵢ witnessτ).adjoint v).ofLp.2 :
          ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0 *
        ((((pieT 1 1).adjoint v).ofLp.2 :
          ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0)) =ᵐ[unitMeasure]
      fun s => (-(1 / 5 : ℝ) * y₀) * ((1 - 3 * s) * ψ s) + ψ s * (1 - 3 * s) * h s := by
    filter_upwards [witness_pieA_adj_snd_ae v, witness_pieT_adj_snd_ae v] with s ha ht
    rw [ha, ht]
    dsimp only [y₀, h, ψ]
    ring
  rw [integral_congr_ae hae, integral_add (h13ψ.const_mul _) hψ13h, integral_const_mul]

private lemma witness_dual_term2 (v : RL2 1 (1 * 1)) :
    let y₀ : ℝ := v.ofLp.1.ofLp 0
    let h : ℝ → ℝ := fun θ => ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0
    let ψ : ℝ → ℝ := fun s => -(∫ θ in Set.Ioc (-1 : ℝ) s, h θ)
    let ψ₀ : ℝ := -(∫ θ, h θ ∂unitMeasure)
    ⟪v, pieB 1 witnessB (witnessDualZ ((pieT 1 1).adjoint v))⟫_ℝ =
      y₀ * (-(17 / 10 : ℝ) * (y₀ - ψ₀) +
        (1 / 5 : ℝ) * ∫ s, (1 - 3 * s) * ψ s ∂unitMeasure) := by
  intro y₀ h ψ ψ₀
  rw [witness_pieB_inner, witnessDualZ_val, witness_pieT_adj_fst]
  have hfst : v.ofLp.1.ofLp 0 +
      ∫ θ, ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0 ∂unitMeasure = y₀ - ψ₀ := by
    dsimp only [y₀, ψ₀, h]; ring
  rw [hfst]
  have hint : ∫ s, (1 - 3 * s) *
      ((((pieT 1 1).adjoint v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) s).ofLp 0
        ∂unitMeasure =
      ∫ s, (1 - 3 * s) * ψ s ∂unitMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [witness_pieT_adj_snd_ae v] with s ht
    rw [ht]
  rw [hint]

private lemma witness_dual_term3 (v : RL2 1 (1 * 1)) :
    let y₀ : ℝ := v.ofLp.1.ofLp 0
    let h : ℝ → ℝ := fun θ => ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0
    let ψ : ℝ → ℝ := fun s => -(∫ θ in Set.Ioc (-1 : ℝ) s, h θ)
    let ψ₀ : ℝ := -(∫ θ, h θ ∂unitMeasure)
    ⟪(pieT 1 1).adjoint v, witnessDualP ((pieT 1 1).adjoint v)⟫_ℝ =
      (y₀ - ψ₀) * (y₀ - ψ₀) + ∫ s, (1 - 3 * s) * ψ s ^ 2 ∂unitMeasure := by
  intro y₀ h ψ ψ₀
  rw [witnessDualP_inner_eq, witness_pieT_adj_fst]
  have hfst : v.ofLp.1.ofLp 0 +
      ∫ θ, ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0 ∂unitMeasure = y₀ - ψ₀ := by
    dsimp only [y₀, ψ₀, h]; ring
  rw [hfst]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [witness_pieT_adj_snd_ae v] with s ht
  rw [ht]
  dsimp only [ψ]
  ring

private lemma witness_dual_int_nonpos {h : ℝ → ℝ} (hh : Integrable h unitMeasure) :
    let ψ : ℝ → ℝ := fun s => -(∫ θ in Set.Ioc (-1 : ℝ) s, h θ)
    ∫ s, (-(5 / 2 : ℝ) - (3 / 2 : ℝ) * s) * ψ s ^ 2 ∂unitMeasure ≤ 0 := by
  intro ψ
  have hψ2 : MemLp ψ 2 unitMeasure := (memLp_unit_Ioc_head hh).neg
  have hψ_sq : Integrable (fun s => ψ s ^ 2) unitMeasure := by
    simpa only [sq, Pi.mul_def] using hψ2.integrable_mul hψ2
  have h_sub_sq : Integrable (fun s => (-(5 / 2 : ℝ) - (3 / 2 : ℝ) * s) * ψ s ^ 2) unitMeasure := by
    refine (hψ_sq.norm.const_mul (5 / 2 : ℝ)).mono' ?_ ?_
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hψ_sq.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      have habs : |-(5 / 2 : ℝ) - (3 / 2 : ℝ) * s| ≤ (5 / 2 : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      exact mul_le_mul habs le_rfl (abs_nonneg _) (by norm_num)
  have hle : ∫ s, (-(5 / 2 : ℝ) - (3 / 2 : ℝ) * s) * ψ s ^ 2 ∂unitMeasure ≤
      ∫ _s : ℝ, (0 : ℝ) ∂unitMeasure := by
    refine integral_mono_ae h_sub_sq (integrable_zero _ _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs0 : -(5 / 2 : ℝ) - (3 / 2 : ℝ) * s ≤ 0 := by linarith [hs.1, hs.2]
    exact mul_nonpos_of_nonpos_of_nonneg hs0 (sq_nonneg _)
  simpa using hle

public section

/-- Nonpositivity of the dual state-feedback synthesis LPI for the analytical delayed PIE witness
with `witnessDualP`, `witnessDualZ`, and decay rate $\alpha = 1/4$. -/
theorem witness_dual_lpi_nonpos :
    OpNonpos ((pieA witnessA witnessAᵢ witnessτ).comp (witnessDualP.comp (pieT 1 1).adjoint) +
      (pieT 1 1).comp (witnessDualP.comp (pieA witnessA witnessAᵢ witnessτ).adjoint) +
      (pieB 1 witnessB).comp (witnessDualZ.comp (pieT 1 1).adjoint) +
      (pieT 1 1).comp (witnessDualZ.adjoint.comp (pieB 1 witnessB).adjoint) +
      (2 * (1 / 4 : ℝ)) • ((pieT 1 1).comp (witnessDualP.comp (pieT 1 1).adjoint))) := by
  intro v
  let y₀ : ℝ := v.ofLp.1.ofLp 0
  let h : ℝ → ℝ := fun θ => ((v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (1 * 1))) θ).ofLp 0
  let ψ : ℝ → ℝ := fun s => -(∫ θ in Set.Ioc (-1 : ℝ) s, h θ)
  let ψ₀ : ℝ := -(∫ θ, h θ ∂unitMeasure)
  have hh : Integrable h unitMeasure := (memLp_bot0 v).integrable one_le_two
  rw [witness_dual_lpi_expand v, witness_dual_term1 v, witness_dual_term2 v, witness_dual_term3 v]
  rw [witness_dual_quad_algebra y₀ ψ₀ (∫ s, (1 - 3 * s) * ψ s ∂unitMeasure)
    (∫ s, ψ s * (1 - 3 * s) * h s ∂unitMeasure)
    (∫ s, (1 - 3 * s) * ψ s ^ 2 ∂unitMeasure)
    (∫ s, (-(5 / 2 : ℝ) - (3 / 2 : ℝ) * s) * ψ s ^ 2 ∂unitMeasure)
    (witness_dual_ibp_identity hh)]
  have hint_nonpos := witness_dual_int_nonpos hh
  nlinarith [sq_nonneg y₀, sq_nonneg ψ₀]

/-- Joint verification of Lemma 8 (`pie_state_feedback_stabilization_lpi`) on the genuine
infinite-dimensional delayed PIE system $\{\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C}\}$
with $A = [1]$, $A_1 = [1/5]$, $B = [1]$, $C = [1]$, $C_1 = [1/10]$, $\tau_1 = 1$,
$\mathcal{P}_{\mathrm{dual}}$ ($R_0(s) = 1 - 3s$), $\mathcal{Z}_{\mathrm{dual}}$, $\delta = 1$,
and decay rate $\alpha = 1/4$. -/
theorem witness_lemma8_delayed :
    ∃ P_inv : RL2 1 (1 * 1) →L[ℝ] RL2 1 (1 * 1),
      witnessDualP.comp P_inv = ContinuousLinearMap.id ℝ (RL2 1 (1 * 1)) ∧
      P_inv.comp witnessDualP = ContinuousLinearMap.id ℝ (RL2 1 (1 * 1)) ∧
      let K := witnessDualZ.comp P_inv;
      IsPIEExpStable (pieT 1 1).adjoint
        (pieA witnessA witnessAᵢ witnessτ + (pieB 1 witnessB).comp K).adjoint
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] RL2 1 (1 * 1))
        (pieC witnessC witnessCᵢ) (1 / 4 : ℝ) ∧
      IsPIEExpStable (pieT 1 1)
        (pieA witnessA witnessAᵢ witnessτ + (pieB 1 witnessB).comp K)
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] RL2 1 (1 * 1))
        (pieC witnessC witnessCᵢ) (1 / 4 : ℝ) :=
  pie_state_feedback_stabilization_lpi witnessA witnessAᵢ witnessB witnessC witnessCᵢ witnessτ
    (fun k => by fin_cases k; norm_num [witnessτ])
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4)
    witnessDualP witnessDualZ witnessDualP_isFourPI witnessDualZ_isFourPI
    witnessDualP_sa witnessDualP_coerc witness_dual_lpi_nonpos

end

end Papers.arxiv_2605_16631
