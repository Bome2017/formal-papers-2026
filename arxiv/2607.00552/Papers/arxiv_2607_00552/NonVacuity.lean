module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, "L2-L2-gain bounds for
   quadratic output systems", arXiv:2607.00552v2, https://arxiv.org/abs/2607.00552v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00552.QuadraticStateGain

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Standing-Hypothesis Non-Vacuity and Associated-Transfer Non-Equivalence Remark

This module establishes standing-hypothesis non-vacuity for the LQO system model (`Hil26.tex:36-96`)
and formalizes Remark 1 (`Hil26.tex:210-215`) of Birgit Hillebrecht,
*"$\mathcal{L}_2$-$\mathcal{L}_2$-gain bounds for quadratic output systems"*
(`arXiv:2607.00552v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_00552.standing_hypotheses_nonvacuous`:
  joint non-degenerate witness inhabiting all standing paper hypotheses.
* `Papers.arxiv_2607_00552.remark1_thm1_bound_ne_assoc_hinfNorm`:
  Remark 1 witness showing that the Theorem 1 (`thm:central`) gain bound is in general strictly
  distinct from the $\mathcal{H}_\infty$-norm of the associated univariate transfer function.
-/

public section

open MeasureTheory Matrix Filter Topology
open scoped Matrix

namespace Papers.arxiv_2607_00552

private lemma isHurwitzStable_diag2 :
    (!![(-1 : ℝ), 0; 0, -2]).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  have h0 : (-1 : ℂ) * v 0 = z * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hmv 0
  have h1 : (-2 : ℂ) * v 1 = z * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hmv 1
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    rw [mul_right_cancel₀ hv0 h0.symm]; norm_num
  · rw [mul_right_cancel₀ hv1 h1.symm]; norm_num

private lemma integrableOn_exp_neg_mul_Ici' {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ici 0) volume := by
  simpa using (integrableOn_exp_mul_Ioi (a := -a) (c := 0) (by linarith)).congr_set_ae
    Ioi_ae_eq_Ici.symm

private lemma integral_exp_neg_mul_Ici {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ici (0 : ℝ), Real.exp (-a * t)) = a⁻¹ := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -a⁻¹ * Real.exp (-a * s)) (Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    convert h1.exp.const_mul (-a⁻¹) using 1
    field_simp [ha.ne']
  have htend : Tendsto (fun s : ℝ ↦ -a⁻¹ * Real.exp (-a * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-a * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    simpa using h1.const_mul (-a⁻¹)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_Ioi (a := -a) (c := 0) (by linarith)) htend
  rw [integral_Ici_eq_integral_Ioi]
  simpa using h

/-- Joint non-degenerate witness inhabiting all standing paper hypotheses: Hurwitz-stable
$A \in \mathbb{R}^{2 \times 2}$, nonzero system matrices $B, C, D, \mathcal{M}, \mathcal{R},
\mathcal{P}$ with symmetric $M_i = \mathrm{vtf}(\mathcal{M}_i)$ and
$P_i = \mathrm{vtf}(\mathcal{P}_i)$, and a causal nonzero input
$u \in L_2([0, \infty), \mathbb{R}) \cap L_\infty([0, \infty), \mathbb{R})$. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (Mvec : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ)
      (Rvec : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ)
      (Pvec : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ)
      (u : ℝ → Fin 1 → ℝ),
      A.IsHurwitzStable ∧
      B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ Mvec ≠ 0 ∧ Rvec ≠ 0 ∧ Pvec ≠ 0 ∧
      (∀ i, (vtf (Mvec i)).IsSymm) ∧ (∀ i, (vtf (Pvec i)).IsSymm) ∧
      MemTimeL2 u ∧ MemTimeLinf u ∧ 0 < timeL2Norm u ∧ 0 < timeLinfNorm u := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 0; 0, -2]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 0]
  let C : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 0]
  let D : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
  let Mvec : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun _ jk ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).vec jk
  let Rvec : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let Pvec : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ if 0 ≤ t then Real.exp (-t) else 0
  have hu_meas : AEStronglyMeasurable u volume := by
    have hcont : Continuous (fun t : ℝ ↦ (fun _ : Fin 1 ↦ Real.exp (-t))) :=
      continuous_pi fun _ ↦ Real.continuous_exp.comp continuous_neg
    have hind : u = Set.indicator (Set.Ici (0 : ℝ)) (fun t _ ↦ Real.exp (-t)) := by
      ext t i; by_cases ht : 0 ≤ t <;> simp [u, Set.indicator, ht]
    rw [hind]
    exact hcont.aestronglyMeasurable.indicator measurableSet_Ici
  have hu_sq_eq : Set.EqOn (fun t : ℝ ↦ vecNormSq (u t))
      (fun t : ℝ ↦ Real.exp (-(2 : ℝ) * t)) (Set.Ici 0) := by
    intro t ht
    have hge : 0 ≤ t := ht
    simp only [vecNormSq_def, u, hge, ↓reduceIte, Fin.sum_univ_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    congr 1; ring
  have hu_int : IntegrableOn (fun t : ℝ ↦ vecNormSq (u t)) (Set.Ici 0) volume :=
    (integrableOn_exp_neg_mul_Ici' (by norm_num : (0 : ℝ) < 2)).congr_fun hu_sq_eq.symm
      measurableSet_Ici
  have hu_l2sq : timeL2NormSq u = (2 : ℝ)⁻¹ := by
    rw [timeL2NormSq_def, setIntegral_congr_fun measurableSet_Ici hu_sq_eq,
      integral_exp_neg_mul_Ici (by norm_num : (0 : ℝ) < 2)]
  have hu_linf : MemTimeLinf u := by
    rw [memTimeLinf_iff]
    refine ⟨1, ?_⟩
    rintro r ⟨t, ht, rfl⟩
    have hge : 0 ≤ t := ht
    have hval : vecNorm (u t) = Real.exp (-t) := by
      rw [vecNorm_def, vecNormSq_def]
      simp [u, hge, abs_of_pos (Real.exp_pos _), Real.sqrt_sq (Real.exp_pos _).le]
    dsimp only
    rw [hval]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hu_linf_pos : 0 < timeLinfNorm u := by
    have h0 : vecNorm (u 0) = 1 := by rw [vecNorm_def, vecNormSq_def]; simp [u]
    linarith [hu_linf.vecNorm_le_timeLinfNorm (le_refl (0 : ℝ))]
  refine ⟨A, B, C, D, Mvec, Rvec, Pvec, u, isHurwitzStable_diag2, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hu_linf, ?_, hu_linf_pos⟩
  · intro h; have := congr_fun (congr_fun h 0) 0; simp [B] at this
  · intro h; have := congr_fun (congr_fun h 0) 0; simp [C] at this
  · intro h; have := congr_fun (congr_fun h 0) 0; simp [D] at this
  · intro h; have := congr_fun (congr_fun h 0) (0, 0); simp [Mvec, Matrix.vec] at this
  · intro h; have := congr_fun (congr_fun h 0) (0, 0); simp [Rvec] at this
  · intro h; have := congr_fun (congr_fun h 0) (0, 0); simp [Pvec] at this
  · intro i
    have hv : vtf (Mvec i) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by ext r c; simp [Mvec, Matrix.vec]
    rw [hv]; exact Matrix.isSymm_one
  · intro i; ext r c; simp [Pvec]
  · exact memTimeL2_iff.mpr
      ⟨fun t ht ↦ funext fun _ ↦ by simp [u, not_le.mpr ht], hu_meas, hu_int⟩
  · rw [timeL2Norm_def, hu_l2sq]; exact Real.sqrt_pos.mpr (by norm_num)

/-! ### Remark 1: Theorem 1 Gain Bound vs. Associated-Transfer $\mathcal{H}_\infty$-Norm -/

private def remark1A : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 0; 0, -2]

private def remark1B : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 1]

private def remark1M₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, -1]

private def remark1Mvec : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun _ jk ↦ remark1M₀.vec jk

private lemma remark1A_isHurwitzStable : remark1A.IsHurwitzStable := isHurwitzStable_diag2

private lemma remark1_vtf_Mvec (i : Fin 1) : vtf (remark1Mvec i) = remark1M₀ := by
  have hrow : remark1Mvec i = remark1M₀.vec := rfl
  rw [hrow, vtf_vec]

private lemma remark1_exp_smul (t : ℝ) :
    NormedSpace.exp (t • remark1A) = Matrix.diagonal ![Real.exp (-t), Real.exp (-2 * t)] := by
  have hsmul : t • remark1A = Matrix.diagonal ![-t, -2 * t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [remark1A, Matrix.diagonal]; ring
  rw [hsmul, Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  ext i
  fin_cases i <;> simp [← Real.exp_eq_exp_ℝ]

private lemma remark1_quadKernel_diag (t : ℝ) :
    quadKernel remark1A remark1B remark1Mvec t t 0 (0, 0) =
      Real.exp (-2 * t) - Real.exp (-4 * t) := by
  rw [quadKernel_def, remark1_exp_smul]
  have hEB : Matrix.diagonal ![Real.exp (-t), Real.exp (-2 * t)] * remark1B =
      !![Real.exp (-t); Real.exp (-2 * t)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [remark1B, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hEB]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
    remark1Mvec, Matrix.of_apply, Matrix.vec, remark1M₀, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero,
    neg_one_mul, ← sub_eq_add_neg, ← Real.exp_add]
  rw [show -t - t = -2 * t by ring, show -2 * t + -2 * t = -4 * t by ring]
  ring

private lemma remark1_assoc_hinfNorm_le :
    sSup (Set.range fun Ω : ℝ ↦ spectralNorm (Matrix.of fun (i : Fin 1) (jk : Fin 1 × Fin 1) ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ω : ℝ,
        bivarTransferQuad remark1A remark1B remark1Mvec (Complex.I * (ω : ℂ))
          (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i jk)) ≤ 1 / 4 := by
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨Ω, rfl⟩
  dsimp only
  rw [spectralNorm_eq_frobNorm_of_unique, frobNorm_def, frobNormSq_def]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.of_apply,
    Real.sqrt_sq (norm_nonneg _)]
  rw [← assoc_quadKernel remark1A_isHurwitzStable remark1B remark1Mvec Ω 0 (0, 0)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ ‖Complex.exp (-(Complex.I * (Ω : ℂ)) * (t : ℂ)) *
        ((quadKernel remark1A remark1B remark1Mvec t t 0 (0, 0) : ℝ) : ℂ)‖)
      (fun t : ℝ ↦ Real.exp (-2 * t) - Real.exp (-4 * t)) (Set.Ici 0) := by
    intro t ht
    have hge : 0 ≤ t := ht
    have hsub_nn : 0 ≤ Real.exp (-2 * t) - Real.exp (-4 * t) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    dsimp only
    rw [norm_mul, Complex.norm_exp, remark1_quadKernel_diag t, Complex.norm_real,
      Real.norm_of_nonneg hsub_nn]
    simp
  rw [setIntegral_congr_fun measurableSet_Ici hcongr,
    integral_sub (integrableOn_exp_neg_mul_Ici' (by norm_num : (0 : ℝ) < 2))
      (integrableOn_exp_neg_mul_Ici' (by norm_num : (0 : ℝ) < 4)),
    integral_exp_neg_mul_Ici (by norm_num : (0 : ℝ) < 2),
    integral_exp_neg_mul_Ici (by norm_num : (0 : ℝ) < 4)]
  norm_num

private lemma remark1_resolventMat {s : ℂ} (h1 : s + 1 ≠ 0) (h2 : s + 2 ≠ 0) :
    resolventMat remark1A s = Matrix.diagonal ![(s + 1)⁻¹, (s + 2)⁻¹] := by
  rw [resolventMat_def]
  have hM : s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - remark1A.map Complex.ofReal =
      Matrix.diagonal ![s + 1, s + 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [remark1A, Matrix.diagonal]
  rw [hM]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]

private lemma remark1_bivarTransferQuad_zero (ω : ℝ) :
    bivarTransferQuad remark1A remark1B remark1Mvec (Complex.I * (ω : ℂ))
      (Complex.I * ((0 : ℝ) : ℂ) - Complex.I * (ω : ℂ)) 0 (0, 0) =
      ((3 / ((1 + ω ^ 2) * (4 + ω ^ 2)) : ℝ) : ℂ) := by
  have hs1_1 : Complex.I * (ω : ℂ) + 1 ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this
  have hs1_2 : Complex.I * (ω : ℂ) + 2 ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this
  have hs2_eq : Complex.I * ((0 : ℝ) : ℂ) - Complex.I * (ω : ℂ) = -(Complex.I * (ω : ℂ)) := by
    simp
  have hs2_1 : -(Complex.I * (ω : ℂ)) + 1 ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this
  have hs2_2 : -(Complex.I * (ω : ℂ)) + 2 ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this
  rw [hs2_eq]
  have hrow := congr_fun (bivarTransferQuad_row_eq_vec remark1A remark1B remark1Mvec
    (Complex.I * (ω : ℂ)) (-(Complex.I * (ω : ℂ))) 0) (0, 0)
  rw [hrow, remark1_vtf_Mvec]
  simp only [Matrix.vec, stateTransferMat_def, remark1_resolventMat hs1_1 hs1_2,
    remark1_resolventMat hs2_1 hs2_2, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, Fin.sum_univ_two, Matrix.diagonal_apply, remark1B, remark1M₀,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  have h1 : (1 + (ω : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + ω ^ 2 by positivity).ne'
  have h4 : (4 + (ω : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 4 + ω ^ 2 by positivity).ne'
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  field_simp [hs1_1, hs1_2, hs2_1, hs2_2, h1, h4]
  ring_nf
  rw [Complex.I_sq, hI4]
  ring

private lemma remark1_integral_lower_bound :
    (11817 / 28900 : ℝ) ≤ ∫ ω : ℝ,
      vecNormSq (bivarTransferQuad remark1A remark1B remark1Mvec (Complex.I * (ω : ℂ))
        (Complex.I * ((0 : ℝ) : ℂ) - Complex.I * (ω : ℂ)) 0) := by
  let f : ℝ → ℝ := fun ω ↦ (3 / ((1 + ω ^ 2) * (4 + ω ^ 2))) ^ 2
  have hfeq : (fun ω : ℝ ↦ vecNormSq (bivarTransferQuad remark1A remark1B remark1Mvec
      (Complex.I * (ω : ℂ)) (Complex.I * ((0 : ℝ) : ℂ) - Complex.I * (ω : ℂ)) 0)) = f := by
    ext ω
    rw [vecNormSq_def, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
    rw [remark1_bivarTransferQuad_zero ω, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hfeq]
  have hf_cont : Continuous f := by
    refine Continuous.pow ?_ 2
    refine continuous_const.div ?_ (fun ω ↦ by positivity)
    exact (continuous_const.add (continuous_pow 2)).mul (continuous_const.add (continuous_pow 2))
  have hf_iint : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ hf_cont.intervalIntegrable a b
  have hf_int : Integrable f volume := by
    refine integrable_inv_one_add_sq.mono' hf_cont.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), inv_eq_one_div]
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ω, sq_nonneg (ω ^ 2)]
  have hle_full : (∫ ω in Set.Ioc (-1 : ℝ) 1, f ω) ≤ ∫ ω : ℝ, f ω :=
    setIntegral_le_integral hf_int (.of_forall fun _ ↦ sq_nonneg _)
  have hint_split : (∫ ω in Set.Ioc (-1 : ℝ) 1, f ω) =
      (∫ ω in (-1 : ℝ)..(-1 / 2 : ℝ), f ω) + (∫ ω in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f ω) +
        (∫ ω in (1 / 2 : ℝ)..(1 : ℝ), f ω) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hf_iint (-1) (1 / 2)) (hf_iint (1 / 2) 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf_iint (-1) (-1 / 2)) (hf_iint (-1 / 2) (1 / 2))]
  have h1 : (9 / 200 : ℝ) ≤ ∫ ω in (-1 : ℝ)..(-1 / 2 : ℝ), f ω := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ -1 / 2)
      intervalIntegrable_const (hf_iint (-1) (-1 / 2))
      (fun ω hω ↦ show (9 / 100 : ℝ) ≤ f ω by
        have hsq : ω ^ 2 ≤ 1 := by nlinarith [hω.1, hω.2]
        have hden : (1 + ω ^ 2) * (4 + ω ^ 2) ≤ 10 := by nlinarith
        have hfrac : (3 / 10 : ℝ) ≤ 3 / ((1 + ω ^ 2) * (4 + ω ^ 2)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        nlinarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have h2 : (2304 / 7225 : ℝ) ≤ ∫ ω in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f ω := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      intervalIntegrable_const (hf_iint (-1 / 2) (1 / 2))
      (fun ω hω ↦ show (2304 / 7225 : ℝ) ≤ f ω by
        have hsq : ω ^ 2 ≤ 1 / 4 := by nlinarith [hω.1, hω.2]
        have hden : (1 + ω ^ 2) * (4 + ω ^ 2) ≤ 85 / 16 := by nlinarith
        have hfrac : (48 / 85 : ℝ) ≤ 3 / ((1 + ω ^ 2) * (4 + ω ^ 2)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        nlinarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have h3 : (9 / 200 : ℝ) ≤ ∫ ω in (1 / 2 : ℝ)..(1 : ℝ), f ω := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
      intervalIntegrable_const (hf_iint (1 / 2) 1)
      (fun ω hω ↦ show (9 / 100 : ℝ) ≤ f ω by
        have hsq : ω ^ 2 ≤ 1 := by nlinarith [hω.1, hω.2]
        have hden : (1 + ω ^ 2) * (4 + ω ^ 2) ≤ 10 := by nlinarith
        have hfrac : (3 / 10 : ℝ) ≤ 3 / ((1 + ω ^ 2) * (4 + ω ^ 2)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        nlinarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  linarith

/-- **Remark 1 (`Hil26.tex:210-215`)**: the state-quadratic $L_2$-$L_2$ gain bound obtained in
Theorem 1 (`thm:central`, `timeL2Norm_quadStateOutput_le`) is in general not equal to the
$\mathcal{H}_\infty$-norm of the associated univariate transfer function
$$\|G\|_{\mathcal{H}_\infty} = \sup_{\Omega \in \mathbb{R}}
  \left\|\frac{1}{2\pi} \int_{-\infty}^\infty
    \widetilde{G}(i\omega, i\Omega - i\omega)\,\mathrm{d}\omega\right\|_2.$$
Witnessed by the Hurwitz system $A = \mathrm{diag}(-1, -2)$, $B = (1, 1)^T$,
$M_0 = \mathrm{diag}(1, -1)$ (symmetric), where $\|G\|_{\mathcal{H}_\infty} \le 1/4$ while the
Theorem 1 gain constant strictly exceeds $1/4$. -/
theorem remark1_thm1_bound_ne_assoc_hinfNorm :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (Mvec : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ),
      A.IsHurwitzStable ∧ (∀ i, (vtf (Mvec i)).IsSymm) ∧
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.sqrt (∑ i : Fin 1, sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
          vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
            (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i))) ≠
        sSup (Set.range fun Ω : ℝ ↦ spectralNorm (Matrix.of fun (i : Fin 1) (jk : Fin 1 × Fin 1) ↦
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ω : ℝ,
            bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
              (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i jk)) := by
  refine ⟨remark1A, remark1B, remark1Mvec, remark1A_isHurwitzStable, ?_, ?_⟩
  · intro i
    rw [remark1_vtf_Mvec]
    ext r c
    fin_cases r <;> fin_cases c <;> simp [remark1M₀]
  · set S : ℝ := sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
      vecNormSq (bivarTransferQuad remark1A remark1B remark1Mvec (Complex.I * (ω : ℂ))
        (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) 0))
    have hS_ge : (11817 / 28900 : ℝ) ≤ S :=
      remark1_integral_lower_bound.trans
        (le_csSup (bddAbove_range_integral_vecNormSq_bivarTransferQuad
          remark1A_isHurwitzStable remark1B remark1Mvec 0) ⟨0, rfl⟩)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi_pos
    have hlt_sq : ((1 / 4 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 < S := by
      rw [mul_pow, Real.sq_sqrt h2pi_pos.le]
      linarith
    have hlt_sqrt : (1 / 4 : ℝ) * Real.sqrt (2 * Real.pi) < Real.sqrt S := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (2 * Real.pi) by positivity)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    have hthm1_gt : (1 / 4 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt S := by
      rw [lt_inv_mul_iff₀ hsqrt_pos]
      linarith
    rw [Fin.sum_univ_one]
    exact ne_of_gt (remark1_assoc_hinfNorm_le.trans_lt hthm1_gt)

end Papers.arxiv_2607_00552
