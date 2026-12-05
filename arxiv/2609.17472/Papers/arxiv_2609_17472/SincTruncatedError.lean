module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See Papers/arxiv-2609.17472/README.md. -/

public import Papers.arxiv_2609_17472.SincQuadrature
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Truncated Sinc Quadrature $L^r$ and Sobolev Error Bounds for the Fractional Kernel
Truncated sinc quadrature $\widehat{k}_\gamma^{(h, M_-, M_+)}(t)$ of $k_\gamma(t) = t^{-\gamma}$,
explicit and existential $L^r(s, t)$ kernel and derivative error bounds, calibrated rates in
$h^{-1}$ and $\sqrt{N - 3}$, Hurst rate symmetry, node scaling, and right-rectangle $L^r$ bounds.
## Source correspondence
Corneille, Kirchner, and Pezzoli Frigerio (`arXiv:2609.17472v1`), Subsections 4.2 and 6.1
(`\label{eq:sinc_quad_kernel}`, `\label{thm:error_bound_Lr_general_gamma}`, `\label{eq:sinc_coef}`,
`\label{item:thm:error_bound_Lr_general_gamma-i}`, `\label{rmk:type_of_parameters}`,
`\label{item:thm:error_bound_Lr_general_gamma-ii}`, `\label{eq:sinc_quad_kernel-cali}`,
`\label{item:thm:error_bound_Lr_general_gamma-iii}`, `\label{eq:num_def_h_n}`,
`\label{rmk:quadrature_error_fixed_total_nodes}`). -/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_17472
open Filter MeasureTheory Set intervalIntegral
open Real (exp sin Gamma sqrt)
open scoped ENNReal Topology Real
private abbrev memLpIoo (r s t : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f (ENNReal.ofReal r) (volume.restrict (Ioo s t))
private abbrev lpNormIoo (r s t : ℝ) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal
private abbrev stripPref (γ h₀ δ : ℝ) : ℝ :=
  2 * (sin (δ / (2 * π))) ^ (-γ) / (1 - exp (-(π ^ 2 - δ) / h₀))
private lemma integrableOn_norm_rpow_of_memLpIoo {f : ℝ → ℝ} {r a b : ℝ} (hr : 0 < r)
    (hf : memLpIoo r a b f) : IntegrableOn (fun u ↦ ‖f u‖ ^ r) (Ioo a b) volume :=
  ENNReal.toReal_ofReal hr.le ▸ hf.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
private lemma lpNormIoo_eq_rpow_integral {f : ℝ → ℝ} {r a b : ℝ} (hr : 0 < r)
    (hf : memLpIoo r a b f) : lpNormIoo r a b f = (∫ u in Ioo a b, ‖f u‖ ^ r) ^ r⁻¹ := by
  dsimp only [lpNormIoo]; rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
/-! ### Truncated sinc quadrature approximation of $k_\gamma$ -/
/-- Truncated sinc quadrature $\widehat{k}_\gamma^{(h, M_-, M_+)}(t)$ of $k_\gamma(t)$. -/
def sincFracQuad (γ h : ℝ) (M_neg M_pos : ℕ) (t : ℝ) : ℝ :=
  h * ∑ ℓ ∈ Finset.Icc (-(M_neg : ℤ)) (M_pos : ℤ), sincFracIntegrand γ t (ℓ * h)
theorem sincFracQuad_def (γ h : ℝ) (M_neg M_pos : ℕ) (t : ℝ) : sincFracQuad γ h M_neg M_pos t =
    h * ∑ ℓ ∈ Finset.Icc (-(M_neg : ℤ)) (M_pos : ℤ), sincFracIntegrand γ t (ℓ * h) := rfl
/-- Exponential-sum form of `sincFracQuad`. -/
@[simp, grind =] theorem sincFracQuad_eq_sum_exp (γ h : ℝ) (M_neg M_pos : ℕ) (t : ℝ) :
    sincFracQuad γ h M_neg M_pos t = (h / Gamma γ) * ∑ ℓ ∈ Finset.Icc (-(M_neg : ℤ)) (M_pos : ℤ),
      exp (-t * exp (ℓ * h)) * exp (γ * (ℓ * h)) := by
  simp only [sincFracQuad_def, sincFracIntegrand_apply, Real.exp_add, ← Finset.mul_sum,
    div_eq_mul_inv, mul_assoc]
/-- Strict positivity of `sincFracQuad γ h M_neg M_pos t` for $\gamma > 0$ and $h > 0$. -/
theorem sincFracQuad_pos {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (M_neg M_pos : ℕ) (t : ℝ) :
    0 < sincFracQuad γ h M_neg M_pos t :=
  mul_pos hh (Finset.sum_pos (fun ℓ _ ↦ sincFracIntegrand_pos hγ t (ℓ * h)) ⟨0, by simp⟩)
/-- Antitonicity of `sincFracQuad γ h M_neg M_pos` on $(0, \infty)$ for $\gamma > 0$, $h \ge 0$. -/
theorem sincFracQuad_antitoneOn {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (M_neg M_pos : ℕ) :
    AntitoneOn (sincFracQuad γ h M_neg M_pos) (Ioi 0) := fun _ _ _ _ _ ↦ by
  rw [sincFracQuad_def, sincFracQuad_def]; refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun ℓ _ ↦ ?_) hh; rw [sincFracIntegrand_apply, sincFracIntegrand_apply]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.exp_pos ((ℓ : ℝ) * h)]))
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le)
/-- Continuity of `sincFracQuad γ h M_neg M_pos` on $\mathbb{R}$. -/
theorem continuous_sincFracQuad (γ h : ℝ) (M_neg M_pos : ℕ) :
    Continuous (sincFracQuad γ h M_neg M_pos) := by
  unfold sincFracQuad; simp only [sincFracIntegrand_apply]; fun_prop
/-- `sincFracQuad γ h M_neg M_pos` belongs to $L^p(s, t)$ for all $p \in [0, \infty]$ and $s, t$. -/
theorem memLp_sincFracQuad_Ioo (γ h : ℝ) (M_neg M_pos : ℕ) (p : ℝ≥0∞) (s t : ℝ) :
    MemLp (sincFracQuad γ h M_neg M_pos) p (volume.restrict (Ioo s t)) :=
  (memLp_finsetSum (Finset.Icc (-(M_neg : ℤ)) (M_pos : ℤ)) fun ℓ _ ↦
    memLp_sincFracIntegrand_Ioo γ (ℓ * h) p s t).const_mul h
/-- Time derivative $\partial_t g_\gamma(t, x) = -\gamma g_{\gamma + 1}(t, x)$ for $\gamma > 0$. -/
theorem hasDerivAt_sincFracIntegrand_left {γ : ℝ} (hγ : 0 < γ) (t x : ℝ) :
    HasDerivAt (fun u ↦ sincFracIntegrand γ u x) (-γ * sincFracIntegrand (γ + 1) t x) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ (Gamma γ)⁻¹ * exp (-u * exp x + γ * x))
      ((Gamma γ)⁻¹ * (exp (-t * exp x + γ * x) * (-exp x))) t := by
    simpa using ((((hasDerivAt_id t).neg.mul_const (exp x)).add_const (γ * x)).exp).const_mul _
  refine hd.congr_deriv ?_; rw [sincFracIntegrand_apply, Real.Gamma_add_one hγ.ne',
    show -t * exp x + (γ + 1) * x = (-t * exp x + γ * x) + x by ring]
  simp only [Real.exp_add]; field_simp [hγ.ne', (Real.Gamma_pos_of_pos hγ).ne']
/-- Exact derivative $(\widehat{k}_\gamma)'(t) = -\gamma \widehat{k}_{\gamma + 1}(t)$. -/
theorem hasDerivAt_sincFracQuad {γ : ℝ} (hγ : 0 < γ) (h : ℝ) (M_neg M_pos : ℕ) (t : ℝ) :
    HasDerivAt (sincFracQuad γ h M_neg M_pos) (-γ * sincFracQuad (γ + 1) h M_neg M_pos t) t :=
  ((HasDerivAt.fun_sum (u := Finset.Icc (-(M_neg : ℤ)) (M_pos : ℤ))
    fun ℓ _ ↦ hasDerivAt_sincFracIntegrand_left hγ t (ℓ * h)).const_mul h).congr_deriv
    (by rw [sincFracQuad_def, ← Finset.mul_sum]; ring)
/-- Classical derivative of $k_\gamma - \widehat{k}_\gamma^{(h, M_-, M_+)}$ on $(0, \infty)$. -/
theorem hasDerivAt_fracPowerKernel_sub_sincFracQuad {γ : ℝ} (hγ : 0 < γ) (h : ℝ) (M_neg M_pos : ℕ)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u)
      (-γ * t ^ (-(γ + 1)) + γ * sincFracQuad (γ + 1) h M_neg M_pos t) t :=
  ((hasDerivAt_fracPowerKernel γ ht).sub (hasDerivAt_sincFracQuad hγ h M_neg M_pos t)).congr_deriv
    (by rw [fracPowerKernel_apply]; ring)
/-- Pointwise `deriv` of `fracPowerKernel γ - sincFracQuad γ h M_neg M_pos` on $(0, \infty)$. -/
theorem deriv_fracPowerKernel_sub_sincFracQuad {γ : ℝ} (hγ : 0 < γ) (h : ℝ) (M_neg M_pos : ℕ)
    {t : ℝ} (ht : 0 < t) : deriv (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u) t =
      -γ * (fracPowerKernel (γ + 1) t - sincFracQuad (γ + 1) h M_neg M_pos t) := by
  rw [(hasDerivAt_fracPowerKernel_sub_sincFracQuad hγ h M_neg M_pos ht).deriv,
    fracPowerKernel_apply]; ring
/-! ### Truncated $L^r(s, t)$ and Sobolev error bounds -/
private abbrev sincDiff (γ h : ℝ) (M_neg M_pos : ℕ) (u : ℝ) : ℝ :=
  fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u
private abbrev sincPosNode (γ h : ℝ) (M n : ℕ) (u : ℝ) : ℝ :=
  sincFracIntegrand γ u (((M + 1 + n : ℕ) : ℝ) * h)
private abbrev sincNegNode (γ h : ℝ) (M n : ℕ) (u : ℝ) : ℝ :=
  sincFracIntegrand γ u (-((M + 1 + n : ℕ) : ℝ) * h)
private lemma sincFracQuad_add_sub_eq (γ h : ℝ) (M_neg M_pos K : ℕ) (u : ℝ) :
    sincFracQuad γ h (M_neg + K) (M_pos + K) u - sincFracQuad γ h M_neg M_pos u =
      h * (∑ n ∈ Finset.range K, sincNegNode γ h M_neg n u) +
        h * ∑ n ∈ Finset.range K, sincPosNode γ h M_pos n u := by
  induction K with
  | zero => simp
  | succ d ih =>
    have hset : Finset.Icc (-((M_neg + (d + 1) : ℕ) : ℤ)) ((M_pos + (d + 1) : ℕ) : ℤ) =
        insert (-((M_neg + 1 + d : ℕ) : ℤ)) (insert ((M_pos + 1 + d : ℕ) : ℤ)
          (Finset.Icc (-((M_neg + d : ℕ) : ℤ)) ((M_pos + d : ℕ) : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [sincFracQuad_def γ h (M_neg + (d + 1)), hset, Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp), Finset.sum_range_succ, Finset.sum_range_succ]
    rw [sincFracQuad_def γ h (M_neg + d)] at ih; dsimp only [sincNegNode, sincPosNode] at ih ⊢
    push_cast at ih ⊢; linarith [ih]
private lemma memLp_and_lpNorm_le_of_ae_le {p : ℝ≥0∞} {μ : Measure ℝ} {f g : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hg : MemLp g p μ) (hf : AEStronglyMeasurable f μ)
    (hle : ∀ᵐ u ∂μ, ‖f u‖ ≤ ‖C * g u‖) :
    MemLp f p μ ∧ (eLpNorm f p μ).toReal ≤ C * (eLpNorm g p μ).toReal := by
  refine ⟨(hg.const_mul C).mono hf hle, (ENNReal.toReal_mono (hg.const_mul C).eLpNorm_ne_top
    (eLpNorm_mono_ae hf hle)).trans_eq ?_⟩
  simpa [toReal_eLpNorm, Pi.smul_def, Real.norm_of_nonneg hC] using lpNorm_const_smul C g μ (p := p)
private lemma sin_and_one_sub_exp_pos {δ h₀ : ℝ} (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh₀ : 0 < h₀) :
    0 < sin (δ / (2 * π)) ∧ 0 < 1 - exp (-(π ^ 2 - δ) / h₀) := by
  refine ⟨Real.sin_pos_of_pos_of_lt_pi (div_pos hδ.1 (by positivity))
    ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [hδ.2, Real.pi_pos])), ?_⟩
  rw [sub_pos, Real.exp_lt_one_iff, show -(π ^ 2 - δ) / h₀ = -((π ^ 2 - δ) / h₀) by ring]
  exact neg_lt_zero.mpr (div_pos (sub_pos.mpr hδ.2) hh₀)
private lemma sub_rpow_one_div_le_T {T r s t : ℝ} (β : ℝ) (hT : 0 < T) (hr : 0 < r)
    (hβ : β ≤ 1 / r) (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (t - s) ^ (1 / r) ≤ T ^ (1 / r - β) * (t - s) ^ β := by
  rcases hst.eq_or_lt with rfl | hlt
  · rw [sub_self, Real.zero_rpow (one_div_pos.mpr hr).ne']; positivity
  · conv_lhs => rw [show (1 / r : ℝ) = (1 / r - β) + β by ring, Real.rpow_add (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr hst) (by linarith)
      (sub_nonneg.mpr hβ)) (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
private lemma rpow_sub_le_T_mul_rpow {T r α β s t : ℝ} (hT : 0 < T) (hr : 1 ≤ r)
    (hα : α ∈ Icc 0 (1 / r)) (hα_lt : r * α < 1) (hβ : β ∈ Icc 0 (1 / r - α))
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) : memLpIoo r s t (fun u : ℝ ↦ u ^ (-α)) ∧
      lpNormIoo r s t (fun u : ℝ ↦ u ^ (-α)) ≤
        (1 - r * α) ^ (-1 / r) * T ^ (1 / r - α - β) * (t - s) ^ β := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr; have h1mrα : 0 < 1 - r * α := sub_pos.mpr hα_lt
  rcases hst.eq_or_lt with rfl | hst_lt
  · refine ⟨by simp [memLpIoo], ?_⟩; simp only [lpNormIoo, Ioo_self, Measure.restrict_empty,
      eLpNorm_measure_zero, ENNReal.toReal_zero]; positivity
  have hnorm_ae : (fun u : ℝ ↦ ‖u ^ (-α)‖ ^ r) =ᵐ[volume.restrict (Ioo s t)]
      fun u : ℝ ↦ u ^ (-r * α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; rw [Real.norm_of_nonneg
      (Real.rpow_nonneg (hs0.trans_lt hu.1).le _), ← Real.rpow_mul (hs0.trans_lt hu.1).le]
    congr 1; ring
  have hmem : memLpIoo r s t (fun u : ℝ ↦ u ^ (-α)) := by
    rw [memLpIoo, ← integrable_norm_rpow_iff (((continuousOn_id' (Ioo s t)).rpow_const fun _ hx ↦
      Or.inl (hs0.trans_lt hx.1).ne').aestronglyMeasurable measurableSet_Ioo) (by positivity)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr_pos.le]
    exact (((integrableOn_Ioo_rpow_iff (hs0.trans_lt hst_lt)).2 (by linarith)).mono_set
      (Ioo_subset_Ioo_left hs0)).congr_fun_ae hnorm_ae.symm
  refine ⟨hmem, ?_⟩; rw [lpNormIoo_eq_rpow_integral hr_pos hmem, integral_congr_ae hnorm_ae,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hst,
    integral_rpow (Or.inl (by linarith : -1 < -r * α)), show -r * α + 1 = 1 - r * α by ring]
  have hsub_le : t ^ (1 - r * α) - s ^ (1 - r * α) ≤ (t - s) ^ (1 - r * α) := (by
    have h := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hst) hs0 h1mrα.le
      (by linarith [mul_nonneg hr_pos.le hα.1]); rw [sub_add_cancel] at h; linarith)
  have hts_pos : 0 < t - s := sub_pos.mpr hst_lt; refine (Real.rpow_le_rpow (div_nonneg
    (sub_nonneg.mpr (Real.rpow_le_rpow hs0 hst h1mrα.le)) h1mrα.le)
    (div_le_div_of_nonneg_right hsub_le h1mrα.le) (inv_nonneg.mpr hr_pos.le)).trans ?_
  rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hts_pos.le _) (inv_nonneg.mpr h1mrα.le),
    ← Real.rpow_mul hts_pos.le, Real.inv_rpow h1mrα.le, ← Real.rpow_neg h1mrα.le,
    show (1 - r * α) * r⁻¹ = (1 / r - α - β) + β by field_simp [hr_pos.ne']; ring,
    Real.rpow_add hts_pos]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hts_pos.le (by linarith : t - s ≤ T) (sub_nonneg.mpr hβ.2))
      (Real.rpow_nonneg hts_pos.le _)) (by positivity)).trans_eq
      (by rw [show -r⁻¹ = -1 / r by ring]; ring)
private lemma add_three_mul_le {a₁ a₂ a₃ c₁ c₂ c₃ E₁ E₂ E₃ W : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hW : 0 ≤ W) (h1 : a₁ ≤ c₁ * E₁ * W) (h2 : a₂ ≤ c₂ * E₂ * W)
    (h3 : a₃ ≤ c₃ * E₃ * W) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hE₃ : 0 ≤ E₃) :
    a₁ + (a₂ + a₃) ≤ (c₁ + c₂ + c₃) * (E₁ + E₂ + E₃) * W := by
  nlinarith [mul_nonneg (mul_nonneg hc₁ hE₂) hW, mul_nonneg (mul_nonneg hc₁ hE₃) hW,
    mul_nonneg (mul_nonneg hc₂ hE₁) hW, mul_nonneg (mul_nonneg hc₂ hE₃) hW,
    mul_nonneg (mul_nonneg hc₃ hE₁) hW, mul_nonneg (mul_nonneg hc₃ hE₂) hW]
private lemma three_term_sinc_error_Lr_le {γ h₀ h r δ s t : ℝ} (hγ : 0 < γ)
    (hh : h ∈ Ioc 0 h₀) (hr : 1 ≤ r) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (M_neg M_pos : ℕ) (hk_mem : memLpIoo r s t (fracPowerKernel γ))
    (hpos_sum : Summable (fun n : ℕ ↦ lpNormIoo r s t (sincPosNode γ h M_pos n))) :
    memLpIoo r s t (sincDiff γ h M_neg M_pos) ∧ lpNormIoo r s t (sincDiff γ h M_neg M_pos) ≤
      stripPref γ h₀ δ * exp (-(π ^ 2 - δ) / h) * lpNormIoo r s t (fracPowerKernel γ) +
      ((Gamma (γ + 1))⁻¹ * exp (-γ * (M_neg : ℝ) * h) * (t - s) ^ (1 / r) +
        h * ∑' n : ℕ, lpNormIoo r s t (sincPosNode γ h M_pos n)) := by
  set μ : Measure ℝ := volume.restrict (Ioo s t); set p : ℝ≥0∞ := ENNReal.ofReal r
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hr; obtain ⟨_, hden0⟩ :=
    sin_and_one_sub_exp_pos hδ (hh.1.trans_le hh.2)
  have hq_mem := memLp_sincFracQuad_Ioo γ h M_neg M_pos p s t; refine ⟨hk_mem.sub hq_mem, ?_⟩
  have hneg := sinc_tail_neg_eLpNorm_le hγ hh.1 hr ⟨hs0, hst⟩ M_neg
  have hpart : ∀ (x : ℕ → ℝ) (K : ℕ),
      Summable (fun n ↦ (eLpNorm (fun u ↦ sincFracIntegrand γ u (x n)) p μ).toReal) →
      lpNorm (fun u ↦ h * ∑ n ∈ Finset.range K, sincFracIntegrand γ u (x n)) p μ ≤
        h * ∑' n, (eLpNorm (fun u ↦ sincFracIntegrand γ u (x n)) p μ).toReal := fun x K hs ↦ by
    have hc : lpNorm (fun u ↦ h * ∑ n ∈ Finset.range K, sincFracIntegrand γ u (x n)) p μ =
        h * lpNorm (∑ n ∈ Finset.range K, fun u ↦ sincFracIntegrand γ u (x n)) p μ := by
      simpa [Pi.smul_def, Finset.sum_apply, Real.norm_of_nonneg hh.1.le] using
        lpNorm_const_smul h (∑ n ∈ Finset.range K, fun u ↦ sincFracIntegrand γ u (x n)) μ (p := p)
    exact hc ▸ mul_le_mul_of_nonneg_left ((lpNorm_sum_le
      (fun _ _ ↦ memLp_sincFracIntegrand_Ioo γ _ p s t) hp1).trans
      (Summable.sum_le_tsum (Finset.range K) (fun _ _ ↦ ENNReal.toReal_nonneg) hs)) hh.1.le
  set tail : ℝ → ℝ := fun u ↦ (h * ∑' ℓ : ℤ, sincFracIntegrand γ u (ℓ * h)) -
    sincFracQuad γ h M_neg M_pos u
  set B : ℝ := (Gamma (γ + 1))⁻¹ * exp (-γ * (M_neg : ℝ) * h) * (t - s) ^ (1 / r) +
    h * ∑' n : ℕ, lpNormIoo r s t (sincPosNode γ h M_pos n)
  have hB_nn : 0 ≤ B := add_nonneg (by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < γ + 1); have := sub_nonneg.mpr hst; positivity)
    (mul_nonneg hh.1.le (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg))
  have hF_mem (K : ℕ) : MemLp (sincFracQuad γ h (M_neg + K) (M_pos + K) -
      sincFracQuad γ h M_neg M_pos) p μ := (memLp_sincFracQuad_Ioo _ _ _ _ _ _ _).sub hq_mem
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun K ↦ (sincFracQuad γ h (M_neg + K) (M_pos + K) -
      sincFracQuad γ h M_neg M_pos) u) atTop (𝓝 (tail u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (((summable_sincFracIntegrand hγ hh.1 (hs0.trans_lt hu.1)).hasSum.comp
      (tendsto_atTop_atTop.mpr fun S ↦ ⟨S.sup Int.natAbs, fun _ _ _ hz ↦ Finset.mem_Icc.mpr <| by
        have := Finset.le_sup (f := Int.natAbs) hz; omega⟩)).const_mul h).sub_const _
  have he : eLpNorm tail p μ ≤ ENNReal.ofReal B := Lp.eLpNorm_le_of_ae_tendsto
    (Eventually.of_forall fun K ↦ ENNReal.ofReal_toReal (hF_mem K).eLpNorm_ne_top ▸
      ENNReal.ofReal_le_ofReal (by
        have heq : sincFracQuad γ h (M_neg + K) (M_pos + K) - sincFracQuad γ h M_neg M_pos =
            (fun u ↦ h * ∑ n ∈ Finset.range K, sincNegNode γ h M_neg n u) +
              fun u ↦ h * ∑ n ∈ Finset.range K, sincPosNode γ h M_pos n u :=
          funext fun u ↦ sincFracQuad_add_sub_eq γ h M_neg M_pos K u
        rw [toReal_eLpNorm, heq]; exact (lpNorm_add_le ((memLp_finsetSum (Finset.range K) fun n _ ↦
          memLp_sincFracIntegrand_Ioo γ _ p s t).const_mul h)
          hp1).trans (add_le_add ((hpart _ K hneg.1).trans hneg.2) (hpart _ K hpos_sum))))
    (fun K ↦ (hF_mem K).aestronglyMeasurable)
    (aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦ (hF_mem K).aestronglyMeasurable) hlim) hlim
  have htail_mem : MemLp tail p μ := he.trans_lt ENNReal.ofReal_lt_top
  have htail_bd := (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal hB_nn); set A : ℝ := stripPref γ h₀ δ * exp (-(π ^ 2 - δ) / h)
  have hA_nn : 0 ≤ A := (by dsimp [A, stripPref]; positivity)
  set aliasErr : ℝ → ℝ := fun u ↦ fracPowerKernel γ u - h * ∑' ℓ : ℤ, sincFracIntegrand γ u (ℓ * h)
  have halias_meas : AEStronglyMeasurable aliasErr μ :=
    (show aliasErr = sincDiff γ h M_neg M_pos - tail by
      ext u; dsimp [sincDiff, aliasErr, tail]; ring) ▸
      ((hk_mem.sub hq_mem).sub htail_mem).aestronglyMeasurable
  have halias := memLp_and_lpNorm_le_of_ae_le hA_nn hk_mem halias_meas <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; have hu_pos := hs0.trans_lt hu.1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hA_nn (fracPowerKernel_pos γ hu_pos).le)]
    refine (abs_fracPowerKernel_sub_tsum_sincFracIntegrand_le hγ hh.1 hδ hu_pos).trans ?_
    have hexp_le : exp (-(π ^ 2 - δ) / h) ≤ exp (-(π ^ 2 - δ) / h₀) := Real.exp_le_exp.mpr <| by
      rw [show -(π ^ 2 - δ) / h = -((π ^ 2 - δ) / h) by ring,
        show -(π ^ 2 - δ) / h₀ = -((π ^ 2 - δ) / h₀) by ring, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sub_pos.mpr hδ.2).le hh.1 hh.2
    have hdiv_le : exp (-(π ^ 2 - δ) / h) / (1 - exp (-(π ^ 2 - δ) / h)) ≤
        exp (-(π ^ 2 - δ) / h) / (1 - exp (-(π ^ 2 - δ) / h₀)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hden0 (by linarith)
    dsimp [A, stripPref]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le
      (by positivity)) (Real.rpow_nonneg hu_pos.le _)).trans_eq (by ring)
  have htri := lpNorm_add_le halias.1 (g := tail) hp1; simp only [← toReal_eLpNorm] at htri
  dsimp only [lpNormIoo]; rw [show sincDiff γ h M_neg M_pos = aliasErr + tail by
    ext u; dsimp [sincDiff, aliasErr, tail]; ring]; exact htri.trans (add_le_add halias.2 htail_bd)
private lemma sinc_trunc_error_core {T γ h₀ r β ε α_pos c₃ δ h t s : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hh : h ∈ Ioc 0 h₀) (hr : 1 ≤ r) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hεγ : ε ≤ γ)
    (hγe : r * (γ - ε) < 1) (hβ : β ∈ Icc 0 (1 / r - (γ - ε))) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) (hc₃ : 0 ≤ c₃) (M_neg M_pos : ℕ)
    (h_ker : ∀ u ∈ Ioo s t, u ^ (-γ) ≤ s ^ (-ε) * u ^ (-(γ - ε))) (hsT : 1 ≤ T ^ ε * s ^ (-ε))
    (hpos : Summable (fun n : ℕ ↦ lpNormIoo r s t (sincPosNode γ h M_pos n)) ∧
      h * ∑' n : ℕ, lpNormIoo r s t (sincPosNode γ h M_pos n) ≤
        c₃ * exp (-α_pos * (M_pos : ℝ) * h) * (s ^ (-ε) * (t - s) ^ β)) :
    memLpIoo r s t (sincDiff γ h M_neg M_pos) ∧ lpNormIoo r s t (sincDiff γ h M_neg M_pos) ≤
      (stripPref γ h₀ δ * T ^ (1 / r - γ + ε - β) * (1 - r * γ + r * ε) ^ (-1 / r) +
        T ^ (1 / r + ε - β) / Gamma (γ + 1) + c₃) *
      (exp (-(π ^ 2 - δ) / h) + exp (-γ * (M_neg : ℝ) * h) + exp (-α_pos * (M_pos : ℝ) * h)) *
      s ^ (-ε) * (t - s) ^ β := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr; have h1mr : 0 < 1 - r * γ + r * ε := by linarith
  obtain ⟨_, _⟩ := sin_and_one_sub_exp_pos hδ (hh.1.trans_le hh.2)
  have hrpow := rpow_sub_le_T_mul_rpow hT hr ⟨sub_nonneg.mpr hεγ,
    (le_div_iff₀ hr_pos).mpr (by linarith [hγe])⟩ hγe hβ hs0 hst htT
  have hk := memLp_and_lpNorm_le_of_ae_le (f := fracPowerKernel γ) (Real.rpow_nonneg hs0 (-ε))
      hrpow.1 (((continuousOn_id' (Ioo s t)).rpow_const fun _ hx ↦
        Or.inl (hs0.trans_lt hx.1).ne').aestronglyMeasurable measurableSet_Ioo) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; have hu_pos := hs0.trans_lt hu.1
    rw [fracPowerKernel_apply, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0 _) (Real.rpow_nonneg hu_pos.le _))]
    exact h_ker u hu
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < γ + 1)
  have h3 := three_term_sinc_error_Lr_le hγ hh hr hδ hs0 hst M_neg M_pos hk.1 hpos.1
  refine ⟨h3.1, (h3.2.trans (add_three_mul_le
      (c₁ := stripPref γ h₀ δ * T ^ (1 / r - γ + ε - β) * (1 - r * γ + r * ε) ^ (-1 / r))
      (c₂ := T ^ (1 / r + ε - β) / Gamma (γ + 1)) (c₃ := c₃) (W := s ^ (-ε) * (t - s) ^ β)
      (E₁ := exp (-(π ^ 2 - δ) / h)) (E₂ := exp (-γ * (M_neg : ℝ) * h))
      (E₃ := exp (-α_pos * (M_pos : ℝ) * h)) (by dsimp [stripPref]; positivity) (by positivity) hc₃
      (mul_nonneg (Real.rpow_nonneg hs0 _) (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
      ?_ ?_ hpos.2 (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq (by ring)⟩
  · exact (mul_le_mul_of_nonneg_left (hk.2.trans (mul_le_mul_of_nonneg_left hrpow.2
      (Real.rpow_nonneg hs0 _))) (by dsimp [stripPref]; positivity)).trans_eq (by
        rw [show 1 - r * (γ - ε) = 1 - r * γ + r * ε by ring,
          show 1 / r - (γ - ε) - β = 1 / r - γ + ε - β by ring]; ring)
  · refine (mul_le_mul_of_nonneg_left (sub_rpow_one_div_le_T β hT hr_pos (by linarith [hβ.2, hεγ])
      hs0 hst htT) (by positivity)).trans ((le_mul_of_one_le_right
        (by have := sub_nonneg.mpr hst; positivity) hsT).trans_eq ?_)
    rw [show 1 / r + ε - β = (1 / r - β) + ε by ring, Real.rpow_add hT, div_eq_mul_inv]; ring
/-- Explicit constant $c'$ in the $L^r(s, t)$ truncated sinc error bound on $(0, t]$. -/
def sincErrorConstI (T γ h₀ r β_tilde ε δ : ℝ) : ℝ :=
  (2 * (sin (δ / (2 * π))) ^ (-γ) / (1 - exp (-(π ^ 2 - δ) / h₀))) * T ^ (1 / r - γ + ε - β_tilde) *
    (1 - r * γ + r * ε) ^ (-1 / r) + T ^ (1 / r + ε - β_tilde) / Gamma (γ + 1) +
    ε ^ ε * exp (-ε) / ((1 / r - γ - β_tilde + ε) * Gamma γ)
@[simp, grind =] theorem sincErrorConstI_def (T γ h₀ r β_tilde ε δ : ℝ) :
    sincErrorConstI T γ h₀ r β_tilde ε δ = (2 * (sin (δ / (2 * π))) ^ (-γ) /
      (1 - exp (-(π ^ 2 - δ) / h₀))) * T ^ (1 / r - γ + ε - β_tilde) *
      (1 - r * γ + r * ε) ^ (-1 / r) + T ^ (1 / r + ε - β_tilde) / Gamma (γ + 1) +
      ε ^ ε * exp (-ε) / ((1 / r - γ - β_tilde + ε) * Gamma γ) := rfl
/-- Strict positivity of `sincErrorConstI` under the parameter domain of the $s > 0$ bound. -/
theorem sincErrorConstI_pos {T γ h₀ r β_tilde ε δ : ℝ} (hT : 0 < T) (hγ : 0 < γ) (hh₀ : 0 < h₀)
    (hr : 1 ≤ r) (hβ : β_tilde ∈ Ico 0 (1 / r)) (hε : ε ∈ Ioc (max 0 (γ + β_tilde - 1 / r)) γ)
    (hδ : δ ∈ Ioo 0 (π ^ 2)) : 0 < sincErrorConstI T γ h₀ r β_tilde ε δ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr; have hε_pos := (le_max_left 0 _).trans_lt hε.1
  have hα_pos : 0 < 1 / r - γ - β_tilde + ε := by linarith [(le_max_right 0 _).trans_lt hε.1]
  have h1mr : 0 < 1 - r * γ + r * ε := by
    nlinarith [mul_lt_mul_of_pos_left hα_pos hr_pos, mul_one_div_cancel hr_pos.ne', hβ.1]
  obtain ⟨_, _⟩ := sin_and_one_sub_exp_pos hδ hh₀; have := Real.Gamma_pos_of_pos hγ
  have := Real.Gamma_pos_of_pos (by linarith : 0 < γ + 1); rw [sincErrorConstI_def]; positivity
/-- Explicit $L^r(s, t)$ error bound on $(0, t]$ for general $\gamma > 0$. -/
theorem sinc_trunc_error_Lr_Ioc_explicit {T γ h₀ r β_tilde ε δ h t s : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hr : 1 ≤ r) (hβ : β_tilde ∈ Ico 0 (1 / r)) (hε : ε ∈ Ioc (max 0 (γ + β_tilde - 1 / r)) γ)
    (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh : h ∈ Ioc 0 h₀) (M_neg M_pos : ℕ) (ht : t ∈ Ioc 0 T)
    (hs : s ∈ Ioc 0 t) : MemLp (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u)
      (ENNReal.ofReal r) (volume.restrict (Ioo s t)) ∧
    (eLpNorm (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u)
      (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤
      sincErrorConstI T γ h₀ r β_tilde ε δ * (exp (-(π ^ 2 - δ) / h) + exp (-γ * (M_neg : ℝ) * h) +
        exp (-(1 / r - γ - β_tilde + ε) * (M_pos : ℝ) * h)) * s ^ (-ε) * (t - s) ^ β_tilde := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr; have hG := Real.Gamma_pos_of_pos hγ
  have hε_pos := (le_max_left 0 _).trans_lt hε.1
  have hα_pos : 0 < 1 / r - γ - β_tilde + ε := by linarith [(le_max_right 0 _).trans_lt hε.1]
  have hγe : r * (γ - ε) < 1 := by
    nlinarith [mul_lt_mul_of_pos_left hα_pos hr_pos, mul_one_div_cancel hr_pos.ne', hβ.1]
  have hpos := sinc_tail_pos_eLpNorm_le_of_pos hγ hh.1 hr hs ⟨hβ.1, hβ.2.le⟩ hε.1 M_pos
  have hc := sinc_trunc_error_core (α_pos := 1 / r - γ - β_tilde + ε)
    (c₃ := ε ^ ε * exp (-ε) / ((1 / r - γ - β_tilde + ε) * Gamma γ)) hT hγ hh hr hδ hε.2 hγe
    ⟨hβ.1, by linarith⟩ hs.1.le hs.2 ht.2 (by positivity) M_neg M_pos
    (fun u hu ↦ by
      rw [show -γ = -ε + -(γ - ε) by ring, Real.rpow_add (hs.1.trans hu.1)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hs.1 hu.1.le
        (neg_nonpos.mpr hε_pos.le)) (Real.rpow_nonneg (hs.1.trans hu.1).le _))
    (by rw [← Real.rpow_zero s, ← add_neg_cancel ε, Real.rpow_add hs.1]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.1.le (hs.2.trans ht.2) hε_pos.le)
          (Real.rpow_nonneg hs.1.le _)) ⟨hpos.1, hpos.2.trans_eq (by ring)⟩
  exact ⟨hc.1, hc.2.trans_eq (by rw [sincErrorConstI_def])⟩
/-- Existential $L^r(s, t)$ error bound on $(0, t]$ for general $\gamma > 0$. -/
theorem exists_sinc_trunc_error_Lr_Ioc_le {T γ h₀ r β_tilde ε δ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hh₀ : 0 < h₀) (hr : 1 ≤ r) (hβ : β_tilde ∈ Ico 0 (1 / r))
    (hε : ε ∈ Ioc (max 0 (γ + β_tilde - 1 / r)) γ) (hδ : δ ∈ Ioo 0 (π ^ 2)) :
    ∃ c' > 0, ∀ ⦃h : ℝ⦄, h ∈ Ioc 0 h₀ → ∀ (M_neg M_pos : ℕ) ⦃t : ℝ⦄, t ∈ Ioc 0 T → ∀ ⦃s : ℝ⦄,
      s ∈ Ioc 0 t → MemLp (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u)
        (ENNReal.ofReal r) (volume.restrict (Ioo s t)) ∧
      (eLpNorm (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u)
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤ c' * (exp (-(π ^ 2 - δ) / h) +
          exp (-γ * (M_neg : ℝ) * h) + exp (-(1 / r - γ - β_tilde + ε) * (M_pos : ℝ) * h)) *
          s ^ (-ε) * (t - s) ^ β_tilde :=
  ⟨sincErrorConstI T γ h₀ r β_tilde ε δ, sincErrorConstI_pos hT hγ hh₀ hr hβ hε hδ,
    fun {_} hh M N {_} ht {_} hs ↦ sinc_trunc_error_Lr_Ioc_explicit hT hγ hr hβ hε hδ hh M N ht hs⟩
/-- Explicit constant $c''$ in the $L^r(s, t)$ truncated sinc error bound on $[0, t]$. -/
def sincErrorConstII (T γ h₀ r β δ : ℝ) : ℝ :=
  (2 * (sin (δ / (2 * π))) ^ (-γ) / (1 - exp (-(π ^ 2 - δ) / h₀))) * T ^ (1 / r - γ - β) *
    (1 - r * γ) ^ (-1 / r) + T ^ (1 / r - β) / Gamma (γ + 1) + 1 / ((1 / r - γ - β) * Gamma γ)
@[simp, grind =] theorem sincErrorConstII_def (T γ h₀ r β δ : ℝ) : sincErrorConstII T γ h₀ r β δ =
    (2 * (sin (δ / (2 * π))) ^ (-γ) / (1 - exp (-(π ^ 2 - δ) / h₀))) * T ^ (1 / r - γ - β) *
      (1 - r * γ) ^ (-1 / r) + T ^ (1 / r - β) / Gamma (γ + 1) +
      1 / ((1 / r - γ - β) * Gamma γ) := rfl
/-- Strict positivity of `sincErrorConstII` for $\gamma \in (0, 1)$, $r \in [1, \gamma^{-1})$. -/
theorem sincErrorConstII_pos {T γ h₀ r β δ : ℝ} (hT : 0 < T) (hγ : γ ∈ Ioo 0 1) (hh₀ : 0 < h₀)
    (hr : r ∈ Ico 1 γ⁻¹) (hβ : β ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2)) :
    0 < sincErrorConstII T γ h₀ r β δ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr.1; have := Real.Gamma_pos_of_pos hγ.1
  have hrγ : r * γ < 1 := (mul_lt_mul_of_pos_left ((lt_inv_comm₀ hr_pos hγ.1).mp hr.2)
    hr_pos).trans_eq (mul_inv_cancel₀ hr_pos.ne')
  have := sub_pos.mpr hrγ; have := sub_pos.mpr hβ.2; obtain ⟨_, _⟩ := sin_and_one_sub_exp_pos hδ hh₀
  have := Real.Gamma_pos_of_pos (add_pos hγ.1 zero_lt_one); rw [sincErrorConstII_def]; positivity
/-- Explicit $L^r(s, t)$ error bound on $[0, t]$ for $\gamma \in (0, 1)$ up to $s = 0$. -/
theorem sinc_trunc_error_Lr_Icc_explicit {T γ h₀ r β δ h t s : ℝ} (hT : 0 < T) (hγ : γ ∈ Ioo 0 1)
    (hr : r ∈ Ico 1 γ⁻¹) (hβ : β ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh : h ∈ Ioc 0 h₀)
    (M_neg M_pos : ℕ) (ht : t ∈ Ioc 0 T) (hs : s ∈ Icc 0 t) :
    MemLp (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u)
        (ENNReal.ofReal r) (volume.restrict (Ioo s t)) ∧
      (eLpNorm (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u)
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤ sincErrorConstII T γ h₀ r β δ *
          (exp (-(π ^ 2 - δ) / h) + exp (-γ * (M_neg : ℝ) * h) +
            exp (-(1 / r - γ - β) * (M_pos : ℝ) * h)) * (t - s) ^ β := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr.1; have hα := sub_pos.mpr hβ.2
  have hrγ : r * (γ - 0) < 1 := (sub_zero γ).symm ▸ (mul_lt_mul_of_pos_left
    ((lt_inv_comm₀ hr_pos hγ.1).mp hr.2) hr_pos).trans_eq (mul_inv_cancel₀ hr_pos.ne')
  have hG := Real.Gamma_pos_of_pos hγ.1
  have hpos := sinc_tail_pos_eLpNorm_le hγ hh.1 hr hβ hs M_pos
  have hs_exp : exp (-s * exp ((M_pos : ℝ) * h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hs.1, Real.exp_pos ((M_pos : ℝ) * h)])
  have hc := sinc_trunc_error_core (ε := 0) (α_pos := 1 / r - γ - β)
    (c₃ := 1 / ((1 / r - γ - β) * Gamma γ)) hT hγ.1 hh hr.1 hδ hγ.1.le hrγ
    ⟨hβ.1, by linarith [hβ.2]⟩ hs.1 hs.2 ht.2 (by positivity) M_neg M_pos
    (fun _ _ ↦ by simp) (by simp) ⟨hpos.1, (hpos.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs_exp (by positivity))
        (Real.exp_pos _).le) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))).trans_eq (by simp)⟩
  exact ⟨hc.1, hc.2.trans_eq
    (by simp only [neg_zero, Real.rpow_zero, mul_one, mul_zero, add_zero, sincErrorConstII_def])⟩
/-- Existential $L^r(s, t)$ error bound on $[0, t]$ for $\gamma \in (0, 1)$. -/
theorem exists_sinc_trunc_error_Lr_Icc_le {T γ h₀ r β δ : ℝ} (hT : 0 < T) (hγ : γ ∈ Ioo 0 1)
    (hh₀ : 0 < h₀) (hr : r ∈ Ico 1 γ⁻¹) (hβ : β ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2)) :
    ∃ c'' > 0, ∀ ⦃h : ℝ⦄, h ∈ Ioc 0 h₀ → ∀ (M_neg M_pos : ℕ) ⦃t : ℝ⦄, t ∈ Ioc 0 T → ∀ ⦃s : ℝ⦄,
      s ∈ Icc 0 t → MemLp (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u)
        (ENNReal.ofReal r) (volume.restrict (Ioo s t)) ∧
      (eLpNorm (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u)
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤ c'' * (exp (-(π ^ 2 - δ) / h) +
          exp (-γ * (M_neg : ℝ) * h) + exp (-(1 / r - γ - β) * (M_pos : ℝ) * h)) * (t - s) ^ β :=
  ⟨sincErrorConstII T γ h₀ r β δ, sincErrorConstII_pos hT hγ hh₀ hr hβ hδ,
    fun {_} hh M N {_} ht {_} hs ↦ sinc_trunc_error_Lr_Icc_explicit hT hγ hr hβ hδ hh M N ht hs⟩
/-- Explicit constant $c'''$ in the derivative $L^r(s, t)$ error bound on $(0, t]$. -/
def sincErrorConstIII (T γ h₀ r β δ : ℝ) : ℝ := γ * sincErrorConstI T (γ + 1) h₀ r 0 (1 - β) δ
@[simp, grind =] theorem sincErrorConstIII_def (T γ h₀ r β δ : ℝ) :
    sincErrorConstIII T γ h₀ r β δ = γ * sincErrorConstI T (γ + 1) h₀ r 0 (1 - β) δ := rfl
private lemma deriv_param_mem {γ r β : ℝ} (hγ : γ ∈ Ioo 0 1) (hr : r ∈ Ico 1 γ⁻¹)
    (hβ : β ∈ Ico 0 (1 / r - γ)) :
    (0 : ℝ) ∈ Ico 0 (1 / r) ∧ (1 - β) ∈ Ioc (max 0 ((γ + 1) + 0 - 1 / r)) (γ + 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr.1; have hr1 := div_le_one_of_le₀ hr.1 hr_pos.le
  exact ⟨⟨le_rfl, one_div_pos.mpr hr_pos⟩,
    ⟨max_lt (by linarith [hγ.1, hβ.2, hr1]) (by linarith [hβ.2]), by linarith [hγ.1, hβ.1]⟩⟩
/-- Strict positivity of `sincErrorConstIII`. -/
theorem sincErrorConstIII_pos {T γ h₀ r β δ : ℝ} (hT : 0 < T) (hγ : γ ∈ Ioo 0 1) (hh₀ : 0 < h₀)
    (hr : r ∈ Ico 1 γ⁻¹) (hβ : β ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2)) :
    0 < sincErrorConstIII T γ h₀ r β δ :=
  let ⟨h0, h1b⟩ := deriv_param_mem hγ hr hβ
  mul_pos hγ.1 (sincErrorConstI_pos hT (by linarith [hγ.1]) hh₀ hr.1 h0 h1b hδ)
/-- Explicit derivative $L^r(s, t)$ error bound on $(0, t]$ (`deriv` form). -/
theorem sinc_trunc_deriv_error_Lr_explicit {T γ h₀ r β δ h t s : ℝ} (hT : 0 < T) (hγ : γ ∈ Ioo 0 1)
    (hr : r ∈ Ico 1 γ⁻¹) (hβ : β ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh : h ∈ Ioc 0 h₀)
    (M_neg M_pos : ℕ) (ht : t ∈ Ioc 0 T) (hs : s ∈ Ioc 0 t) :
    MemLp (deriv (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t)) ∧
      (eLpNorm (deriv (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤ sincErrorConstIII T γ h₀ r β δ *
          (exp (-(π ^ 2 - δ) / h) + exp (-(γ + 1) * (M_neg : ℝ) * h) +
            exp (-(1 / r - γ - β) * (M_pos : ℝ) * h)) * s ^ (β - 1) := by
  obtain ⟨h0, h1b⟩ := deriv_param_mem hγ hr hβ; set diff1 := sincDiff (γ + 1) h M_neg M_pos
  have hi := sinc_trunc_error_Lr_Ioc_explicit hT (by linarith [hγ.1] : 0 < γ + 1) hr.1 h0 h1b hδ
    hh M_neg M_pos ht hs
  have hae : deriv (sincDiff γ h M_neg M_pos) =ᵐ[volume.restrict (Ioo s t)]
      fun u ↦ (-γ) * diff1 u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact deriv_fracPowerKernel_sub_sincFracQuad hγ.1 h M_neg M_pos (hs.1.trans hu.1)
  refine ⟨(hi.1.const_mul (-γ)).ae_eq hae.symm, ?_⟩
  have hsmul : lpNormIoo r s t (fun u ↦ (-γ) * diff1 u) = γ * lpNormIoo r s t diff1 := by
    simpa [lpNormIoo, toReal_eLpNorm, Pi.smul_def, abs_of_pos hγ.1] using
      lpNorm_const_smul (-γ) diff1 (volume.restrict (Ioo s t)) (p := ENNReal.ofReal r)
  rw [eLpNorm_congr_ae hae, show (eLpNorm _ _ _).toReal = _ from hsmul, sincErrorConstIII_def]
  refine (mul_le_mul_of_nonneg_left hi.2 hγ.1.le).trans_eq ?_
  rw [Real.rpow_zero, mul_one, show -(1 / r - (γ + 1) - 0 + (1 - β)) = -(1 / r - γ - β) by ring,
    show -(1 - β) = β - 1 by ring]; ring
/-- Existential derivative $L^r(s, t)$ error bound on $(0, t]$ for $\gamma \in (0, 1)$. -/
theorem exists_sinc_trunc_deriv_error_Lr_le {T γ h₀ r β δ : ℝ} (hT : 0 < T) (hγ : γ ∈ Ioo 0 1)
    (hh₀ : 0 < h₀) (hr : r ∈ Ico 1 γ⁻¹) (hβ : β ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2)) :
    ∃ c''' > 0, ∀ ⦃h : ℝ⦄, h ∈ Ioc 0 h₀ → ∀ (M_neg M_pos : ℕ) ⦃t : ℝ⦄, t ∈ Ioc 0 T → ∀ ⦃s : ℝ⦄,
      s ∈ Ioc 0 t → MemLp (deriv (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t)) ∧
      (eLpNorm (deriv (fun u ↦ fracPowerKernel γ u - sincFracQuad γ h M_neg M_pos u))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤ c''' * (exp (-(π ^ 2 - δ) / h) +
          exp (-(γ + 1) * (M_neg : ℝ) * h) + exp (-(1 / r - γ - β) * (M_pos : ℝ) * h)) *
          s ^ (β - 1) :=
  ⟨sincErrorConstIII T γ h₀ r β δ, sincErrorConstIII_pos hT hγ hh₀ hr hβ hδ, fun {_} hh M N {_} ht
    {_} hs ↦ sinc_trunc_deriv_error_Lr_explicit hT hγ hr hβ hδ hh M N ht hs⟩
/-! ### Calibrated node counts and convergence rates in $h$ and $N$ -/
/-- Calibrated negative truncation count $M_- = \lceil (\pi^2 - \delta) / (\gamma h^2) \rceil$. -/
def sincCalibMNeg (γ δ h : ℝ) : ℕ := ⌈(π ^ 2 - δ) / (γ * h ^ 2)⌉₊
/-- Calibrated positive truncation count $M_+$ in $(r, \gamma, \beta, \delta, h)$. -/
def sincCalibMPos (γ r β δ h : ℝ) : ℕ := ⌈(π ^ 2 - δ) / ((1 / r - γ - β) * h ^ 2)⌉₊
/-- Total calibrated quadrature node count $N = M_- + M_+ + 1$. -/
def sincCalibNodes (γ r β δ h : ℝ) : ℕ := sincCalibMNeg γ δ h + sincCalibMPos γ r β δ h + 1
@[simp, grind =] theorem sincCalibMNeg_def (γ δ h : ℝ) :
    sincCalibMNeg γ δ h = ⌈(π ^ 2 - δ) / (γ * h ^ 2)⌉₊ := rfl
@[simp, grind =] theorem sincCalibMPos_def (γ r β δ h : ℝ) :
    sincCalibMPos γ r β δ h = ⌈(π ^ 2 - δ) / ((1 / r - γ - β) * h ^ 2)⌉₊ := rfl
@[simp, grind =] theorem sincCalibNodes_def (γ r β δ h : ℝ) :
    sincCalibNodes γ r β δ h = sincCalibMNeg γ δ h + sincCalibMPos γ r β δ h + 1 := rfl
/-- `1 ≤ sincCalibMNeg γ δ h` for $\gamma > 0$, $\delta < \pi^2$, and $h > 0$. -/
theorem one_le_sincCalibMNeg {γ δ h : ℝ} (hγ : 0 < γ) (hδ : δ < π ^ 2) (hh : 0 < h) :
    1 ≤ sincCalibMNeg γ δ h := Nat.one_le_ceil_iff.mpr (div_pos (sub_pos.mpr hδ) (by positivity))
/-- `1 ≤ sincCalibMPos γ r β δ h` for $1 / r - \gamma - \beta > 0$, $\delta < \pi^2$, $h > 0$. -/
theorem one_le_sincCalibMPos {γ r β δ h : ℝ} (hα : 0 < 1 / r - γ - β) (hδ : δ < π ^ 2)
    (hh : 0 < h) : 1 ≤ sincCalibMPos γ r β δ h :=
  Nat.one_le_ceil_iff.mpr (div_pos (sub_pos.mpr hδ) (by positivity))
/-- `3 ≤ sincCalibNodes γ r β δ h` for $\gamma > 0, 1 / r - \gamma - \beta > 0, \delta < \pi^2$. -/
theorem three_le_sincCalibNodes {γ r β δ h : ℝ} (hγ : 0 < γ) (hα : 0 < 1 / r - γ - β)
    (hδ : δ < π ^ 2) (hh : 0 < h) : 3 ≤ sincCalibNodes γ r β δ h := by
  have := one_le_sincCalibMNeg hγ hδ hh; have := one_le_sincCalibMPos hα hδ hh
  rw [sincCalibNodes_def]; omega
/-- Upper bound on the calibrated total node count `sincCalibNodes`. -/
theorem sincCalibNodes_lt {γ r β δ h : ℝ} (hγ : 0 < γ) (hα : 0 < 1 / r - γ - β) (hδ : δ < π ^ 2)
    (hh : 0 < h) : (sincCalibNodes γ r β δ h : ℝ) <
      ((π ^ 2 - δ) / h ^ 2) * (γ⁻¹ + (1 / r - γ - β)⁻¹) + 3 := by
  have h1 := Nat.ceil_lt_add_one (div_pos (sub_pos.mpr hδ) (by positivity : 0 < γ * h ^ 2)).le
  have h2 := Nat.ceil_lt_add_one
    (div_pos (sub_pos.mpr hδ) (by positivity : 0 < (1 / r - γ - β) * h ^ 2)).le
  have heq : (π ^ 2 - δ) / (γ * h ^ 2) + (π ^ 2 - δ) / ((1 / r - γ - β) * h ^ 2) =
      ((π ^ 2 - δ) / h ^ 2) * (γ⁻¹ + (1 / r - γ - β)⁻¹) := by field_simp [hγ.ne', hα.ne', hh.ne']
  rw [sincCalibNodes_def]; push_cast; dsimp [sincCalibMNeg, sincCalibMPos] at *; linarith
/-- Calibrated $h$-rate $L^r(s, t)$ error bound under `sincCalibMNeg` and `sincCalibMPos`. -/
theorem sinc_calib_error_Lr_step_le {T γ h₀ r β δ h t s : ℝ} (hT : 0 < T) (hγ : γ ∈ Ioo 0 1)
    (hr : r ∈ Ico 1 γ⁻¹) (hβ : β ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh : h ∈ Ioc 0 h₀)
    (ht : t ∈ Ioc 0 T) (hs : s ∈ Icc 0 t) : (eLpNorm (fun u ↦ fracPowerKernel γ u -
      sincFracQuad γ h (sincCalibMNeg γ δ h) (sincCalibMPos γ r β δ h) u)
      (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤
    3 * sincErrorConstII T γ h₀ r β δ * exp (-(π ^ 2 - δ) / h) * (t - s) ^ β := by
  have hbase := (sinc_trunc_error_Lr_Icc_explicit hT hγ hr hβ hδ hh
    (sincCalibMNeg γ δ h) (sincCalibMPos γ r β δ h) ht hs).2
  have htail_le : ∀ {α : ℝ} (K : ℕ), 0 < α → (π ^ 2 - δ) / (α * h ^ 2) ≤ (K : ℝ) →
      exp (-α * (K : ℝ) * h) ≤ exp (-(π ^ 2 - δ) / h) := fun {α} K hα hK ↦ by
    have hmul := mul_le_mul_of_nonneg_left hK (mul_nonneg hα.le hh.1.le)
    rw [show α * h * ((π ^ 2 - δ) / (α * h ^ 2)) = (π ^ 2 - δ) / h by
      field_simp [hα.ne', hh.1.ne']] at hmul
    exact Real.exp_le_exp.mpr (by linarith [show α * h * (K : ℝ) = α * (K : ℝ) * h by ring,
      show -(π ^ 2 - δ) / h = -((π ^ 2 - δ) / h) by ring, hmul])
  have hc_pos := sincErrorConstII_pos hT hγ (hh.1.trans_le hh.2) hr hβ hδ
  refine hbase.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (?_ : _ ≤ 3 * exp (-(π ^ 2 - δ) / h)) hc_pos.le)
    (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).trans_eq (by ring))
  linarith [htail_le (sincCalibMNeg γ δ h) hγ.1 (Nat.le_ceil _),
    htail_le (sincCalibMPos γ r β δ h) (sub_pos.mpr hβ.2) (Nat.le_ceil _)]
/-- Calibrated $N$-rate $L^r(s, t)$ error bound in terms of total nodes `sincCalibNodes`. -/
theorem sinc_calib_error_Lr_nodes_le {T γ h₀ r β δ h t s : ℝ} (hT : 0 < T) (hγ : γ ∈ Ioo 0 1)
    (hr : r ∈ Ico 1 γ⁻¹) (hβ : β ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh : h ∈ Ioc 0 h₀)
    (ht : t ∈ Ioc 0 T) (hs : s ∈ Icc 0 t) : (eLpNorm (fun u ↦ fracPowerKernel γ u -
      sincFracQuad γ h (sincCalibMNeg γ δ h) (sincCalibMPos γ r β δ h) u)
      (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤ 3 * sincErrorConstII T γ h₀ r β δ *
    exp (-sqrt (((π ^ 2 - δ) * γ * (1 / r - γ - β)) / (1 / r - β)) *
      sqrt ((sincCalibNodes γ r β δ h : ℝ) - 3)) * (t - s) ^ β := by
  have hstep := sinc_calib_error_Lr_step_le hT hγ hr hβ hδ hh ht hs
  have hγ0 : 0 < γ := hγ.1; have hα : 0 < 1 / r - γ - β := sub_pos.mpr hβ.2
  have hδ_pos : 0 < π ^ 2 - δ := sub_pos.mpr hδ.2; have hrb : 0 < 1 / r - β := (by linarith)
  set C_rate : ℝ := ((π ^ 2 - δ) * γ * (1 / r - γ - β)) / (1 / r - β)
  set N : ℝ := ↑(sincCalibNodes γ r β δ h); have hC_pos : 0 < C_rate := div_pos (by positivity) hrb
  have hN_lt : N - 3 < ((π ^ 2 - δ) / h ^ 2) * ((1 / r - β) / (γ * (1 / r - γ - β))) := by
    have hlt := sincCalibNodes_lt hγ0 hα hδ.2 hh.1
    rw [show γ⁻¹ + (1 / r - γ - β)⁻¹ = (1 / r - β) / (γ * (1 / r - γ - β)) by
      field_simp [hγ0.ne', hα.ne']; ring] at hlt; linarith
  have hsqrt_le : sqrt C_rate * sqrt (N - 3) ≤ (π ^ 2 - δ) / h := by
    rw [← Real.sqrt_mul hC_pos.le]; exact (Real.sqrt_le_sqrt ((mul_lt_mul_of_pos_left hN_lt
      hC_pos).le.trans_eq (by dsimp [C_rate]; field_simp [hγ0.ne', hα.ne', hrb.ne', hh.1.ne']))
      ).trans_eq (Real.sqrt_sq (div_pos hδ_pos hh.1).le)
  have hexp_le : exp (-(π ^ 2 - δ) / h) ≤ exp (-sqrt C_rate * sqrt (N - 3)) :=
    Real.exp_le_exp.mpr (by linarith [show -(π ^ 2 - δ) / h = -((π ^ 2 - δ) / h) by ring])
  exact hstep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le
    (mul_nonneg (by positivity) (sincErrorConstII_pos hT hγ (hh.1.trans_le hh.2) hr hβ hδ).le))
    (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
/-! ### Hurst-parameterized rate factor, calibrated step sequence, and right-rectangle error -/
/-- Theoretical convergence-rate coefficient $a_{H, \beta, r}$ in Hurst parameter $H$. -/
def sincRateFactor (H β r δ : ℝ) : ℝ :=
  sqrt (((π ^ 2 - δ) * (1 / 2 - H) * (1 / r - 1 / 2 + H - β)) / (1 / r - β))
@[simp, grind =] theorem sincRateFactor_def (H β r δ : ℝ) : sincRateFactor H β r δ =
    sqrt (((π ^ 2 - δ) * (1 / 2 - H) * (1 / r - 1 / 2 + H - β)) / (1 / r - β)) := rfl
/-- Strict positivity of `sincRateFactor H β r δ`. -/
theorem sincRateFactor_pos {H β r δ : ℝ} (hH : H < 1 / 2) (hβ : β < 1 / r - 1 / 2 + H)
    (hδ : δ < π ^ 2) : 0 < sincRateFactor H β r δ := by
  have := sub_pos.mpr hH; have := sub_pos.mpr hβ; have := sub_pos.mpr hδ
  have : 0 < 1 / r - β := (by linarith); exact Real.sqrt_pos.mpr (by positivity)
/-- Symmetry of `sincRateFactor` at $\beta = 0$ around $H = 1 / 2 - 1 / (2 r)$. -/
theorem sincRateFactor_symm_zero (u r δ : ℝ) : sincRateFactor (1 / 2 - 1 / (2 * r) + u) 0 r δ =
    sincRateFactor (1 / 2 - 1 / (2 * r) - u) 0 r δ := by
  rw [sincRateFactor_def, sincRateFactor_def]; congr 1; ring
/-- Calibrated quadrature step-size sequence $h_n$ indexed by $n \ge 1$. -/
def sincCalibStepSeq (H β r δ : ℝ) (n : ℕ) : ℝ :=
  sqrt (((π ^ 2 - δ) * ((1 / 2 - H)⁻¹ + (1 / r - 1 / 2 + H - β)⁻¹)) / (n : ℝ))
@[simp, grind =] theorem sincCalibStepSeq_def (H β r δ : ℝ) (n : ℕ) : sincCalibStepSeq H β r δ n =
    sqrt (((π ^ 2 - δ) * ((1 / 2 - H)⁻¹ + (1 / r - 1 / 2 + H - β)⁻¹)) / (n : ℝ)) := rfl
/-- Strict positivity of `sincCalibStepSeq H β r δ n` for $n \ge 1$. -/
theorem sincCalibStepSeq_pos {H β r δ : ℝ} {n : ℕ} (hH : H < 1 / 2) (hβ : β < 1 / r - 1 / 2 + H)
    (hδ : δ < π ^ 2) (hn : 1 ≤ n) : 0 < sincCalibStepSeq H β r δ n := by
  have := sub_pos.mpr hH; have := sub_pos.mpr hβ; have := sub_pos.mpr hδ
  have : 0 < (n : ℝ) := (by exact_mod_cast hn); exact Real.sqrt_pos.mpr (by positivity)
/-- Two-sided linear scaling $n + 1 \le N_n \le n + 3$ of calibrated quadrature node counts. -/
theorem sincCalibNodes_sincCalibStepSeq_bounds {H β r δ : ℝ} {n : ℕ}
    (hH : H < 1 / 2) (hβ : β < 1 / r - 1 / 2 + H) (hδ : δ < π ^ 2) (hn : 1 ≤ n) :
    n + 1 ≤ sincCalibNodes (1 / 2 - H) r β δ (sincCalibStepSeq H β r δ n) ∧
      sincCalibNodes (1 / 2 - H) r β δ (sincCalibStepSeq H β r δ n) ≤ n + 3 := by
  set γ : ℝ := 1 / 2 - H; set α : ℝ := 1 / r - γ - β; set hn_val : ℝ := sincCalibStepSeq H β r δ n
  have hγ : 0 < γ := sub_pos.mpr hH; have hδ_pos : 0 < π ^ 2 - δ := sub_pos.mpr hδ
  have hα : 0 < α := (by dsimp [α, γ]; linarith); have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hhn_pos : 0 < hn_val := sincCalibStepSeq_pos hH hβ hδ hn
  have hsq : hn_val ^ 2 = ((π ^ 2 - δ) * (γ⁻¹ + α⁻¹)) / (n : ℝ) := by
    dsimp [hn_val, sincCalibStepSeq]
    rw [show 1 / r - 1 / 2 + H - β = α by dsimp [α, γ]; ring]; exact Real.sq_sqrt (by positivity)
  have hprod : ((π ^ 2 - δ) / hn_val ^ 2) * (γ⁻¹ + α⁻¹) = (n : ℝ) := by
    rw [div_mul_eq_mul_div, hsq]
    field_simp [hδ_pos.ne', (by positivity : 0 < γ⁻¹ + α⁻¹).ne', hn_pos.ne']
  have hsum_eq : (π ^ 2 - δ) / (γ * hn_val ^ 2) + (π ^ 2 - δ) / (α * hn_val ^ 2) = (n : ℝ) := by
    rw [← hprod]; field_simp [hγ.ne', hα.ne', hhn_pos.ne']
  have h_low : (n : ℝ) ≤ (sincCalibMNeg γ δ hn_val + sincCalibMPos γ r β δ hn_val : ℕ) :=
    (by push_cast; rw [← hsum_eq]; exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _))
  have h_high : ((sincCalibNodes γ r β δ hn_val : ℕ) : ℝ) < ((n + 3 : ℕ) : ℝ) :=
    (by have hlt := sincCalibNodes_lt hγ hα hδ hhn_pos; push_cast; linarith)
  have : n ≤ sincCalibMNeg γ δ hn_val + sincCalibMPos γ r β δ hn_val := (by exact_mod_cast h_low)
  have h_nat_high : sincCalibNodes γ r β δ hn_val < n + 3 := (by exact_mod_cast h_high)
  rw [sincCalibNodes_def] at h_nat_high ⊢; omega
/-- Right-rectangle $L^r(0, 1)$ quadrature functional $I_\tau^r(\Delta)$ with $\tau = m^{-1}$. -/
def rightRectLpApprox (r : ℝ) (m : ℕ) (Δ : ℝ → ℝ) : ℝ :=
  ((m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, |Δ ((j : ℝ) * (m : ℝ)⁻¹)| ^ r) ^ (1 / r)
/-- Piecewise-constant right-rectangle step function $\Delta_\tau$ with $\tau = m^{-1}$. -/
def rightRectStep (m : ℕ) (Δ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (Ico ((j : ℝ) * (m : ℝ)⁻¹) (((j : ℝ) + 1) * (m : ℝ)⁻¹)).indicator
    (fun _ ↦ Δ ((j : ℝ) * (m : ℝ)⁻¹)) u
@[simp, grind =] theorem rightRectLpApprox_def (r : ℝ) (m : ℕ) (Δ : ℝ → ℝ) :
    rightRectLpApprox r m Δ =
      ((m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, |Δ ((j : ℝ) * (m : ℝ)⁻¹)| ^ r) ^ (1 / r) := rfl
theorem rightRectStep_def (m : ℕ) (Δ : ℝ → ℝ) : rightRectStep m Δ = fun u ↦ ∑ j ∈ Finset.Icc 1 m,
    (Ico ((j : ℝ) * (m : ℝ)⁻¹) (((j : ℝ) + 1) * (m : ℝ)⁻¹)).indicator
      (fun _ ↦ Δ ((j : ℝ) * (m : ℝ)⁻¹)) u := rfl
@[simp, grind =] theorem rightRectStep_apply (m : ℕ) (Δ : ℝ → ℝ) (u : ℝ) : rightRectStep m Δ u =
    ∑ j ∈ Finset.Icc 1 m, (Ico ((j : ℝ) * (m : ℝ)⁻¹) (((j : ℝ) + 1) * (m : ℝ)⁻¹)).indicator
      (fun _ ↦ Δ ((j : ℝ) * (m : ℝ)⁻¹)) u := rfl
private lemma rightRectStep_eq_on_Ioo {m j : ℕ} (hj : j ∈ Finset.Icc 1 m) (Δ : ℝ → ℝ) {u : ℝ}
    (hu : u ∈ Ioo ((j : ℝ) * (m : ℝ)⁻¹) (((j : ℝ) + 1) * (m : ℝ)⁻¹)) :
    rightRectStep m Δ u = Δ ((j : ℝ) * (m : ℝ)⁻¹) := by
  rw [rightRectStep_apply, Finset.sum_eq_single j]
  · exact indicator_of_mem (mem_Ico.mpr ⟨hu.1.le, hu.2⟩) _
  · intro i _ hij; refine indicator_of_notMem (fun h ↦ ?_) _
    have hm0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := (by positivity); rcases hij.lt_or_gt with hlt | hgt
    · linarith [hu.1, h.2, mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : (i : ℝ) + 1 ≤ j) hm0]
    · linarith [hu.2, h.1, mul_le_mul_of_nonneg_right (by exact_mod_cast hgt : (j : ℝ) + 1 ≤ i) hm0]
  · exact fun hnot ↦ absurd hj hnot
private lemma integral_Ioo_mesh_sum {g : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ)
    (hg : IntegrableOn g (Ioo τ (((k + 1 : ℕ) : ℝ) * τ)) volume) :
    (∫ u in Ioo τ (((k + 1 : ℕ) : ℝ) * τ), g u) =
      ∑ j ∈ Finset.Icc 1 k, ∫ u in Ioo ((j : ℝ) * τ) (((j : ℝ) + 1) * τ), g u := by
  have hadj := sum_integral_adjacent_intervals_Ico (Nat.le_add_left 1 k) (f := g) (μ := volume)
    (a := fun j : ℕ ↦ (j : ℝ) * τ) fun j hj ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hτ)]
      exact hg.mono_set (Ioo_subset_Ioo (le_mul_of_one_le_left hτ (by exact_mod_cast hj.1))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj.2) hτ))
  rw [Nat.cast_one, one_mul, integral_of_le (le_mul_of_one_le_left hτ
    (by exact_mod_cast Nat.succ_pos k)), integral_Ioc_eq_integral_Ioo,
    show Finset.Ico 1 (k + 1) = Finset.Icc 1 k by ext; simp] at hadj
  rw [← hadj]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
private lemma lpNorm_Ioo_split_bounds {f : ℝ → ℝ} {r a b c : ℝ} (hr : 1 ≤ r)
    (hab : a ≤ b) (hbc : b ≤ c) (hf : memLpIoo r a c f) :
    lpNormIoo r a b f ≤ lpNormIoo r a c f ∧ lpNormIoo r b c f ≤ lpNormIoo r a c f ∧
      lpNormIoo r a c f ≤ lpNormIoo r a b f + lpNormIoo r b c f := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr; have hac := integrableOn_norm_rpow_of_memLpIoo hr0 hf
  have hm1 : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo a c) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right hbc) le_rfl
  have hm2 : volume.restrict (Ioo b c) ≤ volume.restrict (Ioo a c) :=
    Measure.restrict_mono (Ioo_subset_Ioo_left hab) le_rfl
  refine ⟨ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hm1),
    ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hm2), ?_⟩
  rw [lpNormIoo_eq_rpow_integral hr0 hf, lpNormIoo_eq_rpow_integral hr0 (hf.mono_measure hm1),
    lpNormIoo_eq_rpow_integral hr0 (hf.mono_measure hm2), ← integral_Ioc_eq_integral_Ioo,
    ← integral_of_le (hab.trans hbc), ← integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
        (hac.mono_set (Ioo_subset_Ioo_right hbc)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hbc).mpr
        (hac.mono_set (Ioo_subset_Ioo_left hab))), integral_of_le hab, integral_of_le hbc,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact Real.rpow_add_le_add_rpow (integral_nonneg fun _ ↦ by positivity)
    (integral_nonneg fun _ ↦ by positivity) (inv_nonneg.mpr hr0.le) (inv_le_one_of_one_le₀ hr)
/-- Identity $I_\tau^r(\Delta) = \|\Delta_\tau\|_{L^r(\tau, 1 + \tau)}$ for $r \ge 1, m \ge 1$. -/
theorem eLpNorm_rightRectStep_eq {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m) (Δ : ℝ → ℝ) :
    MemLp (rightRectStep m Δ) (ENNReal.ofReal r) (volume.restrict (Ioo (m : ℝ)⁻¹ (1 + (m : ℝ)⁻¹))) ∧
      (eLpNorm (rightRectStep m Δ) (ENNReal.ofReal r)
        (volume.restrict (Ioo (m : ℝ)⁻¹ (1 + (m : ℝ)⁻¹)))).toReal = rightRectLpApprox r m Δ := by
  set τ : ℝ := (m : ℝ)⁻¹; have hm_pos : 0 < (m : ℝ) := (by exact_mod_cast hm)
  have hτ_pos : 0 < τ := inv_pos.mpr hm_pos; have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hmτ : ((m + 1 : ℕ) : ℝ) * τ = 1 + τ :=
    (by push_cast; rw [add_mul, mul_inv_cancel₀ hm_pos.ne', one_mul])
  have : IsFiniteMeasure (volume.restrict (Ioo τ (1 + τ))) := ⟨by simp [Real.volume_Ioo]⟩
  have hmem : memLpIoo r τ (1 + τ) (rightRectStep m Δ) := MemLp.of_bound
    ((Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico
      ).aestronglyMeasurable) (∑ j ∈ Finset.Icc 1 m, |Δ ((j : ℝ) * τ)|)
      (Eventually.of_forall fun u ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        by_cases hu : u ∈ Ico ((j : ℝ) * (m : ℝ)⁻¹) (((j : ℝ) + 1) * (m : ℝ)⁻¹) <;>
          simp [indicator_of_mem, indicator_of_notMem, hu, τ]))
  refine ⟨hmem, ?_⟩; rw [show (eLpNorm _ _ _).toReal = lpNormIoo r τ (1 + τ) (rightRectStep m Δ)
      from rfl, lpNormIoo_eq_rpow_integral hr_pos hmem, ← one_div, ← hmτ,
    integral_Ioo_mesh_sum hτ_pos.le m (hmτ.symm ▸ integrableOn_norm_rpow_of_memLpIoo hr_pos hmem),
    rightRectLpApprox_def, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [rightRectStep_eq_on_Ioo hj Δ hu, Real.norm_eq_abs],
    setIntegral_const, Real.volume_real_Ioo, show ((j : ℝ) + 1) * τ - (j : ℝ) * τ = τ by ring,
    max_eq_left hτ_pos.le, smul_eq_mul]
/-- Deterministic right-rectangle quadrature error bound on $[0, 1]$ with $\tau = m^{-1}$. -/
theorem abs_eLpNorm_sub_rightRectLpApprox_le {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m)
    {Δ Δ' : ℝ → ℝ} (hΔ : MemLp Δ (ENNReal.ofReal r) (volume.restrict (Ioo 0 (1 + (m : ℝ)⁻¹))))
    (hΔ'_cont : ContinuousOn Δ' (Icc (m : ℝ)⁻¹ (1 + (m : ℝ)⁻¹)))
    (hderiv : ∀ x ∈ Icc (m : ℝ)⁻¹ (1 + (m : ℝ)⁻¹), HasDerivAt Δ (Δ' x) x) :
    MemLp Δ' (ENNReal.ofReal r) (volume.restrict (Ioo (m : ℝ)⁻¹ (1 + (m : ℝ)⁻¹))) ∧
      |(eLpNorm Δ (ENNReal.ofReal r) (volume.restrict (Ioo 0 1))).toReal -
        rightRectLpApprox r m Δ| ≤
        (eLpNorm Δ (ENNReal.ofReal r) (volume.restrict (Ioo 0 (m : ℝ)⁻¹))).toReal +
          (eLpNorm Δ (ENNReal.ofReal r) (volume.restrict (Ioo 1 (1 + (m : ℝ)⁻¹)))).toReal +
          (m : ℝ)⁻¹ * (eLpNorm Δ' (ENNReal.ofReal r)
            (volume.restrict (Ioo (m : ℝ)⁻¹ (1 + (m : ℝ)⁻¹)))).toReal := by
  set τ : ℝ := (m : ℝ)⁻¹; have hm_pos : 0 < (m : ℝ) := (by exact_mod_cast hm)
  have hτ_pos : 0 < τ := inv_pos.mpr hm_pos; have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hτ_le_one : τ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
  have hmτ : ((m + 1 : ℕ) : ℝ) * τ = 1 + τ :=
    (by push_cast; rw [add_mul, mul_inv_cancel₀ hm_pos.ne', one_mul])
  have hΔ'_mem : memLpIoo r τ (1 + τ) Δ' := by
    rw [memLpIoo, ← integrable_norm_rpow_iff ((hΔ'_cont.mono Ioo_subset_Icc_self
      ).aestronglyMeasurable measurableSet_Ioo) (by positivity)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr_pos.le]
    exact ((hΔ'_cont.norm.rpow_const fun _ _ ↦ Or.inr hr_pos.le).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hp1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr; refine ⟨hΔ'_mem, ?_⟩
  have hΔ_τ1τ : memLpIoo r τ (1 + τ) Δ :=
    hΔ.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hτ_pos.le) le_rfl)
  have hs1 := lpNorm_Ioo_split_bounds hr hτ_pos.le hτ_le_one
    (hΔ.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith)) le_rfl))
  have hs2 := lpNorm_Ioo_split_bounds hr hτ_le_one (by linarith : (1 : ℝ) ≤ 1 + τ) hΔ_τ1τ
  have hstep := eLpNorm_rightRectStep_eq hr hm Δ
  have hrev : |lpNormIoo r τ (1 + τ) Δ - rightRectLpApprox r m Δ| ≤
      lpNormIoo r τ (1 + τ) (Δ - rightRectStep m Δ) := by
    rw [← hstep.2]; simp only [lpNormIoo, toReal_eLpNorm, abs_le]
    exact ⟨by linarith [lpNorm_le_lpNorm_add_lpNorm_sub hΔ_τ1τ (f := rightRectStep m Δ) hp1],
      by linarith [lpNorm_le_lpNorm_add_lpNorm_sub' hstep.1 (f := Δ) hp1]⟩
  have hshift : |lpNormIoo r 0 1 Δ - lpNormIoo r τ (1 + τ) Δ| ≤
      lpNormIoo r 0 τ Δ + lpNormIoo r 1 (1 + τ) Δ :=
    abs_le.mpr ⟨by linarith [hs1.2.1, hs2.2.2, (ENNReal.toReal_nonneg : 0 ≤ lpNormIoo r 0 τ Δ)],
      by linarith [hs1.2.2, hs2.1, (ENNReal.toReal_nonneg : 0 ≤ lpNormIoo r 1 (1 + τ) Δ)]⟩
  suffices hdiff : lpNormIoo r τ (1 + τ) (Δ - rightRectStep m Δ) ≤ τ * lpNormIoo r τ (1 + τ) Δ' by
    linarith [abs_sub_le (lpNormIoo r 0 1 Δ) (lpNormIoo r τ (1 + τ) Δ) (rightRectLpApprox r m Δ),
      hshift, hrev, hdiff]
  have hdm := hΔ_τ1τ.sub hstep.1; have hint_d := integrableOn_norm_rpow_of_memLpIoo hr_pos hdm
  have hpanel : ∀ j ∈ Finset.Icc 1 m,
      ∫ u in Ioo ((j : ℝ) * τ) (((j : ℝ) + 1) * τ), ‖(Δ - rightRectStep m Δ) u‖ ^ r ≤
        τ ^ r * ∫ v in Ioo ((j : ℝ) * τ) (((j : ℝ) + 1) * τ), ‖Δ' v‖ ^ r := fun j hj ↦ by
    set a : ℝ := (j : ℝ) * τ; set b : ℝ := ((j : ℝ) + 1) * τ
    have hba : b - a = τ := (by dsimp [a, b]; ring); have ha_ge : τ ≤ a :=
      le_mul_of_one_le_left hτ_pos.le (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
    have hb_le : b ≤ 1 + τ := hmτ ▸ mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.add_le_add_right (Finset.mem_Icc.mp hj).2 1) hτ_pos.le
    have hΔ'_j := hΔ'_mem.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha_ge hb_le) le_rfl)
    have hL1_le : (eLpNorm Δ' 1 (volume.restrict (Ioo a b))).toReal ≤
        lpNormIoo r a b Δ' * τ ^ (1 - 1 / r) := by
      have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hΔ'_j.aestronglyMeasurable
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, hba, ENNReal.toReal_one, div_one,
        ENNReal.toReal_ofReal hr_pos.le] at hcmp
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hΔ'_j.eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hr hr_pos.le))
          ENNReal.ofReal_ne_top)) hcmp).trans_eq (by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hτ_pos.le])
    have hpt : ∀ u ∈ Ioo a b, ‖(Δ - rightRectStep m Δ) u‖ ^ r ≤
        (lpNormIoo r a b Δ' * τ ^ (1 - 1 / r)) ^ r := fun u hu ↦ by
      have hsub_au : uIcc a u ⊆ Icc τ (1 + τ) :=
        uIcc_of_le hu.1.le ▸ (Icc_subset_Icc le_rfl hu.2.le).trans (Icc_subset_Icc ha_ge hb_le)
      have hftc := (integral_eq_sub_of_hasDerivAt (fun x hx ↦ hderiv x (hsub_au hx))
        (hΔ'_cont.mono hsub_au).intervalIntegrable).symm
      refine Real.rpow_le_rpow (norm_nonneg _) (le_trans ?_ hL1_le) hr_pos.le
      rw [Pi.sub_apply, rightRectStep_eq_on_Ioo hj Δ hu, hftc, integral_of_le hu.1.le,
        integral_Ioc_eq_integral_Ioo, toReal_eLpNorm,
        lpNorm_one_eq_integral_norm hΔ'_j.aestronglyMeasurable]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans (setIntegral_mono_set
        (hΔ'_j.integrable hp1).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (ae_subset.mpr (by
          rw [Set.sdiff_eq_empty.mpr (Ioo_subset_Ioo_right hu.2.le), measure_empty])))
    have hconst_int := setIntegral_mono_on (hint_d.mono_set (Ioo_subset_Ioo ha_ge hb_le))
      (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo hpt
    rw [setIntegral_const, Real.volume_real_Ioo, hba, max_eq_left hτ_pos.le, smul_eq_mul]
      at hconst_int; refine hconst_int.trans_eq ?_
    rw [lpNormIoo_eq_rpow_integral hr_pos hΔ'_j, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ hr_pos.ne',
      Real.rpow_one, ← Real.rpow_mul hτ_pos.le]
    have hτr : τ * τ ^ ((1 - 1 / r) * r) = τ ^ r := by
      nth_rw 1 [← Real.rpow_one τ]; rw [← Real.rpow_add hτ_pos]; congr 1
      field_simp [hr_pos.ne']; ring
    linear_combination (∫ u in Ioo a b, ‖Δ' u‖ ^ r) * hτr
  have hsum_le : ∫ u in Ioo τ (1 + τ), ‖(Δ - rightRectStep m Δ) u‖ ^ r ≤
      τ ^ r * ∫ v in Ioo τ (1 + τ), ‖Δ' v‖ ^ r := by
    rw [← hmτ, integral_Ioo_mesh_sum hτ_pos.le m (hmτ.symm ▸ hint_d), integral_Ioo_mesh_sum
      hτ_pos.le m (hmτ.symm ▸ integrableOn_norm_rpow_of_memLpIoo hr_pos hΔ'_mem), Finset.mul_sum]
    exact Finset.sum_le_sum hpanel
  rw [lpNormIoo_eq_rpow_integral hr_pos hdm, lpNormIoo_eq_rpow_integral hr_pos hΔ'_mem]
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hsum_le
    (inv_nonneg.mpr hr_pos.le)).trans_eq
    (by rw [Real.mul_rpow (Real.rpow_nonneg hτ_pos.le _) (integral_nonneg fun _ ↦ by positivity),
      ← Real.rpow_mul hτ_pos.le, mul_inv_cancel₀ hr_pos.ne', Real.rpow_one])
end Papers.arxiv_2609_17472
end
