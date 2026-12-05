module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Papers.arxiv_2611_13753.GroupCounts
public import Papers.arxiv_2611_13753.ElemAbelianCounts
public import Papers.arxiv_2611_13753.CenterAsymptotics
public import Papers.arxiv_2611_13753.ModelCLT
public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder

import Papers.arxiv_2611_13753.Truncation
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Analysis.Bochner.CramerWold
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Limit Theorems for Non-Cyclic and Elementary Abelian Sylow Counts

Formalizes the return from the doubly-truncated occupancy counts to the full arithmetic counts
`T(n) = (W(n), C(n), E_2(n), ..., E_K(n))` (`eq:finalLone`, `eq:finalLtwo`), together with the
main joint Gaussian limit theorem (`thm:joint`, `eq:joint`), the scalar standardized Gaussian
corollaries and interval proportions (`cor:scalar`), the Hardy--Ramanujan normal orders for `W`,
`C`, and `E_r` (`cor:normalorders`), and the sum-of-divisors variant `C_σ` (`cor:sigma`) of
`arXiv:2611.13753v1`.

All statements build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard
Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology ArithmeticFunction

namespace ProbabilityTheory

open ArithmeticFunction

section Helpers

private lemma tendsto_iterLog3_div_iterLog2_zero :
    Tendsto (fun x : ℝ ↦ Real.iterLog 3 x / Real.iterLog 2 x) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact (hdiv.comp (Real.tendsto_iterLog_atTop 2)).congr'
    (Eventually.of_forall fun x ↦ by rw [Function.comp_apply, ← Real.iterLog_succ 2 x])

private lemma tendsto_sqrt_iterLog3_div_iterLog2_zero :
    Tendsto (fun x : ℝ ↦ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using tendsto_iterLog3_div_iterLog2_zero.sqrt

private lemma tendsto_iterLog3_pow3_div_iterLog2_zero :
    Tendsto (fun x : ℝ ↦ Real.iterLog 3 x ^ 3 / Real.iterLog 2 x) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ Real.log t ^ 3 / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  exact (hdiv.comp (Real.tendsto_iterLog_atTop 2)).congr'
    (Eventually.of_forall fun x ↦ by rw [Function.comp_apply, ← Real.iterLog_succ 2 x])

private lemma tendsto_iterLog3_mul_sqrt_ratio_zero :
    Tendsto (fun x : ℝ ↦
      Real.iterLog 3 x * Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦
      Real.sqrt (Real.iterLog 3 x ^ 3 / Real.iterLog 2 x)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using tendsto_iterLog3_pow3_div_iterLog2_zero.sqrt
  refine hsq.congr' ?_
  filter_upwards [(Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0] with x hl3
  have hrew : Real.iterLog 3 x ^ 3 / Real.iterLog 2 x =
      Real.iterLog 3 x ^ 2 * (Real.iterLog 3 x / Real.iterLog 2 x) := by ring
  rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl3]

private lemma one_add_iterLog4_sq_le_nine_mul_iterLog3 {x : ℝ} (hl3 : 1 ≤ Real.iterLog 3 x) :
    (1 + Real.iterLog 4 x) ^ 2 ≤ 9 * Real.iterLog 3 x := by
  have hlog : Real.log (Real.sqrt (Real.iterLog 3 x)) ≤ Real.sqrt (Real.iterLog 3 x) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
  have hl4 : Real.iterLog 4 x ≤ 2 * Real.sqrt (Real.iterLog 3 x) := by
    have hsq : Real.sqrt (Real.iterLog 3 x) ^ 2 = Real.iterLog 3 x :=
      Real.sq_sqrt (by linarith)
    rw [Real.iterLog_succ 3 x]
    conv_lhs => rw [← hsq, Real.log_pow]
    push_cast
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt (Real.iterLog 3 x) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hl3
  have hsum : 0 ≤ 1 + Real.iterLog 4 x := by
    have : 0 ≤ Real.iterLog 4 x := by
      rw [Real.iterLog_succ 3 x]
      exact Real.log_nonneg hl3
    linarith
  calc (1 + Real.iterLog 4 x) ^ 2
      ≤ (3 * Real.sqrt (Real.iterLog 3 x)) ^ 2 := pow_le_pow_left₀ hsum (by linarith) 2
    _ = 9 * Real.sqrt (Real.iterLog 3 x) ^ 2 := by ring
    _ = 9 * Real.iterLog 3 x := by rw [Real.sq_sqrt (by linarith)]

private lemma memLp_two_unifIntMeasure (x : ℝ) (f : ℕ → ℝ) :
    MemLp f 2 (unifIntMeasure x) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_unifIntMeasure x _)

private lemma integral_sq_sub_mean_le_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
  have h := variance_eq_sub hf
  simp only [Pi.pow_apply] at h
  rw [← variance_eq_integral hf.aemeasurable, h]
  linarith [sq_nonneg (∫ ω', f ω' ∂P)]

/-- Cauchy-Schwarz inequality `(∫ |f| ∂unifIntMeasure x)^2 ≤ ∫ f^2 ∂unifIntMeasure x`. -/
lemma sq_integral_abs_le_integral_sq_unifInt (x : ℝ) (f : ℕ → ℝ) :
    (∫ n, |f n| ∂unifIntMeasure x) ^ 2 ≤ ∫ n, f n ^ 2 ∂unifIntMeasure x := by
  have h := variance_eq_sub (memLp_two_unifIntMeasure x (fun n ↦ |f n|))
  simp only [Pi.pow_apply, sq_abs] at h
  linarith [variance_nonneg (fun n ↦ |f n|) (unifIntMeasure x)]

private lemma abs_covariance_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |cov[f, g; P]| ≤ Real.sqrt Var[f; P] * Real.sqrt Var[g; P] := by
  let mf : ℝ := ∫ ω', f ω' ∂P
  let mg : ℝ := ∫ ω', g ω' ∂P
  let fc : Ω → ℝ := fun ω ↦ f ω - mf
  let gc : Ω → ℝ := fun ω ↦ g ω - mg
  have hfc : MemLp fc 2 P := hf.sub (memLp_const _)
  have hgc : MemLp gc 2 P := hg.sub (memLp_const _)
  have hcov : cov[f, g; P] = ∫ ω, fc ω * gc ω ∂P := by
    rw [covariance_eq_sub hf hg]
    have hf1 : Integrable f P := hf.integrable one_le_two
    have hg1 : Integrable g P := hg.integrable one_le_two
    have hfg : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
    have h1 : ∫ ω, f ω * g ω - mg * f ω ∂P = (∫ ω, f ω * g ω ∂P) - mg * mf := by
      simpa only [Pi.sub_apply, integral_const_mul] using integral_sub hfg (hf1.const_mul _)
    have h2 : ∫ ω, (f ω * g ω - mg * f ω) - mf * g ω ∂P =
        (∫ ω, f ω * g ω - mg * f ω ∂P) - mf * mg := by
      simpa only [Pi.sub_apply, integral_const_mul] using
        integral_sub (hfg.sub (hf1.const_mul _)) (hg1.const_mul _)
    have h3 : ∫ ω, ((f ω * g ω - mg * f ω) - mf * g ω) + mf * mg ∂P =
        (∫ ω, (f ω * g ω - mg * f ω) - mf * g ω ∂P) + ∫ _ω, mf * mg ∂P :=
      integral_add (f := fun ω ↦ (f ω * g ω - mg * f ω) - mf * g ω) (g := fun _ ↦ mf * mg)
        ((hfg.sub (hf1.const_mul _)).sub (hg1.const_mul _)) (integrable_const _)
    have hlin : (fun ω ↦ fc ω * gc ω) =
        fun ω ↦ ((f ω * g ω - mg * f ω) - mf * g ω) + mf * mg := by
      ext ω; dsimp [fc, gc]; ring
    rw [hlin, h3, h2, h1, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul]
    change (∫ ω, f ω * g ω ∂P) - mf * mg = _; ring
  have hvf : Var[f; P] = ∫ ω, fc ω ^ 2 ∂P := variance_eq_integral hf.aemeasurable
  have hvg : Var[g; P] = ∫ ω, gc ω ^ 2 ∂P := variance_eq_integral hg.aemeasurable
  let a : ℝ := ∫ ω, fc ω ^ 2 ∂P
  let b : ℝ := ∫ ω, fc ω * gc ω ∂P
  let c : ℝ := ∫ ω, gc ω ^ 2 ∂P
  have hsq : cov[f, g; P] ^ 2 ≤ Var[f; P] * Var[g; P] := by
    rw [hcov, hvf, hvg]
    have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := fun t ↦ by
      have hnn : 0 ≤ ∫ ω, (t * fc ω + gc ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : ∫ ω, t ^ 2 * fc ω ^ 2 + 2 * t * (fc ω * gc ω) ∂P =
          t ^ 2 * a + 2 * t * b := by
        simpa only [Pi.add_apply, integral_const_mul] using
          integral_add (f := fun ω ↦ t ^ 2 * fc ω ^ 2) (g := fun ω ↦ 2 * t * (fc ω * gc ω))
            (hfc.integrable_sq.const_mul _) ((hfc.integrable_mul hgc).const_mul _)
      have h2 : ∫ ω, (t ^ 2 * fc ω ^ 2 + 2 * t * (fc ω * gc ω)) + gc ω ^ 2 ∂P =
          (∫ ω, t ^ 2 * fc ω ^ 2 + 2 * t * (fc ω * gc ω) ∂P) + c :=
        integral_add (f := fun ω ↦ t ^ 2 * fc ω ^ 2 + 2 * t * (fc ω * gc ω))
          (g := fun ω ↦ gc ω ^ 2)
          ((hfc.integrable_sq.const_mul _).add ((hfc.integrable_mul hgc).const_mul _))
          hgc.integrable_sq
      have hlin : (fun ω ↦ (t * fc ω + gc ω) ^ 2) = fun ω ↦
          (t ^ 2 * fc ω ^ 2 + 2 * t * (fc ω * gc ω)) + gc ω ^ 2 := by ext ω; ring
      rw [hlin, h2, h1] at hnn; exact hnn
    by_cases h0 : a = 0
    · have hlin0 : ∀ t : ℝ, 0 ≤ 2 * t * b + c := fun t ↦ by simpa [h0] using hdisc t
      have hc0 : b = 0 := by
        by_contra hne
        have h1 := hlin0 (-(c + 1) / (2 * b))
        have h2 : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by field_simp [hne]
        linarith
      change b ^ 2 ≤ a * c; rw [hc0, h0, zero_pow two_ne_zero, zero_mul]
    · have hpos : 0 < a := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm h0)
      have h1 := hdisc (-b / a)
      have h2 : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a := by
        field_simp [hpos.ne']; ring
      rw [h2, div_nonneg_iff] at h1
      change b ^ 2 ≤ a * c; rcases h1 with ⟨ha, _⟩ | ⟨_, hb⟩ <;> linarith
  calc |cov[f, g; P]| = Real.sqrt (cov[f, g; P] ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (Var[f; P] * Var[g; P]) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt Var[f; P] * Real.sqrt Var[g; P] := Real.sqrt_mul (variance_nonneg f P) _

/-- Transfers a scaled `Cov_x` limit across an `L^2` perturbation of `o(log_2 x / log_3 x)`. -/
lemma tendsto_cov_of_l2_perturbation
    {S₁ S₂ T₁ T₂ : ℝ → ℕ → ℝ} {L : ℝ}
    (hcov : Tendsto (fun x : ℝ ↦
      (Real.iterLog 3 x / Real.iterLog 2 x) * cov[T₁ x, T₂ x; unifIntMeasure x]) atTop (𝓝 L))
    (h1 : Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      ∫ n, (S₁ x n - T₁ x n) ^ 2 ∂unifIntMeasure x) atTop (𝓝 0))
    (h2 : Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      ∫ n, (S₂ x n - T₂ x n) ^ 2 ∂unifIntMeasure x) atTop (𝓝 0))
    (hv1 : ∃ L₁ : ℝ, Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      cov[T₁ x, T₁ x; unifIntMeasure x]) atTop (𝓝 L₁))
    (hv2 : ∃ L₂ : ℝ, Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      cov[T₂ x, T₂ x; unifIntMeasure x]) atTop (𝓝 L₂)) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      cov[S₁ x, S₂ x; unifIntMeasure x]) atTop (𝓝 L) := by
  obtain ⟨L₁, hL₁⟩ := hv1
  obtain ⟨L₂, hL₂⟩ := hv2
  have hdiff : Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      (cov[S₁ x, S₂ x; unifIntMeasure x] - cov[T₁ x, T₂ x; unifIntMeasure x]))
      atTop (𝓝 0) := by
    let e₁ : ℝ → ℕ → ℝ := fun x n ↦ S₁ x n - T₁ x n
    let e₂ : ℝ → ℕ → ℝ := fun x n ↦ S₂ x n - T₂ x n
    let b : ℝ → ℝ := fun x ↦
      Real.sqrt ((Real.iterLog 3 x / Real.iterLog 2 x) *
          ∫ n, e₁ x n ^ 2 ∂unifIntMeasure x) *
        Real.sqrt ((Real.iterLog 3 x / Real.iterLog 2 x) *
          cov[T₂ x, T₂ x; unifIntMeasure x]) +
      Real.sqrt ((Real.iterLog 3 x / Real.iterLog 2 x) *
          cov[T₁ x, T₁ x; unifIntMeasure x]) *
        Real.sqrt ((Real.iterLog 3 x / Real.iterLog 2 x) *
          ∫ n, e₂ x n ^ 2 ∂unifIntMeasure x) +
      Real.sqrt ((Real.iterLog 3 x / Real.iterLog 2 x) *
          ∫ n, e₁ x n ^ 2 ∂unifIntMeasure x) *
        Real.sqrt ((Real.iterLog 3 x / Real.iterLog 2 x) *
          ∫ n, e₂ x n ^ 2 ∂unifIntMeasure x)
    have hblim : Tendsto b atTop (𝓝 0) := by
      have hm1 := (h1.sqrt).mul (hL₂.sqrt)
      have hm2 := (hL₁.sqrt).mul (h2.sqrt)
      have hm3 := (h1.sqrt).mul (h2.sqrt)
      simpa only [b, Real.sqrt_zero, zero_mul, mul_zero, add_zero] using (hm1.add hm2).add hm3
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hblim)
    filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hl2 hl3
    have hr_nn : 0 ≤ Real.iterLog 3 x / Real.iterLog 2 x := div_nonneg hl3.le hl2.le
    have hS1 : MemLp (S₁ x) 2 (unifIntMeasure x) := memLp_two_unifIntMeasure x _
    have hS2 : MemLp (S₂ x) 2 (unifIntMeasure x) := memLp_two_unifIntMeasure x _
    have hT1 : MemLp (T₁ x) 2 (unifIntMeasure x) := memLp_two_unifIntMeasure x _
    have hT2 : MemLp (T₂ x) 2 (unifIntMeasure x) := memLp_two_unifIntMeasure x _
    have he1 : MemLp (e₁ x) 2 (unifIntMeasure x) := memLp_two_unifIntMeasure x _
    have he2 : MemLp (e₂ x) 2 (unifIntMeasure x) := memLp_two_unifIntMeasure x _
    have hdecomp : cov[S₁ x, S₂ x; unifIntMeasure x] - cov[T₁ x, T₂ x; unifIntMeasure x] =
        cov[e₁ x, T₂ x; unifIntMeasure x] + cov[T₁ x, e₂ x; unifIntMeasure x] +
          cov[e₁ x, e₂ x; unifIntMeasure x] := by
      have hS1_eq : S₁ x = T₁ x + e₁ x := by ext n; dsimp [e₁]; ring
      have hS2_eq : S₂ x = T₂ x + e₂ x := by ext n; dsimp [e₂]; ring
      rw [hS1_eq, hS2_eq, covariance_add_left hT1 he1 (hT2.add he2),
        covariance_add_right hT1 hT2 he2, covariance_add_right he1 hT2 he2]
      ring
    have hcs_var : ∀ (a b : ℕ → ℝ) (A B : ℝ),
        MemLp a 2 (unifIntMeasure x) → MemLp b 2 (unifIntMeasure x) →
        Var[a; unifIntMeasure x] ≤ A → Var[b; unifIntMeasure x] ≤ B →
        (Real.iterLog 3 x / Real.iterLog 2 x) * |cov[a, b; unifIntMeasure x]| ≤
          Real.sqrt ((Real.iterLog 3 x / Real.iterLog 2 x) * A) *
            Real.sqrt ((Real.iterLog 3 x / Real.iterLog 2 x) * B) := by
      intro a b A B ha hb hA hB
      calc (Real.iterLog 3 x / Real.iterLog 2 x) * |cov[a, b; unifIntMeasure x]|
          ≤ (Real.iterLog 3 x / Real.iterLog 2 x) *
              (Real.sqrt Var[a; unifIntMeasure x] * Real.sqrt Var[b; unifIntMeasure x]) :=
            mul_le_mul_of_nonneg_left (abs_covariance_le_sqrt_variance _ ha hb) hr_nn
        _ ≤ (Real.iterLog 3 x / Real.iterLog 2 x) * (Real.sqrt A * Real.sqrt B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hA)
              (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hr_nn
        _ = _ := by
            rw [Real.sqrt_mul hr_nn, Real.sqrt_mul hr_nn]
            calc (Real.iterLog 3 x / Real.iterLog 2 x) * (Real.sqrt A * Real.sqrt B)
                = (Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
                    Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)) *
                    (Real.sqrt A * Real.sqrt B) := by rw [Real.mul_self_sqrt hr_nn]
              _ = _ := by ring
    have hve1 : Var[e₁ x; unifIntMeasure x] ≤ ∫ n, e₁ x n ^ 2 ∂unifIntMeasure x := by
      rw [variance_eq_integral he1.aemeasurable]; exact integral_sq_sub_mean_le_self _ he1
    have hve2 : Var[e₂ x; unifIntMeasure x] ≤ ∫ n, e₂ x n ^ 2 ∂unifIntMeasure x := by
      rw [variance_eq_integral he2.aemeasurable]; exact integral_sq_sub_mean_le_self _ he2
    have hvt1 : Var[T₁ x; unifIntMeasure x] ≤ cov[T₁ x, T₁ x; unifIntMeasure x] :=
      (covariance_self hT1.aemeasurable).symm.le
    have hvt2 : Var[T₂ x; unifIntMeasure x] ≤ cov[T₂ x, T₂ x; unifIntMeasure x] :=
      (covariance_self hT2.aemeasurable).symm.le
    have hcs1 := hcs_var (e₁ x) (T₂ x) _ _ he1 hT2 hve1 hvt2
    have hcs2 := hcs_var (T₁ x) (e₂ x) _ _ hT1 he2 hvt1 hve2
    have hcs3 := hcs_var (e₁ x) (e₂ x) _ _ he1 he2 hve1 hve2
    dsimp only [Function.comp_apply]
    rw [abs_mul, abs_of_nonneg hr_nn, hdecomp]
    have htri : |cov[e₁ x, T₂ x; unifIntMeasure x] + cov[T₁ x, e₂ x; unifIntMeasure x] +
        cov[e₁ x, e₂ x; unifIntMeasure x]| ≤
        |cov[e₁ x, T₂ x; unifIntMeasure x]| + |cov[T₁ x, e₂ x; unifIntMeasure x]| +
          |cov[e₁ x, e₂ x; unifIntMeasure x]| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc (Real.iterLog 3 x / Real.iterLog 2 x) * |cov[e₁ x, T₂ x; unifIntMeasure x] +
            cov[T₁ x, e₂ x; unifIntMeasure x] + cov[e₁ x, e₂ x; unifIntMeasure x]|
        ≤ (Real.iterLog 3 x / Real.iterLog 2 x) * (|cov[e₁ x, T₂ x; unifIntMeasure x]| +
            |cov[T₁ x, e₂ x; unifIntMeasure x]| + |cov[e₁ x, e₂ x; unifIntMeasure x]|) :=
          mul_le_mul_of_nonneg_left htri hr_nn
      _ = _ := by ring
      _ ≤ b x := add_le_add (add_le_add hcs1 hcs2) hcs3
  simpa only [zero_add, mul_sub, sub_add_cancel] using hdiff.add hcov

private lemma directionalMarginal_multivariateGaussian_of_eq {K : ℕ} (hK : 2 ≤ K)
    (v : EuclideanSpace ℝ (Fin (K + 1))) (σ2 : ℝ≥0)
    (hσ2 : (σ2 : ℝ) = v.ofLp ⬝ᵥ (sylowLimitCovarianceMatrix K).mulVec v.ofLp) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
      (sylowLimitCovarianceMatrix K)).directionalMarginal v = gaussianReal 0 σ2 := by
  have hpsd : (sylowLimitCovarianceMatrix K).PosSemidef :=
    (sylowLimitCovarianceMatrix_posDef hK).posSemidef
  refine Measure.ext_of_charFun (funext fun s : ℝ ↦ ?_)
  rw [MeasureTheory.charFun_directionalMarginal, charFun_multivariateGaussian hpsd (s • v),
    charFun_gaussianReal]
  have h0 : ⟪s • v, (0 : EuclideanSpace ℝ (Fin (K + 1)))⟫ = 0 := inner_zero_right _
  have hdot : (s • v).ofLp ⬝ᵥ (sylowLimitCovarianceMatrix K).mulVec (s • v).ofLp =
      s ^ 2 * (σ2 : ℝ) := by
    change (s • v.ofLp) ⬝ᵥ (sylowLimitCovarianceMatrix K).mulVec (s • v.ofLp) =
      s ^ 2 * (σ2 : ℝ)
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hσ2]
    ring
  rw [h0, hdot]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  ring_nf

end Helpers

section ReturnBounds

/-- First-moment return bound (`eq:finalLone`): for `K ≥ 2`,
`𝔼_x |T_i - T̂_i| ≤ C * log_3 x` uniformly in `i : Fin (K + 1)`. -/
theorem integral_abs_arithCoordVec_sub_trunc_le (K : ℕ) (hK : 2 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ i : Fin (K + 1),
      ∫ n, |arithCoordVec K n i - truncArithCoordVec K x n i| ∂unifIntMeasure x ≤
        C * Real.iterLog 3 x := by
  obtain ⟨Cw, hCw, hw_ev⟩ := integral_sq_nonCyclicSylow_sub_occupancy_le K (by omega)
  obtain ⟨Cc, hCc, hc_ev⟩ := integral_sq_commonTotientDedekind_sub_occupancy_le K
  obtain ⟨Ct1, hCt1, ht1_ev⟩ := integral_abs_occupancyCount_sub_trunc_le K (by omega)
  obtain ⟨Ct2, hCt2, ht2_ev⟩ := integral_abs_occupancyCount_sub_trunc_le (K + 1) (by omega)
  have he_ev : ∀ (r : ℕ) (hr : 2 ≤ r) (hrK : r ≤ K),
      ∃ C > 0, ∀ᶠ x : ℝ in atTop,
        ∫ n, ((elemAbelianSylowCount r n : ℝ) -
          ((occupancyCount (K + 1) (Sum.inl ⟨r - 2, by omega⟩) n : ℝ) -
            occupancyCount (K + 1) (Sum.inl ⟨r - 1, by omega⟩) n)) ^ 2 ∂unifIntMeasure x ≤
          C * (1 + Real.iterLog 3 x) ^ 2 :=
    fun r hr hrK ↦ integral_sq_elemAbelianSylow_sub_occupancy_le K r hr hrK
  choose Ce hCe he_ev_fn using he_ev
  let CeMax : ℝ := ∑ i : Fin (K + 1),
    if h2 : 2 ≤ i.1 then Ce i.1 h2 (Nat.lt_succ_iff.mp i.2) else 0
  have he_all : ∀ᶠ x : ℝ in atTop, ∀ i : Fin (K + 1), 2 ≤ i.1 →
      ∫ n, ((elemAbelianSylowCount i.1 n : ℝ) -
        ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
          occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)) ^ 2 ∂unifIntMeasure x ≤
        CeMax * (1 + Real.iterLog 3 x) ^ 2 := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    by_cases h2 : 2 ≤ i.1
    · filter_upwards [he_ev_fn i.1 h2 (Nat.lt_succ_iff.mp i.2)] with x hx _
      have hle : Ce i.1 h2 (Nat.lt_succ_iff.mp i.2) ≤ CeMax := by
        refine (single_le_sum (f := fun j : Fin (K + 1) ↦
          if h : 2 ≤ j.1 then Ce j.1 h (Nat.lt_succ_iff.mp j.2) else 0)
          (fun j _ ↦ by split_ifs with hj <;> [exact (hCe j.1 hj _).le; exact le_rfl])
          (mem_univ i)).trans' ?_
        split_ifs; rfl
      exact hx.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    · filter_upwards with _ h2'; exact absurd h2' h2
  have hCeMax_nn : 0 ≤ CeMax := sum_nonneg fun j _ ↦ by
    split_ifs with hj <;> [exact (hCe j.1 hj _).le; exact le_rfl]
  let Ctot : ℝ := Real.sqrt Cw + Real.sqrt Cc + 2 * Real.sqrt CeMax +
    9 * Ct1 + 18 * Ct2 + 1
  refine ⟨Ctot, by positivity, ?_⟩
  filter_upwards [hw_ev, hc_ev, ht1_ev, ht2_ev, he_all,
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1]
    with x hw hc ht1 ht2 he hl3 i
  have hl4_bd : (1 + Real.iterLog 4 x) ^ 2 ≤ 9 * Real.iterLog 3 x :=
    one_add_iterLog4_sq_le_nine_mul_iterLog3 hl3
  have hcs_unif : ∀ (f g h : ℕ → ℝ) (A B : ℝ), (∀ n, |f n| ≤ |g n| + |h n|) →
      (∫ n, g n ^ 2 ∂unifIntMeasure x ≤ A) → (∫ n, |h n| ∂unifIntMeasure x ≤ B) →
      ∫ n, |f n| ∂unifIntMeasure x ≤ Real.sqrt A + B := fun f g h A B hpt hA hB ↦ by
    have hint : ∫ n, |f n| ∂unifIntMeasure x ≤
        (∫ n, |g n| ∂unifIntMeasure x) + ∫ n, |h n| ∂unifIntMeasure x :=
      (integral_mono (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _) hpt).trans_eq
        (integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _))
    have hcs : ∫ n, |g n| ∂unifIntMeasure x ≤ Real.sqrt A := by
      rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact Real.sqrt_le_sqrt ((sq_integral_abs_le_integral_sq_unifInt x _).trans hA)
    linarith [hint, hcs, hB]
  by_cases h0 : i.1 = 0
  · have h2 : ∫ n, |(occupancyCount K (Sum.inl ⟨0, by omega⟩) n : ℝ) -
          truncOccupancyCount K (cutoffY x) (cutoffQ x)
            (Sum.inl ⟨0, by omega⟩) n| ∂unifIntMeasure x ≤ 9 * Ct1 * Real.iterLog 3 x :=
      (ht1 (Sum.inl ⟨0, by omega⟩)).trans
        ((mul_le_mul_of_nonneg_left hl4_bd hCt1.le).trans_eq (by ring))
    have hbd := hcs_unif (fun n ↦ arithCoordVec K n i - truncArithCoordVec K x n i)
      (fun n ↦ (nonCyclicSylowCount n : ℝ) - occupancyCount K (Sum.inl ⟨0, by omega⟩) n)
      (fun n ↦ (occupancyCount K (Sum.inl ⟨0, by omega⟩) n : ℝ) -
        truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inl ⟨0, by omega⟩) n)
      Cw (9 * Ct1 * Real.iterLog 3 x) (fun n ↦ by
        rw [arithCoordVec_def, truncArithCoordVec_def]; dsimp only
        simp only [h0, ↓reduceIte, show 0 < K by omega, ↓reduceDIte]
        exact abs_sub_le _ _ _) hw h2
    have hCbd : Real.sqrt Cw + 9 * Ct1 ≤ Ctot := by
      dsimp [Ctot]; linarith [Real.sqrt_nonneg Cc, Real.sqrt_nonneg CeMax, hCt2.le]
    nlinarith [le_mul_of_one_le_right (Real.sqrt_nonneg Cw) hl3]
  · by_cases h1 : i.1 = 1
    · have h2' : ∫ n, |(occupancyCount K (Sum.inr ()) n : ℝ) -
            truncOccupancyCount K (cutoffY x) (cutoffQ x)
              (Sum.inr ()) n| ∂unifIntMeasure x ≤ 9 * Ct1 * Real.iterLog 3 x :=
        (ht1 (Sum.inr ())).trans
          ((mul_le_mul_of_nonneg_left hl4_bd hCt1.le).trans_eq (by ring))
      have hbd := hcs_unif (fun n ↦ arithCoordVec K n i - truncArithCoordVec K x n i)
        (fun n ↦ (commonTotientDedekindPrimes n : ℝ) - occupancyCount K (Sum.inr ()) n)
        (fun n ↦ (occupancyCount K (Sum.inr ()) n : ℝ) -
          truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inr ()) n)
        Cc (9 * Ct1 * Real.iterLog 3 x) (fun n ↦ by
          rw [arithCoordVec_def, truncArithCoordVec_def]; dsimp only
          simp only [h1, one_ne_zero, ↓reduceIte, ↓reduceDIte]
          exact abs_sub_le _ _ _) hc h2'
      have hCbd : Real.sqrt Cc + 9 * Ct1 ≤ Ctot := by
        dsimp [Ctot]; linarith [Real.sqrt_nonneg Cw, Real.sqrt_nonneg CeMax, hCt2.le]
      nlinarith [le_mul_of_one_le_right (Real.sqrt_nonneg Cc) hl3]
    · have h2 : 2 ≤ i.1 := by omega
      have hpt : ∀ n : ℕ, |arithCoordVec K n i - truncArithCoordVec K x n i| ≤
          |(elemAbelianSylowCount i.1 n : ℝ) -
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
              occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)| +
          |(occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 2, by omega⟩) n| +
          |(occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 1, by omega⟩) n| := fun n ↦ by
        rw [arithCoordVec_def, truncArithCoordVec_def]; dsimp only
        simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]
        rw [show (elemAbelianSylowCount i.1 n : ℝ) - ((truncOccupancyCount (K + 1) (cutoffY x)
            (cutoffQ x) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 1, by omega⟩) n) = ((elemAbelianSylowCount i.1 n : ℝ) -
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
              occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)) +
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
              truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
                (Sum.inl ⟨i.1 - 2, by omega⟩) n) -
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ) -
              truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
                (Sum.inl ⟨i.1 - 1, by omega⟩) n) by ring]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hint : ∫ n, |arithCoordVec K n i - truncArithCoordVec K x n i| ∂unifIntMeasure x ≤
          (∫ n, |(elemAbelianSylowCount i.1 n : ℝ) -
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
              occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)| ∂unifIntMeasure x) +
          (∫ n, |(occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 2, by omega⟩) n| ∂unifIntMeasure x) +
          (∫ n, |(occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 1, by omega⟩) n| ∂unifIntMeasure x) :=
        (integral_mono (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _) hpt).trans_eq
          (by rw [integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _),
            integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _)])
      have hcs1 : ∫ n, |(elemAbelianSylowCount i.1 n : ℝ) -
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
              occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)| ∂unifIntMeasure x ≤
          2 * Real.sqrt CeMax * Real.iterLog 3 x := by
        have hsq := (sq_integral_abs_le_integral_sq_unifInt x _).trans (he i h2)
        rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
        calc Real.sqrt ((∫ n, _ ∂unifIntMeasure x) ^ 2)
            ≤ Real.sqrt (CeMax * (1 + Real.iterLog 3 x) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt CeMax * (1 + Real.iterLog 3 x) := by
              rw [Real.sqrt_mul hCeMax_nn, Real.sqrt_sq (by linarith)]
          _ ≤ 2 * Real.sqrt CeMax * Real.iterLog 3 x := by nlinarith [Real.sqrt_nonneg CeMax]
      have ht2a : ∫ n, |(occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 2, by omega⟩) n| ∂unifIntMeasure x ≤
          9 * Ct2 * Real.iterLog 3 x :=
        (ht2 (Sum.inl ⟨i.1 - 2, by omega⟩)).trans
          ((mul_le_mul_of_nonneg_left hl4_bd hCt2.le).trans_eq (by ring))
      have ht2b : ∫ n, |(occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 1, by omega⟩) n| ∂unifIntMeasure x ≤
          9 * Ct2 * Real.iterLog 3 x :=
        (ht2 (Sum.inl ⟨i.1 - 1, by omega⟩)).trans
          ((mul_le_mul_of_nonneg_left hl4_bd hCt2.le).trans_eq (by ring))
      have hCbd : 2 * Real.sqrt CeMax + 18 * Ct2 ≤ Ctot := by
        dsimp [Ctot]; linarith [Real.sqrt_nonneg Cw, Real.sqrt_nonneg Cc, hCt1.le]
      nlinarith [hint, hcs1, ht2a, ht2b]

/-- Second-moment return bound (`eq:finalLtwo`): for `K ≥ 2` and `i : Fin (K + 1)`,
`(log_3 x / log_2 x) * 𝔼_x (T_i - T̂_i)^2 → 0` as `x → ∞`. -/
theorem integral_sq_arithCoordVec_sub_trunc_div_scale_tendsto_zero (K : ℕ) (_hK : 2 ≤ K)
    (i : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := integral_sq_arithCoordVec_sub_truncArithCoordVec_le K (by omega)
  let up : ℝ → ℝ := fun x ↦ C * (85 * (Real.iterLog 3 x ^ 3 / Real.iterLog 2 x) +
    (Real.iterLog 3 x / Real.iterLog 2 x) ^ (1 / 3 : ℝ))
  have hup_lim : Tendsto up atTop (𝓝 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦
        (Real.iterLog 3 x / Real.iterLog 2 x) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      simpa only [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
        (tendsto_iterLog3_div_iterLog2_zero.rpow tendsto_const_nhds
          (Or.inr (by norm_num : (0 : ℝ) < 1 / 3)))
    have hs := ((tendsto_iterLog3_pow3_div_iterLog2_zero.const_mul 85).add hrpow).const_mul C
    simpa only [up, mul_zero, add_zero] using hs
  refine squeeze_zero' ?_ ?_ hup_lim
  · filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0] with x hl2 hl3
    exact mul_nonneg (div_nonneg hl3 hl2.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  · filter_upwards [hbd, (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1] with x hbx hl2 hl3
    have hr_nn : 0 ≤ Real.iterLog 3 x / Real.iterLog 2 x := div_nonneg (by linarith) hl2.le
    have hl4_bd : (1 + Real.iterLog 4 x) ^ 4 ≤ 81 * Real.iterLog 3 x ^ 2 := by
      have h1 := one_add_iterLog4_sq_le_nine_mul_iterLog3 hl3
      calc (1 + Real.iterLog 4 x) ^ 4 = ((1 + Real.iterLog 4 x) ^ 2) ^ 2 := by ring
        _ ≤ (9 * Real.iterLog 3 x) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = 81 * Real.iterLog 3 x ^ 2 := by ring
    have hl3_bd : (1 + Real.iterLog 3 x) ^ 2 ≤ 4 * Real.iterLog 3 x ^ 2 := by
      have : 1 + Real.iterLog 3 x ≤ 2 * Real.iterLog 3 x := by linarith
      nlinarith
    have hrpow_eq : (Real.iterLog 3 x / Real.iterLog 2 x) *
        (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ) =
        (Real.iterLog 3 x / Real.iterLog 2 x) ^ (1 / 3 : ℝ) := by
      have hpos : 0 < Real.iterLog 3 x / Real.iterLog 2 x := div_pos (by linarith) hl2
      rw [← inv_div (Real.iterLog 3 x) (Real.iterLog 2 x), Real.inv_rpow hpos.le,
        ← Real.rpow_neg hpos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (Real.iterLog 3 x / Real.iterLog 2 x)]
      rw [← Real.rpow_add hpos]
      norm_num
    calc (Real.iterLog 3 x / Real.iterLog 2 x) *
          ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x
        ≤ (Real.iterLog 3 x / Real.iterLog 2 x) * (C * ((1 + Real.iterLog 4 x) ^ 4 +
            (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ) +
            (1 + Real.iterLog 3 x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbx i) hr_nn
      _ = C * ((Real.iterLog 3 x / Real.iterLog 2 x) *
            ((1 + Real.iterLog 4 x) ^ 4 + (1 + Real.iterLog 3 x) ^ 2) +
            (Real.iterLog 3 x / Real.iterLog 2 x) *
              (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ C * ((Real.iterLog 3 x / Real.iterLog 2 x) *
            (85 * Real.iterLog 3 x ^ 2) +
            (Real.iterLog 3 x / Real.iterLog 2 x) ^ (1 / 3 : ℝ)) := by
          rw [hrpow_eq]
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (by linarith) hr_nn) le_rfl) hC.le
      _ = up x := by dsimp [up]; ring

end ReturnBounds

section JointTheorem

/-- **Arithmetic mean approximation (`thm:joint`)**: for `K ≥ 2`,
`|𝔼_x T_i - centerVec K x i| ≤ O_K(log_3 x)` uniformly in `i : Fin (K + 1)`. -/
theorem abs_integral_arithCoordVec_sub_centerVec_le (K : ℕ) (hK : 2 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ i : Fin (K + 1),
      |∫ n, arithCoordVec K n i ∂unifIntMeasure x - centerVec K x i| ≤
        C * Real.iterLog 3 x := by
  obtain ⟨C₁, hC₁, hL1⟩ := integral_abs_arithCoordVec_sub_trunc_le K hK
  obtain ⟨C₂, hC₂, hMean⟩ := abs_integral_truncArithCoordVec_sub_centerVec_le K hK
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  filter_upwards [hL1, hMean] with x hx1 hx2 i
  have hdiff : |∫ n, arithCoordVec K n i ∂unifIntMeasure x -
      ∫ n, truncArithCoordVec K x n i ∂unifIntMeasure x| ≤ C₁ * Real.iterLog 3 x := by
    rw [← integral_sub (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _)]
    exact (abs_integral_le_integral_abs).trans (hx1 i)
  calc |∫ n, arithCoordVec K n i ∂unifIntMeasure x - centerVec K x i|
      ≤ |∫ n, arithCoordVec K n i ∂unifIntMeasure x -
          ∫ n, truncArithCoordVec K x n i ∂unifIntMeasure x| +
        |∫ n, truncArithCoordVec K x n i ∂unifIntMeasure x - centerVec K x i| :=
        abs_sub_le _ _ _
    _ ≤ C₁ * Real.iterLog 3 x + C₂ * Real.iterLog 3 x := add_le_add hdiff (hx2 i)
    _ = (C₁ + C₂) * Real.iterLog 3 x := by ring

/-- **Arithmetic covariance asymptotics (`thm:joint`)**: for `K ≥ 2` and `i, j : Fin (K + 1)`,
`(log_3 x / log_2 x) * Cov_x(T_i, T_j) → (Σ_K)_{ij}` as `x → ∞`. -/
theorem tendsto_cov_arithCoordVec (K : ℕ) (hK : 2 ≤ K) (i j : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      cov[fun n ↦ arithCoordVec K n i, fun n ↦ arithCoordVec K n j; unifIntMeasure x])
      atTop (𝓝 (sylowLimitCovarianceMatrix K i j)) :=
  tendsto_cov_of_l2_perturbation
    (tendsto_cov_truncArithCoordVec K hK i j)
    (integral_sq_arithCoordVec_sub_trunc_div_scale_tendsto_zero K hK i)
    (integral_sq_arithCoordVec_sub_trunc_div_scale_tendsto_zero K hK j)
    ⟨sylowLimitCovarianceMatrix K i i, tendsto_cov_truncArithCoordVec K hK i i⟩
    ⟨sylowLimitCovarianceMatrix K j j, tendsto_cov_truncArithCoordVec K hK j j⟩

/-- **Joint Gaussian limit centered at exact arithmetic means (`thm:joint`)**: for `K ≥ 2`,
`√(log_3 x / log_2 x) (T - 𝔼_x T)` converges in distribution under `unifIntMeasure x` to
`multivariateGaussian 0 (sylowLimitCovarianceMatrix K)`. -/
theorem tendstoInDistribution_arithCoordVec_center_mean (K : ℕ) (hK : 2 ≤ K) :
    TendstoInDistribution
      (fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
        Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
          (arithCoordVec K n i - ∫ m, arithCoordVec K m i ∂unifIntMeasure x))
      atTop id unifIntMeasure
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
        (sylowLimitCovarianceMatrix K)) := by
  let E := EuclideanSpace ℝ (Fin (K + 1))
  let scale : ℝ → ℝ := fun x ↦ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)
  let X : ℝ → ℕ → E := fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
    scale x * (truncArithCoordVec K x n i - ∫ m, truncArithCoordVec K x m i ∂unifIntMeasure x)
  let Y : ℝ → ℕ → E := fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
    scale x * (arithCoordVec K n i - ∫ m, arithCoordVec K m i ∂unifIntMeasure x)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_truncArithCoordVec_center_mean K hK)
    (fun _ ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
  have hsum_lim : Tendsto (fun x : ℝ ↦
      (∑ i : Fin (K + 1), (Real.iterLog 3 x / Real.iterLog 2 x) *
        ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x) / ε ^ 2)
      atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin (K + 1))) fun i _ ↦
      integral_sq_arithCoordVec_sub_trunc_div_scale_tendsto_zero K hK i
    simpa only [Finset.sum_const_zero, zero_div] using hsum.div_const (ε ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_lim
  filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0] with x hl2 hl3
  have h_int_dist : ∫ n, dist (Y x n) (X x n) ^ 2 ∂unifIntMeasure x ≤
      ∑ i : Fin (K + 1), (scale x) ^ 2 *
        ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x := by
    have hpt : ∀ n : ℕ, dist (Y x n) (X x n) ^ 2 = ∑ i : Fin (K + 1), (scale x) ^ 2 *
        ((arithCoordVec K n i - truncArithCoordVec K x n i) -
          ∫ m, (arithCoordVec K m i - truncArithCoordVec K x m i) ∂unifIntMeasure x) ^ 2 :=
      fun n ↦ by
        rw [EuclideanSpace.dist_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.dist_eq, sq_abs, integral_sub (integrable_unifIntMeasure x _)
          (integrable_unifIntMeasure x _)]
        dsimp only [Y, X]; ring
    simp_rw [hpt, integral_finsetSum Finset.univ fun _ _ ↦ integrable_unifIntMeasure x _,
      integral_const_mul]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact integral_sq_sub_mean_le_self _ (memLp_two_unifIntMeasure x _)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := unifIntMeasure x)
    (ae_of_all _ fun n ↦ sq_nonneg (dist (Y x n) (X x n)))
    (integrable_unifIntMeasure x _) (ε ^ 2)
  have hset : {n : ℕ | ε ≤ dist (Y x n) (X x n)} =
      {n : ℕ | ε ^ 2 ≤ dist (Y x n) (X x n) ^ 2} := by
    ext n; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
      fun h ↦ by nlinarith [dist_nonneg (x := Y x n) (y := X x n)]⟩
  have hsq_scale : scale x ^ 2 = Real.iterLog 3 x / Real.iterLog 2 x :=
    Real.sq_sqrt (div_nonneg hl3 hl2.le)
  have hsq_eq : ∑ i : Fin (K + 1), (scale x) ^ 2 *
        ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x =
      ∑ i : Fin (K + 1), (Real.iterLog 3 x / Real.iterLog 2 x) *
        ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x := by
    simp_rw [hsq_scale]
  rw [hset, measureReal_def, le_div_iff₀ (pow_pos hε 2), ← hsq_eq]
  calc (unifIntMeasure x {n | ε ^ 2 ≤ dist (Y x n) (X x n) ^ 2}).toReal * ε ^ 2
      = ε ^ 2 * (unifIntMeasure x {n | ε ^ 2 ≤ dist (Y x n) (X x n) ^ 2}).toReal := mul_comm _ _
    _ ≤ ∫ n, dist (Y x n) (X x n) ^ 2 ∂unifIntMeasure x := hmk
    _ ≤ ∑ i : Fin (K + 1), (scale x) ^ 2 *
        ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x :=
        h_int_dist

/-- Transfers `TendstoInDistribution` across coordinatewise `O(log_3 x * √(log_3 x / log_2 x))`
mean shifts. -/
lemma tendstoInDistribution_of_coord_diff_le {K : ℕ}
    {X Y : ℝ → ℕ → EuclideanSpace ℝ (Fin (K + 1))}
    {μ : Measure (EuclideanSpace ℝ (Fin (K + 1)))} [IsProbabilityMeasure μ]
    (hX : TendstoInDistribution X atTop id unifIntMeasure μ)
    (hY_meas : ∀ x : ℝ, AEMeasurable (Y x) (unifIntMeasure x))
    (C : ℝ) (hC : 0 < C)
    (hdiff : ∀ᶠ x : ℝ in atTop, ∀ (n : ℕ) (i : Fin (K + 1)),
      dist (Y x n i) (X x n i) ≤
        C * (Real.iterLog 3 x * Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x))) :
    TendstoInDistribution Y atTop id unifIntMeasure μ := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hX hY_meas fun ε hε ↦ ?_
  have hlim : Tendsto (fun x : ℝ ↦ Real.sqrt (K + 1 : ℝ) *
      (C * (Real.iterLog 3 x * Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_iterLog3_mul_sqrt_ratio_zero.const_mul C).const_mul (Real.sqrt (K + 1 : ℝ)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hdiff, (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0,
    hlim.eventually_lt_const hε] with x hx_diff hl3 hlt
  have h_empty : {n : ℕ | ε ≤ dist (Y x n) (X x n)} = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    let B : ℝ := C * (Real.iterLog 3 x * Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x))
    have hsq : dist (Y x n) (X x n) ^ 2 ≤ (Real.sqrt (K + 1 : ℝ) * B) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      have hcomp : ∀ i : Fin (K + 1), dist (Y x n i) (X x n i) ^ 2 ≤ B ^ 2 := fun i ↦
        pow_le_pow_left₀ dist_nonneg (hx_diff n i) 2
      calc ∑ i : Fin (K + 1), dist (Y x n i) (X x n i) ^ 2
          ≤ ∑ _i : Fin (K + 1), B ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp i
        _ = ((K : ℝ) + 1) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Real.sqrt ((K : ℝ) + 1) * B) ^ 2 := by
            symm; rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)]
    have hnn : 0 ≤ Real.sqrt (K + 1 : ℝ) * B :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC.le (mul_nonneg hl3 (Real.sqrt_nonneg _)))
    have hdist_lt : dist (Y x n) (X x n) < ε := by
      have : dist (Y x n) (X x n) ≤ Real.sqrt (K + 1 : ℝ) * B := by
        nlinarith [dist_nonneg (x := Y x n) (y := X x n)]
      exact this.trans_lt hlt
    exact not_le_of_gt hdist_lt
  rw [h_empty, measureReal_empty]

/-- **Main joint Gaussian limit theorem (`thm:joint`, `eq:joint`)**: for `K ≥ 2`,
`√(log_3 x / log_2 x) (T(n) - centerVec K x)` converges in distribution under `unifIntMeasure x`
to `multivariateGaussian 0 (sylowLimitCovarianceMatrix K)`. -/
theorem tendstoInDistribution_arithCoordVec (K : ℕ) (hK : 2 ≤ K) :
    TendstoInDistribution
      (fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
        Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
          (arithCoordVec K n i - centerVec K x i))
      atTop id unifIntMeasure
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
        (sylowLimitCovarianceMatrix K)) := by
  obtain ⟨C, hC, hMean⟩ := abs_integral_arithCoordVec_sub_centerVec_le K hK
  refine tendstoInDistribution_of_coord_diff_le
    (tendstoInDistribution_arithCoordVec_center_mean K hK)
    (fun _ ↦ (measurable_of_countable _).aemeasurable) C hC ?_
  filter_upwards [hMean] with x hx_mean n i
  rw [Real.dist_eq]
  have hsub : Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        (arithCoordVec K n i - centerVec K x i) -
      Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        (arithCoordVec K n i - ∫ m, arithCoordVec K m i ∂unifIntMeasure x) =
      Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        (∫ m, arithCoordVec K m i ∂unifIntMeasure x - centerVec K x i) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        |∫ m, arithCoordVec K m i ∂unifIntMeasure x - centerVec K x i|
      ≤ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) * (C * Real.iterLog 3 x) :=
        mul_le_mul_of_nonneg_left (hx_mean i) (Real.sqrt_nonneg _)
    _ = C * (Real.iterLog 3 x * Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)) := by ring

/-- **Leading center asymptotics (`thm:joint`)**: for `K ≥ 2` and `i : Fin (K + 1)`,
`centerVec K x i / (log_2 x / log_3 x)` converges to `1`, `2 * log 2`, or `1 / (i(i - 1))`. -/
theorem tendsto_centerVec_div_scale (K : ℕ) (_hK : 2 ≤ K) (i : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦ centerVec K x i / (Real.iterLog 2 x / Real.iterLog 3 x))
      atTop (𝓝 (if i.1 = 0 then 1 else if i.1 = 1 then 2 * Real.log 2
        else 1 / ((i.1 : ℝ) * ((i.1 : ℝ) - 1)))) := by
  by_cases h0 : i.1 = 0
  · simp only [h0, ↓reduceIte, centerVec_def]; exact tendsto_centerW_div_scale
  · by_cases h1 : i.1 = 1
    · simp only [h1, ↓reduceIte, centerVec_def]; exact tendsto_centerC_div_scale
    · have h2 : 2 ≤ i.1 := by omega
      simp only [h0, h1, ↓reduceIte, centerVec_def]; exact tendsto_centerB_div_scale h2

end JointTheorem

section ScalarCorollaries

private lemma tendstoInDistribution_proj_arithCoordVec {K : ℕ} (hK : 2 ≤ K)
    {Y : ℝ → ℕ → EuclideanSpace ℝ (Fin (K + 1))}
    (hY : TendstoInDistribution Y atTop id unifIntMeasure
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
        (sylowLimitCovarianceMatrix K)))
    (v : EuclideanSpace ℝ (Fin (K + 1)))
    (hv : v.ofLp ⬝ᵥ (sylowLimitCovarianceMatrix K).mulVec v.ofLp = 1) :
    TendstoInDistribution (fun x n ↦ ⟪Y x n, v⟫) atTop id unifIntMeasure
      (gaussianReal 0 1) := by
  have hcomp := hY.continuous_comp (g := fun y : EuclideanSpace ℝ (Fin (K + 1)) ↦ ⟪y, v⟫)
    (by fun_prop)
  have hmarg : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
      (sylowLimitCovarianceMatrix K)).map (fun y ↦ ⟪y, v⟫) = gaussianReal 0 1 := by
    simpa [Measure.directionalMarginal_def] using
      directionalMarginal_multivariateGaussian_of_eq hK v 1 (by simpa using hv.symm)
  refine ⟨hcomp.forall_aemeasurable, aemeasurable_id, ?_⟩
  have heq : (⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
        (sylowLimitCovarianceMatrix K)).map (fun y ↦ ⟪y, v⟫), inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [hmarg]
  exact heq ▸ hcomp.tendsto

/-- **Variance asymptotic for `W` (`cor:scalar`)**:
`Var_x W / ((1 / 2) * log_2 x / log_3 x) → 1`. -/
theorem tendsto_var_nonCyclicSylowCount :
    Tendsto (fun x : ℝ ↦ Var[fun n ↦ (nonCyclicSylowCount n : ℝ); unifIntMeasure x] /
      ((1 / 2 : ℝ) * (Real.iterLog 2 x / Real.iterLog 3 x))) atTop (𝓝 1) := by
  have hcov := (tendsto_cov_arithCoordVec 2 (by omega) 0 0).div_const (1 / 2 : ℝ)
  have hsig : sylowLimitCovarianceMatrix 2 0 0 = 1 / 2 := by
    simp [sylowLimitCovarianceMatrix_def]
  rw [hsig, div_self (by norm_num)] at hcov
  refine hcov.congr fun x ↦ ?_
  have heq : (fun n ↦ (nonCyclicSylowCount n : ℝ)) = fun n ↦ arithCoordVec 2 n 0 := by
    ext n; simp [arithCoordVec_def]
  rw [heq, ← covariance_self Measurable.of_discrete.aemeasurable]
  field_simp

/-- **Variance asymptotic for `C` (`cor:scalar`)**:
`Var_x C / (6 * log (9 / 8) * log_2 x / log_3 x) → 1`. -/
theorem tendsto_var_commonTotientDedekindPrimes :
    Tendsto (fun x : ℝ ↦
      Var[fun n ↦ (commonTotientDedekindPrimes n : ℝ); unifIntMeasure x] /
        (6 * Real.log (9 / 8) * (Real.iterLog 2 x / Real.iterLog 3 x))) atTop (𝓝 1) := by
  have hlog_pos : 0 < 6 * Real.log (9 / 8) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hcov := (tendsto_cov_arithCoordVec 2 (by omega) 1 1).div_const (6 * Real.log (9 / 8))
  have hsig : sylowLimitCovarianceMatrix 2 1 1 = 6 * Real.log (9 / 8) := by
    simp [sylowLimitCovarianceMatrix_def]
  rw [hsig, div_self hlog_pos.ne'] at hcov
  refine hcov.congr fun x ↦ ?_
  have heq : (fun n ↦ (commonTotientDedekindPrimes n : ℝ)) = fun n ↦ arithCoordVec 2 n 1 := by
    ext n; simp [arithCoordVec_def]
  rw [heq, ← covariance_self Measurable.of_discrete.aemeasurable]
  field_simp [hlog_pos.ne']

private lemma basisVec_dot_cov_eq_one (k : Fin 3) {c : ℝ} (hc : 0 < c)
    (hsig : sylowLimitCovarianceMatrix 2 k k = c) :
    (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = k then (Real.sqrt c)⁻¹ else 0)).ofLp ⬝ᵥ
      (sylowLimitCovarianceMatrix 2).mulVec
        (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = k then (Real.sqrt c)⁻¹ else 0)).ofLp = 1 := by
  have hv_sum :
      (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = k then (Real.sqrt c)⁻¹ else 0)).ofLp ⬝ᵥ
      (sylowLimitCovarianceMatrix 2).mulVec
        (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = k then (Real.sqrt c)⁻¹ else 0)).ofLp =
      (Real.sqrt c)⁻¹ * (sylowLimitCovarianceMatrix 2 k k * (Real.sqrt c)⁻¹) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs
    · intro i _ hi; simp [hi]
    · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs
  rw [hv_sum, hsig]
  field_simp [(Real.sqrt_pos.mpr hc).ne']
  exact (Real.sq_sqrt hc.le).symm

private lemma inner_basisVec_scale (k : Fin 3) {c l2 l3 : ℝ} (hc : 0 < c) (_hl2 : 0 < l2)
    (_hl3 : 0 < l3) (f : Fin 3 → ℝ) :
    f k / Real.sqrt (c * l2 / l3) =
      ⟪WithLp.toLp 2 fun i : Fin 3 ↦ Real.sqrt (l3 / l2) * f i,
        WithLp.toLp 2 fun i : Fin 3 ↦ if i = k then (Real.sqrt c)⁻¹ else 0⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single k]
  · simp only [↓reduceIte, RCLike.inner_apply, conj_trivial]
    have hinv : (Real.sqrt (c * l2 / l3))⁻¹ = (Real.sqrt c)⁻¹ * Real.sqrt (l3 / l2) := by
      rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr hc.le), inv_div]
      congr 1; ring
    rw [div_eq_mul_inv (f k), hinv]; ring
  · intro i _ hi; simp [hi]
  · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs

private lemma tendstoInDistribution_coord_std (k : Fin 3) {c : ℝ} (hc : 0 < c)
    (hsig : sylowLimitCovarianceMatrix 2 k k = c) :
    TendstoInDistribution
      (fun x n ↦ (arithCoordVec 2 n k - centerVec 2 x k) /
        Real.sqrt (c * Real.iterLog 2 x / Real.iterLog 3 x))
      atTop id unifIntMeasure (gaussianReal 0 1) := by
  let v : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i : Fin 3 ↦ if i = k then (Real.sqrt c)⁻¹ else 0
  have hproj := tendstoInDistribution_proj_arithCoordVec (by omega)
    (tendstoInDistribution_arithCoordVec 2 (by omega)) v (basisVec_dot_cov_eq_one k hc hsig)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hproj
    (fun _ ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hl2 hl3
  have heq : ∀ n : ℕ, (arithCoordVec 2 n k - centerVec 2 x k) /
      Real.sqrt (c * Real.iterLog 2 x / Real.iterLog 3 x) =
      ⟪WithLp.toLp 2 fun i : Fin 3 ↦ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        (arithCoordVec 2 n i - centerVec 2 x i), v⟫ := fun n ↦
    inner_basisVec_scale k hc hl2 hl3 (fun i ↦ arithCoordVec 2 n i - centerVec 2 x i)
  simp_rw [heq, dist_self]
  have hem : {n : ℕ | ε ≤ (0 : ℝ)} = ∅ := by ext n; simp [not_le_of_gt hε]
  rw [hem, measureReal_empty]

private lemma tendstoInDistribution_coord_exactStd (k : Fin 3) {c : ℝ} (hc : 0 < c)
    (hsig : sylowLimitCovarianceMatrix 2 k k = c)
    (hvar_lim : Tendsto (fun x : ℝ ↦
      Var[fun m ↦ arithCoordVec 2 m k; unifIntMeasure x] /
        (c * (Real.iterLog 2 x / Real.iterLog 3 x))) atTop (𝓝 1)) :
    TendstoInDistribution
      (fun x n ↦ (arithCoordVec 2 n k - ∫ m, arithCoordVec 2 m k ∂unifIntMeasure x) /
        Real.sqrt Var[fun m ↦ arithCoordVec 2 m k; unifIntMeasure x])
      atTop id unifIntMeasure (gaussianReal 0 1) := by
  let v : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i : Fin 3 ↦ if i = k then (Real.sqrt c)⁻¹ else 0
  have hproj := tendstoInDistribution_proj_arithCoordVec (by omega)
    (tendstoInDistribution_arithCoordVec_center_mean 2 (by omega)) v
    (basisVec_dot_cov_eq_one k hc hsig)
  let s : ℝ → ℕ → ℝ := fun x _ ↦
    Real.sqrt (Var[fun m ↦ arithCoordVec 2 m k; unifIntMeasure x] /
      (c * Real.iterLog 2 x / Real.iterLog 3 x))
  have hs_lim : Tendsto (fun x ↦ s x 0) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦
        Var[fun m ↦ arithCoordVec 2 m k; unifIntMeasure x] /
          (c * Real.iterLog 2 x / Real.iterLog 3 x)) atTop (𝓝 1) :=
      hvar_lim.congr fun x ↦ by ring
    simpa only [s, Real.sqrt_one] using h1.sqrt
  have hdiv := hproj.div_of_tendsto_measure_abs_sub_ge (c := (1 : ℝ)) one_ne_zero
    (fun _ ↦ aemeasurable_const) fun ε hε ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds 1 hε)] with x hx
      have hem : {n : ℕ | ε ≤ |s x n - 1|} = ∅ := by
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact not_le_of_gt (by simpa [s, Real.dist_eq] using hx)
      rw [hem, measureReal_empty]
  have hdiv_id : TendstoInDistribution
      (fun x n ↦ ⟪WithLp.toLp 2 fun i : Fin 3 ↦
        Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
          (arithCoordVec 2 n i - ∫ m, arithCoordVec 2 m i ∂unifIntMeasure x), v⟫ / s x n)
      atTop id unifIntMeasure (gaussianReal 0 1) := by
    simpa only [div_one] using hdiv
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv_id
    (fun _ ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0,
    hvar_lim.eventually (Ioi_mem_nhds zero_lt_one)] with x hl2 hl3 hvar_pos
  have hvp : 0 < Var[fun m ↦ arithCoordVec 2 m k; unifIntMeasure x] := by
    have hden : 0 < c * (Real.iterLog 2 x / Real.iterLog 3 x) := mul_pos hc (div_pos hl2 hl3)
    exact (div_pos_iff.mp hvar_pos).elim (fun h ↦ h.1) (fun h ↦ absurd hden h.2.not_gt)
  have heq : ∀ n : ℕ, (arithCoordVec 2 n k - ∫ m, arithCoordVec 2 m k ∂unifIntMeasure x) /
      Real.sqrt Var[fun m ↦ arithCoordVec 2 m k; unifIntMeasure x] =
      ⟪WithLp.toLp 2 fun i : Fin 3 ↦ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        (arithCoordVec 2 n i - ∫ m, arithCoordVec 2 m i ∂unifIntMeasure x), v⟫ / s x n :=
    fun n ↦ by
      rw [← inner_basisVec_scale k hc hl2 hl3
        (fun i ↦ arithCoordVec 2 n i - ∫ m, arithCoordVec 2 m i ∂unifIntMeasure x)]
      dsimp only [s]
      rw [Real.sqrt_div hvp.le, div_div_div_cancel_right₀
        (Real.sqrt_pos.mpr (div_pos (mul_pos hc hl2) hl3)).ne']
  simp_rw [heq, dist_self]
  have hem : {n : ℕ | ε ≤ (0 : ℝ)} = ∅ := by ext n; simp [not_le_of_gt hε]
  rw [hem, measureReal_empty]

/-- **Standardized Gaussian limit for `W` (`cor:scalar`)**:
`(W(n) - centerW x) / √(log_2 x / (2 * log_3 x))` converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_nonCyclicSylowCount_std :
    TendstoInDistribution
      (fun x n ↦ ((nonCyclicSylowCount n : ℝ) - centerW x) /
        Real.sqrt (Real.iterLog 2 x / (2 * Real.iterLog 3 x)))
      atTop id unifIntMeasure (gaussianReal 0 1) := by
  have h := tendstoInDistribution_coord_std 0 (c := 1 / 2) (by norm_num)
    (by simp [sylowLimitCovarianceMatrix_def])
  refine h.congr (fun x ↦ ae_of_all _ fun n ↦ ?_) EventuallyEq.rfl
  simp only [arithCoordVec_def, centerVec_def, Fin.isValue, Fin.val_zero, ↓reduceIte]
  congr 2; ring

/-- **Exact-mean and exact-std Gaussian limit for `W` (`cor:scalar`)**:
`(W(n) - 𝔼_x W) / √(Var_x W)` converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_nonCyclicSylowCount_exactStd :
    TendstoInDistribution
      (fun x n ↦ ((nonCyclicSylowCount n : ℝ) -
          ∫ m, (nonCyclicSylowCount m : ℝ) ∂unifIntMeasure x) /
        Real.sqrt Var[fun m ↦ (nonCyclicSylowCount m : ℝ); unifIntMeasure x])
      atTop id unifIntMeasure (gaussianReal 0 1) := by
  have h := tendstoInDistribution_coord_exactStd 0 (c := 1 / 2) (by norm_num)
    (by simp [sylowLimitCovarianceMatrix_def])
    (by simpa [arithCoordVec_def] using tendsto_var_nonCyclicSylowCount)
  simpa only [arithCoordVec_def, Fin.isValue, Fin.val_zero, ↓reduceIte] using h

/-- **Standardized Gaussian limit for `C` (`cor:scalar`)**:
`(C(n) - centerC x) / √(6 * log (9 / 8) * log_2 x / log_3 x)` converges in distribution to
`N(0, 1)`. -/
theorem tendstoInDistribution_commonTotientDedekindPrimes_std :
    TendstoInDistribution
      (fun x n ↦ ((commonTotientDedekindPrimes n : ℝ) - centerC x) /
        Real.sqrt (6 * Real.log (9 / 8) * Real.iterLog 2 x / Real.iterLog 3 x))
      atTop id unifIntMeasure (gaussianReal 0 1) := by
  have h := tendstoInDistribution_coord_std 1 (c := 6 * Real.log (9 / 8))
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    (by simp [sylowLimitCovarianceMatrix_def])
  simpa only [arithCoordVec_def, centerVec_def, Fin.isValue, Fin.val_one, one_ne_zero,
    ↓reduceIte] using h

/-- **Exact-mean and exact-std Gaussian limit for `C` (`cor:scalar`)**:
`(C(n) - 𝔼_x C) / √(Var_x C)` converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_commonTotientDedekindPrimes_exactStd :
    TendstoInDistribution
      (fun x n ↦ ((commonTotientDedekindPrimes n : ℝ) -
          ∫ m, (commonTotientDedekindPrimes m : ℝ) ∂unifIntMeasure x) /
        Real.sqrt Var[fun m ↦ (commonTotientDedekindPrimes m : ℝ); unifIntMeasure x])
      atTop id unifIntMeasure (gaussianReal 0 1) := by
  have h := tendstoInDistribution_coord_exactStd 1 (c := 6 * Real.log (9 / 8))
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    (by simp [sylowLimitCovarianceMatrix_def])
    (by simpa [arithCoordVec_def] using tendsto_var_commonTotientDedekindPrimes)
  simpa only [arithCoordVec_def, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte] using h

/-- **Interval proportion limit for `W` (`cor:scalar`)**: for all `a < b`,
`ℙ_x(a < (W(n) - centerW x) / √(log_2 x / (2 * log_3 x)) ≤ b) → Φ(b) - Φ(a)`. -/
theorem tendsto_measureReal_Ioc_nonCyclicSylowCount {a b : ℝ} (hab : a < b) :
    Tendsto (fun x : ℝ ↦ (unifIntMeasure x).real
      {n : ℕ | a < ((nonCyclicSylowCount n : ℝ) - centerW x) /
          Real.sqrt (Real.iterLog 2 x / (2 * Real.iterLog 3 x)) ∧
        ((nonCyclicSylowCount n : ℝ) - centerW x) /
          Real.sqrt (Real.iterLog 2 x / (2 * Real.iterLog 3 x)) ≤ b})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Ioc a b))) := by
  let Y : ℝ → ℕ → ℝ := fun x n ↦ ((nonCyclicSylowCount n : ℝ) - centerW x) /
    Real.sqrt (Real.iterLog 2 x / (2 * Real.iterLog 3 x))
  have hdist : TendstoInDistribution Y atTop id unifIntMeasure (gaussianReal 0 1) :=
    tendstoInDistribution_nonCyclicSylowCount_std
  have hnull : NullSingletonClass ((gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    simpa only [Measure.map_id] using nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    (fun _ ↦ (measurable_of_countable _).aemeasurable) aemeasurable_id).mp hdist
  have hc_lim : ∀ t : ℝ,
      Tendsto (fun x : ℝ ↦ (unifIntMeasure x).real {n : ℕ | Y x n ≤ t})
        atTop (𝓝 ((gaussianReal 0 1).real {z : ℝ | z ≤ t})) := fun t ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun x ↦ ?_) hpolya)
    rw [Real.norm_eq_abs]
    refine le_csSup (bddAbove_range_abs_measureReal_le_sub (unifIntMeasure x) (gaussianReal 0 1)
      (Y x) id) ⟨t, rfl⟩
  have hsub2 : Set.Iic a ⊆ Set.Iic b := fun _ hz ↦ le_trans hz hab.le
  have hdiff2 : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
    ext z; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le, and_comm]
  have h_rhs : (gaussianReal 0 1).real (Set.Ioc a b) =
      (gaussianReal 0 1).real {z : ℝ | z ≤ b} -
        (gaussianReal 0 1).real {z : ℝ | z ≤ a} := by
    rw [hdiff2, measureReal_sdiff hsub2 measurableSet_Iic]; rfl
  rw [h_rhs]
  refine ((hc_lim b).sub (hc_lim a)).congr' (Eventually.of_forall fun x ↦ ?_)
  have hsub1 : {n : ℕ | Y x n ≤ a} ⊆ {n : ℕ | Y x n ≤ b} :=
    fun _ hn ↦ le_trans hn hab.le
  have hdiff1 : {n : ℕ | a < Y x n ∧ Y x n ≤ b} =
      {n : ℕ | Y x n ≤ b} \ {n : ℕ | Y x n ≤ a} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le, and_comm]
  change (unifIntMeasure x).real {n : ℕ | Y x n ≤ b} -
      (unifIntMeasure x).real {n : ℕ | Y x n ≤ a} =
    (unifIntMeasure x).real {n : ℕ | a < Y x n ∧ Y x n ≤ b}
  rw [hdiff1, measureReal_sdiff hsub1 MeasurableSet.of_discrete]

end ScalarCorollaries

end ProbabilityTheory

namespace Nat

open ArithmeticFunction ProbabilityTheory

section NormalOrders

private lemma variance_eq_var_add_mean_sub_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) (a : ℝ) :
    ∫ ω, (f ω - a) ^ 2 ∂P = Var[f; P] + (∫ ω, f ω ∂P - a) ^ 2 := by
  have hf1 : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have h1 : ∫ ω, f ω ^ 2 - 2 * a * f ω ∂P =
      (∫ ω, f ω ^ 2 ∂P) - 2 * a * (∫ ω, f ω ∂P) := by
    simpa only [Pi.sub_apply, integral_const_mul] using integral_sub hf2 (hf1.const_mul (2 * a))
  have h2 : ∫ ω, (f ω ^ 2 - 2 * a * f ω) + a ^ 2 ∂P =
      (∫ ω, f ω ^ 2 - 2 * a * f ω ∂P) + ∫ _ω, a ^ 2 ∂P :=
    integral_add (f := fun ω ↦ f ω ^ 2 - 2 * a * f ω) (g := fun _ ↦ a ^ 2)
      (hf2.sub (hf1.const_mul (2 * a))) (integrable_const _)
  have hvar := variance_eq_sub hf
  simp only [Pi.pow_apply] at hvar
  have hsq : (fun ω ↦ (f ω - a) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * a * f ω) + a ^ 2 := by
    ext ω; ring
  rw [hsq, h2, h1, hvar, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul]
  ring

private lemma uniform_iterLog2_div_iterLog3_ratio {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, Real.sqrt (N : ℝ) ≤ (n : ℝ) → n ≤ N →
      (1 - δ) * (Real.iterLog 2 N / Real.iterLog 3 N) ≤
        Real.iterLog 2 n / Real.iterLog 3 n ∧
      Real.iterLog 2 n / Real.iterLog 3 n ≤
        (Real.iterLog 2 N / Real.iterLog 3 N) / (1 - δ) := by
  have hexp4 : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl2_N : Tendsto (fun N : ℕ ↦ Real.iterLog 2 (N : ℝ)) atTop atTop :=
    (Real.tendsto_iterLog_atTop 2).comp tendsto_natCast_atTop_atTop
  have hl3_N : Tendsto (fun N : ℕ ↦ Real.iterLog 3 (N : ℝ)) atTop atTop :=
    (Real.tendsto_iterLog_atTop 3).comp tendsto_natCast_atTop_atTop
  filter_upwards [hexp4.eventually_gt_atTop (Real.exp (Real.exp (Real.exp (Real.exp 1)))),
    hl2_N.eventually_ge_atTop (Real.log 2 / δ), hl3_N.eventually_ge_atTop (Real.log 2 / δ),
    hl3_N.eventually_gt_atTop 0] with N hsqrt hl2_d hl3_d hl3_pos n hn_lo hn_hi
  have hl2_pos : 0 < Real.iterLog 2 (N : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.log 2 / δ) hl2_d
  have hlog2_le2 : Real.log 2 ≤ δ * Real.iterLog 2 (N : ℝ) := (div_le_iff₀' hδ0).mp hl2_d
  have hlog2_le3 : Real.log 2 ≤ δ * Real.iterLog 3 (N : ℝ) := (div_le_iff₀' hδ0).mp hl3_d
  have hn_pos : (0 : ℝ) < n :=
    lt_of_lt_of_le (Real.exp_pos (Real.exp (Real.exp (Real.exp 1)))) (hsqrt.le.trans hn_lo)
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le hn_pos (by exact_mod_cast hn_hi)
  have hlog_n_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast hn_hi)
  have hlog_n_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hN_pos) hn_lo
    have h2 : (2 : ℝ) * Real.log (Real.sqrt (N : ℝ)) = Real.log (N : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hN_pos.le]
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have hN1 : (1 : ℝ) < Real.sqrt (N : ℝ) := lt_trans (by
      linarith [Real.add_one_lt_exp (Real.exp_pos (Real.exp (Real.exp 1))).ne',
        Real.add_one_lt_exp (Real.exp_pos (Real.exp 1)).ne',
        Real.exp_pos (Real.exp 1), Real.exp_pos (1 : ℝ)]) hsqrt
    exact lt_trans (Real.exp_pos _) ((Real.lt_log_iff_exp_lt hN_pos).mpr
      (hsqrt.trans_le (by nlinarith [Real.sq_sqrt hN_pos.le])))
  have hl2_n_le : Real.iterLog 2 (n : ℝ) ≤ Real.iterLog 2 (N : ℝ) := by
    rw [Real.iterLog_two, Real.iterLog_two]; exact Real.log_le_log (by linarith) hlog_n_le
  have hl2_n_ge : (1 - δ) * Real.iterLog 2 (N : ℝ) ≤ Real.iterLog 2 (n : ℝ) := by
    have h1 : Real.iterLog 2 (N : ℝ) - Real.log 2 ≤ Real.iterLog 2 (n : ℝ) := by
      rw [Real.iterLog_two, Real.iterLog_two, ← Real.log_div hlogN_pos.ne' two_ne_zero]
      exact Real.log_le_log (by positivity) (by linarith)
    linarith
  have hl2_n_pos : 0 < Real.iterLog 2 (n : ℝ) :=
    lt_of_lt_of_le (mul_pos (by linarith) hl2_pos) hl2_n_ge
  have hl3_n_le : Real.iterLog 3 (n : ℝ) ≤ Real.iterLog 3 (N : ℝ) := by
    rw [Real.iterLog_succ 2, Real.iterLog_succ 2]; exact Real.log_le_log hl2_n_pos hl2_n_le
  have hl3_n_ge : (1 - δ) * Real.iterLog 3 (N : ℝ) ≤ Real.iterLog 3 (n : ℝ) := by
    have hhalf : (1 / 2 : ℝ) * Real.iterLog 2 (N : ℝ) ≤ Real.iterLog 2 (n : ℝ) := by
      nlinarith
    have h1 : Real.iterLog 3 (N : ℝ) - Real.log 2 ≤ Real.iterLog 3 (n : ℝ) := by
      rw [Real.iterLog_succ 2, Real.iterLog_succ 2, ← Real.log_div hl2_pos.ne' two_ne_zero]
      exact Real.log_le_log (by positivity) (by linarith)
    linarith
  have hl3_n_pos : 0 < Real.iterLog 3 (n : ℝ) :=
    lt_of_lt_of_le (mul_pos (by linarith) hl3_pos) hl3_n_ge
  exact ⟨(div_le_div₀ (by positivity) hl2_n_ge hl3_n_pos hl3_n_le).trans_eq' (by ring),
    (div_le_div₀ hl2_pos.le hl2_n_le (mul_pos (by linarith) hl3_pos) hl3_n_ge).trans_eq
      (by field_simp [(by linarith : 1 - δ ≠ 0), hl3_pos.ne'])⟩

private lemma hasNormalOrder_of_mean_var_scale {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hmean : Tendsto (fun x : ℝ ↦ (∫ n, f n ∂unifIntMeasure x) /
      (Real.iterLog 2 x / Real.iterLog 3 x)) atTop (𝓝 c))
    (hvar : Tendsto (fun x : ℝ ↦ Var[f; unifIntMeasure x] /
      (Real.iterLog 2 x / Real.iterLog 3 x) ^ 2) atTop (𝓝 0)) :
    HasNormalOrder f (fun n ↦ c * (Real.iterLog 2 n / Real.iterLog 3 n)) := by
  classical
  let L23 : ℝ → ℝ := fun x ↦ Real.iterLog 2 x / Real.iterLog 3 x
  let g : ℕ → ℝ := fun n ↦ c * L23 n
  refine HasNormalOrder.of_tendsto_exceptional_div_zero fun ε hε ↦ ?_
  let δ : ℝ := min (1 / 2 : ℝ) (ε / (4 * (2 + ε)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have h_unif := uniform_iterLog2_div_iterLog3_ratio hδ0 (min_le_left _ _)
  have hl2_N : Tendsto (fun N : ℕ ↦ Real.iterLog 2 (N : ℝ)) atTop atTop :=
    (Real.tendsto_iterLog_atTop 2).comp tendsto_natCast_atTop_atTop
  have hl3_N : Tendsto (fun N : ℕ ↦ Real.iterLog 3 (N : ℝ)) atTop atTop :=
    (Real.tendsto_iterLog_atTop 3).comp tendsto_natCast_atTop_atTop
  have hsqrt_div :
      Tendsto (fun N : ℕ ↦ (⌈Real.sqrt (N : ℝ)⌉₊ : ℝ) / (N : ℝ))
        atTop (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h2 := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa only [add_zero] using h1.add h2)
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsq : Real.sqrt (N : ℝ) / (N : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
      field_simp [(Real.sqrt_pos.mpr hNr).ne']; exact Real.sq_sqrt hNr.le
    calc (⌈Real.sqrt (N : ℝ)⌉₊ : ℝ) / (N : ℝ)
        ≤ (Real.sqrt (N : ℝ) + 1) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le hNr.le
      _ = (Real.sqrt (N : ℝ))⁻¹ + (N : ℝ)⁻¹ := by rw [add_div, hsq, one_div]
  have hcheb_lim : Tendsto (fun N : ℕ ↦
      (Var[f; unifIntMeasure (N : ℝ)] / (L23 (N : ℝ)) ^ 2 +
        ((∫ n, f n ∂unifIntMeasure (N : ℝ)) / L23 (N : ℝ) - c) ^ 2) /
        ((ε / 4) * c) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ Var[f; unifIntMeasure (N : ℝ)] / (L23 (N : ℝ)) ^ 2)
        atTop (𝓝 0) := hvar.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ ↦
        ((∫ n, f n ∂unifIntMeasure (N : ℝ)) / L23 (N : ℝ) - c) ^ 2) atTop (𝓝 0) := by
      have h : Tendsto (fun N : ℕ ↦
            ((∫ n, f n ∂unifIntMeasure (N : ℝ)) / L23 (N : ℝ) - c) ^ 2)
          atTop (𝓝 ((c - c) ^ 2)) :=
        (((hmean.comp tendsto_natCast_atTop_atTop).sub_const c).pow 2).congr fun _ ↦ rfl
      simpa only [sub_self, zero_pow two_ne_zero] using h
    simpa only [add_zero, zero_div] using (h1.add h2).div_const (((ε / 4) * c) ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (by simpa only [add_zero] using hsqrt_div.add hcheb_lim)
  filter_upwards [eventually_ge_atTop 1, h_unif, hl2_N.eventually_gt_atTop 0,
    hl3_N.eventually_gt_atTop 0] with N hN1 hunif hl2 hl3
  let M : ℕ := ⌈Real.sqrt (N : ℝ)⌉₊
  let S : Finset ℕ := (Icc 1 N).filter (fun n ↦ ε * |g n| < |f n - g n|)
  have hN_real : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL23_pos : 0 < L23 (N : ℝ) := _root_.div_pos hl2 hl3
  have hsplit : (S.card : ℝ) ≤ (M : ℝ) + ((S.filter (M ≤ ·)).card : ℝ) := by
    have hle := (card_le_card (show S ⊆ range M ∪ S.filter (M ≤ ·) from fun n hn ↦
      if hlt : n < M then mem_union_left _ (mem_range.mpr hlt)
      else mem_union_right _
        (mem_filter.mpr ⟨hn, Nat.le_of_not_lt hlt⟩))).trans (card_union_le _ _)
    rw [card_range] at hle; exact_mod_cast hle
  have htail : ((S.filter (M ≤ ·)).card : ℝ) / (N : ℝ) ≤
      (Var[f; unifIntMeasure (N : ℝ)] / (L23 (N : ℝ)) ^ 2 +
        ((∫ n, f n ∂unifIntMeasure (N : ℝ)) / L23 (N : ℝ) - c) ^ 2) /
        ((ε / 4) * c) ^ 2 := by
    have hpt_sq : ∀ n ∈ S.filter (M ≤ ·),
        ((ε / 4) * (c * L23 (N : ℝ))) ^ 2 ≤ (f n - g N) ^ 2 := fun n hn ↦ by
      rcases mem_filter.mp hn with ⟨hnS, hnM⟩
      rcases mem_filter.mp hnS with ⟨hnI, hlt⟩
      obtain ⟨h_lo, h_hi⟩ :=
        hunif n ((Nat.le_ceil _).trans (by exact_mod_cast hnM)) (mem_Icc.mp hnI).2
      have h_lo' : (1 - δ) * L23 (N : ℝ) ≤ L23 (n : ℝ) := h_lo
      have h_hi' : L23 (n : ℝ) ≤ L23 (N : ℝ) / (1 - δ) := h_hi
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ2 : δ ≤ ε / (4 * (2 + ε)) := min_le_right _ _
      have hgn_ge : (1 / 2 : ℝ) * (c * L23 (N : ℝ)) ≤ |g n| := by
        have h12 : (1 / 2 : ℝ) * L23 (N : ℝ) ≤ L23 (n : ℝ) :=
          (mul_le_mul_of_nonneg_right (by linarith) hL23_pos.le).trans h_lo'
        dsimp [g]
        rw [abs_of_nonneg (mul_nonneg hc.le (by linarith [hL23_pos]))]
        exact mul_le_mul_of_nonneg_left h12 hc.le |>.trans_eq' (by ring)
      have hdiff_g : |g n - g N| ≤ (2 * δ) * (c * L23 (N : ℝ)) := by
        have hhi2 : L23 (n : ℝ) - L23 (N : ℝ) ≤ 2 * δ * L23 (N : ℝ) := by
          have : L23 (N : ℝ) / (1 - δ) - L23 (N : ℝ) = (δ / (1 - δ)) * L23 (N : ℝ) := by
            field_simp [(by linarith : 1 - δ ≠ 0)]; ring
          have hfrac : δ / (1 - δ) ≤ 2 * δ := by rw [div_le_iff₀ (by linarith)]; nlinarith
          nlinarith
        dsimp [g]; rw [← mul_sub, abs_mul, abs_of_pos hc]
        calc c * |L23 (n : ℝ) - L23 (N : ℝ)| ≤ c * (2 * δ * L23 (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith, hhi2⟩) hc.le
          _ = 2 * δ * (c * L23 (N : ℝ)) := by ring
      have h2δ : 2 * δ ≤ ε / 4 := by
        have : ε / (4 * (2 + ε)) ≤ ε / 8 :=
          div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
        linarith
      have hgn_tri : (ε / 4) * (c * L23 (N : ℝ)) ≤ |f n - g N| := by
        have h1 : |f n - g n| ≤ |f n - g N| + |g n - g N| := by
          rw [show f n - g n = (f n - g N) - (g n - g N) by ring]; exact abs_sub _ _
        nlinarith [mul_le_mul_of_nonneg_right h2δ (mul_nonneg hc.le hL23_pos.le)]
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hgn_tri 2
    have hsum_bd : ((S.filter (M ≤ ·)).card : ℝ) * ((ε / 4) * (c * L23 (N : ℝ))) ^ 2 ≤
        ∑ n ∈ Icc 1 N, (f n - g N) ^ 2 := by
      calc ((S.filter (M ≤ ·)).card : ℝ) * ((ε / 4) * (c * L23 (N : ℝ))) ^ 2
          = ∑ _n ∈ S.filter (M ≤ ·), ((ε / 4) * (c * L23 (N : ℝ))) ^ 2 := by
              rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ S.filter (M ≤ ·), (f n - g N) ^ 2 := sum_le_sum hpt_sq
        _ ≤ ∑ n ∈ Icc 1 N, (f n - g N) ^ 2 := sum_le_sum_of_subset_of_nonneg
            (fun n hn ↦ (mem_filter.mp (mem_filter.mp hn).1).1) fun _ _ _ ↦ sq_nonneg _
    have hint_eq : (∑ n ∈ Icc 1 N, (f n - g N) ^ 2) / (N : ℝ) =
        Var[f; unifIntMeasure (N : ℝ)] +
          ((∫ n, f n ∂unifIntMeasure (N : ℝ)) - g N) ^ 2 := by
      have h1 := variance_eq_var_add_mean_sub_sq (unifIntMeasure (N : ℝ))
        (memLp_two_unifIntMeasure (N : ℝ) f) (g N)
      rw [integral_unifIntMeasure hN_real, Nat.floor_natCast] at h1; exact h1
    have hdiv_N : ((S.filter (M ≤ ·)).card : ℝ) / (N : ℝ) *
        ((ε / 4) * (c * L23 (N : ℝ))) ^ 2 ≤
        Var[f; unifIntMeasure (N : ℝ)] +
          ((∫ n, f n ∂unifIntMeasure (N : ℝ)) - g N) ^ 2 := by
      rw [← hint_eq, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsum_bd (by positivity)
    have hrew : (Var[f; unifIntMeasure (N : ℝ)] +
          ((∫ n, f n ∂unifIntMeasure (N : ℝ)) - g N) ^ 2) /
          ((ε / 4) * (c * L23 (N : ℝ))) ^ 2 =
        (Var[f; unifIntMeasure (N : ℝ)] / (L23 (N : ℝ)) ^ 2 +
          ((∫ n, f n ∂unifIntMeasure (N : ℝ)) / L23 (N : ℝ) - c) ^ 2) /
          ((ε / 4) * c) ^ 2 := by
      dsimp [g]; field_simp [hL23_pos.ne', hε.ne', hc.ne']
    rw [← hrew, le_div_iff₀ (by positivity)]; exact hdiv_N
  calc (S.card : ℝ) / (N : ℝ)
      ≤ ((M : ℝ) + ((S.filter (M ≤ ·)).card : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hsplit (by positivity)
    _ = (M : ℝ) / (N : ℝ) + ((S.filter (M ≤ ·)).card : ℝ) / (N : ℝ) := add_div _ _ _
    _ ≤ (M : ℝ) / (N : ℝ) +
        (Var[f; unifIntMeasure (N : ℝ)] / (L23 (N : ℝ)) ^ 2 +
          ((∫ n, f n ∂unifIntMeasure (N : ℝ)) / L23 (N : ℝ) - c) ^ 2) /
          ((ε / 4) * c) ^ 2 :=
        _root_.add_le_add le_rfl htail

private lemma tendsto_mean_arithCoordVec_div_scale (K : ℕ) (hK : 2 ≤ K) (i : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦ (∫ n, arithCoordVec K n i ∂unifIntMeasure x) /
      (Real.iterLog 2 x / Real.iterLog 3 x)) atTop
      (𝓝 (if i.1 = 0 then 1 else if i.1 = 1 then 2 * Real.log 2
        else 1 / ((i.1 : ℝ) * ((i.1 : ℝ) - 1)))) := by
  obtain ⟨C, _, hbd⟩ := abs_integral_arithCoordVec_sub_centerVec_le K hK
  have hdiff : Tendsto (fun x : ℝ ↦
      (∫ n, arithCoordVec K n i ∂unifIntMeasure x - centerVec K x i) /
        (Real.iterLog 2 x / Real.iterLog 3 x)) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
        (by simpa only [mul_zero] using tendsto_iterLog3_pow3_div_iterLog2_zero.const_mul C))
    filter_upwards [hbd, (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1] with x hx hl2 hl3
    have hden_pos : 0 < Real.iterLog 2 x / Real.iterLog 3 x := _root_.div_pos hl2 (by linarith)
    dsimp only [Function.comp_apply]
    rw [abs_div, abs_of_pos hden_pos]
    calc |∫ n, arithCoordVec K n i ∂unifIntMeasure x - centerVec K x i| /
          (Real.iterLog 2 x / Real.iterLog 3 x)
        ≤ (C * Real.iterLog 3 x) / (Real.iterLog 2 x / Real.iterLog 3 x) :=
          div_le_div_of_nonneg_right (hx i) hden_pos.le
      _ = C * (Real.iterLog 3 x ^ 2 / Real.iterLog 2 x) := by rw [div_div_eq_mul_div]; ring
      _ ≤ C * (Real.iterLog 3 x ^ 3 / Real.iterLog 2 x) := by
          gcongr; nlinarith [sq_nonneg (Real.iterLog 3 x)]
  have hsum := hdiff.add (tendsto_centerVec_div_scale K hK i)
  rw [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only; ring

private lemma tendsto_var_arithCoordVec_div_scale_sq (K : ℕ) (hK : 2 ≤ K) (i : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦
      Var[fun n ↦ arithCoordVec K n i; unifIntMeasure x] /
        (Real.iterLog 2 x / Real.iterLog 3 x) ^ 2) atTop (𝓝 0) := by
  have hlim := (tendsto_cov_arithCoordVec K hK i i).mul tendsto_iterLog3_div_iterLog2_zero
  rw [mul_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← covariance_self Measurable.of_discrete.aemeasurable]
  field_simp

/-- **Normal order of `W(n)` (`cor:normalorders`)**: `W(n) ~ log_2 n / log_3 n` for almost
all `n`. -/
theorem hasNormalOrder_nonCyclicSylowCount :
    HasNormalOrder (fun n ↦ (nonCyclicSylowCount n : ℝ))
      (fun n ↦ Real.iterLog 2 n / Real.iterLog 3 n) := by
  have hmean : Tendsto (fun x : ℝ ↦
      (∫ n, (nonCyclicSylowCount n : ℝ) ∂unifIntMeasure x) /
        (Real.iterLog 2 x / Real.iterLog 3 x)) atTop (𝓝 1) := by
    simpa [arithCoordVec_def] using tendsto_mean_arithCoordVec_div_scale 2 (by omega) 0
  have hvar : Tendsto (fun x : ℝ ↦
      Var[fun n ↦ (nonCyclicSylowCount n : ℝ); unifIntMeasure x] /
        (Real.iterLog 2 x / Real.iterLog 3 x) ^ 2) atTop (𝓝 0) := by
    simpa [arithCoordVec_def] using tendsto_var_arithCoordVec_div_scale_sq 2 (by omega) 0
  simpa only [one_mul] using hasNormalOrder_of_mean_var_scale one_pos hmean hvar

/-- **Normal order of `C(n)` (`cor:normalorders`)**:
`C(n) ~ (2 log 2) * (log_2 n / log_3 n)` for almost all `n`. -/
theorem hasNormalOrder_commonTotientDedekindPrimes :
    HasNormalOrder (fun n ↦ (commonTotientDedekindPrimes n : ℝ))
      (fun n ↦ (2 * Real.log 2) * (Real.iterLog 2 n / Real.iterLog 3 n)) :=
  hasNormalOrder_of_mean_var_scale (mul_pos two_pos (Real.log_pos one_lt_two))
    (by simpa [arithCoordVec_def] using tendsto_mean_arithCoordVec_div_scale 2 (by omega) 1)
    (by simpa [arithCoordVec_def] using tendsto_var_arithCoordVec_div_scale_sq 2 (by omega) 1)

/-- **Normal order of `E_r(n)` (`cor:normalorders`)**: for each fixed `r ≥ 2`,
`E_r(n) ~ (log_2 n / log_3 n) / (r(r - 1))` for almost all `n`. -/
theorem hasNormalOrder_elemAbelianSylowCount {r : ℕ} (hr : 2 ≤ r) :
    HasNormalOrder (fun n ↦ (elemAbelianSylowCount r n : ℝ))
      (fun n ↦ (Real.iterLog 2 n / Real.iterLog 3 n) / ((r : ℝ) * ((r : ℝ) - 1))) := by
  have hr_pos : 0 < (r : ℝ) * ((r : ℝ) - 1) := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  let idx : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  have h0 : idx.1 ≠ 0 := by dsimp [idx]; omega
  have h1 : idx.1 ≠ 1 := by dsimp [idx]; omega
  simpa only [one_div, inv_mul_eq_div] using
    hasNormalOrder_of_mean_var_scale (one_div_pos.mpr hr_pos)
      (by simpa [arithCoordVec_def, idx, h0, h1] using
        tendsto_mean_arithCoordVec_div_scale r hr idx)
      (by simpa [arithCoordVec_def, idx, h0, h1] using
        tendsto_var_arithCoordVec_div_scale_sq r hr idx)

end NormalOrders

end Nat

end
