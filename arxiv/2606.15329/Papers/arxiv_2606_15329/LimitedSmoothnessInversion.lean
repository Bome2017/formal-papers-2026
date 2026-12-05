module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, "The Lagrange Inversion
   Theorem with Limited Smoothness", arXiv:2606.15329, https://arxiv.org/abs/2606.15329.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Papers.arxiv_2606_15329.ComplexLagrangeInversion
import Papers.arxiv_2606_15329.DSlopeSmoothness
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Real Lagrange Inversion Theorem with Limited Smoothness

This module establishes the finite-smoothness real Lagrange inversion theorem, extending complex
analytic Lagrange inversion (`Papers.arxiv_2606_15329.Complex.lagrange_inversion`) to real
functions of class $C^{N+1}$ ($N \ge 1$) via their order-$N$ Taylor polynomial, real inverse
function regularity, and divided-difference smoothness
(`Papers.arxiv_2606_15329.ContDiffOn.dslope_of_convex`,
`Papers.arxiv_2606_15329.Real.iteratedDeriv_eq_zero_of_isLittleO_pow`).

## Main declarations

- `Papers.arxiv_2606_15329.Real.lagrange_inversion_limited_smoothness`
- `Papers.arxiv_2606_15329.Real.lagrange_inversion_limited_smoothness_nonanalytic_witness`

## Source correspondence

Formalizes `Theorem` (lines 63–71) and the full proof reduction via Taylor polynomial approximation
(lines 75–103) from `laginv2.tex` (`arXiv:2606.15329`), together
with a concrete non-analytic $C^{N+1}$ witness.
-/

public section

open Filter Metric Set
open scoped Asymptotics ContDiff Nat Topology

namespace Papers.arxiv_2606_15329

namespace Real

private theorem ofReal_iteratedDeriv_eq {G : ℂ → ℂ} {g : ℝ → ℝ} {r : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r))
    (heq : ∀ t ∈ Metric.ball (0 : ℝ) r, G (t : ℂ) = Complex.ofReal (g t)) (k : ℕ) :
    ∀ t ∈ Metric.ball (0 : ℝ) r,
      iteratedDeriv k G (t : ℂ) = Complex.ofReal (iteratedDeriv k g t) := by
  induction k generalizing G g with
  | zero =>
    intro t ht
    simpa only [iteratedDeriv_zero] using heq t ht
  | succ k ih =>
    intro t ht
    have hderiv_eq :
        ∀ s ∈ Metric.ball (0 : ℝ) r, deriv G (s : ℂ) = Complex.ofReal (deriv g s) := by
      intro s hs
      have hs_c : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, Complex.dist_eq, Complex.norm_real] using hs
      have hGd : HasDerivAt G (deriv G (s : ℂ)) (s : ℂ) :=
        ((hG (s : ℂ) hs_c).differentiableAt (Metric.isOpen_ball.mem_nhds hs_c)).hasDerivAt
      have hev : (fun u : ℝ ↦ G (u : ℂ)) =ᶠ[𝓝 s] fun u : ℝ ↦ Complex.ofReal (g u) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) fun u hu ↦ heq u hu
      have hg_c : HasDerivAt (fun u : ℝ ↦ Complex.ofReal (g u)) (deriv G (s : ℂ)) s :=
        hGd.comp_ofReal.congr_of_eventuallyEq hev.symm
      have hre : HasDerivAt g (Complex.reCLM (deriv G (s : ℂ))) s := by
        simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hg_c
      have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (Complex.imCLM (deriv G (s : ℂ))) s := by
        simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hg_c
      apply Complex.ext
      · simp only [Complex.ofReal_re]
        exact hre.deriv.symm
      · simp only [Complex.ofReal_im]
        have hzero : Complex.imCLM (deriv G (s : ℂ)) = deriv (fun _ : ℝ ↦ (0 : ℝ)) s :=
          him.deriv.symm
        simpa using hzero
    have hG' : DifferentiableOn ℂ (deriv G) (Metric.ball (0 : ℂ) r) :=
      hG.deriv Metric.isOpen_ball
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact ih hG' hderiv_eq t ht

private theorem lagrange_series_tail_isBigO {c : ℕ → ℂ} {r₂ : ℝ} (hr₂ : 0 < r₂) {g : ℂ → ℂ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) r₂, HasSum (fun n : ℕ ↦ w ^ (n + 1) * c n) (g w))
    (N : ℕ) :
    (fun y : ℝ ↦
        g (y : ℂ) - ∑ n ∈ Finset.range N, ((y : ℂ) ^ (n + 1) * c n)) =O[𝓝 (0 : ℝ)]
      fun y : ℝ ↦ |y| ^ (N + 1) := by
  let r₀ : ℝ := r₂ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₂
  have hr₀_lt : r₀ < r₂ := half_lt_self hr₂
  have hr₀_mem : (r₀ : ℂ) ∈ Metric.ball (0 : ℂ) r₂ := by
    rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr₀_pos]
    exact hr₀_lt
  have ht_sum : Summable (fun n : ℕ ↦ (r₀ : ℂ) ^ (n + 1) * c n) := (hsum (r₀ : ℂ) hr₀_mem).summable
  have ht_zero : Tendsto (fun n : ℕ ↦ ‖(r₀ : ℂ) ^ (n + 1) * c n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using ht_sum.tendsto_atTop_zero.norm
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp ht_zero) 1 one_pos)
  let M : ℝ := 1 + ∑ i ∈ Finset.range K, ‖(r₀ : ℂ) ^ (i + 1) * c i‖
  have hterm_bd : ∀ n : ℕ, ‖(r₀ : ℂ) ^ (n + 1) * c n‖ ≤ M := by
    intro n
    by_cases hn : n < K
    · have hsingle : ‖(r₀ : ℂ) ^ (n + 1) * c n‖ ≤
          ∑ i ∈ Finset.range K, ‖(r₀ : ℂ) ^ (i + 1) * c i‖ :=
        Finset.single_le_sum (f := fun i ↦ ‖(r₀ : ℂ) ^ (i + 1) * c i‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
      linarith
    · have h1 : ‖(r₀ : ℂ) ^ (n + 1) * c n‖ < 1 := by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using
          hK n (Nat.le_of_not_lt hn)
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range K, ‖(r₀ : ℂ) ^ (i + 1) * c i‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  have hM_c : ∀ n : ℕ, ‖c n‖ * r₀ ^ (n + 1) ≤ M := by
    intro n
    have hbd := hterm_bd n
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
      mul_comm] using hbd
  let C : ℝ := 2 * M / r₀ ^ (N + 1)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hr₀_pos)] with y hy
  have hy_lt : |y| < r₀ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
  have hy_ball : (y : ℂ) ∈ Metric.ball (0 : ℂ) r₂ := by
    rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    linarith [half_lt_self hr₀_pos]
  have htail :
      HasSum (fun m : ℕ ↦ (y : ℂ) ^ (m + N + 1) * c (m + N))
        (g (y : ℂ) - ∑ n ∈ Finset.range N, (y : ℂ) ^ (n + 1) * c n) := by
    have hs := (hasSum_nat_add_iff' N).mpr (hsum (y : ℂ) hy_ball)
    refine hs.congr_fun fun m ↦ ?_
    ring_nf
  let B : ℕ → ℝ := fun m ↦ M * (|y| / r₀) ^ (N + 1) * (1 / 2 : ℝ) ^ m
  have hB_sum : HasSum B (M * (|y| / r₀) ^ (N + 1) * 2) := by
    simpa [B, mul_assoc] using (hasSum_geometric_two.mul_left (M * (|y| / r₀) ^ (N + 1)))
  have hle : ∀ m : ℕ, ‖(y : ℂ) ^ (m + N + 1) * c (m + N)‖ ≤ B m := by
    intro m
    have hratio : |y| / r₀ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hr₀_pos two_pos]
      linarith
    have hdiv : (|y| / r₀) ^ (m + N + 1) = |y| ^ (m + N + 1) / r₀ ^ (m + N + 1) :=
      div_pow _ _ _
    have hpow_ne : r₀ ^ (m + N + 1) ≠ 0 := pow_ne_zero _ hr₀_pos.ne'
    have hterm :
        ‖(y : ℂ) ^ (m + N + 1) * c (m + N)‖ =
          (‖c (m + N)‖ * r₀ ^ (m + N + 1)) * (|y| / r₀) ^ (m + N + 1) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hdiv]
      field_simp [hpow_ne]
    rw [hterm]
    have hpow_eq : (|y| / r₀) ^ (m + N + 1) = (|y| / r₀) ^ (N + 1) * (|y| / r₀) ^ m := by
      rw [← pow_add, add_comm (N + 1) m, add_assoc]
    rw [hpow_eq]
    calc
      (‖c (m + N)‖ * r₀ ^ (m + N + 1)) * ((|y| / r₀) ^ (N + 1) * (|y| / r₀) ^ m)
          = (‖c (m + N)‖ * r₀ ^ (m + N + 1)) * (|y| / r₀) ^ (N + 1) * (|y| / r₀) ^ m := by ring
      _ ≤ M * (|y| / r₀) ^ (N + 1) * (1 / 2 : ℝ) ^ m := by
          gcongr
          exact hM_c (m + N)
  have hnorm_sum := norm_tsum_le_tsum_norm htail.summable.norm
  rw [htail.tsum_eq] at hnorm_sum
  have htsum_le := htail.summable.norm.tsum_le_tsum hle hB_sum.summable
  rw [hB_sum.tsum_eq] at htsum_le
  have hnorm_rhs : ‖|y| ^ (N + 1)‖ = |y| ^ (N + 1) :=
    abs_of_nonneg (pow_nonneg (abs_nonneg y) _)
  rw [hnorm_rhs]
  calc
    ‖g (y : ℂ) - ∑ n ∈ Finset.range N, (y : ℂ) ^ (n + 1) * c n‖
        ≤ M * (|y| / r₀) ^ (N + 1) * 2 := hnorm_sum.trans htsum_le
    _ = C * |y| ^ (N + 1) := by
        simp only [C, div_pow]
        ring

private theorem poly_inverse_lagrange_isBigO (p : Polynomial ℝ) (N : ℕ) {df0 δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp0 : p.eval 0 = 0)
    (hp'_eq : p.derivative.eval 0 = df0) (hdf0 : df0 ≠ 0) :
    ∃ Θp : OpenPartialHomeomorph ℝ ℝ, ∃ r₂p > (0 : ℝ),
      (Θp : ℝ → ℝ) = (fun x ↦ p.eval x) ∧
      Θp.symm 0 = 0 ∧
      DifferentiableAt ℝ Θp.symm 0 ∧
      Metric.ball (0 : ℝ) r₂p ⊆ Θp.target ∩ Θp.symm ⁻¹' Metric.closedBall (0 : ℝ) δ₀ ∧
      (fun y : ℝ ↦
        Θp.symm y -
          ∑ n ∈ Finset.Icc 1 N,
            y ^ n / (n ! : ℝ) *
              iteratedDeriv (n - 1)
                (fun x : ℝ ↦
                  (if x = 0 then (deriv (fun u : ℝ ↦ p.eval u) 0)⁻¹ else x / p.eval x) ^ n)
                0) =O[𝓝 (0 : ℝ)]
        fun y : ℝ ↦ |y| ^ (N + 1) := by
  have hN_cast : (1 : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) + 1 := by
    exact_mod_cast Nat.le_add_left 1 N
  have hp_deriv0 : deriv (fun x : ℝ ↦ p.eval x) 0 = df0 := by rw [Polynomial.deriv, hp'_eq]
  let pℂ : Polynomial ℂ := p.map Complex.ofRealHom
  have hpℂ_real : ∀ x : ℝ, pℂ.eval (x : ℂ) = Complex.ofReal (p.eval x) := fun x ↦ by
    simpa [pℂ] using Polynomial.eval_map_apply (p := p) (f := Complex.ofRealHom) x
  have hpℂ0 : pℂ.eval 0 = 0 := by simpa [hp0] using hpℂ_real 0
  have hpℂ'_eq : deriv (fun z : ℂ ↦ pℂ.eval z) 0 = Complex.ofReal df0 := by
    rw [Polynomial.deriv]
    have hd : pℂ.derivative = p.derivative.map Complex.ofRealHom := by simp [pℂ]
    rw [hd]
    simp [hp'_eq]
  have hpℂ' : deriv (fun z : ℂ ↦ pℂ.eval z) 0 ≠ 0 := by
    rw [hpℂ'_eq]
    exact Complex.ofReal_ne_zero.mpr hdf0
  have hpℂ_an : AnalyticAt ℂ (fun z : ℂ ↦ pℂ.eval z) 0 :=
    (AnalyticOnNhd.eval_polynomial pℂ) 0 (Set.mem_univ 0)
  obtain ⟨r₁ℂ, hr₁ℂ_pos, r₂ℂ, hr₂ℂ_pos, gℂ, hgℂ_uniq, hgℂ_inv, _, _, hφℂ_an, hgℂ_sum⟩ :=
    Complex.lagrange_inversion hpℂ_an hpℂ0 hpℂ'
  let Lp : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 df0 hdf0)
  have hLp : (Lp : ℝ →L[ℝ] ℝ) = fderiv ℝ (fun x : ℝ ↦ p.eval x) 0 := by
    ext
    simp [Lp, ContinuousLinearEquiv.unitsEquivAut, hp'_eq]
  have hp_cd : ContDiffOn ℝ (N + 1) (fun x : ℝ ↦ p.eval x) Set.univ := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using
      (p.contDiff_aeval (𝕜 := ℝ) (N + 1)).contDiffOn
  obtain ⟨Θp, hΘp, h0Θp, _, hΘp_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hp_cd isOpen_univ (Set.mem_univ (0 : ℝ))
      hN_cast hLp
  have hp_symm0 : Θp.symm 0 = 0 := by simpa [hΘp, hp0] using Θp.left_inv h0Θp
  have h0Θp_tgt : (0 : ℝ) ∈ Θp.target := by simpa [hΘp, hp0] using Θp.map_source h0Θp
  have hp_diff : DifferentiableAt ℝ Θp.symm 0 :=
    (hΘp_cd.contDiffAt (Θp.open_target.mem_nhds h0Θp_tgt)).differentiableAt (by simp)
  have hp_pre_src : Θp.symm ⁻¹' Metric.ball (0 : ℝ) (min r₁ℂ δ₀) ∈ 𝓝 (0 : ℝ) :=
    hp_diff.continuousAt.preimage_mem_nhds
      (by simpa [hp_symm0] using Metric.ball_mem_nhds 0 (lt_min hr₁ℂ_pos hδ₀))
  obtain ⟨rp, hrp_pos, hrp_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (Θp.open_target.mem_nhds h0Θp_tgt) hp_pre_src)
  let r₂p : ℝ := min rp r₂ℂ
  have hr₂p_pos : 0 < r₂p := lt_min hrp_pos hr₂ℂ_pos
  have hr₂p_sub :
      Metric.ball (0 : ℝ) r₂p ⊆ Θp.target ∩ Θp.symm ⁻¹' Metric.closedBall (0 : ℝ) δ₀ := by
    intro y hy
    have hy_rp : y ∈ Metric.ball (0 : ℝ) rp := Metric.ball_subset_ball (min_le_left rp r₂ℂ) hy
    refine ⟨(hrp_sub hy_rp).1, ?_⟩
    have hx_mem : Θp.symm y ∈ Metric.ball (0 : ℝ) δ₀ :=
      Metric.ball_subset_ball (min_le_right r₁ℂ δ₀) (hrp_sub hy_rp).2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx_mem
    rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx_mem.le
  have hpInv_real : ∀ y ∈ Metric.ball (0 : ℝ) r₂p, gℂ (y : ℂ) = Complex.ofReal (Θp.symm y) := by
    intro y hy
    have hy_abs : |y| < r₂p := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
    have hy_rp : y ∈ Metric.ball (0 : ℝ) rp := Metric.ball_subset_ball (min_le_left rp r₂ℂ) hy
    have hy_r₂ℂ : (y : ℂ) ∈ Metric.ball (0 : ℂ) r₂ℂ := by
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_lt_of_le hy_abs (min_le_right rp r₂ℂ)
    have hx_ball : (Θp.symm y : ℂ) ∈ Metric.ball (0 : ℂ) r₁ℂ := by
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
      have hx_mem : Θp.symm y ∈ Metric.ball (0 : ℝ) (min r₁ℂ δ₀) := (hrp_sub hy_rp).2
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx_mem
      exact lt_of_lt_of_le hx_mem (min_le_left r₁ℂ δ₀)
    have hx_eval : pℂ.eval (Θp.symm y : ℂ) = (y : ℂ) := by
      rw [hpℂ_real]
      exact congrArg Complex.ofReal (by simpa [hΘp] using Θp.right_inv (hrp_sub hy_rp).1)
    exact (hgℂ_uniq (y : ℂ) hy_r₂ℂ).unique (hgℂ_inv (y : ℂ) hy_r₂ℂ) ⟨hx_ball, hx_eval⟩
  let ψ : ℝ → ℝ := fun x ↦ if x = 0 then (deriv (fun u : ℝ ↦ p.eval u) 0)⁻¹ else x / p.eval x
  let φℂ : ℂ → ℂ := fun z ↦ if z = 0 then (deriv (fun w : ℂ ↦ pℂ.eval w) 0)⁻¹ else z / pℂ.eval z
  have hφℂ_ψ : ∀ x ∈ Metric.ball (0 : ℝ) r₁ℂ, φℂ (x : ℂ) = Complex.ofReal (ψ x) := by
    intro x _
    rcases eq_or_ne x 0 with rfl | hx
    · simp [φℂ, ψ, hpℂ'_eq, hp_deriv0]
    · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      simp [φℂ, ψ, hx, hxc, hpℂ_real]
  have hφℂ_pow_deriv : ∀ n k : ℕ,
      iteratedDeriv k (fun z : ℂ ↦ φℂ z ^ n) 0 =
        Complex.ofReal (iteratedDeriv k (fun x : ℝ ↦ ψ x ^ n) 0) := by
    intro n k
    have hφℂ_an' : AnalyticOnNhd ℂ φℂ (Metric.ball (0 : ℂ) r₁ℂ) := fun z hz ↦
      (hφℂ_an z hz).congr (Eventually.of_forall fun u ↦ by simp [φℂ])
    have hdiff_pow : DifferentiableOn ℂ (fun z : ℂ ↦ φℂ z ^ n) (Metric.ball (0 : ℂ) r₁ℂ) :=
      (hφℂ_an'.pow n).differentiableOn
    have heq_pow : ∀ t ∈ Metric.ball (0 : ℝ) r₁ℂ, φℂ (t : ℂ) ^ n = Complex.ofReal (ψ t ^ n) := by
      intro t ht
      rw [hφℂ_ψ t ht, Complex.ofReal_pow]
    exact ofReal_iteratedDeriv_eq hdiff_pow heq_pow k 0 (Metric.mem_ball_self hr₁ℂ_pos)
  let cℂ : ℕ → ℂ := fun n ↦
    iteratedDeriv n (fun z : ℂ ↦ φℂ z ^ (n + 1)) 0 / ((n + 1)! : ℂ)
  have hgℂ_sum' : ∀ w ∈ Metric.ball (0 : ℂ) r₂ℂ,
      HasSum (fun n : ℕ ↦ w ^ (n + 1) * cℂ n) (gℂ w) := by
    intro w hw
    have hs : HasSum (fun n : ℕ ↦
        w ^ (n + 1) / ((n + 1)! : ℂ) * iteratedDeriv n (fun z : ℂ ↦ φℂ z ^ (n + 1)) 0)
        (gℂ w) := by
      simpa only [sub_zero] using hgℂ_sum w hw
    refine hs.congr_fun fun n ↦ ?_
    simp only [cℂ]
    ring
  have hpInv_tay_c := lagrange_series_tail_isBigO hr₂ℂ_pos hgℂ_sum' N
  have hpInv_tay_r : (fun y : ℝ ↦
      Θp.symm y - ∑ n ∈ Finset.Icc 1 N,
        y ^ n / (n ! : ℝ) * iteratedDeriv (n - 1) (fun x : ℝ ↦ ψ x ^ n) 0) =O[𝓝 (0 : ℝ)]
      fun y : ℝ ↦ |y| ^ (N + 1) := by
    have hsum_cast : ∀ y : ℝ,
        (∑ n ∈ Finset.range N, (y : ℂ) ^ (n + 1) * cℂ n) =
          Complex.ofReal
            (∑ n ∈ Finset.Icc 1 N,
              y ^ n / (n ! : ℝ) * iteratedDeriv (n - 1) (fun x : ℝ ↦ ψ x ^ n) 0) := by
      intro y
      rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel]
      simp only [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast, Nat.add_comm 1 n, Nat.add_sub_cancel, cℂ,
        hφℂ_pow_deriv (n + 1) n]
      ring
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hpInv_tay_c
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC, Metric.ball_mem_nhds (0 : ℝ) hr₂p_pos] with y hy_le hy_ball
    rw [hpInv_real y hy_ball, hsum_cast y, ← Complex.ofReal_sub, Complex.norm_real] at hy_le
    exact hy_le
  exact ⟨Θp, r₂p, hr₂p_pos, hΘp, hp_symm0, hp_diff, hr₂p_sub, hpInv_tay_r⟩

private theorem inverse_mvt_diff_isBigO {f : ℝ → ℝ} {p : Polynomial ℝ} {N : ℕ}
    {r₀ δ₀ M r₂' r₂p : ℝ} {Θf Θp : OpenPartialHomeomorph ℝ ℝ}
    (hf' : deriv f 0 ≠ 0) (hr₂'_pos : 0 < r₂') (hr₂p_pos : 0 < r₂p) (hM_nn : 0 ≤ M)
    (hf_ball_cd : ContDiffOn ℝ (N + 1) f (Metric.ball (0 : ℝ) r₀))
    (hclosed_sub : Metric.closedBall (0 : ℝ) δ₀ ⊆ Metric.ball (0 : ℝ) r₀)
    (hmvt_bd : ∀ ξ ∈ Metric.closedBall (0 : ℝ) δ₀, |deriv f 0| / 2 ≤ |deriv f ξ|)
    (hrem_f : ∀ x ∈ Metric.closedBall (0 : ℝ) δ₀,
      |f x - p.eval x| ≤ M / ((N + 1)! : ℝ) * |x| ^ (N + 1))
    (hΘf : (Θf : ℝ → ℝ) = f)
    (hr₂'_sub : Metric.ball (0 : ℝ) r₂' ⊆ Θf.target ∩ Θf.symm ⁻¹' Metric.closedBall (0 : ℝ) δ₀)
    (hΘp : (Θp : ℝ → ℝ) = fun x ↦ p.eval x)
    (hp_symm0 : Θp.symm 0 = 0)
    (hpInv_diff : DifferentiableAt ℝ Θp.symm 0)
    (hr₂p_sub : Metric.ball (0 : ℝ) r₂p ⊆ Θp.target ∩ Θp.symm ⁻¹' Metric.closedBall (0 : ℝ) δ₀) :
    (fun y : ℝ ↦ Θf.symm y - Θp.symm y) =O[𝓝 (0 : ℝ)] fun y : ℝ ↦ |y| ^ (N + 1) := by
  have hpInv_bigO : Θp.symm =O[𝓝 (0 : ℝ)] fun y : ℝ ↦ y := by
    simpa only [hp_symm0, sub_zero] using hpInv_diff.hasFDerivAt.isBigO_sub
  obtain ⟨Cp, hCp⟩ := Asymptotics.isBigO_iff.mp hpInv_bigO
  let Cp' : ℝ := max Cp 0
  have hCp'_nn : 0 ≤ Cp' := le_max_right Cp 0
  let r₂ : ℝ := min r₂' r₂p
  have hr₂_pos : 0 < r₂ := lt_min hr₂'_pos hr₂p_pos
  let K : ℝ := (2 * M / (|deriv f 0| * ((N + 1)! : ℝ))) * Cp' ^ (N + 1)
  refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [hCp, Metric.ball_mem_nhds (0 : ℝ) hr₂_pos] with y hy_cp hy_ball
  have hy_r₂' : y ∈ Metric.ball (0 : ℝ) r₂' :=
    Metric.ball_subset_ball (min_le_left r₂' r₂p) hy_ball
  have hy_r₂p : y ∈ Metric.ball (0 : ℝ) r₂p :=
    Metric.ball_subset_ball (min_le_right r₂' r₂p) hy_ball
  set x := Θf.symm y
  set xtilde := Θp.symm y
  have hx_closed : x ∈ Metric.closedBall (0 : ℝ) δ₀ := (hr₂'_sub hy_r₂').2
  have hxt_closed : xtilde ∈ Metric.closedBall (0 : ℝ) δ₀ := (hr₂p_sub hy_r₂p).2
  have hfx_eq : f x = y := by simpa [hΘf] using Θf.right_inv (hr₂'_sub hy_r₂').1
  have hpxt_eq : p.eval xtilde = y := by simpa [hΘp] using Θp.right_inv (hr₂p_sub hy_r₂p).1
  have hxt_le : |xtilde| ≤ Cp' * |y| := by
    have h1 : |xtilde| ≤ Cp * |y| := by simpa [Real.norm_eq_abs] using hy_cp
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left Cp 0) (abs_nonneg y))
  have hmvt : |deriv f 0| / 2 * |x - xtilde| ≤ |f x - f xtilde| := by
    rcases eq_or_ne x xtilde with hxx | hne
    · simp [hxx]
    · let u := min x xtilde
      let v := max x xtilde
      have huv : u < v := min_lt_max.mpr hne
      have hu_mem : u ∈ Metric.closedBall (0 : ℝ) δ₀ := by
        rcases min_cases x xtilde with ⟨hu, _⟩ | ⟨hu, _⟩
        · simpa only [u, hu] using hx_closed
        · simpa only [u, hu] using hxt_closed
      have hv_mem : v ∈ Metric.closedBall (0 : ℝ) δ₀ := by
        rcases max_cases x xtilde with ⟨hv, _⟩ | ⟨hv, _⟩
        · simpa only [v, hv] using hx_closed
        · simpa only [v, hv] using hxt_closed
      have hIcc_sub : Set.Icc u v ⊆ Metric.ball (0 : ℝ) r₀ :=
        ((convex_closedBall (0 : ℝ) δ₀).ordConnected.out hu_mem hv_mem).trans hclosed_sub
      have hf_cont : ContinuousOn f (Set.Icc u v) := hf_ball_cd.continuousOn.mono hIcc_sub
      have hf_deriv : ∀ ξ ∈ Set.Ioo u v, HasDerivAt f (deriv f ξ) ξ := fun ξ hξ ↦
        ((hf_ball_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
          (hIcc_sub (Ioo_subset_Icc_self hξ)))).differentiableAt (by simp)).hasDerivAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) huv hf_cont hf_deriv
      have hξ_closed : ξ ∈ Metric.closedBall (0 : ℝ) δ₀ :=
        (convex_closedBall (0 : ℝ) δ₀).ordConnected.out hu_mem hv_mem (Ioo_subset_Icc_self hξ_mem)
      have hderiv_lb : |deriv f 0| / 2 ≤ |deriv f ξ| := hmvt_bd ξ hξ_closed
      have hvu_pos : 0 < v - u := sub_pos.mpr huv
      have hslope_abs : |deriv f ξ| * (v - u) = |f v - f u| := by
        rw [hξ_eq, abs_div, abs_of_pos hvu_pos, div_mul_cancel₀ _ hvu_pos.ne']
      have huv_x : v - u = |x - xtilde| := by
        rcases le_total x xtilde with hle | hle
        · rw [show v = xtilde from max_eq_right hle, show u = x from min_eq_left hle,
            abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [show v = x from max_eq_left hle, show u = xtilde from min_eq_right hle,
            abs_of_nonneg (sub_nonneg.mpr hle)]
      have hfuv_x : |f v - f u| = |f x - f xtilde| := by
        rcases le_total x xtilde with hle | hle
        · rw [show v = xtilde from max_eq_right hle, show u = x from min_eq_left hle, abs_sub_comm]
        · rw [show v = x from max_eq_left hle, show u = xtilde from min_eq_right hle]
      calc
        |deriv f 0| / 2 * |x - xtilde| ≤ |deriv f ξ| * |x - xtilde| :=
          mul_le_mul_of_nonneg_right hderiv_lb (abs_nonneg _)
        _ = |deriv f ξ| * (v - u) := by rw [huv_x]
        _ = |f v - f u| := hslope_abs
        _ = |f x - f xtilde| := hfuv_x
  have hfx_diff : |f x - f xtilde| ≤ M / ((N + 1)! : ℝ) * |xtilde| ^ (N + 1) := by
    have h1 : f x - f xtilde = -(f xtilde - p.eval xtilde) := by
      rw [hfx_eq, ← hpxt_eq]
      ring
    rw [h1, abs_neg]
    exact hrem_f xtilde hxt_closed
  have hderiv0_pos : 0 < |deriv f 0| / 2 := half_pos (abs_pos.mpr hf')
  have hnorm_rhs : ‖|y| ^ (N + 1)‖ = |y| ^ (N + 1) :=
    abs_of_nonneg (pow_nonneg (abs_nonneg y) _)
  rw [Real.norm_eq_abs, hnorm_rhs]
  calc
    |x - xtilde| ≤ (|f x - f xtilde|) / (|deriv f 0| / 2) := (le_div_iff₀' hderiv0_pos).mpr hmvt
    _ ≤ (M / ((N + 1)! : ℝ) * |xtilde| ^ (N + 1)) / (|deriv f 0| / 2) :=
        div_le_div_of_nonneg_right hfx_diff hderiv0_pos.le
    _ ≤ (M / ((N + 1)! : ℝ) * (Cp' * |y|) ^ (N + 1)) / (|deriv f 0| / 2) := by
        gcongr
    _ = K * |y| ^ (N + 1) := by
        simp only [K, mul_pow]
        ring

private theorem iteratedDeriv_pow_eq_of_dslope_bigO {f : ℝ → ℝ} {p : Polynomial ℝ} {N : ℕ}
    (hN : 1 ≤ N) {r₀ δ₀ M r₁ : ℝ}
    (hr₀_pos : 0 < r₀) (hδ₀_pos : 0 < δ₀) (hr₁_pos : 0 < r₁) (hM_nn : 0 ≤ M)
    (hf0 : f 0 = 0) (hp0 : p.eval 0 = 0) (hf' : deriv f 0 ≠ 0)
    (hp_deriv0 : deriv (fun u : ℝ ↦ p.eval u) 0 = deriv f 0)
    (hf_ball_cd : ContDiffOn ℝ (N + 1) f (Metric.ball (0 : ℝ) r₀))
    (hphi_cd : ContDiffOn ℝ N (fun x ↦ if x = 0 then (deriv f 0)⁻¹ else x / f x)
      (Metric.ball (0 : ℝ) r₁))
    (hrem_f : ∀ x ∈ Metric.closedBall (0 : ℝ) δ₀,
      |f x - p.eval x| ≤ M / ((N + 1)! : ℝ) * |x| ^ (N + 1)) :
    ∀ n ∈ Finset.Icc 1 N,
      iteratedDeriv (n - 1)
          (fun x : ℝ ↦ (if x = 0 then (deriv f 0)⁻¹ else x / f x) ^ n) 0 =
        iteratedDeriv (n - 1)
          (fun x : ℝ ↦
            (if x = 0 then (deriv (fun u : ℝ ↦ p.eval u) 0)⁻¹ else x / p.eval x) ^ n) 0 := by
  let phi : ℝ → ℝ := fun x ↦ if x = 0 then (deriv f 0)⁻¹ else x / f x
  let ψ : ℝ → ℝ := fun x ↦ if x = 0 then (deriv (fun u : ℝ ↦ p.eval u) 0)⁻¹ else x / p.eval x
  have hphi_eq : phi = fun x ↦ (dslope f 0 x)⁻¹ := by
    ext x
    dsimp only [phi]
    simpa only [sub_zero] using (Real.dslope_inv_eq_ite hf0 x).symm
  have hψ_eq : ψ = fun x ↦ (dslope (fun u : ℝ ↦ p.eval u) 0 x)⁻¹ := by
    ext x
    dsimp only [ψ]
    simpa only [sub_zero] using
      (Real.dslope_inv_eq_ite (f := fun u : ℝ ↦ p.eval u) (a := 0) (b := 0) hp0 x).symm
  have hdslope_diff : (fun x : ℝ ↦ dslope f 0 x - dslope (fun u : ℝ ↦ p.eval u) 0 x) =O[𝓝 0]
      fun x : ℝ ↦ |x| ^ N := by
    refine Asymptotics.isBigO_iff.mpr ⟨M / ((N + 1)! : ℝ), ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ₀_pos] with x hx
    have hnorm_rhs : ‖|x| ^ N‖ = |x| ^ N := abs_of_nonneg (pow_nonneg (abs_nonneg x) N)
    rw [Real.norm_eq_abs, hnorm_rhs]
    rcases eq_or_ne x 0 with rfl | hne
    · simp only [dslope_same, hp_deriv0, sub_self, abs_zero]
      positivity
    · rw [dslope_of_ne f hne, dslope_of_ne (fun u ↦ p.eval u) hne, slope_def_field,
        slope_def_field, hf0, hp0, sub_zero, sub_zero, sub_zero, ← sub_div, abs_div]
      have hx_pos : 0 < |x| := abs_pos.mpr hne
      calc
        |f x - p.eval x| / |x| ≤ (M / ((N + 1)! : ℝ) * |x| ^ (N + 1)) / |x| :=
            div_le_div_of_nonneg_right (hrem_f x hx) hx_pos.le
        _ = M / ((N + 1)! : ℝ) * |x| ^ N := by
            rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hx_pos.ne']
  have hphi_at : ContDiffAt ℝ N phi 0 := hphi_cd.contDiffAt (Metric.ball_mem_nhds 0 hr₁_pos)
  have hp_cd : ContDiffOn ℝ (N + 1) (fun u : ℝ ↦ p.eval u) Set.univ := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using
      (p.contDiff_aeval (𝕜 := ℝ) (N + 1)).contDiffOn
  have hψ_at : ContDiffAt ℝ N ψ 0 := by
    rw [hψ_eq]
    refine ContDiffAt.inv ?_ ?_
    · exact ContDiffAt.dslope
        ((p.contDiff_aeval (𝕜 := ℝ) (N + 1)).contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]))
    · rw [dslope_same, hp_deriv0]
      exact hf'
  have hphiψ_diff : (fun x : ℝ ↦ phi x - ψ x) =O[𝓝 0] fun x : ℝ ↦ |x| ^ N := by
    have hd_f_ne : ∀ᶠ x in 𝓝 (0 : ℝ), dslope f 0 x ≠ 0 := by
      have hd_cont : ContinuousAt (dslope f 0) 0 :=
        ((ContDiffOn.dslope_of_convex Metric.isOpen_ball (convex_ball 0 r₀)
          (Metric.mem_ball_self hr₀_pos) hf_ball_cd).contDiffAt
          (Metric.ball_mem_nhds 0 hr₀_pos)).continuousAt
      exact hd_cont.eventually_ne (by simpa [dslope_same] using hf')
    have hd_p_ne : ∀ᶠ x in 𝓝 (0 : ℝ), dslope (fun u : ℝ ↦ p.eval u) 0 x ≠ 0 := by
      have hd_cont : ContinuousAt (dslope (fun u : ℝ ↦ p.eval u) 0) 0 :=
        ((ContDiffOn.dslope_of_convex isOpen_univ convex_univ
          (Set.mem_univ 0) hp_cd).contDiffAt Filter.univ_mem).continuousAt
      exact hd_cont.eventually_ne (by simpa [dslope_same, hp_deriv0] using hf')
    have hprod_eq : (fun x : ℝ ↦ phi x - ψ x) =ᶠ[𝓝 (0 : ℝ)]
        fun x ↦ (dslope (fun u : ℝ ↦ p.eval u) 0 x - dslope f 0 x) * (phi x * ψ x) := by
      filter_upwards [hd_f_ne, hd_p_ne] with x hdf hdp
      rw [hphi_eq, hψ_eq]
      dsimp only
      field_simp [hdf, hdp]
    have h1 : (fun x : ℝ ↦ dslope (fun u : ℝ ↦ p.eval u) 0 x - dslope f 0 x) =O[𝓝 0]
        fun x : ℝ ↦ |x| ^ N := by
      simpa only [neg_sub] using hdslope_diff.neg_left
    have h2 : (fun x : ℝ ↦ phi x * ψ x) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa only [mul_one] using
        (hphi_at.continuousAt.isBigO_one ℝ).mul (hψ_at.continuousAt.isBigO_one ℝ)
    have hmain : (fun x : ℝ ↦ (dslope (fun u : ℝ ↦ p.eval u) 0 x - dslope f 0 x) * (phi x * ψ x))
        =O[𝓝 0] fun x : ℝ ↦ |x| ^ N := by
      simpa only [mul_one] using h1.mul h2
    exact hmain.congr' hprod_eq.symm EventuallyEq.rfl
  intro n hn
  have hn_bounds : 1 ≤ n ∧ n ≤ N := Finset.mem_Icc.mp hn
  have hpow_bigO : (fun x : ℝ ↦ phi x ^ n - ψ x ^ n) =O[𝓝 0] fun x : ℝ ↦ |x| ^ N := by
    have heq_fac : (fun x : ℝ ↦ phi x ^ n - ψ x ^ n) =
        fun x ↦ (phi x - ψ x) * ∑ i ∈ Finset.range n, phi x ^ i * ψ x ^ (n - 1 - i) := by
      ext x
      exact ((Commute.all (phi x) (ψ x)).mul_geom_sum₂ n).symm
    have hsum_cont : ContinuousAt
        (fun x ↦ ∑ i ∈ Finset.range n, phi x ^ i * ψ x ^ (n - 1 - i)) 0 :=
      tendsto_finsetSum _ fun i _ ↦ (hphi_at.continuousAt.pow i).mul (hψ_at.continuousAt.pow _)
    rw [heq_fac]
    simpa only [mul_one] using hphiψ_diff.mul (hsum_cont.isBigO_one ℝ)
  have h_o : (fun x : ℝ ↦ |x| ^ N) =o[𝓝 0] fun x : ℝ ↦ x ^ (N - 1) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
    have hx_lt : |x| < c := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) N), Real.norm_eq_abs, abs_pow,
      show N = N - 1 + 1 from (Nat.sub_add_cancel hN).symm, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hx_lt.le (pow_nonneg (abs_nonneg x) _)
  have hpow_cd : ContDiffAt ℝ (N - 1 : ℕ) (fun x : ℝ ↦ phi x ^ n - ψ x ^ n) 0 :=
    ((hphi_at.pow n).sub (hψ_at.pow n)).of_le (by exact_mod_cast Nat.sub_le N 1)
  have hzero := Real.iteratedDeriv_eq_zero_of_isLittleO_pow
    hpow_cd (hpow_bigO.trans_isLittleO h_o) (n - 1) (by omega)
  have hle_n : ((n - 1 : ℕ) : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) := by
    exact_mod_cast (show n - 1 ≤ N by omega)
  rw [show (fun x : ℝ ↦ phi x ^ n - ψ x ^ n) = (fun x ↦ phi x ^ n) - (fun x ↦ ψ x ^ n) from rfl,
    iteratedDeriv_sub ((hphi_at.pow n).of_le hle_n) ((hψ_at.pow n).of_le hle_n)] at hzero
  exact sub_eq_zero.mp hzero

private theorem exists_taylor_poly_approx_of_contDiffAt {f : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hf : ContDiffAt ℝ (N + 1) f 0) (hf0 : f 0 = 0) (hf' : deriv f 0 ≠ 0) :
    ∃ r₀ δ₀ M : ℝ, ∃ p : Polynomial ℝ,
      0 < r₀ ∧ 0 < δ₀ ∧ 0 ≤ M ∧
      ContDiffOn ℝ (N + 1) f (Metric.ball 0 r₀) ∧
      Metric.closedBall (0 : ℝ) δ₀ ⊆ Metric.ball (0 : ℝ) r₀ ∧
      (∀ ξ ∈ Metric.closedBall (0 : ℝ) δ₀, |deriv f 0| / 2 ≤ |deriv f ξ|) ∧
      p.eval 0 = 0 ∧
      p.derivative.eval 0 = deriv f 0 ∧
      (∀ x ∈ Metric.closedBall (0 : ℝ) δ₀,
        |f x - p.eval x| ≤ M / ((N + 1)! : ℝ) * |x| ^ (N + 1)) := by
  have hN_cast : (1 : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) + 1 := by exact_mod_cast Nat.le_add_left 1 N
  obtain ⟨r₀, hr₀_pos, hball_f⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by simp))
  have hf_ball_cd : ContDiffOn ℝ (N + 1) f (Metric.ball 0 r₀) :=
    Metric.isOpen_ball.contDiffOn_iff.mpr fun x hx ↦ hball_f hx
  have hderiv_cont : ContinuousAt (deriv f) 0 :=
    ((hf_ball_cd.continuousOn_deriv_of_isOpen Metric.isOpen_ball hN_cast).continuousAt
      (Metric.ball_mem_nhds 0 hr₀_pos))
  have hf'_ball : ∀ᶠ ξ in 𝓝 (0 : ℝ), |deriv f 0| / 2 ≤ |deriv f ξ| :=
    (hderiv_cont.norm.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hf')))).mono
      fun _ hξ ↦ hξ.le
  obtain ⟨r_mvt, hr_mvt_pos, hr_mvt_sub⟩ := Metric.mem_nhds_iff.mp hf'_ball
  let δ₀ : ℝ := min (r₀ / 2) (r_mvt / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr₀_pos) (half_pos hr_mvt_pos)
  have hclosed_sub : Metric.closedBall (0 : ℝ) δ₀ ⊆ Metric.ball (0 : ℝ) r₀ := fun t ht ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith [min_le_left (r₀ / 2) (r_mvt / 2)]
  have hmvt_bd : ∀ ξ ∈ Metric.closedBall (0 : ℝ) δ₀, |deriv f 0| / 2 ≤ |deriv f ξ| :=
    fun ξ hξ ↦ by
      apply hr_mvt_sub
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hξ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      linarith [min_le_right (r₀ / 2) (r_mvt / 2)]
  have hit_cont : ContinuousOn (iteratedDeriv (N + 1) f) (Metric.closedBall (0 : ℝ) δ₀) :=
    ((hf_ball_cd.continuousOn_iteratedDerivWithin le_rfl Metric.isOpen_ball.uniqueDiffOn).congr
      fun t ht ↦ (iteratedDerivWithin_of_isOpen Metric.isOpen_ball ht).symm).mono hclosed_sub
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ) δ₀).exists_bound_of_continuousOn hit_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hit_bd : ∀ t ∈ Metric.closedBall (0 : ℝ) δ₀, |iteratedDeriv (N + 1) f t| ≤ M := fun t ht ↦
    (by simpa only [Real.norm_eq_abs] using hM₀ t ht : |iteratedDeriv (N + 1) f t| ≤ M₀).trans
      (le_max_left M₀ 0)
  let p : Polynomial ℝ :=
    ∑ k ∈ Finset.range (N + 1), Polynomial.C ((k ! : ℝ)⁻¹ * iteratedDeriv k f 0) * Polynomial.X ^ k
  have hp_taylor : ∀ x : ℝ, p.eval x = taylorWithinEval f N Set.univ 0 x := fun x ↦ by
    rw [taylor_within_apply]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hp0 : p.eval 0 = 0 := by rw [hp_taylor, taylorWithinEval_self, hf0]
  have hp'_eq : p.derivative.eval 0 = deriv f 0 := by
    have hp_deriv : deriv (fun x : ℝ ↦ p.eval x) 0 = deriv f 0 := by
      rw [show (fun x : ℝ ↦ p.eval x) = taylorWithinEval f N Set.univ 0 from funext hp_taylor]
      obtain ⟨N', hN'⟩ := Nat.exists_eq_add_of_le' hN
      rw [hN', (hasDerivAt_taylorWithinEval_succ (x₀ := 0) (x := 0) (s := Set.univ) f N').deriv,
        taylorWithinEval_self, derivWithin_univ]
    simpa only [Polynomial.deriv] using hp_deriv
  refine ⟨r₀, δ₀, M, p, hr₀_pos, hδ₀_pos, hM_nn, hf_ball_cd, hclosed_sub, hmvt_bd, hp0, hp'_eq,
    fun x hx ↦ ?_⟩
  rw [hp_taylor]
  have hsub_uIcc : uIcc 0 x ⊆ Metric.closedBall (0 : ℝ) δ₀ :=
    (convex_closedBall (0 : ℝ) δ₀).ordConnected.uIcc_subset
      (Metric.mem_closedBall_self hδ₀_pos.le) hx
  have hbd := TauCeti.abs_sub_taylorWithinEval_le
    (fun t ht ↦ hf_ball_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hclosed_sub (hsub_uIcc ht))))
    fun t ht ↦ hit_bd t (hsub_uIcc (uIoo_subset_uIcc_self ht))
  rw [sub_zero] at hbd
  exact hbd.trans_eq (by ring)

private theorem lagrange_inversion_limited_smoothness_zero {f : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hf : ContDiffAt ℝ (N + 1) f 0) (hf0 : f 0 = 0) (hf' : deriv f 0 ≠ 0) :
    ∃ a₁ a₂ : ℝ, 0 ∈ Set.Ioo a₁ a₂ ∧ ∃ b₁ b₂ : ℝ, 0 ∈ Set.Ioo b₁ b₂ ∧ ∃ g : ℝ → ℝ,
      (∀ y ∈ Set.Ioo b₁ b₂, ∃! x ∈ Set.Ioo a₁ a₂, f x = y) ∧
      (∀ y ∈ Set.Ioo b₁ b₂, g y ∈ Set.Ioo a₁ a₂ ∧ f (g y) = y) ∧
      Set.MapsTo f (g '' Set.Ioo b₁ b₂) (Set.Ioo b₁ b₂) ∧
      Set.MapsTo g (Set.Ioo b₁ b₂) (g '' Set.Ioo b₁ b₂) ∧
      Set.LeftInvOn g f (g '' Set.Ioo b₁ b₂) ∧
      Set.RightInvOn g f (Set.Ioo b₁ b₂) ∧
      ContDiffOn ℝ (N + 1) g (Set.Ioo b₁ b₂) ∧
      (∀ x ∈ Set.Ioo a₁ a₂, x ≠ 0 → f x ≠ 0) ∧
      ContDiffOn ℝ N
        (fun x ↦ if x = 0 then (deriv f 0)⁻¹ else x / f x)
        (Set.Ioo a₁ a₂) ∧
      (fun y : ℝ ↦
        g y -
          ∑ n ∈ Finset.Icc 1 N,
            y ^ n / (n ! : ℝ) *
              iteratedDeriv (n - 1)
                (fun x ↦ (if x = 0 then (deriv f 0)⁻¹ else x / f x) ^ n) 0) =O[𝓝 (0 : ℝ)]
        fun y : ℝ ↦ |y| ^ (N + 1) := by
  obtain ⟨r₀, δ₀, M, p, hr₀_pos, hδ₀_pos, hM_nn, hf_ball_cd, hclosed_sub, hmvt_bd, hp0, hp'_eq,
      hrem_f⟩ := exists_taylor_poly_approx_of_contDiffAt hN hf hf0 hf'
  have hN_cast : (1 : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) + 1 := by exact_mod_cast Nat.le_add_left 1 N
  have hp_deriv0 : deriv (fun x : ℝ ↦ p.eval x) 0 = deriv f 0 := by rw [Polynomial.deriv, hp'_eq]
  obtain ⟨Θp, r₂p, hr₂p_pos, hΘp, hp_symm0, hp_diff, hr₂p_sub, hpInv_tay_r⟩ :=
    poly_inverse_lagrange_isBigO p N hδ₀_pos hp0 hp'_eq hf'
  let Lf : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 (deriv f 0) hf')
  have hLf : (Lf : ℝ →L[ℝ] ℝ) = fderiv ℝ f 0 := by
    ext
    simp [Lf, ContinuousLinearEquiv.unitsEquivAut]
  obtain ⟨Θf, hΘf, h0Θf, _, hΘf_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hf_ball_cd Metric.isOpen_ball
      (Metric.mem_ball_self hr₀_pos) hN_cast hLf
  have hf_symm0 : Θf.symm 0 = 0 := by simpa [hΘf, hf0] using Θf.left_inv h0Θf
  have h0Θf_tgt : (0 : ℝ) ∈ Θf.target := by simpa [hΘf, hf0] using Θf.map_source h0Θf
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.isOpen_iff.mp Θf.open_source 0 h0Θf
  let r₁ : ℝ := min r₁' δ₀
  have hr₁_pos : 0 < r₁ := lt_min hr₁'_pos hδ₀_pos
  have hr₁_sub_src : Metric.ball (0 : ℝ) r₁ ⊆ Θf.source :=
    fun x hx ↦ hr₁'_sub (Metric.ball_subset_ball (min_le_left r₁' δ₀) hx)
  have hr₁_sub_δ₀ : Metric.ball (0 : ℝ) r₁ ⊆ Metric.closedBall (0 : ℝ) δ₀ := fun x hx ↦ by
    have hx' : x ∈ Metric.ball (0 : ℝ) δ₀ := Metric.ball_subset_ball (min_le_right r₁' δ₀) hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx'
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx'.le
  have hpre_f : Θf.symm ⁻¹' Metric.ball (0 : ℝ) r₁ ∈ 𝓝 (0 : ℝ) :=
    (hΘf_cd.contDiffAt (Θf.open_target.mem_nhds h0Θf_tgt)).continuousAt.preimage_mem_nhds
      (by simpa [hf_symm0] using Metric.ball_mem_nhds 0 hr₁_pos)
  obtain ⟨r₂', hr₂'_pos, hr₂'_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (Θf.open_target.mem_nhds h0Θf_tgt) hpre_f)
  let r₂ : ℝ := min r₂' r₂p
  have hr₂_pos : 0 < r₂ := lt_min hr₂'_pos hr₂p_pos
  have hf_ne0 : ∀ x ∈ Metric.ball (0 : ℝ) r₁, x ≠ 0 → f x ≠ 0 := by
    intro x hx hne hx0
    have hEq : Θf x = Θf 0 := by simpa [hΘf, hf0] using hx0
    have hinv := congrArg Θf.symm hEq
    rw [Θf.left_inv (hr₁_sub_src hx), Θf.left_inv h0Θf] at hinv
    exact hne hinv
  let phi : ℝ → ℝ := fun x ↦ if x = 0 then (deriv f 0)⁻¹ else x / f x
  have hphi_eq : phi = fun x ↦ (dslope f 0 x)⁻¹ := by
    ext x
    dsimp only [phi]
    simpa only [sub_zero] using (Real.dslope_inv_eq_ite hf0 x).symm
  have hphi_cd : ContDiffOn ℝ N phi (Metric.ball (0 : ℝ) r₁) := by
    rw [hphi_eq]
    refine ContDiffOn.inv ?_ fun x hx ↦ ?_
    · exact ContDiffOn.dslope_of_convex Metric.isOpen_ball (convex_ball 0 r₁)
        (Metric.mem_ball_self hr₁_pos) (hf_ball_cd.mono (hr₁_sub_δ₀.trans hclosed_sub))
    · rcases eq_or_ne x 0 with rfl | hne
      · simpa [dslope_same] using hf'
      · rw [dslope_of_ne f hne, slope_def_field, hf0, sub_zero, sub_zero]
        exact div_ne_zero (hf_ne0 x hx hne) hne
  have hr₂'_closed :
      Metric.ball (0 : ℝ) r₂' ⊆ Θf.target ∩ Θf.symm ⁻¹' Metric.closedBall (0 : ℝ) δ₀ :=
    fun y hy ↦ ⟨(hr₂'_sub hy).1, hr₁_sub_δ₀ (hr₂'_sub hy).2⟩
  have hg_pInv_bigO := inverse_mvt_diff_isBigO hf' hr₂'_pos hr₂p_pos hM_nn hf_ball_cd
    hclosed_sub hmvt_bd hrem_f hΘf hr₂'_closed hΘp hp_symm0 hp_diff hr₂p_sub
  have hderiv_match := iteratedDeriv_pow_eq_of_dslope_bigO hN hr₀_pos hδ₀_pos hr₁_pos hM_nn
    hf0 hp0 hf' hp_deriv0 hf_ball_cd hphi_cd hrem_f
  have hI_eq : Set.Ioo (-r₁) r₁ = Metric.ball (0 : ℝ) r₁ := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  have hJ_eq : Set.Ioo (-r₂) r₂ = Metric.ball (0 : ℝ) r₂ := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  have hy_ball : ∀ {y : ℝ}, y ∈ Set.Ioo (-r₂) r₂ → y ∈ Metric.ball (0 : ℝ) r₂' := fun hy ↦
    Metric.ball_subset_ball (min_le_left r₂' r₂p) (hJ_eq ▸ hy)
  have hΘf_tgt : ∀ {y : ℝ}, y ∈ Set.Ioo (-r₂) r₂ → y ∈ Θf.target := fun hy ↦
    (hr₂'_sub (hy_ball hy)).1
  have hfy : ∀ {y : ℝ}, y ∈ Set.Ioo (-r₂) r₂ → f (Θf.symm y) = y := fun hy ↦ by
    simpa [hΘf] using Θf.right_inv (hΘf_tgt hy)
  refine ⟨-r₁, r₁, hI_eq ▸ Metric.mem_ball_self hr₁_pos, -r₂, r₂,
    hJ_eq ▸ Metric.mem_ball_self hr₂_pos, Θf.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine fun y hy ↦ ⟨Θf.symm y, ⟨hI_eq ▸ (hr₂'_sub (hy_ball hy)).2, hfy hy⟩,
      fun x ⟨hx, hfx⟩ ↦ ?_⟩
    calc
      x = Θf.symm (Θf x) := (Θf.left_inv (hr₁_sub_src (hI_eq ▸ hx))).symm
      _ = Θf.symm y := by rw [hΘf, hfx]
  · exact fun y hy ↦ ⟨hI_eq ▸ (hr₂'_sub (hy_ball hy)).2, hfy hy⟩
  · rintro _ ⟨y, hy, rfl⟩
    rwa [hfy hy]
  · exact fun y hy ↦ Set.mem_image_of_mem _ hy
  · rintro _ ⟨y, hy, rfl⟩
    rw [hfy hy]
  · exact fun y hy ↦ hfy hy
  · exact hJ_eq ▸ hΘf_cd.mono fun y hy ↦
      (hr₂'_sub (Metric.ball_subset_ball (min_le_left r₂' r₂p) hy)).1
  · exact hI_eq ▸ hf_ne0
  · exact hI_eq ▸ (hphi_cd : ContDiffOn ℝ N
      (fun x ↦ if x = 0 then (deriv f 0)⁻¹ else x / f x) (Metric.ball (0 : ℝ) r₁))
  · refine (hg_pInv_bigO.add hpInv_tay_r).congr' (Eventually.of_forall fun y ↦ ?_)
      EventuallyEq.rfl
    have hsum_eq :
        (∑ n ∈ Finset.Icc 1 N, y ^ n / (n ! : ℝ) *
          iteratedDeriv (n - 1) (fun x : ℝ ↦ (if x = 0 then (deriv f 0)⁻¹ else x / f x) ^ n) 0) =
        ∑ n ∈ Finset.Icc 1 N, y ^ n / (n ! : ℝ) *
          iteratedDeriv (n - 1) (fun x : ℝ ↦
            (if x = 0 then (deriv (fun u : ℝ ↦ p.eval u) 0)⁻¹ else x / p.eval x) ^ n) 0 :=
      Finset.sum_congr rfl fun n hn ↦ by rw [hderiv_match n hn]
    dsimp only
    rw [hsum_eq]
    ring

/-- **Real Lagrange inversion theorem with limited smoothness.** Let `f : ℝ → ℝ` be `C^(N + 1)`
at `a` with `N ≥ 1`, `f a = b`, and `deriv f a ≠ 0`. Then there exist open intervals
`I = Set.Ioo a₁ a₂` about `a` and `J = Set.Ioo b₁ b₂` about `b` such that for each `y ∈ J` there
is a unique `x ∈ I` solving `f x = y`; setting `g y = x`, the maps `f : g '' J → J` and
`g : J → g '' J` are mutual inverses, `g` is `C^(N + 1)` on `J`, `f x ≠ b` on `I \ {a}`, the
function `φ x = if x = a then (deriv f a)⁻¹ else (x - a) / (f x - b)` is `C^N` on `I`, and as
`y → b`,
`g y - (a + ∑ n ∈ Finset.Icc 1 N, (y - b) ^ n / (n ! : ℝ) *`
`iteratedDeriv (n - 1) (fun x ↦ φ x ^ n) a) =O[𝓝 b] fun y ↦ |y - b| ^ (N + 1)`. -/
theorem lagrange_inversion_limited_smoothness {f : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (hf : ContDiffAt ℝ (N + 1) f a) (hfab : f a = b) (hf' : deriv f a ≠ 0) :
    ∃ a₁ a₂ : ℝ, a ∈ Set.Ioo a₁ a₂ ∧ ∃ b₁ b₂ : ℝ, b ∈ Set.Ioo b₁ b₂ ∧ ∃ g : ℝ → ℝ,
      (∀ y ∈ Set.Ioo b₁ b₂, ∃! x ∈ Set.Ioo a₁ a₂, f x = y) ∧
      (∀ y ∈ Set.Ioo b₁ b₂, g y ∈ Set.Ioo a₁ a₂ ∧ f (g y) = y) ∧
      Set.MapsTo f (g '' Set.Ioo b₁ b₂) (Set.Ioo b₁ b₂) ∧
      Set.MapsTo g (Set.Ioo b₁ b₂) (g '' Set.Ioo b₁ b₂) ∧
      Set.LeftInvOn g f (g '' Set.Ioo b₁ b₂) ∧
      Set.RightInvOn g f (Set.Ioo b₁ b₂) ∧
      ContDiffOn ℝ (N + 1) g (Set.Ioo b₁ b₂) ∧
      (∀ x ∈ Set.Ioo a₁ a₂, x ≠ a → f x ≠ b) ∧
      ContDiffOn ℝ N
        (fun x ↦ if x = a then (deriv f a)⁻¹ else (x - a) / (f x - b))
        (Set.Ioo a₁ a₂) ∧
      (fun y : ℝ ↦
        g y -
          (a +
            ∑ n ∈ Finset.Icc 1 N,
              (y - b) ^ n / (n ! : ℝ) *
                iteratedDeriv (n - 1)
                  (fun x ↦
                    (if x = a then (deriv f a)⁻¹ else (x - a) / (f x - b)) ^ n)
                  a)) =O[𝓝 b]
        fun y : ℝ ↦ |y - b| ^ (N + 1) := by
  let f₀ : ℝ → ℝ := fun u ↦ f (a + u) - b
  have hf₀_cd : ContDiffAt ℝ (N + 1) f₀ 0 := by
    have hshift : ContDiffAt ℝ (N + 1) (fun u : ℝ ↦ a + u) 0 := by fun_prop
    have hfa : ContDiffAt ℝ (N + 1) f (a + 0) := by simpa only [add_zero] using hf
    exact (hfa.comp 0 hshift).sub contDiffAt_const
  have hf₀0 : f₀ 0 = 0 := by simp [f₀, hfab]
  have hf₀_deriv : deriv f₀ 0 = deriv f a := by
    change deriv (fun u : ℝ ↦ f (a + u) - b) 0 = deriv f a
    rw [deriv_sub_const, deriv_comp_const_add, add_zero]
  have hf₀' : deriv f₀ 0 ≠ 0 := by simpa [hf₀_deriv] using hf'
  obtain ⟨u₁, u₂, hu0, v₁, v₂, hv0, g₀, huniq₀, hg₀_inv, _, _, _, _, hg₀_cd, hf₀_ne, hphi₀_cd,
      ho₀⟩ :=
    lagrange_inversion_limited_smoothness_zero hN hf₀_cd hf₀0 hf₀'
  let a₁ : ℝ := a + u₁
  let a₂ : ℝ := a + u₂
  let b₁ : ℝ := b + v₁
  let b₂ : ℝ := b + v₂
  let g : ℝ → ℝ := fun y ↦ a + g₀ (y - b)
  have hI_iff : ∀ x : ℝ, x ∈ Set.Ioo a₁ a₂ ↔ x - a ∈ Set.Ioo u₁ u₂ := by
    intro x
    simp only [a₁, a₂, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hJ_iff : ∀ y : ℝ, y ∈ Set.Ioo b₁ b₂ ↔ y - b ∈ Set.Ioo v₁ v₂ := by
    intro y
    simp only [b₁, b₂, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  let phi : ℝ → ℝ := fun x ↦ if x = a then (deriv f a)⁻¹ else (x - a) / (f x - b)
  let phi₀ : ℝ → ℝ := fun u ↦ if u = 0 then (deriv f₀ 0)⁻¹ else u / f₀ u
  have hphi_shift : ∀ x : ℝ, phi x = phi₀ (x - a) := by
    intro x
    rcases eq_or_ne x a with rfl | hne
    · simp [phi, phi₀, hf₀_deriv]
    · have hx0 : x - a ≠ 0 := sub_ne_zero.mpr hne
      simp [phi, phi₀, hne, hx0, f₀, add_sub_cancel]
  refine ⟨a₁, a₂, ?_, b₁, b₂, ?_, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [a₁, a₂, Set.mem_Ioo]
    exact ⟨by linarith [hu0.1], by linarith [hu0.2]⟩
  · simp only [b₁, b₂, Set.mem_Ioo]
    exact ⟨by linarith [hv0.1], by linarith [hv0.2]⟩
  · intro y hy
    obtain ⟨u, ⟨hu_mem, hfu⟩, hu_uniq⟩ := huniq₀ (y - b) ((hJ_iff y).mp hy)
    refine ⟨a + u, ⟨?_, ?_⟩, fun x ⟨hx_mem, hfx⟩ ↦ ?_⟩
    · rw [hI_iff, add_sub_cancel_left]
      exact hu_mem
    · have h1 : f (a + u) - b = y - b := hfu
      linarith
    · have hfx₀ : f₀ (x - a) = y - b := by simp [f₀, add_sub_cancel, hfx]
      have hx_eq : x - a = u := hu_uniq (x - a) ⟨(hI_iff x).mp hx_mem, hfx₀⟩
      linarith
  · intro y hy
    have hmem : g₀ (y - b) ∈ Set.Ioo u₁ u₂ ∧ f₀ (g₀ (y - b)) = y - b :=
      hg₀_inv (y - b) ((hJ_iff y).mp hy)
    refine ⟨?_, ?_⟩
    · rw [hI_iff]
      simpa [g] using hmem.1
    · have h1 : f (a + g₀ (y - b)) - b = y - b := hmem.2
      change f (a + g₀ (y - b)) = y
      linarith
  · rintro x ⟨y, hy, rfl⟩
    have hmem := (hg₀_inv (y - b) ((hJ_iff y).mp hy)).2
    have h1 : f (a + g₀ (y - b)) - b = y - b := hmem
    have hfy : f (g y) = y := by
      change f (a + g₀ (y - b)) = y
      linarith
    rwa [hfy]
  · intro y hy
    exact Set.mem_image_of_mem _ hy
  · rintro x ⟨y, hy, rfl⟩
    have hmem := (hg₀_inv (y - b) ((hJ_iff y).mp hy)).2
    have h1 : f (a + g₀ (y - b)) - b = y - b := hmem
    have hfy : f (g y) = y := by
      change f (a + g₀ (y - b)) = y
      linarith
    rw [hfy]
  · intro y hy
    have hmem := (hg₀_inv (y - b) ((hJ_iff y).mp hy)).2
    have h1 : f (a + g₀ (y - b)) - b = y - b := hmem
    change f (a + g₀ (y - b)) = y
    linarith
  · have hg_sub : ContDiffOn ℝ (N + 1) (fun y : ℝ ↦ y - b) (Set.Ioo b₁ b₂) := by fun_prop
    exact contDiffOn_const.add (hg₀_cd.comp hg_sub fun y hy ↦ (hJ_iff y).mp hy)
  · intro x hx hne hfb
    have hne₀ : x - a ≠ 0 := sub_ne_zero.mpr hne
    have hf₀_zero : f₀ (x - a) = 0 := by simp [f₀, add_sub_cancel, hfb]
    exact hf₀_ne (x - a) ((hI_iff x).mp hx) hne₀ hf₀_zero
  · have hsub_cd : ContDiffOn ℝ N (fun x : ℝ ↦ x - a) (Set.Ioo a₁ a₂) := by fun_prop
    have hcomp : ContDiffOn ℝ N (fun x : ℝ ↦ phi₀ (x - a)) (Set.Ioo a₁ a₂) :=
      hphi₀_cd.comp hsub_cd fun x hx ↦ (hI_iff x).mp hx
    refine hcomp.congr fun x _ ↦ hphi_shift x
  · have hderiv_eq : ∀ n : ℕ,
        iteratedDeriv (n - 1) (fun x : ℝ ↦ phi x ^ n) a =
          iteratedDeriv (n - 1) (fun u : ℝ ↦ phi₀ u ^ n) 0 := by
      intro n
      have hfun : (fun x : ℝ ↦ phi x ^ n) = fun x : ℝ ↦ phi₀ (x - a) ^ n := by
        ext x
        rw [hphi_shift x]
      rw [hfun]
      have hshift :=
        congrFun (iteratedDeriv_comp_sub_const (n - 1) (fun u : ℝ ↦ phi₀ u ^ n) a) a
      simpa only [sub_self] using hshift
    have hsub_tend : Tendsto (fun y : ℝ ↦ y - b) (𝓝 b) (𝓝 (0 : ℝ)) := by
      have hcont : Continuous fun y : ℝ ↦ y - b := by fun_prop
      simpa only [sub_self] using (hcont.continuousAt (x := b)).tendsto
    have ho := ho₀.comp_tendsto hsub_tend
    refine ho.congr' (Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
    have hsum_eq :
        ∑ n ∈ Finset.Icc 1 N,
          (y - b) ^ n / (n ! : ℝ) * iteratedDeriv (n - 1) (fun x ↦ phi x ^ n) a =
        ∑ n ∈ Finset.Icc 1 N,
          (y - b) ^ n / (n ! : ℝ) * iteratedDeriv (n - 1) (fun u ↦ phi₀ u ^ n) 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hderiv_eq n]
    dsimp only [Function.comp_apply, g]
    rw [hsum_eq]
    ring

private theorem contDiff_if_pow (k m : ℕ) (hkm : k + 1 ≤ m) :
    ContDiff ℝ k (fun x : ℝ ↦ if 0 ≤ x then x ^ m else 0) := by
  induction k generalizing m with
  | zero =>
    refine contDiff_zero.mpr ?_
    refine continuous_if_le continuous_const continuous_id
      (continuous_pow m).continuousOn continuous_const.continuousOn fun x hx ↦ ?_
    have hm : m ≠ 0 := by omega
    simp [hx.symm, zero_pow hm]
  | succ k ih =>
    have hm_ge2 : 2 ≤ m := by omega
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ if 0 ≤ t then t ^ m else 0)
        (if 0 ≤ x then (m : ℝ) * x ^ (m - 1) else 0) x := by
      intro x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hev : (fun t : ℝ ↦ if 0 ≤ t then t ^ m else 0) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hx] with t ht
          have hnot : ¬(0 : ℝ) ≤ t := not_le.mpr ht
          simp [hnot]
        have hnot : ¬(0 : ℝ) ≤ x := not_le.mpr hx
        simpa [hnot] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      · rw [ite_eq_left le_rfl, zero_pow (by omega : m - 1 ≠ 0), mul_zero,
          hasDerivAt_iff_tendsto_slope_zero]
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hε)),
          self_mem_nhdsWithin] with t ht ht_ne
        have ht_ne : t ≠ 0 := by simpa using ht_ne
        have ht_lt : |t| < min 1 ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        rw [Real.dist_eq, sub_zero, zero_add, ite_eq_left le_rfl, zero_pow (by omega), sub_zero,
          smul_eq_mul, abs_mul, abs_inv]
        by_cases h0t : 0 ≤ t
        · obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 2 := ⟨m - 2, by omega⟩
          rw [ite_eq_left h0t, abs_pow]
          have heq : |t|⁻¹ * |t| ^ (r + 2) = |t| * |t| ^ r := by
            field_simp [abs_pos.mpr ht_ne]
            ring
          rw [heq]
          calc
            |t| * |t| ^ r ≤ |t| * 1 := by
              gcongr
              exact pow_le_one₀ (abs_nonneg t) (ht_lt.trans_le (min_le_left 1 ε)).le
            _ = |t| := mul_one _
            _ < ε := ht_lt.trans_le (min_le_right 1 ε)
        · simp [h0t, hε]
      · have hev : (fun t : ℝ ↦ if 0 ≤ t then t ^ m else 0) =ᶠ[𝓝 x] fun t ↦ t ^ m := by
          filter_upwards [Ioi_mem_nhds hx] with t ht
          simp [ht.le]
        rw [ite_eq_left hx.le]
        exact (hasDerivAt_pow m x).congr_of_eventuallyEq hev
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
    have hderiv_eq : deriv (fun x : ℝ ↦ if 0 ≤ x then x ^ m else 0) =
        fun x : ℝ ↦ (m : ℝ) * (if 0 ≤ x then x ^ (m - 1) else 0) := by
      ext x
      rw [(hderiv x).deriv]
      split_ifs <;> simp
    rw [hderiv_eq]
    exact contDiff_const.mul (ih (m - 1) (by omega))

/-- **Concrete non-analytic $C^{N+1}$ witness.** For every $N \ge 1$,
`f x = x + (if 0 ≤ x then x ^ (N + 2) else 0)` is $C^{N+1}$ at $0$ with $f(0) = 0$ and
$f'(0) = 1 \neq 0$, fails to be $C^{N+2}$ (and hence fails to be real analytic) at $0$, and
satisfies the limited-smoothness Lagrange inversion theorem at $a = 0, b = 0$. -/
theorem lagrange_inversion_limited_smoothness_nonanalytic_witness (N : ℕ) (hN : 1 ≤ N) :
    let f : ℝ → ℝ := fun x ↦ x + if 0 ≤ x then x ^ (N + 2) else 0
    ContDiffAt ℝ (N + 1) f 0 ∧
      ¬ ContDiffAt ℝ (N + 2) f 0 ∧
      ¬ AnalyticAt ℝ f 0 ∧
      f 0 = 0 ∧
      deriv f 0 = 1 ∧
      ∃ a₁ a₂ : ℝ, 0 ∈ Set.Ioo a₁ a₂ ∧ ∃ b₁ b₂ : ℝ, 0 ∈ Set.Ioo b₁ b₂ ∧ ∃ g : ℝ → ℝ,
        (∀ y ∈ Set.Ioo b₁ b₂, ∃! x ∈ Set.Ioo a₁ a₂, f x = y) ∧
        (∀ y ∈ Set.Ioo b₁ b₂, g y ∈ Set.Ioo a₁ a₂ ∧ f (g y) = y) ∧
        Set.MapsTo f (g '' Set.Ioo b₁ b₂) (Set.Ioo b₁ b₂) ∧
        Set.MapsTo g (Set.Ioo b₁ b₂) (g '' Set.Ioo b₁ b₂) ∧
        Set.LeftInvOn g f (g '' Set.Ioo b₁ b₂) ∧
        Set.RightInvOn g f (Set.Ioo b₁ b₂) ∧
        ContDiffOn ℝ (N + 1) g (Set.Ioo b₁ b₂) ∧
        (∀ x ∈ Set.Ioo a₁ a₂, x ≠ 0 → f x ≠ 0) ∧
        ContDiffOn ℝ N
          (fun x ↦ if x = 0 then (deriv f 0)⁻¹ else x / f x)
          (Set.Ioo a₁ a₂) ∧
        (fun y : ℝ ↦
          g y -
            ∑ n ∈ Finset.Icc 1 N,
              y ^ n / (n ! : ℝ) *
                iteratedDeriv (n - 1)
                  (fun x ↦ (if x = 0 then (deriv f 0)⁻¹ else x / f x) ^ n) 0) =O[𝓝 (0 : ℝ)]
          fun y : ℝ ↦ |y| ^ (N + 1) := by
  intro f
  let bump : ℝ → ℝ := fun x ↦ if 0 ≤ x then x ^ (N + 2) else 0
  have hbump_cd : ContDiff ℝ (N + 1) bump := contDiff_if_pow (N + 1) (N + 2) le_rfl
  have hf_cd : ContDiffAt ℝ (N + 1) f 0 := (contDiff_id.add hbump_cd).contDiffAt
  have hf0 : f 0 = 0 := by simp [f]
  have hbump_deriv : deriv bump 0 = 0 := by
    have hcd1 : ContDiffAt ℝ 1 bump 0 :=
      (hbump_cd.contDiffAt).of_le (by exact_mod_cast (show 1 ≤ N + 1 by omega))
    have hbo : bump =O[𝓝 (0 : ℝ)] fun x : ℝ ↦ |x| ^ (N + 2) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (pow_nonneg (abs_nonneg x) (N + 2))]
      by_cases hx : 0 ≤ x
      · simp only [bump, hx, ↓reduceIte, abs_pow]
        exact le_rfl
      · simp [bump, hx]
    have hlo_pow : (fun x : ℝ ↦ |x| ^ (N + 2)) =o[𝓝 (0 : ℝ)] fun x : ℝ ↦ |x| ^ (N + 1) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
      have hx_lt : |x| < c := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (abs_nonneg x) (N + 2)),
        abs_of_nonneg (pow_nonneg (abs_nonneg x) (N + 1)),
        show N + 2 = (N + 1) + 1 from rfl, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hx_lt.le (pow_nonneg (abs_nonneg x) (N + 1))
    have hlo : bump =o[𝓝 (0 : ℝ)] fun x : ℝ ↦ x ^ 1 := by
      refine (hbo.trans_isLittleO hlo_pow).trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) (N + 1)),
        pow_one, one_mul]
      simpa using pow_le_pow_of_le_one (abs_nonneg x) hx (by omega : 1 ≤ N + 1)
    have h0 := Real.iteratedDeriv_eq_zero_of_isLittleO_pow hcd1 hlo 1 le_rfl
    simpa only [iteratedDeriv_one] using h0
  have hf_eq : f = id + bump := rfl
  have hf_deriv : deriv f 0 = 1 := by
    have hdiff_id : DifferentiableAt ℝ (id : ℝ → ℝ) 0 := differentiableAt_id
    have hdiff_bump : DifferentiableAt ℝ bump 0 :=
      (hbump_cd.contDiffAt).differentiableAt (by positivity)
    rw [hf_eq, deriv_add hdiff_id hdiff_bump]
    simp [hbump_deriv]
  have hf_not_cd : ¬ ContDiffAt ℝ (N + 2) f 0 := by
    intro hcd
    have hne_inf : ((N : WithTop ℕ∞) + 2) ≠ ∞ := by
      have hcast : ((N : WithTop ℕ∞) + 2) = (((N + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast
      rw [hcast, ne_eq, WithTop.coe_inj]
      exact ENat.natCast_ne_top (N + 2)
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ (N + 2) f x := hcd.eventually hne_inf
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
    have hf_on : ContDiffOn ℝ (N + 2) f (Metric.ball 0 r) :=
      Metric.isOpen_ball.contDiffOn_iff.mpr fun x hx ↦ hr_sub hx
    have hcont : ContinuousAt (iteratedDeriv (N + 2) f) 0 := by
      have hitW : ContinuousOn (iteratedDerivWithin (N + 2) f (Metric.ball (0 : ℝ) r))
          (Metric.ball (0 : ℝ) r) :=
        hf_on.continuousOn_iteratedDerivWithin le_rfl Metric.isOpen_ball.uniqueDiffOn
      exact (hitW.congr fun x hx ↦
        (iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx).symm).continuousAt
        (Metric.ball_mem_nhds 0 hr_pos)
    have h_pos : ∀ x : ℝ, 0 < x → iteratedDeriv (N + 2) f x = ((N + 2)! : ℝ) := by
      intro x hx
      have hev_f : f =ᶠ[𝓝 x] (id + fun t : ℝ ↦ t ^ (N + 2)) := by
        filter_upwards [Ioi_mem_nhds hx] with t ht
        simp [f, ht.le]
      have hid_cd : ContDiffAt ℝ (N + 2) (id : ℝ → ℝ) x := by fun_prop
      have hpow_cd : ContDiffAt ℝ (N + 2) (fun t : ℝ ↦ t ^ (N + 2)) x := by fun_prop
      rw [hev_f.iteratedDeriv_eq, iteratedDeriv_add hid_cd hpow_cd]
      have hid0 : iteratedDeriv (N + 2) (id : ℝ → ℝ) x = 0 := by
        rw [← iteratedDerivWithin_univ, iteratedDerivWithin_id (Set.mem_univ x) uniqueDiffOn_univ]
        simp
      have hpow : iteratedDeriv (N + 2) (fun t : ℝ ↦ t ^ (N + 2)) x = ((N + 2)! : ℝ) := by
        rw [← iteratedDerivWithin_univ,
          iteratedDerivWithin_pow (Set.mem_univ x) uniqueDiffOn_univ (N + 2) (N + 2),
          Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      rw [hid0, hpow, zero_add]
    have h_neg : ∀ x : ℝ, x < 0 → iteratedDeriv (N + 2) f x = 0 := by
      intro x hx
      have hev_f : f =ᶠ[𝓝 x] (id : ℝ → ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with t ht
        simp [f, not_le.mpr ht]
      rw [hev_f.iteratedDeriv_eq, ← iteratedDerivWithin_univ,
        iteratedDerivWithin_id (Set.mem_univ x) uniqueDiffOn_univ]
      simp
    have ht_pos : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht_neg : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa using ht_pos.neg
    have hlim_pos : Tendsto (fun _ : ℕ ↦ ((N + 2)! : ℝ)) atTop
        (𝓝 (iteratedDeriv (N + 2) f 0)) :=
      (hcont.tendsto.comp ht_pos).congr fun n ↦
        h_pos ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    have hlim_neg : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (iteratedDeriv (N + 2) f 0)) :=
      (hcont.tendsto.comp ht_neg).congr fun n ↦
        h_neg (-((1 : ℝ) / ((n : ℝ) + 1))) (neg_lt_zero.mpr (by positivity))
    have hlim_eq1 : iteratedDeriv (N + 2) f 0 = ((N + 2)! : ℝ) :=
      tendsto_nhds_unique hlim_pos tendsto_const_nhds
    have hlim_eq2 : iteratedDeriv (N + 2) f 0 = 0 :=
      tendsto_nhds_unique hlim_neg tendsto_const_nhds
    have hfac_pos : (0 : ℝ) < ((N + 2)! : ℝ) := by positivity
    linarith
  have hf_not_an : ¬ AnalyticAt ℝ f 0 := fun han ↦
    hf_not_cd ((han.contDiffAt).of_le le_top)
  have hf'_ne : deriv f 0 ≠ 0 := by simp [hf_deriv]
  obtain ⟨a₁, a₂, ha, b₁, b₂, hb, g, huniq, hinv, hmaps1, hmaps2, hleft, hright, hg_cd, hne0,
      hφ_cd, ho⟩ :=
    lagrange_inversion_limited_smoothness hN hf_cd hf0 hf'_ne
  exact ⟨hf_cd, hf_not_cd, hf_not_an, hf0, hf_deriv, a₁, a₂, ha, b₁, b₂, hb, g, huniq, hinv,
    hmaps1, hmaps2, hleft, hright, hg_cd, hne0,
    hφ_cd.congr (fun x _ ↦ by simp), by simpa only [sub_zero, zero_add] using ho⟩

end Real

end Papers.arxiv_2606_15329
