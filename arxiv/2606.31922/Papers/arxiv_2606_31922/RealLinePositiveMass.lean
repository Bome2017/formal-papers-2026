module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability in the sense
   of sequences for certain non-Fredholm operators with a drift and Laplace and bi-Laplace
   operators", arXiv:2606.31922, https://arxiv.org/abs/2606.31922v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_31922/README.md.
-/

public import Papers.arxiv_2606_31922.RealLineOperator
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Whole Real Line Elliptic Regularity, Uniqueness, and Positive-Parameter Solvability

This module establishes $L^2(\mathbb{R}) \to H^4(\mathbb{R})$ elliptic regularity for
$L_{a,b} u = -u'' + u^{(4)} - b u' - a u$ (both in Fourier variables and for distributional
$L^2(\mathbb{R})$ solutions), proves the elliptic graph-norm bootstrap estimate upgrading
$L^2(\mathbb{R})$ sequence convergence to $H^4(\mathbb{R})$ convergence, establishes triviality of
the kernel of $L_{a,b}$ for all $a \in \mathbb{R}$ and $b \ne 0$, and proves unique solvability and
solvability in the sense of sequences on $\mathbb{R}$ when $a > 0$.

## Main declarations

- `Papers.arxiv_2606_31922.exists_h4_of_fourier_mul_eq`,
  `Papers.arxiv_2606_31922.exists_h4_of_l2_distr_solution`: $L^2 \to H^4$ elliptic regularity.
- `Papers.arxiv_2606_31922.norm_h4_le_norm_l2_add_norm_realLineOp`,
  `Papers.arxiv_2606_31922.tendsto_h4_of_tendsto_l2_of_realLineOp`: elliptic graph-norm estimate
  and $L^2 \to H^4$ sequence bootstrap.
- `Papers.arxiv_2606_31922.realLineOp_injective`: uniqueness of $H^4(\mathbb{R})$ solutions for
  $b \ne 0$.
- `Papers.arxiv_2606_31922.realLine_exists_unique_of_pos`,
  `Papers.arxiv_2606_31922.realLine_tendsto_of_pos`: unique solvability and convergence in the
  sense of sequences on $\mathbb{R}$ for $a > 0$.

## Source correspondence

- Source paper: Vitali Vougalter, `arXiv:2606.31922v1` (`seqdrnbif.tex`).
- $L^2 \to H^4$ regularity, uniqueness, and $L^2 \to H^4$ sequence bootstrap: `seqdrnbif.tex`,
  Section 2, lines 431–458 and 526–551.
- Positive-parameter solvability and sequence convergence: `seqdrnbif.tex`, Theorem 1.1(a),
  Theorem 1.2(a), and Section 2, lines 459–476 and 552–576.

## Formalization Notes

None. Formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_31922

open scoped BesselPotentialSpace ENNReal Laplacian LineDeriv SchwartzMap Topology
open Filter FourierTransform MeasureTheory TemperedDistribution

private theorem norm_lp_le_add_of_ae_le {f g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : ∀ᵐ x : ℝ, ‖f x‖ ≤ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖) :
    ‖f‖ ≤ c₁ * ‖g₁‖ + c₂ * ‖g₂‖ := by
  let G₁ : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp g₁).norm.toLp (fun x ↦ ‖g₁ x‖)
  let G₂ : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp g₂).norm.toLp (fun x ↦ ‖g₂ x‖)
  have hG₁ : (G₁ : ℝ → ℝ) =ᵐ[volume] fun x ↦ ‖g₁ x‖ := MemLp.coeFn_toLp _
  have hG₂ : (G₂ : ℝ → ℝ) =ᵐ[volume] fun x ↦ ‖g₂ x‖ := MemLp.coeFn_toLp _
  have hle : eLpNorm f 2 volume ≤ eLpNorm (c₁ • G₁ + c₂ • G₂ : Lp ℝ 2 (volume : Measure ℝ))
      2 volume := by
    refine eLpNorm_mono_ae_real (Lp.aestronglyMeasurable f) ?_
    filter_upwards [h, Lp.coeFn_add (c₁ • G₁) (c₂ • G₂), Lp.coeFn_smul c₁ G₁,
      Lp.coeFn_smul c₂ G₂, hG₁, hG₂] with x hx hadd hs1 hs2 hg1 hg2
    rw [hadd, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul,
      hg1, hg2]; exact hx
  have hnorm₁ : ‖G₁‖ = ‖g₁‖ := by
    simp only [Lp.norm_def, eLpNorm_congr_ae hG₁, eLpNorm_norm _ (Lp.aestronglyMeasurable g₁)]
  have hnorm₂ : ‖G₂‖ = ‖g₂‖ := by
    simp only [Lp.norm_def, eLpNorm_congr_ae hG₂, eLpNorm_norm _ (Lp.aestronglyMeasurable g₂)]
  calc ‖f‖ ≤ ‖c₁ • G₁ + c₂ • G₂‖ := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle
    _ ≤ ‖c₁ • G₁‖ + ‖c₂ • G₂‖ := norm_add_le _ _
    _ = c₁ * ‖g₁‖ + c₂ * ‖g₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hc₁, abs_of_nonneg hc₂, hnorm₁, hnorm₂]

private theorem norm_lp_le_of_ae_le {f g : Lp ℂ 2 (volume : Measure ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x : ℝ, ‖f x‖ ≤ c * ‖g x‖) : ‖f‖ ≤ c * ‖g‖ := by
  have hadd := norm_lp_le_add_of_ae_le (f := f) (g₁ := g) (g₂ := 0) hc le_rfl (by
    filter_upwards [h, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx h0; simpa [h0] using hx)
  simpa using hadd

/-! ### $L^2 \to H^4$ Elliptic Regularity, Bootstrap Estimate, and Uniqueness -/

private theorem bessel_le_one_add_abs_add_norm_symbol (a b ξ : ℝ) :
    (1 + ξ ^ 2) ^ 2 ≤ (1 + |a|) + ‖symbol a b (2 * Real.pi * ξ)‖ := by
  have h2pi2 : 2 ≤ (2 * Real.pi) ^ 2 := (by norm_num : (2 : ℝ) ≤ 4 ^ 2).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.two_le_pi]) 2)
  have h2pi4 : 1 ≤ (2 * Real.pi) ^ 4 := (by norm_num : (1 : ℝ) ≤ 4 ^ 4).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.two_le_pi]) 4)
  have hx2 : 2 * ξ ^ 2 ≤ (2 * Real.pi * ξ) ^ 2 := by
    calc 2 * ξ ^ 2 ≤ (2 * Real.pi) ^ 2 * ξ ^ 2 := mul_le_mul_of_nonneg_right h2pi2 (sq_nonneg ξ)
      _ = (2 * Real.pi * ξ) ^ 2 := by ring
  have hx4 : ξ ^ 4 ≤ (2 * Real.pi * ξ) ^ 4 := by
    calc ξ ^ 4 = 1 * ξ ^ 4 := (one_mul _).symm
      _ ≤ (2 * Real.pi) ^ 4 * ξ ^ 4 := mul_le_mul_of_nonneg_right h2pi4 (by positivity)
      _ = (2 * Real.pi * ξ) ^ 4 := by ring
  have hre : (2 * Real.pi * ξ) ^ 2 + (2 * Real.pi * ξ) ^ 4 - a ≤
      ‖symbol a b (2 * Real.pi * ξ)‖ := by
    rw [← symbol_re a b (2 * Real.pi * ξ)]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  linarith [le_abs_self a, show (1 + ξ ^ 2) ^ 2 = 1 + 2 * ξ ^ 2 + ξ ^ 4 by ring]

/-- Elliptic regularity in Fourier variables: if $w \in L^2(\mathbb{R})$ satisfies
$\lambda_{a,b}(2\pi \xi) w(\xi) = (\mathcal{F} f)(\xi)$ a.e. for $f \in L^2(\mathbb{R})$, then
$\mathcal{F}^{-1} w$ belongs to $H^4(\mathbb{R})$ and solves $L_{a,b} u = f$. -/
theorem exists_h4_of_fourier_mul_eq {a b : ℝ} {f w : Lp ℂ 2 (volume : Measure ℝ)}
    (hw : ∀ᵐ ξ : ℝ, symbol a b (2 * Real.pi * ξ) * w ξ =
      (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ) :
    ∃ u : H^{4}(ℝ), (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) = w ∧
      realLineOp a b u = f := by
  set Ff : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f
  have hdom_mem : MemLp (fun ξ : ℝ ↦ (1 + |a|) * ‖w ξ‖ + ‖Ff ξ‖) 2 volume :=
    ((Lp.memLp w).norm.const_mul (1 + |a|)).add (Lp.memLp Ff).norm
  have hbessel_cont : Continuous (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hv_mem : MemLp (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ) * w ξ) 2 volume := by
    refine hdom_mem.mono' (hbessel_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w)) ?_
    filter_upwards [hw] with ξ hξ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 + ξ ^ 2) ^ 2 * ‖w ξ‖
        ≤ ((1 + |a|) + ‖symbol a b (2 * Real.pi * ξ)‖) * ‖w ξ‖ :=
          mul_le_mul_of_nonneg_right (bessel_le_one_add_abs_add_norm_symbol a b ξ) (norm_nonneg _)
      _ = (1 + |a|) * ‖w ξ‖ + ‖symbol a b (2 * Real.pi * ξ) * w ξ‖ := by rw [add_mul, norm_mul]
      _ = (1 + |a|) * ‖w ξ‖ + ‖Ff ξ‖ := by rw [hξ]
  let hv_lp := hv_mem.toLp (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ) * w ξ)
  let u : H^{4}(ℝ) := BesselPotentialSpace.ofLp 4 (𝓕⁻ hv_lp : Lp ℂ 2 (volume : Measure ℝ))
  have hu_fourier_toLp : (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) = hv_lp := by
    simp [u, FourierTransform.fourier_fourierInv_eq]
  have hv_ae : ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ) * w ξ := hu_fourier_toLp ▸ MemLp.coeFn_toLp hv_mem
  have hu_w : (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) = w := by
    rw [Lp.ext_iff]
    filter_upwards [fourier_realH4ToL2_ae u, hv_ae] with ξ h0 hv
    have hne : (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hv' : (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ =
        (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ) * w ξ := hv
    change (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ = w ξ
    rw [h0, hv', ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hf_eq : (𝓕 (realLineOp a b u) : Lp ℂ 2 (volume : Measure ℝ)) = Ff := by
    rw [Lp.ext_iff]
    filter_upwards [fourier_realLineOp_ae a b u, hw] with ξ hop hwf; rw [hop, hu_w, hwf]
  refine ⟨u, hu_w, ?_⟩
  calc realLineOp a b u
      = (𝓕⁻ (𝓕 (realLineOp a b u) : Lp ℂ 2 (volume : Measure ℝ)) :
          Lp ℂ 2 (volume : Measure ℝ)) := (FourierTransform.fourierInv_fourier_eq _).symm
    _ = (𝓕⁻ Ff : Lp ℂ 2 (volume : Measure ℝ)) := by rw [hf_eq]
    _ = f := FourierTransform.fourierInv_fourier_eq f

private theorem fourierMultiplierCLM_smul_apply {g : ℝ → ℂ} (hg : g.HasTemperateGrowth)
    (c : ℂ) (f : 𝓢'(ℝ, ℂ)) :
    c • TemperedDistribution.fourierMultiplierCLM ℂ g f =
      TemperedDistribution.fourierMultiplierCLM ℂ (c • g) f := by
  rw [TemperedDistribution.fourierMultiplierCLM_smul hg, smul_apply]

private theorem fourierMultiplierCLM_add_apply {g₁ g₂ : ℝ → ℂ}
    (hg₁ : g₁.HasTemperateGrowth) (hg₂ : g₂.HasTemperateGrowth) (f : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ g₁ f +
      TemperedDistribution.fourierMultiplierCLM ℂ g₂ f =
      TemperedDistribution.fourierMultiplierCLM ℂ (g₁ + g₂) f := by
  rw [← add_apply, TemperedDistribution.fourierMultiplierCLM_add hg₁ hg₂]

private theorem fourierMultiplierCLM_sub_apply {g₁ g₂ : ℝ → ℂ}
    (hg₁ : g₁.HasTemperateGrowth) (hg₂ : g₂.HasTemperateGrowth) (f : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ g₁ f -
      TemperedDistribution.fourierMultiplierCLM ℂ g₂ f =
      TemperedDistribution.fourierMultiplierCLM ℂ (g₁ - g₂) f := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (TemperedDistribution.fourierMultiplierCLM ℂ g₂ f),
    fourierMultiplierCLM_smul_apply hg₂, fourierMultiplierCLM_add_apply hg₁ (by fun_prop)]
  congr 2; ext ξ; simp [sub_eq_add_neg]

private theorem lineDeriv_one_eq_fourierMultiplier (f : 𝓢'(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} f = TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ)) f := by
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_smul_apply (by fun_prop)]
  congr 2; ext ξ; simp [mul_comm]

private theorem laplacian_eq_fourierMultiplier_real (f : 𝓢'(ℝ, ℂ)) :
    Δ f = TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 2) f := by
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    ← Complex.coe_smul, fourierMultiplierCLM_smul_apply (by fun_prop)]
  congr 2; ext ξ
  have hnorm : ‖ξ‖ ^ 2 = ξ ^ 2 := Real.norm_eq_abs ξ ▸ sq_abs ξ
  rw [Pi.smul_apply, hnorm, smul_eq_mul]; push_cast
  calc -(2 * (Real.pi : ℂ)) ^ 2 * (ξ : ℂ) ^ 2
      = (2 * (Real.pi : ℂ)) ^ 2 * (ξ : ℂ) ^ 2 * (-1) := by ring
    _ = (2 * (Real.pi : ℂ)) ^ 2 * (ξ : ℂ) ^ 2 * Complex.I ^ 2 := by rw [Complex.I_sq]
    _ = (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 := by ring

/-- Distributional $L^2 \to H^4$ regularity: every $u_0 \in L^2(\mathbb{R})$ solving
$-\Delta u_0 + \Delta(\Delta u_0) - b \partial_1 u_0 - a u_0 = f$ in $\mathcal{S}'(\mathbb{R},
\mathbb{C})$ for $f \in L^2(\mathbb{R})$ belongs to $H^4(\mathbb{R})$. -/
theorem exists_h4_of_l2_distr_solution {a b : ℝ} {u₀ f : Lp ℂ 2 (volume : Measure ℝ)}
    (hsol : -Δ (u₀ : 𝓢'(ℝ, ℂ)) + Δ (Δ (u₀ : 𝓢'(ℝ, ℂ))) -
      (b : ℂ) • ∂_{(1 : ℝ)} (u₀ : 𝓢'(ℝ, ℂ)) - (a : ℂ) • (u₀ : 𝓢'(ℝ, ℂ)) = (f : 𝓢'(ℝ, ℂ))) :
    ∃ u : H^{4}(ℝ), realH4ToL2 u = u₀ ∧ realLineOp a b u = f := by
  have hmult : -Δ (u₀ : 𝓢'(ℝ, ℂ)) + Δ (Δ (u₀ : 𝓢'(ℝ, ℂ))) -
      (b : ℂ) • ∂_{(1 : ℝ)} (u₀ : 𝓢'(ℝ, ℂ)) - (a : ℂ) • (u₀ : 𝓢'(ℝ, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (realLineSymbol a b) (u₀ : 𝓢'(ℝ, ℂ)) := by
    have ha_id : (a : ℂ) • (u₀ : 𝓢'(ℝ, ℂ)) =
        TemperedDistribution.fourierMultiplierCLM ℂ (fun _ : ℝ ↦ (a : ℂ)) (u₀ : 𝓢'(ℝ, ℂ)) := by
      simp
    rw [ha_id, lineDeriv_one_eq_fourierMultiplier,
      laplacian_eq_fourierMultiplier_real (Δ (u₀ : 𝓢'(ℝ, ℂ))),
      laplacian_eq_fourierMultiplier_real (u₀ : 𝓢'(ℝ, ℂ)),
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (by fun_prop) (by fun_prop),
      ← neg_one_smul ℂ (TemperedDistribution.fourierMultiplierCLM ℂ
        (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 2) (u₀ : 𝓢'(ℝ, ℂ))),
      fourierMultiplierCLM_smul_apply (by fun_prop),
      fourierMultiplierCLM_smul_apply (by fun_prop),
      fourierMultiplierCLM_add_apply (by fun_prop) (by fun_prop),
      fourierMultiplierCLM_sub_apply (by fun_prop) (by fun_prop),
      fourierMultiplierCLM_sub_apply (by fun_prop) (by fun_prop)]
    congr 2; ext ξ
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      realLineSymbol_def, symbol_def, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
    calc -1 * (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 +
          (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 *
            (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 -
          (b : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) - (a : ℂ)
        = -(Complex.I ^ 2) * (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 +
            (Complex.I ^ 2) ^ 2 * (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 4 - (a : ℂ) -
            (b : ℂ) * (2 * (Real.pi : ℂ) * (ξ : ℂ)) * Complex.I := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  set Fu₀ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 u₀
  set Ff : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f
  have hfour : TemperedDistribution.smulLeftCLM ℂ (realLineSymbol a b) (Fu₀ : 𝓢'(ℝ, ℂ)) =
      (Ff : 𝓢'(ℝ, ℂ)) := by
    simpa [Fu₀, Ff, TemperedDistribution.fourierMultiplierCLM_apply,
      MeasureTheory.Lp.fourier_toTemperedDistribution_eq] using
      congrArg (fun d : 𝓢'(ℝ, ℂ) ↦ 𝓕 d) (hmult.symm.trans hsol)
  have hloc : LocallyIntegrable (fun ξ : ℝ ↦ realLineSymbol a b ξ • Fu₀ ξ) volume := fun ξ₀ ↦ by
    have hcont := (hasTemperateGrowth_realLineSymbol a b).1.continuous
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds ξ₀
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨K, hK_nhds, (ContinuousLinearMap.mul ℂ ℂ).integrable_of_bilin_of_bdd_left M
      hcont.aestronglyMeasurable.restrict
      (by filter_upwards [ae_restrict_mem hK_comp.measurableSet] with ξ hξ; exact hM ξ hξ)
      ((Lp.memLp Fu₀).locallyIntegrable (by norm_num) |>.integrableOn_isCompact hK_comp)⟩
  have hae : (Ff : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦ realLineSymbol a b ξ • Fu₀ ξ :=
    MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq Ff hloc fun φ ↦ by
      rw [← hfour, MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply
        (hasTemperateGrowth_realLineSymbol a b)]
  obtain ⟨u, hu_w, hu_op⟩ := exists_h4_of_fourier_mul_eq (a := a) (b := b) (f := f) (w := Fu₀)
    (by filter_upwards [hae] with ξ hξ; simpa [Ff, realLineSymbol_def, smul_eq_mul] using hξ.symm)
  refine ⟨u, ?_, hu_op⟩
  calc realH4ToL2 u
      = (𝓕⁻ (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) :
          Lp ℂ 2 (volume : Measure ℝ)) := (FourierTransform.fourierInv_fourier_eq _).symm
    _ = (𝓕⁻ Fu₀ : Lp ℂ 2 (volume : Measure ℝ)) := by rw [hu_w]
    _ = u₀ := FourierTransform.fourierInv_fourier_eq u₀

/-- Elliptic graph-norm bound $\|u\|_{H^4(\mathbb{R})} \le (1 + |a|)\|u\|_{L^2(\mathbb{R})} +
\|L_{a,b} u\|_{L^2(\mathbb{R})}$. -/
theorem norm_h4_le_norm_l2_add_norm_realLineOp (a b : ℝ) (u : H^{4}(ℝ)) :
    ‖u‖ ≤ (1 + |a|) * ‖realH4ToL2 u‖ + ‖realLineOp a b u‖ := by
  rw [← BesselPotentialSpace.norm_fourier_toLp_eq u,
    ← MeasureTheory.Lp.norm_fourier_eq (realH4ToL2 u),
    ← MeasureTheory.Lp.norm_fourier_eq (realLineOp a b u)]
  have h1 := norm_lp_le_add_of_ae_le
    (f := (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)))
    (g₁ := (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)))
    (g₂ := (𝓕 (realLineOp a b u) : Lp ℂ 2 (volume : Measure ℝ)))
    (c₁ := 1 + |a|) (c₂ := 1) (by positivity) zero_le_one (by
      filter_upwards [fourier_toLp_eq_bessel_mul_fourier_realH4ToL2_ae u,
        fourier_realLineOp_ae a b u] with ξ h0 hop
      rw [h0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
      calc (1 + ξ ^ 2) ^ 2 * ‖(𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖
          ≤ ((1 + |a|) + ‖symbol a b (2 * Real.pi * ξ)‖) *
              ‖(𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ :=
            mul_le_mul_of_nonneg_right (bessel_le_one_add_abs_add_norm_symbol a b ξ) (norm_nonneg _)
        _ = (1 + |a|) * ‖(𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ +
              ‖symbol a b (2 * Real.pi * ξ) *
                (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ := by rw [add_mul, norm_mul]
        _ = _ := by rw [hop])
  linarith

/-- Bootstrap convergence: if $L_{a,b} u_m = f_m \to f = L_{a,b} u$ in $L^2(\mathbb{R})$ and
$u_m \to u$ in $L^2(\mathbb{R})$, then $u_m \to u$ in $H^4(\mathbb{R})$. -/
theorem tendsto_h4_of_tendsto_l2_of_realLineOp {a b : ℝ}
    {u : H^{4}(ℝ)} {u_m : ℕ → H^{4}(ℝ)}
    {f : Lp ℂ 2 (volume : Measure ℝ)} {f_m : ℕ → Lp ℂ 2 (volume : Measure ℝ)}
    (hu : realLineOp a b u = f) (hum : ∀ m : ℕ, realLineOp a b (u_m m) = f_m m)
    (hf : Tendsto f_m atTop (𝓝 f))
    (hul2 : Tendsto (fun m ↦ realH4ToL2 (u_m m)) atTop (𝓝 (realH4ToL2 u))) :
    Tendsto u_m atTop (𝓝 u) ∧
      Tendsto (fun m ↦ realH4PaperNorm (u_m m - u)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun m ↦ ‖u_m m - u‖) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun m ↦ (1 + |a|) * ‖realH4ToL2 (u_m m) - realH4ToL2 u‖ + ‖f_m m - f‖)
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
    · calc ‖u_m m - u‖
          ≤ (1 + |a|) * ‖realH4ToL2 (u_m m - u)‖ + ‖realLineOp a b (u_m m - u)‖ :=
            norm_h4_le_norm_l2_add_norm_realLineOp a b (u_m m - u)
        _ = (1 + |a|) * ‖realH4ToL2 (u_m m) - realH4ToL2 u‖ + ‖f_m m - f‖ := by
            rw [map_sub, map_sub, hum m, hu]
    · have h1 : Tendsto (fun m ↦ (1 + |a|) * ‖realH4ToL2 (u_m m) - realH4ToL2 u‖)
          atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hul2).const_mul (1 + |a|)
      simpa using h1.add (tendsto_iff_norm_sub_tendsto_zero.mp hf)
  have htend : Tendsto u_m atTop (𝓝 u) := tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  exact ⟨htend, tendsto_realH4PaperNorm_sub_iff.mpr htend⟩

/-- Uniqueness of $H^4(\mathbb{R})$ solutions: for all $a \in \mathbb{R}$ and $b \ne 0$, the
operator $L_{a,b} : H^4(\mathbb{R}) \to L^2(\mathbb{R})$ has trivial kernel. -/
theorem realLineOp_injective {a b : ℝ} (hb : b ≠ 0) :
    Function.Injective (realLineOp a b) := by
  intro u₁ u₂ heq
  let w : H^{4}(ℝ) := u₁ - u₂
  have hw_op : realLineOp a b w = 0 := by rw [show w = u₁ - u₂ from rfl, map_sub, heq, sub_self]
  set Fop : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (realLineOp a b w)
  set Fw : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (realH4ToL2 w)
  have hw_fourier : Fop = 0 := by simp [Fop, hw_op]
  have hae_ne : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by rw [ae_iff]; simp
  have hw_zero_ae : (Fw : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [fourier_realLineOp_ae a b w,
      hw_fourier ▸ Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hae_ne] with ξ hop h0 hξ
    change Fw ξ = 0
    exact (mul_eq_zero.mp (hop.symm.trans h0)).resolve_left
      (symbol_ne_zero hb (Or.inr (mul_ne_zero Real.two_pi_pos.ne' hξ)))
  have hfourier_eq : Fw = 0 :=
    Lp.ext_iff.mpr (hw_zero_ae.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm)
  have hl2_eq : realH4ToL2 w = 0 := by
    calc realH4ToL2 w
        = (𝓕⁻ Fw : Lp ℂ 2 (volume : Measure ℝ)) := (FourierTransform.fourierInv_fourier_eq _).symm
      _ = 0 := by rw [hfourier_eq]; simp
  exact sub_eq_zero.mp (realH4ToL2_injective (hl2_eq.trans (map_zero realH4ToL2).symm))

/-! ### Solvability and Convergence in the Sense of Sequences for $a > 0$ -/

/-- Uniform $L^2(\mathbb{R})$ stability bound $\|u\|_{L^2(\mathbb{R})} \le C \|L_{a,b} u\|_{L^2}$
when $a > 0$ and $b \ne 0$. -/
theorem exists_l2_bound_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    ∃ C > 0, ∀ u : H^{4}(ℝ), ‖realH4ToL2 u‖ ≤ C * ‖realLineOp a b u‖ := by
  obtain ⟨C, hC_pos, hC⟩ := norm_inv_symbol_le_of_pos ha hb
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  rw [← MeasureTheory.Lp.norm_fourier_eq (realH4ToL2 u),
    ← MeasureTheory.Lp.norm_fourier_eq (realLineOp a b u)]
  refine norm_lp_le_of_ae_le hC_pos.le ?_
  filter_upwards [fourier_realLineOp_ae a b u] with ξ hop
  have hne : symbol a b (2 * Real.pi * ξ) ≠ 0 := symbol_ne_zero hb (Or.inl ha)
  have hinv_eq : (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ =
      (symbol a b (2 * Real.pi * ξ))⁻¹ *
        (𝓕 (realLineOp a b u) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
    rw [hop, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hinv_eq, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC (2 * Real.pi * ξ)) (norm_nonneg _)

/-- Unique solvability of $L_{a,b} u = f$ in $H^4(\mathbb{R})$ when $a > 0$ and $b \ne 0$. -/
theorem realLine_exists_unique_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃! u : H^{4}(ℝ), realLineOp a b u = f := by
  obtain ⟨C, _, hC⟩ := norm_inv_symbol_le_of_pos ha hb
  set Ff : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f
  have hinv_cont : Continuous (fun ξ : ℝ ↦ (symbol a b (2 * Real.pi * ξ))⁻¹) :=
    Continuous.inv₀ (hasTemperateGrowth_realLineSymbol a b).1.continuous
      (fun ξ ↦ symbol_ne_zero hb (Or.inl ha))
  have hw_mem : MemLp (fun ξ : ℝ ↦ (symbol a b (2 * Real.pi * ξ))⁻¹ * Ff ξ) 2 volume := by
    refine ((Lp.memLp Ff).norm.const_mul C).mono'
      (hinv_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Ff)) ?_
    filter_upwards with ξ
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC (2 * Real.pi * ξ)) (norm_nonneg _)
  let w : Lp ℂ 2 (volume : Measure ℝ) :=
    hw_mem.toLp (fun ξ : ℝ ↦ (symbol a b (2 * Real.pi * ξ))⁻¹ * Ff ξ)
  obtain ⟨u, _, hu⟩ := exists_h4_of_fourier_mul_eq (a := a) (b := b) (f := f) (w := w) (by
    filter_upwards [MemLp.coeFn_toLp hw_mem] with ξ hξ
    rw [hξ, ← mul_assoc, mul_inv_cancel₀ (symbol_ne_zero hb (Or.inl ha)), one_mul])
  exact ⟨u, hu, fun v hv ↦ realLineOp_injective hb (hv.trans hu.symm)⟩

/-- Solvability in the sense of sequences on $\mathbb{R}$ when $a > 0$ and $b \ne 0$: for any
sequence $f_m \to f$ in $L^2(\mathbb{R})$, the unique solutions $u_m, u \in H^4(\mathbb{R})$ of
$L_{a,b} u_m = f_m$ and $L_{a,b} u = f$ satisfy $u_m \to u$ in $H^4(\mathbb{R})$. -/
theorem realLine_tendsto_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    {f : Lp ℂ 2 (volume : Measure ℝ)} {f_m : ℕ → Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Tendsto f_m atTop (𝓝 f)) :
    ∃ u : H^{4}(ℝ), ∃ u_m : ℕ → H^{4}(ℝ),
      (realLineOp a b u = f ∧ ∀ v : H^{4}(ℝ), realLineOp a b v = f → v = u) ∧
      (∀ m : ℕ, realLineOp a b (u_m m) = f_m m ∧
        ∀ v : H^{4}(ℝ), realLineOp a b v = f_m m → v = u_m m) ∧
      Tendsto u_m atTop (𝓝 u) ∧
      Tendsto (fun m ↦ realH4PaperNorm (u_m m - u)) atTop (𝓝 0) := by
  obtain ⟨u, hu, hu_uniq⟩ := realLine_exists_unique_of_pos ha hb f
  have hex_m : ∀ m : ℕ, ∃! v : H^{4}(ℝ), realLineOp a b v = f_m m :=
    fun m ↦ realLine_exists_unique_of_pos ha hb (f_m m)
  choose u_m hum hum_uniq using hex_m
  obtain ⟨C, _, hC⟩ := exists_l2_bound_of_pos ha hb
  have hl2 : Tendsto (fun m ↦ realH4ToL2 (u_m m)) atTop (𝓝 (realH4ToL2 u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun m ↦ C * ‖f_m m - f‖) (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) ?_
    · calc ‖realH4ToL2 (u_m m) - realH4ToL2 u‖
          = ‖realH4ToL2 (u_m m - u)‖ := by rw [← map_sub]
        _ ≤ C * ‖realLineOp a b (u_m m - u)‖ := hC (u_m m - u)
        _ = C * ‖f_m m - f‖ := by rw [map_sub, hum m, hu]
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul C
  obtain ⟨htend, hp⟩ := tendsto_h4_of_tendsto_l2_of_realLineOp hu hum hf hl2
  exact ⟨u, u_m, ⟨hu, hu_uniq⟩, fun m ↦ ⟨hum m, hum_uniq m⟩, htend, hp⟩

end Papers.arxiv_2606_31922
