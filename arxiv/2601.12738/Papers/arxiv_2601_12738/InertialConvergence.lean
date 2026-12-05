module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri,
and Michel Théra, "Monotonicity of Pairs of Operators and Generalized Inertial
Proximal Method", arXiv:2601.12738 (v1), https://arxiv.org/abs/2601.12738.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2601_12738/README.md. -/

public import Papers.arxiv_2601_12738.InertialProximal

/-!
# Asymptotic Regularity, Weak, Strong, and Linear Convergence of GIPPA

This module formalizes the main convergence theorem of Section 4
(`\label{sec4}`, lines 951–1381) of `arXiv:2601.12738v1` for the Generalized Inertial Proximal
Point Algorithm (`GIPPA`) on real inner product and Hilbert spaces:

1. **Asymptotic warped extrapolation and residual regularity**: vanishing warped extrapolation
   discrepancy $\|v(y_n) - v(x_{n+1})\| \to 0$ and scaled graph residuals
   $u_n = \gamma_n^{-1}(v(y_n) - v(x_{n+1})) \to 0$ with $u_n \in F(x_{n+1})$.
2. **Cluster-point optimality and vanishing distance to $\mathrm{zer}(F)$**: every sequential weak
   cluster point of $(x_n)$ belongs to $\mathrm{zer}(F)$ when $F$ has a strongly-weakly closed
   graph, and $\mathrm{dist}(x_n, \mathrm{zer}(F)) \to 0$ when $F^{-1}$ is $R$-continuous at $0$.
3. **Opial weak convergence**: when $F$ has a strongly-weakly closed graph and $v$ is bijective on a
   real Hilbert space, $(x_n)$ converges weakly to a unique solution in $\mathrm{zer}(F)$.
4. **Global strong and $R$-linear convergence**: under `IsStronglyMonotoneWarpedKernel β F v γ`,
   $(x_n)$ converges strongly to the unique solution $x^* \in \mathrm{zer}(F)$; moreover, both the
   explicit one-step small-inertia contraction bounds (for $\|v(x_{n+1}) - v(x^*)\|$ and, when
   $v^{-1}$ is $\ell$-Lipschitz, for $\|x_{n+1} - x^*\|$) and unconditional $R$-linear convergence
   of $(v(x_n))$ and (when $v$ is bijective) $(x_n)$ across the entire inertial interval
   $\bar{\alpha} \in [0, 1/3)$ hold.

## Main declarations

All declarations in this module live in namespace `Papers.arxiv_2601_12738`:

- `gippa_tendsto_norm_extrap_sub_zero`
- `gippa_tendsto_residual_zero`
- `gippa_weakSeqClusterPt_mem_zeroSet`
- `gippa_tendsto_infDist_zeroSet_zero`
- `gippa_weak_convergence`
- `gippa_strong_convergence`
- `gippa_linear_convergence_map`
- `gippa_explicit_rate_map_of_small_alpha`
- `gippa_explicit_rate_of_small_alpha`
- `gippa_linear_convergence`

## Source correspondence

Anchored to `LMT_2026.tex` (`arXiv:2601.12738v1`, Section 4
`\label{sec4}`, lines 951–1381):
- Asymptotic regularity (`\label{t:warped}`, lines 965–966 and 1001–1065):
  `gippa_tendsto_norm_extrap_sub_zero`, `gippa_tendsto_residual_zero`.
- Weak cluster optimality and solution-set distance (`\label{t:warped_b}`, lines 968–972 and
  1075–1095): `gippa_weakSeqClusterPt_mem_zeroSet`, `gippa_tendsto_infDist_zeroSet_zero`.
- Opial weak convergence (`\label{t:warped_weakcvg}`, lines 976–978 and 1097–1200):
  `gippa_weak_convergence`.
- Strong and linear convergence (`\label{t:warped_strongcvg}`, lines 980–991 and 1203–1380):
  `gippa_strong_convergence`, `gippa_linear_convergence_map`,
  `gippa_explicit_rate_map_of_small_alpha`, `gippa_explicit_rate_of_small_alpha`,
  `gippa_linear_convergence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12738

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

section ConvergenceAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma le_of_ciInf_γ {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (n : ℕ) :
    (⨅ k, γ k) ≤ γ n :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (hγ k).le⟩ n

private lemma tendsto_toWeakSpace_clm (L : H →L[ℝ] H) {z : ℕ → H} {z₀ : H}
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ H (z n)) atTop (𝓝 (toWeakSpace ℝ H z₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (L (z n))) atTop (𝓝 (toWeakSpace ℝ H (L z₀))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hz ⊢
  intro f
  exact hz (f.comp L)

/-- Asymptotic warped extrapolation regularity of `GIPPA`: under `IsMonotoneWarpedKernel F v γ`,
nonempty $\mathrm{zer}(F)$, and nondecreasing $\alpha_n \in [0, \bar{\alpha}]$ with
$\bar{\alpha} \in [0, 1/3)$, one has $\|v(y_n) - v(x_{n+1})\| \to 0$ as $n \to \infty$. -/
theorem gippa_tendsto_norm_extrap_sub_zero {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ}
    {αBar : ℝ} {x₀ x₁ : H} (hK : IsMonotoneWarpedKernel F v γ) (hS : (zeroSet F).Nonempty)
    (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) :
    Tendsto (fun n ↦ ‖v (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) -
      v (gippaSeq F v γ α x₀ x₁ (n + 1))‖) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hS
  let x := gippaSeq F v γ α x₀ x₁
  let y := gippaExtrap x α
  let a : ℕ → ℝ := fun n ↦ ‖v (x n) - v xStar‖ ^ 2
  let d : ℕ → ℝ := fun n ↦ ‖v (x (n + 1)) - v (x n)‖ ^ 2
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    (gippa_isBounded_norm_sub_sq (x₀ := x₀) (x₁ := x₁) hK hxStar hα_mono hαBar hα_mem)
  have ha_le : ∀ n, a n ≤ B := fun n ↦ by
    have h := hB (a n) (mem_range_self n)
    rwa [Real.norm_of_nonneg (sq_nonneg _)] at h
  have hB_nn : 0 ≤ B := (sq_nonneg _).trans (ha_le 0)
  have hd_sum : Summable d := gippa_summable_norm_sub_sq hK hxStar hα_mono hαBar hα_mem
  have hr_step : ∀ m : ℕ, ‖v (y (m + 1)) - v (x (m + 2))‖ ^ 2 ≤
      (a (m + 1) - a (m + 2)) + (α (m + 1) * a (m + 1) - α m * a m) + 2 * d m := by
    intro m
    have hdesc := gippa_norm_sub_sq_le_extrap_sub (α := α) (x₀ := x₀) (x₁ := x₁) hK hxStar
      (n := m + 1) (Nat.succ_pos m)
    have hexp := gippa_norm_extrap_sub_sq_eq v x α xStar (n := m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at hexp
    have hmono_a : α m * a m ≤ α (m + 1) * a m :=
      mul_le_mul_of_nonneg_right (hα_mono (Nat.le_succ m)) (sq_nonneg _)
    have hα_d : α (m + 1) * (1 + α (m + 1)) * d m ≤ 2 * d m := by
      have hα1 : α (m + 1) ≤ 1 := by linarith [(hα_mem (m + 1)).2, hαBar.2]
      have hprod : α (m + 1) * (1 + α (m + 1)) ≤ 2 := by nlinarith [(hα_mem (m + 1)).1]
      exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
    dsimp only [a, d, x, y] at *
    linarith
  have hr_sum_shift : Summable (fun m ↦ ‖v (y (m + 1)) - v (x (m + 2))‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (c := a 1 + αBar * B + 2 * ∑' m, d m) fun N ↦ ?_
    calc ∑ m ∈ Finset.range N, ‖v (y (m + 1)) - v (x (m + 2))‖ ^ 2
        ≤ ∑ m ∈ Finset.range N,
            ((a (m + 1) - a (m + 2)) + (α (m + 1) * a (m + 1) - α m * a m) + 2 * d m) :=
          Finset.sum_le_sum fun m _ ↦ hr_step m
      _ = ∑ m ∈ Finset.range N, (a (m + 1) - a (m + 2)) +
            ∑ m ∈ Finset.range N, (α (m + 1) * a (m + 1) - α m * a m) +
            2 * ∑ m ∈ Finset.range N, d m := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = (a 1 - a (N + 1)) + (α N * a N - α 0 * a 0) + 2 * ∑ m ∈ Finset.range N, d m := by
          rw [Finset.sum_range_sub' (fun m ↦ a (m + 1)) N,
            Finset.sum_range_sub (fun m ↦ α m * a m) N]
      _ ≤ a 1 + αBar * B + 2 * ∑' m, d m := by
          have hαN : α N * a N ≤ αBar * B :=
            mul_le_mul (hα_mem N).2 (ha_le N) (sq_nonneg _) hαBar.1
          have hα0 : 0 ≤ α 0 * a 0 := mul_nonneg (hα_mem 0).1 (sq_nonneg _)
          have hdN : ∑ m ∈ Finset.range N, d m ≤ ∑' m, d m :=
            hd_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
          linarith [sq_nonneg (‖v (x (N + 1)) - v xStar‖), hB_nn]
  have hr_sum : Summable (fun n ↦ ‖v (y n) - v (x (n + 1))‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hr_sum_shift
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hr_sum.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Scaled graph residual convergence of `GIPPA`: under `IsMonotoneWarpedKernel F v γ`, nonempty
$\mathrm{zer}(F)$, nondecreasing $\alpha_n \in [0, \bar{\alpha}]$ with
$\bar{\alpha} \in [0, 1/3)$, and $\inf_n \gamma_n > 0$, the residual
$u_n = \gamma_n^{-1} (v(y_n) - v(x_{n+1}))$ satisfies $u_n \to 0$ and $u_n \in F(x_{n+1})$ for all
$n \ge 1$. -/
theorem gippa_tendsto_residual_zero {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ} {αBar : ℝ}
    {x₀ x₁ : H} (hK : IsMonotoneWarpedKernel F v γ) (hS : (zeroSet F).Nonempty)
    (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) (hγ_inf : 0 < ⨅ n, γ n) :
    Tendsto (fun n ↦ (γ n)⁻¹ • (v (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) -
        v (gippaSeq F v γ α x₀ x₁ (n + 1)))) atTop (𝓝 0) ∧
      ∀ n ≥ 1, (γ n)⁻¹ • (v (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) -
        v (gippaSeq F v γ α x₀ x₁ (n + 1))) ∈ F (gippaSeq F v γ α x₀ x₁ (n + 1)) := by
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
    fun n hn ↦ gippa_residual_mem α x₀ x₁ hK hn⟩
  have hlim := gippa_tendsto_norm_extrap_sub_zero (x₀ := x₀) (x₁ := x₁) hK hS hα_mono hαBar hα_mem
  have hub : Tendsto (fun n ↦ (⨅ k, γ k)⁻¹ *
      ‖v (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) - v (gippaSeq F v γ α x₀ x₁ (n + 1))‖)
      atTop (𝓝 0) := by
    simpa using hlim.const_mul (⨅ k, γ k)⁻¹
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hub
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hK.1 n).le)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hγ_inf (le_of_ciInf_γ hK.1 n)) (norm_nonneg _)

/-- Weak cluster-point optimality for `GIPPA`: if $F$ has a strongly-weakly closed graph,
`IsMonotoneWarpedKernel F v γ` holds, $\mathrm{zer}(F)$ is nonempty, $\alpha$ is nondecreasing in
$[0, \bar{\alpha}]$ with $\bar{\alpha} \in [0, 1/3)$, and $\inf_n \gamma_n > 0$, then every
sequential weak cluster point of $(x_n)$ belongs to $\mathrm{zer}(F)$. -/
theorem gippa_weakSeqClusterPt_mem_zeroSet {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ}
    {αBar : ℝ} {x₀ x₁ : H} (hK : IsMonotoneWarpedKernel F v γ) (hS : (zeroSet F).Nonempty)
    (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) (hγ_inf : 0 < ⨅ n, γ n)
    (hF : HasStronglyWeaklyClosedGraph F) {xStar : H}
    (hx : IsWeakSeqClusterPt (gippaSeq F v γ α x₀ x₁) xStar) :
    xStar ∈ zeroSet F := by
  obtain ⟨φ, hφ, hweak⟩ := isWeakSeqClusterPt_iff.mp hx
  obtain ⟨hu_lim, hu_mem⟩ :=
    gippa_tendsto_residual_zero (x₀ := x₀) (x₁ := x₁) hK hS hα_mono hαBar hα_mem hγ_inf
  let x := gippaSeq F v γ α x₀ x₁
  let u : ℕ → H := fun n ↦ (γ n)⁻¹ • (v (gippaExtrap x α n) - v (x (n + 1)))
  let ψ : ℕ → ℕ := fun m ↦ φ (m + 2) - 1
  have hφ_ge : ∀ m, m + 2 ≤ φ (m + 2) := fun m ↦ hφ.id_le (m + 2)
  have hψ_mono : StrictMono ψ := fun m₁ m₂ hm ↦ by
    have hlt : φ (m₁ + 2) < φ (m₂ + 2) := hφ (by omega)
    have hge1 := hφ_ge m₁
    dsimp only [ψ]
    omega
  have hψ_mem : ∀ m, u (ψ m) ∈ F (x (φ (m + 2))) := fun m ↦ by
    have hge := hφ_ge m
    have h1 : 1 ≤ ψ m := by dsimp only [ψ]; omega
    have heq : ψ m + 1 = φ (m + 2) := by dsimp only [ψ]; omega
    rw [← heq]
    exact hu_mem (ψ m) h1
  rw [mem_zeroSet_iff]
  exact (hasStronglyWeaklyClosedGraph_iff.mp hF) (fun m ↦ x (φ (m + 2))) (fun m ↦ u (ψ m))
    xStar 0 hψ_mem (hweak.comp (tendsto_add_atTop_nat 2)) (hu_lim.comp hψ_mono.tendsto_atTop)

/-- Vanishing distance to the solution set $\mathrm{zer}(F)$ for `GIPPA`: if $F^{-1}$ is
$R$-continuous at $0$, `IsMonotoneWarpedKernel F v γ` holds, $\mathrm{zer}(F)$ is nonempty,
$\alpha$ is nondecreasing in $[0, \bar{\alpha}]$ with $\bar{\alpha} \in [0, 1/3)$, and
$\inf_n \gamma_n > 0$, then $\mathrm{dist}(x_n, \mathrm{zer}(F)) \to 0$ as $n \to \infty$. -/
theorem gippa_tendsto_infDist_zeroSet_zero {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ}
    {αBar : ℝ} {x₀ x₁ : H} (hK : IsMonotoneWarpedKernel F v γ) (hS : (zeroSet F).Nonempty)
    (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) (hγ_inf : 0 < ⨅ n, γ n)
    (hFinv : IsRContinuousAt (opInv F) 0) :
    Tendsto (fun n ↦ Metric.infDist (gippaSeq F v γ α x₀ x₁ n) (zeroSet F)) atTop (𝓝 0) := by
  have hop0 : opInv F 0 = zeroSet F := by
    ext z
    rw [mem_opInv_iff, mem_zeroSet_iff]
  obtain ⟨hu_lim, hu_mem⟩ :=
    gippa_tendsto_residual_zero (x₀ := x₀) (x₁ := x₁) hK hS hα_mono hαBar hα_mem hγ_inf
  have hev : ∀ᶠ n in atTop, gippaSeq F v γ α x₀ x₁ (n + 1) ∈ opInv F
      ((γ n)⁻¹ • (v (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) -
        v (gippaSeq F v γ α x₀ x₁ (n + 1)))) :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ mem_opInv_iff.mpr (hu_mem n hn)⟩
  have hshift := hFinv.tendsto_infDist_zero_of_mem (hop0.symm ▸ hS) hev hu_lim
  rw [hop0] at hshift
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Weak convergence of `GIPPA` on a real Hilbert space: under `IsMonotoneWarpedKernel F v γ`,
nonempty $\mathrm{zer}(F)$, nondecreasing $\alpha_n \in [0, \bar{\alpha}]$ with
$\bar{\alpha} \in [0, 1/3)$, $\inf_n \gamma_n > 0$, a strongly-weakly closed graph for $F$, and
bijectivity of $v$, the sequence $(x_n)$ converges weakly to a unique solution
$x^* \in \mathrm{zer}(F)$. -/
theorem gippa_weak_convergence [CompleteSpace H] {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ}
    {αBar : ℝ} {x₀ x₁ : H} (hK : IsMonotoneWarpedKernel F v γ) (hS : (zeroSet F).Nonempty)
    (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) (hγ_inf : 0 < ⨅ n, γ n)
    (hF : HasStronglyWeaklyClosedGraph F) (hv : Function.Bijective v) :
    ∃! xStar : H, xStar ∈ zeroSet F ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (gippaSeq F v γ α x₀ x₁ n)) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) := by
  let e : H ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective v
    (LinearMap.ker_eq_bot.mpr hv.1) (LinearMap.range_eq_top.mpr hv.2)
  have he_apply : ∀ z : H, e z = v z := fun _ ↦ rfl
  let x := gippaSeq F v γ α x₀ x₁
  have hlim : ∀ wStar ∈ v '' zeroSet F, ∃ l, Tendsto (fun n ↦ ‖v (x n) - wStar‖) atTop (𝓝 l) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨l, -, hl⟩ := gippa_exists_tendsto_norm_sub hK hz hα_mono hαBar hα_mem
    exact ⟨l, hl⟩
  have hcluster : ∀ wStar : H, IsWeakSeqClusterPt (fun n ↦ v (x n)) wStar →
      wStar ∈ v '' zeroSet F := by
    intro wStar hw
    obtain ⟨φ, hφ, hlim_w⟩ := isWeakSeqClusterPt_iff.mp hw
    have hlim_x : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop
        (𝓝 (toWeakSpace ℝ H (e.symm wStar))) := by
      have hback := tendsto_toWeakSpace_clm e.symm.toContinuousLinearMap hlim_w
      refine hback.congr fun k ↦ ?_
      change toWeakSpace ℝ H (e.symm (e (x (φ k)))) = toWeakSpace ℝ H (x (φ k))
      rw [e.symm_apply_apply]
    have hx_mem : e.symm wStar ∈ zeroSet F :=
      gippa_weakSeqClusterPt_mem_zeroSet hK hS hα_mono hαBar hα_mem hγ_inf hF
        (isWeakSeqClusterPt_iff.mpr ⟨φ, hφ, hlim_x⟩)
    exact ⟨e.symm wStar, hx_mem, by rw [← he_apply, e.apply_symm_apply]⟩
  obtain ⟨wInf, ⟨⟨xStar, hxStar_mem, hwInf_eq⟩, hwInf_lim⟩, -⟩ :=
    opial_weak_convergence (hS.image v) hlim hcluster
  rw [← hwInf_eq] at hwInf_lim
  have hxStar_lim : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    have hback := tendsto_toWeakSpace_clm e.symm.toContinuousLinearMap hwInf_lim
    have htarget : e.symm (v xStar) = xStar := by
      rw [← he_apply, e.symm_apply_apply]
    change Tendsto (fun n ↦ toWeakSpace ℝ H (e.symm (v (x n)))) atTop
      (𝓝 (toWeakSpace ℝ H (e.symm (v xStar)))) at hback
    rw [htarget] at hback
    refine hback.congr fun n ↦ ?_
    rw [← he_apply, e.symm_apply_apply]
  refine ⟨xStar, ⟨hxStar_mem, hxStar_lim⟩, ?_⟩
  rintro z ⟨-, hz_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hz_lim hxStar_lim)

private lemma gippa_strong_inner_bound {β : ℝ} {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ}
    {x₀ x₁ xStar : H} (hSK : IsStronglyMonotoneWarpedKernel β F v γ) (hxStar : xStar ∈ zeroSet F)
    {n : ℕ} (hn : 1 ≤ n) :
    β * γ n * ‖gippaSeq F v γ α x₀ x₁ (n + 1) - xStar‖ ^ 2 ≤
      ⟪v (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) - v (gippaSeq F v γ α x₀ x₁ (n + 1)),
        v (gippaSeq F v γ α x₀ x₁ (n + 1)) - v xStar⟫_ℝ := by
  have hK := hSK.isMonotoneWarpedKernel
  have hu := gippa_residual_mem α x₀ x₁ hK hn
  have hx0 : (0 : H) ∈ F xStar := mem_zeroSet_iff.mp hxStar
  have hle := hSK.2.1.le_inner hu hx0 (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
  rw [sub_zero, real_inner_smul_left] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (hK.1 n).le
  rw [← mul_assoc (γ n) (γ n)⁻¹, mul_inv_cancel₀ (hK.1 n).ne', one_mul] at hmul
  linarith

/-- Strong convergence of `GIPPA` under `IsStronglyMonotoneWarpedKernel β F v γ`: when
$\mathrm{zer}(F)$ is nonempty, $\alpha_n \in [0, \bar{\alpha}]$ is nondecreasing with
$\bar{\alpha} \in [0, 1/3)$, and $\inf_n \gamma_n > 0$, $(x_n)$ converges strongly to the unique
zero $x^* \in \mathrm{zer}(F)$. -/
theorem gippa_strong_convergence {β : ℝ} {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ}
    {αBar : ℝ} {x₀ x₁ : H} (hSK : IsStronglyMonotoneWarpedKernel β F v γ)
    (hS : (zeroSet F).Nonempty) (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) (hγ_inf : 0 < ⨅ n, γ n) :
    ∃! xStar : H, xStar ∈ zeroSet F ∧ Tendsto (gippaSeq F v γ α x₀ x₁) atTop (𝓝 xStar) := by
  have hK := hSK.isMonotoneWarpedKernel
  obtain ⟨xStar, hxStar⟩ := hS
  let x := gippaSeq F v γ α x₀ x₁
  let y := gippaExtrap x α
  obtain ⟨l, -, hl⟩ :=
    gippa_exists_tendsto_norm_sub (x₀ := x₀) (x₁ := x₁) hK hxStar hα_mono hαBar hα_mem
  have hy_lim := gippa_tendsto_norm_extrap_sub_zero (x₀ := x₀) (x₁ := x₁) hK
    ⟨xStar, hxStar⟩ hα_mono hαBar hα_mem
  have hβ_pos : 0 < β := hSK.2.1.pos
  have hβγ_pos : 0 < β * (⨅ k, γ k) := mul_pos hβ_pos hγ_inf
  have hsq_lim : Tendsto (fun n ↦ ‖x (n + 1) - xStar‖ ^ 2) atTop (𝓝 0) := by
    have hprod_lim : Tendsto
        (fun n ↦ (β * (⨅ k, γ k))⁻¹ * (‖v (y n) - v (x (n + 1))‖ * ‖v (x (n + 1)) - v xStar‖))
        atTop (𝓝 0) := by
      have h1 := hy_lim.mul (hl.comp (tendsto_add_atTop_nat 1))
      rw [zero_mul] at h1
      simpa using h1.const_mul (β * (⨅ k, γ k))⁻¹
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hprod_lim
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hγn : ⨅ k, γ k ≤ γ n := le_of_ciInf_γ hK.1 n
    have hlow : β * (⨅ k, γ k) * ‖x (n + 1) - xStar‖ ^ 2 ≤
        β * γ n * ‖x (n + 1) - xStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγn hβ_pos.le) (sq_nonneg _)
    have hcs : β * γ n * ‖x (n + 1) - xStar‖ ^ 2 ≤
        ‖v (y n) - v (x (n + 1))‖ * ‖v (x (n + 1)) - v xStar‖ :=
      (gippa_strong_inner_bound (α := α) (x₀ := x₀) (x₁ := x₁) hSK hxStar hn).trans
        (real_inner_le_norm _ _)
    calc ‖x (n + 1) - xStar‖ ^ 2
        = (β * (⨅ k, γ k))⁻¹ * ((β * (⨅ k, γ k)) * ‖x (n + 1) - xStar‖ ^ 2) := by
          rw [inv_mul_cancel_left₀ hβγ_pos.ne']
      _ ≤ (β * (⨅ k, γ k))⁻¹ * (‖v (y n) - v (x (n + 1))‖ * ‖v (x (n + 1)) - v xStar‖) :=
          mul_le_mul_of_nonneg_left (hlow.trans hcs) (inv_nonneg.mpr hβγ_pos.le)
  have hnorm_lim : Tendsto (fun n ↦ ‖x (n + 1) - xStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hx_shift : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim
  have hx_lim : Tendsto x atTop (𝓝 xStar) := (tendsto_add_atTop_iff_nat 1).mp hx_shift
  refine ⟨xStar, ⟨hxStar, hx_lim⟩, ?_⟩
  rintro z ⟨hz_mem, -⟩
  exact hSK.2.1.subsingleton_zeroSet_of_ofFun hz_mem hxStar

private lemma gippaLyapunov_strong_step_le {β : ℝ} {F : H → Set H} {v : H →L[ℝ] H}
    {γ α : ℕ → ℝ} {αBar L : ℝ} {x₀ x₁ xStar : H}
    (hSK : IsStronglyMonotoneWarpedKernel β F v γ) (hxStar : xStar ∈ zeroSet F)
    (hα_mono : Monotone α) (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar)
    (hγ_inf : 0 < ⨅ n, γ n) (hL_pos : 0 < L)
    (hv_le : ∀ z w : H, ‖v z - v w‖ ^ 2 ≤ L ^ 2 * ‖z - w‖ ^ 2) (m : ℕ) :
    gippaLyapunov v (gippaSeq F v γ α x₀ x₁) α xStar (m + 1) +
        2 * (β * (⨅ k, γ k) / L ^ 2) *
          ‖v (gippaSeq F v γ α x₀ x₁ (m + 2)) - v xStar‖ ^ 2 +
        (1 - 3 * αBar) *
          ‖v (gippaSeq F v γ α x₀ x₁ (m + 1)) - v (gippaSeq F v γ α x₀ x₁ m)‖ ^ 2 ≤
      gippaLyapunov v (gippaSeq F v γ α x₀ x₁) α xStar m := by
  have hK := hSK.isMonotoneWarpedKernel
  let x := gippaSeq F v γ α x₀ x₁
  let y := gippaExtrap x α
  let a : ℕ → ℝ := fun n ↦ ‖v (x n) - v xStar‖ ^ 2
  let d : ℕ → ℝ := fun k ↦ ‖v (x (k + 1)) - v (x k)‖ ^ 2
  let μ : ℝ := β * (⨅ k, γ k) / L ^ 2
  have hβ_pos : 0 < β := hSK.2.1.pos
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have hin := gippa_strong_inner_bound (α := α) (x₀ := x₀) (x₁ := x₁) hSK hxStar
    (n := m + 1) (Nat.succ_pos m)
  have hγm : ⨅ k, γ k ≤ γ (m + 1) := le_of_ciInf_γ hK.1 (m + 1)
  have hμ_le : μ * a (m + 2) ≤ β * γ (m + 1) * ‖x (m + 2) - xStar‖ ^ 2 := by
    have h1 : μ * a (m + 2) ≤ β * (⨅ k, γ k) * ‖x (m + 2) - xStar‖ ^ 2 := by
      dsimp only [μ, a, x]
      rw [div_mul_eq_mul_div, div_le_iff₀ hL2_pos]
      have hmul := mul_le_mul_of_nonneg_left (hv_le (x (m + 2)) xStar)
        (mul_nonneg hβ_pos.le hγ_inf.le)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hγm hβ_pos.le) (sq_nonneg _))
  have hsplit : v (y (m + 1)) - v xStar =
      (v (y (m + 1)) - v (x (m + 2))) + (v (x (m + 2)) - v xStar) := by abel
  have hpol : a (m + 2) + 2 * μ * a (m + 2) + ‖v (y (m + 1)) - v (x (m + 2))‖ ^ 2 ≤
      ‖v (y (m + 1)) - v xStar‖ ^ 2 := by
    have hexp : ‖v (y (m + 1)) - v xStar‖ ^ 2 =
        ‖v (y (m + 1)) - v (x (m + 2))‖ ^ 2 +
          2 * ⟪v (y (m + 1)) - v (x (m + 2)), v (x (m + 2)) - v xStar⟫_ℝ + a (m + 2) := by
      rw [hsplit, norm_add_sq_real]
    linarith [hμ_le.trans hin]
  have h8a := gippa_norm_extrap_sub_sq_eq v x α xStar (n := m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel] at h8a
  have h8b := gippa_norm_sub_extrap_sq_ge v x (n := m + 1) (Nat.succ_pos m) (hα_mem (m + 1)).1
  simp only [Nat.add_sub_cancel] at h8b
  have hmono_a : 0 ≤ (α (m + 1) - α m) * a m :=
    mul_nonneg (sub_nonneg.mpr (hα_mono (Nat.le_succ m))) (sq_nonneg _)
  have hmono_d : 0 ≤ (α (m + 1) - α m) * d m :=
    mul_nonneg (sub_nonneg.mpr (hα_mono (Nat.le_succ m))) (sq_nonneg _)
  have hαB_d : (1 - 3 * αBar) * d m ≤ (1 - 3 * α (m + 1)) * d m :=
    mul_le_mul_of_nonneg_right (by linarith [(hα_mem (m + 1)).2]) (sq_nonneg _)
  rw [gippaLyapunov_def, gippaLyapunov_def]
  dsimp only [μ, a, d, x, y] at *
  linarith

/-- Unconditional $R$-linear convergence of $(v(x_n))_{n \in \mathbb{N}}$ to $v(x^*)$ for `GIPPA`
under `IsStronglyMonotoneWarpedKernel β F v γ`, $\inf_n \gamma_n > 0$, and nondecreasing
$\alpha_n \in [0, \bar{\alpha}]$ across the full inertial range $\bar{\alpha} \in [0, 1/3)$. -/
theorem gippa_linear_convergence_map {β : ℝ} {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ}
    {αBar : ℝ} {x₀ x₁ xStar : H} (hSK : IsStronglyMonotoneWarpedKernel β F v γ)
    (hxStar : xStar ∈ zeroSet F) (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) (hγ_inf : 0 < ⨅ n, γ n) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ n,
      ‖v (gippaSeq F v γ α x₀ x₁ n) - v xStar‖ ≤ C * ρ ^ n := by
  let x := gippaSeq F v γ α x₀ x₁
  let a : ℕ → ℝ := fun n ↦ ‖v (x n) - v xStar‖ ^ 2
  let d : ℕ → ℝ := fun m ↦ ‖v (x (m + 1)) - v (x m)‖ ^ 2
  let E : ℕ → ℝ := gippaLyapunov v x α xStar
  let L : ℝ := max ‖v‖ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let μ : ℝ := β * (⨅ k, γ k) / L ^ 2
  have hμ_pos : 0 < μ := div_pos (mul_pos hSK.2.1.pos hγ_inf) (sq_pos_of_pos hL_pos)
  have h13 : 0 < 1 - 3 * αBar := by linarith [hαBar.2]
  have h12 : 0 < 1 - 2 * αBar := by linarith [hαBar.2]
  have hv_le : ∀ z w : H, ‖v z - v w‖ ^ 2 ≤ L ^ 2 * ‖z - w‖ ^ 2 := fun z w ↦ by
    have h1 : ‖v z - v w‖ ≤ L * ‖z - w‖ := calc
      ‖v z - v w‖ = ‖v (z - w)‖ := by rw [map_sub]
      _ ≤ ‖v‖ * ‖z - w‖ := v.le_opNorm (z - w)
      _ ≤ L * ‖z - w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at hsq
  have hstrong_step : ∀ m : ℕ, E (m + 1) + 2 * μ * a (m + 2) + (1 - 3 * αBar) * d m ≤ E m :=
    gippaLyapunov_strong_step_le hSK hxStar hα_mono hα_mem hγ_inf hL_pos hv_le
  have hE_nn : ∀ m, 0 ≤ E m := fun m ↦ by
    have hlow := gippaLyapunov_lower_le v x hα_mem xStar m
    have ha_nn : 0 ≤ (1 - 2 * αBar) * a (m + 1) := mul_nonneg h12.le (sq_nonneg _)
    have hd_nn : 0 ≤ (1 - 3 * αBar) * d m := mul_nonneg h13.le (sq_nonneg _)
    linarith
  have hE_anti : ∀ m, E (m + 1) ≤ E m := fun m ↦ by
    have h := hstrong_step m
    have h1 : 0 ≤ 2 * μ * a (m + 2) := mul_nonneg (by positivity) (sq_nonneg _)
    have h2 : 0 ≤ (1 - 3 * αBar) * d m := mul_nonneg h13.le (sq_nonneg _)
    linarith
  let M : ℝ := max (2 * μ)⁻¹ (1 - 3 * αBar)⁻¹
  have hM_pos : 0 < M := lt_of_lt_of_le (inv_pos.mpr (by positivity)) (le_max_left _ _)
  let q : ℝ := M / (1 + M)
  have hq_pos : 0 < q := div_pos hM_pos (by linarith)
  have hq_lt : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hE_two : ∀ m, E (m + 2) ≤ q * E m := by
    intro m
    have ha_bd : a (m + 2) ≤ M * (E m - E (m + 1)) := by
      have h1 : a (m + 2) ≤ (2 * μ)⁻¹ * (E m - E (m + 1)) := by
        rw [le_inv_mul_iff₀ (by positivity)]
        have h := hstrong_step m
        have hd_nn : 0 ≤ (1 - 3 * αBar) * d m := mul_nonneg h13.le (sq_nonneg _)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (sub_nonneg.mpr (hE_anti m)))
    have hd_bd : d (m + 1) ≤ M * (E (m + 1) - E (m + 2)) := by
      have h1 : d (m + 1) ≤ (1 - 3 * αBar)⁻¹ * (E (m + 1) - E (m + 2)) := by
        rw [le_inv_mul_iff₀ h13]
        have h := hstrong_step (m + 1)
        have ha_nn : 0 ≤ 2 * μ * a (m + 3) := mul_nonneg (by positivity) (sq_nonneg _)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (sub_nonneg.mpr (hE_anti (m + 1))))
    have hE_up : E (m + 1) ≤ a (m + 2) + d (m + 1) := by
      dsimp only [E]
      rw [gippaLyapunov_def]
      dsimp only [a, d]
      have h1 : 0 ≤ α (m + 1) * ‖v (x (m + 1)) - v xStar‖ ^ 2 :=
        mul_nonneg (hα_mem (m + 1)).1 (sq_nonneg _)
      have h2 : (1 - α (m + 1)) * ‖v (x (m + 2)) - v (x (m + 1))‖ ^ 2 ≤
          ‖v (x (m + 2)) - v (x (m + 1))‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (by linarith [(hα_mem (m + 1)).1])
      linarith
    have hcomb : E (m + 2) ≤ M * (E m - E (m + 2)) := by
      linarith [hE_anti (m + 1), hE_up, ha_bd, hd_bd]
    dsimp only [q]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  let r : ℝ := Real.sqrt q
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr_sq : r ^ 2 = q := Real.sq_sqrt hq_pos.le
  have hr_lt : r < 1 := by nlinarith [hr_pos, hr_sq, hq_lt]
  let ρ : ℝ := Real.sqrt r
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hr_pos
  have hρ_sq : ρ ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hρ_lt : ρ < 1 := by nlinarith [hρ_pos, hρ_sq, hr_lt]
  have hE_geom : ∀ m, E m ≤ (E 0 / q) * r ^ m ∧ E (m + 1) ≤ (E 0 / q) * r ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [pow_zero, mul_one, le_div_iff₀ hq_pos]
        exact mul_le_of_le_one_right (hE_nn 0) hq_lt.le
      · rw [pow_one, div_mul_eq_mul_div, le_div_iff₀ hq_pos]
        have hqr : q ≤ r := by nlinarith [hr_pos, hr_lt, hr_sq]
        calc E 1 * q ≤ E 0 * q := mul_le_mul_of_nonneg_right (hE_anti 0) hq_pos.le
          _ ≤ E 0 * r := mul_le_mul_of_nonneg_left hqr (hE_nn 0)
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      calc E (m + 2) ≤ q * E m := hE_two m
        _ ≤ q * ((E 0 / q) * r ^ m) := mul_le_mul_of_nonneg_left ih.1 hq_pos.le
        _ = (E 0 / q) * (r ^ 2 * r ^ m) := by rw [hr_sq]; ring
        _ = (E 0 / q) * r ^ (m + 2) := by rw [← pow_add, add_comm 2 m]
  let Ksq : ℝ := E 0 / ((1 - 2 * αBar) * q * r)
  have hKsq_nn : 0 ≤ Ksq := div_nonneg (hE_nn 0) (by positivity)
  let C : ℝ := max ‖v x₀ - v xStar‖ (Real.sqrt Ksq)
  refine ⟨C, le_trans (norm_nonneg _) (le_max_left _ _), ρ, ⟨hρ_pos, hρ_lt⟩, fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [pow_zero, mul_one, gippaSeq_zero]
    exact le_max_left _ _
  | succ m =>
    have hlow := gippaLyapunov_lower_le v x hα_mem xStar m
    have hd_nn : 0 ≤ (1 - 3 * αBar) * d m := mul_nonneg h13.le (sq_nonneg _)
    have ha_le_E : (1 - 2 * αBar) * a (m + 1) ≤ E m := by linarith
    have ha_le : a (m + 1) ≤ Ksq * (ρ ^ (m + 1)) ^ 2 := by
      have hpow : (ρ ^ (m + 1)) ^ 2 = r ^ m * r := by
        rw [← pow_mul, mul_comm, pow_mul, hρ_sq, pow_succ]
      rw [hpow]
      dsimp only [Ksq]
      have hdenom : 0 < (1 - 2 * αBar) * q * r := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
      have hEm := (hE_geom m).1
      rw [div_mul_eq_mul_div, le_div_iff₀ hq_pos] at hEm
      calc a (m + 1) * ((1 - 2 * αBar) * q * r)
          = ((1 - 2 * αBar) * a (m + 1)) * q * r := by ring
        _ ≤ E m * q * r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ha_le_E hq_pos.le) hr_pos.le
        _ ≤ (E 0 * r ^ m) * r := mul_le_mul_of_nonneg_right hEm hr_pos.le
        _ = E 0 * (r ^ m * r) := by ring
    have hnorm_le : ‖v (x (m + 1)) - v xStar‖ ≤ Real.sqrt Ksq * ρ ^ (m + 1) := by
      have hsqrt := Real.sqrt_le_sqrt ha_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hKsq_nn,
        Real.sqrt_sq (pow_nonneg hρ_pos.le _)] at hsqrt
    exact hnorm_le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ_pos.le _))

/-- Explicit small-inertia contraction bound for `GIPPA`: under
`IsStronglyMonotoneWarpedKernel β F v γ`, $L$-Lipschitz continuity of $v$ ($L > 0$),
$\inf_n \gamma_n > 0$, $\kappa = (1 + \beta (\inf_k \gamma_k) L^{-2})^{-1}$, and
$\alpha_n \in [0, \bar{\alpha}]$ with $\bar{\alpha} \in [0, 1/3)$ satisfying
$\kappa^2 (1 + 5 \bar{\alpha}) + (1 - \kappa^2) / 2 < 1$ and
$3 \kappa^2 \bar{\alpha} / (\kappa^2 (1 + 5 \bar{\alpha}) + (1 - \kappa^2) / 2) \le
(1 - \kappa^2) / 2$, the rate $\rho = \sqrt{\kappa^2 (1 + 5 \bar{\alpha}) + (1 - \kappa^2) / 2}$
lies in $(0, 1)$ and for all $n \ge 1$,
$\|v(x_{n+1}) - v(x^*)\| \le
\rho^n \sqrt{\|v(x_1) - v(x^*)\|^2 + ((1 - \kappa^2) / 2) \|v(x_0) - v(x^*)\|^2}$. -/
theorem gippa_explicit_rate_map_of_small_alpha {β : ℝ} {F : H → Set H} {v : H →L[ℝ] H}
    {γ α : ℕ → ℝ} {αBar L κ ρ : ℝ} {x₀ x₁ xStar : H}
    (hSK : IsStronglyMonotoneWarpedKernel β F v γ) (hxStar : xStar ∈ zeroSet F)
    (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3)) (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar)
    (hγ_inf : 0 < ⨅ n, γ n) (hL_pos : 0 < L)
    (hv_lip : ∀ x y : H, ‖v x - v y‖ ≤ L * ‖x - y‖)
    (hκ : κ = 1 / (1 + β * (⨅ k, γ k) * L⁻¹ ^ 2))
    (hρ : ρ = Real.sqrt (κ ^ 2 * (1 + 5 * αBar) + (1 - κ ^ 2) / 2))
    (hαBar_lt : κ ^ 2 * (1 + 5 * αBar) + (1 - κ ^ 2) / 2 < 1)
    (hαBar_le :
      3 * κ ^ 2 * αBar / (κ ^ 2 * (1 + 5 * αBar) + (1 - κ ^ 2) / 2) ≤ (1 - κ ^ 2) / 2) :
    ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ n ≥ 1,
      ‖v (gippaSeq F v γ α x₀ x₁ (n + 1)) - v xStar‖ ≤
        ρ ^ n * Real.sqrt (‖v x₁ - v xStar‖ ^ 2 + ((1 - κ ^ 2) / 2) * ‖v x₀ - v xStar‖ ^ 2) := by
  subst hκ hρ
  have hK := hSK.isMonotoneWarpedKernel
  let x := gippaSeq F v γ α x₀ x₁
  let y := gippaExtrap x α
  let a : ℕ → ℝ := fun n ↦ ‖v (x n) - v xStar‖ ^ 2
  let κ₀ : ℝ := 1 / (1 + β * (⨅ k, γ k) * L⁻¹ ^ 2)
  have hβ_pos : 0 < β := hSK.2.1.pos
  have hterm_pos : 0 < β * (⨅ k, γ k) * L⁻¹ ^ 2 :=
    mul_pos (mul_pos hβ_pos hγ_inf) (sq_pos_of_pos (inv_pos.mpr hL_pos))
  have hκ_pos : 0 < κ₀ := div_pos zero_lt_one (by linarith)
  have hκ_lt : κ₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hκ_sq_lt : κ₀ ^ 2 < 1 := by nlinarith [hκ_pos, hκ_lt]
  let αTilde : ℝ := (1 - κ₀ ^ 2) / 2
  have hαTilde_pos : 0 < αTilde := by dsimp only [αTilde]; linarith
  let ρSq : ℝ := κ₀ ^ 2 * (1 + 5 * αBar) + αTilde
  have hρSq_pos : 0 < ρSq := add_pos (mul_pos (sq_pos_of_pos hκ_pos) (by linarith [hαBar.1]))
    hαTilde_pos
  let ρ₀ : ℝ := Real.sqrt ρSq
  have hρ_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hρSq_pos
  have hρ_sq : ρ₀ ^ 2 = ρSq := Real.sq_sqrt hρSq_pos.le
  have hρSq_lt : ρSq < 1 := hαBar_lt
  have hρ_lt : ρ₀ < 1 := by nlinarith [hρ_pos, hρ_sq, hρSq_lt]
  have h3κ_le : 3 * κ₀ ^ 2 * αBar ≤ αTilde * ρSq :=
    (div_le_iff₀ hρSq_pos).mp hαBar_le
  have hstep_rec : ∀ k ≥ 1, a (k + 1) + αTilde * a k ≤ ρ₀ ^ 2 * (a k + αTilde * a (k - 1)) := by
    intro k hk
    have hin := gippa_strong_inner_bound (α := α) (x₀ := x₀) (x₁ := x₁) hSK hxStar hk
    have hdiff : v (y k) - v (x (k + 1)) =
        (v (y k) - v xStar) - (v (x (k + 1)) - v xStar) := by abel
    rw [hdiff, inner_sub_left, real_inner_self_eq_norm_sq] at hin
    have hcs := real_inner_le_norm (v (y k) - v xStar) (v (x (k + 1)) - v xStar)
    have hγk : ⨅ j, γ j ≤ γ k := le_of_ciInf_γ hK.1 k
    have hv_inv : L⁻¹ ^ 2 * a (k + 1) ≤ ‖x (k + 1) - xStar‖ ^ 2 := by
      have hlip : L⁻¹ * ‖v (x (k + 1)) - v xStar‖ ≤ ‖x (k + 1) - xStar‖ :=
        (inv_mul_le_iff₀ hL_pos).mpr (hv_lip (x (k + 1)) xStar)
      have hsq := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hL_pos.le) (norm_nonneg _)) hlip 2
      rwa [mul_pow] at hsq
    have hlow : β * (⨅ j, γ j) * L⁻¹ ^ 2 * a (k + 1) ≤ β * γ k * ‖x (k + 1) - xStar‖ ^ 2 := calc
      β * (⨅ j, γ j) * L⁻¹ ^ 2 * a (k + 1)
          ≤ β * (⨅ j, γ j) * ‖x (k + 1) - xStar‖ ^ 2 := by
            have h := mul_le_mul_of_nonneg_left hv_inv (mul_nonneg hβ_pos.le hγ_inf.le)
            linarith
      _ ≤ β * γ k * ‖x (k + 1) - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγk hβ_pos.le) (sq_nonneg _)
    have hquad : (1 + β * (⨅ j, γ j) * L⁻¹ ^ 2) * ‖v (x (k + 1)) - v xStar‖ ^ 2 ≤
        ‖v (y k) - v xStar‖ * ‖v (x (k + 1)) - v xStar‖ := by
      dsimp only [a] at hlow
      linarith
    have hcontr : ‖v (x (k + 1)) - v xStar‖ ≤ κ₀ * ‖v (y k) - v xStar‖ := by
      dsimp only [κ₀]
      rw [one_div, ← inv_mul_le_iff₀ (inv_pos.mpr (by linarith)), inv_inv]
      rcases eq_or_lt_of_le (norm_nonneg (v (x (k + 1)) - v xStar)) with h0 | hpos
      · rw [← h0, mul_zero]
        exact norm_nonneg _
      · exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hquad) hpos
    have hcontr_sq : a (k + 1) ≤ κ₀ ^ 2 * ‖v (y k) - v xStar‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcontr 2
      rwa [mul_pow] at hsq
    have h8a := gippa_norm_extrap_sub_sq_eq v x α xStar hk
    have hd_le : ‖v (x k) - v (x (k - 1))‖ ^ 2 ≤ 2 * a k + 2 * a (k - 1) := by
      let p : H := v (x k) - v xStar
      let q : H := v (x (k - 1)) - v xStar
      have hsub : v (x k) - v (x (k - 1)) = p - q := by dsimp only [p, q]; abel
      have hnn : 0 ≤ ‖p + q‖ ^ 2 := sq_nonneg _
      rw [hsub, norm_sub_sq_real]
      rw [norm_add_sq_real] at hnn
      dsimp only [a, p, q] at *
      linarith
    have hy_le : ‖v (y k) - v xStar‖ ^ 2 ≤ (1 + 5 * αBar) * a k + 3 * αBar * a (k - 1) := by
      have hα0 : 0 ≤ α k := (hα_mem k).1
      have hαB : α k ≤ αBar := (hα_mem k).2
      have hα1 : α k ≤ 1 := by linarith [hαBar.2]
      have h1 : (1 + α k) * ‖v (x k) - v (x (k - 1))‖ ^ 2 ≤ 4 * a k + 4 * a (k - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hd_le (by linarith : 0 ≤ 1 + α k)
        have h2 : (1 + α k) * (2 * a k + 2 * a (k - 1)) ≤ 2 * (2 * a k + 2 * a (k - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
              (mul_nonneg zero_le_two (sq_nonneg _)))
        linarith
      have h2 : a k - a (k - 1) + (1 + α k) * ‖v (x k) - v (x (k - 1))‖ ^ 2 ≤
          5 * a k + 3 * a (k - 1) := by linarith
      have h3 : α k * (a k - a (k - 1) + (1 + α k) * ‖v (x k) - v (x (k - 1))‖ ^ 2) ≤
          α k * (5 * a k + 3 * a (k - 1)) := mul_le_mul_of_nonneg_left h2 hα0
      have h4 : α k * (5 * a k + 3 * a (k - 1)) ≤ αBar * (5 * a k + 3 * a (k - 1)) :=
        mul_le_mul_of_nonneg_right hαB
          (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (mul_nonneg (by norm_num) (sq_nonneg _)))
      dsimp only [a, y] at *
      linarith
    have ha_step : a (k + 1) ≤ κ₀ ^ 2 * (1 + 5 * αBar) * a k + 3 * κ₀ ^ 2 * αBar * a (k - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hy_le (sq_nonneg κ₀)
      linarith
    have h3_mul : 3 * κ₀ ^ 2 * αBar * a (k - 1) ≤ (αTilde * ρSq) * a (k - 1) :=
      mul_le_mul_of_nonneg_right h3κ_le (sq_nonneg _)
    rw [hρ_sq]
    dsimp only [ρSq] at *
    linarith
  refine ⟨⟨hρ_pos, hρ_lt⟩, fun n hn ↦ ?_⟩
  have hind : a (n + 1) + αTilde * a n ≤ (ρ₀ ^ 2) ^ n * (a 1 + αTilde * a 0) := by
    refine Nat.le_induction ?_ ?_ n hn
    · simpa only [pow_one, Nat.sub_self] using hstep_rec 1 le_rfl
    · intro k hk ih
      calc a (k + 2) + αTilde * a (k + 1)
          ≤ ρ₀ ^ 2 * (a (k + 1) + αTilde * a k) := by
            simpa only [Nat.add_sub_cancel] using hstep_rec (k + 1) (by omega)
        _ ≤ ρ₀ ^ 2 * ((ρ₀ ^ 2) ^ k * (a 1 + αTilde * a 0)) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = (ρ₀ ^ 2) ^ (k + 1) * (a 1 + αTilde * a 0) := by rw [pow_succ']; ring
  have ha_le : a (n + 1) ≤ (ρ₀ ^ n) ^ 2 * (a 1 + αTilde * a 0) := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    have hnn : 0 ≤ αTilde * a n := mul_nonneg hαTilde_pos.le (sq_nonneg _)
    linarith
  have hsqrt := Real.sqrt_le_sqrt ha_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg hρ_pos.le _)] at hsqrt
  simpa only [a, x, gippaSeq_zero, gippaSeq_one] using hsqrt

/-- Explicit small-inertia primal contraction bound for `GIPPA`: when in addition
$\|x - y\| \le \ell \|v(x) - v(y)\|$ ($\ell \ge 0$), for all $n \ge 1$ one has
$\|x_{n+1} - x^*\| \le
\ell \rho^n \sqrt{\|v(x_1) - v(x^*)\|^2 + ((1 - \kappa^2) / 2) \|v(x_0) - v(x^*)\|^2}$. -/
theorem gippa_explicit_rate_of_small_alpha {β : ℝ} {F : H → Set H} {v : H →L[ℝ] H}
    {γ α : ℕ → ℝ} {αBar L ℓ κ ρ : ℝ} {x₀ x₁ xStar : H}
    (hSK : IsStronglyMonotoneWarpedKernel β F v γ) (hxStar : xStar ∈ zeroSet F)
    (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3)) (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar)
    (hγ_inf : 0 < ⨅ n, γ n) (hL_pos : 0 < L)
    (hv_lip : ∀ x y : H, ‖v x - v y‖ ≤ L * ‖x - y‖)
    (hℓ_nn : 0 ≤ ℓ) (hv_inv_lip : ∀ x y : H, ‖x - y‖ ≤ ℓ * ‖v x - v y‖)
    (hκ : κ = 1 / (1 + β * (⨅ k, γ k) * L⁻¹ ^ 2))
    (hρ : ρ = Real.sqrt (κ ^ 2 * (1 + 5 * αBar) + (1 - κ ^ 2) / 2))
    (hαBar_lt : κ ^ 2 * (1 + 5 * αBar) + (1 - κ ^ 2) / 2 < 1)
    (hαBar_le :
      3 * κ ^ 2 * αBar / (κ ^ 2 * (1 + 5 * αBar) + (1 - κ ^ 2) / 2) ≤ (1 - κ ^ 2) / 2) :
    ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ n ≥ 1,
      ‖gippaSeq F v γ α x₀ x₁ (n + 1) - xStar‖ ≤
        ℓ * ρ ^ n *
          Real.sqrt (‖v x₁ - v xStar‖ ^ 2 + ((1 - κ ^ 2) / 2) * ‖v x₀ - v xStar‖ ^ 2) := by
  obtain ⟨hρ_mem, hmap⟩ := gippa_explicit_rate_map_of_small_alpha
    (x₀ := x₀) (x₁ := x₁) hSK hxStar hαBar hα_mem hγ_inf hL_pos hv_lip hκ hρ hαBar_lt hαBar_le
  refine ⟨hρ_mem, fun n hn ↦ ?_⟩
  calc ‖gippaSeq F v γ α x₀ x₁ (n + 1) - xStar‖
      ≤ ℓ * ‖v (gippaSeq F v γ α x₀ x₁ (n + 1)) - v xStar‖ := hv_inv_lip _ _
    _ ≤ ℓ * (ρ ^ n *
          Real.sqrt (‖v x₁ - v xStar‖ ^ 2 + ((1 - κ ^ 2) / 2) * ‖v x₀ - v xStar‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hmap n hn) hℓ_nn
    _ = ℓ * ρ ^ n *
          Real.sqrt (‖v x₁ - v xStar‖ ^ 2 + ((1 - κ ^ 2) / 2) * ‖v x₀ - v xStar‖ ^ 2) := by
        ring

/-- Unconditional $R$-linear convergence of $(x_n)_{n \in \mathbb{N}}$ to $x^*$ on a real Hilbert
space for `GIPPA`: under `IsStronglyMonotoneWarpedKernel β F v γ`, bijectivity of $v$,
$\inf_n \gamma_n > 0$, and nondecreasing $\alpha_n \in [0, \bar{\alpha}]$ across the full inertial
range $\bar{\alpha} \in [0, 1/3)$, the sequence $(x_n)$ converges $R$-linearly to
$x^* \in \mathrm{zer}(F)$. -/
theorem gippa_linear_convergence [CompleteSpace H] {β : ℝ} {F : H → Set H} {v : H →L[ℝ] H}
    {γ α : ℕ → ℝ} {αBar : ℝ} {x₀ x₁ xStar : H}
    (hSK : IsStronglyMonotoneWarpedKernel β F v γ) (hxStar : xStar ∈ zeroSet F)
    (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) (hγ_inf : 0 < ⨅ n, γ n)
    (hv : Function.Bijective v) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ n,
      ‖gippaSeq F v γ α x₀ x₁ n - xStar‖ ≤ C * ρ ^ n := by
  let e : H ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective v
    (LinearMap.ker_eq_bot.mpr hv.1) (LinearMap.range_eq_top.mpr hv.2)
  obtain ⟨Cv, hCv, ρ, hρ, hrate⟩ :=
    gippa_linear_convergence_map (x₀ := x₀) (x₁ := x₁) hSK hxStar hα_mono hαBar hα_mem hγ_inf
  refine ⟨‖e.symm.toContinuousLinearMap‖ * Cv, mul_nonneg (norm_nonneg _) hCv, ρ, hρ, fun n ↦ ?_⟩
  have hsub : gippaSeq F v γ α x₀ x₁ n - xStar =
      e.symm.toContinuousLinearMap (v (gippaSeq F v γ α x₀ x₁ n) - v xStar) := by
    change gippaSeq F v γ α x₀ x₁ n - xStar =
      e.symm (e (gippaSeq F v γ α x₀ x₁ n) - e xStar)
    rw [map_sub, e.symm_apply_apply, e.symm_apply_apply]
  calc ‖gippaSeq F v γ α x₀ x₁ n - xStar‖
      = ‖e.symm.toContinuousLinearMap (v (gippaSeq F v γ α x₀ x₁ n) - v xStar)‖ := by rw [hsub]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖v (gippaSeq F v γ α x₀ x₁ n) - v xStar‖ :=
        e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (Cv * ρ ^ n) :=
        mul_le_mul_of_nonneg_left (hrate n) (norm_nonneg _)
    _ = (‖e.symm.toContinuousLinearMap‖ * Cv) * ρ ^ n := by ring

end ConvergenceAnalysis

end Papers.arxiv_2601_12738
