module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.Approx2DCritical

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Mean-Field and High-Temperature Perturbative 2D Ising Susceptibility Benchmarks

Two-dimensional ($z = 4$) square-lattice mean-field self-consistency equation, zero-field
mean-field magnetic susceptibility, implicit differentiation of local differentiable magnetization
branches, spontaneous symmetry breaking in the ferromagnetic regime $4\beta J > 1$, Implicit
Function Theorem branch existence, and high-temperature perturbative zero-field susceptibility
$\chi^{\mathrm{perturbative}}$ with positivity, joint continuity, and critical divergence as
$\beta \to \beta_c(J)^-$ (`arXiv:2607.16735v1`, `manuscript_v6.0.tex`).

## Main declarations

* `Papers.arxiv_2607_16735.meanFieldSelfConsistent`,
  `Papers.arxiv_2607_16735.meanFieldSelfConsistent_iff`,
  `Papers.arxiv_2607_16735.meanFieldSelfConsistent_zero`,
  `Papers.arxiv_2607_16735.meanFieldSusc2D`,
  `Papers.arxiv_2607_16735.meanFieldSusc2D_def`,
  `Papers.arxiv_2607_16735.meanFieldSusc2D_zero_mag`: square-lattice ($z = 4$) mean-field
  self-consistency equation $m = \tanh(4\beta J m + \beta H)$ and zero-field susceptibility
  $\chi^{\mathrm{MF}}(\beta, J, m)$.
* `Papers.arxiv_2607_16735.deriv_meanFieldSelfConsistent_zero`,
  `Papers.arxiv_2607_16735.exists_pos_meanFieldSelfConsistent_of_one_lt`,
  `Papers.arxiv_2607_16735.exists_differentiableAt_meanFieldBranch`: implicit-derivative formula
  for $\chi^{\mathrm{MF}}$, existence of a positive ferromagnetic solution for $1 < 4\beta J$,
  and local differentiable branch existence via the Inverse Function Theorem.
* `Papers.arxiv_2607_16735.susc2DPerturbative`,
  `Papers.arxiv_2607_16735.susc2DPerturbative_def`,
  `Papers.arxiv_2607_16735.susc2DPerturbative_zero_coupling`,
  `Papers.arxiv_2607_16735.susc2DPerturbative_pos`,
  `Papers.arxiv_2607_16735.continuousOn_susc2DPerturbative`,
  `Papers.arxiv_2607_16735.tendsto_susc2DPerturbative_crit`: high-temperature perturbative
  susceptibility $\chi^{\mathrm{perturbative}}(\beta, J)$, its $J = 0$ ideal-paramagnet reduction,
  positivity, joint continuity on $0 \le \beta J < \beta_c J$, and divergence as
  $\beta \to \beta_c(J)^-$.

## Source correspondence

* `manuscript_v6.0.tex` (`arXiv:2607.16735v1`):
  - Section V (`\label{sec:comparison}`, `lines 396–408`): mean-field susceptibility $\chi^{MF}$
    and self-consistent magnetization $\mathcal{M}^{MF}$ (`lines 397–403`), and high-temperature
    perturbative susceptibility $\chi^{perturbative}$ (`lines 405–408`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open Real Filter MeasureTheory intervalIntegral Set
open scoped Topology

private lemma hasDerivAt_comp (x : ℝ) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun t ↦ f (g t)) (f' * g') x :=
  hf.comp x hg

/-! ### Square-lattice ($z = 4$) mean-field self-consistency and susceptibility -/

/-- Mean-field self-consistency equation $m = \tanh(4 \beta J m + \beta H)$ for the square-lattice
Ising model (coordination number $z = 4$). -/
def meanFieldSelfConsistent (β J H m : ℝ) : Prop :=
  m = Real.tanh (4 * β * J * m + β * H)

@[simp, grind =]
theorem meanFieldSelfConsistent_iff (β J H m : ℝ) :
    meanFieldSelfConsistent β J H m ↔ m = Real.tanh (4 * β * J * m + β * H) := Iff.rfl

/-- Zero magnetization $m = 0$ is always a zero-field mean-field self-consistent solution. -/
theorem meanFieldSelfConsistent_zero (β J : ℝ) : meanFieldSelfConsistent β J 0 0 := by
  rw [meanFieldSelfConsistent_iff]; simp

/-- Spin-flip $\mathbb{Z}_2$ parity of the mean-field self-consistency equation: reversing both
`H` and `m` preserves self-consistency. -/
theorem meanFieldSelfConsistent_neg_iff (β J H m : ℝ) :
    meanFieldSelfConsistent β J (-H) (-m) ↔ meanFieldSelfConsistent β J H m := by
  simp only [meanFieldSelfConsistent_iff]
  rw [show 4 * β * J * -m + β * -H = -(4 * β * J * m + β * H) by ring, Real.tanh_neg, neg_inj]

/-- Mean-field zero-field magnetic susceptibility
$\chi^{\mathrm{MF}}(\beta, J, m) = \beta / (\cosh^2(4\beta J m) - 4\beta J)$ at a self-consistent
zero-field magnetization $m$. -/
noncomputable def meanFieldSusc2D (β J m : ℝ) : ℝ :=
  β / (Real.cosh (4 * β * J * m) ^ 2 - 4 * β * J)

/-- Definitional unfolding of `meanFieldSusc2D`. -/
theorem meanFieldSusc2D_def (β J m : ℝ) :
    meanFieldSusc2D β J m = β / (Real.cosh (4 * β * J * m) ^ 2 - 4 * β * J) := rfl

@[simp, grind =]
theorem meanFieldSusc2D_zero_mag (β J : ℝ) :
    meanFieldSusc2D β J 0 = β / (1 - 4 * β * J) := by
  simp [meanFieldSusc2D_def]

@[simp, grind =]
theorem meanFieldSusc2D_neg_mag (β J m : ℝ) :
    meanFieldSusc2D β J (-m) = meanFieldSusc2D β J m := by
  simp [meanFieldSusc2D_def, mul_neg]

/-- Implicit differentiation of the mean-field self-consistency relation at zero field: if `m` is
differentiable at `0`, satisfies `meanFieldSelfConsistent β J h (m h)` near `0` with `m 0 = M`,
and `Real.cosh (4 * β * J * M) ^ 2 - 4 * β * J ≠ 0`, then
`deriv m 0 = β / (Real.cosh (4 * β * J * M) ^ 2 - 4 * β * J)`. -/
theorem deriv_meanFieldSelfConsistent_zero {β J M : ℝ} {m : ℝ → ℝ}
    (hm_diff : DifferentiableAt ℝ m 0)
    (hm_self : ∀ᶠ h in 𝓝 0, meanFieldSelfConsistent β J h (m h))
    (hm0 : m 0 = M)
    (hden : Real.cosh (4 * β * J * M) ^ 2 - 4 * β * J ≠ 0) :
    deriv m 0 = β / (Real.cosh (4 * β * J * M) ^ 2 - 4 * β * J) := by
  have hd_lhs : HasDerivAt m (deriv m 0) 0 := hm_diff.hasDerivAt
  have hinner : HasDerivAt (fun h ↦ 4 * β * J * m h + β * h)
      (4 * β * J * deriv m 0 + β) 0 :=
    ((hd_lhs.const_mul (4 * β * J)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul β)).congr_deriv (by ring)
  have hd_rhs : HasDerivAt (fun h ↦ Real.tanh (4 * β * J * m h + β * h))
      ((1 / Real.cosh (4 * β * J * M) ^ 2) * (4 * β * J * deriv m 0 + β)) 0 := by
    simpa [hm0] using hasDerivAt_comp (0 : ℝ) hinner (Real.hasDerivAt_tanh _)
  have heq : m =ᶠ[𝓝 0] fun h ↦ Real.tanh (4 * β * J * m h + β * h) := hm_self.mono fun _ hh ↦ hh
  have hd_eq : deriv m 0 = (1 / Real.cosh (4 * β * J * M) ^ 2) * (4 * β * J * deriv m 0 + β) :=
    hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq)
  have hc : Real.cosh (4 * β * J * M) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
  have hmul := congrArg (fun x ↦ Real.cosh (4 * β * J * M) ^ 2 * x) hd_eq
  field_simp [hc] at hmul
  exact eq_div_of_mul_eq hden (by linarith)

/-- Existence of a strictly positive spontaneous mean-field magnetization `m ∈ (0, 1)` solving
`meanFieldSelfConsistent β J 0 m` in the ferromagnetic regime `1 < 4 * β * J`, together with strict
positivity of its susceptibility denominator `Real.cosh (4 * β * J * m) ^ 2 - 4 * β * J`. -/
theorem exists_pos_meanFieldSelfConsistent_of_one_lt {β J : ℝ} (hferro : 1 < 4 * β * J) :
    ∃ m > 0, meanFieldSelfConsistent β J 0 m ∧
      0 < Real.cosh (4 * β * J * m) ^ 2 - 4 * β * J := by
  set a := 4 * β * J
  let g : ℝ → ℝ := fun x ↦ Real.tanh (a * x) - x
  have hg_deriv : HasDerivAt g (a - 1) 0 :=
    ((hasDerivAt_comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul a)
      (Real.hasDerivAt_tanh _)).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp)
  have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ * g x) (𝓝[>] 0) (𝓝 (a - 1)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ hx ↦ ne_of_gt hx)
    exact hs.congr fun x ↦ by simp [g, slope_def_field, div_eq_inv_mul]
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < x⁻¹ * g x :=
    Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) (hslope.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨x₀, hx₀_Ioo, hx₀_pos⟩ := hev.exists
  have hg_x₀ : 0 < g x₀ := by nlinarith [mul_pos hx₀_Ioo.1 hx₀_pos, inv_mul_cancel₀ hx₀_Ioo.1.ne']
  have hg_one : g 1 < 0 := by dsimp [g]; linarith [Real.tanh_lt_one (a * 1)]
  obtain ⟨m, hm_Icc, hm_zero⟩ := intermediate_value_Icc' hx₀_Ioo.2.le
    (by dsimp [g]; fun_prop) ⟨hg_one.le, hg_x₀.le⟩
  have hm_pos : 0 < m := lt_of_lt_of_le hx₀_Ioo.1 hm_Icc.1
  have hm_self : meanFieldSelfConsistent β J 0 m := by
    rw [meanFieldSelfConsistent_iff, mul_zero, add_zero]; dsimp [g, a] at hm_zero; linarith
  refine ⟨m, hm_pos, hm_self, ?_⟩
  set u := a * m
  have hu_pos : 0 < u := mul_pos (by linarith) hm_pos
  have htanh_u : Real.tanh u = m := by
    have h := hm_self; rw [meanFieldSelfConsistent_iff, mul_zero, add_zero] at h; exact h.symm
  have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
  have hch_pos : 0 < Real.cosh u := Real.cosh_pos u
  have ha_eq : a = u * Real.cosh u / Real.sinh u := by
    have h1 : m = u / a := by dsimp [u]; field_simp [(by linarith : a ≠ 0)]
    rw [← htanh_u, Real.tanh_eq_sinh_div_cosh] at h1
    field_simp [(by linarith : a ≠ 0), hch_pos.ne'] at h1
    exact eq_div_of_mul_eq hsh_pos.ne' (by linarith)
  have h2u_lt : 2 * u < Real.sinh (2 * u) := by
    let φ : ℝ → ℝ := fun t ↦ Real.sinh t - t
    have hφ : StrictMonoOn φ (Set.Icc 0 (2 * u)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (2 * u)) (by dsimp [φ]; fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt φ (Real.cosh t - 1) t := (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.sinh_pos_iff.mpr ht.1, Real.cosh_pos t]
    have h0 : φ 0 < φ (2 * u) := hφ (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
    dsimp [φ] at h0; linarith [Real.sinh_zero]
  have hsh2 : Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := by
    rw [two_mul, Real.sinh_add]; ring
  rw [ha_eq, show Real.cosh u ^ 2 - u * Real.cosh u / Real.sinh u =
      Real.cosh u * (Real.sinh u * Real.cosh u - u) / Real.sinh u by field_simp [hsh_pos.ne']]
  exact div_pos (mul_pos hch_pos (by linarith)) hsh_pos

/-- Local Implicit Function Theorem witness for `deriv_meanFieldSelfConsistent_zero`: around any
zero-field self-consistent solution `M` with `Real.cosh (4 * β * J * M) ^ 2 - 4 * β * J ≠ 0`,
there exists a differentiable local magnetization branch `m : ℝ → ℝ` with `m 0 = M` satisfying
`meanFieldSelfConsistent β J h (m h)` for all `h` near `0`. -/
theorem exists_differentiableAt_meanFieldBranch {β J M : ℝ}
    (hM : meanFieldSelfConsistent β J 0 M)
    (hden : Real.cosh (4 * β * J * M) ^ 2 - 4 * β * J ≠ 0) :
    ∃ m : ℝ → ℝ, DifferentiableAt ℝ m 0 ∧ m 0 = M ∧
      ∀ᶠ h in 𝓝 0, meanFieldSelfConsistent β J h (m h) := by
  set u₀ := 4 * β * J * M
  have hMu : M = Real.tanh u₀ := by
    rw [meanFieldSelfConsistent_iff, mul_zero, add_zero] at hM; exact hM
  let f : ℝ → ℝ := fun u ↦ u - 4 * β * J * Real.tanh u
  have hf0 : f u₀ = 0 := by simp [f, u₀, ← hMu]
  let f' : ℝ := 1 - 4 * β * J * (1 / Real.cosh u₀ ^ 2)
  have hf'_ne : f' ≠ 0 := by
    have hc : Real.cosh u₀ ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
    intro h0; apply hden; dsimp [f'] at h0; field_simp [hc] at h0; linarith
  have hf_deriv : HasDerivAt f f' u₀ :=
    (hasDerivAt_id u₀).sub ((Real.hasDerivAt_tanh u₀).const_mul (4 * β * J))
  have hf_smooth : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  have hf_strict : HasStrictDerivAt f f' u₀ :=
    ((hf_smooth.contDiffAt.hasStrictFDerivAt hf_deriv.hasFDerivAt
      two_ne_zero).hasStrictDerivAt).congr_deriv (by simp)
  let g : ℝ → ℝ := hf_strict.localInverse f f' u₀ hf'_ne
  refine ⟨fun h ↦ Real.tanh (g (β * h)), ?_, ?_, ?_⟩
  · have hg_diff : DifferentiableAt ℝ g (β * 0) := by
      simpa [g, hf0] using (hf_strict.to_localInverse hf'_ne).hasDerivAt.differentiableAt
    exact (Real.hasDerivAt_tanh _).differentiableAt.comp 0
      (hg_diff.comp 0 (differentiableAt_id.const_mul β))
  · have hg0 : g 0 = u₀ := by
      simpa [g, hf0] using (hf_strict.hasStrictFDerivAt_equiv hf'_ne).localInverse_apply_image
    simp [hg0, hMu]
  · have hrinv : ∀ᶠ y in 𝓝 (0 : ℝ), f (g y) = y := by
      simpa [g, hf0] using hf_strict.eventually_right_inverse (hf' := hf'_ne)
    have hmul0 : Tendsto (fun h : ℝ ↦ β * h) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun h : ℝ ↦ β * h).tendsto (0 : ℝ)
    filter_upwards [hmul0.eventually hrinv] with h hh
    rw [meanFieldSelfConsistent_iff]
    have harg : 4 * β * J * Real.tanh (g (β * h)) + β * h = g (β * h) := by
      dsimp [f] at hh; linarith
    rw [harg]

/-! ### High-temperature perturbative susceptibility $\chi^{\mathrm{perturbative}}$ -/

/-- High-temperature perturbative zero-field susceptibility
$\chi^{\mathrm{perturbative}}(\beta, J) = \beta (1 - s^2)^{1/4} (1 - s^{1/2})^{-2}$ where
$s = \sinh^2(2\beta J)$. -/
noncomputable def susc2DPerturbative (β J : ℝ) : ℝ :=
  let s := Real.sinh (2 * β * J) ^ 2
  β * (1 - s ^ 2) ^ (1 / 4 : ℝ) * (1 - s ^ (1 / 2 : ℝ)) ^ (-2 : ℝ)

/-- Definitional unfolding of `susc2DPerturbative`. -/
theorem susc2DPerturbative_def (β J : ℝ) :
    susc2DPerturbative β J =
      β * (1 - (Real.sinh (2 * β * J) ^ 2) ^ 2) ^ (1 / 4 : ℝ) *
        (1 - (Real.sinh (2 * β * J) ^ 2) ^ (1 / 2 : ℝ)) ^ (-2 : ℝ) := rfl

@[simp, grind =]
theorem susc2DPerturbative_zero_coupling (β : ℝ) : susc2DPerturbative β 0 = β := by
  simp [susc2DPerturbative_def]

@[simp, grind =]
theorem susc2DPerturbative_zero_beta (J : ℝ) : susc2DPerturbative 0 J = 0 := by
  simp [susc2DPerturbative_def]

private lemma sinh_sq_lt_one_of_lt_crit {β J : ℝ}
    (h0 : 0 ≤ β * J) (hcrit : β * J < Real.log (√2 + 1) / 2) :
    Real.sinh (2 * β * J) ^ 2 < 1 := by
  have hnn : 0 ≤ Real.sinh (2 * β * J) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hlt : Real.sinh (2 * β * J) < 1 := by
    rw [← sinh_log_sqrt_two_add_one]; exact Real.sinh_strictMono.lt_iff_lt.mpr (by linarith)
  nlinarith

/-- Strict positivity of the high-temperature perturbative susceptibility `susc2DPerturbative β J`
on the high-temperature ferromagnetic domain `0 < β`, `0 ≤ β * J`, and
`β * J < Real.log (√2 + 1) / 2`. -/
theorem susc2DPerturbative_pos {β J : ℝ}
    (hβ : 0 < β) (h0 : 0 ≤ β * J) (hcrit : β * J < Real.log (√2 + 1) / 2) :
    0 < susc2DPerturbative β J := by
  rw [susc2DPerturbative_def]
  set s := Real.sinh (2 * β * J) ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s < 1 := sinh_sq_lt_one_of_lt_crit h0 hcrit
  have hsqrt : s ^ (1 / 2 : ℝ) < 1 := by
    rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_lt_sqrt hs0 hs1).trans_eq Real.sqrt_one
  exact mul_pos (mul_pos hβ (Real.rpow_pos_of_pos (by nlinarith) _))
    (Real.rpow_pos_of_pos (by linarith) _)

/-- Joint continuity of `(β, J) ↦ susc2DPerturbative β J` on the high-temperature domain
`0 ≤ β * J < Real.log (√2 + 1) / 2`. -/
theorem continuousOn_susc2DPerturbative :
    ContinuousOn (fun p : ℝ × ℝ ↦ susc2DPerturbative p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 * p.2 ∧ p.1 * p.2 < Real.log (√2 + 1) / 2} := by
  simp_rw [susc2DPerturbative_def]
  let s : ℝ × ℝ → ℝ := fun p ↦ Real.sinh (2 * p.1 * p.2) ^ 2
  have hs_cont : Continuous s := by dsimp [s]; fun_prop
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - s p ^ 2) ^ (1 / 4 : ℝ))
      {p : ℝ × ℝ | 0 ≤ p.1 * p.2 ∧ p.1 * p.2 < Real.log (√2 + 1) / 2} :=
    (continuous_const.sub (hs_cont.pow 2)).continuousOn.rpow_const fun p hp ↦ Or.inl (by
      dsimp only [Pi.sub_apply, Pi.pow_apply]
      nlinarith [sq_nonneg (s p), sinh_sq_lt_one_of_lt_crit hp.1 hp.2])
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - s p ^ (1 / 2 : ℝ)) ^ (-2 : ℝ))
      {p : ℝ × ℝ | 0 ≤ p.1 * p.2 ∧ p.1 * p.2 < Real.log (√2 + 1) / 2} :=
    (continuous_const.sub (hs_cont.rpow_const fun _ ↦ Or.inr (by norm_num))).continuousOn.rpow_const
      fun p hp ↦ Or.inl (by
        dsimp only [Pi.sub_apply]
        have hsqrt : s p ^ (1 / 2 : ℝ) < 1 := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.sqrt_lt_sqrt (sq_nonneg _)
            (sinh_sq_lt_one_of_lt_crit hp.1 hp.2)).trans_eq Real.sqrt_one
        linarith)
  exact (continuous_fst.continuousOn.mul h1).mul h2

/-- Divergence of the high-temperature perturbative susceptibility as $\beta \to \beta_c(J)^-$ for
ferromagnetic coupling `0 < J`. -/
theorem tendsto_susc2DPerturbative_crit {J : ℝ} (hJ : 0 < J) :
    Tendsto (fun β : ℝ ↦ susc2DPerturbative β J) (𝓝[<] (betaCrit2D J)) atTop := by
  have hβc_pos : 0 < betaCrit2D J := betaCrit2D_pos hJ
  have h2prod : 2 * betaCrit2D J * J = Real.log (√2 + 1) := by
    rw [betaCrit2D_def]; field_simp [hJ.ne']
  let u : ℝ → ℝ := fun β ↦ Real.sinh (2 * β * J)
  have hu_lim : Tendsto u (𝓝[<] (betaCrit2D J)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [u, h2prod, sinh_log_sqrt_two_add_one] using
        ((by fun_prop : Continuous u).tendsto (betaCrit2D J)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β (hβ : β < betaCrit2D J)
      dsimp [u]; rw [← sinh_log_sqrt_two_add_one]
      exact Real.sinh_strictMono.lt_iff_lt.mpr (by nlinarith)
  have h1u_pos : Tendsto (fun β : ℝ ↦ 1 - u β) (𝓝[<] (betaCrit2D J)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hu_lim.mono_right nhdsWithin_le_nhds)
    · filter_upwards [hu_lim.eventually self_mem_nhdsWithin] with β hβ
      exact Set.mem_Ioi.mpr (sub_pos.mpr hβ)
  have hrpow_top : Tendsto (fun β : ℝ ↦ (1 - u β) ^ (-7 / 4 : ℝ)) (𝓝[<] (betaCrit2D J)) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-7 / 4 : ℝ) < 0)).comp h1u_pos).congr fun _ ↦ rfl
  have hpref : Tendsto (fun β : ℝ ↦ β * (1 + u β ^ 2) ^ (1 / 4 : ℝ) * (1 + u β) ^ (1 / 4 : ℝ))
      (𝓝[<] (betaCrit2D J))
      (𝓝 (betaCrit2D J * (1 + 1 ^ 2) ^ (1 / 4 : ℝ) * (1 + 1) ^ (1 / 4 : ℝ))) := by
    have hu1 := hu_lim.mono_right nhdsWithin_le_nhds
    exact ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add (hu1.pow 2)).rpow_const (Or.inr (by norm_num)))).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add hu1).rpow_const (Or.inr (by norm_num)))
  have hpref_pos : 0 < betaCrit2D J * (1 + 1 ^ 2) ^ (1 / 4 : ℝ) * (1 + 1) ^ (1 / 4 : ℝ) :=
    mul_pos (mul_pos hβc_pos (Real.rpow_pos_of_pos (by norm_num) _))
      (Real.rpow_pos_of_pos (by norm_num) _)
  refine (Tendsto.pos_mul_atTop hpref_pos hpref hrpow_top).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hβc_pos] with β ⟨hβ0, hβlt⟩
  have hu0 : 0 ≤ u β := Real.sinh_nonneg_iff.mpr (by nlinarith)
  have hu1 : u β < 1 := by
    dsimp [u]; rw [← sinh_log_sqrt_two_add_one]
    exact Real.sinh_strictMono.lt_iff_lt.mpr (by nlinarith)
  have h1u : 0 < 1 - u β := by linarith
  have hsqrt_u : (u β ^ 2) ^ (1 / 2 : ℝ) = u β := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hu0]
  rw [susc2DPerturbative_def]
  change (β * (1 + u β ^ 2) ^ (1 / 4 : ℝ) * (1 + u β) ^ (1 / 4 : ℝ)) *
      (1 - u β) ^ (-7 / 4 : ℝ) =
    β * (1 - (u β ^ 2) ^ 2) ^ (1 / 4 : ℝ) * (1 - (u β ^ 2) ^ (1 / 2 : ℝ)) ^ (-2 : ℝ)
  rw [hsqrt_u, show 1 - (u β ^ 2) ^ 2 = (1 + u β ^ 2) * ((1 + u β) * (1 - u β)) by ring,
    Real.mul_rpow (by positivity) (mul_nonneg (by linarith) h1u.le),
    Real.mul_rpow (by linarith) h1u.le,
    show (-7 / 4 : ℝ) = (1 / 4 : ℝ) + (-2 : ℝ) by norm_num, Real.rpow_add h1u]; ring

end Papers.arxiv_2607_16735
