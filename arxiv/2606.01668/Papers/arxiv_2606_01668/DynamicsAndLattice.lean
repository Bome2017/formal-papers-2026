module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Bickford, "$\varrho$: The Self-Referential Fixed Point of the Complex Exponential",
arXiv:2606.01668v1 (2026-06-01), https://arxiv.org/abs/2606.01668v1.
Original paper copyright (c) 2026 Michael Bickford, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.Complex.KoenigsLinearization
public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Complex.Multiplier.Invariance
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2606_01668.FixedPoint

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Exponential–Logarithm Duality, Log-Polar Quasicrystal, Gap, and Quantized Spectrum

Formalization of Sections 7, 8, 9, and 10 (together with Open Questions 2–3) of Michael Bickford,
*$\varrho$: The Self-Referential Fixed Point of the Complex Exponential* (`arXiv:2606.01668`,
https://arxiv.org/abs/2606.01668).

## Main declarations

- **Section 7 — Exponential–logarithm duality and Koenigs linearization**:
  `Papers.arxiv_2606_01668.isRepellingFixedPt_exp_varrho`,
  `Papers.arxiv_2606_01668.norm_deriv_exp_varrho`,
  `Papers.arxiv_2606_01668.varrho_mem_slitPlane`,
  `Papers.arxiv_2606_01668.isFixedPt_log_varrho`, `Papers.arxiv_2606_01668.deriv_log_varrho`,
  `Papers.arxiv_2606_01668.norm_deriv_log_varrho`,
  `Papers.arxiv_2606_01668.norm_deriv_log_varrho_bounds`,
  `Papers.arxiv_2606_01668.isAttractingFixedPt_log_varrho`,
  `Papers.arxiv_2606_01668.exists_ball_subset_attractingBasin_log_varrho`,
  `Papers.arxiv_2606_01668.exp_iterate_varrho_add_two_pi_I`,
  `Papers.arxiv_2606_01668.exists_ball_exp_escape_varrho`,
  `Papers.arxiv_2606_01668.exists_koenigsLinearizer_exp_varrho`,
  `Papers.arxiv_2606_01668.exists_koenigs_pair_exp_and_log_varrho`.
- **Section 8 — The $\varrho$-quasicrystal**: `Papers.arxiv_2606_01668.varrhoLattice`,
  `Papers.arxiv_2606_01668.varrhoLattice_def`,
  `Papers.arxiv_2606_01668.mem_varrhoLattice_iff`,
  `Papers.arxiv_2606_01668.one_mem_varrhoLattice`,
  `Papers.arxiv_2606_01668.varrhoLogPolarGens`,
  `Papers.arxiv_2606_01668.varrhoLogPolarGens_def`,
  `Papers.arxiv_2606_01668.varrhoLogPolarGens_eq_log_norm_arg`,
  `Papers.arxiv_2606_01668.linearIndependent_varrhoLogPolarGens`,
  `Papers.arxiv_2606_01668.varrho_zpow_mul_star_zpow_eq_exp`,
  `Papers.arxiv_2606_01668.log_norm_varrho_zpow_mul_star_zpow`,
  `Papers.arxiv_2606_01668.range_exp_varrhoLogPolar_eq_varrhoLattice`,
  `Papers.arxiv_2606_01668.bijOn_exp_varrhoLogPolar_varrhoLattice`,
  `Papers.arxiv_2606_01668.mapsTo_varrho_sq_mul_varrhoLattice`,
  `Papers.arxiv_2606_01668.no_finite_rotational_symmetry_varrhoLattice`.
- **Section 9 — The irreducible gap**: `Papers.arxiv_2606_01668.varrho_re_mul_pi_bounds`,
  `Papers.arxiv_2606_01668.varrho_gap_bounds`,
  `Papers.arxiv_2606_01668.not_exists_exp_eq_self_and_re_eq_inv_pi`,
  `Papers.arxiv_2606_01668.arccos_exp_neg_inv_pi_div_pi_lt_of_eq`,
  `Papers.arxiv_2606_01668.norm_varrho_cpow_pi_div_exp_one`,
  `Papers.arxiv_2606_01668.norm_varrho_cpow_pi_div_exp_one_bounds`.
- **Section 10 — The quantized spectrum**: `Papers.arxiv_2606_01668.spectrumEq`,
  `Papers.arxiv_2606_01668.spectrumEq_def`, `Papers.arxiv_2606_01668.spectrumEq_iff`,
  `Papers.arxiv_2606_01668.spectrumEq_zero_varrho`,
  `Papers.arxiv_2606_01668.existsUnique_spectrumEq_in_strip`,
  `Papers.arxiv_2606_01668.spectrumSol`, `Papers.arxiv_2606_01668.spectrumSol_def`,
  `Papers.arxiv_2606_01668.spectrumSol_zero`,
  `Papers.arxiv_2606_01668.spectrumEq_spectrumSol`,
  `Papers.arxiv_2606_01668.spectrumSol_im_mem_Ioo`,
  `Papers.arxiv_2606_01668.eq_spectrumSol_of_spectrumEq`,
  `Papers.arxiv_2606_01668.two_pi_mul_lt_norm_exp_of_spectrumEq`,
  `Papers.arxiv_2606_01668.two_pi_mul_lt_norm_exp_spectrumSol`,
  `Papers.arxiv_2606_01668.tendsto_spectrumSol_re_sub_log`,
  `Papers.arxiv_2606_01668.tendsto_spectrumSol_im`,
  `Papers.arxiv_2606_01668.tendsto_norm_exp_spectrumSol_sub`.

## Source correspondence

- Section 7 (`thm:duality`, Corollary 3, `thm:koenigs`, Corollary 4, lines 250–287):
  `isRepellingFixedPt_exp_varrho`, `norm_deriv_exp_varrho`, `isFixedPt_log_varrho`,
  `isAttractingFixedPt_log_varrho`, `norm_deriv_log_varrho_bounds`,
  `exists_ball_subset_attractingBasin_log_varrho`, `exists_ball_exp_escape_varrho`,
  `exists_koenigsLinearizer_exp_varrho`, `exists_koenigs_pair_exp_and_log_varrho`.
- Section 8 (`thm:quasicrystal`, Open Question 2, lines 288–315 and 485):
  `varrhoLattice`, `varrhoLogPolarGens`, `varrhoLogPolarGens_eq_log_norm_arg`,
  `linearIndependent_varrhoLogPolarGens`, `varrho_zpow_mul_star_zpow_eq_exp`,
  `bijOn_exp_varrhoLogPolar_varrhoLattice`, `mapsTo_varrho_sq_mul_varrhoLattice`,
  `no_finite_rotational_symmetry_varrhoLattice`.
- Section 9 (`thm:gap`, Remark, lines 317–333): `varrho_re_mul_pi_bounds`,
  `varrho_gap_bounds`, `not_exists_exp_eq_self_and_re_eq_inv_pi`,
  `arccos_exp_neg_inv_pi_div_pi_lt_of_eq`, `norm_varrho_cpow_pi_div_exp_one`,
  `norm_varrho_cpow_pi_div_exp_one_bounds`.
- Section 10 (`thm:spectrum`, Open Question 3, lines 335–352 and 486): `spectrumEq`,
  `spectrumEq_zero_varrho`, `existsUnique_spectrumEq_in_strip`, `spectrumSol`,
  `two_pi_mul_lt_norm_exp_spectrumSol`, `tendsto_spectrumSol_re_sub_log`,
  `tendsto_spectrumSol_im`, `tendsto_norm_exp_spectrumSol_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2606_01668

open Complex Filter Function Metric Set
open scoped Topology

/-! ### Section 7: Exponential–Logarithm Duality and Koenigs Linearization -/

/-- `varrho` is a repelling fixed point of `Complex.exp`. -/
theorem isRepellingFixedPt_exp_varrho : Dynamics.IsRepellingFixedPt exp varrho := by
  refine (Dynamics.isRepellingFixedPt_iff).mpr ⟨exp_varrho, differentiableAt_exp, ?_⟩
  rw [Complex.deriv_exp, exp_varrho]
  exact one_lt_norm_varrho

/-- The multiplier norm of `Complex.exp` at `varrho` equals `‖varrho‖`. -/
theorem norm_deriv_exp_varrho : ‖deriv exp varrho‖ = ‖varrho‖ := by
  rw [Complex.deriv_exp, exp_varrho]

/-- `varrho` lies in the slit plane `Complex.slitPlane`. -/
theorem varrho_mem_slitPlane : varrho ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl varrho_re_pos)

/-- `varrho` is a fixed point of the principal complex logarithm `Complex.log`. -/
theorem isFixedPt_log_varrho : IsFixedPt log varrho := by
  calc
    log varrho = log (exp varrho) := by rw [exp_varrho]
    _ = varrho := log_exp (lt_trans (neg_lt_zero.mpr Real.pi_pos) varrho_im_pos)
        varrho_im_lt_pi.le

/-- The derivative of `Complex.log` at `varrho` is `varrho⁻¹`. -/
theorem deriv_log_varrho : deriv log varrho = varrho⁻¹ :=
  Complex.deriv_log varrho_mem_slitPlane

/-- The multiplier norm of `Complex.log` at `varrho` equals `‖varrho‖⁻¹`. -/
theorem norm_deriv_log_varrho : ‖deriv log varrho‖ = ‖varrho‖⁻¹ := by
  rw [deriv_log_varrho, norm_inv]

/-- Certified numerical bounds on `‖deriv Complex.log varrho‖`. -/
theorem norm_deriv_log_varrho_bounds :
    (0.727507 : ℝ) < ‖deriv log varrho‖ ∧ ‖deriv log varrho‖ < (0.727508 : ℝ) := by
  rw [norm_deriv_log_varrho]
  have hpos : (0 : ℝ) < ‖varrho‖ := lt_trans zero_lt_one one_lt_norm_varrho
  refine ⟨?_, ?_⟩
  · exact lt_trans (by norm_num) (inv_strictAnti₀ hpos norm_varrho_lt_d14)
  · exact lt_trans (inv_strictAnti₀ (by norm_num) norm_varrho_gt_d14) (by norm_num)

/-- `varrho` is an attracting fixed point of `Complex.log`. -/
theorem isAttractingFixedPt_log_varrho : Dynamics.IsAttractingFixedPt log varrho := by
  refine (Dynamics.isAttractingFixedPt_iff).mpr
    ⟨isFixedPt_log_varrho, differentiableAt_log varrho_mem_slitPlane, ?_⟩
  rw [norm_deriv_log_varrho]
  exact inv_lt_one_of_one_lt₀ one_lt_norm_varrho

/-- Every point in a sufficiently small ball around `varrho` converges to `varrho` under iteration
of `Complex.log`. -/
theorem exists_ball_subset_attractingBasin_log_varrho :
    ∃ r > 0, Metric.ball varrho r ⊆ Dynamics.attractingBasin log varrho := by
  have h1 : ‖deriv log varrho‖ < (‖varrho‖⁻¹ + 1) / 2 := by
    rw [norm_deriv_log_varrho]; linarith [inv_lt_one_of_one_lt₀ one_lt_norm_varrho]
  have h2 : (‖varrho‖⁻¹ + 1) / 2 < 1 := by
    linarith [inv_lt_one_of_one_lt₀ one_lt_norm_varrho]
  obtain ⟨r, hr, _, _, _, hsub⟩ :=
    isAttractingFixedPt_log_varrho.exists_ball_mapsTo_and_norm_iterate_le h1 h2
  exact ⟨r, hr, hsub⟩

/-- Counterexample to the global divergence claim in Corollary 3 (Section 7): `varrho + 2 * π * I`
is distinct from `varrho`, maps to `varrho` on every positive iterate of `Complex.exp`, and hence
lies in `Dynamics.attractingBasin Complex.exp varrho`. -/
theorem exp_iterate_varrho_add_two_pi_I :
    varrho + 2 * Real.pi * I ≠ varrho ∧
      (∀ n : ℕ, 1 ≤ n → exp^[n] (varrho + 2 * Real.pi * I) = varrho) ∧
      varrho + 2 * Real.pi * I ∈ Dynamics.attractingBasin exp varrho := by
  have hne : varrho + 2 * Real.pi * I ≠ varrho := fun h ↦
    two_pi_I_ne_zero (by linear_combination h)
  have h1 : exp (varrho + 2 * Real.pi * I) = varrho := by
    rw [exp_add, exp_two_pi_mul_I, mul_one, exp_varrho]
  have hiter : ∀ n : ℕ, 1 ≤ n → exp^[n] (varrho + 2 * Real.pi * I) = varrho := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => simpa using h1
    | succ m ih => rw [Function.iterate_succ_apply', ih (Nat.le_add_left 1 m), exp_varrho]
  refine ⟨hne, hiter, ?_⟩
  rw [Dynamics.mem_attractingBasin_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (hiter n hn).symm

/-- Local repelling escape for `Complex.exp` at `varrho`: there is a ball around `varrho` such
that every point `z ≠ varrho` in the ball eventually leaves it under forward iteration of `exp`. -/
theorem exists_ball_exp_escape_varrho :
    ∃ r > 0, ∀ z ∈ Metric.ball varrho r, z ≠ varrho →
      ∃ n : ℕ, exp^[n] z ∉ Metric.ball varrho r := by
  let σ : ℝ := (1 + ‖varrho‖) / 2
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [one_lt_norm_varrho]
  have hσd : σ < ‖deriv exp varrho‖ := by
    rw [norm_deriv_exp_varrho]; dsimp [σ]; linarith [one_lt_norm_varrho]
  obtain ⟨r, hr, hexp, _⟩ :=
    isRepellingFixedPt_exp_varrho.exists_ball_le_norm_and_inter_fixedPoints_eq hσ1 hσd
  refine ⟨r, hr, fun z hz hne ↦ ?_⟩
  by_contra! hstay
  have hgrowth : ∀ n : ℕ, σ ^ n * ‖z - varrho‖ ≤ ‖exp^[n] z - varrho‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc
        σ * σ ^ n * ‖z - varrho‖ = σ * (σ ^ n * ‖z - varrho‖) := by ring
        _ ≤ σ * ‖exp^[n] z - varrho‖ := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ ‖exp (exp^[n] z) - varrho‖ := hexp (exp^[n] z) (hstay n)
  have hnorm_pos : 0 < ‖z - varrho‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hσ1).atTop_mul_const
    hnorm_pos |>.eventually_ge_atTop r).exists
  have hball : ‖exp^[n] z - varrho‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hstay n
  linarith [hgrowth n]

/-- `Complex.exp` admits a normalized Koenigs linearizer at `varrho`. -/
theorem exists_koenigsLinearizer_exp_varrho :
    ∃ φ : ℂ → ℂ, Dynamics.IsKoenigsLinearizer exp φ varrho :=
  Dynamics.exists_isKoenigsLinearizer_of_one_lt_norm_deriv analyticAt_cexp exp_varrho
    (by rw [norm_deriv_exp_varrho]; exact one_lt_norm_varrho)

/-- Simultaneous Koenigs linearization of `Complex.exp` and `Complex.log` at `varrho`, together
with the local analytic inverse coordinate `ψ` near `0`. -/
theorem exists_koenigs_pair_exp_and_log_varrho :
    ∃ φ ψ : ℂ → ℂ,
      Dynamics.IsKoenigsLinearizer exp φ varrho ∧
      Dynamics.IsKoenigsLinearizer log φ varrho ∧
      AnalyticAt ℂ ψ 0 ∧
      ψ 0 = varrho ∧
      deriv ψ 0 = 1 ∧
      (ψ ∘ φ) =ᶠ[𝓝 varrho] id ∧
      (fun z ↦ ψ (varrho * φ z)) =ᶠ[𝓝 varrho] exp := by
  obtain ⟨φ, hφ⟩ := exists_koenigsLinearizer_exp_varrho
  have hvarrho_ne : varrho ≠ 0 := slitPlane_ne_zero varrho_mem_slitPlane
  have hlog_tends : Tendsto log (𝓝 varrho) (𝓝 varrho) := by
    simpa only [isFixedPt_log_varrho.eq] using
      (analyticAt_clog varrho_mem_slitPlane).continuousAt.tendsto
  have hφ_log : Dynamics.IsKoenigsLinearizer log φ varrho := by
    refine (Dynamics.isKoenigsLinearizer_iff).mpr
      ⟨hφ.analyticAt, hφ.map_eq_zero, hφ.deriv_eq_one, ?_⟩
    filter_upwards [isOpen_slitPlane.mem_nhds varrho_mem_slitPlane,
      hlog_tends.eventually hφ.comp_eventuallyEq] with z hz_slit hcomp
    simp only [Function.comp_apply] at hcomp ⊢
    rw [exp_log (slitPlane_ne_zero hz_slit), Complex.deriv_exp, exp_varrho] at hcomp
    rw [deriv_log_varrho, hcomp, ← mul_assoc, inv_mul_cancel₀ hvarrho_ne, one_mul]
  obtain ⟨Θ, hΘ_coe, hρ_src, h0_tgt, _, hψ_tgt, hψ0, hψ_deriv, _⟩ :=
    hφ.exists_openPartialHomeomorph_symm continuous_exp.continuousAt exp_varrho
  have hexp_tends : Tendsto exp (𝓝 varrho) (𝓝 varrho) := by
    simpa only [exp_varrho] using continuous_exp.tendsto varrho
  refine ⟨φ, Θ.symm, hφ, hφ_log, hψ_tgt 0 h0_tgt, hψ0, hψ_deriv, ?_, ?_⟩
  · filter_upwards [Θ.open_source.mem_nhds hρ_src] with z hz
    simpa [Function.comp_apply, hΘ_coe] using Θ.left_inv hz
  · filter_upwards [hexp_tends.eventually (Θ.open_source.mem_nhds hρ_src),
      hφ.comp_eventuallyEq] with z hz_src hcomp
    simp only [Function.comp_apply, Complex.deriv_exp, exp_varrho] at hcomp
    rw [← hcomp]
    simpa [hΘ_coe] using Θ.left_inv hz_src

/-! ### Section 8: The $\varrho$-Quasicrystal -/

/-- The $\varrho$-lattice
$\Lambda_\varrho = \{ \varrho^m \bar{\varrho}^n \mid m, n \in \mathbb{Z} \}$. -/
def varrhoLattice : Set ℂ :=
  {z : ℂ | ∃ m n : ℤ, z = varrho ^ m * (star varrho) ^ n}

/-- Definitional unfolding of `Complex.varrhoLattice`. -/
theorem varrhoLattice_def :
    varrhoLattice = {z : ℂ | ∃ m n : ℤ, z = varrho ^ m * (star varrho) ^ n} := rfl

/-- Membership characterization for `Complex.varrhoLattice`. -/
@[simp, grind =]
theorem mem_varrhoLattice_iff {z : ℂ} :
    z ∈ varrhoLattice ↔ ∃ m n : ℤ, z = varrho ^ m * (star varrho) ^ n := Iff.rfl

/-- `1` belongs to `Complex.varrhoLattice`. -/
theorem one_mem_varrhoLattice : (1 : ℂ) ∈ varrhoLattice :=
  ⟨0, 0, by simp⟩

/-- The log-polar generators `(varrho.re, varrho.im)` and `(varrho.re, -varrho.im)` of
`Complex.varrhoLattice` in `ℝ × ℝ`. -/
noncomputable def varrhoLogPolarGens : Fin 2 → ℝ × ℝ :=
  ![(varrho.re, varrho.im), (varrho.re, -varrho.im)]

/-- Definitional unfolding of `Complex.varrhoLogPolarGens`. -/
theorem varrhoLogPolarGens_def :
    varrhoLogPolarGens = ![(varrho.re, varrho.im), (varrho.re, -varrho.im)] := rfl

/-- `Complex.varrhoLogPolarGens` agrees with `(Real.log ‖·‖, Complex.arg ·)` applied to `varrho` and
`star varrho`. -/
theorem varrhoLogPolarGens_eq_log_norm_arg :
    varrhoLogPolarGens =
      ![(Real.log ‖varrho‖, arg varrho), (Real.log ‖star varrho‖, arg (star varrho))] := by
  have harg_ne : arg varrho ≠ Real.pi := by rw [arg_varrho_eq_im]; exact varrho_im_lt_pi.ne
  have hconj_arg : arg (star varrho) = -varrho.im := by
    calc
      arg (star varrho) = arg (starRingEnd ℂ varrho) := rfl
      _ = -arg varrho := by rw [arg_conj, ite_eq_right]; exact fun h ↦ absurd h harg_ne
      _ = -varrho.im := by rw [arg_varrho_eq_im]
  rw [varrhoLogPolarGens_def, norm_star, hconj_arg, varrho_re_eq_log_norm, arg_varrho_eq_im]

/-- The two log-polar generators `Complex.varrhoLogPolarGens` are `ℝ`-linearly independent in
`ℝ × ℝ`. -/
theorem linearIndependent_varrhoLogPolarGens : LinearIndependent ℝ varrhoLogPolarGens := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc0 := congrArg Prod.fst hc
  have hc1 := congrArg Prod.snd hc
  simp only [Fin.sum_univ_two, varrhoLogPolarGens_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Prod.fst_add, Prod.fst_zero, Prod.snd_add, Prod.snd_zero, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hc0 hc1
  have hre : c 0 + c 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right varrho_re_pos.ne'
  have him : c 0 - c 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right varrho_im_pos.ne'
  intro i; fin_cases i <;> dsimp <;> linarith

/-- Exponential parameterization of `varrho ^ m * (star varrho) ^ n` in log-polar coordinates. -/
theorem varrho_zpow_mul_star_zpow_eq_exp (m n : ℤ) :
    varrho ^ m * (star varrho) ^ n =
      exp ((((m : ℝ) * varrho.re + (n : ℝ) * varrho.re : ℝ) : ℂ) +
        (((m : ℝ) * varrho.im - (n : ℝ) * varrho.im : ℝ) : ℂ) * I) := by
  have hexp_star : exp (star varrho) = star varrho :=
    (Complex.exp_conj varrho).trans (congrArg star exp_varrho)
  have hm : varrho ^ m = exp ((m : ℂ) * varrho) := by
    conv_lhs => rw [← exp_varrho]
    rw [← exp_int_mul]
  have hn : (star varrho) ^ n = exp ((n : ℂ) * star varrho) := by
    conv_lhs => rw [← hexp_star]
    rw [← exp_int_mul]
  rw [hm, hn, ← exp_add]
  congr 1
  apply Complex.ext
  · simp [mul_re]
  · simp [mul_im]; ring

/-- The log-modulus of `varrho ^ m * (star varrho) ^ n` equals `((m : ℝ) + n) * varrho.re`. -/
theorem log_norm_varrho_zpow_mul_star_zpow (m n : ℤ) :
    Real.log ‖varrho ^ m * (star varrho) ^ n‖ = ((m : ℝ) + n) * varrho.re := by
  rw [varrho_zpow_mul_star_zpow_eq_exp, norm_exp]
  have hre : ((((m : ℝ) * varrho.re + (n : ℝ) * varrho.re : ℝ) : ℂ) +
      (((m : ℝ) * varrho.im - (n : ℝ) * varrho.im : ℝ) : ℂ) * I).re =
      ((m : ℝ) + n) * varrho.re := by simp; ring
  rw [hre, Real.log_exp]

/-- The log-polar exponential parameterization maps `ℤ × ℤ` surjectively onto
`Complex.varrhoLattice`. -/
theorem range_exp_varrhoLogPolar_eq_varrhoLattice :
    Set.range (fun p : ℤ × ℤ ↦
      exp ((((p.1 : ℝ) * varrho.re + (p.2 : ℝ) * varrho.re : ℝ) : ℂ) +
        (((p.1 : ℝ) * varrho.im - (p.2 : ℝ) * varrho.im : ℝ) : ℂ) * I)) = varrhoLattice := by
  ext z
  simp only [Set.mem_range, Prod.exists, mem_varrhoLattice_iff]
  exact ⟨fun ⟨m, n, hm⟩ ↦ ⟨m, n, hm ▸ (varrho_zpow_mul_star_zpow_eq_exp m n).symm⟩,
    fun ⟨m, n, hm⟩ ↦ ⟨m, n, hm ▸ (varrho_zpow_mul_star_zpow_eq_exp m n).symm⟩⟩

private lemma false_of_irrational_arg_div_pi_mul_eq
    (h_irr : Irrational (arg varrho / Real.pi)) {a k : ℤ} (ha : a ≠ 0)
    (h : (a : ℝ) * varrho.im = (k : ℝ) * Real.pi) : False := by
  have ha_r : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hrat : arg varrho / Real.pi = (((k : ℚ) / (a : ℚ) : ℚ) : ℝ) := by
    rw [arg_varrho_eq_im]; push_cast; field_simp [Real.pi_ne_zero, ha_r]; linarith
  exact h_irr.ne_rat ((k : ℚ) / a) hrat

/-- Conditional bijection onto `Complex.varrhoLattice`: assuming `Irrational (arg varrho / π)`,
the log-polar exponential parameterization bijects `ℤ × ℤ` onto `Complex.varrhoLattice`. -/
theorem bijOn_exp_varrhoLogPolar_varrhoLattice
    (h_irr : Irrational (arg varrho / Real.pi)) :
    Set.BijOn (fun p : ℤ × ℤ ↦
      exp ((((p.1 : ℝ) * varrho.re + (p.2 : ℝ) * varrho.re : ℝ) : ℂ) +
        (((p.1 : ℝ) * varrho.im - (p.2 : ℝ) * varrho.im : ℝ) : ℂ) * I))
      Set.univ varrhoLattice := by
  refine ⟨fun p _ ↦ ?_, fun p₁ _ p₂ _ hp ↦ ?_, fun z ⟨m, n, hm⟩ ↦
      ⟨(m, n), Set.mem_univ _, hm ▸ (varrho_zpow_mul_star_zpow_eq_exp m n).symm⟩⟩
  · dsimp only; rw [← varrho_zpow_mul_star_zpow_eq_exp]; exact ⟨p.1, p.2, rfl⟩
  · dsimp only at hp
    simp only [← varrho_zpow_mul_star_zpow_eq_exp] at hp
    have hvarrho_ne : varrho ≠ 0 := slitPlane_ne_zero varrho_mem_slitPlane
    have hstar_ne : star varrho ≠ 0 := star_ne_zero.mpr hvarrho_ne
    have hratio : varrho ^ (p₁.1 - p₂.1) * (star varrho) ^ (p₁.2 - p₂.2) = 1 := by
      rw [zpow_sub₀ hvarrho_ne, zpow_sub₀ hstar_ne]
      calc
        varrho ^ p₁.1 / varrho ^ p₂.1 * ((star varrho) ^ p₁.2 / (star varrho) ^ p₂.2)
            = (varrho ^ p₁.1 * (star varrho) ^ p₁.2) /
              (varrho ^ p₂.1 * (star varrho) ^ p₂.2) := by ring
        _ = 1 := (div_eq_one_iff_eq (mul_ne_zero (zpow_ne_zero _ hvarrho_ne)
              (zpow_ne_zero _ hstar_ne))).mpr hp
    have hlog := congrArg (fun w : ℂ ↦ Real.log ‖w‖) hratio
    rw [log_norm_varrho_zpow_mul_star_zpow, norm_one, Real.log_one] at hlog
    have hsum : ((p₁.1 - p₂.1 : ℤ) : ℝ) + (p₁.2 - p₂.2 : ℤ) = 0 :=
      (mul_eq_zero.mp (by simpa [Int.cast_sub] using hlog)).resolve_right varrho_re_pos.ne'
    have hsub_int : p₁.2 - p₂.2 = -(p₁.1 - p₂.1) := by
      have h0 : p₁.1 - p₂.1 + (p₁.2 - p₂.2) = 0 :=
        Int.cast_eq_zero.mp (by simpa only [Int.cast_add] using hsum)
      omega
    rw [varrho_zpow_mul_star_zpow_eq_exp, exp_eq_one_iff] at hratio
    obtain ⟨k, hk⟩ := hratio
    have hlhs_im :
        (((((p₁.1 - p₂.1 : ℤ) : ℝ) * varrho.re + ((p₁.2 - p₂.2 : ℤ) : ℝ) * varrho.re : ℝ) : ℂ) +
          ((((p₁.1 - p₂.1 : ℤ) : ℝ) * varrho.im - ((p₁.2 - p₂.2 : ℤ) : ℝ) * varrho.im : ℝ) : ℂ)
            * I).im = 2 * ((p₁.1 - p₂.1 : ℤ) : ℝ) * varrho.im := by
      simp [hsub_int]; ring
    have hrhs_im : ((k : ℂ) * (2 * Real.pi * I)).im = 2 * (k : ℝ) * Real.pi := by simp; ring
    have him : ((p₁.1 - p₂.1 : ℤ) : ℝ) * varrho.im = (k : ℝ) * Real.pi := by
      have him0 := congrArg Complex.im hk
      rw [hlhs_im, hrhs_im] at him0
      linarith
    have hm_eq : p₁.1 - p₂.1 = 0 := by
      by_contra hne
      exact false_of_irrational_arg_div_pi_mul_eq h_irr hne him
    have hn_eq : p₁.2 - p₂.2 = 0 := by omega
    exact Prod.ext (sub_eq_zero.mp hm_eq) (sub_eq_zero.mp hn_eq)

/-- Self-similarity of `Complex.varrhoLattice` under multiplication by `varrho ^ 2`. -/
theorem mapsTo_varrho_sq_mul_varrhoLattice :
    Set.MapsTo (fun z ↦ varrho ^ 2 * z) varrhoLattice varrhoLattice := by
  rintro z ⟨m, n, rfl⟩
  refine ⟨m + 2, n, ?_⟩
  rw [show (m + 2 : ℤ) = (2 : ℕ) + m by omega,
    zpow_add₀ (slitPlane_ne_zero varrho_mem_slitPlane), zpow_natCast]
  ring

/-- Conditional aperiodicity of `Complex.varrhoLattice`: assuming `Irrational (arg varrho / π)`,
no positive integer multiple of `arg varrho` is an integer multiple of `π`, and no nontrivial
root of unity lies in or preserves `Complex.varrhoLattice`. -/
theorem no_finite_rotational_symmetry_varrhoLattice
    (h_irr : Irrational (arg varrho / Real.pi)) :
    (∀ n : ℕ, 0 < n → ¬ ∃ k : ℤ, (n : ℝ) * arg varrho = k * Real.pi) ∧
      (∀ n : ℕ, 0 < n → ∀ ζ : ℂ, ζ ^ n = 1 → ζ ≠ 1 →
        ζ ∉ varrhoLattice ∧ ¬ ∀ z ∈ varrhoLattice, ζ * z ∈ varrhoLattice) := by
  refine ⟨fun n hn ⟨k, hk⟩ ↦ false_of_irrational_arg_div_pi_mul_eq h_irr (a := n) (by omega)
      (by simpa [arg_varrho_eq_im] using hk), fun n hn ζ hζn hζ1 ↦ ?_⟩
  have hnot_mem : ζ ∉ varrhoLattice := by
    rintro ⟨l, m, rfl⟩
    have hnorm_one : ‖varrho ^ l * (star varrho) ^ m‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp (by rw [← norm_pow, hζn, norm_one])
    have hlog0 : ((l : ℝ) + m) * varrho.re = 0 := by
      rw [← log_norm_varrho_zpow_mul_star_zpow, hnorm_one, Real.log_one]
    have hsum0 : (l : ℝ) + m = 0 := (mul_eq_zero.mp hlog0).resolve_right varrho_re_pos.ne'
    have hm_eq : m = -l := by
      have : l + m = 0 := Int.cast_eq_zero.mp (by push_cast; exact hsum0)
      omega
    have hl_ne : l ≠ 0 := by rintro rfl; rw [hm_eq, neg_zero] at hζ1; simp at hζ1
    rw [hm_eq, varrho_zpow_mul_star_zpow_eq_exp, ← exp_nat_mul, exp_eq_one_iff] at hζn
    obtain ⟨k, hk⟩ := hζn
    have hlhs_im :
        ((n : ℂ) * ((((l : ℝ) * varrho.re + ((-l : ℤ) : ℝ) * varrho.re : ℝ) : ℂ) +
          (((l : ℝ) * varrho.im - ((-l : ℤ) : ℝ) * varrho.im : ℝ) : ℂ) * I)).im =
          2 * (((n : ℤ) * l : ℤ) : ℝ) * varrho.im := by
      simp; ring
    have hrhs_im : ((k : ℂ) * (2 * Real.pi * I)).im = 2 * (k : ℝ) * Real.pi := by simp; ring
    have him : (((n : ℤ) * l : ℤ) : ℝ) * varrho.im = (k : ℝ) * Real.pi := by
      have him0 := congrArg Complex.im hk
      rw [hlhs_im, hrhs_im] at him0
      linarith
    exact false_of_irrational_arg_div_pi_mul_eq h_irr (mul_ne_zero (by omega) hl_ne) him
  exact ⟨hnot_mem, fun hpres ↦ hnot_mem (by simpa using hpres 1 one_mem_varrhoLattice)⟩

/-! ### Section 9: The Irreducible Gap -/

private lemma varrho_re_mul_pi_tight_bounds :
    (0.99943959 : ℝ) < varrho.re * Real.pi ∧ varrho.re * Real.pi < (0.99943965 : ℝ) := by
  have hre_lo := varrho_re_gt_d14
  have hre_hi := varrho_re_lt_d14
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  refine ⟨?_, ?_⟩
  · have hmul : (0.31813150520476 : ℝ) * 3.14159265358979323846 < varrho.re * Real.pi := by gcongr
    linarith [show (0.99943959 : ℝ) < 0.31813150520476 * 3.14159265358979323846 by norm_num]
  · have hmul : varrho.re * Real.pi < (0.31813150520477 : ℝ) * 3.14159265358979323847 := by gcongr
    linarith [show (0.31813150520477 : ℝ) * 3.14159265358979323847 < 0.99943965 by norm_num]

/-- Certified numerical bounds `0.9994395 < varrho.re * Real.pi < 0.9994397`. -/
theorem varrho_re_mul_pi_bounds :
    (0.9994395 : ℝ) < varrho.re * Real.pi ∧ varrho.re * Real.pi < (0.9994397 : ℝ) :=
  ⟨by linarith [varrho_re_mul_pi_tight_bounds.1], by linarith [varrho_re_mul_pi_tight_bounds.2]⟩

/-- Certified bounds on the irreducible gap `1 - varrho.re * Real.pi`. -/
theorem varrho_gap_bounds :
    (0.0005603 : ℝ) < 1 - varrho.re * Real.pi ∧ 1 - varrho.re * Real.pi < (0.00056045 : ℝ) :=
  ⟨by linarith [varrho_re_mul_pi_tight_bounds.2], by linarith [varrho_re_mul_pi_tight_bounds.1]⟩

/-- Imposing `z.re = Real.pi⁻¹` together with `Complex.exp z = z` in the strip `0 < z.im < π`
overdetermines the system and admits no solution. -/
theorem not_exists_exp_eq_self_and_re_eq_inv_pi :
    ¬ ∃ z : ℂ, 0 < z.im ∧ z.im < Real.pi ∧ exp z = z ∧ z.re = Real.pi⁻¹ := by
  rintro ⟨z, hz0, hzpi, hexp, hre⟩
  have hz : z = varrho := varrho_eq_of_exp_eq hexp hz0 hzpi
  subst hz
  have hmul : varrho.re * Real.pi = 1 := by rw [hre, inv_mul_cancel₀ Real.pi_ne_zero]
  linarith [varrho_re_mul_pi_bounds.2]

private lemma exp_inv_pi_bounds :
    (1.3748006 : ℝ) < Real.exp Real.pi⁻¹ ∧ Real.exp Real.pi⁻¹ < (1.3748025 : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := lt_of_lt_of_le Real.pi_lt_d6 (by norm_num)
  have hx_lo : (1 / 3.141593 : ℝ) < Real.pi⁻¹ := by
    rw [one_div]; exact inv_strictAnti₀ Real.pi_pos hpi_hi
  have hx_hi : Real.pi⁻¹ < (1 / 3.141592 : ℝ) := by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) hpi_lo
  have hsum_lo := Real.sum_le_exp_of_nonneg (x := (1 / 3.141593 : ℝ)) (by norm_num) 6
  have hexp_lo : (1.3748006 : ℝ) < Real.exp Real.pi⁻¹ := by
    have h1 : (1.3748006 : ℝ) <
        ∑ m ∈ Finset.range 6, (1 / 3.141593 : ℝ) ^ m / (m.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_trans (lt_of_lt_of_le h1 hsum_lo) (Real.exp_lt_exp.mpr hx_lo)
  have hbound_hi := Real.exp_bound' (x := (1 / 3.141592 : ℝ)) (by norm_num) (by norm_num)
    (n := 6) (by decide)
  have hnum_hi : (∑ m ∈ Finset.range 6, (1 / 3.141592 : ℝ) ^ m / (m.factorial : ℝ)) +
      (1 / 3.141592 : ℝ) ^ 6 * (6 + 1) / (Nat.factorial 6 * 6) < 1.3748025 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact ⟨hexp_lo, lt_trans (Real.exp_lt_exp.mpr hx_hi)
    (lt_of_le_of_lt hbound_hi (by simpa using hnum_hi))⟩

/-- Separation of the two auxiliary equations in the overdetermination proof (`L327–329`):
`b₁ := Real.arccos (Real.exp (-Real.pi⁻¹) / Real.pi)` lies strictly below every root
`b₂ ∈ (0, π)` of `Real.exp Real.pi⁻¹ * Real.sin b₂ = b₂`. -/
theorem arccos_exp_neg_inv_pi_div_pi_lt_of_eq {b₂ : ℝ} (hb₂_mem : b₂ ∈ Set.Ioo 0 Real.pi)
    (hb₂_eq : Real.exp Real.pi⁻¹ * Real.sin b₂ = b₂) :
    Real.arccos (Real.exp (-Real.pi⁻¹) / Real.pi) < b₂ := by
  let m : ℝ := 133725 / 100000
  have hpi_lo : (3.141592 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := lt_of_lt_of_le Real.pi_lt_d6 (by norm_num)
  have hm_pos : 0 < m := by dsimp [m]; norm_num
  have hm_lt_pi2 : m < Real.pi / 2 := by dsimp [m]; linarith
  have hm_lt_pi : m < Real.pi := hm_lt_pi2.trans (half_lt_self Real.pi_pos)
  let t : ℝ := Real.pi / 2 - m
  have ht_pos : 0 < t := sub_pos.mpr hm_lt_pi2
  have ht_lo : (0.23349 : ℝ) < t := by dsimp [t, m]; linarith
  have ht_hi : t < (0.23355 : ℝ) := by dsimp [t, m]; linarith
  have hcos_m : Real.cos m < Real.exp (-Real.pi⁻¹) / Real.pi := by
    have hsin_bd := Real.sin_bound (by rw [abs_of_pos ht_pos]; linarith : |t| ≤ 1)
    have hcos_ub : Real.cos m ≤ t - t ^ 3 / 6 + t ^ 5 / 100 := by
      rw [show Real.cos m = Real.sin t by dsimp [t]; rw [Real.sin_pi_div_two_sub]]
      have h1 := (abs_sub_le_iff.mp hsin_bd).1
      rw [abs_of_pos ht_pos] at h1; linarith
    have hcub : (0.23349 : ℝ) ^ 3 < t ^ 3 := pow_lt_pow_left₀ ht_lo (by norm_num) (by decide)
    have hpow5 : t ^ 5 < (0.23355 : ℝ) ^ 5 := pow_lt_pow_left₀ ht_hi ht_pos.le (by decide)
    have hpoly_ub : t - t ^ 3 / 6 + t ^ 5 / 100 < (0.2315 : ℝ) := by
      linarith [show (0.23355 : ℝ) - (0.23349 : ℝ) ^ 3 / 6 + (0.23355 : ℝ) ^ 5 / 100 < 0.2315 by
        norm_num]
    have hexp_neg_lb : (1.3748025 : ℝ)⁻¹ < Real.exp (-Real.pi⁻¹) := by
      rw [Real.exp_neg]; exact inv_strictAnti₀ (Real.exp_pos _) exp_inv_pi_bounds.2
    have hrhs_lb : (0.2315 : ℝ) < Real.exp (-Real.pi⁻¹) / Real.pi :=
      (by norm_num : (0.2315 : ℝ) < (1.3748025 : ℝ)⁻¹ / 3.141593).trans (by gcongr)
    linarith
  have hb₁_lt_m : Real.arccos (Real.exp (-Real.pi⁻¹) / Real.pi) < m := by
    have hexp_le : Real.exp (-Real.pi⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr Real.pi_pos.le))
    have hle1 : Real.exp (-Real.pi⁻¹) / Real.pi ≤ 1 :=
      div_le_one_of_le₀ (hexp_le.trans (by linarith)) Real.pi_pos.le
    calc
      Real.arccos (Real.exp (-Real.pi⁻¹) / Real.pi) < Real.arccos (Real.cos m) :=
        Real.arccos_lt_arccos (Real.neg_one_le_cos m) hcos_m hle1
      _ = m := Real.arccos_cos hm_pos.le hm_lt_pi.le
  have hgm_pos : 0 < Real.exp Real.pi⁻¹ * Real.sin m - m := by
    have hcos_lb : 1 - t ^ 2 / 2 < Real.sin m := by
      rw [show Real.sin m = Real.cos t by dsimp [t]; rw [Real.cos_pi_div_two_sub]]
      exact Real.one_sub_sq_div_two_lt_cos ht_pos.ne'
    have hsq_ub : t ^ 2 < (0.23355 : ℝ) ^ 2 := pow_lt_pow_left₀ ht_hi ht_pos.le (by decide)
    have hsin_lb : (0.97272 : ℝ) < Real.sin m := by
      linarith [show (0.97272 : ℝ) < 1 - (0.23355 : ℝ) ^ 2 / 2 by norm_num]
    have hmul : (1.3748006 : ℝ) * 0.97272 < Real.exp Real.pi⁻¹ * Real.sin m := by
      have hexp_lo := exp_inv_pi_bounds.1; gcongr
    have hnum : m < (1.3748006 : ℝ) * 0.97272 := by dsimp [m]; norm_num
    linarith
  have hm_lt_b₂ : m < b₂ := by
    by_contra! hb₂_le_m
    let g : ℝ → ℝ := fun x ↦ Real.exp Real.pi⁻¹ * Real.sin x - x
    let b₀ : ℝ := Real.arccos (Real.exp (-Real.pi⁻¹))
    have hc_lt_one : Real.exp (-Real.pi⁻¹) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr Real.pi_pos))
    have hb₀_pos : 0 < b₀ := Real.arccos_pos.mpr hc_lt_one
    have hb₀_lt_pi : b₀ < Real.pi :=
      (Real.arccos_lt_pi_div_two.mpr (Real.exp_pos _)).trans_le (half_le_self Real.pi_pos.le)
    have hcos_b₀ : Real.cos b₀ = Real.exp (-Real.pi⁻¹) :=
      Real.cos_arccos (by linarith [Real.exp_pos (-Real.pi⁻¹)]) hc_lt_one.le
    have hderiv_g : ∀ x : ℝ, HasDerivAt g (Real.exp Real.pi⁻¹ * Real.cos x - 1) x := fun x ↦
      ((Real.hasDerivAt_sin x).const_mul (Real.exp Real.pi⁻¹)).fun_sub (hasDerivAt_id x)
    have hprod : 1 = Real.exp Real.pi⁻¹ * Real.cos b₀ := by
      rw [hcos_b₀, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne']
    have hgb₂ : 0 < g b₂ := by
      rcases le_or_gt b₂ b₀ with hle | hgt
      · have hmono : StrictMonoOn g (Set.Icc 0 b₂) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 b₂)
            (fun x _ ↦ (hderiv_g x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
          rw [interior_Icc] at hx; rw [(hderiv_g x).deriv]
          have hcos_gt : Real.cos b₀ < Real.cos x := Real.strictAntiOn_cos
            ⟨hx.1.le, (hx.2.trans_le (hle.trans hb₀_lt_pi.le)).le⟩
            ⟨hb₀_pos.le, hb₀_lt_pi.le⟩ (hx.2.trans_le hle)
          linarith [mul_lt_mul_of_pos_left hcos_gt (Real.exp_pos Real.pi⁻¹)]
        simpa [g] using hmono (Set.left_mem_Icc.mpr hb₂_mem.1.le)
          (Set.right_mem_Icc.mpr hb₂_mem.1.le) hb₂_mem.1
      · have hanti : AntitoneOn g (Set.Icc b₂ m) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc b₂ m)
            (fun x _ ↦ (hderiv_g x).continuousAt.continuousWithinAt)
            (fun x _ ↦ (hderiv_g x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
          rw [interior_Icc] at hx; rw [(hderiv_g x).deriv]
          have hcos_lt : Real.cos x < Real.cos b₀ := Real.strictAntiOn_cos
            ⟨hb₀_pos.le, hb₀_lt_pi.le⟩
            ⟨(hb₀_pos.trans (hgt.trans hx.1)).le, (hx.2.trans hm_lt_pi).le⟩ (hgt.trans hx.1)
          linarith [mul_lt_mul_of_pos_left hcos_lt (Real.exp_pos Real.pi⁻¹)]
        exact lt_of_lt_of_le hgm_pos
          (hanti (Set.left_mem_Icc.mpr hb₂_le_m) (Set.right_mem_Icc.mpr hb₂_le_m) hb₂_le_m)
    have hzero : g b₂ = 0 := sub_eq_zero.mpr hb₂_eq
    linarith
  exact hb₁_lt_m.trans hm_lt_b₂

/-- Exact formula `‖varrho ^ (Real.pi : ℂ)‖ / Real.exp 1 = Real.exp (Real.pi * varrho.re - 1)`. -/
theorem norm_varrho_cpow_pi_div_exp_one :
    ‖varrho ^ (Real.pi : ℂ)‖ / Real.exp 1 = Real.exp (Real.pi * varrho.re - 1) := by
  rw [cpow_def_of_ne_zero (slitPlane_ne_zero varrho_mem_slitPlane), isFixedPt_log_varrho.eq,
    norm_exp, show (varrho * (Real.pi : ℂ)).re = Real.pi * varrho.re by simp [mul_comm],
    Real.exp_sub]

/-- Certified bounds `0.9994 < ‖varrho ^ (Real.pi : ℂ)‖ / Real.exp 1 < 1`. -/
theorem norm_varrho_cpow_pi_div_exp_one_bounds :
    (0.9994 : ℝ) < ‖varrho ^ (Real.pi : ℂ)‖ / Real.exp 1 ∧
      ‖varrho ^ (Real.pi : ℂ)‖ / Real.exp 1 < 1 := by
  rw [norm_varrho_cpow_pi_div_exp_one]
  have hlo : (0.9994395 : ℝ) < Real.pi * varrho.re := by
    rw [mul_comm]; exact varrho_re_mul_pi_bounds.1
  have hhi : Real.pi * varrho.re < (0.9994397 : ℝ) := by
    rw [mul_comm]; exact varrho_re_mul_pi_bounds.2
  exact ⟨by linarith [Real.add_one_le_exp (Real.pi * varrho.re - 1)],
    Real.exp_lt_one_iff.mpr (by linarith)⟩

/-! ### Section 10: The Quantized Spectrum -/

/-- The quantized spectrum equation `Complex.exp z - Complex.log z = 2 * Real.pi * I * n`. -/
def spectrumEq (n : ℕ) (z : ℂ) : Prop :=
  exp z - log z = 2 * Real.pi * I * n

/-- Definitional unfolding of `Complex.spectrumEq`. -/
theorem spectrumEq_def (n : ℕ) (z : ℂ) :
    spectrumEq n z = (exp z - log z = 2 * Real.pi * I * n) := rfl

/-- Characterization of `Complex.spectrumEq`. -/
@[simp, grind =]
theorem spectrumEq_iff {n : ℕ} {z : ℂ} :
    spectrumEq n z ↔ exp z - log z = 2 * Real.pi * I * n := Iff.rfl

/-- At `n = 0`, `varrho` solves `Complex.spectrumEq 0`. -/
theorem spectrumEq_zero_varrho : spectrumEq 0 varrho := by
  rw [spectrumEq_iff, exp_varrho, isFixedPt_log_varrho.eq, sub_self]; simp

private def spectrumBox (n : ℕ) : Set ℂ :=
  {z : ℂ | Real.log (2 * Real.pi * n) ≤ z.re ∧ z.re ≤ Real.log (2 * Real.pi * n) + 1 ∧
    Real.pi / 4 ≤ z.im ∧ z.im ≤ Real.pi / 2}

private noncomputable def spectrumStep (n : ℕ) (z : ℂ) : ℂ :=
  log (2 * Real.pi * I * n + log z)

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  have h0 : 0 ≤ z.arg := arg_nonneg_iff.mpr hz.le
  exact lt_of_le_of_ne h0 (fun h ↦ by have h' := h.symm; rw [arg_eq_zero_iff] at h'; linarith)

private lemma exp_three_div_two_lt_two_pi : Real.exp (3 / 2 : ℝ) < 2 * Real.pi := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hsq : Real.exp (3 / 2 : ℝ) ^ 2 < (2 * Real.pi) ^ 2 := by
    calc
      Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 3 := by gcongr
      _ < (2 * Real.pi) ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private lemma three_div_two_lt_log_two_pi_mul {n : ℕ} (hn : 1 ≤ n) :
    (3 / 2 : ℝ) < Real.log (2 * Real.pi * n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2pi_le : 2 * Real.pi ≤ 2 * Real.pi * n := by nlinarith [Real.pi_pos]
  rw [← Real.log_exp (3 / 2 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) (exp_three_div_two_lt_two_pi.trans_le h2pi_le)

private lemma two_pi_mul_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < 2 * Real.pi * n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.pi_pos]

private lemma spectrumBox_eq_inter (n : ℕ) :
    spectrumBox n =
      ({z : ℂ | Real.log (2 * Real.pi * n) ≤ z.re} ∩
        {z : ℂ | z.re ≤ Real.log (2 * Real.pi * n) + 1}) ∩
      ({z : ℂ | Real.pi / 4 ≤ z.im} ∩ {z : ℂ | z.im ≤ Real.pi / 2}) := by
  ext z; simp only [spectrumBox, mem_inter_iff, mem_ofPred_eq, and_assoc]

private lemma isClosed_spectrumBox (n : ℕ) : IsClosed (spectrumBox n) := by
  rw [spectrumBox_eq_inter]
  exact ((isClosed_le continuous_const continuous_re).inter
    (isClosed_le continuous_re continuous_const)).inter
    ((isClosed_le continuous_const continuous_im).inter
    (isClosed_le continuous_im continuous_const))

private lemma convex_spectrumBox (n : ℕ) : Convex ℝ (spectrumBox n) := by
  rw [spectrumBox_eq_inter]
  exact ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))

private lemma real_log_lt_half {u : ℝ} (hu : 0 < u) : Real.log u < u / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  exact (by linarith : Real.log u ≤ u / Real.exp 1).trans_lt
    (div_lt_div_of_pos_left hu zero_lt_two Real.exp_one_gt_two)

private lemma real_id_lt_half_exp (x : ℝ) : x < Real.exp x / 2 := by
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  rw [Real.exp_sub] at h1
  exact h1.trans_lt (div_lt_div_of_pos_left (Real.exp_pos x) zero_lt_two Real.exp_one_gt_two)

private lemma pi_div_four_le_arg_of_re_le_im {w : ℂ} (hre : 0 ≤ w.re) (him : 0 < w.im)
    (hle : w.re ≤ w.im) : Real.pi / 4 ≤ w.arg := by
  rw [arg_of_im_pos him]
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr (fun h ↦ by simp [h] at him)
  have hsq : 2 * w.re ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; nlinarith
  have hle_div : w.re / ‖w‖ ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two), div_mul_eq_mul_div, div_le_one hnorm_pos]
    exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith) (norm_nonneg w)
  have hcos_pi4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four, div_eq_div_iff two_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two),
      one_mul, ← sq, Real.sq_sqrt zero_le_two]
  rw [← hcos_pi4] at hle_div
  calc
    Real.pi / 4 = Real.arccos (Real.cos (Real.pi / 4)) :=
      (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm
    _ ≤ Real.arccos (w.re / ‖w‖) := Real.arccos_le_arccos hle_div

private lemma mapsTo_spectrumStep {n : ℕ} (hn : 1 ≤ n) :
    MapsTo (spectrumStep n) (spectrumBox n) (spectrumBox n) := by
  rintro z ⟨hz_re_lo, hz_re_hi, hz_im_lo, hz_im_hi⟩
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2pin_pos : 0 < 2 * Real.pi * n := two_pi_mul_pos hn
  have hz_re_gt : (3 / 2 : ℝ) < z.re := (three_div_two_lt_log_two_pi_mul hn).trans_le hz_re_lo
  have hz_im_pos : 0 < z.im := lt_of_lt_of_le (by linarith [Real.pi_pos]) hz_im_lo
  have hz_norm_gt1 : 1 < ‖z‖ := by
    linarith [hz_re_gt.trans_le ((le_abs_self z.re).trans (abs_re_le_norm z))]
  have hz_arg_pos : 0 < z.arg := arg_pos_of_im_pos hz_im_pos
  have hz_arg_lt : z.arg < Real.pi / 2 := arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  let w : ℂ := 2 * Real.pi * I * n + log z
  have hw_re_eq : w.re = Real.log ‖z‖ := by dsimp [w]; simp [log_re]
  have hw_im_eq : w.im = 2 * Real.pi * n + z.arg := by dsimp [w]; simp [log_im]
  have hw_re_pos : 0 < w.re := by rw [hw_re_eq]; exact Real.log_pos hz_norm_gt1
  have hz_norm_ub : ‖z‖ < 2 * Real.pi * n := by
    have hnorm_le : ‖z‖ ≤ z.re + z.im := by
      calc
        ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
        _ = z.re + z.im := by rw [abs_of_pos (by linarith), abs_of_pos hz_im_pos]
    have hlog_lt := real_log_lt_half h2pin_pos
    have hconst_lt : 1 + Real.pi / 2 < Real.pi * n := by nlinarith
    linarith
  have hw_re_lt : w.re < Real.pi * n := by
    rw [hw_re_eq]; exact (real_log_lt_half (lt_trans zero_lt_one hz_norm_gt1)).trans (by linarith)
  have hw_norm_gt : 2 * Real.pi * n < ‖w‖ :=
    (by linarith : 2 * Real.pi * n < w.im).trans_le ((le_abs_self w.im).trans (abs_im_le_norm w))
  have hw_norm_lt : ‖w‖ < 2 * Real.pi * n * Real.exp 1 := by
    have hnorm_le : ‖w‖ ≤ w.re + w.im := by
      calc
        ‖w‖ ≤ |w.re| + |w.im| := norm_le_abs_re_add_abs_im w
        _ = w.re + w.im := by rw [abs_of_pos hw_re_pos, abs_of_pos (by linarith)]
    have hw_im_ub : w.im < (5 / 2) * Real.pi * n := by nlinarith
    have h4 : (7 / 2 : ℝ) * Real.pi * n < 2 * Real.pi * n * Real.exp 1 := by
      have he := Real.exp_one_gt_two; nlinarith [Real.pi_pos]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (spectrumStep n z).re = Real.log ‖w‖ from log_re w]
    exact (Real.log_lt_log h2pin_pos hw_norm_gt).le
  · rw [show (spectrumStep n z).re = Real.log ‖w‖ from log_re w]
    have hlog_lt := Real.log_lt_log (lt_trans h2pin_pos hw_norm_gt) hw_norm_lt
    rw [Real.log_mul h2pin_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_lt
    exact hlog_lt.le
  · rw [show (spectrumStep n z).im = w.arg from log_im w]
    exact pi_div_four_le_arg_of_re_le_im hw_re_pos.le (by linarith) (by nlinarith)
  · rw [show (spectrumStep n z).im = w.arg from log_im w]
    exact (arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)).le

private lemma contractingWith_spectrumStep {n : ℕ} (hn : 1 ≤ n) :
    ContractingWith (1 / 9 : NNReal)
      ((mapsTo_spectrumStep hn).restrict (spectrumStep n) (spectrumBox n) (spectrumBox n)) := by
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  have hlips : LipschitzOnWith (1 / 9 : NNReal) (spectrumStep n) (spectrumBox n) := by
    refine (convex_spectrumBox n).lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_
    · intro z ⟨hz_re_lo, _, hz_im_lo, _⟩
      have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl
        (lt_trans (by norm_num) ((three_div_two_lt_log_two_pi_mul hn).trans_le hz_re_lo)))
      have hz_arg_pos : 0 < z.arg :=
        arg_pos_of_im_pos (lt_of_lt_of_le (by linarith [Real.pi_pos]) hz_im_lo)
      have hw_im_pos : 0 < (2 * Real.pi * I * n + log z).im := by
        have h : (2 * Real.pi * I * n + log z).im = 2 * Real.pi * n + z.arg := by simp [log_im]
        linarith [two_pi_mul_pos hn]
      exact (((hasDerivAt_log hz_slit).const_add (2 * Real.pi * I * n)).clog
        (mem_slitPlane_iff.mpr (Or.inr hw_im_pos.ne'))).differentiableAt
    · intro z ⟨hz_re_lo, _, hz_im_lo, _⟩
      have hz_re_ge : (3 / 2 : ℝ) ≤ z.re := (three_div_two_lt_log_two_pi_mul hn).le.trans hz_re_lo
      have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by linarith))
      have hz_arg_pos : 0 < z.arg :=
        arg_pos_of_im_pos (lt_of_lt_of_le (by linarith [Real.pi_pos]) hz_im_lo)
      let w : ℂ := 2 * Real.pi * I * n + log z
      have hw_im_gt : 2 * Real.pi * n < w.im := by
        have h : w.im = 2 * Real.pi * n + z.arg := by dsimp [w]; simp [log_im]
        linarith
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hw_im_gt6 : 6 < w.im := by nlinarith
      have hw_slit : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by linarith : w.im ≠ 0))
      have hderiv :=
        (((hasDerivAt_log hz_slit).const_add (2 * Real.pi * I * n)).clog hw_slit).deriv
      change ‖deriv (spectrumStep n) z‖ ≤ ((1 / 9 : NNReal) : ℝ)
      rw [show spectrumStep n = fun t ↦ log (2 * Real.pi * I * n + log t) from rfl, hderiv,
        norm_div, norm_inv]
      have hinv1 : ‖z‖⁻¹ ≤ 2 / 3 := (div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (hz_re_ge.trans ((le_abs_self z.re).trans (abs_re_le_norm z)))).trans'
        (by rw [one_div]) |>.trans (by norm_num)
      have hinv2 : ‖w‖⁻¹ ≤ 1 / 6 := (div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (hw_im_gt6.le.trans ((le_abs_self w.im).trans (abs_im_le_norm w)))).trans'
        (by rw [one_div]) |>.trans (by norm_num)
      calc
        ‖z‖⁻¹ / ‖w‖ = ‖z‖⁻¹ * ‖w‖⁻¹ := div_eq_mul_inv _ _
        _ ≤ (2 / 3 : ℝ) * (1 / 6 : ℝ) := mul_le_mul hinv1 hinv2 (by positivity) (by positivity)
        _ = ((1 / 9 : NNReal) : ℝ) := by norm_num
  exact hlips x.2 y.2

private lemma mem_spectrumBox_of_spectrumEq {n : ℕ} {z : ℂ} (hn : 1 ≤ n)
    (hz_lo : 0 < z.im) (hz_hi : z.im < Real.pi) (hz : spectrumEq n z) :
    z ∈ spectrumBox n ∧ IsFixedPt (spectrumStep n) z := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2pin_pos : 0 < 2 * Real.pi * n := two_pi_mul_pos hn
  have hz_arg_pos : 0 < z.arg := arg_pos_of_im_pos hz_lo
  let w : ℂ := 2 * Real.pi * I * n + log z
  have hexp_w : exp z = w := by dsimp [w]; rw [spectrumEq_iff] at hz; linear_combination hz
  have hz_log : z = log w := by
    rw [← hexp_w, log_exp (lt_trans (neg_lt_zero.mpr Real.pi_pos) hz_lo) hz_hi.le]
  have hw_im_eq : w.im = 2 * Real.pi * n + z.arg := by dsimp [w]; simp [log_im]
  have hw_norm_gt : 2 * Real.pi * n < ‖w‖ :=
    (by linarith : 2 * Real.pi * n < w.im).trans_le ((le_abs_self w.im).trans (abs_im_le_norm w))
  have hz_re_lo : Real.log (2 * Real.pi * n) ≤ z.re := by
    rw [hz_log, log_re]; exact (Real.log_lt_log h2pin_pos hw_norm_gt).le
  have hz_re_gt : (3 / 2 : ℝ) < z.re := (three_div_two_lt_log_two_pi_mul hn).trans_le hz_re_lo
  have hz_norm_gt1 : 1 < ‖z‖ := by
    linarith [hz_re_gt.trans_le ((le_abs_self z.re).trans (abs_re_le_norm z))]
  have hw_re_eq : w.re = Real.log ‖z‖ := by dsimp [w]; simp [log_re]
  have hw_re_pos : 0 < w.re := by rw [hw_re_eq]; exact Real.log_pos hz_norm_gt1
  have hz_im_lt_pi2 : z.im < Real.pi / 2 := by
    rw [hz_log, log_im]; exact arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
  have hz_arg_lt_pi2 : z.arg < Real.pi / 2 :=
    arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have hz_norm_lt : ‖z‖ < z.re + 2 := by
    have h1 : ‖z‖ ≤ z.re + z.im :=
      (norm_le_abs_re_add_abs_im z).trans_eq (by rw [abs_of_pos (by linarith), abs_of_pos hz_lo])
    linarith
  have hw_re_ub : w.re < (5 / 12 : ℝ) * ‖w‖ := by
    have hlog_lt : w.re < (z.re + 2) / 2 := by
      rw [hw_re_eq]; exact (real_log_lt_half (lt_trans zero_lt_one hz_norm_gt1)).trans (by linarith)
    have hre_lt : z.re < ‖w‖ / 2 := by rw [← hexp_w, norm_exp]; exact real_id_lt_half_exp z.re
    have h6_lt : (6 : ℝ) < ‖w‖ := by nlinarith
    linarith
  have hw_norm_ub : ‖w‖ < (30 / 7 : ℝ) * Real.pi * n := by
    have h1 : ‖w‖ ≤ w.re + w.im := by
      calc
        ‖w‖ ≤ |w.re| + |w.im| := norm_le_abs_re_add_abs_im w
        _ = w.re + w.im := by rw [abs_of_pos hw_re_pos, abs_of_pos (by linarith)]
    have hw_im_ub : w.im < (5 / 2) * Real.pi * n := by nlinarith
    linarith
  have hw_norm_lt_exp : ‖w‖ < 2 * Real.pi * n * Real.exp 1 := by
    have he := Real.exp_one_gt_d9
    calc
      ‖w‖ < (30 / 7 : ℝ) * (Real.pi * n) := by linarith
      _ < (2 * Real.exp 1) * (Real.pi * n) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = 2 * Real.pi * n * Real.exp 1 := by ring
  have hz_re_hi : z.re ≤ Real.log (2 * Real.pi * n) + 1 := by
    rw [hz_log, log_re]
    have hlog_lt := Real.log_lt_log (lt_trans h2pin_pos hw_norm_gt) hw_norm_lt_exp
    rw [Real.log_mul h2pin_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_lt
    exact hlog_lt.le
  have hw_re_lt_im : w.re ≤ w.im := by
    have h1 : w.re < (25 / 14 : ℝ) * Real.pi * n :=
      (hw_re_ub.trans (mul_lt_mul_of_pos_left hw_norm_ub (by norm_num))).trans_eq (by ring)
    nlinarith
  have hz_im_lo : Real.pi / 4 ≤ z.im := by
    rw [hz_log, log_im]; exact pi_div_four_le_arg_of_re_le_im hw_re_pos.le (by linarith) hw_re_lt_im
  exact ⟨⟨hz_re_lo, hz_re_hi, hz_im_lo, hz_im_lt_pi2.le⟩, hz_log.symm⟩

private lemma spectrumBox_nonempty (n : ℕ) :
    (⟨Real.log (2 * Real.pi * n), Real.pi / 2⟩ : ℂ) ∈ spectrumBox n :=
  ⟨le_rfl, by linarith, by linarith [Real.pi_pos], le_rfl⟩

/-- **Unconditional existence and uniqueness of the quantized spectrum (`thm:spectrum` and
Open Question 3)**: for every `n ≥ 1`, the equation `Complex.exp z - Complex.log z = 2 * π * I * n`
has a unique solution in the horizontal strip `0 < z.im < π`. -/
theorem existsUnique_spectrumEq_in_strip {n : ℕ} (hn : 1 ≤ n) :
    ∃! z : ℂ, 0 < z.im ∧ z.im < Real.pi ∧ spectrumEq n z := by
  have hmaps := mapsTo_spectrumStep hn
  have hcontr := contractingWith_spectrumStep hn
  obtain ⟨z₀, hz₀_box, hz₀_fix, _, _⟩ :=
    hcontr.exists_fixedPoint' (isClosed_spectrumBox n).isComplete
      hmaps (spectrumBox_nonempty n) (edist_ne_top _ _)
  have hz₀_im_lo : 0 < z₀.im := lt_of_lt_of_le (by linarith [Real.pi_pos]) hz₀_box.2.2.1
  have hz₀_im_hi : z₀.im < Real.pi := lt_of_le_of_lt hz₀_box.2.2.2 (half_lt_self Real.pi_pos)
  have hz₀_eq : spectrumEq n z₀ := by
    have hz₀_arg_pos := arg_pos_of_im_pos hz₀_im_lo
    let w₀ : ℂ := 2 * Real.pi * I * n + log z₀
    have hw₀_im : 0 < w₀.im := by dsimp [w₀]; simp [log_im]; linarith [two_pi_mul_pos hn]
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ by
      have him0 := congrArg Complex.im h
      rw [zero_im] at him0
      linarith
    have hexp_w₀ : exp z₀ = w₀ := by rw [← hz₀_fix.eq]; exact exp_log hw₀_ne
    rw [spectrumEq_iff]; linear_combination hexp_w₀
  refine ⟨z₀, ⟨hz₀_im_lo, hz₀_im_hi, hz₀_eq⟩, ?_⟩
  rintro z ⟨hz_lo, hz_hi, hz_eq⟩
  obtain ⟨hz_box, hz_fix⟩ := mem_spectrumBox_of_spectrumEq hn hz_lo hz_hi hz_eq
  exact congrArg Subtype.val (hcontr.fixedPoint_unique'
    (Subtype.ext hz_fix.eq : IsFixedPt (hmaps.restrict _ _ _) ⟨z, hz_box⟩)
    (Subtype.ext hz₀_fix.eq : IsFixedPt (hmaps.restrict _ _ _) ⟨z₀, hz₀_box⟩))

/-- The canonical quantized spectrum solution `zₙ`: `varrho` for `n = 0`, and the unique strip
solution of `Complex.exp z - Complex.log z = 2 * π * I * n` for `n ≥ 1`. -/
noncomputable def spectrumSol : ℕ → ℂ
  | 0 => varrho
  | n + 1 => Classical.choose (existsUnique_spectrumEq_in_strip (Nat.succ_pos n)).exists

/-- Definitional unfolding of `Complex.spectrumSol`. -/
theorem spectrumSol_def (n : ℕ) :
    spectrumSol n = match n with
      | 0 => varrho
      | m + 1 => Classical.choose (existsUnique_spectrumEq_in_strip (Nat.succ_pos m)).exists := by
  cases n <;> rfl

/-- At `n = 0`, `Complex.spectrumSol 0 = varrho`. -/
@[simp, grind =]
theorem spectrumSol_zero : spectrumSol 0 = varrho := rfl

/-- For every `n : ℕ`, `Complex.spectrumSol n` solves `Complex.spectrumEq n`. -/
theorem spectrumEq_spectrumSol (n : ℕ) : spectrumEq n (spectrumSol n) := by
  cases n with
  | zero => exact spectrumEq_zero_varrho
  | succ m =>
    exact (Classical.choose_spec (existsUnique_spectrumEq_in_strip (Nat.succ_pos m)).exists).2.2

/-- For every `n : ℕ`, `(Complex.spectrumSol n).im ∈ Set.Ioo 0 Real.pi`. -/
theorem spectrumSol_im_mem_Ioo (n : ℕ) : (spectrumSol n).im ∈ Set.Ioo 0 Real.pi := by
  cases n with
  | zero => exact ⟨varrho_im_pos, varrho_im_lt_pi⟩
  | succ m =>
    have hs := Classical.choose_spec (existsUnique_spectrumEq_in_strip (Nat.succ_pos m)).exists
    exact ⟨hs.1, hs.2.1⟩

/-- Uniqueness characterization of `Complex.spectrumSol` for `n ≥ 1`. -/
theorem eq_spectrumSol_of_spectrumEq {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz_lo : 0 < z.im) (hz_hi : z.im < Real.pi) (hz : spectrumEq n z) :
    z = spectrumSol n := by
  have him := spectrumSol_im_mem_Ioo n
  exact (existsUnique_spectrumEq_in_strip hn).unique ⟨hz_lo, hz_hi, hz⟩
    ⟨him.1, him.2, spectrumEq_spectrumSol n⟩

/-- Refutation of `Eₙ ≈ 2πn - 0.92` (`thm:spectrum`, line 343) on the upper half-plane: for any
`n : ℕ` and any solution `z` of `Complex.spectrumEq n z` with `0 < z.im`,
`2 * Real.pi * n < ‖Complex.exp z‖`. -/
theorem two_pi_mul_lt_norm_exp_of_spectrumEq {n : ℕ} {z : ℂ}
    (hz_im : 0 < z.im) (hz : spectrumEq n z) :
    2 * Real.pi * n < ‖exp z‖ := by
  have hz_arg_pos := arg_pos_of_im_pos hz_im
  have hexp_eq : exp z = 2 * Real.pi * I * n + log z := by
    rw [spectrumEq_iff] at hz; linear_combination hz
  have him_gt : 2 * Real.pi * n < (exp z).im := by rw [hexp_eq]; simp [log_im, hz_arg_pos]
  exact him_gt.trans_le ((le_abs_self _).trans (abs_im_le_norm _))

/-- For every `n ≥ 1`, the energy level `‖Complex.exp (Complex.spectrumSol n)‖` strictly exceeds
`2 * Real.pi * n`. -/
theorem two_pi_mul_lt_norm_exp_spectrumSol {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.pi * n < ‖exp (spectrumSol n)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact two_pi_mul_lt_norm_exp_of_spectrumEq (spectrumSol_im_mem_Ioo _).1 (spectrumEq_spectrumSol _)

private lemma spectrumSol_exp_eq (n : ℕ) :
    exp (spectrumSol n) = 2 * Real.pi * I * n + log (spectrumSol n) := by
  have hs := spectrumEq_spectrumSol n; rw [spectrumEq_iff] at hs; linear_combination hs

private lemma spectrumSol_log_norm_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log ‖spectrumSol n‖ ∧
      Real.log ‖spectrumSol n‖ ≤ 4 * Real.sqrt (Real.sqrt (2 * Real.pi * n)) := by
  have him := spectrumSol_im_mem_Ioo n
  have hbox := (mem_spectrumBox_of_spectrumEq hn him.1 him.2 (spectrumEq_spectrumSol n)).1
  have hre_gt : (3 / 2 : ℝ) < (spectrumSol n).re :=
    (three_div_two_lt_log_two_pi_mul hn).trans_le hbox.1
  have hnorm_gt1 : 1 < ‖spectrumSol n‖ := by
    linarith [hre_gt.trans_le ((le_abs_self (spectrumSol n).re).trans (abs_re_le_norm _))]
  have hnorm_le : ‖spectrumSol n‖ ≤ 2 * Real.pi * n := by
    have h1 : ‖spectrumSol n‖ ≤ (spectrumSol n).re + (spectrumSol n).im :=
      (norm_le_abs_re_add_abs_im _).trans_eq
        (by rw [abs_of_pos (by linarith), abs_of_pos him.1])
    have hlog_lt := real_log_lt_half (two_pi_mul_pos hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hconst : 1 + Real.pi / 2 < Real.pi * n := by nlinarith
    linarith [hbox.2.1, hbox.2.2.2]
  have h2pin := two_pi_mul_pos hn
  have hlog_le := Real.log_le_log (lt_trans zero_lt_one hnorm_gt1) hnorm_le
  have hs_pos : 0 < Real.sqrt (Real.sqrt (2 * Real.pi * n)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h2pin)
  have hpow4 : Real.sqrt (Real.sqrt (2 * Real.pi * n)) ^ 4 = 2 * Real.pi * n := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt h2pin.le]
  have hlog4 : Real.log (2 * Real.pi * n) =
      4 * Real.log (Real.sqrt (Real.sqrt (2 * Real.pi * n))) := by
    conv_lhs => rw [← hpow4]
    rw [Real.log_pow]; norm_num
  have hlog_ub := Real.log_le_sub_one_of_pos hs_pos
  exact ⟨Real.log_nonneg hnorm_gt1.le, by linarith⟩

private lemma tendsto_two_pi_mul_nat :
    Tendsto (fun n : ℕ ↦ 2 * Real.pi * (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop Real.two_pi_pos

/-- Exact imaginary-part asymptotic: `(Complex.spectrumSol n).im → Real.pi / 2` as `n → ∞`. -/
theorem tendsto_spectrumSol_im :
    Tendsto (fun n : ℕ ↦ (spectrumSol n).im) atTop (𝓝 (Real.pi / 2)) := by
  have hsub : ∀ᶠ n : ℕ in atTop,
      (spectrumSol n).im = Real.arccos (Real.log ‖spectrumSol n‖ / ‖exp (spectrumSol n)‖) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have him := spectrumSol_im_mem_Ioo n
    have hfix := (mem_spectrumBox_of_spectrumEq hn him.1 him.2 (spectrumEq_spectrumSol n)).2
    have hexp_w := spectrumSol_exp_eq n
    have hw_im : 0 < (exp (spectrumSol n)).im := by
      rw [hexp_w]
      have hz_arg_pos := arg_pos_of_im_pos him.1
      simp only [add_im, mul_im, natCast_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero,
        I_im, mul_one, add_zero, ofReal_im, zero_mul, natCast_im, re_ofNat, im_ofNat, log_im]
      linarith [two_pi_mul_pos hn]
    have hw_re : (exp (spectrumSol n)).re = Real.log ‖spectrumSol n‖ := by
      rw [hexp_w]; simp [log_re]
    calc
      (spectrumSol n).im = (spectrumStep n (spectrumSol n)).im := by rw [hfix.eq]
      _ = (exp (spectrumSol n)).arg := by rw [spectrumStep, ← hexp_w, log_im]
      _ = Real.arccos (Real.log ‖spectrumSol n‖ / ‖exp (spectrumSol n)‖) := by
        rw [arg_of_im_pos hw_im, hw_re]
  have h_upper : ∀ᶠ n : ℕ in atTop,
      Real.log ‖spectrumSol n‖ / ‖exp (spectrumSol n)‖ ≤ 4 / Real.sqrt (2 * Real.pi * n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h2pin := two_pi_mul_pos hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hge1 : 1 ≤ 2 * Real.pi * n := by nlinarith
    have hsqrt_le : Real.sqrt (Real.sqrt (2 * Real.pi * n)) ≤ Real.sqrt (2 * Real.pi * n) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    have hlog_ub := (spectrumSol_log_norm_bounds hn).2.trans
      (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
    have hden_ge := (two_pi_mul_lt_norm_exp_spectrumSol hn).le
    calc
      Real.log ‖spectrumSol n‖ / ‖exp (spectrumSol n)‖
          ≤ (4 * Real.sqrt (2 * Real.pi * n)) / (2 * Real.pi * n) := by gcongr
      _ = 4 / Real.sqrt (2 * Real.pi * n) := by
        have hs_pos := Real.sqrt_pos.mpr h2pin
        rw [div_eq_div_iff h2pin.ne' hs_pos.ne']
        calc
          4 * Real.sqrt (2 * Real.pi * n) * Real.sqrt (2 * Real.pi * n)
              = 4 * (Real.sqrt (2 * Real.pi * n) ^ 2) := by ring
          _ = 4 * (2 * Real.pi * n) := by rw [Real.sq_sqrt h2pin.le]
  have hratio : Tendsto (fun n : ℕ ↦ Real.log ‖spectrumSol n‖ / ‖exp (spectrumSol n)‖)
      atTop (𝓝 0) :=
    squeeze_zero' (Filter.eventually_ge_atTop 1 |>.mono fun _ hn ↦
      div_nonneg (spectrumSol_log_norm_bounds hn).1 (norm_nonneg _)) h_upper
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_two_pi_mul_nat))
  have harccos : Tendsto
      (fun n : ℕ ↦ Real.arccos (Real.log ‖spectrumSol n‖ / ‖exp (spectrumSol n)‖))
      atTop (𝓝 (Real.pi / 2)) := by
    have ht := (Real.continuous_arccos.tendsto 0).comp hratio
    rw [Real.arccos_zero] at ht
    exact ht
  exact harccos.congr' (hsub.mono fun _ h ↦ h.symm)

/-- Exact energy-level asymptotic: `‖Complex.exp (Complex.spectrumSol n)‖ - 2 * Real.pi * n → 0`
as `n → ∞`. -/
theorem tendsto_norm_exp_spectrumSol_sub :
    Tendsto (fun n : ℕ ↦ ‖exp (spectrumSol n)‖ - 2 * Real.pi * n) atTop (𝓝 0) := by
  have harg_tends : Tendsto (fun n : ℕ ↦ (spectrumSol n).arg) atTop (𝓝 0) := by
    have harg_eq : ∀ᶠ n : ℕ in atTop,
        (spectrumSol n).arg = Real.arcsin ((spectrumSol n).im / ‖spectrumSol n‖) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have him := spectrumSol_im_mem_Ioo n
      have hbox := (mem_spectrumBox_of_spectrumEq hn him.1 him.2 (spectrumEq_spectrumSol n)).1
      exact arg_of_re_nonneg (le_trans (by norm_num)
        ((three_div_two_lt_log_two_pi_mul hn).le.trans hbox.1))
    have h_ub : ∀ᶠ n : ℕ in atTop,
        (spectrumSol n).im / ‖spectrumSol n‖ ≤ (Real.pi / 2) / Real.log (2 * Real.pi * n) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have him := spectrumSol_im_mem_Ioo n
      have hbox := (mem_spectrumBox_of_spectrumEq hn him.1 him.2 (spectrumEq_spectrumSol n)).1
      have hlog_pos : 0 < Real.log (2 * Real.pi * n) :=
        lt_trans (by norm_num) (three_div_two_lt_log_two_pi_mul hn)
      have hnorm_ge : Real.log (2 * Real.pi * n) ≤ ‖spectrumSol n‖ :=
        hbox.1.trans ((le_abs_self _).trans (abs_re_le_norm _))
      gcongr; exact hbox.2.2.2
    have hsin_arg : Tendsto (fun n : ℕ ↦ (spectrumSol n).im / ‖spectrumSol n‖) atTop (𝓝 0) :=
      squeeze_zero' (Filter.eventually_ge_atTop 1 |>.mono fun n _ ↦
        div_nonneg (spectrumSol_im_mem_Ioo n).1.le (norm_nonneg _)) h_ub
        (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_two_pi_mul_nat))
    have harcsin : Tendsto (fun n : ℕ ↦ Real.arcsin ((spectrumSol n).im / ‖spectrumSol n‖))
        atTop (𝓝 0) := by
      have ht := (Real.continuous_arcsin.tendsto 0).comp hsin_arg
      rw [Real.arcsin_zero] at ht; exact ht
    exact harcsin.congr' (harg_eq.mono fun _ h ↦ h.symm)
  have hsub_tends : Tendsto
      (fun n : ℕ ↦ 8 / Real.sqrt (2 * Real.pi * (n : ℝ)) + (spectrumSol n).arg) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (8 : ℝ)).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_two_pi_mul_nat)).add harg_tends
  refine squeeze_zero' (Filter.eventually_ge_atTop 1 |>.mono fun _ hn ↦ by
      linarith [two_pi_mul_lt_norm_exp_spectrumSol hn]) ?_ hsub_tends
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have him := spectrumSol_im_mem_Ioo n
  have h2pin := two_pi_mul_pos hn
  let w : ℂ := exp (spectrumSol n)
  have hw_eq := spectrumSol_exp_eq n
  have hw_re : w.re = Real.log ‖spectrumSol n‖ := by dsimp [w]; rw [hw_eq]; simp [log_re]
  have hw_im : w.im = 2 * Real.pi * n + (spectrumSol n).arg := by
    dsimp [w]; rw [hw_eq]; simp [log_im]
  have harg_nonneg : 0 ≤ (spectrumSol n).arg := arg_nonneg_iff.mpr him.1.le
  have hw_norm_ge_im : w.im ≤ ‖w‖ := (le_abs_self w.im).trans (abs_im_le_norm w)
  have hdiff_mul : (‖w‖ - w.im) * (‖w‖ + w.im) = w.re ^ 2 := by
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    linarith
  have hdiff_le : ‖w‖ - w.im ≤ w.re ^ 2 / (4 * Real.pi * n) := by
    rw [le_div_iff₀ (by linarith)]
    have hnonneg : 0 ≤ ‖w‖ - w.im := sub_nonneg.mpr hw_norm_ge_im
    calc
      (‖w‖ - w.im) * (4 * Real.pi * n) ≤ (‖w‖ - w.im) * (‖w‖ + w.im) := by
        gcongr; linarith
      _ = w.re ^ 2 := hdiff_mul
  have hb := spectrumSol_log_norm_bounds hn
  have hre_sq : w.re ^ 2 ≤ 16 * Real.sqrt (2 * Real.pi * n) := by
    rw [hw_re]
    calc
      Real.log ‖spectrumSol n‖ ^ 2 ≤ (4 * Real.sqrt (Real.sqrt (2 * Real.pi * n))) ^ 2 := by
        gcongr
        · exact hb.1
        · exact hb.2
      _ = 16 * Real.sqrt (2 * Real.pi * n) := by
        rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
  have hterm1 : ‖w‖ - w.im ≤ 8 / Real.sqrt (2 * Real.pi * n) := by
    calc
      ‖w‖ - w.im ≤ w.re ^ 2 / (4 * Real.pi * n) := hdiff_le
      _ ≤ (16 * Real.sqrt (2 * Real.pi * n)) / (4 * Real.pi * n) := by gcongr
      _ = 8 / Real.sqrt (2 * Real.pi * n) := by
        have hs_pos := Real.sqrt_pos.mpr h2pin
        rw [div_eq_div_iff (by positivity) hs_pos.ne']
        calc
          16 * Real.sqrt (2 * Real.pi * n) * Real.sqrt (2 * Real.pi * n)
              = 16 * (Real.sqrt (2 * Real.pi * n) ^ 2) := by ring
          _ = 8 * (4 * Real.pi * n) := by rw [Real.sq_sqrt h2pin.le]; ring
  change ‖w‖ - 2 * Real.pi * n ≤ 8 / Real.sqrt (2 * Real.pi * n) + (spectrumSol n).arg
  linarith

/-- Exact real-part asymptotic: `(Complex.spectrumSol n).re - Real.log (2 * Real.pi * n) → 0`
as `n → ∞`. -/
theorem tendsto_spectrumSol_re_sub_log :
    Tendsto (fun n : ℕ ↦ (spectrumSol n).re - Real.log (2 * Real.pi * n)) atTop (𝓝 0) := by
  have hsub : ∀ᶠ n : ℕ in atTop,
      (spectrumSol n).re - Real.log (2 * Real.pi * n) =
        Real.log (1 + (‖exp (spectrumSol n)‖ - 2 * Real.pi * n) / (2 * Real.pi * n)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have him := spectrumSol_im_mem_Ioo n
    have hfix := (mem_spectrumBox_of_spectrumEq hn him.1 him.2 (spectrumEq_spectrumSol n)).2
    have h2pin := two_pi_mul_pos hn
    have hre_eq : (spectrumSol n).re = Real.log ‖exp (spectrumSol n)‖ := by
      calc
        (spectrumSol n).re = (spectrumStep n (spectrumSol n)).re := by rw [hfix.eq]
        _ = Real.log ‖2 * Real.pi * I * n + log (spectrumSol n)‖ := log_re _
        _ = Real.log ‖exp (spectrumSol n)‖ := by rw [← spectrumSol_exp_eq n]
    have hratio : 1 + (‖exp (spectrumSol n)‖ - 2 * Real.pi * n) / (2 * Real.pi * n) =
        ‖exp (spectrumSol n)‖ / (2 * Real.pi * n) := by field_simp [h2pin.ne']; ring
    rw [hre_eq, hratio, Real.log_div (norm_pos_iff.mpr (exp_ne_zero _)).ne' h2pin.ne']
  have hquot : Tendsto
      (fun n : ℕ ↦ 1 + (‖exp (spectrumSol n)‖ - 2 * Real.pi * (n : ℝ)) / (2 * Real.pi * n))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_norm_exp_spectrumSol_sub.div_atTop
      tendsto_two_pi_mul_nat)
  have ht := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
  rw [Real.log_one] at ht
  exact ht.congr' (hsub.mono fun _ h ↦ h.symm)

end Papers.arxiv_2606_01668

end
