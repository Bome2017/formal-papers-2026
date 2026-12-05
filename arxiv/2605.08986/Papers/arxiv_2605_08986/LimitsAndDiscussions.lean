module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. I. Jafarov, S. M. Nagiyev, J. Van der
   Jeugt, "Impact of the non-canonical approach to the exact solution of the ideal
   one-dimensional electron gas confined with an anisotropic quantum wire of oscillator-shaped
   profile", arXiv:2605.08986 (v1), https://arxiv.org/abs/2605.08986v1, DOI:
   https://doi.org/10.1140/epjp/s13360-026-07764-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08986.CanonicalSolution
public import Papers.arxiv_2605_08986.NonCanonicalOrthogonality

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.Positivity

/-! # Section 5 Discussions, Physical Limits, Normalization Repairs, and Joint Witnesses
Section 5 ("Discussions") of `arXiv:2605.08986v1` and joint physics witnesses: confinement
regimes, spectrum linearity (`iff a = 0`), `a → 0` and `\gamma → 1/2` limits, `|m|`
normalization repair, and 3D PDE / `L^2` orthogonality / non-degeneracy witnesses. -/

public section
namespace Papers.arxiv_2605_08986
open Real Complex Set Filter MeasureTheory
open scoped Nat Topology

section ConfinementRegimes
/-- Power-law form `V_{\mathrm{eff}}(\rho) = \frac{1}{2}\hbar\omega(\lambda_0\rho)^{2a+2}`. -/
theorem effectiveRadialPotential_eq_rpow_of_pos {m₀ ω ℏ : ℝ} (a : ℝ) (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hℏ : 0 < ℏ) {ρ : ℝ} (hρ : 0 < ρ) :
    effectiveRadialPotential m₀ ω ℏ a ρ = (ℏ * ω / 2) * (lambda0 m₀ ω ℏ * ρ) ^ (2 * a + 2) := by
  have hlam := lambda0_pos hm₀ hω hℏ
  rw [effectiveRadialPotential_def, pdmMass_eq_rpow_of_pos a hρ, Real.mul_rpow hlam.le hρ.le,
    show (2 * a + 2 : ℝ) = (2 : ℕ) + 2 * a by ring, Real.rpow_add hlam, Real.rpow_add hρ,
    Real.rpow_natCast, Real.rpow_natCast, lambda0_sq hm₀.le hω.le hℏ.le]; field_simp [hℏ.ne']

/-- At `a = -1/2`, `effectiveRadialPotential` is linear on `\rho > 0`. -/
theorem effectiveRadialPotential_neg_half {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hℏ : 0 < ℏ) {ρ : ℝ} (hρ : 0 < ρ) :
    effectiveRadialPotential m₀ ω ℏ (-1 / 2) ρ = (ℏ * ω / 2) * (lambda0 m₀ ω ℏ * ρ) := by
  rw [effectiveRadialPotential_eq_rpow_of_pos (-1 / 2) hm₀ hω hℏ hρ]; norm_num

/-- For `-1 < a` (including `-1 < a < 0`), `V_{\mathrm{eff}}(\rho) \to 0` as `\rho \to 0^+`. -/
theorem tendsto_effectiveRadialPotential_nhdsGT_zero {m₀ ω ℏ a : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) :
    Tendsto (fun ρ : ℝ ↦ effectiveRadialPotential m₀ ω ℏ a ρ) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ρ : ℝ ↦ (ℏ * ω / 2) * (lambda0 m₀ ω ℏ * ρ) ^ (2 * a + 2))
      (𝓝[>] 0) (𝓝 ((ℏ * ω / 2) * (lambda0 m₀ ω ℏ * (0 : ℝ)) ^ (2 * a + 2))) :=
    (continuousAt_const.mul ((Real.continuous_rpow_const (by linarith)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id))).tendsto.mono_left nhdsWithin_le_nhds
  rw [show (ℏ * ω / 2) * (lambda0 m₀ ω ℏ * (0 : ℝ)) ^ (2 * a + 2) = 0 by
    rw [mul_zero, Real.zero_rpow (by linarith), mul_zero]] at ht
  exact (tendsto_congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ρ hρ ↦
    effectiveRadialPotential_eq_rpow_of_pos a hm₀ hω hℏ hρ)).mpr ht

/-- Wire-boundary potential `V_{\mathrm{eff}}(\lambda_0^{-1}) = \frac{1}{2}\hbar\omega`. -/
theorem effectiveRadialPotential_well_boundary {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hℏ : 0 < ℏ) (a : ℝ) :
    effectiveRadialPotential m₀ ω ℏ a (lambda0 m₀ ω ℏ)⁻¹ = ℏ * ω / 2 := by
  rw [effectiveRadialPotential_eq_rpow_of_pos a hm₀ hω hℏ (inv_pos.mpr (lambda0_pos hm₀ hω hℏ)),
    mul_inv_cancel₀ (lambda0_ne_zero hm₀ hω hℏ), Real.one_rpow, mul_one]

/-- Quantum-well interior limit (`0 < \rho < \lambda_0^{-1}`): `V_{\mathrm{eff}} \to 0`. -/
theorem tendsto_effectiveRadialPotential_well_interior {m₀ ω ℏ ρ : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hℏ : 0 < ℏ) (hρ0 : 0 < ρ) (hρ1 : ρ < (lambda0 m₀ ω ℏ)⁻¹) :
    Tendsto (fun a : ℝ ↦ effectiveRadialPotential m₀ ω ℏ a ρ) atTop (𝓝 0) := by
  simp_rw [effectiveRadialPotential_eq_rpow_of_pos _ hm₀ hω hℏ hρ0]
  have hlam := lambda0_pos hm₀ hω hℏ; have hb0 := mul_pos hlam hρ0; rw [← mul_zero (ℏ * ω / 2)]
  exact Filter.Tendsto.const_mul _ ((tendsto_rpow_atTop_of_base_lt_one _ (by linarith)
    ((mul_lt_mul_of_pos_left hρ1 hlam).trans_eq (mul_inv_cancel₀ hlam.ne'))).comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_id.const_mul_atTop zero_lt_two)))

/-- Quantum-well wall limit (`\lambda_0^{-1} < \rho`): `V_{\mathrm{eff}} \to +\infty`. -/
theorem tendsto_effectiveRadialPotential_well_exterior {m₀ ω ℏ ρ : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hℏ : 0 < ℏ) (hρ1 : (lambda0 m₀ ω ℏ)⁻¹ < ρ) :
    Tendsto (fun a : ℝ ↦ effectiveRadialPotential m₀ ω ℏ a ρ) atTop atTop := by
  have hlam := lambda0_pos hm₀ hω hℏ
  simp_rw [effectiveRadialPotential_eq_rpow_of_pos _ hm₀ hω hℏ (lt_trans (inv_pos.mpr hlam) hρ1)]
  exact Filter.Tendsto.const_mul_atTop (by positivity : 0 < ℏ * ω / 2)
    ((tendsto_rpow_atTop_of_base_gt_one _ ((mul_inv_cancel₀ hlam.ne').symm.trans_lt
      (mul_lt_mul_of_pos_left hρ1 hlam))).comp (tendsto_atTop_add_const_right atTop (2 : ℝ)
        (tendsto_id.const_mul_atTop zero_lt_two)))
end ConfinementRegimes

section SpectrumLinearity
private lemma canonicalEnergy_eq_add_sqrt {a : ℝ} (ha : a + 1 ≠ 0) (ω ℏ : ℝ) (n : ℕ) (m : ℤ) :
    canonicalEnergy ω ℏ a n m = ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1) +
      ℏ * ω * Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) := by
  rw [canonicalEnergy_def, canonicalLaguerreIndex_def]; field_simp [ha]

/-- Uniform radial energy spacing `2\hbar\omega(a + 1)`. -/
theorem canonicalEnergy_succ_sub (ω ℏ a : ℝ) (n : ℕ) (m : ℤ) :
    canonicalEnergy ω ℏ a (n + 1) m - canonicalEnergy ω ℏ a n m =
      2 * ℏ * ω * (a + 1) := by rw [canonicalEnergy_def, canonicalEnergy_def]; push_cast; ring

/-- Uniform radial spacing of total energy `E(n+1, m, \kappa_z) - E(n, m, \kappa_z)`. -/
theorem canonicalTotalEnergy_succ_sub (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) (κ_z : ℝ) :
    canonicalTotalEnergy m₀ ω ℏ a (n + 1) m κ_z - canonicalTotalEnergy m₀ ω ℏ a n m κ_z =
      2 * ℏ * ω * (a + 1) := by
  rw [canonicalTotalEnergy_def, canonicalTotalEnergy_def, add_sub_add_right_eq_sub,
    canonicalEnergy_succ_sub]

/-- Explicit affine dependence of `canonicalEnergy` on `n`. -/
theorem canonicalEnergy_linear_n (ω ℏ a : ℝ) (n : ℕ) (m : ℤ) :
    canonicalEnergy ω ℏ a n m = canonicalEnergy ω ℏ a 0 m + (n : ℝ) * (2 * ℏ * ω * (a + 1)) := by
  rw [canonicalEnergy_def, canonicalEnergy_def]; push_cast; ring

/-- Canonical transverse energy at `a = 0`. -/
theorem canonicalEnergy_zero_param (ω ℏ : ℝ) (n : ℕ) (m : ℤ) :
    canonicalEnergy ω ℏ 0 n m = ℏ * ω * (2 * (n : ℝ) + |(m : ℝ)| + 1) := by
  rw [canonicalEnergy_def, canonicalLaguerreIndex_zero]; ring

/-- Canonical total energy at `a = 0`. -/
theorem canonicalTotalEnergy_zero_param (m₀ ω ℏ : ℝ) (n : ℕ) (m : ℤ) (κ_z : ℝ) :
    canonicalTotalEnergy m₀ ω ℏ 0 n m κ_z =
      ℏ * ω * (2 * (n : ℝ) + |(m : ℝ)| + 1) + ℏ ^ 2 * κ_z ^ 2 / (2 * m₀) := by
  rw [canonicalTotalEnergy_def, canonicalEnergy_zero_param, axialEnergy_def]

/-- Constant `|m|`-step `\hbar\omega` in the spectrum holds iff `a = 0`. -/
theorem canonicalEnergy_linear_m_iff {ω ℏ a : ℝ} (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) :
    (∀ m : ℤ, canonicalEnergy ω ℏ a 0 (m + 1) - canonicalEnergy ω ℏ a 0 m =
        ℏ * ω * (|(m + 1 : ℝ)| - |(m : ℝ)|)) ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl m; simp [canonicalEnergy_zero_param]; ring⟩
  have h0 := h 0; rw [canonicalEnergy_eq_add_sqrt (by linarith),
    canonicalEnergy_eq_add_sqrt (by linarith)] at h0
  simp only [Int.cast_zero, zero_add, Int.cast_one, one_pow, zero_pow (by norm_num : 2 ≠ 0),
    abs_one, abs_zero, sub_zero, mul_one] at h0
  have h2 := mul_left_cancel₀ (mul_pos hℏ hω).ne' (show ℏ * ω * (Real.sqrt (1 + a ^ 2 / 4) -
    Real.sqrt (a ^ 2 / 4)) = ℏ * ω * 1 by linarith)
  have hsq := congrArg (· ^ 2) (show Real.sqrt (1 + a ^ 2 / 4) = 1 + Real.sqrt (a ^ 2 / 4) by
    linarith)
  rw [Real.sq_sqrt (by positivity), add_sq, one_pow, Real.sq_sqrt (by positivity)] at hsq
  have hsq2 := congrArg (· ^ 2) (show Real.sqrt (a ^ 2 / 4) = 0 by linarith)
  rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at hsq2
  exact sq_eq_zero_iff.mp (by linarith)

/-- Equal-spacing characterization on `m : \mathbb{N}`: `m`-differences are constant iff `a = 0`. -/
theorem canonicalEnergy_affine_m_iff {ω ℏ a : ℝ} (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a)
    (n : ℕ) :
    (∀ m : ℕ, canonicalEnergy ω ℏ a n (m + 1) - canonicalEnergy ω ℏ a n m =
        canonicalEnergy ω ℏ a n 1 - canonicalEnergy ω ℏ a n 0) ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha0 m ↦ ?_⟩
  · have h1 := h 1; have ha1 : a + 1 ≠ 0 := by linarith
    rw [canonicalEnergy_eq_add_sqrt ha1, canonicalEnergy_eq_add_sqrt ha1,
      canonicalEnergy_eq_add_sqrt ha1, canonicalEnergy_eq_add_sqrt ha1] at h1
    simp only [Int.cast_add, Int.cast_one, Int.cast_zero, Nat.cast_one] at h1
    set x : ℝ := a ^ 2 / 4; have hx : 0 ≤ x := by positivity
    rw [show ((1 : ℝ) + 1) ^ 2 + a ^ 2 / 4 = 4 + x by ring, show (0 : ℝ) ^ 2 + a ^ 2 / 4 = x by
      ring, show (1 : ℝ) ^ 2 + a ^ 2 / 4 = 1 + x by ring] at h1
    have h1' := mul_left_cancel₀ (mul_pos hℏ hω).ne' (show ℏ * ω * (Real.sqrt (4 + x) -
      Real.sqrt (1 + x)) = ℏ * ω * (Real.sqrt (1 + x) - Real.sqrt x) by linarith)
    have hsq1 := congrArg (· ^ 2) (show Real.sqrt (4 + x) + Real.sqrt x =
      2 * Real.sqrt (1 + x) by linarith)
    rw [add_sq, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hx,
      Real.sq_sqrt (by linarith)] at hsq1
    have hsq2 := congrArg (· ^ 2) (show Real.sqrt (4 + x) * Real.sqrt x = x by linarith)
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hx] at hsq2
    exact sq_eq_zero_iff.mp (by dsimp only [x] at hsq2; nlinarith)
  · subst ha0; simp only [canonicalEnergy_zero_param, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_zero, abs_zero, abs_one]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
      abs_of_nonneg (Nat.cast_nonneg m)]; ring
end SpectrumLinearity

section CanonicalZeroLimit
private lemma tendsto_sqrt_quad_zero (m₀ ω ℏ c q : ℝ) (n : ℕ) (κ_z : ℝ) :
    Tendsto (fun a : ℝ ↦ ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 +
        Real.sqrt (q ^ 2 + a ^ 2 / 4 + c * a) / (a + 1)) + axialEnergy m₀ ℏ κ_z) (𝓝 0)
      (𝓝 (ℏ * ω * (2 * (n : ℝ) + 1 + |q|) + ℏ ^ 2 * κ_z ^ 2 / (2 * m₀))) := by
  have hsqrt : ContinuousAt (fun a : ℝ ↦ Real.sqrt (q ^ 2 + a ^ 2 / 4 + c * a)) 0 :=
    Real.continuous_sqrt.continuousAt.comp ((continuousAt_const.add
      ((continuousAt_id.pow 2).div_const 4)).add (continuousAt_const.mul continuousAt_id))
  have hcont : ContinuousAt (fun a : ℝ ↦ ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 +
      Real.sqrt (q ^ 2 + a ^ 2 / 4 + c * a) / (a + 1)) + axialEnergy m₀ ℏ κ_z) 0 :=
    ((continuousAt_const.mul (continuousAt_id.add continuousAt_const)).mul (continuousAt_const.add
      (hsqrt.div (continuousAt_id.add continuousAt_const) (by norm_num)))).add continuousAt_const
  simpa [axialEnergy_def, Real.sqrt_sq_eq_abs] using hcont.tendsto

private lemma continuousAt_const_rpow {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContinuousAt g x₀) : ContinuousAt (fun x ↦ b ^ g x) x₀ := by
  rw [show (fun x ↦ b ^ g x) = fun x ↦ Real.exp (Real.log b * g x) from
    funext fun x ↦ Real.rpow_def_of_pos hb (g x)]
  exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hg)
private lemma continuous_ringChoose (k : ℕ) : Continuous (fun r : ℝ ↦ Ring.choose r k) := by
  rw [show (fun r : ℝ ↦ Ring.choose r k) = fun r : ℝ ↦ (ascPochhammer ℝ k).eval (r - k + 1) /
      (k ! : ℝ) from funext fun r ↦ by
    have h1 : (k ! : ℝ) * Ring.multichoose (r - k + 1) k = (ascPochhammer ℕ k).smeval (r - k + 1) :=
      by simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (r - k + 1) k
    rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval,
      show r - (k : ℝ) + 1 + (k : ℝ) - 1 = r by ring] at h1
    exact (eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mpr (by rw [mul_comm]; exact h1)]
  exact ((continuous_iff_continuousAt.mpr fun t ↦
    (contDiffAt_polynomial_eval _ t).continuousAt).comp ((continuous_id.sub continuous_const).add
      continuous_const)).div_const _
private lemma continuousAt_genLaguerre_eval (n : ℕ) {d x : ℝ → ℝ} {t₀ : ℝ}
    (hd : ContinuousAt d t₀) (hx : ContinuousAt x t₀) :
    ContinuousAt (fun t ↦ (Polynomial.genLaguerre ℝ (d t) n).eval (x t)) t₀ := by
  rw [show (fun t ↦ (Polynomial.genLaguerre ℝ (d t) n).eval (x t)) =
      fun t ↦ ∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k * Ring.choose (d t + n) (n - k) /
        (k ! : ℝ)) * (x t) ^ k from funext fun t ↦ by
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_genLaguerre]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [Polynomial.coeff_genLaguerre, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]]
  induction (n + 1) with | zero => simp [continuousAt_const] | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (((continuousAt_const.mul ((continuous_ringChoose (n - N)).continuousAt.comp
      (hd.add continuousAt_const))).div_const _).mul (hx.pow N))
private noncomputable def paramRadNorm (m₀ ω ℏ a s : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt 2 * (lambda0 m₀ ω ℏ) ^ (a + s + 1) * (a + 1) ^ (-(s / (2 * (a + 1)))) *
    Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + s / (a + 1) + 1))
private lemma continuousAt_paramRadNorm {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ)
    {a s : ℝ → ℝ} {x₀ : ℝ} (ha : ContinuousAt a x₀) (hs : ContinuousAt s x₀) (ha1 : -1 < a x₀)
    (hs0 : 0 ≤ s x₀) (n : ℕ) : ContinuousAt (fun x ↦ paramRadNorm m₀ ω ℏ (a x) (s x) n) x₀ := by
  have ha1_pos : 0 < a x₀ + 1 := by linarith
  have hgam_pos : 0 < (n : ℝ) + s x₀ / (a x₀ + 1) + 1 :=
    have : 0 ≤ s x₀ / (a x₀ + 1) := div_nonneg hs0 ha1_pos.le; by positivity
  let g : ℝ → ℝ := fun x ↦ (n : ℝ) + s x / (a x + 1) + 1
  have hgam_diff : DifferentiableAt ℝ Real.Gamma (g x₀) := Real.differentiableAt_Gamma fun k hk ↦ by
    dsimp only [g] at hk; linarith [Nat.cast_nonneg (α := ℝ) k, div_nonneg hs0 ha1_pos.le]
  exact ((continuousAt_const.mul (continuousAt_const_rpow (lambda0_pos hm₀ hω hℏ)
    ((ha.add hs).add continuousAt_const))).mul (ContinuousAt.rpow (ha.add continuousAt_const)
      (hs.div (continuousAt_const.mul (ha.add continuousAt_const)) (mul_ne_zero two_ne_zero
        ha1_pos.ne')).neg (Or.inl ha1_pos.ne'))).mul (Real.continuous_sqrt.continuousAt.comp
    (continuousAt_const.div (hgam_diff.continuousAt.comp ((continuousAt_const.add (hs.div (ha.add
      continuousAt_const) ha1_pos.ne')).add continuousAt_const)) (Real.Gamma_pos_of_pos
      hgam_pos).ne'))
private lemma continuousAt_paramRadialWavefn {m₀ ω ℏ ρ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hℏ : 0 < ℏ) (hρ : 0 < ρ) {a s : ℝ → ℝ} {x₀ : ℝ} (ha : ContinuousAt a x₀)
    (hs : ContinuousAt s x₀) (ha1 : -1 < a x₀) (hs0 : 0 ≤ s x₀) (n : ℕ) :
    ContinuousAt (fun x ↦ radialLaguerreFn m₀ ω ℏ (a x)
      (paramRadNorm m₀ ω ℏ (a x) (s x) n) (s x) n ρ) x₀ := by
  rw [show (fun x ↦ radialLaguerreFn m₀ ω ℏ (a x) (paramRadNorm m₀ ω ℏ (a x) (s x) n) (s x) n ρ) =
      fun x ↦ paramRadNorm m₀ ω ℏ (a x) (s x) n * ρ ^ (a x + s x) * Real.exp (-((lambda0 m₀ ω ℏ) ^
        (2 * (a x + 1)) / (2 * (a x + 1)) * ρ ^ (2 * (a x + 1)))) *
        (Polynomial.genLaguerre ℝ (s x / (a x + 1)) n).eval ((lambda0 m₀ ω ℏ) ^ (2 * (a x + 1)) /
          (a x + 1) * ρ ^ (2 * (a x + 1))) from funext fun x ↦ radialLaguerreFn_def _ _ _ _ _ _ _ _]
  have ha1_pos : 0 < a x₀ + 1 := by linarith
  have h2a1 : ContinuousAt (fun x : ℝ ↦ 2 * (a x + 1)) x₀ :=
    continuousAt_const.mul (ha.add continuousAt_const)
  have hlam2 := continuousAt_const_rpow (lambda0_pos hm₀ hω hℏ) h2a1
  have hρ2 := continuousAt_const_rpow hρ h2a1
  exact (((continuousAt_paramRadNorm hm₀ hω hℏ ha hs ha1 hs0 n).mul (continuousAt_const_rpow hρ
    (ha.add hs))).mul (Real.continuous_exp.continuousAt.comp ((hlam2.div h2a1 (mul_ne_zero
      two_ne_zero ha1_pos.ne')).mul hρ2).neg)).mul (continuousAt_genLaguerre_eval n (hs.div
    (ha.add continuousAt_const) ha1_pos.ne') ((hlam2.div (ha.add continuousAt_const)
    ha1_pos.ne').mul hρ2))
private lemma continuousAt_canSqrt_zero (m : ℤ) :
    ContinuousAt (fun a : ℝ ↦ Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) 0 :=
  Real.continuous_sqrt.continuousAt.comp
    (continuousAt_const.add ((continuousAt_id.pow 2).div_const 4))

/-- Canonical total energy limit as `a \to 0`. -/
theorem tendsto_canonicalTotalEnergy_zero (m₀ ω ℏ : ℝ) (n : ℕ) (m : ℤ) (κ_z : ℝ) :
    Tendsto (fun a : ℝ ↦ canonicalTotalEnergy m₀ ω ℏ a n m κ_z) (𝓝 0)
      (𝓝 (ℏ * ω * (2 * (n : ℝ) + |(m : ℝ)| + 1) + ℏ ^ 2 * κ_z ^ 2 / (2 * m₀))) := by
  rw [show (fun a : ℝ ↦ canonicalTotalEnergy m₀ ω ℏ a n m κ_z) = fun a : ℝ ↦ ℏ * ω * (a + 1) *
      (2 * (n : ℝ) + 1 + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4 + 0 * a) / (a + 1)) +
      axialEnergy m₀ ℏ κ_z from funext fun a ↦ by
    rw [canonicalTotalEnergy_def, canonicalEnergy_def, canonicalLaguerreIndex_def]; simp]
  rw [show ℏ * ω * (2 * (n : ℝ) + |(m : ℝ)| + 1) + ℏ ^ 2 * κ_z ^ 2 / (2 * m₀) =
    ℏ * ω * (2 * (n : ℝ) + 1 + |(m : ℝ)|) + ℏ ^ 2 * κ_z ^ 2 / (2 * m₀) by ring]
  exact tendsto_sqrt_quad_zero m₀ ω ℏ 0 (m : ℝ) n κ_z

/-- Repaired circular oscillator normalization `C_{nm}` at `a = 0` using `|m|`. -/
noncomputable def canonicalZeroLimitNorm (m₀ ω ℏ : ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt 2 * (lambda0 m₀ ω ℏ) ^ (|(m : ℝ)| + 1) *
    Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + |(m : ℝ)| + 1))
/-- Definitional expansion of `canonicalZeroLimitNorm`. -/
theorem canonicalZeroLimitNorm_def (m₀ ω ℏ : ℝ) (n : ℕ) (m : ℤ) :
    canonicalZeroLimitNorm m₀ ω ℏ n m = Real.sqrt 2 * (lambda0 m₀ ω ℏ) ^ (|(m : ℝ)| + 1) *
      Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + |(m : ℝ)| + 1)) := by rfl

/-- At `a = 0`, `canonicalRadNorm` equals `canonicalZeroLimitNorm`. -/
theorem canonicalRadNorm_zero_param (m₀ ω ℏ : ℝ) (n : ℕ) (m : ℤ) :
    canonicalRadNorm m₀ ω ℏ 0 n m = canonicalZeroLimitNorm m₀ ω ℏ n m := by
  rw [canonicalRadNorm_def, canonicalZeroLimitNorm_def, canonicalLaguerreIndex_zero]
  simp [Real.sqrt_sq_eq_abs]

/-- Closed-form radial wavefunction `P_{nm}(\rho)` at `a = 0`. -/
theorem canonicalRadialWavefn_zero_param (m₀ ω ℏ : ℝ) (n : ℕ) (m : ℤ) (ρ : ℝ) :
    canonicalRadialWavefn m₀ ω ℏ 0 n m ρ = canonicalZeroLimitNorm m₀ ω ℏ n m * ρ ^ |(m : ℝ)| *
      Real.exp (-((lambda0 m₀ ω ℏ) ^ 2 / 2 * ρ ^ 2)) *
      (Polynomial.genLaguerre ℝ |(m : ℝ)| n).eval ((lambda0 m₀ ω ℏ) ^ 2 * ρ ^ 2) := by
  rw [canonicalRadialWavefn_def, canonicalRadNorm_zero_param, canonicalLaguerreIndex_zero]
  simp [Real.sqrt_sq_eq_abs]

/-- Closed-form 3D polar stationary wavefunction at `a = 0`. -/
theorem canonicalWavefn3D_zero_param (m₀ ω ℏ : ℝ) (n : ℕ) (m : ℤ) (κ_z ρ θ z : ℝ) :
    canonicalWavefn3D m₀ ω ℏ 0 n m κ_z ρ θ z = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (canonicalZeroLimitNorm m₀ ω ℏ n m : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * θ +
        κ_z * z : ℝ) : ℂ)) * ((ρ ^ |(m : ℝ)| * Real.exp (-((lambda0 m₀ ω ℏ) ^ 2 / 2 * ρ ^ 2)) *
          (Polynomial.genLaguerre ℝ |(m : ℝ)| n).eval ((lambda0 m₀ ω ℏ) ^ 2 * ρ ^ 2) : ℝ) : ℂ) := by
  rw [canonicalWavefn3D_def, canonicalWavefn2D_def, canonicalRadialWavefn_zero_param,
    canonicalAngularWavefn_def, axialWavefn_def]
  have hpi : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) := by exact_mod_cast (by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)] :
      (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) = 1 / (2 * Real.pi))
  have hexp : Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) * Complex.exp (Complex.I *
      ((κ_z * z : ℝ) : ℂ)) = Complex.exp (Complex.I * (((m : ℝ) * θ + κ_z * z : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hpi, ← hexp]; push_cast; ring

/-- Closed-form 3D Cartesian wavefunction `\psi(x, y, z)` at `a = 0`. -/
theorem canonicalWavefn3DCart_zero_param (m₀ ω ℏ : ℝ) (n : ℕ) (m : ℤ) (κ_z : ℝ)
    (p : ℝ × ℝ × ℝ) :
    canonicalWavefn3DCart m₀ ω ℏ 0 n m κ_z p = (canonicalZeroLimitNorm m₀ ω ℏ n m : ℂ) *
      ((Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ^ |(m : ℝ)| * Real.exp (-((lambda0 m₀ ω ℏ) ^ 2 / 2 *
        (p.1 ^ 2 + p.2.1 ^ 2))) * (Polynomial.genLaguerre ℝ |(m : ℝ)| n).eval
        ((lambda0 m₀ ω ℏ) ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2)) : ℝ) : ℂ) *
      canonicalAngularCart m (p.1, p.2.1) * axialWavefn κ_z p.2.2 := by
  rw [canonicalWavefn3DCart_def, canonicalWavefn2DCart_def, canonicalRadialWavefn_zero_param,
    Real.sq_sqrt (by positivity)]; push_cast; ring

/-- Convergence of `canonicalRadNorm` as `a \to 0`. -/
theorem tendsto_canonicalRadNorm_zero {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ)
    (n : ℕ) (m : ℤ) :
    Tendsto (fun a : ℝ ↦ canonicalRadNorm m₀ ω ℏ a n m) (𝓝 0)
      (𝓝 (canonicalZeroLimitNorm m₀ ω ℏ n m)) := by
  rw [← canonicalRadNorm_zero_param m₀ ω ℏ n m]
  have heq : (fun a : ℝ ↦ canonicalRadNorm m₀ ω ℏ a n m) = fun a : ℝ ↦ paramRadNorm m₀ ω ℏ a
      (Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) n := funext fun a ↦ by
    rw [canonicalRadNorm_def, paramRadNorm, canonicalLaguerreIndex_def]
  rw [heq, congrFun heq 0]
  exact (continuousAt_paramRadNorm hm₀ hω hℏ continuousAt_id (continuousAt_canSqrt_zero m)
    (by norm_num) (Real.sqrt_nonneg _) n).tendsto

/-- Convergence of `canonicalRadialWavefn` as `a \to 0` for `\rho > 0`. -/
theorem tendsto_canonicalRadialWavefn_zero {m₀ ω ℏ ρ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hℏ : 0 < ℏ) (hρ : 0 < ρ) (n : ℕ) (m : ℤ) :
    Tendsto (fun a : ℝ ↦ canonicalRadialWavefn m₀ ω ℏ a n m ρ) (𝓝 0)
      (𝓝 (canonicalRadialWavefn m₀ ω ℏ 0 n m ρ)) := by
  have heq : (fun a : ℝ ↦ canonicalRadialWavefn m₀ ω ℏ a n m ρ) = fun a : ℝ ↦ radialLaguerreFn m₀ ω
      ℏ a (paramRadNorm m₀ ω ℏ a (Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) n)
      (Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) n ρ := funext fun a ↦ by
    rw [canonicalRadialWavefn_def, radialLaguerreFn_def, paramRadNorm, canonicalRadNorm_def,
      canonicalLaguerreIndex_def]
  rw [heq, congrFun heq 0]
  exact (continuousAt_paramRadialWavefn hm₀ hω hℏ hρ continuousAt_id (continuousAt_canSqrt_zero m)
    (by norm_num) (Real.sqrt_nonneg _) n).tendsto

/-- Convergence of `canonicalWavefn3D` as `a \to 0` for `\rho > 0`. -/
theorem tendsto_canonicalWavefn3D_zero {m₀ ω ℏ ρ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ)
    (hρ : 0 < ρ) (n : ℕ) (m : ℤ) (κ_z θ z : ℝ) :
    Tendsto (fun a : ℝ ↦ canonicalWavefn3D m₀ ω ℏ a n m κ_z ρ θ z) (𝓝 0)
      (𝓝 (canonicalWavefn3D m₀ ω ℏ 0 n m κ_z ρ θ z)) := by
  simp_rw [canonicalWavefn3D_def, canonicalWavefn2D_def]
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_canonicalRadialWavefn_zero
    hm₀ hω hℏ hρ n m)).mul tendsto_const_nhds).mul tendsto_const_nhds

/-- Convergence of `canonicalWavefn3DCart` as `a \to 0` for `(x, y) \ne (0, 0)`. -/
theorem tendsto_canonicalWavefn3DCart_zero {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hℏ : 0 < ℏ) (n : ℕ) (m : ℤ) (κ_z : ℝ) {p : ℝ × ℝ × ℝ} (hp : (p.1, p.2.1) ≠ (0, 0)) :
    Tendsto (fun a : ℝ ↦ canonicalWavefn3DCart m₀ ω ℏ a n m κ_z p) (𝓝 0)
      (𝓝 (canonicalWavefn3DCart m₀ ω ℏ 0 n m κ_z p)) := by
  have hρ : 0 < Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) := Real.sqrt_pos.mpr (by
    by_contra hle; push Not at hle
    exact hp (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]))
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]))))
  simp_rw [canonicalWavefn3DCart_def, canonicalWavefn2DCart_def]
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_canonicalRadialWavefn_zero
    hm₀ hω hℏ hρ n m)).mul tendsto_const_nhds).mul tendsto_const_nhds

/-- Literal source paper `a = 0` normalization formula printing `m` instead of `|m|`. -/
noncomputable def canonicalZeroLimitNormPaper (m₀ ω ℏ : ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt 2 * (lambda0 m₀ ω ℏ) ^ ((m : ℝ) + 1) *
    Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + (m : ℝ) + 1))
/-- Definitional expansion of `canonicalZeroLimitNormPaper`. -/
theorem canonicalZeroLimitNormPaper_def (m₀ ω ℏ : ℝ) (n : ℕ) (m : ℤ) :
    canonicalZeroLimitNormPaper m₀ ω ℏ n m = Real.sqrt 2 * (lambda0 m₀ ω ℏ) ^ ((m : ℝ) + 1) *
      Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + (m : ℝ) + 1)) := by rfl

/-- Counterexample at `(1, 1, 1, 0, -2)`: hits `\Gamma(-1) = 0`, giving `0 \ne 1`. -/
theorem canonicalZeroLimitNormPaper_neg_m_counterexample :
    canonicalZeroLimitNormPaper 1 1 1 0 (-2) = 0 ∧ canonicalRadNorm 1 1 1 0 0 (-2) = 1 ∧
      canonicalZeroLimitNormPaper 1 1 1 0 (-2) ≠ canonicalRadNorm 1 1 1 0 0 (-2) := by
  have h1 : canonicalZeroLimitNormPaper 1 1 1 0 (-2) = 0 := by
    rw [canonicalZeroLimitNormPaper_def, show ((0 : ℕ) : ℝ) + ((-2 : ℤ) : ℝ) + 1 = -((1 : ℕ) : ℝ)
      by norm_num, Real.Gamma_neg_nat_eq_zero, div_zero, Real.sqrt_zero, mul_zero]
  have h2 : canonicalRadNorm 1 1 1 0 0 (-2) = 1 := by
    rw [canonicalRadNorm_zero_param, canonicalZeroLimitNorm_def, lambda0_def]
    simp only [mul_one, div_one, Real.sqrt_one, Real.one_rpow, Nat.factorial_zero, Nat.cast_one,
      Int.cast_neg, Int.cast_ofNat, abs_neg, Nat.cast_zero, zero_add]
    rw [show |(2 : ℝ)| = 2 by norm_num, show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Non-pole counterexample at `(1, 1, 1, 1, -1)`: `\Gamma(1) = 1`, yet `\sqrt{2} \ne 1`. -/
theorem canonicalZeroLimitNormPaper_neg_one_counterexample :
    canonicalZeroLimitNormPaper 1 1 1 1 (-1) = Real.sqrt 2 ∧ canonicalRadNorm 1 1 1 0 1 (-1) = 1 ∧
      canonicalZeroLimitNormPaper 1 1 1 1 (-1) ≠ canonicalRadNorm 1 1 1 0 1 (-1) := by
  have h1 : canonicalZeroLimitNormPaper 1 1 1 1 (-1) = Real.sqrt 2 := by
    rw [canonicalZeroLimitNormPaper_def, lambda0_def]; simp
  have h2 : canonicalRadNorm 1 1 1 0 1 (-1) = 1 := by
    rw [canonicalRadNorm_zero_param, canonicalZeroLimitNorm_def, lambda0_def]
    simp only [mul_one, div_one, Real.sqrt_one, Real.one_rpow, Nat.factorial_one, Nat.cast_one,
      Int.cast_neg, Int.cast_one, abs_neg, abs_one]
    rw [show (1 : ℝ) + 1 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  refine ⟨h1, h2, fun h ↦ ?_⟩
  have hsq := congrArg (· ^ 2) (h1.symm.trans (h.trans h2))
  rw [Real.sq_sqrt two_pos.le, one_pow] at hsq; norm_num at hsq
end CanonicalZeroLimit

section NonCanonicalLimits
/-- At `a = 0`, both the even and odd radial ODE operators reduce to the canonical ODE. -/
theorem nonCanonicalRadialODE_zero_param (ρ m₀ ω ℏ γ E m_eo : ℝ) (P : ℝ → ℝ) :
    (deriv (deriv P) ρ + (1 - 2 * (0 : ℝ)) * (1 / ρ) * deriv P ρ +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * (0 : ℝ)) * ρ ^ (2 * (0 : ℝ)) -
          (lambda0 m₀ ω ℏ) ^ (4 * (0 : ℝ) + 4) * ρ ^ (4 * (0 : ℝ) + 2) -
          (m_eo ^ 2 - 3 / 4 * (0 : ℝ) ^ 2 - (2 * γ - 1) * 0) / ρ ^ 2) * P ρ =
      deriv (deriv P) ρ + (1 / ρ) * deriv P ρ +
        ((2 * m₀ * E / ℏ ^ 2) - (lambda0 m₀ ω ℏ) ^ 4 * ρ ^ 2 - m_eo ^ 2 / ρ ^ 2) * P ρ) ∧
    (deriv (deriv P) ρ + (1 - 2 * (0 : ℝ)) * (1 / ρ) * deriv P ρ +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * (0 : ℝ)) * ρ ^ (2 * (0 : ℝ)) -
          (lambda0 m₀ ω ℏ) ^ (4 * (0 : ℝ) + 4) * ρ ^ (4 * (0 : ℝ) + 2) -
          (m_eo ^ 2 - 3 / 4 * (0 : ℝ) ^ 2 + (2 * γ - 1) * 0) / ρ ^ 2) * P ρ =
      deriv (deriv P) ρ + (1 / ρ) * deriv P ρ +
        ((2 * m₀ * E / ℏ ^ 2) - (lambda0 m₀ ω ℏ) ^ 4 * ρ ^ 2 - m_eo ^ 2 / ρ ^ 2) * P ρ) := by
  constructor <;> simp only [mul_zero, zero_add, Real.rpow_zero, mul_one, sub_zero,
    add_zero, one_mul, zero_pow (by norm_num : 2 ≠ 0), show (1 : ℝ) - 0 = 1 by norm_num,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- At `a = 0`, `nonCanonicalEvenRadialWavefn` solves the canonical radial ODE. -/
theorem nonCanonicalEvenRadialWavefn_zero_param_ode {m₀ ω ℏ γ ρ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hℏ : 0 < ℏ) (hγ : 1 / 2 ≤ γ) (hρ : 0 < ρ) (n m : ℕ) :
    let P := nonCanonicalEvenRadialWavefn m₀ ω ℏ 0 γ n m
    let E := nonCanonicalEvenEnergy ω ℏ 0 γ n m
    deriv (deriv P) ρ + (1 / ρ) * deriv P ρ + ((2 * m₀ * E / ℏ ^ 2) - (lambda0 m₀ ω ℏ) ^ 4 * ρ ^ 2 -
      nonCanonicalEvenQuantumNum γ m ^ 2 / ρ ^ 2) * P ρ = 0 := by
  intro P E; have h := nonCanonicalEvenRadialWavefn_ode hm₀ hω hℏ (by norm_num : (-1 : ℝ) < 0)
    hγ hρ n m; dsimp only at h
  rwa [(nonCanonicalRadialODE_zero_param ρ m₀ ω ℏ γ E _ P).1] at h

/-- At `a = 0`, `nonCanonicalOddRadialWavefn` solves the canonical radial ODE. -/
theorem nonCanonicalOddRadialWavefn_zero_param_ode {m₀ ω ℏ γ ρ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hℏ : 0 < ℏ) (hγ : 1 / 2 ≤ γ) (hρ : 0 < ρ) (n m : ℕ) :
    let P := nonCanonicalOddRadialWavefn m₀ ω ℏ 0 γ n m
    let E := nonCanonicalOddEnergy ω ℏ 0 γ n m
    deriv (deriv P) ρ + (1 / ρ) * deriv P ρ + ((2 * m₀ * E / ℏ ^ 2) - (lambda0 m₀ ω ℏ) ^ 4 * ρ ^ 2 -
      nonCanonicalOddQuantumNum γ m ^ 2 / ρ ^ 2) * P ρ = 0 := by
  intro P E; have h := nonCanonicalOddRadialWavefn_ode hm₀ hω hℏ (by norm_num : (-1 : ℝ) < 0)
    hγ hρ n m; dsimp only at h
  rwa [(nonCanonicalRadialODE_zero_param ρ m₀ ω ℏ γ E _ P).2] at h

/-- At `a = 0`, `nonCanonicalEvenRadExponent` simplifies to `|m^{(e)}|`. -/
theorem nonCanonicalEvenRadExponent_zero_param (γ : ℝ) (m : ℕ) :
    nonCanonicalEvenRadExponent 0 γ m = |nonCanonicalEvenQuantumNum γ m| := by
  rw [nonCanonicalEvenRadExponent_def]; simp [Real.sqrt_sq_eq_abs]

/-- At `a = 0`, `nonCanonicalOddRadExponent` simplifies to `|m^{(o)}|`. -/
theorem nonCanonicalOddRadExponent_zero_param (γ : ℝ) (m : ℕ) :
    nonCanonicalOddRadExponent 0 γ m = |nonCanonicalOddQuantumNum γ m| := by
  rw [nonCanonicalOddRadExponent_def]; simp [Real.sqrt_sq_eq_abs]

/-- Limit of `nonCanonicalEvenTotalEnergy` as `a \to 0`. -/
theorem tendsto_nonCanonicalEvenTotalEnergy_zero (m₀ ω ℏ γ : ℝ) (n m : ℕ) (κ_z : ℝ) :
    Tendsto (fun a : ℝ ↦ nonCanonicalEvenTotalEnergy m₀ ω ℏ a γ n m κ_z) (𝓝 0)
      (𝓝 (ℏ * ω * (2 * (n : ℝ) + 1 + |nonCanonicalEvenQuantumNum γ m|) +
        ℏ ^ 2 * κ_z ^ 2 / (2 * m₀))) := by
  rw [show (fun a : ℝ ↦ nonCanonicalEvenTotalEnergy m₀ ω ℏ a γ n m κ_z) = fun a : ℝ ↦
      ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 + Real.sqrt (nonCanonicalEvenQuantumNum γ m ^ 2 +
        a ^ 2 / 4 + (-(2 * γ - 1)) * a) / (a + 1)) + axialEnergy m₀ ℏ κ_z from funext fun a ↦ by
    rw [nonCanonicalEvenTotalEnergy_def, nonCanonicalEvenEnergy_def,
      nonCanonicalEvenRadExponent_def]; ring_nf]
  exact tendsto_sqrt_quad_zero m₀ ω ℏ (-(2 * γ - 1)) (nonCanonicalEvenQuantumNum γ m) n κ_z

/-- Limit of `nonCanonicalOddTotalEnergy` as `a \to 0`. -/
theorem tendsto_nonCanonicalOddTotalEnergy_zero (m₀ ω ℏ γ : ℝ) (n m : ℕ) (κ_z : ℝ) :
    Tendsto (fun a : ℝ ↦ nonCanonicalOddTotalEnergy m₀ ω ℏ a γ n m κ_z) (𝓝 0)
      (𝓝 (ℏ * ω * (2 * (n : ℝ) + 1 + |nonCanonicalOddQuantumNum γ m|) +
        ℏ ^ 2 * κ_z ^ 2 / (2 * m₀))) := by
  rw [show (fun a : ℝ ↦ nonCanonicalOddTotalEnergy m₀ ω ℏ a γ n m κ_z) = fun a : ℝ ↦
      ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 + Real.sqrt (nonCanonicalOddQuantumNum γ m ^ 2 +
        a ^ 2 / 4 + (2 * γ - 1) * a) / (a + 1)) + axialEnergy m₀ ℏ κ_z from funext fun a ↦ by
    rw [nonCanonicalOddTotalEnergy_def, nonCanonicalOddEnergy_def, nonCanonicalOddRadExponent_def]]
  exact tendsto_sqrt_quad_zero m₀ ω ℏ (2 * γ - 1) (nonCanonicalOddQuantumNum γ m) n κ_z

/-- At `\gamma = 1/2`, `nonCanonicalOddQuantumNum` equals `2m + 2`. -/
theorem nonCanonicalOddQuantumNum_half (m : ℕ) : nonCanonicalOddQuantumNum (1 / 2) m =
    2 * (m : ℝ) + 2 := by rw [nonCanonicalOddQuantumNum_def]; ring

/-- At `\gamma = 1/2`, `nonCanonicalEvenQuantumNum` equals `2m`. -/
theorem nonCanonicalEvenQuantumNum_half (m : ℕ) : nonCanonicalEvenQuantumNum (1 / 2) m =
    2 * (m : ℝ) := by rw [nonCanonicalEvenQuantumNum_def]; ring

/-- At `\gamma = 1/2`, `nonCanonicalOddRadExponent` matches azimuthal index `2m + 2`. -/
theorem nonCanonicalOddRadExponent_half (a : ℝ) (m : ℕ) : nonCanonicalOddRadExponent a (1 / 2) m =
    Real.sqrt ((2 * (m : ℝ) + 2) ^ 2 + a ^ 2 / 4) := by
  rw [nonCanonicalOddRadExponent_def, nonCanonicalOddQuantumNum_half]; norm_num

/-- At `\gamma = 1/2`, `nonCanonicalEvenRadExponent` matches azimuthal index `2m`. -/
theorem nonCanonicalEvenRadExponent_half (a : ℝ) (m : ℕ) : nonCanonicalEvenRadExponent a (1 / 2) m =
    Real.sqrt ((2 * (m : ℝ)) ^ 2 + a ^ 2 / 4) := by
  rw [nonCanonicalEvenRadExponent_def, nonCanonicalEvenQuantumNum_half]; norm_num

/-- At `\gamma = 1/2`, `nonCanonicalOddTotalEnergy` equals `canonicalTotalEnergy` at `2m + 2`. -/
theorem nonCanonicalOddTotalEnergy_half (m₀ ω ℏ a : ℝ) (n m : ℕ) (κ_z : ℝ) :
    nonCanonicalOddTotalEnergy m₀ ω ℏ a (1 / 2) n m κ_z =
      canonicalTotalEnergy m₀ ω ℏ a n (2 * (m : ℤ) + 2) κ_z := by
  rw [nonCanonicalOddTotalEnergy_def, nonCanonicalOddEnergy_def, nonCanonicalOddRadExponent_half,
    canonicalTotalEnergy_def, canonicalEnergy_def, canonicalLaguerreIndex_def]; push_cast; ring

/-- At `\gamma = 1/2`, `nonCanonicalEvenTotalEnergy` equals `canonicalTotalEnergy` at `2m`. -/
theorem nonCanonicalEvenTotalEnergy_half (m₀ ω ℏ a : ℝ) (n m : ℕ) (κ_z : ℝ) :
    nonCanonicalEvenTotalEnergy m₀ ω ℏ a (1 / 2) n m κ_z =
      canonicalTotalEnergy m₀ ω ℏ a n (2 * (m : ℤ)) κ_z := by
  rw [nonCanonicalEvenTotalEnergy_def, nonCanonicalEvenEnergy_def, nonCanonicalEvenRadExponent_half,
    canonicalTotalEnergy_def, canonicalEnergy_def, canonicalLaguerreIndex_def]; push_cast; ring

/-- At `\gamma = 1/2`, `nonCanonicalOddRadialWavefn` equals `canonicalRadialWavefn` at `2m + 2`. -/
theorem nonCanonicalOddRadialWavefn_half (m₀ ω ℏ a : ℝ) (n m : ℕ) (ρ : ℝ) :
    nonCanonicalOddRadialWavefn m₀ ω ℏ a (1 / 2) n m ρ =
      canonicalRadialWavefn m₀ ω ℏ a n (2 * (m : ℤ) + 2) ρ := by
  rw [nonCanonicalOddRadialWavefn_def, nonCanonicalOddRadNorm_def, nonCanonicalOddRadExponent_half,
    canonicalRadialWavefn_def, canonicalRadNorm_def, canonicalLaguerreIndex_def, mul_div_assoc,
    Real.sqrt_mul two_pos.le]; push_cast; ring

/-- At `\gamma = 1/2`, `nonCanonicalEvenRadialWavefn` equals `canonicalRadialWavefn` at `2m`. -/
theorem nonCanonicalEvenRadialWavefn_half (m₀ ω ℏ a : ℝ) (n m : ℕ) (ρ : ℝ) :
    nonCanonicalEvenRadialWavefn m₀ ω ℏ a (1 / 2) n m ρ =
      canonicalRadialWavefn m₀ ω ℏ a n (2 * (m : ℤ)) ρ := by
  rw [nonCanonicalEvenRadialWavefn_def, nonCanonicalEvenRadNorm_def,
    nonCanonicalEvenRadExponent_half, canonicalRadialWavefn_def, canonicalRadNorm_def,
    canonicalLaguerreIndex_def, mul_div_assoc, Real.sqrt_mul two_pos.le]; push_cast; ring

private lemma continuous_nonCanonicalRadExp {f : ℝ → ℝ} (a : ℝ) (m : ℕ) (s c₀ : ℝ)
    (hf : ∀ γ, f γ = Real.sqrt ((2 * (γ + (m : ℝ)) + c₀) ^ 2 + a ^ 2 / 4 + s * (2 * γ - 1) * a)) :
    Continuous f := by
  rw [funext hf]
  exact Real.continuous_sqrt.comp (((((continuous_const.mul (continuous_id.add
    continuous_const)).add continuous_const).pow 2).add continuous_const).add
    ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).mul
      continuous_const))
private lemma tendsto_paramTotalEnergy_half {m₀ ω ℏ a κ_z : ℝ} {n : ℕ} {m : ℤ} {E : ℝ → ℝ}
    (s : ℝ → ℝ) (m' : ℕ) (s_sgn c₀ : ℝ) (hs : ∀ γ, s γ = Real.sqrt ((2 * (γ + (m' : ℝ)) + c₀) ^ 2
      + a ^ 2 / 4 + s_sgn * (2 * γ - 1) * a)) (hE : ∀ γ, E γ = ℏ * ω * (a + 1) * (2 * (n : ℝ) +
      1 + s γ / (a + 1)) + axialEnergy m₀ ℏ κ_z)
    (h_half : E (1 / 2) = canonicalTotalEnergy m₀ ω ℏ a n m κ_z) :
    Tendsto E (𝓝 (1 / 2)) (𝓝 (canonicalTotalEnergy m₀ ω ℏ a n m κ_z)) := by
  rw [← h_half, funext hE]
  exact ((continuous_const.mul (continuous_const.add ((continuous_nonCanonicalRadExp a m' s_sgn c₀
    hs).div_const _))).add continuous_const).continuousAt.tendsto
private lemma tendsto_paramRadialWavefn_half {m₀ ω ℏ a ρ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hℏ : 0 < ℏ) (ha : -1 < a) (hρ : 0 < ρ) {n : ℕ} {m : ℤ} {P : ℝ → ℝ}
    (s : ℝ → ℝ) (m' : ℕ) (s_sgn c₀ : ℝ) (hs : ∀ γ, s γ = Real.sqrt ((2 * (γ + (m' : ℝ)) + c₀) ^ 2
      + a ^ 2 / 4 + s_sgn * (2 * γ - 1) * a)) (hs0 : 0 ≤ s (1 / 2)) (hP : ∀ γ, P γ =
      radialLaguerreFn m₀ ω ℏ a (paramRadNorm m₀ ω ℏ a (s γ) n) (s γ) n ρ)
    (h_half : P (1 / 2) = canonicalRadialWavefn m₀ ω ℏ a n m ρ) :
    Tendsto P (𝓝 (1 / 2)) (𝓝 (canonicalRadialWavefn m₀ ω ℏ a n m ρ)) := by
  rw [← h_half, funext hP]
  exact (continuousAt_paramRadialWavefn hm₀ hω hℏ hρ continuousAt_const
    (continuous_nonCanonicalRadExp a m' s_sgn c₀ hs).continuousAt ha hs0 n).tendsto

/-- Canonical energy limit as `\gamma \to 1/2` for the odd non-canonical sector. -/
theorem tendsto_nonCanonicalOddTotalEnergy_half (m₀ ω ℏ a : ℝ) (n m : ℕ) (κ_z : ℝ) :
    Tendsto (fun γ : ℝ ↦ nonCanonicalOddTotalEnergy m₀ ω ℏ a γ n m κ_z) (𝓝 (1 / 2))
      (𝓝 (canonicalTotalEnergy m₀ ω ℏ a n (2 * (m : ℤ) + 2) κ_z)) :=
  tendsto_paramTotalEnergy_half (fun γ ↦ nonCanonicalOddRadExponent a γ m) m 1 1
    (fun γ ↦ by rw [nonCanonicalOddRadExponent_def, nonCanonicalOddQuantumNum_def]; ring_nf)
    (fun γ ↦ by rw [nonCanonicalOddTotalEnergy_def, nonCanonicalOddEnergy_def])
    (nonCanonicalOddTotalEnergy_half m₀ ω ℏ a n m κ_z)

/-- Canonical energy limit as `\gamma \to 1/2` for the even non-canonical sector. -/
theorem tendsto_nonCanonicalEvenTotalEnergy_half (m₀ ω ℏ a : ℝ) (n m : ℕ) (κ_z : ℝ) :
    Tendsto (fun γ : ℝ ↦ nonCanonicalEvenTotalEnergy m₀ ω ℏ a γ n m κ_z) (𝓝 (1 / 2))
      (𝓝 (canonicalTotalEnergy m₀ ω ℏ a n (2 * (m : ℤ)) κ_z)) :=
  tendsto_paramTotalEnergy_half (fun γ ↦ nonCanonicalEvenRadExponent a γ m) m (-1) (-1)
    (fun γ ↦ by rw [nonCanonicalEvenRadExponent_def, nonCanonicalEvenQuantumNum_def]; ring_nf)
    (fun γ ↦ by rw [nonCanonicalEvenTotalEnergy_def, nonCanonicalEvenEnergy_def])
    (nonCanonicalEvenTotalEnergy_half m₀ ω ℏ a n m κ_z)

/-- Canonical radial wavefunction limit as `\gamma \to 1/2` for the odd non-canonical sector. -/
theorem tendsto_nonCanonicalOddRadialWavefn_half {m₀ ω ℏ a ρ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hℏ : 0 < ℏ) (ha : -1 < a) (hρ : 0 < ρ) (n m : ℕ) :
    Tendsto (fun γ : ℝ ↦ nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m ρ) (𝓝 (1 / 2))
      (𝓝 (canonicalRadialWavefn m₀ ω ℏ a n (2 * (m : ℤ) + 2) ρ)) :=
  tendsto_paramRadialWavefn_half hm₀ hω hℏ ha hρ (fun γ ↦ nonCanonicalOddRadExponent a γ m) m 1 1
    (fun γ ↦ by rw [nonCanonicalOddRadExponent_def, nonCanonicalOddQuantumNum_def]; ring_nf)
    (nonCanonicalOddRadExponent_nonneg a (1 / 2) m)
    (fun γ ↦ by rw [nonCanonicalOddRadialWavefn_def, radialLaguerreFn_def, paramRadNorm,
      nonCanonicalOddRadNorm_def, mul_div_assoc, Real.sqrt_mul two_pos.le]; ring)
    (nonCanonicalOddRadialWavefn_half m₀ ω ℏ a n m ρ)

/-- Canonical radial wavefunction limit as `\gamma \to 1/2` for the even non-canonical sector. -/
theorem tendsto_nonCanonicalEvenRadialWavefn_half {m₀ ω ℏ a ρ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hℏ : 0 < ℏ) (ha : -1 < a) (hρ : 0 < ρ) (n m : ℕ) :
    Tendsto (fun γ : ℝ ↦ nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m ρ) (𝓝 (1 / 2))
      (𝓝 (canonicalRadialWavefn m₀ ω ℏ a n (2 * (m : ℤ)) ρ)) :=
  tendsto_paramRadialWavefn_half hm₀ hω hℏ ha hρ (fun γ ↦ nonCanonicalEvenRadExponent a γ m) m
    (-1) (-1) (fun γ ↦ by
      rw [nonCanonicalEvenRadExponent_def, nonCanonicalEvenQuantumNum_def]; ring_nf)
    (nonCanonicalEvenRadExponent_nonneg a (1 / 2) m)
    (fun γ ↦ by rw [nonCanonicalEvenRadialWavefn_def, radialLaguerreFn_def, paramRadNorm,
      nonCanonicalEvenRadNorm_def, mul_div_assoc, Real.sqrt_mul two_pos.le]; ring)
    (nonCanonicalEvenRadialWavefn_half m₀ ω ℏ a n m ρ)
end NonCanonicalLimits

section JointPhysicsWitnesses
/-- Positivity and domain verification at `(1, 1, 1, 2, 3/2, 1, 2)`. -/
theorem joint_physics_parameters_valid :
    0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ (-1 : ℝ) < 2 ∧ (1 / 2 : ℝ) < 3 / 2 ∧
      ((1 : ℝ), (2 : ℝ)) ≠ (0, 0) ∧ (1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 := by norm_num

/-- Joint 3D Schrödinger PDE witness at `(1, 1, 1, 2, 3/2, 1, 2, 1, 1, 2, 0)`. -/
theorem joint_physics_3d_schrodinger_witness :
    vonRoosCanHamiltonian3D 1 1 1 2 (canonicalWavefn3DCart 1 1 1 2 1 (2 : ℤ) 1) 1 2 0 =
        (canonicalTotalEnergy 1 1 1 2 1 (2 : ℤ) 1 : ℂ) *
          canonicalWavefn3DCart 1 1 1 2 1 (2 : ℤ) 1 (1, 2, 0) ∧
      vonRoosNonCanHamiltonian3D 1 1 1 2 (3 / 2) (nonCanonicalEvenWavefn3DCart 1 1 1 2 (3 / 2) 1 2
          1) 1 2 0 = (nonCanonicalEvenTotalEnergy 1 1 1 2 (3 / 2) 1 2 1 : ℂ) *
          nonCanonicalEvenWavefn3DCart 1 1 1 2 (3 / 2) 1 2 1 (1, 2, 0) ∧
      vonRoosNonCanHamiltonian3D 1 1 1 2 (3 / 2) (nonCanonicalOddWavefn3DCart 1 1 1 2 (3 / 2) 1 2
          1) 1 2 0 = (nonCanonicalOddTotalEnergy 1 1 1 2 (3 / 2) 1 2 1 : ℂ) *
          nonCanonicalOddWavefn3DCart 1 1 1 2 (3 / 2) 1 2 1 (1, 2, 0) := by
  have h1 : (0 : ℝ) < 1 := one_pos; have ha : (-1 : ℝ) < 2 := by norm_num
  have hγ : (1 / 2 : ℝ) ≤ 3 / 2 := by norm_num
  exact ⟨vonRoosCanHamiltonian3D_canonicalWavefn3DCart h1 h1 h1 ha 1 2 1 (by norm_num) 0,
    nonCanonicalEvenWavefn3DCart_schrodinger h1 h1 h1 ha hγ (by norm_num) (by norm_num) 1 2,
    nonCanonicalOddWavefn3DCart_schrodinger h1 h1 h1 ha hγ (by norm_num) (by norm_num) 1 2⟩

/-- Joint 2D `L^2(\mathbb{R}^2)` orthonormality witness at `(1, 1, 1, 2, 3/2)`. -/
theorem joint_physics_noncanonical_orthogonality_witness :
    (∫ p : ℝ × ℝ, star (nonCanonicalEvenWavefn2DCart 1 1 1 2 (3 / 2) 1 2 p) *
        nonCanonicalEvenWavefn2DCart 1 1 1 2 (3 / 2) 1 2 p = 1) ∧
      (∫ p : ℝ × ℝ, star (nonCanonicalEvenWavefn2DCart 1 1 1 2 (3 / 2) 1 2 p) *
        nonCanonicalEvenWavefn2DCart 1 1 1 2 (3 / 2) 0 2 p = 0) ∧
      (∫ p : ℝ × ℝ, star (nonCanonicalOddWavefn2DCart 1 1 1 2 (3 / 2) 1 2 p) *
        nonCanonicalOddWavefn2DCart 1 1 1 2 (3 / 2) 1 2 p = 1) ∧
      (∫ p : ℝ × ℝ, star (nonCanonicalOddWavefn2DCart 1 1 1 2 (3 / 2) 1 2 p) *
        nonCanonicalOddWavefn2DCart 1 1 1 2 (3 / 2) 1 1 p = 0) ∧
      (∫ p : ℝ × ℝ, star (nonCanonicalEvenWavefn2DCart 1 1 1 2 (3 / 2) 1 2 p) *
        nonCanonicalOddWavefn2DCart 1 1 1 2 (3 / 2) 1 2 p = 0) := by
  have h1 : (0 : ℝ) < 1 := one_pos; have ha : (-1 : ℝ) < 2 := by norm_num
  have hγ : (1 / 2 : ℝ) < 3 / 2 := by norm_num
  exact ⟨by simpa using integral_nonCanonicalEvenWavefn2DCart_mul h1 h1 h1 ha hγ 1 1 2 2,
    by simpa using integral_nonCanonicalEvenWavefn2DCart_mul h1 h1 h1 ha hγ 1 0 2 2,
    by simpa using integral_nonCanonicalOddWavefn2DCart_mul h1 h1 h1 ha hγ.le 1 1 2 2,
    by simpa using integral_nonCanonicalOddWavefn2DCart_mul h1 h1 h1 ha hγ.le 1 1 2 1,
    integral_nonCanonicalEvenWavefn2DCart_mul_odd hγ 1 1 2 2⟩

private lemma witness_rad_ne {C x : ℝ} (hC : 0 < C) (hx : x < 100) :
    C * Real.sqrt ((1 : ℝ) ^ 2 + 2 ^ 2) ^ ((2 : ℝ) + Real.sqrt x) * Real.exp (-((lambda0 1 1 1) ^
        ((2 : ℝ) * (2 + 1)) / ((2 : ℝ) * (2 + 1)) * Real.sqrt ((1 : ℝ) ^ 2 + 2 ^ 2) ^
        ((2 : ℝ) * (2 + 1)))) * (Polynomial.genLaguerre ℝ (Real.sqrt x / ((2 : ℝ) + 1)) 1).eval
        ((lambda0 1 1 1) ^ ((2 : ℝ) * (2 + 1)) / ((2 : ℝ) + 1) * Real.sqrt ((1 : ℝ) ^ 2 + 2 ^ 2) ^
          ((2 : ℝ) * (2 + 1))) ≠ 0 := by
  have harg : lambda0 1 1 1 ^ ((2 : ℝ) * (2 + 1)) / ((2 : ℝ) + 1) * Real.sqrt 5 ^
      ((2 : ℝ) * (2 + 1)) = 125 / 3 := by
    rw [show lambda0 1 1 1 = 1 by rw [lambda0_def]; norm_num, Real.one_rpow, show (2 : ℝ) * (2 + 1)
      = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hs : Real.sqrt x < 10 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  rw [show (1 : ℝ) ^ 2 + 2 ^ 2 = 5 by norm_num, harg, Polynomial.genLaguerre_one]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hC.ne' (Real.rpow_pos_of_pos
    (Real.sqrt_pos.mpr (by norm_num)) _).ne') (Real.exp_pos _).ne') (by linarith)
private lemma axialWavefn_one_zero_ne : axialWavefn 1 0 ≠ 0 := by
  rw [axialWavefn_def]; simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
private lemma witness_ang_factor_ne {p q : ℝ} {k : ℕ} (hq : q = 1 ∨ q = 2) (c : ℝ) (hc : 0 < c) :
    2 ^ p * 1 * Real.Gamma q * Real.sqrt (c / (Real.pi * Real.Gamma ((k : ℝ) + 1))) *
        (1 - (((1 : ℝ) ^ 2 - 2 ^ 2) / (1 ^ 2 + 2 ^ 2)) ^ 2) ^ (q / 2) *
        (Polynomial.gegenbauerPoly ℝ q 2).eval (((1 : ℝ) ^ 2 - 2 ^ 2) / (1 ^ 2 + 2 ^ 2)) ≠ 0 := by
  have hgam_k : 0 < Real.Gamma ((k : ℝ) + 1) := by
    rw [Real.Gamma_nat_eq_factorial]; exact Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hgam_q : Real.Gamma q ≠ 0 := by
    rcases hq with rfl | rfl
    · rw [show (1 : ℝ) = ((0 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    · rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hgeg : (Polynomial.gegenbauerPoly ℝ q 2).eval
      (((1 : ℝ) ^ 2 - 2 ^ 2) / (1 ^ 2 + 2 ^ 2)) ≠ 0 := by
    rcases hq with rfl | rfl <;> (rw [Polynomial.gegenbauerPoly_add_two ℝ _ 0,
      Polynomial.gegenbauerPoly_one ℝ _, Polynomial.gegenbauerPoly_zero ℝ _]; norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos
    two_pos _).ne' one_ne_zero) hgam_q) (Real.sqrt_pos.mpr (div_pos hc (mul_pos Real.pi_pos
      hgam_k))).ne') (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) <
      1 - (((1 : ℝ) ^ 2 - 2 ^ 2) / (1 ^ 2 + 2 ^ 2)) ^ 2) _).ne') hgeg

/-- Simultaneous non-vanishing at `(1, 2, 0)` and strict energy non-degeneracy. -/
theorem joint_physics_nonvanishing_and_nondegeneracy_witness :
    canonicalWavefn3DCart 1 1 1 2 1 (2 : ℤ) 1 (1, 2, 0) ≠ 0 ∧
      nonCanonicalEvenWavefn3DCart 1 1 1 2 (3 / 2) 1 2 1 (1, 2, 0) ≠ 0 ∧
      nonCanonicalOddWavefn3DCart 1 1 1 2 (3 / 2) 1 2 1 (1, 2, 0) ≠ 0 ∧
      0 < canonicalTotalEnergy 1 1 1 2 1 (2 : ℤ) 1 ∧ canonicalTotalEnergy 1 1 1 2 1 (2 : ℤ) 1 <
        nonCanonicalEvenTotalEnergy 1 1 1 2 (3 / 2) 1 2 1 ∧ nonCanonicalEvenTotalEnergy 1 1 1 2
        (3 / 2) 1 2 1 < nonCanonicalOddTotalEnergy 1 1 1 2 (3 / 2) 1 2 1 ∧
      canonicalTotalEnergy 1 1 1 2 0 (2 : ℤ) 1 < canonicalTotalEnergy 1 1 1 2 1 (2 : ℤ) 1 := by
  have ha : (-1 : ℝ) < 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [canonicalWavefn3DCart_def, canonicalWavefn2DCart_def, canonicalRadialWavefn_def,
      canonicalLaguerreIndex_def, canonicalAngularCart_def]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (witness_rad_ne
      (canonicalRadNorm_pos one_pos one_pos one_pos ha 1 2) (by norm_num))) (mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr
        (by positivity)).ne')) (zpow_ne_zero 2 (fun hz ↦ by simpa using congrArg Complex.re hz)))
      (zpow_ne_zero (-2) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))))
      axialWavefn_one_zero_ne
  · rw [nonCanonicalEvenWavefn3DCart_def, nonCanonicalEvenWavefn2DCart_def,
      nonCanonicalEvenRadialWavefn_def, nonCanonicalEvenRadExponent_def,
      nonCanonicalEvenQuantumNum_def]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (witness_rad_ne
      (nonCanonicalEvenRadNorm_pos one_pos one_pos one_pos ha 1 2) (by norm_num)) ?_))
      axialWavefn_one_zero_ne
    have hw := witness_ang_factor_ne (p := (3 / 2 : ℝ) - 3 / 2) (q := 1) (k := 3) (Or.inl rfl)
      (((2 : ℕ) + (3 / 2 : ℝ) - 1 / 2) * (2 ! : ℝ)) (by norm_num [Nat.factorial])
    rw [show (if 0 ≤ (1 : ℝ) * 2 then (1 : ℝ) else (-1 : ℝ) ^ 2) = 1 by norm_num, show (3 / 2 : ℝ)
      - 1 / 2 = 1 by norm_num, show ((2 : ℕ) : ℝ) + 2 * (3 / 2 : ℝ) - 1 = ((3 : ℕ) : ℝ) + 1 by
      norm_num]; exact hw
  · rw [nonCanonicalOddWavefn3DCart_def, nonCanonicalOddWavefn2DCart_def,
      nonCanonicalOddRadialWavefn_def, nonCanonicalOddRadExponent_def,
      nonCanonicalOddQuantumNum_def]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (witness_rad_ne
      (nonCanonicalOddRadNorm_pos one_pos one_pos one_pos ha 1 2) (by norm_num)) ?_))
      axialWavefn_one_zero_ne
    have hw := witness_ang_factor_ne (p := (3 / 2 : ℝ) - 1 / 2) (q := 2) (k := 5) (Or.inr rfl)
      (((2 : ℕ) + (3 / 2 : ℝ) + 1 / 2) * (2 ! : ℝ)) (by norm_num [Nat.factorial])
    rw [show (if 0 ≤ (2 : ℝ) then (1 : ℝ) else -1) * (if 0 ≤ (1 : ℝ) * 2 then 1 else (-1 : ℝ) ^ 2)
      = 1 by norm_num, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, show ((2 : ℕ) : ℝ) + 2 *
      (3 / 2 : ℝ) + 1 = ((5 : ℕ) : ℝ) + 1 by norm_num]; exact hw
  · rw [canonicalTotalEnergy_def, canonicalEnergy_def, canonicalLaguerreIndex_def, axialEnergy_def]
    have := Real.sqrt_nonneg (((2 : ℤ) : ℝ) ^ 2 + 2 ^ 2 / 4); norm_num; linarith
  · rw [canonicalTotalEnergy_def, canonicalEnergy_def, canonicalLaguerreIndex_def,
      nonCanonicalEvenTotalEnergy_def, nonCanonicalEvenEnergy_def, nonCanonicalEvenRadExponent_def,
      nonCanonicalEvenQuantumNum_def]
    have := Real.sqrt_lt_sqrt (by positivity) (show (((2 : ℤ) : ℝ) ^ 2 + 2 ^ 2 / 4) < (2 *
      ((3 / 2 : ℝ) + (2 : ℕ)) - 1) ^ 2 + 2 ^ 2 / 4 - (2 * (3 / 2 : ℝ) - 1) * 2 by norm_num)
    linarith
  · rw [nonCanonicalEvenTotalEnergy_def, nonCanonicalEvenEnergy_def,
      nonCanonicalEvenRadExponent_def, nonCanonicalEvenQuantumNum_def,
      nonCanonicalOddTotalEnergy_def, nonCanonicalOddEnergy_def, nonCanonicalOddRadExponent_def,
      nonCanonicalOddQuantumNum_def]
    have := Real.sqrt_lt_sqrt (by positivity) (show (2 * ((3 / 2 : ℝ) + (2 : ℕ)) - 1) ^ 2 + 2 ^ 2
      / 4 - (2 * (3 / 2 : ℝ) - 1) * 2 < (2 * ((3 / 2 : ℝ) + (2 : ℕ)) + 1) ^ 2 + 2 ^ 2 / 4 +
      (2 * (3 / 2 : ℝ) - 1) * 2 by norm_num); linarith
  · have := canonicalTotalEnergy_succ_sub 1 1 1 2 0 (2 : ℤ) 1; linarith
end JointPhysicsWitnesses

end Papers.arxiv_2605_08986
