module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.SphericalOrthogonality

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified-Measure Integrability, Orthogonality, and Positivity of Wave Functions

Formalizes modified-measure integrability, radial-angular polar factorization, mutual
orthogonality, and positivity / non-degeneracy of the stationary Calogero--Coulomb wave
functions `\Psi_{m,k}`, `\Psi^{\mathrm{sym}}_{k_r; k}`, and `\Psi^{\mathrm{sym}}_{k_1\dots k_N}`
under `\langle \psi_1 | \psi_2 \rangle = \int r^{-1} \psi_1^*(x) \psi_2(x) d^N x`
(`\eqref{measure}`, `\eqref{psik'}`, `\eqref{psik'sym}`,
`dynCoul-archiv-final.tex:1035--1038, 1256--1265`).

## Main declarations

- `integrable_modInner_waveFun`, `integrable_modInner_symWaveFun`,
  `integrable_modInner_symWaveFunIndexed`: Modified-measure integrability for `2 ≤ N`, `0 ≤ g`,
  `E < 0`.
- `modInner_waveFun_eq_mul_of_sum_eq`, `modInner_symWaveFun_eq_mul_of_deg_eq`: Radial Laguerre
  norm factored against the unit-sphere angular inner product for equal orbital quantum numbers.
- `modInner_waveFun_eq_zero_of_ne`, `modInner_symWaveFun_eq_zero_of_ne`,
  `modInner_symWaveFunIndexed_eq_zero_of_ne`: Orthogonality for distinct orbital or radial quantum
  numbers (`\langle \Psi_{m,k} | \Psi_{m',k'} \rangle = \mathrm{const}\cdot \delta_{ll'}
  \delta_{kk'}`).
- `waveFun_ne_zero_of_angHarmFun_ne_zero`, `symWaveFun_ne_zero_of_symAngHarmFun_ne_zero`,
  `modInner_waveFun_self_pos_of_ne_zero`, `modInner_waveFun_ground_pos`,
  `modInner_symWaveFun_self_pos_of_ne_zero`, `modInner_symWaveFun_ground_pos`,
  `modInner_symWaveFunIndexed_self_pos_of_ne_zero`, `modInner_symWaveFunIndexed_ground_pos`:
  Non-degeneracy and strict positivity on nonvanishing stationary states and the full ground
  multiplet.

## Source correspondence

- `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`), Section 3.1 (`\eqref{measure}`), Section 5.1
  (`1035--1038`, `\eqref{psik'}`, `\eqref{psik'sym}`), and Section 5.2 (`1256--1265`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2603_21325
public section

open scoped ContDiff RealInnerProductSpace Topology
open MeasureTheory

/-! ### Uniform Unit-Sphere Bounds for Deformed Harmonics -/

private lemma norm_bound_of_unitSphere {N : ℕ} {g : ℝ} (hg : 0 ≤ g) (A H : RegFun N)
    (P : MvPolynomial (Fin N) ℂ) (hH : H = mvPolyRegFun N P)
    (hunit : ∀ {x : EuclideanSpace ℝ (Fin N)}, x ∈ regDomain N →
      A.extend x = (calogeroJastrowFun N g * H).extend (‖x‖⁻¹ • x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : EuclideanSpace ℝ (Fin N), ‖A.extend x‖ ≤ B := by
  obtain ⟨Cp, dp, hCp0, hCp⟩ := mvPoly_norm_bound P
  refine ⟨2 ^ (N * N * Nat.ceil g) * 2 ^ (N * N * Nat.ceil g) * Cp * 2 ^ dp, by positivity,
    fun x ↦ ?_⟩
  by_cases hx : x ∈ regDomain N
  · have hnp : 0 < ‖x‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1
    let u : EuclideanSpace ℝ (Fin N) := ‖x‖⁻¹ • x
    have hu_mem : u ∈ regDomain N := mem_regDomain_smul hx (inv_ne_zero hnp.ne')
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnp.le), inv_mul_cancel₀ hnp.ne']
    rw [hunit hx, RegFun.extend_mul, hH, mvPolyRegFun_apply_of_mem P hu_mem, norm_mul]
    have hJ := calogeroJastrowFun_norm_le hg u
    have hP := hCp u
    rw [hu_norm] at hJ hP
    norm_num at hJ hP
    calc ‖(calogeroJastrowFun N g).extend u‖ * ‖MvPolynomial.eval (fun k ↦ (u k : ℂ)) P‖
        ≤ (2 ^ (N * N * Nat.ceil g) * 2 ^ (N * N * Nat.ceil g)) * (Cp * 2 ^ dp) := by gcongr
      _ = 2 ^ (N * N * Nat.ceil g) * 2 ^ (N * N * Nat.ceil g) * Cp * 2 ^ dp := by ring
  · rw [RegFun.extend_apply_of_notMem A hx, norm_zero]; positivity

private lemma exists_norm_bound_angHarmFun {N : ℕ} {g : ℝ} (hg : 0 ≤ g) (m : Fin N → ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : EuclideanSpace ℝ (Fin N), ‖(angHarmFun N g m).extend x‖ ≤ B := by
  obtain ⟨P, _, hP⟩ := deformedHarmonicFun_eq_mvPolyRegFun N g m
  exact norm_bound_of_unitSphere hg (angHarmFun N g m) (deformedHarmonicFun N g m) P hP
    (fun hx ↦ angHarmFun_eq_unitSphere g m hx)

private lemma exists_norm_bound_symAngHarmFun {N : ℕ} {g : ℝ} (hg : 0 ≤ g) (k : Fin N → ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : EuclideanSpace ℝ (Fin N), ‖(symAngHarmFun N g k).extend x‖ ≤ B := by
  obtain ⟨P, _, _, hP⟩ := symDeformedHarmonicFun_eq_mvPolyRegFun N g k
  exact norm_bound_of_unitSphere hg (symAngHarmFun N g k) (symDeformedHarmonicFun N g k) P hP
    (fun hx ↦ symAngHarmFun_eq_unitSphere g k hx)

/-! ### General Integrability and Polar Factorization Helpers -/

private lemma calogeroCoupling_nonneg {N : ℕ} (hN : 1 ≤ N) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ calogeroCoupling N g := by
  rw [calogeroCoupling_def]
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  positivity

private lemma alphaQuantum_twice_gt_neg_one {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    (l : ℕ) : -1 < 2 * alphaQuantum N g l := by
  have hc : 0 ≤ calogeroCoupling N g := calogeroCoupling_nonneg (by omega) hg
  rw [alphaQuantum_def]
  linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN, Nat.cast_nonneg (α := ℝ) l]

private lemma integrable_modInner_radial_ang {N : ℕ} (hN : 2 ≤ N) {κ : ℝ} (hκ : 0 < κ)
    {β₁ β₂ a₁ a₂ : ℝ} (hsum : -1 < (N : ℝ) - 2 + β₁ + β₂) (k₁ k₂ : ℕ)
    {A₁ A₂ : RegFun N}
    (hB₁ : ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ x : EuclideanSpace ℝ (Fin N), ‖A₁.extend x‖ ≤ B₁)
    (hB₂ : ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ x : EuclideanSpace ℝ (Fin N), ‖A₂.extend x‖ ≤ B₂) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((‖x‖⁻¹ : ℝ) : ℂ) * star ((radialModeFun κ β₁ a₁ k₁ N * A₁).extend x) *
        (radialModeFun κ β₂ a₂ k₂ N * A₂).extend x) := by
  rcases hB₁ with ⟨B₁, hB₁0, hB₁⟩
  rcases hB₂ with ⟨B₂, hB₂0, hB₂⟩
  let P : Polynomial ℝ :=
    Polynomial.genLaguerre ℝ a₁ k₁ * Polynomial.genLaguerre ℝ a₂ k₂
  let radB : ℝ → ℝ := fun r ↦
    B₁ * B₂ * (2 * κ) * (|P.eval (2 * κ * r)| *
      ((2 * κ * r) ^ (β₁ + β₂ - 1) * Real.exp (-(2 * κ * r))))
  let F : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦
    ((‖x‖⁻¹ : ℝ) : ℂ) * star ((radialModeFun κ β₁ a₁ k₁ N * A₁).extend x) *
      (radialModeFun κ β₂ a₂ k₂ N * A₂).extend x
  have hmeasF : AEStronglyMeasurable F volume := by
    have hinv : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ((‖x‖⁻¹ : ℝ) : ℂ))
        (regDomain N) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuous_norm.continuousOn.inv₀ fun _ hx ↦
          (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne')
    have hcont : ContinuousOn F (regDomain N) :=
      (hinv.mul (continuous_star.comp_continuousOn
        (radialModeFun κ β₁ a₁ k₁ N * A₁).contDiffOn_extend.continuousOn)).mul
        (radialModeFun κ β₂ a₂ k₂ N * A₂).contDiffOn_extend.continuousOn
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_regDomain (by omega))]
    exact hcont.aestronglyMeasurable (isOpen_regDomain N).measurableSet
  refine ⟨hmeasF, ?_⟩
  rw [HasFiniteIntegral]
  have hbd : ∀ x : EuclideanSpace ℝ (Fin N), ‖F x‖ ≤ radB ‖x‖ := fun x ↦ by
    by_cases hx : x ∈ regDomain N
    · have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1
      have h2κ : 0 < 2 * κ := by positivity
      have hρ0 : 0 < 2 * κ * ‖x‖ := mul_pos h2κ hr0
      have hrpow_id : ‖x‖⁻¹ * (2 * κ * ‖x‖) ^ β₁ * (2 * κ * ‖x‖) ^ β₂ =
          (2 * κ) * (2 * κ * ‖x‖) ^ (β₁ + β₂ - 1) := by
        calc ‖x‖⁻¹ * (2 * κ * ‖x‖) ^ β₁ * (2 * κ * ‖x‖) ^ β₂
            = ((2 * κ) * (2 * κ * ‖x‖)⁻¹) *
                ((2 * κ * ‖x‖) ^ β₁ * (2 * κ * ‖x‖) ^ β₂) := by
              field_simp [h2κ.ne', hr0.ne']
          _ = (2 * κ) * ((2 * κ * ‖x‖) ^ (-1 : ℝ) * (2 * κ * ‖x‖) ^ (β₁ + β₂)) := by
              rw [Real.rpow_neg_one, Real.rpow_add hρ0]; ring
          _ = (2 * κ) * (2 * κ * ‖x‖) ^ (β₁ + β₂ - 1) := by
              rw [← Real.rpow_add hρ0]; congr 2; ring
      have hexp_id : Real.exp (-(κ * ‖x‖)) * Real.exp (-(κ * ‖x‖)) =
          Real.exp (-(2 * κ * ‖x‖)) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
        (norm_nonneg x)), norm_star, RegFun.extend_mul, RegFun.extend_mul, norm_mul, norm_mul,
        radialModeFun_apply_of_mem _ _ _ _ _ hx, radialModeFun_apply_of_mem _ _ _ _ _ hx,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_nonneg (Real.rpow_nonneg hρ0.le _),
        abs_of_nonneg (Real.exp_pos _).le]
      have hP_eval : |(Polynomial.genLaguerre ℝ a₁ k₁).eval (2 * κ * ‖x‖)| *
            |(Polynomial.genLaguerre ℝ a₂ k₂).eval (2 * κ * ‖x‖)| = |P.eval (2 * κ * ‖x‖)| := by
        dsimp [P]; rw [Polynomial.eval_mul, abs_mul]
      have hA1 := hB₁ x
      have hA2 := hB₂ x
      calc ‖x‖⁻¹ * ((2 * κ * ‖x‖) ^ β₁ * Real.exp (-(κ * ‖x‖)) *
              |(Polynomial.genLaguerre ℝ a₁ k₁).eval (2 * κ * ‖x‖)| * ‖A₁.extend x‖) *
            ((2 * κ * ‖x‖) ^ β₂ * Real.exp (-(κ * ‖x‖)) *
              |(Polynomial.genLaguerre ℝ a₂ k₂).eval (2 * κ * ‖x‖)| * ‖A₂.extend x‖)
          ≤ ‖x‖⁻¹ * ((2 * κ * ‖x‖) ^ β₁ * Real.exp (-(κ * ‖x‖)) *
              |(Polynomial.genLaguerre ℝ a₁ k₁).eval (2 * κ * ‖x‖)| * B₁) *
            ((2 * κ * ‖x‖) ^ β₂ * Real.exp (-(κ * ‖x‖)) *
              |(Polynomial.genLaguerre ℝ a₂ k₂).eval (2 * κ * ‖x‖)| * B₂) := by
            gcongr
        _ = B₁ * B₂ * (‖x‖⁻¹ * (2 * κ * ‖x‖) ^ β₁ * (2 * κ * ‖x‖) ^ β₂) *
              ((|(Polynomial.genLaguerre ℝ a₁ k₁).eval (2 * κ * ‖x‖)| *
                |(Polynomial.genLaguerre ℝ a₂ k₂).eval (2 * κ * ‖x‖)|) *
                (Real.exp (-(κ * ‖x‖)) * Real.exp (-(κ * ‖x‖)))) := by
            ring
        _ = radB ‖x‖ := by
            rw [hrpow_id, hP_eval, hexp_id]; dsimp [radB]; ring
    · dsimp only [F]
      rw [RegFun.extend_apply_of_notMem (radialModeFun κ β₂ a₂ k₂ N * A₂) hx, mul_zero, norm_zero]
      dsimp [radB]
      exact mul_nonneg (mul_nonneg (mul_nonneg hB₁0 hB₂0) (by positivity))
        (mul_nonneg (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.exp_pos _).le))
  have hmono : (∫⁻ x : EuclideanSpace ℝ (Fin N), ‖F x‖ₑ) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (radB ‖x‖) := by
    refine lintegral_mono fun x ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hbd x)
  refine lt_of_le_of_lt hmono ?_
  have hradB_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal (radB ‖x‖)) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ 2 * κ * ‖x‖) :=
      continuous_const.mul continuous_norm
    exact measurable_const.mul ((P.continuous.comp hlin).abs.measurable.mul
      ((hlin.measurable.pow measurable_const).mul
        (Real.continuous_exp.comp hlin.neg).measurable))
  rcases nonempty_regDomain (by omega : 1 ≤ N) with ⟨x₀, hx₀⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨x₀, 0, (mem_regDomain_iff.mp hx₀).1⟩⟩
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hradB_meas]
  let α : ℝ := (N : ℝ) - 2 + β₁ + β₂
  have hP_int : IntegrableOn (fun ρ : ℝ ↦ |P.eval ρ| * (ρ ^ α * Real.exp (-ρ))) (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun ρ : ℝ ↦ ‖P.eval ρ * (ρ ^ α * Real.exp (-ρ))‖) (Set.Ioi 0) :=
      (Polynomial.integrableOn_poly_mul_laguerreWeight hsum P).norm
    refine hbase.congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _)
      (Real.exp_pos _).le)]
  have hcomp_int : IntegrableOn
      (fun r : ℝ ↦ B₁ * B₂ * (2 * κ) ^ (2 - (N : ℝ)) *
        (|P.eval (2 * κ * r)| * ((2 * κ * r) ^ α * Real.exp (-(2 * κ * r))))) (Set.Ioi 0) := by
    have h0 := (integrableOn_Ioi_comp_mul_left_iff (fun ρ ↦ |P.eval ρ| *
      (ρ ^ α * Real.exp (-ρ))) 0 (by positivity : 0 < 2 * κ)).mpr (by simpa using hP_int)
    exact h0.const_mul (B₁ * B₂ * (2 * κ) ^ (2 - (N : ℝ)))
  have hsph_eq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ
          (EuclideanSpace ℝ (Fin N)) - 1)) *
          ENNReal.ofReal (radB ‖r • (u : EuclideanSpace ℝ (Fin N))‖)) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (B₁ * B₂ * (2 * κ) ^ (2 - (N : ℝ)) *
          (|P.eval (2 * κ * r)| * ((2 * κ * r) ^ α * Real.exp (-(2 * κ * r))))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin N))‖ = 1 := by simp
    have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin N))‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hu1, mul_one]
    have h2κ : 0 < 2 * κ := by positivity
    have hρ0 : 0 < 2 * κ * r := mul_pos h2κ hr0
    rw [hnorm, finrank_euclideanSpace_fin, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
    congr 1
    have hpow : r ^ (N - 1) * ((2 * κ) * (2 * κ * r) ^ (β₁ + β₂ - 1)) =
        (2 * κ) ^ (2 - (N : ℝ)) * (2 * κ * r) ^ α := by
      calc r ^ (N - 1) * ((2 * κ) * (2 * κ * r) ^ (β₁ + β₂ - 1))
          = (2 * κ) ^ (1 - (N : ℝ)) * ((2 * κ * r) ^ (N - 1) *
              ((2 * κ) * (2 * κ * r) ^ (β₁ + β₂ - 1))) := by
            rw [mul_pow, ← mul_assoc ((2 * κ) ^ (1 - (N : ℝ))),
              ← mul_assoc ((2 * κ) ^ (1 - (N : ℝ))), ← Real.rpow_natCast (2 * κ) (N - 1),
              ← Real.rpow_add h2κ, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
              show (1 - (N : ℝ)) + ((N : ℝ) - 1) = 0 by ring, Real.rpow_zero, one_mul]
        _ = ((2 * κ) ^ (1 - (N : ℝ)) * (2 * κ) ^ (1 : ℝ)) *
              ((2 * κ * r) ^ ((N - 1 : ℕ) : ℝ) * (2 * κ * r) ^ (β₁ + β₂ - 1)) := by
            rw [Real.rpow_natCast, Real.rpow_one]; ring
        _ = (2 * κ) ^ (2 - (N : ℝ)) * (2 * κ * r) ^ α := by
            rw [← Real.rpow_add h2κ, ← Real.rpow_add hρ0, Nat.cast_sub (by omega : 1 ≤ N),
              Nat.cast_one]
            dsimp [α]; congr 2 <;> ring
    dsimp [radB]
    calc r ^ (N - 1) * (B₁ * B₂ * (2 * κ) * (|P.eval (2 * κ * r)| *
            ((2 * κ * r) ^ (β₁ + β₂ - 1) * Real.exp (-(2 * κ * r)))))
        = B₁ * B₂ * (r ^ (N - 1) * ((2 * κ) * (2 * κ * r) ^ (β₁ + β₂ - 1))) *
            (|P.eval (2 * κ * r)| * Real.exp (-(2 * κ * r))) := by ring
      _ = B₁ * B₂ * (2 * κ) ^ (2 - (N : ℝ)) *
            (|P.eval (2 * κ * r)| * ((2 * κ * r) ^ α * Real.exp (-(2 * κ * r)))) := by
            rw [hpow]; ring
  simp_rw [hsph_eq, lintegral_const]
  have hfin : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (B₁ * B₂ * (2 * κ) ^ (2 - (N : ℝ)) *
      (|P.eval (2 * κ * r)| * ((2 * κ * r) ^ α * Real.exp (-(2 * κ * r)))))) < ⊤ := by
    calc (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (B₁ * B₂ * (2 * κ) ^ (2 - (N : ℝ)) *
            (|P.eval (2 * κ * r)| * ((2 * κ * r) ^ α * Real.exp (-(2 * κ * r))))))
        = ∫⁻ r in Set.Ioi (0 : ℝ), ‖B₁ * B₂ * (2 * κ) ^ (2 - (N : ℝ)) *
            (|P.eval (2 * κ * r)| * ((2 * κ * r) ^ α * Real.exp (-(2 * κ * r))))‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          have h2κ : 0 < 2 * κ := by positivity
          have hρ0 : 0 < 2 * κ * r := mul_pos h2κ hr
          have hnn : 0 ≤ B₁ * B₂ * (2 * κ) ^ (2 - (N : ℝ)) *
              (|P.eval (2 * κ * r)| * ((2 * κ * r) ^ α * Real.exp (-(2 * κ * r)))) :=
            mul_nonneg
              (mul_nonneg (mul_nonneg hB₁0 hB₂0) (Real.rpow_nonneg h2κ.le _))
              (mul_nonneg (abs_nonneg _)
                (mul_nonneg (Real.rpow_nonneg hρ0.le _) (Real.exp_pos _).le))
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
      _ < ⊤ := hcomp_int.hasFiniteIntegral
  exact ENNReal.mul_lt_top hfin (measure_lt_top _ _)

private lemma modInner_radial_ang_factor {N : ℕ} (hN : 2 ≤ N) {g : ℝ}
    {κ : ℝ} {l₁ l₂ k₁ k₂ : ℕ} {A₁ A₂ : RegFun N}
    (hs₁ : ∀ {t : ℝ}, 0 < t → ∀ x, A₁.extend (t • x) = A₁.extend x)
    (hs₂ : ∀ {t : ℝ}, 0 < t → ∀ x, A₂.extend (t • x) = A₂.extend x)
    (hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((‖x‖⁻¹ : ℝ) : ℂ) *
        star ((radialModeFun κ (calogeroCoupling N g + (l₁ : ℝ))
          (2 * alphaQuantum N g l₁) k₁ N * A₁).extend x) *
        (radialModeFun κ (calogeroCoupling N g + (l₂ : ℝ))
          (2 * alphaQuantum N g l₂) k₂ N * A₂).extend x)) :
    modInner N
        (radialModeFun κ (calogeroCoupling N g + (l₁ : ℝ))
          (2 * alphaQuantum N g l₁) k₁ N * A₁)
        (radialModeFun κ (calogeroCoupling N g + (l₂ : ℝ))
          (2 * alphaQuantum N g l₂) k₂ N * A₂) =
      ((∫ r in Set.Ioi (0 : ℝ),
          r ^ ((N : ℝ) - 2) *
            ((2 * κ * r) ^ (calogeroCoupling N g + (l₁ : ℝ)) *
              (2 * κ * r) ^ (calogeroCoupling N g + (l₂ : ℝ)) *
              Real.exp (-(2 * κ * r)) *
              (Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l₁) k₁).eval (2 * κ * r) *
              (Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l₂) k₂).eval (2 * κ * r)) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          star (A₁.extend (u : EuclideanSpace ℝ (Fin N))) *
            A₂.extend (u : EuclideanSpace ℝ (Fin N)) ∂volume.toSphere := by
  let f₁ := radialModeFun κ (calogeroCoupling N g + (l₁ : ℝ))
    (2 * alphaQuantum N g l₁) k₁ N * A₁
  let f₂ := radialModeFun κ (calogeroCoupling N g + (l₂ : ℝ))
    (2 * alphaQuantum N g l₂) k₂ N * A₂
  let Rrad : ℝ → ℝ := fun r ↦
    r ^ ((N : ℝ) - 2) *
      ((2 * κ * r) ^ (calogeroCoupling N g + (l₁ : ℝ)) *
        (2 * κ * r) ^ (calogeroCoupling N g + (l₂ : ℝ)) *
        Real.exp (-(2 * κ * r)) *
        (Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l₁) k₁).eval (2 * κ * r) *
        (Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l₂) k₂).eval (2 * κ * r))
  rw [modInner_eq_integral_Ioi_toSphere (by omega) f₁ f₂ hf_int]
  have hinner (r : ℝ) (hr : 0 < r) :
      ((r ^ ((N : ℝ) - 2) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          star (f₁.extend (r • (u : EuclideanSpace ℝ (Fin N)))) *
            f₂.extend (r • (u : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere =
        ((Rrad r : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            star (A₁.extend (u : EuclideanSpace ℝ (Fin N))) *
              A₂.extend (u : EuclideanSpace ℝ (Fin N)) ∂volume.toSphere := by
    have hu_eq : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ∂volume.toSphere,
        star (f₁.extend (r • (u : EuclideanSpace ℝ (Fin N)))) *
          f₂.extend (r • (u : EuclideanSpace ℝ (Fin N))) =
        ((((2 * κ * r) ^ (calogeroCoupling N g + (l₁ : ℝ)) *
          (2 * κ * r) ^ (calogeroCoupling N g + (l₂ : ℝ)) *
          Real.exp (-(2 * κ * r)) *
          (Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l₁) k₁).eval (2 * κ * r) *
          (Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l₂) k₂).eval (2 * κ * r) : ℝ) : ℂ)) *
          (star (A₁.extend (u : EuclideanSpace ℝ (Fin N))) *
            A₂.extend (u : EuclideanSpace ℝ (Fin N))) := by
      filter_upwards [ae_toSphere_mem_regDomain (by omega : 1 ≤ N)] with u hu
      have hru : r • (u : EuclideanSpace ℝ (Fin N)) ∈ regDomain N :=
        mem_regDomain_smul hu hr.ne'
      have hu1 : ‖(u : EuclideanSpace ℝ (Fin N))‖ = 1 := by simp
      have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin N))‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, hu1, mul_one]
      have hexp : ((Real.exp (-(κ * r)) : ℝ) : ℂ) * ((Real.exp (-(κ * r)) : ℝ) : ℂ) =
          ((Real.exp (-(2 * κ * r)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      dsimp only [f₁, f₂]
      rw [RegFun.extend_mul, RegFun.extend_mul, radialModeFun_apply_of_mem _ _ _ _ _ hru,
        radialModeFun_apply_of_mem _ _ _ _ _ hru, hnorm, hs₁ hr, hs₂ hr, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      simp only [Complex.ofReal_mul]
      calc (starRingEnd ℂ) (A₁.extend (u : _)) *
              (↑((2 * κ * r) ^ (calogeroCoupling N g + (l₁ : ℝ))) *
                ↑(Real.exp (-(κ * r))) *
                ↑((Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l₁) k₁).eval (2 * κ * r))) *
            (↑((2 * κ * r) ^ (calogeroCoupling N g + (l₂ : ℝ))) *
              ↑(Real.exp (-(κ * r))) *
              ↑((Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l₂) k₂).eval (2 * κ * r)) *
              A₂.extend (u : _))
          = (↑((2 * κ * r) ^ (calogeroCoupling N g + (l₁ : ℝ))) *
              ↑((2 * κ * r) ^ (calogeroCoupling N g + (l₂ : ℝ))) *
              (↑(Real.exp (-(κ * r))) * ↑(Real.exp (-(κ * r)))) *
              ↑((Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l₁) k₁).eval (2 * κ * r)) *
              ↑((Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l₂) k₂).eval (2 * κ * r))) *
              ((starRingEnd ℂ) (A₁.extend (u : _)) * A₂.extend (u : _)) := by ring
        _ = _ := by rw [hexp]
    rw [integral_congr_ae hu_eq, integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  congr 1
  exact integral_complex_ofReal

private lemma radial_integral_genLaguerre_eq {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    {κ : ℝ} (hκ : 0 < κ) (l k₁ k₂ : ℕ) :
    (∫ r in Set.Ioi (0 : ℝ),
        r ^ ((N : ℝ) - 2) *
          ((2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
            (2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
            Real.exp (-(2 * κ * r)) *
            (Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l) k₁).eval (2 * κ * r) *
            (Polynomial.genLaguerre ℝ (2 * alphaQuantum N g l) k₂).eval (2 * κ * r))) =
      (2 * κ) ^ (1 - (N : ℝ)) *
        if k₁ = k₂ then
          Real.Gamma (2 * alphaQuantum N g l + (k₁ : ℝ) + 1) / (Nat.factorial k₁ : ℝ)
        else 0 := by
  let a : ℝ := 2 * alphaQuantum N g l
  have ha : -1 < a := alphaQuantum_twice_gt_neg_one hN hg l
  have h2κ : 0 < 2 * κ := by positivity
  let G : ℝ → ℝ := fun ρ ↦
    (Polynomial.genLaguerre ℝ a k₁).eval ρ * (Polynomial.genLaguerre ℝ a k₂).eval ρ *
      (ρ ^ a * Real.exp (-ρ))
  have hcongr : Set.EqOn
      (fun r : ℝ ↦
        r ^ ((N : ℝ) - 2) *
          ((2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
            (2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
            Real.exp (-(2 * κ * r)) *
            (Polynomial.genLaguerre ℝ a k₁).eval (2 * κ * r) *
            (Polynomial.genLaguerre ℝ a k₂).eval (2 * κ * r)))
      (fun r : ℝ ↦ (2 * κ) ^ (2 - (N : ℝ)) * G (2 * κ * r))
      (Set.Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hρ0 : 0 < 2 * κ * r := mul_pos h2κ hr0
    have hpow : r ^ ((N : ℝ) - 2) *
        ((2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
          (2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ))) =
        (2 * κ) ^ (2 - (N : ℝ)) * (2 * κ * r) ^ a := by
      have ha_eq : ((N : ℝ) - 2) + (calogeroCoupling N g + (l : ℝ)) +
          (calogeroCoupling N g + (l : ℝ)) = a := by
        dsimp [a]; rw [alphaQuantum_def]; ring
      have hr2 : ((2 * κ) ^ (2 - (N : ℝ)) * (2 * κ * r) ^ ((N : ℝ) - 2)) = r ^ ((N : ℝ) - 2) := by
        rw [Real.mul_rpow h2κ.le hr0.le, ← mul_assoc, ← Real.rpow_add h2κ,
          show (2 - (N : ℝ)) + ((N : ℝ) - 2) = 0 by ring, Real.rpow_zero, one_mul]
      calc r ^ ((N : ℝ) - 2) *
              ((2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
                (2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)))
          = ((2 * κ) ^ (2 - (N : ℝ)) * (2 * κ * r) ^ ((N : ℝ) - 2)) *
              ((2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
                (2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ))) := by rw [hr2]
        _ = (2 * κ) ^ (2 - (N : ℝ)) * ((2 * κ * r) ^ ((N : ℝ) - 2) *
              ((2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
                (2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)))) := by ring
        _ = (2 * κ) ^ (2 - (N : ℝ)) * (2 * κ * r) ^ a := by
            rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0, ← add_assoc, ha_eq]
    dsimp [G]
    calc r ^ ((N : ℝ) - 2) *
          ((2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
            (2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
            Real.exp (-(2 * κ * r)) *
            (Polynomial.genLaguerre ℝ a k₁).eval (2 * κ * r) *
            (Polynomial.genLaguerre ℝ a k₂).eval (2 * κ * r))
        = (r ^ ((N : ℝ) - 2) *
            ((2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)) *
              (2 * κ * r) ^ (calogeroCoupling N g + (l : ℝ)))) *
            ((Polynomial.genLaguerre ℝ a k₁).eval (2 * κ * r) *
              (Polynomial.genLaguerre ℝ a k₂).eval (2 * κ * r) * Real.exp (-(2 * κ * r))) := by
          ring
      _ = (2 * κ) ^ (2 - (N : ℝ)) *
            ((Polynomial.genLaguerre ℝ a k₁).eval (2 * κ * r) *
              (Polynomial.genLaguerre ℝ a k₂).eval (2 * κ * r) *
              ((2 * κ * r) ^ a * Real.exp (-(2 * κ * r)))) := by
          rw [hpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi G 0 h2κ, mul_zero, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_neg_one (2 * κ), ← Real.rpow_add h2κ,
    show (2 - (N : ℝ)) + (-1 : ℝ) = 1 - (N : ℝ) by ring]
  congr 1
  rw [Polynomial.integral_genLaguerre_mul ha k₁ k₂]
  by_cases hk : k₁ = k₂ <;> simp [hk, a]

/-! ### Modified-Measure Integrability of Stationary Wave Functions -/

/-- Modified-measure integrability of `waveFun` pairings for `2 ≤ N`, `0 ≤ g`, `E < 0`. -/
theorem integrable_modInner_waveFun {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {E : ℝ}
    (hE : E < 0) (m₁ m₂ : Fin N → ℕ) (k₁ k₂ : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((‖x‖⁻¹ : ℝ) : ℂ) * star ((waveFun N g E m₁ k₁).extend x) *
        (waveFun N g E m₂ k₂).extend x) := by
  simp_rw [waveFun_def]
  have hc : 0 ≤ calogeroCoupling N g := calogeroCoupling_nonneg (by omega) hg
  have hsum : -1 < (N : ℝ) - 2 +
      (calogeroCoupling N g + ((∑ i : Fin N, m₁ i : ℕ) : ℝ)) +
      (calogeroCoupling N g + ((∑ i : Fin N, m₂ i : ℕ) : ℝ)) := by
    linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN,
      Nat.cast_nonneg (α := ℝ) (∑ i : Fin N, m₁ i),
      Nat.cast_nonneg (α := ℝ) (∑ i : Fin N, m₂ i)]
  exact integrable_modInner_radial_ang hN (Real.sqrt_pos.mpr (by linarith)) hsum k₁ k₂
    (exists_norm_bound_angHarmFun hg m₁) (exists_norm_bound_angHarmFun hg m₂)

/-- Modified-measure integrability of `symWaveFun` pairings for `2 ≤ N`, `0 ≤ g`, `E < 0`. -/
theorem integrable_modInner_symWaveFun {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {E : ℝ}
    (hE : E < 0) (k_r₁ k_r₂ : ℕ) (k₁ k₂ : Fin N → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((‖x‖⁻¹ : ℝ) : ℂ) * star ((symWaveFun N g E k_r₁ k₁).extend x) *
        (symWaveFun N g E k_r₂ k₂).extend x) := by
  simp_rw [symWaveFun_def]
  have hc : 0 ≤ calogeroCoupling N g := calogeroCoupling_nonneg (by omega) hg
  have hsum : -1 < (N : ℝ) - 2 + (calogeroCoupling N g + (symOrbitalDeg k₁ : ℝ)) +
      (calogeroCoupling N g + (symOrbitalDeg k₂ : ℝ)) := by
    linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN,
      Nat.cast_nonneg (α := ℝ) (symOrbitalDeg k₁),
      Nat.cast_nonneg (α := ℝ) (symOrbitalDeg k₂)]
  exact integrable_modInner_radial_ang hN (Real.sqrt_pos.mpr (by linarith)) hsum k_r₁ k_r₂
    (exists_norm_bound_symAngHarmFun hg k₁) (exists_norm_bound_symAngHarmFun hg k₂)

/-- Modified-measure integrability of `symWaveFunIndexed` pairings (`2 ≤ N`, `0 ≤ g`, `E < 0`). -/
theorem integrable_modInner_symWaveFunIndexed {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    {E : ℝ} (hE : E < 0) (k₁ k₂ : Fin N → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((‖x‖⁻¹ : ℝ) : ℂ) * star ((symWaveFunIndexed hN g E k₁).extend x) *
        (symWaveFunIndexed hN g E k₂).extend x) := by
  simp_rw [symWaveFunIndexed_def]
  exact integrable_modInner_symWaveFun hN hg hE _ _ k₁ k₂

/-! ### Polar Factorization and Mutual Orthogonality -/

/-- Polar factorization of `modInner` on `waveFun` for equal orbital quantum numbers
`l₁ = l₂`. -/
theorem modInner_waveFun_eq_mul_of_sum_eq {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {E : ℝ}
    (hE : E < 0) {m₁ m₂ : Fin N → ℕ} (hl : ∑ i : Fin N, m₁ i = ∑ i : Fin N, m₂ i)
    (k₁ k₂ : ℕ) :
    modInner N (waveFun N g E m₁ k₁) (waveFun N g E m₂ k₂) =
      (((2 * Real.sqrt (-2 * E)) ^ (1 - (N : ℝ)) *
          (if k₁ = k₂ then
            Real.Gamma (2 * alphaQuantum N g (∑ i : Fin N, m₁ i) + (k₁ : ℝ) + 1) /
              (Nat.factorial k₁ : ℝ)
          else 0) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          star ((angHarmFun N g m₁).extend (u : EuclideanSpace ℝ (Fin N))) *
            (angHarmFun N g m₂).extend (u : EuclideanSpace ℝ (Fin N)) ∂volume.toSphere := by
  have hint := integrable_modInner_waveFun hN hg hE m₁ m₂ k₁ k₂
  rw [waveFun_def, waveFun_def] at hint ⊢
  rw [modInner_radial_ang_factor hN
    (fun ht x ↦ angHarmFun_smul g m₁ ht x) (fun ht x ↦ angHarmFun_smul g m₂ ht x) hint, hl,
    radial_integral_genLaguerre_eq hN hg (Real.sqrt_pos.mpr (by linarith)) _ k₁ k₂]

/-- Polar factorization of `modInner` on `symWaveFun` for equal orbital quantum numbers
`l₁ = l₂`. -/
theorem modInner_symWaveFun_eq_mul_of_deg_eq {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    {E : ℝ} (hE : E < 0) (k_r₁ k_r₂ : ℕ) {k₁ k₂ : Fin N → ℕ}
    (hl : symOrbitalDeg k₁ = symOrbitalDeg k₂) :
    modInner N (symWaveFun N g E k_r₁ k₁) (symWaveFun N g E k_r₂ k₂) =
      (((2 * Real.sqrt (-2 * E)) ^ (1 - (N : ℝ)) *
          (if k_r₁ = k_r₂ then
            Real.Gamma (2 * alphaQuantum N g (symOrbitalDeg k₁) + (k_r₁ : ℝ) + 1) /
              (Nat.factorial k_r₁ : ℝ)
          else 0) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          star ((symAngHarmFun N g k₁).extend (u : EuclideanSpace ℝ (Fin N))) *
            (symAngHarmFun N g k₂).extend (u : EuclideanSpace ℝ (Fin N)) ∂volume.toSphere := by
  have hint := integrable_modInner_symWaveFun hN hg hE k_r₁ k_r₂ k₁ k₂
  rw [symWaveFun_def, symWaveFun_def] at hint ⊢
  rw [modInner_radial_ang_factor hN
    (fun ht x ↦ symAngHarmFun_smul g k₁ ht x) (fun ht x ↦ symAngHarmFun_smul g k₂ ht x) hint, hl,
    radial_integral_genLaguerre_eq hN hg (Real.sqrt_pos.mpr (by linarith)) _ k_r₁ k_r₂]

/-- Orthogonality `\langle \Psi_{m,k} | \Psi_{m',k'} \rangle = 0` when `l ≠ l'` or `k ≠ k'`
(`dynCoul-archiv-final.tex:1261--1263`). -/
theorem modInner_waveFun_eq_zero_of_ne {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {E : ℝ}
    (hE : E < 0) {m₁ m₂ : Fin N → ℕ} {k₁ k₂ : ℕ}
    (h : ∑ i : Fin N, m₁ i ≠ ∑ i : Fin N, m₂ i ∨ k₁ ≠ k₂) :
    modInner N (waveFun N g E m₁ k₁) (waveFun N g E m₂ k₂) = 0 := by
  by_cases hl : ∑ i : Fin N, m₁ i = ∑ i : Fin N, m₂ i
  · have hkn : k₁ ≠ k₂ := h.resolve_left (not_not.mpr hl)
    rw [modInner_waveFun_eq_mul_of_sum_eq hN hg hE hl k₁ k₂,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hkn, mul_zero,
      Complex.ofReal_zero, zero_mul]
  · have hint := integrable_modInner_waveFun hN hg hE m₁ m₂ k₁ k₂
    rw [waveFun_def, waveFun_def] at hint ⊢
    rw [modInner_radial_ang_factor hN
      (fun ht x ↦ angHarmFun_smul g m₁ ht x) (fun ht x ↦ angHarmFun_smul g m₂ ht x) hint,
      integral_toSphere_angHarmFun_eq_zero_of_ne hN hg hl, mul_zero]

/-- Orthogonality `\langle \Psi^{\mathrm{sym}}_{k_r; k} | \Psi^{\mathrm{sym}}_{k_r'; k'}
\rangle = 0` when `l ≠ l'` or `k_r ≠ k_r'`. -/
theorem modInner_symWaveFun_eq_zero_of_ne {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {E : ℝ}
    (hE : E < 0) {k_r₁ k_r₂ : ℕ} {k₁ k₂ : Fin N → ℕ}
    (h : symOrbitalDeg k₁ ≠ symOrbitalDeg k₂ ∨ k_r₁ ≠ k_r₂) :
    modInner N (symWaveFun N g E k_r₁ k₁) (symWaveFun N g E k_r₂ k₂) = 0 := by
  by_cases hl : symOrbitalDeg k₁ = symOrbitalDeg k₂
  · have hkn : k_r₁ ≠ k_r₂ := h.resolve_left (not_not.mpr hl)
    rw [modInner_symWaveFun_eq_mul_of_deg_eq hN hg hE k_r₁ k_r₂ hl,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hkn, mul_zero,
      Complex.ofReal_zero, zero_mul]
  · have hint := integrable_modInner_symWaveFun hN hg hE k_r₁ k_r₂ k₁ k₂
    rw [symWaveFun_def, symWaveFun_def] at hint ⊢
    rw [modInner_radial_ang_factor hN
      (fun ht x ↦ symAngHarmFun_smul g k₁ ht x) (fun ht x ↦ symAngHarmFun_smul g k₂ ht x) hint,
      integral_toSphere_symAngHarmFun_eq_zero_of_ne hN hg hl, mul_zero]

/-- Orthogonality of `symWaveFunIndexed` for distinct orbital degree or radial quantum number
`k_2`. -/
theorem modInner_symWaveFunIndexed_eq_zero_of_ne {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    {E : ℝ} (hE : E < 0) {k₁ k₂ : Fin N → ℕ}
    (h : symOrbitalDeg k₁ ≠ symOrbitalDeg k₂ ∨ k₁ ⟨1, hN⟩ ≠ k₂ ⟨1, hN⟩) :
    modInner N (symWaveFunIndexed hN g E k₁) (symWaveFunIndexed hN g E k₂) = 0 := by
  rw [symWaveFunIndexed_def, symWaveFunIndexed_def]
  exact modInner_symWaveFun_eq_zero_of_ne hN hg hE h

/-! ### Non-Vanishing and Strict Positivity of Stationary Norms -/

private lemma exists_pos_eval_ne_zero (P : Polynomial ℝ) (hP : P ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ P.eval ρ ≠ 0 := by
  by_contra h
  push Not at h
  let S : Finset ℝ := P.roots.toFinset
  let M : ℕ := S.card + 1
  have himg : (Finset.Ico 1 (M + 1)).image (Nat.cast : ℕ → ℝ) ⊆ S := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨n, hn, rfl⟩
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (h (n : ℝ) hn0))
  have hcard : M ≤ S.card := by
    have h1 : (Finset.Ico 1 (M + 1)).card = M := by simp
    rw [← h1, ← Finset.card_image_of_injective (Finset.Ico 1 (M + 1))
      (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℝ))]
    exact Finset.card_le_card himg
  omega

private lemma radial_ang_ne_zero_of_ang_ne_zero {N : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (β a : ℝ) (k : ℕ) {A : RegFun N}
    (hs : ∀ {t : ℝ}, 0 < t → ∀ x, A.extend (t • x) = A.extend x) (hA : A ≠ 0) :
    radialModeFun κ β a k N * A ≠ 0 := by
  have hex : ∃ x₀ : EuclideanSpace ℝ (Fin N), A.extend x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (RegFun.ext_mem fun x _ ↦ by rw [RegFun.extend_zero]; exact h x)
  rcases hex with ⟨x₀, hx₀A⟩
  have hx₀ : x₀ ∈ regDomain N := by
    by_contra hnot
    exact hx₀A (RegFun.extend_apply_of_notMem A hnot)
  have hnp : 0 < ‖x₀‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx₀).1
  obtain ⟨ρ, hρ, hPρ⟩ := exists_pos_eval_ne_zero _ (Polynomial.genLaguerre_ne_zero ℝ a k)
  let t : ℝ := ρ / (2 * κ * ‖x₀‖)
  have ht : 0 < t := by positivity
  let x : EuclideanSpace ℝ (Fin N) := t • x₀
  have hx : x ∈ regDomain N := mem_regDomain_smul hx₀ ht.ne'
  have hnorm : 2 * κ * ‖x‖ = ρ := by
    calc 2 * κ * ‖x‖
        = 2 * κ * ((ρ / (2 * κ * ‖x₀‖)) * ‖x₀‖) := by
          dsimp [x, t]; rw [norm_smul, Real.norm_of_nonneg ht.le]
      _ = ρ := by field_simp [hκ.ne', hnp.ne']
  intro hz
  have hv := congrArg (fun f : RegFun N ↦ f.extend x) hz
  rw [RegFun.extend_zero, RegFun.extend_mul, radialModeFun_apply_of_mem _ _ _ _ _ hx, hnorm,
    show A.extend x = A.extend x₀ from hs ht x₀] at hv
  have hrad : (((ρ ^ β * Real.exp (-(κ * ‖x‖)) *
      (Polynomial.genLaguerre ℝ a k).eval ρ : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hρ β).ne' (Real.exp_pos _).ne') hPρ
  exact absurd hv (mul_ne_zero hrad hx₀A)

/-- Every nonvanishing `angHarmFun` produces a nonvanishing wave function `\Psi_{m,k}` for all
`k : ℕ`. -/
theorem waveFun_ne_zero_of_angHarmFun_ne_zero {N : ℕ} (g : ℝ) {E : ℝ} (hE : E < 0)
    {m : Fin N → ℕ} (hm : angHarmFun N g m ≠ 0) (k : ℕ) : waveFun N g E m k ≠ 0 := by
  rw [waveFun_def]
  exact radial_ang_ne_zero_of_ang_ne_zero (Real.sqrt_pos.mpr (by linarith)) _ _ k
    (fun ht x ↦ angHarmFun_smul g m ht x) hm

/-- Every nonvanishing `symAngHarmFun` produces a nonvanishing bosonic wave function
`\Psi^{\mathrm{sym}}_{k_r; k}` for all `k_r : ℕ`. -/
theorem symWaveFun_ne_zero_of_symAngHarmFun_ne_zero {N : ℕ} (g : ℝ) {E : ℝ}
    (hE : E < 0) {k : Fin N → ℕ} (hk : symAngHarmFun N g k ≠ 0) (k_r : ℕ) :
    symWaveFun N g E k_r k ≠ 0 := by
  rw [symWaveFun_def]
  exact radial_ang_ne_zero_of_ang_ne_zero (Real.sqrt_pos.mpr (by linarith)) _ _ k_r
    (fun ht x ↦ symAngHarmFun_smul g k ht x) hk

private lemma angHarmFun_zero_ne_zero {N : ℕ} (hN : 1 ≤ N) (g : ℝ) :
    angHarmFun N g 0 ≠ 0 := by
  obtain ⟨x, hx⟩ := nonempty_regDomain hN
  intro hz
  have hv := congrArg (fun f : RegFun N ↦ f.extend x) hz
  rw [RegFun.extend_zero, angHarmFun_def, RegFun.extend_mul, RegFun.extend_mul,
    deformedHarmonicFun_zero, RegFun.extend_one_of_mem hx, mul_one, radPowFun_apply_of_mem _ hx]
    at hv
  have hrp : 0 < ‖x‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1
  exact absurd hv (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hrp _).ne')
    (calogeroJastrowFun_ne_zero_of_mem g hx))

private lemma symAngHarmFun_zero_ne_zero {N : ℕ} (hN : 1 ≤ N) (g : ℝ) :
    symAngHarmFun N g 0 ≠ 0 := by
  obtain ⟨x, hx⟩ := nonempty_regDomain hN
  intro hz
  have hv := congrArg (fun f : RegFun N ↦ f.extend x) hz
  rw [RegFun.extend_zero, symAngHarmFun_def, RegFun.extend_mul, RegFun.extend_mul,
    symDeformedHarmonicFun_zero, RegFun.extend_one_of_mem hx, mul_one,
    radPowFun_apply_of_mem _ hx] at hv
  have hrp : 0 < ‖x‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1
  exact absurd hv (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hrp _).ne')
    (calogeroJastrowFun_ne_zero_of_mem g hx))

private lemma integral_toSphere_sq_pos {N : ℕ} (hN : 2 ≤ N) (A : RegFun N)
    (hs : ∀ {t : ℝ}, 0 < t → ∀ x, A.extend (t • x) = A.extend x)
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : EuclideanSpace ℝ (Fin N), ‖A.extend x‖ ≤ B)
    (hA : A ≠ 0) :
    0 < (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        star (A.extend (u : EuclideanSpace ℝ (Fin N))) * A.extend (u : EuclideanSpace ℝ (Fin N))
          ∂volume.toSphere).re ∧
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        star (A.extend (u : EuclideanSpace ℝ (Fin N))) * A.extend (u : EuclideanSpace ℝ (Fin N))
          ∂volume.toSphere).im = 0 := by
  rcases hB with ⟨B, _, hB⟩
  have hre : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      star (A.extend (u : EuclideanSpace ℝ (Fin N))) * A.extend (u : EuclideanSpace ℝ (Fin N)) =
        ((‖A.extend (u : EuclideanSpace ℝ (Fin N))‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj']; norm_cast
  simp_rw [hre, integral_complex_ofReal]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    {u | (u : EuclideanSpace ℝ (Fin N)) ∈ regDomain N}
  have hS_open : IsOpen S := (isOpen_regDomain N).preimage continuous_subtype_val
  have hcont_S : ContinuousOn (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      A.extend (u : EuclideanSpace ℝ (Fin N))) S :=
    A.contDiffOn_extend.continuousOn.comp continuous_subtype_val.continuousOn fun _ hu ↦ hu
  have hmeas_sq : AEStronglyMeasurable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        ‖A.extend (u : EuclideanSpace ℝ (Fin N))‖ ^ 2) volume.toSphere := by
    have hS_ae : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ∂volume.toSphere,
        u ∈ S := ae_toSphere_mem_regDomain (N := N) (by omega)
    rw [← Measure.restrict_eq_self_of_ae_mem hS_ae]
    exact ((hcont_S.norm.pow 2).aestronglyMeasurable hS_open.measurableSet)
  have hint_sq : Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        ‖A.extend (u : EuclideanSpace ℝ (Fin N))‖ ^ 2) volume.toSphere :=
    Integrable.of_bound hmeas_sq (B ^ 2) (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB u) 2)
  rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint_sq]
  have hex : ∃ x₀ : EuclideanSpace ℝ (Fin N), A.extend x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (RegFun.ext_mem fun x _ ↦ by rw [RegFun.extend_zero]; exact h x)
  rcases hex with ⟨x₀, hx₀A⟩
  have hx₀ : x₀ ∈ regDomain N := by
    by_contra hnot
    exact hx₀A (RegFun.extend_apply_of_notMem A hnot)
  have hnp : 0 < ‖x₀‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx₀).1
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    ⟨‖x₀‖⁻¹ • x₀, by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnp.le), inv_mul_cancel₀ hnp.ne']⟩
  have hu₀_mem : u₀ ∈ S := mem_regDomain_smul hx₀ (inv_ne_zero hnp.ne')
  have hu₀_ne : A.extend (u₀ : EuclideanSpace ℝ (Fin N)) ≠ 0 := by
    change A.extend (‖x₀‖⁻¹ • x₀) ≠ 0
    rw [hs (inv_pos.mpr hnp)]
    exact hx₀A
  have hca : ContinuousAt (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      A.extend (u : EuclideanSpace ℝ (Fin N))) u₀ :=
    (hcont_S u₀ hu₀_mem).continuousAt (hS_open.mem_nhds hu₀_mem)
  obtain ⟨V, hVne, hVopen, hVu⟩ := mem_nhds_iff.mp (hca.eventually_ne hu₀_ne)
  have hV_sub : V ⊆ Function.support (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      ‖A.extend (u : EuclideanSpace ℝ (Fin N))‖ ^ 2) := fun u hu ↦ by
    rw [Function.mem_support, sq_eq_zero_iff.ne, norm_ne_zero_iff]
    exact hVne hu
  have hV_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere V := by
    let W : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 × Set.Ioi (0 : ℝ)) :=
      V ×ˢ Set.univ
    let U : Set (EuclideanSpace ℝ (Fin N)) :=
      Subtype.val '' (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin N)) ⁻¹' W)
    have hU_open : IsOpen U :=
      (isOpen_ne (x := (0 : EuclideanSpace ℝ (Fin N)))).isOpenEmbedding_subtypeVal.isOpenMap _
        ((hVopen.prod isOpen_univ).preimage (homeomorphUnitSphereProd _).continuous)
    have hU_ne : U.Nonempty := by
      refine ⟨(u₀ : EuclideanSpace ℝ (Fin N)),
        ⟨(u₀ : EuclideanSpace ℝ (Fin N)), ne_zero_of_mem_unit_sphere u₀⟩, ?_, rfl⟩
      have hfst : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin N))
          ⟨(u₀ : EuclideanSpace ℝ (Fin N)), ne_zero_of_mem_unit_sphere u₀⟩).1 = u₀ := by
        ext1
        simp [homeomorphUnitSphereProd, norm_eq_of_mem_sphere u₀]
      exact ⟨by simpa [W, hfst] using hVu, trivial⟩
    have hvol_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
      ⟨⟨x₀, 0, (mem_regDomain_iff.mp hx₀).1⟩⟩
    by_contra h0
    have hV0 : (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere V = 0 :=
      le_antisymm (not_lt.mp h0) zero_le
    have hvol_eq : volume U =
        ∫⁻ x : EuclideanSpace ℝ (Fin N), U.indicator (fun _ ↦ (1 : ENNReal)) x := by
      rw [lintegral_indicator hU_open.measurableSet, setLIntegral_one]
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (measurable_const.indicator hU_open.measurableSet)] at hvol_eq
    have hae : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ∂volume.toSphere,
        u ∉ V := ae_iff.mpr (by simpa using hV0)
    have hzero : volume U = 0 := by
      rw [hvol_eq]
      have hcongr : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ
            (EuclideanSpace ℝ (Fin N)) - 1)) *
            U.indicator (fun _ ↦ (1 : ENNReal)) (r • (u : EuclideanSpace ℝ (Fin N))))
          =ᵐ[volume.toSphere] fun _ ↦ 0 := by
        filter_upwards [hae] with u hu
        have hnot : ∀ r ∈ Set.Ioi (0 : ℝ), r • (u : EuclideanSpace ℝ (Fin N)) ∉ U := by
          intro r hr ⟨y, hyW, hyval⟩
          apply hu
          have hnorm : ‖y.1‖ = r := by
            rw [hyval, norm_smul, Real.norm_of_nonneg (Set.mem_Ioi.mp hr).le,
              norm_eq_of_mem_sphere u, mul_one]
          have hsmul : ‖y.1‖⁻¹ • y.1 = (u : EuclideanSpace ℝ (Fin N)) := by
            rw [hnorm, hyval, smul_smul, inv_mul_cancel₀ (Set.mem_Ioi.mp hr).ne', one_smul]
          have hfst : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin N)) y).1 = u := by
            ext1
            simpa [homeomorphUnitSphereProd] using hsmul
          simpa [W, hfst] using hyW.1
        rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ENNReal)) fun r hr ↦ by
          simp [Set.indicator_of_notMem (hnot r hr)]]
        simp
      rw [lintegral_congr_ae hcongr, lintegral_zero]
    exact hvol_pos.ne' hzero
  exact hV_pos.trans_le (measure_mono hV_sub)

private lemma modInner_self_pos_of_ang {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {E : ℝ}
    (hE : E < 0) (l k : ℕ) (A : RegFun N)
    (hs : ∀ {t : ℝ}, 0 < t → ∀ x, A.extend (t • x) = A.extend x)
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : EuclideanSpace ℝ (Fin N), ‖A.extend x‖ ≤ B)
    (hA : A ≠ 0)
    (hmul : modInner N (radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + (l : ℝ))
        (2 * alphaQuantum N g l) k N * A)
        (radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + (l : ℝ))
          (2 * alphaQuantum N g l) k N * A) =
      (((2 * Real.sqrt (-2 * E)) ^ (1 - (N : ℝ)) *
          (Real.Gamma (2 * alphaQuantum N g l + (k : ℝ) + 1) / (Nat.factorial k : ℝ)) : ℝ) :
          ℂ) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          star (A.extend (u : EuclideanSpace ℝ (Fin N))) * A.extend (u : EuclideanSpace ℝ (Fin N))
            ∂volume.toSphere) :
    0 < (modInner N (radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + (l : ℝ))
        (2 * alphaQuantum N g l) k N * A)
        (radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + (l : ℝ))
          (2 * alphaQuantum N g l) k N * A)).re ∧
      (modInner N (radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + (l : ℝ))
        (2 * alphaQuantum N g l) k N * A)
        (radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + (l : ℝ))
          (2 * alphaQuantum N g l) k N * A)).im = 0 ∧
      modInner N (radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + (l : ℝ))
        (2 * alphaQuantum N g l) k N * A)
        (radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + (l : ℝ))
          (2 * alphaQuantum N g l) k N * A) ≠ 0 := by
  have hrad_pos : 0 < (2 * Real.sqrt (-2 * E)) ^ (1 - (N : ℝ)) *
      (Real.Gamma (2 * alphaQuantum N g l + (k : ℝ) + 1) / (Nat.factorial k : ℝ)) := by
    have hκ : 0 < 2 * Real.sqrt (-2 * E) := mul_pos two_pos (Real.sqrt_pos.mpr (by linarith))
    have ha := alphaQuantum_twice_gt_neg_one hN hg l
    have hgam : 0 < Real.Gamma (2 * alphaQuantum N g l + (k : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact mul_pos (Real.rpow_pos_of_pos hκ _) (div_pos hgam hfac)
  obtain ⟨hsph_re, hsph_im⟩ := integral_toSphere_sq_pos hN A hs hB hA
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hsph_im, mul_zero]
  have hre : 0 < ((2 * Real.sqrt (-2 * E)) ^ (1 - (N : ℝ)) *
      (Real.Gamma (2 * alphaQuantum N g l + (k : ℝ) + 1) / (Nat.factorial k : ℝ))) *
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        star (A.extend (u : EuclideanSpace ℝ (Fin N))) * A.extend (u : EuclideanSpace ℝ (Fin N))
          ∂volume.toSphere).re := mul_pos hrad_pos hsph_re
  refine ⟨hre, rfl, fun hz ↦ ?_⟩
  have hz_re := congrArg Complex.re hz
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.zero_re] at hz_re
  exact hre.ne' hz_re

/-- Strict positivity `\langle \Psi_{m,k} | \Psi_{m,k} \rangle > 0` for any nonvanishing
`waveFun N g E m k` (`2 ≤ N`, `0 ≤ g`, `E < 0`). -/
theorem modInner_waveFun_self_pos_of_ne_zero {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {E : ℝ}
    (hE : E < 0) {m : Fin N → ℕ} {k : ℕ} (hψ : waveFun N g E m k ≠ 0) :
    0 < (modInner N (waveFun N g E m k) (waveFun N g E m k)).re ∧
      (modInner N (waveFun N g E m k) (waveFun N g E m k)).im = 0 ∧
      modInner N (waveFun N g E m k) (waveFun N g E m k) ≠ 0 := by
  have hA : angHarmFun N g m ≠ 0 := fun hz ↦ hψ (by rw [waveFun_def, hz, mul_zero])
  have hmul := modInner_waveFun_eq_mul_of_sum_eq hN hg hE (rfl : ∑ i, m i = ∑ i, m i) k k
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, waveFun_def] at hmul
  simpa only [waveFun_def] using modInner_self_pos_of_ang hN hg hE (∑ i : Fin N, m i) k
    (angHarmFun N g m) (fun ht x ↦ angHarmFun_smul g m ht x)
    (exists_norm_bound_angHarmFun hg m) hA hmul

/-- Unconditional strict positivity `\langle \Psi_{0,k} | \Psi_{0,k} \rangle > 0` across the full
ground angular multiplet (`2 ≤ N`, `0 ≤ g`, `E < 0`). -/
theorem modInner_waveFun_ground_pos {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {E : ℝ}
    (hE : E < 0) (k : ℕ) :
    0 < (modInner N (waveFun N g E 0 k) (waveFun N g E 0 k)).re ∧
      (modInner N (waveFun N g E 0 k) (waveFun N g E 0 k)).im = 0 ∧
      modInner N (waveFun N g E 0 k) (waveFun N g E 0 k) ≠ 0 :=
  modInner_waveFun_self_pos_of_ne_zero hN hg hE
    (waveFun_ne_zero_of_angHarmFun_ne_zero g hE
      (angHarmFun_zero_ne_zero (by omega) g) k)

/-- Strict positivity `\langle \Psi^{\mathrm{sym}}_{k_r; k} | \Psi^{\mathrm{sym}}_{k_r; k}
\rangle > 0` for any nonvanishing `symWaveFun` (`2 ≤ N`, `0 ≤ g`, `E < 0`). -/
theorem modInner_symWaveFun_self_pos_of_ne_zero {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    {E : ℝ} (hE : E < 0) {k_r : ℕ} {k : Fin N → ℕ}
    (hψ : symWaveFun N g E k_r k ≠ 0) :
    0 < (modInner N (symWaveFun N g E k_r k) (symWaveFun N g E k_r k)).re ∧
      (modInner N (symWaveFun N g E k_r k) (symWaveFun N g E k_r k)).im = 0 ∧
      modInner N (symWaveFun N g E k_r k) (symWaveFun N g E k_r k) ≠ 0 := by
  have hA : symAngHarmFun N g k ≠ 0 := fun hz ↦ hψ (by rw [symWaveFun_def, hz, mul_zero])
  have hmul := modInner_symWaveFun_eq_mul_of_deg_eq hN hg hE k_r k_r
    (rfl : symOrbitalDeg k = symOrbitalDeg k)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, symWaveFun_def] at hmul
  simpa only [symWaveFun_def] using modInner_self_pos_of_ang hN hg hE (symOrbitalDeg k) k_r
    (symAngHarmFun N g k) (fun ht x ↦ symAngHarmFun_smul g k ht x)
    (exists_norm_bound_symAngHarmFun hg k) hA hmul

/-- Unconditional strict positivity of `\Psi^{\mathrm{sym}}_{k_r; 0}` across all radial quantum
numbers `k_r : ℕ` (`2 ≤ N`, `0 ≤ g`, `E < 0`). -/
theorem modInner_symWaveFun_ground_pos {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) {E : ℝ}
    (hE : E < 0) (k_r : ℕ) :
    0 < (modInner N (symWaveFun N g E k_r 0) (symWaveFun N g E k_r 0)).re ∧
      (modInner N (symWaveFun N g E k_r 0) (symWaveFun N g E k_r 0)).im = 0 ∧
      modInner N (symWaveFun N g E k_r 0) (symWaveFun N g E k_r 0) ≠ 0 :=
  modInner_symWaveFun_self_pos_of_ne_zero hN hg hE
    (symWaveFun_ne_zero_of_symAngHarmFun_ne_zero g hE
      (symAngHarmFun_zero_ne_zero (by omega) g) k_r)

/-- Strict positivity of `symWaveFunIndexed` whenever `symWaveFunIndexed hN g E k ≠ 0`. -/
theorem modInner_symWaveFunIndexed_self_pos_of_ne_zero {N : ℕ} (hN : 2 ≤ N) {g : ℝ}
    (hg : 0 ≤ g) {E : ℝ} (hE : E < 0) {k : Fin N → ℕ}
    (hψ : symWaveFunIndexed hN g E k ≠ 0) :
    0 < (modInner N (symWaveFunIndexed hN g E k) (symWaveFunIndexed hN g E k)).re ∧
      (modInner N (symWaveFunIndexed hN g E k) (symWaveFunIndexed hN g E k)).im = 0 ∧
      modInner N (symWaveFunIndexed hN g E k) (symWaveFunIndexed hN g E k) ≠ 0 := by
  rw [symWaveFunIndexed_def] at hψ ⊢
  exact modInner_symWaveFun_self_pos_of_ne_zero hN hg hE hψ

/-- Unconditional strict positivity of `symWaveFunIndexed` at the ground state `k = 0`. -/
theorem modInner_symWaveFunIndexed_ground_pos {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    {E : ℝ} (hE : E < 0) :
    0 < (modInner N (symWaveFunIndexed hN g E 0) (symWaveFunIndexed hN g E 0)).re ∧
      (modInner N (symWaveFunIndexed hN g E 0) (symWaveFunIndexed hN g E 0)).im = 0 ∧
      modInner N (symWaveFunIndexed hN g E 0) (symWaveFunIndexed hN g E 0) ≠ 0 := by
  rw [symWaveFunIndexed_def]
  exact modInner_symWaveFun_ground_pos hN hg hE 0

end
end Papers.arxiv_2603_21325
