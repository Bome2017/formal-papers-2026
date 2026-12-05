module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva-Maria Graefe, "Imaginary Barrier, Real
   Transfer: Non-Hermitian Dynamical Tunnelling", arXiv:2608.16545 (v1),
   https://arxiv.org/abs/2608.16545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2608_16545.MatrixModel

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Time Evolution and Large-Damping Asymptotics of the 3 x 3 Matrix Model

Formalization of the exact matrix-exponential dynamics, long-time relaxation, large-`γ`
eigenvalue and eigenvector asymptotics, and uniform time-evolution approximation for the minimal
three-state non-Hermitian matrix model from Eva-Maria Graefe, *"Imaginary Barrier, Real Transfer:
Non-Hermitian Dynamical Tunnelling"* (`arXiv:2608.16545v1`), under standard Lean axioms.

## Main declarations

* `timeEvolution`: exact state `exp ((-i * t) • K) leftSiteVec` in `EuclideanSpace ℂ (Fin 3)`.
* `timeEvolution_eq_of_ne_ep`, `timeEvolution_at_ep`: closed-form modal and exceptional-point
  formulas for `timeEvolution v γ t`.
* `tendsto_timeEvolution_atTop`, `tendsto_norm_sq_timeEvolution_atTop`,
  `tendsto_norm_sq_timeEvolution_left_atTop`, `tendsto_norm_sq_timeEvolution_center_atTop`,
  `tendsto_norm_sq_timeEvolution_right_atTop`: relaxation to `(1/2) • antisymEigvec` with
  asymptotic populations `(1/4, 0, 1/4)` and total norm squared `1/2` for all `v > 0, γ > 0`.
* `norm_eigPlus_sub_asymp_le`, `norm_eigMinus_sub_asymp_le`: `O(γ * (v / γ)^4)` eigenvalue error
  bounds for `γ ≥ 2 * v > 0`.
* `paper_asymp_eigvec_erratum`, `paper_asymp_init_expansion_erratum`,
  `paper_asymp_evolution_erratum`: Case-1 erratum disproofs for Eqs. (`eqn_eigvec_3x3_gam_large`),
  (`158`), and (`163`).
* `repairedAsympEvolution`, `timeEvolution_uniform_asymp`, `norm_timeEvolution_center_le`,
  `norm_sq_timeEvolution_center_le`: uniform `O((v / γ)^2)` time-evolution approximation and
  `O((v / γ)^2)` central-site population bound for all `v > 0`, `γ ≥ 2 * v`, `t ≥ 0`.

## Source correspondence

* `dynamical_tunneling_absorbing_barrier.tex:146-165` (Eqs. `148`, `eqn_eigvec_3x3_gam_large`,
  `158`, `162`, `163`).

## Formalization Notes

* Eq. (`eqn_eigvec_3x3_gam_large`) (`dynamical_tunneling_absorbing_barrier.tex:154`,
  `arXiv:2608.16545v1`) writes `φ_+ ≈ (1/√2)(1, -iε, 1)^T` and `φ_- ≈ (ε, i, ε)^T`. Both are
  inaccurate at leading order: the sign on `-iε` in `φ_+` is flipped (causing an `O(v)` eigenvalue
  residual `≥ 2v` instead of `O(vε²)`), and the outer entries of `φ_-` are `ε` instead of `ε/2`
  (causing an `O(v)` residual `≥ v`). The true leading-order normalized eigenvectors are
  `(1/√2)(1, +iε, 1)^T` and `(ε/2, i, ε/2)^T`.
* Eqs. (`158`), (`162`), (`163`) (`dynamical_tunneling_absorbing_barrier.tex:158-163`):
  propagating the erroneous Eq. (`154`) states yields an expansion in Eq. (`158`) that differs
  from `(1,0,0)^T` by `ε² / √2` (with two sign/factor errors canceling only in entry `1` at
  `t = 0`), and dropping inconsistent terms gives an `O(ε)` wrong real middle component
  `(ε / √2) e^{-2γt}` in Eq. (`163`) instead of `iε(e^{-γε²t} - e^{-2γt})/2`.
-/

public section

namespace Papers.arxiv_2608_16545

open scoped Matrix

/-! ### Exact Time Evolution Away from the Exceptional Point -/

/-- Exact Schrödinger time evolution `exp (-i t K) |L⟩` starting from the left site `|L⟩`. -/
noncomputable def timeEvolution (v γ t : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  (NormedSpace.exp ((-Complex.I * (t : ℂ)) • threeSiteHamiltonian v γ)).toEuclideanLin
    leftSiteVec

theorem timeEvolution_def (v γ t : ℝ) :
    timeEvolution v γ t =
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • threeSiteHamiltonian v γ)).toEuclideanLin
        leftSiteVec := by
  rfl

@[simp]
theorem timeEvolution_zero (v γ : ℝ) : timeEvolution v γ 0 = leftSiteVec := by
  simp [timeEvolution_def]

private theorem norm_cexp_neg_I_mul (μ : ℂ) (t : ℝ) :
    ‖Complex.exp (-Complex.I * μ * (t : ℂ))‖ = Real.exp (μ.im * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private theorem diagBasisMatrix_mulVec_initCoords {v γ : ℝ} (hv : 0 < v) (hγ0 : 0 ≤ γ)
    (hγ : γ ≠ Real.sqrt 2 * v) :
    diagBasisMatrix v γ *ᵥ
        ![(1 / 2 : ℂ),
          eigMinus v γ / (2 * (v : ℂ) * (eigMinus v γ - eigPlus v γ)),
          -eigPlus v γ / (2 * (v : ℂ) * (eigMinus v γ - eigPlus v γ))] =
      ![(1 : ℂ), 0, 0] := by
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have h2v2 : 2 * v ^ 2 - γ ^ 2 ≠ 0 := by
    intro h0
    have hsq : γ ^ 2 = (Real.sqrt 2 * v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    exact hγ ((sq_eq_sq₀ hγ0 (mul_nonneg (Real.sqrt_nonneg 2) hv.le)).mp hsq)
  have hdiff : eigMinus v γ - eigPlus v γ ≠ 0 := by
    intro h0; exact eigPlus_ne_eigMinus h2v2 (sub_eq_zero.mp h0).symm
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, diagBasisMatrix_apply] <;>
    field_simp [hvC, hdiff] <;> ring

/-- Closed-form modal expansion of `timeEvolution v γ t` away from the exceptional point
`γ = √2 * v`. -/
theorem timeEvolution_eq_of_ne_ep {v γ : ℝ} (hv : 0 < v) (hγ0 : 0 ≤ γ)
    (hγ : γ ≠ Real.sqrt 2 * v) (t : ℝ) :
    timeEvolution v γ t =
      (1 / 2 : ℂ) • antisymEigvec +
        (eigMinus v γ / (2 * (v : ℂ) * (eigMinus v γ - eigPlus v γ)) *
            Complex.exp (-Complex.I * eigPlus v γ * (t : ℂ))) •
          eigvecPlus v γ +
        (-eigPlus v γ / (2 * (v : ℂ) * (eigMinus v γ - eigPlus v γ)) *
            Complex.exp (-Complex.I * eigMinus v γ * (t : ℂ))) •
          eigvecMinus v γ := by
  let U := diagBasisMatrix v γ
  let a : ℂ := -Complex.I * (t : ℂ)
  let c : Fin 3 → ℂ :=
    ![(1 / 2 : ℂ),
      eigMinus v γ / (2 * (v : ℂ) * (eigMinus v γ - eigPlus v γ)),
      -eigPlus v γ / (2 * (v : ℂ) * (eigMinus v γ - eigPlus v γ))]
  have hU : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr
    (diagBasisMatrix_det_ne_zero_of_pos hv hγ0 hγ).isUnit
  have hconj : a • threeSiteHamiltonian v γ =
      U * Matrix.diagonal ![0, a * eigPlus v γ, a * eigMinus v γ] * U⁻¹ := by
    calc a • threeSiteHamiltonian v γ
        = a • (U * Matrix.diagonal ![0, eigPlus v γ, eigMinus v γ] * U⁻¹) := by
          rw [threeSiteHamiltonian_eq_conj_diagonal hv hγ0 hγ]
      _ = U * (a • Matrix.diagonal ![0, eigPlus v γ, eigMinus v γ]) * U⁻¹ := by
          simp
      _ = U * Matrix.diagonal ![0, a * eigPlus v γ, a * eigMinus v γ] * U⁻¹ := by
          congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hexp : NormedSpace.exp (a • threeSiteHamiltonian v γ) =
      U * Matrix.diagonal
        ![1, Complex.exp (-Complex.I * eigPlus v γ * (t : ℂ)),
          Complex.exp (-Complex.I * eigMinus v γ * (t : ℂ))] * U⁻¹ := by
    rw [hconj, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pi.exp_def, ← Complex.exp_eq_exp_ℂ, a] <;> ring_nf
  have hinv : U⁻¹ *ᵥ ![(1 : ℂ), 0, 0] = c := by
    calc U⁻¹ *ᵥ ![(1 : ℂ), 0, 0]
        = U⁻¹ *ᵥ (U *ᵥ c) := by rw [diagBasisMatrix_mulVec_initCoords hv hγ0 hγ]
      _ = (U⁻¹ * U) *ᵥ c := by rw [Matrix.mulVec_mulVec]
      _ = c := by
          rw [Matrix.nonsing_inv_mul _ (diagBasisMatrix_det_ne_zero_of_pos hv hγ0 hγ).isUnit,
            Matrix.one_mulVec]
  ext i
  rw [timeEvolution_def, Matrix.toLpLin_apply, hexp]
  have hleft : WithLp.ofLp leftSiteVec = ![(1 : ℂ), 0, 0] := by
    ext j; fin_cases j <;> simp
  rw [hleft, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv]
  fin_cases i <;>
    simp [U, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, diagBasisMatrix_apply] <;>
    ring

/-! ### Exact Time Evolution at the Exceptional Point (`γ = √2 * v`) -/

private def epSymBasis : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(1 : ℂ), 1, 0], ![0, 0, 1], ![-1, 1, 0]]

private theorem epSymBasis_det_ne_zero : epSymBasis.det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp [epSymBasis]

private noncomputable def epSymProj : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℂ) • Matrix.of ![![(1 : ℂ), 0, 1], ![0, 2, 0], ![1, 0, 1]]

private noncomputable def epNilpotent (v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  threeSiteHamiltonian v (Real.sqrt 2 * v) -
    (-Complex.I * (Real.sqrt 2 : ℂ) * (v : ℂ)) • epSymProj

private theorem epSymProj_eq_conj :
    epSymProj = epSymBasis * Matrix.diagonal ![0, (1 : ℂ), 1] * epSymBasis⁻¹ := by
  have hU : IsUnit epSymBasis.det := epSymBasis_det_ne_zero.isUnit
  have hmul : epSymProj * epSymBasis = epSymBasis * Matrix.diagonal ![0, (1 : ℂ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [epSymProj, epSymBasis, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  rw [← hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]

private theorem epNilpotent_sq (v : ℝ) : epNilpotent v ^ 2 = 0 := by
  rw [sq]
  ext i j
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases i <;> fin_cases j <;>
    simp [epNilpotent, epSymProj, Matrix.mul_apply, Fin.sum_univ_three, Complex.ofReal_mul] <;>
    ring_nf <;>
    simp [Complex.I_sq, hsq] <;>
    ring

private theorem commute_epSymProj_epNilpotent (v : ℝ) :
    Commute epSymProj (epNilpotent v) := by
  rw [Commute, SemiconjBy]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [epNilpotent, epSymProj, Matrix.mul_apply, Fin.sum_univ_three, Complex.ofReal_mul] <;>
    ring

private theorem exp_smul_epSymProj (a : ℂ) :
    NormedSpace.exp (a • epSymProj) = 1 + (Complex.exp a - 1) • epSymProj := by
  have hU : IsUnit epSymBasis :=
    (Matrix.isUnit_iff_isUnit_det _).mpr epSymBasis_det_ne_zero.isUnit
  have hUdet : IsUnit epSymBasis.det := epSymBasis_det_ne_zero.isUnit
  have hconj : a • epSymProj = epSymBasis * Matrix.diagonal ![0, a, a] * epSymBasis⁻¹ := by
    calc a • epSymProj
        = a • (epSymBasis * Matrix.diagonal ![0, (1 : ℂ), 1] * epSymBasis⁻¹) := by
          rw [epSymProj_eq_conj]
      _ = epSymBasis * (a • Matrix.diagonal ![0, (1 : ℂ), 1]) * epSymBasis⁻¹ := by
          simp
      _ = epSymBasis * Matrix.diagonal ![0, a, a] * epSymBasis⁻¹ := by
          congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hconj, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal]
  have hdiag : NormedSpace.exp ![0, a, a] = ![1, Complex.exp a, Complex.exp a] := by
    ext i; fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ]
  rw [hdiag]
  have hid : (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      epSymBasis * Matrix.diagonal ![1, (1 : ℂ), 1] * epSymBasis⁻¹ := by
    have h1 : Matrix.diagonal ![1, (1 : ℂ), 1] = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h1, Matrix.mul_one, Matrix.mul_nonsing_inv _ hUdet]
  rw [epSymProj_eq_conj, hid]
  calc epSymBasis * Matrix.diagonal ![1, Complex.exp a, Complex.exp a] * epSymBasis⁻¹
      = epSymBasis * (Matrix.diagonal ![1, (1 : ℂ), 1] +
          (Complex.exp a - 1) • Matrix.diagonal ![0, (1 : ℂ), 1]) * epSymBasis⁻¹ := by
        congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp
    _ = epSymBasis * Matrix.diagonal ![1, (1 : ℂ), 1] * epSymBasis⁻¹ +
          (Complex.exp a - 1) •
            (epSymBasis * Matrix.diagonal ![0, (1 : ℂ), 1] * epSymBasis⁻¹) := by
        simp [Matrix.mul_add, Matrix.add_mul]

private theorem exp_of_sq_zero {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : B ^ 2 = 0) :
    NormedSpace.exp B = 1 + B := by
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  have hfin : ∀ n ∉ Finset.range 2, (n.factorial : ℚ)⁻¹ • B ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [pow_eq_zero_of_le hn hB, smul_zero]
  rw [tsum_eq_sum hfin, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Closed-form Jordan-block time evolution at the exceptional point `γ = √2 * v`. -/
theorem timeEvolution_at_ep (v t : ℝ) :
    timeEvolution v (Real.sqrt 2 * v) t =
      (1 / 2 : ℂ) • antisymEigvec +
        Complex.exp (-((Real.sqrt 2 * v * t : ℝ) : ℂ)) •
          WithLp.toLp 2
            ![(1 / 2 : ℂ) + ((v * t / Real.sqrt 2 : ℝ) : ℂ),
              Complex.I * ((v * t : ℝ) : ℂ),
              (1 / 2 : ℂ) + ((v * t / Real.sqrt 2 : ℝ) : ℂ)] := by
  let a : ℂ := -Complex.I * (t : ℂ)
  let μ₀ : ℂ := -Complex.I * (Real.sqrt 2 : ℂ) * (v : ℂ)
  have hsplit : a • threeSiteHamiltonian v (Real.sqrt 2 * v) =
      (a * μ₀) • epSymProj + a • epNilpotent v := by
    rw [epNilpotent, smul_sub, smul_smul, add_sub_cancel]
  have hcomm : Commute ((a * μ₀) • epSymProj) (a • epNilpotent v) :=
    (commute_epSymProj_epNilpotent v).smul_left _ |>.smul_right _
  have hnil : (a • epNilpotent v) ^ 2 = 0 := by
    rw [smul_pow, epNilpotent_sq, smul_zero]
  have haμ : a * μ₀ = -((Real.sqrt 2 * v * t : ℝ) : ℂ) := by
    simp [a, μ₀]; ring_nf; rw [Complex.I_sq]; ring
  have hexp : NormedSpace.exp (a • threeSiteHamiltonian v (Real.sqrt 2 * v)) =
      (1 + (Complex.exp (-((Real.sqrt 2 * v * t : ℝ) : ℂ)) - 1) • epSymProj) *
        (1 + a • epNilpotent v) := by
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_epSymProj, haμ, exp_of_sq_zero hnil]
  ext i
  rw [timeEvolution_def, Matrix.toLpLin_apply, hexp]
  have hleft : WithLp.ofLp leftSiteVec = ![(1 : ℂ), 0, 0] := by
    ext j; fin_cases j <;> simp
  rw [hleft]
  have hmul : (v : ℂ) * (t : ℂ) / (Real.sqrt 2 : ℂ) =
      (v : ℂ) * (t : ℂ) * (Real.sqrt 2 : ℂ) / 2 := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro h; rw [h] at h2; norm_num at h2
    field_simp [hne]; linear_combination -(v : ℂ) * (t : ℂ) * h2
  fin_cases i <;>
    simp [a, epSymProj, epNilpotent, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Complex.ofReal_mul, Complex.ofReal_div, hmul] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-! ### Long-Time Relaxation (`t → ∞`) -/

private theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) Filter.atTop (nhds 0) :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.tendsto_id.const_mul_atTop hc)).congr fun t ↦ by simp [neg_mul]

private theorem tendsto_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t)) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Filter.tendsto_id.const_mul_atTop hc)
  have h' : Filter.Tendsto (fun t : ℝ ↦ c⁻¹ * ((c * t) ^ 1 * Real.exp (-(c * t))))
      Filter.atTop (nhds (c⁻¹ * 0)) := h.const_mul c⁻¹
  rw [mul_zero] at h'
  refine h'.congr fun t ↦ ?_
  simp only [pow_one]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, neg_mul]

/-- Long-time relaxation: for all `v > 0` and `γ > 0`, `timeEvolution v γ t` converges to the
dark-state limit `(1 / 2) • antisymEigvec` as `t → ∞` (both away from and at the exceptional
point `γ = √2 * v`). -/
theorem tendsto_timeEvolution_atTop {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) :
    Filter.Tendsto (timeEvolution v γ) Filter.atTop (nhds ((1 / 2 : ℂ) • antisymEigvec)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  by_cases h_ep : γ = Real.sqrt 2 * v
  · subst h_ep
    let c : ℝ := Real.sqrt 2 * v
    have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hv
    let w₀ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![(1 / 2 : ℂ), 0, 1 / 2]
    let w₁ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2
      ![((v / Real.sqrt 2 : ℝ) : ℂ), Complex.I * (v : ℂ), ((v / Real.sqrt 2 : ℝ) : ℂ)]
    have hsplit : ∀ t : ℝ,
        timeEvolution v (Real.sqrt 2 * v) t - (1 / 2 : ℂ) • antisymEigvec =
          Complex.exp (-((c * t : ℝ) : ℂ)) • (w₀ + (t : ℂ) • w₁) := by
      intro t
      rw [timeEvolution_at_ep, add_sub_cancel_left]
      congr 1; ext i; fin_cases i <;>
        simp [w₀, w₁, Complex.ofReal_mul, Complex.ofReal_div] <;> ring
    have hlim : Filter.Tendsto
        (fun t : ℝ ↦ ‖w₀‖ * Real.exp (-c * t) + ‖w₁‖ * (t * Real.exp (-c * t)))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_exp_neg_mul_atTop hc).const_mul ‖w₀‖).add
        ((tendsto_mul_exp_neg_mul_atTop hc).const_mul ‖w₁‖)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hsplit t, norm_smul]
    have hcexp : ‖Complex.exp (-((c * t : ℝ) : ℂ))‖ = Real.exp (-c * t) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
    have hvec : ‖w₀ + (t : ℂ) • w₁‖ ≤ ‖w₀‖ + t * ‖w₁‖ := by
      calc ‖w₀ + (t : ℂ) • w₁‖ ≤ ‖w₀‖ + ‖(t : ℂ) • w₁‖ := norm_add_le _ _
        _ = ‖w₀‖ + t * ‖w₁‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    calc ‖Complex.exp (-((c * t : ℝ) : ℂ))‖ * ‖w₀ + (t : ℂ) • w₁‖
        = Real.exp (-c * t) * ‖w₀ + (t : ℂ) • w₁‖ := by rw [hcexp]
      _ ≤ Real.exp (-c * t) * (‖w₀‖ + t * ‖w₁‖) :=
          mul_le_mul_of_nonneg_left hvec (Real.exp_pos _).le
      _ = ‖w₀‖ * Real.exp (-c * t) + ‖w₁‖ * (t * Real.exp (-c * t)) := by ring
  · let cP : ℂ := eigMinus v γ / (2 * (v : ℂ) * (eigMinus v γ - eigPlus v γ))
    let cM : ℂ := -eigPlus v γ / (2 * (v : ℂ) * (eigMinus v γ - eigPlus v γ))
    let A : ℝ := ‖cP‖ * ‖eigvecPlus v γ‖
    let B : ℝ := ‖cM‖ * ‖eigvecMinus v γ‖
    have hPpos : 0 < -(eigPlus v γ).im := neg_pos.mpr (eigPlus_im_neg hv hγ)
    have hMpos : 0 < -(eigMinus v γ).im := neg_pos.mpr (eigMinus_im_neg v hγ)
    have hlim : Filter.Tendsto
        (fun t : ℝ ↦
          A * Real.exp (-(-(eigPlus v γ).im) * t) +
            B * Real.exp (-(-(eigMinus v γ).im) * t))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_exp_neg_mul_atTop hPpos).const_mul A).add
        ((tendsto_exp_neg_mul_atTop hMpos).const_mul B)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hlim
    rw [timeEvolution_eq_of_ne_ep hv hγ.le h_ep, add_assoc, add_sub_cancel_left]
    calc ‖(cP * Complex.exp (-Complex.I * eigPlus v γ * (t : ℂ))) • eigvecPlus v γ +
            (cM * Complex.exp (-Complex.I * eigMinus v γ * (t : ℂ))) • eigvecMinus v γ‖
        ≤ ‖(cP * Complex.exp (-Complex.I * eigPlus v γ * (t : ℂ))) • eigvecPlus v γ‖ +
            ‖(cM * Complex.exp (-Complex.I * eigMinus v γ * (t : ℂ))) • eigvecMinus v γ‖ :=
          norm_add_le _ _
      _ = A * Real.exp (-(-(eigPlus v γ).im) * t) +
            B * Real.exp (-(-(eigMinus v γ).im) * t) := by
          simp only [A, B, norm_smul, norm_mul, norm_cexp_neg_I_mul, neg_neg]
          ring

/-- Total norm squared approaches `1 / 2` as `t → ∞` (half the initial probability escapes). -/
theorem tendsto_norm_sq_timeEvolution_atTop {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) :
    Filter.Tendsto (fun t ↦ ‖timeEvolution v γ t‖ ^ 2) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hnorm : ‖(1 / 2 : ℂ) • antisymEigvec‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [antisymEigvec_apply]; norm_num
  rw [← hnorm]
  exact (continuous_norm.pow 2).continuousAt.tendsto.comp (tendsto_timeEvolution_atTop hv hγ)

/-- Left-site population approaches `1 / 4` as `t → ∞`. -/
theorem tendsto_norm_sq_timeEvolution_left_atTop {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) :
    Filter.Tendsto (fun t ↦ ‖timeEvolution v γ t 0‖ ^ 2) Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have h0 : ‖((1 / 2 : ℂ) • antisymEigvec) 0‖ ^ 2 = (1 / 4 : ℝ) := by
    simp [antisymEigvec_apply]; norm_num
  rw [← h0]
  exact ((continuous_norm.comp
    (PiLp.continuous_apply 2 _ (0 : Fin 3))).pow 2).continuousAt.tendsto.comp
      (tendsto_timeEvolution_atTop hv hγ)

/-- Center (absorbing) site population approaches `0` as `t → ∞`. -/
theorem tendsto_norm_sq_timeEvolution_center_atTop {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) :
    Filter.Tendsto (fun t ↦ ‖timeEvolution v γ t 1‖ ^ 2) Filter.atTop (nhds (0 : ℝ)) := by
  have h1 : ‖((1 / 2 : ℂ) • antisymEigvec) 1‖ ^ 2 = (0 : ℝ) := by
    simp [antisymEigvec_apply]
  rw [← h1]
  exact ((continuous_norm.comp
    (PiLp.continuous_apply 2 _ (1 : Fin 3))).pow 2).continuousAt.tendsto.comp
      (tendsto_timeEvolution_atTop hv hγ)

/-- Right-site population approaches `1 / 4` as `t → ∞` (symmetric dark-state transfer). -/
theorem tendsto_norm_sq_timeEvolution_right_atTop {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) :
    Filter.Tendsto (fun t ↦ ‖timeEvolution v γ t 2‖ ^ 2) Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have h2 : ‖((1 / 2 : ℂ) • antisymEigvec) 2‖ ^ 2 = (1 / 4 : ℝ) := by
    simp [antisymEigvec_apply]; norm_num
  rw [← h2]
  exact ((continuous_norm.comp
    (PiLp.continuous_apply 2 _ (2 : Fin 3))).pow 2).continuousAt.tendsto.comp
      (tendsto_timeEvolution_atTop hv hγ)

/-! ### Large-`γ` Eigenvalue Asymptotics (Eq. 148) -/

private theorem half_le_sqrt_disc {v γ : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) :
    γ / 2 ≤ Real.sqrt (γ ^ 2 - 2 * v ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith)

private theorem sqrt_disc_le {v γ : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) :
    Real.sqrt (γ ^ 2 - 2 * v ^ 2) ≤ γ :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

private theorem gamma_sub_sqrt_disc_eq {v γ : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) :
    γ - Real.sqrt (γ ^ 2 - 2 * v ^ 2) = 2 * v ^ 2 / (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) := by
  have h2 : 2 * v ^ 2 ≤ γ ^ 2 := by nlinarith
  have hs : 0 ≤ Real.sqrt (γ ^ 2 - 2 * v ^ 2) := Real.sqrt_nonneg _
  have hden : γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2) ≠ 0 := by linarith
  rw [eq_div_iff hden]
  linear_combination -(Real.sq_sqrt (sub_nonneg.mpr h2))

private theorem eigPlus_im_sub_asymp_eq {v γ : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) :
    (eigPlus v γ).im - (-v ^ 2 / γ) =
      -2 * v ^ 4 / (γ * (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) ^ 2) := by
  have h2 : 2 * v ^ 2 ≤ γ ^ 2 := by nlinarith
  have hγpos : 0 < γ := by linarith
  have hs : 0 ≤ Real.sqrt (γ ^ 2 - 2 * v ^ 2) := Real.sqrt_nonneg _
  have hden : γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2) ≠ 0 := by linarith
  have hdiff := gamma_sub_sqrt_disc_eq hv hγ
  rw [eigPlus_im_of_ep_le h2]
  calc (-γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) - (-v ^ 2 / γ)
      = -(2 * v ^ 2 / (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2))) + v ^ 2 / γ := by
          rw [← hdiff]; ring
    _ = v ^ 2 * (-(γ - Real.sqrt (γ ^ 2 - 2 * v ^ 2)) /
          (γ * (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)))) := by
          field_simp [hγpos.ne', hden]; ring
    _ = -2 * v ^ 4 / (γ * (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) ^ 2) := by
          rw [hdiff]; field_simp [hγpos.ne', hden]

private theorem eigPlus_sub_asymp_eq {v γ : ℝ} (h2 : 2 * v ^ 2 ≤ γ ^ 2) :
    eigPlus v γ - (-Complex.I * (v : ℂ) ^ 2 / (γ : ℂ)) =
      Complex.I * (((eigPlus v γ).im - (-v ^ 2 / γ) : ℝ) : ℂ) := by
  have heig : eigPlus v γ = Complex.I * ((eigPlus v γ).im : ℂ) :=
    Complex.ext (by simp [eigPlus_re_of_ep_le h2]) (by simp)
  conv_lhs => rw [heig]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow]
  ring

/-- Large-`γ` asymptotic error bound for `eigPlus` (Eq. 148): `|λ₊ - (-i v² / γ)| ≤ 2 γ (v / γ)⁴`
for all `γ ≥ 2 v > 0`. -/
theorem norm_eigPlus_sub_asymp_le {v γ : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) :
    ‖eigPlus v γ - (-Complex.I * (v : ℂ) ^ 2 / (γ : ℂ))‖ ≤ 2 * γ * (v / γ) ^ 4 := by
  have h2 : 2 * v ^ 2 ≤ γ ^ 2 := by nlinarith
  have hγpos : 0 < γ := by linarith
  rw [eigPlus_sub_asymp_eq h2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, eigPlus_im_sub_asymp_eq hv hγ]
  have hs : 0 ≤ Real.sqrt (γ ^ 2 - 2 * v ^ 2) := Real.sqrt_nonneg _
  have hden_pos : 0 < γ * (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) ^ 2 := by positivity
  have hnum_nonpos : -2 * v ^ 4 ≤ 0 := by nlinarith [pow_nonneg hv.le 4]
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum_nonpos hden_pos.le)]
  have hneg : -(-2 * v ^ 4 / (γ * (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) ^ 2)) =
      2 * v ^ 4 / (γ * (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) ^ 2) := by ring
  rw [hneg]
  have hcub : γ ^ 3 ≤ γ * (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) ^ 2 := by
    have hsq : γ ^ 2 ≤ (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) ^ 2 := by nlinarith
    calc γ ^ 3 = γ * γ ^ 2 := by ring
      _ ≤ γ * (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hγpos.le
  calc 2 * v ^ 4 / (γ * (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) ^ 2)
      ≤ 2 * v ^ 4 / γ ^ 3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hcub
    _ = 2 * γ * (v / γ) ^ 4 := by field_simp [hγpos.ne']

/-- Large-`γ` asymptotic error bound for `eigMinus` (Eq. 148):
`|λ₋ - (-2 i γ + i v² / γ)| ≤ 2 γ (v / γ)⁴` for all `γ ≥ 2 v > 0`. -/
theorem norm_eigMinus_sub_asymp_le {v γ : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) :
    ‖eigMinus v γ - (-2 * Complex.I * (γ : ℂ) + Complex.I * (v : ℂ) ^ 2 / (γ : ℂ))‖ ≤
      2 * γ * (v / γ) ^ 4 := by
  have heq : eigMinus v γ - (-2 * Complex.I * (γ : ℂ) + Complex.I * (v : ℂ) ^ 2 / (γ : ℂ)) =
      -(eigPlus v γ - (-Complex.I * (v : ℂ) ^ 2 / (γ : ℂ))) := by
    linear_combination eigPlus_add_eigMinus v γ
  rw [heq, norm_neg]
  exact norm_eigPlus_sub_asymp_le hv hγ

/-! ### Large-`γ` Eigenvector Errata (Eq. 154) and Repaired Eigenvectors -/

/-- Paper's Eq. (`eqn_eigvec_3x3_gam_large`) approximation for `φ₊` (wrong sign on `-i ε`). -/
noncomputable def paperAsympEigvecPlus (v γ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 2 : ℂ)⁻¹ • WithLp.toLp 2 ![(1 : ℂ), -(Complex.I * ((v : ℂ) / (γ : ℂ))), 1]

theorem paperAsympEigvecPlus_def (v γ : ℝ) :
    paperAsympEigvecPlus v γ =
      (Real.sqrt 2 : ℂ)⁻¹ • WithLp.toLp 2 ![(1 : ℂ), -(Complex.I * ((v : ℂ) / (γ : ℂ))), 1] := by
  rfl

@[simp]
theorem paperAsympEigvecPlus_apply (v γ : ℝ) (i : Fin 3) :
    paperAsympEigvecPlus v γ i =
      (Real.sqrt 2 : ℂ)⁻¹ * ![(1 : ℂ), -(Complex.I * ((v : ℂ) / (γ : ℂ))), 1] i := by rfl

/-- Paper's Eq. (`eqn_eigvec_3x3_gam_large`) approximation for `φ₋` (outer entries `ε` instead of
`ε / 2`). -/
noncomputable def paperAsympEigvecMinus (v γ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![(v : ℂ) / (γ : ℂ), Complex.I, (v : ℂ) / (γ : ℂ)]

theorem paperAsympEigvecMinus_def (v γ : ℝ) :
    paperAsympEigvecMinus v γ =
      WithLp.toLp 2 ![(v : ℂ) / (γ : ℂ), Complex.I, (v : ℂ) / (γ : ℂ)] := by rfl

@[simp]
theorem paperAsympEigvecMinus_apply (v γ : ℝ) (i : Fin 3) :
    paperAsympEigvecMinus v γ i =
      ![(v : ℂ) / (γ : ℂ), Complex.I, (v : ℂ) / (γ : ℂ)] i := by rfl

/-- Repaired leading-order normalized eigenvector for `λ₊`: `(1 / √2) (1, +i ε, 1)^T`. -/
noncomputable def repairedAsympEigvecPlus (v γ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 2 : ℂ)⁻¹ • WithLp.toLp 2 ![(1 : ℂ), Complex.I * ((v : ℂ) / (γ : ℂ)), 1]

theorem repairedAsympEigvecPlus_def (v γ : ℝ) :
    repairedAsympEigvecPlus v γ =
      (Real.sqrt 2 : ℂ)⁻¹ • WithLp.toLp 2 ![(1 : ℂ), Complex.I * ((v : ℂ) / (γ : ℂ)), 1] := by
  rfl

@[simp]
theorem repairedAsympEigvecPlus_apply (v γ : ℝ) (i : Fin 3) :
    repairedAsympEigvecPlus v γ i =
      (Real.sqrt 2 : ℂ)⁻¹ * ![(1 : ℂ), Complex.I * ((v : ℂ) / (γ : ℂ)), 1] i := by rfl

/-- Repaired leading-order eigenvector for `λ₋`: `(ε / 2, i, ε / 2)^T`. -/
noncomputable def repairedAsympEigvecMinus (v γ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![(v : ℂ) / (2 * (γ : ℂ)), Complex.I, (v : ℂ) / (2 * (γ : ℂ))]

theorem repairedAsympEigvecMinus_def (v γ : ℝ) :
    repairedAsympEigvecMinus v γ =
      WithLp.toLp 2 ![(v : ℂ) / (2 * (γ : ℂ)), Complex.I, (v : ℂ) / (2 * (γ : ℂ))] := by rfl

@[simp]
theorem repairedAsympEigvecMinus_apply (v γ : ℝ) (i : Fin 3) :
    repairedAsympEigvecMinus v γ i =
      ![(v : ℂ) / (2 * (γ : ℂ)), Complex.I, (v : ℂ) / (2 * (γ : ℂ))] i := by rfl

private theorem eigPlus_eq_I_mul {v γ : ℝ} (h2 : 2 * v ^ 2 ≤ γ ^ 2) :
    eigPlus v γ = Complex.I * ((-(γ - Real.sqrt (γ ^ 2 - 2 * v ^ 2)) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [eigPlus_re_of_ep_le h2, eigPlus_im_of_ep_le h2]; ring

private theorem eigMinus_eq_I_mul {v γ : ℝ} (h2 : 2 * v ^ 2 ≤ γ ^ 2) :
    eigMinus v γ = Complex.I * ((-(γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [eigMinus_re_of_ep_le h2, eigMinus_im_of_ep_le h2]; ring

private theorem eigPlus_im_sub_asymp_le_v_eps2 {v γ : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) :
    |(eigPlus v γ).im - (-v ^ 2 / γ)| ≤ v * (v / γ) ^ 2 := by
  have h2 : 2 * v ^ 2 ≤ γ ^ 2 := by nlinarith
  have hγpos : 0 < γ := by linarith
  have hε : v / γ ≤ 1 / 2 := by rw [div_le_iff₀ hγpos]; linarith
  have hnorm := norm_eigPlus_sub_asymp_le hv hγ
  rw [eigPlus_sub_asymp_eq h2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs] at hnorm
  calc |(eigPlus v γ).im - (-v ^ 2 / γ)| ≤ 2 * γ * (v / γ) ^ 4 := hnorm
    _ = 2 * (v / γ) * (v * (v / γ) ^ 2) := by field_simp [hγpos.ne']
    _ ≤ 1 * (v * (v / γ) ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = v * (v / γ) ^ 2 := one_mul _

/-- Case-1 erratum disproof for Eq. (`eqn_eigvec_3x3_gam_large`)
(`dynamical_tunneling_absorbing_barrier.tex:154`): for all `v > 0` and `γ ≥ 2 v`, both asymptotic
eigenvectors in Eq. (`154`) incur `O(v)` eigenvalue residuals (`≥ 2 v` and `≥ v`), rather than
`O(v ε²)`. -/
theorem paper_asymp_eigvec_erratum :
    (∀ v > 0, ∀ γ ≥ 2 * v,
      2 * v ≤ ‖(threeSiteHamiltonian v γ).toEuclideanLin (paperAsympEigvecPlus v γ) -
        eigPlus v γ • paperAsympEigvecPlus v γ‖) ∧
    (∀ v > 0, ∀ γ ≥ 2 * v,
      v ≤ ‖(threeSiteHamiltonian v γ).toEuclideanLin (paperAsympEigvecMinus v γ) -
        eigMinus v γ • paperAsympEigvecMinus v γ‖) := by
  refine ⟨fun v hv γ hγ ↦ ?_, fun v hv γ hγ ↦ ?_⟩
  · have h2 : 2 * v ^ 2 ≤ γ ^ 2 := by nlinarith
    have hγpos : 0 < γ := by linarith
    let s := Real.sqrt (γ ^ 2 - 2 * v ^ 2)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsle : s ≤ γ := sqrt_disc_le hv hγ
    let res := (threeSiteHamiltonian v γ).toEuclideanLin (paperAsympEigvecPlus v γ) -
      eigPlus v γ • paperAsympEigvecPlus v γ
    have hres1 : res 1 = (Real.sqrt 2 : ℂ)⁻¹ *
        ((-4 * v + (γ - s) * (v / γ) : ℝ) : ℂ) := by
      simp [res, Matrix.toLpLin_apply, paperAsympEigvecPlus_def, eigPlus_eq_I_mul h2,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, s]
      field_simp [hγpos.ne']; ring_nf; simp [Complex.I_sq]; ring
    have hmag : 3 * v ≤ |(-4 * v + (γ - s) * (v / γ))| := by
      have hsub : (γ - s) * (v / γ) ≤ v := by
        calc (γ - s) * (v / γ) ≤ γ * (v / γ) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hv.le hγpos.le)
          _ = v := mul_div_cancel₀ v hγpos.ne'
      rw [abs_of_nonpos (by linarith)]; linarith
    have hsq2 : 2 * Real.sqrt 2 ≤ 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * v ≤ 3 * v / Real.sqrt 2 := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
      _ ≤ |(-4 * v + (γ - s) * (v / γ))| / Real.sqrt 2 :=
          div_le_div_of_nonneg_right hmag (Real.sqrt_nonneg _)
      _ = ‖res 1‖ := by
          rw [hres1, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, inv_mul_eq_div]
      _ ≤ ‖res‖ := PiLp.norm_apply_le res 1
  · have h2 : 2 * v ^ 2 ≤ γ ^ 2 := by nlinarith
    have h4 : 4 * v ^ 2 ≤ γ ^ 2 := by nlinarith
    have hγpos : 0 < γ := by linarith
    let s := Real.sqrt (γ ^ 2 - 2 * v ^ 2)
    let res := (threeSiteHamiltonian v γ).toEuclideanLin (paperAsympEigvecMinus v γ) -
      eigMinus v γ • paperAsympEigvecMinus v γ
    have hres0 : res 0 = Complex.I * ((s * (v / γ) : ℝ) : ℂ) := by
      simp [res, Matrix.toLpLin_apply, paperAsympEigvecMinus_def, eigMinus_eq_I_mul h2,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, s]
      field_simp [hγpos.ne']; ring
    have hres2 : res 2 = res 0 := by
      rw [hres0]
      simp [res, Matrix.toLpLin_apply, paperAsympEigvecMinus_def, eigMinus_eq_I_mul h2,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, s]
      field_simp [hγpos.ne']; ring
    have hnorm0 : ‖res 0‖ ^ 2 = (γ ^ 2 - 2 * v ^ 2) * (v / γ) ^ 2 := by
      rw [hres0, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr h2)]
    have hsq : v ^ 2 ≤ ‖res‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hres2, hnorm0]
      have hnum : γ ^ 2 * v ^ 2 ≤ 2 * (γ ^ 2 - 2 * v ^ 2) * v ^ 2 := by nlinarith
      have hge : v ^ 2 ≤ 2 * (γ ^ 2 - 2 * v ^ 2) * (v / γ) ^ 2 := by
        calc v ^ 2 = γ ^ 2 * v ^ 2 / γ ^ 2 := by field_simp [hγpos.ne']
          _ ≤ 2 * (γ ^ 2 - 2 * v ^ 2) * v ^ 2 / γ ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg γ)
          _ = 2 * (γ ^ 2 - 2 * v ^ 2) * (v / γ) ^ 2 := by ring
      linarith [sq_nonneg ‖res 1‖]
    nlinarith [norm_nonneg res]

/-- Repaired leading-order eigenvector `repairedAsympEigvecPlus` has `O(v ε²)` residual. -/
theorem repairedAsympEigvecPlus_residual_le {v γ : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) :
    ‖(threeSiteHamiltonian v γ).toEuclideanLin (repairedAsympEigvecPlus v γ) -
      eigPlus v γ • repairedAsympEigvecPlus v γ‖ ≤ 2 * v * (v / γ) ^ 2 := by
  have h2 : 2 * v ^ 2 ≤ γ ^ 2 := by nlinarith
  have hγpos : 0 < γ := by linarith
  let s := Real.sqrt (γ ^ 2 - 2 * v ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hdiff_le : γ - s ≤ 2 * v ^ 2 / γ := by
    rw [gamma_sub_sqrt_disc_eq hv hγ]
    exact div_le_div_of_nonneg_left (by positivity) hγpos (by linarith)
  let res := (threeSiteHamiltonian v γ).toEuclideanLin (repairedAsympEigvecPlus v γ) -
    eigPlus v γ • repairedAsympEigvecPlus v γ
  have hres0 : res 0 = (Real.sqrt 2 : ℂ)⁻¹ *
      (-(eigPlus v γ - (-Complex.I * (v : ℂ) ^ 2 / (γ : ℂ)))) := by
    simp [res, Matrix.toLpLin_apply, repairedAsympEigvecPlus_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hγpos.ne']
  have hres2 : res 2 = res 0 := by
    rw [hres0]
    simp [res, Matrix.toLpLin_apply, repairedAsympEigvecPlus_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hγpos.ne']
  have hres1 : res 1 = (Real.sqrt 2 : ℂ)⁻¹ *
      (-Complex.I * ((v : ℂ) / (γ : ℂ)) * eigPlus v γ) := by
    simp [res, Matrix.toLpLin_apply, repairedAsympEigvecPlus_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hγpos.ne']; ring_nf; simp [Complex.I_sq]
  have hn0 : ‖res 0‖ ≤ (Real.sqrt 2)⁻¹ * (v * (v / γ) ^ 2) := by
    rw [hres0, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_neg, eigPlus_sub_asymp_eq h2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (eigPlus_im_sub_asymp_le_v_eps2 hv hγ)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hn1 : ‖res 1‖ ≤ Real.sqrt 2 * (v * (v / γ) ^ 2) := by
    have heig : ‖eigPlus v γ‖ = γ - s := by
      rw [eigPlus_eq_I_mul h2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonpos (by linarith [sqrt_disc_le hv hγ])]
      dsimp [s]; ring
    rw [hres1, norm_mul, norm_mul, norm_mul, norm_inv, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hv.le, Real.norm_of_nonneg hγpos.le, heig]
    have h2le : v / γ * (γ - s) ≤ 2 * (v * (v / γ) ^ 2) := by
      calc v / γ * (γ - s) ≤ v / γ * (2 * v ^ 2 / γ) :=
            mul_le_mul_of_nonneg_left hdiff_le (div_nonneg hv.le hγpos.le)
        _ = 2 * (v * (v / γ) ^ 2) := by ring
    have hsq2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne']
      exact (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
    calc (Real.sqrt 2)⁻¹ * (v / γ * (γ - s))
        ≤ (Real.sqrt 2)⁻¹ * (2 * (v * (v / γ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2le (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = Real.sqrt 2 * (v * (v / γ) ^ 2) := by rw [← mul_assoc, hsq2]
  have hsq : ‖res‖ ^ 2 ≤ (2 * v * (v / γ) ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hres2]
    have h0sq := pow_le_pow_left₀ (norm_nonneg _) hn0 2
    have h1sq := pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hinv2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, hsq2]; norm_num
    rw [mul_pow, hinv2] at h0sq
    rw [mul_pow, hsq2] at h1sq
    calc ‖res 0‖ ^ 2 + ‖res 1‖ ^ 2 + ‖res 0‖ ^ 2
        ≤ 2 * (1 / 2 * (v * (v / γ) ^ 2) ^ 2) + 2 * (v * (v / γ) ^ 2) ^ 2 := by linarith
      _ ≤ 4 * (v * (v / γ) ^ 2) ^ 2 := by linarith [sq_nonneg (v * (v / γ) ^ 2)]
      _ = (2 * v * (v / γ) ^ 2) ^ 2 := by ring
  nlinarith [norm_nonneg res, show (0 : ℝ) ≤ 2 * v * (v / γ) ^ 2 by positivity]

/-- Repaired leading-order eigenvector `repairedAsympEigvecMinus` has `O(v ε²)` residual. -/
theorem repairedAsympEigvecMinus_residual_le {v γ : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) :
    ‖(threeSiteHamiltonian v γ).toEuclideanLin (repairedAsympEigvecMinus v γ) -
      eigMinus v γ • repairedAsympEigvecMinus v γ‖ ≤ 2 * v * (v / γ) ^ 2 := by
  have h2 : 2 * v ^ 2 ≤ γ ^ 2 := by nlinarith
  have hγpos : 0 < γ := by linarith
  let s := Real.sqrt (γ ^ 2 - 2 * v ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hdiff_le : γ - s ≤ 2 * v ^ 2 / γ := by
    rw [gamma_sub_sqrt_disc_eq hv hγ]
    exact div_le_div_of_nonneg_left (by positivity) hγpos (by linarith)
  let res := (threeSiteHamiltonian v γ).toEuclideanLin (repairedAsympEigvecMinus v γ) -
    eigMinus v γ • repairedAsympEigvecMinus v γ
  have hres0 : res 0 = -Complex.I * (((γ - s) * v / (2 * γ) : ℝ) : ℂ) := by
    simp [res, Matrix.toLpLin_apply, repairedAsympEigvecMinus_def, eigMinus_eq_I_mul h2,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, s]
    field_simp [hγpos.ne']; ring
  have hres2 : res 2 = res 0 := by
    rw [hres0]
    simp [res, Matrix.toLpLin_apply, repairedAsympEigvecMinus_def, eigMinus_eq_I_mul h2,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, s]
    field_simp [hγpos.ne']; ring
  have hres1 : res 1 = -(((eigPlus v γ).im - (-v ^ 2 / γ) : ℝ) : ℂ) := by
    have him := eigPlus_im_of_ep_le h2
    simp [res, Matrix.toLpLin_apply, repairedAsympEigvecMinus_def, eigMinus_eq_I_mul h2,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, him]
    field_simp [hγpos.ne']; ring_nf; simp [Complex.I_sq]; ring
  have hn0 : ‖res 0‖ ≤ v * (v / γ) ^ 2 := by
    rw [hres0, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (by linarith [sqrt_disc_le hv hγ]) hv.le)
        (by positivity))]
    calc (γ - s) * v / (2 * γ) ≤ (2 * v ^ 2 / γ) * v / (2 * γ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff_le hv.le) (by positivity)
      _ = v * (v / γ) ^ 2 := by ring
  have hn1 : ‖res 1‖ ≤ v * (v / γ) ^ 2 := by
    rw [hres1, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact eigPlus_im_sub_asymp_le_v_eps2 hv hγ
  have hsq : ‖res‖ ^ 2 ≤ (2 * v * (v / γ) ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hres2]
    have h0sq := pow_le_pow_left₀ (norm_nonneg _) hn0 2
    have h1sq := pow_le_pow_left₀ (norm_nonneg _) hn1 2
    calc ‖res 0‖ ^ 2 + ‖res 1‖ ^ 2 + ‖res 0‖ ^ 2 ≤ 3 * (v * (v / γ) ^ 2) ^ 2 := by linarith
      _ ≤ 4 * (v * (v / γ) ^ 2) ^ 2 := by linarith [sq_nonneg (v * (v / γ) ^ 2)]
      _ = (2 * v * (v / γ) ^ 2) ^ 2 := by ring
  nlinarith [norm_nonneg res, show (0 : ℝ) ≤ 2 * v * (v / γ) ^ 2 by positivity]

/-! ### Uniform Large-`γ` Time-Evolution Approximation and Eqs. (158), (163) Errata -/

/-- Paper's Eq. (`163`) large-`γ` time-evolution approximation
(`dynamical_tunneling_absorbing_barrier.tex:163`). -/
noncomputable def paperAsympEvolution (v γ t : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  (1 / 2 : ℂ) • WithLp.toLp 2
    ![((1 + Real.exp (-γ * (v / γ) ^ 2 * t) : ℝ) : ℂ),
      ((v / γ / Real.sqrt 2 * Real.exp (-2 * γ * t) : ℝ) : ℂ),
      ((-1 + Real.exp (-γ * (v / γ) ^ 2 * t) : ℝ) : ℂ)]

theorem paperAsympEvolution_def (v γ t : ℝ) :
    paperAsympEvolution v γ t = (1 / 2 : ℂ) • WithLp.toLp 2
      ![((1 + Real.exp (-γ * (v / γ) ^ 2 * t) : ℝ) : ℂ),
        ((v / γ / Real.sqrt 2 * Real.exp (-2 * γ * t) : ℝ) : ℂ),
        ((-1 + Real.exp (-γ * (v / γ) ^ 2 * t) : ℝ) : ℂ)] := by rfl

@[simp]
theorem paperAsympEvolution_apply (v γ t : ℝ) (i : Fin 3) :
    paperAsympEvolution v γ t i = (2⁻¹ : ℂ) *
      ![1 + Complex.exp (-((γ : ℂ) * ((v : ℂ) / (γ : ℂ)) ^ 2 * (t : ℂ))),
        (v : ℂ) / (γ : ℂ) / (Real.sqrt 2 : ℂ) * Complex.exp (-(2 * (γ : ℂ) * (t : ℂ))),
        -1 + Complex.exp (-((γ : ℂ) * ((v : ℂ) / (γ : ℂ)) ^ 2 * (t : ℂ)))] i := by
  rw [paperAsympEvolution_def, PiLp.smul_apply, smul_eq_mul, one_div]
  fin_cases i <;> simp

/-- Repaired uniform large-`γ` time-evolution approximation with the corrected imaginary
central-site amplitude `(i ε / 2) (e^{-γ ε² t} - e^{-2 γ t})`. -/
noncomputable def repairedAsympEvolution (v γ t : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  (1 / 2 : ℂ) • WithLp.toLp 2
    ![((1 + Real.exp (-γ * (v / γ) ^ 2 * t) : ℝ) : ℂ),
      Complex.I * ((v / γ : ℝ) : ℂ) *
        ((Real.exp (-γ * (v / γ) ^ 2 * t) - Real.exp (-2 * γ * t) : ℝ) : ℂ),
      ((-1 + Real.exp (-γ * (v / γ) ^ 2 * t) : ℝ) : ℂ)]

theorem repairedAsympEvolution_def (v γ t : ℝ) :
    repairedAsympEvolution v γ t = (1 / 2 : ℂ) • WithLp.toLp 2
      ![((1 + Real.exp (-γ * (v / γ) ^ 2 * t) : ℝ) : ℂ),
        Complex.I * ((v / γ : ℝ) : ℂ) *
          ((Real.exp (-γ * (v / γ) ^ 2 * t) - Real.exp (-2 * γ * t) : ℝ) : ℂ),
        ((-1 + Real.exp (-γ * (v / γ) ^ 2 * t) : ℝ) : ℂ)] := by rfl

@[simp]
theorem repairedAsympEvolution_apply (v γ t : ℝ) (i : Fin 3) :
    repairedAsympEvolution v γ t i = (2⁻¹ : ℂ) *
      ![1 + Complex.exp (-((γ : ℂ) * ((v : ℂ) / (γ : ℂ)) ^ 2 * (t : ℂ))),
        Complex.I * ((v : ℂ) / (γ : ℂ)) *
          (Complex.exp (-((γ : ℂ) * ((v : ℂ) / (γ : ℂ)) ^ 2 * (t : ℂ))) -
            Complex.exp (-(2 * (γ : ℂ) * (t : ℂ)))),
        -1 + Complex.exp (-((γ : ℂ) * ((v : ℂ) / (γ : ℂ)) ^ 2 * (t : ℂ)))] i := by
  rw [repairedAsympEvolution_def, PiLp.smul_apply, smul_eq_mul, one_div]
  fin_cases i <;> simp

private theorem exp_neg_sub_exp_neg_bounds {a b t : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (ht : 0 ≤ t) :
    0 ≤ Real.exp (-b * t) - Real.exp (-a * t) ∧
      Real.exp (-b * t) - Real.exp (-a * t) ≤ (a - b) / b := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)), ?_⟩
  have h1 : 1 - Real.exp (-(a - b) * t) ≤ (a - b) * t := by
    linarith [Real.add_one_le_exp (-(a - b) * t)]
  have h2 : b * t * Real.exp (-b * t) ≤ 1 := by
    have hexp : Real.exp (b * t) * Real.exp (-b * t) = 1 := by
      rw [← Real.exp_add]
      have hz : b * t + -b * t = 0 := by ring
      rw [hz, Real.exp_zero]
    calc b * t * Real.exp (-b * t) ≤ Real.exp (b * t) * Real.exp (-b * t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (b * t)])
            (Real.exp_pos _).le
      _ = 1 := hexp
  have h3 : t * Real.exp (-b * t) ≤ 1 / b := by rw [le_div_iff₀ hb]; linarith
  calc Real.exp (-b * t) - Real.exp (-a * t)
      = Real.exp (-b * t) * (1 - Real.exp (-(a - b) * t)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-b * t) * ((a - b) * t) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (a - b) * (t * Real.exp (-b * t)) := by ring
    _ ≤ (a - b) * (1 / b) := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hba)
    _ = (a - b) / b := by ring

private theorem exp_slow_sub_asymp_le {v γ t : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) (ht : 0 ≤ t) :
    |Real.exp (-(γ - Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * t) -
        Real.exp (-(γ * (v / γ) ^ 2) * t)| ≤ 2 * (v / γ) ^ 2 := by
  let s := Real.sqrt (γ ^ 2 - 2 * v ^ 2)
  have hγpos : 0 < γ := by linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hγs_pos : 0 < γ + s := by linarith
  have hγs_ge : γ ≤ γ + s := by linarith
  have hα : γ - s = 2 * v ^ 2 / (γ + s) := gamma_sub_sqrt_disc_eq hv hγ
  have hβ : γ * (v / γ) ^ 2 = v ^ 2 / γ := by field_simp [hγpos.ne']
  have hβ_pos : 0 < v ^ 2 / γ := by positivity
  have hle : v ^ 2 / γ ≤ 2 * v ^ 2 / (γ + s) := by
    calc v ^ 2 / γ = 2 * v ^ 2 / (2 * γ) := by ring
      _ ≤ 2 * v ^ 2 / (γ + s) :=
          div_le_div_of_nonneg_left (by positivity) hγs_pos (by linarith [sqrt_disc_le hv hγ])
  have hdiff : 2 * v ^ 2 / (γ + s) - v ^ 2 / γ ≤ 2 * (v ^ 2 / γ) * (v / γ) ^ 2 := by
    calc 2 * v ^ 2 / (γ + s) - v ^ 2 / γ
        = v ^ 2 * (γ - s) / (γ * (γ + s)) := by field_simp [hγpos.ne', hγs_pos.ne']; ring
      _ = v ^ 2 * (2 * v ^ 2 / (γ + s)) / (γ * (γ + s)) := by rw [hα]
      _ = 2 * v ^ 4 / (γ * (γ + s) ^ 2) := by field_simp [hγpos.ne', hγs_pos.ne']
      _ ≤ 2 * v ^ 4 / (γ * γ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγpos.le hγs_ge 2) hγpos.le)
      _ = 2 * (v ^ 2 / γ) * (v / γ) ^ 2 := by ring
  have hexp := exp_neg_sub_exp_neg_bounds hβ_pos hle ht
  rw [hα, hβ, abs_sub_comm, abs_of_nonneg hexp.1]
  calc Real.exp (-(v ^ 2 / γ) * t) - Real.exp (-(2 * v ^ 2 / (γ + s)) * t)
      ≤ (2 * v ^ 2 / (γ + s) - v ^ 2 / γ) / (v ^ 2 / γ) := hexp.2
    _ ≤ (2 * (v ^ 2 / γ) * (v / γ) ^ 2) / (v ^ 2 / γ) :=
        div_le_div_of_nonneg_right hdiff hβ_pos.le
    _ = 2 * (v / γ) ^ 2 := by field_simp [hβ_pos.ne']

private theorem exp_fast_sub_asymp_le {v γ t : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) (ht : 0 ≤ t) :
    |Real.exp (-(γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * t) - Real.exp (-(2 * γ) * t)| ≤
      2 * (v / γ) ^ 2 := by
  let s := Real.sqrt (γ ^ 2 - 2 * v ^ 2)
  have hγpos : 0 < γ := by linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hα_pos : 0 < γ + s := by linarith
  have hα_le : γ + s ≤ 2 * γ := by linarith [sqrt_disc_le hv hγ]
  have hdiff : 2 * γ - (γ + s) ≤ 2 * γ * (v / γ) ^ 2 := by
    calc 2 * γ - (γ + s) = γ - s := by ring
      _ = 2 * v ^ 2 / (γ + s) := gamma_sub_sqrt_disc_eq hv hγ
      _ ≤ 2 * v ^ 2 / γ := div_le_div_of_nonneg_left (by positivity) hγpos (by linarith)
      _ = 2 * γ * (v / γ) ^ 2 := by field_simp [hγpos.ne']
  have hexp := exp_neg_sub_exp_neg_bounds hα_pos hα_le ht
  rw [abs_of_nonneg hexp.1]
  calc Real.exp (-(γ + s) * t) - Real.exp (-(2 * γ) * t)
      ≤ (2 * γ - (γ + s)) / (γ + s) := hexp.2
    _ ≤ (2 * γ * (v / γ) ^ 2) / (γ + s) := div_le_div_of_nonneg_right hdiff hα_pos.le
    _ ≤ (2 * γ * (v / γ) ^ 2) / γ :=
        div_le_div_of_nonneg_left (by positivity) hγpos (by linarith)
    _ = 2 * (v / γ) ^ 2 := by field_simp [hγpos.ne']

private theorem vec3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := by simp
private theorem vec3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := by simp
private theorem vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := by simp

private theorem toLp_vec3_0 {α : Type*} (a b c : α) :
    (WithLp.toLp 2 ![a, b, c] : PiLp 2 fun _ : Fin 3 ↦ α) 0 = a := by simp
private theorem toLp_vec3_1 {α : Type*} (a b c : α) :
    (WithLp.toLp 2 ![a, b, c] : PiLp 2 fun _ : Fin 3 ↦ α) 1 = b := by simp
private theorem toLp_vec3_2 {α : Type*} (a b c : α) :
    (WithLp.toLp 2 ![a, b, c] : PiLp 2 fun _ : Fin 3 ↦ α) 2 = c := by simp

private theorem timeEvolution_real_exp_coords {v γ : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) (t : ℝ) :
    let s := Real.sqrt (γ ^ 2 - 2 * v ^ 2)
    let αP := γ - s
    let αM := γ + s
    timeEvolution v γ t 0 = (1 / 2 : ℂ) +
        (((αM / (4 * s) * Real.exp (-αP * t) - αP / (4 * s) * Real.exp (-αM * t) : ℝ) : ℂ)) ∧
      timeEvolution v γ t 1 = Complex.I *
        (((v / (2 * s) * (Real.exp (-αP * t) - Real.exp (-αM * t)) : ℝ) : ℂ)) ∧
      timeEvolution v γ t 2 = -(1 / 2 : ℂ) +
        (((αM / (4 * s) * Real.exp (-αP * t) - αP / (4 * s) * Real.exp (-αM * t) : ℝ) : ℂ)) := by
  intro s αP αM
  have h2 : 2 * v ^ 2 ≤ γ ^ 2 := by nlinarith
  have hγpos : 0 < γ := by linarith
  have hspos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hne_ep : γ ≠ Real.sqrt 2 * v := by
    intro heq
    have hsq : γ ^ 2 = 2 * v ^ 2 := by rw [heq, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have hcexpP : Complex.exp (-Complex.I * eigPlus v γ * (t : ℂ)) = (Real.exp (-αP * t) : ℂ) := by
    rw [eigPlus_eq_I_mul h2, Complex.ofReal_exp]
    congr 1; dsimp [αP, s]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub]
    ring_nf; rw [Complex.I_sq]; ring
  have hcexpM : Complex.exp (-Complex.I * eigMinus v γ * (t : ℂ)) = (Real.exp (-αM * t) : ℂ) := by
    rw [eigMinus_eq_I_mul h2, Complex.ofReal_exp]
    congr 1; dsimp [αM, s]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add]
    ring_nf; rw [Complex.I_sq]; ring
  have hdiff : eigMinus v γ - eigPlus v γ = Complex.I * ((-2 * s : ℝ) : ℂ) := by
    rw [eigMinus_eq_I_mul h2, eigPlus_eq_I_mul h2]
    dsimp [s]; push_cast; ring
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
  have hprod : eigPlus v γ * eigMinus v γ = -2 * (v : ℂ) ^ 2 := eigPlus_mul_eigMinus v γ
  rw [timeEvolution_eq_of_ne_ep hv hγpos.le hne_ep t]
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, antisymEigvec_apply,
      eigvecPlus_apply, eigvecMinus_apply, vec3_0]
    rw [hcexpP, hcexpM, hdiff, eigPlus_eq_I_mul h2, eigMinus_eq_I_mul h2]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
    generalize (Real.exp (-αP * t) : ℂ) = eP
    generalize (Real.exp (-αM * t) : ℂ) = eM
    dsimp [αP, αM, s]
    push_cast
    field_simp [hvC, hsC, Complex.I_ne_zero]; ring_nf
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, antisymEigvec_apply,
      eigvecPlus_apply, eigvecMinus_apply, vec3_1]
    rw [hcexpP, hcexpM, hdiff]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
    generalize (Real.exp (-αP * t) : ℂ) = eP
    generalize (Real.exp (-αM * t) : ℂ) = eM
    push_cast
    field_simp [hvC, hsC, Complex.I_ne_zero]
    simp only [Complex.I_sq]
    linear_combination (eP - eM) * hprod
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, antisymEigvec_apply,
      eigvecPlus_apply, eigvecMinus_apply, vec3_2]
    rw [hcexpP, hcexpM, hdiff, eigPlus_eq_I_mul h2, eigMinus_eq_I_mul h2]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
    generalize (Real.exp (-αP * t) : ℂ) = eP
    generalize (Real.exp (-αM * t) : ℂ) = eM
    dsimp [αP, αM, s]
    push_cast
    field_simp [hvC, hsC, Complex.I_ne_zero]; ring_nf

private theorem norm_timeEvolution_sub_repaired_center_le {v γ t : ℝ} (hv : 0 < v)
    (hγ : 2 * v ≤ γ) (ht : 0 ≤ t) :
    ‖timeEvolution v γ t 1 - repairedAsympEvolution v γ t 1‖ ≤ 2 * (v / γ) ^ 2 := by
  let s := Real.sqrt (γ ^ 2 - 2 * v ^ 2)
  let αP := γ - s
  let αM := γ + s
  let βP := γ * (v / γ) ^ 2
  let βM := 2 * γ
  have hγpos : 0 < γ := by linarith
  have hs_half : γ / 2 ≤ s := half_le_sqrt_disc hv hγ
  have hs_le : s ≤ γ := sqrt_disc_le hv hγ
  have hs_pos : 0 < s := by linarith
  have hγs_pos : 0 < γ + s := by linarith
  have hβP : -γ * (v / γ) ^ 2 * t = -βP * t := by dsimp [βP]; ring
  have hβM : -2 * γ * t = -βM * t := by dsimp [βM]; ring
  have hcoords := timeEvolution_real_exp_coords hv hγ t
  have h1eq : timeEvolution v γ t 1 - repairedAsympEvolution v γ t 1 =
      Complex.I * (((v / (2 * s) - v / (2 * γ)) * (Real.exp (-αP * t) - Real.exp (-αM * t)) +
        (v / (2 * γ)) * ((Real.exp (-αP * t) - Real.exp (-βP * t)) -
          (Real.exp (-αM * t) - Real.exp (-βM * t))) : ℝ) : ℂ) := by
    rw [hcoords.2.1, repairedAsympEvolution_def, PiLp.smul_apply, smul_eq_mul, toLp_vec3_1,
      hβP, hβM]
    generalize (Real.exp (-αP * t) : ℝ) = eP
    generalize (Real.exp (-αM * t) : ℝ) = eM
    generalize (Real.exp (-βP * t) : ℝ) = fP
    generalize (Real.exp (-βM * t) : ℝ) = fM
    dsimp [s]; push_cast
    field_simp [hs_pos.ne', hγpos.ne']; ring
  rw [h1eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcoeff : 0 ≤ v / (2 * s) - v / (2 * γ) ∧ v / (2 * s) - v / (2 * γ) ≤ (v / γ) ^ 2 := by
    have heq : v / (2 * s) - v / (2 * γ) = v * (γ - s) / (2 * s * γ) := by
      field_simp [hs_pos.ne', hγpos.ne']
    refine ⟨by rw [heq]; exact div_nonneg (mul_nonneg hv.le (by linarith)) (by positivity), ?_⟩
    have hε : v / γ ≤ 1 / 2 := by rw [div_le_iff₀ hγpos]; linarith
    rw [heq, gamma_sub_sqrt_disc_eq hv hγ]
    calc v * (2 * v ^ 2 / (γ + s)) / (2 * s * γ)
        = v ^ 3 / (s * γ * (γ + s)) := by
          field_simp [hs_pos.ne', hγpos.ne', hγs_pos.ne']
      _ ≤ v ^ 3 / ((γ / 2) * γ * γ) := by
          have h1 : γ / 2 * γ ≤ s * γ := mul_le_mul_of_nonneg_right hs_half hγpos.le
          have h2 : γ / 2 * γ * γ ≤ s * γ * (γ + s) :=
            mul_le_mul h1 (by linarith) hγpos.le (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      _ = 2 * (v / γ) * (v / γ) ^ 2 := by field_simp [hγpos.ne']
      _ ≤ 1 * (v / γ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (v / γ) ^ 2 := one_mul _
  have hexp_diff : |Real.exp (-αP * t) - Real.exp (-αM * t)| ≤ 1 := by
    have hle : Real.exp (-αM * t) ≤ Real.exp (-αP * t) := Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hle1 : Real.exp (-αP * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [Real.exp_pos (-αM * t)]
  have ht1 : |(v / (2 * s) - v / (2 * γ)) * (Real.exp (-αP * t) - Real.exp (-αM * t))| ≤
      (v / γ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hcoeff.1]
    calc (v / (2 * s) - v / (2 * γ)) * |Real.exp (-αP * t) - Real.exp (-αM * t)|
        ≤ (v / γ) ^ 2 * 1 := mul_le_mul hcoeff.2 hexp_diff (abs_nonneg _) (by positivity)
      _ = (v / γ) ^ 2 := mul_one _
  have hexpP_bd := exp_slow_sub_asymp_le hv hγ ht
  have hexpM_bd := exp_fast_sub_asymp_le hv hγ ht
  have ht2 : |(v / (2 * γ)) * ((Real.exp (-αP * t) - Real.exp (-βP * t)) -
      (Real.exp (-αM * t) - Real.exp (-βM * t)))| ≤ (v / γ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hε : v / (2 * γ) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hsum : |(Real.exp (-αP * t) - Real.exp (-βP * t)) -
        (Real.exp (-αM * t) - Real.exp (-βM * t))| ≤ 4 * (v / γ) ^ 2 :=
      (abs_sub _ _).trans (by linarith)
    calc (v / (2 * γ)) * |(Real.exp (-αP * t) - Real.exp (-βP * t)) -
          (Real.exp (-αM * t) - Real.exp (-βM * t))|
        ≤ (1 / 4) * (4 * (v / γ) ^ 2) := mul_le_mul hε hsum (abs_nonneg _) (by norm_num)
      _ = (v / γ) ^ 2 := by ring
  exact (abs_add_le _ _).trans (by linarith)

/-- Explicit uniform `O((v / γ)²)` approximation error bound between `timeEvolution` and
`repairedAsympEvolution` for all `v > 0`, `γ ≥ 2 v`, and `t ≥ 0`. -/
theorem timeEvolution_sub_repairedAsympEvolution_norm_le {v γ t : ℝ} (hv : 0 < v)
    (hγ : 2 * v ≤ γ) (ht : 0 ≤ t) :
    ‖timeEvolution v γ t - repairedAsympEvolution v γ t‖ ≤ 5 * (v / γ) ^ 2 := by
  let s := Real.sqrt (γ ^ 2 - 2 * v ^ 2)
  let αP := γ - s
  let αM := γ + s
  let βP := γ * (v / γ) ^ 2
  have hγpos : 0 < γ := by linarith
  have hs_half : γ / 2 ≤ s := half_le_sqrt_disc hv hγ
  have hs_le : s ≤ γ := sqrt_disc_le hv hγ
  have hs_pos : 0 < s := by linarith
  have hγs_pos : 0 < γ + s := by linarith
  have hβP : -γ * (v / γ) ^ 2 * t = -βP * t := by dsimp [βP]; ring
  have hexpP_bd := exp_slow_sub_asymp_le hv hγ ht
  have hc1 : |αM / (4 * s) - 1 / 2| ≤ (v / γ) ^ 2 := by
    have heq : αM / (4 * s) - 1 / 2 = (γ - s) / (4 * s) := by
      dsimp [αM]; field_simp [hs_pos.ne']; ring
    rw [heq, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
      gamma_sub_sqrt_disc_eq hv hγ]
    calc 2 * v ^ 2 / (γ + s) / (4 * s) = v ^ 2 / (2 * s * (γ + s)) := by
          field_simp [hs_pos.ne', hγs_pos.ne']; ring
      _ ≤ v ^ 2 / (2 * (γ / 2) * γ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = (v / γ) ^ 2 := by ring
  have hc2 : αP / (4 * s) ≤ (v / γ) ^ 2 := by
    dsimp [αP]; rw [gamma_sub_sqrt_disc_eq hv hγ]
    calc 2 * v ^ 2 / (γ + s) / (4 * s) = v ^ 2 / (2 * s * (γ + s)) := by
          field_simp [hs_pos.ne', hγs_pos.ne']; ring
      _ ≤ v ^ 2 / (2 * (γ / 2) * γ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = (v / γ) ^ 2 := by ring
  have hexpP_le1 : Real.exp (-αP * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexpM_le1 : Real.exp (-αM * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hcoords := timeEvolution_real_exp_coords hv hγ t
  have h2eq : timeEvolution v γ t 2 - repairedAsympEvolution v γ t 2 =
      timeEvolution v γ t 0 - repairedAsympEvolution v γ t 0 := by
    rw [hcoords.2.2, hcoords.1, repairedAsympEvolution_def, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, toLp_vec3_2, toLp_vec3_0, hβP]
    generalize (Real.exp (-αP * t) : ℝ) = eP
    generalize (Real.exp (-αM * t) : ℝ) = eM
    generalize (Real.exp (-βP * t) : ℝ) = fP
    push_cast; ring
  have h0eq : timeEvolution v γ t 0 - repairedAsympEvolution v γ t 0 =
      (((αM / (4 * s) - 1 / 2) * Real.exp (-αP * t) +
        (1 / 2) * (Real.exp (-αP * t) - Real.exp (-βP * t)) -
        (αP / (4 * s)) * Real.exp (-αM * t) : ℝ) : ℂ) := by
    rw [hcoords.1, repairedAsympEvolution_def, PiLp.smul_apply, smul_eq_mul, toLp_vec3_0, hβP]
    generalize (Real.exp (-αP * t) : ℝ) = eP
    generalize (Real.exp (-αM * t) : ℝ) = eM
    generalize (Real.exp (-βP * t) : ℝ) = fP
    dsimp [αP, αM, s]; push_cast; ring
  have hn0 : ‖timeEvolution v γ t 0 - repairedAsympEvolution v γ t 0‖ ≤ 3 * (v / γ) ^ 2 := by
    rw [h0eq, Complex.norm_real, Real.norm_eq_abs]
    have ht1 : |(αM / (4 * s) - 1 / 2) * Real.exp (-αP * t)| ≤ (v / γ) ^ 2 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |αM / (4 * s) - 1 / 2| * Real.exp (-αP * t) ≤ (v / γ) ^ 2 * 1 :=
            mul_le_mul hc1 hexpP_le1 (Real.exp_pos _).le (by positivity)
        _ = (v / γ) ^ 2 := mul_one _
    have ht2 : |(1 / 2 : ℝ) * (Real.exp (-αP * t) - Real.exp (-βP * t))| ≤ (v / γ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
    have ht3 : |(αP / (4 * s)) * Real.exp (-αM * t)| ≤ (v / γ) ^ 2 := by
      have hnn : 0 ≤ (αP / (4 * s)) * Real.exp (-αM * t) :=
        mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
      rw [abs_of_nonneg hnn]
      calc (αP / (4 * s)) * Real.exp (-αM * t) ≤ (v / γ) ^ 2 * 1 :=
            mul_le_mul hc2 hexpM_le1 (Real.exp_pos _).le (by positivity)
        _ = (v / γ) ^ 2 := mul_one _
    have hsub := abs_sub ((αM / (4 * s) - 1 / 2) * Real.exp (-αP * t) +
      (1 / 2) * (Real.exp (-αP * t) - Real.exp (-βP * t))) ((αP / (4 * s)) * Real.exp (-αM * t))
    have hadd := abs_add_le ((αM / (4 * s) - 1 / 2) * Real.exp (-αP * t))
      ((1 / 2 : ℝ) * (Real.exp (-αP * t) - Real.exp (-βP * t)))
    linarith
  have hn1 := norm_timeEvolution_sub_repaired_center_le hv hγ ht
  have hsq : ‖timeEvolution v γ t - repairedAsympEvolution v γ t‖ ^ 2 ≤
      (5 * (v / γ) ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, h2eq]
    have h0sq := pow_le_pow_left₀ (norm_nonneg _) hn0 2
    have h1sq := pow_le_pow_left₀ (norm_nonneg _) hn1 2
    calc ‖timeEvolution v γ t 0 - repairedAsympEvolution v γ t 0‖ ^ 2 +
          ‖timeEvolution v γ t 1 - repairedAsympEvolution v γ t 1‖ ^ 2 +
          ‖timeEvolution v γ t 0 - repairedAsympEvolution v γ t 0‖ ^ 2
        ≤ (3 * (v / γ) ^ 2) ^ 2 + (2 * (v / γ) ^ 2) ^ 2 + (3 * (v / γ) ^ 2) ^ 2 := by linarith
      _ ≤ 25 * ((v / γ) ^ 2) ^ 2 := by linarith [sq_nonneg ((v / γ) ^ 2)]
      _ = (5 * (v / γ) ^ 2) ^ 2 := by ring
  nlinarith [norm_nonneg (timeEvolution v γ t - repairedAsympEvolution v γ t),
    show (0 : ℝ) ≤ 5 * (v / γ) ^ 2 by positivity]

/-- Uniform large-`γ` asymptotic approximation theorem: there exists `C > 0` such that
`‖timeEvolution v γ t - repairedAsympEvolution v γ t‖ ≤ C * (v / γ)²` for all `v > 0`, `γ ≥ 2 v`,
and `t ≥ 0`. -/
theorem timeEvolution_uniform_asymp :
    ∃ C > 0, ∀ v > 0, ∀ γ ≥ 2 * v, ∀ t ≥ 0,
      ‖timeEvolution v γ t - repairedAsympEvolution v γ t‖ ≤ C * (v / γ) ^ 2 :=
  ⟨5, by norm_num, fun _ hv _ hγ _ ht ↦
    timeEvolution_sub_repairedAsympEvolution_norm_le hv hγ ht⟩

/-- Central (absorbing) site amplitude stays `O(v / γ)` throughout all `t ≥ 0` when
`γ ≥ 2 v > 0`. -/
theorem norm_timeEvolution_center_le {v γ t : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) (ht : 0 ≤ t) :
    ‖timeEvolution v γ t 1‖ ≤ v / γ := by
  have hγpos : 0 < γ := by linarith
  have hs_half : γ / 2 ≤ Real.sqrt (γ ^ 2 - 2 * v ^ 2) := half_le_sqrt_disc hv hγ
  have hs_pos : 0 < Real.sqrt (γ ^ 2 - 2 * v ^ 2) := by linarith
  have hs_le : Real.sqrt (γ ^ 2 - 2 * v ^ 2) ≤ γ := sqrt_disc_le hv hγ
  have hcoords := timeEvolution_real_exp_coords hv hγ t
  rw [hcoords.2.1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsub_nn : 0 ≤ Real.exp (-(γ - Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * t) -
      Real.exp (-(γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * t) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have hsub_le1 : Real.exp (-(γ - Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * t) -
      Real.exp (-(γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * t) ≤ 1 := by
    have h1 := Real.exp_le_one_iff.mpr (show -(γ - Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * t ≤ 0 by
      nlinarith)
    linarith [Real.exp_pos (-(γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * t)]
  rw [abs_of_nonneg (mul_nonneg (div_nonneg hv.le (by positivity)) hsub_nn)]
  calc v / (2 * Real.sqrt (γ ^ 2 - 2 * v ^ 2)) *
        (Real.exp (-(γ - Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * t) -
          Real.exp (-(γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * t))
      ≤ v / (2 * Real.sqrt (γ ^ 2 - 2 * v ^ 2)) * 1 :=
        mul_le_mul_of_nonneg_left hsub_le1 (div_nonneg hv.le (by positivity))
    _ ≤ v / γ := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left hv.le hγpos (by linarith)

/-- Central (absorbing) site population stays `O((v / γ)²)` for all `t ≥ 0` when
`γ ≥ 2 v > 0`. -/
theorem norm_sq_timeEvolution_center_le {v γ t : ℝ} (hv : 0 < v) (hγ : 2 * v ≤ γ) (ht : 0 ≤ t) :
    ‖timeEvolution v γ t 1‖ ^ 2 ≤ (v / γ) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_timeEvolution_center_le hv hγ ht) 2

/-- Case-1 erratum disproof for Eq. (`158`) (`dynamical_tunneling_absorbing_barrier.tex:158`):
the paper's eigenbasis expansion `(1 / √2) (φ₀ + φ_+ + (ε / √2) φ_-)` built from Eq. (`154`)
fails to recover `leftSiteVec`, differing in norm by `(v / γ)² / √2 > 0` for all `v, γ > 0`. -/
theorem paper_asymp_init_expansion_erratum {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) :
    ‖(Real.sqrt 2 : ℂ)⁻¹ • (antisymUnitVec + paperAsympEigvecPlus v γ +
      ((v : ℂ) / (γ : ℂ) / (Real.sqrt 2 : ℂ)) • paperAsympEigvecMinus v γ) - leftSiteVec‖ =
      (v / γ) ^ 2 / Real.sqrt 2 := by
  have hdiff : (Real.sqrt 2 : ℂ)⁻¹ • (antisymUnitVec + paperAsympEigvecPlus v γ +
      ((v : ℂ) / (γ : ℂ) / (Real.sqrt 2 : ℂ)) • paperAsympEigvecMinus v γ) - leftSiteVec =
      WithLp.toLp 2 ![(((v / γ) ^ 2 / 2 : ℝ) : ℂ), 0, (((v / γ) ^ 2 / 2 : ℝ) : ℂ)] := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := fun h ↦ by rw [h] at h2; norm_num at h2
    ext i; fin_cases i <;>
      simp [antisymUnitVec_apply, paperAsympEigvecPlus_apply, paperAsympEigvecMinus_apply,
        leftSiteVec_apply] <;>
      field_simp [hne, Complex.ofReal_ne_zero.mpr hγ.ne'] <;>
      rw [h2] <;>
      ring
  have hsq : ‖(Real.sqrt 2 : ℂ)⁻¹ • (antisymUnitVec + paperAsympEigvecPlus v γ +
      ((v : ℂ) / (γ : ℂ) / (Real.sqrt 2 : ℂ)) • paperAsympEigvecMinus v γ) - leftSiteVec‖ ^ 2 =
      ((v / γ) ^ 2 / Real.sqrt 2) ^ 2 := by
    rw [hdiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Complex.norm_real, abs_of_pos hv, abs_of_pos hγ]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hγ.ne', hsq2]; rw [h2]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Case-1 erratum disproof for Eq. (`163`) (`dynamical_tunneling_absorbing_barrier.tex:163`):
`paperAsympEvolution` has an `O(v / γ)` discrepancy `(v / γ) / (2 √2)` at `t = 0` for all
`v > 0, γ > 0`, and an `O(v / γ)` middle-component discrepancy `≥ (v / γ) / 8` at `t = 1 / γ`
for `γ ≥ 20 v > 0` (its middle component is real while the true evolution is imaginary). -/
theorem paper_asymp_evolution_erratum :
    (∀ v > 0, ∀ γ > 0,
      ‖timeEvolution v γ 0 - paperAsympEvolution v γ 0‖ = v / γ / (2 * Real.sqrt 2)) ∧
    (∀ v > 0, ∀ γ ≥ 20 * v,
      (v / γ) / 8 ≤ ‖timeEvolution v γ (1 / γ) 1 - paperAsympEvolution v γ (1 / γ) 1‖) := by
  refine ⟨fun v hv γ hγ ↦ ?_, fun v hv γ hγ ↦ ?_⟩
  · have hdiff : timeEvolution v γ 0 - paperAsympEvolution v γ 0 =
        WithLp.toLp 2 ![0, -((v / γ / (2 * Real.sqrt 2) : ℝ) : ℂ), 0] := by
      ext i; fin_cases i <;>
        simp [timeEvolution_zero, leftSiteVec_apply, paperAsympEvolution_apply] <;>
        ring
    have hsq : ‖timeEvolution v γ 0 - paperAsympEvolution v γ 0‖ ^ 2 =
        (v / γ / (2 * Real.sqrt 2)) ^ 2 := by
      rw [hdiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Complex.norm_real, abs_of_pos hv, abs_of_pos hγ,
        abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have hγpos : 0 < γ := by linarith
    have h2v : 2 * v ≤ γ := by linarith
    have ht0 : 0 ≤ (1 / γ : ℝ) := div_nonneg zero_le_one hγpos.le
    have him_paper : (paperAsympEvolution v γ (1 / γ) 1).im = 0 := by
      rw [paperAsympEvolution_def, PiLp.smul_apply, smul_eq_mul, toLp_vec3_1]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
        Complex.ofReal_im]
    have him_rep : (repairedAsympEvolution v γ (1 / γ) 1).im =
        (v / γ) / 2 * (Real.exp (-((v / γ) ^ 2)) - Real.exp (-2)) := by
      rw [repairedAsympEvolution_def, PiLp.smul_apply, smul_eq_mul, toLp_vec3_1]
      rw [show -γ * (v / γ) ^ 2 * (1 / γ) = -((v / γ) ^ 2) by field_simp [hγpos.ne'],
        show -2 * γ * (1 / γ) = -2 by field_simp [hγpos.ne']]
      generalize (Real.exp (-((v / γ) ^ 2)) - Real.exp (-2) : ℝ) = d
      have heq : (1 / 2 : ℂ) * (Complex.I * ((v / γ : ℝ) : ℂ) * (d : ℂ)) =
          Complex.I * (((v / γ) / 2 * d : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.mul_im]
      simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hexp_diff : (1 / 2 : ℝ) ≤ Real.exp (-((v / γ) ^ 2)) - Real.exp (-2) := by
      have hε : v / γ ≤ 1 / 20 := by rw [div_le_iff₀ hγpos]; linarith
      have hε_sq : (v / γ) ^ 2 ≤ 1 / 4 := by nlinarith [div_nonneg hv.le hγpos.le]
      have hlb : 3 / 4 ≤ Real.exp (-((v / γ) ^ 2)) := by
        linarith [Real.add_one_le_exp (-((v / γ) ^ 2))]
      have hub : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hneg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h1
        have hexp2 : Real.exp (-2 : ℝ) = Real.exp (-1 : ℝ) ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num
        rw [hexp2]; nlinarith [Real.exp_pos (-1 : ℝ)]
      linarith
    have him_rep_lb : (v / γ) / 4 ≤ (repairedAsympEvolution v γ (1 / γ) 1).im := by
      rw [him_rep]
      calc (v / γ) / 4 = (v / γ) / 2 * (1 / 2) := by ring
        _ ≤ (v / γ) / 2 * (Real.exp (-((v / γ) ^ 2)) - Real.exp (-2)) :=
            mul_le_mul_of_nonneg_left hexp_diff (by positivity)
    have hdiff_im : |(timeEvolution v γ (1 / γ) 1 - repairedAsympEvolution v γ (1 / γ) 1).im| ≤
        2 * (v / γ) ^ 2 :=
      (Complex.abs_im_le_norm _).trans (norm_timeEvolution_sub_repaired_center_le hv h2v ht0)
    have h2sq : 2 * (v / γ) ^ 2 ≤ (v / γ) / 8 := by
      have hε : v / γ ≤ 1 / 20 := by rw [div_le_iff₀ hγpos]; linarith
      nlinarith [div_nonneg hv.le hγpos.le]
    have htime_im : (v / γ) / 8 ≤ (timeEvolution v γ (1 / γ) 1).im := by
      have h1 : (timeEvolution v γ (1 / γ) 1 - repairedAsympEvolution v γ (1 / γ) 1).im =
          (timeEvolution v γ (1 / γ) 1).im - (repairedAsympEvolution v γ (1 / γ) 1).im :=
        Complex.sub_im _ _
      linarith [neg_abs_le ((timeEvolution v γ (1 / γ) 1 -
        repairedAsympEvolution v γ (1 / γ) 1).im)]
    calc (v / γ) / 8 ≤ (timeEvolution v γ (1 / γ) 1).im := htime_im
      _ = (timeEvolution v γ (1 / γ) 1 - paperAsympEvolution v γ (1 / γ) 1).im := by
          rw [Complex.sub_im, him_paper, sub_zero]
      _ ≤ ‖timeEvolution v γ (1 / γ) 1 - paperAsympEvolution v γ (1 / γ) 1‖ :=
          Complex.im_le_norm _

end Papers.arxiv_2608_16545
