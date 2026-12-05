module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jizu Huang, Yue Qian, and Tao Zhou,
"PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential
Equations", arXiv:2606.22514 (arXiv:2606.22514v1), https://arxiv.org/abs/2606.22514.
Original paper copyright (c) 2026 Jizu Huang, Yue Qian, and Tao Zhou, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2606_22514.Stability

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex-Eigenvalue Linear Stability Analysis of PI-DOSnet

Formalizes the extension of PI-DOSnet linear stability analysis to complex linear-operator
eigenvalues `q ∈ ℂ` and finite spectra `Λ ⊂ ℂ` from Remark 3.1
of Jizu Huang, Yue Qian, and Tao Zhou, *PI-DOSnet: A Physics-Informed Deep Operator-Splitting
Network for Evolution Partial Differential Equations* (`arXiv:2606.22514v1`).

## Main declarations

- `complexQuadraticTaylorFactor`, `complexQuadraticTaylorFactor_ofReal`,
  `norm_complexQuadraticTaylorFactor_ofReal`, `complexQuadraticTaylorFactor_eq_mul_div_two`,
  `complexQuadraticTaylorFactor_eq_zero_iff`.
- `complexGrowthFactor`, `complexGrowthFactor_ofReal`, `norm_complexGrowthFactor`,
  `IsComplexLinearlyStable`, `isComplexLinearlyStable_ofReal_iff`,
  `isComplexLinearlyStable_of_mul_eq_one_add_I`, `isComplexLinearlyStable_of_mul_eq_one_sub_I`,
  `norm_complexGrowthFactor_eq_one_iff`, `complexGrowthFactor_eq_exp_I_mul_iff`.
- `complexCflLogBound`, `complexCflLogBound_ofReal`,
  `isComplexLinearlyStable_iff_le_complexCflLogBound`,
  `forall_mem_isComplexLinearlyStable_iff_le_inf'`.

## Source correspondence

- `pidosnet.tex`, Section 3.3 Remark 3.1 (`\label{CFL-condition-1}`,
  lines 390–404): `complexQuadraticTaylorFactor`, `complexGrowthFactor`, `IsComplexLinearlyStable`,
  `complexCflLogBound`, `complexQuadraticTaylorFactor_eq_zero_iff`,
  `norm_complexGrowthFactor_eq_one_iff`, `complexGrowthFactor_eq_exp_I_mul_iff`,
  `forall_mem_isComplexLinearlyStable_iff_le_inf'`.

## Formalization Notes

None for Remark 3.1 beyond the real-eigenvalue dissipative condition `q_θ dt ≤ 2` documented in
`README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2606_22514

private lemma mul_exp_le_one_iff_le_log_c {a x : ℝ} (ha : 0 < a) :
    a * Real.exp x ≤ 1 ↔ x ≤ Real.log (1 / a) := by
  have ha_inv : 0 < 1 / a := one_div_pos.mpr ha
  rw [mul_comm, ← le_div_iff₀ ha]
  conv_lhs => rw [← Real.exp_log ha_inv]
  exact Real.exp_le_exp

private lemma complex_exp_decomp_c (z : ℂ) :
    Complex.exp z = (Real.exp z.re : ℂ) * Complex.exp (Complex.I * z.im) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.exp_add, Complex.ofReal_exp, mul_comm Complex.I]

private lemma exp_I_mul_eq_iff_c {x y : ℝ} :
    Complex.exp (Complex.I * x) = Complex.exp (Complex.I * y) ↔
      ∃ k : ℤ, x = y + 2 * k * Real.pi := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congr_arg Complex.im hk
    simp [Complex.add_im, Complex.mul_im] at him
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

/-- Complex second-order Taylor polynomial factor `1 - z + z ^ 2 / 2` for a possibly complex
scaled linear-operator eigenvalue `z = q * dt`. -/
def complexQuadraticTaylorFactor (z : ℂ) : ℂ := 1 - z + z ^ 2 / 2

lemma complexQuadraticTaylorFactor_def (z : ℂ) :
    complexQuadraticTaylorFactor z = 1 - z + z ^ 2 / 2 := rfl

@[simp, grind =]
lemma complexQuadraticTaylorFactor_zero : complexQuadraticTaylorFactor 0 = 1 := by
  rw [complexQuadraticTaylorFactor_def]; norm_num

/-- Compatibility of `complexQuadraticTaylorFactor` with `quadraticTaylorFactor` on real inputs. -/
@[simp, grind =]
theorem complexQuadraticTaylorFactor_ofReal (s : ℝ) :
    complexQuadraticTaylorFactor (s : ℂ) = (quadraticTaylorFactor s : ℂ) := by
  rw [complexQuadraticTaylorFactor_def, quadraticTaylorFactor_def]; push_cast; ring

/-- Modulus of `complexQuadraticTaylorFactor` on a real input equals `quadraticTaylorFactor`. -/
theorem norm_complexQuadraticTaylorFactor_ofReal (s : ℝ) :
    ‖complexQuadraticTaylorFactor (s : ℂ)‖ = quadraticTaylorFactor s := by
  rw [complexQuadraticTaylorFactor_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (quadraticTaylorFactor_pos s)]

/-- Factorization `1 - z + z ^ 2 / 2 = (z - (1 + I)) * (z - (1 - I)) / 2` over `ℂ`. -/
theorem complexQuadraticTaylorFactor_eq_mul_div_two (z : ℂ) :
    complexQuadraticTaylorFactor z = (z - (1 + Complex.I)) * (z - (1 - Complex.I)) / 2 := by
  rw [complexQuadraticTaylorFactor_def]; ring_nf; rw [Complex.I_sq]; ring

/-- The complex quadratic Taylor factor vanishes exclusively at the conjugate Gaussian integers
`1 + I` and `1 - I`. -/
theorem complexQuadraticTaylorFactor_eq_zero_iff {z : ℂ} :
    complexQuadraticTaylorFactor z = 0 ↔ z = 1 + Complex.I ∨ z = 1 - Complex.I := by
  rw [complexQuadraticTaylorFactor_eq_mul_div_two, div_eq_zero_iff,
    or_iff_left (two_ne_zero : (2 : ℂ) ≠ 0), mul_eq_zero, sub_eq_zero, sub_eq_zero]

@[simp, grind =]
lemma complexQuadraticTaylorFactor_one_add_I : complexQuadraticTaylorFactor (1 + Complex.I) = 0 :=
  complexQuadraticTaylorFactor_eq_zero_iff.mpr (Or.inl rfl)

@[simp, grind =]
lemma complexQuadraticTaylorFactor_one_sub_I : complexQuadraticTaylorFactor (1 - Complex.I) = 0 :=
  complexQuadraticTaylorFactor_eq_zero_iff.mpr (Or.inr rfl)

/-- Complex block amplification factor `(1 - q * dt + (q * dt)^2 / 2) * exp(lam * dt)` when the
eigenvalue `q ∈ ℂ` of the learned negative linear operator is complex. -/
def complexGrowthFactor (q : ℂ) (dt : ℝ) (lam : ℂ) : ℂ :=
  complexQuadraticTaylorFactor (q * dt) * Complex.exp (lam * dt)

lemma complexGrowthFactor_def (q : ℂ) (dt : ℝ) (lam : ℂ) :
    complexGrowthFactor q dt lam =
      complexQuadraticTaylorFactor (q * dt) * Complex.exp (lam * dt) := rfl

/-- Compatibility of `complexGrowthFactor` with `growthFactor` when `q` is real. -/
@[simp, grind =]
theorem complexGrowthFactor_ofReal (q dt : ℝ) (lam : ℂ) :
    complexGrowthFactor (q : ℂ) dt lam = growthFactor q dt lam := by
  rw [complexGrowthFactor_def, growthFactor_def, ← Complex.ofReal_mul,
    complexQuadraticTaylorFactor_ofReal]

/-- Modulus of `complexGrowthFactor q dt lam`. -/
@[simp, grind =]
theorem norm_complexGrowthFactor (q : ℂ) (dt : ℝ) (lam : ℂ) :
    ‖complexGrowthFactor q dt lam‖ =
      ‖complexQuadraticTaylorFactor (q * dt)‖ * Real.exp (lam * dt).re := by
  rw [complexGrowthFactor_def, norm_mul, Complex.norm_exp]

/-- Linear stability predicate `‖complexGrowthFactor q dt lam‖ ≤ 1` for complex linear-operator
eigenvalues `q ∈ ℂ`. -/
def IsComplexLinearlyStable (q : ℂ) (dt : ℝ) (lam : ℂ) : Prop :=
  ‖complexGrowthFactor q dt lam‖ ≤ 1

lemma isComplexLinearlyStable_def (q : ℂ) (dt : ℝ) (lam : ℂ) :
    IsComplexLinearlyStable q dt lam ↔ ‖complexGrowthFactor q dt lam‖ ≤ 1 := Iff.rfl

@[simp, grind =]
lemma isComplexLinearlyStable_iff (q : ℂ) (dt : ℝ) (lam : ℂ) :
    IsComplexLinearlyStable q dt lam ↔
      ‖complexQuadraticTaylorFactor (q * dt)‖ * Real.exp (lam * dt).re ≤ 1 := by
  rw [isComplexLinearlyStable_def, norm_complexGrowthFactor]

/-- For a real eigenvalue `q : ℝ`, complex linear stability reduces to
`IsLinearlyStable q dt lam`. -/
@[grind =]
theorem isComplexLinearlyStable_ofReal_iff (q dt : ℝ) (lam : ℂ) :
    IsComplexLinearlyStable (q : ℂ) dt lam ↔ IsLinearlyStable q dt lam := by
  rw [isComplexLinearlyStable_def, isLinearlyStable_def, complexGrowthFactor_ofReal]

/-- At the complex zero `q * dt = 1 + I`, `complexGrowthFactor q dt lam` vanishes identically. -/
theorem complexGrowthFactor_eq_zero_of_mul_eq_one_add_I {q : ℂ} {dt : ℝ}
    (h : q * dt = 1 + Complex.I) (lam : ℂ) : complexGrowthFactor q dt lam = 0 := by
  rw [complexGrowthFactor_def, h, complexQuadraticTaylorFactor_one_add_I, zero_mul]

/-- At the complex zero `q * dt = 1 - I`, `complexGrowthFactor q dt lam` vanishes identically. -/
theorem complexGrowthFactor_eq_zero_of_mul_eq_one_sub_I {q : ℂ} {dt : ℝ}
    (h : q * dt = 1 - Complex.I) (lam : ℂ) : complexGrowthFactor q dt lam = 0 := by
  rw [complexGrowthFactor_def, h, complexQuadraticTaylorFactor_one_sub_I, zero_mul]

/-- At `q * dt = 1 + I`, the block amplification vanishes so linear stability holds unconditionally
for every `lam : ℂ`. -/
theorem isComplexLinearlyStable_of_mul_eq_one_add_I {q : ℂ} {dt : ℝ}
    (h : q * dt = 1 + Complex.I) (lam : ℂ) : IsComplexLinearlyStable q dt lam := by
  rw [isComplexLinearlyStable_def, complexGrowthFactor_eq_zero_of_mul_eq_one_add_I h, norm_zero]
  norm_num

/-- At `q * dt = 1 - I`, the block amplification vanishes so linear stability holds unconditionally
for every `lam : ℂ`. -/
theorem isComplexLinearlyStable_of_mul_eq_one_sub_I {q : ℂ} {dt : ℝ}
    (h : q * dt = 1 - Complex.I) (lam : ℂ) : IsComplexLinearlyStable q dt lam := by
  rw [isComplexLinearlyStable_def, complexGrowthFactor_eq_zero_of_mul_eq_one_sub_I h, norm_zero]
  norm_num

/-- Stability boundary characterization `‖complexGrowthFactor q dt lam‖ = 1` for complex
eigenvalues `q ∈ ℂ`. -/
theorem norm_complexGrowthFactor_eq_one_iff (q : ℂ) (dt : ℝ) (lam : ℂ) :
    ‖complexGrowthFactor q dt lam‖ = 1 ↔
      ‖complexQuadraticTaylorFactor (q * dt)‖ * Real.exp (lam * dt).re = 1 := by
  rw [norm_complexGrowthFactor]

private lemma complexGrowthFactor_polar_decomp (q : ℂ) (dt : ℝ) (lam : ℂ) :
    complexGrowthFactor q dt lam =
      ((‖complexQuadraticTaylorFactor (q * dt)‖ * Real.exp (lam * dt).re : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((Complex.arg (complexQuadraticTaylorFactor (q * dt)) + (lam * dt).im : ℝ) : ℂ)) := by
  rw [complexGrowthFactor_def]
  conv_lhs =>
    rw [← Complex.norm_mul_exp_arg_mul_I (complexQuadraticTaylorFactor (q * dt)),
      complex_exp_decomp_c (lam * dt)]
  rw [mul_comm (Complex.arg _ : ℂ) Complex.I, Complex.ofReal_mul]
  have hexp : Complex.exp (Complex.I * Complex.arg (complexQuadraticTaylorFactor (q * dt))) *
      Complex.exp (Complex.I * (lam * dt).im) =
      Complex.exp (Complex.I *
        ((Complex.arg (complexQuadraticTaylorFactor (q * dt)) + (lam * dt).im : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hexp]
  ring

/-- Full complex stability-boundary phase parameterization `complexGrowthFactor q dt lam = exp(I α)`
with shifted phase `α - arg(1 - q dt + (q dt)^2 / 2)`. -/
theorem complexGrowthFactor_eq_exp_I_mul_iff (q : ℂ) (dt α : ℝ) (lam : ℂ) :
    complexGrowthFactor q dt lam = Complex.exp (Complex.I * α) ↔
      ‖complexQuadraticTaylorFactor (q * dt)‖ * Real.exp (lam * dt).re = 1 ∧
        ∃ k : ℤ, (lam * dt).im =
          α - Complex.arg (complexQuadraticTaylorFactor (q * dt)) + 2 * k * Real.pi := by
  constructor
  · intro h
    have hnorm : ‖complexGrowthFactor q dt lam‖ = 1 := by
      rw [h, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hmod : ‖complexQuadraticTaylorFactor (q * dt)‖ * Real.exp (lam * dt).re = 1 := by
      rwa [norm_complexGrowthFactor] at hnorm
    rw [complexGrowthFactor_polar_decomp, hmod, Complex.ofReal_one, one_mul] at h
    rcases exp_I_mul_eq_iff_c.mp h with ⟨k, hk⟩
    exact ⟨hmod, k, by linarith⟩
  · rintro ⟨hmod, k, hk⟩
    have hexp : Complex.exp (Complex.I *
        ((Complex.arg (complexQuadraticTaylorFactor (q * dt)) + (lam * dt).im : ℝ) : ℂ)) =
        Complex.exp (Complex.I * α) :=
      exp_I_mul_eq_iff_c.mpr ⟨k, by linarith⟩
    rw [complexGrowthFactor_polar_decomp, hmod, Complex.ofReal_one, one_mul, hexp]

/-- Complex-eigenvalue logarithmic CFL quantity
`(1 / lam.re) * Real.log (1 / ‖complexQuadraticTaylorFactor (q * dt)‖)`. -/
def complexCflLogBound (q : ℂ) (dt : ℝ) (lam : ℂ) : ℝ :=
  1 / lam.re * Real.log (1 / ‖complexQuadraticTaylorFactor (q * dt)‖)

lemma complexCflLogBound_def (q : ℂ) (dt : ℝ) (lam : ℂ) :
    complexCflLogBound q dt lam =
      1 / lam.re * Real.log (1 / ‖complexQuadraticTaylorFactor (q * dt)‖) := rfl

@[simp, grind =]
theorem complexCflLogBound_ofReal (q dt : ℝ) (lam : ℂ) :
    complexCflLogBound (q : ℂ) dt lam = cflLogBound q dt lam := by
  rw [complexCflLogBound_def, cflLogBound_def, ← Complex.ofReal_mul,
    norm_complexQuadraticTaylorFactor_ofReal]

/-- Single-mode complex CFL characterization when `0 < lam.re` and
`complexQuadraticTaylorFactor (q * dt) ≠ 0`. -/
theorem isComplexLinearlyStable_iff_le_complexCflLogBound {q : ℂ} {dt : ℝ} {lam : ℂ}
    (hlam : 0 < lam.re) (hq : complexQuadraticTaylorFactor (q * dt) ≠ 0) :
    IsComplexLinearlyStable q dt lam ↔ dt ≤ complexCflLogBound q dt lam := by
  rw [isComplexLinearlyStable_iff, mul_exp_le_one_iff_le_log_c (norm_pos_iff.mpr hq),
    complexCflLogBound_def]
  have hre : (lam * (dt : ℂ)).re = lam.re * dt := by simp [Complex.mul_re]
  rw [hre, mul_comm lam.re dt, ← le_div_iff₀ hlam, ← one_div_mul_eq_div]

/-- Spectral CFL characterization across a nonempty finite spectrum `Λ`: when `0 < lam.re` and
`complexQuadraticTaylorFactor (q * dt) ≠ 0` on `Λ`, every mode `q ∈ Λ` is linearly stable if and
only if `dt` is bounded by `(1 / lam.re)` times the minimum of
`Real.log (1 / ‖complexQuadraticTaylorFactor (q * dt)‖)` over `q ∈ Λ`. -/
theorem forall_mem_isComplexLinearlyStable_iff_le_inf' {Λ : Finset ℂ} (hΛ : Λ.Nonempty)
    {dt : ℝ} {lam : ℂ} (hlam : 0 < lam.re)
    (hq : ∀ q ∈ Λ, complexQuadraticTaylorFactor (q * dt) ≠ 0) :
    (∀ q ∈ Λ, IsComplexLinearlyStable q dt lam) ↔
      dt ≤ 1 / lam.re *
        Λ.inf' hΛ (fun q ↦ Real.log (1 / ‖complexQuadraticTaylorFactor (q * dt)‖)) := by
  have hre : (lam * (dt : ℂ)).re = lam.re * dt := by simp [Complex.mul_re]
  have hmode : ∀ q ∈ Λ,
      IsComplexLinearlyStable q dt lam ↔
        lam.re * dt ≤ Real.log (1 / ‖complexQuadraticTaylorFactor (q * dt)‖) := by
    intro q hqΛ
    rw [isComplexLinearlyStable_iff,
      mul_exp_le_one_iff_le_log_c (norm_pos_iff.mpr (hq q hqΛ)), hre]
  rw [forall₂_congr hmode, ← Finset.le_inf'_iff, mul_comm lam.re dt, ← le_div_iff₀ hlam,
    ← one_div_mul_eq_div]

end Papers.arxiv_2606_22514
end
