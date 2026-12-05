module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Equilibrium stability
   for a continuous time scale with discrete uniform gaps", arXiv:2606.02635,
   https://arxiv.org/abs/2606.02635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2606_02635.RealEquilibrium
public import PaperLib.Analysis.SpecialFunctions.ComplexLambertW

/-!
# Complex Equilibrium Stability Regimes on `ℙ_{α, β}`

This module formalizes Section 3 of Anderson (`arXiv:2606.02635`), parameterizing `ℂ \ {-1/β}` and
`ℂ \ {1/β}` by the integer-indexed branches `W_z` (`z ∈ ℤ`) of the complex Lambert `W` function
and establishing the complex equilibrium stability classifications for both the delta and nabla
dynamic equations on `ℙ_{α, β}`.

## Main declarations

- `Papers.arxiv_2606_02635.deltaLambertParam`,
  `Papers.arxiv_2606_02635.deltaBase_deltaLambertParam`,
  `Papers.arxiv_2606_02635.exists_deltaLambertParam_eq`: complex Lambert `W` parameterization
  `(3.1)` of `(1 + β λ) exp(α λ) = ρ exp(i φ)`.
- `Papers.arxiv_2606_02635.theorem_3_1`: complex equilibrium stability classification for the
  delta dynamic equation.
- `Papers.arxiv_2606_02635.deltaLambertParam_bifurcation_witness`: explicit verification of the
  `α = β = 1`, `φ = π`, `ρ = e^{-2}`, `λ = -2` bifurcation point from Figure 1.
- `Papers.arxiv_2606_02635.nablaLambertParam`,
  `Papers.arxiv_2606_02635.nablaBase_nablaLambertParam`,
  `Papers.arxiv_2606_02635.exists_nablaLambertParam_eq`,
  `theorem_3_3`: complex Lambert `W` parameterization and complex equilibrium stability for
  nabla equations.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`, Section 3:
- Eq. (3.1), Theorem 3.1, and Figure 1 caption: `deltaLambertParam`, `theorem_3_1`,
  `deltaLambertParam_bifurcation_witness`.
- Remark 3.2 and Theorem 3.3: `nablaLambertParam`,
  `theorem_3_3`.

## Formalization Notes

See `README.md#formalization-notes` (Figure 1 caption writes `ρ = -1/e^2` for the signed product
`ρ e^{i π} = -e^{-2}` at modulus `ρ = e^{-2} > 0`, `φ = π`).
-/

public section

namespace Papers.arxiv_2606_02635

/-! ### 4. Section 3: Complex Eigenvalues and Equilibrium Stability -/

/-- Branch-indexed complex Lambert `W` parameterization (3.1) of
`(1 + β λ) exp(α λ) = ρ exp(i φ)`:
`λ = -1 / β + (1 / α) W_z((ρ α / β) exp(α / β + i φ))`. -/
noncomputable def deltaLambertParam (α β ρ φ : ℝ) (z : ℤ) : ℂ :=
  -(1 / (β : ℂ)) +
    (1 / (α : ℂ)) *
      Complex.lambertW z (((ρ * α / β : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) + (φ : ℂ) * Complex.I))

theorem deltaLambertParam_def (α β ρ φ : ℝ) (z : ℤ) :
    deltaLambertParam α β ρ φ z =
      -(1 / (β : ℂ)) +
        (1 / (α : ℂ)) *
          Complex.lambertW z
            (((ρ * α / β : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) + (φ : ℂ) * Complex.I)) := by rfl

/-- For `α, β, ρ > 0`, `deltaLambertParam α β ρ φ z` avoids the singular point `-1 / β`. -/
theorem deltaLambertParam_ne_neg_inv {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (φ : ℝ) (z : ℤ) :
    deltaLambertParam α β ρ φ z ≠ -1 / (β : ℂ) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hu : (((ρ * α / β : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) + (φ : ℂ) * Complex.I)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  have hW : Complex.lambertW z
      (((ρ * α / β : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) + (φ : ℂ) * Complex.I)) ≠ 0 :=
    Complex.lambertW_ne_zero z hu
  rw [deltaLambertParam]
  intro heq
  have h1 : (1 / (α : ℂ)) * Complex.lambertW z
      (((ρ * α / β : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) + (φ : ℂ) * Complex.I)) = 0 := by
    have hneg : -(1 / (β : ℂ)) = -1 / (β : ℂ) := by ring
    linear_combination heq - hneg
  rcases mul_eq_zero.mp h1 with hinv0 | hW0
  · exact one_div_ne_zero hαc hinv0
  · exact hW hW0

/-- Evaluating `deltaBase` along `deltaLambertParam α β ρ φ z` yields `ρ exp(i φ)`. -/
theorem deltaBase_deltaLambertParam {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (φ : ℝ) (z : ℤ) :
    deltaBase α β (deltaLambertParam α β ρ φ z) =
      (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  set u : ℂ := ((ρ * α / β : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) + (φ : ℂ) * Complex.I)
  have hu : u ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  have hW_eq : Complex.lambertW z u * Complex.exp (Complex.lambertW z u) = u :=
    Complex.lambertW_mul_exp_of_ne_zero z hu
  rw [deltaBase_def, deltaLambertParam]
  have hlin : 1 + (β : ℂ) * (-(1 / (β : ℂ)) + (1 / (α : ℂ)) * Complex.lambertW z u) =
      ((β : ℂ) / (α : ℂ)) * Complex.lambertW z u := by field_simp [hαc, hβc]; ring
  have hexp_arg : (α : ℂ) * (-(1 / (β : ℂ)) + (1 / (α : ℂ)) * Complex.lambertW z u) =
      -((α : ℂ) / (β : ℂ)) + Complex.lambertW z u := by field_simp [hαc, hβc]
  rw [hlin, hexp_arg, Complex.exp_add]
  have hrearr : (((β : ℂ) / (α : ℂ)) * Complex.lambertW z u) *
      (Complex.exp (-((α : ℂ) / (β : ℂ))) * Complex.exp (Complex.lambertW z u)) =
      ((β : ℂ) / (α : ℂ)) * Complex.exp (-((α : ℂ) / (β : ℂ))) *
        (Complex.lambertW z u * Complex.exp (Complex.lambertW z u)) := by ring
  rw [hrearr, hW_eq]
  dsimp [u]
  rw [Complex.exp_add]
  have hcancel_exp :
      Complex.exp (-((α : ℂ) / (β : ℂ))) * Complex.exp ((α / β : ℝ) : ℂ) = 1 := by
    rw [← Complex.exp_add]
    have : -((α : ℂ) / (β : ℂ)) + ((α / β : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  calc ((β : ℂ) / (α : ℂ)) * Complex.exp (-((α : ℂ) / (β : ℂ))) *
        (((ρ * α / β : ℝ) : ℂ) * (Complex.exp ((α / β : ℝ) : ℂ) *
          Complex.exp ((φ : ℂ) * Complex.I)))
      = ((β : ℂ) / (α : ℂ)) * ((ρ * α / β : ℝ) : ℂ) *
          (Complex.exp (-((α : ℂ) / (β : ℂ))) * Complex.exp ((α / β : ℝ) : ℂ)) *
          Complex.exp ((φ : ℂ) * Complex.I) := by ring
    _ = (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [hcancel_exp]; push_cast; field_simp [hαc, hβc]

/-- Surjectivity of `deltaLambertParam` onto `ℂ \ {-1 / β}` with `ρ > 0`, `φ ∈ (-π, π]`,
and `z ∈ ℤ`. -/
theorem exists_deltaLambertParam_eq {α β : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ≠ -1 / (β : ℂ)) :
    ∃ ρ > 0, ∃ φ ∈ Set.Ioc (-Real.pi) Real.pi, ∃ z : ℤ,
      lam = deltaLambertParam α β ρ φ z := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hb_ne : deltaBase α β lam ≠ 0 := deltaBase_ne_zero hβ hlam
  set ρ : ℝ := ‖deltaBase α β lam‖
  set φ : ℝ := (deltaBase α β lam).arg
  have hρ : 0 < ρ := norm_pos_iff.mpr hb_ne
  have hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  set w : ℂ := (α : ℂ) / (β : ℂ) + (α : ℂ) * lam
  obtain ⟨z, hz⟩ := Complex.exists_mem_lambertWBranchDomain w
  refine ⟨ρ, hρ, φ, hφ, z, ?_⟩
  have hbase_polar : deltaBase α β lam = (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (deltaBase α β lam)).symm
  have hw_mul : w * Complex.exp w =
      ((ρ * α / β : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) + (φ : ℂ) * Complex.I) := by
    dsimp [w]
    rw [Complex.exp_add, Complex.exp_add]
    have hfac : ((α : ℂ) / (β : ℂ) + (α : ℂ) * lam) * Complex.exp ((α : ℂ) * lam) =
        ((α : ℂ) / (β : ℂ)) * deltaBase α β lam := by rw [deltaBase_def]; field_simp [hαc, hβc]
    calc ((α : ℂ) / (β : ℂ) + (α : ℂ) * lam) *
          (Complex.exp ((α : ℂ) / (β : ℂ)) * Complex.exp ((α : ℂ) * lam))
        = (((α : ℂ) / (β : ℂ) + (α : ℂ) * lam) * Complex.exp ((α : ℂ) * lam)) *
            Complex.exp ((α : ℂ) / (β : ℂ)) := by ring
      _ = ((α : ℂ) / (β : ℂ)) * ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
            Complex.exp ((α : ℂ) / (β : ℂ)) := by rw [hfac, hbase_polar]
      _ = ((ρ * α / β : ℝ) : ℂ) *
            (Complex.exp ((α / β : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
          push_cast; ring
  have hWz : Complex.lambertW z
      (((ρ * α / β : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) + (φ : ℂ) * Complex.I)) = w := by
    rw [← hw_mul]; exact Complex.lambertW_mul_exp_self hz
  rw [deltaLambertParam, hWz]
  dsimp [w]; field_simp [hαc, hβc]; ring

/-- Along the unit-modulus manifold `ρ = 1`, every delta branch value satisfies `Re(λ) ≤ 0`. -/
theorem re_deltaLambertParam_nonpos_of_rho_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (φ : ℝ) (z : ℤ) :
    (deltaLambertParam α β 1 φ z).re ≤ 0 := by
  set lam := deltaLambertParam α β 1 φ z
  have hnorm1 : ‖deltaBase α β lam‖ = 1 := by
    rw [deltaBase_deltaLambertParam hα hβ zero_lt_one φ z, Complex.ofReal_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_deltaBase] at hnorm1
  by_contra hpos; push Not at hpos
  have hexp_gt : 1 < Real.exp (α * lam.re) := Real.one_lt_exp_iff.mpr (mul_pos hα hpos)
  have hre_gt : 1 < (1 + (β : ℂ) * lam).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    linarith [mul_pos hβ hpos]
  have hnorm_gt : 1 < ‖1 + (β : ℂ) * lam‖ := hre_gt.trans_le (Complex.re_le_norm _)
  nlinarith

/-- Along `ρ = 1`, `‖deltaExp α β lam t‖ = exp(j Re(λ)) ∈ [exp(α Re(λ)), 1]` for `t ∈ ℙ_{α, β}`. -/
theorem norm_deltaExp_mem_Icc_of_rho_eq_one {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ timeScale α β) (φ : ℝ) (z : ℤ) :
    ‖deltaExp α β (deltaLambertParam α β 1 φ z) t‖ ∈
      Set.Icc (Real.exp (α * (deltaLambertParam α β 1 φ z).re)) 1 := by
  set lam := deltaLambertParam α β 1 φ z
  have hj := stepOffset_mem_Icc hα hβ ht
  have hnorm_base : ‖deltaBase α β lam‖ = 1 := by
    rw [deltaBase_deltaLambertParam hα hβ zero_lt_one φ z, Complex.ofReal_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_eq : ‖deltaExp α β lam t‖ = Real.exp (stepOffset α β t * lam.re) := by
    conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
    rw [deltaExp_add_offset hα hβ lam _ hj, norm_mul, norm_pow, hnorm_base, one_pow, one_mul,
      Complex.norm_exp]
    simp [Complex.mul_re, mul_comm]
  have hre_nonpos : lam.re ≤ 0 := re_deltaLambertParam_nonpos_of_rho_eq_one hα hβ φ z
  rw [hnorm_eq]
  exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hj.2 hre_nonpos),
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hj.1 hre_nonpos)⟩

/-- Theorem 3.1: complex equilibrium stability classification for the
delta dynamic equation `x^Δ(t) = λ x(t)` with `λ = deltaLambertParam α β ρ φ z`. -/
theorem theorem_3_1 {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (φ : ℝ) (z : ℤ) :
    (ρ < 1 → IsDeltaAsymptoticallyStable α β (deltaLambertParam α β ρ φ z)) ∧
    (ρ = 1 → IsDeltaStable α β (deltaLambertParam α β ρ φ z)) ∧
    (1 < ρ → IsDeltaUnstable α β (deltaLambertParam α β ρ φ z)) := by
  have hnorm : ‖deltaBase α β (deltaLambertParam α β ρ φ z)‖ = ρ := by
    rw [deltaBase_deltaLambertParam hα hβ hρ φ z, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · intro hlt; rw [isDeltaAsymptoticallyStable_iff_norm_deltaBase_lt_one hα hβ, hnorm]; exact hlt
  · rintro rfl; rw [isDeltaStable_iff_norm_deltaBase_le_one hα hβ, hnorm]
  · intro hgt; rw [isDeltaUnstable_iff_one_lt_norm_deltaBase hα hβ, hnorm]; exact hgt

/-- Figure 1 bifurcation witness at `α = β = 1`, `ρ = e^{-2}`, `φ = π`, `z = 0`:
`-1 + W_0(e^{-2} e^{1 + i π}) = -1 + W_0(-e^{-1}) = -2`. -/
theorem deltaLambertParam_bifurcation_witness :
    deltaLambertParam 1 1 (Real.exp (-2)) Real.pi 0 = -2 := by
  rw [deltaLambertParam]
  have harg : (((Real.exp (-2) * 1 / 1 : ℝ) : ℂ) *
      Complex.exp ((1 / 1 : ℝ) + (Real.pi : ℂ) * Complex.I)) = -Complex.exp (-1) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast
    rw [one_div_one]
    have hexp : Complex.exp (-2) * Complex.exp 1 = Complex.exp (-1) := by
      rw [← Complex.exp_add]; norm_num
    linear_combination (-1 : ℂ) * hexp
  rw [harg, Complex.lambertW_zero_neg_exp_neg_one]
  norm_num

/-- Branch-indexed complex Lambert `W` parameterization (3.4) of
`(1 - β λ)^{-1} exp(α λ) = ρ exp(i φ)`:
`λ = 1 / β - (1 / α) W_z((α / (ρ β)) exp(α / β - i φ))`. -/
noncomputable def nablaLambertParam (α β ρ φ : ℝ) (z : ℤ) : ℂ :=
  1 / (β : ℂ) -
    (1 / (α : ℂ)) *
      Complex.lambertW z
        (((α / (ρ * β) : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) - (φ : ℂ) * Complex.I))

theorem nablaLambertParam_def (α β ρ φ : ℝ) (z : ℤ) :
    nablaLambertParam α β ρ φ z =
      1 / (β : ℂ) -
        (1 / (α : ℂ)) *
          Complex.lambertW z
            (((α / (ρ * β) : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) - (φ : ℂ) * Complex.I)) := by rfl

/-- For `α, β, ρ > 0`, `nablaLambertParam α β ρ φ z` avoids the singular point `1 / β`. -/
theorem nablaLambertParam_ne_inv {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (φ : ℝ) (z : ℤ) :
    nablaLambertParam α β ρ φ z ≠ 1 / (β : ℂ) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hu : (((α / (ρ * β) : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) - (φ : ℂ) * Complex.I)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  have hW : Complex.lambertW z
      (((α / (ρ * β) : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) - (φ : ℂ) * Complex.I)) ≠ 0 :=
    Complex.lambertW_ne_zero z hu
  rw [nablaLambertParam]
  intro heq
  have h1 : (1 / (α : ℂ)) * Complex.lambertW z
      (((α / (ρ * β) : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) - (φ : ℂ) * Complex.I)) = 0 := by
    linear_combination -heq
  rcases mul_eq_zero.mp h1 with hinv0 | hW0
  · exact one_div_ne_zero hαc hinv0
  · exact hW hW0

/-- Evaluating `nablaBase` along `nablaLambertParam α β ρ φ z` yields `ρ exp(i φ)`. -/
theorem nablaBase_nablaLambertParam {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (φ : ℝ) (z : ℤ) :
    nablaBase α β (nablaLambertParam α β ρ φ z) =
      (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  set v : ℂ := ((α / (ρ * β) : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) - (φ : ℂ) * Complex.I)
  have hv : v ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  have hWv_ne : Complex.lambertW z v ≠ 0 := Complex.lambertW_ne_zero z hv
  have hWv_eq : Complex.lambertW z v * Complex.exp (Complex.lambertW z v) = v :=
    Complex.lambertW_mul_exp_of_ne_zero z hv
  rw [nablaBase_def, nablaLambertParam]
  have hlin : 1 - (β : ℂ) * (1 / (β : ℂ) - (1 / (α : ℂ)) * Complex.lambertW z v) =
      ((β : ℂ) / (α : ℂ)) * Complex.lambertW z v := by field_simp [hαc, hβc]; ring
  have hexp_arg : (α : ℂ) * (1 / (β : ℂ) - (1 / (α : ℂ)) * Complex.lambertW z v) =
      (α : ℂ) / (β : ℂ) - Complex.lambertW z v := by field_simp [hαc, hβc]
  rw [hlin, hexp_arg]
  simp only [Complex.exp_sub, div_eq_mul_inv]
  have hexp_inv : (Complex.exp (Complex.lambertW z v))⁻¹ = Complex.lambertW z v / v := by
    rw [eq_div_iff hv, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _), mul_comm, hWv_eq]
  rw [hexp_inv]
  dsimp [v]
  simp only [Complex.exp_sub, div_eq_mul_inv]
  push_cast
  field_simp [hαc, hβc, hρc, hWv_ne, Complex.exp_ne_zero]
  exact div_self (Complex.lambertW_ne_zero z
    (div_ne_zero (mul_ne_zero hαc (Complex.exp_ne_zero _))
      (mul_ne_zero (mul_ne_zero hβc hρc) (Complex.exp_ne_zero _))))

/-- Surjectivity of `nablaLambertParam` onto `ℂ \ {1 / β}` with `ρ > 0`, `φ ∈ [0, 2π)`,
and `z ∈ ℤ`. -/
theorem exists_nablaLambertParam_eq {α β : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ≠ 1 / (β : ℂ)) :
    ∃ ρ > 0, ∃ φ ∈ Set.Ico 0 (2 * Real.pi), ∃ z : ℤ,
      lam = nablaLambertParam α β ρ φ z := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hb_ne : nablaBase α β lam ≠ 0 := nablaBase_ne_zero hβ hlam
  set ρ : ℝ := ‖nablaBase α β lam‖
  set θ : ℝ := (nablaBase α β lam).arg
  set φ : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
  have hρ : 0 < ρ := norm_pos_iff.mpr hb_ne
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hφ : φ ∈ Set.Ico 0 (2 * Real.pi) := by
    dsimp [φ]
    split_ifs with hθ
    · exact ⟨hθ, (Complex.arg_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
    · push Not at hθ
      exact ⟨by linarith [Complex.neg_pi_lt_arg (nablaBase α β lam)], by linarith⟩
  have hexp_φ : Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [φ]
    split_ifs with hθ
    · rfl
    · have hshift : ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (θ : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [hshift]; exact Complex.exp_periodic ((θ : ℂ) * Complex.I)
  set w : ℂ := (α : ℂ) / (β : ℂ) - (α : ℂ) * lam
  obtain ⟨z, hz⟩ := Complex.exists_mem_lambertWBranchDomain w
  refine ⟨ρ, hρ, φ, hφ, z, ?_⟩
  have hbase_polar : nablaBase α β lam = (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [hexp_φ]; exact (Complex.norm_mul_exp_arg_mul_I (nablaBase α β lam)).symm
  have hw_mul : w * Complex.exp w =
      ((α / (ρ * β) : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) - (φ : ℂ) * Complex.I) := by
    have hrel : (1 - (β : ℂ) * lam)⁻¹ * Complex.exp ((α : ℂ) * lam) =
        (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by rwa [← nablaBase_def]
    have hinv_rel : (1 - (β : ℂ) * lam) * Complex.exp (-((α : ℂ) * lam)) =
        (ρ : ℂ)⁻¹ * Complex.exp (-((φ : ℂ) * Complex.I)) := by
      have hinv := congrArg Inv.inv hrel
      simp only [mul_inv, inv_inv, ← Complex.exp_neg] at hinv
      linear_combination hinv
    dsimp [w]
    simp only [sub_eq_add_neg, Complex.exp_add, div_eq_mul_inv]
    have hfac : (α : ℂ) * (β : ℂ)⁻¹ + -((α : ℂ) * lam) =
        ((α : ℂ) * (β : ℂ)⁻¹) * (1 - (β : ℂ) * lam) := by field_simp [hαc, hβc]; ring
    rw [hfac]
    calc ((α : ℂ) * (β : ℂ)⁻¹) * (1 - (β : ℂ) * lam) *
          (Complex.exp ((α : ℂ) * (β : ℂ)⁻¹) * Complex.exp (-((α : ℂ) * lam)))
        = ((α : ℂ) * (β : ℂ)⁻¹) *
            ((1 - (β : ℂ) * lam) * Complex.exp (-((α : ℂ) * lam))) *
            Complex.exp ((α : ℂ) * (β : ℂ)⁻¹) := by ring
      _ = ((α : ℂ) * (β : ℂ)⁻¹) * ((ρ : ℂ)⁻¹ * Complex.exp (-((φ : ℂ) * Complex.I))) *
            Complex.exp ((α : ℂ) * (β : ℂ)⁻¹) := by rw [hinv_rel]
      _ = ((α / (ρ * β) : ℝ) : ℂ) *
            (Complex.exp ((α / β : ℝ) : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))) := by
          push_cast; field_simp [hαc, hβc, hρc]
  have hWz : Complex.lambertW z
      (((α / (ρ * β) : ℝ) : ℂ) * Complex.exp ((α / β : ℝ) - (φ : ℂ) * Complex.I)) = w := by
    rw [← hw_mul]; exact Complex.lambertW_mul_exp_self hz
  rw [nablaLambertParam, hWz]
  dsimp [w]; field_simp [hαc, hβc]; ring

/-- Along the unit-modulus manifold `ρ = 1`, every nabla branch value satisfies `0 ≤ Re(λ)`. -/
theorem re_nablaLambertParam_nonneg_of_rho_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (φ : ℝ) (z : ℤ) :
    0 ≤ (nablaLambertParam α β 1 φ z).re := by
  set lam := nablaLambertParam α β 1 φ z
  have hnorm1 : ‖nablaBase α β lam‖ = 1 := by
    rw [nablaBase_nablaLambertParam hα hβ zero_lt_one φ z, Complex.ofReal_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_nablaBase] at hnorm1
  by_contra hneg; push Not at hneg
  have hexp_lt : Real.exp (α * lam.re) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hα hneg)
  have hre_gt : 1 < (1 - (β : ℂ) * lam).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    linarith [mul_neg_of_pos_of_neg hβ hneg]
  have hinv_lt : ‖1 - (β : ℂ) * lam‖⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (hre_gt.trans_le (Complex.re_le_norm _))
  nlinarith [Real.exp_pos (α * lam.re)]

/-- Along `ρ = 1`, `‖nablaExp α β lam t‖ = exp(j Re(λ)) ∈ [1, exp(α Re(λ))]` for `t ∈ ℙ_{α, β}`. -/
theorem norm_nablaExp_mem_Icc_of_rho_eq_one {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ timeScale α β) (φ : ℝ) (z : ℤ) :
    ‖nablaExp α β (nablaLambertParam α β 1 φ z) t‖ ∈
      Set.Icc 1 (Real.exp (α * (nablaLambertParam α β 1 φ z).re)) := by
  set lam := nablaLambertParam α β 1 φ z
  have hj := stepOffset_mem_Icc hα hβ ht
  have hnorm_base : ‖nablaBase α β lam‖ = 1 := by
    rw [nablaBase_nablaLambertParam hα hβ zero_lt_one φ z, Complex.ofReal_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_eq : ‖nablaExp α β lam t‖ = Real.exp (stepOffset α β t * lam.re) := by
    conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
    rw [nablaExp_add_offset hα hβ lam _ hj, norm_mul, norm_pow, hnorm_base, one_pow, one_mul,
      Complex.norm_exp]
    simp [Complex.mul_re, mul_comm]
  have hre_nonneg : 0 ≤ lam.re := re_nablaLambertParam_nonneg_of_rho_eq_one hα hβ φ z
  rw [hnorm_eq]
  exact ⟨Real.one_le_exp (mul_nonneg hj.1 hre_nonneg),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj.2 hre_nonneg)⟩

/-- Theorem 3.3: complex equilibrium stability classification for the
nabla dynamic equation `x^∇(t) = λ x(t)` with `λ = nablaLambertParam α β ρ φ z`. -/
theorem theorem_3_3 {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (φ : ℝ) (z : ℤ) :
    (ρ < 1 → IsNablaAsymptoticallyStable α β (nablaLambertParam α β ρ φ z)) ∧
    (ρ = 1 → IsNablaStable α β (nablaLambertParam α β ρ φ z)) ∧
    (1 < ρ → IsNablaUnstable α β (nablaLambertParam α β ρ φ z)) := by
  have hlam : nablaLambertParam α β ρ φ z ≠ 1 / (β : ℂ) :=
    nablaLambertParam_ne_inv hα hβ hρ φ z
  have hnorm : ‖nablaBase α β (nablaLambertParam α β ρ φ z)‖ = ρ := by
    rw [nablaBase_nablaLambertParam hα hβ hρ φ z, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    rw [isNablaAsymptoticallyStable_iff_norm_nablaBase_lt_one hα hβ hlam, hnorm]; exact hlt
  · rintro rfl; rw [isNablaStable_iff_norm_nablaBase_le_one hα hβ hlam, hnorm]
  · intro hgt; rw [isNablaUnstable_iff_one_lt_norm_nablaBase hα hβ hlam, hnorm]; exact hgt

end Papers.arxiv_2606_02635
