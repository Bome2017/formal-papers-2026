module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.NonzeroOmegaLinear
public import Papers.arxiv_2610_07598.NonzeroThetaConvective

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Nonzero-Mode Vorticity Buoyancy (`J₁`–`J₆`) and Streamfunction Advection (`J₁₂`) Bounds

Decomposition of `modeOmegaConvectiveTerm` into `modeAdvectInnerTerm1..5` (`J₇`–`J₁₁`) plus the
streamfunction term `modeOmegaStreamAdvectTerm` (`J₁₂`), the buoyancy forcing bound
`omegaBuoyancy_bound` (`\eqref{4.65}`–`\eqref{4.66}`), and the streamfunction convective bound
`omegaStreamAdvect_bound` (`\eqref{j12}`) for Nangao Zhang, *Stability threshold of the Poiseuille
flow in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`, `arXiv:2610.07598v1`),
Section 4, under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 4 (`\eqref{4.65}`, `\eqref{4.66}`, `\eqref{j12}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

/-! ### 1. Splitting `modeOmegaConvectiveTerm` into `J₇`–`J₁₁` and `J₁₂` -/

/-- Sixth convective vorticity forcing term
`200 ν^{-1/2} |k|^{1/2} Re⟨φ_k, Nω⟩` (`J₁₂` mode contribution). -/
noncomputable def modeOmegaStreamAdvectTerm (D : VerticalDomain) (ν : ℝ) (k : ℤ)
    (φk Nω : ℝ → ℂ) : ℝ :=
  200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yInnerRe D φk Nω

theorem modeOmegaStreamAdvectTerm_def (D : VerticalDomain) (ν : ℝ) (k : ℤ) (φk Nω : ℝ → ℂ) :
    modeOmegaStreamAdvectTerm D ν k φk Nω =
      200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yInnerRe D φk Nω := by rfl

theorem modeOmegaConvectiveTerm_eq (D : VerticalDomain) (ν : ℝ) (k : ℤ) (ωk φk Nω : ℝ → ℂ) :
    modeOmegaConvectiveTerm D ν k ωk φk Nω =
      modeAdvectInnerTerm1 D ωk Nω + modeAdvectInnerTerm2 D ν k ωk Nω +
        5 * modeAdvectInnerTerm3 D k ωk Nω + (5 / 2 : ℝ) * modeAdvectInnerTerm4 D k ωk Nω +
        100 * modeAdvectInnerTerm5 D ν k ωk Nω + modeOmegaStreamAdvectTerm D ν k φk Nω := by
  rw [modeOmegaConvectiveTerm_def, modeAdvectInnerTerm1_def, modeAdvectInnerTerm2_def,
    modeAdvectInnerTerm3_def, modeAdvectInnerTerm4_def, modeAdvectInnerTerm5_def,
    modeOmegaStreamAdvectTerm_def]
  ring

/-! ### 2. Buoyancy Forcing Estimates (`J₁`–`J₆`, `\eqref{4.65}`–`\eqref{4.66}`) -/

private theorem abs_yInnerRe_I_mul_le {D : VerticalDomain} (k : ℤ) {g h : ℝ → ℂ}
    (hg : MemLp g 2 D.measure) (hh : MemLp h 2 D.measure) :
    |yInnerRe D g (fun y ↦ Complex.I * (k : ℂ) * h y)| ≤ |(k : ℝ)| * yNorm D g * yNorm D h := by
  have h1 := abs_yInnerRe_le_yNorm_mul_yNorm hg (hh.const_mul (Complex.I * (k : ℂ)))
  rw [yNorm_I_mul_intCast] at h1
  exact h1.trans_eq (by ring)

private theorem abs_yInnerRe_I_mul_left_right_le {D : VerticalDomain} (k : ℤ) {g h : ℝ → ℂ}
    (hg : MemLp g 2 D.measure) (hh : MemLp h 2 D.measure) :
    |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * g y) (fun y ↦ Complex.I * (k : ℂ) * h y)| ≤
      |(k : ℝ)| ^ 2 * yNorm D g * yNorm D h := by
  have h1 := abs_yInnerRe_I_mul_le k (hg.const_mul (Complex.I * (k : ℂ))) hh
  rw [yNorm_I_mul_intCast] at h1
  exact h1.trans_eq (by ring)

private theorem abs_modeOmegaBuoyancy_B2_le {D : VerticalDomain} (k : ℤ)
    {ωk θk : ℝ → ℂ} (hreg_ω : ModeProfileRegular D ωk) (hreg_θ : ModeProfileRegular D θk) :
    |yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y)| ≤
      |(k : ℝ)| * yNorm D (dyyFun ωk) * yNorm D θk := by
  have hk_mul : (fun y : ℝ ↦ Complex.I * (k : ℂ) * dyFun θk y) =
      dyFun fun y ↦ Complex.I * (k : ℂ) * θk y := by
    rw [dyFun_const_mul _ hreg_θ.diff_g]
  have hibp := yInnerRe_dyFun_left hreg_ω.diff_dy
    (fun y ↦ (hreg_θ.diff_g y).const_mul (Complex.I * (k : ℂ)))
    hreg_ω.memLp_dy (hreg_θ.memLp_g.const_mul _) (dyFun_dyFun ωk ▸ hreg_ω.memLp_dyy)
    (hk_mul ▸ hreg_θ.memLp_dy.const_mul _)
    fun y hy ↦ Or.inr (by simp [hreg_θ.bdry_zero y hy])
  have hneg : yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y) =
      -yInnerRe D (dyyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * θk y) := by
    rw [hk_mul]; rw [dyFun_dyFun] at hibp; linarith
  rw [hneg, abs_neg]
  exact abs_yInnerRe_I_mul_le k hreg_ω.memLp_dyy hreg_θ.memLp_g

private theorem abs_modeOmegaBuoyancy_B5_le {D : VerticalDomain} (k : ℤ) {ωk θk : ℝ → ℂ}
    (hω : MemLp (fun y : ℝ ↦ (y : ℂ) * ωk y) 2 D.measure)
    (hθ : MemLp (fun y : ℝ ↦ (y : ℂ) * θk y) 2 D.measure) :
    |yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y) (fun y ↦ Complex.I * (k : ℂ) * θk y)| ≤
      |(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * ωk y) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * θk y) := by
  have hshift : yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y)
      (fun y ↦ Complex.I * (k : ℂ) * θk y) =
      yInnerRe D (fun y ↦ (y : ℂ) * ωk y)
        (fun y ↦ Complex.I * (k : ℂ) * ((y : ℂ) * θk y)) := by
    rw [show (fun y : ℝ ↦ ((y : ℂ) ^ 2) * ωk y) = fun y : ℝ ↦ (y : ℂ) * ((y : ℂ) * ωk y) from
      funext fun _ ↦ by ring, yInnerRe_y_mul_left]
    congr 1; ext _; ring
  rw [hshift]
  exact abs_yInnerRe_I_mul_le k hω hθ

private theorem abs_modeOmegaBuoyancy_ptwise {D : VerticalDomain} {ν : ℝ} (hν : 0 ≤ ν)
    {k : ℤ} (hk : k ≠ 0) {ωk φk θk : ℝ → ℂ}
    (hreg_ω : ModeProfileRegular D ωk) (hreg_φ : ModeProfileRegular D φk)
    (hreg_θ : ModeProfileRegular D θk) :
    |modeOmegaBuoyancyTerm D ν k ωk φk θk| ≤
      ((7 / 2 : ℝ) * (|(k : ℝ)| * yNorm D ωk * yNorm D θk) +
       ν ^ (1 / 2 : ℝ) * (|(k : ℝ)| ^ (1 / 2 : ℝ) * yNorm D (dyyFun ωk) * yNorm D θk) +
       5 * (|(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun ωk y) * yNorm D θk)) +
      (100 * ν ^ (-(1 / 2 : ℝ)) * (|(k : ℝ)| ^ (3 / 2 : ℝ) *
         yNorm D (fun y : ℝ ↦ (y : ℂ) * ωk y) * yNorm D (fun y : ℝ ↦ (y : ℂ) * θk y)) +
       200 * ν ^ (-(1 / 2 : ℝ)) * (|(k : ℝ)| ^ (3 / 2 : ℝ) * yNorm D φk * yNorm D θk)) := by
  have hk0 : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hb1 := abs_yInnerRe_I_mul_le k hreg_ω.memLp_g hreg_θ.memLp_g
  have hb2 := abs_modeOmegaBuoyancy_B2_le k hreg_ω hreg_θ
  have hb3 := abs_yInnerRe_I_mul_left_right_le k hreg_ω.memLp_y_dy hreg_θ.memLp_g
  have hb4 := abs_yInnerRe_I_mul_left_right_le k hreg_ω.memLp_g hreg_θ.memLp_g
  have hb5 := abs_modeOmegaBuoyancy_B5_le k hreg_ω.memLp_y_g hreg_θ.memLp_y_g
  have hb6 := abs_yInnerRe_I_mul_le k hreg_φ.memLp_g hreg_θ.memLp_g
  have hT2 : ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
      |yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y)| ≤
      ν ^ (1 / 2 : ℝ) * (|(k : ℝ)| ^ (1 / 2 : ℝ) * yNorm D (dyyFun ωk) * yNorm D θk) := by
    have hk_sub : |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| = |(k : ℝ)| ^ (1 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one |(k : ℝ)|]
      rw [← Real.rpow_add hk0]; congr 1; norm_num
    calc ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          |yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y)|
        ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
            (|(k : ℝ)| * yNorm D (dyyFun ωk) * yNorm D θk) := by gcongr
      _ = ν ^ (1 / 2 : ℝ) * ((|(k : ℝ)| ^ (-(1 / 2 : ℝ)) * |(k : ℝ)|) *
            yNorm D (dyyFun ωk) * yNorm D θk) := by ring
      _ = _ := by rw [hk_sub]
  have hT3 : 5 * |(k : ℝ)|⁻¹ *
      |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun ωk y)
        (fun y ↦ Complex.I * (k : ℂ) * θk y)| ≤
      5 * (|(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun ωk y) * yNorm D θk) := by
    rw [show (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun ωk y) =
        fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun ωk y) from funext fun _ ↦ by ring]
    calc 5 * |(k : ℝ)|⁻¹ * |yInnerRe D _ _|
        ≤ 5 * |(k : ℝ)|⁻¹ * (|(k : ℝ)| ^ 2 * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun ωk y) *
            yNorm D θk) := by gcongr
      _ = 5 * ((|(k : ℝ)|⁻¹ * |(k : ℝ)| ^ 2) *
            yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun ωk y) * yNorm D θk) := by ring
      _ = _ := by rw [show |(k : ℝ)|⁻¹ * |(k : ℝ)| ^ 2 = |(k : ℝ)| by field_simp [hk0.ne']]
  have hT4 : (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ *
      |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * ωk y) (fun y ↦ Complex.I * (k : ℂ) * θk y)| ≤
      (5 / 2 : ℝ) * (|(k : ℝ)| * yNorm D ωk * yNorm D θk) := by
    calc (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * |yInnerRe D _ _|
        ≤ (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * (|(k : ℝ)| ^ 2 * yNorm D ωk * yNorm D θk) := by gcongr
      _ = (5 / 2 : ℝ) * ((|(k : ℝ)|⁻¹ * |(k : ℝ)| ^ 2) * yNorm D ωk * yNorm D θk) := by ring
      _ = _ := by rw [show |(k : ℝ)|⁻¹ * |(k : ℝ)| ^ 2 = |(k : ℝ)| by field_simp [hk0.ne']]
  have hk32 : |(k : ℝ)| ^ (1 / 2 : ℝ) * |(k : ℝ)| = |(k : ℝ)| ^ (3 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one |(k : ℝ)|]
    rw [← Real.rpow_add hk0]; congr 1; norm_num
  have hT5 : 100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      |yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y) (fun y ↦ Complex.I * (k : ℂ) * θk y)| ≤
      100 * ν ^ (-(1 / 2 : ℝ)) * (|(k : ℝ)| ^ (3 / 2 : ℝ) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * ωk y) * yNorm D (fun y : ℝ ↦ (y : ℂ) * θk y)) := by
    calc 100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * |yInnerRe D _ _|
        ≤ 100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
            (|(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * ωk y) *
              yNorm D (fun y : ℝ ↦ (y : ℂ) * θk y)) := by gcongr
      _ = 100 * ν ^ (-(1 / 2 : ℝ)) * ((|(k : ℝ)| ^ (1 / 2 : ℝ) * |(k : ℝ)|) *
            yNorm D (fun y : ℝ ↦ (y : ℂ) * ωk y) * yNorm D (fun y : ℝ ↦ (y : ℂ) * θk y)) := by
          ring
      _ = _ := by rw [hk32]
  have hT6 : 200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      |yInnerRe D φk (fun y ↦ Complex.I * (k : ℂ) * θk y)| ≤
      200 * ν ^ (-(1 / 2 : ℝ)) * (|(k : ℝ)| ^ (3 / 2 : ℝ) * yNorm D φk * yNorm D θk) := by
    calc 200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * |yInnerRe D _ _|
        ≤ 200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
            (|(k : ℝ)| * yNorm D φk * yNorm D θk) := by gcongr
      _ = 200 * ν ^ (-(1 / 2 : ℝ)) * ((|(k : ℝ)| ^ (1 / 2 : ℝ) * |(k : ℝ)|) *
            yNorm D φk * yNorm D θk) := by ring
      _ = _ := by rw [hk32]
  have hnn_nu : 0 ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) := by positivity
  have hnn_k5 : 0 ≤ 5 * |(k : ℝ)|⁻¹ := by positivity
  have hnn_k52 : 0 ≤ (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ := by positivity
  have hnn_100 : 0 ≤ 100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) := by positivity
  have hnn_200 : 0 ≤ 200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) := by positivity
  rw [modeOmegaBuoyancyTerm_def]
  have htri : |yInnerRe D ωk (fun y ↦ Complex.I * (k : ℂ) * θk y) +
        ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y) -
        5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun ωk y)
          (fun y ↦ Complex.I * (k : ℂ) * θk y) -
        (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * ωk y)
          (fun y ↦ Complex.I * (k : ℂ) * θk y) +
        100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y) (fun y ↦ Complex.I * (k : ℂ) * θk y) -
        200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          yInnerRe D φk (fun y ↦ Complex.I * (k : ℂ) * θk y)| ≤
      |yInnerRe D ωk (fun y ↦ Complex.I * (k : ℂ) * θk y)| +
        ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          |yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y)| +
        5 * |(k : ℝ)|⁻¹ * |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun ωk y)
          (fun y ↦ Complex.I * (k : ℂ) * θk y)| +
        (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * ωk y)
          (fun y ↦ Complex.I * (k : ℂ) * θk y)| +
        100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          |yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y) (fun y ↦ Complex.I * (k : ℂ) * θk y)| +
        200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          |yInnerRe D φk (fun y ↦ Complex.I * (k : ℂ) * θk y)| := by
    have ha1 := abs_add_le
      (yInnerRe D ωk (fun y ↦ Complex.I * (k : ℂ) * θk y) +
        ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y) -
        5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun ωk y)
          (fun y ↦ Complex.I * (k : ℂ) * θk y) -
        (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * ωk y)
          (fun y ↦ Complex.I * (k : ℂ) * θk y))
      (100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y) (fun y ↦ Complex.I * (k : ℂ) * θk y))
    have ha2 := abs_sub
      (yInnerRe D ωk (fun y ↦ Complex.I * (k : ℂ) * θk y) +
        ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y) -
        5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun ωk y)
          (fun y ↦ Complex.I * (k : ℂ) * θk y) -
        (5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * ωk y)
          (fun y ↦ Complex.I * (k : ℂ) * θk y) +
        100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * ωk y) (fun y ↦ Complex.I * (k : ℂ) * θk y))
      (200 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yInnerRe D φk (fun y ↦ Complex.I * (k : ℂ) * θk y))
    have ha3 := abs_sub
      (yInnerRe D ωk (fun y ↦ Complex.I * (k : ℂ) * θk y) +
        ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y) -
        5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun ωk y)
          (fun y ↦ Complex.I * (k : ℂ) * θk y))
      ((5 / 2 : ℝ) * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * ωk y)
        (fun y ↦ Complex.I * (k : ℂ) * θk y))
    have ha4 := abs_sub
      (yInnerRe D ωk (fun y ↦ Complex.I * (k : ℂ) * θk y) +
        ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y))
      (5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun ωk y)
        (fun y ↦ Complex.I * (k : ℂ) * θk y))
    have ha5 := abs_add_le (yInnerRe D ωk (fun y ↦ Complex.I * (k : ℂ) * θk y))
      (ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
        yInnerRe D (dyFun ωk) (fun y ↦ Complex.I * (k : ℂ) * dyFun θk y))
    simp only [abs_mul, abs_of_nonneg hnn_nu, abs_of_nonneg hnn_k5, abs_of_nonneg hnn_k52,
      abs_of_nonneg hnn_100, abs_of_nonneg hnn_200] at ha1 ha2 ha3 ha4 ha5
    linarith
  linarith [htri, hb1, hT2, hT3, hT4, hT5, hT6]

private theorem young_sixteenth_sq {c Dω X : ℝ} (hDω : 0 ≤ Dω) :
    c * Real.sqrt Dω * X ≤ (1 / 16 : ℝ) * Dω + 4 * c ^ 2 * X ^ 2 := by
  have hsq : 0 ≤ ((1 / 4 : ℝ) * Real.sqrt Dω - 2 * c * X) ^ 2 := sq_nonneg _
  have hr : Real.sqrt Dω * Real.sqrt Dω = Dω := Real.mul_self_sqrt hDω
  nlinarith [sq_nonneg (c * X)]

/-- Explicit constant `360000` in the buoyancy estimate `omegaBuoyancy_bound`
(`\eqref{4.65}`–`\eqref{4.66}`). -/
@[expose] def omegaBuoyancyConst : ℝ := 360000

theorem omegaBuoyancyConst_def : omegaBuoyancyConst = 360000 := rfl

theorem omegaBuoyancyConst_pos : 0 < omegaBuoyancyConst := by
  rw [omegaBuoyancyConst_def]; norm_num

/-- Nonzero-mode vorticity buoyancy bound (`J₁`–`J₆`, `\eqref{4.65}`–`\eqref{4.66}`). -/
theorem omegaBuoyancy_bound {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hμ1 : μ ≤ 1) {ωk φk θk : ℤ → ℝ → ℂ}
    (hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k))
    (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hreg_θ : ∀ k ≠ 0, ModeProfileRegular D (θk k))
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1))
    (hsum_Dθ : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1)) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1)) ∧
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1) ≤
      (1 / 8 : ℝ) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk +
        omegaBuoyancyConst * (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) +
          ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * nonzeroThetaDissipation D ν μ m δ₀ t θk := by
  let D_ω := nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk
  let D_θ := nonzeroThetaDissipation D ν μ m δ₀ t θk
  have hDω_nn : 0 ≤ D_ω := nonzeroOmegaDissipation_nonneg hν.le ωk φk
  have hDθ_nn : 0 ≤ D_θ := nonzeroThetaDissipation_nonneg hμ.le θk
  obtain ⟨hω_0, hω_12, _, _, _⟩ :=
    exp_tsum_omega_le_nonzeroOmegaDissipation (μ := μ) (δ₀ := δ₀) (t := t) hν hsum_Dω
  obtain ⟨_, _, hω_dyy⟩ :=
    exp_tsum_dy_omega_le_nonzeroOmegaDissipation (μ := μ) (δ₀ := δ₀) (t := t) hν hsum_Dω
  obtain ⟨hyω_1, _, _, _, hyω_dy, _⟩ :=
    exp_tsum_y_omega_le_nonzeroOmegaDissipation (μ := μ) (δ₀ := δ₀) (t := t) hν hsum_Dω
  obtain ⟨_, _, hφ_3⟩ :=
    exp_tsum_stream_le_nonzeroOmegaDissipation (μ := μ) (δ₀ := δ₀) (t := t) hν.le hsum_Dω
  obtain ⟨hθ_0, _, _, hθ_32, _⟩ :=
    exp_tsum_theta_le_nonzeroThetaDissipation (ν := ν) (δ₀ := δ₀) (t := t) hμ hsum_Dθ
  obtain ⟨hyθ_1, _, _, hyθ_2, _, _⟩ :=
    exp_tsum_y_theta_le_nonzeroThetaDissipation (ν := ν) (δ₀ := δ₀) (t := t) hμ hsum_Dθ
  have hcs14 := expNZBound_const_mul (by norm_num : (0 : ℝ) ≤ 7 / 2) <|
    cs_exp_rpow (r₁ := 2 * m + 1 / 2) (r₂ := 2 * m + 3 / 2) (p₁ := m + 1 / 4) (p₂ := m + 3 / 4)
      (p := 2 * m + 1) (by ring) (by ring) (by ring) (fun k ↦ yNorm_nonneg D (ωk k))
      (fun k ↦ yNorm_nonneg D (θk k)) (expModeBound_sq_yNorm hω_12) (expModeBound_sq_yNorm hθ_32)
  have hcs2 := expNZBound_const_mul (Real.rpow_nonneg hν.le (1 / 2 : ℝ)) <|
    cs_exp_rpow (r₁ := 2 * m - 1 / 2) (r₂ := 2 * m + 3 / 2) (p₁ := m - 1 / 4) (p₂ := m + 3 / 4)
      (p := 2 * m + 1 / 2) (by ring) (by ring) (by ring) (fun k ↦ yNorm_nonneg D (dyyFun (ωk k)))
      (fun k ↦ yNorm_nonneg D (θk k)) (expModeBound_sq_yNorm hω_dyy) (expModeBound_sq_yNorm hθ_32)
  have hcs3 := expNZBound_const_mul (by norm_num : (0 : ℝ) ≤ 5) <|
    cs_exp_rpow (r₁ := 2 * m + 1 / 2) (r₂ := 2 * m + 3 / 2) (p₁ := m + 1 / 4) (p₂ := m + 3 / 4)
      (p := 2 * m + 1) (by ring) (by ring) (by ring)
      (fun k ↦ yNorm_nonneg D fun y : ℝ ↦ (y : ℂ) * dyFun (ωk k) y)
      (fun k ↦ yNorm_nonneg D (θk k)) (expModeBound_sq_yNorm hyω_dy)
      (expModeBound_sq_yNorm hθ_32)
  have hcs5 := expNZBound_const_mul (by positivity : 0 ≤ 100 * ν ^ (-(1 / 2 : ℝ))) <|
    cs_exp_rpow (r₁ := 2 * m + 1) (r₂ := 2 * m + 2) (p₁ := m + 1 / 2) (p₂ := m + 1)
      (p := 2 * m + 3 / 2) (by ring) (by ring) (by ring)
      (fun k ↦ yNorm_nonneg D fun y : ℝ ↦ (y : ℂ) * ωk k y)
      (fun k ↦ yNorm_nonneg D fun y : ℝ ↦ (y : ℂ) * θk k y)
      (expModeBound_sq_yNorm hyω_1) (expModeBound_sq_yNorm hyθ_2)
  have hcs6 := expNZBound_const_mul (by positivity : 0 ≤ 200 * ν ^ (-(1 / 2 : ℝ))) <|
    cs_exp_rpow (r₁ := 2 * m + 3) (r₂ := 2 * m) (p₁ := m + 3 / 2) (p₂ := m)
      (p := 2 * m + 3 / 2) (by ring) (by ring) (by ring) (fun k ↦ yNorm_nonneg D (φk k))
      (fun k ↦ yNorm_nonneg D (θk k)) (expModeBound_sq_yNorm hφ_3) (expModeBound_sq_yNorm hθ_0)
  have hall := expNZBound_add (expNZBound_add (expNZBound_add hcs14 hcs2) hcs3)
    (expNZBound_add hcs5 hcs6)
  let T : {k : ℤ // k ≠ 0} → ℝ :=
    fun k ↦ |(k.1 : ℝ)| ^ (2 * m) * modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1)
  let Tabs : {k : ℤ // k ≠ 0} → ℝ := fun k ↦ |T k|
  have hT_pt : ∀ k : {k : ℤ // k ≠ 0}, Tabs k ≤
      ((7 / 2 : ℝ) * (|(k.1 : ℝ)| ^ (2 * m + 1) * (yNorm D (ωk k.1) * yNorm D (θk k.1))) +
       ν ^ (1 / 2 : ℝ) * (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
         (yNorm D (dyyFun (ωk k.1)) * yNorm D (θk k.1))) +
       5 * (|(k.1 : ℝ)| ^ (2 * m + 1) *
         (yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (ωk k.1) y) * yNorm D (θk k.1)))) +
      (100 * ν ^ (-(1 / 2 : ℝ)) * (|(k.1 : ℝ)| ^ (2 * m + 3 / 2) *
         (yNorm D (fun y : ℝ ↦ (y : ℂ) * ωk k.1 y) * yNorm D (fun y : ℝ ↦ (y : ℂ) * θk k.1 y))) +
       200 * ν ^ (-(1 / 2 : ℝ)) * (|(k.1 : ℝ)| ^ (2 * m + 3 / 2) *
         (yNorm D (φk k.1) * yNorm D (θk k.1)))) := fun k ↦ by
    have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
    have hpt := abs_modeOmegaBuoyancy_ptwise hν.le k.2
      (hreg_ω k.1 k.2) (hreg_φ k.1 k.2) (hreg_θ k.1 k.2)
    have hmul := mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg hk0.le (2 * m))
    have habs_T : Tabs k = |(k.1 : ℝ)| ^ (2 * m) *
        |modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1)| := by
      dsimp [Tabs, T]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hk0.le _)]
    rw [habs_T]
    refine hmul.trans_eq ?_
    have r1 : |(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| = |(k.1 : ℝ)| ^ (2 * m + 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one |(k.1 : ℝ)|]
      rw [← Real.rpow_add hk0]
    have r12 : |(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) =
        |(k.1 : ℝ)| ^ (2 * m + 1 / 2) := by rw [← Real.rpow_add hk0]
    have r32 : |(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (3 / 2 : ℝ) =
        |(k.1 : ℝ)| ^ (2 * m + 3 / 2) := by rw [← Real.rpow_add hk0]
    calc |(k.1 : ℝ)| ^ (2 * m) * _
        = (7 / 2 : ℝ) * ((|(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)|) *
              (yNorm D (ωk k.1) * yNorm D (θk k.1))) +
            ν ^ (1 / 2 : ℝ) * ((|(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ)) *
              (yNorm D (dyyFun (ωk k.1)) * yNorm D (θk k.1))) +
            5 * ((|(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)|) *
              (yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (ωk k.1) y) * yNorm D (θk k.1))) +
          (100 * ν ^ (-(1 / 2 : ℝ)) * ((|(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (3 / 2 : ℝ)) *
              (yNorm D (fun y : ℝ ↦ (y : ℂ) * ωk k.1 y) *
                yNorm D (fun y : ℝ ↦ (y : ℂ) * θk k.1 y))) +
            200 * ν ^ (-(1 / 2 : ℝ)) * ((|(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (3 / 2 : ℝ)) *
              (yNorm D (φk k.1) * yNorm D (θk k.1)))) := by ring
      _ = _ := by rw [r1, r12, r32]
  have hbound_Tabs := expNZBound_mono (fun k ↦ abs_nonneg (T k)) hT_pt le_rfl hall
  have hsum_T : Summable T := hbound_Tabs.1.of_abs
  have hts_le : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k, T k ≤
      Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k, Tabs k :=
    mul_le_mul_of_nonneg_left (hsum_T.tsum_mono hbound_Tabs.1 fun k ↦ le_abs_self (T k))
      (Real.exp_pos _).le
  refine ⟨hsum_T, (hts_le.trans hbound_Tabs.2).trans ?_⟩
  simp only [sqrt_rpow_mul hν.le, sqrt_rpow_mul hμ.le]
  have hν_14 : ν ^ (1 / 2 : ℝ) * ν ^ (-(3 / 2 : ℝ) / 2) = ν ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hν]; congr 1; norm_num
  have hμ_16_14 : μ ^ (-(1 / 3 : ℝ) / 2) ≤ μ ^ (-(1 / 2 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hμ hμ1 (by norm_num)
  have hp1 : ((7 / 2 : ℝ) * (ν ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_ω *
          (μ ^ (-(5 / 6 : ℝ) / 2) * Real.sqrt D_θ)) +
        ν ^ (1 / 2 : ℝ) * (ν ^ (-(3 / 2 : ℝ) / 2) * Real.sqrt D_ω *
          (μ ^ (-(5 / 6 : ℝ) / 2) * Real.sqrt D_θ)) +
        5 * (ν ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_ω *
          (μ ^ (-(5 / 6 : ℝ) / 2) * Real.sqrt D_θ))) =
      (19 / 2 : ℝ) * Real.sqrt D_ω *
        (ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(5 / 12 : ℝ)) * Real.sqrt D_θ) := by
    rw [show (-(1 / 2 : ℝ) / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num,
      show (-(5 / 6 : ℝ) / 2 : ℝ) = -(5 / 12 : ℝ) by norm_num]
    calc _ = (7 / 2 + 5) * Real.sqrt D_ω * (ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(5 / 12 : ℝ)) *
            Real.sqrt D_θ) + (ν ^ (1 / 2 : ℝ) * ν ^ (-(3 / 2 : ℝ) / 2)) * Real.sqrt D_ω *
            (μ ^ (-(5 / 12 : ℝ)) * Real.sqrt D_θ) := by ring
      _ = _ := by rw [hν_14]; ring
  have hp2 : 100 * ν ^ (-(1 / 2 : ℝ)) *
          (Real.sqrt D_ω * (μ ^ (-(1 / 3 : ℝ) / 2) * Real.sqrt D_θ)) +
        200 * ν ^ (-(1 / 2 : ℝ)) *
          (Real.sqrt D_ω * (μ ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_θ)) ≤
      300 * Real.sqrt D_ω * (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) * Real.sqrt D_θ) := by
    calc _ ≤ 100 * ν ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt D_ω * (μ ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_θ)) +
          200 * ν ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt D_ω * (μ ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_θ)) := by
            gcongr
      _ = _ := by rw [show (-(1 / 2 : ℝ) / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num]; ring
  have hy1 := young_sixteenth_sq (c := 19 / 2)
    (X := ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(5 / 12 : ℝ)) * Real.sqrt D_θ) hDω_nn
  have hy2 := young_sixteenth_sq (c := 300)
    (X := ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) * Real.sqrt D_θ) hDω_nn
  have hsq1 : (ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(5 / 12 : ℝ)) * Real.sqrt D_θ) ^ 2 =
      ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * D_θ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hDθ_nn]
    simp only [← Real.rpow_natCast, Nat.cast_ofNat]
    rw [← Real.rpow_mul hν.le, ← Real.rpow_mul hμ.le]; norm_num
  have hsq2 : (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) * Real.sqrt D_θ) ^ 2 =
      ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) * D_θ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hDθ_nn]
    simp only [← Real.rpow_natCast, Nat.cast_ofNat]
    rw [← Real.rpow_mul hν.le, ← Real.rpow_mul hμ.le,
      show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  rw [hsq1] at hy1; rw [hsq2] at hy2
  rw [hp1, omegaBuoyancyConst_def]
  have hcomb : (19 / 2 : ℝ) * Real.sqrt D_ω * (ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(5 / 12 : ℝ)) *
        Real.sqrt D_θ) +
      300 * Real.sqrt D_ω * (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) * Real.sqrt D_θ) ≤
      (1 / 8 : ℝ) * D_ω + 360000 * (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) +
        ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * D_θ := by
    have hnn_t1 : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) * D_θ := by positivity
    nlinarith
  linarith [hp2, hcomb]

/-! ### 3. Streamfunction Advection Estimate (`J₁₂`, `\eqref{j12}`) -/

private theorem yInnerRe_J12_k0_eq_zero {D : VerticalDomain} {ω₀ : ℝ → ℝ}
    {φk ωk : ℤ → ℝ → ℂ} (hωk0 : ωk 0 = fun y ↦ (ω₀ y : ℂ)) (k : ℤ) :
    yInnerRe D (φk k) (modeAdvectTerm φk ωk k 0) = 0 := by
  rw [show modeAdvectTerm φk ωk k 0 = fun y ↦
      Complex.I * (((k : ℝ) * dyFun ω₀ y : ℝ) : ℂ) * φk k y from funext fun y ↦ by
    rw [modeAdvectTerm_k0_eq hωk0 k y]; push_cast; ring,
    yInnerRe_mul_I_self]

private theorem abs_yInnerRe_J12_kk_le {D : VerticalDomain} {u₀₁ : ℝ → ℝ} {φk ωk : ℤ → ℝ → ℂ}
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ))
    (hu₀₁_top : MemLp (fun y : ℝ ↦ (u₀₁ y : ℂ)) ⊤ D.measure) (k : ℤ)
    (hφk : ModeProfileRegular D (φk k)) (hωk : ModeProfileRegular D (ωk k)) :
    |yInnerRe D (φk k) (modeAdvectTerm φk ωk k k)| ≤
      |(k : ℝ)| * yNorm D (φk k) * yNorm D (ωk k) * ySupNorm D u₀₁ := by
  rw [yInnerRe_congr_domainSet (fun _ _ ↦ rfl) fun y hy ↦ modeAdvectTerm_kk_eq hdy_φ0 k hy]
  have h1 := abs_yInnerRe_mul_right_le (hu₀₁_top.const_mul (Complex.I * (k : ℂ)))
    hφk.memLp_g hωk.memLp_g
  have heq : (fun y : ℝ ↦ (Complex.I * (k : ℂ) * (u₀₁ y : ℂ)) * ωk k y) =
      fun y : ℝ ↦ (u₀₁ y : ℂ) * (Complex.I * (k : ℂ) * ωk k y) := funext fun _ ↦ by ring
  rw [heq] at h1
  have hu : ySupNorm D (fun y : ℝ ↦ Complex.I * (k : ℂ) * (u₀₁ y : ℂ)) =
      |(k : ℝ)| * ySupNorm D u₀₁ := by
    rw [ySupNorm_const_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      ySupNorm_ofReal]
  rw [hu] at h1
  exact h1.trans_eq (by ring)

private theorem abs_yInnerRe_J12_nz_le {D : VerticalDomain} {φk ωk : ℤ → ℝ → ℂ} {k l : ℤ}
    (hφ_kl : ModeProfileRegular D (φk (k - l))) (hωl : ModeProfileRegular D (ωk l))
    (hφk : ModeProfileRegular D (φk k)) :
    |yInnerRe D (φk k) (modeAdvectTerm φk ωk k l)| ≤
      |((k - l : ℤ) : ℝ)| * yNorm D (dyFun (φk k)) * yNorm D (ωk l) * ySupNorm D (φk (k - l)) +
        |(k : ℝ)| * yNorm D (φk k) * yNorm D (ωk l) * ySupNorm D (dyFun (φk (k - l))) := by
  have hdφ := memLp_top_dy_of_reg hφ_kl
  let c : ℂ := Complex.I * ((k - l : ℤ) : ℂ)
  have hT1 : MemLp (dyFun fun z ↦ (c * φk (k - l) z) * ωk l z) 2 D.measure := by
    rw [dyFun_mul_of_diff (fun z ↦ (hφ_kl.diff_g z).const_mul c) hωl.diff_g,
      dyFun_const_mul c hφ_kl.diff_g]
    exact (memLp_mul_top_left (hdφ.const_mul c) hωl.memLp_g).add
      (memLp_mul_top_left ((memLp_top_of_reg hφ_kl).const_mul c) hωl.memLp_dy)
  rw [show modeAdvectTerm φk ωk k l = fun z ↦
      dyFun (fun w ↦ (c * φk (k - l) w) * ωk l w) z -
        (Complex.I * (k : ℂ) * dyFun (φk (k - l)) z) * ωk l z from
      funext (modeAdvectTerm_eq_dyFun_sub hφ_kl.diff_g hωl.diff_g),
    yInnerRe_sub_right hφk.memLp_g hT1
      (memLp_mul_top_left (hdφ.const_mul (Complex.I * (k : ℂ))) hωl.memLp_g)]
  have hb1 := abs_yInnerRe_dyFun_mul_le (g := fun z ↦ c * φk (k - l) z) (h := ωk l)
    hφk.diff_g hφk.memLp_g hφk.memLp_dy
    (Differentiable.mul (fun z ↦ (hφ_kl.diff_g z).const_mul c) hωl.diff_g)
    ((memLp_top_of_reg hφ_kl).const_mul c) hωl.memLp_g hT1
    fun y hy ↦ Or.inl (hφk.bdry_zero y hy)
  have hb2 := abs_yInnerRe_mul_right_le
    (hdφ.const_mul (Complex.I * (k : ℂ))) hφk.memLp_g hωl.memLp_g
  rw [ySupNorm_const_mul] at hb1 hb2
  have hnc : ‖c‖ = |((k - l : ℤ) : ℝ)| := by
    dsimp only [c]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  have hnk : ‖Complex.I * (k : ℂ)‖ = |(k : ℝ)| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  rw [hnc] at hb1; rw [hnk] at hb2
  exact (abs_sub _ _).trans (add_le_add (hb1.trans_eq (by ring)) (hb2.trans_eq (by ring)))

private theorem omegaStreamAdvect_ptwise {D : VerticalDomain} {m ν : ℝ} (hm : 1 / 2 < m)
    (hν : 0 < ν) {φk ωk : ℤ → ℝ → ℂ} (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k)) {k l : {x : ℤ // x ≠ 0}} (hkl : k.1 ≠ l.1) :
    |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (200 * ν ^ (-(1 / 2 : ℝ))) *
        |yInnerRe D (φk k.1) (modeAdvectTerm φk ωk k.1 l.1)| ≤
      (200 * ν ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
          yNorm D (dyFun (φk k.1)) * yNorm D (ωk l.1) *
          (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
       200 * ν ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ m *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) * yNorm D (ωk l.1) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) * yNorm D (dyFun (φk k.1)) *
          ySupNorm D (φk (k.1 - l.1)))) +
      (200 * ν ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 5 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
          yNorm D (φk k.1) * yNorm D (ωk l.1) *
          (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (dyFun (φk (k.1 - l.1))))) +
       200 * ν ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (m + 3 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (ωk l.1) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (φk k.1) *
          ySupNorm D (dyFun (φk (k.1 - l.1))))) := by
  simp only [hkl, ite_false]
  have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
  have hkl0 : k.1 - l.1 ≠ 0 := sub_ne_zero.mpr hkl
  have hkl_pos : 0 < |((k.1 - l.1 : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hkl0)
  have h_abs := abs_yInnerRe_J12_nz_le (hφ_kl := hreg_φ (k.1 - l.1) hkl0)
    (hωl := hreg_ω l.1 l.2) (hφk := hreg_φ k.1 k.2)
  let nn1 : ℝ := yNorm D (dyFun (φk k.1)) * yNorm D (ωk l.1) * ySupNorm D (φk (k.1 - l.1))
  have hnn1 : 0 ≤ nn1 :=
    mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
  have hnn2 : 0 ≤ yNorm D (φk k.1) * yNorm D (ωk l.1) * ySupNorm D (dyFun (φk (k.1 - l.1))) :=
    mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
  have hT1 : |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| *
        yNorm D (dyFun (φk k.1)) * yNorm D (ωk l.1) * ySupNorm D (φk (k.1 - l.1))) ≤
      (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
        |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * yNorm D (dyFun (φk k.1)) * yNorm D (ωk l.1) *
        (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
      (3 : ℝ) ^ m * (|(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) * yNorm D (ωk l.1) *
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) * yNorm D (dyFun (φk k.1)) *
        ySupNorm D (φk (k.1 - l.1))) := by
    refine le_add_of_inFreq k.2 l.2 hkl
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (fun h ↦ by
        have hs := h.rpow_split_le (p₁ := m + 1 / 4) (p₂ := m + 1 / 4) (by linarith)
        rw [show (m + 1 / 4 : ℝ) + (m + 1 / 4) = 2 * m + 1 / 2 by ring] at hs
        calc _ = |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| * nn1) := by
              dsimp [nn1]; ring
          _ ≤ ((3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
                |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ))) * (|((k.1 - l.1 : ℤ) : ℝ)| * nn1) :=
              mul_le_mul_of_nonneg_right hs (mul_nonneg hkl_pos.le hnn1)
          _ = _ := by dsimp [nn1]; ring)
      (fun h ↦ by
        have hs := h.rpow_split_le (p₁ := m + 1 / 2) (p₂ := m) (by linarith)
        rw [show (m + 1 / 2 : ℝ) + m = 2 * m + 1 / 2 by ring] at hs
        have hkl1 : |((k.1 - l.1 : ℤ) : ℝ)| ^ m * |((k.1 - l.1 : ℤ) : ℝ)| =
            |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one |((k.1 - l.1 : ℤ) : ℝ)|]
          rw [← Real.rpow_add hkl_pos]
        calc _ = |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| * nn1) := by
              dsimp [nn1]; ring
          _ ≤ ((3 : ℝ) ^ m * (|(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) *
                |((k.1 - l.1 : ℤ) : ℝ)| ^ m)) * (|((k.1 - l.1 : ℤ) : ℝ)| * nn1) :=
              mul_le_mul_of_nonneg_right hs (mul_nonneg hkl_pos.le hnn1)
          _ = _ := by dsimp [nn1]; rw [← hkl1]; ring)
  have hT2 : |(k.1 : ℝ)| ^ (2 * m + 3 / 2) * (yNorm D (φk k.1) * yNorm D (ωk l.1) *
        ySupNorm D (dyFun (φk (k.1 - l.1)))) ≤
      (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 5 / 4 : ℝ) *
        |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * yNorm D (φk k.1) * yNorm D (ωk l.1) *
        (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (dyFun (φk (k.1 - l.1))))) +
      (3 : ℝ) ^ (m + 3 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (ωk l.1) *
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (φk k.1) *
        ySupNorm D (dyFun (φk (k.1 - l.1)))) := by
    refine le_add_of_inFreq k.2 l.2 hkl
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (fun h ↦ by
        have hs := h.rpow_split_le (p₁ := m + 5 / 4) (p₂ := m + 1 / 4) (by linarith)
        rw [show (m + 5 / 4 : ℝ) + (m + 1 / 4) = 2 * m + 3 / 2 by ring] at hs
        have hkl34 : (1 : ℝ) ≤ |((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast Int.one_le_abs hkl0) (by norm_num)
        have h1 : |(k.1 : ℝ)| ^ (2 * m + 3 / 2) ≤
            (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 5 / 4 : ℝ) *
              |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ)) * |((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) :=
          hs.trans (le_mul_of_one_le_right (by positivity) hkl34)
        exact (mul_le_mul_of_nonneg_right h1 hnn2).trans_eq (by ring))
      (fun h ↦ by
        have hs := h.rpow_split_le (p₁ := m + 3 / 4) (p₂ := m + 3 / 4) (by linarith)
        rw [show (m + 3 / 4 : ℝ) + (m + 3 / 4) = 2 * m + 3 / 2 by ring] at hs
        exact (mul_le_mul_of_nonneg_right hs hnn2).trans_eq (by ring))
  have hk_mul : |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * |(k.1 : ℝ)| = |(k.1 : ℝ)| ^ (2 * m + 3 / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one |(k.1 : ℝ)|]
    rw [← Real.rpow_add hk0]; congr 1; ring
  have hcomb : |(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
        |yInnerRe D (φk k.1) (modeAdvectTerm φk ωk k.1 l.1)| ≤
      |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| *
          yNorm D (dyFun (φk k.1)) * yNorm D (ωk l.1) * ySupNorm D (φk (k.1 - l.1))) +
        |(k.1 : ℝ)| ^ (2 * m + 3 / 2) * (yNorm D (φk k.1) * yNorm D (ωk l.1) *
          ySupNorm D (dyFun (φk (k.1 - l.1)))) := by
    calc _ ≤ |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| *
            yNorm D (dyFun (φk k.1)) * yNorm D (ωk l.1) * ySupNorm D (φk (k.1 - l.1)) +
            |(k.1 : ℝ)| * yNorm D (φk k.1) * yNorm D (ωk l.1) *
              ySupNorm D (dyFun (φk (k.1 - l.1)))) :=
          mul_le_mul_of_nonneg_left h_abs (Real.rpow_nonneg hk0.le _)
      _ = |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| *
            yNorm D (dyFun (φk k.1)) * yNorm D (ωk l.1) * ySupNorm D (φk (k.1 - l.1))) +
          (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) * |(k.1 : ℝ)|) * (yNorm D (φk k.1) *
            yNorm D (ωk l.1) * ySupNorm D (dyFun (φk (k.1 - l.1)))) := by ring
      _ = _ := by rw [hk_mul]
  have hc_nn : 0 ≤ 200 * ν ^ (-(1 / 2 : ℝ)) := by positivity
  calc |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (200 * ν ^ (-(1 / 2 : ℝ))) *
        |yInnerRe D (φk k.1) (modeAdvectTerm φk ωk k.1 l.1)|
      = (200 * ν ^ (-(1 / 2 : ℝ))) * (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
          |yInnerRe D (φk k.1) (modeAdvectTerm φk ωk k.1 l.1)|) := by ring
    _ ≤ (200 * ν ^ (-(1 / 2 : ℝ))) * (_ + _) :=
        mul_le_mul_of_nonneg_left (hcomb.trans (add_le_add hT1 hT2)) hc_nn
    _ = _ := by ring

/-- Explicit `m`-dependent constant in `omegaStreamAdvect_bound` (`\eqref{j12}`). -/
noncomputable def omegaStreamAdvectConst (m : ℝ) : ℝ :=
  200 * (1 + ((3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) + (3 : ℝ) ^ m * Real.sqrt 2 +
    (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * Real.sqrt 2 +
    (3 : ℝ) ^ (m + 3 / 4 : ℝ) * Real.sqrt 2) * pSeriesConst m)

theorem omegaStreamAdvectConst_def (m : ℝ) :
    omegaStreamAdvectConst m =
      200 * (1 + ((3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) + (3 : ℝ) ^ m * Real.sqrt 2 +
        (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * Real.sqrt 2 +
        (3 : ℝ) ^ (m + 3 / 4 : ℝ) * Real.sqrt 2) * pSeriesConst m) := by rfl

theorem omegaStreamAdvectConst_pos (m : ℝ) : 0 < omegaStreamAdvectConst m := by
  rw [omegaStreamAdvectConst_def]; have := pSeriesConst_nonneg m; positivity

/-- Streamfunction convective estimate `J₁₂` (`\eqref{j12}`) for `modeOmegaStreamAdvectTerm`. -/
theorem omegaStreamAdvect_bound {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (ht : 0 ≤ t)
    {u₀₁ : ℝ → ℝ} {ω₀ : ℝ → ℝ} {ωk φk : ℤ → ℝ → ℂ}
    (hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k))
    (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hlap : ∀ k ≠ 0, ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ))
    (hu₀₁_top : MemLp (fun y : ℝ ↦ (u₀₁ y : ℂ)) ⊤ D.measure)
    (hωk0 : ωk 0 = fun y ↦ (ω₀ y : ℂ))
    (hadv : ∀ k ≠ 0, ∀ ψ : ℝ → ℂ, MemLp ψ 2 D.measure →
      Summable (fun l : ℤ ↦ |yInnerRe D ψ (modeAdvectTerm φk ωk k l)|) ∧
      yInnerRe D ψ (modeAdvect φk ωk k) = ∑' l : ℤ, yInnerRe D ψ (modeAdvectTerm φk ωk k l))
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) *
        |modeOmegaStreamAdvectTerm D ν k.1 (φk k.1) (modeAdvect φk ωk k.1)|) ∧
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) *
        |modeOmegaStreamAdvectTerm D ν k.1 (φk k.1) (modeAdvect φk ωk k.1)| ≤
      omegaStreamAdvectConst m *
        (ν ^ (-(3 / 4 : ℝ)) * ySupNorm D u₀₁ * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk +
          ν ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) *
            nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) := by
  let E_ω := nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk
  let D_ω := nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk
  have hDω_nn : 0 ≤ D_ω := nonzeroOmegaDissipation_nonneg hν.le ωk φk
  have hsum_Eω := summable_modeOmegaEnergy_of_modeDissipation (m := m) hν hμ hreg_ω hsum_Dω
  have hS2 := stream_l2_bounds (δ₀ := δ₀) (t := t) (E_ω := E_ω) (D_ω := D_ω)
    hν hμ hreg_ω hreg_φ hlap hsum_Dω le_rfl le_rfl
  have hS1 := stream_l1_bounds (δ₀ := δ₀) (t := t) (E_ω := E_ω) (D_ω := D_ω)
    hm hν hμ hreg_ω hreg_φ hlap hsum_Dω le_rfl le_rfl
  obtain ⟨_, _, hφ_e12, hφ_e52, hφ_e32⟩ :=
    exp_tsum_stream_le_nonzeroOmegaEnergy (μ := μ) (δ₀ := δ₀) (t := t) hν hreg_ω hsum_Eω
  obtain ⟨_, hφ_d1, hφ_d3⟩ :=
    exp_tsum_stream_le_nonzeroOmegaDissipation (μ := μ) (δ₀ := δ₀) (t := t) hν.le hsum_Dω
  obtain ⟨hω_e0, _⟩ :=
    exp_tsum_l1_omega_energy_bounds (μ := μ) (δ₀ := δ₀) (t := t) hm hν hreg_ω hsum_Eω
  obtain ⟨hω_d0, _, _, _, _, _, _, _⟩ :=
    exp_tsum_l1_omega_dissipation_bounds (μ := μ) (δ₀ := δ₀) (t := t) hm hν hsum_Dω
  obtain ⟨hω_20, hω_212, _, _, _⟩ :=
    exp_tsum_omega_le_nonzeroOmegaDissipation (μ := μ) (δ₀ := δ₀) (t := t) hν hsum_Dω
  have hb_diag : ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
      (200 * ν ^ (-(1 / 2 : ℝ))) * |yInnerRe D (φk k.1) (modeAdvectTerm φk ωk k.1 k.1)|)
      (200 * (ν ^ (-(3 / 4 : ℝ)) * ySupNorm D u₀₁ * D_ω)) := by
    have hcs := cs_exp_rpow (r₁ := 2 * m + 3) (r₂ := 2 * m) (p₁ := m + 3 / 2) (p₂ := m)
      (p := 2 * m + 3 / 2) (by ring) rfl (by ring) (fun k ↦ yNorm_nonneg D (φk k))
      (fun k ↦ yNorm_nonneg D (ωk k)) (expModeBound_sq_yNorm hφ_d3)
      (expModeBound_sq_yNorm hω_20)
    refine expNZBound_mono (fun k ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun k ↦ ?_) ?_
      (expNZBound_const_mul (c := 200 * ν ^ (-(1 / 2 : ℝ)) * ySupNorm D u₀₁)
        (mul_nonneg (by positivity) (ySupNorm_nonneg D u₀₁)) hcs)
    · have h0 := abs_yInnerRe_J12_kk_le hdy_φ0 hu₀₁_top k.1
        (hreg_φ k.1 k.2) (hreg_ω k.1 k.2)
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hr : |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * |(k.1 : ℝ)| = |(k.1 : ℝ)| ^ (2 * m + 3 / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one |(k.1 : ℝ)|]
        rw [← Real.rpow_add hk0]; congr 1; ring
      calc _ ≤ |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (200 * ν ^ (-(1 / 2 : ℝ))) *
            (|(k.1 : ℝ)| * yNorm D (φk k.1) * yNorm D (ωk k.1) * ySupNorm D u₀₁) := by gcongr
        _ = 200 * ν ^ (-(1 / 2 : ℝ)) * ySupNorm D u₀₁ *
              ((|(k.1 : ℝ)| ^ (2 * m + 1 / 2) * |(k.1 : ℝ)|) *
                (yNorm D (φk k.1) * yNorm D (ωk k.1))) := by ring
        _ = _ := by rw [hr]
    · rw [sqrt_rpow_mul hν.le]
      have hν34 : ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ) / 2) = ν ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hν]; congr 1; norm_num
      refine le_of_eq ?_
      change 200 * ν ^ (-(1 / 2 : ℝ)) * ySupNorm D u₀₁ *
          (Real.sqrt D_ω * (ν ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_ω)) = _
      calc 200 * ν ^ (-(1 / 2 : ℝ)) * ySupNorm D u₀₁ *
            (Real.sqrt D_ω * (ν ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_ω))
          = 200 * ((ν ^ (-(1 / 2 : ℝ)) * ν ^ (-(1 / 2 : ℝ) / 2)) * ySupNorm D u₀₁ *
              (Real.sqrt D_ω * Real.sqrt D_ω)) := by ring
        _ = _ := by rw [hν34, Real.mul_self_sqrt hDω_nn]
  have hb_zero : ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
      (200 * ν ^ (-(1 / 2 : ℝ))) * |yInnerRe D (φk k.1) (modeAdvectTerm φk ωk k.1 0)|) 0 := by
    have heq : (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
        (200 * ν ^ (-(1 / 2 : ℝ))) * |yInnerRe D (φk k.1) (modeAdvectTerm φk ωk k.1 0)|) =
        fun _ ↦ 0 := funext fun k ↦ by
      rw [yInnerRe_J12_k0_eq_zero hωk0 k.1, abs_zero, mul_zero]
    rw [heq]; exact expNZBound_zero ν μ δ₀ t
  have hy11 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ 200 * ν ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ))
    (p₁ := m + 1 / 4) (p₂ := m + 1 / 4) (by ring) (by ring) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ yNorm_nonneg _ _) (fun r ↦ mul_nonneg (abs_nonneg _) (ySupNorm_nonneg D (φk r)))
    (expModeBound_sq_yNorm hφ_e12) (expModeBound_sq_yNorm hω_212) hS1.1
  have hy12 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ 200 * ν ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ m)
    (p₁ := m + 1 / 2) (p₃ := m + 1) (by ring) (by ring) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ ySupNorm_nonneg _ _)
    (expModeBound_sq_yNorm hφ_d1) hω_e0 hS2.1
  have hy21 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ 200 * ν ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ))
    (p₁ := m + 5 / 4) (p₂ := m + 1 / 4) (by ring) (by ring) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ yNorm_nonneg _ _)
    (fun r ↦ mul_nonneg (by positivity) (ySupNorm_nonneg D (dyFun (φk r))))
    (expModeBound_sq_yNorm hφ_e52) (expModeBound_sq_yNorm hω_212) hS1.2.1
  have hy22 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ 200 * ν ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (m + 3 / 4 : ℝ))
    (p₁ := m + 3 / 4) (p₃ := m + 3 / 4) (by ring) (by ring) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ ySupNorm_nonneg _ _)
    (expModeBound_sq_yNorm hφ_e32) hω_d0 hS2.2.1
  have hy_all := expNZBound_tsum_add (expNZBound_tsum_add hy11 hy12) (expNZBound_tsum_add hy21 hy22)
  have hmain := expNZBound_of_intSeries (p := 2 * m + 1 / 2)
    (T_abs := fun k ↦ |(k : ℝ)| ^ (2 * m) *
      |modeOmegaStreamAdvectTerm D ν k (φk k) (modeAdvect φk ωk k)|)
    (c := fun _ ↦ 200 * ν ^ (-(1 / 2 : ℝ))) (fun _ _ ↦ by positivity)
    (fun k ↦ by
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      rw [modeOmegaStreamAdvectTerm_def, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 200),
        abs_of_pos (Real.rpow_pos_of_pos hν _), abs_of_pos (Real.rpow_pos_of_pos hk0 _),
        (hadv k.1 k.2 (φk k.1) (hreg_φ k.1 k.2).memLp_g).2]
      calc |(k.1 : ℝ)| ^ (2 * m) * (200 * ν ^ (-(1 / 2 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) *
              |∑' l : ℤ, yInnerRe D (φk k.1) (modeAdvectTerm φk ωk k.1 l)|)
          = (|(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ)) *
              (200 * ν ^ (-(1 / 2 : ℝ)) *
                |∑' l : ℤ, yInnerRe D (φk k.1) (modeAdvectTerm φk ωk k.1 l)|) := by ring
        _ = _ := by rw [← Real.rpow_add hk0])
    (fun k hk ↦ (hadv k hk (φk k) (hreg_φ k hk).memLp_g).1)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun k l hkl ↦ omegaStreamAdvect_ptwise hm hν hreg_φ hreg_ω hkl)
    (fun _ ↦ by simp) hy_all.1 hb_diag hb_zero hy_all.2
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  rw [add_zero]
  simp only [sqrt_rpow_mul hν.le, sqrt_const_rpow_mul zero_le_two hν.le]
  rw [show nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk = E_ω from rfl,
    show nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk = D_ω from rfl]
  have hν_12_34 : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num)
  have hν_m12 : ν ^ (-(1 / 2 : ℝ)) * (ν ^ ((1 / 2 : ℝ) / 2) * ν ^ (-(1 / 2 : ℝ) / 2)) =
      ν ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hν, ← Real.rpow_add hν]; congr 1; norm_num
  have hν_m34a : ν ^ (-(1 / 2 : ℝ)) * (ν ^ ((1 / 2 : ℝ) / 2) * ν ^ (-(1 / 2 : ℝ) / 2) *
      ν ^ (-(1 / 4 : ℝ))) = ν ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hν, ← Real.rpow_add hν, ← Real.rpow_add hν]; congr 1; norm_num
  have hν_m34b : ν ^ (-(1 / 2 : ℝ)) * (ν ^ ((1 / 2 : ℝ) / 2) * ν ^ (-(1 / 4 : ℝ)) *
      ν ^ (-(1 / 2 : ℝ) / 2)) = ν ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hν, ← Real.rpow_add hν, ← Real.rpow_add hν]; congr 1; norm_num
  have hp := pSeriesConst_nonneg m
  have hrtE : 0 ≤ Real.sqrt E_ω * D_ω := mul_nonneg (Real.sqrt_nonneg _) hDω_nn
  have h11 : 200 * ν ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) *
        (pSeriesConst m * Real.sqrt D_ω * (ν ^ ((1 / 2 : ℝ) / 2) * Real.sqrt E_ω) *
          (ν ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_ω)) ≤
      200 * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m *
        (ν ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_ω) := by
    calc _ = 200 * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m *
          ((ν ^ (-(1 / 2 : ℝ)) * (ν ^ ((1 / 2 : ℝ) / 2) * ν ^ (-(1 / 2 : ℝ) / 2))) *
            (Real.sqrt E_ω * (Real.sqrt D_ω * Real.sqrt D_ω))) := by ring
      _ = 200 * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m *
          (ν ^ (-(1 / 2 : ℝ)) * (Real.sqrt E_ω * D_ω)) := by
          rw [hν_m12, Real.mul_self_sqrt hDω_nn]
      _ ≤ 200 * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m *
            (ν ^ (-(3 / 4 : ℝ)) * (Real.sqrt E_ω * D_ω)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν_12_34 hrtE)
            (mul_nonneg (by positivity) hp)
      _ = _ := by ring
  have h12 : 200 * ν ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ m *
        (pSeriesConst m * Real.sqrt 2 * Real.sqrt E_ω * Real.sqrt D_ω * Real.sqrt D_ω) ≤
      200 * (3 : ℝ) ^ m * Real.sqrt 2 * pSeriesConst m *
        (ν ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_ω) := by
    calc _ = 200 * (3 : ℝ) ^ m * Real.sqrt 2 * pSeriesConst m *
          (ν ^ (-(1 / 2 : ℝ)) * (Real.sqrt E_ω * (Real.sqrt D_ω * Real.sqrt D_ω))) := by ring
      _ = 200 * (3 : ℝ) ^ m * Real.sqrt 2 * pSeriesConst m *
          (ν ^ (-(1 / 2 : ℝ)) * (Real.sqrt E_ω * D_ω)) := by rw [Real.mul_self_sqrt hDω_nn]
      _ ≤ 200 * (3 : ℝ) ^ m * Real.sqrt 2 * pSeriesConst m *
            (ν ^ (-(3 / 4 : ℝ)) * (Real.sqrt E_ω * D_ω)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν_12_34 hrtE)
            (mul_nonneg (by positivity) hp)
      _ = _ := by ring
  have h21 : 200 * ν ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) *
        (pSeriesConst m * Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω *
          (ν ^ ((1 / 2 : ℝ) / 2) * Real.sqrt E_ω) * (ν ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_ω)) =
      200 * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * Real.sqrt 2 * pSeriesConst m *
        (ν ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_ω) := by
    calc _ = 200 * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * Real.sqrt 2 * pSeriesConst m *
          ((ν ^ (-(1 / 2 : ℝ)) * (ν ^ ((1 / 2 : ℝ) / 2) * ν ^ (-(1 / 2 : ℝ) / 2) *
            ν ^ (-(1 / 4 : ℝ)))) * Real.sqrt E_ω * (Real.sqrt D_ω * Real.sqrt D_ω)) := by ring
      _ = _ := by rw [hν_m34a, Real.mul_self_sqrt hDω_nn]
  have h22 : 200 * ν ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (m + 3 / 4 : ℝ) *
        (pSeriesConst m * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω *
          (ν ^ ((1 / 2 : ℝ) / 2) * Real.sqrt E_ω) * (Real.sqrt 2 * ν ^ (-(1 / 2 : ℝ) / 2) *
          Real.sqrt D_ω)) =
      200 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) * Real.sqrt 2 * pSeriesConst m *
        (ν ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_ω) := by
    calc _ = 200 * (3 : ℝ) ^ (m + 3 / 4 : ℝ) * Real.sqrt 2 * pSeriesConst m *
          ((ν ^ (-(1 / 2 : ℝ)) * (ν ^ ((1 / 2 : ℝ) / 2) * ν ^ (-(1 / 4 : ℝ)) *
            ν ^ (-(1 / 2 : ℝ) / 2))) * Real.sqrt E_ω * (Real.sqrt D_ω * Real.sqrt D_ω)) := by ring
      _ = _ := by rw [hν_m34b, Real.mul_self_sqrt hDω_nn]
  have hX1 : 0 ≤ ν ^ (-(3 / 4 : ℝ)) * ySupNorm D u₀₁ * D_ω :=
    mul_nonneg (mul_nonneg (by positivity) (ySupNorm_nonneg D u₀₁)) hDω_nn
  have hX2 : 0 ≤ ν ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_ω := by positivity
  let Cnz : ℝ := 200 * ((3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) + (3 : ℝ) ^ m * Real.sqrt 2 +
    (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * Real.sqrt 2 +
    (3 : ℝ) ^ (m + 3 / 4 : ℝ) * Real.sqrt 2) * pSeriesConst m
  have hCnz : 0 ≤ Cnz := mul_nonneg (by positivity) hp
  rw [omegaStreamAdvectConst_def]
  calc 200 * (ν ^ (-(3 / 4 : ℝ)) * ySupNorm D u₀₁ * D_ω) + ((_ + _) + (_ + _))
      ≤ 200 * (ν ^ (-(3 / 4 : ℝ)) * ySupNorm D u₀₁ * D_ω) +
          Cnz * (ν ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_ω) := by
        have hs : (_ + _) + (_ + _) ≤ Cnz * (ν ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_ω) :=
          (add_le_add (add_le_add h11 h12) (add_le_add h21.le h22.le)).trans_eq
            (by dsimp [Cnz]; ring)
        exact add_le_add le_rfl hs
    _ ≤ (200 + Cnz) * (ν ^ (-(3 / 4 : ℝ)) * ySupNorm D u₀₁ * D_ω) +
          (200 + Cnz) * (ν ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_ω) := by
        linarith [mul_nonneg hCnz hX1, mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) hX2]
    _ = _ := by dsimp [Cnz]; ring

end Papers.arxiv_2610_07598
