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

public import Papers.arxiv_2610_07598.NonzeroThetaTerm3
public import Papers.arxiv_2610_07598.NonzeroThetaTerm4
public import Papers.arxiv_2610_07598.ZeroMode

/-!
# Generic Fifth Advective Estimate (`I₅` / `J₁₁`) & Nonzero-Mode Temperature Balance `\eqref{2.17}`

Generic parametric estimate `advect_term5_bound` (`I₅` / `J₁₁`) for `modeAdvectInnerTerm5` and the
nonzero-mode temperature energy inequality `nonzeroThetaEnergy_2_17` (`\eqref{2.17}`) for Nangao
Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), Section 4, under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 2 (`\eqref{2.17}`) and Section 4
(`\eqref{I5}`–`\eqref{i5}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

/-! ### 1. Inner-Product Bounds for `I₅` / `J₁₁` -/

theorem yInnerRe_I5_kk_eq_zero {D : VerticalDomain} {u₀₁ : ℝ → ℝ} {φk fk : ℤ → ℝ → ℂ}
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ)) (k : ℤ) :
    yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y) (modeAdvectTerm φk fk k k) = 0 := by
  rw [yInnerRe_congr_domainSet (fun _ _ ↦ rfl) fun y hy ↦ modeAdvectTerm_kk_eq hdy_φ0 k hy,
    show (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y) = fun y : ℝ ↦ (y : ℂ) * ((y : ℂ) * fk k y) from
      funext fun _ ↦ by ring,
    yInnerRe_y_mul_left, yInnerRe_y_mul_left,
    show (fun y : ℝ ↦ (y : ℂ) * ((y : ℂ) * ((u₀₁ y : ℂ) * (Complex.I * (k : ℂ) * fk k y)))) =
      fun y : ℝ ↦ Complex.I * (((k : ℝ) * y ^ 2 * u₀₁ y : ℝ) : ℂ) * fk k y from
      funext fun _ ↦ by push_cast; ring,
    yInnerRe_mul_I_self]

theorem abs_yInnerRe_I5_k0_le {D : VerticalDomain} {f₀ : ℝ → ℝ} {φk fk : ℤ → ℝ → ℂ}
    (hfk0 : fk 0 = fun y ↦ (f₀ y : ℂ)) (k : ℤ) (hfk : ModeProfileRegular D (fk k))
    (hφ : ModeProfileRegular D (φk k)) (hreg_f0 : ZeroModeRegular D f₀) :
    |yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y) (modeAdvectTerm φk fk k 0)| ≤
      |(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k y) * ySupNorm D (φk k) *
        yNorm D (fun y : ℝ ↦ y * dyFun f₀ y) := by
  rw [show modeAdvectTerm φk fk k 0 = fun y ↦
      (Complex.I * (k : ℂ) * φk k y) * ((dyFun f₀ y : ℝ) : ℂ) from
      funext (modeAdvectTerm_k0_eq hfk0 k),
    show (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y) = fun y : ℝ ↦ (y : ℂ) * ((y : ℂ) * fk k y) from
      funext fun _ ↦ by ring,
    yInnerRe_y_mul_left,
    show (fun y : ℝ ↦ (y : ℂ) * ((Complex.I * (k : ℂ) * φk k y) * ((dyFun f₀ y : ℝ) : ℂ))) =
      fun y ↦ (Complex.I * (k : ℂ) * φk k y) * ((y * dyFun f₀ y : ℝ) : ℂ) from
      funext fun _ ↦ by push_cast; ring]
  have hb := abs_yInnerRe_mul_right_le ((memLp_top_of_reg hφ).const_mul (Complex.I * (k : ℂ)))
    hfk.memLp_y_g (Complex.ofRealCLM.comp_memLp' hreg_f0.memLp_y_dy)
  rw [ySupNorm_const_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    show (⇑Complex.ofRealCLM ∘ fun y : ℝ ↦ y * dyFun f₀ y) =
      fun y : ℝ ↦ ((y * dyFun f₀ y : ℝ) : ℂ) from rfl, yNorm_ofReal] at hb
  exact hb.trans_eq (by ring)

theorem abs_yInnerRe_I5_nz_split_le {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ} {k l : ℤ}
    (hφ : ModeProfileRegular D (φk (k - l))) (hfl : ModeProfileRegular D (fk l))
    (hfk : ModeProfileRegular D (fk k)) :
    (|yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y) (modeAdvectTerm φk fk k l)| ≤
      |((k - l : ℤ) : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k y) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l) y) * ySupNorm D (φk (k - l)) +
      |(l : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k y) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l y) * ySupNorm D (dyFun (φk (k - l)))) ∧
    (MemLp (fun y : ℝ ↦ (y : ℂ) * dyFun (φk (k - l)) y) ⊤ D.measure →
      |yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y) (modeAdvectTerm φk fk k l)| ≤
        |((k - l : ℤ) : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k y) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l) y) * ySupNorm D (φk (k - l)) +
        |(l : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k y) * yNorm D (fk l) *
          ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk (k - l)) y)) := by
  have hφ_top := memLp_top_of_reg hφ
  have hdφ_top := memLp_top_dy_of_reg hφ
  have hT1 : MemLp (fun y : ℝ ↦
      (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y) 2 D.measure :=
    memLp_mul_top_left (hφ_top.const_mul _) hfl.memLp_dy
  have hT2 : MemLp (fun y : ℝ ↦
      dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y)) 2 D.measure :=
    memLp_mul_top_left hdφ_top (hfl.memLp_g.const_mul _)
  have hsub : yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y) (modeAdvectTerm φk fk k l) =
      yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y)
        (fun y ↦ (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y) -
      yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y)
        (fun y ↦ dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y)) := by
    rw [show modeAdvectTerm φk fk k l = fun y ↦
        (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y -
          dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y) from
        funext (modeAdvectTerm_eq_sub φk fk k l)]
    exact yInnerRe_sub_right hfk.memLp_y2_g hT1 hT2
  have hsh : (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y) =
      fun y : ℝ ↦ (y : ℂ) * ((y : ℂ) * fk k y) :=
    funext fun _ ↦ by ring
  have hb1 : |yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y)
      (fun y ↦ (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y)| ≤
      |((k - l : ℤ) : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k y) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l) y) * ySupNorm D (φk (k - l)) := by
    rw [hsh, yInnerRe_y_mul_left,
      show (fun y : ℝ ↦ (y : ℂ) * ((Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) *
          dyFun (fk l) y)) = fun y ↦ (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) *
          ((y : ℂ) * dyFun (fk l) y) from funext fun _ ↦ by ring]
    have hm := abs_yInnerRe_mul_right_le (hφ_top.const_mul (Complex.I * ((k - l : ℤ) : ℂ)))
      hfk.memLp_y_g hfl.memLp_y_dy
    rw [ySupNorm_const_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at hm
    exact hm.trans_eq (by ring)
  have hb2a : |yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y)
      (fun y ↦ dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y))| ≤
      |(l : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k y) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l y) * ySupNorm D (dyFun (φk (k - l))) := by
    rw [hsh, yInnerRe_y_mul_left,
      show (fun y : ℝ ↦ (y : ℂ) * (dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y))) =
        fun y ↦ dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * ((y : ℂ) * fk l y)) from
        funext fun _ ↦ by ring]
    have hm := abs_yInnerRe_mul_right_le hdφ_top hfk.memLp_y_g
      (hfl.memLp_y_g.const_mul (Complex.I * (l : ℂ)))
    rw [yNorm_I_mul_intCast] at hm
    exact hm.trans_eq (by ring)
  refine ⟨?_, fun hy_top ↦ ?_⟩
  · rw [hsub]; exact (abs_sub _ _).trans (add_le_add hb1 hb2a)
  · have hb2b : |yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * fk k y)
        (fun y ↦ dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y))| ≤
        |(l : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k y) * yNorm D (fk l) *
          ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk (k - l)) y) := by
      rw [hsh, yInnerRe_y_mul_left,
        show (fun y : ℝ ↦ (y : ℂ) * (dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y))) =
          fun y : ℝ ↦ ((y : ℂ) * dyFun (φk (k - l)) y) * (Complex.I * (l : ℂ) * fk l y) from
          funext fun _ ↦ by ring]
      have hm := abs_yInnerRe_mul_right_le hy_top hfk.memLp_y_g
        (hfl.memLp_g.const_mul (Complex.I * (l : ℂ)))
      rw [yNorm_I_mul_intCast] at hm
      exact hm.trans_eq (by ring)
    rw [hsub]; exact (abs_sub _ _).trans (add_le_add hb1 hb2b)

/-! ### 2. Generic Fifth Advective Estimate (`advect_term5_bound`, `I₅` / `J₁₁`) -/

/-- Explicit `m`-dependent constant in `advect_term5_bound`. -/
noncomputable def advTerm5Const (m : ℝ) : ℝ :=
  128 * (3 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m + 2

theorem advTerm5Const_def (m : ℝ) :
    advTerm5Const m = 128 * (3 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m + 2 := by rfl

theorem advTerm5Const_pos (m : ℝ) : 0 < advTerm5Const m := by
  rw [advTerm5Const_def]; have := pSeriesConst_nonneg m; positivity

private theorem advect_term5_ptwise {D : VerticalDomain} {m α : ℝ} (hm : 1 / 2 < m) (hα : 0 < α)
    {ωk φk fk : ℤ → ℝ → ℂ} (hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k))
    (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k)) (hreg_f : ∀ k ≠ 0, ModeProfileRegular D (fk k))
    (hlap : ∀ k ≠ 0, ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    {k l : {k : ℤ // k ≠ 0}} (hkl : k.1 ≠ l.1) :
    |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * α ^ (-(1 / 2 : ℝ)) *
        |yInnerRe D (fun y ↦ ((y : ℂ) ^ 2) * fk k.1 y) (modeAdvectTerm φk fk k.1 l.1)| ≤
      (α ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l.1) y) *
          (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
       α ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l.1) y) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * ySupNorm D (φk (k.1 - l.1)))) +
      (α ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ m *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) * |(l.1 : ℝ)| ^ (m + 1) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * yNorm D (fk l.1) *
          ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk (k.1 - l.1)) y)) +
       α ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) *
          (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l.1 y)) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * ySupNorm D (dyFun (φk (k.1 - l.1))))) := by
  simp only [hkl, ite_false]
  have hkl0 : k.1 - l.1 ≠ 0 := sub_ne_zero.mpr hkl
  have hl0 : 0 < |(l.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr l.2)
  have hkl_pos : 0 < |((k.1 - l.1 : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hkl0)
  have hsp := abs_yInnerRe_I5_nz_split_le (hreg_φ (k.1 - l.1) hkl0) (hreg_f l.1 l.2)
    (hreg_f k.1 k.2)
  have hT1 : |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l.1) y) * ySupNorm D (φk (k.1 - l.1))) ≤
      (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
        |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l.1) y) *
        (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
      (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l.1) y) *
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * ySupNorm D (φk (k.1 - l.1))) := by
    let nn1 : ℝ := yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) *
      yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l.1) y) * ySupNorm D (φk (k.1 - l.1))
    have hnn1 : 0 ≤ nn1 :=
      mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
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
          _ ≤ ((3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) *
                (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ))) *
                (|((k.1 - l.1 : ℤ) : ℝ)| * nn1) :=
              mul_le_mul_of_nonneg_right hs (mul_nonneg hkl_pos.le hnn1)
          _ = _ := by dsimp [nn1]; ring)
      (fun h ↦ by
        have hs := h.rpow_split_le (p₁ := m + 3 / 4) (p₂ := m - 1 / 4) (by linarith)
        rw [show (m + 3 / 4 : ℝ) + (m - 1 / 4) = 2 * m + 1 / 2 by ring] at hs
        have hklm : |((k.1 - l.1 : ℤ) : ℝ)| ^ (m - 1 / 4 : ℝ) * |((k.1 - l.1 : ℤ) : ℝ)| =
            |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one |((k.1 - l.1 : ℤ) : ℝ)|]
          rw [← Real.rpow_add hkl_pos]; congr 1; ring
        calc _ = |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| * nn1) := by
              dsimp [nn1]; ring
          _ ≤ ((3 : ℝ) ^ (m - 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) *
                |((k.1 - l.1 : ℤ) : ℝ)| ^ (m - 1 / 4 : ℝ))) *
                (|((k.1 - l.1 : ℤ) : ℝ)| * nn1) :=
              mul_le_mul_of_nonneg_right hs (mul_nonneg hkl_pos.le hnn1)
          _ = _ := by dsimp [nn1]; rw [← hklm]; ring)
  rcases inFreqA1_or_inFreqA2 k.2 l.2 hkl with hA1 | hA2
  · have hy_top := memLp_top_y_mul_dyFun_of_modeLap (hreg_φ (k.1 - l.1) hkl0)
      (hreg_ω (k.1 - l.1) hkl0).memLp_y_g (hlap (k.1 - l.1) hkl0)
    have h2 := hsp.2 hy_top
    have hs := hA1.rpow_split_le (p₁ := m + 1 / 2) (p₂ := m) (by linarith)
    rw [show m + 1 / 2 + m = 2 * m + 1 / 2 by ring] at hs
    have hl1 : |(l.1 : ℝ)| ^ m * |(l.1 : ℝ)| = |(l.1 : ℝ)| ^ (m + 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one |(l.1 : ℝ)|]
      rw [← Real.rpow_add hl0]
    let nn2a : ℝ := yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * yNorm D (fk l.1) *
      ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk (k.1 - l.1)) y)
    have hnn2a : 0 ≤ nn2a :=
      mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
    have hT2a : |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|(l.1 : ℝ)| *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * yNorm D (fk l.1) *
        ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk (k.1 - l.1)) y)) ≤
        (3 / 2 : ℝ) ^ m * (|(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) * |(l.1 : ℝ)| ^ (m + 1) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * yNorm D (fk l.1) *
          ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk (k.1 - l.1)) y)) := by
      calc _ = |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|(l.1 : ℝ)| * nn2a) := by dsimp [nn2a]; ring
        _ ≤ ((3 / 2 : ℝ) ^ m * (|(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) * |(l.1 : ℝ)| ^ m)) *
              (|(l.1 : ℝ)| * nn2a) := mul_le_mul_of_nonneg_right hs (mul_nonneg hl0.le hnn2a)
        _ = _ := by dsimp [nn2a]; rw [← hl1]; ring
    have hnn_b : 0 ≤ α ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
        (|(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) * (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l.1 y)) *
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * ySupNorm D (dyFun (φk (k.1 - l.1)))) := by
      repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _))
    have hcomb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
      (Real.rpow_nonneg (abs_nonneg (k.1 : ℝ)) (2 * m + 1 / 2 : ℝ)))
      (Real.rpow_nonneg hα.le (-(1 / 2 : ℝ)))
    have htot := mul_le_mul_of_nonneg_left (add_le_add hT1 hT2a)
      (Real.rpow_nonneg hα.le (-(1 / 2 : ℝ)))
    have hcomb' : α ^ (-(1 / 2 : ℝ)) * (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
          |yInnerRe D (fun y ↦ (y : ℂ) ^ 2 * fk k.1 y) (modeAdvectTerm φk fk k.1 l.1)|) ≤
        α ^ (-(1 / 2 : ℝ)) * (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| *
            yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) *
            yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l.1) y) * ySupNorm D (φk (k.1 - l.1))) +
          |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|(l.1 : ℝ)| *
            yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * yNorm D (fk l.1) *
            ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk (k.1 - l.1)) y))) :=
      hcomb.trans_eq (by ring)
    have hstep := (hcomb'.trans htot).trans (le_add_of_le_of_nonneg le_rfl hnn_b)
    calc |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * α ^ (-(1 / 2 : ℝ)) *
          |yInnerRe D (fun y ↦ (y : ℂ) ^ 2 * fk k.1 y) (modeAdvectTerm φk fk k.1 l.1)|
        = α ^ (-(1 / 2 : ℝ)) * (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
            |yInnerRe D (fun y ↦ (y : ℂ) ^ 2 * fk k.1 y) (modeAdvectTerm φk fk k.1 l.1)|) := by
          ring
      _ ≤ _ := hstep.trans_eq (by ring)
  · have h2 := hsp.1
    have hs := hA2.rpow_mul_l_le (p := m + 1 / 2) (q := m) (r := 3 / 4) (by linarith) (by norm_num)
    rw [show m + 1 / 2 + m = 2 * m + 1 / 2 by ring] at hs
    have hl1 : |(l.1 : ℝ)| = |(l.1 : ℝ)| ^ (3 / 4 : ℝ) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hl0]; norm_num
    let nn2b : ℝ := yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) *
      yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l.1 y) * ySupNorm D (dyFun (φk (k.1 - l.1)))
    have hnn2b : 0 ≤ nn2b :=
      mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
    have hT2b : |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|(l.1 : ℝ)| *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l.1 y) * ySupNorm D (dyFun (φk (k.1 - l.1)))) ≤
        (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) *
          (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l.1 y)) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * ySupNorm D (dyFun (φk (k.1 - l.1)))) := by
      calc _ = (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) * |(l.1 : ℝ)| ^ (3 / 4 : ℝ)) *
            (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * nn2b) := by
            refine Eq.symm ?_
            calc (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) * |(l.1 : ℝ)| ^ (3 / 4 : ℝ)) *
                  (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * nn2b)
                = |(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
                    (|(l.1 : ℝ)| ^ (3 / 4 : ℝ) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ)) * nn2b := by ring
              _ = |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * |(l.1 : ℝ)| * nn2b := by rw [← hl1]
              _ = _ := by dsimp [nn2b]; ring
        _ ≤ ((3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
              (|(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) * |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ))) *
              (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * nn2b) :=
            mul_le_mul_of_nonneg_right hs (mul_nonneg (Real.rpow_nonneg hl0.le _) hnn2b)
        _ = _ := by dsimp [nn2b]; ring
    have hnn_a : 0 ≤ α ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ m *
        (|(k.1 : ℝ)| ^ (m + 1 / 2 : ℝ) * |(l.1 : ℝ)| ^ (m + 1) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) * yNorm D (fk l.1) *
          ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk (k.1 - l.1)) y)) := by
      repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _))
    have hcomb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
      (Real.rpow_nonneg (abs_nonneg (k.1 : ℝ)) (2 * m + 1 / 2 : ℝ)))
      (Real.rpow_nonneg hα.le (-(1 / 2 : ℝ)))
    have htot := mul_le_mul_of_nonneg_left (add_le_add hT1 hT2b)
      (Real.rpow_nonneg hα.le (-(1 / 2 : ℝ)))
    have hcomb' : α ^ (-(1 / 2 : ℝ)) * (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
          |yInnerRe D (fun y ↦ (y : ℂ) ^ 2 * fk k.1 y) (modeAdvectTerm φk fk k.1 l.1)|) ≤
        α ^ (-(1 / 2 : ℝ)) * (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| *
            yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) *
            yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk l.1) y) * ySupNorm D (φk (k.1 - l.1))) +
          |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * (|(l.1 : ℝ)| *
            yNorm D (fun y : ℝ ↦ (y : ℂ) * fk k.1 y) *
            yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l.1 y) * ySupNorm D (dyFun (φk (k.1 - l.1))))) :=
      hcomb.trans_eq (by ring)
    have hstep := le_add_of_le_of_nonneg (hcomb'.trans htot) hnn_a
    calc |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * α ^ (-(1 / 2 : ℝ)) *
          |yInnerRe D (fun y ↦ (y : ℂ) ^ 2 * fk k.1 y) (modeAdvectTerm φk fk k.1 l.1)|
        = α ^ (-(1 / 2 : ℝ)) * (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
            |yInnerRe D (fun y ↦ (y : ℂ) ^ 2 * fk k.1 y) (modeAdvectTerm φk fk k.1 l.1)|) := by
          ring
      _ ≤ _ := hstep.trans_eq (by ring)

private theorem advect_term5_fold {ν m α E_ω D_ω E_f D_f E_f0 : ℝ}
    (hν : 0 < ν) (hm : 1 / 2 < m) (hα : 0 < α) (hDf_nn : 0 ≤ D_f) :
    2 * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω) +
      ((α ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) *
        (pSeriesConst m * Real.sqrt D_ω *
          Real.sqrt ((2 : ℝ) ^ 11 * α ^ (1 / 2 : ℝ) * E_f) *
          Real.sqrt (α ^ (-(1 / 2 : ℝ)) * D_f)) +
       α ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) *
        (pSeriesConst m * α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f *
          Real.sqrt (α ^ (-(1 / 2 : ℝ)) * D_f) *
          Real.sqrt ((1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) * E_ω))) +
      (α ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ m *
        (pSeriesConst m * 4 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ) * Real.sqrt E_ω *
          Real.sqrt D_f * Real.sqrt (α⁻¹ * D_f)) +
       α ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
        (pSeriesConst m * 32 * Real.sqrt 2 * α ^ (1 / 4 : ℝ) * Real.sqrt E_f *
          Real.sqrt D_f * Real.sqrt (2 * ν ^ (-(1 / 2 : ℝ)) * D_ω)))) ≤
      advTerm5Const m * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω +
        (α ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω +
        ν ^ (1 / 4 : ℝ) * α⁻¹ * Real.sqrt E_ω * D_f) := by
  rw [sqrt_const_rpow_mul (by norm_num) hα.le, sqrt_const_rpow_mul (by norm_num) hν.le,
    sqrt_const_rpow_mul (by norm_num) hν.le, sqrt_rpow_mul hα.le, sqrt_inv_mul hα,
    advTerm5Const_def]
  have h2048 : Real.sqrt ((2 : ℝ) ^ 11) = 32 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 11 = 32 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2rt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have h12_1 : Real.sqrt (1 / 2 : ℝ) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
  have h3a := rpow_three_half_le (by linarith : 0 ≤ m + 1 / 4) le_rfl
  have h3b := rpow_three_exp_le (by linarith : 0 ≤ m - 1 / 4) (by linarith : m - 1 / 4 ≤ m + 1 / 4)
  have h3c := rpow_three_half_le (by linarith : 0 ≤ m) (by linarith : m ≤ m + 1 / 4)
  have h3d := rpow_three_exp_le (by linarith : 0 ≤ m) (by linarith : m ≤ m + 1 / 4)
  rw [h2048]; norm_num only
  have hp := pSeriesConst_nonneg m
  set C := 128 * (3 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m
  have hC : 0 ≤ C := by positivity
  set X₁ := α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω
  set X₂ := α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω
  set X₃ := ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω
  set X₄ := ν ^ (1 / 4 : ℝ) * α⁻¹ * Real.sqrt E_ω * D_f
  have hX₁ : 0 ≤ X₁ := by positivity
  have hX₂ : 0 ≤ X₂ := by positivity
  have hX₃ : 0 ≤ X₃ := by positivity
  have hX₄ : 0 ≤ X₄ := mul_nonneg (by positivity) hDf_nn
  have h11 : α ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) *
      (pSeriesConst m * Real.sqrt D_ω *
        (32 * Real.sqrt 2 * α ^ (1 / 4 : ℝ) * Real.sqrt E_f) *
        (α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f)) ≤ C * X₂ := by
    calc _ = (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * (32 * Real.sqrt 2) * pSeriesConst m *
          ((α ^ (-(1 / 2 : ℝ)) * (α ^ (1 / 4 : ℝ) * α ^ (-(1 / 4 : ℝ)))) *
            Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω) := by ring
      _ = (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ) * (32 * Real.sqrt 2) * pSeriesConst m * X₂ := by
          rw [rpow_mul_inv_split hα (1 / 4 : ℝ), mul_one]
      _ ≤ (3 : ℝ) ^ (m + 1 / 4 : ℝ) * 128 * pSeriesConst m * X₂ := by
          have h32 : 32 * Real.sqrt 2 ≤ 128 := by
            have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            linarith
          have := mul_le_mul h3a h32 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hp) hX₂
      _ = C * X₂ := by dsimp [C]; ring
  have h12 : α ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) *
      (pSeriesConst m * α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f *
        (α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f) *
        (Real.sqrt (1 / 2 : ℝ) * ν ^ (1 / 4 : ℝ) * Real.sqrt E_ω)) ≤
      (64 * (3 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m) * X₄ := by
    have hαi : α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) = α⁻¹ := by
      rw [← Real.rpow_add hα, ← Real.rpow_add hα, show -(1 / 2 : ℝ) + -(1 / 4 : ℝ) + -(1 / 4 : ℝ) =
        -1 by norm_num, Real.rpow_neg_one]
    calc _ = (3 : ℝ) ^ (m - 1 / 4 : ℝ) * Real.sqrt (1 / 2 : ℝ) * pSeriesConst m *
          (ν ^ (1 / 4 : ℝ) * (α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
            Real.sqrt E_ω * (Real.sqrt D_f * Real.sqrt D_f)) := by ring
      _ = (3 : ℝ) ^ (m - 1 / 4 : ℝ) * Real.sqrt (1 / 2 : ℝ) * pSeriesConst m * X₄ := by
          rw [hαi, Real.mul_self_sqrt hDf_nn]
      _ ≤ (3 : ℝ) ^ (m + 1 / 4 : ℝ) * 64 * pSeriesConst m * X₄ := by
          have h64 : Real.sqrt (1 / 2 : ℝ) ≤ 64 := h12_1.trans (by norm_num)
          have := mul_le_mul h3b h64 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hp) hX₄
      _ = _ := by ring
  have h21 : α ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ m *
      (pSeriesConst m * 4 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ) * Real.sqrt E_ω * Real.sqrt D_f *
        (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f)) ≤
      (64 * (3 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m) * X₄ := by
    have hαi : α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) = α⁻¹ := by
      rw [← Real.rpow_add hα, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    calc _ = (3 / 2 : ℝ) ^ m * (4 * Real.sqrt 2) * pSeriesConst m *
          (ν ^ (1 / 4 : ℝ) * (α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ))) * Real.sqrt E_ω *
            (Real.sqrt D_f * Real.sqrt D_f)) := by ring
      _ = (3 / 2 : ℝ) ^ m * (4 * Real.sqrt 2) * pSeriesConst m * X₄ := by
          rw [hαi, Real.mul_self_sqrt hDf_nn]
      _ ≤ (3 : ℝ) ^ (m + 1 / 4 : ℝ) * 64 * pSeriesConst m * X₄ := by
          have h64 : 4 * Real.sqrt 2 ≤ 64 := by
            have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            linarith
          have := mul_le_mul h3c h64 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hp) hX₄
      _ = _ := by ring
  have h22 : α ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
      (pSeriesConst m * 32 * Real.sqrt 2 * α ^ (1 / 4 : ℝ) * Real.sqrt E_f * Real.sqrt D_f *
        (Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω)) ≤ C * X₃ := by
    have hαq : α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 4 : ℝ) = α ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hα]; norm_num
    calc _ = (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * (32 * (Real.sqrt 2 * Real.sqrt 2)) *
          pSeriesConst m * (ν ^ (-(1 / 4 : ℝ)) * (α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 4 : ℝ)) *
            Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω) := by ring
      _ = (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * 64 * pSeriesConst m * X₃ := by
          dsimp [X₃]; rw [h2rt, hαq]; ring
      _ ≤ (3 : ℝ) ^ (m + 1 / 4 : ℝ) * 2 * 64 * pSeriesConst m * X₃ := by
          have := mul_le_mul h3d two_rpow_three_quarters_le (by positivity) (by positivity)
          have h2 : (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * 64 ≤
              (3 : ℝ) ^ (m + 1 / 4 : ℝ) * 2 * 64 := by
            exact (mul_le_mul_of_nonneg_right this (by norm_num)).trans_eq (by ring)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hp) hX₃
      _ = C * X₃ := by dsimp [C]; ring
  have hX1 : 2 * X₁ ≤ (C + 2) * X₁ := mul_le_mul_of_nonneg_right (by linarith) hX₁
  have hX2 : C * X₂ ≤ (C + 2) * X₂ := mul_le_mul_of_nonneg_right (by linarith) hX₂
  have hX3 : C * X₃ ≤ (C + 2) * X₃ := mul_le_mul_of_nonneg_right (by linarith) hX₃
  have hX4 : (64 * (3 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m +
      64 * (3 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m) * X₄ ≤ (C + 2) * X₄ := by
    refine mul_le_mul_of_nonneg_right ?_ hX₄
    dsimp [C]; linarith
  calc 2 * X₁ + ((_ + _) + (_ + _))
      ≤ 2 * X₁ + ((C * X₂ + (64 * (3 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m) * X₄) +
          ((64 * (3 : ℝ) ^ (m + 1 / 4 : ℝ) * pSeriesConst m) * X₄ + C * X₃)) := by
        linarith [h11, h12, h21, h22]
    _ ≤ (C + 2) * X₁ + ((C + 2) * X₂ + (C + 2) * X₃) + (C + 2) * X₄ := by
        linarith [hX1, hX2, hX3, hX4]
    _ = _ := by dsimp [C, X₁, X₂, X₃, X₄]; ring

/-- Generic estimate for `I₅` / `J₁₁`: `∑ |k|^{2m} |modeAdvectInnerTerm5|`. -/
theorem advect_term5_bound {D : VerticalDomain} {ν μ m δ₀ t α E_ω D_ω E_f D_f E_f0 : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (ht : 0 ≤ t)
    (hα : 0 < α) (hκα : kappaMin ν μ ≤ α)
    {u₀₁ f₀ : ℝ → ℝ} {ωk φk fk : ℤ → ℝ → ℂ}
    (hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k)) (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hreg_f : ∀ k ≠ 0, ModeProfileRegular D (fk k))
    (hlap : ∀ k ≠ 0, ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ))
    (hfk0 : fk 0 = fun y ↦ (f₀ y : ℂ)) (hreg_f0 : ZeroModeRegular D f₀)
    (hadv : ∀ k ≠ 0, ∀ ψ : ℝ → ℂ, MemLp ψ 2 D.measure →
      Summable (fun l : ℤ ↦ |yInnerRe D ψ (modeAdvectTerm φk fk k l)|) ∧
      yInnerRe D ψ (modeAdvect φk fk k) = ∑' l : ℤ, yInnerRe D ψ (modeAdvectTerm φk fk k l))
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1))
    (hEω_le : nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk ≤ E_ω)
    (hDω_le : nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk ≤ D_ω)
    (hEf_bounds :
      ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (fk k)) (2 * E_f) ∧
      ExpModeBound ν μ (2 * m - 1 / 2) δ₀ t (fun k ↦ yNormSq D (dyFun (fk k)))
        ((2 : ℝ) ^ 9 * α ^ (-(1 / 2 : ℝ)) * E_f) ∧
      ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * fk k y)
        ((2 : ℝ) ^ 11 * α ^ (1 / 2 : ℝ) * E_f))
    (hsum_Df : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D α k.1 (fk k.1))
    (hDf_le : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D α k.1 (fk k.1) ≤ D_f)
    (hEf0_ydy : yNorm D (fun y ↦ y * dyFun f₀ y) ≤ 2 * Real.sqrt E_f0) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm5 D α k.1 (fk k.1) (modeAdvect φk fk k.1)|) ∧
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm5 D α k.1 (fk k.1) (modeAdvect φk fk k.1)| ≤
      advTerm5Const m * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω +
        (α ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω +
        ν ^ (1 / 4 : ℝ) * α⁻¹ * Real.sqrt E_ω * D_f) := by
  have hDf_nn : 0 ≤ D_f := (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (modeThetaDissipation_nonneg hα.le _ _))).trans hDf_le
  have hS2 := stream_l2_bounds hν hμ hreg_ω hreg_φ hlap hsum_Dω hEω_le hDω_le
  have hS1 := stream_l1_bounds hm hν hμ hreg_ω hreg_φ hlap hsum_Dω hEω_le hDω_le
  have hD2 := theta_diss_l2_bounds hα hκα hsum_Df hDf_le
  have hD1 := theta_diss_l1_bounds hm hα hκα hsum_Df hDf_le
  have hE1 := theta_energy_l1_from_bounds hm hα hEf_bounds
  have hfk_1 := expModeBound_sq_yNorm hD2.1.2.2.2.2
  have hyf_e := expModeBound_sq_yNorm hEf_bounds.2.2
  have hyf_1 := expModeBound_sq_yNorm hD2.2.2.1
  have hyf_34 := expModeBound_sq_yNorm hD2.2.2.2.1
  have hydyf := expModeBound_sq_yNorm hD2.2.2.2.2
  have hS_dyφ := hS2.2.1
  have hφ_34 := hS2.2.2.2
  have hφ_1 := expModeBound_mul_abs hS2.1
  let ψ : ℤ → ℝ → ℂ := fun k y ↦ ((y : ℂ) ^ 2) * fk k y
  have hψ_mem : ∀ k ≠ 0, MemLp (ψ k) 2 D.measure := fun k hk ↦ (hreg_f k hk).memLp_y2_g
  have hb_zero : ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
      α ^ (-(1 / 2 : ℝ)) * |yInnerRe D (ψ k.1) (modeAdvectTerm φk fk k.1 0)|)
      (2 * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω)) := by
    have hcs := cs_exp_rpow (r₁ := 2 * m + 1) (r₂ := 2 * m) (p₁ := m + 1 / 2) (p₂ := m)
      (p := 2 * m + 1 / 2) (by ring) rfl (by ring)
      (fun k ↦ yNorm_nonneg D fun y : ℝ ↦ (y : ℂ) * fk k y)
      (fun k ↦ mul_nonneg (abs_nonneg _) (ySupNorm_nonneg D (φk k))) hyf_1 hφ_1
    refine expNZBound_mono (fun k ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun k ↦ ?_) ?_
      (expNZBound_const_mul (c := α ^ (-(1 / 2 : ℝ)) * yNorm D (fun y : ℝ ↦ y * dyFun f₀ y))
        (mul_nonneg (Real.rpow_nonneg hα.le (-(1 / 2 : ℝ)))
          (yNorm_nonneg D fun y : ℝ ↦ y * dyFun f₀ y)) hcs)
    · have h0 := abs_yInnerRe_I5_k0_le hfk0 k.1 (hreg_f k.1 k.2) (hreg_φ k.1 k.2) hreg_f0
      exact (mul_le_mul_of_nonneg_left h0 (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg hα.le (-(1 / 2 : ℝ))))).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEf0_ydy
        (Real.rpow_nonneg hα.le (-(1 / 2 : ℝ)))) (by positivity)).trans_eq (by ring)
  have hy11 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ α ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (m + 1 / 4 : ℝ))
    (p₁ := m + 1 / 4) (p₂ := m + 1 / 4) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun r ↦ mul_nonneg (abs_nonneg _) (ySupNorm_nonneg D (φk r))) hyf_e hydyf hS1.1
  have hy12 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ α ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (m - 1 / 4 : ℝ))
    (p₁ := m + 3 / 4) (p₃ := m + 3 / 4) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ ySupNorm_nonneg _ _) hyf_34 hD1.2.2.2.2.2.2.2 hφ_34
  have hy21 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ α ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ m)
    (p₁ := m + 1 / 2) (p₂ := m + 1) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ ySupNorm_nonneg _ _) hyf_1 hfk_1 hS1.2.2.2.2
  have hy22 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ α ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ))
    (p₁ := m + 1 / 2) (p₃ := m + 3 / 4) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ mul_nonneg (by positivity) (yNorm_nonneg _ _))
    (fun _ ↦ ySupNorm_nonneg _ _) hyf_1 hE1.2.2 hS_dyφ
  have hy_all := expNZBound_tsum_add (expNZBound_tsum_add hy11 hy12) (expNZBound_tsum_add hy21 hy22)
  have hmain := expNZBound_of_intSeries (p := 2 * m + 1 / 2)
    (T_abs := fun k ↦ |(k : ℝ)| ^ (2 * m) *
      |modeAdvectInnerTerm5 D α k (fk k) (modeAdvect φk fk k)|)
    (g := fun k l ↦ yInnerRe D (ψ k) (modeAdvectTerm φk fk k l))
    (c := fun _ ↦ α ^ (-(1 / 2 : ℝ))) (fun _ _ ↦ by positivity)
    (fun k ↦ by
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      rw [modeAdvectInnerTerm5_def,
        show -α ^ (-(1 / 2 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) *
          yInnerRe D (ψ k.1) (modeAdvect φk fk k.1) =
          -(α ^ (-(1 / 2 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) *
            yInnerRe D (ψ k.1) (modeAdvect φk fk k.1)) by ring,
        abs_neg, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hα _),
        abs_of_pos (Real.rpow_pos_of_pos hk0 _), (hadv k.1 k.2 (ψ k.1) (hψ_mem k.1 k.2)).2]
      calc |(k.1 : ℝ)| ^ (2 * m) * (α ^ (-(1 / 2 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) *
              |∑' l : ℤ, yInnerRe D (ψ k.1) (modeAdvectTerm φk fk k.1 l)|)
          = (|(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ)) *
              (α ^ (-(1 / 2 : ℝ)) *
                |∑' l : ℤ, yInnerRe D (ψ k.1) (modeAdvectTerm φk fk k.1 l)|) := by ring
        _ = _ := by rw [← Real.rpow_add hk0])
    (fun k hk ↦ (hadv k hk (ψ k) (hψ_mem k hk)).1)
    (fun k ↦ by rw [yInnerRe_I5_kk_eq_zero hdy_φ0 k.1, abs_zero, mul_zero])
    (fun k ↦ le_rfl)
    (fun k l hkl ↦ advect_term5_ptwise hm hα hreg_ω hreg_φ hreg_f hlap hkl)
    (fun _ ↦ by simp) hy_all.1 (expNZBound_zero ν μ δ₀ t) hb_zero hy_all.2
  refine ⟨hmain.1, hmain.2.trans ?_⟩; rw [zero_add]
  exact advect_term5_fold hν hm hα hDf_nn

/-! ### 3. Zero-Mode Extraction Helpers & Nonzero-Mode Temperature Estimate (`\eqref{2.17}`) -/

theorem zeroEnergy_dy_le {D : VerticalDomain} {α : ℝ} (hα : 0 < α) (f₀ : ℝ → ℝ) :
    yNorm D (dyFun f₀) ≤ Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) *
      Real.sqrt (zeroThetaEnergy D α f₀) := by
  have h1 : yNormSq D (dyFun f₀) ≤ 2 * α ^ (-(1 / 2 : ℝ)) * zeroThetaEnergy D α f₀ := by
    rw [zeroThetaEnergy_def]
    have hnn1 := yNormSq_nonneg D f₀
    have hnn2 := yNormSq_nonneg D (fun y ↦ y * dyFun f₀ y)
    have hα_c : α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero]
    calc yNormSq D (dyFun f₀)
        = (α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ)) * yNormSq D (dyFun f₀) := by rw [hα_c, one_mul]
      _ = 2 * α ^ (-(1 / 2 : ℝ)) *
            ((1 / 4 : ℝ) * (2 * α ^ (1 / 2 : ℝ) * yNormSq D (dyFun f₀))) := by
          ring
      _ ≤ _ := by gcongr; linarith
  rw [yNorm_def]
  calc Real.sqrt (yNormSq D (dyFun f₀))
      ≤ Real.sqrt (2 * α ^ (-(1 / 2 : ℝ)) * zeroThetaEnergy D α f₀) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt (zeroThetaEnergy D α f₀) := by
        rw [sqrt_const_rpow_mul zero_le_two hα.le]; norm_num

theorem zeroEnergy_ydy_le {D : VerticalDomain} {α : ℝ} (hα : 0 ≤ α) (f₀ : ℝ → ℝ) :
    yNorm D (fun y ↦ y * dyFun f₀ y) ≤ 2 * Real.sqrt (zeroThetaEnergy D α f₀) := by
  have h1 : yNormSq D (fun y ↦ y * dyFun f₀ y) ≤ 4 * zeroThetaEnergy D α f₀ := by
    rw [zeroThetaEnergy_def]
    have hnn1 := yNormSq_nonneg D f₀
    have hnn2 := mul_nonneg (Real.rpow_nonneg hα (1 / 2 : ℝ)) (yNormSq_nonneg D (dyFun f₀))
    linarith
  rw [yNorm_def]
  calc Real.sqrt (yNormSq D (fun y ↦ y * dyFun f₀ y))
      ≤ Real.sqrt (4 * zeroThetaEnergy D α f₀) := Real.sqrt_le_sqrt h1
    _ = 2 * Real.sqrt (zeroThetaEnergy D α f₀) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]

theorem zeroDissipation_dy_le {D : VerticalDomain} {α : ℝ} (hα : 0 < α) (f₀ : ℝ → ℝ) :
    yNorm D (dyFun f₀) ≤ α ^ (-(1 / 2 : ℝ)) * Real.sqrt (zeroThetaDissipation D α f₀) := by
  have h1 : yNormSq D (dyFun f₀) ≤ α⁻¹ * zeroThetaDissipation D α f₀ := by
    rw [zeroThetaDissipation_def]
    have hnn1 := mul_nonneg hα.le (yNormSq_nonneg D (fun y ↦ y * dyyFun f₀ y))
    have hnn2 := mul_nonneg (Real.rpow_nonneg hα.le (3 / 2 : ℝ)) (yNormSq_nonneg D (dyyFun f₀))
    calc yNormSq D (dyFun f₀) = α⁻¹ * (α * yNormSq D (dyFun f₀)) := by field_simp [hα.ne']
      _ ≤ α⁻¹ * (α * yNormSq D (dyFun f₀) + α * yNormSq D (fun y ↦ y * dyyFun f₀ y) +
            α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun f₀)) := by gcongr; linarith
  rw [yNorm_def]
  calc Real.sqrt (yNormSq D (dyFun f₀))
      ≤ Real.sqrt (α⁻¹ * zeroThetaDissipation D α f₀) := Real.sqrt_le_sqrt h1
    _ = α ^ (-(1 / 2 : ℝ)) * Real.sqrt (zeroThetaDissipation D α f₀) := sqrt_inv_mul hα

theorem zeroOmegaDissipation_sup_le {D : VerticalDomain} {ν : ℝ} (hν : 0 < ν) {ω₀ : ℝ → ℝ}
    (hreg : ZeroModeRegular D ω₀) :
    ySupNorm D ω₀ ≤ Real.sqrt 2 * ν ^ (-(1 / 8 : ℝ)) *
      Real.sqrt (zeroOmegaEnergy D ν ω₀) := by
  have hω : yNorm D ω₀ ≤ Real.sqrt 2 * Real.sqrt (zeroOmegaEnergy D ν ω₀) := by
    have h1 : yNormSq D ω₀ ≤ 2 * zeroOmegaEnergy D ν ω₀ := by
      rw [zeroOmegaEnergy_def]
      have hnn1 := yNormSq_nonneg D (fun y ↦ y * dyFun ω₀ y)
      have hnn2 := mul_nonneg (Real.rpow_nonneg hν.le (1 / 2 : ℝ)) (yNormSq_nonneg D (dyFun ω₀))
      linarith
    rw [yNorm_def]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul zero_le_two _)
  have hdy := zeroEnergy_dy_le (D := D) hν ω₀
  have hEeq : zeroThetaEnergy D ν ω₀ = zeroOmegaEnergy D ν ω₀ := by
    rw [zeroThetaEnergy_def, zeroOmegaEnergy_def]
  rw [hEeq] at hdy
  have hgn := ySupNorm_sq_le_of_bdry_zero_real
    hreg.diff_g hreg.memLp_g hreg.memLp_dy hreg.bdry_zero
  have hE_nn : 0 ≤ zeroOmegaEnergy D ν ω₀ := by
    rw [zeroOmegaEnergy_def]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (mul_nonneg zero_le_two
      (yNormSq_nonneg D ω₀)) (yNormSq_nonneg D _)) (mul_nonneg (mul_nonneg zero_le_two
      (Real.rpow_nonneg hν.le _)) (yNormSq_nonneg D _)))
  have hsq : ySupNorm D ω₀ ^ 2 ≤ (Real.sqrt 2 * ν ^ (-(1 / 8 : ℝ)) *
      Real.sqrt (zeroOmegaEnergy D ν ω₀)) ^ 2 := by
    calc ySupNorm D ω₀ ^ 2
        ≤ yNorm D ω₀ * yNorm D (dyFun ω₀) := hgn
      _ ≤ (Real.sqrt 2 * Real.sqrt (zeroOmegaEnergy D ν ω₀)) *
            (Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt (zeroOmegaEnergy D ν ω₀)) :=
          mul_le_mul hω hdy (yNorm_nonneg _ _) (by positivity)
      _ = (Real.sqrt 2 * Real.sqrt 2) * ν ^ (-(1 / 4 : ℝ)) *
            (Real.sqrt (zeroOmegaEnergy D ν ω₀) * Real.sqrt (zeroOmegaEnergy D ν ω₀)) := by ring
      _ = 2 * ν ^ (-(1 / 4 : ℝ)) * zeroOmegaEnergy D ν ω₀ := by
          rw [Real.mul_self_sqrt zero_le_two, Real.mul_self_sqrt hE_nn]
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, ← Real.rpow_natCast, Nat.cast_ofNat,
            ← Real.rpow_mul hν.le, Real.sq_sqrt hE_nn]; norm_num
  exact abs_of_nonneg (ySupNorm_nonneg D ω₀) ▸ (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Explicit `m`-dependent constant in `nonzeroThetaEnergy_2_17`. -/
noncomputable def thetaConvectiveConst (m : ℝ) : ℝ :=
  advTerm1Const m + (2 : ℝ) ^ (-7 : ℤ) * advTerm2Const m +
    (2 : ℝ) ^ (-9 : ℤ) * advTerm3Const m + (2 : ℝ) ^ (-10 : ℤ) * advTerm4Const m +
    (2 : ℝ) ^ (-9 : ℤ) * advTerm5Const m

theorem thetaConvectiveConst_def (m : ℝ) :
    thetaConvectiveConst m = advTerm1Const m + (2 : ℝ) ^ (-7 : ℤ) * advTerm2Const m +
      (2 : ℝ) ^ (-9 : ℤ) * advTerm3Const m + (2 : ℝ) ^ (-10 : ℤ) * advTerm4Const m +
      (2 : ℝ) ^ (-9 : ℤ) * advTerm5Const m := by rfl

theorem thetaConvectiveConst_pos (m : ℝ) : 0 < thetaConvectiveConst m := by
  rw [thetaConvectiveConst_def]
  have h1 := advTerm1Const_pos m; have h2 := advTerm2Const_pos m; have h3 := advTerm3Const_pos m
  have h4 := advTerm4Const_pos m; have h5 := advTerm5Const_pos m; positivity

private theorem thetaConvective_sum_fold {ν μ m E_θ0 D_θ0 E_ω0 E_ω D_ω E_θ D_θ u_sup : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1)
    (hD_θ : 0 ≤ D_θ) (hu : 0 ≤ u_sup) :
    advTerm1Const m * (μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ0 +
        (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ +
        ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_θ) +
      (2 : ℝ) ^ (-7 : ℤ) * advTerm2Const m *
        (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_θ +
          μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
          (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
            Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω +
          ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_θ) +
      (2 : ℝ) ^ (-10 : ℤ) * advTerm3Const m *
        (μ ^ (-(2 / 3 : ℝ)) * u_sup * D_θ +
          ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_θ * Real.sqrt D_θ0 +
          (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
              ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
            Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω +
          ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_θ) +
      (2 : ℝ) ^ (-11 : ℤ) * advTerm4Const m *
        (μ ^ (-(2 / 3 : ℝ)) * u_sup * D_θ +
          μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
          (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
              ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
            Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω) +
      (2 : ℝ) ^ (-9 : ℤ) * advTerm5Const m *
        (μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
          (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
            Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω +
          ν ^ (1 / 4 : ℝ) * μ⁻¹ * Real.sqrt E_ω * D_θ) ≤
      thetaConvectiveConst m *
        (μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ0 +
          (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) *
            Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ +
          ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_θ +
          μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
          μ ^ (-(2 / 3 : ℝ)) * u_sup * D_θ +
          ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_θ * Real.sqrt D_θ0 +
          (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹) *
            Real.sqrt E_ω * D_θ) := by
  have hμ_14_12 : μ ^ (-(1 / 4 : ℝ)) ≤ μ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hμ hμ1 (by norm_num)
  have hν_18_1 : ν ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hν.le hν1 (by norm_num)
  have hB1 : μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) ≤
      ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) := by
    have h1 : ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) ≤ ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hμ_14_12 (by positivity)
    linarith [show 0 ≤ ν ^ (-(1 / 2 : ℝ)) by positivity]
  have hB2 : μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
      ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) ≤
      2 * (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) := by
    have h1 : ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) ≤ ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hμ_14_12 (by positivity)
    linarith [show 0 ≤ ν ^ (-(1 / 2 : ℝ)) by positivity, show 0 ≤ μ ^ (-(1 / 2 : ℝ)) by positivity]
  have h7a : ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ)) ≤
      ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹ := by
    have h1 : ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ)) ≤ 1 * μ ^ (-(2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hν_18_1 (by positivity)
    linarith [show 0 ≤ ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) by positivity,
      show 0 ≤ ν ^ (1 / 4 : ℝ) * μ⁻¹ by positivity]
  have h7b : ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) ≤
      ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹ := by
    linarith [show 0 ≤ μ ^ (-(2 / 3 : ℝ)) by positivity,
      show 0 ≤ ν ^ (1 / 4 : ℝ) * μ⁻¹ by positivity]
  have h7c : ν ^ (1 / 4 : ℝ) * μ⁻¹ ≤
      ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹ := by
    linarith [show 0 ≤ ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) by positivity,
      show 0 ≤ μ ^ (-(2 / 3 : ℝ)) by positivity]
  set X₁ := μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ0
  set X₂ := (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) +
    ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) * Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ
  set X₃ := ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_θ
  set X₄ := μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω
  set X₅ := μ ^ (-(2 / 3 : ℝ)) * u_sup * D_θ
  set X₆ := ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_θ * Real.sqrt D_θ0
  set X₇ := (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) +
    ν ^ (1 / 4 : ℝ) * μ⁻¹) * Real.sqrt E_ω * D_θ
  have hX₁ : 0 ≤ X₁ := by positivity
  have hX₂ : 0 ≤ X₂ := by positivity
  have hX₃ : 0 ≤ X₃ := mul_nonneg (by positivity) hD_θ
  have hX₄ : 0 ≤ X₄ := by positivity
  have hX₅ : 0 ≤ X₅ := mul_nonneg (mul_nonneg (by positivity) hu) hD_θ
  have hX₆ : 0 ≤ X₆ := by positivity
  have hX₇ : 0 ≤ X₇ := mul_nonneg (by positivity) hD_θ
  set S := X₁ + X₂ + X₃ + X₄ + X₅ + X₆ + X₇
  have hc1 := advTerm1Const_pos m; have hc2 := advTerm2Const_pos m; have hc3 := advTerm3Const_pos m
  have hc4 := advTerm4Const_pos m; have hc5 := advTerm5Const_pos m
  have hrt_nn : 0 ≤ Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω := by positivity
  have hrt_ωθ : 0 ≤ Real.sqrt E_ω * D_θ := mul_nonneg (Real.sqrt_nonneg _) hD_θ
  have hI1 : advTerm1Const m * (μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ * Real.sqrt D_ω *
        Real.sqrt D_θ0 +
      (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
        Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ +
      ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_θ) ≤ advTerm1Const m * S := by
    refine mul_le_mul_of_nonneg_left ?_ hc1.le
    have ha : (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
        Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ ≤ X₂ :=
      calc _ = (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
              (Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB1 hrt_nn
        _ = X₂ := by dsimp [X₂]; ring
    have hb : ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_θ ≤ X₇ :=
      calc _ = (ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ))) * (Real.sqrt E_ω * D_θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h7a hrt_ωθ
        _ = X₇ := by dsimp [X₇]; ring
    dsimp [S]; linarith
  have hI2 : (2 : ℝ) ^ (-7 : ℤ) * advTerm2Const m *
      (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_θ +
        μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
        (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω +
        ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_θ) ≤
      (2 : ℝ) ^ (-7 : ℤ) * advTerm2Const m * S := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ha : (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
        Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω ≤ X₂ :=
      calc _ = (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
              (Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB1 hrt_nn
        _ = X₂ := by dsimp [X₂]; ring
    have hb : ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_θ ≤ X₇ :=
      calc _ = (ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ))) * (Real.sqrt E_ω * D_θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h7a hrt_ωθ
        _ = X₇ := by dsimp [X₇]; ring
    dsimp [S]; linarith
  have hI3 : (2 : ℝ) ^ (-10 : ℤ) * advTerm3Const m *
      (μ ^ (-(2 / 3 : ℝ)) * u_sup * D_θ +
        ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_θ * Real.sqrt D_θ0 +
        (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
            ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω +
        ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_θ) ≤
      (2 : ℝ) ^ (-9 : ℤ) * advTerm3Const m * S := by
    have hrw : (2 : ℝ) ^ (-9 : ℤ) * advTerm3Const m * S =
        (2 : ℝ) ^ (-10 : ℤ) * advTerm3Const m * (2 * S) := by norm_num; ring
    rw [hrw]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ha : (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
        ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
        Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω ≤ 2 * X₂ :=
      calc _ = (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
              ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
              (Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB2 hrt_nn
        _ = 2 * X₂ := by dsimp [X₂]; ring
    have hb : ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_θ ≤ X₇ :=
      calc _ = (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) * (Real.sqrt E_ω * D_θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h7b hrt_ωθ
        _ = X₇ := by dsimp [X₇]; ring
    dsimp [S]; linarith
  have hI4 : (2 : ℝ) ^ (-11 : ℤ) * advTerm4Const m *
      (μ ^ (-(2 / 3 : ℝ)) * u_sup * D_θ +
        μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
        (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
            ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω) ≤
      (2 : ℝ) ^ (-10 : ℤ) * advTerm4Const m * S := by
    have hrw : (2 : ℝ) ^ (-10 : ℤ) * advTerm4Const m * S =
        (2 : ℝ) ^ (-11 : ℤ) * advTerm4Const m * (2 * S) := by norm_num; ring
    rw [hrw]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ha : (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
        ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
        Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω ≤ 2 * X₂ :=
      calc _ = (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
              ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
              (Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB2 hrt_nn
        _ = 2 * X₂ := by dsimp [X₂]; ring
    dsimp [S]; linarith
  have hI5 : (2 : ℝ) ^ (-9 : ℤ) * advTerm5Const m *
      (μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
        (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω +
        ν ^ (1 / 4 : ℝ) * μ⁻¹ * Real.sqrt E_ω * D_θ) ≤
      (2 : ℝ) ^ (-9 : ℤ) * advTerm5Const m * S := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ha : (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
        Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω ≤ X₂ :=
      calc _ = (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
              (Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB1 hrt_nn
        _ = X₂ := by dsimp [X₂]; ring
    have hb : ν ^ (1 / 4 : ℝ) * μ⁻¹ * Real.sqrt E_ω * D_θ ≤ X₇ :=
      calc _ = (ν ^ (1 / 4 : ℝ) * μ⁻¹) * (Real.sqrt E_ω * D_θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h7c hrt_ωθ
        _ = X₇ := by dsimp [X₇]; ring
    dsimp [S]; linarith
  rw [thetaConvectiveConst_def]
  linarith [hI1, hI2, hI3, hI4, hI5]

private theorem summable_and_tsum_const_mul_le {ν μ m δ₀ t c B : ℝ}
    (hc : 0 ≤ c) {T A : ℤ → ℝ}
    (hT : ∀ k : {k : ℤ // k ≠ 0}, T k.1 = c * A k.1)
    (hsumA : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * |A k.1|)
    (hb : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * |A k.1| ≤ B) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * T k.1) ∧
      Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * T k.1 ≤ c * B := by
  have hsum_c : Summable fun k : {k : ℤ // k ≠ 0} ↦
      c * (|(k.1 : ℝ)| ^ (2 * m) * |A k.1|) := hsumA.mul_left c
  have hsumT : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * T k.1 := by
    refine Summable.of_norm_bounded hsum_c fun k ↦ ?_
    rw [Real.norm_eq_abs, hT k, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hc]
    ring_nf; exact le_rfl
  refine ⟨hsumT, ?_⟩
  have hmono : ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * T k.1 ≤
      ∑' k : {k : ℤ // k ≠ 0}, c * (|(k.1 : ℝ)| ^ (2 * m) * |A k.1|) :=
    hsumT.tsum_mono hsum_c fun k ↦ by
      dsimp only; rw [hT k]; calc |(k.1 : ℝ)| ^ (2 * m) * (c * A k.1)
          = c * (|(k.1 : ℝ)| ^ (2 * m) * A k.1) := by ring
        _ ≤ c * (|(k.1 : ℝ)| ^ (2 * m) * |A k.1|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) hc
  rw [tsum_mul_left] at hmono
  calc Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * T k.1
      ≤ Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
          (c * ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * |A k.1|) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    _ = c * (Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
          ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * |A k.1|) := by ring
    _ ≤ c * B := mul_le_mul_of_nonneg_left hb hc

private theorem thetaConvective_combine_abstract
    {S_θ T₁ T₂ T₃ T₄ T₅ ν μ m E_θ0 D_θ0 E_ω0 E_ω D_ω E_θ D_θ u_sup : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1) (hD_θ : 0 ≤ D_θ) (hu : 0 ≤ u_sup)
    (hbal : S_θ + (2 : ℝ) ^ (-14 : ℤ) * D_θ ≤ T₁ + T₂ + T₃ + T₄ + T₅)
    (ht1 : T₁ ≤ advTerm1Const m *
      (μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ0 +
        (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ +
        ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_θ))
    (ht2 : T₂ ≤ (2 : ℝ) ^ (-7 : ℤ) * advTerm2Const m *
      (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_θ +
        μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
        (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω +
        ν ^ (1 / 8 : ℝ) * μ ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_θ))
    (ht3 : T₃ ≤ (2 : ℝ) ^ (-10 : ℤ) * advTerm3Const m *
      (μ ^ (-(2 / 3 : ℝ)) * u_sup * D_θ +
        ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_θ * Real.sqrt D_θ0 +
        (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
            ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω +
        ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_θ))
    (ht4 : T₄ ≤ (2 : ℝ) ^ (-11 : ℤ) * advTerm4Const m *
      (μ ^ (-(2 / 3 : ℝ)) * u_sup * D_θ +
        μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
        (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) +
            ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω))
    (ht5 : T₅ ≤ (2 : ℝ) ^ (-9 : ℤ) * advTerm5Const m *
      (μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
        (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_θ * Real.sqrt D_θ * Real.sqrt D_ω +
        ν ^ (1 / 4 : ℝ) * μ⁻¹ * Real.sqrt E_ω * D_θ)) :
    S_θ + (2 : ℝ) ^ (-14 : ℤ) * D_θ ≤
      thetaConvectiveConst m *
        (μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ0 +
          (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) *
            Real.sqrt E_θ * Real.sqrt D_ω * Real.sqrt D_θ +
          ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_θ +
          μ ^ (-(1 / 2 : ℝ)) * Real.sqrt E_θ0 * Real.sqrt D_θ * Real.sqrt D_ω +
          μ ^ (-(2 / 3 : ℝ)) * u_sup * D_θ +
          ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_θ * Real.sqrt D_θ0 +
          (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹) *
            Real.sqrt E_ω * D_θ) :=
  hbal.trans ((add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5).trans
    (thetaConvective_sum_fold (ν := ν) (μ := μ) (m := m) (E_θ0 := E_θ0) (D_θ0 := D_θ0)
      (E_ω0 := E_ω0) (E_ω := E_ω) (D_ω := D_ω) (E_θ := E_θ) (D_θ := D_θ) (u_sup := u_sup)
      hν hμ hν1 hμ1 hD_θ hu))

/-- Nonzero-mode temperature energy estimate `\eqref{2.17}` across all three vertical domains `D`,
with exact `(2 : ℝ) ^ (-14 : ℤ)` dissipation coefficient. -/
theorem nonzeroThetaEnergy_2_17 {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1)
    (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ S_θ : ℝ,
      HasDerivWithinAt (fun s ↦ nonzeroThetaEnergy D ν μ m δ₀ s (xMode (θ s)))
        S_θ (Set.Ici 0) t ∧
      S_θ + (2 : ℝ) ^ (-14 : ℤ) * nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) ≤
        thetaConvectiveConst m *
          (μ ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t))) *
              Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
              Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) +
            (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) *
              Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t))) *
              Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
              Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t))) +
            ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) *
              Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω t))) *
              nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) +
            μ ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (zeroThetaEnergy D μ (zeroModeReal (θ t))) *
              Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t))) *
              Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) +
            μ ^ (-(2 / 3 : ℝ)) *
              ySupNorm D (zeroModeReal fun x y ↦ (u t x y).1) *
              nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) +
            ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
              Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
              Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t))) *
              Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) +
            (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹) *
              Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
              nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t))) := by
  have hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (xMode (ω t) k) :=
    fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω t ht
  have hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (xMode (φ t) k) :=
    fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_φ t ht
  have hreg_θ : ∀ k ≠ 0, ModeProfileRegular D (xMode (θ t) k) :=
    fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_θ t ht
  have hlap : ∀ k ≠ 0, ∀ y ∈ D.domainSet, modeLap k (xMode (φ t) k) y = xMode (ω t) k y :=
    fun k hk y hy ↦ (hsol.isSingleModeEvolution hk).poisson_eq t ht y hy
  have hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (xMode (φ t) 0) y =
      (-(zeroModeReal (fun x y ↦ (u t x y).1) y) : ℂ) :=
    fun _ hy ↦ hsol.dy_xMode_zero_φ ht hy
  have hφ0_dy_diff : Differentiable ℝ (dyFun (xMode (φ t) 0)) :=
    hsol.smooth_φ.differentiable_dyFun_xMode ht 0
  have hu₀₁_diff : Differentiable ℝ (zeroModeReal (fun x y ↦ (u t x y).1)) := hsol.diff_u01 ht
  have hreg_ω0 := hsol.reg_ω0 hν.ne' ht
  have hreg_θ0 := hsol.reg_θ0 hμ.ne' ht
  have hu₀₁_top : MemLp (fun y : ℝ ↦ (zeroModeReal (fun x y ↦ (u t x y).1) y : ℂ)) ⊤
      D.measure := memLp_top_of_eq_neg hu₀₁_diff (hsol.memLp_u01 t ht) hreg_ω0.memLp_g
    fun _ hy ↦ hsol.dy_u01_eq_neg_ω0 ht hy
  have hdy_u₀₁ : ∀ y ∈ D.domainSet, dyFun (zeroModeReal (fun x y ↦ (u t x y).1)) y =
      -zeroModeReal (ω t) y := fun _ hy ↦ hsol.dy_u01_eq_neg_ω0 ht hy
  have hω0_top : MemLp (fun y : ℝ ↦ (zeroModeReal (ω t) y : ℂ)) ⊤ D.measure :=
    memLp_top_of_zeroReg hreg_ω0
  have hθk0 : xMode (θ t) 0 = fun y ↦ (zeroModeReal (θ t) y : ℂ) :=
    funext fun _ ↦ xMode_zero_eq_zeroModeReal _ _
  have hsum_Dω := hsol.summable_modeOmegaDissipation t ht
  have hsum_Dθ := hsol.summable_modeThetaDissipation t ht
  have hsum_Eθ :=
    summable_modeThetaEnergy_of_modeDissipation (m := m) (hν := hν) (hμ := hμ) hreg_θ hsum_Dθ
  have hκμ : kappaMin ν μ ≤ μ := by rw [kappaMin_apply]; exact min_le_right ν μ
  have hEθ_bounds := exp_tsum_nonzeroThetaEnergy_bounds (ν := ν) (δ₀ := δ₀) (t := t)
    hμ hreg_θ hsum_Eθ
  have hDθ_le : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
        modeThetaDissipation D μ k.1 (xMode (θ t) k.1) ≤
      nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) := by rw [nonzeroThetaDissipation_def]
  have hb1 := advect_term1_bound (D := D) (ν := ν) (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (α := μ)
    (E_ω := nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (D_ω := nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (E_f := nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t)))
    (D_f := nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)))
    (D_f0 := zeroThetaDissipation D μ (zeroModeReal (θ t)))
    hν hμ hm hδ₀ ht hμ hκμ hreg_ω hreg_φ hreg_θ hlap hdy_φ0 hθk0 hreg_θ0
    (hsol.yInnerRe_modeAdvect_θ t ht) hsum_Dω le_rfl le_rfl hEθ_bounds hsum_Dθ hDθ_le
    (zeroDissipation_dy_le hμ (zeroModeReal (θ t)))
  have hb2 := advect_term2_bound (D := D) (ν := ν) (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (α := μ)
    (E_ω := nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (D_ω := nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (E_f := nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t)))
    (D_f := nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)))
    (E_ω0 := zeroOmegaEnergy D ν (zeroModeReal (ω t)))
    (E_f0 := zeroThetaEnergy D μ (zeroModeReal (θ t)))
    hν hμ hm hδ₀ ht hμ hκμ hreg_ω hreg_φ hreg_θ hlap hdy_φ0 hφ0_dy_diff hu₀₁_diff hu₀₁_top
    hdy_u₀₁ hω0_top hθk0 hreg_θ0 (hsol.yInnerRe_dy_modeAdvect_θ t ht) hsum_Dω le_rfl le_rfl
    hEθ_bounds hsum_Dθ hDθ_le (zeroOmegaDissipation_sup_le hν hreg_ω0)
    (zeroEnergy_dy_le hμ (zeroModeReal (θ t)))
  have hb3 := advect_term3_bound (D := D) (ν := ν) (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (α := μ)
    (E_ω := nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (D_ω := nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (E_f := nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t)))
    (D_f := nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)))
    (D_f0 := zeroThetaDissipation D μ (zeroModeReal (θ t)))
    hν hμ hm hδ₀ ht hμ hκμ hreg_ω hreg_φ hreg_θ hlap hdy_φ0 hu₀₁_top hθk0 hreg_θ0
    (hsol.yInnerRe_modeAdvect_θ t ht) hsum_Dω le_rfl le_rfl hEθ_bounds hsum_Dθ hDθ_le
    (zeroDissipation_dy_le hμ (zeroModeReal (θ t)))
  have hb4 := advect_term4_bound (D := D) (ν := ν) (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (α := μ)
    (E_ω := nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (D_ω := nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (E_f := nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t)))
    (D_f := nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)))
    (E_f0 := zeroThetaEnergy D μ (zeroModeReal (θ t)))
    hν hμ hm hδ₀ ht hμ hκμ hreg_ω hreg_φ hreg_θ hlap hdy_φ0 hu₀₁_top hθk0 hreg_θ0
    (hsol.yInnerRe_modeAdvect_θ t ht) hsum_Dω le_rfl le_rfl hEθ_bounds.1 hsum_Dθ hDθ_le
    (zeroEnergy_dy_le hμ (zeroModeReal (θ t)))
  have hb5 := advect_term5_bound (D := D) (ν := ν) (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (α := μ)
    (E_ω := nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (D_ω := nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (E_f := nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t)))
    (D_f := nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)))
    (E_f0 := zeroThetaEnergy D μ (zeroModeReal (θ t)))
    hν hμ hm hδ₀ ht hμ hκμ hreg_ω hreg_φ hreg_θ hlap hdy_φ0 hθk0 hreg_θ0
    (hsol.yInnerRe_modeAdvect_θ t ht) hsum_Dω le_rfl le_rfl hEθ_bounds hsum_Dθ hDθ_le
    (zeroEnergy_ydy_le hμ.le (zeroModeReal (θ t)))
  obtain ⟨hs1, ht1⟩ := summable_and_tsum_const_mul_le (ν := ν) (μ := μ) (m := m)
    (δ₀ := δ₀) (t := t) zero_le_one
    (T := fun k ↦ modeThetaConvectiveTerm1 D (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k))
    (A := fun k ↦ modeAdvectInnerTerm1 D (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k))
    (fun k ↦ by rw [modeThetaConvectiveTerm1_eq, one_mul]) hb1.1 hb1.2
  obtain ⟨hs2, ht2⟩ := summable_and_tsum_const_mul_le (ν := ν) (μ := μ) (m := m)
    (δ₀ := δ₀) (t := t) (by positivity)
    (T := fun k ↦ modeThetaConvectiveTerm2 D μ k (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k))
    (A := fun k ↦ modeAdvectInnerTerm2 D μ k (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k))
    (fun k ↦ modeThetaConvectiveTerm2_eq D μ k.1 (xMode (θ t) k.1)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1)) hb2.1 hb2.2
  obtain ⟨hs3, ht3⟩ := summable_and_tsum_const_mul_le (ν := ν) (μ := μ) (m := m)
    (δ₀ := δ₀) (t := t) (by positivity)
    (T := fun k ↦ modeThetaConvectiveTerm3 D k (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k))
    (A := fun k ↦ modeAdvectInnerTerm3 D k (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k))
    (fun k ↦ modeThetaConvectiveTerm3_eq D k.1 (xMode (θ t) k.1)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1)) hb3.1 hb3.2
  obtain ⟨hs4, ht4⟩ := summable_and_tsum_const_mul_le (ν := ν) (μ := μ) (m := m)
    (δ₀ := δ₀) (t := t) (by positivity)
    (T := fun k ↦ modeThetaConvectiveTerm4 D k (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k))
    (A := fun k ↦ modeAdvectInnerTerm4 D k (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k))
    (fun k ↦ modeThetaConvectiveTerm4_eq D k.1 (xMode (θ t) k.1)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1)) hb4.1 hb4.2
  obtain ⟨hs5, ht5⟩ := summable_and_tsum_const_mul_le (ν := ν) (μ := μ) (m := m)
    (δ₀ := δ₀) (t := t) (by positivity)
    (T := fun k ↦ modeThetaConvectiveTerm5 D μ k (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k))
    (A := fun k ↦ modeAdvectInnerTerm5 D μ k (xMode (θ t) k)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k))
    (fun k ↦ modeThetaConvectiveTerm5_eq D μ k.1 (xMode (θ t) k.1)
      (modeAdvect (xMode (φ t)) (xMode (θ t)) k.1)) hb5.1 hb5.2
  rw [one_mul] at ht1
  rw [← mul_assoc] at ht2 ht3 ht4 ht5
  obtain ⟨S_θ, hderiv, hbal⟩ :=
    nonzeroThetaEnergy_linear_balance_split hsol hν hμ hδ_le ht hs1 hs2 hs3 hs4 hs5
  refine ⟨S_θ, hderiv, thetaConvective_combine_abstract
    (E_θ0 := zeroThetaEnergy D μ (zeroModeReal (θ t)))
    (D_θ0 := zeroThetaDissipation D μ (zeroModeReal (θ t)))
    (E_ω0 := zeroOmegaEnergy D ν (zeroModeReal (ω t)))
    (E_ω := nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (D_ω := nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))
    (E_θ := nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t)))
    (D_θ := nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)))
    (u_sup := ySupNorm D (zeroModeReal fun x y ↦ (u t x y).1))
    hν hμ hν1 hμ1 (nonzeroThetaDissipation_nonneg (D := D) (ν := ν) (m := m) (δ₀ := δ₀) (t := t)
      hμ.le (xMode (θ t)))
    (ySupNorm_nonneg D (zeroModeReal fun x y ↦ (u t x y).1)) hbal ht1 ht2 ht3 ht4 ht5⟩

end Papers.arxiv_2610_07598
