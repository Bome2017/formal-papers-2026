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

public import Papers.arxiv_2610_07598.NonzeroThetaAdvective

/-!
# Generic Fourth Advective Estimate (`advect_term4_bound`, `I₄` / `J₁₀`)

Generic parametric estimate `advect_term4_bound` (`I₄` / `J₁₀`) for `modeAdvectInnerTerm4` in
Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), Section 4, under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 4 (`\eqref{I4}`–`\eqref{i4}`, `\eqref{j10}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

/-! ### 1. Inner-Product Bounds for `I₄` / `J₁₀` -/

theorem abs_yInnerRe_I4_kk_le {D : VerticalDomain} {u₀₁ : ℝ → ℝ} {φk fk : ℤ → ℝ → ℂ}
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ))
    (hu₀₁_top : MemLp (fun y : ℝ ↦ (u₀₁ y : ℂ)) ⊤ D.measure) (k : ℤ)
    (hfk : ModeProfileRegular D (fk k)) :
    |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * fk k y) (modeAdvectTerm φk fk k k)| ≤
      (k : ℝ) ^ 2 * ySupNorm D u₀₁ * yNormSq D (fk k) := by
  have h1 := yInnerRe_congr_domainSet (D := D)
    (f₁ := fun y ↦ Complex.I * (k : ℂ) * fk k y)
    (f₂ := fun y ↦ Complex.I * (k : ℂ) * fk k y)
    (g₁ := modeAdvectTerm φk fk k k)
    (g₂ := fun y ↦ (u₀₁ y : ℂ) * (Complex.I * (k : ℂ) * fk k y))
    (fun _ _ ↦ rfl) fun y hy ↦ modeAdvectTerm_kk_eq hdy_φ0 k hy
  rw [h1]
  have hmem := hfk.memLp_g.const_mul (Complex.I * (k : ℂ))
  have hb := abs_yInnerRe_mul_right_le hu₀₁_top hmem hmem
  rw [ySupNorm_ofReal, yNorm_I_mul_intCast] at hb
  refine hb.trans_eq ?_
  calc ySupNorm D u₀₁ * (|(k : ℝ)| * yNorm D (fk k)) * (|(k : ℝ)| * yNorm D (fk k))
      = (|(k : ℝ)| * |(k : ℝ)|) * ySupNorm D u₀₁ * (yNorm D (fk k) * yNorm D (fk k)) := by ring
    _ = _ := by rw [← sq, sq_abs, ← sq, sq_yNorm]

theorem abs_yInnerRe_I4_k0_le {D : VerticalDomain} {f₀ : ℝ → ℝ} {φk fk : ℤ → ℝ → ℂ}
    (hfk0 : fk 0 = fun y ↦ (f₀ y : ℂ)) (k : ℤ) (hfk : ModeProfileRegular D (fk k))
    (hφ : ModeProfileRegular D (φk k)) (hf0 : MemLp (dyFun f₀) 2 D.measure) :
    |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * fk k y) (modeAdvectTerm φk fk k 0)| ≤
      (k : ℝ) ^ 2 * yNorm D (fk k) * ySupNorm D (φk k) * yNorm D (dyFun f₀) := by
  have hb := abs_yInnerRe_modeAdvectTerm_k0_le hfk0 k (hfk.memLp_g.const_mul (Complex.I * (k : ℂ)))
    (memLp_top_of_reg hφ) hf0
  rw [yNorm_I_mul_intCast] at hb
  refine hb.trans_eq ?_
  calc |(k : ℝ)| * (|(k : ℝ)| * yNorm D (fk k)) * ySupNorm D (φk k) * yNorm D (dyFun f₀)
      = (|(k : ℝ)| * |(k : ℝ)|) * yNorm D (fk k) * ySupNorm D (φk k) *
          yNorm D (dyFun f₀) := by ring
    _ = _ := by rw [← sq, sq_abs]

theorem abs_yInnerRe_I4_nz_le {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ} {k l : ℤ}
    (hφ : ModeProfileRegular D (φk (k - l))) (hfl : ModeProfileRegular D (fk l))
    (hfk : ModeProfileRegular D (fk k)) :
    |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * fk k y) (modeAdvectTerm φk fk k l)| ≤
      |(k : ℝ)| * (|(l : ℝ)| * yNorm D (fk k) * yNorm D (fk l) *
          ySupNorm D (dyFun (φk (k - l))) +
        |((k - l : ℤ) : ℝ)| * yNorm D (fk k) * yNorm D (dyFun (fk l)) *
          ySupNorm D (φk (k - l))) := by
  have hφ_top := memLp_top_of_reg hφ
  have hdφ_top := memLp_top_dy_of_reg hφ
  have hmem_l := hfk.memLp_g.const_mul (Complex.I * (k : ℂ))
  have hT1 : MemLp (fun y : ℝ ↦
      (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y) 2 D.measure :=
    memLp_mul_top_left (hφ_top.const_mul _) hfl.memLp_dy
  have hT2 : MemLp (fun y : ℝ ↦
      dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y)) 2 D.measure :=
    memLp_mul_top_left hdφ_top (hfl.memLp_g.const_mul _)
  rw [show modeAdvectTerm φk fk k l = fun y ↦
      (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y -
        dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y) from
      funext (modeAdvectTerm_eq_sub φk fk k l), yInnerRe_sub_right hmem_l hT1 hT2]
  have hb1 := abs_yInnerRe_mul_right_le (hφ_top.const_mul (Complex.I * ((k - l : ℤ) : ℂ)))
    hmem_l hfl.memLp_dy
  rw [ySupNorm_const_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    yNorm_I_mul_intCast] at hb1
  have hb2 := abs_yInnerRe_mul_right_le hdφ_top hmem_l (hfl.memLp_g.const_mul (Complex.I * (l : ℂ)))
  rw [yNorm_I_mul_intCast, yNorm_I_mul_intCast] at hb2
  exact (abs_sub _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

/-! ### 2. Generic Fourth Advective Estimate (`advect_term4_bound`, `I₄` / `J₁₀`) -/

/-- Explicit `m`-dependent constant in `advect_term4_bound`. -/
noncomputable def advTerm4Const (m : ℝ) : ℝ :=
  4 * (3 : ℝ) ^ m * pSeriesConst m + Real.sqrt 2

theorem advTerm4Const_def (m : ℝ) :
    advTerm4Const m = 4 * (3 : ℝ) ^ m * pSeriesConst m + Real.sqrt 2 := by rfl

theorem advTerm4Const_pos (m : ℝ) : 0 < advTerm4Const m := by
  rw [advTerm4Const_def]; have := pSeriesConst_nonneg m; positivity

private theorem advect_term4_ptwise {D : VerticalDomain} {m : ℝ} (hm : 1 / 2 < m)
    {φk fk : ℤ → ℝ → ℂ} (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hreg_f : ∀ k ≠ 0, ModeProfileRegular D (fk k)) {k l : {k : ℤ // k ≠ 0}} (hkl : k.1 ≠ l.1) :
    |(k.1 : ℝ)| ^ (2 * m - 1) * 1 *
        |yInnerRe D (fun y ↦ Complex.I * (k.1 : ℂ) * fk k.1 y) (modeAdvectTerm φk fk k.1 l.1)| ≤
      ((3 / 2 : ℝ) ^ m *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ (m + 1) *
          yNorm D (fk k.1) * yNorm D (fk l.1) *
          (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (dyFun (φk (k.1 - l.1))))) +
       (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ m *
          (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * yNorm D (fk l.1)) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (fk k.1) *
          ySupNorm D (dyFun (φk (k.1 - l.1))))) +
      ((3 / 2 : ℝ) ^ m *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ m *
          yNorm D (fk k.1) * yNorm D (dyFun (fk l.1)) *
          (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
       (3 : ℝ) ^ m *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ m * yNorm D (dyFun (fk l.1)) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) * yNorm D (fk k.1) * ySupNorm D (φk (k.1 - l.1)))) := by
  simp only [hkl, ite_false, mul_one]
  have hkl0 : k.1 - l.1 ≠ 0 := sub_ne_zero.mpr hkl
  have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
  have hl0 : 0 < |(l.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr l.2)
  have hkl_pos : 0 < |((k.1 - l.1 : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hkl0)
  have h_abs := abs_yInnerRe_I4_nz_le (hreg_φ (k.1 - l.1) hkl0) (hreg_f l.1 l.2)
    (hreg_f k.1 k.2)
  have hkm : |(k.1 : ℝ)| ^ (2 * m - 1) * |(k.1 : ℝ)| = |(k.1 : ℝ)| ^ (2 * m) := by
    conv_lhs => rhs; rw [← Real.rpow_one |(k.1 : ℝ)|]
    rw [← Real.rpow_add hk0]; ring_nf
  let nn1 : ℝ := yNorm D (fk k.1) * yNorm D (fk l.1) * ySupNorm D (dyFun (φk (k.1 - l.1)))
  have hnn1 : 0 ≤ nn1 :=
    mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
  let nn2 : ℝ := yNorm D (fk k.1) * yNorm D (dyFun (fk l.1)) * ySupNorm D (φk (k.1 - l.1))
  have hnn2 : 0 ≤ nn2 :=
    mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
  have hm1 : |(k.1 : ℝ)| ^ (2 * m) * (|(l.1 : ℝ)| * yNorm D (fk k.1) * yNorm D (fk l.1) *
        ySupNorm D (dyFun (φk (k.1 - l.1)))) ≤
      (3 / 2 : ℝ) ^ m * (|(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ (m + 1) * yNorm D (fk k.1) *
        yNorm D (fk l.1) * (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) *
          ySupNorm D (dyFun (φk (k.1 - l.1))))) +
      (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * (|(k.1 : ℝ)| ^ m *
        (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * yNorm D (fk l.1)) *
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (fk k.1) *
        ySupNorm D (dyFun (φk (k.1 - l.1)))) :=
    le_add_of_inFreq k.2 l.2 hkl
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (fun h ↦ by
        have hs := h.rpow_split_le (p₁ := m) (p₂ := m) (by linarith)
        rw [show m + m = 2 * m by ring] at hs
        have hl1 : |(l.1 : ℝ)| ^ m * |(l.1 : ℝ)| = |(l.1 : ℝ)| ^ (m + 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one |(l.1 : ℝ)|]
          rw [← Real.rpow_add hl0]
        have hkl34 := one_le_rpow_three_quarters hkl0
        calc _ = (|(k.1 : ℝ)| ^ (2 * m) * |(l.1 : ℝ)|) * (1 * nn1) := by
              dsimp [nn1]; rw [one_mul]; ring
          _ ≤ ((3 / 2 : ℝ) ^ m * (|(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ m) * |(l.1 : ℝ)|) *
                (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * nn1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hs hl0.le)
                (mul_le_mul_of_nonneg_right hkl34 hnn1) (mul_nonneg zero_le_one hnn1)
                (mul_nonneg (mul_nonneg (by positivity)
                  (mul_nonneg (Real.rpow_nonneg hk0.le _) (Real.rpow_nonneg hl0.le _))) hl0.le)
          _ = _ := by dsimp [nn1]; rw [← hl1]; ring)
      (fun h ↦ by
        have hs := h.rpow_mul_l_le (p := m) (q := m) (r := 3 / 4) (by linarith) (by norm_num)
        rw [show m + m = 2 * m by ring] at hs
        have hl1 : |(l.1 : ℝ)| = |(l.1 : ℝ)| ^ (3 / 4 : ℝ) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hl0]; norm_num
        calc _ = (|(k.1 : ℝ)| ^ (2 * m) * |(l.1 : ℝ)| ^ (3 / 4 : ℝ)) *
              (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * nn1) := by
              refine Eq.symm ?_
              calc (|(k.1 : ℝ)| ^ (2 * m) * |(l.1 : ℝ)| ^ (3 / 4 : ℝ)) *
                    (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * nn1)
                  = |(k.1 : ℝ)| ^ (2 * m) *
                      (|(l.1 : ℝ)| ^ (3 / 4 : ℝ) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ)) * nn1 := by ring
                _ = |(k.1 : ℝ)| ^ (2 * m) * |(l.1 : ℝ)| * nn1 := by rw [← hl1]
                _ = _ := by dsimp [nn1]; ring
          _ ≤ ((3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
                (|(k.1 : ℝ)| ^ m * |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ))) *
                (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * nn1) :=
              mul_le_mul_of_nonneg_right hs (mul_nonneg (Real.rpow_nonneg hl0.le _) hnn1)
          _ = _ := by dsimp [nn1]; ring)
  have hm2 : |(k.1 : ℝ)| ^ (2 * m) * (|((k.1 - l.1 : ℤ) : ℝ)| * yNorm D (fk k.1) *
        yNorm D (dyFun (fk l.1)) * ySupNorm D (φk (k.1 - l.1))) ≤
      (3 / 2 : ℝ) ^ m * (|(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ m * yNorm D (fk k.1) *
        yNorm D (dyFun (fk l.1)) * (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
      (3 : ℝ) ^ m * (|(k.1 : ℝ)| ^ m * yNorm D (dyFun (fk l.1)) *
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) * yNorm D (fk k.1) * ySupNorm D (φk (k.1 - l.1))) := by
    have hs := inFreq_rpow_split_le k.2 l.2 hkl m m (by linarith)
    rw [show m + m = 2 * m by ring] at hs
    have hkl1 : |((k.1 - l.1 : ℤ) : ℝ)| ^ m * |((k.1 - l.1 : ℤ) : ℝ)| =
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one |((k.1 - l.1 : ℤ) : ℝ)|]
      rw [← Real.rpow_add hkl_pos]
    calc _ = |(k.1 : ℝ)| ^ (2 * m) * (|((k.1 - l.1 : ℤ) : ℝ)| * nn2) := by dsimp [nn2]; ring
      _ ≤ ((3 / 2 : ℝ) ^ m * (|(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ m) +
            (3 : ℝ) ^ m * (|(k.1 : ℝ)| ^ m * |((k.1 - l.1 : ℤ) : ℝ)| ^ m)) *
            (|((k.1 - l.1 : ℤ) : ℝ)| * nn2) :=
          mul_le_mul_of_nonneg_right hs (mul_nonneg hkl_pos.le hnn2)
      _ = _ := by dsimp [nn2]; rw [← hkl1]; ring
  have habs : |(k.1 : ℝ)| ^ (2 * m - 1) *
        |yInnerRe D (fun y ↦ Complex.I * (k.1 : ℂ) * fk k.1 y) (modeAdvectTerm φk fk k.1 l.1)| ≤
      |(k.1 : ℝ)| ^ (2 * m) * (|(l.1 : ℝ)| * yNorm D (fk k.1) * yNorm D (fk l.1) *
        ySupNorm D (dyFun (φk (k.1 - l.1)))) +
      |(k.1 : ℝ)| ^ (2 * m) * (|((k.1 - l.1 : ℤ) : ℝ)| * yNorm D (fk k.1) *
        yNorm D (dyFun (fk l.1)) * ySupNorm D (φk (k.1 - l.1))) := by
    have h1 := mul_le_mul_of_nonneg_left h_abs (Real.rpow_nonneg (abs_nonneg (k.1 : ℝ)) (2 * m - 1))
    calc _ ≤ |(k.1 : ℝ)| ^ (2 * m - 1) * _ := h1
      _ = (|(k.1 : ℝ)| ^ (2 * m - 1) * |(k.1 : ℝ)|) *
            (|(l.1 : ℝ)| * yNorm D (fk k.1) * yNorm D (fk l.1) *
              ySupNorm D (dyFun (φk (k.1 - l.1)))) +
          (|(k.1 : ℝ)| ^ (2 * m - 1) * |(k.1 : ℝ)|) *
            (|((k.1 - l.1 : ℤ) : ℝ)| * yNorm D (fk k.1) * yNorm D (dyFun (fk l.1)) *
              ySupNorm D (φk (k.1 - l.1))) := by ring
      _ = _ := by rw [hkm]
  exact habs.trans (add_le_add hm1 hm2)

private theorem advect_term4_fold {ν m α D_ω E_f D_f E_f0 : ℝ}
    (hν : 0 < ν) (hm : 1 / 2 < m) (hα : 0 < α) (hDf_nn : 0 ≤ D_f)
    {u₀₁ : ℝ → ℝ} {D : VerticalDomain} :
    α ^ (-(2 / 3 : ℝ)) * ySupNorm D u₀₁ * D_f +
      Real.sqrt 2 * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω) +
      ((3 / 2 : ℝ) ^ m * (pSeriesConst m * Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω *
          Real.sqrt (2 * E_f) * Real.sqrt (α⁻¹ * D_f)) +
       (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * (pSeriesConst m * α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f *
          Real.sqrt (2 * E_f) * Real.sqrt (2 * ν ^ (-(1 / 2 : ℝ)) * D_ω)) +
      ((3 / 2 : ℝ) ^ m * (pSeriesConst m * Real.sqrt D_ω * Real.sqrt (2 * E_f) *
          Real.sqrt (α⁻¹ * D_f)) +
       (3 : ℝ) ^ m * (pSeriesConst m * α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f *
          Real.sqrt (2 * E_f) * Real.sqrt D_ω))) ≤
      advTerm4Const m * (α ^ (-(2 / 3 : ℝ)) * ySupNorm D u₀₁ * D_f +
        α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω +
        (α ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 2 : ℝ)) +
            ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω) := by
  rw [Real.sqrt_mul zero_le_two E_f, sqrt_inv_mul hα, sqrt_const_rpow_mul (by norm_num) hν.le,
    advTerm4Const_def]
  have h2rt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have h3a := rpow_three_half_le (by linarith : 0 ≤ m) le_rfl
  norm_num only
  have hp := pSeriesConst_nonneg m
  set C := 4 * (3 : ℝ) ^ m * pSeriesConst m
  have hC : 0 ≤ C := by positivity
  set X₁ := α ^ (-(2 / 3 : ℝ)) * ySupNorm D u₀₁ * D_f
  set X₂ := α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω
  set X₃ := α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω
  set X₄ := ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω
  set X₅ := ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω
  have hX₁ : 0 ≤ X₁ := mul_nonneg (mul_nonneg (by positivity) (ySupNorm_nonneg _ _)) hDf_nn
  have hX₂ : 0 ≤ X₂ := by positivity
  have hX₃ : 0 ≤ X₃ := by positivity
  have hX₄ : 0 ≤ X₄ := by positivity
  have hX₅ : 0 ≤ X₅ := by positivity
  have h11 : (3 / 2 : ℝ) ^ m * (pSeriesConst m * Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω *
      (Real.sqrt 2 * Real.sqrt E_f) * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f)) ≤
      (2 * (3 : ℝ) ^ m * pSeriesConst m) * X₄ := by
    calc _ = (3 / 2 : ℝ) ^ m * (Real.sqrt 2 * Real.sqrt 2) * pSeriesConst m * X₄ := by
          dsimp [X₄]; ring
      _ = (3 / 2 : ℝ) ^ m * 2 * pSeriesConst m * X₄ := by rw [h2rt]
      _ ≤ (3 : ℝ) ^ m * 2 * pSeriesConst m * X₄ := by gcongr
      _ = _ := by ring
  have h12 : (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
      (pSeriesConst m * α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f * (Real.sqrt 2 * Real.sqrt E_f) *
        (Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω)) ≤
      (4 * (3 : ℝ) ^ m * pSeriesConst m) * X₅ := by
    calc _ = (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.sqrt 2 * Real.sqrt 2) *
          pSeriesConst m * X₅ := by dsimp [X₅]; ring
      _ = (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * 2 * pSeriesConst m * X₅ := by rw [h2rt]
      _ ≤ (3 : ℝ) ^ m * 2 * 2 * pSeriesConst m * X₅ := by
          have := two_rpow_three_quarters_le; gcongr
      _ = _ := by ring
  have h21 : (3 / 2 : ℝ) ^ m * (pSeriesConst m * Real.sqrt D_ω * (Real.sqrt 2 * Real.sqrt E_f) *
      (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f)) ≤ (2 * (3 : ℝ) ^ m * pSeriesConst m) * X₃ := by
    calc _ = (3 / 2 : ℝ) ^ m * Real.sqrt 2 * pSeriesConst m * X₃ := by dsimp [X₃]; ring
      _ ≤ (3 : ℝ) ^ m * 2 * pSeriesConst m * X₃ := by
          have hrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have := mul_le_mul h3a hrt (by positivity) (by positivity)
          gcongr
      _ = _ := by ring
  have h22 : (3 : ℝ) ^ m * (pSeriesConst m * α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f *
      (Real.sqrt 2 * Real.sqrt E_f) * Real.sqrt D_ω) ≤ (2 * (3 : ℝ) ^ m * pSeriesConst m) * X₃ := by
    calc _ = (3 : ℝ) ^ m * Real.sqrt 2 * pSeriesConst m * X₃ := by dsimp [X₃]; ring
      _ ≤ (3 : ℝ) ^ m * 2 * pSeriesConst m * X₃ := by
          have hrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          gcongr
      _ = _ := by ring
  have hX1 : X₁ ≤ (C + Real.sqrt 2) * X₁ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    exact le_mul_of_one_le_left hX₁ (by linarith)
  have hX2 : Real.sqrt 2 * X₂ ≤ (C + Real.sqrt 2) * X₂ :=
    mul_le_mul_of_nonneg_right (by linarith) hX₂
  have hX3 : (2 * (3 : ℝ) ^ m * pSeriesConst m + 2 * (3 : ℝ) ^ m * pSeriesConst m) * X₃ ≤
      (C + Real.sqrt 2) * X₃ := by
    refine mul_le_mul_of_nonneg_right ?_ hX₃
    dsimp [C]; linarith [Real.sqrt_nonneg 2]
  have hX4 : (2 * (3 : ℝ) ^ m * pSeriesConst m) * X₄ ≤ (C + Real.sqrt 2) * X₄ := by
    refine mul_le_mul_of_nonneg_right ?_ hX₄
    dsimp [C]; linarith [mul_nonneg (Real.rpow_nonneg zero_le_three m) hp, Real.sqrt_nonneg 2]
  have hX5 : (4 * (3 : ℝ) ^ m * pSeriesConst m) * X₅ ≤ (C + Real.sqrt 2) * X₅ := by
    refine mul_le_mul_of_nonneg_right ?_ hX₅
    dsimp [C]; linarith [Real.sqrt_nonneg 2]
  calc X₁ + Real.sqrt 2 * X₂ + (_ + _ + (_ + _))
      ≤ X₁ + Real.sqrt 2 * X₂ + ((2 * (3 : ℝ) ^ m * pSeriesConst m) * X₄ +
          (4 * (3 : ℝ) ^ m * pSeriesConst m) * X₅ +
          ((2 * (3 : ℝ) ^ m * pSeriesConst m) * X₃ +
            (2 * (3 : ℝ) ^ m * pSeriesConst m) * X₃)) := by
        linarith [h11, h12, h21, h22]
    _ ≤ (C + Real.sqrt 2) * X₁ + (C + Real.sqrt 2) * X₂ +
          ((C + Real.sqrt 2) * X₄ + (C + Real.sqrt 2) * X₅ + (C + Real.sqrt 2) * X₃) := by
        linarith [hX1, hX2, hX3, hX4, hX5]
    _ = _ := by dsimp [C, X₁, X₂, X₃, X₄, X₅]; ring

/-- Generic estimate for `I₄` / `J₁₀`: `∑ |k|^{2m} |modeAdvectInnerTerm4|`. -/
theorem advect_term4_bound {D : VerticalDomain} {ν μ m δ₀ t α E_ω D_ω E_f D_f E_f0 : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (ht : 0 ≤ t)
    (hα : 0 < α) (hκα : kappaMin ν μ ≤ α)
    {u₀₁ f₀ : ℝ → ℝ} {ωk φk fk : ℤ → ℝ → ℂ}
    (hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k)) (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hreg_f : ∀ k ≠ 0, ModeProfileRegular D (fk k))
    (hlap : ∀ k ≠ 0, ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ))
    (hu₀₁_top : MemLp (fun y : ℝ ↦ (u₀₁ y : ℂ)) ⊤ D.measure)
    (hfk0 : fk 0 = fun y ↦ (f₀ y : ℂ)) (hreg_f0 : ZeroModeRegular D f₀)
    (hadv : ∀ k ≠ 0, ∀ ψ : ℝ → ℂ, MemLp ψ 2 D.measure →
      Summable (fun l : ℤ ↦ |yInnerRe D ψ (modeAdvectTerm φk fk k l)|) ∧
      yInnerRe D ψ (modeAdvect φk fk k) = ∑' l : ℤ, yInnerRe D ψ (modeAdvectTerm φk fk k l))
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1))
    (hEω_le : nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk ≤ E_ω)
    (hDω_le : nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk ≤ D_ω)
    (hEf0_bound : ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (fk k)) (2 * E_f))
    (hsum_Df : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D α k.1 (fk k.1))
    (hDf_le : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D α k.1 (fk k.1) ≤ D_f)
    (hEf0_dy : yNorm D (dyFun f₀) ≤ Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f0) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm4 D k.1 (fk k.1) (modeAdvect φk fk k.1)|) ∧
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm4 D k.1 (fk k.1) (modeAdvect φk fk k.1)| ≤
      advTerm4Const m * (α ^ (-(2 / 3 : ℝ)) * ySupNorm D u₀₁ * D_f +
        α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω +
        (α ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 2 : ℝ)) +
            ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω) := by
  have hDf_nn : 0 ≤ D_f := (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (modeThetaDissipation_nonneg hα.le _ _))).trans hDf_le
  have hS2 := stream_l2_bounds hν hμ hreg_ω hreg_φ hlap hsum_Dω hEω_le hDω_le
  have hS1 := stream_l1_bounds hm hν hμ hreg_ω hreg_φ hlap hsum_Dω hEω_le hDω_le
  have hD2 := theta_diss_l2_bounds hα hκα hsum_Df hDf_le
  have hD1 := theta_diss_l1_bounds hm hα hκα hsum_Df hDf_le
  have hEf_sq := expModeBound_sq_yNorm hEf0_bound
  have hfk_0 := expModeBound_sq_yNorm hD2.1.1
  have hfk_1 := expModeBound_sq_yNorm hD2.1.2.2.2.2
  have hdyf_0 := expModeBound_sq_yNorm hD2.2.1.1
  have hS_dyφ := hS2.2.1
  have hφ_1 := expModeBound_mul_abs hS2.1
  let ψ : ℤ → ℝ → ℂ := fun k y ↦ Complex.I * (k : ℂ) * fk k y
  have hψ_mem : ∀ k ≠ 0, MemLp (ψ k) 2 D.measure := fun k hk ↦ (hreg_f k hk).memLp_g.const_mul _
  have hb_diag : ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ (2 * m - 1) * 1 *
      |yInnerRe D (ψ k.1) (modeAdvectTerm φk fk k.1 k.1)|)
      (α ^ (-(2 / 3 : ℝ)) * ySupNorm D u₀₁ * D_f) := by
    have hb_k1 := expNZBound_const_mul (ySupNorm_nonneg D u₀₁) hD2.1.2.2.1
    refine expNZBound_mono (fun k ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun k ↦ ?_) ?_
      ⟨hb_k1.1, hb_k1.2⟩
    · have h0 := abs_yInnerRe_I4_kk_le hdy_φ0 hu₀₁_top k.1 (hreg_f k.1 k.2)
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hr : |(k.1 : ℝ)| ^ (2 * m - 1) * (k.1 : ℝ) ^ 2 = |(k.1 : ℝ)| ^ (2 * m + 1) := by
        rw [← sq_abs (k.1 : ℝ), ← Real.rpow_two, ← Real.rpow_add hk0]; congr 1; ring
      calc _ ≤ |(k.1 : ℝ)| ^ (2 * m - 1) * ((k.1 : ℝ) ^ 2 * ySupNorm D u₀₁ *
            yNormSq D (fk k.1)) := by rw [mul_one]; gcongr
        _ = ySupNorm D u₀₁ * ((|(k.1 : ℝ)| ^ (2 * m - 1) * (k.1 : ℝ) ^ 2) *
              yNormSq D (fk k.1)) := by ring
        _ = _ := by rw [hr]
    · ring_nf; exact le_rfl
  have hb_zero : ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ (2 * m - 1) * 1 *
      |yInnerRe D (ψ k.1) (modeAdvectTerm φk fk k.1 0)|)
      (Real.sqrt 2 * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω)) := by
    have hcs := cs_exp_rpow (r₁ := 2 * m) (r₂ := 2 * m) (p₁ := m) (p₂ := m) (p := 2 * m)
      rfl rfl (by ring) (fun k ↦ yNorm_nonneg D (fk k))
      (fun k ↦ mul_nonneg (abs_nonneg _) (ySupNorm_nonneg D (φk k))) hfk_0 hφ_1
    refine expNZBound_mono (fun k ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun k ↦ ?_) ?_
      (expNZBound_const_mul (yNorm_nonneg D (dyFun f₀)) hcs)
    · have h0 := abs_yInnerRe_I4_k0_le hfk0 k.1 (hreg_f k.1 k.2) (hreg_φ k.1 k.2) hreg_f0.memLp_dy
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hr : |(k.1 : ℝ)| ^ (2 * m - 1) * (k.1 : ℝ) ^ 2 = |(k.1 : ℝ)| ^ (2 * m + 1) := by
        rw [← sq_abs (k.1 : ℝ), ← Real.rpow_two, ← Real.rpow_add hk0]; congr 1; ring
      calc _ ≤ |(k.1 : ℝ)| ^ (2 * m - 1) * ((k.1 : ℝ) ^ 2 * yNorm D (fk k.1) *
            ySupNorm D (φk k.1) * yNorm D (dyFun f₀)) := by rw [mul_one]; gcongr
        _ = yNorm D (dyFun f₀) * ((|(k.1 : ℝ)| ^ (2 * m - 1) * (k.1 : ℝ) ^ 2) *
              (yNorm D (fk k.1) * ySupNorm D (φk k.1))) := by ring
        _ = yNorm D (dyFun f₀) * (|(k.1 : ℝ)| ^ (2 * m) *
              (yNorm D (fk k.1) * (|(k.1 : ℝ)| * ySupNorm D (φk k.1)))) := by
            rw [hr, Real.rpow_add hk0, Real.rpow_one]; ring
    · rw [sqrt_rpow_mul hα.le]
      have hαh : α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 2 : ℝ) / 2) = α ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hα]; congr 1; norm_num
      calc yNorm D (dyFun f₀) * (α ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_f * Real.sqrt D_ω)
          ≤ (Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f0) *
              (α ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_f * Real.sqrt D_ω) := by gcongr
        _ = Real.sqrt 2 * ((α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 2 : ℝ) / 2)) *
              Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω) := by ring
        _ = _ := by rw [hαh]
  have hy11 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ (3 / 2 : ℝ) ^ m) (p₁ := m) (p₂ := m + 1) rfl (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun r ↦ mul_nonneg (by positivity) (ySupNorm_nonneg D (dyFun (φk r)))) hEf_sq hfk_1 hS1.2.1
  have hy12 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ)) (p₁ := m) (p₃ := m + 3 / 4) rfl
    (by ring) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ mul_nonneg (by positivity) (yNorm_nonneg _ _)) (fun _ ↦ ySupNorm_nonneg _ _)
    hEf_sq hD1.2.1 hS_dyφ
  have hy21 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ (3 / 2 : ℝ) ^ m) (p₁ := m) (p₂ := m) rfl rfl
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun r ↦ mul_nonneg (abs_nonneg _) (ySupNorm_nonneg D (φk r))) hEf_sq hdyf_0 hS1.1
  have hy22 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ (3 : ℝ) ^ m) (p₁ := m) (p₃ := m + 1) rfl (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ ySupNorm_nonneg _ _)
    hEf_sq hD1.2.2.2.2.1 hS2.1
  have hy_all := expNZBound_tsum_add (expNZBound_tsum_add hy11 hy12) (expNZBound_tsum_add hy21 hy22)
  have hmain := expNZBound_of_intSeries (p := 2 * m - 1)
    (T_abs := fun k ↦ |(k : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm4 D k (fk k) (modeAdvect φk fk k)|)
    (c := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun k ↦ by
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      rw [modeAdvectInnerTerm4_def, abs_mul, abs_inv, abs_abs, one_mul,
        ← mul_assoc, ← Real.rpow_neg_one |(k.1 : ℝ)|, ← Real.rpow_add hk0,
        show 2 * m + -1 = 2 * m - 1 by ring, (hadv k.1 k.2 (ψ k.1) (hψ_mem k.1 k.2)).2])
    (fun k hk ↦ (hadv k hk (ψ k) (hψ_mem k hk)).1)
    (fun k ↦ le_rfl) (fun k ↦ le_rfl)
    (fun k l hkl ↦ advect_term4_ptwise hm hreg_φ hreg_f hkl)
    (fun k ↦ by simp only [ite_true, mul_zero, add_zero, le_refl]) hy_all.1 hb_diag hb_zero hy_all.2
  exact ⟨hmain.1, hmain.2.trans (advect_term4_fold hν hm hα hDf_nn)⟩

end Papers.arxiv_2610_07598
