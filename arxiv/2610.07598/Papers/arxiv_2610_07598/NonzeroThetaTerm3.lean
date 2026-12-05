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
# Generic Third Advective Estimate (`advect_term3_bound`, `I₃` / `J₉`)

Generic parametric estimate `advect_term3_bound` (`I₃` / `J₉`) for `modeAdvectInnerTerm3` in
Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), Section 4, under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 4 (`\eqref{I3}`–`\eqref{i3}`, `\eqref{j9}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

/-! ### 1. Inner-Product Bounds for `I₃` / `J₉` -/

theorem abs_yInnerRe_I3_kk_le {D : VerticalDomain} {u₀₁ : ℝ → ℝ} {φk fk : ℤ → ℝ → ℂ}
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ))
    (hu₀₁_top : MemLp (fun y : ℝ ↦ (u₀₁ y : ℂ)) ⊤ D.measure) (k : ℤ)
    (hfk : ModeProfileRegular D (fk k)) :
    |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (fk k) y)
        (modeAdvectTerm φk fk k k)| ≤
      (k : ℝ) ^ 2 * ySupNorm D u₀₁ *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk k) y) * yNorm D (fk k) := by
  have h1 := yInnerRe_congr_domainSet (D := D)
    (f₁ := fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (fk k) y)
    (f₂ := fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun (fk k) y))
    (g₁ := modeAdvectTerm φk fk k k)
    (g₂ := fun y : ℝ ↦ (Complex.I * (k : ℂ) * (u₀₁ y : ℂ)) * fk k y)
    (fun _ _ ↦ by ring) fun y hy ↦ by rw [modeAdvectTerm_kk_eq hdy_φ0 k hy]; ring
  rw [h1]
  have hmem : MemLp (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun (fk k) y)) 2 D.measure :=
    hfk.memLp_y_dy.const_mul (Complex.I * (k : ℂ))
  have hb := abs_yInnerRe_mul_right_le (hu₀₁_top.const_mul (Complex.I * (k : ℂ))) hmem hfk.memLp_g
  rw [ySupNorm_const_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, ySupNorm_ofReal,
    yNorm_I_mul_intCast] at hb
  refine hb.trans_eq ?_
  calc |(k : ℝ)| * ySupNorm D u₀₁ * (|(k : ℝ)| * yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k) y)) *
        yNorm D (fk k)
      = (|(k : ℝ)| * |(k : ℝ)|) * ySupNorm D u₀₁ *
          yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k) y) * yNorm D (fk k) := by ring
    _ = _ := by rw [← sq, sq_abs]

theorem abs_yInnerRe_I3_k0_le {D : VerticalDomain} {f₀ : ℝ → ℝ} {φk fk : ℤ → ℝ → ℂ}
    (hfk0 : fk 0 = fun y ↦ (f₀ y : ℂ)) (k : ℤ) (hfk : ModeProfileRegular D (fk k))
    (hφ : ModeProfileRegular D (φk k)) (hf0 : MemLp (dyFun f₀) 2 D.measure) :
    |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (fk k) y)
        (modeAdvectTerm φk fk k 0)| ≤
      (k : ℝ) ^ 2 * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk k) y) *
        ySupNorm D (φk k) * yNorm D (dyFun f₀) := by
  have hrew : (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (fk k) y) =
      fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun (fk k) y) := funext fun _ ↦ by ring
  rw [hrew]
  have hmem : MemLp (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun (fk k) y)) 2 D.measure :=
    hfk.memLp_y_dy.const_mul (Complex.I * (k : ℂ))
  have hb := abs_yInnerRe_modeAdvectTerm_k0_le hfk0 k hmem (memLp_top_of_reg hφ) hf0
  rw [yNorm_I_mul_intCast] at hb
  refine hb.trans_eq ?_
  calc |(k : ℝ)| * (|(k : ℝ)| * yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k) y)) *
        ySupNorm D (φk k) * yNorm D (dyFun f₀)
      = (|(k : ℝ)| * |(k : ℝ)|) * yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k) y) *
          ySupNorm D (φk k) * yNorm D (dyFun f₀) := by ring
    _ = _ := by rw [← sq, sq_abs]

theorem abs_yInnerRe_I3_nz_le {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ} {k l : ℤ}
    (hφ : ModeProfileRegular D (φk (k - l))) (hfl : ModeProfileRegular D (fk l))
    (hfk : ModeProfileRegular D (fk k)) :
    |yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (fk k) y)
        (modeAdvectTerm φk fk k l)| ≤
      |(k : ℝ)| * (|(l : ℝ)| * yNorm D (dyFun (fk k)) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l y) * ySupNorm D (dyFun (φk (k - l))) +
        |((k - l : ℤ) : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk k) y) *
          yNorm D (dyFun (fk l)) * ySupNorm D (φk (k - l))) := by
  have hφ_top := memLp_top_of_reg hφ
  have hdφ_top := memLp_top_dy_of_reg hφ
  have hrew : (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (fk k) y) =
      fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun (fk k) y) := funext fun _ ↦ by ring
  have hmem_l : MemLp (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun (fk k) y)) 2 D.measure :=
    hfk.memLp_y_dy.const_mul (Complex.I * (k : ℂ))
  have hT1 : MemLp (fun y : ℝ ↦
      (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y) 2 D.measure :=
    memLp_mul_top_left (hφ_top.const_mul _) hfl.memLp_dy
  have hT2 : MemLp (fun y : ℝ ↦
      dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y)) 2 D.measure :=
    memLp_mul_top_left hdφ_top (hfl.memLp_g.const_mul _)
  rw [hrew, show modeAdvectTerm φk fk k l = fun y ↦
      (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y -
        dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y) from
      funext (modeAdvectTerm_eq_sub φk fk k l), yInnerRe_sub_right hmem_l hT1 hT2]
  have hb1 := abs_yInnerRe_mul_right_le (hφ_top.const_mul (Complex.I * ((k - l : ℤ) : ℂ)))
    hmem_l hfl.memLp_dy
  rw [ySupNorm_const_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    yNorm_I_mul_intCast] at hb1
  have hshift : yInnerRe D (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun (fk k) y))
      (fun y : ℝ ↦ dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y)) =
      yInnerRe D (fun y : ℝ ↦ Complex.I * (k : ℂ) * dyFun (fk k) y)
        (fun y : ℝ ↦ dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * ((y : ℂ) * fk l y))) := by
    rw [show (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun (fk k) y)) =
      fun y : ℝ ↦ (y : ℂ) * (Complex.I * (k : ℂ) * dyFun (fk k) y) from funext fun _ ↦ by ring,
      yInnerRe_y_mul_left,
      show (fun y : ℝ ↦ (y : ℂ) * (dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y))) =
      fun y : ℝ ↦ dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * ((y : ℂ) * fk l y)) from
      funext fun _ ↦ by ring]
  have hb2 : |yInnerRe D (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun (fk k) y))
      (fun y : ℝ ↦ dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y))| ≤
      |(k : ℝ)| * |(l : ℝ)| * yNorm D (dyFun (fk k)) *
        yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l y) * ySupNorm D (dyFun (φk (k - l))) := by
    rw [hshift]
    have hmul := abs_yInnerRe_mul_right_le hdφ_top (hfk.memLp_dy.const_mul (Complex.I * (k : ℂ)))
      (hfl.memLp_y_g.const_mul (Complex.I * (l : ℂ)))
    rw [yNorm_I_mul_intCast, yNorm_I_mul_intCast] at hmul
    exact hmul.trans_eq (by ring)
  exact (abs_sub _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

/-! ### 2. Generic Third Advective Estimate (`advect_term3_bound`, `I₃` / `J₉`) -/

/-- Explicit `m`-dependent constant in `advect_term3_bound`. -/
noncomputable def advTerm3Const (m : ℝ) : ℝ :=
  128 * (3 : ℝ) ^ m * pSeriesConst m + 1

theorem advTerm3Const_def (m : ℝ) :
    advTerm3Const m = 128 * (3 : ℝ) ^ m * pSeriesConst m + 1 := by rfl

theorem advTerm3Const_pos (m : ℝ) : 0 < advTerm3Const m := by
  rw [advTerm3Const_def]; have := pSeriesConst_nonneg m; positivity

private theorem max_rpow_le_two_mul_three {m : ℝ} (hm : 1 / 2 < m) :
    max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ)) ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) ≤ 2 * (3 : ℝ) ^ m := by
  refine max_le ?_ ?_
  · by_cases h0 : 0 ≤ m - 3 / 4
    · exact (rpow_three_half_le h0 (by linarith : m - 3 / 4 ≤ m)).trans
        (by linarith [Real.rpow_nonneg zero_le_three m])
    · have : (3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (le_of_not_ge h0)
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ m := Real.one_le_rpow (by norm_num) (by linarith)
      linarith
  · by_cases h0 : 0 ≤ m - 3 / 4
    · have h1 : (2 : ℝ) ^ (-(m - 3 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr h0)
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ m := Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    · have hle : -(m - 3 / 4 : ℝ) ≤ 1 := by linarith
      have h2 : (2 : ℝ) ^ (-(m - 3 / 4 : ℝ)) ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hle
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ m := Real.one_le_rpow (by norm_num) (by linarith)
      linarith

private theorem advect_term3_ptwise {D : VerticalDomain} {m : ℝ} (hm : 1 / 2 < m)
    {φk fk : ℤ → ℝ → ℂ} (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hreg_f : ∀ k ≠ 0, ModeProfileRegular D (fk k)) {k l : {k : ℤ // k ≠ 0}} (hkl : k.1 ≠ l.1) :
    |(k.1 : ℝ)| ^ (2 * m - 1) * 1 *
        |yInnerRe D (fun y ↦ Complex.I * (k.1 : ℂ) * (y : ℂ) * dyFun (fk k.1) y)
          (modeAdvectTerm φk fk k.1 l.1)| ≤
      (max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ)) ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
          yNorm D (dyFun (fk k.1)) * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l.1 y) *
          (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (dyFun (φk (k.1 - l.1))))) +
       (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ m *
          (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * yNorm D (fun y : ℝ ↦ (y : ℂ) * fk l.1 y)) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (dyFun (fk k.1)) *
          ySupNorm D (dyFun (φk (k.1 - l.1))))) +
      ((3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk k.1) y) * yNorm D (dyFun (fk l.1)) *
          (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
       (3 : ℝ) ^ (m - 1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * yNorm D (dyFun (fk l.1)) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) *
          yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk k.1) y) * ySupNorm D (φk (k.1 - l.1)))) := by
  simp only [hkl, ite_false, mul_one]
  have hkl0 : k.1 - l.1 ≠ 0 := sub_ne_zero.mpr hkl
  have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
  have hl0 : 0 < |(l.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr l.2)
  have hkl_pos : 0 < |((k.1 - l.1 : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hkl0)
  have h_abs := abs_yInnerRe_I3_nz_le (hreg_φ (k.1 - l.1) hkl0) (hreg_f l.1 l.2)
    (hreg_f k.1 k.2)
  have hkm : |(k.1 : ℝ)| ^ (2 * m - 1) * |(k.1 : ℝ)| = |(k.1 : ℝ)| ^ (2 * m) := by
    conv_lhs => rhs; rw [← Real.rpow_one |(k.1 : ℝ)|]
    rw [← Real.rpow_add hk0]; ring_nf
  let nn1 : ℝ := yNorm D (dyFun (fk k.1)) * yNorm D (fun y ↦ (y : ℂ) * fk l.1 y) *
    ySupNorm D (dyFun (φk (k.1 - l.1)))
  have hnn1 : 0 ≤ nn1 :=
    mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
  let nn2 : ℝ := yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k.1) y) * yNorm D (dyFun (fk l.1)) *
    ySupNorm D (φk (k.1 - l.1))
  have hnn2 : 0 ≤ nn2 :=
    mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
  have hm1 : |(k.1 : ℝ)| ^ (2 * m) * (|(l.1 : ℝ)| * yNorm D (dyFun (fk k.1)) *
        yNorm D (fun y ↦ (y : ℂ) * fk l.1 y) * ySupNorm D (dyFun (φk (k.1 - l.1)))) ≤
      max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ)) ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) *
        (|(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
          yNorm D (dyFun (fk k.1)) * yNorm D (fun y ↦ (y : ℂ) * fk l.1 y) *
          (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (dyFun (φk (k.1 - l.1))))) +
      (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * (|(k.1 : ℝ)| ^ m *
        (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * yNorm D (fun y ↦ (y : ℂ) * fk l.1 y)) *
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (dyFun (fk k.1)) *
        ySupNorm D (dyFun (φk (k.1 - l.1)))) :=
    le_add_of_inFreq k.2 l.2 hkl
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (fun h ↦ by
        have hle := h.rpow_le (m - 3 / 4)
        have hk_sp : |(k.1 : ℝ)| ^ (2 * m) =
            |(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * |(k.1 : ℝ)| ^ (m - 3 / 4 : ℝ) := by
          rw [← Real.rpow_add hk0]; congr 1; ring
        have hl_sp : |(l.1 : ℝ)| ^ (m - 3 / 4 : ℝ) * |(l.1 : ℝ)| =
            |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one |(l.1 : ℝ)|]
          rw [← Real.rpow_add hl0]; congr 1; ring
        have hs1 : |(k.1 : ℝ)| ^ (2 * m) * |(l.1 : ℝ)| ≤
            max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ)) ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) *
              (|(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ)) := by
          rw [hk_sp]
          calc |(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * |(k.1 : ℝ)| ^ (m - 3 / 4 : ℝ) * |(l.1 : ℝ)|
              ≤ |(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * (max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ))
                  ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) * |(l.1 : ℝ)| ^ (m - 3 / 4 : ℝ)) *
                  |(l.1 : ℝ)| := by gcongr
            _ = _ := by rw [← hl_sp]; ring
        have hkl34 := one_le_rpow_three_quarters hkl0
        calc _ = (|(k.1 : ℝ)| ^ (2 * m) * |(l.1 : ℝ)|) * (1 * nn1) := by
              dsimp [nn1]; rw [one_mul]; ring
          _ ≤ (max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ)) ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) *
                (|(k.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m + 1 / 4 : ℝ))) *
                (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * nn1) :=
              mul_le_mul hs1 (mul_le_mul_of_nonneg_right hkl34 hnn1)
                (mul_nonneg zero_le_one hnn1)
                (mul_nonneg (le_max_of_le_left (by positivity))
                  (mul_nonneg (Real.rpow_nonneg hk0.le _) (Real.rpow_nonneg hl0.le _)))
          _ = _ := by dsimp [nn1]; ring)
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
  have hm2 : |(k.1 : ℝ)| ^ (2 * m) * (|((k.1 - l.1 : ℤ) : ℝ)| *
        yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k.1) y) * yNorm D (dyFun (fk l.1)) *
        ySupNorm D (φk (k.1 - l.1))) ≤
      (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
        |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ) * yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k.1) y) *
        yNorm D (dyFun (fk l.1)) * (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
      (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * yNorm D (dyFun (fk l.1)) *
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) *
        yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k.1) y) * ySupNorm D (φk (k.1 - l.1))) := by
    have hs := inFreq_rpow_split_le k.2 l.2 hkl (m + 1 / 4) (m - 1 / 4) (by linarith)
    rw [show m + 1 / 4 + (m - 1 / 4) = 2 * m by ring] at hs
    have hklm : |((k.1 - l.1 : ℤ) : ℝ)| ^ (m - 1 / 4 : ℝ) * |((k.1 - l.1 : ℤ) : ℝ)| =
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one |((k.1 - l.1 : ℤ) : ℝ)|]
      rw [← Real.rpow_add hkl_pos]; congr 1; ring
    calc _ = |(k.1 : ℝ)| ^ (2 * m) * (|((k.1 - l.1 : ℤ) : ℝ)| * nn2) := by dsimp [nn2]; ring
      _ ≤ ((3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
            (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ)) +
            (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ) *
              |((k.1 - l.1 : ℤ) : ℝ)| ^ (m - 1 / 4 : ℝ))) *
            (|((k.1 - l.1 : ℤ) : ℝ)| * nn2) :=
          mul_le_mul_of_nonneg_right hs (mul_nonneg hkl_pos.le hnn2)
      _ = _ := by dsimp [nn2]; rw [← hklm]; ring
  have habs : |(k.1 : ℝ)| ^ (2 * m - 1) *
        |yInnerRe D (fun y ↦ Complex.I * (k.1 : ℂ) * (y : ℂ) * dyFun (fk k.1) y)
          (modeAdvectTerm φk fk k.1 l.1)| ≤
      |(k.1 : ℝ)| ^ (2 * m) * (|(l.1 : ℝ)| * yNorm D (dyFun (fk k.1)) *
        yNorm D (fun y ↦ (y : ℂ) * fk l.1 y) * ySupNorm D (dyFun (φk (k.1 - l.1)))) +
      |(k.1 : ℝ)| ^ (2 * m) * (|((k.1 - l.1 : ℤ) : ℝ)| *
        yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k.1) y) * yNorm D (dyFun (fk l.1)) *
        ySupNorm D (φk (k.1 - l.1))) := by
    have h1 := mul_le_mul_of_nonneg_left h_abs (Real.rpow_nonneg (abs_nonneg (k.1 : ℝ)) (2 * m - 1))
    calc _ ≤ |(k.1 : ℝ)| ^ (2 * m - 1) * _ := h1
      _ = (|(k.1 : ℝ)| ^ (2 * m - 1) * |(k.1 : ℝ)|) *
            (|(l.1 : ℝ)| * yNorm D (dyFun (fk k.1)) * yNorm D (fun y ↦ (y : ℂ) * fk l.1 y) *
              ySupNorm D (dyFun (φk (k.1 - l.1)))) +
          (|(k.1 : ℝ)| ^ (2 * m - 1) * |(k.1 : ℝ)|) *
            (|((k.1 - l.1 : ℤ) : ℝ)| * yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k.1) y) *
              yNorm D (dyFun (fk l.1)) * ySupNorm D (φk (k.1 - l.1))) := by ring
      _ = _ := by rw [hkm]
  exact habs.trans (add_le_add hm1 hm2)

private theorem advect_term3_fold {ν m α E_ω D_ω E_f D_f D_f0 : ℝ}
    (hν : 0 < ν) (hm : 1 / 2 < m) (hα : 0 < α) (hDf_nn : 0 ≤ D_f)
    {u₀₁ : ℝ → ℝ} {D : VerticalDomain} :
    α ^ (-(2 / 3 : ℝ)) * ySupNorm D u₀₁ * D_f +
      ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_f * Real.sqrt D_f0 +
      (max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ)) ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) *
        (pSeriesConst m * Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω *
          Real.sqrt (α ^ (-(3 / 2 : ℝ)) * D_f) *
          Real.sqrt ((2 : ℝ) ^ 11 * α ^ (1 / 2 : ℝ) * E_f)) +
       (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
        (pSeriesConst m * 32 * Real.sqrt 2 * α ^ (1 / 4 : ℝ) * Real.sqrt E_f *
          Real.sqrt (α⁻¹ * D_f) * Real.sqrt (2 * ν ^ (-(1 / 2 : ℝ)) * D_ω)) +
      ((3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
        (pSeriesConst m * Real.sqrt D_ω * Real.sqrt (α ^ (-(1 / 2 : ℝ)) * D_f) *
          Real.sqrt ((2 : ℝ) ^ 9 * α ^ (-(1 / 2 : ℝ)) * E_f)) +
       (3 : ℝ) ^ (m - 1 / 4 : ℝ) *
        (pSeriesConst m * α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f *
          Real.sqrt (α ^ (-(1 / 2 : ℝ)) * D_f) *
          Real.sqrt ((1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) * E_ω)))) ≤
      advTerm3Const m * (α ^ (-(2 / 3 : ℝ)) * ySupNorm D u₀₁ * D_f +
        ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_f * Real.sqrt D_f0 +
        (α ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 2 : ℝ)) +
            ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω +
        ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_f) := by
  rw [sqrt_const_rpow_mul (by norm_num) hα.le, sqrt_const_rpow_mul (by norm_num) hα.le,
    sqrt_const_rpow_mul (by norm_num) hν.le, sqrt_const_rpow_mul (by norm_num) hν.le,
    sqrt_rpow_mul hα.le, sqrt_rpow_mul hα.le, sqrt_inv_mul hα, advTerm3Const_def]
  have h512 : Real.sqrt ((2 : ℝ) ^ 9) = 16 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 9 = 16 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2048 : Real.sqrt ((2 : ℝ) ^ 11) = 32 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 11 = 32 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2rt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have h12_1 : Real.sqrt (1 / 2 : ℝ) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
  have h3a := max_rpow_le_two_mul_three hm
  have h3b := rpow_three_half_le (by linarith : 0 ≤ m - 1 / 4) (by linarith : m - 1 / 4 ≤ m)
  have h3c := rpow_three_exp_le (by linarith : 0 ≤ m - 1 / 4) (by linarith : m - 1 / 4 ≤ m)
  rw [h512, h2048]
  norm_num only
  have hp := pSeriesConst_nonneg m
  set C := 128 * (3 : ℝ) ^ m * pSeriesConst m
  have hC : 0 ≤ C := by positivity
  set X₁ := α ^ (-(2 / 3 : ℝ)) * ySupNorm D u₀₁ * D_f
  set X₂ := ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_f * Real.sqrt D_f0
  set X₃ := α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω
  set X₄ := ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω
  set X₅ := ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω
  set X₆ := ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_f
  have hX₁ : 0 ≤ X₁ := mul_nonneg (mul_nonneg (by positivity) (ySupNorm_nonneg _ _)) hDf_nn
  have hX₂ : 0 ≤ X₂ := by positivity
  have hX₃ : 0 ≤ X₃ := by positivity
  have hX₄ : 0 ≤ X₄ := by positivity
  have hX₅ : 0 ≤ X₅ := by positivity
  have hX₆ : 0 ≤ X₆ := by positivity
  have h11 : max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ)) ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) *
      (pSeriesConst m * Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω *
        (α ^ (-(3 / 4 : ℝ)) * Real.sqrt D_f) *
        (32 * Real.sqrt 2 * α ^ (1 / 4 : ℝ) * Real.sqrt E_f)) ≤ C * X₄ := by
    calc _ = max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ)) ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) *
          (32 * (Real.sqrt 2 * Real.sqrt 2)) * pSeriesConst m *
          (ν ^ (-(1 / 4 : ℝ)) * (α ^ (-(3 / 4 : ℝ)) * α ^ (1 / 4 : ℝ)) *
            Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω) := by ring
      _ = max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ)) ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) * 64 *
            pSeriesConst m * X₄ := by
          have hαh : α ^ (-(3 / 4 : ℝ)) * α ^ (1 / 4 : ℝ) = α ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hα]; norm_num
          rw [h2rt, hαh]; norm_num only; dsimp [X₄]
      _ ≤ (2 * (3 : ℝ) ^ m) * 64 * pSeriesConst m * X₄ := by gcongr
      _ = C * X₄ := by dsimp [C]; ring
  have h12 : (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) *
      (pSeriesConst m * 32 * Real.sqrt 2 * α ^ (1 / 4 : ℝ) * Real.sqrt E_f *
        (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f) * (Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω)) ≤
      C * X₅ := by
    calc _ = (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * (32 * (Real.sqrt 2 * Real.sqrt 2)) *
          pSeriesConst m * (ν ^ (-(1 / 4 : ℝ)) * (α ^ (1 / 4 : ℝ) * α ^ (-(1 / 2 : ℝ))) *
            Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω) := by ring
      _ = (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ) * 64 * pSeriesConst m * X₅ := by
          have hαq : α ^ (1 / 4 : ℝ) * α ^ (-(1 / 2 : ℝ)) = α ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hα]; norm_num
          rw [h2rt, hαq]; norm_num only; dsimp [X₅]
      _ ≤ (3 : ℝ) ^ m * 2 * 64 * pSeriesConst m * X₅ := by
          have := two_rpow_three_quarters_le; gcongr
      _ = C * X₅ := by dsimp [C]; ring
  have h21 : (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) * (pSeriesConst m * Real.sqrt D_ω *
        (α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f) *
        (16 * Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f)) ≤ C * X₃ := by
    calc _ = (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) * (16 * Real.sqrt 2) * pSeriesConst m *
          ((α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) * Real.sqrt E_f * Real.sqrt D_f *
            Real.sqrt D_ω) := by ring
      _ = (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) * (16 * Real.sqrt 2) * pSeriesConst m * X₃ := by
          have hαh : α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) = α ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hα]; norm_num
          rw [hαh]
      _ ≤ (3 : ℝ) ^ m * 128 * pSeriesConst m * X₃ := by
          have h16 : 16 * Real.sqrt 2 ≤ 128 := by
            have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            linarith
          have := mul_le_mul h3b h16 (by positivity) (by positivity)
          gcongr
      _ = C * X₃ := by dsimp [C]; ring
  have h22 : (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (pSeriesConst m * α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f *
        (α ^ (-(1 / 4 : ℝ)) * Real.sqrt D_f) *
        (Real.sqrt (1 / 2 : ℝ) * ν ^ (1 / 4 : ℝ) * Real.sqrt E_ω)) ≤ C * X₆ := by
    calc _ = (3 : ℝ) ^ (m - 1 / 4 : ℝ) * Real.sqrt (1 / 2 : ℝ) * pSeriesConst m *
          (ν ^ (1 / 4 : ℝ) * (α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 4 : ℝ))) * Real.sqrt E_ω *
            (Real.sqrt D_f * Real.sqrt D_f)) := by ring
      _ = (3 : ℝ) ^ (m - 1 / 4 : ℝ) * Real.sqrt (1 / 2 : ℝ) * pSeriesConst m * X₆ := by
          have hα3 : α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 4 : ℝ)) = α ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_add hα]; norm_num
          rw [hα3, Real.mul_self_sqrt hDf_nn]
      _ ≤ (3 : ℝ) ^ m * 128 * pSeriesConst m * X₆ := by
          have h128 : Real.sqrt (1 / 2 : ℝ) ≤ 128 := h12_1.trans (by norm_num)
          have := mul_le_mul h3c h128 (by positivity) (by positivity)
          gcongr
      _ = C * X₆ := by dsimp [C]; ring
  have hX1 : X₁ ≤ (C + 1) * X₁ := le_mul_of_one_le_left hX₁ (by linarith)
  have hX2 : X₂ ≤ (C + 1) * X₂ := le_mul_of_one_le_left hX₂ (by linarith)
  calc X₁ + X₂ + (_ + _ + (_ + _))
      ≤ X₁ + X₂ + (C * X₄ + C * X₅ + (C * X₃ + C * X₆)) :=
        add_le_add le_rfl (add_le_add (add_le_add h11 h12) (add_le_add h21 h22))
    _ ≤ (C + 1) * (X₁ + X₂ + (X₃ + X₄ + X₅) + X₆) := by
        linarith [mul_nonneg hC hX₁, mul_nonneg hC hX₂, hX₃, hX₄, hX₅, hX₆]
    _ = _ := by dsimp [C, X₁, X₂, X₃, X₄, X₅, X₆]; ring

/-- Generic estimate for `I₃` / `J₉`: `∑ |k|^{2m} |modeAdvectInnerTerm3|`. -/
theorem advect_term3_bound {D : VerticalDomain} {ν μ m δ₀ t α E_ω D_ω E_f D_f D_f0 : ℝ}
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
    (hDf0_dy : yNorm D (dyFun f₀) ≤ α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f0) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm3 D k.1 (fk k.1) (modeAdvect φk fk k.1)|) ∧
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm3 D k.1 (fk k.1) (modeAdvect φk fk k.1)| ≤
      advTerm3Const m * (α ^ (-(2 / 3 : ℝ)) * ySupNorm D u₀₁ * D_f +
        ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_f * Real.sqrt D_f0 +
        (α ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 2 : ℝ)) +
            ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω +
        ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * D_f) := by
  have hDf_nn : 0 ≤ D_f := (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (modeThetaDissipation_nonneg hα.le _ _))).trans hDf_le
  have hS2 := stream_l2_bounds hν hμ hreg_ω hreg_φ hlap hsum_Dω hEω_le hDω_le
  have hS1 := stream_l1_bounds hm hν hμ hreg_ω hreg_φ hlap hsum_Dω hEω_le hDω_le
  have hD2 := theta_diss_l2_bounds hα hκα hsum_Df hDf_le
  have hD1 := theta_diss_l1_bounds hm hα hκα hsum_Df hDf_le
  have hE1 := theta_energy_l1_from_bounds hm hα hEf_bounds
  have hfk_34 := expModeBound_sq_yNorm hD2.1.2.2.2.1
  have hdyf_0 := expModeBound_sq_yNorm hD2.2.1.1
  have hdyf_34 := expModeBound_sq_yNorm hD2.2.1.2.1
  have hdyf_e := expModeBound_sq_yNorm hEf_bounds.2.1
  have hyf_e := expModeBound_sq_yNorm hEf_bounds.2.2
  have hydyf := expModeBound_sq_yNorm hD2.2.2.2.2
  have hφ_34 := hS2.2.2.2
  have hS_dyφ := hS2.2.1
  let ψ : ℤ → ℝ → ℂ := fun k y ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun (fk k) y
  have hψ_mem : ∀ k ≠ 0, MemLp (ψ k) 2 D.measure := fun k hk ↦ by
    have h_eq : ψ k = fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) * dyFun (fk k) y) :=
      funext fun _ ↦ by dsimp [ψ]; ring
    rw [h_eq]
    exact (hreg_f k hk).memLp_y_dy.const_mul _
  have hb_diag : ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ (2 * m - 1) * 1 *
      |yInnerRe D (ψ k.1) (modeAdvectTerm φk fk k.1 k.1)|)
      (α ^ (-(2 / 3 : ℝ)) * ySupNorm D u₀₁ * D_f) := by
    have hcs := cs_exp_rpow (r₁ := 2 * m + 1 / 2) (r₂ := 2 * m + 3 / 2) (p₁ := m + 1 / 4)
      (p₂ := m + 3 / 4) (p := 2 * m + 1) (by ring) (by ring) (by ring)
      (fun k ↦ yNorm_nonneg D fun y : ℝ ↦ (y : ℂ) * dyFun (fk k) y)
      (fun k ↦ yNorm_nonneg D (fk k)) hydyf hfk_34
    refine expNZBound_mono (fun k ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun k ↦ ?_) ?_
      (expNZBound_const_mul (ySupNorm_nonneg D u₀₁) hcs)
    · have h0 := abs_yInnerRe_I3_kk_le hdy_φ0 hu₀₁_top k.1 (hreg_f k.1 k.2)
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hr : |(k.1 : ℝ)| ^ (2 * m - 1) * (k.1 : ℝ) ^ 2 = |(k.1 : ℝ)| ^ (2 * m + 1) := by
        rw [← sq_abs (k.1 : ℝ), ← Real.rpow_two, ← Real.rpow_add hk0]; congr 1; ring
      calc _ ≤ |(k.1 : ℝ)| ^ (2 * m - 1) * ((k.1 : ℝ) ^ 2 * ySupNorm D u₀₁ *
            yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k.1) y) * yNorm D (fk k.1)) :=
          by rw [mul_one]; gcongr
        _ = ySupNorm D u₀₁ * ((|(k.1 : ℝ)| ^ (2 * m - 1) * (k.1 : ℝ) ^ 2) *
              (yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k.1) y) * yNorm D (fk k.1))) := by ring
        _ = _ := by rw [hr]
    · rw [sqrt_rpow_mul hα.le, sqrt_rpow_mul hα.le]
      have hα_sp : α ^ (-(1 / 2 : ℝ) / 2) * α ^ (-(5 / 6 : ℝ) / 2) = α ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_add hα]; congr 1; norm_num
      exact le_of_eq <| calc ySupNorm D u₀₁ * (α ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_f *
            (α ^ (-(5 / 6 : ℝ) / 2) * Real.sqrt D_f))
          = (α ^ (-(1 / 2 : ℝ) / 2) * α ^ (-(5 / 6 : ℝ) / 2)) * ySupNorm D u₀₁ *
              (Real.sqrt D_f * Real.sqrt D_f) := by ring
        _ = _ := by rw [hα_sp, Real.mul_self_sqrt hDf_nn]
  have hb_zero : ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ (2 * m - 1) * 1 *
      |yInnerRe D (ψ k.1) (modeAdvectTerm φk fk k.1 0)|)
      (ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) * Real.sqrt E_ω * Real.sqrt D_f * Real.sqrt D_f0) := by
    have hcs := cs_exp_rpow (r₁ := 2 * m + 1 / 2) (r₂ := 2 * m + 3 / 2) (p₁ := m + 1 / 4)
      (p₂ := m + 3 / 4) (p := 2 * m + 1) (by ring) (by ring) (by ring)
      (fun k ↦ yNorm_nonneg D fun y : ℝ ↦ (y : ℂ) * dyFun (fk k) y)
      (fun k ↦ ySupNorm_nonneg D (φk k)) hydyf hφ_34
    refine expNZBound_mono (fun k ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun k ↦ ?_) ?_
      (expNZBound_const_mul (yNorm_nonneg D (dyFun f₀)) hcs)
    · have h0 := abs_yInnerRe_I3_k0_le hfk0 k.1 (hreg_f k.1 k.2) (hreg_φ k.1 k.2) hreg_f0.memLp_dy
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hr : |(k.1 : ℝ)| ^ (2 * m - 1) * (k.1 : ℝ) ^ 2 = |(k.1 : ℝ)| ^ (2 * m + 1) := by
        rw [← sq_abs (k.1 : ℝ), ← Real.rpow_two, ← Real.rpow_add hk0]; congr 1; ring
      calc _ ≤ |(k.1 : ℝ)| ^ (2 * m - 1) * ((k.1 : ℝ) ^ 2 *
            yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k.1) y) * ySupNorm D (φk k.1) *
            yNorm D (dyFun f₀)) := by rw [mul_one]; gcongr
        _ = yNorm D (dyFun f₀) * ((|(k.1 : ℝ)| ^ (2 * m - 1) * (k.1 : ℝ) ^ 2) *
              (yNorm D (fun y ↦ (y : ℂ) * dyFun (fk k.1) y) * ySupNorm D (φk k.1))) := by ring
        _ = _ := by rw [hr]
    · rw [sqrt_rpow_mul hα.le, sqrt_const_rpow_mul (by norm_num) hν.le]
      have h12 : Real.sqrt (1 / 2 : ℝ) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
      have h14 : α ^ (-(1 / 2 : ℝ) / 2) * α ^ (-(1 / 2 : ℝ)) = α ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hα]; congr 1; norm_num
      have hνq : ((1 / 2 : ℝ) / 2 : ℝ) = 1 / 4 := by norm_num
      calc yNorm D (dyFun f₀) * (α ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_f *
            (Real.sqrt (1 / 2 : ℝ) * ν ^ ((1 / 2 : ℝ) / 2) * Real.sqrt E_ω))
          ≤ (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f0) * (α ^ (-(1 / 2 : ℝ) / 2) * Real.sqrt D_f *
              (1 * ν ^ ((1 / 2 : ℝ) / 2) * Real.sqrt E_ω)) := by gcongr
        _ = ν ^ ((1 / 2 : ℝ) / 2) * (α ^ (-(1 / 2 : ℝ) / 2) * α ^ (-(1 / 2 : ℝ))) *
              Real.sqrt E_ω * Real.sqrt D_f * Real.sqrt D_f0 := by ring
        _ = _ := by rw [hνq, h14]
  have hmax_nn : 0 ≤ max ((3 / 2 : ℝ) ^ (m - 3 / 4 : ℝ)) ((2 : ℝ) ^ (-(m - 3 / 4 : ℝ))) :=
    le_max_of_le_left (by positivity)
  have hy11 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht hmax_nn
    (p₁ := m + 3 / 4) (p₂ := m + 1 / 4) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun r ↦ mul_nonneg (by positivity) (ySupNorm_nonneg D (dyFun (φk r)))) hdyf_34 hyf_e hS1.2.1
  have hy12 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ (3 : ℝ) ^ m * (2 : ℝ) ^ (3 / 4 : ℝ))
    (p₁ := m) (p₃ := m + 3 / 4) rfl (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ mul_nonneg (by positivity) (yNorm_nonneg _ _))
    (fun _ ↦ ySupNorm_nonneg _ _) hdyf_0 hE1.2.2 hS_dyφ
  have hy21 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ))
    (p₁ := m + 1 / 4) (p₂ := m - 1 / 4) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun r ↦ mul_nonneg (abs_nonneg _) (ySupNorm_nonneg D (φk r))) hydyf hdyf_e hS1.1
  have hy22 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ (3 : ℝ) ^ (m - 1 / 4 : ℝ))
    (p₁ := m + 1 / 4) (p₃ := m + 3 / 4) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun _ ↦ ySupNorm_nonneg _ _) hydyf hD1.2.2.2.2.1 hφ_34
  have hy_all := expNZBound_tsum_add (expNZBound_tsum_add hy11 hy12) (expNZBound_tsum_add hy21 hy22)
  have hmain := expNZBound_of_intSeries (p := 2 * m - 1)
    (T_abs := fun k ↦ |(k : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm3 D k (fk k) (modeAdvect φk fk k)|)
    (c := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun k ↦ by
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      rw [modeAdvectInnerTerm3_def, abs_mul, abs_inv, abs_abs, one_mul,
        ← mul_assoc, ← Real.rpow_neg_one |(k.1 : ℝ)|, ← Real.rpow_add hk0,
        show 2 * m + -1 = 2 * m - 1 by ring, (hadv k.1 k.2 (ψ k.1) (hψ_mem k.1 k.2)).2])
    (fun k hk ↦ (hadv k hk (ψ k) (hψ_mem k hk)).1)
    (fun k ↦ le_rfl) (fun k ↦ le_rfl)
    (fun k l hkl ↦ advect_term3_ptwise hm hreg_φ hreg_f hkl)
    (fun k ↦ by simp only [ite_true, mul_zero, add_zero, le_refl]) hy_all.1 hb_diag hb_zero hy_all.2
  exact ⟨hmain.1, hmain.2.trans (advect_term3_fold hν hm hα hDf_nn)⟩

end Papers.arxiv_2610_07598
