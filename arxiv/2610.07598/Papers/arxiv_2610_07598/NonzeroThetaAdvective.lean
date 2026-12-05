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

public import Papers.arxiv_2610_07598.NonzeroThetaConvective

/-!
# Generic Second Advective Estimate (`advect_term2_bound`, `I₂` / `J₈`)

Generic parametric estimate `advect_term2_bound` (`I₂` / `J₈`) and shared real-power bounds
(`rpow_three_exp_le`, `one_le_rpow_three_quarters`, `rpow_mul_inv_split`) for Nangao Zhang,
*Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), Section 4, under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 4 (`\eqref{I2}`–`\eqref{i2}`, `\eqref{j8}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

/-! ### 1. Shared Real-Power Helpers -/

theorem rpow_three_exp_le {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) :
    (3 : ℝ) ^ a ≤ (3 : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) hab

theorem two_rpow_quarter_le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)

theorem two_rpow_three_quarters_le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)

theorem sqrt_two_sqrt_two_le : Real.sqrt (2 * Real.sqrt 2) ≤ 2 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    norm_num; linarith⟩

theorem one_le_rpow_three_quarters {k : ℤ} (hk : k ≠ 0) :
    (1 : ℝ) ≤ |(k : ℝ)| ^ (3 / 4 : ℝ) :=
  Real.one_le_rpow (by exact_mod_cast Int.one_le_abs hk) (by norm_num)

theorem rpow_mul_inv_split {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x ^ a * x ^ (-a) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

/-! ### 2. Generic Second Advective Estimate (`advect_term2_bound`, `I₂` / `J₈`) -/

/-- Explicit `m`-dependent constant in `advect_term2_bound`. -/
noncomputable def advTerm2Const (m : ℝ) : ℝ :=
  128 * (3 : ℝ) ^ (m + 1) * pSeriesConst m + 2

theorem advTerm2Const_def (m : ℝ) :
    advTerm2Const m = 128 * (3 : ℝ) ^ (m + 1) * pSeriesConst m + 2 := by rfl

theorem advTerm2Const_pos (m : ℝ) : 0 < advTerm2Const m := by
  rw [advTerm2Const_def]; have := pSeriesConst_nonneg m; positivity

private theorem advect_term2_ptwise {D : VerticalDomain} {m α : ℝ} (hm : 1 / 2 < m) (hα : 0 < α)
    {φk fk : ℤ → ℝ → ℂ} (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hreg_f : ∀ k ≠ 0, ModeProfileRegular D (fk k)) {k l : {k : ℤ // k ≠ 0}} (hkl : k.1 ≠ l.1) :
    |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * α ^ (1 / 2 : ℝ) *
        |yInnerRe D (dyFun (fk k.1)) (dyFun (modeAdvectTerm φk fk k.1 l.1))| ≤
      (α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m + 3 / 4 : ℝ) *
          yNorm D (dyyFun (fk k.1)) * yNorm D (fk l.1) * ySupNorm D (dyFun (φk (k.1 - l.1)))) +
       α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) *
          (|(l.1 : ℝ)| ^ (3 / 4 : ℝ) * yNorm D (fk l.1)) * |((k.1 - l.1 : ℤ) : ℝ)| ^ m *
          yNorm D (dyyFun (fk k.1)) * ySupNorm D (dyFun (φk (k.1 - l.1))))) +
      ((α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ) *
          yNorm D (dyFun (fk k.1)) * yNorm D (dyFun (fk l.1)) *
          (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (dyFun (φk (k.1 - l.1))))) +
       α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ m *
          (|(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) * yNorm D (dyFun (fk l.1))) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (dyFun (fk k.1)) *
          ySupNorm D (dyFun (φk (k.1 - l.1))))) +
      (α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ) *
          yNorm D (dyFun (fk k.1)) * yNorm D (dyyFun (fk l.1)) *
          (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
       α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        (if k.1 = l.1 then 0 else |(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) *
          (|(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) * yNorm D (dyyFun (fk l.1))) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) * yNorm D (dyFun (fk k.1)) *
          ySupNorm D (φk (k.1 - l.1))))) := by
  simp only [hkl, ite_false]
  have hkl0 : k.1 - l.1 ≠ 0 := sub_ne_zero.mpr hkl
  have hl0 : 0 < |(l.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr l.2)
  have hkl_pos : 0 < |((k.1 - l.1 : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hkl0)
  have h_abs := abs_yInnerRe_dyFun_modeAdvectTerm_le
    (hreg_φ (k.1 - l.1) hkl0) (hreg_f l.1 l.2) (hreg_f k.1 k.2)
  let nnA : ℝ := yNorm D (dyyFun (fk k.1)) * yNorm D (fk l.1) *
    ySupNorm D (dyFun (φk (k.1 - l.1)))
  have hnnA : 0 ≤ nnA :=
    mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
  let nnB : ℝ := yNorm D (dyFun (fk k.1)) * yNorm D (dyFun (fk l.1)) *
    ySupNorm D (dyFun (φk (k.1 - l.1)))
  have hnnB : 0 ≤ nnB :=
    mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
  let nnC : ℝ := yNorm D (dyFun (fk k.1)) * yNorm D (dyyFun (fk l.1)) *
    ySupNorm D (φk (k.1 - l.1))
  have hnnC : 0 ≤ nnC :=
    mul_nonneg (mul_nonneg (yNorm_nonneg _ _) (yNorm_nonneg _ _)) (ySupNorm_nonneg _ _)
  have hmA : |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * (|(l.1 : ℝ)| * yNorm D (dyyFun (fk k.1)) *
        yNorm D (fk l.1) * ySupNorm D (dyFun (φk (k.1 - l.1)))) ≤
      (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) *
        |(l.1 : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (dyyFun (fk k.1)) * yNorm D (fk l.1) *
        ySupNorm D (dyFun (φk (k.1 - l.1)))) +
      (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) *
        (|(l.1 : ℝ)| ^ (3 / 4 : ℝ) * yNorm D (fk l.1)) * |((k.1 - l.1 : ℤ) : ℝ)| ^ m *
        yNorm D (dyyFun (fk k.1)) * ySupNorm D (dyFun (φk (k.1 - l.1)))) :=
    le_add_of_inFreq k.2 l.2 hkl
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (fun h ↦ by
        have hs := h.rpow_split_le (p₁ := m - 1 / 4) (p₂ := m - 1 / 4) (by linarith)
        rw [show (m - 1 / 4 : ℝ) + (m - 1 / 4) = 2 * m - 1 / 2 by ring] at hs
        have hl1 : |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ) * |(l.1 : ℝ)| = |(l.1 : ℝ)| ^ (m + 3 / 4 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one |(l.1 : ℝ)|]
          rw [← Real.rpow_add hl0]; congr 1; ring
        calc _ = |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * (|(l.1 : ℝ)| * nnA) := by dsimp [nnA]; ring
          _ ≤ ((3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
                (|(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ))) *
                (|(l.1 : ℝ)| * nnA) :=
              mul_le_mul_of_nonneg_right hs (mul_nonneg hl0.le hnnA)
          _ = _ := by dsimp [nnA]; rw [← hl1]; ring)
      (fun h ↦ by
        have hs := h.rpow_mul_l_le (p := m - 1 / 4) (q := m - 1 / 4) (r := 1 / 4)
          (by linarith) (by norm_num)
        rw [show (m - 1 / 4 : ℝ) + (m - 1 / 4) = 2 * m - 1 / 2 by ring,
          show (m - 1 / 4 : ℝ) + 1 / 4 = m by ring] at hs
        have hl1 : |(l.1 : ℝ)| = |(l.1 : ℝ)| ^ (1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hl0]; norm_num
        calc _ = (|(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ)) *
              (|(l.1 : ℝ)| ^ (3 / 4 : ℝ) * nnA) := by
              refine Eq.symm ?_
              calc (|(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ)) *
                    (|(l.1 : ℝ)| ^ (3 / 4 : ℝ) * nnA)
                  = |(k.1 : ℝ)| ^ (2 * m - 1 / 2) *
                      (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (3 / 4 : ℝ)) * nnA := by ring
                _ = |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(l.1 : ℝ)| * nnA := by rw [← hl1]
                _ = _ := by dsimp [nnA]; ring
          _ ≤ ((3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
                (|(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) * |((k.1 - l.1 : ℤ) : ℝ)| ^ m)) *
                (|(l.1 : ℝ)| ^ (3 / 4 : ℝ) * nnA) :=
              mul_le_mul_of_nonneg_right hs (mul_nonneg (Real.rpow_nonneg hl0.le _) hnnA)
          _ = _ := by dsimp [nnA]; ring)
  have hmB : |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| *
        yNorm D (dyFun (fk k.1)) * yNorm D (dyFun (fk l.1)) *
        ySupNorm D (dyFun (φk (k.1 - l.1)))) ≤
      (3 / 2 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
        (|(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ) * yNorm D (dyFun (fk k.1)) *
          yNorm D (dyFun (fk l.1)) *
          (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (dyFun (φk (k.1 - l.1))))) +
      (3 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        (|(k.1 : ℝ)| ^ m * (|(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) * yNorm D (dyFun (fk l.1))) *
          |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) * yNorm D (dyFun (fk k.1)) *
          ySupNorm D (dyFun (φk (k.1 - l.1)))) :=
    le_add_of_inFreq k.2 l.2 hkl
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (fun h ↦ by
        have hs := h.rpow_mul_sub_le (p := m) (q := m - 1 / 2) (r := 1 / 4)
          (by linarith) (by norm_num)
        rw [show m + (m - 1 / 2 : ℝ) = 2 * m - 1 / 2 by ring,
          show (m - 1 / 2 : ℝ) + 1 / 4 = m - 1 / 4 by ring] at hs
        have hkl1 : |((k.1 - l.1 : ℤ) : ℝ)| =
            |((k.1 - l.1 : ℤ) : ℝ)| ^ (1 / 4 : ℝ) * |((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hkl_pos]; norm_num
        calc _ = (|(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |((k.1 - l.1 : ℤ) : ℝ)| ^ (1 / 4 : ℝ)) *
              (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * nnB) := by
              refine Eq.symm ?_
              calc (|(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |((k.1 - l.1 : ℤ) : ℝ)| ^ (1 / 4 : ℝ)) *
                    (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * nnB)
                  = |(k.1 : ℝ)| ^ (2 * m - 1 / 2) *
                      (|((k.1 - l.1 : ℤ) : ℝ)| ^ (1 / 4 : ℝ) *
                        |((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ)) * nnB := by ring
                _ = |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |((k.1 - l.1 : ℤ) : ℝ)| * nnB := by
                      rw [← hkl1]
                _ = _ := by dsimp [nnB]; ring
          _ ≤ ((3 / 2 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
                (|(k.1 : ℝ)| ^ m * |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ))) *
                (|((k.1 - l.1 : ℤ) : ℝ)| ^ (3 / 4 : ℝ) * nnB) :=
              mul_le_mul_of_nonneg_right hs (mul_nonneg (Real.rpow_nonneg hkl_pos.le _) hnnB)
          _ = _ := by dsimp [nnB]; ring)
      (fun h ↦ by
        have hs := h.rpow_mul_l_le (p := m) (q := m - 1 / 2) (r := 1 / 4)
          (by linarith) (by norm_num)
        rw [show m + (m - 1 / 2 : ℝ) = 2 * m - 1 / 2 by ring,
          show (m - 1 / 2 : ℝ) + 1 / 4 = m - 1 / 4 by ring] at hs
        have hklm : |((k.1 - l.1 : ℤ) : ℝ)| ^ (m - 1 / 4 : ℝ) * |((k.1 - l.1 : ℤ) : ℝ)| =
            |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 3 / 4 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one |((k.1 - l.1 : ℤ) : ℝ)|]
          rw [← Real.rpow_add hkl_pos]; congr 1; ring
        calc _ = (|(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ)) *
              (|(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) * |((k.1 - l.1 : ℤ) : ℝ)| * nnB) := by
              refine Eq.symm ?_
              calc (|(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ)) *
                    (|(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) * |((k.1 - l.1 : ℤ) : ℝ)| * nnB)
                  = |(k.1 : ℝ)| ^ (2 * m - 1 / 2) *
                      (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (-(1 / 4 : ℝ))) *
                      |((k.1 - l.1 : ℤ) : ℝ)| * nnB := by ring
                _ = |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |((k.1 - l.1 : ℤ) : ℝ)| * nnB := by
                      rw [rpow_mul_inv_split hl0 (1 / 4 : ℝ), mul_one]
                _ = _ := by dsimp [nnB]; ring
          _ ≤ ((3 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
                (|(k.1 : ℝ)| ^ m * |((k.1 - l.1 : ℤ) : ℝ)| ^ (m - 1 / 4 : ℝ))) *
                (|(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) * |((k.1 - l.1 : ℤ) : ℝ)| * nnB) :=
              mul_le_mul_of_nonneg_right hs
                (mul_nonneg (mul_nonneg (Real.rpow_nonneg hl0.le _) hkl_pos.le) hnnB)
          _ = _ := by dsimp [nnB]; rw [← hklm]; ring)
  have hmC : |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| *
        yNorm D (dyFun (fk k.1)) * yNorm D (dyyFun (fk l.1)) * ySupNorm D (φk (k.1 - l.1))) ≤
      (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) *
        |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ) * yNorm D (dyFun (fk k.1)) * yNorm D (dyyFun (fk l.1)) *
        (|((k.1 - l.1 : ℤ) : ℝ)| * ySupNorm D (φk (k.1 - l.1)))) +
      (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * (|(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) *
        (|(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) * yNorm D (dyyFun (fk l.1))) *
        |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) * yNorm D (dyFun (fk k.1)) *
        ySupNorm D (φk (k.1 - l.1))) :=
    le_add_of_inFreq k.2 l.2 hkl
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (by repeat (apply mul_nonneg <;> (try positivity) <;> (try exact yNorm_nonneg _ _) <;>
        (try exact ySupNorm_nonneg _ _)))
      (fun h ↦ by
        have hs := h.rpow_split_le (p₁ := m - 1 / 4) (p₂ := m - 1 / 4) (by linarith)
        rw [show (m - 1 / 4 : ℝ) + (m - 1 / 4) = 2 * m - 1 / 2 by ring] at hs
        calc _ = |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * (|((k.1 - l.1 : ℤ) : ℝ)| * nnC) := by
              dsimp [nnC]; ring
          _ ≤ ((3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
                (|(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (m - 1 / 4 : ℝ))) *
                (|((k.1 - l.1 : ℤ) : ℝ)| * nnC) :=
              mul_le_mul_of_nonneg_right hs (mul_nonneg hkl_pos.le hnnC)
          _ = _ := by dsimp [nnC]; ring)
      (fun h ↦ by
        have hs := h.rpow_mul_l_le (p := m - 1 / 4) (q := m - 1 / 4) (r := 1 / 4)
          (by linarith) (by norm_num)
        rw [show (m - 1 / 4 : ℝ) + (m - 1 / 4) = 2 * m - 1 / 2 by ring,
          show (m - 1 / 4 : ℝ) + 1 / 4 = m by ring] at hs
        have hklm : |((k.1 - l.1 : ℤ) : ℝ)| ^ m * |((k.1 - l.1 : ℤ) : ℝ)| =
            |((k.1 - l.1 : ℤ) : ℝ)| ^ (m + 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one |((k.1 - l.1 : ℤ) : ℝ)|]
          rw [← Real.rpow_add hkl_pos]
        calc _ = (|(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ)) *
              (|(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) * |((k.1 - l.1 : ℤ) : ℝ)| * nnC) := by
              refine Eq.symm ?_
              calc (|(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ)) *
                    (|(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) * |((k.1 - l.1 : ℤ) : ℝ)| * nnC)
                  = |(k.1 : ℝ)| ^ (2 * m - 1 / 2) *
                      (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (-(1 / 4 : ℝ))) *
                      |((k.1 - l.1 : ℤ) : ℝ)| * nnC := by ring
                _ = |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |((k.1 - l.1 : ℤ) : ℝ)| * nnC := by
                      rw [rpow_mul_inv_split hl0 (1 / 4 : ℝ), mul_one]
                _ = _ := by dsimp [nnC]; ring
          _ ≤ ((3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
                (|(k.1 : ℝ)| ^ (m - 1 / 4 : ℝ) * |((k.1 - l.1 : ℤ) : ℝ)| ^ m)) *
                (|(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) * |((k.1 - l.1 : ℤ) : ℝ)| * nnC) :=
              mul_le_mul_of_nonneg_right hs
                (mul_nonneg (mul_nonneg (Real.rpow_nonneg hl0.le _) hkl_pos.le) hnnC)
          _ = _ := by dsimp [nnC]; rw [← hklm]; ring)
  have habs := mul_le_mul_of_nonneg_left h_abs
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg (k.1 : ℝ)) (2 * m - 1 / 2))
      (Real.rpow_nonneg hα.le (1 / 2 : ℝ)))
  have htot := add_le_add hmA (add_le_add hmB hmC)
  have hmul := mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hα.le (1 / 2 : ℝ))
  exact (habs.trans_eq (by ring)).trans (hmul.trans_eq (by ring))

private theorem advect_term2_fold {ν m α E_ω D_ω E_f D_f E_ω0 E_f0 : ℝ}
    (hν : 0 < ν) (hm : 1 / 2 < m) (hα : 0 < α) (hDf_nn : 0 ≤ D_f) :
    Real.sqrt 2 * (ν ^ (-(1 / 8 : ℝ)) * α ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_f) +
      Real.sqrt 2 * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω) +
      (α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
        (pSeriesConst m * (2 : ℝ) ^ (3 / 4 : ℝ) * ν ^ (1 / 8 : ℝ) * Real.sqrt E_ω *
          Real.sqrt (α ^ (-(3 / 2 : ℝ)) * D_f) * Real.sqrt (α ^ (-(5 / 6 : ℝ)) * D_f)) +
       α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        (pSeriesConst m * α ^ (-(5 / 12 : ℝ)) * Real.sqrt D_f *
          Real.sqrt (α ^ (-(3 / 2 : ℝ)) * D_f) *
          Real.sqrt (2 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ) * E_ω)) +
      (α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
        (pSeriesConst m * Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω *
          Real.sqrt (α⁻¹ * D_f) * Real.sqrt ((2 : ℝ) ^ 9 * α ^ (-(1 / 2 : ℝ)) * E_f)) +
       α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        (pSeriesConst m * 16 * Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f *
          Real.sqrt (α⁻¹ * D_f) * Real.sqrt (2 * ν ^ (-(1 / 2 : ℝ)) * D_ω)) +
      (α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
        (pSeriesConst m * Real.sqrt D_ω *
          Real.sqrt ((2 : ℝ) ^ 9 * α ^ (-(1 / 2 : ℝ)) * E_f) *
          Real.sqrt (α ^ (-(3 / 2 : ℝ)) * D_f)) +
       α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        (pSeriesConst m * α ^ (-(3 / 4 : ℝ)) * Real.sqrt D_f *
          Real.sqrt ((2 : ℝ) ^ 9 * α ^ (-(1 / 2 : ℝ)) * E_f) * Real.sqrt D_ω)))) ≤
      advTerm2Const m * (ν ^ (-(1 / 8 : ℝ)) * α ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_f +
        α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω +
        (α ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω +
        ν ^ (1 / 8 : ℝ) * α ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_f) := by
  rw [sqrt_const_rpow_mul (by positivity) hν.le, sqrt_const_rpow_mul (by positivity) hν.le,
    sqrt_const_rpow_mul (by norm_num) hα.le, sqrt_rpow_mul hα.le, sqrt_rpow_mul hα.le,
    sqrt_inv_mul hα, advTerm2Const_def]
  have hp := pSeriesConst_nonneg m
  have h2rt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have h512 : Real.sqrt ((2 : ℝ) ^ 9) = 16 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 9 = 16 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2_14_neg : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  have h3a := rpow_three_half_le (by linarith : 0 ≤ m - 1 / 4) (by linarith : m - 1 / 4 ≤ m + 1)
  have h3b := rpow_three_half_le (by linarith : 0 ≤ m - 1 / 2) (by linarith : m - 1 / 2 ≤ m + 1)
  have h3c := rpow_three_exp_le (by linarith : 0 ≤ m - 1 / 4) (by linarith : m - 1 / 4 ≤ m + 1)
  have h3d := rpow_three_exp_le (by linarith : 0 ≤ m - 1 / 2) (by linarith : m - 1 / 2 ≤ m + 1)
  have hα_nu : α ^ (1 / 2 : ℝ) * α ^ (-(3 / 4 : ℝ)) * α ^ (-(5 / 12 : ℝ)) = α ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_add hα, ← Real.rpow_add hα]; norm_num
  have hν_18 : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
  have hν_m14 : (-(1 / 2 : ℝ)) / 2 = -(1 / 4 : ℝ) := by norm_num
  have hα_m34 : (-(3 / 2 : ℝ)) / 2 = -(3 / 4 : ℝ) := by norm_num
  have hα_m512 : (-(5 / 6 : ℝ)) / 2 = -(5 / 12 : ℝ) := by norm_num
  rw [h512, hν_18, hν_m14, hα_m34, hα_m512]
  norm_num only
  set C := 128 * (3 : ℝ) ^ (m + 1) * pSeriesConst m
  have hC : 0 ≤ C := by positivity
  set X₁ := ν ^ (-(1 / 8 : ℝ)) * α ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_f
  set X₂ := α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω
  set X₃ := α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω
  set X₄ := ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω
  set X₅ := ν ^ (1 / 8 : ℝ) * α ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_f
  have hA1 : α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
      (pSeriesConst m * (2 : ℝ) ^ (3 / 4 : ℝ) * ν ^ (1 / 8 : ℝ) * Real.sqrt E_ω *
        (α ^ (-(3 / 4 : ℝ)) * Real.sqrt D_f) * (α ^ (-(5 / 12 : ℝ)) * Real.sqrt D_f)) ≤
      (4 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₅ := by
    calc _ = (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * pSeriesConst m *
          (ν ^ (1 / 8 : ℝ) * (α ^ (1 / 2 : ℝ) * α ^ (-(3 / 4 : ℝ)) * α ^ (-(5 / 12 : ℝ))) *
            Real.sqrt E_ω * (Real.sqrt D_f * Real.sqrt D_f)) := by ring
      _ = (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * pSeriesConst m * X₅ := by
          rw [hα_nu, Real.mul_self_sqrt hDf_nn]
      _ ≤ (3 : ℝ) ^ (m + 1) * 2 * pSeriesConst m * X₅ := by
          have := mul_le_mul h3a two_rpow_three_quarters_le (by positivity) (by positivity)
          gcongr
      _ ≤ _ := by
          have : (3 : ℝ) ^ (m + 1) * 2 * pSeriesConst m ≤
              4 * (3 : ℝ) ^ (m + 1) * pSeriesConst m := by
            linarith [mul_nonneg (Real.rpow_nonneg zero_le_three (m + 1)) hp]
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hA2 : α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
      (pSeriesConst m * (α ^ (-(5 / 12 : ℝ)) * Real.sqrt D_f) *
        (α ^ (-(3 / 4 : ℝ)) * Real.sqrt D_f) *
        (Real.sqrt (2 * Real.sqrt 2) * ν ^ (1 / 8 : ℝ) * Real.sqrt E_ω)) ≤
      (4 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₅ := by
    calc _ = (3 : ℝ) ^ (m - 1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 * Real.sqrt 2)) *
          pSeriesConst m * (ν ^ (1 / 8 : ℝ) *
            (α ^ (1 / 2 : ℝ) * α ^ (-(3 / 4 : ℝ)) * α ^ (-(5 / 12 : ℝ))) *
            Real.sqrt E_ω * (Real.sqrt D_f * Real.sqrt D_f)) := by ring
      _ = (3 : ℝ) ^ (m - 1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 * Real.sqrt 2)) *
            pSeriesConst m * X₅ := by rw [hα_nu, Real.mul_self_sqrt hDf_nn]
      _ ≤ (3 : ℝ) ^ (m + 1) * (2 * 2) * pSeriesConst m * X₅ := by
          have h22 := mul_le_mul two_rpow_quarter_le sqrt_two_sqrt_two_le
            (by positivity) (by norm_num)
          have := mul_le_mul h3c h22 (by positivity) (by positivity)
          gcongr
      _ = _ := by ring
  have hB1 : α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
      (pSeriesConst m * Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω *
        (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f) *
        (16 * Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f)) ≤
      (32 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₄ := by
    calc _ = (3 / 2 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
          (16 * (Real.sqrt 2 * Real.sqrt 2)) * pSeriesConst m *
          (ν ^ (-(1 / 4 : ℝ)) * (α ^ (1 / 2 : ℝ) * α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
            Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω) := by ring
      _ = (3 / 2 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * 32 * pSeriesConst m * X₄ := by
          have hαq : α ^ (1 / 2 : ℝ) * α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 4 : ℝ)) =
              α ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero, one_mul]
          rw [h2rt, hαq]; dsimp [X₄]; ring
      _ ≤ (3 : ℝ) ^ (m + 1) * 1 * 32 * pSeriesConst m * X₄ := by
          have := mul_le_mul h3b h2_14_neg (by positivity) (by positivity)
          gcongr
      _ = _ := by ring
  have hB2 : α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
      (pSeriesConst m * 16 * Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f *
        (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f) *
        (Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt D_ω)) ≤
      (64 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₄ := by
    calc _ = (3 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
          (16 * (Real.sqrt 2 * Real.sqrt 2)) * pSeriesConst m *
          (ν ^ (-(1 / 4 : ℝ)) * (α ^ (1 / 2 : ℝ) * α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 2 : ℝ))) *
            Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω) := by ring
      _ = (3 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * 32 * pSeriesConst m * X₄ := by
          have hαq : α ^ (1 / 2 : ℝ) * α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 2 : ℝ)) =
              α ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hα, ← Real.rpow_add hα]; norm_num
          rw [h2rt, hαq]; dsimp [X₄]; ring
      _ ≤ (3 : ℝ) ^ (m + 1) * 2 * 32 * pSeriesConst m * X₄ := by
          have := mul_le_mul h3d two_rpow_quarter_le (by positivity) (by positivity)
          gcongr
      _ = _ := by ring
  have hC1 : α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) *
      (pSeriesConst m * Real.sqrt D_ω * (16 * Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f) *
        (α ^ (-(3 / 4 : ℝ)) * Real.sqrt D_f)) ≤
      (32 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₃ := by
    calc _ = (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) * (16 * Real.sqrt 2) * pSeriesConst m *
          ((α ^ (1 / 2 : ℝ) * α ^ (-(1 / 4 : ℝ)) * α ^ (-(3 / 4 : ℝ))) *
            Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω) := by ring
      _ = (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ) * (16 * Real.sqrt 2) * pSeriesConst m * X₃ := by
          have hαh : α ^ (1 / 2 : ℝ) * α ^ (-(1 / 4 : ℝ)) * α ^ (-(3 / 4 : ℝ)) =
              α ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hα, ← Real.rpow_add hα]; norm_num
          rw [hαh]
      _ ≤ (3 : ℝ) ^ (m + 1) * 32 * pSeriesConst m * X₃ := by
          have h16 : 16 * Real.sqrt 2 ≤ 32 := by
            have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            linarith
          have := mul_le_mul h3a h16 (by positivity) (by positivity)
          gcongr
      _ = _ := by ring
  have hC2 : α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
      (pSeriesConst m * (α ^ (-(3 / 4 : ℝ)) * Real.sqrt D_f) *
        (16 * Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f) * Real.sqrt D_ω) ≤
      (64 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₃ := by
    calc _ = (3 : ℝ) ^ (m - 1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * (16 * Real.sqrt 2)) *
          pSeriesConst m * ((α ^ (1 / 2 : ℝ) * α ^ (-(3 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
            Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω) := by ring
      _ = (3 : ℝ) ^ (m - 1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * (16 * Real.sqrt 2)) *
            pSeriesConst m * X₃ := by
          have hαh : α ^ (1 / 2 : ℝ) * α ^ (-(3 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) =
              α ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hα, ← Real.rpow_add hα]; norm_num
          rw [hαh]
      _ ≤ (3 : ℝ) ^ (m + 1) * (2 * 32) * pSeriesConst m * X₃ := by
          have h16 : 16 * Real.sqrt 2 ≤ 32 := by
            have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            linarith
          have h216 := mul_le_mul two_rpow_quarter_le h16 (by positivity) (by norm_num)
          have := mul_le_mul h3c h216 (by positivity) (by positivity)
          gcongr
      _ = _ := by ring
  have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hX1 : Real.sqrt 2 * X₁ ≤ (C + 2) * X₁ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hX2 : Real.sqrt 2 * X₂ ≤ (C + 2) * X₂ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hX3 : (32 * (3 : ℝ) ^ (m + 1) * pSeriesConst m + 64 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) *
      X₃ ≤ (C + 2) * X₃ := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp [C]; linarith [mul_nonneg (Real.rpow_nonneg zero_le_three (m + 1)) hp]
  have hX4 : (32 * (3 : ℝ) ^ (m + 1) * pSeriesConst m + 64 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) *
      X₄ ≤ (C + 2) * X₄ := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp [C]; linarith [mul_nonneg (Real.rpow_nonneg zero_le_three (m + 1)) hp]
  have hX5 : (4 * (3 : ℝ) ^ (m + 1) * pSeriesConst m + 4 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) *
      X₅ ≤ (C + 2) * X₅ := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp [C]; linarith [mul_nonneg (Real.rpow_nonneg zero_le_three (m + 1)) hp]
  calc Real.sqrt 2 * X₁ + Real.sqrt 2 * X₂ + (_ + _ + (_ + _ + (_ + _)))
      ≤ (C + 2) * X₁ + (C + 2) * X₂ + ((4 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₅ +
          (4 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₅ +
          ((32 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₄ +
            (64 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₄ +
           ((32 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₃ +
            (64 * (3 : ℝ) ^ (m + 1) * pSeriesConst m) * X₃))) := by
        linarith [hA1, hA2, hB1, hB2, hC1, hC2, hX1, hX2]
    _ ≤ (C + 2) * X₁ + (C + 2) * X₂ + ((C + 2) * X₅ + (C + 2) * X₄ + (C + 2) * X₃) := by
        linarith [hX3, hX4, hX5]
    _ = _ := by dsimp [C, X₁, X₂, X₃, X₄, X₅]; ring

/-- Generic estimate for `I₂` / `J₈`: `∑ |k|^{2m} |modeAdvectInnerTerm2|`. -/
theorem advect_term2_bound {D : VerticalDomain} {ν μ m δ₀ t α E_ω D_ω E_f D_f E_ω0 E_f0 : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (ht : 0 ≤ t)
    (hα : 0 < α) (hκα : kappaMin ν μ ≤ α)
    {u₀₁ ω₀ f₀ : ℝ → ℝ} {ωk φk fk : ℤ → ℝ → ℂ}
    (hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k)) (hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k))
    (hreg_f : ∀ k ≠ 0, ModeProfileRegular D (fk k))
    (hlap : ∀ k ≠ 0, ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ))
    (hφ0_dy_diff : Differentiable ℝ (dyFun (φk 0))) (hu₀₁_diff : Differentiable ℝ u₀₁)
    (hu₀₁_top : MemLp (fun y : ℝ ↦ (u₀₁ y : ℂ)) ⊤ D.measure)
    (hdy_u₀₁ : ∀ y ∈ D.domainSet, dyFun u₀₁ y = -ω₀ y)
    (hω0_top : MemLp (fun y : ℝ ↦ (ω₀ y : ℂ)) ⊤ D.measure)
    (hfk0 : fk 0 = fun y ↦ (f₀ y : ℂ)) (hreg_f0 : ZeroModeRegular D f₀)
    (hadv_dy : ∀ k ≠ 0, Summable (fun l : ℤ ↦
        |yInnerRe D (dyFun (fk k)) (dyFun (modeAdvectTerm φk fk k l))|) ∧
      yInnerRe D (dyFun (fk k)) (dyFun (modeAdvect φk fk k)) =
        ∑' l : ℤ, yInnerRe D (dyFun (fk k)) (dyFun (modeAdvectTerm φk fk k l)))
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
    (hω0_sup : ySupNorm D ω₀ ≤ Real.sqrt 2 * ν ^ (-(1 / 8 : ℝ)) * Real.sqrt E_ω0)
    (hEf0_dy : yNorm D (dyFun f₀) ≤ Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f0) :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) *
      |modeAdvectInnerTerm2 D α k.1 (fk k.1) (modeAdvect φk fk k.1)|) ∧
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * |modeAdvectInnerTerm2 D α k.1 (fk k.1) (modeAdvect φk fk k.1)| ≤
      advTerm2Const m * (ν ^ (-(1 / 8 : ℝ)) * α ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_f +
        α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω +
        (α ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt E_f * Real.sqrt D_f * Real.sqrt D_ω +
        ν ^ (1 / 8 : ℝ) * α ^ (-(2 / 3 : ℝ)) * Real.sqrt E_ω * D_f) := by
  have hDf_nn : 0 ≤ D_f := (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (modeThetaDissipation_nonneg hα.le _ _))).trans hDf_le
  have hS2 := stream_l2_bounds hν hμ hreg_ω hreg_φ hlap hsum_Dω hEω_le hDω_le
  have hS1 := stream_l1_bounds hm hν hμ hreg_ω hreg_φ hlap hsum_Dω hEω_le hDω_le
  have hD2 := theta_diss_l2_bounds hα hκα hsum_Df hDf_le
  have hD1 := theta_diss_l1_bounds hm hα hκα hsum_Df hDf_le
  have hE1 := theta_energy_l1_from_bounds hm hα hEf_bounds
  have hfk_34 := expModeBound_sq_yNorm hD2.1.2.2.2.1
  have hfk_1 := expModeBound_sq_yNorm hD2.1.2.2.1
  have hdyf_0 := expModeBound_sq_yNorm hD2.2.1.1
  have hdyf_e := expModeBound_sq_yNorm hEf_bounds.2.1
  have hdyy_m14 := expModeBound_sq_yNorm hD2.2.1.2.2
  have hφ_1 := expModeBound_mul_abs hS2.1
  have hb_diag : ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * α ^ (1 / 2 : ℝ) *
      |yInnerRe D (dyFun (fk k.1)) (dyFun (modeAdvectTerm φk fk k.1 k.1))|)
      (Real.sqrt 2 * (ν ^ (-(1 / 8 : ℝ)) * α ^ (-(1 / 3 : ℝ)) * Real.sqrt E_ω0 * D_f)) := by
    have hcs := cs_exp_rpow (r₁ := 2 * m) (r₂ := 2 * m + 1) (p₁ := m) (p₂ := m + 1 / 2)
      (p := 2 * m + 1 / 2) rfl (by ring) (by ring)
      (fun k ↦ yNorm_nonneg D (dyFun (fk k))) (fun k ↦ yNorm_nonneg D (fk k)) hdyf_0 hfk_1
    refine expNZBound_mono (fun k ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun k ↦ ?_) ?_
      (expNZBound_const_mul (mul_nonneg (Real.rpow_nonneg hα.le (1 / 2 : ℝ))
        (ySupNorm_nonneg D ω₀)) hcs)
    · have h0 := abs_yInnerRe_dyFun_modeAdvectTerm_kk_le k.1 hdy_φ0 hφ0_dy_diff hu₀₁_diff
        hu₀₁_top hdy_u₀₁ hω0_top (hreg_f k.1 k.2)
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hr : |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(k.1 : ℝ)| = |(k.1 : ℝ)| ^ (2 * m + 1 / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one |(k.1 : ℝ)|]
        rw [← Real.rpow_add hk0]; congr 1; ring
      calc _ ≤ |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * α ^ (1 / 2 : ℝ) * (|(k.1 : ℝ)| *
            yNorm D (dyFun (fk k.1)) * ySupNorm D ω₀ * yNorm D (fk k.1)) := by gcongr
        _ = α ^ (1 / 2 : ℝ) * ySupNorm D ω₀ * ((|(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(k.1 : ℝ)|) *
              (yNorm D (dyFun (fk k.1)) * yNorm D (fk k.1))) := by ring
        _ = _ := by rw [hr]
    · rw [sqrt_inv_mul hα, sqrt_rpow_mul hα.le,
        show (-(2 / 3 : ℝ)) / 2 = -(1 / 3 : ℝ) by norm_num]
      have hα_sp : α ^ (1 / 2 : ℝ) * α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 3 : ℝ)) =
          α ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero, one_mul]
      calc α ^ (1 / 2 : ℝ) * ySupNorm D ω₀ *
            (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f * (α ^ (-(1 / 3 : ℝ)) * Real.sqrt D_f))
          ≤ α ^ (1 / 2 : ℝ) * (Real.sqrt 2 * ν ^ (-(1 / 8 : ℝ)) * Real.sqrt E_ω0) *
              (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D_f * (α ^ (-(1 / 3 : ℝ)) * Real.sqrt D_f)) := by
            gcongr
        _ = Real.sqrt 2 * (ν ^ (-(1 / 8 : ℝ)) *
              (α ^ (1 / 2 : ℝ) * α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 3 : ℝ))) *
              Real.sqrt E_ω0 * (Real.sqrt D_f * Real.sqrt D_f)) := by ring
        _ = _ := by rw [hα_sp, Real.mul_self_sqrt hDf_nn]
  have hb_zero : ExpNZBound ν μ δ₀ t (fun k ↦ |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * α ^ (1 / 2 : ℝ) *
      |yInnerRe D (dyFun (fk k.1)) (dyFun (modeAdvectTerm φk fk k.1 0))|)
      (Real.sqrt 2 * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω)) := by
    have hcs := cs_exp_rpow (r₁ := 2 * m - 1 / 2) (r₂ := 2 * m) (p₁ := m - 1 / 4)
      (p₂ := m) (p := 2 * m - 1 / 4) (by ring) rfl (by ring)
      (fun k ↦ yNorm_nonneg D (dyyFun (fk k)))
      (fun k ↦ mul_nonneg (abs_nonneg _) (ySupNorm_nonneg D (φk k))) hdyy_m14 hφ_1
    refine expNZBound_mono (fun k ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun k ↦ ?_) ?_
      (expNZBound_const_mul (mul_nonneg (Real.rpow_nonneg hα.le (1 / 2 : ℝ))
        (yNorm_nonneg D (dyFun f₀))) hcs)
    · have h0 := abs_yInnerRe_dyFun_modeAdvectTerm_k0_le hfk0 hreg_f0
        (hreg_φ k.1 k.2) (hreg_f k.1 k.2)
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hk1 : (1 : ℝ) ≤ |(k.1 : ℝ)| ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast Int.one_le_abs k.2) (by norm_num)
      have hr : |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(k.1 : ℝ)| ^ (1 / 4 : ℝ) =
          |(k.1 : ℝ)| ^ (2 * m - 1 / 4) := by
        rw [← Real.rpow_add hk0]; congr 1; ring
      have hnn : 0 ≤ yNorm D (dyyFun (fk k.1)) * (|(k.1 : ℝ)| * ySupNorm D (φk k.1)) :=
        mul_nonneg (yNorm_nonneg _ _) (mul_nonneg (abs_nonneg _) (ySupNorm_nonneg _ _))
      have h1 : |(k.1 : ℝ)| ^ (2 * m - 1 / 2) ≤
          |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * |(k.1 : ℝ)| ^ (1 / 4 : ℝ) :=
        le_mul_of_one_le_right (Real.rpow_nonneg (abs_nonneg _) _) hk1
      calc _ ≤ |(k.1 : ℝ)| ^ (2 * m - 1 / 2) * α ^ (1 / 2 : ℝ) * (|(k.1 : ℝ)| *
            yNorm D (dyyFun (fk k.1)) * ySupNorm D (φk k.1) * yNorm D (dyFun f₀)) := by gcongr
        _ = α ^ (1 / 2 : ℝ) * yNorm D (dyFun f₀) * (|(k.1 : ℝ)| ^ (2 * m - 1 / 2) *
              (yNorm D (dyyFun (fk k.1)) * (|(k.1 : ℝ)| * ySupNorm D (φk k.1)))) := by ring
        _ ≤ α ^ (1 / 2 : ℝ) * yNorm D (dyFun f₀) * ((|(k.1 : ℝ)| ^ (2 * m - 1 / 2) *
              |(k.1 : ℝ)| ^ (1 / 4 : ℝ)) *
              (yNorm D (dyyFun (fk k.1)) * (|(k.1 : ℝ)| * ySupNorm D (φk k.1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hnn)
              (mul_nonneg (Real.rpow_nonneg hα.le _) (yNorm_nonneg D (dyFun f₀)))
        _ = _ := by rw [hr]
    · rw [sqrt_rpow_mul hα.le, show (-(3 / 2 : ℝ)) / 2 = -(3 / 4 : ℝ) by norm_num]
      have hα_sp : α ^ (1 / 2 : ℝ) * α ^ (-(1 / 4 : ℝ)) * α ^ (-(3 / 4 : ℝ)) =
          α ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hα, ← Real.rpow_add hα]; norm_num
      calc α ^ (1 / 2 : ℝ) * yNorm D (dyFun f₀) *
            (α ^ (-(3 / 4 : ℝ)) * Real.sqrt D_f * Real.sqrt D_ω)
          ≤ α ^ (1 / 2 : ℝ) * (Real.sqrt 2 * α ^ (-(1 / 4 : ℝ)) * Real.sqrt E_f0) *
              (α ^ (-(3 / 4 : ℝ)) * Real.sqrt D_f * Real.sqrt D_ω) := by gcongr
        _ = Real.sqrt 2 * ((α ^ (1 / 2 : ℝ) * α ^ (-(1 / 4 : ℝ)) * α ^ (-(3 / 4 : ℝ))) *
              Real.sqrt E_f0 * Real.sqrt D_f * Real.sqrt D_ω) := by ring
        _ = _ := by rw [hα_sp]
  have hyA1 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ))
    (p₁ := m - 1 / 4) (p₂ := m + 3 / 4) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ ySupNorm_nonneg _ _)
    hdyy_m14 hfk_34 hS1.2.2.1
  have hyA2 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ))
    (p₁ := m - 1 / 4) (p₃ := m) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ mul_nonneg (by positivity) (yNorm_nonneg _ _))
    (fun _ ↦ ySupNorm_nonneg _ _) hdyy_m14 hD1.2.2.1 hS2.2.2.1
  have hyB1 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 2 : ℝ) *
      (2 : ℝ) ^ (-(1 / 4 : ℝ))) (p₁ := m) (p₂ := m - 1 / 4) rfl (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun r ↦ mul_nonneg (by positivity) (ySupNorm_nonneg D (dyFun (φk r)))) hdyf_0 hdyf_e hS1.2.1
  have hyB2 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ))
    (p₁ := m) (p₃ := m + 3 / 4) rfl (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ mul_nonneg (by positivity) (yNorm_nonneg _ _))
    (fun _ ↦ ySupNorm_nonneg _ _) hdyf_0 hE1.2.1 hS2.2.1
  have hyC1 := young_mode_l2_l2_l1 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ α ^ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1 / 4 : ℝ))
    (p₁ := m - 1 / 4) (p₂ := m - 1 / 4) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ yNorm_nonneg _ _)
    (fun r ↦ mul_nonneg (abs_nonneg _) (ySupNorm_nonneg D (φk r))) hdyf_e hdyy_m14 hS1.1
  have hyC2 := young_mode_l2_l1_l2 hν.le hμ.le hδ₀ ht
    (by positivity : 0 ≤ α ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (m - 1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ))
    (p₁ := m - 1 / 4) (p₃ := m + 1) (by ring) (by ring)
    (fun _ ↦ yNorm_nonneg _ _) (fun _ ↦ mul_nonneg (by positivity) (yNorm_nonneg _ _))
    (fun _ ↦ ySupNorm_nonneg _ _) hdyf_e hD1.2.2.2.2.2.1 hS2.1
  have hy_all := expNZBound_tsum_add (expNZBound_tsum_add hyA1 hyA2)
    (expNZBound_tsum_add (expNZBound_tsum_add hyB1 hyB2) (expNZBound_tsum_add hyC1 hyC2))
  have hmain := expNZBound_of_intSeries (p := 2 * m - 1 / 2)
    (T_abs := fun k ↦ |(k : ℝ)| ^ (2 * m) *
      |modeAdvectInnerTerm2 D α k (fk k) (modeAdvect φk fk k)|)
    (c := fun _ ↦ α ^ (1 / 2 : ℝ)) (fun _ _ ↦ by positivity)
    (fun k ↦ by
      have hk0 : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      rw [modeAdvectInnerTerm2_def, (hadv_dy k.1 k.2).2,
        show -α ^ (1 / 2 : ℝ) * |(k.1 : ℝ)| ^ (-(1 / 2 : ℝ)) *
          ∑' l : ℤ, yInnerRe D (dyFun (fk k.1)) (dyFun (modeAdvectTerm φk fk k.1 l)) =
          -(α ^ (1 / 2 : ℝ) * |(k.1 : ℝ)| ^ (-(1 / 2 : ℝ)) *
          ∑' l : ℤ, yInnerRe D (dyFun (fk k.1)) (dyFun (modeAdvectTerm φk fk k.1 l))) by ring,
        abs_neg, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hα _),
        abs_of_pos (Real.rpow_pos_of_pos hk0 _)]
      calc |(k.1 : ℝ)| ^ (2 * m) * (α ^ (1 / 2 : ℝ) * |(k.1 : ℝ)| ^ (-(1 / 2 : ℝ)) *
              |∑' l : ℤ, yInnerRe D (dyFun (fk k.1)) (dyFun (modeAdvectTerm φk fk k.1 l))|)
          = (|(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (-(1 / 2 : ℝ))) * (α ^ (1 / 2 : ℝ) *
              |∑' l : ℤ, yInnerRe D (dyFun (fk k.1)) (dyFun (modeAdvectTerm φk fk k.1 l))|) := by
            ring
        _ = _ := by rw [← Real.rpow_add hk0, show 2 * m + -(1 / 2 : ℝ) = 2 * m - 1 / 2 by ring])
    (fun k hk ↦ (hadv_dy k hk).1)
    (fun k ↦ le_rfl) (fun k ↦ le_rfl)
    (fun k l hkl ↦ advect_term2_ptwise hm hα hreg_φ hreg_f hkl)
    (fun k ↦ by simp only [ite_true, mul_zero, add_zero, le_refl]) hy_all.1 hb_diag hb_zero hy_all.2
  exact ⟨hmain.1, hmain.2.trans (advect_term2_fold hν hm hα hDf_nn)⟩

end Papers.arxiv_2610_07598
