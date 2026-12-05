module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.SMFEConvexity
public import PaperLib.Optimization.Control.BoxControl

/-!
# Box-Constrained Principal Hamiltonian Minimizer `h_4`

Formalization of the box-constrained Hamiltonian minimizer `h_4` on `[0, 1]^3 × [0, V]`, its KKT
variational inequality, strong-convexity variational gap, global optimality equivalence, interior
recovery of `eq:smfe_control`, uniform Lipschitz stability `h4LipConst`, and continuous admissible
policy output `hamiltonianBoxContPolicy` from Section `Main Theoretical Results` of *Epidemic
Control using Stackelberg Mean Field Game with Budget Constraint* (`arXiv:2609.19641`) in Lean with
standard axioms.

## Main declarations

- `quad2DBoxMinX`, `quad2DBoxMinY`, `hamiltonianBoxMinLS`, `hamiltonianBoxMinLI`,
  `hamiltonianBoxMinLR`, `hamiltonianBoxMinV`, `hamiltonianBoxOpt`, `hamiltonianBoxPolicyVec`:
  explicit box-constrained minimizer `h_4` on `[0, 1]^3 × [0, V]`.
- `hamiltonianBoxOpt_mem`, `hamiltonianBoxOpt_kkt`, `hamiltonianBoxOpt_strongConvex_gap`,
  `isMinOn_hamiltonianBoxOpt`, `eq_hamiltonianBoxOpt_of_isMinOn`,
  `isMinOn_hamiltonianBoxOpt_iff`, `hamiltonianBoxOpt_eq_unconstrained_of_mem`:
  box membership, KKT variational inequality, uniqueness, and interior recovery of
  `eq:smfe_control`.
- `h4LipConst`, `norm_hamiltonianBoxPolicyVec_sub_le`,
  `continuousOn_hamiltonianBoxPolicyVec_comp`, `hamiltonianBoxContPolicy`,
  `hamiltonianBoxContPolicy_mem`, `isAdmissiblePolicy_hamiltonianBoxContPolicy`:
  uniform Lipschitz estimate and continuous admissible policy output for `h_4`.

## Source correspondence

- `main.tex`:
  - Section `Main Theoretical Results` (`eq:smfe_control`, `lemma:h_convexity`, and Step 4
    estimation on `h_4` in the proof of `thm:well_posedness`): all declarations in this module.

## Formalization Notes

See `README.md#formalization-notes` for boundary-clipping conditions under which
`hamiltonianBoxOpt` recovers the interior formulas `eq:smfe_control`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_19641

section BoxMinimizerH4

private lemma abs_coord_le_norm' (x : StateDist) (e : HealthState) : |x e| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x e

private lemma abs_sub_coord_le_norm' (x y : StateDist) (e : HealthState) :
    |x e - y e| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) e

private lemma abs_sub_le_two_norm' (x : StateDist) (e₁ e₂ : HealthState) :
    |x e₁ - x e₂| ≤ 2 * ‖x‖ :=
  (abs_sub (x e₁) (x e₂)).trans (by linarith [abs_coord_le_norm' x e₁, abs_coord_le_norm' x e₂])

private lemma abs_sub_diff_le_two_norm' (x y : StateDist) (e₁ e₂ : HealthState) :
    |(x e₁ - x e₂) - (y e₁ - y e₂)| ≤ 2 * ‖x - y‖ := by
  rw [show (x e₁ - x e₂) - (y e₁ - y e₂) = (x - y) e₁ - (x - y) e₂ by simp; ring]
  exact abs_sub_le_two_norm' (x - y) e₁ e₂

private lemma abs_simplex_coord' {p : StateDist} (hp : p ∈ simplexSet) (e : HealthState) :
    |p e| ≤ 1 := by
  rw [abs_of_nonneg (hp.1 e)]; exact ODE.coord_le_of_mem_massSimplex (simplexSet_def ▸ hp) e

private lemma abs_prod_bound_sub' {a₁ a₂ c₁ c₂ Ma Mc : ℝ}
    (ha₁ : |a₁| ≤ Ma) (hc₂ : |c₂| ≤ Mc) :
    |a₁ * c₁ - a₂ * c₂| ≤ Mc * |a₁ - a₂| + Ma * |c₁ - c₂| := by
  rw [show a₁ * c₁ - a₂ * c₂ = (a₁ - a₂) * c₂ + a₁ * (c₁ - c₂) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hc₂ (abs_nonneg _)).trans_eq (mul_comm _ _))
    (mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _))

private lemma abs_prod3_sub' {a₁ a₂ b₁ b₂ c₁ c₂ Ma Mb Mc : ℝ}
    (ha₁ : |a₁| ≤ Ma) (hb₁ : |b₁| ≤ Mb) (hc₂ : |c₂| ≤ Mc) (hb₂ : |b₂| ≤ Mb) :
    |a₁ * b₁ * c₁ - a₂ * b₂ * c₂| ≤
      Mb * Mc * |a₁ - a₂| + Ma * Mc * |b₁ - b₂| + Ma * Mb * |c₁ - c₂| := by
  have hab : |a₁ * b₁| ≤ Ma * Mb := by
    rw [abs_mul]; exact mul_le_mul ha₁ hb₁ (abs_nonneg _) (le_trans (abs_nonneg _) ha₁)
  have h1 := abs_prod_bound_sub' hab hc₂ (c₁ := c₁) (a₂ := a₂ * b₂)
  have h2 := abs_prod_bound_sub' ha₁ hb₂ (c₁ := b₁) (a₂ := a₂)
  have h3 := mul_le_mul_of_nonneg_left h2 ((abs_nonneg c₂).trans hc₂)
  linarith

private lemma le_mul_sum4' {a b c d x y z w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    a * x + b * y + c * z + d * w ≤ (a + b + c + d) * (x + y + z + w) := by
  nlinarith

private lemma eq_of_mul_add4_sq_le_zero' {c a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ} (hc : 0 < c)
    (hle : c * ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 + (a₃ - b₃) ^ 2 + (a₄ - b₄) ^ 2) ≤ 0) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  have h0 : (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 + (a₃ - b₃) ^ 2 + (a₄ - b₄) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle hc
  have s1 := sq_nonneg (a₁ - b₁); have s2 := sq_nonneg (a₂ - b₂)
  have s3 := sq_nonneg (a₃ - b₃); have s4 := sq_nonneg (a₄ - b₄)
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩

/-- Reduced 1D derivative `y ↦ b y + q clamp01 ((r_1 - q y) / a) - r_2` obtained by eliminating
`x ∈ [0, 1]` from the 2D box-constrained quadratic objective. -/
noncomputable def quad2DReducedSlope (a q b r1 r2 y : ℝ) : ℝ :=
  b * y + q * clamp01 ((r1 - q * y) / a) - r2

/-- Unclamped zero of `quad2DReducedSlope a q b r1 r2`. -/
noncomputable def quad2DUnconstrainedY (a q b r1 r2 : ℝ) : ℝ :=
  if b * r1 - q * r2 ≤ 0 then r2 / b
  else if a * b - q ^ 2 ≤ b * r1 - q * r2 then (r2 - q) / b
  else (a * r2 - q * r1) / (a * b - q ^ 2)

/-- Second coordinate of the exact minimizer of `(1/2)(a x^2 + 2 q x y + b y^2) - (r_1 x + r_2 y)`
over `[0, 1]^2`. -/
noncomputable def quad2DBoxMinY (a q b r1 r2 : ℝ) : ℝ :=
  clamp01 (quad2DUnconstrainedY a q b r1 r2)

/-- First coordinate of the exact minimizer of `(1/2)(a x^2 + 2 q x y + b y^2) - (r_1 x + r_2 y)`
over `[0, 1]^2`. -/
noncomputable def quad2DBoxMinX (a q b r1 r2 : ℝ) : ℝ :=
  clamp01 ((r1 - q * quad2DBoxMinY a q b r1 r2) / a)

private lemma abs_clamp01_sub_le (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  simp only [clamp01_def, clampBox_def]; exact Set.abs_projIcc_sub_projIcc zero_le_one

private lemma quad2DReducedSlope_zero {a q b r1 r2 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hD : 0 < a * b - q ^ 2) :
    quad2DReducedSlope a q b r1 r2 (quad2DUnconstrainedY a q b r1 r2) = 0 := by
  dsimp only [quad2DReducedSlope, quad2DUnconstrainedY]
  by_cases h1 : b * r1 - q * r2 ≤ 0
  · rw [ite_eq_left h1]
    have hle : (r1 - q * (r2 / b)) / a ≤ 0 := by
      have : r1 - q * (r2 / b) = (b * r1 - q * r2) / b := by field_simp [hb.ne']
      rw [this, div_div]; exact div_nonpos_of_nonpos_of_nonneg h1 (mul_pos hb ha).le
    rw [clamp01_def, clampBox_def, Set.projIcc_of_le_left zero_le_one hle, mul_zero, add_zero]
    field_simp [hb.ne']; ring
  · rw [ite_eq_right h1]
    by_cases h2 : a * b - q ^ 2 ≤ b * r1 - q * r2
    · rw [ite_eq_left h2]
      have hge : 1 ≤ (r1 - q * ((r2 - q) / b)) / a := by
        rw [one_le_div ha]
        have : r1 - q * ((r2 - q) / b) - a = ((b * r1 - q * r2) - (a * b - q ^ 2)) / b := by
          field_simp [hb.ne']; ring
        linarith [div_nonneg (sub_nonneg.mpr h2) hb.le]
      rw [clamp01_def, clampBox_def, Set.projIcc_of_right_le zero_le_one hge, mul_one]
      field_simp [hb.ne']; ring
    · rw [ite_eq_right h2]
      have hlt1 : 0 < b * r1 - q * r2 := lt_of_not_ge h1
      have hlt2 : b * r1 - q * r2 < a * b - q ^ 2 := lt_of_not_ge h2
      have hmem : (r1 - q * ((a * r2 - q * r1) / (a * b - q ^ 2))) / a ∈ Icc 0 1 := by
        have hD' : b * a - q ^ 2 ≠ 0 := by intro h; apply hD.ne'; linarith
        have heq : (r1 - q * ((a * r2 - q * r1) / (a * b - q ^ 2))) / a =
            (b * r1 - q * r2) / (a * b - q ^ 2) := by
          field_simp [ha.ne', hD.ne', hD']; ring
        rw [heq]; exact ⟨div_nonneg hlt1.le hD.le, (div_le_one hD).mpr hlt2.le⟩
      rw [clamp01_eq_self hmem]
      have hD' : b * a - q ^ 2 ≠ 0 := by intro h; apply hD.ne'; linarith
      field_simp [ha.ne', hD.ne', hD']; ring

private lemma quad2DReducedSlope_strictMono {a q b r1 r2 y₁ y₂ : ℝ} (ha : 0 < a)
    (hy : y₁ ≤ y₂) :
    ((a * b - q ^ 2) / a) * (y₂ - y₁) ≤
      quad2DReducedSlope a q b r1 r2 y₂ - quad2DReducedSlope a q b r1 r2 y₁ := by
  dsimp only [quad2DReducedSlope]
  have hdiff : (b * y₂ + q * clamp01 ((r1 - q * y₂) / a) - r2) -
      (b * y₁ + q * clamp01 ((r1 - q * y₁) / a) - r2) =
      b * (y₂ - y₁) + q * (clamp01 ((r1 - q * y₂) / a) - clamp01 ((r1 - q * y₁) / a)) := by ring
  rw [hdiff]
  have hlip : |q * (clamp01 ((r1 - q * y₂) / a) - clamp01 ((r1 - q * y₁) / a))| ≤
      (q ^ 2 / a) * (y₂ - y₁) := by
    rw [abs_mul]
    have hc := abs_clamp01_sub_le ((r1 - q * y₂) / a) ((r1 - q * y₁) / a)
    have hz : |(r1 - q * y₂) / a - (r1 - q * y₁) / a| = (|q| / a) * (y₂ - y₁) := by
      rw [show (r1 - q * y₂) / a - (r1 - q * y₁) / a = (-q / a) * (y₂ - y₁) by ring,
        abs_mul, abs_div, abs_neg, abs_of_pos ha, abs_of_nonneg (sub_nonneg.mpr hy)]
    refine (mul_le_mul_of_nonneg_left (hc.trans_eq hz) (abs_nonneg q)).trans_eq ?_
    calc |q| * ((|q| / a) * (y₂ - y₁)) = (|q| ^ 2 / a) * (y₂ - y₁) := by ring
      _ = (q ^ 2 / a) * (y₂ - y₁) := by rw [sq_abs]
  have hneg := (neg_le_abs _).trans hlip
  have hsplit : ((a * b - q ^ 2) / a) * (y₂ - y₁) = b * (y₂ - y₁) - (q ^ 2 / a) * (y₂ - y₁) := by
    rw [sub_div, mul_div_cancel_left₀ _ ha.ne', sub_mul]
  linarith

private lemma quad2DBoxMin_kkt {a q b r1 r2 x y : ℝ} (ha : 0 < a) (hD : 0 < a * b - q ^ 2)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    0 ≤ (a * quad2DBoxMinX a q b r1 r2 + q * quad2DBoxMinY a q b r1 r2 - r1) *
          (x - quad2DBoxMinX a q b r1 r2) +
        (q * quad2DBoxMinX a q b r1 r2 + b * quad2DBoxMinY a q b r1 r2 - r2) *
          (y - quad2DBoxMinY a q b r1 r2) := by
  have hb : 0 < b := by have := sq_nonneg q; nlinarith [ha]
  set y0 := quad2DUnconstrainedY a q b r1 r2
  set yS := quad2DBoxMinY a q b r1 r2
  set xS := quad2DBoxMinX a q b r1 r2
  have hx_term : 0 ≤ (a * xS + q * yS - r1) * (x - xS) := by
    have hvi : 0 ≤ (xS - (r1 - q * yS) / a) * (x - xS) := by
      rcases le_total ((r1 - q * yS) / a) 0 with hz | hz
      · have hx0 : xS = 0 := by
          dsimp only [xS, quad2DBoxMinX]
          rw [clamp01_def, clampBox_def, Set.projIcc_of_le_left zero_le_one hz]
        rw [hx0, zero_sub, sub_zero]; exact mul_nonneg (neg_nonneg.mpr hz) hx.1
      · rcases le_total ((r1 - q * yS) / a) 1 with hz1 | hz1
        · have hx_eq : xS = (r1 - q * yS) / a := by
            dsimp only [xS, quad2DBoxMinX]; exact clamp01_eq_self ⟨hz, hz1⟩
          rw [hx_eq, sub_self, zero_mul]
        · have hx1 : xS = 1 := by
            dsimp only [xS, quad2DBoxMinX]
            rw [clamp01_def, clampBox_def, Set.projIcc_of_right_le zero_le_one hz1]
          rw [hx1]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz1) (sub_nonpos.mpr hx.2)
    have heq : (a * xS + q * yS - r1) * (x - xS) =
        a * ((xS - (r1 - q * yS) / a) * (x - xS)) := by field_simp [ha.ne']; ring
    rw [heq]; exact mul_nonneg ha.le hvi
  have hy_term : 0 ≤ (q * xS + b * yS - r2) * (y - yS) := by
    have hslope : q * xS + b * yS - r2 = quad2DReducedSlope a q b r1 r2 yS := by
      dsimp only [quad2DReducedSlope, xS, quad2DBoxMinX]; ring
    rw [hslope]
    have h0 := quad2DReducedSlope_zero (a := a) (q := q) (b := b) (r1 := r1) (r2 := r2) ha hb hD
    rcases le_total y0 0 with hy0 | hy0
    · have hyS : yS = 0 := by
        dsimp only [yS, quad2DBoxMinY]
        rw [clamp01_def, clampBox_def, Set.projIcc_of_le_left zero_le_one hy0]
      have hs := quad2DReducedSlope_strictMono (a := a) (q := q) (b := b) (r1 := r1) (r2 := r2)
        ha (hyS.symm ▸ hy0)
      have hnonneg : 0 ≤ ((a * b - q ^ 2) / a) * (yS - y0) :=
        mul_nonneg (div_pos hD ha).le (sub_nonneg.mpr (hyS.symm ▸ hy0))
      have hpos : 0 ≤ quad2DReducedSlope a q b r1 r2 yS := by linarith
      rw [hyS, sub_zero]; exact mul_nonneg (hyS ▸ hpos) hy.1
    · rcases le_total y0 1 with hy1 | hy1
      · have hyS : yS = y0 := by
          dsimp only [yS, quad2DBoxMinY]; exact clamp01_eq_self ⟨hy0, hy1⟩
        rw [hyS, h0, zero_mul]
      · have hyS : yS = 1 := by
          dsimp only [yS, quad2DBoxMinY]
          rw [clamp01_def, clampBox_def, Set.projIcc_of_right_le zero_le_one hy1]
        have hs := quad2DReducedSlope_strictMono (a := a) (q := q) (b := b) (r1 := r1) (r2 := r2)
          ha (hyS.symm ▸ hy1)
        have hnonneg : 0 ≤ ((a * b - q ^ 2) / a) * (y0 - yS) :=
          mul_nonneg (div_pos hD ha).le (sub_nonneg.mpr (hyS.symm ▸ hy1))
        have hneg : quad2DReducedSlope a q b r1 r2 yS ≤ 0 := by linarith
        rw [hyS]; exact mul_nonneg_of_nonpos_of_nonpos (hyS ▸ hneg) (sub_nonpos.mpr hy.2)
  exact add_nonneg hx_term hy_term

private lemma quad2DBoxMin_sub_le {a q₁ b₁ r1₁ r2₁ q₂ b₂ r1₂ r2₂ μ₁ : ℝ}
    (ha : 0 < a) (hμ₁ : 0 < μ₁) (hD₁ : 0 < a * b₁ - q₁ ^ 2) (hD₂ : 0 < a * b₂ - q₂ ^ 2)
    (hcoerc : ∀ dx dy : ℝ, μ₁ * (dx ^ 2 + dy ^ 2) ≤ a * dx ^ 2 + 2 * q₁ * dx * dy + b₁ * dy ^ 2) :
    Real.sqrt ((quad2DBoxMinX a q₁ b₁ r1₁ r2₁ - quad2DBoxMinX a q₂ b₂ r1₂ r2₂) ^ 2 +
        (quad2DBoxMinY a q₁ b₁ r1₁ r2₁ - quad2DBoxMinY a q₂ b₂ r1₂ r2₂) ^ 2) ≤
      (2 * |q₁ - q₂| + |b₁ - b₂| + |r1₁ - r1₂| + |r2₁ - r2₂|) / μ₁ := by
  set x₁ := quad2DBoxMinX a q₁ b₁ r1₁ r2₁; set y₁ := quad2DBoxMinY a q₁ b₁ r1₁ r2₁
  set x₂ := quad2DBoxMinX a q₂ b₂ r1₂ r2₂; set y₂ := quad2DBoxMinY a q₂ b₂ r1₂ r2₂
  have hx₁ : x₁ ∈ Icc 0 1 := clamp01_mem_Icc _; have hy₁ : y₁ ∈ Icc 0 1 := clamp01_mem_Icc _
  have hx₂ : x₂ ∈ Icc 0 1 := clamp01_mem_Icc _; have hy₂ : y₂ ∈ Icc 0 1 := clamp01_mem_Icc _
  have hkkt1 := quad2DBoxMin_kkt (a := a) (q := q₁) (b := b₁) (r1 := r1₁) (r2 := r2₁)
    ha hD₁ hx₂ hy₂
  have hkkt2 := quad2DBoxMin_kkt (a := a) (q := q₂) (b := b₂) (r1 := r1₂) (r2 := r2₂)
    ha hD₂ hx₁ hy₁
  set dx := x₁ - x₂; set dy := y₁ - y₂
  set g1 := (q₂ - q₁) * y₂ - (r1₂ - r1₁)
  set g2 := (q₂ - q₁) * x₂ + (b₂ - b₁) * y₂ - (r2₂ - r2₁)
  have hsum : a * dx ^ 2 + 2 * q₁ * dx * dy + b₁ * dy ^ 2 ≤ g1 * dx + g2 * dy := by
    have hid : a * dx ^ 2 + 2 * q₁ * dx * dy + b₁ * dy ^ 2 - (g1 * dx + g2 * dy) =
        -((a * x₁ + q₁ * y₁ - r1₁) * (x₂ - x₁) + (q₁ * x₁ + b₁ * y₁ - r2₁) * (y₂ - y₁)) -
        ((a * x₂ + q₂ * y₂ - r1₂) * (x₁ - x₂) + (q₂ * x₂ + b₂ * y₂ - r2₂) * (y₁ - y₂)) := by
      dsimp only [dx, dy, g1, g2]; ring
    linarith
  set r := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hdx_le : |dx| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hdy_le : |dy| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hg1 : |g1| ≤ |q₁ - q₂| + |r1₁ - r1₂| := by
    dsimp only [g1]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_sub_comm q₂ q₁, abs_sub_comm r1₂ r1₁]
    have hy2a : |y₂| ≤ 1 := by rw [abs_of_nonneg hy₂.1]; exact hy₂.2
    linarith [mul_le_mul_of_nonneg_left hy2a (abs_nonneg (q₁ - q₂))]
  have hg2 : |g2| ≤ |q₁ - q₂| + |b₁ - b₂| + |r2₁ - r2₂| := by
    dsimp only [g2]; refine (abs_sub _ _).trans ?_; refine add_le_add ?_ (by rw [abs_sub_comm])
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_sub_comm q₂ q₁, abs_sub_comm b₂ b₁]
    have hx2a : |x₂| ≤ 1 := by rw [abs_of_nonneg hx₂.1]; exact hx₂.2
    have hy2a : |y₂| ≤ 1 := by rw [abs_of_nonneg hy₂.1]; exact hy₂.2
    linarith [mul_le_mul_of_nonneg_left hx2a (abs_nonneg (q₁ - q₂)),
      mul_le_mul_of_nonneg_left hy2a (abs_nonneg (b₁ - b₂))]
  have hlin : g1 * dx + g2 * dy ≤ (|g1| + |g2|) * r := by
    have h1 : g1 * dx ≤ |g1| * r :=
      (le_abs_self (g1 * dx)).trans ((abs_mul g1 dx).symm ▸
        mul_le_mul_of_nonneg_left hdx_le (abs_nonneg g1))
    have h2 : g2 * dy ≤ |g2| * r :=
      (le_abs_self (g2 * dy)).trans ((abs_mul g2 dy).symm ▸
        mul_le_mul_of_nonneg_left hdy_le (abs_nonneg g2))
    linarith
  have hmain : μ₁ * r ^ 2 ≤ (|g1| + |g2|) * r := by
    rw [hr2]; exact (hcoerc dx dy).trans (hsum.trans hlin)
  rcases eq_or_lt_of_le hr0 with h0 | hr_pos
  · rw [← h0]; exact div_nonneg (by positivity) hμ₁.le
  · rw [le_div_iff₀ hμ₁]
    have hmul : μ₁ * r ≤ |g1| + |g2| := by nlinarith
    linarith

/-- Box-constrained optimal susceptible lockdown `λ^{S*} ∈ [0, 1]` (`h_4` component 1). -/
noncomputable def hamiltonianBoxMinLS (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ) : ℝ :=
  quad2DBoxMinX prm.KS (hamiltonianQ prm.beta p u phi psi) (hamiltonianN prm p u phi psi)
    (hamiltonianRHS prm p chi).1 (hamiltonianRHS prm p chi).2

/-- Box-constrained optimal infected lockdown `λ^{I*} ∈ [0, 1]` (`h_4` component 2). -/
noncomputable def hamiltonianBoxMinLI (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ) : ℝ :=
  quad2DBoxMinY prm.KS (hamiltonianQ prm.beta p u phi psi) (hamiltonianN prm p u phi psi)
    (hamiltonianRHS prm p chi).1 (hamiltonianRHS prm p chi).2

/-- Box-constrained optimal recovered lockdown `λ^{R*} ∈ [0, 1]` (`h_4` component 3). -/
noncomputable def hamiltonianBoxMinLR (prm : ModelParams) (p : StateDist) (chi : ℝ) : ℝ :=
  Dynamics.quadControlMinimizer zero_le_one ((1 / 2) * prm.KR)
    (prm.KR * prm.barLR - prm.mR * p .R * chi)

/-- Box-constrained optimal vaccination rate `v* ∈ [0, V]` (`h_4` component 4). -/
noncomputable def hamiltonianBoxMinV (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ) : ℝ :=
  Dynamics.quadControlMinimizer prm.hV.le ((1 / 2) * prm.Kv)
    (prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S + prm.mv * p .S * chi)

/-- Constrained box-optimal principal control tuple `(λ^{S*}, λ^{I*}, λ^{R*}, v*)` on
`[0, 1]^3 × [0, V]` (`h_4`). -/
noncomputable def hamiltonianBoxOpt (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (hamiltonianBoxMinLS prm p u phi psi chi, hamiltonianBoxMinLI prm p u phi psi chi,
    hamiltonianBoxMinLR prm p chi, hamiltonianBoxMinV prm p u phi psi chi)

/-- Euclidean control vector representation `EuclideanSpace ℝ (Fin 4)` of `hamiltonianBoxOpt`
(`h_4` output in `ℝ^4` for fixed-point estimates). -/
noncomputable def hamiltonianBoxPolicyVec (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ) : PolicyVec :=
  WithLp.toLp 2 ![hamiltonianBoxMinLS prm p u phi psi chi,
    hamiltonianBoxMinLI prm p u phi psi chi, hamiltonianBoxMinLR prm p chi,
    hamiltonianBoxMinV prm p u phi psi chi]

/-- Definitional expansion of `hamiltonianBoxOpt`. -/
theorem hamiltonianBoxOpt_def (prm : ModelParams) (p u phi psi : StateDist) (chi : ℝ) :
    hamiltonianBoxOpt prm p u phi psi chi =
      (hamiltonianBoxMinLS prm p u phi psi chi, hamiltonianBoxMinLI prm p u phi psi chi,
        hamiltonianBoxMinLR prm p chi, hamiltonianBoxMinV prm p u phi psi chi) := rfl

/-- Coordinate `0` (`λ^S`) of `hamiltonianBoxPolicyVec`. -/
@[simp, grind =] theorem hamiltonianBoxPolicyVec_apply_zero (prm : ModelParams)
    (p u phi psi : StateDist) (chi : ℝ) :
    hamiltonianBoxPolicyVec prm p u phi psi chi 0 = hamiltonianBoxMinLS prm p u phi psi chi := rfl

/-- Coordinate `1` (`λ^I`) of `hamiltonianBoxPolicyVec`. -/
@[simp, grind =] theorem hamiltonianBoxPolicyVec_apply_one (prm : ModelParams)
    (p u phi psi : StateDist) (chi : ℝ) :
    hamiltonianBoxPolicyVec prm p u phi psi chi 1 = hamiltonianBoxMinLI prm p u phi psi chi := rfl

/-- Coordinate `2` (`λ^R`) of `hamiltonianBoxPolicyVec`. -/
@[simp, grind =] theorem hamiltonianBoxPolicyVec_apply_two (prm : ModelParams)
    (p u phi psi : StateDist) (chi : ℝ) :
    hamiltonianBoxPolicyVec prm p u phi psi chi 2 = hamiltonianBoxMinLR prm p chi := rfl

/-- Coordinate `3` (`v`) of `hamiltonianBoxPolicyVec`. -/
@[simp, grind =] theorem hamiltonianBoxPolicyVec_apply_three (prm : ModelParams)
    (p u phi psi : StateDist) (chi : ℝ) :
    hamiltonianBoxPolicyVec prm p u phi psi chi 3 = hamiltonianBoxMinV prm p u phi psi chi := rfl

/-- `hamiltonianBoxOpt` unconditionally takes values in the admissible control box
`[0, 1]^3 × [0, V]`. -/
theorem hamiltonianBoxOpt_mem (prm : ModelParams) (p u phi psi : StateDist) (chi : ℝ) :
    hamiltonianBoxMinLS prm p u phi psi chi ∈ Icc 0 1 ∧
      hamiltonianBoxMinLI prm p u phi psi chi ∈ Icc 0 1 ∧
      hamiltonianBoxMinLR prm p chi ∈ Icc 0 1 ∧
      hamiltonianBoxMinV prm p u phi psi chi ∈ Icc 0 prm.V :=
  ⟨clamp01_mem_Icc _, clamp01_mem_Icc _,
    Dynamics.quadControlMinimizer_mem_Icc zero_le_one _ _,
    Dynamics.quadControlMinimizer_mem_Icc prm.hV.le _ _⟩

/-- `hamiltonianBoxOpt` satisfies the full 4D KKT variational inequality on `[0, 1]^3 × [0, V]`
whenever `det M = K^S n - q^2 > 0`. -/
theorem hamiltonianBoxOpt_kkt (prm : ModelParams) (p u phi psi : StateDist) (chi : ℝ)
    (hdet : 0 < prm.KS * hamiltonianN prm p u phi psi - hamiltonianQ prm.beta p u phi psi ^ 2)
    {lS lI lR v : ℝ} (hlS : lS ∈ Icc 0 1) (hlI : lI ∈ Icc 0 1)
    (hlR : lR ∈ Icc 0 1) (hv : v ∈ Icc 0 prm.V) :
    let opt := hamiltonianBoxOpt prm p u phi psi chi
    0 ≤ (prm.KS * opt.1 + hamiltonianQ prm.beta p u phi psi * opt.2.1 -
          (hamiltonianRHS prm p chi).1) * (lS - opt.1) +
        (hamiltonianQ prm.beta p u phi psi * opt.1 + hamiltonianN prm p u phi psi * opt.2.1 -
          (hamiltonianRHS prm p chi).2) * (lI - opt.2.1) +
        (prm.KR * opt.2.2.1 - (prm.KR * prm.barLR - prm.mR * p .R * chi)) * (lR - opt.2.2.1) +
        (prm.Kv * opt.2.2.2 - (prm.Kv * prm.barV + p .S * (phi .S - phi .R) -
          (u .S - u .R) * psi .S + prm.mv * p .S * chi)) * (v - opt.2.2.2) := by
  have h12 := quad2DBoxMin_kkt (r1 := (hamiltonianRHS prm p chi).1)
    (r2 := (hamiltonianRHS prm p chi).2) (x := lS) (y := lI) prm.hKS hdet hlS hlI
  set rR := prm.KR * prm.barLR - prm.mR * p .R * chi
  set rv := prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
    prm.mv * p .S * chi
  have hR_gap := Dynamics.quadControlObjective_minimizer_add_sq_le zero_le_one
    (B := (1 / 2) * prm.KR) (a := rR) (c := 0)
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) prm.hKR) hlR
  have hv_gap := Dynamics.quadControlObjective_minimizer_add_sq_le prm.hV.le
    (B := (1 / 2) * prm.Kv) (a := rv) (c := 0)
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) prm.hKv) hv
  set lRS := hamiltonianBoxMinLR prm p chi
  set vS := hamiltonianBoxMinV prm p u phi psi chi
  have hR_kkt : 0 ≤ (prm.KR * lRS - rR) * (lR - lRS) := by
    dsimp only [lRS, hamiltonianBoxMinLR, rR] at hR_gap ⊢
    have heq : Dynamics.quadControlObjective ((1 / 2) * prm.KR)
          (prm.KR * prm.barLR - prm.mR * p .R * chi) 0 lR -
        Dynamics.quadControlObjective ((1 / 2) * prm.KR)
          (prm.KR * prm.barLR - prm.mR * p .R * chi) 0
          (Dynamics.quadControlMinimizer zero_le_one ((1 / 2) * prm.KR)
            (prm.KR * prm.barLR - prm.mR * p .R * chi)) -
        ((1 / 2) * prm.KR) * (lR - Dynamics.quadControlMinimizer zero_le_one ((1 / 2) * prm.KR)
          (prm.KR * prm.barLR - prm.mR * p .R * chi)) ^ 2 =
        (prm.KR * Dynamics.quadControlMinimizer zero_le_one ((1 / 2) * prm.KR)
          (prm.KR * prm.barLR - prm.mR * p .R * chi) -
          (prm.KR * prm.barLR - prm.mR * p .R * chi)) *
        (lR - Dynamics.quadControlMinimizer zero_le_one ((1 / 2) * prm.KR)
          (prm.KR * prm.barLR - prm.mR * p .R * chi)) := by
      simp only [Dynamics.quadControlObjective_apply]; ring
    linarith only [hR_gap, heq]
  have hv_kkt : 0 ≤ (prm.Kv * vS - rv) * (v - vS) := by
    dsimp only [vS, hamiltonianBoxMinV, rv] at hv_gap ⊢
    have heq : Dynamics.quadControlObjective ((1 / 2) * prm.Kv)
          (prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
            prm.mv * p .S * chi) 0 v -
        Dynamics.quadControlObjective ((1 / 2) * prm.Kv)
          (prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
            prm.mv * p .S * chi) 0
          (Dynamics.quadControlMinimizer prm.hV.le ((1 / 2) * prm.Kv)
            (prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
              prm.mv * p .S * chi)) -
        ((1 / 2) * prm.Kv) * (v - Dynamics.quadControlMinimizer prm.hV.le ((1 / 2) * prm.Kv)
          (prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
            prm.mv * p .S * chi)) ^ 2 =
        (prm.Kv * Dynamics.quadControlMinimizer prm.hV.le ((1 / 2) * prm.Kv)
          (prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
            prm.mv * p .S * chi) -
          (prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
            prm.mv * p .S * chi)) *
        (v - Dynamics.quadControlMinimizer prm.hV.le ((1 / 2) * prm.Kv)
          (prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
            prm.mv * p .S * chi)) := by
      simp only [Dynamics.quadControlObjective_apply]; ring
    linarith only [hv_gap, heq]
  exact add_nonneg (add_nonneg h12 hR_kkt) hv_kkt

/-- **Strong-convexity variational gap on `[0, 1]^3 × [0, V]` for `hamiltonianBoxOpt`** under
`IsShortConvexHorizon prm`. -/
theorem hamiltonianBoxOpt_strongConvex_gap {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm)
    (chi : ℝ) {lS lI lR v : ℝ} (hlS : lS ∈ Icc 0 1) (hlI : lI ∈ Icc 0 1)
    (hlR : lR ∈ Icc 0 1) (hv : v ∈ Icc 0 prm.V) :
    let opt := hamiltonianBoxOpt prm p u phi psi chi
    principalHamiltonian prm p u phi psi chi opt.1 opt.2.1 opt.2.2.1 opt.2.2.2 +
        (1 / 2) * fullHessianStrongConvexConst prm *
          ((lS - opt.1) ^ 2 + (lI - opt.2.1) ^ 2 + (lR - opt.2.2.1) ^ 2 + (v - opt.2.2.2) ^ 2) ≤
      principalHamiltonian prm p u phi psi chi lS lI lR v := by
  have hDet := det_hessian_ge_of_isShortConvexHorizon hShort hp hu hphi hpsi
  have hdet_pos : 0 < prm.KS * hamiltonianN prm p u phi psi -
      hamiltonianQ prm.beta p u phi psi ^ 2 := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) prm.hKS) prm.hKI; linarith
  have hkkt := hamiltonianBoxOpt_kkt prm p u phi psi chi hdet_pos hlS hlI hlR hv
  dsimp only at hkkt ⊢
  set opt := hamiltonianBoxOpt prm p u phi psi chi
  have hid : principalHamiltonian prm p u phi psi chi lS lI lR v -
      principalHamiltonian prm p u phi psi chi opt.1 opt.2.1 opt.2.2.1 opt.2.2.2 =
      ((prm.KS * opt.1 + hamiltonianQ prm.beta p u phi psi * opt.2.1 -
          (hamiltonianRHS prm p chi).1) * (lS - opt.1) +
        (hamiltonianQ prm.beta p u phi psi * opt.1 + hamiltonianN prm p u phi psi * opt.2.1 -
          (hamiltonianRHS prm p chi).2) * (lI - opt.2.1) +
        (prm.KR * opt.2.2.1 - (prm.KR * prm.barLR - prm.mR * p .R * chi)) * (lR - opt.2.2.1) +
        (prm.Kv * opt.2.2.2 - (prm.Kv * prm.barV + p .S * (phi .S - phi .R) -
          (u .S - u .R) * psi .S + prm.mv * p .S * chi)) * (v - opt.2.2.2)) +
      (1 / 2) * (prm.KS * (lS - opt.1) ^ 2 +
        2 * hamiltonianQ prm.beta p u phi psi * (lS - opt.1) * (lI - opt.2.1) +
        hamiltonianN prm p u phi psi * (lI - opt.2.1) ^ 2 +
        prm.KR * (lR - opt.2.2.1) ^ 2 + prm.Kv * (v - opt.2.2.2) ^ 2) := by
    rw [principalHamiltonian_quadratic_controls prm p u phi psi chi lS lI lR v,
      principalHamiltonian_quadratic_controls prm p u phi psi chi
        opt.1 opt.2.1 opt.2.2.1 opt.2.2.2]; ring
  have hlow := fullQuad_form_ge_strongConvex hShort hp hu hphi hpsi
    (lS - opt.1) (lI - opt.2.1) (lR - opt.2.2.1) (v - opt.2.2.2)
  linarith

/-- Global constrained optimality of `hamiltonianBoxOpt` over `[0, 1]^3 × [0, V]`. -/
theorem isMinOn_hamiltonianBoxOpt {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) (chi : ℝ) :
    IsMinOn (fun x : ℝ × ℝ × ℝ × ℝ =>
        principalHamiltonian prm p u phi psi chi x.1 x.2.1 x.2.2.1 x.2.2.2)
      {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc 0 1 ∧ x.2.1 ∈ Icc 0 1 ∧ x.2.2.1 ∈ Icc 0 1 ∧
        x.2.2.2 ∈ Icc 0 prm.V}
      (hamiltonianBoxOpt prm p u phi psi chi) := by
  rw [isMinOn_iff]; rintro ⟨lS, lI, lR, v⟩ ⟨hlS, hlI, hlR, hv⟩
  have hgap := hamiltonianBoxOpt_strongConvex_gap hShort hp hu hphi hpsi chi hlS hlI hlR hv
  have hμ := (fullHessianStrongConvexConst_pos prm).le
  have hnn : 0 ≤ (1 / 2 : ℝ) * fullHessianStrongConvexConst prm *
      ((lS - (hamiltonianBoxOpt prm p u phi psi chi).1) ^ 2 +
        (lI - (hamiltonianBoxOpt prm p u phi psi chi).2.1) ^ 2 +
        (lR - (hamiltonianBoxOpt prm p u phi psi chi).2.2.1) ^ 2 +
        (v - (hamiltonianBoxOpt prm p u phi psi chi).2.2.2) ^ 2) := by positivity
  linarith

/-- Uniqueness of the box-constrained minimizer of `principalHamiltonian` on `[0, 1]^3 × [0, V]`.
-/
theorem eq_hamiltonianBoxOpt_of_isMinOn {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) (chi : ℝ)
    {x : ℝ × ℝ × ℝ × ℝ}
    (hx : x ∈ {y : ℝ × ℝ × ℝ × ℝ | y.1 ∈ Icc 0 1 ∧ y.2.1 ∈ Icc 0 1 ∧ y.2.2.1 ∈ Icc 0 1 ∧
      y.2.2.2 ∈ Icc 0 prm.V})
    (hmin : IsMinOn (fun y : ℝ × ℝ × ℝ × ℝ =>
        principalHamiltonian prm p u phi psi chi y.1 y.2.1 y.2.2.1 y.2.2.2)
      {y : ℝ × ℝ × ℝ × ℝ | y.1 ∈ Icc 0 1 ∧ y.2.1 ∈ Icc 0 1 ∧ y.2.2.1 ∈ Icc 0 1 ∧
        y.2.2.2 ∈ Icc 0 prm.V} x) :
    x = hamiltonianBoxOpt prm p u phi psi chi := by
  rcases x with ⟨lS, lI, lR, v⟩
  set opt := hamiltonianBoxOpt prm p u phi psi chi
  have hmem := hamiltonianBoxOpt_mem prm p u phi psi chi
  have hle : principalHamiltonian prm p u phi psi chi lS lI lR v ≤
      principalHamiltonian prm p u phi psi chi opt.1 opt.2.1 opt.2.2.1 opt.2.2.2 :=
    isMinOn_iff.mp hmin opt ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩
  have hgap := hamiltonianBoxOpt_strongConvex_gap hShort hp hu hphi hpsi chi
    hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  have hc : 0 < (1 / 2 : ℝ) * fullHessianStrongConvexConst prm :=
    mul_pos (by norm_num) (fullHessianStrongConvexConst_pos prm)
  have hbound : (1 / 2 : ℝ) * fullHessianStrongConvexConst prm *
      ((lS - opt.1) ^ 2 + (lI - opt.2.1) ^ 2 + (lR - opt.2.2.1) ^ 2 + (v - opt.2.2.2) ^ 2) ≤
      0 := by linarith
  obtain ⟨e1, e2, e3, e4⟩ := eq_of_mul_add4_sq_le_zero' hc hbound
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

/-- Complete equivalence characterizing constrained minimizers of `principalHamiltonian` on
`[0, 1]^3 × [0, V]`. -/
theorem isMinOn_hamiltonianBoxOpt_iff {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) (chi : ℝ)
    {x : ℝ × ℝ × ℝ × ℝ}
    (hx : x ∈ {y : ℝ × ℝ × ℝ × ℝ | y.1 ∈ Icc 0 1 ∧ y.2.1 ∈ Icc 0 1 ∧ y.2.2.1 ∈ Icc 0 1 ∧
      y.2.2.2 ∈ Icc 0 prm.V}) :
    IsMinOn (fun y : ℝ × ℝ × ℝ × ℝ =>
        principalHamiltonian prm p u phi psi chi y.1 y.2.1 y.2.2.1 y.2.2.2)
      {y : ℝ × ℝ × ℝ × ℝ | y.1 ∈ Icc 0 1 ∧ y.2.1 ∈ Icc 0 1 ∧ y.2.2.1 ∈ Icc 0 1 ∧
        y.2.2.2 ∈ Icc 0 prm.V} x ↔
      x = hamiltonianBoxOpt prm p u phi psi chi :=
  ⟨eq_hamiltonianBoxOpt_of_isMinOn hShort hp hu hphi hpsi chi hx,
    fun h => h ▸ isMinOn_hamiltonianBoxOpt hShort hp hu hphi hpsi chi⟩

/-- Interior recovery: whenever `hamiltonianUnconstrainedOpt` lies inside `[0, 1]^3 × [0, V]`,
`hamiltonianBoxOpt` equals `hamiltonianUnconstrainedOpt` and satisfies `eq:smfe_control`. -/
theorem hamiltonianBoxOpt_eq_unconstrained_of_mem {prm : ModelParams}
    (hShort : IsShortConvexHorizon prm) {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) (chi : ℝ)
    (hmem : (hamiltonianUnconstrainedOpt prm p u phi psi chi).1 ∈ Icc 0 1 ∧
      (hamiltonianUnconstrainedOpt prm p u phi psi chi).2.1 ∈ Icc 0 1 ∧
      (hamiltonianUnconstrainedOpt prm p u phi psi chi).2.2.1 ∈ Icc 0 1 ∧
      (hamiltonianUnconstrainedOpt prm p u phi psi chi).2.2.2 ∈ Icc 0 prm.V) :
    hamiltonianBoxOpt prm p u phi psi chi = hamiltonianUnconstrainedOpt prm p u phi psi chi := by
  have hDet := det_hessian_ge_of_isShortConvexHorizon hShort hp hu hphi hpsi
  have hdet_pos : 0 < prm.KS * hamiltonianN prm p u phi psi -
      hamiltonianQ prm.beta p u phi psi ^ 2 := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) prm.hKS) prm.hKI; linarith
  have hmin_univ := isMinOn_univ_hamiltonianUnconstrainedOpt prm p u phi psi chi hdet_pos
  have hmin_box : IsMinOn (fun y : ℝ × ℝ × ℝ × ℝ =>
        principalHamiltonian prm p u phi psi chi y.1 y.2.1 y.2.2.1 y.2.2.2)
      {y : ℝ × ℝ × ℝ × ℝ | y.1 ∈ Icc 0 1 ∧ y.2.1 ∈ Icc 0 1 ∧ y.2.2.1 ∈ Icc 0 1 ∧
        y.2.2.2 ∈ Icc 0 prm.V} (hamiltonianUnconstrainedOpt prm p u phi psi chi) :=
    hmin_univ.of_subset (subset_univ _)
  exact (eq_hamiltonianBoxOpt_of_isMinOn hShort hp hu hphi hpsi chi hmem hmin_box).symm

/-- Lipschitz constant of `hamiltonianQ` in `(p, u, φ, ψ)` over the bounded region. -/
noncomputable def hQ_lipConst (prm : ModelParams) : ℝ :=
  4 * prm.beta * barPhi prm + 2 * prm.beta * barU prm * barPsi prm +
    2 * prm.beta * barPsi prm + 2 * prm.beta + prm.beta * barU prm

/-- Definitional expansion of `hQ_lipConst`. -/
theorem hQ_lipConst_def (prm : ModelParams) : hQ_lipConst prm =
    4 * prm.beta * barPhi prm + 2 * prm.beta * barU prm * barPsi prm +
      2 * prm.beta * barPsi prm + 2 * prm.beta + prm.beta * barU prm := rfl

/-- Lipschitz constant of `hamiltonianN` in `(p, u, φ, ψ)` over the bounded region. -/
noncomputable def hN_lipConst (prm : ModelParams) : ℝ :=
  6 * prm.beta ^ 2 * barU prm * barPhi prm + prm.beta ^ 2 * barU prm ^ 2 * barPsi prm +
    4 * prm.beta ^ 2 * barPhi prm + 2 * prm.beta ^ 2 * barU prm * barPsi prm +
    2 * prm.beta ^ 2 * barU prm + (1 / 2) * prm.beta ^ 2 * barU prm ^ 2

/-- Definitional expansion of `hN_lipConst`. -/
theorem hN_lipConst_def (prm : ModelParams) : hN_lipConst prm =
    6 * prm.beta ^ 2 * barU prm * barPhi prm + prm.beta ^ 2 * barU prm ^ 2 * barPsi prm +
      4 * prm.beta ^ 2 * barPhi prm + 2 * prm.beta ^ 2 * barU prm * barPsi prm +
      2 * prm.beta ^ 2 * barU prm + (1 / 2) * prm.beta ^ 2 * barU prm ^ 2 := rfl

/-- Uniform Lipschitz constant `C_4 > 0` of `hamiltonianBoxPolicyVec` (`h_4`) in `(p, u, φ, ψ, χ)`.
-/
noncomputable def h4LipConst (prm : ModelParams) : ℝ :=
  (2 * hQ_lipConst prm + hN_lipConst prm + (prm.mS + prm.mI) * (barChi prm + 1)) /
      hessianStrongConvexConst prm +
    (prm.mR * (barChi prm + 1)) / prm.KR +
    (2 * barPhi prm + 2 * barPsi prm + 2 * barU prm + 2 + prm.mv * (barChi prm + 1)) / prm.Kv

/-- Definitional expansion of `h4LipConst`. -/
theorem h4LipConst_def (prm : ModelParams) : h4LipConst prm =
    (2 * hQ_lipConst prm + hN_lipConst prm + (prm.mS + prm.mI) * (barChi prm + 1)) /
        hessianStrongConvexConst prm +
      (prm.mR * (barChi prm + 1)) / prm.KR +
      (2 * barPhi prm + 2 * barPsi prm + 2 * barU prm + 2 + prm.mv * (barChi prm + 1)) /
        prm.Kv := rfl

/-- Positivity of `h4LipConst`. -/
theorem h4LipConst_pos (prm : ModelParams) : 0 < h4LipConst prm := by
  rw [h4LipConst_def, hQ_lipConst_def, hN_lipConst_def]
  have h1 := prm.hbeta.le; have h2 := (barU_pos prm).le; have h3 := barPhi_nonneg prm
  have h4 := barPsi_nonneg prm; have h5 := (barChi_pos prm).le; have h6 := prm.hmS.le
  have h7 := prm.hmI.le; have h8 := prm.hmR; have h9 := prm.hmv.le
  have h10 := hessianStrongConvexConst_pos prm; have h11 := prm.hKR; have h12 := prm.hKv
  positivity

private lemma abs_hamiltonianQ_sub_le {prm : ModelParams}
    {p₁ p₂ u₁ u₂ phi₁ phi₂ psi₁ psi₂ : StateDist} (hp₁ : p₁ ∈ simplexSet) (hp₂ : p₂ ∈ simplexSet)
    (hu₁ : ∀ e, u₁ e ∈ Icc 0 (barU prm)) (hu₂ : ∀ e, u₂ e ∈ Icc 0 (barU prm))
    (hphi₂ : ‖phi₂‖ ≤ barPhi prm) (hpsi₂ : ‖psi₂‖ ≤ barPsi prm) :
    |hamiltonianQ prm.beta p₁ u₁ phi₁ psi₁ - hamiltonianQ prm.beta p₂ u₂ phi₂ psi₂| ≤
      hQ_lipConst prm * (‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + ‖psi₁ - psi₂‖) := by
  have hp1S := abs_simplex_coord' hp₁ .S; have hp1I := abs_simplex_coord' hp₁ .I
  have hp2S := abs_simplex_coord' hp₂ .S
  have hu1_d : |u₁ .S - u₁ .I| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu₁ .S).1, (hu₁ .I).2], by linarith [(hu₁ .S).2, (hu₁ .I).1]⟩
  have hu2_d : |u₂ .S - u₂ .I| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu₂ .S).1, (hu₂ .I).2], by linarith [(hu₂ .S).2, (hu₂ .I).1]⟩
  have hf2_d : |phi₂ .I - phi₂ .S| ≤ 2 * barPhi prm :=
    (abs_sub_le_two_norm' phi₂ .I .S).trans (by linarith)
  have hs2 : |psi₂ .S| ≤ barPsi prm := (abs_coord_le_norm' psi₂ .S).trans hpsi₂
  have dpI := abs_sub_coord_le_norm' p₁ p₂ .I; have dpS := abs_sub_coord_le_norm' p₁ p₂ .S
  have du := abs_sub_diff_le_two_norm' u₁ u₂ .S .I
  have df := abs_sub_diff_le_two_norm' phi₁ phi₂ .I .S
  have ds := abs_sub_coord_le_norm' psi₁ psi₂ .S
  have ht1 := abs_prod3_sub' hp1I hp1S hf2_d hp2S
    (a₁ := p₁ .I) (b₁ := p₁ .S) (c₁ := phi₁ .I - phi₁ .S)
    (a₂ := p₂ .I) (b₂ := p₂ .S) (c₂ := phi₂ .I - phi₂ .S)
  have ht2 := abs_prod3_sub' hp1I hu1_d hs2 hu2_d
    (a₁ := p₁ .I) (b₁ := u₁ .S - u₁ .I) (c₁ := psi₁ .S)
    (a₂ := p₂ .I) (b₂ := u₂ .S - u₂ .I) (c₂ := psi₂ .S)
  rw [hamiltonianQ_def, hamiltonianQ_def, show (prm.beta * p₁ .I * p₁ .S * (phi₁ .I - phi₁ .S) +
      prm.beta * p₁ .I * (u₁ .S - u₁ .I) * psi₁ .S) -
      (prm.beta * p₂ .I * p₂ .S * (phi₂ .I - phi₂ .S) +
        prm.beta * p₂ .I * (u₂ .S - u₂ .I) * psi₂ .S) =
      prm.beta * (p₁ .I * p₁ .S * (phi₁ .I - phi₁ .S) - p₂ .I * p₂ .S * (phi₂ .I - phi₂ .S)) +
      prm.beta * (p₁ .I * (u₁ .S - u₁ .I) * psi₁ .S - p₂ .I * (u₂ .S - u₂ .I) * psi₂ .S) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos prm.hbeta, hQ_lipConst_def]
  have hbp := prm.hbeta.le; have hbu := (barU_pos prm).le
  have hbf := barPhi_nonneg prm; have hbs := barPsi_nonneg prm
  have hA : |p₁ .I * p₁ .S * (phi₁ .I - phi₁ .S) - p₂ .I * p₂ .S * (phi₂ .I - phi₂ .S)| ≤
      (4 * barPhi prm) * ‖p₁ - p₂‖ + 2 * ‖phi₁ - phi₂‖ := by
    have h1 := mul_le_mul_of_nonneg_left dpI (mul_nonneg zero_le_one (mul_nonneg zero_le_two hbf))
    have h2 := mul_le_mul_of_nonneg_left dpS (mul_nonneg zero_le_one (mul_nonneg zero_le_two hbf))
    linarith
  have hB : |p₁ .I * (u₁ .S - u₁ .I) * psi₁ .S - p₂ .I * (u₂ .S - u₂ .I) * psi₂ .S| ≤
      barU prm * barPsi prm * ‖p₁ - p₂‖ + 2 * barPsi prm * ‖u₁ - u₂‖ +
        barU prm * ‖psi₁ - psi₂‖ := by
    have h1 := mul_le_mul_of_nonneg_left dpI (mul_nonneg hbu hbs)
    have h2 := mul_le_mul_of_nonneg_left du (mul_nonneg zero_le_one hbs)
    have h3 := mul_le_mul_of_nonneg_left ds (mul_nonneg zero_le_one hbu)
    linarith
  have hm := add_le_add (mul_le_mul_of_nonneg_left hA hbp) (mul_le_mul_of_nonneg_left hB hbp)
  have hlin := le_mul_sum4'
    (show 0 ≤ prm.beta * (4 * barPhi prm + 2 * barU prm * barPsi prm) by positivity)
    (show 0 ≤ prm.beta * (2 * barPsi prm) by positivity)
    (show 0 ≤ prm.beta * 2 by positivity)
    (show 0 ≤ prm.beta * barU prm by positivity)
    (norm_nonneg (p₁ - p₂)) (norm_nonneg (u₁ - u₂))
    (norm_nonneg (phi₁ - phi₂)) (norm_nonneg (psi₁ - psi₂))
  have hdoub : prm.beta * barU prm * barPsi prm * ‖p₁ - p₂‖ ≤
      2 * prm.beta * barU prm * barPsi prm * ‖p₁ - p₂‖ := by
    have hp := mul_nonneg (mul_nonneg hbp (mul_nonneg hbu hbs)) (norm_nonneg (p₁ - p₂))
    linarith
  have hdist1 : prm.beta * (4 * barPhi prm * ‖p₁ - p₂‖ + 2 * ‖phi₁ - phi₂‖) +
      prm.beta * (barU prm * barPsi prm * ‖p₁ - p₂‖ + 2 * barPsi prm * ‖u₁ - u₂‖ +
        barU prm * ‖psi₁ - psi₂‖) ≤
      prm.beta * (4 * barPhi prm + 2 * barU prm * barPsi prm) * ‖p₁ - p₂‖ +
        prm.beta * (2 * barPsi prm) * ‖u₁ - u₂‖ +
        prm.beta * 2 * ‖phi₁ - phi₂‖ + prm.beta * barU prm * ‖psi₁ - psi₂‖ := by linarith
  have hdist2 : (prm.beta * (4 * barPhi prm + 2 * barU prm * barPsi prm) +
        prm.beta * (2 * barPsi prm) + prm.beta * 2 + prm.beta * barU prm) *
      (‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + ‖psi₁ - psi₂‖) =
      (4 * prm.beta * barPhi prm + 2 * prm.beta * barU prm * barPsi prm +
        2 * prm.beta * barPsi prm + 2 * prm.beta + prm.beta * barU prm) *
      (‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + ‖psi₁ - psi₂‖) := by ring
  linarith only [hm, hdist1, hlin, hdist2]

private lemma abs_hamiltonianN_sub_le' {prm : ModelParams}
    {p₁ p₂ u₁ u₂ phi₁ phi₂ psi₁ psi₂ : StateDist} (hp₁ : p₁ ∈ simplexSet) (hp₂ : p₂ ∈ simplexSet)
    (hu₁ : ∀ e, u₁ e ∈ Icc 0 (barU prm)) (hu₂ : ∀ e, u₂ e ∈ Icc 0 (barU prm))
    (hphi₂ : ‖phi₂‖ ≤ barPhi prm) (hpsi₂ : ‖psi₂‖ ≤ barPsi prm) :
    |hamiltonianN prm p₁ u₁ phi₁ psi₁ - hamiltonianN prm p₂ u₂ phi₂ psi₂| ≤
      hN_lipConst prm * (‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + ‖psi₁ - psi₂‖) := by
  have hp1S := abs_simplex_coord' hp₁ .S; have hp1I := abs_simplex_coord' hp₁ .I
  have hp2S := abs_simplex_coord' hp₂ .S; have hp2I := abs_simplex_coord' hp₂ .I
  have hp1I2 : |p₁ .I ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg (p₁ .I)]
  have hp2I2 : |p₂ .I ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg (p₂ .I)]
  have dpI2 : |p₁ .I ^ 2 - p₂ .I ^ 2| ≤ 2 * ‖p₁ - p₂‖ := by
    rw [show p₁ .I ^ 2 - p₂ .I ^ 2 = (p₁ .I + p₂ .I) * (p₁ .I - p₂ .I) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) (abs_sub_coord_le_norm' p₁ p₂ .I)
      (abs_nonneg _) zero_le_two
  have dpS := abs_sub_coord_le_norm' p₁ p₂ .S
  have hu1_d : |u₁ .S - u₁ .I| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu₁ .S).1, (hu₁ .I).2], by linarith [(hu₁ .S).2, (hu₁ .I).1]⟩
  have hu2_d : |u₂ .S - u₂ .I| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu₂ .S).1, (hu₂ .I).2], by linarith [(hu₂ .S).2, (hu₂ .I).1]⟩
  have hu1_d2 : |(u₁ .S - u₁ .I) ^ 2| ≤ barU prm ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu1_d 2
  have hu2_d2 : |(u₂ .S - u₂ .I) ^ 2| ≤ barU prm ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu2_d 2
  have du := abs_sub_diff_le_two_norm' u₁ u₂ .S .I
  have du2 : |(u₁ .S - u₁ .I) ^ 2 - (u₂ .S - u₂ .I) ^ 2| ≤ 4 * barU prm * ‖u₁ - u₂‖ := by
    rw [show (u₁ .S - u₁ .I) ^ 2 - (u₂ .S - u₂ .I) ^ 2 =
      ((u₁ .S - u₁ .I) + (u₂ .S - u₂ .I)) * ((u₁ .S - u₁ .I) - (u₂ .S - u₂ .I)) by ring, abs_mul]
    exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add hu1_d hu2_d)) du (abs_nonneg _)
      (add_nonneg (barU_pos prm).le (barU_pos prm).le)).trans_eq (by ring)
  have hf2_d : |phi₂ .I - phi₂ .S| ≤ 2 * barPhi prm :=
    (abs_sub_le_two_norm' phi₂ .I .S).trans (by linarith)
  have hs2 : |psi₂ .S| ≤ barPsi prm := (abs_coord_le_norm' psi₂ .S).trans hpsi₂
  have df := abs_sub_diff_le_two_norm' phi₁ phi₂ .I .S
  have ds := abs_sub_coord_le_norm' psi₁ psi₂ .S
  have hbu := (barU_pos prm).le; have hbf := barPhi_nonneg prm; have hbs := barPsi_nonneg prm
  have ht1a := abs_prod3_sub' hp1I2 hp1S hu2_d hp2S
    (a₁ := p₁ .I ^ 2) (b₁ := p₁ .S) (c₁ := u₁ .S - u₁ .I)
    (a₂ := p₂ .I ^ 2) (b₂ := p₂ .S) (c₂ := u₂ .S - u₂ .I)
  have hp1_3 : |p₁ .I ^ 2 * p₁ .S * (u₁ .S - u₁ .I)| ≤ barU prm := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hp1I2 hp1S (abs_nonneg _) zero_le_one) hu1_d
      (abs_nonneg _) (mul_nonneg zero_le_one zero_le_one)).trans_eq (by ring)
  have ht1b := abs_prod_bound_sub' hp1_3 hf2_d
    (c₁ := phi₁ .I - phi₁ .S) (a₂ := p₂ .I ^ 2 * p₂ .S * (u₂ .S - u₂ .I))
  have ht1 : |p₁ .I ^ 2 * p₁ .S * (u₁ .S - u₁ .I) * (phi₁ .I - phi₁ .S) -
      p₂ .I ^ 2 * p₂ .S * (u₂ .S - u₂ .I) * (phi₂ .I - phi₂ .S)| ≤
      6 * barU prm * barPhi prm * ‖p₁ - p₂‖ + 4 * barPhi prm * ‖u₁ - u₂‖ +
        2 * barU prm * ‖phi₁ - phi₂‖ := by
    have h3 : |p₁ .I ^ 2 * p₁ .S * (u₁ .S - u₁ .I) - p₂ .I ^ 2 * p₂ .S * (u₂ .S - u₂ .I)| ≤
        3 * barU prm * ‖p₁ - p₂‖ + 2 * ‖u₁ - u₂‖ := by
      have hA := mul_le_mul_of_nonneg_left dpI2 (mul_nonneg zero_le_one hbu)
      have hB := mul_le_mul_of_nonneg_left dpS (mul_nonneg zero_le_one hbu)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two hbf)
    have h5 := mul_le_mul_of_nonneg_left df hbu
    linarith
  have ht2 := abs_prod3_sub' hp1I2 hu1_d2 hs2 hu2_d2
    (a₁ := p₁ .I ^ 2) (b₁ := (u₁ .S - u₁ .I) ^ 2) (c₁ := psi₁ .S)
    (a₂ := p₂ .I ^ 2) (b₂ := (u₂ .S - u₂ .I) ^ 2) (c₂ := psi₂ .S)
  have ht2' : |p₁ .I ^ 2 * (u₁ .S - u₁ .I) ^ 2 * psi₁ .S -
      p₂ .I ^ 2 * (u₂ .S - u₂ .I) ^ 2 * psi₂ .S| ≤
      2 * barU prm ^ 2 * barPsi prm * ‖p₁ - p₂‖ + 4 * barU prm * barPsi prm * ‖u₁ - u₂‖ +
        barU prm ^ 2 * ‖psi₁ - psi₂‖ := by
    have h1 := mul_le_mul_of_nonneg_left dpI2 (mul_nonneg (pow_nonneg hbu 2) hbs)
    have h2 := mul_le_mul_of_nonneg_left du2 (mul_nonneg zero_le_one hbs)
    have h3 := mul_le_mul_of_nonneg_left ds (mul_nonneg zero_le_one (pow_nonneg hbu 2))
    linarith
  rw [hamiltonianN_def, hamiltonianN_def, hN_lipConst_def]
  have hsplit : (prm.KI + prm.beta ^ 2 * p₁ .I ^ 2 * p₁ .S * (u₁ .S - u₁ .I) * (phi₁ .I - phi₁ .S) +
      (1 / 2) * prm.beta ^ 2 * p₁ .I ^ 2 * (u₁ .S - u₁ .I) ^ 2 * psi₁ .S) -
      (prm.KI + prm.beta ^ 2 * p₂ .I ^ 2 * p₂ .S * (u₂ .S - u₂ .I) * (phi₂ .I - phi₂ .S) +
      (1 / 2) * prm.beta ^ 2 * p₂ .I ^ 2 * (u₂ .S - u₂ .I) ^ 2 * psi₂ .S) =
      prm.beta ^ 2 * (p₁ .I ^ 2 * p₁ .S * (u₁ .S - u₁ .I) * (phi₁ .I - phi₁ .S) -
        p₂ .I ^ 2 * p₂ .S * (u₂ .S - u₂ .I) * (phi₂ .I - phi₂ .S)) +
      ((1 / 2) * prm.beta ^ 2) * (p₁ .I ^ 2 * (u₁ .S - u₁ .I) ^ 2 * psi₁ .S -
        p₂ .I ^ 2 * (u₂ .S - u₂ .I) ^ 2 * psi₂ .S) := by ring
  rw [hsplit]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg prm.beta), abs_of_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg prm.beta))]
  have hbp := sq_nonneg prm.beta
  have hm := add_le_add (mul_le_mul_of_nonneg_left ht1 hbp)
    (mul_le_mul_of_nonneg_left ht2' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hbp))
  have hlin := le_mul_sum4'
    (show 0 ≤ 6 * prm.beta ^ 2 * barU prm * barPhi prm + prm.beta ^ 2 * barU prm ^ 2 * barPsi prm
      by positivity)
    (show 0 ≤ 4 * prm.beta ^ 2 * barPhi prm + 2 * prm.beta ^ 2 * barU prm * barPsi prm
      by positivity)
    (show 0 ≤ 2 * prm.beta ^ 2 * barU prm by positivity)
    (show 0 ≤ (1 / 2) * prm.beta ^ 2 * barU prm ^ 2 by positivity)
    (norm_nonneg (p₁ - p₂)) (norm_nonneg (u₁ - u₂))
    (norm_nonneg (phi₁ - phi₂)) (norm_nonneg (psi₁ - psi₂))
  have hdist1 : prm.beta ^ 2 * (6 * barU prm * barPhi prm * ‖p₁ - p₂‖ +
        4 * barPhi prm * ‖u₁ - u₂‖ + 2 * barU prm * ‖phi₁ - phi₂‖) +
      (1 / 2 * prm.beta ^ 2) * (2 * barU prm ^ 2 * barPsi prm * ‖p₁ - p₂‖ +
        4 * barU prm * barPsi prm * ‖u₁ - u₂‖ + barU prm ^ 2 * ‖psi₁ - psi₂‖) =
      (6 * prm.beta ^ 2 * barU prm * barPhi prm + prm.beta ^ 2 * barU prm ^ 2 * barPsi prm) *
        ‖p₁ - p₂‖ +
      (4 * prm.beta ^ 2 * barPhi prm + 2 * prm.beta ^ 2 * barU prm * barPsi prm) * ‖u₁ - u₂‖ +
      (2 * prm.beta ^ 2 * barU prm) * ‖phi₁ - phi₂‖ +
      ((1 / 2) * prm.beta ^ 2 * barU prm ^ 2) * ‖psi₁ - psi₂‖ := by ring
  have hdist2 : ((6 * prm.beta ^ 2 * barU prm * barPhi prm +
          prm.beta ^ 2 * barU prm ^ 2 * barPsi prm) +
        (4 * prm.beta ^ 2 * barPhi prm + 2 * prm.beta ^ 2 * barU prm * barPsi prm) +
        2 * prm.beta ^ 2 * barU prm + (1 / 2) * prm.beta ^ 2 * barU prm ^ 2) =
      (6 * prm.beta ^ 2 * barU prm * barPhi prm + prm.beta ^ 2 * barU prm ^ 2 * barPsi prm +
        4 * prm.beta ^ 2 * barPhi prm + 2 * prm.beta ^ 2 * barU prm * barPsi prm +
        2 * prm.beta ^ 2 * barU prm + (1 / 2) * prm.beta ^ 2 * barU prm ^ 2) := by ring
  rw [hdist2] at hlin
  linarith only [hm, hdist1, hlin]

private lemma abs_hamiltonianBoxMinLR_sub_le {prm : ModelParams} {p₁ p₂ : StateDist}
    {chi₁ chi₂ : ℝ} (hp₁ : p₁ ∈ simplexSet) (hchi₂ : |chi₂| ≤ barChi prm) :
    |hamiltonianBoxMinLR prm p₁ chi₁ - hamiltonianBoxMinLR prm p₂ chi₂| ≤
      (prm.mR * (barChi prm + 1) / prm.KR) * (‖p₁ - p₂‖ + |chi₁ - chi₂|) := by
  have hb := Dynamics.abs_quadControlMinimizer_sub_le zero_le_one
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) prm.hKR)
    (prm.KR * prm.barLR - prm.mR * p₁ .R * chi₁) (prm.KR * prm.barLR - prm.mR * p₂ .R * chi₂)
  rw [show 2 * ((1 / 2 : ℝ) * prm.KR) = prm.KR by ring] at hb
  have hdiff : (prm.KR * prm.barLR - prm.mR * p₁ .R * chi₁) -
      (prm.KR * prm.barLR - prm.mR * p₂ .R * chi₂) = -(prm.mR * (p₁ .R * chi₁ - p₂ .R * chi₂)) := by
    ring
  rw [hdiff, abs_neg, abs_mul, abs_of_pos prm.hmR] at hb
  have hp := abs_prod_bound_sub' (abs_simplex_coord' hp₁ .R) hchi₂ (c₁ := chi₁) (a₂ := p₂ .R)
  have dp := abs_sub_coord_le_norm' p₁ p₂ .R
  have hbc := (barChi_pos prm).le
  have hnp := norm_nonneg (p₁ - p₂); have hnc := abs_nonneg (chi₁ - chi₂)
  have hnum : prm.mR * |p₁ .R * chi₁ - p₂ .R * chi₂| ≤
      prm.mR * (barChi prm + 1) * (‖p₁ - p₂‖ + |chi₁ - chi₂|) := by
    have hA := mul_le_mul_of_nonneg_left dp hbc
    have hB : barChi prm * ‖p₁ - p₂‖ + 1 * |chi₁ - chi₂| ≤
        (barChi prm + 1) * (‖p₁ - p₂‖ + |chi₁ - chi₂|) := by
      have := mul_nonneg hbc hnc; have := mul_nonneg zero_le_one hnp; linarith
    have hhp : |p₁ .R * chi₁ - p₂ .R * chi₂| ≤ (barChi prm + 1) * (‖p₁ - p₂‖ + |chi₁ - chi₂|) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_left hhp prm.hmR.le
    linarith only [h1]
  exact hb.trans ((div_le_div_of_nonneg_right hnum prm.hKR.le).trans_eq (by ring))

private lemma abs_hamiltonianBoxMinV_sub_le {prm : ModelParams}
    {p₁ p₂ u₁ u₂ phi₁ phi₂ psi₁ psi₂ : StateDist} {chi₁ chi₂ : ℝ} (hp₁ : p₁ ∈ simplexSet)
    (hu₁ : ∀ e, u₁ e ∈ Icc 0 (barU prm)) (hphi₂ : ‖phi₂‖ ≤ barPhi prm)
    (hpsi₂ : ‖psi₂‖ ≤ barPsi prm) (hchi₂ : |chi₂| ≤ barChi prm) :
    |hamiltonianBoxMinV prm p₁ u₁ phi₁ psi₁ chi₁ - hamiltonianBoxMinV prm p₂ u₂ phi₂ psi₂ chi₂| ≤
      ((2 * barPhi prm + 2 * barPsi prm + 2 * barU prm + 2 + prm.mv * (barChi prm + 1)) /
        prm.Kv) * (‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + ‖psi₁ - psi₂‖ + |chi₁ - chi₂|) := by
  have hb := Dynamics.abs_quadControlMinimizer_sub_le prm.hV.le
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) prm.hKv)
    (prm.Kv * prm.barV + p₁ .S * (phi₁ .S - phi₁ .R) - (u₁ .S - u₁ .R) * psi₁ .S +
      prm.mv * p₁ .S * chi₁)
    (prm.Kv * prm.barV + p₂ .S * (phi₂ .S - phi₂ .R) - (u₂ .S - u₂ .R) * psi₂ .S +
      prm.mv * p₂ .S * chi₂)
  rw [show 2 * ((1 / 2 : ℝ) * prm.Kv) = prm.Kv by ring] at hb
  have hp1S := abs_simplex_coord' hp₁ .S
  have hu1_d : |u₁ .S - u₁ .R| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu₁ .S).1, (hu₁ .R).2], by linarith [(hu₁ .S).2, (hu₁ .R).1]⟩
  have hf2_d : |phi₂ .S - phi₂ .R| ≤ 2 * barPhi prm :=
    (abs_sub_le_two_norm' phi₂ .S .R).trans (by linarith)
  have hs2 : |psi₂ .S| ≤ barPsi prm := (abs_coord_le_norm' psi₂ .S).trans hpsi₂
  have htA := abs_prod_bound_sub' hp1S hf2_d (c₁ := phi₁ .S - phi₁ .R) (a₂ := p₂ .S)
  have htB := abs_prod_bound_sub' hu1_d hs2 (c₁ := psi₁ .S) (a₂ := u₂ .S - u₂ .R)
  have htC := abs_prod_bound_sub' hp1S hchi₂ (c₁ := chi₁) (a₂ := p₂ .S)
  have dpS := abs_sub_coord_le_norm' p₁ p₂ .S
  have du := abs_sub_diff_le_two_norm' u₁ u₂ .S .R
  have df := abs_sub_diff_le_two_norm' phi₁ phi₂ .S .R
  have ds := abs_sub_coord_le_norm' psi₁ psi₂ .S
  have hmv := prm.hmv.le; have hbc := (barChi_pos prm).le; have hbu := (barU_pos prm).le
  have hbf := barPhi_nonneg prm; have hbs := barPsi_nonneg prm
  have hsplit : (prm.Kv * prm.barV + p₁ .S * (phi₁ .S - phi₁ .R) -
        (u₁ .S - u₁ .R) * psi₁ .S + prm.mv * p₁ .S * chi₁) -
      (prm.Kv * prm.barV + p₂ .S * (phi₂ .S - phi₂ .R) -
        (u₂ .S - u₂ .R) * psi₂ .S + prm.mv * p₂ .S * chi₂) =
      (p₁ .S * (phi₁ .S - phi₁ .R) - p₂ .S * (phi₂ .S - phi₂ .R)) -
      ((u₁ .S - u₁ .R) * psi₁ .S - (u₂ .S - u₂ .R) * psi₂ .S) +
      prm.mv * (p₁ .S * chi₁ - p₂ .S * chi₂) := by ring
  have htri : |(prm.Kv * prm.barV + p₁ .S * (phi₁ .S - phi₁ .R) -
        (u₁ .S - u₁ .R) * psi₁ .S + prm.mv * p₁ .S * chi₁) -
      (prm.Kv * prm.barV + p₂ .S * (phi₂ .S - phi₂ .R) -
        (u₂ .S - u₂ .R) * psi₂ .S + prm.mv * p₂ .S * chi₂)| ≤
      (2 * barPhi prm + prm.mv * barChi prm) * ‖p₁ - p₂‖ +
        (2 * barPsi prm) * ‖u₁ - u₂‖ + 2 * ‖phi₁ - phi₂‖ +
        (barU prm + prm.mv) * (‖psi₁ - psi₂‖ + |chi₁ - chi₂|) := by
    rw [hsplit]
    have h1 : |(p₁ .S * (phi₁ .S - phi₁ .R) - p₂ .S * (phi₂ .S - phi₂ .R)) -
        ((u₁ .S - u₁ .R) * psi₁ .S - (u₂ .S - u₂ .R) * psi₂ .S) +
        prm.mv * (p₁ .S * chi₁ - p₂ .S * chi₂)| ≤
        |p₁ .S * (phi₁ .S - phi₁ .R) - p₂ .S * (phi₂ .S - phi₂ .R)| +
        |(u₁ .S - u₁ .R) * psi₁ .S - (u₂ .S - u₂ .R) * psi₂ .S| +
        prm.mv * |p₁ .S * chi₁ - p₂ .S * chi₂| := by
      refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ?_)
      rw [abs_mul, abs_of_pos prm.hmv]
    have h2 := mul_le_mul_of_nonneg_left dpS (mul_nonneg zero_le_two hbf)
    have h3 := mul_le_mul_of_nonneg_left du hbs
    have h4 := mul_le_mul_of_nonneg_left df zero_le_one
    have h5 := mul_le_mul_of_nonneg_left ds hbu
    have hC_bound : |p₁ .S * chi₁ - p₂ .S * chi₂| ≤ barChi prm * ‖p₁ - p₂‖ + |chi₁ - chi₂| := by
      have := mul_le_mul_of_nonneg_left dpS hbc; linarith
    have h6 := mul_le_mul_of_nonneg_left hC_bound hmv
    have hn4 := norm_nonneg (psi₁ - psi₂); have hnc := abs_nonneg (chi₁ - chi₂)
    have h7 : barU prm * ‖psi₁ - psi₂‖ + prm.mv * |chi₁ - chi₂| ≤
        (barU prm + prm.mv) * (‖psi₁ - psi₂‖ + |chi₁ - chi₂|) := by
      have := mul_nonneg hbu hnc; have := mul_nonneg hmv hn4; linarith
    linarith only [htA, htB, h1, h2, h3, h4, h5, h6, h7]
  have hsum4 := le_mul_sum4'
    (add_nonneg (mul_nonneg zero_le_two hbf) (mul_nonneg hmv hbc))
    (mul_nonneg zero_le_two hbs) zero_le_two (add_nonneg hbu hmv)
    (norm_nonneg (p₁ - p₂)) (norm_nonneg (u₁ - u₂)) (norm_nonneg (phi₁ - phi₂))
    (add_nonneg (norm_nonneg (psi₁ - psi₂)) (abs_nonneg (chi₁ - chi₂)))
  have hB : (2 * barPhi prm + prm.mv * barChi prm + 2 * barPsi prm + 2 + (barU prm + prm.mv)) *
      (‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + (‖psi₁ - psi₂‖ + |chi₁ - chi₂|)) ≤
      (2 * barPhi prm + 2 * barPsi prm + 2 * barU prm + 2 + prm.mv * (barChi prm + 1)) *
        (‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + ‖psi₁ - psi₂‖ + |chi₁ - chi₂|) := by
    have hC := mul_le_mul_of_nonneg_right (show 2 * barPhi prm + prm.mv * barChi prm +
        2 * barPsi prm + 2 + (barU prm + prm.mv) ≤
      2 * barPhi prm + 2 * barPsi prm + 2 * barU prm + 2 + prm.mv * (barChi prm + 1) by linarith)
      (show 0 ≤ ‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + (‖psi₁ - psi₂‖ + |chi₁ - chi₂|) by
        positivity)
    linarith
  exact hb.trans ((div_le_div_of_nonneg_right (htri.trans (hsum4.trans hB)) prm.hKv.le).trans_eq
    (by ring))

/-- **Step 4 uniform Lipschitz continuity of `h_4` (`hamiltonianBoxPolicyVec`)** in
`(p, u, φ, ψ, χ)` over the bounded region under `IsShortConvexHorizon prm`. -/
theorem norm_hamiltonianBoxPolicyVec_sub_le {prm : ModelParams}
    (hShort : IsShortConvexHorizon prm) {p₁ p₂ u₁ u₂ phi₁ phi₂ psi₁ psi₂ : StateDist}
    {chi₁ chi₂ : ℝ} (hp₁ : p₁ ∈ simplexSet) (hp₂ : p₂ ∈ simplexSet)
    (hu₁ : ∀ e, u₁ e ∈ Icc 0 (barU prm)) (hu₂ : ∀ e, u₂ e ∈ Icc 0 (barU prm))
    (hphi₁ : ‖phi₁‖ ≤ barPhi prm) (hphi₂ : ‖phi₂‖ ≤ barPhi prm)
    (hpsi₁ : ‖psi₁‖ ≤ barPsi prm) (hpsi₂ : ‖psi₂‖ ≤ barPsi prm)
    (hchi₂ : |chi₂| ≤ barChi prm) :
    ‖hamiltonianBoxPolicyVec prm p₁ u₁ phi₁ psi₁ chi₁ -
        hamiltonianBoxPolicyVec prm p₂ u₂ phi₂ psi₂ chi₂‖ ≤
      h4LipConst prm * (‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + ‖psi₁ - psi₂‖ + |chi₁ - chi₂|) := by
  let E := ‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + ‖psi₁ - psi₂‖ + |chi₁ - chi₂|
  have hDet₁ := det_hessian_ge_of_isShortConvexHorizon hShort hp₁ hu₁ hphi₁ hpsi₁
  have hDet₂ := det_hessian_ge_of_isShortConvexHorizon hShort hp₂ hu₂ hphi₂ hpsi₂
  have hD₁ : 0 < prm.KS * hamiltonianN prm p₁ u₁ phi₁ psi₁ -
      hamiltonianQ prm.beta p₁ u₁ phi₁ psi₁ ^ 2 := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) prm.hKS) prm.hKI; linarith
  have hD₂ : 0 < prm.KS * hamiltonianN prm p₂ u₂ phi₂ psi₂ -
      hamiltonianQ prm.beta p₂ u₂ phi₂ psi₂ ^ 2 := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) prm.hKS) prm.hKI; linarith
  have h12 := quad2DBoxMin_sub_le (a := prm.KS)
    (q₁ := hamiltonianQ prm.beta p₁ u₁ phi₁ psi₁) (b₁ := hamiltonianN prm p₁ u₁ phi₁ psi₁)
    (r1₁ := (hamiltonianRHS prm p₁ chi₁).1) (r2₁ := (hamiltonianRHS prm p₁ chi₁).2)
    (q₂ := hamiltonianQ prm.beta p₂ u₂ phi₂ psi₂) (b₂ := hamiltonianN prm p₂ u₂ phi₂ psi₂)
    (r1₂ := (hamiltonianRHS prm p₂ chi₂).1) (r2₂ := (hamiltonianRHS prm p₂ chi₂).2)
    prm.hKS (hessianStrongConvexConst_pos prm) hD₁ hD₂
    (fun dx dy => quad2D_form_ge_strongConvex hShort hp₁ hu₁ hphi₁ hpsi₁ dx dy)
  have hq := abs_hamiltonianQ_sub_le (phi₁ := phi₁) (psi₁ := psi₁) hp₁ hp₂ hu₁ hu₂ hphi₂ hpsi₂
  have hn := abs_hamiltonianN_sub_le' (phi₁ := phi₁) (psi₁ := psi₁) hp₁ hp₂ hu₁ hu₂ hphi₂ hpsi₂
  have hE_pc : ‖p₁ - p₂‖ + |chi₁ - chi₂| ≤ E := by
    dsimp only [E]; linarith [norm_nonneg (u₁ - u₂), norm_nonneg (phi₁ - phi₂),
      norm_nonneg (psi₁ - psi₂)]
  have hE_u : ‖p₁ - p₂‖ + ‖u₁ - u₂‖ + ‖phi₁ - phi₂‖ + ‖psi₁ - psi₂‖ ≤ E := by
    dsimp only [E]; linarith [abs_nonneg (chi₁ - chi₂)]
  have hr_sub (m : ℝ) (hm : 0 ≤ m) (c : ℝ) (e : HealthState) (hc : |p₁ e| ≤ 1) :
      |(c - m * p₁ e * chi₁) - (c - m * p₂ e * chi₂)| ≤ m * (barChi prm + 1) * E := by
    have hdiff : (c - m * p₁ e * chi₁) - (c - m * p₂ e * chi₂) =
        -(m * (p₁ e * chi₁ - p₂ e * chi₂)) := by ring
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hm]
    have hp := abs_prod_bound_sub' hc hchi₂ (c₁ := chi₁) (a₂ := p₂ e)
    have dp := abs_sub_coord_le_norm' p₁ p₂ e
    have hbc := (barChi_pos prm).le
    have h1 := mul_le_mul_of_nonneg_left (dp.trans (by linarith : ‖p₁ - p₂‖ ≤ E)) hbc
    have h2 : |chi₁ - chi₂| ≤ E := by linarith [norm_nonneg (p₁ - p₂)]
    have h3 : |p₁ e * chi₁ - p₂ e * chi₂| ≤ (barChi prm + 1) * E := by linarith
    exact (mul_le_mul_of_nonneg_left h3 hm).trans_eq (by ring)
  have hr1 : |(hamiltonianRHS prm p₁ chi₁).1 - (hamiltonianRHS prm p₂ chi₂).1| ≤
      prm.mS * (barChi prm + 1) * E := by
    rw [hamiltonianRHS_def, hamiltonianRHS_def]
    exact hr_sub prm.mS prm.hmS.le (prm.KS * prm.barLS) .S (abs_simplex_coord' hp₁ .S)
  have hr2 : |(hamiltonianRHS prm p₁ chi₁).2 - (hamiltonianRHS prm p₂ chi₂).2| ≤
      prm.mI * (barChi prm + 1) * E := by
    rw [hamiltonianRHS_def, hamiltonianRHS_def]
    exact hr_sub prm.mI prm.hmI.le (prm.KI * prm.barLI) .I (abs_simplex_coord' hp₁ .I)
  have h12_E : Real.sqrt ((hamiltonianBoxMinLS prm p₁ u₁ phi₁ psi₁ chi₁ -
        hamiltonianBoxMinLS prm p₂ u₂ phi₂ psi₂ chi₂) ^ 2 +
      (hamiltonianBoxMinLI prm p₁ u₁ phi₁ psi₁ chi₁ -
        hamiltonianBoxMinLI prm p₂ u₂ phi₂ psi₂ chi₂) ^ 2) ≤
      ((2 * hQ_lipConst prm + hN_lipConst prm + (prm.mS + prm.mI) * (barChi prm + 1)) /
        hessianStrongConvexConst prm) * E := by
    have hQ0 : 0 ≤ hQ_lipConst prm := by
      rw [hQ_lipConst_def]; have h1 := prm.hbeta.le; have h2 := (barU_pos prm).le
      have h3 := barPhi_nonneg prm; have h4 := barPsi_nonneg prm; positivity
    have hN0 : 0 ≤ hN_lipConst prm := by
      rw [hN_lipConst_def]; have h1 := prm.hbeta.le; have h2 := (barU_pos prm).le
      have h3 := barPhi_nonneg prm; have h4 := barPsi_nonneg prm; positivity
    have hqE := hq.trans (mul_le_mul_of_nonneg_left hE_u hQ0)
    have hnE := hn.trans (mul_le_mul_of_nonneg_left hE_u hN0)
    have hnum :
        2 * |hamiltonianQ prm.beta p₁ u₁ phi₁ psi₁ - hamiltonianQ prm.beta p₂ u₂ phi₂ psi₂| +
        |hamiltonianN prm p₁ u₁ phi₁ psi₁ - hamiltonianN prm p₂ u₂ phi₂ psi₂| +
        |(hamiltonianRHS prm p₁ chi₁).1 - (hamiltonianRHS prm p₂ chi₂).1| +
        |(hamiltonianRHS prm p₁ chi₁).2 - (hamiltonianRHS prm p₂ chi₂).2| ≤
        (2 * hQ_lipConst prm + hN_lipConst prm + (prm.mS + prm.mI) * (barChi prm + 1)) * E := by
      linarith
    exact h12.trans
      ((div_le_div_of_nonneg_right hnum (hessianStrongConvexConst_pos prm).le).trans_eq (by ring))
  have hR_E : |hamiltonianBoxMinLR prm p₁ chi₁ - hamiltonianBoxMinLR prm p₂ chi₂| ≤
      (prm.mR * (barChi prm + 1) / prm.KR) * E :=
    (abs_hamiltonianBoxMinLR_sub_le hp₁ hchi₂).trans
      (mul_le_mul_of_nonneg_left hE_pc (div_nonneg (mul_nonneg prm.hmR.le
        (add_nonneg (barChi_pos prm).le zero_le_one)) prm.hKR.le))
  have hv_E := abs_hamiltonianBoxMinV_sub_le (p₂ := p₂) (phi₁ := phi₁) (psi₁ := psi₁)
    (chi₁ := chi₁) (u₂ := u₂) hp₁ hu₁ hphi₂ hpsi₂ hchi₂
  have hnorm_vec : ‖hamiltonianBoxPolicyVec prm p₁ u₁ phi₁ psi₁ chi₁ -
        hamiltonianBoxPolicyVec prm p₂ u₂ phi₂ psi₂ chi₂‖ ≤
      Real.sqrt ((hamiltonianBoxMinLS prm p₁ u₁ phi₁ psi₁ chi₁ -
          hamiltonianBoxMinLS prm p₂ u₂ phi₂ psi₂ chi₂) ^ 2 +
        (hamiltonianBoxMinLI prm p₁ u₁ phi₁ psi₁ chi₁ -
          hamiltonianBoxMinLI prm p₂ u₂ phi₂ psi₂ chi₂) ^ 2) +
      |hamiltonianBoxMinLR prm p₁ chi₁ - hamiltonianBoxMinLR prm p₂ chi₂| +
      |hamiltonianBoxMinV prm p₁ u₁ phi₁ psi₁ chi₁ -
        hamiltonianBoxMinV prm p₂ u₂ phi₂ psi₂ chi₂| := by
    set w := hamiltonianBoxPolicyVec prm p₁ u₁ phi₁ psi₁ chi₁ -
      hamiltonianBoxPolicyVec prm p₂ u₂ phi₂ psi₂ chi₂
    set A := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hA2 : A ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hw_norm : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    rw [← sq_le_sq₀ (norm_nonneg w) (by positivity)]
    have hbound : ‖w‖ ^ 2 ≤ (A + |w 2| + |w 3|) ^ 2 := by
      have hexp : (A + |w 2| + |w 3|) ^ 2 =
          A ^ 2 + |w 2| ^ 2 + |w 3| ^ 2 + 2 * A * |w 2| + 2 * A * |w 3| + 2 * |w 2| * |w 3| := by
        ring
      have p1 : 0 ≤ 2 * (A * |w 2|) := mul_nonneg zero_le_two (mul_nonneg hA0 (abs_nonneg (w 2)))
      have p2 : 0 ≤ 2 * (A * |w 3|) := mul_nonneg zero_le_two (mul_nonneg hA0 (abs_nonneg (w 3)))
      have p3 : 0 ≤ 2 * (|w 2| * |w 3|) :=
        mul_nonneg zero_le_two (mul_nonneg (abs_nonneg (w 2)) (abs_nonneg (w 3)))
      linarith only [hw_norm, hexp, hA2, sq_abs (w 2), sq_abs (w 3), p1, p2, p3]
    exact hbound.trans_eq (by
      simp only [w, PiLp.sub_apply, hamiltonianBoxPolicyVec_apply_two,
        hamiltonianBoxPolicyVec_apply_three]; rfl)
  rw [h4LipConst_def]
  have hsum : Real.sqrt ((hamiltonianBoxMinLS prm p₁ u₁ phi₁ psi₁ chi₁ -
        hamiltonianBoxMinLS prm p₂ u₂ phi₂ psi₂ chi₂) ^ 2 +
      (hamiltonianBoxMinLI prm p₁ u₁ phi₁ psi₁ chi₁ -
        hamiltonianBoxMinLI prm p₂ u₂ phi₂ psi₂ chi₂) ^ 2) +
      |hamiltonianBoxMinLR prm p₁ chi₁ - hamiltonianBoxMinLR prm p₂ chi₂| +
      |hamiltonianBoxMinV prm p₁ u₁ phi₁ psi₁ chi₁ -
        hamiltonianBoxMinV prm p₂ u₂ phi₂ psi₂ chi₂| ≤
      ((2 * hQ_lipConst prm + hN_lipConst prm + (prm.mS + prm.mI) * (barChi prm + 1)) /
          hessianStrongConvexConst prm +
        prm.mR * (barChi prm + 1) / prm.KR +
        (2 * barPhi prm + 2 * barPsi prm + 2 * barU prm + 2 + prm.mv * (barChi prm + 1)) /
          prm.Kv) * E :=
    (add_le_add (add_le_add h12_E hR_E) hv_E).trans_eq (by ring)
  exact hnorm_vec.trans hsum

/-- Continuity of `t ↦ hamiltonianBoxPolicyVec prm (p t) (u t) (φ t) (ψ t) χ` on `[0, T]` along
continuous bounded trajectories `(p, u, φ, ψ)`. -/
theorem continuousOn_hamiltonianBoxPolicyVec_comp {prm : ModelParams}
    (hShort : IsShortConvexHorizon prm) {p u phi psi : ℝ → StateDist} {chi : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 prm.T)) (hu_cont : ContinuousOn u (Icc 0 prm.T))
    (hphi_cont : ContinuousOn phi (Icc 0 prm.T)) (hpsi_cont : ContinuousOn psi (Icc 0 prm.T))
    (hp : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet)
    (hu : ∀ t ∈ Icc 0 prm.T, ∀ e, u t e ∈ Icc 0 (barU prm))
    (hphi : ∀ t ∈ Icc 0 prm.T, ‖phi t‖ ≤ barPhi prm)
    (hpsi : ∀ t ∈ Icc 0 prm.T, ‖psi t‖ ≤ barPsi prm) (hchi : |chi| ≤ barChi prm) :
    ContinuousOn (fun t => hamiltonianBoxPolicyVec prm (p t) (u t) (phi t) (psi t) chi)
      (Icc 0 prm.T) := by
  rw [Metric.continuousOn_iff]; intro t ht ε hε
  have hL := h4LipConst_pos prm
  have hδ : 0 < ε / (4 * h4LipConst prm) := by positivity
  obtain ⟨δp, hδp0, hδp⟩ := Metric.continuousOn_iff.mp hp_cont t ht _ hδ
  obtain ⟨δu, hδu0, hδu⟩ := Metric.continuousOn_iff.mp hu_cont t ht _ hδ
  obtain ⟨δf, hδf0, hδf⟩ := Metric.continuousOn_iff.mp hphi_cont t ht _ hδ
  obtain ⟨δs, hδs0, hδs⟩ := Metric.continuousOn_iff.mp hpsi_cont t ht _ hδ
  refine ⟨min δp (min δu (min δf δs)), lt_min hδp0 (lt_min hδu0 (lt_min hδf0 hδs0)), ?_⟩
  intro s hs hst; rw [dist_eq_norm]
  refine (norm_hamiltonianBoxPolicyVec_sub_le hShort (hp s hs) (hp t ht) (hu s hs) (hu t ht)
    (hphi s hs) (hphi t ht) (hpsi s hs) (hpsi t ht) hchi).trans_lt ?_
  have hp_d : ‖p s - p t‖ < ε / (4 * h4LipConst prm) := by
    simpa [dist_eq_norm] using hδp s hs (lt_of_lt_of_le hst (min_le_left _ _))
  have hu_d : ‖u s - u t‖ < ε / (4 * h4LipConst prm) := by
    simpa [dist_eq_norm] using
      hδu s hs (lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_left _ _)))
  have hf_d : ‖phi s - phi t‖ < ε / (4 * h4LipConst prm) := by
    simpa [dist_eq_norm] using hδf s hs
      (lt_of_lt_of_le hst ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hs_d : ‖psi s - psi t‖ < ε / (4 * h4LipConst prm) := by
    simpa [dist_eq_norm] using hδs s hs
      (lt_of_lt_of_le hst ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hsum : ‖p s - p t‖ + ‖u s - u t‖ + ‖phi s - phi t‖ + ‖psi s - psi t‖ + |chi - chi| <
      ε / h4LipConst prm := by
    have h4 : 4 * (ε / (4 * h4LipConst prm)) = ε / h4LipConst prm := by ring
    rw [sub_self, abs_zero, add_zero]; linarith
  calc h4LipConst prm * (‖p s - p t‖ + ‖u s - u t‖ + ‖phi s - phi t‖ + ‖psi s - psi t‖ +
        |chi - chi|)
    _ < h4LipConst prm * (ε / h4LipConst prm) := mul_lt_mul_of_pos_left hsum hL
    _ = ε := mul_div_cancel₀ _ hL.ne'

/-- Continuous box-valued policy `ContPolicy prm.T` (`h_4` output in `C([0, T], [0, 1]^3 × [0, V])`)
induced by `hamiltonianBoxPolicyVec` along continuous bounded trajectories `(p, u, φ, ψ)`. -/
noncomputable def hamiltonianBoxContPolicy {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : ℝ → StateDist} {chi : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 prm.T)) (hu_cont : ContinuousOn u (Icc 0 prm.T))
    (hphi_cont : ContinuousOn phi (Icc 0 prm.T)) (hpsi_cont : ContinuousOn psi (Icc 0 prm.T))
    (hp : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet)
    (hu : ∀ t ∈ Icc 0 prm.T, ∀ e, u t e ∈ Icc 0 (barU prm))
    (hphi : ∀ t ∈ Icc 0 prm.T, ‖phi t‖ ≤ barPhi prm)
    (hpsi : ∀ t ∈ Icc 0 prm.T, ‖psi t‖ ≤ barPsi prm) (hchi : |chi| ≤ barChi prm) :
    ContPolicy prm.T :=
  ⟨fun t => hamiltonianBoxPolicyVec prm (p t.1) (u t.1) (phi t.1) (psi t.1) chi,
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_hamiltonianBoxPolicyVec_comp hShort
      hp_cont hu_cont hphi_cont hpsi_cont hp hu hphi hpsi hchi)⟩

/-- `hamiltonianBoxContPolicy` lies inside `contPolicyBox prm` (`[0, 1]^3 × [0, V]`). -/
theorem hamiltonianBoxContPolicy_mem {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : ℝ → StateDist} {chi : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 prm.T)) (hu_cont : ContinuousOn u (Icc 0 prm.T))
    (hphi_cont : ContinuousOn phi (Icc 0 prm.T)) (hpsi_cont : ContinuousOn psi (Icc 0 prm.T))
    (hp : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet)
    (hu : ∀ t ∈ Icc 0 prm.T, ∀ e, u t e ∈ Icc 0 (barU prm))
    (hphi : ∀ t ∈ Icc 0 prm.T, ‖phi t‖ ≤ barPhi prm)
    (hpsi : ∀ t ∈ Icc 0 prm.T, ‖psi t‖ ≤ barPsi prm) (hchi : |chi| ≤ barChi prm) :
    hamiltonianBoxContPolicy hShort hp_cont hu_cont hphi_cont hpsi_cont hp hu hphi hpsi hchi ∈
      contPolicyBox prm := fun t =>
  hamiltonianBoxOpt_mem prm (p t.1) (u t.1) (phi t.1) (psi t.1) chi

/-- The `PrincipalPolicy` embedded from `hamiltonianBoxContPolicy` is admissible. -/
theorem isAdmissiblePolicy_hamiltonianBoxContPolicy {prm : ModelParams}
    (hShort : IsShortConvexHorizon prm) {p u phi psi : ℝ → StateDist} {chi : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 prm.T)) (hu_cont : ContinuousOn u (Icc 0 prm.T))
    (hphi_cont : ContinuousOn phi (Icc 0 prm.T)) (hpsi_cont : ContinuousOn psi (Icc 0 prm.T))
    (hp : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet)
    (hu : ∀ t ∈ Icc 0 prm.T, ∀ e, u t e ∈ Icc 0 (barU prm))
    (hphi : ∀ t ∈ Icc 0 prm.T, ‖phi t‖ ≤ barPhi prm)
    (hpsi : ∀ t ∈ Icc 0 prm.T, ‖psi t‖ ≤ barPsi prm) (hchi : |chi| ≤ barChi prm) :
    IsAdmissiblePolicy prm
      ((hamiltonianBoxContPolicy hShort hp_cont hu_cont hphi_cont hpsi_cont hp hu hphi hpsi
        hchi).toPrincipalPolicy prm.hT.le) :=
  ContPolicy.isAdmissiblePolicy
    (hamiltonianBoxContPolicy_mem hShort hp_cont hu_cont hphi_cont hpsi_cont hp hu hphi hpsi hchi)

end BoxMinimizerH4

end Papers.arxiv_2609_19641
