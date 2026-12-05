module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongmeng Xi, "A very short unified proof of
   Dar's conjecture and Log-Brunn--Minkowski in the plane", arXiv:2609.08495,
   https://arxiv.org/abs/2609.08495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_08495/README.md.
-/

public import PaperLib.Geometry.Convex.MixedVolume.Bonnesen
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Definitions for `arXiv:2609.08495`

This module defines the paper's core constructions on canonical `ConvexBody` carriers in
`EuclideanSpace ℝ (Fin n)`:

- `lpMeanVal` and `lpPrefactor`: the $L_p$-mean $((a^p + b^p)/2)^{1/p}$ and prefactor
  $((1 + t^p)/2)^{2/p}$ for $p \in [-\infty, 0]$ (`EReal` with $p \le 0$), together with
  homogeneity, monotonicity, superadditivity, and endpoint continuity ($p \to 0^-$ and
  $p \to -\infty$).
- `lpMeanSet`, `lpMeanBody`: the $L_p$-mean body $\frac{1}{2} \cdot K +_p \frac{1}{2} \cdot L$
  defined as a Wulff shape, coinciding with $K \cap L$ at $p = -\infty$ and the midpoint
  log-combination at $p = 0$.
- `logCombinationSet`, `logCombinationBody`: the log-Brunn--Minkowski combination
  $(1 - \lambda) \cdot K +_0 \lambda \cdot L$ for $\lambda \in [0, 1]$, including the midpoint
  inclusion $\frac{1}{2} \cdot M_{\lambda_1} +_0 \frac{1}{2} \cdot M_{\lambda_2} \subseteq
  M_{(\lambda_1 + \lambda_2)/2}$.
- `maxIntersectionVol`: Dar's maximal translated intersection volume
  $M(K, L) = \max_{x \in \mathbb{R}^n} |K \cap (x + L)|$, with translation invariance and
  attainment.
- `IsParallelogramWithParallelSides`: coordinate-free characterization of two planar parallelograms
  with parallel sides.
-/

public section

noncomputable section

open ConvexBody Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_08495

/-! ### Scalar $L_p$-mean and prefactor for $p \in [-\infty, 0]$ -/

/-- The scalar $L_p$-mean of two nonnegative reals for $p \in [-\infty, 0]$:
`min a b` at $p = -\infty$, `√(a * b)` at $p = 0$, and `((a^p + b^p) / 2)^(1/p)` for $p < 0$
(equal to $0$ if $a \le 0$ or $b \le 0$). -/
def lpMeanVal (p : EReal) (a b : ℝ) : ℝ :=
  match p with
  | ⊥ => min a b
  | (q : ℝ) =>
    if q = 0 then Real.sqrt (a * b)
    else if a ≤ 0 ∨ b ≤ 0 then 0
    else ((a ^ q + b ^ q) / 2) ^ (1 / q)
  | ⊤ => max a b

/-- Definitional unfolding of `lpMeanVal`. -/
theorem lpMeanVal_def (p : EReal) (a b : ℝ) :
    lpMeanVal p a b =
      match p with
      | ⊥ => min a b
      | (q : ℝ) =>
        if q = 0 then Real.sqrt (a * b)
        else if a ≤ 0 ∨ b ≤ 0 then 0
        else ((a ^ q + b ^ q) / 2) ^ (1 / q)
      | ⊤ => max a b := by
  unfold lpMeanVal; rfl

@[simp]
theorem lpMeanVal_bot (a b : ℝ) : lpMeanVal ⊥ a b = min a b := by
  rw [lpMeanVal_def]; rfl

@[simp]
theorem lpMeanVal_zero (a b : ℝ) : lpMeanVal 0 a b = Real.sqrt (a * b) := by
  change lpMeanVal ((0 : ℝ) : EReal) a b = Real.sqrt (a * b)
  rw [lpMeanVal_def]
  change (if (0 : ℝ) = 0 then Real.sqrt (a * b)
    else if a ≤ 0 ∨ b ≤ 0 then 0 else ((a ^ (0 : ℝ) + b ^ (0 : ℝ)) / 2) ^ (1 / (0 : ℝ))) =
    Real.sqrt (a * b)
  simp

theorem lpMeanVal_coe_of_neg {q : ℝ} (hq : q < 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lpMeanVal (q : EReal) a b = ((a ^ q + b ^ q) / 2) ^ (1 / q) := by
  rw [lpMeanVal_def]
  change (if q = 0 then Real.sqrt (a * b)
    else if a ≤ 0 ∨ b ≤ 0 then 0 else ((a ^ q + b ^ q) / 2) ^ (1 / q)) = _
  simp [hq.ne, not_le.mpr ha, not_le.mpr hb]

theorem lpMeanVal_coe_of_nonpos {q : ℝ} (hq : q < 0) {a b : ℝ} (hab : a ≤ 0 ∨ b ≤ 0) :
    lpMeanVal (q : EReal) a b = 0 := by
  rw [lpMeanVal_def]
  change (if q = 0 then Real.sqrt (a * b)
    else if a ≤ 0 ∨ b ≤ 0 then 0 else ((a ^ q + b ^ q) / 2) ^ (1 / q)) = 0
  simp [hq.ne, hab]

/-- Split `p : EReal` with `p ≤ 0` into `p = ⊥`, `p = 0`, or `p = (q : ℝ)` with `q < 0`. -/
theorem ereal_le_zero_cases {p : EReal} (hp : p ≤ 0) :
    p = ⊥ ∨ p = 0 ∨ ∃ q : ℝ, q < 0 ∧ p = (q : EReal) := by
  induction p with
  | bot => exact Or.inl rfl
  | top => exact absurd hp (by decide)
  | coe q =>
    have hq : q ≤ 0 := EReal.coe_le_coe_iff.mp hp
    rcases eq_or_lt_of_le hq with rfl | hlt
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨q, hlt, rfl⟩)

theorem lpMeanVal_nonneg {p : EReal} (hp : p ≤ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ lpMeanVal p a b := by
  rcases ereal_le_zero_cases hp with rfl | rfl | ⟨q, hq, rfl⟩
  · simp [le_min ha hb]
  · simp [Real.sqrt_nonneg]
  · by_cases hab : a ≤ 0 ∨ b ≤ 0
    · rw [lpMeanVal_coe_of_nonpos hq hab]
    · push Not at hab
      rw [lpMeanVal_coe_of_neg hq hab.1 hab.2]
      exact Real.rpow_nonneg (by positivity) _

theorem lpMeanVal_pos {p : EReal} (hp : p ≤ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < lpMeanVal p a b := by
  rcases ereal_le_zero_cases hp with rfl | rfl | ⟨q, hq, rfl⟩
  · simp [lt_min ha hb]
  · simp [Real.sqrt_pos.mpr (mul_pos ha hb)]
  · rw [lpMeanVal_coe_of_neg hq ha hb]
    exact Real.rpow_pos_of_pos (by positivity) _

theorem lpMeanVal_self {p : EReal} (hp : p ≤ 0) {a : ℝ} (ha : 0 ≤ a) :
    lpMeanVal p a a = a := by
  rcases ereal_le_zero_cases hp with rfl | rfl | ⟨q, hq, rfl⟩
  · simp
  · simp [Real.sqrt_mul_self ha]
  · rcases eq_or_lt_of_le ha with rfl | hpos
    · rw [lpMeanVal_coe_of_nonpos hq (Or.inl le_rfl)]
    · rw [lpMeanVal_coe_of_neg hq hpos hpos]
      have h1 : (a ^ q + a ^ q) / 2 = a ^ q := by ring
      rw [h1, ← Real.rpow_mul hpos.le, mul_one_div_cancel hq.ne, Real.rpow_one]

theorem lpMeanVal_le_max {p : EReal} (hp : p ≤ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lpMeanVal p a b ≤ max a b := by
  rcases ereal_le_zero_cases hp with rfl | rfl | ⟨q, hq, rfl⟩
  · exact (min_le_left a b).trans (le_max_left a b)
  · rw [lpMeanVal_zero]
    have hmul : a * b ≤ max a b * max a b :=
      mul_le_mul (le_max_left a b) (le_max_right a b) hb (le_max_of_le_left ha)
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_mul_self (le_max_of_le_left ha))
  · by_cases hab : a ≤ 0 ∨ b ≤ 0
    · rw [lpMeanVal_coe_of_nonpos hq hab]; exact le_max_of_le_left ha
    · push Not at hab
      rw [lpMeanVal_coe_of_neg hq hab.1 hab.2]
      let m := max a b
      have hm : 0 < m := lt_max_of_lt_left hab.1
      have hmq : m ^ q ≤ (a ^ q + b ^ q) / 2 := by
        have h1 : m ^ q ≤ a ^ q := Real.rpow_le_rpow_of_nonpos hab.1 (le_max_left a b) hq.le
        have h2 : m ^ q ≤ b ^ q := Real.rpow_le_rpow_of_nonpos hab.2 (le_max_right a b) hq.le
        linarith
      have hinv : 1 / q ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hq.le
      calc ((a ^ q + b ^ q) / 2) ^ (1 / q)
          ≤ (m ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hm q) hmq hinv
        _ = m := by rw [← Real.rpow_mul hm.le, mul_one_div_cancel hq.ne, Real.rpow_one]

theorem lpMeanVal_mul_right {p : EReal} (hp : p ≤ 0) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    lpMeanVal p (a * c) (b * c) = lpMeanVal p a b * c := by
  rcases ereal_le_zero_cases hp with rfl | rfl | ⟨q, hq, rfl⟩
  · simp [min_mul_of_nonneg _ _ hc]
  · rw [lpMeanVal_zero, lpMeanVal_zero]
    have h1 : a * c * (b * c) = a * b * (c * c) := by ring
    rw [h1, Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_mul_self hc]
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · rw [mul_zero, mul_zero, mul_zero, lpMeanVal_coe_of_nonpos hq (Or.inl le_rfl)]
    · by_cases hab : a ≤ 0 ∨ b ≤ 0
      · have hab' : a * c ≤ 0 ∨ b * c ≤ 0 :=
          hab.imp (fun h ↦ mul_nonpos_of_nonpos_of_nonneg h hc)
            (fun h ↦ mul_nonpos_of_nonpos_of_nonneg h hc)
        rw [lpMeanVal_coe_of_nonpos hq hab', lpMeanVal_coe_of_nonpos hq hab, zero_mul]
      · push Not at hab
        rw [lpMeanVal_coe_of_neg hq (mul_pos hab.1 hcpos) (mul_pos hab.2 hcpos),
          lpMeanVal_coe_of_neg hq hab.1 hab.2, Real.mul_rpow hab.1.le hc,
          Real.mul_rpow hab.2.le hc]
        have hfac : (a ^ q * c ^ q + b ^ q * c ^ q) / 2 = ((a ^ q + b ^ q) / 2) * c ^ q := by ring
        rw [hfac, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hc, mul_one_div_cancel hq.ne, Real.rpow_one]

theorem lpMeanVal_mono {p : EReal} (hp : p ≤ 0) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    lpMeanVal p a₁ b₁ ≤ lpMeanVal p a₂ b₂ := by
  rcases ereal_le_zero_cases hp with rfl | rfl | ⟨q, hq, rfl⟩
  · exact min_le_min ha hb
  · simp only [lpMeanVal_zero]
    exact Real.sqrt_le_sqrt (mul_le_mul ha hb hb₁ (ha₁.trans ha))
  · by_cases h1 : a₁ ≤ 0 ∨ b₁ ≤ 0
    · rw [lpMeanVal_coe_of_nonpos hq h1]
      exact lpMeanVal_nonneg hp (ha₁.trans ha) (hb₁.trans hb)
    · push Not at h1
      have ha₂ : 0 < a₂ := lt_of_lt_of_le h1.1 ha
      have hb₂ : 0 < b₂ := lt_of_lt_of_le h1.2 hb
      rw [lpMeanVal_coe_of_neg hq h1.1 h1.2, lpMeanVal_coe_of_neg hq ha₂ hb₂]
      have hsum : (a₂ ^ q + b₂ ^ q) / 2 ≤ (a₁ ^ q + b₁ ^ q) / 2 := by
        have h1a := Real.rpow_le_rpow_of_nonpos h1.1 ha hq.le
        have h1b := Real.rpow_le_rpow_of_nonpos h1.2 hb hq.le
        linarith
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hsum
        (div_nonpos_of_nonneg_of_nonpos zero_le_one hq.le)

/-- Concavity of $s \mapsto ((s^q + 1)/2)^{1/q}$ on $(0, \infty)$ for $q < 0$, yielding
superadditivity of `lpMeanVal`. -/
theorem lpMeanVal_superadd {p : EReal} (hp : p ≤ 0) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    lpMeanVal p a₁ b₁ + lpMeanVal p a₂ b₂ ≤ lpMeanVal p (a₁ + a₂) (b₁ + b₂) := by
  rcases ereal_le_zero_cases hp with rfl | rfl | ⟨q, hq, rfl⟩
  · simp only [lpMeanVal_bot]
    exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
      (add_le_add (min_le_right _ _) (min_le_right _ _))
  · simp only [lpMeanVal_zero]
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (Real.sqrt (a₁ * b₁) + Real.sqrt (a₂ * b₂)) ^ 2 =
        a₁ * b₁ + a₂ * b₂ + 2 * Real.sqrt (a₁ * b₁ * (a₂ * b₂)) := by
      rw [add_sq, Real.sq_sqrt (mul_nonneg ha₁ hb₁), Real.sq_sqrt (mul_nonneg ha₂ hb₂),
        Real.sqrt_mul (mul_nonneg ha₁ hb₁)]
      ring
    have hamgm : 2 * Real.sqrt (a₁ * b₁ * (a₂ * b₂)) ≤ a₁ * b₂ + a₂ * b₁ := by
      have hsq : 0 ≤ (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 =
          a₁ * b₂ + a₂ * b₁ - 2 * Real.sqrt (a₁ * b₁ * (a₂ * b₂)) := by
        rw [sub_sq, Real.sq_sqrt (mul_nonneg ha₁ hb₂), Real.sq_sqrt (mul_nonneg ha₂ hb₁),
          mul_assoc, ← Real.sqrt_mul (mul_nonneg ha₁ hb₂)]
        have hEq : a₁ * b₂ * (a₂ * b₁) = a₁ * b₁ * (a₂ * b₂) := by ring
        rw [hEq]; ring
      linarith
    nlinarith
  · by_cases h1 : a₁ ≤ 0 ∨ b₁ ≤ 0
    · rw [lpMeanVal_coe_of_nonpos hq h1, zero_add]
      exact lpMeanVal_mono hp ha₂ hb₂ (by linarith) (by linarith)
    · by_cases h2 : a₂ ≤ 0 ∨ b₂ ≤ 0
      · rw [lpMeanVal_coe_of_nonpos hq h2, add_zero]
        exact lpMeanVal_mono hp ha₁ hb₁ (by linarith) (by linarith)
      · push Not at h1 h2
        -- Reduce to concavity of `g(s) = ((s^q + 1)/2)^(1/q)` on `(0, ∞)`.
        let g : ℝ → ℝ := fun s ↦ ((s ^ q + 1) / 2) ^ (1 / q)
        let s₁ := a₁ / b₁
        let s₂ := a₂ / b₂
        let w₁ := b₁ / (b₁ + b₂)
        let w₂ := b₂ / (b₁ + b₂)
        have hb12 : 0 < b₁ + b₂ := add_pos h1.2 h2.2
        have hw₁ : 0 < w₁ := div_pos h1.2 hb12
        have hw₂ : 0 < w₂ := div_pos h2.2 hb12
        have hwsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hb12.ne']
        have hs₁ : 0 < s₁ := div_pos h1.1 h1.2
        have hs₂ : 0 < s₂ := div_pos h2.1 h2.2
        have hconv : ConcaveOn ℝ (Ioi (0 : ℝ)) g := by
          -- Show `g'` is antitone on `(0, ∞)`.
          have hg_deriv : ∀ x ∈ Ioi (0 : ℝ),
              HasDerivAt g (((x ^ q + 1) / 2) ^ (1 / q - 1) * (x ^ (q - 1) / 2)) x := fun x hx ↦ by
            have hxpos : 0 < x := hx
            have hbase : 0 < (x ^ q + 1) / 2 := by
              have : 0 < x ^ q := Real.rpow_pos_of_pos hxpos q
              linarith
            have hd1 : HasDerivAt (fun t : ℝ ↦ (t ^ q + 1) / 2) (q * x ^ (q - 1) / 2) x :=
              (((Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')).add_const 1).div_const 2)
            have hd2 := hd1.rpow_const (p := 1 / q) (Or.inl hbase.ne')
            convert hd2 using 1
            field_simp [hq.ne]
          have hg'_anti : AntitoneOn (deriv g) (interior (Ioi (0 : ℝ))) := by
            rw [isOpen_Ioi.interior_eq]
            intro x hx y hy hxy
            have hxpos : 0 < x := hx
            have hypos : 0 < y := hy
            rw [(hg_deriv x hx).deriv, (hg_deriv y hy).deriv]
            have hrew : ∀ z : ℝ, 0 < z →
                ((z ^ q + 1) / 2) ^ (1 / q - 1) * (z ^ (q - 1) / 2) =
                  ((1 / 2 : ℝ) ^ (1 / q)) * (1 + z ^ (-q)) ^ (1 / q - 1) := fun z hz ↦ by
              have hfac : (z ^ q + 1) / 2 = (1 / 2) * (z ^ q * (1 + z ^ (-q))) := by
                rw [mul_add, mul_one, ← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero]
                ring
              rw [hfac, Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul hz.le]
              have hexp1 : q * (1 / q - 1) = 1 - q := by field_simp [hq.ne]
              rw [hexp1]
              have hhalf : (1 / 2 : ℝ) ^ (1 / q - 1) * (1 / 2) = (1 / 2 : ℝ) ^ (1 / q) := by
                rw [← Real.rpow_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]; ring_nf
              have hpow : z ^ (1 - q) * z ^ (q - 1) = 1 := by
                rw [← Real.rpow_add hz]; ring_nf; exact Real.rpow_zero z
              calc (1 / 2 : ℝ) ^ (1 / q - 1) * (z ^ (1 - q) * (1 + z ^ (-q)) ^ (1 / q - 1)) *
                      (z ^ (q - 1) / 2)
                  = ((1 / 2 : ℝ) ^ (1 / q - 1) * (1 / 2)) * (z ^ (1 - q) * z ^ (q - 1)) *
                      (1 + z ^ (-q)) ^ (1 / q - 1) := by ring
                _ = (1 / 2 : ℝ) ^ (1 / q) * (1 + z ^ (-q)) ^ (1 / q - 1) := by
                    rw [hhalf, hpow, mul_one]
            rw [hrew x hxpos, hrew y hypos]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hnegq : 0 < -q := neg_pos.mpr hq
            have hle1 : 1 + x ^ (-q) ≤ 1 + y ^ (-q) :=
              add_le_add_right (Real.rpow_le_rpow hxpos.le hxy hnegq.le) 1
            have hexp : 1 / q - 1 ≤ 0 := by
              have : 1 / q < 0 := div_neg_of_pos_of_neg zero_lt_one hq
              linarith
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hle1 hexp
          exact hg'_anti.concaveOn_of_deriv (convex_Ioi 0)
            (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
            (by rw [isOpen_Ioi.interior_eq]
                exact fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt)
        have hjensen := hconv.2 hs₁ hs₂ hw₁.le hw₂.le hwsum
        have hcomb : w₁ • s₁ + w₂ • s₂ = (a₁ + a₂) / (b₁ + b₂) := by
          simp only [smul_eq_mul, w₁, w₂, s₁, s₂]
          field_simp [h1.2.ne', h2.2.ne', hb12.ne']
        rw [hcomb] at hjensen
        have hmul := mul_le_mul_of_nonneg_right hjensen hb12.le
        have hLHS : (w₁ • g s₁ + w₂ • g s₂) * (b₁ + b₂) =
            lpMeanVal (q : EReal) a₁ b₁ + lpMeanVal (q : EReal) a₂ b₂ := by
          have h1' : g s₁ * b₁ = lpMeanVal (q : EReal) a₁ b₁ := by
            have := lpMeanVal_mul_right hp hs₁.le zero_le_one h1.2.le
            rw [div_mul_cancel₀ _ h1.2.ne', one_mul] at this
            rw [this, lpMeanVal_coe_of_neg hq hs₁ zero_lt_one, Real.one_rpow]
          have h2' : g s₂ * b₂ = lpMeanVal (q : EReal) a₂ b₂ := by
            have := lpMeanVal_mul_right hp hs₂.le zero_le_one h2.2.le
            rw [div_mul_cancel₀ _ h2.2.ne', one_mul] at this
            rw [this, lpMeanVal_coe_of_neg hq hs₂ zero_lt_one, Real.one_rpow]
          simp only [smul_eq_mul, w₁, w₂]
          rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hb12.ne',
            div_mul_eq_mul_div, div_mul_cancel₀ _ hb12.ne', mul_comm b₁, mul_comm b₂, h1', h2']
        have hRHS : g ((a₁ + a₂) / (b₁ + b₂)) * (b₁ + b₂) =
            lpMeanVal (q : EReal) (a₁ + a₂) (b₁ + b₂) := by
          have hs12 : 0 < (a₁ + a₂) / (b₁ + b₂) := div_pos (add_pos h1.1 h2.1) hb12
          have := lpMeanVal_mul_right hp hs12.le zero_le_one hb12.le
          rw [div_mul_cancel₀ _ hb12.ne', one_mul] at this
          rw [this, lpMeanVal_coe_of_neg hq hs12 zero_lt_one, Real.one_rpow]
        linarith

/-- The prefactor $((1 + t^p)/2)^{2/p}$ in Theorem 1.1 (`\eqref{Lp}`), extended by continuity
to $t$ at $p = 0$ and $\min(t, 1)^2$ at $p = -\infty$. -/
def lpPrefactor (p : EReal) (t : ℝ) : ℝ :=
  (lpMeanVal p t 1) ^ 2

/-- Definitional unfolding of `lpPrefactor`. -/
theorem lpPrefactor_def (p : EReal) (t : ℝ) :
    lpPrefactor p t = (lpMeanVal p t 1) ^ 2 := by
  unfold lpPrefactor; rfl

@[simp]
theorem lpPrefactor_bot (t : ℝ) : lpPrefactor ⊥ t = (min t 1) ^ 2 := by
  rw [lpPrefactor_def, lpMeanVal_bot]

theorem lpPrefactor_zero {t : ℝ} (ht : 0 ≤ t) : lpPrefactor 0 t = t := by
  rw [lpPrefactor_def, lpMeanVal_zero, mul_one, Real.sq_sqrt ht]

theorem lpPrefactor_coe_of_neg {q : ℝ} (hq : q < 0) {t : ℝ} (ht : 0 < t) :
    lpPrefactor (q : EReal) t = ((1 + t ^ q) / 2) ^ (2 / q) := by
  rw [lpPrefactor_def, lpMeanVal_coe_of_neg hq ht zero_lt_one, Real.one_rpow, add_comm (t ^ q) 1]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

theorem lpPrefactor_pos {p : EReal} (hp : p ≤ 0) {t : ℝ} (ht : 0 < t) :
    0 < lpPrefactor p t := by
  rw [lpPrefactor_def]
  exact sq_pos_of_pos (lpMeanVal_pos hp ht zero_lt_one)

/-- Continuity of the prefactor as $p \to 0^-$:
$\lim_{q \to 0^-} ((1 + t^q)/2)^{2/q} = t$ for $t > 0$. -/
theorem tendsto_lpPrefactor_zero_nhdsLT {t : ℝ} (ht : 0 < t) :
    Tendsto (fun q : ℝ ↦ lpPrefactor (q : EReal) t) (𝓝[<] 0) (𝓝 t) := by
  have hlog_deriv : HasDerivAt (fun q : ℝ ↦ Real.log ((1 + t ^ q) / 2)) (Real.log t / 2) 0 := by
    have hpow : HasDerivAt (fun q : ℝ ↦ t ^ q) (Real.log t) 0 := by
      simpa [Real.rpow_zero] using (hasDerivAt_id (0 : ℝ)).const_rpow ht
    have hinner : HasDerivAt (fun q : ℝ ↦ (1 + t ^ q) / 2) (Real.log t / 2) 0 :=
      (hpow.const_add 1).div_const 2
    have hval : (1 + t ^ (0 : ℝ)) / 2 = 1 := by simp
    have hlog := hinner.log (by rw [hval]; norm_num)
    simpa [hval] using hlog
  have hslope : Tendsto (fun q : ℝ ↦ (Real.log ((1 + t ^ q) / 2) - 0) / (q - 0))
      (𝓝[≠] 0) (𝓝 (Real.log t / 2)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hlog_deriv
    refine h1.congr fun q ↦ by simp [slope_def_field]
  have hmul : Tendsto (fun q : ℝ ↦ (2 / q) * Real.log ((1 + t ^ q) / 2))
      (𝓝[<] 0) (𝓝 (Real.log t)) := by
    have h2 : Tendsto (fun q : ℝ ↦ 2 * ((Real.log ((1 + t ^ q) / 2) - 0) / (q - 0)))
        (𝓝[<] 0) (𝓝 (2 * (Real.log t / 2))) :=
      (tendsto_const_nhds.mul hslope).mono_left
        (nhdsWithin_mono 0 fun x (hx : x < 0) ↦ ne_of_lt hx)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2
    refine h2.congr fun q ↦ ?_
    simp only [sub_zero]; ring
  have hexp : Tendsto (fun q : ℝ ↦ Real.exp ((2 / q) * Real.log ((1 + t ^ q) / 2)))
      (𝓝[<] 0) (𝓝 t) := by
    have h := (Real.continuous_exp.tendsto (Real.log t)).comp hmul
    rw [Real.exp_log ht] at h
    exact h
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [lpPrefactor_coe_of_neg hq ht]
  have hpos : 0 < (1 + t ^ q) / 2 := by positivity
  rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- Continuity of the prefactor as $p \to -\infty$:
$\lim_{q \to -\infty} ((1 + t^q)/2)^{2/q} = \min(t, 1)^2$ for $t > 0$. -/
theorem tendsto_lpPrefactor_atBot {t : ℝ} (ht : 0 < t) :
    Tendsto (fun q : ℝ ↦ lpPrefactor (q : EReal) t) atBot (𝓝 ((min t 1) ^ 2)) := by
  have htwo_pow : Tendsto (fun q : ℝ ↦ (2 : ℝ) ^ (-(2 / q))) atBot (𝓝 1) := by
    have hdiv : Tendsto (fun q : ℝ ↦ -(2 / q)) atBot (𝓝 0) := by
      have h1 : Tendsto (fun q : ℝ ↦ 2 * q⁻¹) atBot (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atBot_zero
      rw [mul_zero] at h1
      simpa [div_eq_mul_inv] using h1.neg
    have hcont : ContinuousAt (fun x : ℝ ↦ (2 : ℝ) ^ x) 0 :=
      Real.continuousAt_const_rpow two_ne_zero
    have h := hcont.tendsto.comp hdiv
    rw [Real.rpow_zero] at h
    exact h
  by_cases ht1 : 1 ≤ t
  · rw [min_eq_right ht1, one_pow]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo_pow ?_ ?_
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with q hq
      rw [lpPrefactor_coe_of_neg hq ht]
      have htq_le : t ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 hq.le
      have hhalf : (1 + t ^ q) / 2 ≤ 1 := by linarith
      have hneg : 2 / q ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hq.le
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf hneg
      simpa [Real.one_rpow] using hle
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with q hq
      rw [lpPrefactor_coe_of_neg hq ht]
      have hge_half : (1 / 2 : ℝ) ≤ (1 + t ^ q) / 2 := by
        have : 0 < t ^ q := Real.rpow_pos_of_pos ht q
        linarith
      have hneg : 2 / q ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hq.le
      have h1 : (1 / 2 : ℝ) ^ (2 / q) = (2 : ℝ) ^ (-(2 / q)) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      rw [← h1]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hge_half hneg
  · push Not at ht1
    rw [min_eq_left ht1.le]
    have hupper : Tendsto (fun q : ℝ ↦ t ^ 2 * (2 : ℝ) ^ (-(2 / q))) atBot (𝓝 (t ^ 2)) := by
      simpa using tendsto_const_nhds (x := t ^ 2).mul htwo_pow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with q hq
      rw [lpPrefactor_coe_of_neg hq ht]
      have h1_le : 1 ≤ t ^ q := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1.le hq.le
      have hle_tq : (1 + t ^ q) / 2 ≤ t ^ q := by linarith
      have hneg : 2 / q ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hq.le
      have ht2 : (t ^ q) ^ (2 / q) = t ^ 2 := by
        rw [← Real.rpow_mul ht.le, mul_div_cancel₀ _ hq.ne, Real.rpow_two]
      rw [← ht2]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle_tq hneg
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with q hq
      rw [lpPrefactor_coe_of_neg hq ht]
      have hge : t ^ q * (1 / 2) ≤ (1 + t ^ q) / 2 := by linarith
      have hneg : 2 / q ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hq.le
      have hrhs : (t ^ q * (1 / 2)) ^ (2 / q) = t ^ 2 * (2 : ℝ) ^ (-(2 / q)) := by
        rw [Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul ht.le,
          mul_div_cancel₀ _ hq.ne, Real.rpow_two, one_div, Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num)]
      rw [← hrhs]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hge hneg

/-! ### $L_p$-mean body and log-combination on `ConvexBody` -/

/-- The $L_p$-mean set $\frac{1}{2} \cdot K +_p \frac{1}{2} \cdot L$ as a Wulff shape. -/
def lpMeanSet {n : ℕ} (p : EReal) (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Convex.wulffShape (fun v ↦ lpMeanVal p (K.innerSupportFun v.1) (L.innerSupportFun v.1))

/-- Definitional unfolding of `lpMeanSet`. -/
theorem lpMeanSet_def {n : ℕ} (p : EReal) (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    lpMeanSet p K L =
      Convex.wulffShape (fun v ↦ lpMeanVal p (K.innerSupportFun v.1) (L.innerSupportFun v.1)) := by
  unfold lpMeanSet; rfl

@[simp]
theorem mem_lpMeanSet_iff {n : ℕ} {p : EReal}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpMeanSet p K L ↔
      ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪x, v.1⟫ ≤ lpMeanVal p (K.innerSupportFun v.1) (L.innerSupportFun v.1) := by
  rw [lpMeanSet_def, Convex.mem_wulffShape_iff]

/-- At $p = -\infty$, the $L_{-\infty}$-mean set equals the intersection $K \cap L$. -/
theorem lpMeanSet_bot {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    lpMeanSet ⊥ K L = (K : Set (EuclideanSpace ℝ (Fin n))) ∩ (L : Set _) := by
  ext x
  rw [mem_lpMeanSet_iff, Set.mem_inter_iff,
    ← Convex.wulffShape_innerSupportFun_eq K, ← Convex.wulffShape_innerSupportFun_eq L,
    Convex.mem_wulffShape_iff, Convex.mem_wulffShape_iff]
  simp only [lpMeanVal_bot, le_min_iff, forall_and]

/-- The $L_p$-mean convex body $\frac{1}{2} \cdot K +_p \frac{1}{2} \cdot L$ for
$p \in [-\infty, 0]$ and convex bodies $K, L$ containing the origin. -/
def lpMeanBody {n : ℕ} (p : EReal) (hp : p ≤ 0)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := lpMeanSet p K L
  convex' := by rw [lpMeanSet_def]; exact Convex.convex_wulffShape _
  isCompact' := by
    rw [lpMeanSet_def]
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
      (max (sSup ((‖·‖) '' (K : Set (EuclideanSpace ℝ (Fin n)))))
        (sSup ((‖·‖) '' (L : Set (EuclideanSpace ℝ (Fin n))))))).of_isClosed_subset
      (Convex.isClosed_wulffShape _) ?_
    obtain ⟨RK, hRK⟩ := K.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    obtain ⟨RL, hRL⟩ := L.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    intro x hx
    rw [Convex.mem_wulffShape_iff] at hx
    rw [mem_closedBall_zero_iff]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]
      have hKnn : 0 ≤ sSup ((‖·‖) '' (K : Set (EuclideanSpace ℝ (Fin n)))) := by
        obtain ⟨y, hy⟩ := K.nonempty
        exact le_trans (norm_nonneg y) (le_csSup ⟨RK, by
          rintro _ ⟨z, hz, rfl⟩; exact mem_closedBall_zero_iff.mp (hRK hz)⟩ ⟨y, hy, rfl⟩)
      exact le_max_of_le_left hKnn
    · let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
      have hxu : ⟪x, u.1⟫ = ‖x‖ := by
        simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hx0]
      have hle := hx u
      rw [hxu] at hle
      have hKnn : 0 ≤ K.innerSupportFun u.1 := by
        simpa using K.inner_le_innerSupportFun u.1 h0K
      have hLnn : 0 ≤ L.innerSupportFun u.1 := by
        simpa using L.inner_le_innerSupportFun u.1 h0L
      have hmax := lpMeanVal_le_max hp hKnn hLnn
      have hKu : K.innerSupportFun u.1 ≤
          sSup ((‖·‖) '' (K : Set (EuclideanSpace ℝ (Fin n)))) := by
        obtain ⟨y, hy, hyEq⟩ := K.exists_mem_inner_eq_innerSupportFun u.1
        rw [← hyEq]
        have h1 : ⟪y, u.1⟫ ≤ ‖y‖ := by
          have := abs_real_inner_le_norm y u.1
          rw [mem_sphere_zero_iff_norm.mp u.2, mul_one] at this
          exact (le_abs_self _).trans this
        exact h1.trans (le_csSup ⟨RK, by
          rintro _ ⟨z, hz, rfl⟩; exact mem_closedBall_zero_iff.mp (hRK hz)⟩ ⟨y, hy, rfl⟩)
      have hLu : L.innerSupportFun u.1 ≤
          sSup ((‖·‖) '' (L : Set (EuclideanSpace ℝ (Fin n)))) := by
        obtain ⟨y, hy, hyEq⟩ := L.exists_mem_inner_eq_innerSupportFun u.1
        rw [← hyEq]
        have h1 : ⟪y, u.1⟫ ≤ ‖y‖ := by
          have := abs_real_inner_le_norm y u.1
          rw [mem_sphere_zero_iff_norm.mp u.2, mul_one] at this
          exact (le_abs_self _).trans this
        exact h1.trans (le_csSup ⟨RL, by
          rintro _ ⟨z, hz, rfl⟩; exact mem_closedBall_zero_iff.mp (hRL hz)⟩ ⟨y, hy, rfl⟩)
      exact hle.trans (hmax.trans (max_le_max hKu hLu))
  nonempty' := ⟨0, by
    rw [mem_lpMeanSet_iff]
    intro v
    rw [inner_zero_left]
    exact lpMeanVal_nonneg hp
      (by simpa using K.inner_le_innerSupportFun v.1 h0K)
      (by simpa using L.inner_le_innerSupportFun v.1 h0L)⟩

@[simp]
theorem coe_lpMeanBody {n : ℕ} (p : EReal) (hp : p ≤ 0)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    (lpMeanBody p hp K L h0K h0L : Set (EuclideanSpace ℝ (Fin n))) = lpMeanSet p K L := by
  unfold lpMeanBody; rfl

@[simp]
theorem mem_lpMeanBody_iff {n : ℕ} {p : EReal} {hp : p ≤ 0}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K}
    {h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpMeanBody p hp K L h0K h0L ↔
      ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪x, v.1⟫ ≤ lpMeanVal p (K.innerSupportFun v.1) (L.innerSupportFun v.1) := by
  rw [← SetLike.mem_coe, coe_lpMeanBody, mem_lpMeanSet_iff]

theorem zero_mem_lpMeanBody {n : ℕ} (p : EReal) (hp : p ≤ 0)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ lpMeanBody p hp K L h0K h0L := by
  rw [mem_lpMeanBody_iff]
  intro v
  rw [inner_zero_left]
  exact lpMeanVal_nonneg hp
    (by simpa using K.inner_le_innerSupportFun v.1 h0K)
    (by simpa using L.inner_le_innerSupportFun v.1 h0L)

theorem lpMeanBody_bot_coe {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    (lpMeanBody ⊥ bot_le K L h0K h0L : Set (EuclideanSpace ℝ (Fin n))) =
      (K : Set _) ∩ (L : Set _) :=
  lpMeanSet_bot K L

theorem lpMeanBody_isOriginSymmetric {n : ℕ} (p : EReal) (hp : p ≤ 0)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : K.IsOriginSymmetric) (hL : L.IsOriginSymmetric) :
    (lpMeanBody p hp K L hK.zero_mem hL.zero_mem).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]
  intro x hx
  rw [mem_lpMeanBody_iff] at hx ⊢
  intro v
  let nv : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨-v.1, by simp [mem_sphere_zero_iff_norm.mp v.2]⟩
  have h1 := hx nv
  have hinner : ⟪-x, v.1⟫ = ⟪x, nv.1⟫ := by simp [nv]
  have hKeq : K.innerSupportFun nv.1 = K.innerSupportFun v.1 := by
    have hsub : ∀ A : ConvexBody (EuclideanSpace ℝ (Fin n)), A.IsOriginSymmetric →
        A.innerSupportFun (-v.1) = A.innerSupportFun v.1 := fun A hA ↦ by
      refine le_antisymm ?_ ?_
      · obtain ⟨y, hy, hyEq⟩ := A.exists_mem_inner_eq_innerSupportFun (-v.1)
        rw [← hyEq, inner_neg_right, ← inner_neg_left]
        exact A.inner_le_innerSupportFun v.1 (hA.neg_mem hy)
      · obtain ⟨y, hy, hyEq⟩ := A.exists_mem_inner_eq_innerSupportFun v.1
        rw [← hyEq]
        have : ⟪y, v.1⟫ = ⟪-y, -v.1⟫ := by simp
        rw [this]
        exact A.inner_le_innerSupportFun (-v.1) (hA.neg_mem hy)
    exact hsub K hK
  have hLeq : L.innerSupportFun nv.1 = L.innerSupportFun v.1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨y, hy, hyEq⟩ := L.exists_mem_inner_eq_innerSupportFun (-v.1)
      rw [← hyEq, inner_neg_right, ← inner_neg_left]
      exact L.inner_le_innerSupportFun v.1 (hL.neg_mem hy)
    · obtain ⟨y, hy, hyEq⟩ := L.exists_mem_inner_eq_innerSupportFun v.1
      rw [← hyEq]
      have : ⟪y, v.1⟫ = ⟪-y, -v.1⟫ := by simp
      rw [this]
      exact L.inner_le_innerSupportFun (-v.1) (hL.neg_mem hy)
  rw [hinner, ← hKeq, ← hLeq]
  exact h1

/-- The log-combination set $(1 - \lambda) \cdot K +_0 \lambda \cdot L$ for $\lambda \in [0, 1]$. -/
def logCombinationSet {n : ℕ} (lam : ℝ) (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Convex.wulffShape (fun v ↦ (K.innerSupportFun v.1) ^ (1 - lam) * (L.innerSupportFun v.1) ^ lam)

/-- Definitional unfolding of `logCombinationSet`. -/
theorem logCombinationSet_def {n : ℕ} (lam : ℝ) (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    logCombinationSet lam K L =
      Convex.wulffShape
        (fun v ↦ (K.innerSupportFun v.1) ^ (1 - lam) * (L.innerSupportFun v.1) ^ lam) := by
  unfold logCombinationSet; rfl

@[simp]
theorem mem_logCombinationSet_iff {n : ℕ} {lam : ℝ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ logCombinationSet lam K L ↔
      ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪x, v.1⟫ ≤ (K.innerSupportFun v.1) ^ (1 - lam) * (L.innerSupportFun v.1) ^ lam := by
  rw [logCombinationSet_def, Convex.mem_wulffShape_iff]

/-- At $\lambda = 1/2$, the log-combination coincides with the $L_0$-mean set
$\frac{1}{2} \cdot K +_0 \frac{1}{2} \cdot L$. -/
theorem logCombinationSet_half_eq_lpMeanSet_zero {n : ℕ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    logCombinationSet (1 / 2) K L = lpMeanSet 0 K L := by
  ext x
  rw [mem_logCombinationSet_iff, mem_lpMeanSet_iff]
  refine forall_congr' fun v ↦ ?_
  have hKnn : 0 ≤ K.innerSupportFun v.1 := by simpa using K.inner_le_innerSupportFun v.1 h0K
  have hLnn : 0 ≤ L.innerSupportFun v.1 := by simpa using L.inner_le_innerSupportFun v.1 h0L
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [lpMeanVal_zero, h1, ← Real.mul_rpow hKnn hLnn, Real.sqrt_eq_rpow]

/-- The log-combination convex body $(1 - \lambda) \cdot K +_0 \lambda \cdot L$ for
$\lambda \in [0, 1]$ and bodies $K, L$ containing the origin. -/
def logCombinationBody {n : ℕ} {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := logCombinationSet lam K L
  convex' := by rw [logCombinationSet_def]; exact Convex.convex_wulffShape _
  isCompact' := by
    rw [logCombinationSet_def]
    obtain ⟨RK, hRK⟩ := K.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    obtain ⟨RL, hRL⟩ := L.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let M : ℝ := max (max RK RL) 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) M).of_isClosed_subset
      (Convex.isClosed_wulffShape _) ?_
    intro x hx
    rw [Convex.mem_wulffShape_iff] at hx
    rw [mem_closedBall_zero_iff]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; exact hMpos.le
    · let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
      have hxu : ⟪x, u.1⟫ = ‖x‖ := by
        simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hx0]
      have hle := hx u
      rw [hxu] at hle
      have hKnn : 0 ≤ K.innerSupportFun u.1 := by simpa using K.inner_le_innerSupportFun u.1 h0K
      have hLnn : 0 ≤ L.innerSupportFun u.1 := by simpa using L.inner_le_innerSupportFun u.1 h0L
      have hKM : K.innerSupportFun u.1 ≤ M := by
        obtain ⟨y, hy, hyEq⟩ := K.exists_mem_inner_eq_innerSupportFun u.1
        rw [← hyEq]
        have h1 : ⟪y, u.1⟫ ≤ ‖y‖ := by
          have := abs_real_inner_le_norm y u.1
          rw [mem_sphere_zero_iff_norm.mp u.2, mul_one] at this
          exact (le_abs_self _).trans this
        exact h1.trans ((mem_closedBall_zero_iff.mp (hRK hy)).trans
          ((le_max_left RK RL).trans (le_max_left _ 1)))
      have hLM : L.innerSupportFun u.1 ≤ M := by
        obtain ⟨y, hy, hyEq⟩ := L.exists_mem_inner_eq_innerSupportFun u.1
        rw [← hyEq]
        have h1 : ⟪y, u.1⟫ ≤ ‖y‖ := by
          have := abs_real_inner_le_norm y u.1
          rw [mem_sphere_zero_iff_norm.mp u.2, mul_one] at this
          exact (le_abs_self _).trans this
        exact h1.trans ((mem_closedBall_zero_iff.mp (hRL hy)).trans
          ((le_max_right RK RL).trans (le_max_left _ 1)))
      calc ‖x‖ ≤ K.innerSupportFun u.1 ^ (1 - lam) * L.innerSupportFun u.1 ^ lam := hle
        _ ≤ M ^ (1 - lam) * M ^ lam :=
            mul_le_mul (Real.rpow_le_rpow hKnn hKM (sub_nonneg.mpr hlam.2))
              (Real.rpow_le_rpow hLnn hLM hlam.1)
              (Real.rpow_nonneg hLnn lam) (Real.rpow_nonneg hMpos.le _)
        _ = M := by rw [← Real.rpow_add hMpos, sub_add_cancel, Real.rpow_one]
  nonempty' := ⟨0, by
    rw [mem_logCombinationSet_iff]
    intro v
    rw [inner_zero_left]
    exact mul_nonneg (Real.rpow_nonneg (by simpa using K.inner_le_innerSupportFun v.1 h0K) _)
      (Real.rpow_nonneg (by simpa using L.inner_le_innerSupportFun v.1 h0L) _)⟩

@[simp]
theorem coe_logCombinationBody {n : ℕ} {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    (logCombinationBody hlam K L h0K h0L : Set (EuclideanSpace ℝ (Fin n))) =
      logCombinationSet lam K L := by
  unfold logCombinationBody; rfl

@[simp]
theorem mem_logCombinationBody_iff {n : ℕ} {lam : ℝ} {hlam : lam ∈ Icc (0 : ℝ) 1}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K}
    {h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ logCombinationBody hlam K L h0K h0L ↔
      ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪x, v.1⟫ ≤ (K.innerSupportFun v.1) ^ (1 - lam) * (L.innerSupportFun v.1) ^ lam := by
  rw [← SetLike.mem_coe, coe_logCombinationBody, mem_logCombinationSet_iff]

theorem logCombinationBody_zero {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    logCombinationBody (Set.left_mem_Icc.mpr zero_le_one) K L h0K h0L = K := by
  apply ConvexBody.ext
  rw [coe_logCombinationBody, logCombinationSet_def, ← Convex.wulffShape_innerSupportFun_eq K]
  congr 1; ext v; simp

theorem logCombinationBody_one {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    logCombinationBody (Set.right_mem_Icc.mpr zero_le_one) K L h0K h0L = L := by
  apply ConvexBody.ext
  rw [coe_logCombinationBody, logCombinationSet_def, ← Convex.wulffShape_innerSupportFun_eq L]
  congr 1; ext v; simp

theorem logCombinationBody_half {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    logCombinationBody (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
        K L h0K h0L =
      lpMeanBody 0 le_rfl K L h0K h0L := by
  apply ConvexBody.ext
  rw [coe_logCombinationBody, coe_lpMeanBody, logCombinationSet_half_eq_lpMeanSet_zero h0K h0L]

theorem logCombinationBody_isOriginSymmetric {n : ℕ} {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : K.IsOriginSymmetric) (hL : L.IsOriginSymmetric) :
    (logCombinationBody hlam K L hK.zero_mem hL.zero_mem).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]
  intro x hx
  rw [mem_logCombinationBody_iff] at hx ⊢
  intro v
  let nv : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨-v.1, by simp [mem_sphere_zero_iff_norm.mp v.2]⟩
  have h1 := hx nv
  have hinner : ⟪-x, v.1⟫ = ⟪x, nv.1⟫ := by simp [nv]
  have hsym : ∀ A : ConvexBody (EuclideanSpace ℝ (Fin n)), A.IsOriginSymmetric →
      A.innerSupportFun nv.1 = A.innerSupportFun v.1 := fun A hA ↦ by
    refine le_antisymm ?_ ?_
    · obtain ⟨y, hy, hyEq⟩ := A.exists_mem_inner_eq_innerSupportFun (-v.1)
      rw [← hyEq, inner_neg_right, ← inner_neg_left]
      exact A.inner_le_innerSupportFun v.1 (hA.neg_mem hy)
    · obtain ⟨y, hy, hyEq⟩ := A.exists_mem_inner_eq_innerSupportFun v.1
      rw [← hyEq]
      have : ⟪y, v.1⟫ = ⟪-y, -v.1⟫ := by simp
      rw [this]
      exact A.inner_le_innerSupportFun (-v.1) (hA.neg_mem hy)
  rw [hinner, ← hsym K hK, ← hsym L hL]
  exact h1

theorem zero_mem_interior_logCombinationBody {n : ℕ} {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set _)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (logCombinationBody hlam K L
        (interior_subset h0K) (interior_subset h0L) : Set _) := by
  rw [coe_logCombinationBody, logCombinationSet_def]
  have hKpos : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < K.innerSupportFun v.1 :=
    fun v ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0K)
      have hmem : (δ / 2) • v.1 ∈ (K : Set _) := hball <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          mem_sphere_zero_iff_norm.mp v.2, mul_one]
        exact half_lt_self hδ
      have hle := K.inner_le_innerSupportFun v.1 hmem
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2,
        one_pow, mul_one] at hle
      linarith
  have hLpos : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < L.innerSupportFun v.1 :=
    fun v ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0L)
      have hmem : (δ / 2) • v.1 ∈ (L : Set _) := hball <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          mem_sphere_zero_iff_norm.mp v.2, mul_one]
        exact half_lt_self hδ
      have hle := L.inner_le_innerSupportFun v.1 hmem
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2,
        one_pow, mul_one] at hle
      linarith
  have hcont : Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun v.1 ^ (1 - lam) * L.innerSupportFun v.1 ^ lam) :=
    ((Convex.continuous_innerSupportFun_sphere K).rpow_const (fun v ↦ Or.inl (hKpos v).ne')).mul
      ((Convex.continuous_innerSupportFun_sphere L).rpow_const (fun v ↦ Or.inl (hLpos v).ne'))
  exact Convex.zero_mem_interior_wulffShape hcont fun v ↦
    mul_pos (Real.rpow_pos_of_pos (hKpos v) _) (Real.rpow_pos_of_pos (hLpos v) _)

/-- Midpoint inclusion for log-combinations:
$\frac{1}{2} \cdot M_{\lambda_1} +_0 \frac{1}{2} \cdot M_{\lambda_2} \subseteq
M_{(\lambda_1 + \lambda_2)/2}$. -/
theorem lpMeanBody_zero_logCombinationBody_le {n : ℕ}
    {lam₁ lam₂ : ℝ} (h₁ : lam₁ ∈ Icc (0 : ℝ) 1) (h₂ : lam₂ ∈ Icc (0 : ℝ) 1)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    let M₁ := logCombinationBody h₁ K L h0K h0L
    let M₂ := logCombinationBody h₂ K L h0K h0L
    have hmid : (lam₁ + lam₂) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
    have h01 : (0 : EuclideanSpace ℝ (Fin n)) ∈ M₁ := by
      rw [mem_logCombinationBody_iff]; intro v; rw [inner_zero_left]
      exact mul_nonneg (Real.rpow_nonneg (by simpa using K.inner_le_innerSupportFun v.1 h0K) _)
        (Real.rpow_nonneg (by simpa using L.inner_le_innerSupportFun v.1 h0L) _)
    have h02 : (0 : EuclideanSpace ℝ (Fin n)) ∈ M₂ := by
      rw [mem_logCombinationBody_iff]; intro v; rw [inner_zero_left]
      exact mul_nonneg (Real.rpow_nonneg (by simpa using K.inner_le_innerSupportFun v.1 h0K) _)
        (Real.rpow_nonneg (by simpa using L.inner_le_innerSupportFun v.1 h0L) _)
    lpMeanBody 0 le_rfl M₁ M₂ h01 h02 ≤ logCombinationBody hmid K L h0K h0L := by
  intro M₁ M₂ hmid h01 h02 x hx
  rw [mem_lpMeanBody_iff] at hx
  rw [mem_logCombinationBody_iff]
  intro v
  have hKnn : 0 ≤ K.innerSupportFun v.1 := by simpa using K.inner_le_innerSupportFun v.1 h0K
  have hLnn : 0 ≤ L.innerSupportFun v.1 := by simpa using L.inner_le_innerSupportFun v.1 h0L
  have hM1 : M₁.innerSupportFun v.1 ≤
      K.innerSupportFun v.1 ^ (1 - lam₁) * L.innerSupportFun v.1 ^ lam₁ := by
    obtain ⟨y, hy, hyEq⟩ := M₁.exists_mem_inner_eq_innerSupportFun v.1
    rw [← hyEq]
    exact (mem_logCombinationBody_iff.mp hy) v
  have hM2 : M₂.innerSupportFun v.1 ≤
      K.innerSupportFun v.1 ^ (1 - lam₂) * L.innerSupportFun v.1 ^ lam₂ := by
    obtain ⟨y, hy, hyEq⟩ := M₂.exists_mem_inner_eq_innerSupportFun v.1
    rw [← hyEq]
    exact (mem_logCombinationBody_iff.mp hy) v
  have hM2_nn : 0 ≤ M₂.innerSupportFun v.1 := by simpa using M₂.inner_le_innerSupportFun v.1 h02
  have h1 := hx v
  rw [lpMeanVal_zero] at h1
  refine h1.trans ?_
  have hmul : M₁.innerSupportFun v.1 * M₂.innerSupportFun v.1 ≤
      (K.innerSupportFun v.1 ^ (1 - lam₁) * L.innerSupportFun v.1 ^ lam₁) *
      (K.innerSupportFun v.1 ^ (1 - lam₂) * L.innerSupportFun v.1 ^ lam₂) :=
    mul_le_mul hM1 hM2 hM2_nn (mul_nonneg (Real.rpow_nonneg hKnn _) (Real.rpow_nonneg hLnn _))
  refine (Real.sqrt_le_sqrt hmul).trans_eq ?_
  rw [Real.sqrt_eq_rpow]
  have hre : (K.innerSupportFun v.1 ^ (1 - lam₁) * L.innerSupportFun v.1 ^ lam₁) *
      (K.innerSupportFun v.1 ^ (1 - lam₂) * L.innerSupportFun v.1 ^ lam₂) =
      (K.innerSupportFun v.1 ^ (1 - lam₁) * K.innerSupportFun v.1 ^ (1 - lam₂)) *
      (L.innerSupportFun v.1 ^ lam₁ * L.innerSupportFun v.1 ^ lam₂) := by ring
  rw [hre, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  · rcases eq_or_lt_of_le hKnn with hK0 | hKpos
    · rw [← hK0]
      by_cases h11 : 1 - lam₁ = 0
      · by_cases h12 : 1 - lam₂ = 0
        · have : 1 - (lam₁ + lam₂) / 2 = 0 := by linarith
          simp [h11, h12, this]
        · have : 1 - (lam₁ + lam₂) / 2 ≠ 0 := fun h ↦ h12 (by linarith [h₁.2, h₂.2])
          simp [h11, h12, this]
      · have : 1 - (lam₁ + lam₂) / 2 ≠ 0 := fun h ↦ h11 (by linarith [h₁.2, h₂.2])
        simp [h11, this]
    · rw [← Real.rpow_add hKpos, ← Real.rpow_mul hKpos.le]
      congr 1; ring
  · rcases eq_or_lt_of_le hLnn with hL0 | hLpos
    · rw [← hL0]
      by_cases h11 : lam₁ = 0
      · by_cases h12 : lam₂ = 0
        · simp [h11, h12]
        · simp [h11, h12]
      · have : (lam₁ + lam₂) / 2 ≠ 0 := fun h ↦ h11 (by linarith [h₁.1, h₂.1])
        simp [h11, this]
    · rw [← Real.rpow_add hLpos, ← Real.rpow_mul hLpos.le]
      congr 1; ring

/-! ### Dar's maximal translated intersection volume $M(K, L)$ -/

/-- Dar's maximal translated intersection volume
$$M(K, L) = \sup_{x \in \mathbb{R}^n} |K \cap (x + L)|.$$ -/
def maxIntersectionVol {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real ((K : Set _) ∩ (x +ᵥ (L : Set _))))

/-- Definitional unfolding of `maxIntersectionVol`. -/
theorem maxIntersectionVol_def {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    maxIntersectionVol K L =
      sSup (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real ((K : Set _) ∩ (x +ᵥ (L : Set _)))) := by
  unfold maxIntersectionVol; rfl

theorem bddAbove_range_inter_vadd_vol {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real ((K : Set _) ∩ (x +ᵥ (L : Set _)))) := by
  refine ⟨(volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ENNReal.toReal_mono K.isCompact.measure_lt_top.ne (measure_mono Set.inter_subset_left)

theorem volumeReal_inter_vadd_le_maxIntersectionVol {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real ((K : Set _) ∩ (x +ᵥ (L : Set _))) ≤
      maxIntersectionVol K L := by
  rw [maxIntersectionVol_def]
  exact le_csSup (bddAbove_range_inter_vadd_vol K L) ⟨x, rfl⟩

theorem volumeReal_inter_le_maxIntersectionVol {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real ((K : Set _) ∩ (L : Set _)) ≤
      maxIntersectionVol K L := by
  simpa using volumeReal_inter_vadd_le_maxIntersectionVol K L 0

theorem maxIntersectionVol_le_left {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    maxIntersectionVol K L ≤ (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) := by
  rw [maxIntersectionVol_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact ENNReal.toReal_mono K.isCompact.measure_lt_top.ne (measure_mono Set.inter_subset_left)

theorem maxIntersectionVol_le_right {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    maxIntersectionVol K L ≤ (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set _) := by
  rw [maxIntersectionVol_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin n))) (x +ᵥ (L : Set _)) ≠ ⊤ := by
    rw [measure_vadd]; exact L.isCompact.measure_lt_top.ne
  have hle : (volume : Measure (EuclideanSpace ℝ (Fin n))).real ((K : Set _) ∩ (x +ᵥ (L : Set _))) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (x +ᵥ (L : Set _)) :=
    ENNReal.toReal_mono hfin (measure_mono Set.inter_subset_right)
  rw [Measure.real, Measure.real, measure_vadd] at hle
  exact hle

theorem maxIntersectionVol_le_sqrt_mul {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    maxIntersectionVol K L ≤
      Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set _)) := by
  have hMnn : 0 ≤ maxIntersectionVol K L :=
    ENNReal.toReal_nonneg.trans (volumeReal_inter_le_maxIntersectionVol K L)
  rw [← Real.sqrt_sq hMnn]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact mul_le_mul (maxIntersectionVol_le_left K L) (maxIntersectionVol_le_right K L)
    hMnn ENNReal.toReal_nonneg

theorem maxIntersectionVol_vadd_left {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    maxIntersectionVol (a +ᵥ K) L = maxIntersectionVol K L := by
  rw [maxIntersectionVol_def, maxIntersectionVol_def]
  congr 1; ext y; constructor
  · rintro ⟨x, rfl⟩
    refine ⟨-a + x, ?_⟩
    have hEq : (a +ᵥ (K : Set (EuclideanSpace ℝ (Fin n)))) ∩
        (x +ᵥ (L : Set (EuclideanSpace ℝ (Fin n)))) =
        a +ᵥ ((K : Set (EuclideanSpace ℝ (Fin n))) ∩
          ((-a + x) +ᵥ (L : Set (EuclideanSpace ℝ (Fin n))))) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, ⟨l, hl, hlEq⟩⟩
        refine ⟨k, ⟨hk, ⟨l, hl, ?_⟩⟩, rfl⟩
        rw [add_assoc, hlEq]; abel
      · rintro ⟨k, ⟨hk, ⟨l, hl, hlEq⟩⟩, rfl⟩
        refine ⟨⟨k, hk, rfl⟩, ⟨l, hl, ?_⟩⟩
        rw [← hlEq]; abel
    dsimp only
    rw [ConvexBody.coe_vadd, hEq, Measure.real, Measure.real, measure_vadd]
  · rintro ⟨x, rfl⟩
    refine ⟨a + x, ?_⟩
    have hEq : (a +ᵥ (K : Set (EuclideanSpace ℝ (Fin n)))) ∩
        ((a + x) +ᵥ (L : Set (EuclideanSpace ℝ (Fin n)))) =
        a +ᵥ ((K : Set (EuclideanSpace ℝ (Fin n))) ∩
          (x +ᵥ (L : Set (EuclideanSpace ℝ (Fin n))))) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, ⟨l, hl, hlEq⟩⟩
        refine ⟨k, ⟨hk, ⟨l, hl, ?_⟩⟩, rfl⟩
        exact add_left_cancel (a := a) (by rw [← add_assoc, hlEq])
      · rintro ⟨k, ⟨hk, ⟨l, hl, hlEq⟩⟩, rfl⟩
        exact ⟨⟨k, hk, rfl⟩, ⟨l, hl, by rw [add_assoc, hlEq]⟩⟩
    dsimp only
    rw [ConvexBody.coe_vadd, hEq, Measure.real, Measure.real, measure_vadd]

theorem maxIntersectionVol_vadd_right {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n))
    (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    maxIntersectionVol K (b +ᵥ L) = maxIntersectionVol K L := by
  rw [maxIntersectionVol_def, maxIntersectionVol_def]
  congr 1; ext y; constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x + b, ?_⟩
    have hEq : x +ᵥ ((b +ᵥ L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) =
        (x + b) +ᵥ (L : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [ConvexBody.coe_vadd, add_vadd]
    dsimp only
    rw [hEq]
  · rintro ⟨x, rfl⟩
    refine ⟨x - b, ?_⟩
    have hEq : (x - b) +ᵥ ((b +ᵥ L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) =
        x +ᵥ (L : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [ConvexBody.coe_vadd, ← add_vadd, sub_add_cancel]
    dsimp only
    rw [hEq]

/-! ### Parallelograms with parallel sides in $\mathbb{R}^2$ -/

/-- Two planar convex bodies $K, L \subset \mathbb{R}^2$ are *parallelograms with parallel sides*
if there exists a linear isomorphism $T \in \mathrm{GL}_2(\mathbb{R})$ mapping both $K$ and $L$
onto nondegenerate axis-aligned rectangles. -/
def IsParallelogramWithParallelSides (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
    (∃ a₁ b₁ a₂ b₂ : ℝ, a₁ < b₁ ∧ a₂ < b₂ ∧
      T '' (K : Set (EuclideanSpace ℝ (Fin 2))) =
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₁ b₁ ∧ x 1 ∈ Icc a₂ b₂}) ∧
    (∃ c₁ d₁ c₂ d₂ : ℝ, c₁ < d₁ ∧ c₂ < d₂ ∧
      T '' (L : Set (EuclideanSpace ℝ (Fin 2))) =
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc c₁ d₁ ∧ x 1 ∈ Icc c₂ d₂})

/-- Definitional unfolding of `IsParallelogramWithParallelSides`. -/
theorem isParallelogramWithParallelSides_def (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    IsParallelogramWithParallelSides K L ↔
      ∃ T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        (∃ a₁ b₁ a₂ b₂ : ℝ, a₁ < b₁ ∧ a₂ < b₂ ∧
          T '' (K : Set (EuclideanSpace ℝ (Fin 2))) =
            {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₁ b₁ ∧ x 1 ∈ Icc a₂ b₂}) ∧
        (∃ c₁ d₁ c₂ d₂ : ℝ, c₁ < d₁ ∧ c₂ < d₂ ∧
          T '' (L : Set (EuclideanSpace ℝ (Fin 2))) =
            {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc c₁ d₁ ∧ x 1 ∈ Icc c₂ d₂}) := Iff.rfl

end Papers.arxiv_2609_08495
