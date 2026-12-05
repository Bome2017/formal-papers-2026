module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Albach, Jean-François Barraud,
   Misha Bialy, Johanna Bimmermann, Ana Chávez Cáliz, Mihai Damian, Lina Deschamps, Umberto
   Hryniewicz, Vincent Humilière, Boris Khesin, Levin Maier, Agustin Moreno, Alexandru Oancea,
   Olga Paris-Romaskevich, Alfonso Sorrentino, Serge Tabachnikov, "Open problems in billiards
   and quantitative symplectic geometry", arXiv:2602.12896, https://arxiv.org/abs/2602.12896v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Periodic Orbit Growth Rates (`Umberto.tex`) and Three Beads on a Ring (`Khesin.tex`)

Lean 4 formalization of the mathematical statements in two contributions to
*Open problems in billiards and quantitative symplectic geometry* (`arXiv:2602.12896v1`):

1. **Bernhard Albach, Umberto Hryniewicz, and Alexandru Oancea (`Umberto.tex`, lines 14–40)**:
   - Asymptotic growth regimes for primitive periodic orbit counting functions `P : ℝ → ℝ`:
     at least quadratic growth `liminf_{T → +∞} (log (P T) / log T) ≥ 2`
     (`HasAtLeastQuadraticGrowth`) and prime-number growth
     `liminf_{T → +∞} (P T * log T / T) > 0` (`HasPrimeNumberGrowth`), together with the
     open conjecture `ReebQuadraticOrTwoOrbitsConjecture` (Conjecture 1) and
     `HamiltonianQuadraticOrFiniteConjecture` (Problem 1) stated as named `Prop` predicates.
   - Proof that any nonnegative counting function with at least quadratic growth satisfies
     `P T * log T / T → +∞` (`tendsto_primeNumberRatio_atTop_of_hasAtLeastQuadraticGrowth`) and
     hence has prime-number growth (`hasPrimeNumberGrowth_of_hasAtLeastQuadraticGrowth`), together
     with the sharpness example `P T = T / log T`
     (`exists_hasPrimeNumberGrowth_not_hasAtLeastQuadraticGrowth`).
2. **Boris Khesin (`Khesin.tex`, lines 54–65)**:
   - Angle formula `beadAngle m₁ m₂ m₃ = arctan √(m₁ (m₁ + m₂ + m₃) / (m₂ m₃))` relating three
     elastic beads of masses `m₁, m₂, m₃` on a frictionless ring to a triangular billiard table:
     acute triangle sum `α₁ + α₂ + α₃ = π` for positive masses (`beadAngle_sum_eq_pi`), the
     heavy-bead right-triangle limit as `m₃ → +∞` (`tendsto_beadAngle_third_atTop`,
     `tendsto_beadAngle_first_atTop`, `tendsto_beadAngle_second_atTop`), and the Glashow–Mittag
     negative-mass condition `(m₁ + m₂ + m₃) m₁ m₂ m₃ > 0` producing an obtuse triangle
     (`glashowMittagCondition`, `beadAngle_obtuse_mem_Ioo`, `beadAngle_obtuse_sum_eq_pi`).

## Main declarations

- `Papers.arxiv_2602_12896.HasAtLeastQuadraticGrowth`,
  `Papers.arxiv_2602_12896.hasAtLeastQuadraticGrowth_iff`,
  `Papers.arxiv_2602_12896.HasPrimeNumberGrowth`,
  `Papers.arxiv_2602_12896.hasPrimeNumberGrowth_iff`,
  `Papers.arxiv_2602_12896.ReebQuadraticOrTwoOrbitsConjecture`,
  `Papers.arxiv_2602_12896.HamiltonianQuadraticOrFiniteConjecture`,
  `Papers.arxiv_2602_12896.tendsto_primeNumberRatio_atTop_of_hasAtLeastQuadraticGrowth`,
  `Papers.arxiv_2602_12896.hasPrimeNumberGrowth_of_hasAtLeastQuadraticGrowth`,
  `Papers.arxiv_2602_12896.exists_hasPrimeNumberGrowth_not_hasAtLeastQuadraticGrowth`.
- `Papers.arxiv_2602_12896.beadAngle`, `Papers.arxiv_2602_12896.beadAngle_def`,
  `Papers.arxiv_2602_12896.beadAngle_lt_pi_div_two`, `Papers.arxiv_2602_12896.beadAngle_pos`,
  `Papers.arxiv_2602_12896.beadAngle_sum_eq_pi`,
  `Papers.arxiv_2602_12896.tendsto_beadAngle_third_atTop`,
  `Papers.arxiv_2602_12896.tendsto_beadAngle_first_atTop`,
  `Papers.arxiv_2602_12896.tendsto_beadAngle_second_atTop`,
  `Papers.arxiv_2602_12896.glashowMittagCondition`,
  `Papers.arxiv_2602_12896.beadAngle_radicand_pos_of_glashowMittag`,
  `Papers.arxiv_2602_12896.beadAngle_obtuse_mem_Ioo`,
  `Papers.arxiv_2602_12896.beadAngle_obtuse_sum_eq_pi`.

## Source correspondence

- `Contributions/Umberto.tex` (lines 14–40).
- `Contributions/Khesin.tex` (lines 54–65).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2602_12896

/-! ### Albach–Hryniewicz–Oancea: Periodic orbit growth rates -/

/-- A counting function `P : ℝ → ℝ` has **at least quadratic growth** when
`2 ≤ liminf_{T → +∞} (log (P T) / log T)` in `EReal`. -/
def HasAtLeastQuadraticGrowth (P : ℝ → ℝ) : Prop :=
  (2 : EReal) ≤ liminf (fun T : ℝ ↦ ((Real.log (P T) / Real.log T : ℝ) : EReal)) atTop

/-- Unfolding characterization of `HasAtLeastQuadraticGrowth`. -/
theorem hasAtLeastQuadraticGrowth_iff (P : ℝ → ℝ) :
    HasAtLeastQuadraticGrowth P ↔
      (2 : EReal) ≤ liminf (fun T : ℝ ↦ ((Real.log (P T) / Real.log T : ℝ) : EReal)) atTop :=
  Iff.rfl

/-- A counting function `P : ℝ → ℝ` has **prime-number growth** when
`0 < liminf_{T → +∞} (P T * log T / T)` in `EReal`. -/
def HasPrimeNumberGrowth (P : ℝ → ℝ) : Prop :=
  (0 : EReal) < liminf (fun T : ℝ ↦ ((P T * Real.log T / T : ℝ) : EReal)) atTop

/-- Unfolding characterization of `HasPrimeNumberGrowth`. -/
theorem hasPrimeNumberGrowth_iff (P : ℝ → ℝ) :
    HasPrimeNumberGrowth P ↔
      (0 : EReal) < liminf (fun T : ℝ ↦ ((P T * Real.log T / T : ℝ) : EReal)) atTop :=
  Iff.rfl

/-- **Albach–Hryniewicz–Oancea Conjecture 1 (Reeb orbit growth dichotomy)**: for the primitive
periodic-orbit counting function `P : ℝ → ℝ` of a Reeb flow on a closed connected `3`-manifold,
either there are eventually `2` primitive periodic orbits (`∀ᶠ T in atTop, P T = 2`), or `P` has at
least quadratic growth (`HasAtLeastQuadraticGrowth P`). -/
def ReebQuadraticOrTwoOrbitsConjecture (P : ℝ → ℝ) : Prop :=
  (∀ᶠ T : ℝ in atTop, P T = 2) ∨ HasAtLeastQuadraticGrowth P

/-- **Albach–Hryniewicz–Oancea Problem 1 (Higher-dimensional Hamiltonian growth dichotomy)**: for
the primitive periodic-point counting function `P : ℝ → ℝ` of a Hamiltonian diffeomorphism on a
closed symplectic manifold, either the total number of primitive periodic points is finite
(`∃ N : ℕ, ∀ᶠ T in atTop, P T = (N : ℝ)`), or `P` has at least quadratic growth. -/
def HamiltonianQuadraticOrFiniteConjecture (P : ℝ → ℝ) : Prop :=
  (∃ N : ℕ, ∀ᶠ T : ℝ in atTop, P T = (N : ℝ)) ∨ HasAtLeastQuadraticGrowth P

/-- Any nonnegative counting function with at least quadratic growth satisfies
`P T * log T / T → +∞` as `T → +∞`. -/
theorem tendsto_primeNumberRatio_atTop_of_hasAtLeastQuadraticGrowth {P : ℝ → ℝ}
    (hP : ∀ T, 0 ≤ P T) (hquad : HasAtLeastQuadraticGrowth P) :
    Tendsto (fun T ↦ P T * Real.log T / T) atTop atTop := by
  have hlt : ((3 / 2 : ℝ) : EReal) <
      liminf (fun T : ℝ ↦ ((Real.log (P T) / Real.log T : ℝ) : EReal)) atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by norm_num)) hquad
  have hev : ∀ᶠ T : ℝ in atTop,
      ((3 / 2 : ℝ) : EReal) < ((Real.log (P T) / Real.log T : ℝ) : EReal) :=
    eventually_lt_of_lt_liminf hlt
  have hbound : ∀ᶠ T : ℝ in atTop, T ^ (1 / 2 : ℝ) * Real.log T ≤ P T * Real.log T / T := by
    filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with T hT_ratio hT1
    have hlogT : 0 < Real.log T := Real.log_pos hT1
    have hT0 : 0 < T := zero_lt_one.trans hT1
    have hratio : (3 / 2 : ℝ) < Real.log (P T) / Real.log T := EReal.coe_lt_coe_iff.1 hT_ratio
    have hlog_gt : (3 / 2 : ℝ) * Real.log T < Real.log (P T) := (lt_div_iff₀ hlogT).1 hratio
    have hPT_ne : P T ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at hlog_gt
      linarith
    have hPT_pos : 0 < P T := lt_of_le_of_ne (hP T) (Ne.symm hPT_ne)
    have hexp : T ^ (3 / 2 : ℝ) ≤ P T := by
      rw [Real.rpow_def_of_pos hT0, mul_comm]
      calc Real.exp ((3 / 2 : ℝ) * Real.log T) ≤ Real.exp (Real.log (P T)) :=
            (Real.exp_lt_exp.2 hlog_gt).le
        _ = P T := Real.exp_log hPT_pos
    have hrpow : T ^ (1 / 2 : ℝ) = T ^ (3 / 2 : ℝ) / T := by
      rw [show (1 / 2 : ℝ) = 3 / 2 - 1 by norm_num, Real.rpow_sub hT0, Real.rpow_one]
    rw [hrpow]
    calc T ^ (3 / 2 : ℝ) / T * Real.log T
        = T ^ (3 / 2 : ℝ) * Real.log T / T := by ring
      _ ≤ P T * Real.log T / T := by gcongr
  have h_rpow : Tendsto (fun T : ℝ ↦ T ^ (1 / 2 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h_prod : Tendsto (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T) atTop atTop :=
    h_rpow.atTop_mul_atTop₀ Real.tendsto_log_atTop
  exact tendsto_atTop_mono' atTop hbound h_prod

/-- At least quadratic growth implies prime-number growth for any nonnegative counting function. -/
theorem hasPrimeNumberGrowth_of_hasAtLeastQuadraticGrowth {P : ℝ → ℝ}
    (hP : ∀ T, 0 ≤ P T) (hquad : HasAtLeastQuadraticGrowth P) :
    HasPrimeNumberGrowth P := by
  have htend := tendsto_primeNumberRatio_atTop_of_hasAtLeastQuadraticGrowth hP hquad
  have hev : ∀ᶠ T : ℝ in atTop, (1 : EReal) ≤ ((P T * Real.log T / T : ℝ) : EReal) := by
    filter_upwards [htend.eventually_ge_atTop 1] with T hT
    exact EReal.coe_le_coe_iff.2 hT
  have hle : (1 : EReal) ≤ liminf (fun T : ℝ ↦ ((P T * Real.log T / T : ℝ) : EReal)) atTop :=
    le_liminf_of_le (by isBoundedDefault) hev
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 zero_lt_one) hle

/-- Sharpness: `P T := if 1 < T then T / Real.log T else 0` is nonnegative and has prime-number
growth, yet does not have at least quadratic growth. -/
theorem exists_hasPrimeNumberGrowth_not_hasAtLeastQuadraticGrowth :
    ∃ P : ℝ → ℝ, (∀ T, 0 ≤ P T) ∧ HasPrimeNumberGrowth P ∧ ¬ HasAtLeastQuadraticGrowth P := by
  refine ⟨fun T ↦ if 1 < T then T / Real.log T else 0, ?_, ?_, ?_⟩
  · intro T
    dsimp only
    split_ifs with hT
    · exact div_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le
    · exact le_rfl
  · have hev : ∀ᶠ T : ℝ in atTop,
        ((1 : ℝ) : EReal) ≤
          (((if 1 < T then T / Real.log T else 0) * Real.log T / T : ℝ) : EReal) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
      have hT0 : T ≠ 0 := (zero_lt_one.trans hT).ne'
      simp only [hT, ↓reduceIte]
      have h1 : T / Real.log T * Real.log T / T = 1 := by field_simp [hlogT, hT0]
      rw [h1]
    have hle : (1 : EReal) ≤
        liminf (fun T : ℝ ↦
          (((if 1 < T then T / Real.log T else 0) * Real.log T / T : ℝ) : EReal)) atTop :=
      le_liminf_of_le (by isBoundedDefault) hev
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 zero_lt_one) hle
  · intro hquad
    have hlim_le : liminf (fun T : ℝ ↦
        ((Real.log (if 1 < T then T / Real.log T else 0) / Real.log T : ℝ) : EReal)) atTop ≤
        (1 : EReal) := by
      refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
      refine (eventually_gt_atTop (Real.exp 1)).frequently.mono fun T hT ↦ ?_
      have hT1 : 1 < T := lt_trans (by linarith [Real.add_one_le_exp 1]) hT
      have hlogT_gt : 1 < Real.log T := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hT
      have hlogT_pos : 0 < Real.log T := zero_lt_one.trans hlogT_gt
      have hT_pos : 0 < T := zero_lt_one.trans hT1
      simp only [hT1, ↓reduceIte]
      rw [Real.log_div hT_pos.ne' hlogT_pos.ne']
      have hloglog : 0 < Real.log (Real.log T) := Real.log_pos hlogT_gt
      have hdiv_le : (Real.log T - Real.log (Real.log T)) / Real.log T ≤ 1 := by
        rw [div_le_one hlogT_pos]
        linarith
      exact EReal.coe_le_coe_iff.2 hdiv_le
    have h21 : (2 : EReal) ≤ (1 : EReal) := hquad.trans hlim_le
    exact (EReal.coe_lt_coe_iff.2 (by norm_num : (1 : ℝ) < 2)).not_ge h21

/-! ### Boris Khesin: Three beads on a ring and Glashow–Mittag condition -/

/-- Triangle angle associated to three beads of masses `m₁, m₂, m₃` on a frictionless ring:
`arctan √(m₁ (m₁ + m₂ + m₃) / (m₂ m₃))`. -/
def beadAngle (m₁ m₂ m₃ : ℝ) : ℝ :=
  Real.arctan (Real.sqrt (m₁ * (m₁ + m₂ + m₃) / (m₂ * m₃)))

/-- Unfolding lemma for `beadAngle`. -/
theorem beadAngle_def (m₁ m₂ m₃ : ℝ) :
    beadAngle m₁ m₂ m₃ = Real.arctan (Real.sqrt (m₁ * (m₁ + m₂ + m₃) / (m₂ * m₃))) :=
  rfl

/-- The **Glashow–Mittag condition** `(m₁ + m₂ + m₃) m₁ m₂ m₃ > 0` ensuring that three signed
masses `m₁, m₂, m₃` correspond to a nondegenerate Euclidean billiard triangle. -/
def glashowMittagCondition (m₁ m₂ m₃ : ℝ) : Prop :=
  0 < (m₁ + m₂ + m₃) * m₁ * m₂ * m₃

/-- Every bead angle is strictly less than `π / 2`. -/
theorem beadAngle_lt_pi_div_two (m₁ m₂ m₃ : ℝ) :
    beadAngle m₁ m₂ m₃ < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

/-- When all three masses are positive, `beadAngle m₁ m₂ m₃` is strictly positive. -/
theorem beadAngle_pos {m₁ m₂ m₃ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) :
    0 < beadAngle m₁ m₂ m₃ := by
  rw [beadAngle, Real.arctan_pos]
  exact Real.sqrt_pos.2 (div_pos (mul_pos hm₁ (by linarith)) (mul_pos hm₂ hm₃))

private lemma beadAngle_eq_arctan_abs_mul {m₁ m₂ m₃ : ℝ} (hgm : glashowMittagCondition m₁ m₂ m₃) :
    beadAngle m₁ m₂ m₃ =
      Real.arctan (|m₁| * Real.sqrt ((m₁ + m₂ + m₃) / (m₁ * m₂ * m₃))) := by
  dsimp [glashowMittagCondition] at hgm
  have hm₁ : m₁ ≠ 0 := by intro h; simp [h] at hgm
  have hm₂ : m₂ ≠ 0 := by intro h; simp [h] at hgm
  have hm₃ : m₃ ≠ 0 := by intro h; simp [h] at hgm
  have hpos : 0 ≤ (m₁ + m₂ + m₃) / (m₁ * m₂ * m₃) := by
    have hsq : 0 < (m₁ * m₂ * m₃) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hm₁ hm₂) hm₃)
    have hid : (m₁ + m₂ + m₃) / (m₁ * m₂ * m₃) =
        ((m₁ + m₂ + m₃) * m₁ * m₂ * m₃) / (m₁ * m₂ * m₃) ^ 2 := by
      field_simp [hm₁, hm₂, hm₃]
    rw [hid]
    exact (div_pos hgm hsq).le
  rw [beadAngle]
  congr 1
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg m₁)]
  congr 1
  field_simp [hm₁, hm₂, hm₃]

/-- For three positive masses, the associated triangle angles sum to `π` (acute triangle). -/
theorem beadAngle_sum_eq_pi {m₁ m₂ m₃ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) :
    beadAngle m₁ m₂ m₃ + beadAngle m₂ m₃ m₁ + beadAngle m₃ m₁ m₂ = Real.pi := by
  have hgm : glashowMittagCondition m₁ m₂ m₃ := by
    dsimp [glashowMittagCondition]; positivity
  have hgm2 : glashowMittagCondition m₂ m₃ m₁ := by
    dsimp [glashowMittagCondition] at hgm ⊢; linarith
  have hgm3 : glashowMittagCondition m₃ m₁ m₂ := by
    dsimp [glashowMittagCondition] at hgm ⊢; linarith
  rw [beadAngle_eq_arctan_abs_mul hgm, beadAngle_eq_arctan_abs_mul hgm2,
    beadAngle_eq_arctan_abs_mul hgm3]
  set r := Real.sqrt ((m₁ + m₂ + m₃) / (m₁ * m₂ * m₃))
  have hr2 : r ^ 2 = (m₁ + m₂ + m₃) / (m₁ * m₂ * m₃) :=
    Real.sq_sqrt (div_nonneg (by positivity) (by positivity))
  have hr_cyc1 : (m₂ + m₃ + m₁) / (m₂ * m₃ * m₁) = (m₁ + m₂ + m₃) / (m₁ * m₂ * m₃) := by ring
  have hr_cyc2 : (m₃ + m₁ + m₂) / (m₃ * m₁ * m₂) = (m₁ + m₂ + m₃) / (m₁ * m₂ * m₃) := by ring
  rw [hr_cyc1, hr_cyc2, abs_of_pos hm₁, abs_of_pos hm₂, abs_of_pos hm₃]
  have hmul : 1 < (m₁ * r) * (m₂ * r) := by
    have hcalc : (m₁ * r) * (m₂ * r) = (m₁ + m₂ + m₃) / m₃ := by
      calc (m₁ * r) * (m₂ * r) = (m₁ * m₂) * r ^ 2 := by ring
        _ = (m₁ * m₂) * ((m₁ + m₂ + m₃) / (m₁ * m₂ * m₃)) := by rw [hr2]
        _ = (m₁ + m₂ + m₃) / m₃ := by field_simp [hm₁.ne', hm₂.ne', hm₃.ne']
    rw [hcalc, one_lt_div hm₃]
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.2 (div_pos (by positivity) (by positivity))
  rw [Real.arctan_add_eq_add_pi hmul (mul_pos hm₁ hr_pos)]
  have hquot : (m₁ * r + m₂ * r) / (1 - (m₁ * r) * (m₂ * r)) = -(m₃ * r) := by
    have hprod : (m₁ * r) * (m₂ * r) - 1 = (m₁ + m₂) / m₃ := by
      have hcalc : (m₁ * r) * (m₂ * r) = (m₁ + m₂ + m₃) / m₃ := by
        calc (m₁ * r) * (m₂ * r) = (m₁ * m₂) * r ^ 2 := by ring
          _ = (m₁ * m₂) * ((m₁ + m₂ + m₃) / (m₁ * m₂ * m₃)) := by rw [hr2]
          _ = (m₁ + m₂ + m₃) / m₃ := by field_simp [hm₁.ne', hm₂.ne', hm₃.ne']
      rw [hcalc]
      field_simp [hm₃.ne']
      ring
    rw [show 1 - (m₁ * r) * (m₂ * r) = -((m₁ * r) * (m₂ * r) - 1) by ring, hprod]
    field_simp [hm₃.ne', (show m₁ + m₂ ≠ 0 by linarith)]
  rw [hquot, Real.arctan_neg]
  ring

/-- Right-triangle limit `m₃ → +∞`: the angle opposite the heavy bead converges to `π / 2`. -/
theorem tendsto_beadAngle_third_atTop {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Tendsto (fun m₃ ↦ beadAngle m₃ m₁ m₂) atTop (𝓝 (Real.pi / 2)) := by
  have hdiv : Tendsto (fun m₃ : ℝ ↦ m₃ * (m₃ + m₁ + m₂) / (m₁ * m₂)) atTop atTop := by
    have hadd : Tendsto (fun m₃ : ℝ ↦ m₃ + m₁ + m₂) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    have hmul : Tendsto (fun m₃ : ℝ ↦ m₃ * (m₃ + m₁ + m₂)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ hadd
    exact hmul.atTop_div_const (mul_pos hm₁ hm₂)
  have hsqrt : Tendsto (fun m₃ : ℝ ↦ Real.sqrt (m₃ * (m₃ + m₁ + m₂) / (m₁ * m₂))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hdiv
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hsqrt

/-- Right-triangle limit `m₃ → +∞`: the first acute angle converges to `arctan √(m₁ / m₂)`. -/
theorem tendsto_beadAngle_first_atTop {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Tendsto (fun m₃ ↦ beadAngle m₁ m₂ m₃) atTop (𝓝 (Real.arctan (Real.sqrt (m₁ / m₂)))) := by
  have hinv : Tendsto (fun m₃ : ℝ ↦ (m₁ + m₂) / m₃ + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have hmul : Tendsto (fun m₃ : ℝ ↦ (m₁ / m₂) * ((m₁ + m₂) / m₃ + 1)) atTop
      (𝓝 ((m₁ / m₂) * (0 + 1))) :=
    tendsto_const_nhds.mul hinv
  have heq : ∀ᶠ m₃ : ℝ in atTop,
      (m₁ / m₂) * ((m₁ + m₂) / m₃ + 1) = m₁ * (m₁ + m₂ + m₃) / (m₂ * m₃) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m₃ hm₃
    field_simp [hm₂.ne', hm₃.ne']
  have hrad : Tendsto (fun m₃ : ℝ ↦ m₁ * (m₁ + m₂ + m₃) / (m₂ * m₃)) atTop (𝓝 (m₁ / m₂)) := by
    rw [show m₁ / m₂ = (m₁ / m₂) * (0 + 1) by ring]
    exact hmul.congr' heq
  exact (Real.continuous_arctan.continuousAt.comp
    (Real.continuous_sqrt.continuousAt)).tendsto.comp hrad

/-- Right-triangle limit `m₃ → +∞`: the second acute angle converges to `arctan √(m₂ / m₁)`. -/
theorem tendsto_beadAngle_second_atTop {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Tendsto (fun m₃ ↦ beadAngle m₂ m₃ m₁) atTop (𝓝 (Real.arctan (Real.sqrt (m₂ / m₁)))) := by
  have hinv : Tendsto (fun m₃ : ℝ ↦ (m₂ + m₁) / m₃ + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have hmul : Tendsto (fun m₃ : ℝ ↦ (m₂ / m₁) * ((m₂ + m₁) / m₃ + 1)) atTop
      (𝓝 ((m₂ / m₁) * (0 + 1))) :=
    tendsto_const_nhds.mul hinv
  have heq : ∀ᶠ m₃ : ℝ in atTop,
      (m₂ / m₁) * ((m₂ + m₁) / m₃ + 1) = m₂ * (m₂ + m₃ + m₁) / (m₃ * m₁) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m₃ hm₃
    field_simp [hm₁.ne', hm₃.ne']
    ring
  have hrad : Tendsto (fun m₃ : ℝ ↦ m₂ * (m₂ + m₃ + m₁) / (m₃ * m₁)) atTop (𝓝 (m₂ / m₁)) := by
    rw [show m₂ / m₁ = (m₂ / m₁) * (0 + 1) by ring]
    exact hmul.congr' heq
  exact (Real.continuous_arctan.continuousAt.comp
    (Real.continuous_sqrt.continuousAt)).tendsto.comp hrad

/-- Under the Glashow–Mittag condition `(m₁ + m₂ + m₃) m₁ m₂ m₃ > 0`, all three masses are nonzero
and all three cyclic radicands in `beadAngle` are strictly positive. -/
theorem beadAngle_radicand_pos_of_glashowMittag {m₁ m₂ m₃ : ℝ}
    (hgm : glashowMittagCondition m₁ m₂ m₃) :
    m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₃ ≠ 0 ∧
      0 < m₁ * (m₁ + m₂ + m₃) / (m₂ * m₃) ∧
      0 < m₂ * (m₂ + m₃ + m₁) / (m₃ * m₁) ∧
      0 < m₃ * (m₃ + m₁ + m₂) / (m₁ * m₂) := by
  dsimp [glashowMittagCondition] at hgm
  have hm₁ : m₁ ≠ 0 := by intro h; simp [h] at hgm
  have hm₂ : m₂ ≠ 0 := by intro h; simp [h] at hgm
  have hm₃ : m₃ ≠ 0 := by intro h; simp [h] at hgm
  refine ⟨hm₁, hm₂, hm₃, ?_, ?_, ?_⟩
  · have hid : m₁ * (m₁ + m₂ + m₃) / (m₂ * m₃) =
        ((m₁ + m₂ + m₃) * m₁ * m₂ * m₃) / (m₂ * m₃) ^ 2 := by
      field_simp [hm₂, hm₃]
    rw [hid]
    exact div_pos hgm (sq_pos_of_ne_zero (mul_ne_zero hm₂ hm₃))
  · have hid : m₂ * (m₂ + m₃ + m₁) / (m₃ * m₁) =
        ((m₁ + m₂ + m₃) * m₁ * m₂ * m₃) / (m₃ * m₁) ^ 2 := by
      field_simp [hm₃, hm₁]
      ring
    rw [hid]
    exact div_pos hgm (sq_pos_of_ne_zero (mul_ne_zero hm₃ hm₁))
  · have hid : m₃ * (m₃ + m₁ + m₂) / (m₁ * m₂) =
        ((m₁ + m₂ + m₃) * m₁ * m₂ * m₃) / (m₁ * m₂) ^ 2 := by
      field_simp [hm₁, hm₂]
      ring
    rw [hid]
    exact div_pos hgm (sq_pos_of_ne_zero (mul_ne_zero hm₁ hm₂))

/-- Under the Glashow–Mittag condition, `π - beadAngle m₁ m₂ m₃ ∈ (π / 2, π)` is an obtuse angle
and `beadAngle m₂ m₃ m₁, beadAngle m₃ m₁ m₂ ∈ (0, π / 2)` are acute angles. -/
theorem beadAngle_obtuse_mem_Ioo {m₁ m₂ m₃ : ℝ}
    (hgm : glashowMittagCondition m₁ m₂ m₃) :
    Real.pi / 2 < Real.pi - beadAngle m₁ m₂ m₃ ∧
      Real.pi - beadAngle m₁ m₂ m₃ < Real.pi ∧
      0 < beadAngle m₂ m₃ m₁ ∧ beadAngle m₂ m₃ m₁ < Real.pi / 2 ∧
      0 < beadAngle m₃ m₁ m₂ ∧ beadAngle m₃ m₁ m₂ < Real.pi / 2 := by
  obtain ⟨_, _, _, hr₁, hr₂, hr₃⟩ := beadAngle_radicand_pos_of_glashowMittag hgm
  have h1pos : 0 < beadAngle m₁ m₂ m₃ := Real.arctan_pos.2 (Real.sqrt_pos.2 hr₁)
  have h2pos : 0 < beadAngle m₂ m₃ m₁ := Real.arctan_pos.2 (Real.sqrt_pos.2 hr₂)
  have h3pos : 0 < beadAngle m₃ m₁ m₂ := Real.arctan_pos.2 (Real.sqrt_pos.2 hr₃)
  exact ⟨by linarith [beadAngle_lt_pi_div_two m₁ m₂ m₃], by linarith,
    h2pos, beadAngle_lt_pi_div_two m₂ m₃ m₁,
    h3pos, beadAngle_lt_pi_div_two m₃ m₁ m₂⟩

/-- When the Glashow–Mittag condition holds and `m₁` has opposite sign to `m₂, m₃`, the obtuse
angle `π - beadAngle m₁ m₂ m₃` and the two acute angles `beadAngle m₂ m₃ m₁` and
`beadAngle m₃ m₁ m₂` sum to `π`. -/
theorem beadAngle_obtuse_sum_eq_pi {m₁ m₂ m₃ : ℝ}
    (hgm : glashowMittagCondition m₁ m₂ m₃) (h23 : 0 < m₂ * m₃) (h12 : m₁ * m₂ < 0) :
    (Real.pi - beadAngle m₁ m₂ m₃) + beadAngle m₂ m₃ m₁ + beadAngle m₃ m₁ m₂ = Real.pi := by
  obtain ⟨hm₁, hm₂, hm₃, _, _, _⟩ := beadAngle_radicand_pos_of_glashowMittag hgm
  have hgm2 : glashowMittagCondition m₂ m₃ m₁ := by
    dsimp [glashowMittagCondition] at hgm ⊢; linarith
  have hgm3 : glashowMittagCondition m₃ m₁ m₂ := by
    dsimp [glashowMittagCondition] at hgm ⊢; linarith
  rw [beadAngle_eq_arctan_abs_mul hgm, beadAngle_eq_arctan_abs_mul hgm2,
    beadAngle_eq_arctan_abs_mul hgm3]
  dsimp [glashowMittagCondition] at hgm
  set r := Real.sqrt ((m₁ + m₂ + m₃) / (m₁ * m₂ * m₃))
  have hr_nonneg : 0 ≤ (m₁ + m₂ + m₃) / (m₁ * m₂ * m₃) := by
    have hsq : 0 < (m₁ * m₂ * m₃) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hm₁ hm₂) hm₃)
    have hid : (m₁ + m₂ + m₃) / (m₁ * m₂ * m₃) =
        ((m₁ + m₂ + m₃) * m₁ * m₂ * m₃) / (m₁ * m₂ * m₃) ^ 2 := by
      field_simp [hm₁, hm₂, hm₃]
    rw [hid]
    exact (div_pos hgm hsq).le
  have hr2 : r ^ 2 = (m₁ + m₂ + m₃) / (m₁ * m₂ * m₃) := Real.sq_sqrt hr_nonneg
  have hr_cyc1 : (m₂ + m₃ + m₁) / (m₂ * m₃ * m₁) = (m₁ + m₂ + m₃) / (m₁ * m₂ * m₃) := by ring
  have hr_cyc2 : (m₃ + m₁ + m₂) / (m₃ * m₁ * m₂) = (m₁ + m₂ + m₃) / (m₁ * m₂ * m₃) := by ring
  rw [hr_cyc1, hr_cyc2]
  have hm13 : m₁ * m₃ < 0 := by
    have h : m₁ * m₃ = (m₁ * m₂) * (m₂ * m₃) / m₂ ^ 2 := by field_simp [hm₂]
    rw [h]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h12 h23) (sq_pos_of_ne_zero hm₂)
  have hmM : 0 < m₁ * (m₁ + m₂ + m₃) := by
    have h : m₁ * (m₁ + m₂ + m₃) = ((m₁ + m₂ + m₃) * m₁ * m₂ * m₃) / (m₂ * m₃) := by
      field_simp [hm₂, hm₃]
    rw [h]
    exact div_pos hgm h23
  have hM_abs : |m₁ + m₂ + m₃| = |m₁| - |m₂| - |m₃| := by
    rcases lt_or_gt_of_ne hm₁ with hm₁_neg | hm₁_pos
    · have hm₂_pos : 0 < m₂ := by nlinarith
      have hm₃_pos : 0 < m₃ := by nlinarith
      have hM_neg : m₁ + m₂ + m₃ < 0 := by nlinarith
      rw [abs_of_neg hM_neg, abs_of_neg hm₁_neg, abs_of_pos hm₂_pos, abs_of_pos hm₃_pos]
      ring
    · have hm₂_neg : m₂ < 0 := by nlinarith
      have hm₃_neg : m₃ < 0 := by nlinarith
      have hM_pos : 0 < m₁ + m₂ + m₃ := by nlinarith
      rw [abs_of_pos hM_pos, abs_of_pos hm₁_pos, abs_of_neg hm₂_neg, abs_of_neg hm₃_neg]
      ring
  have hr2_abs : r ^ 2 = (|m₁| - |m₂| - |m₃|) / (|m₁| * |m₂| * |m₃|) := by
    rw [hr2, ← hM_abs]
    rcases lt_or_gt_of_ne hm₁ with hm₁_neg | hm₁_pos
    · have hm₂_pos : 0 < m₂ := by nlinarith
      have hm₃_pos : 0 < m₃ := by nlinarith
      have hM_neg : m₁ + m₂ + m₃ < 0 := by nlinarith
      rw [abs_of_neg hM_neg, abs_of_neg hm₁_neg, abs_of_pos hm₂_pos, abs_of_pos hm₃_pos]
      ring
    · have hm₂_neg : m₂ < 0 := by nlinarith
      have hm₃_neg : m₃ < 0 := by nlinarith
      have hM_pos : 0 < m₁ + m₂ + m₃ := by nlinarith
      rw [abs_of_pos hM_pos, abs_of_pos hm₁_pos, abs_of_neg hm₂_neg, abs_of_neg hm₃_neg]
      ring
  have ha1 : 0 < |m₁| := abs_pos.2 hm₁
  have ha2 : 0 < |m₂| := abs_pos.2 hm₂
  have ha3 : 0 < |m₃| := abs_pos.2 hm₃
  have hmul : (|m₂| * r) * (|m₃| * r) < 1 := by
    have hcalc : (|m₂| * r) * (|m₃| * r) = (|m₁| - |m₂| - |m₃|) / |m₁| := by
      calc (|m₂| * r) * (|m₃| * r) = (|m₂| * |m₃|) * r ^ 2 := by ring
        _ = (|m₂| * |m₃|) * ((|m₁| - |m₂| - |m₃|) / (|m₁| * |m₂| * |m₃|)) := by rw [hr2_abs]
        _ = (|m₁| - |m₂| - |m₃|) / |m₁| := by field_simp [ha1.ne', ha2.ne', ha3.ne']
    rw [hcalc, div_lt_one ha1]
    linarith
  have hquot : (|m₂| * r + |m₃| * r) / (1 - (|m₂| * r) * (|m₃| * r)) = |m₁| * r := by
    have hcalc : (|m₂| * r) * (|m₃| * r) = (|m₁| - |m₂| - |m₃|) / |m₁| := by
      calc (|m₂| * r) * (|m₃| * r) = (|m₂| * |m₃|) * r ^ 2 := by ring
        _ = (|m₂| * |m₃|) * ((|m₁| - |m₂| - |m₃|) / (|m₁| * |m₂| * |m₃|)) := by rw [hr2_abs]
        _ = (|m₁| - |m₂| - |m₃|) / |m₁| := by field_simp [ha1.ne', ha2.ne', ha3.ne']
    rw [hcalc]
    have hsum_pos : 0 < |m₂| + |m₃| := add_pos ha2 ha3
    have hden : 1 - (|m₁| - |m₂| - |m₃|) / |m₁| = (|m₂| + |m₃|) / |m₁| := by
      field_simp [ha1.ne']
      ring
    rw [hden]
    field_simp [ha1.ne', hsum_pos.ne']
  have hsum : Real.arctan (|m₂| * r) + Real.arctan (|m₃| * r) = Real.arctan (|m₁| * r) := by
    rw [Real.arctan_add hmul, hquot]
  linarith [hsum]

end Papers.arxiv_2602_12896
