module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23750.TrinomialDefs
public import Papers.arxiv_2606_23750.HypergeometricIdentities
public import Papers.arxiv_2606_23750.CubicHelpers
public import Papers.arxiv_2606_23750.CubicSmallRoots
public import Papers.arxiv_2606_23750.CubicLargeRoots
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation

/-!
# Birkeland's Hypergeometric Cubic Solutions (Appendix B)

Formalizes Appendix B (`CC26_4.tex:995-1218`) under standard Lean axioms:

1. Domain `|27 q^2| < |4 p^3|`: Birkeland's series `birkelandSmallX1..3` (`eq:Bx123`), their
   complex analogues `birkelandSmallX1C..2C` valid for both signs of `p`, the Kummer connection
   derivation (`CC26_4.tex:1021-1046`), the cancellation sum `S = 0` (`CC26_4.tex:1083-1101`),
   exact match with `cubicR0Prime, cubicR1Prime, cubicR2Prime` (`eq:B_disc_r123`) when `p < 0`,
   exact match with `cubicRho0..2` when `p > 0`, and cubic root equations.
2. Domain `|27 q^2| > |4 p^3|`: Birkeland's series `birkelandLargeX ℓ` (`eq:Broots_case2`), exact
   cubic root equations for all `|4 p^3| < 27 q^2`, Pfaff transformations to `birkelandXs`,
   `birkelandXd`, and `birkelandDiscRho1..3` (`eq:B_disc_rho123`), equivalence with
   `cubicRho0Prime..2Prime`, conjugate symmetry, convergence criteria, and the domain-separation
   witness `(p, q) = (-1, 1/2)` (`CC26_4.tex:1215-1216`).
-/

public section

namespace Papers.arxiv_2606_23750

noncomputable section

/-! ### Part 1: Birkeland's Series on `|27 q^2| < |4 p^3|` -/

/-- Birkeland's root `x₁` (`eq:Bx1`, `CC26_4.tex:1008-1009`) on `|27 q^2| < |4 p^3|`, `p < 0`. -/
def birkelandSmallX1 (p q : ℝ) : ℝ :=
  let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
  q / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z -
    Real.sqrt (-p) * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) z

/-- Defining formula for `birkelandSmallX1`. -/
theorem birkelandSmallX1_def (p q : ℝ) :
    birkelandSmallX1 p q =
      let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
      q / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z -
        Real.sqrt (-p) * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) z := by
  unfold birkelandSmallX1
  rfl

/-- Birkeland's root `x₂` (`eq:Bx2`, `CC26_4.tex:1012-1013`) on `|27 q^2| < |4 p^3|`, `p < 0`. -/
def birkelandSmallX2 (p q : ℝ) : ℝ :=
  let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
  q / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z +
    Real.sqrt (-p) * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) z

/-- Defining formula for `birkelandSmallX2`. -/
theorem birkelandSmallX2_def (p q : ℝ) :
    birkelandSmallX2 p q =
      let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
      q / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z +
        Real.sqrt (-p) * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) z := by
  unfold birkelandSmallX2
  rfl

/-- Birkeland's root `x₃` (`eq:Birk_x3`, `CC26_4.tex:1016`) on `|27 q^2| < |4 p^3|`. -/
def birkelandSmallX3 (p q : ℝ) : ℝ :=
  -(q / p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) (-27 * q ^ 2 / (4 * p ^ 3))

/-- Defining formula for `birkelandSmallX3`. -/
theorem birkelandSmallX3_def (p q : ℝ) :
    birkelandSmallX3 p q =
      -(q / p) *
        ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) (-27 * q ^ 2 / (4 * p ^ 3)) := by
  unfold birkelandSmallX3
  rfl

/-- Complexified Birkeland root `x₁` valid for both `p < 0` and `p > 0`. -/
def birkelandSmallX1C (p q : ℝ) : ℂ :=
  let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
  ((q / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z : ℝ) : ℂ) -
    ((-p : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
      ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) z : ℝ) : ℂ)

/-- Defining formula for `birkelandSmallX1C`. -/
theorem birkelandSmallX1C_def (p q : ℝ) :
    birkelandSmallX1C p q =
      let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
      ((q / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z : ℝ) : ℂ) -
        ((-p : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
          ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) z : ℝ) : ℂ) := by
  unfold birkelandSmallX1C
  rfl

/-- Complexified Birkeland root `x₂` valid for both `p < 0` and `p > 0`. -/
def birkelandSmallX2C (p q : ℝ) : ℂ :=
  let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
  ((q / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z : ℝ) : ℂ) +
    ((-p : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
      ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) z : ℝ) : ℂ)

/-- Defining formula for `birkelandSmallX2C`. -/
theorem birkelandSmallX2C_def (p q : ℝ) :
    birkelandSmallX2C p q =
      let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
      ((q / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z : ℝ) : ℂ) +
        ((-p : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
          ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) z : ℝ) : ℂ) := by
  unfold birkelandSmallX2C
  rfl

/-- For `p < 0`, `birkelandSmallX1C` and `birkelandSmallX2C` coincide with the real roots
`birkelandSmallX1` and `birkelandSmallX2`. -/
theorem birkelandSmallC_eq_of_p_neg {p q : ℝ} (hp : p < 0) :
    birkelandSmallX1C p q = (birkelandSmallX1 p q : ℂ) ∧
      birkelandSmallX2C p q = (birkelandSmallX2 p q : ℂ) := by
  have hsqrt : ((-p : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt (-p) : ℂ) := by
    rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      ← Complex.ofReal_cpow (neg_pos.mpr hp).le, Real.sqrt_eq_rpow]
  rw [birkelandSmallX1C_def, birkelandSmallX2C_def, birkelandSmallX1_def, birkelandSmallX2_def]
  dsimp only
  rw [hsqrt]
  push_cast
  exact ⟨rfl, rfl⟩

/-- Zero-sum relation `x₁ + x₂ + x₃ = 0` (`CC26_4.tex:1123`). -/
theorem birkelandSmall_sum_eq_zero (p q : ℝ) :
    birkelandSmallX1 p q + birkelandSmallX2 p q + birkelandSmallX3 p q = 0 := by
  rw [birkelandSmallX1_def, birkelandSmallX2_def, birkelandSmallX3_def]
  dsimp only
  ring

/-- Complexified zero-sum relation `x₁ + x₂ + x₃ = 0`. -/
theorem birkelandSmallC_sum_eq_zero (p q : ℝ) :
    birkelandSmallX1C p q + birkelandSmallX2C p q + (birkelandSmallX3 p q : ℂ) = 0 := by
  rw [birkelandSmallX1C_def, birkelandSmallX2C_def, birkelandSmallX3_def]
  dsimp only
  push_cast
  ring

private lemma birkeland_small_p_neg_params {p q : ℝ} (hp : p < 0) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    let D : ℝ := trinomialDiscriminant 3 p q
    let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
    let w : ℝ := -D / (4 * p ^ 3)
    0 < D ∧ z ∈ Set.Ioo (0 : ℝ) 1 ∧ w = 1 - z ∧ w ∈ Set.Ioo (0 : ℝ) 1 ∧
      4 * p ^ 3 < 0 ∧ |D| < |4 * p ^ 3| := by
  intro D z w
  have hp3_neg : 4 * p ^ 3 < 0 := by
    have : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp
    linarith
  have habs : 27 * q ^ 2 < -4 * p ^ 3 := by
    rw [abs_of_nonneg (by positivity), abs_of_neg hp3_neg] at hlt
    linarith
  have hD_pos : 0 < D := by
    have hDeq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
    linarith
  have hz_pos : 0 < z := div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hq]) hp3_neg
  have hz_lt : z < 1 := by
    rw [show z = (27 * q ^ 2) / (-4 * p ^ 3) by ring, div_lt_one (by linarith)]
    exact habs
  have hw_eq : w = 1 - z := by
    have h1 := one_add_discriminant_three_div_p_cube hp.ne (q := q)
    change 1 + D / (4 * p ^ 3) = -27 * q ^ 2 / (4 * p ^ 3) at h1
    dsimp only [w, z]
    linear_combination -h1
  have hw_mem : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hD_lt : |D| < |4 * p ^ 3| := by
    rw [abs_of_pos hD_pos, abs_of_neg hp3_neg]
    have hDeq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
    have hq2 : 0 < 27 * q ^ 2 := by positivity
    linarith
  exact ⟨hD_pos, ⟨hz_pos, hz_lt⟩, hw_eq, hw_mem, hp3_neg, hD_lt⟩

private lemma half_ne_int (k : ℤ) : (1 / 2 : ℝ) ≠ (k : ℝ) := by
  intro h
  have h1 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
  have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
  omega

/-- Kummer connection identity for `₂F₁(1/3, 2/3; 3/2; -27 q^2 / (4 p^3))`
(`CC26_4.tex:1021-1030,1056-1057`). -/
theorem birkeland_kummer_two_thirds_three_halves {p q : ℝ} (hp : p < 0) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    let D : ℝ := trinomialDiscriminant 3 p q
    let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
    let w : ℝ := -D / (4 * p ^ 3)
    ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z =
      (3 / 2 : ℝ) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w -
        (Real.sqrt 3 / 2) * Real.sqrt w *
          ordinaryHypergeometric (5 / 6 : ℝ) (7 / 6) (3 / 2) w := by
  intro D z w
  obtain ⟨_, hz_mem, hw_eq, _, _, _⟩ := birkeland_small_p_neg_params hp hq hlt
  have hconn := real_kummer_connection_one_sub (a := 1 / 3) (b := 2 / 3) (c := 3 / 2)
    (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun k hk ↦ half_ne_int k (by linarith))
    hz_mem
  norm_num at hconn
  rw [gamma_ratio_birk_one_first,
    show Real.Gamma (-(1 / 2 : ℝ)) = Real.Gamma (-1 / 2) by ring_nf,
    show Real.Gamma (3 / 2) * Real.Gamma (-1 / 2) / (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) =
        Real.Gamma (3 / 2) * Real.Gamma (-(1 / 2)) / (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by
      ring_nf,
    gamma_ratio_birk_one_second, show -(27 * q ^ 2) / (4 * p ^ 3) = z by dsimp [z]; ring,
    ← hw_eq, ← Real.sqrt_eq_rpow] at hconn
  rw [hconn, ordinaryHypergeometric_symm (5 / 6 : ℝ) (7 / 6) (3 / 2)]
  ring

/-- Kummer connection identity for `₂F₁(-1/6, 1/6; 1/2; -27 q^2 / (4 p^3))`
(`CC26_4.tex:1059-1060`). -/
theorem birkeland_kummer_neg_sixth_sixth_half {p q : ℝ} (hp : p < 0) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    let D : ℝ := trinomialDiscriminant 3 p q
    let z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
    let w : ℝ := -D / (4 * p ^ 3)
    ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) z =
      (Real.sqrt 3 / 2) * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) w +
        (1 / 6 : ℝ) * Real.sqrt w *
          ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w := by
  intro D z w
  obtain ⟨_, hz_mem, hw_eq, _, _, _⟩ := birkeland_small_p_neg_params hp hq hlt
  have hconn := real_kummer_connection_one_sub (a := -1 / 6) (b := 1 / 6) (c := 1 / 2)
    (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun k hk ↦ half_ne_int k (by linarith))
    hz_mem
  norm_num at hconn
  rw [gamma_ratio_birk_two_first, gamma_ratio_birk_two_second,
    show -(27 * q ^ 2) / (4 * p ^ 3) = z by dsimp [z]; ring,
    ← hw_eq, ← Real.sqrt_eq_rpow] at hconn
  rw [show (-1 / 6 : ℝ) = -(1 / 6) by norm_num, hconn,
    ordinaryHypergeometric_symm (2 / 3 : ℝ) (1 / 3) (3 / 2)]
  ring

private lemma birkeland_sqrt_w_mul_one_sub_inv {p q : ℝ} (hp : p < 0) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    let D : ℝ := trinomialDiscriminant 3 p q
    let w : ℝ := -D / (4 * p ^ 3)
    Real.sqrt w * (1 - w) ^ (-(1 / 2 : ℝ)) = Real.sqrt D / (3 * Real.sqrt 3 * |q|) := by
  intro D w
  obtain ⟨hD_pos, _, hw_eq, hw_mem, hp3_neg, _⟩ := birkeland_small_p_neg_params hp hq hlt
  have h1mw_pos : 0 < 1 - w := by linarith [hw_mem.2]
  have hdiv : w / (1 - w) = D / (27 * q ^ 2) := by
    have h1mw_val : 1 - w = -27 * q ^ 2 / (4 * p ^ 3) := by
      dsimp only [w]
      rw [hw_eq]
      ring
    rw [h1mw_val]
    dsimp only [w]
    field_simp [hp.ne, hp3_neg.ne]
  rw [Real.rpow_neg h1mw_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
    ← Real.sqrt_mul hw_mem.1.le, ← div_eq_mul_inv, hdiv, Real.sqrt_div hD_pos.le,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs,
    show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Kummer-transformed formula for `x₃` (`eq:Kummer_x3p`, `CC26_4.tex:1043-1044`) in general
`q / |q|` form, plus exact specialization for `q > 0` (`eq:Kummer_x3p`) and identification with
`cubicR1Prime` (`q > 0`) / `cubicR2Prime` (`q < 0`). -/
theorem birkelandSmallX3_eq_kummer {p q : ℝ} (hp : p < 0) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    let D : ℝ := trinomialDiscriminant 3 p q
    let w : ℝ := -D / (4 * p ^ 3)
    birkelandSmallX3 p q =
      -(3 * q) / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w +
        (q / |q|) * (Real.sqrt D / (6 * p)) *
          ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w := by
  intro D w
  obtain ⟨_, _, _, hw_mem, _, _⟩ := birkeland_small_p_neg_params hp hq hlt
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by linarith [hw_mem.1], hw_mem.2⟩
  have heul := real_kummer_euler (5 / 6 : ℝ) (7 / 6) (c := (3 / 2 : ℝ))
    (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hw_abs
  rw [show (3 / 2 : ℝ) - 5 / 6 - 7 / 6 = -(1 / 2 : ℝ) by norm_num,
    show (3 / 2 : ℝ) - 5 / 6 = 2 / 3 by norm_num,
    show (3 / 2 : ℝ) - 7 / 6 = 1 / 3 by norm_num,
    ordinaryHypergeometric_symm (2 / 3 : ℝ) (1 / 3) (3 / 2)] at heul
  have hconn := birkeland_kummer_two_thirds_three_halves hp hq hlt
  dsimp only at hconn
  have hsw := birkeland_sqrt_w_mul_one_sub_inv hp hq hlt
  dsimp only at hsw
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hqa : |q| ≠ 0 := abs_ne_zero.mpr hq
  rw [birkelandSmallX3_def, show (-27 * q ^ 2 / (4 * p ^ 3) : ℝ) = (-27 * q ^ 2 / (4 * p ^ 3))
    from rfl, hconn, heul]
  calc
    -(q / p) * ((3 / 2 : ℝ) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w -
        Real.sqrt 3 / 2 * Real.sqrt w *
          ((1 - w) ^ (-(1 / 2 : ℝ)) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w))
      = -(3 * q) / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w +
          (q / p) * (Real.sqrt 3 / 2) * (Real.sqrt w * (1 - w) ^ (-(1 / 2 : ℝ))) *
            ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w := by ring
    _ = -(3 * q) / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w +
          (q / p) * (Real.sqrt 3 / 2) * (Real.sqrt D / (3 * Real.sqrt 3 * |q|)) *
            ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w := by rw [hsw]
    _ = -(3 * q) / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w +
          (q / |q|) * (Real.sqrt D / (6 * p)) *
            ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w := by
        field_simp [hp.ne, h3, hqa]
        ring

private lemma birkelandSmallX3_eq_kummer_complex {p q : ℝ} (hp : p < 0) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    (birkelandSmallX3 p q : ℂ) =
      -(cubicR0Prime p q : ℂ) / 2 + ((q / |q| : ℝ) : ℂ) * cubicFs p q := by
  obtain ⟨hD_pos, _, _, _, _, _⟩ := birkeland_small_p_neg_params hp hq hlt
  have hk := birkelandSmallX3_eq_kummer hp hq hlt
  dsimp only at hk
  have hD_cpow : ((trinomialDiscriminant 3 p q : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
      (Real.sqrt (trinomialDiscriminant 3 p q) : ℂ) := by
    rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      ← Complex.ofReal_cpow hD_pos.le, Real.sqrt_eq_rpow]
  have hF1 : ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2)
      (-(((trinomialDiscriminant 3 p q : ℝ) : ℂ) / (4 * (p : ℂ) ^ 3))) =
      ((ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2)
        (-trinomialDiscriminant 3 p q / (4 * p ^ 3)) : ℝ) : ℂ) := by
    have harg : -(((trinomialDiscriminant 3 p q : ℝ) : ℂ) / (4 * (p : ℂ) ^ 3)) =
        ((-trinomialDiscriminant 3 p q / (4 * p ^ 3) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, ← Complex.ordinaryHypergeometric_ofReal]
    push_cast
    rfl
  rw [hk, cubicR0Prime_def, cubicFs_def, hD_cpow, hF1]
  push_cast
  ring

/-- For `q > 0` (`p < 0`, `|27 q^2| < |4 p^3|`), `x₃` matches `eq:Kummer_x3p`
(`CC26_4.tex:1043-1044`) and equals `cubicR1Prime p q`. -/
theorem birkelandSmallX3_eq_cubicR1Prime_of_q_pos {p q : ℝ} (hp : p < 0) (hq : 0 < q)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    (birkelandSmallX3 p q : ℂ) = cubicR1Prime p q := by
  rw [birkelandSmallX3_eq_kummer_complex hp hq.ne' hlt, abs_of_pos hq, div_self hq.ne',
    cubicR1Prime_def]
  simp

/-- For `q < 0` (`p < 0`, `|27 q^2| < |4 p^3|`), `x₃` equals `cubicR2Prime p q`. -/
theorem birkelandSmallX3_eq_cubicR2Prime_of_q_neg {p q : ℝ} (hp : p < 0) (hq : q < 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    (birkelandSmallX3 p q : ℂ) = cubicR2Prime p q := by
  rw [birkelandSmallX3_eq_kummer_complex hp hq.ne hlt, abs_of_neg hq, div_neg_self hq.ne,
    cubicR2Prime_def]
  simp
  ring

/-- Cancellation quantity `S` in `CC26_4.tex:1083-1101` (`q > 0` branch uses `+`; `q < 0` uses
`-` on the second term). -/
def birkelandCancelSum (p q : ℝ) : ℝ :=
  let w : ℝ := -trinomialDiscriminant 3 p q / (4 * p ^ 3)
  (Real.sqrt 3 / 4) * (q / p) * ordinaryHypergeometric (5 / 6 : ℝ) (7 / 6) (3 / 2) w +
    (Real.sqrt (-p) / 6) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w

/-- Partner cancellation quantity for `q < 0` in `x₂` (`CC26_4.tex:1121`). -/
def birkelandCancelDiff (p q : ℝ) : ℝ :=
  let w : ℝ := -trinomialDiscriminant 3 p q / (4 * p ^ 3)
  (Real.sqrt 3 / 4) * (q / p) * ordinaryHypergeometric (5 / 6 : ℝ) (7 / 6) (3 / 2) w -
    (Real.sqrt (-p) / 6) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w

private lemma birkeland_sqrt_neg_p_mul_one_sub {p q : ℝ} (hp : p < 0) :
    let w : ℝ := -trinomialDiscriminant 3 p q / (4 * p ^ 3)
    Real.sqrt (-p) / 6 * Real.sqrt (1 - w) = (Real.sqrt 3 / 4) * (|q| / |p|) := by
  intro w
  have h1mw : 1 - w = (-27 * q ^ 2) / (4 * p ^ 3) := by
    have h1 := one_add_discriminant_three_div_p_cube hp.ne (q := q)
    change 1 + trinomialDiscriminant 3 p q / (4 * p ^ 3) = -27 * q ^ 2 / (4 * p ^ 3) at h1
    dsimp only [w]
    linear_combination h1
  have hdiv : (-27 * q ^ 2) / (4 * p ^ 3) = (27 * q ^ 2) / (4 * (-p) ^ 3) := by ring
  have hnp : 0 < -p := neg_pos.mpr hp
  have hp3_pos : 0 < 4 * (-p) ^ 3 := by positivity
  rw [h1mw, hdiv, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq_eq_abs, show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num),
    show 4 * (-p) ^ 3 = (2 * (-p)) ^ 2 * (-p) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), abs_of_neg hp]
  have hsn : Real.sqrt (-p) ≠ 0 := Real.sqrt_ne_zero'.mpr hnp
  field_simp [hsn]
  ring

private lemma birkeland_cancel_term_eq {p q : ℝ} (hp : p < 0) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    let w : ℝ := -trinomialDiscriminant 3 p q / (4 * p ^ 3)
    (Real.sqrt (-p) / 6) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w =
      (Real.sqrt 3 / 4) * (|q| / (-p)) *
        ordinaryHypergeometric (5 / 6 : ℝ) (7 / 6) (3 / 2) w := by
  intro w
  obtain ⟨_, _, _, hw_mem, _, _⟩ := birkeland_small_p_neg_params hp hq hlt
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by linarith [hw_mem.1], hw_mem.2⟩
  have heul := real_kummer_euler (1 / 3 : ℝ) (2 / 3) (c := (3 / 2 : ℝ))
    (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hw_abs
  rw [show (3 / 2 : ℝ) - 1 / 3 - 2 / 3 = 1 / 2 by norm_num,
    show (3 / 2 : ℝ) - 1 / 3 = 7 / 6 by norm_num,
    show (3 / 2 : ℝ) - 2 / 3 = 5 / 6 by norm_num,
    ← Real.sqrt_eq_rpow,
    ordinaryHypergeometric_symm (7 / 6 : ℝ) (5 / 6) (3 / 2)] at heul
  have hs := birkeland_sqrt_neg_p_mul_one_sub (q := q) hp
  dsimp only at hs
  rw [abs_of_neg hp] at hs
  rw [heul]
  calc
    Real.sqrt (-p) / 6 * (Real.sqrt (1 - w) * ordinaryHypergeometric (5 / 6 : ℝ) (7 / 6) (3 / 2) w)
      = (Real.sqrt (-p) / 6 * Real.sqrt (1 - w)) *
          ordinaryHypergeometric (5 / 6 : ℝ) (7 / 6) (3 / 2) w := by ring
    _ = (Real.sqrt 3 / 4) * (|q| / (-p)) *
          ordinaryHypergeometric (5 / 6 : ℝ) (7 / 6) (3 / 2) w := by rw [hs]

/-- Cancellation identity `S = 0` (`CC26_4.tex:1087-1099`) for `p < 0`, `q > 0`, and its dual
for `q < 0` (`CC26_4.tex:1121`). -/
theorem birkelandCancelSum_eq_zero {p q : ℝ} (hp : p < 0) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    (0 < q → birkelandCancelSum p q = 0) ∧ (q < 0 → birkelandCancelDiff p q = 0) := by
  have ht := birkeland_cancel_term_eq hp hq hlt
  dsimp only at ht
  constructor
  · intro hqp
    rw [birkelandCancelSum, ht, abs_of_pos hqp]
    ring
  · intro hqn
    rw [birkelandCancelDiff, ht, abs_of_neg hqn]
    ring

/-- On `p < 0`, `q ≠ 0`, `|27 q^2| < |4 p^3|`, Birkeland's three series `(x₁, x₂, x₃)` coincide
with `(cubicR0Prime, cubicR1Prime, cubicR2Prime)` (`CC26_4.tex:1118-1138`). -/
theorem birkelandSmall_eq_cubicRPrime_of_p_neg {p q : ℝ} (hp : p < 0) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    (0 < q →
      birkelandSmallX1 p q = cubicR0Prime p q ∧
        (birkelandSmallX3 p q : ℂ) = cubicR1Prime p q ∧
        (birkelandSmallX2 p q : ℂ) = cubicR2Prime p q) ∧
    (q < 0 →
      birkelandSmallX2 p q = cubicR0Prime p q ∧
        (birkelandSmallX3 p q : ℂ) = cubicR2Prime p q ∧
        (birkelandSmallX1 p q : ℂ) = cubicR1Prime p q) := by
  obtain ⟨_, _, _, hw_mem, _, _⟩ := birkeland_small_p_neg_params hp hq hlt
  set w : ℝ := -trinomialDiscriminant 3 p q / (4 * p ^ 3)
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by linarith [hw_mem.1], hw_mem.2⟩
  have h12 := birkeland_kummer_two_thirds_three_halves hp hq hlt
  have h34 := birkeland_kummer_neg_sixth_sixth_half hp hq hlt
  dsimp only at h12 h34
  have heul := real_kummer_euler (-1 / 6 : ℝ) (1 / 6) (c := (1 / 2 : ℝ))
    (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hw_abs
  rw [show (1 / 2 : ℝ) - (-1 / 6) - 1 / 6 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) - (-1 / 6) = 2 / 3 by norm_num,
    show (1 / 2 : ℝ) - 1 / 6 = 1 / 3 by norm_num,
    ← Real.sqrt_eq_rpow,
    ordinaryHypergeometric_symm (2 / 3 : ℝ) (1 / 3) (1 / 2)] at heul
  have hs := birkeland_sqrt_neg_p_mul_one_sub (q := q) hp
  dsimp only at hs
  have hterm : Real.sqrt (-p) * (Real.sqrt 3 / 2 *
      ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) w) =
      -(9 * |q| / (4 * p)) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w := by
    rw [heul]
    calc
      Real.sqrt (-p) * (Real.sqrt 3 / 2 * (Real.sqrt (1 - w) *
          ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w))
        = 3 * Real.sqrt 3 * (Real.sqrt (-p) / 6 * Real.sqrt (1 - w)) *
            ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w := by ring
      _ = 3 * Real.sqrt 3 * (Real.sqrt 3 / 4 * (|q| / |p|)) *
            ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w := by rw [hs]
      _ = 3 * (Real.sqrt 3 ^ 2) / 4 * (|q| / -p) *
            ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w := by
          rw [abs_of_neg hp]; ring
      _ = -(9 * |q| / (4 * p)) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w := by
          rw [Real.sq_sqrt (by norm_num)]; ring
  have hcan := birkelandCancelSum_eq_zero hp hq hlt
  have hx1_rew : birkelandSmallX1 p q =
      (3 * q / (4 * p)) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w -
        Real.sqrt (-p) * (Real.sqrt 3 / 2 *
          ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) w) -
        Real.sqrt w * birkelandCancelSum p q := by
    rw [birkelandSmallX1_def, birkelandCancelSum]
    dsimp only
    rw [h12, h34]
    ring
  have hx2_rew : birkelandSmallX2 p q =
      (3 * q / (4 * p)) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w +
        Real.sqrt (-p) * (Real.sqrt 3 / 2 *
          ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) w) -
        Real.sqrt w * birkelandCancelDiff p q := by
    rw [birkelandSmallX2_def, birkelandCancelDiff]
    dsimp only
    rw [h12, h34]
    ring
  constructor
  · intro hqp
    have hx1 : birkelandSmallX1 p q = cubicR0Prime p q := by
      rw [hx1_rew, hterm, hcan.1 hqp, mul_zero, sub_zero, abs_of_pos hqp, cubicR0Prime_def]
      ring
    have hx3 := birkelandSmallX3_eq_cubicR1Prime_of_q_pos hp hqp hlt
    have hx2 : (birkelandSmallX2 p q : ℂ) = cubicR2Prime p q := by
      have hsum : (birkelandSmallX1 p q : ℂ) + (birkelandSmallX2 p q : ℂ) +
          (birkelandSmallX3 p q : ℂ) = 0 := by exact_mod_cast birkelandSmall_sum_eq_zero p q
      rw [hx1, hx3, cubicR1Prime_def] at hsum
      rw [cubicR2Prime_def]
      linear_combination hsum
    exact ⟨hx1, hx3, hx2⟩
  · intro hqn
    have hx2 : birkelandSmallX2 p q = cubicR0Prime p q := by
      rw [hx2_rew, hterm, hcan.2 hqn, mul_zero, sub_zero, abs_of_neg hqn, cubicR0Prime_def]
      ring
    have hx3 := birkelandSmallX3_eq_cubicR2Prime_of_q_neg hp hqn hlt
    have hx1 : (birkelandSmallX1 p q : ℂ) = cubicR1Prime p q := by
      have hsum : (birkelandSmallX1 p q : ℂ) + (birkelandSmallX2 p q : ℂ) +
          (birkelandSmallX3 p q : ℂ) = 0 := by exact_mod_cast birkelandSmall_sum_eq_zero p q
      rw [hx2, hx3, cubicR2Prime_def] at hsum
      rw [cubicR1Prime_def]
      linear_combination hsum
    exact ⟨hx2, hx3, hx1⟩

/-- For `p < 0`, `q ≠ 0`, `|27 q^2| < |4 p^3|`, Birkeland's `x₁, x₂, x₃` are real solutions of
`x^3 + p x + q = 0`. -/
theorem birkelandSmall_eval_eq_zero_of_p_neg {p q : ℝ} (hp : p < 0) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    (trinomialPoly 3 p q).eval (birkelandSmallX1 p q) = 0 ∧
      (trinomialPoly 3 p q).eval (birkelandSmallX2 p q) = 0 ∧
      (trinomialPoly 3 p q).eval (birkelandSmallX3 p q) = 0 := by
  obtain ⟨_, _, _, _, _, hD_lt⟩ := birkeland_small_p_neg_params hp hq hlt
  have h0 := cubicR0Prime_eval_eq_zero hD_lt
  have h1 := cubicR1Prime_eval_eq_zero hq hD_lt
  have h2 := cubicR2Prime_eval_eq_zero hq hD_lt
  have heq := birkelandSmall_eq_cubicRPrime_of_p_neg hp hq hlt
  have ofC : ∀ {r : ℝ} {z : ℂ}, (r : ℂ) = z →
      (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval z = 0 →
      (trinomialPoly 3 p q).eval r = 0 := fun {r z} hrz hz ↦ by
    apply Complex.ofReal_injective
    simpa [trinomialPoly_eval, hrz] using hz
  rcases lt_or_gt_of_ne hq with hqn | hqp
  · obtain ⟨hx2, hx3, hx1⟩ := heq.2 hqn
    exact ⟨ofC hx1 h1, hx2 ▸ h0, ofC hx3 h2⟩
  · obtain ⟨hx1, hx3, hx2⟩ := heq.1 hqp
    exact ⟨hx1 ▸ h0, ofC hx2 h2, ofC hx3 h1⟩

/-- For `p > 0`, `q ≠ 0`, `|27 q^2| < |4 p^3|`, Birkeland's `x₃` equals `cubicRho0`, while
`x₁, x₂` equal `cubicRho2, cubicRho1`, solving `x^3 + p x + q = 0`. -/
theorem birkelandSmall_eq_cubicRho_of_p_pos {p q : ℝ} (hp : 0 < p) (hq : q ≠ 0)
    (hlt : |27 * q ^ 2| < |4 * p ^ 3|) :
    birkelandSmallX3 p q = cubicRho0 p q ∧
      birkelandSmallX1C p q = cubicRho2 p q ∧
      birkelandSmallX2C p q = cubicRho1 p q ∧
      (trinomialPoly 3 p q).eval (birkelandSmallX3 p q) = 0 ∧
      (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (birkelandSmallX1C p q) = 0 ∧
      (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (birkelandSmallX2C p q) = 0 := by
  have hp3_pos : 0 < 4 * p ^ 3 := by positivity
  have habs : 27 * q ^ 2 < 4 * p ^ 3 := by
    rwa [abs_of_nonneg (by positivity), abs_of_pos hp3_pos] at hlt
  set D : ℝ := trinomialDiscriminant 3 p q
  set z : ℝ := -27 * q ^ 2 / (4 * p ^ 3)
  have hD_neg : D < 0 := by
    have hDeq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
    have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
    linarith
  have hDm : 0 < -D := neg_pos.mpr hD_neg
  have hz1 : -1 < z := by
    rw [show z = -(27 * q ^ 2 / (4 * p ^ 3)) by ring, neg_lt_neg_iff, div_lt_one hp3_pos]
    exact habs
  have hz2 : z < 1 / 2 := by
    have : z < 0 := div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hq]) hp3_pos
    linarith
  have h1mz : 1 - z = -D / (4 * p ^ 3) := by
    have h1 := one_add_discriminant_three_div_p_cube hp.ne' (q := q)
    change 1 + D / (4 * p ^ 3) = -27 * q ^ 2 / (4 * p ^ 3) at h1
    dsimp only [z]
    linear_combination h1
  have hz_div : z / (z - 1) = -27 * q ^ 2 / D := by
    have hz1' : z - 1 = D / (4 * p ^ 3) := by
      dsimp only [z] at h1mz ⊢
      linear_combination -h1mz
    rw [hz1']
    dsimp only [z]
    field_simp [hp3_pos.ne', hD_neg.ne]
  have hc32 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc12 : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpf1 := real_kummer_pfaff_left (1 / 3 : ℝ) (2 / 3) hc32 hz1 hz2
  rw [show (3 / 2 : ℝ) - 2 / 3 = 5 / 6 by norm_num, h1mz, hz_div] at hpf1
  have hpf2 := real_kummer_pfaff_left (-1 / 6 : ℝ) (1 / 6) hc12 hz1 hz2
  rw [show (1 / 2 : ℝ) - 1 / 6 = 1 / 3 by norm_num,
    show -(-1 / 6 : ℝ) = 1 / 6 by norm_num, h1mz, hz_div] at hpf2
  have h1mz_rpow : (-D / (4 * p ^ 3)) ^ (-(1 / 3 : ℝ)) =
      p * (-4 / D) ^ ((1 : ℝ) / 3) := by
    have hm4D : 0 < -4 / D := by rw [show (-4 / D : ℝ) = 4 / (-D) by ring]; positivity
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      show (-D / (4 * p ^ 3) : ℝ)⁻¹ = (4 * p ^ 3) / (-D) by field_simp [hDm.ne', hp3_pos.ne'],
      show 4 * p ^ 3 / (-D) = p ^ 3 * (-4 / D) by ring,
      Real.mul_rpow (by positivity) hm4D.le, ← Real.rpow_natCast p 3, ← Real.rpow_mul hp.le]
    norm_num
  have hx3 : birkelandSmallX3 p q = cubicRho0 p q := by
    rw [birkelandSmallX3_def, show (-27 * q ^ 2 / (4 * p ^ 3) : ℝ) = z from rfl, hpf1,
      h1mz_rpow, cubicRho0_def]
    field_simp [hp.ne']
    ring
  have him_eq : Real.sqrt p * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) z =
      (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) * Real.sqrt 3 *
        ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) (-27 * q ^ 2 / D) := by
    rw [hpf2]
    have hcoeff : Real.sqrt p * (-D / (4 * p ^ 3)) ^ ((1 : ℝ) / 6) =
        (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) * Real.sqrt 3 := by
      have h6_pos : 0 ≤ Real.sqrt p * (-D / (4 * p ^ 3)) ^ ((1 : ℝ) / 6) := by positivity
      have hr6_pos : 0 ≤ (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) * Real.sqrt 3 := by
        positivity
      have hL6 : (Real.sqrt p * (-D / (4 * p ^ 3)) ^ ((1 : ℝ) / 6)) ^ 6 = -D / 4 := by
        rw [mul_pow, show Real.sqrt p ^ 6 = (Real.sqrt p ^ 2) ^ 3 by ring,
          Real.sq_sqrt hp.le, ← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
        norm_num
        field_simp [hp.ne']
      have hR6 : ((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) * Real.sqrt 3) ^ 6 =
          -D / 4 := by
        have h3_cube : ((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3)) ^ 3 =
            Real.sqrt (-D) / (2 * Real.sqrt 27) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [mul_pow, show ((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3)) ^ 6 =
            (((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 by ring,
          h3_cube, div_pow, Real.sq_sqrt hDm.le, mul_pow, Real.sq_sqrt (by norm_num),
          show Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]
        norm_num
        ring
      have heq6 := hL6.trans hR6.symm
      have hr := congrArg (fun t : ℝ ↦ t ^ ((1 : ℝ) / 6)) heq6
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul h6_pos,
        ← Real.rpow_natCast _ 6, ← Real.rpow_mul hr6_pos] at hr
      simpa using hr
    rw [← mul_assoc, hcoeff]
  have hre_eq : q / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z =
      (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
        (q / 3 * Real.sqrt (-27 / D) *
          ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (-27 * q ^ 2 / D)) := by
    have h1 : q / (2 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) z =
        -birkelandSmallX3 p q / 2 := by
      rw [birkelandSmallX3_def]
      ring
    rw [h1, hx3, cubicRho0_def]
    have hpref : (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
        (Real.sqrt (-27 / D) / 3) = (-4 / D) ^ ((1 : ℝ) / 3) / 2 := by
      have hposL : 0 ≤ (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
          (Real.sqrt (-27 / D) / 3) := by positivity
      have hm4D_nn : 0 ≤ -4 / D := by rw [show (-4 / D : ℝ) = 4 / (-D) by ring]; positivity
      have hposR : 0 ≤ (-4 / D) ^ ((1 : ℝ) / 3) / 2 := by positivity
      have h3L : ((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
          (Real.sqrt (-27 / D) / 3)) ^ 3 = -4 / D / 8 := by
        rw [mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [show -27 / D = 27 / (-D) by ring, Real.sqrt_div (by norm_num), div_pow, div_pow,
          show Real.sqrt 27 ^ 3 = 27 * Real.sqrt 27 by rw [pow_succ, Real.sq_sqrt (by norm_num)],
          show Real.sqrt (-D) ^ 3 = (-D) * Real.sqrt (-D) by rw [pow_succ, Real.sq_sqrt hDm.le]]
        have hs27 : Real.sqrt 27 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        have hsD : Real.sqrt (-D) ≠ 0 := Real.sqrt_ne_zero'.mpr hDm
        field_simp [hs27, hsD, hDm.ne']
        ring
      have h3R : ((-4 / D) ^ ((1 : ℝ) / 3) / 2) ^ 3 = -4 / D / 8 := by
        rw [div_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hm4D_nn]
        norm_num
      have hr := congrArg (fun t : ℝ ↦ t ^ ((1 : ℝ) / 3)) (h3L.trans h3R.symm)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hposL,
        ← Real.rpow_natCast _ 3, ← Real.rpow_mul hposR] at hr
      simpa using hr
    calc
      -(-q * (-4 / D) ^ ((1 : ℝ) / 3) *
          ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (-27 * q ^ 2 / D)) / 2
        = q * ((-4 / D) ^ ((1 : ℝ) / 3) / 2) *
            ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (-27 * q ^ 2 / D) := by ring
      _ = q * ((Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
            (Real.sqrt (-27 / D) / 3)) *
            ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (-27 * q ^ 2 / D) := by
          rw [hpref]
      _ = (Real.sqrt (-D) / (2 * Real.sqrt 27)) ^ ((1 : ℝ) / 3) *
            (q / 3 * Real.sqrt (-27 / D) *
              ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (-27 * q ^ 2 / D)) := by ring
  have hcpow : ((-p : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = Complex.I * (Real.sqrt p : ℂ) := by
    simpa [neg_neg] using ofReal_neg_cpow_half hp
  have hx1C : birkelandSmallX1C p q = cubicRho2 p q := by
    rw [birkelandSmallX1C_def, cubicRho2_def]
    dsimp only
    rw [show (-27 * q ^ 2 / (4 * p ^ 3) : ℝ) = z from rfl, hre_eq, hcpow, mul_assoc Complex.I,
      ← Complex.ofReal_mul, him_eq]
    push_cast
    ring
  have hx2C : birkelandSmallX2C p q = cubicRho1 p q := by
    rw [birkelandSmallX2C_def, cubicRho1_def]
    dsimp only
    rw [show (-27 * q ^ 2 / (4 * p ^ 3) : ℝ) = z from rfl, hre_eq, hcpow, mul_assoc Complex.I,
      ← Complex.ofReal_mul, him_eq]
    push_cast
    ring
  have hq_lt : 27 * q ^ 2 < |D| := by
    rw [abs_of_neg hD_neg]
    have hDeq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
    linarith
  exact ⟨hx3, hx1C, hx2C,
    hx3 ▸ cubicRho0_eval_eq_zero hD_neg hq_lt,
    hx1C ▸ cubicRho2_eval_eq_zero hD_neg hq_lt,
    hx2C ▸ cubicRho1_eval_eq_zero hD_neg hq_lt⟩

/-! ### Part 2: Birkeland's Series on `|27 q^2| > |4 p^3|` -/

/-- Birkeland's large-`q` series `x_ℓ` (`eq:Broots_case2`, `CC26_4.tex:1148-1150`) for `ℓ : ℕ`. -/
def birkelandLargeX (ℓ : ℕ) (p q : ℝ) : ℂ :=
  let sgn : ℝ := q / |q|
  let w : ℝ := -4 * p ^ 3 / (27 * q ^ 2);
  -((sgn : ℝ) : ℂ) *
    (omega3 ^ ℓ * ((|q| ^ ((1 : ℝ) / 3) : ℝ) : ℂ) *
        ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w : ℝ) : ℂ) -
      omega3 ^ (2 * ℓ) * ((p / (3 * |q| ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) *
        ((ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w : ℝ) : ℂ))

/-- Defining formula for `birkelandLargeX`. -/
theorem birkelandLargeX_def (ℓ : ℕ) (p q : ℝ) :
    birkelandLargeX ℓ p q =
      let sgn : ℝ := q / |q|
      let w : ℝ := -4 * p ^ 3 / (27 * q ^ 2);
      -((sgn : ℝ) : ℂ) *
        (omega3 ^ ℓ * ((|q| ^ ((1 : ℝ) / 3) : ℝ) : ℂ) *
            ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w : ℝ) : ℂ) -
          omega3 ^ (2 * ℓ) * ((p / (3 * |q| ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) *
            ((ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w : ℝ) : ℂ)) := by
  unfold birkelandLargeX
  rfl

private lemma birkeland_large_uv_eq {p q : ℝ} (hq : q ≠ 0) (hlt : |4 * p ^ 3| < 27 * q ^ 2) :
    let sgn : ℝ := q / |q|
    let w : ℝ := -4 * p ^ 3 / (27 * q ^ 2)
    let u₀ : ℝ := -sgn * |q| ^ ((1 : ℝ) / 3) * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w
    let v₀ : ℝ := sgn * (p / (3 * |q| ^ ((1 : ℝ) / 3))) *
      ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w
    u₀ ^ 3 + v₀ ^ 3 = -q ∧ u₀ * v₀ = -p / 3 ∧
      ∀ ℓ : ℕ, birkelandLargeX ℓ p q = omega3 ^ ℓ * (u₀ : ℂ) + omega3 ^ (2 * ℓ) * (v₀ : ℂ) := by
  intro sgn w u₀ v₀
  have hq2_pos : 0 < 27 * q ^ 2 := by positivity
  have hw_abs : |w| < 1 := by
    rw [show w = -4 * p ^ 3 / (27 * q ^ 2) from rfl, abs_div,
      show |-4 * p ^ 3| = |4 * p ^ 3| by rw [show -4 * p ^ 3 = -(4 * p ^ 3) by ring, abs_neg],
      abs_of_pos hq2_pos, div_lt_one hq2_pos]
    exact hlt
  have hAB_prod := real_ordinaryHypergeometric_birkeland_prod_eq_one hw_abs
  have hAB_cube := real_ordinaryHypergeometric_birkeland_cube_sum_eq_one hw_abs
  set A : ℝ := ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w
  set B : ℝ := ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w
  have hsgn2 : sgn ^ 2 = 1 := by
    dsimp only [sgn]
    rw [div_pow, sq_abs]
    exact div_self (pow_ne_zero 2 hq)
  have hsgn3 : sgn ^ 3 = sgn := by
    calc
      sgn ^ 3 = sgn ^ 2 * sgn := by ring
      _ = sgn := by rw [hsgn2, one_mul]
  have hqa_nz : |q| ≠ 0 := abs_ne_zero.mpr hq
  have hq13_nz : |q| ^ ((1 : ℝ) / 3) ≠ 0 := by positivity
  have hq13_cube : (|q| ^ ((1 : ℝ) / 3)) ^ 3 = |q| := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (abs_nonneg q)]
    norm_num
  have hsum : u₀ ^ 3 + v₀ ^ 3 = -q := by
    have hsq_q : sgn * |q| = q := by
      dsimp only [sgn]
      field_simp [hqa_nz]
    have hpw : p ^ 3 / (27 * |q|) = -(|q| * (w / 4)) := by
      dsimp only [w]
      have hq2' : q ^ 2 = |q| * |q| := by rw [← sq, sq_abs]
      field_simp [hqa_nz]
      rw [hq2']
      ring
    calc
      u₀ ^ 3 + v₀ ^ 3
        = -(sgn ^ 3) * (|q| ^ ((1 : ℝ) / 3)) ^ 3 * A ^ 3 +
            sgn ^ 3 * (p ^ 3 / (27 * (|q| ^ ((1 : ℝ) / 3)) ^ 3)) * B ^ 3 := by
            dsimp only [u₀, v₀]
            ring
      _ = -(sgn * |q|) * (A ^ 3 + (w / 4) * B ^ 3) := by
            rw [hsgn3, hq13_cube, hpw]
            ring
      _ = -q := by rw [hsq_q, hAB_cube, mul_one]
  have hprod : u₀ * v₀ = -p / 3 := by
    dsimp only [u₀, v₀]
    calc
      (-sgn * |q| ^ ((1 : ℝ) / 3) * A) * (sgn * (p / (3 * |q| ^ ((1 : ℝ) / 3))) * B)
        = -(sgn ^ 2) * (|q| ^ ((1 : ℝ) / 3) / |q| ^ ((1 : ℝ) / 3)) * (p / 3) * (A * B) := by
            ring
      _ = -p / 3 := by
            rw [hsgn2, div_self hq13_nz, hAB_prod]
            ring
  refine ⟨hsum, hprod, fun ℓ ↦ ?_⟩
  rw [birkelandLargeX_def]
  dsimp only [u₀, v₀, sgn, w, A, B]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- Every `birkelandLargeX ℓ p q` (`ℓ : ℕ`) solves `x^3 + p x + q = 0` over `ℂ` on the entire
domain `|4 p^3| < 27 q^2` (`CC26_4.tex:1148-1150`). -/
theorem birkelandLargeX_eval_eq_zero {p q : ℝ} (hq : q ≠ 0) (hlt : |4 * p ^ 3| < 27 * q ^ 2)
    (ℓ : ℕ) : (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (birkelandLargeX ℓ p q) = 0 := by
  obtain ⟨hsum, hprod, hxl⟩ := birkeland_large_uv_eq hq hlt
  let sgn : ℝ := q / |q|
  let w : ℝ := -4 * p ^ 3 / (27 * q ^ 2)
  let u₀ : ℝ := -sgn * |q| ^ ((1 : ℝ) / 3) * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w
  let v₀ : ℝ := sgn * (p / (3 * |q| ^ ((1 : ℝ) / 3))) *
    ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w
  let uC : ℂ := (u₀ : ℂ)
  let vC : ℂ := (v₀ : ℂ)
  have hsumC' : uC ^ 3 + vC ^ 3 = -(q : ℂ) := by
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_neg] using hc
  have hprodC' : uC * vC = -(p : ℂ) / 3 := by
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hprod
    simpa only [uC, vC, u₀, v₀, sgn, w, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_ofNat] using hc
  rw [trinomialPoly_eval, hxl ℓ]
  have hw3 : (omega3 ^ ℓ) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, omega3_cube, one_pow]
  have hw23 : (omega3 ^ (2 * ℓ)) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm (2 * ℓ), pow_mul, omega3_cube, one_pow]
  have hprodw : omega3 ^ ℓ * omega3 ^ (2 * ℓ) = 1 := by
    rw [← pow_add, show ℓ + 2 * ℓ = 3 * ℓ by ring, pow_mul, omega3_cube, one_pow]
  calc
    (omega3 ^ ℓ * uC + omega3 ^ (2 * ℓ) * vC) ^ 3 +
        (p : ℂ) * (omega3 ^ ℓ * uC + omega3 ^ (2 * ℓ) * vC) + (q : ℂ)
      = (omega3 ^ ℓ) ^ 3 * uC ^ 3 + (omega3 ^ (2 * ℓ)) ^ 3 * vC ^ 3 +
          (3 * (omega3 ^ ℓ * omega3 ^ (2 * ℓ)) * (uC * vC) + (p : ℂ)) *
            (omega3 ^ ℓ * uC + omega3 ^ (2 * ℓ) * vC) + (q : ℂ) := by ring
    _ = (uC ^ 3 + vC ^ 3 + (q : ℂ)) +
          (3 * (uC * vC) + (p : ℂ)) * (omega3 ^ ℓ * uC + omega3 ^ (2 * ℓ) * vC) := by
          rw [hw3, hw23, hprodw]
          ring
    _ = 0 := by
          rw [hsumC', hprodC']
          ring

/-- In `eq:Broots_case2`, `x₃` (`ℓ = 3`) is real and `x₂` (`ℓ = 2`) is the complex conjugate of
`x₁` (`ℓ = 1`) (`CC26_4.tex:1185,1213`). -/
theorem birkelandLargeX_symmetry (p q : ℝ) :
    (birkelandLargeX 3 p q).im = 0 ∧
      birkelandLargeX 2 p q = star (birkelandLargeX 1 p q) := by
  have h3 : omega3 ^ 3 = 1 := omega3_cube
  have h6 : omega3 ^ (2 * 3) = 1 := by rw [show 2 * 3 = 3 * 2 by rfl, pow_mul, h3, one_pow]
  have hs1 : star (omega3 ^ 1) = omega3 ^ 2 := by simpa using star_omega3
  have hs2 : star (omega3 ^ (2 * 1)) = omega3 ^ (2 * 2) := by
    rw [mul_one, star_pow, star_omega3, show (omega3 ^ 2) ^ 2 = omega3 ^ (2 * 2) by ring]
  constructor
  · rw [birkelandLargeX_def]
    dsimp only
    rw [h3, h6, one_mul, one_mul]
    norm_cast
  · rw [birkelandLargeX_def 2, birkelandLargeX_def 1]
    dsimp only
    simp only [star_mul, star_neg, star_sub, Complex.star_def, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (omega3 ^ 1) = omega3 ^ 2 from hs1,
      show (starRingEnd ℂ) (omega3 ^ (2 * 1)) = omega3 ^ (2 * 2) from hs2]
    ring

/-- Auxiliary sum `x_s` (`CC26_4.tex:1189-1190`). -/
def birkelandXs (p q : ℝ) : ℝ :=
  let D : ℝ := trinomialDiscriminant 3 p q
  let w : ℝ := -4 * p ^ 3 / D;
  -(q / (Real.sqrt 3 * |q|)) *
    ((-D) ^ ((1 : ℝ) / 6) * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w +
      p / (-D) ^ ((1 : ℝ) / 6) * ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w)

/-- Auxiliary difference `x_d` (`CC26_4.tex:1192-1193`). -/
def birkelandXd (p q : ℝ) : ℝ :=
  let D : ℝ := trinomialDiscriminant 3 p q
  let w : ℝ := -4 * p ^ 3 / D;
  -(q / (Real.sqrt 3 * |q|)) *
    ((-D) ^ ((1 : ℝ) / 6) * ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w -
      p / (-D) ^ ((1 : ℝ) / 6) * ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w)

/-- Discriminant root `ρ₁` in Appendix B (`eq:B_disc_rho123`, `CC26_4.tex:1201`). -/
def birkelandDiscRho1 (p q : ℝ) : ℝ := birkelandXd p q

/-- Discriminant root `ρ₂` in Appendix B (`eq:B_disc_rho123`, `CC26_4.tex:1203`). -/
def birkelandDiscRho2 (p q : ℝ) : ℂ :=
  -(birkelandXd p q : ℂ) / 2 + Complex.I * (Real.sqrt 3 / 2 : ℝ) * (birkelandXs p q : ℂ)

/-- Discriminant root `ρ₃` in Appendix B (`eq:B_disc_rho123`, `CC26_4.tex:1205`). -/
def birkelandDiscRho3 (p q : ℝ) : ℂ :=
  -(birkelandXd p q : ℂ) / 2 - Complex.I * (Real.sqrt 3 / 2 : ℝ) * (birkelandXs p q : ℂ)

/-- Conjugate symmetry `ρ₃ = star ρ₂` (`CC26_4.tex:1211`). -/
theorem birkelandDiscRho3_eq_star (p q : ℝ) :
    birkelandDiscRho3 p q = star (birkelandDiscRho2 p q) := by
  rw [birkelandDiscRho2, birkelandDiscRho3]
  simp [Complex.conj_ofReal]
  ring

/-- Pfaff transformations (`CC26_4.tex:1156-1176`) and identification of `birkelandLargeX 3, 1, 2`
with `birkelandDiscRho1..3` (`eq:B_disc_rho123`) and `cubicRho0Prime..2Prime` on the overlap
`|4 p^3| < 27 q^2 ∧ |4 p^3| < |D|`. -/
theorem birkelandLarge_eq_discRho_of_overlap {p q : ℝ} (hq : q ≠ 0)
    (hlt1 : |4 * p ^ 3| < 27 * q ^ 2)
    (hlt2 : |4 * p ^ 3| < |trinomialDiscriminant 3 p q|) :
    let D : ℝ := trinomialDiscriminant 3 p q
    let x : ℝ := -4 * p ^ 3 / (27 * q ^ 2)
    let w : ℝ := -4 * p ^ 3 / D
    ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) x =
        (-D) ^ ((1 : ℝ) / 6) / (Real.sqrt 3 * |q| ^ ((1 : ℝ) / 3)) *
          ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w ∧
      ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) x =
        (Real.sqrt 3 * |q| ^ ((1 : ℝ) / 3)) / (-D) ^ ((1 : ℝ) / 6) *
          ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w ∧
      birkelandLargeX 3 p q = (birkelandDiscRho1 p q : ℂ) ∧
      birkelandLargeX 1 p q = birkelandDiscRho2 p q ∧
      birkelandLargeX 2 p q = birkelandDiscRho3 p q ∧
      birkelandDiscRho1 p q = cubicRho0Prime p q ∧
      (0 < q → birkelandDiscRho2 p q = cubicRho2Prime p q ∧
        birkelandDiscRho3 p q = cubicRho1Prime p q) ∧
      (q < 0 → birkelandDiscRho2 p q = cubicRho1Prime p q ∧
        birkelandDiscRho3 p q = cubicRho2Prime p q) := by
  intro D x w
  have hD : D < 0 := discriminant_three_neg_of_p_cube_lt_abs hlt2
  have hDm : 0 < -D := neg_pos.mpr hD
  have hq2_pos : 0 < 27 * q ^ 2 := by positivity
  have hqa_pos : 0 < |q| := abs_pos.mpr hq
  have hx1 : -1 < x := by
    have habs : |x| < 1 := by
      rw [show x = -4 * p ^ 3 / (27 * q ^ 2) from rfl, abs_div,
        show |-4 * p ^ 3| = |4 * p ^ 3| by rw [show -4 * p ^ 3 = -(4 * p ^ 3) by ring, abs_neg],
        abs_of_pos hq2_pos, div_lt_one hq2_pos]
      exact hlt1
    exact (abs_lt.mp habs).1
  have hx2 : x < 1 / 2 := by
    have hw_lt : |w| < 1 := by
      rw [show w = -4 * p ^ 3 / D from rfl, abs_div,
        show |-4 * p ^ 3| = |4 * p ^ 3| by rw [show -4 * p ^ 3 = -(4 * p ^ 3) by ring, abs_neg],
        div_lt_one (abs_pos.mpr hD.ne)]
      exact hlt2
    have hD_eq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
    by_cases hp0 : 0 ≤ p
    · have : x ≤ 0 := by
        dsimp only [x]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [pow_nonneg hp0 3]) hq2_pos.le
      linarith
    · push Not at hp0
      have hp3_neg : 4 * p ^ 3 < 0 := by
        have : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp0
        linarith
      have hq8 : -8 * p ^ 3 < 27 * q ^ 2 := by
        rw [abs_of_neg hp3_neg, abs_of_neg hD] at hlt2
        linarith
      rw [show x = (-4 * p ^ 3) / (27 * q ^ 2) by ring, div_lt_iff₀ hq2_pos]
      linarith
  have h1mx : 1 - x = -D / (27 * q ^ 2) := by
    have hD_eq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
    dsimp only [x]
    field_simp [hq2_pos.ne']
    linarith
  have hx_div : x / (x - 1) = w := by
    have hx1' : x - 1 = D / (27 * q ^ 2) := by linear_combination -h1mx
    rw [hx1']
    dsimp only [x, w]
    field_simp [hq2_pos.ne', hD.ne]
  have hc23 : ∀ n : ℕ, (2 / 3 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc43 : ∀ n : ℕ, (4 / 3 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpf1 := real_kummer_pfaff_left (-1 / 6 : ℝ) (1 / 3) hc23 hx1 hx2
  rw [show (2 / 3 : ℝ) - 1 / 3 = 1 / 3 by norm_num, show -(-1 / 6 : ℝ) = 1 / 6 by norm_num,
    h1mx, hx_div] at hpf1
  have hpf2 := real_kummer_pfaff_left (1 / 6 : ℝ) (2 / 3) hc43 hx1 hx2
  rw [show (4 / 3 : ℝ) - 2 / 3 = 2 / 3 by norm_num, h1mx, hx_div] at hpf2
  have h27_16 : (27 * q ^ 2) ^ ((1 : ℝ) / 6) = Real.sqrt 3 * |q| ^ ((1 : ℝ) / 3) := by
    have h27 : (27 : ℝ) ^ ((1 : ℝ) / 6) = Real.sqrt 3 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hq2_16 : (q ^ 2) ^ ((1 : ℝ) / 6) = |q| ^ ((1 : ℝ) / 3) := by
      rw [← sq_abs q, ← Real.rpow_natCast |q| 2, ← Real.rpow_mul hqa_pos.le]
      norm_num
    rw [Real.mul_rpow (by norm_num) (by positivity), h27, hq2_16]
  have h_pos_rpow : (-D / (27 * q ^ 2)) ^ ((1 : ℝ) / 6) =
      (-D) ^ ((1 : ℝ) / 6) / (Real.sqrt 3 * |q| ^ ((1 : ℝ) / 3)) := by
    rw [Real.div_rpow hDm.le hq2_pos.le, h27_16]
  have h_neg_rpow : (-D / (27 * q ^ 2)) ^ (-(1 / 6 : ℝ)) =
      (Real.sqrt 3 * |q| ^ ((1 : ℝ) / 3)) / (-D) ^ ((1 : ℝ) / 6) := by
    rw [Real.rpow_neg (by positivity), h_pos_rpow, inv_div]
  rw [h_pos_rpow] at hpf1
  rw [h_neg_rpow] at hpf2
  have h3_nz : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hq13_nz : |q| ^ ((1 : ℝ) / 3) ≠ 0 := by positivity
  have hD16_nz : (-D) ^ ((1 : ℝ) / 6) ≠ 0 := by positivity
  have hqa_nz : |q| ≠ 0 := hqa_pos.ne'
  set A : ℝ := ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (2 / 3) w
  set B : ℝ := ordinaryHypergeometric (1 / 6 : ℝ) (2 / 3) (4 / 3) w
  set u : ℝ := -((q / |q|) / Real.sqrt 3) * (-D) ^ ((1 : ℝ) / 6) * A
  set v : ℝ := ((q / |q|) / Real.sqrt 3) * (p / (-D) ^ ((1 : ℝ) / 6)) * B
  have hxl : ∀ ℓ : ℕ, birkelandLargeX ℓ p q =
      omega3 ^ ℓ * (u : ℂ) + omega3 ^ (2 * ℓ) * (v : ℂ) := fun ℓ ↦ by
    rw [birkelandLargeX_def]
    dsimp only
    rw [show (-4 * p ^ 3 / (27 * q ^ 2) : ℝ) = x from rfl, hpf1, hpf2]
    have hL1 : |q| ^ ((1 : ℝ) / 3) *
        ((-D) ^ ((1 : ℝ) / 6) / (Real.sqrt 3 * |q| ^ ((1 : ℝ) / 3)) * A) =
        (-D) ^ ((1 : ℝ) / 6) / Real.sqrt 3 * A := by
      field_simp [hq13_nz, h3_nz]
    have hL2 : (p / (3 * |q| ^ ((1 : ℝ) / 3))) *
        (Real.sqrt 3 * |q| ^ ((1 : ℝ) / 3) / (-D) ^ ((1 : ℝ) / 6) * B) =
        p / (Real.sqrt 3 * (-D) ^ ((1 : ℝ) / 6)) * B := by
      field_simp [hq13_nz, hD16_nz]
      rw [Real.sq_sqrt (by norm_num)]
    rw [mul_assoc (omega3 ^ ℓ), ← Complex.ofReal_mul, hL1,
      mul_assoc (omega3 ^ (2 * ℓ)), ← Complex.ofReal_mul, hL2]
    dsimp only [u, v]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
    ring
  have hxd : birkelandXd p q = u + v := by
    rw [birkelandXd]
    dsimp only [D, w, A, B, u, v]
    ring
  have hxs : birkelandXs p q = u - v := by
    rw [birkelandXs]
    dsimp only [D, w, A, B, u, v]
    ring
  have hx3_rho1 : birkelandLargeX 3 p q = (birkelandDiscRho1 p q : ℂ) := by
    rw [hxl 3, birkelandDiscRho1, hxd, omega3_cube, show 2 * 3 = 3 * 2 by rfl, pow_mul,
      omega3_cube, one_pow]
    push_cast
    ring
  have hx1_rho2 : birkelandLargeX 1 p q = birkelandDiscRho2 p q := by
    rw [hxl 1, birkelandDiscRho2, hxd, hxs, pow_one, mul_one, omega3_sq, omega3_def]
    push_cast
    ring
  have hx2_rho3 : birkelandLargeX 2 p q = birkelandDiscRho3 p q := by
    rw [hxl 2, birkelandDiscRho3, hxd, hxs, omega3_sq,
      show 2 * 2 = 3 + 1 by rfl, pow_add, omega3_cube, one_mul, pow_one, omega3_def]
    push_cast
    ring
  have hrho0_eq : birkelandDiscRho1 p q = cubicRho0Prime p q := by
    rw [birkelandDiscRho1, birkelandXd, cubicRho0Prime_def]
    dsimp only
    have hc23' : ∀ n : ℕ, (2 / 3 : ℝ) + n ≠ 0 := hc23
    have hc43' : ∀ n : ℕ, (4 / 3 : ℝ) + n ≠ 0 := hc43
    have hw_abs : |w| < 1 := by
      rw [show w = -4 * p ^ 3 / D from rfl, abs_div,
        show |-4 * p ^ 3| = |4 * p ^ 3| by rw [show -4 * p ^ 3 = -(4 * p ^ 3) by ring, abs_neg],
        div_lt_one (abs_pos.mpr hD.ne)]
      exact hlt2
    have h1mw_pos : 0 < 1 - w := by
      have h1 := one_add_p_cube_div_discriminant_three hD.ne (p := p) (q := q)
      change 1 + 4 * p ^ 3 / D = -27 * q ^ 2 / D at h1
      have h1mw_val : 1 - w = 27 * q ^ 2 / (-D) := by dsimp only [w]; linear_combination h1
      rw [h1mw_val]
      exact div_pos (by positivity) hDm
    have heul1 := real_kummer_euler (1 / 3 : ℝ) (5 / 6) hc23' hw_abs
    rw [show (2 / 3 : ℝ) - 1 / 3 - 5 / 6 = -(1 / 2 : ℝ) by norm_num,
      show (2 / 3 : ℝ) - 1 / 3 = 1 / 3 by norm_num,
      show (2 / 3 : ℝ) - 5 / 6 = -1 / 6 by norm_num,
      ordinaryHypergeometric_symm (1 / 3 : ℝ) (-1 / 6) (2 / 3)] at heul1
    have heul2 := real_kummer_euler (7 / 6 : ℝ) (2 / 3) hc43' hw_abs
    rw [show (4 / 3 : ℝ) - 7 / 6 - 2 / 3 = -(1 / 2 : ℝ) by norm_num,
      show (4 / 3 : ℝ) - 7 / 6 = 1 / 6 by norm_num,
      show (4 / 3 : ℝ) - 2 / 3 = 2 / 3 by norm_num] at heul2
    have h1mw_rpow : (1 - w) ^ (-(1 / 2 : ℝ)) = (-D) ^ ((1 : ℝ) / 2) / (3 * Real.sqrt 3 * |q|) := by
      have h1 := one_add_p_cube_div_discriminant_three hD.ne (p := p) (q := q)
      change 1 + 4 * p ^ 3 / D = -27 * q ^ 2 / D at h1
      have h1mw_val : 1 - w = 27 * q ^ 2 / (-D) := by dsimp only [w]; linear_combination h1
      rw [Real.rpow_neg h1mw_pos.le, h1mw_val, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (-D), inv_div]
      congr 1
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs,
        show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hD13 : (-1 / D) ^ ((1 : ℝ) / 3) = (-D) ^ (-(1 / 3 : ℝ)) := by
      rw [show (-1 / D : ℝ) = (-D)⁻¹ by ring, Real.inv_rpow hDm.le, ← Real.rpow_neg hDm.le]
    have hD23 : (-1 / D) ^ ((2 : ℝ) / 3) = (-D) ^ (-(2 / 3 : ℝ)) := by
      rw [show (-1 / D : ℝ) = (-D)⁻¹ by ring, Real.inv_rpow hDm.le, ← Real.rpow_neg hDm.le]
    have hpow1 : (-D) ^ (-(1 / 3 : ℝ)) * (-D) ^ ((1 : ℝ) / 2) = (-D) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hDm]
      congr 1
      norm_num
    have hpow2 : (-D) ^ (-(2 / 3 : ℝ)) * (-D) ^ ((1 : ℝ) / 2) = ((-D) ^ ((1 : ℝ) / 6))⁻¹ := by
      rw [← Real.rpow_add hDm, show -(2 / 3 : ℝ) + 1 / 2 = -(1 / 6 : ℝ) by norm_num,
        ← Real.rpow_neg hDm.le]
    rw [show trinomialDiscriminant 3 p q = D from rfl,
      show (-4 * p ^ 3 / D : ℝ) = w from rfl, heul1, heul2, h1mw_rpow, hD13, hD23]
    calc
      -(q / (Real.sqrt 3 * |q|)) * ((-D) ^ ((1 : ℝ) / 6) * A - p / (-D) ^ ((1 : ℝ) / 6) * B)
        = -(q / (Real.sqrt 3 * |q|)) * (((-D) ^ (-(1 / 3 : ℝ)) * (-D) ^ ((1 : ℝ) / 2)) * A -
            p * ((-D) ^ (-(2 / 3 : ℝ)) * (-D) ^ ((1 : ℝ) / 2)) * B) := by
            rw [hpow1, hpow2]
            simp only [div_eq_mul_inv]
      _ = -3 * q * (-D) ^ (-(1 / 3 : ℝ)) * ((-D) ^ ((1 : ℝ) / 2) / (3 * Real.sqrt 3 * |q|) * A) +
            3 * p * q * (-D) ^ (-(2 / 3 : ℝ)) *
              ((-D) ^ ((1 : ℝ) / 2) / (3 * Real.sqrt 3 * |q|) * B) := by
            field_simp [h3_nz, hqa_nz]
            ring
  have hfs_rel : (q / |q|) * (Real.sqrt 3 / 2 * birkelandXs p q) = -(cubicFsPrime p q) := by
    rw [birkelandXs, cubicFsPrime_def]
    dsimp only
    rw [ordinaryHypergeometric_symm (2 / 3 : ℝ) (1 / 6) (4 / 3)]
    have hsgn2 : (q / |q|) ^ 2 = 1 := by
      rw [div_pow, sq_abs]
      exact div_self (pow_ne_zero 2 hq)
    calc
      q / |q| * (Real.sqrt 3 / 2 * (-(q / (Real.sqrt 3 * |q|)) *
          ((-D) ^ ((1 : ℝ) / 6) * A + p / (-D) ^ ((1 : ℝ) / 6) * B)))
        = -((q / |q|) ^ 2 * (Real.sqrt 3 / Real.sqrt 3)) *
            (1 / 2 * ((-D) ^ ((1 : ℝ) / 6) * A + p / (-D) ^ ((1 : ℝ) / 6) * B)) := by ring
      _ = -(1 / 2 * ((-D) ^ ((1 : ℝ) / 6) * A + p / (-D) ^ ((1 : ℝ) / 6) * B)) := by
            rw [hsgn2, div_self h3_nz]
            ring
  refine ⟨hpf1, hpf2, hx3_rho1, hx1_rho2, hx2_rho3, hrho0_eq, ?_, ?_⟩
  · intro hqp
    have hsgn1 : q / |q| = 1 := by rw [abs_of_pos hqp, div_self hq]
    have hxs_eq : Real.sqrt 3 / 2 * birkelandXs p q = -cubicFsPrime p q := by
      simpa [hsgn1] using hfs_rel
    have hxsC : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (birkelandXs p q : ℂ) = -(cubicFsPrime p q : ℂ) := by
      exact_mod_cast hxs_eq
    rw [birkelandDiscRho2, birkelandDiscRho3, ← birkelandDiscRho1, hrho0_eq, cubicRho2Prime_def,
      cubicRho1Prime_def]
    exact ⟨by linear_combination Complex.I * hxsC, by linear_combination -Complex.I * hxsC⟩
  · intro hqn
    have hsgn1 : q / |q| = -1 := by rw [abs_of_neg hqn, div_neg_self hq]
    have hxs_eq : Real.sqrt 3 / 2 * birkelandXs p q = cubicFsPrime p q := by
      have h := hfs_rel
      rw [hsgn1] at h
      linarith
    have hxsC : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (birkelandXs p q : ℂ) = (cubicFsPrime p q : ℂ) := by
      exact_mod_cast hxs_eq
    rw [birkelandDiscRho2, birkelandDiscRho3, ← birkelandDiscRho1, hrho0_eq, cubicRho1Prime_def,
      cubicRho2Prime_def]
    exact ⟨by linear_combination Complex.I * hxsC, by linear_combination -Complex.I * hxsC⟩

/-- Convergence criterion for `birkelandDiscRho1..3` (`eq:B_disc_rho123`) vs `birkelandLargeX`
(`eq:Broots_case2`) (`CC26_4.tex:1215-1216`): `birkelandLargeX` converges iff
`|4 p^3| ≤ 27 q^2`, whereas `birkelandDiscRho` converges iff `|4 p^3| ≤ |D|`, and `(p, q) =
(-1, 1/2)` witnesses that these domains differ (`|4 p^3| < 27 q^2` yet `|D| < |4 p^3|`). -/
theorem birkeland_large_convergence_and_domain_witness :
    (∀ {p q : ℝ}, q ≠ 0 →
      (Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (-1 / 6 : ℝ) (1 / 3) (2 / 3) n *
          (-4 * p ^ 3 / (27 * q ^ 2)) ^ n) ↔
        |4 * p ^ 3| ≤ 27 * q ^ 2)) ∧
    (∀ {p q : ℝ}, trinomialDiscriminant 3 p q ≠ 0 →
      (Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (-1 / 6 : ℝ) (1 / 3) (2 / 3) n *
          (-4 * p ^ 3 / trinomialDiscriminant 3 p q) ^ n) ↔
        |4 * p ^ 3| ≤ |trinomialDiscriminant 3 p q|)) ∧
    let p : ℝ := -1
    let q : ℝ := 1 / 2
    q ≠ 0 ∧ trinomialDiscriminant 3 p q ≠ 0 ∧ |4 * p ^ 3| < 27 * q ^ 2 ∧
      |trinomialDiscriminant 3 p q| < |4 * p ^ 3| ∧
      Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (-1 / 6 : ℝ) (1 / 3) (2 / 3) n *
          (-4 * p ^ 3 / (27 * q ^ 2)) ^ n) ∧
      ¬ Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (-1 / 6 : ℝ) (1 / 3) (2 / 3) n *
          (-4 * p ^ 3 / trinomialDiscriminant 3 p q) ^ n) := by
  have hc : ∀ n : ℕ, (2 / 3 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha : ∀ n : ℕ, (-1 / 6 : ℝ) + n ≠ 0 := fun n h ↦ by
    rcases n with _ | n
    · norm_num at h
    · push_cast at h
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : ∀ n : ℕ, (1 / 3 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs1 : ∀ {p q : ℝ}, q ≠ 0 →
      (Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (-1 / 6 : ℝ) (1 / 3) (2 / 3) n *
          (-4 * p ^ 3 / (27 * q ^ 2)) ^ n) ↔
        |4 * p ^ 3| ≤ 27 * q ^ 2) := fun {p q} hq ↦ by
    have hq2 : 0 < 27 * q ^ 2 := by positivity
    have habs : |-4 * p ^ 3 / (27 * q ^ 2)| ≤ 1 ↔ |4 * p ^ 3| ≤ 27 * q ^ 2 := by
      rw [abs_div,
        show |-4 * p ^ 3| = |4 * p ^ 3| by rw [show -4 * p ^ 3 = -(4 * p ^ 3) by ring, abs_neg],
        abs_of_pos hq2, div_le_one hq2]
    rw [← habs]
    constructor
    · intro hs
      by_contra hgt
      push Not at hgt
      exact not_summable_real_ordinaryHypergeometric_of_one_lt_abs ha hb hc hgt hs
    · intro hle
      exact (summable_abs_ordinaryHypergeometric_of_abs_le_one hc (by norm_num) hle).of_abs
  have hs2 : ∀ {p q : ℝ}, trinomialDiscriminant 3 p q ≠ 0 →
      (Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (-1 / 6 : ℝ) (1 / 3) (2 / 3) n *
          (-4 * p ^ 3 / trinomialDiscriminant 3 p q) ^ n) ↔
        |4 * p ^ 3| ≤ |trinomialDiscriminant 3 p q|) := fun {p q} hD ↦ by
    have hDa : 0 < |trinomialDiscriminant 3 p q| := abs_pos.mpr hD
    have habs : |-4 * p ^ 3 / trinomialDiscriminant 3 p q| ≤ 1 ↔
        |4 * p ^ 3| ≤ |trinomialDiscriminant 3 p q| := by
      rw [abs_div,
        show |-4 * p ^ 3| = |4 * p ^ 3| by rw [show -4 * p ^ 3 = -(4 * p ^ 3) by ring, abs_neg],
        div_le_one hDa]
    rw [← habs]
    constructor
    · intro hs
      by_contra hgt
      push Not at hgt
      exact not_summable_real_ordinaryHypergeometric_of_one_lt_abs ha hb hc hgt hs
    · intro hle
      exact (summable_abs_ordinaryHypergeometric_of_abs_le_one hc (by norm_num) hle).of_abs
  have hD : trinomialDiscriminant 3 (-1 : ℝ) (1 / 2) = -(11 / 4 : ℝ) := by
    rw [trinomialDiscriminant_three_eq]
    norm_num
  refine ⟨hs1, hs2, by norm_num, by rw [hD]; norm_num, by norm_num,
    by rw [hD]; norm_num, (hs1 (p := -1) (q := 1 / 2) (by norm_num)).mpr (by norm_num), ?_⟩
  intro hs
  have hle := (hs2 (p := -1) (q := 1 / 2) (by rw [hD]; norm_num)).mp hs
  rw [hD] at hle
  norm_num at hle

end

end Papers.arxiv_2606_23750
