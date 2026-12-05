module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Hong Duong,
   Christian Hilbe, "Adaptive dynamics of alternating Prisoner's Dilemma with memory N",
   arXiv:2601.18671v1, https://arxiv.org/abs/2601.18671. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2601_18671.MemoryOneStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Memory-One Adaptive Dynamics on Invariant Tori

Formalization of Subsection 3.1 (*Motion on tori*, through Corollary 3.9) of Balabanova, Duong,
and Hilbe (`arXiv:2601.18671v1`) under standard Lean axioms, using the paper's standing
normalization `B = 1` and `c ∈ (0, 1)` (`main.tex:744`). Covers the angular coordinate reduction
on invariant tori `T^2`, the admissible angle rectangles corresponding to `(0, 1)^4`, and the
trigonometric equilibrium classification and sharp bound of at most four equilibria per torus
rectangle. Desingularized slow-fast dynamics on almost degenerate tori (Eq. (3.19) and Lemma 3.11)
are formalized in `Papers.arxiv_2601_18671.DegenerateTori`.

## Main declarations

* `torusParam`, `torusDenomG`, `toricPhiDot`, `toricPsiDot`, `memoryOneDenom_torusParam`,
  `memoryOneExplicitField_torusParam`, `isAdaptiveTrajectoryOn_torusParam`: Angular
  parametrization of `invariantLevelSet C1 C2` and exact reduced vector field on `(φ, ψ)` at
  `B = 1`, together with `paperEq311_mismatch` documenting the Eq. (3.11) display discrepancies.
* `admissibleAngleInterval`, `admissibleAngleRectangle`, `mem_admissibleAngleInterval_iff`,
  `torusParam_isStrictlyStochastic_iff`, `torusDenomG_ne_zero_of_mem_admissibleAngleRectangle`:
  Exact classification of the four admissible angle rectangles corresponding to `(0, 1)^4` and
  nonvanishing of the toric denominator `G` inside every admissible rectangle (Lemma 3.7).
* `IsToricEquilibrium`, `isToricEquilibrium_iff_isInteriorEquilibriumPlane`,
  `isToricEquilibrium_sin_sub_pi_div_four`, `isToricEquilibrium_double_angle_eq`,
  `isToricEquilibrium_sin_two_mul_sub_arccos`, `isToricEquilibrium_angles_branch`,
  `exists_toricEquilibrium_in_rectangle_iff`, `toricEquilibria_ncard_le_four`: Exact trigonometric
  reduction of toric equilibria at `B = 1`, guarded existence characterization (Lemma 3.8), and
  proof that any admissible rectangle contains at most four equilibria (Corollary 3.9).

## Source correspondence

* Angle parametrization (`eq: change of variables angles`, lines 834–843): `torusParam`,
  `torusParam_mem_invariantLevelSet`.
* Toric vector field (`eq: equations on tori general`, lines 846–861): `torusDenomG`,
  `toricPhiDot`, `toricPsiDot`, `memoryOneDenom_torusParam`, `memoryOneExplicitField_torusParam`,
  `paperEq311_mismatch`.
* Admissible angle intervals (Figure `fig: values of angles` and Lemma
  `st: lemma intervals of angles`, lines 864–938): `admissibleAngleInterval`,
  `admissibleAngleRectangle`, `mem_admissibleAngleInterval_iff`,
  `torusParam_isStrictlyStochastic_iff`, `torusDenomG_ne_zero_of_mem_admissibleAngleRectangle`,
  `paperLemma37_interval_empty`.
* Toric equilibria, Lemma 3.8, and Corollary 3.9 (`eq: equilibiria tori` – line 1021):
  `IsToricEquilibrium`, `isToricEquilibrium_angles_branch`,
  `exists_toricEquilibrium_in_rectangle_iff`, `toricEquilibria_ncard_le_four`.
-/

namespace Papers.arxiv_2601_18671

public section

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i <;> assumption

/-! ### Angular parametrization and reduced ODE on invariant tori (`B = 1`) -/

/-- Angular parametrization `(φ, ψ) ↦ (1 + √C_1 sin φ, 1 + √C_2 sin ψ, √C_1 cos φ, √C_2 cos ψ)`
of the invariant torus `invariantLevelSet C1 C2` (`eq: change of variables angles`). -/
noncomputable def torusParam (C1 C2 φ ψ : ℝ) : Fin 4 → ℝ :=
  ![1 + Real.sqrt C1 * Real.sin φ, 1 + Real.sqrt C2 * Real.sin ψ,
    Real.sqrt C1 * Real.cos φ, Real.sqrt C2 * Real.cos ψ]

/-- Definitional expansion of `torusParam`. -/
theorem torusParam_def (C1 C2 φ ψ : ℝ) :
    torusParam C1 C2 φ ψ =
      ![1 + Real.sqrt C1 * Real.sin φ, 1 + Real.sqrt C2 * Real.sin ψ,
        Real.sqrt C1 * Real.cos φ, Real.sqrt C2 * Real.cos ψ] := by rfl

@[simp, grind =] theorem torusParam_zero (C1 C2 φ ψ : ℝ) :
    torusParam C1 C2 φ ψ 0 = 1 + Real.sqrt C1 * Real.sin φ := by rfl
@[simp, grind =] theorem torusParam_one (C1 C2 φ ψ : ℝ) :
    torusParam C1 C2 φ ψ 1 = 1 + Real.sqrt C2 * Real.sin ψ := by rfl
@[simp, grind =] theorem torusParam_two (C1 C2 φ ψ : ℝ) :
    torusParam C1 C2 φ ψ 2 = Real.sqrt C1 * Real.cos φ := by rfl
@[simp, grind =] theorem torusParam_three (C1 C2 φ ψ : ℝ) :
    torusParam C1 C2 φ ψ 3 = Real.sqrt C2 * Real.cos ψ := by rfl

/-- For `0 ≤ C1` and `0 ≤ C2`, every image point `torusParam C1 C2 φ ψ` lies in the joint level
set `invariantLevelSet C1 C2`. -/
theorem torusParam_mem_invariantLevelSet {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (φ ψ : ℝ) :
    torusParam C1 C2 φ ψ ∈ invariantLevelSet C1 C2 := by
  rw [mem_invariantLevelSet_iff, invariantF1_def, invariantF2_def]
  simp only [torusParam_zero, torusParam_one, torusParam_two, torusParam_three]
  refine ⟨?_, ?_⟩
  · calc (1 + Real.sqrt C1 * Real.sin φ - 1) ^ 2 + (Real.sqrt C1 * Real.cos φ) ^ 2
        = Real.sqrt C1 ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = C1 := by rw [Real.sq_sqrt hC1, Real.sin_sq_add_cos_sq, mul_one]
  · calc (1 + Real.sqrt C2 * Real.sin ψ - 1) ^ 2 + (Real.sqrt C2 * Real.cos ψ) ^ 2
        = Real.sqrt C2 ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
      _ = C2 := by rw [Real.sq_sqrt hC2, Real.sin_sq_add_cos_sq, mul_one]

/-- `2π`-periodicity of `torusParam` in the first angle `φ`. -/
theorem torusParam_periodic_left (C1 C2 φ ψ : ℝ) :
    torusParam C1 C2 (φ + 2 * Real.pi) ψ = torusParam C1 C2 φ ψ := by
  ext i; revert i
  refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [torusParam_zero, torusParam_one, torusParam_two, torusParam_three,
      Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- `2π`-periodicity of `torusParam` in the second angle `ψ`. -/
theorem torusParam_periodic_right (C1 C2 φ ψ : ℝ) :
    torusParam C1 C2 φ (ψ + 2 * Real.pi) = torusParam C1 C2 φ ψ := by
  ext i; revert i
  refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [torusParam_zero, torusParam_one, torusParam_two, torusParam_three,
      Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Chain-rule derivative of `t ↦ torusParam C1 C2 (φ t) (ψ t) i`. -/
theorem hasDerivAt_torusParam (C1 C2 : ℝ) {φ ψ : ℝ → ℝ} {dφ dψ t : ℝ}
    (hφ : HasDerivAt φ dφ t) (hψ : HasDerivAt ψ dψ t) (i : Fin 4) :
    HasDerivAt (fun τ ↦ torusParam C1 C2 (φ τ) (ψ τ) i)
      (![Real.sqrt C1 * Real.cos (φ t) * dφ, Real.sqrt C2 * Real.cos (ψ t) * dψ,
        -(Real.sqrt C1 * Real.sin (φ t) * dφ), -(Real.sqrt C2 * Real.sin (ψ t) * dψ)] i) t := by
  fin_cases i
  · convert (((Real.hasDerivAt_sin (φ t)).comp t hφ).const_mul (Real.sqrt C1)).const_add 1 using 1
    · rfl
    · simp [Matrix.cons_val_zero]; ring
  · convert (((Real.hasDerivAt_sin (ψ t)).comp t hψ).const_mul (Real.sqrt C2)).const_add 1 using 1
    · rfl
    · simp [Matrix.cons_val_one]; ring
  · convert ((Real.hasDerivAt_cos (φ t)).comp t hφ).const_mul (Real.sqrt C1) using 1
    · rfl
    · simp [Matrix.cons_val]; ring
  · convert ((Real.hasDerivAt_cos (ψ t)).comp t hψ).const_mul (Real.sqrt C2) using 1
    · rfl
    · simp [Matrix.cons_val]; ring

/-- Denominator factor `G(C_1, C_2, φ, ψ)` appearing in the toric vector field
(`eq: equations on tori general`, line 858). -/
noncomputable def torusDenomG (C1 C2 φ ψ : ℝ) : ℝ :=
  4 * (Real.cos ψ * Real.cos φ + Real.sin φ * (Real.sin ψ - 2 * Real.cos ψ)) ^ 2 *
    (Real.sqrt C1 * Real.cos φ * (Real.sqrt C2 * (Real.cos ψ - 2 * Real.sin ψ) - 2) +
      Real.sqrt C2 * Real.sin ψ * (Real.sqrt C1 * Real.sin φ + 2))

/-- Definitional expansion of `torusDenomG`. -/
theorem torusDenomG_def (C1 C2 φ ψ : ℝ) :
    torusDenomG C1 C2 φ ψ =
      4 * (Real.cos ψ * Real.cos φ + Real.sin φ * (Real.sin ψ - 2 * Real.cos ψ)) ^ 2 *
        (Real.sqrt C1 * Real.cos φ * (Real.sqrt C2 * (Real.cos ψ - 2 * Real.sin ψ) - 2) +
          Real.sqrt C2 * Real.sin ψ * (Real.sqrt C1 * Real.sin φ + 2)) := by rfl

/-- Exact factorization of `memoryOneDenom (torusParam C1 C2 φ ψ)` in terms of `torusDenomG`. -/
theorem memoryOneDenom_torusParam {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (φ ψ : ℝ) :
    memoryOneDenom (torusParam C1 C2 φ ψ) = (1 / 4) * C1 * C2 * torusDenomG C1 C2 φ ψ := by
  rw [memoryOneDenom_def, memoryOneDenomFactor1_def, memoryOneDenomFactor2_def, torusDenomG_def]
  simp only [torusParam_zero, torusParam_one, torusParam_two, torusParam_three]
  calc ((1 + Real.sqrt C1 * Real.sin φ) * (1 + Real.sqrt C2 * Real.sin ψ - 1) -
          2 * (1 + Real.sqrt C2 * Real.sin ψ) * (Real.sqrt C1 * Real.cos φ) +
          (1 + Real.sqrt C2 * Real.sin ψ) +
          Real.sqrt C1 * Real.cos φ * (Real.sqrt C2 * Real.cos ψ) - 1) *
        ((1 + Real.sqrt C1 * Real.sin φ) *
          (1 + Real.sqrt C2 * Real.sin ψ - 2 * (Real.sqrt C2 * Real.cos ψ) - 1) -
          (1 + Real.sqrt C2 * Real.sin ψ) +
          (Real.sqrt C1 * Real.cos φ + 2) * (Real.sqrt C2 * Real.cos ψ) + 1) ^ 2
      = (1 / 4) * Real.sqrt C1 ^ 2 * Real.sqrt C2 ^ 2 *
          (4 * (Real.cos ψ * Real.cos φ + Real.sin φ * (Real.sin ψ - 2 * Real.cos ψ)) ^ 2 *
            (Real.sqrt C1 * Real.cos φ * (Real.sqrt C2 * (Real.cos ψ - 2 * Real.sin ψ) - 2) +
              Real.sqrt C2 * Real.sin ψ * (Real.sqrt C1 * Real.sin φ + 2))) := by ring
    _ = (1 / 4) * C1 * C2 *
          (4 * (Real.cos ψ * Real.cos φ + Real.sin φ * (Real.sin ψ - 2 * Real.cos ψ)) ^ 2 *
            (Real.sqrt C1 * Real.cos φ * (Real.sqrt C2 * (Real.cos ψ - 2 * Real.sin ψ) - 2) +
              Real.sqrt C2 * Real.sin ψ * (Real.sqrt C1 * Real.sin φ + 2))) := by
        rw [Real.sq_sqrt hC1, Real.sq_sqrt hC2]

/-- Exact reduced angular velocity `\dot{φ}` on `invariantLevelSet C1 C2` for `B = 1`. -/
noncomputable def toricPhiDot (c C1 C2 φ ψ : ℝ) : ℝ :=
  4 * Real.cos ψ * memoryOneBracket13 1 c (torusParam C1 C2 φ ψ) /
    (C1 * Real.sqrt C2 * torusDenomG C1 C2 φ ψ)

/-- Exact reduced angular velocity `\dot{ψ}` on `invariantLevelSet C1 C2` for `B = 1`. -/
noncomputable def toricPsiDot (c C1 C2 φ ψ : ℝ) : ℝ :=
  -(4 * Real.sin φ * memoryOneBracket2 1 c (torusParam C1 C2 φ ψ)) /
    (Real.sqrt C1 * C2 * torusDenomG C1 C2 φ ψ)

/-- Definitional expansion of `toricPhiDot`. -/
theorem toricPhiDot_def (c C1 C2 φ ψ : ℝ) :
    toricPhiDot c C1 C2 φ ψ =
      4 * Real.cos ψ * memoryOneBracket13 1 c (torusParam C1 C2 φ ψ) /
        (C1 * Real.sqrt C2 * torusDenomG C1 C2 φ ψ) := by rfl

/-- Definitional expansion of `toricPsiDot`. -/
theorem toricPsiDot_def (c C1 C2 φ ψ : ℝ) :
    toricPsiDot c C1 C2 φ ψ =
      -(4 * Real.sin φ * memoryOneBracket2 1 c (torusParam C1 C2 φ ψ)) /
        (Real.sqrt C1 * C2 * torusDenomG C1 C2 φ ψ) := by rfl

private lemma memoryOneBracket4_eq_neg_bracket2 (B C : ℝ) (p : Fin 4 → ℝ) :
    memoryOneBracket4 B C p = -memoryOneBracket2 B C p := by
  rw [memoryOneBracket4_def, memoryOneBracket2_def]; ring

/-- Pushforward of the reduced toric vector field `(toricPhiDot, toricPsiDot)` under
`torusParam C1 C2` equals `memoryOneExplicitField 1 c (torusParam C1 C2 φ ψ)`. -/
theorem memoryOneExplicitField_torusParam {c C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    {φ ψ : ℝ} (hG : torusDenomG C1 C2 φ ψ ≠ 0) :
    memoryOneExplicitField 1 c (torusParam C1 C2 φ ψ) =
      ![Real.sqrt C1 * Real.cos φ * toricPhiDot c C1 C2 φ ψ,
        Real.sqrt C2 * Real.cos ψ * toricPsiDot c C1 C2 φ ψ,
        -(Real.sqrt C1 * Real.sin φ * toricPhiDot c C1 C2 φ ψ),
        -(Real.sqrt C2 * Real.sin ψ * toricPsiDot c C1 C2 φ ψ)] := by
  have hr1 : Real.sqrt C1 ≠ 0 := (Real.sqrt_pos.mpr hC1).ne'
  have hr2 : Real.sqrt C2 ≠ 0 := (Real.sqrt_pos.mpr hC2).ne'
  have hden : memoryOneDenom (torusParam C1 C2 φ ψ) = (1 / 4) * C1 * C2 * torusDenomG C1 C2 φ ψ :=
    memoryOneDenom_torusParam hC1.le hC2.le φ ψ
  have hC1_sq : Real.sqrt C1 ^ 2 = C1 := Real.sq_sqrt hC1.le
  have hC2_sq : Real.sqrt C2 ^ 2 = C2 := Real.sq_sqrt hC2.le
  ext i; revert i
  refine forall_fin4 ?_ ?_ ?_ ?_
  · simp only [memoryOneExplicitField_apply, memoryOneNumerators_def, torusParam_two,
      torusParam_three, toricPhiDot, hden, Matrix.cons_val_zero]
    field_simp [hC1.ne', hC2.ne', hr1, hr2, hG]
    rw [hC2_sq]; ring
  · simp only [memoryOneExplicitField_apply, memoryOneNumerators_def, torusParam_zero,
      torusParam_three, toricPsiDot, hden, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hC1.ne', hC2.ne', hr1, hr2, hG]
    ring_nf; rw [hC1_sq]; ring
  · simp only [memoryOneExplicitField_apply, memoryOneNumerators_def, torusParam_zero,
      torusParam_three, toricPhiDot, hden, Matrix.cons_val]
    field_simp [hC1.ne', hC2.ne', hr1, hr2, hG]
    rw [hC2_sq]; ring
  · simp only [memoryOneExplicitField_apply, memoryOneNumerators_def, torusParam_zero,
      torusParam_one, toricPsiDot, hden, memoryOneBracket4_eq_neg_bracket2, Matrix.cons_val]
    field_simp [hC1.ne', hC2.ne', hr1, hr2, hG]
    ring_nf; rw [hC1_sq]; ring

/-- Any solution `(φ(t), ψ(t))` of the toric ODE `(toricPhiDot, toricPsiDot)` on `s` lifts via
`torusParam C1 C2` to an adaptive dynamics trajectory for `bcPayoffVector 1 c`. -/
theorem isAdaptiveTrajectoryOn_torusParam {c C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    {s : Set ℝ} {φ ψ : ℝ → ℝ}
    (hφ : ∀ t ∈ s, HasDerivAt φ (toricPhiDot c C1 C2 (φ t) (ψ t)) t)
    (hψ : ∀ t ∈ s, HasDerivAt ψ (toricPsiDot c C1 C2 (φ t) (ψ t)) t)
    (hG : ∀ t ∈ s, torusDenomG C1 C2 (φ t) (ψ t) ≠ 0) :
    IsAdaptiveTrajectoryOn 1 (bcPayoffVector 1 c) s
      (fun t ↦ torusParam C1 C2 (φ t) (ψ t)) := by
  rw [isAdaptiveTrajectoryOn_def]
  intro t ht
  have hdet_ne : (payoffDetDen 1 (torusParam C1 C2 (φ t) (ψ t))
      (torusParam C1 C2 (φ t) (ψ t))).det ≠ 0 := by
    rw [payoffDetDen_one_self_det_ne_zero_iff, memoryOneDenom_torusParam hC1.le hC2.le]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hC1.ne') hC2.ne') (hG t ht)
  rw [adaptiveDynamicsField_one_bcPayoffVector 1 c hdet_ne,
    memoryOneExplicitField_torusParam hC1 hC2 (hG t ht)]
  exact fun i ↦ (hasDerivAt_torusParam C1 C2 (hφ t ht) (hψ t ht) i).hasDerivWithinAt

/-- Printed right-hand side of `\dot{φ}` in Eq. (3.11) (`main.tex:849`), where the closing
delimiter precedes two expanded terms outside `1 / (C_1 G)`. -/
noncomputable def paperEq311PhiDot (c C1 C2 φ ψ : ℝ) : ℝ :=
  Real.cos ψ / (C1 * torusDenomG C1 C2 φ ψ) *
    (2 * Real.sqrt C1 *
      (-Real.sqrt C2 * Real.sin (2 * ψ) *
          (2 * c * Real.sin φ - 2 * c * Real.cos φ + Real.sin φ + Real.cos φ) +
        Real.sqrt C2 *
          (2 * c * Real.sin φ - 2 * c * Real.cos φ + Real.sin φ + Real.cos φ) +
        2 * Real.sin ψ * (c * Real.sin φ - c * Real.cos φ + Real.sin φ + Real.cos φ) +
        Real.sqrt C2 * Real.cos (2 * ψ) * (Real.sin φ - Real.cos φ)) +
      (c - 1) * Real.sqrt C2) +
    8 * Real.sqrt C1 * Real.cos ψ ^ 2 * (c * Real.cos φ - (c + 1) * Real.sin φ) -
    (c - 1) * Real.sqrt C2 * (Real.sin ψ + Real.sin (3 * ψ) + Real.cos (3 * ψ))

/-- Printed right-hand side of `\dot{ψ}` in Eq. (3.11) (`main.tex:850`), which equals one half of
the exact reduced angular velocity `toricPsiDot`. -/
noncomputable def paperEq311PsiDot (c C1 C2 φ ψ : ℝ) : ℝ :=
  Real.sin φ / (C2 * torusDenomG C1 C2 φ ψ) *
    (-Real.sqrt C2 * Real.cos ψ *
        (Real.sqrt C1 * ((2 * c + 1) * Real.sin (2 * φ) + Real.cos (2 * φ)) -
          (2 * c + 1) * Real.sqrt C1 - 4 * (c + 1) * Real.sin φ + 2 * (c + 1) * Real.cos φ) +
      Real.sqrt C2 * Real.sin ψ *
        ((2 * c - 1) * Real.sqrt C1 * Real.sin (2 * φ) +
          Real.sqrt C1 * (-2 * c + Real.cos (2 * φ) + 1) - 4 * c * Real.sin φ +
          2 * (c - 1) * Real.cos φ) -
      (c - 1) * Real.sqrt C1 * (-Real.sin (2 * φ) + Real.cos (2 * φ) + 1))

private lemma sin_three_mul (x : ℝ) : Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
  have h : 3 * x = 2 * x + x := by ring
  rw [h, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
  linear_combination 3 * Real.sin x * Real.sin_sq_add_cos_sq x

private lemma cos_three_mul (x : ℝ) : Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := by
  have h : 3 * x = 2 * x + x := by ring
  rw [h, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul']
  linear_combination -(3 * Real.cos x) * Real.sin_sq_add_cos_sq x

/-- Exact algebraic relation for Eq. (3.11) (`main.tex:849–850`) at `B = 1`: dividing the two
trailing expanded terms of `\dot{φ}` by `C_1 G` recovers `toricPhiDot`, while the printed
`\dot{ψ}` equals `(1 / 2) * toricPsiDot`. -/
theorem toric_eq_repaired_paperEq311 {c C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    {φ ψ : ℝ} (hG : torusDenomG C1 C2 φ ψ ≠ 0) :
    toricPhiDot c C1 C2 φ ψ =
      (Real.cos ψ *
        (2 * Real.sqrt C1 *
          (-Real.sqrt C2 * Real.sin (2 * ψ) *
              (2 * c * Real.sin φ - 2 * c * Real.cos φ + Real.sin φ + Real.cos φ) +
            Real.sqrt C2 *
              (2 * c * Real.sin φ - 2 * c * Real.cos φ + Real.sin φ + Real.cos φ) +
            2 * Real.sin ψ * (c * Real.sin φ - c * Real.cos φ + Real.sin φ + Real.cos φ) +
            Real.sqrt C2 * Real.cos (2 * ψ) * (Real.sin φ - Real.cos φ)) +
          (c - 1) * Real.sqrt C2) +
        8 * Real.sqrt C1 * Real.cos ψ ^ 2 * (c * Real.cos φ - (c + 1) * Real.sin φ) -
        (c - 1) * Real.sqrt C2 * (Real.sin ψ + Real.sin (3 * ψ) + Real.cos (3 * ψ))) /
      (C1 * torusDenomG C1 C2 φ ψ) ∧
    toricPsiDot c C1 C2 φ ψ = 2 * paperEq311PsiDot c C1 C2 φ ψ := by
  have hr1 : Real.sqrt C1 ≠ 0 := (Real.sqrt_pos.mpr hC1).ne'
  have hr2 : Real.sqrt C2 ≠ 0 := (Real.sqrt_pos.mpr hC2).ne'
  refine ⟨?_, ?_⟩
  · rw [toricPhiDot, memoryOneBracket13_def]
    simp only [torusParam_zero, torusParam_one, torusParam_two, torusParam_three]
    rw [Real.sin_two_mul, Real.cos_two_mul', sin_three_mul, cos_three_mul]
    field_simp [hC1.ne', hr2, hG]
    linear_combination
      (Real.sqrt C2 ^ 2 * (Real.cos ψ * Real.sqrt C1 *
          (2 * (2 * c + 1) * Real.sin φ - 2 * (2 * c - 1) * Real.cos φ) +
        4 * (c - 1) * (Real.cos ψ - Real.sin ψ))) * Real.sin_sq_add_cos_sq ψ
  · rw [toricPsiDot, paperEq311PsiDot, memoryOneBracket2_def]
    simp only [torusParam_zero, torusParam_one, torusParam_two, torusParam_three]
    rw [Real.sin_two_mul, Real.cos_two_mul']
    field_simp [hC2.ne', hr1, hG]
    linear_combination
      (2 * Real.sqrt C1 ^ 2 * Real.sin φ *
        (Real.sqrt C2 * ((2 * c + 1) * Real.cos ψ - (2 * c - 1) * Real.sin ψ) - (c - 1))) *
        Real.sin_sq_add_cos_sq φ

/-! ### Admissible angle intervals for `(0, 1)^4` (Lemma 3.7) -/

/-- Admissible open interval of angles `θ ∈ [0, 2π]` for which
`(1 + √C sin θ, √C cos θ) ∈ (0, 1)^2` (`Lemma st: lemma intervals of angles`, corrected). -/
noncomputable def admissibleAngleInterval (C : ℝ) : Set ℝ :=
  if C ≤ 1 then Set.Ioo (3 * Real.pi / 2) (2 * Real.pi)
  else Set.Ioo (2 * Real.pi - Real.arcsin (1 / Real.sqrt C))
    (2 * Real.pi - Real.arccos (1 / Real.sqrt C))

/-- Admissible open rectangle in `[0, 2π]^2` corresponding to `(0, 1)^4` on the torus `(C1, C2)`.
-/
noncomputable def admissibleAngleRectangle (C1 C2 : ℝ) : Set (ℝ × ℝ) :=
  admissibleAngleInterval C1 ×ˢ admissibleAngleInterval C2

private lemma sin_neg_cos_pos_Icc_iff {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    Real.sin θ < 0 ∧ 0 < Real.cos θ ↔ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
  constructor
  · rintro ⟨hsin, hcos⟩
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      rcases le_or_gt θ Real.pi with hle_pi | hgt_pi
      · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hle_pi]
      · have hcos_le : Real.cos θ ≤ 0 := by
          have hsub : Real.pi - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith, by linarith [Real.pi_pos]⟩
          have hc := Real.cos_nonneg_of_mem_Icc hsub
          rw [Real.cos_pi_sub] at hc; linarith
        linarith
    · by_contra hge; push Not at hge
      have heq : θ = 2 * Real.pi := le_antisymm hθ.2 hge
      rw [heq, Real.sin_two_pi] at hsin; exact lt_irrefl 0 hsin
  · rintro ⟨hlo, hhi⟩
    have hα0 : 0 < 2 * Real.pi - θ := by linarith
    have hαpi : 2 * Real.pi - θ < Real.pi / 2 := by linarith
    have hsin_eq : Real.sin θ = -Real.sin (2 * Real.pi - θ) := by
      have h := Real.sin_two_pi_sub θ; linarith
    have hcos_eq : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
      rw [Real.cos_two_pi_sub]
    refine ⟨?_, ?_⟩
    · rw [hsin_eq, Left.neg_neg_iff]
      exact Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
    · rw [hcos_eq]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩

/-- Exact characterization of when `(1 + √C sin θ, √C cos θ) ∈ (0, 1)^2` for `0 < C` and
`θ ∈ [0, 2π]` (`Lemma st: lemma intervals of angles`). -/
theorem mem_admissibleAngleInterval_iff {C θ : ℝ} (hC : 0 < C)
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    (0 < 1 + Real.sqrt C * Real.sin θ ∧ 1 + Real.sqrt C * Real.sin θ < 1 ∧
      0 < Real.sqrt C * Real.cos θ ∧ Real.sqrt C * Real.cos θ < 1) ↔
      θ ∈ admissibleAngleInterval C := by
  have hr : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hmul_neg : ∀ {x : ℝ}, Real.sqrt C * x < 0 → x < 0 := fun {x} hx ↦ by
    by_contra hx'; push Not at hx'; nlinarith
  have hmul_pos : ∀ {x : ℝ}, 0 < Real.sqrt C * x → 0 < x := fun {x} hx ↦ by
    by_contra hx'; push Not at hx'; nlinarith
  have hquad :
      (1 + Real.sqrt C * Real.sin θ < 1 ∧ 0 < Real.sqrt C * Real.cos θ) ↔
        θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
    rw [← sin_neg_cos_pos_Icc_iff hθ]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hmul_neg (by linarith), hmul_pos h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, mul_pos hr h2⟩
  by_cases hC1 : C ≤ 1
  · simp only [admissibleAngleInterval, hC1, ↓reduceIte]
    have hr_le : Real.sqrt C ≤ 1 := Real.sqrt_le_one.mpr hC1
    constructor
    · rintro ⟨_, h1, h2, _⟩; exact hquad.mp ⟨h1, h2⟩
    · intro hmem
      rcases hquad.mpr hmem with ⟨h1, h2⟩
      have hsin_gt : -1 < Real.sin θ := (Real.neg_one_le_sin θ).lt_of_ne' fun heq ↦ by
        have hcos_sq : Real.cos θ ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ, heq]
        have hcos0 : Real.cos θ = 0 := sq_eq_zero_iff.mp hcos_sq
        rw [hcos0, mul_zero] at h2; exact lt_irrefl 0 h2
      have hcos_lt : Real.cos θ < 1 := (Real.cos_le_one θ).lt_of_ne fun heq ↦ by
        have hsin_sq : Real.sin θ ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ, heq]
        have hsin0 : Real.sin θ = 0 := sq_eq_zero_iff.mp hsin_sq
        rw [hsin0, mul_zero, add_zero] at h1; exact lt_irrefl 1 h1
      have hsin_neg : Real.sin θ < 0 := hmul_neg (by linarith)
      have hcos_pos : 0 < Real.cos θ := hmul_pos h2
      refine ⟨?_, h1, h2, ?_⟩
      · nlinarith
      · nlinarith
  · push Not at hC1
    simp only [admissibleAngleInterval, not_le.mpr hC1, ↓reduceIte]
    have hr_gt : 1 < Real.sqrt C := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hC1
    have hinv_pos : 0 < 1 / Real.sqrt C := one_div_pos.mpr hr
    have hinv_lt : 1 / Real.sqrt C < 1 := (div_lt_one hr).mpr hr_gt
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      rcases hquad.mp ⟨h1, h2⟩ with ⟨hlo, hhi⟩
      set α := 2 * Real.pi - θ
      have hα0 : 0 < α := by dsimp [α]; linarith
      have hαpi : α < Real.pi / 2 := by dsimp [α]; linarith
      have hsinα : Real.sin α < 1 / Real.sqrt C := by
        have hsin_eq : Real.sin α = -Real.sin θ := by dsimp [α]; rw [Real.sin_two_pi_sub]
        rw [hsin_eq, lt_div_iff₀ hr]; linarith
      have hcosα : Real.cos α < 1 / Real.sqrt C := by
        have hcos_eq : Real.cos α = Real.cos θ := by dsimp [α]; rw [Real.cos_two_pi_sub]
        rw [hcos_eq, lt_div_iff₀ hr]; linarith
      have hα_lt_arcsin : α < Real.arcsin (1 / Real.sqrt C) := by
        have h1' : Real.arcsin (Real.sin α) < Real.arcsin (1 / Real.sqrt C) :=
          Real.arcsin_lt_arcsin (Real.neg_one_le_sin α) hsinα hinv_lt.le
        rwa [Real.arcsin_sin (by linarith) (by linarith)] at h1'
      have harccos_lt_α : Real.arccos (1 / Real.sqrt C) < α := by
        have h2' : Real.arccos (1 / Real.sqrt C) < Real.arccos (Real.cos α) :=
          Real.arccos_lt_arccos (Real.neg_one_le_cos α) hcosα hinv_lt.le
        rwa [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])] at h2'
      exact ⟨by dsimp [α] at hα_lt_arcsin; linarith, by dsimp [α] at harccos_lt_α; linarith⟩
    · rintro ⟨hlo_a, hhi_a⟩
      have harcsin_le : Real.arcsin (1 / Real.sqrt C) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      have harccos_nonneg : 0 ≤ Real.arccos (1 / Real.sqrt C) := Real.arccos_nonneg _
      have hmem_quad : θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) :=
        ⟨by linarith, by linarith⟩
      rcases hquad.mpr hmem_quad with ⟨h1, h2⟩
      set α := 2 * Real.pi - θ
      have hα0 : 0 < α := by dsimp [α]; linarith
      have hαpi : α < Real.pi / 2 := by dsimp [α]; linarith
      have hα_lt : α < Real.arcsin (1 / Real.sqrt C) := by dsimp [α]; linarith
      have hα_gt : Real.arccos (1 / Real.sqrt C) < α := by dsimp [α]; linarith
      have hsinα : Real.sin α < 1 / Real.sqrt C := by
        have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) harcsin_le hα_lt
        rwa [Real.sin_arcsin (by linarith) (by linarith)] at hs
      have hcosα : Real.cos α < 1 / Real.sqrt C := by
        have hc :=
          Real.cos_lt_cos_of_nonneg_of_le_pi harccos_nonneg (by linarith [Real.pi_pos]) hα_gt
        rwa [Real.cos_arccos (by linarith) (by linarith)] at hc
      have hsin_eq : Real.sin θ = -Real.sin α := by dsimp [α]; rw [Real.sin_two_pi_sub]; ring
      have hcos_eq : Real.cos θ = Real.cos α := by dsimp [α]; rw [Real.cos_two_pi_sub]
      rw [lt_div_iff₀ hr] at hsinα hcosα
      exact ⟨by nlinarith [hsin_eq, hsinα], h1, h2, by nlinarith [hcos_eq, hcosα]⟩

/-- Every admissible angle interval is a subset of `(3π / 2, 2π)`. -/
theorem admissibleAngleInterval_subset_Ioo (C : ℝ) :
    admissibleAngleInterval C ⊆ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
  intro θ hθ
  by_cases hC1 : C ≤ 1
  · simpa [admissibleAngleInterval, hC1] using hθ
  · simp only [admissibleAngleInterval, hC1, ↓reduceIte, Set.mem_Ioo] at hθ
    exact ⟨by linarith [Real.arcsin_le_pi_div_two (1 / Real.sqrt C)],
      by linarith [Real.arccos_nonneg (1 / Real.sqrt C)]⟩

private lemma one_div_sqrt_two_eq_sin_pi_div_four : 1 / Real.sqrt 2 = Real.sin (Real.pi / 4) := by
  rw [Real.sin_pi_div_four]
  have hr2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_div_iff hr2.ne' (by norm_num : (2 : ℝ) ≠ 0), one_mul, ← sq, Real.sq_sqrt (by norm_num)]

private lemma arcsin_one_div_sqrt_two : Real.arcsin (1 / Real.sqrt 2) = Real.pi / 4 := by
  rw [one_div_sqrt_two_eq_sin_pi_div_four]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma arccos_one_div_sqrt_two : Real.arccos (1 / Real.sqrt 2) = Real.pi / 4 := by
  rw [one_div_sqrt_two_eq_sin_pi_div_four, Real.sin_pi_div_four, ← Real.cos_pi_div_four]
  exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- For `C ≥ 2`, the admissible angle interval is empty (a circle of radius `√C ≥ √2` centered at
`(1, 0)` does not intersect `(0, 1)^2`). -/
theorem admissibleAngleInterval_eq_empty_of_two_le {C : ℝ} (hC : 2 ≤ C) :
    admissibleAngleInterval C = ∅ := by
  have hC1 : ¬ C ≤ 1 := by linarith
  simp only [admissibleAngleInterval, hC1, ↓reduceIte, Set.Ioo_eq_empty_iff, not_lt]
  have hr : Real.sqrt 2 ≤ Real.sqrt C := Real.sqrt_le_sqrt hC
  have hr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_le : 1 / Real.sqrt C ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le hr2 hr
  have harcsin_le : Real.arcsin (1 / Real.sqrt C) ≤ Real.pi / 4 :=
    (Real.arcsin_le_arcsin hinv_le).trans_eq arcsin_one_div_sqrt_two
  have hinvC_ge : -1 ≤ 1 / Real.sqrt C := by
    have : 0 ≤ 1 / Real.sqrt C := by positivity
    linarith
  have hinv2_le : 1 / Real.sqrt 2 ≤ 1 := by
    rw [one_div_sqrt_two_eq_sin_pi_div_four]; exact Real.sin_le_one _
  have harccos_ge : Real.pi / 4 ≤ Real.arccos (1 / Real.sqrt C) := by
    rw [← arccos_one_div_sqrt_two]
    rcases lt_or_eq_of_le hinv_le with hlt | heq
    · exact (Real.arccos_lt_arccos hinvC_ge hlt hinv2_le).le
    · rw [heq]
  linarith

/-- Swapping the endpoints of `admissibleAngleInterval C` for `1 < C ≤ 2` (as printed in Lemma
`st: lemma intervals of angles`, lines 931–933) produces an empty interval `(a, b)` with `b ≤ a`.
-/
theorem paperLemma37_interval_empty {C : ℝ} (hC1 : 1 < C) (hC2 : C ≤ 2) :
    Set.Ioo (2 * Real.pi - Real.arccos (1 / Real.sqrt C))
      (2 * Real.pi - Real.arcsin (1 / Real.sqrt C)) = ∅ := by
  rw [Set.Ioo_eq_empty_iff, not_lt]
  have hr : Real.sqrt C ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hC2
  have hrC : 0 < Real.sqrt C := Real.sqrt_pos.mpr (by linarith)
  have hinv_ge : 1 / Real.sqrt 2 ≤ 1 / Real.sqrt C := one_div_le_one_div_of_le hrC hr
  have harcsin_ge : Real.pi / 4 ≤ Real.arcsin (1 / Real.sqrt C) := by
    rw [← arcsin_one_div_sqrt_two]; exact Real.arcsin_le_arcsin hinv_ge
  have hinv2_ge : -1 ≤ 1 / Real.sqrt 2 := by
    have : 0 ≤ 1 / Real.sqrt 2 := by positivity
    linarith
  have hinvC_le : 1 / Real.sqrt C ≤ 1 := by
    rw [div_le_one hrC, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have harccos_le : Real.arccos (1 / Real.sqrt C) ≤ Real.pi / 4 := by
    rw [← arccos_one_div_sqrt_two]
    rcases lt_or_eq_of_le hinv_ge with hlt | heq
    · exact (Real.arccos_lt_arccos hinv2_ge hlt hinvC_le).le
    · rw [heq]
  linarith

/-- Complete characterization of when `torusParam C1 C2 φ ψ` is strictly stochastic (`∈ (0, 1)^4`)
for `0 < C1`, `0 < C2`, and `(φ, ψ) ∈ [0, 2π]^2` (`Lemma st: lemma intervals of angles`). -/
theorem torusParam_isStrictlyStochastic_iff {C1 C2 φ ψ : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hφ : φ ∈ Set.Icc 0 (2 * Real.pi)) (hψ : ψ ∈ Set.Icc 0 (2 * Real.pi)) :
    IsStrictlyStochastic 1 (torusParam C1 C2 φ ψ) ↔
      (φ, ψ) ∈ admissibleAngleRectangle C1 C2 := by
  rw [isStrictlyStochastic_iff]
  change (∀ i : Fin 4, 0 < torusParam C1 C2 φ ψ i ∧ torusParam C1 C2 φ ψ i < 1) ↔ _
  have hall : (∀ i : Fin 4, 0 < torusParam C1 C2 φ ψ i ∧ torusParam C1 C2 φ ψ i < 1) ↔
      (0 < torusParam C1 C2 φ ψ 0 ∧ torusParam C1 C2 φ ψ 0 < 1 ∧
        0 < torusParam C1 C2 φ ψ 2 ∧ torusParam C1 C2 φ ψ 2 < 1) ∧
      (0 < torusParam C1 C2 φ ψ 1 ∧ torusParam C1 C2 φ ψ 1 < 1 ∧
        0 < torusParam C1 C2 φ ψ 3 ∧ torusParam C1 C2 φ ψ 3 < 1) := by
    constructor
    · intro h; exact ⟨⟨(h 0).1, (h 0).2, (h 2).1, (h 2).2⟩, ⟨(h 1).1, (h 1).2, (h 3).1, (h 3).2⟩⟩
    · rintro ⟨⟨h0a, h0b, h2a, h2b⟩, ⟨h1a, h1b, h3a, h3b⟩⟩
      exact forall_fin4 ⟨h0a, h0b⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩
  rw [hall, torusParam_zero, torusParam_one, torusParam_two, torusParam_three,
    mem_admissibleAngleInterval_iff hC1 hφ, mem_admissibleAngleInterval_iff hC2 hψ,
    admissibleAngleRectangle, Set.mem_prod]

/-- Nonvanishing of the toric denominator `torusDenomG C1 C2 φ ψ` on every admissible angle
rectangle (`main.tex:937`). -/
theorem torusDenomG_ne_zero_of_mem_admissibleAngleRectangle {C1 C2 φ ψ : ℝ}
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hrect : (φ, ψ) ∈ admissibleAngleRectangle C1 C2) :
    torusDenomG C1 C2 φ ψ ≠ 0 := by
  have hφ_sub := admissibleAngleInterval_subset_Ioo C1 hrect.1
  have hψ_sub := admissibleAngleInterval_subset_Ioo C2 hrect.2
  have hφ_icc : φ ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by linarith [hφ_sub.1, Real.pi_pos], hφ_sub.2.le⟩
  have hψ_icc : ψ ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by linarith [hψ_sub.1, Real.pi_pos], hψ_sub.2.le⟩
  have hst : IsStrictlyStochastic 1 (torusParam C1 C2 φ ψ) :=
    (torusParam_isStrictlyStochastic_iff hC1 hC2 hφ_icc hψ_icc).mpr hrect
  have hden := memoryOneDenom_ne_zero hst
  rw [memoryOneDenom_torusParam hC1.le hC2.le] at hden
  exact right_ne_zero_of_mul hden

/-- Concrete interior counterexample to printed Eq. (3.11) (`main.tex:849–850`) at the strictly
stochastic center `p = (1/2, 1/2, 1/2, 1/2)` (`c = 1/2`, `C_1 = C_2 = 1/2`, `φ = ψ = 7π / 4`):
both `paperEq311PhiDot` and `paperEq311PsiDot` disagree with the true reduced angular velocities.
-/
theorem paperEq311_mismatch :
    (7 * Real.pi / 4, 7 * Real.pi / 4) ∈ admissibleAngleRectangle (1 / 2) (1 / 2) ∧
      toricPhiDot (1 / 2) (1 / 2) (1 / 2) (7 * Real.pi / 4) (7 * Real.pi / 4) ≠
        paperEq311PhiDot (1 / 2) (1 / 2) (1 / 2) (7 * Real.pi / 4) (7 * Real.pi / 4) ∧
      toricPsiDot (1 / 2) (1 / 2) (1 / 2) (7 * Real.pi / 4) (7 * Real.pi / 4) ≠
        paperEq311PsiDot (1 / 2) (1 / 2) (1 / 2) (7 * Real.pi / 4) (7 * Real.pi / 4) := by
  have hmem : 7 * Real.pi / 4 ∈ admissibleAngleInterval (1 / 2) := by
    simp only [admissibleAngleInterval, show (1 / 2 : ℝ) ≤ 1 by norm_num, ↓reduceIte, Set.mem_Ioo]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin7 : Real.sin (7 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have h : 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 := by ring
    rw [h, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  have hcos7 : Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have h : 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 := by ring
    rw [h, Real.cos_two_pi_sub, Real.cos_pi_div_four]
  have hr12 : Real.sqrt (1 / 2 : ℝ) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hr2]
  have hr2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hG_val : torusDenomG (1 / 2) (1 / 2) (7 * Real.pi / 4) (7 * Real.pi / 4) = -16 := by
    rw [torusDenomG_def, hsin7, hcos7]
    calc 4 * (Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) +
            -(Real.sqrt 2 / 2) * (-(Real.sqrt 2 / 2) - 2 * (Real.sqrt 2 / 2))) ^ 2 *
          (Real.sqrt (1 / 2) * (Real.sqrt 2 / 2) *
              (Real.sqrt (1 / 2) * (Real.sqrt 2 / 2 - 2 * -(Real.sqrt 2 / 2)) - 2) +
            Real.sqrt (1 / 2) * -(Real.sqrt 2 / 2) *
              (Real.sqrt (1 / 2) * -(Real.sqrt 2 / 2) + 2))
        = (Real.sqrt 2 ^ 2) ^ 2 *
            ((Real.sqrt (1 / 2) * (Real.sqrt 2 / 2)) *
              (3 * (Real.sqrt (1 / 2) * (Real.sqrt 2 / 2)) - 2) -
            (Real.sqrt (1 / 2) * (Real.sqrt 2 / 2)) *
              (2 - (Real.sqrt (1 / 2) * (Real.sqrt 2 / 2)))) * 4 := by ring
      _ = -16 := by rw [hr2sq, hr12]; norm_num
  have hG_ne : torusDenomG (1 / 2) (1 / 2) (7 * Real.pi / 4) (7 * Real.pi / 4) ≠ 0 := by
    rw [hG_val]; norm_num
  have hpsi_val :
      toricPsiDot (1 / 2) (1 / 2) (1 / 2) (7 * Real.pi / 4) (7 * Real.pi / 4) = -1 / 4 := by
    rw [toricPsiDot, memoryOneBracket2_def, hG_val]
    simp only [torusParam_zero, torusParam_one, torusParam_two, torusParam_three, hsin7, hcos7]
    have hmul : Real.sqrt (1 / 2 : ℝ) * -(Real.sqrt 2 / 2) = -(1 / 2) := by linarith [hr12]
    have hr2_eq : Real.sqrt 2 = 2 * Real.sqrt (1 / 2 : ℝ) := by
      have hr2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp [hr2_ne]
      exact hr2sq
    rw [hmul, hr12, hr2_eq]
    have hr12_ne : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hr12_ne]
    ring
  have hphi_rel := toric_eq_repaired_paperEq311 (c := 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hG_ne
  have hsin3 : Real.sin (3 * (7 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [sin_three_mul, hsin7]
    calc 3 * -(Real.sqrt 2 / 2) - 4 * (-(Real.sqrt 2 / 2)) ^ 3
        = Real.sqrt 2 / 2 * (Real.sqrt 2 ^ 2 - 3) := by ring
      _ = -(Real.sqrt 2 / 2) := by rw [hr2sq]; ring
  have hcos3 : Real.cos (3 * (7 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [cos_three_mul, hcos7]
    calc 4 * (Real.sqrt 2 / 2) ^ 3 - 3 * (Real.sqrt 2 / 2)
        = Real.sqrt 2 / 2 * (Real.sqrt 2 ^ 2 - 3) := by ring
      _ = -(Real.sqrt 2 / 2) := by rw [hr2sq]; ring
  have htail_ne :
      8 * Real.sqrt (1 / 2) * Real.cos (7 * Real.pi / 4) ^ 2 *
          ((1 / 2) * Real.cos (7 * Real.pi / 4) - (1 / 2 + 1) * Real.sin (7 * Real.pi / 4)) -
        (1 / 2 - 1) * Real.sqrt (1 / 2) *
          (Real.sin (7 * Real.pi / 4) + Real.sin (3 * (7 * Real.pi / 4)) +
            Real.cos (3 * (7 * Real.pi / 4))) ≠ 0 := by
    rw [hsin7, hcos7, hsin3, hcos3]
    have hval :
        8 * Real.sqrt (1 / 2) * (Real.sqrt 2 / 2) ^ 2 *
            ((1 / 2) * (Real.sqrt 2 / 2) - (1 / 2 + 1) * -(Real.sqrt 2 / 2)) -
          (1 / 2 - 1) * Real.sqrt (1 / 2) *
            (-(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2)) =
          13 / 4 := by
      calc _ = (4 * Real.sqrt 2 ^ 2 - 3 / 2) * (Real.sqrt (1 / 2) * (Real.sqrt 2 / 2)) := by ring
        _ = 13 / 4 := by rw [hr2sq, hr12]; norm_num
    rw [hval]; norm_num
  refine ⟨⟨hmem, hmem⟩, ?_, ?_⟩
  · intro heq
    rw [hphi_rel.1, paperEq311PhiDot, hG_val] at heq
    have hdiv : ∀ a b : ℝ, (Real.cos (7 * Real.pi / 4) * a + b) / ((1 / 2 : ℝ) * -16) =
        Real.cos (7 * Real.pi / 4) / ((1 / 2 : ℝ) * -16) * a + b → b = 0 := fun a b h ↦ by
      have : (Real.cos (7 * Real.pi / 4) * a + b) / ((1 / 2 : ℝ) * -16) =
          Real.cos (7 * Real.pi / 4) / ((1 / 2 : ℝ) * -16) * a + b / (-8) := by ring
      linarith
    exact htail_ne (hdiv _ _ (by simpa only [add_sub_assoc] using heq))
  · intro heq
    have h2 := hphi_rel.2
    rw [hpsi_val] at h2 heq
    linarith

/-! ### Toric equilibrium equations, Lemma 3.8, and Corollary 3.9 (`B = 1`) -/

/-- Exact toric equilibrium equations (`eq: equilibiria tori`, lines 944–950) on
`invariantLevelSet C1 C2` for the paper's standing normalization `B = 1`. -/
def IsToricEquilibrium (c C1 C2 φ ψ : ℝ) : Prop :=
  Real.sqrt C1 * Real.sin φ = Real.sqrt C2 * (-c * Real.sin ψ + c * Real.cos ψ + Real.sin ψ) ∧
    Real.sqrt C1 * Real.cos φ = Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)

/-- Definitional expansion of `IsToricEquilibrium`. -/
theorem isToricEquilibrium_def (c C1 C2 φ ψ : ℝ) :
    IsToricEquilibrium c C1 C2 φ ψ ↔
      Real.sqrt C1 * Real.sin φ =
        Real.sqrt C2 * (-c * Real.sin ψ + c * Real.cos ψ + Real.sin ψ) ∧
      Real.sqrt C1 * Real.cos φ = Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ) := by
  rfl

/-- Equivalence between `IsToricEquilibrium c C1 C2 φ ψ` and `IsInteriorEquilibriumPlane 1 c` at
`torusParam C1 C2 φ ψ` (`main.tex:943–950`). -/
theorem isToricEquilibrium_iff_isInteriorEquilibriumPlane (c C1 C2 φ ψ : ℝ) :
    IsToricEquilibrium c C1 C2 φ ψ ↔
      IsInteriorEquilibriumPlane 1 c (torusParam C1 C2 φ ψ) := by
  rw [isToricEquilibrium_def, isInteriorEquilibriumPlane_def]
  simp only [torusParam_zero, torusParam_one, torusParam_two, torusParam_three, div_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by linarith, by linarith⟩

/-- Inside any admissible angle rectangle, `torusParam C1 C2 φ ψ` is an equilibrium of the
memory-one adaptive dynamics field at `B = 1` (`0 < c < 1`) iff `IsToricEquilibrium c C1 C2 φ ψ`.
-/
theorem adaptiveDynamicsField_torusParam_eq_zero_iff {c C1 C2 φ ψ : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hrect : (φ, ψ) ∈ admissibleAngleRectangle C1 C2) :
    adaptiveDynamicsField 1 (bcPayoffVector 1 c) (torusParam C1 C2 φ ψ) = 0 ↔
      IsToricEquilibrium c C1 C2 φ ψ := by
  have hφ_sub := admissibleAngleInterval_subset_Ioo C1 hrect.1
  have hψ_sub := admissibleAngleInterval_subset_Ioo C2 hrect.2
  have hst : IsStrictlyStochastic 1 (torusParam C1 C2 φ ψ) :=
    (torusParam_isStrictlyStochastic_iff hC1 hC2
      ⟨by linarith [hφ_sub.1, Real.pi_pos], hφ_sub.2.le⟩
      ⟨by linarith [hψ_sub.1, Real.pi_pos], hψ_sub.2.le⟩).mpr hrect
  rw [adaptiveDynamicsField_eq_zero_iff_plane hc.1 hc.2 hst,
    isToricEquilibrium_iff_isInteriorEquilibriumPlane]

/-- Difference of the two toric equilibrium equations (`eq: tori equation 1`, line 954). -/
theorem isToricEquilibrium_sub_eq {c C1 C2 φ ψ : ℝ} (heq : IsToricEquilibrium c C1 C2 φ ψ) :
    Real.sqrt C1 * (Real.sin φ - Real.cos φ) = Real.sqrt C2 * (Real.sin ψ - Real.cos ψ) := by
  rcases heq with ⟨h1, h2⟩
  calc Real.sqrt C1 * (Real.sin φ - Real.cos φ)
      = Real.sqrt C1 * Real.sin φ - Real.sqrt C1 * Real.cos φ := by ring
    _ = Real.sqrt C2 * (-c * Real.sin ψ + c * Real.cos ψ + Real.sin ψ) -
          Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ) := by rw [h1, h2]
    _ = Real.sqrt C2 * (Real.sin ψ - Real.cos ψ) := by ring

private lemma sin_sub_cos_eq_sqrt_two_mul_sin_sub_pi_div_four (x : ℝ) :
    Real.sin x - Real.cos x = Real.sqrt 2 * Real.sin (x - Real.pi / 4) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc Real.sin x - Real.cos x
      = (Real.sqrt 2 ^ 2 / 2) * (Real.sin x - Real.cos x) := by rw [hsq]; ring
    _ = Real.sqrt 2 * (Real.sin x * (Real.sqrt 2 / 2) - Real.cos x * (Real.sqrt 2 / 2)) := by ring
    _ = Real.sqrt 2 * Real.sin (x - Real.pi / 4) := by
        rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Phase-shifted relation `sin(φ - π/4) = √(C2/C1) sin(ψ - π/4)` (`eq: equation 1 tori final form`,
line 960). -/
theorem isToricEquilibrium_sin_sub_pi_div_four {c C1 C2 φ ψ : ℝ} (hC1 : 0 < C1) (hC2 : 0 ≤ C2)
    (heq : IsToricEquilibrium c C1 C2 φ ψ) :
    Real.sin (φ - Real.pi / 4) = Real.sqrt (C2 / C1) * Real.sin (ψ - Real.pi / 4) := by
  have hsub := isToricEquilibrium_sub_eq heq
  rw [sin_sub_cos_eq_sqrt_two_mul_sin_sub_pi_div_four φ,
    sin_sub_cos_eq_sqrt_two_mul_sin_sub_pi_div_four ψ] at hsub
  have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr1 : Real.sqrt C1 ≠ 0 := (Real.sqrt_pos.mpr hC1).ne'
  have hsub' : Real.sqrt C1 * Real.sin (φ - Real.pi / 4) =
      Real.sqrt C2 * Real.sin (ψ - Real.pi / 4) := by
    apply mul_left_cancel₀ hr2; linarith
  rw [Real.sqrt_div hC2, div_mul_eq_mul_div, ← hsub', mul_div_cancel_left₀ _ hr1]

/-- Double-angle relation `2 c^2 C_2 + 2 c C_2 (cos(2ψ) - c sin(2ψ)) - C_1 + C_2 = 0` obtained by
squaring and summing `eq: equilibiria tori` (`main.tex:968`). -/
theorem isToricEquilibrium_double_angle_eq {c C1 C2 φ ψ : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (heq : IsToricEquilibrium c C1 C2 φ ψ) :
    2 * c ^ 2 * C2 + 2 * c * C2 * (Real.cos (2 * ψ) - c * Real.sin (2 * ψ)) - C1 + C2 = 0 := by
  rcases heq with ⟨h1, h2⟩
  have hsq :
      (Real.sqrt C1 * Real.sin φ) ^ 2 + (Real.sqrt C1 * Real.cos φ) ^ 2 =
        (Real.sqrt C2 * (-c * Real.sin ψ + c * Real.cos ψ + Real.sin ψ)) ^ 2 +
          (Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)) ^ 2 := by
    rw [h1, h2]
  have hLHS : (Real.sqrt C1 * Real.sin φ) ^ 2 + (Real.sqrt C1 * Real.cos φ) ^ 2 = C1 := by
    calc (Real.sqrt C1 * Real.sin φ) ^ 2 + (Real.sqrt C1 * Real.cos φ) ^ 2
        = Real.sqrt C1 ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = C1 := by rw [Real.sq_sqrt hC1, Real.sin_sq_add_cos_sq, mul_one]
  rw [hLHS] at hsq
  rw [Real.sin_two_mul, Real.cos_two_mul']
  have hC2_sq : Real.sqrt C2 ^ 2 = C2 := Real.sq_sqrt hC2
  have htrig : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
  calc 2 * c ^ 2 * C2 +
        2 * c * C2 * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2 - c * (2 * Real.sin ψ * Real.cos ψ)) -
        C1 + C2
      = C2 * ((2 * c ^ 2 + 1) * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) +
          2 * c * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2 - 2 * c * Real.sin ψ * Real.cos ψ)) - C1 := by
        rw [htrig]; ring
    _ = Real.sqrt C2 ^ 2 * ((2 * c ^ 2 + 1) * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) +
          2 * c * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2 - 2 * c * Real.sin ψ * Real.cos ψ)) -
        (Real.sqrt C2 * (-c * Real.sin ψ + c * Real.cos ψ + Real.sin ψ)) ^ 2 -
        (Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)) ^ 2 := by
        rw [hC2_sq, hsq]; ring
    _ = 0 := by ring

/-- Exact `sin(2ψ - arccos(c / √(1 + c^2)))` equivalence to the squared-norm condition on `ψ`
(`main.tex:964–976`). -/
theorem sin_two_mul_sub_arccos_eq_iff {c C1 C2 ψ : ℝ} (hc : 0 < c) (hC2 : 0 < C2) :
    Real.sin (2 * ψ - Real.arccos (c / Real.sqrt (1 + c ^ 2))) =
        (C2 + 2 * C2 * c ^ 2 - C1) / (2 * c * Real.sqrt (1 + c ^ 2) * C2) ↔
      (Real.sqrt C2 * (-c * Real.sin ψ + c * Real.cos ψ + Real.sin ψ)) ^ 2 +
        (Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)) ^ 2 = C1 := by
  have hpos : 0 < 1 + c ^ 2 := by positivity
  have hr : 0 < Real.sqrt (1 + c ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (1 + c ^ 2) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt hpos.le
  have hle1 : c / Real.sqrt (1 + c ^ 2) ≤ 1 := by
    rw [div_le_one hr]
    have hsq_le : Real.sqrt (c ^ 2) ≤ Real.sqrt (1 + c ^ 2) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_sq hc.le] at hsq_le
  have hge0 : -1 ≤ c / Real.sqrt (1 + c ^ 2) := by
    have : 0 ≤ c / Real.sqrt (1 + c ^ 2) := div_nonneg hc.le hr.le
    linarith
  have hcos_arc : Real.cos (Real.arccos (c / Real.sqrt (1 + c ^ 2))) =
      c / Real.sqrt (1 + c ^ 2) :=
    Real.cos_arccos hge0 hle1
  have hsin_arc : Real.sin (Real.arccos (c / Real.sqrt (1 + c ^ 2))) =
      1 / Real.sqrt (1 + c ^ 2) := by
    rw [Real.sin_arccos]
    have h1 : 1 - (c / Real.sqrt (1 + c ^ 2)) ^ 2 = (1 / Real.sqrt (1 + c ^ 2)) ^ 2 := by
      field_simp [hr.ne']; nlinarith [hsq]
    rw [h1, Real.sqrt_sq (one_div_nonneg.mpr hr.le)]
  have hC2_sq : Real.sqrt C2 ^ 2 = C2 := Real.sq_sqrt hC2.le
  have htrig : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
  have hident :
      (Real.sqrt C2 * (-c * Real.sin ψ + c * Real.cos ψ + Real.sin ψ)) ^ 2 +
        (Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)) ^ 2 =
      C2 + 2 * C2 * c ^ 2 + 2 * c * C2 * (Real.cos (2 * ψ) - c * Real.sin (2 * ψ)) := by
    rw [Real.sin_two_mul, Real.cos_two_mul']
    calc (Real.sqrt C2 * (-c * Real.sin ψ + c * Real.cos ψ + Real.sin ψ)) ^ 2 +
          (Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)) ^ 2
        = Real.sqrt C2 ^ 2 * ((2 * c ^ 2 + 1) * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) +
            2 * c * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2 - c * (2 * Real.sin ψ * Real.cos ψ))) := by
          ring
      _ = C2 + 2 * C2 * c ^ 2 +
            2 * c * C2 * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2 - c * (2 * Real.sin ψ * Real.cos ψ)) := by
          rw [hC2_sq, htrig]; ring
  rw [Real.sin_sub, hcos_arc, hsin_arc, hident]
  have hden : 2 * c * Real.sqrt (1 + c ^ 2) * C2 ≠ 0 := by positivity
  constructor
  · intro h
    field_simp [hc.ne', hr.ne', hC2.ne'] at h
    linarith
  · intro h
    field_simp [hc.ne', hr.ne', hC2.ne']
    linarith

/-- Phase-shifted `sin(2ψ - arccos(c / √(1 + c^2)))` equation for `ψ` (`main.tex:975–976`). -/
theorem isToricEquilibrium_sin_two_mul_sub_arccos {c C1 C2 φ ψ : ℝ}
    (hc : 0 < c) (hC1 : 0 ≤ C1) (hC2 : 0 < C2) (heq : IsToricEquilibrium c C1 C2 φ ψ) :
    Real.sin (2 * ψ - Real.arccos (c / Real.sqrt (1 + c ^ 2))) =
      (C2 + 2 * C2 * c ^ 2 - C1) / (2 * c * Real.sqrt (1 + c ^ 2) * C2) := by
  rw [sin_two_mul_sub_arccos_eq_iff hc hC2]
  rcases heq with ⟨h1, h2⟩
  rw [← h1, ← h2]
  calc (Real.sqrt C1 * Real.sin φ) ^ 2 + (Real.sqrt C1 * Real.cos φ) ^ 2
      = Real.sqrt C1 ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = C1 := by rw [Real.sq_sqrt hC1, Real.sin_sq_add_cos_sq, mul_one]

private lemma sin_eq_y_branches {x y : ℝ} (hxy : Real.sin x = y) :
    ∃ k : ℤ, x = Real.arcsin y + 2 * Real.pi * k ∨
      x = Real.pi - Real.arcsin y + 2 * Real.pi * k := by
  have hy1 : -1 ≤ y := hxy ▸ Real.neg_one_le_sin x
  have hy2 : y ≤ 1 := hxy ▸ Real.sin_le_one x
  set a := Real.arcsin y
  have hdiff0 : Real.sin x - Real.sin a = 0 := by
    rw [hxy, Real.sin_arcsin hy1 hy2, sub_self]
  rw [Real.sin_sub_sin] at hdiff0
  have hprod0 : Real.sin ((x - a) / 2) = 0 ∨ Real.cos ((x + a) / 2) = 0 := by
    rcases mul_eq_zero.mp hdiff0 with h1 | h2
    · exact Or.inl ((mul_eq_zero.mp h1).resolve_left two_ne_zero)
    · exact Or.inr h2
  rcases hprod0 with hsin0 | hcos0
  · rw [Real.sin_eq_zero_iff] at hsin0
    rcases hsin0 with ⟨k, hk⟩
    exact ⟨k, Or.inl (by dsimp [a] at hk ⊢; linarith)⟩
  · rw [← Real.sin_pi_div_two_sub, Real.sin_eq_zero_iff] at hcos0
    rcases hcos0 with ⟨k, hk⟩
    have hk' : 2 * Real.pi * (k : ℝ) = Real.pi - (x + a) := by
      linarith [mul_comm (k : ℝ) Real.pi]
    exact ⟨-k, Or.inr (by dsimp [a] at hk' ⊢; push_cast; linarith)⟩

private lemma sin_of_branch {x y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hbr : ∃ k : ℤ, x = Real.arcsin y + 2 * Real.pi * k ∨
      x = Real.pi - Real.arcsin y + 2 * Real.pi * k) :
    Real.sin x = y := by
  rcases hbr with ⟨k, hx | hx⟩
  · rw [hx, show Real.arcsin y + 2 * Real.pi * (k : ℝ) =
        Real.arcsin y + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_arcsin hy.1 hy.2]
  · rw [hx, show Real.pi - Real.arcsin y + 2 * Real.pi * (k : ℝ) =
        (Real.pi - Real.arcsin y) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_pi_sub, Real.sin_arcsin hy.1 hy.2]

/-- Explicit integer-indexed branch decomposition (`eq: psi solution` and `eq: value of phi`,
`main.tex:980–1005`) with `[-1, 1]` `arcsin`-domain bounds for every toric equilibrium `(φ, ψ)`. -/
theorem isToricEquilibrium_angles_branch {c C1 C2 φ ψ : ℝ}
    (hc : 0 < c) (hC1 : 0 < C1) (hC2 : 0 < C2) (heq : IsToricEquilibrium c C1 C2 φ ψ) :
    let yψ := (C2 + 2 * C2 * c ^ 2 - C1) / (2 * c * Real.sqrt (1 + c ^ 2) * C2)
    let yφ := Real.sqrt (C2 / C1) * Real.sin (ψ - Real.pi / 4)
    yψ ∈ Set.Icc (-1 : ℝ) 1 ∧ yφ ∈ Set.Icc (-1 : ℝ) 1 ∧
    (∃ k : ℤ,
      ψ = (Real.arcsin yψ + Real.arccos (c / Real.sqrt (1 + c ^ 2))) / 2 + Real.pi * k ∨
      ψ = (-Real.arcsin yψ + Real.arccos (c / Real.sqrt (1 + c ^ 2))) / 2 +
            (2 * (k : ℝ) + 1) / 2 * Real.pi) ∧
    (∃ l : ℤ,
      φ = Real.pi / 4 + Real.arcsin yφ + 2 * Real.pi * l ∨
      φ = Real.pi / 4 - Real.arcsin yφ + Real.pi * (2 * (l : ℝ) + 1)) := by
  have hψ := isToricEquilibrium_sin_two_mul_sub_arccos hc hC1.le hC2 heq
  have hφ := isToricEquilibrium_sin_sub_pi_div_four hC1 hC2.le heq
  refine ⟨⟨hψ ▸ Real.neg_one_le_sin _, hψ ▸ Real.sin_le_one _⟩,
    ⟨hφ ▸ Real.neg_one_le_sin _, hφ ▸ Real.sin_le_one _⟩, ?_, ?_⟩
  · rcases sin_eq_y_branches hψ with ⟨k, hk | hk⟩
    · exact ⟨k, Or.inl (by linarith)⟩
    · exact ⟨k, Or.inr (by linarith)⟩
  · rcases sin_eq_y_branches hφ with ⟨l, hl | hl⟩
    · exact ⟨l, Or.inl (by linarith)⟩
    · exact ⟨l, Or.inr (by linarith)⟩

private lemma reflect_mem_admissibleAngleInterval {C φ : ℝ} (hC : 0 < C)
    (hφ : φ ∈ admissibleAngleInterval C) :
    7 * Real.pi / 2 - φ ∈ admissibleAngleInterval C := by
  have hφ_sub := admissibleAngleInterval_subset_Ioo C hφ
  have hφ_icc : φ ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by linarith [hφ_sub.1, Real.pi_pos], hφ_sub.2.le⟩
  have hmem := (mem_admissibleAngleInterval_iff hC hφ_icc).mpr hφ
  have hφ'_icc : 7 * Real.pi / 2 - φ ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by linarith [hφ_sub.2, Real.pi_pos], by linarith [hφ_sub.1, Real.pi_pos]⟩
  have hsin' : Real.sin (7 * Real.pi / 2 - φ) = -Real.cos φ := by
    have h1 : 7 * Real.pi / 2 - φ = (3 * Real.pi / 2 - φ) + 2 * Real.pi := by ring
    have h2 : 3 * Real.pi / 2 - φ = (Real.pi / 2 - φ) + Real.pi := by ring
    rw [h1, Real.sin_add_two_pi, h2, Real.sin_add_pi, Real.sin_pi_div_two_sub]
  have hcos' : Real.cos (7 * Real.pi / 2 - φ) = -Real.sin φ := by
    have h1 : 7 * Real.pi / 2 - φ = (3 * Real.pi / 2 - φ) + 2 * Real.pi := by ring
    have h2 : 3 * Real.pi / 2 - φ = (Real.pi / 2 - φ) + Real.pi := by ring
    rw [h1, Real.cos_add_two_pi, h2, Real.cos_add_pi, Real.cos_pi_div_two_sub]
  rw [← mem_admissibleAngleInterval_iff hC hφ'_icc, hsin', hcos']
  exact ⟨by linarith [hmem.2.2.2], by linarith [hmem.2.2.1],
    by linarith [hmem.2.1], by linarith [hmem.1]⟩

/-- Lemma 3.8 (`st: lemma wwhen solutions lie in square`, `main.tex:1009–1012`): For `c > 0` and
`C_1, C_2 > 0`, a toric equilibrium exists in `admissibleAngleRectangle C1 C2` if and only if
the `arcsin` arguments lie in `[-1, 1]` and there exist `k, l : ℤ` placing `(φ, ψ)` from
`eq: psi solution` and `eq: value of phi` inside `admissibleAngleRectangle C1 C2`. -/
theorem exists_toricEquilibrium_in_rectangle_iff {c C1 C2 : ℝ}
    (hc : 0 < c) (hC1 : 0 < C1) (hC2 : 0 < C2) :
    (∃ φ ψ, (φ, ψ) ∈ admissibleAngleRectangle C1 C2 ∧ IsToricEquilibrium c C1 C2 φ ψ) ↔
      let yψ := (C2 + 2 * C2 * c ^ 2 - C1) / (2 * c * Real.sqrt (1 + c ^ 2) * C2)
      yψ ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∃ φ ψ, (φ, ψ) ∈ admissibleAngleRectangle C1 C2 ∧
        Real.sqrt (C2 / C1) * Real.sin (ψ - Real.pi / 4) ∈ Set.Icc (-1 : ℝ) 1 ∧
        (∃ k : ℤ,
          ψ = (Real.arcsin yψ + Real.arccos (c / Real.sqrt (1 + c ^ 2))) / 2 + Real.pi * k ∨
          ψ = (-Real.arcsin yψ + Real.arccos (c / Real.sqrt (1 + c ^ 2))) / 2 +
                (2 * (k : ℝ) + 1) / 2 * Real.pi) ∧
        (∃ l : ℤ,
          φ = Real.pi / 4 + Real.arcsin (Real.sqrt (C2 / C1) * Real.sin (ψ - Real.pi / 4)) +
                2 * Real.pi * l ∨
          φ = Real.pi / 4 - Real.arcsin (Real.sqrt (C2 / C1) * Real.sin (ψ - Real.pi / 4)) +
                Real.pi * (2 * (l : ℝ) + 1)) := by
  dsimp only
  constructor
  · rintro ⟨φ, ψ, hrect, heq⟩
    rcases isToricEquilibrium_angles_branch hc hC1 hC2 heq with ⟨hyψ, hyφ, hk, hl⟩
    exact ⟨hyψ, φ, ψ, hrect, hyφ, hk, hl⟩
  · rintro ⟨hyψ, φ, ψ, hrect, hyφ, hk, hl⟩
    have hψ_sin :
        Real.sin (2 * ψ - Real.arccos (c / Real.sqrt (1 + c ^ 2))) =
          (C2 + 2 * C2 * c ^ 2 - C1) / (2 * c * Real.sqrt (1 + c ^ 2) * C2) := by
      apply sin_of_branch hyψ
      rcases hk with ⟨k, h | h⟩
      · exact ⟨k, Or.inl (by linarith)⟩
      · exact ⟨k, Or.inr (by linarith)⟩
    have hφ_sin :
        Real.sin (φ - Real.pi / 4) = Real.sqrt (C2 / C1) * Real.sin (ψ - Real.pi / 4) := by
      apply sin_of_branch hyφ
      rcases hl with ⟨l, h | h⟩
      · exact ⟨l, Or.inl (by linarith)⟩
      · exact ⟨l, Or.inr (by linarith)⟩
    set u1 := Real.sqrt C1 * Real.sin φ
    set u2 := Real.sqrt C1 * Real.cos φ
    set v1 := Real.sqrt C2 * (-c * Real.sin ψ + c * Real.cos ψ + Real.sin ψ)
    set v2 := Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)
    have hsum_sq : u1 ^ 2 + u2 ^ 2 = v1 ^ 2 + v2 ^ 2 := by
      have hv_sq : v1 ^ 2 + v2 ^ 2 = C1 := (sin_two_mul_sub_arccos_eq_iff hc hC2).mp hψ_sin
      have hu_sq : u1 ^ 2 + u2 ^ 2 = C1 := by
        dsimp [u1, u2]
        calc (Real.sqrt C1 * Real.sin φ) ^ 2 + (Real.sqrt C1 * Real.cos φ) ^ 2
            = Real.sqrt C1 ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
          _ = C1 := by rw [Real.sq_sqrt hC1.le, Real.sin_sq_add_cos_sq, mul_one]
      rw [hu_sq, hv_sq]
    have hdiff : u1 - u2 = v1 - v2 := by
      have hr1 : Real.sqrt C1 ≠ 0 := (Real.sqrt_pos.mpr hC1).ne'
      have hmul : Real.sqrt C1 * Real.sin (φ - Real.pi / 4) =
          Real.sqrt C2 * Real.sin (ψ - Real.pi / 4) := by
        rw [hφ_sin, Real.sqrt_div hC2.le]
        field_simp [hr1]
      have h2 := congrArg (Real.sqrt 2 * ·) hmul
      have hL : Real.sqrt 2 * (Real.sqrt C1 * Real.sin (φ - Real.pi / 4)) = u1 - u2 := by
        dsimp [u1, u2]
        calc Real.sqrt 2 * (Real.sqrt C1 * Real.sin (φ - Real.pi / 4))
            = Real.sqrt C1 * (Real.sqrt 2 * Real.sin (φ - Real.pi / 4)) := by ring
          _ = Real.sqrt C1 * (Real.sin φ - Real.cos φ) := by
                rw [← sin_sub_cos_eq_sqrt_two_mul_sin_sub_pi_div_four]
          _ = Real.sqrt C1 * Real.sin φ - Real.sqrt C1 * Real.cos φ := by ring
      have hR : Real.sqrt 2 * (Real.sqrt C2 * Real.sin (ψ - Real.pi / 4)) = v1 - v2 := by
        dsimp [v1, v2]
        calc Real.sqrt 2 * (Real.sqrt C2 * Real.sin (ψ - Real.pi / 4))
            = Real.sqrt C2 * (Real.sqrt 2 * Real.sin (ψ - Real.pi / 4)) := by ring
          _ = Real.sqrt C2 * (Real.sin ψ - Real.cos ψ) := by
                rw [← sin_sub_cos_eq_sqrt_two_mul_sin_sub_pi_div_four]
          _ = _ := by ring
      linarith
    have hprod : (u1 - v1) * (u1 + v2) = 0 := by
      linear_combination (1 / 2 : ℝ) * hsum_sq + (1 / 2 : ℝ) * (u1 + u2 - v1 + v2) * hdiff
    rcases mul_eq_zero.mp hprod with hcase1 | hcase2
    · exact ⟨φ, ψ, hrect, ⟨by linarith, by linarith⟩⟩
    · refine ⟨7 * Real.pi / 2 - φ, ψ,
        ⟨reflect_mem_admissibleAngleInterval hC1 hrect.1, hrect.2⟩, ?_⟩
      have hsin' : Real.sin (7 * Real.pi / 2 - φ) = -Real.cos φ := by
        have h1 : 7 * Real.pi / 2 - φ = (3 * Real.pi / 2 - φ) + 2 * Real.pi := by ring
        have h2 : 3 * Real.pi / 2 - φ = (Real.pi / 2 - φ) + Real.pi := by ring
        rw [h1, Real.sin_add_two_pi, h2, Real.sin_add_pi, Real.sin_pi_div_two_sub]
      have hcos' : Real.cos (7 * Real.pi / 2 - φ) = -Real.sin φ := by
        have h1 : 7 * Real.pi / 2 - φ = (3 * Real.pi / 2 - φ) + 2 * Real.pi := by ring
        have h2 : 3 * Real.pi / 2 - φ = (Real.pi / 2 - φ) + Real.pi := by ring
        rw [h1, Real.cos_add_two_pi, h2, Real.cos_add_pi, Real.cos_pi_div_two_sub]
      rw [isToricEquilibrium_def, hsin', hcos']
      exact ⟨by dsimp [u1, u2, v1, v2] at hdiff hcase2; linarith,
        by dsimp [u1, u2, v1, v2] at hdiff hcase2; linarith⟩

private lemma exists_unique_int_shift {I : Set ℝ} {a step : ℝ} (hstep : 0 < step)
    (hlen : ∀ x ∈ I, ∀ y ∈ I, y - x < step) :
    ∃ k₀ : ℤ, ∀ k : ℤ, a + step * k ∈ I → k = k₀ := by
  by_cases hex : ∃ k₀ : ℤ, a + step * k₀ ∈ I
  · rcases hex with ⟨k₀, hk₀⟩
    refine ⟨k₀, fun k hk ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk1 : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hdiff : step ≤ (a + step * k₀) - (a + step * k) := by nlinarith
      linarith [hlen _ hk _ hk₀]
    · have hk1 : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hdiff : step ≤ (a + step * k) - (a + step * k₀) := by nlinarith
      linarith [hlen _ hk₀ _ hk]
  · push Not at hex
    exact ⟨0, fun k hk ↦ False.elim (hex k hk)⟩

/-- Corollary 3.9 (`main.tex:1015–1020`): For any `c > 0` and any `C_1, C_2 > 0`, there are at most
four toric equilibria `(φ, ψ)` inside `admissibleAngleRectangle C1 C2`. -/
theorem toricEquilibria_ncard_le_four {c C1 C2 : ℝ} (hc : 0 < c) (hC1 : 0 < C1) (hC2 : 0 < C2) :
    let E := {p ∈ admissibleAngleRectangle C1 C2 | IsToricEquilibrium c C1 C2 p.1 p.2}
    E.Finite ∧ E.ncard ≤ 4 := by
  intro E
  set I1 := admissibleAngleInterval C1
  set I2 := admissibleAngleInterval C2
  have hlen1 : ∀ x ∈ I1, ∀ y ∈ I1, y - x < 2 * Real.pi := fun x hx y hy ↦ by
    have hx' := admissibleAngleInterval_subset_Ioo C1 hx
    have hy' := admissibleAngleInterval_subset_Ioo C1 hy
    linarith [hx'.1, hy'.2, Real.pi_pos]
  have hlen2 : ∀ x ∈ I2, ∀ y ∈ I2, y - x < Real.pi := fun x hx y hy ↦ by
    have hx' := admissibleAngleInterval_subset_Ioo C2 hx
    have hy' := admissibleAngleInterval_subset_Ioo C2 hy
    linarith [hx'.1, hy'.2, Real.pi_pos]
  set yψ := (C2 + 2 * C2 * c ^ 2 - C1) / (2 * c * Real.sqrt (1 + c ^ 2) * C2)
  set α := Real.arccos (c / Real.sqrt (1 + c ^ 2))
  set a1 := (Real.arcsin yψ + α) / 2
  set a2 := (-Real.arcsin yψ + α) / 2 + Real.pi / 2
  obtain ⟨k₁, hk₁⟩ := exists_unique_int_shift (a := a1) Real.pi_pos hlen2
  obtain ⟨k₂, hk₂⟩ := exists_unique_int_shift (a := a2) Real.pi_pos hlen2
  let ψ₁ := a1 + Real.pi * k₁
  let ψ₂ := a2 + Real.pi * k₂
  let z (ψ : ℝ) : ℝ := Real.arcsin (Real.sqrt (C2 / C1) * Real.sin (ψ - Real.pi / 4))
  let l₁ (ψ : ℝ) : ℤ :=
    Classical.choose (exists_unique_int_shift (a := Real.pi / 4 + z ψ) (by positivity) hlen1)
  let l₂ (ψ : ℝ) : ℤ :=
    Classical.choose (exists_unique_int_shift (a := 5 * Real.pi / 4 - z ψ) (by positivity) hlen1)
  let φ₁ (ψ : ℝ) : ℝ := Real.pi / 4 + z ψ + 2 * Real.pi * l₁ ψ
  let φ₂ (ψ : ℝ) : ℝ := 5 * Real.pi / 4 - z ψ + 2 * Real.pi * l₂ ψ
  let F : Finset (ℝ × ℝ) := {(φ₁ ψ₁, ψ₁), (φ₂ ψ₁, ψ₁), (φ₁ ψ₂, ψ₂), (φ₂ ψ₂, ψ₂)}
  have hE_sub : E ⊆ (F : Set (ℝ × ℝ)) := by
    rintro ⟨φ, ψ⟩ ⟨⟨hφI, hψI⟩, heq⟩
    obtain ⟨_, _, ⟨k, hk1 | hk2⟩, ⟨l, hl1 | hl2⟩⟩ :=
      isToricEquilibrium_angles_branch hc hC1 hC2 heq
    · have hψ_eq : ψ = a1 + Real.pi * k := by dsimp [a1, yψ, α]; linarith
      have hk_eq : k = k₁ := hk₁ k (hψ_eq ▸ hψI)
      have hψ1 : ψ = ψ₁ := by dsimp [ψ₁]; rw [← hk_eq]; exact hψ_eq
      have hφ_eq : φ = Real.pi / 4 + z ψ + 2 * Real.pi * l := by dsimp [z]; linarith
      have hl_eq : l = l₁ ψ :=
        Classical.choose_spec
          (exists_unique_int_shift (a := Real.pi / 4 + z ψ) (by positivity) hlen1)
          l (hφ_eq ▸ hφI)
      have hφ1 : φ = φ₁ ψ := by dsimp [φ₁]; rw [← hl_eq]; exact hφ_eq
      simp [F, hψ1, hφ1]
    · have hψ_eq : ψ = a1 + Real.pi * k := by dsimp [a1, yψ, α]; linarith
      have hk_eq : k = k₁ := hk₁ k (hψ_eq ▸ hψI)
      have hψ1 : ψ = ψ₁ := by dsimp [ψ₁]; rw [← hk_eq]; exact hψ_eq
      have hφ_eq : φ = 5 * Real.pi / 4 - z ψ + 2 * Real.pi * l := by dsimp [z]; linarith
      have hl_eq : l = l₂ ψ :=
        Classical.choose_spec
          (exists_unique_int_shift (a := 5 * Real.pi / 4 - z ψ) (by positivity) hlen1)
          l (hφ_eq ▸ hφI)
      have hφ2 : φ = φ₂ ψ := by dsimp [φ₂]; rw [← hl_eq]; exact hφ_eq
      simp [F, hψ1, hφ2]
    · have hψ_eq : ψ = a2 + Real.pi * k := by dsimp [a2, yψ, α]; linarith
      have hk_eq : k = k₂ := hk₂ k (hψ_eq ▸ hψI)
      have hψ2 : ψ = ψ₂ := by dsimp [ψ₂]; rw [← hk_eq]; exact hψ_eq
      have hφ_eq : φ = Real.pi / 4 + z ψ + 2 * Real.pi * l := by dsimp [z]; linarith
      have hl_eq : l = l₁ ψ :=
        Classical.choose_spec
          (exists_unique_int_shift (a := Real.pi / 4 + z ψ) (by positivity) hlen1)
          l (hφ_eq ▸ hφI)
      have hφ1 : φ = φ₁ ψ := by dsimp [φ₁]; rw [← hl_eq]; exact hφ_eq
      simp [F, hψ2, hφ1]
    · have hψ_eq : ψ = a2 + Real.pi * k := by dsimp [a2, yψ, α]; linarith
      have hk_eq : k = k₂ := hk₂ k (hψ_eq ▸ hψI)
      have hψ2 : ψ = ψ₂ := by dsimp [ψ₂]; rw [← hk_eq]; exact hψ_eq
      have hφ_eq : φ = 5 * Real.pi / 4 - z ψ + 2 * Real.pi * l := by dsimp [z]; linarith
      have hl_eq : l = l₂ ψ :=
        Classical.choose_spec
          (exists_unique_int_shift (a := 5 * Real.pi / 4 - z ψ) (by positivity) hlen1)
          l (hφ_eq ▸ hφI)
      have hφ2 : φ = φ₂ ψ := by dsimp [φ₂]; rw [← hl_eq]; exact hφ_eq
      simp [F, hψ2, hφ2]
  have hF_card : F.card ≤ 4 := by
    dsimp [F]
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)
  refine ⟨F.finite_toSet.subset hE_sub, ?_⟩
  calc E.ncard ≤ (F : Set (ℝ × ℝ)).ncard := Set.ncard_le_ncard hE_sub F.finite_toSet
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ 4 := hF_card

end

end Papers.arxiv_2601_18671
