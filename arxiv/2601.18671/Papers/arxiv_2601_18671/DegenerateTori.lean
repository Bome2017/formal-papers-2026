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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2601_18671.ToricDynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Desingularized Toric Dynamics and Slow-Fast Aperiodicity on Almost Degenerate Tori

Formalization of Subsection 3.1.2 (*Degenerate Tori*, Eq. (3.19) and Lemma 3.11) of Balabanova,
Duong, and Hilbe (`arXiv:2601.18671v1`) under standard Lean axioms, under the standing
normalization `B = 1` and `c ∈ (0, 1)`.

## Main declarations

* `desingToricPhiDot`, `desingToricPsiDot`, `desingToric_eq_mul_toric`,
  `desingToricPhiDot_eq_paperEq319`, `desingToricPsiDot_eq_paperEq319`: Common-multiplier
  desingularization of `(toricPhiDot, toricPsiDot)` by `(1 / 4) * C_1 * C_2 * G` matching
  `eq: desingularised toric` (`Eq. (3.19)`, `main.tex:1040–1048`) verbatim.
* `fastPhiG1`, `fastPhiG2`, `desingToricPhiDot_fast_decomp`, `slowDriftF1`, `slowDriftF2`,
  `desingToricPsiDot_slow_fast_decomp`, `fastPsiG1`, `fastPsiG2`,
  `desingToricPsiDot_fast_decomp`, `slowDriftPhiH1`, `slowDriftPhiH2`,
  `desingToricPhiDot_slow_fast_decomp`: Exact fast-slow decompositions for both `C_1 → 0` and
  `C_2 → 0`.
* `intervalIntegral_slowDriftF1`, `intervalIntegral_slowDriftPhiH1`,
  `intervalIntegral_slowDriftF1_pos_of_mem_admissibleAngleInterval`,
  `intervalIntegral_slowDriftPhiH1_pos_of_mem_admissibleAngleInterval`,
  `exists_mem_Ioo_slowDriftIntegral_ne_zero`: Exact `2π`-averages of the leading slow drifts and
  positivity on admissible fourth-quadrant intervals (`main.tex:1106–1121`).
* `desingToric_not_periodic_small_C1`, `desingToric_not_periodic_small_C1_fourthQuadrant`,
  `desingToric_not_periodic_small_C2`, `desingToric_not_periodic_small_C2_fourthQuadrant`:
  Genuine 2D `T^2`-aperiodicity of actual trajectories `(φ(t), ψ(t))` of `(desingToricPhiDot,
  desingToricPsiDot)` on almost degenerate tori (`0 < C_1 ≪ C_2` and `0 < C_2 ≪ C_1`, Lemma 3.11).

## Source correspondence

* Desingularized toric ODEs (`eq: desingularised toric`, Eq. (3.19), `main.tex:1033–1051`):
  `desingToricPhiDot`, `desingToricPsiDot`, `desingToric_eq_mul_toric`,
  `desingToricPhiDot_eq_paperEq319`, `desingToricPsiDot_eq_paperEq319`.
* Slow-fast decompositions and averaging (Lemma 3.11, `main.tex:1052–1121`):
  `desingToricPhiDot_fast_decomp`, `desingToricPsiDot_slow_fast_decomp`,
  `desingToricPsiDot_fast_decomp`, `desingToricPhiDot_slow_fast_decomp`,
  `intervalIntegral_slowDriftF1`, `intervalIntegral_slowDriftPhiH1`,
  `desingToric_not_periodic_small_C1`, `desingToric_not_periodic_small_C1_fourthQuadrant`,
  `desingToric_not_periodic_small_C2`, `desingToric_not_periodic_small_C2_fourthQuadrant`.
-/

namespace Papers.arxiv_2601_18671

public section

/-! ### Desingularized system Eq. (3.19) and exact slow-fast decompositions -/

/-- Desingularized angular velocity `\dot{φ}` obtained by multiplying `(toricPhiDot, toricPsiDot)`
by the shared scalar factor `(1 / 4) * C_1 * C_2 * G` (`eq: desingularised toric`, Eq. (3.19),
`main.tex:1044`). -/
noncomputable def desingToricPhiDot (c C1 C2 φ ψ : ℝ) : ℝ :=
  Real.sqrt C2 * Real.cos ψ * memoryOneBracket13 1 c (torusParam C1 C2 φ ψ)

/-- Desingularized angular velocity `\dot{ψ}` obtained by multiplying `(toricPhiDot, toricPsiDot)`
by the shared scalar factor `(1 / 4) * C_1 * C_2 * G` (`eq: desingularised toric`, Eq. (3.19),
`main.tex:1045`). -/
noncomputable def desingToricPsiDot (c C1 C2 φ ψ : ℝ) : ℝ :=
  -(Real.sqrt C1 * Real.sin φ * memoryOneBracket2 1 c (torusParam C1 C2 φ ψ))

/-- Common-multiplier desingularization: multiplying BOTH `toricPhiDot` and `toricPsiDot` by the
same scalar `(1 / 4) * C_1 * C_2 * G` yields `(desingToricPhiDot, desingToricPsiDot)` away from
`G = 0` (`main.tex:1037`). -/
theorem desingToric_eq_mul_toric {c C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    {φ ψ : ℝ} (hG : torusDenomG C1 C2 φ ψ ≠ 0) :
    desingToricPhiDot c C1 C2 φ ψ =
        ((1 / 4) * C1 * C2 * torusDenomG C1 C2 φ ψ) * toricPhiDot c C1 C2 φ ψ ∧
      desingToricPsiDot c C1 C2 φ ψ =
        ((1 / 4) * C1 * C2 * torusDenomG C1 C2 φ ψ) * toricPsiDot c C1 C2 φ ψ := by
  have hr1 : Real.sqrt C1 ≠ 0 := (Real.sqrt_pos.mpr hC1).ne'
  have hr2 : Real.sqrt C2 ≠ 0 := (Real.sqrt_pos.mpr hC2).ne'
  have hC1_sq : Real.sqrt C1 ^ 2 = C1 := Real.sq_sqrt hC1.le
  have hC2_sq : Real.sqrt C2 ^ 2 = C2 := Real.sq_sqrt hC2.le
  refine ⟨?_, ?_⟩
  · rw [desingToricPhiDot, toricPhiDot_def]
    field_simp [hC1.ne', hr2, hG]; rw [hC2_sq]; ring
  · rw [desingToricPsiDot, toricPsiDot_def]
    field_simp [hC2.ne', hr1, hG]; rw [hC1_sq]; ring

/-- Verbatim agreement of `desingToricPhiDot` with the first equation of Eq. (3.19)
(`eq: desingularised toric`, `main.tex:1044`) for `0 ≤ C_2`. -/
theorem desingToricPhiDot_eq_paperEq319 {c C1 C2 : ℝ} (hC2 : 0 ≤ C2) (φ ψ : ℝ) :
    desingToricPhiDot c C1 C2 φ ψ =
      (1 / 2) * C2 * Real.cos ψ *
        (2 * Real.sqrt C1 * Real.cos φ *
            (Real.sin ψ * (-c + Real.sqrt C2 * Real.sin ψ + 1) +
              Real.cos ψ * (2 * c - (1 - 2 * c) * Real.sqrt C2 * Real.sin ψ) -
              c * Real.sqrt C2) +
          Real.sqrt C1 * Real.sin φ *
            (-(2 * c + 1) * Real.sqrt C2 * Real.sin (2 * ψ) + (2 * c + 1) * Real.sqrt C2 +
              2 * (c + 1) * Real.sin ψ - 4 * (c + 1) * Real.cos ψ +
              Real.sqrt C2 * Real.cos (2 * ψ)) +
          (1 - c) * Real.sqrt C2 * (Real.sin (2 * ψ) + Real.cos (2 * ψ) - 1)) := by
  rw [desingToricPhiDot, memoryOneBracket13_def]
  simp only [torusParam_zero, torusParam_one, torusParam_two, torusParam_three]
  rw [Real.sin_two_mul, Real.cos_two_mul']
  have hC2_sq : C2 = Real.sqrt C2 ^ 2 := (Real.sq_sqrt hC2).symm
  generalize hr2 : Real.sqrt C2 = r2 at hC2_sq ⊢
  rw [hC2_sq]
  linear_combination
    (r2 ^ 3 * Real.cos ψ *
      (Real.sqrt C1 * ((c + 1 / 2) * Real.sin φ - c * Real.cos φ) + (c - 1) / 2)) *
      Real.sin_sq_add_cos_sq ψ

/-- Verbatim agreement of `desingToricPsiDot` with the second equation of Eq. (3.19)
(`eq: desingularised toric`, `main.tex:1045`) for `0 ≤ C_1`. -/
theorem desingToricPsiDot_eq_paperEq319 {c C1 C2 : ℝ} (hC1 : 0 ≤ C1) (φ ψ : ℝ) :
    desingToricPsiDot c C1 C2 φ ψ =
      -(Real.sqrt C1 * Real.sin φ) *
        (-C1 * Real.cos φ ^ 2 * (Real.sqrt C2 * ((1 - c) * Real.sin ψ + c * Real.cos ψ) - c + 1) +
          C1 * Real.sin φ * Real.cos φ *
            (Real.sqrt C2 * ((1 - 2 * c) * Real.sin ψ + (2 * c + 1) * Real.cos ψ) - c + 1) +
          Real.sqrt C1 * Real.sqrt C2 * Real.cos φ * ((1 - c) * Real.sin ψ + (c + 1) * Real.cos ψ) -
          Real.sqrt C1 * Real.sqrt C2 * Real.sin φ * (Real.sqrt C1 * Real.sin φ + 2) *
            ((c + 1) * Real.cos ψ - c * Real.sin ψ)) := by
  rw [desingToricPsiDot, memoryOneBracket2_def]
  simp only [torusParam_zero, torusParam_one, torusParam_two, torusParam_three]
  have hC1_sq : C1 = Real.sqrt C1 ^ 2 := (Real.sq_sqrt hC1).symm
  generalize hr1 : Real.sqrt C1 = r1 at hC1_sq ⊢
  rw [hC1_sq]
  ring

/-- At `C_1 = 0`, the desingularized `\dot{ψ}` component vanishes identically (`main.tex:1052`). -/
theorem desingToricPsiDot_zero_left (c C2 φ ψ : ℝ) : desingToricPsiDot c 0 C2 φ ψ = 0 := by
  simp [desingToricPsiDot]

/-- At `C_2 = 0`, the desingularized `\dot{φ}` component vanishes identically (`main.tex:1119`). -/
theorem desingToricPhiDot_zero_right (c C1 φ ψ : ℝ) : desingToricPhiDot c C1 0 φ ψ = 0 := by
  simp [desingToricPhiDot]

/-- Leading `O(1)` fast velocity `G_1(ψ, C_2)` in `desingToricPhiDot` at `C_1 = 0`
(`main.tex:1058`). -/
noncomputable def fastPhiG1 (c C2 ψ : ℝ) : ℝ :=
  C2 * Real.sqrt C2 * (1 - c) * Real.cos ψ * Real.sin ψ * (Real.cos ψ - Real.sin ψ)

/-- Subleading `O(√C_1)` fast-velocity perturbation `G_2(φ, ψ, C_2)` in `desingToricPhiDot` as
`C_1 → 0` (`main.tex:1058`). -/
noncomputable def fastPhiG2 (c C2 φ ψ : ℝ) : ℝ :=
  (1 / 2) * C2 * Real.cos ψ *
    (2 * Real.cos φ *
        (Real.sin ψ * (-c + Real.sqrt C2 * Real.sin ψ + 1) +
          Real.cos ψ * (2 * c - (1 - 2 * c) * Real.sqrt C2 * Real.sin ψ) - c * Real.sqrt C2) +
      Real.sin φ *
        (-(2 * c + 1) * Real.sqrt C2 * Real.sin (2 * ψ) + (2 * c + 1) * Real.sqrt C2 +
          2 * (c + 1) * Real.sin ψ - 4 * (c + 1) * Real.cos ψ +
          Real.sqrt C2 * Real.cos (2 * ψ)))

/-- Exact `C_1 → 0` fast-velocity decomposition
`\dot{φ} = fastPhiG1 c C2 ψ + √C_1 * fastPhiG2 c C2 φ ψ` (`main.tex:1058`) for `0 ≤ C_2`. -/
theorem desingToricPhiDot_fast_decomp {c C1 C2 : ℝ} (hC2 : 0 ≤ C2) (φ ψ : ℝ) :
    desingToricPhiDot c C1 C2 φ ψ = fastPhiG1 c C2 ψ + Real.sqrt C1 * fastPhiG2 c C2 φ ψ := by
  rw [desingToricPhiDot_eq_paperEq319 hC2, fastPhiG1, fastPhiG2, Real.sin_two_mul,
    Real.cos_two_mul']
  linear_combination
    ((1 / 2) * C2 * Real.sqrt C2 * (1 - c) * Real.cos ψ) * Real.sin_sq_add_cos_sq ψ

/-- Evaluation of `desingToricPhiDot` at `C_1 = 0` equals `fastPhiG1 c C2 ψ` for `0 ≤ C_2`. -/
theorem desingToricPhiDot_zero_left {c C2 : ℝ} (hC2 : 0 ≤ C2) (φ ψ : ℝ) :
    desingToricPhiDot c 0 C2 φ ψ = fastPhiG1 c C2 ψ := by
  rw [desingToricPhiDot_fast_decomp hC2, Real.sqrt_zero, zero_mul, add_zero]

/-- Leading `O(C_1)` slow-drift coefficient `F_1(φ, ψ, C_2)` in `desingToricPsiDot` as `C_1 → 0`,
matching `F(φ, ψ)` in Lemma 3.11 (`main.tex:1059, 1109`) verbatim. -/
noncomputable def slowDriftF1 (C2 c φ ψ : ℝ) : ℝ :=
  -Real.sin φ *
    (Real.sqrt C2 * Real.cos φ * ((1 - c) * Real.sin ψ + (c + 1) * Real.cos ψ) -
      2 * Real.sqrt C2 * Real.sin φ * ((c + 1) * Real.cos ψ - c * Real.sin ψ))

/-- Subleading `O(C_1^{3/2})` coefficient `F_2(φ, ψ, C_2)` in `desingToricPsiDot` as `C_1 → 0`
(`main.tex:1059`). -/
noncomputable def slowDriftF2 (C2 c φ ψ : ℝ) : ℝ :=
  -Real.sin φ *
    (-Real.cos φ ^ 2 * (Real.sqrt C2 * ((1 - c) * Real.sin ψ + c * Real.cos ψ) - c + 1) +
      Real.sin φ * Real.cos φ *
        (Real.sqrt C2 * ((1 - 2 * c) * Real.sin ψ + (2 * c + 1) * Real.cos ψ) - c + 1) -
      Real.sqrt C2 * Real.sin φ ^ 2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ))

/-- Exact slow-fast decomposition
`\dot{ψ} = C_1 (F_1(φ, ψ, C_2) + √C_1 F_2(φ, ψ, C_2))` (`main.tex:1055–1060`) for `0 ≤ C_1`. -/
theorem desingToricPsiDot_slow_fast_decomp {c C1 C2 : ℝ} (hC1 : 0 ≤ C1) (φ ψ : ℝ) :
    desingToricPsiDot c C1 C2 φ ψ =
      C1 * (slowDriftF1 C2 c φ ψ + Real.sqrt C1 * slowDriftF2 C2 c φ ψ) := by
  rw [desingToricPsiDot_eq_paperEq319 hC1, slowDriftF1, slowDriftF2]
  have hC1_sq : C1 = Real.sqrt C1 ^ 2 := (Real.sq_sqrt hC1).symm
  generalize hr1 : Real.sqrt C1 = r1 at hC1_sq ⊢
  rw [hC1_sq]
  ring

/-- Leading `O(1)` fast velocity in `desingToricPsiDot` at `C_2 = 0` (`main.tex:1119–1121`). -/
noncomputable def fastPsiG1 (c C1 φ : ℝ) : ℝ :=
  C1 * Real.sqrt C1 * (1 - c) * Real.sin φ * Real.cos φ * (Real.cos φ - Real.sin φ)

/-- Subleading `O(√C_2)` fast-velocity perturbation in `desingToricPsiDot` as `C_2 → 0`
(`main.tex:1119–1121`). -/
noncomputable def fastPsiG2 (c C1 φ ψ : ℝ) : ℝ :=
  -(Real.sqrt C1 * Real.sin φ) *
    (-C1 * Real.cos φ ^ 2 * ((1 - c) * Real.sin ψ + c * Real.cos ψ) +
      C1 * Real.sin φ * Real.cos φ * ((1 - 2 * c) * Real.sin ψ + (2 * c + 1) * Real.cos ψ) +
      Real.sqrt C1 * Real.cos φ * ((1 - c) * Real.sin ψ + (c + 1) * Real.cos ψ) -
      Real.sqrt C1 * Real.sin φ * (Real.sqrt C1 * Real.sin φ + 2) *
        ((c + 1) * Real.cos ψ - c * Real.sin ψ))

/-- Exact `C_2 → 0` fast-velocity decomposition
`\dot{ψ} = fastPsiG1 c C1 φ + √C_2 * fastPsiG2 c C1 φ ψ` (`main.tex:1119–1121`) for `0 ≤ C_1`. -/
theorem desingToricPsiDot_fast_decomp {c C1 C2 : ℝ} (hC1 : 0 ≤ C1) (φ ψ : ℝ) :
    desingToricPsiDot c C1 C2 φ ψ = fastPsiG1 c C1 φ + Real.sqrt C2 * fastPsiG2 c C1 φ ψ := by
  rw [desingToricPsiDot_eq_paperEq319 hC1, fastPsiG1, fastPsiG2]
  ring

/-- Evaluation of `desingToricPsiDot` at `C_2 = 0` equals `fastPsiG1 c C1 φ` for `0 ≤ C_1`. -/
theorem desingToricPsiDot_zero_right {c C1 : ℝ} (hC1 : 0 ≤ C1) (φ ψ : ℝ) :
    desingToricPsiDot c C1 0 φ ψ = fastPsiG1 c C1 φ := by
  rw [desingToricPsiDot_fast_decomp hC1, Real.sqrt_zero, zero_mul, add_zero]

/-- Leading `O(C_2)` slow-drift coefficient `H_1(φ, ψ, C_1)` in `desingToricPhiDot` as `C_2 → 0`
(`main.tex:1119–1121`). -/
noncomputable def slowDriftPhiH1 (C1 c φ ψ : ℝ) : ℝ :=
  Real.sqrt C1 * Real.cos ψ *
    (Real.cos φ * ((1 - c) * Real.sin ψ + 2 * c * Real.cos ψ) +
      Real.sin φ * ((c + 1) * Real.sin ψ - 2 * (c + 1) * Real.cos ψ))

/-- Subleading `O(C_2^{3/2})` coefficient `H_2(φ, ψ, C_1)` in `desingToricPhiDot` as `C_2 → 0`
(`main.tex:1119–1121`). -/
noncomputable def slowDriftPhiH2 (C1 c φ ψ : ℝ) : ℝ :=
  (1 / 2) * Real.cos ψ *
    (2 * Real.sqrt C1 * Real.cos φ *
        (Real.sin ψ ^ 2 - (1 - 2 * c) * Real.cos ψ * Real.sin ψ - c) +
      Real.sqrt C1 * Real.sin φ *
        (-(2 * c + 1) * Real.sin (2 * ψ) + (2 * c + 1) + Real.cos (2 * ψ)) +
      (1 - c) * (Real.sin (2 * ψ) + Real.cos (2 * ψ) - 1))

/-- Analogous `C_2 → 0` slow-fast decomposition
`\dot{φ} = C_2 (H_1(φ, ψ, C_1) + √C_2 H_2(φ, ψ, C_1))` (`main.tex:1119–1121`) for `0 ≤ C_2`. -/
theorem desingToricPhiDot_slow_fast_decomp {c C1 C2 : ℝ} (hC2 : 0 ≤ C2) (φ ψ : ℝ) :
    desingToricPhiDot c C1 C2 φ ψ =
      C2 * (slowDriftPhiH1 C1 c φ ψ + Real.sqrt C2 * slowDriftPhiH2 C1 c φ ψ) := by
  rw [desingToricPhiDot_eq_paperEq319 hC2, slowDriftPhiH1, slowDriftPhiH2]
  ring

/-! ### Exact `2π`-averaging integrals and fourth-quadrant signs -/

private lemma hasDerivAt_sin_cos_antideriv (A B φ : ℝ) :
    HasDerivAt
      (fun u ↦ -(1 / 2) * A * Real.sin u ^ 2 + B * (u - Real.sin u * Real.cos u))
      (-Real.sin φ * (A * Real.cos φ - 2 * B * Real.sin φ)) φ := by
  have hs := Real.hasDerivAt_sin φ
  have hc := Real.hasDerivAt_cos φ
  have hsq : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin φ * Real.cos φ) φ := by
    convert hs.mul hs using 1
    · ext x; simp [sq]
    · ring
  have hd := (hsq.const_mul (-(1 / 2) * A)).add (((hasDerivAt_id φ).sub (hs.mul hc)).const_mul B)
  have hg : -(1 / 2) * A * (2 * Real.sin φ * Real.cos φ) +
      B * (1 - (Real.cos φ * Real.cos φ + Real.sin φ * -Real.sin φ)) =
      -Real.sin φ * (A * Real.cos φ - 2 * B * Real.sin φ) := by
    linear_combination -B * Real.sin_sq_add_cos_sq φ
  exact hg ▸ hd

private lemma hasDerivAt_cos_sin_antideriv (A B ψ : ℝ) :
    HasDerivAt
      (fun u ↦ (1 / 2) * A * Real.sin u ^ 2 + B * (u + Real.sin u * Real.cos u))
      (Real.cos ψ * (A * Real.sin ψ + 2 * B * Real.cos ψ)) ψ := by
  have hs := Real.hasDerivAt_sin ψ
  have hc := Real.hasDerivAt_cos ψ
  have hsq : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin ψ * Real.cos ψ) ψ := by
    convert hs.mul hs using 1
    · ext x; simp [sq]
    · ring
  have hd := (hsq.const_mul ((1 / 2) * A)).add (((hasDerivAt_id ψ).add (hs.mul hc)).const_mul B)
  have hg : (1 / 2) * A * (2 * Real.sin ψ * Real.cos ψ) +
      B * (1 + (Real.cos ψ * Real.cos ψ + Real.sin ψ * -Real.sin ψ)) =
      Real.cos ψ * (A * Real.sin ψ + 2 * B * Real.cos ψ) := by
    linear_combination -B * Real.sin_sq_add_cos_sq ψ
  exact hg ▸ hd

private lemma intervalIntegral_sin_cos_comb (A B : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), -Real.sin φ * (A * Real.cos φ - 2 * B * Real.sin φ) =
      2 * Real.pi * B := by
  have hint : IntervalIntegrable
      (fun φ ↦ -Real.sin φ * (A * Real.cos φ - 2 * B * Real.sin φ)) MeasureTheory.volume 0
      (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ ↦ hasDerivAt_sin_cos_antideriv A B φ) hint]
  simp [Real.sin_two_pi, Real.cos_two_pi]; ring

private lemma intervalIntegral_cos_sin_comb (A B : ℝ) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ * (A * Real.sin ψ + 2 * B * Real.cos ψ) =
      2 * Real.pi * B := by
  have hint : IntervalIntegrable
      (fun ψ ↦ Real.cos ψ * (A * Real.sin ψ + 2 * B * Real.cos ψ)) MeasureTheory.volume 0
      (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ψ _ ↦ hasDerivAt_cos_sin_antideriv A B ψ) hint]
  simp [Real.sin_two_pi, Real.cos_two_pi]; ring

private lemma sin_neg_cos_pos_of_mem_fourthQuadrant {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi)) :
    Real.sin θ < 0 ∧ 0 < Real.cos θ := by
  have h1 : θ - 2 * Real.pi ∈ Set.Ioo (-(Real.pi / 2)) 0 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsin : Real.sin θ < 0 := by
    rw [show θ = (θ - 2 * Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt h1.2 (by linarith [h1.1, Real.pi_pos])
  have hcos : 0 < Real.cos θ := by
    rw [show θ = (θ - 2 * Real.pi) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨h1.1, by linarith [h1.2, Real.pi_pos]⟩
  exact ⟨hsin, hcos⟩

/-- Lemma 3.11 (`main.tex:1114`): Averaging the exact `O(C_1)` slow-drift coefficient `slowDriftF1`
over `φ ∈ [0, 2π]` yields `2π √C_2 ((c + 1) cos ψ - c sin ψ)`. -/
theorem intervalIntegral_slowDriftF1 (C2 c ψ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), slowDriftF1 C2 c φ ψ =
      2 * Real.pi * Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ) := by
  have heq : (fun φ ↦ slowDriftF1 C2 c φ ψ) =
      fun φ ↦ -Real.sin φ *
        ((Real.sqrt C2 * ((1 - c) * Real.sin ψ + (c + 1) * Real.cos ψ)) * Real.cos φ -
          2 * (Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)) * Real.sin φ) := by
    ext φ; simp only [slowDriftF1]; ring
  rw [heq, intervalIntegral_sin_cos_comb]
  ring

/-- Analogous `C_2 → 0` average (`main.tex:1119–1121`): averaging `slowDriftPhiH1` over
`ψ ∈ [0, 2π]` yields `2π √C_1 (c cos φ - (c + 1) sin φ)`. -/
theorem intervalIntegral_slowDriftPhiH1 (C1 c φ : ℝ) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), slowDriftPhiH1 C1 c φ ψ =
      2 * Real.pi * Real.sqrt C1 * (c * Real.cos φ - (c + 1) * Real.sin φ) := by
  have heq : (fun ψ ↦ slowDriftPhiH1 C1 c φ ψ) =
      fun ψ ↦ Real.cos ψ *
        ((Real.sqrt C1 * ((1 - c) * Real.cos φ + (c + 1) * Real.sin φ)) * Real.sin ψ +
          2 * (Real.sqrt C1 * (c * Real.cos φ - (c + 1) * Real.sin φ)) * Real.cos ψ) := by
    ext ψ; simp only [slowDriftPhiH1]; ring
  rw [heq, intervalIntegral_cos_sin_comb]
  ring

/-- Strict positivity of the `φ`-averaged slow drift `∫_0^{2π} slowDriftF1` at every angle `ψ` in
the admissible interval `admissibleAngleInterval C2` (for `c > 0`, `C_2 > 0`). -/
theorem intervalIntegral_slowDriftF1_pos_of_mem_admissibleAngleInterval {C2 c ψ : ℝ}
    (hC2 : 0 < C2) (hc : 0 < c) (hψ : ψ ∈ admissibleAngleInterval C2) :
    0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), slowDriftF1 C2 c φ ψ := by
  rcases sin_neg_cos_pos_of_mem_fourthQuadrant (admissibleAngleInterval_subset_Ioo C2 hψ) with
    ⟨hsin, hcos⟩
  rw [intervalIntegral_slowDriftF1]
  have hfac : 0 < 2 * Real.pi * Real.sqrt C2 := by positivity
  have hlin : 0 < (c + 1) * Real.cos ψ - c * Real.sin ψ := by nlinarith
  exact mul_pos hfac hlin

/-- Strict positivity of the `ψ`-averaged slow drift `∫_0^{2π} slowDriftPhiH1` at every angle `φ`
in the admissible interval `admissibleAngleInterval C1` (for `c > 0`, `C_1 > 0`). -/
theorem intervalIntegral_slowDriftPhiH1_pos_of_mem_admissibleAngleInterval {C1 c φ : ℝ}
    (hC1 : 0 < C1) (hc : 0 < c) (hφ : φ ∈ admissibleAngleInterval C1) :
    0 < ∫ ψ in (0 : ℝ)..(2 * Real.pi), slowDriftPhiH1 C1 c φ ψ := by
  rcases sin_neg_cos_pos_of_mem_fourthQuadrant (admissibleAngleInterval_subset_Ioo C1 hφ) with
    ⟨hsin, hcos⟩
  rw [intervalIntegral_slowDriftPhiH1]
  have hfac : 0 < 2 * Real.pi * Real.sqrt C1 := by positivity
  have hlin : 0 < c * Real.cos φ - (c + 1) * Real.sin φ := by nlinarith
  exact mul_pos hfac hlin

/-- On every non-empty open interval `Set.Ioo α β` (`α < β`), there exists `ψ ∈ Set.Ioo α β`
where the averaged slow drift is nonzero (`Lemma 3.11`, `main.tex:1116`). -/
theorem exists_mem_Ioo_slowDriftIntegral_ne_zero {C2 c α β : ℝ} (hC2 : 0 < C2) (hc : 0 < c)
    (hαβ : α < β) :
    ∃ ψ ∈ Set.Ioo α β, ∫ φ in (0 : ℝ)..(2 * Real.pi), slowDriftF1 C2 c φ ψ ≠ 0 := by
  let ψ₁ := (α + β) / 2
  have hψ₁ : ψ₁ ∈ Set.Ioo α β := ⟨by dsimp [ψ₁]; linarith, by dsimp [ψ₁]; linarith⟩
  have hne_of : ∀ {ψ : ℝ}, (c + 1) * Real.cos ψ ≠ c * Real.sin ψ →
      ∫ φ in (0 : ℝ)..(2 * Real.pi), slowDriftF1 C2 c φ ψ ≠ 0 := fun {ψ} hne ↦ by
    rw [intervalIntegral_slowDriftF1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Real.sqrt_pos.mpr hC2).ne') (sub_ne_zero.mpr hne)
  by_cases h1 : (c + 1) * Real.cos ψ₁ = c * Real.sin ψ₁
  · let δ := min ((β - ψ₁) / 2) 1
    have hδ_pos : 0 < δ := lt_min (by linarith [hψ₁.2]) zero_lt_one
    have hδ_lt_pi : δ < Real.pi := by linarith [min_le_right ((β - ψ₁) / 2) 1, Real.two_le_pi]
    let ψ₂ := ψ₁ + δ
    have hψ₂ : ψ₂ ∈ Set.Ioo α β :=
      ⟨by linarith [hψ₁.1], by linarith [min_le_left ((β - ψ₁) / 2) 1, hψ₁.2]⟩
    have hsinδ : Real.sin δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi).ne'
    have hortho_ne : (c + 1) * Real.sin ψ₁ + c * Real.cos ψ₁ ≠ 0 := by
      intro h0
      have hsq_sum :
          ((c + 1) * Real.cos ψ₁ - c * Real.sin ψ₁) ^ 2 +
            ((c + 1) * Real.sin ψ₁ + c * Real.cos ψ₁) ^ 2 =
            ((c + 1) ^ 2 + c ^ 2) * (Real.sin ψ₁ ^ 2 + Real.cos ψ₁ ^ 2) := by ring
      rw [h1, h0, sub_self, Real.sin_sq_add_cos_sq, mul_one] at hsq_sum
      nlinarith [sq_pos_of_pos hc, sq_pos_of_pos (by linarith : 0 < c + 1)]
    have hne : (c + 1) * Real.cos ψ₂ ≠ c * Real.sin ψ₂ := by
      intro h2
      have hexp :
          (c + 1) * Real.cos ψ₂ - c * Real.sin ψ₂ =
            Real.cos δ * ((c + 1) * Real.cos ψ₁ - c * Real.sin ψ₁) -
              Real.sin δ * ((c + 1) * Real.sin ψ₁ + c * Real.cos ψ₁) := by
        dsimp [ψ₂]; rw [Real.cos_add, Real.sin_add]; ring
      rw [h2, sub_self, h1, sub_self, mul_zero, zero_sub] at hexp
      rcases mul_eq_zero.mp (neg_eq_zero.mp hexp.symm) with hsin0 | hortho0
      · exact hsinδ hsin0
      · exact hortho_ne hortho0
    exact ⟨ψ₂, hψ₂, hne_of hne⟩
  · exact ⟨ψ₁, hψ₁, hne_of h1⟩

/-! ### Genuine 2D slow-fast averaging and `T^2`-aperiodicity (Lemma 3.11) -/

private lemma exists_sign_bounds_of_continuousOn_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hne : ∀ y ∈ Set.Icc a b, f y ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      (∀ y ∈ Set.Icc a b, m ≤ σ * f y) ∧ (∀ y ∈ Set.Icc a b, |f y| ≤ M) := by
  have hne_icc : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have habs_cont : ContinuousOn (fun y ↦ |f y|) (Set.Icc a b) :=
    continuous_abs.comp_continuousOn hf
  obtain ⟨ymin, hymin_mem, hymin⟩ := isCompact_Icc.exists_isMinOn hne_icc habs_cont
  obtain ⟨ymax, hymax_mem, hymax⟩ := isCompact_Icc.exists_isMaxOn hne_icc habs_cont
  have hm_pos : 0 < |f ymin| := abs_pos.mpr (hne ymin hymin_mem)
  have hM_pos : 0 < |f ymax| := abs_pos.mpr (hne ymax hymax_mem)
  have hsign : (∀ y ∈ Set.Icc a b, 0 < f y) ∨ (∀ y ∈ Set.Icc a b, f y < 0) := by
    by_cases ha : 0 < f a
    · left; intro y hy
      by_contra hle; push Not at hle
      have hlt : f y < 0 := lt_of_le_of_ne hle (hne y hy)
      have h0mem : (0 : ℝ) ∈ Set.Icc (f y) (f a) := ⟨hlt.le, ha.le⟩
      have hsub : Set.Icc a y ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hy.2
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hy.1 (hf.mono hsub) h0mem
      exact hne z (hsub hz) hfz
    · right; intro y hy
      have ha_lt : f a < 0 := lt_of_le_of_ne (not_lt.mp ha) (hne a (Set.left_mem_Icc.mpr hab))
      by_contra hge; push Not at hge
      have hgt : 0 < f y := lt_of_le_of_ne hge (hne y hy).symm
      have h0mem : (0 : ℝ) ∈ Set.Icc (f a) (f y) := ⟨ha_lt.le, hgt.le⟩
      have hsub : Set.Icc a y ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hy.2
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hy.1 (hf.mono hsub) h0mem
      exact hne z (hsub hz) hfz
  rcases hsign with hpos | hneg
  · refine ⟨1, Or.inl rfl, |f ymin|, |f ymax|, hm_pos, hM_pos, fun y hy ↦ ?_, fun y hy ↦ hymax hy⟩
    rw [one_mul, ← abs_of_pos (hpos y hy)]; exact hymin hy
  · refine ⟨-1, Or.inr rfl, |f ymin|, |f ymax|, hm_pos, hM_pos, fun y hy ↦ ?_, fun y hy ↦ hymax hy⟩
    rw [neg_one_mul, ← abs_of_neg (hneg y hy)]; exact hymin hy

private lemma slowFast_not_periodic_on_band {a b : ℝ}
    {G1 : ℝ → ℝ} {G2 F1 F2 Φ : ℝ → ℝ → ℝ} {Fbar : ℝ → ℝ}
    {σG σF mG M_G1 M_G2 M_F1 M_F2 L_G1 L_F1 mF : ℝ}
    (hσG : σG = 1 ∨ σG = -1) (hσF : σF = 1 ∨ σF = -1)
    (hmG : 0 < mG) (hMG1 : 0 < M_G1) (hMG2 : 0 ≤ M_G2) (hMF1 : 0 ≤ M_F1) (hMF2 : 0 ≤ M_F2)
    (hLG1 : 0 ≤ L_G1) (hLF1 : 0 ≤ L_F1) (hmF : 0 < mF)
    (hG1_lo : ∀ y ∈ Set.Icc a b, mG ≤ σG * G1 y)
    (hG1_hi : ∀ y ∈ Set.Icc a b, |G1 y| ≤ M_G1)
    (hG2_bd : ∀ x, ∀ y ∈ Set.Icc a b, |G2 x y| ≤ M_G2)
    (hF1_bd : ∀ x, ∀ y ∈ Set.Icc a b, |F1 x y| ≤ M_F1)
    (hF2_bd : ∀ x, ∀ y ∈ Set.Icc a b, |F2 x y| ≤ M_F2)
    (hG1_lip : ∀ y₁ ∈ Set.Icc a b, ∀ y₂ ∈ Set.Icc a b, |G1 y₁ - G1 y₂| ≤ L_G1 * |y₁ - y₂|)
    (hF1_lip : ∀ x, ∀ y₁ ∈ Set.Icc a b, ∀ y₂ ∈ Set.Icc a b,
      |F1 x y₁ - F1 x y₂| ≤ L_F1 * |y₁ - y₂|)
    (hΦ_deriv : ∀ x y, HasDerivAt (fun u ↦ Φ u y) (F1 x y) x)
    (hΦ_period : ∀ x y, Φ (x + 2 * Real.pi) y - Φ x y = Fbar y)
    (hFbar_lo : ∀ y ∈ Set.Icc a b, mF ≤ σF * Fbar y) :
    ∃ ε > 0, ∀ {e : ℝ}, e ∈ Set.Ioo 0 ε →
      ∀ {t₀ T : ℝ}, 0 < T →
      ∀ {x y : ℝ → ℝ},
        (∀ t ∈ Set.Icc t₀ (t₀ + T), y t ∈ Set.Icc a b) →
        (∀ t ∈ Set.Icc t₀ (t₀ + T),
          HasDerivWithinAt x (G1 (y t) + Real.sqrt e * G2 (x t) (y t))
            (Set.Icc t₀ (t₀ + T)) t) →
        (∀ t ∈ Set.Icc t₀ (t₀ + T),
          HasDerivWithinAt y (e * (F1 (x t) (y t) + Real.sqrt e * F2 (x t) (y t)))
            (Set.Icc t₀ (t₀ + T)) t) →
        ¬ (∃ m : ℤ, x (t₀ + T) = x t₀ + 2 * Real.pi * m ∧ y (t₀ + T) = y t₀) := by
  have hσG_sq : σG * σG = 1 := by rcases hσG with rfl | rfl <;> norm_num
  have hσG_abs : |σG| = 1 := by rcases hσG with rfl | rfl <;> norm_num
  have hσF_abs : |σF| = 1 := by rcases hσF with rfl | rfl <;> norm_num
  let MF : ℝ := M_F1 + M_F2
  let K : ℝ := (4 * Real.pi * MF * L_F1) / mG + M_F2 +
    (4 * Real.pi * MF * M_F1 * L_G1) / mG ^ 2 + (M_F1 * M_G2) / mG + 1
  have hMF_nn : 0 ≤ MF := add_nonneg hMF1 hMF2
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ (4 * Real.pi * MF * L_F1) / mG := by positivity
    have h2 : 0 ≤ (4 * Real.pi * MF * M_F1 * L_G1) / mG ^ 2 := by positivity
    have h3 : 0 ≤ (M_F1 * M_G2) / mG := by positivity
    dsimp [K]; linarith
  let δ : ℝ := min (min 1 (mG / (2 * (M_G2 + 1)))) (mF * mG / (8 * Real.pi * K * M_G1))
  have hδ_pos : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  refine ⟨δ ^ 2, sq_pos_of_pos hδ_pos, ?_⟩
  intro e he t₀ T hT x y hy_mem hx_ode hy_ode ⟨m, hxm, hym⟩
  have he_pos : 0 < e := he.1
  have hse_pos : 0 < Real.sqrt e := Real.sqrt_pos.mpr he_pos
  have hse_lt : Real.sqrt e < δ := by
    calc Real.sqrt e < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt he_pos.le he.2
      _ = δ := Real.sqrt_sq hδ_pos.le
  have hse_le1 : Real.sqrt e ≤ 1 := hse_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he_le_se : e ≤ Real.sqrt e := by
    calc e = Real.sqrt e * Real.sqrt e := (Real.mul_self_sqrt he_pos.le).symm
      _ ≤ Real.sqrt e * 1 := mul_le_mul_of_nonneg_left hse_le1 hse_pos.le
      _ = Real.sqrt e := mul_one _
  have hse_G2 : Real.sqrt e * M_G2 ≤ mG / 2 := by
    have h1 : δ ≤ mG / (2 * (M_G2 + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : Real.sqrt e * (M_G2 + 1) ≤ mG / 2 := by
      have hmul := mul_le_mul_of_nonneg_right (hse_lt.le.trans h1) (by linarith : 0 ≤ M_G2 + 1)
      have hsimp : mG / (2 * (M_G2 + 1)) * (M_G2 + 1) = mG / 2 := by
        field_simp [show M_G2 + 1 ≠ 0 by linarith]
      linarith
    nlinarith
  have hse_err : (4 * Real.pi * K / mG) * Real.sqrt e < mF / M_G1 := by
    have h1 : δ ≤ mF * mG / (8 * Real.pi * K * M_G1) := min_le_right _ _
    have h2 : Real.sqrt e < mF * mG / (8 * Real.pi * K * M_G1) := lt_of_lt_of_le hse_lt h1
    have hmul := mul_lt_mul_of_pos_left h2 (show 0 < 4 * Real.pi * K / mG by positivity)
    have hsimp : 4 * Real.pi * K / mG * (mF * mG / (8 * Real.pi * K * M_G1)) =
        mF / (2 * M_G1) := by
      field_simp [hmG.ne', hK_pos.ne', hMG1.ne', Real.pi_ne_zero]; ring
    rw [hsimp] at hmul
    have hhalf : mF / (2 * M_G1) < mF / M_G1 := by
      rw [div_lt_div_iff₀ (by positivity) hMG1]; nlinarith
    exact lt_trans hmul hhalf
  have hmem_nhds : ∀ {u}, u ∈ Set.Ioo t₀ (t₀ + T) → Set.Icc t₀ (t₀ + T) ∈ nhds u := fun hu ↦
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) Set.Ioo_subset_Icc_self
  have hx_cont : ContinuousOn x (Set.Icc t₀ (t₀ + T)) := fun t ht ↦ (hx_ode t ht).continuousWithinAt
  have hy_cont : ContinuousOn y (Set.Icc t₀ (t₀ + T)) := fun t ht ↦ (hy_ode t ht).continuousWithinAt
  let X : ℝ → ℝ := fun t ↦ σG * x t
  have hX_cont : ContinuousOn X (Set.Icc t₀ (t₀ + T)) := hx_cont.const_mul σG
  have hX_deriv_lo : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      mG / 2 ≤ σG * (G1 (y t) + Real.sqrt e * G2 (x t) (y t)) := fun t ht ↦ by
    have h1 := hG1_lo (y t) (hy_mem t ht)
    have h2 : |σG * (Real.sqrt e * G2 (x t) (y t))| ≤ Real.sqrt e * M_G2 := by
      rw [abs_mul, hσG_abs, one_mul, abs_mul, abs_of_pos hse_pos]
      exact mul_le_mul_of_nonneg_left (hG2_bd (x t) (y t) (hy_mem t ht)) hse_pos.le
    have h3 : -(Real.sqrt e * M_G2) ≤ σG * (Real.sqrt e * G2 (x t) (y t)) :=
      (abs_le.mp h2).1
    linarith [show σG * (G1 (y t) + Real.sqrt e * G2 (x t) (y t)) =
      σG * G1 (y t) + σG * (Real.sqrt e * G2 (x t) (y t)) by ring]
  have hX_slope : ∀ {u v : ℝ}, u ∈ Set.Icc t₀ (t₀ + T) → v ∈ Set.Icc t₀ (t₀ + T) → u < v →
      (mG / 2) * (v - u) ≤ X v - X u := by
    intro u v hu hv huv
    have hsub_icc : Set.Icc u v ⊆ Set.Icc t₀ (t₀ + T) := Set.Icc_subset_Icc hu.1 hv.2
    have hdiff : ∀ t ∈ Set.Ioo u v,
        HasDerivAt X (σG * (G1 (y t) + Real.sqrt e * G2 (x t) (y t))) t := fun t ht ↦ by
      have ht_oo : t ∈ Set.Ioo t₀ (t₀ + T) := ⟨lt_of_le_of_lt hu.1 ht.1, lt_of_lt_of_le ht.2 hv.2⟩
      exact ((hx_ode t (Set.Ioo_subset_Icc_self ht_oo)).hasDerivAt (hmem_nhds ht_oo)).const_mul σG
    obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope X _ huv (hX_cont.mono hsub_icc) hdiff
    have hlo := hX_deriv_lo ξ (hsub_icc (Set.Ioo_subset_Icc_self hξ_oo))
    have hpos : 0 < v - u := sub_pos.mpr huv
    rw [hξ_eq] at hlo
    exact (le_div_iff₀ hpos).mp hlo
  have hX_mono : StrictMonoOn X (Set.Icc t₀ (t₀ + T)) := fun u hu v hv huv ↦ by
    have h := hX_slope hu hv huv
    have : 0 < (mG / 2) * (v - u) := mul_pos (half_pos hmG) (sub_pos.mpr huv)
    linarith
  have hXT_pos : 0 < X (t₀ + T) - X t₀ := by
    have h := hX_slope (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
      (by linarith)
    have : 0 < (mG / 2) * (t₀ + T - t₀) := by
      rw [add_sub_cancel_left]; exact mul_pos (half_pos hmG) hT
    linarith
  have hXT_eq : X (t₀ + T) - X t₀ = 2 * Real.pi * (σG * (m : ℝ)) := by
    dsimp [X]; rw [hxm]; ring
  have hσGm_pos : 0 < σG * (m : ℝ) := by
    rw [hXT_eq] at hXT_pos
    exact pos_of_mul_pos_right hXT_pos (by positivity)
  have hex_n : ∃ n : ℕ, 0 < n ∧ X (t₀ + T) = X t₀ + 2 * Real.pi * (n : ℝ) := by
    rcases hσG with h1 | h1
    · rw [h1, one_mul] at hσGm_pos hXT_eq
      have hm_pos : (0 : ℤ) < m := Int.cast_pos.mp hσGm_pos
      refine ⟨m.toNat, by omega, ?_⟩
      have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
      rw [hcast]; linarith
    · rw [h1] at hσGm_pos hXT_eq
      have hm_neg : (0 : ℤ) < -m := by
        have : (0 : ℝ) < ((-m : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_pos.mp this
      refine ⟨(-m).toNat, by omega, ?_⟩
      have hcast : (((-m).toNat : ℕ) : ℝ) = (-m : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hm_neg.le
      rw [hcast]; linarith
  obtain ⟨n, hn_pos, hXn⟩ := hex_n
  have hex_s : ∀ j : ℕ, j ≤ n →
      ∃ s ∈ Set.Icc t₀ (t₀ + T), X s = X t₀ + 2 * Real.pi * (j : ℝ) := fun j hj ↦ by
    have hval : X t₀ + 2 * Real.pi * (j : ℝ) ∈ Set.Icc (X t₀) (X (t₀ + T)) := by
      have h2pij : 0 ≤ 2 * Real.pi * (j : ℝ) := by positivity
      refine ⟨by linarith, ?_⟩
      rw [hXn]
      have hjr : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
      nlinarith [Real.pi_pos]
    exact intermediate_value_Icc (by linarith) hX_cont hval
  let s : ℕ → ℝ := fun j ↦
    if hj : j = 0 then t₀
    else if hj' : j = n then t₀ + T
    else if hle : j ≤ n then Classical.choose (hex_s j hle) else t₀
  have hs_mem : ∀ j ≤ n, s j ∈ Set.Icc t₀ (t₀ + T) := fun j hj ↦ by
    dsimp [s]
    split_ifs with h0 hn
    · exact Set.left_mem_Icc.mpr (by linarith)
    · exact Set.right_mem_Icc.mpr (by linarith)
    · exact (Classical.choose_spec (hex_s j hj)).1
  have hs_val : ∀ j ≤ n, X (s j) = X t₀ + 2 * Real.pi * (j : ℝ) := fun j hj ↦ by
    dsimp [s]
    split_ifs with h0 hn
    · subst h0; simp
    · subst hn; exact hXn
    · exact (Classical.choose_spec (hex_s j hj)).2
  have hs_step : ∀ j < n, 0 < σF * (y (s (j + 1)) - y (s j)) := by
    intro j hj
    have hj_le : j ≤ n := hj.le
    have hj1_le : j + 1 ≤ n := hj
    have hsj_mem := hs_mem j hj_le
    have hsj1_mem := hs_mem (j + 1) hj1_le
    have hX_diff : X (s (j + 1)) - X (s j) = 2 * Real.pi := by
      rw [hs_val (j + 1) hj1_le, hs_val j hj_le]; push_cast; ring
    have hs_lt : s j < s (j + 1) := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · linarith [hX_mono hsj1_mem hsj_mem hlt, Real.pi_pos]
      · rw [heq, sub_self] at hX_diff; linarith [Real.pi_pos]
    have hΔs_le : s (j + 1) - s j ≤ 4 * Real.pi / mG := by
      have hlo := hX_slope hsj_mem hsj1_mem hs_lt
      rw [hX_diff] at hlo
      rw [le_div_iff₀ hmG]; linarith
    have hy_osc : ∀ t ∈ Set.Icc (s j) (s (j + 1)),
        |y t - y (s j)| ≤ e * MF * (4 * Real.pi / mG) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · rw [sub_self, abs_zero]; positivity
      · have hsub : Set.Icc (s j) t ⊆ Set.Icc t₀ (t₀ + T) :=
          Set.Icc_subset_Icc hsj_mem.1 (ht.2.trans hsj1_mem.2)
        have hdiff_y : ∀ τ ∈ Set.Ioo (s j) t,
            HasDerivAt y (e * (F1 (x τ) (y τ) + Real.sqrt e * F2 (x τ) (y τ))) τ := fun τ hτ ↦ by
          have hτ_oo : τ ∈ Set.Ioo t₀ (t₀ + T) :=
            ⟨lt_of_le_of_lt hsj_mem.1 hτ.1, lt_of_lt_of_le (lt_of_lt_of_le hτ.2 ht.2) hsj1_mem.2⟩
          exact (hy_ode τ (Set.Ioo_subset_Icc_self hτ_oo)).hasDerivAt (hmem_nhds hτ_oo)
        obtain ⟨ξ, hξ_oo, hξ_eq⟩ :=
          exists_hasDerivAt_eq_slope y _ hlt (hy_cont.mono hsub) hdiff_y
        have hξ_mem : ξ ∈ Set.Icc t₀ (t₀ + T) := hsub (Set.Ioo_subset_Icc_self hξ_oo)
        have hy_diff_eq : y t - y (s j) =
            e * (F1 (x ξ) (y ξ) + Real.sqrt e * F2 (x ξ) (y ξ)) * (t - s j) := by
          have hne_ts : t - s j ≠ 0 := (sub_pos.mpr hlt).ne'
          exact ((eq_div_iff hne_ts).mp hξ_eq).symm
        have hF_bd : |F1 (x ξ) (y ξ) + Real.sqrt e * F2 (x ξ) (y ξ)| ≤ MF := by
          calc |F1 (x ξ) (y ξ) + Real.sqrt e * F2 (x ξ) (y ξ)|
              ≤ |F1 (x ξ) (y ξ)| + |Real.sqrt e * F2 (x ξ) (y ξ)| := abs_add_le _ _
            _ = |F1 (x ξ) (y ξ)| + Real.sqrt e * |F2 (x ξ) (y ξ)| := by
                rw [abs_mul, abs_of_pos hse_pos]
            _ ≤ M_F1 + 1 * M_F2 := add_le_add (hF1_bd _ _ (hy_mem ξ hξ_mem))
                (mul_le_mul hse_le1 (hF2_bd _ _ (hy_mem ξ hξ_mem)) (abs_nonneg _) zero_le_one)
            _ = MF := by dsimp [MF]; ring
        rw [hy_diff_eq, abs_mul, abs_mul, abs_of_pos he_pos, abs_of_pos (sub_pos.mpr hlt)]
        calc e * |F1 (x ξ) (y ξ) + Real.sqrt e * F2 (x ξ) (y ξ)| * (t - s j)
            ≤ e * MF * (s (j + 1) - s j) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hF_bd he_pos.le) (by linarith [ht.2])
                (sub_nonneg.mpr ht.1) (by positivity)
          _ ≤ e * MF * (4 * Real.pi / mG) :=
              mul_le_mul_of_nonneg_left hΔs_le (by positivity)
    let yj := y (s j)
    have hyj_mem : yj ∈ Set.Icc a b := hy_mem (s j) hsj_mem
    have hG1j_lo : mG ≤ σG * G1 yj := hG1_lo yj hyj_mem
    have hG1j_pos : 0 < σG * G1 yj := lt_of_lt_of_le hmG hG1j_lo
    have hG1j_abs : mG ≤ |G1 yj| := by
      have : |G1 yj| = |σG * G1 yj| := by rw [abs_mul, hσG_abs, one_mul]
      rw [this, abs_of_pos hG1j_pos]; exact hG1j_lo
    have hG1j_ne : G1 yj ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hG1j_pos; exact lt_irrefl 0 hG1j_pos
    let h : ℝ → ℝ := fun t ↦ y t - (e / G1 yj) * Φ (x t) yj
    have hsub_step : Set.Icc (s j) (s (j + 1)) ⊆ Set.Icc t₀ (t₀ + T) :=
      Set.Icc_subset_Icc hsj_mem.1 hsj1_mem.2
    have h_cont : ContinuousOn h (Set.Icc (s j) (s (j + 1))) := by
      have hΦ_cont : Continuous (fun u ↦ Φ u yj) :=
        continuous_iff_continuousAt.mpr fun u ↦ (hΦ_deriv u yj).continuousAt
      exact (hy_cont.mono hsub_step).sub
        ((hΦ_cont.comp_continuousOn (hx_cont.mono hsub_step)).const_mul (e / G1 yj))
    have h_deriv : ∀ τ ∈ Set.Ioo (s j) (s (j + 1)),
        HasDerivAt h
          (e * (F1 (x τ) (y τ) + Real.sqrt e * F2 (x τ) (y τ)) -
            (e / G1 yj) * (F1 (x τ) yj * (G1 (y τ) + Real.sqrt e * G2 (x τ) (y τ)))) τ := by
      intro τ hτ
      have hτ_oo : τ ∈ Set.Ioo t₀ (t₀ + T) :=
        ⟨lt_of_le_of_lt hsj_mem.1 hτ.1, lt_of_lt_of_le hτ.2 hsj1_mem.2⟩
      have hx_at := (hx_ode τ (Set.Ioo_subset_Icc_self hτ_oo)).hasDerivAt (hmem_nhds hτ_oo)
      have hy_at := (hy_ode τ (Set.Ioo_subset_Icc_self hτ_oo)).hasDerivAt (hmem_nhds hτ_oo)
      exact hy_at.sub (((hΦ_deriv (x τ) yj).comp τ hx_at).const_mul (e / G1 yj))
    obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope h _ hs_lt h_cont h_deriv
    have hξ_step : ξ ∈ Set.Icc (s j) (s (j + 1)) := Set.Ioo_subset_Icc_self hξ_oo
    have hξ_mem : ξ ∈ Set.Icc t₀ (t₀ + T) := hsub_step hξ_step
    have hξ_ymem : y ξ ∈ Set.Icc a b := hy_mem ξ hξ_mem
    have hξ_osc := hy_osc ξ hξ_step
    have hξ_deriv_bd :
        |e * (F1 (x ξ) (y ξ) + Real.sqrt e * F2 (x ξ) (y ξ)) -
          (e / G1 yj) * (F1 (x ξ) yj * (G1 (y ξ) + Real.sqrt e * G2 (x ξ) (y ξ)))| ≤
          K * e * Real.sqrt e := by
      have hdecomp :
          e * (F1 (x ξ) (y ξ) + Real.sqrt e * F2 (x ξ) (y ξ)) -
            (e / G1 yj) * (F1 (x ξ) yj * (G1 (y ξ) + Real.sqrt e * G2 (x ξ) (y ξ))) =
            (e * (F1 (x ξ) (y ξ) - F1 (x ξ) yj) + e * Real.sqrt e * F2 (x ξ) (y ξ)) +
            (-(e / G1 yj) * F1 (x ξ) yj * (G1 (y ξ) - G1 yj) +
              -(e / G1 yj) * F1 (x ξ) yj * (Real.sqrt e * G2 (x ξ) (y ξ))) := by
        field_simp [hG1j_ne]; ring
      rw [hdecomp]
      have hinv_le : |G1 yj|⁻¹ ≤ mG⁻¹ := inv_anti₀ hmG hG1j_abs
      have ht1 : |e * (F1 (x ξ) (y ξ) - F1 (x ξ) yj)| ≤
          (4 * Real.pi * MF * L_F1) / mG * e * Real.sqrt e := by
        rw [abs_mul, abs_of_pos he_pos]
        have h1 := hF1_lip (x ξ) (y ξ) hξ_ymem yj hyj_mem
        calc e * |F1 (x ξ) (y ξ) - F1 (x ξ) yj|
            ≤ e * (L_F1 * (e * MF * (4 * Real.pi / mG))) :=
              mul_le_mul_of_nonneg_left
                (h1.trans (mul_le_mul_of_nonneg_left hξ_osc hLF1)) he_pos.le
          _ = (4 * Real.pi * MF * L_F1) / mG * e * e := by ring
          _ ≤ (4 * Real.pi * MF * L_F1) / mG * e * Real.sqrt e :=
              mul_le_mul_of_nonneg_left he_le_se (by positivity)
      have ht2 : |e * Real.sqrt e * F2 (x ξ) (y ξ)| ≤ M_F2 * e * Real.sqrt e := by
        rw [abs_mul, abs_of_pos (mul_pos he_pos hse_pos)]
        calc e * Real.sqrt e * |F2 (x ξ) (y ξ)|
            ≤ e * Real.sqrt e * M_F2 :=
              mul_le_mul_of_nonneg_left (hF2_bd _ _ hξ_ymem) (mul_pos he_pos hse_pos).le
          _ = M_F2 * e * Real.sqrt e := by ring
      have ht3 : |-(e / G1 yj) * F1 (x ξ) yj * (G1 (y ξ) - G1 yj)| ≤
          (4 * Real.pi * MF * M_F1 * L_G1) / mG ^ 2 * e * Real.sqrt e := by
        rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos he_pos]
        have h1 := hG1_lip (y ξ) hξ_ymem yj hyj_mem
        have h2 := hF1_bd (x ξ) yj hyj_mem
        have hdiv : e / |G1 yj| ≤ e / mG := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le he_pos.le
        calc e / |G1 yj| * |F1 (x ξ) yj| * |G1 (y ξ) - G1 yj|
            ≤ (e / mG) * M_F1 * (L_G1 * (e * MF * (4 * Real.pi / mG))) :=
              mul_le_mul (mul_le_mul hdiv h2 (abs_nonneg _) (by positivity))
                (h1.trans (mul_le_mul_of_nonneg_left hξ_osc hLG1)) (abs_nonneg _) (by positivity)
          _ = (4 * Real.pi * MF * M_F1 * L_G1) / mG ^ 2 * e * e := by ring
          _ ≤ (4 * Real.pi * MF * M_F1 * L_G1) / mG ^ 2 * e * Real.sqrt e :=
              mul_le_mul_of_nonneg_left he_le_se (by positivity)
      have ht4 : |-(e / G1 yj) * F1 (x ξ) yj * (Real.sqrt e * G2 (x ξ) (y ξ))| ≤
          (M_F1 * M_G2) / mG * e * Real.sqrt e := by
        rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos he_pos, abs_mul, abs_of_pos hse_pos]
        have hdiv : e / |G1 yj| ≤ e / mG := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le he_pos.le
        calc e / |G1 yj| * |F1 (x ξ) yj| * (Real.sqrt e * |G2 (x ξ) (y ξ)|)
            ≤ (e / mG) * M_F1 * (Real.sqrt e * M_G2) :=
              mul_le_mul (mul_le_mul hdiv (hF1_bd _ _ hyj_mem) (abs_nonneg _) (by positivity))
                (mul_le_mul_of_nonneg_left (hG2_bd _ _ hξ_ymem) hse_pos.le)
                (by positivity) (by positivity)
          _ = (M_F1 * M_G2) / mG * e * Real.sqrt e := by ring
      have hsum :
          (4 * Real.pi * MF * L_F1) / mG * e * Real.sqrt e + M_F2 * e * Real.sqrt e +
            ((4 * Real.pi * MF * M_F1 * L_G1) / mG ^ 2 * e * Real.sqrt e +
              (M_F1 * M_G2) / mG * e * Real.sqrt e) ≤ K * e * Real.sqrt e := by
        have : 0 ≤ e * Real.sqrt e := by positivity
        dsimp [K]; linarith
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans
        ((add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)).trans hsum)
    have hh_diff_bd : |h (s (j + 1)) - h (s j)| ≤ (4 * Real.pi * K / mG) * e * Real.sqrt e := by
      have hne_s : s (j + 1) - s j ≠ 0 := (sub_pos.mpr hs_lt).ne'
      have heq : h (s (j + 1)) - h (s j) =
          (e * (F1 (x ξ) (y ξ) + Real.sqrt e * F2 (x ξ) (y ξ)) -
            (e / G1 yj) * (F1 (x ξ) yj * (G1 (y ξ) + Real.sqrt e * G2 (x ξ) (y ξ)))) *
            (s (j + 1) - s j) := ((eq_div_iff hne_s).mp hξ_eq).symm
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hs_lt)]
      calc _ ≤ (K * e * Real.sqrt e) * (4 * Real.pi / mG) :=
            mul_le_mul hξ_deriv_bd hΔs_le (sub_pos.mpr hs_lt).le (by positivity)
        _ = (4 * Real.pi * K / mG) * e * Real.sqrt e := by ring
    have hΦ_step : Φ (x (s (j + 1))) yj - Φ (x (s j)) yj = σG * Fbar yj := by
      have hx_step : x (s (j + 1)) - x (s j) = σG * (2 * Real.pi) := by
        calc x (s (j + 1)) - x (s j)
            = σG * (σG * x (s (j + 1)) - σG * x (s j)) := by
                linear_combination -(x (s (j + 1)) - x (s j)) * hσG_sq
          _ = σG * (2 * Real.pi) := by rw [← hX_diff]
      rcases hσG with h1 | h1
      · rw [h1, one_mul] at hx_step ⊢
        rw [show x (s (j + 1)) = x (s j) + 2 * Real.pi by linarith, hΦ_period]
      · rw [h1] at hx_step ⊢
        have hx_eq : x (s j) = x (s (j + 1)) + 2 * Real.pi := by linarith
        rw [hx_eq, show Φ (x (s (j + 1))) yj - Φ (x (s (j + 1)) + 2 * Real.pi) yj =
          -(Φ (x (s (j + 1)) + 2 * Real.pi) yj - Φ (x (s (j + 1))) yj) by ring, hΦ_period]; ring
    have hy_step_eq : σF * (y (s (j + 1)) - y (s j)) =
        e * ((σF * Fbar yj) / (σG * G1 yj)) + σF * (h (s (j + 1)) - h (s j)) := by
      have h1 : y (s (j + 1)) - y (s j) =
          (e / G1 yj) * (Φ (x (s (j + 1))) yj - Φ (x (s j)) yj) + (h (s (j + 1)) - h (s j)) := by
        dsimp [h]; ring
      rw [h1, hΦ_step]
      have hσG_ne : σG ≠ 0 := by rcases hσG with rfl | rfl <;> norm_num
      field_simp [hG1j_ne, hσG_ne]
      linear_combination (σF * e * Fbar yj) * hσG_sq
    have hmain_lo : mF / M_G1 ≤ (σF * Fbar yj) / (σG * G1 yj) := by
      have h1 : σG * G1 yj ≤ M_G1 := by
        have : σG * G1 yj = |G1 yj| := by
          rw [← abs_of_pos hG1j_pos, abs_mul, hσG_abs, one_mul]
        rw [this]; exact hG1_hi yj hyj_mem
      have h2 := hFbar_lo yj hyj_mem
      calc mF / M_G1 ≤ mF / (σG * G1 yj) := div_le_div_of_nonneg_left hmF.le hG1j_pos h1
        _ ≤ (σF * Fbar yj) / (σG * G1 yj) := div_le_div_of_nonneg_right h2 hG1j_pos.le
    have herr_lo : -((4 * Real.pi * K / mG) * e * Real.sqrt e) ≤
        σF * (h (s (j + 1)) - h (s j)) := by
      have habs : |σF * (h (s (j + 1)) - h (s j))| ≤ (4 * Real.pi * K / mG) * e * Real.sqrt e := by
        rw [abs_mul, hσF_abs, one_mul]; exact hh_diff_bd
      exact (abs_le.mp habs).1
    rw [hy_step_eq]
    have hstrict : (4 * Real.pi * K / mG) * e * Real.sqrt e < e * (mF / M_G1) := by
      calc (4 * Real.pi * K / mG) * e * Real.sqrt e
          = e * ((4 * Real.pi * K / mG) * Real.sqrt e) := by ring
        _ < e * (mF / M_G1) := mul_lt_mul_of_pos_left hse_err he_pos
    have hmul_lo : e * (mF / M_G1) ≤ e * ((σF * Fbar yj) / (σG * G1 yj)) :=
      mul_le_mul_of_nonneg_left hmain_lo he_pos.le
    linarith
  have hsum_pos : 0 < ∑ j ∈ Finset.range n, σF * (y (s (j + 1)) - y (s j)) :=
    Finset.sum_pos (fun j hj ↦ hs_step j (Finset.mem_range.mp hj))
      (Finset.nonempty_range_iff.mpr hn_pos.ne')
  have htelesc : ∑ j ∈ Finset.range n, σF * (y (s (j + 1)) - y (s j)) =
      σF * (y (s n) - y (s 0)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ y (s j))]
  have hs0 : s 0 = t₀ := by simp [s]
  have hsn : s n = t₀ + T := by simp [s, hn_pos.ne']
  rw [htelesc, hs0, hsn, hym, sub_self, mul_zero] at hsum_pos
  exact lt_irrefl 0 hsum_pos

private lemma abs_sin_mul_cos_sub_le (u v : ℝ) :
    |Real.sin u * Real.cos u - Real.sin v * Real.cos v| ≤ 2 * |u - v| := by
  have heq : Real.sin u * Real.cos u - Real.sin v * Real.cos v =
      (Real.sin u - Real.sin v) * Real.cos u + Real.sin v * (Real.cos u - Real.cos v) := by ring
  rw [heq]
  calc |(Real.sin u - Real.sin v) * Real.cos u + Real.sin v * (Real.cos u - Real.cos v)|
      ≤ |(Real.sin u - Real.sin v) * Real.cos u| + |Real.sin v * (Real.cos u - Real.cos v)| :=
        abs_add_le _ _
    _ = |Real.sin u - Real.sin v| * |Real.cos u| + |Real.sin v| * |Real.cos u - Real.cos v| := by
        rw [abs_mul, abs_mul]
    _ ≤ |u - v| * 1 + 1 * |u - v| :=
        add_le_add
          (mul_le_mul (Real.abs_sin_sub_sin_le u v) (Real.abs_cos_le_one u) (abs_nonneg _)
            (abs_nonneg _))
          (mul_le_mul (Real.abs_sin_le_one v) (Real.abs_cos_sub_cos_le u v) (abs_nonneg _)
            zero_le_one)
    _ = 2 * |u - v| := by ring

private lemma abs_trig_cubic_sub_le (u v : ℝ) :
    |Real.cos u * Real.sin u * (Real.cos u - Real.sin u) -
        Real.cos v * Real.sin v * (Real.cos v - Real.sin v)| ≤ 6 * |u - v| := by
  have heq : Real.cos u * Real.sin u * (Real.cos u - Real.sin u) -
      Real.cos v * Real.sin v * (Real.cos v - Real.sin v) =
      (Real.sin u * Real.cos u - Real.sin v * Real.cos v) * (Real.cos u - Real.sin u) +
      (Real.sin v * Real.cos v) * ((Real.cos u - Real.cos v) - (Real.sin u - Real.sin v)) := by
    ring
  rw [heq]
  have h1 : |Real.cos u - Real.sin u| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one u, Real.abs_sin_le_one u])
  have h2 : |Real.sin v * Real.cos v| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (Real.sin v), abs_nonneg (Real.cos v),
      Real.abs_sin_le_one v, Real.abs_cos_le_one v]
  have h3 : |(Real.cos u - Real.cos v) - (Real.sin u - Real.sin v)| ≤ 2 * |u - v| :=
    (abs_sub _ _).trans (by linarith [Real.abs_cos_sub_cos_le u v, Real.abs_sin_sub_sin_le u v])
  calc _ ≤ |(Real.sin u * Real.cos u - Real.sin v * Real.cos v) * (Real.cos u - Real.sin u)| +
        |(Real.sin v * Real.cos v) * ((Real.cos u - Real.cos v) - (Real.sin u - Real.sin v))| :=
          abs_add_le _ _
    _ = |Real.sin u * Real.cos u - Real.sin v * Real.cos v| * |Real.cos u - Real.sin u| +
        |Real.sin v * Real.cos v| * |(Real.cos u - Real.cos v) - (Real.sin u - Real.sin v)| := by
          rw [abs_mul, abs_mul]
    _ ≤ (2 * |u - v|) * 2 + 1 * (2 * |u - v|) :=
          add_le_add (mul_le_mul (abs_sin_mul_cos_sub_le u v) h1 (abs_nonneg _) (by positivity))
            (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one)
    _ = 6 * |u - v| := by ring

private lemma torusParam_eq_iff_exists_int {C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    {φ₁ ψ₁ φ₂ ψ₂ : ℝ} :
    torusParam C1 C2 φ₁ ψ₁ = torusParam C1 C2 φ₂ ψ₂ ↔
      ∃ m k : ℤ, φ₁ = φ₂ + 2 * Real.pi * m ∧ ψ₁ = ψ₂ + 2 * Real.pi * k := by
  have hr1 : Real.sqrt C1 ≠ 0 := (Real.sqrt_pos.mpr hC1).ne'
  have hr2 : Real.sqrt C2 ≠ 0 := (Real.sqrt_pos.mpr hC2).ne'
  constructor
  · intro heq
    have h0 := congr_fun heq 0
    have h1 := congr_fun heq 1
    have h2 := congr_fun heq 2
    have h3 := congr_fun heq 3
    simp only [torusParam_zero, torusParam_one, torusParam_two, torusParam_three] at h0 h1 h2 h3
    have hsinφ : Real.sin φ₁ = Real.sin φ₂ := mul_left_cancel₀ hr1 (by linarith)
    have hcosφ : Real.cos φ₁ = Real.cos φ₂ := mul_left_cancel₀ hr1 h2
    have hsinψ : Real.sin ψ₁ = Real.sin ψ₂ := mul_left_cancel₀ hr2 (by linarith)
    have hcosψ : Real.cos ψ₁ = Real.cos ψ₂ := mul_left_cancel₀ hr2 h3
    have hφ_cos : Real.cos (φ₁ - φ₂) = 1 := by
      rw [Real.cos_sub, hcosφ, hsinφ, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    have hψ_cos : Real.cos (ψ₁ - ψ₂) = 1 := by
      rw [Real.cos_sub, hcosψ, hsinψ, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (φ₁ - φ₂)).mp hφ_cos
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (ψ₁ - ψ₂)).mp hψ_cos
    exact ⟨m, k, by linarith, by linarith⟩
  · rintro ⟨m, k, rfl, rfl⟩
    funext i; fin_cases i <;>
      simp [torusParam_zero, torusParam_one, torusParam_two, torusParam_three,
        Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, mul_comm (2 * Real.pi)]

private lemma exists_bound_of_periodic_continuous {f : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hper : ∀ x y, f (x + 2 * Real.pi) y = f x y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ∀ y ∈ Set.Icc a b, |f x y| ≤ M := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc a b).Nonempty :=
    ⟨(0, a), Set.mk_mem_prod (Set.left_mem_Icc.mpr (by positivity)) (Set.left_mem_Icc.mpr hab)⟩
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc a b) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, hp₀_mem, hp₀⟩ := hcomp.exists_isMaxOn hne (continuous_abs.comp hcont).continuousOn
  refine ⟨|f p₀.1 p₀.2|, abs_nonneg _, fun x y hy ↦ ?_⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  let x' : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have hx'_mem : x' ∈ Set.Icc 0 (2 * Real.pi) := by
    have hfl : (k : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
    have hlt : x / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ x := (le_div_iff₀ h2pi).mp hfl
    have h2 : x < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
    exact ⟨by dsimp [x']; linarith, by dsimp [x']; linarith⟩
  have hper_int : Function.Periodic (fun u ↦ f u y) (2 * Real.pi) := fun u ↦ hper u y
  have hfx : f x y = f x' y := by
    rw [show x = x' + (k : ℝ) * (2 * Real.pi) by dsimp [x']; ring]
    exact hper_int.int_mul k x'
  rw [hfx]
  exact hp₀ (Set.mk_mem_prod hx'_mem hy)

/-- Lemma 3.11 (`main.tex:1102–1117`, `C_1 → 0` on any non-singular band): Fix `c ∈ (0, 1)`,
`C_2 > 0`, and any compact band `[a, b]` on which neither the `C_1 = 0` fast speed
`desingToricPhiDot c 0 C2 0 ψ` nor the averaged slow drift `(c + 1) cos ψ - c sin ψ` vanishes.
Then there exists `ε > 0` such that for every `0 < C_1 < ε`, no 2D trajectory `(φ, ψ)` of the
desingularized system `(desingToricPhiDot, desingToricPsiDot)` staying in `ψ ∈ [a, b]` on
`[t₀, t₀ + T]` (`T > 0`) can satisfy `φ(t₀ + T) = φ(t₀) + 2π m` and `ψ(t₀ + T) = ψ(t₀)`. -/
theorem desingToric_not_periodic_small_C1 {c C2 a b : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hC2 : 0 < C2) (hab : a ≤ b)
    (hfast : ∀ ψ ∈ Set.Icc a b, desingToricPhiDot c 0 C2 0 ψ ≠ 0)
    (havg : ∀ ψ ∈ Set.Icc a b, (c + 1) * Real.cos ψ - c * Real.sin ψ ≠ 0) :
    ∃ ε > 0, ∀ {C1 : ℝ}, C1 ∈ Set.Ioo 0 ε →
      ∀ {t₀ T : ℝ}, 0 < T →
      ∀ {φ ψ : ℝ → ℝ},
        (∀ t ∈ Set.Icc t₀ (t₀ + T), ψ t ∈ Set.Icc a b) →
        (∀ t ∈ Set.Icc t₀ (t₀ + T),
          HasDerivWithinAt φ (desingToricPhiDot c C1 C2 (φ t) (ψ t)) (Set.Icc t₀ (t₀ + T)) t) →
        (∀ t ∈ Set.Icc t₀ (t₀ + T),
          HasDerivWithinAt ψ (desingToricPsiDot c C1 C2 (φ t) (ψ t)) (Set.Icc t₀ (t₀ + T)) t) →
        ¬ (∃ m : ℤ, φ (t₀ + T) = φ t₀ + 2 * Real.pi * m ∧ ψ (t₀ + T) = ψ t₀) := by
  have hG1_ne : ∀ ψ ∈ Set.Icc a b, fastPhiG1 c C2 ψ ≠ 0 := fun ψ hψ ↦ by
    rw [← desingToricPhiDot_zero_left hC2.le 0 ψ]; exact hfast ψ hψ
  have hG1_cont : ContinuousOn (fastPhiG1 c C2) (Set.Icc a b) := by
    unfold fastPhiG1; fun_prop
  obtain ⟨σG, hσG, mG, M_G1, hmG, hMG1, hG1_lo, hG1_hi⟩ :=
    exists_sign_bounds_of_continuousOn_ne_zero hab hG1_cont hG1_ne
  let Fbar : ℝ → ℝ := fun ψ ↦ 2 * Real.pi * Real.sqrt C2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)
  have hFbar_ne : ∀ ψ ∈ Set.Icc a b, Fbar ψ ≠ 0 := fun ψ hψ ↦
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Real.sqrt_pos.mpr hC2).ne') (havg ψ hψ)
  have hFbar_cont : ContinuousOn Fbar (Set.Icc a b) := by dsimp [Fbar]; fun_prop
  obtain ⟨σF, hσF, mF, _, hmF, _, hFbar_lo, _⟩ :=
    exists_sign_bounds_of_continuousOn_ne_zero hab hFbar_cont hFbar_ne
  obtain ⟨M_G2, hMG2, hG2_bd⟩ := exists_bound_of_periodic_continuous (f := fastPhiG2 c C2) hab
    (by unfold fastPhiG2; fun_prop)
    (fun φ ψ ↦ by simp [fastPhiG2, Real.sin_add_two_pi, Real.cos_add_two_pi])
  obtain ⟨M_F1, hMF1, hF1_bd⟩ := exists_bound_of_periodic_continuous (f := slowDriftF1 C2 c) hab
    (by unfold slowDriftF1; fun_prop)
    (fun φ ψ ↦ by simp [slowDriftF1, Real.sin_add_two_pi, Real.cos_add_two_pi])
  obtain ⟨M_F2, hMF2, hF2_bd⟩ := exists_bound_of_periodic_continuous (f := slowDriftF2 C2 c) hab
    (by unfold slowDriftF2; fun_prop)
    (fun φ ψ ↦ by simp [slowDriftF2, Real.sin_add_two_pi, Real.cos_add_two_pi])
  let r2 := Real.sqrt C2
  have hr2_nn : 0 ≤ r2 := Real.sqrt_nonneg C2
  let L_G1 : ℝ := 6 * C2 * r2 * (1 - c)
  let L_F1 : ℝ := 12 * r2
  let Φ : ℝ → ℝ → ℝ := fun φ ψ ↦
    -(1 / 2) * (r2 * ((1 - c) * Real.sin ψ + (c + 1) * Real.cos ψ)) * Real.sin φ ^ 2 +
      (r2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)) * (φ - Real.sin φ * Real.cos φ)
  have hG1_lip : ∀ y₁ ∈ Set.Icc a b, ∀ y₂ ∈ Set.Icc a b,
      |fastPhiG1 c C2 y₁ - fastPhiG1 c C2 y₂| ≤ L_G1 * |y₁ - y₂| := fun y₁ _ y₂ _ ↦ by
    unfold fastPhiG1
    have hfac : 0 ≤ C2 * r2 * (1 - c) := mul_nonneg (mul_nonneg hC2.le hr2_nn) (by linarith [hc.2])
    rw [show C2 * r2 * (1 - c) * Real.cos y₁ * Real.sin y₁ * (Real.cos y₁ - Real.sin y₁) -
        C2 * r2 * (1 - c) * Real.cos y₂ * Real.sin y₂ * (Real.cos y₂ - Real.sin y₂) =
        (C2 * r2 * (1 - c)) *
          (Real.cos y₁ * Real.sin y₁ * (Real.cos y₁ - Real.sin y₁) -
            Real.cos y₂ * Real.sin y₂ * (Real.cos y₂ - Real.sin y₂)) by ring,
      abs_mul, abs_of_nonneg hfac]
    calc C2 * r2 * (1 - c) * |_| ≤ C2 * r2 * (1 - c) * (6 * |y₁ - y₂|) :=
          mul_le_mul_of_nonneg_left (abs_trig_cubic_sub_le y₁ y₂) hfac
      _ = L_G1 * |y₁ - y₂| := by dsimp [L_G1]; ring
  have hF1_lip : ∀ φ, ∀ y₁ ∈ Set.Icc a b, ∀ y₂ ∈ Set.Icc a b,
      |slowDriftF1 C2 c φ y₁ - slowDriftF1 C2 c φ y₂| ≤ L_F1 * |y₁ - y₂| := fun φ y₁ _ y₂ _ ↦ by
    unfold slowDriftF1
    have hc0 : 0 < c := hc.1; have hc1 : c < 1 := hc.2
    have hsf := Real.abs_sin_le_one φ; have hcf := Real.abs_cos_le_one φ
    have heq : -Real.sin φ *
          (r2 * Real.cos φ * ((1 - c) * Real.sin y₁ + (c + 1) * Real.cos y₁) -
            2 * r2 * Real.sin φ * ((c + 1) * Real.cos y₁ - c * Real.sin y₁)) -
        -Real.sin φ *
          (r2 * Real.cos φ * ((1 - c) * Real.sin y₂ + (c + 1) * Real.cos y₂) -
            2 * r2 * Real.sin φ * ((c + 1) * Real.cos y₂ - c * Real.sin y₂)) =
        (-Real.sin φ * r2) *
          ((Real.cos φ * (1 - c) + 2 * Real.sin φ * c) * (Real.sin y₁ - Real.sin y₂) +
            (Real.cos φ * (c + 1) - 2 * Real.sin φ * (c + 1)) * (Real.cos y₁ - Real.cos y₂)) := by
      ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_nonneg hr2_nn]
    have ha : |Real.cos φ * (1 - c) + 2 * Real.sin φ * c| ≤ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < 1 - c by linarith),
        abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_pos hc0]
      nlinarith
    have hb : |Real.cos φ * (c + 1) - 2 * Real.sin φ * (c + 1)| ≤ 6 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < c + 1 by linarith),
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      nlinarith
    have hinner : |(Real.cos φ * (1 - c) + 2 * Real.sin φ * c) * (Real.sin y₁ - Real.sin y₂) +
        (Real.cos φ * (c + 1) - 2 * Real.sin φ * (c + 1)) * (Real.cos y₁ - Real.cos y₂)| ≤
        9 * |y₁ - y₂| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul ha (Real.abs_sin_sub_sin_le y₁ y₂) (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul hb (Real.abs_cos_sub_cos_le y₁ y₂) (abs_nonneg _) (by norm_num)
      linarith
    calc |Real.sin φ| * r2 * |_| ≤ 1 * r2 * (9 * |y₁ - y₂|) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsf hr2_nn) hinner (abs_nonneg _) (by positivity)
      _ ≤ L_F1 * |y₁ - y₂| := by dsimp [L_F1]; nlinarith [abs_nonneg (y₁ - y₂)]
  have hΦ_deriv : ∀ φ ψ, HasDerivAt (fun u ↦ Φ u ψ) (slowDriftF1 C2 c φ ψ) φ := fun φ ψ ↦ by
    have h := hasDerivAt_sin_cos_antideriv
      (r2 * ((1 - c) * Real.sin ψ + (c + 1) * Real.cos ψ))
      (r2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)) φ
    have heq : -Real.sin φ * (r2 * ((1 - c) * Real.sin ψ + (c + 1) * Real.cos ψ) * Real.cos φ -
        2 * (r2 * ((c + 1) * Real.cos ψ - c * Real.sin ψ)) * Real.sin φ) =
        slowDriftF1 C2 c φ ψ := by unfold slowDriftF1; ring
    exact heq ▸ h
  have hΦ_period : ∀ φ ψ, Φ (φ + 2 * Real.pi) ψ - Φ φ ψ = Fbar ψ := fun φ ψ ↦ by
    dsimp [Φ, Fbar]; rw [Real.sin_add_two_pi, Real.cos_add_two_pi]; ring
  obtain ⟨ε, hε, hmain⟩ := slowFast_not_periodic_on_band
    (G1 := fastPhiG1 c C2) (G2 := fastPhiG2 c C2) (F1 := slowDriftF1 C2 c)
    (F2 := slowDriftF2 C2 c) (Φ := Φ) (Fbar := Fbar)
    hσG hσF hmG hMG1 hMG2 hMF1 hMF2
    (by dsimp [L_G1]; exact mul_nonneg (by positivity) (by linarith [hc.2]))
    (by dsimp [L_F1]; positivity) hmF
    hG1_lo hG1_hi hG2_bd hF1_bd hF2_bd hG1_lip hF1_lip hΦ_deriv hΦ_period hFbar_lo
  refine ⟨ε, hε, fun {C1} hC1 {t₀ T} hT {φ ψ} hψ hφ_ode hψ_ode ↦ ?_⟩
  refine hmain hC1 hT hψ ?_ ?_
  · intro t ht
    rw [← desingToricPhiDot_fast_decomp hC2.le]
    exact hφ_ode t ht
  · intro t ht
    rw [← desingToricPsiDot_slow_fast_decomp hC1.1.le]
    exact hψ_ode t ht

/-- Lemma 3.11 (`main.tex:1102–1117`, fourth-quadrant `T^2`-aperiodicity as `C_1 → 0`): On any
compact band `[a, b] ⊆ (3π/2, 2π)` (including every compact subinterval of
`admissibleAngleInterval C2`), there exists `ε > 0` such that for all `0 < C_1 < ε`, no 2D
trajectory `(φ, ψ)` of `(desingToricPhiDot, desingToricPsiDot)` with `ψ(t) ∈ [a, b]` on
`[t₀, t₀ + T]` (`T > 0`) returns to its starting point on `T^2` (neither modulo `2π ℤ × 2π ℤ`
nor under `torusParam C1 C2`). -/
theorem desingToric_not_periodic_small_C1_fourthQuadrant {c C2 a b : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hC2 : 0 < C2) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi)) :
    ∃ ε > 0, ∀ {C1 : ℝ}, C1 ∈ Set.Ioo 0 ε →
      ∀ {t₀ T : ℝ}, 0 < T →
      ∀ {φ ψ : ℝ → ℝ},
        (∀ t ∈ Set.Icc t₀ (t₀ + T), ψ t ∈ Set.Icc a b) →
        (∀ t ∈ Set.Icc t₀ (t₀ + T),
          HasDerivWithinAt φ (desingToricPhiDot c C1 C2 (φ t) (ψ t)) (Set.Icc t₀ (t₀ + T)) t) →
        (∀ t ∈ Set.Icc t₀ (t₀ + T),
          HasDerivWithinAt ψ (desingToricPsiDot c C1 C2 (φ t) (ψ t)) (Set.Icc t₀ (t₀ + T)) t) →
        (¬ ∃ m k : ℤ, φ (t₀ + T) = φ t₀ + 2 * Real.pi * m ∧ ψ (t₀ + T) = ψ t₀ + 2 * Real.pi * k) ∧
          torusParam C1 C2 (φ (t₀ + T)) (ψ (t₀ + T)) ≠ torusParam C1 C2 (φ t₀) (ψ t₀) := by
  have hfast : ∀ ψ ∈ Set.Icc a b, desingToricPhiDot c 0 C2 0 ψ ≠ 0 := fun ψ hψ ↦ by
    rw [desingToricPhiDot_zero_left hC2.le, fastPhiG1]
    rcases sin_neg_cos_pos_of_mem_fourthQuadrant (hsub hψ) with ⟨hsin, hcos⟩
    have h1 : 0 < C2 * Real.sqrt C2 * (1 - c) :=
      mul_pos (mul_pos hC2 (Real.sqrt_pos.mpr hC2)) (by linarith [hc.2])
    have hprod : Real.cos ψ * Real.sin ψ < 0 := mul_neg_of_pos_of_neg hcos hsin
    have hdiff : 0 < Real.cos ψ - Real.sin ψ := by linarith
    have hneg : C2 * Real.sqrt C2 * (1 - c) * Real.cos ψ * Real.sin ψ *
        (Real.cos ψ - Real.sin ψ) < 0 := by
      rw [show C2 * Real.sqrt C2 * (1 - c) * Real.cos ψ * Real.sin ψ *
        (Real.cos ψ - Real.sin ψ) =
        (C2 * Real.sqrt C2 * (1 - c)) * (Real.cos ψ * Real.sin ψ) *
          (Real.cos ψ - Real.sin ψ) by ring]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hprod) hdiff
    exact hneg.ne
  have havg : ∀ ψ ∈ Set.Icc a b, (c + 1) * Real.cos ψ - c * Real.sin ψ ≠ 0 := fun ψ hψ ↦ by
    rcases sin_neg_cos_pos_of_mem_fourthQuadrant (hsub hψ) with ⟨hsin, hcos⟩
    have hpos : 0 < (c + 1) * Real.cos ψ - c * Real.sin ψ := by nlinarith [hc.1]
    exact hpos.ne'
  obtain ⟨ε, hε, hmain⟩ := desingToric_not_periodic_small_C1 hc hC2 hab hfast havg
  refine ⟨ε, hε, fun {C1} hC1 {t₀ T} hT {φ ψ} hψ hφ_ode hψ_ode ↦ ?_⟩
  have hnot_int : ¬ ∃ m k : ℤ,
      φ (t₀ + T) = φ t₀ + 2 * Real.pi * m ∧ ψ (t₀ + T) = ψ t₀ + 2 * Real.pi * k := by
    rintro ⟨m, k, hm, hk⟩
    have h0 := hψ t₀ (Set.left_mem_Icc.mpr (by linarith))
    have h1 := hψ (t₀ + T) (Set.right_mem_Icc.mpr (by linarith))
    have ha := hsub (Set.left_mem_Icc.mpr hab)
    have hb := hsub (Set.right_mem_Icc.mpr hab)
    have hk0 : k = 0 := by
      have hlt : |(k : ℝ)| < 1 := by
        have hmul : 2 * Real.pi * |(k : ℝ)| < 2 * Real.pi * 1 := by
          rw [show 2 * Real.pi * |(k : ℝ)| = |2 * Real.pi * (k : ℝ)| by
            rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]]
          have hdiff : 2 * Real.pi * (k : ℝ) = ψ (t₀ + T) - ψ t₀ := by linarith
          rw [hdiff, abs_lt]
          constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, ha.1, hb.2, Real.pi_pos]
        exact lt_of_mul_lt_mul_left hmul (by positivity)
      have hkl : |k| < 1 := by exact_mod_cast hlt
      rcases abs_lt.mp hkl with ⟨hkl1, hkl2⟩
      omega
    rw [hk0, Int.cast_zero, mul_zero, add_zero] at hk
    exact hmain hC1 hT hψ hφ_ode hψ_ode ⟨m, hm, hk⟩
  exact ⟨hnot_int, fun heq ↦ hnot_int ((torusParam_eq_iff_exists_int hC1.1 hC2).mp heq)⟩

/-- Symmetric Lemma 3.11 (`main.tex:1119–1121`, `C_2 → 0` on any non-singular band): Fix
`c ∈ (0, 1)`, `C_1 > 0`, and any compact band `[a, b]` on which neither the `C_2 = 0` fast speed
`desingToricPsiDot c C1 0 φ 0` nor the averaged slow drift `c cos φ - (c + 1) sin φ` vanishes.
Then there exists `ε > 0` such that for every `0 < C_2 < ε`, no 2D trajectory `(φ, ψ)` of the
desingularized system `(desingToricPhiDot, desingToricPsiDot)` staying in `φ ∈ [a, b]` on
`[t₀, t₀ + T]` (`T > 0`) can satisfy `ψ(t₀ + T) = ψ(t₀) + 2π m` and `φ(t₀ + T) = φ(t₀)`. -/
theorem desingToric_not_periodic_small_C2 {c C1 a b : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hC1 : 0 < C1) (hab : a ≤ b)
    (hfast : ∀ φ ∈ Set.Icc a b, desingToricPsiDot c C1 0 φ 0 ≠ 0)
    (havg : ∀ φ ∈ Set.Icc a b, c * Real.cos φ - (c + 1) * Real.sin φ ≠ 0) :
    ∃ ε > 0, ∀ {C2 : ℝ}, C2 ∈ Set.Ioo 0 ε →
      ∀ {t₀ T : ℝ}, 0 < T →
      ∀ {φ ψ : ℝ → ℝ},
        (∀ t ∈ Set.Icc t₀ (t₀ + T), φ t ∈ Set.Icc a b) →
        (∀ t ∈ Set.Icc t₀ (t₀ + T),
          HasDerivWithinAt φ (desingToricPhiDot c C1 C2 (φ t) (ψ t)) (Set.Icc t₀ (t₀ + T)) t) →
        (∀ t ∈ Set.Icc t₀ (t₀ + T),
          HasDerivWithinAt ψ (desingToricPsiDot c C1 C2 (φ t) (ψ t)) (Set.Icc t₀ (t₀ + T)) t) →
        ¬ (∃ m : ℤ, ψ (t₀ + T) = ψ t₀ + 2 * Real.pi * m ∧ φ (t₀ + T) = φ t₀) := by
  have hG1_ne : ∀ φ ∈ Set.Icc a b, fastPsiG1 c C1 φ ≠ 0 := fun φ hφ ↦ by
    rw [← desingToricPsiDot_zero_right hC1.le φ 0]; exact hfast φ hφ
  have hG1_cont : ContinuousOn (fastPsiG1 c C1) (Set.Icc a b) := by
    unfold fastPsiG1; fun_prop
  obtain ⟨σG, hσG, mG, M_G1, hmG, hMG1, hG1_lo, hG1_hi⟩ :=
    exists_sign_bounds_of_continuousOn_ne_zero hab hG1_cont hG1_ne
  let Fbar : ℝ → ℝ := fun φ ↦ 2 * Real.pi * Real.sqrt C1 * (c * Real.cos φ - (c + 1) * Real.sin φ)
  have hFbar_ne : ∀ φ ∈ Set.Icc a b, Fbar φ ≠ 0 := fun φ hφ ↦
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Real.sqrt_pos.mpr hC1).ne') (havg φ hφ)
  have hFbar_cont : ContinuousOn Fbar (Set.Icc a b) := by dsimp [Fbar]; fun_prop
  obtain ⟨σF, hσF, mF, _, hmF, _, hFbar_lo, _⟩ :=
    exists_sign_bounds_of_continuousOn_ne_zero hab hFbar_cont hFbar_ne
  obtain ⟨M_G2, hMG2, hG2_bd⟩ := exists_bound_of_periodic_continuous
    (f := fun ψ φ ↦ fastPsiG2 c C1 φ ψ) hab (by unfold fastPsiG2; fun_prop)
    (fun ψ φ ↦ by simp [fastPsiG2, Real.sin_add_two_pi, Real.cos_add_two_pi])
  obtain ⟨M_F1, hMF1, hF1_bd⟩ := exists_bound_of_periodic_continuous
    (f := fun ψ φ ↦ slowDriftPhiH1 C1 c φ ψ) hab (by unfold slowDriftPhiH1; fun_prop)
    (fun ψ φ ↦ by simp [slowDriftPhiH1, Real.sin_add_two_pi, Real.cos_add_two_pi])
  obtain ⟨M_F2, hMF2, hF2_bd⟩ := exists_bound_of_periodic_continuous
    (f := fun ψ φ ↦ slowDriftPhiH2 C1 c φ ψ) hab (by unfold slowDriftPhiH2; fun_prop)
    (fun ψ φ ↦ by
      simp only [slowDriftPhiH2, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi,
        show 2 * (ψ + 2 * Real.pi) = 2 * ψ + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi])
  let r1 := Real.sqrt C1
  have hr1_nn : 0 ≤ r1 := Real.sqrt_nonneg C1
  let L_G1 : ℝ := 6 * C1 * r1 * (1 - c)
  let L_F1 : ℝ := 12 * r1
  let Φ : ℝ → ℝ → ℝ := fun ψ φ ↦
    (1 / 2) * (r1 * ((1 - c) * Real.cos φ + (c + 1) * Real.sin φ)) * Real.sin ψ ^ 2 +
      (r1 * (c * Real.cos φ - (c + 1) * Real.sin φ)) * (ψ + Real.sin ψ * Real.cos ψ)
  have hG1_lip : ∀ y₁ ∈ Set.Icc a b, ∀ y₂ ∈ Set.Icc a b,
      |fastPsiG1 c C1 y₁ - fastPsiG1 c C1 y₂| ≤ L_G1 * |y₁ - y₂| := fun y₁ _ y₂ _ ↦ by
    unfold fastPsiG1
    have hfac : 0 ≤ C1 * r1 * (1 - c) := mul_nonneg (mul_nonneg hC1.le hr1_nn) (by linarith [hc.2])
    rw [show C1 * r1 * (1 - c) * Real.sin y₁ * Real.cos y₁ * (Real.cos y₁ - Real.sin y₁) -
        C1 * r1 * (1 - c) * Real.sin y₂ * Real.cos y₂ * (Real.cos y₂ - Real.sin y₂) =
        (C1 * r1 * (1 - c)) *
          (Real.cos y₁ * Real.sin y₁ * (Real.cos y₁ - Real.sin y₁) -
            Real.cos y₂ * Real.sin y₂ * (Real.cos y₂ - Real.sin y₂)) by ring,
      abs_mul, abs_of_nonneg hfac]
    calc C1 * r1 * (1 - c) * |_| ≤ C1 * r1 * (1 - c) * (6 * |y₁ - y₂|) :=
          mul_le_mul_of_nonneg_left (abs_trig_cubic_sub_le y₁ y₂) hfac
      _ = L_G1 * |y₁ - y₂| := by dsimp [L_G1]; ring
  have hF1_lip : ∀ ψ, ∀ y₁ ∈ Set.Icc a b, ∀ y₂ ∈ Set.Icc a b,
      |slowDriftPhiH1 C1 c y₁ ψ - slowDriftPhiH1 C1 c y₂ ψ| ≤ L_F1 * |y₁ - y₂| :=
      fun ψ y₁ _ y₂ _ ↦ by
    unfold slowDriftPhiH1
    have hc0 : 0 < c := hc.1; have hc1 : c < 1 := hc.2
    have hsp := Real.abs_sin_le_one ψ; have hcp := Real.abs_cos_le_one ψ
    have heq : r1 * Real.cos ψ *
          (Real.cos y₁ * ((1 - c) * Real.sin ψ + 2 * c * Real.cos ψ) +
            Real.sin y₁ * ((c + 1) * Real.sin ψ - 2 * (c + 1) * Real.cos ψ)) -
        r1 * Real.cos ψ *
          (Real.cos y₂ * ((1 - c) * Real.sin ψ + 2 * c * Real.cos ψ) +
            Real.sin y₂ * ((c + 1) * Real.sin ψ - 2 * (c + 1) * Real.cos ψ)) =
        (r1 * Real.cos ψ) *
          (((1 - c) * Real.sin ψ + 2 * c * Real.cos ψ) * (Real.cos y₁ - Real.cos y₂) +
            ((c + 1) * Real.sin ψ - 2 * (c + 1) * Real.cos ψ) * (Real.sin y₁ - Real.sin y₂)) := by
      ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg hr1_nn]
    have ha : |(1 - c) * Real.sin ψ + 2 * c * Real.cos ψ| ≤ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 - c by linarith),
        abs_of_pos (show 0 < 2 * c by linarith)]
      nlinarith
    have hb : |(c + 1) * Real.sin ψ - 2 * (c + 1) * Real.cos ψ| ≤ 6 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < c + 1 by linarith),
        abs_of_pos (show 0 < 2 * (c + 1) by linarith)]
      nlinarith
    have hinner : |((1 - c) * Real.sin ψ + 2 * c * Real.cos ψ) * (Real.cos y₁ - Real.cos y₂) +
        ((c + 1) * Real.sin ψ - 2 * (c + 1) * Real.cos ψ) * (Real.sin y₁ - Real.sin y₂)| ≤
        9 * |y₁ - y₂| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul ha (Real.abs_cos_sub_cos_le y₁ y₂) (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul hb (Real.abs_sin_sub_sin_le y₁ y₂) (abs_nonneg _) (by norm_num)
      linarith
    calc r1 * |Real.cos ψ| * |_| ≤ r1 * 1 * (9 * |y₁ - y₂|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcp hr1_nn) hinner (abs_nonneg _) (by positivity)
      _ ≤ L_F1 * |y₁ - y₂| := by dsimp [L_F1]; nlinarith [abs_nonneg (y₁ - y₂)]
  have hΦ_deriv : ∀ ψ φ, HasDerivAt (fun u ↦ Φ u φ) (slowDriftPhiH1 C1 c φ ψ) ψ := fun ψ φ ↦ by
    have h := hasDerivAt_cos_sin_antideriv
      (r1 * ((1 - c) * Real.cos φ + (c + 1) * Real.sin φ))
      (r1 * (c * Real.cos φ - (c + 1) * Real.sin φ)) ψ
    have heq : Real.cos ψ * (r1 * ((1 - c) * Real.cos φ + (c + 1) * Real.sin φ) * Real.sin ψ +
        2 * (r1 * (c * Real.cos φ - (c + 1) * Real.sin φ)) * Real.cos ψ) =
        slowDriftPhiH1 C1 c φ ψ := by unfold slowDriftPhiH1; ring
    exact heq ▸ h
  have hΦ_period : ∀ ψ φ, Φ (ψ + 2 * Real.pi) φ - Φ ψ φ = Fbar φ := fun ψ φ ↦ by
    dsimp [Φ, Fbar]; rw [Real.sin_add_two_pi, Real.cos_add_two_pi]; ring
  obtain ⟨ε, hε, hmain⟩ := slowFast_not_periodic_on_band
    (G1 := fastPsiG1 c C1) (G2 := fun ψ φ ↦ fastPsiG2 c C1 φ ψ)
    (F1 := fun ψ φ ↦ slowDriftPhiH1 C1 c φ ψ) (F2 := fun ψ φ ↦ slowDriftPhiH2 C1 c φ ψ)
    (Φ := Φ) (Fbar := Fbar)
    hσG hσF hmG hMG1 hMG2 hMF1 hMF2
    (by dsimp [L_G1]; exact mul_nonneg (by positivity) (by linarith [hc.2]))
    (by dsimp [L_F1]; positivity) hmF
    hG1_lo hG1_hi hG2_bd hF1_bd hF2_bd hG1_lip hF1_lip hΦ_deriv hΦ_period hFbar_lo
  refine ⟨ε, hε, fun {C2} hC2 {t₀ T} hT {φ ψ} hφ hφ_ode hψ_ode ↦ ?_⟩
  refine hmain hC2 hT hφ ?_ ?_
  · intro t ht
    rw [← desingToricPsiDot_fast_decomp hC1.le]
    exact hψ_ode t ht
  · intro t ht
    rw [← desingToricPhiDot_slow_fast_decomp hC2.1.le]
    exact hφ_ode t ht

/-- Symmetric Lemma 3.11 (`main.tex:1119–1121`, fourth-quadrant `T^2`-aperiodicity as `C_2 → 0`):
On any compact band `[a, b] ⊆ (3π/2, 2π)` (including every compact subinterval of
`admissibleAngleInterval C1`), there exists `ε > 0` such that for all `0 < C_2 < ε`, no 2D
trajectory `(φ, ψ)` of `(desingToricPhiDot, desingToricPsiDot)` with `φ(t) ∈ [a, b]` on
`[t₀, t₀ + T]` (`T > 0`) returns to its starting point on `T^2` (neither modulo `2π ℤ × 2π ℤ`
nor under `torusParam C1 C2`). -/
theorem desingToric_not_periodic_small_C2_fourthQuadrant {c C1 a b : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hC1 : 0 < C1) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi)) :
    ∃ ε > 0, ∀ {C2 : ℝ}, C2 ∈ Set.Ioo 0 ε →
      ∀ {t₀ T : ℝ}, 0 < T →
      ∀ {φ ψ : ℝ → ℝ},
        (∀ t ∈ Set.Icc t₀ (t₀ + T), φ t ∈ Set.Icc a b) →
        (∀ t ∈ Set.Icc t₀ (t₀ + T),
          HasDerivWithinAt φ (desingToricPhiDot c C1 C2 (φ t) (ψ t)) (Set.Icc t₀ (t₀ + T)) t) →
        (∀ t ∈ Set.Icc t₀ (t₀ + T),
          HasDerivWithinAt ψ (desingToricPsiDot c C1 C2 (φ t) (ψ t)) (Set.Icc t₀ (t₀ + T)) t) →
        (¬ ∃ m k : ℤ, φ (t₀ + T) = φ t₀ + 2 * Real.pi * m ∧ ψ (t₀ + T) = ψ t₀ + 2 * Real.pi * k) ∧
          torusParam C1 C2 (φ (t₀ + T)) (ψ (t₀ + T)) ≠ torusParam C1 C2 (φ t₀) (ψ t₀) := by
  have hfast : ∀ φ ∈ Set.Icc a b, desingToricPsiDot c C1 0 φ 0 ≠ 0 := fun φ hφ ↦ by
    rw [desingToricPsiDot_zero_right hC1.le, fastPsiG1]
    rcases sin_neg_cos_pos_of_mem_fourthQuadrant (hsub hφ) with ⟨hsin, hcos⟩
    have h1 : 0 < C1 * Real.sqrt C1 * (1 - c) :=
      mul_pos (mul_pos hC1 (Real.sqrt_pos.mpr hC1)) (by linarith [hc.2])
    have hprod : Real.sin φ * Real.cos φ < 0 := mul_neg_of_neg_of_pos hsin hcos
    have hdiff : 0 < Real.cos φ - Real.sin φ := by linarith
    have hneg : C1 * Real.sqrt C1 * (1 - c) * Real.sin φ * Real.cos φ *
        (Real.cos φ - Real.sin φ) < 0 := by
      rw [show C1 * Real.sqrt C1 * (1 - c) * Real.sin φ * Real.cos φ *
        (Real.cos φ - Real.sin φ) =
        (C1 * Real.sqrt C1 * (1 - c)) * (Real.sin φ * Real.cos φ) *
          (Real.cos φ - Real.sin φ) by ring]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hprod) hdiff
    exact hneg.ne
  have havg : ∀ φ ∈ Set.Icc a b, c * Real.cos φ - (c + 1) * Real.sin φ ≠ 0 := fun φ hφ ↦ by
    rcases sin_neg_cos_pos_of_mem_fourthQuadrant (hsub hφ) with ⟨hsin, hcos⟩
    have hpos : 0 < c * Real.cos φ - (c + 1) * Real.sin φ := by nlinarith [hc.1]
    exact hpos.ne'
  obtain ⟨ε, hε, hmain⟩ := desingToric_not_periodic_small_C2 hc hC1 hab hfast havg
  refine ⟨ε, hε, fun {C2} hC2 {t₀ T} hT {φ ψ} hφ hφ_ode hψ_ode ↦ ?_⟩
  have hnot_int : ¬ ∃ m k : ℤ,
      φ (t₀ + T) = φ t₀ + 2 * Real.pi * m ∧ ψ (t₀ + T) = ψ t₀ + 2 * Real.pi * k := by
    rintro ⟨m, k, hm, hk⟩
    have h0 := hφ t₀ (Set.left_mem_Icc.mpr (by linarith))
    have h1 := hφ (t₀ + T) (Set.right_mem_Icc.mpr (by linarith))
    have ha := hsub (Set.left_mem_Icc.mpr hab)
    have hb := hsub (Set.right_mem_Icc.mpr hab)
    have hm0 : m = 0 := by
      have hlt : |(m : ℝ)| < 1 := by
        have hmul : 2 * Real.pi * |(m : ℝ)| < 2 * Real.pi * 1 := by
          rw [show 2 * Real.pi * |(m : ℝ)| = |2 * Real.pi * (m : ℝ)| by
            rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]]
          have hdiff : 2 * Real.pi * (m : ℝ) = φ (t₀ + T) - φ t₀ := by linarith
          rw [hdiff, abs_lt]
          constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, ha.1, hb.2, Real.pi_pos]
        exact lt_of_mul_lt_mul_left hmul (by positivity)
      have hml : |m| < 1 := by exact_mod_cast hlt
      rcases abs_lt.mp hml with ⟨hml1, hml2⟩
      omega
    rw [hm0, Int.cast_zero, mul_zero, add_zero] at hm
    exact hmain hC2 hT hφ hφ_ode hψ_ode ⟨k, hk, hm⟩
  exact ⟨hnot_int, fun heq ↦ hnot_int ((torusParam_eq_iff_exists_int hC1 hC2.1).mp heq)⟩

end

end Papers.arxiv_2601_18671
