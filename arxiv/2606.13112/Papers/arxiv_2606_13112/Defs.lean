module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umar Raza, Mohsan Raza, Rashid Ali,
   "Invariance of the Initial Coefficient Differences of Ma-Minda Convex Functions",
   arXiv:2606.13112, https://arxiv.org/abs/2606.13112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Maclaurin Coefficients, Inverse Coefficients, and Ma–Minda Subordinators

This module develops the Taylor/Maclaurin coefficient API at the origin (`Complex.maclaurinCoeff`),
the inverse Maclaurin coefficient API (`Complex.invMaclaurinCoeff`) together with its Koebe
one-quarter-disk power-series expansion for univalent functions in $\mathcal{S}$, the second- and
third-order Carathéodory parameterizations of $a_2, a_3$ and $A_2, A_3$ for Ma–Minda convex
functions in $\mathcal{C}(\Phi)$, and the Ma–Minda subordinator predicate
`Complex.IsMaMindaSubordinator` with its Schwarz-reflection conjugate symmetry
$\Phi(\overline{z}) = \overline{\Phi(z)}$ and real second Taylor coefficient $B_2 \in \mathbb{R}$.

## Main declarations

- `Complex.maclaurinCoeff`, `Complex.hasSum_maclaurinCoeff_on_ball`,
  `Complex.IsNormalizedAnalytic.hasSum_maclaurinCoeff`,
  `Complex.IsNormalizedAnalytic.hasSum_maclaurinCoeff_shift_two`: Maclaurin coefficients
  $a_n = f^{(n)}(0) / n!$ and convergent power-series expansions on discs and on the normalized
  analytic class $\mathcal{A}$.
- `Complex.invMaclaurinCoeff`, `Complex.IsSchlicht.differentiableOn_invFunOn_ball_quarter`,
  `Complex.IsSchlicht.rightInvOn_invFunOn_ball_quarter`,
  `Complex.IsSchlicht.hasSum_invMaclaurinCoeff_on_ball_quarter`,
  `Complex.IsSchlicht.hasSum_invMaclaurinCoeff_shift_two_on_ball_quarter`,
  `Complex.IsNormalizedAnalytic.invMaclaurinCoeff_two`,
  `Complex.IsNormalizedAnalytic.invMaclaurinCoeff_three`: inverse Maclaurin coefficients $A_n$,
  Koebe $1/4$-disk inverse series, and explicit formulas $A_2 = -a_2$, $A_3 = 2 a_2^2 - a_3$.
- `Complex.maclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap`,
  `Complex.invMaclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap`,
  `Complex.IsMaMindaConvex.exists_isNormalizedCaratheodory_maclaurinCoeff`: Carathéodory
  representations of $a_2, a_3$ and $A_2, A_3$ for Ma–Minda convex functions.
- `Complex.IsMaMindaSubordinator`, `Complex.IsMaMindaSubordinator.map_conj`,
  `Complex.IsMaMindaSubordinator.im_maclaurinCoeff_two`,
  `Complex.IsMaMindaSubordinator.maclaurinCoeff_two_eq_ofReal`,
  `Complex.isMaMindaSubordinator_cayleyCaratheodoryKernel`,
  `Complex.not_isMaMindaSubordinator_const`: Ma–Minda subordinator class, conjugate symmetry on the
  unit disk, reality of $B_2$, and positive/negative witnesses.

## Source correspondence

In `Convex.tex`:

- Section 1, `\label{1}` (lines 92–98): `Complex.maclaurinCoeff`, `Complex.maclaurinCoeff_def`,
  `Complex.maclaurinCoeff_zero_index`, `Complex.maclaurinCoeff_one_index`,
  `Complex.maclaurinCoeff_two`, `Complex.maclaurinCoeff_three`, `Complex.maclaurinCoeff_congr_nhds`,
  `Complex.hasSum_maclaurinCoeff_on_ball`, `Complex.IsNormalizedAnalytic.maclaurinCoeff_zero`,
  `Complex.IsNormalizedAnalytic.maclaurinCoeff_one`,
  `Complex.IsNormalizedAnalytic.hasSum_maclaurinCoeff`,
  `Complex.IsNormalizedAnalytic.hasSum_maclaurinCoeff_shift_two`.
- Section 1, `\label{equ34}` and `\label{A2}` (lines 254–263): `Complex.invMaclaurinCoeff`,
  `Complex.invMaclaurinCoeff_def`,
  `Complex.IsNormalizedAnalytic.invMaclaurinCoeff_eq_maclaurinCoeff`,
  `Complex.IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn`,
  `Complex.IsSchlicht.differentiableOn_invFunOn_ball_quarter`,
  `Complex.IsSchlicht.rightInvOn_invFunOn_ball_quarter`,
  `Complex.IsSchlicht.hasSum_invMaclaurinCoeff_on_ball_quarter`,
  `Complex.IsSchlicht.hasSum_invMaclaurinCoeff_shift_two_on_ball_quarter`,
  `Complex.IsNormalizedAnalytic.invMaclaurinCoeff_zero`,
  `Complex.IsNormalizedAnalytic.invMaclaurinCoeff_one`,
  `Complex.IsNormalizedAnalytic.invMaclaurinCoeff_two`,
  `Complex.IsNormalizedAnalytic.invMaclaurinCoeff_three`.
- Section 2, `\label{ma}`, `\label{p}`, `\label{a2}` (lines 348–364) and lines 623–627:
  `Complex.maclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap`,
  `Complex.invMaclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap`,
  `Complex.IsMaMindaConvex.exists_isNormalizedCaratheodory_maclaurinCoeff`.
- Abstract (lines 69–71) and Section 1 (lines 210–212): `Complex.IsMaMindaSubordinator`,
  `Complex.isMaMindaSubordinator_iff`, `Complex.IsMaMindaSubordinator.differentiableOn`,
  `Complex.IsMaMindaSubordinator.injOn`, `Complex.IsMaMindaSubordinator.conj_mem_image`,
  `Complex.IsMaMindaSubordinator.starConvex_image`, `Complex.IsMaMindaSubordinator.map_zero`,
  `Complex.IsMaMindaSubordinator.im_deriv_zero`, `Complex.IsMaMindaSubordinator.re_deriv_zero_pos`,
  `Complex.IsMaMindaSubordinator.deriv_zero_eq_ofReal`, `Complex.IsMaMindaSubordinator.map_conj`,
  `Complex.IsMaMindaSubordinator.im_maclaurinCoeff_two`,
  `Complex.IsMaMindaSubordinator.maclaurinCoeff_two_eq_ofReal`,
  `Complex.isMaMindaSubordinator_cayleyCaratheodoryKernel`,
  `Complex.not_isMaMindaSubordinator_const`.

-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2606_13112

/-! ### 1. Maclaurin coefficients and normalized Taylor series -/

section MaclaurinCoeff

/-- The `n`-th Maclaurin coefficient `f^{(n)}(0) / n!` of a complex function `f : ℂ → ℂ` at `0`. -/
noncomputable def maclaurinCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- Definitional formula for `Complex.maclaurinCoeff`. -/
theorem maclaurinCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    maclaurinCoeff f n = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  rw [maclaurinCoeff]

/-- The zeroth Maclaurin coefficient of `f` equals `f 0`. -/
@[simp, grind =]
theorem maclaurinCoeff_zero_index (f : ℂ → ℂ) : maclaurinCoeff f 0 = f 0 := by
  rw [maclaurinCoeff_def]
  simp

/-- The first Maclaurin coefficient of `f` equals `deriv f 0`. -/
@[simp, grind =]
theorem maclaurinCoeff_one_index (f : ℂ → ℂ) : maclaurinCoeff f 1 = deriv f 0 := by
  rw [maclaurinCoeff_def]
  simp

/-- The second Maclaurin coefficient of `f` equals `iteratedDeriv 2 f 0 / 2`. -/
theorem maclaurinCoeff_two (f : ℂ → ℂ) : maclaurinCoeff f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [maclaurinCoeff_def]
  norm_num [Nat.factorial]

/-- The third Maclaurin coefficient of `f` equals `iteratedDeriv 3 f 0 / 6`. -/
theorem maclaurinCoeff_three (f : ℂ → ℂ) : maclaurinCoeff f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [maclaurinCoeff_def]
  norm_num [Nat.factorial]

/-- `Complex.maclaurinCoeff f n` depends only on the germ of `f` at `0`. -/
theorem maclaurinCoeff_congr_nhds {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (n : ℕ) :
    maclaurinCoeff f₁ n = maclaurinCoeff f₂ n := by
  rw [maclaurinCoeff_def, maclaurinCoeff_def, h.iteratedDeriv_eq n]

/-- **Maclaurin expansion on an open disk.** Every function `f` complex differentiable on
`Metric.ball (0 : ℂ) r` expands as `∑' n, maclaurinCoeff f n * z ^ n = f z` for all
`z ∈ Metric.ball (0 : ℂ) r`. -/
theorem hasSum_maclaurinCoeff_on_ball {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    HasSum (fun n : ℕ ↦ maclaurinCoeff f n * z ^ n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ ?_
  rw [maclaurinCoeff_def]
  simp only [sub_zero, smul_eq_mul, div_eq_inv_mul]
  ring

/-- Every function `f` in `Complex.IsNormalizedAnalytic` satisfies `maclaurinCoeff f 0 = 0`. -/
theorem IsNormalizedAnalytic.maclaurinCoeff_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    maclaurinCoeff f 0 = 0 := by
  rw [maclaurinCoeff_zero_index, hf.map_zero]

/-- Every function `f` in `Complex.IsNormalizedAnalytic` satisfies `maclaurinCoeff f 1 = 1`. -/
theorem IsNormalizedAnalytic.maclaurinCoeff_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    maclaurinCoeff f 1 = 1 := by
  rw [maclaurinCoeff_one_index, hf.deriv_zero]

/-- Every function `f` in `Complex.IsNormalizedAnalytic` has convergent Maclaurin series on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalytic.hasSum_maclaurinCoeff {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ maclaurinCoeff f n * z ^ n) (f z) :=
  hasSum_maclaurinCoeff_on_ball hf.differentiableOn hz

/-- Shifted Maclaurin expansion `f(z) - z = ∑_{n=0}^∞ a_{n+2} z^{n+2}` for
`f ∈ Complex.IsNormalizedAnalytic` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalytic.hasSum_maclaurinCoeff_shift_two {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ maclaurinCoeff f (n + 2) * z ^ (n + 2)) (f z - z) := by
  have hsum := (hasSum_nat_add_iff' 2).mpr (IsNormalizedAnalytic.hasSum_maclaurinCoeff hf hz)
  simpa [Finset.sum_range_succ, IsNormalizedAnalytic.maclaurinCoeff_zero hf,
    IsNormalizedAnalytic.maclaurinCoeff_one hf] using hsum

end MaclaurinCoeff

/-! ### 2. Inverse Maclaurin coefficients and Koebe quarter-disk expansion -/

section InvMaclaurinCoeff

/-- The `n`-th inverse Maclaurin coefficient `A_n(f)`: the `n`-th Maclaurin coefficient of the
canonical local holomorphic inverse `Complex.localInvZero f` at `0`. -/
noncomputable def invMaclaurinCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  maclaurinCoeff (localInvZero f) n

/-- Definitional formula for `Complex.invMaclaurinCoeff`. -/
theorem invMaclaurinCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    invMaclaurinCoeff f n = maclaurinCoeff (localInvZero f) n := by
  rw [invMaclaurinCoeff]

/-- For `f ∈ Complex.IsNormalizedAnalytic`, `invMaclaurinCoeff f n` agrees with `maclaurinCoeff g n`
for every local holomorphic inverse `g` of `f` at `0`. -/
theorem IsNormalizedAnalytic.invMaclaurinCoeff_eq_maclaurinCoeff {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) (n : ℕ) :
    invMaclaurinCoeff f n = maclaurinCoeff g n := by
  rw [invMaclaurinCoeff_def]
  exact maclaurinCoeff_congr_nhds
    (hf.eq_eventuallyEq_of_isLocalInverseAtZero hf.localInvZero_spec hg) n

/-- For `f ∈ Complex.IsSchlicht`, `invMaclaurinCoeff f n` agrees with the `n`-th Maclaurin
coefficient of the global inverse `Function.invFunOn f (Metric.ball 0 1)`. -/
theorem IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn {f : ℂ → ℂ} (hf : IsSchlicht f)
    (n : ℕ) :
    invMaclaurinCoeff f n = maclaurinCoeff (Function.invFunOn f (Metric.ball 0 1)) n :=
  IsNormalizedAnalytic.invMaclaurinCoeff_eq_maclaurinCoeff hf.isNormalizedAnalytic
    hf.isLocalInverseAtZero_invFunOn n

/-- By Koebe's one-quarter theorem, for every `f ∈ Complex.IsSchlicht`, the inverse
`Function.invFunOn f (Metric.ball 0 1)` is complex differentiable on `Metric.ball (0 : ℂ) (1 / 4)`.
-/
theorem IsSchlicht.differentiableOn_invFunOn_ball_quarter {f : ℂ → ℂ} (hf : IsSchlicht f) :
    DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1)) (Metric.ball 0 (1 / 4)) :=
  (DifferentiableOn.invFunOn hf.differentiableOn isOpen_ball hf.injOn).mono
    (ball_one_fourth_subset_image_of_isSchlicht hf)

/-- By Koebe's one-quarter theorem, `Function.invFunOn f (Metric.ball 0 1)` is a right inverse of
`f` throughout `Metric.ball (0 : ℂ) (1 / 4)` for every `f ∈ Complex.IsSchlicht`. -/
theorem IsSchlicht.rightInvOn_invFunOn_ball_quarter {f : ℂ → ℂ} (hf : IsSchlicht f) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (1 / 4)) :
    f (Function.invFunOn f (Metric.ball 0 1) w) = w :=
  Function.invFunOn_eq (ball_one_fourth_subset_image_of_isSchlicht hf hw)

/-- Convergent Maclaurin expansion of `Function.invFunOn f (Metric.ball 0 1)` on the Koebe disk
`Metric.ball (0 : ℂ) (1 / 4)` for `f ∈ Complex.IsSchlicht`. -/
theorem IsSchlicht.hasSum_invMaclaurinCoeff_on_ball_quarter {f : ℂ → ℂ} (hf : IsSchlicht f)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ invMaclaurinCoeff f n * w ^ n)
      (Function.invFunOn f (Metric.ball 0 1) w) := by
  refine (hasSum_maclaurinCoeff_on_ball
    (IsSchlicht.differentiableOn_invFunOn_ball_quarter hf) hw).congr_fun fun n ↦ ?_
  rw [IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn hf n]

/-- Every function `f` in `Complex.IsNormalizedAnalytic` satisfies `invMaclaurinCoeff f 0 = 0`. -/
theorem IsNormalizedAnalytic.invMaclaurinCoeff_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invMaclaurinCoeff f 0 = 0 := by
  rw [invMaclaurinCoeff_def, maclaurinCoeff_zero_index]
  exact (isLocalInverseAtZero_iff.mp hf.localInvZero_spec).2.1

/-- Every function `f` in `Complex.IsNormalizedAnalytic` satisfies `invMaclaurinCoeff f 1 = 1`. -/
theorem IsNormalizedAnalytic.invMaclaurinCoeff_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invMaclaurinCoeff f 1 = 1 := by
  rw [invMaclaurinCoeff_def, maclaurinCoeff_one_index]
  exact hf.deriv_localInv_zero hf.localInvZero_spec

/-- Shifted inverse Maclaurin expansion `f⁻¹(w) - w = ∑_{n=0}^∞ A_{n+2} w^{n+2}` on the Koebe disk
`Metric.ball (0 : ℂ) (1 / 4)` for `f ∈ Complex.IsSchlicht`. -/
theorem IsSchlicht.hasSum_invMaclaurinCoeff_shift_two_on_ball_quarter {f : ℂ → ℂ}
    (hf : IsSchlicht f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ invMaclaurinCoeff f (n + 2) * w ^ (n + 2))
      (Function.invFunOn f (Metric.ball 0 1) w - w) := by
  have hsum := (hasSum_nat_add_iff' 2).mpr
    (IsSchlicht.hasSum_invMaclaurinCoeff_on_ball_quarter hf hw)
  have h0 := IsNormalizedAnalytic.invMaclaurinCoeff_zero hf.isNormalizedAnalytic
  have h1 := IsNormalizedAnalytic.invMaclaurinCoeff_one hf.isNormalizedAnalytic
  simpa [Finset.sum_range_succ, h0, h1] using hsum

/-- Second inverse Maclaurin coefficient identity `A_2 = -a_2` for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.invMaclaurinCoeff_two {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invMaclaurinCoeff f 2 = -maclaurinCoeff f 2 := by
  rw [invMaclaurinCoeff_def, maclaurinCoeff_two, maclaurinCoeff_two]
  exact hf.iteratedDeriv_two_localInv_zero_div_two hf.localInvZero_spec

/-- Third inverse Maclaurin coefficient identity `A_3 = 2 a_2^2 - a_3` for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.invMaclaurinCoeff_three {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invMaclaurinCoeff f 3 = 2 * (maclaurinCoeff f 2) ^ 2 - maclaurinCoeff f 3 := by
  rw [invMaclaurinCoeff_def, maclaurinCoeff_three, maclaurinCoeff_two, maclaurinCoeff_three]
  exact hf.iteratedDeriv_three_localInv_zero_div_six hf.localInvZero_spec

end InvMaclaurinCoeff

/-! ### 3. Ma–Minda Carathéodory second and third coefficient formulas -/

section MaMindaMaclaurinCoeff

/-- **Ma–Minda second and third Maclaurin coefficient identities.** Under
`1 + z * f''(z) / f'(z) = Φ (cayleySchwarzMap p z)` on `Metric.ball (0 : ℂ) 1` for holomorphic `Φ`
with `Φ 0 = 1`, `f ∈ Complex.IsNormalizedAnalytic` with `deriv f ≠ 0`, and
`p ∈ Complex.IsNormalizedCaratheodory`, expresses `maclaurinCoeff f 2` and `maclaurinCoeff f 3`
explicitly in terms of `Φ` and `p`. -/
theorem maclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap {Φ f p : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap p z)) :
    maclaurinCoeff f 2 = (maclaurinCoeff Φ 1 / 4) * maclaurinCoeff p 1 ∧
      maclaurinCoeff f 3 =
        ((-maclaurinCoeff Φ 1 + (maclaurinCoeff Φ 1) ^ 2 + maclaurinCoeff Φ 2) / 24) *
            (maclaurinCoeff p 1) ^ 2 +
          (maclaurinCoeff Φ 1 / 12) * maclaurinCoeff p 2 := by
  simp only [maclaurinCoeff_one_index, maclaurinCoeff_two, maclaurinCoeff_three]
  exact coeff_two_three_of_eq_comp_cayleySchwarzMap hΦ hΦ0 hf hf' hp heq

/-- **Ma–Minda second and third inverse Maclaurin coefficient identities.** Under
`1 + z * f''(z) / f'(z) = Φ (cayleySchwarzMap p z)` on `Metric.ball (0 : ℂ) 1` for holomorphic `Φ`
with `Φ 0 = 1`, `f ∈ Complex.IsNormalizedAnalytic` with `deriv f ≠ 0`, and
`p ∈ Complex.IsNormalizedCaratheodory`, expresses `invMaclaurinCoeff f 2` and
`invMaclaurinCoeff f 3` explicitly in terms of `Φ` and `p`. -/
theorem invMaclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap {Φ f p : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap p z)) :
    invMaclaurinCoeff f 2 = -(maclaurinCoeff Φ 1 / 4) * maclaurinCoeff p 1 ∧
      invMaclaurinCoeff f 3 =
        ((2 * (maclaurinCoeff Φ 1) ^ 2 + maclaurinCoeff Φ 1 - maclaurinCoeff Φ 2) / 24) *
            (maclaurinCoeff p 1) ^ 2 -
          (maclaurinCoeff Φ 1 / 12) * maclaurinCoeff p 2 := by
  obtain ⟨ha2, ha3⟩ := maclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap hΦ hΦ0 hf hf' hp heq
  rw [IsNormalizedAnalytic.invMaclaurinCoeff_two hf,
    IsNormalizedAnalytic.invMaclaurinCoeff_three hf, ha2, ha3]
  constructor <;> ring

/-- **Joint Carathéodory parameterization for `IsMaMindaConvex`.** For `f ∈ IsMaMindaConvex Φ` with
`Φ` complex differentiable on `Metric.ball (0 : ℂ) 1` and `Φ 0 = 1`, there exists
`p ∈ Complex.IsNormalizedCaratheodory` realizing
`1 + z * f''(z) / f'(z) = Φ (cayleySchwarzMap p z)` on `Metric.ball (0 : ℂ) 1`, together with the
closed-form expressions for `a_2, a_3, A_2, A_3`. -/
theorem IsMaMindaConvex.exists_isNormalizedCaratheodory_maclaurinCoeff {Φ f : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1) (hf : IsMaMindaConvex Φ f) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap p z)) ∧
      maclaurinCoeff f 2 = (maclaurinCoeff Φ 1 / 4) * maclaurinCoeff p 1 ∧
      maclaurinCoeff f 3 =
        ((-maclaurinCoeff Φ 1 + (maclaurinCoeff Φ 1) ^ 2 + maclaurinCoeff Φ 2) / 24) *
            (maclaurinCoeff p 1) ^ 2 +
          (maclaurinCoeff Φ 1 / 12) * maclaurinCoeff p 2 ∧
      invMaclaurinCoeff f 2 = -(maclaurinCoeff Φ 1 / 4) * maclaurinCoeff p 1 ∧
      invMaclaurinCoeff f 3 =
        ((2 * (maclaurinCoeff Φ 1) ^ 2 + maclaurinCoeff Φ 1 - maclaurinCoeff Φ 2) / 24) *
            (maclaurinCoeff p 1) ^ 2 -
          (maclaurinCoeff Φ 1 / 12) * maclaurinCoeff p 2 := by
  obtain ⟨p, hp, heq, _, _⟩ := hf.exists_isNormalizedCaratheodory_coeff_two_three hΦ hΦ0
  obtain ⟨ha2, ha3⟩ := maclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap hΦ hΦ0
    hf.isNormalizedAnalytic (fun _ hz ↦ hf.deriv_ne_zero hz) hp heq
  obtain ⟨hA2, hA3⟩ := invMaclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap hΦ hΦ0
    hf.isNormalizedAnalytic (fun _ hz ↦ hf.deriv_ne_zero hz) hp heq
  exact ⟨p, hp, heq, ha2, ha3, hA2, hA3⟩

end MaMindaMaclaurinCoeff

/-! ### 4. Ma–Minda subordinator class, conjugate symmetry, and real second coefficient -/

section MaMindaSubordinator

/-- The Ma–Minda subordinator class on `Metric.ball (0 : ℂ) 1`: holomorphic univalent functions `Φ`
on the open unit disk whose image `Φ '' Metric.ball 0 1` is symmetric with respect to the real axis
and star-convex with respect to `Φ 0 = 1`, normalized with real positive derivative at `0`. -/
def IsMaMindaSubordinator (Φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧
    Set.InjOn Φ (Metric.ball 0 1) ∧
    (∀ w ∈ Φ '' Metric.ball 0 1, starRingEnd ℂ w ∈ Φ '' Metric.ball 0 1) ∧
    StarConvex ℝ (1 : ℂ) (Φ '' Metric.ball 0 1) ∧
    Φ 0 = 1 ∧
    (deriv Φ 0).im = 0 ∧
    0 < (deriv Φ 0).re

/-- Definitional characterization of `Complex.IsMaMindaSubordinator`. -/
@[simp, grind =]
theorem isMaMindaSubordinator_iff {Φ : ℂ → ℂ} :
    IsMaMindaSubordinator Φ ↔
      DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧
        Set.InjOn Φ (Metric.ball 0 1) ∧
        (∀ w ∈ Φ '' Metric.ball 0 1, starRingEnd ℂ w ∈ Φ '' Metric.ball 0 1) ∧
        StarConvex ℝ (1 : ℂ) (Φ '' Metric.ball 0 1) ∧
        Φ 0 = 1 ∧
        (deriv Φ 0).im = 0 ∧
        0 < (deriv Φ 0).re :=
  Iff.rfl

/-- Every Ma–Minda subordinator is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaSubordinator.differentiableOn {Φ : ℂ → ℂ} (hΦ : IsMaMindaSubordinator Φ) :
    DifferentiableOn ℂ Φ (Metric.ball 0 1) := hΦ.1

/-- Every Ma–Minda subordinator is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaSubordinator.injOn {Φ : ℂ → ℂ} (hΦ : IsMaMindaSubordinator Φ) :
    Set.InjOn Φ (Metric.ball 0 1) := hΦ.2.1

/-- The image of `Metric.ball (0 : ℂ) 1` under a Ma–Minda subordinator is closed under complex
conjugation. -/
theorem IsMaMindaSubordinator.conj_mem_image {Φ : ℂ → ℂ} (hΦ : IsMaMindaSubordinator Φ) {w : ℂ}
    (hw : w ∈ Φ '' Metric.ball 0 1) : starRingEnd ℂ w ∈ Φ '' Metric.ball 0 1 := hΦ.2.2.1 w hw

/-- The image of `Metric.ball (0 : ℂ) 1` under a Ma–Minda subordinator is star-convex over `ℝ`
with respect to `1 : ℂ`. -/
theorem IsMaMindaSubordinator.starConvex_image {Φ : ℂ → ℂ} (hΦ : IsMaMindaSubordinator Φ) :
    StarConvex ℝ (1 : ℂ) (Φ '' Metric.ball 0 1) := hΦ.2.2.2.1

/-- Every Ma–Minda subordinator maps `0` to `1`. -/
theorem IsMaMindaSubordinator.map_zero {Φ : ℂ → ℂ} (hΦ : IsMaMindaSubordinator Φ) : Φ 0 = 1 :=
  hΦ.2.2.2.2.1

/-- Every Ma–Minda subordinator has real derivative at `0`: `(deriv Φ 0).im = 0`. -/
theorem IsMaMindaSubordinator.im_deriv_zero {Φ : ℂ → ℂ} (hΦ : IsMaMindaSubordinator Φ) :
    (deriv Φ 0).im = 0 := hΦ.2.2.2.2.2.1

/-- Every Ma–Minda subordinator has strictly positive real part of its derivative at `0`. -/
theorem IsMaMindaSubordinator.re_deriv_zero_pos {Φ : ℂ → ℂ} (hΦ : IsMaMindaSubordinator Φ) :
    0 < (deriv Φ 0).re := hΦ.2.2.2.2.2.2

/-- For every Ma–Minda subordinator `Φ`, `deriv Φ 0` equals the real cast `((deriv Φ 0).re : ℂ)`. -/
theorem IsMaMindaSubordinator.deriv_zero_eq_ofReal {Φ : ℂ → ℂ} (hΦ : IsMaMindaSubordinator Φ) :
    deriv Φ 0 = ((deriv Φ 0).re : ℂ) :=
  Complex.ext rfl (by simp [hΦ.im_deriv_zero])

private lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ z)) :
    HasDerivAt (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ f') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hconj_nhds : Tendsto (fun w : ℂ ↦ starRingEnd ℂ w) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun w hw hcw ↦
          hw (by simpa using congrArg (starRingEnd ℂ) hcw))⟩
  have htend : Tendsto (fun w ↦ starRingEnd ℂ (slope f (starRingEnd ℂ z) (starRingEnd ℂ w)))
      (𝓝[≠] z) (𝓝 (starRingEnd ℂ f')) :=
    Complex.continuous_conj.continuousAt.tendsto.comp (hf.comp hconj_nhds)
  refine htend.congr fun w ↦ ?_
  rw [slope_def_field, slope_def_field, map_div₀, map_sub, map_sub,
    RingHomCompTriple.comp_apply, RingHom.id_apply,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- **Conjugate symmetry of Ma–Minda subordinators.** Every `Φ ∈ Complex.IsMaMindaSubordinator`
satisfies `Φ (conj z) = conj (Φ z)` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaSubordinator.map_conj {Φ : ℂ → ℂ} (hΦ : IsMaMindaSubordinator Φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z) := by
  let Ψ : ℂ → ℂ := fun w ↦ starRingEnd ℂ (Φ (starRingEnd ℂ w))
  have hconj_mem : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 :=
    fun hw ↦ by rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff]
  have hΨ_hasDeriv : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt Ψ (starRingEnd ℂ (deriv Φ (starRingEnd ℂ w))) w := fun w hw ↦
    hasDerivAt_conj_comp_conj
      (hΦ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hconj_mem hw))).hasDerivAt
  have hΨ_diff : DifferentiableOn ℂ Ψ (Metric.ball 0 1) :=
    fun w hw ↦ (hΨ_hasDeriv w hw).differentiableAt.differentiableWithinAt
  have hΨ0 : Ψ 0 = Φ 0 := by simp [Ψ, hΦ.map_zero]
  have hΨ_sub : Ψ '' Metric.ball 0 1 ⊆ Φ '' Metric.ball 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hΦ.conj_mem_image ⟨starRingEnd ℂ w, hconj_mem hw, rfl⟩
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp
    (isSubordinate_of_injOn hΨ_diff hΦ.differentiableOn hΦ.injOn hΨ0 hΨ_sub)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hΦ_d0 : HasDerivAt Φ (deriv Φ 0) (ω 0) := by
    rw [hω.map_zero]
    exact (hΦ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hω_d0 : HasDerivAt ω (deriv ω 0) 0 :=
    (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hd_eq : starRingEnd ℂ (deriv Φ 0) = deriv Φ 0 * deriv ω 0 := by
    have hL : deriv Ψ 0 = starRingEnd ℂ (deriv Φ 0) := by
      simpa using (hΨ_hasDeriv 0 h0).deriv
    have hR : deriv (Φ ∘ ω) 0 = deriv Φ 0 * deriv ω 0 := (hΦ_d0.comp 0 hω_d0).deriv
    exact hL.symm.trans ((heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq.trans hR)
  have hdΦ_conj : starRingEnd ℂ (deriv Φ 0) = deriv Φ 0 := by
    rw [hΦ.deriv_zero_eq_ofReal, conj_ofReal]
  have hdΦ_ne : deriv Φ 0 ≠ 0 := by
    rw [hΦ.deriv_zero_eq_ofReal]
    exact ofReal_ne_zero.mpr hΦ.re_deriv_zero_pos.ne'
  have hdω0 : deriv ω 0 = 1 := mul_left_cancel₀ hdΦ_ne (by linear_combination -hd_eq + hdΦ_conj)
  have hψ_diff : DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hψ_max : IsMaxOn (norm ∘ dslope ω 0) (Metric.ball 0 1) 0 := fun w hw ↦ by
    simp only [Function.comp_apply, dslope_same, hdω0, norm_one]
    exact hω.norm_dslope_le_one hw
  have hψ_const : Set.EqOn (dslope ω 0) (Function.const ℂ (dslope ω 0 0)) (Metric.ball 0 1) :=
    eq_const_of_exists_max hψ_diff h0 hψ_max
  have hω_id : ∀ w ∈ Metric.ball (0 : ℂ) 1, ω w = w := fun w hw ↦ by
    have h := sub_smul_dslope ω 0 w
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero, hψ_const hw, Function.const_apply,
      dslope_same, hdω0, mul_one] at h
    exact h.symm
  have heq_conj := heq (hconj_mem hz)
  simp only [Ψ, Function.comp_apply, RingHomCompTriple.comp_apply, RingHom.id_apply,
    hω_id (starRingEnd ℂ z) (hconj_mem hz)] at heq_conj
  exact heq_conj.symm

/-- Every Ma–Minda subordinator `Φ` has real second Maclaurin coefficient:
`(maclaurinCoeff Φ 2).im = 0`. -/
theorem IsMaMindaSubordinator.im_maclaurinCoeff_two {Φ : ℂ → ℂ} (hΦ : IsMaMindaSubordinator Φ) :
    (maclaurinCoeff Φ 2).im = 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hconj_mem : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 :=
    fun hw ↦ by rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff]
  have hΦ_sym : Set.EqOn Φ (fun w ↦ starRingEnd ℂ (Φ (starRingEnd ℂ w))) (Metric.ball 0 1) :=
    fun w hw ↦ by
      dsimp only
      rw [hΦ.map_conj hw, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hd1_sym : deriv Φ =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ starRingEnd ℂ (deriv Φ (starRingEnd ℂ w)) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    have hdΨ := hasDerivAt_conj_comp_conj
      (hΦ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hconj_mem hw))).hasDerivAt
    exact (hΦ_sym.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq.trans hdΨ.deriv
  have hd2_0 : HasDerivAt (deriv Φ) (deriv (deriv Φ) 0) (starRingEnd ℂ (0 : ℂ)) := by
    rw [RingHom.map_zero]
    exact ((hΦ.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hd2_conj : deriv (deriv Φ) 0 = starRingEnd ℂ (deriv (deriv Φ) 0) :=
    hd1_sym.deriv_eq.trans (hasDerivAt_conj_comp_conj hd2_0).deriv
  have hcoeff_conj : starRingEnd ℂ (maclaurinCoeff Φ 2) = maclaurinCoeff Φ 2 := by
    rw [maclaurinCoeff_two, iteratedDeriv_succ, iteratedDeriv_one, map_div₀, map_ofNat, ← hd2_conj]
  exact conj_eq_iff_im.mp hcoeff_conj

/-- For every Ma–Minda subordinator `Φ`, `maclaurinCoeff Φ 2` equals the real cast
`((maclaurinCoeff Φ 2).re : ℂ)`. -/
theorem IsMaMindaSubordinator.maclaurinCoeff_two_eq_ofReal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) : maclaurinCoeff Φ 2 = ((maclaurinCoeff Φ 2).re : ℂ) :=
  Complex.ext rfl (by simp [hΦ.im_maclaurinCoeff_two])

/-- Positive non-vacuity witness: the extremal Cayley–Carathéodory kernel `z ↦ (1 + z) / (1 - z)`
is a Ma–Minda subordinator. -/
theorem isMaMindaSubordinator_cayleyCaratheodoryKernel :
    IsMaMindaSubordinator cayleyCaratheodoryKernel := by
  have hdiff : DifferentiableOn ℂ cayleyCaratheodoryKernel (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp isCaratheodoryOnDisc_cayleyCaratheodoryKernel).1
  have hinj : Set.InjOn cayleyCaratheodoryKernel (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    simp only [cayleyCaratheodoryKernel_apply] at heq
    have h1 : 1 - z₁ ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz₁)).ne_zero
    have h2 : 1 - z₂ ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz₂)).ne_zero
    rw [div_eq_div_iff h1 h2] at heq
    linear_combination heq / 2
  have himg : cayleyCaratheodoryKernel '' Metric.ball 0 1 = {w : ℂ | 0 < w.re} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz
    · intro hw
      have hw_pos : 0 < w.re := hw
      have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg re h0
        simp only [add_re, one_re, zero_re] at hre
        linarith
      let z : ℂ := (w - 1) / (w + 1)
      have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        dsimp only [z]
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hw1)]
        have hdiff_sq : ‖w + 1‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * w.re := by
          simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, one_re, add_im, sub_im,
            one_im]
          ring
        nlinarith [norm_nonneg (w - 1), norm_pos_iff.mpr hw1]
      refine ⟨z, hz_mem, ?_⟩
      have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz_mem)).ne_zero
      rw [cayleyCaratheodoryKernel_apply]
      dsimp only [z] at h1z ⊢
      field_simp [hw1, h1z]
      ring
  have hd0 : deriv cayleyCaratheodoryKernel 0 = 2 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  refine ⟨hdiff, hinj, ?_, ?_, cayleyCaratheodoryKernel_zero, by simp [hd0], by norm_num [hd0]⟩
  · rw [himg]
    intro w hw
    simpa using hw
  · rw [himg]
    intro w hw a b ha hb hab
    have hw_pos : 0 < w.re := hw
    have hre : (a • (1 : ℂ) + b • w).re = a + b * w.re := by simp [Complex.real_smul]
    change 0 < (a • (1 : ℂ) + b • w).re
    rw [hre]
    rcases hb.eq_or_lt with rfl | hb_pos
    · linarith
    · nlinarith

/-- Negative non-tautology witness: no constant function is a Ma–Minda subordinator. -/
theorem not_isMaMindaSubordinator_const (c : ℂ) : ¬ IsMaMindaSubordinator (fun _ ↦ c) := by
  intro hc
  have hpos := hc.re_deriv_zero_pos
  rw [deriv_const, zero_re] at hpos
  exact lt_irrefl 0 hpos

end MaMindaSubordinator

end Papers.arxiv_2606_13112
