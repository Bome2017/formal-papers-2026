module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Naplekov, Yury Bezruk, Vladimir
   Yanovsky, "Coordinate and Momentum Distributions of a Small Composite System",
   arXiv:2607.27244 (v1), https://arxiv.org/abs/2607.27244v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27244.System
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Three-Body Shell Coordinate Distribution

This module formalizes the exact three-particle ($N = 3$) shell coordinate domain, its
seven-branch piecewise polynomial density formula, and the normalization factor from Section 4
of Naplekov, Bezruk, and Yanovsky (`arXiv:2607.27244v1`).

## Main declarations

- `Papers.arxiv_2607_27244.threeBodyDomain`: shifted two-dimensional admissible domain
  $(u_1, u_2) = (x_1 - X, x_2 - X)$ for $N = 3$ internal particles at shell position $X$.
- `Papers.arxiv_2607_27244.mem_threeBodyDomain_iff_isAdmissibleCoord`: equivalence between
  membership in `threeBodyDomain` and existence of a third particle coordinate $x_3$ yielding
  an admissible configuration in the center-of-mass frame.
- `Papers.arxiv_2607_27244.threeBodyUnnormArea`: unnormalized shell coordinate distribution
  defined as the Lebesgue area of `threeBodyDomain`.
- `Papers.arxiv_2607_27244.threeBodyUnnormPiecewise`: explicit seven-segment piecewise
  quadratic formula (Eq. `eq3`) covering both $m_3 < m_1 + m_2$ and $m_1 + m_2 \le m_3$.
- `Papers.arxiv_2607_27244.threeBodyUnnormArea_eq_piecewise`: proof that the Fubini section
  area equals `threeBodyUnnormPiecewise` for all $0 < m_1 \le m_2 \le m_3$ and $X \in \mathbb{R}$.
- `Papers.arxiv_2607_27244.threeBodyNormConst`, `Papers.arxiv_2607_27244.threeBodyDensity`:
  normalization constant (Eq. `eq4`) and normalized three-body shell coordinate density.

## Source correspondence

- `NBYar.tex:129-131` (Fig. `ODO-fig2`): `threeBodyDomain`,
  `mem_threeBodyDomain_iff_isAdmissibleCoord`, and `threeBodyUnnormArea`.
- `NBYar.tex:133-160` (Eq. `eq3`): `threeBodyUnnormPiecewise` and
  `threeBodyUnnormArea_eq_piecewise`.
- `NBYar.tex:162-166` (Eq. `eq4`): `threeBodyNormConst` and `threeBodyDensity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27244

open MeasureTheory Real Set

/-! ### Shifted Three-Body Admissible Domain -/

/-- Shifted two-dimensional admissible region in `(u₁, u₂) = (x₁ - X, x₂ - X)` for `N = 3`
internal particles of masses `m₁, m₂, m₃` inside a shell of mass `M` and half-length `R` at
shell coordinate `X` (`NBYar.tex:129-131`, Fig. `ODO-fig2`). -/
def threeBodyDomain (M R m₁ m₂ m₃ X : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    -R ≤ p.1 ∧ p.1 ≤ R ∧
    -R ≤ p.2 ∧ p.2 ≤ R ∧
    -m₃ * R ≤ (M + m₁ + m₂ + m₃) * X + m₁ * p.1 + m₂ * p.2 ∧
    (M + m₁ + m₂ + m₃) * X + m₁ * p.1 + m₂ * p.2 ≤ m₃ * R}

lemma threeBodyDomain_def (M R m₁ m₂ m₃ X : ℝ) :
    threeBodyDomain M R m₁ m₂ m₃ X =
      {p : ℝ × ℝ |
        -R ≤ p.1 ∧ p.1 ≤ R ∧
        -R ≤ p.2 ∧ p.2 ≤ R ∧
        -m₃ * R ≤ (M + m₁ + m₂ + m₃) * X + m₁ * p.1 + m₂ * p.2 ∧
        (M + m₁ + m₂ + m₃) * X + m₁ * p.1 + m₂ * p.2 ≤ m₃ * R} := rfl

@[simp]
lemma mem_threeBodyDomain_iff (M R m₁ m₂ m₃ X u₁ u₂ : ℝ) :
    (u₁, u₂) ∈ threeBodyDomain M R m₁ m₂ m₃ X ↔
      -R ≤ u₁ ∧ u₁ ≤ R ∧
      -R ≤ u₂ ∧ u₂ ≤ R ∧
      -m₃ * R ≤ (M + m₁ + m₂ + m₃) * X + m₁ * u₁ + m₂ * u₂ ∧
      (M + m₁ + m₂ + m₃) * X + m₁ * u₁ + m₂ * u₂ ≤ m₃ * R := Iff.rfl

/-- Equivalence between membership of `(u₁, u₂)` in `threeBodyDomain` and existence of a third
particle coordinate `x₃` such that `(X + u₁, X + u₂, x₃)` is an admissible coordinate
configuration for a 3-particle `CompositeSystem` in the center-of-mass frame. -/
theorem mem_threeBodyDomain_iff_isAdmissibleCoord (sys : CompositeSystem) (hN : sys.N = 3)
    (X u₁ u₂ : ℝ) :
    (u₁, u₂) ∈ threeBodyDomain sys.M sys.R (sys.m (Fin.cast hN.symm 0))
        (sys.m (Fin.cast hN.symm 1)) (sys.m (Fin.cast hN.symm 2)) X ↔
      ∃ x₃ : ℝ, sys.IsAdmissibleCoord X (fun i ↦ ![X + u₁, X + u₂, x₃] (Fin.cast hN i)) := by
  let e : Fin sys.N ≃ Fin 3 := finCongr hN
  let m₁ := sys.m (Fin.cast hN.symm 0)
  let m₂ := sys.m (Fin.cast hN.symm 1)
  let m₃ := sys.m (Fin.cast hN.symm 2)
  have hm₃ : 0 < m₃ := sys.hm _
  have hsum : ∀ x₃ : ℝ,
      (∑ i : Fin sys.N, sys.m i * ![X + u₁, X + u₂, x₃] (Fin.cast hN i)) =
        m₁ * (X + u₁) + m₂ * (X + u₂) + m₃ * x₃ := by
    intro x₃
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three]
    simp [e, m₁, m₂, m₃]
  constructor
  · rw [mem_threeBodyDomain_iff]
    rintro ⟨hu₁l, hu₁u, hu₂l, hu₂u, hlow, hhigh⟩
    let S := sys.M + m₁ + m₂ + m₃
    refine ⟨X - (S * X + m₁ * u₁ + m₂ * u₂) / m₃, ?_, ?_⟩
    · intro i
      dsimp only
      have hi : e i = 0 ∨ e i = 1 ∨ e i = 2 := by
        generalize e i = j
        fin_cases j <;> simp
      rcases hi with h0 | h1 | h2
      · have hci : Fin.cast hN i = 0 := h0
        rw [hci]
        change X - sys.R ≤ X + u₁ ∧ X + u₁ ≤ X + sys.R
        constructor <;> linarith
      · have hci : Fin.cast hN i = 1 := h1
        rw [hci]
        change X - sys.R ≤ X + u₂ ∧ X + u₂ ≤ X + sys.R
        constructor <;> linarith
      · have hci : Fin.cast hN i = 2 := h2
        rw [hci]
        change X - sys.R ≤ X - (S * X + m₁ * u₁ + m₂ * u₂) / m₃ ∧
          X - (S * X + m₁ * u₁ + m₂ * u₂) / m₃ ≤ X + sys.R
        have hdiv_hi : (S * X + m₁ * u₁ + m₂ * u₂) / m₃ ≤ sys.R := by
          rw [div_le_iff₀ hm₃]
          dsimp only [S, m₁, m₂, m₃]
          linarith
        have hdiv_lo : -sys.R ≤ (S * X + m₁ * u₁ + m₂ * u₂) / m₃ := by
          rw [le_div_iff₀ hm₃]
          dsimp only [S, m₁, m₂, m₃]
          linarith
        constructor <;> linarith
    · rw [CompositeSystem.centerOfMass_eq_zero_iff, hsum]
      have hmul : m₃ * ((S * X + m₁ * u₁ + m₂ * u₂) / m₃) = S * X + m₁ * u₁ + m₂ * u₂ :=
        mul_div_cancel₀ _ hm₃.ne'
      dsimp only [S] at hmul ⊢
      linarith
  · rintro ⟨x₃, hconf, hcom⟩
    rw [mem_threeBodyDomain_iff]
    rw [CompositeSystem.centerOfMass_eq_zero_iff, hsum] at hcom
    have h0 := hconf (e.symm 0)
    have h1 := hconf (e.symm 1)
    have h2 := hconf (e.symm 2)
    dsimp only at h0 h1 h2
    have hc0 : Fin.cast hN (e.symm 0) = 0 := by ext; simp [e]
    have hc1 : Fin.cast hN (e.symm 1) = 1 := by ext; simp [e]
    have hc2 : Fin.cast hN (e.symm 2) = 2 := by ext; simp [e]
    rw [hc0] at h0
    rw [hc1] at h1
    rw [hc2] at h2
    change X - sys.R ≤ X + u₁ ∧ X + u₁ ≤ X + sys.R at h0
    change X - sys.R ≤ X + u₂ ∧ X + u₂ ≤ X + sys.R at h1
    change X - sys.R ≤ x₃ ∧ x₃ ≤ X + sys.R at h2
    have hle1 : m₃ * (X - sys.R) ≤ m₃ * x₃ := mul_le_mul_of_nonneg_left h2.1 hm₃.le
    have hle2 : m₃ * x₃ ≤ m₃ * (X + sys.R) := mul_le_mul_of_nonneg_left h2.2 hm₃.le
    dsimp only [m₁, m₂, m₃] at hcom hle1 hle2
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Unnormalized shell coordinate distribution `ρ^{N=3}_unnorm(X)` defined as the Lebesgue area of
the two-dimensional admissible domain `threeBodyDomain M R m₁ m₂ m₃ X` (`NBYar.tex:131`). -/
noncomputable def threeBodyUnnormArea (M R m₁ m₂ m₃ X : ℝ) : ℝ :=
  MeasureTheory.volume.real (threeBodyDomain M R m₁ m₂ m₃ X)

lemma threeBodyUnnormArea_def (M R m₁ m₂ m₃ X : ℝ) :
    threeBodyUnnormArea M R m₁ m₂ m₃ X =
      MeasureTheory.volume.real (threeBodyDomain M R m₁ m₂ m₃ X) := rfl

/-! ### Explicit Seven-Branch Piecewise Formula (Eq. `eq3`) -/

/-- Explicit seven-segment piecewise quadratic formula for the unnormalized three-body shell
coordinate distribution from `NBYar.tex:134-160` (Eq. `eq3`), covering both `m₃ < m₁ + m₂` and
`m₁ + m₂ ≤ m₃` and vanishing outside `[-(m₁ + m₂ + m₃)/S * R, (m₁ + m₂ + m₃)/S * R]`. -/
noncomputable def threeBodyUnnormPiecewise (M R m₁ m₂ m₃ X : ℝ) : ℝ :=
  let S := M + m₁ + m₂ + m₃
  let x₀ := (-m₁ - m₂ - m₃) / S * R
  let x₁ := (m₁ - m₂ - m₃) / S * R
  let x₂ := (-m₁ + m₂ - m₃) / S * R
  let x₃ := if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / S * R else (m₁ + m₂ - m₃) / S * R
  let x₄ := if m₃ < m₁ + m₂ then (m₁ + m₂ - m₃) / S * R else (-m₁ - m₂ + m₃) / S * R
  let x₅ := (m₁ - m₂ + m₃) / S * R
  let x₆ := (-m₁ + m₂ + m₃) / S * R
  let x₇ := (m₁ + m₂ + m₃) / S * R
  if X < x₀ then 0
  else if X ≤ x₁ then (M * X + (m₁ + m₂ + m₃) * (X + R)) ^ 2 / (2 * m₁ * m₂)
  else if X ≤ x₂ then 2 * R * ((M + m₁) * X + (m₂ + m₃) * (X + R)) / m₂
  else if X ≤ x₃ then 4 * R ^ 2 - ((m₁ + m₂ - m₃) * R - S * X) ^ 2 / (2 * m₁ * m₂)
  else if X ≤ x₄ then
    if m₃ < m₁ + m₂ then
      4 * R ^ 2 - ((m₁ + m₂ - m₃) ^ 2 * R ^ 2 + S ^ 2 * X ^ 2) / (m₁ * m₂)
    else 4 * R ^ 2
  else if X ≤ x₅ then 4 * R ^ 2 - ((m₁ + m₂ - m₃) * R + S * X) ^ 2 / (2 * m₁ * m₂)
  else if X ≤ x₆ then -2 * R * ((M + m₁) * X + (m₂ + m₃) * (X - R)) / m₂
  else if X ≤ x₇ then (M * X + (m₁ + m₂ + m₃) * (X - R)) ^ 2 / (2 * m₁ * m₂)
  else 0

lemma threeBodyUnnormPiecewise_def (M R m₁ m₂ m₃ X : ℝ) :
    threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      let S := M + m₁ + m₂ + m₃
      let x₀ := (-m₁ - m₂ - m₃) / S * R
      let x₁ := (m₁ - m₂ - m₃) / S * R
      let x₂ := (-m₁ + m₂ - m₃) / S * R
      let x₃ := if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / S * R else (m₁ + m₂ - m₃) / S * R
      let x₄ := if m₃ < m₁ + m₂ then (m₁ + m₂ - m₃) / S * R else (-m₁ - m₂ + m₃) / S * R
      let x₅ := (m₁ - m₂ + m₃) / S * R
      let x₆ := (-m₁ + m₂ + m₃) / S * R
      let x₇ := (m₁ + m₂ + m₃) / S * R
      if X < x₀ then 0
      else if X ≤ x₁ then (M * X + (m₁ + m₂ + m₃) * (X + R)) ^ 2 / (2 * m₁ * m₂)
      else if X ≤ x₂ then 2 * R * ((M + m₁) * X + (m₂ + m₃) * (X + R)) / m₂
      else if X ≤ x₃ then 4 * R ^ 2 - ((m₁ + m₂ - m₃) * R - S * X) ^ 2 / (2 * m₁ * m₂)
      else if X ≤ x₄ then
        if m₃ < m₁ + m₂ then
          4 * R ^ 2 - ((m₁ + m₂ - m₃) ^ 2 * R ^ 2 + S ^ 2 * X ^ 2) / (m₁ * m₂)
        else 4 * R ^ 2
      else if X ≤ x₅ then 4 * R ^ 2 - ((m₁ + m₂ - m₃) * R + S * X) ^ 2 / (2 * m₁ * m₂)
      else if X ≤ x₆ then -2 * R * ((M + m₁) * X + (m₂ + m₃) * (X - R)) / m₂
      else if X ≤ x₇ then (M * X + (m₁ + m₂ + m₃) * (X - R)) ^ 2 / (2 * m₁ * m₂)
      else 0 := rfl

section Helpers

private lemma ite_true_of {P : Prop} [Decidable P] {a b : ℝ} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hp ↦ (hp h).elim

private lemma ite_false_of {P : Prop} [Decidable P] {a b : ℝ} (h : ¬ P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private noncomputable def tbKnot0 (M R m₁ m₂ m₃ : ℝ) : ℝ :=
  (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R

private noncomputable def tbKnot1 (M R m₁ m₂ m₃ : ℝ) : ℝ :=
  (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R

private noncomputable def tbKnot2 (M R m₁ m₂ m₃ : ℝ) : ℝ :=
  (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R

private noncomputable def tbKnot3 (M R m₁ m₂ m₃ : ℝ) : ℝ :=
  if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
  else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R

private noncomputable def tbKnot4 (M R m₁ m₂ m₃ : ℝ) : ℝ :=
  if m₃ < m₁ + m₂ then (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
  else (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R

private noncomputable def tbKnot5 (M R m₁ m₂ m₃ : ℝ) : ℝ :=
  (m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R

private noncomputable def tbKnot6 (M R m₁ m₂ m₃ : ℝ) : ℝ :=
  (-m₁ + m₂ + m₃) / (M + m₁ + m₂ + m₃) * R

private noncomputable def tbKnot7 (M R m₁ m₂ m₃ : ℝ) : ℝ :=
  (m₁ + m₂ + m₃) / (M + m₁ + m₂ + m₃) * R

private lemma threeBody_knot_order {M R m₁ m₂ m₃ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃) :
    tbKnot0 M R m₁ m₂ m₃ ≤ tbKnot1 M R m₁ m₂ m₃ ∧
      tbKnot1 M R m₁ m₂ m₃ ≤ tbKnot2 M R m₁ m₂ m₃ ∧
      tbKnot2 M R m₁ m₂ m₃ ≤ tbKnot3 M R m₁ m₂ m₃ ∧
      tbKnot3 M R m₁ m₂ m₃ ≤ 0 ∧
      0 ≤ tbKnot4 M R m₁ m₂ m₃ ∧
      tbKnot4 M R m₁ m₂ m₃ ≤ tbKnot5 M R m₁ m₂ m₃ ∧
      tbKnot5 M R m₁ m₂ m₃ ≤ tbKnot6 M R m₁ m₂ m₃ ∧
      tbKnot6 M R m₁ m₂ m₃ ≤ tbKnot7 M R m₁ m₂ m₃ := by
  dsimp only [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7]
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  have h01 : (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤
      (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
    nlinarith
  have h12 : (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤
      (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
    nlinarith
  have h56 : (m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R ≤
      (-m₁ + m₂ + m₃) / (M + m₁ + m₂ + m₃) * R := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
    nlinarith
  have h67 : (-m₁ + m₂ + m₃) / (M + m₁ + m₂ + m₃) * R ≤
      (m₁ + m₂ + m₃) / (M + m₁ + m₂ + m₃) * R := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
    nlinarith
  split_ifs with hlt
  · refine ⟨h01, h12, ?_, ?_, ?_, ?_, h56, h67⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; nlinarith
    · exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le) hR.le
    · exact mul_nonneg (div_nonneg (by linarith) hS.le) hR.le
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; nlinarith
  · refine ⟨h01, h12, ?_, ?_, ?_, ?_, h56, h67⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; nlinarith
    · exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le) hR.le
    · exact mul_nonneg (div_nonneg (by linarith) hS.le) hR.le
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; nlinarith

lemma threeBodyUnnormPiecewise_eq_zero_of_lt {M R m₁ m₂ m₃ X : ℝ}
    (hX : X < (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) :
    threeBodyUnnormPiecewise M R m₁ m₂ m₃ X = 0 := by
  rw [threeBodyUnnormPiecewise_def]
  exact ite_true_of hX

lemma threeBodyUnnormPiecewise_eq_seg1 {M R m₁ m₂ m₃ X : ℝ}
    (hlow : (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤ X)
    (hhigh : X ≤ (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) :
    threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      (M * X + (m₁ + m₂ + m₃) * (X + R)) ^ 2 / (2 * m₁ * m₂) := by
  rw [threeBodyUnnormPiecewise_def]
  dsimp only
  rw [ite_false_of (not_lt.mpr hlow), ite_true_of hhigh]

lemma threeBodyUnnormPiecewise_eq_seg2 {M R m₁ m₂ m₃ X : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    (hlow : (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤ X)
    (hhigh : X ≤ (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) :
    threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      2 * R * ((M + m₁) * X + (m₂ + m₃) * (X + R)) / m₂ := by
  have hk := threeBody_knot_order hM hR hm₁ hm₁₂ hm₂₃
  rw [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7] at hk
  rw [threeBodyUnnormPiecewise_def]
  dsimp only
  rw [ite_false_of (not_lt.mpr (hk.1.trans hlow))]
  split_ifs with h1
  · have hX : X = (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R := le_antisymm h1 hlow
    have hS : M + m₁ + m₂ + m₃ ≠ 0 := by linarith
    have hm₂ : m₂ ≠ 0 := by linarith
    rw [hX]
    field_simp [hS, hm₁.ne', hm₂]
    ring
  · rfl

lemma threeBodyUnnormPiecewise_eq_seg3 {M R m₁ m₂ m₃ X : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    (hlow : (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤ X)
    (hhigh : X ≤ if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
      else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) :
    threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      4 * R ^ 2 - ((m₁ + m₂ - m₃) * R - (M + m₁ + m₂ + m₃) * X) ^ 2 / (2 * m₁ * m₂) := by
  have hk := threeBody_knot_order hM hR hm₁ hm₁₂ hm₂₃
  rw [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7] at hk
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  rw [threeBodyUnnormPiecewise_def]
  dsimp only
  rw [ite_false_of (not_lt.mpr (hk.1.trans (hk.2.1.trans hlow)))]
  split_ifs with h1 h2
  · have h12 : (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤
        (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R := hlow.trans h1
    have hm_eq : m₁ = m₂ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS] at h12
      nlinarith
    have hX2 : X = (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R :=
      le_antisymm (h1.trans hk.2.1) hlow
    have hS2 : M + m₂ + m₂ + m₃ ≠ 0 := by linarith
    rw [hX2, hm_eq]
    field_simp [hS2, hm₂.ne']
    ring
  · have hX2 : X = (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R := le_antisymm h2 hlow
    rw [hX2]
    field_simp [hS.ne', hm₁.ne', hm₂.ne']
    ring
  · rfl

lemma threeBodyUnnormPiecewise_eq_seg4 {M R m₁ m₂ m₃ X : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    (hlow : (if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
      else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) ≤ X)
    (hhigh : X ≤ if m₃ < m₁ + m₂ then (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
      else (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R) :
    threeBodyUnnormPiecewise M R m₁ m₂ m₃ X =
      if m₃ < m₁ + m₂ then
        4 * R ^ 2 - ((m₁ + m₂ - m₃) ^ 2 * R ^ 2 + (M + m₁ + m₂ + m₃) ^ 2 * X ^ 2) / (m₁ * m₂)
      else 4 * R ^ 2 := by
  have hk := threeBody_knot_order hM hR hm₁ hm₁₂ hm₂₃
  rw [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7] at hk
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hm₃ : 0 < m₃ := hm₂.trans_le hm₂₃
  have hlow0 : (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤ X :=
    hk.1.trans (hk.2.1.trans (hk.2.2.1.trans hlow))
  rw [threeBodyUnnormPiecewise_def]
  dsimp only
  rw [ite_false_of (not_lt.mpr hlow0)]
  by_cases h1 : X ≤ (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
  · rw [ite_true_of h1]
    have h13 := hlow.trans h1
    have hX : X = (if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
        else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) :=
      le_antisymm (h1.trans (hk.2.1.trans hk.2.2.1)) hlow
    rw [hX]
    split_ifs at h13 ⊢ with hlt
    · have hm13_eq : m₁ = m₃ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS] at h13
        nlinarith [hm₁, hm₁₂, hm₂₃, hR]
      have hm23_eq : m₂ = m₃ := le_antisymm hm₂₃ (hm13_eq ▸ hm₁₂)
      rw [hm13_eq, hm23_eq]
      field_simp [hS.ne', hm₃.ne']
      ring
    · exfalso
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS] at h13
      nlinarith [hm₁, hm₁₂, hm₂₃, hlt, hR]
  · rw [ite_false_of h1]
    by_cases h2 : X ≤ (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
    · rw [ite_true_of h2]
      have h23 := hlow.trans h2
      have hX : X = (if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
          else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) :=
        le_antisymm (h2.trans hk.2.2.1) hlow
      rw [hX]
      split_ifs at h23 ⊢ with hlt
      · have hm23_eq : m₂ = m₃ := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS] at h23
          nlinarith
        rw [hm23_eq]
        field_simp [hS.ne', hm₁.ne', hm₂.ne', hm₃.ne']
        ring
      · exfalso
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS] at h23
        nlinarith [hm₁, hm₁₂, hm₂₃, hlt, hR]
    · rw [ite_false_of h2]
      by_cases h3 : X ≤ (if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
          else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R)
      · rw [ite_true_of h3]
        have hX : X = (if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
            else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) := le_antisymm h3 hlow
        rw [hX]
        split_ifs with hlt <;>
        · field_simp [hS.ne', hm₁.ne', hm₂.ne']
          ring
      · rw [ite_false_of h3, ite_true_of hhigh]

private lemma tbKnot_neg (M R m₁ m₂ m₃ : ℝ) :
    tbKnot0 M R m₁ m₂ m₃ = -tbKnot7 M R m₁ m₂ m₃ ∧
      tbKnot1 M R m₁ m₂ m₃ = -tbKnot6 M R m₁ m₂ m₃ ∧
      tbKnot2 M R m₁ m₂ m₃ = -tbKnot5 M R m₁ m₂ m₃ ∧
      tbKnot3 M R m₁ m₂ m₃ = -tbKnot4 M R m₁ m₂ m₃ := by
  dsimp only [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7]
  refine ⟨by ring, by ring, by ring, ?_⟩
  split_ifs <;> ring

private lemma threeBodyUnnormPiecewise_neg_of_nonneg {M R m₁ m₂ m₃ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    {X : ℝ} (hX : 0 ≤ X) :
    threeBodyUnnormPiecewise M R m₁ m₂ m₃ (-X) =
      threeBodyUnnormPiecewise M R m₁ m₂ m₃ X := by
  have hneg := tbKnot_neg M R m₁ m₂ m₃
  rw [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7] at hneg
  have h0 : (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤ X := by
    have hk := threeBody_knot_order hM hR hm₁ hm₁₂ hm₂₃
    rw [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7] at hk
    linarith [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1]
  by_cases h4 : X ≤ if m₃ < m₁ + m₂ then (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
      else (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
  · have h3 : (if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
        else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) ≤ X := by
      have hk := threeBody_knot_order hM hR hm₁ hm₁₂ hm₂₃
      rw [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7] at hk
      linarith [hk.2.2.2.1]
    rw [threeBodyUnnormPiecewise_eq_seg4 hM hR hm₁ hm₁₂ hm₂₃ h3 h4,
      threeBodyUnnormPiecewise_eq_seg4 hM hR hm₁ hm₁₂ hm₂₃
        (by linarith [hneg.2.2.2]) (by linarith [hneg.2.2.2])]
    split_ifs <;> ring
  · push Not at h4
    by_cases h5 : X ≤ (m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
    · have hk := threeBody_knot_order hM hR hm₁ hm₁₂ hm₂₃
      rw [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7] at hk
      rw [threeBodyUnnormPiecewise_eq_seg3 hM hR hm₁ hm₁₂ hm₂₃
        (by linarith [hneg.2.2.1]) (by linarith [hneg.2.2.2])]
      rw [threeBodyUnnormPiecewise_def]
      dsimp only
      rw [ite_false_of (by linarith [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, h4]),
        ite_false_of (by linarith [hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, h4]),
        ite_false_of (by linarith [hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, h4]),
        ite_false_of (by linarith [hk.2.2.2.1, hk.2.2.2.2.1, h4]),
        ite_false_of (not_le.mpr h4), ite_true_of h5]
      ring
    · push Not at h5
      by_cases h6 : X ≤ (-m₁ + m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
      · have hk := threeBody_knot_order hM hR hm₁ hm₁₂ hm₂₃
        rw [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7] at hk
        rw [threeBodyUnnormPiecewise_eq_seg2 hM hR hm₁ hm₁₂ hm₂₃
          (by linarith [hneg.2.1]) (by linarith [hneg.2.2.1])]
        rw [threeBodyUnnormPiecewise_def]
        dsimp only
        rw [ite_false_of (by linarith [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1,
              hk.2.2.2.2.1, hk.2.2.2.2.2.1, h5]),
          ite_false_of (by linarith [hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1,
              hk.2.2.2.2.2.1, h5]),
          ite_false_of (by linarith [hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1,
              hk.2.2.2.2.2.1, h5]),
          ite_false_of (by linarith [hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, h5]),
          ite_false_of (by linarith [hk.2.2.2.2.1, hk.2.2.2.2.2.1, h5]),
          ite_false_of (not_le.mpr h5), ite_true_of h6]
        ring
      · push Not at h6
        by_cases h7 : X ≤ (m₁ + m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
        · have hk := threeBody_knot_order hM hR hm₁ hm₁₂ hm₂₃
          rw [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7] at hk
          rw [threeBodyUnnormPiecewise_eq_seg1 (by linarith [hneg.1]) (by linarith [hneg.2.1])]
          rw [threeBodyUnnormPiecewise_def]
          dsimp only
          rw [ite_false_of (by linarith [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1,
                hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, h6]),
            ite_false_of (by linarith [hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1,
                hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, h6]),
            ite_false_of (by linarith [hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1,
                hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, h6]),
            ite_false_of (by linarith [hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1,
                hk.2.2.2.2.2.2.1, h6]),
            ite_false_of (by linarith [hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, h6]),
            ite_false_of (by linarith [hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, h6]),
            ite_false_of (not_le.mpr h6), ite_true_of h7]
          ring
        · push Not at h7
          have hk := threeBody_knot_order hM hR hm₁ hm₁₂ hm₂₃
          rw [tbKnot0, tbKnot1, tbKnot2, tbKnot3, tbKnot4, tbKnot5, tbKnot6, tbKnot7] at hk
          rw [threeBodyUnnormPiecewise_eq_zero_of_lt (by linarith [hneg.1])]
          rw [threeBodyUnnormPiecewise_def]
          dsimp only
          rw [ite_false_of (by linarith [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1,
                hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2, h7]),
            ite_false_of (by linarith [hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1,
                hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2, h7]),
            ite_false_of (by linarith [hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1,
                hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2, h7]),
            ite_false_of (by linarith [hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1,
                hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2, h7]),
            ite_false_of (by linarith [hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1,
                hk.2.2.2.2.2.2.2, h7]),
            ite_false_of (by linarith [hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1,
                hk.2.2.2.2.2.2.2, h7]),
            ite_false_of (by linarith [hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2, h7]),
            ite_false_of (not_le.mpr h7)]

lemma threeBodyUnnormPiecewise_neg {M R m₁ m₂ m₃ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃) (X : ℝ) :
    threeBodyUnnormPiecewise M R m₁ m₂ m₃ (-X) =
      threeBodyUnnormPiecewise M R m₁ m₂ m₃ X := by
  rcases le_total 0 X with hX | hX
  · exact threeBodyUnnormPiecewise_neg_of_nonneg hM hR hm₁ hm₁₂ hm₂₃ hX
  · have h := threeBodyUnnormPiecewise_neg_of_nonneg hM hR hm₁ hm₁₂ hm₂₃ (neg_nonneg.mpr hX)
    rw [neg_neg] at h
    exact h.symm

/-! ### Fubini Section Formula for `threeBodyUnnormArea` -/

private noncomputable def threeBodySliceLen (M R m₁ m₂ m₃ X u₁ : ℝ) : ℝ :=
  max (min R ((m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂) -
    max (-R) ((-m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂)) 0

private lemma threeBodySliceLen_nonneg (M R m₁ m₂ m₃ X u₁ : ℝ) :
    0 ≤ threeBodySliceLen M R m₁ m₂ m₃ X u₁ :=
  le_max_right _ 0

private lemma threeBodySliceLen_neg (M R m₁ m₂ m₃ X u₁ : ℝ) :
    threeBodySliceLen M R m₁ m₂ m₃ (-X) (-u₁) = threeBodySliceLen M R m₁ m₂ m₃ X u₁ := by
  unfold threeBodySliceLen
  set A := (-m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂
  set B := (m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂
  have ha : (-m₃ * R - (M + m₁ + m₂ + m₃) * (-X) - m₁ * (-u₁)) / m₂ = -B := by dsimp [B]; ring
  have hb : (m₃ * R - (M + m₁ + m₂ + m₃) * (-X) - m₁ * (-u₁)) / m₂ = -A := by dsimp [A]; ring
  rw [ha, hb]
  have hmin : min R (-A) = -max (-R) A := by
    rcases le_total R (-A) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith)]
  have hmax : max (-R) (-B) = -min R B := by
    rcases le_total (-R) (-B) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith)]
  rw [hmin, hmax]
  congr 1
  ring

private lemma measurableSet_threeBodyDomain (M R m₁ m₂ m₃ X : ℝ) :
    MeasurableSet (threeBodyDomain M R m₁ m₂ m₃ X) := by
  have h1 : IsClosed {p : ℝ × ℝ | -R ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | p.1 ≤ R} := isClosed_le continuous_fst continuous_const
  have h3 : IsClosed {p : ℝ × ℝ | -R ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h4 : IsClosed {p : ℝ × ℝ | p.2 ≤ R} := isClosed_le continuous_snd continuous_const
  have haff : Continuous (fun p : ℝ × ℝ ↦ (M + m₁ + m₂ + m₃) * X + m₁ * p.1 + m₂ * p.2) := by
    fun_prop
  have h5 : IsClosed {p : ℝ × ℝ | -m₃ * R ≤ (M + m₁ + m₂ + m₃) * X + m₁ * p.1 + m₂ * p.2} :=
    isClosed_le continuous_const haff
  have h6 : IsClosed {p : ℝ × ℝ | (M + m₁ + m₂ + m₃) * X + m₁ * p.1 + m₂ * p.2 ≤ m₃ * R} :=
    isClosed_le haff continuous_const
  exact (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))).measurableSet

private lemma threeBodyUnnormArea_eq_intervalIntegral {M R m₁ m₂ m₃ : ℝ}
    (hR : 0 < R) (hm₂ : 0 < m₂) (X : ℝ) :
    threeBodyUnnormArea M R m₁ m₂ m₃ X =
      ∫ u₁ in (-R)..R, threeBodySliceLen M R m₁ m₂ m₃ X u₁ := by
  let g : ℝ → ℝ := (Set.Icc (-R) R).indicator (threeBodySliceLen M R m₁ m₂ m₃ X)
  have hslice_vol : ∀ u₁ : ℝ,
      volume (Prod.mk u₁ ⁻¹' threeBodyDomain M R m₁ m₂ m₃ X) = ENNReal.ofReal (g u₁) := by
    intro u₁
    by_cases hu₁ : u₁ ∈ Set.Icc (-R) R
    · have hpre : Prod.mk u₁ ⁻¹' threeBodyDomain M R m₁ m₂ m₃ X =
          Set.Icc (max (-R) ((-m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂))
            (min R ((m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂)) := by
        ext u₂
        simp only [mem_preimage, mem_threeBodyDomain_iff, mem_Icc, max_le_iff, le_min_iff,
          div_le_iff₀ hm₂, le_div_iff₀ hm₂]
        exact ⟨fun h ↦
            ⟨⟨h.2.2.1, by linarith [h.2.2.2.2.1]⟩, ⟨h.2.2.2.1, by linarith [h.2.2.2.2.2]⟩⟩,
          fun h ↦ ⟨hu₁.1, hu₁.2, h.1.1, h.2.1, by linarith [h.1.2], by linarith [h.2.2]⟩⟩
      rw [hpre, Real.volume_Icc]
      dsimp only [g]
      rw [Set.indicator_of_mem hu₁]
      unfold threeBodySliceLen
      rcases le_total 0
        (min R ((m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂) -
          max (-R) ((-m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂)) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · have hpre : Prod.mk u₁ ⁻¹' threeBodyDomain M R m₁ m₂ m₃ X = ∅ := by
        ext u₂
        simp only [mem_preimage, mem_threeBodyDomain_iff, mem_empty_iff_false, iff_false]
        intro h
        exact hu₁ ⟨h.1, h.2.1⟩
      rw [hpre, measure_empty]
      dsimp only [g]
      rw [Set.indicator_of_notMem hu₁]
      simp
  have hg_cont : Continuous (threeBodySliceLen M R m₁ m₂ m₃ X) := by
    unfold threeBodySliceLen
    fun_prop
  have hg_int : Integrable g :=
    (hg_cont.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hg_nn : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall fun u₁ ↦ by
    by_cases hu₁ : u₁ ∈ Set.Icc (-R) R
    · dsimp only [g]
      rw [Set.indicator_of_mem hu₁]
      exact threeBodySliceLen_nonneg M R m₁ m₂ m₃ X u₁
    · dsimp only [g]
      rw [Set.indicator_of_notMem hu₁]
      simp
  have hvol : volume (threeBodyDomain M R m₁ m₂ m₃ X) = ENNReal.ofReal (∫ u₁ : ℝ, g u₁) := by
    rw [MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_apply (measurableSet_threeBodyDomain M R m₁ m₂ m₃ X)]
    simp_rw [hslice_vol]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_nn).symm
  rw [threeBodyUnnormArea_def, Measure.real, hvol,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn)]
  dsimp only [g]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

private lemma threeBodyUnnormArea_neg {M R m₁ m₂ m₃ : ℝ}
    (hR : 0 < R) (hm₂ : 0 < m₂) (X : ℝ) :
    threeBodyUnnormArea M R m₁ m₂ m₃ (-X) = threeBodyUnnormArea M R m₁ m₂ m₃ X := by
  rw [threeBodyUnnormArea_eq_intervalIntegral hR hm₂ (-X),
    threeBodyUnnormArea_eq_intervalIntegral hR hm₂ X]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun u₁ ↦ threeBodySliceLen M R m₁ m₂ m₃ (-X) u₁) (a := -R) (b := R)
  simp only [neg_neg] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun u₁ _ ↦ ?_
  exact threeBodySliceLen_neg M R m₁ m₂ m₃ X u₁

private lemma sliceLen_eq_zero_of_le {M R m₁ m₂ m₃ X u₁ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hu₁ : u₁ ≤ -((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₁) :
    threeBodySliceLen M R m₁ m₂ m₃ X u₁ = 0 := by
  unfold threeBodySliceLen
  rw [max_eq_right_iff, sub_nonpos]
  have hm₁u := (le_div_iff₀ hm₁).mp hu₁
  have hR_le : R ≤ (-m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂ := by
    rw [le_div_iff₀ hm₂]
    linarith
  exact (min_le_left _ _).trans (hR_le.trans (le_max_right _ _))

private lemma sliceLen_eq_left_ramp {M R m₁ m₂ m₃ X u₁ : ℝ}
    (hR : 0 < R) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₂₃ : m₂ ≤ m₃)
    (hlow : -((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₁ ≤ u₁)
    (hhigh : u₁ ≤ (-(M + m₁ + m₂ + m₃) * X + (m₂ - m₃) * R) / m₁) :
    threeBodySliceLen M R m₁ m₂ m₃ X u₁ =
      ((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R + m₁ * u₁) / m₂ := by
  have hm₁_low := (div_le_iff₀ hm₁).mp hlow
  have hm₁_high := (le_div_iff₀ hm₁).mp hhigh
  have ha_ge : -R ≤ (-m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂ := by
    rw [le_div_iff₀ hm₂]
    linarith
  have hb_ge : R ≤ (m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂ := by
    rw [le_div_iff₀ hm₂]
    nlinarith
  have hsub :
      R - (-m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂ =
        ((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R + m₁ * u₁) / m₂ := by
    field_simp [hm₂.ne']
    ring
  have hnn : 0 ≤ ((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R + m₁ * u₁) / m₂ :=
    div_nonneg (by linarith) hm₂.le
  unfold threeBodySliceLen
  rw [min_eq_left hb_ge, max_eq_right ha_ge, hsub, max_eq_left hnn]

private lemma sliceLen_eq_plateau {M R m₁ m₂ m₃ X u₁ : ℝ}
    (hR : 0 < R) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hlow : (-(M + m₁ + m₂ + m₃) * X + (m₂ - m₃) * R) / m₁ ≤ u₁)
    (hhigh : u₁ ≤ (-(M + m₁ + m₂ + m₃) * X + (-m₂ + m₃) * R) / m₁) :
    threeBodySliceLen M R m₁ m₂ m₃ X u₁ = 2 * R := by
  have hm₁_low := (div_le_iff₀ hm₁).mp hlow
  have hm₁_high := (le_div_iff₀ hm₁).mp hhigh
  have ha_le : (-m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂ ≤ -R := by
    rw [div_le_iff₀ hm₂]
    linarith
  have hb_ge : R ≤ (m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂ := by
    rw [le_div_iff₀ hm₂]
    linarith
  unfold threeBodySliceLen
  rw [min_eq_left hb_ge, max_eq_left ha_le]
  have h2R : R - -R = 2 * R := by ring
  rw [h2R, max_eq_left (by linarith)]

private lemma sliceLen_eq_right_ramp {M R m₁ m₂ m₃ X u₁ : ℝ}
    (hR : 0 < R) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₂₃ : m₂ ≤ m₃)
    (hlow : (-(M + m₁ + m₂ + m₃) * X + (-m₂ + m₃) * R) / m₁ ≤ u₁)
    (hhigh : u₁ ≤ (-(M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₁) :
    threeBodySliceLen M R m₁ m₂ m₃ X u₁ =
      (-(M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R - m₁ * u₁) / m₂ := by
  have hm₁_low := (div_le_iff₀ hm₁).mp hlow
  have hm₁_high := (le_div_iff₀ hm₁).mp hhigh
  have ha_le : (-m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂ ≤ -R := by
    rw [div_le_iff₀ hm₂]
    nlinarith
  have hb_le : (m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂ ≤ R := by
    rw [div_le_iff₀ hm₂]
    linarith
  have hsub :
      (m₃ * R - (M + m₁ + m₂ + m₃) * X - m₁ * u₁) / m₂ - (-R) =
        (-(M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R - m₁ * u₁) / m₂ := by
    field_simp [hm₂.ne']
    ring
  have hnn : 0 ≤ (-(M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R - m₁ * u₁) / m₂ :=
    div_nonneg (by linarith) hm₂.le
  unfold threeBodySliceLen
  rw [min_eq_right hb_le, max_eq_left ha_le, hsub, max_eq_left hnn]

private lemma integral_affine (a b c₀ c₁ : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x) = c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 := by
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b :=
    continuous_const.intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

private lemma intervalIntegral_sliceLen_congr {M R m₁ m₂ m₃ X a b c₀ c₁ : ℝ}
    (hab : a ≤ b)
    (h : ∀ u₁ ∈ Set.Icc a b, threeBodySliceLen M R m₁ m₂ m₃ X u₁ = c₀ + c₁ * u₁) :
    ∫ u₁ in a..b, threeBodySliceLen M R m₁ m₂ m₃ X u₁ =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 := by
  rw [← integral_affine a b c₀ c₁]
  refine intervalIntegral.integral_congr fun u₁ hu₁ ↦ ?_
  rw [Set.uIcc_of_le hab] at hu₁
  exact h u₁ hu₁

/-! ### Segment-by-Segment Evaluation of `threeBodyUnnormArea` -/

private lemma area_eq_zero_of_le_x0 {M R m₁ m₂ m₃ X : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    (hX : X ≤ (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) :
    threeBodyUnnormArea M R m₁ m₂ m₃ X = 0 := by
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  have hSX : (M + m₁ + m₂ + m₃) * X ≤ (-m₁ - m₂ - m₃) * R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hS] at hX
    linarith
  rw [threeBodyUnnormArea_eq_intervalIntegral hR hm₂]
  have hzero : ∫ u₁ in (-R)..R, (0 : ℝ) = 0 := intervalIntegral.integral_zero
  rw [← hzero]
  refine intervalIntegral.integral_congr fun u₁ hu₁ ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at hu₁
  refine sliceLen_eq_zero_of_le hm₁ hm₂ ?_
  rw [le_div_iff₀ hm₁]
  nlinarith [hu₁.2]

private lemma area_eq_seg1 {M R m₁ m₂ m₃ X : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    (hlow : (-m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤ X)
    (hhigh : X ≤ (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) :
    threeBodyUnnormArea M R m₁ m₂ m₃ X =
      (M * X + (m₁ + m₂ + m₃) * (X + R)) ^ 2 / (2 * m₁ * m₂) := by
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  have hSX_low : (-m₁ - m₂ - m₃) * R ≤ (M + m₁ + m₂ + m₃) * X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hS] at hlow
    linarith
  have hSX_high : (M + m₁ + m₂ + m₃) * X ≤ (m₁ - m₂ - m₃) * R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hS] at hhigh
    linarith
  set α₀ := -((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₁
  have hα₀_ge : -R ≤ α₀ := by dsimp [α₀]; rw [le_div_iff₀ hm₁]; linarith
  have hα₀_le : α₀ ≤ R := by dsimp [α₀]; rw [div_le_iff₀ hm₁]; linarith
  have hR_le_α₁ : R ≤ (-(M + m₁ + m₂ + m₃) * X + (m₂ - m₃) * R) / m₁ := by
    rw [le_div_iff₀ hm₁]; nlinarith
  rw [threeBodyUnnormArea_eq_intervalIntegral hR hm₂]
  have hint_cont : Continuous (threeBodySliceLen M R m₁ m₂ m₃ X) := by
    unfold threeBodySliceLen; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_cont.intervalIntegrable (-R) α₀) (hint_cont.intervalIntegrable α₀ R)]
  have hI1 : ∫ u₁ in (-R)..α₀, threeBodySliceLen M R m₁ m₂ m₃ X u₁ = 0 := by
    rw [intervalIntegral_sliceLen_congr hα₀_ge (c₀ := 0) (c₁ := 0)
      (fun u₁ hu₁ ↦ by rw [sliceLen_eq_zero_of_le hm₁ hm₂ hu₁.2]; ring)]
    ring
  have hI2 : ∫ u₁ in α₀..R, threeBodySliceLen M R m₁ m₂ m₃ X u₁ =
      ((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₂ * (R - α₀) +
        (m₁ / m₂) * (R ^ 2 - α₀ ^ 2) / 2 := by
    refine intervalIntegral_sliceLen_congr hα₀_le fun u₁ hu₁ ↦ ?_
    rw [sliceLen_eq_left_ramp hR hm₁ hm₂ hm₂₃ hu₁.1 (hu₁.2.trans hR_le_α₁)]
    field_simp [hm₂.ne']
  rw [hI1, hI2, zero_add]
  dsimp [α₀]
  field_simp [hm₁.ne', hm₂.ne']
  ring

private lemma area_eq_seg2 {M R m₁ m₂ m₃ X : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    (hlow : (m₁ - m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤ X)
    (hhigh : X ≤ (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) :
    threeBodyUnnormArea M R m₁ m₂ m₃ X =
      2 * R * ((M + m₁) * X + (m₂ + m₃) * (X + R)) / m₂ := by
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  have hSX_low : (m₁ - m₂ - m₃) * R ≤ (M + m₁ + m₂ + m₃) * X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hS] at hlow
    linarith
  have hSX_high : (M + m₁ + m₂ + m₃) * X ≤ (-m₁ + m₂ - m₃) * R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hS] at hhigh
    linarith
  have hα₀_le : -((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₁ ≤ -R := by
    rw [div_le_iff₀ hm₁]; linarith
  have hR_le_α₁ : R ≤ (-(M + m₁ + m₂ + m₃) * X + (m₂ - m₃) * R) / m₁ := by
    rw [le_div_iff₀ hm₁]; linarith
  rw [threeBodyUnnormArea_eq_intervalIntegral hR hm₂]
  rw [intervalIntegral_sliceLen_congr (by linarith)
    (c₀ := ((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₂) (c₁ := m₁ / m₂)
    (fun u₁ hu₁ ↦ by
      rw [sliceLen_eq_left_ramp hR hm₁ hm₂ hm₂₃ (hα₀_le.trans hu₁.1) (hu₁.2.trans hR_le_α₁)]
      field_simp [hm₂.ne'])]
  field_simp [hm₂.ne']
  ring

private lemma area_eq_seg3_common {M R m₁ m₂ m₃ X : ℝ}
    (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    (hSX_low : (-m₁ + m₂ - m₃) * R ≤ (M + m₁ + m₂ + m₃) * X)
    (hSX_highA : (M + m₁ + m₂ + m₃) * X ≤ (m₁ + m₂ - m₃) * R)
    (hSX_highB : (M + m₁ + m₂ + m₃) * X ≤ (-m₁ - m₂ + m₃) * R) :
    threeBodyUnnormArea M R m₁ m₂ m₃ X =
      4 * R ^ 2 - ((m₁ + m₂ - m₃) * R - (M + m₁ + m₂ + m₃) * X) ^ 2 / (2 * m₁ * m₂) := by
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  set α₁ := (-(M + m₁ + m₂ + m₃) * X + (m₂ - m₃) * R) / m₁
  have hα₀_le : -((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₁ ≤ -R := by
    rw [div_le_iff₀ hm₁]; nlinarith
  have hα₁_ge : -R ≤ α₁ := by dsimp [α₁]; rw [le_div_iff₀ hm₁]; linarith
  have hα₁_le : α₁ ≤ R := by dsimp [α₁]; rw [div_le_iff₀ hm₁]; linarith
  have hR_le_β₁ : R ≤ (-(M + m₁ + m₂ + m₃) * X + (-m₂ + m₃) * R) / m₁ := by
    rw [le_div_iff₀ hm₁]; linarith
  rw [threeBodyUnnormArea_eq_intervalIntegral hR hm₂]
  have hint_cont : Continuous (threeBodySliceLen M R m₁ m₂ m₃ X) := by
    unfold threeBodySliceLen; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_cont.intervalIntegrable (-R) α₁) (hint_cont.intervalIntegrable α₁ R)]
  have hI1 : ∫ u₁ in (-R)..α₁, threeBodySliceLen M R m₁ m₂ m₃ X u₁ =
      ((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₂ * (α₁ - (-R)) +
        (m₁ / m₂) * (α₁ ^ 2 - (-R) ^ 2) / 2 := by
    refine intervalIntegral_sliceLen_congr hα₁_ge fun u₁ hu₁ ↦ ?_
    rw [sliceLen_eq_left_ramp hR hm₁ hm₂ hm₂₃ (hα₀_le.trans hu₁.1) hu₁.2]
    field_simp [hm₂.ne']
  have hI2 : ∫ u₁ in α₁..R, threeBodySliceLen M R m₁ m₂ m₃ X u₁ =
      2 * R * (R - α₁) + 0 * (R ^ 2 - α₁ ^ 2) / 2 := by
    refine intervalIntegral_sliceLen_congr hα₁_le fun u₁ hu₁ ↦ ?_
    rw [sliceLen_eq_plateau hR hm₁ hm₂ hu₁.1 (hu₁.2.trans hR_le_β₁)]
    ring
  rw [hI1, hI2]
  dsimp [α₁]
  field_simp [hm₁.ne', hm₂.ne']
  ring

private lemma area_eq_seg3 {M R m₁ m₂ m₃ X : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    (hlow : (-m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R ≤ X)
    (hhigh : X ≤ if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
      else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) :
    threeBodyUnnormArea M R m₁ m₂ m₃ X =
      4 * R ^ 2 - ((m₁ + m₂ - m₃) * R - (M + m₁ + m₂ + m₃) * X) ^ 2 / (2 * m₁ * m₂) := by
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  have hSX_low : (-m₁ + m₂ - m₃) * R ≤ (M + m₁ + m₂ + m₃) * X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hS] at hlow
    linarith
  split_ifs at hhigh with hlt
  · have hSX_B : (M + m₁ + m₂ + m₃) * X ≤ (-m₁ - m₂ + m₃) * R := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hS] at hhigh
      linarith
    exact area_eq_seg3_common hR hm₁ hm₁₂ hm₂₃ hSX_low (by nlinarith) hSX_B
  · have hSX_A : (M + m₁ + m₂ + m₃) * X ≤ (m₁ + m₂ - m₃) * R := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hS] at hhigh
      linarith
    exact area_eq_seg3_common hR hm₁ hm₁₂ hm₂₃ hSX_low hSX_A (by nlinarith)

private lemma area_eq_seg4 {M R m₁ m₂ m₃ X : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    (hlow : (if m₃ < m₁ + m₂ then (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R
      else (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R) ≤ X)
    (hhigh : X ≤ if m₃ < m₁ + m₂ then (m₁ + m₂ - m₃) / (M + m₁ + m₂ + m₃) * R
      else (-m₁ - m₂ + m₃) / (M + m₁ + m₂ + m₃) * R) :
    threeBodyUnnormArea M R m₁ m₂ m₃ X =
      if m₃ < m₁ + m₂ then
        4 * R ^ 2 - ((m₁ + m₂ - m₃) ^ 2 * R ^ 2 + (M + m₁ + m₂ + m₃) ^ 2 * X ^ 2) / (m₁ * m₂)
      else 4 * R ^ 2 := by
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hS : 0 < M + m₁ + m₂ + m₃ := by linarith
  split_ifs at hlow hhigh ⊢ with hlt
  · have hSX_B : (-m₁ - m₂ + m₃) * R ≤ (M + m₁ + m₂ + m₃) * X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hS] at hlow
      linarith
    have hSX_A : (M + m₁ + m₂ + m₃) * X ≤ (m₁ + m₂ - m₃) * R := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hS] at hhigh
      linarith
    set α₁ := (-(M + m₁ + m₂ + m₃) * X + (m₂ - m₃) * R) / m₁
    set β₁ := (-(M + m₁ + m₂ + m₃) * X + (-m₂ + m₃) * R) / m₁
    have hα₀_le : -((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₁ ≤ -R := by
      rw [div_le_iff₀ hm₁]; nlinarith
    have hα₁_ge : -R ≤ α₁ := by dsimp [α₁]; rw [le_div_iff₀ hm₁]; linarith
    have hα₁_β₁ : α₁ ≤ β₁ := by
      dsimp [α₁, β₁]; rw [div_le_div_iff_of_pos_right hm₁]; nlinarith
    have hβ₁_le : β₁ ≤ R := by dsimp [β₁]; rw [div_le_iff₀ hm₁]; linarith
    have hR_le_β₀ : R ≤ (-(M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₁ := by
      rw [le_div_iff₀ hm₁]; nlinarith
    rw [threeBodyUnnormArea_eq_intervalIntegral hR hm₂]
    have hint_cont : Continuous (threeBodySliceLen M R m₁ m₂ m₃ X) := by
      unfold threeBodySliceLen; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable (-R) β₁) (hint_cont.intervalIntegrable β₁ R)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable (-R) α₁) (hint_cont.intervalIntegrable α₁ β₁)]
    have hI1 : ∫ u₁ in (-R)..α₁, threeBodySliceLen M R m₁ m₂ m₃ X u₁ =
        ((M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₂ * (α₁ - (-R)) +
          (m₁ / m₂) * (α₁ ^ 2 - (-R) ^ 2) / 2 := by
      refine intervalIntegral_sliceLen_congr hα₁_ge fun u₁ hu₁ ↦ ?_
      rw [sliceLen_eq_left_ramp hR hm₁ hm₂ hm₂₃ (hα₀_le.trans hu₁.1) hu₁.2]
      field_simp [hm₂.ne']
    have hI2 : ∫ u₁ in α₁..β₁, threeBodySliceLen M R m₁ m₂ m₃ X u₁ =
        2 * R * (β₁ - α₁) + 0 * (β₁ ^ 2 - α₁ ^ 2) / 2 := by
      refine intervalIntegral_sliceLen_congr hα₁_β₁ fun u₁ hu₁ ↦ ?_
      rw [sliceLen_eq_plateau hR hm₁ hm₂ hu₁.1 hu₁.2]
      ring
    have hI3 : ∫ u₁ in β₁..R, threeBodySliceLen M R m₁ m₂ m₃ X u₁ =
        (-(M + m₁ + m₂ + m₃) * X + (m₂ + m₃) * R) / m₂ * (R - β₁) +
          (-(m₁ / m₂)) * (R ^ 2 - β₁ ^ 2) / 2 := by
      refine intervalIntegral_sliceLen_congr hβ₁_le fun u₁ hu₁ ↦ ?_
      rw [sliceLen_eq_right_ramp hR hm₁ hm₂ hm₂₃ hu₁.1 (hu₁.2.trans hR_le_β₀)]
      field_simp [hm₂.ne']
      ring
    rw [hI1, hI2, hI3]
    dsimp [α₁, β₁]
    field_simp [hm₁.ne', hm₂.ne']
    ring
  · have hSX_A : (m₁ + m₂ - m₃) * R ≤ (M + m₁ + m₂ + m₃) * X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hS] at hlow
      linarith
    have hSX_B : (M + m₁ + m₂ + m₃) * X ≤ (-m₁ - m₂ + m₃) * R := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hS] at hhigh
      linarith
    have hα₁_le : (-(M + m₁ + m₂ + m₃) * X + (m₂ - m₃) * R) / m₁ ≤ -R := by
      rw [div_le_iff₀ hm₁]; linarith
    have hR_le_β₁ : R ≤ (-(M + m₁ + m₂ + m₃) * X + (-m₂ + m₃) * R) / m₁ := by
      rw [le_div_iff₀ hm₁]; linarith
    rw [threeBodyUnnormArea_eq_intervalIntegral hR hm₂]
    rw [intervalIntegral_sliceLen_congr (by linarith) (c₀ := 2 * R) (c₁ := 0)
      (fun u₁ hu₁ ↦ by
        rw [sliceLen_eq_plateau hR hm₁ hm₂ (hα₁_le.trans hu₁.1) (hu₁.2.trans hR_le_β₁)]
        ring)]
    ring

private lemma threeBodyUnnormArea_eq_piecewise_of_nonpos {M R m₁ m₂ m₃ X : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃)
    (hX : X ≤ 0) :
    threeBodyUnnormArea M R m₁ m₂ m₃ X = threeBodyUnnormPiecewise M R m₁ m₂ m₃ X := by
  have hk := threeBody_knot_order hM hR hm₁ hm₁₂ hm₂₃
  by_cases h0 : X < tbKnot0 M R m₁ m₂ m₃
  · rw [area_eq_zero_of_le_x0 hM hR hm₁ hm₁₂ hm₂₃ h0.le, threeBodyUnnormPiecewise_eq_zero_of_lt h0]
  · push Not at h0
    by_cases h1 : X ≤ tbKnot1 M R m₁ m₂ m₃
    · rw [area_eq_seg1 hM hR hm₁ hm₁₂ hm₂₃ h0 h1, threeBodyUnnormPiecewise_eq_seg1 h0 h1]
    · push Not at h1
      by_cases h2 : X ≤ tbKnot2 M R m₁ m₂ m₃
      · rw [area_eq_seg2 hM hR hm₁ hm₁₂ hm₂₃ h1.le h2,
          threeBodyUnnormPiecewise_eq_seg2 hM hR hm₁ hm₁₂ hm₂₃ h1.le h2]
      · push Not at h2
        by_cases h3 : X ≤ tbKnot3 M R m₁ m₂ m₃
        · rw [area_eq_seg3 hM hR hm₁ hm₁₂ hm₂₃ h2.le h3,
            threeBodyUnnormPiecewise_eq_seg3 hM hR hm₁ hm₁₂ hm₂₃ h2.le h3]
        · push Not at h3
          have h4 : X ≤ tbKnot4 M R m₁ m₂ m₃ := hX.trans hk.2.2.2.2.1
          rw [area_eq_seg4 hM hR hm₁ hm₁₂ hm₂₃ h3.le h4,
            threeBodyUnnormPiecewise_eq_seg4 hM hR hm₁ hm₁₂ hm₂₃ h3.le h4]

end Helpers

/-- Exact analytical formula for the unnormalized three-body shell coordinate distribution
(`NBYar.tex:134-160`, Eq. `eq3`): for `0 < M`, `0 < R`, `0 < m₁ ≤ m₂ ≤ m₃`, and every
`X : ℝ`, the admissible area `threeBodyUnnormArea M R m₁ m₂ m₃ X` equals the seven-segment
piecewise quadratic function `threeBodyUnnormPiecewise M R m₁ m₂ m₃ X`. -/
theorem threeBodyUnnormArea_eq_piecewise {M R m₁ m₂ m₃ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃) (X : ℝ) :
    threeBodyUnnormArea M R m₁ m₂ m₃ X = threeBodyUnnormPiecewise M R m₁ m₂ m₃ X := by
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  rcases le_total X 0 with hX | hX
  · exact threeBodyUnnormArea_eq_piecewise_of_nonpos hM hR hm₁ hm₁₂ hm₂₃ hX
  · rw [← threeBodyUnnormArea_neg hR hm₂ X,
      ← threeBodyUnnormPiecewise_neg hM hR hm₁ hm₁₂ hm₂₃ X]
    exact threeBodyUnnormArea_eq_piecewise_of_nonpos hM hR hm₁ hm₁₂ hm₂₃ (neg_nonpos.mpr hX)

/-- Normalization constant `Const = (M + m₁ + m₂ + m₃) / (8 m₃ R³)` for the three-body shell
coordinate distribution (`NBYar.tex:165`, Eq. `eq4`). -/
noncomputable def threeBodyNormConst (M R m₁ m₂ m₃ : ℝ) : ℝ :=
  (M + m₁ + m₂ + m₃) / (8 * m₃ * R ^ 3)

lemma threeBodyNormConst_def (M R m₁ m₂ m₃ : ℝ) :
    threeBodyNormConst M R m₁ m₂ m₃ = (M + m₁ + m₂ + m₃) / (8 * m₃ * R ^ 3) := rfl

/-- Normalized three-body shell coordinate probability density `ρ^{N=3}(X)`
(`NBYar.tex:133-166`, Eqs. `eq3` and `eq4`). -/
noncomputable def threeBodyDensity (M R m₁ m₂ m₃ X : ℝ) : ℝ :=
  threeBodyNormConst M R m₁ m₂ m₃ * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X

lemma threeBodyDensity_def (M R m₁ m₂ m₃ X : ℝ) :
    threeBodyDensity M R m₁ m₂ m₃ X =
      threeBodyNormConst M R m₁ m₂ m₃ * threeBodyUnnormPiecewise M R m₁ m₂ m₃ X := rfl

end Papers.arxiv_2607_27244
