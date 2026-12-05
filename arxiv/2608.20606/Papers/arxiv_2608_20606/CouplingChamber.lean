module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.PtolemaicSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernoulli-Coupling Parametrization of the Ptolemaic Geodesic Chamber

This module formalizes the exact Bernoulli-coupling parametrization (`thm:coupling-chart`) and
projective simplex form (`\eqref{eq:simplex-chamber}`) for four-point Ptolemaic pseudometrics with
one geodesic insertion from Eren Ercan, "Ptolemaic negative type and the values q(6) and q(7)"
(`arXiv:2608.20606`).

## Main declarations
- `couplingDelta`, `couplingDist`, `couplingTable`: coupling slack, four-point kernel, and `2 × 2`
  Bernoulli-coupling table.
- `couplingPseudoMetricSpace`, `couplingPseudoMetricSpace_isPtolemaic`: Ptolemaic pseudometric
  instance on `Fin 4` for parameters in the coupling chamber.
- `couplingChart_of_isPtolemaic`, `couplingChart_iff`: unique parametrization and full converse
  characterization (`thm:coupling-chart`).
- `simplex_chamber`: projective simplex coordinates (`\eqref{eq:simplex-chamber}`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Bernoulli-coupling parametrization (`thm:coupling-chart`) -/

/-- Covariance/slack parameter `δ = (u + v - 2uv - m) / 2` in the Bernoulli-coupling chart. -/
noncomputable def couplingDelta (v u m : ℝ) : ℝ :=
  (u + v - 2 * u * v - m) / 2

theorem couplingDelta_def (v u m : ℝ) :
    couplingDelta v u m = (u + v - 2 * u * v - m) / 2 := by rfl

/-- Four-point distance kernel on `{A=0, P=1, B=2, O=3}` in the Bernoulli-coupling chart. -/
def couplingDist (v τ u m : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then v
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 - v
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then τ + u
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then τ + 1 - u
  else τ + m

theorem couplingDist_def (v τ u m : ℝ) (i j : Fin 4) :
    couplingDist v τ u m i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then v
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 - v
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then τ + u
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then τ + 1 - u
      else τ + m := by rfl

@[simp]
theorem couplingDist_self (v τ u m : ℝ) (i : Fin 4) : couplingDist v τ u m i i = 0 := by
  simp only [couplingDist_def, ↓reduceIte]

theorem couplingDist_comm (v τ u m : ℝ) (i j : Fin 4) :
    couplingDist v τ u m i j = couplingDist v τ u m j i := by
  fin_cases i <;> fin_cases j <;> simp [couplingDist_def]

@[simp] theorem couplingDist_zero_one (v τ u m : ℝ) :
    couplingDist v τ u m 0 1 = v := by simp [couplingDist_def]
@[simp] theorem couplingDist_one_zero (v τ u m : ℝ) :
    couplingDist v τ u m 1 0 = v := by simp [couplingDist_def]
@[simp] theorem couplingDist_zero_two (v τ u m : ℝ) :
    couplingDist v τ u m 0 2 = 1 := by simp [couplingDist_def]
@[simp] theorem couplingDist_two_zero (v τ u m : ℝ) :
    couplingDist v τ u m 2 0 = 1 := by simp [couplingDist_def]
@[simp] theorem couplingDist_one_two (v τ u m : ℝ) :
    couplingDist v τ u m 1 2 = 1 - v := by simp [couplingDist_def]
@[simp] theorem couplingDist_two_one (v τ u m : ℝ) :
    couplingDist v τ u m 2 1 = 1 - v := by simp [couplingDist_def]
@[simp] theorem couplingDist_zero_three (v τ u m : ℝ) :
    couplingDist v τ u m 0 3 = τ + u := by simp [couplingDist_def]
@[simp] theorem couplingDist_three_zero (v τ u m : ℝ) :
    couplingDist v τ u m 3 0 = τ + u := by simp [couplingDist_def]
@[simp] theorem couplingDist_two_three (v τ u m : ℝ) :
    couplingDist v τ u m 2 3 = τ + 1 - u := by simp [couplingDist_def]
@[simp] theorem couplingDist_three_two (v τ u m : ℝ) :
    couplingDist v τ u m 3 2 = τ + 1 - u := by simp [couplingDist_def]
@[simp] theorem couplingDist_one_three (v τ u m : ℝ) :
    couplingDist v τ u m 1 3 = τ + m := by simp [couplingDist_def]
@[simp] theorem couplingDist_three_one (v τ u m : ℝ) :
    couplingDist v τ u m 3 1 = τ + m := by simp [couplingDist_def]

/-- The `2 × 2` Bernoulli-coupling table `Ξ`. -/
noncomputable def couplingTable (v u m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![u * v + couplingDelta v u m, u * (1 - v) - couplingDelta v u m],
    ![(1 - u) * v - couplingDelta v u m, (1 - u) * (1 - v) + couplingDelta v u m]]

theorem couplingTable_def (v u m : ℝ) :
    couplingTable v u m =
      ![![u * v + couplingDelta v u m, u * (1 - v) - couplingDelta v u m],
        ![(1 - u) * v - couplingDelta v u m, (1 - u) * (1 - v) + couplingDelta v u m]] := by rfl

@[simp]
theorem couplingTable_zero_zero (v u m : ℝ) :
    couplingTable v u m 0 0 = u * v + couplingDelta v u m := by rfl

@[simp]
theorem couplingTable_zero_one (v u m : ℝ) :
    couplingTable v u m 0 1 = u * (1 - v) - couplingDelta v u m := by rfl

@[simp]
theorem couplingTable_one_zero (v u m : ℝ) :
    couplingTable v u m 1 0 = (1 - u) * v - couplingDelta v u m := by rfl

@[simp]
theorem couplingTable_one_one (v u m : ℝ) :
    couplingTable v u m 1 1 = (1 - u) * (1 - v) + couplingDelta v u m := by rfl

private lemma couplingDist_nonneg {v τ u m : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (i j : Fin 4) :
    0 ≤ couplingDist v τ u m i j := by
  have hm0 : 0 ≤ m := le_trans (abs_nonneg _) hm1
  fin_cases i <;> fin_cases j <;> simp <;> linarith

private lemma couplingDist_triangle {v τ u m : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v) (i j k : Fin 4) :
    couplingDist v τ u m i k ≤ couplingDist v τ u m i j + couplingDist v τ u m j k := by
  by_cases hij : i = j
  · subst hij; simp [couplingDist_self]
  by_cases hjk : j = k
  · subst hjk; simp [couplingDist_self]
  by_cases hik : i = k
  · subst hik; simp only [couplingDist_self]
    exact add_nonneg (couplingDist_nonneg hv0 hv1 hτ hu0 hu1 hm1 i j)
      (couplingDist_nonneg hv0 hv1 hτ hu0 hu1 hm1 j i)
  have huv_abs := abs_le.mp hm1
  have huv_pos : 0 ≤ u * v := mul_nonneg hu0 hv0
  have h1u1v : 0 ≤ (1 - u) * (1 - v) := mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)
  have hm_uv : m ≤ u + v := by linarith
  have hm_2uv : m ≤ 2 - u - v := by nlinarith
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik ⊢ <;> linarith

private lemma couplingDist_ptolemy_ordered {v τ u m : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ : 0 ≤ τ)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v)
    {a b c d : Fin 4} (hab : a < b) (hcd : c < d) (hac : a < c)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    couplingDist v τ u m a b * couplingDist v τ u m c d ≤
      couplingDist v τ u m a c * couplingDist v τ u m b d +
        couplingDist v τ u m a d * couplingDist v τ u m b c := by
  have huv_abs := abs_le.mp hm1
  have h1 : 0 ≤ u + v - 2 * u * v - m := by linarith
  have h2 : 0 ≤ 2 * (1 - v) * τ + m + u - v := by
    have : 0 ≤ (1 - v) * τ := mul_nonneg (sub_nonneg.mpr hv1) hτ
    linarith
  have h3 : 0 ≤ 2 * v * τ + m + v - u := by
    have : 0 ≤ v * τ := mul_nonneg hv0 hτ
    linarith
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp at hab hcd hac hbc hbd ⊢ <;> nlinarith

private lemma couplingDist_ptolemy {v τ u m : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v) (a b c d : Fin 4) :
    couplingDist v τ u m a b * couplingDist v τ u m c d ≤
      couplingDist v τ u m a c * couplingDist v τ u m b d +
        couplingDist v τ u m a d * couplingDist v τ u m b c := by
  let P (x y z w : Fin 4) : Prop :=
    couplingDist v τ u m x y * couplingDist v τ u m z w ≤
      couplingDist v τ u m x z * couplingDist v τ u m y w +
        couplingDist v τ u m x w * couplingDist v τ u m y z
  have hdeg : ∀ x y z w : Fin 4,
      ¬ (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) → P x y z w := by
    intro x y z w h
    by_cases hxy : x = y
    · subst hxy; simp only [P, couplingDist_self, zero_mul]
      exact add_nonneg
        (mul_nonneg (couplingDist_nonneg hv0 hv1 hτ hu0 hu1 hm1 _ _)
          (couplingDist_nonneg hv0 hv1 hτ hu0 hu1 hm1 _ _))
        (mul_nonneg (couplingDist_nonneg hv0 hv1 hτ hu0 hu1 hm1 _ _)
          (couplingDist_nonneg hv0 hv1 hτ hu0 hu1 hm1 _ _))
    by_cases hxz : x = z
    · subst hxz; simp only [P, couplingDist_self, zero_mul, zero_add]
      rw [couplingDist_comm v τ u m y x, mul_comm (couplingDist v τ u m x w)]
    by_cases hxw : x = w
    · subst hxw; simp only [P, couplingDist_self, zero_mul, add_zero]
      rw [couplingDist_comm v τ u m y x, mul_comm (couplingDist v τ u m x z),
        couplingDist_comm v τ u m z x]
    by_cases hyz : y = z
    · subst hyz; simp only [P, couplingDist_self, mul_zero, add_zero]; rfl
    by_cases hyw : y = w
    · subst hyw; simp only [P, couplingDist_self, mul_zero, zero_add]
      rw [couplingDist_comm v τ u m z y]
    by_cases hzw : z = w
    · subst hzw; simp only [P, couplingDist_self, mul_zero]
      exact add_nonneg
        (mul_nonneg (couplingDist_nonneg hv0 hv1 hτ hu0 hu1 hm1 _ _)
          (couplingDist_nonneg hv0 hv1 hτ hu0 hu1 hm1 _ _))
        (mul_nonneg (couplingDist_nonneg hv0 hv1 hτ hu0 hu1 hm1 _ _)
          (couplingDist_nonneg hv0 hv1 hτ hu0 hu1 hm1 _ _))
    exact False.elim (h ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩)
  have hswap1 : ∀ x y z w : Fin 4, P x y z w → P y x z w := by
    intro x y z w h
    simp only [P] at h ⊢
    rw [couplingDist_comm v τ u m y x, mul_comm (couplingDist v τ u m y z),
      mul_comm (couplingDist v τ u m y w), add_comm]
    exact h
  have hswap2 : ∀ x y z w : Fin 4, P x y z w → P x y w z := by
    intro x y z w h
    simp only [P] at h ⊢
    rw [couplingDist_comm v τ u m w z, add_comm]
    exact h
  have hswap3 : ∀ x y z w : Fin 4, P x y z w → P z w x y := by
    intro x y z w h
    simp only [P] at h ⊢
    rw [mul_comm (couplingDist v τ u m z w), couplingDist_comm v τ u m z x,
      couplingDist_comm v τ u m w y, couplingDist_comm v τ u m z y,
      couplingDist_comm v τ u m w x, mul_comm (couplingDist v τ u m y z)]
    exact h
  by_cases hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
    change P a b c d
    rcases lt_or_gt_of_ne hab with hab' | hba'
    · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
      · rcases lt_or_gt_of_ne hac with hac' | hca'
        · exact couplingDist_ptolemy_ordered hv0 hv1 hτ hm1 hm2 hab' hcd' hac' hbc hbd
        · exact hswap3 c d a b
            (couplingDist_ptolemy_ordered hv0 hv1 hτ hm1 hm2 hcd' hab' hca' had.symm hbd.symm)
      · rcases lt_or_gt_of_ne had with had' | hda'
        · exact hswap2 a b d c
            (couplingDist_ptolemy_ordered hv0 hv1 hτ hm1 hm2 hab' hdc' had' hbd hbc)
        · exact hswap2 a b d c (hswap3 d c a b
            (couplingDist_ptolemy_ordered hv0 hv1 hτ hm1 hm2 hdc' hab' hda' hac.symm hbc.symm))
    · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
      · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
        · exact hswap1 b a c d
            (couplingDist_ptolemy_ordered hv0 hv1 hτ hm1 hm2 hba' hcd' hbc' hac had)
        · exact hswap1 b a c d (hswap3 c d b a
            (couplingDist_ptolemy_ordered hv0 hv1 hτ hm1 hm2 hcd' hba' hcb' hbd.symm had.symm))
      · rcases lt_or_gt_of_ne hbd with hbd' | hdb'
        · exact hswap1 b a c d (hswap2 b a d c
            (couplingDist_ptolemy_ordered hv0 hv1 hτ hm1 hm2 hba' hdc' hbd' had hac))
        · exact hswap1 b a c d (hswap2 b a d c (hswap3 d c b a
            (couplingDist_ptolemy_ordered hv0 hv1 hτ hm1 hm2 hdc' hba' hdb' hbc.symm hac.symm)))
  · exact hdeg a b c d hne

/-- Construct a Ptolemaic `PseudoMetricSpace (Fin 4)` from valid Bernoulli-coupling parameters. -/
@[instance_reducible]
noncomputable def couplingPseudoMetricSpace (v τ u m : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v) : PseudoMetricSpace (Fin 4) where
  dist := couplingDist v τ u m
  dist_self := couplingDist_self v τ u m
  dist_comm := couplingDist_comm v τ u m
  dist_triangle := couplingDist_triangle hv0 hv1 hτ hu0 hu1 hm1 hm2
  edist x y := ENNReal.ofReal (couplingDist v τ u m x y)
  edist_dist x y := by simp

@[simp]
theorem couplingPseudoMetricSpace_dist (v τ u m : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v) (i j : Fin 4) :
    @dist (Fin 4) (couplingPseudoMetricSpace v τ u m hv0 hv1 hτ hu0 hu1 hm1 hm2).toDist i j =
      couplingDist v τ u m i j := by rfl

theorem couplingPseudoMetricSpace_isPtolemaic (v τ u m : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v) :
    @Metric.IsPtolemaic (Fin 4)
      (couplingPseudoMetricSpace v τ u m hv0 hv1 hτ hu0 hu1 hm1 hm2) := by
  exact @Metric.IsPtolemaic.mk (Fin 4)
    (couplingPseudoMetricSpace v τ u m hv0 hv1 hτ hu0 hu1 hm1 hm2)
    fun a b c d ↦ by
      simpa only [couplingPseudoMetricSpace_dist] using
        couplingDist_ptolemy hv0 hv1 hτ hu0 hu1 hm1 hm2 a b c d

/-- One-way Bernoulli-coupling parametrization (`thm:coupling-chart`) for any four points
`A, P, B, O` in a Ptolemaic pseudometric space with `d(A, B) = 1`, `d(A, P) = v`,
`d(P, B) = 1 - v`. -/
theorem couplingChart_of_isPtolemaic {X : Type*} [PseudoMetricSpace X] [Metric.IsPtolemaic X]
    {A P B O : X} {v : ℝ} (hAB : dist A B = 1) (hAP : dist A P = v) (hPB : dist P B = 1 - v) :
    ∃! p : ℝ × ℝ × ℝ,
      0 ≤ p.1 ∧ p.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ |p.2.1 - v| ≤ p.2.2 ∧
        p.2.2 ≤ p.2.1 + v - 2 * p.2.1 * v ∧
        dist O A = p.1 + p.2.1 ∧ dist O B = p.1 + 1 - p.2.1 ∧ dist O P = p.1 + p.2.2 := by
  let τ : ℝ := (dist O A + dist O B - 1) / 2
  let u : ℝ := dist O A - τ
  let m : ℝ := dist O P - τ
  have hOA : dist O A = τ + u := by simp only [u]; ring
  have hOB : dist O B = τ + 1 - u := by simp only [u, τ]; ring
  have hOP : dist O P = τ + m := by simp only [m]; ring
  have hτ : 0 ≤ τ := by
    have htri := dist_triangle A O B
    rw [dist_comm A O, hAB] at htri; linarith
  have hu0 : 0 ≤ u := by
    have htri := dist_triangle O A B
    rw [hAB] at htri; linarith
  have hu1 : u ≤ 1 := by
    have htri := dist_triangle O B A
    rw [dist_comm B A, hAB] at htri; linarith
  have hm_lo1 : u - v ≤ m := by
    have htri := dist_triangle O P A
    rw [dist_comm P A, hAP] at htri; linarith
  have hm_lo2 : v - u ≤ m := by
    have htri := dist_triangle O P B
    rw [hPB, hOB, hOP] at htri; linarith
  have hm1 : |u - v| ≤ m := abs_le.mpr ⟨by linarith, hm_lo1⟩
  have hm2 : m ≤ u + v - 2 * u * v := by
    have hp := Metric.ptolemy_ineq A B O P
    rw [hAB, hAP, dist_comm B P, hPB, dist_comm A O, dist_comm B O, hOA, hOB, hOP] at hp
    nlinarith
  refine ⟨(τ, u, m), ⟨hτ, ⟨hu0, hu1⟩, hm1, hm2, hOA, hOB, hOP⟩, ?_⟩
  rintro ⟨τ', u', m'⟩ ⟨_, _, _, _, h1, h2, h3⟩
  have hτeq : τ' = τ := by simp only [τ]; linarith
  subst hτeq
  have hueq : u' = u := by simp only [u]; linarith
  have hmeq : m' = m := by simp only [m]; linarith
  simp only [hueq, hmeq]

/-- Bernoulli-coupling parametrization (`thm:coupling-chart`): a four-point pseudometric space
indexed by `Fin 4` with geodesic insertion `d(e 0, e 2) = 1`, `d(e 0, e 1) = v`,
`d(e 1, e 2) = 1 - v` is Ptolemaic iff there exist unique parameters `τ ≥ 0`, `u ∈ [0, 1]`, and
`|u - v| ≤ m ≤ u + v - 2uv` matching the remaining three distances. -/
theorem couplingChart_iff {X : Type*} [PseudoMetricSpace X] (e : Fin 4 ≃ X) {v : ℝ}
    (hAB : dist (e 0) (e 2) = 1) (hAP : dist (e 0) (e 1) = v)
    (hPB : dist (e 1) (e 2) = 1 - v) :
    Metric.IsPtolemaic X ↔
      ∃! p : ℝ × ℝ × ℝ,
        0 ≤ p.1 ∧ p.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ |p.2.1 - v| ≤ p.2.2 ∧
          p.2.2 ≤ p.2.1 + v - 2 * p.2.1 * v ∧
          dist (e 3) (e 0) = p.1 + p.2.1 ∧
          dist (e 3) (e 2) = p.1 + 1 - p.2.1 ∧
          dist (e 3) (e 1) = p.1 + p.2.2 := by
  have hv0 : 0 ≤ v := hAP ▸ dist_nonneg
  have hv1 : v ≤ 1 := by linarith [hPB ▸ (dist_nonneg : 0 ≤ dist (e 1) (e 2))]
  constructor
  · intro hptol
    exact @couplingChart_of_isPtolemaic X _ hptol (e 0) (e 1) (e 2) (e 3) v hAB hAP hPB
  · rintro ⟨⟨τ, u, m⟩, ⟨hτ, ⟨hu0, hu1⟩, hm1, hm2, h30, h32, h31⟩, _⟩
    have hdist_eq : ∀ i j : Fin 4, dist (e i) (e j) = couplingDist v τ u m i j := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
        | exact (dist_self _).trans (couplingDist_self v τ u m _).symm
        | exact hAP.trans (couplingDist_zero_one v τ u m).symm
        | exact hAB.trans (couplingDist_zero_two v τ u m).symm
        | exact ((dist_comm _ _).trans h30).trans (couplingDist_zero_three v τ u m).symm
        | exact ((dist_comm _ _).trans hAP).trans (couplingDist_one_zero v τ u m).symm
        | exact hPB.trans (couplingDist_one_two v τ u m).symm
        | exact ((dist_comm _ _).trans h31).trans (couplingDist_one_three v τ u m).symm
        | exact ((dist_comm _ _).trans hAB).trans (couplingDist_two_zero v τ u m).symm
        | exact ((dist_comm _ _).trans hPB).trans (couplingDist_two_one v τ u m).symm
        | exact ((dist_comm _ _).trans h32).trans (couplingDist_two_three v τ u m).symm
        | exact h30.trans (couplingDist_three_zero v τ u m).symm
        | exact h31.trans (couplingDist_three_one v τ u m).symm
        | exact h32.trans (couplingDist_three_two v τ u m).symm
    refine ⟨fun x y z w ↦ ?_⟩
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z,
      ← e.apply_symm_apply w]
    simp only [hdist_eq]
    exact couplingDist_ptolemy hv0 hv1 hτ hu0 hu1 hm1 hm2 _ _ _ _

theorem couplingTable_nonneg {v u m : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v)
    (i j : Fin 2) : 0 ≤ couplingTable v u m i j := by
  have huv := abs_le.mp hm1
  have hδ : 0 ≤ couplingDelta v u m := by rw [couplingDelta_def]; linarith
  fin_cases i <;> fin_cases j
  · change 0 ≤ couplingTable v u m 0 0
    rw [couplingTable_zero_zero]; exact add_nonneg (mul_nonneg hu0 hv0) hδ
  · change 0 ≤ couplingTable v u m 0 1
    rw [couplingTable_zero_one, couplingDelta_def]; linarith
  · change 0 ≤ couplingTable v u m 1 0
    rw [couplingTable_one_zero, couplingDelta_def]; linarith
  · change 0 ≤ couplingTable v u m 1 1
    rw [couplingTable_one_one]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)) hδ

theorem couplingTable_rowSum (v u m : ℝ) :
    (∑ j : Fin 2, couplingTable v u m 0 j) = u ∧
      (∑ j : Fin 2, couplingTable v u m 1 j) = 1 - u := by
  simp only [Fin.sum_univ_two, couplingTable_zero_zero, couplingTable_zero_one,
    couplingTable_one_zero, couplingTable_one_one]
  constructor <;> ring

theorem couplingTable_colSum (v u m : ℝ) :
    (∑ i : Fin 2, couplingTable v u m i 0) = v ∧
      (∑ i : Fin 2, couplingTable v u m i 1) = 1 - v := by
  simp only [Fin.sum_univ_two, couplingTable_zero_zero, couplingTable_zero_one,
    couplingTable_one_zero, couplingTable_one_one]
  constructor <;> ring

theorem couplingTable_det (v u m : ℝ) :
    Matrix.det (couplingTable v u m) = couplingDelta v u m := by
  rw [Matrix.det_fin_two]
  simp only [couplingTable_zero_zero, couplingTable_zero_one, couplingTable_one_zero,
    couplingTable_one_one]
  ring

theorem couplingTable_nonneg_and_det_iff {v u m : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((∀ i j : Fin 2, 0 ≤ couplingTable v u m i j) ∧ 0 ≤ Matrix.det (couplingTable v u m)) ↔
      |u - v| ≤ m ∧ m ≤ u + v - 2 * u * v := by
  constructor
  · rintro ⟨h, hdet⟩
    have h01 := h 0 1
    have h10 := h 1 0
    rw [couplingTable_zero_one, couplingDelta_def] at h01
    rw [couplingTable_one_zero, couplingDelta_def] at h10
    rw [couplingTable_det, couplingDelta_def] at hdet
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨hm1, hm2⟩
    refine ⟨couplingTable_nonneg hv0 hv1 hu0 hu1 hm1 hm2, ?_⟩
    rw [couplingTable_det, couplingDelta_def]; linarith

theorem ptolemy_slack_eq_two_delta (v τ u m : ℝ) :
    couplingDist v τ u m 0 1 * couplingDist v τ u m 3 2 +
      couplingDist v τ u m 3 0 * couplingDist v τ u m 1 2 -
      couplingDist v τ u m 0 2 * couplingDist v τ u m 3 1 = 2 * couplingDelta v u m := by
  simp only [couplingDist_zero_one, couplingDist_three_two, couplingDist_three_zero,
    couplingDist_one_two, couplingDist_zero_two, couplingDist_three_one, couplingDelta_def]
  ring

/-- Projective simplex form `\eqref{eq:simplex-chamber}` of the Bernoulli-coupling chamber. -/
theorem simplex_chamber {v τ u m : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v) :
    let τhat := τ / (1 + τ)
    let ξ₀ := couplingTable v u m 0 0 / (1 + τ)
    let ξ₁ := couplingTable v u m 0 1 / (1 + τ)
    let ξ₂ := couplingTable v u m 1 0 / (1 + τ)
    let ξ₃ := couplingTable v u m 1 1 / (1 + τ)
    0 ≤ τhat ∧ 0 ≤ ξ₀ ∧ 0 ≤ ξ₁ ∧ 0 ≤ ξ₂ ∧ 0 ≤ ξ₃ ∧
      τhat + ξ₀ + ξ₁ + ξ₂ + ξ₃ = 1 ∧ ξ₁ * ξ₂ ≤ ξ₀ * ξ₃ ∧
      couplingDist v τ u m 0 1 / (1 + τ) = ξ₀ + ξ₂ ∧
      couplingDist v τ u m 1 2 / (1 + τ) = ξ₁ + ξ₃ ∧
      couplingDist v τ u m 3 0 / (1 + τ) = τhat + ξ₀ + ξ₁ ∧
      couplingDist v τ u m 3 1 / (1 + τ) = τhat + ξ₁ + ξ₂ ∧
      couplingDist v τ u m 3 2 / (1 + τ) = τhat + ξ₂ + ξ₃ := by
  have h1τ : 0 < 1 + τ := by linarith
  have hnn := couplingTable_nonneg hv0 hv1 hu0 hu1 hm1 hm2
  have hdet := couplingTable_det v u m
  have hδ : 0 ≤ couplingDelta v u m := by rw [couplingDelta_def]; linarith
  refine ⟨div_nonneg hτ h1τ.le, div_nonneg (hnn 0 0) h1τ.le, div_nonneg (hnn 0 1) h1τ.le,
    div_nonneg (hnn 1 0) h1τ.le, div_nonneg (hnn 1 1) h1τ.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [couplingTable_zero_zero, couplingTable_zero_one, couplingTable_one_zero,
      couplingTable_one_one]
    field_simp; ring
  · have hmul : couplingTable v u m 0 0 * couplingTable v u m 1 1 -
        couplingTable v u m 0 1 * couplingTable v u m 1 0 = couplingDelta v u m := by
      rw [← hdet, Matrix.det_fin_two]
    have hid : couplingTable v u m 0 0 / (1 + τ) * (couplingTable v u m 1 1 / (1 + τ)) -
        couplingTable v u m 0 1 / (1 + τ) * (couplingTable v u m 1 0 / (1 + τ)) =
        (couplingTable v u m 0 0 * couplingTable v u m 1 1 -
          couplingTable v u m 0 1 * couplingTable v u m 1 0) / (1 + τ) ^ 2 := by
      rw [div_mul_div_comm, div_mul_div_comm, ← sq, div_sub_div_same]
    have hsub : 0 ≤ couplingTable v u m 0 0 / (1 + τ) * (couplingTable v u m 1 1 / (1 + τ)) -
        couplingTable v u m 0 1 / (1 + τ) * (couplingTable v u m 1 0 / (1 + τ)) := by
      rw [hid, hmul]; exact div_nonneg hδ (sq_nonneg _)
    linarith
  · simp only [couplingDist_zero_one, couplingTable_zero_zero, couplingTable_one_zero]
    field_simp; ring
  · simp only [couplingDist_one_two, couplingTable_zero_one, couplingTable_one_one]
    field_simp; ring
  · simp only [couplingDist_three_zero, couplingTable_zero_zero, couplingTable_zero_one]
    field_simp; ring
  · simp only [couplingDist_three_one, couplingTable_zero_one, couplingTable_one_zero,
      couplingDelta_def]
    field_simp; ring
  · simp only [couplingDist_three_two, couplingTable_one_zero, couplingTable_one_one]
    field_simp; ring

end Papers.arxiv_2608_20606
