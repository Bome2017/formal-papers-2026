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

public import Papers.arxiv_2608_20606.TwoSummandAndCube
public import PaperLib.Geometry.Metric.PtolemaicSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Crossing Double-Geodesic Face and Symmetric Projective Star Formula

This module formalizes the crossing Ptolemy face parametrization, the symmetric projective star
formula, the metric specialization to the Bernstein cube, and the sharp crossing double-geodesic
partial-correlation theorem from Eren Ercan, "Ptolemaic negative type and the values q(6) and
q(7)" (`arXiv:2608.20606`):

## Main declarations
- `crossingFaceDist`, `crossingFaceMetricSpace`, `crossingFace_isPtolemaic`,
  `crossingFace_converse`, `crossingFace_inversion`: parametrization of the crossing Ptolemy
  double-geodesic face (`prop:mismatch`).
- `starDist`, `starMetricSpace`, `star_isPtolemaic`, `starInvDist`, `starH0`, `starH1`, `starN`,
  `schurEntry_starInvDist`, `star_partialCorr_eq`, `star_partialCorr_smul`,
  `star_partialCorr_swap12`, `star_partialCorr_swap23`, `star_partialCorr_swap13`: symmetric
  projective three-leaf star partial-correlation formula (`thm:star-formula`).
- `star_specialization`: metric specialization of `starH0`, `starH1`, `starN` to the Bernstein
  cube polynomials (`lem:specialization`).
- `star_partialCorr_bounds`, `star_partialCorr_eq_neg_kappaQ_iff`, `double_geodesic_partialCorr`,
  `crossing_qstar_boundary`, `crossingFace_qstar_half`, `completeSplit_two_three_crossing_qstar`:
  sharp crossing double-geodesic correlation theorem and `q_*` boundary (`thm:double-geodesic`,
  `cor:qstar-boundary`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Private four-point Ptolemy symmetry reduction -/

private lemma ptolemy_degenerate_fin4 (d : Fin 4 → Fin 4 → ℝ)
    (h0 : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x) (hnn : ∀ x y, 0 ≤ d x y)
    {x y z w : Fin 4} (hdeg : ¬ (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w)) :
    d x y * d z w ≤ d x z * d y w + d x w * d y z := by
  by_cases hxy : x = y
  · subst hxy; simp only [h0, zero_mul]
    exact add_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
  by_cases hxz : x = z
  · subst hxz; simp only [h0, zero_mul, zero_add, hsym y x, mul_comm (d x w), le_refl]
  by_cases hxw : x = w
  · subst hxw; simp only [h0, zero_mul, add_zero, hsym y x, mul_comm (d x z), hsym z x, le_refl]
  by_cases hyz : y = z
  · subst hyz; simp only [h0, mul_zero, add_zero, le_refl]
  by_cases hyw : y = w
  · subst hyw; simp only [h0, mul_zero, zero_add, hsym z y, le_refl]
  by_cases hzw : z = w
  · subst hzw; simp only [h0, mul_zero]
    exact add_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
  exact False.elim (hdeg ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩)

private lemma ptolemy_of_ordered_fin4 (d : Fin 4 → Fin 4 → ℝ)
    (h0 : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x) (hnn : ∀ x y, 0 ≤ d x y)
    (h1 : d 0 1 * d 2 3 ≤ d 0 2 * d 1 3 + d 0 3 * d 1 2)
    (h2 : d 0 2 * d 1 3 ≤ d 0 1 * d 2 3 + d 0 3 * d 2 1)
    (h3 : d 0 3 * d 1 2 ≤ d 0 1 * d 3 2 + d 0 2 * d 3 1)
    (a b c e : Fin 4) :
    d a b * d c e ≤ d a c * d b e + d a e * d b c := by
  let P (x y z w : Fin 4) : Prop := d x y * d z w ≤ d x z * d y w + d x w * d y z
  have hord : ∀ {x y z w : Fin 4},
      x < y → z < w → x < z → y ≠ z → y ≠ w → P x y z w := by
    intro x y z w hxy hzw hxz hyz hyw
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
      simp at hxy hzw hxz hyz hyw
    · exact h1
    · exact h2
    · exact h3
  have hswap1 : ∀ {x y z w : Fin 4}, P x y z w → P y x z w := by
    intro x y z w h
    simp only [P] at h ⊢
    rw [hsym y x, mul_comm (d y z) (d x w), mul_comm (d y w) (d x z), add_comm]
    exact h
  have hswap2 : ∀ {x y z w : Fin 4}, P x y z w → P x y w z := by
    intro x y z w h
    simp only [P] at h ⊢
    rw [hsym w z, add_comm]
    exact h
  have hswap3 : ∀ {x y z w : Fin 4}, P x y z w → P z w x y := by
    intro x y z w h
    simp only [P] at h ⊢
    rw [mul_comm (d z w), hsym z x, hsym w y, hsym z y, hsym w x, mul_comm (d y z)]
    exact h
  by_cases hne : a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e
  · obtain ⟨hab, hac, hae, hbc, hbe, hce⟩ := hne
    change P a b c e
    rcases lt_or_gt_of_ne hab with hab' | hba'
    · rcases lt_or_gt_of_ne hce with hce' | hec'
      · rcases lt_or_gt_of_ne hac with hac' | hca'
        · exact hord hab' hce' hac' hbc hbe
        · exact hswap3 (hord hce' hab' hca' hae.symm hbe.symm)
      · rcases lt_or_gt_of_ne hae with hae' | hea'
        · exact hswap2 (hord hab' hec' hae' hbe hbc)
        · exact hswap2 (hswap3 (hord hec' hab' hea' hac.symm hbc.symm))
    · rcases lt_or_gt_of_ne hce with hce' | hec'
      · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
        · exact hswap1 (hord hba' hce' hbc' hac hae)
        · exact hswap1 (hswap3 (hord hce' hba' hcb' hbe.symm hae.symm))
      · rcases lt_or_gt_of_ne hbe with hbe' | heb'
        · exact hswap1 (hswap2 (hord hba' hec' hbe' hae hac))
        · exact hswap1 (hswap2 (hswap3 (hord hec' hba' heb' hbc.symm hac.symm)))
  · exact ptolemy_degenerate_fin4 d h0 hsym hnn hne

/-! ### Crossing Ptolemy face parametrization (`prop:mismatch`) -/

/-- Distance kernel of the crossing Ptolemy double-geodesic face on `{A=0, B=1, P=2, O=3}`. -/
def crossingFaceDist (α θ : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then α
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 - α
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then θ
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 - θ
  else α + θ - 2 * α * θ

theorem crossingFaceDist_def (α θ : ℝ) (i j : Fin 4) :
    crossingFaceDist α θ i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then α
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 - α
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then θ
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 - θ
      else α + θ - 2 * α * θ := by rfl

@[simp]
theorem crossingFaceDist_self (α θ : ℝ) (i : Fin 4) : crossingFaceDist α θ i i = 0 := by
  simp only [crossingFaceDist_def, ↓reduceIte]

theorem crossingFaceDist_comm (α θ : ℝ) (i j : Fin 4) :
    crossingFaceDist α θ i j = crossingFaceDist α θ j i := by
  fin_cases i <;> fin_cases j <;> simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_zero_one (α θ : ℝ) : crossingFaceDist α θ 0 1 = 1 := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_one_zero (α θ : ℝ) : crossingFaceDist α θ 1 0 = 1 := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_zero_two (α θ : ℝ) : crossingFaceDist α θ 0 2 = α := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_two_zero (α θ : ℝ) : crossingFaceDist α θ 2 0 = α := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_one_two (α θ : ℝ) : crossingFaceDist α θ 1 2 = 1 - α := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_two_one (α θ : ℝ) : crossingFaceDist α θ 2 1 = 1 - α := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_zero_three (α θ : ℝ) : crossingFaceDist α θ 0 3 = θ := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_three_zero (α θ : ℝ) : crossingFaceDist α θ 3 0 = θ := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_one_three (α θ : ℝ) : crossingFaceDist α θ 1 3 = 1 - θ := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_three_one (α θ : ℝ) : crossingFaceDist α θ 3 1 = 1 - θ := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_two_three (α θ : ℝ) :
    crossingFaceDist α θ 2 3 = α + θ - 2 * α * θ := by
  simp [crossingFaceDist_def]

@[simp]
theorem crossingFaceDist_three_two (α θ : ℝ) :
    crossingFaceDist α θ 3 2 = α + θ - 2 * α * θ := by
  simp [crossingFaceDist_def]

theorem crossingFaceDist_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {i j : Fin 4} (hij : i ≠ j) :
    0 < crossingFaceDist α θ i j := by
  have hm : α + θ - 2 * α * θ = α * (1 - θ) + θ * (1 - α) := by ring
  have hp1 : 0 < α * (1 - θ) := mul_pos hα0 (sub_pos.mpr hθ1)
  have hp2 : 0 < θ * (1 - α) := mul_pos hθ0 (sub_pos.mpr hα1)
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

theorem crossingFaceDist_nonneg {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i j : Fin 4) : 0 ≤ crossingFaceDist α θ i j := by
  have hm : α + θ - 2 * α * θ = α * (1 - θ) + θ * (1 - α) := by ring
  have hp1 : 0 ≤ α * (1 - θ) := mul_nonneg hα0 (sub_nonneg.mpr hθ1)
  have hp2 : 0 ≤ θ * (1 - α) := mul_nonneg hθ0 (sub_nonneg.mpr hα1)
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem crossingFaceDist_triangle {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i j k : Fin 4) :
    crossingFaceDist α θ i k ≤ crossingFaceDist α θ i j + crossingFaceDist α θ j k := by
  have hm1 : 0 ≤ α * θ := mul_nonneg hα0 hθ0
  have hm2 : 0 ≤ α * (1 - θ) := mul_nonneg hα0 (sub_nonneg.mpr hθ1)
  have hm3 : 0 ≤ θ * (1 - α) := mul_nonneg hθ0 (sub_nonneg.mpr hα1)
  have hm4 : 0 ≤ (1 - α) * (1 - θ) := mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr hθ1)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> linarith

theorem crossingFaceDist_ptolemy {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (a b c d : Fin 4) :
    crossingFaceDist α θ a b * crossingFaceDist α θ c d ≤
      crossingFaceDist α θ a c * crossingFaceDist α θ b d +
        crossingFaceDist α θ a d * crossingFaceDist α θ b c := by
  refine ptolemy_of_ordered_fin4 (crossingFaceDist α θ) (crossingFaceDist_self α θ)
    (crossingFaceDist_comm α θ) (crossingFaceDist_nonneg hα0 hα1 hθ0 hθ1) ?_ ?_ ?_ a b c d
  · simp only [crossingFaceDist_zero_one, crossingFaceDist_two_three, crossingFaceDist_zero_two,
      crossingFaceDist_one_three, crossingFaceDist_zero_three, crossingFaceDist_one_two]
    linarith
  · simp only [crossingFaceDist_zero_two, crossingFaceDist_one_three, crossingFaceDist_zero_one,
      crossingFaceDist_two_three, crossingFaceDist_zero_three, crossingFaceDist_two_one]
    have h : 0 ≤ 2 * θ * (1 - α) := mul_nonneg (by positivity) (sub_nonneg.mpr hα1)
    linarith
  · simp only [crossingFaceDist_zero_three, crossingFaceDist_one_two, crossingFaceDist_zero_one,
      crossingFaceDist_three_two, crossingFaceDist_zero_two, crossingFaceDist_three_one]
    have h : 0 ≤ 2 * α * (1 - θ) := mul_nonneg (by positivity) (sub_nonneg.mpr hθ1)
    linarith

/-- Metric space structure on `Fin 4` for the crossing Ptolemy face with `0 < α, θ < 1`. -/
@[instance_reducible]
noncomputable def crossingFaceMetricSpace (α θ : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) : MetricSpace (Fin 4) where
  dist := crossingFaceDist α θ
  dist_self := crossingFaceDist_self α θ
  dist_comm := crossingFaceDist_comm α θ
  dist_triangle := crossingFaceDist_triangle hα0.le hα1.le hθ0.le hθ1.le
  eq_of_dist_eq_zero {i j} h := by
    by_contra hij
    exact (crossingFaceDist_pos hα0 hα1 hθ0 hθ1 hij).ne' h

@[simp]
theorem crossingFaceMetricSpace_dist (α θ : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (i j : Fin 4) :
    @dist (Fin 4) (crossingFaceMetricSpace α θ hα0 hα1 hθ0 hθ1).toDist i j =
      crossingFaceDist α θ i j := by rfl

theorem crossingFace_isPtolemaic (α θ : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    @Metric.IsPtolemaic (Fin 4)
      (crossingFaceMetricSpace α θ hα0 hα1 hθ0 hθ1).toPseudoMetricSpace :=
  @Metric.IsPtolemaic.mk (Fin 4)
    (crossingFaceMetricSpace α θ hα0 hα1 hθ0 hθ1).toPseudoMetricSpace
    (fun a b c d ↦ crossingFaceDist_ptolemy hα0.le hα1.le hθ0.le hθ1.le a b c d)

theorem crossingFace_geodesic_P (α θ : ℝ) :
    crossingFaceDist α θ 0 1 = crossingFaceDist α θ 0 2 + crossingFaceDist α θ 2 1 := by
  simp

theorem crossingFace_geodesic_O (α θ : ℝ) :
    crossingFaceDist α θ 0 1 = crossingFaceDist α θ 0 3 + crossingFaceDist α θ 3 1 := by
  simp

theorem crossingFace_ptolemy_eq (α θ : ℝ) :
    crossingFaceDist α θ 0 1 * crossingFaceDist α θ 2 3 =
      crossingFaceDist α θ 0 2 * crossingFaceDist α θ 1 3 +
        crossingFaceDist α θ 0 3 * crossingFaceDist α θ 2 1 := by
  simp; ring

/-- Converse of `prop:mismatch`: every four-point metric satisfying the two geodesic equalities
and the crossing Ptolemy equality is a positive scalar multiple of `crossingFaceDist α θ`. -/
theorem crossingFace_converse {X : Type*} [MetricSpace X] {A B P O : X}
    (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O) (hBP : B ≠ P) (hBO : B ≠ O) (_hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B)
    (hgeoO : dist A B = dist A O + dist O B)
    (hptol : dist A B * dist P O = dist A P * dist B O + dist A O * dist P B) :
    let α := dist A P / dist A B
    let θ := dist A O / dist A B
    let f : Fin 4 → X := fun i ↦ match i with | 0 => A | 1 => B | 2 => P | 3 => O
    0 < α ∧ α < 1 ∧ 0 < θ ∧ θ < 1 ∧
      ∀ i j : Fin 4, dist (f i) (f j) = dist A B * crossingFaceDist α θ i j := by
  intro α θ f
  have hdAB : 0 < dist A B := dist_pos.mpr hAB
  have hdAP : 0 < dist A P := dist_pos.mpr hAP
  have hdPB : 0 < dist P B := dist_pos.mpr hBP.symm
  have hdAO : 0 < dist A O := dist_pos.mpr hAO
  have hdOB : 0 < dist O B := dist_pos.mpr hBO.symm
  have hα0 : 0 < α := div_pos hdAP hdAB
  have hα1 : α < 1 := (div_lt_one hdAB).mpr (by linarith)
  have hθ0 : 0 < θ := div_pos hdAO hdAB
  have hθ1 : θ < 1 := (div_lt_one hdAB).mpr (by linarith)
  refine ⟨hα0, hα1, hθ0, hθ1, fun i j ↦ ?_⟩
  have h1α : dist A B * (1 - α) = dist P B := by
    simp only [α]; field_simp [hdAB.ne']; linarith
  have h1θ : dist A B * (1 - θ) = dist O B := by
    simp only [θ]; field_simp [hdAB.ne']; linarith
  have hαeq : dist A B * α = dist A P := mul_div_cancel₀ _ hdAB.ne'
  have hθeq : dist A B * θ = dist A O := mul_div_cancel₀ _ hdAB.ne'
  have hm : dist A B * (α + θ - 2 * α * θ) = dist P O := by
    have hmul : dist A B * (dist A B * (α + θ - 2 * α * θ)) = dist A B * dist P O := by
      have hexp : dist A B * (dist A B * (α + θ - 2 * α * θ)) =
          (dist A B * α) * (dist A B - dist A B * θ) +
            (dist A B * θ) * (dist A B - dist A B * α) := by ring
      rw [hexp, hαeq, hθeq]
      have hBO' : dist A B - dist A O = dist B O := by rw [dist_comm B O]; linarith
      have hPB' : dist A B - dist A P = dist P B := by linarith
      rw [hBO', hPB', hptol]
    exact mul_left_cancel₀ hdAB.ne' hmul
  fin_cases i <;> fin_cases j <;> dsimp only [f]
  · simp [dist_self]
  · simp [crossingFaceDist_zero_one]
  · simp [crossingFaceDist_zero_two, hαeq]
  · simp [crossingFaceDist_zero_three, hθeq]
  · simp [crossingFaceDist_one_zero, dist_comm]
  · simp [dist_self]
  · simp [crossingFaceDist_one_two, dist_comm, h1α]
  · simp [crossingFaceDist_one_three, dist_comm, h1θ]
  · simp [crossingFaceDist_two_zero, dist_comm, hαeq]
  · simp [crossingFaceDist_two_one, h1α]
  · simp [dist_self]
  · simp [crossingFaceDist_two_three, hm]
  · simp [crossingFaceDist_three_zero, dist_comm, hθeq]
  · simp [crossingFaceDist_three_one, h1θ]
  · simp [crossingFaceDist_three_two, dist_comm, hm]
  · simp [dist_self]

/-! ### Three-leaf star metric and projective star formula (`thm:star-formula`) -/

/-- Distance kernel of a three-leaf star centered at `B₀ = 1` with leaves `A₀ = 0, P = 2, O = 3`
and branch lengths `a, b, c`. -/
def starDist (a b c : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then b
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then c
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then a + b
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then a + c
  else b + c

theorem starDist_def (a b c : ℝ) (i j : Fin 4) :
    starDist a b c i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then b
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then c
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then a + b
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then a + c
      else b + c := by rfl

@[simp]
theorem starDist_self (a b c : ℝ) (i : Fin 4) : starDist a b c i i = 0 := by
  simp only [starDist_def, ↓reduceIte]

theorem starDist_comm (a b c : ℝ) (i j : Fin 4) : starDist a b c i j = starDist a b c j i := by
  fin_cases i <;> fin_cases j <;> simp [starDist_def]

@[simp]
theorem starDist_zero_one (a b c : ℝ) : starDist a b c 0 1 = a := by simp [starDist_def]

@[simp]
theorem starDist_one_zero (a b c : ℝ) : starDist a b c 1 0 = a := by simp [starDist_def]

@[simp]
theorem starDist_one_two (a b c : ℝ) : starDist a b c 1 2 = b := by simp [starDist_def]

@[simp]
theorem starDist_two_one (a b c : ℝ) : starDist a b c 2 1 = b := by simp [starDist_def]

@[simp]
theorem starDist_one_three (a b c : ℝ) : starDist a b c 1 3 = c := by simp [starDist_def]

@[simp]
theorem starDist_three_one (a b c : ℝ) : starDist a b c 3 1 = c := by simp [starDist_def]

@[simp]
theorem starDist_zero_two (a b c : ℝ) : starDist a b c 0 2 = a + b := by simp [starDist_def]

@[simp]
theorem starDist_two_zero (a b c : ℝ) : starDist a b c 2 0 = a + b := by simp [starDist_def]

@[simp]
theorem starDist_zero_three (a b c : ℝ) : starDist a b c 0 3 = a + c := by simp [starDist_def]

@[simp]
theorem starDist_three_zero (a b c : ℝ) : starDist a b c 3 0 = a + c := by simp [starDist_def]

@[simp]
theorem starDist_two_three (a b c : ℝ) : starDist a b c 2 3 = b + c := by simp [starDist_def]

@[simp]
theorem starDist_three_two (a b c : ℝ) : starDist a b c 3 2 = b + c := by simp [starDist_def]

theorem starDist_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {i j : Fin 4}
    (hij : i ≠ j) : 0 < starDist a b c i j := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

theorem starDist_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (i j : Fin 4) :
    0 ≤ starDist a b c i j := by
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem starDist_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (i j k : Fin 4) :
    starDist a b c i k ≤ starDist a b c i j + starDist a b c j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> linarith

theorem starDist_ptolemy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (x y z w : Fin 4) :
    starDist a b c x y * starDist a b c z w ≤
      starDist a b c x z * starDist a b c y w + starDist a b c x w * starDist a b c y z := by
  refine ptolemy_of_ordered_fin4 (starDist a b c) (starDist_self a b c) (starDist_comm a b c)
    (starDist_nonneg ha hb hc) ?_ ?_ ?_ x y z w
  · simp; nlinarith
  · simp; nlinarith
  · simp; nlinarith

/-- Metric space structure on `Fin 4` for a three-leaf star with positive branch lengths. -/
@[instance_reducible]
noncomputable def starMetricSpace (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MetricSpace (Fin 4) where
  dist := starDist a b c
  dist_self := starDist_self a b c
  dist_comm := starDist_comm a b c
  dist_triangle := starDist_triangle ha.le hb.le hc.le
  eq_of_dist_eq_zero {i j} h := by
    by_contra hij
    exact (starDist_pos ha hb hc hij).ne' h

@[simp]
theorem starMetricSpace_dist (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i j : Fin 4) :
    @dist (Fin 4) (starMetricSpace a b c ha hb hc).toDist i j = starDist a b c i j := by rfl

theorem star_isPtolemaic (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    @Metric.IsPtolemaic (Fin 4) (starMetricSpace a b c ha hb hc).toPseudoMetricSpace :=
  @Metric.IsPtolemaic.mk (Fin 4) (starMetricSpace a b c ha hb hc).toPseudoMetricSpace
    (fun x y z w ↦ starDist_ptolemy ha.le hb.le hc.le x y z w)

/-- Inversion of `crossingFaceDist α θ` at `0` (`A`) gives a three-leaf star centered at `1` (`B`)
with branch lengths `1`, `(1 - α) / α`, `(1 - θ) / θ`. -/
theorem crossingFace_inversion {α θ : ℝ} (hα : α ≠ 0) (hθ : θ ≠ 0) (i j : Fin 4) :
    Metric.ptolemyInversionDist (crossingFaceDist α θ) 0 i j =
      starDist 1 ((1 - α) / α) ((1 - θ) / θ) i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [Metric.ptolemyInversionDist_self, Metric.ptolemyInversionDist_base_left,
      Metric.ptolemyInversionDist_base_right, Metric.ptolemyInversionDist_of_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, crossingFaceDist_def, starDist_def,
      ↓reduceIte, Fin.isValue, and_self, and_true, or_self, or_true,
      and_false, or_false, Fin.reduceFinMk] <;>
    field_simp [hα, hθ] <;> ring

/-- Metric inversion of the three-leaf star `starDist a b c` at leaf `A₀ = 0`. -/
noncomputable def starInvDist (a b c : ℝ) : Fin 4 → Fin 4 → ℝ :=
  Metric.ptolemyInversionDist (starDist a b c) 0

theorem starInvDist_def (a b c : ℝ) (i j : Fin 4) :
    starInvDist a b c i j = Metric.ptolemyInversionDist (starDist a b c) 0 i j := by rfl

@[simp]
theorem starInvDist_self (a b c : ℝ) (i : Fin 4) : starInvDist a b c i i = 0 :=
  Metric.ptolemyInversionDist_self (starDist a b c) 0 i

theorem starInvDist_comm (a b c : ℝ) (i j : Fin 4) :
    starInvDist a b c i j = starInvDist a b c j i :=
  Metric.ptolemyInversionDist_symm (starDist_comm a b c) 0 i j

@[simp]
theorem starInvDist_zero_one (a b c : ℝ) : starInvDist a b c 0 1 = 1 / a := by
  simp [starInvDist_def]

@[simp]
theorem starInvDist_one_zero (a b c : ℝ) : starInvDist a b c 1 0 = 1 / a := by
  simp [starInvDist_def]

@[simp]
theorem starInvDist_zero_two (a b c : ℝ) : starInvDist a b c 0 2 = 1 / (a + b) := by
  simp [starInvDist_def]

@[simp]
theorem starInvDist_two_zero (a b c : ℝ) : starInvDist a b c 2 0 = 1 / (a + b) := by
  simp [starInvDist_def]

@[simp]
theorem starInvDist_zero_three (a b c : ℝ) : starInvDist a b c 0 3 = 1 / (a + c) := by
  simp [starInvDist_def]

@[simp]
theorem starInvDist_three_zero (a b c : ℝ) : starInvDist a b c 3 0 = 1 / (a + c) := by
  simp [starInvDist_def]

@[simp]
theorem starInvDist_one_two (a b c : ℝ) : starInvDist a b c 1 2 = b / (a * (a + b)) := by
  simp [starInvDist_def]

@[simp]
theorem starInvDist_two_one (a b c : ℝ) : starInvDist a b c 2 1 = b / (a * (a + b)) := by
  simp [starInvDist_def, mul_comm]

@[simp]
theorem starInvDist_one_three (a b c : ℝ) : starInvDist a b c 1 3 = c / (a * (a + c)) := by
  simp [starInvDist_def]

@[simp]
theorem starInvDist_three_one (a b c : ℝ) : starInvDist a b c 3 1 = c / (a * (a + c)) := by
  simp [starInvDist_def, mul_comm]

@[simp]
theorem starInvDist_two_three (a b c : ℝ) :
    starInvDist a b c 2 3 = (b + c) / ((a + b) * (a + c)) := by
  simp [starInvDist_def]

@[simp]
theorem starInvDist_three_two (a b c : ℝ) :
    starInvDist a b c 3 2 = (b + c) / ((a + b) * (a + c)) := by
  simp [starInvDist_def, mul_comm]

/-- First Heron polynomial `ℋ_0 = Her(U, V, W)` in `thm:star-formula`. -/
noncomputable def starH0 (q a b c : ℝ) : ℝ :=
  heronPoly ((a + b) ^ q) ((a + c) ^ q) ((b + c) ^ q)

theorem starH0_def (q a b c : ℝ) :
    starH0 q a b c = heronPoly ((a + b) ^ q) ((a + c) ^ q) ((b + c) ^ q) := by rfl

/-- Second Heron polynomial `ℋ_1 = Her(AW, BV, CU)` in `thm:star-formula`. -/
noncomputable def starH1 (q a b c : ℝ) : ℝ :=
  heronPoly (a ^ q * (b + c) ^ q) (b ^ q * (a + c) ^ q) (c ^ q * (a + b) ^ q)

theorem starH1_def (q a b c : ℝ) :
    starH1 q a b c =
      heronPoly (a ^ q * (b + c) ^ q) (b ^ q * (a + c) ^ q) (c ^ q * (a + b) ^ q) := by rfl

/-- Numerator `𝒩` in `thm:star-formula`. -/
noncomputable def starN (q a b c : ℝ) : ℝ :=
  a ^ q * (b + c) ^ q * ((a + b) ^ q + (a + c) ^ q - (b + c) ^ q) +
    b ^ q * (a + c) ^ q * ((a + b) ^ q + (b + c) ^ q - (a + c) ^ q) +
    c ^ q * (a + b) ^ q * ((a + c) ^ q + (b + c) ^ q - (a + b) ^ q) -
    2 * (a + b) ^ q * (a + c) ^ q * (b + c) ^ q

theorem starN_def (q a b c : ℝ) :
    starN q a b c =
      a ^ q * (b + c) ^ q * ((a + b) ^ q + (a + c) ^ q - (b + c) ^ q) +
        b ^ q * (a + c) ^ q * ((a + b) ^ q + (b + c) ^ q - (a + c) ^ q) +
        c ^ q * (a + b) ^ q * ((a + c) ^ q + (b + c) ^ q - (a + b) ^ q) -
        2 * (a + b) ^ q * (a + c) ^ q * (b + c) ^ q := by rfl

theorem schurEntry_starInvDist {q a b c : ℝ} (hq0 : q ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    schurEntry (starInvDist a b c) q 2 3 0 0 =
        starH0 q a b c / (4 * (a + b) ^ q * (a + c) ^ q * (b + c) ^ q) ∧
      schurEntry (starInvDist a b c) q 2 3 1 1 =
        starH1 q a b c / (4 * (a ^ q) ^ 2 * (a + b) ^ q * (a + c) ^ q * (b + c) ^ q) ∧
      schurEntry (starInvDist a b c) q 2 3 0 1 =
        starN q a b c / (4 * a ^ q * (a + b) ^ q * (a + c) ^ q * (b + c) ^ q) := by
  have hab : 0 < a + b := add_pos ha hb
  have hac : 0 < a + c := add_pos ha hc
  have hbc : 0 < b + c := add_pos hb hc
  have hAq : a ^ q ≠ 0 := (Real.rpow_pos_of_pos ha q).ne'
  have hUq : (a + b) ^ q ≠ 0 := (Real.rpow_pos_of_pos hab q).ne'
  have hVq : (a + c) ^ q ≠ 0 := (Real.rpow_pos_of_pos hac q).ne'
  have hWq : (b + c) ^ q ≠ 0 := (Real.rpow_pos_of_pos hbc q).ne'
  have hp01 : (1 / a) ^ q = 1 / a ^ q := by
    rw [Real.div_rpow zero_le_one ha.le, Real.one_rpow]
  have hp02 : (1 / (a + b)) ^ q = 1 / (a + b) ^ q := by
    rw [Real.div_rpow zero_le_one hab.le, Real.one_rpow]
  have hp03 : (1 / (a + c)) ^ q = 1 / (a + c) ^ q := by
    rw [Real.div_rpow zero_le_one hac.le, Real.one_rpow]
  have hp12 : (b / (a * (a + b))) ^ q = b ^ q / (a ^ q * (a + b) ^ q) := by
    rw [Real.div_rpow hb.le (mul_pos ha hab).le, Real.mul_rpow ha.le hab.le]
  have hp13 : (c / (a * (a + c))) ^ q = c ^ q / (a ^ q * (a + c) ^ q) := by
    rw [Real.div_rpow hc.le (mul_pos ha hac).le, Real.mul_rpow ha.le hac.le]
  have hp23 : ((b + c) / ((a + b) * (a + c))) ^ q =
      (b + c) ^ q / ((a + b) ^ q * (a + c) ^ q) := by
    rw [Real.div_rpow hbc.le (mul_pos hab hac).le, Real.mul_rpow hab.le hac.le]
  simp only [schurEntry_def, schoenbergEntry_def, starInvDist_self, starInvDist_zero_one,
    starInvDist_two_zero, starInvDist_zero_three, starInvDist_three_zero, starInvDist_two_one,
    starInvDist_one_three, starInvDist_three_one, starInvDist_two_three, Real.zero_rpow hq0,
    hp01, hp02, hp03, hp12, hp13, hp23, starH0_def, starH1_def, starN_def, heronPoly_def]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hAq, hUq, hVq, hWq] <;> ring

private lemma starInvDist_schurEntry_pos {q a b c : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < schurEntry (starInvDist a b c) q 2 3 0 0 ∧
      0 < schurEntry (starInvDist a b c) q 2 3 1 1 := by
  let mStar : MetricSpace (Fin 4) := starMetricSpace a b c ha hb hc
  have pStar : @Metric.IsPtolemaic (Fin 4) mStar.toPseudoMetricSpace :=
    star_isPtolemaic a b c ha hb hc
  let instInv : MetricSpace (Metric.PtolemyInversion (Fin 4) 0) :=
    @Metric.instMetricSpacePtolemyInversion (Fin 4) mStar pStar 0
  let p0 : Metric.PtolemyInversion (Fin 4) 0 := ⟨0⟩
  let p1 : Metric.PtolemyInversion (Fin 4) 0 := ⟨1⟩
  let p2 : Metric.PtolemyInversion (Fin 4) 0 := ⟨2⟩
  let p3 : Metric.PtolemyInversion (Fin 4) 0 := ⟨3⟩
  have h20 : p2 ≠ p0 := fun h ↦ absurd (congrArg Metric.PtolemyInversion.val h) (by decide)
  have h21 : p2 ≠ p1 := fun h ↦ absurd (congrArg Metric.PtolemyInversion.val h) (by decide)
  have h23 : p2 ≠ p3 := fun h ↦ absurd (congrArg Metric.PtolemyInversion.val h) (by decide)
  have h03 : p0 ≠ p3 := fun h ↦ absurd (congrArg Metric.PtolemyInversion.val h) (by decide)
  have h13 : p1 ≠ p3 := fun h ↦ absurd (congrArg Metric.PtolemyInversion.val h) (by decide)
  have hs0 := @schurEntry_pos_of_lt_two (Metric.PtolemyInversion (Fin 4) 0) instInv
    p2 p0 p3 h20 h23 h03 q hq0 hq2
  have hs1 := @schurEntry_pos_of_lt_two (Metric.PtolemyInversion (Fin 4) 0) instInv
    p2 p1 p3 h21 h23 h13 q hq0 hq2
  have hd : ∀ i j : Fin 4,
      @dist (Metric.PtolemyInversion (Fin 4) 0) instInv.toDist ⟨i⟩ ⟨j⟩ =
        starInvDist a b c i j := fun i j ↦ by
    change Metric.ptolemyInversionDist (starDist a b c) 0 i j = starInvDist a b c i j
    rw [starInvDist_def]
  have hs0' : @schurEntry (Metric.PtolemyInversion (Fin 4) 0)
      (@dist _ instInv.toDist) q p2 p3 p0 p0 =
      schurEntry (starInvDist a b c) q 2 3 0 0 := by
    simp only [schurEntry_def, schoenbergEntry_def, p0, p2, p3, hd]
  have hs1' : @schurEntry (Metric.PtolemyInversion (Fin 4) 0)
      (@dist _ instInv.toDist) q p2 p3 p1 p1 =
      schurEntry (starInvDist a b c) q 2 3 1 1 := by
    simp only [schurEntry_def, schoenbergEntry_def, p1, p2, p3, hd]
  exact ⟨hs0' ▸ hs0, hs1' ▸ hs1⟩

theorem starH0_pos {q a b c : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < starH0 q a b c := by
  have hpos := (starInvDist_schurEntry_pos hq0 hq2 ha hb hc).1
  rw [(schurEntry_starInvDist hq0.ne' ha hb hc).1] at hpos
  have hden : 0 < 4 * (a + b) ^ q * (a + c) ^ q * (b + c) ^ q := by
    have := add_pos ha hb; have := add_pos ha hc; have := add_pos hb hc; positivity
  exact (div_pos_iff_of_pos_right hden).mp hpos

theorem starH1_pos {q a b c : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < starH1 q a b c := by
  have hpos := (starInvDist_schurEntry_pos hq0 hq2 ha hb hc).2
  rw [(schurEntry_starInvDist hq0.ne' ha hb hc).2.1] at hpos
  have hden : 0 < 4 * (a ^ q) ^ 2 * (a + b) ^ q * (a + c) ^ q * (b + c) ^ q := by
    have := add_pos ha hb; have := add_pos ha hc; have := add_pos hb hc; positivity
  exact (div_pos_iff_of_pos_right hden).mp hpos

theorem star_partialCorr_eq {q a b c : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    partialCorr (starInvDist a b c) q 0 1 2 3 =
      starN q a b c / Real.sqrt (starH0 q a b c * starH1 q a b c) := by
  obtain ⟨h00, h11, h01⟩ := schurEntry_starInvDist hq0.ne' ha hb hc
  have hH0 : 0 < starH0 q a b c := starH0_pos hq0 hq2 ha hb hc
  have hH1 : 0 < starH1 q a b c := starH1_pos hq0 hq2 ha hb hc
  have hab : 0 < a + b := add_pos ha hb
  have hac : 0 < a + c := add_pos ha hc
  have hbc : 0 < b + c := add_pos hb hc
  let D : ℝ := 4 * a ^ q * (a + b) ^ q * (a + c) ^ q * (b + c) ^ q
  have hD : 0 < D := by simp only [D]; positivity
  have hprod : (starH0 q a b c / (4 * (a + b) ^ q * (a + c) ^ q * (b + c) ^ q)) *
      (starH1 q a b c / (4 * (a ^ q) ^ 2 * (a + b) ^ q * (a + c) ^ q * (b + c) ^ q)) =
      (starH0 q a b c * starH1 q a b c) / D ^ 2 := by
    simp only [D]; ring
  rw [partialCorr_def, h00, h11, h01, hprod, Real.sqrt_div (mul_pos hH0 hH1).le,
    Real.sqrt_sq hD.le]
  dsimp only [D] at hD ⊢
  exact div_div_div_cancel_right₀ hD.ne' _ _

theorem starH0_smul (q : ℝ) {t a b c : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    starH0 q (t * a) (t * b) (t * c) = (t ^ q) ^ 2 * starH0 q a b c := by
  have hab : t * a + t * b = t * (a + b) := by ring
  have hac : t * a + t * c = t * (a + c) := by ring
  have hbc : t * b + t * c = t * (b + c) := by ring
  rw [starH0_def, starH0_def, hab, hac, hbc, Real.mul_rpow ht.le (add_pos ha hb).le,
    Real.mul_rpow ht.le (add_pos ha hc).le, Real.mul_rpow ht.le (add_pos hb hc).le,
    heronPoly_def, heronPoly_def]
  ring

theorem starH1_smul (q : ℝ) {t a b c : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    starH1 q (t * a) (t * b) (t * c) = (t ^ q) ^ 4 * starH1 q a b c := by
  have hab : t * a + t * b = t * (a + b) := by ring
  have hac : t * a + t * c = t * (a + c) := by ring
  have hbc : t * b + t * c = t * (b + c) := by ring
  rw [starH1_def, starH1_def, hab, hac, hbc, Real.mul_rpow ht.le ha.le,
    Real.mul_rpow ht.le hb.le, Real.mul_rpow ht.le hc.le,
    Real.mul_rpow ht.le (add_pos ha hb).le, Real.mul_rpow ht.le (add_pos ha hc).le,
    Real.mul_rpow ht.le (add_pos hb hc).le, heronPoly_def, heronPoly_def]
  ring

theorem starN_smul (q : ℝ) {t a b c : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    starN q (t * a) (t * b) (t * c) = (t ^ q) ^ 3 * starN q a b c := by
  have hab : t * a + t * b = t * (a + b) := by ring
  have hac : t * a + t * c = t * (a + c) := by ring
  have hbc : t * b + t * c = t * (b + c) := by ring
  rw [starN_def, starN_def, hab, hac, hbc, Real.mul_rpow ht.le ha.le,
    Real.mul_rpow ht.le hb.le, Real.mul_rpow ht.le hc.le,
    Real.mul_rpow ht.le (add_pos ha hb).le, Real.mul_rpow ht.le (add_pos ha hc).le,
    Real.mul_rpow ht.le (add_pos hb hc).le]
  ring

theorem star_ratio_smul (q : ℝ) {t a b c : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    starN q (t * a) (t * b) (t * c) /
        Real.sqrt (starH0 q (t * a) (t * b) (t * c) * starH1 q (t * a) (t * b) (t * c)) =
      starN q a b c / Real.sqrt (starH0 q a b c * starH1 q a b c) := by
  rw [starH0_smul q ht ha hb hc, starH1_smul q ht ha hb hc, starN_smul q ht ha hb hc]
  have hmul : (t ^ q) ^ 2 * starH0 q a b c * ((t ^ q) ^ 4 * starH1 q a b c) =
      ((t ^ q) ^ 3) ^ 2 * (starH0 q a b c * starH1 q a b c) := by ring
  have htq : 0 < (t ^ q) ^ 3 := by positivity
  rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htq.le,
    mul_div_mul_left _ _ htq.ne']

theorem star_partialCorr_smul {q t a b c : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    partialCorr (starInvDist (t * a) (t * b) (t * c)) q 0 1 2 3 =
      partialCorr (starInvDist a b c) q 0 1 2 3 := by
  rw [star_partialCorr_eq hq0 hq2 (mul_pos ht ha) (mul_pos ht hb) (mul_pos ht hc),
    star_partialCorr_eq hq0 hq2 ha hb hc]
  exact star_ratio_smul q ht ha hb hc

theorem starH0_swap12 (q a b c : ℝ) : starH0 q b a c = starH0 q a b c := by
  rw [starH0_def, starH0_def, add_comm b a, heronPoly_def, heronPoly_def]; ring

theorem starH0_swap23 (q a b c : ℝ) : starH0 q a c b = starH0 q a b c := by
  rw [starH0_def, starH0_def, add_comm c b, heronPoly_def, heronPoly_def]; ring

theorem starH0_swap13 (q a b c : ℝ) : starH0 q c b a = starH0 q a b c := by
  rw [starH0_def, starH0_def, add_comm c b, add_comm c a, heronPoly_def, heronPoly_def]; ring

theorem starH1_swap12 (q a b c : ℝ) : starH1 q b a c = starH1 q a b c := by
  rw [starH1_def, starH1_def, add_comm b a, heronPoly_def, heronPoly_def]; ring

theorem starH1_swap23 (q a b c : ℝ) : starH1 q a c b = starH1 q a b c := by
  rw [starH1_def, starH1_def, add_comm c b, heronPoly_def, heronPoly_def]; ring

theorem starH1_swap13 (q a b c : ℝ) : starH1 q c b a = starH1 q a b c := by
  rw [starH1_def, starH1_def, add_comm c b, add_comm c a, heronPoly_def, heronPoly_def]; ring

theorem starN_swap12 (q a b c : ℝ) : starN q b a c = starN q a b c := by
  rw [starN_def, starN_def, add_comm b a]; ring

theorem starN_swap23 (q a b c : ℝ) : starN q a c b = starN q a b c := by
  rw [starN_def, starN_def, add_comm c b]; ring

theorem starN_swap13 (q a b c : ℝ) : starN q c b a = starN q a b c := by
  rw [starN_def, starN_def, add_comm c b, add_comm c a]; ring

theorem star_partialCorr_swap12 {q a b c : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    partialCorr (starInvDist b a c) q 0 1 2 3 = partialCorr (starInvDist a b c) q 0 1 2 3 := by
  rw [star_partialCorr_eq hq0 hq2 hb ha hc, star_partialCorr_eq hq0 hq2 ha hb hc,
    starH0_swap12, starH1_swap12, starN_swap12]

theorem star_partialCorr_swap23 {q a b c : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    partialCorr (starInvDist a c b) q 0 1 2 3 = partialCorr (starInvDist a b c) q 0 1 2 3 := by
  rw [star_partialCorr_eq hq0 hq2 ha hc hb, star_partialCorr_eq hq0 hq2 ha hb hc,
    starH0_swap23, starH1_swap23, starN_swap23]

theorem star_partialCorr_swap13 {q a b c : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    partialCorr (starInvDist c b a) q 0 1 2 3 = partialCorr (starInvDist a b c) q 0 1 2 3 := by
  rw [star_partialCorr_eq hq0 hq2 hc hb ha, star_partialCorr_eq hq0 hq2 ha hb hc,
    starH0_swap13, starH1_swap13, starN_swap13]

/-! ### Metric specialization (`lem:specialization`) -/

private lemma rpow_half_sq {t q : ℝ} (ht : 0 ≤ t) : (t ^ (q / 2)) ^ 2 = t ^ q := by
  rw [← Real.rpow_two, ← Real.rpow_mul ht, show q / 2 * 2 = q by ring]

private lemma one_add_rpow_eq_cubeA {q t : ℝ} (hq1 : 1 ≤ q) (ht : 0 < t) :
    let x := t ^ (q / 2)
    let h := hq q
    let u := if q = 1 then 0 else etaQ q t / h
    (1 + t) ^ q = 1 + x ^ 2 + h * u * x := by
  intro x h u
  have hx2 : x ^ 2 = t ^ q := rpow_half_sq ht.le
  by_cases hqeq : q = 1
  · subst hqeq
    simp only [x, h, u, hq_one, ↓reduceIte, mul_zero, zero_mul, add_zero]
    rw [hx2, Real.rpow_one, Real.rpow_one]
  · have hqgt : 1 < q := lt_of_le_of_ne hq1 (Ne.symm hqeq)
    have hhpos : 0 < h := hq_pos hqgt
    have hu : u = etaQ q t / h := ite_eq_right_iff.mpr (fun heq ↦ absurd heq hqeq)
    have hmul : h * (etaQ q t / h) = etaQ q t := mul_div_cancel₀ _ hhpos.ne'
    have htx : t ^ (q / 2) = x := rfl
    rw [hu, hmul, etaQ_def, htx, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne', hx2]
    ring

/-- Metric specialization (`lem:specialization`): expressing `starH0`, `starH1`, `starN`, and
the star partial correlation for `(1, p, o)` with `0 < p ≤ o ≤ 1` in terms of the Bernstein
cube polynomials. -/
theorem star_specialization {q p o : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hp : 0 < p) (hpo : p ≤ o) (ho : o ≤ 1) :
    let x := o ^ (q / 2)
    let y := (p / o) ^ (q / 2)
    let h := hq q
    let e := if q = 1 then 0 else etaQ q o / h
    let f := if q = 1 then 0 else etaQ q (p / o) / h
    let d := if q = 1 then 0 else etaQ q p / h
    (0 < x ∧ x ≤ 1) ∧ (0 < y ∧ y ≤ 1) ∧ (0 ≤ h ∧ h ≤ 1) ∧
      (0 ≤ e ∧ e ≤ 1) ∧ (0 ≤ f ∧ f ≤ 1) ∧ (0 ≤ d ∧ d ≤ 1) ∧
      starH0 q 1 p o = x ^ 2 * cubeHx x y h e f d ∧
      starH1 q 1 p o = x ^ 4 * y ^ 2 * cubeHy x y h e f d ∧
      starN q 1 p o = -x ^ 3 * y * cubeN x y h e f d ∧
      partialCorr (starInvDist 1 p o) q 0 1 2 3 =
        -cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) := by
  intro x y h e f d
  have ho0 : 0 < o := lt_of_lt_of_le hp hpo
  have hp1 : p ≤ 1 := le_trans hpo ho
  have hpo0 : 0 < p / o := div_pos hp ho0
  have hpo1 : p / o ≤ 1 := (div_le_one ho0).mpr hpo
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  have hqpos : 0 < q := by linarith
  have hq2pos : 0 < q / 2 := by linarith
  have hx0 : 0 < x := Real.rpow_pos_of_pos ho0 _
  have hx1 : x ≤ 1 := Real.rpow_le_one ho0.le ho hq2pos.le
  have hy0 : 0 < y := Real.rpow_pos_of_pos hpo0 _
  have hy1 : y ≤ 1 := Real.rpow_le_one hpo0.le hpo1 hq2pos.le
  have hh0 : 0 ≤ h := hq_nonneg hq1
  have hh1 : h ≤ 1 := hq_le_one hq3
  have hebd : 0 ≤ e ∧ e ≤ 1 := by
    by_cases hqeq : q = 1
    · simp [e, hqeq]
    · have hhpos : 0 < h := hq_pos (lt_of_le_of_ne hq1 (Ne.symm hqeq))
      simp only [e, hqeq, ↓reduceIte]
      exact ⟨div_nonneg (etaQ_nonneg hq1 ho0) hhpos.le,
        (div_le_one hhpos).mpr (etaQ_le_hq hq1 hq2.le ho0)⟩
  have hfbd : 0 ≤ f ∧ f ≤ 1 := by
    by_cases hqeq : q = 1
    · simp [f, hqeq]
    · have hhpos : 0 < h := hq_pos (lt_of_le_of_ne hq1 (Ne.symm hqeq))
      simp only [f, hqeq, ↓reduceIte]
      exact ⟨div_nonneg (etaQ_nonneg hq1 hpo0) hhpos.le,
        (div_le_one hhpos).mpr (etaQ_le_hq hq1 hq2.le hpo0)⟩
  have hdbd : 0 ≤ d ∧ d ≤ 1 := by
    by_cases hqeq : q = 1
    · simp [d, hqeq]
    · have hhpos : 0 < h := hq_pos (lt_of_le_of_ne hq1 (Ne.symm hqeq))
      simp only [d, hqeq, ↓reduceIte]
      exact ⟨div_nonneg (etaQ_nonneg hq1 hp) hhpos.le,
        (div_le_one hhpos).mpr (etaQ_le_hq hq1 hq2.le hp)⟩
  have h1q : (1 : ℝ) ^ q = 1 := Real.one_rpow q
  have hoq : o ^ q = x ^ 2 := (rpow_half_sq ho0.le).symm
  have hxy_eq : p ^ (q / 2) = x * y := by
    have hmul : p = o * (p / o) := (mul_div_cancel₀ p ho0.ne').symm
    conv_lhs => rw [hmul, Real.mul_rpow ho0.le hpo0.le]
  have hpq : p ^ q = x ^ 2 * y ^ 2 := by
    rw [← rpow_half_sq hp.le, hxy_eq]; ring
  have hV : (1 + o) ^ q = cubeAx x h e := by
    rw [cubeAx_def]; exact one_add_rpow_eq_cubeA hq1 ho0
  have hAy_eq : (1 + p / o) ^ q = cubeAy y h f := by
    rw [cubeAy_def]; exact one_add_rpow_eq_cubeA hq1 hpo0
  have hW : (p + o) ^ q = x ^ 2 * cubeAy y h f := by
    have hfac : p + o = o * (1 + p / o) := by field_simp [ho0.ne']; ring
    rw [hfac, Real.mul_rpow ho0.le (by positivity), hoq, hAy_eq]
  have hU : (1 + p) ^ q = 1 + x ^ 2 * y ^ 2 + h * d * x * y := by
    have hu := one_add_rpow_eq_cubeA hq1 hp
    dsimp only at hu
    rw [hxy_eq] at hu
    linarith [show (x * y) ^ 2 = x ^ 2 * y ^ 2 by ring,
      show h * d * (x * y) = h * d * x * y by ring]
  have hH0_eq : starH0 q 1 p o = x ^ 2 * cubeHx x y h e f d := by
    rw [starH0_def, hU, hV, hW, cubeHx_def, cubeP_def, cubeAx_def, cubeAy_def, heronPoly_def]
    ring
  have hH1_eq : starH1 q 1 p o = x ^ 4 * y ^ 2 * cubeHy x y h e f d := by
    rw [starH1_def, h1q, hpq, hoq, hU, hV, hW, cubeHy_def, cubeQ_def, cubeAx_def, cubeAy_def,
      heronPoly_def]
    ring
  have hN_eq : starN q 1 p o = -x ^ 3 * y * cubeN x y h e f d := by
    rw [starN_def, h1q, hpq, hoq, hU, hV, hW, cubeN_def, cubeP_def, cubeQ_def, cubeAx_def,
      cubeAy_def]
    ring
  refine ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨hh0, hh1⟩, hebd, hfbd, hdbd, hH0_eq, hH1_eq, hN_eq, ?_⟩
  rw [star_partialCorr_eq hqpos hq2 zero_lt_one hp ho0, hH0_eq, hH1_eq, hN_eq]
  have hHxpos : 0 < cubeHx x y h e f d := by
    linarith [three_le_cubeHx hx0.le hx1 hy0.le hy1 hh0 hh1 hebd.1 hebd.2 hfbd.1 hfbd.2
      hdbd.1 hdbd.2]
  have hHypos : 0 < cubeHy x y h e f d := by
    linarith [three_le_cubeHy hx0.le hx1 hy0.le hy1 hh0 hh1 hebd.1 hebd.2 hfbd.1 hfbd.2
      hdbd.1 hdbd.2]
  have hmul : x ^ 2 * cubeHx x y h e f d * (x ^ 4 * y ^ 2 * cubeHy x y h e f d) =
      (x ^ 3 * y) ^ 2 * (cubeHx x y h e f d * cubeHy x y h e f d) := by ring
  have hx3y : 0 < x ^ 3 * y := by positivity
  rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx3y.le]
  field_simp [hx3y.ne']

/-! ### Sharp double-geodesic correlation (`thm:double-geodesic`, `cor:qstar-boundary`) -/

/-- Closed form `\eqref{eq:q-one-star}` of the symmetric star correlation at `q = 1`. -/
theorem star_q_one_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    starH0 1 a b c = 4 * (a * b + b * c + c * a) ∧
      starH1 1 a b c = 4 * a * b * c * (a + b + c) ∧
      starN 1 a b c = -4 * a * b * c ∧
      partialCorr (starInvDist a b c) 1 0 1 2 3 =
        -Real.sqrt (a * b * c / ((a + b + c) * (a * b + b * c + c * a))) := by
  have h0 : starH0 1 a b c = 4 * (a * b + b * c + c * a) := by
    rw [starH0_def, Real.rpow_one, Real.rpow_one, Real.rpow_one, heronPoly_def]; ring
  have h1 : starH1 1 a b c = 4 * a * b * c * (a + b + c) := by
    rw [starH1_def, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
      Real.rpow_one, heronPoly_def]
    ring
  have hN : starN 1 a b c = -4 * a * b * c := by
    rw [starN_def, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
      Real.rpow_one]
    ring
  refine ⟨h0, h1, hN, ?_⟩
  rw [star_partialCorr_eq zero_lt_one (by norm_num) ha hb hc, h0, h1, hN]
  have hsum : 0 < a + b + c := by linarith
  have hpair : 0 < a * b + b * c + c * a := by positivity
  have hprod : 4 * (a * b + b * c + c * a) * (4 * a * b * c * (a + b + c)) =
      (4 * a * b * c) ^ 2 * ((a + b + c) * (a * b + b * c + c * a) / (a * b * c)) := by
    field_simp [ha.ne', hb.ne', hc.ne']
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hfrac : -4 * a * b * c /
      (4 * a * b * c * Real.sqrt ((a + b + c) * (a * b + b * c + c * a) / (a * b * c))) =
      -(1 / Real.sqrt ((a + b + c) * (a * b + b * c + c * a) / (a * b * c))) := by
    field_simp [ha.ne', hb.ne', hc.ne']
  rw [hfrac, Real.sqrt_div (by positivity), one_div_div, ← Real.sqrt_div (by positivity)]

private lemma cubeN_pos_of_norm {q p o : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hp : 0 < p) (hpo : p ≤ o) (ho : o ≤ 1) :
    let x := o ^ (q / 2)
    let y := (p / o) ^ (q / 2)
    let h := hq q
    let e := if q = 1 then 0 else etaQ q o / h
    let f := if q = 1 then 0 else etaQ q (p / o) / h
    let d := if q = 1 then 0 else etaQ q p / h
    0 < cubeN x y h e f d := by
  intro x y h e f d
  have ho0 : 0 < o := lt_of_lt_of_le hp hpo
  have hpo0 : 0 < p / o := div_pos hp ho0
  have hq0 : 0 < q := by linarith
  obtain ⟨⟨hx0, _⟩, ⟨hy0, _⟩, ⟨hh0, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨hd0, _⟩, _⟩ :=
    star_specialization hq1 hq3 hp hpo ho
  have hxy_eq : p ^ (q / 2) = x * y := by
    have hmul : p = o * (p / o) := (mul_div_cancel₀ p ho0.ne').symm
    conv_lhs => rw [hmul, Real.mul_rpow ho0.le hpo0.le]
  have hpq : p ^ q = x ^ 2 * y ^ 2 := by rw [← rpow_half_sq hp.le, hxy_eq]; ring
  have hoq : o ^ q = x ^ 2 := (rpow_half_sq ho0.le).symm
  have hV : (1 + o) ^ q = cubeAx x h e := by
    rw [cubeAx_def]; exact one_add_rpow_eq_cubeA hq1 ho0
  have hW : (p + o) ^ q = x ^ 2 * cubeAy y h f := by
    have hfac : p + o = o * (1 + p / o) := by field_simp [ho0.ne']; ring
    rw [hfac, Real.mul_rpow ho0.le (by positivity), hoq, cubeAy_def]
    exact congrArg (x ^ 2 * ·) (one_add_rpow_eq_cubeA hq1 hpo0)
  have hU : (1 + p) ^ q = 1 + x ^ 2 * y ^ 2 + h * d * x * y := by
    have hu := one_add_rpow_eq_cubeA hq1 hp
    dsimp only at hu
    rw [hxy_eq] at hu
    linarith [show (x * y) ^ 2 = x ^ 2 * y ^ 2 by ring,
      show h * d * (x * y) = h * d * x * y by ring]
  have hxP : x * cubeP x y h e f d = (1 + o) ^ q + (p + o) ^ q - (1 + p) ^ q := by
    rw [hV, hW, hU, cubeP_def, cubeAx_def, cubeAy_def]; ring
  have hx2yQ : x ^ 2 * y * cubeQ x y h e f d =
      (p + o) ^ q + p ^ q * (1 + o) ^ q - o ^ q * (1 + p) ^ q := by
    rw [hpq, hoq, hV, hW, hU, cubeQ_def, cubeAx_def, cubeAy_def]; ring
  have hPpos : 0 < cubeP x y h e f d := by
    have hle : (1 + p) ^ q ≤ (1 + o) ^ q :=
      Real.rpow_le_rpow (by positivity) (by linarith) hq0.le
    have hWpos : 0 < (p + o) ^ q := Real.rpow_pos_of_pos (by linarith) q
    have hprod : 0 < x * cubeP x y h e f d := by rw [hxP]; linarith
    exact (mul_pos_iff_of_pos_left hx0).mp hprod
  have hQpos : 0 < cubeQ x y h e f d := by
    have hmul_le : o * (1 + p) ≤ p + o := by nlinarith
    have hpow_le : o ^ q * (1 + p) ^ q ≤ (p + o) ^ q := by
      rw [← Real.mul_rpow ho0.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hmul_le hq0.le
    have hpVpos : 0 < p ^ q * (1 + o) ^ q := by positivity
    have hprod : 0 < x ^ 2 * y * cubeQ x y h e f d := by rw [hx2yQ]; linarith
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < x ^ 2 * y)).mp hprod
  have hAx : 0 ≤ cubeAx x h e := by rw [cubeAx_def]; positivity
  have hAy : 0 ≤ cubeAy y h f := by rw [cubeAy_def]; positivity
  rw [cubeN_def]
  have htail : 0 ≤ 2 * h * d * cubeAx x h e * cubeAy y h f := by positivity
  linarith [mul_pos hPpos hQpos]

private lemma eq_one_of_rpow_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : a ^ r = 1) :
    a = 1 := by
  rcases lt_trichotomy a 1 with hlt | rfl | hgt
  · exact absurd h (Real.rpow_lt_one ha.le hlt hr).ne
  · rfl
  · exact absurd h (Real.one_lt_rpow hgt hr).ne'

private lemma star_eq_neg_kappaQ_of_eq {q a : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (ha : 0 < a) :
    partialCorr (starInvDist a a a) q 0 1 2 3 = -kappaQ q := by
  have hq0 : 0 < q := by linarith
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  have hsm := star_partialCorr_smul hq0 hq2 ha zero_lt_one zero_lt_one zero_lt_one
  rw [mul_one] at hsm
  rw [hsm]
  obtain ⟨_, _, _, _, _, _, _, _, _, hspec⟩ :=
    star_specialization hq1 hq3 zero_lt_one le_rfl le_rfl
  rw [hspec]
  have hx1 : (1 : ℝ) ^ (q / 2) = 1 := Real.one_rpow _
  have hy1 : ((1 : ℝ) / 1) ^ (q / 2) = 1 := by simp
  rw [hx1, hy1]
  by_cases hqeq : q = 1
  · subst hqeq
    simp only [↓reduceIte, hq_one]
    have hHx : cubeHx 1 1 0 0 0 0 = 12 := by
      simp only [cubeHx_def, cubeAx_def, cubeAy_def, cubeP_def]; norm_num
    have hHy : cubeHy 1 1 0 0 0 0 = 12 := by
      simp only [cubeHy_def, cubeAx_def, cubeAy_def, cubeQ_def]; norm_num
    have hN : cubeN 1 1 0 0 0 0 = 4 := by
      simp only [cubeN_def, cubeAx_def, cubeAy_def, cubeP_def, cubeQ_def]; norm_num
    rw [hHx, hHy, hN, kappaQ_eq_hq, hq_one,
      show (12 : ℝ) * 12 = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · have hqgt : 1 < q := lt_of_le_of_ne hq1 (Ne.symm hqeq)
    have hhpos : 0 < hq q := hq_pos hqgt
    have he_one : (if q = 1 then (0 : ℝ) else etaQ q 1 / hq q) = 1 := by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqeq), etaQ_at_one, div_self hhpos.ne']
    have hf_one : (if q = 1 then (0 : ℝ) else etaQ q (1 / 1) / hq q) = 1 := by
      rw [div_one]; exact he_one
    rw [he_one, hf_one]
    have hHx : cubeHx 1 1 (hq q) 1 1 1 = 3 * (2 + hq q) ^ 2 := by
      simp only [cubeHx_def, cubeAx_def, cubeAy_def, cubeP_def]; ring
    have hHy : cubeHy 1 1 (hq q) 1 1 1 = 3 * (2 + hq q) ^ 2 := by
      simp only [cubeHy_def, cubeAx_def, cubeAy_def, cubeQ_def]; ring
    have hN : cubeN 1 1 (hq q) 1 1 1 = (1 + 2 * hq q) * (2 + hq q) ^ 2 := by
      simp only [cubeN_def, cubeAx_def, cubeAy_def, cubeP_def, cubeQ_def]; ring
    rw [hHx, hHy, hN, kappaQ_eq_hq]
    have hh0 : 0 ≤ hq q := hq_nonneg hq1
    have h2h : 0 < 2 + hq q := by linarith
    have hsq : 3 * (2 + hq q) ^ 2 * (3 * (2 + hq q) ^ 2) = (3 * (2 + hq q) ^ 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    field_simp [h2h.ne']

private lemma star_norm_bounds_and_eq {q p o : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hp : 0 < p) (hpo : p ≤ o) (ho : o ≤ 1) :
    (-kappaQ q ≤ partialCorr (starInvDist 1 p o) q 0 1 2 3 ∧
      partialCorr (starInvDist 1 p o) q 0 1 2 3 < 0) ∧
      (partialCorr (starInvDist 1 p o) q 0 1 2 3 = -kappaQ q → p = 1 ∧ o = 1) := by
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨hh0, hh1⟩, ⟨he0, he1⟩, ⟨hf0, hf1⟩, ⟨hd0, hd1⟩, _, _, _, hspec⟩ :=
    star_specialization hq1 hq3 hp hpo ho
  set x := o ^ (q / 2)
  set y := (p / o) ^ (q / 2)
  set h := hq q
  set e := if q = 1 then 0 else etaQ q o / h
  set f := if q = 1 then 0 else etaQ q (p / o) / h
  set d := if q = 1 then 0 else etaQ q p / h
  have hHx : 3 ≤ cubeHx x y h e f d :=
    three_le_cubeHx hx0.le hx1 hy0.le hy1 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1
  have hHy : 3 ≤ cubeHy x y h e f d :=
    three_le_cubeHy hx0.le hx1 hy0.le hy1 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1
  have hNpos : 0 < cubeN x y h e f d := cubeN_pos_of_norm hq1 hq3 hp hpo ho
  have hsqrt : 0 < Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hcb := cube_corr_bounds hx0.le hx1 hy0.le hy1 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1
  have hkappa : -(1 + 2 * h) / 3 = -kappaQ q := by
    rw [kappaQ_eq_hq]; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hspec, ← hkappa]; exact hcb.1
  · rw [hspec]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hNpos) hsqrt
  · intro heq
    rw [hspec] at heq
    have hratio : cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) =
        (1 + 2 * h) / 3 := by
      have h1 : -cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) =
          -((1 + 2 * h) / 3) := by linarith [hkappa]
      rw [neg_div] at h1
      linarith
    have hmul_rt : cubeN x y h e f d =
        ((1 + 2 * h) / 3) * Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) :=
      (div_eq_iff hsqrt.ne').mp hratio
    have hsq : cubeN x y h e f d ^ 2 =
        ((1 + 2 * h) / 3) ^ 2 * cubeHx x y h e f d * cubeHy x y h e f d := by
      have h := congrArg (· ^ 2) hmul_rt
      rw [mul_pow, Real.sq_sqrt (mul_pos (by linarith) (by linarith)).le] at h
      linarith
    have hdelta0 : cubeDelta x y h e f d = 0 := by rw [cubeDelta_def]; linarith
    have ho0 : 0 < o := lt_of_lt_of_le hp hpo
    have hq2pos : 0 < q / 2 := by linarith
    rcases eq_or_lt_of_le hq1 with rfl | hqgt
    · have h0 : h = 0 := by simp [h]
      have he' : e = 0 := by simp [e]
      have hf' : f = 0 := by simp [f]
      have hd' : d = 0 := by simp [d]
      rw [h0, he', hf', hd'] at hdelta0
      have hsum : (1 - x ^ 2) ^ 2 * y ^ 2 + x ^ 2 * (1 - y ^ 2) ^ 2 +
          (1 - x ^ 2 * y ^ 2) ^ 2 = 0 := by
        have hid : 9 * cubeDelta x y 0 0 0 0 =
            16 * ((1 - x ^ 2) ^ 2 * y ^ 2 + x ^ 2 * (1 - y ^ 2) ^ 2 +
              (1 - x ^ 2 * y ^ 2) ^ 2) := by
          simp only [cubeDelta_def, cubeHx_def, cubeHy_def, cubeN_def, cubeAx_def, cubeAy_def,
            cubeP_def, cubeQ_def]
          ring
        linarith
      have h1x_term : (1 - x ^ 2) ^ 2 * y ^ 2 = 0 := by
        have h2 : 0 ≤ x ^ 2 * (1 - y ^ 2) ^ 2 := by positivity
        have h3 : 0 ≤ (1 - x ^ 2 * y ^ 2) ^ 2 := by positivity
        linarith [show 0 ≤ (1 - x ^ 2) ^ 2 * y ^ 2 by positivity]
      have h1y_term : x ^ 2 * (1 - y ^ 2) ^ 2 = 0 := by
        have h1 : 0 ≤ (1 - x ^ 2) ^ 2 * y ^ 2 := by positivity
        have h3 : 0 ≤ (1 - x ^ 2 * y ^ 2) ^ 2 := by positivity
        linarith [show 0 ≤ x ^ 2 * (1 - y ^ 2) ^ 2 by positivity]
      have h1x : 1 - x ^ 2 = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1x_term).resolve_right (sq_pos_of_pos hy0).ne')
      have h1y : 1 - y ^ 2 = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1y_term).resolve_left (sq_pos_of_pos hx0).ne')
      have hx_eq : x = 1 :=
        (sq_eq_one_iff.mp (sub_eq_zero.mp h1x).symm).resolve_right
          (lt_trans (by norm_num : (-1 : ℝ) < 0) hx0).ne'
      have hy_eq : y = 1 :=
        (sq_eq_one_iff.mp (sub_eq_zero.mp h1y).symm).resolve_right
          (lt_trans (by norm_num : (-1 : ℝ) < 0) hy0).ne'
      have ho_eq : o = 1 := eq_one_of_rpow_eq_one ho0 hq2pos hx_eq
      have hpo_eq : p / o = 1 := eq_one_of_rpow_eq_one (div_pos hp ho0) hq2pos hy_eq
      exact ⟨by rw [ho_eq, div_one] at hpo_eq; exact hpo_eq, ho_eq⟩
    · rcases eq_or_lt_of_le hq3 with hqeq | hqlt
      · have hh_eq : h = 1 := by dsimp only [h]; rw [hqeq]; exact hq_log2_three
        rw [hh_eq] at hdelta0
        obtain ⟨he_eq, hf_eq, _⟩ :=
          cube_equality_one hx0.le hx1 hy0.le hy1 he0 he1 hf0 hf1 hd0 hd1 hdelta0
        have hqne : q ≠ 1 := hqgt.ne'
        have he_val : e = etaQ q o / h := ite_eq_right_iff.mpr (fun hc ↦ absurd hc hqne)
        have hf_val : f = etaQ q (p / o) / h := ite_eq_right_iff.mpr (fun hc ↦ absurd hc hqne)
        have he_eta : etaQ q o = hq q := by
          rw [he_val, hh_eq, div_one] at he_eq
          exact he_eq.trans hh_eq.symm
        have hf_eta : etaQ q (p / o) = hq q := by
          rw [hf_val, hh_eq, div_one] at hf_eq
          exact hf_eq.trans hh_eq.symm
        have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
        have ho_eq : o = 1 := (etaQ_eq_hq_iff hqgt hq2 ho0).mp he_eta
        have hpo_eq : p / o = 1 := (etaQ_eq_hq_iff hqgt hq2 (div_pos hp ho0)).mp hf_eta
        exact ⟨by rw [ho_eq, div_one] at hpo_eq; exact hpo_eq, ho_eq⟩
      · have hhpos : 0 < h := hq_pos hqgt
        have hhlt : h < 1 := hq_lt_one hqlt
        obtain ⟨hx_eq, hy_eq, _⟩ :=
          cube_equality_lt_one hx0.le hx1 hy0.le hy1 hhpos hhlt he0 he1 hf0 hf1 hd0 hd1 hdelta0
        have ho_eq : o = 1 := eq_one_of_rpow_eq_one ho0 hq2pos hx_eq
        have hpo_eq : p / o = 1 := eq_one_of_rpow_eq_one (div_pos hp ho0) hq2pos hy_eq
        exact ⟨by rw [ho_eq, div_one] at hpo_eq; exact hpo_eq, ho_eq⟩

private lemma star_wlog_ordered (P : ℝ → ℝ → ℝ → Prop)
    (hperm12 : ∀ x y z, 0 < x → 0 < y → 0 < z → (P x y z ↔ P y x z))
    (hperm23 : ∀ x y z, 0 < x → 0 < y → 0 < z → (P x y z ↔ P x z y))
    (hperm13 : ∀ x y z, 0 < x → 0 < y → 0 < z → (P x y z ↔ P z y x))
    (hscale : ∀ t x y z, 0 < t → 0 < x → 0 < y → 0 < z →
      (P (t * x) (t * y) (t * z) ↔ P x y z))
    (hnorm : ∀ p o, 0 < p → p ≤ o → o ≤ 1 → P 1 p o)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : P a b c := by
  have hmax : ∀ x y z, 0 < x → 0 < y → 0 < z → y ≤ x → z ≤ x → P x y z := by
    intro x y z hx hy hz hyx hzx
    rcases le_total y z with hyz | hzy
    · have hsc := hscale x⁻¹ x y z (inv_pos.mpr hx) hx hy hz
      rw [inv_mul_cancel₀ hx.ne', inv_mul_eq_div, inv_mul_eq_div] at hsc
      exact hsc.mp (hnorm (y / x) (z / x) (div_pos hy hx)
        (div_le_div_of_nonneg_right hyz hx.le) ((div_le_one hx).mpr hzx))
    · rw [hperm23 x y z hx hy hz]
      have hsc := hscale x⁻¹ x z y (inv_pos.mpr hx) hx hz hy
      rw [inv_mul_cancel₀ hx.ne', inv_mul_eq_div, inv_mul_eq_div] at hsc
      exact hsc.mp (hnorm (z / x) (y / x) (div_pos hz hx)
        (div_le_div_of_nonneg_right hzy hx.le) ((div_le_one hx).mpr hyx))
  by_cases h1 : b ≤ a ∧ c ≤ a
  · exact hmax a b c ha hb hc h1.1 h1.2
  · by_cases h2 : a ≤ b ∧ c ≤ b
    · exact (hperm12 a b c ha hb hc).mpr (hmax b a c hb ha hc h2.1 h2.2)
    · have h3 : a ≤ c ∧ b ≤ c := by
        rcases le_total b a with hba | hab
        · have hca : a < c := by
            by_contra hle; exact h1 ⟨hba, le_of_not_gt hle⟩
          exact ⟨hca.le, le_trans hba hca.le⟩
        · have hcb : b < c := by
            by_contra hle; exact h2 ⟨hab, le_of_not_gt hle⟩
          exact ⟨le_trans hab hcb.le, hcb.le⟩
      exact (hperm13 a b c ha hb hc).mpr (hmax c b a hc hb ha h3.2 h3.1)

theorem star_partialCorr_bounds {q a b c : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    -kappaQ q ≤ partialCorr (starInvDist a b c) q 0 1 2 3 ∧
      partialCorr (starInvDist a b c) q 0 1 2 3 < 0 := by
  have hq0 : 0 < q := by linarith
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  refine star_wlog_ordered
    (fun x y z ↦ -kappaQ q ≤ partialCorr (starInvDist x y z) q 0 1 2 3 ∧
      partialCorr (starInvDist x y z) q 0 1 2 3 < 0)
    (fun x y z hx hy hz ↦ by rw [star_partialCorr_swap12 hq0 hq2 hy hx hz])
    (fun x y z hx hy hz ↦ by rw [star_partialCorr_swap23 hq0 hq2 hx hz hy])
    (fun x y z hx hy hz ↦ by rw [star_partialCorr_swap13 hq0 hq2 hz hy hx])
    (fun t x y z ht hx hy hz ↦ by rw [star_partialCorr_smul hq0 hq2 ht hx hy hz])
    (fun p o hp hpo ho ↦ (star_norm_bounds_and_eq hq1 hq3 hp hpo ho).1) ha hb hc

theorem star_partialCorr_eq_neg_kappaQ_iff {q a b c : ℝ} (hq1 : 1 ≤ q)
    (hq3 : q ≤ Real.logb 2 3) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    partialCorr (starInvDist a b c) q 0 1 2 3 = -kappaQ q ↔ a = b ∧ b = c := by
  have hq0 : 0 < q := by linarith
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  refine star_wlog_ordered
    (fun x y z ↦ partialCorr (starInvDist x y z) q 0 1 2 3 = -kappaQ q ↔ x = y ∧ y = z)
    (fun x y z hx hy hz ↦ by
      have heq : (x = y ∧ y = z) ↔ (y = x ∧ x = z) :=
        ⟨fun h ↦ ⟨h.1.symm, h.1.trans h.2⟩, fun h ↦ ⟨h.1.symm, h.1.trans h.2⟩⟩
      rw [star_partialCorr_swap12 hq0 hq2 hy hx hz, heq])
    (fun x y z hx hy hz ↦ by
      have heq : (x = y ∧ y = z) ↔ (x = z ∧ z = y) :=
        ⟨fun h ↦ ⟨h.1.trans h.2, h.2.symm⟩, fun h ↦ ⟨h.1.trans h.2, h.2.symm⟩⟩
      rw [star_partialCorr_swap23 hq0 hq2 hx hz hy, heq])
    (fun x y z hx hy hz ↦ by
      have heq : (x = y ∧ y = z) ↔ (z = y ∧ y = x) :=
        ⟨fun h ↦ ⟨h.2.symm, h.1.symm⟩, fun h ↦ ⟨h.2.symm, h.1.symm⟩⟩
      rw [star_partialCorr_swap13 hq0 hq2 hz hy hx, heq])
    (fun t x y z ht hx hy hz ↦ by
      have heq : (t * x = t * y ∧ t * y = t * z) ↔ (x = y ∧ y = z) :=
        ⟨fun h ↦ ⟨mul_left_cancel₀ ht.ne' h.1, mul_left_cancel₀ ht.ne' h.2⟩,
          fun h ↦ ⟨congrArg (t * ·) h.1, congrArg (t * ·) h.2⟩⟩
      rw [star_partialCorr_smul hq0 hq2 ht hx hy hz, heq])
    (fun p o hp hpo ho ↦
      ⟨fun heq ↦ by
        obtain ⟨hp1, ho1⟩ := (star_norm_bounds_and_eq hq1 hq3 hp hpo ho).2 heq
        exact ⟨hp1.symm, hp1.trans ho1.symm⟩,
       fun ⟨h1p, hpo'⟩ ↦ by
         have hp1 : p = 1 := h1p.symm
         have ho1 : o = 1 := hpo'.symm.trans hp1
         subst hp1 ho1
         exact star_eq_neg_kappaQ_of_eq hq1 hq3 zero_lt_one⟩)
    ha hb hc

theorem partialCorr_comp {X Y : Type*} (d : X → X → ℝ) (f : Y → X) (q : ℝ) (A B P O : Y) :
    partialCorr (fun x y ↦ d (f x) (f y)) q A B P O =
      partialCorr d q (f A) (f B) (f P) (f O) := by
  simp only [partialCorr_def, schurEntry_def, schoenbergEntry_def]

theorem partialCorr_smul {X : Type*} (d : X → X → ℝ) (hnn : ∀ x y, 0 ≤ d x y)
    {s : ℝ} (hs : 0 < s) (q : ℝ) (A B P O : X) :
    partialCorr (fun x y ↦ s * d x y) q A B P O = partialCorr d q A B P O := by
  have hsch : ∀ P' x y, schoenbergEntry (fun u v ↦ s * d u v) q P' x y =
      s ^ q * schoenbergEntry d q P' x y := fun P' x y ↦ by
    simp only [schoenbergEntry_def]
    rw [Real.mul_rpow hs.le (hnn P' x), Real.mul_rpow hs.le (hnn P' y),
      Real.mul_rpow hs.le (hnn x y)]
    ring
  have hsq : 0 < s ^ q := Real.rpow_pos_of_pos hs q
  have hschur : ∀ x y, schurEntry (fun u v ↦ s * d u v) q P O x y =
      s ^ q * schurEntry d q P O x y := fun x y ↦ by
    simp only [schurEntry_def, hsch]
    by_cases hO : schoenbergEntry d q P O O = 0
    · simp [hO]
    · field_simp [hsq.ne', hO]
  rw [partialCorr_def, partialCorr_def, hschur A B, hschur A A, hschur B B]
  have hmul : s ^ q * schurEntry d q P O A A * (s ^ q * schurEntry d q P O B B) =
      (s ^ q) ^ 2 * (schurEntry d q P O A A * schurEntry d q P O B B) := by ring
  rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsq.le,
    mul_div_mul_left _ _ hsq.ne']

theorem crossingFace_eq_starInvDist {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (i j : Fin 4) :
    crossingFaceDist α θ i j = starInvDist 1 ((1 - α) / α) ((1 - θ) / θ) i j := by
  have hinv : Metric.ptolemyInversionDist (crossingFaceDist α θ) 0 =
      starDist 1 ((1 - α) / α) ((1 - θ) / θ) :=
    funext fun u ↦ funext fun v ↦ crossingFace_inversion hα0.ne' hθ0.ne' u v
  have hinvol := Metric.ptolemyInversionDist_involutive (p := (0 : Fin 4))
    (crossingFaceDist_self α θ)
    (fun x hx ↦ (crossingFaceDist_pos hα0 hα1 hθ0 hθ1 hx).ne') i j
  rw [starInvDist_def, ← hinv, hinvol]

theorem double_geodesic_inverted_branches_eq_iff {X : Type*} [MetricSpace X] {A B P O : X}
    (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O) (hBP : B ≠ P) (hBO : B ≠ O) :
    (Metric.ptolemyInversionDist dist A B A = Metric.ptolemyInversionDist dist A B P ∧
      Metric.ptolemyInversionDist dist A B P = Metric.ptolemyInversionDist dist A B O) ↔
      dist A P = dist P B ∧ dist A O = dist O B := by
  have hdAB : 0 < dist A B := dist_pos.mpr hAB
  have hdAP : 0 < dist A P := dist_pos.mpr hAP
  have hdAO : 0 < dist A O := dist_pos.mpr hAO
  rw [Metric.ptolemyInversionDist_base_right dist hAB.symm,
    Metric.ptolemyInversionDist_of_ne dist hBP hAB.symm hAP.symm,
    Metric.ptolemyInversionDist_of_ne dist hBO hAB.symm hAO.symm,
    dist_comm B A, dist_comm B P, dist_comm B O, dist_comm P A, dist_comm O A]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : dist A P = dist P B := by
      have hm := congrArg (· * (dist A P * dist A B)) h1
      field_simp [hdAB.ne', hdAP.ne'] at hm
      linarith
    have h2' : dist A O = dist O B := by
      have hm := congrArg (· * (dist A O * dist A B)) (h1.trans h2)
      field_simp [hdAB.ne', hdAO.ne'] at hm
      linarith
    exact ⟨h1', h2'⟩
  · rintro ⟨h1, h2⟩
    constructor <;> field_simp [hdAB.ne', hdAP.ne', hdAO.ne'] <;> nlinarith

/-- Crossing double-geodesic correlation theorem (`thm:double-geodesic`). -/
theorem double_geodesic_partialCorr {X : Type*} [MetricSpace X] {A B P O : X}
    (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O) (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B)
    (hgeoO : dist A B = dist A O + dist O B)
    (hptol : dist A B * dist P O = dist A P * dist B O + dist A O * dist P B)
    {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    (-kappaQ q ≤ partialCorr dist q A B P O ∧ partialCorr dist q A B P O < 0) ∧
      (partialCorr dist q A B P O = -kappaQ q ↔
        dist A P = dist P B ∧ dist A O = dist O B) := by
  obtain ⟨hα0, hα1, hθ0, hθ1, hdist⟩ :=
    crossingFace_converse hAB hAP hAO hBP hBO hPO hgeoP hgeoO hptol
  let α : ℝ := dist A P / dist A B
  let θ : ℝ := dist A O / dist A B
  let p : ℝ := (1 - α) / α
  let o : ℝ := (1 - θ) / θ
  have hp0 : 0 < p := div_pos (sub_pos.mpr hα1) hα0
  have ho0 : 0 < o := div_pos (sub_pos.mpr hθ1) hθ0
  let f : Fin 4 → X := fun i ↦ match i with | 0 => A | 1 => B | 2 => P | 3 => O
  have hdist' : ∀ i j : Fin 4, dist (f i) (f j) = dist A B * starInvDist 1 p o i j := by
    intro i j
    rw [hdist i j, crossingFace_eq_starInvDist hα0 hα1 hθ0 hθ1 i j]
  have hdAB : 0 < dist A B := dist_pos.mpr hAB
  have hnn : ∀ i j : Fin 4, 0 ≤ starInvDist 1 p o i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · have h0 : 0 ≤ dist (f i) (f j) := dist_nonneg
      rw [hdist' i j] at h0
      exact nonneg_of_mul_nonneg_right h0 hdAB
  have hcorr : partialCorr dist q A B P O = partialCorr (starInvDist 1 p o) q 0 1 2 3 := by
    have hcomp := partialCorr_comp dist f q 0 1 2 3
    dsimp only [f] at hcomp
    rw [← hcomp]
    have hfun : (fun i j : Fin 4 ↦ dist (f i) (f j)) =
        (fun i j : Fin 4 ↦ dist A B * starInvDist 1 p o i j) :=
      funext fun i ↦ funext fun j ↦ hdist' i j
    rw [hfun]
    exact partialCorr_smul (starInvDist 1 p o) hnn hdAB q 0 1 2 3
  rw [hcorr]
  refine ⟨star_partialCorr_bounds hq1 hq3 zero_lt_one hp0 ho0, ?_⟩
  rw [star_partialCorr_eq_neg_kappaQ_iff hq1 hq3 zero_lt_one hp0 ho0]
  have hp_eq : p = 1 ↔ dist A P = dist P B := by
    simp only [p, α]
    have h1 : (1 - dist A P / dist A B) / (dist A P / dist A B) =
        dist P B / dist A P := by
      have hdAP : dist A P ≠ 0 := (dist_pos.mpr hAP).ne'
      field_simp [hdAB.ne', hdAP]; linarith
    rw [h1, div_eq_one_iff_eq (dist_pos.mpr hAP).ne', eq_comm]
  have ho_eq : o = 1 ↔ dist A O = dist O B := by
    simp only [o, θ]
    have h1 : (1 - dist A O / dist A B) / (dist A O / dist A B) =
        dist O B / dist A O := by
      have hdAO : dist A O ≠ 0 := (dist_pos.mpr hAO).ne'
      field_simp [hdAB.ne', hdAO]; linarith
    rw [h1, div_eq_one_iff_eq (dist_pos.mpr hAO).ne', eq_comm]
  constructor
  · rintro ⟨h1p, hpo'⟩
    exact ⟨hp_eq.mp h1p.symm, ho_eq.mp (hpo'.symm.trans h1p.symm)⟩
  · rintro ⟨hP, hO⟩
    have hp1 := hp_eq.mpr hP
    have ho1 := ho_eq.mpr hO
    exact ⟨hp1.symm, hp1.trans ho1.symm⟩

/-- Crossing boundary at `q = q_*` (`cor:qstar-boundary`). -/
theorem crossing_qstar_boundary {X : Type*} [MetricSpace X] {A B P O : X}
    (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O) (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B)
    (hgeoO : dist A B = dist A O + dist O B)
    (hptol : dist A B * dist P O = dist A P * dist B O + dist A O * dist P B) :
    (-(1 / 2 : ℝ) ≤ partialCorr dist qstar A B P O ∧ partialCorr dist qstar A B P O < 0) ∧
      (partialCorr dist qstar A B P O = -(1 / 2 : ℝ) ↔
        dist A P = dist P B ∧ dist A O = dist O B) := by
  have h := double_geodesic_partialCorr hAB hAP hAO hBP hBO hPO hgeoP hgeoO hptol
    one_lt_qstar.le qstar_lt_log2_three.le
  rwa [kappaQ_qstar] at h

/-- The balanced crossing face `(1/2, 1/2)` achieves `-1/2` at `q = q_*`. -/
theorem crossingFace_qstar_half :
    partialCorr (crossingFaceDist (1 / 2) (1 / 2)) qstar 0 1 2 3 = -(1 / 2 : ℝ) := by
  let inst : MetricSpace (Fin 4) :=
    crossingFaceMetricSpace (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := @crossing_qstar_boundary (Fin 4) inst 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [inst]) (by simp [inst]) (by simp [inst]; norm_num)
  exact h.2.mpr ⟨by simp [inst]; norm_num, by simp [inst]; norm_num⟩

/-- The balanced complete split metric `CS(2, 3)` realizes the `-1/2` crossing double-geodesic
equality configuration at `q = q_*` (`cor:qstar-boundary`). -/
theorem completeSplit_two_three_crossing_qstar :
    let A : Metric.CompleteSplit 2 3 := ⟨Sum.inr 0⟩
    let B : Metric.CompleteSplit 2 3 := ⟨Sum.inr 1⟩
    let P : Metric.CompleteSplit 2 3 := ⟨Sum.inl 0⟩
    let O : Metric.CompleteSplit 2 3 := ⟨Sum.inl 1⟩
    A ≠ B ∧ A ≠ P ∧ A ≠ O ∧ B ≠ P ∧ B ≠ O ∧ P ≠ O ∧
      dist A B = dist A P + dist P B ∧
      dist A B = dist A O + dist O B ∧
      dist A B * dist P O = dist A P * dist B O + dist A O * dist P B ∧
      partialCorr dist qstar A B P O = -(1 / 2 : ℝ) := by
  intro A B P O
  have hAB : A ≠ B := ne_of_apply_ne Metric.CompleteSplit.toSum (by decide)
  have hAP : A ≠ P := ne_of_apply_ne Metric.CompleteSplit.toSum (by decide)
  have hAO : A ≠ O := ne_of_apply_ne Metric.CompleteSplit.toSum (by decide)
  have hBP : B ≠ P := ne_of_apply_ne Metric.CompleteSplit.toSum (by decide)
  have hBO : B ≠ O := ne_of_apply_ne Metric.CompleteSplit.toSum (by decide)
  have hPO : P ≠ O := ne_of_apply_ne Metric.CompleteSplit.toSum (by decide)
  have hdAB : dist A B = 2 := by simp [A, B]
  have hdAP : dist A P = 1 := by simp [A, P]
  have hdPB : dist P B = 1 := by simp [P, B]
  have hdAO : dist A O = 1 := by simp [A, O]
  have hdOB : dist O B = 1 := by simp [O, B]
  have hdBO : dist B O = 1 := by simp [B, O]
  have hdPO : dist P O = 1 := by simp [P, O]
  have hgeoP : dist A B = dist A P + dist P B := by linarith
  have hgeoO : dist A B = dist A O + dist O B := by linarith
  have hptol : dist A B * dist P O = dist A P * dist B O + dist A O * dist P B := by
    rw [hdAB, hdPO, hdAP, hdBO, hdAO, hdPB]; norm_num
  refine ⟨hAB, hAP, hAO, hBP, hBO, hPO, hgeoP, hgeoO, hptol, ?_⟩
  exact (crossing_qstar_boundary hAB hAP hAO hBP hBO hPO hgeoP hgeoO hptol).2.mpr
    ⟨by linarith, by linarith⟩

end Papers.arxiv_2608_20606
