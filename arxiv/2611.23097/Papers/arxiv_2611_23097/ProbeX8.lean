module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domonkos Czifra, Ákos Dúcz, Péter Madarasi,
   Dániel Varga, Pál Zsámboki, "New bounds on simplex-avoiding sets in two dimensions",
   arXiv:2611.23097, https://arxiv.org/abs/2611.23097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_23097.EuclideanProbes
public import Papers.arxiv_2611_23097.GramCongruence

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Unit Equilateral Triangles, Parity-Strip Lower Bound, and 8-Point Probe $X_8$

Formalization of Section 6 (`\label{sec:plane}`, lines 949–1039 of
`main.tex`, `arXiv:2611.23097v1`):
1. The planar unit equilateral triangle family $\mathcal{P}_\Delta$
   (`EuclideanGeometry.unitTriangle₀`, `EuclideanGeometry.unitTriangleFamily`) and its
   independence density $m_\Delta(\mathbb{R}^2)$ (`EuclideanGeometry.planarTriangleIndepDensity`).
2. The parity-strip coloring (`EuclideanGeometry.parityStripSet`) giving the lower bound
   $1/2 \le m_\Delta(\mathbb{R}^2)$ of Erdős et al.
3. The 8-point Moser-variant probe $X_8$ / $M'$ (`EuclideanGeometry.pts8Moser`,
   `EuclideanGeometry.pts8`, `EuclideanGeometry.X8`, `EuclideanGeometry.tris8`), certifying that
   every triangle-free subset of $X_8$ has size at most $5$ and establishing Theorem
   `\label{thm_moser_like}`: $m_\Delta(\mathbb{R}^2) \le 5/8$.

## Main declarations

- **Unit equilateral triangle family $\mathcal{P}_\Delta$**: `EuclideanGeometry.unitTriangle₀`,
  `EuclideanGeometry.card_unitTriangle₀`, `EuclideanGeometry.unitTriangleFamily`,
  `EuclideanGeometry.mem_unitTriangleFamily_iff_dist_eq_one`,
  `EuclideanGeometry.isGroupInvariantFamily_unitTriangleFamily`,
  `EuclideanGeometry.bddAbove_diam_unitTriangleFamily`,
  `EuclideanGeometry.planarTriangleIndepDensity`.
- **Parity-strip lower bound**: `EuclideanGeometry.parityStripSet`,
  `EuclideanGeometry.measurableSet_parityStripSet`,
  `EuclideanGeometry.unit_triangle_y_diff_sq_identity`,
  `EuclideanGeometry.isFamilyIndependent_parityStripSet`,
  `EuclideanGeometry.one_half_le_upperBanachDensity_parityStripSet`,
  `EuclideanGeometry.one_half_le_planarTriangleIndepDensity`.
- **8-point Moser-variant probe $X_8$ and $5/8$ bound**: `EuclideanGeometry.pts8Moser`,
  `EuclideanGeometry.pts8`, `EuclideanGeometry.X8`, `EuclideanGeometry.tris8`,
  `EuclideanGeometry.avoidsListConfigs_tris8_card_le_five`, `EuclideanGeometry.thm_moser_like`.

## Source correspondence

- Section 6 (`\label{sec:plane}`):
  - Parity-strip coloring & lower bound $m_\Delta(\mathbb{R}^2) \ge 1/2$:
    `EuclideanGeometry.parityStripSet`, `EuclideanGeometry.isFamilyIndependent_parityStripSet`,
    `EuclideanGeometry.one_half_le_upperBanachDensity_parityStripSet`,
    `EuclideanGeometry.one_half_le_planarTriangleIndepDensity`.
  - Unit equilateral triangle family $\mathcal{P}_\Delta$ & $m_\Delta(\mathbb{R}^2)$:
    `EuclideanGeometry.unitTriangle₀`, `EuclideanGeometry.unitTriangleFamily`,
    `EuclideanGeometry.planarTriangleIndepDensity`.
  - Eight-point Moser-variant probe $X_8$ / $M'$ & Theorem `\label{thm_moser_like}`:
    `EuclideanGeometry.pts8Moser`, `EuclideanGeometry.X8`, `EuclideanGeometry.tris8`,
    `EuclideanGeometry.avoidsListConfigs_tris8_card_le_five`, `EuclideanGeometry.thm_moser_like`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped InnerProductSpace

namespace Papers.arxiv_2611_23097

namespace EuclideanGeometry

/-! ### 1. Unit Equilateral Triangle Family $\mathcal{P}_\Delta$ -/

section UnitTriangleFamily

/-- Reference unit equilateral triangle $\Delta$ in $\mathbb{R}^2$ with vertices
$0$, $1$, and $\omega = (1 + i\sqrt{3})/2$. -/
noncomputable def unitTriangle₀ : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {(moserCoord 0 0 0 0).toPlane, (moserCoord 1 0 0 0).toPlane, (moserCoord 0 1 0 0).toPlane}

/-- Definitional characterization of `unitTriangle₀`. -/
theorem unitTriangle₀_def :
    unitTriangle₀ =
      {(moserCoord 0 0 0 0).toPlane, (moserCoord 1 0 0 0).toPlane,
        (moserCoord 0 1 0 0).toPlane} := rfl

private lemma unitTriangle₀_dist_01 :
    dist (moserCoord 0 0 0 0).toPlane (moserCoord 1 0 0 0).toPlane = 1 :=
  moserPoint_dist_eq_one_of_distSqNum (by decide)

private lemma unitTriangle₀_dist_02 :
    dist (moserCoord 0 0 0 0).toPlane (moserCoord 0 1 0 0).toPlane = 1 :=
  moserPoint_dist_eq_one_of_distSqNum (by decide)

private lemma unitTriangle₀_dist_12 :
    dist (moserCoord 1 0 0 0).toPlane (moserCoord 0 1 0 0).toPlane = 1 :=
  moserPoint_dist_eq_one_of_distSqNum (by decide)

private lemma ne_of_dist_eq_one {α : Type*} [MetricSpace α] {x y : α} (h : dist x y = 1) :
    x ≠ y := by
  rintro rfl
  rw [dist_self] at h
  norm_num at h

/-- `unitTriangle₀` has cardinality `3`. -/
theorem card_unitTriangle₀ : unitTriangle₀.card = 3 := by
  have h01 : (moserCoord 0 0 0 0).toPlane ≠ (moserCoord 1 0 0 0).toPlane :=
    ne_of_dist_eq_one unitTriangle₀_dist_01
  have h02 : (moserCoord 0 0 0 0).toPlane ≠ (moserCoord 0 1 0 0).toPlane :=
    ne_of_dist_eq_one unitTriangle₀_dist_02
  have h12 : (moserCoord 1 0 0 0).toPlane ≠ (moserCoord 0 1 0 0).toPlane :=
    ne_of_dist_eq_one unitTriangle₀_dist_12
  rw [unitTriangle₀_def, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

/-- Distinct vertices of `unitTriangle₀` have Euclidean distance `1`. -/
theorem dist_eq_one_of_mem_unitTriangle₀ {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitTriangle₀) (hy : y ∈ unitTriangle₀) (hxy : x ≠ y) :
    dist x y = 1 := by
  rw [unitTriangle₀_def] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact unitTriangle₀_dist_01
  · exact unitTriangle₀_dist_02
  · rw [dist_comm]; exact unitTriangle₀_dist_01
  · exact absurd rfl hxy
  · exact unitTriangle₀_dist_12
  · rw [dist_comm]; exact unitTriangle₀_dist_02
  · rw [dist_comm]; exact unitTriangle₀_dist_12
  · exact absurd rfl hxy

/-- Family $\mathcal{P}_\Delta$ of all congruent copies of the unit equilateral triangle
$\Delta$ in $\mathbb{R}^2$ under $E(2) = O(2) \ltimes \mathbb{R}^2$. -/
def unitTriangleFamily : Set (Finset (EuclideanSpace ℝ (Fin 2))) :=
  {P | ∃ g : EuclideanMotion 2,
    (P : Set (EuclideanSpace ℝ (Fin 2))) =
      (g • ·) '' (unitTriangle₀ : Set (EuclideanSpace ℝ (Fin 2)))}

/-- Definitional characterization of `unitTriangleFamily`. -/
theorem unitTriangleFamily_def :
    unitTriangleFamily =
      {P : Finset (EuclideanSpace ℝ (Fin 2)) | ∃ g : EuclideanMotion 2,
        (P : Set (EuclideanSpace ℝ (Fin 2))) =
          (g • ·) '' (unitTriangle₀ : Set (EuclideanSpace ℝ (Fin 2)))} := rfl

/-- Membership in `unitTriangleFamily` is equivalent to being a 3-point configuration with all
pairwise distinct distances equal to `1`. -/
theorem mem_unitTriangleFamily_iff_dist_eq_one (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    P ∈ unitTriangleFamily ↔ P.card = 3 ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y = 1 := by
  constructor
  · rintro ⟨g, hg⟩
    have hg_inj : Function.Injective (g • · : EuclideanSpace ℝ (Fin 2) → _) :=
      (EuclideanMotion.isometry_smul g).injective
    have hP_img : P = unitTriangle₀.image (g • ·) := by
      rw [← Finset.coe_inj, Finset.coe_image, hg]
    constructor
    · rw [hP_img, Finset.card_image_of_injective _ hg_inj, card_unitTriangle₀]
    · intro x hx y hy hxy
      rw [← Finset.mem_coe, hg] at hx hy
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      have hne : x₀ ≠ y₀ := fun h ↦ hxy (by rw [h])
      rw [EuclideanMotion.dist_smul_eq]
      exact dist_eq_one_of_mem_unitTriangle₀ hx₀ hy₀ hne
  · rintro ⟨hcard, hdist⟩
    rw [Finset.card_eq_three] at hcard
    obtain ⟨p₀, p₁, p₂, h01, h02, h12, rfl⟩ := hcard
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![(moserCoord 0 0 0 0).toPlane, (moserCoord 1 0 0 0).toPlane, (moserCoord 0 1 0 0).toPlane]
    let b : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁, p₂]
    have ha_mem : ∀ i : Fin 3, a i ∈ unitTriangle₀ := by
      intro i
      fin_cases i <;> simp [a, unitTriangle₀_def]
    have hb_mem : ∀ i : Fin 3, b i ∈ ({p₀, p₁, p₂} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      intro i
      fin_cases i <;> simp [b]
    have ha_inj : Function.Injective a := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact absurd hij (ne_of_dist_eq_one unitTriangle₀_dist_01)
        | exact absurd hij (ne_of_dist_eq_one unitTriangle₀_dist_02)
        | exact absurd hij (ne_of_dist_eq_one unitTriangle₀_dist_12)
        | exact absurd hij.symm (ne_of_dist_eq_one unitTriangle₀_dist_01)
        | exact absurd hij.symm (ne_of_dist_eq_one unitTriangle₀_dist_02)
        | exact absurd hij.symm (ne_of_dist_eq_one unitTriangle₀_dist_12)
    have hb_inj : Function.Injective b := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact absurd hij h01
        | exact absurd hij h02
        | exact absurd hij h12
        | exact absurd hij.symm h01
        | exact absurd hij.symm h02
        | exact absurd hij.symm h12
    have hab : ∀ i j : Fin 3, dist (a i) (a j) ^ 2 = dist (b i) (b j) ^ 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · have hda : dist (a i) (a j) = 1 :=
          dist_eq_one_of_mem_unitTriangle₀ (ha_mem i) (ha_mem j) fun h ↦ hij (ha_inj h)
        have hdb : dist (b i) (b j) = 1 :=
          hdist (b i) (hb_mem i) (b j) (hb_mem j) fun h ↦ hij (hb_inj h)
        rw [hda, hdb]
    obtain ⟨R, v, hRv⟩ := exists_euclidean_congruence_of_dist_sq_eq a b hab
    refine ⟨⟨R, v⟩, ?_⟩
    ext x
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨a 0, ha_mem 0, hRv 0⟩
      · exact ⟨a 1, ha_mem 1, hRv 1⟩
      · exact ⟨a 2, ha_mem 2, hRv 2⟩
    · rintro ⟨y, hy, rfl⟩
      rw [unitTriangle₀_def] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · left; exact hRv 0
      · right; left; exact hRv 1
      · right; right; exact hRv 2

/-- `unitTriangleFamily` is invariant under the Euclidean rigid motion group `EuclideanMotion 2`. -/
theorem isGroupInvariantFamily_unitTriangleFamily :
    MeasureTheory.IsGroupInvariantFamily (EuclideanMotion 2) unitTriangleFamily := by
  rw [MeasureTheory.isGroupInvariantFamily_iff_image]
  intro g P hP
  obtain ⟨h, hP_eq⟩ := hP
  refine ⟨g * h, ?_⟩
  rw [Finset.coe_image, hP_eq, ← Set.image_comp]
  congr 1
  ext x
  simp [mul_smul]

/-- Every member of `unitTriangleFamily` has diameter at most `1`. -/
theorem diam_le_one_of_mem_unitTriangleFamily {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P ∈ unitTriangleFamily) :
    Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) ≤ 1 := by
  rw [mem_unitTriangleFamily_iff_dist_eq_one] at hP
  refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (hP.2 x hx y hy hxy).le

/-- The set of diameters of members of `unitTriangleFamily` is bounded above (by `1`). -/
theorem bddAbove_diam_unitTriangleFamily :
    BddAbove {Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) | P ∈ unitTriangleFamily} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact diam_le_one_of_mem_unitTriangleFamily hP

/-- Planar unit equilateral triangle independence density
$m_\Delta(\mathbb{R}^2) = m_{\mathcal{P}_\Delta}(\mathbb{R}^2)$. -/
noncomputable def planarTriangleIndepDensity : ℝ :=
  MeasureTheory.euclideanIndepDensity unitTriangleFamily

/-- Definitional formula for `planarTriangleIndepDensity`. -/
theorem planarTriangleIndepDensity_def :
    planarTriangleIndepDensity = MeasureTheory.euclideanIndepDensity unitTriangleFamily := rfl

end UnitTriangleFamily

/-! ### 2. Parity-Strip Lower Bound ($m_\Delta(\mathbb{R}^2) \ge 1/2$) -/

section ParityStrip

/-- Erdős et al. parity-strip set
$\{(x, y) \in \mathbb{R}^2 : \lfloor 2y / \sqrt{3} \rfloor \text{ is even}\}$. -/
noncomputable def parityStripSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | Even ⌊2 * x.ofLp 1 / Real.sqrt 3⌋}

/-- Definitional characterization of `parityStripSet`. -/
theorem parityStripSet_def :
    parityStripSet = {x : EuclideanSpace ℝ (Fin 2) | Even ⌊2 * x.ofLp 1 / Real.sqrt 3⌋} := rfl

/-- Membership characterization for `parityStripSet`. -/
@[simp, grind =]
theorem mem_parityStripSet (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ parityStripSet ↔ Even ⌊2 * x.ofLp 1 / Real.sqrt 3⌋ := Iff.rfl

/-- `parityStripSet` is Borel measurable. -/
theorem measurableSet_parityStripSet : MeasurableSet parityStripSet := by
  let f : EuclideanSpace ℝ (Fin 2) → ℤ := fun x ↦ ⌊2 * x.ofLp 1 / Real.sqrt 3⌋
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x.ofLp 1 / Real.sqrt 3) :=
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).div_const _
  have hf : Measurable f := Int.measurable_floor.comp hcont.measurable
  change MeasurableSet (f ⁻¹' {k : ℤ | Even k})
  exact (MeasurableSet.of_discrete).preimage hf

/-- Algebraic identity for vertical differences of a unit equilateral triangle in $\mathbb{R}^2$:
if `dist p₁ p₂ = 1`, `dist p₁ p₃ = 1`, and `dist p₂ p₃ = 1`, then `a ^ 2 - a * b + b ^ 2 = 3 / 4`
for `a = p₂.ofLp 1 - p₁.ofLp 1` and `b = p₃.ofLp 1 - p₁.ofLp 1`. -/
theorem unit_triangle_y_diff_sq_identity {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (h12 : dist p₁ p₂ = 1) (h13 : dist p₁ p₃ = 1) (h23 : dist p₂ p₃ = 1) :
    let a := p₂.ofLp 1 - p₁.ofLp 1
    let b := p₃.ofLp 1 - p₁.ofLp 1
    a ^ 2 - a * b + b ^ 2 = 3 / 4 := by
  dsimp only
  set x₁ := p₂.ofLp 0 - p₁.ofLp 0
  set a := p₂.ofLp 1 - p₁.ofLp 1
  set x₂ := p₃.ofLp 0 - p₁.ofLp 0
  set b := p₃.ofLp 1 - p₁.ofLp 1
  have hd12 : x₁ ^ 2 + a ^ 2 = 1 := by
    have hsq : dist p₁ p₂ ^ 2 = 1 := by rw [h12, one_pow]
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Real.dist_eq, sq_abs] at hsq
    linarith
  have hd13 : x₂ ^ 2 + b ^ 2 = 1 := by
    have hsq : dist p₁ p₃ ^ 2 = 1 := by rw [h13, one_pow]
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Real.dist_eq, sq_abs] at hsq
    linarith
  have hd23 : (x₁ - x₂) ^ 2 + (a - b) ^ 2 = 1 := by
    have hsq : dist p₂ p₃ ^ 2 = 1 := by rw [h23, one_pow]
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Real.dist_eq, sq_abs] at hsq
    have hx : p₂.ofLp 0 - p₃.ofLp 0 = x₁ - x₂ := by simp [x₁, x₂]
    have hy : p₂.ofLp 1 - p₃.ofLp 1 = a - b := by simp [a, b]
    linarith
  have hprod : x₁ * x₂ = 1 / 2 - a * b := by linarith
  have hsq : (1 / 2 - a * b) ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) := by
    calc (1 / 2 - a * b) ^ 2
        = (x₁ * x₂) ^ 2 := by rw [← hprod]
      _ = x₁ ^ 2 * x₂ ^ 2 := by ring
      _ = (1 - a ^ 2) * (1 - b ^ 2) := by rw [show x₁ ^ 2 = 1 - a ^ 2 by linarith,
          show x₂ ^ 2 = 1 - b ^ 2 by linarith]
  linarith

private lemma no_even_floor_ordered {y₁ y₂ y₃ : ℝ} (hy12 : y₁ ≤ y₂) (hy23 : y₂ ≤ y₃)
    (he1 : Even ⌊y₁⌋) (he2 : Even ⌊y₂⌋) (he3 : Even ⌊y₃⌋) :
    (y₁ - y₂) ^ 2 + (y₂ - y₃) ^ 2 + (y₃ - y₁) ^ 2 ≠ 2 := by
  intro hsum
  have hk12 : ⌊y₁⌋ ≤ ⌊y₂⌋ := Int.floor_mono hy12
  have hk23 : ⌊y₂⌋ ≤ ⌊y₃⌋ := Int.floor_mono hy23
  have hy1_lt : y₁ < (⌊y₁⌋ : ℝ) + 1 := Int.lt_floor_add_one y₁
  have hy2_ge : (⌊y₂⌋ : ℝ) ≤ y₂ := Int.floor_le y₂
  have hy2_lt : y₂ < (⌊y₂⌋ : ℝ) + 1 := Int.lt_floor_add_one y₂
  have hy3_ge : (⌊y₃⌋ : ℝ) ≤ y₃ := Int.floor_le y₃
  have hy1_ge : (⌊y₁⌋ : ℝ) ≤ y₁ := Int.floor_le y₁
  have hy3_lt : y₃ < (⌊y₃⌋ : ℝ) + 1 := Int.lt_floor_add_one y₃
  by_cases h12_lt : ⌊y₁⌋ < ⌊y₂⌋
  · have hstep : ⌊y₁⌋ + 2 ≤ ⌊y₂⌋ := by
      rcases he1 with ⟨a, ha⟩
      rcases he2 with ⟨b, hb⟩
      omega
    have hstep_real : (⌊y₁⌋ : ℝ) + 2 ≤ (⌊y₂⌋ : ℝ) := by exact_mod_cast hstep
    have hd1 : 1 < y₂ - y₁ := by linarith
    have hd2 : 0 ≤ y₃ - y₂ := sub_nonneg.mpr hy23
    have hpoly : (y₁ - y₂) ^ 2 + (y₂ - y₃) ^ 2 + (y₃ - y₁) ^ 2 =
        2 * ((y₂ - y₁) ^ 2 + (y₂ - y₁) * (y₃ - y₂) + (y₃ - y₂) ^ 2) := by ring
    nlinarith
  · by_cases h23_lt : ⌊y₂⌋ < ⌊y₃⌋
    · have hstep : ⌊y₂⌋ + 2 ≤ ⌊y₃⌋ := by
        rcases he2 with ⟨a, ha⟩
        rcases he3 with ⟨b, hb⟩
        omega
      have hstep_real : (⌊y₂⌋ : ℝ) + 2 ≤ (⌊y₃⌋ : ℝ) := by exact_mod_cast hstep
      have hd2 : 1 < y₃ - y₂ := by linarith
      have hd1 : 0 ≤ y₂ - y₁ := sub_nonneg.mpr hy12
      have hpoly : (y₁ - y₂) ^ 2 + (y₂ - y₃) ^ 2 + (y₃ - y₁) ^ 2 =
          2 * ((y₂ - y₁) ^ 2 + (y₂ - y₁) * (y₃ - y₂) + (y₃ - y₂) ^ 2) := by ring
      nlinarith
    · have hk13 : ⌊y₁⌋ = ⌊y₃⌋ := by omega
      have hk13_real : (⌊y₁⌋ : ℝ) = (⌊y₃⌋ : ℝ) := by exact_mod_cast hk13
      have hd_lt : y₃ - y₁ < 1 := by linarith
      have hd1 : 0 ≤ y₂ - y₁ := sub_nonneg.mpr hy12
      have hd2 : 0 ≤ y₃ - y₂ := sub_nonneg.mpr hy23
      have hpoly : (y₁ - y₂) ^ 2 + (y₂ - y₃) ^ 2 + (y₃ - y₁) ^ 2 =
          2 * ((y₂ - y₁) ^ 2 + (y₂ - y₁) * (y₃ - y₂) + (y₃ - y₂) ^ 2) := by ring
      nlinarith

private lemma no_even_floor_triple {y₁ y₂ y₃ : ℝ}
    (he1 : Even ⌊y₁⌋) (he2 : Even ⌊y₂⌋) (he3 : Even ⌊y₃⌋) :
    (y₁ - y₂) ^ 2 + (y₂ - y₃) ^ 2 + (y₃ - y₁) ^ 2 ≠ 2 := by
  rcases le_total y₁ y₂ with h12 | h21 <;>
    rcases le_total y₂ y₃ with h23 | h32 <;>
    rcases le_total y₁ y₃ with h13 | h31
  · exact no_even_floor_ordered h12 h23 he1 he2 he3
  · exact no_even_floor_ordered h12 h23 he1 he2 he3
  · have h := no_even_floor_ordered h13 h32 he1 he3 he2
    intro heq; apply h; linarith
  · have h := no_even_floor_ordered h31 h12 he3 he1 he2
    intro heq; apply h; linarith
  · have h := no_even_floor_ordered h21 h13 he2 he1 he3
    intro heq; apply h; linarith
  · have h := no_even_floor_ordered h23 h31 he2 he3 he1
    intro heq; apply h; linarith
  · have h := no_even_floor_ordered h32 h21 he3 he2 he1
    intro heq; apply h; linarith
  · have h := no_even_floor_ordered h32 h21 he3 he2 he1
    intro heq; apply h; linarith

/-- `parityStripSet` contains no unit equilateral triangle in $\mathbb{R}^2$. -/
theorem isFamilyIndependent_parityStripSet :
    MeasureTheory.IsFamilyIndependent unitTriangleFamily parityStripSet := by
  intro P hP hsub
  rw [mem_unitTriangleFamily_iff_dist_eq_one] at hP
  obtain ⟨hcard, hdist⟩ := hP
  rw [Finset.card_eq_three] at hcard
  obtain ⟨p₁, p₂, p₃, h12_ne, h13_ne, h23_ne, rfl⟩ := hcard
  have hp₁ : p₁ ∈ parityStripSet := hsub (by simp)
  have hp₂ : p₂ ∈ parityStripSet := hsub (by simp)
  have hp₃ : p₃ ∈ parityStripSet := hsub (by simp)
  have hd12 : dist p₁ p₂ = 1 := hdist p₁ (by simp) p₂ (by simp) h12_ne
  have hd13 : dist p₁ p₃ = 1 := hdist p₁ (by simp) p₃ (by simp) h13_ne
  have hd23 : dist p₂ p₃ = 1 := hdist p₂ (by simp) p₃ (by simp) h23_ne
  have hid := unit_triangle_y_diff_sq_identity hd12 hd13 hd23
  dsimp only at hid
  set y₁ := 2 * p₁.ofLp 1 / Real.sqrt 3
  set y₂ := 2 * p₂.ofLp 1 / Real.sqrt 3
  set y₃ := 2 * p₃.ofLp 1 / Real.sqrt 3
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_sum_eq : (y₁ - y₂) ^ 2 + (y₂ - y₃) ^ 2 + (y₃ - y₁) ^ 2 = 2 := by
    have hA : y₂ - y₁ = 2 * (p₂.ofLp 1 - p₁.ofLp 1) / Real.sqrt 3 := by simp [y₁, y₂]; ring
    have hB : y₃ - y₁ = 2 * (p₃.ofLp 1 - p₁.ofLp 1) / Real.sqrt 3 := by simp [y₁, y₃]; ring
    have hC : y₂ - y₃ = (y₂ - y₁) - (y₃ - y₁) := by ring
    have hAB : (y₂ - y₁) ^ 2 - (y₂ - y₁) * (y₃ - y₁) + (y₃ - y₁) ^ 2 = 1 := by
      rw [hA, hB]
      field_simp
      rw [hsqrt3_sq]
      linarith
    linarith [show (y₁ - y₂) ^ 2 + (y₂ - y₃) ^ 2 + (y₃ - y₁) ^ 2 =
        2 * ((y₂ - y₁) ^ 2 - (y₂ - y₁) * (y₃ - y₁) + (y₃ - y₁) ^ 2) by ring]
  exact no_even_floor_triple hp₁ hp₂ hp₃ h_sum_eq

private lemma volume_real_strip_inter_Icc {T : ℝ} (hT : 0 < T) :
    let h := Real.sqrt 3 / 2
    let Sy : Set ℝ := {y | Even ⌊2 * y / Real.sqrt 3⌋}
    T / 2 - h ≤ volume.real (Sy ∩ Set.Icc 0 T) := by
  intro h Sy
  have hh_pos : 0 < h := by positivity
  have hh_eq : ∀ y : ℝ, 2 * y / Real.sqrt 3 = y / h := fun y ↦ by
    simp only [h]
    ring
  let N : ℕ := ⌊T / (2 * h)⌋₊
  let I : ℕ → Set ℝ := fun k ↦ Set.Ico (2 * (k : ℝ) * h) ((2 * (k : ℝ) + 1) * h)
  have hI_meas : ∀ k : ℕ, MeasurableSet (I k) := fun _ ↦ measurableSet_Ico
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro k l hkl
    refine Set.disjoint_left.mpr fun y hyk hyl ↦ ?_
    rcases lt_trichotomy k l with hlt | rfl | hgt
    · have hk_le : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hlt
      have h1 : (2 * (k : ℝ) + 1) * h ≤ 2 * (l : ℝ) * h := by nlinarith
      linarith [hyk.2, hyl.1]
    · exact hkl rfl
    · have hl_le : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      have h1 : (2 * (l : ℝ) + 1) * h ≤ 2 * (k : ℝ) * h := by nlinarith
      linarith [hyl.2, hyk.1]
  have hI_sub : ∀ k ∈ Finset.range N, I k ⊆ Sy ∩ Set.Icc 0 T := by
    intro k hk y hy
    rw [Finset.mem_range] at hk
    have hk_real : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
    have hN_le : (N : ℝ) ≤ T / (2 * h) := Nat.floor_le (by positivity)
    have hNT : 2 * (N : ℝ) * h ≤ T := by
      have := mul_le_mul_of_nonneg_right hN_le (by positivity : 0 ≤ 2 * h)
      have h2h : T / (2 * h) * (2 * h) = T := by
        have hne : 2 * h ≠ 0 := by positivity
        field_simp
      linarith
    refine ⟨?_, ?_, ?_⟩
    · change Even ⌊2 * y / Real.sqrt 3⌋
      rw [hh_eq]
      have h_div_ge : ((2 * (k : ℤ) : ℤ) : ℝ) ≤ y / h := by
        rw [le_div_iff₀ hh_pos]
        push_cast
        exact hy.1
      have h_div_lt : y / h < ((2 * (k : ℤ) : ℤ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hh_pos]
        push_cast
        exact hy.2
      have hfloor : ⌊y / h⌋ = 2 * (k : ℤ) := Int.floor_eq_iff.mpr ⟨h_div_ge, h_div_lt⟩
      rw [hfloor]
      exact ⟨k, by ring⟩
    · exact le_trans (by positivity) hy.1
    · have hy_le : y ≤ (2 * (k : ℝ) + 1) * h := hy.2.le
      nlinarith
  have h_union_sub : (⋃ k ∈ Finset.range N, I k) ⊆ Sy ∩ Set.Icc 0 T :=
    Set.iUnion₂_subset hI_sub
  have h_fin_Sy : volume (Sy ∩ Set.Icc 0 T) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp [Real.volume_Icc]))
  have h_vol_union : volume (⋃ k ∈ Finset.range N, I k) = ENNReal.ofReal ((N : ℝ) * h) := by
    rw [measure_biUnion_finset (fun k _ l _ hkl ↦ hI_disj hkl) (fun k _ ↦ hI_meas k)]
    have h_term : ∀ k ∈ Finset.range N, volume (I k) = ENNReal.ofReal h := fun k _ ↦ by
      rw [Real.volume_Ico]
      congr 1
      ring
    rw [Finset.sum_congr rfl h_term, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  have h_mono : (N : ℝ) * h ≤ volume.real (Sy ∩ Set.Icc 0 T) := by
    have hle := measure_mono (μ := volume) h_union_sub
    rw [h_vol_union] at hle
    have hle_real := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top h_fin_Sy).mpr hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hle_real
    rw [measureReal_def]
    exact hle_real
  have hN_gt : T / (2 * h) - 1 < (N : ℝ) := by
    have h1 := Nat.lt_floor_add_one (T / (2 * h))
    have : (N : ℝ) = (⌊T / (2 * h)⌋₊ : ℝ) := rfl
    linarith
  have h_mul : (T / (2 * h) - 1) * h ≤ (N : ℝ) * h :=
    mul_le_mul_of_nonneg_right hN_gt.le hh_pos.le
  have h_simp : (T / (2 * h) - 1) * h = T / 2 - h := by
    have hne : h ≠ 0 := hh_pos.ne'
    field_simp
  linarith

/-- The parity-strip set has upper Banach density at least `1 / 2`. -/
theorem one_half_le_upperBanachDensity_parityStripSet :
    (1 / 2 : ℝ) ≤ MeasureTheory.upperBanachDensity 2 parityStripSet := by
  let h : ℝ := Real.sqrt 3 / 2
  let Sy : Set ℝ := {y | Even ⌊2 * y / Real.sqrt 3⌋}
  have hSy_meas : MeasurableSet Sy := by
    let f : ℝ → ℤ := fun y ↦ ⌊2 * y / Real.sqrt 3⌋
    have hf : Measurable f :=
      Int.measurable_floor.comp ((continuous_const.mul continuous_id).div_const _).measurable
    change MeasurableSet (f ⁻¹' {k : ℤ | Even k})
    exact (MeasurableSet.of_discrete).preimage hf
  have h_box_lb : ∀ T : ℝ, 0 < T →
      1 / 2 - h / T ≤ MeasureTheory.boxDensity 2 parityStripSet T 0 := by
    intro T hT
    have h_inter_eq : parityStripSet ∩ MeasureTheory.unitBox 2 T 0 =
        WithLp.ofLp ⁻¹' (Set.univ.pi ![Set.Icc 0 T, Sy ∩ Set.Icc 0 T]) := by
      ext x
      simp only [mem_inter_iff, mem_parityStripSet, MeasureTheory.mem_unitBox, PiLp.zero_apply,
        zero_add, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Sy]
      tauto
    have h_pi_meas : MeasurableSet (Set.univ.pi ![Set.Icc 0 T, Sy ∩ Set.Icc 0 T]) := by
      refine MeasurableSet.univ_pi fun i ↦ ?_
      fin_cases i
      · exact measurableSet_Icc
      · exact hSy_meas.inter measurableSet_Icc
    have h_vol : volume (parityStripSet ∩ MeasureTheory.unitBox 2 T 0) =
        volume (Set.Icc 0 T) * volume (Sy ∩ Set.Icc 0 T) := by
      rw [h_inter_eq,
        (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage h_pi_meas.nullMeasurableSet,
        volume_pi, Measure.pi_pi, Fin.prod_univ_two]
      simp
    have h_vol_real : volume.real (parityStripSet ∩ MeasureTheory.unitBox 2 T 0) =
        T * volume.real (Sy ∩ Set.Icc 0 T) := by
      rw [measureReal_def, h_vol, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        Real.volume_real_Icc_of_le hT.le, sub_zero]
    rw [MeasureTheory.boxDensity_def, h_vol_real]
    have h_lb := volume_real_strip_inter_Icc hT
    have h_mul_lb : T * (T / 2 - h) ≤ T * volume.real (Sy ∩ Set.Icc 0 T) :=
      mul_le_mul_of_nonneg_left h_lb hT.le
    have h_div_lb : T * (T / 2 - h) / T ^ 2 ≤
        T * volume.real (Sy ∩ Set.Icc 0 T) / T ^ 2 :=
      div_le_div_of_nonneg_right h_mul_lb (sq_nonneg T)
    have h_eq : T * (T / 2 - h) / T ^ 2 = 1 / 2 - h / T := by
      have hT_ne : T ≠ 0 := hT.ne'
      field_simp
    linarith
  have h_sup_lb : ∀ᶠ T : ℝ in Filter.atTop,
      1 / 2 - h / T ≤ sSup (Set.range fun u ↦ MeasureTheory.boxDensity 2 parityStripSet T u) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : 0 < T := by linarith
    refine (h_box_lb T hT_pos).trans (le_csSup ⟨1, ?_⟩ ⟨0, rfl⟩)
    rintro _ ⟨u, rfl⟩
    exact MeasureTheory.boxDensity_le_one parityStripSet hT_pos u
  have h_tendsto : Filter.Tendsto (fun T : ℝ ↦ 1 / 2 - h / T) Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have h_div : Filter.Tendsto (fun T : ℝ ↦ h / T) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h_div
  have h_isBdd : Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun T : ℝ ↦ sSup (Set.range fun u ↦ MeasureTheory.boxDensity 2 parityStripSet T u)) :=
    ⟨1, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ by
      refine Real.sSup_le ?_ zero_le_one
      rintro _ ⟨u, rfl⟩
      exact MeasureTheory.boxDensity_le_one parityStripSet (by linarith) u⟩⟩
  rw [MeasureTheory.upperBanachDensity_def]
  refine le_of_forall_lt fun r hr ↦ ?_
  let r' : ℝ := (r + 1 / 2) / 2
  have hr' : r' < 1 / 2 := by dsimp [r']; linarith
  have hr_lt : r < r' := by dsimp [r']; linarith
  have hr_ev : ∀ᶠ T : ℝ in Filter.atTop, r' < 1 / 2 - h / T :=
    h_tendsto.eventually (Ioi_mem_nhds hr')
  have h_freq : ∃ᶠ T : ℝ in Filter.atTop,
      r' ≤ sSup (Set.range fun u ↦ MeasureTheory.boxDensity 2 parityStripSet T u) :=
    ((hr_ev.and h_sup_lb).mono fun _ ⟨h1, h2⟩ ↦ h1.le.trans h2).frequently
  exact lt_of_lt_of_le hr_lt (Filter.le_limsup_of_frequently_le h_freq h_isBdd)

/-- Lower bound on the planar unit equilateral triangle independence density:
$1/2 \le m_\Delta(\mathbb{R}^2)$ (Erdős et al.). -/
theorem one_half_le_planarTriangleIndepDensity :
    (1 / 2 : ℝ) ≤ planarTriangleIndepDensity := by
  rw [planarTriangleIndepDensity_def]
  exact one_half_le_upperBanachDensity_parityStripSet.trans
    (MeasureTheory.le_euclideanIndepDensity unitTriangleFamily
      measurableSet_parityStripSet.nullMeasurableSet isFamilyIndependent_parityStripSet)

end ParityStrip

/-! ### 3. Moser-Variant 8-Point Probe $X_8$ / $M'$ and $m_\Delta(\mathbb{R}^2) \le 5/8$ -/

section MoserProbeX8

/-- Exact Moser-lattice coordinates of the 8-point probe $X_8$ / $M'$ from Figure `fig_moser_prime`
of `arXiv:2611.23097v1`:
`v0=(0,0,0,0), v1=(1,0,0,0), v2=(0,1,0,0), v3=(1,1,0,0), v4=(0,0,1,0), v5=(0,0,0,1),
v6=(0,0,1,1), v7=(2,-1,-1,2)`. -/
def pts8Moser : Fin 8 → MoserPoint
  | 0 => moserCoord 0 0 0 0
  | 1 => moserCoord 1 0 0 0
  | 2 => moserCoord 0 1 0 0
  | 3 => moserCoord 1 1 0 0
  | 4 => moserCoord 0 0 1 0
  | 5 => moserCoord 0 0 0 1
  | 6 => moserCoord 0 0 1 1
  | 7 => moserCoord 2 (-1) (-1) 2

/-- Planar coordinates of the 8-point probe $X_8$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pts8 : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ (pts8Moser i).toPlane

/-- Definitional formula for `pts8`. -/
theorem pts8_def (i : Fin 8) : pts8 i = (pts8Moser i).toPlane := rfl

/-- The 8-point planar probe $X_8$ (`Finset.univ.image pts8`). -/
noncomputable def X8 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image pts8

/-- Definitional formula for `X8`. -/
theorem X8_def : X8 = Finset.univ.image pts8 := rfl

/-- All 5 unit equilateral triangles in the unit-distance graph $M'$ on `pts8`:
`[0, 1, 2], [0, 4, 5], [1, 2, 3], [3, 6, 7], [4, 5, 6]`. -/
def tris8 : List (List Nat) :=
  [[0, 1, 2], [0, 4, 5], [1, 2, 3], [3, 6, 7], [4, 5, 6]]

/-- Definitional formula for `tris8`. -/
theorem tris8_def : tris8 = [[0, 1, 2], [0, 4, 5], [1, 2, 3], [3, 6, 7], [4, 5, 6]] := rfl

private lemma pts8_dist_eq_one_of_distSqNum {i j : Fin 8}
    (h : (pts8Moser i).distSqNum (pts8Moser j) = (144, 0, 0, 0)) :
    dist (pts8 i) (pts8 j) = 1 :=
  moserPoint_dist_eq_one_of_distSqNum h

private lemma mem_unitTriangleFamily_of_pts8_triple {i j k : Fin 8}
    (hij : (pts8Moser i).distSqNum (pts8Moser j) = (144, 0, 0, 0))
    (hik : (pts8Moser i).distSqNum (pts8Moser k) = (144, 0, 0, 0))
    (hjk : (pts8Moser j).distSqNum (pts8Moser k) = (144, 0, 0, 0)) :
    ({pts8 i, pts8 j, pts8 k} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ unitTriangleFamily := by
  have hd_ij : dist (pts8 i) (pts8 j) = 1 := pts8_dist_eq_one_of_distSqNum hij
  have hd_ik : dist (pts8 i) (pts8 k) = 1 := pts8_dist_eq_one_of_distSqNum hik
  have hd_jk : dist (pts8 j) (pts8 k) = 1 := pts8_dist_eq_one_of_distSqNum hjk
  have hne_ij : pts8 i ≠ pts8 j := ne_of_dist_eq_one hd_ij
  have hne_ik : pts8 i ≠ pts8 k := ne_of_dist_eq_one hd_ik
  have hne_jk : pts8 j ≠ pts8 k := ne_of_dist_eq_one hd_jk
  rw [mem_unitTriangleFamily_iff_dist_eq_one]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hne_ij, hne_ik]),
      Finset.card_insert_of_notMem (by simp [hne_jk]), Finset.card_singleton]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hd_ij
    · exact hd_ik
    · rw [dist_comm]; exact hd_ij
    · exact absurd rfl hxy
    · exact hd_jk
    · rw [dist_comm]; exact hd_ik
    · rw [dist_comm]; exact hd_jk
    · exact absurd rfl hxy

private lemma tris8_subset_unitTriangleFamily :
    ∀ T ∈ tris8, ∃ P ∈ unitTriangleFamily,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < 8, pts8 ⟨i, h⟩ = x := by
  intro T hT
  rw [tris8_def] at hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl
  · refine ⟨{pts8 0, pts8 1, pts8 2},
      mem_unitTriangleFamily_of_pts8_triple (by decide) (by decide) (by decide), ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide, rfl⟩
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨2, by decide, by decide, rfl⟩
  · refine ⟨{pts8 0, pts8 4, pts8 5},
      mem_unitTriangleFamily_of_pts8_triple (by decide) (by decide) (by decide), ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide, rfl⟩
    · exact ⟨4, by decide, by decide, rfl⟩
    · exact ⟨5, by decide, by decide, rfl⟩
  · refine ⟨{pts8 1, pts8 2, pts8 3},
      mem_unitTriangleFamily_of_pts8_triple (by decide) (by decide) (by decide), ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨2, by decide, by decide, rfl⟩
    · exact ⟨3, by decide, by decide, rfl⟩
  · refine ⟨{pts8 3, pts8 6, pts8 7},
      mem_unitTriangleFamily_of_pts8_triple (by decide) (by decide) (by decide), ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨3, by decide, by decide, rfl⟩
    · exact ⟨6, by decide, by decide, rfl⟩
    · exact ⟨7, by decide, by decide, rfl⟩
  · refine ⟨{pts8 4, pts8 5, pts8 6},
      mem_unitTriangleFamily_of_pts8_triple (by decide) (by decide) (by decide), ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨4, by decide, by decide, rfl⟩
    · exact ⟨5, by decide, by decide, rfl⟩
    · exact ⟨6, by decide, by decide, rfl⟩

/-- Dual congruence rows `[⟨[0], [i], -1⟩ | i : Fin 8]` expressing translation invariance of the
single-point inclusion probability across the 8 vertices of $X_8$. -/
def rows8 : List (MeasureTheory.DualCongruenceRow 8) :=
  (List.finRange 8).map fun i ↦ ⟨[0], [i], -1⟩

/-- Definitional formula for `rows8`. -/
theorem rows8_def :
    rows8 = (List.finRange 8).map fun i ↦ ⟨[0], [i], -1⟩ := rfl

private lemma checkTreeAt_rows8_tris8 :
    MeasureTheory.checkTreeAt 5 0 8
      (MeasureTheory.PolyTree.ofDualRows 8 0 8 rows8) tris8 = true := by
  decide

private lemma eval_ofDualRows_rows8 (Y' : Finset (Fin 8)) :
    (MeasureTheory.PolyTree.ofDualRows 8 0 8 rows8).eval 8 Y' = (Y'.card : Int) := by
  rw [MeasureTheory.PolyTree.eval_ofDualRows, rows8_def, List.map_map]
  have h_sum :
      (List.map ((fun r : MeasureTheory.DualCongruenceRow 8 ↦
          r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y' then (1 : Int) else 0) -
            (if ∀ i ∈ r.rhs, i ∈ Y' then (1 : Int) else 0))) ∘
          fun i : Fin 8 ↦ (⟨[0], [i], -1⟩ : MeasureTheory.DualCongruenceRow 8))
        (List.finRange 8)).sum =
      ∑ i : Fin 8, ((if i ∈ Y' then (1 : Int) else 0) -
        (if (0 : Fin 8) ∈ Y' then (1 : Int) else 0)) := by
    rw [← Fin.sum_univ_def]
    congr 1
    ext i
    simp only [Function.comp_apply, List.mem_singleton, forall_eq]
    ring
  rw [h_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin]
  have h_card : (∑ i : Fin 8, if i ∈ Y' then (1 : Int) else 0) = (Y'.card : Int) := by
    simp
  rw [h_card]
  split_ifs <;> simp

/-- Every `tris8`-avoiding subset of `Fin 8` has cardinality at most `5`. -/
theorem avoidsListConfigs_tris8_card_le_five (Y' : Finset (Fin 8))
    (hY' : MeasureTheory.AvoidsListConfigs tris8 Y') :
    Y'.card ≤ 5 := by
  have h_le : (MeasureTheory.PolyTree.ofDualRows 8 0 8 rows8).eval 8 Y' ≤ 5 :=
    MeasureTheory.PolyTree.eval_le_of_checkTreeAt checkTreeAt_rows8_tris8 hY'
  rw [eval_ofDualRows_rows8] at h_le
  omega

/-- Theorem `\label{thm_moser_like}`: $m_\Delta(\mathbb{R}^2) \le 5/8$. -/
theorem thm_moser_like : planarTriangleIndepDensity ≤ 5 / 8 := by
  rw [planarTriangleIndepDensity_def]
  have hx₀ : pts8 0 ∈ X8 := Finset.mem_image_of_mem pts8 (Finset.mem_univ 0)
  have h_probe :
      MeasureTheory.euclideanIndepDensity unitTriangleFamily ≤
        MeasureTheory.probeLPVal (EuclideanMotion 2) unitTriangleFamily X8 (pts8 0) :=
    MeasureTheory.euclideanIndepDensity_le_probeLPVal
      isGroupInvariantFamily_unitTriangleFamily bddAbove_diam_unitTriangleFamily hx₀
  have h_rows_mem : ∀ r ∈ rows8,
      (∀ i ∈ r.lhs, pts8 i ∈ X8) ∧ (∀ i ∈ r.rhs, pts8 i ∈ X8) := by
    intro r _
    exact ⟨fun i _ ↦ Finset.mem_image_of_mem pts8 (Finset.mem_univ i),
      fun i _ ↦ Finset.mem_image_of_mem pts8 (Finset.mem_univ i)⟩
  have h_rows_congr : ∀ r ∈ rows8,
      ∃ h : EuclideanMotion 2,
        (pts8 '' (r.rhs.toFinset : Set (Fin 8))) =
          (h • ·) '' (pts8 '' (r.lhs.toFinset : Set (Fin 8))) := by
    intro r hr
    rw [rows8_def, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    refine ⟨⟨1, pts8 i - pts8 0⟩, ?_⟩
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.coe_singleton,
      Set.image_singleton, EuclideanMotion.smul_mk, map_one, LinearIsometryEquiv.coe_one, id_eq]
    congr 1
    abel
  have h_lp :
      MeasureTheory.probeLPVal (EuclideanMotion 2) unitTriangleFamily X8 (pts8 0) ≤
        (5 : ℝ) / 8 := by
    simpa using MeasureTheory.probeLPVal_le_of_dualRows
      pts8 0 rfl (by norm_num : (0 : Int) < 8) (by norm_num : (0 : Int) ≤ 5) rows8
      h_rows_mem h_rows_congr tris8 tris8_subset_unitTriangleFamily checkTreeAt_rows8_tris8
  linarith

end MoserProbeX8

end EuclideanGeometry

end Papers.arxiv_2611_23097

