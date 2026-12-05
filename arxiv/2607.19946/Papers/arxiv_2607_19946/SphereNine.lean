module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19946.Basic
public import Mathlib.NumberTheory.Padics.PadicNorm

import Mathlib.LinearAlgebra.CrossProduct

/-!
# Everywhere-Dense 9-Coloring of the Critical Sphere $S^2_{\sqrt{2}/2}$

Formalization of Claim 1 (`main.tex:98-139`) of Didin and Voronov (2026), *"The chromatic number of
Euclidean space with dense color classes"* (`arXiv:2607.19946`), proving that the sphere
$S^2_{r_0} \subset \mathbb{R}^3$ of radius $r_0 = \sqrt{2} / 2$ satisfies
$\chi_{\mathrm{ed}}(S^2_{r_0}) \le 9$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_19946.criticalRadius`, `Papers.arxiv_2607_19946.criticalSphere`,
  `Papers.arxiv_2607_19946.criticalSphere_dist_eq_one_iff_inner_eq_zero`,
  `Papers.arxiv_2607_19946.isOpen_infinite_criticalSphere`
- `Papers.arxiv_2607_19946.octahedralFourColoring`,
  `Papers.arxiv_2607_19946.isProperUnitColoring_octahedralFourColoring`,
  `Papers.arxiv_2607_19946.chromaticNumber_unitDistGraph_criticalSphere_le_four`
- `Papers.arxiv_2607_19946.ratToEuclid`,
  `Papers.arxiv_2607_19946.padicDominantSphereSet`,
  `Papers.arxiv_2607_19946.unitDistFree_padicDominantSphereSet`,
  `Papers.arxiv_2607_19946.dense_padicDominantSphereSet_zero`,
  `Papers.arxiv_2607_19946.dense_padicDominantSphereSet_one`
- `Papers.arxiv_2607_19946.sphereOrthInter`,
  `Papers.arxiv_2607_19946.unitDistFree_sphereOrthInter`,
  `Papers.arxiv_2607_19946.dense_sphereOrthInter`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_criticalSphere_le_nine`

## Source correspondence

- `main.tex:98-107`: `criticalRadius`, `criticalSphere`,
  `criticalSphere_dist_eq_one_iff_inner_eq_zero`.
- `main.tex:109-121`: `octahedralFourColoring`,
  `isProperUnitColoring_octahedralFourColoring`,
  `chromaticNumber_unitDistGraph_criticalSphere_le_four`.
- `main.tex:127-139` (Claim 1): `ratToEuclid`, `padicDominantSphereSet`,
  `unitDistFree_padicDominantSphereSet`, `dense_padicDominantSphereSet_zero`,
  `dense_padicDominantSphereSet_one`, `sphereOrthInter`, `unitDistFree_sphereOrthInter`,
  `dense_sphereOrthInter`, `denseUnitChromaticNumber_criticalSphere_le_nine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open SimpleGraph
open scoped InnerProductSpace Matrix

private def vec3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] private lemma vec3_zero {α : Type*} (a b c : α) : vec3 a b c 0 = a := rfl
@[simp] private lemma vec3_one {α : Type*} (a b c : α) : vec3 a b c 1 = b := rfl
@[simp] private lemma vec3_two {α : Type*} (a b c : α) : vec3 a b c 2 = c := rfl

private lemma fin3_eq_iff (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

private lemma fin3_ext {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i; rcases fin3_eq_iff i with rfl | rfl | rfl <;> assumption

private lemma dotProduct_three {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma inner_eq_sum_three (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_eq_sum_three (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-! ### 1. Critical Sphere Geometry and Orthogonality -/

section CriticalSphere

/-- The critical radius $r_0 = \sqrt{2} / 2$ of the sphere $S^2_{r_0} \subset \mathbb{R}^3$. -/
noncomputable def criticalRadius : ℝ := Real.sqrt 2 / 2

/-- Definitional expansion of `criticalRadius`. -/
theorem criticalRadius_def : criticalRadius = Real.sqrt 2 / 2 := rfl

/-- Positivity of `criticalRadius`. -/
theorem criticalRadius_pos : 0 < criticalRadius := by rw [criticalRadius_def]; positivity

/-- The square of `criticalRadius` equals `1 / 2`. -/
theorem criticalRadius_sq : criticalRadius ^ 2 = 1 / 2 := by
  rw [criticalRadius_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith [show (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 / 4 by ring]

/-- The sphere $S^2_{r_0} \subset \mathbb{R}^3$ of radius $r_0 = \sqrt{2} / 2$ centered at the
origin. -/
noncomputable def criticalSphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) criticalRadius

/-- Definitional expansion of `criticalSphere`. -/
theorem criticalSphere_def :
    criticalSphere = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) criticalRadius := rfl

/-- Membership characterization for `criticalSphere`. -/
@[simp, grind =]
theorem mem_criticalSphere_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ criticalSphere ↔ ‖x‖ = criticalRadius := by
  simp [criticalSphere_def]

/-- Every point on `criticalSphere` has norm equal to `criticalRadius`. -/
theorem norm_eq_criticalRadius {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ criticalSphere) :
    ‖x‖ = criticalRadius :=
  mem_criticalSphere_iff.mp hx

/-- Every point on `criticalSphere` satisfies `⟪x, x⟫_ℝ = 1 / 2`. -/
theorem inner_self_eq_half_of_mem_criticalSphere {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ criticalSphere) : ⟪x, x⟫_ℝ = 1 / 2 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_criticalRadius hx, criticalRadius_sq]

private lemma mem_criticalSphere_iff_sum_sq {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ criticalSphere ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 / 2 := by
  rw [mem_criticalSphere_iff, ← norm_sq_eq_sum_three, ← criticalRadius_sq]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (sq_eq_sq₀ (norm_nonneg x) criticalRadius_pos.le).mp h⟩

/-- On `criticalSphere`, two points are at unit distance iff they are orthogonal. -/
theorem criticalSphere_dist_eq_one_iff_inner_eq_zero {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ criticalSphere) (hy : y ∈ criticalSphere) :
    Dist.dist x y = 1 ↔ ⟪x, y⟫_ℝ = 0 := by
  rw [dist_eq_norm]
  have hsq : ‖x - y‖ = 1 ↔ ‖x - y‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)⟩
  rw [hsq, norm_sub_sq_real, norm_eq_criticalRadius hx, norm_eq_criticalRadius hy,
    criticalRadius_sq]
  constructor <;> intro h <;> linarith

end CriticalSphere

/-! ### 2. Open-Infinite Property of `criticalSphere` -/

section OpenInfiniteCriticalSphere

private lemma exists_orth_on_criticalSphere (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ v ∈ criticalSphere, ⟪x, v⟫_ℝ = 0 := by
  by_cases h12 : 0 < x 0 ^ 2 + x 1 ^ 2
  · let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (vec3 (-x 1) (x 0) 0)
    have hu_sq : ‖u‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [norm_sq_eq_sum_three]; dsimp only [u]; simp; ring
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by
      have : ‖u‖ ^ 2 = 0 := by rw [h0]; norm_num
      linarith
    refine ⟨(criticalRadius / ‖u‖) • u, ?_, ?_⟩
    · rw [mem_criticalSphere_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos criticalRadius_pos hu_pos)]
      exact div_mul_cancel₀ _ hu_pos.ne'
    · rw [inner_smul_right, inner_eq_sum_three]
      simp only [u, vec3_zero, vec3_one, vec3_two]; ring
  · have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    refine ⟨WithLp.toLp 2 (vec3 criticalRadius 0 0), ?_, ?_⟩
    · rw [mem_criticalSphere_iff_sum_sq]; simp [criticalRadius_sq]
    · rw [inner_eq_sum_three]; simp [hx0, hx1]

private noncomputable def sphereArc (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ((1 - t ^ 2) / (1 + t ^ 2)) • x + ((2 * t) / (1 + t ^ 2)) • v

private lemma sphereArc_mem {x v : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ criticalSphere) (hv : v ∈ criticalSphere) (horth : ⟪x, v⟫_ℝ = 0) (t : ℝ) :
    sphereArc x v t ∈ criticalSphere := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  rw [mem_criticalSphere_iff]
  have hnorm_sq : ‖sphereArc x v t‖ ^ 2 = criticalRadius ^ 2 := by
    dsimp only [sphereArc]
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, norm_eq_criticalRadius hx, norm_eq_criticalRadius hv,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    have hid : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + ((2 * t) / (1 + t ^ 2)) ^ 2 = 1 := by
      field_simp [hd.ne']; ring
    linear_combination criticalRadius ^ 2 * hid
  exact (sq_eq_sq₀ (norm_nonneg _) criticalRadius_pos.le).mp hnorm_sq

private lemma inner_sphereArc {x v : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ criticalSphere) (horth : ⟪x, v⟫_ℝ = 0) (t : ℝ) :
    ⟪x, sphereArc x v t⟫_ℝ = (1 / 2) * ((1 - t ^ 2) / (1 + t ^ 2)) := by
  dsimp only [sphereArc]
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    inner_self_eq_half_of_mem_criticalSphere hx, horth]; ring

private lemma sphereArc_injOn {x v : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ criticalSphere) (horth : ⟪x, v⟫_ℝ = 0) :
    Set.InjOn (sphereArc x v) (Set.Ioo 0 (1 / 2)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hin : ⟪x, sphereArc x v t₁⟫_ℝ = ⟪x, sphereArc x v t₂⟫_ℝ := congrArg (⟪x, ·⟫_ℝ) heq
  rw [inner_sphereArc hx horth, inner_sphereArc hx horth] at hin
  have h1 : 0 < 1 + t₁ ^ 2 := by positivity
  have h2 : 0 < 1 + t₂ ^ 2 := by positivity
  have hcross : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) = (1 - t₂ ^ 2) * (1 + t₁ ^ 2) :=
    (div_eq_div_iff h1.ne' h2.ne').mp (by linarith)
  rcases mul_eq_zero.mp (by linarith : (t₁ - t₂) * (t₁ + t₂) = 0) with hsub | hsum
  · exact sub_eq_zero.mp hsub
  · linarith [ht₁.1, ht₂.1]

private lemma dist_sphereArc_lt {x v : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ criticalSphere) (hv : v ∈ criticalSphere) {r t : ℝ}
    (ht_pos : 0 < t) (ht_half : t < 1 / 2) (ht_r : t < r / (4 * criticalRadius + 1)) :
    Dist.dist (sphereArc x v t) x < r := by
  have hd : 1 ≤ 1 + t ^ 2 := by nlinarith
  have hd_pos : 0 < 1 + t ^ 2 := by positivity
  have hcoeff : (1 - t ^ 2) / (1 + t ^ 2) - 1 = (-2 * t ^ 2) / (1 + t ^ 2) := by
    field_simp [hd_pos.ne']; ring
  have h1 : |(-2 * t ^ 2) / (1 + t ^ 2)| ≤ 2 * t := by
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd_pos.le),
      show -((-2 * t ^ 2) / (1 + t ^ 2)) = (2 * t ^ 2) / (1 + t ^ 2) by ring]
    have hdiv : (2 * t ^ 2) / (1 + t ^ 2) ≤ 2 * t ^ 2 := div_le_self (by positivity) hd
    nlinarith
  have h2 : |(2 * t) / (1 + t ^ 2)| ≤ 2 * t := by
    rw [abs_of_pos (by positivity)]; exact div_le_self (by positivity) hd
  rw [dist_eq_norm, show sphereArc x v t - x =
    ((-2 * t ^ 2) / (1 + t ^ 2)) • x + ((2 * t) / (1 + t ^ 2)) • v by
      dsimp only [sphereArc]; rw [add_sub_right_comm, ← hcoeff, sub_smul, one_smul]]
  calc ‖((-2 * t ^ 2) / (1 + t ^ 2)) • x + ((2 * t) / (1 + t ^ 2)) • v‖
      ≤ ‖((-2 * t ^ 2) / (1 + t ^ 2)) • x‖ + ‖((2 * t) / (1 + t ^ 2)) • v‖ := norm_add_le _ _
    _ = |(-2 * t ^ 2) / (1 + t ^ 2)| * criticalRadius +
        |(2 * t) / (1 + t ^ 2)| * criticalRadius := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            norm_eq_criticalRadius hx, norm_eq_criticalRadius hv]
    _ ≤ (2 * t) * criticalRadius + (2 * t) * criticalRadius :=
          add_le_add (mul_le_mul_of_nonneg_right h1 criticalRadius_pos.le)
            (mul_le_mul_of_nonneg_right h2 criticalRadius_pos.le)
    _ < (4 * criticalRadius + 1) * t := by nlinarith
    _ < r := (lt_div_iff₀' (by linarith [criticalRadius_pos])).mp ht_r

/-- Every nonempty open subset of `↥criticalSphere` is infinite. -/
theorem isOpen_infinite_criticalSphere {U : Set ↥criticalSphere}
    (hUo : IsOpen U) (hUne : U.Nonempty) : U.Infinite := by
  obtain ⟨x₀, hx₀U⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀U
  obtain ⟨v, hv, horth⟩ := exists_orth_on_criticalSphere x₀.1
  let δ : ℝ := min (1 / 2) (r / (4 * criticalRadius + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hr (by linarith [criticalRadius_pos]))
  let γ : ℝ → ↥criticalSphere := fun t ↦ ⟨sphereArc x₀.1 v t, sphereArc_mem x₀.2 hv horth t⟩
  have hγ_inj : Set.InjOn γ (Set.Ioo 0 δ) := fun t₁ ht₁ t₂ ht₂ heq ↦
    sphereArc_injOn x₀.2 horth
      ⟨ht₁.1, lt_of_lt_of_le ht₁.2 (min_le_left _ _)⟩
      ⟨ht₂.1, lt_of_lt_of_le ht₂.2 (min_le_left _ _)⟩ (congrArg Subtype.val heq)
  have hsub : γ '' Set.Ioo 0 δ ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hball (Metric.mem_ball.mpr (dist_sphereArc_lt x₀.2 hv ht.1
      (lt_of_lt_of_le ht.2 (min_le_left _ _)) (lt_of_lt_of_le ht.2 (min_le_right _ _))))
  exact ((Set.Ioo_infinite hδ).image hγ_inj).mono hsub

end OpenInfiniteCriticalSphere

/-! ### 3. Octahedral 4-Coloring of `criticalSphere` -/

section OctahedralColoring

/-- The octahedral $4$-coloring of `criticalSphere`, grouping the eight coordinate octants (and
their boundary faces) into four antipodal pairs. -/
noncomputable def octahedralFourColoring (x : ↥criticalSphere) : Fin 4 :=
  @ite _ ((0 < x.1 0 ∧ 0 ≤ x.1 1 ∧ 0 ≤ x.1 2) ∨ (x.1 0 < 0 ∧ x.1 1 ≤ 0 ∧ x.1 2 ≤ 0))
    (Classical.propDecidable _) 0
    (@ite _ ((x.1 0 ≤ 0 ∧ 0 < x.1 1 ∧ 0 ≤ x.1 2) ∨ (0 ≤ x.1 0 ∧ x.1 1 < 0 ∧ x.1 2 ≤ 0))
      (Classical.propDecidable _) 1
      (@ite _ ((x.1 0 ≤ 0 ∧ x.1 1 ≤ 0 ∧ 0 < x.1 2) ∨ (0 ≤ x.1 0 ∧ 0 ≤ x.1 1 ∧ x.1 2 < 0))
        (Classical.propDecidable _) 2 3))

/-- Definitional expansion of `octahedralFourColoring`. -/
theorem octahedralFourColoring_def (x : ↥criticalSphere) :
    octahedralFourColoring x =
      @ite _ ((0 < x.1 0 ∧ 0 ≤ x.1 1 ∧ 0 ≤ x.1 2) ∨ (x.1 0 < 0 ∧ x.1 1 ≤ 0 ∧ x.1 2 ≤ 0))
        (Classical.propDecidable _) 0
        (@ite _ ((x.1 0 ≤ 0 ∧ 0 < x.1 1 ∧ 0 ≤ x.1 2) ∨ (0 ≤ x.1 0 ∧ x.1 1 < 0 ∧ x.1 2 ≤ 0))
          (Classical.propDecidable _) 1
          (@ite _ ((x.1 0 ≤ 0 ∧ x.1 1 ≤ 0 ∧ 0 < x.1 2) ∨ (0 ≤ x.1 0 ∧ 0 ≤ x.1 1 ∧ x.1 2 < 0))
            (Classical.propDecidable _) 2 3)) := rfl

private lemma sign_cond3_of_not_012 {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (h0 : ¬ ((0 < v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2) ∨ (v 0 < 0 ∧ v 1 ≤ 0 ∧ v 2 ≤ 0)))
    (h1 : ¬ ((v 0 ≤ 0 ∧ 0 < v 1 ∧ 0 ≤ v 2) ∨ (0 ≤ v 0 ∧ v 1 < 0 ∧ v 2 ≤ 0)))
    (h2 : ¬ ((v 0 ≤ 0 ∧ v 1 ≤ 0 ∧ 0 < v 2) ∨ (0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 2 < 0))) :
    (0 < v 0 ∧ v 1 < 0 ∧ 0 < v 2) ∨ (v 0 < 0 ∧ 0 < v 1 ∧ v 2 < 0) := by
  rcases lt_trichotomy (v 0) 0 with h0l | h0e | h0g <;>
    rcases lt_trichotomy (v 1) 0 with h1l | h1e | h1g <;>
    rcases lt_trichotomy (v 2) 0 with h2l | h2e | h2g
  all_goals
    first
    | exact Or.inl ⟨h0g, h1l, h2g⟩
    | exact Or.inr ⟨h0l, h1g, h2l⟩
    | exact absurd (WithLp.ofLp_injective 2 (fin3_ext h0e h1e h2e)) hv
    | exact absurd (Or.inl ⟨by linarith, by linarith, by linarith⟩) h0
    | exact absurd (Or.inr ⟨by linarith, by linarith, by linarith⟩) h0
    | exact absurd (Or.inl ⟨by linarith, by linarith, by linarith⟩) h1
    | exact absurd (Or.inr ⟨by linarith, by linarith, by linarith⟩) h1
    | exact absurd (Or.inl ⟨by linarith, by linarith, by linarith⟩) h2
    | exact absurd (Or.inr ⟨by linarith, by linarith, by linarith⟩) h2

private lemma octahedral_color_cases (x : ↥criticalSphere) :
    (octahedralFourColoring x = 0 ∧
      ((0 < x.1 0 ∧ 0 ≤ x.1 1 ∧ 0 ≤ x.1 2) ∨ (x.1 0 < 0 ∧ x.1 1 ≤ 0 ∧ x.1 2 ≤ 0))) ∨
    (octahedralFourColoring x = 1 ∧
      ((x.1 0 ≤ 0 ∧ 0 < x.1 1 ∧ 0 ≤ x.1 2) ∨ (0 ≤ x.1 0 ∧ x.1 1 < 0 ∧ x.1 2 ≤ 0))) ∨
    (octahedralFourColoring x = 2 ∧
      ((x.1 0 ≤ 0 ∧ x.1 1 ≤ 0 ∧ 0 < x.1 2) ∨ (0 ≤ x.1 0 ∧ 0 ≤ x.1 1 ∧ x.1 2 < 0))) ∨
    (octahedralFourColoring x = 3 ∧
      ((0 < x.1 0 ∧ x.1 1 < 0 ∧ 0 < x.1 2) ∨ (x.1 0 < 0 ∧ 0 < x.1 1 ∧ x.1 2 < 0))) := by
  have hx0 : x.1 ≠ 0 := fun h ↦ by
    have hn := norm_eq_criticalRadius x.2; rw [h, norm_zero] at hn; linarith [criticalRadius_pos]
  dsimp only [octahedralFourColoring]
  split_ifs with h0 h1 h2
  · exact Or.inl ⟨rfl, h0⟩
  · exact Or.inr (Or.inl ⟨rfl, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, sign_cond3_of_not_012 hx0 h0 h1 h2⟩))

/-- `octahedralFourColoring` is a proper unit-distance coloring of `↥criticalSphere`. -/
theorem isProperUnitColoring_octahedralFourColoring :
    IsProperUnitColoring octahedralFourColoring := by
  intro x y hd heq
  have horth : x.1 0 * y.1 0 + x.1 1 * y.1 1 + x.1 2 * y.1 2 = 0 := by
    rw [← inner_eq_sum_three]; exact (criticalSphere_dist_eq_one_iff_inner_eq_zero x.2 y.2).mp hd
  rcases octahedral_color_cases x with ⟨hx, hux⟩ | ⟨hx, hux⟩ | ⟨hx, hux⟩ | ⟨hx, hux⟩ <;>
    rcases octahedral_color_cases y with ⟨hy, huy⟩ | ⟨hy, huy⟩ | ⟨hy, huy⟩ | ⟨hy, huy⟩
  all_goals
    first
    | (rw [hx, hy] at heq; exact absurd heq (by decide))
    | (rcases hux with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
        rcases huy with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> nlinarith)

/-- The ordinary unit-distance chromatic number of `↥criticalSphere` is at most `4`. -/
theorem chromaticNumber_unitDistGraph_criticalSphere_le_four :
    (unitDistGraph ↥criticalSphere).chromaticNumber ≤ 4 :=
  Colorable.chromaticNumber_le ⟨isProperUnitColoring_octahedralFourColoring.toColoring⟩

end OctahedralColoring

/-! ### 4. 7-Adic Dominant Rational Sphere Sets -/

section PadicDominantSets

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Embed a rational triple `q : Fin 3 → ℚ` into `EuclideanSpace ℝ (Fin 3)`. -/
def ratToEuclid (q : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ (q i : ℝ))

/-- Definitional expansion of `ratToEuclid`. -/
theorem ratToEuclid_def (q : Fin 3 → ℚ) :
    ratToEuclid q = WithLp.toLp 2 (fun i ↦ (q i : ℝ)) := rfl

/-- Coordinate evaluation of `ratToEuclid`. -/
@[simp, grind =]
theorem ratToEuclid_apply (q : Fin 3 → ℚ) (i : Fin 3) : ratToEuclid q i = (q i : ℝ) := rfl

/-- `ratToEuclid` is injective. -/
theorem ratToEuclid_injective : Function.Injective ratToEuclid := by
  intro p q h; ext i; exact Rat.cast_injective (congr_fun (congrArg WithLp.ofLp h) i)

/-- Real inner product of two rational triples embedded via `ratToEuclid`. -/
theorem inner_ratToEuclid (p q : Fin 3 → ℚ) :
    ⟪ratToEuclid p, ratToEuclid q⟫_ℝ = ((p 0 * q 0 + p 1 * q 1 + p 2 * q 2 : ℚ) : ℝ) := by
  rw [inner_eq_sum_three]; push_cast; rfl

/-- Rational points on `criticalSphere` whose `j`-th coordinate strictly dominates the remaining
two coordinates in the `7`-adic norm. -/
def padicDominantSphereSet (j : Fin 3) : Set ↥criticalSphere :=
  {x : ↥criticalSphere |
    ∃ q : Fin 3 → ℚ, (x : EuclideanSpace ℝ (Fin 3)) = ratToEuclid q ∧
      ∀ i : Fin 3, i ≠ j → padicNorm 7 (q i) < padicNorm 7 (q j)}

/-- Definitional expansion of `padicDominantSphereSet`. -/
theorem padicDominantSphereSet_def (j : Fin 3) :
    padicDominantSphereSet j =
      {x : ↥criticalSphere |
        ∃ q : Fin 3 → ℚ, (x : EuclideanSpace ℝ (Fin 3)) = ratToEuclid q ∧
          ∀ i : Fin 3, i ≠ j → padicNorm 7 (q i) < padicNorm 7 (q j)} := rfl

/-- Membership characterization for `padicDominantSphereSet`. -/
@[simp, grind =]
theorem mem_padicDominantSphereSet_iff {j : Fin 3} {x : ↥criticalSphere} :
    x ∈ padicDominantSphereSet j ↔
      ∃ q : Fin 3 → ℚ, (x : EuclideanSpace ℝ (Fin 3)) = ratToEuclid q ∧
        ∀ i : Fin 3, i ≠ j → padicNorm 7 (q i) < padicNorm 7 (q j) := Iff.rfl

private lemma padic_dot_ne_zero_of_dominant {p q : Fin 3 → ℚ} {j : Fin 3}
    (hp : ∀ i : Fin 3, i ≠ j → padicNorm 7 (p i) < padicNorm 7 (p j))
    (hq : ∀ i : Fin 3, i ≠ j → padicNorm 7 (q i) < padicNorm 7 (q j)) :
    p 0 * q 0 + p 1 * q 1 + p 2 * q 2 ≠ 0 := by
  have hj1 : j + 1 ≠ j := by fin_cases j <;> decide
  have hj2 : j + 2 ≠ j := by fin_cases j <;> decide
  have hpj_pos : 0 < padicNorm 7 (p j) := lt_of_le_of_lt (padicNorm.nonneg _) (hp _ hj1)
  have hqj_pos : 0 < padicNorm 7 (q j) := lt_of_le_of_lt (padicNorm.nonneg _) (hq _ hj1)
  have hmul_lt : ∀ {i : Fin 3}, i ≠ j → padicNorm 7 (p i * q i) < padicNorm 7 (p j * q j) := by
    intro i hij; rw [padicNorm.mul, padicNorm.mul]
    exact mul_lt_mul'' (hp i hij) (hq i hij) (padicNorm.nonneg _) (padicNorm.nonneg _)
  have hrest : padicNorm 7 (p (j + 1) * q (j + 1) + p (j + 2) * q (j + 2)) <
      padicNorm 7 (p j * q j) :=
    lt_of_le_of_lt padicNorm.nonarchimedean (max_lt (hmul_lt hj1) (hmul_lt hj2))
  have hrew : p 0 * q 0 + p 1 * q 1 + p 2 * q 2 =
      p j * q j + (p (j + 1) * q (j + 1) + p (j + 2) * q (j + 2)) := by
    rcases fin3_eq_iff j with rfl | rfl | rfl <;> simp only [Fin.reduceAdd] <;> ring
  intro hdot
  have hnorm_zero :
      padicNorm 7 (p j * q j + (p (j + 1) * q (j + 1) + p (j + 2) * q (j + 2))) = 0 := by
    rw [← hrew, hdot, padicNorm.zero]
  rw [padicNorm.add_eq_max_of_ne hrest.ne', max_eq_left hrest.le, padicNorm.mul] at hnorm_zero
  linarith [mul_pos hpj_pos hqj_pos]

/-- For every coordinate `j : Fin 3`, `padicDominantSphereSet j` is unit-distance-free. -/
theorem unitDistFree_padicDominantSphereSet (j : Fin 3) {x y : ↥criticalSphere}
    (hx : x ∈ padicDominantSphereSet j) (hy : y ∈ padicDominantSphereSet j) :
    Dist.dist x y ≠ 1 := by
  obtain ⟨p, hxp, hp⟩ := hx
  obtain ⟨q, hyq, hq⟩ := hy
  intro hd
  have horth : ⟪x.1, y.1⟫_ℝ = 0 := (criticalSphere_dist_eq_one_iff_inner_eq_zero x.2 y.2).mp hd
  rw [hxp, hyq, inner_ratToEuclid, Rat.cast_eq_zero] at horth
  exact padic_dot_ne_zero_of_dominant hp hq horth

private noncomputable def poleZero : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (vec3 (1 / 10) (7 / 10) 0)

private noncomputable def stereoZero (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let d : ℝ := 10 * (1 + 100 * s ^ 2 + 2 * t ^ 2)
  WithLp.toLp 2 (vec3
    ((100 * s ^ 2 + 2 * t ^ 2 - 1 - 140 * s) / d)
    ((7 * (100 * s ^ 2 + 2 * t ^ 2 - 1) + 20 * s) / d)
    ((20 * t) / d))

private lemma stereoZero_mem (s t : ℝ) : stereoZero s t ∈ criticalSphere := by
  rw [mem_criticalSphere_iff_sum_sq]; dsimp only [stereoZero]
  have hd : 10 * (1 + 100 * s ^ 2 + 2 * t ^ 2) ≠ 0 := by positivity
  simp only [vec3_zero, vec3_one, vec3_two]
  field_simp [hd]; ring

private lemma stereoZero_surj {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ criticalSphere)
    (hne : z ≠ poleZero) : ∃ s t : ℝ, stereoZero s t = z := by
  have hz_sq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 / 2 := mem_criticalSphere_iff_sum_sq.mp hz
  have hden_pos : 0 < 10 - 2 * z 0 - 14 * z 1 := by
    by_contra hle; push Not at hle
    have hsum : (z 0 - 1 / 10) ^ 2 + (z 1 - 7 / 10) ^ 2 + z 2 ^ 2 ≤ 0 := by linarith
    have h0 : z 0 = 1 / 10 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (z 0 - 1 / 10), sq_nonneg (z 1 - 7 / 10), sq_nonneg (z 2)]))
    have h1 : z 1 = 7 / 10 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (z 0 - 1 / 10), sq_nonneg (z 1 - 7 / 10), sq_nonneg (z 2)]))
    have h2 : z 2 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (z 0 - 1 / 10), sq_nonneg (z 1 - 7 / 10), sq_nonneg (z 2)])
    exact hne (WithLp.ofLp_injective 2 (fin3_ext h0 h1 h2))
  let Δ : ℝ := 10 - 2 * z 0 - 14 * z 1
  let s : ℝ := (z 1 - 7 * z 0) / (5 * Δ)
  let t : ℝ := 10 * z 2 / Δ
  refine ⟨s, t, ?_⟩
  have hΔ : Δ ≠ 0 := hden_pos.ne'
  have h5Δ : 5 * Δ ≠ 0 := mul_ne_zero (by norm_num) hΔ
  have h1st : 1 + 100 * s ^ 2 + 2 * t ^ 2 = 20 / Δ := by
    dsimp only [s, t]; field_simp [hΔ, h5Δ]; dsimp only [Δ]; linear_combination 5000 * hz_sq
  refine WithLp.ofLp_injective 2 (fin3_ext ?_ ?_ ?_)
  · dsimp only [stereoZero]; rw [WithLp.ofLp_toLp, vec3_zero, h1st]
    dsimp only [s, t]; field_simp [hΔ, h5Δ]; dsimp only [Δ]; linear_combination 5000 * hz_sq
  · dsimp only [stereoZero]; rw [WithLp.ofLp_toLp, vec3_one, h1st]
    dsimp only [s, t]; field_simp [hΔ, h5Δ]; dsimp only [Δ]; linear_combination 35000 * hz_sq
  · dsimp only [stereoZero]; rw [WithLp.ofLp_toLp, vec3_two, h1st]
    dsimp only [s, t]; field_simp [hΔ, h5Δ]

private lemma continuous_stereoZero : Continuous (fun p : ℝ × ℝ ↦ stereoZero p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  rcases fin3_eq_iff i with rfl | rfl | rfl <;>
  · dsimp only [stereoZero, vec3]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun p ↦ by positivity)

private def stereoZeroRat (a b : ℤ) (m : ℕ) : Fin 3 → ℚ :=
  let s : ℚ := (7 * a : ℚ) / (2 : ℚ) ^ m
  let t : ℚ := (7 * b : ℚ) / (2 : ℚ) ^ m
  let d : ℚ := 10 * (1 + 100 * s ^ 2 + 2 * t ^ 2)
  vec3 ((100 * s ^ 2 + 2 * t ^ 2 - 1 - 140 * s) / d)
    ((7 * (100 * s ^ 2 + 2 * t ^ 2 - 1) + 20 * s) / d) ((20 * t) / d)

private lemma stereoZeroRat_eq (a b : ℤ) (m : ℕ) :
    ratToEuclid (stereoZeroRat a b m) =
      stereoZero ((7 * a : ℝ) / (2 : ℝ) ^ m) ((7 * b : ℝ) / (2 : ℝ) ^ m) := by
  refine WithLp.ofLp_injective 2 (fin3_ext ?_ ?_ ?_) <;>
    simp [ratToEuclid, stereoZeroRat, stereoZero]

private lemma stereoZeroRat_mem (a b : ℤ) (m : ℕ) :
    ratToEuclid (stereoZeroRat a b m) ∈ criticalSphere := by
  rw [stereoZeroRat_eq]; exact stereoZero_mem _ _

private lemma seven_not_dvd_two_pow (k : ℕ) : ¬ (7 : ℤ) ∣ (2 : ℤ) ^ k := by
  intro hdvd
  have h2 : (7 : ℤ) ∣ (2 : ℤ) := (Nat.prime_iff_prime_int.mp Fact.out).dvd_of_dvd_pow hdvd
  norm_num at h2

private lemma stereoZeroRat_mem_dominant (a b : ℤ) (m : ℕ) :
    ⟨ratToEuclid (stereoZeroRat a b m), stereoZeroRat_mem a b m⟩ ∈ padicDominantSphereSet 0 := by
  refine ⟨stereoZeroRat a b m, rfl, ?_⟩
  let M₀ : ℤ := 4900 * a ^ 2 + 98 * b ^ 2 - (2 : ℤ) ^ (2 * m) - 980 * (2 : ℤ) ^ m * a
  let M₁ : ℤ := 7 * (4900 * a ^ 2 + 98 * b ^ 2 - (2 : ℤ) ^ (2 * m) + 20 * (2 : ℤ) ^ m * a)
  let M₂ : ℤ := 7 * (20 * (2 : ℤ) ^ m * b)
  let Δ : ℤ := 10 * ((2 : ℤ) ^ (2 * m) + 4900 * a ^ 2 + 98 * b ^ 2)
  have hΔ_pos : (0 : ℚ) < (Δ : ℚ) := Int.cast_pos.mpr (by positivity)
  have hpow : ((2 : ℚ) ^ m) ^ 2 = (2 : ℚ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
  have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
  have hq : stereoZeroRat a b m =
      vec3 ((M₀ : ℚ) / (Δ : ℚ)) ((M₁ : ℚ) / (Δ : ℚ)) ((M₂ : ℚ) / (Δ : ℚ)) := by
    refine fin3_ext ?_ ?_ ?_ <;>
    · dsimp only [stereoZeroRat, vec3, M₀, M₁, M₂, Δ]
      push_cast; field_simp [h2m, hΔ_pos.ne']; rw [hpow]; ring
  have hM₀_norm : padicNorm 7 (M₀ : ℚ) = 1 := by
    rw [padicNorm.int_eq_one_iff]; rintro ⟨k, hk⟩; simp only [Nat.cast_ofNat] at hk
    exact seven_not_dvd_two_pow (2 * m)
      ⟨700 * a ^ 2 + 14 * b ^ 2 - 140 * (2 : ℤ) ^ m * a - k, by dsimp only [M₀] at hk; linarith⟩
  have hΔ_norm : padicNorm 7 (Δ : ℚ) = 1 := by
    rw [padicNorm.int_eq_one_iff]; rintro ⟨k, hk⟩; simp only [Nat.cast_ofNat] at hk
    have h7mul : (7 : ℤ) ∣ 10 * (2 : ℤ) ^ (2 * m) :=
      ⟨k - (7000 * a ^ 2 + 140 * b ^ 2), by dsimp only [Δ] at hk; linarith⟩
    rcases (Nat.prime_iff_prime_int.mp Fact.out).dvd_or_dvd h7mul with h10 | hpow2
    · norm_num at h10
    · exact seven_not_dvd_two_pow (2 * m) hpow2
  have hM₁_norm : padicNorm 7 (M₁ : ℚ) ≤ 1 / 7 := by
    have hdvd : ((7 ^ 1 : ℕ) : ℤ) ∣ M₁ := by norm_num; exact dvd_mul_right 7 _
    simpa using padicNorm.dvd_iff_norm_le.mp hdvd
  have hM₂_norm : padicNorm 7 (M₂ : ℚ) ≤ 1 / 7 := by
    have hdvd : ((7 ^ 1 : ℕ) : ℤ) ∣ M₂ := by norm_num; exact dvd_mul_right 7 _
    simpa using padicNorm.dvd_iff_norm_le.mp hdvd
  have h0_one : padicNorm 7 (stereoZeroRat a b m 0) = 1 := by
    rw [hq, vec3_zero, padicNorm.div, hM₀_norm, hΔ_norm, div_one]
  intro i hi
  rcases fin3_eq_iff i with rfl | rfl | rfl
  · exact absurd rfl hi
  · rw [h0_one, hq, vec3_one, padicNorm.div, hΔ_norm, div_one]; linarith
  · rw [h0_one, hq, vec3_two, padicNorm.div, hΔ_norm, div_one]; linarith

private lemma exists_dyadic_seven_approx {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ s : ℝ, ∃ a : ℤ, |(7 * a : ℝ) / (2 : ℝ) ^ m - s| < δ := by
  let m : ℕ := Nat.ceil (7 / δ) + 1
  have hm_gt : 7 / δ < (2 : ℝ) ^ m := by
    have h2 : (Nat.ceil (7 / δ) : ℝ) < (m : ℝ) := by dsimp only [m]; push_cast; linarith
    exact lt_of_le_of_lt (Nat.le_ceil _) (h2.trans (by exact_mod_cast Nat.lt_two_pow_self))
  have hstep : (7 : ℝ) / (2 : ℝ) ^ m < δ := by
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ).mp hm_gt]
  refine ⟨m, fun s ↦ ⟨⌊s * (2 : ℝ) ^ m / 7⌋, ?_⟩⟩
  let u : ℝ := s * (2 : ℝ) ^ m / 7
  have habs : |(⌊u⌋ : ℝ) - u| < 1 :=
    abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one u], by linarith [Int.floor_le u]⟩
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hdiff : (7 * (⌊u⌋ : ℝ)) / (2 : ℝ) ^ m - s = (7 / (2 : ℝ) ^ m) * ((⌊u⌋ : ℝ) - u) := by
    dsimp only [u]; field_simp [h2m]
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  exact ((mul_lt_mul_of_pos_left habs (by positivity)).trans_eq (mul_one _)).trans hstep

/-- `padicDominantSphereSet 0` is everywhere dense in `↥criticalSphere`. -/
theorem dense_padicDominantSphereSet_zero : Dense (padicDominantSphereSet 0) := by
  refine Metric.dense_iff.mpr fun y ε hε ↦ ?_
  have hy_sub : ∃ z : ↥criticalSphere, z.1 ≠ poleZero ∧ dist z.1 y.1 < ε / 2 := by
    by_cases hpole : y.1 = poleZero
    · obtain ⟨v, hv, horth⟩ := exists_orth_on_criticalSphere y.1
      let δ₀ : ℝ := min (1 / 2) ((ε / 2) / (4 * criticalRadius + 1))
      have hδ₀ : 0 < δ₀ :=
        lt_min (by norm_num) (div_pos (half_pos hε) (by linarith [criticalRadius_pos]))
      let t : ℝ := δ₀ / 2
      have ht_lt : t < δ₀ := half_lt_self hδ₀
      refine ⟨⟨sphereArc y.1 v t, sphereArc_mem y.2 hv horth t⟩, ?_,
        dist_sphereArc_lt y.2 hv (half_pos hδ₀) (lt_of_lt_of_le ht_lt (min_le_left _ _))
          (lt_of_lt_of_le ht_lt (min_le_right _ _))⟩
      intro heq; rw [← hpole] at heq
      have hin : ⟪y.1, sphereArc y.1 v t⟫_ℝ = ⟪y.1, y.1⟫_ℝ := congrArg (⟪y.1, ·⟫_ℝ) heq
      rw [inner_sphereArc y.2 horth, inner_self_eq_half_of_mem_criticalSphere y.2] at hin
      have hd : 0 < 1 + t ^ 2 := by positivity
      have h2 : 1 - t ^ 2 = 1 + t ^ 2 := (div_eq_one_iff_eq hd.ne').mp (by linarith)
      have ht_pos : 0 < t := half_pos hδ₀
      nlinarith
    · exact ⟨y, hpole, by simpa using half_pos hε⟩
  obtain ⟨z, hz_ne, hz_dist⟩ := hy_sub
  obtain ⟨s₀, t₀, hst⟩ := stereoZero_surj z.2 hz_ne
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ stereoZero p.1 p.2) (s₀, t₀) :=
    continuous_stereoZero.continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := exists_dyadic_seven_approx hδ
  obtain ⟨a₁, ha₁⟩ := hm s₀
  obtain ⟨a₂, ha₂⟩ := hm t₀
  let pt : ℝ × ℝ := ((7 * a₁ : ℝ) / (2 : ℝ) ^ m, (7 * a₂ : ℝ) / (2 : ℝ) ^ m)
  have hp_dist : dist pt (s₀, t₀) < δ := by rw [Prod.dist_eq, max_lt_iff]; exact ⟨ha₁, ha₂⟩
  have hw_z : dist (ratToEuclid (stereoZeroRat a₁ a₂ m)) z.1 < ε / 2 := by
    rw [stereoZeroRat_eq, ← hst]; exact hδ_ball (x := pt) hp_dist
  refine ⟨⟨ratToEuclid (stereoZeroRat a₁ a₂ m), stereoZeroRat_mem a₁ a₂ m⟩,
    ?_, stereoZeroRat_mem_dominant a₁ a₂ m⟩
  rw [Metric.mem_ball, Subtype.dist_eq]
  exact (dist_triangle _ z.1 y.1).trans_lt (by linarith)

/-- `padicDominantSphereSet 1` is everywhere dense in `↥criticalSphere`. -/
theorem dense_padicDominantSphereSet_one : Dense (padicDominantSphereSet 1) := by
  let swap : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 (vec3 (x 1) (x 0) (x 2))
  have hswap_mem : ∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ criticalSphere → swap x ∈ criticalSphere := by
    intro x hx; rw [mem_criticalSphere_iff_sum_sq] at hx ⊢; dsimp only [swap]; simp; linarith
  refine Metric.dense_iff.mpr fun y ε hε ↦ ?_
  let y' : ↥criticalSphere := ⟨swap y.1, hswap_mem y.2⟩
  obtain ⟨w', hw'_ball, q, hw'q, hdom⟩ :=
    Metric.dense_iff.mp dense_padicDominantSphereSet_zero y' ε hε
  let q' : Fin 3 → ℚ := vec3 (q 1) (q 0) (q 2)
  have hw_eq : swap w'.1 = ratToEuclid q' := by
    refine WithLp.ofLp_injective 2 (fin3_ext ?_ ?_ ?_) <;> simp [swap, q', ratToEuclid, hw'q]
  refine ⟨⟨swap w'.1, hswap_mem w'.2⟩, ?_, ⟨q', hw_eq, fun i hi ↦ ?_⟩⟩
  · rw [Metric.mem_ball] at hw'_ball ⊢
    have hdist : Dist.dist (⟨swap w'.1, hswap_mem w'.2⟩ : ↥criticalSphere) y = Dist.dist w' y' := by
      simp only [Subtype.dist_eq, dist_eq_norm]
      have hsq : ‖swap w'.1 - y.1‖ ^ 2 = ‖w'.1 - y'.1‖ ^ 2 := by
        rw [norm_sq_eq_sum_three, norm_sq_eq_sum_three]; dsimp only [y', swap]; simp; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rwa [hdist]
  · rcases fin3_eq_iff i with rfl | rfl | rfl
    · exact hdom 1 (by decide)
    · exact absurd rfl hi
    · exact hdom 2 (by decide)

end PadicDominantSets

/-! ### 5. Orthogonal Sphere Intersection $A^*$ and Claim 1 -/

section SphereOrthInterAndClaim1

local instance instFactPrimeSeven' : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The set $A^*$ of points on `criticalSphere` lying simultaneously at unit distance from at
least one point in `Q₀` and at least one point in `Q₁`. -/
def sphereOrthInter (Q₀ Q₁ : Set ↥criticalSphere) : Set ↥criticalSphere :=
  {y : ↥criticalSphere | ∃ x₀ ∈ Q₀, ∃ x₁ ∈ Q₁, Dist.dist x₀ y = 1 ∧ Dist.dist x₁ y = 1}

/-- Definitional expansion of `sphereOrthInter`. -/
theorem sphereOrthInter_def (Q₀ Q₁ : Set ↥criticalSphere) :
    sphereOrthInter Q₀ Q₁ =
      {y : ↥criticalSphere | ∃ x₀ ∈ Q₀, ∃ x₁ ∈ Q₁, Dist.dist x₀ y = 1 ∧ Dist.dist x₁ y = 1} := rfl

/-- Membership characterization for `sphereOrthInter`. -/
@[simp, grind =]
theorem mem_sphereOrthInter_iff {Q₀ Q₁ : Set ↥criticalSphere} {y : ↥criticalSphere} :
    y ∈ sphereOrthInter Q₀ Q₁ ↔
      ∃ x₀ ∈ Q₀, ∃ x₁ ∈ Q₁, Dist.dist x₀ y = 1 ∧ Dist.dist x₁ y = 1 := Iff.rfl

private lemma crossProduct_dominant_two {p q : Fin 3 → ℚ}
    (hp : ∀ i : Fin 3, i ≠ 0 → padicNorm 7 (p i) < padicNorm 7 (p 0))
    (hq : ∀ i : Fin 3, i ≠ 1 → padicNorm 7 (q i) < padicNorm 7 (q 1)) :
    ∀ i : Fin 3, i ≠ 2 → padicNorm 7 (crossProduct p q i) < padicNorm 7 (crossProduct p q 2) := by
  have hp0_pos : 0 < padicNorm 7 (p 0) := lt_of_le_of_lt (padicNorm.nonneg _) (hp 1 (by decide))
  have hq1_pos : 0 < padicNorm 7 (q 1) := lt_of_le_of_lt (padicNorm.nonneg _) (hq 0 (by decide))
  have h10 : padicNorm 7 (p 1 * q 0) < padicNorm 7 (p 0 * q 1) := by
    rw [padicNorm.mul, padicNorm.mul]
    exact mul_lt_mul'' (hp 1 (by decide)) (hq 0 (by decide))
      (padicNorm.nonneg _) (padicNorm.nonneg _)
  have hv2 : padicNorm 7 (crossProduct p q 2) = padicNorm 7 (p 0) * padicNorm 7 (q 1) := by
    have hrew : crossProduct p q 2 = p 0 * q 1 + -(p 1 * q 0) := by
      simp [cross_apply, sub_eq_add_neg]
    have hne : padicNorm 7 (p 0 * q 1) ≠ padicNorm 7 (-(p 1 * q 0)) := by
      rw [padicNorm.neg]; exact h10.ne'
    rw [hrew, padicNorm.add_eq_max_of_ne hne, padicNorm.neg, max_eq_left h10.le, padicNorm.mul]
  intro i hi
  rcases fin3_eq_iff i with rfl | rfl | rfl
  · have h12 : padicNorm 7 (p 1 * q 2) < padicNorm 7 (p 0) * padicNorm 7 (q 1) := by
      rw [padicNorm.mul]
      exact mul_lt_mul'' (hp 1 (by decide)) (hq 2 (by decide))
        (padicNorm.nonneg _) (padicNorm.nonneg _)
    have h21 : padicNorm 7 (p 2 * q 1) < padicNorm 7 (p 0) * padicNorm 7 (q 1) := by
      rw [padicNorm.mul]; exact mul_lt_mul_of_pos_right (hp 2 (by decide)) hq1_pos
    rw [hv2, show crossProduct p q 0 = p 1 * q 2 - p 2 * q 1 by simp [cross_apply]]
    exact lt_of_le_of_lt padicNorm.sub (max_lt h12 h21)
  · have h20 : padicNorm 7 (p 2 * q 0) < padicNorm 7 (p 0) * padicNorm 7 (q 1) := by
      rw [padicNorm.mul]
      exact mul_lt_mul'' (hp 2 (by decide)) (hq 0 (by decide))
        (padicNorm.nonneg _) (padicNorm.nonneg _)
    have h02 : padicNorm 7 (p 0 * q 2) < padicNorm 7 (p 0) * padicNorm 7 (q 1) := by
      rw [padicNorm.mul]; exact mul_lt_mul_of_pos_left (hq 2 (by decide)) hp0_pos
    rw [hv2, show crossProduct p q 1 = p 2 * q 0 - p 0 * q 2 by simp [cross_apply]]
    exact lt_of_le_of_lt padicNorm.sub (max_lt h20 h02)
  · exact absurd rfl hi

private lemma eq_smul_cross_of_orth {u₀ u₁ y : EuclideanSpace ℝ (Fin 3)}
    (hcross : WithLp.ofLp u₀ ⨯₃ WithLp.ofLp u₁ ≠ 0)
    (hy₀ : ⟪u₀, y⟫_ℝ = 0) (hy₁ : ⟪u₁, y⟫_ℝ = 0) :
    ∃ c : ℝ, y = c • WithLp.toLp 2 (WithLp.ofLp u₀ ⨯₃ WithLp.ofLp u₁) := by
  let w : Fin 3 → ℝ := WithLp.ofLp u₀ ⨯₃ WithLp.ofLp u₁
  have hw_dot_self : 0 < w ⬝ᵥ w := by
    have hne : ∃ i : Fin 3, w i ≠ 0 := by by_contra h; push Not at h; exact hcross (funext h)
    obtain ⟨i, hi⟩ := hne
    rw [dotProduct_three]
    rcases fin3_eq_iff i with rfl | rfl | rfl <;>
      nlinarith [sq_pos_iff.mpr hi, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  let c : ℝ := (w ⬝ᵥ WithLp.ofLp y) / (w ⬝ᵥ w)
  refine ⟨c, ?_⟩
  let z : Fin 3 → ℝ := WithLp.ofLp y - c • w
  have hu₀_dot : WithLp.ofLp u₀ ⬝ᵥ WithLp.ofLp y = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hy₀
  have hu₁_dot : WithLp.ofLp u₁ ⬝ᵥ WithLp.ofLp y = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hy₁
  have hu₀_z : WithLp.ofLp u₀ ⬝ᵥ z = 0 := by
    dsimp only [z, w]; rw [dotProduct_sub, dotProduct_smul, hu₀_dot, dot_self_cross]; ring
  have hu₁_z : WithLp.ofLp u₁ ⬝ᵥ z = 0 := by
    dsimp only [z, w]; rw [dotProduct_sub, dotProduct_smul, hu₁_dot, dot_cross_self]; ring
  have hw_z : w ⬝ᵥ z = 0 := by
    dsimp only [z, c]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hw_dot_self.ne', sub_self]
  have hcross_z : w ⨯₃ z = 0 := by
    dsimp only [w]
    rw [cross_cross_eq_smul_sub_smul, hu₀_z, hu₁_z, zero_smul, zero_smul, sub_self]
  have hlag := cross_dot_cross w z w z
  rw [hcross_z, zero_dotProduct, dotProduct_comm z w, hw_z] at hlag
  have hz_dot : z ⬝ᵥ z = 0 :=
    (mul_eq_zero.mp (by linarith : (w ⬝ᵥ w) * (z ⬝ᵥ z) = 0)).resolve_left hw_dot_self.ne'
  have hz_zero : z = 0 := by
    have hsum : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := by rw [dotProduct_three] at hz_dot; linarith
    refine fin3_ext ?_ ?_ ?_ <;>
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)])
  exact WithLp.ofLp_injective 2 (sub_eq_zero.mp hz_zero)

private lemma exists_rat_cross_witness {y : ↥criticalSphere}
    (hy : y ∈ sphereOrthInter (padicDominantSphereSet 0) (padicDominantSphereSet 1)) :
    ∃ (c : ℝ) (v : Fin 3 → ℚ), c ≠ 0 ∧ y.1 = c • ratToEuclid v ∧
      ∀ i : Fin 3, i ≠ 2 → padicNorm 7 (v i) < padicNorm 7 (v 2) := by
  obtain ⟨x₀, ⟨p, hxp, hp⟩, x₁, ⟨q, hxq, hq⟩, hd₀, hd₁⟩ := hy
  let v : Fin 3 → ℚ := crossProduct p q
  have hv_dom := crossProduct_dominant_two hp hq
  have hv2_ne : v 2 ≠ 0 := fun h0 ↦ by
    have hlt : padicNorm 7 (v 0) < padicNorm 7 (v 2) := hv_dom 0 (by decide)
    have hnn := padicNorm.nonneg (p := 7) (v 0)
    rw [h0, padicNorm.zero] at hlt; linarith
  have hcross_eq : WithLp.ofLp (ratToEuclid p) ⨯₃ WithLp.ofLp (ratToEuclid q) =
      WithLp.ofLp (ratToEuclid v) := by
    refine fin3_ext ?_ ?_ ?_ <;> simp [ratToEuclid, v, cross_apply]
  have hcross_ne : WithLp.ofLp (ratToEuclid p) ⨯₃ WithLp.ofLp (ratToEuclid q) ≠ 0 := by
    intro h0; have h2 := congr_fun h0 2; rw [hcross_eq] at h2
    simp only [ratToEuclid, WithLp.ofLp_toLp, Pi.zero_apply, Rat.cast_eq_zero] at h2
    exact hv2_ne h2
  have horth₀ : ⟪ratToEuclid p, y.1⟫_ℝ = 0 := by
    rw [← hxp]; exact (criticalSphere_dist_eq_one_iff_inner_eq_zero x₀.2 y.2).mp hd₀
  have horth₁ : ⟪ratToEuclid q, y.1⟫_ℝ = 0 := by
    rw [← hxq]; exact (criticalSphere_dist_eq_one_iff_inner_eq_zero x₁.2 y.2).mp hd₁
  obtain ⟨c, hc_eq⟩ := eq_smul_cross_of_orth hcross_ne horth₀ horth₁
  have hc_eq' : y.1 = c • ratToEuclid v := by rwa [hcross_eq, WithLp.toLp_ofLp] at hc_eq
  refine ⟨c, v, ?_, hc_eq', hv_dom⟩
  intro hc0; have hn := norm_eq_criticalRadius y.2
  rw [hc_eq', hc0, zero_smul, norm_zero] at hn; linarith [criticalRadius_pos]

/-- `sphereOrthInter (padicDominantSphereSet 0) (padicDominantSphereSet 1)` is
unit-distance-free. -/
theorem unitDistFree_sphereOrthInter {y₁ y₂ : ↥criticalSphere}
    (hy₁ : y₁ ∈ sphereOrthInter (padicDominantSphereSet 0) (padicDominantSphereSet 1))
    (hy₂ : y₂ ∈ sphereOrthInter (padicDominantSphereSet 0) (padicDominantSphereSet 1)) :
    Dist.dist y₁ y₂ ≠ 1 := by
  obtain ⟨c₁, v₁, hc₁, hy₁_eq, hv₁⟩ := exists_rat_cross_witness hy₁
  obtain ⟨c₂, v₂, hc₂, hy₂_eq, hv₂⟩ := exists_rat_cross_witness hy₂
  intro hd
  have horth : ⟪y₁.1, y₂.1⟫_ℝ = 0 :=
    (criticalSphere_dist_eq_one_iff_inner_eq_zero y₁.2 y₂.2).mp hd
  rw [hy₁_eq, hy₂_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_ratToEuclid] at horth
  rcases mul_eq_zero.mp horth with hc₁0 | horth
  · exact hc₁ hc₁0
  · rcases mul_eq_zero.mp horth with hc₂0 | hdot
    · exact hc₂ hc₂0
    · exact padic_dot_ne_zero_of_dominant hv₁ hv₂ (by exact_mod_cast hdot)

private noncomputable def euclidCross (a b : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b)

private lemma norm_euclidCross_sq (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  dsimp only [euclidCross]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : ∀ u : EuclideanSpace ℝ (Fin 3),
      ∑ i : Fin 3, (u i) ^ 2 = WithLp.ofLp u ⬝ᵥ WithLp.ofLp u := by
    intro u; rw [Fin.sum_univ_three, dotProduct_three]; ring
  rw [h1, h1, h1]
  simpa [sq, dotProduct_comm] using
    cross_dot_cross (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp a) (WithLp.ofLp b)

private lemma norm_euclidCross_le (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hsq : ‖euclidCross a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [norm_euclidCross_sq]; nlinarith [sq_nonneg ⟪a, b⟫_ℝ]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma norm_radius_scale_sub_le {c c₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hr : 0 < r) (hc : 0 < ‖c‖) (hc₀ : 0 < ‖c₀‖) :
    ‖(r / ‖c‖) • c - (r / ‖c₀‖) • c₀‖ ≤ 2 * (r / ‖c‖) * ‖c - c₀‖ := by
  have hscalar : r / ‖c‖ - r / ‖c₀‖ = r * (‖c₀‖ - ‖c‖) / (‖c‖ * ‖c₀‖) := by
    field_simp [hc.ne', hc₀.ne']
  have hsub : (r / ‖c‖) • c - (r / ‖c₀‖) • c₀ =
      (r / ‖c‖) • (c - c₀) + (r * (‖c₀‖ - ‖c‖) / (‖c‖ * ‖c₀‖)) • c₀ := by
    rw [← hscalar, smul_sub, sub_smul]; abel
  have hterm2 : ‖(r * (‖c₀‖ - ‖c‖) / (‖c‖ * ‖c₀‖)) • c₀‖ ≤ (r / ‖c‖) * ‖c - c₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_of_pos hr, abs_of_pos hc, abs_of_pos hc₀]
    have hcancel : r * |‖c₀‖ - ‖c‖| / (‖c‖ * ‖c₀‖) * ‖c₀‖ = (r / ‖c‖) * |‖c₀‖ - ‖c‖| := by
      field_simp [hc.ne', hc₀.ne']
    rw [hcancel]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hr.le hc.le)
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le c c₀
  rw [hsub]
  calc ‖(r / ‖c‖) • (c - c₀) + (r * (‖c₀‖ - ‖c‖) / (‖c‖ * ‖c₀‖)) • c₀‖
      ≤ ‖(r / ‖c‖) • (c - c₀)‖ + ‖(r * (‖c₀‖ - ‖c‖) / (‖c‖ * ‖c₀‖)) • c₀‖ := norm_add_le _ _
    _ ≤ (r / ‖c‖) * ‖c - c₀‖ + (r / ‖c‖) * ‖c - c₀‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hc)]
        exact add_le_add le_rfl hterm2
    _ = 2 * (r / ‖c‖) * ‖c - c₀‖ := by ring

/-- `sphereOrthInter (padicDominantSphereSet 0) (padicDominantSphereSet 1)` is everywhere dense
in `↥criticalSphere`. -/
theorem dense_sphereOrthInter :
    Dense (sphereOrthInter (padicDominantSphereSet 0) (padicDominantSphereSet 1)) := by
  refine Metric.dense_iff.mpr fun y ε hε ↦ ?_
  obtain ⟨z₀, hz₀_mem, hz₀_orth⟩ := exists_orth_on_criticalSphere y.1
  have hc₀_norm : ‖euclidCross y.1 z₀‖ = 1 / 2 := by
    have hsq : ‖euclidCross y.1 z₀‖ ^ 2 = (1 / 2) ^ 2 := by
      rw [norm_euclidCross_sq, norm_eq_criticalRadius y.2, norm_eq_criticalRadius hz₀_mem,
        criticalRadius_sq, hz₀_orth]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  let z₁ : EuclideanSpace ℝ (Fin 3) := (2 * criticalRadius) • euclidCross y.1 z₀
  have hz₁_mem : z₁ ∈ criticalSphere := by
    rw [mem_criticalSphere_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos two_pos criticalRadius_pos), hc₀_norm]; ring
  let c₀ : EuclideanSpace ℝ (Fin 3) := euclidCross z₀ z₁
  have hc₀_eq : c₀ = criticalRadius • y.1 := by
    have hvec : WithLp.ofLp z₀ ⨯₃ (WithLp.ofLp y.1 ⨯₃ WithLp.ofLp z₀) =
        (1 / 2 : ℝ) • WithLp.ofLp y.1 := by
      rw [cross_cross_eq_smul_sub_smul']
      have hzz : WithLp.ofLp z₀ ⬝ᵥ WithLp.ofLp z₀ = 1 / 2 := by
        have h := inner_self_eq_half_of_mem_criticalSphere hz₀_mem
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
      have hyz : WithLp.ofLp y.1 ⬝ᵥ WithLp.ofLp z₀ = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hz₀_orth
      rw [hzz, hyz, zero_smul, sub_zero]
    ext i
    simp only [c₀, z₁, euclidCross, WithLp.ofLp_toLp, WithLp.ofLp_smul]
    rw [map_smul, hvec, smul_smul, show (2 * criticalRadius) * (1 / 2 : ℝ) = criticalRadius by ring]
  have hc₀_norm' : ‖c₀‖ = 1 / 2 := by
    rw [hc₀_eq, norm_smul, Real.norm_eq_abs, abs_of_pos criticalRadius_pos,
      norm_eq_criticalRadius y.2, ← sq, criticalRadius_sq]
  let δ : ℝ := min (1 / (8 * criticalRadius)) (ε / 8)
  have hδ : 0 < δ :=
    lt_min (div_pos one_pos (mul_pos (by norm_num) criticalRadius_pos)) (by positivity)
  obtain ⟨x₀, hx₀_ball, hx₀_mem⟩ :=
    dense_padicDominantSphereSet_zero.inter_open_nonempty
      (Metric.ball ⟨z₀, hz₀_mem⟩ δ) Metric.isOpen_ball ⟨⟨z₀, hz₀_mem⟩, Metric.mem_ball_self hδ⟩
  obtain ⟨x₁, hx₁_ball, hx₁_mem⟩ :=
    dense_padicDominantSphereSet_one.inter_open_nonempty
      (Metric.ball ⟨z₁, hz₁_mem⟩ δ) Metric.isOpen_ball ⟨⟨z₁, hz₁_mem⟩, Metric.mem_ball_self hδ⟩
  have hx₀_dist : ‖x₀.1 - z₀‖ < δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hx₀_ball; exact hx₀_ball
  have hx₁_dist : ‖x₁.1 - z₁‖ < δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hx₁_ball; exact hx₁_ball
  let c : EuclideanSpace ℝ (Fin 3) := euclidCross x₀.1 x₁.1
  have hcc₀_sub : c - c₀ = euclidCross (x₀.1 - z₀) x₁.1 + euclidCross z₀ (x₁.1 - z₁) := by
    apply WithLp.ofLp_injective 2
    dsimp only [c, c₀, euclidCross]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add]
    rw [map_sub, LinearMap.sub_apply, map_sub]; abel
  have hcc₀_lt : ‖c - c₀‖ < 2 * criticalRadius * δ := by
    have hle : ‖c - c₀‖ ≤ criticalRadius * (‖x₀.1 - z₀‖ + ‖x₁.1 - z₁‖) := by
      rw [hcc₀_sub]
      calc ‖euclidCross (x₀.1 - z₀) x₁.1 + euclidCross z₀ (x₁.1 - z₁)‖
          ≤ ‖euclidCross (x₀.1 - z₀) x₁.1‖ + ‖euclidCross z₀ (x₁.1 - z₁)‖ := norm_add_le _ _
        _ ≤ ‖x₀.1 - z₀‖ * ‖x₁.1‖ + ‖z₀‖ * ‖x₁.1 - z₁‖ :=
            add_le_add (norm_euclidCross_le _ _) (norm_euclidCross_le _ _)
        _ = criticalRadius * (‖x₀.1 - z₀‖ + ‖x₁.1 - z₁‖) := by
            rw [norm_eq_criticalRadius x₁.2, norm_eq_criticalRadius hz₀_mem]; ring
    calc ‖c - c₀‖ ≤ criticalRadius * (‖x₀.1 - z₀‖ + ‖x₁.1 - z₁‖) := hle
      _ < criticalRadius * (δ + δ) :=
          mul_lt_mul_of_pos_left (add_lt_add hx₀_dist hx₁_dist) criticalRadius_pos
      _ = 2 * criticalRadius * δ := by ring
  have hc_gt : 1 / 4 < ‖c‖ := by
    have h1 : 2 * criticalRadius * δ ≤ 1 / 4 := by
      have hmul : 2 * criticalRadius * δ ≤ 2 * criticalRadius * (1 / (8 * criticalRadius)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [criticalRadius_pos])
      have heq : 2 * criticalRadius * (1 / (8 * criticalRadius)) = 1 / 4 := by
        field_simp [criticalRadius_pos.ne']; ring
      linarith
    have h2 : ‖c₀‖ - ‖c‖ ≤ ‖c - c₀‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le c₀ c
    linarith
  have hc_pos : 0 < ‖c‖ := by linarith
  let wVec : EuclideanSpace ℝ (Fin 3) := (criticalRadius / ‖c‖) • c
  have hw_mem : wVec ∈ criticalSphere := by
    rw [mem_criticalSphere_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos criticalRadius_pos hc_pos)]
    exact div_mul_cancel₀ _ hc_pos.ne'
  have hw_orth₀ : Dist.dist x₀ ⟨wVec, hw_mem⟩ = 1 := by
    change Dist.dist x₀.1 wVec = 1
    rw [criticalSphere_dist_eq_one_iff_inner_eq_zero x₀.2 hw_mem]
    simp only [wVec, c, euclidCross, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    have hdot : WithLp.ofLp x₀.1 ⨯₃ WithLp.ofLp x₁.1 ⬝ᵥ star (WithLp.ofLp x₀.1) = 0 := by
      rw [star_trivial, dotProduct_comm]; exact dot_self_cross _ _
    rw [hdot, mul_zero]
  have hw_orth₁ : Dist.dist x₁ ⟨wVec, hw_mem⟩ = 1 := by
    change Dist.dist x₁.1 wVec = 1
    rw [criticalSphere_dist_eq_one_iff_inner_eq_zero x₁.2 hw_mem]
    simp only [wVec, c, euclidCross, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    have hdot : WithLp.ofLp x₀.1 ⨯₃ WithLp.ofLp x₁.1 ⬝ᵥ star (WithLp.ofLp x₁.1) = 0 := by
      rw [star_trivial, dotProduct_comm]; exact dot_cross_self _ _
    rw [hdot, mul_zero]
  refine ⟨⟨wVec, hw_mem⟩, ?_, ⟨x₀, hx₀_mem, x₁, hx₁_mem, hw_orth₀, hw_orth₁⟩⟩
  rw [Metric.mem_ball]; change ‖wVec - y.1‖ < ε
  have hy_eq : y.1 = (criticalRadius / ‖c₀‖) • c₀ := by
    rw [hc₀_norm', hc₀_eq, smul_smul]
    have hcoeff : criticalRadius / (1 / 2 : ℝ) * criticalRadius = 1 := by
      have : criticalRadius / (1 / 2 : ℝ) * criticalRadius = 2 * criticalRadius ^ 2 := by ring
      rw [this, criticalRadius_sq]; norm_num
    rw [hcoeff, one_smul]
  have hratio : criticalRadius / ‖c‖ < 4 * criticalRadius := by
    rw [div_lt_iff₀ hc_pos]; nlinarith [criticalRadius_pos]
  calc ‖wVec - y.1‖
      ≤ 2 * (criticalRadius / ‖c‖) * ‖c - c₀‖ := by
        rw [hy_eq]; exact norm_radius_scale_sub_le criticalRadius_pos hc_pos (by linarith)
    _ ≤ 2 * (4 * criticalRadius) * ‖c - c₀‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio.le zero_le_two)
          (norm_nonneg _)
    _ < 2 * (4 * criticalRadius) * (2 * criticalRadius * δ) :=
        mul_lt_mul_of_pos_left hcc₀_lt (mul_pos two_pos (mul_pos (by norm_num) criticalRadius_pos))
    _ = 8 * δ := by
        have : 2 * (4 * criticalRadius) * (2 * criticalRadius * δ) =
            16 * criticalRadius ^ 2 * δ := by ring
        rw [this, criticalRadius_sq]; ring
    _ ≤ ε := by linarith [min_le_right (1 / (8 * criticalRadius)) (ε / 8)]

private noncomputable def sphereShiftedLayer (A Y : Set ↥criticalSphere) : Set ↥criticalSphere :=
  Y ∪ (A \ ⋃ x ∈ Y, unitSphereAt x)

private lemma dense_sphereShiftedLayer (A : Set ↥criticalSphere) {Y : Set ↥criticalSphere}
    (hY : Dense Y) : Dense (sphereShiftedLayer A Y) :=
  hY.mono Set.subset_union_left

private lemma unitDistFree_sphereShiftedLayer {A Y : Set ↥criticalSphere}
    (hA : ∀ ⦃x y : ↥criticalSphere⦄, x ∈ A → y ∈ A → Dist.dist x y ≠ 1)
    (hY : ∀ ⦃x y : ↥criticalSphere⦄, x ∈ Y → y ∈ Y → Dist.dist x y ≠ 1)
    {u v : ↥criticalSphere} (hu : u ∈ sphereShiftedLayer A Y) (hv : v ∈ sphereShiftedLayer A Y) :
    Dist.dist u v ≠ 1 := by
  dsimp only [sphereShiftedLayer] at hu hv
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_iUnion, mem_unitSphereAt_iff, not_exists]
    at hu hv
  rcases hu with huY | ⟨huA, huN⟩ <;> rcases hv with hvY | ⟨hvA, hvN⟩
  · exact hY huY hvY
  · exact hvN u huY
  · intro hd; rw [_root_.dist_comm] at hd; exact huN v hvY hd
  · exact hA huA hvA

/-- Claim 1 (`main.tex:127-139`): the sphere $S^2_{r_0}$ of radius $r_0 = \sqrt{2} / 2$ satisfies
$\chi_{\mathrm{ed}}(S^2_{r_0}) \le 9$. -/
theorem denseUnitChromaticNumber_criticalSphere_le_nine :
    denseUnitChromaticNumber ↥criticalSphere ≤ 9 := by
  let Q : Fin 2 → Set ↥criticalSphere :=
    fun j ↦ if j = 0 then padicDominantSphereSet 0 else padicDominantSphereSet 1
  have hQ_dense : ∀ j : Fin 2, Dense (Q j) := by
    intro j; fin_cases j
    · exact dense_padicDominantSphereSet_zero
    · exact dense_padicDominantSphereSet_one
  have hQ_free : ∀ j : Fin 2, ∀ ⦃x y : ↥criticalSphere⦄,
      x ∈ Q j → y ∈ Q j → Dist.dist x y ≠ 1 := by
    intro j x y hx hy; fin_cases j
    · exact unitDistFree_padicDominantSphereSet 0 hx hy
    · exact unitDistFree_padicDominantSphereSet 1 hx hy
  let A : Fin 4 → Set ↥criticalSphere := fun i ↦ colorClass octahedralFourColoring i
  have hA_free : ∀ i : Fin 4, ∀ ⦃x y : ↥criticalSphere⦄,
      x ∈ A i → y ∈ A i → Dist.dist x y ≠ 1 := by
    intro i x y hx hy hd
    rw [mem_colorClass_iff] at hx hy
    exact isProperUnitColoring_octahedralFourColoring hd (hx.trans hy.symm)
  let B : Fin (4 * 2 + 1) → Set ↥criticalSphere :=
    Fin.lastCases (sphereOrthInter (Q 0) (Q 1)) fun idx ↦
      let ij := finProdFinEquiv.symm idx
      sphereShiftedLayer (A ij.1) (Q ij.2)
  have hcov : ⋃ m : Fin (4 * 2 + 1), B m = Set.univ := by
    ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    by_cases hy : (∃ x₀ ∈ Q 0, Dist.dist x₀ y = 1) ∧ (∃ x₁ ∈ Q 1, Dist.dist x₁ y = 1)
    · obtain ⟨⟨x₀, hx₀, hd₀⟩, ⟨x₁, hx₁, hd₁⟩⟩ := hy
      refine Set.mem_iUnion.mpr ⟨Fin.last (4 * 2), ?_⟩
      simpa [B] using ⟨x₀, hx₀, x₁, hx₁, hd₀, hd₁⟩
    · have hj_ex : ∃ j : Fin 2, ∀ x ∈ Q j, Dist.dist x y ≠ 1 := by
        by_cases h0 : ∃ x₀ ∈ Q 0, Dist.dist x₀ y = 1
        · exact ⟨1, fun x₁ hx₁ hd₁ ↦ hy ⟨h0, ⟨x₁, hx₁, hd₁⟩⟩⟩
        · exact ⟨0, fun x₀ hx₀ hd₀ ↦ h0 ⟨x₀, hx₀, hd₀⟩⟩
      obtain ⟨j, hj⟩ := hj_ex
      let idx : Fin (4 * 2) := finProdFinEquiv (octahedralFourColoring y, j)
      refine Set.mem_iUnion.mpr ⟨idx.castSucc, ?_⟩
      simp only [B, Fin.lastCases_castSucc, idx, Equiv.symm_apply_apply]
      refine Or.inr ⟨mem_colorClass_iff.mpr rfl, ?_⟩
      simp only [Set.mem_iUnion, mem_unitSphereAt_iff, not_exists]
      exact fun x hx hd ↦ hj x hx hd
  have hdense : ∀ m : Fin (4 * 2 + 1), Dense (B m) := by
    intro m
    refine Fin.lastCases ?_ (fun idx ↦ ?_) m
    · simp only [B, Fin.lastCases_last]
      exact dense_sphereOrthInter
    · simpa [B] using dense_sphereShiftedLayer _ (hQ_dense (finProdFinEquiv.symm idx).2)
  have hfree : ∀ m : Fin (4 * 2 + 1), ∀ ⦃x y : ↥criticalSphere⦄,
      x ∈ B m → y ∈ B m → Dist.dist x y ≠ 1 := by
    intro m
    refine Fin.lastCases ?_ (fun idx ↦ ?_) m
    · simp only [B, Fin.lastCases_last]
      exact fun _ _ hu hv ↦ unitDistFree_sphereOrthInter hu hv
    · simp only [B, Fin.lastCases_castSucc]
      exact fun _ _ hu hv ↦ unitDistFree_sphereShiftedLayer
        (hA_free (finProdFinEquiv.symm idx).1) (hQ_free (finProdFinEquiv.symm idx).2) hu hv
  have hle := denseUnitChromaticNumber_le_of_dense_cover
    (fun _ hUo hUne ↦ isOpen_infinite_criticalSphere hUo hUne) B hcov hdense hfree
  simpa using hle

end SphereOrthInterAndClaim1

end Papers.arxiv_2607_19946
