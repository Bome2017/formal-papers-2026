module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Hiyoshi, "Continuity of the magnitude
   for finite metric spaces with nonnegative weightings", arXiv:2608.30365,
   https://arxiv.org/abs/2608.30365. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricMagnitude.PositiveDefinite
public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2608_30365.Defs

/-!
# Continuity of Magnitude on Finite Metric Spaces with Nonnegative Weightings

Formalization under standard Lean axioms of the continuity and non-Lipschitz results for
unit-scale metric magnitude on $\mathrm{FMet}_{\ge 0}$ from Yuki Hiyoshi, *Continuity of the
magnitude for finite metric spaces with nonnegative weightings* (`arXiv:2608.30365`):

* Exponential Gromov--Hausdorff ratio bounds for magnitudes of nonempty finite metric spaces with
  nonnegative weightings (`mag_ratio_bounds`, `fMetNonneg_mag_ratio_bounds`).
* Global $2$-Lipschitz continuity of $\log \mathrm{Mag}$ on $\mathrm{FMet}_{\ge 0}$
  (`abs_log_mag_sub_le`, `lipschitzWith_log_mag`, `exists_lipschitzWith_log_mag`).
* Quantitative local increment bound and local Lipschitz continuity of $\mathrm{Mag}$ on
  $\mathrm{FMet}_{\ge 0}$ (`abs_mag_sub_le`, `locallyLipschitz_mag`).
* Failure of global Lipschitz continuity of $\mathrm{Mag}$ on $\mathrm{FMet}_{\ge 0}$ via the
  one-point space `OnePoint` and the scaled complete graphs $(\log(n - 1)) K_n$ for $n \ge 3$
  (`OnePoint`, `onePointFMet`, `ScaledComplete`, `scaledCompleteFMet`,
  `ghDist_onePoint_scaledComplete`, `tendsto_ratio_onePoint_scaledComplete`,
  `not_lipschitzWith_mag`, `not_global_lipschitz_mag`).

## Main declarations

* `mag_ratio_bounds`, `fMetNonneg_mag_ratio_bounds`.
* `abs_log_mag_sub_le`, `lipschitzWith_log_mag`, `exists_lipschitzWith_log_mag`.
* `abs_mag_sub_le`, `locallyLipschitz_mag`.
* `OnePoint`, `instDecidableEqOnePoint`, `instFintypeOnePoint`, `instNonemptyOnePoint`,
  `instMetricSpaceOnePoint`, `onePoint_hasNonnegWeighting`, `onePointFMet`, `onePointFMet_mag`.
* `completeGraph_connected`, `log_nat_sub_one_pos`, `ScaledComplete`, `scaledComplete_dist_eq`,
  `scaledComplete_hasNonnegWeighting`, `scaledCompleteFMet`, `scaledCompleteFMet_mag`,
  `abs_mag_onePoint_sub_scaledComplete`, `ghDist_onePoint_scaledComplete`,
  `ratio_onePoint_scaledComplete`, `tendsto_ratio_onePoint_scaledComplete`,
  `not_lipschitzWith_mag`, `not_global_lipschitz_mag`.

## Source correspondence

* Formalizes the exponential magnitude ratio bound, the global Lipschitz continuity of
  $\log \mathrm{Mag}$, the local Lipschitz continuity of $\mathrm{Mag}$, and the scaled complete
  graph counterexample to global Lipschitz continuity of $\mathrm{Mag}$ from `arXiv:2608.30365`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_30365

open PaperLib

/-! ### Exponential Gromov--Hausdorff ratio bounds for magnitude -/

section RatioBounds

private lemma exp_neg_one_rpow_eq {X : Type*} [PseudoMetricSpace X] (x y : X) :
    (Real.exp (-1)) ^ dist x y = Real.exp (-dist x y) := by
  rw [← Real.exp_mul, neg_one_mul]

/-- For any two nonempty finite metric spaces `X` and `Y` admitting nonnegative unit-scale
weightings, the ratio of their magnitudes is bounded between `exp (-2 * ghDist X Y)` and
`exp (2 * ghDist X Y)`. -/
theorem mag_ratio_bounds
    {X Y : Type*} [MetricSpace X] [Fintype X] [Nonempty X]
    [MetricSpace Y] [Fintype Y] [Nonempty Y]
    (hX : Metric.HasNonnegWeighting (Finset.univ : Finset X))
    (hY : Metric.HasNonnegWeighting (Finset.univ : Finset Y)) :
    Real.exp (-2 * GromovHausdorff.ghDist X Y) ≤
      Metric.finiteMag (Finset.univ : Finset X) /
        Metric.finiteMag (Finset.univ : Finset Y) ∧
    Metric.finiteMag (Finset.univ : Finset X) /
        Metric.finiteMag (Finset.univ : Finset Y) ≤
      Real.exp (2 * GromovHausdorff.ghDist X Y) := by
  classical
  obtain ⟨wX, hwX0, hwX⟩ := Metric.hasNonnegWeighting_univ_iff.mp hX
  obtain ⟨wY, hwY0, hwY⟩ := Metric.hasNonnegWeighting_univ_iff.mp hY
  have hwX_sum : ∀ x : X, ∑ x' : X, Real.exp (-dist x x') * wX x' = 1 := by
    intro x
    have hx := congrFun (MagnitudeHomology.isWeightingVector_iff.mp hwX) x
    simpa only [Matrix.mulVec, dotProduct, MagnitudeHomology.similarityMatrix_apply,
      exp_neg_one_rpow_eq, Pi.one_apply] using hx
  have hwY_sum : ∀ y : Y, ∑ y' : Y, Real.exp (-dist y y') * wY y' = 1 := by
    intro y
    have hy := congrFun (MagnitudeHomology.isWeightingVector_iff.mp hwY) y
    simpa only [Matrix.mulVec, dotProduct, MagnitudeHomology.similarityMatrix_apply,
      exp_neg_one_rpow_eq, Pi.one_apply] using hy
  have hmagX : Metric.finiteMag (Finset.univ : Finset X) = ∑ x : X, wX x :=
    Metric.finiteMag_univ_eq_sum hwX
  have hmagY : Metric.finiteMag (Finset.univ : Finset Y) = ∑ y : Y, wY y :=
    Metric.finiteMag_univ_eq_sum hwY
  have hmagY_pos : 0 < Metric.finiteMag (Finset.univ : Finset Y) :=
    zero_lt_one.trans_le (Metric.one_le_finiteMag_of_hasNonnegWeighting Finset.univ_nonempty hY)
  set d : ℝ := GromovHausdorff.ghDist X Y
  let ιX := GromovHausdorff.optimalGHInjl X Y
  let ιY := GromovHausdorff.optimalGHInjr X Y
  have hιX : Isometry ιX := GromovHausdorff.isometry_optimalGHInjl X Y
  have hιY : Isometry ιY := GromovHausdorff.isometry_optimalGHInjr X Y
  have hcorr := GromovHausdorff.isCorrespondence_optimalCorrespondence X Y
  let f : X → Y := fun x ↦ (hcorr.exists_right x).choose
  have hf : ∀ x : X, dist (ιX x) (ιY (f x)) ≤ d := fun x ↦
    (GromovHausdorff.mem_optimalCorrespondence_iff).mp (hcorr.exists_right x).choose_spec
  let g : Y → X := fun y ↦ (hcorr.exists_left y).choose
  have hg : ∀ y : Y, dist (ιX (g y)) (ιY y) ≤ d := fun y ↦
    (GromovHausdorff.mem_optimalCorrespondence_iff).mp (hcorr.exists_left y).choose_spec
  have hdist_upper : ∀ (x : X) (y : Y), dist y (f x) ≤ dist (g y) x + 2 * d := by
    intro x y
    have htri : dist (ιY y) (ιY (f x)) ≤
        dist (ιY y) (ιX (g y)) + dist (ιX (g y)) (ιX x) + dist (ιX x) (ιY (f x)) :=
      dist_triangle4 _ _ _ _
    rw [hιY.dist_eq y (f x), hιX.dist_eq (g y) x, dist_comm (ιY y) (ιX (g y))] at htri
    linarith [hg y, hf x]
  have hdist_lower : ∀ (x : X) (y : Y), dist (g y) x ≤ dist y (f x) + 2 * d := by
    intro x y
    have htri : dist (ιX (g y)) (ιX x) ≤
        dist (ιX (g y)) (ιY y) + dist (ιY y) (ιY (f x)) + dist (ιY (f x)) (ιX x) :=
      dist_triangle4 _ _ _ _
    rw [hιX.dist_eq (g y) x, hιY.dist_eq y (f x), dist_comm (ιY (f x)) (ιX x)] at htri
    linarith [hg y, hf x]
  have hexp_lower : ∀ (x : X) (y : Y),
      Real.exp (-2 * d) * (Real.exp (-dist (g y) x) * wX x * wY y) ≤
        Real.exp (-dist y (f x)) * wX x * wY y := by
    intro x y
    have hexp : Real.exp (-2 * d) * Real.exp (-dist (g y) x) ≤ Real.exp (-dist y (f x)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hdist_upper x y])
    have hwxy : 0 ≤ wX x * wY y := mul_nonneg (hwX0 x) (hwY0 y)
    calc
      Real.exp (-2 * d) * (Real.exp (-dist (g y) x) * wX x * wY y)
          = (Real.exp (-2 * d) * Real.exp (-dist (g y) x)) * (wX x * wY y) := by ring
      _ ≤ Real.exp (-dist y (f x)) * (wX x * wY y) :=
            mul_le_mul_of_nonneg_right hexp hwxy
      _ = Real.exp (-dist y (f x)) * wX x * wY y := by ring
  have hexp_upper : ∀ (x : X) (y : Y),
      Real.exp (-dist y (f x)) * wX x * wY y ≤
        Real.exp (2 * d) * (Real.exp (-dist (g y) x) * wX x * wY y) := by
    intro x y
    have hexp : Real.exp (-dist y (f x)) ≤ Real.exp (2 * d) * Real.exp (-dist (g y) x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hdist_lower x y])
    have hwxy : 0 ≤ wX x * wY y := mul_nonneg (hwX0 x) (hwY0 y)
    calc
      Real.exp (-dist y (f x)) * wX x * wY y
          = Real.exp (-dist y (f x)) * (wX x * wY y) := by ring
      _ ≤ (Real.exp (2 * d) * Real.exp (-dist (g y) x)) * (wX x * wY y) :=
            mul_le_mul_of_nonneg_right hexp hwxy
      _ = Real.exp (2 * d) * (Real.exp (-dist (g y) x) * wX x * wY y) := by ring
  have hmid_eq :
      (∑ x : X, ∑ y : Y, Real.exp (-dist y (f x)) * wX x * wY y) =
        Metric.finiteMag (Finset.univ : Finset X) := by
    rw [hmagX]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc
      (∑ y : Y, Real.exp (-dist y (f x)) * wX x * wY y)
          = ∑ y : Y, wX x * (Real.exp (-dist (f x) y) * wY y) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [dist_comm y (f x)]
              ring
      _ = wX x * ∑ y : Y, Real.exp (-dist (f x) y) * wY y := by
            rw [← Finset.mul_sum]
      _ = wX x := by rw [hwY_sum (f x), mul_one]
  have houter_eq : ∀ c : ℝ,
      (∑ x : X, ∑ y : Y, c * (Real.exp (-dist (g y) x) * wX x * wY y)) =
        c * Metric.finiteMag (Finset.univ : Finset Y) := by
    intro c
    rw [hmagY]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc
      (∑ x : X, Real.exp (-dist (g y) x) * wX x * wY y)
          = (∑ x : X, Real.exp (-dist (g y) x) * wX x) * wY y := by
              rw [Finset.sum_mul]
      _ = wY y := by rw [hwX_sum (g y), one_mul]
  have hsum_lower :
      Real.exp (-2 * d) * Metric.finiteMag (Finset.univ : Finset Y) ≤
        Metric.finiteMag (Finset.univ : Finset X) := by
    rw [← houter_eq (Real.exp (-2 * d)), ← hmid_eq]
    exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hexp_lower x y
  have hsum_upper :
      Metric.finiteMag (Finset.univ : Finset X) ≤
        Real.exp (2 * d) * Metric.finiteMag (Finset.univ : Finset Y) := by
    rw [← hmid_eq, ← houter_eq (Real.exp (2 * d))]
    exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hexp_upper x y
  exact ⟨(le_div_iff₀ hmagY_pos).mpr hsum_lower, (div_le_iff₀ hmagY_pos).mpr hsum_upper⟩

/-- For any `X, Y : FMetNonneg`, the magnitude ratio `X.mag / Y.mag` is bounded between
`exp (-2 * dist X Y)` and `exp (2 * dist X Y)`. -/
theorem fMetNonneg_mag_ratio_bounds (X Y : FMetNonneg) :
    Real.exp (-2 * dist X Y) ≤ X.mag / Y.mag ∧
    X.mag / Y.mag ≤ Real.exp (2 * dist X Y) := by
  let _ : Finite X.1.Rep := X.2.1
  let _ : Fintype X.1.Rep := Fintype.ofFinite X.1.Rep
  let _ : Finite Y.1.Rep := Y.2.1
  let _ : Fintype Y.1.Rep := Fintype.ofFinite Y.1.Rep
  rw [dist_fMetNonneg_eq]
  exact mag_ratio_bounds X.2.2 Y.2.2

end RatioBounds

/-! ### Global Lipschitz continuity of `log ∘ mag` -/

section LogLipschitz

/-- For any `X, Y : FMetNonneg`, `|Real.log X.mag - Real.log Y.mag| ≤ 2 * dist X Y`. -/
theorem abs_log_mag_sub_le (X Y : FMetNonneg) :
    |Real.log X.mag - Real.log Y.mag| ≤ 2 * dist X Y := by
  have hX : 0 < X.mag := mag_pos X
  have hY : 0 < Y.mag := mag_pos Y
  obtain ⟨hlow, hupp⟩ := fMetNonneg_mag_ratio_bounds X Y
  have hlog_low : -2 * dist X Y ≤ Real.log X.mag - Real.log Y.mag := by
    have h1 := Real.log_le_log (Real.exp_pos (-2 * dist X Y)) hlow
    rwa [Real.log_exp, Real.log_div hX.ne' hY.ne'] at h1
  have hlog_upp : Real.log X.mag - Real.log Y.mag ≤ 2 * dist X Y := by
    have h1 := Real.log_le_log (div_pos hX hY) hupp
    rwa [Real.log_exp, Real.log_div hX.ne' hY.ne'] at h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The logarithmic magnitude map `X ↦ Real.log X.mag` on `FMetNonneg` is $2$-Lipschitz. -/
theorem lipschitzWith_log_mag :
    LipschitzWith 2 (fun X : FMetNonneg ↦ Real.log X.mag) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  rw [Real.dist_eq]
  exact_mod_cast abs_log_mag_sub_le X Y

/-- The logarithmic magnitude map `X ↦ Real.log X.mag` on `FMetNonneg` is globally Lipschitz
continuous. -/
theorem exists_lipschitzWith_log_mag :
    ∃ L : NNReal, LipschitzWith L (fun X : FMetNonneg ↦ Real.log X.mag) :=
  ⟨2, lipschitzWith_log_mag⟩

end LogLipschitz

/-! ### Local Lipschitz continuity of `mag` and failure of global Lipschitz continuity -/

section LocalLipschitzAndCounterexample

private lemma one_sub_exp_neg_le_exp_sub_one (t : ℝ) :
    1 - Real.exp (-t) ≤ Real.exp t - 1 := by
  have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
  have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

private lemma exp_sub_one_le_mul_exp (t : ℝ) :
    Real.exp t - 1 ≤ t * Real.exp t := by
  have h1 : 1 - Real.exp (-t) ≤ t := by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : (1 - Real.exp (-t)) * Real.exp t ≤ t * Real.exp t :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
  have h3 : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

/-- Quantitative increment bound for unit-scale magnitude on `FMetNonneg`:
`|X.mag - Y.mag| ≤ 2 * Y.mag * Real.exp (2 * dist X Y) * dist X Y`. -/
theorem abs_mag_sub_le (X Y : FMetNonneg) :
    |X.mag - Y.mag| ≤ 2 * Y.mag * Real.exp (2 * dist X Y) * dist X Y := by
  set d : ℝ := dist X Y
  have hY : 0 < Y.mag := mag_pos Y
  obtain ⟨hlow, hupp⟩ := fMetNonneg_mag_ratio_bounds X Y
  have hmul_low : Real.exp (-2 * d) * Y.mag ≤ X.mag := (le_div_iff₀ hY).mp hlow
  have hmul_upp : X.mag ≤ Real.exp (2 * d) * Y.mag := (div_le_iff₀ hY).mp hupp
  have hsym : 1 - Real.exp (-2 * d) ≤ Real.exp (2 * d) - 1 := by
    simpa only [neg_mul] using one_sub_exp_neg_le_exp_sub_one (2 * d)
  have habs1 : |X.mag - Y.mag| ≤ (Real.exp (2 * d) - 1) * Y.mag := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : (1 - Real.exp (-2 * d)) * Y.mag ≤ (Real.exp (2 * d) - 1) * Y.mag :=
        mul_le_mul_of_nonneg_right hsym hY.le
      linarith
    · linarith
  have hexp : Real.exp (2 * d) - 1 ≤ 2 * d * Real.exp (2 * d) :=
    exp_sub_one_le_mul_exp (2 * d)
  calc
    |X.mag - Y.mag| ≤ (Real.exp (2 * d) - 1) * Y.mag := habs1
    _ ≤ (2 * d * Real.exp (2 * d)) * Y.mag :=
          mul_le_mul_of_nonneg_right hexp hY.le
    _ = 2 * Y.mag * Real.exp (2 * d) * d := by ring

/-- The unit-scale magnitude function `X ↦ X.mag` on `FMetNonneg` is locally Lipschitz
continuous. -/
theorem locallyLipschitz_mag :
    LocallyLipschitz (fun X : FMetNonneg ↦ X.mag) := by
  intro X₀
  have hX₀ : 0 < X₀.mag := mag_pos X₀
  let K : NNReal := ⟨2 * (X₀.mag * Real.exp 2) * Real.exp 4, by positivity⟩
  refine ⟨K, Metric.ball X₀ 1, Metric.ball_mem_nhds X₀ zero_lt_one, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro X hX Y hY
  rw [Metric.mem_ball] at hX hY
  have hY_ratio : Y.mag / X₀.mag ≤ Real.exp (2 * dist Y X₀) :=
    (fMetNonneg_mag_ratio_bounds Y X₀).2
  have hY_le : Y.mag ≤ X₀.mag * Real.exp 2 := by
    have h1 : Y.mag ≤ Real.exp (2 * dist Y X₀) * X₀.mag := (div_le_iff₀ hX₀).mp hY_ratio
    have h2 : Real.exp (2 * dist Y X₀) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hd_le : dist X Y ≤ 2 := by
    have htri : dist X Y ≤ dist X X₀ + dist X₀ Y := dist_triangle X X₀ Y
    rw [dist_comm X₀ Y] at htri
    linarith
  have hexp_le : Real.exp (2 * dist X Y) ≤ Real.exp 4 :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.dist_eq]
  calc
    |X.mag - Y.mag| ≤ 2 * Y.mag * Real.exp (2 * dist X Y) * dist X Y :=
      abs_mag_sub_le X Y
    _ ≤ 2 * (X₀.mag * Real.exp 2) * Real.exp 4 * dist X Y := by
      gcongr
    _ = (K : ℝ) * dist X Y := rfl

/-- Singleton type used as the one-point metric space witness. -/
inductive OnePoint : Type
  | pt : OnePoint

/-- Decidable equality on `OnePoint`. -/
instance instDecidableEqOnePoint : DecidableEq OnePoint
  | .pt, .pt => isTrue rfl

/-- Finite type instance on `OnePoint`. -/
instance instFintypeOnePoint : Fintype OnePoint where
  elems := {.pt}
  complete x := by cases x; exact Finset.mem_singleton_self _

/-- Nonempty instance on `OnePoint`. -/
instance instNonemptyOnePoint : Nonempty OnePoint :=
  ⟨.pt⟩

/-- Metric space structure on `OnePoint` with identically zero distance. -/
instance instMetricSpaceOnePoint : MetricSpace OnePoint where
  dist _ _ := 0
  dist_self _ := rfl
  dist_comm _ _ := rfl
  dist_triangle _ _ _ := by norm_num
  eq_of_dist_eq_zero {x y} _ := by cases x; cases y; rfl

private lemma onePoint_isWeightingVector :
    MagnitudeHomology.IsWeightingVector (Real.exp (-1)) (fun _ : OnePoint ↦ (1 : ℝ)) := by
  rw [MagnitudeHomology.isWeightingVector_iff]
  ext x
  cases x
  change ∑ y ∈ ({OnePoint.pt} : Finset OnePoint),
      MagnitudeHomology.similarityMatrix OnePoint (Real.exp (-1)) OnePoint.pt y * (1 : ℝ) = 1
  rw [Finset.sum_singleton, MagnitudeHomology.similarityMatrix_apply]
  simp

/-- The one-point metric space `OnePoint` admits a nonnegative unit-scale weighting. -/
theorem onePoint_hasNonnegWeighting :
    Metric.HasNonnegWeighting (Finset.univ : Finset OnePoint) :=
  Metric.hasNonnegWeighting_univ_iff.mpr
    ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, onePoint_isWeightingVector⟩

/-- The one-point space as an element of `FMetNonneg`. -/
noncomputable def onePointFMet : FMetNonneg :=
  toFMetNonneg OnePoint onePoint_hasNonnegWeighting

/-- The unit-scale magnitude of `onePointFMet` equals `1`. -/
theorem onePointFMet_mag : onePointFMet.mag = 1 := by
  rw [onePointFMet, mag_toFMetNonneg, Metric.finiteMag_univ_eq_sum onePoint_isWeightingVector]
  change ∑ x ∈ ({OnePoint.pt} : Finset OnePoint), (1 : ℝ) = 1
  rw [Finset.sum_singleton]

/-- For every `n ≥ 3`, the complete graph on `Fin n` is connected. -/
theorem completeGraph_connected (n : ℕ) (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).Connected :=
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⟨SimpleGraph.preconnected_top⟩

/-- For every `n ≥ 3`, `Real.log ((n : ℝ) - 1)` is strictly positive. -/
theorem log_nat_sub_one_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < Real.log ((n : ℝ) - 1) := by
  refine Real.log_pos ?_
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  linarith

/-- Complete graph on `n` vertices scaled by `Real.log ((n : ℝ) - 1)` for `n ≥ 3`. -/
abbrev ScaledComplete (n : ℕ) (hn : 3 ≤ n) : Type :=
  ScaledGraph (⊤ : SimpleGraph (Fin n)) (Real.log ((n : ℝ) - 1))
    (log_nat_sub_one_pos n hn) (completeGraph_connected n hn)

/-- Distance formula on `ScaledComplete n hn`: `0` on the diagonal and `Real.log ((n : ℝ) - 1)`
between distinct vertices. -/
theorem scaledComplete_dist_eq (n : ℕ) (hn : 3 ≤ n) (u v : ScaledComplete n hn) :
    dist u v = if u = v then 0 else Real.log ((n : ℝ) - 1) := by
  rw [scaledGraph_dist_eq, SimpleGraph.dist_top]
  by_cases huv : u = v
  · subst huv
    simp
  · have hvv : u.vertex ≠ v.vertex := fun h ↦ huv (ScaledGraph.ext h)
    simp [huv, hvv]

private lemma scaledComplete_isWeightingVector (n : ℕ) (hn : 3 ≤ n) :
    MagnitudeHomology.IsWeightingVector (Real.exp (-1))
      (fun _ : ScaledComplete n hn ↦ (1 : ℝ) / 2) := by
  rw [MagnitudeHomology.isWeightingVector_iff]
  ext u
  change (∑ v : ScaledComplete n hn,
    MagnitudeHomology.similarityMatrix (ScaledComplete n hn) (Real.exp (-1)) u v *
      ((1 : ℝ) / 2)) = 1
  simp_rw [MagnitudeHomology.similarityMatrix_apply, exp_neg_one_rpow_eq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), dist_self, neg_zero, Real.exp_zero]
  have hsub : (n : ℝ) - 1 ≠ 0 := by
    have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hpos : 0 < (n : ℝ) - 1 := by
    have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hsum :
      (∑ v ∈ Finset.univ.erase u, Real.exp (-dist u v) * ((1 : ℝ) / 2)) =
        ((Finset.univ.erase u).card : ℝ) * (((n : ℝ) - 1)⁻¹ * ((1 : ℝ) / 2)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    rw [scaledComplete_dist_eq, ite_eq_right huv, Real.exp_neg, Real.exp_log hpos]
  have hcard : ((Finset.univ.erase u).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Fintype.card_congr (scaledGraphEquiv _ _ _ _), Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsum, hcard]
  field_simp
  ring

/-- For every `n ≥ 3`, `ScaledComplete n hn` admits a nonnegative unit-scale weighting (given by
constant weight `1 / 2`). -/
theorem scaledComplete_hasNonnegWeighting (n : ℕ) (hn : 3 ≤ n) :
    Metric.HasNonnegWeighting (Finset.univ : Finset (ScaledComplete n hn)) :=
  Metric.hasNonnegWeighting_univ_iff.mpr
    ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, scaledComplete_isWeightingVector n hn⟩

/-- The scaled complete graph `ScaledComplete n hn` as an element of `FMetNonneg`. -/
noncomputable def scaledCompleteFMet (n : ℕ) (hn : 3 ≤ n) : FMetNonneg :=
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  toFMetNonneg (ScaledComplete n hn) (scaledComplete_hasNonnegWeighting n hn)

/-- The unit-scale magnitude of `scaledCompleteFMet n hn` equals `(n : ℝ) / 2`. -/
theorem scaledCompleteFMet_mag (n : ℕ) (hn : 3 ≤ n) :
    (scaledCompleteFMet n hn).mag = (n : ℝ) / 2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [scaledCompleteFMet, mag_toFMetNonneg,
    Metric.finiteMag_univ_eq_sum (scaledComplete_isWeightingVector n hn),
    Finset.sum_const, Finset.card_univ, Fintype.card_congr (scaledGraphEquiv _ _ _ _),
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Magnitude difference between `onePointFMet` and `scaledCompleteFMet n hn`. -/
theorem abs_mag_onePoint_sub_scaledComplete (n : ℕ) (hn : 3 ≤ n) :
    |onePointFMet.mag - (scaledCompleteFMet n hn).mag| = (n : ℝ) / 2 - 1 := by
  rw [onePointFMet_mag, scaledCompleteFMet_mag]
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  rw [abs_of_nonpos (by linarith)]
  ring

/-- The Gromov--Hausdorff distance between `onePointFMet` and `scaledCompleteFMet n hn` equals
`Real.log ((n : ℝ) - 1) / 2`. -/
theorem ghDist_onePoint_scaledComplete (n : ℕ) (hn : 3 ≤ n) :
    dist onePointFMet (scaledCompleteFMet n hn) = Real.log ((n : ℝ) - 1) / 2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [scaledCompleteFMet, onePointFMet, dist_toFMetNonneg]
  refine le_antisymm ?_ ?_
  · let R : Set (OnePoint × ScaledComplete n hn) := Set.univ
    have hR : Metric.IsCorrespondence R :=
      ⟨fun _ ↦ ⟨⟨⟨0, by omega⟩⟩, Set.mem_univ _⟩, fun _ ↦ ⟨OnePoint.pt, Set.mem_univ _⟩⟩
    have hpos : 0 < Real.log ((n : ℝ) - 1) := log_nat_sub_one_pos n hn
    have hed : Metric.edistortion R ≤ ENNReal.ofReal (Real.log ((n : ℝ) - 1)) := by
      rw [Metric.edistortion_le_iff]
      rintro ⟨a₁, b₁⟩ - ⟨a₂, b₂⟩ -
      have ha : dist a₁ a₂ = 0 := rfl
      have hb_nonneg : 0 ≤ dist b₁ b₂ := dist_nonneg
      have hb_le : dist b₁ b₂ ≤ Real.log ((n : ℝ) - 1) := by
        rw [scaledComplete_dist_eq]
        split_ifs
        · exact hpos.le
        · exact le_rfl
      have habs : |dist a₁ a₂ - dist b₁ b₂| ≤ Real.log ((n : ℝ) - 1) := by
        rw [ha, zero_sub, abs_neg, abs_of_nonneg hb_nonneg]
        exact hb_le
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal habs
    have hdis : Metric.distortion R ≤ Real.log ((n : ℝ) - 1) := by
      rw [Metric.distortion_def]
      calc
        (Metric.edistortion R).toReal
            ≤ (ENNReal.ofReal (Real.log ((n : ℝ) - 1))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
        _ = Real.log ((n : ℝ) - 1) := ENNReal.toReal_ofReal hpos.le
    exact (GromovHausdorff.ghDist_le_half_distortion hR).trans (by linarith)
  · set d : ℝ := GromovHausdorff.ghDist OnePoint (ScaledComplete n hn)
    let u₀ : ScaledComplete n hn := ⟨⟨0, by omega⟩⟩
    let u₁ : ScaledComplete n hn := ⟨⟨1, by omega⟩⟩
    have hu : u₀ ≠ u₁ := by
      intro h
      have hval : (0 : ℕ) = 1 := congrArg (fun u : ScaledComplete n hn ↦ (u.vertex : ℕ)) h
      omega
    have hdist_u : dist u₀ u₁ = Real.log ((n : ℝ) - 1) := by
      rw [scaledComplete_dist_eq, ite_eq_right hu]
    let ιA := GromovHausdorff.optimalGHInjl OnePoint (ScaledComplete n hn)
    let ιB := GromovHausdorff.optimalGHInjr OnePoint (ScaledComplete n hn)
    have hιB : Isometry ιB := GromovHausdorff.isometry_optimalGHInjr OnePoint (ScaledComplete n hn)
    have hcorr := GromovHausdorff.isCorrespondence_optimalCorrespondence
      OnePoint (ScaledComplete n hn)
    obtain ⟨a₀, ha₀⟩ := hcorr.exists_left u₀
    obtain ⟨a₁, ha₁⟩ := hcorr.exists_left u₁
    rw [GromovHausdorff.mem_optimalCorrespondence_iff] at ha₀ ha₁
    cases a₀
    cases a₁
    have htri : dist (ιB u₀) (ιB u₁) ≤
        dist (ιB u₀) (ιA OnePoint.pt) + dist (ιA OnePoint.pt) (ιB u₁) :=
      dist_triangle _ _ _
    rw [hιB.dist_eq u₀ u₁, hdist_u, dist_comm (ιB u₀) (ιA OnePoint.pt)] at htri
    linarith

/-- Ratio of magnitude difference to Gromov--Hausdorff distance between `onePointFMet` and
`scaledCompleteFMet n hn`. -/
theorem ratio_onePoint_scaledComplete (n : ℕ) (hn : 3 ≤ n) :
    |onePointFMet.mag - (scaledCompleteFMet n hn).mag| /
      dist onePointFMet (scaledCompleteFMet n hn) =
    ((n : ℝ) - 2) / Real.log ((n : ℝ) - 1) := by
  rw [abs_mag_onePoint_sub_scaledComplete n hn, ghDist_onePoint_scaledComplete n hn]
  ring

/-- As `n → ∞`, the Lipschitz quotient between `onePointFMet` and `scaledCompleteFMet n hn`
diverges to `+∞`. -/
theorem tendsto_ratio_onePoint_scaledComplete :
    Filter.Tendsto
      (fun n : ℕ ↦
        if hn : 3 ≤ n then
          |onePointFMet.mag - (scaledCompleteFMet n hn).mag| /
            dist onePointFMet (scaledCompleteFMet n hn)
        else 0)
      Filter.atTop Filter.atTop := by
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) - 1) / 4)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    set M : ℝ := max 0 (4 * b)
    have hM0 : 0 ≤ M := le_max_left 0 (4 * b)
    have hMb : 4 * b ≤ M := le_max_right 0 (4 * b)
    refine ⟨Nat.ceil (M ^ 2) + 1, fun n hn ↦ ?_⟩
    have hceil : M ^ 2 ≤ (Nat.ceil (M ^ 2) : ℝ) := Nat.le_ceil (M ^ 2)
    have hn_real : (Nat.ceil (M ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hsq_le : M ^ 2 ≤ (n : ℝ) - 1 := by linarith
    have hM_sqrt : M ≤ Real.sqrt ((n : ℝ) - 1) := Real.le_sqrt_of_sq_le hsq_le
    linarith
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hsqrt
  filter_upwards [Filter.eventually_ge_atTop 5] with n hn5
  have hn3 : 3 ≤ n := by omega
  rw [dite_eq_left hn3, ratio_onePoint_scaledComplete n hn3]
  have hn5_real : (5 : ℝ) ≤ n := Nat.cast_le.mpr hn5
  set x : ℝ := (n : ℝ) - 1
  have hx_ge : 4 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := log_nat_sub_one_pos n hn3
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      nth_rw 1 [← hsq]
      rw [Real.log_pow]
      norm_num
    have hlog_sub : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := by
      linarith [Real.add_one_le_exp (Real.log (Real.sqrt x)), Real.exp_log hsqrt_pos]
    linarith
  have hsqrt_eq : Real.sqrt x / 4 = (x / 2) / (2 * Real.sqrt x) := by
    have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    have hne : Real.sqrt x ≠ 0 := hsqrt_pos.ne'
    calc
      Real.sqrt x / 4 = (Real.sqrt x * Real.sqrt x / 2) / (2 * Real.sqrt x) := by
        field_simp
        ring
      _ = (x / 2) / (2 * Real.sqrt x) := by rw [hmul]
  have hnum_le : x / 2 ≤ (n : ℝ) - 2 := by linarith
  have hnum_nonneg : 0 ≤ (n : ℝ) - 2 := by linarith
  calc
    Real.sqrt x / 4 = (x / 2) / (2 * Real.sqrt x) := hsqrt_eq
    _ ≤ ((n : ℝ) - 2) / (2 * Real.sqrt x) := by gcongr
    _ ≤ ((n : ℝ) - 2) / Real.log x := by gcongr

/-- There is no nonnegative real constant `L : ℝ` for which `X ↦ X.mag` is globally `L`-Lipschitz
on `FMetNonneg`. -/
theorem not_global_lipschitz_mag :
    ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ X Y : FMetNonneg, |X.mag - Y.mag| ≤ L * dist X Y := by
  rintro ⟨L, hL0, hLip⟩
  let q : ℕ → ℝ := fun n ↦
    if hn : 3 ≤ n then
      |onePointFMet.mag - (scaledCompleteFMet n hn).mag| /
        dist onePointFMet (scaledCompleteFMet n hn)
    else 0
  have hle : ∀ n : ℕ, q n ≤ L := by
    intro n
    by_cases hn : 3 ≤ n
    · simp only [q, dite_eq_left hn]
      have hd_pos : 0 < dist onePointFMet (scaledCompleteFMet n hn) := by
        rw [ghDist_onePoint_scaledComplete n hn]
        exact half_pos (log_nat_sub_one_pos n hn)
      exact (div_le_iff₀ hd_pos).mpr (hLip onePointFMet (scaledCompleteFMet n hn))
    · simp only [q, dite_eq_right hn, hL0]
  have hev : ∀ᶠ n in Filter.atTop, L < q n :=
    tendsto_ratio_onePoint_scaledComplete.eventually_gt_atTop L
  obtain ⟨n, hn_gt⟩ := hev.exists
  exact not_lt_of_ge (hle n) hn_gt

/-- There is no `L : NNReal` such that `LipschitzWith L (fun X : FMetNonneg ↦ X.mag)`. -/
theorem not_lipschitzWith_mag :
    ¬ ∃ L : NNReal, LipschitzWith L (fun X : FMetNonneg ↦ X.mag) := by
  rintro ⟨L, hLip⟩
  refine not_global_lipschitz_mag ⟨(L : ℝ), L.2, fun X Y ↦ ?_⟩
  simpa only [Real.dist_eq] using hLip.dist_le_mul X Y

end LocalLipschitzAndCounterexample

end Papers.arxiv_2608_30365
