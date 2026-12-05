module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.ChartDoubling
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantitative Finite-Type Data, Flat-Point Doubling, and Lower Growth

This module formalizes the quantitative finite-type and lower-growth results of Sections 2.5 and
2.6 of `arXiv:2609.20643` (`20_terminal_geometry_RGM-EN.tex`):

- Definition `def:quantitative-finite-type` (`ConvexPlanarCurve.QuantitativeFiniteTypeData`) and
  maximal curvature vanishing order $m_{\max}(\Gamma)$ (`QuantitativeFiniteTypeData.maxOrder`),
  together with the nondegenerate unit-circle instance `unitCircleFiniteTypeData`.
- Proposition `prop:finite-type-doubling` (`turningMeasure_near_flatPoint`): two-sided turning
  measure comparability $\mu_\kappa(B_\Gamma(\xi, r)) \asymp_{\mathfrak{T}}
  r (d_\Gamma(\xi, \zeta_j) + r)^{m_j}$ and local doubling near each flat point.
- Lemma `lem:finite-type-lower-growth` (`finiteType_lower_growth`) and Equation `eq:lower-growth`:
  uniform polynomial lower growth of the turning measure with exponent $m_* + 1$, together with
  global local doubling (`isLocallyDoubling_of_quantitativeFiniteTypeData`) and local finite-type
  terminal scale and cutoff asymptotics (`finiteType_local_terminalScale_asymp`, Equations
  `eq:ell-finite-type` and `eq:rho-finite-type`).
- Lemma `lem:doubling-lower-growth` (`doubling_lower_growth`): lower growth with exponent
  $Q_D = \log_2 D$ from local doubling.

Remark `rem:infinite-flat-nondoubling` (automatic finite-type data for smooth doubling curves and
the explicit $C^\infty$ infinitely flat nondoubling curve) is formalized in
`Papers.arxiv_2609_20643.SmoothFiniteType`.

All proofs use standard Lean axioms.

## Source correspondence

- `20_terminal_geometry_RGM-EN.tex`.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

namespace ConvexPlanarCurve

section

variable (Γ : ConvexPlanarCurve)

/-! ### 1. Quantitative Finite-Type Data (`def:quantitative-finite-type`) -/

/-- Quantitative finite-type data $\mathfrak{T} = (n_*, m_*, r_{\mathrm{ft}}, A_{\mathrm{ft}})$ on
a compact convex $C^2$ planar curve $\Gamma$ (Definition `def:quantitative-finite-type`). -/
structure QuantitativeFiniteTypeData (Γ : ConvexPlanarCurve) where
  /-- Uniform bound $n_*$ on the number of flat points. -/
  nStar : ℕ
  /-- Uniform bound $m_*$ on the vanishing orders of the curvature. -/
  mStar : ℕ
  /-- Quantitative flat-point neighborhood radius $r_{\mathrm{ft}} > 0$. -/
  rFt : ℝ
  /-- Quantitative curvature comparability constant $A_{\mathrm{ft}} \ge 1$. -/
  aFt : ℝ
  /-- Strict positivity $r_{\mathrm{ft}} > 0$. -/
  rFt_pos : 0 < rFt
  /-- Structural length constraint $8 r_{\mathrm{ft}} \le |\Gamma|$. -/
  eight_mul_rFt_le : 8 * rFt ≤ Γ.length
  /-- Lower bound $A_{\mathrm{ft}} \ge 1$. -/
  one_le_aFt : 1 ≤ aFt
  /-- Actual number $n_{\mathrm{flat}} \le n_*$ of curvature zeros on $\Gamma$. -/
  nFlat : ℕ
  /-- Bound $n_{\mathrm{flat}} \le n_*$. -/
  nFlat_le : nFlat ≤ nStar
  /-- Enumeration $\zeta_1, \dots, \zeta_{n_{\mathrm{flat}}}$ of the curvature zero set $Z$. -/
  flatPoint : Fin nFlat → EuclideanSpace ℝ (Fin 2)
  /-- Vanishing order $m_j$ of the curvature at $\zeta_j$. -/
  order : Fin nFlat → ℕ
  /-- Every $\zeta_j$ belongs to $\Gamma$. -/
  flatPoint_mem : ∀ j, flatPoint j ∈ Γ.carrier
  /-- The curvature zero set $Z = \{\xi \in \Gamma : \kappa(\xi) = 0\}$ equals the range of
  `flatPoint`. -/
  zeroSet_eq : {ξ ∈ Γ.carrier | Γ.curvatureAt ξ = 0} = Set.range flatPoint
  /-- Intrinsic balls $B_\Gamma(\zeta_j, 4 r_{\mathrm{ft}})$ are pairwise disjoint. -/
  pairwiseDisjoint_balls :
    Pairwise fun i j ↦
      Disjoint (Γ.intrinsicBall (flatPoint i) (4 * rFt))
        (Γ.intrinsicBall (flatPoint j) (4 * rFt))
  /-- Vanishing order bounds $1 \le m_j \le m_*$ for each $j$. -/
  order_bounds : ∀ j, 1 ≤ order j ∧ order j ≤ mStar
  /-- Power-law curvature comparability on $B_\Gamma(\zeta_j, 4 r_{\mathrm{ft}})$. -/
  curvature_near_flat : ∀ j, ∀ ξ ∈ Γ.intrinsicBall (flatPoint j) (4 * rFt),
    aFt⁻¹ * Γ.intrinsicDist ξ (flatPoint j) ^ order j ≤ Γ.curvatureAt ξ ∧
      Γ.curvatureAt ξ ≤ aFt * Γ.intrinsicDist ξ (flatPoint j) ^ order j
  /-- Uniform curvature comparability away from $\bigcup_j B_\Gamma(\zeta_j, r_{\mathrm{ft}})$. -/
  curvature_away : ∀ ξ ∈ Γ.carrier,
    (∀ j, ξ ∉ Γ.intrinsicBall (flatPoint j) rFt) →
      aFt⁻¹ ≤ Γ.curvatureAt ξ ∧ Γ.curvatureAt ξ ≤ aFt

namespace QuantitativeFiniteTypeData

variable {Γ : ConvexPlanarCurve} (T : Γ.QuantitativeFiniteTypeData)

lemma aFt_pos : 0 < T.aFt := lt_of_lt_of_le zero_lt_one T.one_le_aFt

/-- Actual maximal curvature vanishing order $m_{\max}(\Gamma)$ (`0` if $Z = \varnothing$,
$\max_j m_j$ if $Z \ne \varnothing$). -/
def maxOrder : ℕ :=
  (Finset.univ : Finset (Fin T.nFlat)).sup T.order

/-- Definitional unfolding of `maxOrder`. -/
lemma maxOrder_def :
    T.maxOrder = (Finset.univ : Finset (Fin T.nFlat)).sup T.order := by rfl

lemma order_le_maxOrder (j : Fin T.nFlat) : T.order j ≤ T.maxOrder := by
  rw [maxOrder_def]
  exact Finset.le_sup (Finset.mem_univ j)

lemma maxOrder_le_mStar : T.maxOrder ≤ T.mStar := by
  rw [maxOrder_def]
  exact Finset.sup_le fun j _ ↦ (T.order_bounds j).2

lemma maxOrder_eq_zero_of_isEmpty (h : T.nFlat = 0) : T.maxOrder = 0 := by
  rw [maxOrder_def]
  have hempty : (Finset.univ : Finset (Fin T.nFlat)) = ∅ := by
    ext j; exact Fin.elim0 (h ▸ j)
  rw [hempty, Finset.sup_empty]
  rfl

end QuantitativeFiniteTypeData

/-! ### 2. Turning Measure Near a Flat Point (`prop:finite-type-doubling`) -/

/-- Parameter-ball Lebesgue measure bounds on the full range `0 < r` and `2 * r ≤ Γ.length`. -/
lemma paramBall_volume_bounds_of_two_mul_le {t r : ℝ} (ht : t ∈ Set.Icc 0 Γ.length)
    (hr0 : 0 < r) (hrL : 2 * r ≤ Γ.length) :
    r ≤ (volume (Γ.paramBall t r)).toReal ∧ (volume (Γ.paramBall t r)).toReal ≤ 2 * r := by
  by_cases hc : Γ.isClosed = true
  · have hcases := Γ.paramBall_eq_of_closed_cases hc ht hr0 hrL
    have hvol : volume (Γ.paramBall t r) = ENNReal.ofReal (2 * r) := by
      by_cases h1 : t - r < 0
      · rw [hcases.2.1 h1]
        have hdisj : Disjoint (Set.Ico 0 (t + r)) (Set.Ioc (t - r + Γ.length) Γ.length) := by
          rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
        rw [measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
          ← ENNReal.ofReal_add (by linarith [ht.1]) (by linarith)]
        congr 1; ring
      · push Not at h1
        by_cases h2 : Γ.length < t + r
        · rw [hcases.2.2 h2]
          have hdisj : Disjoint (Set.Ico 0 (t + r - Γ.length)) (Set.Ioc (t - r) Γ.length) := by
            rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
          rw [measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
            ← ENNReal.ofReal_add (by linarith) (by linarith [ht.2])]
          congr 1; ring
        · push Not at h2
          rw [hcases.1 ⟨h1, h2⟩, Real.volume_Ioo]
          congr 1; ring
    rw [hvol, ENNReal.toReal_ofReal (by positivity)]
    exact ⟨by linarith, le_rfl⟩
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    have hball := Γ.paramBall_eq_of_not_closed (by simp [hcf]) t r
    set a := max 0 (t - r)
    set b := min Γ.length (t + r)
    have hab : a ≤ b := le_min (max_le Γ.length_pos.le (by linarith [ht.2]))
      (max_le (by linarith [ht.1]) (by linarith))
    have hsub1 : Set.Ioo a b ⊆ Γ.paramBall t r := by
      rw [hball]; intro s hs
      exact ⟨⟨(le_max_left _ _).trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩,
        ⟨lt_of_le_of_lt (le_max_right _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩⟩
    have hsub2 : Γ.paramBall t r ⊆ Set.Icc a b := by
      rw [hball]; rintro s ⟨hs1, hs2⟩
      exact ⟨max_le hs1.1 hs2.1.le, le_min hs1.2 hs2.2.le⟩
    have hvol : volume (Γ.paramBall t r) = ENNReal.ofReal (b - a) := by
      apply le_antisymm
      · exact (measure_mono hsub2).trans_eq Real.volume_Icc
      · exact Real.volume_Ioo.symm.trans_le (measure_mono hsub1)
    rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    constructor
    · rcases le_or_gt (t + r) Γ.length with hle | hgt
      · have hb_eq : b = t + r := min_eq_right hle
        have ha_le : a ≤ t := max_le ht.1 (by linarith)
        linarith
      · have hb_eq : b = Γ.length := min_eq_left hgt.le
        have ha_eq : a = t - r := max_eq_right (by linarith)
        linarith [ht.2]
    · linarith [le_max_right (0 : ℝ) (t - r), min_le_right Γ.length (t + r)]

/-- Turning measure bounds on `B_Γ(ξ, r)` from pointwise curvature bounds on `B_Γ(ξ, r)`. -/
private lemma turningMeasure_intrinsicBall_bounds_of_curvature {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ Γ.carrier) {r c_lo c_hi : ℝ} (hr0 : 0 < r) (hrL : 2 * r ≤ Γ.length)
    (hc_lo : 0 ≤ c_lo) (hc_hi : 0 ≤ c_hi)
    (hcurv : ∀ η ∈ Γ.intrinsicBall ξ r, c_lo ≤ Γ.curvatureAt η ∧ Γ.curvatureAt η ≤ c_hi) :
    c_lo * r ≤ (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ∧
      (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ≤ 2 * c_hi * r := by
  set t := Γ.paramOf ξ
  have ht : t ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hξ
  have hball_eq : Γ.turningMeasure (Γ.intrinsicBall ξ r) =
      ∫⁻ s in Γ.paramBall t r, ENNReal.ofReal (Γ.curvature s) := by
    rw [← Γ.pos_paramOf hξ, Γ.turningMeasure_intrinsicBall_pos ht r,
      paramTurningMeasure_def, arcLengthMeasure_def,
      withDensity_apply _ (Γ.measurableSet_paramBall t r),
      Measure.restrict_restrict (Γ.measurableSet_paramBall t r),
      Set.inter_eq_left.mpr (Γ.paramBall_subset_Icc t r)]
  have hpt : ∀ s ∈ Γ.paramBall t r, c_lo ≤ Γ.curvature s ∧ Γ.curvature s ≤ c_hi := by
    intro s hs
    have hη : Γ.pos s ∈ Γ.intrinsicBall ξ r := by
      rw [← Γ.pos_paramOf hξ, Γ.intrinsicBall_pos_eq_image ht r]
      exact ⟨s, hs, rfl⟩
    have hc := hcurv (Γ.pos s) hη
    rwa [Γ.curvatureAt_pos (Γ.paramBall_subset_Icc t r hs)] at hc
  have hvol_fin : volume (Γ.paramBall t r) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Γ.paramBall_subset_Icc t r))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hv := Γ.paramBall_volume_bounds_of_two_mul_le ht hr0 hrL
  have hlo : ENNReal.ofReal (c_lo * r) ≤ Γ.turningMeasure (Γ.intrinsicBall ξ r) := by
    rw [hball_eq]
    calc ENNReal.ofReal (c_lo * r)
        ≤ ENNReal.ofReal (c_lo * (volume (Γ.paramBall t r)).toReal) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv.1 hc_lo)
      _ = ENNReal.ofReal c_lo * volume (Γ.paramBall t r) := by
          rw [ENNReal.ofReal_mul hc_lo, ENNReal.ofReal_toReal hvol_fin.ne]
      _ = ∫⁻ _s in Γ.paramBall t r, ENNReal.ofReal c_lo :=
          (setLIntegral_const (Γ.paramBall t r) (ENNReal.ofReal c_lo)).symm
      _ ≤ ∫⁻ s in Γ.paramBall t r, ENNReal.ofReal (Γ.curvature s) :=
          setLIntegral_mono' (Γ.measurableSet_paramBall t r) fun s hs ↦
            ENNReal.ofReal_le_ofReal (hpt s hs).1
  have hhi : Γ.turningMeasure (Γ.intrinsicBall ξ r) ≤ ENNReal.ofReal (2 * c_hi * r) := by
    rw [hball_eq]
    calc ∫⁻ s in Γ.paramBall t r, ENNReal.ofReal (Γ.curvature s)
        ≤ ∫⁻ _s in Γ.paramBall t r, ENNReal.ofReal c_hi :=
          setLIntegral_mono' (Γ.measurableSet_paramBall t r) fun s hs ↦
            ENNReal.ofReal_le_ofReal (hpt s hs).2
      _ = ENNReal.ofReal c_hi * volume (Γ.paramBall t r) :=
          setLIntegral_const (Γ.paramBall t r) (ENNReal.ofReal c_hi)
      _ = ENNReal.ofReal (c_hi * (volume (Γ.paramBall t r)).toReal) := by
          rw [ENNReal.ofReal_mul hc_hi, ENNReal.ofReal_toReal hvol_fin.ne]
      _ ≤ ENNReal.ofReal (2 * c_hi * r) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [hv.2])
  exact ⟨(ENNReal.toReal_ofReal (mul_nonneg hc_lo hr0.le)).symm.trans_le
      (ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) hlo),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi).trans_eq
      (ENNReal.toReal_ofReal (by positivity))⟩

/-- Helper two-sided turning-measure comparability near a flat point with explicit constants
in `(T.mStar, T.aFt)`. -/
private lemma turningMeasure_near_flatPoint_bounds (T : Γ.QuantitativeFiniteTypeData) :
    ∀ j : Fin T.nFlat, ∀ ξ ∈ Γ.intrinsicBall (T.flatPoint j) (2 * T.rFt),
      ∀ r : ℝ, 0 < r → r ≤ T.rFt →
        (T.aFt⁻¹ / (8 * (6 : ℝ) ^ T.mStar)) * r *
            (Γ.intrinsicDist ξ (T.flatPoint j) + r) ^ T.order j ≤
            (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ∧
          (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ≤
            (2 * T.aFt) * r * (Γ.intrinsicDist ξ (T.flatPoint j) + r) ^ T.order j := by
  have haFt : 0 < T.aFt := T.aFt_pos
  let c₁ : ℝ := T.aFt⁻¹ / (8 * (6 : ℝ) ^ T.mStar)
  let c₂ : ℝ := 2 * T.aFt
  change ∀ j : Fin T.nFlat, ∀ ξ ∈ Γ.intrinsicBall (T.flatPoint j) (2 * T.rFt),
      ∀ r : ℝ, 0 < r → r ≤ T.rFt →
        c₁ * r * (Γ.intrinsicDist ξ (T.flatPoint j) + r) ^ T.order j ≤
            (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ∧
          (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ≤
            c₂ * r * (Γ.intrinsicDist ξ (T.flatPoint j) + r) ^ T.order j
  intro j ξ hξ_ball r hr0 hr_le
  rw [intrinsicBall_def, Set.mem_ofPred_eq] at hξ_ball
  have hξ : ξ ∈ Γ.carrier := hξ_ball.1
  set ζ := T.flatPoint j
  have hζ : ζ ∈ Γ.carrier := T.flatPoint_mem j
  set a := Γ.intrinsicDist ξ ζ
  have ha_nn : 0 ≤ a := by dsimp [a]; rw [intrinsicDist_def]; exact Γ.paramDist_nonneg _ _
  have ha_lt : a < 2 * T.rFt := by
    dsimp [a, ζ]; rw [Γ.intrinsicDist_comm]; exact hξ_ball.2
  have hm_le : T.order j ≤ T.mStar := (T.order_bounds j).2
  have hrL : 2 * r ≤ Γ.length := by linarith [T.eight_mul_rFt_le]
  have hupper : (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ≤
      c₂ * r * (a + r) ^ T.order j := by
    have hcurv : ∀ η ∈ Γ.intrinsicBall ξ r,
        0 ≤ Γ.curvatureAt η ∧ Γ.curvatureAt η ≤ T.aFt * (a + r) ^ T.order j := by
      intro η hη
      rw [intrinsicBall_def, Set.mem_ofPred_eq] at hη
      have hd_ηζ : Γ.intrinsicDist η ζ ≤ a + r := by
        calc Γ.intrinsicDist η ζ ≤ Γ.intrinsicDist η ξ + Γ.intrinsicDist ξ ζ :=
              Γ.intrinsicDist_triangle _ _ _
          _ = Γ.intrinsicDist ξ η + a := by rw [Γ.intrinsicDist_comm]
          _ ≤ r + a := by linarith [hη.2]
          _ = a + r := add_comm _ _
      have hη_4 : η ∈ Γ.intrinsicBall ζ (4 * T.rFt) := by
        rw [intrinsicBall_def, Set.mem_ofPred_eq, Γ.intrinsicDist_comm]
        exact ⟨hη.1, by linarith⟩
      have hc_near := T.curvature_near_flat j η hη_4
      have hnn : 0 ≤ Γ.intrinsicDist η ζ := by
        rw [intrinsicDist_def]; exact Γ.paramDist_nonneg _ _
      refine ⟨le_trans (by positivity) hc_near.1, hc_near.2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hd_ηζ _) haFt.le
    have hb := (Γ.turningMeasure_intrinsicBall_bounds_of_curvature hξ hr0 hrL le_rfl
      (by positivity) hcurv).2
    calc (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal
        ≤ 2 * (T.aFt * (a + r) ^ T.order j) * r := hb
      _ = c₂ * r * (a + r) ^ T.order j := by dsimp [c₂]; ring
  refine ⟨?_, hupper⟩
  have h6_pow : (6 : ℝ) ^ T.order j ≤ (6 : ℝ) ^ T.mStar :=
    pow_le_pow_right₀ (by norm_num) hm_le
  rcases le_or_gt (r / 2) a with ha_ge | ha_lt_half
  · -- Case `a ≥ r / 2`: use `B_Γ(ξ, r / 4) ⊆ B_Γ(ξ, r)`.
    have hsub : Γ.intrinsicBall ξ (r / 4) ⊆ Γ.intrinsicBall ξ r :=
      Γ.intrinsicBall_mono (by linarith)
    have hcurv : ∀ η ∈ Γ.intrinsicBall ξ (r / 4),
        T.aFt⁻¹ * ((a + r) / 6) ^ T.order j ≤ Γ.curvatureAt η ∧
          Γ.curvatureAt η ≤ T.aFt * (a + r) ^ T.order j := by
      intro η hη
      rw [intrinsicBall_def, Set.mem_ofPred_eq] at hη
      have hd_lo : (a + r) / 6 ≤ Γ.intrinsicDist η ζ := by
        have htri : a ≤ Γ.intrinsicDist ξ η + Γ.intrinsicDist η ζ :=
          Γ.intrinsicDist_triangle ξ η ζ
        linarith [hη.2]
      have hd_hi : Γ.intrinsicDist η ζ ≤ a + r := by
        have htri := Γ.intrinsicDist_triangle η ξ ζ
        rw [Γ.intrinsicDist_comm η ξ] at htri
        linarith [hη.2]
      have hη_4 : η ∈ Γ.intrinsicBall ζ (4 * T.rFt) := by
        rw [intrinsicBall_def, Set.mem_ofPred_eq, Γ.intrinsicDist_comm]
        exact ⟨hη.1, by linarith⟩
      have hc_near := T.curvature_near_flat j η hη_4
      have hnn : 0 ≤ Γ.intrinsicDist η ζ := by
        rw [intrinsicDist_def]; exact Γ.paramDist_nonneg _ _
      exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd_lo _)
          (inv_nonneg.mpr haFt.le)).trans hc_near.1,
        hc_near.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hd_hi _) haFt.le)⟩
    have hb := (Γ.turningMeasure_intrinsicBall_bounds_of_curvature hξ (by positivity)
      (by linarith) (by positivity) (by positivity) hcurv).1
    have hmono := ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) (measure_mono hsub)
    calc c₁ * r * (a + r) ^ T.order j
        ≤ (T.aFt⁻¹ / (4 * (6 : ℝ) ^ T.order j)) * r * (a + r) ^ T.order j := by
            have hle : c₁ ≤ T.aFt⁻¹ / (4 * (6 : ℝ) ^ T.order j) := by
              dsimp [c₁]; gcongr; norm_num
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle hr0.le) (by positivity)
      _ = T.aFt⁻¹ * ((a + r) / 6) ^ T.order j * (r / 4) := by
            rw [div_pow]; field_simp
      _ ≤ (Γ.turningMeasure (Γ.intrinsicBall ξ (r / 4))).toReal := hb
      _ ≤ (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := hmono
  · -- Case `a < r / 2`: pick `η₀` at distance `3 r / 8` from `ζ` and use `B_Γ(η₀, r / 8)`.
    set t₀ := Γ.paramOf ζ
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hζ
    set t₁ : ℝ := if t₀ ≤ Γ.length / 2 then t₀ + 3 * r / 8 else t₀ - 3 * r / 8
    have ht₁ : t₁ ∈ Set.Icc 0 Γ.length := by
      dsimp [t₁]; split_ifs with hhalf
      · exact ⟨by linarith [ht₀.1], by linarith [T.eight_mul_rFt_le]⟩
      · exact ⟨by linarith [T.eight_mul_rFt_le], by linarith [ht₀.2]⟩
    have hdiff_t : |t₁ - t₀| = 3 * r / 8 := by
      dsimp [t₁]; split_ifs
      · rw [show t₀ + 3 * r / 8 - t₀ = 3 * r / 8 by ring, abs_of_pos (by positivity)]
      · rw [show t₀ - 3 * r / 8 - t₀ = -(3 * r / 8) by ring, abs_neg, abs_of_pos (by positivity)]
    set η₀ := Γ.pos t₁
    have hη₀ : η₀ ∈ Γ.carrier := by rw [carrier_def]; exact ⟨t₁, ht₁, rfl⟩
    have hd_η₀ζ : Γ.intrinsicDist η₀ ζ = 3 * r / 8 := by
      rw [← Γ.pos_paramOf hζ, Γ.intrinsicDist_pos ht₁ ht₀]
      by_cases hc : Γ.isClosed = true
      · rw [Γ.paramDist_eq_min_of_closed hc ht₀ ht₁, abs_sub_comm, hdiff_t]
        exact min_eq_left (by linarith [T.eight_mul_rFt_le])
      · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
        simp [paramDist_def, hcf, hdiff_t]
    have hsub : Γ.intrinsicBall η₀ (r / 8) ⊆ Γ.intrinsicBall ξ r := by
      intro η hη
      rw [intrinsicBall_def, Set.mem_ofPred_eq] at hη ⊢
      refine ⟨hη.1, ?_⟩
      have h1 := Γ.intrinsicDist_triangle ξ ζ η₀
      have h2 := Γ.intrinsicDist_triangle ξ η₀ η
      rw [Γ.intrinsicDist_comm ζ η₀] at h1
      linarith [hη.2]
    have hcurv : ∀ η ∈ Γ.intrinsicBall η₀ (r / 8),
        T.aFt⁻¹ * ((a + r) / 6) ^ T.order j ≤ Γ.curvatureAt η ∧
          Γ.curvatureAt η ≤ T.aFt * (a + r) ^ T.order j := by
      intro η hη
      have hη_ξ : η ∈ Γ.intrinsicBall ξ r := hsub hη
      rw [intrinsicBall_def, Set.mem_ofPred_eq] at hη hη_ξ
      have hd_lo : (a + r) / 6 ≤ Γ.intrinsicDist η ζ := by
        have htri := Γ.intrinsicDist_triangle η₀ η ζ
        linarith [hη.2]
      have hd_hi : Γ.intrinsicDist η ζ ≤ a + r := by
        have htri := Γ.intrinsicDist_triangle η ξ ζ
        rw [Γ.intrinsicDist_comm η ξ] at htri
        linarith [hη_ξ.2]
      have hη_4 : η ∈ Γ.intrinsicBall ζ (4 * T.rFt) := by
        rw [intrinsicBall_def, Set.mem_ofPred_eq, Γ.intrinsicDist_comm]
        exact ⟨hη.1, by linarith⟩
      have hc_near := T.curvature_near_flat j η hη_4
      have hnn : 0 ≤ Γ.intrinsicDist η ζ := by
        rw [intrinsicDist_def]; exact Γ.paramDist_nonneg _ _
      exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd_lo _)
          (inv_nonneg.mpr haFt.le)).trans hc_near.1,
        hc_near.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hd_hi _) haFt.le)⟩
    have hb := (Γ.turningMeasure_intrinsicBall_bounds_of_curvature hη₀ (by positivity)
      (by linarith) (by positivity) (by positivity) hcurv).1
    have hmono := ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) (measure_mono hsub)
    calc c₁ * r * (a + r) ^ T.order j
        ≤ (T.aFt⁻¹ / (8 * (6 : ℝ) ^ T.order j)) * r * (a + r) ^ T.order j := by
            have hle : c₁ ≤ T.aFt⁻¹ / (8 * (6 : ℝ) ^ T.order j) := by
              dsimp [c₁]; gcongr
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle hr0.le) (by positivity)
      _ = T.aFt⁻¹ * ((a + r) / 6) ^ T.order j * (r / 8) := by
            rw [div_pow]; field_simp
      _ ≤ (Γ.turningMeasure (Γ.intrinsicBall η₀ (r / 8))).toReal := hb
      _ ≤ (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := hmono

/-- Proposition `prop:finite-type-doubling` (Turning measure near a flat point): for quantitative
finite-type data `T` on `Γ` and any flat point `ζ_j` of order `m_j`, uniformly in terms of
`(T.mStar, T.aFt)`:
1. for `ξ ∈ B_Γ(ζ_j, 2 r_ft)` and `0 < r ≤ r_ft`,
   `μ_κ(B_Γ(ξ, r)) ≍_{𝔗} r (d_Γ(ξ, ζ_j) + r)^{m_j}`;
2. for `ξ ∈ B_Γ(ζ_j, 2 r_ft)` and `0 < r ≤ r_ft / 2`,
   `μ_κ(B_Γ(ξ, 2 r)) ≲_{𝔗} μ_κ(B_Γ(ξ, r))`. -/
theorem turningMeasure_near_flatPoint (T : Γ.QuantitativeFiniteTypeData) :
    ∃ c₁ c₂ C_dbl : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ C_dbl ∧
      (∀ j : Fin T.nFlat, ∀ ξ ∈ Γ.intrinsicBall (T.flatPoint j) (2 * T.rFt),
        ∀ r : ℝ, 0 < r → r ≤ T.rFt →
          c₁ * r * (Γ.intrinsicDist ξ (T.flatPoint j) + r) ^ T.order j ≤
              (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ∧
            (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ≤
              c₂ * r * (Γ.intrinsicDist ξ (T.flatPoint j) + r) ^ T.order j) ∧
      (∀ j : Fin T.nFlat, ∀ ξ ∈ Γ.intrinsicBall (T.flatPoint j) (2 * T.rFt),
        ∀ r : ℝ, 0 < r → r ≤ T.rFt / 2 →
          Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r)) ≤
            ENNReal.ofReal C_dbl * Γ.turningMeasure (Γ.intrinsicBall ξ r)) := by
  have haFt : 0 < T.aFt := T.aFt_pos
  set c₁ : ℝ := T.aFt⁻¹ / (8 * (6 : ℝ) ^ T.mStar)
  set c₂ : ℝ := 2 * T.aFt
  set C_dbl : ℝ := max 1 (c₂ * (2 : ℝ) ^ (T.mStar + 1) / c₁)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hmain := Γ.turningMeasure_near_flatPoint_bounds T
  have hC_ge1 : 1 ≤ C_dbl := le_max_left _ _
  have hC_pos : 0 < C_dbl := lt_of_lt_of_le zero_lt_one hC_ge1
  refine ⟨c₁, c₂, C_dbl, hc₁, hc₂, hC_ge1, hmain, ?_⟩
  intro j ξ hξ r hr0 hr_half
  have h1 := (hmain j ξ hξ r hr0 (by linarith)).1
  have h2 := (hmain j ξ hξ (2 * r) (by positivity) (by linarith)).2
  set a := Γ.intrinsicDist ξ (T.flatPoint j)
  have ha_nn : 0 ≤ a := by dsimp [a]; rw [intrinsicDist_def]; exact Γ.paramDist_nonneg _ _
  have hpow : (a + 2 * r) ^ T.order j ≤ (2 : ℝ) ^ T.mStar * (a + r) ^ T.order j := by
    calc (a + 2 * r) ^ T.order j ≤ (2 * (a + r)) ^ T.order j :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (2 : ℝ) ^ T.order j * (a + r) ^ T.order j := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ T.mStar * (a + r) ^ T.order j :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (T.order_bounds j).2)
            (by positivity)
  have hC_ge : c₂ * (2 : ℝ) ^ (T.mStar + 1) / c₁ ≤ C_dbl := le_max_right _ _
  have hreal : (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal ≤
      C_dbl * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := by
    calc (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal
        ≤ c₂ * (2 * r) * (a + 2 * r) ^ T.order j := h2
      _ ≤ c₂ * (2 * r) * ((2 : ℝ) ^ T.mStar * (a + r) ^ T.order j) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (c₂ * (2 : ℝ) ^ (T.mStar + 1) / c₁) * (c₁ * r * (a + r) ^ T.order j) := by
          rw [pow_succ']; field_simp
      _ ≤ C_dbl * (c₁ * r * (a + r) ^ T.order j) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ ≤ C_dbl * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal :=
          mul_le_mul_of_nonneg_left h1 hC_pos.le
  rw [← ENNReal.ofReal_toReal (Γ.turningMeasure_ne_top (Γ.intrinsicBall ξ (2 * r))),
    ← ENNReal.ofReal_toReal (Γ.turningMeasure_ne_top (Γ.intrinsicBall ξ r)),
    ← ENNReal.ofReal_mul hC_pos.le]
  exact ENNReal.ofReal_le_ofReal hreal

end

/-! ### 3. Finite-Type Lower Growth (`lem:finite-type-lower-growth`), Doubling, and Local Scales -/

/-- Lemma `lem:finite-type-lower-growth` and Equation `eq:lower-growth`: given parameters
`mStar : ℕ`, `rFt > 0`, and `aFt ≥ 1`, there exist `r_lg := rFt / 4 > 0` and `c_lg > 0` depending
only on `(mStar, rFt, aFt)` such that for every `Γ : ConvexPlanarCurve` and
`T : Γ.QuantitativeFiniteTypeData` with `T.mStar = mStar`, `T.rFt = rFt`, and `T.aFt = aFt`,
every `ξ ∈ Γ` and `0 < r' ≤ r ≤ r_lg` satisfy
`μ_κ(B_Γ(ξ, r')) / μ_κ(B_Γ(ξ, r)) ≥ c_lg * (r' / r) ^ (mStar + 1)`. -/
theorem finiteType_lower_growth (mStar : ℕ) {rFt aFt : ℝ}
    (hrFt : 0 < rFt) (haFt : 1 ≤ aFt) :
    ∃ r_lg c_lg : ℝ, 0 < r_lg ∧ r_lg ≤ rFt ∧ 0 < c_lg ∧
      ∀ (Γ : ConvexPlanarCurve) (T : Γ.QuantitativeFiniteTypeData),
        T.mStar = mStar → T.rFt = rFt → T.aFt = aFt →
        ∀ ξ ∈ Γ.carrier, ∀ r' r : ℝ, 0 < r' → r' ≤ r → r ≤ r_lg →
          c_lg * (r' / r) ^ (mStar + 1) ≤
            (Γ.turningMeasure (Γ.intrinsicBall ξ r')).toReal /
              (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := by
  have haFt_pos : 0 < aFt := lt_of_lt_of_le zero_lt_one haFt
  set c₁ : ℝ := aFt⁻¹ / (8 * (6 : ℝ) ^ mStar)
  set c₂ : ℝ := 2 * aFt
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  set r_lg := rFt / 4
  set c_lg := min (c₁ / c₂) (1 / (2 * aFt ^ 2))
  have hr_lg : 0 < r_lg := by dsimp [r_lg]; linarith
  have hc_lg : 0 < c_lg := lt_min (div_pos hc₁ hc₂) (by positivity)
  refine ⟨r_lg, c_lg, hr_lg, by dsimp [r_lg]; linarith, hc_lg, ?_⟩
  intro Γ T hm hr ha ξ hξ r' r hr'0 hrr hr_le
  have hnear := Γ.turningMeasure_near_flatPoint_bounds T
  rw [hm, ha] at hnear
  have hr_le_ft : r ≤ T.rFt / 4 := by dsimp [r_lg] at hr_le; linarith [hr]
  have hr'_le_ft : r' ≤ T.rFt / 4 := hrr.trans hr_le_ft
  have hr0 : 0 < r := lt_of_lt_of_le hr'0 hrr
  have hmu_r_pos : 0 < (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal :=
    ENNReal.toReal_pos (Γ.turningMeasure_intrinsicBall_pos_of_pos hξ hr0).ne'
      (Γ.turningMeasure_ne_top _)
  have hratio_le1 : r' / r ≤ 1 := (div_le_one hr0).mpr hrr
  have hratio_pos : 0 < r' / r := div_pos hr'0 hr0
  by_cases hflat : ∃ j : Fin T.nFlat, ξ ∈ Γ.intrinsicBall (T.flatPoint j) (2 * T.rFt)
  · rcases hflat with ⟨j, hj_mem⟩
    have hb' := (hnear j ξ hj_mem r' hr'0 (by linarith [hr'_le_ft, T.rFt_pos])).1
    have hb := (hnear j ξ hj_mem r hr0 (by linarith [hr_le_ft, T.rFt_pos])).2
    set a := Γ.intrinsicDist ξ (T.flatPoint j)
    have ha_nn : 0 ≤ a := by dsimp [a]; rw [intrinsicDist_def]; exact Γ.paramDist_nonneg _ _
    have har_pos : 0 < a + r := by linarith
    have hquot : r' / r ≤ (a + r') / (a + r) := by
      rw [div_le_div_iff₀ hr0 har_pos]; nlinarith
    have hpow1 : (r' / r) ^ T.order j ≤ ((a + r') / (a + r)) ^ T.order j :=
      pow_le_pow_left₀ hratio_pos.le hquot _
    have hpow2 : (r' / r) ^ (mStar + 1) ≤ (r' / r) ^ (T.order j + 1) :=
      pow_le_pow_of_le_one hratio_pos.le hratio_le1
        (Nat.add_le_add_right (hm ▸ (T.order_bounds j).2) 1)
    rw [le_div_iff₀ hmu_r_pos]
    calc c_lg * (r' / r) ^ (mStar + 1) * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal
        ≤ (c₁ / c₂) * (r' / r) ^ (T.order j + 1) *
            (c₂ * r * (a + r) ^ T.order j) := by
          refine mul_le_mul (mul_le_mul (min_le_left _ _) hpow2 (by positivity)
            (div_nonneg hc₁.le hc₂.le)) hb (by positivity) (by positivity)
      _ = c₁ * r' * ((r' / r) ^ T.order j * (a + r) ^ T.order j) := by
          rw [pow_succ']; field_simp
      _ ≤ c₁ * r' * (((a + r') / (a + r)) ^ T.order j * (a + r) ^ T.order j) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow1 (by positivity)) (by positivity)
      _ = c₁ * r' * (a + r') ^ T.order j := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ har_pos.ne')]
      _ ≤ (Γ.turningMeasure (Γ.intrinsicBall ξ r')).toReal := hb'
  · push Not at hflat
    have haway_ball : ∀ ρ : ℝ, ρ ≤ r_lg → ∀ η ∈ Γ.intrinsicBall ξ ρ,
        aFt⁻¹ ≤ Γ.curvatureAt η ∧ Γ.curvatureAt η ≤ aFt := by
      intro ρ hρ η hη
      rw [intrinsicBall_def, Set.mem_ofPred_eq] at hη
      rw [← ha]
      refine T.curvature_away η hη.1 fun j hj_in ↦ ?_
      apply hflat j
      rw [intrinsicBall_def, Set.mem_ofPred_eq] at hj_in ⊢
      refine ⟨hξ, ?_⟩
      have htri := Γ.intrinsicDist_triangle (T.flatPoint j) η ξ
      rw [Γ.intrinsicDist_comm η ξ] at htri
      dsimp [r_lg] at hρ
      linarith [hj_in.2, hη.2, hr, T.rFt_pos]
    have hb' := (Γ.turningMeasure_intrinsicBall_bounds_of_curvature hξ hr'0
      (by linarith [hr'_le_ft, T.eight_mul_rFt_le]) (by positivity) haFt_pos.le
      (haway_ball r' (hrr.trans hr_le))).1
    have hb := (Γ.turningMeasure_intrinsicBall_bounds_of_curvature hξ hr0
      (by linarith [hr_le_ft, T.eight_mul_rFt_le]) (by positivity) haFt_pos.le
      (haway_ball r hr_le)).2
    have hpow : (r' / r) ^ (mStar + 1) ≤ r' / r := by
      calc (r' / r) ^ (mStar + 1) ≤ (r' / r) ^ 1 :=
            pow_le_pow_of_le_one hratio_pos.le hratio_le1 (Nat.le_add_left 1 mStar)
        _ = r' / r := pow_one _
    rw [le_div_iff₀ hmu_r_pos]
    calc c_lg * (r' / r) ^ (mStar + 1) * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal
        ≤ (1 / (2 * aFt ^ 2)) * (r' / r) * (2 * aFt * r) := by
          refine mul_le_mul (mul_le_mul (min_le_right _ _) hpow (by positivity) (by positivity))
            hb (by positivity) (by positivity)
      _ = aFt⁻¹ * r' := by field_simp
      _ ≤ (Γ.turningMeasure (Γ.intrinsicBall ξ r')).toReal := hb'

section

variable (Γ : ConvexPlanarCurve)

/-- Every curve equipped with quantitative finite-type data satisfies `IsLocallyDoubling`. -/
theorem isLocallyDoubling_of_quantitativeFiniteTypeData (T : Γ.QuantitativeFiniteTypeData) :
    ∃ D : ℝ, 1 ≤ D ∧ Γ.IsLocallyDoubling D := by
  obtain ⟨r_lg, c_lg, hr_lg_pos, _, hc_lg_pos, hlg_all⟩ :=
    finiteType_lower_growth T.mStar T.rFt_pos T.one_le_aFt
  have hlg := hlg_all Γ T rfl rfl rfl
  set r₀ := min (r_lg / 2) Γ.structuralRadius
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr_lg_pos) Γ.structuralRadius_pos
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := Γ.exists_pos_le_terminalProd hr₀_pos
    (by linarith [min_le_right (r_lg / 2) Γ.structuralRadius, Γ.structuralRadius_pos])
  set D := max 1 (max ((2 : ℝ) ^ (T.mStar + 1) / c_lg) (2 * Real.pi * r₀ / m₀))
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  refine ⟨D, hD_ge1, (Γ.isLocallyDoubling_iff D).mpr ⟨hD_ge1, fun ξ hξ r hr0 h2r ↦ ?_⟩⟩
  rcases le_or_gt (2 * r) r_lg with hsmall | hlarge
  · have h1 := hlg ξ hξ r (2 * r) hr0 (by linarith) hsmall
    have hmu2_pos : 0 < (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal :=
      ENNReal.toReal_pos (Γ.turningMeasure_intrinsicBall_pos_of_pos hξ (by positivity)).ne'
        (Γ.turningMeasure_ne_top _)
    rw [le_div_iff₀ hmu2_pos, show r / (2 * r) = 2⁻¹ by field_simp, inv_pow] at h1
    have hD_ge : (2 : ℝ) ^ (T.mStar + 1) / c_lg ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have hreal : (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal ≤
        D * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := by
      have hmul : (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal ≤
          ((2 : ℝ) ^ (T.mStar + 1) / c_lg) * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := by
        have h2 := mul_le_mul_of_nonneg_left h1
          (div_nonneg (show 0 ≤ (2 : ℝ) ^ (T.mStar + 1) by positivity) hc_lg_pos.le)
        have hcancel : ((2 : ℝ) ^ (T.mStar + 1) / c_lg) *
            (c_lg * ((2 : ℝ) ^ (T.mStar + 1))⁻¹ *
              (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal) =
            (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal := by field_simp
        rwa [hcancel] at h2
      exact hmul.trans (mul_le_mul_of_nonneg_right hD_ge ENNReal.toReal_nonneg)
    rw [← ENNReal.ofReal_toReal (Γ.turningMeasure_ne_top (Γ.intrinsicBall ξ (2 * r))),
      ← ENNReal.ofReal_toReal (Γ.turningMeasure_ne_top (Γ.intrinsicBall ξ r)),
      ← ENNReal.ofReal_mul hD_pos.le]
    exact ENNReal.ofReal_le_ofReal hreal
  · have hr_ge : r₀ ≤ r := (min_le_left _ _).trans (by linarith)
    have hlo : m₀ / r₀ ≤ (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := by
      have hm := hm₀ ξ hξ
      rw [terminalProd_def] at hm
      have hdiv : m₀ / r₀ ≤ (Γ.turningMeasure (Γ.intrinsicBall ξ r₀)).toReal := by
        rw [div_le_iff₀ hr₀_pos]; linarith
      exact hdiv.trans (ENNReal.toReal_mono (Γ.turningMeasure_ne_top _)
        (measure_mono (Γ.intrinsicBall_mono hr_ge)))
    have hhi : (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal ≤ 2 * Real.pi := by
      have h1 : Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r)) ≤ Γ.turningMeasure Set.univ :=
        measure_mono (Set.subset_univ _)
      have h2 : Γ.turningMeasure Set.univ = ENNReal.ofReal (Γ.angle Γ.length - Γ.angle 0) := by
        rw [turningMeasure_def,
          Measure.map_apply_of_aemeasurable Γ.aemeasurable_pos_turning MeasurableSet.univ,
          preimage_univ, Γ.paramTurningMeasure_univ]
      have hnn : 0 ≤ Γ.angle Γ.length - Γ.angle 0 := sub_nonneg.mpr
        (Γ.strictMonoOn_angle.monotoneOn (Γ.Icc_subset_paramDomain ⟨le_rfl, Γ.length_pos.le⟩)
          (Γ.Icc_subset_paramDomain ⟨Γ.length_pos.le, le_rfl⟩) Γ.length_pos.le)
      calc (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal
          ≤ (Γ.turningMeasure Set.univ).toReal :=
            ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) h1
        _ = Γ.angle Γ.length - Γ.angle 0 := by rw [h2, ENNReal.toReal_ofReal hnn]
        _ ≤ 2 * Real.pi := Γ.total_turning_le
    have hD_ge : 2 * Real.pi * r₀ / m₀ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    have hreal : (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal ≤
        D * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := by
      calc (Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r))).toReal
          ≤ 2 * Real.pi := hhi
        _ = (2 * Real.pi * r₀ / m₀) * (m₀ / r₀) := by field_simp
        _ ≤ D * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal :=
            mul_le_mul hD_ge hlo (by positivity) hD_pos.le
    rw [← ENNReal.ofReal_toReal (Γ.turningMeasure_ne_top (Γ.intrinsicBall ξ (2 * r))),
      ← ENNReal.ofReal_toReal (Γ.turningMeasure_ne_top (Γ.intrinsicBall ξ r)),
      ← ENNReal.ofReal_mul hD_pos.le]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Local finite-type terminal scale and cutoff asymptotics (Equations `eq:ell-finite-type` and
`eq:rho-finite-type`, plus the single finite-type threshold $R_{\mathrm{ft}}$ of Section 2.6):
given `T : Γ.QuantitativeFiniteTypeData`, there exist `R_ft ≥ Γ.terminalThreshold`,
`r_lg > 0`, and `c₁, c₂, c₃, c₄ > 0` such that for all `R ≥ R_ft`:
- `Γ.terminalScale R ξ ≤ min T.rFt r_lg` for all `ξ ∈ Γ.carrier`;
- on each flat-point neighborhood `B_Γ(ζ_j, 2 r_ft)` with `m = T.order j`,
  `r_R(ξ) ≍ R^{-1/2} (d_Γ(ξ, ζ_j) + R^{-1/(m + 2)})^{-m/2}` and
  `ρ_R(ξ) ≍ R^{-1/2} (d_Γ(ξ, ζ_j) + R^{-1/(m + 2)})^{m/2}`. -/
theorem finiteType_local_terminalScale_asymp (T : Γ.QuantitativeFiniteTypeData) :
    ∃ R_ft r_lg c₁ c₂ c₃ c₄ : ℝ,
      Γ.terminalThreshold ≤ R_ft ∧ 0 < r_lg ∧ r_lg ≤ T.rFt ∧
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      (∀ R : ℝ, R_ft ≤ R → ∀ ξ ∈ Γ.carrier, Γ.terminalScale R ξ ≤ min T.rFt r_lg) ∧
      (∀ j : Fin T.nFlat, ∀ R : ℝ, R_ft ≤ R →
        ∀ ξ ∈ Γ.intrinsicBall (T.flatPoint j) (2 * T.rFt),
          let m : ℝ := T.order j
          let d := Γ.intrinsicDist ξ (T.flatPoint j) + R ^ (-(1 / (m + 2)))
          (c₁ * (R ^ (-(1 / 2 : ℝ)) * d ^ (-m / 2)) ≤ Γ.terminalScale R ξ ∧
            Γ.terminalScale R ξ ≤ c₂ * (R ^ (-(1 / 2 : ℝ)) * d ^ (-m / 2))) ∧
          (c₃ * (R ^ (-(1 / 2 : ℝ)) * d ^ (m / 2)) ≤ Γ.terminalCutoff R ξ ∧
            Γ.terminalCutoff R ξ ≤ c₄ * (R ^ (-(1 / 2 : ℝ)) * d ^ (m / 2)))) := by
  obtain ⟨b₁, b₂, _, hb₁, hb₂, _, hnear, _⟩ := Γ.turningMeasure_near_flatPoint T
  obtain ⟨r_lg, _, hr_lg_pos, hr_lg_le, _, _⟩ :=
    finiteType_lower_growth T.mStar T.rFt_pos T.one_le_aFt
  set r_cap := min (min T.rFt r_lg) Γ.structuralRadius
  have hr_cap_pos : 0 < r_cap :=
    lt_min (lt_min T.rFt_pos hr_lg_pos) Γ.structuralRadius_pos
  obtain ⟨m_cap, hm_cap_pos, hm_cap⟩ := Γ.exists_pos_le_terminalProd hr_cap_pos
    (by linarith [min_le_right (min T.rFt r_lg) Γ.structuralRadius, Γ.structuralRadius_pos])
  set R_ft := max Γ.terminalThreshold m_cap⁻¹
  have hR_ft_ge : Γ.terminalThreshold ≤ R_ft := le_max_left _ _
  have hR_ft_ge1 : 1 ≤ R_ft := Γ.one_le_terminalThreshold.trans hR_ft_ge
  have hscale_cap : ∀ R : ℝ, R_ft ≤ R → ∀ ξ ∈ Γ.carrier, Γ.terminalScale R ξ ≤ r_cap := by
    intro R hR ξ hξ
    have hR_geT : Γ.terminalThreshold ≤ R := hR_ft_ge.trans hR
    have hRpos : 0 < R := by linarith
    have hprod_le : Γ.terminalProd ξ (Γ.terminalScale R ξ) ≤ Γ.terminalProd ξ r_cap := by
      rw [Γ.terminalProd_terminalScale_eq hR_geT hξ]
      have h1 : m_cap⁻¹ ≤ R := (le_max_right _ _).trans hR
      have h2 : R⁻¹ ≤ m_cap := by simpa using (inv_le_comm₀ hRpos hm_cap_pos).mpr h1
      exact h2.trans (hm_cap ξ hξ)
    by_contra hgt
    push Not at hgt
    have hlt := Γ.strictMonoOn_terminalProd hξ
      ⟨hr_cap_pos.le, (min_le_right _ _).trans (by linarith [Γ.structuralRadius_pos])⟩
      ⟨(Γ.terminalScale_pos R hξ).le, (Γ.terminalScale_le_structuralRadius R hξ).trans
        (by linarith [Γ.structuralRadius_pos])⟩ hgt
    dsimp only at hlt; linarith
  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-((T.mStar : ℝ) / 2 + 1)) := ⟨_, rfl⟩
  have hα_pos : 0 < α := hα_def ▸ by positivity
  have hα_le1 : α ≤ 1 := hα_def ▸
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  obtain ⟨c₁, hc₁_def⟩ : ∃ x : ℝ, x = min 1 (Real.sqrt ((b₂ * (2 : ℝ) ^ T.mStar)⁻¹)) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂_def⟩ : ∃ x : ℝ, x = max 1 (Real.sqrt (2 / (b₁ * α ^ T.mStar))) := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := hc₁_def ▸ lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hc₂_ge1 : 1 ≤ c₂ := hc₂_def ▸ le_max_left _ _
  have hc₂ : 0 < c₂ := lt_of_lt_of_le zero_lt_one hc₂_ge1
  have hc₁_le1 : c₁ ≤ 1 := hc₁_def ▸ min_le_left _ _
  have hc₁_sq : c₁ ^ 2 ≤ (b₂ * (2 : ℝ) ^ T.mStar)⁻¹ := by
    have h1 : c₁ ≤ Real.sqrt ((b₂ * (2 : ℝ) ^ T.mStar)⁻¹) := hc₁_def ▸ min_le_right _ _
    exact (pow_le_pow_left₀ hc₁.le h1 2).trans_eq (Real.sq_sqrt (by positivity))
  have hc₂_sq : 2 / (b₁ * α ^ T.mStar) ≤ c₂ ^ 2 := by
    have h1 : Real.sqrt (2 / (b₁ * α ^ T.mStar)) ≤ c₂ := hc₂_def ▸ le_max_right _ _
    exact (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2)
  refine ⟨R_ft, r_lg, c₁, c₂, c₂⁻¹, c₁⁻¹, hR_ft_ge, hr_lg_pos, hr_lg_le,
    hc₁, hc₂, inv_pos.mpr hc₂, inv_pos.mpr hc₁,
    fun R hR ξ hξ ↦ (hscale_cap R hR ξ hξ).trans (min_le_left _ _), ?_⟩
  intro j R hR ξ hξ_ball
  dsimp only
  have hξ : ξ ∈ Γ.carrier := by
    rw [intrinsicBall_def, Set.mem_ofPred_eq] at hξ_ball; exact hξ_ball.1
  have hR_geT : Γ.terminalThreshold ≤ R := hR_ft_ge.trans hR
  have hR1 : 1 ≤ R := hR_ft_ge1.trans hR
  have hRpos : 0 < R := by linarith
  set m_nat := T.order j
  obtain ⟨m, hm_def⟩ : ∃ x : ℝ, x = (m_nat : ℝ) := ⟨_, rfl⟩
  have hm_nn : 0 ≤ m := hm_def ▸ Nat.cast_nonneg m_nat
  have hm_le : m_nat ≤ T.mStar := (T.order_bounds j).2
  have hm_real_le : m ≤ (T.mStar : ℝ) := hm_def ▸ Nat.cast_le.mpr hm_le
  obtain ⟨a, ha_def⟩ : ∃ x : ℝ, x = Γ.intrinsicDist ξ (T.flatPoint j) := ⟨_, rfl⟩
  have ha_nn : 0 ≤ a := by rw [ha_def, intrinsicDist_def]; exact Γ.paramDist_nonneg _ _
  obtain ⟨rf, hrf_def⟩ : ∃ x : ℝ, x = R ^ (-(1 / (m + 2))) := ⟨_, rfl⟩
  have hrf_pos : 0 < rf := hrf_def ▸ Real.rpow_pos_of_pos hRpos _
  obtain ⟨d, hd_def⟩ : ∃ x : ℝ, x = a + rf := ⟨_, rfl⟩
  have hd_pos : 0 < d := by linarith
  obtain ⟨ℓ, hℓ_def⟩ : ∃ x : ℝ, x = R ^ (-(1 / 2 : ℝ)) * d ^ (-m / 2) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ_def⟩ : ∃ x : ℝ, x = R ^ (-(1 / 2 : ℝ)) * d ^ (m / 2) := ⟨_, rfl⟩
  have hℓ_pos : 0 < ℓ := hℓ_def ▸ by positivity
  have hρ_pos : 0 < ρ := hρ_def ▸ by positivity
  have hℓ_mul_ρ : ℓ * ρ = R⁻¹ := by
    rw [hℓ_def, hρ_def]
    have h1 : R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ)) = R⁻¹ := by
      rw [← Real.rpow_add hRpos]; norm_num; rw [Real.rpow_neg_one]
    have h2 : d ^ (-m / 2) * d ^ (m / 2) = 1 := by
      rw [← Real.rpow_add hd_pos, show -m / 2 + m / 2 = 0 by ring, Real.rpow_zero]
    calc (R ^ (-(1 / 2 : ℝ)) * d ^ (-m / 2)) * (R ^ (-(1 / 2 : ℝ)) * d ^ (m / 2))
        = (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ))) * (d ^ (-m / 2) * d ^ (m / 2)) := by ring
      _ = R⁻¹ := by rw [h1, h2, mul_one]
  have hℓ_sq : ℓ ^ 2 * d ^ m_nat = R⁻¹ := by
    have hd_pow : d ^ m_nat = d ^ m := by rw [hm_def, Real.rpow_natCast]
    rw [hd_pow, hℓ_def]
    rw [mul_pow, ← Real.rpow_natCast (R ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hRpos.le,
      ← Real.rpow_natCast (d ^ (-m / 2)) 2, ← Real.rpow_mul hd_pos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
      show -m / 2 * (2 : ℕ) = -m by push_cast; ring,
      Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero,
      mul_one]
  have hRhalf_rf : R ^ (-(1 / 2 : ℝ)) = rf ^ ((m + 2) / 2) := by
    rw [hrf_def, ← Real.rpow_mul hRpos.le]; congr 1
    have hm2 : m + 2 ≠ 0 := by positivity
    field_simp
  have hℓ_ratio : ℓ = d * (rf / d) ^ ((m + 2) / 2) := by
    rw [hℓ_def, hRhalf_rf, Real.div_rpow hrf_pos.le hd_pos.le,
      div_eq_mul_inv (rf ^ ((m + 2) / 2)) (d ^ ((m + 2) / 2)), ← Real.rpow_neg hd_pos.le]
    calc rf ^ ((m + 2) / 2) * d ^ (-m / 2)
        = rf ^ ((m + 2) / 2) * (d ^ (1 : ℝ) * d ^ (-((m + 2) / 2))) := by
            congr 1; rw [← Real.rpow_add hd_pos]; congr 1; ring
      _ = rf ^ ((m + 2) / 2) * (d * d ^ (-((m + 2) / 2))) := by rw [Real.rpow_one]
      _ = d * (rf ^ ((m + 2) / 2) * d ^ (-((m + 2) / 2))) := by ring
  have hℓ_le_d : ℓ ≤ d := by
    have h1 : (rf / d) ^ ((m + 2) / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hd_pos).mpr (by linarith)) (by positivity)
    rw [hℓ_ratio]; exact mul_le_of_le_one_right hd_pos.le h1
  have htℓ_lo : α * d ≤ a + ℓ := by
    have hexp_le : α ≤ (2 : ℝ) ^ (-((m + 2) / 2)) := by
      rw [hα_def]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rcases le_or_gt rf a with hrf_a | ha_rf
    · have h2le : (2 : ℝ) ^ (-((m + 2) / 2)) ≤ 1 / 2 := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hle_half : α ≤ 1 / 2 := hexp_le.trans h2le
      have h1 : α * d ≤ (1 / 2) * d := mul_le_mul_of_nonneg_right hle_half hd_pos.le
      linarith
    · have hhalf : 1 / 2 ≤ rf / d := by
        rw [div_le_div_iff₀ (by norm_num) hd_pos]; linarith
      have hpow : (2 : ℝ) ^ (-((m + 2) / 2)) ≤ (rf / d) ^ ((m + 2) / 2) := by
        have h2 : (2 : ℝ) ^ (-((m + 2) / 2)) = (1 / 2 : ℝ) ^ ((m + 2) / 2) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        rw [h2]; exact Real.rpow_le_rpow (by norm_num) hhalf (by positivity)
      have hle_ℓ : α * d ≤ ℓ := by
        rw [hℓ_ratio, mul_comm d]
        exact mul_le_mul_of_nonneg_right (hexp_le.trans hpow) hd_pos.le
      linarith
  obtain ⟨rR, hrR_def⟩ : ∃ x : ℝ, x = Γ.terminalScale R ξ := ⟨_, rfl⟩
  have hrR_pos : 0 < rR := hrR_def ▸ Γ.terminalScale_pos R hξ
  have hrR_cap : rR ≤ r_cap := hrR_def ▸ hscale_cap R hR ξ hξ
  have hrR_ft : rR ≤ T.rFt := hrR_cap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hprod_eq : Γ.terminalProd ξ rR = R⁻¹ := hrR_def ▸ Γ.terminalProd_terminalScale_eq hR_geT hξ
  have hnear_rR := hnear j ξ hξ_ball rR hrR_pos hrR_ft
  rw [← ha_def] at hnear_rR
  have hscale_bounds : c₁ * ℓ ≤ rR ∧ rR ≤ c₂ * ℓ := by
    constructor
    · by_contra hlt
      push Not at hlt
      have hb : (Γ.turningMeasure (Γ.intrinsicBall ξ rR)).toReal ≤ b₂ * rR * (a + rR) ^ m_nat :=
        hnear_rR.2
      have had_le : a + rR ≤ 2 * d := by
        have h1 : rR < ℓ := lt_of_lt_of_le hlt (mul_le_of_le_one_left hℓ_pos.le hc₁_le1)
        linarith
      have hpow_le : (a + rR) ^ m_nat ≤ (2 : ℝ) ^ T.mStar * d ^ m_nat := by
        calc (a + rR) ^ m_nat ≤ (2 * d) ^ m_nat := pow_le_pow_left₀ (by positivity) had_le _
          _ = (2 : ℝ) ^ m_nat * d ^ m_nat := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ T.mStar * d ^ m_nat :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm_le) (by positivity)
      have hstrict_sq : rR ^ 2 < (c₁ * ℓ) ^ 2 := sq_lt_sq' (by linarith [mul_pos hc₁ hℓ_pos]) hlt
      have htp_lt : Γ.terminalProd ξ rR < R⁻¹ := by
        rw [terminalProd_def]
        calc rR * (Γ.turningMeasure (Γ.intrinsicBall ξ rR)).toReal
            ≤ rR * (b₂ * rR * (a + rR) ^ m_nat) := mul_le_mul_of_nonneg_left hb hrR_pos.le
          _ ≤ rR * (b₂ * rR * ((2 : ℝ) ^ T.mStar * d ^ m_nat)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hrR_pos.le
          _ = b₂ * (2 : ℝ) ^ T.mStar * d ^ m_nat * rR ^ 2 := by ring
          _ < b₂ * (2 : ℝ) ^ T.mStar * d ^ m_nat * (c₁ * ℓ) ^ 2 :=
              mul_lt_mul_of_pos_left hstrict_sq (by positivity)
          _ = (b₂ * (2 : ℝ) ^ T.mStar * c₁ ^ 2) * (ℓ ^ 2 * d ^ m_nat) := by ring
          _ = (b₂ * (2 : ℝ) ^ T.mStar * c₁ ^ 2) * R⁻¹ := by rw [hℓ_sq]
          _ ≤ (b₂ * (2 : ℝ) ^ T.mStar * (b₂ * (2 : ℝ) ^ T.mStar)⁻¹) * R⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hc₁_sq (by positivity)) (inv_nonneg.mpr hRpos.le)
          _ = R⁻¹ := by rw [mul_inv_cancel₀ (by positivity), one_mul]
      exact htp_lt.ne hprod_eq
    · by_contra hgt
      push Not at hgt
      have hb : b₁ * rR * (a + rR) ^ m_nat ≤ (Γ.turningMeasure (Γ.intrinsicBall ξ rR)).toReal :=
        hnear_rR.1
      have had_ge : α * d ≤ a + rR := by
        have h1 : ℓ ≤ c₂ * ℓ := le_mul_of_one_le_left hℓ_pos.le hc₂_ge1
        exact htℓ_lo.trans (add_le_add le_rfl (h1.trans hgt.le))
      have hpow_ge : α ^ T.mStar * d ^ m_nat ≤ (a + rR) ^ m_nat := by
        calc α ^ T.mStar * d ^ m_nat ≤ α ^ m_nat * d ^ m_nat :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα_pos.le hα_le1 hm_le)
                (by positivity)
          _ = (α * d) ^ m_nat := (mul_pow _ _ _).symm
          _ ≤ (a + rR) ^ m_nat := pow_le_pow_left₀ (by positivity) had_ge _
      have hsq_gt : (c₂ * ℓ) ^ 2 ≤ rR ^ 2 := pow_le_pow_left₀ (mul_nonneg hc₂.le hℓ_pos.le) hgt.le 2
      have htp_gt : 2 * R⁻¹ ≤ Γ.terminalProd ξ rR := by
        rw [terminalProd_def]
        calc 2 * R⁻¹ = (b₁ * α ^ T.mStar * (2 / (b₁ * α ^ T.mStar))) * (ℓ ^ 2 * d ^ m_nat) := by
              rw [mul_div_cancel₀ _ (by positivity), hℓ_sq]
          _ ≤ (b₁ * α ^ T.mStar * c₂ ^ 2) * (ℓ ^ 2 * d ^ m_nat) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hc₂_sq (by positivity)) (by positivity)
          _ = b₁ * α ^ T.mStar * d ^ m_nat * (c₂ * ℓ) ^ 2 := by ring
          _ ≤ b₁ * α ^ T.mStar * d ^ m_nat * rR ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_gt (by positivity)
          _ = rR * (b₁ * rR * (α ^ T.mStar * d ^ m_nat)) := by ring
          _ ≤ rR * (b₁ * rR * (a + rR) ^ m_nat) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow_ge (by positivity)) hrR_pos.le
          _ ≤ rR * (Γ.turningMeasure (Γ.intrinsicBall ξ rR)).toReal :=
              mul_le_mul_of_nonneg_left hb hrR_pos.le
      have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hRpos
      linarith
  have hcut_bounds : c₂⁻¹ * ρ ≤ Γ.terminalCutoff R ξ ∧ Γ.terminalCutoff R ξ ≤ c₁⁻¹ * ρ := by
    have hρ_eq : ρ = R⁻¹ / ℓ := (eq_div_iff hℓ_pos.ne').mpr (mul_comm ρ ℓ ▸ hℓ_mul_ρ)
    rw [terminalCutoff_def, ← hrR_def, hρ_eq]
    constructor
    · rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, ← mul_inv c₂]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hrR_pos hscale_bounds.2) (inv_nonneg.mpr hRpos.le)
    · rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, ← mul_inv c₁]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hc₁ hℓ_pos) hscale_bounds.1)
        (inv_nonneg.mpr hRpos.le)
  have hgoal_ℓ : R ^ (-(1 / 2 : ℝ)) *
      (Γ.intrinsicDist ξ (T.flatPoint j) + R ^ (-(1 / ((T.order j : ℝ) + 2)))) ^
        (-(T.order j : ℝ) / 2) = ℓ := by
    rw [hℓ_def, hd_def, hrf_def, ha_def, hm_def]
  have hgoal_ρ : R ^ (-(1 / 2 : ℝ)) *
      (Γ.intrinsicDist ξ (T.flatPoint j) + R ^ (-(1 / ((T.order j : ℝ) + 2)))) ^
        ((T.order j : ℝ) / 2) = ρ := by
    rw [hρ_def, hd_def, hrf_def, ha_def, hm_def]
  rw [hgoal_ℓ, hgoal_ρ, ← hrR_def]
  exact ⟨hscale_bounds, hcut_bounds⟩

/-! ### 4. Lower Growth From Doubling (`lem:doubling-lower-growth`) -/

/-- Lemma `lem:doubling-lower-growth` (Lower growth from doubling): if `Γ.IsLocallyDoubling D`,
then with `Q_D = Real.logb 2 D`, for all `ξ ∈ Γ` and `0 < r' ≤ r ≤ 2 * Γ.structuralRadius`,
`μ_κ(B_Γ(ξ, r')) / μ_κ(B_Γ(ξ, r)) ≥ D⁻¹ * (r' / r) ^ (Real.logb 2 D)`. -/
theorem doubling_lower_growth {D : ℝ} (hD : Γ.IsLocallyDoubling D) :
    ∀ ξ ∈ Γ.carrier, ∀ r' r : ℝ, 0 < r' → r' ≤ r → r ≤ 2 * Γ.structuralRadius →
      D⁻¹ * (r' / r) ^ Real.logb 2 D ≤
        (Γ.turningMeasure (Γ.intrinsicBall ξ r')).toReal /
          (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := by
  have hD1 : 1 ≤ D := (Γ.isLocallyDoubling_iff D).mp hD |>.1
  have hDpos : 0 < D := by linarith
  have step_dbl := (Γ.isLocallyDoubling_iff D).mp hD |>.2
  intro ξ hξ r' r hr'0 hrr hr2
  have hr0 : 0 < r := lt_of_lt_of_le hr'0 hrr
  have hquot_ge1 : 1 ≤ r / r' := (one_le_div hr'0).mpr hrr
  set n := ⌈Real.logb 2 (r / r')⌉₊
  have hn_ge : Real.logb 2 (r / r') ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < Real.logb 2 (r / r') + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hquot_ge1)
  have h2n_ge : r ≤ (2 : ℝ) ^ n * r' := by
    have h1 : r / r' = (2 : ℝ) ^ Real.logb 2 (r / r') :=
      (Real.rpow_logb (by norm_num) (by norm_num) (div_pos hr0 hr'0)).symm
    have h2 : (2 : ℝ) ^ Real.logb 2 (r / r') ≤ (2 : ℝ) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_ge
    rw [Real.rpow_natCast] at h2
    have h3 := mul_le_mul_of_nonneg_right (h1.le.trans h2) hr'0.le
    rwa [div_mul_cancel₀ _ hr'0.ne'] at h3
  have h2n_lt : (2 : ℝ) ^ n * r' < 2 * r := by
    have h1 : (2 : ℝ) ^ (n : ℝ) < (2 : ℝ) ^ (Real.logb 2 (r / r') + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn_lt
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) (div_pos hr0 hr'0)] at h1
    have h2 := mul_lt_mul_of_pos_right h1 hr'0
    calc (2 : ℝ) ^ n * r' < (r / r' * 2) * r' := h2
      _ = 2 * r := by field_simp
  have hiter : ∀ k : ℕ, (2 : ℝ) ^ k * r' ≤ 4 * Γ.structuralRadius →
      Γ.turningMeasure (Γ.intrinsicBall ξ ((2 : ℝ) ^ k * r')) ≤
        ENNReal.ofReal (D ^ k) * Γ.turningMeasure (Γ.intrinsicBall ξ r') := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc] at hk ⊢
      have h1 := step_dbl ξ hξ ((2 : ℝ) ^ m * r') (by positivity) hk
      have h2 := ih (by linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m) hr'0.le])
      calc Γ.turningMeasure (Γ.intrinsicBall ξ (2 * ((2 : ℝ) ^ m * r')))
          ≤ ENNReal.ofReal D * (ENNReal.ofReal (D ^ m) *
              Γ.turningMeasure (Γ.intrinsicBall ξ r')) := h1.trans (by gcongr)
        _ = ENNReal.ofReal (D ^ (m + 1)) * Γ.turningMeasure (Γ.intrinsicBall ξ r') := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hDpos.le, pow_succ']
  have hmu_enn : Γ.turningMeasure (Γ.intrinsicBall ξ r) ≤
      ENNReal.ofReal (D ^ n) * Γ.turningMeasure (Γ.intrinsicBall ξ r') :=
    (measure_mono (Γ.intrinsicBall_mono h2n_ge)).trans (hiter n (by linarith))
  have hmu_real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Γ.turningMeasure_ne_top _)) hmu_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hDpos.le n)] at hmu_real
  have hDn_le : D ^ n ≤ D * (r / r') ^ Real.logb 2 D := by
    have hlogD_nn : 0 ≤ Real.logb 2 D := Real.logb_nonneg (by norm_num) hD1
    have hD_eq : D = (2 : ℝ) ^ Real.logb 2 D :=
      (Real.rpow_logb (by norm_num) (by norm_num) hDpos).symm
    calc D ^ n = ((2 : ℝ) ^ Real.logb 2 D) ^ (n : ℝ) := by
          rw [← hD_eq, Real.rpow_natCast]
      _ = (2 : ℝ) ^ (Real.logb 2 D * (n : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 D * (Real.logb 2 (r / r') + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hn_lt.le hlogD_nn)
      _ = (2 : ℝ) ^ Real.logb 2 D * (2 : ℝ) ^ (Real.logb 2 (r / r') * Real.logb 2 D) := by
          rw [mul_add, mul_one, add_comm, Real.rpow_add (by norm_num), mul_comm (Real.logb 2 D)]
      _ = D * (r / r') ^ Real.logb 2 D := by
          rw [← hD_eq, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (div_pos hr0 hr'0)]
  have hmu_r_pos : 0 < (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal :=
    ENNReal.toReal_pos (Γ.turningMeasure_intrinsicBall_pos_of_pos hξ hr0).ne'
      (Γ.turningMeasure_ne_top _)
  have hprod_one : (r' / r) ^ Real.logb 2 D * (r / r') ^ Real.logb 2 D = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (r' / r) * (r / r') = 1 by field_simp, Real.one_rpow]
  rw [le_div_iff₀ hmu_r_pos]
  have hcomb : (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ≤
      D * (r / r') ^ Real.logb 2 D * (Γ.turningMeasure (Γ.intrinsicBall ξ r')).toReal :=
    hmu_real.trans (mul_le_mul_of_nonneg_right hDn_le ENNReal.toReal_nonneg)
  have hfac_nn : 0 ≤ D⁻¹ * (r' / r) ^ Real.logb 2 D :=
    mul_nonneg (inv_nonneg.mpr hDpos.le) (Real.rpow_nonneg (div_nonneg hr'0.le hr0.le) _)
  have hmul := mul_le_mul_of_nonneg_left hcomb hfac_nn
  calc D⁻¹ * (r' / r) ^ Real.logb 2 D * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal
      ≤ D⁻¹ * (r' / r) ^ Real.logb 2 D *
          (D * (r / r') ^ Real.logb 2 D *
            (Γ.turningMeasure (Γ.intrinsicBall ξ r')).toReal) := hmul
    _ = (D⁻¹ * D) * ((r' / r) ^ Real.logb 2 D * (r / r') ^ Real.logb 2 D) *
          (Γ.turningMeasure (Γ.intrinsicBall ξ r')).toReal := by ring
    _ = (Γ.turningMeasure (Γ.intrinsicBall ξ r')).toReal := by
          rw [inv_mul_cancel₀ hDpos.ne', hprod_one, one_mul, one_mul]

end

end ConvexPlanarCurve


/-! ### 5. Unit Circle Quantitative Finite-Type Instance -/

/-- Canonical quantitative finite-type data on the nondegenerate unit circle `unitCircleCurve`
with `nStar = 0`, `mStar = 0`, `nFlat = 0`, and `maxOrder = 0`. -/
noncomputable def unitCircleFiniteTypeData : unitCircleCurve.QuantitativeFiniteTypeData where
  nStar := 0
  mStar := 0
  rFt := unitCircleCurve.length / 8
  aFt := 1
  rFt_pos := div_pos unitCircleCurve.length_pos (by norm_num)
  eight_mul_rFt_le := by linarith
  one_le_aFt := le_rfl
  nFlat := 0
  nFlat_le := le_rfl
  flatPoint := Fin.elim0
  order := Fin.elim0
  flatPoint_mem := fun j ↦ Fin.elim0 j
  zeroSet_eq := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.range_eq_empty, Set.mem_empty_iff_false, iff_false, not_and]
    intro hξ
    rw [ConvexPlanarCurve.carrier_def] at hξ
    rcases hξ with ⟨t, ht, rfl⟩
    rw [unitCircleCurve.curvatureAt_pos ht, unitCircleCurve_curvature]
    exact one_ne_zero
  pairwiseDisjoint_balls := fun i ↦ Fin.elim0 i
  order_bounds := fun j ↦ Fin.elim0 j
  curvature_near_flat := fun j ↦ Fin.elim0 j
  curvature_away := by
    intro ξ hξ _
    rw [ConvexPlanarCurve.carrier_def] at hξ
    rcases hξ with ⟨t, ht, rfl⟩
    rw [unitCircleCurve.curvatureAt_pos ht, unitCircleCurve_curvature, inv_one]
    exact ⟨le_rfl, le_rfl⟩

@[simp]
lemma unitCircleFiniteTypeData_maxOrder : unitCircleFiniteTypeData.maxOrder = 0 :=
  unitCircleFiniteTypeData.maxOrder_eq_zero_of_isEmpty rfl

end Papers.arxiv_2609_20643
