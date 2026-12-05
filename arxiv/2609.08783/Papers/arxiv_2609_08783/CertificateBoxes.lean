module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08783.PolySpace
public import Papers.arxiv_2609_08783.ProjectionMatrices
public import Papers.arxiv_2609_08783.WitnessScreen
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Certificate Boxes, Unisolvent Point Configurations, and Screen Verification

Constructs the normalized certificate configuration `(B₀, B₀⁻, B₁, …, B_q)` inside `(0, 1)^d` and
the deterministic screening constants `(κ, v₀, h₀)` from Appendix A.2 of Dobriban, Mukherjee,
Robins, and Wang (`arXiv:2609.08783v1`), establishes `ℓ_∞`-box volume and close-pair
double-integral estimates (`eq:certificate-close-volume-new`), and proves that every certified
cell configuration passes the deterministic screens (`eq:certificate-unisolvency-new`,
`eq:certificate-screen-constants-new`).

## Main declarations

* `Papers.«arxiv-2609.08783».closedLinfBox`, `volume_closedLinfBox`: closed `ℓ_∞` boxes in `ℝ^d`
  and their Lebesgue volume `(2 r)^d`.
* `Papers.«arxiv-2609.08783».cert_close_pair_lintegral_bounds_of_measure`,
  `Papers.«arxiv-2609.08783».cert_close_pair_lintegral_weight_bounds`: upper and lower bounds for
  the close-pair double integral `∫_{B₀} ∫_{B₀} 1{‖u - v‖_∞ ≤ h/2}` (`m.tex:1216--1221, 1393`).
* `Papers.«arxiv-2609.08783».exists_unisolvent_points_openUnitCube`: existence of `q` points in
  `(0, 1)^d` with positive-definite polynomial Gram matrix (`m.tex:1195--1203`).
* `Papers.«arxiv-2609.08783».certBox0`, `certBox0Inner`, `certBox`, `certEta`, `certKappa`,
  `certV0`, `certH0`: pairwise disjoint open-cube certificate boxes and universal screening
  constants (`κ = η² / (2(q + 2))`, `v₀ = 1`, `h₀ > 0`).
* `Papers.«arxiv-2609.08783».certBox_unisolvency`,
  `Papers.«arxiv-2609.08783».certified_passes_screen`,
  `Papers.«arxiv-2609.08783».certified_cell_isGoodWitnessCell`: deterministic verification that
  certified `q + 2`-point configurations pass the Gram and pair screens (`m.tex:1260--1279`).

## Source correspondence

* `m.tex`, Appendix A.2 (`lem:pe-availability` proof, `eq:certificate-unisolvency-new`,
  `eq:certificate-close-volume-new`, `eq:certificate-screen-constants-new`, lines 1192--1279) and
  Appendix A.3 (`m.tex:1364, 1393--1398`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Basic `ℓ_∞` metric lemmas and closed `ℓ_∞` boxes -/

lemma linfNorm_add_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
  rw [linfNorm_def, linfNorm_def, linfNorm_def]
  exact norm_add_le x.ofLp y.ofLp

lemma linfNorm_sub_le {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    linfNorm (x - z) ≤ linfNorm (x - y) + linfNorm (y - z) := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact linfNorm_add_le (x - y) (y - z)

lemma linfNorm_pos_of_ne {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (h : x ≠ y) :
    0 < linfNorm (x - y) := by
  rw [linfNorm_def, norm_pos_iff]
  intro h0
  apply h
  ext j
  have hj := congrFun h0 j
  simpa [sub_eq_zero] using hj

lemma basis_dim_pos {d ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    0 < q := by
  have h1 := Module.finrank_eq_card_basis ψ
  have h2 := finrank_polyDegLeSubmodule d ℓ
  rw [Fintype.card_fin] at h1
  rw [← h1, h2]
  exact polyDim_pos d ℓ

/-- Closed `ℓ_∞` box `{x : E^d | ‖x - center‖_∞ ≤ radius}`. -/
noncomputable def closedLinfBox {d : ℕ} (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | linfNorm (x - center) ≤ radius}

lemma closedLinfBox_def {d : ℕ} (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) :
    closedLinfBox center radius = {x | linfNorm (x - center) ≤ radius} := by rfl

@[simp]
lemma mem_closedLinfBox_iff {d : ℕ} {center x : EuclideanSpace ℝ (Fin d)} {radius : ℝ} :
    x ∈ closedLinfBox center radius ↔ linfNorm (x - center) ≤ radius := by rfl

lemma isClosed_closedLinfBox {d : ℕ} (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) :
    IsClosed (closedLinfBox center radius) :=
  isClosed_le ((continuous_linfNorm d).comp (continuous_id.sub continuous_const)) continuous_const

lemma measurableSet_closedLinfBox {d : ℕ} (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) :
    MeasurableSet (closedLinfBox center radius) :=
  (isClosed_closedLinfBox center radius).measurableSet

lemma closedLinfBox_subset_closedLinfBox_of_le {d : ℕ} (center : EuclideanSpace ℝ (Fin d))
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : closedLinfBox center r₁ ⊆ closedLinfBox center r₂ :=
  fun _ hx => le_trans hx h

lemma closedLinfBox_add_subset {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)} {r₁ r₂ r : ℝ}
    (hu : u ∈ closedLinfBox v r₁) (hr : r₁ + r₂ ≤ r) :
    closedLinfBox u r₂ ⊆ closedLinfBox v r := by
  intro x hx
  rw [mem_closedLinfBox_iff] at hu hx ⊢
  exact (linfNorm_sub_le x u v).trans ((add_le_add hx hu).trans (by linarith))

theorem volume_closedLinfBox {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedLinfBox u r) = ENNReal.ofReal ((2 * r) ^ d) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.univ.pi (fun j : Fin d => Set.Icc (u j - r) (u j + r)) = closedLinfBox u r := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
      mem_closedLinfBox_iff, linfNorm_le_iff hr, PiLp.sub_apply]
    refine forall_congr' fun j => ?_
    rw [abs_sub_le_iff]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, show ∀ j : Fin d, u j + r - (u j - r) = 2 * r from fun j => by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

lemma volume_closedLinfBox_pos {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    0 < volume (closedLinfBox u r) := by
  rw [volume_closedLinfBox u hr.le]
  exact ENNReal.ofReal_pos.mpr (pow_pos (by positivity) d)

lemma volume_closedLinfBox_ne_top {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedLinfBox u r) ≠ ⊤ := by
  rw [volume_closedLinfBox u hr]
  exact ENNReal.ofReal_ne_top

/-! ### 2. Close-pair double integral bounds (`eq:certificate-close-volume-new`) -/

lemma measurableSet_closePairSet (d : ℕ) (r : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      linfNorm (p.1 - p.2) ≤ r} :=
  (isClosed_le ((continuous_linfNorm d).comp (continuous_fst.sub continuous_snd))
    continuous_const).measurableSet

/-- Upper and lower close-pair double-integral bounds for any measure `μ` bounded on `B₀` by
multiples `c_lo * volume ≤ μ ≤ c_hi * volume`. -/
theorem cert_close_pair_lintegral_bounds_of_measure {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d))
    {δ h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ δ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    {c_lo c_hi : ℝ≥0∞}
    (hμ : ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet A → A ⊆ closedLinfBox u₀ δ →
      c_lo * volume A ≤ μ A ∧ μ A ≤ c_hi * volume A) :
    c_lo ^ 2 * volume (closedLinfBox u₀ (δ / 2)) * ENNReal.ofReal (h ^ d) ≤
      (∫⁻ u in closedLinfBox u₀ δ, ∫⁻ v in closedLinfBox u₀ δ,
        (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ ∂μ) ∧
    (∫⁻ u in closedLinfBox u₀ δ, ∫⁻ v in closedLinfBox u₀ δ,
        (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ ∂μ) ≤
      c_hi ^ 2 * volume (closedLinfBox u₀ δ) * ENNReal.ofReal (h ^ d) := by
  have hB0 : MeasurableSet (closedLinfBox u₀ δ) := measurableSet_closedLinfBox u₀ δ
  have hB0_in : MeasurableSet (closedLinfBox u₀ (δ / 2)) := measurableSet_closedLinfBox u₀ (δ / 2)
  have hB0_sub : closedLinfBox u₀ (δ / 2) ⊆ closedLinfBox u₀ δ :=
    closedLinfBox_subset_closedLinfBox_of_le u₀ (by linarith)
  have hh2_nn : 0 ≤ h / 2 := by positivity
  have hvol_ball : ∀ u : EuclideanSpace ℝ (Fin d),
      volume (closedLinfBox u (h / 2)) = ENNReal.ofReal (h ^ d) := fun u => by
    rw [volume_closedLinfBox u hh2_nn, show 2 * (h / 2) = h by ring]
  have hinner_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      (∫⁻ v in closedLinfBox u₀ δ,
        (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ) =
        μ (closedLinfBox u₀ δ ∩ closedLinfBox u (h / 2)) := by
    intro u
    have hbox : MeasurableSet (closedLinfBox u (h / 2)) := measurableSet_closedLinfBox u (h / 2)
    have hcomm : (fun v => if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) =
        (closedLinfBox u (h / 2)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext v
      by_cases hv : linfNorm (v - u) ≤ h / 2
      · simp [hv, linfNorm_sub_comm u v]
      · simp [hv, linfNorm_sub_comm u v]
    rw [hcomm, lintegral_indicator hbox, Measure.restrict_restrict hbox]
    simp [Set.inter_comm]
  have hinner_meas : Measurable fun u : EuclideanSpace ℝ (Fin d) =>
      ∫⁻ v in closedLinfBox u₀ δ,
        (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ := by
    have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        if linfNorm (p.1 - p.2) ≤ h / 2 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_closePairSet d (h / 2)) measurable_const measurable_const
    exact hm.lintegral_prod_right'
  have hlow_pt : ∀ u ∈ closedLinfBox u₀ (δ / 2),
      c_lo * ENNReal.ofReal (h ^ d) ≤
        ∫⁻ v in closedLinfBox u₀ δ,
          (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ := by
    intro u hu
    rw [hinner_eq u]
    have hsub : closedLinfBox u (h / 2) ⊆ closedLinfBox u₀ δ :=
      closedLinfBox_add_subset hu (by linarith)
    rw [Set.inter_eq_right.mpr hsub]
    calc
      c_lo * ENNReal.ofReal (h ^ d) = c_lo * volume (closedLinfBox u (h / 2)) := by
          rw [hvol_ball u]
      _ ≤ μ (closedLinfBox u (h / 2)) :=
          (hμ (measurableSet_closedLinfBox u (h / 2)) hsub).1
  have hupp_pt : ∀ u ∈ closedLinfBox u₀ δ,
      (∫⁻ v in closedLinfBox u₀ δ,
        (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ) ≤
        c_hi * ENNReal.ofReal (h ^ d) := by
    intro u _
    rw [hinner_eq u]
    calc
      μ (closedLinfBox u₀ δ ∩ closedLinfBox u (h / 2))
          ≤ c_hi * volume (closedLinfBox u₀ δ ∩ closedLinfBox u (h / 2)) :=
          (hμ (hB0.inter (measurableSet_closedLinfBox u (h / 2))) Set.inter_subset_left).2
      _ ≤ c_hi * volume (closedLinfBox u (h / 2)) :=
          mul_le_mul' le_rfl (measure_mono Set.inter_subset_right)
      _ = c_hi * ENNReal.ofReal (h ^ d) := by rw [hvol_ball u]
  constructor
  · calc
      c_lo ^ 2 * volume (closedLinfBox u₀ (δ / 2)) * ENNReal.ofReal (h ^ d)
          = (c_lo * ENNReal.ofReal (h ^ d)) * (c_lo * volume (closedLinfBox u₀ (δ / 2))) := by
              ring
      _ ≤ (c_lo * ENNReal.ofReal (h ^ d)) * μ (closedLinfBox u₀ (δ / 2)) := by
          gcongr
          exact (hμ hB0_in hB0_sub).1
      _ = ∫⁻ _ in closedLinfBox u₀ (δ / 2), (c_lo * ENNReal.ofReal (h ^ d)) ∂μ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ u in closedLinfBox u₀ (δ / 2),
            (∫⁻ v in closedLinfBox u₀ δ,
              (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ) ∂μ :=
          setLIntegral_mono' hB0_in hlow_pt
      _ ≤ ∫⁻ u in closedLinfBox u₀ δ,
            (∫⁻ v in closedLinfBox u₀ δ,
              (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ) ∂μ :=
          lintegral_mono_set hB0_sub
  · calc
      (∫⁻ u in closedLinfBox u₀ δ,
          (∫⁻ v in closedLinfBox u₀ δ,
            (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ) ∂μ)
          ≤ ∫⁻ _ in closedLinfBox u₀ δ, (c_hi * ENNReal.ofReal (h ^ d)) ∂μ :=
          setLIntegral_mono' hB0 hupp_pt
      _ = (c_hi * ENNReal.ofReal (h ^ d)) * μ (closedLinfBox u₀ δ) := by
          rw [setLIntegral_const]
      _ ≤ (c_hi * ENNReal.ofReal (h ^ d)) * (c_hi * volume (closedLinfBox u₀ δ)) := by
          gcongr
          exact (hμ hB0 Subset.rfl).2
      _ = c_hi ^ 2 * volume (closedLinfBox u₀ δ) * ENNReal.ofReal (h ^ d) := by ring

/-- Weighted Lebesgue close-pair double-integral bounds for an intensity `g` satisfying
`c_lo ≤ g ≤ c_hi` on `B₀` (`m.tex:1216--1221, 1243--1246`). -/
theorem cert_close_pair_lintegral_weight_bounds {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d))
    {δ h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ δ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g)
    {c_lo c_hi : ℝ≥0∞} (hg_bounds : ∀ u ∈ closedLinfBox u₀ δ, c_lo ≤ g u ∧ g u ≤ c_hi) :
    c_lo ^ 2 * volume (closedLinfBox u₀ (δ / 2)) * ENNReal.ofReal (h ^ d) ≤
      (∫⁻ u in closedLinfBox u₀ δ, ∫⁻ v in closedLinfBox u₀ δ,
        (if linfNorm (u - v) ≤ h / 2 then g u * g v else 0)) ∧
    (∫⁻ u in closedLinfBox u₀ δ, ∫⁻ v in closedLinfBox u₀ δ,
        (if linfNorm (u - v) ≤ h / 2 then g u * g v else 0)) ≤
      c_hi ^ 2 * volume (closedLinfBox u₀ δ) * ENNReal.ofReal (h ^ d) := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (closedLinfBox u₀ δ)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := ν.withDensity g
  have hB0 : MeasurableSet (closedLinfBox u₀ δ) := measurableSet_closedLinfBox u₀ δ
  have hfin_ν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (volume_closedLinfBox_ne_top u₀ (by linarith)).lt_top
  have hμ : ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet A → A ⊆ closedLinfBox u₀ δ →
      c_lo * volume A ≤ μ A ∧ μ A ≤ c_hi * volume A := by
    intro A hA hA_sub
    rw [show μ A = ∫⁻ u in A, g u by
      rw [withDensity_apply _ hA, Measure.restrict_restrict hA, Set.inter_eq_left.mpr hA_sub]]
    constructor
    · calc
        c_lo * volume A = ∫⁻ _ in A, c_lo := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ u in A, g u := setLIntegral_mono' hA fun u hu => (hg_bounds u (hA_sub hu)).1
    · calc
        ∫⁻ u in A, g u ≤ ∫⁻ _ in A, c_hi :=
            setLIntegral_mono' hA fun u hu => (hg_bounds u (hA_sub hu)).2
        _ = c_hi * volume A := setLIntegral_const _ _
  have hres : (∫⁻ u in closedLinfBox u₀ δ, ∫⁻ v in closedLinfBox u₀ δ,
      (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ ∂μ) =
      ∫⁻ u in closedLinfBox u₀ δ, ∫⁻ v in closedLinfBox u₀ δ,
        (if linfNorm (u - v) ≤ h / 2 then g u * g v else 0) := by
    have hm_pair : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        if linfNorm (p.1 - p.2) ≤ h / 2 then g p.2 else 0 :=
      Measurable.ite (measurableSet_closePairSet d (h / 2)) (hg.comp measurable_snd)
        measurable_const
    have hinner : ∀ u, (∫⁻ v in closedLinfBox u₀ δ,
        (if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0) ∂μ) =
        ∫⁻ v in closedLinfBox u₀ δ,
          (if linfNorm (u - v) ≤ h / 2 then g v else 0) := by
      intro u
      have hm : Measurable fun v => if linfNorm (u - v) ≤ h / 2 then (1 : ℝ≥0∞) else 0 :=
        Measurable.ite
          (((continuous_linfNorm d).comp (continuous_const.sub continuous_id)).measurable
            measurableSet_Iic)
          measurable_const measurable_const
      rw [setLIntegral_withDensity_eq_setLIntegral_mul ν hg hm hB0,
        Measure.restrict_restrict hB0, Set.inter_self]
      refine setLIntegral_congr_fun hB0 fun v _ => ?_
      simp only [Pi.mul_apply]
      split_ifs <;> simp
    simp_rw [hinner]
    have hm_outer : Measurable fun u => ∫⁻ v in closedLinfBox u₀ δ,
        (if linfNorm (u - v) ≤ h / 2 then g v else 0) :=
      hm_pair.lintegral_prod_right'
    rw [setLIntegral_withDensity_eq_setLIntegral_mul ν hg hm_outer hB0,
      Measure.restrict_restrict hB0, Set.inter_self]
    refine setLIntegral_congr_fun hB0 fun u _ => ?_
    have hm_v : Measurable fun v => if linfNorm (u - v) ≤ h / 2 then g v else 0 :=
      hm_pair.comp (measurable_const.prodMk measurable_id)
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ hm_v]
    refine setLIntegral_congr_fun hB0 fun v _ => ?_
    split_ifs <;> simp
  simpa only [hres] using cert_close_pair_lintegral_bounds_of_measure u₀ hh_pos hh_le μ hμ

/-! ### 3. Existence of unisolvent points and open-cube certificate boxes -/

/-- Existence of `q` points `z_1, …, z_q ∈ (0, 1)^d` whose polynomial Gram matrix
`Φ(z)ᵀ Φ(z)` is strictly positive definite (`m.tex:1195--1203`). -/
theorem exists_unisolvent_points_openUnitCube {d ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    ∃ z : Fin q → EuclideanSpace ℝ (Fin d),
      (∀ r : Fin q, z r ∈ openUnitCube d) ∧
      Function.Injective z ∧
      0 < minGramEig ψ z := by
  have hq : 0 < q := basis_dim_pos ψ
  let evalVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) :=
    fun u => WithLp.toLp 2 (fun c : Fin q => (ψ c : EuclideanSpace ℝ (Fin d) → ℝ) u)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin q)) :=
    Submodule.span ℝ (evalVec '' openUnitCube d)
  have hW_top : W = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro a ha
    rw [Submodule.mem_orthogonal] at ha
    have hvan : ∀ u ∈ openUnitCube d,
        ∑ c : Fin q, a c * (ψ c : EuclideanSpace ℝ (Fin d) → ℝ) u = 0 := by
      intro u hu
      have hin : inner ℝ (evalVec u) a = 0 :=
        ha (evalVec u) (Submodule.subset_span ⟨u, hu, rfl⟩)
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hin
      simpa [evalVec, dotProduct, mul_comm] using hin
    have ha0 := basis_eq_zero_of_eq_zero_on_openUnitCube ψ hvan
    rw [Submodule.mem_bot]
    ext c
    exact congrFun ha0 c
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent ℝ (evalVec '' openUnitCube d)
  have hb_fin : Finite b := hb_li.finite
  let _ : Fintype b := Fintype.ofFinite b
  let B : Module.Basis b ℝ (EuclideanSpace ℝ (Fin q)) :=
    Module.Basis.mk hb_li (by
      rw [top_le_iff, Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span]
      exact hW_top)
  have hcard : Fintype.card b = q := by
    rw [← Module.finrank_eq_card_basis B, finrank_euclideanSpace_fin]
  let e : Fin q ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ r : Fin q, ∃ u ∈ openUnitCube d, evalVec u = (e r).1 := fun r =>
    hb_sub (e r).2
  choose z hz_cube hz_eval using hex
  have hz_inj : Function.Injective z := by
    intro r s hrs
    have heq : (e r).1 = (e s).1 := by rw [← hz_eval r, ← hz_eval s, hrs]
    exact e.injective (Subtype.ext heq)
  have hposdef : (gramMatrix ψ z).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨gramMatrix_isHermitian ψ z, fun x hx => ?_⟩
    have hx_orth : WithLp.toLp 2 x ≠ 0 := by
      intro h0
      apply hx
      ext c
      exact congrArg (fun v : EuclideanSpace ℝ (Fin q) => v c) h0
    have hnot : ¬ (∀ r : Fin q, (designMatrix ψ z *ᵥ x) r = 0) := by
      intro hall
      have hmem : WithLp.toLp 2 x ∈ (Submodule.span ℝ b)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        refine Submodule.span_induction (p := fun y _ => inner ℝ y (WithLp.toLp 2 x) = 0)
          ?_ (by simp) (fun _ _ _ _ h1 h2 => by simp [inner_add_left, h1, h2])
          (fun c _ _ h1 => by simp [inner_smul_left, h1]) hw
        intro y hy
        let r := e.symm ⟨y, hy⟩
        have hy_eval : evalVec (z r) = y := by
          simpa [r] using hz_eval (e.symm ⟨y, hy⟩)
        have hr0 := hall r
        rw [← hy_eval, EuclideanSpace.inner_eq_star_dotProduct]
        simpa [evalVec, dotProduct, Matrix.mulVec, designMatrix_apply, mul_comm] using hr0
      have hW_eq : Submodule.span ℝ b = W := hb_span
      rw [hW_eq, (Submodule.orthogonal_eq_bot_iff.mpr hW_top), Submodule.mem_bot] at hmem
      exact hx_orth hmem
    push Not at hnot
    obtain ⟨r₀, hr₀⟩ := hnot
    have hquad : star x ⬝ᵥ (gramMatrix ψ z *ᵥ x) =
        ∑ r : Fin q, (designMatrix ψ z *ᵥ x) r ^ 2 := by
      rw [gramMatrix_def]
      calc
        star x ⬝ᵥ (((designMatrix ψ z)ᵀ * designMatrix ψ z) *ᵥ x)
            = x ⬝ᵥ ((designMatrix ψ z)ᵀ *ᵥ (designMatrix ψ z *ᵥ x)) := by
              simp [Matrix.mulVec_mulVec]
        _ = (designMatrix ψ z *ᵥ x) ⬝ᵥ (designMatrix ψ z *ᵥ x) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ r : Fin q, (designMatrix ψ z *ᵥ x) r ^ 2 := by
              simp [dotProduct, sq]
    rw [hquad]
    refine Finset.sum_pos' (fun r _ => sq_nonneg _) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    exact sq_pos_iff.mpr hr₀
  refine ⟨z, hz_cube, hz_inj, ?_⟩
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  rw [minGramEig_eq ψ z hq]
  exact (gramMatrix_isHermitian ψ z).posDef_iff_minEigenvalue_pos.mp hposdef

private lemma exists_certConfig {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    ∃ (z0 : EuclideanSpace ℝ (Fin d)) (z : Fin q → EuclideanSpace ℝ (Fin d)) (δ η : ℝ),
      0 < δ ∧ 0 < η ∧
      closedLinfBox z0 δ ⊆ openUnitCube d ∧
      (∀ r : Fin q, closedLinfBox (z r) δ ⊆ openUnitCube d) ∧
      (∀ r : Fin q, Disjoint (closedLinfBox z0 δ) (closedLinfBox (z r) δ)) ∧
      (∀ r₁ r₂ : Fin q, r₁ ≠ r₂ →
        Disjoint (closedLinfBox (z r₁) δ) (closedLinfBox (z r₂) δ)) ∧
      (∀ U : Fin q → EuclideanSpace ℝ (Fin d),
        (∀ r : Fin q, U r ∈ closedLinfBox (z r) δ) → η ^ 2 ≤ minGramEig ψ U) := by
  classical
  have hq : 0 < q := basis_dim_pos ψ
  obtain ⟨z, hz_cube, hz_inj, hz_eig⟩ := exists_unisolvent_points_openUnitCube ψ
  let diagPt : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k => WithLp.toLp 2 (fun _ : Fin d => 1 / ((k : ℝ) + 2))
  have hdiag_inj : Function.Injective diagPt := by
    intro a b hab
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v ⟨0, hd⟩) hab
    have hinv : ((a : ℝ) + 2)⁻¹ = ((b : ℝ) + 2)⁻¹ := by
      simpa [diagPt, one_div] using hj
    have hrec : (a : ℝ) + 2 = (b : ℝ) + 2 := inv_inj.mp hinv
    exact_mod_cast (by linarith : (a : ℝ) = b)
  have hdiag_cube : ∀ k : ℕ, diagPt k ∈ openUnitCube d := fun k => by
    rw [mem_openUnitCube_iff]
    intro _
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact ⟨by positivity, (div_lt_one hk).mpr (by linarith)⟩
  let S_cand : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.range (q + 1)).image diagPt
  let S_bad : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image z
  have hcard_lt : S_bad.card < S_cand.card := by
    calc
      S_bad.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
      _ = q := Finset.card_fin q
      _ < q + 1 := Nat.lt_succ_self q
      _ = (Finset.range (q + 1)).card := (Finset.card_range (q + 1)).symm
      _ = S_cand.card := (Finset.card_image_of_injective _ hdiag_inj).symm
  have hsdiff_ne : (S_cand \ S_bad).Nonempty :=
    Finset.nonempty_of_ne_empty fun h => by
      have hle : S_cand.card ≤ S_bad.card :=
        Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
      omega
  obtain ⟨z0, hz0_mem⟩ := hsdiff_ne
  have hz0_cand : z0 ∈ S_cand := (Finset.mem_sdiff.mp hz0_mem).1
  have hz0_notBad : z0 ∉ S_bad := (Finset.mem_sdiff.mp hz0_mem).2
  rcases Finset.mem_image.mp hz0_cand with ⟨k0, _, rfl⟩
  have hz0_cube : diagPt k0 ∈ openUnitCube d := hdiag_cube k0
  have hz0_ne : ∀ r : Fin q, diagPt k0 ≠ z r := fun r heq =>
    hz0_notBad (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq.symm⟩)
  let zAll : Fin (q + 1) → EuclideanSpace ℝ (Fin d) := Fin.cons (diagPt k0) z
  have hzAll_cube : ∀ i : Fin (q + 1), zAll i ∈ openUnitCube d :=
    Fin.cases hz0_cube hz_cube
  have hzAll_inj : Function.Injective zAll := by
    intro a b hab
    refine Fin.cases (motive := fun x => zAll x = zAll b → x = b) ?_ ?_ a hab
    · refine Fin.cases (motive := fun y => zAll 0 = zAll y → 0 = y) (fun _ => rfl) ?_ b
      intro r hr
      exact absurd hr (hz0_ne r)
    · intro r
      refine Fin.cases (motive := fun y => zAll r.succ = zAll y → r.succ = y) ?_ ?_ b
      · intro hr
        exact absurd hr.symm (hz0_ne r)
      · intro s hrs
        exact congrArg Fin.succ (hz_inj hrs)
  let η : ℝ := Real.sqrt (minGramEig ψ z / 2)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη_sq : η ^ 2 = minGramEig ψ z / 2 := Real.sq_sqrt (by positivity)
  obtain ⟨δ_eig, hδ_eig_pos, hball⟩ := Metric.continuous_iff.mp (continuous_minGramEig ψ) z
    (minGramEig ψ z / 2) (by positivity)
  let δ₁ : ℝ := δ_eig / (2 * (Real.sqrt d + 1))
  have hδ₁_pos : 0 < δ₁ := by positivity
  let idxPairs : Finset (Fin (q + 1) × Fin d) := Finset.univ
  have hidx_ne : idxPairs.Nonempty := ⟨(0, ⟨0, hd⟩), Finset.mem_univ _⟩
  let m_cube : ℝ := idxPairs.inf' hidx_ne fun p => min (zAll p.1 p.2) (1 - zAll p.1 p.2)
  have hm_cube_pos : 0 < m_cube := by
    rw [Finset.lt_inf'_iff]
    intro p _
    have hp := mem_openUnitCube_iff.mp (hzAll_cube p.1) p.2
    exact lt_min hp.1 (sub_pos.mpr hp.2)
  let offDiag : Finset (Fin (q + 1) × Fin (q + 1)) :=
    Finset.univ.filter fun p => p.1 ≠ p.2
  have hoff_ne : offDiag.Nonempty := by
    refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h
    have : (0 : ℕ) = 1 % (q + 1) := congrArg Fin.val h
    have hq1 : 1 < q + 1 := by omega
    rw [Nat.mod_eq_of_lt hq1] at this
    omega
  let m_sep : ℝ := offDiag.inf' hoff_ne fun p => linfNorm (zAll p.1 - zAll p.2)
  have hm_sep_pos : 0 < m_sep := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact linfNorm_pos_of_ne (fun h => hne (hzAll_inj h))
  let δ : ℝ := min δ₁ (min (m_cube / 2) (m_sep / 3))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min (by positivity) (by positivity))
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le_cube : δ ≤ m_cube / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_sep : δ ≤ m_sep / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hbox_cube : ∀ i : Fin (q + 1), closedLinfBox (zAll i) δ ⊆ openUnitCube d := by
    intro i x hx
    rw [mem_openUnitCube_iff]
    intro j
    have hxi : |x j - zAll i j| ≤ δ := by
      exact (abs_apply_le_linfNorm (x - zAll i) j).trans (mem_closedLinfBox_iff.mp hx)
    have hmc : m_cube ≤ min (zAll i j) (1 - zAll i j) :=
      Finset.inf'_le (f := fun p : Fin (q + 1) × Fin d => min (zAll p.1 p.2) (1 - zAll p.1 p.2))
        (Finset.mem_univ (i, j))
    have hlt : δ < min (zAll i j) (1 - zAll i j) := by linarith
    have habs := abs_le.mp hxi
    exact ⟨by linarith [hlt, lt_min_iff.mp hlt |>.1],
      by linarith [hlt, lt_min_iff.mp hlt |>.2]⟩
  have hbox_disj : ∀ i₁ i₂ : Fin (q + 1), i₁ ≠ i₂ →
      Disjoint (closedLinfBox (zAll i₁) δ) (closedLinfBox (zAll i₂) δ) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [mem_closedLinfBox_iff] at hx1 hx2
    have hsep_le : m_sep ≤ linfNorm (zAll i₁ - zAll i₂) :=
      Finset.inf'_le (f := fun p : Fin (q + 1) × Fin (q + 1) => linfNorm (zAll p.1 - zAll p.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, i₂), hne⟩)
    have htri : linfNorm (zAll i₁ - zAll i₂) ≤ linfNorm (zAll i₁ - x) + linfNorm (x - zAll i₂) :=
      linfNorm_sub_le (zAll i₁) x (zAll i₂)
    rw [linfNorm_sub_comm (zAll i₁) x] at htri
    linarith
  have hunisolv : ∀ U : Fin q → EuclideanSpace ℝ (Fin d),
      (∀ r : Fin q, U r ∈ closedLinfBox (z r) δ) → η ^ 2 ≤ minGramEig ψ U := by
    intro U hU
    have hdist : dist U z < δ_eig := by
      rw [dist_pi_lt_iff hδ_eig_pos]
      intro r
      rw [dist_eq_norm]
      calc
        ‖U r - z r‖ ≤ Real.sqrt d * linfNorm (U r - z r) := norm_le_sqrt_mul_linfNorm (U r - z r)
        _ ≤ Real.sqrt d * δ := mul_le_mul_of_nonneg_left (hU r) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt d * δ₁ := mul_le_mul_of_nonneg_left hδ_le_δ₁ (Real.sqrt_nonneg _)
        _ < δ_eig := by
            simp only [δ₁]
            have hsd : Real.sqrt d < Real.sqrt d + 1 := lt_add_one _
            have h2 : Real.sqrt d / (2 * (Real.sqrt d + 1)) < 1 := by
              rw [div_lt_one (by positivity)]
              nlinarith [Real.sqrt_nonneg d]
            calc
              Real.sqrt d * (δ_eig / (2 * (Real.sqrt d + 1)))
                  = δ_eig * (Real.sqrt d / (2 * (Real.sqrt d + 1))) := by ring
              _ < δ_eig * 1 := mul_lt_mul_of_pos_left h2 hδ_eig_pos
              _ = δ_eig := mul_one _
    have hdiff := hball U hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
    linarith [hdiff.2, hη_sq]
  exact ⟨diagPt k0, z, δ, η, hδ_pos, hη_pos, hbox_cube 0, fun r => hbox_cube r.succ,
    fun r => hbox_disj 0 r.succ (Fin.succ_ne_zero r).symm,
    fun r₁ r₂ hr => hbox_disj r₁.succ r₂.succ (fun heq => hr (Fin.succ_injective _ heq)),
    hunisolv⟩

/-! ### 4. Certificate boxes and screening constants (`eq:certificate-screen-constants-new`) -/

/-- Center `z₀ ∈ (0, 1)^d` of the close-pair certificate box `B₀`. -/
noncomputable def certCenter0 {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : EuclideanSpace ℝ (Fin d) :=
  Classical.choose (exists_certConfig hd ψ)

/-- Centers `z₁, …, z_q ∈ (0, 1)^d` of the unisolvent certificate boxes `B₁, …, B_q`. -/
noncomputable def certCenters {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    Fin q → EuclideanSpace ℝ (Fin d) :=
  Classical.choose (Classical.choose_spec (exists_certConfig hd ψ))

/-- Common `ℓ_∞` half-width `δ > 0` of the certificate boxes `B₀, B₁, …, B_q`. -/
noncomputable def certRadius {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_certConfig hd ψ)))

/-- Singular-value certificate threshold `η > 0` (`eq:certificate-unisolvency-new`). -/
noncomputable def certEta {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_certConfig hd ψ))))

private lemma certConfig_spec {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    0 < certRadius hd ψ ∧ 0 < certEta hd ψ ∧
      closedLinfBox (certCenter0 hd ψ) (certRadius hd ψ) ⊆ openUnitCube d ∧
      (∀ r : Fin q, closedLinfBox (certCenters hd ψ r) (certRadius hd ψ) ⊆ openUnitCube d) ∧
      (∀ r : Fin q, Disjoint (closedLinfBox (certCenter0 hd ψ) (certRadius hd ψ))
        (closedLinfBox (certCenters hd ψ r) (certRadius hd ψ))) ∧
      (∀ r₁ r₂ : Fin q, r₁ ≠ r₂ →
        Disjoint (closedLinfBox (certCenters hd ψ r₁) (certRadius hd ψ))
          (closedLinfBox (certCenters hd ψ r₂) (certRadius hd ψ))) ∧
      (∀ U : Fin q → EuclideanSpace ℝ (Fin d),
        (∀ r : Fin q, U r ∈ closedLinfBox (certCenters hd ψ r) (certRadius hd ψ)) →
        certEta hd ψ ^ 2 ≤ minGramEig ψ U) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_certConfig hd ψ))))

/-- Close-pair certificate cube `B₀ ⊂ (0, 1)^d` (`m.tex:1215`). -/
noncomputable def certBox0 {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : Set (EuclideanSpace ℝ (Fin d)) :=
  closedLinfBox (certCenter0 hd ψ) (certRadius hd ψ)

/-- Inner cube `B₀⁻ ⊂ B₀` of positive volume (`m.tex:1215--1221`). -/
noncomputable def certBox0Inner {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : Set (EuclideanSpace ℝ (Fin d)) :=
  closedLinfBox (certCenter0 hd ψ) (certRadius hd ψ / 2)

/-- Unisolvent certificate boxes `B_r ⊂ (0, 1)^d` (`r = 1, …, q`, `m.tex:1203`). -/
noncomputable def certBox {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (r : Fin q) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  closedLinfBox (certCenters hd ψ r) (certRadius hd ψ)

/-- Fixed Gram screening threshold `κ = η² / (2(q + 2))` (`eq:certificate-screen-constants-new`). -/
noncomputable def certKappa {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : ℝ :=
  certEta hd ψ ^ 2 / (2 * ((q : ℝ) + 2))

/-- Fixed projected pair-norm screening threshold `v₀ = 1`
(`eq:certificate-screen-constants-new`). -/
def certV0 : ℝ := 1

/-- Fixed maximal normalized close-pair bandwidth `h₀ > 0` certifying `v_e ≥ v₀` and
`B₀⁻ + [-h/2, h/2]^d ⊆ B₀` (`m.tex:1215, 1277--1279`). -/
noncomputable def certH0 {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : ℝ :=
  let Lψ := Classical.choose (basis_bounded_and_lipschitz ψ).2
  min 1 (min (certRadius hd ψ) (2 * certEta hd ψ / (Lψ * Real.sqrt d + 1)))

lemma certRadius_pos {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : 0 < certRadius hd ψ :=
  (certConfig_spec hd ψ).1

lemma certEta_pos {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : 0 < certEta hd ψ :=
  (certConfig_spec hd ψ).2.1

lemma certKappa_def {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    certKappa hd ψ = certEta hd ψ ^ 2 / (2 * ((q : ℝ) + 2)) := by rfl

lemma certKappa_pos {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : 0 < certKappa hd ψ := by
  rw [certKappa_def]
  have hη := certEta_pos hd ψ
  positivity

lemma certV0_def : certV0 = 1 := by rfl

lemma certV0_pos : 0 < certV0 := by
  rw [certV0_def]
  exact zero_lt_one

lemma certH0_pos {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : 0 < certH0 hd ψ := by
  dsimp only [certH0]
  have hL : 0 < Classical.choose (basis_bounded_and_lipschitz ψ).2 :=
    (Classical.choose_spec (basis_bounded_and_lipschitz ψ).2).1
  have hδ := certRadius_pos hd ψ
  have hη := certEta_pos hd ψ
  positivity

lemma certH0_le_one {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : certH0 hd ψ ≤ 1 :=
  min_le_left _ _

lemma certH0_le_certRadius {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    certH0 hd ψ ≤ certRadius hd ψ :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma certBox0_def {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    certBox0 hd ψ = closedLinfBox (certCenter0 hd ψ) (certRadius hd ψ) := by rfl

lemma certBox0Inner_def {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    certBox0Inner hd ψ = closedLinfBox (certCenter0 hd ψ) (certRadius hd ψ / 2) := by rfl

lemma certBox_def {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (r : Fin q) :
    certBox hd ψ r = closedLinfBox (certCenters hd ψ r) (certRadius hd ψ) := by rfl

lemma certBox0_subset_openUnitCube {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    certBox0 hd ψ ⊆ openUnitCube d :=
  (certConfig_spec hd ψ).2.2.1

lemma certBox0_subset_unitCube {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    certBox0 hd ψ ⊆ unitCube d :=
  (certBox0_subset_openUnitCube hd ψ).trans (openUnitCube_subset_unitCube d)

lemma certBox0Inner_subset_certBox0 {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    certBox0Inner hd ψ ⊆ certBox0 hd ψ :=
  closedLinfBox_subset_closedLinfBox_of_le (certCenter0 hd ψ) (by linarith [certRadius_pos hd ψ])

lemma certBox_subset_openUnitCube {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (r : Fin q) :
    certBox hd ψ r ⊆ openUnitCube d :=
  (certConfig_spec hd ψ).2.2.2.1 r

lemma certBox_subset_unitCube {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (r : Fin q) :
    certBox hd ψ r ⊆ unitCube d :=
  (certBox_subset_openUnitCube hd ψ r).trans (openUnitCube_subset_unitCube d)

lemma isClosed_certBox0 {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : IsClosed (certBox0 hd ψ) :=
  isClosed_closedLinfBox _ _

lemma isClosed_certBox0Inner {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : IsClosed (certBox0Inner hd ψ) :=
  isClosed_closedLinfBox _ _

lemma isClosed_certBox {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (r : Fin q) :
    IsClosed (certBox hd ψ r) :=
  isClosed_closedLinfBox _ _

lemma measurableSet_certBox0 {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : MeasurableSet (certBox0 hd ψ) :=
  (isClosed_certBox0 hd ψ).measurableSet

lemma measurableSet_certBox0Inner {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : MeasurableSet (certBox0Inner hd ψ) :=
  (isClosed_certBox0Inner hd ψ).measurableSet

lemma measurableSet_certBox {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (r : Fin q) :
    MeasurableSet (certBox hd ψ r) :=
  (isClosed_certBox hd ψ r).measurableSet

lemma volume_certBox0_pos {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) : 0 < volume (certBox0 hd ψ) :=
  volume_closedLinfBox_pos _ (certRadius_pos hd ψ)

lemma volume_certBox0Inner_pos {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    0 < volume (certBox0Inner hd ψ) :=
  volume_closedLinfBox_pos _ (half_pos (certRadius_pos hd ψ))

lemma volume_certBox_pos {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (r : Fin q) :
    0 < volume (certBox hd ψ r) :=
  volume_closedLinfBox_pos _ (certRadius_pos hd ψ)

lemma volume_certBox0_ne_top {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    volume (certBox0 hd ψ) ≠ ⊤ :=
  volume_closedLinfBox_ne_top _ (certRadius_pos hd ψ).le

lemma volume_certBox_ne_top {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (r : Fin q) :
    volume (certBox hd ψ r) ≠ ⊤ :=
  volume_closedLinfBox_ne_top _ (certRadius_pos hd ψ).le

lemma disjoint_certBox0_certBox {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (r : Fin q) :
    Disjoint (certBox0 hd ψ) (certBox hd ψ r) :=
  (certConfig_spec hd ψ).2.2.2.2.1 r

lemma pairwise_disjoint_certBox {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) :
    Set.Pairwise Set.univ (fun r₁ r₂ : Fin q => Disjoint (certBox hd ψ r₁) (certBox hd ψ r₂)) :=
  fun r₁ _ r₂ _ hne => (certConfig_spec hd ψ).2.2.2.2.2.1 r₁ r₂ hne

/-- Uniform singular-value / Gram minimum eigenvalue bound on `certBox`
(`eq:certificate-unisolvency-new`). -/
theorem certBox_unisolvency {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin q → EuclideanSpace ℝ (Fin d)) (hU : ∀ r : Fin q, U r ∈ certBox hd ψ r) :
    certEta hd ψ ^ 2 ≤ minGramEig ψ U :=
  (certConfig_spec hd ψ).2.2.2.2.2.2 U hU

/-! ### 5. Certified configurations pass the deterministic screens (`m.tex:1260--1279`) -/

/-- Any `m = q + 2`-point normalized configuration `U` containing one point in each unisolvent box
`certBox r` and a `h / 2`-close pair `(r₀, s₀)` in `certBox0` (with `0 < h ≤ certH0`) passes both
the Gram screen `certKappa ≤ scaledGramMinEig ψ U` and the pair eligibility screen with `certV0 = 1`
(`m.tex:1260--1279`). -/
theorem certified_passes_screen {d ℓ m q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (U : Fin m → EuclideanSpace ℝ (Fin d)) (hm : m = q + 2)
    (S : Fin q → Fin m) (hS : ∀ r : Fin q, U (S r) ∈ certBox hd ψ r)
    {r₀ s₀ : Fin m} (hr₀s₀ : r₀ < s₀) (hr₀ : U r₀ ∈ certBox0 hd ψ)
    (hs₀ : U s₀ ∈ certBox0 hd ψ) {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ certH0 hd ψ)
    (hclose : linfNorm (U r₀ - U s₀) ≤ h / 2) :
    certKappa hd ψ ≤ scaledGramMinEig ψ U ∧
      (r₀, s₀) ∈ eligiblePairFinset ψ U h certV0 := by
  have hq : 0 < q := basis_dim_pos ψ
  have hm_pos : 0 < m := by omega
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  have hS_inj : Function.Injective S := by
    intro a b hab
    by_contra hne
    have hdisj := pairwise_disjoint_certBox hd ψ (Set.mem_univ a) (Set.mem_univ b) hne
    exact Set.disjoint_left.mp hdisj (hS a) (hab ▸ hS b)
  have hsub_eig : certEta hd ψ ^ 2 ≤ (gramMatrix_isHermitian ψ (U ∘ S)).minEigenvalue := by
    rw [← minGramEig_eq ψ (U ∘ S) hq]
    exact certBox_unisolvency hd ψ (U ∘ S) hS
  have hscaled : certKappa hd ψ ≤ scaledGramMinEig ψ U := by
    have h1 := scaledGramMinEig_ge_of_submatrix hq hm_pos ψ U hS_inj hsub_eig
    have h2 : certKappa hd ψ ≤ certEta hd ψ ^ 2 / (m : ℝ) := by
      rw [certKappa_def, hm]
      push_cast
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    exact h2.trans h1
  refine ⟨hscaled, (mem_eligiblePairFinset_iff ψ U h certV0 (r₀, s₀)).mpr ?_⟩
  refine ⟨hr₀s₀, hclose.trans (by linarith), ?_⟩
  let Lψ : ℝ := Classical.choose (basis_bounded_and_lipschitz ψ).2
  have hLψ_spec := Classical.choose_spec (basis_bounded_and_lipschitz ψ).2
  have hLψ_pos : 0 < Lψ := hLψ_spec.1
  have hLip : ‖WithLp.toLp 2 (deltaBasis ψ (U r₀) (U s₀))‖ ≤ Lψ * ‖U r₀ - U s₀‖ := by
    rw [show deltaBasis ψ (U r₀) (U s₀) =
        fun c => (ψ c : EuclideanSpace ℝ (Fin d) → ℝ) (U r₀) -
          (ψ c : EuclideanSpace ℝ (Fin d) → ℝ) (U s₀) from
      funext (deltaBasis_apply ψ (U r₀) (U s₀))]
    exact hLψ_spec.2 (U r₀) (certBox0_subset_unitCube hd ψ hr₀)
      (U s₀) (certBox0_subset_unitCube hd ψ hs₀)
  have hnorm_le : ‖WithLp.toLp 2 (deltaBasis ψ (U r₀) (U s₀))‖ ≤ certEta hd ψ := by
    have hle1 : h ≤ 2 * certEta hd ψ / (Lψ * Real.sqrt d + 1) :=
      hh_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hη_pos := certEta_pos hd ψ
    calc
      ‖WithLp.toLp 2 (deltaBasis ψ (U r₀) (U s₀))‖
          ≤ Lψ * ‖U r₀ - U s₀‖ := hLip
      _ ≤ Lψ * (Real.sqrt d * linfNorm (U r₀ - U s₀)) :=
          mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_linfNorm _) hLψ_pos.le
      _ ≤ Lψ * (Real.sqrt d * (h / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hclose (Real.sqrt_nonneg _))
            hLψ_pos.le
      _ = (Lψ * Real.sqrt d / 2) * h := by ring
      _ ≤ (Lψ * Real.sqrt d / 2) * (2 * certEta hd ψ / (Lψ * Real.sqrt d + 1)) := by
          gcongr
      _ = certEta hd ψ * ((Lψ * Real.sqrt d) / (Lψ * Real.sqrt d + 1)) := by ring
      _ ≤ certEta hd ψ * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = certEta hd ψ := mul_one _
  have hdot_le : deltaBasis ψ (U r₀) (U s₀) ⬝ᵥ deltaBasis ψ (U r₀) (U s₀) ≤
      certEta hd ψ ^ 2 := by
    have hsq : ‖WithLp.toLp 2 (deltaBasis ψ (U r₀) (U s₀))‖ ^ 2 ≤ certEta hd ψ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have heq : deltaBasis ψ (U r₀) (U s₀) ⬝ᵥ deltaBasis ψ (U r₀) (U s₀) =
        ‖WithLp.toLp 2 (deltaBasis ψ (U r₀) (U s₀))‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [dotProduct, Real.norm_eq_abs]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sq_abs, sq]
    linarith
  have hv := pairResidNormSq_ge_of_submatrix hq ψ U hS_inj (certEta_pos hd ψ) hsub_eig hr₀s₀.ne
  have hdiv : (deltaBasis ψ (U r₀) (U s₀) ⬝ᵥ deltaBasis ψ (U r₀) (U s₀)) / certEta hd ψ ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos (certEta_pos hd ψ))).mpr hdot_le
  rw [certV0_def]
  linarith

/-- Any cell `Q` with occupancy `q + 2` admitting a unisolvent `q`-tuple in `certBox` and a
`h / 2`-close pair in `certBox0` (for `0 < h ≤ certH0`) belongs to `goodWitnessCells` (`𝒞_n(h)`). -/
theorem certified_cell_isGoodWitnessCell {d ℓ q r n : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hocc : cellOccupancy hd r Q X = q + 2)
    (S : Fin q → Fin (cellOccupancy hd r Q X))
    (hS : ∀ k : Fin q, cellNormCoords hd r Q X (S k) ∈ certBox hd ψ k)
    {r₀ s₀ : Fin (cellOccupancy hd r Q X)} (hr₀s₀ : r₀ < s₀)
    (hr₀ : cellNormCoords hd r Q X r₀ ∈ certBox0 hd ψ)
    (hs₀ : cellNormCoords hd r Q X s₀ ∈ certBox0 hd ψ)
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ certH0 hd ψ)
    (hclose : linfNorm (cellNormCoords hd r Q X r₀ - cellNormCoords hd r Q X s₀) ≤ h / 2) :
    isGoodWitnessCell hd r ψ Q X (certKappa hd ψ) h certV0 := by
  have hpass := certified_passes_screen hd ψ (cellNormCoords hd r Q X) hocc S hS hr₀s₀ hr₀ hs₀
    hh_pos hh_le hclose
  rw [isGoodWitnessCell_def]
  exact ⟨hocc, hpass.1, ⟨(r₀, s₀), hpass.2⟩⟩

end Papers.arxiv_2609_08783
