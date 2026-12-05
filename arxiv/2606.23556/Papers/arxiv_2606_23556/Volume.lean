module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Barvinok, "Computing Gaussian and exponential integrals in R^n", arXiv:2606.23556
(v3), https://arxiv.org/abs/2606.23556. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.23556/README.md. -/

public import PaperLib.Geometry.Convex.ConstrainedZonotope
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.LocallyConvex.Polar
public import Papers.arxiv_2606_23556.Approximation
public import Papers.arxiv_2606_23556.Exponential
public import TauCeti.Analysis.Convex.Body
public import TauCeti.Analysis.Convex.L1Ball

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Applications to Volume Computation and Non-Vacuity Witness

This module formalizes Section 4 of Alexander Barvinok, *Computing Gaussian and exponential
integrals in $\mathbb{R}^n$* (`arXiv:2606.23556v3`), together with a concrete joint
intended-domain non-vacuity witness for the volume-computation theorems.

## Main declarations

* `sublevelBody`, `isCompact_sublevelBody`, `integrable_exp_neg_of_posHom`,
  `volume_real_sublevelBody_eq`: sublevel sets `K_Ψ = {x ∈ ℝⁿ | Ψ x ≤ 1}` of continuous,
  positively homogeneous, non-negative functions vanishing only at `0`, and the Laplace volume
  formula `vol K_Ψ = (n!)⁻¹ ∫ exp(-Ψ(x)) dx`.
* `volumePsi`, `volumePsi_posHom`, `volumePsi_lower_bound`, `volumePsi_nonneg`,
  `eq_zero_of_volumePsi_eq_zero`, `volume_real_sublevelBody_volumePsi_eq`,
  `integral_pow_sum_stdExponentialPi_eq`, `relative_approx_volume_sublevelBody`: sparse
  `ℓ¹`-Lipschitz perturbations `Ψ(x) = ‖x‖₁ + ∑ i, ϕ_i(x)`, `(71 / 72) ‖x‖₁` coercivity, moment
  expansion `(4.2.2)`, and logarithmic-degree relative Taylor approximation.
* `unitCubeBody`, `originSegmentBody`, `crossPolytopeBody`, `polarBody`,
  `sSup_inner_unitCubeBody_eq_l1Norm`, `isL1Lipschitz_sSup_inner_of_subset_smul_unitCubeBody`,
  `coordSupport_sSup_inner_subset`, `zero_mem_interior_unitCubeBody_add`,
  `sublevelBody_volumePsi_eq_oneSidedPolar`, `sublevelBody_volumePsi_eq_polarBody`,
  `sublevelBody_volumePsi_eq_linearMap_polar_of_symm`,
  `relative_approx_volume_sublevelBody_of_convexBody`: `unitCubeBody` backed by
  `Convex.hypercubeSet 0 1` and `Convex.CenteredZonotope.hypercubeZonotope`,
  `crossPolytopeBody` backed by `TauCeti.l1Ball`, support-function bounds via
  `ConvexBody.innerSupportFun`, polar identity `(4.2.3)` via `polarBody`, symmetric
  `LinearMap.polar` specialization (`B_i = -B_i`), and relative approximation for
  support-function perturbations.
* `sSup_inner_eq_sup'_of_eq_convexHull`, `unitCubeBody_add_sum_segment_eq`,
  `unitCubeBody_add_sum_originSegmentBody_eq_zonotope`, `cubeLiftProj`, `cubeLiftIncl`,
  `cubeLiftShear`, `cubeLiftMap`, `surjective_cubeLiftMap`, `injective_cubeLiftMap_adjoint`,
  `unitCubeBody_add_sum_originSegmentBody_eq_map_cubeLiftMap`,
  `sublevelBody_volumePsi_originSegmentBody_eq_crossPolytope_section`: polytope vertex-maximum
  formula, `Convex.CenteredZonotope`/`Convex.zonotope`/`Convex.IsPolytope` representation for
  intervals, `C_{n+m}` projection via `ConvexBody.map`, and `crossPolytopeBody (n + m)` section
  interpretation.
* `nonconvexPsi`, `nonconvexPsi_satisfies_lemma_4_1`, `not_convex_sublevelBody_nonconvexPsi`,
  `relative_approx_nonconvexPsi`, `witness_volume_sublevelBody`: non-convex `ℝ²` example
  `|x₀| + |x₁| - ε |x₀ - x₁|` and joint intended-domain witness.

## Source correspondence

Corresponds to Section 4 (`Lemma 4.1`, `Section 4.2`, equations `(4.2.1)`–`(4.2.3)`,
lines 457–516) of `lipschitz.tex` (`arXiv:2606.23556v3`).

## Formalization notes

This module reuses `ConvexBody.innerSupportFun` (`PaperLib.Geometry.Convex.SupportFunction`),
`Convex.hypercubeSet`, `Convex.CenteredZonotope`, `Convex.zonotope`, and `Convex.IsPolytope`
(`PaperLib.Geometry.Convex.ConstrainedZonotope`), and `TauCeti.l1Ball`
(`TauCeti.Analysis.Convex.L1Ball`), while retaining local `unitCubeBody`, `originSegmentBody`,
`crossPolytopeBody` (backed by `TauCeti.l1Ball`), and `polarBody` wrappers because
`PaperLib.Geometry.Convex.Polar` and `PaperLib.Geometry.Convex.Zonoid.Basic` do not build on
base commit `06a7abb372b` (`closedBall` signature mismatch) and `PaperLib/` is add-only.
-/

public section

namespace Papers.arxiv_2606_23556

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Section 4.1: Sublevel bodies and the Laplace volume formula -/

/-- The sublevel body `K_Ψ = {x ∈ ℝⁿ | Ψ x ≤ 1}` of a function `Ψ : (Fin n → ℝ) → ℝ`. -/
def sublevelBody {n : ℕ} (Ψ : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | Ψ x ≤ 1}

theorem sublevelBody_def {n : ℕ} (Ψ : (Fin n → ℝ) → ℝ) :
    sublevelBody Ψ = {x | Ψ x ≤ 1} := (rfl)

@[simp, grind =]
theorem mem_sublevelBody_iff {n : ℕ} (Ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    x ∈ sublevelBody Ψ ↔ Ψ x ≤ 1 := Iff.rfl

private lemma eq_zero_of_l1Norm_eq_zero {n : ℕ} {x : Fin n → ℝ} (hx : l1Norm x = 0) : x = 0 := by
  rw [l1Norm_def] at hx; ext j; exact abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (x k)).mp hx j (Finset.mem_univ j))

private lemma norm_le_l1Norm {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ l1Norm x := by
  rw [pi_norm_le_iff_of_nonneg (l1Norm_nonneg x)]; intro j; rw [Real.norm_eq_abs, l1Norm_def]
  exact Finset.single_le_sum (f := fun k ↦ |x k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

private lemma exists_pos_mul_l1Norm_le_of_posHom {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hcont : Continuous Ψ) (hnonneg : ∀ x, 0 ≤ Ψ x)
    (hhom : ∀ (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → Ψ (α • x) = α * Ψ x)
    (hzero : ∀ x, Ψ x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * l1Norm x ≤ Ψ x := by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, zero_lt_one, fun x ↦ by
      rw [Subsingleton.elim x 0, l1Norm_zero, mul_zero]; exact hnonneg 0⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let S : Set (Fin n → ℝ) := {u | l1Norm u = 1}
    have hS_compact : IsCompact S := (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
      (isClosed_eq (continuous_l1Norm n) continuous_const) fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_le_l1Norm u).trans_eq hu
    have hS_ne : S.Nonempty := ⟨Pi.single ⟨0, hn_pos⟩ 1, by
      rw [mem_ofPred_eq, l1Norm_def, Finset.sum_eq_single ⟨0, hn_pos⟩
        (fun _ _ hj ↦ by simp [hj]) (fun hj ↦ (hj (Finset.mem_univ _)).elim)]; simp⟩
    obtain ⟨u_min, hu_mem, hu_min⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
    have hc_pos : 0 < Ψ u_min := lt_of_le_of_ne (hnonneg u_min) fun h0 ↦ by
      have hl1 : l1Norm u_min = 0 := by rw [hzero u_min h0.symm, l1Norm_zero]
      have hu1 : l1Norm u_min = 1 := hu_mem
      linarith
    refine ⟨Ψ u_min, hc_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · rw [hx, l1Norm_zero, mul_zero]; exact hnonneg 0
    · have hl1_pos : 0 < l1Norm x :=
        lt_of_le_of_ne (l1Norm_nonneg x) fun h0 ↦ hx (eq_zero_of_l1Norm_eq_zero h0.symm)
      let α : ℝ := l1Norm x; let u : Fin n → ℝ := α⁻¹ • x
      have hu_S : u ∈ S := by
        rw [mem_ofPred_eq, l1Norm_smul, abs_of_pos (inv_pos.mpr hl1_pos),
          inv_mul_cancel₀ hl1_pos.ne']
      have hx_eq : x = α • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hl1_pos.ne', one_smul]
      calc Ψ u_min * l1Norm x = α * Ψ u_min := by ring
        _ ≤ α * Ψ u := mul_le_mul_of_nonneg_left (hu_min hu_S) hl1_pos.le
        _ = Ψ (α • u) := (hhom α u hl1_pos.le).symm
        _ = Ψ x := by rw [← hx_eq]

/-- Compactness of `sublevelBody Ψ = {x ∈ ℝⁿ | Ψ x ≤ 1}` for any continuous, positively
homogeneous, non-negative function `Ψ : (Fin n → ℝ) → ℝ` vanishing only at `0`. -/
theorem isCompact_sublevelBody {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hcont : Continuous Ψ) (hnonneg : ∀ x, 0 ≤ Ψ x)
    (hhom : ∀ (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → Ψ (α • x) = α * Ψ x)
    (hzero : ∀ x, Ψ x = 0 → x = 0) :
    IsCompact (sublevelBody Ψ) := by
  by_cases hn : n = 0
  · subst hn; exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton
  · obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_l1Norm_le_of_posHom hcont hnonneg hhom hzero
    refine (isCompact_closedBall (0 : Fin n → ℝ) (1 / c)).of_isClosed_subset
      (isClosed_le hcont continuous_const) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_l1Norm x).trans ((le_div_iff₀' hc_pos).mpr ((hc_le x).trans hx))

private lemma integrable_exp_neg_mul_l1Norm_volume (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Fin n → ℝ ↦ Real.exp (-c * l1Norm x)) volume := by
  have h1d : Integrable (fun y : ℝ ↦ Real.exp (-c * |y|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact IntegrableOn.union ((integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun y (hy : y ≤ 0) ↦ by rw [abs_of_nonpos hy]; ring_nf) measurableSet_Iic)
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).congr_fun
        (fun y (hy : 0 < y) ↦ by rw [abs_of_pos hy]) measurableSet_Ioi)
  exact (Integrable.fintype_prod fun _ : Fin n ↦ h1d).congr (.of_forall fun x ↦ by
    dsimp only; rw [l1Norm_def, Finset.mul_sum, Real.exp_sum])

/-- Integrability of `Real.exp (-Ψ x)` with respect to Lebesgue measure `volume` on `Fin n → ℝ`
for any continuous, positively homogeneous, non-negative function `Ψ` vanishing only at `0`. -/
theorem integrable_exp_neg_of_posHom {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hcont : Continuous Ψ) (hnonneg : ∀ x, 0 ≤ Ψ x)
    (hhom : ∀ (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → Ψ (α • x) = α * Ψ x)
    (hzero : ∀ x, Ψ x = 0 → x = 0) :
    Integrable (fun x : Fin n → ℝ ↦ Real.exp (-Ψ x)) volume := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_l1Norm_le_of_posHom hcont hnonneg hhom hzero
  refine (integrable_exp_neg_mul_l1Norm_volume n hc_pos).mono' hcont.neg.rexp.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (by linarith [hc_le x])

private lemma lintegral_Ioi_indicator_exp_neg {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ t in Ioi (0 : ℝ),
        Set.indicator {s : ℝ | a ≤ s} (fun _ ↦ ENNReal.ofReal (Real.exp (-t))) t ∂volume) =
      ENNReal.ofReal (Real.exp (-a)) := by
  let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-t))
  have hae : Set.indicator (Ici a) f =ᵐ[volume] Set.indicator (Ioi a) f := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (Real.volume_singleton : volume {a} = 0)
    by_contra hta
    have hiff : t ∈ Ici a ↔ t ∈ Ioi a := ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hta), le_of_lt⟩
    simp only [mem_ofPred_eq, Set.indicator, hiff] at ht; exact ht trivial
  have hrew : (∫⁻ t in Ioi (0 : ℝ),
        Set.indicator {s : ℝ | a ≤ s} (fun _ ↦ ENNReal.ofReal (Real.exp (-t))) t ∂volume) =
      ∫⁻ t in Ioi (0 : ℝ), Set.indicator (Ici a) f t ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by by_cases ht : a ≤ t <;> simp [f, ht]
  rw [hrew, lintegral_congr_ae (ae_restrict_of_ae hae), lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left ha]
  have hint := integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) a
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.congr_fun (fun t _ ↦ by ring_nf)
    measurableSet_Ioi) (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  congr 1; simpa [neg_div_neg_eq] using integral_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) a

private lemma lintegral_Ioi_exp_neg_mul_pow (n : ℕ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * t ^ n) ∂volume) =
      ENNReal.ofReal (Nat.factorial n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ n) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent hn_pos).congr_fun (fun t (_ : 0 < t) ↦ by
      change Real.exp (-t) * t ^ ((n + 1 : ℝ) - 1) = Real.exp (-t) * t ^ n
      rw [show (n + 1 : ℝ) - 1 = (n : ℝ) by ring, Real.rpow_natCast]) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
    fun t (ht : 0 < t) ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le n))]
  congr 1; rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral hn_pos]
  exact (setIntegral_congr_fun measurableSet_Ioi fun t (_ : 0 < t) ↦ by
    rw [show (n + 1 : ℝ) - 1 = (n : ℝ) by ring, Real.rpow_natCast]).symm

/-- Product form of the sublevel body volume identity:
`(Nat.factorial n : ℝ) * volume.real (sublevelBody Ψ) = ∫ x, Real.exp (-Ψ x) ∂volume`. -/
theorem factorial_mul_volume_real_sublevelBody_eq {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hcont : Continuous Ψ) (hnonneg : ∀ x, 0 ≤ Ψ x)
    (hhom : ∀ (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → Ψ (α • x) = α * Ψ x)
    (hzero : ∀ x, Ψ x = 0 → x = 0) :
    (Nat.factorial n : ℝ) * volume.real (sublevelBody Ψ) =
      ∫ x : Fin n → ℝ, Real.exp (-Ψ x) ∂volume := by
  have hint_exp := integrable_exp_neg_of_posHom hcont hnonneg hhom hzero
  have hK_lt_top : volume (sublevelBody Ψ) < ⊤ :=
    (isCompact_sublevelBody hcont hnonneg hhom hzero).measure_lt_top
  let A : Set ((Fin n → ℝ) × ℝ) := {p | Ψ p.1 ≤ p.2}
  let F : (Fin n → ℝ) × ℝ → ℝ≥0∞ := A.indicator (fun p ↦ ENNReal.ofReal (Real.exp (-p.2)))
  have hF_meas : Measurable F := Measurable.indicator (by fun_prop)
    (isClosed_le (hcont.comp continuous_fst) continuous_snd).measurableSet
  have htonelli := lintegral_prod_symm F (μ := (volume : Measure (Fin n → ℝ)))
    (ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) hF_meas.aemeasurable
  have hlhs : (∫⁻ x : Fin n → ℝ, (∫⁻ t : ℝ, F (x, t) ∂(volume.restrict (Ioi (0 : ℝ)))) ∂volume) =
      ENNReal.ofReal (∫ x : Fin n → ℝ, Real.exp (-Ψ x) ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_exp (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
    have hfx' : (∫⁻ t : ℝ, F (x, t) ∂(volume.restrict (Ioi (0 : ℝ)))) = ∫⁻ t in Ioi (0 : ℝ),
        Set.indicator {s : ℝ | Ψ x ≤ s} (fun _ ↦ ENNReal.ofReal (Real.exp (-t))) t ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        by_cases ht : Ψ x ≤ t <;> simp [F, A, ht]
    dsimp only; rw [hfx', lintegral_Ioi_indicator_exp_neg (hnonneg x)]
  have hrhs : (∫⁻ t : ℝ, (∫⁻ x : Fin n → ℝ, F (x, t) ∂volume)
        ∂(volume.restrict (Ioi (0 : ℝ)))) =
      ENNReal.ofReal (volume.real (sublevelBody Ψ) * (Nat.factorial n : ℝ)) := by
    have hinner : ∀ t : ℝ, 0 < t → (∫⁻ x : Fin n → ℝ, F (x, t) ∂volume) =
        ENNReal.ofReal (volume.real (sublevelBody Ψ)) * ENNReal.ofReal (Real.exp (-t) * t ^ n) := by
      intro t ht
      let Bt : Set (Fin n → ℝ) := {x | Ψ x ≤ t}
      have hBt_eq : Bt = t • sublevelBody Ψ := by
        ext x; simp only [Bt, mem_ofPred_eq, Set.mem_smul_set, mem_sublevelBody_iff]
        exact ⟨fun hx ↦ ⟨t⁻¹ • x, (hhom t⁻¹ x (inv_pos.mpr ht).le).symm ▸
          (inv_mul_le_one₀ ht).mpr hx, by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩,
          fun ⟨y, hy, h⟩ ↦ h ▸ (hhom t y ht.le).symm ▸ mul_le_of_le_one_right ht.le hy⟩
      have hvol_smul : volume (t • sublevelBody Ψ) = ENNReal.ofReal (t ^ n) *
          volume (sublevelBody Ψ) := by rw [MeasureTheory.Measure.addHaar_smul volume t
            (sublevelBody Ψ), Module.finrank_fin_fun, abs_of_pos (pow_pos ht n)]
      rw [show (fun x : Fin n → ℝ ↦ F (x, t)) = Bt.indicator (fun _ ↦
        ENNReal.ofReal (Real.exp (-t))) by ext x; by_cases hx : Ψ x ≤ t <;> simp [F, A, Bt, hx],
        lintegral_indicator_const (show MeasurableSet Bt from
          (isClosed_le hcont continuous_const).measurableSet), hBt_eq,
        hvol_smul, (show volume (sublevelBody Ψ) = ENNReal.ofReal (volume.real (sublevelBody Ψ))
          from (ENNReal.ofReal_toReal hK_lt_top.ne).symm),
        ← ENNReal.ofReal_mul (pow_nonneg ht.le n), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul measureReal_nonneg]; congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_const_mul _ (by fun_prop),
      lintegral_Ioi_exp_neg_mul_pow n, ← ENNReal.ofReal_mul measureReal_nonneg]
  have heq_real := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).mp (by
      rw [← hrhs, ← htonelli, lintegral_prod F hF_meas.aemeasurable, hlhs])
  linarith

/-- Volume formula for the sublevel body `K_Ψ = {x ∈ ℝⁿ | Ψ x ≤ 1}` of a continuous,
positively homogeneous, non-negative function `Ψ` vanishing only at `0`:
`volume.real (sublevelBody Ψ) = (Nat.factorial n : ℝ)⁻¹ * ∫ x, Real.exp (-Ψ x) ∂volume`. -/
theorem volume_real_sublevelBody_eq {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ}
    (hcont : Continuous Ψ) (hnonneg : ∀ x, 0 ≤ Ψ x)
    (hhom : ∀ (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → Ψ (α • x) = α * Ψ x)
    (hzero : ∀ x, Ψ x = 0 → x = 0) :
    volume.real (sublevelBody Ψ) =
      (Nat.factorial n : ℝ)⁻¹ * ∫ x : Fin n → ℝ, Real.exp (-Ψ x) ∂volume := by
  have hmul := factorial_mul_volume_real_sublevelBody_eq hcont hnonneg hhom hzero
  rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    one_mul]

/-! ### Section 4.2: Homogeneous perturbations and relative Taylor approximation -/

/-- Homogeneous perturbation `Ψ(x) = ‖x‖₁ + ∑ i, ϕ_i(x)` on `Fin n → ℝ`. -/
def volumePsi {n m : ℕ} (ϕ : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  l1Norm x + ∑ i : Fin m, ϕ i x

theorem volumePsi_def {n m : ℕ} (ϕ : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    volumePsi ϕ x = l1Norm x + ∑ i : Fin m, ϕ i x := (rfl)

/-- Positive homogeneity of `volumePsi ϕ` when each `ϕ i` is positively homogeneous of degree `1`.
-/
theorem volumePsi_posHom {n m : ℕ} {ϕ : Fin m → (Fin n → ℝ) → ℝ}
    (hhom : ∀ (i : Fin m) (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → ϕ i (α • x) = α * ϕ i x)
    {α : ℝ} (hα : 0 ≤ α) (x : Fin n → ℝ) :
    volumePsi ϕ (α • x) = α * volumePsi ϕ x := by
  simp only [volumePsi_def, l1Norm_smul, abs_of_nonneg hα]
  rw [show ∑ i : Fin m, ϕ i (α • x) = α * ∑ i : Fin m, ϕ i x by
    simp_rw [hhom _ α x hα, Finset.mul_sum]]; ring

private lemma coordSupport_ofReal_comp {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) :
    coordSupport (fun x ↦ (ψ x : ℂ)) = coordSupport ψ := by
  ext j; simp only [mem_coordSupport_iff, ne_eq, Complex.ofReal_inj]

private lemma sum_norm_sub_le_weight_mul_l1Norm {n m : ℕ} {L : Fin m → ℝ}
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (ϕ i))
    {c : ℝ} (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤ c)
    (x y : Fin n → ℝ) :
    ∑ i : Fin m, ‖ϕ i x - ϕ i y‖ ≤ c * l1Norm (x - y) := by
  classical
  calc ∑ i : Fin m, ‖ϕ i x - ϕ i y‖
      ≤ ∑ i : Fin m, L i * ∑ j ∈ coordSupport (ϕ i), |x j - y j| :=
        Finset.sum_le_sum fun i _ ↦ norm_sub_le_of_isL1Lipschitz_coordSupport (hL0 i) (hlip i) x y
    _ = ∑ i : Fin m, ∑ j ∈ coordSupport (ϕ i), L i * |x j - y j| :=
        Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i : Fin m, ∑ j : Fin n, (if j ∈ coordSupport (ϕ i) then L i * |x j - y j| else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    _ = ∑ j : Fin n, ∑ i : Fin m, (if j ∈ coordSupport (ϕ i) then L i * |x j - y j| else 0) :=
        Finset.sum_comm
    _ = ∑ j : Fin n, (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) *
          |x j - y j| := Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
    _ ≤ ∑ j : Fin n, c * |x j - y j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hsum j) (abs_nonneg _)
    _ = c * l1Norm (x - y) := by rw [← Finset.mul_sum, l1Norm_def]; rfl

private lemma isL1Lipschitz_sum_of_weight_le {n m : ℕ} {L : Fin m → ℝ}
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (ϕ i))
    {c : ℝ} (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤ c) :
    IsL1Lipschitz c (fun x ↦ ∑ i : Fin m, ϕ i x) := fun x y ↦ by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_norm_sub_le_weight_mul_l1Norm hL0 hlip hsum x y)

private lemma inv_24_rho_sqrt_le {ρ r : ℝ} (hρ : 1 < ρ) (hr : 9 ≤ r) :
    1 / (24 * ρ * √r) ≤ 1 / 72 := by
  have hsqrt : (3 : ℝ) ≤ √r :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

/-- Coercivity lower bound for `volumePsi ϕ`: under Theorem 2.7 conditions (`1 < ρ`, `9 ≤ r`,
`0 ≤ L i`, `L i`-Lipschitzness in `ℓ¹`, `∑_{i : j ∈ coordSupport (ϕ i)} L i ≤ 1 / (24 * ρ * √r)`,
and positive homogeneity), we have `(71 / 72 : ℝ) * l1Norm x ≤ volumePsi ϕ x` for all
`x : Fin n → ℝ`. -/
theorem volumePsi_lower_bound {n m : ℕ} {ρ r : ℝ}
    (hρ : 1 < ρ) (hr : 9 ≤ r)
    {ϕ : Fin m → (Fin n → ℝ) → ℝ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (fun x ↦ (ϕ i x : ℂ)))
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤
        1 / (24 * ρ * √r))
    (hhom : ∀ (i : Fin m) (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → ϕ i (α • x) = α * ϕ i x)
    (x : Fin n → ℝ) :
    (71 / 72 : ℝ) * l1Norm x ≤ volumePsi ϕ x := by
  let ϕC : Fin m → (Fin n → ℝ) → ℂ := fun i y ↦ (ϕ i y : ℂ)
  have hsumC (j : Fin n) : (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕC i),
      L i) ≤ 1 / (24 * ρ * √r) := by simpa only [ϕC, coordSupport_ofReal_comp] using hsum j
  have hϕ0 (i : Fin m) : ϕ i 0 = 0 := by simpa using hhom i 0 0 le_rfl
  have hsum_abs : |∑ i : Fin m, ϕ i x| ≤ (1 / 72 : ℝ) * l1Norm x := by
    have h1 := isL1Lipschitz_sum_of_weight_le hL0 hlip hsumC x 0
    have hsum0 : (∑ i : Fin m, ϕC i 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [ϕC, hϕ0 i]
    change ‖(∑ i : Fin m, ϕC i x) - (∑ i : Fin m, ϕC i 0)‖ ≤
      (1 / (24 * ρ * √r)) * l1Norm (x - 0) at h1
    rw [hsum0, sub_zero, sub_zero, show (∑ i : Fin m, ϕC i x) = ((∑ i : Fin m, ϕ i x : ℝ) : ℂ)
      by simp [ϕC], Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (inv_24_rho_sqrt_le hρ hr) (l1Norm_nonneg x))
  have hneg := neg_le_of_abs_le hsum_abs
  rw [volumePsi_def]; linarith

private lemma continuous_volumePsi {n m : ℕ} {L : Fin m → ℝ} {ϕ : Fin m → (Fin n → ℝ) → ℝ}
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (fun x ↦ (ϕ i x : ℂ))) :
    Continuous (volumePsi ϕ) := by
  have hcont_i (i : Fin m) : Continuous (ϕ i) := Complex.continuous_re.comp (hlip i).continuous
  rw [show volumePsi ϕ = fun x ↦ l1Norm x + ∑ i : Fin m, ϕ i x from funext (volumePsi_def ϕ)]
  fun_prop

/-- Non-negativity of `volumePsi ϕ` under the Theorem 2.7 sparsity, Lipschitz, and positive
homogeneity hypotheses. -/
theorem volumePsi_nonneg {n m : ℕ} {ρ r : ℝ}
    (hρ : 1 < ρ) (hr : 9 ≤ r)
    {ϕ : Fin m → (Fin n → ℝ) → ℝ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (fun x ↦ (ϕ i x : ℂ)))
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤
        1 / (24 * ρ * √r))
    (hhom : ∀ (i : Fin m) (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → ϕ i (α • x) = α * ϕ i x)
    (x : Fin n → ℝ) :
    0 ≤ volumePsi ϕ x :=
  (mul_nonneg (by norm_num) (l1Norm_nonneg x)).trans
    (volumePsi_lower_bound hρ hr hL0 hlip hsum hhom x)

/-- Vanishing of `volumePsi ϕ x` forces `x = 0` under the coercivity hypotheses. -/
theorem eq_zero_of_volumePsi_eq_zero {n m : ℕ} {ρ r : ℝ}
    (hρ : 1 < ρ) (hr : 9 ≤ r)
    {ϕ : Fin m → (Fin n → ℝ) → ℝ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (fun x ↦ (ϕ i x : ℂ)))
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤
        1 / (24 * ρ * √r))
    (hhom : ∀ (i : Fin m) (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → ϕ i (α • x) = α * ϕ i x)
    {x : Fin n → ℝ} (hx : volumePsi ϕ x = 0) :
    x = 0 := by
  have hlow := volumePsi_lower_bound hρ hr hL0 hlip hsum hhom x
  rw [hx] at hlow
  exact eq_zero_of_l1Norm_eq_zero (le_antisymm (by linarith) (l1Norm_nonneg x))

private noncomputable def stdExpWeightNN (n : ℕ) (x : Fin n → ℝ) : ℝ≥0 :=
  ⟨(1 / 2 : ℝ) ^ n * Real.exp (-∑ j : Fin n, |x j|), by positivity⟩

private lemma measurable_stdExpWeightNN (n : ℕ) : Measurable (stdExpWeightNN n) :=
  Measurable.subtype_mk (by fun_prop)

private lemma stdExponentialPi_eq_withDensity_nn (n : ℕ) :
    stdExponentialPi n = (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
      (fun x ↦ (stdExpWeightNN n x : ℝ≥0∞)) := by
  rw [stdExponentialPi_eq_withDensity n]; congr 1; ext x; exact ENNReal.ofReal_eq_coe_nnreal _

private lemma integral_stdExponentialPi_eq_volume {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    (∫ x : Fin n → ℝ, f x ∂stdExponentialPi n) =
      (1 / 2 : ℝ) ^ n * ∫ x : Fin n → ℝ, f x * Real.exp (-l1Norm x) ∂volume := by
  rw [stdExponentialPi_eq_withDensity_nn n,
    integral_withDensity_eq_integral_smul (measurable_stdExpWeightNN n) f]
  have hrew : (fun x : Fin n → ℝ ↦ stdExpWeightNN n x • f x) =
      fun x : Fin n → ℝ ↦ (1 / 2 : ℝ) ^ n * (f x * Real.exp (-l1Norm x)) := by
    ext x; change ((1 / 2 : ℝ) ^ n * Real.exp (-∑ j : Fin n, |x j|)) * f x = _
    rw [l1Norm_def]; ring
  change ∫ x : Fin n → ℝ, stdExpWeightNN n x • f x ∂volume = _
  rw [hrew, integral_const_mul]

/-- Volume representation `(4.2.1)` for `sublevelBody (volumePsi ϕ)` in terms of both the
Lebesgue integral `∫ x, Real.exp (-volumePsi ϕ x) ∂volume` and the symmetric exponential
expectation `((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * ∫ x, Real.exp (-∑ i, ϕ i x)
∂stdExponentialPi n`. -/
theorem volume_real_sublevelBody_volumePsi_eq {n m : ℕ} {ρ r : ℝ}
    (hρ : 1 < ρ) (hr : 9 ≤ r)
    {ϕ : Fin m → (Fin n → ℝ) → ℝ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (fun x ↦ (ϕ i x : ℂ)))
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤
        1 / (24 * ρ * √r))
    (hhom : ∀ (i : Fin m) (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → ϕ i (α • x) = α * ϕ i x) :
    volume.real (sublevelBody (volumePsi ϕ)) =
      (Nat.factorial n : ℝ)⁻¹ * ∫ x : Fin n → ℝ, Real.exp (-volumePsi ϕ x) ∂volume ∧
    volume.real (sublevelBody (volumePsi ϕ)) =
      ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
        ∫ x : Fin n → ℝ, Real.exp (-∑ i : Fin m, ϕ i x) ∂stdExponentialPi n := by
  have hvol1 := volume_real_sublevelBody_eq (continuous_volumePsi hlip)
    (volumePsi_nonneg hρ hr hL0 hlip hsum hhom)
    (fun α x hα ↦ volumePsi_posHom hhom hα x)
    (fun x hx ↦ eq_zero_of_volumePsi_eq_zero hρ hr hL0 hlip hsum hhom hx)
  refine ⟨hvol1, ?_⟩
  rw [hvol1, integral_stdExponentialPi_eq_volume]
  have hrew : (fun x : Fin n → ℝ ↦ Real.exp (-∑ i : Fin m, ϕ i x) * Real.exp (-l1Norm x)) =
      fun x : Fin n → ℝ ↦ Real.exp (-volumePsi ϕ x) := by
    ext x; rw [← Real.exp_add, volumePsi_def]; congr 1; ring
  rw [hrew, ← mul_assoc]; congr 1
  rw [one_div, inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (by positivity), one_div]

/-- Moment expansion `(4.2.2)` under `stdExponentialPi n`: for any `l : ℕ`, the `l`-th moment of
`∑ i, ϕ i x` under `stdExponentialPi n` equals `((2 : ℝ) ^ n)⁻¹` times the sum over
`idx : Fin l → Fin m` of the Lebesgue integrals `∫ x, (∏ s : Fin l, ϕ (idx s) x) * exp (-‖x‖₁)`.
-/
theorem integral_pow_sum_stdExponentialPi_eq {n m : ℕ}
    {ϕ : Fin m → (Fin n → ℝ) → ℝ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (fun x ↦ (ϕ i x : ℂ)))
    (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0) (l : ℕ) :
    ∫ x : Fin n → ℝ, (∑ i : Fin m, (ϕ i x : ℂ)) ^ l ∂stdExponentialPi n =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) *
        ∑ idx : Fin l → Fin m,
          ((∫ x : Fin n → ℝ,
            (∏ s : Fin l, ϕ (idx s) x) * Real.exp (-l1Norm x) ∂volume : ℝ) : ℂ) := by
  have hcont_i : ∀ i : Fin m, Continuous (ϕ i) :=
    fun i ↦ Complex.continuous_re.comp (hlip i).continuous
  let Ltot : ℝ := ∑ i : Fin m, L i
  have hLtot : 0 ≤ Ltot := Finset.sum_nonneg fun i _ ↦ hL0 i
  have hbound_i : ∀ (i : Fin m) (x : Fin n → ℝ), |ϕ i x| ≤ Ltot * l1Norm x := fun i x ↦ by
    have h1 := hlip i x 0; dsimp only at h1
    rw [hϕ0 i, Complex.ofReal_zero, sub_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := L) (fun k _ ↦ hL0 k) (Finset.mem_univ i)) (l1Norm_nonneg x))
  have hint_prod : ∀ idx : Fin l → Fin m,
      Integrable (fun x : Fin n → ℝ ↦
        (∏ s : Fin l, ϕ (idx s) x) * Real.exp (-l1Norm x)) volume := by
    intro idx
    refine ((integrable_exp_neg_mul_l1Norm_volume n (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (Ltot ^ l * (2 ^ l * (Nat.factorial l : ℝ)))).mono' (by fun_prop)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Finset.abs_prod]
    have hprod_le : ∀ {k : ℕ} (idx' : Fin k → Fin m),
        (∏ s : Fin k, |ϕ (idx' s) x|) ≤ (Ltot * l1Norm x) ^ k := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro idx'; rw [Fin.prod_univ_succ, pow_succ']
          exact mul_le_mul (hbound_i (idx' 0) x) (ih fun s ↦ idx' s.succ)
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hLtot (l1Norm_nonneg x))
    have hexp_le : (l1Norm x) ^ l ≤
        (2 ^ l * (Nat.factorial l : ℝ)) * Real.exp ((1 / 2 : ℝ) * l1Norm x) := by
      have hpow := Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * l1Norm x)
        (mul_nonneg (by norm_num) (l1Norm_nonneg x)) l
      have hfac_pos : (0 : ℝ) < (Nat.factorial l : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
      rw [mul_pow, mul_div_assoc] at hpow
      calc (l1Norm x) ^ l
          = (2 ^ l * (Nat.factorial l : ℝ)) *
              ((1 / 2 : ℝ) ^ l * ((l1Norm x) ^ l / (Nat.factorial l : ℝ))) := by
            field_simp [hfac_pos.ne']; rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ (2 ^ l * (Nat.factorial l : ℝ)) * Real.exp ((1 / 2 : ℝ) * l1Norm x) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    calc (∏ s : Fin l, |ϕ (idx s) x|) * Real.exp (-l1Norm x)
        ≤ (Ltot * l1Norm x) ^ l * Real.exp (-l1Norm x) :=
          mul_le_mul_of_nonneg_right (hprod_le idx) (Real.exp_pos _).le
      _ ≤ (Ltot ^ l * ((2 ^ l * (Nat.factorial l : ℝ)) * Real.exp ((1 / 2 : ℝ) * l1Norm x))) *
            Real.exp (-l1Norm x) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hLtot l)) (Real.exp_pos _).le
      _ = (Ltot ^ l * (2 ^ l * (Nat.factorial l : ℝ))) * Real.exp (-(1 / 2 : ℝ) * l1Norm x) := by
          rw [mul_assoc, mul_assoc (2 ^ l * _), ← Real.exp_add,
            show (1 / 2 : ℝ) * l1Norm x + -l1Norm x = -(1 / 2 : ℝ) * l1Norm x by ring, ← mul_assoc]
  have hpt_eq : ∀ x : Fin n → ℝ, (∑ i : Fin m, ϕ i x) ^ l * Real.exp (-l1Norm x) =
      ∑ idx : Fin l → Fin m, (∏ s : Fin l, ϕ (idx s) x) * Real.exp (-l1Norm x) :=
    fun x ↦ by rw [Fintype.sum_pow, Finset.sum_mul]
  have hsum_eq : (∫ x : Fin n → ℝ, (∑ i : Fin m, ϕ i x) ^ l * Real.exp (-l1Norm x) ∂volume) =
      ∑ idx : Fin l → Fin m,
        ∫ x : Fin n → ℝ, (∏ s : Fin l, ϕ (idx s) x) * Real.exp (-l1Norm x) ∂volume := by
    simp_rw [hpt_eq]; exact integral_finsetSum _ fun idx _ ↦ hint_prod idx
  have hcomm : (∫ x : Fin n → ℝ, (∑ i : Fin m, (ϕ i x : ℂ)) ^ l ∂stdExponentialPi n) =
      ((∫ x : Fin n → ℝ, (∑ i : Fin m, ϕ i x) ^ l ∂stdExponentialPi n : ℝ) : ℂ) := by
    have hint_real : Integrable (fun x : Fin n → ℝ ↦ (∑ i : Fin m, ϕ i x) ^ l)
        (stdExponentialPi n) := by
      rw [stdExponentialPi_eq_withDensity_nn n,
        integrable_withDensity_iff_integrable_smul (measurable_stdExpWeightNN n)]
      have hrew : (fun x : Fin n → ℝ ↦ stdExpWeightNN n x • (∑ i : Fin m, ϕ i x) ^ l) =
          fun x : Fin n → ℝ ↦
            (1 / 2 : ℝ) ^ n * ((∑ i : Fin m, ϕ i x) ^ l * Real.exp (-l1Norm x)) := by
        ext x; change ((1 / 2 : ℝ) ^ n * Real.exp (-∑ j : Fin n, |x j|)) *
          (∑ i : Fin m, ϕ i x) ^ l = _; rw [l1Norm_def]; ring
      change Integrable (fun x : Fin n → ℝ ↦ stdExpWeightNN n x • (∑ i : Fin m, ϕ i x) ^ l) volume
      rw [hrew]; simp_rw [hpt_eq]
      exact (integrable_finsetSum _ fun idx _ ↦ hint_prod idx).const_mul _
    have hofReal := Complex.ofRealCLM.integral_comp_comm hint_real
    have hptC : (fun x : Fin n → ℝ ↦ Complex.ofRealCLM ((∑ i : Fin m, ϕ i x) ^ l)) =
        fun x : Fin n → ℝ ↦ (∑ i : Fin m, (ϕ i x : ℂ)) ^ l := by
      ext x; change (((∑ i : Fin m, ϕ i x) ^ l : ℝ) : ℂ) = _; push_cast; rfl
    rw [← hptC, hofReal]; rfl
  rw [hcomm, integral_stdExponentialPi_eq_volume, hsum_eq]; push_cast; rw [one_div, inv_pow]

/-- Logarithmic-degree relative Taylor approximation of `volume.real (sublevelBody (volumePsi ϕ))`
from the moments `(4.2.2)`: under Theorem 2.7 conditions (`1 < ρ`, `9 ≤ r`, `0 < ε`, `0 ≤ L i`,
`L i`-Lipschitzness in `ℓ¹`, coordinate-support bound `r`,
`∑_{i : j ∈ coordSupport (ϕ i)} L i ≤ 1 / (24 * ρ * √r)`, and positive homogeneity), there exist a
holomorphic logarithm branch `f` on `Metric.ball 0 ρ` satisfying the triangular derivative
recurrence with moments `(4.2.2)` and a degree
`k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log ((2 : ℝ) ^ max n 1)) /`
`((ρ - 1) ^ 2 * ε)) / Real.log ((ρ + 1) / 2))` achieving relative error `ε`. -/
theorem relative_approx_volume_sublevelBody {n m : ℕ} {ρ r ε : ℝ}
    (hρ : 1 < ρ) (hr : 9 ≤ r) (hε : 0 < ε)
    {ϕ : Fin m → (Fin n → ℝ) → ℝ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (fun x ↦ (ϕ i x : ℂ)))
    (hsupp : ∀ i : Fin m, ((coordSupport (ϕ i)).card : ℝ) ≤ r)
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤
        1 / (24 * ρ * √r))
    (hhom : ∀ (i : Fin m) (α : ℝ) (x : Fin n → ℝ), 0 ≤ α → ϕ i (α • x) = α * ϕ i x) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ f)
        (fun z ↦ expectationParam (stdExponentialPi n) (fun i x ↦ -(ϕ i x : ℂ)) z)
        (Metric.ball 0 ρ) ∧
      (∀ j : ℕ,
        let mom : ℕ → ℂ := fun l ↦
          (-1 : ℂ) ^ l * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
            ∑ idx : Fin l → Fin m,
              ((∫ x : Fin n → ℝ,
                (∏ s : Fin l, ϕ (idx s) x) * Real.exp (-l1Norm x) ∂volume : ℝ) : ℂ)
        iteratedDeriv (j + 1) f 0 =
          mom (j + 1) -
            ∑ l ∈ Finset.Ico 1 (j + 1),
              (Nat.choose j l : ℂ) * iteratedDeriv (j + 1 - l) f 0 * mom l) ∧
      ∃ k : ℕ,
        k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log ((2 : ℝ) ^ max n 1)) /
          ((ρ - 1) ^ 2 * ε)) / Real.log ((ρ + 1) / 2)) ∧
        RelApprox ε
          (((2 : ℝ) ^ n / (Nat.factorial n : ℝ) : ℂ) * Complex.exp (Complex.taylorSum k f 0 1))
          (volume.real (sublevelBody (volumePsi ϕ)) : ℂ) := by
  let ϕC : Fin m → (Fin n → ℝ) → ℂ := fun i x ↦ -(ϕ i x : ℂ)
  let M : ℝ := (2 : ℝ) ^ max n 1
  have hρ_pos : 0 < ρ := by linarith
  have hM1 : 1 < M := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    (by simpa [M] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_right n 1))
  have hϕ0 : ∀ i : Fin m, ϕ i 0 = 0 := fun i ↦ by simpa using hhom i 0 0 le_rfl
  have hϕC0 : ∀ i : Fin m, ϕC i 0 = 0 := fun i ↦ by simp [ϕC, hϕ0 i]
  have hlipC : ∀ i : Fin m, IsL1Lipschitz (L i) (ϕC i) := fun i ↦ (hlip i).neg
  have hcoordC : ∀ i : Fin m, coordSupport (ϕC i) = coordSupport (ϕ i) := fun i ↦ by
    change coordSupport (fun x ↦ -(ϕ i x : ℂ)) = coordSupport (ϕ i)
    rw [coordSupport_neg_eq, coordSupport_ofReal_comp]
  have hsuppC : ∀ i : Fin m, ((coordSupport (ϕC i)).card : ℝ) ≤ r := fun i ↦
    (hcoordC i).symm ▸ hsupp i
  let c : ℝ := 1 / (24 * ρ * √r)
  have hsumC : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕC i), L i) ≤ c := fun j ↦ by
    simpa only [hcoordC] using hsum j
  have hrho_c : ρ * c ≤ 1 / 72 := by
    have hsqrt : (3 : ℝ) ≤ √r := by simpa using Real.sqrt_le_sqrt (by linarith : (3 : ℝ) ^ 2 ≤ r)
    calc ρ * c = 1 / (24 * √r) := by dsimp only [c]; field_simp [hρ_pos.ne']
      _ ≤ 1 / 72 := by
        simpa [show (24 : ℝ) * 3 = 72 by norm_num] using
          one_div_le_one_div_of_le (by norm_num) (by linarith : (24 : ℝ) * 3 ≤ 24 * √r)
  have hint_R : Integrable (fun x ↦ Real.exp ((2 * ρ) * ∑ i : Fin m, ‖ϕC i x‖))
      (stdExponentialPi n) := by
    have hsum_le : ∀ x : Fin n → ℝ, ∑ i : Fin m, ‖ϕC i x‖ ≤ c * l1Norm x := fun x ↦ by
      simpa [hϕC0] using sum_norm_sub_le_weight_mul_l1Norm hL0 hlipC hsumC x 0
    have hcont_i : ∀ i : Fin m, Continuous (fun x ↦ ‖ϕC i x‖) := fun i ↦ (hlipC i).continuous.norm
    refine (integrable_exp_mul_l1Norm_stdExponentialPi n (by norm_num : (1 / 36 : ℝ) < 1)).mono'
      (show Continuous _ by fun_prop).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; refine Real.exp_le_exp.mpr ?_
    calc (2 * ρ) * ∑ i : Fin m, ‖ϕC i x‖ ≤ (2 * ρ) * (c * l1Norm x) :=
          mul_le_mul_of_nonneg_left (hsum_le x) (by positivity)
      _ = 2 * (ρ * c) * l1Norm x := by ring
      _ ≤ (1 / 36 : ℝ) * l1Norm x := by nlinarith [l1Norm_nonneg x, hrho_c]
  obtain ⟨_, hexp_bound, _⟩ :=
    exponential_expectationParam_holomorphic_and_bound_of_family hL0 hlipC hϕC0 hsumC
      (1 : ℂ) hρ (by rw [norm_one, one_mul]; exact hrho_c.trans (by norm_num))
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (‖(1 : ℂ)‖ * ρ),
      expectationParam (stdExponentialPi n) ϕC w ≠ 0 ∧
        ‖expectationParam (stdExponentialPi n) ϕC w‖ ≤ M := by
    intro w hw; rw [Metric.mem_closedBall, dist_zero_right, norm_one, one_mul] at hw
    refine ⟨?_, ?_⟩
    · rw [expectationParam_def]
      have hψ_sum : ∀ j : Fin n, (∑ i ∈ Finset.univ.filter fun i : Fin m ↦
          j ∈ coordSupport (fun x ↦ w * ϕC i x), ‖w‖ * L i) ≤ 1 / (24 * √r) := fun j ↦ by
        have hsub : (Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (fun x ↦ w * ϕC i x)) ⊆
            (Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕC i)) := fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact coordSupport_const_mul_subset w (ϕC i) hi
        calc _ ≤ ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕC i), ‖w‖ * L i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
                mul_nonneg (norm_nonneg w) (hL0 i)
          _ = ‖w‖ * ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕC i), L i :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ρ * c := mul_le_mul hw (hsumC j) (Finset.sum_nonneg fun i _ ↦ hL0 i) hρ_pos.le
          _ = 1 / (24 * √r) := by dsimp only [c]; field_simp [hρ_pos.ne']
      have hne := exponential_integral_ne_zero hr (fun i ↦ mul_nonneg (norm_nonneg w) (hL0 i))
        (fun i ↦ (hlipC i).const_mul w) (fun i ↦ (Nat.cast_le.mpr
          (Finset.card_le_card (coordSupport_const_mul_subset w (ϕC i)))).trans (hsuppC i)) hψ_sum
      rwa [show (fun x : Fin n → ℝ ↦ Complex.exp (w * ∑ i : Fin m, ϕC i x)) =
        fun x : Fin n → ℝ ↦ Complex.exp (∑ i : Fin m, w * ϕC i x) by ext x; rw [Finset.mul_sum]]
    · have hw_mem : w ∈ Metric.closedBall (0 : ℂ) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hw
      exact (by simpa only [one_mul] using hexp_bound w hw_mem :
        ‖expectationParam (stdExponentialPi n) ϕC w‖ ≤ (2 : ℝ) ^ n).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_left n 1))
  obtain ⟨f, hf_diff, hf0, hf_eq, hf_deriv, k, hk_le, hrel⟩ :=
    relative_approx_expectationParam (stdExponentialPi n) ϕC (1 : ℂ) hρ hM1 hε (by positivity)
      (by rw [norm_one, one_mul]; linarith) (fun i ↦ (hlipC i).continuous.aestronglyMeasurable)
      hint_R hbound
  refine ⟨f, hf_diff, hf0, fun z hz ↦ by simpa only [one_mul] using hf_eq hz, fun j ↦ ?_, k,
    hk_le, ?_⟩
  · have hmom_eq : ∀ l : ℕ,
        (1 : ℂ) ^ l * (∫ x : Fin n → ℝ, (∑ i : Fin m, ϕC i x) ^ l ∂stdExponentialPi n) =
          (-1 : ℂ) ^ l * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
            ∑ idx : Fin l → Fin m,
              ((∫ x : Fin n → ℝ,
                (∏ s : Fin l, ϕ (idx s) x) * Real.exp (-l1Norm x) ∂volume : ℝ) : ℂ) := fun l ↦ by
      have hneg_pow : (fun x : Fin n → ℝ ↦ (∑ i : Fin m, ϕC i x) ^ l) =
          fun x : Fin n → ℝ ↦ (-1 : ℂ) ^ l * (∑ i : Fin m, (ϕ i x : ℂ)) ^ l := by
        ext x; rw [show ∑ i : Fin m, ϕC i x = (-1 : ℂ) * ∑ i : Fin m, (ϕ i x : ℂ) by
          simp [ϕC, Finset.sum_neg_distrib], mul_pow]
      rw [one_pow, one_mul, hneg_pow, integral_const_mul,
        integral_pow_sum_stdExponentialPi_eq hL0 hlip hϕ0 l, mul_assoc]
    have hdj := hf_deriv j; rw [hmom_eq (j + 1)] at hdj; rw [hdj]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [hmom_eq l]
  · let c₀ : ℂ := (((2 : ℝ) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ)
    have hc₀_ne : c₀ ≠ 0 := by dsimp only [c₀]; rw [ne_eq, Complex.ofReal_eq_zero]; positivity
    have hrel_mul := hrel.const_mul hc₀_ne
    have hvol_eq := (volume_real_sublevelBody_volumePsi_eq hρ hr hL0 hlip hsum hhom).2
    have hrhs_eq : c₀ * expectationParam (stdExponentialPi n) ϕC (1 : ℂ) =
        (volume.real (sublevelBody (volumePsi ϕ)) : ℂ) := by
      rw [expectationParam_def]
      have hint_exp_C := integrable_exp_of_isL1Lipschitz
        ((inv_24_rho_sqrt_le hρ hr).trans_lt (by norm_num))
        (isL1Lipschitz_sum_of_weight_le hL0 hlipC hsumC)
      have hcast_fn : (fun x : Fin n → ℝ ↦ Complex.exp (∑ i : Fin m, ϕC i x)) =
          fun x : Fin n → ℝ ↦ ((Real.exp (-∑ i : Fin m, ϕ i x) : ℝ) : ℂ) := by
        ext x; rw [show ∑ i : Fin m, ϕC i x = ((-∑ i : Fin m, ϕ i x : ℝ) : ℂ) by
          simp [ϕC, Finset.sum_neg_distrib], Complex.ofReal_exp]
      have hint_exp_R : Integrable
          (fun x : Fin n → ℝ ↦ Real.exp (-∑ i : Fin m, ϕ i x)) (stdExponentialPi n) :=
        (Complex.reCLM.integrable_comp hint_exp_C).congr (.of_forall fun x ↦ by
          simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
            congrArg Complex.re (congrFun hcast_fn x))
      have hint_eq :
          (∫ x : Fin n → ℝ, Complex.exp ((1 : ℂ) * ∑ i : Fin m, ϕC i x) ∂stdExponentialPi n) =
          ((∫ x : Fin n → ℝ, Real.exp (-∑ i : Fin m, ϕ i x) ∂stdExponentialPi n : ℝ) : ℂ) := by
        simp_rw [one_mul]; rw [hcast_fn]; exact Complex.ofRealCLM.integral_comp_comm hint_exp_R
      rw [hint_eq]; dsimp only [c₀]; rw [← Complex.ofReal_mul, ← hvol_eq]
    rw [hrhs_eq, show c₀ = ((2 : ℝ) ^ n / (Nat.factorial n : ℝ) : ℂ) by
      dsimp only [c₀]; push_cast; rfl] at hrel_mul; exact hrel_mul

/-! ### Section 4.2: Support functions, unit cube, and polar of Minkowski sum -/

/-- Unit hypercube `[-1, 1]^n` in `EuclideanSpace ℝ (Fin n)` backed by `Convex.hypercubeSet 0 1`. -/
noncomputable def unitCubeBody (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := Convex.hypercubeSet 0 1; convex' := Convex.convex_hypercubeSet 0 1
  isCompact' := (Convex.CenteredZonotope.toSet_hypercubeZonotope (0 : EuclideanSpace ℝ (Fin n))
    zero_le_one) ▸ (Convex.CenteredZonotope.hypercubeZonotope _ 1).isCompact_toSet
  nonempty' := ⟨0, Convex.center_mem_hypercubeSet 0 zero_le_one⟩
@[simp] theorem coe_unitCubeBody (n : ℕ) :
    (unitCubeBody n : Set (EuclideanSpace ℝ (Fin n))) = Convex.hypercubeSet 0 1 := (rfl)
@[simp] theorem mem_unitCubeBody {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCubeBody n ↔ ∀ j : Fin n, |x j| ≤ 1 := by
  rw [← SetLike.mem_coe, coe_unitCubeBody, Convex.mem_hypercubeSet_iff]; simp
theorem unitCubeBody_eq_hypercubeZonotope_toSet (n : ℕ) :
    (unitCubeBody n : Set (EuclideanSpace ℝ (Fin n))) =
      (Convex.CenteredZonotope.hypercubeZonotope (0 : EuclideanSpace ℝ (Fin n)) 1).toSet :=
  (Convex.CenteredZonotope.toSet_hypercubeZonotope (0 : EuclideanSpace ℝ (Fin n)) zero_le_one).symm
theorem zero_mem_interior_unitCubeBody (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior
    (unitCubeBody n : Set (EuclideanSpace ℝ (Fin n))) := mem_interior_iff_mem_nhds.mpr
  (Metric.mem_nhds_iff.mpr ⟨1, one_pos, fun y hy ↦ mem_unitCubeBody.mpr fun j ↦
    (PiLp.norm_apply_le y j).trans (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)⟩)
theorem neg_mem_unitCubeBody {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ unitCubeBody n) :
    -y ∈ unitCubeBody n := mem_unitCubeBody.mpr fun j ↦ by simpa using mem_unitCubeBody.mp hy j
section OriginSegment
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Symmetric line segment `[-v, v]` as a `ConvexBody`. -/
noncomputable def originSegmentBody (v : E) : ConvexBody E where
  carrier := segment ℝ (-v) v; convex' := convex_segment (-v) v
  isCompact' := (Convex.isPolytope_segment (-v) v).isCompact
  nonempty' := ⟨-v, left_mem_segment ℝ (-v) v⟩
@[simp] theorem coe_originSegmentBody (v : E) :
    (originSegmentBody v : Set E) = segment ℝ (-v) v := (rfl)
@[simp] theorem mem_originSegmentBody {v x : E} :
    x ∈ originSegmentBody v ↔ x ∈ segment ℝ (-v) v := Iff.rfl
theorem zero_mem_originSegmentBody (v : E) : (0 : E) ∈ originSegmentBody v :=
  mem_originSegmentBody.mpr ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
theorem neg_mem_originSegmentBody {v x : E} (hx : x ∈ originSegmentBody v) :
    -x ∈ originSegmentBody v := let ⟨a, b, ha, hb, _, h⟩ := mem_originSegmentBody.mp hx
  mem_originSegmentBody.mpr ⟨b, a, hb, ha, by linarith, by rw [← h]; module⟩
end OriginSegment
/-- Cross-polytope `{w ∈ ℝⁿ | ∑ k, |w k| ≤ 1}` backed by `TauCeti.l1Ball (Fin n)`. -/
noncomputable def crossPolytopeBody (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := WithLp.ofLp ⁻¹' TauCeti.l1Ball (Fin n)
  convex' := (TauCeti.convex_l1Ball (Fin n)).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  isCompact' := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n ↦ ℝ)).toHomeomorph.isCompact_preimage.mpr (TauCeti.isCompact_l1Ball (Fin n))
  nonempty' := ⟨0, (TauCeti.mem_l1Ball (Fin n) 0).mpr (by simp)⟩
@[simp] theorem coe_crossPolytopeBody (n : ℕ) : (crossPolytopeBody n :
    Set (EuclideanSpace ℝ (Fin n))) = WithLp.ofLp ⁻¹' TauCeti.l1Ball (Fin n) := (rfl)
@[simp] theorem mem_crossPolytopeBody {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ crossPolytopeBody n ↔ ∑ k : Fin n, |w k| ≤ 1 := TauCeti.mem_l1Ball (Fin n) w.ofLp
section PolarBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
/-- One-sided polar body `K° = {z | ∀ y ∈ K, inner ℝ y z ≤ 1}` when `0 ∈ interior K`. -/
noncomputable def polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    ConvexBody E where
  carrier := {z : E | ∀ y ∈ K, inner ℝ y z ≤ 1}; nonempty' := ⟨0, fun _ _ ↦ by simp⟩
  convex' := fun _ hz₁ _ hz₂ _ _ ha hb _ y hy ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; nlinarith [hz₁ y hy,
      hz₂ y hy]
  isCompact' := by
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
    refine (isCompact_closedBall (0 : E) (R / 2)⁻¹).of_isClosed_subset ((by ext; simp :
      {z : E | ∀ y ∈ K, inner ℝ y z ≤ 1} = ⋂ y ∈ (K : Set E), {z | inner ℝ y z ≤ 1}) ▸
        isClosed_biInter fun _ _ ↦ isClosed_le (by fun_prop) continuous_const) fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]; by_cases hz0 : z = 0
    · simpa [hz0] using inv_nonneg.mpr (half_pos hR).le
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hle := hz (((R / 2) / ‖z‖) • z) (hball (Metric.mem_ball.mpr (by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hR).le hn.le),
          div_mul_cancel₀ _ hn.ne']; exact half_lt_self hR)))
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ hn.ne'] at hle; rwa [← one_div, le_div_iff₀' (half_pos hR)]
@[simp] theorem coe_polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (polarBody K hK : Set E) = {z : E | ∀ y ∈ K, inner ℝ y z ≤ 1} := (rfl)
@[simp] theorem mem_polarBody {K : ConvexBody E} {hK : (0 : E) ∈ interior (K : Set E)} {z : E} :
    z ∈ polarBody K hK ↔ ∀ y ∈ K, inner ℝ y z ≤ 1 := Iff.rfl
end PolarBody
private lemma innerSupportFun_zero_body {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E) :
    (0 : ConvexBody E).innerSupportFun u = 0 := by
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_zero]
private lemma innerSupportFun_add_body {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K L : ConvexBody E) (u : E) :
    (K + L).innerSupportFun u = K.innerSupportFun u + L.innerSupportFun u := by
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add]
private lemma mem_finset_sum_coe_convexBody {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [ContinuousAdd V] {ι : Type*} (s : Finset ι) (B : ι → ConvexBody V) {x : V} :
    x ∈ ((∑ i ∈ s, B i : ConvexBody V) : Set V) ↔ ∃ g : ι → V, (∀ i ∈ s, g i ∈ B i) ∧
      ∑ i ∈ s, g i = x := by
  classical induction s using Finset.induction generalizing x with
  | empty => simp only [Finset.sum_empty, ConvexBody.coe_zero, Set.mem_zero, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, true_and]; exact ⟨fun h ↦ ⟨0, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ConvexBody.coe_add]; refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ?_,
      fun ⟨g, hg, hgx⟩ ↦ ⟨g i, hg i (Finset.mem_insert_self i s), ∑ j ∈ s, g j, (ih (x :=
        ∑ j ∈ s, g j)).mpr ⟨g, fun j hj ↦ hg j (Finset.mem_insert_of_mem hj), rfl⟩,
        by dsimp only; rw [← Finset.sum_insert hi, hgx]⟩⟩
    obtain ⟨g, hg, rfl⟩ := (ih (x := b)).mp hb; dsimp only at hab
    exact ⟨Function.update g i a, fun j hj ↦ by rcases Finset.mem_insert.mp hj with rfl | hjs <;>
      [simpa using ha; simpa [ne_of_mem_of_not_mem hjs hi] using hg j hjs], by
      rw [Finset.sum_insert hi, Function.update_self, Finset.sum_congr rfl fun j hj ↦
        Function.update_of_ne (ne_of_mem_of_not_mem hj hi) a g, hab]⟩

/-- Support function of `unitCubeBody n` is `l1Norm`. -/
theorem sSup_inner_unitCubeBody_eq_l1Norm (n : ℕ) (x : Fin n → ℝ) :
    sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 x)) '' (unitCubeBody n : Set _)) = l1Norm x := by
  rw [← ConvexBody.innerSupportFun_def]
  refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr fun y hy ↦ ?_) ?_
  · rw [PiLp.inner_apply, l1Norm_def]; exact Finset.sum_le_sum fun j _ ↦ by
      simpa [RCLike.inner_apply, mul_comm] using (le_abs_self (y j * x j)).trans (abs_mul (y j)
        (x j) ▸ mul_le_of_le_one_left (abs_nonneg (x j)) (mem_unitCubeBody.mp hy j))
  · let s : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if 0 ≤ x j then (1 : ℝ) else -1
    have hdot : inner ℝ s (WithLp.toLp 2 x) = l1Norm x := by
      rw [PiLp.inner_apply, l1Norm_def]; exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : 0 ≤ x j <;> [simp [s, RCLike.inner_apply, h, abs_of_nonneg h];
          simp [s, RCLike.inner_apply, h, abs_of_neg (lt_of_not_ge h)]]
    exact hdot ▸ (unitCubeBody n).inner_le_innerSupportFun (WithLp.toLp 2 x)
      (mem_unitCubeBody.mpr fun j ↦ by by_cases h : 0 ≤ x j <;> simp [s, h])
/-- `crossPolytopeBody n` equals `polarBody (unitCubeBody n) (zero_mem_interior_unitCubeBody n)`. -/
theorem coe_crossPolytopeBody_eq_polarBody (n : ℕ) : (crossPolytopeBody n : Set
    (EuclideanSpace ℝ (Fin n))) = (polarBody (unitCubeBody n) (zero_mem_interior_unitCubeBody n) :
      Set _) := by
  ext z; simp only [SetLike.mem_coe, mem_crossPolytopeBody, mem_polarBody]
  rw [← ConvexBody.innerSupportFun_le_iff, ConvexBody.innerSupportFun_def,
    ← WithLp.toLp_ofLp 2 z, sSup_inner_unitCubeBody_eq_l1Norm, l1Norm_def]
/-- `B ⊆ L • unitCubeBody n` (`0 ≤ L`) has an `L`-Lipschitz support function in `ℓ¹`. -/
theorem isL1Lipschitz_sSup_inner_of_subset_smul_unitCubeBody {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {B : ConvexBody (EuclideanSpace ℝ (Fin n))} (hB : (B : Set _) ⊆ L • (unitCubeBody n :
      Set (EuclideanSpace ℝ (Fin n)))) : IsL1Lipschitz L (fun x ↦ ((sSup ((fun y ↦ inner ℝ y
      (WithLp.toLp 2 x)) '' (B : Set (EuclideanSpace ℝ (Fin n)))) : ℝ) : ℂ)) := fun x₁ x₂ ↦ by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← ConvexBody.innerSupportFun_def B (WithLp.toLp 2 x₁),
    ← ConvexBody.innerSupportFun_def B (WithLp.toLp 2 x₂)]
  have hsub (u v : Fin n → ℝ) : B.innerSupportFun (WithLp.toLp 2 u) -
      B.innerSupportFun (WithLp.toLp 2 v) ≤ L * l1Norm (u - v) := by
    obtain ⟨y, hy, hyu⟩ := B.exists_mem_inner_eq_innerSupportFun (WithLp.toLp 2 u)
    have h2 := B.inner_le_innerSupportFun (WithLp.toLp 2 v) hy; obtain ⟨y₀, hy₀, rfl⟩ := hB hy
    have h3 : inner ℝ (L • y₀) (WithLp.toLp 2 (u - v)) ≤ L * l1Norm (u - v) := by
      rw [real_inner_smul_left]; refine mul_le_mul_of_nonneg_left ?_ hL
      rw [← sSup_inner_unitCubeBody_eq_l1Norm n (u - v), ← ConvexBody.innerSupportFun_def]
      exact (unitCubeBody n).inner_le_innerSupportFun (WithLp.toLp 2 (u - v)) hy₀
    rw [WithLp.toLp_sub, inner_sub_right] at h3; rw [← hyu]; linarith
  exact abs_sub_le_iff.mpr ⟨hsub x₁ x₂, by rw [← neg_sub x₂ x₁, l1Norm_neg]; exact hsub x₂ x₁⟩
/-- Any `B ⊆ unitCubeBody n` has a `1`-Lipschitz support function in `ℓ¹`. -/
theorem isL1Lipschitz_sSup_inner_of_subset_unitCubeBody {n : ℕ}
    {B : ConvexBody (EuclideanSpace ℝ (Fin n))} (hB : (B : Set (EuclideanSpace ℝ (Fin n))) ⊆
      unitCubeBody n) : IsL1Lipschitz 1 (fun x ↦ ((sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 x)) ''
      (B : Set (EuclideanSpace ℝ (Fin n)))) : ℝ) : ℂ)) :=
  isL1Lipschitz_sSup_inner_of_subset_smul_unitCubeBody zero_le_one (by simpa using hB)
/-- Coordinate support bound for `sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 ·)) '' (B : Set _))`. -/
theorem coordSupport_sSup_inner_subset {n : ℕ} (B : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin n)) (hB : ∀ y ∈ B, ∀ j : Fin n, j ∉ S → y j = 0) : coordSupport (fun x ↦
      sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 x)) '' (B : Set _))) ⊆ S :=
  coordSupport_subset_of_dependsOn _ S fun x₁ x₂ hx ↦ by
    have hin (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ B) : inner ℝ y (WithLp.toLp 2 x₁) =
        inner ℝ y (WithLp.toLp 2 x₂) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j ∈ S <;> [simp [hx j hj]; simp [hB y hy j hj]]
    rw [← ConvexBody.innerSupportFun_def, ← ConvexBody.innerSupportFun_def]
    exact le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr fun y hy ↦ hin y hy ▸
      B.inner_le_innerSupportFun (WithLp.toLp 2 x₂) hy) (ConvexBody.innerSupportFun_le_iff.mpr
      fun y hy ↦ (hin y hy).symm ▸ B.inner_le_innerSupportFun (WithLp.toLp 2 x₁) hy)
/-- If `0 ∈ B i` for all `i`, then `0 ∈ interior (unitCubeBody n + ∑ i, B i)`. -/
theorem zero_mem_interior_unitCubeBody_add {n m : ℕ} {B : Fin m → ConvexBody (EuclideanSpace ℝ
    (Fin n))} (h0 : ∀ i : Fin m, (0 : EuclideanSpace ℝ (Fin n)) ∈ B i) : (0 : EuclideanSpace ℝ
    (Fin n)) ∈ interior ((unitCubeBody n + ∑ i : Fin m, B i : ConvexBody _) : Set _) :=
  interior_mono (fun y hy ↦ ConvexBody.coe_add (unitCubeBody n) (∑ i, B i) ▸
    Set.mem_of_eq_of_mem (add_zero y).symm (Set.add_mem_add hy ((mem_finset_sum_coe_convexBody
      Finset.univ B).mpr ⟨0, fun i _ ↦ h0 i, by simp⟩))) (zero_mem_interior_unitCubeBody n)
private lemma volumePsi_innerSupportFun_eq {n m : ℕ}
    (B : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))) (x : Fin n → ℝ) :
    volumePsi (fun i y ↦ (B i).innerSupportFun (WithLp.toLp 2 y)) x =
      (unitCubeBody n + ∑ i : Fin m, B i).innerSupportFun (WithLp.toLp 2 x) := by
  have hsum (s : Finset (Fin m)) : (∑ i ∈ s, B i).innerSupportFun (WithLp.toLp 2 x) =
      ∑ i ∈ s, (B i).innerSupportFun (WithLp.toLp 2 x) := by
    classical induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty, innerSupportFun_zero_body]
    | @insert i s hi ih => simp only [Finset.sum_insert hi, innerSupportFun_add_body, ih]
  calc volumePsi (fun i y ↦ (B i).innerSupportFun (WithLp.toLp 2 y)) x
      = l1Norm x + ∑ i : Fin m, (B i).innerSupportFun (WithLp.toLp 2 x) := volumePsi_def _ x
    _ = (unitCubeBody n).innerSupportFun (WithLp.toLp 2 x) +
          (∑ i : Fin m, B i).innerSupportFun (WithLp.toLp 2 x) := by
        rw [ConvexBody.innerSupportFun_def, sSup_inner_unitCubeBody_eq_l1Norm, hsum]
    _ = (unitCubeBody n + ∑ i : Fin m, B i).innerSupportFun (WithLp.toLp 2 x) :=
        (innerSupportFun_add_body _ _ _).symm
private lemma volume_lt_top_and_real_eq_of_toLp_image_eq_compact {n : ℕ} {S : Set (Fin n → ℝ)}
    {T : Set (EuclideanSpace ℝ (Fin n))} (himg : WithLp.toLp 2 '' S = T) (hT : IsCompact T) :
    volume S < ⊤ ∧ volume.real S = volume.real T := by
  have hS : S = WithLp.toLp 2 ⁻¹' T := by ext x; exact ⟨fun hx ↦ himg ▸ ⟨x, hx, rfl⟩,
    fun hx ↦ by obtain ⟨_, hy, hyx⟩ := himg ▸ hx; rwa [← WithLp.toLp_injective 2 hyx]⟩
  have hm : volume S = volume T := (show T = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' S by ext z; exact
    ⟨fun hz ↦ by obtain ⟨_, hx, h⟩ := himg ▸ hz; exact h ▸ hx, fun hz ↦ himg ▸ ⟨z.ofLp, hz,
      WithLp.toLp_ofLp 2 z⟩⟩) ▸ ((PiLp.volume_preserving_ofLp (Fin n)).measure_preimage (hS ▸
        (hT.isClosed.preimage (PiLp.continuous_toLp 2 _)).measurableSet).nullMeasurableSet).symm
  exact ⟨hm ▸ hT.measure_lt_top, by rw [Measure.real, Measure.real, hm]⟩
/-- Set-level polar identity `(4.2.3)` without `0 ∈ B i`. -/
theorem sublevelBody_volumePsi_eq_oneSidedPolar {n m : ℕ} (B : Fin m → ConvexBody
    (EuclideanSpace ℝ (Fin n))) : let K := unitCubeBody n + ∑ i : Fin m, B i
    let ϕ : Fin m → (Fin n → ℝ) → ℝ := fun i x ↦ sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 x)) ''
      (B i : Set _))
    WithLp.toLp 2 '' sublevelBody (volumePsi ϕ) =
      {z : EuclideanSpace ℝ (Fin n) | ∀ y ∈ K, inner ℝ y z ≤ 1} := by
  intro K ϕ; ext z; simp only [Set.mem_image, mem_sublevelBody_iff, mem_ofPred_eq]
  have hϕ : ϕ = fun i x ↦ (B i).innerSupportFun (WithLp.toLp 2 x) :=
    funext fun i ↦ funext fun x ↦ (ConvexBody.innerSupportFun_def (B i) (WithLp.toLp 2 x)).symm
  rw [hϕ]
  refine ⟨fun ⟨x, hx, hxz⟩ y hy ↦ ?_, fun hz ↦ ⟨z.ofLp, ?_, WithLp.toLp_ofLp 2 z⟩⟩
  · rw [volumePsi_innerSupportFun_eq] at hx
    exact hxz ▸ ConvexBody.innerSupportFun_le_iff.mp hx y hy
  · rw [volumePsi_innerSupportFun_eq, WithLp.toLp_ofLp]
    exact ConvexBody.innerSupportFun_le_iff.mpr hz
/-- Polar of Minkowski sum identity `(4.2.3)` (`lipschitz.tex:499–504`) for `0 ∈ B i`. -/
theorem sublevelBody_volumePsi_eq_polarBody {n m : ℕ} {B : Fin m → ConvexBody
    (EuclideanSpace ℝ (Fin n))} (h0 : ∀ i : Fin m, (0 : EuclideanSpace ℝ (Fin n)) ∈ B i) :
    let K := unitCubeBody n + ∑ i : Fin m, B i
    let Kpolar := polarBody K (zero_mem_interior_unitCubeBody_add h0)
    let ϕ : Fin m → (Fin n → ℝ) → ℝ := fun i x ↦ sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 x)) ''
      (B i : Set _))
    WithLp.toLp 2 '' sublevelBody (volumePsi ϕ) = (Kpolar : Set _) ∧ volume (sublevelBody
      (volumePsi ϕ)) < ⊤ ∧ volume.real (sublevelBody (volumePsi ϕ)) = volume.real (Kpolar :
        Set (EuclideanSpace ℝ (Fin n))) := by
  intro K Kpolar ϕ; have himg : WithLp.toLp 2 '' sublevelBody (volumePsi ϕ) = (Kpolar : Set _) :=
    (sublevelBody_volumePsi_eq_oneSidedPolar B).trans (coe_polarBody K _).symm
  obtain ⟨hlt, hvol⟩ := volume_lt_top_and_real_eq_of_toLp_image_eq_compact himg Kpolar.isCompact
  exact ⟨himg, hlt, hvol⟩
/-- Symmetric specialization (`lipschitz.tex:509–510`): `B_i = -B_i`. -/
theorem sublevelBody_volumePsi_eq_linearMap_polar_of_symm {n m : ℕ} {B : Fin m → ConvexBody
    (EuclideanSpace ℝ (Fin n))} (hB_symm : ∀ i : Fin m, ∀ y ∈ B i, -y ∈ B i) :
    let h0 : ∀ i : Fin m, (0 : EuclideanSpace ℝ (Fin n)) ∈ B i := fun i ↦
      (B i).zero_mem_of_symmetric (hB_symm i)
    let K := unitCubeBody n + ∑ i : Fin m, B i
    let Kpolar := polarBody K (zero_mem_interior_unitCubeBody_add h0)
    let P : Set (EuclideanSpace ℝ (Fin n)) := (ContinuousLinearMap.toLinearMap₁₂ (innerSL ℝ :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).polar (K : Set _)
    let ϕ : Fin m → (Fin n → ℝ) → ℝ := fun i x ↦ sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 x)) ''
      (B i : Set _))
    (Kpolar : Set _) = P ∧ WithLp.toLp 2 '' sublevelBody (volumePsi ϕ) = P ∧ volume (sublevelBody
      (volumePsi ϕ)) < ⊤ ∧ volume.real (sublevelBody (volumePsi ϕ)) = volume.real P := by
  intro h0 K Kpolar P ϕ
  have hP : (Kpolar : Set (EuclideanSpace ℝ (Fin n))) = P := by
    have hKs : ∀ y ∈ (K : Set (EuclideanSpace ℝ (Fin n))), -y ∈ (K : Set _) := fun y hy ↦ by
      rw [ConvexBody.coe_add] at hy ⊢; obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
      obtain ⟨g, hg, rfl⟩ := (mem_finset_sum_coe_convexBody Finset.univ B).mp hy₂; rw [neg_add]
      exact Set.add_mem_add (neg_mem_unitCubeBody hy₁) ((mem_finset_sum_coe_convexBody Finset.univ
        B).mpr ⟨fun i ↦ -g i, fun i _ ↦ hB_symm i _ (hg i (Finset.mem_univ i)), by simp⟩)
    ext z; simp only [Kpolar, P, coe_polarBody, mem_ofPred_eq, LinearMap.polar_mem_iff,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, innerSL_apply_apply, Real.norm_eq_abs]
    refine ⟨fun hz y hy ↦ abs_le.mpr ⟨?_, hz y hy⟩, fun hz y hy ↦ (abs_le.mp (hz y hy)).2⟩
    have := hz (-y) (hKs y hy); rw [inner_neg_left] at this; linarith
  obtain ⟨himg, hlt, hvol⟩ := sublevelBody_volumePsi_eq_polarBody h0
  rw [hP] at himg hvol; exact ⟨hP, himg, hlt, hvol⟩
/-- Relative Taylor approximation (`§4.2`) for `volume.real (Kpolar : Set _)` with convex bodies
`B i` satisfying `0 ∈ B i`, `B i ⊆ L i • unitCubeBody n`, and coordinate support in `S i`. -/
theorem relative_approx_volume_sublevelBody_of_convexBody {n m : ℕ} {ρ r ε : ℝ} (hρ : 1 < ρ)
    (hr : 9 ≤ r) (hε : 0 < ε) {B : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))} {L : Fin m → ℝ}
    (S : Fin m → Finset (Fin n)) (h0 : ∀ i : Fin m, (0 : EuclideanSpace ℝ (Fin n)) ∈ B i)
    (hL0 : ∀ i : Fin m, 0 ≤ L i) (hB_sub : ∀ i : Fin m, (B i : Set _) ⊆ L i • (unitCubeBody n :
      Set (EuclideanSpace ℝ (Fin n)))) (hS_card : ∀ i : Fin m, ((S i).card : ℝ) ≤ r)
    (hS_supp : ∀ i : Fin m, ∀ y ∈ B i, ∀ j : Fin n, j ∉ S i → y j = 0) (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ S i, L i) ≤ 1 / (24 * ρ * √r)) :
    let K := unitCubeBody n + ∑ i : Fin m, B i
    let Kpolar := polarBody K (zero_mem_interior_unitCubeBody_add h0)
    let ϕ : Fin m → (Fin n → ℝ) → ℝ := fun i x ↦ sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 x)) ''
      (B i : Set _))
    volume.real (Kpolar : Set (EuclideanSpace ℝ (Fin n))) = volume.real (sublevelBody (volumePsi
      ϕ)) ∧ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧ Set.EqOn
        (Complex.exp ∘ f) (fun z ↦ expectationParam (stdExponentialPi n) (fun i x ↦
          -(ϕ i x : ℂ)) z) (Metric.ball 0 ρ) ∧ (∀ j : ℕ,
            let mom : ℕ → ℂ := fun l ↦ (-1 : ℂ) ^ l * (((2 : ℝ) ^ n)⁻¹ : ℂ) * ∑ idx : Fin l →
              Fin m, ((∫ x : Fin n → ℝ, (∏ s : Fin l, ϕ (idx s) x) * Real.exp (-l1Norm x)
              ∂volume : ℝ) : ℂ)
            iteratedDeriv (j + 1) f 0 = mom (j + 1) - ∑ l ∈ Finset.Ico 1 (j + 1),
              (Nat.choose j l : ℂ) * iteratedDeriv (j + 1 - l) f 0 * mom l) ∧
        ∃ k : ℕ, k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log ((2 : ℝ) ^ max n 1)) /
          ((ρ - 1) ^ 2 * ε)) / Real.log ((ρ + 1) / 2)) ∧ RelApprox ε (((2 : ℝ) ^ n /
            (Nat.factorial n : ℝ) : ℂ) * Complex.exp (Complex.taylorSum k f 0 1)) (volume.real
              (Kpolar : Set (EuclideanSpace ℝ (Fin n))) : ℂ) := by
  intro K Kpolar ϕ; have hc i := coordSupport_sSup_inner_subset (B i) (S i) (hS_supp i)
  obtain ⟨_, _, hvol⟩ := sublevelBody_volumePsi_eq_polarBody h0
  obtain ⟨f, hf1, hf2, hf3, hf4, k, hk, hrel⟩ := relative_approx_volume_sublevelBody hρ hr hε hL0
    (fun i ↦ isL1Lipschitz_sSup_inner_of_subset_smul_unitCubeBody (hL0 i) (hB_sub i))
    (fun i ↦ (Nat.cast_le.mpr (Finset.card_le_card (hc i))).trans (hS_card i))
    (fun j ↦ (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hc i hi)
      fun i _ _ ↦ hL0 i).trans (hsum j)) (fun i α x hα ↦ by
        rw [← ConvexBody.innerSupportFun_def, ← ConvexBody.innerSupportFun_def, WithLp.toLp_smul]
        exact (B i).innerSupportFun_smul_of_nonneg _ hα)
  rw [hvol] at hrel; exact ⟨hvol.symm, f, hf1, hf2, hf3, hf4, k, hk, hrel⟩

/-! ### Section 4.2: Polytopes, zonotopes, `C_{n+m}` projection, and cross-polytope sections -/

/-- Vertex-maximum formula (`lipschitz.tex:505–507`). -/
theorem sSup_inner_eq_sup'_of_eq_convexHull {n : ℕ} (B : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {V : Finset (EuclideanSpace ℝ (Fin n))} (hV : V.Nonempty) (hB : (B : Set
      (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (V : Set _)) (u : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun y ↦ inner ℝ y u) '' (B : Set _)) = V.sup' hV (fun y ↦ inner ℝ y u) := by
  have hc : Convex ℝ {x | inner ℝ x u ≤ V.sup' hV (fun y ↦ inner ℝ y u)} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab; change inner ℝ (a • x₁ + b • x₂) u ≤ _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; exact (add_le_add
      (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)).trans_eq
        (by rw [← add_mul, hab, one_mul])
  rw [← ConvexBody.innerSupportFun_def]
  exact le_antisymm
    (ConvexBody.innerSupportFun_le_iff.mpr fun _ hx ↦ convexHull_min (fun _ hy ↦
      Finset.le_sup' (fun z ↦ inner ℝ z u) hy) hc (hB ▸ hx))
    (Finset.sup'_le hV _ fun _ hy ↦
      B.inner_le_innerSupportFun u (by rw [← SetLike.mem_coe, hB]; exact subset_convexHull ℝ _ hy))
private lemma mem_segment_iff_exists_Icc_neg_one_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b x : E} : x ∈ segment ℝ a b ↔ ∃ t ∈ Icc (-1 : ℝ) 1, (1 / 2 : ℝ) • (a + b) + t •
      ((1 / 2 : ℝ) • (b - a)) = x := by
  rw [segment_eq_image]; exact ⟨fun ⟨θ, hθ, h⟩ ↦ ⟨2 * θ - 1, ⟨by linarith [hθ.1], by linarith
    [hθ.2]⟩, h ▸ by module⟩, fun ⟨t, ht, h⟩ ↦ ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith
      [ht.2]⟩, h ▸ by module⟩⟩
/-- Zonotope and polytope representation for interval perturbations (`lipschitz.tex:509`). -/
theorem unitCubeBody_add_sum_segment_eq {n m : ℕ} {B : Fin m → ConvexBody (EuclideanSpace ℝ
    (Fin n))} {a b : Fin m → EuclideanSpace ℝ (Fin n)} (hB : ∀ i : Fin m, (B i : Set
    (EuclideanSpace ℝ (Fin n))) = segment ℝ (a i) (b i)) :
    let Z : Convex.CenteredZonotope (Fin n) (Fin (n + m)) :=
      { center := ∑ i : Fin m, (1 / 2 : ℝ) • (a i + b i)
        gen := fun j k ↦ Fin.addCases (fun j' ↦ if j = j' then (1 : ℝ) else 0)
          (fun i ↦ ((1 / 2 : ℝ) • (b i - a i)) j) k }
    ((unitCubeBody n + ∑ i : Fin m, B i : ConvexBody _) : Set _) = Z.toSet ∧ ((unitCubeBody n +
      ∑ i : Fin m, B i : ConvexBody _) : Set _) = ({(Z.center - ∑ k, WithLp.toLp 2 (fun j ↦
      Z.gen j k))} : Set _) + Convex.zonotope Finset.univ (fun k ↦ (2 : ℝ) • WithLp.toLp 2 (fun j ↦
      Z.gen j k)) ∧ Convex.IsPolytope ((unitCubeBody n + ∑ i : Fin m, B i : ConvexBody _) :
      Set (EuclideanSpace ℝ (Fin n))) := by
  intro Z; have hZ : ((unitCubeBody n + ∑ i : Fin m, B i : ConvexBody _) : Set _) = Z.toSet := by
    have hZeval (β : Fin (n + m) → ℝ) : Z.center + WithLp.toLp 2 (Matrix.mulVec Z.gen β) =
        WithLp.toLp 2 (fun j ↦ β (Fin.castAdd m j)) + ∑ i : Fin m, ((1 / 2 : ℝ) • (a i + b i) +
          β (Fin.natAdd n i) • ((1 / 2 : ℝ) • (b i - a i))) := by
      ext j; simp only [PiLp.add_apply, Z, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_sum, Finset.sum_apply]; rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ (β _)]
      ring
    ext x; rw [ConvexBody.coe_add, Convex.CenteredZonotope.mem_toSet_iff]
    refine ⟨fun ⟨y, hy, w, hw, hywx⟩ ↦ ?_, fun ⟨β, hβ, hβx⟩ ↦ ?_⟩
    · obtain ⟨g, hg, rfl⟩ := (mem_finset_sum_coe_convexBody Finset.univ B).mp hw
      choose t ht htg using fun i ↦ mem_segment_iff_exists_Icc_neg_one_one.mp
        (by rw [← hB i]; exact hg i (Finset.mem_univ i))
      refine ⟨Fin.addCases (y ·) t, Convex.mem_unitBox_iff.mpr (Fin.addCases (fun j ↦ by
        simpa using mem_unitCubeBody.mp hy j) (fun i ↦ by simpa using abs_le.mpr (ht i))), by
        rw [hZeval]; dsimp only; simp_rw [Fin.addCases_left, Fin.addCases_right, htg]; exact hywx⟩
    · rw [Convex.mem_unitBox_iff] at hβ; let g : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
        (1 / 2 : ℝ) • (a i + b i) + β (Fin.natAdd n i) • ((1 / 2 : ℝ) • (b i - a i))
      refine ⟨WithLp.toLp 2 (fun j ↦ β (Fin.castAdd m j)), mem_unitCubeBody.mpr fun j ↦ hβ
        (Fin.castAdd m j), ∑ i : Fin m, g i, (mem_finset_sum_coe_convexBody Finset.univ B).mpr
          ⟨g, fun i _ ↦ by rw [← SetLike.mem_coe, hB i]; exact
            mem_segment_iff_exists_Icc_neg_one_one.mpr ⟨β (Fin.natAdd n i), abs_le.mp (hβ _),
              rfl⟩, rfl⟩, by dsimp only; rw [← hZeval β, hβx]⟩
  have hz := hZ.trans Z.toSet_eq_translate_zonotope; refine ⟨hZ, hz, ?_⟩
  rw [hz, Set.singleton_add]; simpa [add_comm] using (Convex.isPolytope_zonotope Finset.univ
    (fun k : Fin (n + m) ↦ (2 : ℝ) • WithLp.toLp 2 (fun j ↦ Z.gen j k))).translate
    (Z.center - ∑ k, WithLp.toLp 2 (fun j ↦ Z.gen j k))
/-- Symmetric segments `unitCubeBody n + ∑ i, originSegmentBody (v i)` form a zonotope/polytope. -/
theorem unitCubeBody_add_sum_originSegmentBody_eq_zonotope {n m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    let Z : Convex.CenteredZonotope (Fin n) (Fin (n + m)) :=
      { center := 0
        gen := fun j k ↦ Fin.addCases (fun j' ↦ if j = j' then (1 : ℝ) else 0) (fun i ↦ v i j) k }
    ((unitCubeBody n + ∑ i : Fin m, originSegmentBody (v i) : ConvexBody _) : Set _) = Z.toSet ∧
      ((unitCubeBody n + ∑ i : Fin m, originSegmentBody (v i) : ConvexBody _) : Set _) =
        ({(-∑ k, WithLp.toLp 2 (fun j ↦ Z.gen j k))} : Set _) +
          Convex.zonotope Finset.univ (fun k ↦ (2 : ℝ) • WithLp.toLp 2 (fun j ↦ Z.gen j k)) ∧
      Convex.IsPolytope ((unitCubeBody n + ∑ i : Fin m, originSegmentBody (v i) : ConvexBody _) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  have hmid : ∀ i j, 2⁻¹ * (v i).ofLp j + 2⁻¹ * (v i).ofLp j = (v i).ofLp j := fun _ _ ↦ by ring
  simpa [neg_add_cancel, sub_neg_eq_add, hmid] using unitCubeBody_add_sum_segment_eq
    (a := fun i ↦ -v i) (b := v) (fun i ↦ coe_originSegmentBody (v i))
/-- Coordinate projection `ℝ^{n+m} →L[ℝ] ℝ^n` onto the first `n` coordinates. -/
noncomputable def cubeLiftProj (n m : ℕ) : EuclideanSpace ℝ (Fin (n + m)) →L[ℝ]
    EuclideanSpace ℝ (Fin n) := LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ WithLp.toLp 2
      (fun j ↦ z (Fin.castAdd m j)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp] theorem cubeLiftProj_apply (n m : ℕ) (z : EuclideanSpace ℝ (Fin (n + m))) (j : Fin n) :
    cubeLiftProj n m z j = z (Fin.castAdd m j) := (rfl)
/-- Isometric inclusion `ℝ^n →L[ℝ] ℝ^{n+m}` into the first `n` coordinates. -/
noncomputable def cubeLiftIncl (n m : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin (n + m)) := LinearMap.toContinuousLinearMap ⟨⟨fun x ↦ WithLp.toLp 2
      (Fin.addCases (x ·) fun _ ↦ 0), fun _ _ ↦ PiLp.ext (Fin.addCases (fun _ ↦ by simp)
      (fun _ ↦ by simp))⟩, fun _ _ ↦ PiLp.ext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))⟩
@[simp] theorem cubeLiftIncl_apply_castAdd (n m : ℕ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    cubeLiftIncl n m x (Fin.castAdd m j) = x j := by simp [cubeLiftIncl]
@[simp] theorem cubeLiftIncl_apply_natAdd (n m : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    cubeLiftIncl n m x (Fin.natAdd n i) = 0 := by simp [cubeLiftIncl]
theorem cubeLiftProj_adjoint (n m : ℕ) : (cubeLiftProj n m).adjoint = cubeLiftIncl n m := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x z
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_add]
theorem isometry_cubeLiftIncl (n m : ℕ) : Isometry (cubeLiftIncl n m) :=
  Isometry.of_dist_eq fun x y ↦ by rw [dist_eq_norm, dist_eq_norm, ← map_sub,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]; simp
/-- Linear shear equivalence `A : ℝ^{n+m} ≃L[ℝ] ℝ^{n+m}` with `cubeLiftMap v = proj ∘ A`. -/
noncomputable def cubeLiftShear {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + m)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ WithLp.toLp 2 (Fin.addCases (fun j ↦ z (Fin.castAdd m j) +
        (∑ i, z (Fin.natAdd n i) • v i) j) (fun i ↦ z (Fin.natAdd n i)))
      invFun := fun w ↦ WithLp.toLp 2 (Fin.addCases (fun j ↦ w (Fin.castAdd m j) -
        (∑ i, w (Fin.natAdd n i) • v i) j) (fun i ↦ w (Fin.natAdd n i)))
      left_inv := fun _ ↦ PiLp.ext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
      right_inv := fun _ ↦ PiLp.ext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
      map_add' := fun _ _ ↦ PiLp.ext (Fin.addCases (fun _ ↦ by
        simp [add_smul, Finset.sum_add_distrib]; ring) (fun _ ↦ by simp))
      map_smul' := fun _ _ ↦ PiLp.ext (Fin.addCases (fun _ ↦ by
        simp [mul_smul, ← Finset.smul_sum, mul_add]) (fun _ ↦ by simp)) }
@[simp] theorem cubeLiftShear_apply_castAdd {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + m))) (j : Fin n) : cubeLiftShear v z (Fin.castAdd m j) =
      z (Fin.castAdd m j) + (∑ i : Fin m, z (Fin.natAdd n i) • v i) j := by simp [cubeLiftShear]
@[simp] theorem cubeLiftShear_apply_natAdd {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + m))) (i : Fin m) :
    cubeLiftShear v z (Fin.natAdd n i) = z (Fin.natAdd n i) := by simp [cubeLiftShear]
/-- Surjective linear projection `T : ℝ^{n+m} →L[ℝ] ℝ^n` (`e_j ↦ e_j`, `e_{n+i} ↦ v i`). -/
noncomputable def cubeLiftMap {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (cubeLiftProj n m).comp (cubeLiftShear v).toContinuousLinearMap
theorem cubeLiftMap_eq_proj_comp_shear {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    cubeLiftMap v = (cubeLiftProj n m).comp (cubeLiftShear v).toContinuousLinearMap := (rfl)
private lemma cubeLiftMap_apply {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) (z) (j : Fin n) :
    cubeLiftMap v z j = z (Fin.castAdd m j) + (∑ i : Fin m, z (Fin.natAdd n i) • v i) j := by
  simp [cubeLiftMap_eq_proj_comp_shear]
private lemma fin_castAdd_ne_natAdd {n m : ℕ} (a : Fin n) (b : Fin m) :
    Fin.castAdd m a ≠ Fin.natAdd n b := fun h ↦ absurd (by
  simpa only [Fin.val_castAdd, Fin.val_natAdd] using congrArg Fin.val h)
  (Nat.ne_of_lt (a.isLt.trans_le (Nat.le_add_right n b.val)))
@[simp] theorem cubeLiftMap_single_castAdd {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (j : Fin n) : cubeLiftMap v (EuclideanSpace.single (Fin.castAdd m j) (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
  ext j'; simp [cubeLiftMap_apply, (fin_castAdd_ne_natAdd j _).symm]
@[simp] theorem cubeLiftMap_single_natAdd {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin m) : cubeLiftMap v (EuclideanSpace.single (Fin.natAdd n i) (1 : ℝ)) = v i := by
  ext j'; simp [cubeLiftMap_apply, fin_castAdd_ne_natAdd]
theorem cubeLiftMap_comp_incl {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) : (cubeLiftMap
    v).comp (cubeLiftIncl n m) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x j; simp [cubeLiftMap_apply]
theorem surjective_cubeLiftMap {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    Function.Surjective (cubeLiftMap v) := fun x ↦ ⟨cubeLiftIncl n m x, by
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f ↦ f x) (cubeLiftMap_comp_incl v)⟩
theorem injective_cubeLiftMap_adjoint {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    Function.Injective (cubeLiftMap v).adjoint := fun _ _ hy ↦ by
  have h := congrArg (cubeLiftIncl n m).adjoint hy; rwa [← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, cubeLiftMap_comp_incl,
    ContinuousLinearMap.adjoint_id] at h
/-- `C_n + ∑ [-v_i, v_i]` is the linear projection `(unitCubeBody (n + m)).map (cubeLiftMap v)`. -/
theorem unitCubeBody_add_sum_originSegmentBody_eq_map_cubeLiftMap {n m : ℕ} (v : Fin m →
    EuclideanSpace ℝ (Fin n)) : unitCubeBody n + ∑ i : Fin m, originSegmentBody (v i) =
      (unitCubeBody (n + m)).map (cubeLiftMap v) := by
  apply ConvexBody.ext; rw [ConvexBody.coe_add, ConvexBody.coe_map]; ext x
  refine ⟨fun ⟨y, hy, w, hw, hywx⟩ ↦ ?_, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
  · obtain ⟨g, hg, rfl⟩ := (mem_finset_sum_coe_convexBody Finset.univ _).mp hw
    choose t ht htg using fun i ↦ mem_segment_iff_exists_Icc_neg_one_one.mp
      (mem_originSegmentBody.mp (hg i (Finset.mem_univ i)))
    refine ⟨WithLp.toLp 2 (Fin.addCases (y ·) t), mem_unitCubeBody.mpr (Fin.addCases (fun j ↦ by
      simpa using mem_unitCubeBody.mp hy j) (fun i ↦ by simpa using abs_le.mpr (ht i))), ?_⟩
    ext j; rw [← hywx, PiLp.add_apply, cubeLiftMap_apply, PiLp.toLp_apply, Fin.addCases_left]
    congr 1; simp only [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply, Fin.addCases_right, ← show t i • v i = g i
      by rw [← htg i]; module, PiLp.smul_apply, smul_eq_mul]
  · refine ⟨WithLp.toLp 2 (fun j ↦ z (Fin.castAdd m j)), mem_unitCubeBody.mpr fun j ↦
      mem_unitCubeBody.mp hz (Fin.castAdd m j), ∑ i : Fin m, z (Fin.natAdd n i) • v i,
      (mem_finset_sum_coe_convexBody Finset.univ _).mpr ⟨_, fun i _ ↦ mem_originSegmentBody.mpr
        (mem_segment_iff_exists_Icc_neg_one_one.mpr ⟨z (Fin.natAdd n i), abs_le.mp
          (mem_unitCubeBody.mp hz (Fin.natAdd n i)), by module⟩), rfl⟩,
      by rw [← hzx]; ext j; simp [cubeLiftMap_apply]⟩
/-- Polar duality and cross-polytope section interpretation (`lipschitz.tex:509–510`). -/
theorem sublevelBody_volumePsi_originSegmentBody_eq_crossPolytope_section {n m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    let B : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun i ↦ originSegmentBody (v i)
    let ϕ : Fin m → (Fin n → ℝ) → ℝ := fun i x ↦ sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 x)) ''
      (B i : Set _))
    let K := unitCubeBody n + ∑ i : Fin m, B i
    let T := cubeLiftMap v; let A := cubeLiftShear v; let ι := cubeLiftIncl n m
    let h0 : ∀ i, (0 : EuclideanSpace ℝ (Fin n)) ∈ B i := fun i ↦ zero_mem_originSegmentBody (v i)
    let Kpolar := polarBody K (zero_mem_interior_unitCubeBody_add h0)
    Convex.IsPolytope (K : Set (EuclideanSpace ℝ (Fin n))) ∧ K = (unitCubeBody (n + m)).map T ∧
      Function.Surjective T ∧ Function.Injective T.adjoint ∧ WithLp.toLp 2 '' sublevelBody
        (volumePsi ϕ) = (Kpolar : Set _) ∧ volume (sublevelBody (volumePsi ϕ)) < ⊤ ∧ volume.real
        (sublevelBody (volumePsi ϕ)) = volume.real (Kpolar : Set (EuclideanSpace ℝ (Fin n))) ∧
        WithLp.toLp 2 '' sublevelBody (volumePsi ϕ) = (T.adjoint) ⁻¹' (crossPolytopeBody (n + m) :
        Set _) ∧ WithLp.toLp 2 '' sublevelBody (volumePsi ϕ) = ι ⁻¹' ((crossPolytopeBody
          (n + m)).map A.symm.toContinuousLinearMap.adjoint : Set _) := by
  intro B ϕ K T A ι h0 Kpolar; obtain ⟨himg, hlt, hvol⟩ := sublevelBody_volumePsi_eq_polarBody h0
  have hK_map := unitCubeBody_add_sum_originSegmentBody_eq_map_cubeLiftMap v
  have himg_adj : WithLp.toLp 2 '' sublevelBody (volumePsi ϕ) = (T.adjoint) ⁻¹'
      (crossPolytopeBody (n + m) : Set _) := by
    rw [himg]; ext z; simp only [Set.mem_preimage, coe_crossPolytopeBody_eq_polarBody,
      SetLike.mem_coe, mem_polarBody]; dsimp only [K,
        B]; rw [hK_map]; simp only [ConvexBody.mem_map]
    exact ⟨fun hz u hu ↦ by simpa [ContinuousLinearMap.adjoint_inner_right] using hz _ ⟨u, hu, rfl⟩,
      fun hz _ ⟨u, hu, h⟩ ↦ by simpa [← h, ContinuousLinearMap.adjoint_inner_right] using hz u hu⟩
  have himg_sec : WithLp.toLp 2 '' sublevelBody (volumePsi ϕ) = ι ⁻¹' ((crossPolytopeBody
      (n + m)).map A.symm.toContinuousLinearMap.adjoint : Set _) := by
    rw [himg_adj]; ext z
    have hA (f g : EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] EuclideanSpace ℝ (Fin (n + m)))
        (hfg : g.comp f = .id _ _) (w) : f.adjoint (g.adjoint w) = w := by
      have h : f.adjoint.comp g.adjoint = .id _ _ := by
        rw [← ContinuousLinearMap.adjoint_comp, hfg, ContinuousLinearMap.adjoint_id]
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h w
    have hT_adj : T.adjoint = A.toContinuousLinearMap.adjoint.comp ι := by
      dsimp only [T]
      rw [cubeLiftMap_eq_proj_comp_shear, ContinuousLinearMap.adjoint_comp, cubeLiftProj_adjoint]
    simp only [Set.mem_preimage, SetLike.mem_coe, ConvexBody.mem_map, hT_adj,
      ContinuousLinearMap.comp_apply]
    exact ⟨fun hz ↦ ⟨A.toContinuousLinearMap.adjoint (ι z), hz,
        hA _ _ (ContinuousLinearMap.ext fun _ ↦ by simp) _⟩,
      fun ⟨w, hw, hweq⟩ ↦ by rwa [show A.toContinuousLinearMap.adjoint (ι z) = w from
        hweq ▸ hA _ _ (ContinuousLinearMap.ext fun _ ↦ by simp) w]⟩
  exact ⟨(unitCubeBody_add_sum_originSegmentBody_eq_zonotope v).2.2, hK_map,
    surjective_cubeLiftMap v, injective_cubeLiftMap_adjoint v, himg, hlt, hvol, himg_adj,
    himg_sec⟩

/-! ### Section 4.2: Non-convex `ℝ²` example -/

/-- Non-convex positively homogeneous function `Ψ(x) = |x₀| + |x₁| - ε |x₀ - x₁|` on
`Fin 2 → ℝ`. -/
def nonconvexPsi (ε : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  |x 0| + |x 1| - ε * |x 0 - x 1|

theorem nonconvexPsi_def (ε : ℝ) (x : Fin 2 → ℝ) :
    nonconvexPsi ε x = |x 0| + |x 1| - ε * |x 0 - x 1| := (rfl)

private lemma one_sub_mul_le_nonconvexPsi {ε : ℝ} (hε0 : 0 < ε) (x : Fin 2 → ℝ) :
    (1 - ε) * (|x 0| + |x 1|) ≤ nonconvexPsi ε x := by
  have htri : |x 0 - x 1| ≤ |x 0| + |x 1| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le (x 0) (-x 1)
  rw [nonconvexPsi_def]; linarith [mul_le_mul_of_nonneg_left htri hε0.le]

/-- For `0 < ε < 1`, `nonconvexPsi ε` satisfies all hypotheses of the sublevel-body volume
identity on `Fin 2 → ℝ` and has volume `(1 / 2) ∫ x, exp (-nonconvexPsi ε x) ∂volume`. -/
theorem nonconvexPsi_satisfies_lemma_4_1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Continuous (nonconvexPsi ε) ∧
      (∀ x : Fin 2 → ℝ, 0 ≤ nonconvexPsi ε x) ∧
      (∀ (α : ℝ) (x : Fin 2 → ℝ), 0 ≤ α → nonconvexPsi ε (α • x) = α * nonconvexPsi ε x) ∧
      (∀ x : Fin 2 → ℝ, nonconvexPsi ε x = 0 → x = 0) ∧
      volume.real (sublevelBody (nonconvexPsi ε)) =
        (1 / 2 : ℝ) * ∫ x : Fin 2 → ℝ, Real.exp (-nonconvexPsi ε x) ∂volume := by
  have hcont : Continuous (nonconvexPsi ε) := by
    rw [show nonconvexPsi ε = fun x ↦ |x 0| + |x 1| - ε * |x 0 - x 1| from
      funext (nonconvexPsi_def ε)]; fun_prop
  have hnonneg (x : Fin 2 → ℝ) : 0 ≤ nonconvexPsi ε x := (mul_nonneg (by linarith)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (one_sub_mul_le_nonconvexPsi hε0 x)
  have hhom (α : ℝ) (x : Fin 2 →
    ℝ) (hα : 0 ≤ α) : nonconvexPsi ε (α • x) = α * nonconvexPsi ε x := by
    simp only [nonconvexPsi_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hα]
    ring
  have hzero (x : Fin 2 → ℝ) (hx : nonconvexPsi ε x = 0) : x = 0 := by
    have hlow := one_sub_mul_le_nonconvexPsi hε0 x; rw [hx] at hlow
    have h1ε : 0 < 1 - ε := by linarith
    have h0 := mul_nonneg h1ε.le (abs_nonneg (x 0))
    have h1 := mul_nonneg h1ε.le (abs_nonneg (x 1))
    have hx0 : x 0 = 0 := abs_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left h1ε.ne')
    have hx1 : x 1 = 0 := abs_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left h1ε.ne')
    ext j; fin_cases j <;> assumption
  exact ⟨hcont, hnonneg, hhom, hzero,
    by simpa using volume_real_sublevelBody_eq hcont hnonneg hhom hzero⟩

/-- For `0 < ε`, `![1 + ε, 0]` and `![0, 1 + ε]` lie in `sublevelBody (nonconvexPsi ε)`
while their midpoint `(1 / 2 : ℝ) • (![1 + ε, 0] + ![0, 1 + ε])` does not, so
`sublevelBody (nonconvexPsi ε)` is not convex. -/
theorem not_convex_sublevelBody_nonconvexPsi {ε : ℝ} (hε0 : 0 < ε) :
    ![1 + ε, 0] ∈ sublevelBody (nonconvexPsi ε) ∧
      ![0, 1 + ε] ∈ sublevelBody (nonconvexPsi ε) ∧
      (1 / 2 : ℝ) • (![1 + ε, 0] + ![0, 1 + ε]) ∉ sublevelBody (nonconvexPsi ε) ∧
      ¬ Convex ℝ (sublevelBody (nonconvexPsi ε)) := by
  have hp1 : ![1 + ε, 0] ∈ sublevelBody (nonconvexPsi ε) := by
    rw [mem_sublevelBody_iff, nonconvexPsi_def]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, abs_zero, add_zero, abs_of_pos (by linarith : 0 < 1 + ε)]
    nlinarith [sq_nonneg ε]
  have hp2 : ![0, 1 + ε] ∈ sublevelBody (nonconvexPsi ε) := by
    rw [mem_sublevelBody_iff, nonconvexPsi_def]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_sub, abs_zero, zero_add, abs_neg,
      abs_of_pos (by linarith : 0 < 1 + ε)]; nlinarith [sq_nonneg ε]
  have hmid : (1 / 2 : ℝ) • (![1 + ε, 0] + ![0, 1 + ε]) ∉ sublevelBody (nonconvexPsi ε) := by
    rw [mem_sublevelBody_iff, nonconvexPsi_def]
    have h0 : ((1 / 2 : ℝ) • (![1 + ε, 0] + ![0, 1 + ε])) 0 = (1 + ε) / 2 := by
      simp only [Pi.smul_apply, Pi.add_apply, Matrix.cons_val_zero, smul_eq_mul]; ring
    have h1 : ((1 / 2 : ℝ) • (![1 + ε, 0] + ![0, 1 + ε])) 1 = (1 + ε) / 2 := by
      change (1 / 2 : ℝ) * ((![1 + ε, 0] : Fin 2 → ℝ) 1 + (![0, 1 + ε] : Fin 2 → ℝ) 1) = _
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [h0, h1, sub_self, abs_zero, mul_zero, sub_zero, abs_of_pos (by positivity)]; linarith
  refine ⟨hp1, hp2, hmid, fun hconv ↦ hmid ?_⟩
  have hcomb := hconv hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rwa [← smul_add] at hcomb

/-- Relative Taylor approximation of the non-convex `ℝ²` example `nonconvexPsi ε`
(`lipschitz.tex:512–516`): for `1 < ρ`, `0 < ε`, `0 < δ`, and `ε ≤ 1 / (72 * ρ)`,
`nonconvexPsi ε` equals `volumePsi ![fun x ↦ -ε * |x 0 - x 1|]`,
`sublevelBody (nonconvexPsi ε)` is non-convex with volume
`(1 / 2) ∫ exp (-nonconvexPsi ε x)`, and `relative_approx_volume_sublevelBody` applies with
`r = 9` and `L = ![ε]`. -/
theorem relative_approx_nonconvexPsi {ρ ε δ : ℝ} (hρ : 1 < ρ) (hε : 0 < ε) (hδ : 0 < δ)
    (hε_le : ε ≤ 1 / (72 * ρ)) :
    let ϕ : Fin 1 → (Fin 2 → ℝ) → ℝ := ![fun x ↦ -ε * |x 0 - x 1|]
    nonconvexPsi ε = volumePsi ϕ ∧
      ¬ Convex ℝ (sublevelBody (nonconvexPsi ε)) ∧
      volume.real (sublevelBody (nonconvexPsi ε)) =
        (1 / 2 : ℝ) * ∫ x : Fin 2 → ℝ, Real.exp (-nonconvexPsi ε x) ∂volume ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
        Set.EqOn (Complex.exp ∘ f)
          (fun z ↦ expectationParam (stdExponentialPi 2) (fun i x ↦ -(ϕ i x : ℂ)) z)
          (Metric.ball 0 ρ) ∧
        (∀ j : ℕ,
          let mom : ℕ → ℂ := fun l ↦
            (-1 : ℂ) ^ l * (((2 : ℝ) ^ 2)⁻¹ : ℂ) *
              ∑ idx : Fin l → Fin 1,
                ((∫ x : Fin 2 → ℝ,
                  (∏ s : Fin l, ϕ (idx s) x) * Real.exp (-l1Norm x) ∂volume : ℝ) : ℂ)
          iteratedDeriv (j + 1) f 0 =
            mom (j + 1) -
              ∑ l ∈ Finset.Ico 1 (j + 1),
                (Nat.choose j l : ℂ) * iteratedDeriv (j + 1 - l) f 0 * mom l) ∧
        ∃ k : ℕ,
          k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log ((2 : ℝ) ^ max 2 1)) /
            ((ρ - 1) ^ 2 * δ)) / Real.log ((ρ + 1) / 2)) ∧
          RelApprox δ
            (((2 : ℝ) ^ 2 / (Nat.factorial 2 : ℝ) : ℂ) *
              Complex.exp (Complex.taylorSum k f 0 1))
            (volume.real (sublevelBody (nonconvexPsi ε)) : ℂ) := by
  intro ϕ
  have hε_lt1 : ε < 1 :=
    hε_le.trans_lt ((div_lt_one (by positivity : (0 : ℝ) < 72 * ρ)).mpr (by linarith))
  have hpsi_eq : nonconvexPsi ε = volumePsi ϕ := by
    ext x; rw [nonconvexPsi_def, volumePsi_def, l1Norm_def, Fin.sum_univ_two, Fin.sum_univ_one]
    have h0 : ϕ 0 x = -ε * |x 0 - x 1| := rfl
    rw [h0]; ring
  let L : Fin 1 → ℝ := ![ε]
  have hL0 : ∀ i : Fin 1, 0 ≤ L i := fun i ↦ by fin_cases i; exact hε.le
  have hlip : ∀ i : Fin 1, IsL1Lipschitz (L i) (fun x ↦ (ϕ i x : ℂ)) := fun i x y ↦ by
    fin_cases i; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, l1Norm_def,
      Fin.sum_univ_two]; change |(-ε * |x 0 - x 1|) - (-ε * |y 0 - y 1|)| ≤ ε * (|x 0 - y 0| +
        |x 1 - y 1|)
    calc |(-ε * |x 0 - x 1|) - (-ε * |y 0 - y 1|)| = ε * |(|y 0 - y 1| - |x 0 - x 1|)| := by
          rw [show (-ε * |x 0 - x 1|) - (-ε * |y 0 - y 1|) = ε * (|y 0 - y 1| - |x 0 - x 1|)
            by ring, abs_mul, abs_of_pos hε]
      _ ≤ ε * |(x 0 - y 0) - (x 1 - y 1)| := mul_le_mul_of_nonneg_left
          ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [show (y 0 - y 1) - (x 0 - x 1) =
            -((x 0 - y 0) - (x 1 - y 1)) by ring, abs_neg])) hε.le
      _ ≤ ε * (|x 0 - y 0| + |x 1 - y 1|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hε.le
  have hsum (j : Fin 2) : (∑ i ∈ Finset.univ.filter fun i : Fin 1 ↦ j ∈ coordSupport (ϕ i),
      L i) ≤ 1 / (24 * ρ * √(9 : ℝ)) := by
    rw [show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ ↦ hL0 i).trans (by simpa [L, show 1 / (72 * ρ) = 1 / (24 * ρ * 3) by ring] using
        hε_le)
  have hhom (i : Fin 1) (α : ℝ) (x : Fin 2 → ℝ) (hα : 0 ≤ α) : ϕ i (α • x) = α * ϕ i x := by
    fin_cases i; change -ε * |α * x 0 - α * x 1| = α * (-ε * |x 0 - x 1|)
    rw [← mul_sub, abs_mul, abs_of_nonneg hα]; ring
  obtain ⟨f, hf_diff, hf0, hf_eq, hf_deriv, k, hk_le, hrel⟩ := relative_approx_volume_sublevelBody
    hρ (by norm_num : (9 : ℝ) ≤ 9) hδ hL0 hlip (fun i ↦ Nat.cast_le.mpr ((Finset.card_le_univ
      _).trans (by decide))) hsum hhom
  rw [← hpsi_eq] at hrel; exact ⟨hpsi_eq, (not_convex_sublevelBody_nonconvexPsi hε).2.2.2,
    (nonconvexPsi_satisfies_lemma_4_1 hε hε_lt1).2.2.2.2,
    ⟨f, hf_diff, hf0, hf_eq, hf_deriv, k, hk_le, hrel⟩⟩

/-! ### Joint intended-domain non-vacuity witness -/

private def witnessSliceBody (k₀ : Fin 10) : ConvexBody (EuclideanSpace ℝ (Fin 10)) where
  carrier := {y : EuclideanSpace ℝ (Fin 10) | (∀ j, y j ∈ Icc (-(1 / 300 : ℝ)) (1 / 300)) ∧
    y k₀ = 0}
  convex' := fun _ h₁ _ h₂ _ _ ha hb hab ↦ ⟨fun j ↦ by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using convex_Icc (-(1 / 300 : ℝ))
      (1 / 300) (h₁.1 j) (h₂.1 j) ha hb hab, by simp [PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, h₁.2, h₂.2]⟩
  isCompact' := (unitCubeBody 10).isCompact.of_isClosed_subset ((show {y : EuclideanSpace ℝ
      (Fin 10) | (∀ j, y j ∈ Icc (-(1 / 300 : ℝ)) (1 / 300)) ∧ y k₀ = 0} = (⋂ j,
        (fun y : EuclideanSpace ℝ (Fin 10) ↦ y j) ⁻¹' Icc (-(1 / 300 : ℝ)) (1 / 300)) ∩
        {y | y k₀ = 0} by ext; simp) ▸ (isClosed_iInter fun j ↦ isClosed_Icc.preimage
          (PiLp.continuous_apply (p := 2) (β := fun _ ↦ ℝ) j)).inter (isClosed_eq
            (PiLp.continuous_apply (p := 2) (β := fun _ ↦ ℝ) k₀) continuous_const)) fun _ hy ↦
      mem_unitCubeBody.mpr fun j ↦ abs_le.mpr ⟨by linarith [(hy.1 j).1], by linarith [(hy.1 j).2]⟩
  nonempty' := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
private lemma witnessSliceBody_props_aux (k₀ k₁ : Fin 10) (hk : k₁ ≠ k₀) :
    let Bk := witnessSliceBody k₀
    (0 : EuclideanSpace ℝ (Fin 10)) ∈ Bk ∧ (∀ y ∈ Bk, -y ∈ Bk) ∧ (Bk : Set _) ⊆ (1 / 300 : ℝ) •
      (unitCubeBody 10 : Set (EuclideanSpace ℝ (Fin 10))) ∧ (∃ y₁ y₂, y₁ ∈ Bk ∧ y₂ ∈ Bk ∧
      y₁ ≠ y₂) ∧ (∃ S : Finset (Fin 10), S.card ≤ 9 ∧ ∀ y ∈ Bk, ∀ j, j ∉ S → y j = 0) ∧
      (∃ x y : Fin 10 → ℝ,
        Bk.innerSupportFun (WithLp.toLp 2 x) ≠ Bk.innerSupportFun (WithLp.toLp 2 y)) := by
  intro Bk; have h0 : (0 : _) ∈ Bk := ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
  let e : Fin 10 → ℝ := Pi.single k₁ (1 / 300 : ℝ); let eE := WithLp.toLp 2 e
  have he : eE ∈ Bk := ⟨fun j ↦ by by_cases hj : j = k₁ <;> simp [eE, e, hj], by simp [eE, e, hk]⟩
  refine ⟨h0, fun y hy ↦ ⟨fun j ↦ by simp only [PiLp.neg_apply]; exact ⟨by linarith [(hy.1 j).2],
      by linarith [(hy.1 j).1]⟩, by simp [hy.2]⟩, fun y hy ↦ ⟨(300 : ℝ) • y, mem_unitCubeBody.mpr
        fun j ↦ abs_le.mpr (by have hj := hy.1 j; simp only [PiLp.smul_apply, smul_eq_mul]; exact
          ⟨by linarith [hj.1], by linarith [hj.2]⟩), by dsimp only; rw [smul_smul]; norm_num⟩,
    ⟨eE, 0, he, h0, fun h ↦ by have h1 := congrFun (congrArg WithLp.ofLp h) k₁; simp [eE, e] at h1⟩,
    ⟨Finset.univ.erase k₀, by rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin],
      fun y hy j hj ↦ by rw [show j = k₀ by by_contra h; exact hj (Finset.mem_erase.mpr
        ⟨h, Finset.mem_univ j⟩), hy.2]⟩, ⟨e, 0, ?_⟩⟩
  have hdot : inner ℝ eE (WithLp.toLp 2 e) = (1 / 300 : ℝ) ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single_of_mem k₁ (Finset.mem_univ _)] <;>
      [simp [eE, e, sq]; exact fun _ _ hj ↦ by simp [eE, e, hj]]
  have hzero : Bk.innerSupportFun (WithLp.toLp 2 (0 : Fin 10 → ℝ)) = 0 := by
    rw [WithLp.toLp_zero, ConvexBody.innerSupportFun_zero]
  rw [hzero]
  exact ne_of_gt (lt_of_lt_of_le (by positivity)
    (hdot ▸ Bk.inner_le_innerSupportFun (WithLp.toLp 2 e) he))

/-- Joint intended-domain witness for all §4.2 volume and polar-duality theorems. -/
theorem witness_volume_sublevelBody : ∃ B : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 10)),
    let ϕ : Fin 2 → (Fin 10 → ℝ) → ℝ := fun i x ↦ sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 x)) ''
      (B i : Set _))
    let K := unitCubeBody 10 + ∑ i : Fin 2, B i
    let P : Set (EuclideanSpace ℝ (Fin 10)) := (ContinuousLinearMap.toLinearMap₁₂ (innerSL ℝ :
      EuclideanSpace ℝ (Fin 10) →L[ℝ] EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)).polar (K : Set _)
    (B 0 : Set _) = {y : EuclideanSpace ℝ (Fin 10) | (∀ j, y j ∈ Icc (-(1 / 300 : ℝ)) (1 / 300)) ∧
      y 9 = 0} ∧ (B 1 : Set _) = {y : EuclideanSpace ℝ (Fin 10) | (∀ j, y j ∈ Icc (-(1 / 300 : ℝ))
      (1 / 300)) ∧ y 0 = 0} ∧ (1 : ℝ) < 2 ∧ (9 : ℝ) ≤ 9 ∧ (0 : ℝ) ≤ 1 / 300 ∧ (∀ i, (0 : _) ∈
      B i) ∧ (∀ i, ∀ y ∈ B i, -y ∈ B i) ∧ (∀ i, (B i : Set _) ⊆ (1 / 300 : ℝ) • (unitCubeBody 10 :
      Set (EuclideanSpace ℝ (Fin 10)))) ∧ (∀ i, ∃ y₁ y₂, y₁ ∈ B i ∧ y₂ ∈ B i ∧ y₁ ≠ y₂) ∧ (∀ i,
      ∃ x y, ϕ i x ≠ ϕ i y) ∧ (∀ i, IsL1Lipschitz (1 / 300 : ℝ) (fun x ↦ (ϕ i x : ℂ))) ∧ (∀ i,
      ((coordSupport (ϕ i)).card : ℝ) ≤ 9) ∧ (∀ j : Fin 10, (∑ _i ∈ Finset.univ.filter fun i ↦
      j ∈ coordSupport (ϕ i), (1 / 300 : ℝ)) ≤ 1 / (24 * 2 * √9)) ∧ (∀ i (α : ℝ) x, 0 ≤ α →
      ϕ i (α • x) = α * ϕ i x) ∧ (volume.real (sublevelBody (volumePsi ϕ)) = (Nat.factorial 10 :
      ℝ)⁻¹ * ∫ x : Fin 10 → ℝ, Real.exp (-volumePsi ϕ x) ∂volume ∧ volume.real (sublevelBody
      (volumePsi ϕ)) = ((2 : ℝ) ^ 10 / (Nat.factorial 10 : ℝ)) * ∫ x : Fin 10 → ℝ, Real.exp (-∑ i,
      ϕ i x) ∂stdExponentialPi 10) ∧ (∃ hK : (0 : EuclideanSpace ℝ (Fin 10)) ∈ interior
      (K : Set _), WithLp.toLp 2 '' sublevelBody (volumePsi ϕ) = (polarBody K hK : Set _) ∧
      volume (sublevelBody (volumePsi ϕ)) < ⊤ ∧ volume.real (sublevelBody (volumePsi ϕ)) =
      volume.real (polarBody K hK : Set (EuclideanSpace ℝ (Fin 10))) ∧ (polarBody K hK : Set _) =
      P) ∧ WithLp.toLp 2 '' sublevelBody (volumePsi ϕ) = P ∧ volume.real (sublevelBody
      (volumePsi ϕ)) = volume.real P ∧ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 2) ∧
      f 0 = 0 ∧ Set.EqOn (Complex.exp ∘ f) (fun z ↦ expectationParam (stdExponentialPi 10)
      (fun i x ↦ -(ϕ i x : ℂ)) z) (Metric.ball 0 2) ∧ ∃ k, k ≤ Nat.ceil (Real.log ((4 * ((2 : ℝ)
      + 1) * Real.log ((2 : ℝ) ^ max 10 1)) / (((2 : ℝ) - 1) ^ 2 * (1 / 10 : ℝ))) / Real.log
      (((2 : ℝ) + 1) / 2)) ∧ RelApprox (1 / 10 : ℝ) (((2 : ℝ) ^ 10 / (Nat.factorial 10 : ℝ) : ℂ) *
      Complex.exp (Complex.taylorSum k f 0 1)) (volume.real (sublevelBody (volumePsi ϕ)) : ℂ) := by
  let B : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 10)) :=
    ![witnessSliceBody 9, witnessSliceBody 0]
  refine ⟨B, rfl, rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  let ϕ : Fin 2 → (Fin 10 → ℝ) → ℝ := fun i x ↦ sSup ((fun y ↦ inner ℝ y (WithLp.toLp 2 x)) ''
    (B i : Set _))
  obtain ⟨h00, hs0, hsub0, hns0, ⟨S0, hS0c, hS0s⟩, hnc0⟩ :=
    witnessSliceBody_props_aux 9 0 (by decide)
  obtain ⟨h01, hs1, hsub1, hns1, ⟨S1, hS1c, hS1s⟩, hnc1⟩ :=
    witnessSliceBody_props_aux 0 1 (by decide)
  have h0m : ∀ i, (0 : _) ∈ B i := Fin.forall_fin_two.mpr ⟨h00, h01⟩
  have hsm : ∀ i, ∀ y ∈ B i, -y ∈ B i := Fin.forall_fin_two.mpr ⟨hs0, hs1⟩
  have hsub : ∀ i, (B i : Set _) ⊆ (1 / 300 : ℝ) • (unitCubeBody 10 : Set
      (EuclideanSpace ℝ (Fin 10))) := Fin.forall_fin_two.mpr ⟨hsub0, hsub1⟩
  have hlip i := isL1Lipschitz_sSup_inner_of_subset_smul_unitCubeBody (by norm_num) (hsub i)
  have hsupp i : ((coordSupport (ϕ i)).card : ℝ) ≤ 9 := Nat.cast_le.mpr (by fin_cases i <;>
    [exact (Finset.card_le_card (coordSupport_sSup_inner_subset _ S0 hS0s)).trans hS0c;
     exact (Finset.card_le_card (coordSupport_sSup_inner_subset _ S1 hS1s)).trans hS1c])
  have hsum j : (∑ _i ∈ Finset.univ.filter fun i ↦ j ∈ coordSupport (ϕ i), (1 / 300 : ℝ)) ≤
      1 / (24 * 2 * √9) := by
    rw [show √9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by norm_num).trans (by norm_num)
  have hhom i α x (hα : 0 ≤ α) : ϕ i (α • x) = α * ϕ i x := by
    dsimp only [ϕ]
    rw [← ConvexBody.innerSupportFun_def, ← ConvexBody.innerSupportFun_def, WithLp.toLp_smul]
    exact (B i).innerSupportFun_smul_of_nonneg _ hα
  obtain ⟨hpi, hpl, hpv⟩ := sublevelBody_volumePsi_eq_polarBody h0m
  obtain ⟨hKP, hPi, _, hPv⟩ := sublevelBody_volumePsi_eq_linearMap_polar_of_symm hsm
  obtain ⟨f, hf1, hf2, hf3, _, k, hk, hrel⟩ := relative_approx_volume_sublevelBody
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (9 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) < 1 / 10)
    (fun _ ↦ by norm_num) hlip hsupp hsum hhom
  exact ⟨h0m, hsm, hsub, Fin.forall_fin_two.mpr ⟨hns0, hns1⟩, fun i ↦ by
      fin_cases i
      · simpa [B, ϕ, ← ConvexBody.innerSupportFun_def] using hnc0
      · simpa [B, ϕ, ← ConvexBody.innerSupportFun_def] using hnc1,
    hlip, hsupp, hsum, hhom,
    volume_real_sublevelBody_volumePsi_eq (by norm_num : (1 : ℝ) < 2) (by norm_num : (9 : ℝ) ≤ 9)
      (fun _ ↦ by norm_num) hlip hsum hhom, ⟨zero_mem_interior_unitCubeBody_add h0m, hpi, hpl,
      hpv, hKP⟩, hPi, hPv, ⟨f, hf1, hf2, hf3, k, hk, hrel⟩⟩

end Papers.arxiv_2606_23556
