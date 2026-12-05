module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.DimensionComparison

import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Ambient and Linear Subspace Parabolic Hausdorff Dimensions

Exact parabolic Hausdorff dimensions of ambient parabolic space $\mathbb{P}^n$ ($\dim \mathbb{P}^n
= n + 2$), horizontal subspaces ($\dim V = m$), and non-horizontal $m$-planes ($\dim V = m + 1$),
together with the local parabolic bi-Lipschitz coordinate reduction of non-horizontal $m$-planes
to $\mathbb{P}^{m - 1}$ and the resulting subspace dimension comparison inequalities (including
$\dim B = 2 \dim_E B$ on non-horizontal lines) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_27191.parabolicDim_univ`: $\dim \mathbb{P}^n = n + 2$.
- `Papers.arxiv_2606_27191.parabolicDim_eq_dimH_of_isHorizontalSubspace`,
  `Papers.arxiv_2606_27191.parabolicDim_submodule_of_isHorizontalSubspace`,
  `Papers.arxiv_2606_27191.parabolicDim_range_of_isHorizontalSubspace`: $\dim B = \dim_E B$ on
  horizontal subspaces and $\dim V = m$ for $V \in G(H_n, m)$.
- `Papers.arxiv_2606_27191.one_le_finrank_of_not_isHorizontalSubspace`,
  `Papers.arxiv_2606_27191.finrank_inf_horizontalPlane_of_not_isHorizontalSubspace`,
  `Papers.arxiv_2606_27191.nonHorizontalCoordEquiv`: linear and orthogonal splitting of
  non-horizontal $m$-planes onto $\mathbb{P}^{m - 1}$.
- `Papers.arxiv_2606_27191.two_mul_dimH_le_parabolicDim_add_of_not_isHorizontalSubspace`,
  `Papers.arxiv_2606_27191.two_mul_dimH_sub_le_parabolicDim_of_not_isHorizontalSubspace`,
  `Papers.arxiv_2606_27191.parabolicDim_submodule_of_not_isHorizontalSubspace`,
  `Papers.arxiv_2606_27191.two_mul_dimH_sub_le_parabolicDim_of_mem_projectionGrassmannian`,
  `Papers.arxiv_2606_27191.parabolicDim_eq_two_mul_dimH_of_finrank_eq_one`,
  `Papers.arxiv_2606_27191.parabolicDim_eq_two_mul_dimH_of_nonHorizontal_line`,
  `Papers.arxiv_2606_27191.parabolicDim_range_of_not_isHorizontalSubspace`: dimension
  comparisons on non-horizontal $m$-planes, exact doubling $\dim B = 2 \dim_E B$ on
  non-horizontal lines, and $\dim V = m + 1$ for $V \in G(n + 1, m) \setminus G(H_n, m)$.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`):
  - Section 1 (`lines 158–159`) & Section 2 (`lines 227, 262`): $\dim \mathbb{P}^n = n + 2$ and
    $\dim V \in \{m, m + 1\}$.
  - Section 3 (`\label{dimcomp}`, `line 366`): Euclidean and local parabolic bi-Lipschitz
    identification of non-horizontal $m$-planes with vertical planes $(V \cap H_n) \times
    \mathbb{R} \cong \mathbb{P}^{m - 1}$ and dimension bounds with $n$ replaced by $m - 1$.
  - Section 5 (`line 434`): $\dim B = 2 \dim_E B$ on non-horizontal lines.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

private lemma le_of_sq_le_sq_sub {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)

/-! ### 1. Parabolic Dimension of Ambient Space and Horizontal Subspaces -/

section AmbientAndHorizontal

/-- The parabolic Hausdorff dimension of $\mathbb{P}^n$ is $n + 2$. -/
theorem parabolicDim_univ (n : ℕ) :
    parabolicDim (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = n + 2 := by
  refine le_antisymm ?_ ?_
  · calc parabolicDim (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1))))
        ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) + 1 :=
          parabolicDim_le_dimH_add_one Set.univ
      _ = (n + 1 : ℝ≥0∞) + 1 := by
          rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
      _ = n + 2 := by ring
  · let unitBox : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := WithLp.ofLp ⁻¹' unitBox
    let μ : Measure (ParabolicSpace n) := (volume.restrict K).map (toParabolic n)
    have hvol_ofLp : MeasurePreserving (WithLp.ofLp (p := 2) (V := Fin (n + 1) → ℝ)) :=
      PiLp.volume_preserving_ofLp (Fin (n + 1))
    have hμ_univ : μ Set.univ ≠ 0 := by
      have hub_meas : MeasurableSet unitBox := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      rw [Measure.map_apply (toParabolic n).continuous.measurable MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ,
        hvol_ofLp.measure_preimage hub_meas.nullMeasurableSet, MeasureTheory.volume_pi_pi]
      simp [Real.volume_Icc]
    have hFrost : IsFrostmanMeasure μ ((n : ℝ) + 2) ((2 : ℝ≥0∞) ^ (n + 1)) 1 := by
      refine isFrostmanMeasure_of_closedBall_le (r₀ := 1) zero_lt_one
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) fun x r _ ↦ ?_
      rw [Measure.map_apply (toParabolic n).continuous.measurable
        isClosed_closedBall.measurableSet]
      let a : Fin (n + 1) → ℝ := fun i ↦
        x.toEuclid.ofLp i - if i = Fin.last n then (r : ℝ) ^ 2 else (r : ℝ)
      let b : Fin (n + 1) → ℝ := fun i ↦
        x.toEuclid.ofLp i + if i = Fin.last n then (r : ℝ) ^ 2 else (r : ℝ)
      let box : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)
      have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      have hpre : (toParabolic n) ⁻¹' Metric.closedBall x r ⊆ WithLp.ofLp ⁻¹' box := by
        intro q hq i _
        rw [mem_preimage, Metric.mem_closedBall, dist_parabolicSpace_def,
          toEuclid_toParabolic] at hq
        dsimp only [a, b]
        refine Fin.lastCases ?_ (fun ℓ ↦ ?_) i
        · simp only [↓reduceIte, Set.mem_Icc]
          have ht := (abs_timePart_le_parabolicNorm_sq (q - x.toEuclid)).trans
            (pow_le_pow_left₀ (parabolicNorm_nonneg _) hq 2)
          have hteq : timePart (q - x.toEuclid) =
              q.ofLp (Fin.last n) - x.toEuclid.ofLp (Fin.last n) := by
            rw [map_sub, timePart_apply, timePart_apply]
          rw [hteq] at ht
          exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
        · simp only [(Fin.castSucc_lt_last ℓ).ne, ↓reduceIte, Set.mem_Icc]
          have hs : |q.ofLp (Fin.castSucc ℓ) - x.toEuclid.ofLp (Fin.castSucc ℓ)| ≤ (r : ℝ) := by
            calc |q.ofLp (Fin.castSucc ℓ) - x.toEuclid.ofLp (Fin.castSucc ℓ)|
                = ‖(spatialPart (q - x.toEuclid)).ofLp ℓ‖ := by
                  rw [Real.norm_eq_abs, spatialPart_apply]; simp
              _ ≤ ‖spatialPart (q - x.toEuclid)‖ := PiLp.norm_apply_le _ ℓ
              _ ≤ parabolicNorm (q - x.toEuclid) := norm_spatialPart_le_parabolicNorm _
              _ ≤ r := hq
          exact ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
      calc (volume.restrict K) ((toParabolic n) ⁻¹' Metric.closedBall x r)
          ≤ volume (WithLp.ofLp ⁻¹' box) :=
            (Measure.restrict_apply_le _ _).trans (measure_mono hpre)
        _ = volume box := hvol_ofLp.measure_preimage hbox_meas.nullMeasurableSet
        _ = (2 : ℝ≥0∞) ^ (n + 1) * (r : ℝ≥0∞) ^ ((n : ℝ) + 2) := by
            rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_castSucc]
            have hcast : ∀ ℓ : Fin n, volume (Set.Icc (a (Fin.castSucc ℓ)) (b (Fin.castSucc ℓ))) =
                2 * (r : ℝ≥0∞) := fun ℓ ↦ by
              rw [Real.volume_Icc]
              dsimp only [a, b]
              simp only [(Fin.castSucc_lt_last ℓ).ne, ↓reduceIte]
              rw [show x.toEuclid.ofLp (Fin.castSucc ℓ) + (r : ℝ) -
                (x.toEuclid.ofLp (Fin.castSucc ℓ) - (r : ℝ)) = 2 * (r : ℝ) by ring,
                ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
            have hlast : volume (Set.Icc (a (Fin.last n)) (b (Fin.last n))) =
                2 * (r : ℝ≥0∞) ^ 2 := by
              rw [Real.volume_Icc]
              dsimp only [a, b]
              simp only [↓reduceIte]
              rw [show x.toEuclid.ofLp (Fin.last n) + (r : ℝ) ^ 2 -
                (x.toEuclid.ofLp (Fin.last n) - (r : ℝ) ^ 2) = 2 * (r : ℝ) ^ 2 by ring,
                ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
                ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
            simp_rw [hcast, hlast, Finset.prod_const, Finset.card_fin, mul_pow]
            rcases eq_or_ne r 0 with rfl | hr0
            · simp [show (0 : ℝ) < (n : ℝ) + 2 by positivity, ENNReal.zero_rpow_of_pos]
            · have hr_pos : (0 : ℝ≥0∞) < r := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
              rw [ENNReal.rpow_add _ _ hr_pos.ne' ENNReal.coe_ne_top, ENNReal.rpow_natCast,
                ENNReal.rpow_ofNat]
              ring
    have hdim := hFrost.ofReal_le_dimH hμ_univ
    rw [parabolicDim_def, image_univ, (toParabolic n).surjective.range_eq]
    simpa [ENNReal.ofReal_add, ENNReal.ofReal_natCast] using hdim

/-- On any horizontal subspace $V \subseteq H_n$, parabolic Hausdorff dimension agrees with
Euclidean Hausdorff dimension for every subset $B \subseteq V$. -/
theorem parabolicDim_eq_dimH_of_isHorizontalSubspace {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : IsHorizontalSubspace V)
    {B : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B ⊆ (V : Set _)) :
    parabolicDim B = dimH B := by
  refine le_antisymm ?_ (dimH_le_parabolicDim B)
  rw [parabolicDim_def]
  have hlip : LipschitzOnWith 1 (toParabolic n) B := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_toParabolic, dist_eq_norm]
    have ht0 : timePart (p - q) = 0 :=
      isHorizontalSubspace_iff.mp hV _ (V.sub_mem (hB hp) (hB hq))
    rw [parabolicNorm_def, ht0, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
    exact norm_spatialPart_le _
  exact hlip.dimH_image_le

/-- The parabolic Hausdorff dimension of a horizontal linear subspace $V \subseteq H_n$ equals
`Module.finrank ℝ V`. -/
theorem parabolicDim_submodule_of_isHorizontalSubspace {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : IsHorizontalSubspace V) :
    parabolicDim (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Module.finrank ℝ V := by
  rw [parabolicDim_eq_dimH_of_isHorizontalSubspace hV Subset.rfl,
    Real.Convex.dimH_eq_finrank_vectorSpan V.convex ⟨0, V.zero_mem⟩]
  have hvspan : vectorSpan ℝ (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) = V := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ V.zero_mem]
    simp [vsub_eq_sub]
  rw [hvspan]

/-- For a rank-$m$ orthogonal projection $P \in G(n + 1, m)$ whose range is horizontal, the
parabolic Hausdorff dimension of `LinearMap.range P.1.toLinearMap` equals $m$. -/
theorem parabolicDim_range_of_isHorizontalSubspace {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m)
    (hP : IsHorizontalSubspace (LinearMap.range P.1.toLinearMap)) :
    parabolicDim (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      m := by
  rw [parabolicDim_submodule_of_isHorizontalSubspace (n := n) hP,
    finrank_range_of_mem_projectionGrassmannian P.2]

end AmbientAndHorizontal

/-! ### 2. Non-Horizontal Subspaces, Coordinate Equivalence, and Line Doubling -/

section NonHorizontalSubspaces

private lemma rank_nullity_timePart_of_not_isHorizontalSubspace {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : ¬ IsHorizontalSubspace V) :
    1 + Module.finrank ℝ ↥(V ⊓ horizontalPlane n) = Module.finrank ℝ V := by
  let τ : V →ₗ[ℝ] ℝ := (timePart (n := n)).toLinearMap.comp V.subtype
  have hsurj : Function.Surjective τ := by
    rw [isHorizontalSubspace_iff] at hV
    push Not at hV
    obtain ⟨v, hv, htv⟩ := hV
    exact fun c ↦ ⟨(c * (timePart v)⁻¹) • ⟨v, hv⟩, by simp [τ, mul_assoc, inv_mul_cancel₀ htv]⟩
  have hrange : Module.finrank ℝ (LinearMap.range τ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hker_iso : LinearMap.ker τ ≃ₗ[ℝ] ↥(V ⊓ horizontalPlane n) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, mem_horizontalPlane_iff.mpr x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, mem_horizontalPlane_iff.mp y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker τ
  rwa [hrange, hker_iso.finrank_eq] at hrn

/-- Every non-horizontal linear subspace $V \subseteq \mathbb{P}^n$ has positive linear dimension
`1 ≤ Module.finrank ℝ V`. -/
theorem one_le_finrank_of_not_isHorizontalSubspace {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : ¬ IsHorizontalSubspace V) :
    1 ≤ Module.finrank ℝ V := by
  have := rank_nullity_timePart_of_not_isHorizontalSubspace hV
  omega

/-- For any non-horizontal linear subspace $V \subseteq \mathbb{P}^n$, its horizontal slice
$W = V \cap H_n$ has dimension `Module.finrank ℝ V - 1`. -/
theorem finrank_inf_horizontalPlane_of_not_isHorizontalSubspace {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : ¬ IsHorizontalSubspace V) :
    Module.finrank ℝ ↥(V ⊓ horizontalPlane n) = Module.finrank ℝ V - 1 := by
  have := rank_nullity_timePart_of_not_isHorizontalSubspace hV
  omega

private lemma exists_unit_time_orth_inf_horizontalPlane {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : ¬ IsHorizontalSubspace V) :
    ∃ e ∈ V, timePart e = 1 ∧
      (∀ w ∈ V ⊓ horizontalPlane n, ⟪w, e⟫_ℝ = 0) ∧
      ∀ p ∈ V, p = (V ⊓ horizontalPlane n).starProjection p + (timePart p) • e := by
  rw [isHorizontalSubspace_iff] at hV
  push Not at hV
  obtain ⟨v₀, hv₀, htv₀⟩ := hV
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := V ⊓ horizontalPlane n
  let u₀ : EuclideanSpace ℝ (Fin (n + 1)) := v₀ - W.starProjection v₀
  have hu₀V : u₀ ∈ V := V.sub_mem hv₀ (W.starProjection_apply_mem v₀).1
  have htu₀ : timePart u₀ = timePart v₀ := by
    have hw0 : timePart (W.starProjection v₀) = 0 :=
      mem_horizontalPlane_iff.mp (W.starProjection_apply_mem v₀).2
    simp [u₀, hw0]
  let e : EuclideanSpace ℝ (Fin (n + 1)) := (timePart u₀)⁻¹ • u₀
  have heV : e ∈ V := V.smul_mem _ hu₀V
  have hte : timePart e = 1 := by simp [e, htu₀, inv_mul_cancel₀ htv₀]
  have horth : ∀ w ∈ W, ⟪w, e⟫_ℝ = 0 := fun w hw ↦ by
    have hu_orth : u₀ ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v₀
    rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal hw hu_orth, mul_zero]
  refine ⟨e, heV, hte, horth, fun p hp ↦ ?_⟩
  have hdiff_W : p - (timePart p) • e ∈ W :=
    ⟨V.sub_mem hp (V.smul_mem _ heV), mem_horizontalPlane_iff.mpr (by simp [hte])⟩
  have hproj : W.starProjection p = p - (timePart p) • e :=
    W.eq_starProjection_of_mem_of_inner_eq_zero hdiff_W fun w hw ↦ by
      rw [sub_sub_cancel, real_inner_smul_left, real_inner_comm w e, horth w hw, mul_zero]
  rw [hproj, sub_add_cancel]

/-- Explicit coordinate linear equivalence between a non-horizontal subspace $V \subseteq
\mathbb{P}^n$ and `EuclideanSpace ℝ (Fin (Module.finrank ℝ V - 1 + 1))`, splitting $p \in V$ into
its orthogonal horizontal component in $V \cap H_n$ and its vertical coordinate `timePart p`. -/
def nonHorizontalCoordEquiv {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : ¬ IsHorizontalSubspace V) :
    V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V - 1 + 1)) :=
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := V ⊓ horizontalPlane n
  let isoW : ↥W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V - 1)) :=
    ((stdOrthonormalBasis ℝ ↥W).reindex
      (finCongr (finrank_inf_horizontalPlane_of_not_isHorizontalSubspace hV))).repr
  let he := exists_unit_time_orth_inf_horizontalPlane hV
  let e : EuclideanSpace ℝ (Fin (n + 1)) := he.choose
  { toFun := fun p ↦
      mkSpaceTime (isoW ⟨W.starProjection p.1, W.starProjection_apply_mem p.1⟩) (timePart p.1)
    invFun := fun q ↦
      ⟨(isoW.symm (spatialPart q)).1 + (timePart q) • e,
        V.add_mem (isoW.symm (spatialPart q)).2.1 (V.smul_mem _ he.choose_spec.1)⟩
    left_inv := fun p ↦ by
      ext1
      simp only [spatialPart_mkSpaceTime, LinearIsometryEquiv.symm_apply_apply,
        timePart_mkSpaceTime]
      exact (he.choose_spec.2.2.2 p.1 p.2).symm
    right_inv := fun q ↦ by
      dsimp only
      let w : ↥W := isoW.symm (spatialPart q)
      have hw_proj : W.starProjection (w.1 + (timePart q) • e) = w.1 :=
        W.eq_starProjection_of_mem_of_inner_eq_zero w.2 fun u hu ↦ by
          rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm u e,
            he.choose_spec.2.2.1 u hu, mul_zero]
      have ht_eq : timePart (w.1 + (timePart q) • e) = timePart q := by
        have hw0 : timePart w.1 = 0 := mem_horizontalPlane_iff.mp w.2.2
        rw [map_add, map_smul, smul_eq_mul, hw0, he.choose_spec.2.1, zero_add, mul_one]
      have hw_sub : (⟨W.starProjection (w.1 + (timePart q) • e),
          W.starProjection_apply_mem _⟩ : ↥W) = w := Subtype.ext hw_proj
      change mkSpaceTime (isoW ⟨W.starProjection (w.1 + (timePart q) • e), _⟩)
        (timePart (w.1 + (timePart q) • e)) = q
      rw [hw_sub, ht_eq]
      simp [w]
    map_add' := fun p q ↦ by
      have hsub : (⟨W.starProjection (p.1 + q.1), W.starProjection_apply_mem _⟩ : ↥W) =
          ⟨W.starProjection p.1, W.starProjection_apply_mem _⟩ +
            ⟨W.starProjection q.1, W.starProjection_apply_mem _⟩ := by
        ext1; exact map_add W.starProjection p.1 q.1
      rw [Submodule.coe_add, hsub, map_add, map_add, mkSpaceTime_add]
    map_smul' := fun c p ↦ by
      have hsub : (⟨W.starProjection (c • p.1), W.starProjection_apply_mem _⟩ : ↥W) =
          c • ⟨W.starProjection p.1, W.starProjection_apply_mem _⟩ := by
        ext1; exact map_smul W.starProjection c p.1
      rw [Submodule.coe_smul, hsub, map_smul, map_smul, smul_eq_mul, mkSpaceTime_smul,
        RingHom.id_apply] }

private lemma timePart_nonHorizontalCoordEquiv {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : ¬ IsHorizontalSubspace V) (v : V) :
    timePart (nonHorizontalCoordEquiv hV v) = timePart v.1 := by
  change timePart (mkSpaceTime _ (timePart v.1)) = timePart v.1
  exact timePart_mkSpaceTime _ _

private lemma dimH_and_parabolicDim_nonHorizontalCoordEquiv {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : ¬ IsHorizontalSubspace V)
    {B : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B ⊆ (V : Set _)) :
    dimH B = dimH (nonHorizontalCoordEquiv hV '' (Subtype.val ⁻¹' B)) ∧
      parabolicDim B = parabolicDim (nonHorizontalCoordEquiv hV '' (Subtype.val ⁻¹' B)) := by
  set k := Module.finrank ℝ V - 1
  set Φ := nonHorizontalCoordEquiv hV
  let ΦL : V ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) := Φ.toContinuousLinearEquiv
  have hB_sub : Subtype.val '' (Subtype.val ⁻¹' B : Set V) = B :=
    image_preimage_eq_of_subset (by simpa using hB)
  have hdimH : dimH B = dimH (Φ '' (Subtype.val ⁻¹' B)) := by
    calc dimH B = dimH (Subtype.val '' (Subtype.val ⁻¹' B : Set V)) := by rw [hB_sub]
      _ = dimH (Subtype.val ⁻¹' B : Set V) := isometry_subtype_coe.dimH_image _
      _ = dimH (ΦL '' (Subtype.val ⁻¹' B)) := (ΦL.dimH_image _).symm
      _ = dimH (Φ '' (Subtype.val ⁻¹' B)) := rfl
  refine ⟨hdimH, ?_⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := V ⊓ horizontalPlane n
  let isoW : ↥W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((stdOrthonormalBasis ℝ ↥W).reindex
      (finCongr (finrank_inf_horizontalPlane_of_not_isHorizontalSubspace hV))).repr
  let he := exists_unit_time_orth_inf_horizontalPlane hV
  let e : EuclideanSpace ℝ (Fin (n + 1)) := he.choose
  have hΦ_norm : ∀ v : V,
      parabolicNorm (Φ v) ^ 2 = ‖W.starProjection v.1‖ ^ 2 + |timePart v.1| := fun v ↦ by
    change parabolicNorm (mkSpaceTime
      (isoW ⟨W.starProjection v.1, W.starProjection_apply_mem v.1⟩) (timePart v.1)) ^ 2 = _
    rw [parabolicNorm_mkSpaceTime, Real.sq_sqrt (by positivity), LinearIsometryEquiv.norm_map]
    rfl
  have hdecomp : ∀ v : V, v.1 = W.starProjection v.1 + (timePart v.1) • e :=
    fun v ↦ he.choose_spec.2.2.2 v.1 v.2
  have hw_spatial : ∀ w ∈ W, ‖spatialPart w‖ = ‖w‖ := fun w hw ↦ by
    have ht0 : timePart w = 0 := mem_horizontalPlane_iff.mp hw.2
    have hsq := norm_sq_eq_spatial_add_time w
    rw [ht0] at hsq
    nlinarith [norm_nonneg w, norm_nonneg (spatialPart w),
      sq_le_sq.mp (by linarith : ‖spatialPart w‖ ^ 2 ≤ ‖w‖ ^ 2),
      sq_le_sq.mp (by linarith : ‖w‖ ^ 2 ≤ ‖spatialPart w‖ ^ 2)]
  let cVal : ℝ := √(3 + 2 * ‖spatialPart e‖ ^ 2)
  have hcVal0 : 0 ≤ cVal := Real.sqrt_nonneg _
  have hcVal_sq : cVal ^ 2 = 3 + 2 * ‖spatialPart e‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hquad : ∀ (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ), |t| ≤ 1 → x = y + t • spatialPart e →
      ‖x‖ ^ 2 + |t| ≤ cVal ^ 2 * (‖y‖ ^ 2 + |t|) := fun x y t ht1 hxy ↦ by
    have hnorm : ‖x‖ ≤ ‖y‖ + |t| * ‖spatialPart e‖ := by
      rw [hxy]; exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
    have hx_sq : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖spatialPart e‖ ^ 2 * t ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : 0 ≤ (‖y‖ - |t| * ‖spatialPart e‖) ^ 2 := sq_nonneg _
      have habs : |t| ^ 2 = t ^ 2 := sq_abs _
      nlinarith
    have ht2 : t ^ 2 ≤ |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    rw [hcVal_sq]
    nlinarith [sq_nonneg ‖spatialPart e‖, sq_nonneg ‖y‖, abs_nonneg t]
  have hbound_fwd : ∀ v : V, |timePart v.1| ≤ 1 →
      parabolicNorm (Φ v) ≤ cVal * parabolicNorm v.1 := fun v ht1 ↦ by
    refine le_of_sq_le_sq_sub (mul_nonneg hcVal0 (parabolicNorm_nonneg _)) ?_
    rw [mul_pow, hΦ_norm v, parabolicNorm_sq, ← hw_spatial _ (W.starProjection_apply_mem v.1)]
    have hneg : |-(timePart v.1)| = |timePart v.1| := abs_neg _
    rw [← hneg]
    refine hquad _ _ (-(timePart v.1)) (hneg.symm ▸ ht1) ?_
    have := congrArg spatialPart (hdecomp v)
    rw [map_add, map_smul] at this
    rw [neg_smul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq this.symm
  have hbound_bwd : ∀ v : V, |timePart v.1| ≤ 1 →
      parabolicNorm v.1 ≤ cVal * parabolicNorm (Φ v) := fun v ht1 ↦ by
    refine le_of_sq_le_sq_sub (mul_nonneg hcVal0 (parabolicNorm_nonneg _)) ?_
    rw [mul_pow, hΦ_norm v, parabolicNorm_sq, ← hw_spatial _ (W.starProjection_apply_mem v.1)]
    refine hquad _ _ _ ht1 ?_
    have := congrArg spatialPart (hdecomp v)
    rwa [map_add, map_smul] at this
  let C : ℝ≥0 := ⟨cVal, hcVal0⟩
  let SV : Set (ParabolicSpace n) := {y | y.toEuclid ∈ V}
  let f : SV → ParabolicSpace k := fun y ↦ toParabolic k (Φ ⟨y.1.toEuclid, y.2⟩)
  let g : ParabolicSpace k → SV := fun z ↦
    ⟨toParabolic n (Φ.symm z.toEuclid).1, by simp [SV, (Φ.symm z.toEuclid).2]⟩
  let BV : Set SV := Subtype.val ⁻¹' (toParabolic n '' B)
  have hBV_img : Subtype.val '' BV = toParabolic n '' B := by
    refine image_preimage_eq_of_subset ?_
    rw [Subtype.range_coe]
    rintro _ ⟨p, hpB, rfl⟩
    change (toParabolic n p).toEuclid ∈ V
    rw [toEuclid_toParabolic]
    exact hB hpB
  have hf_apply : ∀ (p : EuclideanSpace ℝ (Fin (n + 1))) (hpV : p ∈ V)
      (hyV : toParabolic n p ∈ SV),
      f ⟨toParabolic n p, hyV⟩ = toParabolic k (Φ ⟨p, hpV⟩) := fun p hpV hyV ↦
    congrArg (fun v : V ↦ toParabolic k (Φ v)) (Subtype.ext (toEuclid_toParabolic p))
  have hf_img : f '' BV = toParabolic k '' (Φ '' (Subtype.val ⁻¹' B)) := by
    ext z; constructor
    · rintro ⟨⟨_, hyV⟩, ⟨p, hpB, rfl⟩, rfl⟩
      have hpV : p ∈ V := by simpa [SV] using hyV
      exact ⟨Φ ⟨p, hpV⟩, ⟨⟨p, hpV⟩, hpB, rfl⟩, (hf_apply p hpV hyV).symm⟩
    · rintro ⟨_, ⟨⟨p, hpV⟩, hpB, rfl⟩, rfl⟩
      have hyV : toParabolic n p ∈ SV := by simp [SV, hpV]
      exact ⟨⟨toParabolic n p, hyV⟩, mem_image_of_mem _ hpB, hf_apply p hpV hyV⟩
  have hg_img : g '' (f '' BV) = BV := by
    ext ⟨y, hy⟩; constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, hxBV, rfl⟩, hgy⟩
      have hxy : (⟨x, hx⟩ : SV) = ⟨y, hy⟩ := by
        ext1
        have hval := congrArg Subtype.val hgy
        dsimp only [f, g] at hval
        rw [toEuclid_toParabolic, LinearEquiv.symm_apply_apply] at hval
        dsimp only at hval
        rwa [← toParabolic_symm_apply, (toParabolic n).apply_symm_apply] at hval
      exact hxy ▸ hxBV
    · intro hyBV
      refine ⟨f ⟨y, hy⟩, mem_image_of_mem _ hyBV, ?_⟩
      ext1
      dsimp only [f, g]
      rw [toEuclid_toParabolic, LinearEquiv.symm_apply_apply]
      dsimp only
      rw [← toParabolic_symm_apply, (toParabolic n).apply_symm_apply]
  rw [parabolicDim_def, parabolicDim_def, ← hBV_img, isometry_subtype_coe.dimH_image, ← hf_img]
  refine (le_antisymm ?_ ?_).symm
  · refine dimH_image_le_of_locally_lipschitzOn (f := f) (s := BV) fun x _ ↦
      ⟨C, Metric.ball x (1 / 2 : ℝ) ∩ BV,
        inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)))
          self_mem_nhdsWithin, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hd : dist y₁ y₂ ≤ 1 := by
      linarith [dist_triangle_right y₁ y₂ x, Metric.mem_ball.mp hy₁.1, Metric.mem_ball.mp hy₂.1]
    change dist (toParabolic k (Φ ⟨y₁.1.toEuclid, y₁.2⟩))
      (toParabolic k (Φ ⟨y₂.1.toEuclid, y₂.2⟩)) ≤ cVal * dist y₁.1 y₂.1
    rw [dist_toParabolic, dist_parabolicSpace_def, ← map_sub]
    set u : V := ⟨y₁.1.toEuclid, y₁.2⟩ - ⟨y₂.1.toEuclid, y₂.2⟩
    have hu_coe : u.1 = y₁.1.toEuclid - y₂.1.toEuclid := rfl
    rw [← hu_coe]
    have ht1 : |timePart u.1| ≤ 1 := by
      rw [hu_coe]
      have hp12 : parabolicNorm (y₁.1.toEuclid - y₂.1.toEuclid) ≤ 1 := by
        rwa [← dist_parabolicSpace_def]
      have := abs_timePart_le_parabolicNorm_sq (y₁.1.toEuclid - y₂.1.toEuclid)
      nlinarith [parabolicNorm_nonneg (y₁.1.toEuclid - y₂.1.toEuclid)]
    exact hbound_fwd u ht1
  · conv_lhs => rw [← hg_img]
    refine dimH_image_le_of_locally_lipschitzOn (f := g) (s := f '' BV) fun z _ ↦
      ⟨C, Metric.ball z (1 / 2 : ℝ) ∩ (f '' BV),
        inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)))
          self_mem_nhdsWithin, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have hd : dist z₁ z₂ ≤ 1 := by
      linarith [dist_triangle_right z₁ z₂ z, Metric.mem_ball.mp hz₁.1, Metric.mem_ball.mp hz₂.1]
    set v : V := Φ.symm (z₁.toEuclid - z₂.toEuclid)
    have hΦv : Φ v = z₁.toEuclid - z₂.toEuclid := Φ.apply_symm_apply _
    have ht1 : |timePart v.1| ≤ 1 := by
      have hteq : timePart v.1 = timePart (z₁.toEuclid - z₂.toEuclid) := by
        have := congrArg timePart hΦv
        rwa [timePart_nonHorizontalCoordEquiv] at this
      rw [hteq]
      have hz12 : parabolicNorm (z₁.toEuclid - z₂.toEuclid) ≤ 1 := by
        rwa [← dist_parabolicSpace_def]
      have := abs_timePart_le_parabolicNorm_sq (z₁.toEuclid - z₂.toEuclid)
      nlinarith [parabolicNorm_nonneg (z₁.toEuclid - z₂.toEuclid)]
    change dist (g z₁) (g z₂) ≤ cVal * dist z₁ z₂
    have hg_dist : dist (g z₁) (g z₂) =
        parabolicNorm ((Φ.symm z₁.toEuclid).1 - (Φ.symm z₂.toEuclid).1) := by
      change dist (toParabolic n (Φ.symm z₁.toEuclid).1)
        (toParabolic n (Φ.symm z₂.toEuclid).1) = _
      exact dist_toParabolic _ _
    rw [hg_dist, dist_parabolicSpace_def]
    have hv_sub : (Φ.symm z₁.toEuclid).1 - (Φ.symm z₂.toEuclid).1 = v.1 := by simp [v, map_sub]
    rw [hv_sub, ← hΦv]
    exact hbound_bwd v ht1

/-- On any non-horizontal linear subspace $V \subseteq \mathbb{P}^n$, every subset $B \subseteq V$
satisfies `2 * dimH B ≤ parabolicDim B + (Module.finrank ℝ V - 1)`. -/
theorem two_mul_dimH_le_parabolicDim_add_of_not_isHorizontalSubspace {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : ¬ IsHorizontalSubspace V)
    {B : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B ⊆ (V : Set _)) :
    2 * dimH B ≤ parabolicDim B + ((Module.finrank ℝ V - 1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨hE, hP⟩ := dimH_and_parabolicDim_nonHorizontalCoordEquiv hV hB
  rw [hE, hP]
  exact two_mul_dimH_le_parabolicDim_add _

/-- On any non-horizontal linear subspace $V \subseteq \mathbb{P}^n$, every subset $B \subseteq V$
satisfies `2 * dimH B - (Module.finrank ℝ V - 1) ≤ parabolicDim B`. -/
theorem two_mul_dimH_sub_le_parabolicDim_of_not_isHorizontalSubspace {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : ¬ IsHorizontalSubspace V)
    {B : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B ⊆ (V : Set _)) :
    2 * dimH B - ((Module.finrank ℝ V - 1 : ℕ) : ℝ≥0∞) ≤ parabolicDim B :=
  tsub_le_iff_right.mpr (two_mul_dimH_le_parabolicDim_add_of_not_isHorizontalSubspace hV hB)

/-- The parabolic Hausdorff dimension of any non-horizontal linear subspace $V \subseteq
\mathbb{P}^n$ equals `Module.finrank ℝ V + 1`. -/
theorem parabolicDim_submodule_of_not_isHorizontalSubspace {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : ¬ IsHorizontalSubspace V) :
    parabolicDim (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Module.finrank ℝ V + 1 := by
  have hm1 : 1 ≤ Module.finrank ℝ V := one_le_finrank_of_not_isHorizontalSubspace hV
  obtain ⟨_, hP⟩ := dimH_and_parabolicDim_nonHorizontalCoordEquiv hV Subset.rfl
  have huniv : nonHorizontalCoordEquiv hV '' (Subtype.val ⁻¹' (V : Set _)) = Set.univ := by
    rw [show (Subtype.val ⁻¹' (V : Set _) : Set V) = Set.univ by ext x; simp,
      image_univ, (nonHorizontalCoordEquiv hV).surjective.range_eq]
  rw [hP, huniv, parabolicDim_univ]
  norm_cast
  omega

/-- Full Euclidean-parabolic Hausdorff dimension comparison package on the range of any
non-horizontal rank-$m$ orthogonal projection $P \in G(n + 1, m)$. -/
theorem two_mul_dimH_sub_le_parabolicDim_of_mem_projectionGrassmannian {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m)
    (hP : ¬ IsHorizontalSubspace (LinearMap.range P.1.toLinearMap))
    {B : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : B ⊆ (LinearMap.range P.1.toLinearMap : Set _)) :
    (dimH B ≤ parabolicDim B ∧ parabolicDim B ≤ 2 * dimH B) ∧
      parabolicDim B ≤ dimH B + 1 ∧
      2 * dimH B - ((m - 1 : ℕ) : ℝ≥0∞) ≤ parabolicDim B := by
  have hrank : Module.finrank ℝ (LinearMap.range P.1.toLinearMap) = m :=
    finrank_range_of_mem_projectionGrassmannian P.2
  refine ⟨⟨dimH_le_parabolicDim B, parabolicDim_le_two_mul_dimH B⟩,
    parabolicDim_le_dimH_add_one B, ?_⟩
  rw [← hrank]
  exact two_mul_dimH_sub_le_parabolicDim_of_not_isHorizontalSubspace hP hB

/-- For any non-horizontal linear line $L \subseteq \mathbb{P}^n$ (`Module.finrank ℝ L = 1`) and
any subset $B \subseteq L$, `parabolicDim B = 2 * dimH B`. -/
theorem parabolicDim_eq_two_mul_dimH_of_finrank_eq_one {n : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hL : ¬ IsHorizontalSubspace L)
    (hrank : Module.finrank ℝ L = 1) {B : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : B ⊆ (L : Set _)) :
    parabolicDim B = 2 * dimH B := by
  refine le_antisymm (parabolicDim_le_two_mul_dimH B) ?_
  have h := two_mul_dimH_sub_le_parabolicDim_of_not_isHorizontalSubspace hL hB
  rwa [hrank, Nat.sub_self, Nat.cast_zero, tsub_zero] at h

/-- For any non-horizontal line $L \in G(n + 1, 1)$ and any subset $B \subseteq L$, the parabolic
Hausdorff dimension satisfies exact doubling `parabolicDim B = 2 * dimH B`. -/
theorem parabolicDim_eq_two_mul_dimH_of_nonHorizontal_line {n : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hP : ¬ IsHorizontalSubspace (LinearMap.range P.1.toLinearMap))
    {B : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : B ⊆ (LinearMap.range P.1.toLinearMap : Set _)) :
    parabolicDim B = 2 * dimH B := by
  refine le_antisymm (parabolicDim_le_two_mul_dimH B) ?_
  simpa using (two_mul_dimH_sub_le_parabolicDim_of_mem_projectionGrassmannian P hP hB).2.2

/-- For any non-horizontal rank-$m$ orthogonal projection $P \in G(n + 1, m)$, the parabolic
Hausdorff dimension of `LinearMap.range P.1.toLinearMap` equals $m + 1$. -/
theorem parabolicDim_range_of_not_isHorizontalSubspace {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m)
    (hP : ¬ IsHorizontalSubspace (LinearMap.range P.1.toLinearMap)) :
    parabolicDim (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      m + 1 := by
  rw [parabolicDim_submodule_of_not_isHorizontalSubspace (n := n) hP,
    finrank_range_of_mem_projectionGrassmannian P.2]

end NonHorizontalSubspaces

end Papers.arxiv_2606_27191
