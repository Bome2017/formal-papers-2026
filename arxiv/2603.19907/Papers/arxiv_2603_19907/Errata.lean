module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kewei Wang and Georg Stadler,
"Infinite-dimensional spherical-radial decomposition for probabilistic functions, with
application to constrained optimal control and Gaussian process regression",
arXiv:2603.19907 (v1), https://arxiv.org/abs/2603.19907.
Original paper copyright (c) 2026 Kewei Wang and Georg Stadler, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2603_19907/README.md.
-/

public import Papers.arxiv_2603_19907.Basic
public import Papers.arxiv_2603_19907.VarianceDecomposition

/-!
# Source Discrepancies and Counterexamples for `arXiv:2603.19907v1`

This module formalizes self-contained, genuine-carrier counterexamples for the three mathematical
discrepancies identified in `arXiv:2603.19907v1`, together with their sharp corrected formulations
proved in `Papers/arxiv_2603_19907/Basic.lean` and `Papers/arxiv_2603_19907/Differentiability.lean`.

## Main declarations

- `exists_probFunc_eq_half_and_mean_eq_zero`: boundary counterexample at `φ(u) = 1 / 2` showing that
  `1 / 2 ≤ probFunc` together with a Slater point does not imply `g(u, ζ_bar) < 0`.
- `exists_probFunc_eq_one_and_mean_eq_zero`: degenerate-covariance counterexample (`L_1 = 0`)
  showing that `1 / 2 < probFunc` and a Slater point do not imply `g(u, ζ_bar) < 0` without
  surjectivity of `L_K`.
- `exists_hiSRDEstimator_ne_mod_of_boundary_center`: counterexample showing that the modified
  ray-distance identity fails when a shifted center `ξ_bar + z_i` lies on a constraint boundary
  `g_j(u, ξ_bar + z_i) = 0`.
- `exists_ambientR2CQ_not_ae_regular`: counterexample showing that the ambient-space rank-2
  constraint qualification does not imply almost-sure sample regularity when `range L_K` has
  codimension at least one.

## Source correspondence

- Section 2.1, p. 5 (`HiSRD.tex`, line 331): `exists_probFunc_eq_half_and_mean_eq_zero`,
  `exists_probFunc_eq_one_and_mean_eq_zero`.
- Section 3.3, Lemma 3.1 (`\eqref{Eq:phi_u_dis2}`, `HiSRD.tex`, lines 594–599):
  `exists_hiSRDEstimator_ne_mod_of_boundary_center`.
- Section 3.3, Proposition 3.4 (`\eqref{Eq:R2CQ}`, `HiSRD.tex`, lines 693–702):
  `exists_ambientR2CQ_not_ae_regular`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2603_19907

/-! ### 1. Boundary and Degenerate-Covariance Counterexamples for Mean Feasibility -/

/-- **Boundary counterexample at `φ(u) = 1 / 2`.** On `EuclideanSpace ℝ (Fin 1)` with standard
normal distribution `L_1 = id`, `ζ_bar = 0`, and `g () ξ = ξ.ofLp 0`, `g ()` is continuous and
convex, `L_1` is surjective, there exists a Slater point `z` with `g () z < 0`, and
`probFunc = 1 / 2`, yet `g () ζ_bar = 0`. -/
theorem exists_probFunc_eq_half_and_mean_eq_zero :
    ∃ (g : Unit → EuclideanSpace ℝ (Fin 1) → ℝ) (ζ_bar : EuclideanSpace ℝ (Fin 1))
      (L_1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      ConvexOn ℝ univ (g ()) ∧
      Continuous (g ()) ∧
      Function.Surjective L_1 ∧
      (∃ z : EuclideanSpace ℝ (Fin 1), g () z < 0) ∧
      probFunc g ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun x ↦ ζ_bar + L_1 x)) () =
        1 / 2 ∧
      g () ζ_bar = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := innerSL ℝ e₀
  let g : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ξ ↦ ℓ ξ
  refine ⟨g, 0, ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)),
    ℓ.toLinearMap.convexOn convex_univ, ℓ.continuous, Function.surjective_id, ?_, ?_, ?_⟩
  · refine ⟨-e₀, ?_⟩
    simp [g, ℓ, e₀, EuclideanSpace.inner_single_left]
  · let μ := stdGaussian (EuclideanSpace ℝ (Fin 1))
    have hnorm : ‖ℓ‖ = 1 := by
      rw [innerSL_apply_norm]
      simp [e₀]
    have hmap : μ.map ℓ = gaussianReal 0 1 := by
      have hm := IsGaussian.map_eq_gaussianReal (μ := μ) ℓ
      rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, hnorm] at hm
      simp only [one_pow, Real.toNNReal_one] at hm
      exact hm
    have hcdf : cdf (μ.map ℓ) 0 = 1 / 2 := hmap ▸ cdf_gaussianReal_self 0 one_ne_zero
    rw [Measure.cdf_map μ ℓ ℓ.continuous.measurable.aemeasurable] at hcdf
    have hmap_eq : μ.map (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (0 : EuclideanSpace ℝ (Fin 1)) + ContinuousLinearMap.id ℝ _ x) = μ := by
      simp
    rw [probFunc_def, hmap_eq]
    exact hcdf
  · simp [g]

/-- **Degenerate-covariance counterexample (`L_1 = 0`).** On `EuclideanSpace ℝ (Fin 1)` with
`L_1 = 0`, `ζ_bar = 0`, and `g () ξ = ξ.ofLp 0`, `g ()` is continuous and convex, a Slater point
`z` with `g () z < 0` exists, and `probFunc = 1 > 1 / 2`, yet `g () ζ_bar = 0`. -/
theorem exists_probFunc_eq_one_and_mean_eq_zero :
    ∃ (g : Unit → EuclideanSpace ℝ (Fin 1) → ℝ) (ζ_bar : EuclideanSpace ℝ (Fin 1))
      (L_1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      ConvexOn ℝ univ (g ()) ∧
      Continuous (g ()) ∧
      (∃ z : EuclideanSpace ℝ (Fin 1), g () z < 0) ∧
      probFunc g ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun x ↦ ζ_bar + L_1 x)) () = 1 ∧
      g () ζ_bar = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := innerSL ℝ e₀
  let g : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ξ ↦ ℓ ξ
  refine ⟨g, 0, 0, ℓ.toLinearMap.convexOn convex_univ, ℓ.continuous, ?_, ?_, ?_⟩
  · refine ⟨-e₀, ?_⟩
    simp [g, ℓ, e₀, EuclideanSpace.inner_single_left]
  · let μ := stdGaussian (EuclideanSpace ℝ (Fin 1))
    rw [probFunc_def, map_measureReal_apply (by fun_prop)
      (isClosed_le ℓ.continuous continuous_const).measurableSet]
    have hpre : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (0 : EuclideanSpace ℝ (Fin 1)) + (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] _) x) ⁻¹'
        {ξ : EuclideanSpace ℝ (Fin 1) | g () ξ ≤ 0} = univ := by
      ext x
      simp [g]
    rw [hpre, probReal_univ]
  · simp [g]

/-! ### 2. Boundary-Center Counterexample for the Modified Ray-Distance Estimator Formula -/

/-- **Boundary-center counterexample for the modified ray-distance estimator.** When a shifted
center `ξ_bar + z_0` lies on a constraint boundary `g_0(u, ξ_bar + z_0) = 0`, both the strictly
inside index set `J_i` and the strictly outside index set `J_o` are empty, so the modified
ray-distance formula evaluates to `1` while `hiSRDEstimator` equals `0`. -/
theorem exists_hiSRDEstimator_ne_mod_of_boundary_center :
    ∃ (a : Fin 1 → Unit → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (b : Fin 1 → Unit → ℝ)
      (ξ_bar : EuclideanSpace ℝ (Fin 1))
      (L_1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (v : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (z : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      (∀ j : Fin 1, a j () ξ_bar + b j () < 0) ∧
      hiSRDEstimator (fun u ξ ↦ ⨆ j : Fin 1, a j u ξ + b j u) ξ_bar L_1 1 v z () ≠
        ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1,
          max 0
            (extendedChiCDF 1
              (⨅ j ∈ {j : Fin 1 | a j () (ξ_bar + z i) + b j () < 0},
                rayExitDist (fun u ξ ↦ a j u ξ + b j u) ξ_bar L_1 () (v i) (z i)) -
             extendedChiCDF 1
              (⨆ j ∈ {j : Fin 1 | 0 < a j () (ξ_bar + z i) + b j ()},
                rayEntryDist (fun u ξ ↦ a j u ξ + b j u) ξ_bar L_1 () (v i) (z i))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e₀
  let a : Fin 1 → Unit → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := fun _ _ ↦ ℓ
  let b : Fin 1 → Unit → ℝ := fun _ _ ↦ 0
  let ξ_bar : EuclideanSpace ℝ (Fin 1) := -e₀
  let L_1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨e₀, by simp [e₀]⟩
  let z₀ : EuclideanSpace ℝ (Fin 1) := e₀
  refine ⟨a, b, ξ_bar, L_1, fun _ ↦ v₀, fun _ ↦ z₀, ?_, ?_⟩
  · intro j
    fin_cases j
    simp [a, b, ξ_bar, ℓ, e₀]
  · have hcenter : ξ_bar + z₀ = 0 := neg_add_cancel e₀
    have hray_val (r : ℝ≥0∞) :
        (⨆ j : Fin 1, a j () (ξ_bar + z₀ + r.toReal • L_1 v₀.1) + b j ()) = r.toReal := by
      simp [a, b, hcenter, L_1, v₀, ℓ, e₀]
    have hset :
        {r : ℝ≥0∞ | r ≠ ⊤ ∧
          (⨆ j : Fin 1, a j () (ξ_bar + z₀ + r.toReal • L_1 v₀.1) + b j ()) ≤ 0} = {0} := by
      ext r
      simp only [mem_ofPred_eq, mem_singleton_iff, hray_val]
      constructor
      · rintro ⟨hr_top, hr_le⟩
        have hr0 : r.toReal = 0 := le_antisymm hr_le ENNReal.toReal_nonneg
        exact (ENNReal.toReal_eq_zero_iff r).1 hr0 |>.resolve_right hr_top
      · rintro rfl
        simp
    have hJi : {j : Fin 1 | a j () (ξ_bar + z₀) + b j () < 0} = ∅ := by
      ext j
      fin_cases j
      simp [a, b, hcenter]
    have hJo : {j : Fin 1 | 0 < a j () (ξ_bar + z₀) + b j ()} = ∅ := by
      ext j
      fin_cases j
      simp [a, b, hcenter]
    rw [hiSRDEstimator_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      inv_one, one_mul, rayExitDist_def, rayEntryDist_def, hset, sSup_singleton, sInf_singleton,
      sub_self, max_self, hJi, hJo, iInf_emptyset, iSup_emptyset, extendedChiCDF_top,
      extendedChiCDF_zero le_rfl]
    norm_num

/-! ### 3. Ambient-Space vs. Pullback Rank-2 Constraint Qualification Counterexample -/

/-- **Ambient-space rank-2 constraint qualification counterexample.** On
`H = EuclideanSpace ℝ (Fin 3)` with `K = 2`, `M = 2`, and `L_2 (x_0, x_1) = (x_0, x_1, 0)`, the
gradients `a_0 = (1, 0, 1)` and `a_1 = (1, 0, -1)` are linearly independent in `H` (so the
ambient rank-2 constraint qualification holds), yet their pullbacks `(a_j).comp L_2` coincide, so
every ray in the positive half-sphere (`0 < v_0`) hits both boundaries simultaneously on a set of
positive product measure. -/
theorem exists_ambientR2CQ_not_ae_regular :
    ∃ (a : Fin 2 → Unit → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (b : Fin 2 → Unit → ℝ)
      (ξ_bar : EuclideanSpace ℝ (Fin 3))
      (L_2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (μ_R : Measure (EuclideanSpace ℝ (Fin 3))),
      (∀ j : Fin 2, a j () ξ_bar + b j () < 0) ∧
      IsGaussian μ_R ∧
      (∫ z : EuclideanSpace ℝ (Fin 3), z ∂μ_R = 0) ∧
      (∃ ξ : EuclideanSpace ℝ (Fin 3),
        a 0 () ξ + b 0 () = 0 ∧ a 1 () ξ + b 1 () = 0) ∧
      LinearIndependent ℝ ![a 0 (), a 1 ()] ∧
      ¬ ∀ᵐ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 3)
          ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod μ_R),
          (∀ j : Fin 2, a j () (ξ_bar + p.2) + b j () ≠ 0) ∧
          (∀ r_out : ℝ≥0∞, r_out ≠ ⊤ →
            (∀ j ∈ {j : Fin 2 | a j () (ξ_bar + p.2) + b j () < 0},
              r_out ≤ rayExitDist (fun u ξ ↦ a j u ξ + b j u) ξ_bar L_2 () p.1 p.2) →
            {j ∈ {j : Fin 2 | a j () (ξ_bar + p.2) + b j () < 0} |
              rayExitDist (fun u ξ ↦ a j u ξ + b j u) ξ_bar L_2 () p.1 p.2 = r_out}.ncard = 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let f₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ (e₀ + e₂)
  let f₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ (e₀ - e₂)
  let a : Fin 2 → Unit → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun j _ ↦ if j = 0 then f₀ else f₁
  let b : Fin 2 → Unit → ℝ := fun _ _ ↦ 0
  let ξ_bar : EuclideanSpace ℝ (Fin 3) := -e₀
  let L_2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (innerSL ℝ (EuclideanSpace.single 0 1)).smulRight e₀ +
      (innerSL ℝ (EuclideanSpace.single 1 1)).smulRight (EuclideanSpace.single 1 1)
  let μ_R : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac 0
  have ha0 : a 0 () = f₀ := rfl
  have ha1 : a 1 () = f₁ := rfl
  have hf₀_apply (ξ : EuclideanSpace ℝ (Fin 3)) : f₀ ξ = ξ.ofLp 0 + ξ.ofLp 2 := by
    simp [f₀, e₀, e₂, EuclideanSpace.inner_single_left]
  have hf₁_apply (ξ : EuclideanSpace ℝ (Fin 3)) : f₁ ξ = ξ.ofLp 0 - ξ.ofLp 2 := by
    simp [f₁, e₀, e₂, EuclideanSpace.inner_single_left]
  have hL_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
      (L_2 x).ofLp i = if i = 0 then x.ofLp 0 else if i = 1 then x.ofLp 1 else 0 := by
    fin_cases i <;> simp [L_2, e₀, EuclideanSpace.inner_single_left]
  refine ⟨a, b, ξ_bar, L_2, μ_R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp [a, b, ξ_bar, hf₀_apply, e₀]
    · simp [a, b, ξ_bar, hf₁_apply, e₀]
  · refine isGaussian_iff_gaussian_charFun.2 ⟨0, 0, ?_, fun t ↦ ?_⟩
    · refine ⟨⟨fun _ _ ↦ rfl⟩, ⟨fun _ ↦ le_rfl⟩⟩
    · simp [μ_R, charFun_dirac]
  · simp [μ_R]
  · exact ⟨0, by simp [a, b], by simp [a, b]⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := DFunLike.congr_fun hc e₀
    have h2 := DFunLike.congr_fun hc e₂
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
      smul_apply, zero_apply, smul_eq_mul, ha0, ha1, hf₀_apply, hf₁_apply] at h0 h2
    have he0 : e₀.ofLp 0 = 1 ∧ e₀.ofLp 2 = 0 := by simp [e₀]
    have he2 : e₂.ofLp 0 = 0 ∧ e₂.ofLp 2 = 1 := by simp [e₂]
    rw [he0.1, he0.2] at h0
    rw [he2.1, he2.2] at h2
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;> linarith
  · intro hae
    let S_pos : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      {v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 < v.1.ofLp 0}
    have hS_pos_open : IsOpen S_pos :=
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
    obtain ⟨w₀, hw₀⟩ : S_pos.Nonempty := ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [S_pos]⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
      ⟨⟨EuclideanSpace.single 0 1, 0, by simp⟩⟩
    have hw₀_supp : w₀ ∈ (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).support := by simp
    have hS_pos_pos : 0 < uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) S_pos := by
      by_contra! h0
      have h0' : uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) S_pos = 0 :=
        le_antisymm h0 zero_le
      exact (Measure.mem_support_iff.1 hw₀_supp)
        (eventually_smallSets.2 ⟨S_pos, hS_pos_open.mem_nhds hw₀,
          fun _ hs ↦ not_lt.2 (measure_mono_null hs h0').le⟩)
    have hbad : S_pos ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        {p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 3) |
          ¬ ((∀ j : Fin 2, a j () (ξ_bar + p.2) + b j () ≠ 0) ∧
            (∀ r_out : ℝ≥0∞, r_out ≠ ⊤ →
              (∀ j ∈ {j : Fin 2 | a j () (ξ_bar + p.2) + b j () < 0},
                r_out ≤ rayExitDist (fun u ξ ↦ a j u ξ + b j u) ξ_bar L_2 () p.1 p.2) →
              {j ∈ {j : Fin 2 | a j () (ξ_bar + p.2) + b j () < 0} |
                rayExitDist (fun u ξ ↦ a j u ξ + b j u) ξ_bar L_2 () p.1 p.2 = r_out}.ncard =
                  1))} := by
      rintro ⟨v, z⟩ ⟨hv, rfl⟩ hreg
      have hv0 : 0 < v.1.ofLp 0 := hv
      let r₀ : ℝ≥0∞ := ENNReal.ofReal (v.1.ofLp 0)⁻¹
      have hr₀_top : r₀ ≠ ⊤ := ENNReal.ofReal_ne_top
      have hray_j (j : Fin 2) (r : ℝ≥0∞) :
          a j () (ξ_bar + 0 + r.toReal • L_2 v.1) + b j () = -1 + r.toReal * v.1.ofLp 0 := by
        fin_cases j
        · simp [a, b, ξ_bar, hf₀_apply, hL_apply, e₀]
        · simp [a, b, ξ_bar, hf₁_apply, hL_apply, e₀]
      have hset_j (j : Fin 2) :
          {r : ℝ≥0∞ | r ≠ ⊤ ∧ a j () (ξ_bar + 0 + r.toReal • L_2 v.1) + b j () ≤ 0} =
            Iic r₀ := by
        ext r
        simp only [mem_ofPred_eq, mem_Iic, hray_j]
        by_cases hr_top : r = ⊤
        · subst hr_top
          simp [r₀, hr₀_top]
        · simp only [hr_top, ne_eq, not_false_eq_true, true_and]
          rw [← ENNReal.ofReal_toReal hr_top, ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 hv0.le),
            ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          constructor <;> intro h <;> nlinarith [inv_mul_cancel₀ hv0.ne']
      have hexit_j (j : Fin 2) :
          rayExitDist (fun u ξ ↦ a j u ξ + b j u) ξ_bar L_2 () v 0 = r₀ := by
        rw [rayExitDist_def, hset_j j, csSup_Iic]
      have hJi_eq : {j : Fin 2 | a j () (ξ_bar + 0) + b j () < 0} = univ := by
        ext j
        fin_cases j <;> simp [a, b, ξ_bar, hf₀_apply, hf₁_apply, e₀]
      have hcard := hreg.2 r₀ hr₀_top (fun j _ ↦ (hexit_j j).ge)
      have hsub_eq : {j ∈ {j : Fin 2 | a j () (ξ_bar + 0) + b j () < 0} |
          rayExitDist (fun u ξ ↦ a j u ξ + b j u) ξ_bar L_2 () v 0 = r₀} = univ := by
        ext j
        simp only [mem_ofPred_eq, mem_univ, hJi_eq, hexit_j j, and_self]
      rw [hsub_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      norm_num at hcard
    have hnull : ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod μ_R)
        (S_pos ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 3)))) = 0 :=
      measure_mono_null hbad (ae_iff.1 hae)
    rw [Measure.prod_prod, show μ_R ({0} : Set (EuclideanSpace ℝ (Fin 3))) = 1 by simp [μ_R],
      mul_one] at hnull
    exact hS_pos_pos.ne' hnull

end Papers.arxiv_2603_19907
