module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Berman, Tobias Blickhan, Benjamin
   Peherstorfer, "Stochastic Lifting for Generating Trajectories of Stochastic Physical
   Systems", arXiv:2605.29194 (v1), https://arxiv.org/abs/2605.29194. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2605_29194.Defs
public import Papers.arxiv_2605_29194.StructuredTransitions
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2605_29194.WassersteinGluing
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Empirical 2-Wasserstein Convergence Rates `(A4)` for Bounded and Gaussian Laws

Verification of assumption `(A4)` (`HasEmpiricalW2Rate`) for general probability distributions
with finite fourth moment on Euclidean spaces via dyadic box quantization and
`hasEmpiricalW2Rate_discreteMeasure`, together with specializations to bounded laws on
`unitCube n × Metric.sphere 0 1` and `Measure.dirac x₀ × stdGaussian` laws for `arXiv:2605.29194v1`.

## Main declarations

* `Papers.arxiv_2605_29194.HasEmpiricalW2Rate.of_isometry`: invariance of `(A4)` under isometric
  equivalences.
* `Papers.arxiv_2605_29194.liftedEquivEuclidean`: linear isometry equivalence
  `LiftedSpace n d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + d))`.
* `Papers.arxiv_2605_29194.hasEmpiricalW2Rate_of_memLp_four`: constructive `(A4)` empirical `W₂²`
  rate `O(N^{-2 / (4k + 12)})` for any probability measure on `EuclideanSpace ℝ (Fin k)` with
  finite fourth moment.
* `Papers.arxiv_2605_29194.exists_hasEmpiricalW2Rate_pairedInputLaw_unitCube_uniformSphere`:
  existence of `(A4)` constants for
  `pairedInputLaw ρ ((uniformSphereMeasure (LabelSpace d)).map Subtype.val)` whenever `ρ` is a.s.
  supported in `unitCube n`.
* `Papers.arxiv_2605_29194.exists_hasEmpiricalW2Rate_pairedInputLaw_dirac_stdGaussian`:
  existence of `(A4)` constants for
  `pairedInputLaw (Measure.dirac x₀) (stdGaussian (LabelSpace d))`.

## Source correspondence

* `main.tex` (`arXiv:2605.29194v1`): lines 680–685 (`(A4)`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_29194

/-! ### Isometric transfer of `(A4)` and canonical Euclidean flattening of `LiftedSpace` -/

/-- Empirical Wasserstein-2 rate `(A4)` transfers identically across isometric equivalences. -/
theorem HasEmpiricalW2Rate.of_isometry {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (e : X ≃ᵢ Y) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {C α : ℝ} (hRate : HasEmpiricalW2Rate μ C α) :
    HasEmpiricalW2Rate (μ.map e) C α := by
  let em : X ≃ᵐ Y := e.toHomeomorph.toMeasurableEquiv
  have he_emb : MeasurableEmbedding e := em.measurableEmbedding
  have _ : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_emb.measurable.aemeasurable).mpr inferInstance
  have hμY : TauCeti.HasFiniteMoment 2 (μ.map e) := by
    change TauCeti.HasFiniteMoment 2 (μ.map em)
    exact (TauCeti.hasFiniteMoment_map_iff (p := 2) (e := em) e.isometry).mpr hμ
  rw [hasEmpiricalW2Rate_iff]
  refine ⟨hRate.pos_const, hRate.pos_exp, fun N _ ↦ ?_⟩
  let Φ : (Fin N → X) → (Fin N → Y) := fun w i ↦ e (w i)
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun i ↦ he_emb.measurable.comp (measurable_pi_apply i)
  have hpi : (Measure.pi fun _ : Fin N ↦ μ.map e) = (Measure.pi fun _ : Fin N ↦ μ).map Φ := by
    rw [← Measure.pi_map_pi fun _ ↦ he_emb.measurable.aemeasurable]
  have hcont := continuous_wasserstein2Sq_sampleEmpiricalMeasure_right (μ.map e) hμY N
  rw [hpi, integral_map hΦ_meas.aemeasurable hcont.aestronglyMeasurable]
  have hcongr : (fun w : Fin N → X ↦
      wasserstein2Sq (μ.map e) (sampleEmpiricalMeasure (Φ w))) =
      fun w : Fin N → X ↦ wasserstein2Sq μ (sampleEmpiricalMeasure w) := by
    funext w
    have hmap : sampleEmpiricalMeasure (Φ w) = (sampleEmpiricalMeasure w).map e :=
      (map_sampleEmpiricalMeasure he_emb.measurable w).symm
    rw [hmap, wasserstein2Sq_def, wasserstein2Sq_def, wasserstein2Dist_def, wasserstein2Dist_def,
      TauCeti.wassersteinEDist_map_eq he_emb e.isometry μ (sampleEmpiricalMeasure w)]
  rw [hcongr]
  exact hRate.bound N

/-- Canonical linear isometric equivalence `LiftedSpace n d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + d))`
used to transfer box-quantization empirical `W₂²` rates onto `LiftedSpace n d`. -/
noncomputable def liftedEquivEuclidean (n d : ℕ) :
    LiftedSpace n d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + d)) where
  toFun z := WithLp.toLp 2 (fun k ↦ Sum.elim (fstLifted z) (sndLifted z) (finSumFinEquiv.symm k))
  invFun y := mkLifted
    (WithLp.toLp 2 (fun i ↦ y (finSumFinEquiv (Sum.inl i))))
    (WithLp.toLp 2 (fun j ↦ y (finSumFinEquiv (Sum.inr j))))
  map_add' z₁ z₂ := by
    ext k
    change Sum.elim (fstLifted (z₁ + z₂)) (sndLifted (z₁ + z₂)) (finSumFinEquiv.symm k) =
      Sum.elim (fstLifted z₁) (sndLifted z₁) (finSumFinEquiv.symm k) +
        Sum.elim (fstLifted z₂) (sndLifted z₂) (finSumFinEquiv.symm k)
    rcases finSumFinEquiv.symm k with i | j
    · simp [fstLifted_add]
    · simp [sndLifted_add]
  map_smul' c z := by
    ext k
    change Sum.elim (fstLifted (c • z)) (sndLifted (c • z)) (finSumFinEquiv.symm k) =
      c * Sum.elim (fstLifted z) (sndLifted z) (finSumFinEquiv.symm k)
    rcases finSumFinEquiv.symm k with i | j
    · simp [fstLifted_smul]
    · simp [sndLifted_smul]
  left_inv z := by
    ext i <;> simp
  right_inv y := by
    ext k
    simp only [fstLifted_mkLifted, sndLifted_mkLifted]
    rcases h : finSumFinEquiv.symm k with i | j
    · rw [finSumFinEquiv.symm_apply_eq.mp h]; rfl
    · rw [finSumFinEquiv.symm_apply_eq.mp h]; rfl
  norm_map' z := by
    have hsq : ‖WithLp.toLp 2 (fun k : Fin (n + d) ↦
        Sum.elim (fstLifted z) (sndLifted z) (finSumFinEquiv.symm k))‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, norm_sq_lifted, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      rw [← Fintype.sum_equiv finSumFinEquiv
        (fun s : Fin n ⊕ Fin d ↦ ‖Sum.elim (fstLifted z) (sndLifted z) s‖ ^ 2)
        (fun k : Fin (n + d) ↦ ‖Sum.elim (fstLifted z) (sndLifted z) (finSumFinEquiv.symm k)‖ ^ 2)
        (fun s ↦ by simp)]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    change ‖WithLp.toLp 2 (fun k : Fin (n + d) ↦
      Sum.elim (fstLifted z) (sndLifted z) (finSumFinEquiv.symm k))‖ = ‖z‖
    have h1 := Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (fun k : Fin (n + d) ↦
      Sum.elim (fstLifted z) (sndLifted z) (finSumFinEquiv.symm k))))
    have h2 := Real.sqrt_sq (norm_nonneg z)
    rw [← h1, ← h2, hsq]

/-! ### Dyadic box-quantization empirical `W₂²` rate under finite fourth moment -/

private noncomputable def clampCoord (R t : ℝ) : ℝ :=
  max (-R) (min R t)

private noncomputable def truncBox {k : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ clampCoord R (x j))

private lemma measurable_truncBox {k : ℕ} (R : ℝ) : Measurable (@truncBox k R) := by
  refine Continuous.measurable ?_
  rw [continuous_iff_continuousAt]
  intro x
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp
    (continuous_pi fun j ↦ continuous_const.max
      (continuous_const.min (PiLp.continuous_apply 2 _ j))).continuousAt

private lemma truncBox_mem_Icc {k : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin k))
    (j : Fin k) : truncBox R x j ∈ Set.Icc (-R) R := by
  simp only [truncBox, clampCoord, PiLp.toLp_apply, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma norm_sub_truncBox_sq_le {k : ℕ} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖x - truncBox R x‖ ^ 2 ≤ ‖x‖ ^ 4 / R ^ 2 := by
  by_cases hx : ‖x‖ ≤ R
  · have heq : truncBox R x = x := by
      ext j
      have hj : |x j| ≤ R := (PiLp.norm_apply_le x j).trans hx
      have h1 : -R ≤ x j := (abs_le.mp hj).1
      have h2 : x j ≤ R := (abs_le.mp hj).2
      simp only [truncBox, clampCoord, PiLp.toLp_apply, min_eq_right h2, max_eq_right h1]
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]
    positivity
  · have hRx : R < ‖x‖ := lt_of_not_ge hx
    have hcoord : ∀ j : Fin k, ‖x j - truncBox R x j‖ ≤ ‖x j‖ := fun j ↦ by
      simp only [truncBox, clampCoord, PiLp.toLp_apply, Real.norm_eq_abs]
      by_cases h1 : R ≤ x j
      · have h2 : -R ≤ R := by linarith
        rw [min_eq_left h1, max_eq_right h2, abs_of_nonneg (sub_nonneg.mpr h1),
          abs_of_nonneg (hR.le.trans h1)]
        linarith
      · have h1' : x j ≤ R := (not_le.mp h1).le
        rw [min_eq_right h1']
        by_cases h2 : -R ≤ x j
        · rw [max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
        · have h2' : x j ≤ -R := (not_le.mp h2).le
          rw [max_eq_left h2', abs_of_nonpos (sub_nonpos.mpr h2'),
            abs_of_nonpos (h2'.trans (by linarith))]
          linarith
    have hsq2 : ‖x - truncBox R x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2
    have h1 : 1 ≤ ‖x‖ ^ 2 / R ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR)]
      nlinarith [sq_nonneg (‖x‖ - R)]
    calc ‖x - truncBox R x‖ ^ 2 ≤ ‖x‖ ^ 2 := hsq2
      _ = ‖x‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖x‖ ^ 2 * (‖x‖ ^ 2 / R ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ‖x‖ ^ 4 / R ^ 2 := by ring

private noncomputable def quantBin (m : ℕ) [NeZero m] (R t : ℝ) : Fin m :=
  ⟨min (m - 1) (Nat.floor ((m : ℝ) * (t + R) / (2 * R))), by
    have hm : 0 < m := NeZero.pos m
    omega⟩

private lemma measurable_quantBin (m : ℕ) [NeZero m] (R : ℝ) : Measurable (quantBin m R) :=
  (Measurable.of_discrete (f := fun n : ℕ ↦
      (⟨min (m - 1) n, by have hm : 0 < m := NeZero.pos m; omega⟩ : Fin m))).comp
    ((((measurable_id.add measurable_const).const_mul (m : ℝ)).div_const (2 * R)).nat_floor)

private noncomputable def quantCenter (m : ℕ) (R : ℝ) (i : Fin m) : ℝ :=
  -R + (2 * ((i : ℕ) : ℝ) + 1) * R / (m : ℝ)

private lemma abs_sub_quantCenter_le {m : ℕ} [NeZero m] {R t : ℝ} (hR : 0 < R)
    (ht : t ∈ Set.Icc (-R) R) :
    |t - quantCenter m R (quantBin m R t)| ≤ R / (m : ℝ) := by
  have hm_pos_nat : 0 < m := NeZero.pos m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_nat
  let u : ℝ := (m : ℝ) * (t + R) / (2 * R)
  have hu0 : 0 ≤ u :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [ht.1])) (by positivity)
  have hu_le : u ≤ (m : ℝ) := by
    dsimp [u]; rw [div_le_iff₀ (by positivity)]; nlinarith [ht.2]
  by_cases hfl : Nat.floor u ≤ m - 1
  · have hbin : (quantBin m R t : ℕ) = Nat.floor u := by
      simp [quantBin, u, Nat.min_eq_right hfl]
    have hlo : ((Nat.floor u : ℕ) : ℝ) ≤ u := Nat.floor_le hu0
    have hhi : u < ((Nat.floor u : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one u
    have hlo' : (2 * ((Nat.floor u : ℕ) : ℝ)) * R / (m : ℝ) ≤ t + R := by
      dsimp [u] at hlo
      rw [le_div_iff₀ (by positivity)] at hlo
      rw [div_le_iff₀ hm_pos]
      nlinarith
    have hhi' : t + R ≤ (2 * ((Nat.floor u : ℕ) : ℝ) + 2) * R / (m : ℝ) := by
      dsimp [u] at hhi
      rw [div_lt_iff₀ (by positivity)] at hhi
      rw [le_div_iff₀ hm_pos]
      nlinarith
    rw [quantCenter, hbin, abs_le]
    have hdiv : ((2 * ((Nat.floor u : ℕ) : ℝ) + 1) * R) / (m : ℝ) =
        (2 * ((Nat.floor u : ℕ) : ℝ)) * R / (m : ℝ) + R / (m : ℝ) := by ring
    have hdiv2 : (2 * ((Nat.floor u : ℕ) : ℝ) + 2) * R / (m : ℝ) =
        ((2 * ((Nat.floor u : ℕ) : ℝ) + 1) * R) / (m : ℝ) + R / (m : ℝ) := by ring
    constructor <;> linarith
  · have hfl_gt : m - 1 < Nat.floor u := Nat.lt_of_not_le hfl
    have hfl_le : Nat.floor u ≤ m := Nat.floor_le_of_le hu_le
    have hfl_eq : Nat.floor u = m := by omega
    have hm_le_u : (m : ℝ) ≤ u := by rw [← hfl_eq]; exact Nat.floor_le hu0
    have hu_eq : u = (m : ℝ) := le_antisymm hu_le hm_le_u
    have ht_eq : t = R := by
      dsimp [u] at hu_eq
      rw [div_eq_iff (by positivity)] at hu_eq
      have : (m : ℝ) * (t + R) = (m : ℝ) * (2 * R) := by linarith
      have htR : t + R = 2 * R := mul_left_cancel₀ hm_pos.ne' this
      linarith
    have hbin : (quantBin m R t : ℕ) = m - 1 := by
      simp [quantBin, u, Nat.min_eq_left hfl_gt.le]
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm_pos_nat, Nat.cast_one]
    rw [quantCenter, hbin, ht_eq, hm_sub]
    have hcalc : R - (-R + (2 * ((m : ℝ) - 1) + 1) * R / (m : ℝ)) = R / (m : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    rw [hcalc, abs_of_nonneg (div_nonneg hR.le hm_pos.le)]

private lemma quantCenter_mem_Icc {m : ℕ} [NeZero m] {R : ℝ} (hR : 0 ≤ R) (i : Fin m) :
    quantCenter m R i ∈ Set.Icc (-R) R := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hi_nn : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hi_le : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  rw [quantCenter, Set.mem_Icc]
  constructor
  · have hpos : 0 ≤ (2 * ((i : ℕ) : ℝ) + 1) * R / (m : ℝ) := by positivity
    linarith
  · have hle : (2 * ((i : ℕ) : ℝ) + 1) * R / (m : ℝ) ≤ 2 * R := by
      rw [div_le_iff₀ hm_pos]; nlinarith
    linarith

private noncomputable def quantCell {k m : ℕ} [NeZero m] (R : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : Fin k → Fin m :=
  fun j ↦ quantBin m R (truncBox R x j)

private noncomputable def quantRep {k m : ℕ} (R : ℝ) (idx : Fin k → Fin m) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ quantCenter m R (idx j))

private lemma dist_quantRep_le {k m : ℕ} [NeZero m] {R : ℝ} (hR : 0 ≤ R)
    (s t : Fin k → Fin m) :
    dist (quantRep R s) (quantRep R t) ≤ 2 * √(k : ℝ) * R := by
  have hsq : ‖quantRep R s - quantRep R t‖ ^ 2 ≤ (2 * √(k : ℝ) * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ j : Fin k, ‖(quantRep R s - quantRep R t) j‖ ^ 2 ≤ (2 * R) ^ 2 := fun j ↦ by
      have hs := quantCenter_mem_Icc hR (s j)
      have ht := quantCenter_mem_Icc hR (t j)
      have habs : |quantCenter m R (s j) - quantCenter m R (t j)| ≤ 2 * R :=
        abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      change ‖quantCenter m R (s j) - quantCenter m R (t j)‖ ^ 2 ≤ (2 * R) ^ 2
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (quantCenter m R (s j) - quantCenter m R (t j))]
    calc ∑ j : Fin k, ‖(quantRep R s - quantRep R t) j‖ ^ 2
        ≤ ∑ _j : Fin k, (2 * R) ^ 2 := Finset.sum_le_sum fun j _ ↦ hpt j
      _ = (k : ℝ) * (2 * R) ^ 2 := by simp
      _ = (2 * √(k : ℝ) * R) ^ 2 := by
          conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          ring
  rw [dist_eq_norm]
  have hrhs : 0 ≤ 2 * √(k : ℝ) * R := by positivity
  nlinarith [norm_nonneg (quantRep R s - quantRep R t)]

private lemma discreteMeasure_of_isProbabilityMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] :
    P = discreteMeasure id (fun s : ι ↦ P.real {s}) := by
  classical
  refine Measure.ext fun A hA ↦ ?_
  have hA_eq : A = ⋃ s ∈ A.toFinite.toFinset, ({s} : Set ι) := by ext x; simp
  have hP_A : P A = ∑ s ∈ A.toFinite.toFinset, P {s} := by
    conv_lhs => rw [hA_eq]
    refine measure_biUnion_finset ?_ (fun _ _ ↦ measurableSet_singleton _)
    intro s _ t _ hst
    exact Set.disjoint_singleton.mpr hst
  have hP_coe : ∀ s : ι, ENNReal.ofReal (P.real {s}) = P {s} := fun s ↦ by
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P {s})]
  have hD_A : discreteMeasure id (fun s : ι ↦ P.real {s}) A =
      ∑ s ∈ A.toFinite.toFinset, P {s} := by
    rw [discreteMeasure_def, sum_apply]
    simp only [id_eq, smul_apply, smul_eq_mul, hP_coe, Measure.dirac_apply' _ hA]
    have hcongr : (∑ s : ι, P {s} * A.indicator 1 s) =
        ∑ s ∈ Finset.univ.filter (fun s ↦ s ∈ A), P {s} := by
      calc ∑ s : ι, P {s} * A.indicator 1 s
          = ∑ s : ι, if s ∈ A then P {s} else 0 := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              by_cases hs : s ∈ A <;> simp [hs]
        _ = ∑ s ∈ Finset.univ.filter (fun s ↦ s ∈ A), P {s} :=
            (Finset.sum_filter _ _).symm
    rw [hcongr]
    have hfilt : Finset.univ.filter (fun s ↦ s ∈ A) = A.toFinite.toFinset := by
      ext s; simp
    rw [hfilt]
  rw [hP_A, hD_A]

/-- Constructive `(A4)` empirical `W₂²` convergence rate `O(N^{-2 / (4k + 12)})` for any
probability measure on `EuclideanSpace ℝ (Fin k)` having finite fourth moment (`MemLp id 4 μ`),
proved via `N`-dependent truncated box quantization and `hasEmpiricalW2Rate_discreteMeasure`. -/
theorem hasEmpiricalW2Rate_of_memLp_four {k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsProbabilityMeasure μ] (h4 : MemLp id 4 μ) :
    HasEmpiricalW2Rate μ
      (12 * (∫ x : EuclideanSpace ℝ (Fin k), ‖x‖ ^ 4 ∂μ) + 60 * (k : ℝ) + 3 + 1)
      (4 * (k : ℝ) + 12) := by
  classical
  have h4_int : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 4) μ := by
    simpa using h4.integrable_norm_rpow (by norm_num) (by norm_num)
  set M4 : ℝ := ∫ x : EuclideanSpace ℝ (Fin k), ‖x‖ ^ 4 ∂μ
  have hM4_nn : 0 ≤ M4 := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ := by
    have h2 : MemLp id 2 μ := h4.mono_exponent (by norm_num)
    exact TauCeti.hasFiniteMoment_def.mpr ⟨0,
      (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id
        (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).mpr h2⟩
  let a : ℝ := 4 * (k : ℝ) + 12
  have ha_ge : (12 : ℝ) ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha_pos : 0 < a := by linarith
  rw [hasEmpiricalW2Rate_iff]
  refine ⟨by positivity, ha_pos, fun N _ ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hzero : ∀ z : Fin N → EuclideanSpace ℝ (Fin 0),
        wasserstein2Sq μ (sampleEmpiricalMeasure z) = 0 := fun z ↦ by
      have heq : sampleEmpiricalMeasure z = μ := by
        refine Measure.ext fun s hs ↦ ?_
        by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ s
        · have hs_univ : s = Set.univ := by
            ext x; simp [Subsingleton.elim x (0 : EuclideanSpace ℝ (Fin 0)), h0]
          simp [hs_univ]
        · have hs_empty : s = ∅ := by
            ext x; simp [Subsingleton.elim x (0 : EuclideanSpace ℝ (Fin 0)), h0]
          simp [hs_empty]
      rw [heq, wasserstein2Sq_def, wasserstein2Dist_def,
        TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable]
      simp
    simp only [hzero, integral_zero]
    positivity
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hN_pos_nat : 0 < N := NeZero.pos N
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos_nat
    have hN_pos : (0 : ℝ) < N := by linarith
    let R : ℝ := (N : ℝ) ^ (1 / a)
    have hR_ge1 : 1 ≤ R := Real.one_le_rpow hN_ge1 (by positivity)
    have hR_pos : 0 < R := by linarith
    let u_m : ℝ := (N : ℝ) ^ (2 / a)
    have hum_ge1 : 1 ≤ u_m := Real.one_le_rpow hN_ge1 (by positivity)
    let m : ℕ := Nat.floor u_m
    have hm_ge1 : 1 ≤ m := (Nat.one_le_floor_iff u_m).mpr hum_ge1
    have _ : NeZero m := ⟨by omega⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_ge1
    have hm_le : (m : ℝ) ≤ u_m := Nat.floor_le (by linarith)
    have hu_lt_2m : u_m < 2 * (m : ℝ) := by
      have h1 : u_m < (m : ℝ) + 1 := Nat.lt_floor_add_one u_m
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      linarith
    let φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
      fun x ↦ quantRep R (quantCell (m := m) R x)
    have hcell_meas : Measurable (quantCell (k := k) (m := m) R) :=
      Measurable.of_eval fun j ↦
        (measurable_quantBin m R).comp
          ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).measurable.comp (measurable_truncBox R))
    have hrep_meas : Measurable (quantRep (k := k) (m := m) R) := Measurable.of_discrete
    have hφ_meas : Measurable φ := hrep_meas.comp hcell_meas
    let P_ι : Measure (Fin k → Fin m) := μ.map (quantCell (m := m) R)
    have _ : IsProbabilityMeasure P_ι :=
      (Measure.isProbabilityMeasure_map_iff hcell_meas.aemeasurable).mpr inferInstance
    let w : (Fin k → Fin m) → ℝ := fun idx ↦ P_ι.real {idx}
    have hw_nn : ∀ idx, 0 ≤ w idx := fun _ ↦ measureReal_nonneg
    have hw_sum : ∑ idx : Fin k → Fin m, w idx = 1 := by
      have hP_eq := discreteMeasure_of_isProbabilityMeasure P_ι
      have h1 : (discreteMeasure id w) Set.univ = 1 := by
        rw [← hP_eq]; exact measure_univ
      rw [discreteMeasure_def, sum_apply] at h1
      simp only [id_eq, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one] at h1
      have hsum : ENNReal.ofReal (∑ idx : Fin k → Fin m, w idx) = 1 := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun idx _ ↦ hw_nn idx)]
        exact h1
      have hnn : 0 ≤ ∑ idx : Fin k → Fin m, w idx := Finset.sum_nonneg fun idx _ ↦ hw_nn idx
      simpa [hnn] using congrArg ENNReal.toReal hsum
    let ν_m : Measure (EuclideanSpace ℝ (Fin k)) := μ.map φ
    have _ : IsProbabilityMeasure ν_m :=
      (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
    have hνm_eq : ν_m = discreteMeasure (quantRep R) w := by
      have hcomp : ν_m = P_ι.map (quantRep R) := by
        dsimp [ν_m, P_ι, φ]
        exact (Measure.map_map hrep_meas hcell_meas).symm
      rw [hcomp, discreteMeasure_of_isProbabilityMeasure P_ι, map_discreteMeasure hrep_meas]
      rfl
    have hνm_mom : TauCeti.HasFiniteMoment 2 ν_m := by
      rw [hνm_eq]; exact hasFiniteMoment_discreteMeasure
    have hdist_sq : ∀ x : EuclideanSpace ℝ (Fin k),
        dist x (φ x) ^ 2 ≤ 2 * (‖x‖ ^ 4 / R ^ 2) + 2 * (k : ℝ) * (R / (m : ℝ)) ^ 2 := by
      intro x
      rw [dist_eq_norm]
      have htri : ‖x - φ x‖ ≤ ‖x - truncBox R x‖ + ‖truncBox R x - φ x‖ := by
        calc ‖x - φ x‖ = ‖(x - truncBox R x) + (truncBox R x - φ x)‖ := by abel_nf
          _ ≤ ‖x - truncBox R x‖ + ‖truncBox R x - φ x‖ := norm_add_le _ _
      have hsq : ‖x - φ x‖ ^ 2 ≤ 2 * ‖x - truncBox R x‖ ^ 2 + 2 * ‖truncBox R x - φ x‖ ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖x - truncBox R x‖ - ‖truncBox R x - φ x‖)]
      have h1 := norm_sub_truncBox_sq_le hR_pos x
      have h2 : ‖truncBox R x - φ x‖ ^ 2 ≤ (k : ℝ) * (R / (m : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hpt : ∀ j : Fin k, ‖(truncBox R x - φ x) j‖ ^ 2 ≤ (R / (m : ℝ)) ^ 2 := fun j ↦ by
          change |truncBox R x j - quantCenter m R (quantBin m R (truncBox R x j))| ^ 2 ≤
            (R / (m : ℝ)) ^ 2
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_sub_quantCenter_le hR_pos (truncBox_mem_Icc hR_pos.le x j)) 2
        calc ∑ j : Fin k, ‖(truncBox R x - φ x) j‖ ^ 2
            ≤ ∑ _j : Fin k, (R / (m : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ hpt j
          _ = (k : ℝ) * (R / (m : ℝ)) ^ 2 := by simp
      linarith
    have hdist_int : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ dist x (φ x) ^ 2) μ := by
      have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) ↦ dist x (φ x) ^ 2) μ :=
        ((measurable_id.dist hφ_meas).pow_const 2).aestronglyMeasurable
      have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
          2 * (‖x‖ ^ 4 / R ^ 2) + 2 * (k : ℝ) * (R / (m : ℝ)) ^ 2) μ :=
        ((h4_int.div_const (R ^ 2)).const_mul 2).add (integrable_const _)
      refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hdist_sq x
    have hquant_int : ∫ x : EuclideanSpace ℝ (Fin k), dist x (φ x) ^ 2 ∂μ ≤
        (2 * M4 + 8 * (k : ℝ)) * (N : ℝ) ^ (-2 / a) := by
      have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
          2 * (‖x‖ ^ 4 / R ^ 2) + 2 * (k : ℝ) * (R / (m : ℝ)) ^ 2) μ :=
        ((h4_int.div_const (R ^ 2)).const_mul 2).add (integrable_const _)
      have hmono : ∫ x, dist x (φ x) ^ 2 ∂μ ≤
          ∫ x, (2 * (‖x‖ ^ 4 / R ^ 2) + 2 * (k : ℝ) * (R / (m : ℝ)) ^ 2) ∂μ :=
        integral_mono_ae hdist_int hdom (.of_forall hdist_sq)
      have heq_rhs : ∫ x : EuclideanSpace ℝ (Fin k),
          (2 * (‖x‖ ^ 4 / R ^ 2) + 2 * (k : ℝ) * (R / (m : ℝ)) ^ 2) ∂μ =
          2 * (M4 / R ^ 2) + 2 * (k : ℝ) * (R / (m : ℝ)) ^ 2 := by
        rw [integral_add ((h4_int.div_const (R ^ 2)).const_mul 2) (integrable_const _),
          integral_const_mul, integral_div, integral_const, probReal_univ, one_smul]
      have hR_inv : (R ^ 2)⁻¹ = (N : ℝ) ^ (-2 / a) := by
        dsimp [R]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
        ring_nf
      have hm_inv : (R / (m : ℝ)) ^ 2 ≤ 4 * (N : ℝ) ^ (-2 / a) := by
        have hm_inv1 : R / (m : ℝ) ≤ 2 * (N : ℝ) ^ (-1 / a) := by
          have h1 : (m : ℝ)⁻¹ ≤ 2 * u_m⁻¹ := by
            rw [inv_le_iff_one_le_mul₀ hm_pos]
            have h2 : u_m⁻¹ * u_m = 1 := inv_mul_cancel₀ (by linarith)
            nlinarith [hu_lt_2m]
          have h3 : u_m⁻¹ = (N : ℝ) ^ (-2 / a) := by
            dsimp [u_m]; rw [← Real.rpow_neg hN_pos.le]; ring_nf
          have h4 : R * u_m⁻¹ = (N : ℝ) ^ (-1 / a) := by
            rw [h3]; dsimp [R]
            rw [← Real.rpow_add hN_pos]; ring_nf
          calc R / (m : ℝ) = R * (m : ℝ)⁻¹ := div_eq_mul_inv _ _
            _ ≤ R * (2 * u_m⁻¹) := by gcongr
            _ = 2 * (R * u_m⁻¹) := by ring
            _ = 2 * (N : ℝ) ^ (-1 / a) := by rw [h4]
        calc (R / (m : ℝ)) ^ 2 ≤ (2 * (N : ℝ) ^ (-1 / a)) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg hR_pos.le hm_pos.le) hm_inv1 2
          _ = 4 * ((N : ℝ) ^ (-1 / a)) ^ 2 := by ring
          _ = 4 * (N : ℝ) ^ (-2 / a) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; ring_nf
      calc ∫ x, dist x (φ x) ^ 2 ∂μ
          ≤ 2 * (M4 / R ^ 2) + 2 * (k : ℝ) * (R / (m : ℝ)) ^ 2 := hmono.trans_eq heq_rhs
        _ = 2 * M4 * (R ^ 2)⁻¹ + 2 * (k : ℝ) * (R / (m : ℝ)) ^ 2 := by ring
        _ ≤ 2 * M4 * (N : ℝ) ^ (-2 / a) + 2 * (k : ℝ) * (4 * (N : ℝ) ^ (-2 / a)) := by
            rw [hR_inv]; gcongr
        _ = (2 * M4 + 8 * (k : ℝ)) * (N : ℝ) ^ (-2 / a) := by ring
    have hW1 : wasserstein2Sq μ ν_m ≤ (2 * M4 + 8 * (k : ℝ)) * (N : ℝ) ^ (-2 / a) := by
      let π_φ : Measure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
        μ.map (fun x ↦ (x, φ x))
      have hid_φ : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ (x, φ x)) :=
        measurable_id.prodMk hφ_meas
      have hπ_coup : TauCeti.IsCoupling π_φ μ ν_m := by
        dsimp only [π_φ]
        refine ⟨?_, ?_⟩
        · rw [Measure.fst, Measure.map_map measurable_fst hid_φ]
          change μ.map id = μ
          exact Measure.map_id
        · rw [Measure.snd, Measure.map_map measurable_snd hid_φ]
          rfl
      have hcont_dist2 : Continuous
          (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ dist p.1 p.2 ^ 2) :=
        (continuous_fst.dist continuous_snd).pow 2
      have hπ_int : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
          dist p.1 p.2 ^ 2) π_φ :=
        (integrable_map_measure hcont_dist2.aestronglyMeasurable hid_φ.aemeasurable).mpr hdist_int
      have hle := wasserstein2Sq_le_integral_of_isCoupling hπ_coup hπ_int
      dsimp only [π_φ] at hle
      rw [integral_map hid_φ.aemeasurable hcont_dist2.aestronglyMeasurable] at hle
      exact hle.trans hquant_int
    let Φ_N : (Fin N → EuclideanSpace ℝ (Fin k)) → (Fin N → EuclideanSpace ℝ (Fin k)) :=
      fun z i ↦ φ (z i)
    have hΦ_meas : Measurable Φ_N :=
      Measurable.of_eval fun i ↦ hφ_meas.comp (measurable_pi_apply i)
    have hpi_map : (Measure.pi fun _ : Fin N ↦ ν_m) = (Measure.pi fun _ : Fin N ↦ μ).map Φ_N := by
      rw [← Measure.pi_map_pi fun _ ↦ hφ_meas.aemeasurable]
    have hrate_disc := hasEmpiricalW2Rate_discreteMeasure (x := quantRep (k := k) (m := m) R)
      hw_nn hw_sum (D := 2 * √(k : ℝ) * R) (fun s t ↦ dist_quantRep_le hR_pos.le s t)
    have hW2_raw : ∫ z : Fin N → EuclideanSpace ℝ (Fin k),
        wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z)) ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        ((Fintype.card (Fin k → Fin m) : ℝ) * (2 * √(k : ℝ) * R) ^ 2 + 1) *
          (N : ℝ) ^ (-2 / (4 : ℝ)) := by
      have hbound := hrate_disc.bound N
      rw [← hνm_eq, hpi_map, integral_map hΦ_meas.aemeasurable
        (continuous_wasserstein2Sq_sampleEmpiricalMeasure_right ν_m hνm_mom N).aestronglyMeasurable]
        at hbound
      exact hbound
    have hW2 : ∫ z : Fin N → EuclideanSpace ℝ (Fin k),
        wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z)) ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        (4 * (k : ℝ) + 1) * (N : ℝ) ^ (-2 / a) := by
      have hcard : (Fintype.card (Fin k → Fin m) : ℝ) = (m : ℝ) ^ k := by
        simp [Fintype.card_fin]
      have hm_pow : (m : ℝ) ^ k ≤ (N : ℝ) ^ ((2 * (k : ℝ)) / a) := by
        calc (m : ℝ) ^ k ≤ u_m ^ k := pow_le_pow_left₀ hm_pos.le hm_le k
          _ = ((N : ℝ) ^ (2 / a)) ^ (k : ℝ) := by rw [Real.rpow_natCast]
          _ = (N : ℝ) ^ ((2 * (k : ℝ)) / a) := by
              rw [← Real.rpow_mul hN_pos.le]; ring_nf
      have hD2 : (2 * √(k : ℝ) * R) ^ 2 = 4 * (k : ℝ) * (N : ℝ) ^ (2 / a) := by
        dsimp [R]
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k),
          ← Real.rpow_natCast ((N : ℝ) ^ (1 / a)) 2, ← Real.rpow_mul hN_pos.le]
        ring_nf
      have hN_half : (N : ℝ) ^ (-2 / (4 : ℝ)) = (N : ℝ) ^ (-1 / 2 : ℝ) := by
        congr 1; norm_num
      have hexp1 : (2 * (k : ℝ)) / a + 2 / a + (-1 / 2 : ℝ) ≤ -2 / a := by
        dsimp [a]
        have hpos : 0 < 4 * (k : ℝ) + 12 := by positivity
        rw [← sub_nonpos]
        field_simp [hpos.ne']
        nlinarith
      have hterm1 : (m : ℝ) ^ k * (4 * (k : ℝ) * (N : ℝ) ^ (2 / a)) * (N : ℝ) ^ (-1 / 2 : ℝ) ≤
          4 * (k : ℝ) * (N : ℝ) ^ (-2 / a) := by
        have hpow_le : (N : ℝ) ^ ((2 * (k : ℝ)) / a) * (N : ℝ) ^ (2 / a) * (N : ℝ) ^ (-1 / 2 : ℝ) ≤
            (N : ℝ) ^ (-2 / a) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp1
        calc (m : ℝ) ^ k * (4 * (k : ℝ) * (N : ℝ) ^ (2 / a)) * (N : ℝ) ^ (-1 / 2 : ℝ)
            ≤ (N : ℝ) ^ ((2 * (k : ℝ)) / a) * (4 * (k : ℝ) * (N : ℝ) ^ (2 / a)) *
                (N : ℝ) ^ (-1 / 2 : ℝ) := by gcongr
          _ = 4 * (k : ℝ) * ((N : ℝ) ^ ((2 * (k : ℝ)) / a) * (N : ℝ) ^ (2 / a) *
                (N : ℝ) ^ (-1 / 2 : ℝ)) := by ring
          _ ≤ 4 * (k : ℝ) * (N : ℝ) ^ (-2 / a) := by gcongr
      have hterm2 : (N : ℝ) ^ (-1 / 2 : ℝ) ≤ (N : ℝ) ^ (-2 / a) := by
        refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ ha_pos (by norm_num)]
        linarith
      calc ∫ z, wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z)) ∂(Measure.pi fun _ ↦ μ)
          ≤ ((m : ℝ) ^ k * (4 * (k : ℝ) * (N : ℝ) ^ (2 / a)) + 1) * (N : ℝ) ^ (-1 / 2 : ℝ) := by
              simpa only [hcard, hD2, hN_half] using hW2_raw
        _ = (m : ℝ) ^ k * (4 * (k : ℝ) * (N : ℝ) ^ (2 / a)) * (N : ℝ) ^ (-1 / 2 : ℝ) +
              (N : ℝ) ^ (-1 / 2 : ℝ) := by ring
        _ ≤ 4 * (k : ℝ) * (N : ℝ) ^ (-2 / a) + (N : ℝ) ^ (-2 / a) := add_le_add hterm1 hterm2
        _ = (4 * (k : ℝ) + 1) * (N : ℝ) ^ (-2 / a) := by ring
    let μN : Measure (Fin N → EuclideanSpace ℝ (Fin k)) := Measure.pi fun _ : Fin N ↦ μ
    have hW3_pt : ∀ z : Fin N → EuclideanSpace ℝ (Fin k),
        wasserstein2Sq (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z) ≤
          (N : ℝ)⁻¹ * ∑ i : Fin N, dist (z i) (φ (z i)) ^ 2 := fun z ↦ by
      have h := wasserstein2Sq_sampleEmpiricalMeasure_le_avg (Φ_N z) z
      simpa only [Φ_N, dist_comm (φ (z _)) (z _)] using h
    have h_ev : ∀ i : Fin N,
        Integrable (fun z : Fin N → EuclideanSpace ℝ (Fin k) ↦ dist (z i) (φ (z i)) ^ 2) μN :=
      fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μ) i).integrable_comp_of_integrable
        hdist_int
    have hsum_int : Integrable (fun z : Fin N → EuclideanSpace ℝ (Fin k) ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N, dist (z i) (φ (z i)) ^ 2) μN :=
      Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ h_ev i) _
    have hW3_meas : Integrable (fun z : Fin N → EuclideanSpace ℝ (Fin k) ↦
        wasserstein2Sq (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z)) μN := by
      have h_ae : AEStronglyMeasurable (fun z : Fin N → EuclideanSpace ℝ (Fin k) ↦
          wasserstein2Sq (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z)) μN :=
        (continuous_wasserstein2Sq_sampleEmpiricalMeasure_prod N
          N).aestronglyMeasurable.comp_aemeasurable
          (hΦ_meas.aemeasurable.prodMk aemeasurable_id)
      refine hsum_int.mono' h_ae (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (wasserstein2Sq_nonneg _ _)]
      exact hW3_pt z
    have hW3 : ∫ z : Fin N → EuclideanSpace ℝ (Fin k),
        wasserstein2Sq (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z) ∂μN ≤
        (2 * M4 + 8 * (k : ℝ)) * (N : ℝ) ^ (-2 / a) := by
      have hmono := integral_mono_ae hW3_meas hsum_int (.of_forall hW3_pt)
      have heval : ∫ z : Fin N → EuclideanSpace ℝ (Fin k),
          (N : ℝ)⁻¹ * ∑ i : Fin N, dist (z i) (φ (z i)) ^ 2 ∂μN =
          ∫ x : EuclideanSpace ℝ (Fin k), dist x (φ x) ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ h_ev i]
        have hterm : ∀ i : Fin N, ∫ z : Fin N → EuclideanSpace ℝ (Fin k),
            dist (z i) (φ (z i)) ^ 2 ∂μN = ∫ x, dist x (φ x) ^ 2 ∂μ := fun i ↦
          (measurePreserving_eval (fun _ : Fin N ↦ μ) i).hasLaw.integral_comp
            hdist_int.aestronglyMeasurable
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      exact hmono.trans (heval.symm ▸ hquant_int)
    have htri_pt : ∀ z : Fin N → EuclideanSpace ℝ (Fin k),
        wasserstein2Sq μ (sampleEmpiricalMeasure z) ≤
          3 * wasserstein2Sq μ ν_m +
            3 * wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z)) +
            3 * wasserstein2Sq (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z) :=
      fun z ↦ by
        have ht1 := wasserstein2Dist_triangle hμ_mom hνm_mom
          (hasFiniteMoment_sampleEmpiricalMeasure z)
        have ht2 := wasserstein2Dist_triangle hνm_mom
          (hasFiniteMoment_sampleEmpiricalMeasure (Φ_N z))
          (hasFiniteMoment_sampleEmpiricalMeasure z)
        have htri : wasserstein2Dist μ (sampleEmpiricalMeasure z) ≤
            wasserstein2Dist μ ν_m +
              wasserstein2Dist ν_m (sampleEmpiricalMeasure (Φ_N z)) +
              wasserstein2Dist (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z) := by
          linarith
        have hsq : wasserstein2Dist μ (sampleEmpiricalMeasure z) ^ 2 ≤
            (wasserstein2Dist μ ν_m +
              wasserstein2Dist ν_m (sampleEmpiricalMeasure (Φ_N z)) +
              wasserstein2Dist (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z)) ^ 2 :=
          pow_le_pow_left₀ (wasserstein2Dist_nonneg _ _) htri 2
        let w₁ := wasserstein2Dist μ ν_m
        let w₂ := wasserstein2Dist ν_m (sampleEmpiricalMeasure (Φ_N z))
        let w₃ := wasserstein2Dist (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z)
        have hthree : (w₁ + w₂ + w₃) ^ 2 ≤ 3 * (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) := by
          nlinarith [sq_nonneg (w₁ - w₂), sq_nonneg (w₁ - w₃), sq_nonneg (w₂ - w₃)]
        rw [wasserstein2Sq_def, wasserstein2Sq_def, wasserstein2Sq_def, wasserstein2Sq_def]
        linarith
    have hLHS_int := integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi hμ_mom N
    have hW2_int : Integrable (fun z : Fin N → EuclideanSpace ℝ (Fin k) ↦
        wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z))) μN := by
      have hpi_int := integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi hνm_mom N
      rw [hpi_map] at hpi_int
      exact (integrable_map_measure
        (continuous_wasserstein2Sq_sampleEmpiricalMeasure_right ν_m hνm_mom
          N).aestronglyMeasurable hΦ_meas.aemeasurable).mp hpi_int
    have hW_const : Integrable (fun _ : Fin N → EuclideanSpace ℝ (Fin k) ↦
        3 * wasserstein2Sq μ ν_m) μN := integrable_const _
    have hW2_scaled : Integrable (fun z : Fin N → EuclideanSpace ℝ (Fin k) ↦
        3 * wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z))) μN := hW2_int.const_mul 3
    have hW3_scaled : Integrable (fun z : Fin N → EuclideanSpace ℝ (Fin k) ↦
        3 * wasserstein2Sq (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z)) μN :=
      hW3_meas.const_mul 3
    have hW_12 : Integrable (fun z : Fin N → EuclideanSpace ℝ (Fin k) ↦
        3 * wasserstein2Sq μ ν_m +
          3 * wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z))) μN :=
      hW_const.add hW2_scaled
    have hRHS_int : Integrable (fun z : Fin N → EuclideanSpace ℝ (Fin k) ↦
        3 * wasserstein2Sq μ ν_m +
          3 * wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z)) +
          3 * wasserstein2Sq (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z)) μN :=
      hW_12.add hW3_scaled
    have hfinal_mono := integral_mono_ae hLHS_int hRHS_int (.of_forall htri_pt)
    have hRHS_eq : ∫ z : Fin N → EuclideanSpace ℝ (Fin k),
        (3 * wasserstein2Sq μ ν_m +
          3 * wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z)) +
          3 * wasserstein2Sq (sampleEmpiricalMeasure (Φ_N z)) (sampleEmpiricalMeasure z)) ∂μN =
        3 * wasserstein2Sq μ ν_m +
          3 * (∫ z, wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z)) ∂μN) +
          3 * (∫ z, wasserstein2Sq (sampleEmpiricalMeasure (Φ_N z))
            (sampleEmpiricalMeasure z) ∂μN) := by
      rw [integral_add hW_12 hW3_scaled, integral_add hW_const hW2_scaled,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    calc ∫ z : Fin N → EuclideanSpace ℝ (Fin k),
          wasserstein2Sq μ (sampleEmpiricalMeasure z) ∂μN
        ≤ 3 * wasserstein2Sq μ ν_m +
            3 * (∫ z, wasserstein2Sq ν_m (sampleEmpiricalMeasure (Φ_N z)) ∂μN) +
            3 * (∫ z, wasserstein2Sq (sampleEmpiricalMeasure (Φ_N z))
              (sampleEmpiricalMeasure z) ∂μN) := hfinal_mono.trans_eq hRHS_eq
      _ ≤ 3 * ((2 * M4 + 8 * (k : ℝ)) * (N : ℝ) ^ (-2 / a)) +
            3 * ((4 * (k : ℝ) + 1) * (N : ℝ) ^ (-2 / a)) +
            3 * ((2 * M4 + 8 * (k : ℝ)) * (N : ℝ) ^ (-2 / a)) := by gcongr
      _ = (12 * M4 + 60 * (k : ℝ) + 3) * (N : ℝ) ^ (-2 / a) := by ring
      _ ≤ (12 * M4 + 60 * (k : ℝ) + 3 + 1) * (N : ℝ) ^ (-2 / a) := by
          have hpow_nn : 0 ≤ (N : ℝ) ^ (-2 / a) := Real.rpow_nonneg hN_pos.le _
          linarith

/-! ### `(A4)` existence corollaries for spherical-lifted bounded laws and Gaussian laws -/

/-- Any probability measure `ρ` supported a.s. in `unitCube n`, paired with the spherical label
distribution `uniformSphereMeasure (LabelSpace d)`, satisfies `(A4)` (`HasEmpiricalW2Rate`). -/
theorem exists_hasEmpiricalW2Rate_pairedInputLaw_unitCube_uniformSphere {n d : ℕ}
    [Nontrivial (LabelSpace d)] {ρ : Measure (StateSpace n)} [IsProbabilityMeasure ρ]
    (hρ_cube : ∀ᵐ x ∂ρ, x ∈ unitCube n) :
    ∃ cIn αIn : ℝ, HasEmpiricalW2Rate
      (pairedInputLaw ρ ((TauCeti.Probability.uniformSphereMeasure (LabelSpace d)).map Subtype.val))
      cIn αIn := by
  let ν : Measure (LabelSpace d) :=
    (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)).map Subtype.val
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.measurable.aemeasurable).mpr
      inferInstance
  let η : Measure (LiftedSpace n d) := pairedInputLaw ρ ν
  have _ : IsProbabilityMeasure η := isProbabilityMeasure_pairedInputLaw ρ ν
  have hρ_mom : TauCeti.HasFiniteMoment 2 ρ :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : StateSpace n)
      ((Metric.isBounded_iff_subset_closedBall (0 : StateSpace n)).mpr ⟨√(n : ℝ), fun x hx ↦ by
        simpa [dist_zero_right] using norm_sub_le_sqrt_of_mem_unitCube hx (zero_mem_unitCube n)⟩)
      hρ_cube
  have hν_ae : ∀ᵐ ξ ∂ν, ‖ξ‖ ≤ 1 := by
    rw [eventually_iff, MeasureTheory.mem_ae_iff]
    rw [Measure.map_apply continuous_subtype_val.measurable (isClosed_le continuous_norm
      continuous_const).measurableSet.compl]
    have hemp : (Subtype.val : Metric.sphere (0 : LabelSpace d) 1 → LabelSpace d) ⁻¹'
        {ξ : LabelSpace d | ‖ξ‖ ≤ 1}ᶜ = ∅ := by
      ext u; simp
    simp [hemp]
  have hν_mom : TauCeti.HasFiniteMoment 2 ν :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : LabelSpace d)
      (Metric.isBounded_closedBall (x := (0 : LabelSpace d)) (r := 1))
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hν_ae)
  have hη_mom : TauCeti.HasFiniteMoment 2 η := hasFiniteMoment_pairedInputLaw hρ_mom hν_mom
  let e : LiftedSpace n d ≃ᵢ EuclideanSpace ℝ (Fin (n + d)) :=
    (liftedEquivEuclidean n d).toIsometryEquiv
  let em : LiftedSpace n d ≃ᵐ EuclideanSpace ℝ (Fin (n + d)) :=
    e.toHomeomorph.toMeasurableEquiv
  have he_emb : MeasurableEmbedding e := em.measurableEmbedding
  have _ : IsProbabilityMeasure (η.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_emb.measurable.aemeasurable).mpr inferInstance
  have hη_bound : ∀ᵐ z ∂η, ‖z‖ ≤ √((n : ℝ) + 1) := by
    have hfst : ∀ᵐ z ∂η, fstLifted z ∈ unitCube n := by
      rw [ae_iff]
      change η (fstLifted ⁻¹' (unitCube n)ᶜ) = 0
      rw [← Measure.map_apply measurable_fstLifted (isClosed_unitCube n).measurableSet.compl,
        map_fstLifted_pairedInputLaw]
      exact ae_iff.mp hρ_cube
    have hsnd : ∀ᵐ z ∂η, ‖sndLifted z‖ ≤ 1 := by
      rw [ae_iff]
      change η (sndLifted ⁻¹' {ξ : LabelSpace d | ‖ξ‖ ≤ 1}ᶜ) = 0
      rw [← Measure.map_apply measurable_sndLifted
        (isClosed_le continuous_norm continuous_const).measurableSet.compl,
        map_sndLifted_pairedInputLaw]
      exact ae_iff.mp hν_ae
    filter_upwards [hfst, hsnd] with z hz₁ hz₂
    have hfst_norm : ‖fstLifted z‖ ≤ √(n : ℝ) := by
      simpa using norm_sub_le_sqrt_of_mem_unitCube hz₁ (zero_mem_unitCube n)
    have hsq : ‖z‖ ^ 2 ≤ (n : ℝ) + 1 := by
      rw [norm_sq_lifted]
      have h1 : ‖fstLifted z‖ ^ 2 ≤ (n : ℝ) := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) hfst_norm 2
        rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at hp
      have h2 : ‖sndLifted z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (sndLifted z)]
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hmap_bound : ∀ᵐ y ∂(η.map e), ‖y‖ ≤ √((n : ℝ) + 1) := by
    rw [ae_iff]
    change (η.map e) {y : EuclideanSpace ℝ (Fin (n + d)) | ‖y‖ ≤ √((n : ℝ) + 1)}ᶜ = 0
    rw [Measure.map_apply he_emb.measurable
      (isClosed_le continuous_norm continuous_const).measurableSet.compl]
    have heq : (e : LiftedSpace n d → EuclideanSpace ℝ (Fin (n + d))) ⁻¹'
        {y | ‖y‖ ≤ √((n : ℝ) + 1)}ᶜ = {z | ¬‖z‖ ≤ √((n : ℝ) + 1)} := by
      ext z; simp [e]
    rw [heq]
    exact ae_iff.mp hη_bound
  have h4 : MemLp id 4 (η.map e) :=
    (memLp_top_of_bound aestronglyMeasurable_id (√((n : ℝ) + 1)) hmap_bound).mono_exponent le_top
  have hrate_e := hasEmpiricalW2Rate_of_memLp_four h4
  have hη_map_mom : TauCeti.HasFiniteMoment 2 (η.map e) := by
    change TauCeti.HasFiniteMoment 2 (η.map em)
    exact (TauCeti.hasFiniteMoment_map_iff (p := 2) (e := em) e.isometry).mpr hη_mom
  have hrate_back := hrate_e.of_isometry e.symm hη_map_mom
  have he_back : (η.map e).map e.symm = η := by
    rw [Measure.map_map e.symm.continuous.measurable he_emb.measurable,
      show (e.symm ∘ e : LiftedSpace n d → LiftedSpace n d) = id by funext z; simp,
      Measure.map_id]
  rw [he_back] at hrate_back
  exact ⟨_, _, hrate_back⟩

/-- Any Gaussian transition input `pairedInputLaw (Measure.dirac x₀) (stdGaussian (LabelSpace d))`
satisfies `(A4)` (`HasEmpiricalW2Rate`). -/
theorem exists_hasEmpiricalW2Rate_pairedInputLaw_dirac_stdGaussian {n d : ℕ} (x₀ : StateSpace n) :
    ∃ cIn αIn : ℝ, HasEmpiricalW2Rate
      (pairedInputLaw (Measure.dirac x₀) (ProbabilityTheory.stdGaussian (LabelSpace d)))
      cIn αIn := by
  let ρ : Measure (StateSpace n) := Measure.dirac x₀
  let ν : Measure (LabelSpace d) := ProbabilityTheory.stdGaussian (LabelSpace d)
  let η : Measure (LiftedSpace n d) := pairedInputLaw ρ ν
  have _ : IsProbabilityMeasure η := isProbabilityMeasure_pairedInputLaw ρ ν
  have hη_gauss : ProbabilityTheory.IsGaussian η := by
    have hprod_gauss : ProbabilityTheory.IsGaussian (ρ.prod ν) := inferInstance
    let T : (StateSpace n × LabelSpace d) →L[ℝ] LiftedSpace n d :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (StateSpace n)
        (LabelSpace d)).symm.toContinuousLinearMap
    have hT : (fun p : StateSpace n × LabelSpace d ↦ mkLifted p.1 p.2) = T := by
      funext p
      simp [mkLifted_def, T, WithLp.prodContinuousLinearEquiv_symm_apply]
    dsimp [η]
    rw [pairedInputLaw_def, hT]
    infer_instance
  have hη_mom : TauCeti.HasFiniteMoment 2 η :=
    TauCeti.hasFiniteMoment_def.mpr ⟨0,
      (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id
        (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).mpr hη_gauss.memLp_two_id⟩
  let e : LiftedSpace n d ≃ᵢ EuclideanSpace ℝ (Fin (n + d)) :=
    (liftedEquivEuclidean n d).toIsometryEquiv
  let em : LiftedSpace n d ≃ᵐ EuclideanSpace ℝ (Fin (n + d)) :=
    e.toHomeomorph.toMeasurableEquiv
  have he_emb : MeasurableEmbedding e := em.measurableEmbedding
  have _ : IsProbabilityMeasure (η.map e) :=
    (Measure.isProbabilityMeasure_map_iff he_emb.measurable.aemeasurable).mpr inferInstance
  have he_gauss : ProbabilityTheory.IsGaussian (η.map e) := by
    let L : LiftedSpace n d →L[ℝ] EuclideanSpace ℝ (Fin (n + d)) :=
      (liftedEquivEuclidean n d).toContinuousLinearEquiv.toContinuousLinearMap
    have hL : (e : LiftedSpace n d → EuclideanSpace ℝ (Fin (n + d))) = L := rfl
    rw [hL]
    infer_instance
  have h4 : MemLp id 4 (η.map e) :=
    ProbabilityTheory.IsGaussian.memLp_id (η.map e) 4 (by norm_num)
  have hrate_e := hasEmpiricalW2Rate_of_memLp_four h4
  have hη_map_mom : TauCeti.HasFiniteMoment 2 (η.map e) := by
    change TauCeti.HasFiniteMoment 2 (η.map em)
    exact (TauCeti.hasFiniteMoment_map_iff (p := 2) (e := em) e.isometry).mpr hη_mom
  have hrate_back := hrate_e.of_isometry e.symm hη_map_mom
  have he_back : (η.map e).map e.symm = η := by
    rw [Measure.map_map e.symm.continuous.measurable he_emb.measurable,
      show (e.symm ∘ e : LiftedSpace n d → LiftedSpace n d) = id by funext z; simp,
      Measure.map_id]
  rw [he_back] at hrate_back
  exact ⟨_, _, hrate_back⟩

end Papers.arxiv_2605_29194
