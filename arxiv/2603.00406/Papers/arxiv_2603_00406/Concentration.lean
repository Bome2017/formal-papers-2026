module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bagherian, "Axiomatic Foundation of
   Quantum-Inspired Distance Metrics", arXiv:2603.00406 (v1), https://arxiv.org/abs/2603.00406.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2603_00406.Distances
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Dimensional Asymptotics, Measure Concentration, and Quantum Kernel Concentration

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Subsection 2.4 Example 2 and Subsection 4.6) under standard Lean axioms:

1. **Haar-random pure state measures**: normalized spherical measure `haarSphereMeasure` on the
   complex unit sphere, projective pushforward `haarProjMeasure` on
   `TauCeti.ComplexProjectiveSpace n`, unitary invariance under `Matrix.unitaryGroup`, and
   independent pair laws `haarSpherePairMeasure` and `haarProjPairMeasure`.
2. **Exact Beta law of squared overlap**: ℝ-linear isometric identification
   `complexToRealEuclidean` of `ℂ^d` with `ℝ^{d × 2}`, exact `Beta(1, n)` distribution of
   `innerNorm p q ^ 2` for `1 ≤ n` (`map_innerNorm_sq_haarProjPairMeasure`,
   `map_inner_sq_haarSpherePairMeasure`), and exact tail formula `(1 - u₀) ^ n`.
3. **Expected Haar overlap and asymptotic expansion**: exact closed form
   `expectedHaarOverlap (n + 1) = (√π / 2) * Γ(n + 1) / Γ(n + 3 / 2)`, non-asymptotic bounds
   `0 ≤ expectedHaarOverlap (n + 1) - √π / (2 √(n + 1)) ≤ (√π / 8) (n + 1)^{-3/2}`, asymptotic
   remainder `expectedHaarOverlap_sub_isBigO`, and asymptotic comparison
   `not_expectedHaarOverlap_sub_pi_div_four_isBigO` with `π / (4 √d)`.
4. **Sub-Gaussian concentration around `π / 2` and large-`d` almost-orthogonality**: exact tail
   `(haarProjPairMeasure n).real {|d_FS - π / 2| > ε} = (cos ε) ^ (2 n)` (`1 ≤ n`,
   `0 ≤ ε < π / 2`), universal sub-Gaussian concentration bound
   `≤ 2 * exp (-(2 / π ^ 2) * (n + 1) * ε ^ 2)` (`haarProjPairMeasure_abs_fubiniStudyDist_sub_gt`),
   exact second moment `1 / (n + 1)`, dimension-free `O_P(d^{-1/2})` overlap tail
   `exp (-t ^ 2 / 2)`, and convergence in probability of `fubiniStudyDist` to `π / 2`.
5. **Quantum machine learning fidelity kernel**: `fidelityKernel`, symmetry, unit normalization,
   Gram-matrix positive-semidefiniteness (`posSemidef_fidelityKernel_gram`), exponential kernel
   concentration near zero under Haar-distributed feature maps, and uniform entanglement-entropy
   separation lower bound for `entanglementDist`.

## Main declarations

* `Papers.«arxiv-2603.00406».haarSphereMeasure`, `haarProjMeasure`, `haarSpherePairMeasure`,
  `haarProjPairMeasure`, `map_unitary_haarSphereMeasure`, `map_unitary_haarProjMeasure`
* `Papers.«arxiv-2603.00406».complexToRealEuclidean`, `map_innerNorm_sq_haarProjMeasure`,
  `map_innerNorm_sq_haarProjPairMeasure`, `map_inner_sq_haarSpherePairMeasure`
* `Papers.«arxiv-2603.00406».expectedHaarOverlap`, `expectedHaarOverlap_succ`,
  `expectedHaarOverlap_sub_bounds`, `expectedHaarOverlap_sub_isBigO`,
  `not_expectedHaarOverlap_sub_pi_div_four_isBigO`
* `Papers.«arxiv-2603.00406».haarProjPairMeasure_abs_fubiniStudyDist_sub_eq_cos_pow`,
  `haarProjPairMeasure_abs_fubiniStudyDist_sub_gt`,
  `haarSpherePairMeasure_abs_fubiniStudyDist_sub_gt`,
  `integral_innerNorm_sq_haarProjPairMeasure`, `haarProjPairMeasure_innerNorm_gt_le`,
  `tendsto_haarProjPairMeasure_fubiniStudyDist_sub_pi_div_two`,
  `measure_concentration_projective_space`
* `Papers.«arxiv-2603.00406».fidelityKernel`, `posSemidef_fidelityKernel_gram`,
  `haarProjPairMeasure_projectiveTransitionProb_gt_le`,
  `fidelityKernel_concentration_haar`, `abs_entanglementEntropy_sub_le_entanglementDist`,
  `exists_orthogonal_rays_entanglementDist_gt_pi_div_two`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), Subsection 2.4
Example 2 (lines 574–586) and Subsection 4.6 (`\label{thm:concentration}` and the Quantum Machine
Learning Corollary, lines 2051–2078).

## Formalization notes

In Subsection 4.6 (Theorem IV.21(i), `main.tex` line 2059 of `arXiv:2603.00406v1`),
the asymptotic expectation of the overlap `r = |⟨ψ | φ⟩|` of two independent Haar-random pure
states in dimension `d` is written with leading term `π / (4 √d) + O(d^{-3/2})`. Evaluating the
exact `Beta(1, d - 1)` law of `r ^ 2` gives `𝔼[r] = (√π / 2) Γ(d) / Γ(d + 1 / 2) =
√π / (2 √d) + O(d^{-3/2})` (`expectedHaarOverlap_succ`, `expectedHaarOverlap_sub_bounds`,
`expectedHaarOverlap_sub_isBigO`); since `π / 4 < √π / 2`, the difference
`𝔼[r] - π / (4 √d)` has order `Θ(d^{-1/2})` rather than `O(d^{-3/2})`
(`not_expectedHaarOverlap_sub_pi_div_four_isBigO`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Asymptotics ComplexOrder InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2603_00406

/-! ### 1. Canonical Haar-Random Pure State Measures -/

section HaarMeasures

/-- Second-countable topology on `ComplexProjectiveSpace n`, inherited from the open sphere
quotient map. -/
scoped instance instSecondCountableTopologyComplexProjectiveSpace (n : ℕ) :
    SecondCountableTopology (TauCeti.ComplexProjectiveSpace n) :=
  Topology.IsOpenQuotientMap.secondCountableTopology
    (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n)

/-- Borel measurable space on `ComplexProjectiveSpace n`. -/
scoped instance instMeasurableSpaceComplexProjectiveSpace (n : ℕ) :
    MeasurableSpace (TauCeti.ComplexProjectiveSpace n) :=
  borel (TauCeti.ComplexProjectiveSpace n)

/-- `ComplexProjectiveSpace n` equipped with its Borel σ-algebra is a `BorelSpace`. -/
scoped instance instBorelSpaceComplexProjectiveSpace (n : ℕ) :
    BorelSpace (TauCeti.ComplexProjectiveSpace n) := ⟨rfl⟩

/-- Normalized uniform (Haar-induced) probability measure on the complex unit sphere in `ℂ^d`. -/
def haarSphereMeasure (d : ℕ) : Measure (sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d))

theorem haarSphereMeasure_def (d : ℕ) :
    haarSphereMeasure d = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
  unfold haarSphereMeasure; rfl

/-- `haarSphereMeasure d` is finite in every dimension `d` (zero in dimension `0`). -/
instance instIsFiniteMeasureHaarSphereMeasure (d : ℕ) :
    IsFiniteMeasure (haarSphereMeasure d) := by rw [haarSphereMeasure_def]; infer_instance

/-- In positive dimension `d = n + 1`, `haarSphereMeasure (n + 1)` is a probability measure. -/
instance instIsProbabilityMeasureHaarSphereMeasure (n : ℕ) :
    IsProbabilityMeasure (haarSphereMeasure (n + 1)) := by
  rw [haarSphereMeasure_def]
  have _ : Nontrivial (EuclideanSpace ℂ (Fin (n + 1))) := inferInstance
  exact TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure

private def unitaryRealLinearIsometryEquiv {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
  { (Matrix.UnitaryGroup.toLinearIsometryEquiv U).toLinearEquiv.restrictScalars ℝ with
    norm_map' := (Matrix.UnitaryGroup.toLinearIsometryEquiv U).norm_map }

private lemma unitary_smul_sphere_eq_subtype_map {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (fun v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv U • v) =
    Subtype.map (unitaryRealLinearIsometryEquiv U) (fun x hx ↦ by simpa using hx) := by
  funext v
  exact Subtype.ext
    (LinearIsometryEquiv.coe_smul_unitSphere (Matrix.UnitaryGroup.toLinearIsometryEquiv U) v)

/-- Unitary invariance of `haarSphereMeasure d` under the action of `U(d)`. -/
@[simp, grind =]
theorem map_unitary_haarSphereMeasure (d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (haarSphereMeasure d).map (fun v ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv U • v) =
      haarSphereMeasure d := by
  rw [haarSphereMeasure_def, unitary_smul_sphere_eq_subtype_map U]
  exact (unitaryRealLinearIsometryEquiv U).map_uniformSphereMeasure

/-- Canonical Fubini–Study / Haar probability measure on `ComplexProjectiveSpace n`, defined as the
pushforward of `haarSphereMeasure (n + 1)` along the Hopf projection `mk n`. -/
def haarProjMeasure (n : ℕ) : Measure (TauCeti.ComplexProjectiveSpace n) :=
  (haarSphereMeasure (n + 1)).map (TauCeti.ComplexProjectiveSpace.mk n)

theorem haarProjMeasure_def (n : ℕ) :
    haarProjMeasure n = (haarSphereMeasure (n + 1)).map (TauCeti.ComplexProjectiveSpace.mk n) := by
  unfold haarProjMeasure; rfl

/-- `haarProjMeasure n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasureHaarProjMeasure (n : ℕ) :
    IsProbabilityMeasure (haarProjMeasure n) where
  measure_univ := by
    rw [haarProjMeasure_def, Measure.map_apply
      (TauCeti.ComplexProjectiveSpace.continuous_mk n).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]

/-- Unitary invariance of `haarProjMeasure n` under the projective action of `U(n + 1)`. -/
@[simp, grind =]
theorem map_unitary_haarProjMeasure (n : ℕ) (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    (haarProjMeasure n).map (U • ·) = haarProjMeasure n := by
  have hmU : Measurable (fun p : TauCeti.ComplexProjectiveSpace n ↦ U • p) :=
    (continuous_const_smul U).measurable
  have hmk : Measurable (TauCeti.ComplexProjectiveSpace.mk n) :=
    (TauCeti.ComplexProjectiveSpace.continuous_mk n).measurable
  have hmv : Measurable (fun v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv U • v) := by
    rw [unitary_smul_sphere_eq_subtype_map U]
    exact (unitaryRealLinearIsometryEquiv U).continuous.measurable.subtype_map _
  have hcomp : ((U • ·) ∘ TauCeti.ComplexProjectiveSpace.mk n) =
      TauCeti.ComplexProjectiveSpace.mk n ∘
        (fun v ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv U • v) :=
    funext (TauCeti.ComplexProjectiveSpace.smul_mk U)
  rw [haarProjMeasure_def, Measure.map_map hmU hmk, hcomp, ← Measure.map_map hmk hmv,
    map_unitary_haarSphereMeasure]

/-- Product measure governing two independent Haar-random unit vectors in `ℂ^d`. -/
def haarSpherePairMeasure (d : ℕ) :
    Measure (sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
      sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :=
  (haarSphereMeasure d).prod (haarSphereMeasure d)

theorem haarSpherePairMeasure_def (d : ℕ) :
    haarSpherePairMeasure d = (haarSphereMeasure d).prod (haarSphereMeasure d) := by
  unfold haarSpherePairMeasure; rfl

/-- `haarSpherePairMeasure d` is a finite measure in every dimension `d`. -/
instance instIsFiniteMeasureHaarSpherePairMeasure (d : ℕ) :
    IsFiniteMeasure (haarSpherePairMeasure d) := by rw [haarSpherePairMeasure_def]; infer_instance

/-- `haarSpherePairMeasure (n + 1)` is a probability measure. -/
instance instIsProbabilityMeasureHaarSpherePairMeasure (n : ℕ) :
    IsProbabilityMeasure (haarSpherePairMeasure (n + 1)) := by
  rw [haarSpherePairMeasure_def]; infer_instance

/-- Product measure governing two independent Haar-random pure states in
`ComplexProjectiveSpace n`. -/
def haarProjPairMeasure (n : ℕ) :
    Measure (TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n) :=
  (haarProjMeasure n).prod (haarProjMeasure n)

theorem haarProjPairMeasure_def (n : ℕ) :
    haarProjPairMeasure n = (haarProjMeasure n).prod (haarProjMeasure n) := by
  unfold haarProjPairMeasure; rfl

/-- `haarProjPairMeasure n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasureHaarProjPairMeasure (n : ℕ) :
    IsProbabilityMeasure (haarProjPairMeasure n) := by rw [haarProjPairMeasure_def]; infer_instance

private lemma measurable_prod_mk (n : ℕ) :
    Measurable (Prod.map (TauCeti.ComplexProjectiveSpace.mk n)
      (TauCeti.ComplexProjectiveSpace.mk n)) :=
  (TauCeti.ComplexProjectiveSpace.continuous_mk n).measurable.prodMap
    (TauCeti.ComplexProjectiveSpace.continuous_mk n).measurable

/-- `haarProjPairMeasure n` is the pushforward of `haarSpherePairMeasure (n + 1)` under
`Prod.map (mk n) (mk n)`. -/
theorem haarProjPairMeasure_eq_map_prod (n : ℕ) :
    haarProjPairMeasure n =
      (haarSpherePairMeasure (n + 1)).map
        (Prod.map (TauCeti.ComplexProjectiveSpace.mk n)
          (TauCeti.ComplexProjectiveSpace.mk n)) := by
  have hmk := (TauCeti.ComplexProjectiveSpace.continuous_mk n).measurable
  rw [haarProjPairMeasure_def, haarSpherePairMeasure_def, haarProjMeasure_def,
    Measure.map_prod_map _ _ hmk hmk]

end HaarMeasures

/-! ### 2. Exact `Beta(1, n)` Law of the Squared Overlap -/

section OverlapBetaLaw

/-- Canonical ℝ-linear isometric equivalence `ℂ^d ≃ₗᵢ[ℝ] ℝ^{d × 2}` splitting each complex
coordinate into its real and imaginary parts. -/
def complexToRealEuclidean (d : ℕ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 2) where
  toFun v := WithLp.toLp 2 fun kb : Fin d × Fin 2 ↦
    if kb.2 = 0 then (v kb.1).re else (v kb.1).im
  map_add' v w := by ext ⟨k, b⟩; fin_cases b <;> simp
  map_smul' r v := by ext ⟨k, b⟩; fin_cases b <;> simp
  invFun w := WithLp.toLp 2 fun k : Fin d ↦ ⟨w (k, 0), w (k, 1)⟩
  left_inv v := by ext k; exact Complex.eta (v k)
  right_inv w := by ext ⟨k, b⟩; fin_cases b <;> simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm,
      Complex.normSq_apply]
    change (v k).re ^ 2 + (v k).im ^ 2 = (v k).re * (v k).re + (v k).im * (v k).im
    ring

theorem complexToRealEuclidean_def (d : ℕ) (v : EuclideanSpace ℂ (Fin d)) :
    complexToRealEuclidean d v =
      WithLp.toLp 2 fun kb : Fin d × Fin 2 ↦
        if kb.2 = 0 then (v kb.1).re else (v kb.1).im := by
  unfold complexToRealEuclidean; rfl

@[simp, grind =]
theorem complexToRealEuclidean_apply_zero {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (k : Fin d) :
    complexToRealEuclidean d v (k, 0) = (v k).re := by unfold complexToRealEuclidean; rfl

@[simp, grind =]
theorem complexToRealEuclidean_apply_one {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (k : Fin d) :
    complexToRealEuclidean d v (k, 1) = (v k).im := by unfold complexToRealEuclidean; rfl

private lemma measurable_innerNorm_sq (n : ℕ) :
    Measurable (fun pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n ↦
      TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2) :=
  ((continuous_pow 2).comp TauCeti.ComplexProjectiveSpace.continuous_innerNorm).measurable

private lemma measurable_innerNorm_sq_left {n : ℕ} (q : TauCeti.ComplexProjectiveSpace n) :
    Measurable (fun p : TauCeti.ComplexProjectiveSpace n ↦
      TauCeti.ComplexProjectiveSpace.innerNorm p q ^ 2) :=
  (((continuous_pow 2).comp TauCeti.ComplexProjectiveSpace.continuous_innerNorm).comp
    (continuous_id.prodMk continuous_const)).measurable

private lemma innerNorm_mk_basePoint_sq {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    TauCeti.ComplexProjectiveSpace.innerNorm (TauCeti.ComplexProjectiveSpace.mk n u)
        (TauCeti.ComplexProjectiveSpace.basePoint n) ^ 2 =
      (complexToRealEuclidean (n + 1) u.1 (0, 0)) ^ 2 +
        (complexToRealEuclidean (n + 1) u.1 (0, 1)) ^ 2 := by
  rw [TauCeti.ComplexProjectiveSpace.basePoint_def, TauCeti.ComplexProjectiveSpace.innerNorm_mk]
  have hin : ⟪(u : EuclideanSpace ℂ (Fin (n + 1))),
      (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin (n + 1)))⟫_ℂ =
      star ((u : EuclideanSpace ℂ (Fin (n + 1))) 0) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single,
      PiLp.single_apply]
  rw [hin, norm_star, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma map_innerNorm_sq_basePoint_haarProjMeasure {n : ℕ} (hn : 1 ≤ n) :
    (haarProjMeasure n).map (fun p ↦ TauCeti.ComplexProjectiveSpace.innerNorm p
        (TauCeti.ComplexProjectiveSpace.basePoint n) ^ 2) =
      ProbabilityTheory.betaMeasure 1 n := by
  let s : Finset (Fin (n + 1) × Fin 2) := {(0, 0), (0, 1)}
  have hne01 : ((0 : Fin (n + 1)), (0 : Fin 2)) ≠ (0, 1) :=
    fun h ↦ Fin.zero_ne_one (Prod.mk.inj h).2
  have hs_card : s.card = 2 := Finset.card_pair hne01
  have hsc_card : sᶜ.card = 2 * n := by
    rw [Finset.card_compl, hs_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  have hs_ne : s.Nonempty := ⟨(0, 0), by simp [s]⟩
  have hsc_ne : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  rw [haarProjMeasure_def, Measure.map_map (measurable_innerNorm_sq_left _)
    (TauCeti.ComplexProjectiveSpace.continuous_mk n).measurable, haarSphereMeasure_def]
  let φ := complexToRealEuclidean (n + 1)
  let g : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1) × Fin 2)) 1 :=
    Subtype.map φ (fun x hx ↦ by simpa using hx)
  have hg : Measurable g := φ.continuous.measurable.subtype_map _
  have hsum_meas : Measurable
      (fun w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1) × Fin 2)) 1 ↦
        ∑ i ∈ s, (w.1 i) ^ 2) := by fun_prop
  have hcomp :
      ((fun p ↦ TauCeti.ComplexProjectiveSpace.innerNorm p
          (TauCeti.ComplexProjectiveSpace.basePoint n) ^ 2) ∘
        TauCeti.ComplexProjectiveSpace.mk n) =
      (fun w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1) × Fin 2)) 1 ↦
        ∑ i ∈ s, (w.1 i) ^ 2) ∘ g := by
    ext u
    simp only [Function.comp_apply, innerNorm_mk_basePoint_sq, s, Finset.sum_pair hne01, g, φ,
      Subtype.map_coe]
  rw [hcomp, ← Measure.map_map hsum_meas hg, φ.map_uniformSphereMeasure,
    TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne, hs_card, hsc_card]
  congr 1 <;> push_cast <;> ring

/-- For any fixed ray `q` in `ComplexProjectiveSpace n` (`1 ≤ n`), the squared overlap
`innerNorm p q ^ 2` of a Haar-random ray `p` has the exact `Beta(1, n)` distribution. -/
theorem map_innerNorm_sq_haarProjMeasure {n : ℕ} (hn : 1 ≤ n)
    (q : TauCeti.ComplexProjectiveSpace n) :
    (haarProjMeasure n).map (fun p ↦ TauCeti.ComplexProjectiveSpace.innerNorm p q ^ 2) =
      ProbabilityTheory.betaMeasure 1 n := by
  obtain ⟨U, rfl⟩ := MulAction.exists_smul_eq (Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (TauCeti.ComplexProjectiveSpace.basePoint n) q
  have hcomp : (fun p : TauCeti.ComplexProjectiveSpace n ↦
        TauCeti.ComplexProjectiveSpace.innerNorm p
          (U • TauCeti.ComplexProjectiveSpace.basePoint n) ^ 2) =
      (fun p ↦ TauCeti.ComplexProjectiveSpace.innerNorm p
        (TauCeti.ComplexProjectiveSpace.basePoint n) ^ 2) ∘ (U⁻¹ • ·) := by
    ext p; simp only [Function.comp_apply]
    rw [← TauCeti.ComplexProjectiveSpace.innerNorm_smul U (U⁻¹ • p), smul_inv_smul]
  rw [hcomp, ← Measure.map_map (measurable_innerNorm_sq_left _)
    (continuous_const_smul U⁻¹).measurable, map_unitary_haarProjMeasure]
  exact map_innerNorm_sq_basePoint_haarProjMeasure hn

/-- Under two independent Haar-random projective states (`1 ≤ n`), the squared overlap
`innerNorm pq.1 pq.2 ^ 2` has the exact `Beta(1, n)` distribution. -/
theorem map_innerNorm_sq_haarProjPairMeasure {n : ℕ} (hn : 1 ≤ n) :
    (haarProjPairMeasure n).map
        (fun pq ↦ TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2) =
      ProbabilityTheory.betaMeasure 1 n := by
  have hf := measurable_innerNorm_sq n
  ext s hs
  rw [Measure.map_apply hf hs, haarProjPairMeasure_def, Measure.prod_apply (hf hs)]
  have hslice (p : TauCeti.ComplexProjectiveSpace n) :
      haarProjMeasure n (Prod.mk p ⁻¹'
        ((fun pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n ↦
          TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2) ⁻¹' s)) =
        ProbabilityTheory.betaMeasure 1 n s := by
    have hpre : Prod.mk p ⁻¹'
        ((fun pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n ↦
          TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2) ⁻¹' s) =
        (fun q : TauCeti.ComplexProjectiveSpace n ↦
          TauCeti.ComplexProjectiveSpace.innerNorm q p ^ 2) ⁻¹' s := by
      ext q; simp [TauCeti.ComplexProjectiveSpace.innerNorm_comm]
    rw [hpre, ← Measure.map_apply (measurable_innerNorm_sq_left p) hs,
      map_innerNorm_sq_haarProjMeasure hn p]
  simp_rw [hslice]; simp

/-- Under two independent Haar-random unit vectors in `ℂ^{n + 1}` (`1 ≤ n`), the squared overlap
`‖⟪ψ, φ⟫_ℂ‖ ^ 2` has the exact `Beta(1, n)` distribution. -/
theorem map_inner_sq_haarSpherePairMeasure {n : ℕ} (hn : 1 ≤ n) :
    (haarSpherePairMeasure (n + 1)).map
        (fun pq ↦ ‖⟪(pq.1 : EuclideanSpace ℂ (Fin (n + 1))),
          (pq.2 : EuclideanSpace ℂ (Fin (n + 1)))⟫_ℂ‖ ^ 2) =
      ProbabilityTheory.betaMeasure 1 n := by
  have hcomp :
      (fun pq : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
          sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
        ‖⟪(pq.1 : EuclideanSpace ℂ (Fin (n + 1))),
          (pq.2 : EuclideanSpace ℂ (Fin (n + 1)))⟫_ℂ‖ ^ 2) =
      (fun pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n ↦
        TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2) ∘
        Prod.map (TauCeti.ComplexProjectiveSpace.mk n)
          (TauCeti.ComplexProjectiveSpace.mk n) := by ext ⟨u, v⟩; simp
  rw [hcomp, ← Measure.map_map (measurable_innerNorm_sq n) (measurable_prod_mk n),
    ← haarProjPairMeasure_eq_map_prod, map_innerNorm_sq_haarProjPairMeasure hn]

/-- Exact upper-tail formula `(betaMeasure 1 n).real (Ioi u₀) = (1 - u₀) ^ n` for `1 ≤ n` and
`u₀ ∈ [0, 1]`. -/
theorem measureReal_Ioi_betaMeasure_one_left {n : ℕ} (hn : 1 ≤ n) {u₀ : ℝ}
    (hu0 : 0 ≤ u₀) (hu1 : u₀ ≤ 1) :
    (ProbabilityTheory.betaMeasure 1 n).real (Ioi u₀) = (1 - u₀) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [TauCeti.Probability.measureReal_Ioi_betaMeasure one_pos hn_pos,
    TauCeti.regularizedIncompleteBeta_one_left hn_pos hu0 hu1, sub_sub_cancel, Real.rpow_natCast]

end OverlapBetaLaw

/-! ### 3. Expected Haar Overlap, `O(d^{-3/2})` Asymptotics, and Comparison with `π / (4 √d)` -/

section ExpectedOverlap

/-- Expected overlap `𝔼[|⟨ψ | φ⟩|]` of two independent Haar-random unit vectors in `ℂ^d`. -/
def expectedHaarOverlap (d : ℕ) : ℝ :=
  ∫ pq, ‖⟪(pq.1 : EuclideanSpace ℂ (Fin d)), (pq.2 : EuclideanSpace ℂ (Fin d))⟫_ℂ‖
    ∂(haarSpherePairMeasure d)

theorem expectedHaarOverlap_def (d : ℕ) :
    expectedHaarOverlap d =
      ∫ pq, ‖⟪(pq.1 : EuclideanSpace ℂ (Fin d)), (pq.2 : EuclideanSpace ℂ (Fin d))⟫_ℂ‖
        ∂(haarSpherePairMeasure d) := by unfold expectedHaarOverlap; rfl

/-- In dimension `d = n + 1`, `expectedHaarOverlap (n + 1)` equals the expectation of `innerNorm`
under `haarProjPairMeasure n`. -/
theorem expectedHaarOverlap_succ_eq_proj (n : ℕ) :
    expectedHaarOverlap (n + 1) =
      ∫ pq, TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ∂(haarProjPairMeasure n) := by
  rw [haarProjPairMeasure_eq_map_prod, integral_map (measurable_prod_mk n).aemeasurable
    TauCeti.ComplexProjectiveSpace.continuous_innerNorm.aestronglyMeasurable,
    expectedHaarOverlap_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun pq ↦
    (TauCeti.ComplexProjectiveSpace.innerNorm_mk pq.1 pq.2).symm)

@[simp]
theorem expectedHaarOverlap_zero : expectedHaarOverlap 0 = 0 := by
  have hempty : IsEmpty (sphere (0 : EuclideanSpace ℂ (Fin 0)) 1 ×
      sphere (0 : EuclideanSpace ℂ (Fin 0)) 1) :=
    ⟨fun pq ↦ by have h1 := norm_eq_of_mem_sphere pq.1; simp [Subsingleton.elim pq.1.1 0] at h1⟩
  rw [expectedHaarOverlap_def, Subsingleton.elim (haarSpherePairMeasure 0) 0, integral_zero_measure]

@[simp]
theorem expectedHaarOverlap_one : expectedHaarOverlap 1 = 1 := by
  rw [expectedHaarOverlap_succ_eq_proj 0]
  have hcongr : (fun pq : TauCeti.ComplexProjectiveSpace 0 × TauCeti.ComplexProjectiveSpace 0 ↦
      TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2) = fun _ ↦ (1 : ℝ) := by
    ext ⟨p, q⟩; rw [Subsingleton.elim p q, TauCeti.ComplexProjectiveSpace.innerNorm_self]
  rw [hcongr]; simp

/-- Exact closed form of the expected overlap in dimension `d = n + 1 ≥ 1`:
`expectedHaarOverlap (n + 1) = (√π / 2) * Γ(n + 1) / Γ(n + 1 + 1 / 2)`. -/
theorem expectedHaarOverlap_succ (n : ℕ) :
    expectedHaarOverlap (n + 1) =
      (Real.sqrt Real.pi / 2) * Real.Gamma (n + 1 : ℝ) / Real.Gamma ((n + 1 : ℝ) + 1 / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [expectedHaarOverlap_one, Nat.cast_zero, zero_add, Real.Gamma_one, mul_one,
      show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  · rw [expectedHaarOverlap_succ_eq_proj]
    have hint : ∫ pq, TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2
          ∂(haarProjPairMeasure n) =
        ∫ x, Real.sqrt x ∂(ProbabilityTheory.betaMeasure 1 n) := by
      rw [← map_innerNorm_sq_haarProjPairMeasure hn,
        integral_map (measurable_innerNorm_sq n).aemeasurable
          Real.continuous_sqrt.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun pq ↦
        (Real.sqrt_sq (TauCeti.ComplexProjectiveSpace.innerNorm_nonneg pq.1 pq.2)).symm)
    have hae : (fun x : ℝ ↦ Real.sqrt x) =ᵐ[ProbabilityTheory.betaMeasure 1 n]
        (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * (1 - x) ^ (0 : ℝ)) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 n] with x _
      rw [Real.sqrt_eq_rpow, Real.rpow_zero, mul_one]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hint, integral_congr_ae hae,
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure one_pos hn_pos
        (by norm_num) (by linarith)]
    have hbeta (a b : ℝ) : ProbabilityTheory.beta a b =
        Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := rfl
    rw [hbeta, hbeta, add_zero, Real.Gamma_one, one_mul,
      show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq,
      show (1 / 2 + 1 : ℝ) + (n : ℝ) = ((n : ℝ) + 1) + 1 / 2 by ring,
      show (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 by ring, Real.Gamma_add_one hn_pos.ne']
    field_simp [(Real.Gamma_pos_of_pos hn_pos).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + 1 + 1 / 2)).ne']

private lemma rpow_neg_three_halves {d : ℝ} (hd : 0 < d) :
    d ^ (-(3 / 2 : ℝ)) = 1 / (d * Real.sqrt d) := by
  rw [Real.rpow_neg hd.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hd, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

/-- Non-asymptotic two-sided bounds on the expected Haar overlap in dimension `d = n + 1 ≥ 1`:
`0 ≤ expectedHaarOverlap (n + 1) - √π / (2 √(n + 1)) ≤ (√π / 8) * (n + 1) ^ (-3 / 2)`. -/
theorem expectedHaarOverlap_sub_bounds (n : ℕ) :
    0 ≤ expectedHaarOverlap (n + 1) - Real.sqrt Real.pi / (2 * Real.sqrt (n + 1 : ℝ)) ∧
      expectedHaarOverlap (n + 1) - Real.sqrt Real.pi / (2 * Real.sqrt (n + 1 : ℝ)) ≤
        (Real.sqrt Real.pi / 8) * (n + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  set d : ℝ := (n : ℝ) + 1
  have hd : 0 < d := by positivity
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  set m : ℝ := ∫ x, x ∂TauCeti.Probability.chiMeasure (2 * d) 1
  have hm_pos : 0 < m := TauCeti.Probability.integral_id_chiMeasure_pos (by positivity) one_pos
  have hm_eq : m = Real.sqrt 2 * Real.Gamma (d + 1 / 2) / Real.Gamma d := by
    dsimp [m]
    rw [TauCeti.Probability.integral_id_chiMeasure (by positivity) one_pos, one_mul,
      show (2 * d + 1) / 2 = d + 1 / 2 by ring, show 2 * d / 2 = d by ring]
  have hexp_m : expectedHaarOverlap (n + 1) = Real.sqrt Real.pi * Real.sqrt 2 / (2 * m) := by
    rw [expectedHaarOverlap_succ]
    change (Real.sqrt Real.pi / 2) * Real.Gamma d / Real.Gamma (d + 1 / 2) =
      Real.sqrt Real.pi * Real.sqrt 2 / (2 * m)
    rw [hm_eq]
    field_simp [(Real.Gamma_pos_of_pos hd).ne', (Real.Gamma_pos_of_pos (by positivity)).ne',
      (Real.sqrt_pos.mpr two_pos).ne']
  have hm_upper : m ≤ Real.sqrt 2 * Real.sqrt d := by
    have h1 := TauCeti.Probability.integral_id_chiMeasure_le (k := 2 * d) (s := 1) zero_le_one
    rwa [one_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have hm_lower : 2 * d / Real.sqrt (2 * d + 1) ≤ m := by
    simpa only [one_mul] using TauCeti.Probability.mul_div_sqrt_add_one_le_integral_id_chiMeasure
      (k := 2 * d) (s := 1) (by positivity) zero_le_one
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, hexp_m, show Real.sqrt Real.pi / (2 * Real.sqrt d) =
      Real.sqrt Real.pi * Real.sqrt 2 / (2 * (Real.sqrt 2 * Real.sqrt d)) by
        field_simp [(Real.sqrt_pos.mpr two_pos).ne', hsd.ne']]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hm_upper zero_le_two)
  · have hstep1 : expectedHaarOverlap (n + 1) ≤
        Real.sqrt Real.pi * Real.sqrt 2 * Real.sqrt (2 * d + 1) / (4 * d) := by
      rw [hexp_m]
      calc Real.sqrt Real.pi * Real.sqrt 2 / (2 * m)
          ≤ Real.sqrt Real.pi * Real.sqrt 2 / (2 * (2 * d / Real.sqrt (2 * d + 1))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hm_lower zero_le_two)
        _ = Real.sqrt Real.pi * Real.sqrt 2 * Real.sqrt (2 * d + 1) / (4 * d) := by
            field_simp [hd.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * d + 1)).ne']; ring
    have hsqrt_am : Real.sqrt 2 * Real.sqrt (2 * d + 1) ≤
        2 * Real.sqrt d + 1 / (2 * Real.sqrt d) := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      have hsqL : (Real.sqrt 2 * Real.sqrt (2 * d + 1)) ^ 2 = 4 * d + 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]; ring
      have hsqR : (2 * Real.sqrt d + 1 / (2 * Real.sqrt d)) ^ 2 = 4 * d + 2 + 1 / (4 * d) := by
        calc (2 * Real.sqrt d + 1 / (2 * Real.sqrt d)) ^ 2
            = 4 * Real.sqrt d ^ 2 + 2 * (2 * Real.sqrt d * (1 / (2 * Real.sqrt d))) +
                1 / (4 * Real.sqrt d ^ 2) := by ring
          _ = 4 * d + 2 + 1 / (4 * d) := by rw [Real.sq_sqrt hd.le]; field_simp [hsd.ne']
      rw [hsqL, hsqR]; linarith [show 0 < 1 / (4 * d) by positivity]
    have hstep2 : Real.sqrt Real.pi * Real.sqrt 2 * Real.sqrt (2 * d + 1) / (4 * d) ≤
        Real.sqrt Real.pi / (2 * Real.sqrt d) +
          (Real.sqrt Real.pi / 8) * (1 / (d * Real.sqrt d)) := by
      calc Real.sqrt Real.pi * Real.sqrt 2 * Real.sqrt (2 * d + 1) / (4 * d)
          = (Real.sqrt Real.pi / (4 * d)) * (Real.sqrt 2 * Real.sqrt (2 * d + 1)) := by ring
        _ ≤ (Real.sqrt Real.pi / (4 * d)) * (2 * Real.sqrt d + 1 / (2 * Real.sqrt d)) :=
            mul_le_mul_of_nonneg_left hsqrt_am (by positivity)
        _ = Real.sqrt Real.pi * (2 * Real.sqrt d) / (4 * (Real.sqrt d * Real.sqrt d)) +
              (Real.sqrt Real.pi / 8) * (1 / (d * Real.sqrt d)) := by
            rw [Real.mul_self_sqrt hd.le]; ring
        _ = Real.sqrt Real.pi / (2 * Real.sqrt d) +
              (Real.sqrt Real.pi / 8) * (1 / (d * Real.sqrt d)) := by
            congr 1; field_simp [hsd.ne']; norm_num
    rw [rpow_neg_three_halves hd]; linarith

/-- Asymptotic expansion of the expected Haar overlap:
`expectedHaarOverlap (n + 1) - √π / (2 √(n + 1)) = O((n + 1)^{-3/2})` as `n → ∞`. -/
theorem expectedHaarOverlap_sub_isBigO :
    (fun n : ℕ ↦
        expectedHaarOverlap (n + 1) - Real.sqrt Real.pi / (2 * Real.sqrt (n + 1 : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt Real.pi / 8)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  obtain ⟨h0, h1⟩ := expectedHaarOverlap_sub_bounds n
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
  exact h1

/-- Strict inequality `π / 4 < √π / 2` between `π / 4` and the Beta/Gamma asymptotic leading
constant `√π / 2`. -/
theorem pi_div_four_lt_sqrt_pi_div_two : Real.pi / 4 < Real.sqrt Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_lt : Real.sqrt Real.pi < 2 :=
    (Real.sqrt_lt_sqrt hpi.le Real.pi_lt_four).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
  nlinarith [Real.mul_self_sqrt hpi.le, Real.sqrt_pos.mpr hpi]

/-- Subtracting `π / (4 √(n + 1))` from `expectedHaarOverlap (n + 1)` leaves a remainder of order
`(n + 1)^{-1/2}`, which does not belong to `O((n + 1)^{-3/2})`. -/
theorem not_expectedHaarOverlap_sub_pi_div_four_isBigO :
    ¬ ((fun n : ℕ ↦ expectedHaarOverlap (n + 1) - Real.pi / (4 * Real.sqrt (n + 1 : ℝ))) =O[atTop]
        (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) := by
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  set c₀ : ℝ := Real.sqrt Real.pi / 2 - Real.pi / 4
  have hc0 : 0 < c₀ := sub_pos.mpr pi_div_four_lt_sqrt_pi_div_two
  obtain ⟨K, hK⟩ := exists_nat_gt (|C| / c₀)
  let m : ℕ := max N K
  have hbound := hN m (le_max_left N K)
  set d : ℝ := (m : ℝ) + 1
  have hd : 0 < d := by positivity
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hdiff_low : c₀ / Real.sqrt d ≤
      expectedHaarOverlap (m + 1) - Real.pi / (4 * Real.sqrt d) := by
    have hid : Real.sqrt Real.pi / (2 * Real.sqrt d) - Real.pi / (4 * Real.sqrt d) =
        c₀ / Real.sqrt d := by dsimp [c₀]; field_simp [hsd.ne']
    linarith [(expectedHaarOverlap_sub_bounds m).1]
  have hdiff_pos : 0 < expectedHaarOverlap (m + 1) - Real.pi / (4 * Real.sqrt d) :=
    lt_of_lt_of_le (by positivity) hdiff_low
  rw [Real.norm_of_nonneg hdiff_pos.le,
    Real.norm_of_nonneg (by positivity : 0 ≤ d ^ (-(3 / 2 : ℝ))),
    rpow_neg_three_halves hd] at hbound
  have hle_abs : c₀ / Real.sqrt d ≤ |C| * (1 / (d * Real.sqrt d)) :=
    hdiff_low.trans (hbound.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
  have hmul : c₀ * d ≤ |C| := by
    have h1 := mul_le_mul_of_nonneg_right hle_abs (by positivity : 0 ≤ d * Real.sqrt d)
    have hL : c₀ / Real.sqrt d * (d * Real.sqrt d) = c₀ * d := by field_simp [hsd.ne']
    have hR : |C| * (1 / (d * Real.sqrt d)) * (d * Real.sqrt d) = |C| := by
      field_simp [hd.ne', hsd.ne']
    linarith
  have hd_gt : |C| / c₀ < d :=
    hK.trans_le ((Nat.cast_le.mpr (le_max_right N K)).trans (by linarith))
  linarith [(div_lt_iff₀ hc0).mp hd_gt]

end ExpectedOverlap

/-! ### 4. Sub-Gaussian Concentration Around `π / 2` and Large-`d` Almost-Orthogonality -/

section SubGaussianAndAlmostOrthogonality

/-- Distance from orthogonality `|d_FS(p, q) - π / 2|` equals `arcsin (innerNorm p q)`. -/
theorem abs_fubiniStudyDist_sub_pi_div_two_eq_arcsin {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    |TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q - Real.pi / 2| =
      Real.arcsin (TauCeti.ComplexProjectiveSpace.innerNorm p q) := by
  rw [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def, Real.arccos_eq_pi_div_two_sub_arcsin,
    sub_sub_cancel_left, abs_neg,
    abs_of_nonneg (Real.arcsin_nonneg.mpr (TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p q))]

/-- Exact Fubini–Study concentration tail around `π / 2` for `1 ≤ n` and `0 ≤ ε < π / 2`:
`ℙ(|d_FS(p, q) - π / 2| > ε) = (cos ε) ^ (2 * n)`. -/
theorem haarProjPairMeasure_abs_fubiniStudyDist_sub_eq_cos_pow {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεpi : ε < Real.pi / 2) :
    (haarProjPairMeasure n).real
        {pq | ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|} =
      Real.cos ε ^ (2 * n) := by
  have hsin0 : 0 ≤ Real.sin ε :=
    Real.sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith [Real.pi_pos])
  have hsin1 : Real.sin ε ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ε, sq_nonneg (Real.cos ε)]
  have hset :
      {pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n |
        ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|} =
      (fun pq ↦ TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2) ⁻¹'
        Ioi (Real.sin ε ^ 2) := by
    ext pq
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi, abs_fubiniStudyDist_sub_pi_div_two_eq_arcsin,
      Real.lt_arcsin_iff_sin_lt' ⟨by linarith [Real.pi_pos], hεpi⟩]
    exact (sq_lt_sq₀ hsin0 (TauCeti.ComplexProjectiveSpace.innerNorm_nonneg pq.1 pq.2)).symm
  rw [hset, Measure.real_def, ← Measure.map_apply (measurable_innerNorm_sq n) measurableSet_Ioi,
    map_innerNorm_sq_haarProjPairMeasure hn, ← Measure.real_def,
    measureReal_Ioi_betaMeasure_one_left hn (sq_nonneg _) hsin1,
    show 1 - Real.sin ε ^ 2 = Real.cos ε ^ 2 by linarith [Real.sin_sq_add_cos_sq ε], ← pow_mul]

/-- Above `π / 2`, the deviation tail `{|d_FS(p, q) - π / 2| > ε}` is empty and has measure zero. -/
theorem haarProjPairMeasure_abs_fubiniStudyDist_sub_eq_zero_of_ge {n : ℕ}
    {ε : ℝ} (hε : Real.pi / 2 ≤ ε) :
    (haarProjPairMeasure n).real
        {pq | ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|} =
      0 := by
  have hempty :
      {pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n |
        ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|} = ∅ := by
    ext pq
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt,
      abs_fubiniStudyDist_sub_pi_div_two_eq_arcsin]
    exact (Real.arcsin_le_pi_div_two _).trans hε
  rw [hempty, measureReal_empty]

private lemma one_sub_pow_le_exp_neg_mul {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(n : ℝ) * x) := by
  calc (1 - x) ^ n ≤ Real.exp (-x) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) n
    _ = Real.exp (-(n : ℝ) * x) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Sub-Gaussian concentration of the Fubini–Study distance around `π / 2` in every positive
Hilbert-space dimension `d = n + 1` and for every `ε ≥ 0`:
`ℙ(|d_FS(p, q) - π / 2| > ε) ≤ 2 * exp (-(2 / π ^ 2) * (n + 1) * ε ^ 2)`. -/
theorem haarProjPairMeasure_abs_fubiniStudyDist_sub_gt (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (haarProjPairMeasure n).real
        {pq | ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|} ≤
      2 * Real.exp (-(2 / Real.pi ^ 2) * (n + 1 : ℝ) * ε ^ 2) := by
  rcases le_or_gt (Real.pi / 2) ε with hge | hlt
  · rw [haarProjPairMeasure_abs_fubiniStudyDist_sub_eq_zero_of_ge hge]; positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      refine (sq_le_sq₀ (by positivity) zero_le_two).mp ?_
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      linarith [Real.exp_one_lt_three]
    have hexp_ge : 1 ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, show 2 * (Real.exp (1 / 2 : ℝ))⁻¹ = 2 / Real.exp (1 / 2 : ℝ) by ring,
        one_le_div (Real.exp_pos _)]
      exact hexp_half
    have hexp_arg : -(1 / 2 : ℝ) ≤ -(2 / Real.pi ^ 2) * ((0 : ℕ) + 1 : ℝ) * ε ^ 2 := by
      have hε_sq : ε ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ hε hlt.le 2
      calc -(1 / 2 : ℝ) = -(2 / Real.pi ^ 2) * ((Real.pi / 2) ^ 2) := by
            field_simp [Real.pi_pos.ne']
        _ ≤ -(2 / Real.pi ^ 2) * ε ^ 2 := by nlinarith [show 0 ≤ 2 / Real.pi ^ 2 by positivity]
        _ = -(2 / Real.pi ^ 2) * ((0 : ℕ) + 1 : ℝ) * ε ^ 2 := by simp
    exact measureReal_le_one.trans (hexp_ge.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) zero_le_two))
  · rw [haarProjPairMeasure_abs_fubiniStudyDist_sub_eq_cos_pow hn hε hlt, pow_mul,
      show Real.cos ε ^ 2 = 1 - Real.sin ε ^ 2 by linarith [Real.sin_sq_add_cos_sq ε]]
    have hsin1 : Real.sin ε ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq ε, sq_nonneg (Real.cos ε)]
    have hstep1 := one_sub_pow_le_exp_neg_mul hsin1 n
    have hjordan_sq : 4 / Real.pi ^ 2 * ε ^ 2 ≤ Real.sin ε ^ 2 := by
      calc 4 / Real.pi ^ 2 * ε ^ 2 = (2 / Real.pi * ε) ^ 2 := by ring
        _ ≤ Real.sin ε ^ 2 := pow_le_pow_left₀ (by positivity) (Real.mul_le_sin hε hlt.le) 2
    have hn_ineq : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have hexp_le : (2 / Real.pi ^ 2) * (n + 1 : ℝ) * ε ^ 2 ≤ (n : ℝ) * Real.sin ε ^ 2 := by
      calc (2 / Real.pi ^ 2) * (n + 1 : ℝ) * ε ^ 2
          = (((n : ℝ) + 1) / 2) * (4 / Real.pi ^ 2 * ε ^ 2) := by ring
        _ ≤ (n : ℝ) * Real.sin ε ^ 2 :=
            mul_le_mul hn_ineq hjordan_sq (by positivity) (Nat.cast_nonneg n)
    have hstep2 : Real.exp (-(n : ℝ) * Real.sin ε ^ 2) ≤
        Real.exp (-(2 / Real.pi ^ 2) * (n + 1 : ℝ) * ε ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_pos (-(2 / Real.pi ^ 2) * (n + 1 : ℝ) * ε ^ 2)]

/-- Unit-sphere formulation of sub-Gaussian concentration of the Fubini–Study distance around
`π / 2` in Hilbert-space dimension `d = n + 1`. -/
theorem haarSpherePairMeasure_abs_fubiniStudyDist_sub_gt (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (haarSpherePairMeasure (n + 1)).real
        {pq | ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist
          (TauCeti.ComplexProjectiveSpace.mk n pq.1)
          (TauCeti.ComplexProjectiveSpace.mk n pq.2) - Real.pi / 2|} ≤
      2 * Real.exp (-(2 / Real.pi ^ 2) * (n + 1 : ℝ) * ε ^ 2) := by
  have hmeas_set : MeasurableSet
      {pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n |
        ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|} :=
    (isOpen_lt continuous_const
      (TauCeti.ComplexProjectiveSpace.continuous_fubiniStudyDist.sub continuous_const).abs)
      |>.measurableSet
  have heq : (haarSpherePairMeasure (n + 1)).real
        {pq | ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist
          (TauCeti.ComplexProjectiveSpace.mk n pq.1)
          (TauCeti.ComplexProjectiveSpace.mk n pq.2) - Real.pi / 2|} =
      (haarProjPairMeasure n).real
        {pq | ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|} := by
    rw [haarProjPairMeasure_eq_map_prod, Measure.real_def, Measure.real_def,
      Measure.map_apply (measurable_prod_mk n) hmeas_set]; rfl
  rw [heq]
  exact haarProjPairMeasure_abs_fubiniStudyDist_sub_gt n hε

/-- Exact second moment `𝔼[innerNorm(p, q) ^ 2] = 1 / (n + 1)` under two independent Haar-random
projective states in every dimension `n : ℕ`. -/
theorem integral_innerNorm_sq_haarProjPairMeasure (n : ℕ) :
    ∫ pq, TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2 ∂(haarProjPairMeasure n) =
      1 / (n + 1 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcongr : (fun pq : TauCeti.ComplexProjectiveSpace 0 × TauCeti.ComplexProjectiveSpace 0 ↦
        TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ⟨p, q⟩; rw [Subsingleton.elim p q, TauCeti.ComplexProjectiveSpace.innerNorm_self, one_pow]
    rw [hcongr]; simp
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    calc ∫ pq, TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2 ∂(haarProjPairMeasure n)
        = ∫ x, x ∂((haarProjPairMeasure n).map
            (fun pq ↦ TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2)) :=
          (integral_map (measurable_innerNorm_sq n).aemeasurable aestronglyMeasurable_id).symm
      _ = 1 / (n + 1 : ℝ) := by
          rw [map_innerNorm_sq_haarProjPairMeasure hn,
            TauCeti.Probability.integral_id_betaMeasure one_pos hn_pos, add_comm]

/-- Exact second moment `𝔼[‖⟪ψ, φ⟫_ℂ‖ ^ 2] = 1 / (n + 1)` under two independent Haar-random unit
vectors in `ℂ^{n + 1}`. -/
theorem integral_inner_sq_haarSpherePairMeasure (n : ℕ) :
    ∫ pq, ‖⟪(pq.1 : EuclideanSpace ℂ (Fin (n + 1))),
        (pq.2 : EuclideanSpace ℂ (Fin (n + 1)))⟫_ℂ‖ ^ 2 ∂(haarSpherePairMeasure (n + 1)) =
      1 / (n + 1 : ℝ) := by
  have hc : Continuous (fun pq : TauCeti.ComplexProjectiveSpace n ×
      TauCeti.ComplexProjectiveSpace n ↦
      TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2) :=
    (continuous_pow 2).comp TauCeti.ComplexProjectiveSpace.continuous_innerNorm
  rw [← integral_innerNorm_sq_haarProjPairMeasure n, haarProjPairMeasure_eq_map_prod,
    integral_map (measurable_prod_mk n).aemeasurable hc.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun pq ↦ by simp)

/-- Dimension-free sub-Gaussian overlap tail `ℙ(innerNorm(p, q) > t / √(n + 1)) ≤ exp (-t ^ 2 / 2)`
for `1 ≤ n` and `t ≥ 0` (`r = O_P(d^{-1/2})`). -/
theorem haarProjPairMeasure_innerNorm_gt_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (haarProjPairMeasure n).real
        {pq | t / Real.sqrt (n + 1 : ℝ) < TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2} ≤
      Real.exp (-(t ^ 2) / 2) := by
  set u : ℝ := t / Real.sqrt (n + 1 : ℝ)
  have hu0 : 0 ≤ u := by positivity
  rcases le_or_gt 1 u with hu1 | hu1
  · have hempty :
        {pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n |
          u < TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2} = ∅ := by
      ext pq; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (TauCeti.ComplexProjectiveSpace.innerNorm_le_one pq.1 pq.2).trans hu1
    rw [hempty, measureReal_empty]; positivity
  · have hset :
        {pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n |
          u < TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2} =
        (fun pq ↦ TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2) ⁻¹' Ioi (u ^ 2) := by
      ext pq; simp only [mem_ofPred_eq, mem_preimage, mem_Ioi]
      exact (sq_lt_sq₀ hu0 (TauCeti.ComplexProjectiveSpace.innerNorm_nonneg pq.1 pq.2)).symm
    have hu2_le : u ^ 2 ≤ 1 := by nlinarith
    have hu2_eq : u ^ 2 = t ^ 2 / (n + 1 : ℝ) := by
      dsimp [u]; rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [hset, Measure.real_def, ← Measure.map_apply (measurable_innerNorm_sq n) measurableSet_Ioi,
      map_innerNorm_sq_haarProjPairMeasure hn, ← Measure.real_def,
      measureReal_Ioi_betaMeasure_one_left hn (sq_nonneg _) hu2_le]
    refine (one_sub_pow_le_exp_neg_mul hu2_le n).trans (Real.exp_le_exp.mpr ?_)
    rw [hu2_eq]
    have hfrac : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have hmul := mul_le_mul_of_nonneg_right hfrac (sq_nonneg t)
    linarith [show (n : ℝ) / ((n : ℝ) + 1) * t ^ 2 = (n : ℝ) * (t ^ 2 / ((n : ℝ) + 1)) by ring]

/-- Large-dimension almost-orthogonality: for every `ε > 0`, the probability that the Fubini–Study
distance of two independent Haar-random projective states deviates from `π / 2` by more than `ε`
tends to `0` as `n → ∞`. -/
theorem tendsto_haarProjPairMeasure_fubiniStudyDist_sub_pi_div_two {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (haarProjPairMeasure n).real
        {pq | ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|})
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun n : ℕ ↦ (2 / Real.pi ^ 2) * ε ^ 2 * (n + 1 : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
  have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(2 / Real.pi ^ 2) * (n + 1 : ℝ) * ε ^ 2))
      atTop (𝓝 0) := by
    simp_rw [show ∀ n : ℕ, -(2 / Real.pi ^ 2) * (n + 1 : ℝ) * ε ^ 2 =
      -((2 / Real.pi ^ 2) * ε ^ 2 * (n + 1 : ℝ)) from fun _ ↦ by ring]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hexp0.const_mul 2)
    (fun _ ↦ measureReal_nonneg)
    (fun n ↦ haarProjPairMeasure_abs_fubiniStudyDist_sub_gt n hε.le)

/-- Combined measure-concentration theorem on projective Hilbert space: (i) asymptotic overlap
expansion `𝔼[r] = √π / (2 √d) + O(d^{-3/2})`, (ii) sub-Gaussian concentration of `d_FS` around
`π / 2` with explicit rate `c = 2 / π ^ 2 > 0`, and (iii) `O_P(d^{-1/2})` overlap decay and
convergence in probability of `d_FS` to `π / 2`. -/
theorem measure_concentration_projective_space :
    ((fun n : ℕ ↦
        expectedHaarOverlap (n + 1) - Real.sqrt Real.pi / (2 * Real.sqrt (n + 1 : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) ∧
    (∀ (n : ℕ) {ε : ℝ}, 0 ≤ ε →
      (haarProjPairMeasure n).real
          {pq | ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|} ≤
        2 * Real.exp (-(2 / Real.pi ^ 2) * (n + 1 : ℝ) * ε ^ 2)) ∧
    ((∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
        (haarProjPairMeasure n).real
            {pq | t / Real.sqrt (n + 1 : ℝ) <
              TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2} ≤
          Real.exp (-(t ^ 2) / 2)) ∧
      (∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun n : ℕ ↦ (haarProjPairMeasure n).real
            {pq | ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|})
          atTop (𝓝 0))) :=
  ⟨expectedHaarOverlap_sub_isBigO,
    fun n _ hε ↦ haarProjPairMeasure_abs_fubiniStudyDist_sub_gt n hε,
    ⟨fun hn _ ht ↦ haarProjPairMeasure_innerNorm_gt_le hn ht,
      fun hε ↦ tendsto_haarProjPairMeasure_fubiniStudyDist_sub_pi_div_two hε⟩⟩

end SubGaussianAndAlmostOrthogonality

/-! ### 5. Quantum Machine Learning Fidelity Kernel and Entanglement Mitigation -/

section QuantumMachineLearningKernel

/-- Quantum fidelity kernel `K(x, y) = |⟨φ(x) | φ(y)⟩|²` induced by a projective quantum feature
map `φ : X → ComplexProjectiveSpace n`. -/
def fidelityKernel {X : Type*} {n : ℕ} (φ : X → TauCeti.ComplexProjectiveSpace n) (x y : X) : ℝ :=
  projectiveTransitionProb (φ x) (φ y)

theorem fidelityKernel_def {X : Type*} {n : ℕ} (φ : X → TauCeti.ComplexProjectiveSpace n)
    (x y : X) : fidelityKernel φ x y = projectiveTransitionProb (φ x) (φ y) := by
  unfold fidelityKernel; rfl

@[grind =]
theorem fidelityKernel_eq_innerNorm_sq {X : Type*} {n : ℕ}
    (φ : X → TauCeti.ComplexProjectiveSpace n) (x y : X) :
    fidelityKernel φ x y = TauCeti.ComplexProjectiveSpace.innerNorm (φ x) (φ y) ^ 2 := by
  rw [fidelityKernel_def, projectiveTransitionProb_def]

/-- `fidelityKernel` agrees with Uhlmann `fidelity` on the associated pure-state density
matrices. -/
theorem fidelityKernel_eq_fidelity {X : Type*} {n : ℕ}
    (φ : X → TauCeti.ComplexProjectiveSpace n) (x y : X) :
    fidelityKernel φ x y = fidelity (pureDensityMatrix (φ x)) (pureDensityMatrix (φ y)) := by
  rw [fidelityKernel_eq_innerNorm_sq, fidelity_pureDensityMatrix]

/-- Symmetry of the quantum fidelity kernel: `K(x, y) = K(y, x)`. -/
theorem fidelityKernel_comm {X : Type*} {n : ℕ}
    (φ : X → TauCeti.ComplexProjectiveSpace n) (x y : X) :
    fidelityKernel φ x y = fidelityKernel φ y x := by
  rw [fidelityKernel_eq_innerNorm_sq, fidelityKernel_eq_innerNorm_sq,
    TauCeti.ComplexProjectiveSpace.innerNorm_comm]

/-- Non-negativity of the quantum fidelity kernel: `0 ≤ K(x, y)`. -/
theorem fidelityKernel_nonneg {X : Type*} {n : ℕ}
    (φ : X → TauCeti.ComplexProjectiveSpace n) (x y : X) : 0 ≤ fidelityKernel φ x y := by
  rw [fidelityKernel_def]; exact projectiveTransitionProb_nonneg (φ x) (φ y)

/-- Unit upper bound of the quantum fidelity kernel: `K(x, y) ≤ 1`. -/
theorem fidelityKernel_le_one {X : Type*} {n : ℕ}
    (φ : X → TauCeti.ComplexProjectiveSpace n) (x y : X) : fidelityKernel φ x y ≤ 1 := by
  rw [fidelityKernel_def]; exact projectiveTransitionProb_le_one (φ x) (φ y)

/-- Unit diagonal normalization of the quantum fidelity kernel: `K(x, x) = 1`. -/
@[simp, grind =]
theorem fidelityKernel_self {X : Type*} {n : ℕ}
    (φ : X → TauCeti.ComplexProjectiveSpace n) (x : X) : fidelityKernel φ x x = 1 := by
  simp [fidelityKernel_eq_innerNorm_sq]

/-- Mercer positive-semidefiniteness of the quantum fidelity kernel: for every finite family of
sample points `pts : ι → X`, the Gram matrix `(K(pts i, pts j))_{i, j}` is positive
semidefinite. -/
theorem posSemidef_fidelityKernel_gram {X ι : Type*} [Finite ι] {n : ℕ}
    (φ : X → TauCeti.ComplexProjectiveSpace n) (pts : ι → X) :
    (Matrix.of fun i j : ι ↦ (fidelityKernel φ (pts i) (pts j) : ℂ)).PosSemidef := by
  cases nonempty_fintype ι
  let K : Matrix ι ι ℂ := Matrix.of fun i j : ι ↦ (fidelityKernel φ (pts i) (pts j) : ℂ)
  have hHerm : K.IsHermitian := by
    ext i j; simp [K, Matrix.conjTranspose_apply, fidelityKernel_comm φ (pts j) (pts i)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun c ↦ ?_
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ∑ j : ι, c j • pureDensityMatrix (φ (pts j))
  have hMconj : Mᴴ = ∑ i : ι, star (c i) • pureDensityMatrix (φ (pts i)) := by
    simp only [M, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      (isHermitian_pureDensityMatrix _).eq]
  have hquad : star c ⬝ᵥ K *ᵥ c = (Mᴴ * M).trace := by
    rw [hMconj, show (∑ i : ι, star (c i) • pureDensityMatrix (φ (pts i))) * M =
      ∑ i : ι, ∑ j : ι, (star (c i) * c j) •
        (pureDensityMatrix (φ (pts i)) * pureDensityMatrix (φ (pts j))) by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [M, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]]
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_pureDensityMatrix_mul,
      dotProduct, Matrix.mulVec, K, Matrix.of_apply, Pi.star_apply,
      fidelityKernel_eq_innerNorm_sq, Complex.ofReal_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htr : (Mᴴ * M).trace =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ((‖M b a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RCLike.star_def, mul_comm, RCLike.mul_conj]; norm_cast
  rw [hquad, htr]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Complex.zero_le_real.mpr (sq_nonneg _)

/-- Exact mean `𝔼[projectiveTransitionProb(p, q)] = 1 / (n + 1)` under two independent Haar-random
projective states. -/
theorem integral_projectiveTransitionProb_haarProjPairMeasure (n : ℕ) :
    ∫ pq, projectiveTransitionProb pq.1 pq.2 ∂(haarProjPairMeasure n) = 1 / (n + 1 : ℝ) := by
  simp_rw [projectiveTransitionProb_def]; exact integral_innerNorm_sq_haarProjPairMeasure n

/-- Exponential concentration of `projectiveTransitionProb` near zero (`1 ≤ n`, `δ ≥ 0`):
`ℙ(|⟨p | q⟩|² > δ) ≤ exp (-n * δ)`. -/
theorem haarProjPairMeasure_projectiveTransitionProb_gt_le {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (haarProjPairMeasure n).real {pq | δ < projectiveTransitionProb pq.1 pq.2} ≤
      Real.exp (-(n : ℝ) * δ) := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have hempty :
        {pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n |
          δ < projectiveTransitionProb pq.1 pq.2} = ∅ := by
      ext pq; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (projectiveTransitionProb_le_one pq.1 pq.2).trans hδ1
    rw [hempty, measureReal_empty]; positivity
  · have hset :
        {pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n |
          δ < projectiveTransitionProb pq.1 pq.2} =
        (fun pq ↦ TauCeti.ComplexProjectiveSpace.innerNorm pq.1 pq.2 ^ 2) ⁻¹' Ioi δ := by
      ext pq; simp [projectiveTransitionProb_def]
    rw [hset, Measure.real_def, ← Measure.map_apply (measurable_innerNorm_sq n) measurableSet_Ioi,
      map_innerNorm_sq_haarProjPairMeasure hn, ← Measure.real_def,
      measureReal_Ioi_betaMeasure_one_left hn hδ hδ1.le]
    exact one_sub_pow_le_exp_neg_mul hδ1.le n

/-- Quantum kernel concentration under a Haar-distributed feature map: if `μ` is a probability
measure on `X` and `φ : X → ComplexProjectiveSpace n` (`1 ≤ n`) pushes `μ` to `haarProjMeasure n`,
then `𝔼[K(x, y)] = 1 / (n + 1)` and `(μ.prod μ).real {K(x, y) > δ} ≤ exp (-n * δ)` for `δ ≥ 0`. -/
theorem fidelityKernel_concentration_haar {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {φ : X → TauCeti.ComplexProjectiveSpace n}
    (hφ_meas : Measurable φ) (hφ_law : μ.map φ = haarProjMeasure n) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ xy, fidelityKernel φ xy.1 xy.2 ∂(μ.prod μ) = 1 / (n + 1 : ℝ) ∧
      (μ.prod μ).real {xy | δ < fidelityKernel φ xy.1 xy.2} ≤ Real.exp (-(n : ℝ) * δ) := by
  have hprod_map : (μ.prod μ).map (Prod.map φ φ) = haarProjPairMeasure n := by
    rw [haarProjPairMeasure_def, ← hφ_law, Measure.map_prod_map μ μ hφ_meas hφ_meas]
  have hp : Measurable (Prod.map φ φ) := hφ_meas.prodMap hφ_meas
  have hf_cont : Continuous (fun pq : TauCeti.ComplexProjectiveSpace n ×
      TauCeti.ComplexProjectiveSpace n ↦ projectiveTransitionProb pq.1 pq.2) := by
    simp_rw [projectiveTransitionProb_def]
    exact (continuous_pow 2).comp TauCeti.ComplexProjectiveSpace.continuous_innerNorm
  refine ⟨?_, ?_⟩
  · rw [← integral_projectiveTransitionProb_haarProjPairMeasure n, ← hprod_map,
      integral_map hp.aemeasurable hf_cont.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ fidelityKernel_def φ xy.1 xy.2)
  · have hmeas_set : MeasurableSet
        {pq : TauCeti.ComplexProjectiveSpace n × TauCeti.ComplexProjectiveSpace n |
          δ < projectiveTransitionProb pq.1 pq.2} :=
      (isOpen_lt continuous_const hf_cont).measurableSet
    have heq : (μ.prod μ).real {xy | δ < fidelityKernel φ xy.1 xy.2} =
        (haarProjPairMeasure n).real {pq | δ < projectiveTransitionProb pq.1 pq.2} := by
      rw [← hprod_map, Measure.real_def, Measure.real_def, Measure.map_apply hp hmeas_set]; rfl
    rw [heq]; exact haarProjPairMeasure_projectiveTransitionProb_gt_le hn hδ

/-- Uniform entanglement-separation lower bound: `entanglementDist m n p q` always dominates
`|entanglementEntropy m n p - entanglementEntropy m n q|`, even when the overlap `|⟨p | q⟩|²`
vanishes or concentrates near zero. -/
theorem abs_entanglementEntropy_sub_le_entanglementDist (m n : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    |entanglementEntropy m n p - entanglementEntropy m n q| ≤ entanglementDist m n p q := by
  rw [entanglementDist_def]
  conv_lhs => rw [← Real.sqrt_sq (abs_nonneg _)]
  exact Real.sqrt_le_sqrt
    (le_add_of_nonneg_left (sq_nonneg (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)))

/-- Non-vacuous mitigation witness on two qubits (`m = n = 1`): there exist orthogonal pure states
`p, q` (`projectiveTransitionProb p q = 0`, `fubiniStudyDist p q = π / 2`) for which the fidelity
kernel vanishes completely yet `entanglementDist 1 1 p q = √((π / 2) ^ 2 + (log 2) ^ 2) > π / 2`
due to their entanglement-entropy gap `log 2`. -/
theorem exists_orthogonal_rays_entanglementDist_gt_pi_div_two :
    ∃ p q : TauCeti.ComplexProjectiveSpace 3,
      projectiveTransitionProb p q = 0 ∧
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q = Real.pi / 2 ∧
      entanglementDist 1 1 p q = Real.sqrt ((Real.pi / 2) ^ 2 + Real.log 2 ^ 2) ∧
      Real.pi / 2 < entanglementDist 1 1 p q := by
  let e0 : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e1 : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  let p : TauCeti.ComplexProjectiveSpace 3 :=
    bipartiteRay (m := 1) (n := 1) ⟨ketProd e0.1 e1.1, by
      simp [norm_ketProd, norm_eq_of_mem_sphere e0, norm_eq_of_mem_sphere e1]⟩
  have hp_sep : IsSeparableRay 1 1 p := (isSeparableRay_def 1 1 p).mpr ⟨e0, e1, rfl⟩
  have horth : TauCeti.ComplexProjectiveSpace.IsOrthogonal p bellPlusRay := by
    dsimp only [p]
    rw [bellPlusRay_def, bipartiteRay_def, bipartiteRay_def,
      TauCeti.ComplexProjectiveSpace.isOrthogonal_mk_iff, LinearIsometryEquiv.inner_map_map]
    simp [e0, e1, bellPlus_def, bellState_def, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply]
  have hfs : TauCeti.ComplexProjectiveSpace.fubiniStudyDist p bellPlusRay = Real.pi / 2 :=
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_eq_pi_div_two_iff.mpr horth
  have hprob : projectiveTransitionProb p bellPlusRay = 0 := by
    rw [projectiveTransitionProb_def, ← TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist, hfs,
      Real.cos_pi_div_two, zero_pow (by norm_num)]
  have hent : entanglementDist 1 1 p bellPlusRay =
      Real.sqrt ((Real.pi / 2) ^ 2 + Real.log 2 ^ 2) := by
    rw [entanglementDist_def, hfs, hp_sep.entanglementEntropy_eq_zero,
      entanglementEntropy_bellPlusRay, zero_sub, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]
  refine ⟨p, bellPlusRay, hprob, hfs, hent, ?_⟩
  rw [hent]; conv_lhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi / 2)]
  exact Real.sqrt_lt_sqrt (by positivity)
    (lt_add_of_pos_right _ (sq_pos_of_pos (Real.log_pos one_lt_two)))

end QuantumMachineLearningKernel

end Papers.arxiv_2603_00406
