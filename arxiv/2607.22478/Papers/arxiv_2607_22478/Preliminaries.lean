module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaibo Hu, Jindong Wang, Jinchao Xu,
   "ReLU$^k$ Neural de Rham Complexes", arXiv:2607.22478, https://arxiv.org/abs/2607.22478.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ExteriorCalculus.PolynomialForms
public import PaperLib.NumericalAnalysis.SimplexSpline.SmoothingCofactor
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Preliminaries: $\mathrm{ReLU}^k$ Ridge Neurons, Covectors, and Linearized Spaces

Foundational constructions for shallow $\mathrm{ReLU}^k$ neural networks on an open domain
$\Omega \subseteq \mathbb{R}^d$, using canonical `EuclideanSpace` coordinates,
`SimplexSpline.posPow`, `ExteriorCalculus.polyScalar`, and `AEEqFun`.

## Main declarations

* `Papers.arxiv_2607_22478.augCoord`, `Papers.arxiv_2607_22478.neuronWeight`,
  `Papers.arxiv_2607_22478.neuronBias`, `Papers.arxiv_2607_22478.ridgeAffine`,
  `Papers.arxiv_2607_22478.ridgeParam`, `Papers.arxiv_2607_22478.shallowNetworkSet`,
  `Papers.arxiv_2607_22478.shallowNetworkSubmodule`: augmented coordinates
  $\widetilde{x} = (x, 1)$, weight/bias projections, affine ridge functionals, and shallow
  neural network spaces.
* `Papers.arxiv_2607_22478.posPow_mul_of_pos`,
  `Papers.arxiv_2607_22478.lipschitzWith_posPow_one`,
  `Papers.arxiv_2607_22478.locallyLipschitz_posPow_succ`,
  `Papers.arxiv_2607_22478.measurable_posPow`,
  `Papers.arxiv_2607_22478.locallyIntegrableOn_posPow_ridgeAffine`,
  `Papers.arxiv_2607_22478.measure_ridgeAffine_eq_zero_of_ne_zero`: homogeneity, Lipschitz and
  local integrability properties of $\mathrm{ReLU}^k$ ridges, and hyperplane nullity.
* `Papers.arxiv_2607_22478.coordOneForm`, `Papers.arxiv_2607_22478.ridgeCovector`,
  `Papers.arxiv_2607_22478.ridgeCovector_eq_sum_coordOneForm`,
  `Papers.arxiv_2607_22478.extDeriv_ridgeAffine_zeroForm`: coordinate one-forms $ds_j$ and ridge
  covectors $\sum_j \omega_j \, ds_j$.
* `Papers.arxiv_2607_22478.ridgeActivationOn`,
  `Papers.arxiv_2607_22478.neuronActivationOn`,
  `Papers.arxiv_2607_22478.ridgeLinearizedSpaceOn`,
  `Papers.arxiv_2607_22478.linearizedSpaceOn`,
  `Papers.arxiv_2607_22478.polySpaceOn`, `Papers.arxiv_2607_22478.ridgeActivationAE`,
  `Papers.arxiv_2607_22478.neuronActivationAE`,
  `Papers.arxiv_2607_22478.ridgeLinearizedSpaceAE`,
  `Papers.arxiv_2607_22478.linearizedSpaceAE`, `Papers.arxiv_2607_22478.polySpaceAE`,
  `Papers.arxiv_2607_22478.eqOn_zero_of_ae_restrict_eq_zero`,
  `Papers.arxiv_2607_22478.linearIndependent_ridgeActivationOn_of_ae`,
  `Papers.arxiv_2607_22478.linearIndependent_ridgeActivationAE_iff_on`: linearized neural
  spaces and polynomial subspaces on $\Omega$ and in `AEEqFun`, together with a.e./pointwise
  linear independence equivalence for $r \ge 1$.

## Source correspondence

Corresponds to Section 2 (`\ref{sec:prelim}`) of `arXiv:2607.22478`:
* Normalized neuron parameters, ridge functions, and shallow network spaces (`augCoord`,
  `neuronWeight`, `neuronBias`, `ridgeAffine`, `ridgeParam`, `shallowNetworkSet`,
  `shallowNetworkSubmodule`).
* $\mathrm{ReLU}^k$ activation regularity and hyperplane nullity via `SimplexSpline.posPow`.
* Coordinate one-forms and ridge covectors (`coordOneForm`, `ridgeCovector`).
* Linearized neural network spaces and polynomial spaces $\mathcal{P}_r(\Omega)$
  (`linearizedSpaceOn`, `linearizedSpaceAE`, `polySpaceOn`, `polySpaceAE`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_22478

open MeasureTheory TopologicalSpace

/-! ### Section 1: Normalized Neuron Parameters and Affine Ridge Functions -/

section Parameters

/-- Augmented coordinate embedding `x ↦ (x, 1)` from `ℝ^d` into `ℝ^(d + 1)`. -/
def augCoord {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm (Fin.snoc x 1)

theorem augCoord_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    augCoord x = (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm (Fin.snoc x 1) := (rfl)

@[simp, grind =]
theorem augCoord_castSucc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    augCoord x j.castSucc = x j := by
  simp [augCoord_def]

@[simp, grind =]
theorem augCoord_last {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    augCoord x (Fin.last d) = 1 := by
  simp [augCoord_def]

/-- Weight vector `ω ∈ ℝ^d` extracted from the first `d` coordinates of `θ ∈ ℝ^(d + 1)`. -/
def neuronWeight {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ θ j.castSucc)

theorem neuronWeight_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    neuronWeight θ = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ θ j.castSucc) := (rfl)

@[simp, grind =]
theorem neuronWeight_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d) :
    neuronWeight θ j = θ j.castSucc := (rfl)

/-- Scalar bias `b ∈ ℝ` extracted from the last coordinate of `θ ∈ ℝ^(d + 1)`. -/
def neuronBias {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := θ (Fin.last d)

theorem neuronBias_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    neuronBias θ = θ (Fin.last d) := (rfl)

theorem eq_of_neuronWeight_eq_of_neuronBias_eq {d : ℕ}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin (d + 1))}
    (hw : neuronWeight θ₁ = neuronWeight θ₂) (hb : neuronBias θ₁ = neuronBias θ₂) :
    θ₁ = θ₂ := by
  ext i
  cases i using Fin.lastCases with
  | last => simpa [neuronBias_def] using hb
  | cast j => simpa [neuronWeight_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hw

@[simp]
theorem neuronWeight_neg {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    neuronWeight (-θ) = -neuronWeight θ := by
  ext j; simp [neuronWeight_apply]

@[simp]
theorem neuronBias_neg {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    neuronBias (-θ) = -neuronBias θ := by
  simp [neuronBias_def]

@[simp]
theorem neuronWeight_smul {d : ℕ} (c : ℝ) (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    neuronWeight (c • θ) = c • neuronWeight θ := by
  ext j; simp [neuronWeight_apply]

@[simp]
theorem neuronBias_smul {d : ℕ} (c : ℝ) (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    neuronBias (c • θ) = c * neuronBias θ := by
  simp [neuronBias_def]

theorem norm_sq_eq_norm_neuronWeight_sq_add_neuronBias_sq {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖θ‖ ^ 2 = ‖neuronWeight θ‖ ^ 2 + neuronBias θ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [neuronWeight_apply, neuronBias_def]

/-- Affine ridge functional `x ↦ ⟪ω, x⟫ + b` on `ℝ^d`. -/
def ridgeAffine {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ ω x + b

theorem ridgeAffine_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ridgeAffine ω b = fun x ↦ inner ℝ ω x + b := (rfl)

@[simp, grind =]
theorem ridgeAffine_apply {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ridgeAffine ω b x = inner ℝ ω x + b := (rfl)

/-- Parameterized affine ridge functional `x ↦ ⟪neuronWeight θ, x⟫ + neuronBias θ`. -/
def ridgeParam {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ridgeAffine (neuronWeight θ) (neuronBias θ) x

theorem ridgeParam_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1))) :
    ridgeParam θ = ridgeAffine (neuronWeight θ) (neuronBias θ) := (rfl)

@[simp, grind =]
theorem ridgeParam_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ridgeParam θ x = ridgeAffine (neuronWeight θ) (neuronBias θ) x := (rfl)

theorem ridgeParam_eq_inner_augCoord {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ridgeParam θ x = inner ℝ θ (augCoord x) := by
  rw [ridgeParam_apply, ridgeAffine_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, augCoord_castSucc, augCoord_last,
    neuronWeight_apply, neuronBias_def, one_mul]

theorem hasFDerivAt_ridgeAffine {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (ridgeAffine ω b) (innerSL ℝ ω) x := by
  simpa [ridgeAffine_def] using (innerSL ℝ ω).hasFDerivAt.add_const b

@[simp]
theorem fderiv_ridgeAffine {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (ridgeAffine ω b) x = innerSL ℝ ω :=
  (hasFDerivAt_ridgeAffine ω b x).fderiv

theorem contDiff_ridgeAffine {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ContDiff ℝ ⊤ (ridgeAffine ω b) := by
  rw [ridgeAffine_def]
  exact (innerSL ℝ ω).contDiff.add contDiff_const

theorem lipschitzWith_ridgeAffine {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    LipschitzWith ‖ω‖₊ (ridgeAffine ω b) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [Real.dist_eq, ridgeAffine_apply, ridgeAffine_apply, add_sub_add_right_eq_sub,
    ← inner_sub_right, ← Real.norm_eq_abs, coe_nnNorm, dist_eq_norm]
  exact norm_inner_le_norm ω (x - y)

theorem mem_polyScalar_ridgeAffine {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ridgeAffine ω b ∈ ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) 1 := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ ω x) ∈
      ExteriorCalculus.homogPolyScalarAt (EuclideanSpace ℝ (Fin d)) 0 1 := by
    simpa [sub_zero] using ExteriorCalculus.prod_mem_homogPolyScalarAt 0
      (fun _ : Fin 1 ↦ innerSL ℝ ω)
  have h2 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ b) ∈
      ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) 1 :=
    ExteriorCalculus.const_mem_polyScalar 1 b
  rw [ridgeAffine_def]
  exact Submodule.add_mem _ (ExteriorCalculus.homogPolyScalarAt_le_polyScalar 0 le_rfl h1) h2

/-- The set of finite linear combinations of ridge activations `x ↦ φ (⟪ωᵢ, x⟫ + bᵢ)`. -/
def shallowNetworkSet (d : ℕ) (φ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ (n : ℕ) (a : Fin n → ℝ) (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
    f = fun x ↦ ∑ i, a i * φ (ridgeAffine (ω i) (b i) x)}

theorem shallowNetworkSet_def (d : ℕ) (φ : ℝ → ℝ) :
    shallowNetworkSet d φ =
      {f | ∃ (n : ℕ) (a : Fin n → ℝ) (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
        f = fun x ↦ ∑ i, a i * φ (ridgeAffine (ω i) (b i) x)} := (rfl)

@[simp, grind =]
theorem mem_shallowNetworkSet_iff {d : ℕ} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ shallowNetworkSet d φ ↔
      ∃ (n : ℕ) (a : Fin n → ℝ) (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
        f = fun x ↦ ∑ i, a i * φ (ridgeAffine (ω i) (b i) x) := by
  rw [shallowNetworkSet_def]; rfl

/-- The linear span of ridge activations `x ↦ φ (⟪ω, x⟫ + b)` on `ℝ^d`. -/
def shallowNetworkSubmodule (d : ℕ) (φ : ℝ → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ {g | ∃ (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ), g = fun x ↦ φ (ridgeAffine ω b x)}

theorem shallowNetworkSubmodule_def (d : ℕ) (φ : ℝ → ℝ) :
    shallowNetworkSubmodule d φ =
      Submodule.span ℝ
        {g | ∃ (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ), g = fun x ↦ φ (ridgeAffine ω b x)} := (rfl)

theorem coe_shallowNetworkSubmodule_eq_shallowNetworkSet (d : ℕ) (φ : ℝ → ℝ) :
    (shallowNetworkSubmodule d φ : Set (EuclideanSpace ℝ (Fin d) → ℝ)) = shallowNetworkSet d φ := by
  ext f
  rw [SetLike.mem_coe, shallowNetworkSubmodule_def, mem_shallowNetworkSet_iff]
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨ω, b, rfl⟩
      exact ⟨1, fun _ ↦ 1, fun _ ↦ ω, fun _ ↦ b, by ext x; simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by ext x; simp⟩
    · rintro _ _ _ _ ⟨n₁, a₁, ω₁, b₁, rfl⟩ ⟨n₂, a₂, ω₂, b₂, rfl⟩
      refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append ω₁ ω₂, Fin.append b₁ b₂, ?_⟩
      ext x
      simp only [Pi.add_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    · rintro c _ _ ⟨n, a, ω, b, rfl⟩
      refine ⟨n, fun i ↦ c * a i, ω, b, ?_⟩
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · rintro ⟨n, a, ω, b, rfl⟩
    rw [show (fun x ↦ ∑ i, a i * φ (ridgeAffine (ω i) (b i) x)) =
        ∑ i, a i • (fun x ↦ φ (ridgeAffine (ω i) (b i) x)) by
      ext x; simp [Finset.sum_apply, smul_eq_mul]]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨ω i, b i, rfl⟩)

@[simp, grind =]
theorem mem_shallowNetworkSubmodule_iff {d : ℕ} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ shallowNetworkSubmodule d φ ↔ f ∈ shallowNetworkSet d φ := by
  rw [← SetLike.mem_coe, coe_shallowNetworkSubmodule_eq_shallowNetworkSet]

end Parameters

/-! ### Section 2: ReLU$^k$ Activation Regularity and Hyperplane Nullity -/

section ReLURegularity

/-- Positive-homogeneity of degree `k` for `SimplexSpline.posPow k` under positive scaling. -/
theorem posPow_mul_of_pos {k : ℕ} {a : ℝ} (ha : 0 < a) (t : ℝ) :
    SimplexSpline.posPow k (a * t) = a ^ k * SimplexSpline.posPow k t := by
  by_cases ht : 0 ≤ t
  · rw [SimplexSpline.posPow_of_nonneg (mul_nonneg ha.le ht),
      SimplexSpline.posPow_of_nonneg ht, mul_pow]
  · have hlt : t < 0 := not_le.mp ht
    rw [SimplexSpline.posPow_of_neg (mul_neg_of_pos_of_neg ha hlt),
      SimplexSpline.posPow_of_neg hlt, mul_zero]

theorem posPow_ridgeParam_eq_posPow_inner_augCoord {d : ℕ} (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin (d + 1))) (x : EuclideanSpace ℝ (Fin d)) :
    SimplexSpline.posPow k (ridgeParam θ x) =
      SimplexSpline.posPow k (inner ℝ θ (augCoord x)) := by
  rw [ridgeParam_eq_inner_augCoord]

theorem lipschitzWith_posPow_one : LipschitzWith 1 (SimplexSpline.posPow 1) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, SimplexSpline.posPow_succ_eq_max_pow,
    zero_add, pow_one]
  rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht
  · simp [max_eq_right hs, max_eq_right ht]
  · rw [max_eq_right hs, max_eq_left ht, zero_sub, abs_neg, abs_of_nonneg ht,
      abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]
    linarith
  · rw [max_eq_left hs, max_eq_right ht, sub_zero, abs_of_nonneg hs,
      abs_of_nonneg (sub_nonneg.mpr (ht.trans hs))]
    linarith
  · simp [max_eq_left hs, max_eq_left ht]

theorem locallyLipschitz_posPow_succ (m : ℕ) :
    LocallyLipschitz (SimplexSpline.posPow (m + 1)) := by
  cases m with
  | zero => exact lipschitzWith_posPow_one.locallyLipschitz
  | succ m =>
    have hc : ContDiff ℝ 1 (SimplexSpline.posPow (m + 2)) :=
      (SimplexSpline.contDiff_posPow_succ (m + 1)).of_le (by simp)
    exact hc.locallyLipschitz

theorem locallyLipschitz_posPow_ridgeAffine_succ {d : ℕ}
    (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (m : ℕ) :
    LocallyLipschitz (fun x ↦ SimplexSpline.posPow (m + 1) (ridgeAffine ω b x)) :=
  (locallyLipschitz_posPow_succ m).comp (lipschitzWith_ridgeAffine ω b).locallyLipschitz

theorem measurable_posPow (r : ℕ) : Measurable (SimplexSpline.posPow r) := by
  cases r with
  | zero =>
    rw [show SimplexSpline.posPow 0 = fun t ↦ if 0 ≤ t then (1 : ℝ) else 0 by
      ext t; simp [SimplexSpline.posPow_def]]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  | succ m => exact (SimplexSpline.continuous_posPow_succ m).measurable

theorem aestronglyMeasurable_posPow_ridgeAffine {d : ℕ} (ω : EuclideanSpace ℝ (Fin d))
    (b : ℝ) (r : ℕ) {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    AEStronglyMeasurable (fun x ↦ SimplexSpline.posPow r (ridgeAffine ω b x)) μ :=
  ((measurable_posPow r).comp
    (lipschitzWith_ridgeAffine ω b).continuous.measurable).aestronglyMeasurable

theorem locallyIntegrableOn_posPow_ridgeAffine {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) (r : ℕ) :
    LocallyIntegrableOn (fun x ↦ SimplexSpline.posPow r (ridgeAffine ω b x)) Ω volume := by
  cases r with
  | zero =>
    refine ((locallyIntegrable_const (1 : ℝ)).mono
      (aestronglyMeasurable_posPow_ridgeAffine ω b 0) ?_).locallyIntegrableOn Ω
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [Real.norm_eq_abs, SimplexSpline.posPow_def]
    split_ifs <;> norm_num
  | succ m =>
    exact ((SimplexSpline.continuous_posPow_succ m).comp
      (lipschitzWith_ridgeAffine ω b).continuous).locallyIntegrable.locallyIntegrableOn Ω

theorem isClosed_ridgeAffine_eq_zero {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ridgeAffine ω b x = 0} :=
  isClosed_singleton.preimage (lipschitzWith_ridgeAffine ω b).continuous

theorem measure_ridgeAffine_eq_zero_of_ne_zero {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ≠ 0) (b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ridgeAffine ω b x = 0} = 0 := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {x | ridgeAffine ω b x = 0}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [Set.mem_ofPred_eq, ridgeAffine_apply] at hp₁ hp₂ hp₃ ⊢
        simp only [vadd_eq_add, vsub_eq_sub, inner_add_right, inner_smul_right,
          inner_sub_right]
        have hsub : inner ℝ ω p₁ - inner ℝ ω p₂ = 0 := by linarith
        rw [hsub, mul_zero, zero_add]
        exact hp₃ }
  have hne : H ≠ ⊤ := by
    intro htop
    let x₀ : EuclideanSpace ℝ (Fin d) := ((1 - b) / ‖ω‖ ^ 2) • ω
    have hx₀ : x₀ ∈ H := htop ▸ Set.mem_univ x₀
    have hnorm : ‖ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hω)
    have heval : ridgeAffine ω b x₀ = 1 := by
      simp only [x₀, ridgeAffine_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hnorm]
      ring
    have hzero : ridgeAffine ω b x₀ = 0 := hx₀
    linarith
  exact Measure.addHaar_affineSubspace volume H hne

end ReLURegularity

/-! ### Section 3: Coordinate One-Forms and Ridge Covectors -/

section RidgeCovectors

/-- Coordinate one-form `ds_j` on `ℝ^d`. -/
def coordOneForm {d : ℕ} (j : Fin d) : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) ℝ 0 (EuclideanSpace.proj j)

theorem coordOneForm_def {d : ℕ} (j : Fin d) :
    coordOneForm j =
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) ℝ 0
        (EuclideanSpace.proj j) := (rfl)

@[simp, grind =]
theorem coordOneForm_apply {d : ℕ} (j : Fin d) (v : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    coordOneForm j v = v 0 j := (rfl)

/-- Constant covector `∑ j, ω j • ds_j = ⟪ω, ·⟫` associated to `ω ∈ ℝ^d`. -/
def ridgeCovector {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) ℝ 0 (innerSL ℝ ω)

theorem ridgeCovector_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) :
    ridgeCovector ω =
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) ℝ 0 (innerSL ℝ ω) :=
  (rfl)

@[simp, grind =]
theorem ridgeCovector_apply {d : ℕ} (ω : EuclideanSpace ℝ (Fin d))
    (v : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    ridgeCovector ω v = inner ℝ ω (v 0) := (rfl)

@[simp, grind =]
theorem ridgeCovector_eq_zero_iff {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) :
    ridgeCovector ω = 0 ↔ ω = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun α : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ α (fun _ ↦ ω)) h
    simpa [ridgeCovector_apply, inner_self_eq_zero] using h0
  · rintro rfl
    ext v
    simp [ridgeCovector_apply]

theorem ridgeCovector_eq_sum_coordOneForm {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) :
    ridgeCovector ω = ∑ j : Fin d, ω j • coordOneForm j := by
  ext v
  simp only [ridgeCovector_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, coordOneForm_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, mul_comm]

theorem extDeriv_ridgeAffine_zeroForm {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin d))
      (Fin 0) (ridgeAffine ω b y)) x = ridgeCovector ω := by
  rw [extDeriv_constOfIsEmpty, fderiv_ridgeAffine, ridgeCovector_def]

end RidgeCovectors

/-! ### Section 4: Linearized Network Spaces and Polynomial Spaces on `Ω` -/

section LinearizedAndPolySpaces

/-- Pointwise `r`-th ReLU ridge activation `x ↦ (⟪ω i, x⟫ + b i)_+^r` restricted to `Ω`. -/
def ridgeActivationOn {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ) (i : Fin n) : Ω → ℝ :=
  fun x ↦ SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x.1)

theorem ridgeActivationOn_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ) (i : Fin n) :
    ridgeActivationOn Ω ω b r i =
      fun x ↦ SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x.1) := (rfl)

@[simp, grind =]
theorem ridgeActivationOn_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ) (i : Fin n) (x : Ω) :
    ridgeActivationOn Ω ω b r i x = SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x.1) := (rfl)

/-- Pointwise `r`-th ReLU activation generated by parameter family `θ : Fin n → ℝ^(d + 1)`. -/
def neuronActivationOn {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) : Fin n → (Ω → ℝ) :=
  ridgeActivationOn Ω (fun i ↦ neuronWeight (θ i)) (fun i ↦ neuronBias (θ i)) r

theorem neuronActivationOn_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) :
    neuronActivationOn Ω θ r =
      ridgeActivationOn Ω (fun i ↦ neuronWeight (θ i)) (fun i ↦ neuronBias (θ i)) r := (rfl)

@[simp, grind =]
theorem neuronActivationOn_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) (i : Fin n) (x : Ω) :
    neuronActivationOn Ω θ r i x =
      SimplexSpline.posPow r (ridgeParam (θ i) x.1) := (rfl)

/-- Linearized space `span_ℝ {x ↦ (⟪ωᵢ, x⟫ + bᵢ)_+^r}` as a submodule of `Ω → ℝ`. -/
def ridgeLinearizedSpaceOn {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Set.range (ridgeActivationOn Ω ω b r))

theorem ridgeLinearizedSpaceOn_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ) :
    ridgeLinearizedSpaceOn Ω ω b r = Submodule.span ℝ (Set.range (ridgeActivationOn Ω ω b r)) :=
  (rfl)

/-- Linearized neural space `L_n^r(Θ)` on `Ω` as a submodule of `Ω → ℝ`. -/
def linearizedSpaceOn {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Set.range (neuronActivationOn Ω θ r))

theorem linearizedSpaceOn_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) :
    linearizedSpaceOn Ω θ r = Submodule.span ℝ (Set.range (neuronActivationOn Ω θ r)) := (rfl)

theorem linearizedSpaceOn_eq_ridgeLinearizedSpaceOn {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) :
    linearizedSpaceOn Ω θ r =
      ridgeLinearizedSpaceOn Ω (fun i ↦ neuronWeight (θ i)) (fun i ↦ neuronBias (θ i)) r := (rfl)

/-- Polynomial space `𝒫_r(Ω)` of restrictions of degree `≤ r` polynomials to `Ω`. -/
def polySpaceOn {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ) :
    Submodule ℝ (Ω → ℝ) :=
  (ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r).map
    ({ toFun := fun f x ↦ f x.1
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (Ω → ℝ))

theorem polySpaceOn_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ) :
    polySpaceOn Ω r =
      (ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r).map
        ({ toFun := fun f x ↦ f x.1
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (Ω → ℝ)) := (rfl)

theorem mem_polySpaceOn_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {r : ℕ}
    {g : Ω → ℝ} :
    g ∈ polySpaceOn Ω r ↔
      ∃ f ∈ ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r, g = fun x : Ω ↦ f x.1 := by
  rw [polySpaceOn_def, Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩

/-- `r`-th ReLU ridge activation as an `AEEqFun` class on `Ω`. -/
def ridgeActivationAE {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ) (i : Fin n) :
    AEEqFun (EuclideanSpace ℝ (Fin d)) ℝ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  AEEqFun.mk (fun x ↦ SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x))
    (aestronglyMeasurable_posPow_ridgeAffine (ω i) (b i) r)

theorem ridgeActivationAE_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ) (i : Fin n) :
    ridgeActivationAE Ω ω b r i =
      AEEqFun.mk (fun x ↦ SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x))
        (aestronglyMeasurable_posPow_ridgeAffine (ω i) (b i) r) := (rfl)

theorem ridgeActivationAE_coe_ae {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ) (i : Fin n) :
    (ridgeActivationAE Ω ω b r i : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x) := by
  rw [ridgeActivationAE_def]
  exact AEEqFun.coeFn_mk _ _

/-- `r`-th ReLU activation family `θ : Fin n → ℝ^(d + 1)` as `AEEqFun` classes on `Ω`. -/
def neuronActivationAE {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) :
    Fin n →
      AEEqFun (EuclideanSpace ℝ (Fin d)) ℝ
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ridgeActivationAE Ω (fun i ↦ neuronWeight (θ i)) (fun i ↦ neuronBias (θ i)) r

theorem neuronActivationAE_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) :
    neuronActivationAE Ω θ r =
      ridgeActivationAE Ω (fun i ↦ neuronWeight (θ i)) (fun i ↦ neuronBias (θ i)) r := (rfl)

theorem neuronActivationAE_coe_ae {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) (i : Fin n) :
    (neuronActivationAE Ω θ r i : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ SimplexSpline.posPow r (ridgeParam (θ i) x) := by
  rw [neuronActivationAE_def]
  exact ridgeActivationAE_coe_ae Ω _ _ r i

/-- Linearized ridge space as a submodule of `AEEqFun` on `Ω`. -/
def ridgeLinearizedSpaceAE {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ) :
    Submodule ℝ
      (AEEqFun (EuclideanSpace ℝ (Fin d)) ℝ
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  Submodule.span ℝ (Set.range (ridgeActivationAE Ω ω b r))

theorem ridgeLinearizedSpaceAE_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ) :
    ridgeLinearizedSpaceAE Ω ω b r = Submodule.span ℝ (Set.range (ridgeActivationAE Ω ω b r)) :=
  (rfl)

/-- Linearized neural space `L_n^r(Θ)` as a submodule of `AEEqFun` on `Ω`. -/
def linearizedSpaceAE {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) :
    Submodule ℝ
      (AEEqFun (EuclideanSpace ℝ (Fin d)) ℝ
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  Submodule.span ℝ (Set.range (neuronActivationAE Ω θ r))

theorem linearizedSpaceAE_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) :
    linearizedSpaceAE Ω θ r = Submodule.span ℝ (Set.range (neuronActivationAE Ω θ r)) := (rfl)

theorem linearizedSpaceAE_eq_ridgeLinearizedSpaceAE {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ) :
    linearizedSpaceAE Ω θ r =
      ridgeLinearizedSpaceAE Ω (fun i ↦ neuronWeight (θ i)) (fun i ↦ neuronBias (θ i)) r := (rfl)

/-- Polynomial space `𝒫_r(Ω)` as a submodule of `AEEqFun` on `Ω`. -/
def polySpaceAE {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ) :
    Submodule ℝ
      (AEEqFun (EuclideanSpace ℝ (Fin d)) ℝ
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  LinearMap.range
    ({ toFun := fun f : ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r ↦
         AEEqFun.mk f.1
           (ExteriorCalculus.contDiff_of_mem_polyScalar f.2).continuous.aestronglyMeasurable
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r →ₗ[ℝ]
        AEEqFun (EuclideanSpace ℝ (Fin d)) ℝ
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

theorem polySpaceAE_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (r : ℕ) :
    polySpaceAE Ω r =
      LinearMap.range
        ({ toFun := fun f : ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r ↦
             AEEqFun.mk f.1
               (ExteriorCalculus.contDiff_of_mem_polyScalar f.2).continuous.aestronglyMeasurable
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r →ₗ[ℝ]
            AEEqFun (EuclideanSpace ℝ (Fin d)) ℝ
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := (rfl)

theorem mem_polySpaceAE_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {r : ℕ}
    {u : AEEqFun (EuclideanSpace ℝ (Fin d)) ℝ
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    u ∈ polySpaceAE Ω r ↔
      ∃ f ∈ ExteriorCalculus.polyScalar (EuclideanSpace ℝ (Fin d)) r,
        ∃ hf : AEStronglyMeasurable f (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          u = AEEqFun.mk f hf := by
  rw [polySpaceAE_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, _, rfl⟩
  · rintro ⟨f, hf, hmeas, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩

/-- A function continuous on an open set `Ω` that vanishes a.e. on `Ω` vanishes everywhere on
`Ω`. -/
theorem eqOn_zero_of_ae_restrict_eq_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContinuousOn f Ω)
    (hae : f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), f x = 0 :=
  Measure.eqOn_open_of_ae_eq hae Ω.isOpen hf continuousOn_const

theorem linearIndependent_ridgeActivationOn_of_ae {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (r : ℕ)
    (hAE : LinearIndependent ℝ (ridgeActivationAE Ω ω b r)) :
    LinearIndependent ℝ (ridgeActivationOn Ω ω b r) := by
  rw [Fintype.linearIndependent_iff] at hAE
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply hAE c
  apply AEEqFun.ext
  have hsum : (⇑(∑ i : Fin n, c i • ridgeActivationAE Ω ω b r i)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin n, c i * SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x) := by
    refine (AEEqFun.coeFn_fun_finsetSum Finset.univ _).trans ?_
    have hterm : ∀ i : Fin n,
        (fun x ↦ (c i • ridgeActivationAE Ω ω b r i) x) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ c i * SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x) := fun i ↦ by
      filter_upwards [AEEqFun.coeFn_smul (c i) (ridgeActivationAE Ω ω b r i),
        ridgeActivationAE_coe_ae Ω ω b r i] with x hx1 hx2
      simp only [Pi.smul_apply, smul_eq_mul] at hx1 ⊢
      rw [hx1, hx2]
    filter_upwards [Filter.eventually_all.mpr hterm] with x hx
    exact Finset.sum_congr rfl fun i _ ↦ hx i
  have hzero : (fun x ↦ ∑ i : Fin n, c i * SimplexSpline.posPow r (ridgeAffine (ω i) (b i) x)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    refine ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hpt := congrArg (fun g : Ω → ℝ ↦ g ⟨x, hx⟩) hc
    simpa [ridgeActivationOn_apply] using hpt
  exact hsum.trans (hzero.trans AEEqFun.coeFn_zero.symm)

theorem linearIndependent_ridgeActivationAE_iff_on {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    LinearIndependent ℝ (ridgeActivationAE Ω ω b r) ↔
      LinearIndependent ℝ (ridgeActivationOn Ω ω b r) := by
  constructor
  · exact linearIndependent_ridgeActivationOn_of_ae Ω ω b r
  · intro hOn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [Fintype.linearIndependent_iff] at hOn
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply hOn c
    let f : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∑ i : Fin n, c i * SimplexSpline.posPow (m + 1) (ridgeAffine (ω i) (b i) x)
    have hf_cont : Continuous f := by
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      exact continuous_const.mul ((SimplexSpline.continuous_posPow_succ m).comp
        (lipschitzWith_ridgeAffine (ω i) (b i)).continuous)
    have hf_ae : f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      have h1 : (⇑(∑ i : Fin n, c i • ridgeActivationAE Ω ω b (m + 1) i)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
        refine (AEEqFun.coeFn_fun_finsetSum Finset.univ _).trans ?_
        have hterm : ∀ i : Fin n,
            (fun x ↦ (c i • ridgeActivationAE Ω ω b (m + 1) i) x) =ᵐ[
              volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ c i * SimplexSpline.posPow (m + 1) (ridgeAffine (ω i) (b i) x) := fun i ↦ by
          filter_upwards [AEEqFun.coeFn_smul (c i) (ridgeActivationAE Ω ω b (m + 1) i),
            ridgeActivationAE_coe_ae Ω ω b (m + 1) i] with x hx1 hx2
          simp only [Pi.smul_apply, smul_eq_mul] at hx1 ⊢
          rw [hx1, hx2]
        filter_upwards [Filter.eventually_all.mpr hterm] with x hx
        exact Finset.sum_congr rfl fun i _ ↦ hx i
      have h2 : (⇑(∑ i : Fin n, c i • ridgeActivationAE Ω ω b (m + 1) i)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
        rw [hc]
        exact AEEqFun.coeFn_zero
      exact h1.symm.trans h2
    have hf_on := eqOn_zero_of_ae_restrict_eq_zero Ω hf_cont.continuousOn hf_ae
    ext ⟨x, hx⟩
    simpa [f, ridgeActivationOn_apply] using hf_on x hx

theorem linearIndependent_neuronActivationOn_of_ae {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ)
    (hAE : LinearIndependent ℝ (neuronActivationAE Ω θ r)) :
    LinearIndependent ℝ (neuronActivationOn Ω θ r) :=
  linearIndependent_ridgeActivationOn_of_ae Ω _ _ r hAE

theorem linearIndependent_neuronActivationAE_iff_on {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin (d + 1))) {r : ℕ} (hr : 1 ≤ r) :
    LinearIndependent ℝ (neuronActivationAE Ω θ r) ↔
      LinearIndependent ℝ (neuronActivationOn Ω θ r) :=
  linearIndependent_ridgeActivationAE_iff_on Ω _ _ hr

end LinearizedAndPolySpaces

end Papers.arxiv_2607_22478
