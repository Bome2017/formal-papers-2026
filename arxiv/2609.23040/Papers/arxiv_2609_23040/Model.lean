module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanzhou Chen, Ashwin Pananjady, "Signal
   recovery in the polychromatic computed tomography model: Injectivity and complexity",
   arXiv:2609.23040 (v1), https://arxiv.org/abs/2609.23040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polychromatic and Multimaterial Computed Tomography Forward Models

This module formalizes Section 1 of Xuanzhou Chen and Ashwin Pananjady,
*"Signal recovery in the polychromatic computed tomography model: Injectivity and complexity"*
(`arXiv:2609.23040v1`):

1. **Polychromatic CT forward model**:
   For `W` wavelengths with positive spectral sensitivity coefficients `s : Fin W → ℝ` and
   unknown absorptivity signals `x : Fin W → EuclideanSpace ℝ (Fin d)`, each measurement vector
   `a i : EuclideanSpace ℝ (Fin d)` yields the noiseless observation
   $$y_i = \sum_{j=1}^W s_j \exp(-\langle a_i, x_j \rangle).$$
2. **Monochromatic CT model (`W = 1`)**:
   Logarithmic transformation reduces `y_i = \exp(-\langle a_i, x_1 \rangle)` to the linear
   system `\langle a_i, x_1 \rangle = -\log y_i`, isolating the tight injectivity threshold `n = d`.
3. **Multimaterial decomposition (`x_j = \sum_{m=1}^M \mu_{j,m} \bar{x}_m`, Table 1)**:
   - When `M = W` and the absorption coefficient matrix `μ` is invertible, recovering the basis
     material densities `\bar{x}` is equivalent to recovering `x`.
   - When `M > W` (including `W = 1, M ≥ 2`), `μ` has a nontrivial nullspace and the multimaterial
     forward map is never injective for any sample size `n` or measurement ensemble `a`.
   - In the single-material setting `M = 1` with `s_j > 0` and `\mu_j > 0`, the scalar attenuation
     map `t ↦ \sum_{j=1}^W s_j \exp(-\mu_j t)` is strictly decreasing, so injectivity reduces to
     full column rank of the stacked measurement vectors (tight threshold `n = d`).
4. **Weight-preserving permutation symmetry**:
   The forward model is invariant under any permutation `\sigma` of wavelength labels satisfying
   `s \circ \sigma = s`. In particular, when two spectral weights coincide (`s_0 = s_1`), swapping
   the corresponding signal vectors preserves all measurements for every ensemble.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_23040

open scoped RealInnerProductSpace BigOperators Matrix

/-! ### Section 1.1: Polychromatic CT Forward Model -/

/-- The exponential attenuation nonlinearity $h(u_1, \dots, u_W) = \sum_{j=1}^W s_j \exp(-u_j)$
from the abstract and Equation `\eqref{eq:model}`. -/
def attenuationNonlinearity {W : ℕ} (s : Fin W → ℝ) (u : Fin W → ℝ) : ℝ :=
  ∑ j : Fin W, s j * Real.exp (- u j)

/-- Definitional unfolding of `attenuationNonlinearity`. -/
lemma attenuationNonlinearity_def {W : ℕ} (s : Fin W → ℝ) (u : Fin W → ℝ) :
    attenuationNonlinearity s u = ∑ j : Fin W, s j * Real.exp (- u j) := rfl

/-- Single-measurement noiseless polychromatic CT observation
$\sum_{j=1}^W s_j \exp(-\langle a, x_j \rangle)$ from Equation `\eqref{eq:model}`. -/
def polychromaticObs {W d : ℕ} (s : Fin W → ℝ)
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin W, s j * Real.exp (- ⟪a, x j⟫)

/-- Definitional unfolding of `polychromaticObs`. -/
lemma polychromaticObs_def {W d : ℕ} (s : Fin W → ℝ)
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    polychromaticObs s x a = ∑ j : Fin W, s j * Real.exp (- ⟪a, x j⟫) := rfl

/-- `polychromaticObs` is `attenuationNonlinearity` applied to the inner products
$\langle a, x_j \rangle$. -/
lemma polychromaticObs_eq_attenuationNonlinearity {W d : ℕ} (s : Fin W → ℝ)
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    polychromaticObs s x a = attenuationNonlinearity s (fun j ↦ ⟪a, x j⟫) := rfl

/-- Polychromatic CT forward operator mapping a tuple of `W` signals
`x : Fin W → EuclideanSpace ℝ (Fin d)` to the `n` noiseless observations
`y_i = \sum_{j=1}^W s_j \exp(-\langle a_i, x_j \rangle)`. -/
def polychromaticForward {W d n : ℕ} (s : Fin W → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℝ :=
  polychromaticObs s x (a i)

/-- `polychromaticForward` evaluated at measurement index `i` is `polychromaticObs` at `a i`. -/
lemma polychromaticForward_eq_polychromaticObs {W d n : ℕ} (s : Fin W → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    polychromaticForward s a x i = polychromaticObs s x (a i) := rfl

/-- Definitional unfolding of `polychromaticForward`. -/
lemma polychromaticForward_apply {W d n : ℕ} (s : Fin W → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    polychromaticForward s a x i = ∑ j : Fin W, s j * Real.exp (- ⟪a i, x j⟫) := rfl

/-- Strict positivity of the spectral sensitivity coefficients $s_1, \dots, s_W > 0$. -/
def IsPositiveSpectrum {W : ℕ} (s : Fin W → ℝ) : Prop :=
  ∀ j : Fin W, 0 < s j

/-- Equivalence characterization of `IsPositiveSpectrum`. -/
@[simp]
lemma isPositiveSpectrum_iff {W : ℕ} {s : Fin W → ℝ} :
    IsPositiveSpectrum s ↔ ∀ j : Fin W, 0 < s j := Iff.rfl

/-- Normalized probability spectrum $s_j > 0$ with $\sum_{j=1}^W s_j = 1$ (Section 1, p. 1). -/
def IsProbabilitySpectrum {W : ℕ} (s : Fin W → ℝ) : Prop :=
  IsPositiveSpectrum s ∧ ∑ j : Fin W, s j = 1

/-- Equivalence characterization of `IsProbabilitySpectrum`. -/
@[simp]
lemma isProbabilitySpectrum_iff {W : ℕ} {s : Fin W → ℝ} :
    IsProbabilitySpectrum s ↔ (∀ j : Fin W, 0 < s j) ∧ ∑ j : Fin W, s j = 1 := Iff.rfl

/-- Consistency of a candidate signal tuple `x` with measurements `(a_i, y_i)_{i=1}^n` in the
polychromatic CT model `\eqref{eq:model}`. -/
def IsConsistentPolychromatic {W d n : ℕ} (s : Fin W → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (x : Fin W → EuclideanSpace ℝ (Fin d)) : Prop :=
  polychromaticForward s a x = y

/-- Pointwise characterization of `IsConsistentPolychromatic`. -/
lemma isConsistentPolychromatic_iff {W d n : ℕ} {s : Fin W → ℝ}
    {a : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {x : Fin W → EuclideanSpace ℝ (Fin d)} :
    IsConsistentPolychromatic s a y x ↔
      ∀ i : Fin n, (∑ j : Fin W, s j * Real.exp (- ⟪a i, x j⟫)) = y i :=
  ⟨fun h i ↦ congrFun h i, funext⟩

/-- Every noiseless polychromatic CT observation is strictly positive when `W > 0` and
`IsPositiveSpectrum s`. -/
theorem polychromaticObs_pos {W d : ℕ} [NeZero W] {s : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (x : Fin W → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d)) :
    0 < polychromaticObs s x a := by
  unfold polychromaticObs
  refine Finset.sum_pos (fun j _ ↦ mul_pos (hs j) (Real.exp_pos _)) ?_
  exact ⟨0, Finset.mem_univ 0⟩

/-! ### Section 1.2: Monochromatic Model (`W = 1`) -/

/-- Single-measurement noiseless monochromatic CT observation $y = \exp(-\langle a, x_1
\rangle)$. -/
def monochromaticObs {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (- ⟪a, x₁⟫)

/-- Monochromatic CT forward operator $y_i = \exp(-\langle a_i, x_1 \rangle)$ for $i \in [n]$. -/
def monochromaticForward {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (x₁ : EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℝ :=
  monochromaticObs x₁ (a i)

/-- The polychromatic model with `W = 1` and normalized weight `s 0 = 1` reduces to
`monochromaticForward`. -/
theorem polychromaticForward_fin_one {d n : ℕ} (s : Fin 1 → ℝ) (hs : s 0 = 1)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    polychromaticForward s a x = monochromaticForward a (x 0) := by
  ext i
  simp [polychromaticForward, polychromaticObs, monochromaticForward, monochromaticObs, hs]

/-- Logarithmic transformation of the monochromatic model `\eqref{eq:model_w_is_1}` recovers the
linear measurement $\langle a, x_1 \rangle = -\log y$. -/
@[simp]
theorem neg_log_monochromaticObs {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d)) :
    - Real.log (monochromaticObs x₁ a) = ⟪a, x₁⟫ := by
  simp [monochromaticObs]

/-- Stacked linear measurement operator $A x = (\langle a_i, x \rangle)_{i=1}^n$. -/
def stackedInnerMap {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := ⟪a i, x⟫
  map_add' x y := by ext i; exact inner_add_right (a i) x y
  map_smul' c x := by ext i; exact inner_smul_right (a i) x c

/-- Evaluation of `stackedInnerMap`. -/
@[simp]
lemma stackedInnerMap_apply {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    stackedInnerMap a x i = ⟪a i, x⟫ := rfl

/-- The monochromatic forward model `monochromaticForward a` is injective if and only if the
stacked linear measurement map `stackedInnerMap a` has full column rank (is injective). -/
theorem monochromaticForward_injective_iff {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    Function.Injective (monochromaticForward a) ↔ Function.Injective (stackedInnerMap a) := by
  constructor
  · intro hinj x y hxy
    apply hinj
    ext i
    have hi := congrFun hxy i
    simp only [stackedInnerMap_apply] at hi
    simp [monochromaticForward, monochromaticObs, hi]
  · intro hinj x y hxy
    apply hinj
    ext i
    have hi := congrArg (fun v : Fin n → ℝ ↦ - Real.log (v i)) hxy
    simpa [monochromaticForward] using hi

/-- Exact logarithmic signal reconstruction in the monochromatic model (`W = 1`, `n = d`) when
the measurement vectors form an orthonormal basis `b` of `ℝ^d`. -/
theorem monochromatic_recover_of_orthonormalBasis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (x₁ : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (- Real.log (monochromaticForward b x₁ i)) • b i = x₁ := by
  simp only [monochromaticForward, neg_log_monochromaticObs]
  exact b.sum_repr' x₁

/-- At `n = d`, any orthonormal basis measurement ensemble makes `monochromaticForward`
injective. -/
theorem monochromaticForward_injective_of_orthonormalBasis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Function.Injective (monochromaticForward b) := by
  intro x y hxy
  rw [← monochromatic_recover_of_orthonormalBasis b x,
      ← monochromatic_recover_of_orthonormalBasis b y, hxy]

/-- Conversely, if `n < d`, no measurement ensemble of size `n` can make `monochromaticForward`
injective, establishing that `n = d` is the tight injectivity threshold for `W = 1`. -/
theorem not_injective_monochromaticForward_of_lt {d n : ℕ} (hnd : n < d)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    ¬ Function.Injective (monochromaticForward a) := by
  rw [monochromaticForward_injective_iff]
  intro hinj
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_fin] at hle
  omega

/-! ### Section 1.3: Multimaterial Decomposition and Table 1 Regimes -/

/-- Multimaterial decomposition $x_j = \sum_{m=1}^M \mu_{j,m} \bar{x}_m$ (Section 1, p. 2), where
`μ : Matrix (Fin W) (Fin M) ℝ` is the absorption coefficient matrix and
`xBar : Fin M → EuclideanSpace ℝ (Fin d)` collects the `M` material density vectors. -/
def multimaterialSignal {W M d : ℕ} (μ : Matrix (Fin W) (Fin M) ℝ)
    (xBar : Fin M → EuclideanSpace ℝ (Fin d)) (j : Fin W) : EuclideanSpace ℝ (Fin d) :=
  ∑ m : Fin M, μ j m • xBar m

/-- Coordinatewise evaluation of `multimaterialSignal`. -/
@[simp]
lemma multimaterialSignal_apply {W M d : ℕ} (μ : Matrix (Fin W) (Fin M) ℝ)
    (xBar : Fin M → EuclideanSpace ℝ (Fin d)) (j : Fin W) (v : Fin d) :
    multimaterialSignal μ xBar j v = ∑ m : Fin M, μ j m * xBar m v := by
  simp [multimaterialSignal]

/-- `multimaterialSignal` is associative under matrix multiplication:
`multimaterialSignal A (multimaterialSignal B xBar) = multimaterialSignal (A * B) xBar`. -/
theorem multimaterialSignal_comp {W K M d : ℕ} (A : Matrix (Fin W) (Fin K) ℝ)
    (B : Matrix (Fin K) (Fin M) ℝ) (xBar : Fin M → EuclideanSpace ℝ (Fin d)) :
    multimaterialSignal A (multimaterialSignal B xBar) = multimaterialSignal (A * B) xBar := by
  ext j v
  simp only [multimaterialSignal_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Identity absorption matrix acts as the identity on material signals. -/
@[simp]
theorem multimaterialSignal_one {W d : ℕ} (xBar : Fin W → EuclideanSpace ℝ (Fin d)) :
    multimaterialSignal (1 : Matrix (Fin W) (Fin W) ℝ) xBar = xBar := by
  ext j v
  simp [multimaterialSignal_apply, Matrix.one_apply]

/-- Multimaterial CT forward operator mapping `M` basis material density vectors `xBar` to the
`n` noiseless observations under spectral sensitivities `s` and absorption coefficients `μ`. -/
def multimaterialForward {W M d n : ℕ} (s : Fin W → ℝ) (μ : Matrix (Fin W) (Fin M) ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d))
    (xBar : Fin M → EuclideanSpace ℝ (Fin d)) : Fin n → ℝ :=
  polychromaticForward s a (multimaterialSignal μ xBar)

/-- **Regime `M = W` with invertible absorption matrix `μ` (Section 1, p. 2)**:
When `M = W` and `μ` is invertible (`IsUnit μ.det`), `multimaterialSignal μ⁻¹` is the two-sided
inverse of `multimaterialSignal μ`, so recovering the basis materials `xBar` is equivalent to
recovering the wavelength signals `x = multimaterialSignal μ xBar`. -/
theorem multimaterialSignal_inv_left {W d : ℕ} (μ : Matrix (Fin W) (Fin W) ℝ)
    (hμ : IsUnit μ.det) (xBar : Fin W → EuclideanSpace ℝ (Fin d)) :
    multimaterialSignal μ⁻¹ (multimaterialSignal μ xBar) = xBar := by
  rw [multimaterialSignal_comp, Matrix.nonsing_inv_mul μ hμ, multimaterialSignal_one]

/-- Right-inverse identity for `multimaterialSignal` when `M = W` and `IsUnit μ.det`. -/
theorem multimaterialSignal_inv_right {W d : ℕ} (μ : Matrix (Fin W) (Fin W) ℝ)
    (hμ : IsUnit μ.det) (x : Fin W → EuclideanSpace ℝ (Fin d)) :
    multimaterialSignal μ (multimaterialSignal μ⁻¹ x) = x := by
  rw [multimaterialSignal_comp, Matrix.mul_nonsing_inv μ hμ, multimaterialSignal_one]

/-- When `M = W` and `IsUnit μ.det`, `multimaterialSignal μ` is a bijection. -/
theorem multimaterialSignal_bijective_of_isUnit_det {W d : ℕ}
    (μ : Matrix (Fin W) (Fin W) ℝ) (hμ : IsUnit μ.det) :
    Function.Bijective (multimaterialSignal μ :
      (Fin W → EuclideanSpace ℝ (Fin d)) → (Fin W → EuclideanSpace ℝ (Fin d))) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨multimaterialSignal μ⁻¹, ?_, ?_⟩
  · exact multimaterialSignal_inv_left μ hμ
  · exact multimaterialSignal_inv_right μ hμ

/-- **Regime `M > W` (Section 1, p. 2 & Table 1 "Never injective")**:
If `M > W` and `d ≥ 1`, the absorption matrix `μ : Matrix (Fin W) (Fin M) ℝ` has a nontrivial
nullspace, so for every material tuple `xBar` there exists a distinct tuple `xBar' ≠ xBar` with
the exact same wavelength absorptivities `multimaterialSignal μ xBar' = multimaterialSignal μ xBar`
and hence identical CT observations for *every* measurement ensemble `a`. -/
theorem exists_ne_multimaterialSignal_eq_of_lt {W M d : ℕ} (hWM : W < M) [NeZero d]
    (μ : Matrix (Fin W) (Fin M) ℝ) (xBar : Fin M → EuclideanSpace ℝ (Fin d)) :
    ∃ xBar' : Fin M → EuclideanSpace ℝ (Fin d),
      xBar' ≠ xBar ∧ multimaterialSignal μ xBar' = multimaterialSignal μ xBar := by
  have hnot_inj : ¬ Function.Injective μ.mulVecLin := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  simp only [Function.Injective, not_forall, exists_prop] at hnot_inj
  obtain ⟨v₁, v₂, hv_eq, hv_ne'⟩ := hnot_inj
  let v : Fin M → ℝ := v₁ - v₂
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hv_ne'
  have hv_ker : μ *ᵥ v = 0 := by
    have hmap : μ.mulVecLin (v₁ - v₂) = 0 := by rw [map_sub, hv_eq, sub_self]
    exact hmap
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  let xBar' : Fin M → EuclideanSpace ℝ (Fin d) := fun m ↦ xBar m + v m • e₀
  refine ⟨xBar', ?_, ?_⟩
  · intro heq
    apply hv_ne
    ext m
    have hm := congrFun (congrArg (fun f : Fin M → EuclideanSpace ℝ (Fin d) ↦ (f m).ofLp) heq) 0
    simpa [xBar', e₀] using hm
  · ext j k
    simp only [multimaterialSignal_apply, xBar', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    have hzero : ∑ m : Fin M, μ j m * (v m * e₀ k) = 0 := by
      calc ∑ m : Fin M, μ j m * (v m * e₀ k)
          = (∑ m : Fin M, μ j m * v m) * e₀ k := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = (μ *ᵥ v) j * e₀ k := rfl
        _ = 0 := by rw [hv_ker]; simp
    linarith

/-- Consequently, when `M > W` and `d ≥ 1`, `multimaterialForward` is never injective for any
sample size `n` or measurement ensemble `a` (including the Table 1 regime `W = 1, M ≥ 2`). -/
theorem not_injective_multimaterialForward_of_lt {W M d n : ℕ} (hWM : W < M) [NeZero d]
    (s : Fin W → ℝ) (μ : Matrix (Fin W) (Fin M) ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    ¬ Function.Injective (multimaterialForward s μ a) := by
  intro hinj
  obtain ⟨xBar', hne, hsig⟩ :=
    exists_ne_multimaterialSignal_eq_of_lt hWM μ (0 : Fin M → EuclideanSpace ℝ (Fin d))
  apply hne
  apply hinj
  simp [multimaterialForward, hsig]

/-- **Single-material regime `M = 1` (Section 1, p. 2 & Table 1)**:
Scalar polychromatic attenuation profile $\phi(t) = \sum_{j=1}^W s_j \exp(-\mu_j t)$. -/
def singleMaterialAttenuation {W : ℕ} (s μ : Fin W → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin W, s j * Real.exp (- μ j * t)

/-- When `W ≥ 1`, `s_j > 0`, and `μ_j > 0`, `singleMaterialAttenuation s μ` is strictly
decreasing on `ℝ`. -/
theorem singleMaterialAttenuation_strictAnti {W : ℕ} [NeZero W] {s μ : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (hμ : ∀ j : Fin W, 0 < μ j) :
    StrictAnti (singleMaterialAttenuation s μ) := by
  intro t₁ t₂ ht
  unfold singleMaterialAttenuation
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ fun j _ ↦ ?_
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (hs j)
  nlinarith [hμ j]

/-- In the single-material `M = 1` polychromatic model with `W ≥ 1`, `s_j > 0`, and `μ_j > 0`,
the forward map `xBar ↦ multimaterialForward s μ a xBar` is injective if and only if the stacked
linear operator `stackedInnerMap a` is injective (isolating the tight threshold `n = d` in
Table 1). -/
theorem singleMaterialForward_injective_iff {W d n : ℕ} [NeZero W] {s : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) {μ : Matrix (Fin W) (Fin 1) ℝ}
    (hμ : ∀ j : Fin W, 0 < μ j 0) (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    Function.Injective (multimaterialForward s μ a) ↔ Function.Injective (stackedInnerMap a) := by
  have hobs : ∀ (xBar : Fin 1 → EuclideanSpace ℝ (Fin d)) (i : Fin n),
      multimaterialForward s μ a xBar i =
        singleMaterialAttenuation s (fun j ↦ μ j 0) ⟪a i, xBar 0⟫ := by
    intro xBar i
    simp [multimaterialForward, polychromaticForward, polychromaticObs, multimaterialSignal,
      singleMaterialAttenuation, inner_smul_right, neg_mul]
  have hinj_att : Function.Injective (singleMaterialAttenuation s (fun j ↦ μ j 0)) :=
    (singleMaterialAttenuation_strictAnti hs hμ).injective
  constructor
  · intro hinj x y hxy
    have hfun : (fun _ : Fin 1 ↦ x) = (fun _ : Fin 1 ↦ y) := by
      apply hinj
      ext i
      rw [hobs, hobs]
      exact congrArg (singleMaterialAttenuation s (fun j ↦ μ j 0)) (congrFun hxy i)
    exact congrFun hfun 0
  · intro hinj xBar₁ xBar₂ h12
    have h0 : xBar₁ 0 = xBar₂ 0 := by
      apply hinj
      ext i
      have hi := congrFun h12 i
      rw [hobs, hobs] at hi
      exact hinj_att hi
    funext m
    fin_cases m
    exact h0

/-! ### Section 1.4: Permutation Symmetry Under Equal Spectral Weights -/

/-- The polychromatic forward operator `polychromaticForward s a` is invariant under any
permutation `σ : Equiv.Perm (Fin W)` of wavelength labels that preserves the spectral weights
(`s ∘ σ = s`). -/
theorem polychromaticObs_comp_perm {W d : ℕ} (s : Fin W → ℝ)
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin W)) (hσ : ∀ j : Fin W, s (σ j) = s j) :
    polychromaticObs s (x ∘ σ) a = polychromaticObs s x a := by
  unfold polychromaticObs
  simp only [Function.comp_apply]
  have hrew : (∑ j : Fin W, s j * Real.exp (- ⟪a, x (σ j)⟫)) =
      ∑ j : Fin W, s (σ j) * Real.exp (- ⟪a, x (σ j)⟫) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hσ j]
  rw [hrew]
  exact Equiv.sum_comp σ (fun j ↦ s j * Real.exp (- ⟪a, x j⟫))

/-- Multi-measurement permutation invariance of `polychromaticForward` under weight-preserving
label permutations `s ∘ σ = s`. -/
theorem polychromaticForward_comp_perm {W d n : ℕ} (s : Fin W → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin W)) (hσ : ∀ j : Fin W, s (σ j) = s j) :
    polychromaticForward s a (x ∘ σ) = polychromaticForward s a x := by
  ext i
  exact polychromaticObs_comp_perm s x (a i) σ hσ

/-- **Counterexample to ordered-tuple uniqueness when spectral weights coincide**:
For `W = 2` with equal positive normalized weights `s = ![1/2, 1/2]` (as in Section 2.2 of the
paper), for any two distinct signal vectors `x₀ ≠ x₁` in `ℝ^d`, the distinct ordered tuples
`![x₀, x₁]` and `![x₁, x₀]` produce identical noiseless observations for *every* measurement
ensemble `a : Fin n → EuclideanSpace ℝ (Fin d)`. Consequently, when `s` is not injective, signal
recovery is uniquely determined up to a weight-preserving permutation of wavelength indices. -/
theorem equal_weights_ordered_tuple_counterexample {d n : ℕ}
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (hne : x₀ ≠ x₁)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    let s : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let x : Fin 2 → EuclideanSpace ℝ (Fin d) := ![x₀, x₁]
    let xSwap : Fin 2 → EuclideanSpace ℝ (Fin d) := ![x₁, x₀]
    IsProbabilitySpectrum s ∧
      Function.Injective x ∧
      Function.Injective xSwap ∧
      xSwap ≠ x ∧
      polychromaticForward s a xSwap = polychromaticForward s a x := by
  intro s x xSwap
  have hs_pos : IsPositiveSpectrum s := by
    intro j; fin_cases j <;> simp [s]
  have hs_sum : ∑ j : Fin 2, s j = 1 := by
    simp [Fin.sum_univ_two, s]
    norm_num
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne (by simpa [x] using hij)).elim
    · exact (hne (by simpa [x] using hij.symm)).elim
    · rfl
  have hxSwap_inj : Function.Injective xSwap := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne (by simpa [xSwap] using hij.symm)).elim
    · exact (hne (by simpa [xSwap] using hij)).elim
    · rfl
  have hneq : xSwap ≠ x := by
    intro h
    apply hne
    have h0 := congrFun h 0
    simpa [x, xSwap] using h0.symm
  have hfwd : polychromaticForward s a xSwap = polychromaticForward s a x := by
    ext i
    simp [polychromaticForward, polychromaticObs, Fin.sum_univ_two, s, x, xSwap, add_comm]
  exact ⟨⟨hs_pos, hs_sum⟩, hx_inj, hxSwap_inj, hneq, hfwd⟩

end Papers.arxiv_2609_23040

end
