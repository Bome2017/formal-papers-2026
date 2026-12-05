module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nora Serdyukova, "Pointwise minimax lower bounds under a multi-index constraint: the price of an
unknown orientation", arXiv:2610.19208 (v1, 2026-10-13), https://arxiv.org/abs/2610.19208v1.
Original paper copyright (c) 2026 Nora Serdyukova, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.Holder.Anisotropic
public import PaperLib.Statistics.Nonparametric.ManyHypotheses
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Multi-Index Regression Model and Statistical Assumptions (`arXiv:2610.19208v1`)

This module formalizes the mathematical setting, function classes, noise and design assumptions, and
likelihood-ratio/projection machinery of Nora Serdyukova, *"Pointwise minimax lower bounds under a
multi-index constraint: the price of an unknown orientation"* (`arXiv:2610.19208v1`).

## Main declarations

- `stiefelMatrices`: the Stiefel set $\mathcal{V}_{m, d} = \{V \in \mathbb{R}^{m \times d} :
  V V^\top = I_m\}$ of matrices with orthonormal rows, with specialization to
  `Matrix.orthogonalGroup (Fin d) ℝ` at $m = d$.
- `multiIndexClass`: the multi-index function class
  $\mathbb{F}_{m, d}(\boldsymbol{\beta}, L) = \{F(x) = f(\Theta x) : \Theta \in \mathcal{V}_{m, d},$
  $f \in \mathbb{H}_m(\boldsymbol{\beta}, L)\}$, together with permutation invariance and uniform
  continuity/$L^\infty$ bounds.
- `harmonicSmoothness`, `multiIndexMinimaxRate`: the effective
  smoothness $\gamma = (\sum_{k=1}^m \beta_k^{-1})^{-1}$ and rate sequence
  $\psi_n(\gamma, L) = L^{1/(2\gamma + 1)} (n^{-1} \ln n)^{\gamma/(2\gamma + 1)}$.
- `regressionPairLaw`, `regressionSampleLaw`,
  `pointwiseRegressionERisk`, `pointwiseRegressionRisk`:
  i.i.d. regression sampling laws $(X_i, Y_i)$ with $Y_i = F(X_i) + \varepsilon_i$ and pointwise
  $L^r$ risks at $t \in \mathbb{R}^d$.
- `HasPositiveNoiseDensity`, `HasNoiseRatioBound`,
  `HasBoundedProjectedDensities`: formalization of the paper's noise density
  $\chi^2$-shift assumption and bounded projected design density assumption, with exact
  likelihood-ratio cross-moment bounds (`integral_sampleLR_mul_le_exp`), Stiefel projection integral
  bounds (`integral_comp_stiefel_le`), and joint Gaussian intended-domain witnesses.

## Source correspondence

From `multi-index_reg_submission_1.tex` (`arXiv:2610.19208v1`):

- Section 2: `\label{def:class}` (`multiIndexClass`),
  $\mathcal{V}_{m, d}$ (`stiefelMatrices`), $\gamma$
  (`harmonicSmoothness`),
  $\psi_n(\gamma, L)$ (`multiIndexMinimaxRate`), `\label{ass:noise}`
  (`HasPositiveNoiseDensity`, `HasNoiseRatioBound`),
  `\label{ass:design}` (`HasBoundedProjectedDensities`).
- Section 3.2 (`\label{sec:construction}`, equation `\label{eq:EZZ}`):
  `regressionSampleLaw_eq_withDensity_sampleLR`,
  `integral_sampleLR_mul_le_exp`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2610_19208

open EuclideanSpace

/-! ### 1. Stiefel matrices with orthonormal rows -/


/-- The Stiefel manifold $\mathcal{V}_{m, d} = \{V \in \mathbb{R}^{m \times d} : V V^\top = I_m\}$
of $m \times d$ real matrices with orthonormal rows. -/
def stiefelMatrices (m d : ℕ) : Set (Matrix (Fin m) (Fin d) ℝ) :=
  {V | V * V.transpose = 1}

/-- Definitional unfolding of `stiefelMatrices`. -/
lemma stiefelMatrices_def (m d : ℕ) :
    stiefelMatrices m d = {V : Matrix (Fin m) (Fin d) ℝ | V * V.transpose = 1} := rfl

/-- Membership characterization for `stiefelMatrices`. -/
@[simp, grind =]
lemma mem_stiefelMatrices_iff {m d : ℕ} {V : Matrix (Fin m) (Fin d) ℝ} :
    V ∈ stiefelMatrices m d ↔ V * V.transpose = 1 := Iff.rfl

/-- At $m = d$, `stiefelMatrices d d` coincides with `Matrix.orthogonalGroup (Fin d) ℝ`. -/
theorem stiefelMatrices_self_iff_mem_orthogonalGroup {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} :
    V ∈ stiefelMatrices d d ↔ V ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (A := V)).symm

/-- The identity matrix belongs to `stiefelMatrices d d`. -/
lemma one_mem_stiefelMatrices (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℝ) ∈ stiefelMatrices d d := by
  simp

/-- Whenever `m ≤ d`, `stiefelMatrices m d` is nonempty (witnessed by the coordinate
projection matrix). -/
theorem stiefelMatrices_nonempty_of_le {m d : ℕ} (hmd : m ≤ d) :
    (stiefelMatrices m d).Nonempty := by
  refine ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, ?_⟩
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  have hi₁ : (i₁ : ℕ) < d := lt_of_lt_of_le i₁.2 hmd
  let j₀ : Fin d := ⟨i₁.1, hi₁⟩
  rw [Finset.sum_eq_single j₀]
  · by_cases h : i₁ = i₂
    · subst h; simp [j₀]
    · have hne : (i₂ : ℕ) ≠ (i₁ : ℕ) := fun heq ↦ h (Fin.ext heq.symm)
      simp [j₀, h, hne]
  · intro j _ hjj₀
    have hne : (i₁ : ℕ) ≠ (j : ℕ) := fun heq ↦ hjj₀ (Fin.ext heq.symm)
    simp [hne]
  · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim

/-- For any matrix `O ∈ stiefelMatrices k d`, multiplication by `Oᵀ` preserves the
Euclidean norm `‖·‖` from `EuclideanSpace ℝ (Fin k)` to `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_toEuclideanLin_transpose_eq_of_mem_stiefelMatrices {k d : ℕ}
    {O : Matrix (Fin k) (Fin d) ℝ} (hO : O ∈ stiefelMatrices k d)
    (u : EuclideanSpace ℝ (Fin k)) :
    ‖Matrix.toEuclideanLin O.transpose u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have happly : ∀ j, (Matrix.toEuclideanLin O.transpose u).ofLp j =
      (O.transpose.mulVec u.ofLp) j := fun _ ↦ rfl
  simp_rw [happly]
  have hdot : ∑ j : Fin d, (O.transpose.mulVec u.ofLp) j ^ 2 =
      dotProduct (O.transpose.mulVec u.ofLp) (O.transpose.mulVec u.ofLp) := by
    simp [dotProduct, sq]
  have hudot : ∑ i : Fin k, (u.ofLp i) ^ 2 = dotProduct u.ofLp u.ofLp := by
    simp [dotProduct, sq]
  rw [hdot, hudot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, mem_stiefelMatrices_iff.mp hO, Matrix.one_mulVec]


/-! ### 2. The multi-index function class `FF_{m, d}(β, L)` -/


/-- The multi-index nonparametric function class
$\mathbb{F}_{m, d}(\boldsymbol{\beta}, L) = \{F : \mathbb{R}^d \to \mathbb{R} \mid
F(x) = f(\Theta x),\, \Theta \in \mathcal{V}_{m, d},\,$
$f \in \mathbb{H}_m(\boldsymbol{\beta}, L)\}$. -/
def multiIndexClass (m d : ℕ) (β : Fin m → ℝ) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {F | ∃ Θ ∈ stiefelMatrices m d, ∃ f ∈ anisotropicHolderClass β L,
    F = fun x ↦ f (Matrix.toEuclideanLin Θ x)}

/-- Definitional unfolding of `multiIndexClass`. -/
lemma multiIndexClass_def (m d : ℕ) (β : Fin m → ℝ) (L : ℝ) :
    multiIndexClass m d β L =
      {F | ∃ Θ ∈ stiefelMatrices m d, ∃ f ∈ anisotropicHolderClass β L,
        F = fun x ↦ f (Matrix.toEuclideanLin Θ x)} := rfl

/-- Membership characterization for `multiIndexClass`. -/
@[simp, grind =]
lemma mem_multiIndexClass_iff {m d : ℕ} {β : Fin m → ℝ} {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} :
    F ∈ multiIndexClass m d β L ↔
      ∃ Θ ∈ stiefelMatrices m d, ∃ f ∈ anisotropicHolderClass β L,
        F = fun x ↦ f (Matrix.toEuclideanLin Θ x) := Iff.rfl

/-- Whenever `m ≤ d` and `0 ≤ L`, the zero function belongs to `multiIndexClass m d β L`. -/
theorem zero_mem_multiIndexClass {m d : ℕ} (hmd : m ≤ d) {β : Fin m → ℝ} {L : ℝ} (hL : 0 ≤ L) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ multiIndexClass m d β L := by
  obtain ⟨Θ, hΘ⟩ := stiefelMatrices_nonempty_of_le hmd
  exact ⟨Θ, hΘ, 0, isAnisotropicHolder_zero hL, rfl⟩

/-- Monotonicity of `multiIndexClass` in the radius parameter `L`. -/
theorem multiIndexClass_mono_const {m d : ℕ} {β : Fin m → ℝ} {L L' : ℝ} (hLL' : L ≤ L') :
    multiIndexClass m d β L ⊆ multiIndexClass m d β L' := by
  rintro F ⟨Θ, hΘ, f, hf, rfl⟩
  exact ⟨Θ, hΘ, f, hf.mono_const hLL', rfl⟩

/-- Every function in `multiIndexClass m d β L` (`1 ≤ m`) is continuous. -/
theorem continuous_of_mem_multiIndexClass {m d : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ} {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : F ∈ multiIndexClass m d β L) :
    Continuous F := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨Θ, _, f, hf, rfl⟩ := hF
  exact hf.continuous.comp (LinearMap.continuous_of_finiteDimensional _)

/-- Every function in `multiIndexClass m d β L` (`1 ≤ m`) is Borel measurable. -/
theorem measurable_of_mem_multiIndexClass {m d : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ} {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : F ∈ multiIndexClass m d β L) :
    Measurable F :=
  (continuous_of_mem_multiIndexClass hm hF).measurable

/-- Every function in `multiIndexClass m d β L` (`1 ≤ m`) is bounded in absolute
value by `L`. -/
theorem abs_le_of_mem_multiIndexClass {m d : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ} {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : F ∈ multiIndexClass m d β L)
    (x : EuclideanSpace ℝ (Fin d)) :
    |F x| ≤ L := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨Θ, _, f, hf, rfl⟩ := hF
  exact hf.abs_le _

/-- Permuting the smoothness indices `β ↦ β ∘ σ` leaves `multiIndexClass m d β L`
invariant. -/
theorem multiIndexClass_comp_perm {m d : ℕ} (σ : Equiv.Perm (Fin m)) (β : Fin m → ℝ) (L : ℝ) :
    multiIndexClass m d (β ∘ σ) L = multiIndexClass m d β L := by
  suffices hsub : ∀ (γ : Fin m → ℝ) (τ : Equiv.Perm (Fin m)),
      multiIndexClass m d (γ ∘ τ) L ⊆ multiIndexClass m d γ L by
    refine Subset.antisymm (hsub β σ) ?_
    have hback : multiIndexClass m d ((β ∘ σ) ∘ σ.symm) L ⊆ multiIndexClass m d (β ∘ σ) L :=
      hsub (β ∘ σ) σ.symm
    have heq : (β ∘ σ) ∘ σ.symm = β := by ext i; simp
    rwa [heq] at hback
  intro γ τ F ⟨Θ, hΘ, f, hf, hF⟩
  let Θ' : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i j ↦ Θ (τ.symm i) j
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ f (WithLp.toLp 2 (fun i ↦ z (τ i)))
  have hΘ' : Θ' ∈ stiefelMatrices m d := by
    rw [mem_stiefelMatrices_iff] at hΘ ⊢
    ext i k
    have hmul := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M (τ.symm i) (τ.symm k)) hΘ
    simpa [Θ', Matrix.mul_apply, Matrix.one_apply, τ.symm.apply_eq_iff_eq] using hmul
  have hg : g ∈ anisotropicHolderClass γ L := by
    rw [mem_anisotropicHolderClass_iff]
    have hf' : IsAnisotropicHolder (γ ∘ τ) L f := (mem_anisotropicHolderClass_iff).mp hf
    exact hf'.comp_perm τ
  refine ⟨Θ', hΘ', g, hg, ?_⟩
  ext x
  rw [hF]
  dsimp only [g]
  congr 1
  ext i
  have hrow : ∀ r : Fin m, (Matrix.toEuclideanLin Θ x).ofLp r = ∑ j : Fin d, Θ r j * x j :=
    fun _ ↦ rfl
  have hrow' : ∀ r : Fin m, (Matrix.toEuclideanLin Θ' x).ofLp r = ∑ j : Fin d, Θ' r j * x j :=
    fun _ ↦ rfl
  simp only [hrow, hrow', Θ', Matrix.of_apply, Equiv.symm_apply_apply]


/-! ### 3. Harmonic smoothness exponent `γ` and minimax rate `ψ_n(γ, L)` -/


/-- Effective harmonic smoothness $\gamma := \big(\sum_{k=1}^m \beta_k^{-1}\big)^{-1}$. -/
noncomputable def harmonicSmoothness {m : ℕ} (β : Fin m → ℝ) : ℝ :=
  (∑ k : Fin m, (β k)⁻¹)⁻¹

/-- Definitional unfolding of `harmonicSmoothness`. -/
lemma harmonicSmoothness_def {m : ℕ} (β : Fin m → ℝ) :
    harmonicSmoothness β = (∑ k : Fin m, (β k)⁻¹)⁻¹ := rfl

/-- Reciprocal identity $\gamma^{-1} = \sum_{k=1}^m \beta_k^{-1}$. -/
@[simp, grind =]
lemma inv_harmonicSmoothness {m : ℕ} (β : Fin m → ℝ) :
    (harmonicSmoothness β)⁻¹ = ∑ k : Fin m, (β k)⁻¹ := by
  rw [harmonicSmoothness_def, inv_inv]

/-- For `1 ≤ m` and strictly positive `β`, `harmonicSmoothness β` is strictly positive. -/
theorem harmonicSmoothness_pos {m : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) :
    0 < harmonicSmoothness β := by
  rw [harmonicSmoothness_def]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact inv_pos.mpr (Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hβ k)) hne)

/-- Permutation invariance of `harmonicSmoothness`. -/
@[simp, grind =]
lemma harmonicSmoothness_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (β : Fin m → ℝ) :
    harmonicSmoothness (β ∘ σ) = harmonicSmoothness β := by
  rw [harmonicSmoothness_def, harmonicSmoothness_def]
  congr 1
  exact Equiv.sum_comp σ fun k ↦ (β k)⁻¹

/-- In the isotropic case `β ≡ b`, `harmonicSmoothness (fun _ : Fin m ↦ b) = b / m`. -/
@[simp]
lemma harmonicSmoothness_const {m : ℕ} (hm : 1 ≤ m) (b : ℝ) :
    harmonicSmoothness (fun _ : Fin m ↦ b) = b / m := by
  rw [harmonicSmoothness_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv, inv_inv, div_eq_mul_inv]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ring

/-- Multi-index pointwise minimax rate
$\psi_n(\gamma, L) := L^{1 / (2\gamma + 1)} (n^{-1} \ln n)^{\gamma / (2\gamma + 1)}$. -/
noncomputable def multiIndexMinimaxRate (n : ℕ) (γ L : ℝ) : ℝ :=
  L ^ (1 / (2 * γ + 1)) * ((n : ℝ)⁻¹ * Real.log n) ^ (γ / (2 * γ + 1))

/-- Definitional unfolding of `multiIndexMinimaxRate`. -/
lemma multiIndexMinimaxRate_def (n : ℕ) (γ L : ℝ) :
    multiIndexMinimaxRate n γ L =
      L ^ (1 / (2 * γ + 1)) * ((n : ℝ)⁻¹ * Real.log n) ^ (γ / (2 * γ + 1)) := rfl

/-- For `n ≥ 2` and `L > 0`, `multiIndexMinimaxRate n γ L` is strictly positive for all `γ : ℝ`. -/
theorem multiIndexMinimaxRate_pos {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) {L : ℝ} (hL : 0 < L) :
    0 < multiIndexMinimaxRate n γ L := by
  rw [multiIndexMinimaxRate_def]
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hn0 : (0 : ℝ) < n := by positivity
  exact mul_pos (Real.rpow_pos_of_pos hL _)
    (Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr hn0) hlog) _)

/-! ### 4. Regression sampling laws and pointwise $L^r$ estimation risks -/

/-- Single observation law of $(X, Y)$ with $Y = F(X) + \varepsilon$ for independent
$(X, \varepsilon) \sim \mu_X \otimes \mu_\varepsilon$. -/
noncomputable def regressionPairLaw {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (μX.prod με).map (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, F p.1 + p.2))

/-- Definitional unfolding of `regressionPairLaw`. -/
lemma regressionPairLaw_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ) :
    regressionPairLaw F μX με =
      (μX.prod με).map (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, F p.1 + p.2)) := rfl

/-- For $F \equiv 0$, `regressionPairLaw 0 μX με` reduces to the product law `μX.prod με`. -/
@[simp, grind =]
lemma regressionPairLaw_zero {d : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ) :
    regressionPairLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) μX με = μX.prod με := by
  rw [regressionPairLaw_def]
  have hid : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, (0 : EuclideanSpace ℝ (Fin d) → ℝ) p.1 +
      p.2)) = id := by
    ext p <;> simp
  rw [hid, Measure.map_id]

/-- For measurable `F`, `regressionPairLaw F μX με` is a probability measure whenever `μX` and `με`
are probability measures. -/
theorem isProbabilityMeasure_regressionPairLaw {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Measurable F) (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με] :
    IsProbabilityMeasure (regressionPairLaw F μX με) := by
  rw [regressionPairLaw_def]
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, F p.1 + p.2)) :=
    measurable_fst.prodMk ((hF.comp measurable_fst).add measurable_snd)
  exact ⟨by rw [Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩

/-- $n$-sample i.i.d. regression law on `(Fin n → EuclideanSpace ℝ (Fin d) × ℝ)`. -/
noncomputable def regressionSampleLaw {d : ℕ} (n : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  Measure.pi fun _ : Fin n ↦ regressionPairLaw F μX με

/-- Definitional unfolding of `regressionSampleLaw`. -/
lemma regressionSampleLaw_def {d : ℕ} (n : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ) :
    regressionSampleLaw n F μX με = Measure.pi fun _ : Fin n ↦ regressionPairLaw F μX με := rfl

/-- For measurable `F`, `regressionSampleLaw n F μX με` is a probability measure whenever `μX` and
`με` are probability measures. -/
theorem isProbabilityMeasure_regressionSampleLaw {d : ℕ} (n : ℕ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Measurable F) (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με] :
    IsProbabilityMeasure (regressionSampleLaw n F μX με) := by
  have _ : IsProbabilityMeasure (regressionPairLaw F μX με) :=
    isProbabilityMeasure_regressionPairLaw hF μX με
  rw [regressionSampleLaw_def]
  infer_instance

/-- Extended-real pointwise $L^r$ estimation risk
$\big(\mathbb{E}_F^{(n)} |\tilde F(t) - F(t)|^r\big)^{1/r} \in [0, \infty]$
at $t \in \mathbb{R}^d$. -/
noncomputable def pointwiseRegressionERisk {d : ℕ} (n : ℕ) (r : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (μX : Measure (EuclideanSpace ℝ (Fin d)))
    (με : Measure ℝ) (Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  estimatorLpERisk (regressionSampleLaw n F μX με) (F t) r Fhat

/-- Definitional unfolding of `pointwiseRegressionERisk`. -/
lemma pointwiseRegressionERisk_def {d : ℕ} (n : ℕ) (r : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (μX : Measure (EuclideanSpace ℝ (Fin d)))
    (με : Measure ℝ) (Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    pointwiseRegressionERisk n r t μX με Fhat F =
      estimatorLpERisk (regressionSampleLaw n F μX με) (F t) r Fhat := rfl

/-- The constant oracle estimator equal to `F t` has zero extended-real pointwise risk for all
`r > 0`. -/
@[simp, grind =]
lemma pointwiseRegressionERisk_self {d : ℕ} (n : ℕ) {r : ℝ} (hr : 0 < r)
    (t : EuclideanSpace ℝ (Fin d)) (μX : Measure (EuclideanSpace ℝ (Fin d)))
    (με : Measure ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    pointwiseRegressionERisk n r t μX με (fun _ ↦ F t) F = 0 := by
  rw [pointwiseRegressionERisk_def, estimatorLpERisk_self _ _ hr]

/-- Real-valued Bochner pointwise $L^r$ estimation risk
$\mathcal{R}_{r, t}^{(n)}(\tilde F, F) = \big(\mathbb{E}_F^{(n)} |\tilde F(t) - F(t)|^r\big)^{1/r}
\in \mathbb{R}$ at $t \in \mathbb{R}^d$. -/
noncomputable def pointwiseRegressionRisk {d : ℕ} (n : ℕ) (r : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (μX : Measure (EuclideanSpace ℝ (Fin d)))
    (με : Measure ℝ) (Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  estimatorLpRisk (regressionSampleLaw n F μX με) (F t) r Fhat

/-- Definitional unfolding of `pointwiseRegressionRisk`. -/
lemma pointwiseRegressionRisk_def {d : ℕ} (n : ℕ) (r : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (μX : Measure (EuclideanSpace ℝ (Fin d)))
    (με : Measure ℝ) (Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    pointwiseRegressionRisk n r t μX με Fhat F =
      estimatorLpRisk (regressionSampleLaw n F μX με) (F t) r Fhat := rfl

/-- The constant oracle estimator equal to `F t` has zero real pointwise risk for all `r > 0`. -/
@[simp, grind =]
lemma pointwiseRegressionRisk_self {d : ℕ} (n : ℕ) {r : ℝ} (hr : 0 < r)
    (t : EuclideanSpace ℝ (Fin d)) (μX : Measure (EuclideanSpace ℝ (Fin d)))
    (με : Measure ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    pointwiseRegressionRisk n r t μX με (fun _ ↦ F t) F = 0 := by
  rw [pointwiseRegressionRisk_def, estimatorLpRisk_self _ _ hr]

/-- Under $L^r$-integrability and `r > 0`, `ENNReal.ofReal (pointwiseRegressionRisk ...)` equals
`pointwiseRegressionERisk ...`. -/
theorem ofReal_pointwiseRegressionRisk_eq {d : ℕ} (n : ℕ) {r : ℝ} (hr : 0 < r)
    (t : EuclideanSpace ℝ (Fin d)) (μX : Measure (EuclideanSpace ℝ (Fin d)))
    (με : Measure ℝ) (Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hint : Integrable (fun ω ↦ dist (Fhat ω) (F t) ^ r) (regressionSampleLaw n F μX με)) :
    ENNReal.ofReal (pointwiseRegressionRisk n r t μX με Fhat F) =
      pointwiseRegressionERisk n r t μX με Fhat F :=
  ofReal_estimatorLpRisk_eq_estimatorLpERisk hr hint

/-! ### 5. Noise and design assumptions, likelihood ratios, and projection bounds -/

/-- The noise law `με` has a Borel measurable strictly positive Lebesgue density `p : ℝ → ℝ`. -/
def HasPositiveNoiseDensity (με : Measure ℝ) (p : ℝ → ℝ) : Prop :=
  Measurable p ∧ (∀ y : ℝ, 0 < p y) ∧ με = volume.withDensity (fun y ↦ ENNReal.ofReal (p y))

/-- Definitional unfolding of `HasPositiveNoiseDensity`. -/
lemma hasPositiveNoiseDensity_def (με : Measure ℝ) (p : ℝ → ℝ) :
    HasPositiveNoiseDensity με p =
      (Measurable p ∧ (∀ y : ℝ, 0 < p y) ∧
        με = volume.withDensity (fun y ↦ ENNReal.ofReal (p y))) := rfl

/-- Noise density shift-ratio $\chi^2$-bound (`ass:noise`): `0 < q`, `0 < Q`, and for all
`v₁, v₂ ∈ [-q, q]`, `y ↦ p (y + v₁) * p (y + v₂) / p y` is Lebesgue integrable with integral at most
`1 + Q * |v₁ * v₂|`. -/
def HasNoiseRatioBound (p : ℝ → ℝ) (q Q : ℝ) : Prop :=
  0 < q ∧ 0 < Q ∧ ∀ v₁ ∈ Icc (-q) q, ∀ v₂ ∈ Icc (-q) q,
    Integrable (fun y ↦ p (y + v₁) * p (y + v₂) / p y) volume ∧
      ∫ y, p (y + v₁) * p (y + v₂) / p y ≤ 1 + Q * |v₁ * v₂|

/-- Definitional unfolding of `HasNoiseRatioBound`. -/
lemma hasNoiseRatioBound_def (p : ℝ → ℝ) (q Q : ℝ) :
    HasNoiseRatioBound p q Q =
      (0 < q ∧ 0 < Q ∧ ∀ v₁ ∈ Icc (-q) q, ∀ v₂ ∈ Icc (-q) q,
        Integrable (fun y ↦ p (y + v₁) * p (y + v₂) / p y) volume ∧
          ∫ y, p (y + v₁) * p (y + v₂) / p y ≤ 1 + Q * |v₁ * v₂|) := rfl

/-- Bounded projected design density assumption (`ass:design`): `0 < 𝔤` and for every
`1 ≤ k ≤ d` and every `O ∈ stiefelMatrices k d`, the projected vector `O X` has a
Lebesgue density bounded a.e. by `𝔤`. -/
def HasBoundedProjectedDensities {d : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin d))) (𝔤 : ℝ) : Prop :=
  0 < 𝔤 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ O ∈ stiefelMatrices k d,
    HasPDF (Matrix.toEuclideanLin O) μX volume ∧
      pdf (Matrix.toEuclideanLin O) μX volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal 𝔤

/-- Definitional unfolding of `HasBoundedProjectedDensities`. -/
lemma hasBoundedProjectedDensities_def {d : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin d))) (𝔤 : ℝ) :
    HasBoundedProjectedDensities μX 𝔤 =
      (0 < 𝔤 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ O ∈ stiefelMatrices k d,
        HasPDF (Matrix.toEuclideanLin O) μX volume ∧
          pdf (Matrix.toEuclideanLin O) μX volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal 𝔤) := rfl

/-- Single-observation likelihood ratio $p(y - F(x)) / p(y)$ relative to the null model
$F \equiv 0$. -/
noncomputable def pairLR {d : ℕ} (p : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  p (w.2 - F w.1) / p w.2

/-- Definitional unfolding of `pairLR`. -/
lemma pairLR_def {d : ℕ} (p : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) × ℝ) :
    pairLR p F w = p (w.2 - F w.1) / p w.2 := rfl

/-- $n$-sample product likelihood ratio $Z(F, 0) = \prod_{i=1}^n p(Y_i - F(X_i)) / p(Y_i)$. -/
noncomputable def sampleLR {d : ℕ} (n : ℕ) (p : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ∏ k : Fin n, pairLR p F (ω k)

/-- Definitional unfolding of `sampleLR`. -/
lemma sampleLR_def {d : ℕ} (n : ℕ) (p : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    sampleLR n p F ω = ∏ k : Fin n, pairLR p F (ω k) := rfl

lemma measurable_pairLR {d : ℕ} {p : ℝ → ℝ} (hp : Measurable p)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
    Measurable (pairLR p F) := by
  change Measurable fun w : EuclideanSpace ℝ (Fin d) × ℝ ↦ p (w.2 - F w.1) / p w.2
  exact (hp.comp (measurable_snd.sub (hF.comp measurable_fst))).div (hp.comp measurable_snd)

lemma pairLR_nonneg {d : ℕ} {p : ℝ → ℝ} (hp_pos : ∀ y, 0 < p y)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d) × ℝ) :
    0 ≤ pairLR p F w :=
  div_nonneg (hp_pos _).le (hp_pos _).le

lemma measurable_sampleLR {d : ℕ} (n : ℕ) {p : ℝ → ℝ} (hp : Measurable p)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
    Measurable (sampleLR n p F) :=
  Finset.measurable_prod Finset.univ fun k _ ↦
    (measurable_pairLR hp hF).comp (measurable_pi_apply k)

lemma sampleLR_nonneg {d : ℕ} (n : ℕ) {p : ℝ → ℝ} (hp_pos : ∀ y, 0 < p y)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    0 ≤ sampleLR n p F ω :=
  Finset.prod_nonneg fun k _ ↦ pairLR_nonneg hp_pos F (ω k)

/-- Exact single-observation Radon–Nikodym density identity: the design measure `μX` cancels from
the likelihood ratio `pairLR p F`. -/
theorem regressionPairLaw_eq_withDensity_pairLR {d : ℕ} {μX : Measure (EuclideanSpace ℝ (Fin d))}
    {με : Measure ℝ} [IsProbabilityMeasure με]
    {p : ℝ → ℝ} (hp : HasPositiveNoiseDensity με p)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
    regressionPairLaw F μX με =
      (regressionPairLaw 0 μX με).withDensity (fun w ↦ ENNReal.ofReal (pairLR p F w)) := by
  rcases hp with ⟨hp_meas, hp_pos, hμε⟩
  rw [regressionPairLaw_zero, regressionPairLaw_def]
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hmap_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (q.1, F q.1 + q.2)) :=
    measurable_fst.prodMk ((hF.comp measurable_fst).add measurable_snd)
  have hlr_meas : Measurable (fun w ↦ ENNReal.ofReal (pairLR p F w)) :=
    (measurable_pairLR hp_meas hF).ennreal_ofReal
  rw [lintegral_map hφ hmap_meas, lintegral_withDensity_eq_lintegral_mul _ hlr_meas hφ]
  simp only [Pi.mul_apply]
  have hcomp_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ φ (q.1, F q.1 + q.2)) :=
    hφ.comp hmap_meas
  have hrhs_meas : Measurable (fun w : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (pairLR p F w) * φ w) := hlr_meas.mul hφ
  rw [lintegral_prod _ hcomp_meas.aemeasurable, lintegral_prod _ hrhs_meas.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hm1 : Measurable (fun e : ℝ ↦ φ (x, F x + e)) := hcomp_meas.comp measurable_prodMk_left
  have hm2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (pairLR p F (x, y)) * φ (x, y)) :=
    hrhs_meas.comp measurable_prodMk_left
  rw [hμε, lintegral_withDensity_eq_lintegral_mul volume hp_meas.ennreal_ofReal hm1,
    lintegral_withDensity_eq_lintegral_mul volume hp_meas.ennreal_ofReal hm2]
  have hshift :
      ∫⁻ e : ℝ, ENNReal.ofReal (p e) * φ (x, F x + e) =
        ∫⁻ y : ℝ, ENNReal.ofReal (p (y - F x)) * φ (x, y) := by
    have hinv := lintegral_add_right_eq_self (μ := volume)
      (fun y : ℝ ↦ ENNReal.ofReal (p (y - F x)) * φ (x, y)) (F x)
    refine (lintegral_congr fun e ↦ ?_).trans hinv
    simp [add_comm e (F x)]
  simp only [Pi.mul_apply] at hshift ⊢
  rw [hshift]
  refine lintegral_congr fun y ↦ ?_
  rw [pairLR_def, ← mul_assoc, ← ENNReal.ofReal_mul (hp_pos y).le,
    mul_div_cancel₀ _ (hp_pos y).ne']

private lemma pi_fin_withDensity {α : Type*} [MeasurableSpace α] (n : ℕ) (μ₀ : Measure α)
    [SigmaFinite μ₀] {f : α → ℝ≥0∞} (hf : Measurable f) [SigmaFinite (μ₀.withDensity f)] :
    Measure.pi (fun _ : Fin n ↦ μ₀.withDensity f) =
      (Measure.pi fun _ : Fin n ↦ μ₀).withDensity (fun ω ↦ ∏ k : Fin n, f (ω k)) := by
  induction n with
  | zero =>
    refine Measure.pi_eq fun s _ ↦ ?_
    simp [Finset.univ_eq_empty]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm
    have hmp₁ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀.withDensity f) 0).symm
    have hmp₀ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀) 0).symm
    have heq₁ : Measure.pi (fun _ : Fin (n + 1) ↦ μ₀.withDensity f) =
        ((μ₀.withDensity f).prod (Measure.pi fun _ : Fin n ↦ μ₀.withDensity f)).map e :=
      hmp₁.map_eq.symm
    have heq₀ : Measure.pi (fun _ : Fin (n + 1) ↦ μ₀) =
        (μ₀.prod (Measure.pi fun _ : Fin n ↦ μ₀)).map e := hmp₀.map_eq.symm
    have hprod_wd :
        (μ₀.withDensity f).prod (Measure.pi fun _ : Fin n ↦ μ₀.withDensity f) =
          (μ₀.prod (Measure.pi fun _ : Fin n ↦ μ₀)).withDensity
            (fun q : α × (Fin n → α) ↦ f q.1 * ∏ k : Fin n, f (q.2 k)) := by
      have hmeas_prod : Measurable (fun ω : Fin n → α ↦ ∏ k : Fin n, f (ω k)) :=
        Finset.measurable_prod Finset.univ fun k _ ↦ hf.comp (measurable_pi_apply k)
      rw [ih, prod_withDensity hf hmeas_prod]
    rw [heq₁, hprod_wd]
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    have hprod_f_meas : Measurable (fun ω : Fin (n + 1) → α ↦ ∏ k : Fin (n + 1), f (ω k)) :=
      Finset.measurable_prod Finset.univ fun k _ ↦ hf.comp (measurable_pi_apply k)
    have hq_meas : Measurable (fun q : α × (Fin n → α) ↦ f q.1 * ∏ k : Fin n, f (q.2 k)) :=
      (hf.comp measurable_fst).mul
        ((Finset.measurable_prod Finset.univ fun k _ ↦
          hf.comp (measurable_pi_apply k)).comp measurable_snd)
    have hφe : Measurable (fun q : α × (Fin n → α) ↦ φ (e q)) := hφ.comp e.measurable
    rw [lintegral_map hφ e.measurable,
      lintegral_withDensity_eq_lintegral_mul _ hq_meas hφe,
      lintegral_withDensity_eq_lintegral_mul _ hprod_f_meas hφ,
      heq₀, lintegral_map (hprod_f_meas.mul hφ) e.measurable]
    refine lintegral_congr fun q ↦ ?_
    simp only [Pi.mul_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    congr 1
    rw [Fin.prod_univ_succ]
    simp

/-- Exact $n$-sample Radon–Nikodym density identity:
`regressionSampleLaw n F μX με =`
`(regressionSampleLaw n 0 μX με).withDensity (ENNReal.ofReal ∘ sampleLR n p F)`. -/
theorem regressionSampleLaw_eq_withDensity_sampleLR {d : ℕ} (n : ℕ)
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {με : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {p : ℝ → ℝ} (hp : HasPositiveNoiseDensity με p)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
    regressionSampleLaw n F μX με =
      (regressionSampleLaw n 0 μX με).withDensity (fun ω ↦ ENNReal.ofReal (sampleLR n p F ω)) := by
  have hp_meas : Measurable p := hp.1
  have hp_pos : ∀ y, 0 < p y := hp.2.1
  have _ : IsProbabilityMeasure (regressionPairLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) μX με) :=
    isProbabilityMeasure_regressionPairLaw measurable_const μX με
  have _ : IsProbabilityMeasure
      ((regressionPairLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) μX με).withDensity
        (fun w ↦ ENNReal.ofReal (pairLR p F w))) := by
    rw [← regressionPairLaw_eq_withDensity_pairLR hp hF]
    exact isProbabilityMeasure_regressionPairLaw hF μX με
  have hpi := pi_fin_withDensity n (regressionPairLaw 0 μX με)
    (measurable_pairLR hp_meas hF).ennreal_ofReal
  simp_rw [regressionSampleLaw_def, regressionPairLaw_eq_withDensity_pairLR hp hF]
  rw [hpi]
  refine congr_arg _ (funext fun ω ↦ ?_)
  rw [sampleLR_def, ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ pairLR_nonneg hp_pos F (ω k)]

/-- Cross-moment bound (`eq:EZZ`): for bounded measurable functions `‖F₁‖_∞ ≤ q`, `‖F₂‖_∞ ≤ q`,
the product likelihood ratio `sampleLR n p F₁ * sampleLR n p F₂` is integrable under the null
sample law `regressionSampleLaw n 0 μX με` and satisfies
`E[Z(F₁, 0) Z(F₂, 0)] ≤ exp (n * Q * E|F₁(X) F₂(X)|)`. -/
theorem integral_sampleLR_mul_le_exp {d : ℕ} (n : ℕ)
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {με : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {p : ℝ → ℝ} (hp : HasPositiveNoiseDensity με p)
    {q Q : ℝ} (hnoise : HasNoiseRatioBound p q Q)
    {F₁ F₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (hF₁_bd : ∀ x, |F₁ x| ≤ q) (hF₂_bd : ∀ x, |F₂ x| ≤ q) :
    Integrable (fun ω ↦ sampleLR n p F₁ ω * sampleLR n p F₂ ω)
        (regressionSampleLaw n 0 μX με) ∧
      ∫ ω, sampleLR n p F₁ ω * sampleLR n p F₂ ω ∂(regressionSampleLaw n 0 μX με) ≤
        Real.exp ((n : ℝ) * Q * ∫ x, |F₁ x * F₂ x| ∂μX) := by
  rcases hp with ⟨hp_meas, hp_pos, hμε⟩
  rcases hnoise with ⟨hq, hQ, hratio⟩
  have hprod_meas : Measurable (fun w : EuclideanSpace ℝ (Fin d) × ℝ ↦
      pairLR p F₁ w * pairLR p F₂ w) :=
    (measurable_pairLR hp_meas hF₁).mul (measurable_pairLR hp_meas hF₂)
  have hprod_nn : ∀ w, 0 ≤ pairLR p F₁ w * pairLR p F₂ w := fun w ↦
    mul_nonneg (pairLR_nonneg hp_pos F₁ w) (pairLR_nonneg hp_pos F₂ w)
  have hinner_bd : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun y : ℝ ↦ p (y + (-F₁ x)) * p (y + (-F₂ x)) / p y) volume ∧
        ∫ y : ℝ, p (y + (-F₁ x)) * p (y + (-F₂ x)) / p y ≤ 1 + Q * |F₁ x * F₂ x| := fun x ↦ by
    have hv₁ : -F₁ x ∈ Icc (-q) q := by
      have h := abs_le.mp (hF₁_bd x); exact ⟨by linarith, by linarith⟩
    have hv₂ : -F₂ x ∈ Icc (-q) q := by
      have h := abs_le.mp (hF₂_bd x); exact ⟨by linarith, by linarith⟩
    simpa [abs_mul] using hratio (-F₁ x) hv₁ (-F₂ x) hv₂
  have hlint_one :
      ∫⁻ w, ENNReal.ofReal (pairLR p F₁ w * pairLR p F₂ w) ∂(μX.prod με) ≤
        ENNReal.ofReal (1 + Q * q ^ 2) := by
    rw [lintegral_prod _ hprod_meas.ennreal_ofReal.aemeasurable]
    have hpt_x : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫⁻ y : ℝ, ENNReal.ofReal (pairLR p F₁ (x, y) * pairLR p F₂ (x, y)) ∂με ≤
          ENNReal.ofReal (1 + Q * q ^ 2) := fun x ↦ by
      have hm_xy : Measurable (fun y : ℝ ↦
          ENNReal.ofReal (pairLR p F₁ (x, y) * pairLR p F₂ (x, y))) :=
        hprod_meas.ennreal_ofReal.comp measurable_prodMk_left
      rw [hμε, lintegral_withDensity_eq_lintegral_mul volume hp_meas.ennreal_ofReal hm_xy]
      simp only [Pi.mul_apply]
      have heq_fn : (fun y : ℝ ↦
          ENNReal.ofReal (p y) * ENNReal.ofReal (pairLR p F₁ (x, y) * pairLR p F₂ (x, y))) =
          fun y : ℝ ↦ ENNReal.ofReal (p (y + (-F₁ x)) * p (y + (-F₂ x)) / p y) := by
        ext y
        simp only [pairLR_def, ← ENNReal.ofReal_mul (hp_pos y).le]
        congr 1
        have hpy : p y ≠ 0 := (hp_pos y).ne'
        rw [← sub_eq_add_neg, ← sub_eq_add_neg]
        field_simp [hpy]
      rw [heq_fn, ← ofReal_integral_eq_lintegral_ofReal (hinner_bd x).1
        (ae_of_all _ fun y ↦ div_nonneg (mul_nonneg (hp_pos _).le (hp_pos _).le) (hp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ((hinner_bd x).2.trans ?_)
      have hmul_bd : |F₁ x * F₂ x| ≤ q ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (hF₁_bd x) (hF₂_bd x) (abs_nonneg _) hq.le
      nlinarith
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (pairLR p F₁ (x, y) * pairLR p F₂ (x, y)) ∂με ∂μX
        ≤ ∫⁻ _x, ENNReal.ofReal (1 + Q * q ^ 2) ∂μX := lintegral_mono hpt_x
      _ = ENNReal.ofReal (1 + Q * q ^ 2) := by simp
  have hint_one : Integrable (fun w ↦ pairLR p F₁ w * pairLR p F₂ w) (μX.prod με) :=
    (lintegral_ofReal_ne_top_iff_integrable hprod_meas.aestronglyMeasurable
      (ae_of_all _ hprod_nn)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_one)
  have hXabs_int : Integrable (fun x ↦ |F₁ x * F₂ x|) μX := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp (hF₁.mul hF₂)).aestronglyMeasurable) (q ^ 2)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, sq]
    exact mul_le_mul (hF₁_bd x) (hF₂_bd x) (abs_nonneg _) hq.le
  have hone_le :
      ∫ w, pairLR p F₁ w * pairLR p F₂ w ∂(μX.prod με) ≤ 1 + Q * ∫ x, |F₁ x * F₂ x| ∂μX := by
    have hbound_nn : 0 ≤ 1 + Q * ∫ x, |F₁ x * F₂ x| ∂μX := by
      have hi : 0 ≤ ∫ x, |F₁ x * F₂ x| ∂μX := integral_nonneg fun _ ↦ abs_nonneg _
      nlinarith
    rw [← ENNReal.ofReal_le_ofReal_iff hbound_nn,
      ofReal_integral_eq_lintegral_ofReal hint_one (ae_of_all _ hprod_nn),
      lintegral_prod _ hprod_meas.ennreal_ofReal.aemeasurable]
    have hpt_x : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫⁻ y : ℝ, ENNReal.ofReal (pairLR p F₁ (x, y) * pairLR p F₂ (x, y)) ∂με ≤
          ENNReal.ofReal (1 + Q * |F₁ x * F₂ x|) := fun x ↦ by
      have hm_xy : Measurable (fun y : ℝ ↦
          ENNReal.ofReal (pairLR p F₁ (x, y) * pairLR p F₂ (x, y))) :=
        hprod_meas.ennreal_ofReal.comp measurable_prodMk_left
      rw [hμε, lintegral_withDensity_eq_lintegral_mul volume hp_meas.ennreal_ofReal hm_xy]
      simp only [Pi.mul_apply]
      have heq_fn : (fun y : ℝ ↦
          ENNReal.ofReal (p y) * ENNReal.ofReal (pairLR p F₁ (x, y) * pairLR p F₂ (x, y))) =
          fun y : ℝ ↦ ENNReal.ofReal (p (y + (-F₁ x)) * p (y + (-F₂ x)) / p y) := by
        ext y
        simp only [pairLR_def, ← ENNReal.ofReal_mul (hp_pos y).le]
        congr 1
        have hpy : p y ≠ 0 := (hp_pos y).ne'
        rw [← sub_eq_add_neg, ← sub_eq_add_neg]
        field_simp [hpy]
      rw [heq_fn, ← ofReal_integral_eq_lintegral_ofReal (hinner_bd x).1
        (ae_of_all _ fun y ↦ div_nonneg (mul_nonneg (hp_pos _).le (hp_pos _).le) (hp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (hinner_bd x).2
    have hsum_int : Integrable (fun x ↦ 1 + Q * |F₁ x * F₂ x|) μX :=
      (integrable_const 1).add (hXabs_int.const_mul Q)
    have hsum_eq :
        ∫⁻ x, ENNReal.ofReal (1 + Q * |F₁ x * F₂ x|) ∂μX =
          ENNReal.ofReal (1 + Q * ∫ x, |F₁ x * F₂ x| ∂μX) := by
      have hnn_sum : ∀ x, 0 ≤ 1 + Q * |F₁ x * F₂ x| := fun x ↦
        add_nonneg zero_le_one (mul_nonneg hQ.le (abs_nonneg _))
      rw [← ofReal_integral_eq_lintegral_ofReal hsum_int (ae_of_all _ hnn_sum)]
      congr 1
      have hQint : Integrable (fun x ↦ Q * |F₁ x * F₂ x|) μX := hXabs_int.const_mul Q
      rw [integral_add (integrable_const 1) hQint, integral_const, probReal_univ, smul_eq_mul,
        mul_one, integral_const_mul]
    exact (lintegral_mono hpt_x).trans_eq hsum_eq
  have hfun_prod : (fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      sampleLR n p F₁ ω * sampleLR n p F₂ ω) =
      fun ω ↦ ∏ k : Fin n, (pairLR p F₁ (ω k) * pairLR p F₂ (ω k)) := by
    ext ω; simp only [sampleLR_def, Finset.prod_mul_distrib]
  have hint_pair0 : Integrable (fun w ↦ pairLR p F₁ w * pairLR p F₂ w)
      (regressionPairLaw 0 μX με) := by
    rwa [regressionPairLaw_zero]
  have _ : IsProbabilityMeasure (regressionPairLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) μX με) :=
    isProbabilityMeasure_regressionPairLaw measurable_const μX με
  rw [regressionSampleLaw_def, hfun_prod]
  refine ⟨Integrable.fintype_prod (fun _ : Fin n ↦ hint_pair0), ?_⟩
  rw [integral_fintype_prod_eq_prod (f := fun _ w ↦ pairLR p F₁ w * pairLR p F₂ w)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, regressionPairLaw_zero]
  have hone_nn : 0 ≤ ∫ w, pairLR p F₁ w * pairLR p F₂ w ∂(μX.prod με) :=
    integral_nonneg hprod_nn
  have hexp_one :
      ∫ w, pairLR p F₁ w * pairLR p F₂ w ∂(μX.prod με) ≤
        Real.exp (Q * ∫ x, |F₁ x * F₂ x| ∂μX) :=
    hone_le.trans (by
      rw [add_comm]
      exact Real.add_one_le_exp (Q * ∫ x, |F₁ x * F₂ x| ∂μX))
  calc (∫ w, pairLR p F₁ w * pairLR p F₂ w ∂(μX.prod με)) ^ n
      ≤ (Real.exp (Q * ∫ x, |F₁ x * F₂ x| ∂μX)) ^ n :=
        pow_le_pow_left₀ hone_nn hexp_one n
    _ = Real.exp ((n : ℝ) * (Q * ∫ x, |F₁ x * F₂ x| ∂μX)) := by
        rw [← Real.exp_nat_mul]
    _ = Real.exp ((n : ℝ) * Q * ∫ x, |F₁ x * F₂ x| ∂μX) := by ring_nf

/-- Under `HasBoundedProjectedDensities μX 𝔤`, for any `1 ≤ k ≤ d`, any `O ∈ stiefelMatrices k d`,
and any nonnegative Lebesgue-integrable `h : EuclideanSpace ℝ (Fin k) → ℝ`, the composition
`x ↦ h (O x)` is `μX`-integrable and satisfies `∫ x, h (O x) ∂μX ≤ 𝔤 * ∫ z, h z`. -/
theorem integral_comp_stiefel_le {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {𝔤 : ℝ}
    (hdesign : HasBoundedProjectedDensities μX 𝔤)
    {O : Matrix (Fin k) (Fin d) ℝ} (hO : O ∈ stiefelMatrices k d)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ z, 0 ≤ h z)
    (hh_int : Integrable h volume) :
    Integrable (fun x ↦ h (Matrix.toEuclideanLin O x)) μX ∧
      ∫ x, h (Matrix.toEuclideanLin O x) ∂μX ≤ 𝔤 * ∫ z, h z := by
  rcases hdesign with ⟨h𝔤, hdens⟩
  obtain ⟨hpdf, hle⟩ := hdens k hk1 hkd O hO
  have hmap_le : Measure.map (Matrix.toEuclideanLin O) μX ≤ (ENNReal.ofReal 𝔤) • volume := by
    rw [map_eq_withDensity_pdf (Matrix.toEuclideanLin O) μX volume]
    refine (withDensity_mono hle).trans_eq ?_
    rw [withDensity_const]
  have hO_cont : Continuous (Matrix.toEuclideanLin O) :=
    LinearMap.continuous_of_finiteDimensional _
  have hlint_le :
      ∫⁻ x, ENNReal.ofReal (h (Matrix.toEuclideanLin O x)) ∂μX ≤
        ENNReal.ofReal (𝔤 * ∫ z, h z) := by
    calc ∫⁻ x, ENNReal.ofReal (h (Matrix.toEuclideanLin O x)) ∂μX
        = ∫⁻ z, ENNReal.ofReal (h z) ∂(Measure.map (Matrix.toEuclideanLin O) μX) := by
          rw [lintegral_map hh_meas.ennreal_ofReal hO_cont.measurable]
      _ ≤ ∫⁻ z, ENNReal.ofReal (h z) ∂((ENNReal.ofReal 𝔤) • volume) :=
          lintegral_mono' hmap_le le_rfl
      _ = ENNReal.ofReal 𝔤 * ∫⁻ z, ENNReal.ofReal (h z) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ENNReal.ofReal (𝔤 * ∫ z, h z) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn),
            ENNReal.ofReal_mul h𝔤.le]
  have hint_comp : Integrable (fun x ↦ h (Matrix.toEuclideanLin O x)) μX :=
    (lintegral_ofReal_ne_top_iff_integrable (hh_meas.comp hO_cont.measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hh_nn _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_le)
  refine ⟨hint_comp, ?_⟩
  have hrhs_nn : 0 ≤ 𝔤 * ∫ z, h z := mul_nonneg h𝔤.le (integral_nonneg hh_nn)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ofReal_integral_eq_lintegral_ofReal hint_comp (ae_of_all _ fun x ↦ hh_nn _)]
  exact hlint_le

/-- Specialization of `integral_comp_stiefel_le` to `k = d` and `O = 1`: when `1 ≤ d`,
`∫ x, h x ∂μX ≤ 𝔤 * ∫ x, h x`. -/
theorem integral_le_of_hasBoundedProjectedDensities {d : ℕ} (hd : 1 ≤ d)
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {𝔤 : ℝ}
    (hdesign : HasBoundedProjectedDensities μX 𝔤)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_int : Integrable h volume) :
    Integrable h μX ∧ ∫ x, h x ∂μX ≤ 𝔤 * ∫ x, h x := by
  simpa using integral_comp_stiefel_le hd le_rfl hdesign (one_mem_stiefelMatrices d)
    hh_meas hh_nn hh_int

/-! ### 6. Joint intended-domain Gaussian witnesses -/

/-- The standard normal distribution `gaussianReal 0 1` satisfies
`HasPositiveNoiseDensity`. -/
theorem hasPositiveNoiseDensity_gaussianReal_zero_one :
    HasPositiveNoiseDensity (gaussianReal 0 1) (gaussianPDFReal 0 1) :=
  ⟨measurable_gaussianPDFReal 0 1, fun y ↦ gaussianPDFReal_pos 0 1 y one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero⟩

/-- The standard normal density `gaussianPDFReal 0 1` satisfies
`HasNoiseRatioBound` with `q = 1` and `Q = Real.exp 1`. -/
theorem hasNoiseRatioBound_gaussianPDFReal_zero_one :
    HasNoiseRatioBound (gaussianPDFReal 0 1) 1 (Real.exp 1) := by
  refine ⟨one_pos, Real.exp_pos 1, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  have hfn : (fun y : ℝ ↦ gaussianPDFReal 0 1 (y + v₁) * gaussianPDFReal 0 1 (y + v₂) /
      gaussianPDFReal 0 1 y) =
      fun y : ℝ ↦ Real.exp (v₁ * v₂) * gaussianPDFReal (-(v₁ + v₂)) 1 y := by
    ext y
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hpi : (√(2 * π))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp_pos : Real.exp (-y ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
    calc (√(2 * π))⁻¹ * Real.exp (-(y + v₁) ^ 2 / 2) *
          ((√(2 * π))⁻¹ * Real.exp (-(y + v₂) ^ 2 / 2)) /
          ((√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2))
        = (√(2 * π))⁻¹ * (Real.exp (-(y + v₁) ^ 2 / 2) * Real.exp (-(y + v₂) ^ 2 / 2) /
            Real.exp (-y ^ 2 / 2)) := by
          field_simp [hpi, hexp_pos]
      _ = (√(2 * π))⁻¹ *
            Real.exp (-(y + v₁) ^ 2 / 2 + -(y + v₂) ^ 2 / 2 - -y ^ 2 / 2) := by
          rw [← Real.exp_add, ← Real.exp_sub]
      _ = Real.exp (v₁ * v₂) * ((√(2 * π))⁻¹ * Real.exp (-(y - -(v₁ + v₂)) ^ 2 / 2)) := by
          rw [mul_comm (Real.exp (v₁ * v₂)), mul_assoc, ← Real.exp_add]
          congr 2; ring
  rw [hfn]
  refine ⟨(integrable_gaussianPDFReal _ 1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]
  have hprod_le1 : |v₁ * v₂| ≤ 1 := by
    rw [abs_mul]
    calc |v₁| * |v₂| ≤ 1 * 1 :=
          mul_le_mul (abs_le.mpr ⟨hv₁.1, hv₁.2⟩) (abs_le.mpr ⟨hv₂.1, hv₂.2⟩)
            (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hexp_bound : ∀ u : ℝ, |u| ≤ 1 → Real.exp u ≤ 1 + Real.exp 1 * |u| := fun u hu ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp) (s := Icc (0 : ℝ) 1) (x := 0) (y := |u|)
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos x).le]
        exact Real.exp_le_exp.mpr hx.2)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨abs_nonneg u, hu⟩
    simp only [Real.norm_eq_abs, Real.exp_zero, sub_zero, abs_abs] at hmvt
    have h1 : Real.exp |u| - 1 ≤ Real.exp 1 * |u| := (le_abs_self _).trans hmvt
    have h2 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
    linarith
  exact hexp_bound (v₁ * v₂) hprod_le1

/-- The standard multivariate Gaussian distribution `stdGaussian (EuclideanSpace ℝ (Fin d))`
satisfies `HasBoundedProjectedDensities` with `𝔤 = 1` for every dimension
`d : ℕ`. -/
theorem hasBoundedProjectedDensities_stdGaussian (d : ℕ) :
    HasBoundedProjectedDensities (stdGaussian (EuclideanSpace ℝ (Fin d))) 1 := by
  refine ⟨one_pos, fun k _ _ O hO ↦ ?_⟩
  have hmap_std :
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (Matrix.toEuclideanLin O) =
        stdGaussian (EuclideanSpace ℝ (Fin k)) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hO_cont : Continuous (Matrix.toEuclideanLin O) :=
      LinearMap.continuous_of_finiteDimensional _
    have hadj : ∀ x : EuclideanSpace ℝ (Fin d),
        inner ℝ (Matrix.toEuclideanLin O x) t =
          inner ℝ x (Matrix.toEuclideanLin O.transpose t) := by
      intro x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change ∑ i : Fin k, t.ofLp i * (O.mulVec x.ofLp) i =
          ∑ j : Fin d, (O.transpose.mulVec t.ofLp) j * x.ofLp j
      have h1 : ∑ i : Fin k, t.ofLp i * (O.mulVec x.ofLp) i = dotProduct t.ofLp (O.mulVec x.ofLp) :=
        rfl
      have h2 : ∑ j : Fin d, (O.transpose.mulVec t.ofLp) j * x.ofLp j =
          dotProduct (O.transpose.mulVec t.ofLp) x.ofLp := rfl
      rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [charFun_apply, integral_map hO_cont.measurable.aemeasurable
      (by fun_prop :
        AEStronglyMeasurable (fun y ↦ Complex.exp ((inner ℝ y t : ℂ) * Complex.I)) _)]
    simp_rw [hadj]
    rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian,
      norm_toEuclideanLin_transpose_eq_of_mem_stiefelMatrices hO]
  have hstd_le_vol : stdGaussian (EuclideanSpace ℝ (Fin k)) ≤ volume := by
    rw [← map_pi_eq_stdGaussian (ι := Fin k)]
    have _ : SigmaFinite (volume.withDensity (gaussianPDF 0 1)) := by
      rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
      infer_instance
    have hpi_wd : (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) =
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).withDensity
          (fun x ↦ ∏ i : Fin k, gaussianPDF 0 1 (x i)) := by
      simp_rw [gaussianReal_of_var_ne_zero (0 : ℝ) one_ne_zero]
      exact pi_fin_withDensity k volume (measurable_gaussianPDF 0 1)
    have hpi_le : (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) ≤ volume := by
      rw [hpi_wd]
      refine (withDensity_mono (ae_of_all _ fun x ↦ ?_)).trans_eq withDensity_one
      refine Finset.prod_le_one fun i _ ↦ ?_
      rw [gaussianPDF, ENNReal.ofReal_le_one]
      have h2pi : (1 : ℝ) ≤ √(2 * π) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
      have hinv : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi
      have hexp1 : Real.exp (-x i ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have hsq := sq_nonneg (x i); linarith)
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      calc (√(2 * π))⁻¹ * Real.exp (-x i ^ 2 / 2) ≤ 1 * 1 :=
            mul_le_mul hinv hexp1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hvol_eq :
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).map (@WithLp.toLp 2 (Fin k → ℝ)) =
          (volume : Measure (EuclideanSpace ℝ (Fin k))) :=
      (PiLp.volume_preserving_toLp (Fin k)).map_eq
    rw [← hvol_eq, Measure.le_iff]
    intro s hs
    rw [Measure.map_apply (PiLp.volume_preserving_toLp (Fin k)).measurable hs,
      Measure.map_apply (PiLp.volume_preserving_toLp (Fin k)).measurable hs]
    exact hpi_le _
  have hmap_le_vol :
      Measure.map (Matrix.toEuclideanLin O) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ volume :=
    hmap_std.symm ▸ hstd_le_vol
  have hO_meas : Measurable (Matrix.toEuclideanLin O) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hpdf : HasPDF (Matrix.toEuclideanLin O) (stdGaussian (EuclideanSpace ℝ (Fin d))) volume :=
    ⟨hO_meas.aemeasurable, inferInstance, Measure.absolutelyContinuous_of_le hmap_le_vol⟩
  refine ⟨hpdf, ?_⟩
  have hrn := Measure.rnDeriv_le_one_of_le hmap_le_vol
  filter_upwards [hrn] with x hx
  simpa [pdf_def, ENNReal.ofReal_one] using hx


end Papers.arxiv_2610_19208
