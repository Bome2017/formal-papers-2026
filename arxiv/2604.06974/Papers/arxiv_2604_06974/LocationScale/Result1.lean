module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2604_06974.LocationScale.FIMAndDecoupling
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Result 1: Gaussian Maximization of the Mean Cramér-Rao Bound under Symmetry

Formalization of Section IV-B, Result 1 (`\label{re:Gaussian best}`, Equations (7)–(8), lines
276–365) from Jean-Pierre Delmas and Habti Abeida, *"The Gaussian data assumption does not always
lead to the largest CRB"* (`arXiv:2604.06974v2`, `paper4.tex`).
-/

public section

namespace Papers.arxiv_2604_06974

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder Kronecker ENNReal NNReal

/-! ### 1. Coordinatewise and multi-dimensional Stein integration by parts -/

section SteinIBP

/-- Product differentiation rule $\frac{d[y p_y(y)]}{dy} = p_y(y) + y p_y'(y)$ (line 332). -/
theorem hasDerivAt_id_mul_pdf {py : ℝ → ℝ} {y dpy : ℝ} (hpy : HasDerivAt py dpy y) :
    HasDerivAt (fun t : ℝ ↦ t * py t) (py y + y * dpy) y :=
  ((hasDerivAt_id y).mul hpy).congr_deriv (by dsimp [id]; ring)

/-- **1D Stein integration-by-parts identity** $\int_{-\infty}^{+\infty} y p_y'(y)\,dy = -1$
(lines 331–343). -/
theorem integral_mul_deriv_pdf_eq_neg_one {py dpy : ℝ → ℝ}
    (hpy : ∀ y : ℝ, HasDerivAt py (dpy y) y) (hint_mul : Integrable (fun y : ℝ ↦ y * dpy y))
    (hint_py : Integrable py) (h_bot : Tendsto (fun y : ℝ ↦ y * py y) atBot (nhds 0))
    (h_top : Tendsto (fun y : ℝ ↦ y * py y) atTop (nhds 0)) (hnorm : ∫ y : ℝ, py y = 1) :
    ∫ y : ℝ, y * dpy y = -1 := by
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (u := fun y : ℝ ↦ y) (v := py) (u' := fun _ : ℝ ↦ (1 : ℝ)) (v' := dpy)
    (fun y _ ↦ hasDerivAt_id y) (fun y _ ↦ hpy y) hint_mul
    (by simpa [Pi.mul_def, one_mul] using hint_py) h_bot h_top
  simpa [one_mul, hnorm] using hibp

private lemma hasDerivAt_update_apply {ι : Type*} [DecidableEq ι]
    (y : ι → ℝ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update y j s i) ((1 : Matrix ι ι ℝ) i j) t := by
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq]
    exact (hasDerivAt_id t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ Function.update_self i s y)
  · rw [Matrix.one_apply_ne hij]
    exact (hasDerivAt_const t (y i)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ Function.update_of_ne hij s y)

/-- Coordinatewise product differentiation rule
$\frac{\partial [y_i p_y(\mathbf{y})]}{\partial y_j} =
y_i \frac{\partial p_y(\mathbf{y})}{\partial y_j} + \delta_{i,j} p_y(\mathbf{y})$ (line 332). -/
theorem hasDerivAt_update_coord_mul_pdf {ι : Type*} [DecidableEq ι]
    {py : (ι → ℝ) → ℝ} {y : ι → ℝ} {dpy : ℝ} (i j : ι)
    (hpy : HasDerivAt (fun t : ℝ ↦ py (Function.update y j t)) dpy (y j)) :
    HasDerivAt (fun t : ℝ ↦ Function.update y j t i * py (Function.update y j t))
      (y i * dpy + (1 : Matrix ι ι ℝ) i j * py y) (y j) := by
  refine ((hasDerivAt_update_apply y i j (y j)).mul hpy).congr_deriv ?_
  simp only [Function.update_eq_self]; ring

/-- Coordinatewise Stein integration-by-parts identity along the $j$-th coordinate
(lines 332–343). -/
theorem integral_update_coord_mul_deriv_pdf {ι : Type*} [DecidableEq ι]
    {py : (ι → ℝ) → ℝ} {dpy : ℝ → ℝ} (y : ι → ℝ) (i j : ι)
    (hpy : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ py (Function.update y j s)) (dpy t) t)
    (hint_mul : Integrable (fun t : ℝ ↦ Function.update y j t i * dpy t))
    (hint_py : Integrable (fun t : ℝ ↦ (1 : Matrix ι ι ℝ) i j * py (Function.update y j t)))
    (h_bot : Tendsto (fun t : ℝ ↦ Function.update y j t i * py (Function.update y j t))
      atBot (nhds 0))
    (h_top : Tendsto (fun t : ℝ ↦ Function.update y j t i * py (Function.update y j t))
      atTop (nhds 0)) :
    ∫ t : ℝ, Function.update y j t i * dpy t =
      -(1 : Matrix ι ι ℝ) i j * ∫ t : ℝ, py (Function.update y j t) := by
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (u := fun s : ℝ ↦ Function.update y j s i) (v := fun s : ℝ ↦ py (Function.update y j s))
    (u' := fun _ : ℝ ↦ (1 : Matrix ι ι ℝ) i j) (v' := dpy)
    (fun t _ ↦ hasDerivAt_update_apply y i j t) (fun t _ ↦ hpy t) hint_mul hint_py h_bot h_top
  rw [hibp, integral_const_mul]; ring

private local instance instUniqueSubtypeEq {ι : Type*} (j : ι) : Unique {k : ι // k = j} :=
  ⟨⟨⟨j, rfl⟩⟩, fun ⟨_, hk⟩ ↦ Subtype.ext hk⟩

private noncomputable def coordSplitEquiv {ι : Type*} [DecidableEq ι] (j : ι) :
    (ι → ℝ) ≃ᵐ ℝ × ({k : ι // ¬(k = j)} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun k ↦ k = j)).trans
    ((MeasurableEquiv.funUnique {k : ι // k = j} ℝ).prodCongr
      (MeasurableEquiv.refl ({k : ι // ¬(k = j)} → ℝ)))

private lemma volume_preserving_coordSplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    MeasurePreserving (coordSplitEquiv j) volume volume := by
  have he₁ : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun k ↦ k = j)) volume volume := by
    convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun k ↦ k = j)
  have he₂ : MeasurePreserving (MeasurableEquiv.funUnique {k : ι // k = j} ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique {k : ι // k = j} ℝ
  have he₃ : MeasurePreserving ((MeasurableEquiv.funUnique {k : ι // k = j} ℝ).prodCongr
      (MeasurableEquiv.refl ({k : ι // ¬(k = j)} → ℝ))) volume volume := by
    convert he₂.prod (MeasurePreserving.id (volume : Measure ({k : ι // ¬(k = j)} → ℝ))); rfl
  exact he₃.comp he₁

private lemma coordSplitEquiv_symm_apply {ι : Type*} [DecidableEq ι] (j : ι)
    (t : ℝ) (z : {k : ι // ¬(k = j)} → ℝ) (k : ι) :
    (coordSplitEquiv j).symm (t, z) k = if hk : k = j then t else z ⟨k, hk⟩ := rfl

private lemma update_coordSplitEquiv_symm {ι : Type*} [DecidableEq ι] (j : ι)
    (t s : ℝ) (z : {k : ι // ¬(k = j)} → ℝ) :
    Function.update ((coordSplitEquiv j).symm (t, z)) j s = (coordSplitEquiv j).symm (s, z) := by
  ext k; by_cases hk : k = j <;> simp [coordSplitEquiv_symm_apply, hk]

private lemma integral_fubini_coordSplit {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    {g : (ι → ℝ) → ℝ} (hg : Integrable g volume) :
    (∫ y : ι → ℝ, g y =
      ∫ z : {k : ι // ¬(k = j)} → ℝ, ∫ t : ℝ, g ((coordSplitEquiv j).symm (t, z))) ∧
    (∀ᵐ z : {k : ι // ¬(k = j)} → ℝ ∂volume,
      Integrable (fun t : ℝ ↦ g ((coordSplitEquiv j).symm (t, z))) volume) := by
  have hmp := (volume_preserving_coordSplitEquiv j).symm
  have hg_prod : Integrable (fun p : ℝ × ({k : ι // ¬(k = j)} → ℝ) ↦
      g ((coordSplitEquiv j).symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (coordSplitEquiv j).symm.measurableEmbedding).2 hg
  exact ⟨by rw [← hmp.integral_comp' g]; exact MeasureTheory.integral_prod_symm _ hg_prod,
    hg_prod.prod_left_ae⟩

/-- **Multi-dimensional Stein integration-by-parts identity** via Fubini's theorem:
$\int_{\mathbb{R}^n} y_i \frac{\partial p_y(\mathbf{y})}{\partial y_j}\,d\mathbf{y} = -\delta_{i,j}$
(lines 331–343). -/
theorem integral_coord_mul_partial_pdf_eq_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {py : (ι → ℝ) → ℝ} {dpy : (ι → ℝ) → (ι → ℝ)} (i j : ι)
    (hpy : ∀ y : ι → ℝ, HasDerivAt (fun t : ℝ ↦ py (Function.update y j t)) (dpy y j) (y j))
    (hint_py : Integrable py volume) (hnorm : ∫ y : ι → ℝ, py y = 1)
    (hint_mul : Integrable (fun y : ι → ℝ ↦ y i * dpy y j) volume)
    (h_bot : ∀ y : ι → ℝ,
      Tendsto (fun t : ℝ ↦ Function.update y j t i * py (Function.update y j t)) atBot (nhds 0))
    (h_top : ∀ y : ι → ℝ,
      Tendsto (fun t : ℝ ↦ Function.update y j t i * py (Function.update y j t)) atTop (nhds 0)) :
    ∫ y : ι → ℝ, y i * dpy y j = -(1 : Matrix ι ι ℝ) i j := by
  obtain ⟨hpy_eq, hpy_ae⟩ := integral_fubini_coordSplit j hint_py
  obtain ⟨hmul_eq, hmul_ae⟩ := integral_fubini_coordSplit j hint_mul
  have hae : ∀ᵐ z : {k : ι // ¬(k = j)} → ℝ ∂volume,
      (∫ t : ℝ, (coordSplitEquiv j).symm (t, z) i * dpy ((coordSplitEquiv j).symm (t, z)) j) =
        -(1 : Matrix ι ι ℝ) i j * ∫ t : ℝ, py ((coordSplitEquiv j).symm (t, z)) := by
    filter_upwards [hpy_ae, hmul_ae] with z hz_py hz_mul
    let y₀ : ι → ℝ := (coordSplitEquiv j).symm (0, z)
    have hslice : ∀ t : ℝ, (coordSplitEquiv j).symm (t, z) = Function.update y₀ j t :=
      fun t ↦ (update_coordSplitEquiv_symm j 0 t z).symm
    simp_rw [hslice] at hz_py hz_mul ⊢
    refine integral_update_coord_mul_deriv_pdf y₀ i j (fun t ↦ ?_) hz_mul
      (hz_py.const_mul _) (h_bot y₀) (h_top y₀)
    simpa only [Function.update_idem, Function.update_self] using hpy (Function.update y₀ j t)
  rw [hmul_eq, integral_congr_ae hae, integral_const_mul, ← hpy_eq, hnorm, mul_one]

/-- **Multi-dimensional Stein score identity under `densityMeasure py`**:
$\mathrm{E}_{p_y}[y_i \xi_j(\mathbf{y})] = -\delta_{i,j}$ (lines 331–343). -/
theorem integral_coord_mul_normalizedScore_densityMeasure_eq_neg_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {py : (ι → ℝ) → ℝ} {dpy : (ι → ℝ) → (ι → ℝ)} (i j : ι)
    (hpy_pos : ∀ y : ι → ℝ, 0 < py y) (hpy_meas : Measurable py)
    (hpy : ∀ y : ι → ℝ, HasDerivAt (fun t : ℝ ↦ py (Function.update y j t)) (dpy y j) (y j))
    (hint_py : Integrable py volume) (hnorm : ∫ y : ι → ℝ, py y = 1)
    (hint_mul : Integrable (fun y : ι → ℝ ↦ y i * dpy y j) volume)
    (h_bot : ∀ y : ι → ℝ,
      Tendsto (fun t : ℝ ↦ Function.update y j t i * py (Function.update y j t)) atBot (nhds 0))
    (h_top : ∀ y : ι → ℝ,
      Tendsto (fun t : ℝ ↦ Function.update y j t i * py (Function.update y j t)) atTop (nhds 0)) :
    ∫ y : ι → ℝ, y i * normalizedScore py dpy y j ∂(densityMeasure py) =
      -(1 : Matrix ι ι ℝ) i j := by
  rw [integral_densityMeasure_real hpy_meas (fun y ↦ (hpy_pos y).le)]
  have hcongr : (fun y : ι → ℝ ↦ y i * normalizedScore py dpy y j * py y) =
      fun y ↦ y i * dpy y j := by
    ext y; rw [normalizedScore_apply]; have hne : py y ≠ 0 := (hpy_pos y).ne'; field_simp
  rw [hcongr]
  exact integral_coord_mul_partial_pdf_eq_neg_one i j hpy hint_py hnorm hint_mul h_bot h_top

end SteinIBP

/-! ### 2. Regular normalized distributions and density-level regularity -/

section RegularNormalized

/-- A regular normalized probability measure on $\mathbb{R}^\iota$ satisfying
$\mathrm{E}[\mathbf{y}\mathbf{y}^T] = \mathbf{I}_n$ (line 324) and the Stein score identity
$\mathrm{E}[\mathbf{y}\boldsymbol{\xi}^T(\mathbf{y})] = -\mathbf{I}_n$ (line 343). -/
structure RegularNormalizedMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Probability measure of the normalized random vector $\mathbf{y}$. -/
  μ : Measure (ι → ℝ)
  /-- Proof that `μ` is a probability measure. -/
  isProbability : IsProbabilityMeasure μ := by infer_instance
  /-- Normalized location score vector $\boldsymbol{\xi}(\mathbf{y})$. -/
  ξ : (ι → ℝ) → (ι → ℝ)
  /-- Integrability of coordinate products $y_i y_j$. -/
  integrable_coord_mul : ∀ i j : ι, Integrable (fun y ↦ y i * y j) μ
  /-- Integrability of coordinate-score products $y_i \xi_j(\mathbf{y})$. -/
  integrable_coord_mul_score : ∀ i j : ι, Integrable (fun y ↦ y i * ξ y j) μ
  /-- Integrability of score products $\xi_i(\mathbf{y}) \xi_j(\mathbf{y})$. -/
  integrable_score_mul : ∀ i j : ι, Integrable (fun y ↦ ξ y i * ξ y j) μ
  /-- Unit covariance normalization $\mathrm{E}[\mathbf{y}\mathbf{y}^T] = \mathbf{I}_n$. -/
  cov_eq_one : ∀ i j : ι, ∫ y, y i * y j ∂μ = (1 : Matrix ι ι ℝ) i j
  /-- Stein score identity
  $\mathrm{E}[\mathbf{y}\boldsymbol{\xi}^T(\mathbf{y})] = -\mathbf{I}_n$. -/
  coord_score_eq_neg_one : ∀ i j : ι, ∫ y, y i * ξ y j ∂μ = -(1 : Matrix ι ι ℝ) i j

instance instIsProbabilityMeasureRegularNormalizedMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : RegularNormalizedMeasure ι) : IsProbabilityMeasure M.μ := M.isProbability

/-- Extensionality for `RegularNormalizedMeasure`. -/
theorem RegularNormalizedMeasure.ext {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : RegularNormalizedMeasure ι} (hμ : M₁.μ = M₂.μ) (hξ : M₁.ξ = M₂.ξ) : M₁ = M₂ := by
  cases M₁; cases M₂; simp only [RegularNormalizedMeasure.mk.injEq]; exact ⟨hμ, hξ⟩

/-- A regular normalized probability density $p_y$ on $\mathbb{R}^\iota$ from whose regularity
the Stein score identity $\mathrm{E}[\mathbf{y}\boldsymbol{\xi}^T(\mathbf{y})] = -\mathbf{I}_n$
is derived rather than assumed. -/
structure RegularNormalizedDensity (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Normalized probability density $p_y(\mathbf{y})$. -/
  py : (ι → ℝ) → ℝ
  /-- Coordinate partial derivative vector $\nabla p_y(\mathbf{y})$. -/
  dpy : (ι → ℝ) → (ι → ℝ)
  /-- Strict positivity $p_y(\mathbf{y}) > 0$ everywhere. -/
  py_pos : ∀ y : ι → ℝ, 0 < py y
  /-- Continuity of $p_y$. -/
  continuous_py : Continuous py
  /-- Existence of coordinatewise partial derivatives $\partial p_y / \partial y_j$. -/
  hasDerivAt_coord : ∀ (y : ι → ℝ) (j : ι),
    HasDerivAt (fun t : ℝ ↦ py (Function.update y j t)) (dpy y j) (y j)
  /-- Lebesgue integrability of $p_y$. -/
  integrable_py : Integrable py volume
  /-- Unit total mass $\int_{\mathbb{R}^n} p_y(\mathbf{y})\,d\mathbf{y} = 1$. -/
  integral_py_eq_one : ∫ y : ι → ℝ, py y = 1
  /-- Integrability of $y_i y_j$ under `densityMeasure py`. -/
  integrable_coord_mul : ∀ i j : ι,
    Integrable (fun y : ι → ℝ ↦ y i * y j) (densityMeasure py)
  /-- Lebesgue integrability of $y_i \partial p_y(\mathbf{y}) / \partial y_j$. -/
  integrable_coord_mul_deriv : ∀ i j : ι, Integrable (fun y : ι → ℝ ↦ y i * dpy y j) volume
  /-- Integrability of $\xi_i(\mathbf{y})\xi_j(\mathbf{y})$ under `densityMeasure py`. -/
  integrable_score_mul : ∀ i j : ι,
    Integrable (fun y : ι → ℝ ↦ normalizedScore py dpy y i * normalizedScore py dpy y j)
      (densityMeasure py)
  /-- Unit covariance normalization $\mathrm{E}[\mathbf{y}\mathbf{y}^T] = \mathbf{I}_n$. -/
  cov_eq_one : ∀ i j : ι, ∫ y : ι → ℝ, y i * y j ∂(densityMeasure py) = (1 : Matrix ι ι ℝ) i j
  /-- Coordinate slice decay $y_i p_y(\mathbf{y}) \to 0$ as $y_j \to -\infty$. -/
  tendsto_slice_atBot : ∀ (y : ι → ℝ) (i j : ι),
    Tendsto (fun t : ℝ ↦ Function.update y j t i * py (Function.update y j t)) atBot (nhds 0)
  /-- Coordinate slice decay $y_i p_y(\mathbf{y}) \to 0$ as $y_j \to +\infty$. -/
  tendsto_slice_atTop : ∀ (y : ι → ℝ) (i j : ι),
    Tendsto (fun t : ℝ ↦ Function.update y j t i * py (Function.update y j t)) atTop (nhds 0)

/-- Derivation of $\mathrm{E}_{p_y}[\mathbf{y}\boldsymbol{\xi}^T(\mathbf{y})] = -\mathbf{I}_n$
from `RegularNormalizedDensity` regularity. -/
theorem RegularNormalizedDensity.coord_score_eq_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : RegularNormalizedDensity ι) (i j : ι) :
    ∫ y : ι → ℝ, y i * normalizedScore D.py D.dpy y j ∂(densityMeasure D.py) =
      -(1 : Matrix ι ι ℝ) i j :=
  integral_coord_mul_normalizedScore_densityMeasure_eq_neg_one i j D.py_pos
    D.continuous_py.measurable (fun y ↦ D.hasDerivAt_coord y j) D.integrable_py
    D.integral_py_eq_one (D.integrable_coord_mul_deriv i j)
    (fun y ↦ D.tendsto_slice_atBot y i j) (fun y ↦ D.tendsto_slice_atTop y i j)

/-- Coercion from `RegularNormalizedDensity` to `RegularNormalizedMeasure`. -/
noncomputable def RegularNormalizedDensity.toRegularNormalizedMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (D : RegularNormalizedDensity ι) :
    RegularNormalizedMeasure ι where
  μ := densityMeasure D.py
  isProbability :=
    isProbabilityMeasure_densityMeasure (fun y ↦ (D.py_pos y).le) D.integral_py_eq_one
  ξ := normalizedScore D.py D.dpy
  integrable_coord_mul := D.integrable_coord_mul
  integrable_coord_mul_score i j := by
    rw [integrable_densityMeasure_iff D.continuous_py.measurable (fun y ↦ (D.py_pos y).le)]
    have hrew : (fun y : ι → ℝ ↦ D.py y • (y i * normalizedScore D.py D.dpy y j)) =
        fun y ↦ y i * D.dpy y j := by
      ext y; rw [smul_eq_mul, normalizedScore_apply]
      have hne : D.py y ≠ 0 := (D.py_pos y).ne'; field_simp
    rw [hrew]; exact D.integrable_coord_mul_deriv i j
  integrable_score_mul := D.integrable_score_mul
  cov_eq_one := D.cov_eq_one
  coord_score_eq_neg_one := D.coord_score_eq_neg_one

@[simp, grind =]
theorem RegularNormalizedDensity.toRegularNormalizedMeasure_μ
    {ι : Type*} [Fintype ι] [DecidableEq ι] (D : RegularNormalizedDensity ι) :
    D.toRegularNormalizedMeasure.μ = densityMeasure D.py := by rfl

@[simp, grind =]
theorem RegularNormalizedDensity.toRegularNormalizedMeasure_ξ
    {ι : Type*} [Fintype ι] [DecidableEq ι] (D : RegularNormalizedDensity ι) :
    D.toRegularNormalizedMeasure.ξ = normalizedScore D.py D.dpy := by rfl

/-- If `D.py` is even, its gradient `D.dpy` is odd. -/
theorem RegularNormalizedDensity.dpy_neg_of_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : RegularNormalizedDensity ι) (heven : ∀ y : ι → ℝ, D.py (-y) = D.py y) (y : ι → ℝ) :
    D.dpy (-y) = -D.dpy y := by
  ext j
  have h1 : HasDerivAt (fun t : ℝ ↦ D.py (Function.update (-y) j (-t)))
      (D.dpy (-y) j * -1) (y j) :=
    (D.hasDerivAt_coord (-y) j).comp (y j) (hasDerivAt_neg (y j))
  have hfn : (fun t : ℝ ↦ D.py (Function.update (-y) j (-t))) =
      fun t : ℝ ↦ D.py (Function.update y j t) := by
    ext t
    have hupd : Function.update (-y) j (-t) = -(Function.update y j t) := by
      ext k; by_cases hk : k = j <;> simp [hk]
    rw [hupd, heven]
  rw [hfn] at h1; have huniq := h1.unique (D.hasDerivAt_coord y j)
  simp only [Pi.neg_apply]; linarith

/-- If `D.py` is even, `normalizedScore D.py D.dpy` is odd. -/
theorem RegularNormalizedDensity.normalizedScore_neg_of_even
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : RegularNormalizedDensity ι) (heven : ∀ y : ι → ℝ, D.py (-y) = D.py y) (y : ι → ℝ) :
    normalizedScore D.py D.dpy (-y) = -normalizedScore D.py D.dpy y := by
  ext i; simp [normalizedScore_apply, heven y, D.dpy_neg_of_even heven y]

private lemma prod_coord_pair_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (y : ι → ℝ) :
    (∏ k : ι, if k = i then y k else if k = j then y k else 1) = y i * y j := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
      (if k = i then y k else if k = j then y k else 1) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
  simp [hrest, hij.symm]

private lemma integrable_coord_mul_pi_gaussianReal {ι : Type*} [Fintype ι] (i j : ι) :
    Integrable (fun y : ι → ℝ ↦ y i * y j) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  by_cases hij : i = j
  · subst hij
    exact integrable_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1) (i := i)
      (by simpa [sq] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)
  · have hprod : Integrable
        (fun y : ι → ℝ ↦ ∏ k : ι, if k = i then y k else if k = j then y k else 1)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
      refine Integrable.fintype_prod (𝕜 := ℝ)
        (f := fun (k : ι) (x : ℝ) ↦ if k = i then x else if k = j then x else 1)
        (μ := fun _ : ι ↦ gaussianReal 0 1) fun k ↦ ?_
      by_cases hki : k = i
      · simp only [hki, ↓reduceIte]
        exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
      · by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte, ite_self]
          exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
        · simp only [hki, hkj, ↓reduceIte]; exact integrable_const 1
    simpa only [prod_coord_pair_eq_mul hij] using hprod

private lemma integral_coord_mul_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ y : ι → ℝ, y i * y j ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      (1 : Matrix ι ι ℝ) i j := by
  by_cases hij : i = j
  · subst hij
    simpa [sq, Matrix.one_apply_eq] using (integral_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1)
      (i := i) (f := fun x : ℝ ↦ x ^ 2) (Measurable.aestronglyMeasurable (by fun_prop))).trans
      integral_sq_gaussianReal_zero_one
  · simp_rw [← prod_coord_pair_eq_mul hij,
      integral_fintype_prod_eq_prod
        (f := fun (k : ι) (x : ℝ) ↦ if k = i then x else if k = j then x else 1),
      Matrix.one_apply_ne hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [integral_id_gaussianReal])

private lemma tendsto_pow_mul_exp_neg_sq_half_nhds_zero (k : ℕ) (hk : k ≤ 1) (l : Filter ℝ)
    (hl : l = atTop ∨ l = atBot) :
    Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-(t ^ 2) / 2)) l (nhds 0) := by
  have habs : Tendsto (abs : ℝ → ℝ) l atTop := by
    rcases hl with rfl | rfl
    · exact tendsto_abs_atTop_atTop
    · exact tendsto_abs_atBot_atTop
  have hbound : ∀ᶠ t : ℝ in l, ‖t ^ k * Real.exp (-(t ^ 2) / 2)‖ ≤ 2 * |t|⁻¹ := by
    filter_upwards [habs.eventually_ge_atTop (1 : ℝ)] with t ht
    have htsq : 0 < t ^ 2 := by nlinarith [sq_abs t]
    have hexp : Real.exp (-(t ^ 2) / 2) ≤ (t ^ 2 / 2)⁻¹ := by
      rw [neg_div, Real.exp_neg]
      exact (inv_anti₀ (by positivity : 0 < t ^ 2 / 2 + 1)
        (Real.add_one_le_exp (t ^ 2 / 2))).trans (inv_anti₀ (half_pos htsq) (by linarith))
    have hpow : |t| ^ k ≤ |t| := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp [ht]
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc |t| ^ k * Real.exp (-(t ^ 2) / 2)
      _ ≤ |t| * (t ^ 2 / 2)⁻¹ := mul_le_mul hpow hexp (Real.exp_pos _).le (abs_nonneg t)
      _ = |t| * (|t| ^ 2 / 2)⁻¹ := by rw [sq_abs]
      _ = 2 * |t|⁻¹ := by field_simp
  exact squeeze_zero_norm' hbound (by simpa using habs.inv_tendsto_atTop.const_mul (2 : ℝ))

private lemma tendsto_stdGaussianNormalizedPDF_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (i j : ι) (l : Filter ℝ) (hl : l = atTop ∨ l = atBot) :
    Tendsto
      (fun t : ℝ ↦ Function.update y j t i * stdGaussianNormalizedPDF (Function.update y j t))
      l (nhds 0) := by
  have hsum : ∀ t : ℝ, Function.update y j t ⬝ᵥ Function.update y j t =
      (∑ k ∈ Finset.univ.erase j, y k * y k) + t ^ 2 := fun t ↦ by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
      Finset.sum_congr rfl (g := fun k ↦ y k * y k) fun k hk ↦ by simp [Finset.ne_of_mem_erase hk],
      add_comm, sq]
  let c : ℝ := (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) *
    Real.exp (-(∑ k ∈ Finset.univ.erase j, y k * y k) / 2)
  have hpdf : ∀ t : ℝ, stdGaussianNormalizedPDF (Function.update y j t) =
      c * Real.exp (-(t ^ 2) / 2) := fun t ↦ by
    rw [stdGaussianNormalizedPDF_apply, hsum t]; dsimp [c]
    rw [neg_add, add_div, Real.exp_add]; ring
  by_cases hij : i = j
  · subst hij
    have hfun : (fun t : ℝ ↦
        Function.update y i t i * stdGaussianNormalizedPDF (Function.update y i t)) =
        fun t : ℝ ↦ c * (t ^ 1 * Real.exp (-(t ^ 2) / 2)) := by
      ext t; rw [Function.update_self, hpdf t]; ring
    rw [hfun]; simpa using (tendsto_pow_mul_exp_neg_sq_half_nhds_zero 1 le_rfl l hl).const_mul c
  · have hfun : (fun t : ℝ ↦
        Function.update y j t i * stdGaussianNormalizedPDF (Function.update y j t)) =
        fun t : ℝ ↦ (y i * c) * (t ^ 0 * Real.exp (-(t ^ 2) / 2)) := by
      ext t; rw [Function.update_of_ne hij, hpdf t]; ring
    rw [hfun]
    simpa using (tendsto_pow_mul_exp_neg_sq_half_nhds_zero 0 (by decide) l hl).const_mul (y i * c)

variable (ι) in
/-- Canonical instantiation of `RegularNormalizedDensity` on `stdGaussianNormalizedPDF`. -/
noncomputable def stdGaussianNormalizedDensity [Fintype ι] [DecidableEq ι] :
    RegularNormalizedDensity ι where
  py := stdGaussianNormalizedPDF
  dpy y := -(stdGaussianNormalizedPDF y • y)
  py_pos := stdGaussianNormalizedPDF_pos
  continuous_py := continuous_stdGaussianNormalizedPDF
  hasDerivAt_coord y j := by
    simpa [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using
      hasDerivAt_stdGaussianNormalizedPDF_coord y j
  integrable_py := by
    have h1 : Integrable (fun _ : ι → ℝ ↦ (1 : ℝ))
        (densityMeasure (stdGaussianNormalizedPDF (ι := ι))) := by
      rw [densityMeasure_stdGaussianNormalizedPDF_eq_pi]; exact integrable_const 1
    rw [integrable_densityMeasure_iff measurable_stdGaussianNormalizedPDF
      (fun y ↦ (stdGaussianNormalizedPDF_pos y).le)] at h1
    simpa only [smul_eq_mul, mul_one] using h1
  integral_py_eq_one := by
    have h1 : ∫ _ : ι → ℝ, (1 : ℝ) ∂(densityMeasure (stdGaussianNormalizedPDF (ι := ι))) = 1 := by
      rw [densityMeasure_stdGaussianNormalizedPDF_eq_pi, integral_const, probReal_univ, one_smul]
    rw [integral_densityMeasure_real measurable_stdGaussianNormalizedPDF
      (fun y ↦ (stdGaussianNormalizedPDF_pos y).le)] at h1
    simpa only [one_mul] using h1
  integrable_coord_mul i j := by
    rw [densityMeasure_stdGaussianNormalizedPDF_eq_pi]
    exact integrable_coord_mul_pi_gaussianReal i j
  integrable_coord_mul_deriv i j := by
    have hneg : Integrable (fun y : ι → ℝ ↦ -(y i * y j))
        (densityMeasure (stdGaussianNormalizedPDF (ι := ι))) := by
      rw [densityMeasure_stdGaussianNormalizedPDF_eq_pi]
      exact (integrable_coord_mul_pi_gaussianReal i j).neg
    rw [integrable_densityMeasure_iff measurable_stdGaussianNormalizedPDF
      (fun y ↦ (stdGaussianNormalizedPDF_pos y).le)] at hneg
    have hrew : (fun y : ι → ℝ ↦ stdGaussianNormalizedPDF y • -(y i * y j)) =
        fun y : ι → ℝ ↦ y i * (-(stdGaussianNormalizedPDF y • y)) j := by
      ext y; simp [smul_eq_mul]; ring
    rwa [← hrew]
  integrable_score_mul i j := by
    simp_rw [normalizedScore_stdGaussianNormalizedPDF, Pi.neg_apply, neg_mul_neg,
      densityMeasure_stdGaussianNormalizedPDF_eq_pi]
    exact integrable_coord_mul_pi_gaussianReal i j
  cov_eq_one i j := by
    rw [densityMeasure_stdGaussianNormalizedPDF_eq_pi]; exact integral_coord_mul_pi_gaussianReal i j
  tendsto_slice_atBot y i j := tendsto_stdGaussianNormalizedPDF_slice y i j atBot (Or.inr rfl)
  tendsto_slice_atTop y i j := tendsto_stdGaussianNormalizedPDF_slice y i j atTop (Or.inl rfl)

@[simp, grind =]
theorem stdGaussianNormalizedDensity_py (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (stdGaussianNormalizedDensity ι).py = stdGaussianNormalizedPDF := by rfl

@[simp, grind =]
theorem stdGaussianNormalizedDensity_dpy (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (stdGaussianNormalizedDensity ι).dpy = fun y ↦ -(stdGaussianNormalizedPDF y • y) := by rfl

variable (ι) in
/-- Canonical instantiation of `RegularNormalizedMeasure` on $\mathcal{N}(\mathbf{0}, \mathbf{I}_n)$
with score vector $\boldsymbol{\xi}(\mathbf{y}) = -\mathbf{y}$. -/
noncomputable def stdGaussianNormalizedMeasure [Fintype ι] [DecidableEq ι] :
    RegularNormalizedMeasure ι where
  μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  ξ y := -y
  integrable_coord_mul := integrable_coord_mul_pi_gaussianReal
  integrable_coord_mul_score i j := by
    simpa [mul_neg] using (integrable_coord_mul_pi_gaussianReal i j).neg
  integrable_score_mul i j := by simpa using integrable_coord_mul_pi_gaussianReal i j
  cov_eq_one := integral_coord_mul_pi_gaussianReal
  coord_score_eq_neg_one i j := by
    simp_rw [Pi.neg_apply, mul_neg, integral_neg, integral_coord_mul_pi_gaussianReal]

/-- Coercion `(stdGaussianNormalizedDensity ι).toRegularNormalizedMeasure` equals
`stdGaussianNormalizedMeasure ι`. -/
@[simp, grind =]
theorem stdGaussianNormalizedDensity_toRegularNormalizedMeasure
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (stdGaussianNormalizedDensity ι).toRegularNormalizedMeasure = stdGaussianNormalizedMeasure ι :=
  RegularNormalizedMeasure.ext densityMeasure_stdGaussianNormalizedPDF_eq_pi
    (funext normalizedScore_stdGaussianNormalizedPDF)

/-- Fréchet derivative of `stdGaussianNormalizedPDF` at `y`:
$\nabla p_y(\mathbf{y}) = -p_y(\mathbf{y})\mathbf{y}$. -/
theorem hasFDerivAt_stdGaussianNormalizedPDF {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    HasFDerivAt stdGaussianNormalizedPDF
      (dotProductCLM (-(stdGaussianNormalizedPDF y • y))) y := by
  let pr := fun i : ι ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have hdot : HasFDerivAt (fun z : ι → ℝ ↦ z ⬝ᵥ z)
      (∑ i : ι, (y i • pr i + y i • pr i)) y := by
    have hfun : (fun z : ι → ℝ ↦ z ⬝ᵥ z) = fun z ↦ ∑ i : ι, pr i z * pr i z := by
      ext z; simp [dotProduct, pr]
    rw [hfun]
    exact HasFDerivAt.fun_sum fun i _ ↦ (pr i).hasFDerivAt.mul (pr i).hasFDerivAt
  have hquad : HasFDerivAt (fun z : ι → ℝ ↦ -(z ⬝ᵥ z) / 2)
      ((-(2⁻¹ : ℝ)) • ∑ i : ι, (y i • pr i + y i • pr i)) y := by
    have hfun : (fun z : ι → ℝ ↦ -(z ⬝ᵥ z) / 2) = fun z ↦ -(2⁻¹ : ℝ) * (z ⬝ᵥ z) := by
      ext z; ring
    rw [hfun]
    exact hdot.const_mul (-(2⁻¹ : ℝ))
  have hpdf : (stdGaussianNormalizedPDF : (ι → ℝ) → ℝ) =
      fun z ↦ (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2)) * Real.exp (-(z ⬝ᵥ z) / 2) := by
    ext z; exact stdGaussianNormalizedPDF_apply z
  rw [hpdf]
  refine (hquad.exp.const_mul _).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_smul, FunLike.coe_sum, add_apply, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, pr, dotProductCLM_apply, dotProduct, smul_eq_mul,
    Pi.neg_apply]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end RegularNormalized

/-! ### 3. Location FIM block (Eq. (7)) and Cauchy-Schwarz Loewner bound (Eq. (8)) -/

section LocationFIMAndCauchySchwarz

private lemma dotProduct_mul_dotProduct_eq_sum {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (f g : (ι → ℝ) → (ι → ℝ)) :
    (fun y : ι → ℝ ↦ (v ⬝ᵥ f y) * (v ⬝ᵥ g y)) =
      fun y ↦ ∑ i : ι, ∑ j : ι, (v i * v j) * (f y i * g y j) := by
  ext y; simp only [dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_dotProduct_mul_dotProduct {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)} (v : ι → ℝ)
    {f g : (ι → ℝ) → (ι → ℝ)} (hfg : ∀ i j : ι, Integrable (fun y ↦ f y i * g y j) μ) :
    Integrable (fun y : ι → ℝ ↦ (v ⬝ᵥ f y) * (v ⬝ᵥ g y)) μ := by
  rw [dotProduct_mul_dotProduct_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hfg i j).const_mul _

private lemma integral_dotProduct_mul_dotProduct {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)} (v : ι → ℝ)
    {f g : (ι → ℝ) → (ι → ℝ)} (hfg : ∀ i j : ι, Integrable (fun y ↦ f y i * g y j) μ) :
    ∫ y, (v ⬝ᵥ f y) * (v ⬝ᵥ g y) ∂μ =
      ∑ i : ι, ∑ j : ι, (v i * v j) * ∫ y, f y i * g y j ∂μ := by
  rw [dotProduct_mul_dotProduct_eq_sum, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hfg i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hfg _ j).const_mul _, integral_const_mul]

variable {ι q₁ : Type*} [Fintype ι] [DecidableEq ι]

/-- The $(1,1)$ mean block of the Fisher information matrix
$[I(\boldsymbol{\theta})]_{(1,1)} = (\partial\mathbf{m}/\partial\boldsymbol{\theta}_1)^T
\mathbf{\Sigma}^{-1/2} J \mathbf{\Sigma}^{-1/2} (\partial\mathbf{m}/\partial\boldsymbol{\theta}_1)$
(`\label{eq:FIM theta1}`, Eq. (7), line 292). -/
noncomputable def locationFIM11
    (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (J : Matrix ι ι ℝ) : Matrix q₁ q₁ ℝ :=
  dmᵀ * Matrix.posDefInvSqrt S * J * Matrix.posDefInvSqrt S * dm

/-- When $J = \mathbf{I}_n$, `locationFIM11 dm S 1 = gaussianFIM11 dm S` (lines 352–357). -/
@[simp, grind =]
theorem locationFIM11_one_eq_gaussianFIM11 (dm : Matrix ι q₁ ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : locationFIM11 dm S 1 = gaussianFIM11 dm S := by
  rw [locationFIM11, gaussianFIM11_def, Matrix.mul_one,
    Matrix.mul_assoc dmᵀ (Matrix.posDefInvSqrt S) (Matrix.posDefInvSqrt S),
    hS.posDefInvSqrt_mul_self]

/-- The normalized Fisher information matrix
$J(p_y) = \mathrm{E}[\boldsymbol{\xi}(\mathbf{y})\boldsymbol{\xi}^T(\mathbf{y})]$
(lines 297, 330, 350). -/
noncomputable def normalizedFIM (M : RegularNormalizedMeasure ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ y, M.ξ y i * M.ξ y j ∂M.μ

theorem normalizedFIM_apply (M : RegularNormalizedMeasure ι) (i j : ι) :
    normalizedFIM M i j = ∫ y, M.ξ y i * M.ξ y j ∂M.μ := by rfl

/-- `normalizedFIM M` is symmetric. -/
theorem isSymm_normalizedFIM (M : RegularNormalizedMeasure ι) : (normalizedFIM M).IsSymm := by
  ext i j; simp [normalizedFIM, mul_comm]

/-- Wiring Equation (2) (`scoreTheta1`) to Equation (7) (`locationFIM11`) (lines 290–300). -/
theorem scoreTheta1_fim_eq_locationFIM11
    (M : RegularNormalizedMeasure ι) (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) :
    Matrix.of (fun k l ↦ ∫ y, scoreTheta1 dm S M.ξ y k * scoreTheta1 dm S M.ξ y l ∂M.μ) =
      locationFIM11 dm S (normalizedFIM M) := by
  let B : Matrix q₁ ι ℝ := dmᵀ * Matrix.posDefInvSqrt S
  have hsym_inv : (Matrix.posDefInvSqrt S)ᵀ = Matrix.posDefInvSqrt S := by
    rw [Matrix.posDefInvSqrt_def, Matrix.transpose_nonsing_inv, (Matrix.isSymm_covSqrt S).eq]
  have hcoord : ∀ (y : ι → ℝ) (m : q₁), scoreTheta1 dm S M.ξ y m = -(∑ i : ι, B m i * M.ξ y i) :=
    fun y m ↦ by simp [scoreTheta1_def, B, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  ext k l
  have hpoint : (fun y : ι → ℝ ↦ scoreTheta1 dm S M.ξ y k * scoreTheta1 dm S M.ξ y l) =
      fun y ↦ ∑ j : ι, ∑ i : ι, (B k i * B l j) * (M.ξ y i * M.ξ y j) := by
    ext y; rw [hcoord y k, hcoord y l, neg_mul_neg, Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Matrix.of_apply, hpoint, integral_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun i _ ↦ (M.integrable_score_mul i j).const_mul _]
  simp_rw [integral_finsetSum _ fun i _ ↦ (M.integrable_score_mul i _).const_mul _,
    integral_const_mul, ← normalizedFIM_apply]
  have hmat : locationFIM11 dm S (normalizedFIM M) = B * normalizedFIM M * Bᵀ := by
    simp only [locationFIM11, B, Matrix.transpose_mul, Matrix.transpose_transpose, hsym_inv,
      Matrix.mul_assoc]
  rw [hmat, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.transpose_apply]; ring

/-- $\mathrm{E}[(\mathbf{v}^T \mathbf{y})^2] = \mathbf{v}^T \mathbf{I}_n \mathbf{v}$
(lines 324–326). -/
theorem integral_dotProduct_coord_sq (M : RegularNormalizedMeasure ι) (v : ι → ℝ) :
    ∫ y, (v ⬝ᵥ y) ^ 2 ∂M.μ = v ⬝ᵥ v := by
  simp_rw [sq, integral_dotProduct_mul_dotProduct v M.integrable_coord_mul,
    M.cov_eq_one, Matrix.one_apply]
  simp [dotProduct]

/-- $\mathrm{E}[(\mathbf{v}^T \mathbf{y})(\mathbf{v}^T \boldsymbol{\xi}(\mathbf{y}))] =
-\mathbf{v}^T \mathbf{I}_n \mathbf{v}$ (lines 305, 341–345). -/
theorem integral_dotProduct_coord_mul_score (M : RegularNormalizedMeasure ι) (v : ι → ℝ) :
    ∫ y, (v ⬝ᵥ y) * (v ⬝ᵥ M.ξ y) ∂M.μ = -(v ⬝ᵥ v) := by
  rw [integral_dotProduct_mul_dotProduct v M.integrable_coord_mul_score]
  simp_rw [M.coord_score_eq_neg_one, Matrix.one_apply, mul_neg, Finset.sum_neg_distrib]
  simp [dotProduct]

/-- $\mathrm{E}[(\mathbf{v}^T \boldsymbol{\xi}(\mathbf{y}))^2] =
\mathbf{v}^T J(p_y) \mathbf{v}$ (lines 328–330). -/
theorem integral_dotProduct_score_sq (M : RegularNormalizedMeasure ι) (v : ι → ℝ) :
    ∫ y, (v ⬝ᵥ M.ξ y) ^ 2 ∂M.μ = v ⬝ᵥ (normalizedFIM M *ᵥ v) := by
  simp_rw [sq, integral_dotProduct_mul_dotProduct v M.integrable_score_mul, ← normalizedFIM_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Projection-defect quadratic-form identity**:
$\mathbf{v}^T J(p_y) \mathbf{v} - \mathbf{v}^T \mathbf{v} =
\mathrm{E}[(\mathbf{v}^T (\boldsymbol{\xi}(\mathbf{y}) + \mathbf{y}))^2]$. -/
theorem dotProduct_normalizedFIM_mulVec_sub_self (M : RegularNormalizedMeasure ι) (v : ι → ℝ) :
    v ⬝ᵥ (normalizedFIM M *ᵥ v) - v ⬝ᵥ v =
      ∫ y, (∑ i : ι, v i * (M.ξ y i + y i)) ^ 2 ∂M.μ := by
  have h1 : Integrable (fun y : ι → ℝ ↦ (v ⬝ᵥ M.ξ y) ^ 2) M.μ := by
    simpa only [sq] using integrable_dotProduct_mul_dotProduct v M.integrable_score_mul
  have h2 : Integrable (fun y : ι → ℝ ↦ 2 * ((v ⬝ᵥ y) * (v ⬝ᵥ M.ξ y))) M.μ :=
    (integrable_dotProduct_mul_dotProduct v M.integrable_coord_mul_score).const_mul 2
  have h3 : Integrable (fun y : ι → ℝ ↦ (v ⬝ᵥ y) ^ 2) M.μ := by
    simpa only [sq] using integrable_dotProduct_mul_dotProduct v M.integrable_coord_mul
  have h12 : Integrable
      (fun y : ι → ℝ ↦ (v ⬝ᵥ M.ξ y) ^ 2 + 2 * ((v ⬝ᵥ y) * (v ⬝ᵥ M.ξ y))) M.μ := h1.add h2
  have hrew : (fun y : ι → ℝ ↦ (∑ i : ι, v i * (M.ξ y i + y i)) ^ 2) =
      fun y ↦ ((v ⬝ᵥ M.ξ y) ^ 2 + 2 * ((v ⬝ᵥ y) * (v ⬝ᵥ M.ξ y))) + (v ⬝ᵥ y) ^ 2 := by
    ext y
    have hsum : (∑ i : ι, v i * (M.ξ y i + y i)) = (v ⬝ᵥ M.ξ y) + (v ⬝ᵥ y) := by
      simp only [dotProduct, ← Finset.sum_add_distrib, mul_add]
    rw [hsum]; ring
  rw [hrew, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_dotProduct_score_sq, integral_dotProduct_coord_mul_score, integral_dotProduct_coord_sq]
  ring

/-- Quadratic-form domination $\mathbf{v}^T \mathbf{v} \le \mathbf{v}^T J(p_y) \mathbf{v}$. -/
theorem dotProduct_le_dotProduct_normalizedFIM_mulVec
    (M : RegularNormalizedMeasure ι) (v : ι → ℝ) : v ⬝ᵥ v ≤ v ⬝ᵥ (normalizedFIM M *ᵥ v) := by
  rw [← sub_nonneg, dotProduct_normalizedFIM_mulVec_sub_self]
  exact integral_nonneg fun y ↦ sq_nonneg _

/-- **Cauchy-Schwarz inequality in Result 1**
(`\label{eq:Cauchy-Schwarz inequality}`, Eq. (8), lines 305–322, 345–348). -/
theorem sq_dotProduct_le_mul_normalizedFIM (M : RegularNormalizedMeasure ι) (v : ι → ℝ) :
    (∫ y, (v ⬝ᵥ y) * (v ⬝ᵥ M.ξ y) ∂M.μ) ^ 2 = (v ⬝ᵥ v) ^ 2 ∧
      (v ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ v) * (v ⬝ᵥ (normalizedFIM M *ᵥ v)) := by
  refine ⟨by rw [integral_dotProduct_coord_mul_score, neg_sq], ?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left (dotProduct_le_dotProduct_normalizedFIM_mulVec M v)
    (dotProduct_self_star_nonneg v)

/-- **Normalized Fisher information Loewner bound** (line 350):
`normalizedFIM M - 1` is positive semidefinite. -/
theorem posSemidef_normalizedFIM_sub_one (M : RegularNormalizedMeasure ι) :
    (normalizedFIM M - 1).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isSymm_normalizedFIM M).sub Matrix.isSymm_one, fun v ↦ ?_⟩
  simpa [Matrix.sub_mulVec, dotProduct_sub] using
    sub_nonneg.mpr (dotProduct_le_dotProduct_normalizedFIM_mulVec M v)

/-- In `MatrixOrder`, `(1 : Matrix ι ι ℝ) ≤ normalizedFIM M` (line 350). -/
theorem one_le_normalizedFIM (M : RegularNormalizedMeasure ι) :
    (1 : Matrix ι ι ℝ) ≤ normalizedFIM M :=
  (Matrix.le_iff).mpr (posSemidef_normalizedFIM_sub_one M)

/-- **Gaussian attainment** (lines 359–363): if $\boldsymbol{\xi}(\mathbf{y}) = -\mathbf{y}$, then
`normalizedFIM M = 1`. -/
theorem normalizedFIM_eq_one_of_score_eq_neg_id
    (M : RegularNormalizedMeasure ι) (hξ : ∀ y, M.ξ y = -y) : normalizedFIM M = 1 := by
  ext i j; simp [normalizedFIM, hξ, M.cov_eq_one i j]

/-- `stdGaussianNormalizedMeasure ι` attains
`normalizedFIM (stdGaussianNormalizedMeasure ι) = 1`. -/
@[simp, grind =]
theorem normalizedFIM_stdGaussianNormalizedMeasure :
    normalizedFIM (stdGaussianNormalizedMeasure ι) = 1 :=
  normalizedFIM_eq_one_of_score_eq_neg_id (stdGaussianNormalizedMeasure ι) fun _ ↦ rfl

end LocationFIMAndCauchySchwarz

/-! ### 4. Complete `iff` Gaussian equality characterization -/

section GaussianEqualityCharacterization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Measure-level `iff` Gaussian equality characterization** (lines 359–363):
$\mathrm{E}[\boldsymbol{\xi}(\mathbf{y})\boldsymbol{\xi}^T(\mathbf{y})] = \mathbf{I}_n$
if and only if $\boldsymbol{\xi}(\mathbf{y}) = -\mathbf{y}$ almost everywhere under `M.μ`. -/
theorem normalizedFIM_eq_one_iff_score_ae_eq_neg_id (M : RegularNormalizedMeasure ι) :
    normalizedFIM M = 1 ↔ ∀ i : ι, (fun y : ι → ℝ ↦ M.ξ y i) =ᵐ[M.μ] (fun y : ι → ℝ ↦ -y i) := by
  constructor
  · intro hJ i
    let v : ι → ℝ := Pi.single i (1 : ℝ)
    have hquad := dotProduct_normalizedFIM_mulVec_sub_self M v
    rw [hJ, Matrix.one_mulVec, sub_self] at hquad
    have hsum : (fun y : ι → ℝ ↦ (∑ k : ι, v k * (M.ξ y k + y k)) ^ 2) =
        fun y : ι → ℝ ↦ (M.ξ y i + y i) ^ 2 := by
      ext y; congr 1
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro k _ hk; simp [v, hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hquad
    have hint : Integrable (fun y : ι → ℝ ↦ (M.ξ y i + y i) ^ 2) M.μ := by
      have hsq : (fun y : ι → ℝ ↦ (M.ξ y i + y i) ^ 2) =
          fun y ↦ M.ξ y i * M.ξ y i + 2 * (y i * M.ξ y i) + y i * y i := by ext y; ring
      rw [hsq]
      exact ((M.integrable_score_mul i i).add
        ((M.integrable_coord_mul_score i i).const_mul 2)).add (M.integrable_coord_mul i i)
    have hae_zero : (fun y : ι → ℝ ↦ (M.ξ y i + y i) ^ 2) =ᵐ[M.μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg _) hint).mp hquad.symm
    filter_upwards [hae_zero] with y hy
    exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hy)
  · intro hae
    ext i j
    have hmul : (fun y : ι → ℝ ↦ M.ξ y i * M.ξ y j) =ᵐ[M.μ] fun y ↦ (-y i) * (-y j) :=
      (hae i).mul (hae j)
    rw [normalizedFIM_apply, integral_congr_ae hmul]
    simpa [neg_mul_neg] using M.cov_eq_one i j

omit [DecidableEq ι] in
private lemma ae_volume_of_ae_densityMeasure_of_pos
    {py : (ι → ℝ) → ℝ} (hpy_pos : ∀ y : ι → ℝ, 0 < py y) (hpy_meas : Measurable py)
    {P : (ι → ℝ) → Prop} (hP : ∀ᵐ y ∂(densityMeasure py), P y) : ∀ᵐ y ∂volume, P y := by
  rw [ae_iff] at hP ⊢
  obtain ⟨S, hsub, hS_meas, hS_zero⟩ := exists_measurable_superset_of_null hP
  rw [densityMeasure_def, withDensity_apply _ hS_meas,
    lintegral_eq_zero_iff' hpy_meas.ennreal_ofReal.aemeasurable] at hS_zero
  have hfalse : ∀ᵐ y ∂(volume.restrict S), False := by
    filter_upwards [hS_zero] with y hy; exact (ENNReal.ofReal_pos.mpr (hpy_pos y)).ne' hy
  rw [ae_iff] at hfalse
  have hS_vol : volume S = 0 := by simpa [Measure.restrict_apply_univ] using hfalse
  exact measure_mono_null hsub hS_vol

private lemma hasDerivAt_py_mul_exp_normSq {py : (ι → ℝ) → ℝ} {dpy : (ι → ℝ) → (ι → ℝ)}
    (hpy : ∀ y j, HasDerivAt (fun t : ℝ ↦ py (Function.update y j t)) (dpy y j) (y j))
    (y : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ py (Function.update y i s) *
        Real.exp ((Function.update y i s ⬝ᵥ Function.update y i s) / 2))
      ((dpy (Function.update y i t) i + t * py (Function.update y i t)) *
        Real.exp ((Function.update y i t ⬝ᵥ Function.update y i t) / 2)) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ py (Function.update y i s))
      (dpy (Function.update y i t) i) t := by
    simpa only [Function.update_idem, Function.update_self] using hpy (Function.update y i t) i
  have hsum : ∀ s : ℝ, Function.update y i s ⬝ᵥ Function.update y i s =
      (∑ k ∈ Finset.univ.erase i, y k * y k) + s ^ 2 := fun s ↦ by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.sum_congr rfl (g := fun k ↦ y k * y k) fun k hk ↦ by simp [Finset.ne_of_mem_erase hk],
      add_comm, sq]
  have hd2 : HasDerivAt
      (fun s : ℝ ↦ Real.exp ((Function.update y i s ⬝ᵥ Function.update y i s) / 2))
      (t * Real.exp ((Function.update y i t ⬝ᵥ Function.update y i t) / 2)) t := by
    have hfun : (fun s : ℝ ↦ Real.exp ((Function.update y i s ⬝ᵥ Function.update y i s) / 2)) =
        fun s : ℝ ↦ Real.exp (((∑ k ∈ Finset.univ.erase i, y k * y k) + s ^ 2) / 2) := by
      ext s; rw [hsum s]
    rw [hfun]
    have hq : HasDerivAt (fun s : ℝ ↦ ((∑ k ∈ Finset.univ.erase i, y k * y k) +
      s ^ 2) / 2) t t := by
      convert ((hasDerivAt_pow 2 t).const_add (∑ k ∈ Finset.univ.erase i, y k * y k)).div_const 2
        using 1; ring
    convert hq.exp using 1; rw [hsum t]; ring
  convert hd1.mul hd2 using 1; ring

private lemma dense_of_ae_volume {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [μ.IsOpenPosMeasure] {S : Set α} (hS : ∀ᵐ z ∂μ, z ∈ S) : Dense S := by
  rw [dense_iff_inter_open]
  intro U hU hUne; by_contra hinter
  rw [Set.not_nonempty_iff_eq_empty] at hinter
  have hle : μ U ≤ μ Sᶜ := measure_mono fun z hz hzs ↦ Set.notMem_empty z (hinter ▸ ⟨hz, hzs⟩)
  rw [ae_iff] at hS; change μ Sᶜ = 0 at hS; rw [hS, nonpos_iff_eq_zero] at hle
  exact (hU.measure_pos μ hUne).ne' hle

private lemma py_mul_exp_invariant_update {py : (ι → ℝ) → ℝ} {dpy : (ι → ℝ) → (ι → ℝ)}
    (hpy_cont : Continuous py)
    (hpy : ∀ y j, HasDerivAt (fun t : ℝ ↦ py (Function.update y j t)) (dpy y j) (y j))
    (hgrad : ∀ i : ι, ∀ᵐ y : ι → ℝ ∂volume, dpy y i = -y i * py y)
    (y : ι → ℝ) (i : ι) :
    py y * Real.exp ((y ⬝ᵥ y) / 2) =
      py (Function.update y i 0) *
        Real.exp ((Function.update y i 0 ⬝ᵥ Function.update y i 0) / 2) := by
  let h : (ι → ℝ) → ℝ := fun x ↦ py x * Real.exp ((x ⬝ᵥ x) / 2)
  have hh_cont : Continuous h := by
    have hdot : Continuous (fun x : ι → ℝ ↦ x ⬝ᵥ x) := by
      simp_rw [dotProduct]; fun_prop
    exact hpy_cont.mul (Real.continuous_exp.comp (hdot.div_const 2))
  have hmp : MeasurePreserving
      (fun p : ({k : ι // ¬(k = i)} → ℝ) × ℝ ↦ (coordSplitEquiv i).symm p.swap)
      (volume.prod volume) volume := by
    have hsymm : MeasurePreserving (coordSplitEquiv i).symm (volume.prod volume) volume := by
      convert (volume_preserving_coordSplitEquiv i).symm
    exact hsymm.comp Measure.measurePreserving_swap
  have hae_prod : ∀ᵐ p : ({k : ι // ¬(k = i)} → ℝ) × ℝ ∂(volume.prod volume),
      dpy ((coordSplitEquiv i).symm p.swap) i =
        -((coordSplitEquiv i).symm p.swap i) * py ((coordSplitEquiv i).symm p.swap) :=
    hmp.quasiMeasurePreserving.ae (hgrad i)
  have hae_z : ∀ᵐ z : {k : ι // ¬(k = i)} → ℝ ∂volume,
      ∀ t : ℝ, h ((coordSplitEquiv i).symm (t, z)) = h ((coordSplitEquiv i).symm (0, z)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with z hz t
    let y₀ : ι → ℝ := (coordSplitEquiv i).symm (0, z)
    have hslice : ∀ s : ℝ, (coordSplitEquiv i).symm (s, z) = Function.update y₀ i s :=
      fun s ↦ (update_coordSplitEquiv_symm i 0 s z).symm
    let φ : ℝ → ℝ := fun s ↦ h (Function.update y₀ i s)
    let φ' : ℝ → ℝ := fun s ↦
      (dpy (Function.update y₀ i s) i + s * py (Function.update y₀ i s)) *
        Real.exp ((Function.update y₀ i s ⬝ᵥ Function.update y₀ i s) / 2)
    have hφ'_zero : φ' =ᵐ[volume] 0 := by
      filter_upwards [hz] with s hs
      have hc : (coordSplitEquiv i).symm (s, z) i = s := by simp [coordSplitEquiv_symm_apply]
      have hs0 : dpy ((coordSplitEquiv i).symm (s, z)) i =
          -s * py ((coordSplitEquiv i).symm (s, z)) := by simpa [hc] using hs
      have hs' : dpy (Function.update y₀ i s) i = -s * py (Function.update y₀ i s) := by
        simpa only [← hslice s] using hs0
      simp [φ', hs']
    have hint : IntervalIntegrable φ' volume 0 t :=
      intervalIntegrable_const.congr_ae (ae_restrict_of_ae hφ'_zero.symm)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_py_mul_exp_normSq hpy y₀ i s) hint
    have hint_zero : ∫ s in (0 : ℝ)..t, φ' s = 0 := by
      rw [intervalIntegral.integral_congr_ae (hφ'_zero.mono fun s hs _ ↦ hs)]; simp
    rw [hint_zero, eq_comm, sub_eq_zero] at hftc
    simpa [φ, hslice] using hftc
  have hdense : Dense {z : {k : ι // ¬(k = i)} → ℝ |
      ∀ t : ℝ, h ((coordSplitEquiv i).symm (t, z)) = h ((coordSplitEquiv i).symm (0, z))} :=
    dense_of_ae_volume volume hae_z
  have hcont_slice : ∀ t : ℝ, Continuous (fun z : {k : ι // ¬(k = i)} → ℝ ↦
      (coordSplitEquiv i).symm (t, z)) := fun t ↦ by
    rw [continuous_pi_iff]; intro k; simp_rw [coordSplitEquiv_symm_apply]
    by_cases hk : k = i
    · simp only [hk, ↓reduceDIte]; exact continuous_const
    · simp only [hk, ↓reduceDIte]; exact continuous_apply (⟨k, hk⟩ : {k : ι // ¬(k = i)})
  let z₀ : {k : ι // ¬(k = i)} → ℝ := fun k ↦ y k.1
  have hy_eq : (coordSplitEquiv i).symm (y i, z₀) = y := by
    ext k; by_cases hk : k = i <;> simp [coordSplitEquiv_symm_apply, hk, z₀]
  have hy0_eq : (coordSplitEquiv i).symm (0, z₀) = Function.update y i 0 := by
    ext k; by_cases hk : k = i <;> simp [coordSplitEquiv_symm_apply, hk, z₀]
  calc h y = h ((coordSplitEquiv i).symm (y i, z₀)) := by rw [hy_eq]
    _ = h ((coordSplitEquiv i).symm (0, z₀)) :=
        congrFun (Continuous.ext_on hdense (hh_cont.comp (hcont_slice (y i)))
          (hh_cont.comp (hcont_slice 0)) (fun z hz ↦ hz (y i))) z₀
    _ = h (Function.update y i 0) := by rw [hy0_eq]

/-- **Density-level `iff` Gaussian equality characterization** (lines 359–363): for any
`D : RegularNormalizedDensity ι`, `normalizedFIM D.toRegularNormalizedMeasure = 1` iff
`∀ y, D.py y = stdGaussianNormalizedPDF y`. -/
theorem normalizedFIM_density_eq_one_iff (D : RegularNormalizedDensity ι) :
    normalizedFIM D.toRegularNormalizedMeasure = 1 ↔
      ∀ y : ι → ℝ, D.py y = stdGaussianNormalizedPDF y := by
  constructor
  · intro hJ
    have hae_score := (normalizedFIM_eq_one_iff_score_ae_eq_neg_id
      D.toRegularNormalizedMeasure).mp hJ
    have hgrad : ∀ i : ι, ∀ᵐ y : ι → ℝ ∂volume, D.dpy y i = -y i * D.py y := by
      intro i
      filter_upwards [ae_volume_of_ae_densityMeasure_of_pos
        D.py_pos D.continuous_py.measurable (hae_score i)] with y hy
      simp only [RegularNormalizedDensity.toRegularNormalizedMeasure_ξ,
        normalizedScore_apply] at hy
      have hne : D.py y ≠ 0 := (D.py_pos y).ne'
      calc D.dpy y i = D.py y * ((D.py y)⁻¹ * D.dpy y i) := by field_simp
        _ = D.py y * (-y i) := by rw [hy]
        _ = -y i * D.py y := by ring
    let h : (ι → ℝ) → ℝ := fun y ↦ D.py y * Real.exp ((y ⬝ᵥ y) / 2)
    have hfinset : ∀ (s : Finset ι) (y : ι → ℝ), h y = h (fun k ↦ if k ∈ s then 0 else y k) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro y; simp
      | @insert i s hi ih =>
        intro y; let ys : ι → ℝ := fun k ↦ if k ∈ s then 0 else y k
        have hupd : Function.update ys i 0 = fun k ↦ if k ∈ insert i s then 0 else y k := by
          ext k; by_cases hki : k = i <;> simp [ys, hki]
        rw [ih y, ← hupd]
        exact py_mul_exp_invariant_update D.continuous_py D.hasDerivAt_coord hgrad ys i
    have hconst : ∀ y : ι → ℝ, D.py y = D.py 0 * Real.exp (-(y ⬝ᵥ y) / 2) := by
      intro y
      have h0 := hfinset Finset.univ y
      have hzero : (fun k : ι ↦ if k ∈ (Finset.univ : Finset ι) then (0 : ℝ) else y k) = 0 :=
        funext fun k ↦ ite_eq_left_iff.mpr fun hk ↦ absurd (Finset.mem_univ k) hk
      rw [hzero] at h0
      have h0' : D.py y * Real.exp ((y ⬝ᵥ y) / 2) = D.py 0 := by
        dsimp only [h] at h0; simpa using h0
      calc D.py y = (D.py y * Real.exp ((y ⬝ᵥ y) / 2)) * Real.exp (-(y ⬝ᵥ y) / 2) := by
            rw [mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]
        _ = D.py 0 * Real.exp (-(y ⬝ᵥ y) / 2) := by rw [h0']
    let c₀ : ℝ := (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) / 2))
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
    have hratio : ∀ y : ι → ℝ, D.py y = (D.py 0 / c₀) * stdGaussianNormalizedPDF y := fun y ↦ by
      rw [hconst y, stdGaussianNormalizedPDF_apply]
      change D.py 0 * Real.exp (-(y ⬝ᵥ y) / 2) =
        (D.py 0 / c₀) * (c₀ * Real.exp (-(y ⬝ᵥ y) / 2))
      have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'; field_simp
    have hgauss_int : ∫ y : ι → ℝ, stdGaussianNormalizedPDF y = 1 :=
      (stdGaussianNormalizedDensity ι).integral_py_eq_one
    have hint_eq : (1 : ℝ) = D.py 0 / c₀ := by
      calc (1 : ℝ) = ∫ y : ι → ℝ, D.py y := D.integral_py_eq_one.symm
        _ = ∫ y : ι → ℝ, (D.py 0 / c₀) * stdGaussianNormalizedPDF y :=
            integral_congr_ae (Eventually.of_forall hratio)
        _ = (D.py 0 / c₀) * ∫ y : ι → ℝ, stdGaussianNormalizedPDF y := integral_const_mul _ _
        _ = D.py 0 / c₀ := by rw [hgauss_int, mul_one]
    intro y; rw [hratio y, ← hint_eq, one_mul]
  · intro hpy
    refine normalizedFIM_eq_one_of_score_eq_neg_id D.toRegularNormalizedMeasure fun y ↦ ?_
    have hdpy : D.dpy = fun z ↦ -(stdGaussianNormalizedPDF z • z) := by
      ext z j
      have hd := D.hasDerivAt_coord z j
      have hfn : (fun t : ℝ ↦ D.py (Function.update z j t)) =
          fun t : ℝ ↦ stdGaussianNormalizedPDF (Function.update z j t) := funext fun t ↦ hpy _
      rw [hfn] at hd
      simpa [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using
        hd.unique (hasDerivAt_stdGaussianNormalizedPDF_coord z j)
    have hpy_fun : D.py = stdGaussianNormalizedPDF := funext hpy
    change normalizedScore D.py D.dpy y = -y
    rw [hpy_fun, hdpy]
    exact normalizedScore_stdGaussianNormalizedPDF y

end GaussianEqualityCharacterization

/-! ### 5. Result 1: Gaussian maximizes the mean CRB under symmetry -/

section Result1

variable {ι q₁ q₂ : Type*} [Fintype ι] [DecidableEq ι]

/-- **Result 1, FIM inequality** (`\label{re:Gaussian best}`, lines 352–356):
`gaussianFIM11 dm S ≤ locationFIM11 dm S (normalizedFIM M)`. -/
theorem posSemidef_locationFIM11_sub_gaussianFIM11
    (M : RegularNormalizedMeasure ι) (dm : Matrix ι q₁ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (locationFIM11 dm S (normalizedFIM M) - gaussianFIM11 dm S).PosSemidef := by
  rw [← locationFIM11_one_eq_gaussianFIM11 dm hS]
  have hfac : locationFIM11 dm S (normalizedFIM M) - locationFIM11 dm S 1 =
      (Matrix.posDefInvSqrt S * dm)ᵀ * (normalizedFIM M - 1) *
        (Matrix.posDefInvSqrt S * dm) := by
    simp only [locationFIM11, Matrix.transpose_mul, hS.isSymm_posDefInvSqrt.eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hfac]
  exact (posSemidef_normalizedFIM_sub_one M).conjTranspose_mul_mul_same
    (Matrix.posDefInvSqrt S * dm)

/-- Positive definiteness of `locationFIM11 dm S (normalizedFIM M)` from `gaussianFIM11 dm S`. -/
theorem posDef_locationFIM11_of_posDef_gaussianFIM11
    (M : RegularNormalizedMeasure ι) {dm : Matrix ι q₁ ℝ} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hG : (gaussianFIM11 dm S).PosDef) :
    (locationFIM11 dm S (normalizedFIM M)).PosDef :=
  posDef_of_posDef_of_posSemidef_sub hG (posSemidef_locationFIM11_sub_gaussianFIM11 M dm hS)

/-- **Result 1 (`\label{re:Gaussian best}`, lines 276–287, 358)**:
$\mathrm{CRB}_{\mathrm{Gaus}}(\boldsymbol{\theta}_1) - \mathrm{CRB}(\boldsymbol{\theta}_1) \ge 0$
in the positive-semidefinite Loewner order. -/
theorem posSemidef_inv_gaussianFIM11_sub_inv_locationFIM11 [Fintype q₁] [DecidableEq q₁]
    (M : RegularNormalizedMeasure ι) {dm : Matrix ι q₁ ℝ} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hG : (gaussianFIM11 dm S).PosDef) :
    ((gaussianFIM11 dm S)⁻¹ - (locationFIM11 dm S (normalizedFIM M))⁻¹).PosSemidef :=
  posSemidef_inv_sub_inv_of_posDef hG (posSemidef_locationFIM11_sub_gaussianFIM11 M dm hS)

/-- **Result 1 in `MatrixOrder` notation** (`\label{re:Gaussian best}`, lines 282–284):
`(locationFIM11 dm S (normalizedFIM M))⁻¹ ≤ (gaussianFIM11 dm S)⁻¹`. -/
theorem crb_location_le_crb_gaussian [Fintype q₁] [DecidableEq q₁]
    (M : RegularNormalizedMeasure ι) {dm : Matrix ι q₁ ℝ} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hG : (gaussianFIM11 dm S).PosDef) :
    (locationFIM11 dm S (normalizedFIM M))⁻¹ ≤ (gaussianFIM11 dm S)⁻¹ :=
  (Matrix.le_iff).mpr (posSemidef_inv_gaussianFIM11_sub_inv_locationFIM11 M hS hG)

/-- **Full end-to-end Result 1 (`\label{re:Gaussian best}`, lines 276–365)**:
wires even-density cross-FIM decoupling, block-FIM `(1,1)` inversion, Loewner CRB inequality
`CRB(θ₁) ≤ CRB_Gaus(θ₁)`, `iff` Gaussian equality characterization, and equality attainment for
`stdGaussianNormalizedDensity ι`. -/
theorem result1_gaussian_largest_crb
    [Fintype q₁] [Fintype q₂] [DecidableEq q₁] [DecidableEq q₂]
    (D : RegularNormalizedDensity ι) (m : ι → ℝ) (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ)
    (ddetS : q₂ → ℝ) (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ)
    (hS : S.PosDef)
    (hsym : ∀ u : ι → ℝ, locationScalePDF m S D.py (m + u) = locationScalePDF m S D.py (m - u))
    (hdm : Function.Injective dm.mulVec)
    (h₂ : (Matrix.of fun k l : q₂ ↦
      ∫ y : ι → ℝ, scoreTheta2 S ddetS dvecInvSqrtS (normalizedScore D.py D.dpy) y k *
        scoreTheta2 S ddetS dvecInvSqrtS (normalizedScore D.py D.dpy) y l
          ∂densityMeasure D.py).PosDef) :
    let ξ := normalizedScore D.py D.dpy
    let I₁₁ : Matrix q₁ q₁ ℝ := Matrix.of fun k l ↦
      ∫ y : ι → ℝ, scoreTheta1 dm S ξ y k * scoreTheta1 dm S ξ y l ∂densityMeasure D.py
    let I₁₂ : Matrix q₁ q₂ ℝ := Matrix.of fun k l ↦
      ∫ y : ι → ℝ, scoreTheta1 dm S ξ y k *
        scoreTheta2 S ddetS dvecInvSqrtS ξ y l ∂densityMeasure D.py
    let I₂₂ : Matrix q₂ q₂ ℝ := Matrix.of fun k l ↦
      ∫ y : ι → ℝ, scoreTheta2 S ddetS dvecInvSqrtS ξ y k *
        scoreTheta2 S ddetS dvecInvSqrtS ξ y l ∂densityMeasure D.py
    let I_joint : Matrix (q₁ ⊕ q₂) (q₁ ⊕ q₂) ℝ := Matrix.fromBlocks I₁₁ I₁₂ I₁₂ᵀ I₂₂
    let D_G := stdGaussianNormalizedDensity ι
    let ξ_G := normalizedScore D_G.py D_G.dpy
    let I₁₁_G : Matrix q₁ q₁ ℝ := Matrix.of fun k l ↦
      ∫ y : ι → ℝ, scoreTheta1 dm S ξ_G y k * scoreTheta1 dm S ξ_G y l ∂densityMeasure D_G.py
    let I₂₂_G : Matrix q₂ q₂ ℝ := Matrix.of fun k l ↦
      ∫ y : ι → ℝ, scoreTheta2 S ddetS dvecInvSqrtS ξ_G y k *
        scoreTheta2 S ddetS dvecInvSqrtS ξ_G y l ∂densityMeasure D_G.py
    I₁₂ = 0 ∧
      I_joint = Matrix.fromBlocks I₁₁ 0 0 I₂₂ ∧
      locationScaleBlockFIM dm S ddetS dvecInvSqrtS ξ D.py =
        Matrix.fromBlocks (scoreTheta1FIM dm S ξ D.py) 0 0
          (scoreTheta2FIM S ddetS dvecInvSqrtS ξ D.py) ∧
      I₁₁ = locationFIM11 dm S (normalizedFIM D.toRegularNormalizedMeasure) ∧
      ((I_joint)⁻¹).toBlocks₁₁ = I₁₁⁻¹ ∧
      ((I_joint)⁻¹).toBlocks₁₁ ≤ (gaussianFIM11 dm S)⁻¹ ∧
      ((gaussianFIM11 dm S)⁻¹ - ((I_joint)⁻¹).toBlocks₁₁).PosSemidef ∧
      (normalizedFIM D.toRegularNormalizedMeasure = 1 ↔
        ∀ y : ι → ℝ, D.py y = stdGaussianNormalizedPDF y) ∧
      (∀ u : ι → ℝ, locationScalePDF m S D_G.py (m + u) = locationScalePDF m S D_G.py (m - u)) ∧
      I₁₁_G = gaussianFIM11 dm S ∧
      (I₂₂_G.PosDef →
        ((Matrix.fromBlocks I₁₁_G (0 : Matrix q₁ q₂ ℝ) 0 I₂₂_G)⁻¹).toBlocks₁₁ =
          (gaussianFIM11 dm S)⁻¹) := by
  intro ξ I₁₁ I₁₂ I₂₂ I_joint D_G ξ_G I₁₁_G I₂₂_G
  have hpy_even : ∀ y : ι → ℝ, D.py (-y) = D.py y :=
    (locationScalePDF_symm_about_mean_iff m hS D.py).mp hsym
  have hξ_odd : ∀ y : ι → ℝ, ξ (-y) = -ξ y := D.normalizedScore_neg_of_even hpy_even
  have hG : (gaussianFIM11 dm S).PosDef := posDef_gaussianFIM11 hS hdm
  have hI₁₁_eq : I₁₁ = locationFIM11 dm S (normalizedFIM D.toRegularNormalizedMeasure) :=
    scoreTheta1_fim_eq_locationFIM11 D.toRegularNormalizedMeasure dm S
  have hI₁₁_pos : I₁₁.PosDef := by
    rw [hI₁₁_eq]
    exact posDef_locationFIM11_of_posDef_gaussianFIM11 D.toRegularNormalizedMeasure hS hG
  have hI₁₂_zero : I₁₂ = 0 :=
    scoreTheta1_scoreTheta2_crossFIM_densityMeasure_eq_zero dm S ddetS dvecInvSqrtS hξ_odd hpy_even
  have hblock : I_joint = Matrix.fromBlocks I₁₁ 0 0 I₂₂ := by
    dsimp only [I_joint]; rw [hI₁₂_zero, Matrix.transpose_zero]
  have hdec : ((I_joint)⁻¹).toBlocks₁₁ = I₁₁⁻¹ := by
    rw [hblock]; exact toBlocks₁₁_inv_fromBlocks_zero_of_posDef hI₁₁_pos h₂
  have hcrb_le : ((I_joint)⁻¹).toBlocks₁₁ ≤ (gaussianFIM11 dm S)⁻¹ := by
    rw [hdec, hI₁₁_eq]; exact crb_location_le_crb_gaussian D.toRegularNormalizedMeasure hS hG
  have hG_even : ∀ y : ι → ℝ, D_G.py (-y) = D_G.py y := stdGaussianNormalizedPDF_neg
  have hG_sym : ∀ u : ι → ℝ,
      locationScalePDF m S D_G.py (m + u) = locationScalePDF m S D_G.py (m - u) :=
    (locationScalePDF_symm_about_mean_iff m hS D_G.py).mpr hG_even
  have hG_I₁₁ : I₁₁_G = gaussianFIM11 dm S := by
    dsimp only [I₁₁_G]
    change Matrix.of (fun k l : q₁ ↦
      ∫ y : ι → ℝ, scoreTheta1 dm S D_G.toRegularNormalizedMeasure.ξ y k *
        scoreTheta1 dm S D_G.toRegularNormalizedMeasure.ξ y l
          ∂D_G.toRegularNormalizedMeasure.μ) = gaussianFIM11 dm S
    rw [scoreTheta1_fim_eq_locationFIM11 D_G.toRegularNormalizedMeasure dm S,
      stdGaussianNormalizedDensity_toRegularNormalizedMeasure,
      normalizedFIM_stdGaussianNormalizedMeasure, locationFIM11_one_eq_gaussianFIM11 dm hS]
  refine ⟨hI₁₂_zero, hblock,
    locationScaleBlockFIM_eq_fromBlocks_of_even dm S ddetS dvecInvSqrtS hξ_odd hpy_even,
    hI₁₁_eq, hdec, hcrb_le, (Matrix.le_iff).mp hcrb_le, normalizedFIM_density_eq_one_iff D,
    hG_sym, hG_I₁₁, fun h₂G ↦ ?_⟩
  rw [toBlocks₁₁_inv_fromBlocks_zero_of_posDef (by rw [hG_I₁₁]; exact hG) h₂G, hG_I₁₁]

private lemma RegularNormalizedDensity.integrable_coord
    (D : RegularNormalizedDensity ι) (i : ι) :
    Integrable (fun y : ι → ℝ ↦ y i) (densityMeasure D.py) := by
  have : IsProbabilityMeasure (densityMeasure D.py) :=
    D.toRegularNormalizedMeasure.isProbability
  refine ((integrable_const (1 : ℝ)).add (D.integrable_coord_mul i i)).mono'
    (continuous_apply i).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]; change |y i| ≤ 1 + y i * y i
  nlinarith [sq_abs (y i), sq_nonneg (|y i| - 1 / 2)]

private lemma RegularNormalizedDensity.integral_coord_eq_zero_of_even
    (D : RegularNormalizedDensity ι) (heven : ∀ y : ι → ℝ, D.py (-y) = D.py y) (i : ι) :
    ∫ y : ι → ℝ, y i ∂(densityMeasure D.py) = 0 := by
  have : (densityMeasure D.py).IsNegInvariant := isNegInvariant_densityMeasure heven
  have hneg := integral_neg_eq_self (fun y : ι → ℝ ↦ y i) (densityMeasure D.py)
  simp_rw [Pi.neg_apply, integral_neg] at hneg
  linarith

private lemma integral_coord_densityMeasure_locationScalePDF
    (D : RegularNormalizedDensity ι) (heven : ∀ y : ι → ℝ, D.py (-y) = D.py y)
    (m₀ : ι → ℝ) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (i : ι) :
    ∫ x : ι → ℝ, x i ∂(densityMeasure (locationScalePDF m₀ S₀ D.py)) = m₀ i := by
  have : IsProbabilityMeasure (densityMeasure D.py) :=
    D.toRegularNormalizedMeasure.isProbability
  rw [← map_locationScaleVec_densityMeasure m₀ hS₀ D.py,
    integral_map (measurable_locationScaleVec m₀ S₀).aemeasurable
      (continuous_apply i).aestronglyMeasurable]
  have hlin : (fun y : ι → ℝ ↦ locationScaleVec m₀ S₀ y i) =
      fun y ↦ m₀ i + ∑ j : ι, Matrix.covSqrt S₀ i j * y j := by
    ext y; simp [locationScaleVec_apply, Matrix.mulVec, dotProduct]
  rw [hlin, integral_add (integrable_const _)
    (integrable_finsetSum _ fun j _ ↦ (D.integrable_coord j).const_mul _),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun j _ ↦
      (D.integrable_coord j).const_mul _]
  simp_rw [integral_const_mul, D.integral_coord_eq_zero_of_even heven, mul_zero,
    Finset.sum_const_zero, add_zero]

private lemma integral_cov_densityMeasure_locationScalePDF
    (D : RegularNormalizedDensity ι) (m₀ : ι → ℝ) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (i j : ι) :
    ∫ x : ι → ℝ, (x i - m₀ i) * (x j - m₀ j)
        ∂(densityMeasure (locationScalePDF m₀ S₀ D.py)) = S₀ i j := by
  rw [← map_locationScaleVec_densityMeasure m₀ hS₀ D.py,
    integral_map (measurable_locationScaleVec m₀ S₀).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop) :
        AEStronglyMeasurable (fun x : ι → ℝ ↦ (x i - m₀ i) * (x j - m₀ j)) _)]
  have hrew : (fun y : ι → ℝ ↦
      (locationScaleVec m₀ S₀ y i - m₀ i) * (locationScaleVec m₀ S₀ y j - m₀ j)) =
      fun y ↦ ∑ a : ι, ∑ b : ι,
        (Matrix.covSqrt S₀ i a * Matrix.covSqrt S₀ j b) * (y a * y b) := by
    ext y
    simp only [locationScaleVec_apply, add_sub_cancel_left, Matrix.mulVec, dotProduct,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ (D.integrable_coord_mul a b).const_mul _]
  simp_rw [integral_finsetSum _ fun b _ ↦ (D.integrable_coord_mul _ b).const_mul _,
    integral_const_mul, D.cov_eq_one, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [← hS₀.posSemidef.covSqrt_mul_self, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← (Matrix.isSymm_covSqrt S₀).apply a j]

/-- **Differentiable-parameterization extension of Result 1 (`\label{re:Gaussian best}`,
lines 160, 209–222, 276–365)**: accepts differentiable, identifiable parameter maps
`m : (q₁ → ℝ) → (ι → ℝ)` and `S : (q₂ → ℝ) → Matrix ι ι ℝ` at `(θ₁, θ₂)` with `HasFDerivAt`
hypotheses, derives the pointwise log-likelihood Fréchet derivatives matching `scoreTheta1` and
`scoreTheta2` for all `x`, establishes joint parameter identifiability for positive-definite `S`,
and concludes `result1_gaussian_largest_crb`. -/
theorem result1_gaussian_largest_crb_of_hasFDerivAt
    [Fintype q₁] [Fintype q₂] [DecidableEq q₁] [DecidableEq q₂]
    (D : RegularNormalizedDensity ι)
    (m : (q₁ → ℝ) → (ι → ℝ)) (dm : Matrix ι q₁ ℝ) (θ₁ : q₁ → ℝ)
    (S : (q₂ → ℝ) → Matrix ι ι ℝ) (ddetS : q₂ → ℝ) (dvecInvSqrtS : Matrix (ι × ι) q₂ ℝ)
    (θ₂ : q₂ → ℝ)
    (hm_id : IsIdentifiableParam m)
    (hS_id : IsIdentifiableParam S)
    (hm : HasFDerivAt m (mulVecCLM dm) θ₁)
    (hS : (S θ₂).PosDef)
    (hdet : HasFDerivAt (fun η ↦ (S η).det) (dotProductCLM ddetS) θ₂)
    (hinvSqrt : HasFDerivAt (fun η ↦ (Matrix.posDefInvSqrt (S η)).vec)
      (mulVecCLM dvecInvSqrtS) θ₂)
    (hpy_fderiv : ∀ y : ι → ℝ, HasFDerivAt D.py (dotProductCLM (D.dpy y)) y)
    (hsym : ∀ u : ι → ℝ,
      locationScalePDF (m θ₁) (S θ₂) D.py (m θ₁ + u) =
        locationScalePDF (m θ₁) (S θ₂) D.py (m θ₁ - u))
    (hdm : Function.Injective dm.mulVec)
    (h₂ : (Matrix.of fun k l : q₂ ↦
      ∫ y : ι → ℝ, scoreTheta2 (S θ₂) ddetS dvecInvSqrtS (normalizedScore D.py D.dpy) y k *
        scoreTheta2 (S θ₂) ddetS dvecInvSqrtS (normalizedScore D.py D.dpy) y l
          ∂densityMeasure D.py).PosDef) :
    let ξ := normalizedScore D.py D.dpy
    let I₁₁ : Matrix q₁ q₁ ℝ := Matrix.of fun k l ↦
      ∫ y : ι → ℝ, scoreTheta1 dm (S θ₂) ξ y k * scoreTheta1 dm (S θ₂) ξ y l ∂densityMeasure D.py
    let I₁₂ : Matrix q₁ q₂ ℝ := Matrix.of fun k l ↦
      ∫ y : ι → ℝ, scoreTheta1 dm (S θ₂) ξ y k *
        scoreTheta2 (S θ₂) ddetS dvecInvSqrtS ξ y l ∂densityMeasure D.py
    let I₂₂ : Matrix q₂ q₂ ℝ := Matrix.of fun k l ↦
      ∫ y : ι → ℝ, scoreTheta2 (S θ₂) ddetS dvecInvSqrtS ξ y k *
        scoreTheta2 (S θ₂) ddetS dvecInvSqrtS ξ y l ∂densityMeasure D.py
    let I_joint : Matrix (q₁ ⊕ q₂) (q₁ ⊕ q₂) ℝ := Matrix.fromBlocks I₁₁ I₁₂ I₁₂ᵀ I₂₂
    let D_G := stdGaussianNormalizedDensity ι
    let ξ_G := normalizedScore D_G.py D_G.dpy
    let I₁₁_G : Matrix q₁ q₁ ℝ := Matrix.of fun k l ↦
      ∫ y : ι → ℝ, scoreTheta1 dm (S θ₂) ξ_G y k *
        scoreTheta1 dm (S θ₂) ξ_G y l ∂densityMeasure D_G.py
    let I₂₂_G : Matrix q₂ q₂ ℝ := Matrix.of fun k l ↦
      ∫ y : ι → ℝ, scoreTheta2 (S θ₂) ddetS dvecInvSqrtS ξ_G y k *
        scoreTheta2 (S θ₂) ddetS dvecInvSqrtS ξ_G y l ∂densityMeasure D_G.py
    (∀ x : ι → ℝ,
      HasFDerivAt (fun η₁ ↦ Real.log (locationScalePDF (m η₁) (S θ₂) D.py x))
        (dotProductCLM (scoreTheta1 dm (S θ₂) ξ (normalizedVec (m θ₁) (S θ₂) x))) θ₁) ∧
      (∀ x : ι → ℝ,
        HasFDerivAt (fun η₂ ↦ Real.log (locationScalePDF (m θ₁) (S η₂) D.py x))
          (dotProductCLM (scoreTheta2 (S θ₂) ddetS dvecInvSqrtS ξ
            (normalizedVec (m θ₁) (S θ₂) x))) θ₂) ∧
      (∀ (θ₁' : q₁ → ℝ) (θ₂' : q₂ → ℝ), (S θ₂').PosDef →
        locationScalePDF (m θ₁') (S θ₂') D.py = locationScalePDF (m θ₁) (S θ₂) D.py →
          θ₁' = θ₁ ∧ θ₂' = θ₂) ∧
      I₁₂ = 0 ∧
      I_joint = Matrix.fromBlocks I₁₁ 0 0 I₂₂ ∧
      locationScaleBlockFIM dm (S θ₂) ddetS dvecInvSqrtS ξ D.py =
        Matrix.fromBlocks (scoreTheta1FIM dm (S θ₂) ξ D.py) 0 0
          (scoreTheta2FIM (S θ₂) ddetS dvecInvSqrtS ξ D.py) ∧
      I₁₁ = locationFIM11 dm (S θ₂) (normalizedFIM D.toRegularNormalizedMeasure) ∧
      ((I_joint)⁻¹).toBlocks₁₁ = I₁₁⁻¹ ∧
      ((I_joint)⁻¹).toBlocks₁₁ ≤ (gaussianFIM11 dm (S θ₂))⁻¹ ∧
      ((gaussianFIM11 dm (S θ₂))⁻¹ - ((I_joint)⁻¹).toBlocks₁₁).PosSemidef ∧
      (normalizedFIM D.toRegularNormalizedMeasure = 1 ↔
        ∀ y : ι → ℝ, D.py y = stdGaussianNormalizedPDF y) ∧
      (∀ u : ι → ℝ, locationScalePDF (m θ₁) (S θ₂) D_G.py (m θ₁ + u) =
        locationScalePDF (m θ₁) (S θ₂) D_G.py (m θ₁ - u)) ∧
      I₁₁_G = gaussianFIM11 dm (S θ₂) ∧
      (I₂₂_G.PosDef →
        ((Matrix.fromBlocks I₁₁_G (0 : Matrix q₁ q₂ ℝ) 0 I₂₂_G)⁻¹).toBlocks₁₁ =
          (gaussianFIM11 dm (S θ₂))⁻¹) := by
  have hderiv1 : ∀ x : ι → ℝ,
      HasFDerivAt (fun η₁ ↦ Real.log (locationScalePDF (m η₁) (S θ₂) D.py x))
        (dotProductCLM (scoreTheta1 dm (S θ₂) (normalizedScore D.py D.dpy)
          (normalizedVec (m θ₁) (S θ₂) x))) θ₁ := fun x ↦
    hasFDerivAt_log_locationScalePDF_theta1 hS hm (hpy_fderiv _) (D.py_pos _).ne'
  have hderiv2 : ∀ x : ι → ℝ,
      HasFDerivAt (fun η₂ ↦ Real.log (locationScalePDF (m θ₁) (S η₂) D.py x))
        (dotProductCLM (scoreTheta2 (S θ₂) ddetS dvecInvSqrtS (normalizedScore D.py D.dpy)
          (normalizedVec (m θ₁) (S θ₂) x))) θ₂ := fun x ↦
    hasFDerivAt_log_locationScalePDF_theta2 hS hdet hinvSqrt (hpy_fderiv _) (D.py_pos _).ne'
  have hident : ∀ (θ₁' : q₁ → ℝ) (θ₂' : q₂ → ℝ), (S θ₂').PosDef →
      locationScalePDF (m θ₁') (S θ₂') D.py = locationScalePDF (m θ₁) (S θ₂) D.py →
        θ₁' = θ₁ ∧ θ₂' = θ₂ := by
    intro θ₁' θ₂' hS' heq
    have heven : ∀ y : ι → ℝ, D.py (-y) = D.py y :=
      (locationScalePDF_symm_about_mean_iff (m θ₁) hS D.py).mp hsym
    have hmeas : densityMeasure (locationScalePDF (m θ₁') (S θ₂') D.py) =
        densityMeasure (locationScalePDF (m θ₁) (S θ₂) D.py) := by rw [heq]
    have hm_eq : m θ₁' = m θ₁ := by
      ext i
      rw [← integral_coord_densityMeasure_locationScalePDF D heven (m θ₁') hS' i, hmeas,
        integral_coord_densityMeasure_locationScalePDF D heven (m θ₁) hS i]
    have h1 : θ₁' = θ₁ := isIdentifiableParam_iff.mp hm_id hm_eq
    have hS_eq : S θ₂' = S θ₂ := by
      ext i j
      rw [← integral_cov_densityMeasure_locationScalePDF D (m θ₁') hS' i j, hmeas, hm_eq,
        integral_cov_densityMeasure_locationScalePDF D (m θ₁) hS i j]
    exact ⟨h1, isIdentifiableParam_iff.mp hS_id hS_eq⟩
  exact ⟨hderiv1, hderiv2, hident,
    result1_gaussian_largest_crb D (m θ₁) dm (S θ₂) ddetS dvecInvSqrtS hS hsym hdm h₂⟩

/-- Non-degenerate intended-domain witness on `ι = Fin 2`, `q₁ = Fin 2`, `q₂ = Fin 1` with a
genuine differentiable and identifiable parameterization `(m, S)` verifying joint satisfiability of
all hypotheses and conclusions of `result1_gaussian_largest_crb` and
`result1_gaussian_largest_crb_of_hasFDerivAt`. -/
theorem exists_result1_fin_two_witness :
    ∃ (D : RegularNormalizedDensity (Fin 2)) (m₀ : Fin 2 → ℝ)
      (dm : Matrix (Fin 2) (Fin 2) ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (ddetS : Fin 1 → ℝ) (dvecInvSqrtS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ),
      let ξ := normalizedScore D.py D.dpy
      let I₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k l ↦
        ∫ y : Fin 2 → ℝ, scoreTheta1 dm S₀ ξ y k * scoreTheta1 dm S₀ ξ y l ∂densityMeasure D.py
      let I₁₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun k l ↦
        ∫ y : Fin 2 → ℝ, scoreTheta1 dm S₀ ξ y k *
          scoreTheta2 S₀ ddetS dvecInvSqrtS ξ y l ∂densityMeasure D.py
      let I₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun k l ↦
        ∫ y : Fin 2 → ℝ, scoreTheta2 S₀ ddetS dvecInvSqrtS ξ y k *
          scoreTheta2 S₀ ddetS dvecInvSqrtS ξ y l ∂densityMeasure D.py
      let I_joint : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
        Matrix.fromBlocks I₁₁ I₁₂ I₁₂ᵀ I₂₂
      S₀.PosDef ∧
      (∀ u : Fin 2 → ℝ,
        locationScalePDF m₀ S₀ D.py (m₀ + u) = locationScalePDF m₀ S₀ D.py (m₀ - u)) ∧
      (gaussianFIM11 dm S₀).PosDef ∧ I₂₂.PosDef ∧ I₁₂ = 0 ∧
      ((I_joint)⁻¹).toBlocks₁₁ ≤ (gaussianFIM11 dm S₀)⁻¹ ∧
      ((I_joint)⁻¹).toBlocks₁₁ = (gaussianFIM11 dm S₀)⁻¹ ∧
      I₂₂ 0 0 = (1 / 2 : ℝ) ∧
      (∃ (m : (Fin 2 → ℝ) → (Fin 2 → ℝ))
        (S : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
        (θ₁ : Fin 2 → ℝ) (θ₂ : Fin 1 → ℝ),
        m₀ = m θ₁ ∧ S₀ = S θ₂ ∧
        IsIdentifiableParam m ∧ IsIdentifiableParam S ∧
        HasFDerivAt m (mulVecCLM dm) θ₁ ∧
        HasFDerivAt (fun η ↦ (S η).det) (dotProductCLM ddetS) θ₂ ∧
        HasFDerivAt (fun η ↦ (Matrix.posDefInvSqrt (S η)).vec) (mulVecCLM dvecInvSqrtS) θ₂ ∧
        (∀ y : Fin 2 → ℝ, HasFDerivAt D.py (dotProductCLM (D.dpy y)) y) ∧
        (∀ x : Fin 2 → ℝ,
          HasFDerivAt (fun η₁ ↦ Real.log (locationScalePDF (m η₁) (S θ₂) D.py x))
            (dotProductCLM (scoreTheta1 dm (S θ₂) ξ (normalizedVec (m θ₁) (S θ₂) x))) θ₁) ∧
        (∀ x : Fin 2 → ℝ,
          HasFDerivAt (fun η₂ ↦ Real.log (locationScalePDF (m θ₁) (S η₂) D.py x))
            (dotProductCLM (scoreTheta2 (S θ₂) ddetS dvecInvSqrtS ξ
              (normalizedVec (m θ₁) (S θ₂) x))) θ₂)) := by
  let D := stdGaussianNormalizedDensity (Fin 2)
  let m : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun η₁ ↦ ![1, -2] + η₁
  let dm : Matrix (Fin 2) (Fin 2) ℝ := 1
  let θ₁ : Fin 2 → ℝ := 0
  let S : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun η₂ ↦ Matrix.diagonal ![1 + η₂ 0, 4]
  let ddetS : Fin 1 → ℝ := ![4]
  let dvecInvSqrtS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun ij _ ↦ if ij = (0, 0) then -(1 / 2 : ℝ) else 0
  let θ₂ : Fin 1 → ℝ := 0
  let ξ := normalizedScore D.py D.dpy
  let I₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun k l ↦
    ∫ y : Fin 2 → ℝ, scoreTheta2 (S θ₂) ddetS dvecInvSqrtS ξ y k *
      scoreTheta2 (S θ₂) ddetS dvecInvSqrtS ξ y l ∂densityMeasure D.py
  have hm_id : IsIdentifiableParam m := by
    rw [isIdentifiableParam_iff]; intro η₁ η₁' h; exact add_left_cancel h
  have hS_id : IsIdentifiableParam S := by
    rw [isIdentifiableParam_iff]; intro η₂ η₂' h
    have hdiag : (![1 + η₂ 0, 4] : Fin 2 → ℝ) = ![1 + η₂' 0, 4] := Matrix.diagonal_injective h
    have h0 : (1 + η₂ 0 : ℝ) = 1 + η₂' 0 := congrFun hdiag 0
    ext i; fin_cases i; change η₂ 0 = η₂' 0; linarith
  have hm : HasFDerivAt m (mulVecCLM dm) θ₁ := by
    refine ((hasFDerivAt_id θ₁).const_add ![1, -2]).congr_fderiv ?_
    ext h i; simp [dm]
  have hS : (S θ₂).PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdet : HasFDerivAt (fun η ↦ (S η).det) (dotProductCLM ddetS) θ₂ := by
    have hfn : (fun η : Fin 1 → ℝ ↦ (S η).det) = fun η ↦ 4 + 4 * η 0 := by
      ext η; simp [S, Fin.prod_univ_two]; ring
    rw [hfn]
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
      (x := θ₂)
    refine ((hp.const_mul (4 : ℝ)).const_add (4 : ℝ)).congr_fderiv ?_
    ext h; simp [ddetS, dotProduct]
  have hinvSqrt : HasFDerivAt (fun η ↦ (Matrix.posDefInvSqrt (S η)).vec)
      (mulVecCLM dvecInvSqrtS) θ₂ := by
    let g : (Fin 1 → ℝ) → (Fin 2 × Fin 2 → ℝ) := fun η ij ↦
      if ij = (0, 0) then (1 + η 0) ^ (-(1 / 2 : ℝ))
      else if ij = (1, 1) then (1 / 2 : ℝ) else 0
    have hev : (fun η ↦ (Matrix.posDefInvSqrt (S η)).vec) =ᶠ[nhds θ₂] g := by
      have hopen : {η : Fin 1 → ℝ | -(1 : ℝ) < η 0} ∈ nhds θ₂ :=
        (isOpen_Ioi.preimage (continuous_apply 0)).mem_nhds (by dsimp [θ₂]; norm_num)
      filter_upwards [hopen] with η (hη : -(1 : ℝ) < η 0)
      have hpos : ∀ i : Fin 2, 0 < ![1 + η 0, 4] i := fun i ↦ by
        fin_cases i
        · change 0 < 1 + η 0; linarith
        · norm_num
      dsimp only [S]
      rw [posDefInvSqrt_diagonal_of_pos hpos]
      ext ⟨j, i⟩
      fin_cases j <;> fin_cases i
      · simp [g, Matrix.vec, Real.sqrt_eq_rpow, Real.rpow_neg (by linarith : 0 ≤ 1 + η 0)]
      · simp [g, Matrix.vec]
      · simp [g, Matrix.vec]
      · simp [g, Matrix.vec, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hg : HasFDerivAt g (mulVecCLM dvecInvSqrtS) θ₂ := by
      rw [hasFDerivAt_pi']
      rintro ⟨j, i⟩
      have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
        (x := θ₂)
      fin_cases j <;> fin_cases i
      · have hrpow : HasFDerivAt (fun η : Fin 1 → ℝ ↦ (1 + η 0) ^ (-(1 / 2 : ℝ)))
            ((-(1 / 2 : ℝ) * (1 + θ₂ 0) ^ (-(1 / 2 : ℝ) - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) θ₂ :=
          (hp0.const_add (1 : ℝ)).rpow_const (Or.inl (by simp [θ₂]))
        refine hrpow.congr_fderiv ?_
        ext h; simp [θ₂, dvecInvSqrtS, Matrix.mulVec, dotProduct]
      · refine (hasFDerivAt_const (0 : ℝ) θ₂).congr_fderiv ?_
        ext h; simp [dvecInvSqrtS, Matrix.mulVec, dotProduct]
      · refine (hasFDerivAt_const (0 : ℝ) θ₂).congr_fderiv ?_
        ext h; simp [dvecInvSqrtS, Matrix.mulVec, dotProduct]
      · refine (hasFDerivAt_const (1 / 2 : ℝ) θ₂).congr_fderiv ?_
        ext h; simp [dvecInvSqrtS, Matrix.mulVec, dotProduct]
    exact hg.congr_of_eventuallyEq hev
  have hpy_fderiv : ∀ y : Fin 2 → ℝ, HasFDerivAt D.py (dotProductCLM (D.dpy y)) y := fun y ↦ by
    simpa [D] using hasFDerivAt_stdGaussianNormalizedPDF y
  have hsym : ∀ u : Fin 2 → ℝ,
      locationScalePDF (m θ₁) (S θ₂) D.py (m θ₁ + u) =
        locationScalePDF (m θ₁) (S θ₂) D.py (m θ₁ - u) :=
    (locationScalePDF_symm_about_mean_iff (m θ₁) hS D.py).mpr stdGaussianNormalizedPDF_neg
  have hdm : Function.Injective dm.mulVec := fun u v huv ↦ by simpa [dm] using huv
  have hG : (gaussianFIM11 dm (S θ₂)).PosDef := posDef_gaussianFIM11 hS hdm
  have hI₂₂_entry : I₂₂ 0 0 = (1 / 2 : ℝ) := by
    have hscore : ∀ y : Fin 2 → ℝ,
        scoreTheta2 (S θ₂) ddetS dvecInvSqrtS ξ y 0 = (1 / 2 : ℝ) * (y 0 ^ 2 - 1) := by
      intro y
      have hξ : ξ y = -y := by
        simpa [ξ, D] using normalizedScore_stdGaussianNormalizedPDF y
      have hcov : Matrix.covSqrt (S θ₂) =
          Matrix.diagonal (fun i : Fin 2 ↦ Real.sqrt (![1 + θ₂ 0, 4] i)) :=
        covSqrt_diagonal_of_pos fun i ↦ by fin_cases i <;> simp [θ₂]
      have hdet0 : (S θ₂).det = 4 := by simp [S, θ₂]
      rw [scoreTheta2_def, hξ, hcov, hdet0]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ddetS,
        Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.transpose_apply, dvecInvSqrtS, Matrix.of_apply, kroneckerIdentityVec_apply,
        Matrix.diagonal_apply, Fin.isValue, θ₂, Pi.zero_apply, add_zero, Real.sqrt_one]
      norm_num; ring
    have hmeas : densityMeasure D.py = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
      simpa [D] using densityMeasure_stdGaussianNormalizedPDF_eq_pi (ι := Fin 2)
    have hint4 : Integrable (fun u : ℝ ↦ u ^ 4) (gaussianReal 0 1) := by
      have hmem : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
        simpa using memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 4
      have hfn4 : (fun u : ℝ ↦ ‖u‖ ^ 4) = fun u ↦ u ^ 4 := by
        ext u; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
      exact hfn4 ▸ hmem.integrable_norm_pow (by decide)
    have hint2 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2).integrable_sq
    have hint42 : Integrable (fun u : ℝ ↦ u ^ 4 - 2 * u ^ 2) (gaussianReal 0 1) :=
      hint4.sub (hint2.const_mul 2)
    have hmom4 : ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 1 = 3 := by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    dsimp only [I₂₂]
    simp_rw [Matrix.of_apply, hscore, hmeas]
    have hcomp := integral_comp_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 1) (i := (0 : Fin 2))
      (f := fun u : ℝ ↦ ((1 / 2 : ℝ) * (u ^ 2 - 1)) * ((1 / 2 : ℝ) * (u ^ 2 - 1)))
      (Measurable.aestronglyMeasurable (by fun_prop))
    rw [hcomp]
    have hpoly : (fun u : ℝ ↦ ((1 / 2 : ℝ) * (u ^ 2 - 1)) * ((1 / 2 : ℝ) * (u ^ 2 - 1))) =
        fun u ↦ (1 / 4 : ℝ) * (u ^ 4 - 2 * u ^ 2 + 1) := by ext u; ring
    rw [hpoly, integral_const_mul, integral_add hint42 (integrable_const 1),
      integral_sub hint4 (hint2.const_mul 2), integral_const_mul, integral_const, probReal_univ,
      one_smul, hmom4, integral_sq_gaussianReal_zero_one]
    norm_num
  have h₂ : I₂₂.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    have hquad : v ⬝ᵥ (I₂₂ *ᵥ v) = (1 / 2 : ℝ) * (v 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hI₂₂_entry]; ring
    rw [star_trivial, hquad]; positivity
  have hres := result1_gaussian_largest_crb_of_hasFDerivAt D m dm θ₁ S ddetS dvecInvSqrtS θ₂
    hm_id hS_id hm hS hdet hinvSqrt hpy_fderiv hsym hdm h₂
  refine ⟨D, m θ₁, dm, S θ₂, ddetS, dvecInvSqrtS, hS, hsym, hG, h₂, hres.2.2.2.1,
    hres.2.2.2.2.2.2.2.2.1, ?_, hI₂₂_entry,
    ⟨m, S, θ₁, θ₂, rfl, rfl, hm_id, hS_id, hm, hdet, hinvSqrt, hpy_fderiv, hres.1, hres.2.1⟩⟩
  rw [hres.2.2.2.2.1]
  exact hres.2.2.2.2.2.2.2.2.2.2.2.2.2 h₂

end Result1

end Papers.arxiv_2604_06974
